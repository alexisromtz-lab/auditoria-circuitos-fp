"""Pruebas de H_ZK_78 (ciclo v2.17.0).

Cubren la dualidad planar de Cori--Rossin fuera de los sólidos platónicos
—prismas 3, 4 y 5 frente a la bipirámide trazada desde su sistema de
rotación— y la fórmula aditiva de la identidad calibre--torsión en grafos
desconexos (``c > 1``).

El dual no se declara: ``_caras`` traza las caras de un embedding dado por el
orden cíclico de vecinos, el auditor exige ``V - E + F = 2`` y construye el
dual con un vértice por cara. El prisma de cuatro lados es el cubo y su dual
trazado debe reproducir el grupo del octaedro que ``H_ZK_75`` ya había medido:
es el control cruzado del trazador.

La guardia documental reconstruye las dos tablas nuevas desde el informe
calculado y exige que cada fila aparezca literalmente en ``README.md`` y en
``TEORIA_CIRCUITOS_FP.md``.
"""

import copy
import io
import json
import os
import sys
import unittest
from contextlib import redirect_stdout

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.torsion_platonicos import (  # noqa: E402
    PRIMOS_TORSION, PRISMAS, _caras, _comprobar_dualidad_planar, _prisma,
    auditar_dualidad_planar, auditar_torsion_desconexa)

BARRA = chr(92)


def _tex(texto):
    return BARRA + "(" + texto + BARRA + ")"


def _latex_grupo(estructura):
    if estructura == "trivial":
        return "trivial"
    partes = [parte.strip() for parte in estructura.split(" + ")]
    return _tex("+".join(BARRA + "mathbb " + parte for parte in partes))


def _fila(celdas):
    return "| " + " | ".join(celdas) + " |"


def _plano(texto):
    return " ".join(texto.split())


def _texto(nombre):
    with open(os.path.join(RAIZ, nombre), "r", encoding="utf-8") as archivo:
        return archivo.read()


ETIQUETAS_DUAL = {"Prisma3": "Bipirámide 3",
                  "Prisma4": "Octaedro",
                  "Prisma5": "Bipirámide 5"}


class TestDualidadPlanar(unittest.TestCase):
    """H_ZK_78: Cori--Rossin con el dual trazado desde la rotación."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_dualidad_planar()
        cls.pares = {par["nombre"]: par for par in cls.informe["pares"]}

    def test_metodo_y_familias(self):
        self.assertEqual(self.informe["metodo"], "cori_rossin_planar")
        self.assertEqual(self.informe["campo"], "int")
        self.assertEqual(sorted(self.pares),
                         sorted("Prisma%d" % lados for lados in PRISMAS))

    def test_cada_rotacion_es_un_embedding_plano(self):
        for nombre, par in self.pares.items():
            self.assertEqual(par["euler"], 2, nombre)
            self.assertEqual(par["dual_nodos"], par["caras"], nombre)
            self.assertEqual(par["caras"], 2 - par["nodos"]
                             + len(par["aristas"]), nombre)

    def test_ordenes_publicados(self):
        self.assertEqual(self.pares["Prisma3"]["orden"], 75)
        self.assertEqual(self.pares["Prisma4"]["orden"], 384)
        self.assertEqual(self.pares["Prisma5"]["orden"], 1805)

    def test_grupo_completo_de_los_duales(self):
        for nombre, par in self.pares.items():
            self.assertTrue(par["orden_igual"], nombre)
            self.assertTrue(par["grupo_igual"], nombre)
            self.assertTrue(par["exponente_igual"], nombre)
            self.assertNotEqual(par["estructura"], "trivial", nombre)

    def test_estructuras_columna_a_columna(self):
        esperado = {
            "Prisma3": "Z/5 + Z/15",
            "Prisma4": "Z/2 + Z/8 + Z/24",
            "Prisma5": "Z/19 + Z/95",
        }
        for nombre, estructura in esperado.items():
            self.assertEqual(self.pares[nombre]["estructura"], estructura,
                             nombre)
            self.assertEqual(self.pares[nombre]["estructura_dual"],
                             estructura, nombre)

    def test_el_prisma_de_cuatro_lados_es_el_cubo(self):
        control = self.informe["control"]
        self.assertEqual(control["cubo_orden"], 384)
        self.assertTrue(control["dual_igual_octaedro"])
        self.assertEqual(control["octaedro_estructura"],
                         "Z/2 + Z/8 + Z/24")

    def test_el_dual_de_un_prisma_es_una_bipiramide(self):
        for nombre, par in self.pares.items():
            self.assertTrue(par["perfil_bipiramide"], nombre)
            lados = len(par["aristas"]) // 3
            self.assertEqual(len(par["dual_aristas"]), 3 * lados, nombre)
            self.assertEqual(len(par["perfil_dual"]), lados + 2, nombre)

    def test_el_dual_del_prisma_triangular_es_k5_menos_una_arista(self):
        par = self.pares["Prisma3"]
        self.assertEqual(par["dual_nodos"], 5)
        aristas = {tuple(arista) for arista in par["dual_aristas"]}
        completas = {(i, j) for i in range(5) for j in range(i + 1, 5)}
        self.assertEqual(len(completas - aristas), 1)

    def test_el_trazador_rechaza_una_rotacion_mala(self):
        nodos, aristas, rotacion = _prisma(3)
        mala = dict(rotacion)
        mala[0] = list(reversed(rotacion[0]))
        caras = _caras(nodos, aristas, mala)
        self.assertNotEqual(nodos - len(aristas) + len(caras), 2)

    def test_caras_exige_los_vecinos_completos(self):
        nodos, aristas, rotacion = _prisma(3)
        truncada = {vertice: list(orden) for vertice, orden in rotacion.items()}
        truncada[0] = truncada[0][:-1]
        with self.assertRaises(ValueError):
            _caras(nodos, aristas, truncada)

    def test_la_guarda_rechaza_un_euler_falso(self):
        mutado = copy.deepcopy(self.informe)
        mutado["pares"][0]["euler"] = 1
        with self.assertRaises(AssertionError):
            _comprobar_dualidad_planar(mutado)

    def test_la_guarda_rechaza_un_grupo_separado(self):
        mutado = copy.deepcopy(self.informe)
        mutado["pares"][0]["grupo_igual"] = False
        with self.assertRaises(AssertionError):
            _comprobar_dualidad_planar(mutado)


class TestTorsionDesconexa(unittest.TestCase):
    """H_ZK_78: ``dim_Fp ker L = c + sum_r k_p(G_r)`` con ``c > 1``."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_torsion_desconexa()
        cls.familias = {familia["nombre"]: familia
                        for familia in cls.informe["familias"]}

    def test_familias_publicadas(self):
        self.assertEqual(self.informe["metodo"],
                         "torsion_componentes_desconexas")
        self.assertEqual(sorted(self.familias),
                         ["Cubo+K3", "K4+C6", "Pata+C4"])
        for familia in self.familias.values():
            self.assertEqual(familia["componentes"], 2)

    def test_identidad_en_todos_los_primos(self):
        for nombre, familia in self.familias.items():
            self.assertTrue(familia["identidad_global"], nombre)
            self.assertEqual(len(familia["modulares"]),
                             len(PRIMOS_TORSION), nombre)
            for fila in familia["modulares"]:
                self.assertEqual(fila["grados_libertad"],
                                 familia["componentes"] + sum(fila["saltos"]),
                                 "%s p=%d" % (nombre, fila["p"]))
                self.assertEqual(len(fila["saltos"]), 2, nombre)

    def test_tabla_de_grados(self):
        esperado = {
            ("K4+C6", 2): (5, [2, 1]),
            ("K4+C6", 3): (3, [0, 1]),
            ("Cubo+K3", 2): (5, [3, 0]),
            ("Cubo+K3", 3): (4, [1, 1]),
            ("Pata+C4", 2): (3, [0, 1]),
            ("Pata+C4", 3): (4, [2, 0]),
        }
        for (nombre, primo), (grados, saltos) in esperado.items():
            fila = next(entrada for entrada in self.familias[nombre]["modulares"]
                        if entrada["p"] == primo)
            self.assertEqual(fila["grados_libertad"], grados,
                             "%s p=%d" % (nombre, primo))
            self.assertEqual(fila["saltos"], saltos,
                             "%s p=%d" % (nombre, primo))

    def test_control_negativo_en_cinco(self):
        for nombre, familia in self.familias.items():
            fila = next(entrada for entrada in familia["modulares"]
                        if entrada["p"] == 5)
            self.assertEqual(fila["saltos"], [0, 0], nombre)
            self.assertEqual(fila["grados_libertad"], 2, nombre)

    def test_arboles_de_las_componentes(self):
        esperado = {
            "K4+C6": [16, 6],
            "Cubo+K3": [384, 3],
            "Pata+C4": [9, 4],
        }
        for nombre, arboles in esperado.items():
            partes = self.familias[nombre]["partes"]
            self.assertEqual([parte["arboles"] for parte in partes], arboles,
                             nombre)


class TestCorteV213(unittest.TestCase):
    """El ritual de corte: versión, recibo, verificador autónomo y CLI."""

    @classmethod
    def setUpClass(cls):
        from auditoria_fp.recibo import construir_recibo
        cls.recibo = construir_recibo()

    def test_version_y_esquema(self):
        import auditoria_fp
        from auditoria_fp.recibo import ESQUEMA
        self.assertEqual(auditoria_fp.__version__, "2.19.0")
        self.assertEqual(ESQUEMA, "auditoria-circuitos-fp/recibo-v219")
        self.assertEqual(self.recibo["version"], "2.19.0")
        self.assertEqual(self.recibo["esquema"], ESQUEMA)

    def test_recibo_lleva_las_dos_secciones(self):
        from auditoria_fp.recibo import verificar_recibo
        for seccion in ("dualidad_planar", "torsion_desconexa"):
            self.assertIn(seccion, self.recibo)
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_recibo_con_un_dual_alterado_no_verifica(self):
        from auditoria_fp.recibo import sellar, verificar_recibo
        mutado = copy.deepcopy(self.recibo)
        mutado["dualidad_planar"]["pares"][0]["caras"] += 1
        fallos = verificar_recibo(sellar(mutado))
        self.assertIn("dualidad_planar no recomputa", fallos)

    def test_verificador_autonomo_recomputa(self):
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             espacio)
        for seccion, funcion in (
                ("dualidad_planar", "v213_verificar_dualidad_planar"),
                ("torsion_desconexa", "v213_verificar_torsion_desconexa")):
            fallos = []
            espacio[funcion](self.recibo[seccion], fallos)
            self.assertEqual(fallos, [], seccion)

    def test_verificador_autonomo_detecta_un_salto_falso(self):
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             espacio)
        mutado = copy.deepcopy(self.recibo["torsion_desconexa"])
        mutado["familias"][0]["modulares"][0]["saltos"] = [0, 0]
        fallos = []
        espacio["v213_verificar_torsion_desconexa"](mutado, fallos)
        self.assertIn("torsion_desconexa: familias no recomputa", fallos)

    def test_cli_resume_las_dos_secciones(self):
        from auditoria_fp.cli import main
        salida = io.StringIO()
        with redirect_stdout(salida):
            codigo = main(["--auditar-torsion"])
        self.assertEqual(codigo, 0)
        texto = salida.getvalue()
        self.assertIn("planar Prisma3: V=6 E=9 F=5, tau=75", texto)
        self.assertIn("planar Prisma5: V=10 E=15 F=7, tau=1805", texto)
        self.assertIn("desconexa Cubo+K3: c=2, grados p=2: 5 = 2 + 3+0", texto)

    def test_cli_json_incluye_las_dos_secciones(self):
        from auditoria_fp.cli import main
        salida = io.StringIO()
        with redirect_stdout(salida):
            codigo = main(["--auditar-torsion", "K4", "--json"])
        self.assertEqual(codigo, 0)
        bloque = json.loads(salida.getvalue())
        self.assertEqual(len(bloque["planar"]["pares"]), 3)
        self.assertEqual(len(bloque["desconexa"]["familias"]), 3)


class TestGuardiaDocumentalV213(unittest.TestCase):
    """H_ZK_78: las dos tablas nuevas, celda por celda."""

    @classmethod
    def setUpClass(cls):
        cls.planar = auditar_dualidad_planar()
        cls.desconexa = auditar_torsion_desconexa()
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_secciones_presentes(self):
        teoria = self.textos["TEORIA_CIRCUITOS_FP.md"]
        self.assertIn("## 80. Dualidad planar de Cori–Rossin y componentes "
                      "desconexas (H_ZK_78)", teoria)
        self.assertIn("## 101. Recibo y verificación", teoria)
        self.assertIn("## 102. Hipótesis revisadas", teoria)
        self.assertIn("## 103. Fronteras", teoria)
        self.assertIn("## Dualidad planar de Cori–Rossin `v2.13.0`: H_ZK_78",
                      self.textos["README.md"])

    def test_tabla_planar(self):
        filas = []
        for par in self.planar["pares"]:
            filas.append(_fila([
                par["nombre"].replace("Prisma", "Prisma "),
                str(par["nodos"]),
                str(len(par["aristas"])),
                str(par["caras"]),
                str(par["orden"]),
                _latex_grupo(par["estructura"]),
                ETIQUETAS_DUAL[par["nombre"]],
                _latex_grupo(par["estructura_dual"]),
            ]))
        filas[1] = filas[1].replace("| Prisma 4 |", "| Prisma 4 (cubo) |")
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_tabla_desconexa(self):
        filas = []
        for familia in self.desconexa["familias"]:
            por_primo = {fila["p"]: fila for fila in familia["modulares"]}
            filas.append(_fila([
                "`%s`" % familia["nombre"],
                str(familia["componentes"]),
                str(por_primo[2]["grados_libertad"]),
                str(por_primo[3]["grados_libertad"]),
                str(por_primo[5]["grados_libertad"]),
                "+".join(str(valor) for valor in por_primo[2]["saltos"]),
            ]))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_prosa_del_corolario(self):
        teoria = _plano(self.textos["TEORIA_CIRCUITOS_FP.md"])
        self.assertIn("No es una hipótesis nueva", teoria)
        self.assertIn("el isomorfismo completo es un fenómeno de la dualidad "
                      "plana", teoria)
        readme = _plano(self.textos["README.md"])
        self.assertIn("La dualidad completa es un fenómeno de la planaridad",
                      readme)


if __name__ == "__main__":
    unittest.main()
