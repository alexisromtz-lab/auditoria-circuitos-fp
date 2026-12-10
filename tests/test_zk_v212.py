"""Pruebas de H_ZK_74, H_ZK_75 y H_ZK_76 (ciclo v2.17.0).

Cubren la identidad ``dim_Fp ker L = c(G) + k_p`` en once gráficas y seis
primos, su corolario ``nul_p > c(G) iff p | tau(G)``, el refinamiento
``k_p <= v_p(tau)`` —estricto en el cubo— , la coincidencia del grupo crítico
completo en los pares duales platónicos, el contraejemplo pata/``C9``
(``tau = 9`` y grupos distintos) y la conjetura del exponente frente al grupo
de rotaciones, que se cumple en ``4/5`` sólidos y falla en el tetraedro.

La guardia documental reconstruye cada fila de las cuatro tablas desde el
informe calculado y exige que aparezca literalmente en ``README.md`` y en
``TEORIA_CIRCUITOS_FP.md``: una celda mal transcrita rompe la suite.

En este mismo ciclo se suma ``H_ZK_77``: las filas de la transformación de
Smith como leyes de conservación mod ``p``, el certificado de preimagen
entera y el testigo de ``K4`` que satisface las leyes sin ser alcanzable
(aunque su doble sí lo es).
"""

import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.torsion_platonicos import (  # noqa: E402
    MULTIPLOS_OBJETIVOS, PRIMOS_TORSION, ROTACIONES_PLATONICAS,
    auditar_exponente_simetria, auditar_obstruccion, auditar_torsion_calibre,
    auditar_torsion_dual, grupo_critico, leyes_conservacion)

GRAFICAS = ("K4", "C3", "C4", "K13", "W", "Pata", "Tetraedro", "Cubo",
            "Octaedro", "Dodecaedro", "Icosaedro")

BARRA = chr(92)


def _tex(texto):
    """Envuelve en delimitadores de LaTeX tal como los usan las tablas."""
    return BARRA + "(" + texto + BARRA + ")"


ETIQUETAS = {
    "K4": _tex("K_4"),
    "C3": _tex("C_3"),
    "C4": _tex("C_4"),
    "K13": _tex("K_{1,3}"),
    "W": _tex("W"),
    "Pata": "Pata",
    "Tetraedro": "Tetraedro",
    "Cubo": "Cubo",
    "Octaedro": "Octaedro",
    "Dodecaedro": "Dodecaedro",
    "Icosaedro": "Icosaedro",
}


def _latex_grupo(estructura):
    """``"Z/4 + Z/4"`` -> ``"\\(\\mathbb Z/4+\\mathbb Z/4\\)"``."""
    if estructura == "trivial":
        return "trivial"
    partes = [parte.strip() for parte in estructura.split(" + ")]
    return _tex("+".join(BARRA + "mathbb " + parte for parte in partes))


def _fila(celdas):
    return "| " + " | ".join(celdas) + " |"


def _plano(texto):
    """Colapsa los saltos de línea de Markdown a un espacio simple."""
    return " ".join(texto.split())


def _texto(nombre):
    with open(os.path.join(RAIZ, nombre), "r", encoding="utf-8") as archivo:
        return archivo.read()


class TestTorsionCalibre(unittest.TestCase):
    """H_ZK_74: la identidad que une grados de libertad y torsión."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_torsion_calibre()
        cls.grafos = cls.informe["grafos"]

    def test_grafos_publicados(self):
        self.assertEqual(self.informe["metodo"], "torsion_calibre_unificada")
        self.assertEqual(self.informe["campo"], "int")
        self.assertEqual(list(self.informe["primos"]), list(PRIMOS_TORSION))
        self.assertEqual(set(self.grafos), set(GRAFICAS))

    def test_identidad_global(self):
        for nombre, informe in self.grafos.items():
            self.assertTrue(informe["identidad_global"], nombre)
            self.assertTrue(informe["criterio_global"], nombre)
            self.assertTrue(informe["refinamiento_global"], nombre)
            self.assertEqual(informe["componentes"], 1, nombre)
            self.assertEqual(len(informe["modulares"]),
                             len(PRIMOS_TORSION), nombre)

    def test_grados_de_libertad_columna_a_columna(self):
        esperado = {
            ("K4", 2): 3, ("K4", 3): 1, ("C3", 3): 2, ("C4", 2): 2,
            ("K13", 2): 1, ("W", 2): 2, ("Pata", 3): 3,
            ("Cubo", 2): 4, ("Cubo", 3): 2, ("Octaedro", 2): 4,
            ("Dodecaedro", 2): 6, ("Dodecaedro", 3): 5,
            ("Dodecaedro", 5): 4, ("Icosaedro", 5): 4,
        }
        for (nombre, primo), valor in esperado.items():
            fila = next(entrada for entrada in self.grafos[nombre]["modulares"]
                        if entrada["p"] == primo)
            self.assertEqual(fila["grados_libertad"], valor,
                             "%s en p=%d" % (nombre, primo))
            self.assertEqual(fila["calibre"], 1)

    def test_nulidad_baja_al_calibre_sin_torsion(self):
        arbol = self.grafos["K13"]
        self.assertEqual(arbol["arboles"], 1)
        self.assertEqual(arbol["estructura"], "trivial")
        for fila in arbol["modulares"]:
            self.assertEqual(fila["grados_libertad"], 1)
            self.assertEqual(fila["factores_torsionados"], 0)
            self.assertFalse(fila["detecta_torsion"])

    def test_salto_cuenta_factores_no_valoracion(self):
        cubo = self.grafos["Cubo"]
        dos = next(entrada for entrada in cubo["modulares"]
                   if entrada["p"] == 2)
        self.assertEqual(dos["factores_torsionados"], 3)
        self.assertEqual(dos["valoracion_orden"], 7)
        self.assertFalse(dos["factor_igual_a_valoracion"])
        self.assertEqual(dos["grados_libertad"], 4)
        for nombre, informe in self.grafos.items():
            for fila in informe["modulares"]:
                self.assertLessEqual(fila["factores_torsionados"],
                                     fila["valoracion_orden"], nombre)

    def test_el_tetraedro_es_k4(self):
        tetraedro = self.grafos["Tetraedro"]
        cuaternario = self.grafos["K4"]
        self.assertEqual(tetraedro["factores_invariantes"],
                         cuaternario["factores_invariantes"])
        self.assertEqual(tetraedro["arboles"], cuaternario["arboles"])
        self.assertEqual(tetraedro["laplaciano"], cuaternario["laplaciano"])

    def test_laplaciano_de_k4(self):
        laplaciano = self.grafos["K4"]["laplaciano"]
        self.assertEqual(laplaciano,
                         [[3, -1, -1, -1], [-1, 3, -1, -1],
                          [-1, -1, 3, -1], [-1, -1, -1, 3]])
        for fila in laplaciano:
            self.assertEqual(sum(fila), 0)

    def test_identidades_en_los_primos(self):
        for nombre, informe in self.grafos.items():
            for fila in informe["modulares"]:
                self.assertEqual(
                    fila["grados_libertad"],
                    fila["calibre"] + fila["factores_torsionados"],
                    "%s p=%d" % (nombre, fila["p"]))
                self.assertEqual(fila["detecta_torsion"],
                                 fila["divide_arboles"],
                                 "%s p=%d" % (nombre, fila["p"]))


class TestTorsionDual(unittest.TestCase):
    """H_ZK_75: el grupo crítico de los pares duales."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_torsion_dual()

    def test_tres_pares(self):
        self.assertEqual(self.informe["metodo"], "torsion_dual_platonica")
        self.assertEqual(len(self.informe["pares"]), 3)
        for par in self.informe["pares"]:
            self.assertTrue(par["orden_igual"],
                            "%s/%s" % (par["izquierda"], par["derecha"]))
            self.assertTrue(par["grupo_igual"],
                            "%s/%s" % (par["izquierda"], par["derecha"]))
            self.assertTrue(par["exponente_igual"])

    def test_par_autodual_trivial(self):
        primero = self.informe["pares"][0]
        self.assertEqual(primero["izquierda"], "Tetraedro")
        self.assertEqual(primero["derecha"], "Tetraedro")
        self.assertTrue(primero["autodual"])

    def test_blindaje_del_cubo_y_del_dodecaedro(self):
        pares = {(par["izquierda"], par["derecha"]): par
                 for par in self.informe["pares"]}
        cubo = pares[("Cubo", "Octaedro")]
        self.assertEqual(cubo["grupo_izquierda"], "Z/2 + Z/8 + Z/24")
        self.assertEqual(cubo["grupo_derecha"], "Z/2 + Z/8 + Z/24")
        self.assertEqual(cubo["arboles_izquierda"], 384)
        dodecaedro = pares[("Dodecaedro", "Icosaedro")]
        self.assertEqual(dodecaedro["grupo_izquierda"],
                         "Z/2 + Z/12 + Z/60 + Z/60 + Z/60")
        self.assertEqual(dodecaedro["grupo_derecha"],
                         "Z/2 + Z/12 + Z/60 + Z/60 + Z/60")
        self.assertEqual(dodecaedro["arboles_izquierda"], 5184000)

    def test_contraejemplo_del_orden(self):
        contraejemplo = self.informe["contraejemplo"]
        self.assertTrue(contraejemplo["orden_igual"])
        self.assertFalse(contraejemplo["grupo_igual"])
        self.assertEqual(contraejemplo["grupo_pata"]["orden"], 9)
        self.assertEqual(contraejemplo["grupo_c9"]["orden"], 9)
        self.assertEqual(contraejemplo["grupo_pata"]["estructura"],
                         "Z/3 + Z/3")
        self.assertEqual(contraejemplo["grupo_c9"]["estructura"], "Z/9")
        self.assertEqual(contraejemplo["grupo_pata"]["exponente"], 3)
        self.assertEqual(contraejemplo["grupo_c9"]["exponente"], 9)


class TestExponenteSimetria(unittest.TestCase):
    """H_ZK_76: exponente del jacobiano frente al grupo de rotaciones."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_exponente_simetria()

    def test_cuatro_de_cinco(self):
        self.assertEqual(self.informe["total"], 5)
        self.assertEqual(self.informe["cumplen"], 4)
        self.assertFalse(self.informe["es_ley"])

    def test_tetraedro_refuta_la_conjetura(self):
        solidos = {fila["solido"]: fila for fila in self.informe["solidos"]}
        tetraedro = solidos["Tetraedro"]
        self.assertFalse(tetraedro["cumple"])
        self.assertEqual(tetraedro["exponente"], 4)
        self.assertEqual(tetraedro["rotaciones"], 12)
        self.assertEqual(tetraedro["cociente"], 3)

    def test_solidos_de_orden_veinticuatro_y_sesenta(self):
        solidos = {fila["solido"]: fila for fila in self.informe["solidos"]}
        for nombre in ("Cubo", "Octaedro"):
            self.assertEqual(solidos[nombre]["exponente"], 24)
            self.assertTrue(solidos[nombre]["cumple"])
        for nombre in ("Dodecaedro", "Icosaedro"):
            self.assertEqual(solidos[nombre]["exponente"], 60)
            self.assertTrue(solidos[nombre]["cumple"])
        self.assertEqual(ROTACIONES_PLATONICAS["Tetraedro"], 12)


class TestGrupoCritico(unittest.TestCase):
    """El grupo crítico como primitiva reutilizable."""

    def test_ciclo_de_nueve(self):
        grupo = grupo_critico(9, [(i, (i + 1) % 9) for i in range(9)])
        self.assertEqual(grupo["orden"], 9)
        self.assertEqual(grupo["estructura"], "Z/9")
        self.assertEqual(grupo["factores_no_triviales"], [9])
        self.assertEqual(grupo["exponente"], 9)

    def test_k4(self):
        aristas = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        grupo = grupo_critico(4, aristas)
        self.assertEqual(grupo["orden"], 16)
        self.assertEqual(grupo["estructura"], "Z/4 + Z/4")
        self.assertEqual(grupo["exponente"], 4)

    def test_rechaza_desconexa(self):
        with self.assertRaises(ValueError):
            grupo_critico(4, [(0, 1), (2, 3)])


class TestGuardiaDocumentalV212(unittest.TestCase):
    """H_ZK_74..H_ZK_76: las cuatro tablas nuevas, celda por celda."""

    @classmethod
    def setUpClass(cls):
        cls.calibre = auditar_torsion_calibre()
        cls.dual = auditar_torsion_dual()
        cls.exponente = auditar_exponente_simetria()
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_secciones_presentes(self):
        teoria = self.textos["TEORIA_CIRCUITOS_FP.md"]
        self.assertIn("## 76. Unificación calibre–torsión (H_ZK_74)", teoria)
        self.assertIn("## 77. Torsión de los duales platónicos (H_ZK_75)",
                      teoria)
        self.assertIn("## 78. Exponente del jacobiano y grupo de rotaciones "
                      "(H_ZK_76)", teoria)
        self.assertIn("## 79. Dualidad calibre–obstrucción: las leyes mod p "
                      "(H_ZK_77)", teoria)
        self.assertIn("## 101. Recibo y verificación", teoria)
        self.assertIn("## 102. Hipótesis revisadas", teoria)
        self.assertIn("## 103. Fronteras", teoria)
        readme = self.textos["README.md"]
        for etiqueta in ("H_ZK_74", "H_ZK_75", "H_ZK_76", "H_ZK_77"):
            self.assertIn(etiqueta, readme)
            self.assertIn("`v2.17.0`", readme)

    def test_tabla_de_grados_de_libertad(self):
        filas = []
        for nombre in GRAFICAS:
            informe = self.calibre["grafos"][nombre]
            modulares = {entrada["p"]: entrada["grados_libertad"]
                         for entrada in informe["modulares"]}
            filas.append(_fila([
                ETIQUETAS[nombre],
                str(informe["nodos"]),
                str(informe["arboles"]),
                _latex_grupo(informe["estructura"]),
                str(modulares[2]),
                str(modulares[3]),
                str(modulares[5]),
                str(modulares[7]),
                str(informe["componentes"]),
                "sí",
            ]))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_tabla_de_refinamiento(self):
        filas = []
        for nombre in GRAFICAS:
            for entrada in self.calibre["grafos"][nombre]["modulares"]:
                if not entrada["divide_arboles"]:
                    continue
                filas.append(_fila([
                    ETIQUETAS[nombre],
                    str(entrada["p"]),
                    str(entrada["factores_torsionados"]),
                    str(entrada["valoracion_orden"]),
                    "sí" if entrada["factor_igual_a_valoracion"] else "no",
                ]))
        self.assertEqual(len(filas), 16)
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_tabla_dual(self):
        filas = []
        for par in self.dual["pares"]:
            filas.append(_fila([
                "%s / %s" % (par["izquierda"], par["derecha"]),
                str(par["arboles_izquierda"]),
                _latex_grupo(par["grupo_izquierda"]),
                _latex_grupo(par["grupo_derecha"]),
                str(par["exponente_izquierda"]),
                "sí (autodual)" if par["autodual"] else "sí",
            ]))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_tabla_de_exponente(self):
        filas = []
        for entrada in self.exponente["solidos"]:
            filas.append(_fila([
                entrada["solido"],
                _latex_grupo(entrada["estructura"]),
                str(entrada["exponente"]),
                str(entrada["rotaciones"]),
                "sí" if entrada["cumple"] else "no",
            ]))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_fronteras_declaran_los_limites(self):
        teoria = _plano(self.textos["TEORIA_CIRCUITOS_FP.md"])
        self.assertIn("se publica para gráficas **conexas**", teoria)
        self.assertIn("no como teorema sobre todos los pares planos", teoria)
        self.assertIn("refutada en el tetraedro", teoria)


class TestObstruccion(unittest.TestCase):
    """H_ZK_77: leyes mod p y certificado de preimagen entera."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_obstruccion()
        cls.grafos = cls.informe["grafos"]

    def test_totales_del_corpus(self):
        self.assertEqual(self.informe["metodo"],
                         "obstruccion_conservacion_modular")
        self.assertEqual(self.informe["leyes_total"], 41)
        self.assertEqual(self.informe["objetivos_total"], 384)
        self.assertEqual(self.informe["discrepancias_total"], 23)
        self.assertEqual(self.informe["libres_de_cuadrados"], 3)
        self.assertEqual(self.informe["multiplos"], MULTIPLOS_OBJETIVOS)
        self.assertEqual(set(self.grafos), set(GRAFICAS))

    def test_leyes_por_grafica(self):
        esperado = {
            "K4": 2, "C3": 1, "C4": 1, "K13": 0, "W": 1, "Pata": 2,
            "Tetraedro": 2, "Cubo": 4, "Octaedro": 4, "Dodecaedro": 12,
            "Icosaedro": 12,
        }
        for nombre, valor in esperado.items():
            self.assertEqual(self.grafos[nombre]["leyes"], valor, nombre)
        total = sum(informe["leyes"] for informe in self.grafos.values())
        self.assertEqual(total, 41)

    def test_toda_ley_anula_el_reducido(self):
        for nombre in GRAFICAS:
            leyes = leyes_conservacion(
                *self._grafica(nombre))["leyes"]
            self.assertEqual(len(leyes), self.grafos[nombre]["leyes"])
            for ley in leyes:
                self.assertTrue(ley["anula"], "%s p=%d"
                                % (nombre, ley["primo"]))
                self.assertEqual(ley["divisor"] % ley["primo"], 0)
                self.assertTrue(any(ley["fila"]))

    def _grafica(self, nombre):
        from auditoria_fp.tutte import GRAFOS, GRAFOS_PLATONICOS
        grafo = GRAFOS[nombre] if nombre in GRAFOS else GRAFOS_PLATONICOS[nombre]
        return grafo["nodos"], [tuple(arista) for arista in grafo["aristas"]]

    def test_exacto_implica_ley(self):
        for nombre, informe in self.grafos.items():
            self.assertTrue(informe["exacto_implica_ley"], nombre)

    def test_completitud_equivale_a_libre_de_cuadrados(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(informe["ley_implica_exacto"],
                             informe["libre_cuadrados"], nombre)
            if informe["libre_cuadrados"]:
                self.assertEqual(informe["discrepancias"], 0, nombre)
            else:
                self.assertGreater(informe["discrepancias"], 0, nombre)
        libres = [nombre for nombre, informe in self.grafos.items()
                  if informe["libre_cuadrados"]]
        self.assertEqual(sorted(libres), ["C3", "K13", "Pata"])

    def test_discordancias_por_grafica(self):
        esperado = {
            "K4": 4, "C3": 0, "C4": 2, "K13": 0, "W": 3, "Pata": 0,
            "Tetraedro": 4, "Cubo": 4, "Octaedro": 4, "Dodecaedro": 1,
            "Icosaedro": 1,
        }
        for nombre, valor in esperado.items():
            self.assertEqual(self.grafos[nombre]["discrepancias"], valor,
                             nombre)
            self.assertEqual(self.grafos[nombre]["objetivos"],
                             MULTIPLOS_OBJETIVOS
                             * len(self.grafos[nombre]["factores_invariantes"]))

    def test_testigo_de_k4(self):
        testigo = self.informe["testigo"]
        self.assertEqual(testigo["grafo"], "K4")
        self.assertEqual(testigo["factores_invariantes"], [1, 4, 4])
        self.assertEqual(testigo["objetivo"], [0, 2, -2])
        self.assertEqual(testigo["imagen"], [0, 2, 0])
        self.assertTrue(testigo["leyes_satisfechas"])
        self.assertEqual(testigo["doble"], [0, 4, -4])
        self.assertEqual(testigo["imagen_doble"], [0, 4, 0])
        self.assertTrue(testigo["doble_solubles"])
        self.assertEqual(len(testigo["leyes"]), 2)
        for ley in testigo["leyes"]:
            self.assertEqual(ley["primo"], 2)
            producto = sum(fila * valor for fila, valor in
                           zip(ley["fila"], testigo["objetivo"]))
            self.assertEqual(producto % ley["primo"], 0)

    def test_leyes_rechazan_grafica_desconexa(self):
        with self.assertRaises(ValueError):
            leyes_conservacion(4, [(0, 1), (2, 3)])


class TestGuardiaDocumentalObstruccion(unittest.TestCase):
    """H_ZK_77: las dos tablas nuevas, celda por celda."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_obstruccion()
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_tabla_de_leyes(self):
        filas = []
        for nombre in GRAFICAS:
            informe = self.informe["grafos"][nombre]
            filas.append(_fila([
                ETIQUETAS[nombre],
                _latex_grupo(informe["estructura"]),
                str(informe["leyes"]),
                str(informe["objetivos"]),
                str(informe["discrepancias"]),
                "sí" if informe["ley_implica_exacto"] else "no",
            ]))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_tabla_del_testigo(self):
        testigo = self.informe["testigo"]
        factores = testigo["factores_invariantes"]

        def tupla(valores):
            return "(" + ", ".join(str(valor) for valor in valores) + ")"

        def fila_de(objetivo, imagen, preimagen):
            productos = [
                sum(ley["fila"][k] * objetivo[k]
                    for k in range(len(objetivo))) % ley["primo"]
                for ley in testigo["leyes"]]
            divisible = all(imagen[i] % factores[i] == 0
                            for i in range(len(imagen)))
            return _fila([tupla(objetivo), tupla(imagen),
                          "sí" if divisible else "no"]
                         + [str(producto) for producto in productos]
                         + [preimagen])

        filas = [
            fila_de(testigo["objetivo"], testigo["imagen"], "no"),
            fila_de(testigo["doble"], testigo["imagen_doble"],
                    "sí" if testigo["doble_solubles"] else "no"),
        ]
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_recuentos_en_prosa(self):
        frase = (_tex("384") + " objetivos, " + _tex("41") + " leyes y "
                 + _tex("23") + " discrepancias")
        for nombre, texto in self.textos.items():
            self.assertIn(frase, _plano(texto), nombre)

    def test_frontera_declarada(self):
        teoria = _plano(self.textos["TEORIA_CIRCUITOS_FP.md"])
        self.assertIn("la ceguera está demostrada para", teoria)
        self.assertIn("no un teorema de densidad", teoria)


class TestCorteV212(unittest.TestCase):
    """El ritual de corte: version, recibo, verificador autonomo y CLI."""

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

    def test_recibo_lleva_las_cuatro_secciones(self):
        from auditoria_fp.recibo import verificar_recibo
        for seccion in ("torsion_calibre", "torsion_dual",
                        "exponente_simetria", "torsion_obstruccion"):
            self.assertIn(seccion, self.recibo)
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_recibo_sin_una_seccion_no_verifica(self):
        from auditoria_fp.recibo import sellar, verificar_recibo
        mutado = dict(self.recibo)
        del mutado["torsion_obstruccion"]
        fallos = verificar_recibo(sellar(mutado))
        self.assertIn("torsion_obstruccion no recomputa", fallos)

    def test_recibo_con_una_ley_alterada_no_verifica(self):
        import copy
        from auditoria_fp.recibo import sellar, verificar_recibo
        mutado = copy.deepcopy(self.recibo)
        mutado["torsion_obstruccion"]["leyes_total"] += 1
        fallos = verificar_recibo(sellar(mutado))
        self.assertIn("torsion_obstruccion no recomputa", fallos)

    def test_verificador_autonomo_recomputa(self):
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             espacio)
        pares = (("torsion_calibre", "v212_verificar_torsion_calibre"),
                 ("torsion_dual", "v212_verificar_torsion_dual"),
                 ("exponente_simetria",
                  "v212_verificar_exponente_simetria"),
                 ("torsion_obstruccion",
                  "v212_verificar_torsion_obstruccion"))
        for seccion, funcion in pares:
            fallos = []
            espacio[funcion](self.recibo[seccion], fallos)
            self.assertEqual(fallos, [], seccion)

    def test_verificador_autonomo_detecta_una_ley_falsa(self):
        import copy
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             espacio)
        mutado = copy.deepcopy(self.recibo["torsion_obstruccion"])
        mutado["grafos"]["K4"]["leyes"] = 3
        fallos = []
        espacio["v212_verificar_torsion_obstruccion"](mutado, fallos)
        self.assertTrue(fallos)
        self.assertIn("torsion_obstruccion: grafos no recomputa", fallos)

    def test_cli_audita_una_grafica(self):
        import io
        from contextlib import redirect_stdout
        from auditoria_fp.cli import main
        salida = io.StringIO()
        with redirect_stdout(salida):
            codigo = main(["--auditar-torsion", "K4"])
        self.assertEqual(codigo, 0)
        texto = salida.getvalue()
        self.assertIn("K4: Z/4 + Z/4, tau=16, leyes=2", texto)
        self.assertIn("p=2: grados=3 calibre=1 torsion=2", texto)

    def test_cli_recorre_el_corpus(self):
        import io
        from contextlib import redirect_stdout
        from auditoria_fp.cli import main
        salida = io.StringIO()
        with redirect_stdout(salida):
            codigo = main(["--auditar-torsion"])
        self.assertEqual(codigo, 0)
        texto = salida.getvalue()
        self.assertIn("leyes totales=41, objetivos=384, discrepancias=23",
                      texto)
        self.assertIn("exponente frente a rotaciones: 4/5", texto)
        for etiqueta in GRAFICAS:
            self.assertIn(etiqueta + ":", texto)

    def test_cli_rechaza_grafica_desconocida(self):
        import io
        from contextlib import redirect_stdout
        from auditoria_fp.cli import main
        salida = io.StringIO()
        with redirect_stdout(salida):
            codigo = main(["--auditar-torsion", "NoExiste"])
        self.assertEqual(codigo, 1)
        self.assertIn("grafica desconocida", salida.getvalue())

    def test_cli_json_es_canonico(self):
        import io
        import json
        from contextlib import redirect_stdout
        from auditoria_fp.cli import main
        salida = io.StringIO()
        with redirect_stdout(salida):
            codigo = main(["--auditar-torsion", "Cubo", "--json"])
        self.assertEqual(codigo, 0)
        bloque = json.loads(salida.getvalue())
        self.assertEqual(bloque["calibre"]["grafos"]["Cubo"]["arboles"],
                         384)
        self.assertEqual(bloque["obstruccion"]["leyes_total"], 41)


if __name__ == "__main__":
    unittest.main()
