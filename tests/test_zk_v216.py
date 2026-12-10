"""Pruebas de H_ZK_85 a H_ZK_88 (ciclo v2.17.0).

Cubren las tres capas de sonoridad (H_ZK_85), el rétículo de interfaz
(H_ZK_86), la dualidad planar y la ley de unos (H_ZK_87), y el espectro
2-ádico del grupo crítico del hipercubo (H_ZK_88) con la SNF local y el
contraste con la SNF entera. Todas las comprobaciones son exactas: enteros y
cero ``float``.
"""

import copy
import os
import subprocess
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))
sys.path.insert(0, os.path.join(RAIZ, "tests"))

from auditoria_fp import hipercubo_sandpile as hs  # noqa: E402
from auditoria_fp import sonoridad_dof as sd  # noqa: E402
from auditoria_fp.recibo import (ESQUEMA, json_canonico,  # noqa: E402
                                 sellar)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

from _cache_recibo import recibo_cacheado  # noqa: E402


def _texto(nombre):
    with open(os.path.join(RAIZ, nombre), "r", encoding="utf-8") as archivo:
        return archivo.read()


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(clave) and _sin_float(valor)
                   for clave, valor in obj.items())
    if isinstance(obj, (list, tuple)):
        return all(_sin_float(valor) for valor in obj)
    return True


class TestEspectro2Adico(unittest.TestCase):
    """H_ZK_88: el espectro medido y su maximo siguen la formula."""

    ESPECTROS = {
        2: {0: 2, 2: 1},
        3: {0: 4, 1: 1, 3: 2},
        4: {0: 8, 1: 2, 3: 4, 5: 1},
        5: {0: 16, 1: 6, 3: 4, 4: 1, 6: 4},
        6: {0: 32, 1: 12, 2: 4, 3: 1, 5: 4, 6: 10},
        7: {0: 64, 1: 28, 2: 1, 4: 8, 5: 6, 6: 14, 7: 6},
        8: {0: 128, 1: 56, 2: 2, 4: 16, 5: 12, 6: 28, 7: 12, 10: 1},
    }

    def test_espectros_medidos(self):
        for d in range(2, 9):
            self.assertEqual(dict(hs.espectro_2_adico(d)),
                             self.ESPECTROS[d], "d=%d" % d)

    def test_numero_de_factores(self):
        for d in range(2, 9):
            espectro = hs.espectro_2_adico(d)
            self.assertEqual(sum(espectro.values()), 2 ** d - 1, "d=%d" % d)
            self.assertEqual(espectro.get(0, 0), 2 ** (d - 1), "d=%d" % d)

    def test_maximo_sigue_la_formula(self):
        for d in range(2, 9):
            self.assertEqual(max(hs.espectro_2_adico(d)),
                             hs.ley_dos_adic(d), "d=%d" % d)

    def test_ley_dos_adic_valores(self):
        self.assertEqual([hs.ley_dos_adic(d) for d in range(2, 13)],
                         [2, 3, 5, 6, 6, 7, 10, 11, 11, 11, 13])

    def test_valoracion(self):
        self.assertEqual(hs.valoracion(0, 2), 0)
        self.assertEqual(hs.valoracion(96, 2), 5)
        self.assertEqual(hs.valoracion(3465, 3), 2)
        self.assertEqual(hs.valoracion(3465, 5), 1)

    def test_aristas_hipercubo(self):
        for d in range(2, 6):
            aristas = hs.aristas_hipercubo(d)
            self.assertEqual(len(aristas), d * 2 ** (d - 1))
            self.assertEqual(len(set(aristas)), len(aristas))
            for u, v in aristas:
                self.assertNotEqual(u, v)
                self.assertEqual(bin(u ^ v).count("1"), 1)

    def test_matriz_y_base_triangular(self):
        for d in range(2, 6):
            matriz = hs.matriz_y_base(d)
            n = 1 << d
            for S in range(n):
                self.assertEqual(matriz[S][S], 2 * bin(S).count("1"))
                for T in range(n):
                    if T == S:
                        continue
                    if T & S == S and bin(T ^ S).count("1") == 1:
                        self.assertEqual(matriz[T][S], 1)
                    else:
                        self.assertEqual(matriz[T][S], 0)


class TestExponente(unittest.TestCase):
    """H_ZK_88: exponente medido, parte impar y leyes."""

    @classmethod
    def setUpClass(cls):
        cls.informes = {d: hs._informe_exponente(d)
                        for d in range(2, hs.D_MAX_EXPONENTE + 1)}

    def test_exponente_medido_coincide(self):
        for d, informe in self.informes.items():
            self.assertEqual(informe["exponente_medido"],
                             informe["exponente_predicho"], "d=%d" % d)

    def test_valores_medidos(self):
        esperado = {2: 4, 3: 24, 4: 96, 5: 960, 6: 960, 7: 13440}
        for d, valor in esperado.items():
            self.assertEqual(self.informes[d]["exponente_medido"], valor)

    def test_parte_impar(self):
        for d, informe in self.informes.items():
            self.assertEqual(informe["parte_impar_medida"],
                             informe["parte_impar_predicha"], "d=%d" % d)
        self.assertEqual(hs.factor_impar(10), 315)
        self.assertEqual(hs.factor_impar(11), 3465)
        self.assertEqual(hs.factor_impar(12), 3465)

    def test_factorizacion(self):
        for d in range(2, 13):
            exponente = hs.exponente_predicho(d)
            self.assertEqual(hs.valoracion(exponente, 2), hs.ley_dos_adic(d))
            self.assertEqual(exponente >> hs.valoracion(exponente, 2),
                             hs.factor_impar(d))

    def test_arboles(self):
        self.assertEqual(hs.arboles_hipercubo(2), 4)
        self.assertEqual(hs.arboles_hipercubo(3), 384)
        self.assertEqual(hs.arboles_hipercubo(4), 42467328)
        self.assertEqual(hs.arboles_hipercubo(5),
                         20776019874734407680)


class TestContrasteSmith(unittest.TestCase):
    """H_ZK_88: la SNF entera del laplaciano reducido coincide."""

    def test_orden_y_espectro(self):
        for d in range(2, hs.D_MAX_CONTRASTE + 1):
            informe = hs._informe_contraste(d)
            self.assertTrue(informe["coincide"], "d=%d" % d)
            self.assertEqual(informe["orden"], hs.arboles_hipercubo(d))
            self.assertEqual(
                dict(informe["espectro_smith"]),
                dict(hs.espectro_2_adico(d)), "d=%d" % d)

    def test_factores_invariantes_dos(self):
        self.assertEqual(hs._informe_contraste(2)["factores_invariantes"],
                         [1, 1, 4])


class TestAuditoriaCompleta(unittest.TestCase):
    """H_ZK_88: el bloque completo y sus predicciones."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = hs.auditar_hipercubo_sandpile()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_rangos(self):
        self.assertEqual(len(self.bloque["exponentes"]),
                         hs.D_MAX_EXPONENTE - 1)
        self.assertEqual(len(self.bloque["espectro_v2"]),
                         hs.D_MAX_ESPECTRO - 1)
        self.assertEqual(len(self.bloque["contraste_smith"]),
                         hs.D_MAX_CONTRASTE - 1)

    def test_predicciones(self):
        predichas = [(p["d"], p["v2"], p["parte_impar"], p["medido"])
                     for p in self.bloque["predicciones"]]
        self.assertEqual(predichas,
                         [(9, 11, 315, False), (10, 11, 315, False),
                          (11, 11, 3465, False), (12, 13, 3465, False)])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))


class TestSonoridadDof(unittest.TestCase):
    """H_ZK_85: tres capas y el testigo de combinacion."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = sd.auditar_sonoridad_dof()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_testigo_minimo(self):
        testigo = self.bloque["testigo_minimo"]
        self.assertEqual(testigo["factores_invariantes"], [1, 5])
        self.assertEqual(testigo["torsion"], [5])
        self.assertEqual(testigo["dof_Z"], 0)
        self.assertEqual(testigo["k_p"], 1)
        self.assertEqual(testigo["direccion"], [1, -2])
        self.assertEqual(testigo["Jv_mod_p"], [0, 0])
        r1, r2 = testigo["realizaciones"]
        self.assertEqual(r1["levantamientos"], 4)
        self.assertEqual(r2["levantamientos"], 0)
        self.assertFalse(any(r1["q_torsion"]))
        self.assertTrue(any(r2["q_torsion"]))

    def test_combinacion(self):
        combinacion = self.bloque["combinacion"]
        self.assertEqual(combinacion["k_p"], 2)
        self.assertEqual(combinacion["factores_invariantes"], [1, 1, 5, 5])
        filas = {fila["nombre"]: fila
                 for fila in combinacion["direcciones_observadas"]}
        self.assertEqual(filas["e0"]["levantamientos"], 0)
        self.assertEqual(filas["e1"]["levantamientos"], 0)
        self.assertEqual(filas["e0+e1"]["levantamientos"], 4)
        self.assertEqual(filas["e0-e1"]["levantamientos"], 0)
        self.assertEqual(combinacion["rayas_que_levantan"],
                         [[1, 3, 1, 3]])

    def test_identidad_cuadratica(self):
        for realizacion in self.bloque["testigo_minimo"]["realizaciones"]:
            self.assertTrue(realizacion["identidad_cuadratica"])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_direccion_fuera_del_nucleo(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["testigo_minimo"]["Jv_mod_p"] = [1, 0]
        with self.assertRaises(AssertionError):
            sd._comprobar_sonoridad_dof(mutado)


class TestReticuloInterfaz(unittest.TestCase):
    """H_ZK_86: torsion del pegado y frontera c_i contra k."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = sd.auditar_reticulo_interfaz()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_pares_y_coincidencias(self):
        self.assertEqual(self.bloque["pares"],
                         len(sd.CASOS_INTERFAZ) * sd.MUESTRAS_INTERFAZ)
        self.assertEqual(self.bloque["coincidencias"], self.bloque["pares"])
        self.assertEqual(self.bloque["violaciones_frontera"], 0)
        self.assertGreater(self.bloque["con_torsion"], 0)

    def test_frontera(self):
        for informe in self.bloque["configuraciones"]:
            k, p, m = informe["configuracion"]
            self.assertEqual(informe["c"], m - p)
            if k == 1 or informe["c"] >= k:
                self.assertEqual(informe["con_torsion"], 0)
                self.assertTrue(informe["frontera_libre"])
            else:
                self.assertEqual(informe["frontera_libre"], False)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_torsion_en_zona_libre(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["configuraciones"][0]["con_torsion"] = 1
        with self.assertRaises(AssertionError):
            sd._comprobar_reticulo_interfaz(mutado)


class TestDualidadUnos(unittest.TestCase):
    """H_ZK_87: torsion identica y ley de unos."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = sd.auditar_dualidad_unos()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_pares(self):
        pares = {par["grafo"]: par for par in self.bloque["pares"]}
        cubo = pares["Cubo"]
        self.assertEqual(cubo["torsion_grafo"], [2, 8, 24])
        self.assertEqual(cubo["torsion_dual"], [2, 8, 24])
        self.assertEqual(cubo["suma_unos"], cubo["E_menos_2k"])
        prisma = pares["Prisma3"]
        self.assertEqual(prisma["torsion_grafo"], [5, 15])
        self.assertEqual(prisma["torsion_dual"], [5, 15])
        self.assertEqual(prisma["suma_unos"], prisma["E_menos_2k"])

    def test_orden(self):
        for grafo in self.bloque["grafos"]:
            orden = 1
            for factor in grafo["factores_invariantes"]:
                orden *= factor
            self.assertEqual(orden, grafo["orden"])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_torsion_distinta(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["pares"][1]["torsion_dual"] = [1, 2, 8, 24]
        with self.assertRaises(AssertionError):
            sd._comprobar_dualidad_unos(mutado)


class TestVerificadorAutonomo(unittest.TestCase):
    """H_ZK_88: el texto autonomo recomputa el bloque."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             cls.espacio)

    def test_recomputa_el_bloque(self):
        esperado = self.espacio["v215_teoria_hipercubo_sandpile"]()
        self.assertEqual(esperado, self.recibo["hipercubo_sandpile"])

    def test_recomputa_sonoridad(self):
        esperado = self.espacio["v216_teoria_sonoridad_dof"]()
        self.assertEqual(esperado, self.recibo["sonoridad_dof"])

    def test_recomputa_reticulo(self):
        esperado = self.espacio["v216_teoria_reticulo_interfaz"]()
        self.assertEqual(esperado, self.recibo["reticulo_interfaz"])

    def test_recomputa_dualidad(self):
        esperado = self.espacio["v216_teoria_dualidad_unos"]()
        self.assertEqual(esperado, self.recibo["dualidad_unos"])

    def test_rechaza_levantamiento_alterado(self):
        mutado = copy.deepcopy(self.recibo["sonoridad_dof"])
        mutado["testigo_minimo"]["realizaciones"][0][
            "levantamientos"] = 0
        fallos = []
        self.espacio["v216_verificar_sonoridad_dof"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_frontera_alterada(self):
        mutado = copy.deepcopy(self.recibo["reticulo_interfaz"])
        mutado["configuraciones"][0]["con_torsion"] = 1
        fallos = []
        self.espacio["v216_verificar_reticulo_interfaz"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_torsion_dual_alterada(self):
        mutado = copy.deepcopy(self.recibo["dualidad_unos"])
        mutado["pares"][1]["torsion_dual"] = [1, 2, 8, 24]
        fallos = []
        self.espacio["v216_verificar_dualidad_unos"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_un_exponente_alterado(self):
        mutado = copy.deepcopy(self.recibo["hipercubo_sandpile"])
        mutado["exponentes"][0]["exponente_medido"] += 1
        fallos = []
        self.espacio["v215_verificar_hipercubo_sandpile"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_un_espectro_alterado(self):
        mutado = copy.deepcopy(self.recibo["hipercubo_sandpile"])
        mutado["espectro_v2"][0]["maximo_v2"] += 1
        fallos = []
        self.espacio["v215_verificar_hipercubo_sandpile"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_verificador_completo_sobre_el_recibo(self):
        with tempfile.TemporaryDirectory() as temporal:
            for nombre, contenido in (
                    ("recibo.json", json_canonico(self.recibo)),
                    ("verificador.py", TEXTO_VERIFICADOR_CIRCUITO)):
                with open(os.path.join(temporal, nombre), "w",
                          encoding="utf-8", newline="\n") as archivo:
                    archivo.write(contenido)
            entorno = dict(os.environ)
            entorno["PYTHONDONTWRITEBYTECODE"] = "1"
            proceso = subprocess.run(
                [sys.executable, "-B",
                 os.path.join(temporal, "verificador.py"),
                 os.path.join(temporal, "recibo.json")],
                cwd=temporal, env=entorno, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, universal_newlines=True)
            self.assertEqual(proceso.returncode, 0, proceso.stdout[-2000:])

    def test_recibo_resellado_con_bloque_alterado(self):
        from auditoria_fp.recibo import verificar_recibo
        mutado = copy.deepcopy(self.recibo)
        mutado["hipercubo_sandpile"]["predicciones"][2]["v2"] = 12
        mutado = sellar(mutado)
        fallos = verificar_recibo(mutado)
        self.assertTrue(any("hipercubo_sandpile" in fallo
                            for fallo in fallos))


class TestDocumentosV216(unittest.TestCase):
    """H_ZK_88: la tabla del bloque aparece en los dos documentos."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = recibo_cacheado()["hipercubo_sandpile"]
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_seccion_presente(self):
        self.assertIn("## 88. Espectro 2-ádico y exponente del hipercubo "
                      "(H_ZK_88)", self.textos["TEORIA_CIRCUITOS_FP.md"])
        self.assertIn("## Espectro 2-ádico y exponente del hipercubo "
                      "`v2.16.0`: H_ZK_88", self.textos["README.md"])

    def test_tabla_en_los_documentos(self):
        filas = []
        for informe in self.bloque["espectro_v2"]:
            d = informe["d"]
            exponente = hs.exponente_predicho(d)
            filas.append(
                "| %d | %d | %d | %d | %d | %d | %d | medido |" % (
                    d, 1 << d, informe["factores_ciclicos"],
                    informe["pares_no_triviales"], informe["maximo_v2"],
                    hs.factor_impar(d), exponente))
        for prediccion in self.bloque["predicciones"]:
            filas.append(
                "| %d | %d | %d | %d | %d | %d | %d | predicción |" % (
                    prediccion["d"], prediccion["vertices"],
                    2 ** prediccion["d"] - 1,
                    2 ** (prediccion["d"] - 1) - 1, prediccion["v2"],
                    prediccion["parte_impar"], prediccion["exponente"]))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_leyes_citadas(self):
        for nombre, texto in self.textos.items():
            for etiqueta in ("H_ZK_85", "H_ZK_86", "H_ZK_87", "H_ZK_88"):
                self.assertIn(etiqueta, texto, nombre)
            self.assertIn("2.20.0", texto)
            self.assertIn("auditoria-circuitos-fp/recibo-v220", texto)

    def test_secciones_nuevas(self):
        teoria = self.textos["TEORIA_CIRCUITOS_FP.md"]
        for seccion in ("## 85. Tres capas de sonoridad y grados de "
                        "libertad (H_ZK_85)",
                        "## 86. Rétículo de interfaz y frontera",
                        "## 87. Dualidad planar y ley de unos (H_ZK_87)"):
            self.assertIn(seccion, teoria)
        for seccion in ("## 104. Recibo y verificación",
                        "## 105. Hipótesis revisadas",
                        "## 106. Fronteras"):
            self.assertIn(seccion, teoria)


class TestCorteV216(unittest.TestCase):
    """El ritual de corte: version, esquema y bloque en el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_y_esquema(self):
        import auditoria_fp
        self.assertEqual(auditoria_fp.__version__, "2.20.0")
        self.assertEqual(ESQUEMA, "auditoria-circuitos-fp/recibo-v220")
        self.assertEqual(self.recibo["version"], "2.20.0")
        self.assertEqual(self.recibo["esquema"], ESQUEMA)

    def test_bloque_en_el_recibo(self):
        self.assertIn("hipercubo_sandpile", self.recibo)
        self.assertEqual(self.recibo["hipercubo_sandpile"],
                         hs.auditar_hipercubo_sandpile())

    def test_bloques_nuevos_en_el_recibo(self):
        constructores = {
            "sonoridad_dof": sd.auditar_sonoridad_dof,
            "reticulo_interfaz": sd.auditar_reticulo_interfaz,
            "dualidad_unos": sd.auditar_dualidad_unos,
        }
        for clave, constructor in constructores.items():
            self.assertIn(clave, self.recibo)
            self.assertEqual(self.recibo[clave], constructor(), clave)

    def test_estado_con_hitos_del_corte(self):
        from auditoria_fp.estado_progresivo import HITOS
        self.assertEqual(len(HITOS), 23)
        self.assertEqual(
            len(self.recibo["estado_progresivo"]["hitos"]), 23)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo["hipercubo_sandpile"]))
        self.assertTrue(_sin_float(self.recibo["sonoridad_dof"]))
        self.assertTrue(_sin_float(self.recibo["reticulo_interfaz"]))
        self.assertTrue(_sin_float(self.recibo["dualidad_unos"]))


if __name__ == "__main__":
    unittest.main()
