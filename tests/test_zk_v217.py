"""Pruebas de H_ZK_89 a H_ZK_91 (ciclo v2.17.0).

Cubren el solucionador exacto del cono isotropo (H_ZK_89), la holonomia de
ciclos de gadgets con el limite ``N = 3`` frente a ``N >= 4`` (H_ZK_90) y la
dualidad de matroides regulares no planares (H_ZK_91). Todas las
comprobaciones son exactas: enteros y cero ``float``.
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

from auditoria_fp import cono_isotropo as ci  # noqa: E402
from auditoria_fp import holonomia_gadgets as hg  # noqa: E402
from auditoria_fp import matroide_dual as md  # noqa: E402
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


class TestConoIsotropo(unittest.TestCase):
    """H_ZK_89: el mcd decide el levantamiento sin recorrer el campo."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = ci.auditar_cono_isotropo()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_primo_grande(self):
        grande = self.bloque["primo_grande"]
        self.assertEqual(grande["p"], (1 << 127) - 1)
        self.assertEqual(grande["grado_mcd"], 1)
        self.assertEqual(grande["raices_afines"], [1])
        self.assertEqual(grande["rayas_que_levantan"], 1)
        self.assertFalse(grande["enumera_el_campo"])

    def test_sin_levantamiento(self):
        sin = self.bloque["sin_levantamiento"]
        self.assertEqual(sin["grado_mcd"], 0)
        self.assertEqual(sin["rayas_que_levantan"], 0)
        self.assertFalse(sin["punto_infinito_levanta"])

    def test_plano_isotropo(self):
        nulo = self.bloque["plano_isotropo"]
        self.assertTrue(nulo["todas_nulas"])
        self.assertEqual(nulo["rayas_que_levantan"], nulo["rayas_totales"])

    def test_cuadratica_por_tonelli(self):
        cuadratica = self.bloque["cuadratica"]
        self.assertEqual(cuadratica["grado_mcd"], 2)
        self.assertEqual(cuadratica["raices_afines"], [1, 2])
        self.assertEqual(cuadratica["rayas_que_levantan"], 2)

    def test_tonelli_primitiva(self):
        for valor in range(11):
            raiz = ci._raiz_cuadrada_mod(valor, 11)
            if raiz is not None:
                self.assertEqual((raiz * raiz) % 11, valor)

    def test_raices_cuadraticas(self):
        self.assertEqual(ci._raices_cuadraticas(1, -3, 2, 5), [1, 2])
        self.assertEqual(ci._raices_cuadraticas(0, 1, -3, 7), [3])
        self.assertEqual(ci._raices_cuadraticas(1, 0, 1, 7), [])

    def test_coincide_con_la_enumeracion(self):
        p = ci.P_PEQUENO
        for A, B in ((ci.A_SIN_LEVANTAR, ci.B_SIN_LEVANTAR),
                     (ci.A_CUADRATICA, ci.B_CUADRATICA)):
            resuelto = ci.resolver_cono_isotropo(A, B, (1, 0), (0, 1), p)
            enumerado = ci.enumerar_cono_isotropo(A, B, p)
            self.assertEqual(enumerado["rayas"], p + 1)
            self.assertEqual(enumerado["levantan"],
                             resuelto["rayas_que_levantan"])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_primo_grande_alterado(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["primo_grande"]["rayas_que_levantan"] = 0
        with self.assertRaises(AssertionError):
            ci._comprobar_cono_isotropo(mutado)


class TestHolonomia(unittest.TestCase):
    """H_ZK_90: determinante universal y SNF solo canonica en N = 3."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = hg.auditar_holonomia_gadgets()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_determinante_formula(self):
        for caso in self.bloque["casos_n3"]:
            self.assertTrue(caso["det_coincide"], caso["alfa"])
            self.assertEqual(caso["det"], caso["det_formula"])

    def test_monodromio(self):
        degenerado = self.bloque["monodromio"]["degenerado"]
        no_degenerado = self.bloque["monodromio"]["no_degenerado"]
        self.assertEqual(degenerado["det"], 0)
        self.assertEqual(degenerado["snf"], [1, 1])
        self.assertEqual(no_degenerado["det"], 2)
        self.assertEqual(no_degenerado["snf"], [1, 1, 2])

    def test_barrido_n3_exhaustivo(self):
        barrido = self.bloque["barrido_n3"]
        self.assertEqual(barrido["total"], 4096)
        self.assertEqual(barrido["no_canonicos"], 0)
        self.assertEqual(barrido["canonicos"], 4096)

    def test_contraejemplo_n4(self):
        contra = self.bloque["caso_n4_contraejemplo"]
        self.assertEqual(contra["det"], 18)
        self.assertEqual(contra["snf"], [1, 1, 3, 6])
        self.assertFalse(contra["canonico"])

    def test_barrido_n4(self):
        barrido = self.bloque["barrido_n4"]
        self.assertEqual(barrido["total"], 240)
        self.assertEqual(barrido["no_canonicos"], 7)
        self.assertEqual(barrido["canonicos"], 233)

    def test_formula_cerrada(self):
        alfa = (2, 3, 2, 3)
        beta = (-3, -2, -3, -2)
        informe = hg._informe(alfa, beta)
        self.assertEqual(informe["det"], hg._formula(alfa, beta))
        self.assertEqual(informe["det"], 0)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_contraejemplo_alterado(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["caso_n4_contraejemplo"]["snf"] = [1, 1, 1, 18]
        with self.assertRaises(AssertionError):
            hg._comprobar_holonomia_gadgets(mutado)


class TestMatroideDual(unittest.TestCase):
    """H_ZK_91: torsion dual fuera del caso planar."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = md.auditar_matroide_dual()
        cls.grafos = {informe["nombre"]: informe
                      for informe in cls.bloque["grafos"]}

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_no_planares_certificados(self):
        self.assertEqual(set(self.bloque["no_planares"]),
                         {"K5", "K6", "K33", "K34"})
        for nombre in ("K5", "K6", "K33", "K34"):
            cota = self.grafos[nombre]["cota_euler"]
            self.assertTrue(cota["aplica"])
            self.assertFalse(cota["cumple"], nombre)

    def test_controles_planares(self):
        self.assertIn("K4", self.bloque["planares"])
        for nombre in self.bloque["planares"]:
            self.assertTrue(self.grafos[nombre]["cota_euler"]["cumple"])

    def test_k5_exacto(self):
        k5 = self.grafos["K5"]
        self.assertEqual(k5["snf_A"], [1, 5, 5, 5])
        self.assertEqual(k5["snf_B"], [1, 1, 1, 5, 5, 5])
        self.assertEqual(k5["torsion_A"], [5, 5, 5])
        self.assertEqual(k5["torsion_B"], [5, 5, 5])
        self.assertEqual(k5["tau"], 125)

    def test_k33_exacto(self):
        k33 = self.grafos["K33"]
        self.assertEqual(k33["snf_A"], [1, 1, 3, 3, 9])
        self.assertEqual(k33["snf_B"], [1, 3, 3, 9])
        self.assertEqual(k33["torsion_A"], [3, 3, 9])
        self.assertEqual(k33["torsion_B"], [3, 3, 9])
        self.assertEqual(k33["tau"], 81)

    def test_torsion_y_ley_de_unos(self):
        for nombre, informe in self.grafos.items():
            self.assertTrue(informe["torsion_dual"], nombre)
            self.assertTrue(informe["determinante_dual"], nombre)
            self.assertTrue(informe["involucion"], nombre)
            self.assertTrue(informe["ley_unos"], nombre)
            self.assertEqual(informe["unos_A"] + informe["unos_B"],
                             informe["aristas"] - 2
                             * informe["factores_no_triviales"], nombre)
            self.assertEqual(informe["rango_A"] + informe["rango_B"],
                             informe["aristas"], nombre)

    def test_muestreo(self):
        muestreo = self.bloque["muestreo"]
        self.assertEqual(muestreo["total"], md.MUESTRAS_MATROIDE)
        self.assertEqual(muestreo["fallos"], 0)
        self.assertGreater(muestreo["con_torsion"], 0)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_torsion_alterada(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["grafos"][1]["torsion_B"] = [5, 5]
        with self.assertRaises(AssertionError):
            md._comprobar_matroide_dual(mutado)


class TestVerificadorAutonomo(unittest.TestCase):
    """H_ZK_89 a H_ZK_91: el texto autonomo recomputa los bloques."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             cls.espacio)

    def test_recomputa_cono(self):
        esperado = self.espacio["v217_teoria_cono_isotropo"]()
        self.assertEqual(esperado, self.recibo["cono_isotropo"])

    def test_recomputa_holonomia(self):
        esperado = self.espacio["v217_teoria_holonomia"]()
        self.assertEqual(esperado, self.recibo["holonomia_gadgets"])

    def test_recomputa_matroide(self):
        esperado = self.espacio["v217_teoria_matroide_dual"]()
        self.assertEqual(esperado, self.recibo["matroide_dual"])

    def test_rechaza_cono_alterado(self):
        mutado = copy.deepcopy(self.recibo["cono_isotropo"])
        mutado["primo_grande"]["rayas_que_levantan"] = 0
        fallos = []
        self.espacio["v217_verificar_cono_isotropo"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_holonomia_alterada(self):
        mutado = copy.deepcopy(self.recibo["holonomia_gadgets"])
        mutado["caso_n4_contraejemplo"]["snf"] = [1, 1, 1, 18]
        fallos = []
        self.espacio["v217_verificar_holonomia"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_matroide_alterado(self):
        mutado = copy.deepcopy(self.recibo["matroide_dual"])
        mutado["grafos"][1]["torsion_B"] = [5, 5]
        fallos = []
        self.espacio["v217_verificar_matroide_dual"](mutado, fallos)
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
        mutado["matroide_dual"]["grafos"][1]["tau"] = 0
        mutado = sellar(mutado)
        fallos = verificar_recibo(mutado)
        self.assertTrue(any("matroide_dual" in fallo for fallo in fallos))


class TestDocumentosV217(unittest.TestCase):
    """H_ZK_89 a H_ZK_91: las secciones aparecen en los dos documentos."""

    @classmethod
    def setUpClass(cls):
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_secciones_en_la_teoria(self):
        teoria = self.textos["TEORIA_CIRCUITOS_FP.md"]
        for seccion in (
                "## 89. Solucionador exacto del cono isótropo (H_ZK_89)",
                "## 90. Holonomía de ciclos de gadgets y torsión cíclica "
                "(H_ZK_90)",
                "## 91. Dualidad de matroides regulares no planares "
                "(H_ZK_91)",
                "## 104. Recibo y verificación",
                "## 105. Hipótesis revisadas",
                "## 106. Fronteras"):
            self.assertIn(seccion, teoria)

    def test_secciones_en_el_readme(self):
        readme = self.textos["README.md"]
        for seccion in ("## Cono isótropo exacto `v2.17.0`: H_ZK_89",
                        "## Holonomía de gadgets y torsión cíclica "
                        "`v2.17.0`: H_ZK_90",
                        "## Dualidad de matroides no planares "
                        "`v2.17.0`: H_ZK_91"):
            self.assertIn(seccion, readme)

    def test_leyes_citadas(self):
        for nombre, texto in self.textos.items():
            for etiqueta in ("H_ZK_89", "H_ZK_90", "H_ZK_91"):
                self.assertIn(etiqueta, texto, nombre)
            self.assertIn("2.20.0", texto)
            self.assertIn("auditoria-circuitos-fp/recibo-v220", texto)


class TestCorteV217(unittest.TestCase):
    """El ritual de corte: version, esquema y bloques en el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_y_esquema(self):
        import auditoria_fp
        self.assertEqual(auditoria_fp.__version__, "2.20.0")
        self.assertEqual(ESQUEMA, "auditoria-circuitos-fp/recibo-v220")
        self.assertEqual(self.recibo["version"], "2.20.0")
        self.assertEqual(self.recibo["esquema"], ESQUEMA)

    def test_bloques_nuevos_en_el_recibo(self):
        constructores = {
            "cono_isotropo": ci.auditar_cono_isotropo,
            "holonomia_gadgets": hg.auditar_holonomia_gadgets,
            "matroide_dual": md.auditar_matroide_dual,
        }
        for clave, constructor in constructores.items():
            self.assertIn(clave, self.recibo)
            self.assertEqual(self.recibo[clave], constructor(), clave)

    def test_estado_con_hitos_del_corte(self):
        from auditoria_fp.estado_progresivo import HITOS
        self.assertEqual(len(HITOS), 23)
        self.assertEqual(
            len(self.recibo["estado_progresivo"]["hitos"]), 23)
        etiquetas = [hito[0] for hito in HITOS]
        for etiqueta in ("H_ZK_95", "H_ZK_96", "H_ZK_97"):
            self.assertIn(etiqueta, etiquetas)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo["cono_isotropo"]))
        self.assertTrue(_sin_float(self.recibo["holonomia_gadgets"]))
        self.assertTrue(_sin_float(self.recibo["matroide_dual"]))


if __name__ == "__main__":
    unittest.main()
