"""Tests exactos de H_ZK_PORT_3.

Solo int/Fraction. Sin float, sin reloj, sin red.
"""

import json
import os
import sys
import unittest
from fractions import Fraction

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_cuerpos as pc


PRIMOS = {
    "M31": (1 << 31) - 1,
    "BabyBear": (1 << 31) - (1 << 27) + 1,
    "Goldilocks": (1 << 64) - (1 << 32) + 1,
    "BN254": 21888242871839275222246405745257275088548364400416034343698204186575808495617,
    "BLS12-381": 52435875175126190479447740508185965837690552500527637822603658699938581184513,
}

UMBRALES = {
    "M31": 30,
    "BabyBear": 30,
    "Goldilocks": 63,
    "BN254": 253,
    "BLS12-381": 254,
}


class TestCatalogo(unittest.TestCase):
    def test_primos_exactos(self):
        obtenido = {cuerpo["id"]: cuerpo["p"] for cuerpo in pc.CUERPOS}
        self.assertEqual(obtenido, PRIMOS)

    def test_floor_log2_sin_float(self):
        self.assertEqual(pc.floor_log2(1), 0)
        self.assertEqual(pc.floor_log2(2), 1)
        self.assertEqual(pc.floor_log2(3), 1)
        self.assertEqual(pc.floor_log2(4), 2)
        self.assertEqual(pc.floor_log2((1 << 64) - 1), 63)
        with self.assertRaises(ValueError):
            pc.floor_log2(0)
        with self.assertRaises(TypeError):
            pc.floor_log2(True)

    def test_umbrales_exactos(self):
        for cuerpo in pc.CUERPOS:
            u = pc.umbral_critico(cuerpo["p"])
            esperado = UMBRALES[cuerpo["id"]]
            self.assertEqual(u["n_crit"], esperado)
            self.assertEqual(u["n_salida"], esperado + 1)
            self.assertTrue(u["n_sano_inyectivo"])
            self.assertTrue(u["n_crit_no_inyectivo"])
            self.assertTrue(u["n_salida_conserva_out"])

    def test_transicion_de_dos_a_k(self):
        for cuerpo in pc.CUERPOS:
            p = cuerpo["p"]
            n_crit = pc.umbral_critico(p)["n_crit"]
            self.assertLessEqual(1 << n_crit, p)
            self.assertGreater(1 << (n_crit + 1), p)
            self.assertLess(p, 1 << (n_crit + 1))


class TestMargen(unittest.TestCase):
    def test_binario_sano_y_critico(self):
        for cuerpo in pc.CUERPOS:
            p = cuerpo["p"]
            n_crit = pc.umbral_critico(p)["n_crit"]
            sano = pc.margen_entero(
                [1 << i for i in range(n_crit)],
                [(0, 1)] * n_crit, p)
            critico = pc.margen_entero(
                [1 << i for i in range(n_crit + 1)],
                [(0, 1)] * (n_crit + 1), p)
            self.assertTrue(sano["sin_plegado"])
            self.assertEqual(Fraction(sano["Delta_p"]),
                             Fraction(p - (1 << n_crit), 1))
            self.assertFalse(critico["sin_plegado"])
            self.assertEqual(Fraction(critico["Delta_p"]),
                             Fraction(p - (1 << (n_crit + 1)), 1))

    def test_lineal_con_coeficiente_negativo(self):
        resultado = pc.margen_entero([2, -3], [(0, 10), (0, 5)], 101)
        self.assertEqual(resultado["M_min"], "-15")
        self.assertEqual(resultado["M_max"], "20")
        self.assertEqual(resultado["W"], "35")
        self.assertEqual(resultado["Delta_p"], "65")
        self.assertTrue(resultado["sin_plegado"])

    def test_lineal_se_pliega(self):
        resultado = pc.margen_entero([2, -3], [(0, 10), (0, 5)], 31)
        self.assertEqual(resultado["W"], "35")
        self.assertEqual(resultado["Delta_p"], "-5")
        self.assertFalse(resultado["sin_plegado"])

    def test_fracciones_exactas(self):
        resultado = pc.margen_entero(
            [Fraction(1, 2), Fraction(-1, 3)],
            [(0, 6), (0, 9)], 5)
        self.assertEqual(resultado["M_min"], "-3")
        self.assertEqual(resultado["M_max"], "3")
        self.assertEqual(resultado["W"], "6")
        self.assertEqual(resultado["Delta_p"], "-2")
        self.assertFalse(resultado["sin_plegado"])


class TestSintetizador(unittest.TestCase):
    def test_n_crit_colision_de_descomposicion(self):
        for cuerpo in pc.CUERPOS:
            p = cuerpo["p"]
            n_crit = pc.umbral_critico(p)["n_crit"]
            sintesis = pc.sintetizar_testigos(
                p, n_crit, misma_salida=False)
            self.assertTrue(sintesis["colision"])
            self.assertFalse(sintesis["misma_salida"])
            self.assertTrue(sintesis["w_distintos"])
            self.assertEqual(sintesis["k_int"], 0)
            self.assertTrue(sintesis["w"]["valido"])
            self.assertTrue(sintesis["w_prima"]["valido"])
            self.assertEqual(sintesis["w"]["cables"][1:3],
                             sintesis["w_prima"]["cables"][1:3])
            self.assertNotEqual(sintesis["w"]["out"],
                                sintesis["w_prima"]["out"])
            self.assertEqual(sintesis["w"]["suma_entera"], 0)
            self.assertEqual(sintesis["w_prima"]["suma_entera"], p)

    def test_n_sano_no_colisiona(self):
        for cuerpo in pc.CUERPOS:
            p = cuerpo["p"]
            n_crit = pc.umbral_critico(p)["n_crit"]
            sintesis = pc.sintetizar_testigos(
                p, n_crit - 1, misma_salida=False)
            self.assertFalse(sintesis["colision"])
            self.assertIn("razon", sintesis)

    def test_n_salida_conserva_out(self):
        for cuerpo in pc.CUERPOS:
            p = cuerpo["p"]
            n_crit = pc.umbral_critico(p)["n_crit"]
            sintesis = pc.sintetizar_testigos(
                p, n_crit + 1, misma_salida=True)
            self.assertTrue(sintesis["colision"])
            self.assertTrue(sintesis["misma_salida"])
            self.assertEqual(sintesis["w"]["out"],
                             sintesis["w_prima"]["out"])

    def test_misma_salida_no_existe_en_n_crit(self):
        for cuerpo in pc.CUERPOS:
            p = cuerpo["p"]
            n_crit = pc.umbral_critico(p)["n_crit"]
            sintesis = pc.sintetizar_testigos(
                p, n_crit, misma_salida=True)
            self.assertFalse(sintesis["colision"])
            self.assertFalse(sintesis["misma_salida"])
            self.assertIn("p >= 2^n", sintesis["razon"])

    def test_goldilocks_s1a_en_n_64(self):
        p = PRIMOS["Goldilocks"]
        sintesis = pc.sintetizar_testigos(p, 64, misma_salida=True)
        self.assertTrue(sintesis["colision"])
        self.assertTrue(sintesis["misma_salida"])
        self.assertEqual(sintesis["publico"], {
            "a": 0, "b": (1 << 32) - 1})
        self.assertEqual(sintesis["w"]["bits"], [0] * 65)
        self.assertEqual(sintesis["w_prima"]["suma_entera"], p)

        ruta = os.path.join(RAIZ, "goldilocks_lessthan64",
                            "RECIBOS_S1A.json")
        with open(ruta, "r", encoding="utf-8") as f:
            s1a = json.load(f)
        self.assertEqual(s1a["publico"], {
            "a": 0, "b": (1 << 32) - 1, "out": 1})
        self.assertEqual(sintesis["w"]["bits"],
                         s1a["testigos"]["w"]["bits"])
        self.assertEqual(sintesis["w_prima"]["bits"],
                         s1a["testigos"]["w_prima"]["bits"])
        self.assertEqual(sintesis["w"]["out"], 1)
        self.assertEqual(sintesis["w_prima"]["out"], 1)


class TestRecibo(unittest.TestCase):
    @staticmethod
    def _sin_float(objeto):
        if isinstance(objeto, float):
            raise AssertionError("el recibo contiene un float")
        if isinstance(objeto, dict):
            for valor in objeto.values():
                TestRecibo._sin_float(valor)
        elif isinstance(objeto, (list, tuple)):
            for valor in objeto:
                TestRecibo._sin_float(valor)

    def test_recibo_recomputa(self):
        recibo = pc.construir_recibo()
        self.assertEqual(pc.verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], pc.sha256_canonico(recibo))
        self.assertEqual(recibo["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-3")
        self._sin_float(recibo)

    def test_recibo_determinista(self):
        a = pc.construir_recibo()
        b = pc.construir_recibo()
        self.assertEqual(a, b)
        self.assertEqual(a["sha256"], b["sha256"])

    def test_recibo_en_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_CUERPOS.json")
        if not os.path.exists(ruta):
            self.skipTest("recibo no emitido")
        with open(ruta, "r", encoding="utf-8") as f:
            recibo = json.load(f)
        self.assertEqual(pc.verificar_recibo(recibo), [])


if __name__ == "__main__":
    unittest.main()
