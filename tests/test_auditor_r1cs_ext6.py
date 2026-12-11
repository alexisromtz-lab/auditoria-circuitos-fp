"""Pruebas de H_ZK_EXT_6: reticulo Lambda_p, colision densa y 4 etapas."""

import json
import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import pipeline_portabilidad_r1cs as p5
from auditoria_fp import reticulo_bilineal_r1cs as e6

P = e6.P
N = e6.N
COTA = e6.COTA


class Reticulo(unittest.TestCase):
    def test_base_determinante_p(self):
        coefs = [COTA, COTA, 1 << 16, 1 << 16]
        base = e6.base_lambda(coefs, P)
        self.assertEqual(abs(e6.det_int(base)), P)
        self.assertTrue(all(e6.en_reticulo(v, coefs, P) for v in base))

    def test_lll_preserva_reticulo(self):
        coefs = [COTA, COTA, 1 << 16, 1 << 16]
        base = e6.base_lambda(coefs, P)
        reducida = e6.lll_int(base)
        self.assertEqual(abs(e6.det_int(reducida)), P)
        self.assertTrue(all(e6.en_reticulo(v, coefs, P)
                            for v in reducida))

    def test_lll_acorta(self):
        coefs = [COTA, COTA, 1 << 16, 1 << 16]
        base = e6.base_lambda(coefs, P)
        reducida = e6.lll_int(base)
        norma_max = max(sum(x * x for x in v) for v in reducida)
        self.assertLess(norma_max, P)

    def test_testigo_explicito(self):
        parte = e6._caso_parte_a()
        self.assertTrue(parte["det_es_p"])
        self.assertTrue(parte["base_en_lambda"])
        self.assertTrue(parte["reducida_en_lambda"])
        self.assertTrue(parte["det_reducida_es_p"])
        self.assertTrue(parte["es_colision"])
        self.assertTrue(parte["delta_es_menos_p"])
        self.assertTrue(parte["en_caja_diferencias"])
        self.assertEqual(parte["lineal_mod_p"], 0)
        self.assertEqual(parte["cuadratico_mod_p"], 0)


class ColisionDensa(unittest.TestCase):
    def test_construccion(self):
        resultado = e6.colision_suma_productos(COTA, 2, P)
        self.assertIsNotNone(resultado)
        xs, ys, k = resultado
        self.assertEqual(sum(x * y for x, y in zip(xs, ys)), k * P)
        self.assertTrue(all(0 <= v <= COTA for v in xs + ys))

    def test_producto_individual_bajo_p(self):
        self.assertLess(COTA * COTA, P)
        self.assertGreaterEqual(2 * COTA * COTA, P)

    @classmethod
    def setUpClass(cls):
        cls.parte = e6._caso_parte_b()

    def test_layout(self):
        self.assertEqual(self.parte["n_wires"], 136)
        self.assertEqual(self.parte["n_constraints"], 135)
        self.assertEqual(self.parte["n_prv"], 134)
        self.assertEqual(self.parte["rango"], 134)
        self.assertEqual(self.parte["dof"], 0)
        self.assertEqual(self.parte["k_int"], 0)

    def test_testigos(self):
        self.assertGreaterEqual(len(self.parte["testigos"]), 1)
        self.assertTrue(self.parte["todos_validos"])
        self.assertTrue(self.parte["mismo_publico"])
        for testigo in self.parte["testigos"]:
            self.assertTrue(testigo["valido_a"])
            self.assertTrue(testigo["valido_b"])
            self.assertEqual(testigo["publico_a"], [1, 0])
            self.assertEqual(testigo["publico_b"], [1, 0])
            self.assertTrue(testigo["delta_es_kp"])
            self.assertEqual(testigo["delta"], self.parte["k"] * P)
            self.assertEqual(testigo["dof_a"], 0)
            self.assertEqual(testigo["dof_b"], 0)


class FalsoReticular(unittest.TestCase):
    def test_cuadratica_shift_inyectiva(self):
        k_shift = (1 << 32) + 1
        cert = p5.certificar_cuadratica(1, k_shift, 0, 0, COTA, P)
        self.assertTrue(cert["inyectivo"])
        self.assertEqual(cert["colisiones"], [])
        self.assertGreaterEqual(COTA * (COTA + k_shift), P)

    def test_testigo_valido_y_distinto(self):
        k_shift = (1 << 32) + 1
        binario, simbolos = e6.modelo_cuadratica_shift(P, k_shift)
        self.assertEqual(binario["n_wires"], 35)
        self.assertEqual(binario["n_constraints"], 34)
        w_a = e6.testigo_cuadratica_shift(COTA, P, k_shift)
        w_b = e6.testigo_cuadratica_shift(0, P, k_shift)
        self.assertNotEqual(w_a, w_b)
        self.assertEqual(w_a[1], (COTA * (COTA + k_shift)) % P)
        self.assertEqual(w_b[1], 0)


class PipelineCuatroEtapas(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.parte = e6.construir_recibo()["parte_c"]

    def test_seis_clases(self):
        self.assertTrue(self.parte["seis_clases"])
        esperado = {e6.FUGA, e6.SEGURO_EXACTO, e6.FALSO_CONSERVADOR,
                    e6.COLISION_REAL, e6.FALSO_RETICULAR, e6.COLISION_DENSA}
        self.assertEqual(set(self.parte["conteo"]), esperado)

    def test_clasificacion(self):
        mapa = {c["nombre"]: c for c in self.parte["casos"]}
        esperado = {
            "fuga_sin_cota": (e6.FUGA, 1),
            "seguro_exacto": (e6.SEGURO_EXACTO, 2),
            "falso_conservador": (e6.FALSO_CONSERVADOR, 3),
            "colision_real": (e6.COLISION_REAL, 3),
            "colision_densa": (e6.COLISION_DENSA, 4),
            "falso_reticular": (e6.FALSO_RETICULAR, 4),
        }
        for nombre, (veredicto, etapa) in esperado.items():
            self.assertEqual(mapa[nombre]["veredicto"], veredicto, nombre)
            self.assertEqual(mapa[nombre]["etapa"], etapa, nombre)

    def test_densa_certificada(self):
        mapa = {c["nombre"]: c for c in self.parte["casos"]}
        detalle = mapa["colision_densa"]["resumen"]["detalle"]
        self.assertEqual(detalle["via"], "suma_productos")
        self.assertTrue(detalle["es_kp"])
        self.assertTrue(detalle["en_dominio"])
        self.assertEqual(detalle["suma"], detalle["k"] * P)

    def test_reticular_inyectiva(self):
        mapa = {c["nombre"]: c for c in self.parte["casos"]}
        detalle = mapa["falso_reticular"]["resumen"]["detalle"]
        self.assertEqual(detalle["via"], "cuadratica_univariada")
        self.assertTrue(all(d["inyectivo"] for d in detalle["certificados"]))


class Recibo(unittest.TestCase):
    def test_recomputa_y_disco(self):
        doc = e6.construir_recibo()
        self.assertEqual(e6.verificar_recibo(doc), [])
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXT6.json")
        with open(ruta, encoding="utf-8") as archivo:
            en_disco = json.load(archivo)
        self.assertEqual(e6.json_canonico(doc), e6.json_canonico(en_disco))

    def test_determinista(self):
        self.assertEqual(e6.construir_recibo()["digest"],
                         e6.construir_recibo()["digest"])

    def test_mutaciones(self):
        doc = e6.construir_recibo()
        mutado = json.loads(e6.json_canonico(doc))
        mutado["parte_a"]["delta_es_menos_p"] = False
        self.assertTrue(e6.verificar_recibo(mutado))
        mutado = json.loads(e6.json_canonico(doc))
        mutado["parte_b"]["k_int"] = 1
        self.assertTrue(e6.verificar_recibo(mutado))
        mutado = json.loads(e6.json_canonico(doc))
        mutado["parte_c"]["casos"][4]["veredicto"] = e6.FALSO_RETICULAR
        self.assertTrue(e6.verificar_recibo(mutado))
        mutado = json.loads(e6.json_canonico(doc))
        mutado["digest"] = "0" * 64
        self.assertTrue(e6.verificar_recibo(mutado))


class Pureza(unittest.TestCase):
    def test_sin_float_ni_red(self):
        ruta = os.path.join(RAIZ, "src", "auditoria_fp",
                            "reticulo_bilineal_r1cs.py")
        with open(ruta, encoding="utf-8") as archivo:
            fuente = archivo.read()
        for prohibido in ("float(", "import time", "import socket",
                          "import datetime", "import requests",
                          "import urllib", "time.time", "random."):
            self.assertNotIn(prohibido, fuente)


if __name__ == "__main__":
    unittest.main()
