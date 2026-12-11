"""Pruebas de H_ZK_EXT_8: barrido unilateral exacto y ley sqrt(p)."""

import copy
import json
import os
import sys
import unittest
from fractions import Fraction

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, RAIZ)
sys.path.insert(0, os.path.join(RAIZ, "src"))

import portabilidad_ff_batch as ff
from auditoria_fp import barrido_unilateral_r1cs as e8
from auditoria_fp import reticulo_bilineal_r1cs as e6
from auditoria_fp import umbral_bilineal_r1cs as e7

M31 = (1 << 31) - 1
BABYBEAR = (1 << 31) - (1 << 27) + 1


class Raices(unittest.TestCase):
    def test_caja_gaussiana(self):
        for nombre, p in e8.CUERPOS:
            caja = e8.caja_gaussiana(p, 2)
            self.assertLessEqual(caja ** 4, p, nombre)
            self.assertGreater((caja + 1) ** 4, p, nombre)

    def test_raiz_entera(self):
        self.assertEqual(e8.raiz_entera(16, 4), 2)
        self.assertEqual(e8.raiz_entera(15, 4), 1)
        self.assertEqual(e8.raiz_entera(17, 4), 2)
        self.assertEqual(e8.raiz_entera(1, 4), 1)


class Gauss2D(unittest.TestCase):
    def test_determinante_y_corto(self):
        p = 101
        for coefs in ([3, 5], [1, 7], [0, 4], [9, 2], [50, 51]):
            base = e6.base_lambda(coefs, p)
            reducida = e8.gauss_2d(base)
            det = (reducida[0][0] * reducida[1][1] -
                   reducida[0][1] * reducida[1][0])
            self.assertEqual(abs(det), p)
            self.assertLessEqual(e8.norma_cuadrada(reducida[0]),
                                 e8.norma_cuadrada(reducida[1]))
            corto = e8.norma_cuadrada(reducida[0])
            for k1 in range(-2, 3):
                for k2 in range(-2, 3):
                    if k1 == 0 and k2 == 0:
                        continue
                    vector = [k1 * reducida[0][0] + k2 * reducida[1][0],
                              k1 * reducida[0][1] + k2 * reducida[1][1]]
                    self.assertGreaterEqual(e8.norma_cuadrada(vector), corto)


class Testigos(unittest.TestCase):
    def _comprobar(self, matriz, caja, p, x, y, delta, k):
        resultado = e8.testigo_unilateral(matriz, caja, p)
        self.assertTrue(resultado["colision"])
        self.assertEqual(resultado["x"], x)
        self.assertEqual(resultado["x_prima"], [0, 0])
        self.assertEqual(resultado["y"], y)
        self.assertEqual(resultado["delta"], delta)
        self.assertEqual(resultado["k_delta"], k)
        self.assertEqual(delta, k * p)
        f1 = e8.evaluar_forma(matriz, x, y)
        f0 = e8.evaluar_forma(matriz, [0, 0], y)
        self.assertEqual(f1, delta)
        self.assertEqual(f0, 0)
        self.assertEqual(f1 % p, 0)
        self.assertNotEqual(f1, 0)
        for valor in x + y + [0, 0]:
            self.assertTrue(0 <= valor <= caja)

    def test_m31(self):
        matriz = e8.matriz_generica(2, M31, 3)
        self._comprobar(matriz, 215, M31, [79, 197], [100, 71],
                        73175505271525, 34075)

    def test_babybear(self):
        matriz = e8.matriz_generica(2, BABYBEAR, 1061109567)
        self._comprobar(matriz, 211, BABYBEAR, [153, 145], [183, 197],
                        146924120382738, 72978)


class RebanadaGoldilocks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        matriz = e8.matriz_generica(2, e8.P, e8.SEMILLA_POR_DEFECTO)
        cls.rebanada = e8.rebanada_eje(matriz, e8.caja_gaussiana(e8.P, 2),
                                       e8.P)

    def test_minimo_y_cota(self):
        self.assertEqual(self.rebanada["min_norma"], 15262807)
        self.assertEqual(self.rebanada["u_minimo"], 13140)
        self.assertEqual(self.rebanada["cota_caja"], 92680)
        self.assertGreater(self.rebanada["min_norma"],
                           self.rebanada["cota_caja"])

    def test_sin_puntos(self):
        self.assertEqual(self.rebanada["familias"], 65535)
        self.assertEqual(self.rebanada["familias_con_punto"], 0)
        self.assertEqual(self.rebanada["familias_con_testigo"], 0)
        self.assertEqual(self.rebanada["esperados"],
                         Fraction(65535 * 65536 * 65536, e8.P))


class CajaQuince(unittest.TestCase):
    def test_exacta(self):
        resultado = e8.caja_quince(e7.matriz_generica(2, semilla=7))
        self.assertEqual(resultado["entradas"], 65536)
        self.assertEqual(resultado["residuos"], 58046)
        self.assertEqual(resultado["duplicados_enteros"], 7490)
        self.assertEqual(resultado["colisiones_p1"], 0)
        self.assertEqual(resultado["veredicto"], e8.SIN_COLISION_EXACTA)


class Puerto(unittest.TestCase):
    def test_w_estrella(self):
        esperado = {"M31": 12, "BabyBear": 12, "Goldilocks": 29,
                    "BN254": 86, "BLS12-381": 86}
        for nombre, p in e8.CUERPOS:
            datos = e8.w_estrella(p, 256)
            self.assertEqual(datos["w_estrella"], esperado[nombre], nombre)
            optimo = ff.optimo_coste(p, 256)
            self.assertEqual(datos["w_ff"], optimo["w_ff"], nombre)
            self.assertEqual(datos["m_ff"], optimo["m_ff"], nombre)
            self.assertEqual(datos["w_estrella"], optimo["w_optimo"], nombre)
            bloque = [fila for fila in optimo["curva"]
                      if fila["m"] == optimo["m_ff"]]
            costes = [fila["coste"] for fila in bloque]
            self.assertEqual(costes, sorted(costes), nombre)
            self.assertEqual(datos["w_estrella"],
                             -(-256 // datos["m_ff"]), nombre)


class Recibo(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = e8.construir_recibo()

    def test_recomputa(self):
        self.assertEqual(e8.verificar_recibo(self.doc), [])

    def test_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXT8.json")
        with open(ruta, encoding="utf-8") as archivo:
            en_disco = json.load(archivo)
        self.assertEqual(e8.json_canonico(self.doc),
                         e8.json_canonico(en_disco))

    def test_estructura(self):
        self.assertEqual(self.doc["esquema"],
                         "auditoria-fp/auditor-r1cs-ext8-v1")
        self.assertEqual(self.doc["hipotesis"], "H_ZK_EXT_8")
        self.assertEqual(self.doc["semantica"], e8.P1)
        filas = {fila["cuerpo"]: fila for fila in self.doc["parte_a"]["filas"]}
        self.assertEqual(filas["M31"]["veredicto"], e8.COLISION)
        self.assertEqual(filas["BabyBear"]["testigo"]["delta"],
                         146924120382738)
        self.assertEqual(filas["Goldilocks"]["barrido"],
                         "pre_registrado_no_ejecutado")
        self.assertEqual(self.doc["parte_c"]["colisiones_p1"], 0)
        self.assertEqual(self.doc["parte_d"]["familias_con_punto"], 0)
        self.assertIn(e8.SIN_COLISION_EXACTA, self.doc["clases"])

    def test_mutaciones(self):
        mutado = copy.deepcopy(self.doc)
        mutado["parte_a"]["filas"][0]["testigo"]["delta"] += 1
        self.assertTrue(e8.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_b"]["filas"][3]["w_estrella"] += 1
        self.assertTrue(e8.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_c"]["colisiones_p1"] = 1
        self.assertTrue(e8.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_d"]["min_norma"] -= 1
        self.assertTrue(e8.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["digest"] = "0" * 64
        self.assertTrue(e8.verificar_recibo(mutado))


class Pureza(unittest.TestCase):
    def test_sin_float_ni_red(self):
        ruta = os.path.join(RAIZ, "src", "auditoria_fp",
                            "barrido_unilateral_r1cs.py")
        with open(ruta, encoding="utf-8") as archivo:
            fuente = archivo.read()
        for prohibido in ("float(", "import time", "import socket",
                          "import datetime", "import requests",
                          "import urllib", "time.time", "random."):
            self.assertNotIn(prohibido, fuente)


if __name__ == "__main__":
    unittest.main()
