"""Pruebas de H_ZK_EXT_9: caja lambda y certificado de intervalo."""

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
from auditoria_fp import caja_lambda_r1cs as e9
from auditoria_fp import reticulo_bilineal_r1cs as e6

M31 = (1 << 31) - 1
BABYBEAR = (1 << 31) - (1 << 27) + 1


class CajaLambda(unittest.TestCase):
    def test_exacta(self):
        for nombre, p in e9.CUERPOS:
            caja = e9.caja_lambda(p)
            self.assertGreaterEqual(caja ** 3, e9.LAMBDA * p, nombre)
            self.assertLess((caja - 1) ** 3, e9.LAMBDA * p, nombre)

    def test_goldilocks(self):
        caja = e9.caja_lambda(e9.P)
        self.assertEqual(caja, 5692547)
        esperados = e9.esperados_barrido(caja, e9.P)
        self.assertEqual(esperados, Fraction(caja ** 3, e9.P))
        self.assertEqual(e9._decimal(esperados), "10.000004")
        self.assertEqual(e9._decimal(e9.exp_negativo(esperados)), "0.000045")

    def test_lambda_distinto(self):
        p = 999983
        for lam in (1, 2, 7, 10):
            caja = e9.caja_lambda(p, lam)
            self.assertGreaterEqual(caja ** 3, lam * p)
            self.assertLess((caja - 1) ** 3, lam * p)


class Reticulo(unittest.TestCase):
    def test_base_y_determinante(self):
        p = 101
        for coefs in ([3, 5], [0, 4], [1, 7], [100, 2], [0, 1]):
            base = e9.base_lambda_2d(coefs[0], coefs[1], p)
            determinante = (base[0][0] * base[1][1] -
                            base[0][1] * base[1][0])
            self.assertEqual(abs(determinante), p, coefs)
            for vector in base:
                self.assertEqual((coefs[0] * vector[0] +
                                  coefs[1] * vector[1]) % p, 0, coefs)

    def test_gauss_entero_igual(self):
        p = 101
        for coefs in ([3, 5], [1, 7], [9, 2], [50, 51], [123456789, 987654321]):
            base = e6.base_lambda([c % p for c in coefs], p)
            self.assertEqual(e9.gauss_2d_entero(base), e8.gauss_2d(base),
                             coefs)

    def test_enumeracion_exacta(self):
        casos = [
            ([[-11, 1], [-9, 10]], 9),
            ([[10, 3], [-7, 8]], 12),
            ([[1, 2], [3, 1]], 4),
            ([[6, 1], [1, 6]], 7),
        ]
        for base, caja in casos:
            obtenidos = set(map(tuple, e9.puntos_en_caja(base, caja)))
            esperados = set()
            for k1 in range(-25, 26):
                for k2 in range(-25, 26):
                    if k1 == 0 and k2 == 0:
                        continue
                    x = k1 * base[0][0] + k2 * base[1][0]
                    y = k1 * base[0][1] + k2 * base[1][1]
                    if 0 <= x <= caja and 0 <= y <= caja:
                        esperados.add((x, y))
            self.assertEqual(obtenidos, esperados, (base, caja))

    def test_combinacion_no_multiplo(self):
        base = [[-11, 1], [-9, 10]]
        caja = 9
        self.assertEqual(e9.puntos_en_caja(base, caja), [[2, 9]])
        self.assertIsNone(e8._punto_en_caja(base, [1, 0], caja, 101))


class Testigos(unittest.TestCase):
    def _comprobar_levantamiento(self, matriz, p, caja, x, y, delta, k):
        self.assertEqual(delta, k * p)
        resultado = e9.levantar_testigo(matriz, p, x, y)
        self.assertEqual(resultado["delta"], delta)
        self.assertEqual(resultado["k_delta"], k)
        self.assertEqual(resultado["x_1"], [x[0] + 1, x[1] + 1])
        self.assertEqual(resultado["x_2"], [1, 1])
        self.assertEqual(resultado["y_1"], y)
        self.assertEqual(resultado["y_2"], y)
        self.assertTrue(resultado["coordenadas_positivas"])
        self.assertTrue(resultado["preimagenes_distintas"])
        self.assertTrue(resultado["productos_no_nulos"])
        self.assertTrue(resultado["delta_multiplo"])
        self.assertTrue(resultado["delta_no_nulo"])
        f1 = e8.evaluar_forma(matriz, resultado["x_1"], y)
        f2 = e8.evaluar_forma(matriz, resultado["x_2"], y)
        self.assertEqual(f1, resultado["f_1"])
        self.assertEqual(f2, resultado["f_2"])
        self.assertEqual(f1 - f2, delta)
        self.assertEqual(f1 % p, f2 % p)
        self.assertNotEqual(f1, 0)
        self.assertNotEqual(f2, 0)
        self.assertNotEqual(resultado["x_1"], resultado["x_2"])
        self.assertTrue(all(1 <= v <= caja
                            for v in resultado["x_1"] + resultado["x_2"]))

    def test_m31_slice(self):
        matriz = e8.matriz_generica(2, M31, 3)
        caja = e9.caja_lambda(M31)
        resultado = e9.testigo_slice(matriz, M31, caja, 1042)
        self.assertEqual(resultado["u"], 1042)
        self.assertEqual(resultado["y"], [233, 267])
        self.assertEqual(resultado["delta"], 993161794613619)
        self.assertEqual(resultado["k"], 462477)

    def test_babybear_slice(self):
        matriz = e8.matriz_generica(2, BABYBEAR, 1061109567)
        caja = e9.caja_lambda(BABYBEAR)
        resultado = e9.testigo_slice(matriz, BABYBEAR, caja, 463)
        self.assertEqual(resultado["u"], 463)
        self.assertEqual(resultado["y"], [431, 1219])
        self.assertEqual(resultado["delta"], 1370434138956542)
        self.assertEqual(resultado["k"], 680702)

    def test_legado_ext8(self):
        for nombre, p in (("M31", M31), ("BabyBear", BABYBEAR)):
            matriz = e8.matriz_generica(2, p, e9.SEMILLAS[nombre])
            legado = e9.LEGADO_EXT8[nombre]
            delta = e8.evaluar_forma(matriz, legado["x"], legado["y"])
            self.assertEqual(delta, legado["delta"])
            self.assertEqual(delta // p, legado["k_delta"])
            self._comprobar_levantamiento(
                matriz, p, e9.caja_lambda(p), legado["x"], legado["y"],
                legado["delta"], legado["k_delta"])

    def test_goldilocks_un_testigo(self):
        matriz = e8.matriz_generica(2, e9.P, e9.SEMILLA_POR_DEFECTO)
        caja = e9.caja_lambda(e9.P)
        resultado = e9.testigo_slice(matriz, e9.P, caja, 1203520)
        self.assertEqual(resultado["y"], [4982995, 689669])
        self.assertEqual(resultado["delta"],
                         80954930250481111330579275370291)
        self.assertEqual(resultado["k"], 4388575563571)
        self._comprobar_levantamiento(
            matriz, e9.P, caja, [1, 1203520], resultado["y"],
            resultado["delta"], resultado["k"])


class Intervalo(unittest.TestCase):
    def test_referencias(self):
        for nombre, p in e9.CUERPOS:
            datos = e9.certificado_intervalo(p, 256)
            self.assertEqual(datos["w_estrella"],
                             e9.W_ESTRELLA_REF[nombre], nombre)
            self.assertEqual(datos["w_estrella"],
                             -(-256 // datos["m_ff"]), nombre)
            self.assertTrue(datos["predicado_1"]["sin_huecos"], nombre)
            self.assertEqual(datos["predicado_2"]["w_canonico"],
                             datos["w_estrella"], nombre)
            self.assertTrue(datos["predicado_2"]["no_mejora_w_menor"], nombre)
            self.assertTrue(datos["predicado_3"]["prefijo_admisible"], nombre)
            self.assertTrue(datos["predicado_3"]["prefijo_suboptimo"], nombre)
            self.assertTrue(datos["predicado_3"]["ventana_m_ff"], nombre)

    def test_costes_igual_port(self):
        for nombre, p in e9.CUERPOS:
            for w in (1, 2, 3, 12, 22, 29, 86, 125, 126, 256):
                self.assertEqual(e9.coste_r1cs(p, 256, w)["total"],
                                 ff.coste_r1cs(p, 256, w)["total"],
                                 (nombre, w))

    def test_rigidos_y_margen(self):
        rigidos = {"M31", "BabyBear", "Goldilocks"}
        for nombre, p in e9.CUERPOS:
            datos = e9.certificado_intervalo(p, 256)
            self.assertEqual(datos["predicado_3"]["rigido"],
                             nombre in rigidos, nombre)
        bn254 = e9.certificado_intervalo(
            dict(e9.CUERPOS)["BN254"], 256)
        bls = e9.certificado_intervalo(
            dict(e9.CUERPOS)["BLS12-381"], 256)
        self.assertEqual((bn254["w_ff"], bls["w_ff"]), (125, 126))
        self.assertEqual((bn254["w_estrella"], bls["w_estrella"]), (86, 86))


class Recibo(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = e9.construir_recibo()

    def test_recomputa(self):
        self.assertEqual(e9.verificar_recibo(self.doc), [])

    def test_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXT9.json")
        with open(ruta, encoding="utf-8") as archivo:
            en_disco = json.load(archivo)
        self.assertEqual(e9.json_canonico(self.doc),
                         e9.json_canonico(en_disco))

    def test_estructura(self):
        doc = self.doc
        self.assertEqual(doc["esquema"],
                         "auditoria-fp/auditor-r1cs-ext9-v1")
        self.assertEqual(doc["hipotesis"], "H_ZK_EXT_9")
        self.assertEqual(doc["semantica"], e9.P1)
        self.assertEqual(doc["lambda"], 10)
        filas = {fila["cuerpo"]: fila for fila in doc["parte_a"]["filas"]}
        self.assertEqual(filas["M31"]["veredicto"], e9.COLISION)
        self.assertEqual(filas["M31"]["testigo"]["fuente"], "ext8")
        self.assertEqual(filas["M31"]["levantamiento"]["x_1"], [80, 198])
        self.assertEqual(filas["BabyBear"]["levantamiento"]["x_1"],
                         [154, 146])
        self.assertEqual(filas["Goldilocks"]["barrido"], "hasta_testigo")
        self.assertEqual(filas["Goldilocks"]["familias_barridas"], 1203520)
        self.assertEqual(filas["Goldilocks"]["testigo"]["delta"],
                         80954930250481111330579275370291)
        self.assertEqual(filas["Goldilocks"]["levantamiento"]["x_1"],
                         [2, 1203521])
        self.assertEqual(filas["Goldilocks"]["levantamiento"]["k_delta"],
                         4388575563571)
        for nombre in ("BN254", "BLS12-381"):
            self.assertEqual(filas[nombre]["barrido"],
                             "pre_registrado_no_ejecutado")
            self.assertEqual(filas[nombre]["veredicto"], e9.INDETERMINADO)
            self.assertIsNone(filas[nombre]["testigo"])
        self.assertEqual(filas["M31"]["n_familias_con_testigo"], 5)
        self.assertEqual(filas["BabyBear"]["n_familias_con_testigo"], 6)
        for fila in doc["parte_b"]["filas"]:
            self.assertTrue(fila["coincide"], fila["cuerpo"])

    def test_mutaciones(self):
        mutado = copy.deepcopy(self.doc)
        mutado["parte_a"]["filas"][0]["testigo"]["delta"] += 1
        self.assertTrue(e9.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_a"]["filas"][2]["levantamiento"]["f_1"] += 1
        self.assertTrue(e9.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_a"]["filas"][4]["barrido"] = "completo_con_testigo"
        self.assertTrue(e9.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_b"]["filas"][3]["predicado_2"]["costes"][0][1] += 1
        self.assertTrue(e9.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_b"]["filas"][0]["predicado_1"]["sin_huecos"] = False
        self.assertTrue(e9.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["digest"] = "0" * 64
        self.assertTrue(e9.verificar_recibo(mutado))


class Pureza(unittest.TestCase):
    def test_sin_float_ni_red(self):
        ruta = os.path.join(RAIZ, "src", "auditoria_fp",
                            "caja_lambda_r1cs.py")
        with open(ruta, encoding="utf-8") as archivo:
            fuente = archivo.read()
        for prohibido in ("float(", "import time", "import socket",
                          "import datetime", "import requests",
                          "import urllib", "time.time", "random."):
            self.assertNotIn(prohibido, fuente)


if __name__ == "__main__":
    unittest.main()
