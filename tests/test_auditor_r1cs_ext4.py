"""Pruebas de H_ZK_EXT_4: zonotopo exacto y completitud diofantica."""

import json
import os
import sys
import unittest
from fractions import Fraction

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import zonotopo_colision_r1cs as zo

P = zo.P_GOLDILOCKS
N = zo.N_DOMINIO


class Zonotopo(unittest.TestCase):
    def test_contraejemplo_arista_interior(self):
        expr = {1: Fraction(1), 2: Fraction(1)}
        intervalos = {0: (1, 1), 1: (-1, 2), 2: (-1, 2)}
        zon = zo.rango_producto_zonotopo(expr, expr, intervalos)
        caja = zo.rango_vertices_caja(expr, expr, intervalos)
        self.assertEqual((zon["min"], zon["max"]), (0, 16))
        self.assertEqual((caja["min"], caja["max"]), (1, 16))
        self.assertGreaterEqual(zon["n_estacionarios"], 1)

    def test_correlacion_u_mas_v_u_menos_v(self):
        # u = x + y, v = x - y sobre [0, M]^2: x^2 - y^2 in [-M^2, M^2].
        m = 1 << 31
        a = {1: Fraction(1), 2: Fraction(1)}
        b = {1: Fraction(1), 2: Fraction(-1)}
        intervalos = {0: (1, 1), 1: (0, m), 2: (0, m)}
        zon = zo.rango_producto_zonotopo(a, b, intervalos)
        self.assertEqual(zon["min"], -m * m)
        self.assertEqual(zon["max"], m * m)
        self.assertEqual(zon["amplitud"], 2 * m * m)


class Completitud(unittest.TestCase):
    def test_cuadrado_inyectivo(self):
        cert = zo.certificar_cuadrado(N, P)
        self.assertTrue(cert["inyectivo"])
        self.assertEqual(cert["colisiones"], [])
        self.assertEqual(cert["k_max"], 1)
        self.assertEqual(cert["amplitud"], 1 << 64)

    def test_mas_uno_par_de_la_hipotesis_no_colisiona(self):
        cert = zo.certificar_cuadrado(N, P)
        self.assertTrue(cert["inyectivo"])
        xa, xb = N, 1 << 16
        self.assertNotEqual((xa * xa + 1) % P, (xb * xb + 1) % P)
        self.assertEqual((xa * xa + 1) % P - (xb * xb + 1) % P, -1)

    def test_producto_colision_real(self):
        cert = zo.certificar_producto(N, P)
        self.assertTrue(cert["colision_real"])
        self.assertTrue(cert["delta_es_p"])
        self.assertTrue(cert["residuos_iguales"])
        self.assertTrue(cert["en_dominio"])
        self.assertEqual(cert["k"], 1)
        self.assertEqual(cert["delta"], P)
        self.assertEqual(cert["residuo_a"], (1 << 32) - 1)
        self.assertEqual(cert["residuo_b"], (1 << 32) - 1)
        self.assertEqual(cert["par_b"], [3, 1431655765])
        self.assertNotEqual(cert["par_a"], cert["par_b"])

    def test_multiplos_posibles(self):
        self.assertEqual(zo.multiplos_posibles(1 << 64, P), 1)
        self.assertEqual(zo.multiplos_posibles(P, P), 1)
        self.assertEqual(zo.multiplos_posibles(P - 1, P), 0)


class Recibo(unittest.TestCase):
    def test_recomputa_y_esta_en_disco(self):
        doc = zo.construir_recibo()
        self.assertEqual(zo.verificar_recibo(doc), [])
        self.assertEqual(doc["digest"], zo.sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}))
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXT4.json")
        with open(ruta, encoding="utf-8") as archivo:
            en_disco = json.load(archivo)
        self.assertEqual(zo.json_canonico(doc), zo.json_canonico(en_disco))

    def test_casos_y_tipos(self):
        doc = zo.construir_recibo()
        nombres = {c["nombre"]: c for c in doc["casos"]}
        self.assertEqual(nombres["contraejemplo_arista_interior"]["tipo"],
                         "ZONOTOPO_EXACTO")
        self.assertEqual(nombres["cuadrado"]["tipo"], zo.FALSO_POSITIVO)
        self.assertEqual(nombres["cuadrado_mas_uno"]["tipo"],
                         zo.FALSO_POSITIVO)
        self.assertEqual(nombres["producto_colision_real"]["tipo"],
                         zo.COLISION_REAL)
        prod = nombres["producto_colision_real"]["testigo_falsificador"]
        self.assertEqual(prod["k_int"], prod["dof_a"])
        self.assertEqual(prod["k_int"], 1)
        self.assertTrue(prod["publicos_iguales"])

    def test_mutaciones_detectadas(self):
        doc = zo.construir_recibo()
        mutado = json.loads(zo.json_canonico(doc))
        mutado["casos"][1]["completitud"]["inyectivo"] = False
        self.assertTrue(zo.verificar_recibo(mutado))
        mutado = json.loads(zo.json_canonico(doc))
        mutado["casos"][3]["completitud"]["delta_es_p"] = False
        self.assertTrue(zo.verificar_recibo(mutado))
        mutado = json.loads(zo.json_canonico(doc))
        mutado["digest"] = "0" * 64
        self.assertTrue(zo.verificar_recibo(mutado))


class Pureza(unittest.TestCase):
    def test_sin_float_ni_red(self):
        ruta = os.path.join(RAIZ, "src", "auditoria_fp",
                            "zonotopo_colision_r1cs.py")
        with open(ruta, encoding="utf-8") as archivo:
            fuente = archivo.read()
        for prohibido in ("float(", "import time", "import socket",
                          "import datetime", "import requests",
                          "import urllib", "time.time", "random."):
            self.assertNotIn(prohibido, fuente)


if __name__ == "__main__":
    unittest.main()
