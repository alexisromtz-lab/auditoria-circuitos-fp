"""Pruebas de H_ZK_EXT_3: sustitucion afin y clausura de cables."""

import json
import os
import sys
import unittest
from fractions import Fraction

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import cierre_afin_r1cs as ca
from auditoria_fp import propagador_dominios_r1cs as prop
from auditoria_fp.r1cs import dimension_tangente, es_valido, publico
from auditoria_fp.r1cs_binario import a_circuito_interno

P = ca.P_GOLDILOCKS
M32 = (1 << 32) - 1
M31 = 1 << 31


class ResolucionAfin(unittest.TestCase):
    def test_correlacion_definiciones_exactas(self):
        binario, simbolos = ca.modelo_correlacion(P, M32)
        dominios = {"main.x": [0, M32], "main.y": [0, M32]}
        expresiones, declarados = ca.resolver_definiciones(
            binario, simbolos, dominios)
        self.assertEqual(expresiones[3], {1: Fraction(1), 2: Fraction(1)})
        self.assertEqual(expresiones[4], {1: Fraction(1), 2: Fraction(-1)})
        self.assertEqual(declarados, {1, 2})

    def test_sustitucion_produce_x2_menos_y2(self):
        expr, _ = ca.resolver_definiciones(
            ca.modelo_correlacion(P, M31)[0],
            ca.modelo_correlacion(P, M31)[1],
            {"main.x": [0, M31], "main.y": [0, M31]})
        a = ca._sustituir({3: 1}, expr)
        b = ca._sustituir({4: 1}, expr)
        self.assertEqual(a, {1: Fraction(1), 2: Fraction(1)})
        self.assertEqual(b, {1: Fraction(1), 2: Fraction(-1)})

    def test_rango_producto_afin_exacto(self):
        a = {1: Fraction(1), 2: Fraction(1)}
        b = {1: Fraction(1), 2: Fraction(-1)}
        intervalos = {1: (0, M31), 2: (0, M31)}
        bajo, alto, exacto, metodo = ca.rango_producto_afin(a, b, intervalos)
        self.assertTrue(exacto)
        self.assertEqual(metodo, "vertices_independiente")
        self.assertEqual(bajo, -M31 * M31)
        self.assertEqual(alto, M31 * M31)


class Envolventes(unittest.TestCase):
    def test_32bits_medido_no_cumple_la_prediccion(self):
        binario, simbolos = ca.modelo_correlacion(P, M32)
        dominios = {"main.x": [0, M32], "main.y": [0, M32]}
        analisis = ca.analizar_afin(binario, simbolos, dominios)
        self.assertEqual(analisis["max_envolvente_ingenuo"], 4 * M32 * M32)
        self.assertEqual(analisis["max_envolvente_afin"], 2 * M32 * M32)
        self.assertEqual(analisis["p_quad_floor_afin"], 2 * M32 * M32 + 1)
        self.assertEqual(analisis["sustituciones_no_exactas"], 0)
        self.assertGreater(analisis["p_quad_floor_afin"], P)

    def test_control_31bits_elimina_el_falso_positivo(self):
        binario, simbolos = ca.modelo_correlacion(P, M31)
        dominios = {"main.x": [0, M31], "main.y": [0, M31]}
        analisis = ca.analizar_afin(binario, simbolos, dominios)
        self.assertEqual(analisis["max_envolvente_ingenuo"], 4 * M31 * M31)
        self.assertEqual(analisis["max_envolvente_afin"], 2 * M31 * M31)
        self.assertGreater(analisis["p_quad_floor_ingenuo"], P)
        self.assertLess(analisis["p_quad_floor_afin"], P)


class Clasificacion(unittest.TestCase):
    def test_clasifica_aux_y_como_no_acotados(self):
        binario, simbolos, cota = ca.modelo_fuga(P, M32 // 2)
        dominios = {"main.x": [0, cota]}
        clasificacion = ca.clasificar_cables(binario, simbolos, dominios)
        clases = {c["nombre"]: c["clase"] for c in clasificacion["clases"]}
        self.assertEqual(clases["main.x"], ca.ACOTADO)
        self.assertEqual(clases["main.aux"], ca.NO_ACOTADO)
        self.assertEqual(clases["main.y"], ca.NO_ACOTADO)
        self.assertTrue(clasificacion["fuga"])
        self.assertEqual(
            sorted(clasificacion["cables_no_acotados"]),
            ["main.aux", "main.y"])

    def test_falsificador_valido_y_distinto(self):
        binario, simbolos, cota = ca.modelo_fuga(P, M31 - 1)
        w_a = ca.testigo_fuga(0, 0, P)
        w_b = ca.testigo_fuga(0, P, P)
        circuito = a_circuito_interno(binario, w_a)
        self.assertTrue(es_valido(circuito, w_a))
        self.assertTrue(es_valido(circuito, w_b))
        self.assertEqual(publico(circuito, w_a), publico(circuito, w_b))
        self.assertNotEqual(w_a, w_b)
        rango, dof = dimension_tangente(circuito, w_a)
        self.assertEqual(dof, 1)
        self.assertEqual(dof, dimension_tangente(circuito, w_b)[1])


class Recibo(unittest.TestCase):
    def test_recomputa_y_esta_en_disco(self):
        doc = ca.construir_recibo()
        self.assertEqual(ca.verificar_recibo(doc), [])
        self.assertEqual(doc["digest"], ca.sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}))
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXT3.json")
        with open(ruta, encoding="utf-8") as archivo:
            en_disco = json.load(archivo)
        self.assertEqual(ca.json_canonico(doc), ca.json_canonico(en_disco))

    def test_casos_esperados(self):
        doc = ca.construir_recibo()
        tipos = [c["tipo"] for c in doc["casos"]]
        self.assertEqual(tipos.count("CORRELACION_AFIN"), 2)
        self.assertEqual(tipos.count("FUGA_SIN_COTA"), 1)
        control = next(c for c in doc["casos"]
                       if c["nombre"] == "control_31bits_falso_positivo_real")
        self.assertTrue(control["falso_positivo_evitado"])
        medido = next(c for c in doc["casos"]
                      if c["nombre"] == "correlacion_32bits_medido")
        self.assertFalse(medido["falso_positivo_evitado"])
        self.assertGreater(int(medido["p_quad_floor_afin"]), P)
        fuga = next(c for c in doc["casos"]
                    if c["tipo"] == "FUGA_SIN_COTA")
        self.assertTrue(fuga["fuga"])
        self.assertEqual(fuga["testigo_falsificador"]["k_int"], 1)

    def test_mutaciones_detectadas(self):
        doc = ca.construir_recibo()
        mutado = json.loads(ca.json_canonico(doc))
        mutado["casos"][0]["p_quad_floor_afin"] = "0"
        self.assertTrue(ca.verificar_recibo(mutado))
        mutado = json.loads(ca.json_canonico(doc))
        mutado["casos"][2]["cables_no_acotados"] = []
        self.assertTrue(ca.verificar_recibo(mutado))
        mutado = json.loads(ca.json_canonico(doc))
        mutado["digest"] = "0" * 64
        self.assertTrue(ca.verificar_recibo(mutado))


class Pureza(unittest.TestCase):
    def test_sin_float_ni_red(self):
        ruta = os.path.join(RAIZ, "src", "auditoria_fp", "cierre_afin_r1cs.py")
        with open(ruta, encoding="utf-8") as archivo:
            fuente = archivo.read()
        for prohibido in ("float(", "import time", "import socket",
                          "import datetime", "import requests",
                          "import urllib", "time.time", "random."):
            self.assertNotIn(prohibido, fuente)

    def test_fraction_exacta(self):
        # La envolvente afin debe ser entera exacta, sin redondeos.
        binario, simbolos = ca.modelo_correlacion(P, M31)
        dominios = {"main.x": [0, M31], "main.y": [0, M31]}
        analisis = ca.analizar_afin(binario, simbolos, dominios)
        self.assertIsInstance(analisis["max_envolvente_afin"], int)
        self.assertEqual(analisis["max_envolvente_afin"], 2 * M31 * M31)


if __name__ == "__main__":
    unittest.main()
