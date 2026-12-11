#!/usr/bin/env python3
"""Tests de H_ZK_PORT_15: colapso H libre y estructura O=S*P_mod."""

import functools
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_batch as lote
import portabilidad_ff_c3_estructura as m
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_ESTRUCTURA.json"
RUTA14 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_COCIENTE.json"


@functools.lru_cache(maxsize=None)
def _recibo():
    return m.construir_recibo()


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestColapso(unittest.TestCase):
    def test_cinco_t1(self):
        filas = m.colapso_cinco()
        self.assertEqual(len(filas), 5)
        for fila in filas:
            self.assertTrue(fila["ok"], fila["cuerpo"])
            self.assertTrue(fila["R_menor_M"], fila["cuerpo"])
            self.assertEqual(fila["t"], 1)
            self.assertEqual(fila["S"], -fila["p"], fila["cuerpo"])
            self.assertNotEqual(fila["S"], 0)

    def test_veredicto_colapso(self):
        texto = _recibo()["parte_a_colapso"]["veredicto"]
        self.assertIn("t=1", texto)
        self.assertIn("no de soundness", texto)


class TestEstructura(unittest.TestCase):
    def test_division_exacta(self):
        S, rem = m.dividir_polinomio([2, 3, 1], [1, 1])
        self.assertEqual(S, [Fraction(2), Fraction(1)])
        self.assertEqual(rem, [Fraction(0), Fraction(0), Fraction(0)])
        S2, rem2 = m.dividir_polinomio([1, 0, 1], [1, 1])
        self.assertFalse(all(x == 0 for x in rem2))

    def test_p_mod_libre(self):
        campos = _recibo()["parte_b_estructura"]["campos"]
        por = {f["cuerpo"]: f for f in campos}
        for nombre in ("M31", "BabyBear", "Goldilocks", "BLS12-381"):
            self.assertFalse(
                por[nombre]["analisis"]["testigos"]["libre_K0"]
                ["divisible_P_mod"], nombre)
        self.assertTrue(
            por["BN254"]["analisis"]["testigos"]["libre_K0"]
            ["divisible_P_mod"])

    def test_m1_no_divisible(self):
        d = _recibo()["parte_b_estructura"]["divisibles_P_mod"]
        self.assertEqual(d["m1_cascada"], 0)
        self.assertEqual(d["total"], 5)

    def test_bn254_menos_p_mod(self):
        campos = _recibo()["parte_b_estructura"]["campos"]
        bn = [f for f in campos if f["cuerpo"] == "BN254"][0]
        t = bn["analisis"]["testigos"]["libre_K0"]
        self.assertTrue(t["divisible_P_mod"])
        self.assertEqual(t["S_entero"], True)
        self.assertEqual(t["S"][0], -1)
        self.assertEqual(t["h0_entero"], -1)


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))
        json.dumps(_recibo(), sort_keys=True)

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_refina(self):
        sha14 = json.loads(RUTA14.read_text(encoding="utf-8"))["sha256"]
        self.assertEqual(_recibo()["refina"]["sha256"], sha14)

    def test_verifica(self):
        self.assertEqual(m.verificar_recibo(_recibo()), [])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(m.verificar_recibo(recibo), [])

    def test_veredicto_final(self):
        texto = _recibo()["parte_c_veredicto"]
        self.assertIn("O/H", texto)
        self.assertIn("H derivada", texto)


if __name__ == "__main__":
    unittest.main()
