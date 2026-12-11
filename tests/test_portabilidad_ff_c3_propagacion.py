#!/usr/bin/env python3
"""Tests de H_ZK_PORT_18: propagacion u=0 y cierre de t_min."""

import functools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_batch as lote
import portabilidad_ff_c3_propagacion as op
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_PROPAGACION.json"
RUTA17 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_OPTIMALIDAD.json"


@functools.lru_cache(maxsize=None)
def _recibo():
    return op.construir_recibo()


def _param(nombre):
    for n, p, _, _ in lote.CASOS_T:
        if n == nombre:
            w = lote.w_ff_solido(p, lote.B_OBJETIVO)["w_ff"]
            m = (lote.B_OBJETIVO + w - 1) // w
            return p, w, m
    raise KeyError(nombre)


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestPropagacion(unittest.TestCase):
    def test_m31_todos_cero(self):
        p, w, m = _param("M31")
        for t in range(1, 6):
            prop = op.propagacion(p, w, m, t)
            self.assertTrue(prop["todas_cero"], t)
            self.assertEqual(len(prop["forzadas"]), 2 * m - 1, t)
        self.assertFalse(op.propagacion(p, w, m, 6)["todas_cero"])

    def test_babybear_todos_cero(self):
        p, w, m = _param("BabyBear")
        for t in range(1, 6):
            self.assertTrue(op.propagacion(p, w, m, t)["todas_cero"], t)

    def test_bls_todos_cero(self):
        p, w, m = _param("BLS12-381")
        for t in (1, 2):
            self.assertTrue(op.propagacion(p, w, m, t)["todas_cero"], t)
        self.assertFalse(op.propagacion(p, w, m, 3)["todas_cero"])

    def test_goldilocks(self):
        p, w, m = _param("Goldilocks")
        for t in range(1, 7):
            self.assertTrue(op.propagacion(p, w, m, t)["todas_cero"], t)
        prop = op.propagacion(p, w, m, 7)
        self.assertFalse(prop["todas_cero"])
        self.assertEqual(prop["forzadas"], [0, 13, 14, 15, 16])
        self.assertEqual(len(prop["activas"]), 12)
        self.assertEqual(prop["u_rango_max"], 1)

    def test_bn254(self):
        p, w, m = _param("BN254")
        for t in range(1, 4):
            self.assertTrue(op.propagacion(p, w, m, t)["todas_cero"], t)
        prop = op.propagacion(p, w, m, 4)
        self.assertFalse(prop["todas_cero"])
        self.assertEqual(prop["forzadas"], [4])
        self.assertEqual(prop["activas"], [0, 1, 2, 3])
        self.assertEqual(prop["u_rango_max"], 1)


class TestCierre(unittest.TestCase):
    def test_exactos(self):
        d = _recibo()["parte_b_cierre"]
        self.assertEqual(d["t_min_exacto"],
                         {"M31": 6, "BabyBear": 6, "BLS12-381": 3})

    def test_residuales(self):
        d = _recibo()["parte_b_cierre"]["residuales"]
        self.assertEqual(set(d), {"Goldilocks", "BN254"})
        self.assertEqual(d["Goldilocks"]["t"], 7)
        self.assertEqual(len(d["Goldilocks"]["activas"]), 12)
        self.assertEqual(d["BN254"]["t"], 4)
        self.assertEqual(len(d["BN254"]["activas"]), 4)
        self.assertEqual(d["Goldilocks"]["u_rango_max"], 1)
        self.assertEqual(d["BN254"]["u_rango_max"], 1)

    def test_certificado_vs_testigo(self):
        for f in _recibo()["parte_a_propagacion"]["campos"]:
            d = f["datos"]
            self.assertLessEqual(d["t_min_certificado"],
                                 d["t_min_testigo"], f["cuerpo"])
            if d["exacto"]:
                self.assertEqual(d["t_min_certificado"],
                                 d["t_min_testigo"], f["cuerpo"])
                self.assertIsNone(d["residual"], f["cuerpo"])


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))
        json.dumps(_recibo(), sort_keys=True)

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_refina(self):
        sha = json.loads(RUTA17.read_text(encoding="utf-8"))["sha256"]
        self.assertEqual(_recibo()["refina"]["sha256"], sha)

    def test_verifica(self):
        self.assertEqual(op.verificar_recibo(_recibo()), [])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(op.verificar_recibo(recibo), [])

    def test_veredicto(self):
        texto = _recibo()["parte_b_cierre"]["veredicto"]
        self.assertIn("M31=6", texto)
        self.assertIn("BLS12-381=3", texto)
        self.assertIn("H_ZK_PORT_19",
                      _recibo()["parte_c_veredicto"])


if __name__ == "__main__":
    unittest.main()
