#!/usr/bin/env python3
"""Tests de H_ZK_PORT_17: cierre ΔQ=0, poliedro reducido y barrido."""

import functools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c2_cascada as c2c
import portabilidad_ff_c3_optimalidad as op
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_OPTIMALIDAD.json"
RUTA16 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_MODELO_H.json"
T_MIN = {"M31": 6, "BabyBear": 6, "Goldilocks": 8,
         "BN254": 5, "BLS12-381": 3}
T_Q0 = {"M31": 6, "BabyBear": 6, "Goldilocks": 8}


@functools.lru_cache(maxsize=None)
def _recibo():
    return op.construir_recibo()


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestSectorDQ0(unittest.TestCase):
    def test_aplica(self):
        d = _recibo()["parte_a_sector_dq0"]["campos"]
        self.assertTrue(d["M31"]["aplica"])
        self.assertTrue(d["BabyBear"]["aplica"])
        self.assertTrue(d["Goldilocks"]["aplica"])
        self.assertFalse(d["BN254"]["aplica"])
        self.assertFalse(d["BLS12-381"]["aplica"])

    def test_t_q0(self):
        d = _recibo()["parte_a_sector_dq0"]["campos"]
        for nombre, t in T_Q0.items():
            self.assertEqual(d[nombre]["t_q0"], t, nombre)
            self.assertEqual(d[nombre]["t_min"], t, nombre)
            self.assertTrue(d[nombre]["exacto"], nombre)

    def test_t_q0_minimalidad(self):
        for nombre, t in T_Q0.items():
            p, w, m = _param(nombre)
            prev = c2.cotas_batch(p, m, w, t - 1)["K_max"]
            c = c2c.datos_cascada(p, w, m)["c"]
            self.assertLess(prev, c, nombre)

    def test_k0_q0max(self):
        for nombre, k0 in (("M31", 18), ("BabyBear", 18),
                           ("Goldilocks", 6)):
            p, w, m = _param(nombre)
            self.assertEqual(op._k0_q0max(p, w, m), k0, nombre)
        for nombre in ("BN254", "BLS12-381"):
            p, w, m = _param(nombre)
            self.assertIsNone(op._k0_q0max(p, w, m), nombre)


def _param(nombre):
    for n, p, _, _ in lote.CASOS_T:
        if n == nombre:
            w = lote.w_ff_solido(p, lote.B_OBJETIVO)["w_ff"]
            m = (lote.B_OBJETIVO + w - 1) // w
            return p, w, m
    raise KeyError(nombre)


class TestPoliedro(unittest.TestCase):
    def test_dimension(self):
        d = _recibo()["parte_b_poliedro"]["campos"]
        self.assertEqual(d["BN254"]["dim_efectiva"], 7)
        self.assertEqual(d["BLS12-381"]["dim_efectiva"], 7)
        self.assertEqual(d["M31"]["dim_efectiva"], 64)
        self.assertEqual(d["BabyBear"]["dim_efectiva"], 64)
        self.assertEqual(d["Goldilocks"]["dim_efectiva"], 3 * 9 - 2)

    def test_eliminacion(self):
        for f in _recibo()["parte_b_poliedro"]["campos"].values():
            self.assertTrue(f["L_menor_p"])
            self.assertTrue(f["K_unico"])
            self.assertEqual(len(f["restricciones"]), 5)


class TestBarrido(unittest.TestCase):
    def test_invariante(self):
        d = _recibo()["parte_c_barrido"]["campos"]
        for nombre, t in T_MIN.items():
            self.assertTrue(d[nombre]["invariante"], nombre)
            self.assertEqual(d[nombre]["t_min"], t, nombre)

    def test_cobertura(self):
        for f in _recibo()["parte_c_barrido"]["campos"].values():
            k0s = [x["k0"] for x in f["filas"]]
            self.assertEqual(k0s, list(range(len(k0s))))
            self.assertGreaterEqual(len(k0s), 3)


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))
        json.dumps(_recibo(), sort_keys=True)

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_refina(self):
        sha16 = json.loads(RUTA16.read_text(encoding="utf-8"))["sha256"]
        self.assertEqual(_recibo()["refina"]["sha256"], sha16)

    def test_verifica(self):
        self.assertEqual(op.verificar_recibo(_recibo()), [])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(op.verificar_recibo(recibo), [])

    def test_veredicto(self):
        texto = _recibo()["parte_d_veredicto"]
        self.assertIn("6,6,8,5,3", texto)
        self.assertIn("M=2^{mw}", texto)
        self.assertIn("H_ZK_PORT_18", texto)


if __name__ == "__main__":
    unittest.main()
