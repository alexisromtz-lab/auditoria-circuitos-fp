#!/usr/bin/env python3
"""Tests de H_ZK_PORT_19: cierre directo de los residuales."""

import functools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_batch as lote
import portabilidad_ff_c3_directo as op
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_DIRECTO.json"
RUTA18 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_PROPAGACION.json"
T_MIN = {"M31": 6, "BabyBear": 6, "Goldilocks": 8,
         "BN254": 5, "BLS12-381": 3}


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


class TestBuscar(unittest.TestCase):
    def test_bn254_t4_infactible(self):
        p, w, m = _param("BN254")
        res = op.buscar(p, w, m, 4)
        self.assertFalse(res["ok"])
        self.assertEqual(res["motivo"], "sin_testigo")
        self.assertEqual(res["explorados"], 40)
        self.assertEqual(res["activas"], 4)

    def test_goldilocks_t7_infactible(self):
        p, w, m = _param("Goldilocks")
        res = op.buscar(p, w, m, 7)
        self.assertFalse(res["ok"])
        self.assertEqual(res["motivo"], "sin_testigo")
        self.assertEqual(res["explorados"], 265720)
        self.assertEqual(res["activas"], 12)

    def test_iter_u_neg(self):
        n = 3
        act = [0, 1, 2]
        vecs = list(op.iter_u_neg(act, n))
        self.assertEqual(len(vecs), (3 ** 3 - 1) // 2)
        self.assertTrue(all(
            sum(u[k] << k for k in range(n)) < 0 for u in vecs))
        self.assertEqual(len({tuple(v) for v in vecs}), len(vecs))

    def test_control_positivo_t_min(self):
        for nombre in ("BN254", "Goldilocks"):
            p, w, m = _param(nombre)
            c = op.control_positivo(p, w, m, T_MIN[nombre])
            self.assertTrue(c["ok"], nombre)
            self.assertGreater(c["Q_int"], 0)

    def test_resolver_bn254_t5(self):
        p, w, m = _param("BN254")
        u = [-1, 0, 0, 0, 0]
        res = op.resolver_u(p, w, m, 5, u)
        self.assertIsNotNone(res)
        self.assertEqual(res["Q_int"], p // lote.M_EXTERNO)
        self.assertEqual(res["R_int"], p % lote.M_EXTERNO)

    def test_resolver_goldilocks_t8(self):
        p, w, m = _param("Goldilocks")
        u = [0] * (2 * m - 1)
        u[7] = -1
        res = op.resolver_u(p, w, m, 8, u)
        self.assertIsNotNone(res)
        self.assertGreater(res["Q_int"], 0)

    def test_resolver_goldilocks_t7_el_mismo_u_falla(self):
        p, w, m = _param("Goldilocks")
        u = [0] * (2 * m - 1)
        u[7] = -1
        self.assertIsNone(op.resolver_u(p, w, m, 7, u))


class TestRecibo(unittest.TestCase):
    def test_t_min_final(self):
        self.assertEqual(_recibo()["parte_b_t_min"]["t_min"], T_MIN)

    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))
        json.dumps(_recibo(), sort_keys=True)

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_refina(self):
        sha = json.loads(RUTA18.read_text(encoding="utf-8"))["sha256"]
        self.assertEqual(_recibo()["refina"]["sha256"], sha)

    def test_verifica(self):
        self.assertEqual(op.verificar_recibo(_recibo()), [])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(recibo, _recibo())

    def test_estados(self):
        for f in _recibo()["parte_a_residuales"]["campos"]:
            self.assertEqual(f["datos"]["estado"], "infactible")
            self.assertGreater(f["datos"]["t_min_final"],
                               f["datos"]["t_residual"])
            self.assertIsNone(f["datos"]["testigo"])

    def test_veredicto(self):
        self.assertIn("certificados exactos",
                      _recibo()["parte_b_t_min"]["veredicto"])


if __name__ == "__main__":
    unittest.main()
