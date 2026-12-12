#!/usr/bin/env python3
"""Tests de certificado_ff: sectores, borde, sellado y bateria."""

import copy
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import certificado_ff as cf
import portabilidad_ff_batch as lote
from portabilidad_multilimb import sha256_canonico

P_BORDE = 2722258935367507707706996859454145691687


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


class TestCanonico(unittest.TestCase):
    def test_m31(self):
        p, w, m = _param("M31")
        r = cf.certificar(p, lote.M_EXTERNO, w, m, 5)
        self.assertEqual(r["resultado"]["t_min"], 6)
        self.assertTrue(r["resultado"]["exacto"])
        self.assertEqual(r["resultado"]["sector"], "Q=0")
        self.assertEqual(r["resultado"]["veredicto"], "FAIL")
        self.assertEqual(r["semillas"]["t_single_q0"], 6)

    def test_goldilocks(self):
        p, w, m = _param("Goldilocks")
        r = cf.certificar(p, lote.M_EXTERNO, w, m, 7,
                          cap=300000)
        self.assertEqual(r["resultado"]["t_min"], 8)
        self.assertTrue(r["resultado"]["exacto"])
        self.assertEqual(r["resultado"]["sector"], "Q=0")
        self.assertEqual(r["resultado"]["veredicto"], "FAIL")
        self.assertEqual(r["infactibilidad"]["testigos"], 0)

    def test_bn254(self):
        p, w, m = _param("BN254")
        r = cf.certificar(p, lote.M_EXTERNO, w, m, 4)
        self.assertEqual(r["resultado"]["t_min"], 5)
        self.assertTrue(r["resultado"]["exacto"])
        self.assertEqual(r["resultado"]["sector"], "Q>=1")
        self.assertEqual(r["resultado"]["veredicto"], "FAIL")


class TestBorde(unittest.TestCase):
    def test_132(self):
        r = cf.certificar(P_BORDE, lote.M_EXTERNO, 64, 4, 1)
        d = r["resultado"]
        s = r["semillas"]
        self.assertEqual(d["t_min"], 2)
        self.assertTrue(d["exacto"])
        self.assertEqual(d["sector"], "Q>=1")
        self.assertEqual(d["veredicto"], "FAIL")
        self.assertEqual(d["ventaja_multi"], 0)
        self.assertEqual(s["t_formula_naive"], 3)
        self.assertEqual(s["t_kmax_naive"], 3)
        self.assertEqual(s["t_single_formula"], 2)
        self.assertEqual(s["t_single_q0"], 3)
        self.assertEqual(s["t_single_q1"], 2)
        self.assertGreater(r["testigo"]["Q_int"], 0)
        self.assertEqual(r["infactibilidad"]["testigos"], 0)

    def test_sector_q0_no_es_el_testigo(self):
        r = cf.certificar(P_BORDE, lote.M_EXTERNO, 64, 4, 1)
        self.assertEqual(r["resultado"]["sector"], "Q>=1")
        self.assertEqual(r["semillas"]["t_single_q0"], 3)
        self.assertNotEqual(r["testigo"]["Q_int"], 0)

    def test_limb_bits_byte(self):
        p = 2 ** 31 - 2 ** 27 + 1
        M = 2 ** 256 - 2 ** 32 - 977
        r = cf.certificar(p, M, 8, 32, 0, cap=100000)
        d = r["resultado"]
        self.assertEqual(d["t_min"], 964)
        self.assertFalse(d["exacto"])
        self.assertEqual(d["metodo"], "analitico")
        self.assertTrue(r["infactibilidad"]["omitido"])
        self.assertEqual(r["semillas"]["t_single_formula"], 964)
        self.assertEqual(r["cotas"]["bits_acarreo"], 23)


class TestRecibo(unittest.TestCase):
    def _recibo(self):
        return cf.certificar(P_BORDE, lote.M_EXTERNO, 64, 4, 2)

    def test_sha256(self):
        r = self._recibo()
        self.assertEqual(r["sha256"], sha256_canonico(r))

    def test_verifica(self):
        self.assertEqual(cf.verificar_recibo(self._recibo()), [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self._recibo()))
        json.dumps(self._recibo(), sort_keys=True)

    def test_rechaza_alterado(self):
        mutado = copy.deepcopy(self._recibo())
        mutado["resultado"]["t_min"] = 1
        self.assertTrue(cf.verificar_recibo(mutado))


class TestBateria(unittest.TestCase):
    def test_pequena(self):
        resumen = cf.bateria(m_valores=(4,), deltas=range(1, 12, 2))
        self.assertGreater(resumen["casos"], 0)
        self.assertGreaterEqual(resumen["max_ventaja"], 0)
        for caso in resumen["multi"]:
            self.assertLess(caso["t_min"], caso["t_single"])
            self.assertGreaterEqual(caso["ventaja"], 1)


if __name__ == "__main__":
    unittest.main()
