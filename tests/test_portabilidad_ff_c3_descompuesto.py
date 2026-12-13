#!/usr/bin/env python3
"""Tests de H_ZK_PORT_22 (caja descompuesta)."""

import copy
import itertools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c3_descompuesto as dc


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestCota(unittest.TestCase):
    def test_bruto_pequeno(self):
        w = 2
        B = 1 << w
        m = 2
        M = (B - 1, B - 1)
        cota = dc.cota_descompuesta(w, m, m, 1)
        peor = 0
        for q0, q1, r0, r1, a0, a1, b0, b1 in itertools.product(
                range(B), repeat=8):
            v0 = a0 * b0
            v1 = a0 * b1 + a1 * b0
            v2 = a1 * b1
            s0 = q0 * M[0] + r0 - v0
            s1 = q0 * M[1] + q1 * M[0] + r1 - v1
            s2 = q1 * M[1] - v2
            k0 = s0 // B
            k1 = (s1 + k0) // B
            k2 = (s2 + k1) // B
            peor = max(peor, abs(k0), abs(k1), abs(k2))
        self.assertLessEqual(peor, cota["K_max"])
        self.assertGreater(cota["K_max"], 0)

    def test_k_ops(self):
        w, mq, mv, bits = 4, 2, 2, 20
        kmax = dc.k_ops_max(w, mq, mv, bits)
        self.assertGreaterEqual(kmax, 1)
        self.assertLessEqual(
            dc.cota_descompuesta(w, mq, mv, kmax)["bits"], bits)
        self.assertGreater(
            dc.cota_descompuesta(w, mq, mv, kmax + 1)["bits"], bits)

    def test_cotas_conocidas(self):
        self.assertEqual(dc.cota_descompuesta(64, 4, 4, 1)["bits"], 67)
        self.assertEqual(dc.cota_descompuesta(64, 6, 6, 1)["bits"], 68)
        self.assertEqual(dc.cota_descompuesta(88, 3, 3, 1)["bits"], 91)
        self.assertEqual(dc.cota_descompuesta(8, 32, 32, 1)["bits"], 14)


class TestRecibo(unittest.TestCase):
    def test_casos(self):
        r = dc.construir_recibo()
        self.assertEqual(r["resumen"]["casos"], 8)
        self.assertEqual(r["resumen"]["deficit"], 0)
        self.assertEqual(r["resumen"]["margen"], 8)
        f = {x["id"]: x for x in r["parte_b_casos"]}
        self.assertEqual(f["gnark_bn254fp"]["cota"]["bits"], 67)
        self.assertEqual(f["gnark_bn254fp"]["margen_bits"], 121)
        self.assertEqual(f["circom_quadratic_132"]["cota"]["bits"], 67)
        self.assertEqual(f["circom_quadratic_132"]["margen_bits"], 39)
        self.assertEqual(f["halo2_bn254_88x3"]["margen_bits"], 16)
        self.assertEqual(f["sp1_byte_32"]["margen_bits"], 17)
        self.assertEqual(r["resumen"]["diferencia_modelo"], 7)

    def test_sha256(self):
        r = dc.construir_recibo()
        self.assertEqual(r["sha256"], dc.sha256_canonico(r))
        self.assertEqual(dc.verificar_recibo(r), [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(dc.construir_recibo()))

    def test_rechaza_alterado(self):
        r = dc.construir_recibo()
        mutado = copy.deepcopy(r)
        mutado["resumen"]["margen"] += 1
        self.assertTrue(dc.verificar_recibo(mutado))

    def test_recibo_archivo(self):
        if not dc.RUTA_RECIBO.exists():
            self.skipTest("recibo aun no generado")
        r = json.loads(dc.RUTA_RECIBO.read_text(encoding="utf-8"))
        self.assertEqual(dc.verificar_recibo(r), [])


if __name__ == "__main__":
    unittest.main()
