#!/usr/bin/env python3
"""Tests de H_ZK_PORT_23 (envolvente con signo y lookup)."""

import copy
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c3_signo_lookup as sl


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestSigno(unittest.TestCase):
    def test_cota_signo_pequena(self):
        c = sl.cota_signo(2, 2, 2, 0, 1)
        self.assertEqual(c["K_max"], 13)
        self.assertEqual(c["K_min"], -13)
        self.assertEqual(c["bits_magnitud"], 4)
        self.assertEqual(c["bits_signo"], 5)
        self.assertEqual(c["rango"], 27)
        self.assertEqual(c["bits_signo"],
                         (2 * c["K_max"] + 1).bit_length())

    def test_k_add_monotono(self):
        w, mq, mv, bits = 2, 2, 2, 5
        k0 = sl.k_mul_max(w, mq, mv, 0, bits)
        k1 = sl.k_mul_max(w, mq, mv, 1, bits)
        k4 = sl.k_mul_max(w, mq, mv, 4, bits)
        self.assertGreaterEqual(k0, k1)
        self.assertGreaterEqual(k1, k4)
        self.assertEqual(k4, 0)
        self.assertLessEqual(
            sl.cota_signo(w, mq, mv, 0, k0)["bits_signo"], bits)
        self.assertGreater(
            sl.cota_signo(w, mq, mv, 0, k0 + 1)["bits_signo"], bits)

    def test_crit_halo2(self):
        kmax = sl.k_mul_max(88, 3, 3, 0, 107)
        self.assertLessEqual(
            sl.cota_signo(88, 3, 3, 0, kmax)["bits_signo"], 107)
        self.assertGreater(
            sl.cota_signo(88, 3, 3, 0, kmax + 1)["bits_signo"], 107)

    def test_crit_circom(self):
        kmax = sl.k_mul_max(64, 4, 3, 0, 106)
        self.assertLessEqual(
            sl.cota_signo(64, 4, 3, 0, kmax)["bits_signo"], 106)
        self.assertGreater(
            sl.cota_signo(64, 4, 3, 0, kmax + 1)["bits_signo"], 106)


class TestLookup(unittest.TestCase):
    def test_halo2(self):
        c17 = sl.celdas(107, 92, 17, 3)
        self.assertEqual((c17["celdas_capacidad"], c17["celdas_reales"],
                          c17["ahorro_por_limbo"], c17["ahorro_total"]),
                         (7, 6, 1, 3))
        self.assertEqual(c17["ahorro_pct"], "1/7")
        c18 = sl.celdas(107, 92, 18, 3)
        self.assertEqual((c18["celdas_capacidad"], c18["celdas_reales"],
                          c18["ahorro_total"]), (6, 6, 0))
        c16 = sl.celdas(107, 92, 16, 3)
        self.assertEqual(c16["ahorro_total"], 3)

    def test_halo2_acoplado(self):
        self.assertEqual(sl.halo2_range_bits(16), 95)
        self.assertEqual(sl.halo2_range_bits(17), 101)
        self.assertEqual(sl.halo2_range_bits(18), 107)
        for b, rb in ((16, 95), (17, 101), (18, 107)):
            r = sl.celdas(rb, 92, b, 3)
            self.assertEqual((r["celdas_capacidad"], r["celdas_reales"],
                              r["ahorro_total"]), (6, 6, 0))

    def test_circom(self):
        c17 = sl.celdas(106, 68, 17, 4)
        self.assertEqual((c17["celdas_capacidad"], c17["celdas_reales"],
                          c17["ahorro_total"]), (7, 4, 12))
        c16 = sl.celdas(106, 68, 16, 4)
        self.assertEqual((c16["celdas_capacidad"], c16["celdas_reales"],
                          c16["ahorro_total"]), (7, 5, 8))
        c18 = sl.celdas(106, 68, 18, 4)
        self.assertEqual((c18["celdas_capacidad"], c18["celdas_reales"],
                          c18["ahorro_total"]), (6, 4, 8))


class TestRecibo(unittest.TestCase):
    def test_casos(self):
        r = sl.construir_recibo()
        self.assertEqual(r["resumen"]["casos"], 8)
        self.assertEqual(r["resumen"]["deficit"], 0)
        self.assertEqual(r["resumen"]["margen_signo"], 8)
        self.assertEqual(r["resumen"]["ahorro_halo2_b17"], 0)
        self.assertEqual(r["resumen"]["ahorro_halo2_b18"], 0)
        self.assertEqual(r["resumen"]["ahorro_halo2_fija_b17"], 3)
        f = {x["id"]: x for x in r["parte_b_casos"]}
        self.assertEqual(f["gnark_bn254fp"]["margen_signo"], 120)
        self.assertEqual(f["circom_quadratic_132"]["margen_signo"], 38)
        self.assertEqual(f["halo2_bn254_88x3"]["margen_signo"], 15)
        self.assertEqual(f["sp1_byte_32"]["margen_signo"], 16)
        self.assertEqual(r["parte_c_halo2_lookup"]["bits_signo"], 92)
        self.assertEqual(
            r["parte_c_halo2_lookup"]["range_bits_por_b"]["17"], 101)
        self.assertEqual(
            r["parte_c_halo2_lookup"]["comparacion_fija"]["17"]
            ["ahorro_total"], 3)
        self.assertEqual(
            r["parte_c_halo2_lookup"]["comparacion_acoplada"]["17"]
            ["ahorro_total"], 0)
        self.assertEqual(
            r["parte_c_halo2_lookup"]["ahorro_real"]["17"], 0)
        self.assertEqual(r["parte_d_circom_quadratic"]["bits_signo"], 68)

    def test_sha256(self):
        r = sl.construir_recibo()
        self.assertEqual(r["sha256"], sl.sha256_canonico(r))
        self.assertEqual(sl.verificar_recibo(r), [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(sl.construir_recibo()))

    def test_rechaza_alterado(self):
        r = sl.construir_recibo()
        mutado = copy.deepcopy(r)
        mutado["resumen"]["margen_signo"] += 1
        self.assertTrue(sl.verificar_recibo(mutado))

    def test_recibo_archivo(self):
        if not sl.RUTA_RECIBO.exists():
            self.skipTest("recibo aun no generado")
        r = json.loads(sl.RUTA_RECIBO.read_text(encoding="utf-8"))
        self.assertEqual(sl.verificar_recibo(r), [])


if __name__ == "__main__":
    unittest.main()
