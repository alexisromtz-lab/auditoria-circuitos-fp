#!/usr/bin/env python3
"""Tests del adaptador de ecosistema foreign-field."""

import copy
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import adaptador_ecosistema_ff as ad


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestAdaptador(unittest.TestCase):
    def test_filas(self):
        r = ad.construir_recibo()
        self.assertEqual(len(r["filas"]), len(ad.CASOS))
        ids = {f["id"]: f for f in r["filas"]}
        self.assertIn("gnark_bn254fp", ids)
        self.assertTrue(ids["gnark_bn254fp"]["certificado"]["exacto"])
        self.assertEqual(ids["gnark_bn254fp"]["clasificacion"], "DEFICIT")
        self.assertEqual(ids["gnark_bn254fp"]["margen_bits"], -2)
        self.assertEqual(ids["sp1_byte_32"]["clasificacion"], "ANALITICO")
        self.assertFalse(ids["sp1_byte_32"]["certificado"]["exacto"])
        self.assertEqual(ids["sp1_byte_32"]["certificado"]["t_min"], 964)

    def test_sha256(self):
        r = ad.construir_recibo()
        self.assertEqual(r["sha256"], ad.sha256_canonico(r))
        self.assertEqual(ad.verificar_recibo(r), [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(ad.construir_recibo()))

    def test_rechaza_alterado(self):
        r = ad.construir_recibo()
        mutado = copy.deepcopy(r)
        mutado["resumen"]["deficit"] += 1
        self.assertTrue(ad.verificar_recibo(mutado))

    def test_recibo_archivo(self):
        if not ad.RUTA_RECIBO.exists():
            self.skipTest("recibo aun no generado")
        r = json.loads(ad.RUTA_RECIBO.read_text(encoding="utf-8"))
        self.assertEqual(ad.verificar_recibo(r), [])


if __name__ == "__main__":
    unittest.main()
