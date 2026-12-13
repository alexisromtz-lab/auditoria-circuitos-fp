#!/usr/bin/env python3
"""Tests de H_ZK_PORT_30 (ley de paridad y diagrama de fases (N, r))."""

import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c3_paridad_campo as pc


class TestAdmisibilidad(unittest.TestCase):
    def test_primos_coinciden_bits(self):
        for campo, bits in pc.CAMPOS:
            self.assertEqual(pc.PRIMOS[campo].bit_length(), bits)

    def test_128x2_bls_cae_por_c2bits(self):
        a = pc.admisibilidad("bls12_381", 128, 2)
        self.assertTrue(a["C1_cobertura"])
        self.assertFalse(a["C2_bits"])
        self.assertEqual(a["motivo"], "C2_bits")
        self.assertFalse(a["legal_primo"])

    def test_127x2_bls_cae_por_c1(self):
        a = pc.admisibilidad("bls12_381", 127, 2)
        self.assertFalse(a["C1_cobertura"])
        self.assertEqual(a["motivo"], "C1")

    def test_127x2_bn_cae_por_c2primo(self):
        a = pc.admisibilidad("bn254", 127, 2)
        self.assertTrue(a["C1_cobertura"])
        self.assertTrue(a["C2_bits"])
        self.assertFalse(a["C2_primo"])
        self.assertTrue(a["L2_mayor_p"])
        self.assertTrue(a["S_max_mayor_p"])
        self.assertEqual(a["motivo"], "C2_primo")

    def test_128x2_bn_cae_por_c2bits(self):
        a = pc.admisibilidad("bn254", 128, 2)
        self.assertTrue(a["C1_cobertura"])
        self.assertFalse(a["C2_bits"])
        self.assertEqual(a["motivo"], "C2_bits")

    def test_configs_legales(self):
        self.assertEqual(pc.legales("bls12_381", "C2_bits"),
                         [(85, 3), (64, 4), (86, 3)])
        self.assertEqual(pc.legales("bls12_381", "primo"),
                         [(85, 3), (64, 4), (86, 3)])
        self.assertEqual(pc.legales("bn254", "C2_bits"),
                         [(85, 3), (127, 2), (86, 3)])
        self.assertEqual(pc.legales("bn254", "primo"), [(85, 3), (86, 3)])


class TestDiagrama(unittest.TestCase):
    def test_64x4_region_pass(self):
        for acct in pc.ACCOUNT:
            r = pc.region_64x4("bls12_381", "primo", acct, "pass")
            self.assertTrue(r["region_exacta"])

    def test_64x4_region_fullq_double(self):
        for nombre in ("full_q", "double"):
            for acct in pc.ACCOUNT:
                r = pc.region_64x4("bls12_381", "primo", acct, nombre)
                self.assertTrue(r["region_exacta"])

    def test_64x4_reaparece_min(self):
        pares = pc.legales("bls12_381", "primo")
        g = pc.ganador("bls12_381", 18, 0, pares, "min", "aditiva")["ganador"]
        self.assertEqual(g, "64x4")

    def test_64x4_ausente_m_scaled(self):
        pares = pc.legales("bls12_381", "primo")
        g = pc.ganador("bls12_381", 2, 0, pares, "m_scaled",
                       "aditiva")["ganador"]
        self.assertNotEqual(g, "64x4")

    def test_cruce_N16_pass(self):
        pares = pc.legales("bls12_381", "primo")
        self.assertEqual(
            pc.ganador("bls12_381", 15, 0, pares, "pass",
                       "aditiva")["ganador"], "64x4")
        self.assertEqual(
            pc.ganador("bls12_381", 16, 0, pares, "pass",
                       "aditiva")["ganador"], "86x3")

    def test_bn_127x2_bandas(self):
        pares = pc.legales("bn254", "C2_bits")
        self.assertEqual(
            pc.ganador("bn254", 8, 89, pares, "pass",
                       "aditiva")["ganador"], "127x2")
        self.assertEqual(
            pc.ganador("bn254", 8, 90, pares, "pass",
                       "aditiva")["ganador"], "86x3")

    def test_bn_86x3_primo(self):
        pares = pc.legales("bn254", "primo")
        for N in (2, 16, 256):
            for r in (0, 5, 90, 418):
                self.assertEqual(
                    pc.ganador("bn254", N, r, pares, "pass",
                               "aditiva")["ganador"], "86x3")

    def test_convergencia_86x3_primo(self):
        for acct in pc.ACCOUNT:
            for nombre in pc.REGLAS:
                self.assertTrue(pc.convergencia_86x3_primo(nombre, acct))

    def test_acuerdo_aditiva_compartida(self):
        for campo, modo in (("bls12_381", "C2_bits"), ("bn254", "C2_bits"),
                             ("bls12_381", "primo"), ("bn254", "primo")):
            for nombre in pc.REGLAS:
                self.assertTrue(
                    pc.acuerdo_aditiva_compartida(campo, modo, nombre))


class TestRecibo(unittest.TestCase):
    def test_predicciones(self):
        recibo = pc.construir_recibo()
        p = recibo["parte_e_predicciones"]
        self.assertTrue(p["primos_bits_coinciden_bits_p"])
        self.assertEqual(p["128x2_bls_motivo"], "C2_bits")
        self.assertEqual(p["127x2_bls_motivo"], "C1")
        self.assertEqual(p["127x2_bn_motivo"], "C2_primo")
        self.assertTrue(p["bls_64x4_region_exacta_aditiva"])
        self.assertTrue(p["bls_64x4_region_exacta_reglas_pas_fullq_double"])
        self.assertTrue(p["bls_64x4_reaparece_fuera_rect_min"])
        self.assertTrue(p["bls_64x4_ausente_m_scaled"])
        self.assertTrue(p["bn_127x2_c2bits_gana_hasta_r89_aditiva"])
        self.assertTrue(p["bn_86x3_primo_todo_aditiva"])
        self.assertTrue(p["convergencia_86x3_primo_aditiva"])
        self.assertTrue(recibo["resumen"]["todas_predicciones_ok"])

    def test_sha256(self):
        r = pc.construir_recibo()
        self.assertEqual(r["sha256"], pc.sha256_canonico(r))

    def test_recibo_disco(self):
        ruta = pc.RUTA_RECIBO
        if not ruta.exists():
            self.skipTest("recibo no generado")
        r = json.loads(ruta.read_text(encoding="utf-8"))
        self.assertEqual(pc.verificar_recibo(r), [])


if __name__ == "__main__":
    unittest.main()
