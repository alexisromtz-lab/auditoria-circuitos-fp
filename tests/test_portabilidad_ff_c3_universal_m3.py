#!/usr/bin/env python3
"""Tests de H_ZK_PORT_31 (universalidad de m>=3 y sintesis multi-curva)."""

import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c3_universal_m3 as u3


class TestTeoremaM2(unittest.TestCase):
    def test_bits_coinciden(self):
        for campo, bits_p, p in u3.CURVAS:
            self.assertEqual(p.bit_length(), bits_p)

    def test_m2_vacio_en_5_curvas(self):
        for campo, bits_p, p in u3.CURVAS:
            t = u3.teorema_m2(bits_p, p)
            self.assertTrue(t["m2_imposible"], campo)
            self.assertTrue(t["central_min_gt_p"], campo)
            self.assertTrue(t["S_max_min_gt_p"], campo)

    def test_m2_vacio_par_e_impar(self):
        pares = [u3.teorema_m2(b, p) for _, b, p in u3.CURVAS
                 if b % 2 == 0]
        impares = [u3.teorema_m2(b, p) for _, b, p in u3.CURVAS
                   if b % 2 == 1]
        self.assertTrue(pares and impares)
        self.assertTrue(all(t["m2_imposible"] for t in pares + impares))

    def test_borde_w2(self):
        t = u3.teorema_m2(4, 11)
        self.assertEqual(t["w_min_C1"], 2)
        self.assertTrue(t["central_min_gt_p"])
        self.assertTrue(t["m2_imposible"])

    def test_c2_bits_admite(self):
        esperado = {"bn254": "127x2", "bls12_381": None, "ed25519": None,
                    "secp256k1": "128x2", "p256": "128x2"}
        for campo, bits_p, _ in u3.CURVAS:
            self.assertEqual(u3.c2_bits_admite(bits_p), esperado[campo])

    def test_127x2_bn_y_128x2_256_caen_por_primo(self):
        for campo, bits_p, p in u3.CURVAS:
            if bits_p % 2 != 0:
                continue
            w = bits_p // 2
            self.assertTrue(w * 2 >= bits_p)
            self.assertGreaterEqual(2 * ((1 << w) - 1) ** 2, 1 << (2 * w))
            self.assertGreater(2 * ((1 << w) - 1) ** 2, p)


class TestFronteras(unittest.TestCase):
    def _fr(self, campo):
        _, bits_p, p = next(c for c in u3.CURVAS if c[0] == campo)
        return u3.frontera_curva(campo, bits_p, p)

    def _pares(self, campo):
        return {"%dx%d" % (pt["w"], pt["m"]) for pt in self._fr(campo)}

    def test_fronteras_254_255(self):
        for campo in ("bn254", "bls12_381", "ed25519"):
            self.assertEqual(self._pares(campo),
                             {"85x3", "64x4", "86x3"})

    def test_fronteras_256(self):
        for campo in ("secp256k1", "p256"):
            self.assertEqual(self._pares(campo), {"64x4", "86x3"})

    def test_86x3_en_todas(self):
        for campo, bits_p, p in u3.CURVAS:
            pares = {"%dx%d" % (pt["w"], pt["m"])
                     for pt in u3.frontera_curva(campo, bits_p, p)}
            self.assertIn("86x3", pares, campo)

    def test_85x3_fuera_en_256(self):
        for campo in ("secp256k1", "p256"):
            self.assertNotIn("85x3", self._pares(campo))

    def test_sin_m2_en_frontera(self):
        for campo, bits_p, p in u3.CURVAS:
            for pt in u3.frontera_curva(campo, bits_p, p):
                self.assertGreaterEqual(pt["m"], 3, campo)


class TestDiagrama(unittest.TestCase):
    def _fr(self, campo):
        _, bits_p, p = next(c for c in u3.CURVAS if c[0] == campo)
        return u3.frontera_curva(campo, bits_p, p)

    def test_86x3_unico_fuera_rect_5(self):
        for campo, bits_p, p in u3.CURVAS:
            fr = u3.frontera_curva(campo, bits_p, p)
            for nombre in u3.REGLAS:
                for acct in u3.ACCOUNT:
                    self.assertTrue(
                        u3.unico_86x3_fuera_rect(fr, acct, nombre),
                        (campo, nombre, acct))

    def test_64x4_region_exacta_5(self):
        for campo, bits_p, p in u3.CURVAS:
            fr = u3.frontera_curva(campo, bits_p, p)
            for acct in u3.ACCOUNT:
                self.assertTrue(
                    u3.region_64x4(fr, acct, "pass")["region_exacta"],
                    (campo, acct))

    def test_cruce_N16_5(self):
        for campo, bits_p, p in u3.CURVAS:
            fr = u3.frontera_curva(campo, bits_p, p)
            self.assertEqual(
                u3.ganador(fr, 15, 0, "pass", "aditiva"), "64x4", campo)
            self.assertEqual(
                u3.ganador(fr, 16, 0, "pass", "aditiva"), "86x3", campo)

    def test_r2_expulsa_64x4_5(self):
        for campo, bits_p, p in u3.CURVAS:
            fr = u3.frontera_curva(campo, bits_p, p)
            self.assertEqual(
                u3.ganador(fr, 2, 1, "pass", "aditiva"), "64x4", campo)
            self.assertEqual(
                u3.ganador(fr, 2, 2, "pass", "aditiva"), "86x3", campo)


class TestRecibo(unittest.TestCase):
    def test_predicciones(self):
        r = u3.construir_recibo()
        p = r["parte_f_predicciones"]
        self.assertTrue(p["bits_coinciden_5"])
        self.assertTrue(p["m2_vacio_en_5_curvas"])
        self.assertTrue(p["m2_vacio_bits_par_e_impar"])
        self.assertTrue(p["86x3_en_frontera_5"])
        self.assertTrue(p["85x3_excluido_en_256"])
        self.assertTrue(p["86x3_unico_fuera_rect_5_pas"])
        self.assertTrue(p["86x3_unico_fuera_rect_5_todas_reglas"])
        self.assertTrue(p["64x4_region_exacta_pas_5"])
        self.assertTrue(r["resumen"]["todas_predicciones_ok"])
        self.assertEqual(p["fronteras"]["secp256k1"], ["64x4", "86x3"])

    def test_sha256(self):
        r = u3.construir_recibo()
        self.assertEqual(r["sha256"], u3.sha256_canonico(r))

    def test_recibo_disco(self):
        ruta = u3.RUTA_RECIBO
        if not ruta.exists():
            self.skipTest("recibo no generado")
        r = json.loads(ruta.read_text(encoding="utf-8"))
        self.assertEqual(u3.verificar_recibo(r), [])


if __name__ == "__main__":
    unittest.main()
