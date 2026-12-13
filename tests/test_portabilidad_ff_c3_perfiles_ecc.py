#!/usr/bin/env python3
"""Tests de H_ZK_PORT_28 (Reduce() completo y perfiles ECC)."""

import copy
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c3_perfiles_ecc as pe


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestReglas(unittest.TestCase):
    def test_valores(self):
        esperado = {
            "bn254": {
                "min": {"85x3": 15, "127x2": 16, "86x3": 15},
                "pass": {"85x3": 30, "127x2": 32, "86x3": 33},
                "full_q": {"85x3": 45, "127x2": 48, "86x3": 48},
                "double": {"85x3": 60, "127x2": 64, "86x3": 66},
                "m_scaled": {"85x3": 90, "127x2": 64, "86x3": 99},
            },
            "bls12_381": {
                "min": {"85x3": 15, "64x4": 16, "86x3": 15},
                "pass": {"85x3": 30, "64x4": 32, "86x3": 33},
                "full_q": {"85x3": 45, "64x4": 48, "86x3": 48},
                "double": {"85x3": 60, "64x4": 64, "86x3": 66},
                "m_scaled": {"85x3": 90, "64x4": 128, "86x3": 99},
            },
        }
        for campo, reglas in esperado.items():
            for nombre, c_red in reglas.items():
                regla = pe.REGLAS[nombre]
                for config, valor in c_red.items():
                    w, m = (int(x) for x in config.split("x"))
                    p = pe.config(campo, w, m)
                    self.assertEqual(regla(p), valor)


class TestFases(unittest.TestCase):
    def _runs(self, campo, nombre, cobrar=False):
        return pe.mapa_fases(campo, pe.REGLAS[nombre], cobrar)

    def test_bls_pass(self):
        m = self._runs("bls12_381", "pass")
        self.assertEqual(m["runs"], [
            {"desde": 1, "hasta": 1, "ganador": "85x3"},
            {"desde": 2, "hasta": 15, "ganador": "64x4"},
            {"desde": 16, "hasta": 60, "ganador": "86x3"},
        ])
        self.assertEqual(m["primer_cambio_64_86"], 16)
        self.assertFalse(m["vuelve_64"])
        self.assertFalse(m["cambio_en_8_9"])

    def test_bls_min_serrucho(self):
        m = self._runs("bls12_381", "min")
        self.assertEqual(m["primer_cambio_64_86"], 16)
        self.assertTrue(m["vuelve_64"])
        self.assertFalse(m["cambio_en_8_9"])
        self.assertIn({"desde": 17, "hasta": 30, "ganador": "64x4"},
                      m["runs"])

    def test_bls_m_scaled(self):
        m = self._runs("bls12_381", "m_scaled")
        self.assertEqual(m["runs"], [
            {"desde": 1, "hasta": 1, "ganador": "85x3"},
            {"desde": 2, "hasta": 60, "ganador": "86x3"},
        ])
        self.assertIsNone(m["primer_cambio_64_86"])
        self.assertFalse(m["vuelve_64"])

    def test_sin_cruce_8_9(self):
        for campo in ("bn254", "bls12_381"):
            for nombre in pe.REGLAS:
                for cobrar in (False, True):
                    self.assertFalse(
                        self._runs(campo, nombre, cobrar)["cambio_en_8_9"])


class TestAmortizado(unittest.TestCase):
    def test_bn254_127(self):
        for nombre, regla in pe.REGLAS.items():
            self.assertEqual(
                pe.amortizado("bn254", regla, False)["ganador"], "127x2")

    def test_bls_86(self):
        for nombre, regla in pe.REGLAS.items():
            self.assertEqual(
                pe.amortizado("bls12_381", regla, False)["ganador"],
                "86x3")

    def test_umbral_bn254(self):
        u = pe.umbral_amortizado("bn254", pe.REGLAS["pass"])
        self.assertEqual(u["retador"], "127x2")
        self.assertTrue(u["retador_gana_amortizado"])
        self.assertLess(Fraction(u["delta_para_cruce"]), 0)
        self.assertGreater(Fraction(u["umbral_C_retador"]), 16383)

    def test_umbral_bls(self):
        u = pe.umbral_amortizado("bls12_381", pe.REGLAS["pass"])
        self.assertEqual(u["retador"], "64x4")
        self.assertFalse(u["retador_gana_amortizado"])
        self.assertGreater(Fraction(u["delta_para_cruce"]), 0)
        self.assertLess(Fraction(u["umbral_C_retador"]), 16)


class TestPerfiles(unittest.TestCase):
    def test_bn254(self):
        libre = {f["perfil"]: f["ganador"]
                 for f in pe.perfiles("bn254", pe.REGLAS["pass"], False)}
        limb = {f["perfil"]: f["ganador"]
                for f in pe.perfiles("bn254", pe.REGLAS["pass"], True)}
        self.assertEqual(set(libre.values()), {"127x2"})
        self.assertEqual(set(limb.values()), {"86x3"})

    def test_bls(self):
        libre = {f["perfil"]: f["ganador"]
                 for f in pe.perfiles("bls12_381", pe.REGLAS["pass"],
                                      False)}
        limb = {f["perfil"]: f["ganador"]
                for f in pe.perfiles("bls12_381", pe.REGLAS["pass"],
                                     True)}
        self.assertEqual(libre["duplicacion_jacobiana"], "64x4")
        self.assertEqual(libre["suma_mixta_jacobiana"], "64x4")
        self.assertEqual(libre["fp2_karatsuba"], "64x4")
        self.assertEqual(libre["escalar_256"], "86x3")
        self.assertEqual(set(limb.values()), {"86x3"})


class TestCircom(unittest.TestCase):
    def test_desacople(self):
        c = pe.ca._circom()
        self.assertEqual(c["ahorro_desacople_total"], 414)
        q = c["cuadratico_132"]
        self.assertEqual(q["ahorro_desacople"], 390)
        self.assertEqual(q["ahorro_hasta_caja"], 580)
        self.assertEqual(q["margen_compartido"], 116)
        self.assertEqual(q["margen_aislado"], 38)


class TestRecibo(unittest.TestCase):
    def test_predicciones(self):
        r = pe.construir_recibo()
        p = r["parte_e_predicciones"]
        for campo in ("bn254", "bls12_381"):
            for nombre in pe.REGLAS:
                self.assertFalse(p["cruce_8_9_%s_%s" % (campo, nombre)])
        for nombre in ("min", "pass", "full_q", "double"):
            self.assertTrue(
                p["cruce_16_bls12_381_%s" % nombre])
        self.assertFalse(p["cruce_16_bls12_381_m_scaled"])
        self.assertTrue(p["serrucho_bls12_381_min"])
        self.assertFalse(p["serrucho_bls12_381_pass"])
        self.assertEqual(p["perfiles_libre_bn254_pass"], ["127x2"])
        self.assertEqual(p["perfiles_libre_bls12_381_pass"],
                         ["64x4", "86x3"])
        self.assertEqual(p["perfiles_limb_bn254_pass"], ["86x3"])
        self.assertEqual(p["perfiles_limb_bls12_381_pass"], ["86x3"])
        self.assertEqual(p["circom_desacople_total"], 414)

    def test_sha256(self):
        r = pe.construir_recibo()
        self.assertEqual(r["sha256"], pe.sha256_canonico(r))
        self.assertEqual(pe.verificar_recibo(r), [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(pe.construir_recibo()))

    def test_rechaza_alterado(self):
        r = pe.construir_recibo()
        mutado = copy.deepcopy(r)
        mutado["parte_e_predicciones"]["circom_desacople_132"] = 580
        self.assertTrue(pe.verificar_recibo(mutado))

    def test_recibo_archivo(self):
        if not pe.RUTA_RECIBO.exists():
            self.skipTest("recibo aun no generado")
        r = json.loads(pe.RUTA_RECIBO.read_text(encoding="utf-8"))
        self.assertEqual(pe.verificar_recibo(r), [])


if __name__ == "__main__":
    unittest.main()
