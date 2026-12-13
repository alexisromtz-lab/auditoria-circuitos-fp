#!/usr/bin/env python3
"""Tests de H_ZK_PORT_29 (fan-in aditivo r y pre-reduccion forzada)."""

import copy
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c3_fanin_aditivo as fa
import portabilidad_ff_c3_signo_lookup as sl


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestCota(unittest.TestCase):
    def test_base_igual_cota_signo(self):
        for campo in ("bn254", "bls12_381"):
            bits_p = dict(fa.CAMPOS)[campo]
            for w, m in fa.CONFIGS[campo]:
                p = fa.ca.config(campo, bits_p, w, m)
                base = fa.cota_fanin(w, m, m, 0, 1, 1)
                self.assertEqual(base["bits_signo"], p["bits_signo"])
                self.assertEqual(base["S_max"],
                                 sl.cota_signo(w, m, m, 0, 1)["S_max"])

    def test_f_uno(self):
        c = fa.cota_fanin(64, 4, 4, 0, 1, 1)
        self.assertEqual(c["bits_signo"], 68)
        self.assertEqual(c["f"], 1)


class TestUmbrales(unittest.TestCase):
    def test_r_crit_exactos(self):
        esperado = {
            "bn254": {"85x3": 0, "127x2": 89, "86x3": 417},
            "bls12_381": {"85x3": 0, "64x4": 1, "86x3": 417},
        }
        for campo, d in esperado.items():
            for cfg, rc in d.items():
                w, m = (int(x) for x in cfg.split("x"))
                p = fa.ca.config(campo, dict(fa.CAMPOS)[campo], w, m)
                self.assertEqual(fa.r_crit(p), rc)

    def test_64x4_desborda_en_r2(self):
        p = fa.ca.config("bls12_381", 255, 64, 4)
        self.assertEqual(fa.r_crit(p), 1)
        self.assertEqual(fa.primer_r_forzado(p), 2)
        bits = fa.cota_fanin(64, 4, 4, 0, 1, 3)["bits_signo"]
        self.assertEqual(bits, 72)
        self.assertGreater(bits, p["range_bits"])

    def test_86x3_y_127x2_sin_pre_red_r5(self):
        p86 = fa.ca.config("bls12_381", 255, 86, 3)
        p127 = fa.ca.config("bn254", 254, 127, 2)
        self.assertEqual(fa.pre_reducciones(5, fa.r_crit(p86)), 0)
        self.assertEqual(fa.pre_reducciones(5, fa.r_crit(p127)), 0)
        self.assertEqual(fa.pre_reducciones(5, fa.r_crit(
            fa.ca.config("bls12_381", 255, 64, 4))), 2)


class TestPreReducciones(unittest.TestCase):
    def test_valores(self):
        self.assertEqual(fa.pre_reducciones(0, 1), 0)
        self.assertEqual(fa.pre_reducciones(1, 1), 0)
        self.assertEqual(fa.pre_reducciones(2, 1), 1)
        self.assertEqual(fa.pre_reducciones(5, 1), 2)
        self.assertEqual(fa.pre_reducciones(4, 89), 0)
        self.assertEqual(fa.pre_reducciones(417, 417), 0)
        self.assertEqual(fa.pre_reducciones(418, 417), 1)

    def test_negativo(self):
        with self.assertRaises(ValueError):
            fa.pre_reducciones(-1, 1)


class TestPerfiles(unittest.TestCase):
    def test_bls_86x3_unico(self):
        for nombre, regla in fa.REGLAS.items():
            ganadores = {f["ganador"] for f in fa.perfiles(
                "bls12_381", regla)}
            self.assertEqual(ganadores, {"86x3"})

    def test_bn254_127x2(self):
        for nombre, regla in fa.REGLAS.items():
            ganadores = {f["ganador"] for f in fa.perfiles(
                "bn254", regla)}
            self.assertEqual(ganadores, {"127x2"})

    def test_64x4_cae_en_jacobiano(self):
        filas = {f["perfil"]: f for f in fa.perfiles(
            "bls12_381", fa.REGLAS["pass"])}
        dup = filas["duplicacion_jacobiana"]
        self.assertEqual(dup["ganador"], "86x3")
        c64 = [c for c in dup["costes"] if c["config"] == "64x4"][0]
        self.assertEqual(c64["pre_reducciones"], 2)
        self.assertEqual(c64["coste"], 704)


class TestBarrido(unittest.TestCase):
    def test_bls_pass_secuencia(self):
        seq = [f["ganador"] for f in fa.barrido_r(
            "bls12_381", fa.REGLAS["pass"])]
        self.assertEqual(seq[:2], ["64x4", "64x4"])
        self.assertTrue(all(g == "86x3" for g in seq[2:]))

    def test_bls_m_scaled_sin_64x4(self):
        seq = [f["ganador"] for f in fa.barrido_r(
            "bls12_381", fa.REGLAS["m_scaled"])]
        self.assertNotIn("64x4", seq)

    def test_bn254_siempre_127(self):
        for nombre, regla in fa.REGLAS.items():
            seq = [f["ganador"] for f in fa.barrido_r("bn254", regla)]
            self.assertEqual(set(seq), {"127x2"})


class TestRecibo(unittest.TestCase):
    def test_predicciones(self):
        p = fa.construir_recibo()["parte_e_predicciones"]
        self.assertEqual(p["rcrit_64x4"], 1)
        self.assertEqual(p["primer_r_64x4"], 2)
        self.assertEqual(p["bits_64x4_r2"], 72)
        self.assertTrue(p["desborde_64x4_r2"])
        self.assertEqual(p["rcrit_127x2"], 89)
        self.assertEqual(p["rcrit_86x3"], 417)
        self.assertEqual(p["pre_red_64x4_r2"], 1)
        self.assertEqual(p["pre_red_86x3_r5"], 0)
        for nombre in ("min", "pass", "full_q", "double"):
            self.assertTrue(p["bls_64x4_solo_r01_%s" % nombre])
        self.assertFalse(p["bls_64x4_solo_r01_m_scaled"])
        for nombre in fa.REGLAS:
            self.assertTrue(p["bls_86x3_desde_r2_%s" % nombre])
            self.assertTrue(p["bn254_127x2_todo_%s" % nombre])
            self.assertEqual(p["perfiles_bls12_381_%s" % nombre],
                             ["86x3"])
            self.assertEqual(p["perfiles_bn254_%s" % nombre], ["127x2"])

    def test_resumen(self):
        r = fa.construir_recibo()
        self.assertTrue(r["resumen"]["bls_86x3_unico_perfiles"])
        self.assertTrue(r["resumen"]["bn254_127x2_unico_perfiles"])
        self.assertEqual(r["resumen"]["rcrit"]["bls12_381"]["64x4"], 1)

    def test_sha256(self):
        r = fa.construir_recibo()
        self.assertEqual(r["sha256"], fa.sha256_canonico(r))
        self.assertEqual(fa.verificar_recibo(r), [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(fa.construir_recibo()))

    def test_rechaza_alterado(self):
        r = fa.construir_recibo()
        mutado = copy.deepcopy(r)
        mutado["parte_b_umbrales"]["bls12_381"]["64x4"]["r_crit"] = 2
        self.assertTrue(fa.verificar_recibo(mutado))

    def test_recibo_archivo(self):
        if not fa.RUTA_RECIBO.exists():
            self.skipTest("recibo aun no generado")
        r = json.loads(fa.RUTA_RECIBO.read_text(encoding="utf-8"))
        self.assertEqual(fa.verificar_recibo(r), [])


if __name__ == "__main__":
    unittest.main()
