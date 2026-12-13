#!/usr/bin/env python3
"""Tests de H_ZK_PORT_27 (costo amortizado con Reduce())."""

import copy
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c3_costo_amortizado as ca


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestModelo(unittest.TestCase):
    def test_configs(self):
        p85 = ca.config("bn254", 254, 85, 3)
        p127 = ca.config("bn254", 254, 127, 2)
        p86 = ca.config("bn254", 254, 86, 3)
        p64 = ca.config("bls12_381", 255, 64, 4)
        self.assertEqual((p85["filas_totales"],
                          ca.k_mul_max_r(p85, 0)), (30, 1))
        self.assertEqual((p127["filas_totales"],
                          ca.k_mul_max_r(p127, 0)), (32, 16383))
        self.assertEqual((p86["filas_totales"],
                          ca.k_mul_max_r(p86, 0)), (33, 349524))
        self.assertEqual((p64["filas_totales"],
                          ca.k_mul_max_r(p64, 0)), (32, 15))

    def test_k_no_depende_de_r(self):
        for campo, bits_p, w, m in (
                ("bn254", 254, 85, 3), ("bn254", 254, 127, 2),
                ("bn254", 254, 86, 3), ("bls12_381", 255, 64, 4)):
            p = ca.config(campo, bits_p, w, m)
            valores = {ca.k_mul_max_r(p, r) for r in ca.R_RATIOS}
            self.assertEqual(len(valores), 1)

    def test_reducciones(self):
        self.assertEqual(ca.reducciones(1, 1), 1)
        self.assertEqual(ca.reducciones(2, 1), 2)
        self.assertEqual(ca.reducciones(10, 3), 4)
        self.assertEqual(ca.reducciones(100, 349524), 1)
        self.assertEqual(ca.reducciones(16384, 16383), 2)

    def test_filas_op(self):
        p85 = ca.config("bn254", 254, 85, 3)
        self.assertEqual(ca.filas_op(p85, 0, False), 30)
        self.assertEqual(ca.filas_op(p85, 6, False), 30)
        self.assertEqual(ca.filas_op(p85, 6, True), 30 + 6 * 15)


class TestUmbrales(unittest.TestCase):
    def test_85_vs_86(self):
        p85 = ca.config("bn254", 254, 85, 3)
        p86 = ca.config("bn254", 254, 86, 3)
        u = ca._umbral_rival("bn254", 254, p85, p86, 0, False)
        self.assertEqual(u["C_2"], 6)
        self.assertEqual(u["C_4"], "4")
        self.assertEqual(u["C_inf"], 3)
        self.assertTrue(u["colapsa"])

    def test_85_vs_127(self):
        p85 = ca.config("bn254", 254, 85, 3)
        p127 = ca.config("bn254", 254, 127, 2)
        u = ca._umbral_rival("bn254", 254, p85, p127, 0, False)
        self.assertEqual(u["C_2"], 4)
        self.assertEqual(u["C_4"], "8/3")
        self.assertEqual(u["C_inf"], 2)
        self.assertTrue(u["colapsa"])

    def test_umbral_desde_lista(self):
        u = ca.umbral_85("bls12_381", 0, False)
        rivales = {x["rival"]: x for x in u}
        self.assertEqual(rivales["64x4"]["C_2"], 4)
        self.assertEqual(rivales["86x3"]["C_2"], 6)
        self.assertTrue(all(x["colapsa"] for x in u))


class TestCoste(unittest.TestCase):
    def test_85_vs_86_en_N2(self):
        p85 = ca.config("bn254", 254, 85, 3)
        p86 = ca.config("bn254", 254, 86, 3)
        c6_85 = ca.coste(p85, 2, 0, 6)
        c6_86 = ca.coste(p86, 2, 0, 6)
        self.assertEqual(c6_85["coste"], 72)
        self.assertEqual(c6_86["coste"], 72)
        self.assertLess(ca.coste(p85, 2, 0, 5)["coste"],
                        ca.coste(p86, 2, 0, 5)["coste"])
        self.assertGreater(ca.coste(p85, 2, 0, 7)["coste"],
                           ca.coste(p86, 2, 0, 7)["coste"])

    def test_85_vs_127_en_N2(self):
        p85 = ca.config("bn254", 254, 85, 3)
        p127 = ca.config("bn254", 254, 127, 2)
        self.assertEqual(ca.coste(p85, 2, 0, 4)["coste"],
                         ca.coste(p127, 2, 0, 4)["coste"])
        self.assertLess(ca.coste(p85, 2, 0, 3)["coste"],
                        ca.coste(p127, 2, 0, 3)["coste"])
        self.assertGreater(ca.coste(p85, 2, 0, 5)["coste"],
                           ca.coste(p127, 2, 0, 5)["coste"])


class TestFronteraPractica(unittest.TestCase):
    def test_85_colapsa(self):
        for campo in ("bn254", "bls12_381"):
            for cobrar in (False, True):
                self.assertNotIn("85x3",
                                 ca.frontera_practica(campo, cobrar))

    def test_bn254(self):
        self.assertEqual(ca.frontera_practica("bn254", False), ["127x2"])
        self.assertEqual(ca.frontera_practica("bn254", True),
                         ["127x2", "86x3"])
        g = ca.comparar("bn254", 2, 6, ca.c_red_min, True)
        self.assertEqual(g["ganador"], "86x3")

    def test_bls(self):
        self.assertEqual(ca.frontera_practica("bls12_381", False),
                         ["64x4", "86x3"])
        self.assertEqual(
            ca.comparar("bls12_381", 2, 0, ca.c_red_min, False)["ganador"],
            "64x4")
        self.assertEqual(
            ca.comparar("bls12_381", 16, 0, ca.c_red_min, False)["ganador"],
            "86x3")
        self.assertEqual(
            ca.comparar("bls12_381", 16, 0, lambda p: 14, False)["ganador"],
            "64x4")


class TestCircom(unittest.TestCase):
    def test_desacople(self):
        c = ca._circom()
        q = c["cuadratico_132"]
        self.assertEqual(q["ahorro_desacople"], 390)
        self.assertEqual(q["ahorro_hasta_caja"], 580)
        self.assertEqual(q["margen_compartido"], 116)
        self.assertEqual(q["margen_aislado"], 38)
        self.assertEqual(c["ahorro_desacople_total"], 414)
        cub = {f["id"]: f for f in c["casos"]}["circom_cubic_200"]
        self.assertEqual(cub["ahorro_desacople"], 0)


class TestRecibo(unittest.TestCase):
    def test_predicciones(self):
        r = ca.construir_recibo()
        p = r["parte_g_predicciones"]
        self.assertTrue(p["85x3_colapsa_bn254_libre"])
        self.assertTrue(p["85x3_colapsa_bn254_limb"])
        self.assertTrue(p["85x3_colapsa_bls12_381_libre"])
        self.assertTrue(p["85x3_colapsa_bls12_381_limb"])
        self.assertEqual(p["C_red_min_85"], 15)
        self.assertEqual(p["circom_desacople_132"], 390)

    def test_sha256(self):
        r = ca.construir_recibo()
        self.assertEqual(r["sha256"], ca.sha256_canonico(r))
        self.assertEqual(ca.verificar_recibo(r), [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(ca.construir_recibo()))

    def test_rechaza_alterado(self):
        r = ca.construir_recibo()
        mutado = copy.deepcopy(r)
        mutado["parte_g_predicciones"]["C_red_min_85"] = 14
        self.assertTrue(ca.verificar_recibo(mutado))

    def test_recibo_archivo(self):
        if not ca.RUTA_RECIBO.exists():
            self.skipTest("recibo aun no generado")
        r = json.loads(ca.RUTA_RECIBO.read_text(encoding="utf-8"))
        self.assertEqual(ca.verificar_recibo(r), [])


if __name__ == "__main__":
    unittest.main()
