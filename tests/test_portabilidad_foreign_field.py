"""Tests exactos de H_ZK_PORT_6.

Solo int. Sin float, sin reloj, sin red.
"""

import json
import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_acarreo as pa
import portabilidad_foreign_field as ff


M31 = (1 << 31) - 1
BABYBEAR = (1 << 31) - (1 << 27) + 1
GOLDILOCKS = (1 << 64) - (1 << 32) + 1
BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BLS12_381 = 52435875175126190479447740508185965837690552500527637822603658699938581184513


class TestLey1(unittest.TestCase):
    def test_w_ff(self):
        esperado = {
            "M31": 12,
            "BabyBear": 12,
            "Goldilocks": 29,
            "BN254": 125,
            "BLS12-381": 126,
        }
        for nombre, p in ff.CUERPOS:
            self.assertEqual(ff.w_ff(p, 256)["w_ff"], esperado[nombre],
                             nombre)

    def test_drop(self):
        esperado = {
            "M31": 1,
            "BabyBear": 1,
            "Goldilocks": 1,
            "BN254": 1,
            "BLS12-381": 0,
        }
        for nombre, p in ff.CUERPOS:
            wf = ff.w_ff(p, 256)
            ws = pa.w_safe(p, 256)
            self.assertEqual(ws["w_safe"] - wf["w_ff"], esperado[nombre],
                             nombre)

    def test_efe_exacto(self):
        self.assertLess(ff.E_ff(9, 29), GOLDILOCKS)
        self.assertGreaterEqual(ff.E_ff(9, 30), GOLDILOCKS)
        self.assertLess(ff.E_ff(22, 12), BABYBEAR)
        self.assertGreaterEqual(ff.E_ff(20, 13), BABYBEAR)
        self.assertLess(ff.E_ff(22, 12), M31)
        self.assertGreaterEqual(ff.E_ff(20, 13), M31)
        self.assertLess(ff.E_ff(3, 125), BN254)
        self.assertGreaterEqual(ff.E_ff(3, 126), BN254)
        self.assertLess(ff.E_ff(3, 126), BLS12_381)
        self.assertGreaterEqual(ff.E_ff(3, 127), BLS12_381)

    def test_delta_ff(self):
        esperado = {
            "M31": 1409642451,
            "BabyBear": 1275424725,
            "Goldilocks": 13258597317474254831,
            "BN254": 11032734505840881901286625900692783727772191592528521852261195771052633882619,
            "BLS12-381": 9013841711132617195608621129928000393650084759945007082331344867408520151035,
        }
        for nombre, p in ff.CUERPOS:
            self.assertEqual(ff.w_ff(p, 256)["Delta_ff"], esperado[nombre],
                             nombre)

    def test_w_ff_menor_igual(self):
        for nombre, p in ff.CUERPOS:
            wf = ff.w_ff(p, 256)
            ws = pa.w_safe(p, 256)
            self.assertLessEqual(wf["w_ff"], ws["w_safe"], nombre)

    def test_bls_sin_caida(self):
        self.assertEqual(ff.w_ff(BLS12_381, 256)["w_ff"], 126)
        self.assertEqual(pa.w_safe(BLS12_381, 256)["w_safe"], 126)

    def test_caida_estricta(self):
        for nombre, p in (("M31", M31), ("BabyBear", BABYBEAR),
                          ("Goldilocks", GOLDILOCKS), ("BN254", BN254)):
            wf = ff.w_ff(p, 256)
            ws = pa.w_safe(p, 256)
            self.assertLess(wf["w_ff"], ws["w_safe"], nombre)

    def test_E_safe(self):
        for nombre, p in (("M31", M31), ("BabyBear", BABYBEAR),
                          ("Goldilocks", GOLDILOCKS), ("BN254", BN254)):
            ws = pa.w_safe(p, 256)
            self.assertGreaterEqual(ff.E_ff(ws["m_safe"], ws["w_safe"]), p,
                                    nombre)
        ws = pa.w_safe(BLS12_381, 256)
        self.assertLess(ff.E_ff(ws["m_safe"], ws["w_safe"]), BLS12_381)
        self.assertEqual(ws["w_safe"], ff.w_ff(BLS12_381, 256)["w_ff"])


class TestLey2(unittest.TestCase):
    def test_goldilocks_w_ff(self):
        c = ff.cotas_acarreo(GOLDILOCKS, 9, 29)
        self.assertEqual(c["K_min"], -4831838200)
        self.assertEqual(c["K_max"], 4831838199)
        self.assertEqual(c["rango"], 9663676399)
        self.assertEqual(c["offset"], 4831838200)
        self.assertTrue(c["rango_menor_p"])
        self.assertEqual(c["K_min_mas_K_max"], -1)
        self.assertEqual(c["K_min_abs"], 4831838200)

    def test_babybear_w_ff(self):
        c = ff.cotas_acarreo(BABYBEAR, 22, 12)
        self.assertEqual(c["K_min"], -90091)
        self.assertEqual(c["K_max"], 90090)
        self.assertEqual(c["rango"], 180181)
        self.assertEqual(c["offset"], 90091)
        self.assertTrue(c["rango_menor_p"])

    def test_m31_w_ff(self):
        c = ff.cotas_acarreo(M31, 22, 12)
        self.assertEqual(c["K_min"], -90091)
        self.assertEqual(c["K_max"], 90090)
        self.assertEqual(c["rango"], 180181)
        self.assertTrue(c["rango_menor_p"])

    def test_bn254_w_ff(self):
        c = ff.cotas_acarreo(BN254, 3, 125)
        self.assertEqual(
            c["K_min"],
            -127605887595351923798765477786913079294)
        self.assertEqual(
            c["K_max"],
            127605887595351923798765477786913079293)
        self.assertEqual(
            c["rango"],
            255211775190703847597530955573826158587)
        self.assertEqual(
            c["offset"],
            127605887595351923798765477786913079294)
        self.assertTrue(c["rango_menor_p"])

    def test_bls_w_ff(self):
        c = ff.cotas_acarreo(BLS12_381, 3, 126)
        self.assertEqual(
            c["K_min"],
            -255211775190703847597530955573826158590)
        self.assertEqual(
            c["K_max"],
            255211775190703847597530955573826158589)
        self.assertEqual(
            c["rango"],
            510423550381407695195061911147652317179)
        self.assertTrue(c["rango_menor_p"])

    def test_rango_w_safe(self):
        for nombre, p in ff.CUERPOS:
            ws = pa.w_safe(p, 256)
            c = ff.cotas_acarreo(p, ws["m_safe"], ws["w_safe"])
            self.assertLess(c["rango"], p, nombre)

    def test_cotas_exactas(self):
        for p, m, w in ((GOLDILOCKS, 9, 29), (BABYBEAR, 22, 12),
                        (M31, 22, 12), (BN254, 3, 125),
                        (BLS12_381, 3, 126)):
            c = ff.cotas_acarreo(p, m, w)
            L = (1 << w) - 1
            self.assertEqual(c["D_max"], m * L * L)
            self.assertEqual(c["D_min"], -(m * L * L + L))
            self.assertEqual(c["E_ff"], c["D_max"] - c["D_min"])
            self.assertEqual(c["E_ff"], ff.E_ff(m, w))

    def test_offset(self):
        for p, m, w in ((GOLDILOCKS, 9, 29), (BABYBEAR, 22, 12),
                        (M31, 22, 12), (BN254, 3, 125),
                        (BLS12_381, 3, 126)):
            c = ff.cotas_acarreo(p, m, w)
            self.assertEqual(c["K_min"] + c["offset"], 0)
            self.assertEqual(c["K_max"] + c["offset"], c["rango"])
            self.assertEqual(c["K_min_abs"] + c["K_max"], c["rango"])


class TestTestigos(unittest.TestCase):
    def test_goldilocks_w_safe(self):
        t0 = ff.testigo_global(GOLDILOCKS, 30, 9, "cero")
        tp = ff.testigo_global(GOLDILOCKS, 30, 9, "p")
        self.assertEqual(t0["suma_campo"], 0)
        self.assertEqual(tp["suma_campo"], 0)
        self.assertEqual(t0["suma_entera"], -GOLDILOCKS)
        self.assertEqual(tp["suma_entera"], -GOLDILOCKS * (BN254 + 1))
        self.assertTrue(t0["statement_false"])
        self.assertTrue(tp["statement_false"])
        self.assertTrue(t0["raw_menor_p"])
        self.assertTrue(tp["raw_menor_p"])
        self.assertFalse(t0["E_ff_menor_p"])
        self.assertFalse(tp["E_ff_menor_p"])
        self.assertTrue(t0["D_abs_menor_p"])
        self.assertTrue(tp["D_abs_menor_p"])
        self.assertTrue(t0["carries_dentro"])
        self.assertTrue(tp["carries_dentro"])
        self.assertTrue(t0["limbs_ok"])
        self.assertTrue(tp["limbs_ok"])
        self.assertTrue(t0["M_limbs_ok"])
        self.assertTrue(tp["M_limbs_ok"])
        self.assertTrue(t0["outs_limbs_ok"])
        self.assertTrue(tp["outs_limbs_ok"])
        self.assertTrue(t0["reconstruye"])
        self.assertTrue(tp["reconstruye"])
        self.assertTrue(t0["verificacion"]["valida"])
        self.assertTrue(tp["verificacion"]["valida"])
        self.assertEqual(t0["restricciones"]["total"], 1134)
        self.assertEqual(tp["restricciones"]["total"], 1134)
        self.assertNotEqual(t0["Q"], tp["Q"])
        self.assertNotEqual(t0["suma_entera"], tp["suma_entera"])
        self.assertNotEqual(t0["carries"], tp["carries"])
        self.assertEqual(t0["carry_final"], -1)
        self.assertEqual(tp["carry_final"], -1)
        self.assertEqual(t0["A"], [0] * 9)
        self.assertEqual(t0["B"], [0] * 9)
        self.assertEqual(t0["R"], GOLDILOCKS)
        self.assertEqual(t0["m_externo"], BN254)

    def test_babybear_w_safe(self):
        t0 = ff.testigo_global(BABYBEAR, 13, 20, "cero")
        tp = ff.testigo_global(BABYBEAR, 13, 20, "p")
        self.assertEqual(t0["suma_campo"], 0)
        self.assertEqual(tp["suma_campo"], 0)
        self.assertEqual(t0["suma_entera"], -BABYBEAR)
        self.assertEqual(tp["suma_entera"], -BABYBEAR * (BN254 + 1))
        self.assertTrue(t0["statement_false"])
        self.assertTrue(tp["statement_false"])
        self.assertTrue(t0["raw_menor_p"])
        self.assertFalse(t0["E_ff_menor_p"])
        self.assertTrue(t0["D_abs_menor_p"])
        self.assertTrue(tp["D_abs_menor_p"])
        self.assertTrue(t0["carries_dentro"])
        self.assertTrue(tp["carries_dentro"])
        self.assertTrue(t0["verificacion"]["valida"])
        self.assertTrue(tp["verificacion"]["valida"])
        self.assertEqual(t0["restricciones"]["total"], 1160)
        self.assertNotEqual(t0["Q"], tp["Q"])
        self.assertNotEqual(t0["suma_entera"], tp["suma_entera"])
        self.assertNotEqual(t0["carries"], tp["carries"])
        self.assertEqual(t0["carry_final"], -1)
        self.assertEqual(tp["carry_final"], -1)

    def test_contraejemplo_w_ff_goldilocks(self):
        t0 = ff.testigo_global(GOLDILOCKS, 29, 9, "cero")
        tp = ff.testigo_global(GOLDILOCKS, 29, 9, "p")
        self.assertEqual(t0["suma_campo"], 0)
        self.assertEqual(tp["suma_campo"], 0)
        self.assertEqual(t0["suma_entera"], -GOLDILOCKS)
        self.assertEqual(tp["suma_entera"], -GOLDILOCKS * (BN254 + 1))
        self.assertTrue(t0["E_ff_menor_p"])
        self.assertTrue(tp["E_ff_menor_p"])
        self.assertTrue(t0["raw_menor_p"])
        self.assertTrue(t0["D_abs_menor_p"])
        self.assertTrue(tp["D_abs_menor_p"])
        self.assertTrue(t0["carries_dentro"])
        self.assertTrue(tp["carries_dentro"])
        self.assertTrue(t0["statement_false"])
        self.assertTrue(tp["statement_false"])
        self.assertTrue(t0["verificacion"]["valida"])
        self.assertTrue(tp["verificacion"]["valida"])
        self.assertEqual(t0["restricciones"]["total"], 1098)
        self.assertNotEqual(t0["Q"], tp["Q"])
        self.assertNotEqual(t0["suma_entera"], tp["suma_entera"])
        self.assertNotEqual(t0["carries"], tp["carries"])

    def test_contraejemplo_w_ff_babybear(self):
        t0 = ff.testigo_global(BABYBEAR, 12, 22, "cero")
        tp = ff.testigo_global(BABYBEAR, 12, 22, "p")
        self.assertEqual(t0["suma_campo"], 0)
        self.assertEqual(tp["suma_campo"], 0)
        self.assertEqual(t0["suma_entera"], -BABYBEAR)
        self.assertEqual(tp["suma_entera"], -BABYBEAR * (BN254 + 1))
        self.assertTrue(t0["E_ff_menor_p"])
        self.assertTrue(tp["E_ff_menor_p"])
        self.assertTrue(t0["D_abs_menor_p"])
        self.assertTrue(tp["D_abs_menor_p"])
        self.assertTrue(t0["carries_dentro"])
        self.assertTrue(tp["carries_dentro"])
        self.assertTrue(t0["verificacion"]["valida"])
        self.assertTrue(tp["verificacion"]["valida"])
        self.assertEqual(t0["restricciones"]["total"], 4 * 22 * 12 + 6 * 22)
        self.assertNotEqual(t0["Q"], tp["Q"])
        self.assertNotEqual(t0["suma_entera"], tp["suma_entera"])
        self.assertNotEqual(t0["carries"], tp["carries"])

    def test_contraejemplo_w_ff_m31(self):
        t0 = ff.testigo_global(M31, 12, 22, "cero")
        tp = ff.testigo_global(M31, 12, 22, "p")
        self.assertEqual(t0["suma_campo"], 0)
        self.assertEqual(tp["suma_campo"], 0)
        self.assertEqual(t0["suma_entera"], -M31)
        self.assertEqual(tp["suma_entera"], -M31 * (BN254 + 1))
        self.assertTrue(t0["E_ff_menor_p"])
        self.assertTrue(tp["E_ff_menor_p"])
        self.assertTrue(t0["D_abs_menor_p"])
        self.assertTrue(tp["D_abs_menor_p"])
        self.assertTrue(t0["carries_dentro"])
        self.assertTrue(tp["carries_dentro"])
        self.assertTrue(t0["verificacion"]["valida"])
        self.assertTrue(tp["verificacion"]["valida"])
        self.assertEqual(t0["restricciones"]["total"], 4 * 22 * 12 + 6 * 22)
        self.assertNotEqual(t0["Q"], tp["Q"])
        self.assertNotEqual(t0["suma_entera"], tp["suma_entera"])
        self.assertNotEqual(t0["carries"], tp["carries"])

    def test_mismo_publico(self):
        for p, w, m in ((GOLDILOCKS, 30, 9), (BABYBEAR, 13, 20),
                        (GOLDILOCKS, 29, 9), (BABYBEAR, 12, 22),
                        (M31, 12, 22)):
            t0 = ff.testigo_global(p, w, m, "cero")
            tp = ff.testigo_global(p, w, m, "p")
            self.assertEqual(t0["A"], tp["A"])
            self.assertEqual(t0["B"], tp["B"])
            self.assertEqual(t0["M_limbs"], tp["M_limbs"])
            self.assertEqual(t0["R"], tp["R"])
            self.assertNotEqual(t0["Q"], tp["Q"])

    def test_outs_limbs(self):
        for p, w, m in ((GOLDILOCKS, 30, 9), (BABYBEAR, 13, 20),
                        (GOLDILOCKS, 29, 9), (BABYBEAR, 12, 22),
                        (M31, 12, 22)):
            for modo in ("cero", "p"):
                t = ff.testigo_global(p, w, m, modo)
                self.assertTrue(all(0 <= x < (1 << w)
                                    for x in t["outs"][:-1]))
                self.assertEqual(t["carry_final"], -1)
                self.assertTrue(t["reconstruye"])


class TestRecibo(unittest.TestCase):
    @staticmethod
    def _sin_float(objeto):
        if isinstance(objeto, float):
            raise AssertionError("el recibo contiene un float")
        if isinstance(objeto, dict):
            for valor in objeto.values():
                TestRecibo._sin_float(valor)
        elif isinstance(objeto, (list, tuple)):
            for valor in objeto:
                TestRecibo._sin_float(valor)

    def test_recomputa(self):
        recibo = ff.construir_recibo()
        self.assertEqual(ff.verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], ff.sha256_canonico(recibo))
        self.assertEqual(recibo["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-6")
        self._sin_float(recibo)

    def test_determinista(self):
        a = ff.construir_recibo()
        b = ff.construir_recibo()
        self.assertEqual(a, b)
        self.assertEqual(a["sha256"], b["sha256"])

    def test_en_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_FOREIGN_FIELD.json")
        if not os.path.exists(ruta):
            self.skipTest("recibo no emitido")
        with open(ruta, "r", encoding="utf-8") as f:
            recibo = json.load(f)
        self.assertEqual(ff.verificar_recibo(recibo), [])

    def test_ley1(self):
        recibo = ff.construir_recibo()
        for fila in recibo["ley1"]:
            self.assertTrue(fila["E_ff_menor_p"])
            self.assertGreaterEqual(fila["Delta_ff"], 0)
            self.assertEqual(fila["drop"], fila["w_safe"] - fila["w_ff"])
            self.assertEqual(fila["caida_estricta"],
                             fila["w_ff"] < fila["w_safe"])

    def test_ley2(self):
        recibo = ff.construir_recibo()
        for fila in recibo["ley2"]:
            self.assertTrue(fila["cotas_ff"]["rango_menor_p"])
            self.assertTrue(fila["cotas_safe"]["rango_menor_p"])
            self.assertGreaterEqual(fila["cotas_ff"]["holgura"], 0)

    def test_testigos(self):
        recibo = ff.construir_recibo()
        for caso in recibo["testigos_w_safe"]:
            self.assertTrue(caso["raw_producto_menor_p"])
            self.assertTrue(caso["E_ff_mayor_p"])
            self.assertTrue(caso["comparacion"]["mismo_publico"])
            self.assertTrue(caso["comparacion"]["Q_distinto"])
            self.assertTrue(caso["comparacion"]["suma_campo_ambas_cero"])
            self.assertTrue(caso["comparacion"]["suma_entera_distinta"])
            self.assertTrue(caso["comparacion"]["carries_distintos"])
            self.assertTrue(caso["comparacion"]["statement_false"])
        for caso in recibo["contraejemplo_w_ff"]:
            self.assertTrue(caso["E_ff_menor_p"])
            self.assertTrue(caso["comparacion"]["suma_campo_ambas_cero"])
            self.assertTrue(caso["comparacion"]["suma_entera_distinta"])
            self.assertTrue(caso["comparacion"]["statement_false"])
            self.assertTrue(caso["witness_q0"]["carries_dentro"])
            self.assertTrue(caso["witness_qp"]["carries_dentro"])


if __name__ == "__main__":
    unittest.main()
