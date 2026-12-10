"""Tests exactos de H_ZK_PORT_5.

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
import portabilidad_multilimb as ml


M31 = (1 << 31) - 1
BABYBEAR = (1 << 31) - (1 << 27) + 1
GOLDILOCKS = (1 << 64) - (1 << 32) + 1
BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BLS12_381 = 52435875175126190479447740508185965837690552500527637822603658699938581184513


class TestMinkowski(unittest.TestCase):
    def test_m_mink_igual_m_crit(self):
        for nombre, p, w in pa.MATRIZ_LEY1:
            self.assertEqual(pa.m_mink(p, w), ml.m_crit(p, w),
                             "%s/w=%d" % (nombre, w))

    def test_m_mink_exacto(self):
        for nombre, p, w in pa.MATRIZ_LEY1:
            m = pa.m_mink(p, w)
            self.assertGreater(1 << (w * m), p,
                               "%s/w=%d" % (nombre, w))
            if m > 1:
                self.assertLessEqual(1 << (w * (m - 1)), p,
                                     "%s/w=%d" % (nombre, w))

    def test_m_vol_brecha_goldilocks(self):
        self.assertEqual(ml.m_crit(GOLDILOCKS, 32), 2)
        self.assertEqual(pa.m_vol(GOLDILOCKS, 32), 3)

    def test_m_vol_brecha_m31(self):
        self.assertEqual(ml.m_crit(M31, 31), 1)
        self.assertEqual(pa.m_vol(M31, 31), 2)

    def test_m_vol_sin_brecha(self):
        self.assertEqual(pa.m_vol(BABYBEAR, 31), 1)
        self.assertEqual(pa.m_vol(GOLDILOCKS, 64), 1)
        self.assertEqual(pa.m_vol(M31, 30), 2)
        self.assertEqual(pa.m_vol(BABYBEAR, 16), 2)

    def test_norma_base(self):
        self.assertEqual(pa.testigo_base(GOLDILOCKS, 32)["norma_linf"],
                         (1 << 32) - 1)
        self.assertEqual(pa.testigo_base(M31, 16)["norma_linf"], 65535)
        self.assertEqual(pa.testigo_base(BABYBEAR, 16)["norma_linf"], 30720)

    def test_resonancia_goldilocks(self):
        r = pa.resonancia_goldilocks()
        self.assertEqual(r["norma_linf"], 1)
        self.assertEqual(r["m"], 3)
        self.assertEqual(r["m_crit"], 2)
        self.assertFalse(r["es_minima"])
        self.assertEqual(r["limbs_a"], [1, 0, 1])
        self.assertEqual(r["limbs_b"], [0, 1, 0])
        self.assertEqual(r["publico"], 1 << 32)

    def test_resonancia_m31(self):
        r = pa.resonancia_m31()
        self.assertEqual(r["norma_linf"], 2)
        self.assertEqual(r["m"], 3)
        self.assertEqual(r["m_crit"], 2)
        self.assertFalse(r["es_minima"])
        self.assertEqual(r["limbs_a"], [2, 0, 0])
        self.assertEqual(r["limbs_b"], [0, 0, 1])
        self.assertEqual(r["delta"], [2, 0, -1])
        self.assertEqual(r["pesos"], [1, 1 << 16, 2])
        self.assertEqual(r["publico"], 2)
        self.assertEqual(r["publico_b"], 2)
        self.assertTrue(r["publico_igual"])


class TestAcarreo(unittest.TestCase):
    def test_goldilocks(self):
        r = pa.colision_acarreo(GOLDILOCKS, 32, 8)
        self.assertTrue(r["colision"])
        self.assertEqual(r["M"], 8 * ((1 << 32) - 1) ** 2)
        self.assertGreater(r["M"], GOLDILOCKS)
        self.assertEqual(r["M_prima"], r["M"] - GOLDILOCKS)
        self.assertEqual(r["desborde"], r["M"] - GOLDILOCKS)
        self.assertTrue(r["publico_igual"])
        self.assertEqual(r["publico"], r["publico_prima"])
        self.assertTrue(r["outs_distintos"])
        self.assertTrue(r["carries_distintos"])
        self.assertEqual(r["delta_int"], GOLDILOCKS * (1 << (7 * 32)))
        self.assertEqual(r["k_int"], 0)
        self.assertTrue(r["inputs_en_rango"])
        self.assertTrue(r["verificacion"]["valida"])
        self.assertEqual(r["restricciones"]["total"], 544)
        self.assertEqual(len(r["C"]), 15)
        self.assertEqual(len(r["outs"]), 16)
        self.assertEqual(len(r["carries"]), 15)

    def test_babybear(self):
        r = pa.colision_acarreo(BABYBEAR, 16, 16)
        self.assertTrue(r["colision"])
        self.assertEqual(r["M"], 16 * ((1 << 16) - 1) ** 2)
        self.assertGreater(r["M"], BABYBEAR)
        self.assertEqual(r["M_prima"], r["M"] - BABYBEAR)
        self.assertTrue(r["publico_igual"])
        self.assertTrue(r["outs_distintos"])
        self.assertTrue(r["carries_distintos"])
        self.assertEqual(r["delta_int"], BABYBEAR * (1 << (15 * 16)))
        self.assertEqual(r["k_int"], 0)
        self.assertTrue(r["inputs_en_rango"])
        self.assertTrue(r["verificacion"]["valida"])
        self.assertEqual(r["restricciones"]["total"], 576)
        self.assertEqual(len(r["C"]), 31)
        self.assertEqual(len(r["outs"]), 32)
        self.assertEqual(len(r["carries"]), 31)

    def test_carry_reconstruye(self):
        for p, w, m in ((GOLDILOCKS, 32, 8), (BABYBEAR, 16, 16)):
            r = pa.colision_acarreo(p, w, m)
            self.assertEqual(pa._reconstruir(r["outs"], w), r["p_int"])
            self.assertEqual(pa._reconstruir(r["outs_prima"], w),
                             r["p_prima_int"])
            self.assertTrue(all(0 <= out < (1 << w)
                                for out in r["outs"]))
            self.assertTrue(all(0 <= out < (1 << w)
                                for out in r["outs_prima"]))

    def test_solo_central_cambia(self):
        for p, w, m in ((GOLDILOCKS, 32, 8), (BABYBEAR, 16, 16)):
            r = pa.colision_acarreo(p, w, m)
            kc = r["k_central"]
            for k in range(2 * m - 1):
                self.assertEqual(r["C"][k] % p, r["C_prima"][k] % p)
                if k != kc:
                    self.assertEqual(r["C"][k], r["C_prima"][k])
            self.assertEqual(r["C"][kc] - r["C_prima"][kc], p)

    def test_sin_overflow(self):
        self.assertFalse(pa.colision_acarreo(GOLDILOCKS, 16, 8)["colision"])
        self.assertFalse(pa.colision_acarreo(BABYBEAR, 8, 8)["colision"])

    def test_inputs_rango(self):
        for p, w, m in ((GOLDILOCKS, 32, 8), (BABYBEAR, 16, 16)):
            r = pa.colision_acarreo(p, w, m)
            self.assertTrue(all(0 <= x < (1 << w)
                                for x in r["A"] + r["B"]))


class TestSafeWidth(unittest.TestCase):
    def test_goldilocks(self):
        s = pa.w_safe(GOLDILOCKS, 256)
        self.assertEqual(s["w_safe"], 30)
        self.assertEqual(s["m_safe"], 9)
        self.assertTrue(s["seguro"])
        self.assertLess(s["M_safe"], GOLDILOCKS)
        self.assertGreaterEqual(s["delta_safe"], 0)
        self.assertTrue(s["cobertura_suficiente"])
        candidato = [c for c in s["candidatos"] if c["w"] == 32][0]
        self.assertFalse(candidato["M_menor_p"])
        self.assertLess(candidato["delta_acarreo"], 0)

    def test_babybear(self):
        s = pa.w_safe(BABYBEAR, 256)
        self.assertEqual(s["w_safe"], 13)
        self.assertEqual(s["m_safe"], 20)
        self.assertTrue(s["seguro"])
        self.assertGreaterEqual(s["delta_safe"], 0)
        candidato = [c for c in s["candidatos"] if c["w"] == 16][0]
        self.assertFalse(candidato["M_menor_p"])

    def test_m31(self):
        s = pa.w_safe(M31, 256)
        self.assertEqual(s["w_safe"], 13)
        self.assertEqual(s["m_safe"], 20)
        self.assertTrue(s["seguro"])

    def test_bn254_y_bls(self):
        for p in (BN254, BLS12_381):
            s = pa.w_safe(p, 256)
            self.assertEqual(s["w_safe"], 126)
            self.assertEqual(s["m_safe"], 3)
            self.assertTrue(s["seguro"])
            self.assertGreaterEqual(s["delta_safe"], 0)

    def test_maximo(self):
        for nombre, p in pa.CUERPOS:
            s = pa.w_safe(p, 256)
            ws = s["w_safe"]
            for w in range(ws + 1, 257):
                m = (256 + w - 1) // w
                maximo = m * ((1 << w) - 1) ** 2
                self.assertGreaterEqual(maximo, p,
                                        "%s/w=%d no es insegura"
                                        % (nombre, w))

    def test_delta_exacto(self):
        for nombre, p in pa.CUERPOS:
            s = pa.w_safe(p, 256)
            self.assertEqual(s["delta_safe"], p - 1 - s["M_safe"])
            self.assertGreaterEqual(s["delta_safe"], 0)
            self.assertGreaterEqual(s["m_safe"] * s["w_safe"], 256)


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
        recibo = pa.construir_recibo()
        self.assertEqual(pa.verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], pa.sha256_canonico(recibo))
        self.assertEqual(recibo["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-5")
        self._sin_float(recibo)

    def test_determinista(self):
        a = pa.construir_recibo()
        b = pa.construir_recibo()
        self.assertEqual(a, b)
        self.assertEqual(a["sha256"], b["sha256"])

    def test_en_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_ACARREO.json")
        if not os.path.exists(ruta):
            self.skipTest("recibo no emitido")
        with open(ruta, "r", encoding="utf-8") as f:
            recibo = json.load(f)
        self.assertEqual(pa.verificar_recibo(recibo), [])

    def test_ley1_identidad(self):
        recibo = pa.construir_recibo()
        for fila in recibo["ley1"]:
            self.assertTrue(fila["m_mink_igual_m_crit"])
            self.assertEqual(fila["det_lambda"], fila["p"])

    def test_testigos_completos(self):
        recibo = pa.construir_recibo()
        for caso in recibo["testigos_acarreo"].values():
            self.assertTrue(caso["verificacion"]["valida"])
            self.assertTrue(caso["publico_igual"])
            self.assertTrue(caso["outs_distintos"])
            self.assertTrue(caso["carries_distintos"])
            self.assertEqual(caso["k_int"], 0)


if __name__ == "__main__":
    unittest.main()
