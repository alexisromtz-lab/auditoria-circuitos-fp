"""Tests exactos de H_ZK_PORT_4.

Solo int. Sin float, sin reloj, sin red.
"""

import itertools
import json
import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_multilimb as ml
import portabilidad_cuerpos as pc


M31 = (1 << 31) - 1
BABYBEAR = (1 << 31) - (1 << 27) + 1
GOLDILOCKS = (1 << 64) - (1 << 32) + 1

MATRIZ = (
    ("M31", M31, 16, 2),
    ("M31", M31, 30, 2),
    ("M31", M31, 31, 1),
    ("BabyBear", BABYBEAR, 16, 2),
    ("BabyBear", BABYBEAR, 30, 2),
    ("BabyBear", BABYBEAR, 31, 1),
    ("Goldilocks", GOLDILOCKS, 32, 2),
    ("Goldilocks", GOLDILOCKS, 63, 2),
    ("Goldilocks", GOLDILOCKS, 64, 1),
)


class TestUmbralMultilimb(unittest.TestCase):
    def test_m_crit_matriz(self):
        for nombre, p, w, esperado in MATRIZ:
            self.assertEqual(ml.m_crit(p, w), esperado,
                             "%s/w=%d" % (nombre, w))

    def test_nucleo_es_trivial_justo_antes(self):
        for nombre, p, w, esperado in MATRIZ:
            self.assertEqual(esperado, ml.m_crit(p, w))
            self.assertTrue(ml.nucleo_trivial(p, w, esperado - 1),
                            "%s/w=%d: m-1 deberia ser inyectivo"
                            % (nombre, w))
            self.assertFalse(ml.nucleo_trivial(p, w, esperado),
                             "%s/w=%d: m deberia colisionar"
                             % (nombre, w))

    def test_m_crit_es_minimo(self):
        for nombre, p, w, esperado in MATRIZ:
            self.assertLessEqual(1 << (w * (esperado - 1)), p,
                                 "%s/w=%d" % (nombre, w))
            self.assertGreater(1 << (w * esperado), p,
                               "%s/w=%d" % (nombre, w))


class TestColisionBase(unittest.TestCase):
    def test_colision_base_matriz(self):
        for nombre, p, w, esperado in MATRIZ:
            colision = ml.colision_base(p, w, esperado)
            self.assertTrue(colision["colision"],
                            "%s/w=%d" % (nombre, w))
            self.assertNotEqual(colision["limbs_a"], colision["limbs_b"])
            self.assertTrue(all(0 <= limb < (1 << w)
                                for limb in colision["limbs_a"]))
            self.assertTrue(all(0 <= limb < (1 << w)
                                for limb in colision["limbs_b"]))
            self.assertEqual(colision["suma_entera_a"], p)
            self.assertEqual(colision["suma_entera_b"], 0)
            self.assertEqual(colision["suma_mod_p"], 0)
            self.assertEqual(colision["publico"], 0)
            self.assertEqual(colision["k_int"], 0)
            self.assertTrue(colision["verificacion"]["valida"])

    def test_colision_base_antes_del_umbral(self):
        for nombre, p, w, esperado in MATRIZ:
            colision = ml.colision_base(p, w, esperado - 1)
            self.assertFalse(colision["colision"],
                             "%s/w=%d: no deberia colisionar"
                             % (nombre, w))

    def test_delta_mayor_que_uno(self):
        for nombre, p, w, esperado in MATRIZ:
            colision = ml.colision_base(p, w, esperado)
            self.assertGreater(colision["max_abs_delta"], 1,
                               "%s/w=%d: el criterio {-1,0,1} no basta"
                               % (nombre, w))


class TestResonanteGoldilocks(unittest.TestCase):
    def test_par_resonante(self):
        res = ml.colision_resonante_goldilocks()
        self.assertEqual(res["m"], 3)
        self.assertEqual(res["m_crit"], 2)
        self.assertFalse(res["es_minima"])
        self.assertEqual(res["limbs_a"], [1, 0, 1])
        self.assertEqual(res["limbs_b"], [0, 1, 0])
        self.assertEqual(res["publico"], 1 << 32)
        self.assertEqual(res["suma_campo_a"], 1 << 32)
        self.assertEqual(res["suma_campo_b"], 1 << 32)
        self.assertEqual(res["suma_entera_a"] - res["suma_entera_b"],
                         GOLDILOCKS)
        self.assertTrue(res["delta_es_multiplo_p"])
        self.assertEqual(res["k_int"], 0)
        self.assertEqual(res["restricciones"]["total"], 100)
        self.assertTrue(res["verificacion"]["valida"])

    def test_bits_de_limbs(self):
        res = ml.colision_resonante_goldilocks()
        for clave in ("bits_a", "bits_b"):
            self.assertEqual(len(res[clave]), 3)
            for bits, limb in zip(res[clave], res[clave.replace("bits", "limbs")]):
                self.assertEqual(len(bits), 32)
                self.assertTrue(all(bit in (0, 1) for bit in bits))
                self.assertEqual(
                    sum((1 << i) * bits[i] for i in range(32)), limb)

    def test_resonante_no_es_minimo(self):
        res = ml.colision_resonante_goldilocks()
        base = ml.colision_base(GOLDILOCKS, 32, 2)
        self.assertTrue(base["colision"])
        self.assertGreater(res["m"], res["m_crit"])


class TestTeoremaFuerzaBruta(unittest.TestCase):
    def test_p101_w3(self):
        p = 101
        w = 3
        for m in (1, 2, 3):
            vistos = {}
            colision = False
            for limbs in itertools.product(range(1 << w), repeat=m):
                valor = sum((1 << (j * w)) * limbs[j]
                            for j in range(m)) % p
                if valor in vistos and vistos[valor] != limbs:
                    colision = True
                    break
                vistos[valor] = limbs
            self.assertEqual(colision, not ml.nucleo_trivial(p, w, m),
                             "p=101 w=3 m=%d" % m)
        self.assertEqual(ml.m_crit(p, w), 3)
        self.assertFalse(ml.nucleo_trivial(p, w, 4))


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

    def test_recibo_recomputa(self):
        recibo = ml.construir_recibo()
        self.assertEqual(ml.verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], ml.sha256_canonico(recibo))
        self.assertEqual(recibo["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-4")
        self._sin_float(recibo)

    def test_recibo_determinista(self):
        a = ml.construir_recibo()
        b = ml.construir_recibo()
        self.assertEqual(a, b)
        self.assertEqual(a["sha256"], b["sha256"])

    def test_recibo_en_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_MULTILIMB.json")
        if not os.path.exists(ruta):
            self.skipTest("recibo no emitido")
        with open(ruta, "r", encoding="utf-8") as f:
            recibo = json.load(f)
        self.assertEqual(ml.verificar_recibo(recibo), [])


if __name__ == "__main__":
    unittest.main()
