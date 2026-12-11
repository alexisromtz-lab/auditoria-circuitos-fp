"""Tests exactos de H_ZK_PORT_7.

Solo int. Sin float, sin reloj, sin red.
"""

import json
import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_foreign_field as ff
import portabilidad_ff_completo as ffcc


M31 = (1 << 31) - 1
BABYBEAR = (1 << 31) - (1 << 27) + 1
GOLDILOCKS = (1 << 64) - (1 << 32) + 1
BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BLS12_381 = 52435875175126190479447740508185965837690552500527637822603658699938581184513


class TestParteA(unittest.TestCase):
    def test_todas_solidas(self):
        for nombre, p, w, m in ffcc.CASOS_SUFICIENCIA:
            fila = ffcc.certificar_suficiencia(nombre, p, w, m)
            self.assertTrue(fila["E_ff_menor_p"], nombre)
            self.assertTrue(fila["rango_menor_p"], nombre)
            self.assertTrue(fila["cota_unicidad_menor_p"], nombre)
            self.assertTrue(fila["c1c2_fijan_acarreo_exacto"], nombre)
            self.assertEqual(fila["colisiones_encontradas"], 0, nombre)

    def test_instancias_exactas(self):
        for nombre, p, w, m in ffcc.CASOS_SUFICIENCIA:
            fila = ffcc.certificar_suficiencia(nombre, p, w, m)
            for inst in fila["instancias"]:
                self.assertTrue(inst["S_cero"], nombre)
                self.assertTrue(inst["exacto_por_coeficiente"], nombre)
                self.assertTrue(inst["carry_final_cero"], nombre)
                self.assertTrue(inst["carries_en_rango"], nombre)
                self.assertTrue(inst["R_canonico"], nombre)
                self.assertTrue(inst["telescopio_cero"], nombre)
                self.assertTrue(inst["suma_reconstruye"], nombre)
                self.assertTrue(inst["aceptado_cuatro"], nombre)
                self.assertEqual(inst["colisiones"], [], nombre)

    def test_unicidad_Q_R(self):
        for nombre, p, w, m in ffcc.CASOS_SUFICIENCIA:
            m_limbs = ffcc.digestos(BN254, w, m)
            for a_int, b_int in ((1, 1), (BN254, 1), (BN254 - 1, BN254 - 1)):
                t = ffcc.testigo_exacto(a_int, b_int, w, m, m_limbs)
                self.assertEqual(t["Q_int"], a_int * b_int // BN254, nombre)
                self.assertEqual(t["R_int"], a_int * b_int % BN254, nombre)
                self.assertTrue(t["Q_exacto"], nombre)
                self.assertTrue(t["R_exacto"], nombre)

    def test_telescopio(self):
        # sum_k (K_k 2^w - K_(k-1)) 2^(kw) = K_final 2^(nw) - K_(-1).
        for _, _, w, m in ffcc.CASOS_SUFICIENCIA:
            n = 2 * m - 1
            # acarreos simbolicos arbitrarios con K_(-1)=K_final=0
            K = [(k * 7 - 3) for k in range(n)]
            K[-1] = 0
            suma = 0
            prev = 0
            for k in range(n):
                suma += (K[k] * (1 << w) - prev) << (k * w)
                prev = K[k]
            # la suma telescopa al borde final
            self.assertEqual(suma, K[-1] * (1 << (n * w)))

    def test_efe_valores(self):
        esperado = {
            "M31": 737841195,
            "BabyBear": 737841195,
            "Goldilocks": 5188146751940329489,
        }
        for nombre, p, w, m in ffcc.CASOS_SUFICIENCIA:
            if nombre in esperado:
                self.assertEqual(ffcc.E_ff(m, w), esperado[nombre], nombre)
        # E_ff(9,29) < Goldilocks <= E_ff(9,30)
        self.assertLess(ffcc.E_ff(9, 29), GOLDILOCKS)
        self.assertGreaterEqual(ffcc.E_ff(9, 30), GOLDILOCKS)


class TestParteB(unittest.TestCase):
    def test_c1(self):
        c = ffcc.falsificador_c1()
        self.assertEqual(c["codigo"], "FALLA_C1")
        self.assertFalse(c["E_ff_menor_p"])
        self.assertTrue(c["S_es_p"])
        self.assertTrue(c["statement_falso"])
        self.assertTrue(c["aceptado_sin_C1"])
        self.assertFalse(c["aceptado_con_C1"])
        self.assertIn("FALLA_C1", c["fallos_con_C1"])
        self.assertEqual(c["carry_final"], 0)
        self.assertTrue(c["R_menor_M"])

    def test_c2(self):
        c = ffcc.falsificador_c2()
        self.assertEqual(c["codigo"], "FALLA_C2")
        self.assertTrue(c["S_es_menos_p"])
        self.assertTrue(c["statement_falso"])
        self.assertTrue(c["aceptado_sin_C2"])
        self.assertFalse(c["aceptado_con_C2"])
        self.assertIn("FALLA_C2", c["fallos_con_C2"])
        self.assertGreater(c["carries_fuera_rango"], 0)
        self.assertEqual(c["carry_final"], 0)
        self.assertTrue(c["R_menor_M"])

    def test_c3(self):
        c = ffcc.falsificador_c3()
        self.assertEqual(c["codigo"], "FALLA_C3")
        self.assertTrue(c["S_es_menos_p"])
        self.assertTrue(c["statement_falso"])
        self.assertTrue(c["aceptado_sin_C3"])
        self.assertFalse(c["aceptado_con_C3"])
        self.assertIn("FALLA_C3", c["fallos_con_C3"])
        self.assertEqual(c["carry_final"], -1)
        self.assertTrue(c["R_menor_M"])

    def test_c4(self):
        c = ffcc.falsificador_c4()
        self.assertEqual(c["codigo"], "FALLA_C4")
        self.assertTrue(c["ambos_S_cero"])
        self.assertTrue(c["aceptado_alternativo_sin_C4"])
        self.assertFalse(c["aceptado_alternativo_con_C4"])
        self.assertIn("FALLA_C4", c["fallos_con_C4"])
        self.assertTrue(c["no_unicidad_sin_C4"])
        self.assertFalse(c["R_alternativo_menor_M"])

    def test_c2_c3_mismo_publico(self):
        c2 = ffcc.falsificador_c2()
        c3 = ffcc.falsificador_c3()
        for clave in ("p", "w", "m", "A", "B", "Q", "R"):
            self.assertEqual(c2[clave], c3[clave])
        # distinto acarreo: C2 usa modp (K_final=0), C3 usa euclideo (K_final=-1)
        self.assertEqual(c2["carry_final"], 0)
        self.assertEqual(c3["carry_final"], -1)
        self.assertEqual(c2["carry_mode"], "modp")
        self.assertEqual(c3["carry_mode"], "euclideo")

    def test_c1_con_acarreo_euclideo(self):
        c = ffcc.falsificador_c1()
        self.assertEqual(c["carry_mode"], "euclideo")


class TestParteC(unittest.TestCase):
    def test_solidas(self):
        for nombre, p, w, m in ffcc.CASOS_SUFICIENCIA:
            fila = ffcc.auditar_contrato_ff(
                nombre, ffcc.B_OBJETIVO, w, m, True, True, True, True)
            self.assertEqual(fila["clasificacion"], "SOLIDO_EN_Z", nombre)
            self.assertEqual(fila["codigos"], [], nombre)
            self.assertTrue(fila["coherente_C1"], nombre)
            self.assertTrue(fila["coherente_C2"], nombre)

    def test_falsificadores(self):
        casos = [(ffcc.falsificador_c1(), True, True, True, True),
                 (ffcc.falsificador_c2(), True, True, True, True),
                 (ffcc.falsificador_c3(), True, True, True, True),
                 (ffcc.falsificador_c4(), True, True, True, True)]
        for caso, c1, c2, c3, c4 in casos:
            codigo = caso["codigo"]
            flags = {
                "C1": codigo != "FALLA_C1",
                "C2": codigo != "FALLA_C2",
                "C3": codigo != "FALLA_C3",
                "C4": codigo != "FALLA_C4",
            }
            fila = ffcc.auditar_contrato_ff(
                caso["cuerpo"], ffcc.B_OBJETIVO, caso["w"], caso["m"],
                flags["C1"], flags["C2"], flags["C3"], flags["C4"])
            self.assertEqual(fila["clasificacion"], "INSEGURO")
            self.assertEqual(fila["codigos"], [codigo])

    def test_multiples_fallos(self):
        fila = ffcc.auditar_contrato_ff(
            "Goldilocks", ffcc.B_OBJETIVO, 30, 9, False, False, True, True)
        self.assertEqual(fila["codigos"], ["FALLA_C1", "FALLA_C2"])

    def test_incoherencia(self):
        # declara C1 activa en w=30 donde E_ff >= p
        fila = ffcc.auditar_contrato_ff(
            "Goldilocks", ffcc.B_OBJETIVO, 30, 9, True, True, True, True)
        self.assertFalse(fila["coherente_C1"])
        self.assertTrue(fila["E_ff_menor_p"] is False)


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
        recibo = ffcc.construir_recibo()
        self.assertEqual(ffcc.verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], ffcc.sha256_canonico(recibo))
        self.assertEqual(recibo["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-7")
        self._sin_float(recibo)

    def test_determinista(self):
        a = ffcc.construir_recibo()
        b = ffcc.construir_recibo()
        self.assertEqual(a, b)
        self.assertEqual(a["sha256"], b["sha256"])

    def test_en_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_FF_COMPLETO.json")
        if not os.path.exists(ruta):
            self.skipTest("recibo no emitido")
        with open(ruta, "r", encoding="utf-8") as f:
            recibo = json.load(f)
        self.assertEqual(ffcc.verificar_recibo(recibo), [])

    def test_secciones(self):
        recibo = ffcc.construir_recibo()
        self.assertEqual(len(recibo["parte_a_suficiencia"]), 5)
        self.assertEqual(len(recibo["parte_b_independencia"]), 4)
        self.assertEqual(len(recibo["parte_c_auditor"]), 9)
        codigos = [c["codigo"] for c in recibo["parte_b_independencia"]]
        self.assertEqual(codigos,
                         ["FALLA_C1", "FALLA_C2", "FALLA_C3", "FALLA_C4"])
        solidas = [f for f in recibo["parte_c_auditor"]
                   if f["clasificacion"] == "SOLIDO_EN_Z"]
        self.assertEqual(len(solidas), 5)


if __name__ == "__main__":
    unittest.main()
