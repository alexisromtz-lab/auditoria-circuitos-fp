#!/usr/bin/env python3
"""Tests de ``H_ZK_PORT_24``: cota afilada y cierre del desfase."""

import json
import os
import sys
import unittest
from functools import lru_cache

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_ff_c3_anatomia as ant
import portabilidad_ff_c3_cota_afilada as co

RAPIDO = os.environ.get("PORT24_RAPIDO") == "1"


@lru_cache(maxsize=1)
def _recibo():
    return co.construir_recibo()


@lru_cache(maxsize=1)
def _en_disco():
    with open(os.path.join(RAIZ, co.RUTA_RECIBO), encoding="utf-8") as fh:
        return json.load(fh)


def _sin_float(obj, ruta="recibo"):
    hallados = []
    if isinstance(obj, float):
        hallados.append(ruta)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            hallados.extend(_sin_float(v, "%s.%s" % (ruta, k)))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            hallados.extend(_sin_float(v, "%s[%d]" % (ruta, i)))
    return hallados


class TestIdentidad(unittest.TestCase):
    def test_corpus_sin_fallos(self):
        for f in _recibo()["parte_b_cota"]["corpus"]:
            self.assertTrue(f["identidad_ok"], f["etiqueta"])
            self.assertGreater(len(f["pliegues"]), 0)

    def test_producto_cruzado_explicito(self):
        for _n, etiqueta, p, w, m in co.CASOS[:4]:
            B = 1 << w
            mL = m * (B - 1)
            for k0 in range(m):
                d = co.digitos_s(p, w, m, k0)
                if d is None:
                    continue
                izq = (d["c"] - d["res"]["K"][k0]) * B ** (k0 + 1)
                num = (sum(d["s"][k] * B ** k for k in range(k0 + 1))
                       - d["p0"] * B ** k0)
                self.assertEqual(izq, num, "%s k0=%d" % (etiqueta, k0))
                self.assertLessEqual(d["c"] - d["res"]["K"][k0], mL)

    def test_identidad_no_es_trivial(self):
        """El miembro derecho no es identicamente cero."""
        p, w, m = co.ED25519, 70, 4
        d = co.digitos_s(p, w, m, 1)
        B = 1 << w
        num = (sum(d["s"][k] * B ** k for k in range(2)) - d["p0"] * B)
        self.assertNotEqual(num, 0)

    def test_lema_A(self):
        """K_j = (p B^k0 - suma_{k<=j} s_k B^k)/B^{j+1} para j >= k0."""
        p, w, m = co.ED25519, 70, 4
        for k0 in (0, 1, 2):
            d = co.digitos_s(p, w, m, k0)
            for j in range(k0, 2 * m - 1):
                num = (p * d["B"] ** k0
                       - sum(d["s"][k] * d["B"] ** k for k in range(j + 1)))
                self.assertEqual(num % d["B"] ** (j + 1), 0)
                self.assertEqual(num // d["B"] ** (j + 1), d["res"]["K"][j])


class TestCota(unittest.TestCase):
    def test_delta_menor_igual_mL(self):
        for f in _recibo()["parte_b_cota"]["corpus"]:
            for pl in f["pliegues"]:
                self.assertLessEqual(pl["delta_K"], f["m_L"],
                                     "%s k0=%d" % (f["etiqueta"], pl["k0"]))
                self.assertTrue(pl["margen_ok"])

    def test_cota_estricta(self):
        """El margen (mL+1-Delta)B^{k0+1} - (mL+1+p0) es positivo."""
        for _n, etiqueta, p, w, m in co.CASOS[:6]:
            B = 1 << w
            mL = m * (B - 1)
            for k0 in range(m):
                d = co.digitos_s(p, w, m, k0)
                if d is None:
                    continue
                delta = d["c"] - d["res"]["K"][k0]
                margen = (mL + 1 - delta) * B ** (k0 + 1) - (mL + 1 + d["p0"])
                self.assertGreater(margen, 0, "%s k0=%d" % (etiqueta, k0))

    def test_maximo_medido_menor_que_uno(self):
        num, den = _recibo()["parte_b_cota"]["malla"][
            "max_delta_sobre_mL"].split("/")
        self.assertLess(int(num), int(den))

    def test_malla_sin_violaciones(self):
        mal = _recibo()["parte_b_cota"]["malla"]
        self.assertEqual(mal["cota_fallos"], 0)
        self.assertEqual(mal["margen_fallos"], 0)
        self.assertEqual(mal["identidad_fallos"], 0)


class TestAncla(unittest.TestCase):
    def test_pico_del_ancla_en_fila_cero(self):
        for f in _recibo()["parte_b_cota"]["corpus"]:
            self.assertTrue(f["P0_es_K0"], f["etiqueta"])

    def test_p0_no_excede_c(self):
        for f in _recibo()["parte_b_cota"]["corpus"]:
            self.assertTrue(f["P0_menor_igual_c"], f["etiqueta"])
            self.assertGreaterEqual(f["delta_ancla"], 0)
        for adv in _recibo()["parte_c_adversarios"]["casos"]:
            self.assertGreaterEqual(adv["delta_ancla"], 0)

    def test_delta_P_en_rango(self):
        for f in _recibo()["parte_b_cota"]["corpus"]:
            self.assertGreaterEqual(f["delta_P"], 1, f["etiqueta"])
            self.assertLessEqual(f["delta_P"], f["m_L"], f["etiqueta"])

    def test_acarreo_del_ancla_no_negativo(self):
        mal = _recibo()["parte_b_cota"]["malla"]
        self.assertGreaterEqual(min(mal["acarreo_ancla_observado"]), 0)
        self.assertIn(0, mal["acarreo_ancla_observado"])


class TestCierre(unittest.TestCase):
    def test_desfase_a_lo_sumo_uno(self):
        d = _recibo()["parte_d_cierre"]
        self.assertEqual(d["violaciones_desfase"], 0)
        self.assertLessEqual(d["desfase_maximo"], 1)

    def test_formula_sin_fallos(self):
        d = _recibo()["parte_d_cierre"]
        self.assertEqual(d["formula_fallos"], 0)
        for f in _recibo()["parte_b_cota"]["corpus"]:
            self.assertTrue(f["formula_ok"], f["etiqueta"])
        for adv in _recibo()["parte_c_adversarios"]["casos"]:
            self.assertTrue(adv["formula_ok"])

    def test_malla_formula(self):
        mal = _recibo()["parte_b_cota"]["malla"]
        self.assertEqual(mal["formula_fallos"], 0)

    def test_formula_recalculada(self):
        """La forma cerrada reproduce t_single sin enumerar vectores."""
        for _n, etiqueta, p, w, m in co.CASOS:
            per = co.perfil24(p, w, m)
            pred = co._formula(per["t_ancla"], per["delta_P"],
                               per["delta_P_max"])
            self.assertEqual(pred, per["t_single"], etiqueta)


class TestCorreccion(unittest.TestCase):
    def test_divergencias_del_criterio_antiguo(self):
        mal = _recibo()["parte_b_cota"]["malla"]
        self.assertGreater(mal["criterio_port21_divergencias"], 0)

    def test_coincide_cuando_el_acarreo_se_anula(self):
        for f in _recibo()["parte_b_cota"]["corpus"]:
            if f["delta_ancla"] == 0:
                self.assertEqual(f["pred_port21"], f["desfase"] > 0,
                                 f["etiqueta"])

    def test_adversario_expone_la_correccion(self):
        adv = _recibo()["parte_c_adversarios"]
        self.assertGreater(adv["correccion_port21"]["desviaciones"], 0)
        for a in adv["casos"]:
            self.assertEqual(a["c_mod_mL"], 1)
            self.assertTrue(a["formula_ok"])

    def test_hay_adversarios_con_acarreo(self):
        adv = _recibo()["parte_c_adversarios"]["casos"]
        self.assertIn(1, {a["delta_ancla"] for a in adv})


class TestMalla(unittest.TestCase):
    def test_tamano(self):
        mal = _recibo()["parte_b_cota"]["malla"]
        self.assertEqual(mal["casos"], 1781)
        self.assertGreater(mal["pliegues"], mal["casos"])
        self.assertEqual(mal["anchos"], 127)

    def test_desfases_observados(self):
        mal = _recibo()["parte_b_cota"]["malla"]
        self.assertEqual(mal["desfases_observados"], [0, 1])

    def test_cubre_los_primos_declarados(self):
        mal = _recibo()["parte_b_cota"]["malla"]
        self.assertEqual(len(mal["primos"]), 10)
        self.assertIn("BN254", mal["primos"])
        self.assertIn("BLS12-381", mal["primos"])


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertEqual(_sin_float(_recibo()), [])

    def test_sha_y_encadenado(self):
        r = _recibo()
        self.assertEqual(r["sha256"], _en_disco()["sha256"])
        self.assertEqual(r["refina"]["sha256"], co.SHA_21)

    def test_en_disco_coincide(self):
        self.assertEqual(_recibo(), _en_disco())

    def test_verifica(self):
        self.assertEqual(co.verificar_recibo(_en_disco(), rapido=True), [])

    def test_verifica_completo(self):
        if RAPIDO:
            self.skipTest("PORT24_RAPIDO=1")
        self.assertEqual(co.verificar_recibo(_en_disco()), [])

    def test_rechaza_refina(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["refina"]["sha256"] = "0" * 16
        self.assertIn("refina: sha de H_ZK_PORT_21",
                      co.verificar_recibo(malo, rapido=True))

    def test_rechaza_cota(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_b_cota"]["malla"]["cota_fallos"] = 1
        self.assertIn("B: cota Delta <= m L violada",
                      co.verificar_recibo(malo, rapido=True))

    def test_rechaza_desfase(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_d_cierre"]["desfase_maximo"] = 2
        self.assertTrue(any("desfase maximo" in f
                            for f in co.verificar_recibo(malo, rapido=True)))

    def test_rechaza_formula(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_d_cierre"]["formula_fallos"] = 1
        self.assertIn("D: formula cerrada con fallos",
                      co.verificar_recibo(malo, rapido=True))

    def test_rechaza_sha(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["sha256"] = "0" * 64
        self.assertIn("sha256 no reproduce", co.verificar_recibo(malo))

    def test_freno_y_veredicto(self):
        r = _recibo()
        self.assertIn("freno", r["parte_f_veredicto"])
        self.assertIn("DOI pendiente", r["parte_f_veredicto"])
        self.assertEqual(r["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-24")

    def test_correccion_documentada(self):
        r = _recibo()
        self.assertIn("P0", r["parte_e_correccion"])
        self.assertIn("PORT_21", r["parte_e_correccion"])


if __name__ == "__main__":
    unittest.main()
