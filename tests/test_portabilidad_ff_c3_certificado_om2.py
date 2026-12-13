#!/usr/bin/env python3
"""Tests de ``H_ZK_PORT_26``: certificador sin cubo y regimen de t1."""

import json
import os
import sys
import unittest
from functools import lru_cache

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_ff_c3_certificado_om2 as co
import portabilidad_ff_c3_cota_afilada as p24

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


class TestTestigo(unittest.TestCase):
    def test_casos_de_escala(self):
        for c in _recibo()["parte_a_certificador"]["casos"]:
            t = c["testigo"]
            for clave in ("identidad", "recursion_entera", "cierre", "reset",
                          "piso_ok", "techo_ok"):
                self.assertIs(t[clave], True, "%s/%s" % (c["nombre"], clave))
            self.assertEqual(t["t"], c["t_single"])

    def test_datos_del_testigo(self):
        for c in _recibo()["parte_a_certificador"]["casos"]:
            t = c["testigo"]
            int(t["Q_hex"], 16)
            int(t["R_hex"], 16)
            self.assertGreaterEqual(t["k0"], 0)
            self.assertLess(t["k0"], c["m"])
            self.assertLessEqual(t["max_K"], c["t_single"] * c["m_L"])
            self.assertGreaterEqual(t["min_K"], -(c["m_L"] + 1))

    def test_reverificacion_independiente(self):
        """El testigo se rehace desde sus enteros, sin el resolutor."""
        for c in _recibo()["parte_a_certificador"]["casos"]:
            nuevo = co.testigo(c["p"], c["w"], c["m"], c["k0_optimo"])
            self.assertEqual(nuevo["Q_hex"], c["testigo"]["Q_hex"])
            self.assertIs(nuevo["identidad"], True)
            self.assertEqual(nuevo["t"], c["t_single"])

    def test_testigo_en_k0_optimo(self):
        for c in _recibo()["parte_a_certificador"]["casos"]:
            self.assertEqual(c["testigo"]["k0"], c["k0_optimo"])


class TestNoMejora(unittest.TestCase):
    def test_ningun_pliegue_baja(self):
        for c in _recibo()["parte_a_certificador"]["casos"]:
            self.assertTrue(c["no_mejora"], c["etiqueta"])
            self.assertGreater(c["holgura"], 0)

    def test_identidad_del_pico(self):
        for c in _recibo()["parte_a_certificador"]["casos"]:
            self.assertTrue(c["identidad_pico"], c["etiqueta"])
            if not c["sin_pliegues_desplazados"]:
                self.assertEqual(c["pico_min"],
                                 c["P0"] - c["delta_P_max"])

    def test_forma_cerrada_equivale(self):
        for c in _recibo()["parte_a_certificador"]["casos"]:
            self.assertEqual(c["forma_cerrada"], c["no_mejora"])

    def test_umbral_y_desfase(self):
        for c in _recibo()["parte_a_certificador"]["casos"]:
            self.assertEqual(c["umbral_t_menos_1"],
                             (c["t_single"] - 1) * c["m_L"])
            self.assertLessEqual(c["desfase"], 1)


class TestCubo(unittest.TestCase):
    def test_coincide(self):
        d = _recibo()["parte_b_cubo"]
        self.assertEqual(len(d["casos"]), 3)
        self.assertEqual(d["coincidencias"], 3)
        for c in d["casos"]:
            self.assertTrue(c["coincide"], c["etiqueta"])
            self.assertGreater(c["dominio"], 0)

    def test_sin_mejoras(self):
        d = _recibo()["parte_b_cubo"]
        self.assertEqual(d["mejoras"], 0)

    def test_cubre_tres_m(self):
        ms = sorted(c["m"] for c in _recibo()["parte_b_cubo"]["casos"])
        self.assertEqual(ms, [3, 4, 5])

    def test_cubo_es_inviable_a_m32(self):
        """El motivador: 4^(2m-1) a m=32 no se enumera."""
        self.assertGreater(4 ** (2 * 32 - 1), 10 ** 37)


class TestRegimen(unittest.TestCase):
    def test_identidad_exacta(self):
        for f in _recibo()["parte_c_regimen_t1"]["filas"]:
            if "anchos_probados" not in f:
                self.assertFalse(f.get("fallo"))
                self.assertFalse(f.get("fallo_identidad"))
        self.assertEqual(_recibo()["parte_c_regimen_t1"]["fallos"], 0)

    def test_caracterizacion(self):
        """t1 >= 1 <=> s_0 >= B + p0, y t1 = c - P0."""
        for _n, _e, p, w, m in co.ESCALA:
            r = co.regimen_t1(p, w, m)
            self.assertIs(r["identidad_ok"], True)
            self.assertIs(r["caracterizacion_ok"], True)
            self.assertEqual(r["t1"], r["c_menos_P0"])
            self.assertGreaterEqual(r["t1"], 0)
            self.assertEqual(r["t1"] >= 1, r["s_cero"] >= r["B"] + r["p_cero"])

    def test_bn254_no_activa(self):
        for f in _recibo()["parte_c_regimen_t1"]["filas"]:
            if "anchos_probados" in f and f["nombre"] == "BN254":
                self.assertEqual(f["anchos_con_t1"], 0, "m=%d" % f["m"])

    def test_bls_activa_en_limbos_estrechos(self):
        filas = {f["m"]: f for f in _recibo()["parte_c_regimen_t1"]["filas"]
                 if "anchos_probados" in f and f["nombre"] == "BLS12-381"}
        self.assertGreater(filas[8]["anchos_con_t1"], 0)
        self.assertGreater(filas[16]["anchos_con_t1"], 0)
        self.assertGreater(filas[32]["anchos_con_t1"], 0)
        self.assertEqual(filas[8]["w_minimo_con_t1"], 32)
        self.assertEqual(filas[16]["w_minimo_con_t1"], 16)
        self.assertEqual(filas[32]["w_minimo_con_t1"], 8)

    def test_limbos_estrechos_son_los_minimos(self):
        """w_minimo_con_t1 coincide con el ancho minimo valido."""
        for f in _recibo()["parte_c_regimen_t1"]["filas"]:
            if "anchos_probados" not in f or f["anchos_con_t1"] == 0:
                continue
            for _n, _e, p, w, m in co.ESCALA:
                if w == f["w_minimo_con_t1"] and m == f["m"]:
                    self.assertGreater((1 << w) ** m, co.M_EXTERNO)


class TestMonotonia(unittest.TestCase):
    def test_monotona(self):
        m = _recibo()["parte_d_coste"]["malla"]
        self.assertEqual(m["no_monotonos"], 0)
        self.assertGreater(m["casos"], 100)

    def test_atajo(self):
        m = _recibo()["parte_d_coste"]["malla"]
        self.assertEqual(m["atajo_fallos"], 0)

    def test_atajo_reproduce_p0(self):
        for _n, _e, p, w, m in co.ESCALA:
            a = co.atajo(p, w, m)
            c = co.certificado(p, w, m)
            self.assertEqual(a["P0"], c["P0"])
            self.assertEqual(a["pico_ultimo"], c["pico_min"])


class TestCoherenciaConPort24(unittest.TestCase):
    def test_forma_cerrada_de_port24(self):
        """El certificador coincide con la forma cerrada de H_ZK_PORT_24."""
        for _n, _e, p, w, m in co.ESCALA:
            per = p24.perfil24(p, w, m)
            pred = p24._formula(per["t_ancla"], per["delta_P"],
                                per["delta_P_max"])
            self.assertEqual(pred, per["t_single"], "w=%d m=%d" % (w, m))
            c = co.certificado(p, w, m)
            self.assertEqual(c["t_single"], per["t_single"])

    def test_t1_coincide_con_port24(self):
        for _n, _e, p, w, m in co.ESCALA:
            per = p24.perfil24(p, w, m)
            r = co.regimen_t1(p, w, m)
            self.assertEqual(r["t1"], per["delta_ancla"])


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertEqual(_sin_float(_recibo()), [])

    def test_en_disco_coincide(self):
        self.assertEqual(_recibo(), _en_disco())

    def test_encadenado(self):
        r = _recibo()
        self.assertEqual(r["refina"]["h-zk-port-21"], co._sha(co.RUTA_21))
        self.assertEqual(r["refina"]["h-zk-port-24"], co._sha(co.RUTA_24))
        self.assertEqual(r["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-26")

    def test_verifica(self):
        self.assertEqual(co.verificar_recibo(_en_disco(), rapido=True), [])

    def test_rechaza_testigo(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_a_certificador"]["casos"][0]["testigo"][
            "identidad"] = False
        self.assertTrue(any("A: testigo identidad" in f
                            for f in co.verificar_recibo(malo, rapido=True)))

    def test_rechaza_no_mejora(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_a_certificador"]["fallos_no_mejora"] = 1
        self.assertIn("A: no-mejora violada",
                      co.verificar_recibo(malo, rapido=True))

    def test_rechaza_cubo(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_b_cubo"]["casos"][0]["coincide"] = False
        self.assertTrue(any("B: cubo no coincide" in f
                            for f in co.verificar_recibo(malo, rapido=True)))

    def test_rechaza_refina(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["refina"]["h-zk-port-24"] = "0" * 64
        self.assertIn("refina: sha de H_ZK_PORT_24",
                      co.verificar_recibo(malo, rapido=True))

    def test_rechaza_sha(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["sha256"] = "0" * 64
        self.assertIn("sha256 no reproduce", co.verificar_recibo(malo))

    def test_freno_y_alcance(self):
        r = _recibo()
        self.assertIn("freno", r["parte_e_veredicto"].lower())
        self.assertIn("DOI pendiente", r["parte_e_veredicto"])
        self.assertIn("4^(2m-1)", r["parte_d_coste"]["exacto"])


if __name__ == "__main__":
    unittest.main()
