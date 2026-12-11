#!/usr/bin/env python3
"""Tests de H_ZK_PORT_16: Modelo B O_k=p*u_k y t_min por cuerpo."""

import functools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_batch as lote
import portabilidad_ff_c3_modelo_h as m
import portabilidad_ff_c3_poliedro as c3p
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_MODELO_H.json"
RUTA15 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_ESTRUCTURA.json"
T_MIN = {"M31": 6, "BabyBear": 6, "Goldilocks": 8,
         "BN254": 5, "BLS12-381": 3}


@functools.lru_cache(maxsize=None)
def _recibo():
    return m.construir_recibo()


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestModeloB(unittest.TestCase):
    def test_t_min(self):
        d = _recibo()["parte_a_modelo_b"]
        self.assertEqual(d["t_min"], T_MIN)

    def test_o_mod_p(self):
        d = _recibo()["parte_a_modelo_b"]
        self.assertEqual(d["O_mod_p"], "5/5")
        for f in d["campos"]:
            self.assertTrue(f["datos"]["O_mod_p"], f["cuerpo"])
            self.assertFalse(f["datos"]["colapso"]["O_mod_p"],
                             f["cuerpo"])

    def test_colapso_excluido(self):
        d = _recibo()["parte_a_modelo_b"]
        self.assertEqual(d["colapso_excluido"], "5/5")
        for f in d["campos"]:
            self.assertTrue(f["datos"]["colapso"]["ok_libre_t1"],
                            f["cuerpo"])
            self.assertFalse(f["datos"]["colapso"]["modelo_B"],
                             f["cuerpo"])

    def test_testigo_u(self):
        _, p, _, _ = lote.CASOS_T[0]
        w = lote.w_ff_solido(p, lote.B_OBJETIVO)["w_ff"]
        mm = (lote.B_OBJETIVO + w - 1) // w
        k0 = m._k0(p, w, mm)
        t = m.testigo_u(p, w, mm, k0)
        self.assertIsNotNone(t)
        self.assertEqual(t["K"][-1], 0)
        self.assertEqual(t["O"][k0], -p)
        self.assertEqual(sum(1 for x in t["O"] if x), 1)
        self.assertTrue(all(x % p == 0 for x in t["O"]))

    def test_minimalidad(self):
        for nombre, p, _, _ in lote.CASOS_T:
            w = lote.w_ff_solido(p, lote.B_OBJETIVO)["w_ff"]
            mm = (lote.B_OBJETIVO + w - 1) // w
            k0 = m._k0(p, w, mm)
            t = m.testigo_u(p, w, mm, k0)
            tmin = T_MIN[nombre]
            ok_min = c3p.verificar_poliedro(p, w, mm, tmin,
                                            t["Q"], t["R"], t["K"],
                                            t["H"]).get("ok")
            ok_prev = c3p.verificar_poliedro(p, w, mm, tmin - 1,
                                            t["Q"], t["R"], t["K"],
                                            t["H"]).get("ok")
            self.assertTrue(ok_min, nombre)
            self.assertFalse(ok_prev, nombre)


class TestModeloA(unittest.TestCase):
    def test_h0_colapso(self):
        for f in _recibo()["parte_a_modelo_b"]["campos"]:
            if f["cuerpo"] not in ("M31", "BabyBear", "Goldilocks"):
                continue
            a = f["datos"]["modelo_a"]
            self.assertEqual(a["h0_colapso"], -1)
            self.assertFalse(a["h0_no_negativo"])
            self.assertTrue(a["ok_libre_t1"], f["cuerpo"])

    def test_h0_m1_negativo(self):
        for f in _recibo()["parte_a_modelo_b"]["campos"]:
            self.assertLess(f["datos"]["h0_m1"], 0, f["cuerpo"])


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))
        json.dumps(_recibo(), sort_keys=True)

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_refina(self):
        sha15 = json.loads(RUTA15.read_text(encoding="utf-8"))["sha256"]
        self.assertEqual(_recibo()["refina"]["sha256"], sha15)

    def test_verifica(self):
        self.assertEqual(m.verificar_recibo(_recibo()), [])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(m.verificar_recibo(recibo), [])

    def test_veredicto(self):
        texto = _recibo()["parte_c_veredicto"]
        self.assertIn("6,6,8,5,3", texto)
        self.assertIn("7,7,10,13,8", texto)
        self.assertIn("BLS baja de 8 a 3", texto)


if __name__ == "__main__":
    unittest.main()
