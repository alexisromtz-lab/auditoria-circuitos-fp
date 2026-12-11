#!/usr/bin/env python3
"""Tests de H_ZK_PORT_13: ley exacta, parametrizacion H y control BN254."""

import functools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c2_cascada as c2c
import portabilidad_ff_c3_poliedro as m
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_POLIEDRO.json"
RUTA12 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_TRIANGULAR.json"


@functools.lru_cache(maxsize=None)
def _recibo():
    return m.construir_recibo()


@functools.lru_cache(maxsize=None)
def _verificacion():
    return m.verificar_recibo(_recibo())


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestParteA(unittest.TestCase):
    def test_ley_exacta_cinco(self):
        parte = m.certificar_parte_a()
        por_nombre = {f["cuerpo"]: f for f in parte["campos"]}
        esperado = {
            "M31": 7, "BabyBear": 7, "Goldilocks": 10,
            "BN254": 13, "BLS12-381": 8,
        }
        for nombre, t_loc in esperado.items():
            fila = por_nombre[nombre]
            self.assertTrue(fila["ley"]["identidad"], nombre)
            self.assertTrue(fila["formula_igual"], nombre)
            self.assertEqual(fila["t_cascade_local"], t_loc, nombre)
            self.assertEqual(fila["t_loc_cerrado"], t_loc, nombre)
            self.assertEqual(fila["deficit_ley"], t_loc - 1, nombre)

    def test_ley_todos_los_t(self):
        p = m.lote.GOLDILOCKS
        w = 29
        mm = 9
        datos = c2c.datos_cascada(p, w, mm)
        k0 = datos["k0_max"]
        for t in range(1, 13):
            exacto = c2c.perfil_local(p, w, mm, t)[k0]
            self.assertEqual(exacto, m.ley_exacta(p, w, mm, t), t)

    def test_refina_port12(self):
        recibo = _recibo()
        sha12 = json.loads(RUTA12.read_text(encoding="utf-8"))["sha256"]
        self.assertEqual(recibo["refina"]["sha256"], sha12)
        parte12 = json.loads(RUTA12.read_text(encoding="utf-8"))
        por12 = {f["cuerpo"]: f for f in parte12["parte_a_triangular"]["campos"]}
        for fila in recibo["parte_a_ley"]["campos"]:
            self.assertEqual(fila["deficit_ley"],
                             por12[fila["cuerpo"]]["deficit_formula"])


class TestParteB(unittest.TestCase):
    def test_h_roundtrip(self):
        p = m.lote.BN254
        w = 125
        H = [-1, 0, 0, 0, 0]
        O = m.o_desde_h(p, w, H)
        self.assertEqual(O, [-p, 0, 0, 0, 0])
        self.assertEqual(m.h_desde_o(p, w, O), H)

    def test_bn254_control(self):
        self.assertTrue(m.solucion_bn254(5)["ok"])
        self.assertTrue(m.solucion_bn254(6)["ok"])
        self.assertTrue(m.solucion_bn254(7)["ok"])
        for t in (3, 4):
            res = m.solucion_bn254(t)
            self.assertFalse(res["ok"])
            self.assertEqual(res["motivo"], "K_rango")

    def test_bn254_identidad(self):
        res = m.solucion_bn254(5)
        self.assertTrue(res["reduccion_falsa"])
        self.assertEqual(res["S"], -m.lote.BN254)
        self.assertEqual(res["h0"], -1)
        self.assertEqual(res["Q_int"], 1)
        self.assertEqual(res["R_int"], 0)


class TestParteC(unittest.TestCase):
    def test_poliedro_bls(self):
        c = m.certificar_parte_c()
        self.assertEqual(c["variables"]["proyectadas"], 12)
        self.assertEqual(c["variables"]["totales"], 15)
        self.assertEqual(c["variables"]["Q"], 3)
        self.assertEqual(c["variables"]["R"], 3)
        self.assertEqual(c["variables"]["K_libres"], 4)
        self.assertEqual(c["variables"]["H"], 5)
        self.assertTrue(c["cascada_infactible"])
        self.assertTrue(c["hnf_lll_pendiente"])


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))
        json.dumps(_recibo(), sort_keys=True)

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_verifica(self):
        self.assertEqual(_verificacion(), [])

    def test_esquema(self):
        recibo = _recibo()
        self.assertEqual(recibo["esquema"], m.ESQUEMA)
        self.assertEqual(recibo["version"], m.VERSION)
        self.assertEqual(recibo["parte_b_bn254"]["validos"], [5, 6, 7])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(_verificacion(), [])


if __name__ == "__main__":
    unittest.main()
