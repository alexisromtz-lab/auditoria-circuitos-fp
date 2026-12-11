#!/usr/bin/env python3
"""Tests de H_ZK_PORT_12: perfil triangular y despeje exacto de BLS."""

import functools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c2_cascada as c2c
import portabilidad_ff_c3_triangular as m
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_TRIANGULAR.json"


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
    def test_formula_acierta(self):
        parte = m.certificar_parte_a()
        por_nombre = {f["cuerpo"]: f for f in parte["campos"]}
        esperado = {
            "M31": (7, 6), "BabyBear": (7, 6),
            "Goldilocks": (10, 9), "BN254": (13, 12),
            "BLS12-381": (8, 7),
        }
        for nombre, (t_loc, deficit) in esperado.items():
            fila = por_nombre[nombre]
            self.assertTrue(fila["formula_igual"], nombre)
            self.assertEqual(fila["t_cascade_local"], t_loc, nombre)
            self.assertEqual(fila["t_loc_formula"], t_loc, nombre)
            self.assertEqual(fila["deficit_formula"], deficit, nombre)
            self.assertLess(fila["K_exacto_k0max"], fila["K_formula"])

    def test_ahorro_bits(self):
        parte = m.certificar_parte_a()
        por_nombre = {f["cuerpo"]: f for f in parte["campos"]}
        esperado = {
            "M31": 50, "BabyBear": 50, "Goldilocks": 16,
            "BN254": 6, "BLS12-381": 2,
        }
        for nombre, ahorro in esperado.items():
            fila = por_nombre[nombre]
            self.assertEqual(fila["ahorro_bits"], ahorro, nombre)
            self.assertEqual(fila["ahorro_bits"],
                             fila["bits_uniforme"] - fila["bits_triangular"])
            self.assertGreater(fila["ahorro_bits"], 0)

    def test_t8_bloqueado_por_perfil(self):
        p = m.lote.GOLDILOCKS
        w = 29
        mm = 9
        datos = c2c.datos_cascada(p, w, mm)
        perfil8 = c2c.perfil_local(p, w, mm, 8)
        perfil10 = c2c.perfil_local(p, w, mm, 10)
        self.assertLess(perfil8[datos["k0_max"]], datos["c"])
        self.assertGreaterEqual(perfil10[datos["k0_max"]], datos["c"])


class TestParteB(unittest.TestCase):
    def test_bls_triangular(self):
        p = m.lote.BLS12_381
        res = m.resolver_triangular(p, 126, 3, 0)
        self.assertTrue(res["ok"])
        self.assertEqual(res["candidatos_q0"], 1)
        self.assertEqual(res["n_soluciones"], 0)
        self.assertEqual(res["motivo"], "sin_solucion")
        self.assertLessEqual(res["rhs"][0], m.lote._digestos(
            m.M_EXTERNO, 126, 3)[0])
        self.assertGreater(p, m.M_EXTERNO)

    def test_bls_linea(self):
        p = m.lote.BLS12_381
        u = m.c2.umbrales(p, 256, 126)
        linea = c2c.buscar_m2(p, 126, 3, u["t_jump_pos"], 0)
        self.assertFalse(linea["encontrado"])
        self.assertEqual(linea["motivo"], "intervalo_vacio")

    def test_doble_y_t_independiente(self):
        b = m.certificar_parte_b()
        self.assertTrue(b["doble_certificacion"])
        self.assertTrue(b["t_independiente"])
        self.assertEqual(b["triangular"]["n_soluciones"], 0)
        self.assertEqual(len(b["t_certificados"]), 3)
        for cert in b["t_certificados"]:
            self.assertFalse(cert["linea_encontrado"])
            self.assertEqual(cert["triangular_soluciones"], 0)


class TestParteC(unittest.TestCase):
    def test_ventana_unica(self):
        c = m.certificar_parte_c()
        self.assertEqual(c["ventana_R"]["ventanas"], 1)
        self.assertEqual(c["patrones_cascada"], 1)
        self.assertTrue(c["hnf_ilp_pendiente"])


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
        b = recibo["parte_b_bls"]
        self.assertEqual(b["triangular"]["n_soluciones"], 0)
        self.assertTrue(b["doble_certificacion"])
        self.assertTrue(b["t_independiente"])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(_verificacion(), [])


if __name__ == "__main__":
    unittest.main()
