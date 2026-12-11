#!/usr/bin/env python3
"""Tests de H_ZK_PORT_14: testigo cociente universal y reconciliacion BLS."""

import functools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_batch as lote
import portabilidad_ff_c3_cociente as m
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_COCIENTE.json"
RUTA13 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_POLIEDRO.json"


@functools.lru_cache(maxsize=None)
def _recibo():
    return m.construir_recibo()


@functools.lru_cache(maxsize=None)
def _campos():
    return m._campos()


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


class TestCociente(unittest.TestCase):
    def test_cinco_cuerpos(self):
        for fila in _campos():
            self.assertTrue(fila["ok"], fila["cuerpo"])
            self.assertTrue(fila["global_ok"], fila["cuerpo"])
            self.assertTrue(fila["local_ok"], fila["cuerpo"])
            self.assertTrue(fila["R_menor_M"], fila["cuerpo"])
            self.assertTrue(fila["no_trivial"], fila["cuerpo"])
            self.assertEqual(fila["h0"], fila["h0_esperado"], fila["cuerpo"])
            self.assertEqual(fila["h0"], -(1 << (fila["k0_max"] * fila["w"])))
            self.assertEqual(fila["S"], -fila["X"], fila["cuerpo"])

    def test_limbs_box(self):
        for fila in _campos():
            base = 1 << fila["w"]
            self.assertEqual(len(fila["Q"]), fila["m"])
            self.assertEqual(len(fila["R"]), fila["m"])
            for limb in fila["Q"] + fila["R"]:
                self.assertTrue(0 <= limb < base, fila["cuerpo"])
            self.assertEqual(
                sum(fila["Q"][k] << (k * fila["w"])
                    for k in range(fila["m"])), fila["Q_int"])
            self.assertEqual(
                sum(fila["R"][k] << (k * fila["w"])
                    for k in range(fila["m"])), fila["R_int"])

    def test_qints(self):
        por = {f["cuerpo"]: f for f in _campos()}
        self.assertEqual(por["M31"]["Q_int"], 42)
        self.assertEqual(por["BabyBear"]["Q_int"], 39)
        self.assertEqual(por["Goldilocks"]["Q_int"], 0)
        self.assertEqual(por["BN254"]["Q_int"], 1)
        self.assertEqual(por["BLS12-381"]["Q_int"], 2)
        self.assertEqual(por["Goldilocks"]["R_int"], por["Goldilocks"]["X"])

    def test_teorema(self):
        parte = m.certificar_parte_a()
        for fila in parte["identidades"]:
            self.assertTrue(fila["O_igual_menos_X"], fila["cuerpo"])
            self.assertTrue(fila["h0_ok"], fila["cuerpo"])
            self.assertEqual(fila["A_prima_B_prima"], 0)


class TestBLS(unittest.TestCase):
    def test_fijo_infactible(self):
        c = m.certificar_parte_c()
        for fila in c["fijo_H_menos1"]:
            self.assertFalse(fila["ok"])
            self.assertEqual(fila["motivo"], "R_mayor_M")

    def test_cociente_global_local(self):
        c = m.certificar_parte_c()
        por_t = {f["t"]: f for f in c["cociente"]}
        for t in (3, 4, 5, 6, 7):
            self.assertTrue(por_t[t]["global_ok"], t)
            self.assertFalse(por_t[t]["local_ok"], t)
        self.assertTrue(por_t[8]["global_ok"])
        self.assertTrue(por_t[8]["local_ok"])
        self.assertTrue(por_t[8]["ok"])
        self.assertEqual(por_t[8]["Q_int"], 2)
        self.assertEqual(por_t[8]["H"][:2], [-1, 1])


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))
        json.dumps(_recibo(), sort_keys=True)

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_refina(self):
        recibo = _recibo()
        sha13 = json.loads(RUTA13.read_text(encoding="utf-8"))["sha256"]
        self.assertEqual(recibo["refina"]["sha256"], sha13)

    def test_sectores(self):
        sectores = _recibo()["parte_d_sectores"]["sectores"]
        self.assertEqual(len(sectores), 2)
        self.assertEqual(sectores[0]["canal"], "M1")
        self.assertEqual(sectores[1]["canal"], "M2")

    def test_verifica(self):
        self.assertEqual(_verificacion(), [])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(m.verificar_recibo(recibo), [])


if __name__ == "__main__":
    unittest.main()
