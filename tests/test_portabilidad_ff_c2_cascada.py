#!/usr/bin/env python3
"""Tests de H_ZK_PORT_11: cascada M1, testigo Goldilocks t=8 y canales M2."""

import functools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c2_cascada as m
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C2_CASCADA.json"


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


class TestDatos(unittest.TestCase):
    def test_goldilocks_cascada(self):
        d = m.datos_cascada(m.lote.GOLDILOCKS, 29, 9)
        self.assertEqual(d["c"], 34359738360)
        self.assertEqual(d["digitos_c"], [536870904, 63])
        self.assertEqual(d["r"], 2)
        self.assertEqual(d["k0_max"], 6)

    def test_digitos_base(self):
        self.assertEqual(m.digitos_base(0, 29), [0])
        self.assertEqual(m.digitos_base(1, 29), [1])
        self.assertEqual(m.digitos_base((1 << 29) + 5, 29), [5, 1])


class TestParteA(unittest.TestCase):
    def test_campos(self):
        parte = m.certificar_parte_a()
        por_nombre = {f["cuerpo"]: f for f in parte["campos"]}
        self.assertEqual(len(por_nombre), 5)
        self.assertEqual(por_nombre["Goldilocks"]["t_jump"], 8)
        self.assertEqual(por_nombre["Goldilocks"]["r"], 2)
        self.assertEqual(por_nombre["Goldilocks"]["k0_max"], 6)
        self.assertTrue(por_nombre["Goldilocks"]["m1_aplica"])
        for nombre in ("M31", "BabyBear", "Goldilocks"):
            self.assertTrue(por_nombre[nombre]["p_menor_M"])
            self.assertTrue(por_nombre[nombre]["m1_aplica"])
        self.assertTrue(por_nombre["BN254"]["m2_degenerado"])
        self.assertFalse(por_nombre["BN254"]["m1_aplica"])
        self.assertTrue(por_nombre["BLS12-381"]["m2_pendiente"])
        esperado_local = {
            "M31": 7, "BabyBear": 7, "Goldilocks": 10,
            "BN254": 13, "BLS12-381": 8,
        }
        for nombre, t_local in esperado_local.items():
            self.assertEqual(por_nombre[nombre]["t_cascade_local"],
                             t_local, nombre)

    def test_perfil_local_goldilocks(self):
        d = m.datos_cascada(m.lote.GOLDILOCKS, 29, 9)
        perfil8 = m.perfil_local(m.lote.GOLDILOCKS, 29, 9, 8)
        perfil10 = m.perfil_local(m.lote.GOLDILOCKS, 29, 9, 10)
        self.assertLess(perfil8[6], d["c"])
        self.assertGreaterEqual(perfil10[6], d["c"])
        self.assertEqual(d["k0_max"], 6)


class TestParteB(unittest.TestCase):
    def test_testigo_t8(self):
        r = m.testigo_cascada(m.lote.GOLDILOCKS, 29, 9, 8, 6,
                              con_dof=False)
        self.assertTrue(r["ok"], r.get("motivo"))
        self.assertEqual(r["filas_fallos"], 0)
        self.assertGreater(r["filas_total"], 6000)
        self.assertEqual(r["Q"], [0] * 9)
        self.assertEqual(r["R"],
                         [0, 0, 0, 0, 0, 0, 1, 536870904, 63])
        self.assertEqual(r["K"][6], 34359738360)
        self.assertEqual(r["K"][7], 63)
        self.assertEqual(r["K"][8], 0)
        self.assertEqual(r["K"][-1], 0)
        p = m.lote.GOLDILOCKS
        self.assertEqual(r["O"][6], -p)
        self.assertTrue(all(o == 0 for j, o in enumerate(r["O"]) if j != 6))
        self.assertEqual(r["S"], -p * (1 << (6 * 29)))
        self.assertEqual(r["S"] % p, 0)
        self.assertNotEqual(r["S"], 0)
        self.assertLess(r["R_int"], m.M_EXTERNO)
        self.assertTrue(r["R_menor_M"])
        self.assertTrue(r["reduccion_falsa"])

    def test_t7_bloqueado(self):
        r = m.testigo_cascada(m.lote.GOLDILOCKS, 29, 9, 7, 6,
                              con_dof=False)
        self.assertFalse(r["ok"])
        self.assertEqual(r["motivo"], "K_rango")

    def test_k0_fuera_de_ventana(self):
        r = m.testigo_cascada(m.lote.GOLDILOCKS, 29, 9, 8, 7,
                              con_dof=False)
        self.assertFalse(r["ok"])
        self.assertEqual(r["motivo"], "ventana_R")


class TestParteC(unittest.TestCase):
    def test_m1_goldilocks(self):
        r = m.buscar_m2(m.lote.GOLDILOCKS, 29, 9, 8, 0)
        self.assertTrue(r["encontrado"])
        self.assertEqual(r["Q"], [0] * 9)
        self.assertEqual(r["R_int"], m.lote.GOLDILOCKS)

    def test_m2_bn254_degenerado(self):
        r = m.buscar_m2(m.lote.BN254, 125, 3, 5, 0)
        self.assertTrue(r["encontrado"])
        self.assertEqual(r["Q"], [1, 0, 0])
        self.assertEqual(r["R"], [0, 0, 0])
        t = m.testigo_cascada(m.lote.BN254, 125, 3, 5, 0,
                              Qp=r["Q"], Rp=r["R"], con_dof=False)
        self.assertTrue(t["ok"], t.get("motivo"))
        self.assertEqual(t["filas_fallos"], 0)
        self.assertEqual(t["K"][0], m.lote.BN254 >> 125)

    def test_bls_pendiente(self):
        r = m.buscar_m2(m.lote.BLS12_381, 126, 3, 3, 0)
        self.assertFalse(r["encontrado"])
        self.assertEqual(r["motivo"], "intervalo_vacio")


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
        b = recibo["parte_b_testigo"]
        self.assertTrue(b["ok"])
        self.assertEqual(b["filas_fallos"], 0)
        self.assertEqual(b["dof_jac"], 0)
        self.assertEqual(b["k_int"], 0)
        self.assertTrue(b["R_menor_M"])
        c = recibo["parte_c_canales"]["campos"]
        self.assertEqual(len(c), 5)
        por_nombre = {f["cuerpo"]: f for f in c}
        self.assertTrue(por_nombre["BN254"]["encontrado"])
        self.assertFalse(por_nombre["BLS12-381"]["encontrado"])
        self.assertTrue(por_nombre["BLS12-381"]["m2_pendiente"])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(_verificacion(), [])


if __name__ == "__main__":
    unittest.main()
