#!/usr/bin/env python3
"""Tests de H_ZK_PORT_10: umbrales t_max/t_C2/t_jump y busqueda t=6,7,8."""

import functools
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c2_limite as c
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C2_LIMITE.json"


@functools.lru_cache(maxsize=None)
def _recibo():
    return c.construir_recibo()


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestUmbrales(unittest.TestCase):
    def test_cotas_t1_coinciden(self):
        for _, p, w, m in c.CASOS_T:
            local = c.cotas_batch(p, m, w, 1)
            oficial = c.lote.cotas_acarreo_exactas(p, m, w)
            for clave in ("K_min", "K_max", "rango", "offset"):
                self.assertEqual(local[clave], oficial[clave], clave)

    def test_umbrales_campos(self):
        parte = c.certificar_parte_a()
        esperado = {
            "M31": (4, 4, 6, None),
            "BabyBear": (4, 4, 6, None),
            "Goldilocks": (6, 6, 8, None),
            "BN254": (3, 3, 5, None),
            "BLS12-381": (1, 1, 3, None),
        }
        for fila in parte["campos"]:
            self.assertEqual(
                (fila["t_max"], fila["t_C2"],
                 fila["t_jump_pos"], fila["t_jump_neg"]),
                esperado[fila["cuerpo"]], fila["cuerpo"])

    def test_goldilocks_asimetria(self):
        u = c.umbrales(c.GOLDILOCKS, 256, 29)
        self.assertEqual(u["t_max"], 6)
        self.assertEqual(u["t_C2"], 6)
        self.assertEqual(u["t_jump_pos"], 8)
        self.assertIsNone(u["t_jump_neg"])
        self.assertEqual(u["salto_floor"], 34359738360)
        fila6 = next(f for f in u["tabla"] if f["t"] == 6)
        fila7 = next(f for f in u["tabla"] if f["t"] == 7)
        fila8 = next(f for f in u["tabla"] if f["t"] == 8)
        self.assertTrue(fila6["rango_menor_salto"])
        self.assertFalse(fila7["rango_menor_salto"])
        self.assertFalse(fila7["K_max_alcanza_salto"])
        self.assertTrue(fila8["K_max_alcanza_salto"])
        self.assertNotEqual(u["t_C2"], u["t_jump_pos"])


class TestBusqueda(unittest.TestCase):
    def test_t6_solido(self):
        r = c.buscar_pliegue(6, trials=3)
        self.assertFalse(r["encontrado"])
        self.assertEqual(r["motivo"], "salto_fuera_de_rango")
        self.assertLess(r["K_max"], r["salto_floor"])

    def test_t7_c2_absorbe(self):
        r = c.buscar_pliegue(7, trials=3)
        self.assertFalse(r["encontrado"])
        self.assertEqual(r["motivo"], "salto_fuera_de_rango")
        self.assertLess(r["K_max"], r["salto_floor"])

    def test_t8_no_confirmado(self):
        r = c.buscar_pliegue(8, trials=5)
        self.assertFalse(r["encontrado"])
        self.assertEqual(r["motivo"], "sin_solucion_acotada")
        self.assertTrue(r["c_mayor_que_L"])
        self.assertEqual(r["salto_floor"], 34359738360)
        self.assertEqual(r["L"], 536870911)
        self.assertGreater(r["salto_floor"], r["L"])
        self.assertEqual(r["k0_probados"], 16)
        self.assertGreaterEqual(r["trials"], 3)

    def test_obstruccion_exacta_k0_0(self):
        p = c.GOLDILOCKS
        w = 29
        m = 9
        L = (1 << w) - 1
        cc = p // (1 << w)
        honesto = c._honesto_lote([(1, 1)] * 8, w, m)
        delta, _ = c._patron_simple(p, w, m, 0)
        rhs = [honesto["P"][k] - delta[k] for k in range(2 * m - 1)]
        res = c._rref(rhs, w, m)
        self.assertIsNotNone(res)
        particular, direcciones = res
        self.assertEqual(len(direcciones), 1)
        self.assertEqual(particular[m + 1], Fraction(cc, 1))
        self.assertGreater(cc, L)
        self.assertIsNone(c._punto_caja(particular, direcciones[0], L))


class TestRecibo(unittest.TestCase):
    def test_determinista(self):
        self.assertEqual(_recibo(), c.construir_recibo())

    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))
        json.dumps(_recibo(), sort_keys=True)

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_verifica(self):
        self.assertEqual(c.verificar_recibo(_recibo()), [])

    def test_esquema_y_conteos(self):
        recibo = _recibo()
        self.assertEqual(recibo["esquema"], c.ESQUEMA)
        self.assertEqual(recibo["version"], c.VERSION)
        self.assertEqual(len(recibo["parte_a_umbrales"]["campos"]), 5)
        self.assertEqual(len(recibo["parte_b_busqueda"]["casos"]), 3)
        self.assertIn("NO CONFIRMADO",
                      recibo["parte_b_busqueda"]["veredicto"])
        casos = recibo["parte_b_busqueda"]["casos"]
        self.assertEqual([f["t"] for f in casos], [6, 7, 8])
        self.assertTrue(all(not f["encontrado"] for f in casos))
        self.assertTrue(casos[2]["c_mayor_que_L"])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(c.verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))


if __name__ == "__main__":
    unittest.main()
