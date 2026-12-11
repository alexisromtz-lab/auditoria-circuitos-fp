#!/usr/bin/env python3
"""Tests de H_ZK_PORT_9: H3 (metricas), H2 (lema CRT) y H1 (rango de S)."""

import functools
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_crt as c
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_CRT.json"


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


class TestSaneamiento(unittest.TestCase):
    def test_autoverificacion_h2_h1(self):
        for comp in (c.compilar_h2(c.GOLDILOCKS, 29, 9),
                     c.compilar_h1(c.GOLDILOCKS, 29, 9)):
            auto = c.autoverificar(comp)
            self.assertTrue(auto["ok"])
            self.assertEqual(auto["fallos"], 0)
            self.assertEqual(auto["filas"], comp["n_restricciones"])

    def test_dof_jac_separado(self):
        h2 = c.compilar_h2(c.GOLDILOCKS, 29, 9)
        h1 = c.compilar_h1(c.GOLDILOCKS, 29, 9)
        self.assertEqual(c.metricas_jac(h2)["dof_jac"], 0)
        self.assertEqual(c.metricas_jac(h1)["dof_jac"], 0)
        self.assertEqual(h2["n_vars"], 1757)
        self.assertEqual(h2["n_restricciones"], 1774)
        self.assertEqual(h1["n_vars"], 1820)
        self.assertEqual(h1["n_restricciones"], 1837)

    def test_parte_a_variantes(self):
        parte = c.certificar_parte_a()
        self.assertTrue(parte["todos_dof_jac_cero"])
        self.assertTrue(parte["todos_autoverificados"])
        esperado = {
            "SOLIDO": 1, "FALLA_C1": 0, "FALLA_C2": 0,
            "FALLA_C3": 0, "FALLA_C4": 0, "H2": 1, "H1": 1,
        }
        for fila in parte["variantes"]:
            self.assertEqual(fila["dof_jac"], 0)
            self.assertEqual(fila["k_int"], esperado[fila["variante"]])
            self.assertTrue(fila["autoverificacion"]["ok"])

    def test_h1_booleanas_en_jacobiano(self):
        comp = c.compilar_h1(c.GOLDILOCKS, 29, 9)
        columnas = comp["n_vars"] - 1
        rango = c.lote.rango_mod_p(comp["jacobiano"], columnas, comp["p"])
        self.assertEqual(rango, columnas)


class TestLemaH2(unittest.TestCase):
    def test_campos_hipotesis(self):
        parte = c.certificar_parte_b()
        esperado_tmax = {
            "M31": 4, "BabyBear": 4, "Goldilocks": 6,
            "BN254": 3, "BLS12-381": 1,
        }
        for fila in parte["campos"]:
            self.assertTrue(fila["lema"]["C1"], fila["cuerpo"])
            self.assertTrue(fila["lema"]["C2"], fila["cuerpo"])
            self.assertTrue(fila["lema"]["hipotesis"], fila["cuerpo"])
            self.assertEqual(fila["lema"]["t_max"],
                             esperado_tmax[fila["cuerpo"]])
            self.assertEqual(fila["lema"]["filas_extra"], 1)
            self.assertEqual(fila["lema"]["booleanas_extra"], 0)

    def test_valores_exactos_goldilocks(self):
        lema = c.lema_h2(c.GOLDILOCKS, 29, 9, 1)
        self.assertEqual(lema["E_ff"], 5188146751940329489)
        self.assertEqual(lema["rango_acarreo"], 9663676399)
        self.assertEqual(lema["K_min"], -4831838200)
        self.assertEqual(lema["K_max"], 4831838199)
        self.assertEqual(lema["t_max"], 6)

    def test_falsificadores_rechazados(self):
        fals = c.falsificadores_h2(c.GOLDILOCKS, 29, 9)
        self.assertTrue(fals["ninguno_aceptado"])
        self.assertEqual(fals["variantes_evaluadas"], 4)
        self.assertEqual(fals["colisiones_aceptadas"], 0)

        fold = fals["plegado_global"]["euclideo"]
        self.assertEqual(fold["S"], c.GOLDILOCKS)
        self.assertTrue(fold["fila_global_ok"])
        self.assertFalse(fold["per_degree_modp"])
        self.assertFalse(fold["acepta_h2"])
        self.assertEqual(fold["motivo"], "identidades_por_coeficiente")

        fold_modp = fals["plegado_global"]["modp"]
        self.assertTrue(fold_modp["per_degree_modp"])
        self.assertFalse(fold_modp["C2"])
        self.assertFalse(fold_modp["acepta_h2"])
        self.assertEqual(fold_modp["motivo"], "C2_rango_acarreo")

        k_neg = fals["k_final_negativo"]["euclideo"]
        self.assertEqual(k_neg["S"], -c.GOLDILOCKS)
        self.assertEqual(k_neg["K_final"], -1)
        self.assertTrue(k_neg["fila_global_ok"])
        self.assertFalse(k_neg["per_degree_modp"])
        self.assertFalse(k_neg["acepta_h2"])

        k_neg_modp = fals["k_final_negativo"]["modp"]
        self.assertTrue(k_neg_modp["per_degree_modp"])
        self.assertFalse(k_neg_modp["C2"])
        self.assertFalse(k_neg_modp["acepta_h2"])

    def test_h2_sin_c3(self):
        h2 = c.compilar_h2(c.GOLDILOCKS, 29, 9)
        base_sin_c3 = c.lote.compilar_r1cs_ff(
            c.GOLDILOCKS, 29, 9, incluir_C3=False)
        self.assertEqual(h2["n_restricciones"],
                         base_sin_c3["n_restricciones"] + 1)
        self.assertEqual(h2["n_vars"], base_sin_c3["n_vars"])
        self.assertTrue(h2["autoverificacion"]["ok"])


class TestModoH1(unittest.TestCase):
    def test_rango_s(self):
        rs = c.rango_s(c.GOLDILOCKS)
        self.assertEqual(rs["n_S"], 63)
        self.assertEqual(rs["ancho_S"], 1 << 63)
        self.assertEqual(rs["offset_S"], ((1 << 63) - 1) // 2)
        self.assertTrue(rs["anchura_menor_p"])
        self.assertEqual(rs["coste_extra_H1"], 63)

    def test_range_check_vacio_para_pliegue(self):
        parte = c.certificar_parte_b()
        for fila in parte["campos"]:
            self.assertTrue(
                fila["h1"]["range_check_pasa_plegado_global"])
        gold = next(f for f in parte["campos"]
                    if f["cuerpo"] == "Goldilocks")
        self.assertEqual(gold["h1"]["motivo_real_rechazo"],
                         "identidades_por_coeficiente + C2")
        self.assertIn("NO APORTA", parte["veredicto_h1"])

    def test_coste_h1(self):
        costes = c.coste_modos(c.GOLDILOCKS, 256, 29)
        self.assertEqual(costes["H2"]["total"], 1774)
        self.assertEqual(costes["H1"]["total"], 1774 + 63)
        self.assertEqual(costes["H1"]["total"] - costes["H2"]["total"], 63)

    def test_delta_w_cero(self):
        opt = c.optimo_modos(c.GOLDILOCKS, 256)
        self.assertEqual(opt["w_h2"], 29)
        self.assertEqual(opt["w_h1"], 29)
        self.assertEqual(opt["delta_w"], 0)
        self.assertEqual(opt["delta_coste"], 63)


class TestOptimo(unittest.TestCase):
    ESPERADO = {
        ("M31", 254): (12, 2489), ("BabyBear", 254): (12, 2489),
        ("Goldilocks", 254): (29, 1774), ("BN254", 254): (85, 1492),
        ("BLS12-381", 254): (85, 1492),
        ("M31", 256): (12, 2489), ("BabyBear", 256): (12, 2489),
        ("Goldilocks", 256): (29, 1774), ("BN254", 256): (86, 1509),
        ("BLS12-381", 256): (86, 1509),
        ("M31", 381): (12, 3949), ("BabyBear", 381): (12, 3949),
        ("Goldilocks", 381): (28, 2766), ("BN254", 381): (96, 2276),
        ("BLS12-381", 381): (96, 2276),
    }

    def test_w_estrella(self):
        parte = c.certificar_parte_c()
        self.assertEqual(len(parte["filas"]), 15)
        for fila in parte["filas"]:
            clave = (fila["cuerpo"], fila["B"])
            self.assertEqual((fila["w_h2"], fila["coste_h2"]),
                             self.ESPERADO[clave])
            self.assertEqual(fila["w_h1"], fila["w_h2"])
            self.assertEqual(fila["delta_w"], 0)
            self.assertEqual(fila["delta_coste"], fila["n_S"])
            self.assertEqual(fila["coste_h1"],
                             fila["coste_h2"] + fila["n_S"])

    def test_argmin(self):
        for fila in c.certificar_parte_c()["filas"]:
            curva = fila["curva_h2"]
            mejor = min(curva, key=lambda x: (x["coste"], x["w"]))
            self.assertEqual(mejor["w"], fila["w_h2"])
            self.assertEqual(len(fila["curva_h1"]), len(curva))
            self.assertTrue(all(
                h1["coste"] == h2["coste"] + fila["n_S"]
                for h1, h2 in zip(fila["curva_h1"], curva)))


class TestRecibo(unittest.TestCase):
    def test_determinista(self):
        self.assertEqual(_recibo(), c.construir_recibo())

    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_verifica(self):
        self.assertEqual(c.verificar_recibo(_recibo()), [])

    def test_esquema_y_conteos(self):
        recibo = _recibo()
        self.assertEqual(recibo["esquema"], c.ESQUEMA)
        self.assertEqual(recibo["version"], c.VERSION)
        self.assertEqual(len(recibo["parte_a_saneamiento"]["variantes"]), 7)
        self.assertEqual(len(recibo["parte_b_crt"]["campos"]), 5)
        self.assertEqual(len(recibo["parte_c_optimo"]["filas"]), 15)
        self.assertIn("CONFIRMADO", recibo["parte_b_crt"]["veredicto_h2"])
        self.assertIn("NO APORTA", recibo["parte_b_crt"]["veredicto_h1"])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(c.verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))


if __name__ == "__main__":
    unittest.main()
