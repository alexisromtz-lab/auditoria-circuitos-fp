#!/usr/bin/env python3
"""Tests de H_ZK_PORT_25 (frontera de Pareto en (w, m, b))."""

import copy
import json
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_c3_pareto_limbs as pl


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


def _punto(campo, bits_p, w, m, b):
    return pl.punto(campo, bits_p, w, m, b)


class TestModelo(unittest.TestCase):
    def test_range_bits(self):
        self.assertEqual(pl.range_bits(88, 18), 107)
        self.assertEqual(pl.range_bits(86, 18), 107)
        self.assertEqual(pl.range_bits(85, 18), 89)
        self.assertEqual(pl.range_bits(64, 18), 71)
        self.assertEqual(pl.range_bits(64, 17), 84)
        self.assertEqual(pl.check_bits(85, 18), 90)
        self.assertEqual(pl.check_bits(64, 17), 85)

    def test_filas_88x3(self):
        p = _punto("bn254", 254, 88, 3, 18)
        self.assertEqual((p["filas_carry"], p["filas_limb"],
                          p["filas_totales"]), (18, 15, 33))
        self.assertEqual(p["bits_signo"], 92)
        self.assertEqual(p["margen_signo"], 15)
        self.assertEqual(p["k_mul_max"], 87380)
        self.assertEqual(p["k_ops_crit"], 87381)

    def test_filas_64x4_b18(self):
        p = _punto("bn254", 254, 64, 4, 18)
        self.assertEqual((p["filas_carry"], p["filas_limb"],
                          p["filas_totales"]), (16, 16, 32))
        self.assertEqual(p["bits_signo"], 68)
        self.assertEqual(p["margen_signo"], 3)
        self.assertEqual(p["k_ops_crit"], 16)

    def test_filas_64x4_b17(self):
        p = _punto("bn254", 254, 64, 4, 17)
        self.assertEqual((p["filas_carry"], p["filas_limb"],
                          p["filas_totales"]), (20, 16, 36))
        self.assertEqual(p["margen_signo"], 16)
        self.assertEqual(p["k_ops_crit"], 131072)

    def test_85x3_minimo_filas(self):
        p = _punto("bn254", 254, 85, 3, 18)
        self.assertTrue(p["factible"])
        self.assertEqual((p["filas_carry"], p["filas_limb"],
                          p["filas_totales"]), (15, 15, 30))
        self.assertEqual(p["k_mul_max"], 1)
        self.assertEqual(p["k_ops_crit"], 2)
        self.assertEqual(p["margen_signo"], 0)
        self.assertEqual(p["margen_check"], 1)


class TestDominancia(unittest.TestCase):
    def test_86x3_domina_88x3(self):
        p86 = _punto("bn254", 254, 86, 3, 18)
        p88 = _punto("bn254", 254, 88, 3, 18)
        self.assertEqual(p86["filas_totales"], p88["filas_totales"])
        self.assertGreater(p86["k_ops_crit"], p88["k_ops_crit"])
        self.assertGreater(p86["margen_signo"], p88["margen_signo"])
        self.assertTrue(pl.domina(p86, p88))
        self.assertFalse(pl.domina(p88, p86))

    def test_127x2_domina_64x4(self):
        p127 = _punto("bn254", 254, 127, 2, 18)
        p64 = _punto("bn254", 254, 64, 4, 18)
        self.assertEqual(p127["filas_totales"], p64["filas_totales"])
        self.assertGreater(p127["k_ops_crit"], p64["k_ops_crit"])
        self.assertGreater(p127["margen_signo"], p64["margen_signo"])
        self.assertTrue(pl.domina(p127, p64))
        self.assertFalse(pl.domina(p64, p127))

    def test_85x3_no_dominado(self):
        p85 = _punto("bn254", 254, 85, 3, 18)
        p127 = _punto("bn254", 254, 127, 2, 18)
        self.assertLess(p85["filas_totales"], p127["filas_totales"])
        self.assertFalse(pl.domina(p127, p85))
        self.assertFalse(pl.domina(p85, p127))


class TestBarrido(unittest.TestCase):
    def test_frontera_bn254_b18(self):
        pts = [p for p in pl.barrido("bn254", 254, 18) if p["factible"]]
        f = pl.frontera(pts)
        claves = [(p["w"], p["m"]) for p in f]
        self.assertEqual(claves, [(85, 3), (127, 2), (86, 3)])

    def test_frontera_bls12_381_b18(self):
        pts = [p for p in pl.barrido("bls12_381", 255, 18)
               if p["factible"]]
        f = pl.frontera(pts)
        claves = [(p["w"], p["m"]) for p in f]
        self.assertEqual(claves, [(85, 3), (64, 4), (86, 3)])

    def test_bls_no_tiene_127x2(self):
        pts = pl.barrido("bls12_381", 255, 18)
        self.assertFalse(any(p["w"] == 127 and p["m"] == 2 for p in pts))
        self.assertTrue(any(p["w"] == 86 and p["m"] == 3 for p in pts))
        self.assertTrue(any(p["w"] == 85 and p["m"] == 3 for p in pts))

    def test_sin_carry_menor_18_con_k_87381(self):
        pts = [p for p in pl.barrido("bn254", 254, 18) if p["factible"]]
        malos = [p for p in pts
                 if p["filas_carry"] < 18 and p["k_ops_crit"] >= 87381]
        self.assertEqual(malos, [])
        con_umbral = [p for p in pts if p["k_ops_crit"] >= 87381]
        self.assertEqual(min(p["filas_carry"] for p in con_umbral), 18)


class TestCircom(unittest.TestCase):
    def test_aislado_132(self):
        c = pl._circom()
        q = {x["id"]: x for x in c["aislados"]}["circom_quadratic_132"]
        self.assertEqual(q["columnas"], 5)
        self.assertEqual(q["capacidad"], 106)
        self.assertEqual(q["bits_signo"], 68)
        self.assertEqual(q["ahorro_por_columna"], 38)
        self.assertEqual(q["ahorro_total"], 190)

    def test_cubico_200(self):
        c = pl._circom()
        q = {x["id"]: x for x in c["aislados"]}["circom_cubic_200"]
        self.assertEqual(q["columnas"], 6)
        self.assertEqual(q["capacidad"], 184)
        self.assertEqual(q["ahorro_total"], 696)

    def test_acoplado_max(self):
        c = pl._circom()
        self.assertEqual(c["sistema"]["m_carry_sistema"], 246)
        self.assertEqual(c["sistema"]["capacidad_sistema"], 184)
        q = {x["id"]: x for x in c["sistema"]["casos"]}[
            "circom_quadratic_132"]
        self.assertEqual(q["ahorro_total"], 580)


class TestRecibo(unittest.TestCase):
    def test_predicciones(self):
        r = pl.construir_recibo()
        p = r["parte_e_predicciones"]
        self.assertTrue(p["127x2_excluido_bls12_381_b18"])
        self.assertTrue(p["85x3_factible_bls12_381_b18"])
        self.assertTrue(p["sin_carry_menor_18_con_k_87381_bn254_b18"])
        self.assertEqual(p["85x3_filas_totales_bn254_b18"], 30)
        self.assertEqual(p["64x4_b18_filas_carry"], 16)
        self.assertEqual(p["64x4_b17_filas_carry"], 20)
        self.assertEqual(p["min_filas_carry_con_k_87381_bn254_b18"], 18)

    def test_cota_de_cociente_corrige_el_eje_k(self):
        p = pl.construir_recibo()["parte_e_predicciones"]
        self.assertEqual(p["86x3_k_ops_crit_caja_bn254_b18"], 349525)
        self.assertEqual(p["86x3_k_cociente_bn254_b18"], 21)
        self.assertEqual(p["86x3_k_ops_crit_efectivo_bn254_b18"], 22)
        self.assertEqual(p["86x3_acotado_por_bn254_b18"], "cociente")
        self.assertEqual(p["88x3_k_cociente_bn254_b18"], 1354)
        self.assertEqual(p["88x3_k_ops_crit_efectivo_bn254_b18"], 1355)
        self.assertEqual(p["64x4_k_ops_crit_efectivo_bn254_b18"], 6)
        self.assertGreater(p["puntos_donde_el_cociente_muerde_bn254_b18"],
                           0)
        self.assertEqual(p["cociente_86x3_igual_en_los_campos"], [4, 8, 21])
        self.assertGreater(p["puntos_con_cociente_mandando_bn254_b18"], 0)

    def test_ninguna_config_domina_por_el_eje_de_caja(self):
        p = pl.construir_recibo()["parte_e_predicciones"]
        self.assertFalse(p["86x3_domina_88x3_bn254_b18"])
        self.assertFalse(p["88x3_domina_86x3_bn254_b18"])
        self.assertFalse(p["127x2_domina_64x4_bn254_b18"])

    def test_contador_separa_hallazgos(self):
        c = pl.construir_recibo()["parte_e2_contador_predicciones"]
        self.assertEqual(c["declaradas"], 3)
        self.assertEqual(c["cumplidas"], 3)
        self.assertEqual(c["fallidas"], [])
        self.assertEqual([h["clave"] for h in c["hallazgos_dominancia"]],
                         list(pl.HALLAZGOS_DOMINANCIA))
        self.assertEqual([h["valor"] for h in c["hallazgos_dominancia"]],
                         [False, False, False])

    def test_factibilidad_y_regimen_fijos(self):
        r = pl.construir_recibo()["resumen"]
        self.assertEqual(r["puntos_evaluados"], 3522)
        self.assertEqual(r["puntos_factibles"], 3522)
        self.assertEqual(r["acotado_por_signo"], 3427)
        self.assertEqual(r["acotado_por_cociente"], 95)
        self.assertEqual(r["predicciones_declaradas"], 3)
        self.assertEqual(r["predicciones_cumplidas"], 3)

    def test_formas_cerradas_de_la_frontera(self):
        g = pl.construir_recibo()["parte_h_frontera_regimen"]
        self.assertEqual(g["puntos"], 3522)
        self.assertEqual(g["coinciden"], 3522)
        self.assertEqual(g["n_fallos_cociente"], 0)
        self.assertEqual(g["n_fallos_mul"], 0)
        self.assertEqual(pl.k_cociente_forma(21888242871839275222246405745257275088548364400416034343698204186575808495617, 86, 3), 21)
        self.assertEqual(pl.k_cociente_forma(21888242871839275222246405745257275088548364400416034343698204186575808495617, 88, 3), 1354)
        self.assertEqual(pl.k_mul_max_forma(88, 3, 107), 87380)

    def test_frontera_generaliza_fuera_de_muestra(self):
        """Prediccion declarada antes de medir, con ``b`` no usado al ajustar.

        Todo el barrido del recibo usa ``b`` en ``{16, 17, 18}``.  Aqui se
        pide que las dos formas cerradas sigan valiendo en ``{19, 20, 21}``
        y que el cociente siga mandando solo en ``m`` de 2 a 4.
        """
        total = coinciden = 0
        fallos = []
        cociente_por_m = {}
        for campo, bits_p, M in pl.CAMPOS:
            for b in (19, 20, 21):
                for p in pl.barrido(campo, bits_p, b, M):
                    kc = pl.k_cociente_forma(M, p["w"], p["m"])
                    km = pl.k_mul_max_forma(p["w"], p["m"],
                                            p["range_bits"])
                    total += 1
                    if kc != p["k_cociente"] or km != p["k_mul_max"]:
                        fallos.append([p["campo"], b, p["w"], p["m"]])
                    predicho = "cociente" if kc < km else "signo"
                    if predicho == p["acotado_por"]:
                        coinciden += 1
                    if predicho == "cociente":
                        cociente_por_m[p["m"]] = (
                            cociente_por_m.get(p["m"], 0) + 1)
        self.assertEqual(total, 3522)
        self.assertEqual(coinciden, 3522)
        self.assertEqual(fallos, [])
        self.assertEqual(cociente_por_m, {2: 3, 3: 50, 4: 41})

    def test_sha256(self):
        r = pl.construir_recibo()
        self.assertEqual(r["sha256"], pl.sha256_canonico(r))
        self.assertEqual(pl.verificar_recibo(r), [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(pl.construir_recibo()))

    def test_rechaza_alterado(self):
        r = pl.construir_recibo()
        mutado = copy.deepcopy(r)
        mutado["resumen"]["puntos_factibles"] += 1
        self.assertTrue(pl.verificar_recibo(mutado))

    def test_recibo_archivo(self):
        if not pl.RUTA_RECIBO.exists():
            self.skipTest("recibo aun no generado")
        r = json.loads(pl.RUTA_RECIBO.read_text(encoding="utf-8"))
        self.assertEqual(pl.verificar_recibo(r), [])


if __name__ == "__main__":
    unittest.main()
