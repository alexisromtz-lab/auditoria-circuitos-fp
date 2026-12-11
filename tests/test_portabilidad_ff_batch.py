"""Tests exactos de H_ZK_PORT_8.

Solo int. Sin float, sin reloj, sin red.
"""

import functools
import json
import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_ff_batch as b
import portabilidad_ff_completo as ff
import portabilidad_foreign_field as pff


@functools.lru_cache(maxsize=None)
def _recibo():
    return b.construir_recibo()


class TestFormulas(unittest.TestCase):
    def test_efe_t(self):
        for _, _, w, m in b.CASOS_T:
            self.assertEqual(b.E_ff_t(1, m, w), b.E_ff(m, w))
        for t in (1, 2, 6, 7):
            L = (1 << 29) - 1
            self.assertEqual(b.E_ff_t(t, 9, 29),
                             (t + 1) * 9 * L * L + L)

    def test_t_max_valores(self):
        esperado = {
            "M31": 4,
            "BabyBear": 4,
            "Goldilocks": 6,
            "BN254": 3,
            "BLS12-381": 1,
        }
        for nombre, p, w, m in b.CASOS_T:
            self.assertEqual(b.t_max(p, 256, w), esperado[nombre], nombre)
            tm = esperado[nombre]
            self.assertLess(b.E_ff_t(tm, m, w), p, nombre)
            self.assertGreaterEqual(b.E_ff_t(tm + 1, m, w), p, nombre)

    def test_t_max_insuficiente(self):
        self.assertIsNone(b.t_max(101, 64, 8))

    def test_cotas_w1(self):
        cotas = b.cotas_acarreo_exactas(101, 8, 1)
        self.assertEqual(cotas["m"], 8)
        self.assertEqual(cotas["w"], 1)
        self.assertLessEqual(cotas["K_min"], cotas["K_max"])

    def test_cotas_coinciden(self):
        for _, p, w, m in b.CASOS_T:
            local = b.cotas_acarreo_exactas(p, m, w)
            oficial = pff.cotas_acarreo(p, m, w)
            for clave in ("K_min", "K_max", "rango", "offset"):
                self.assertEqual(local[clave], oficial[clave], clave)


class TestCompilador(unittest.TestCase):
    def test_solido_tamano(self):
        comp = b.compilar_r1cs_ff(b.GOLDILOCKS, 29, 9)
        self.assertEqual(comp["n_vars"], 1757)
        self.assertEqual(comp["n_restricciones"], 1774)
        cotas = b.coste_r1cs(b.GOLDILOCKS, 256, 29)
        self.assertEqual(cotas["total"], comp["n_restricciones"])

    def test_solido_rango_completo(self):
        comp = b.compilar_r1cs_ff(b.GOLDILOCKS, 29, 9)
        columnas = comp["n_vars"] - 1
        rango = b.rango_mod_p(comp["jacobiano"], columnas, b.GOLDILOCKS)
        self.assertEqual(rango, columnas)
        self.assertEqual(columnas - rango, 0)

    def test_matrices_satisfacen_testigo(self):
        comp = b.compilar_r1cs_ff(b.GOLDILOCKS, 29, 9)
        valores = comp["valores"]
        p = comp["p"]
        for fila_a, fila_b, fila_c in comp["filas"]:
            a = sum(coef * valores[var]
                    for var, coef in fila_a.items()) % p
            bv = sum(coef * valores[var]
                     for var, coef in fila_b.items()) % p
            c = sum(coef * valores[var]
                    for var, coef in fila_c.items()) % p
            self.assertEqual((a * bv - c) % p, 0)

    def test_variantes_k_int(self):
        casos = (
            (29, 9, True, True),
            (30, 9, True, True),
            (29, 9, False, True),
            (29, 9, True, False),
        )
        for w, m, rango_k, c3 in casos:
            fila = b.certificar_jacobiano(
                "Goldilocks", b.GOLDILOCKS, w, m, rango_k, c3)
            self.assertEqual(fila["k_int"], 0, (w, rango_k, c3))
            self.assertTrue(fila["rango_completo"], (w, rango_k, c3))

    def test_c1_falla_efe(self):
        fila = b.certificar_jacobiano(
            "Goldilocks", b.GOLDILOCKS, 30, 9, True, True)
        self.assertGreaterEqual(b.E_ff(9, 30), b.GOLDILOCKS)
        self.assertEqual(fila["k_int"], 0)

    def test_c4_matriz_identica(self):
        recibo = _recibo()
        variantes = recibo["parte_a_jacobiano"]["variantes"]
        self.assertTrue(variantes[4]["matriz_identica_a_solido"])
        self.assertFalse(variantes[0]["matriz_identica_a_solido"])


class TestFalsificadores(unittest.TestCase):
    def test_cuatro_falsificadores(self):
        filas = b.evaluar_falsificadores()
        self.assertEqual([f["codigo"] for f in filas],
                         ["FALLA_C1", "FALLA_C2", "FALLA_C3", "FALLA_C4"])
        for fila in filas:
            self.assertTrue(fila["aceptado_global_sin_condicion"],
                            fila["codigo"])
            self.assertFalse(fila["aceptado_global_con_condicion"],
                             fila["codigo"])

    def test_exacto_solo_c4(self):
        filas = {f["codigo"]: f for f in b.evaluar_falsificadores()}
        self.assertFalse(filas["FALLA_C1"]["aceptado_exacto"])
        self.assertFalse(filas["FALLA_C2"]["aceptado_exacto"])
        self.assertFalse(filas["FALLA_C3"]["aceptado_exacto"])
        self.assertTrue(filas["FALLA_C4"]["aceptado_exacto"])
        self.assertEqual(filas["FALLA_C4"]["residuo_exacto_max"], 0)

    def test_residuos_exactos(self):
        filas = {f["codigo"]: f for f in b.evaluar_falsificadores()}
        self.assertEqual(filas["FALLA_C1"]["residuo_exacto_max"], 1073741820)
        self.assertEqual(filas["FALLA_C2"]["residuo_exacto_max"], b.GOLDILOCKS)
        self.assertEqual(filas["FALLA_C3"]["residuo_exacto_max"],
                         (1 << 29) - 1)

    def test_dos_falsificadores_mismo_publico(self):
        f2 = {f["codigo"]: f for f in b.evaluar_falsificadores()}
        self.assertEqual(f2["FALLA_C2"]["w"], f2["FALLA_C3"]["w"])
        self.assertEqual(f2["FALLA_C2"]["m"], f2["FALLA_C3"]["m"])
        self.assertEqual(f2["FALLA_C2"]["S"], f2["FALLA_C3"]["S"])


class TestParteB(unittest.TestCase):
    def test_anchos_goldilocks(self):
        self.assertEqual(b.anchura_max(b.GOLDILOCKS, 29, 9, 6),
                         16544567033244622668)
        self.assertEqual(b.anchura_max(b.GOLDILOCKS, 29, 9, 7),
                         19138640408946351957)
        self.assertLess(b.anchura_max(b.GOLDILOCKS, 29, 9, 6), b.GOLDILOCKS)
        self.assertGreaterEqual(b.anchura_max(b.GOLDILOCKS, 29, 9, 7),
                                b.GOLDILOCKS)

    def test_falsificador_global_t1(self):
        fals = b.falsificador_global_t1()
        self.assertEqual(fals["A_int"], 1)
        self.assertEqual(fals["B_int"], b.GOLDILOCKS)
        self.assertEqual(fals["S"], b.GOLDILOCKS)
        self.assertEqual(fals["S_mod_p"], 0)
        self.assertTrue(fals["S_es_p"])
        self.assertTrue(fals["E_ff_menor_p"])
        self.assertTrue(fals["aceptado_global"])
        self.assertFalse(fals["aceptado_exacto"])
        self.assertGreater(fals["residuo_exacto_max"], 0)
        self.assertEqual(fals["K_final"], 0)
        self.assertIn("REFUTADO", fals["veredicto_global"])

    def test_transicion_refuta_global(self):
        recibo = _recibo()
        trans = recibo["parte_b_acumulacion"]["transicion_goldilocks"]
        self.assertTrue(trans["anchos"][0]["W_max_menor_p"])
        self.assertFalse(trans["anchos"][1]["W_max_menor_p"])
        self.assertTrue(trans["falsificador_global_t1"]["aceptado_global"])


class TestParteC(unittest.TestCase):
    ESPERADO = {
        ("M31", 254): 12, ("M31", 256): 12, ("M31", 381): 12,
        ("BabyBear", 254): 12, ("BabyBear", 256): 12, ("BabyBear", 381): 12,
        ("Goldilocks", 254): 29, ("Goldilocks", 256): 29,
        ("Goldilocks", 381): 28,
        ("BN254", 254): 85, ("BN254", 256): 86, ("BN254", 381): 96,
        ("BLS12-381", 254): 85, ("BLS12-381", 256): 86,
        ("BLS12-381", 381): 96,
    }

    def test_coste_componentes(self):
        fila = b.coste_r1cs(b.GOLDILOCKS, 256, 29)
        suma = (fila["booleanas_limbs"] + fila["recomp_limbs"]
                + fila["booleanas_carreo"] + fila["recomp_carreo"]
                + fila["productos"] + fila["identidades"] + fila["borde_C3"])
        self.assertEqual(suma, fila["total"])
        self.assertEqual(fila["total"], 1774)

    def test_w_ff_rango_prefijo(self):
        for _, p in b.CUERPOS:
            solido = b.w_ff_solido(p, 256)
            self.assertTrue(solido["seguro"])
            self.assertEqual(solido["w_ff"], solido["solidos"][-1]["w"])
            for fila in solido["solidos"]:
                self.assertLess(fila["E_ff"], p)

    def test_optimos(self):
        for (cuerpo, B), esperado in self.ESPERADO.items():
            p = dict(b.CUERPOS)[cuerpo]
            fila = b.optimo_coste(p, B)
            self.assertEqual(fila["w_optimo"], esperado, (cuerpo, B))
            minimo = min(item["coste"] for item in fila["curva"])
            self.assertEqual(fila["coste_optimo"], minimo, (cuerpo, B))
            self.assertLessEqual(fila["coste_optimo"], fila["coste_ff"])
            self.assertLessEqual(fila["w_optimo"], fila["w_ff"])

    def test_coincidencias(self):
        coincide = {
            ("M31", 254): True, ("M31", 256): True, ("M31", 381): True,
            ("BabyBear", 254): True, ("BabyBear", 256): True,
            ("BabyBear", 381): True,
            ("Goldilocks", 254): True, ("Goldilocks", 256): True,
            ("Goldilocks", 381): False,
            ("BN254", 254): False, ("BN254", 256): False,
            ("BN254", 381): False,
            ("BLS12-381", 254): False, ("BLS12-381", 256): False,
            ("BLS12-381", 381): False,
        }
        for (cuerpo, B), esperado in coincide.items():
            p = dict(b.CUERPOS)[cuerpo]
            self.assertEqual(b.optimo_coste(p, B)["coincide_con_w_ff"],
                             esperado, (cuerpo, B))


class TestRecibo(unittest.TestCase):
    @staticmethod
    def _sin_float(objeto):
        if isinstance(objeto, float):
            raise AssertionError("el recibo contiene un float")
        if isinstance(objeto, dict):
            for valor in objeto.values():
                TestRecibo._sin_float(valor)
        elif isinstance(objeto, (list, tuple)):
            for valor in objeto:
                TestRecibo._sin_float(valor)

    def test_recomputa(self):
        recibo = _recibo()
        self.assertEqual(b.verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], b.sha256_canonico(recibo))
        self.assertEqual(recibo["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-8")
        self._sin_float(recibo)

    def test_determinista(self):
        a = b.construir_recibo()
        self.assertEqual(a, _recibo())
        self.assertEqual(a["sha256"], _recibo()["sha256"])

    def test_secciones(self):
        recibo = _recibo()
        self.assertEqual(len(recibo["parte_a_jacobiano"]["variantes"]), 5)
        self.assertEqual(len(recibo["parte_a_jacobiano"]["falsificadores"]), 4)
        self.assertEqual(len(recibo["parte_b_acumulacion"]["campos"]), 5)
        self.assertEqual(len(recibo["parte_c_optimo"]), 15)
        for fila in recibo["parte_a_jacobiano"]["variantes"]:
            self.assertEqual(fila["k_int"], 0)

    def test_en_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_FF_BATCH.json")
        if not os.path.exists(ruta):
            self.skipTest("recibo no emitido")
        with open(ruta, "r", encoding="utf-8") as f:
            recibo = json.load(f)
        self.assertEqual(b.verificar_recibo(recibo), [])


if __name__ == "__main__":
    unittest.main()
