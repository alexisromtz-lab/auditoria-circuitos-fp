"""Pruebas de H_ZK_EXT_5: dicotomia, Fermat y pipeline unificado."""

import json
import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import pipeline_portabilidad_r1cs as pl

P = pl.P
N = pl.N


class Dicotomia(unittest.TestCase):
    def test_cuadrado_inyectivo_en_banda(self):
        for m in (1 << 32, 1 << 62):
            cert = pl.certificar_cuadratica(1, 0, 0, 0, m, P)
            self.assertTrue(cert["inyectivo"], "M=%s" % m)
            self.assertEqual(cert["colisiones"], [])
            self.assertGreater(m * m + 1, P)

    def test_cuadrado_no_inyectivo_si_distancia_p(self):
        cert = pl.certificar_cuadratica(1, 0, 0, 0, P, P)
        self.assertFalse(cert["inyectivo"])

    def test_hay_par_suma(self):
        self.assertFalse(pl._hay_par_suma(0, 0, 10))
        self.assertFalse(pl._hay_par_suma(20, 0, 10))
        self.assertTrue(pl._hay_par_suma(7, 0, 10))

    def test_fermat_16_pares(self):
        f = pl.espectro_fermat(P, N)
        self.assertEqual(f["objetivo"], (1 << 32) - 1)
        self.assertEqual(f["factores_primos"], ["3", "5", "17", "257",
                                                "65537"])
        self.assertEqual(f["tau"], 32)
        self.assertEqual(f["n_pares"], 16)
        self.assertTrue(f["todos_en_dominio"])
        self.assertTrue(f["todos_mismo_residuo"])
        self.assertEqual(f["residuo_compartido"], (1 << 32) - 1)
        self.assertTrue(f["incluye_3_y_1431655765"])
        self.assertTrue(f["incluye_5_y_858993459"])
        self.assertTrue(f["par_maximo_mismo_residuo"])


class TestigosAislados(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.parte = pl._caso_parte_b()

    def test_layout(self):
        self.assertEqual(self.parte["n_wires"], 70)
        self.assertEqual(self.parte["n_constraints"], 69)
        self.assertEqual(self.parte["n_prv"], 68)
        self.assertEqual(self.parte["n_pub"], 2)

    def test_rank_y_dof(self):
        self.assertEqual(self.parte["rangos"], [68])
        self.assertEqual(self.parte["dofs"], [0])
        self.assertTrue(self.parte["rank_invariante"])
        self.assertTrue(self.parte["dof_invariante"])
        self.assertEqual(self.parte["k_int"], 0)

    def test_testigos(self):
        self.assertEqual(self.parte["n_pares_testigo"], 17)
        self.assertTrue(self.parte["todos_validos"])
        self.assertTrue(self.parte["mismo_publico"])
        self.assertEqual(self.parte["publicos_unicos"],
                         [[1, (1 << 32) - 1]])
        for t in self.parte["testigos"]:
            self.assertTrue(t["valido"])
            self.assertEqual(t["rango"], 68)
            self.assertEqual(t["dof"], 0)
            self.assertEqual(t["publico"], [1, (1 << 32) - 1])

    def test_par_3_y_1431655765_presente(self):
        pares = {(t["u"], t["v"]) for t in self.parte["testigos"]}
        self.assertIn((3, 1431655765), pares)
        self.assertIn((5, 858993459), pares)
        self.assertIn((N, N), pares)


class PipelineUnificado(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.parte = pl.construir_recibo()["parte_c"]

    def test_cuatro_clases(self):
        self.assertTrue(self.parte["cuatro_clases"])
        self.assertEqual(set(self.parte["conteo"]),
                         {pl.FUGA, pl.SEGURO_EXACTO, pl.FALSO_POSITIVO,
                          pl.COLISION_REAL})
        self.assertEqual(self.parte["conteo"][pl.FUGA], 1)
        self.assertEqual(self.parte["conteo"][pl.SEGURO_EXACTO], 1)
        self.assertEqual(self.parte["conteo"][pl.FALSO_POSITIVO], 1)
        self.assertEqual(self.parte["conteo"][pl.COLISION_REAL], 1)

    def test_clasificacion_por_caso(self):
        mapa = {c["nombre"]: c for c in self.parte["casos"]}
        self.assertEqual(mapa["fuga_sin_cota"]["veredicto"], pl.FUGA)
        self.assertEqual(mapa["seguro_exacto"]["veredicto"],
                         pl.SEGURO_EXACTO)
        self.assertEqual(mapa["falso_positivo"]["veredicto"],
                         pl.FALSO_POSITIVO)
        self.assertEqual(mapa["colision_real"]["veredicto"],
                         pl.COLISION_REAL)
        self.assertEqual(mapa["fuga_sin_cota"]["etapa"], 1)
        self.assertEqual(mapa["seguro_exacto"]["etapa"], 2)
        self.assertEqual(mapa["falso_positivo"]["etapa"], 3)
        self.assertEqual(mapa["colision_real"]["etapa"], 3)

    def test_seguro_bajo_p(self):
        mapa = {c["nombre"]: c for c in self.parte["casos"]}
        p_quad = mapa["seguro_exacto"]["resumen"]["p_quad_zonotopo"]
        self.assertLessEqual(p_quad, P)

    def test_colision_real_delta(self):
        mapa = {c["nombre"]: c for c in self.parte["casos"]}
        decisiones = mapa["colision_real"]["resumen"]["decisiones"]
        self.assertTrue(all(d.get("colision_real") for d in decisiones))
        for d in decisiones:
            self.assertEqual(d["delta"], P)
            self.assertTrue(d["delta_es_kp"])


class Recibo(unittest.TestCase):
    def test_recomputa_y_disco(self):
        doc = pl.construir_recibo()
        self.assertEqual(pl.verificar_recibo(doc), [])
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXT5.json")
        with open(ruta, encoding="utf-8") as archivo:
            en_disco = json.load(archivo)
        self.assertEqual(pl.json_canonico(doc), pl.json_canonico(en_disco))

    def test_determinista(self):
        uno = pl.construir_recibo()
        dos = pl.construir_recibo()
        self.assertEqual(uno["digest"], dos["digest"])

    def test_mutaciones(self):
        doc = pl.construir_recibo()
        mutado = json.loads(pl.json_canonico(doc))
        mutado["parte_b"]["k_int"] = 1
        self.assertTrue(pl.verificar_recibo(mutado))
        mutado = json.loads(pl.json_canonico(doc))
        mutado["parte_a"]["fermat"]["n_pares"] = 15
        self.assertTrue(pl.verificar_recibo(mutado))
        mutado = json.loads(pl.json_canonico(doc))
        mutado["parte_c"]["casos"][0]["veredicto"] = pl.SEGURO_EXACTO
        self.assertTrue(pl.verificar_recibo(mutado))
        mutado = json.loads(pl.json_canonico(doc))
        mutado["digest"] = "0" * 64
        self.assertTrue(pl.verificar_recibo(mutado))


class Pureza(unittest.TestCase):
    def test_sin_float_ni_red(self):
        ruta = os.path.join(RAIZ, "src", "auditoria_fp",
                            "pipeline_portabilidad_r1cs.py")
        with open(ruta, encoding="utf-8") as archivo:
            fuente = archivo.read()
        for prohibido in ("float(", "import time", "import socket",
                          "import datetime", "import requests",
                          "import urllib", "time.time", "random."):
            self.assertNotIn(prohibido, fuente)


if __name__ == "__main__":
    unittest.main()
