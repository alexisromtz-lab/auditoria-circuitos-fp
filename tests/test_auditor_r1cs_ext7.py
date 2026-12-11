"""Pruebas de H_ZK_EXT_7: semantica P1, umbral bilineal y septima clase."""

import copy
import json
import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import umbral_bilineal_r1cs as e7
from auditoria_fp import reticulo_bilineal_r1cs as e6
from auditoria_fp import zonotopo_colision_r1cs as ext4

P = e7.P
N = e7.N
COTA = e7.COTA


def _modelo(binario, simbolos, dominios):
    temporal, r1cs, sym, _ = ext4._escribir_temporal(
        binario, simbolos, dominios)
    try:
        return ext4._cargar(r1cs, sym)
    finally:
        import shutil
        shutil.rmtree(temporal, ignore_errors=True)


class SemanticaP1(unittest.TestCase):
    def test_separacion_preimagenes(self):
        sep = e7.separar_preimagenes_de_clases(P, N)
        self.assertEqual(sep["tau"], 32)
        self.assertEqual(sep["n_preimagenes_enteras"], 16)
        self.assertEqual(sep["producto_preimagenes"], N * N - P)
        self.assertEqual(sep["producto_preimagenes"], (1 << 32) - 1)
        self.assertEqual(sep["clase_colisionante"], (1 << 32) - 1)
        self.assertTrue(sep["residuos_iguales"])
        self.assertEqual(sep["delta_entre_valores"], P)
        self.assertEqual(sep["colision_entre_valores"], [N * N, N * N - P])

    def test_clasificar_p1_anota_semantica(self):
        binario, simbolos = ext4.circuito_producto(P)
        dominios = {"main.u": [0, 1 << 31], "main.v": [0, 1 << 31]}
        modelo, simbolos_leidos = _modelo(binario, simbolos, dominios)
        resultado = e7.clasificar_p1(modelo, simbolos_leidos, dominios)
        self.assertEqual(resultado["semantica"], e7.P1)
        self.assertEqual(resultado["veredicto"], e7.SEGURO)


class EscalaGaussiana(unittest.TestCase):
    def test_escala_por_dimension(self):
        for d in (1, 2, 3):
            matriz = e7.matriz_generica(d)
            base = e7.bases_aleatorias(COTA, d, n=1)[0]
            escala = e7.escala_canal_lineal(matriz, base, P)
            self.assertEqual(escala["dim"], 2 * d)
            self.assertGreater(escala["norma_sq"], 0)
            self.assertLessEqual(abs(escala["ratio_bits_vs_p"]), 6)
            self.assertLessEqual(
                abs(escala["b_que_contiene"] - e7._prediccion_b(P, d)), 1)

    def test_prediccion_b(self):
        self.assertEqual(e7._prediccion_b(P, 1), 32)
        self.assertEqual(e7._prediccion_b(P, 2), 16)
        self.assertEqual(e7._prediccion_b(P, 3), 11)


class FamiliaB(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.parte = e7.barrer_familia_B(2, P)

    def test_amplitud_teorema(self):
        self.assertTrue(self.parte["cota_segura_bajo_p"])
        self.assertTrue(self.parte["cota_critica_sobre_p"])
        self.assertEqual(self.parte["caja_critica"],
                         self.parte["caja_segura_max"] + 1)
        self.assertFalse(self.parte["gaussiana_aplica"])

    def test_veredicto(self):
        self.assertIn(self.parte["veredicto_critica"],
                      (e7.INDETERMINADO_SVP, e7.COLISION))


class FamiliaA(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.resultados = [e7.barrer_familia_A(d, P) for d in (1, 2, 3)]

    def test_ley_gaussiana(self):
        for r in self.resultados:
            self.assertLessEqual(abs(r["desviacion_bits"]), 1, r["d"])
            self.assertTrue(r["gaussiana_confirmada"], r["d"])
            self.assertLessEqual(r["b_min"], r["b_medido"])
            self.assertLessEqual(r["b_medido"], r["b_max"])

    def test_sin_colision_completa_en_caja_chica(self):
        for r in self.resultados:
            self.assertFalse(r["colision_completa_en_caja_chica"], r["d"])
            self.assertEqual(r["veredicto"], e7.INDETERMINADO_SVP)


class SeptimaClase(unittest.TestCase):
    def test_caso_indeterminado(self):
        matriz = e7.matriz_generica(2, semilla=7)
        caja = (1 << 4) - 1
        resultado = e7.analizar_forma(
            matriz, caja, P, e7.bases_deterministas(caja, 2, extra=2))
        self.assertEqual(resultado["veredicto"], e7.INDETERMINADO_SVP)
        self.assertTrue(resultado["septima_clase"])
        self.assertGreaterEqual(resultado["cota_amplitud"], P)
        self.assertIsNotNone(resultado["frontera_inferior_lll"])


class Certificado(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cert = e7._caso_certificado_producto()

    def test_layout(self):
        self.assertEqual(self.cert["n_wires"], 71)
        self.assertEqual(self.cert["n_constraints"], 70)
        self.assertEqual(self.cert["n_prv"], 69)

    def test_colision(self):
        self.assertTrue(self.cert["delta_es_p"])
        self.assertTrue(self.cert["todos_validos"])
        self.assertTrue(self.cert["publicos_iguales"])
        self.assertEqual(self.cert["testigos"][0]["publico"],
                         [1, (1 << 32) - 1])
        self.assertEqual(self.cert["testigos"][1]["residuo"],
                         (1 << 32) - 1)
        for testigo in self.cert["testigos"]:
            self.assertEqual(testigo["dof"], 0)


class PuentePort(unittest.TestCase):
    def test_e_ff_y_w_ff(self):
        self.assertEqual(e7.w_ff(P, 256), 29)
        self.assertLess(e7.e_ff(9, 29), P)
        self.assertGreaterEqual(e7.e_ff(9, 30), P)

    def test_puente_bn254(self):
        p = dict(e7.CUERPOS)["BN254"]
        fila = e7.puente_port(p, 256, 86, "BN254")
        self.assertEqual(fila["m"], 3)
        self.assertTrue(fila["e_ff_bajo_p"])
        self.assertFalse(fila["lll_omitido"])
        escala = fila["escala_lll"]
        self.assertLessEqual(abs(escala["ratio_bits_vs_p"]), 8)
        self.assertIn(escala["b_que_contiene"], (41, 42, 43, 44))


class Recibo(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = e7.construir_recibo()

    def test_recomputa_y_disco(self):
        self.assertEqual(e7.verificar_recibo(self.doc), [])
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXT7.json")
        with open(ruta, encoding="utf-8") as archivo:
            en_disco = json.load(archivo)
        self.assertEqual(e7.json_canonico(self.doc),
                         e7.json_canonico(en_disco))

    def test_determinista(self):
        self.assertEqual(e7.construir_recibo()["digest"],
                         e7.construir_recibo()["digest"])

    def test_estructura(self):
        self.assertEqual(self.doc["semantica"], e7.P1)
        self.assertEqual(self.doc["esquema"],
                         "auditoria-fp/auditor-r1cs-ext7-v1")
        self.assertEqual(self.doc["parte_a"]["separacion"]["tau"], 32)
        self.assertTrue(self.doc["parte_a"]["caso_indeterminado_svp"]
                        ["septima_clase"])
        self.assertIn(e7.INDETERMINADO_SVP, self.doc["clases"])

    def test_mutaciones(self):
        mutado = copy.deepcopy(self.doc)
        mutado["semantica"] = "P2"
        self.assertTrue(e7.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_a"]["separacion"]["tau"] = 16
        self.assertTrue(e7.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_b"]["caja_critica"] += 1
        self.assertTrue(e7.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["parte_c"]["resultados"][0]["b_medido"] = 99
        self.assertTrue(e7.verificar_recibo(mutado))
        mutado = copy.deepcopy(self.doc)
        mutado["digest"] = "0" * 64
        self.assertTrue(e7.verificar_recibo(mutado))


class Pureza(unittest.TestCase):
    def test_sin_float_ni_red(self):
        ruta = os.path.join(RAIZ, "src", "auditoria_fp",
                            "umbral_bilineal_r1cs.py")
        with open(ruta, encoding="utf-8") as archivo:
            fuente = archivo.read()
        for prohibido in ("float(", "import time", "import socket",
                          "import datetime", "import requests",
                          "import urllib", "time.time", "random."):
            self.assertNotIn(prohibido, fuente)


if __name__ == "__main__":
    unittest.main()
