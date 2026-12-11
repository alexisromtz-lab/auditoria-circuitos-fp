"""Tests exactos de H_ZK_EXT_2: propagacion de dominios y piso bilineal.

Solo ``int`` exacto, cero ``float``, sin reloj ni red.  Los artefactos
binarios se generan en directorios temporales fuera de ``build/``.
"""

import contextlib
import copy
import io
import json
import os
import shutil
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import propagador_dominios_r1cs as pr  # noqa: E402
from auditoria_fp.r1cs_binario import serializar_r1cs  # noqa: E402


def _caso(doc, nombre):
    return next(c for c in doc["casos"] if c["nombre"] == nombre)


def _cuerpo(caso, nombre):
    return next(b for b in caso["cuerpos"] if b["cuerpo"] == nombre)


COLISION = "multiplicacion_33x33_punto_ciego_bilineal"
CONTROL = "control_multiplicacion_31x31_seguro"


class TestPropagadorDominios(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = pr.construir_recibo()
        cls.colision = _caso(cls.doc, COLISION)
        cls.control = _caso(cls.doc, CONTROL)

    def test_inferencia_booleana(self):
        for caso, n_bits in ((self.colision, 66), (self.control, 62)):
            inferidos = caso["dominios_inferidos"]
            booleanas = caso["inferencia"]["booleanas_inferidas"]
            self.assertEqual(len(booleanas), n_bits)
            for nombre in booleanas:
                self.assertEqual(inferidos[nombre], ["0", "1"], nombre)

    def test_inferencia_lineal_x_y(self):
        cx = self.colision["dominios_inferidos"]
        self.assertEqual(cx["main.x"], ["0", str((1 << 33) - 1)])
        self.assertEqual(cx["main.y"], ["0", str((1 << 33) - 1)])
        cc = self.control["dominios_inferidos"]
        self.assertEqual(cc["main.x"], ["0", str((1 << 31) - 1)])
        self.assertEqual(cc["main.y"], ["0", str((1 << 31) - 1)])
        self.assertEqual(self.colision["inferencia"]["declarados"], 1)
        self.assertEqual(self.colision["inferencia"]["cables_inferidos"], 68)
        self.assertEqual(self.control["inferencia"]["cables_inferidos"], 64)
        self.assertTrue(self.colision["inferencia"]["convergido"])
        self.assertTrue(self.control["inferencia"]["convergido"])

    def test_inferencia_producto_intervalos(self):
        p = pr.P_BN254
        binario = {
            "p": p,
            "restricciones": [
                {"A": [(2, 1)], "B": [(3, 1)], "C": [(1, 1)]},
            ],
        }
        simbolos = [
            {"id": 0, "wire": 0, "componente": 0, "nombre": "1"},
            {"id": 1, "wire": 1, "componente": 0, "nombre": "out"},
            {"id": 2, "wire": 2, "componente": 0, "nombre": "a"},
            {"id": 3, "wire": 3, "componente": 0, "nombre": "b"},
        ]
        dominios = {"a": [0, 5], "b": [0, 7]}
        intervalos, inferidos, _info = pr.propagar_dominios(
            binario, simbolos, dominios)
        self.assertEqual(intervalos[1], (0, 35))
        self.assertEqual(inferidos["out"], (0, 35))

    def test_producto_intervalos_con_signos(self):
        self.assertEqual(pr._producto_intervalos((-2, 3), (-4, 5)),
                         (-12, 15))
        self.assertEqual(pr._producto_intervalos((0, 1), (-1, 0)), (-1, 0))

    def test_pisos_exactos_colision(self):
        caso = self.colision
        self.assertEqual(int(caso["p_lin_floor"]), 1 << 33)
        self.assertEqual(int(caso["max_rango_lineal"]), (1 << 33) - 1)
        self.assertEqual(int(caso["max_envolvente"]),
                         (1 << 66) - (1 << 33))
        self.assertEqual(int(caso["p_quad_floor"]),
                         (1 << 66) - (1 << 33) + 1)
        self.assertLessEqual(int(caso["p_lin_floor"]), pr.P_GOLDILOCKS)
        self.assertGreater(int(caso["p_quad_floor"]), pr.P_GOLDILOCKS)
        self.assertEqual(int(caso["coeficientes"]["max_abs"]), 1 << 32)

    def test_pisos_exactos_control(self):
        caso = self.control
        self.assertEqual(int(caso["max_rango_lineal"]),
                         (1 << 62) - (1 << 32) + 1)
        self.assertEqual(int(caso["p_lin_floor"]),
                         (1 << 62) - (1 << 32) + 2)
        self.assertEqual(int(caso["max_envolvente"]),
                         2 * ((1 << 62) - (1 << 32) + 1))
        self.assertEqual(int(caso["p_quad_floor"]),
                         (1 << 63) - (1 << 33) + 3)
        self.assertLess(int(caso["p_quad_floor"]), pr.P_GOLDILOCKS)

    def test_colision_goldilocks(self):
        co = self.colision["colision"]
        self.assertTrue(co["ambos_validos"])
        self.assertTrue(co["publicos_iguales"])
        self.assertTrue(co["testigos_distintos"])
        self.assertTrue(co["colision"])
        self.assertEqual(co["k_int"], 0)
        self.assertEqual((co["rango_a"], co["dof_a"]), (68, 0))
        self.assertEqual((co["rango_b"], co["dof_b"]), (68, 0))
        self.assertEqual(co["rango_a"], co["rango_b"])
        self.assertEqual(int(co["x_a"]), 1 << 32)
        self.assertEqual(int(co["y_a"]), 1 << 32)
        self.assertEqual(int(co["z_a"]), (1 << 32) - 1)
        self.assertEqual(int(co["x_b"]), 1)
        self.assertEqual(int(co["y_b"]), (1 << 32) - 1)
        self.assertEqual(int(co["z_b"]), (1 << 32) - 1)
        self.assertEqual(co["publico_a"], [1, (1 << 32) - 1])

    def test_veredictos_por_cuerpo(self):
        gold = _cuerpo(self.colision, "Goldilocks")
        self.assertEqual(gold["veredicto"], pr.BILINEAL)
        self.assertTrue(gold["punto_ciego_bilineal"])
        self.assertTrue(gold["p_lin_le_p"])
        self.assertTrue(gold["p_quad_gt_p"])
        for nombre in ("M31", "BabyBear"):
            self.assertEqual(_cuerpo(self.colision, nombre)["veredicto"],
                             pr.COLAPSO)
        for nombre in ("BN254", "BLS12-381"):
            self.assertEqual(_cuerpo(self.colision, nombre)["veredicto"],
                             pr.SEGURO)
        control_gold = _cuerpo(self.control, "Goldilocks")
        self.assertEqual(control_gold["veredicto"], pr.SEGURO)
        self.assertFalse(control_gold["punto_ciego_bilineal"])
        self.assertFalse(control_gold["p_quad_gt_p"])

    def test_recibo_autoverificado(self):
        self.assertEqual(pr.verificar_recibo(self.doc), [])

    def test_recibo_determinista(self):
        segundo = pr.construir_recibo()
        self.assertEqual(pr.json_canonico(self.doc),
                         pr.json_canonico(segundo))

    def test_recibo_en_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXT2.json")
        self.assertTrue(os.path.isfile(ruta))
        with open(ruta, encoding="utf-8") as f:
            doc = json.load(f)
        self.assertEqual(pr.verificar_recibo(doc), [])
        self.assertEqual(pr.json_canonico(doc),
                         pr.json_canonico(self.doc))

    def test_mutaciones_detectadas(self):
        doc = copy.deepcopy(self.doc)
        doc["casos"][0]["p_quad_floor"] = "1"
        self.assertTrue(pr.verificar_recibo(doc))
        doc = copy.deepcopy(self.doc)
        doc["casos"][0]["cuerpos"][2]["veredicto"] = pr.SEGURO
        self.assertTrue(pr.verificar_recibo(doc))
        doc = copy.deepcopy(self.doc)
        doc["casos"][0]["colision"]["dof_a"] = 1
        self.assertTrue(pr.verificar_recibo(doc))
        doc = copy.deepcopy(self.doc)
        doc["casos"][1]["cuerpos"][2]["veredicto"] = pr.BILINEAL
        self.assertTrue(pr.verificar_recibo(doc))

    def test_cli_verificar(self):
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXT2.json")
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(pr.main(["--verificar", ruta]), 0)

    def test_temporales_limpios(self):
        antes = set(os.listdir(tempfile.gettempdir()))
        pr.construir_recibo()
        despues = set(os.listdir(tempfile.gettempdir()))
        sobrantes = [n for n in despues - antes
                     if n.startswith("propagador-ext2-")]
        self.assertEqual(sobrantes, [])

    def test_cli_escribir_temporal(self):
        temporal = tempfile.mkdtemp(prefix="propagador-ext2-test-")
        try:
            ruta = os.path.join(temporal, "recibo.json")
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(pr.main(["--escribir", ruta]), 0)
            with open(ruta, encoding="utf-8") as f:
                doc = json.load(f)
            self.assertEqual(pr.verificar_recibo(doc), [])
        finally:
            shutil.rmtree(temporal, ignore_errors=True)

    def test_sin_float_ni_red(self):
        with open(pr.__file__, encoding="utf-8") as f:
            texto = f.read()
        self.assertNotIn("float(", texto)
        self.assertNotIn("import math", texto)
        self.assertNotIn("import socket", texto)
        self.assertNotIn("import time", texto)
        self.assertNotIn("datetime", texto)


if __name__ == "__main__":
    unittest.main()
