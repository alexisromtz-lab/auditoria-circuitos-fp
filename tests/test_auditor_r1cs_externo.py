"""Tests exactos de H_ZK_EXT_1: auditor estatico de .r1cs reales.

Todos los artefactos binarios se generan en directorios temporales fuera de
``build/`` y se borran en ``finally``.  Sin ``float``, sin reloj y sin red.
"""

import contextlib
import copy
import io
import json
import os
import shutil
import struct
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import auditor_r1cs_externo as aur  # noqa: E402
from auditoria_fp.circuitos_binarios import gadget_less_than3  # noqa: E402
from auditoria_fp.r1cs import es_valido  # noqa: E402
from auditoria_fp.r1cs_binario import (  # noqa: E402
    serializar_r1cs, serializar_sym)


def _caso(doc, nombre):
    return next(c for c in doc["casos"] if c["nombre"] == nombre)


def _cuerpo(caso, nombre):
    return next(b for b in caso["cuerpos"] if b["cuerpo"] == nombre)


def _dominios_lessthan64():
    dominios = {
        "main.out": [0, 1],
        "main.a": [0, (1 << 64) - 1],
        "main.b": [0, (1 << 64) - 1],
    }
    for i in range(65):
        dominios["main.bits[%d]" % i] = [0, 1]
    return dominios


class TestAuditorR1CSExterno(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = aur.construir_recibo()
        cls.caso1 = _caso(cls.doc, "caso1_colapso_coeficiente_lessthan64")
        cls.caso2 = _caso(cls.doc, "caso2_desborde_envolvente_4x63")

    def test_residuo_simetrico(self):
        self.assertEqual(aur.residuo_simetrico(0, 101), 0)
        self.assertEqual(aur.residuo_simetrico(50, 101), 50)
        self.assertEqual(aur.residuo_simetrico(51, 101), -50)
        self.assertEqual(aur.residuo_simetrico(100, 101), -1)

    def test_caso1_colapso_coeficiente(self):
        caso = self.caso1
        self.assertEqual(caso["coeficientes"]["max_abs"], str(1 << 64))
        self.assertEqual(caso["max_rango_fila"]["rango"], str((1 << 65) - 1))
        self.assertEqual(caso["p_floor"], str(1 << 65))
        self.assertTrue(caso["dominio_completo"])
        self.assertEqual(caso["n_wires"], 69)
        self.assertEqual(caso["n_constraints"], 67)
        self.assertEqual(caso["n_pub"], 4)
        esperados = {
            "M31": aur.COLAPSO,
            "BabyBear": aur.COLAPSO,
            "Goldilocks": aur.COLAPSO,
            "BN254": aur.SEGURO,
            "BLS12-381": aur.SEGURO,
        }
        for nombre, veredicto in esperados.items():
            cuerpo = _cuerpo(caso, nombre)
            self.assertEqual(cuerpo["veredicto"], veredicto, nombre)
            self.assertTrue(cuerpo["testigo_valido"], nombre)
            self.assertEqual(cuerpo["rango"], 65, nombre)
            self.assertEqual(cuerpo["dof"], 0, nombre)
        for nombre in ("M31", "BabyBear", "Goldilocks"):
            par = _cuerpo(caso, nombre)["par"]
            self.assertIsNotNone(par, nombre)
            self.assertTrue(par["ambos_validos"], nombre)
            self.assertTrue(par["publicos_iguales"], nombre)
            self.assertTrue(par["falso"], nombre)
            self.assertEqual((par["rango_a"], par["dof_a"]), (65, 0), nombre)
            self.assertEqual((par["rango_b"], par["dof_b"]), (65, 0), nombre)
        for nombre in ("BN254", "BLS12-381"):
            self.assertIsNone(_cuerpo(caso, nombre)["par"], nombre)

    def test_caso2_desborde_envolvente(self):
        caso = self.caso2
        self.assertEqual(caso["coeficientes"]["max_abs"], str(1 << 62))
        self.assertEqual(caso["max_rango_fila"]["rango"],
                         str(5 * (1 << 64) - 10))
        self.assertEqual(caso["p_floor"], str(5 * (1 << 64) - 9))
        self.assertTrue(caso["dominio_completo"])
        self.assertEqual(caso["n_wires"], 258)
        self.assertEqual(caso["n_constraints"], 257)
        self.assertEqual(caso["n_pub"], 2)
        esperados = {
            "M31": aur.COLAPSO,
            "BabyBear": aur.COLAPSO,
            "Goldilocks": aur.ENVOLVENTE,
            "BN254": aur.SEGURO,
            "BLS12-381": aur.SEGURO,
        }
        for nombre, veredicto in esperados.items():
            cuerpo = _cuerpo(caso, nombre)
            self.assertEqual(cuerpo["veredicto"], veredicto, nombre)
            self.assertTrue(cuerpo["testigo_valido"], nombre)
            self.assertEqual(cuerpo["rango"], 256, nombre)
            self.assertEqual(cuerpo["dof"], 0, nombre)
        gold = _cuerpo(caso, "Goldilocks")
        self.assertTrue(gold["candidato_b_valido"])
        par = gold["par"]
        self.assertIsNotNone(par)
        self.assertTrue(par["ambos_validos"])
        self.assertTrue(par["publicos_iguales"])
        self.assertEqual((par["rango_a"], par["dof_a"]), (256, 0))
        self.assertEqual((par["rango_b"], par["dof_b"]), (256, 0))
        self.assertEqual(int(par["suma_b"]),
                         (1 << 64) - (1 << 32) + 1)
        self.assertFalse(_cuerpo(caso, "BN254")["candidato_b_valido"])
        self.assertFalse(_cuerpo(caso, "BLS12-381")["candidato_b_valido"])
        self.assertIsNone(_cuerpo(caso, "BN254")["par"])
        for nombre in ("M31", "BabyBear"):
            self.assertTrue(
                _cuerpo(caso, nombre)["candidato_b_fuera_de_cuerpo"])

    def test_ley_p_floor_y_rango_invariante(self):
        for caso in (self.caso1, self.caso2):
            max_abs = int(caso["coeficientes"]["max_abs"])
            max_rango = int(caso["max_rango_fila"]["rango"])
            self.assertEqual(int(caso["p_floor"]),
                             max(max_abs, max_rango) + 1)
            rangos = {b["rango"] for b in caso["cuerpos"]}
            self.assertEqual(len(rangos), 1)
            self.assertEqual({b["dof"] for b in caso["cuerpos"]}, {0})

    def test_recibo_autoverificado(self):
        self.assertEqual(aur.verificar_recibo(self.doc), [])

    def test_recibo_determinista(self):
        segundo = aur.construir_recibo()
        self.assertEqual(aur.json_canonico(self.doc),
                         aur.json_canonico(segundo))

    def test_recibo_en_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXTERNO.json")
        self.assertTrue(os.path.isfile(ruta))
        with open(ruta, encoding="utf-8") as f:
            doc = json.load(f)
        self.assertEqual(aur.verificar_recibo(doc), [])
        self.assertEqual(aur.json_canonico(doc),
                         aur.json_canonico(self.doc))

    def test_mutaciones_detectadas(self):
        doc = copy.deepcopy(self.doc)
        doc["casos"][0]["p_floor"] = "1"
        self.assertTrue(aur.verificar_recibo(doc))
        doc = copy.deepcopy(self.doc)
        doc["casos"][1]["cuerpos"][2]["veredicto"] = aur.SEGURO
        self.assertTrue(aur.verificar_recibo(doc))
        doc = copy.deepcopy(self.doc)
        doc["casos"][1]["cuerpos"][2]["par"]["w_b"][2] ^= 1
        self.assertTrue(aur.verificar_recibo(doc))

    def test_cli_verificar(self):
        ruta = os.path.join(RAIZ, "RECIBO_AUDITOR_R1CS_EXTERNO.json")
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(aur.main(["--verificar", ruta]), 0)

    def test_cli_externo_temporal(self):
        binario, simbolos = gadget_less_than3(True, n_bits=64,
                                              p=aur.P_BN254)
        dominios = _dominios_lessthan64()
        temporal = tempfile.mkdtemp(prefix="auditor-ext-test-")
        try:
            r1cs = os.path.join(temporal, "circuito.r1cs")
            sym = os.path.join(temporal, "circuito.sym")
            dom = os.path.join(temporal, "dominios.json")
            with open(r1cs, "wb") as f:
                f.write(serializar_r1cs(binario))
            with open(sym, "w", encoding="utf-8") as f:
                f.write(serializar_sym(simbolos))
            with open(dom, "w", encoding="utf-8") as f:
                json.dump(dominios, f)
            salida = io.StringIO()
            with contextlib.redirect_stdout(salida):
                rc = aur.main(["--r1cs", r1cs, "--sym", sym,
                               "--dominios", dom, "--formato", "json"])
            self.assertEqual(rc, 0)
            doc = json.loads(salida.getvalue())
            self.assertEqual(doc["p_floor"], str(1 << 65))
            veredictos = {b["cuerpo"]: b["veredicto"]
                          for b in doc["cuerpos"]}
            self.assertEqual(veredictos["Goldilocks"], aur.COLAPSO)
            self.assertEqual(veredictos["BN254"], aur.SEGURO)
        finally:
            shutil.rmtree(temporal, ignore_errors=True)

    def test_lector_tolerante_wire2label(self):
        binario, simbolos = gadget_less_than3(True, n_bits=8,
                                              p=aur.P_BN254)
        datos = bytearray(serializar_r1cs(binario))
        n_secciones = struct.unpack("<I", datos[8:12])[0]
        pos = 12
        for _ in range(n_secciones):
            tipo = struct.unpack("<I", datos[pos:pos + 4])[0]
            tamano = struct.unpack("<Q", datos[pos + 4:pos + 12])[0]
            if tipo == 3:
                inicio = pos + 12
                datos[inicio:inicio + 8] = (0).to_bytes(8, "little")
                break
            pos += 12 + tamano
        temporal = tempfile.mkdtemp(prefix="auditor-ext-test-")
        try:
            ruta = os.path.join(temporal, "incoherente.r1cs")
            with open(ruta, "wb") as f:
                f.write(datos)
            modelo, _ = aur.cargar_r1cs(ruta)
            self.assertTrue(modelo["tolerante"])
            self.assertIsNotNone(modelo["aviso"])
            self.assertEqual(modelo["n_wires"], binario["n_wires"])
            self.assertEqual(len(modelo["restricciones"]),
                             binario["n_constraints"])
        finally:
            shutil.rmtree(temporal, ignore_errors=True)

    def test_sin_float_ni_red(self):
        with open(aur.__file__, encoding="utf-8") as f:
            texto = f.read()
        self.assertNotIn("float(", texto)
        self.assertNotIn("import math", texto)
        self.assertNotIn("import socket", texto)
        self.assertNotIn("import time", texto)


if __name__ == "__main__":
    unittest.main()
