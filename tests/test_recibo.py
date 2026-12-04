import json
import os
import subprocess
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.cli import _mutar_un_byte  # noqa: E402
from auditoria_fp.recibo import (NOMBRE_RECIBO, NOMBRE_VERIFICADOR,  # noqa: E402
                                 construir_recibo, escribir_artefactos,
                                 json_canonico, leer_recibo, sellar,
                                 sha256_canonico, verificar_recibo)
from auditoria_fp.r1cs import es_valido  # noqa: E402
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402


def _rc(ruta_verificador, ruta_recibo):
    entorno = dict(os.environ)
    entorno["PYTHONDONTWRITEBYTECODE"] = "1"
    proceso = subprocess.run(
        [sys.executable, "-B", ruta_verificador, ruta_recibo],
        capture_output=True, text=True, env=entorno)
    return proceso.returncode, proceso.stdout + proceso.stderr


def _sin_float(obj):
    if isinstance(obj, bool) or isinstance(obj, int) or isinstance(obj, str):
        return True
    if isinstance(obj, float):
        return False
    if isinstance(obj, list):
        return all(_sin_float(x) for x in obj)
    if isinstance(obj, dict):
        return all(_sin_float(x) for x in obj.values())
    return obj is None


class TestRecibo(unittest.TestCase):
    def test_recibo_recomputa_y_no_usa_float(self):
        recibo = construir_recibo()
        self.assertEqual(verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertTrue(_sin_float(recibo))
        self.assertEqual(recibo["version"], "0.1.0")

    def test_contenido_de_los_casos(self):
        recibo = construir_recibo()
        casos = {caso["nombre"]: caso for caso in recibo["casos"]}
        vulnerable = casos["vulnerable_lineal"]["resultado"]
        self.assertEqual(vulnerable["nivel"], "colision")
        circuito = casos["vulnerable_lineal"]["circuito"]
        self.assertTrue(es_valido(circuito, vulnerable["testigo_colision"]))
        blindado = casos["blindado_booleano"]["resultado"]
        self.assertEqual(blindado["nivel"], "unico_global")
        self.assertEqual(blindado["soluciones"], 1)
        cuadratico = casos["cuadratico_producto"]["resultado"]
        self.assertEqual(cuadratico["nivel"], "colision")
        self.assertEqual(cuadratico["soluciones"], 100)
        hensel = recibo["hensel"]
        self.assertTrue(hensel["unico"]["verificado"])
        self.assertEqual(hensel["multiple"]["raices_mod_pk"], 101)

    def test_doble_emision_es_identica(self):
        recibo = construir_recibo()
        self.assertEqual(json_canonico(recibo), json_canonico(construir_recibo()))
        with tempfile.TemporaryDirectory() as uno:
            with tempfile.TemporaryDirectory() as dos:
                escribir_artefactos(uno)
                escribir_artefactos(dos)
                for nombre in (NOMBRE_RECIBO, NOMBRE_VERIFICADOR):
                    with open(os.path.join(uno, nombre), "rb") as f:
                        bytes_uno = f.read()
                    with open(os.path.join(dos, nombre), "rb") as f:
                        bytes_dos = f.read()
                    self.assertEqual(bytes_uno, bytes_dos)
                with open(os.path.join(uno, NOMBRE_VERIFICADOR),
                          "r", encoding="utf-8") as f:
                    self.assertEqual(f.read(), TEXTO_VERIFICADOR_CIRCUITO)

    def test_verificador_autonomo_acepta_y_detecta_mutacion(self):
        with tempfile.TemporaryDirectory() as temporal:
            escribir_artefactos(temporal)
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)
            with open(ruta_recibo, "r", encoding="utf-8") as f:
                texto = f.read()
            mutado = _mutar_un_byte(texto)
            self.assertIsNotNone(mutado)
            self.assertEqual(len(texto), len(mutado))
            self.assertEqual(sum(a != b for a, b in zip(texto, mutado)), 1)
            ruta_mutada = os.path.join(temporal, "mutado.json")
            with open(ruta_mutada, "w", encoding="utf-8", newline="\n") as f:
                f.write(mutado)
            rc, salida = _rc(ruta_verificador, ruta_mutada)
            self.assertEqual(rc, 1, salida)
            self.assertIn("sha256", salida)

    def test_verificador_detecta_tamano_semantico_resellado(self):
        recibo = leer_recibo(os.path.join(RAIZ, NOMBRE_RECIBO))
        recibo = json.loads(json.dumps(recibo))
        recibo["casos"][0]["resultado"]["testigo_colision"] = [1, 1, 0, 0]
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("resultado" in fallo for fallo in fallos))
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            rc, salida = _rc(
                os.path.join(RAIZ, NOMBRE_VERIFICADOR), ruta_recibo)
            self.assertEqual(rc, 1, salida)
            self.assertIn("testigo_colision", salida)


if __name__ == "__main__":
    unittest.main()
