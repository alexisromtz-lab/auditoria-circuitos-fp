import json
import os
import subprocess
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _cache_recibo import recibo_cacheado  # noqa: E402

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
        recibo = recibo_cacheado()
        self.assertEqual(verificar_recibo(recibo), [])
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertTrue(_sin_float(recibo))
        self.assertEqual(recibo["version"], "2.11.0")
        self.assertEqual(recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v211")

    def test_contenido_de_los_casos(self):
        recibo = recibo_cacheado()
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
        recibo = recibo_cacheado()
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

    def test_secciones_algebra_y_hensel_multivariado(self):
        recibo = recibo_cacheado()
        algebra = {entrada["nombre"]: entrada["resultado"]
                   for entrada in recibo["algebra"]}
        self.assertEqual(set(algebra), {
            "blindado_booleano_p1000003", "is_zero_blindado",
            "is_zero_vulnerable", "aritmetico_cubica", "conica_rotacion"})
        self.assertEqual(algebra["blindado_booleano_p1000003"]["nivel"],
                         "unico_algebraico")
        self.assertEqual(algebra["is_zero_blindado"]["nivel"],
                         "unico_algebraico")
        self.assertEqual(algebra["is_zero_blindado"]["solucion_unica"], [1, 0])
        self.assertEqual(algebra["is_zero_vulnerable"]["nivel"], "colision")
        self.assertEqual(algebra["aritmetico_cubica"]["nivel"],
                         "unico_aritmetico_fp")
        self.assertEqual(algebra["aritmetico_cubica"]["soluciones_fp"], 1)
        self.assertEqual(algebra["conica_rotacion"]["nivel"], "colision")
        self.assertNotEqual(algebra["conica_rotacion"]["testigo_colision"],
                            algebra["conica_rotacion"]["testigo_base"])
        multivariado = recibo["hensel_multivariado"]
        self.assertTrue(multivariado["unico"]["verificado"])
        self.assertEqual(multivariado["unico"]["levantamiento"], [9602, 9602])
        self.assertEqual(multivariado["singular"]["det_mod_p"], 0)
        self.assertEqual(
            multivariado["singular"]["testigos_fantasma"]["cantidad"], 101)

    def test_seccion_nullstellensatz(self):
        from auditoria_fp.nullstellensatz import (deserializar_sistema,
                                                  verificar_identidad)
        recibo = recibo_cacheado()
        seccion = {entrada["nombre"]: entrada
                   for entrada in recibo["nullstellensatz"]}
        self.assertEqual(set(seccion), {
            "unsat_lineal_x0_x1", "unsat_booleano_b2_b",
            "unsat_gcd_x2_menos_1_x_menos_2", "falso_unsat_x2_menos_2",
            "unsat_circuito_publico", "presupuesto_control"})
        for nombre in ("unsat_lineal_x0_x1", "unsat_booleano_b2_b",
                       "unsat_gcd_x2_menos_1_x_menos_2",
                       "unsat_circuito_publico"):
            entrada = seccion[nombre]
            resultado = entrada["resultado"]
            self.assertEqual(resultado["estado"], "insatisfacible_clausura")
            self.assertTrue(resultado["identidad_verificada"])
            generadores = deserializar_sistema(
                entrada["generadores"], entrada["p"])
            cofactores = deserializar_sistema(
                resultado["cofactores"], entrada["p"])
            self.assertTrue(verificar_identidad(
                generadores, cofactores, entrada["p"]))
        negativo = seccion["falso_unsat_x2_menos_2"]["resultado"]
        self.assertEqual(negativo["estado"],
                         "sin_solucion_fp_sin_certificado")
        self.assertIsNone(negativo["cofactores"])
        self.assertEqual(negativo["soluciones_fp"], [])
        control = seccion["presupuesto_control"]["resultado"]
        self.assertEqual(control["estado"], "presupuesto_agotado")
        self.assertIsNone(control["base_reducida"])

    def test_recibo_v1_sigue_siendo_aceptado(self):
        actual = recibo_cacheado()
        v1 = sellar({
            "esquema": "auditoria-circuitos-fp/recibo-v1",
            "version": "0.1.0",
            "p": actual["p"],
            "casos": actual["casos"],
            "hensel": actual["hensel"],
        })
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(v1))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_recibo_v2_sigue_siendo_aceptado(self):
        actual = recibo_cacheado()
        v2 = sellar({
            "esquema": "auditoria-circuitos-fp/recibo-v2",
            "version": "0.2.0",
            "p": actual["p"],
            "casos": actual["casos"],
            "algebra": actual["algebra"],
            "hensel": actual["hensel"],
            "hensel_multivariado": actual["hensel_multivariado"],
        })
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(v2))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_recibo_declara_esquema_v8(self):
        recibo = recibo_cacheado()
        self.assertEqual(recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v211")
        self.assertEqual(recibo["version"], "2.11.0")
        self.assertIn("implicacion", recibo)
        self.assertIn("obstruccion_p_adica", recibo)
        self.assertIn("circuitos_binarios", recibo)
        self.assertIn("stickelberger", recibo)
        self.assertIn("eliminacion", recibo)
        self.assertIn("jacobson", recibo)
        self.assertIn("equivalencia", recibo)
        self.assertIn("saturacion", recibo)
        self.assertIn("hilbert", recibo)
        nombres = {e["nombre"] for e in recibo["circuitos_binarios"]}
        self.assertEqual(nombres, {
            "num2bits3_vulnerable_bn254",
            "num2bits3_blindado_bn254",
            "less_than3_vulnerable_bn254",
            "less_than3_blindado_bn254"})
        for entrada in recibo["circuitos_binarios"]:
            self.assertIn("wtns_hex", entrada)
            self.assertIn("cociente", entrada)

    def test_secciones_implicacion_y_obstruccion(self):
        recibo = recibo_cacheado()
        implicacion = {entrada["nombre"]: entrada["resultado"]
                       for entrada in recibo["implicacion"]}
        self.assertEqual(set(implicacion), {
            "implicado_ideal_x2_yx", "implicado_radical_x2_yx",
            "no_implicado_x_menos_1", "presupuesto_implicacion"})
        self.assertEqual(implicacion["implicado_ideal_x2_yx"]["estado"],
                         "implicado_ideal")
        self.assertEqual(implicacion["implicado_radical_x2_yx"]["estado"],
                         "implicado_radical")
        self.assertEqual(implicacion["no_implicado_x_menos_1"]["estado"],
                         "no_implicado")
        self.assertEqual(implicacion["presupuesto_implicacion"]["estado"],
                         "presupuesto_agotado")
        obstruccion = {entrada["nombre"]: entrada["resultado"]
                       for entrada in recibo["obstruccion_p_adica"]}
        self.assertEqual(set(obstruccion), {
            "obstruccion_lineal_p2", "ramificacion_residuo",
            "ramificacion_no_residuo", "ramificacion_cero", "cuspide_p3"})
        self.assertEqual(obstruccion["obstruccion_lineal_p2"]["nivel_p2"]
                         ["estado"], "obstruccion_lineal_p2")
        self.assertEqual(obstruccion["ramificacion_residuo"]["nivel_p3"]
                         ["cantidad_ramas"], 2)
        self.assertEqual(obstruccion["ramificacion_no_residuo"]["nivel_p3"]
                         ["cantidad_ramas"], 0)
        self.assertEqual(obstruccion["ramificacion_cero"]["nivel_p3"]
                         ["cantidad_ramas"], 1)

    def test_recibo_v3_sigue_siendo_aceptado(self):
        actual = recibo_cacheado()
        v3 = sellar({
            "esquema": "auditoria-circuitos-fp/recibo-v3",
            "version": "0.3.0",
            "p": actual["p"],
            "casos": actual["casos"],
            "algebra": actual["algebra"],
            "nullstellensatz": actual["nullstellensatz"],
            "hensel": actual["hensel"],
            "hensel_multivariado": actual["hensel_multivariado"],
        })
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(v3))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_recibo_v4_sigue_siendo_aceptado(self):
        actual = recibo_cacheado()
        v4 = sellar({
            "esquema": "auditoria-circuitos-fp/recibo-v4",
            "version": "0.4.0",
            "p": actual["p"],
            "casos": actual["casos"],
            "algebra": actual["algebra"],
            "nullstellensatz": actual["nullstellensatz"],
            "hensel": actual["hensel"],
            "hensel_multivariado": actual["hensel_multivariado"],
            "implicacion": actual["implicacion"],
            "obstruccion_p_adica": actual["obstruccion_p_adica"],
        })
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(v4))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_recibo_v5_sigue_siendo_aceptado(self):
        actual = recibo_cacheado()
        v5 = sellar({
            "esquema": "auditoria-circuitos-fp/recibo-v5",
            "version": "0.5.0",
            "p": actual["p"],
            "casos": actual["casos"],
            "algebra": actual["algebra"],
            "nullstellensatz": actual["nullstellensatz"],
            "hensel": actual["hensel"],
            "hensel_multivariado": actual["hensel_multivariado"],
            "implicacion": actual["implicacion"],
            "obstruccion_p_adica": actual["obstruccion_p_adica"],
            "circuitos_binarios": [
                entrada for entrada in actual["circuitos_binarios"]
                if entrada["nombre"].startswith("num2bits3_")],
        })
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(v5))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_recibo_v6_sigue_siendo_aceptado(self):
        actual = recibo_cacheado()
        v6 = sellar({
            "esquema": "auditoria-circuitos-fp/recibo-v6",
            "version": "0.6.0",
            "p": actual["p"],
            "casos": actual["casos"],
            "algebra": actual["algebra"],
            "nullstellensatz": actual["nullstellensatz"],
            "hensel": actual["hensel"],
            "hensel_multivariado": actual["hensel_multivariado"],
            "implicacion": actual["implicacion"],
            "obstruccion_p_adica": actual["obstruccion_p_adica"],
            "circuitos_binarios": actual["circuitos_binarios"],
        })
        self.assertNotIn("stickelberger", v6)
        self.assertNotIn("eliminacion", v6)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(v6))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_mutacion_wtns_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        entrada = recibo["circuitos_binarios"][0]
        original = entrada["wtns_hex"]
        indice = len(original) // 2
        sustituto = "0" if original[indice] != "0" else "1"
        entrada["wtns_hex"] = (
            original[:indice] + sustituto + original[indice + 1:])
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("circuitos_binarios" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_mutacion_r1cs_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        entrada = recibo["circuitos_binarios"][0]
        original = entrada["r1cs_hex"]
        indice = len(original) // 2
        sustituto = "0" if original[indice] != "0" else "1"
        entrada["r1cs_hex"] = (
            original[:indice] + sustituto + original[indice + 1:])
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("circuitos_binarios" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_mutacion_cociente_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        entrada = recibo["circuitos_binarios"][1]
        entrada["cociente"]["chequeos"][0]["certificado"]["dimension"] = 7
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("circuitos_binarios" in fallo for fallo in fallos),
                        fallos)

    def test_mutacion_colision_modular_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        entrada = next(e for e in recibo["circuitos_binarios"]
                       if e["nombre"] == "less_than3_vulnerable_bn254")
        entrada["colision_modular"]["declaracion_b"]["publico"][1] = 0
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("circuitos_binarios" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_mutacion_implicacion_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        entrada = next(e for e in recibo["implicacion"]
                       if e["nombre"] == "implicado_ideal_x2_yx")
        entrada["resultado"]["cofactores"][0] = []
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("implicacion" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)
            self.assertIn("implicacion", salida)
            self.assertIn("combinacion", salida)

    def test_mutacion_obstruccion_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        entrada = next(e for e in recibo["obstruccion_p_adica"]
                       if e["nombre"] == "ramificacion_residuo")
        rama = entrada["resultado"]["nivel_p3"]["ramas"][0]
        rama["w"][0] = (rama["w"][0] + 1) % (entrada["p"] ** 3)
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("obstruccion" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)
            self.assertIn("obstruccion", salida)
            self.assertIn("w no deriva", salida)

    def test_mutacion_nullstellensatz_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        entrada = next(e for e in recibo["nullstellensatz"]
                       if e["nombre"] == "unsat_lineal_x0_x1")
        entrada["resultado"]["cofactores"][0] = []
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("nullstellensatz" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)
            self.assertIn("nullstellensatz", salida)
            self.assertIn("identidad", salida)

    def test_mutacion_algebraica_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        recibo["algebra"][0]["resultado"]["solucion_unica"] = [0, 0]
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("algebra" in fallo for fallo in fallos), fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)
            self.assertIn("algebra", salida)


    def test_mutacion_r1cs_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        entrada = next(e for e in recibo["circuitos_binarios"]
                       if e["nombre"] == "num2bits3_vulnerable_bn254")
        bruto = bytearray(bytes.fromhex(entrada["r1cs_hex"]))
        bruto[-1] ^= 1
        entrada["r1cs_hex"] = bytes(bruto).hex()
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("circuitos_binarios" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)
            self.assertIn("sha256 del .r1cs", salida)

    def test_mutacion_testigo_binario_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        entrada = next(e for e in recibo["circuitos_binarios"]
                       if e["nombre"] == "num2bits3_vulnerable_bn254")
        entrada["auditoria"]["testigo_b"][2] = 2
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("circuitos_binarios" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)
            self.assertIn("testigo_b no satisface", salida)


    def test_recibo_v7_es_aceptado_por_el_verificador_autonomo(self):
        recibo = recibo_cacheado()
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)

    def test_mutacion_stickelberger_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        benigno = next(e for e in recibo["stickelberger"]
                       if e["nombre"] == "maleabilidad_benigna_bn254")
        benigno["resultado"]["salida_escalar"]["constante"] = 1
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("stickelberger" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)
            self.assertIn("stickelberger", salida)

    def test_mutacion_eliminacion_resellada_es_detectada(self):
        recibo = json.loads(json.dumps(recibo_cacheado()))
        compuesto = next(e for e in recibo["eliminacion"]
                         if e["nombre"] == "less_than3_compuesto_blindado_bn254")
        compuesto["tabla_salida"][0][2] = 1 - compuesto["tabla_salida"][0][2]
        recibo = sellar(recibo)
        fallos = verificar_recibo(recibo)
        self.assertTrue(any("eliminacion" in fallo for fallo in fallos),
                        fallos)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _rc(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)
            self.assertIn("eliminacion", salida)


if __name__ == "__main__":
    unittest.main()
