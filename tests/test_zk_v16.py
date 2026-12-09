"""Pruebas de H_ZK_31 (energia, trifasico y colapso) y H_ZK_32 (R1CS).

Cubren la identidad de Tellegen-Joule, la dicotomia entre la red sellada
(solucion unica, potencia determinada) y la red sin disipacion (dimension
de Krull 1, energia fantasma), la simetria ``Z/3Z`` de corrientes
equilibradas, el colapso de tension con multiplicidad de Samuel 2 y
ramificacion vertical, la micro-red de energia en ``.r1cs`` binario con
forja de potencia, las rutas de linea de comandos y la verificacion
independiente del recibo ``recibo-v217``.
"""

import copy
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

from auditoria_fp import __version__  # noqa: E402
from auditoria_fp.casos import (P_BN254, energia_r1cs_bn254,  # noqa: E402
                                energia_red_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_ENERGIA_R1CS, NOMBRES_ENERGIA_RED, construir_energia_r1cs,
    construir_energia_red)
from auditoria_fp.energia_red import (  # noqa: E402
    PRIMO_BN254, auditar_conservacion_energia_red, certificar_simetria_trifasica,
    construir_red_trifasica)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, FormatoWtnsInvalido, auditar_energia_r1cs,
    construir_microred_r1cs_bn254, parsear_r1cs, parsear_sym, parsear_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, sha256_canonico, verificar_recibo)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(v) for v in obj.values())
    if isinstance(obj, list):
        return all(_sin_float(v) for v in obj)
    return True


def _ejecutar(ruta_verificador, ruta_recibo):
    proceso = subprocess.run(
        [sys.executable, "-B", ruta_verificador, ruta_recibo],
        capture_output=True, text=True)
    return proceso.returncode, proceso.stdout + proceso.stderr


def _ejecutar_cli(argumentos, directorio):
    proceso = subprocess.run(
        [sys.executable, "-B", os.path.join(RAIZ, "auditoria_fp.py")]
        + argumentos,
        capture_output=True, text=True, cwd=directorio)
    return proceso.returncode, proceso.stdout + proceso.stderr


def _escribir_modulo(directorio, prefijo, modulo):
    rutas = {}
    for extension, contenido in (
            ("r1cs", bytes.fromhex(modulo["r1cs_hex"])),
            ("sym", modulo["sym"].encode("utf-8")),
            ("wtns", bytes.fromhex(modulo["wtns_hex"]))):
        ruta = os.path.join(directorio, "%s.%s" % (prefijo, extension))
        with open(ruta, "wb") as f:
            f.write(contenido)
        rutas[extension] = ruta
    return rutas


class TestEnergiaRed(unittest.TestCase):
    """Tellegen-Joule, dicotomia de conservacion y colapso sobre BN254."""

    @classmethod
    def setUpClass(cls):
        cls.resultado = auditar_conservacion_energia_red()
        cls.sellado = cls.resultado["conservacion"]["sellado"]
        cls.sin_disipacion = cls.resultado["conservacion"]["sin_disipacion"]

    def test_metodo_y_primo(self):
        self.assertEqual(self.resultado["metodo"],
                         "tellegen_joule_trifasico_y_colapso_tension")
        self.assertEqual(self.resultado["p"], P)
        self.assertEqual(PRIMO_BN254, P)

    def test_red_trifasica_tres_nudos(self):
        red = self.resultado["red"]
        self.assertEqual(red["nudos"], 3)
        self.assertEqual(red["aristas"], 3)
        self.assertEqual(red["resistencias"], [1, 1, 1])
        self.assertEqual(red["inyecciones"], [3, P - 1, P - 2])

    def test_inyecciones_suman_cero(self):
        self.assertEqual(sum(self.resultado["red"]["inyecciones"]) % P, 0)

    def test_sellado_cero_dimensional(self):
        self.assertEqual(self.sellado["dimension_krull"], 0)
        self.assertTrue(self.sellado["cero_dim"])

    def test_sellado_multiplicidad_uno(self):
        self.assertEqual(self.sellado["multiplicidad"], 1)
        self.assertEqual(self.sellado["dimension_cociente"], 1)

    def test_tellegen_identico(self):
        self.assertTrue(self.sellado["tellegen_identico"])
        self.assertTrue(self.sin_disipacion["tellegen_identico"])

    def test_residuo_tellegen_nulo(self):
        self.assertEqual(self.sellado["residuo_tellegen"], [])
        self.assertEqual(self.sin_disipacion["residuo_tellegen"], [])

    def test_testigo_fisico_satisface_ohm(self):
        V = self.sellado["tensiones"]
        I = self.sellado["corrientes"]
        R = [1, 1, 1]
        for arista, (u, v) in enumerate([(0, 1), (1, 2), (2, 0)]):
            self.assertEqual((V[u] - V[v] - R[arista] * I[arista]) % P, 0)

    def test_testigo_fisico_satisface_kcl(self):
        I = self.sellado["corrientes"]
        self.assertEqual((I[0] - I[2] - 3) % P, 0)
        self.assertEqual((I[1] - I[0] + 1) % P, 0)
        self.assertEqual((I[2] - I[1] + 2) % P, 0)

    def test_testigo_fisico_satisface_gauge(self):
        self.assertEqual(sum(self.sellado["tensiones"]) % P, 0)

    def test_joule_cierra(self):
        I = self.sellado["corrientes"]
        disipada = sum(x * x for x in I) % P
        self.assertEqual(self.sellado["potencia_disipada"], disipada)

    def test_tellegen_inyectada_igual_disipada(self):
        V = self.sellado["tensiones"]
        I = self.sellado["corrientes"]
        J = [3, -1, -2]
        inyectada = sum(V[i] * J[i] for i in range(3)) % P
        disipada = sum(x * x for x in I) % P
        self.assertEqual(inyectada, disipada)

    def test_potencia_canonica_catorce_tercios(self):
        esperado = 14 * pow(3, P - 2, P) % P
        self.assertEqual(self.sellado["potencia_disipada"], esperado)

    def test_solucion_unica_cero(self):
        # La forma de la solucion sellada es V=(1,-1/3,-2/3),
        # I=(4/3,1/3,-5/3).
        inv3 = pow(3, P - 2, P)
        V = [1, (-inv3) % P, (-2 * inv3) % P]
        I = [(4 * inv3) % P, inv3, (-5 * inv3) % P]
        self.assertEqual(self.sellado["tensiones"], V)
        self.assertEqual(self.sellado["corrientes"], I)

    def test_sin_disipacion_dimension_uno(self):
        self.assertEqual(self.sin_disipacion["dimension_krull"], 1)
        self.assertFalse(self.sin_disipacion["cero_dim"])

    def test_sin_disipacion_energia_libre(self):
        self.assertFalse(self.sin_disipacion["energia_determinada"])
        self.assertFalse(self.sin_disipacion["conservacion_forzada"])

    def test_energia_fantasma_no_nula(self):
        self.assertEqual(self.sin_disipacion["energia_fantasma"], 1)
        self.assertEqual(self.sin_disipacion["numero_testigos_fantasma"], 1)

    def test_fantasma_conserva_estado_fisico(self):
        fisico = self.sellado["testigo_fisico"]
        fantasma = self.sin_disipacion["testigo_fantasma"]
        self.assertEqual(fantasma[:6], fisico[:6])
        self.assertEqual((fantasma[6] - fisico[6]) % P, 1)

    def test_fantasma_satisface_red_sin_disipacion(self):
        red = construir_red_trifasica()
        fantasma = self.sin_disipacion["testigo_fantasma"]
        for f in red["sin_disipacion"]:
            total = 0
            for monomio, coeficiente in f.items():
                termino = coeficiente
                for exponente, valor in zip(monomio, fantasma):
                    if exponente:
                        termino = (termino
                                   * pow(valor % P, exponente, P)) % P
                total = (total + termino) % P
            self.assertEqual(total, 0)

    def test_omega_es_raiz_cubica_primitiva(self):
        trifasico = self.resultado["trifasico"]
        omega = trifasico["omega"]
        self.assertEqual(pow(omega, 3, P), 1)
        self.assertNotEqual(omega % P, 1)
        self.assertEqual((omega * omega + omega + 1) % P, 0)

    def test_corrientes_trifasicas_suman_cero(self):
        self.assertEqual(self.resultado["trifasico"]["suma_corrientes"], 0)

    def test_cuadrados_trifasicos_suman_cero(self):
        self.assertEqual(
            self.resultado["trifasico"]["suma_cuadrados_fase"], 0)

    def test_rotacion_trifasica_ordena_fases(self):
        self.assertTrue(self.resultado["trifasico"]["rotacion_ordena"])

    def test_rotacion_trifasica_orden_tres(self):
        self.assertTrue(
            self.resultado["trifasico"]["rotacion_orden_tres"])
        self.assertTrue(self.resultado["trifasico"]["simetria_z3"])

    def test_potencias_de_fase_se_rotan(self):
        trifasico = self.resultado["trifasico"]
        potencias = trifasico["potencias_fase"]
        omega = trifasico["omega"]
        self.assertEqual(potencias[1] % P, omega * omega * potencias[0] % P)
        self.assertEqual(potencias[2] % P, omega * potencias[0] % P)
        self.assertEqual(sum(potencias) % P, 0)

    def test_colapso_normal_dos_raices_etale(self):
        colapso = {caso["nombre"]: caso
                   for caso in self.resultado["colapso"]}
        normal = colapso["colapso_tension_normal_bn254"]
        self.assertEqual(normal["discriminante"], 1)
        self.assertEqual([raiz["raiz"] for raiz in normal["raices"]], [2, 3])
        self.assertTrue(all(raiz["etale"] for raiz in normal["raices"]))
        self.assertTrue(all(
            raiz["multiplicidad_samuel"] == 1 for raiz in normal["raices"]))

    def test_colapso_normal_familia_lisa(self):
        colapso = {caso["nombre"]: caso
                   for caso in self.resultado["colapso"]}
        normal = colapso["colapso_tension_normal_bn254"]
        for raiz in normal["raices"]:
            self.assertEqual(raiz["familia"]["clasificacion"],
                             "liso_reducido")
            self.assertEqual(
                raiz["familia"]["dimension_nucleo_diferencial"], 0)

    def test_colapso_critico_discriminante_nulo(self):
        colapso = {caso["nombre"]: caso
                   for caso in self.resultado["colapso"]}
        critico = colapso["colapso_tension_critico_bn254"]
        self.assertEqual(critico["discriminante"], 0)
        self.assertEqual(critico["raices"][0]["raiz"], 2)

    def test_colapso_critico_multiplicidad_dos(self):
        colapso = {caso["nombre"]: caso
                   for caso in self.resultado["colapso"]}
        critico = colapso["colapso_tension_critico_bn254"]
        self.assertEqual(
            critico["raices"][0]["multiplicidad_samuel"], 2)

    def test_colapso_critico_ramificado_vertical(self):
        colapso = {caso["nombre"]: caso
                   for caso in self.resultado["colapso"]}
        critico = colapso["colapso_tension_critico_bn254"]
        raiz = critico["raices"][0]
        self.assertTrue(raiz["ramificado_vertical"])
        self.assertFalse(raiz["etale"])
        self.assertEqual(
            raiz["familia"]["dimension_nucleo_diferencial"], 1)

    def test_raiz_critica_es_v_src_medio(self):
        colapso = {caso["nombre"]: caso
                   for caso in self.resultado["colapso"]}
        critico = colapso["colapso_tension_critico_bn254"]
        self.assertEqual(
            (2 * critico["raices"][0]["raiz"]) % P,
            critico["v_src"] % P)

    def test_validaciones_de_entrada(self):
        with self.assertRaises(ValueError):
            auditar_conservacion_energia_red(1)
        with self.assertRaises(ValueError):
            construir_red_trifasica(P, (1, 1), (3, -1, -2))
        with self.assertRaises(ValueError):
            construir_red_trifasica(P, (1, 0, 1), (3, -1, -2))
        with self.assertRaises(ValueError):
            certificar_simetria_trifasica(P, 0)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.resultado))


class TestEnergiaR1CS(unittest.TestCase):
    """Micro-red de energia en ``.r1cs`` binario: sellada y vulnerable."""

    @classmethod
    def setUpClass(cls):
        cls.modulos = {
            True: construir_microred_r1cs_bn254(True),
            False: construir_microred_r1cs_bn254(False),
        }
        cls.resultados = {}
        for blindada, modulo in cls.modulos.items():
            cls.resultados[blindada] = auditar_energia_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))

    def _auditar(self, blindada, **cambios):
        modulo = self.modulos[blindada]
        datos = {
            "r1cs": bytes.fromhex(modulo["r1cs_hex"]),
            "sym": modulo["sym"].encode("utf-8"),
            "wtns": bytes.fromhex(modulo["wtns_hex"]),
        }
        datos.update(cambios)
        return auditar_energia_r1cs(datos["r1cs"], datos["sym"],
                                    datos["wtns"])

    def test_metodo(self):
        self.assertEqual(self.resultados[True]["metodo"],
                         "auditoria_energia_microred_r1cs_tellegen_joule")

    def test_ocho_cables(self):
        for blindada in (True, False):
            self.assertEqual(self.resultados[blindada]["n_wires"], 8)

    def test_nombres_de_cables(self):
        self.assertEqual(
            self.resultados[True]["nombres"],
            ["one", "P_load", "V_src", "V", "I", "I_sq", "P_loss",
             "P_true"])

    def test_testigo_fisico_conserva(self):
        for blindada in (True, False):
            self.assertTrue(
                self.resultados[blindada]["energia_original_valida"])

    def test_residuos_nulos(self):
        for blindada in (True, False):
            residuos = self.resultados[blindada]["residuos"]
            for clave in ("joule", "entrega", "medida", "balance"):
                self.assertEqual(residuos[clave], 0)

    def test_sellada_unica(self):
        resultado = self.resultados[True]
        self.assertEqual(resultado["clasificacion"], "seguro_unico")
        self.assertEqual(resultado["rc"], 0)
        self.assertEqual(resultado["valores_salida"], [6])
        self.assertEqual(resultado["num_testigos_forjados"], 0)

    def test_sellada_sin_forja(self):
        resultado = self.resultados[True]
        self.assertIsNone(resultado["testigo_forjado"])
        self.assertFalse(resultado["energia_fantasma"])
        self.assertTrue(resultado["conservacion_energetica"])

    def test_sellada_n_constraints(self):
        self.assertEqual(self.resultados[True]["n_constraints"], 6)

    def test_vulnerable_forjable(self):
        resultado = self.resultados[False]
        self.assertEqual(resultado["clasificacion"],
                         "vulnerable_forjable")
        self.assertEqual(resultado["rc"], 2)
        self.assertEqual(resultado["valores_salida"], [0, 6])
        self.assertFalse(resultado["conservacion_energetica"])

    def test_vulnerable_n_constraints(self):
        self.assertEqual(self.resultados[False]["n_constraints"], 5)

    def test_forja_satisface_r1cs(self):
        resultado = self.resultados[False]
        self.assertTrue(resultado["forjado_satisface_r1cs"])
        self.assertTrue(resultado["forjado_reparsea"])

    def test_forja_pone_carga_a_cero(self):
        forjado = self.resultados[False]["testigo_forjado"]
        self.assertIsInstance(forjado, list)
        self.assertEqual(forjado[1], 0)

    def test_forja_conserva_entradas_publicas(self):
        testigo = self.resultados[False]["witness_original"]
        forjado = self.resultados[False]["testigo_forjado"]
        for cable in self.resultados[False]["variables_publicas"]:
            self.assertEqual(forjado[cable], testigo[cable])

    def test_forja_cambia_la_salida(self):
        testigo = self.resultados[False]["witness_original"]
        forjado = self.resultados[False]["testigo_forjado"]
        self.assertNotEqual(forjado[1], testigo[1])

    def test_balance_fantasma_seis(self):
        self.assertEqual(self.resultados[False]["balance_fantasma"], 6)
        self.assertTrue(self.resultados[False]["energia_fantasma"])

    def test_serializacion_reparsea(self):
        for modulo in self.modulos.values():
            binario = parsear_r1cs(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = parsear_sym(modulo["sym"])
            wtns = parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
            self.assertEqual(binario["n_wires"], 8)
            self.assertEqual(wtns["witness"], modulo["testigo"])
            self.assertEqual(len(simbolos), 8)

    def test_mutacion_de_magic_rechazada(self):
        modulo = self.modulos[True]
        datos = bytearray(bytes.fromhex(modulo["r1cs_hex"]))
        datos[0] ^= 1
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_energia_r1cs(bytes(datos),
                                 modulo["sym"].encode("utf-8"),
                                 bytes.fromhex(modulo["wtns_hex"]))

    def test_mutacion_de_testigo_rechazada(self):
        modulo = self.modulos[True]
        datos = bytearray(bytes.fromhex(modulo["wtns_hex"]))
        datos[-1] ^= 1
        with self.assertRaises(FormatoWtnsInvalido):
            auditar_energia_r1cs(bytes.fromhex(modulo["r1cs_hex"]),
                                 modulo["sym"].encode("utf-8"), bytes(datos))

    def test_sym_sin_nombre_rechazado(self):
        modulo = self.modulos[True]
        lineas = [linea for linea in modulo["sym"].splitlines()
                  if not linea.endswith(",P_load")]
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_energia_r1cs(bytes.fromhex(modulo["r1cs_hex"]),
                                 "\n".join(lineas).encode("utf-8"),
                                 bytes.fromhex(modulo["wtns_hex"]))

    def test_sym_ausente_rechazado(self):
        modulo = self.modulos[True]
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_energia_r1cs(bytes.fromhex(modulo["r1cs_hex"]), None,
                                 bytes.fromhex(modulo["wtns_hex"]))

    def test_sin_float(self):
        for resultado in self.resultados.values():
            self.assertTrue(_sin_float(resultado))

    def test_construir_energia_r1cs(self):
        entradas = construir_energia_r1cs()
        self.assertEqual({e["nombre"] for e in entradas},
                         NOMBRES_ENERGIA_R1CS)
        self.assertTrue(all(e["verificado"] is True for e in entradas))
        self.assertEqual(
            [e["resultado"]["clasificacion"] for e in entradas],
            ["seguro_unico", "vulnerable_forjable"])

    def test_construir_energia_red(self):
        resultado = construir_energia_red()
        self.assertTrue(resultado["verificado"])
        self.assertEqual(
            {caso["nombre"] for caso in resultado["colapso"]},
            NOMBRES_ENERGIA_RED)

    def test_fixtures_de_casos(self):
        red = energia_red_bn254()
        self.assertEqual(red["resistencias"], [1, 1, 1])
        self.assertEqual(red["inyecciones"], [3, -1, -2])
        micro = energia_r1cs_bn254()
        self.assertEqual([e["clasificacion_esperada"] for e in micro],
                         ["seguro_unico", "vulnerable_forjable"])


class TestCLIEnergiaR1CS(unittest.TestCase):
    """Ruta ``--auditar-energia-r1cs`` de la linea de comandos."""

    def _escribir(self, temporal, blindada):
        modulo = construir_microred_r1cs_bn254(blindada)
        return _escribir_modulo(temporal, "micro", modulo)

    def test_sellada_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, True)
            rc, salida = _ejecutar_cli([
                "--auditar-energia-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)
            self.assertIn("seguro_unico", salida)

    def test_vulnerable_rc2(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, False)
            rc, salida = _ejecutar_cli([
                "--auditar-energia-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 2, salida)
            self.assertIn("vulnerable_forjable", salida)
            self.assertIn("forja", salida)

    def test_json_estructura(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, False)
            rc, salida = _ejecutar_cli([
                "--auditar-energia-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"],
                "--json"], temporal)
            self.assertEqual(rc, 2, salida)
            datos = json.loads(salida)
            self.assertEqual(datos["clasificacion"],
                             "vulnerable_forjable")
            self.assertEqual(datos["rc"], 2)
            self.assertEqual(datos["balance_fantasma"], 6)
            self.assertEqual(datos["testigo_forjado"][1], 0)

    def test_r1cs_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, True)
            with open(rutas["r1cs"], "rb") as f:
                datos = bytearray(f.read())
            datos[0] ^= 1
            with open(rutas["r1cs"], "wb") as f:
                f.write(bytes(datos))
            rc, salida = _ejecutar_cli([
                "--auditar-energia-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_wtns_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, True)
            with open(rutas["wtns"], "rb") as f:
                datos = bytearray(f.read())
            datos[-1] ^= 1
            with open(rutas["wtns"], "wb") as f:
                f.write(bytes(datos))
            rc, salida = _ejecutar_cli([
                "--auditar-energia-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)


class TestReciboV16(unittest.TestCase):
    """Recibo ``recibo-v217``, compatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.17.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.17.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v217")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_secciones_nuevas_presentes(self):
        self.assertIn("energia_red", self.recibo)
        self.assertIn("energia_r1cs", self.recibo)
        self.assertEqual(
            {e["nombre"] for e in self.recibo["energia_r1cs"]},
            NOMBRES_ENERGIA_R1CS)

    def test_energia_red_coincide_con_construccion(self):
        self.assertEqual(self.recibo["energia_red"],
                         construir_energia_red())

    def test_energia_r1cs_coincide_con_construccion(self):
        self.assertEqual(self.recibo["energia_r1cs"],
                         construir_energia_r1cs())

    def test_emision_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

    def test_verificador_autonomo_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(self.recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)

    def test_verificador_autonomo_rechaza_mutacion(self):
        with tempfile.TemporaryDirectory() as temporal:
            texto = json_canonico(self.recibo)
            marca = '"sha256": "'
            posicion = texto.find(marca) + len(marca)
            sustituto = "0" if texto[posicion] != "0" else "1"
            mutado = texto[:posicion] + sustituto + texto[posicion + 1:]
            ruta_recibo = os.path.join(temporal, "mutado.json")
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(mutado)
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_texto_verificador_define_v16(self):
        self.assertIn("def v16_verificar_energia_red",
                      TEXTO_VERIFICADOR_CIRCUITO)
        self.assertIn("def v16_verificar_energia_r1cs",
                      TEXTO_VERIFICADOR_CIRCUITO)
        compile(TEXTO_VERIFICADOR_CIRCUITO, "verificador.py", "exec")

    def test_verificador_rechaza_energia_red_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["energia_red"]["conservacion"]["sellado"][
            "dimension_krull"] = 3
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_microred_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["energia_r1cs"][1]["resultado"]["balance_fantasma"] = 0
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_energia_fantasma_nula(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["energia_red"]["conservacion"]["sin_disipacion"][
            "energia_fantasma"] = 0
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_conjunto_incompleto(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["energia_r1cs"] = alterado["energia_r1cs"][:-1]
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_recibo_v15_compatible(self):
        anterior = copy.deepcopy(self.recibo)
        for seccion in ("energia_red", "energia_r1cs"):
            del anterior[seccion]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v15"
        anterior["version"] = "1.5.0"
        anterior = sellar(anterior)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(anterior))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_recibo_no_admite_version_mezclada(self):
        mezcla = copy.deepcopy(self.recibo)
        mezcla["esquema"] = "auditoria-circuitos-fp/recibo-v15"
        mezcla = sellar(mezcla)
        self.assertNotEqual(verificar_recibo(mezcla), [])


if __name__ == "__main__":
    unittest.main()
