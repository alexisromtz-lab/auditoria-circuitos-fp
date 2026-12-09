"""Pruebas de H_ZK_37 (Symanzik-Kirchhoff, Whitney y Schur) y H_ZK_38.

Cubren la factorizacion exacta ``T_G = det(L_II) * g_eff`` sobre ``Q`` y
``F_p``, la dualidad plana de Whitney sobre ``K4`` y sobre el prisma/Y3,
el criterio ``dim(ker B cap im B^T) = n - rango(L) - 1``, la resonancia de
Schur en BN254 y en ``p = 2``, y la auditoria binaria de la red K4 tanto
sellada (Bezout, fibra etale) como resonante (familia fantasma invisible),
incluidas las rutas de linea de comandos y la verificacion independiente
del recibo ``recibo-v215``.
"""

import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _cache_recibo import recibo_cacheado  # noqa: E402

from auditoria_fp import __version__  # noqa: E402
from auditoria_fp.casos import (P_BN254,  # noqa: E402
                                simanzik_whitney_r1cs_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    construir_condensacion_simanzik_whitney)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, auditar_simanzik_whitney_r1cs,
    construir_simanzik_whitney_r1cs_bn254, parsear_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, sha256_canonico, verificar_recibo)
from auditoria_fp.simanzik_whitney import (  # noqa: E402
    ARISTAS_K4, ARISTAS_PRISMA, ROTACION_K4, ROTACION_PRISMA,
    auditar_simanzik_whitney)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
NOMBRES = ("simanzik_whitney_sellada_bn254",
           "simanzik_whitney_resonante_bn254")
CABLES = ["one", "det", "V0", "V1", "V2", "V3",
          "g01", "g02", "g03", "g12", "g13", "g23",
          "I01", "I02", "I03", "I12", "I13", "I23", "sq23", "invd"]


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


def _auditar(modulo):
    return auditar_simanzik_whitney_r1cs(
        bytes.fromhex(modulo["r1cs_hex"]),
        modulo["sym"].encode("utf-8"),
        bytes.fromhex(modulo["wtns_hex"]))


class TestSimanzikWhitneyTeoria(unittest.TestCase):
    """H_ZK_37: factorizacion, dualidad plana y resonancia de Schur."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_simanzik_whitney()

    def test_metodo_y_primo(self):
        self.assertEqual(self.teoria["metodo"],
                         "simanzik_kirchhoff_whitney_schur")
        self.assertEqual(self.teoria["p"], P)
        self.assertIs(self.teoria["verificado"], True)

    def test_arboles_k4_dieciseis(self):
        arboles = self.teoria["arboles_k4"]
        self.assertEqual(arboles["numero"], 16)
        self.assertEqual(len(arboles["lista"]), 16)
        self.assertEqual(arboles["tau"], [16, 1])
        for subconjunto in arboles["lista"]:
            self.assertEqual(len(subconjunto), 3)
            self.assertEqual(subconjunto, sorted(subconjunto))

    def test_factorizacion_canonica(self):
        factorizacion = self.teoria["factorizacion"]
        self.assertEqual(factorizacion["T_G"], [16, 1])
        self.assertEqual(factorizacion["det_L_II"], [8, 1])
        self.assertEqual(factorizacion["g_efectiva"], [2, 1])
        self.assertEqual(factorizacion["schur"],
                         [[[2, 1], [-2, 1]], [[-2, 1], [2, 1]]])
        self.assertIs(factorizacion["identidad"], True)
        self.assertEqual(factorizacion["numero_arboles"], 16)

    def test_factorizacion_general(self):
        general = self.teoria["factorizacion_general"]
        self.assertEqual(general["T_G"], [556, 1])
        self.assertEqual(general["det_L_II"], [132, 1])
        self.assertEqual(general["g_efectiva"], [139, 33])
        self.assertIs(general["identidad"], True)
        self.assertEqual(general["modulo_p"]["producto"],
                         general["modulo_p"]["T_G"])

    def test_factorizacion_modular_cierra(self):
        for clave in ("factorizacion", "factorizacion_general"):
            bloque = self.teoria[clave]["modulo_p"]
            self.assertEqual(bloque["p"], P)
            self.assertIs(bloque["identidad"], True)
            self.assertEqual(bloque["producto"], bloque["T_G"])

    def test_dualidad_k4(self):
        dual = self.teoria["dualidad_k4"]
        self.assertEqual(dual["dual_nodos"], 4)
        self.assertEqual(dual["dual_aristas"], 6)
        self.assertEqual(dual["dual_grados"], [3, 3, 3, 3])
        self.assertIs(dual["dual_tiene_triangulo"], True)
        self.assertIs(dual["dual_simple"], True)
        self.assertIs(dual["identidad"], True)
        self.assertIs(dual["identidad_mod_p"], True)

    def test_dualidad_prisma_es_k5_menos_arista(self):
        dual = self.teoria["dualidad_prisma"]
        self.assertEqual(dual["dual_nodos"], 5)
        self.assertEqual(dual["dual_aristas"], 9)
        self.assertEqual(dual["dual_grados"], [3, 3, 4, 4, 4])
        self.assertIs(dual["dual_simple"], True)
        self.assertIs(dual["identidad"], True)
        self.assertIs(dual["identidad_mod_p"], True)

    def test_doble_dual_prisma(self):
        doble = self.teoria["doble_dual_prisma"]
        self.assertEqual(doble["nodos"], 6)
        self.assertEqual(doble["aristas"], 9)
        self.assertEqual(doble["grados"], [3, 3, 3, 3, 3, 3])
        self.assertIs(doble["simple"], True)
        self.assertIs(doble["tiene_triangulo"], True)
        self.assertIs(doble["es_prisma"], True)

    def test_regularidad_bn254(self):
        regular = self.teoria["regularidad"]["bn254"]
        self.assertEqual(regular["p"], P)
        self.assertEqual(regular["rango_laplaciano"], 3)
        self.assertEqual(regular["dimension_interseccion"], 0)
        self.assertEqual(regular["tau_mod_p"], 16)
        self.assertIs(regular["regular"], True)
        self.assertIs(regular["criterio"], True)

    def test_regularidad_p_dos_resuena(self):
        regular = self.teoria["regularidad"]["p_dos"]
        self.assertEqual(regular["p"], 2)
        self.assertEqual(regular["tau_mod_p"], 0)
        self.assertEqual(regular["dimension_interseccion"], 2)
        self.assertIs(regular["regular"], False)
        self.assertIs(regular["criterio"], True)

    def test_schur_bn254_no_singular(self):
        schur = self.teoria["schur"]["bn254"]
        self.assertEqual(schur["det_mod_p"], 8)
        self.assertEqual(schur["rango"], 2)
        self.assertEqual(schur["nulidad"], 0)
        self.assertIs(schur["invertible"], True)
        self.assertIs(schur["certificado_bezout"], True)
        self.assertIs(schur["etale"], True)
        self.assertEqual(schur["dimension_fibra"], 0)
        self.assertEqual(schur["multiplicidad"], 1)
        self.assertIsNone(schur["testigo_fantasma"])

    def test_schur_p_dos_resuena(self):
        schur = self.teoria["schur"]["p_dos"]
        self.assertEqual(schur["det_mod_p"], 0)
        self.assertEqual(schur["rango"], 1)
        self.assertEqual(schur["nulidad"], 1)
        self.assertIs(schur["invertible"], False)
        self.assertIsNone(schur["lambda_inv"])
        self.assertIs(schur["certificado_bezout"], False)
        self.assertEqual(schur["testigo_fantasma"], [1, 1])
        self.assertEqual(schur["imagen_puertos"], [0, 0])
        self.assertIs(schur["fantasma_invisible"], True)
        self.assertEqual(schur["dimension_fibra"], 1)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.teoria))


class TestSimanzikWhitneyR1CS(unittest.TestCase):
    """H_ZK_38: red K4 de Schur sobre ``.r1cs``/``.sym``/``.wtns``."""

    @classmethod
    def setUpClass(cls):
        cls.modulos = {}
        cls.auditorias = {}
        for blindada in (True, False):
            modulo = construir_simanzik_whitney_r1cs_bn254(blindada)
            cls.modulos[blindada] = modulo
            cls.auditorias[blindada] = _auditar(modulo)

    def test_sellada_trece_restricciones(self):
        self.assertEqual(self.modulos[True]["n_constraints"], 13)
        self.assertEqual(self.modulos[True]["n_wires"], 20)

    def test_vulnerable_doce_restricciones(self):
        self.assertEqual(self.modulos[False]["n_constraints"], 12)
        self.assertEqual(self.modulos[False]["n_wires"], 20)

    def test_nombres_de_cables(self):
        self.assertEqual(self.modulos[True]["nombres"], CABLES)
        self.assertEqual(self.auditorias[True]["nombres"], CABLES)

    def test_testigo_fisico(self):
        testigo = self.modulos[True]["testigo"]
        self.assertEqual(len(testigo), 20)
        self.assertEqual(testigo[0], 1)
        self.assertEqual(testigo[1], 8)
        self.assertEqual(testigo[2:6], [0, 1, pow(2, P - 2, P),
                                        pow(2, P - 2, P)])
        self.assertEqual(testigo[6:12], [1, 1, 1, 1, 1, 1])
        self.assertEqual(testigo[18], 1)
        self.assertEqual(testigo[19] * 8 % P, 1)

    def test_sellada_clasifica_seguro(self):
        resultado = self.auditorias[True]
        self.assertEqual(resultado["clasificacion"], "schur_no_singular")
        self.assertEqual(resultado["rc"], 0)
        self.assertIs(resultado["hay_resonancia"], False)
        self.assertIs(resultado["bezout_sellado"], True)
        self.assertIs(resultado["certificado_bezout"], True)
        self.assertEqual(resultado["dimension_fibra_schur"], 0)
        self.assertEqual(resultado["multiplicidad_schur"], 1)
        self.assertEqual(resultado["num_testigos_resonantes"], 0)
        self.assertIsNone(resultado["testigo_resonante"])

    def test_sellada_testigo_no_singular(self):
        resultado = self.auditorias[True]
        self.assertEqual(resultado["det_original"], 8)
        self.assertEqual(resultado["det_calculado"], 8)
        self.assertEqual(resultado["sq23_original"], 1)
        self.assertEqual(resultado["rango_L_II"], 2)
        self.assertEqual(resultado["nulidad_L_II"], 0)
        self.assertEqual(resultado["potencia_disipada"], 2)
        self.assertEqual(resultado["det_inverso"] * 8 % P, 1)
        self.assertIsNone(resultado["nucleo_L_II"])

    def test_sellada_residuos_anulan(self):
        residuos = self.auditorias[True]["residuos"]
        self.assertTrue(all(valor == 0
                            for valor in residuos["ohm"].values()))
        self.assertEqual(residuos["kcl_nodo_2"], 0)
        self.assertEqual(residuos["kcl_nodo_3"], 0)
        self.assertEqual(residuos["determinante"], 0)
        self.assertEqual(residuos["cuadrado"], 0)
        self.assertEqual(residuos["bezout"], 0)
        self.assertIs(residuos["ohm_valido"], True)
        self.assertIs(residuos["kcl_valida"], True)
        self.assertIs(residuos["det_valido"], True)

    def test_vulnerable_clasifica_resonante(self):
        resultado = self.auditorias[False]
        self.assertEqual(resultado["clasificacion"],
                         "vulnerable_resonancia_schur")
        self.assertEqual(resultado["rc"], 2)
        self.assertIs(resultado["hay_resonancia"], True)
        self.assertIs(resultado["bezout_sellado"], False)
        self.assertIs(resultado["certificado_bezout"], False)
        self.assertEqual(resultado["dimension_fibra_schur"], 1)
        self.assertIsNone(resultado["multiplicidad_schur"])
        self.assertEqual(resultado["num_testigos_resonantes"], 2)

    def test_vulnerable_testigo_original_sano(self):
        resultado = self.auditorias[False]
        self.assertEqual(resultado["det_original"], 8)
        self.assertEqual(resultado["rango_L_II"], 2)
        self.assertEqual(resultado["nulidad_L_II"], 0)
        self.assertEqual(resultado["potencia_disipada"], 2)

    def test_vulnerable_resonancia_fantasma(self):
        resultado = self.auditorias[False]
        residuos = resultado["residuos_resonante"]
        self.assertEqual(residuos["det_testigo"], 0)
        self.assertEqual(residuos["sq23_testigo"], 1)
        self.assertEqual(residuos["rango_L_II"], 1)
        self.assertEqual(residuos["nulidad_L_II"], 1)
        self.assertEqual(residuos["nucleo_L_II"], [1, 1])
        self.assertEqual(residuos["imagen_puertos"], [0, 0])
        self.assertEqual(residuos["potencia_disipada"], 0)
        self.assertIs(resultado["resonante_satisface_r1cs"], True)
        self.assertIs(resultado["alterno_satisface_r1cs"], True)

    def test_vulnerable_familia_maleable(self):
        resultado = self.auditorias[False]
        self.assertIs(resultado["frontera_invariante"], True)
        self.assertIs(resultado["internos_distintos"], True)
        fantasma = resultado["testigo_resonante"]
        alterno = resultado["testigo_resonante_alterno"]
        self.assertNotEqual(fantasma, alterno)
        cables = resultado["cables"]
        for nombre in ("V0", "V1", "I01", "det"):
            self.assertEqual(fantasma[cables[nombre]],
                             alterno[cables[nombre]])
        self.assertNotEqual(fantasma[cables["V2"]], alterno[cables["V2"]])

    def test_wtns_resonante_reparsea(self):
        resultado = self.auditorias[False]
        self.assertIs(resultado["resonante_reparsea"], True)
        bytes_wtns = bytes.fromhex(resultado["wtns_resonante_hex"])
        import hashlib
        self.assertEqual(resultado["wtns_resonante_sha256"],
                         hashlib.sha256(bytes_wtns).hexdigest())
        self.assertEqual(parsear_wtns(bytes_wtns)["witness"],
                         resultado["testigo_resonante"])

    def test_fixture_coincide(self):
        fixture = simanzik_whitney_r1cs_bn254()
        self.assertEqual([e["nombre"] for e in fixture], list(NOMBRES))
        self.assertEqual(fixture[0]["testigo"], self.modulos[True]["testigo"])
        self.assertEqual(fixture[1]["testigo_resonante"],
                         self.auditorias[False]["testigo_resonante"])
        self.assertEqual(fixture[1]["testigo_alterno"],
                         self.auditorias[False]["testigo_resonante_alterno"])

    def test_auditoria_rechaza_wtns_corrupto(self):
        modulo = self.modulos[True]
        wtns = bytearray(bytes.fromhex(modulo["wtns_hex"]))
        wtns[-1] ^= 0xFF
        with self.assertRaises(Exception):
            auditar_simanzik_whitney_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"), bytes(wtns))

    def test_auditoria_exige_sym(self):
        modulo = self.modulos[True]
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_simanzik_whitney_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]), None,
                bytes.fromhex(modulo["wtns_hex"]))

    def test_auditoria_rechaza_r1cs_truncado(self):
        modulo = self.modulos[True]
        with self.assertRaises(Exception):
            auditar_simanzik_whitney_r1cs(
                bytes.fromhex(modulo["r1cs_hex"])[:-16],
                modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))


class TestCliSimanzikWhitney(unittest.TestCase):
    """Rutas de linea de comandos de H_ZK_38."""

    @classmethod
    def setUpClass(cls):
        cls.modulos = {blindada: construir_simanzik_whitney_r1cs_bn254(
            blindada) for blindada in (True, False)}

    def _rutas(self, temporal, blindada):
        return _escribir_modulo(temporal, "m", self.modulos[blindada])

    def test_sellada_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            rc, salida = _ejecutar_cli([
                "--auditar-simanzik-whitney-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 0, salida)
            self.assertIn("schur_no_singular", salida)
            self.assertIn("RC 0", salida)
            self.assertIn("certificado: True", salida)

    def test_vulnerable_rc2(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, False)
            rc, salida = _ejecutar_cli([
                "--auditar-simanzik-whitney-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 2, salida)
            self.assertIn("vulnerable_resonancia_schur", salida)
            self.assertIn("RC 2", salida)
            self.assertIn("[1, 1]", salida)
            self.assertIn("frontera invariante: True", salida)

    def test_r1cs_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            with open(rutas["r1cs"], "rb") as f:
                datos = f.read()
            with open(rutas["r1cs"], "wb") as f:
                f.write(datos[:-8])
            rc, salida = _ejecutar_cli([
                "--auditar-simanzik-whitney-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_wtns_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            with open(rutas["wtns"], "rb") as f:
                datos = f.read()
            with open(rutas["wtns"], "wb") as f:
                f.write(datos[:-4])
            rc, salida = _ejecutar_cli([
                "--auditar-simanzik-whitney-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_sym_ausente_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            rc, salida = _ejecutar_cli([
                "--auditar-simanzik-whitney-r1cs", rutas["r1cs"],
                "--sym", os.path.join(temporal, "no_existe.sym"),
                "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_json_sellado(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            rc, salida = _ejecutar_cli([
                "--auditar-simanzik-whitney-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"],
                "--json"], temporal)
            self.assertEqual(rc, 0, salida)
            documento = json.loads(salida)
            self.assertEqual(documento["clasificacion"],
                             "schur_no_singular")
            self.assertEqual(documento["det_original"], 8)
            self.assertIs(documento["certificado_bezout"], True)

    def test_json_vulnerable(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, False)
            rc, salida = _ejecutar_cli([
                "--auditar-simanzik-whitney-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"],
                "--json"], temporal)
            self.assertEqual(rc, 2, salida)
            documento = json.loads(salida)
            self.assertEqual(documento["clasificacion"],
                             "vulnerable_resonancia_schur")
            self.assertEqual(documento["residuos_resonante"]["nucleo_L_II"],
                             [1, 1])
            self.assertIs(documento["frontera_invariante"], True)


class TestReciboV19(unittest.TestCase):
    """Recibo ``recibo-v215``, compatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.15.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.15.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v215")

    def test_seccion_nueva_presente(self):
        self.assertIn("simanzik_whitney", self.recibo)
        bloque = self.recibo["simanzik_whitney"]
        self.assertEqual(set(bloque), {"teoria", "r1cs"})
        self.assertEqual({entrada["nombre"] for entrada in bloque["r1cs"]},
                         set(NOMBRES))

    def test_teoria_coincide_con_auditoria(self):
        self.assertEqual(self.recibo["simanzik_whitney"]["teoria"],
                         auditar_simanzik_whitney())

    def test_r1cs_coincide_con_construccion(self):
        self.assertEqual(self.recibo["simanzik_whitney"]["r1cs"],
                         construir_condensacion_simanzik_whitney())

    def test_secciones_previas_intactas(self):
        for clave in ("energia_red", "thomson_malla", "flujo_malla",
                      "kron_kennelly", "estrella_triangulo"):
            self.assertIn(clave, self.recibo)

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_emision_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

    def test_texto_verificador_define_v19(self):
        self.assertIn("def v19_verificar_simanzik_whitney",
                      TEXTO_VERIFICADOR_CIRCUITO)
        self.assertIn("def v19_verificar_teoria",
                      TEXTO_VERIFICADOR_CIRCUITO)
        self.assertIn("def v19_verificar_r1cs",
                      TEXTO_VERIFICADOR_CIRCUITO)
        compile(TEXTO_VERIFICADOR_CIRCUITO, "verificador.py", "exec")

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

    def test_verificador_rechaza_teoria_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["simanzik_whitney"]["teoria"][
            "factorizacion"]["T_G"] = [15, 1]
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_r1cs_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["simanzik_whitney"]["r1cs"][0]
        hex_actual = entrada["modulo"]["r1cs_hex"]
        entrada["modulo"]["r1cs_hex"] = (
            hex_actual[:-2] + ("00" if hex_actual[-2:] != "00" else "01"))
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_resonancia_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["simanzik_whitney"]["r1cs"][1][
            "resultado"]["clasificacion"] = "schur_no_singular"
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])


if __name__ == "__main__":
    unittest.main()
