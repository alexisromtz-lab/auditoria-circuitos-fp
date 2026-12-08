"""Pruebas de H_ZK_35 (Kennelly/Kron) y H_ZK_36 (condensacion delta-estrella).

Cubren el ideal de Kennelly con base de Groebner de terminos principales
coprimos, la reduccion exacta de Kron, la invariancia de disipacion, la
condensacion sellada frente a la vulnerable, la regularidad ``S_Delta`` y la
auditoria de la condensacion delta-estrella sobre ``.r1cs``/``.sym``/``.wtns``
binarios, incluidas las rutas de linea de comandos y la verificacion
independiente del recibo ``recibo-v210``.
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
                                condensacion_estrella_triangulo_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    construir_condensacion_estrella_triangulo)
from auditoria_fp.kron_kennelly import (  # noqa: E402
    ESTRELLA_CANONICA, POTENCIA_CANONICA, POTENCIA_FORJADA, S_CANONICA,
    T_CANONICA, TRIANGULO_CANONICO, TRIANGULO_FORJADO, VARIABLES_KENNELLY,
    auditar_kennelly_kron, construir_kennelly)
from auditoria_fp.polinomios import buchberger  # noqa: E402
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, FormatoWtnsInvalido, auditar_estrella_triangulo_r1cs,
    construir_estrella_triangulo_r1cs_bn254, parsear_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, sha256_canonico, verificar_recibo)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
NOMBRES = ("estrella_triangulo_sellada_bn254",
           "estrella_triangulo_suma_forjable_bn254")
TERMINOS_ESPERADOS = ((0, 0, 1, 0, 1, 0),
                      (0, 1, 0, 1, 0, 0),
                      (1, 0, 0, 0, 0, 1))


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


class TestKennellyIdeal(unittest.TestCase):
    """Ideal de Kennelly y su base de Groebner."""

    @classmethod
    def setUpClass(cls):
        cls.kennelly = construir_kennelly()

    def test_variables(self):
        self.assertEqual(self.kennelly["variables"], list(VARIABLES_KENNELLY))
        self.assertEqual(self.kennelly["variables"],
                         ["R_ab", "R_bc", "R_ca", "R_a", "R_b", "R_c"])

    def test_primo_bn254(self):
        self.assertEqual(self.kennelly["p"], P)

    def test_generadores_tres(self):
        self.assertEqual(len(self.kennelly["generadores"]), 3)

    def test_base_tres_elementos(self):
        self.assertEqual(self.kennelly["tamano_base"], 3)

    def test_es_groebner(self):
        self.assertTrue(self.kennelly["es_groebner"])

    def test_terminos_principales(self):
        self.assertEqual(
            tuple(tuple(m) for m in self.kennelly["terminos_principales"]),
            TERMINOS_ESPERADOS)

    def test_pares_coprimos(self):
        self.assertTrue(self.kennelly["pares_coprimos"])

    def test_base_recomputa(self):
        base = buchberger(self.kennelly["_generadores"], P)
        self.assertEqual(self.kennelly["_base"], base)
        self.assertEqual(len(base), 3)


class TestKronKennelly(unittest.TestCase):
    """Reduccion de Kron, condensacion y regularidad S_Delta."""

    @classmethod
    def setUpClass(cls):
        cls.resultado = auditar_kennelly_kron()
        cls.canonico = cls.resultado["canonico"]
        cls.laplacianos = cls.resultado["laplacianos"]
        cls.condensacion = cls.resultado["condensacion"]

    def test_metodo_y_primo(self):
        self.assertEqual(self.resultado["metodo"],
                         "kennelly_kron_estrella_triangulo")
        self.assertEqual(self.resultado["p"], P)
        self.assertTrue(self.resultado["verificado"])

    def test_nueve_residuos_anulan(self):
        entradas = self.laplacianos["entradas"]
        self.assertEqual(len(entradas), 9)
        for indice, entrada in enumerate(entradas):
            self.assertEqual((entrada["i"], entrada["j"]),
                             (indice // 3, indice % 3))
            self.assertEqual(entrada["residuo"], [])
            self.assertTrue(entrada["anula"])
        self.assertTrue(self.laplacianos["todas_anulan"])

    def test_residuo_potencia_anula(self):
        self.assertEqual(self.laplacianos["residuo_potencia"], [])
        self.assertTrue(self.laplacianos["potencia_anula"])

    def test_triangulo_canonico(self):
        self.assertEqual(tuple(Fraction(*x)
                               for x in self.canonico["triangulo"]),
                         TRIANGULO_CANONICO)
        self.assertEqual(self.canonico["S"], S_CANONICA)

    def test_estrella_canonica(self):
        self.assertEqual(tuple(Fraction(*x)
                               for x in self.canonico["estrella"]),
                         ESTRELLA_CANONICA)
        self.assertEqual(self.canonico["T"], T_CANONICA)

    def test_laplacianos_iguales(self):
        self.assertTrue(self.canonico["laplacianos_iguales"])
        estrella = [[Fraction(*x) for x in fila]
                    for fila in self.canonico["laplaciano_estrella"]]
        triangulo = [[Fraction(*x) for x in fila]
                     for fila in self.canonico["laplaciano_triangulo"]]
        self.assertEqual(estrella, triangulo)
        self.assertEqual(estrella[0], [Fraction(4, 9), Fraction(-1, 3),
                                       Fraction(-1, 9)])

    def test_corrientes_y_tensiones(self):
        self.assertEqual(tuple(Fraction(*x)
                               for x in self.canonico["corrientes"]),
                         (Fraction(6), Fraction(-2), Fraction(-4)))
        self.assertEqual(tuple(Fraction(*x)
                               for x in self.canonico["tensiones"]),
                         (Fraction(21), Fraction(10), Fraction(0)))

    def test_potencia_canonica(self):
        self.assertEqual(Fraction(*self.canonico["potencia"]),
                         POTENCIA_CANONICA)
        self.assertEqual(POTENCIA_CANONICA, 106)

    def test_condensacion_sellada_unica(self):
        sellado = self.condensacion["sellado"]
        self.assertEqual(sellado["dimension_krull"], 0)
        self.assertEqual(sellado["multiplicidad"], 1)
        self.assertTrue(sellado["cero_dim"])
        self.assertTrue(sellado["triangulo_unico"])
        self.assertEqual(sellado["numero_triangulos"], 1)

    def test_condensacion_vulnerable_libre(self):
        vulnerable = self.condensacion["vulnerable"]
        self.assertEqual(vulnerable["dimension_krull"], 2)
        self.assertEqual(vulnerable["multiplicidad"], 1)
        self.assertFalse(vulnerable["cero_dim"])
        self.assertEqual(vulnerable["dimension_libre"], 2)
        self.assertIsNone(vulnerable["numero_triangulos"])

    def test_forja_potencias(self):
        forja = self.condensacion["forja"]
        self.assertEqual(forja["potencia_fisica"], 106)
        self.assertEqual(forja["potencia_forjada"], POTENCIA_FORJADA)
        self.assertEqual(forja["diferencia_potencia"], 6)
        self.assertEqual(forja["suma_comun"], S_CANONICA)

    def test_forja_triangulos(self):
        forja = self.condensacion["forja"]
        self.assertEqual(tuple(Fraction(*x)
                               for x in forja["triangulo_fisico"]),
                         TRIANGULO_CANONICO)
        self.assertEqual(tuple(Fraction(*x)
                               for x in forja["triangulo_forjado"]),
                         TRIANGULO_FORJADO)
        self.assertEqual(tuple(Fraction(*x)
                               for x in forja["estrella_forjada"]),
                         (Fraction(2), Fraction(2), Fraction(2)))

    def test_forja_identidades(self):
        forja = self.condensacion["forja"]
        self.assertEqual(forja["identidad_canonica"], [0, 1])
        self.assertEqual(forja["identidad_forjada"], [-9, 1])
        self.assertTrue(forja["forja_satisface_suma"])
        self.assertTrue(forja["forja_violenta_kennelly"])
        self.assertNotEqual(forja["T_fisica"], forja["T_forjada"])

    def test_sdelta_tres_regimenes(self):
        nombres = [caso["nombre"] for caso in self.resultado["sdelta"]]
        self.assertEqual(nombres, ["sdelta_regular_bn254",
                                   "sdelta_origen_bn254",
                                   "sdelta_polo_bn254"])

    def test_sdelta_punto_regular_etale(self):
        regular = self.resultado["sdelta"][0]
        self.assertEqual(regular["regimen"], "regular")
        self.assertEqual(regular["clasificacion"], "liso_reducido")
        self.assertTrue(regular["etale"])
        self.assertFalse(regular["rama_vertical"])
        self.assertEqual(regular["dimension_nucleo_diferencial"], 0)
        self.assertEqual(regular["multiplicidad_cono"], 1)

    def test_sdelta_origen_singular(self):
        origen = self.resultado["sdelta"][1]
        self.assertEqual(origen["regimen"], "singular_ramas")
        self.assertEqual(origen["clasificacion"], "singular_ramas")
        self.assertFalse(origen["etale"])
        self.assertTrue(origen["rama_vertical"])
        self.assertEqual(origen["dimension_nucleo_diferencial"], 1)
        self.assertEqual(origen["multiplicidad_cono"], 2)

    def test_sdelta_polo_fuera_de_variedad(self):
        polo = self.resultado["sdelta"][2]
        self.assertEqual(polo["regimen"], "ideal_unitario")
        self.assertEqual(polo["clasificacion"], "fuera_de_variedad")
        self.assertTrue(polo["ideal_unitario"])
        self.assertEqual(polo["dimension_krull"], -1)
        self.assertEqual(polo["dimension_cono"], -1)
        self.assertEqual(polo["multiplicidad_cono"], 0)

    def test_sin_float_y_serializa(self):
        self.assertTrue(_sin_float(self.resultado))
        texto = json.dumps(self.resultado, sort_keys=True)
        self.assertIn("kennelly_kron_estrella_triangulo", texto)


class TestCondensacionR1CS(unittest.TestCase):
    """Auditoria delta-estrella sobre modulos binarios."""

    @classmethod
    def setUpClass(cls):
        cls.modulos = {}
        cls.auditorias = {}
        for blindada in (True, False):
            modulo = construir_estrella_triangulo_r1cs_bn254(blindada)
            cls.modulos[blindada] = modulo
            cls.auditorias[blindada] = auditar_estrella_triangulo_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))

    def test_sellada_ocho_restricciones(self):
        self.assertEqual(self.modulos[True]["n_constraints"], 8)
        self.assertEqual(self.modulos[True]["n_wires"], 9)

    def test_vulnerable_cinco_restricciones(self):
        self.assertEqual(self.modulos[False]["n_constraints"], 5)
        self.assertEqual(self.modulos[False]["n_wires"], 9)

    def test_nombres_de_cables(self):
        self.assertEqual(self.modulos[True]["nombres"],
                         ["one", "P", "g_ab", "g_bc", "g_ca",
                          "D_ab", "D_bc", "D_ca", "inv_ab"])

    def test_testigo_canonico(self):
        testigo = self.modulos[True]["testigo"]
        self.assertEqual(testigo[0], 1)
        self.assertEqual(testigo[1], 106)
        self.assertEqual(testigo[8], 3)

    def test_sellada_clasifica_seguro(self):
        resultado = self.auditorias[True]
        self.assertEqual(resultado["clasificacion"], "seguro_unico")
        self.assertEqual(resultado["rc"], 0)
        self.assertTrue(resultado["kennelly_sellada"])

    def test_sellada_ideal_cero_dimensional(self):
        resultado = self.auditorias[True]
        self.assertEqual(resultado["dimension_krull"], 0)
        self.assertEqual(resultado["multiplicidad"], 1)

    def test_sellada_salida_unica(self):
        resultado = self.auditorias[True]
        self.assertEqual(resultado["valores_salida"], [106])
        self.assertEqual(resultado["num_valores_salida"], 1)
        self.assertFalse(resultado["ambiguedad_de_salida"])
        self.assertFalse(resultado["hay_forja"])
        self.assertIsNone(resultado["testigo_forjado"])

    def test_vulnerable_clasifica_forjable(self):
        resultado = self.auditorias[False]
        self.assertEqual(resultado["clasificacion"], "vulnerable_forjable")
        self.assertEqual(resultado["rc"], 2)
        self.assertFalse(resultado["kennelly_sellada"])

    def test_vulnerable_ideal_libre(self):
        resultado = self.auditorias[False]
        self.assertEqual(resultado["dimension_krull"], 3)
        self.assertEqual(resultado["multiplicidad"], 7)

    def test_vulnerable_salida_ambigua(self):
        resultado = self.auditorias[False]
        self.assertIsNone(resultado["valores_salida"])
        self.assertEqual(resultado["num_valores_salida"], P)
        self.assertTrue(resultado["ambiguedad_de_salida"])

    def test_testigo_fisico_valido(self):
        for resultado in self.auditorias.values():
            self.assertTrue(resultado["original_valido"])
            self.assertEqual(resultado["potencia_original"], 106)

    def test_forja_satisface_r1cs(self):
        resultado = self.auditorias[False]
        self.assertTrue(resultado["hay_forja"])
        self.assertEqual(resultado["num_testigos_forjados"], 1)
        self.assertTrue(resultado["forjado_satisface_r1cs"])
        self.assertTrue(resultado["forjado_reparsea"])

    def test_forja_potencia(self):
        resultado = self.auditorias[False]
        self.assertEqual(resultado["potencia_forjada"], 331)
        self.assertEqual(resultado["diferencia_potencia"], 225)

    def test_forja_viola_kennelly(self):
        resultado = self.auditorias[False]
        residuos = resultado["residuos_forjados"]
        self.assertTrue(any(residuos[clave]
                            for clave in ("kennelly_a", "kennelly_b",
                                          "kennelly_c")))
        self.assertFalse(residuos["kennelly_sellada"])

    def test_wtns_forjado_reparsea(self):
        resultado = self.auditorias[False]
        wtns = parsear_wtns(bytes.fromhex(resultado["wtns_forjado_hex"]))
        self.assertEqual(wtns["witness"], resultado["testigo_forjado"])

    def test_fixture_coincide(self):
        fixtures = {entrada["nombre"]: entrada
                    for entrada in condensacion_estrella_triangulo_bn254()}
        self.assertEqual(set(fixtures), set(NOMBRES))
        sellada = fixtures[NOMBRES[0]]
        self.assertTrue(sellada["blindada"])
        self.assertEqual(sellada["rc_esperado"], 0)
        self.assertEqual(sellada["n_constraints_esperado"], 8)
        self.assertEqual(sellada["dimension_krull_esperada"], 0)
        self.assertEqual(sellada["multiplicidad_esperada"], 1)
        self.assertEqual(sellada["forjas_esperadas"], 0)
        forjable = fixtures[NOMBRES[1]]
        self.assertFalse(forjable["blindada"])
        self.assertEqual(forjable["rc_esperado"], 2)
        self.assertEqual(forjable["n_constraints_esperado"], 5)
        self.assertEqual(forjable["dimension_krull_esperada"], 3)
        self.assertEqual(forjable["multiplicidad_esperada"], 7)
        self.assertEqual(forjable["forjas_esperadas"], 1)
        self.assertEqual(forjable["potencia_forjada"], 331)
        self.assertEqual(forjable["diferencia_potencia"], 225)

    def test_auditoria_rechaza_wtns_corrupto(self):
        modulo = self.modulos[True]
        wtns = bytearray(bytes.fromhex(modulo["wtns_hex"]))
        wtns[-1] ^= 1
        with self.assertRaises(FormatoWtnsInvalido):
            auditar_estrella_triangulo_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"), bytes(wtns))

    def test_auditoria_exige_sym(self):
        modulo = self.modulos[True]
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_estrella_triangulo_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]), None,
                bytes.fromhex(modulo["wtns_hex"]))

    def test_auditoria_rechaza_r1cs_truncado(self):
        modulo = self.modulos[True]
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_estrella_triangulo_r1cs(
                bytes.fromhex(modulo["r1cs_hex"])[:20],
                modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))


class TestCliEstrellaTriangulo(unittest.TestCase):
    """Rutas de linea de comandos de H_ZK_36."""

    @classmethod
    def setUpClass(cls):
        cls.modulos = {blindada: construir_estrella_triangulo_r1cs_bn254(
            blindada) for blindada in (True, False)}

    def _rutas(self, temporal, blindada):
        return _escribir_modulo(temporal, "m", self.modulos[blindada])

    def test_sellada_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            rc, salida = _ejecutar_cli([
                "--auditar-estrella-triangulo-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 0, salida)
            self.assertIn("seguro_unico", salida)
            self.assertIn("RC 0", salida)

    def test_vulnerable_rc2(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, False)
            rc, salida = _ejecutar_cli([
                "--auditar-estrella-triangulo-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 2, salida)
            self.assertIn("vulnerable_forjable", salida)
            self.assertIn("RC 2", salida)
            self.assertIn("331", salida)

    def test_r1cs_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            with open(rutas["r1cs"], "rb") as f:
                datos = bytearray(f.read())
            datos[0] ^= 1
            with open(rutas["r1cs"], "wb") as f:
                f.write(bytes(datos))
            rc, salida = _ejecutar_cli([
                "--auditar-estrella-triangulo-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_wtns_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            with open(rutas["wtns"], "rb") as f:
                datos = bytearray(f.read())
            datos[-1] ^= 1
            with open(rutas["wtns"], "wb") as f:
                f.write(bytes(datos))
            rc, salida = _ejecutar_cli([
                "--auditar-estrella-triangulo-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)

    def test_sym_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            with open(rutas["sym"], "wb") as f:
                f.write(b"basura sin formato")
            rc, salida = _ejecutar_cli([
                "--auditar-estrella-triangulo-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)

    def test_json_sellado(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, True)
            rc, salida = _ejecutar_cli([
                "--auditar-estrella-triangulo-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"],
                "--json"], temporal)
            self.assertEqual(rc, 0, salida)
            datos = json.loads(salida)
            self.assertEqual(datos["clasificacion"], "seguro_unico")
            self.assertEqual(datos["rc"], 0)
            self.assertEqual(datos["potencia_original"], 106)

    def test_json_vulnerable(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._rutas(temporal, False)
            rc, salida = _ejecutar_cli([
                "--auditar-estrella-triangulo-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"],
                "--json"], temporal)
            self.assertEqual(rc, 2, salida)
            datos = json.loads(salida)
            self.assertEqual(datos["clasificacion"], "vulnerable_forjable")
            self.assertEqual(datos["potencia_forjada"], 331)
            self.assertEqual(datos["diferencia_potencia"], 225)


class TestReciboV18(unittest.TestCase):
    """Recibo ``recibo-v210``, compatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.10.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.10.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v210")

    def test_secciones_nuevas_presentes(self):
        self.assertIn("kron_kennelly", self.recibo)
        self.assertIn("estrella_triangulo", self.recibo)
        self.assertEqual({entrada["nombre"]
                          for entrada in self.recibo["estrella_triangulo"]},
                         set(NOMBRES))

    def test_kron_coincide_con_auditoria(self):
        self.assertEqual(self.recibo["kron_kennelly"],
                         auditar_kennelly_kron())

    def test_estrella_coincide_con_construccion(self):
        self.assertEqual(self.recibo["estrella_triangulo"],
                         construir_condensacion_estrella_triangulo())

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

    def test_texto_verificador_define_v18(self):
        self.assertIn("def v18_verificar_kron_kennelly",
                      TEXTO_VERIFICADOR_CIRCUITO)
        self.assertIn("def v18_verificar_estrella_triangulo",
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

    def test_verificador_rechaza_kron_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["kron_kennelly"]["canonico"]["potencia"] = [105, 1]
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_estrella_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["estrella_triangulo"][1]["resultado"]["potencia_forjada"] = 0
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])


if __name__ == "__main__":
    unittest.main()
