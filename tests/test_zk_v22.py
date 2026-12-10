"""Pruebas de H_ZK_44 (fiabilidad de todas las terminales) y H_ZK_45
(conectividad de K4 sobre R1CS).

Cubren el polinomio de fiabilidad ``R_G(p)`` por fuerza bruta y por la
identidad de Tutte sobre los seis grafos canonicos, la identidad de punto
medio ``R_G(1/2) = T_G(1,2)/2^{|E|}``, la monotonia exacta, el circuito
binario de conectividad de ``K4`` sellado con ``(1 - s_e) f_e = 0`` y su
variante forjable con flujo fantasma, las rutas de linea de comandos, la
guardia anti-deriva documental y la retrocompatibilidad con ``recibo-v21``.
"""

import copy
import json
import os
import re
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
                                tutte_conectividad_r1cs_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_TUTTE_CONECTIVIDAD, construir_tutte_conectividad)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    auditar_tutte_conectividad_r1cs,
    construir_tutte_conectividad_r1cs_bn254, parsear_wtns,
    serializar_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, json_canonico, sellar,
    sha256_canonico, verificar_recibo)
from auditoria_fp.tutte import (  # noqa: E402
    FIABILIDAD_MEDIA_CANONICA, FIABILIDADES_CANONICAS,
    GRAFOS_FIABILIDAD, PUNTOS_FIABILIDAD, auditar_tutte_fiabilidad,
    fiabilidad_polinomio)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
NOMBRES = ("tutte_conectividad_sellada_bn254",
           "tutte_conectividad_forjable_bn254")
CABLES = ["one", "s01", "s02", "s03", "s12", "s13", "s23",
          "f01", "f02", "f03", "f12", "f13", "f23"]


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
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
    return auditar_tutte_conectividad_r1cs(
        bytes.fromhex(modulo["r1cs_hex"]),
        modulo["sym"].encode("utf-8"),
        bytes.fromhex(modulo["wtns_hex"]))


class TestFiabilidadTeoria(unittest.TestCase):
    """H_ZK_44: fiabilidad de todas las terminales desde Tutte."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_tutte_fiabilidad()
        cls.grafos = cls.teoria["grafos"]

    def test_metodo_y_puntos(self):
        self.assertEqual(self.teoria["metodo"],
                         "tutte_fiabilidad_terminales")
        self.assertEqual(self.teoria["variable"], "p")
        self.assertEqual(self.teoria["puntos"], ["1/4", "1/2", "3/4"])
        self.assertEqual(set(self.grafos), set(GRAFOS_FIABILIDAD))
        self.assertIs(self.teoria["verificado"], True)

    def test_k4_fiabilidad(self):
        self.assertEqual(self.grafos["K4"]["fiabilidad"],
                         [[3, 16], [4, -33], [5, 24], [6, -6]])
        self.assertEqual(self.grafos["K4"]["evaluaciones"],
                         {"1/4": [293, 2048], "1/2": [19, 32],
                          "3/4": [1917, 2048]})

    def test_formas_cerradas(self):
        for nombre, coeficientes in FIABILIDADES_CANONICAS.items():
            esperado = [[exponente, coeficiente]
                        for exponente, coeficiente
                        in sorted(coeficientes.items())]
            self.assertEqual(self.grafos[nombre]["fiabilidad"], esperado,
                             nombre)

    def test_identidad_tutte(self):
        for nombre, informe in self.grafos.items():
            self.assertIs(informe["identidad_tutte"], True, nombre)

    def test_identidad_medio(self):
        for nombre, informe in self.grafos.items():
            identidad = informe["identidad_medio"]
            self.assertIs(identidad["identidad"], True, nombre)
            self.assertEqual(identidad["dos_E"],
                             1 << len(informe["aristas"]), nombre)
        k4 = self.grafos["K4"]["identidad_medio"]
        self.assertEqual(k4["T_1_2"], 38)
        self.assertEqual(k4["dos_E"], 64)
        self.assertEqual(k4["valor"], [19, 32])

    def test_valores_medios_canonicos(self):
        for nombre, esperado in FIABILIDAD_MEDIA_CANONICA.items():
            valor = self.grafos[nombre]["evaluaciones"]["1/2"]
            self.assertEqual(Fraction(valor[0], valor[1]), esperado, nombre)

    def test_extremos_y_monotonia(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(informe["R_0"], [0, 1], nombre)
            self.assertEqual(informe["R_1"], [1, 1], nombre)
            self.assertIs(informe["monotono"], True, nombre)
            valores = [Fraction(*informe["evaluaciones"][punto])
                       for punto in self.teoria["puntos"]]
            self.assertEqual(valores, sorted(valores), nombre)

    def test_polinomio_publico(self):
        self.assertEqual(fiabilidad_polinomio("K4"),
                         [[3, 16], [4, -33], [5, 24], [6, -6]])
        self.assertEqual(fiabilidad_polinomio("C3"), [[2, 3], [3, -2]])
        self.assertEqual(fiabilidad_polinomio("Pata"),
                         [[5, 9], [6, -12], [7, 4]])

    def test_puntos_exactos(self):
        self.assertEqual(PUNTOS_FIABILIDAD,
                         (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.teoria))


class TestConectividadR1CS(unittest.TestCase):
    """H_ZK_45: conectividad de K4 en R1CS binario."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_conectividad_r1cs_bn254(True)
        cls.forjable = construir_tutte_conectividad_r1cs_bn254(False)
        cls.r_sellada = _auditar(cls.sellada)
        cls.r_forjable = _auditar(cls.forjable)

    def test_sellada_trece_cables_y_dieciseis_restricciones(self):
        self.assertEqual(self.sellada["n_wires"], 13)
        self.assertEqual(self.sellada["n_constraints"], 16)

    def test_forjable_trece_cables_y_diez_restricciones(self):
        self.assertEqual(self.forjable["n_wires"], 13)
        self.assertEqual(self.forjable["n_constraints"], 10)

    def test_nombres_de_cables(self):
        self.assertEqual(self.sellada["nombres"], CABLES)
        self.assertEqual(self.forjable["nombres"], CABLES)
        self.assertEqual(self.r_sellada["cables"],
                         {nombre: i for i, nombre in enumerate(CABLES)})

    def test_testigo_valido(self):
        testigo = self.sellada["testigo"]
        self.assertEqual(len(testigo), 13)
        self.assertEqual(testigo, [1] + [1, 1, 1, 0, 0, 0] * 2)

    def test_sellada_clasifica_correcta(self):
        self.assertEqual(self.r_sellada["clasificacion"],
                         "conectividad_certificada")
        self.assertEqual(self.r_sellada["rc"], 0)
        self.assertTrue(self.r_sellada["activacion_sellada"])
        self.assertTrue(self.r_sellada["certificado_conectividad"])
        self.assertTrue(self.r_sellada["booleana"])
        self.assertTrue(self.r_sellada["balance_valido"])
        self.assertTrue(self.r_sellada["soporte_elegido"])
        self.assertEqual(self.r_sellada["componentes"], 1)
        self.assertTrue(self.r_sellada["conectado"])
        self.assertFalse(self.r_sellada["hay_forja"])
        self.assertIsNone(self.r_sellada["testigo_forjado"])
        for sello in self.r_sellada["sellos_activacion"].values():
            self.assertTrue(sello["sellado"])

    def test_sellada_balance_y_suministro(self):
        self.assertEqual(self.r_sellada["suministro"], [3, -1, -1, -1])
        self.assertEqual(self.r_sellada["balance"], [0, 0, 0, 0])
        self.assertEqual(self.r_sellada["seleccion_original"],
                         [1, 1, 1, 0, 0, 0])
        self.assertEqual(self.r_sellada["flujos_originales"],
                         [1, 1, 1, 0, 0, 0])
        self.assertEqual(self.r_sellada["aristas_elegidas"],
                         [[0, 1], [0, 2], [0, 3]])

    def test_forjable_clasifica_forja(self):
        self.assertEqual(self.r_forjable["clasificacion"],
                         "vulnerable_conectividad_forjada")
        self.assertEqual(self.r_forjable["rc"], 2)
        self.assertFalse(self.r_forjable["activacion_sellada"])
        self.assertFalse(self.r_forjable["certificado_conectividad"])
        self.assertTrue(self.r_forjable["hay_forja"])

    def test_forjable_flujo_fantasma(self):
        residuos = self.r_forjable["residuos_forjado"]
        self.assertEqual(residuos["seleccion"], [0, 0, 0, 0, 0, 0])
        self.assertEqual(residuos["flujos"], [1, 1, 1, 0, 0, 0])
        self.assertEqual(residuos["componentes"], 4)
        self.assertFalse(residuos["conectado"])
        self.assertEqual(residuos["aristas_fantasma"],
                         ["f01", "f02", "f03"])
        self.assertEqual(self.r_forjable["num_aristas_fantasma"], 3)

    def test_wtns_forjado_reparsea(self):
        self.assertTrue(self.r_forjable["forjado_reparsea"])
        self.assertTrue(self.r_forjable["forjado_satisface_r1cs"])
        datos = bytes.fromhex(self.r_forjable["wtns_forjado_hex"])
        self.assertEqual(parsear_wtns(datos)["witness"],
                         self.r_forjable["testigo_forjado"])

    def test_fixture_coincide(self):
        casos = {caso["nombre"]: caso
                 for caso in tutte_conectividad_r1cs_bn254()}
        self.assertEqual(set(casos), set(NOMBRES))
        sellada = casos["tutte_conectividad_sellada_bn254"]
        forjable = casos["tutte_conectividad_forjable_bn254"]
        self.assertEqual(sellada["testigo"], self.sellada["testigo"])
        self.assertEqual(forjable["testigo"], self.forjable["testigo"])
        self.assertEqual(forjable["testigo_forjado"],
                         self.r_forjable["testigo_forjado"])
        self.assertEqual(sellada["n_constraints_esperado"], 16)
        self.assertEqual(forjable["n_constraints_esperado"], 10)
        self.assertEqual(NOMBRES_TUTTE_CONECTIVIDAD, set(NOMBRES))

    def test_auditoria_rechaza_flujo_fantasma_en_sellada(self):
        testigo = copy.copy(self.sellada["testigo"])
        testigo[1:7] = [0, 0, 0, 0, 0, 0]
        datos = serializar_wtns(P, 32, testigo)
        with self.assertRaises(Exception):
            auditar_tutte_conectividad_r1cs(
                bytes.fromhex(self.sellada["r1cs_hex"]),
                self.sellada["sym"].encode("utf-8"), datos)

    def test_auditoria_rechaza_r1cs_truncado(self):
        datos = bytes.fromhex(self.sellada["r1cs_hex"])[:-8]
        with self.assertRaises(Exception):
            auditar_tutte_conectividad_r1cs(
                datos, self.sellada["sym"].encode("utf-8"),
                bytes.fromhex(self.sellada["wtns_hex"]))


class TestCliConectividad(unittest.TestCase):
    """Rutas de linea de comandos de ``--auditar-tutte-conectividad-r1cs``."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_conectividad_r1cs_bn254(True)
        cls.forjable = construir_tutte_conectividad_r1cs_bn254(False)

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.temporal = self._temporal.name

    def tearDown(self):
        self._temporal.cleanup()

    def _rutas(self, prefijo, modulo):
        return _escribir_modulo(self.temporal, prefijo, modulo)

    def _argumentos(self, rutas):
        return ["--auditar-tutte-conectividad-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]]

    def test_sellada_rc0(self):
        rutas = self._rutas("sellada", self.sellada)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 0, salida)
        self.assertIn("conectividad_certificada", salida)

    def test_forjable_rc2(self):
        rutas = self._rutas("forjable", self.forjable)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 2, salida)
        self.assertIn("vulnerable_conectividad_forjada", salida)
        self.assertIn("conectividad forjada", salida)

    def test_r1cs_corrupto_rc1(self):
        rutas = self._rutas("corrupto", self.sellada)
        with open(rutas["r1cs"], "wb") as f:
            f.write(b"r1cs-corrupto")
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 1, salida)
        self.assertIn("RC 1", salida)

    def test_wtns_corrupto_rc1(self):
        rutas = self._rutas("wtns", self.sellada)
        with open(rutas["wtns"], "wb") as f:
            f.write(b"wtns-corrupto")
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 1, salida)

    def test_json_sellado(self):
        rutas = self._rutas("json_sellada", self.sellada)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 0, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"], "conectividad_certificada")
        self.assertEqual(datos["rc"], 0)
        self.assertEqual(datos["conectado"], True)
        self.assertEqual(datos["componentes"], 1)

    def test_json_forjable(self):
        rutas = self._rutas("json_forjable", self.forjable)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 2, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"],
                         "vulnerable_conectividad_forjada")
        self.assertTrue(datos["hay_forja"])
        self.assertEqual(datos["num_aristas_fantasma"], 3)


class TestReciboV22(unittest.TestCase):
    """Recibo ``recibo-v217``, retrocompatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.20.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.20.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v220")

    def test_seccion_fiabilidad_presente(self):
        bloque = self.recibo["tutte_fiabilidad"]
        self.assertEqual(set(bloque), {"metodo", "variable", "puntos",
                                       "grafos", "verificado"})
        self.assertEqual(set(bloque["grafos"]), set(GRAFOS_FIABILIDAD))

    def test_seccion_conectividad_presente(self):
        bloque = self.recibo["tutte_conectividad"]
        self.assertIsInstance(bloque, list)
        self.assertEqual(len(bloque), 2)
        self.assertEqual({entrada["nombre"] for entrada in bloque},
                         set(NOMBRES))

    def test_teoria_fiabilidad_coincide(self):
        self.assertEqual(self.recibo["tutte_fiabilidad"],
                         auditar_tutte_fiabilidad())

    def test_r1cs_conectividad_coincide(self):
        self.assertEqual(self.recibo["tutte_conectividad"],
                         construir_tutte_conectividad())

    def test_secciones_previas_intactas(self):
        for clave in ("tutte_coloracion", "tutte_y_flujos_fp",
                      "simanzik_whitney", "energia_red", "thomson_malla",
                      "flujo_malla", "kron_kennelly",
                      "estrella_triangulo"):
            self.assertIn(clave, self.recibo)

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_texto_verificador_define_v22(self):
        for nombre in ("v22_verificar_tutte_fiabilidad",
                       "v22_verificar_tutte_conectividad",
                       "v22_auditar_esperado",
                       "v22_teoria_fiabilidad_esperada"):
            self.assertIn("def %s" % nombre,
                          TEXTO_VERIFICADOR_CIRCUITO)
        compile(TEXTO_VERIFICADOR_CIRCUITO, "verificador.py", "exec")

    def _escribir_verificador(self, temporal, recibo):
        ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
        with open(ruta_recibo, "w", encoding="utf-8",
                  newline="\n") as f:
            f.write(json_canonico(recibo))
        ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
        with open(ruta_verificador, "w", encoding="utf-8",
                  newline="\n") as f:
            f.write(TEXTO_VERIFICADOR_CIRCUITO)
        return ruta_verificador, ruta_recibo

    def test_verificador_autonomo_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, self.recibo)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)

    def test_verificador_rechaza_fiabilidad_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_fiabilidad"]["grafos"]["K4"][
            "evaluaciones"]["1/2"] = [3, 4]
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, alterado)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_conectividad_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_conectividad"][1]["resultado"][
            "componentes"] = 2
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, alterado)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_r1cs_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_conectividad"][0]
        hex_actual = entrada["modulo"]["r1cs_hex"]
        entrada["modulo"]["r1cs_hex"] = (
            hex_actual[:-2] + ("00" if hex_actual[-2:] != "00" else "01"))
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, alterado)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_retrocompatibilidad_v21(self):
        anterior = copy.deepcopy(self.recibo)
        del anterior["tutte_fiabilidad"]
        del anterior["tutte_conectividad"]
        del anterior["tutte_flujos_sin_ceros"]
        del anterior["tutte_flujo_sin_ceros_r1cs"]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v21"
        anterior["version"] = "2.1.0"
        anterior = sellar(anterior)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, anterior)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)


def _celdas(linea):
    return [celda.strip() for celda in linea.strip().split("|")[1:-1]]


def _tablas(texto):
    tablas = []
    actual = None
    for linea in texto.splitlines():
        if linea.strip().startswith("|"):
            if actual is None:
                actual = []
                tablas.append(actual)
            actual.append(_celdas(linea))
        else:
            actual = None
    return tablas


def _tabla_con(texto, marcador):
    for tabla in _tablas(texto):
        if any(marcador in celda for celda in tabla[0]):
            filas = [fila for fila in tabla[1:]
                     if not all(set(celda) <= set("-: ") for celda in fila)]
            return tabla[0], filas
    raise AssertionError("tabla con %r no encontrada" % (marcador,))


def _grafo(celda):
    limpio = celda.replace("\\(", "").replace("\\)", "")
    limpio = limpio.replace("_", "").replace("{", "").replace("}", "")
    return limpio.replace(",", "").strip()


CLAVES = {"K4": "K4", "C3": "C3", "C4": "C4", "K13": "K13", "W": "W",
          "P": "Pata"}


def _parsear_polinomio(celda, variables):
    limpio = celda.replace("\\(", "").replace("\\)", "")
    limpio = limpio.replace(" ", "").replace("\u2212", "-")
    resultado = {}
    for signo, cuerpo in re.findall(r"([+-]?)([^+-]+)", limpio):
        if not cuerpo:
            continue
        encontrado = re.match(r"^(\d*)(.*)$", cuerpo)
        coeficiente = int(encontrado.group(1)) if encontrado.group(1) else 1
        exponentes = {}
        for variable, exponente in re.findall(
                r"([a-z])(?:\^(\d+))?", encontrado.group(2)):
            exponentes[variable] = (exponentes.get(variable, 0)
                                    + (int(exponente) if exponente else 1))
        clave = tuple(exponentes.get(v, 0) for v in variables)
        resultado[clave] = (resultado.get(clave, 0)
                            + (-1 if signo == "-" else 1) * coeficiente)
    return {clave: valor for clave, valor in resultado.items() if valor}


def _comparar_fiabilidad(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        if _parsear_polinomio(fila[1], ("p",)) != {
                (exponente,): coeficiente
                for exponente, coeficiente in informe["fiabilidad"]}:
            raise AssertionError("%s: R_G no coincide" % clave)
        puntos = ("1/4", "1/2", "3/4")
        valores = [Fraction(celda) for celda in fila[2:5]]
        if valores != [Fraction(*informe["evaluaciones"][punto])
                       for punto in puntos]:
            raise AssertionError("%s: evaluaciones no coinciden" % clave)
        if fila[5] != ("sí" if informe["monotono"] else "no"):
            raise AssertionError("%s: monotonia no coincide" % clave)
    if set(claves) != set(GRAFOS_FIABILIDAD):
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_conectividad(filas, entradas):
    nombres = []
    for fila in filas:
        nombre = fila[0].strip("`")
        nombres.append(nombre)
        resultado = entradas[nombre]
        if int(fila[1]) != resultado["n_wires"]:
            raise AssertionError("%s: cables no coinciden" % nombre)
        if int(fila[2]) != resultado["n_constraints"]:
            raise AssertionError("%s: restricciones no coinciden" % nombre)
        if fila[3] != ("sí" if resultado["activacion_sellada"] else "no"):
            raise AssertionError("%s: activacion no coincide" % nombre)
        if int(fila[4]) != resultado["componentes"]:
            raise AssertionError("%s: componentes no coinciden" % nombre)
        if fila[5] != ("sí" if resultado["hay_forja"] else "no"):
            raise AssertionError("%s: forja no coincide" % nombre)
        if fila[6].strip("`") != resultado["clasificacion"]:
            raise AssertionError("%s: clasificacion no coincide" % nombre)
        if int(fila[7]) != resultado["rc"]:
            raise AssertionError("%s: RC no coincide" % nombre)
    if set(nombres) != set(NOMBRES):
        raise AssertionError("faltan o sobran casos: %r" % sorted(nombres))


class TestGuardiaDocumentalV22(unittest.TestCase):
    """H_ZK_46: tablas nuevas de README y TEORIA contra el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.textos = {}
        for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md"):
            with open(os.path.join(RAIZ, nombre), "r",
                      encoding="utf-8") as f:
                cls.textos[nombre] = f.read()

    def test_tabla_de_fiabilidad(self):
        grafos = self.recibo["tutte_fiabilidad"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "R_G(p)")
            _comparar_fiabilidad(filas, grafos)

    def test_tabla_de_conectividad(self):
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_conectividad"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Activación")
            _comparar_conectividad(filas, entradas)

    def test_guardia_detecta_deriva(self):
        grafos = self.recibo["tutte_fiabilidad"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "R_G(p)")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][2] = "999/2048"
            with self.assertRaises(AssertionError):
                _comparar_fiabilidad(alteradas, grafos)
            alteradas = [list(fila) for fila in filas]
            alteradas[0][1] = "16p^3-33p^4+24p^5-7p^6"
            with self.assertRaises(AssertionError):
                _comparar_fiabilidad(alteradas, grafos)


if __name__ == "__main__":
    unittest.main()
