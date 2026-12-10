"""Pruebas de H_ZK_41 (cromatico y dualidad planar) y H_ZK_42 (coloracion).

Cubren el polinomio cromatico ``P_G(q) = (-1)^{|V|-c} q^c T_G(1-q, 0)``
sobre los siete grafos canonicos con contraste por fuerza bruta, el numero
cromatico por dos vias, la dualidad planar ``P_G(q) = q * F_{G*}(q)``
coeficiente a coeficiente sobre los cinco pares por sistema de rotacion, la
auditoria binaria de la coloracion propia de ``K4`` tanto sellada
(``(c_u - c_v) * d_uv = 1`` por arista) como monocromatica-forjable,
incluidas las rutas de linea de comandos, el cache de solo lectura del
recibo, la guardia anti-deriva documental y la retrocompatibilidad con
``recibo-v20``.
"""

import copy
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from _cache_recibo import recibo_cacheado  # noqa: E402
from auditoria_fp import __version__  # noqa: E402
from auditoria_fp.casos import (P_BN254,  # noqa: E402
                                tutte_coloracion_r1cs_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    construir_tutte_coloracion)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, auditar_tutte_coloracion_r1cs,
    construir_tutte_coloracion_r1cs_bn254, parsear_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, sha256_canonico, verificar_recibo)
from auditoria_fp.tutte import (  # noqa: E402
    auditar_tutte_coloracion, cromatico_polinomio)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
NOMBRES = ("tutte_coloracion_sellada_bn254",
           "tutte_coloracion_forjable_bn254")
CABLES = ["one", "c0", "c1", "c2", "c3",
          "d01", "d02", "d03", "d12", "d13", "d23"]
CABLES_FORJABLE = ["one", "c0", "c1", "c2", "c3"]
ARISTAS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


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
    return auditar_tutte_coloracion_r1cs(
        bytes.fromhex(modulo["r1cs_hex"]),
        modulo["sym"].encode("utf-8"),
        bytes.fromhex(modulo["wtns_hex"]))


class TestCromaticoTeoria(unittest.TestCase):
    """H_ZK_41: cromatico por Tutte y dualidad planar de flujos."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_tutte_coloracion()
        cls.grafos = cls.teoria["grafos"]
        cls.dualidad = cls.teoria["dualidad"]

    def test_metodo_y_primo(self):
        self.assertEqual(self.teoria["metodo"],
                         "tutte_coloracion_dualidad_planar")
        self.assertEqual(self.teoria["p"], 5)
        self.assertEqual(set(self.grafos),
                         {"K4", "C3", "B3", "K13", "C4", "W", "Pata"})

    def test_k4_cromatico(self):
        self.assertEqual(self.grafos["K4"]["cromatico"],
                         [[1, -6], [2, 11], [3, -6], [4, 1]])
        self.assertEqual(self.grafos["K4"]["evaluaciones"],
                         {"1": 0, "2": 0, "3": 0, "4": 24, "5": 120})

    def test_formas_cerradas(self):
        esperados = {
            "C3": [[1, 2], [2, -3], [3, 1]],
            "B3": [[1, -1], [2, 1]],
            "K13": [[1, -1], [2, 3], [3, -3], [4, 1]],
            "C4": [[1, -3], [2, 6], [3, -4], [4, 1]],
        }
        for nombre, polinomio in esperados.items():
            self.assertEqual(self.grafos[nombre]["cromatico"], polinomio,
                             nombre)

    def test_conteo_bruto_coincide(self):
        for nombre, informe in self.grafos.items():
            self.assertTrue(informe["identidad_conteo"], nombre)
            self.assertEqual(informe["evaluaciones"],
                             informe["conteos_brutos"], nombre)

    def test_numero_cromatico(self):
        esperados = {"K4": 4, "C3": 3, "B3": 2, "K13": 2, "C4": 2,
                     "W": 3, "Pata": 3}
        for nombre, chi in esperados.items():
            self.assertEqual(self.grafos[nombre]["numero_cromatico"], chi,
                             nombre)
            self.assertEqual(self.grafos[nombre]["numero_cromatico_bruto"],
                             chi, nombre)

    def test_dualidad_coeficiente_a_coeficiente(self):
        self.assertEqual(set(self.dualidad), {"K4", "C3", "K13", "C4", "W"})
        for nombre, informe in self.dualidad.items():
            self.assertTrue(informe["identidad"], nombre)
            self.assertEqual(informe["cromatico"],
                             informe["q_por_flujos_dual"], nombre)
            for q, valores in informe["evaluaciones"].items():
                self.assertEqual(valores["P_G"], valores["q_F_dual"],
                                 "%s/q=%s" % (nombre, q))

    def test_duales_planos(self):
        self.assertEqual(self.dualidad["K4"]["dual_grados"],
                         [3, 3, 3, 3])
        self.assertEqual(self.dualidad["C3"]["dual_grados"], [3, 3])
        self.assertEqual(self.dualidad["C4"]["dual_grados"], [4, 4])
        self.assertEqual(self.dualidad["K13"]["dual_nodos"], 1)
        self.assertEqual(self.dualidad["W"]["dual_nodos"], 3)

    def test_identidad_cierre(self):
        k4 = self.grafos["K4"]["evaluaciones"]["5"]
        self.assertEqual(k4, 120)
        self.assertEqual(k4, 5 * 24)

    def test_polinomio_publico(self):
        self.assertEqual(cromatico_polinomio("K4"),
                         [[1, -6], [2, 11], [3, -6], [4, 1]])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.teoria))


class TestColoracionR1CS(unittest.TestCase):
    """H_ZK_42: coloracion propia de K4 en R1CS binario."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_coloracion_r1cs_bn254(True)
        cls.forjable = construir_tutte_coloracion_r1cs_bn254(False)
        cls.r_sellada = _auditar(cls.sellada)
        cls.r_forjable = _auditar(cls.forjable)

    def test_sellada_once_cables_y_seis_restricciones(self):
        self.assertEqual(self.sellada["n_wires"], 11)
        self.assertEqual(self.sellada["n_constraints"], 6)

    def test_forjable_cinco_cables_y_una_restriccion(self):
        self.assertEqual(self.forjable["n_wires"], 5)
        self.assertEqual(self.forjable["n_constraints"], 1)

    def test_nombres_de_cables(self):
        self.assertEqual(self.sellada["nombres"], CABLES)
        self.assertEqual(self.forjable["nombres"], CABLES_FORJABLE)
        self.assertEqual(self.r_sellada["cables"],
                         {nombre: i for i, nombre in enumerate(CABLES)})

    def test_testigo_valido(self):
        testigo = self.sellada["testigo"]
        self.assertEqual(len(testigo), 11)
        self.assertEqual(testigo[0], 1)
        self.assertEqual(testigo[1:5], [0, 1, 2, 3])
        for (u, v), delta in zip(ARISTAS, testigo[5:]):
            self.assertEqual((testigo[1 + u] - testigo[1 + v]) * delta % P, 1)

    def test_sellada_clasifica_correcta(self):
        self.assertEqual(self.r_sellada["clasificacion"],
                         "coloracion_propia_valida")
        self.assertEqual(self.r_sellada["rc"], 0)
        self.assertTrue(self.r_sellada["bezout_sellado"])
        self.assertTrue(self.r_sellada["certificado_bezout"])
        self.assertTrue(self.r_sellada["coloracion_propia"])
        self.assertEqual(self.r_sellada["num_colores_distintos"], 4)
        self.assertFalse(self.r_sellada["hay_forja"])
        self.assertIsNone(self.r_sellada["testigo_forjado"])
        for sello in self.r_sellada["sellos_bezout"].values():
            self.assertTrue(sello["sellado"])

    def test_sellada_sin_monocromaticas(self):
        self.assertEqual(self.r_sellada["aristas_monocromaticas"], 0)
        self.assertTrue(self.r_sellada["residuos"]["bezout_valido"])
        for residuo in self.r_sellada["residuos"]["diferencias"].values():
            self.assertNotEqual(residuo, 0)

    def test_coloraciones_propias(self):
        self.assertEqual(self.r_sellada["coloraciones_propias"]["q_5"], 120)
        self.assertEqual(
            self.r_sellada["coloraciones_propias"]["total"],
            P * (P - 1) * (P - 2) * (P - 3))

    def test_forjable_clasifica_forja(self):
        self.assertEqual(self.r_forjable["clasificacion"],
                         "vulnerable_coloracion_monocromatica")
        self.assertEqual(self.r_forjable["rc"], 2)
        self.assertFalse(self.r_forjable["bezout_sellado"])
        self.assertFalse(self.r_forjable["certificado_bezout"])
        self.assertTrue(self.r_forjable["hay_forja"])

    def test_forjable_monocromatica(self):
        residuos = self.r_forjable["residuos_forjado"]
        self.assertEqual(residuos["colores"], [1, 1, 1, 1])
        self.assertEqual(residuos["aristas_monocromaticas"], 6)
        self.assertEqual(residuos["num_colores_distintos"], 1)
        self.assertFalse(residuos["coloracion_propia"])
        self.assertEqual(self.r_forjable["num_aristas_muertas"], 6)

    def test_wtns_forjado_reparsea(self):
        self.assertTrue(self.r_forjable["forjado_reparsea"])
        self.assertTrue(self.r_forjable["forjado_satisface_r1cs"])
        datos = bytes.fromhex(self.r_forjable["wtns_forjado_hex"])
        self.assertEqual(parsear_wtns(datos)["witness"],
                         self.r_forjable["testigo_forjado"])

    def test_fixture_coincide(self):
        casos = {caso["nombre"]: caso
                 for caso in tutte_coloracion_r1cs_bn254()}
        self.assertEqual(set(casos), set(NOMBRES))
        sellada = casos["tutte_coloracion_sellada_bn254"]
        forjable = casos["tutte_coloracion_forjable_bn254"]
        self.assertEqual(sellada["testigo"], self.sellada["testigo"])
        self.assertEqual(forjable["testigo"], self.forjable["testigo"])
        self.assertEqual(forjable["testigo_forjado"],
                         self.r_forjable["testigo_forjado"])
        self.assertEqual(sellada["n_constraints_esperado"], 6)
        self.assertEqual(forjable["n_constraints_esperado"], 1)

    def test_auditoria_rechaza_monocromatica_en_sellada(self):
        testigo = copy.copy(self.sellada["testigo"])
        testigo[1:5] = [1, 1, 1, 1]
        from auditoria_fp.r1cs_binario import serializar_wtns
        datos = serializar_wtns(P, 32, testigo)
        with self.assertRaises(Exception):
            auditar_tutte_coloracion_r1cs(
                bytes.fromhex(self.sellada["r1cs_hex"]),
                self.sellada["sym"].encode("utf-8"), datos)

    def test_auditoria_exige_sym(self):
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_tutte_coloracion_r1cs(
                bytes.fromhex(self.sellada["r1cs_hex"]), None,
                bytes.fromhex(self.sellada["wtns_hex"]))

    def test_auditoria_rechaza_r1cs_truncado(self):
        datos = bytes.fromhex(self.sellada["r1cs_hex"])[:-8]
        with self.assertRaises(Exception):
            auditar_tutte_coloracion_r1cs(
                datos, self.sellada["sym"].encode("utf-8"),
                bytes.fromhex(self.sellada["wtns_hex"]))


class TestCliColoracion(unittest.TestCase):
    """Rutas de linea de comandos de ``--auditar-tutte-coloracion-r1cs``."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_coloracion_r1cs_bn254(True)
        cls.forjable = construir_tutte_coloracion_r1cs_bn254(False)

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.temporal = self._temporal.name

    def tearDown(self):
        self._temporal.cleanup()

    def _rutas(self, prefijo, modulo):
        return _escribir_modulo(self.temporal, prefijo, modulo)

    def _argumentos(self, rutas):
        return ["--auditar-tutte-coloracion-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]]

    def test_sellada_rc0(self):
        rutas = self._rutas("sellada", self.sellada)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 0, salida)
        self.assertIn("coloracion_propia_valida", salida)

    def test_forjable_rc2(self):
        rutas = self._rutas("forjable", self.forjable)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 2, salida)
        self.assertIn("vulnerable_coloracion_monocromatica", salida)
        self.assertIn("coloracion forjada", salida)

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
        self.assertEqual(datos["clasificacion"], "coloracion_propia_valida")
        self.assertEqual(datos["rc"], 0)
        self.assertEqual(datos["coloraciones_propias"]["q_5"], 120)

    def test_json_forjable(self):
        rutas = self._rutas("json_forjable", self.forjable)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 2, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"],
                         "vulnerable_coloracion_monocromatica")
        self.assertTrue(datos["hay_forja"])
        self.assertEqual(datos["num_aristas_muertas"], 6)


class TestReciboV21(unittest.TestCase):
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

    def test_seccion_nueva_presente(self):
        self.assertIn("tutte_coloracion", self.recibo)
        bloque = self.recibo["tutte_coloracion"]
        self.assertEqual(set(bloque), {"teoria", "r1cs"})
        self.assertEqual({entrada["nombre"] for entrada in bloque["r1cs"]},
                         set(NOMBRES))

    def test_teoria_coincide_con_auditoria(self):
        self.assertEqual(self.recibo["tutte_coloracion"]["teoria"],
                         auditar_tutte_coloracion())

    def test_r1cs_coincide_con_construccion(self):
        self.assertEqual(self.recibo["tutte_coloracion"]["r1cs"],
                         construir_tutte_coloracion())

    def test_secciones_previas_intactas(self):
        for clave in ("simanzik_whitney", "tutte_y_flujos_fp",
                      "energia_red", "thomson_malla", "flujo_malla",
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
                         json_canonico(construir_recibo()))

    def test_texto_verificador_define_v21(self):
        for nombre in ("v21_verificar_tutte_coloracion",
                       "v21_verificar_teoria",
                       "v21_verificar_r1cs",
                       "v21_auditar_esperado"):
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

    def test_verificador_rechaza_cromatico_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_coloracion"]["teoria"]["grafos"]["K4"][
            "cromatico"][3][1] = 2
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_dualidad_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_coloracion"]["teoria"]["dualidad"]["C3"][
            "identidad"] = False
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, alterado)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_forja_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_coloracion"]["r1cs"][1]
        entrada["resultado"]["residuos_forjado"]["colores"] = [1, 2, 1, 1]
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_r1cs_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_coloracion"]["r1cs"][0]
        hex_actual = entrada["modulo"]["r1cs_hex"]
        entrada["modulo"]["r1cs_hex"] = (
            hex_actual[:-2] + ("00" if hex_actual[-2:] != "00" else "01"))
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_retrocompatibilidad_v20(self):
        anterior = copy.deepcopy(self.recibo)
        del anterior["tutte_coloracion"]
        del anterior["tutte_fiabilidad"]
        del anterior["tutte_conectividad"]
        del anterior["tutte_flujos_sin_ceros"]
        del anterior["tutte_flujo_sin_ceros_r1cs"]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v20"
        anterior["version"] = "2.0.0"
        anterior = sellar(anterior)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, anterior)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)


class TestCacheRecibo(unittest.TestCase):
    """H_ZK_43: cache determinista del recibo de solo lectura."""

    def test_copia_identica(self):
        self.assertEqual(recibo_cacheado(), construir_recibo())

    def test_mutacion_no_contamina(self):
        primero = recibo_cacheado()
        primero["casos"][0]["nombre"] = "mutado"
        segundo = recibo_cacheado()
        self.assertNotEqual(segundo["casos"][0]["nombre"], "mutado")

    def test_devuelve_objetos_distintos(self):
        primero = recibo_cacheado()
        segundo = recibo_cacheado()
        self.assertIsNot(primero, segundo)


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


CLAVES = {"K4": "K4", "C3": "C3", "B3": "B3", "K13": "K13", "L3": "L3",
          "C4": "C4", "W": "W", "P": "Pata"}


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


def _comparar_tutte(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        if _parsear_polinomio(fila[1], ("x", "y")) != {
                (i, j): c for i, j, c in informe["polinomio"]}:
            raise AssertionError("%s: T_G no coincide" % clave)
        valores = [int(celda) for celda in fila[2:8]]
        if valores != [informe["T_1_1"], informe["T_2_1"],
                       informe["T_1_2"], informe["T_2_0"],
                       informe["T_0_2"], informe["tutte_flujos_F_p"]]:
            raise AssertionError("%s: evaluaciones no coinciden" % clave)
    if set(claves) != {"K4", "C3", "B3", "K13", "L3"}:
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_cromatico(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        if _parsear_polinomio(fila[1], ("q",)) != {
                (exponente,): coeficiente
                for exponente, coeficiente in informe["cromatico"]}:
            raise AssertionError("%s: P_G no coincide" % clave)
        if [int(celda) for celda in fila[2:6]] != [
                informe["evaluaciones"][q] for q in "2345"]:
            raise AssertionError("%s: evaluaciones no coinciden" % clave)
        if int(fila[6]) != informe["numero_cromatico"]:
            raise AssertionError("%s: chi no coincide" % clave)
    if set(claves) != {"K4", "C3", "B3", "K13", "C4", "W", "Pata"}:
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_dualidad(filas, dualidad):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = dualidad[clave]
        esperado = {(exponente,): coeficiente
                    for exponente, coeficiente in informe["cromatico"]}
        if _parsear_polinomio(fila[1], ("q",)) != esperado:
            raise AssertionError("%s: P_G no coincide" % clave)
        if _parsear_polinomio(fila[2], ("q",)) != esperado:
            raise AssertionError("%s: q*F_dual no coincide" % clave)
        if fila[3] != "sí":
            raise AssertionError("%s: la identidad no se declara" % clave)
    if set(claves) != {"K4", "C3", "K13", "C4", "W"}:
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


class TestGuardiaDocumental(unittest.TestCase):
    """H_ZK_43: las tablas de README y TEORIA coinciden con el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.textos = {}
        for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md"):
            with open(os.path.join(RAIZ, nombre), "r",
                      encoding="utf-8") as f:
                cls.textos[nombre] = f.read()

    def test_tabla_de_tutte(self):
        grafos = self.recibo["tutte_y_flujos_fp"]["teoria"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "F_G(5)")
            _comparar_tutte(filas, grafos)

    def test_tabla_cromatica(self):
        grafos = self.recibo["tutte_coloracion"]["teoria"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "\\chi(G)")
            _comparar_cromatico(filas, grafos)

    def test_tabla_de_dualidad(self):
        dualidad = self.recibo["tutte_coloracion"]["teoria"]["dualidad"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Identidad")
            _comparar_dualidad(filas, dualidad)

    def test_tabla_de_variantes_r1cs(self):
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_coloracion"]["r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Monocromáticas")
            self.assertEqual(len(filas), 2, nombre)
            for fila in filas:
                resultado = entradas[fila[0].strip("`")]
                self.assertEqual(int(fila[1]), resultado["n_wires"], nombre)
                self.assertEqual(int(fila[2]), resultado["n_constraints"],
                                 nombre)
                self.assertEqual(fila[3], "sí" if resultado["bezout_sellado"]
                                 else "no", nombre)
                self.assertEqual(fila[5], "sí" if resultado["hay_forja"]
                                 else "no", nombre)
                self.assertEqual(fila[6].strip("`"),
                                 resultado["clasificacion"], nombre)
                self.assertEqual(int(fila[7]), resultado["rc"], nombre)

    def test_guardia_detecta_deriva(self):
        grafos = self.recibo["tutte_coloracion"]["teoria"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "\\chi(G)")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][2] = "999"
            with self.assertRaises(AssertionError):
                _comparar_cromatico(alteradas, grafos)
            alteradas = [list(fila) for fila in filas]
            alteradas[0][1] = "q^4-6q^3+11q^2-7q"
            with self.assertRaises(AssertionError):
                _comparar_cromatico(alteradas, grafos)


if __name__ == "__main__":
    unittest.main()
