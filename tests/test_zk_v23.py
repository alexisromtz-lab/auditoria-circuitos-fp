"""Pruebas de H_ZK_47 (flujos sin ceros sobre ``Z_k``), H_ZK_48 (flujo
mod 4 de K4 sobre R1CS) y H_ZK_49 (kit portatil de auditoria B2B).

Cubren el polinomio de flujos sin ceros ``F_G(k)`` por fuerza bruta y por la
identidad de Tutte ``F_G(k) = (-1)^{|E|-|V|+1} T_G(0, 1-k)`` sobre los seis
grafos canonicos, la dualidad ``P_K4(k) = k F_K4(k)``, el circuito de flujo
mod 4 de ``K4`` sellado con ``(1 - f_{e,0})(1 - f_{e,1}) = 0`` y su variante
forjable con flujo nulo, el kit B2B autocontenido y determinista, las rutas de
linea de comandos, la guardia anti-deriva documental y la
retrocompatibilidad con ``recibo-v22``.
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
                                tutte_flujo_sin_ceros_r1cs_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_LAPLACIANO_K4_R1CS,
    NOMBRES_TUTTE_ACICLICO_K4_R1CS, NOMBRES_TUTTE_BICICLOS_F2,
    NOMBRES_TUTTE_BIPOLAR,
    NOMBRES_TUTTE_CALIBRE, NOMBRES_TUTTE_CICLOS_F2,
    NOMBRES_TUTTE_DAG_ACICLICO,
    NOMBRES_TUTTE_FLUJO_SIN_CEROS, NOMBRES_TUTTE_FLUJO_V4,
    construir_tutte_dag_aciclico, construir_tutte_flujo_sin_ceros)
from auditoria_fp.kit_auditoria import (  # noqa: E402
    ESQUEMA_KIT, exportar_kit_auditoria, verificar_kit_auditoria)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    auditar_tutte_flujo_sin_ceros_r1cs,
    construir_tutte_flujo_sin_ceros_r1cs_bn254)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, json_canonico, sellar,
    sha256_canonico, verificar_recibo)
from auditoria_fp.tutte import (  # noqa: E402
    FLUJOS_SIN_CEROS_CANONICOS, GRAFOS_FLUJOS_SIN_CEROS,
    VALORES_FLUJOS_SIN_CEROS, auditar_tutte_flujos_sin_ceros,
    flujos_sin_ceros_polinomio)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
NOMBRES = ("tutte_flujo_sin_ceros_sellada_bn254",
           "tutte_flujo_sin_ceros_forjable_bn254")
CABLES = (
    ["one"]
    + ["f%d%d" % (indice, bit)
       for indice in range(6) for bit in (0, 1)]
    + ["qp%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
    + ["qm%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
)
EVALUACIONES = {
    "K4": [0, 0, 6, 24],
    "C3": [1, 2, 3, 4],
    "C4": [1, 2, 3, 4],
    "K13": [0, 0, 0, 0],
    "W": [0, 2, 6, 12],
    "Pata": [0, 0, 0, 0],
}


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
    return auditar_tutte_flujo_sin_ceros_r1cs(
        bytes.fromhex(modulo["r1cs_hex"]),
        modulo["sym"].encode("utf-8"),
        bytes.fromhex(modulo["wtns_hex"]))


class TestFlujosTeoria(unittest.TestCase):
    """H_ZK_47: flujos sin ceros sobre ``Z_k`` desde Tutte."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_tutte_flujos_sin_ceros()
        cls.grafos = cls.teoria["grafos"]

    def test_metodo_y_valores(self):
        self.assertEqual(self.teoria["metodo"], "tutte_flujos_sin_ceros")
        self.assertEqual(self.teoria["variable"], "k")
        self.assertEqual(self.teoria["valores"], [2, 3, 4, 5])
        self.assertEqual(set(self.grafos), set(GRAFOS_FLUJOS_SIN_CEROS))
        self.assertIs(self.teoria["verificado"], True)

    def test_valores_canonicos(self):
        self.assertEqual(VALORES_FLUJOS_SIN_CEROS, (2, 3, 4, 5))

    def test_k4_flujos(self):
        self.assertEqual(self.grafos["K4"]["flujos"],
                         [[0, -6], [1, 11], [2, -6], [3, 1]])
        self.assertEqual(self.grafos["K4"]["evaluaciones"],
                         {"2": 0, "3": 0, "4": 6, "5": 24})

    def test_formas_cerradas(self):
        for nombre, coeficientes in FLUJOS_SIN_CEROS_CANONICOS.items():
            esperado = [[exponente, coeficiente]
                        for exponente, coeficiente
                        in sorted(coeficientes.items())]
            self.assertEqual(self.grafos[nombre]["flujos"], esperado, nombre)

    def test_evaluaciones_canonicas(self):
        for nombre, esperado in EVALUACIONES.items():
            valores = [self.grafos[nombre]["evaluaciones"][str(k)]
                       for k in VALORES_FLUJOS_SIN_CEROS]
            self.assertEqual(valores, esperado, nombre)

    def test_identidad_bruta(self):
        for nombre, informe in self.grafos.items():
            self.assertIs(informe["identidad_bruta"], True, nombre)

    def test_identidad_tutte(self):
        for nombre, informe in self.grafos.items():
            self.assertIs(informe["identidad_tutte"], True, nombre)
            self.assertEqual(informe["componentes"],
                             self.grafos[nombre]["componentes"], nombre)

    def test_dualidad_k4(self):
        dualidad = self.teoria["dualidad_k4"]
        self.assertEqual(dualidad["P_K4"],
                         [[1, -6], [2, 11], [3, -6], [4, 1]])
        self.assertEqual(dualidad["k_F_K4"], dualidad["P_K4"])
        self.assertIs(dualidad["identidad"], True)
        self.assertEqual(dualidad["evaluaciones"]["4"],
                         {"P_K4": 24, "k_F_K4": 24})
        self.assertEqual(dualidad["evaluaciones"]["5"],
                         {"P_K4": 120, "k_F_K4": 120})

    def test_polinomio_publico(self):
        self.assertEqual(flujos_sin_ceros_polinomio("K4"),
                         [[0, -6], [1, 11], [2, -6], [3, 1]])
        self.assertEqual(flujos_sin_ceros_polinomio("C3"), [[0, -1], [1, 1]])
        self.assertEqual(flujos_sin_ceros_polinomio("W"),
                         [[0, 2], [1, -3], [2, 1]])
        self.assertEqual(flujos_sin_ceros_polinomio("Pata"), [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.teoria))


class TestFlujoR1CS(unittest.TestCase):
    """H_ZK_48: flujo mod 4 de K4 en R1CS binario."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_flujo_sin_ceros_r1cs_bn254(True)
        cls.forjable = construir_tutte_flujo_sin_ceros_r1cs_bn254(False)
        cls.r_sellada = _auditar(cls.sellada)
        cls.r_forjable = _auditar(cls.forjable)

    def test_sellada_veintinueve_cables_y_treinta_y_ocho_restricciones(self):
        self.assertEqual(self.sellada["n_wires"], 29)
        self.assertEqual(self.sellada["n_constraints"], 38)

    def test_forjable_veintinueve_cables_y_treinta_y_dos_restricciones(self):
        self.assertEqual(self.forjable["n_wires"], 29)
        self.assertEqual(self.forjable["n_constraints"], 32)

    def test_nombres_de_cables(self):
        self.assertEqual(self.sellada["nombres"], CABLES)
        self.assertEqual(list(self.r_sellada["cables"].keys()), CABLES)

    def test_testigo_valido(self):
        self.assertEqual(self.r_sellada["witness_original"],
                         self.sellada["testigo"])
        self.assertEqual(self.r_sellada["flujos_originales"],
                         [1, 2, 1, 3, 2, 1])

    def test_sellada_clasifica_correcta(self):
        self.assertEqual(self.r_sellada["clasificacion"],
                         "flujo_mod4_sin_ceros_certificado")
        self.assertEqual(self.r_sellada["rc"], 0)
        self.assertIs(self.r_sellada["booleanos"], True)
        self.assertIs(self.r_sellada["kcl_mod4_valido"], True)
        self.assertIs(self.r_sellada["flujos_sin_ceros"], True)
        self.assertIs(self.r_sellada["sellos_presentes"], True)
        self.assertIs(self.r_sellada["certificado_flujo_sin_ceros"], True)
        self.assertIs(self.r_sellada["hay_forja"], False)
        self.assertIsNone(self.r_sellada["testigo_forjado"])
        self.assertEqual(self.r_sellada["num_flujos_cero"], 0)

    def test_sellada_seis_sellos(self):
        sellos = self.r_sellada["sellos_no_cero"]
        self.assertEqual(set(sellos), {"e%d" % i for i in range(6)})
        for sello in sellos.values():
            self.assertIs(sello["sellado"], True)
            self.assertIs(sello["en_generadores"], True)

    def test_forjable_clasifica_forja(self):
        self.assertEqual(self.r_forjable["clasificacion"],
                         "vulnerable_flujo_mod4_con_ceros")
        self.assertEqual(self.r_forjable["rc"], 2)
        self.assertIs(self.r_forjable["sellos_presentes"], False)
        self.assertIs(self.r_forjable["certificado_flujo_sin_ceros"], False)
        self.assertIs(self.r_forjable["hay_forja"], True)
        self.assertEqual(self.r_forjable["num_flujos_cero"], 6)

    def test_forjable_flujo_nulo(self):
        residuos = self.r_forjable["residuos_forjado"]
        self.assertEqual(residuos["flujos"], [0, 0, 0, 0, 0, 0])
        self.assertIs(residuos["kcl_mod4_valido"], True)
        self.assertIs(residuos["flujos_sin_ceros"], False)
        self.assertEqual(residuos["aristas_cero"],
                         ["e0", "e1", "e2", "e3", "e4", "e5"])
        self.assertIs(self.r_forjable["forjado_satisface_r1cs"], True)

    def test_wtns_forjado_reparsea(self):
        self.assertIs(self.r_forjable["forjado_reparsea"], True)
        modulo = {"field_size": 32, "p": P}
        self.assertIsInstance(modulo["p"], int)

    def test_fixture_coincide(self):
        fixture = {entrada["nombre"]: entrada
                   for entrada in construir_tutte_flujo_sin_ceros()}
        self.assertEqual(set(fixture),
                         NOMBRES_TUTTE_FLUJO_SIN_CEROS)
        self.assertEqual(set(fixture), set(NOMBRES))
        for nombre in NOMBRES:
            self.assertIs(fixture[nombre]["verificado"], True)

    def test_casos_coinciden(self):
        casos = {caso["nombre"]: caso
                 for caso in tutte_flujo_sin_ceros_r1cs_bn254()}
        self.assertEqual(set(casos), set(NOMBRES))
        sellada = casos["tutte_flujo_sin_ceros_sellada_bn254"]
        self.assertEqual(sellada["flujos_esperados"], [1, 2, 1, 3, 2, 1])
        self.assertEqual(sellada["rc_esperado"], 0)
        self.assertEqual(sellada["n_constraints_esperado"], 38)
        forjable = casos["tutte_flujo_sin_ceros_forjable_bn254"]
        self.assertEqual(forjable["rc_esperado"], 2)
        self.assertEqual(forjable["n_constraints_esperado"], 32)
        self.assertEqual(forjable["flujos_forjados"], [0, 0, 0, 0, 0, 0])

    def test_auditoria_rechaza_flujo_nulo_en_sellada(self):
        # Reconstruir un .wtns forjado y pasarlo a la variante sellada.
        from auditoria_fp.r1cs_binario import (parsear_wtns,
                                               serializar_wtns)
        wtns = parsear_wtns(bytes.fromhex(self.forjable["wtns_hex"]))
        forjado = [1] + [0] * 28
        datos = serializar_wtns(P, 32, forjado)
        with self.assertRaises(ValueError):
            auditar_tutte_flujo_sin_ceros_r1cs(
                bytes.fromhex(self.sellada["r1cs_hex"]),
                self.sellada["sym"].encode("utf-8"), datos)
        self.assertIsInstance(wtns["witness"], list)

    def test_auditoria_rechaza_r1cs_truncado(self):
        with self.assertRaises(ValueError):
            auditar_tutte_flujo_sin_ceros_r1cs(
                bytes.fromhex(self.sellada["r1cs_hex"])[:-8],
                self.sellada["sym"].encode("utf-8"),
                bytes.fromhex(self.sellada["wtns_hex"]))


class TestCliFlujo(unittest.TestCase):
    """Rutas de linea de comandos de ``--auditar-tutte-flujo-sin-ceros-r1cs``."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_flujo_sin_ceros_r1cs_bn254(True)
        cls.forjable = construir_tutte_flujo_sin_ceros_r1cs_bn254(False)

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.temporal = self._temporal.name

    def tearDown(self):
        self._temporal.cleanup()

    def _rutas(self, prefijo, modulo):
        return _escribir_modulo(self.temporal, prefijo, modulo)

    def _argumentos(self, rutas):
        return ["--auditar-tutte-flujo-sin-ceros-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]]

    def test_sellada_rc0(self):
        rutas = self._rutas("sellada", self.sellada)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 0, salida)
        self.assertIn("flujo_mod4_sin_ceros_certificado", salida)

    def test_forjable_rc2(self):
        rutas = self._rutas("forjable", self.forjable)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 2, salida)
        self.assertIn("vulnerable_flujo_mod4_con_ceros", salida)
        self.assertIn("flujo forjado", salida)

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
        self.assertEqual(datos["clasificacion"],
                         "flujo_mod4_sin_ceros_certificado")
        self.assertEqual(datos["rc"], 0)
        self.assertEqual(datos["flujos_originales"], [1, 2, 1, 3, 2, 1])
        self.assertIs(datos["sellos_presentes"], True)

    def test_json_forjable(self):
        rutas = self._rutas("json_forjable", self.forjable)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 2, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"],
                         "vulnerable_flujo_mod4_con_ceros")
        self.assertIs(datos["hay_forja"], True)
        self.assertEqual(datos["num_flujos_cero"], 6)


class TestKitAuditoria(unittest.TestCase):
    """H_ZK_49: kit B2B autocontenido y determinista."""

    @classmethod
    def setUpClass(cls):
        cls._temporal = tempfile.TemporaryDirectory()
        cls.base = cls._temporal.name
        cls.kit = os.path.join(cls.base, "kit")

    @classmethod
    def tearDownClass(cls):
        cls._temporal.cleanup()

    def _exportar(self, destino):
        return exportar_kit_auditoria(destino)

    def test_esquema_kit(self):
        self.assertEqual(ESQUEMA_KIT, "auditoria-circuitos-fp/kit-v211")

    def test_exportacion_determinista(self):
        otro = os.path.join(self.base, "kit_bis")
        resumen_a = self._exportar(self.kit)
        resumen_b = self._exportar(otro)
        self.assertEqual(resumen_a["ancla_sha256sums"],
                         resumen_b["ancla_sha256sums"])
        proceso = subprocess.run(
            ["diff", "-r", self.kit, otro],
            capture_output=True, text=True)
        self.assertEqual(proceso.returncode, 0,
                         proceso.stdout + proceso.stderr)

    def test_ficheros_del_kit(self):
        self._exportar(self.kit)
        for ruta in ("verificar_kit.py", "reporte.json", "reporte.sarif",
                     "lote.json", "lote.sarif", "SHA256SUMS",
                     "fixtures/fixture_0.r1cs", "fixtures/fixture_1.r1cs",
                     "fixtures/fixture_2.r1cs", "fixtures/fixture_3.r1cs",
                     "fixtures/fixture_4.r1cs", "fixtures/fixture_5.r1cs",
                     "fixtures/fixture_6.r1cs", "fixtures/fixture_7.r1cs",
                     "fixtures/fixture_8.r1cs", "fixtures/fixture_9.r1cs",
                     "fixtures/fixture_10.r1cs",
                     "fixtures/fixture_11.r1cs"):
            self.assertTrue(
                os.path.isfile(os.path.join(self.kit, ruta)), ruta)

    def test_verificador_rc0(self):
        self._exportar(self.kit)
        self.assertEqual(verificar_kit_auditoria(self.kit), 0)

    def test_reporte_json(self):
        self._exportar(self.kit)
        with open(os.path.join(self.kit, "reporte.json"),
                  encoding="utf-8") as f:
            reporte = json.load(f)
        self.assertEqual(reporte["esquema"], ESQUEMA_KIT)
        self.assertEqual(reporte["version"], "2.17.0")
        self.assertEqual([entrada["rc"] for entrada in reporte["fixtures"]],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])
        self.assertEqual({entrada["nombre"]
                          for entrada in reporte["fixtures"]},
                         set(NOMBRES) | set(NOMBRES_TUTTE_DAG_ACICLICO)
                         | set(NOMBRES_TUTTE_BIPOLAR)
                         | set(NOMBRES_TUTTE_CALIBRE)
                         | set(NOMBRES_TUTTE_FLUJO_V4)
                         | set(NOMBRES_TUTTE_CICLOS_F2)
                         | set(NOMBRES_TUTTE_BICICLOS_F2)
                         | set(NOMBRES_TUTTE_ACICLICO_K4_R1CS)
                         | set(NOMBRES_LAPLACIANO_K4_R1CS))
        self.assertEqual([entrada["familia"]
                          for entrada in reporte["fixtures"]],
                         ["flujo", "flujo", "dag", "dag",
                          "bipolar", "bipolar", "calibre", "calibre",
                          "flujo_v4", "flujo_v4", "ciclos_f2",
                          "ciclos_f2", "biciclos_f2",
                          "biciclos_f2", "aciclico_k4", "aciclico_k4",
             "laplaciano", "laplaciano"])

    def test_reporte_sarif(self):
        self._exportar(self.kit)
        with open(os.path.join(self.kit, "reporte.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"]), 1)
        resultados = sarif["runs"][0]["results"]
        self.assertEqual([resultado["properties"]["rc"]
                          for resultado in resultados],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])

    def test_lote_json(self):
        self._exportar(self.kit)
        with open(os.path.join(self.kit, "lote.json"),
                  encoding="utf-8") as f:
            lote = json.load(f)
        self.assertEqual(lote["rc"], 2)
        self.assertEqual([entrada["rc"] for entrada in lote["fixtures"]],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])
        self.assertEqual(lote["totales"], {"total": 18, "certificados": 9,
                                           "vulnerables": 9, "invalidos": 0})
        self.assertEqual([entrada["ruta"] for entrada in lote["fixtures"]],
                         ["fixtures/fixture_%d.r1cs" % i
                          for i in range(18)])

    def test_lote_sarif(self):
        self._exportar(self.kit)
        with open(os.path.join(self.kit, "lote.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        self.assertEqual(sarif["version"], "2.1.0")
        resultados = sarif["runs"][0]["results"]
        self.assertEqual([resultado["properties"]["rc"]
                          for resultado in resultados],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])

    def test_mutacion_de_lote_rc1(self):
        mutado = os.path.join(self.base, "kit_lote")
        self._exportar(mutado)
        ruta = os.path.join(mutado, "lote.json")
        with open(ruta, "rb") as f:
            datos = bytearray(f.read())
        datos[0] ^= 1
        with open(ruta, "wb") as f:
            f.write(datos)
        self.assertEqual(verificar_kit_auditoria(mutado), 1)

    def test_mutacion_de_un_byte_rc1(self):
        mutado = os.path.join(self.base, "kit_mutado")
        self._exportar(mutado)
        ruta = os.path.join(mutado, "fixtures", "fixture_0.r1cs")
        with open(ruta, "rb") as f:
            datos = bytearray(f.read())
        datos[0] ^= 1
        with open(ruta, "wb") as f:
            f.write(datos)
        self.assertEqual(verificar_kit_auditoria(mutado), 1)

    def test_mutacion_de_sarif_rc1(self):
        mutado = os.path.join(self.base, "kit_sarif")
        self._exportar(mutado)
        ruta = os.path.join(mutado, "reporte.sarif")
        with open(ruta, "rb") as f:
            datos = bytearray(f.read())
        datos[0] ^= 1
        with open(ruta, "wb") as f:
            f.write(datos)
        self.assertEqual(verificar_kit_auditoria(mutado), 1)

    def test_mutacion_de_suma_rc1(self):
        mutado = os.path.join(self.base, "kit_suma")
        self._exportar(mutado)
        ruta = os.path.join(mutado, "SHA256SUMS")
        with open(ruta, encoding="utf-8") as f:
            texto = f.read()
        with open(ruta, "w", encoding="utf-8", newline="\n") as f:
            f.write(texto.replace("fixture_0.r1cs", "fixture_0.r1c5", 1))
        self.assertEqual(verificar_kit_auditoria(mutado), 1)


class TestCliKit(unittest.TestCase):
    """Rutas de linea de comandos del kit H_ZK_49."""

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.temporal = self._temporal.name

    def tearDown(self):
        self._temporal.cleanup()

    def test_exportar_y_verificar(self):
        destino = os.path.join(self.temporal, "kit")
        rc, salida = _ejecutar_cli(
            ["--exportar-kit-auditoria", "--salida-dir", destino],
            self.temporal)
        self.assertEqual(rc, 0, salida)
        self.assertIn(ESQUEMA_KIT, salida)
        rc, salida = _ejecutar_cli(
            ["--verificar-kit-auditoria", "--dir", destino], self.temporal)
        self.assertEqual(rc, 0, salida)
        self.assertIn("RC 0", salida)

    def test_exportar_sin_directorio_rc1(self):
        rc, salida = _ejecutar_cli(
            ["--exportar-kit-auditoria"], self.temporal)
        self.assertEqual(rc, 1, salida)

    def test_verificar_sin_directorio_rc1(self):
        rc, salida = _ejecutar_cli(
            ["--verificar-kit-auditoria"], self.temporal)
        self.assertEqual(rc, 1, salida)

    def test_verificar_kit_mutado_rc1(self):
        destino = os.path.join(self.temporal, "kit")
        rc, _ = _ejecutar_cli(
            ["--exportar-kit-auditoria", "--salida-dir", destino],
            self.temporal)
        self.assertEqual(rc, 0)
        ruta = os.path.join(destino, "reporte.json")
        with open(ruta, "rb") as f:
            datos = bytearray(f.read())
        datos[0] ^= 1
        with open(ruta, "wb") as f:
            f.write(datos)
        rc, salida = _ejecutar_cli(
            ["--verificar-kit-auditoria", "--dir", destino], self.temporal)
        self.assertEqual(rc, 1, salida)


class TestReciboV23(unittest.TestCase):
    """Recibo ``recibo-v217``, retrocompatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.17.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.17.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v217")

    def test_seccion_flujos_presente(self):
        bloque = self.recibo["tutte_flujos_sin_ceros"]
        self.assertEqual(set(bloque), {"metodo", "variable", "valores",
                                       "grafos", "dualidad_k4",
                                       "verificado"})
        self.assertEqual(set(bloque["grafos"]),
                         set(GRAFOS_FLUJOS_SIN_CEROS))

    def test_seccion_flujo_r1cs_presente(self):
        bloque = self.recibo["tutte_flujo_sin_ceros_r1cs"]
        self.assertIsInstance(bloque, list)
        self.assertEqual(len(bloque), 2)
        self.assertEqual({entrada["nombre"] for entrada in bloque},
                         set(NOMBRES))

    def test_teoria_flujos_coincide(self):
        self.assertEqual(self.recibo["tutte_flujos_sin_ceros"],
                         auditar_tutte_flujos_sin_ceros())

    def test_flujo_r1cs_coincide(self):
        self.assertEqual(self.recibo["tutte_flujo_sin_ceros_r1cs"],
                         construir_tutte_flujo_sin_ceros())

    def test_secciones_previas_intactas(self):
        for clave in ("tutte_coloracion", "tutte_fiabilidad",
                      "tutte_conectividad", "tutte_y_flujos_fp",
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

    def test_texto_verificador_define_v23(self):
        for nombre in ("v23_verificar_tutte_flujos_sin_ceros",
                       "v23_verificar_tutte_flujo_sin_ceros_r1cs",
                       "v23_teoria_flujos_esperada",
                       "v23_auditar_esperado"):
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

    def test_verificador_rechaza_flujos_manipulados(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_flujos_sin_ceros"]["grafos"]["K4"][
            "evaluaciones"]["5"] = 0
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, alterado)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_flujo_r1cs_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_flujo_sin_ceros_r1cs"][0]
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

    def test_verificador_rechaza_resultado_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_flujo_sin_ceros_r1cs"][1]["resultado"][
            "num_flujos_cero"] = 0
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, alterado)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_retrocompatibilidad_v22(self):
        anterior = copy.deepcopy(self.recibo)
        del anterior["tutte_flujos_sin_ceros"]
        del anterior["tutte_flujo_sin_ceros_r1cs"]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v22"
        anterior["version"] = "2.2.0"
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


def _comparar_flujos(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        if _parsear_polinomio(fila[1], ("k",)) != {
                (exponente,): coeficiente
                for exponente, coeficiente in informe["flujos"]}:
            raise AssertionError("%s: F_G(k) no coincide" % clave)
        valores = [int(celda) for celda in fila[2:6]]
        if valores != [informe["evaluaciones"][str(k)]
                       for k in VALORES_FLUJOS_SIN_CEROS]:
            raise AssertionError("%s: evaluaciones no coinciden" % clave)
    if set(claves) != set(GRAFOS_FLUJOS_SIN_CEROS):
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_con_flujo(filas, entradas):
    nombres = []
    for fila in filas:
        nombre = fila[0].strip("`")
        nombres.append(nombre)
        resultado = entradas[nombre]
        if int(fila[1]) != resultado["n_wires"]:
            raise AssertionError("%s: cables no coinciden" % nombre)
        if int(fila[2]) != resultado["n_constraints"]:
            raise AssertionError("%s: restricciones no coinciden" % nombre)
        if fila[3] != ("sí" if resultado["sellos_presentes"] else "no"):
            raise AssertionError("%s: sellos no coinciden" % nombre)
        flujos = [int(x) for x in re.findall(r"\d+", fila[4])]
        if flujos != resultado["flujos_originales"]:
            raise AssertionError("%s: flujos no coinciden" % nombre)
        if fila[5].strip("`") != resultado["clasificacion"]:
            raise AssertionError("%s: clasificacion no coincide" % nombre)
        if int(fila[6]) != resultado["rc"]:
            raise AssertionError("%s: RC no coincide" % nombre)
    if set(nombres) != set(NOMBRES):
        raise AssertionError("faltan o sobran casos: %r" % sorted(nombres))


class TestGuardiaDocumentalV23(unittest.TestCase):
    """H_ZK_47..H_ZK_49: tablas nuevas de README y TEORIA contra el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.textos = {}
        for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md"):
            with open(os.path.join(RAIZ, nombre), "r",
                      encoding="utf-8") as f:
                cls.textos[nombre] = f.read()

    def test_tabla_de_flujos(self):
        grafos = self.recibo["tutte_flujos_sin_ceros"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "F_G(k)")
            _comparar_flujos(filas, grafos)

    def test_tabla_de_flujo_r1cs(self):
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_flujo_sin_ceros_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Sellos")
            _comparar_con_flujo(filas, entradas)

    def test_guardia_detecta_deriva(self):
        grafos = self.recibo["tutte_flujos_sin_ceros"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "F_G(k)")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][2] = "999"
            with self.assertRaises(AssertionError):
                _comparar_flujos(alteradas, grafos)
            alteradas = [list(fila) for fila in filas]
            alteradas[0][1] = "k^3 - 6k^2 + 11k - 7"
            with self.assertRaises(AssertionError):
                _comparar_flujos(alteradas, grafos)


if __name__ == "__main__":
    unittest.main()
