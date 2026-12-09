"""Pruebas de H_ZK_50 (partición de Potts/Fortuin-Kasteleyn), H_ZK_51
(orientaciones acíclicas de ``K4`` sobre R1CS) y H_ZK_52 (auditoría por
lotes).

Cubren el polinomio ``Z_G(q,v)`` por enumeración de subconjuntos y por
sustitución desde la forma cerrada de Tutte, la identidad cromática
``Z_G(k,-1)=P_G(k)``, las evaluaciones de Ising, el circuito de DAG sellado
con doce booleanas de holgura y su variante forjable con ciclo, la
auditoría por lotes con resumen consolidado y SARIF, las rutas de línea de
comandos, la guardia anti-deriva documental y la retrocompatibilidad con
``recibo-v23``.
"""

import ast
import copy
import json
import os
import re
import shutil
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
                                tutte_dag_aciclico_r1cs_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_TUTTE_DAG_ACICLICO, construir_tutte_dag_aciclico)
from auditoria_fp.kit_auditoria import (  # noqa: E402
    auditar_lote_r1cs, exportar_kit_auditoria)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    ORIENTACIONES_ACICLICAS_K4, auditar_tutte_dag_aciclico_r1cs,
    construir_tutte_dag_aciclico_r1cs_bn254)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, json_canonico, sellar, sha256_canonico,
    verificar_recibo)
from auditoria_fp.tutte import (  # noqa: E402
    GRAFOS_POTTS_FK, POTTS_FK_CANONICOS, POTTS_FK_EVALUACIONES,
    VALORES_POTTS_FK, auditar_tutte_potts_fk, potts_fk_polinomio)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
NOMBRES = ("tutte_dag_aciclico_sellada_bn254",
           "tutte_dag_aciclico_forjable_bn254")
CABLES = (
    ["one"]
    + ["o%d" % indice for indice in range(6)]
    + ["u%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
    + ["d%d%d" % (indice, bit)
       for indice in range(6) for bit in (0, 1)]
)
ARISTAS = [(0, 1, 0), (0, 2, 1), (0, 3, 2),
           (1, 2, 3), (1, 3, 4), (2, 3, 5)]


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
    return auditar_tutte_dag_aciclico_r1cs(
        bytes.fromhex(modulo["r1cs_hex"]),
        modulo["sym"].encode("utf-8"),
        bytes.fromhex(modulo["wtns_hex"]))


class TestPottsTeoria(unittest.TestCase):
    """H_ZK_50: partición de Potts/Fortuin-Kasteleyn desde Tutte."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_tutte_potts_fk()
        cls.grafos = cls.teoria["grafos"]

    def test_metodo_y_valores(self):
        self.assertEqual(self.teoria["metodo"], "tutte_potts_fk")
        self.assertEqual(self.teoria["valores"],
                         [[q, v] for q, v in VALORES_POTTS_FK])
        self.assertEqual(set(self.grafos), set(GRAFOS_POTTS_FK))
        self.assertIs(self.teoria["verificado"], True)

    def test_k4_polinomio(self):
        self.assertEqual(self.grafos["K4"]["potts"],
                         [[1, 3, 16], [1, 4, 15], [1, 5, 6], [1, 6, 1],
                          [2, 2, 15], [2, 3, 4], [3, 1, 6], [4, 0, 1]])

    def test_formas_cerradas(self):
        for nombre, coeficientes in POTTS_FK_CANONICOS.items():
            esperado = [[i, j, coeficiente]
                        for (i, j), coeficiente
                        in sorted(coeficientes.items())]
            self.assertEqual(self.grafos[nombre]["potts"], esperado, nombre)

    def test_evaluaciones_canonicas(self):
        for nombre, esperado in POTTS_FK_EVALUACIONES.items():
            self.assertEqual(self.grafos[nombre]["evaluaciones"],
                             esperado, nombre)

    def test_z_uno_uno(self):
        for nombre in GRAFOS_POTTS_FK:
            informe = self.grafos[nombre]
            aristas = informe["aristas"]
            self.assertEqual(informe["evaluaciones"]["1,1"],
                             1 << len(aristas), nombre)

    def test_identidad_bruta(self):
        for nombre, informe in self.grafos.items():
            self.assertIs(informe["identidad_bruta"], True, nombre)

    def test_identidad_tutte(self):
        for nombre, informe in self.grafos.items():
            self.assertIs(informe["identidad_tutte"], True, nombre)
            self.assertEqual(informe["evaluaciones"],
                             informe["evaluaciones_tutte"], nombre)

    def test_identidad_cromatica(self):
        for nombre, informe in self.grafos.items():
            self.assertIs(informe["identidad_cromatica"], True, nombre)
            for k in (2, 3, 4):
                self.assertEqual(informe["evaluaciones"]["%d,-1" % k],
                                 informe["evaluaciones_cromaticas"][str(k)],
                                 (nombre, k))

    def test_ising(self):
        self.assertEqual(self.grafos["K4"]["ising"],
                         {"2,1": 216, "2,2": 1728})
        self.assertEqual(self.grafos["C3"]["ising"],
                         {"2,1": 28, "2,2": 72})
        self.assertEqual(self.grafos["K13"]["ising"],
                         {"2,1": 54, "2,2": 128})

    def test_conexos_k4(self):
        k4 = self.grafos["K4"]
        self.assertEqual(k4["conexos_por_aristas"],
                         [[3, 16], [4, 15], [5, 6], [6, 1]])
        self.assertEqual(k4["total_conexos"], 38)
        self.assertEqual(k4["fiabilidad_medio"], [19, 32])
        self.assertEqual(Fraction(*k4["fiabilidad_medio"]),
                         Fraction(38, 64))

    def test_polinomio_publico(self):
        self.assertEqual(potts_fk_polinomio("K4"),
                         self.grafos["K4"]["potts"])
        self.assertEqual(potts_fk_polinomio("C3"),
                         [[1, 2, 3], [1, 3, 1], [2, 1, 3], [3, 0, 1]])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.teoria))


class TestDagR1CS(unittest.TestCase):
    """H_ZK_51: orientaciones acíclicas de K4 en R1CS binario."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_dag_aciclico_r1cs_bn254(True)
        cls.forjable = construir_tutte_dag_aciclico_r1cs_bn254(False)
        cls.r_sellada = _auditar(cls.sellada)
        cls.r_forjable = _auditar(cls.forjable)

    def test_sellada_cables_y_restricciones(self):
        self.assertEqual(self.sellada["n_wires"], 27)
        self.assertEqual(self.sellada["n_constraints"], 32)

    def test_forjable_cables_y_restricciones(self):
        self.assertEqual(self.forjable["n_wires"], 27)
        self.assertEqual(self.forjable["n_constraints"], 20)

    def test_nombres_de_cables(self):
        self.assertEqual(self.sellada["nombres"], CABLES)
        self.assertEqual(list(self.r_sellada["cables"].keys()), CABLES)

    def test_aristas(self):
        self.assertEqual([list(arista) for arista in ARISTAS],
                         self.r_sellada["aristas"])

    def test_testigo_valido(self):
        self.assertEqual(self.r_sellada["witness_original"],
                         self.sellada["testigo"])
        self.assertEqual(self.r_sellada["orientaciones_originales"],
                         [1] * 6)
        self.assertEqual(self.r_sellada["potenciales_originales"],
                         [0, 1, 2, 3])
        self.assertEqual(self.r_sellada["holguras_originales"],
                         [0, 1, 2, 0, 1, 0])

    def test_sellada_clasifica_correcta(self):
        self.assertEqual(self.r_sellada["clasificacion"],
                         "dag_aciclico_certificado")
        self.assertEqual(self.r_sellada["rc"], 0)
        self.assertIs(self.r_sellada["booleanos_o_u"], True)
        self.assertIs(self.r_sellada["booleanos_d"], True)
        self.assertIs(self.r_sellada["monotonia_valida"], True)
        self.assertIs(self.r_sellada["orientacion_aciclica"], True)
        self.assertIs(self.r_sellada["sellos_presentes"], True)
        self.assertIs(self.r_sellada["certificado_dag_aciclico"], True)
        self.assertIs(self.r_sellada["hay_forja"], False)
        self.assertIsNone(self.r_sellada["testigo_forjado"])

    def test_sellada_doce_sellos(self):
        sellos = self.r_sellada["sellos_holgura"]
        self.assertEqual(set(sellos), {"e%d" % i for i in range(6)})
        for indice, sello in sellos.items():
            self.assertIs(sello["sellado"], True)
            numero = int(indice[1:])
            self.assertEqual(set(sello["bits"]),
                             {"d%d0" % numero, "d%d1" % numero})
            for bit in sello["bits"].values():
                self.assertIs(bit["sellado"], True)
                self.assertIs(bit["en_generadores"], True)

    def test_orientaciones_aciclicas(self):
        self.assertEqual(ORIENTACIONES_ACICLICAS_K4, 24)
        self.assertEqual(self.r_sellada["orientaciones_aciclicas"], 24)
        self.assertEqual(self.r_sellada["tutte_k4_2_0"], 24)
        self.assertIs(self.r_sellada["orientaciones_iguales_tutte"], True)

    def test_forjable_clasifica_forja(self):
        self.assertEqual(self.r_forjable["clasificacion"],
                         "vulnerable_dag_con_ciclo")
        self.assertEqual(self.r_forjable["rc"], 2)
        self.assertIs(self.r_forjable["sellos_presentes"], False)
        self.assertIs(self.r_forjable["certificado_dag_aciclico"], False)
        self.assertIs(self.r_forjable["hay_forja"], True)
        self.assertEqual(self.r_forjable["num_holguras_negativas"], 6)

    def test_forjable_ciclo(self):
        residuos = self.r_forjable["residuos_forjado"]
        self.assertEqual(residuos["orientaciones"], [1, 0, 1, 1, 1, 1])
        self.assertEqual(residuos["potenciales"], [0, 0, 0, 0])
        self.assertEqual(residuos["holguras"], [P - 1] * 6)
        self.assertIs(residuos["monotonia_valida"], True)
        self.assertIs(residuos["orientacion_aciclica"], False)
        self.assertIs(self.r_forjable["forjado_satisface_r1cs"], True)

    def test_wtns_forjado_reparsea(self):
        self.assertIs(self.r_forjable["forjado_reparsea"], True)
        self.assertIsInstance(self.r_forjable["wtns_forjado_sha256"], str)
        self.assertIsNotNone(self.r_forjable["wtns_forjado_hex"])

    def test_fixture_coincide(self):
        fixture = {entrada["nombre"]: entrada
                   for entrada in construir_tutte_dag_aciclico()}
        self.assertEqual(set(fixture), NOMBRES_TUTTE_DAG_ACICLICO)
        self.assertEqual(set(fixture), set(NOMBRES))
        for nombre in NOMBRES:
            self.assertIs(fixture[nombre]["verificado"], True)

    def test_casos_coinciden(self):
        casos = {caso["nombre"]: caso
                 for caso in tutte_dag_aciclico_r1cs_bn254()}
        self.assertEqual(set(casos), set(NOMBRES))
        sellada = casos["tutte_dag_aciclico_sellada_bn254"]
        self.assertEqual(sellada["rc_esperado"], 0)
        self.assertEqual(sellada["n_constraints_esperado"], 32)
        forjable = casos["tutte_dag_aciclico_forjable_bn254"]
        self.assertEqual(forjable["rc_esperado"], 2)
        self.assertEqual(forjable["n_constraints_esperado"], 20)

    def test_auditoria_rechaza_r1cs_truncado(self):
        with self.assertRaises(ValueError):
            auditar_tutte_dag_aciclico_r1cs(
                bytes.fromhex(self.sellada["r1cs_hex"])[:-8],
                self.sellada["sym"].encode("utf-8"),
                bytes.fromhex(self.sellada["wtns_hex"]))


class TestCliDag(unittest.TestCase):
    """Rutas de línea de comandos de ``--auditar-tutte-dag-aciclico-r1cs``."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_dag_aciclico_r1cs_bn254(True)
        cls.forjable = construir_tutte_dag_aciclico_r1cs_bn254(False)

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.temporal = self._temporal.name

    def tearDown(self):
        self._temporal.cleanup()

    def _argumentos(self, rutas):
        return ["--auditar-tutte-dag-aciclico-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]]

    def test_sellada_rc0(self):
        rutas = _escribir_modulo(self.temporal, "sellada", self.sellada)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 0, salida)
        self.assertIn("dag_aciclico_certificado", salida)

    def test_forjable_rc2(self):
        rutas = _escribir_modulo(self.temporal, "forjable", self.forjable)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 2, salida)
        self.assertIn("vulnerable_dag_con_ciclo", salida)
        self.assertIn("holguras negativas", salida)

    def test_r1cs_corrupto_rc1(self):
        rutas = _escribir_modulo(self.temporal, "corrupto", self.sellada)
        with open(rutas["r1cs"], "wb") as f:
            f.write(b"r1cs-corrupto")
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 1, salida)
        self.assertIn("RC 1", salida)

    def test_json_sellado(self):
        rutas = _escribir_modulo(self.temporal, "json_sellada", self.sellada)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 0, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"],
                         "dag_aciclico_certificado")
        self.assertEqual(datos["orientaciones_aciclicas"], 24)
        self.assertIs(datos["sellos_presentes"], True)

    def test_json_forjable(self):
        rutas = _escribir_modulo(self.temporal, "json_forjable",
                                 self.forjable)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 2, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"], "vulnerable_dag_con_ciclo")
        self.assertIs(datos["hay_forja"], True)
        self.assertEqual(datos["num_holguras_negativas"], 6)


class TestLoteR1CS(unittest.TestCase):
    """H_ZK_52: auditoría por lotes y resumen consolidado."""

    @classmethod
    def setUpClass(cls):
        cls._temporal = tempfile.TemporaryDirectory()
        cls.base = cls._temporal.name
        cls.kit = os.path.join(cls.base, "kit")
        exportar_kit_auditoria(cls.kit)
        cls.fixtures = os.path.join(cls.kit, "fixtures")

    @classmethod
    def tearDownClass(cls):
        cls._temporal.cleanup()

    def test_lote_del_kit(self):
        salida = os.path.join(self.base, "informe")
        resumen = auditar_lote_r1cs(self.fixtures, salida)
        self.assertEqual(resumen["rc"], 2)
        self.assertEqual([entrada["rc"] for entrada in resumen["fixtures"]],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])
        self.assertEqual(resumen["totales"], {"total": 18, "certificados": 9,
                                              "vulnerables": 9, "invalidos": 0})
        self.assertEqual(
            {entrada["familia"] for entrada in resumen["fixtures"]},
            {"flujo", "dag", "bipolar", "calibre", "flujo_v4",
                          "ciclos_f2", "biciclos_f2", "aciclico_k4", "laplaciano"})
        self.assertEqual([entrada["ruta"] for entrada in resumen["fixtures"]],
                         ["fixture_%d.r1cs" % i for i in range(18)])
        self.assertTrue(os.path.isfile(os.path.join(salida, "lote.json")))
        self.assertTrue(os.path.isfile(os.path.join(salida, "lote.sarif")))

    def test_lote_determinista(self):
        salida_a = os.path.join(self.base, "lote_a")
        salida_b = os.path.join(self.base, "lote_b")
        auditar_lote_r1cs(self.fixtures, salida_a)
        auditar_lote_r1cs(self.fixtures, salida_b)
        proceso = subprocess.run(
            ["diff", "-r", salida_a, salida_b],
            capture_output=True, text=True)
        self.assertEqual(proceso.returncode, 0,
                         proceso.stdout + proceso.stderr)

    def test_lote_sarif(self):
        salida = os.path.join(self.base, "sarif")
        auditar_lote_r1cs(self.fixtures, salida)
        with open(os.path.join(salida, "lote.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        self.assertEqual(sarif["version"], "2.1.0")
        resultados = sarif["runs"][0]["results"]
        self.assertEqual(len(resultados), 18)
        self.assertEqual([resultado["properties"]["rc"]
                          for resultado in resultados],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])
        self.assertEqual([resultado["locations"][0]["physicalLocation"]
                          ["artifactLocation"]["uri"]
                          for resultado in resultados],
                         ["fixture_%d.r1cs" % i for i in range(18)])

    def test_lote_json(self):
        salida = os.path.join(self.base, "json")
        auditar_lote_r1cs(self.fixtures, salida)
        with open(os.path.join(salida, "lote.json"),
                  encoding="utf-8") as f:
            lote = json.load(f)
        self.assertEqual(lote["esquema"],
                         "auditoria-circuitos-fp/lote-v211")
        self.assertEqual(lote["version"], "2.14.0")
        self.assertEqual(lote["metodo"], "auditoria_lote_r1cs")
        self.assertIs(lote["verificado"], True)
        for entrada in lote["fixtures"]:
            self.assertEqual(len(entrada["r1cs_sha256"]), 64)

    def _copiar(self, destino, indices):
        os.makedirs(destino, exist_ok=True)
        for nuevo, indice in enumerate(indices):
            for extension in ("r1cs", "sym", "wtns"):
                shutil.copyfile(
                    os.path.join(self.fixtures,
                                 "fixture_%d.%s" % (indice, extension)),
                    os.path.join(destino, "caso_%d.%s" % (nuevo, extension)))

    def test_lote_certificado_rc0(self):
        certificados = os.path.join(self.base, "certificados")
        self._copiar(certificados, [0, 2])
        resumen = auditar_lote_r1cs(certificados,
                                    os.path.join(self.base, "salida_rc0"))
        self.assertEqual(resumen["rc"], 0)
        self.assertEqual(resumen["totales"]["vulnerables"], 0)

    def test_lote_incompleto_rc1(self):
        incompletos = os.path.join(self.base, "incompletos")
        os.makedirs(incompletos, exist_ok=True)
        shutil.copyfile(os.path.join(self.fixtures, "fixture_0.r1cs"),
                        os.path.join(incompletos, "huerfano.r1cs"))
        resumen = auditar_lote_r1cs(incompletos,
                                    os.path.join(self.base, "salida_rc1"))
        self.assertEqual(resumen["rc"], 1)
        self.assertEqual(resumen["fixtures"][0]["rc"], 1)
        self.assertEqual(resumen["fixtures"][0]["clasificacion"],
                         "entrada_incompleta")

    def test_lote_corrupto_rc1(self):
        corruptos = os.path.join(self.base, "corruptos")
        self._copiar(corruptos, [0])
        with open(os.path.join(corruptos, "caso_0.r1cs"), "wb") as f:
            f.write(b"r1cs-corrupto")
        resumen = auditar_lote_r1cs(corruptos,
                                    os.path.join(self.base, "salida_rc1b"))
        self.assertEqual(resumen["rc"], 1)
        self.assertEqual(resumen["fixtures"][0]["clasificacion"],
                         "entrada_invalida")

    def test_lote_directorio_inexistente(self):
        with self.assertRaises(ValueError):
            auditar_lote_r1cs(os.path.join(self.base, "no_existe"),
                              os.path.join(self.base, "salida_x"))


class TestCliLote(unittest.TestCase):
    """Rutas de línea de comandos de ``--auditar-lote-r1cs``."""

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.temporal = self._temporal.name
        self.kit = os.path.join(self.temporal, "kit")
        exportar_kit_auditoria(self.kit)
        self.fixtures = os.path.join(self.kit, "fixtures")

    def tearDown(self):
        self._temporal.cleanup()

    def test_lote_rc2(self):
        salida = os.path.join(self.temporal, "informe")
        rc, texto = _ejecutar_cli(
            ["--auditar-lote-r1cs", self.fixtures, "--salida-dir", salida],
            self.temporal)
        self.assertEqual(rc, 2, texto)
        self.assertIn("codigos [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2]", texto)
        self.assertTrue(os.path.isfile(os.path.join(salida, "lote.json")))

    def test_lote_json(self):
        salida = os.path.join(self.temporal, "informe_json")
        rc, texto = _ejecutar_cli(
            ["--auditar-lote-r1cs", self.fixtures, "--salida-dir", salida,
             "--json"], self.temporal)
        self.assertEqual(rc, 2, texto)
        datos = json.loads(texto)
        self.assertEqual(datos["rc"], 2)
        self.assertEqual(len(datos["fixtures"]), 18)


class TestReciboV24(unittest.TestCase):
    """Recibo ``recibo-v214``, retrocompatibilidad y verificador autónomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.14.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.14.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v214")

    def test_seccion_potts_presente(self):
        bloque = self.recibo["tutte_potts_fk"]
        self.assertEqual(set(bloque),
                         {"metodo", "valores", "grafos", "verificado"})
        self.assertEqual(set(bloque["grafos"]), set(GRAFOS_POTTS_FK))

    def test_seccion_dag_presente(self):
        bloque = self.recibo["tutte_dag_aciclico_r1cs"]
        self.assertIsInstance(bloque, list)
        self.assertEqual(len(bloque), 2)
        self.assertEqual({entrada["nombre"] for entrada in bloque},
                         set(NOMBRES))

    def test_potts_coincide(self):
        self.assertEqual(self.recibo["tutte_potts_fk"],
                         auditar_tutte_potts_fk())

    def test_dag_coincide(self):
        self.assertEqual(self.recibo["tutte_dag_aciclico_r1cs"],
                         construir_tutte_dag_aciclico())

    def test_secciones_previas_intactas(self):
        for clave in ("tutte_flujos_sin_ceros",
                      "tutte_flujo_sin_ceros_r1cs", "tutte_fiabilidad",
                      "tutte_conectividad", "tutte_coloracion"):
            self.assertIn(clave, self.recibo)

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_texto_verificador_define_v24(self):
        for nombre in ("v24_verificar_tutte_potts_fk",
                       "v24_verificar_tutte_dag_aciclico_r1cs",
                       "v24_teoria_potts_esperada",
                       "v24_auditar_dag_esperado"):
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

    def test_verificador_rechaza_potts_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_potts_fk"]["grafos"]["K4"][
            "evaluaciones"]["2,1"] = 0
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, alterado)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_dag_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_dag_aciclico_r1cs"][0]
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

    def test_verificador_rechaza_resultado_dag_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_dag_aciclico_r1cs"][1]["resultado"][
            "num_holguras_negativas"] = 0
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, alterado)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_retrocompatibilidad_v23(self):
        anterior = copy.deepcopy(self.recibo)
        del anterior["tutte_potts_fk"]
        del anterior["tutte_dag_aciclico_r1cs"]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v23"
        anterior["version"] = "2.3.0"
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


def _comparar_potts(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        if _parsear_polinomio(fila[1], ("q", "v")) != {
                (i, j): coeficiente
                for i, j, coeficiente in informe["potts"]}:
            raise AssertionError("%s: Z_G(q,v) no coincide" % clave)
        valores = [int(celda) for celda in fila[2:8]]
        if valores != [informe["evaluaciones"][clave_k]
                       for clave_k in ("1,1", "2,-1", "3,-1", "4,-1",
                                       "2,1", "2,2")]:
            raise AssertionError("%s: evaluaciones no coinciden" % clave)
    if set(claves) != set(GRAFOS_POTTS_FK):
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_dag(filas, entradas):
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
        if tuple(int(x) for x in re.findall(r"\d+", fila[4])) != tuple(
                resultado["orientaciones_originales"]):
            raise AssertionError("%s: orientacion no coincide" % nombre)
        if tuple(int(x) for x in re.findall(r"\d+", fila[5])) != tuple(
                resultado["potenciales_originales"]):
            raise AssertionError("%s: potenciales no coinciden" % nombre)
        if int(fila[6]) != resultado["orientaciones_aciclicas"]:
            raise AssertionError("%s: aciclicas no coinciden" % nombre)
        if fila[7].strip("`") != resultado["clasificacion"]:
            raise AssertionError("%s: clasificacion no coincide" % nombre)
        if int(fila[8]) != resultado["rc"]:
            raise AssertionError("%s: RC no coincide" % nombre)
    if set(nombres) != set(NOMBRES):
        raise AssertionError("faltan o sobran casos: %r" % sorted(nombres))


class TestGuardiaDocumentalV24(unittest.TestCase):
    """H_ZK_50..H_ZK_52: tablas nuevas de README y TEORIA contra el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.textos = {}
        for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md"):
            with open(os.path.join(RAIZ, nombre), "r",
                      encoding="utf-8") as f:
                cls.textos[nombre] = f.read()

    def test_tabla_de_potts(self):
        grafos = self.recibo["tutte_potts_fk"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Z_G(q,v)")
            _comparar_potts(filas, grafos)

    def test_tabla_de_dag(self):
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_dag_aciclico_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Acíclicas")
            _comparar_dag(filas, entradas)

    def test_guardia_detecta_deriva(self):
        grafos = self.recibo["tutte_potts_fk"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Z_G(q,v)")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][2] = "999"
            with self.assertRaises(AssertionError):
                _comparar_potts(alteradas, grafos)
            alteradas = [list(fila) for fila in filas]
            alteradas[0][1] = "q^2"
            with self.assertRaises(AssertionError):
                _comparar_potts(alteradas, grafos)
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_dag_aciclico_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Acíclicas")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][6] = "23"
            with self.assertRaises(AssertionError):
                _comparar_dag(alteradas, entradas)


if __name__ == "__main__":
    unittest.main()
