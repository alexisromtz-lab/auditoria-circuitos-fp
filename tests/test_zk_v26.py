"""Pruebas de H_ZK_56 (beta de Crapo como derivada del polinomio cromatico),
H_ZK_57 (fijacion de calibre y maleabilidad de testigos Z2 sobre K4) y
H_ZK_58 (perfil estructural y familia de maleabilidad en el kit B2B).

Cubren la identidad ``beta(G) = (-1)^{|V|-2} (P_G/lambda)'(1)`` frente al
coeficiente de Tutte en las seis graficas canonicas, la
contraccion-delecion en cada arista ordinaria, la dualidad plana, la cota
``T_G(2,0) >= |V| beta(G)`` y la equivalencia con la 2-conexion; el circuito
de calibre que pasa de dos modelos bipolares a uno solo, el testigo
permutado que lo rompe sin la fila de calibre, el perfil estructural del kit
(``beta_1`` del grafo cable-restriccion), las rutas de linea de comandos, la
guardia anti-deriva documental y la retrocompatibilidad con ``recibo-v25``.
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
                                tutte_calibre_r1cs_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_TUTTE_CALIBRE, construir_tutte_calibre)
from auditoria_fp.kit_auditoria import (  # noqa: E402
    ESQUEMA_KIT, ESQUEMA_LOTE, FAMILIAS_FALLA_KIT, FIXTURES_KIT,
    auditar_lote_r1cs, exportar_kit_auditoria, verificar_kit_auditoria)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    MODELOS_CALIBRE_MALEABLE, MODELOS_CALIBRE_RIGIDA,
    NOMBRES_TUTTE_CALIBRE_R1CS, FormatoR1CSInvalido, FormatoWtnsInvalido,
    auditar_tutte_calibre_r1cs,
    construir_tutte_calibre_maleabilidad_r1cs_bn254)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, json_canonico, sellar, sha256_canonico,
    verificar_recibo)
from auditoria_fp.tutte import (  # noqa: E402
    ARISTAS_ORDINARIAS_CANONICAS, BETA_CRAPO_CANONICOS,
    DUAL_NODOS_CANONICOS, GRAFOS_GREENE_ZASLAVSKY,
    auditar_tutte_greene_zaslavsky, beta_derivada)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
NOMBRES_CALIBRE = ("tutte_calibre_sellada_bn254",
                   "tutte_calibre_maleable_bn254")
CABLES = NOMBRES_TUTTE_CALIBRE_R1CS
T20 = {"K4": 24, "C3": 6, "C4": 14, "K13": 8, "W": 18, "Pata": 72}
PERFILES_KIT = {
    "tutte_flujo_sin_ceros_sellada_bn254": (29, 38, 52),
    "tutte_flujo_sin_ceros_forjable_bn254": (29, 32, 40),
    "tutte_dag_aciclico_sellada_bn254": (27, 32, 42),
    "tutte_dag_aciclico_forjable_bn254": (27, 20, 30),
    "tutte_bipolar_sellada_bn254": (31, 42, 57),
    "tutte_bipolar_forjable_bn254": (31, 34, 44),
    "tutte_calibre_sellada_bn254": (33, 45, 63),
    "tutte_calibre_maleable_bn254": (33, 42, 57),
    "tutte_flujo_v4_blindado_bn254": (21, 34, 44),
    "tutte_flujo_v4_cero_permitido_bn254": (21, 33, 42),
    "tutte_ciclos_f2_blindado_bn254": (11, 14, 16),
    "tutte_ciclos_f2_subrestringido_bn254": (11, 11, 13),
    "tutte_biciclos_f2_blindado_bn254": (14, 20, 28),
    "tutte_biciclos_f2_subrestringido_bn254": (14, 18, 24),
    "tutte_aciclico_k4_blindado_bn254": (7, 10, 12),
    "tutte_aciclico_k4_con_ciclo_bn254": (7, 9, 9),
    "laplaciano_k4_blindado_bn254": (5, 5, 13),
    "laplaciano_k4_sin_calibre_bn254": (5, 4, 12),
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
    return auditar_tutte_calibre_r1cs(
        bytes.fromhex(modulo["r1cs_hex"]),
        modulo["sym"].encode("utf-8"),
        bytes.fromhex(modulo["wtns_hex"]))


class TestGreeneZaslavsky(unittest.TestCase):
    """H_ZK_56: beta como derivada del polinomio cromatico."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_tutte_greene_zaslavsky()
        cls.grafos = cls.teoria["grafos"]

    def test_metodo_y_grafos(self):
        self.assertEqual(self.teoria["metodo"], "tutte_greene_zaslavsky")
        self.assertIs(self.teoria["verificado"], True)
        self.assertEqual(set(self.grafos), set(GRAFOS_GREENE_ZASLAVSKY))
        self.assertTrue(_sin_float(self.teoria))

    def test_beta_canonico(self):
        for nombre in GRAFOS_GREENE_ZASLAVSKY:
            self.assertEqual(self.grafos[nombre]["beta_derivada"],
                             BETA_CRAPO_CANONICOS[nombre])
            self.assertEqual(beta_derivada(nombre),
                             BETA_CRAPO_CANONICOS[nombre])

    def test_derivada_y_signo(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(
                informe["beta_derivada"],
                informe["signo"] * informe["derivada_reducida"])
            self.assertEqual(
                informe["beta_derivada"],
                informe["signo"]
                * sum(exponente * coeficiente for exponente, coeficiente
                      in informe["cromatico"]
                      if exponente >= 1))

    def test_cromatico_monico_y_homogeneo(self):
        for nombre, informe in self.grafos.items():
            exponentes = [exponente for exponente, _
                          in informe["cromatico"]]
            self.assertEqual(exponentes,
                             list(range(1, informe["nodos"] + 1)), nombre)
            self.assertEqual(informe["cromatico"][-1][1], 1, nombre)
        self.assertEqual(self.grafos["K4"]["cromatico"],
                         [[1, -6], [2, 11], [3, -6], [4, 1]])

    def test_beta_coincide_con_tutte(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(informe["beta_tutte"],
                             BETA_CRAPO_CANONICOS[nombre])
            self.assertEqual(informe["beta_tutte_dual"],
                             BETA_CRAPO_CANONICOS[nombre])
            self.assertIs(informe["beta_coincide"], True, nombre)

    def test_contraccion_delecion(self):
        for nombre, informe in self.grafos.items():
            self.assertIs(informe["contraccion_delecion_valida"], True,
                          nombre)
            self.assertEqual(len(informe["contraccion_delecion"]),
                             ARISTAS_ORDINARIAS_CANONICAS[nombre])
            for entrada in informe["contraccion_delecion"]:
                self.assertEqual(
                    entrada["suma"], informe["beta_derivada"], nombre)
                self.assertIs(entrada["identidad"], True, nombre)
        self.assertEqual(self.grafos["K13"]["contraccion_delecion"], [])

    def test_dualidad_plana(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(informe["dual_nodos"],
                             DUAL_NODOS_CANONICOS[nombre])
            self.assertEqual(len(informe["dual_aristas"]),
                             len(informe["aristas"]))
            self.assertEqual(informe["beta_dual"],
                             informe["beta_derivada"], nombre)
            self.assertIs(informe["dualidad_valida"], True, nombre)
        self.assertEqual(self.grafos["Pata"]["dual_origen"], "explicito")
        self.assertEqual(self.grafos["K4"]["dual_origen"], "rotacion")

    def test_cota_y_dos_conexion(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(informe["tutte_2_0"], T20[nombre])
            self.assertEqual(informe["cota"],
                             informe["nodos"] * informe["beta_derivada"])
            self.assertIs(informe["cota_valida"], True, nombre)
            self.assertIs(informe["equivalencia_dos_conexo"], True, nombre)
            self.assertEqual(informe["beta_positivo"],
                             informe["beta_derivada"] > 0)
        for nombre in ("K4", "C3", "C4", "W"):
            self.assertIs(self.grafos[nombre]["dos_conexo"], True)
        for nombre in ("K13", "Pata"):
            self.assertIs(self.grafos[nombre]["dos_conexo"], False)
            self.assertEqual(self.grafos[nombre]["beta_derivada"], 0)


class TestCalibreTeoria(unittest.TestCase):
    """H_ZK_57: calibre rigido frente al testigo maleable."""

    @classmethod
    def setUpClass(cls):
        cls.rigida = construir_tutte_calibre_maleabilidad_r1cs_bn254(True)
        cls.maleable = construir_tutte_calibre_maleabilidad_r1cs_bn254(
            False)
        cls.r_rigida = _auditar(cls.rigida)
        cls.r_maleable = _auditar(cls.maleable)

    def test_cables_y_restricciones(self):
        self.assertEqual(tuple(NOMBRES_TUTTE_CALIBRE_R1CS), tuple(CABLES))
        self.assertEqual(len(CABLES), 33)
        self.assertEqual(CABLES[-2:], ("delta0", "delta1"))
        self.assertEqual(self.rigida["n_wires"], 33)
        self.assertEqual(self.rigida["n_constraints"], 45)
        self.assertEqual(self.maleable["n_wires"], 33)
        self.assertEqual(self.maleable["n_constraints"], 42)
        self.assertEqual(self.rigida["nombres"], list(CABLES))
        self.assertEqual(len(self.rigida["testigo"]), 33)
        self.assertEqual(len(self.maleable["testigo"]), 33)

    def test_testigos_canonicos(self):
        self.assertEqual(
            self.rigida["testigo"],
            [1] + [1] * 6 + [0, 0, 1, 0, 0, 1, 1, 1]
            + [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0]
            + [0, 0, 0, 1] + [0, 0])
        self.assertEqual(
            self.maleable["testigo"],
            [1] + [1, 1, 1, 0, 1, 1] + [0, 0, 0, 1, 1, 0, 1, 1]
            + [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
            + [0, 1, 0, 0] + [0, 0])

    def test_rigida_certifica(self):
        r = self.r_rigida
        self.assertEqual(r["metodo"], "auditoria_tutte_calibre_r1cs")
        self.assertEqual(r["p"], P)
        self.assertEqual(r["n_wires"], 33)
        self.assertEqual(r["n_constraints"], 45)
        self.assertEqual(r["orientaciones_originales"], [1] * 6)
        self.assertEqual(r["potenciales_originales"], [0, 1, 2, 3])
        self.assertEqual(r["holguras_originales"], [0, 1, 2, 0, 1, 0])
        self.assertEqual(r["deltas_originales"], [0, 0])
        self.assertIs(r["booleanos_delta"], True)
        self.assertEqual(r["calibre"],
                         {"booleana_delta0": True,
                          "booleana_delta1": True,
                          "lineal_u2_menos_u1": True})
        self.assertIs(r["calibre_presente"], True)
        self.assertEqual(r["calibre_residuo"], 0)
        self.assertIs(r["calibre_valido"], True)
        self.assertEqual(r["n_modelos"], MODELOS_CALIBRE_RIGIDA)
        self.assertEqual(r["n_modelos"], 1)
        self.assertEqual(r["n_modelos_esperados"], 1)
        self.assertIs(r["testigo_canonico"], True)
        self.assertIs(r["certificado_calibre"], True)
        self.assertEqual(r["familia_falla"], "ninguna")
        self.assertEqual(r["clasificacion"], "calibre_certificado")
        self.assertEqual(r["rc"], 0)
        self.assertIs(r["verificado"], True)
        self.assertTrue(_sin_float(r))

    def test_maleable_rompe(self):
        r = self.r_maleable
        self.assertEqual(r["n_wires"], 33)
        self.assertEqual(r["n_constraints"], 42)
        self.assertEqual(r["orientaciones_originales"], [1, 1, 1, 0, 1, 1])
        self.assertEqual(r["potenciales_originales"], [0, 2, 1, 3])
        self.assertEqual(r["holguras_originales"], [1, 0, 2, 0, 0, 1])
        self.assertIs(r["calibre_presente"], False)
        self.assertEqual(r["calibre"],
                         {"booleana_delta0": False,
                          "booleana_delta1": False,
                          "lineal_u2_menos_u1": False})
        self.assertIs(r["calibre_valido"], False)
        self.assertEqual(r["n_modelos"], MODELOS_CALIBRE_MALEABLE)
        self.assertEqual(r["n_modelos"], 2)
        self.assertEqual(r["n_modelos_esperados"], 2)
        self.assertIs(r["testigo_canonico"], False)
        self.assertIs(r["certificado_calibre"], False)
        self.assertEqual(r["familia_falla"], "calibre_maleable")
        self.assertEqual(r["clasificacion"],
                         "vulnerable_calibre_maleable")
        self.assertEqual(r["rc"], 2)

    def test_modelos_enumera_dos_orientaciones(self):
        self.assertEqual(self.r_rigida["modelos_rigidos"],
                         [[1, 1, 1, 1, 1, 1]])
        self.assertEqual(sorted(self.r_maleable["modelos_maleables"]),
                         [[1, 1, 1, 0, 1, 1], [1, 1, 1, 1, 1, 1]])
        self.assertEqual(self.r_maleable["n_modelos"],
                         len(self.r_maleable["testigos_modelos"]))
        for modelo in self.r_maleable["testigos_modelos"]:
            self.assertEqual(set(modelo),
                             {"orientaciones", "potenciales", "holguras",
                              "delta"})

    def test_satisfaccion_de_ambos(self):
        self.assertEqual(self.r_rigida["fuentes"], [0])
        self.assertEqual(self.r_rigida["sumideros"], [3])
        self.assertIs(self.r_rigida["bipolar_0_3"], True)
        self.assertIs(self.r_rigida["orientacion_aciclica"], True)
        self.assertIs(self.r_maleable["bipolar_0_3"], True)

    def test_sym_invalido(self):
        modulo = dict(self.rigida)
        modulo["sym"] = modulo["sym"].replace("delta0", "deltaX")
        with self.assertRaises(FormatoR1CSInvalido):
            _auditar(modulo)

    def test_testigo_manipulado(self):
        modulo = dict(self.rigida)
        testigo = list(self.rigida["testigo"])
        testigo[-1] = 1
        from auditoria_fp.r1cs_binario import serializar_wtns
        modulo["wtns_hex"] = serializar_wtns(P, 32, testigo).hex()
        with self.assertRaises(FormatoWtnsInvalido):
            _auditar(modulo)

    def test_fixtures_de_casos(self):
        entradas = {entrada["nombre"]: entrada
                    for entrada in todas_calibre()}
        self.assertEqual(set(entradas), set(NOMBRES_CALIBRE))
        r = entradas["tutte_calibre_sellada_bn254"]
        self.assertIs(r["blindada"], True)
        self.assertEqual(r["n_wires_esperado"], 33)
        self.assertEqual(r["n_constraints_esperado"], 45)
        self.assertEqual(r["n_modelos_esperados"], 1)
        self.assertEqual(r["rc_esperado"], 0)
        r = entradas["tutte_calibre_maleable_bn254"]
        self.assertIs(r["blindada"], False)
        self.assertEqual(r["n_constraints_esperado"], 42)
        self.assertEqual(r["n_modelos_esperados"], 2)
        self.assertEqual(r["rc_esperado"], 2)

    def test_constructor_coincide_con_casos(self):
        construidas = construir_tutte_calibre()
        self.assertEqual(len(construidas), 2)
        self.assertEqual({entrada["nombre"] for entrada in construidas},
                         set(NOMBRES_CALIBRE))
        self.assertEqual({entrada["nombre"] for entrada in construidas},
                         set(NOMBRES_TUTTE_CALIBRE))


def todas_calibre():
    """Wrapper para ejercitar tambien ``casos.tutte_calibre_r1cs_bn254``."""
    return tutte_calibre_r1cs_bn254()


class TestCliCalibre(unittest.TestCase):
    """Rutas de linea de comandos de ``--auditar-tutte-calibre-r1cs``."""

    @classmethod
    def setUpClass(cls):
        cls.rigida = construir_tutte_calibre_maleabilidad_r1cs_bn254(True)
        cls.maleable = construir_tutte_calibre_maleabilidad_r1cs_bn254(
            False)

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.temporal = self._temporal.name

    def tearDown(self):
        self._temporal.cleanup()

    def _argumentos(self, rutas):
        return ["--auditar-tutte-calibre-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]]

    def test_rigida_rc0(self):
        rutas = _escribir_modulo(self.temporal, "rigida", self.rigida)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 0, salida)
        self.assertIn("calibre_certificado", salida)
        self.assertIn("calibre presente: True; residuo: 0; valido: True",
                      salida)
        self.assertIn("modelos: 1 (esperados 1); testigo canonico: True",
                      salida)

    def test_maleable_rc2(self):
        rutas = _escribir_modulo(self.temporal, "maleable", self.maleable)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 2, salida)
        self.assertIn("vulnerable_calibre_maleable", salida)
        self.assertIn("modelos: 2 (esperados 2); testigo canonico: False",
                      salida)

    def test_json(self):
        rutas = _escribir_modulo(self.temporal, "json", self.maleable)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 2, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"],
                         "vulnerable_calibre_maleable")
        self.assertEqual(datos["familia_falla"], "calibre_maleable")
        self.assertEqual(datos["deltas_originales"], [0, 0])
        self.assertEqual(datos["n_modelos"], 2)
        self.assertIs(datos["calibre_presente"], False)

    def test_r1cs_corrupto_rc1(self):
        rutas = _escribir_modulo(self.temporal, "roto", self.rigida)
        with open(rutas["r1cs"], "wb") as f:
            f.write(b"r1cs-calibre-corrupto")
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 1, salida)

    def test_sin_sym_rc1(self):
        rutas = _escribir_modulo(self.temporal, "sin_sym", self.rigida)
        rc, salida = _ejecutar_cli(
            ["--auditar-tutte-calibre-r1cs", rutas["r1cs"],
             "--wtns", rutas["wtns"]], self.temporal)
        self.assertEqual(rc, 2, salida)
        self.assertIn("requiere --sym y --wtns", salida)


class TestKitV26(unittest.TestCase):
    """H_ZK_58: perfil estructural y familia de maleabilidad en el kit."""

    @classmethod
    def setUpClass(cls):
        cls._temporal = tempfile.TemporaryDirectory()
        cls.base = cls._temporal.name
        cls.kit = os.path.join(cls.base, "kit")
        cls.exportacion = exportar_kit_auditoria(cls.kit)
        cls.fixtures = os.path.join(cls.kit, "fixtures")

    @classmethod
    def tearDownClass(cls):
        cls._temporal.cleanup()

    def test_exportacion(self):
        self.assertEqual(self.exportacion["esquema"], ESQUEMA_KIT)
        self.assertEqual(self.exportacion["version"], "2.13.0")
        self.assertEqual(ESQUEMA_KIT, "auditoria-circuitos-fp/kit-v211")
        self.assertEqual(ESQUEMA_LOTE, "auditoria-circuitos-fp/lote-v211")
        self.assertEqual(len(self.exportacion["fixtures"]), 18)
        self.assertEqual(len(FIXTURES_KIT), 18)
        self.assertEqual(
            [fixture["familia_falla"]
             for fixture in self.exportacion["fixtures"]],
            list(FAMILIAS_FALLA_KIT))

    def test_verificador_rc0(self):
        self.assertEqual(verificar_kit_auditoria(self.kit), 0)

    def test_doble_exportacion_identica(self):
        segundo = os.path.join(self.base, "kit_b")
        exportar_kit_auditoria(segundo)
        proceso = subprocess.run(["diff", "-r", self.kit, segundo],
                                 capture_output=True, text=True)
        self.assertEqual(proceso.returncode, 0,
                         proceso.stdout + proceso.stderr)

    def test_ficheros_del_kit(self):
        for indice in range(18):
            for extension in ("r1cs", "sym", "wtns"):
                ruta = "fixtures/fixture_%d.%s" % (indice, extension)
                self.assertTrue(
                    os.path.isfile(os.path.join(self.kit, ruta)), ruta)
        with open(os.path.join(self.kit, "SHA256SUMS"),
                  encoding="utf-8") as f:
            lineas = [linea for linea in f.read().splitlines() if linea]
        self.assertEqual(len(lineas), 58)

    def test_reporte_json(self):
        with open(os.path.join(self.kit, "reporte.json"),
                  encoding="utf-8") as f:
            reporte = json.load(f)
        self.assertEqual(reporte["esquema"], ESQUEMA_KIT)
        self.assertEqual(reporte["version"], "2.13.0")
        self.assertEqual([entrada["rc"] for entrada in reporte["fixtures"]],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])
        self.assertEqual([entrada["familia"] for entrada in reporte["fixtures"]],
                         list(familia for familia in
                              ("flujo", "flujo", "dag", "dag",
                               "bipolar", "bipolar", "calibre",
                               "calibre", "flujo_v4", "flujo_v4",
                               "ciclos_f2", "ciclos_f2",
                               "biciclos_f2", "biciclos_f2",
                               "aciclico_k4", "aciclico_k4",
                               "laplaciano", "laplaciano")))
        for entrada in reporte["fixtures"]:
            perfil = entrada["perfil_estructural"]
            self.assertEqual(set(perfil),
                             {"cables", "restricciones", "beta1"})
            self.assertEqual(
                (perfil["cables"], perfil["restricciones"],
                 perfil["beta1"]),
                PERFILES_KIT[entrada["nombre"]])
            self.assertEqual(perfil["cables"], entrada["n_wires"])
            self.assertEqual(perfil["restricciones"],
                             entrada["n_constraints"])
        calibre = [entrada for entrada in reporte["fixtures"]
                   if entrada["familia"] == "calibre"]
        self.assertEqual([entrada["familia_falla"] for entrada in calibre],
                         ["ninguna", "maleabilidad_calibre_z2"])

    def test_reporte_sarif(self):
        with open(os.path.join(self.kit, "reporte.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        self.assertEqual(sarif["version"], "2.1.0")
        resultados = sarif["runs"][0]["results"]
        self.assertEqual(len(resultados), 18)
        self.assertEqual([resultado["properties"]["rc"]
                          for resultado in resultados],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])
        for resultado in resultados:
            self.assertIn("perfil_estructural", resultado["properties"])

    def test_lote_json_y_sarif(self):
        salida = os.path.join(self.base, "json")
        auditar_lote_r1cs(self.fixtures, salida)
        with open(os.path.join(salida, "lote.json"),
                  encoding="utf-8") as f:
            lote = json.load(f)
        self.assertEqual(lote["esquema"], ESQUEMA_LOTE)
        self.assertEqual(lote["version"], "2.13.0")
        self.assertEqual(lote["rc"], 2)
        self.assertEqual(lote["totales"], {"total": 18, "certificados": 9,
                                           "vulnerables": 9, "invalidos": 0})
        self.assertEqual([entrada["rc"] for entrada in lote["fixtures"]],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])
        self.assertEqual(
            [entrada["familia_falla"] for entrada in lote["fixtures"]],
            list(FAMILIAS_FALLA_KIT))
        for indice, entrada in enumerate(lote["fixtures"]):
            nombre = FIXTURES_KIT[indice][0]
            self.assertEqual(entrada["nombre"],
                             "fixture_%d" % indice)
            perfil = entrada["perfil_estructural"]
            self.assertEqual(
                (perfil["cables"], perfil["restricciones"],
                 perfil["beta1"]),
                PERFILES_KIT[nombre])
        with open(os.path.join(salida, "lote.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        resultados = sarif["runs"][0]["results"]
        self.assertEqual(len(resultados), 18)
        self.assertEqual(
            [resultado["properties"]["familia_falla"]
             for resultado in resultados],
            list(FAMILIAS_FALLA_KIT))

    def test_mutacion_de_fixture_rc1(self):
        mutado = os.path.join(self.base, "kit_mutado")
        exportar_kit_auditoria(mutado)
        ruta = os.path.join(mutado, "fixtures", "fixture_6.r1cs")
        with open(ruta, "rb") as f:
            datos = bytearray(f.read())
        datos[-1] ^= 1
        with open(ruta, "wb") as f:
            f.write(datos)
        self.assertEqual(verificar_kit_auditoria(mutado), 1)

    def test_mutacion_de_perfil_rc1(self):
        mutado = os.path.join(self.base, "kit_perfil")
        exportar_kit_auditoria(mutado)
        ruta = os.path.join(mutado, "reporte.json")
        with open(ruta, encoding="utf-8") as f:
            reporte = json.load(f)
        reporte["fixtures"][6]["perfil_estructural"]["beta1"] = 64
        with open(ruta, "w", encoding="utf-8", newline="\n") as f:
            f.write(json_canonico(reporte))
        self.assertEqual(verificar_kit_auditoria(mutado), 1)


class TestReciboV26(unittest.TestCase):
    """Recibo ``recibo-v213``, retrocompatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.13.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.13.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v213")

    def test_secciones_nuevas(self):
        self.assertEqual(set(self.recibo["tutte_greene_zaslavsky"]),
                         {"metodo", "grafos", "verificado"})
        self.assertEqual(
            set(self.recibo["tutte_greene_zaslavsky"]["grafos"]),
            set(GRAFOS_GREENE_ZASLAVSKY))
        bloque = self.recibo["tutte_calibre_maleabilidad_r1cs"]
        self.assertEqual(len(bloque), 2)
        self.assertEqual({entrada["nombre"] for entrada in bloque},
                         set(NOMBRES_CALIBRE))

    def test_greene_coincide(self):
        self.assertEqual(self.recibo["tutte_greene_zaslavsky"],
                         auditar_tutte_greene_zaslavsky())

    def test_calibre_coincide(self):
        self.assertEqual(self.recibo["tutte_calibre_maleabilidad_r1cs"],
                         construir_tutte_calibre())

    def test_secciones_previas_intactas(self):
        for clave in ("tutte_beta_bipolar", "tutte_bipolar_r1cs",
                      "tutte_potts_fk", "tutte_dag_aciclico_r1cs",
                      "tutte_flujos_sin_ceros", "tutte_flujo_sin_ceros_r1cs",
                      "tutte_coloracion", "circuitos_binarios"):
            self.assertIn(clave, self.recibo)

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_texto_verificador_define_v26(self):
        for nombre in ("v26_verificar_tutte_greene_zaslavsky",
                       "v26_verificar_tutte_calibre_maleabilidad_r1cs",
                       "v26_teoria_greene_esperada",
                       "v26_auditar_calibre_esperado",
                       "v26_restricciones_calibre_esperadas"):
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
            rutas = self._escribir_verificador(temporal, self.recibo)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)

    def test_verificador_rechaza_greene_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_greene_zaslavsky"]["grafos"]["K4"][
            "beta_derivada"] = 3
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_cromatico_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_greene_zaslavsky"]["grafos"]["C4"][
            "cromatico"][0][1] = -4
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_calibre_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_calibre_maleabilidad_r1cs"][1]
        entrada["resultado"]["n_modelos"] = 1
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_un_byte_del_modulo(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_calibre_maleabilidad_r1cs"][0]
        hex_actual = entrada["modulo"]["r1cs_hex"]
        entrada["modulo"]["r1cs_hex"] = (
            hex_actual[:-2] + ("00" if hex_actual[-2:] != "00" else "01"))
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_retrocompatibilidad_v25(self):
        anterior = copy.deepcopy(self.recibo)
        del anterior["tutte_greene_zaslavsky"]
        del anterior["tutte_calibre_maleabilidad_r1cs"]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v25"
        anterior["version"] = "2.5.0"
        anterior = sellar(anterior)
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, anterior)
            rc, salida = _ejecutar(*rutas)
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


def _comparar_greene(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        if int(fila[1]) != informe["beta_derivada"]:
            raise AssertionError("%s: beta no coincide" % clave)
        if int(fila[2]) != informe["derivada_reducida"]:
            raise AssertionError("%s: derivada no coincide" % clave)
        if int(fila[3]) != informe["signo"]:
            raise AssertionError("%s: signo no coincide" % clave)
        if int(fila[4]) != len(informe["aristas_ordinarias"]):
            raise AssertionError("%s: ordinarias no coinciden" % clave)
        if int(fila[5]) != informe["dual_nodos"]:
            raise AssertionError("%s: caras del dual no coinciden" % clave)
        if int(fila[6]) != informe["beta_dual"]:
            raise AssertionError("%s: beta dual no coincide" % clave)
        if int(fila[7]) != informe["tutte_2_0"]:
            raise AssertionError("%s: T(2,0) no coincide" % clave)
        if int(fila[8]) != informe["cota"]:
            raise AssertionError("%s: cota no coincide" % clave)
        if fila[9] != ("sí" if informe["dos_conexo"] else "no"):
            raise AssertionError("%s: 2-conexion no coincide" % clave)
    if set(claves) != set(GRAFOS_GREENE_ZASLAVSKY):
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_cromatico(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        coeficientes = tuple(int(valor)
                             for valor in re.findall(r"-?\d+", fila[1]))
        esperado = tuple(coeficiente
                         for _, coeficiente in grafos[clave]["cromatico"])
        if coeficientes != esperado:
            raise AssertionError("%s: cromatico no coincide" % clave)
    if set(claves) != set(GRAFOS_GREENE_ZASLAVSKY):
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_calibre(filas, entradas):
    nombres = []
    for fila in filas:
        nombre = fila[0].strip("`")
        nombres.append(nombre)
        resultado = entradas[nombre]
        if int(fila[1]) != resultado["n_wires"]:
            raise AssertionError("%s: cables no coinciden" % nombre)
        if int(fila[2]) != resultado["n_constraints"]:
            raise AssertionError("%s: restricciones no coinciden" % nombre)
        if int(fila[3]) != resultado["n_modelos"]:
            raise AssertionError("%s: modelos no coinciden" % nombre)
        if fila[4] != ("sí" if resultado["calibre_presente"] else "no"):
            raise AssertionError("%s: calibre no coincide" % nombre)
        if int(fila[5]) != resultado["rc"]:
            raise AssertionError("%s: RC no coincide" % nombre)
        if fila[6].strip("`") != resultado["clasificacion"]:
            raise AssertionError("%s: clasificacion no coincide" % nombre)
    if set(nombres) != set(NOMBRES_CALIBRE):
        raise AssertionError("faltan o sobran casos: %r" % sorted(nombres))


def _comparar_perfil(filas, fixtures):
    nombres = []
    for fila in filas:
        nombre = fila[0].strip("`")
        nombres.append(nombre)
        fixture = fixtures[nombre]
        perfil = fixture["perfil_estructural"]
        if fila[1] != fixture["familia"]:
            raise AssertionError("%s: familia no coincide" % nombre)
        if int(fila[2]) != perfil["cables"]:
            raise AssertionError("%s: cables no coinciden" % nombre)
        if int(fila[3]) != perfil["restricciones"]:
            raise AssertionError("%s: restricciones no coinciden" % nombre)
        if int(fila[4]) != perfil["beta1"]:
            raise AssertionError("%s: beta1 no coincide" % nombre)
        if fila[5].strip("`") != fixture["familia_falla"]:
            raise AssertionError("%s: familia de falla no coincide" % nombre)
        if int(fila[6]) != fixture["rc"]:
            raise AssertionError("%s: RC no coincide" % nombre)
    if not set(nombres) <= set(fixtures):
        raise AssertionError("faltan fixtures documentados: %r"
                             % sorted(set(nombres) - set(fixtures)))


class TestGuardiaDocumentalV26(unittest.TestCase):
    """H_ZK_56..H_ZK_58: tablas nuevas de README y TEORIA contra el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.textos = {}
        for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md"):
            with open(os.path.join(RAIZ, nombre), "r",
                      encoding="utf-8") as f:
                cls.textos[nombre] = f.read()
        cls._temporal = tempfile.TemporaryDirectory()
        cls.kit = os.path.join(cls._temporal.name, "kit")
        exportar_kit_auditoria(cls.kit)
        with open(os.path.join(cls.kit, "reporte.json"),
                  encoding="utf-8") as f:
            cls.fixtures_kit = {entrada["nombre"]: entrada
                                for entrada in json.load(f)["fixtures"]}

    @classmethod
    def tearDownClass(cls):
        cls._temporal.cleanup()

    def test_tabla_de_greene(self):
        grafos = self.recibo["tutte_greene_zaslavsky"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Derivada crom")
            _comparar_greene(filas, grafos)

    def test_tabla_de_cromatico(self):
        grafos = self.recibo["tutte_greene_zaslavsky"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Coeficientes de")
            _comparar_cromatico(filas, grafos)

    def test_tabla_de_calibre(self):
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_calibre_maleabilidad_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Calibre R1CS")
            _comparar_calibre(filas, entradas)

    def test_tabla_de_perfil(self):
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Perfil estructural")
            _comparar_perfil(filas, self.fixtures_kit)

    def test_guardia_detecta_deriva(self):
        grafos = self.recibo["tutte_greene_zaslavsky"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Derivada crom")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][1] = "3"
            with self.assertRaises(AssertionError):
                _comparar_greene(alteradas, grafos)
            alteradas = [list(fila) for fila in filas]
            alteradas[0][5] = "5"
            with self.assertRaises(AssertionError):
                _comparar_greene(alteradas, grafos)
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_calibre_maleabilidad_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Calibre R1CS")
            alteradas = [list(fila) for fila in filas]
            alteradas[1][3] = "1"
            with self.assertRaises(AssertionError):
                _comparar_calibre(alteradas, entradas)
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Perfil estructural")
            alteradas = [list(fila) for fila in filas]
            alteradas[6][4] = "64"
            with self.assertRaises(AssertionError):
                _comparar_perfil(alteradas, self.fixtures_kit)


if __name__ == "__main__":
    unittest.main()
