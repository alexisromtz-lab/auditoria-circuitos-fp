"""Pruebas de H_ZK_53 (invariante beta de Crapo y orientaciones bipolares),
H_ZK_54 (circuito bipolar de ``K4`` en R1CS) y H_ZK_55 (familias de falla
del kit y del lote).

Cubren la simetria ``[x^1y^0]T = [x^0y^1]T = beta(G)``, la enumeracion
exhaustiva de orientaciones bipolares por pareja ordenada, la anulacion de
``beta`` con los puentes, el circuito sellado con ancla y compuertas de
no-bloqueo, la variante sub-restringida con sumidero muerto, la auditoria
por lotes con familia de falla determinista, las rutas de linea de comandos,
la guardia anti-deriva documental y la retrocompatibilidad con
``recibo-v24``.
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
                                tutte_bipolar_r1cs_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_TUTTE_BIPOLAR, construir_tutte_bipolar)
from auditoria_fp.kit_auditoria import (  # noqa: E402
    ESQUEMA_KIT, ESQUEMA_LOTE, FAMILIAS_FALLA_KIT, FIXTURES_KIT,
    auditar_lote_r1cs, exportar_kit_auditoria, verificar_kit_auditoria)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    BETA_CRAPO_K4, COMPUERTAS_TUTTE_BIPOLAR_R1CS,
    NOMBRES_TUTTE_BIPOLAR_R1CS, auditar_tutte_bipolar_r1cs,
    construir_tutte_bipolar_r1cs_bn254)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, json_canonico, sellar, sha256_canonico,
    verificar_recibo)
from auditoria_fp.tutte import (  # noqa: E402
    BETA_CRAPO_CANONICOS, BIPOLARES_CANONICOS, GRAFOS_BETA_BIPOLAR,
    TUTTE_DOS_CERO_CANONICOS, TUTTE_UNO_CERO_CANONICOS,
    auditar_tutte_beta_bipolar)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
NOMBRES = ("tutte_bipolar_sellada_bn254",
           "tutte_bipolar_forjable_bn254")
CABLES = NOMBRES_TUTTE_BIPOLAR_R1CS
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
    return auditar_tutte_bipolar_r1cs(
        bytes.fromhex(modulo["r1cs_hex"]),
        modulo["sym"].encode("utf-8"),
        bytes.fromhex(modulo["wtns_hex"]))


class TestBetaTeoria(unittest.TestCase):
    """H_ZK_53: beta de Crapo y orientaciones bipolares."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_tutte_beta_bipolar()
        cls.grafos = cls.teoria["grafos"]

    def test_metodo_y_grafos(self):
        self.assertEqual(self.teoria["metodo"], "tutte_beta_bipolar")
        self.assertIs(self.teoria["verificado"], True)
        self.assertEqual(set(self.grafos), set(GRAFOS_BETA_BIPOLAR))

    def test_beta_canonico(self):
        for nombre in GRAFOS_BETA_BIPOLAR:
            self.assertEqual(self.grafos[nombre]["beta"],
                             BETA_CRAPO_CANONICOS[nombre])

    def test_simetria_beta(self):
        for nombre in GRAFOS_BETA_BIPOLAR:
            informe = self.grafos[nombre]
            self.assertIs(informe["beta_iguales"], True)
            self.assertEqual(informe["beta"], informe["beta_dual"])
            self.assertEqual(informe["beta"],
                             dict(((i, j), c) for i, j, c
                                  in informe["tutte"]).get((1, 0), 0))
            self.assertEqual(informe["beta"],
                             dict(((i, j), c) for i, j, c
                                  in informe["tutte"]).get((0, 1), 0))

    def test_evaluaciones_tutte(self):
        for nombre in GRAFOS_BETA_BIPOLAR:
            self.assertEqual(self.grafos[nombre]["tutte_1_0"],
                             TUTTE_UNO_CERO_CANONICOS[nombre])
            self.assertEqual(self.grafos[nombre]["tutte_2_0"],
                             TUTTE_DOS_CERO_CANONICOS[nombre])

    def test_fuentes_y_sumideros(self):
        for nombre in GRAFOS_BETA_BIPOLAR:
            informe = self.grafos[nombre]
            self.assertIs(informe["fuentes_iguales_tutte"], True)
            self.assertIs(informe["sumideros_iguales_tutte"], True)
            nodos = informe["nodos"]
            self.assertEqual(set(informe["fuentes_unicas"]),
                             {str(v) for v in range(nodos)})
            self.assertEqual(set(informe["sumideros_unicos"]),
                             {str(v) for v in range(nodos)})
            for vertice in range(nodos):
                self.assertEqual(informe["fuentes_unicas"][str(vertice)],
                                 informe["tutte_1_0"])
                self.assertEqual(informe["sumideros_unicos"][str(vertice)],
                                 informe["tutte_1_0"])
            self.assertEqual(sum(informe["fuentes_unicas"].values()),
                             nodos * informe["tutte_1_0"])
            self.assertEqual(sum(informe["sumideros_unicos"].values()),
                             nodos * informe["tutte_1_0"])
            self.assertEqual(sum(informe["bipolares_por_fuente"].values()),
                             informe["total_bipolares"])

    def test_bipolares_por_pareja(self):
        for nombre in GRAFOS_BETA_BIPOLAR:
            informe = self.grafos[nombre]
            obtenidos = {(s, t): c for s, t, c in informe["bipolares"]}
            self.assertEqual(obtenidos, BIPOLARES_CANONICOS[nombre])
            self.assertEqual(informe["total_bipolares"],
                             sum(BIPOLARES_CANONICOS[nombre].values()))
            self.assertEqual(
                informe["bipolares_iguales_tutte_2_0"],
                informe["total_bipolares"] == informe["tutte_2_0"])

    def test_beta_nulo_con_puente(self):
        for nombre in GRAFOS_BETA_BIPOLAR:
            informe = self.grafos[nombre]
            self.assertIs(informe["beta_nulo_con_puente"], True)
            self.assertEqual(informe["beta"] == 0, bool(informe["puentes"]))
            for puente in informe["puentes"]:
                self.assertTrue(0 <= puente["indice"]
                                < len(informe["aristas"]))

    def test_k4_detalle(self):
        k4 = self.grafos["K4"]
        self.assertEqual(k4["beta"], 2)
        self.assertEqual(k4["total_bipolares"], 24)
        self.assertEqual(k4["fuentes_unicas"],
                         {"0": 6, "1": 6, "2": 6, "3": 6})
        self.assertEqual(k4["puentes"], [])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.teoria))


class TestBipolarR1CS(unittest.TestCase):
    """H_ZK_54: circuito bipolar de ``K4`` en R1CS binario."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_bipolar_r1cs_bn254(True)
        cls.forjable = construir_tutte_bipolar_r1cs_bn254(False)
        cls.r_sellada = _auditar(cls.sellada)
        cls.r_forjable = _auditar(cls.forjable)

    def test_cables_y_restricciones(self):
        self.assertEqual(self.sellada["n_wires"], 31)
        self.assertEqual(self.sellada["n_constraints"], 42)
        self.assertEqual(self.forjable["n_wires"], 31)
        self.assertEqual(self.forjable["n_constraints"], 34)

    def test_nombres_de_cables(self):
        self.assertEqual(list(CABLES), [
            "one"] + ["o%d" % i for i in range(6)]
            + ["u%d%d" % (v, b) for v in range(4) for b in (0, 1)]
            + ["d%d%d" % (e, b) for e in range(6) for b in (0, 1)]
            + ["c1s", "c1t", "c2s", "c2t"])
        self.assertEqual(self.r_sellada["nombres"], list(CABLES))
        self.assertEqual(list(self.r_sellada["cables"].keys()), list(CABLES))

    def test_aristas(self):
        self.assertEqual(self.r_sellada["aristas"],
                         [list(arista) for arista in ARISTAS])

    def test_testigo_sellado(self):
        self.assertEqual(self.r_sellada["orientaciones_originales"],
                         [1] * 6)
        self.assertEqual(self.r_sellada["potenciales_originales"],
                         [0, 1, 2, 3])
        self.assertEqual(self.r_sellada["holguras_originales"],
                         [0, 1, 2, 0, 1, 0])

    def test_sellada_clasifica(self):
        self.assertEqual(self.r_sellada["clasificacion"],
                         "bipolar_certificado")
        self.assertEqual(self.r_sellada["rc"], 0)
        for clave in ("booleanos_o_u", "booleanos_d", "monotonia_valida",
                      "holguras_en_rango", "orientacion_aciclica",
                      "bipolar_0_3", "sellos_d_presentes",
                      "anclas_presentes", "compuertas_presentes",
                      "certificado_bipolar"):
            self.assertIs(self.r_sellada[clave], True, clave)
        self.assertIs(self.r_sellada["hay_forja"], False)
        self.assertIsNone(self.r_sellada["testigo_forjado"])
        self.assertEqual(self.r_sellada["familia_falla"], "ninguna")
        self.assertEqual(self.r_sellada["fuentes"], [0])
        self.assertEqual(self.r_sellada["sumideros"], [3])

    def test_sellada_sellos_ancla_y_compuertas(self):
        self.assertEqual(set(self.r_sellada["sellos_holgura"]),
                         {"e%d" % i for i in range(6)})
        for sello in self.r_sellada["sellos_holgura"].values():
            self.assertIs(sello["sellado"], True)
            for bit in sello["bits"].values():
                self.assertIs(bit["sellado"], True)
        self.assertEqual(set(self.r_sellada["anclas_u0"]),
                         {"u00", "u01"})
        self.assertTrue(all(self.r_sellada["anclas_u0"].values()))
        self.assertEqual(set(self.r_sellada["compuertas"]),
                         {compuerta[0]
                          for compuerta in COMPUERTAS_TUTTE_BIPOLAR_R1CS})
        for compuerta in self.r_sellada["compuertas"].values():
            self.assertIs(compuerta["producto"], True)
            self.assertIs(compuerta["anulacion"], True)
            self.assertIs(compuerta["presente"], True)

    def test_beta_y_bipolares(self):
        self.assertEqual(BETA_CRAPO_K4, 2)
        self.assertEqual(self.r_sellada["beta_k4"], 2)
        self.assertEqual(self.r_sellada["orientaciones_bipolares_0_3"], 2)
        self.assertIs(self.r_sellada["bipolares_iguales_beta"], True)
        self.assertIs(
            self.r_sellada["compuertas_no_excluyen_bipolares"], True)
        self.assertEqual(self.r_sellada["orientaciones_bipolares_0_3"],
                         self.forjable_resultado()["orientaciones_bipolares_0_3"])

    def forjable_resultado(self):
        return self.r_forjable

    def test_forjable_clasifica(self):
        self.assertEqual(self.r_forjable["clasificacion"],
                         "vulnerable_bipolar_sin_bloqueo")
        self.assertEqual(self.r_forjable["rc"], 2)
        self.assertEqual(self.r_forjable["familia_falla"],
                         "sumidero_muerto")
        self.assertIs(self.r_forjable["sellos_d_presentes"], True)
        self.assertIs(self.r_forjable["anclas_presentes"], True)
        self.assertIs(self.r_forjable["compuertas_presentes"], False)
        self.assertIs(self.r_forjable["certificado_bipolar"], False)
        self.assertIs(self.r_forjable["hay_forja"], True)
        self.assertEqual(self.r_forjable["num_holguras_negativas"], 0)

    def test_forjable_sumidero_muerto(self):
        self.assertEqual(self.r_forjable["orientaciones_originales"],
                         [1, 1, 1, 1, 1, 0])
        self.assertEqual(self.r_forjable["potenciales_originales"],
                         [0, 1, 3, 2])
        self.assertEqual(self.r_forjable["holguras_originales"],
                         [0, 2, 1, 1, 0, 0])
        self.assertEqual(self.r_forjable["fuentes"], [0])
        self.assertEqual(self.r_forjable["sumideros"], [2])
        self.assertIs(self.r_forjable["bipolar_0_3"], False)
        self.assertIs(self.r_forjable["forjado_satisface_r1cs"], True)
        self.assertIs(self.r_forjable["forjado_reparsea"], True)
        residuos = self.r_forjable["residuos_forjado"]
        self.assertEqual(residuos["orientaciones"], [1, 1, 1, 1, 1, 0])
        self.assertEqual(residuos["potenciales"], [0, 1, 3, 2])
        self.assertIs(residuos["orientacion_aciclica"], True)
        self.assertIs(residuos["monotonia_valida"], True)

    def test_wtns_forjado(self):
        self.assertIsInstance(self.r_forjable["wtns_forjado_sha256"], str)
        self.assertEqual(len(self.r_forjable["wtns_forjado_sha256"]), 64)
        self.assertIsNotNone(self.r_forjable["wtns_forjado_hex"])

    def test_fixture_coincide(self):
        fixture = {entrada["nombre"]: entrada
                   for entrada in construir_tutte_bipolar()}
        self.assertEqual(set(fixture), NOMBRES_TUTTE_BIPOLAR)
        self.assertEqual(set(fixture), set(NOMBRES))
        for nombre in NOMBRES:
            self.assertIs(fixture[nombre]["verificado"], True)

    def test_casos_coinciden(self):
        casos = {caso["nombre"]: caso
                 for caso in tutte_bipolar_r1cs_bn254()}
        self.assertEqual(set(casos), set(NOMBRES))
        sellada = casos["tutte_bipolar_sellada_bn254"]
        self.assertEqual(sellada["rc_esperado"], 0)
        self.assertEqual(sellada["n_constraints_esperado"], 42)
        forjable = casos["tutte_bipolar_forjable_bn254"]
        self.assertEqual(forjable["rc_esperado"], 2)
        self.assertEqual(forjable["n_constraints_esperado"], 34)

    def test_auditoria_rechaza_r1cs_truncado(self):
        with self.assertRaises(ValueError):
            auditar_tutte_bipolar_r1cs(
                bytes.fromhex(self.sellada["r1cs_hex"])[:-8],
                self.sellada["sym"].encode("utf-8"),
                bytes.fromhex(self.sellada["wtns_hex"]))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.r_sellada))
        self.assertTrue(_sin_float(self.r_forjable))


class TestCliBipolar(unittest.TestCase):
    """Rutas de línea de comandos de ``--auditar-tutte-bipolar-r1cs``."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_bipolar_r1cs_bn254(True)
        cls.forjable = construir_tutte_bipolar_r1cs_bn254(False)

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.temporal = self._temporal.name

    def tearDown(self):
        self._temporal.cleanup()

    def _argumentos(self, rutas):
        return ["--auditar-tutte-bipolar-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]]

    def test_sellada_rc0(self):
        rutas = _escribir_modulo(self.temporal, "sellada", self.sellada)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 0, salida)
        self.assertIn("bipolar_certificado", salida)
        self.assertIn("bipolares (0,3): 2 = beta(K4): 2", salida)

    def test_forjable_rc2(self):
        rutas = _escribir_modulo(self.temporal, "forjable", self.forjable)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 2, salida)
        self.assertIn("vulnerable_bipolar_sin_bloqueo", salida)
        self.assertIn("forja: [1, 1, 1, 1, 1, 0]", salida)

    def test_json(self):
        rutas = _escribir_modulo(self.temporal, "json", self.forjable)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 2, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"],
                         "vulnerable_bipolar_sin_bloqueo")
        self.assertEqual(datos["familia_falla"], "sumidero_muerto")
        self.assertEqual(datos["fuentes"], [0])
        self.assertEqual(datos["sumideros"], [2])

    def test_r1cs_corrupto_rc1(self):
        rutas = _escribir_modulo(self.temporal, "roto", self.sellada)
        with open(rutas["r1cs"], "wb") as f:
            f.write(b"r1cs-corrupto")
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 1, salida)


class TestKitV25(unittest.TestCase):
    """H_ZK_55: kit v25 con seis fixtures y familias de falla."""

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
        self.assertEqual(self.exportacion["version"], "2.17.0")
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

    def test_mutacion_de_un_byte_rc1(self):
        mutado = os.path.join(self.base, "kit_mutado")
        exportar_kit_auditoria(mutado)
        ruta = os.path.join(mutado, "fixtures", "fixture_4.r1cs")
        with open(ruta, "rb") as f:
            datos = bytearray(f.read())
        datos[-1] ^= 1
        with open(ruta, "wb") as f:
            f.write(datos)
        self.assertEqual(verificar_kit_auditoria(mutado), 1)

    def test_lote_del_kit(self):
        salida = os.path.join(self.base, "informe")
        resumen = auditar_lote_r1cs(self.fixtures, salida)
        self.assertEqual(resumen["rc"], 2)
        self.assertEqual([entrada["rc"] for entrada in resumen["fixtures"]],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])
        self.assertEqual(resumen["totales"],
                         {"total": 18, "certificados": 9,
                          "vulnerables": 9, "invalidos": 0})
        self.assertEqual(
            [entrada["familia_falla"] for entrada in resumen["fixtures"]],
            list(FAMILIAS_FALLA_KIT))
        self.assertEqual(
            {entrada["familia"] for entrada in resumen["fixtures"]},
            {"flujo", "dag", "bipolar", "calibre", "flujo_v4",
                          "ciclos_f2", "biciclos_f2", "aciclico_k4", "laplaciano"})
        self.assertTrue(os.path.isfile(os.path.join(salida, "lote.json")))
        self.assertTrue(os.path.isfile(os.path.join(salida, "lote.sarif")))

    def test_lote_determinista(self):
        salida_a = os.path.join(self.base, "lote_a")
        salida_b = os.path.join(self.base, "lote_b")
        auditar_lote_r1cs(self.fixtures, salida_a)
        auditar_lote_r1cs(self.fixtures, salida_b)
        proceso = subprocess.run(["diff", "-r", salida_a, salida_b],
                                 capture_output=True, text=True)
        self.assertEqual(proceso.returncode, 0,
                         proceso.stdout + proceso.stderr)

    def test_lote_json_y_sarif(self):
        salida = os.path.join(self.base, "json")
        auditar_lote_r1cs(self.fixtures, salida)
        with open(os.path.join(salida, "lote.json"),
                  encoding="utf-8") as f:
            lote = json.load(f)
        self.assertEqual(lote["esquema"], ESQUEMA_LOTE)
        self.assertEqual(lote["version"], "2.17.0")
        self.assertEqual(
            [entrada["familia_falla"] for entrada in lote["fixtures"]],
            list(FAMILIAS_FALLA_KIT))
        with open(os.path.join(salida, "lote.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        self.assertEqual(sarif["version"], "2.1.0")
        resultados = sarif["runs"][0]["results"]
        self.assertEqual(len(resultados), 18)
        self.assertEqual(
            [resultado["properties"]["familia_falla"]
             for resultado in resultados],
            list(FAMILIAS_FALLA_KIT))

    def test_reporte_publico(self):
        with open(os.path.join(self.kit, "reporte.json"),
                  encoding="utf-8") as f:
            reporte = json.load(f)
        self.assertEqual(reporte["esquema"], ESQUEMA_KIT)
        self.assertEqual(len(reporte["fixtures"]), 18)
        self.assertEqual(
            [fixture["familia_falla"] for fixture in reporte["fixtures"]],
            list(FAMILIAS_FALLA_KIT))


class TestReciboV25(unittest.TestCase):
    """Recibo ``recibo-v217``, retrocompatibilidad y verificador autónomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.17.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.17.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v217")

    def test_secciones_nuevas(self):
        self.assertEqual(set(self.recibo["tutte_beta_bipolar"]),
                         {"metodo", "grafos", "verificado"})
        self.assertEqual(set(self.recibo["tutte_beta_bipolar"]["grafos"]),
                         set(GRAFOS_BETA_BIPOLAR))
        bloque = self.recibo["tutte_bipolar_r1cs"]
        self.assertEqual(len(bloque), 2)
        self.assertEqual({entrada["nombre"] for entrada in bloque},
                         set(NOMBRES))

    def test_beta_coincide(self):
        self.assertEqual(self.recibo["tutte_beta_bipolar"],
                         auditar_tutte_beta_bipolar())

    def test_bipolar_coincide(self):
        self.assertEqual(self.recibo["tutte_bipolar_r1cs"],
                         construir_tutte_bipolar())

    def test_secciones_previas_intactas(self):
        for clave in ("tutte_potts_fk", "tutte_dag_aciclico_r1cs",
                      "tutte_flujos_sin_ceros", "tutte_flujo_sin_ceros_r1cs",
                      "tutte_fiabilidad", "tutte_conectividad",
                      "tutte_coloracion"):
            self.assertIn(clave, self.recibo)

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_texto_verificador_define_v25(self):
        for nombre in ("v25_verificar_tutte_beta_bipolar",
                       "v25_verificar_tutte_bipolar_r1cs",
                       "v25_teoria_beta_esperada",
                       "v25_auditar_bipolar_esperado",
                       "v25_restricciones_bipolar_esperadas"):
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

    def test_verificador_rechaza_beta_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_beta_bipolar"]["grafos"]["K4"]["beta"] = 3
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_bipolares_manipulados(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_beta_bipolar"]["grafos"]["W"]["bipolares"][0][2] = 3
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_r1cs_bipolar_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_bipolar_r1cs"][1]
        hex_actual = entrada["modulo"]["r1cs_hex"]
        entrada["modulo"]["r1cs_hex"] = (
            hex_actual[:-2] + ("00" if hex_actual[-2:] != "00" else "01"))
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_resultado_bipolar_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_bipolar_r1cs"][1]["resultado"][
            "sumideros"] = [3]
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_retrocompatibilidad_v24(self):
        anterior = copy.deepcopy(self.recibo)
        del anterior["tutte_beta_bipolar"]
        del anterior["tutte_bipolar_r1cs"]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v24"
        anterior["version"] = "2.4.0"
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


def _comparar_beta(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        if int(fila[1]) != informe["beta"]:
            raise AssertionError("%s: beta no coincide" % clave)
        if int(fila[2]) != informe["tutte_1_0"]:
            raise AssertionError("%s: T(1,0) no coincide" % clave)
        if int(fila[3]) != informe["tutte_2_0"]:
            raise AssertionError("%s: T(2,0) no coincide" % clave)
        if int(fila[4]) != informe["total_bipolares"]:
            raise AssertionError("%s: bipolares no coinciden" % clave)
        if int(fila[5]) != len(informe["puentes"]):
            raise AssertionError("%s: puentes no coinciden" % clave)
    if set(claves) != set(GRAFOS_BETA_BIPOLAR):
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _numeros(celda):
    return tuple(int(valor) for valor in re.findall(r"\d+", celda))


def _comparar_bipolar(filas, entradas):
    nombres = []
    for fila in filas:
        nombre = fila[0].strip("`")
        nombres.append(nombre)
        resultado = entradas[nombre]
        if int(fila[1]) != resultado["n_wires"]:
            raise AssertionError("%s: cables no coinciden" % nombre)
        if int(fila[2]) != resultado["n_constraints"]:
            raise AssertionError("%s: restricciones no coinciden" % nombre)
        if fila[3] != ("sí" if resultado["sellos_d_presentes"] else "no"):
            raise AssertionError("%s: sellos no coinciden" % nombre)
        if fila[4] != ("sí" if resultado["anclas_presentes"] else "no"):
            raise AssertionError("%s: ancla no coincide" % nombre)
        if fila[5] != ("sí" if resultado["compuertas_presentes"] else "no"):
            raise AssertionError("%s: compuertas no coinciden" % nombre)
        if _numeros(fila[6]) != tuple(resultado["orientaciones_originales"]):
            raise AssertionError("%s: orientacion no coincide" % nombre)
        if _numeros(fila[7]) != tuple(resultado["potenciales_originales"]):
            raise AssertionError("%s: potenciales no coinciden" % nombre)
        if _numeros(fila[8]) != (resultado["fuentes"][0],
                                 resultado["sumideros"][0]):
            raise AssertionError("%s: fuente/sumidero no coincide" % nombre)
        if fila[9].strip("`") != resultado["clasificacion"]:
            raise AssertionError("%s: clasificacion no coincide" % nombre)
        if int(fila[10]) != resultado["rc"]:
            raise AssertionError("%s: RC no coincide" % nombre)
    if set(nombres) != set(NOMBRES):
        raise AssertionError("faltan o sobran casos: %r" % sorted(nombres))


class TestGuardiaDocumentalV25(unittest.TestCase):
    """H_ZK_53..H_ZK_55: tablas nuevas de README y TEORIA contra el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.textos = {}
        for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md"):
            with open(os.path.join(RAIZ, nombre), "r",
                      encoding="utf-8") as f:
                cls.textos[nombre] = f.read()

    def test_tabla_de_beta(self):
        grafos = self.recibo["tutte_beta_bipolar"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "\\beta(G)")
            _comparar_beta(filas, grafos)

    def test_tabla_de_bipolar(self):
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_bipolar_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Compuertas")
            _comparar_bipolar(filas, entradas)

    def test_guardia_detecta_deriva(self):
        grafos = self.recibo["tutte_beta_bipolar"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "\\beta(G)")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][1] = "3"
            with self.assertRaises(AssertionError):
                _comparar_beta(alteradas, grafos)
            alteradas = [list(fila) for fila in filas]
            alteradas[0][4] = "23"
            with self.assertRaises(AssertionError):
                _comparar_beta(alteradas, grafos)
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_bipolar_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Compuertas")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][10] = "2"
            with self.assertRaises(AssertionError):
                _comparar_bipolar(alteradas, entradas)


if __name__ == "__main__":
    unittest.main()
