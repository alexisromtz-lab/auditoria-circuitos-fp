"""Pruebas de H_ZK_59, H_ZK_60 y H_ZK_61 (version 2.7.0).

Cubren el polinomio de flujos nulos en ningun lugar ``F_G(lambda)``, su
contraste por enumeracion bruta sobre ``Z_k`` para ``k = 2, 3, 4, 5``, la
dualidad plana ``F_G = P_{G*}/lambda`` y la recuperacion de ``beta(G)`` por
la derivada en ``lambda = 1``; el circuito de flujo sobre ``V4 = Z2 x Z2`` en
K4 con compuertas ``x_e y_e = x_e + y_e - 1`` (blindado con 34 restricciones
y 6 modelos; sin la compuerta de ``e5``, 33 restricciones y 12 modelos); el
rango jacobiano exacto sobre ``F_p`` y los grados de libertad locales; la
expansion del kit B2B a diez fixtures; la retrocompatibilidad con
``recibo-v26`` y la guardia documental celda por celda.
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
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    construir_tutte_flujo_v4)
from auditoria_fp.kit_auditoria import (  # noqa: E402
    ESQUEMA_KIT, ESQUEMA_LOTE, FAMILIAS_FALLA_KIT, FIXTURES_KIT,
    auditar_lote_r1cs, exportar_kit_auditoria, verificar_kit_auditoria)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FLUJO_V4_CANONICO, MODELOS_FLUJO_V4_BLINDADO,
    MODELOS_FLUJO_V4_CERO_PERMITIDO, NOMBRES_TUTTE_FLUJO_V4_R1CS,
    auditar_tutte_flujo_v4_r1cs, construir_tutte_flujo_v4_r1cs_bn254,
    perfil_jacobiano_fp, rango_jacobiano_fp)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, json_canonico, sellar, sha256_canonico,
    verificar_recibo)
from auditoria_fp.tutte import (  # noqa: E402
    BETA_CRAPO_CANONICOS, FLUJO_NOWHERE_ZERO_CANONICOS,
    GRAFOS_FLUJO_NOWHERE_ZERO, VALORES_FLUJO_NOWHERE_ZERO,
    auditar_tutte_flujo_nowhere_zero, flujo_nowhere_zero_polinomio)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

NOMBRES_V4 = ("tutte_flujo_v4_blindado_bn254",
              "tutte_flujo_v4_cero_permitido_bn254")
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
RANGOS_KIT = {
    "tutte_flujo_sin_ceros_sellada_bn254": (28, 0),
    "tutte_flujo_sin_ceros_forjable_bn254": (28, 0),
    "tutte_dag_aciclico_sellada_bn254": (26, 0),
    "tutte_dag_aciclico_forjable_bn254": (20, 6),
    "tutte_bipolar_sellada_bn254": (30, 0),
    "tutte_bipolar_forjable_bn254": (26, 4),
    "tutte_calibre_sellada_bn254": (32, 0),
    "tutte_calibre_maleable_bn254": (30, 2),
    "tutte_flujo_v4_blindado_bn254": (20, 0),
    "tutte_flujo_v4_cero_permitido_bn254": (20, 0),
    "tutte_ciclos_f2_blindado_bn254": (10, 0),
    "tutte_ciclos_f2_subrestringido_bn254": (9, 1),
    "tutte_biciclos_f2_blindado_bn254": (13, 0),
    "tutte_biciclos_f2_subrestringido_bn254": (12, 1),
    "tutte_aciclico_k4_blindado_bn254": (6, 0),
    "tutte_aciclico_k4_con_ciclo_bn254": (6, 0),
    "laplaciano_k4_blindado_bn254": (4, 0),
    "laplaciano_k4_sin_calibre_bn254": (3, 1),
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


class TestFlujoNowhereZero(unittest.TestCase):
    """H_ZK_59: polinomio de flujos sin ceros y dualidad cromatica."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_tutte_flujo_nowhere_zero()
        cls.grafos = cls.teoria["grafos"]

    def test_metodo_y_grafos(self):
        self.assertEqual(self.teoria["metodo"],
                         "tutte_flujo_nowhere_zero")
        self.assertEqual(self.teoria["variable"], "lambda")
        self.assertIs(self.teoria["verificado"], True)
        self.assertEqual(set(self.grafos), set(GRAFOS_FLUJO_NOWHERE_ZERO))
        self.assertTrue(_sin_float(self.teoria))

    def test_polinomios_canonicos(self):
        for nombre in GRAFOS_FLUJO_NOWHERE_ZERO:
            esperado = [[exponente, coeficiente]
                        for exponente, coeficiente
                        in sorted(FLUJO_NOWHERE_ZERO_CANONICOS[nombre].items())
                        if coeficiente]
            self.assertEqual(self.grafos[nombre]["flujos"], esperado, nombre)
            self.assertEqual(flujo_nowhere_zero_polinomio(nombre), esperado,
                             nombre)

    def test_evaluaciones_brutas(self):
        esperado = {
            "K4": [0, 0, 6, 24],
            "C3": [1, 2, 3, 4],
            "C4": [1, 2, 3, 4],
            "K13": [0, 0, 0, 0],
            "W": [0, 2, 6, 12],
            "Pata": [0, 0, 0, 0],
        }
        for nombre, informe in self.grafos.items():
            valores = [informe["evaluaciones"][str(k)]
                       for k in VALORES_FLUJO_NOWHERE_ZERO]
            self.assertEqual(valores, esperado[nombre], nombre)
            self.assertEqual(informe["evaluaciones"],
                             informe["evaluaciones_polinomio"], nombre)
            self.assertIs(informe["identidad_bruta"], True, nombre)

    def test_dualidad_plana(self):
        for nombre, informe in self.grafos.items():
            self.assertIs(informe["dualidad_valida"], True, nombre)
            self.assertEqual(informe["dual_cromatico_reducido"],
                             informe["flujos"], nombre)
            self.assertEqual(
                informe["dual_cromatico"],
                [[exponente + 1, coeficiente]
                 for exponente, coeficiente
                 in informe["dual_cromatico_reducido"]], nombre)
            self.assertEqual(len(informe["dual_aristas"]),
                             len(informe["aristas"]), nombre)
            self.assertEqual(informe["dual_origen"],
                             "explicito" if nombre == "Pata"
                             else "rotacion", nombre)

    def test_derivada_beta(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(informe["beta_derivada"],
                             BETA_CRAPO_CANONICOS[nombre], nombre)
            self.assertEqual(
                informe["beta_derivada"],
                informe["signo_derivada"] * informe["derivada_en_uno"],
                nombre)
        self.assertEqual(self.grafos["K4"]["beta_derivada"], 2)
        for nombre in ("C3", "C4", "W"):
            self.assertEqual(self.grafos[nombre]["beta_derivada"], 1)

    def test_puentes(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(bool(informe["puentes"]),
                             not informe["sin_puentes"], nombre)
            self.assertEqual(
                informe["beta_derivada"] == 0,
                bool(informe["puentes"]), nombre)
        self.assertEqual(len(self.grafos["K13"]["puentes"]),
                         len(self.grafos["K13"]["aristas"]))
        self.assertEqual(len(self.grafos["Pata"]["puentes"]), 1)


class TestFlujoV4R1CS(unittest.TestCase):
    """H_ZK_60: flujo sobre V4 = Z2 x Z2 en K4 y compuerta no cero."""

    @classmethod
    def setUpClass(cls):
        cls.modulos = {
            nombre: construir_tutte_flujo_v4_r1cs_bn254(blindada)
            for nombre, blindada in (("blindado", True),
                                     ("cero_permitido", False))}
        cls.resultados = {}
        for nombre, modulo in cls.modulos.items():
            cls.resultados[nombre] = auditar_tutte_flujo_v4_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))

    def test_cables_y_aristas(self):
        self.assertEqual(len(NOMBRES_TUTTE_FLUJO_V4_R1CS), 21)
        self.assertEqual(NOMBRES_TUTTE_FLUJO_V4_R1CS[0], "one")
        self.assertEqual(len(FLUJO_V4_CANONICO), 6)
        for resultado in self.resultados.values():
            self.assertEqual(resultado["n_wires"], 21)
            self.assertEqual(len(resultado["aristas"]), 6)
            self.assertEqual(resultado["nodos"], 4)
            self.assertTrue(_sin_float(resultado))

    def test_blindado(self):
        resultado = self.resultados["blindado"]
        self.assertEqual(resultado["n_constraints"], 34)
        self.assertEqual(resultado["n_modelos"],
                         MODELOS_FLUJO_V4_BLINDADO)
        self.assertEqual(resultado["n_modelos"], 6)
        self.assertTrue(resultado["compuertas_presentes"])
        self.assertTrue(resultado["certificado_flujo_v4"])
        self.assertTrue(resultado["flujos_sin_ceros"])
        self.assertTrue(resultado["paridad_valida"])
        self.assertFalse(resultado["hay_forja"])
        self.assertEqual(resultado["rc"], 0)
        self.assertEqual(resultado["clasificacion"],
                         "flujo_v4_sin_ceros_certificado")

    def test_cero_permitido(self):
        resultado = self.resultados["cero_permitido"]
        self.assertEqual(resultado["n_constraints"], 33)
        self.assertEqual(resultado["n_modelos"],
                         MODELOS_FLUJO_V4_CERO_PERMITIDO)
        self.assertEqual(resultado["n_modelos"], 12)
        self.assertFalse(resultado["compuertas_presentes"])
        self.assertFalse(resultado["certificado_flujo_v4"])
        self.assertTrue(resultado["hay_forja"])
        self.assertEqual(resultado["num_flujos_cero"], 1)
        self.assertEqual(resultado["rc"], 2)
        self.assertEqual(resultado["clasificacion"],
                         "vulnerable_flujo_v4_cero_permitido")
        self.assertIn([0, 0], [
            flujo for flujo in resultado["residuos_forjado"]["flujos"]])

    def test_jacobiano_del_flujo(self):
        for nombre, resultado in self.resultados.items():
            self.assertEqual(resultado["rango_jacobiano_fp"], 20, nombre)
            self.assertEqual(resultado["grados_libertad_locales"], 0, nombre)
            self.assertEqual(
                resultado["grados_libertad_locales"],
                resultado["n_wires"] - 1
                - resultado["rango_jacobiano_fp"], nombre)

    def test_perfil_jacobiano_modulo(self):
        for nombre, modulo in self.modulos.items():
            perfil = perfil_jacobiano_fp(
                bytes.fromhex(modulo["r1cs_hex"]),
                bytes.fromhex(modulo["wtns_hex"]))
            binario = perfil["rango_jacobiano_fp"]
            self.assertIsInstance(binario, int)
            self.assertEqual(perfil["grados_libertad_locales"],
                             perfil["n_wires"] - 1
                             - perfil["rango_jacobiano_fp"], nombre)


class TestFlujoV4CLI(unittest.TestCase):
    """Rutas de linea de comandos de H_ZK_60."""

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.base = self._temporal.name
        self.modulos = {
            nombre: construir_tutte_flujo_v4_r1cs_bn254(blindada)
            for nombre, blindada in (("blindado", True),
                                     ("cero_permitido", False))}
        self.rutas = {
            nombre: _escribir_modulo(self.base, nombre, modulo)
            for nombre, modulo in self.modulos.items()}

    def tearDown(self):
        self._temporal.cleanup()

    def _argumentos(self, rutas):
        return ["--auditar-tutte-flujo-v4-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]]

    def test_blindado_rc0(self):
        rc, salida = _ejecutar_cli(
            self._argumentos(self.rutas["blindado"]), self.base)
        self.assertEqual(rc, 0, salida)
        self.assertIn("flujo_v4_sin_ceros_certificado", salida)

    def test_cero_permitido_rc2(self):
        rc, salida = _ejecutar_cli(
            self._argumentos(self.rutas["cero_permitido"]), self.base)
        self.assertEqual(rc, 2, salida)
        self.assertIn("vulnerable_flujo_v4_cero_permitido", salida)
        self.assertIn("forja", salida)

    def test_json(self):
        rc, salida = _ejecutar_cli(
            self._argumentos(self.rutas["blindado"]) + ["--json"],
            self.base)
        self.assertEqual(rc, 0, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["n_wires"], 21)
        self.assertEqual(datos["n_constraints"], 34)
        self.assertEqual(datos["n_modelos"], 6)
        self.assertEqual(datos["rango_jacobiano_fp"], 20)
        self.assertEqual(datos["grados_libertad_locales"], 0)

    def test_r1cs_corrupto_rc1(self):
        rutas = _escribir_modulo(self.base, "roto",
                                 self.modulos["blindado"])
        with open(rutas["r1cs"], "wb") as f:
            f.write(b"r1cs-flujo-v4-corrupto")
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.base)
        self.assertEqual(rc, 1, salida)

    def test_wtns_corrupto_rc1(self):
        rutas = _escribir_modulo(self.base, "wtns_roto",
                                 self.modulos["blindado"])
        with open(rutas["wtns"], "rb") as f:
            datos = bytearray(f.read())
        datos[-1] ^= 1
        with open(rutas["wtns"], "wb") as f:
            f.write(datos)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.base)
        self.assertEqual(rc, 1, salida)

    def test_sin_sym_rc2(self):
        rutas = self.rutas["blindado"]
        rc, salida = _ejecutar_cli(
            ["--auditar-tutte-flujo-v4-r1cs", rutas["r1cs"],
             "--wtns", rutas["wtns"]], self.base)
        self.assertEqual(rc, 2, salida)
        self.assertIn("requiere --sym y --wtns", salida)


class TestJacobianoFP(unittest.TestCase):
    """H_ZK_61: rango exacto sobre F_p y grados de libertad locales."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls._temporal = tempfile.TemporaryDirectory()
        cls.kit = os.path.join(cls._temporal.name, "kit")
        exportar_kit_auditoria(cls.kit)
        with open(os.path.join(cls.kit, "reporte.json"),
                  encoding="utf-8") as f:
            cls.reporte = json.load(f)

    @classmethod
    def tearDownClass(cls):
        cls._temporal.cleanup()

    def test_perfil_por_fixture(self):
        for entrada in self.reporte["fixtures"]:
            nombre = entrada["nombre"]
            rango, dof = RANGOS_KIT[nombre]
            self.assertEqual(entrada["rango_jacobiano_fp"], rango, nombre)
            self.assertEqual(entrada["grados_libertad_locales"], dof, nombre)
            self.assertEqual(
                entrada["grados_libertad_locales"],
                entrada["n_wires"] - 1
                - entrada["rango_jacobiano_fp"], nombre)

    def test_sellados_dof_cero(self):
        for entrada in self.reporte["fixtures"]:
            if entrada["familia_falla"] == "ninguna":
                self.assertEqual(entrada["grados_libertad_locales"], 0,
                                 entrada["nombre"])

    def test_vulnerables_continuos_dof_positivo(self):
        continuos = {"tutte_dag_aciclico_forjable_bn254": 6,
                     "tutte_bipolar_forjable_bn254": 4,
                     "tutte_calibre_maleable_bn254": 2,
                     "tutte_ciclos_f2_subrestringido_bn254": 1,
                     "tutte_biciclos_f2_subrestringido_bn254": 1,
                     "laplaciano_k4_sin_calibre_bn254": 1}
        for entrada in self.reporte["fixtures"]:
            if entrada["nombre"] in continuos:
                self.assertEqual(entrada["grados_libertad_locales"],
                                 continuos[entrada["nombre"]],
                                 entrada["nombre"])
            else:
                self.assertEqual(entrada["grados_libertad_locales"], 0,
                                 entrada["nombre"])

    def test_multiplicidad_discreta_no_es_grado_continuo(self):
        v4 = [entrada for entrada in self.reporte["fixtures"]
              if entrada["familia"] == "flujo_v4"]
        self.assertEqual(len(v4), 2)
        for entrada in v4:
            self.assertEqual(entrada["grados_libertad_locales"], 0,
                             entrada["nombre"])
            self.assertEqual(entrada["rango_jacobiano_fp"], 20,
                             entrada["nombre"])

    def test_rango_modulo(self):
        modulo = construir_tutte_flujo_v4_r1cs_bn254(True)
        from auditoria_fp.r1cs_binario import parsear_r1cs, parsear_wtns
        binario = parsear_r1cs(bytes.fromhex(modulo["r1cs_hex"]))
        wtns = parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        self.assertEqual(rango_jacobiano_fp(binario, wtns["witness"]), 20)


class TestKitV27(unittest.TestCase):
    """H_ZK_61: kit B2B de diez fixtures con perfil jacobiano."""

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
        self.assertEqual(self.exportacion["version"], "2.15.0")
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
        self.assertEqual(reporte["version"], "2.15.0")
        self.assertEqual([entrada["rc"] for entrada in reporte["fixtures"]],
                         [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2])
        self.assertEqual(
            [entrada["familia"] for entrada in reporte["fixtures"]],
            ["flujo", "flujo", "dag", "dag", "bipolar", "bipolar",
             "calibre", "calibre", "flujo_v4", "flujo_v4",
             "ciclos_f2", "ciclos_f2", "biciclos_f2",
             "biciclos_f2", "aciclico_k4", "aciclico_k4",
             "laplaciano", "laplaciano"])
        for entrada in reporte["fixtures"]:
            perfil = entrada["perfil_estructural"]
            self.assertEqual(
                (perfil["cables"], perfil["restricciones"],
                 perfil["beta1"]),
                PERFILES_KIT[entrada["nombre"]])
            self.assertEqual(
                (entrada["rango_jacobiano_fp"],
                 entrada["grados_libertad_locales"]),
                RANGOS_KIT[entrada["nombre"]])
        flujo_v4 = [entrada for entrada in reporte["fixtures"]
                    if entrada["familia"] == "flujo_v4"]
        self.assertEqual([entrada["familia_falla"] for entrada in flujo_v4],
                         ["ninguna", "omision_nowhere_zero"])

    def test_reporte_sarif(self):
        with open(os.path.join(self.kit, "reporte.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        resultados = sarif["runs"][0]["results"]
        self.assertEqual(len(resultados), 18)
        for resultado in resultados:
            propiedades = resultado["properties"]
            self.assertIn("rango_jacobiano_fp", propiedades)
            self.assertIn("grados_libertad_locales", propiedades)
            self.assertEqual(
                propiedades["grados_libertad_locales"],
                propiedades["n_wires"] - 1
                - propiedades["rango_jacobiano_fp"])

    def test_lote_json_y_sarif(self):
        salida = os.path.join(self.base, "json")
        auditar_lote_r1cs(self.fixtures, salida)
        with open(os.path.join(salida, "lote.json"),
                  encoding="utf-8") as f:
            lote = json.load(f)
        self.assertEqual(lote["esquema"], ESQUEMA_LOTE)
        self.assertEqual(lote["version"], "2.15.0")
        self.assertEqual(lote["rc"], 2)
        self.assertEqual(lote["totales"], {"total": 18, "certificados": 9,
                                           "vulnerables": 9, "invalidos": 0})
        self.assertEqual(
            [entrada["familia_falla"] for entrada in lote["fixtures"]],
            list(FAMILIAS_FALLA_KIT))
        for indice, entrada in enumerate(lote["fixtures"]):
            self.assertEqual(
                (entrada["rango_jacobiano_fp"],
                 entrada["grados_libertad_locales"]),
                RANGOS_KIT[FIXTURES_KIT[indice][0]])

    def test_mutacion_de_fixture_rc1(self):
        mutado = os.path.join(self.base, "kit_mutado")
        exportar_kit_auditoria(mutado)
        ruta = os.path.join(mutado, "fixtures", "fixture_8.r1cs")
        with open(ruta, "rb") as f:
            datos = bytearray(f.read())
        datos[-1] ^= 1
        with open(ruta, "wb") as f:
            f.write(datos)
        self.assertEqual(verificar_kit_auditoria(mutado), 1)

    def test_mutacion_de_jacobiano_rc1(self):
        mutado = os.path.join(self.base, "kit_jacobiano")
        exportar_kit_auditoria(mutado)
        ruta = os.path.join(mutado, "reporte.json")
        with open(ruta, encoding="utf-8") as f:
            reporte = json.load(f)
        reporte["fixtures"][9]["rango_jacobiano_fp"] = 19
        with open(ruta, "w", encoding="utf-8", newline="\n") as f:
            f.write(json_canonico(reporte))
        self.assertEqual(verificar_kit_auditoria(mutado), 1)


class TestReciboV27(unittest.TestCase):
    """Recibo ``recibo-v215``, retrocompatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.15.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.15.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v215")

    def test_secciones_nuevas(self):
        self.assertEqual(set(self.recibo["tutte_flujo_nowhere_zero"]),
                         {"metodo", "variable", "valores", "grafos",
                          "verificado"})
        self.assertEqual(
            set(self.recibo["tutte_flujo_nowhere_zero"]["grafos"]),
            set(GRAFOS_FLUJO_NOWHERE_ZERO))
        bloque = self.recibo["tutte_flujo_v4_r1cs"]
        self.assertEqual(len(bloque), 2)
        self.assertEqual({entrada["nombre"] for entrada in bloque},
                         set(NOMBRES_V4))

    def test_flujo_coincide(self):
        self.assertEqual(self.recibo["tutte_flujo_nowhere_zero"],
                         auditar_tutte_flujo_nowhere_zero())

    def test_flujo_v4_coincide(self):
        self.assertEqual(self.recibo["tutte_flujo_v4_r1cs"],
                         construir_tutte_flujo_v4())

    def test_secciones_previas_intactas(self):
        for clave in ("tutte_greene_zaslavsky",
                      "tutte_calibre_maleabilidad_r1cs",
                      "tutte_beta_bipolar", "tutte_bipolar_r1cs",
                      "tutte_potts_fk", "tutte_dag_aciclico_r1cs",
                      "tutte_flujos_sin_ceros", "circuitos_binarios"):
            self.assertIn(clave, self.recibo)

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_texto_verificador_define_v27(self):
        for nombre in ("v27_verificar_tutte_flujo_nowhere_zero",
                       "v27_verificar_tutte_flujo_v4_r1cs",
                       "v27_teoria_flujo_esperada",
                       "v27_auditar_flujo_v4_esperado",
                       "v27_restricciones_flujo_v4",
                       "v27_perfil_jacobiano"):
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

    def test_verificador_rechaza_flujo_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_flujo_nowhere_zero"]["grafos"]["K4"][
            "beta_derivada"] = 3
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_flujo_v4_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_flujo_v4_r1cs"][0]["resultado"]["n_modelos"] = 7
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_jacobiano_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_flujo_v4_r1cs"][1]["resultado"][
            "rango_jacobiano_fp"] = 19
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_un_byte_del_modulo(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_flujo_v4_r1cs"][0]
        hex_actual = entrada["modulo"]["r1cs_hex"]
        entrada["modulo"]["r1cs_hex"] = (
            hex_actual[:-2] + ("00" if hex_actual[-2:] != "00" else "01"))
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_retrocompatibilidad_v26(self):
        anterior = copy.deepcopy(self.recibo)
        del anterior["tutte_flujo_nowhere_zero"]
        del anterior["tutte_flujo_v4_r1cs"]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v26"
        anterior["version"] = "2.6.0"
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


def _coeficientes(celda):
    if celda.strip() in ("0", "—", "-", ""):
        return []
    return [[exponente, coeficiente]
            for exponente, coeficiente in zip(
                range(len(re.findall(r"-?\d+", celda))),
                (int(valor) for valor in re.findall(r"-?\d+", celda)))]


def _comparar_flujo(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        coeficientes = _coeficientes(fila[1])
        esperado = [[exponente, coeficiente]
                    for exponente, coeficiente in informe["flujos"]]
        if coeficientes != esperado:
            raise AssertionError("%s: F_G no coincide" % clave)
        for indice, k in enumerate(VALORES_FLUJO_NOWHERE_ZERO):
            if int(fila[2 + indice]) != informe["evaluaciones"][str(k)]:
                raise AssertionError("%s: F(%d) no coincide" % (clave, k))
        if int(fila[6]) != informe["beta_derivada"]:
            raise AssertionError("%s: beta no coincide" % clave)
        if int(fila[7]) != len(informe["puentes"]):
            raise AssertionError("%s: puentes no coinciden" % clave)
    if set(claves) != set(GRAFOS_FLUJO_NOWHERE_ZERO):
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_dual(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        if int(fila[1]) != informe["dual_nodos"]:
            raise AssertionError("%s: caras del dual no coinciden" % clave)
        if _coeficientes(fila[2]) != informe["dual_cromatico_reducido"]:
            raise AssertionError("%s: P_{G*}/lambda no coincide" % clave)
        if _coeficientes(fila[3]) != informe["flujos"]:
            raise AssertionError("%s: F_G no coincide" % clave)
        if fila[4] != ("sí" if informe["dualidad_valida"] else "no"):
            raise AssertionError("%s: dualidad no coincide" % clave)
    if set(claves) != set(GRAFOS_FLUJO_NOWHERE_ZERO):
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_v4(filas, entradas):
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
        if fila[4] != ("sí" if resultado["compuertas_presentes"] else "no"):
            raise AssertionError("%s: compuertas no coinciden" % nombre)
        if int(fila[5]) != resultado["rango_jacobiano_fp"]:
            raise AssertionError("%s: rango no coincide" % nombre)
        if int(fila[6]) != resultado["grados_libertad_locales"]:
            raise AssertionError("%s: grados de libertad no coinciden"
                                 % nombre)
        if int(fila[7]) != resultado["rc"]:
            raise AssertionError("%s: RC no coincide" % nombre)
        if fila[8].strip("`") != resultado["clasificacion"]:
            raise AssertionError("%s: clasificacion no coincide" % nombre)
    if set(nombres) != set(NOMBRES_V4):
        raise AssertionError("faltan o sobran casos: %r" % sorted(nombres))


def _comparar_jacobiano_kit(filas, fixtures):
    nombres = []
    for fila in filas:
        nombre = fila[0].strip("`")
        nombres.append(nombre)
        fixture = fixtures[nombre]
        if int(fila[1]) != fixture["n_wires"]:
            raise AssertionError("%s: cables no coinciden" % nombre)
        if int(fila[2]) != fixture["rango_jacobiano_fp"]:
            raise AssertionError("%s: rango no coincide" % nombre)
        if int(fila[3]) != fixture["grados_libertad_locales"]:
            raise AssertionError("%s: grados de libertad no coinciden"
                                 % nombre)
        if fila[4].strip("`") != fixture["familia_falla"]:
            raise AssertionError("%s: familia de falla no coincide" % nombre)
    if not set(nombres) <= set(fixtures):
        raise AssertionError("faltan fixtures documentados: %r"
                             % sorted(set(nombres) - set(fixtures)))


class TestGuardiaDocumentalV27(unittest.TestCase):
    """H_ZK_59..H_ZK_61: tablas nuevas de README y TEORIA."""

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

    def test_tabla_de_flujo(self):
        grafos = self.recibo["tutte_flujo_nowhere_zero"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Coeficientes de \\(F_G\\)")
            _comparar_flujo(filas, grafos)

    def test_tabla_de_dualidad(self):
        grafos = self.recibo["tutte_flujo_nowhere_zero"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Dualidad")
            _comparar_dual(filas, grafos)

    def test_tabla_de_flujo_v4(self):
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_flujo_v4_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Compuertas no cero")
            _comparar_v4(filas, entradas)

    def test_tabla_de_jacobiano_kit(self):
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Rango jacobiano F_p")
            _comparar_jacobiano_kit(filas, self.fixtures_kit)

    def test_guardia_detecta_deriva(self):
        grafos = self.recibo["tutte_flujo_nowhere_zero"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Coeficientes de \\(F_G\\)")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][1] = "1, 1"
            with self.assertRaises(AssertionError):
                _comparar_flujo(alteradas, grafos)
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_flujo_v4_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Compuertas no cero")
            alteradas = [list(fila) for fila in filas]
            alteradas[1][3] = "6"
            with self.assertRaises(AssertionError):
                _comparar_v4(alteradas, entradas)
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Rango jacobiano F_p")
            alteradas = [list(fila) for fila in filas]
            alteradas[3][3] = "0"
            with self.assertRaises(AssertionError):
                _comparar_jacobiano_kit(alteradas, self.fixtures_kit)


if __name__ == "__main__":
    unittest.main()
