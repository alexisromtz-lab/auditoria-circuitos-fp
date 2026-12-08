"""Pruebas de H_ZK_68, H_ZK_69 y H_ZK_70 (version 2.13.0).

Cubren las orientaciones aciclicas y totalmente ciclicas ``T_G(2,0)`` y
``T_G(0,2)`` por enumeracion explicita de las ``2^|E|`` orientaciones, la
identidad de Stanley ``T_G(2,0) = (-1)^|V| P_G(-1)`` y la reciprocidad
planar en los seis grafos canonicos; las orientaciones aciclicas de ``K4``
en R1CS binario (siete cables, diez restricciones, veinticuatro modelos,
rango 6 y ``dof 0`` frente a nueve restricciones, veintiocho modelos y un
testigo forjado con ciclo); el kit de dieciseis fixtures con la familia
``aciclico_k4`` y la falla ``omision_aciclicidad_dirigida``; la
retrocompatibilidad con ``recibo-v29`` y la guardia documental celda por
celda.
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
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_TUTTE_ACICLICO_K4_R1CS
    as CASOS_ACICLICO_K4, construir_tutte_aciclico_k4_r1cs)
from auditoria_fp.kit_auditoria import (  # noqa: E402
    ESQUEMA_KIT, ESQUEMA_LOTE, FAMILIAS_FALLA_KIT, FIXTURES_KIT,
    REGIMENES_GRADOS_LIBERTAD, auditar_lote_r1cs, exportar_kit_auditoria,
    verificar_kit_auditoria)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    ACICLICO_K4_CANONICO, ACICLICO_K4_FORJADO,
    ARISTAS_TUTTE_ACICLICO_K4_R1CS, COMPUERTAS_ACICLICAS_K4,
    MODELOS_ACICLICO_K4_BLINDADO, MODELOS_ACICLICO_K4_SUBRESTRINGIDO,
    NODOS_TUTTE_ACICLICO_K4_R1CS, NOMBRES_TUTTE_ACICLICO_K4_R1CS,
    TRIANGULOS_ACICLICOS_K4, auditar_tutte_aciclico_k4_r1cs,
    construir_tutte_aciclico_k4_r1cs_bn254, perfil_jacobiano_fp)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, json_canonico, sellar, sha256_canonico,
    verificar_recibo)
from auditoria_fp.tutte import (  # noqa: E402
    GRAFOS_ORIENTACIONES_ACICLICAS, ORIENTACIONES_ACICLICAS_CANONICAS,
    auditar_tutte_orientaciones_aciclicas, orientaciones_aciclicas)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

NOMBRES_ACICLICO = ("tutte_aciclico_k4_blindado_bn254",
                    "tutte_aciclico_k4_con_ciclo_bn254")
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
REGIMENES_KIT = {
    "tutte_flujo_sin_ceros_sellada_bn254": "maleable_discreto",
    "tutte_flujo_sin_ceros_forjable_bn254": "maleable_discreto",
    "tutte_dag_aciclico_sellada_bn254": "maleable_discreto",
    "tutte_dag_aciclico_forjable_bn254": "subrestringido_continuo",
    "tutte_bipolar_sellada_bn254": "maleable_discreto",
    "tutte_bipolar_forjable_bn254": "subrestringido_continuo",
    "tutte_calibre_sellada_bn254": "rigido_unico",
    "tutte_calibre_maleable_bn254": "subrestringido_continuo",
    "tutte_flujo_v4_blindado_bn254": "maleable_discreto",
    "tutte_flujo_v4_cero_permitido_bn254": "maleable_discreto",
    "tutte_ciclos_f2_blindado_bn254": "maleable_discreto",
    "tutte_ciclos_f2_subrestringido_bn254": "subrestringido_continuo",
    "tutte_biciclos_f2_blindado_bn254": "maleable_discreto",
    "tutte_biciclos_f2_subrestringido_bn254": "subrestringido_continuo",
    "tutte_aciclico_k4_blindado_bn254": "maleable_discreto",
    "tutte_aciclico_k4_con_ciclo_bn254": "maleable_discreto",
    "laplaciano_k4_blindado_bn254": "rigido_unico",
    "laplaciano_k4_sin_calibre_bn254": "subrestringido_continuo",
}
REDUNDANCIAS_KIT = {
    "tutte_flujo_sin_ceros_sellada_bn254": 10,
    "tutte_flujo_sin_ceros_forjable_bn254": 4,
    "tutte_dag_aciclico_sellada_bn254": 6,
    "tutte_dag_aciclico_forjable_bn254": 0,
    "tutte_bipolar_sellada_bn254": 12,
    "tutte_bipolar_forjable_bn254": 8,
    "tutte_calibre_sellada_bn254": 13,
    "tutte_calibre_maleable_bn254": 12,
    "tutte_flujo_v4_blindado_bn254": 14,
    "tutte_flujo_v4_cero_permitido_bn254": 13,
    "tutte_ciclos_f2_blindado_bn254": 4,
    "tutte_ciclos_f2_subrestringido_bn254": 2,
    "tutte_biciclos_f2_blindado_bn254": 7,
    "tutte_biciclos_f2_subrestringido_bn254": 6,
    "tutte_aciclico_k4_blindado_bn254": 4,
    "tutte_aciclico_k4_con_ciclo_bn254": 3,
    "laplaciano_k4_blindado_bn254": 1,
    "laplaciano_k4_sin_calibre_bn254": 1,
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


class TestOrientacionesAciclicas(unittest.TestCase):
    """H_ZK_68: orientaciones aciclicas, totalmente ciclicas y Stanley."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_tutte_orientaciones_aciclicas()
        cls.grafos = cls.teoria["grafos"]

    def test_metodo_y_grafos(self):
        self.assertEqual(self.teoria["metodo"],
                         "tutte_orientaciones_aciclicas")
        self.assertEqual(self.teoria["campo"], "int")
        self.assertIs(self.teoria["verificado"], True)
        self.assertEqual(set(self.grafos),
                         set(GRAFOS_ORIENTACIONES_ACICLICAS))
        self.assertTrue(_sin_float(self.teoria))

    def test_valores_canonicos(self):
        for nombre in GRAFOS_ORIENTACIONES_ACICLICAS:
            informe = self.grafos[nombre]
            canonico = ORIENTACIONES_ACICLICAS_CANONICAS[nombre]
            self.assertEqual(informe["aciclicas_polinomio"],
                             canonico["aciclicas"], nombre)
            self.assertEqual(informe["totalmente_ciclicas_polinomio"],
                             canonico["totalmente_ciclicas"], nombre)
            self.assertEqual(informe["dual_aciclicas_polinomio"],
                             canonico["dual_aciclicas"], nombre)
            self.assertEqual(
                informe["dual_totalmente_ciclicas_polinomio"],
                canonico["dual_totalmente_ciclicas"], nombre)

    def test_enumeracion_exacta(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(informe["orientaciones_totales"],
                             1 << len(informe["aristas"]), nombre)
            self.assertEqual(informe["identidad_aciclicas"], True, nombre)
            self.assertEqual(informe["identidad_totalmente_ciclicas"],
                             True, nombre)
            self.assertEqual(informe["aciclicas_polinomio"],
                             informe["aciclicas_enumeradas"], nombre)
            self.assertEqual(informe["totalmente_ciclicas_polinomio"],
                             informe["totalmente_ciclicas_enumeradas"],
                             nombre)
            self.assertEqual(informe["dual_orientaciones_totales"],
                             1 << len(informe["dual_aristas"]), nombre)

    def test_identidad_de_estanley(self):
        valores = {"K4": 24, "C3": 6, "C4": 14, "K13": 8, "W": 18,
                   "Pata": 72}
        for nombre, informe in self.grafos.items():
            signo = -1 if informe["nodos"] % 2 else 1
            self.assertEqual(informe["signo_vertices"], signo, nombre)
            self.assertEqual(
                informe["aciclicas_polinomio"],
                signo * informe["polinomio_cromatico_menos1"], nombre)
            self.assertIs(informe["identidad_estanley"], True, nombre)
            self.assertEqual(informe["aciclicas_polinomio"],
                             valores[nombre], nombre)
        self.assertEqual(self.grafos["K4"]["polinomio_cromatico_menos1"],
                         24)

    def test_reciprocidad_planar(self):
        for nombre, informe in self.grafos.items():
            self.assertIs(informe["reciprocidad_planar"], True, nombre)
            self.assertIs(informe["reciprocidad_enumerada"], True, nombre)
            self.assertEqual(informe["aciclicas_polinomio"],
                             informe["dual_totalmente_ciclicas_polinomio"],
                             nombre)
            self.assertEqual(
                informe["totalmente_ciclicas_polinomio"],
                informe["dual_aciclicas_polinomio"], nombre)
            self.assertEqual(informe["aciclicas_enumeradas"],
                             informe["dual_totalmente_ciclicas_enumeradas"],
                             nombre)

    def test_totalmente_ciclicas_canonicas(self):
        esperado = {"K4": 24, "C3": 2, "C4": 2, "K13": 0, "W": 6,
                    "Pata": 0}
        for nombre, valor in esperado.items():
            self.assertEqual(
                self.grafos[nombre]["totalmente_ciclicas_polinomio"],
                valor, nombre)

    def test_orientaciones_por_grafo(self):
        for nombre in GRAFOS_ORIENTACIONES_ACICLICAS:
            self.assertEqual(orientaciones_aciclicas(nombre),
                             self.grafos[nombre], nombre)
        with self.assertRaises(KeyError):
            orientaciones_aciclicas("K5")


class TestAciclicoK4R1CS(unittest.TestCase):
    """H_ZK_69: orientaciones aciclicas de K4 en R1CS binario."""

    @classmethod
    def setUpClass(cls):
        cls.modulos = {
            nombre: construir_tutte_aciclico_k4_r1cs_bn254(blindada)
            for nombre, blindada in (("blindado", True),
                                     ("con_ciclo", False))}
        cls.resultados = {
            nombre: auditar_tutte_aciclico_k4_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))
            for nombre, modulo in cls.modulos.items()}

    def test_cables_y_triangulos(self):
        self.assertEqual(len(NOMBRES_TUTTE_ACICLICO_K4_R1CS), 7)
        self.assertEqual(NOMBRES_TUTTE_ACICLICO_K4_R1CS[0], "one")
        self.assertEqual(NODOS_TUTTE_ACICLICO_K4_R1CS, 4)
        self.assertEqual(len(ARISTAS_TUTTE_ACICLICO_K4_R1CS), 6)
        self.assertEqual(len(COMPUERTAS_ACICLICAS_K4), 4)
        self.assertEqual(len(TRIANGULOS_ACICLICOS_K4), 4)
        self.assertEqual(len(ACICLICO_K4_CANONICO), 6)
        self.assertEqual(len(ACICLICO_K4_FORJADO), 6)
        for resultado in self.resultados.values():
            self.assertEqual(resultado["n_wires"], 7)
            self.assertEqual(resultado["nodos"], 4)
            self.assertEqual(len(resultado["aristas"]), 6)
            self.assertTrue(_sin_float(resultado))

    def test_blindado(self):
        resultado = self.resultados["blindado"]
        self.assertEqual(resultado["n_constraints"], 10)
        self.assertEqual(resultado["n_modelos"], MODELOS_ACICLICO_K4_BLINDADO)
        self.assertEqual(resultado["n_modelos_binarios"],
                         MODELOS_ACICLICO_K4_BLINDADO)
        self.assertEqual(resultado["n_modelos_esperados"],
                         MODELOS_ACICLICO_K4_BLINDADO)
        self.assertIs(resultado["modelos_exactos"], True)
        self.assertTrue(resultado["booleanas_completas"])
        self.assertTrue(resultado["certificado_aciclico"])
        self.assertTrue(resultado["compuerta_t3"])
        self.assertTrue(resultado["compuertas_validas"])
        self.assertTrue(resultado["aciclico"])
        self.assertTrue(resultado["booleanos"])
        self.assertFalse(resultado["continuo"])
        self.assertFalse(resultado["hay_forja"])
        self.assertIsNone(resultado["testigo_forjado"])
        self.assertIsNone(resultado["residuos_forjado"])
        self.assertEqual(resultado["rango_jacobiano_fp"], 6)
        self.assertEqual(resultado["grados_libertad_locales"], 0)
        self.assertEqual(resultado["rc"], 0)
        self.assertEqual(resultado["clasificacion"],
                         "aciclico_k4_certificado")

    def test_modelos_blindados(self):
        modelos = self.resultados["blindado"]["modelos"]
        self.assertEqual(len(modelos), 24)
        self.assertTrue(all(modelo["aciclico"] for modelo in modelos))
        for modelo in modelos:
            self.assertEqual(modelo["testigo"][0], 1)
            self.assertEqual(len(modelo["testigo"]), 7)
            self.assertEqual(len(modelo["d"]), 6)
            self.assertEqual(len(modelo["u"]), 4)
            for valor in modelo["u"]:
                self.assertIn(valor, (0, 1))

    def test_con_ciclo(self):
        resultado = self.resultados["con_ciclo"]
        self.assertEqual(resultado["n_constraints"], 9)
        self.assertEqual(resultado["n_modelos_binarios"],
                         MODELOS_ACICLICO_K4_SUBRESTRINGIDO)
        self.assertIsNone(resultado["n_modelos"])
        self.assertIsNone(resultado["n_modelos_esperados"])
        self.assertTrue(resultado["booleanas_completas"])
        self.assertFalse(resultado["certificado_aciclico"])
        self.assertFalse(resultado["compuerta_t3"])
        self.assertTrue(resultado["continuo"])
        self.assertTrue(resultado["hay_forja"])
        self.assertEqual(resultado["rango_jacobiano_fp"], 6)
        self.assertEqual(resultado["grados_libertad_locales"], 0)
        self.assertEqual(resultado["rc"], 2)
        self.assertEqual(resultado["clasificacion"],
                         "vulnerable_aciclico_k4_con_ciclo")

    def test_testigo_forjado(self):
        resultado = self.resultados["con_ciclo"]
        self.assertEqual(resultado["testigo_forjado"],
                         [1] + list(ACICLICO_K4_FORJADO))
        self.assertTrue(resultado["forjado_reparsea"])
        self.assertTrue(resultado["forjado_satisface_r1cs"])
        self.assertFalse(resultado["residuos_forjado"]["aciclico"])
        self.assertFalse(resultado["residuos_forjado"]["booleanos"])
        self.assertEqual(len(resultado["wtns_forjado_sha256"]), 64)
        self.assertEqual(resultado["residuos_forjado"]["d"],
                         list(ACICLICO_K4_FORJADO))
        self.assertFalse(
            resultado["residuos_forjado"]["compuertas_validas"])

    def test_booleanas_por_cable(self):
        blindado = self.resultados["blindado"]["booleanas"]
        self.assertEqual(set(blindado),
                         set(NOMBRES_TUTTE_ACICLICO_K4_R1CS[1:]))
        for entrada in blindado.values():
            self.assertTrue(entrada["sellada"])
        con_ciclo = self.resultados["con_ciclo"]["booleanas"]
        for entrada in con_ciclo.values():
            self.assertTrue(entrada["sellada"])

    def test_jacobiano_del_modulo(self):
        for nombre, modulo in self.modulos.items():
            perfil = perfil_jacobiano_fp(
                bytes.fromhex(modulo["r1cs_hex"]),
                bytes.fromhex(modulo["wtns_hex"]))
            self.assertEqual(perfil["n_wires"], 7, nombre)
            self.assertEqual(perfil["rango_jacobiano_fp"], 6, nombre)
            self.assertEqual(perfil["grados_libertad_locales"],
                             perfil["n_wires"] - 1
                             - perfil["rango_jacobiano_fp"], nombre)

    def test_construir_casos(self):
        entradas = construir_tutte_aciclico_k4_r1cs()
        self.assertEqual({entrada["nombre"] for entrada in entradas},
                         set(NOMBRES_ACICLICO))
        self.assertEqual(CASOS_ACICLICO_K4, set(NOMBRES_ACICLICO))
        for entrada in entradas:
            self.assertTrue(entrada["verificado"])
            self.assertTrue(entrada["modulo"]["sym"].strip()
                            .endswith("6,6,0,d5"))


class TestAciclicoK4CLI(unittest.TestCase):
    """Rutas de linea de comandos de H_ZK_69."""

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.base = self._temporal.name
        self.modulos = {
            nombre: construir_tutte_aciclico_k4_r1cs_bn254(blindada)
            for nombre, blindada in (("blindado", True),
                                     ("con_ciclo", False))}
        self.rutas = {
            nombre: _escribir_modulo(self.base, nombre, modulo)
            for nombre, modulo in self.modulos.items()}

    def tearDown(self):
        self._temporal.cleanup()

    def _argumentos(self, rutas):
        return ["--auditar-tutte-aciclico-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]]

    def test_blindado_rc0(self):
        rc, salida = _ejecutar_cli(
            self._argumentos(self.rutas["blindado"]), self.base)
        self.assertEqual(rc, 0, salida)
        self.assertIn("aciclico_k4_certificado", salida)

    def test_con_ciclo_rc2(self):
        rc, salida = _ejecutar_cli(
            self._argumentos(self.rutas["con_ciclo"]), self.base)
        self.assertEqual(rc, 2, salida)
        self.assertIn("vulnerable_aciclico_k4_con_ciclo", salida)
        self.assertIn("forja", salida)

    def test_json(self):
        rc, salida = _ejecutar_cli(
            self._argumentos(self.rutas["blindado"]) + ["--json"],
            self.base)
        self.assertEqual(rc, 0, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["n_wires"], 7)
        self.assertEqual(datos["n_constraints"], 10)
        self.assertEqual(datos["n_modelos"], 24)
        self.assertEqual(datos["rango_jacobiano_fp"], 6)
        self.assertEqual(datos["grados_libertad_locales"], 0)
        self.assertTrue(datos["aciclico"])

    def test_r1cs_corrupto_rc1(self):
        rutas = _escribir_modulo(self.base, "roto",
                                 self.modulos["blindado"])
        with open(rutas["r1cs"], "wb") as f:
            f.write(b"r1cs-aciclico-k4-corrupto")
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
            ["--auditar-tutte-aciclico-r1cs", rutas["r1cs"],
             "--wtns", rutas["wtns"]], self.base)
        self.assertEqual(rc, 2, salida)
        self.assertIn("requiere --sym y --wtns", salida)


class TestKitV210(unittest.TestCase):
    """H_ZK_70: kit de dieciseis fixtures y familia aciclico_k4."""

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
        self.assertEqual(reporte["version"], "2.13.0")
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
            nombre = entrada["nombre"]
            perfil = entrada["perfil_estructural"]
            self.assertEqual(
                (perfil["cables"], perfil["restricciones"],
                 perfil["beta1"]),
                PERFILES_KIT[nombre])
            self.assertEqual(
                (entrada["rango_jacobiano_fp"],
                 entrada["grados_libertad_locales"]),
                RANGOS_KIT[nombre])
            self.assertEqual(entrada["regimen_grados_libertad"],
                             REGIMENES_KIT[nombre])
            self.assertEqual(entrada["redundancia_restricciones"],
                             REDUNDANCIAS_KIT[nombre])

    def test_identidad_de_redundancia(self):
        with open(os.path.join(self.kit, "reporte.json"),
                  encoding="utf-8") as f:
            reporte = json.load(f)
        for entrada in reporte["fixtures"]:
            nombre = entrada["nombre"]
            rango = entrada["rango_jacobiano_fp"]
            dof = entrada["grados_libertad_locales"]
            restricciones = entrada["n_constraints"]
            redundancia = entrada["redundancia_restricciones"]
            self.assertEqual(redundancia, restricciones - rango, nombre)
            self.assertEqual((entrada["n_wires"] - 1) - dof, rango, nombre)
            self.assertEqual(restricciones - redundancia, rango, nombre)

    def test_reporte_sarif(self):
        with open(os.path.join(self.kit, "reporte.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        resultados = sarif["runs"][0]["results"]
        self.assertEqual(len(resultados), 18)
        for resultado in resultados:
            propiedades = resultado["properties"]
            self.assertIn("redundancia_restricciones", propiedades)
            self.assertEqual(
                propiedades["redundancia_restricciones"],
                propiedades["n_constraints"]
                - propiedades["rango_jacobiano_fp"])

    def test_familia_aciclico_k4(self):
        aciclicos = [entrada for entrada in self.exportacion["fixtures"]
                     if entrada["familia"] == "aciclico_k4"]
        self.assertEqual(len(aciclicos), 2)
        self.assertEqual([entrada["familia_falla"] for entrada in aciclicos],
                         ["ninguna", "omision_aciclicidad_dirigida"])
        self.assertEqual([entrada["rc"] for entrada in aciclicos], [0, 2])
        self.assertEqual(
            [entrada["redundancia_restricciones"] for entrada in aciclicos],
            [4, 3])
        self.assertEqual(
            [entrada["clasificacion"] for entrada in aciclicos],
            ["aciclico_k4_certificado",
             "vulnerable_aciclico_k4_con_ciclo"])

    def test_tricotomia(self):
        with open(os.path.join(self.kit, "reporte.json"),
                  encoding="utf-8") as f:
            reporte = json.load(f)
        vistos = {entrada["regimen_grados_libertad"]
                  for entrada in reporte["fixtures"]}
        self.assertEqual(vistos, set(REGIMENES_GRADOS_LIBERTAD))
        rigidos = [entrada["nombre"] for entrada in reporte["fixtures"]
                   if entrada["regimen_grados_libertad"] == "rigido_unico"]
        self.assertEqual(rigidos, ["tutte_calibre_sellada_bn254",
                                   "laplaciano_k4_blindado_bn254"])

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
        self.assertEqual(
            [entrada["familia_falla"] for entrada in lote["fixtures"]],
            list(FAMILIAS_FALLA_KIT))
        for indice, entrada in enumerate(lote["fixtures"]):
            nombre = FIXTURES_KIT[indice][0]
            self.assertEqual(
                (entrada["rango_jacobiano_fp"],
                 entrada["grados_libertad_locales"]),
                RANGOS_KIT[nombre])
            self.assertEqual(entrada["redundancia_restricciones"],
                             REDUNDANCIAS_KIT[nombre])
            self.assertEqual(entrada["redundancia_restricciones"],
                             entrada["n_constraints"]
                             - entrada["rango_jacobiano_fp"])
        with open(os.path.join(salida, "lote.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        resultados = sarif["runs"][0]["results"]
        self.assertEqual(len(resultados), 18)
        for resultado in resultados:
            self.assertIn("redundancia_restricciones",
                          resultado["properties"])

    def test_mutacion_de_fixture_rc1(self):
        mutado = os.path.join(self.base, "kit_mutado")
        exportar_kit_auditoria(mutado)
        ruta = os.path.join(mutado, "fixtures", "fixture_14.r1cs")
        with open(ruta, "rb") as f:
            datos = bytearray(f.read())
        datos[-1] ^= 1
        with open(ruta, "wb") as f:
            f.write(datos)
        self.assertEqual(verificar_kit_auditoria(mutado), 1)

    def test_mutacion_de_redundancia_rc1(self):
        mutado = os.path.join(self.base, "kit_redundancia")
        exportar_kit_auditoria(mutado)
        ruta = os.path.join(mutado, "reporte.json")
        with open(ruta, encoding="utf-8") as f:
            reporte = json.load(f)
        reporte["fixtures"][15]["redundancia_restricciones"] = 4
        with open(ruta, "w", encoding="utf-8", newline="\n") as f:
            f.write(json_canonico(reporte))
        self.assertEqual(verificar_kit_auditoria(mutado), 1)


class TestReciboV210(unittest.TestCase):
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
        self.assertEqual(set(self.recibo["tutte_orientaciones_aciclicas"]),
                         {"metodo", "campo", "grafos", "verificado"})
        self.assertEqual(
            set(self.recibo["tutte_orientaciones_aciclicas"]["grafos"]),
            set(GRAFOS_ORIENTACIONES_ACICLICAS))
        bloque = self.recibo["tutte_aciclico_k4_r1cs"]
        self.assertEqual(len(bloque), 2)
        self.assertEqual({entrada["nombre"] for entrada in bloque},
                         set(NOMBRES_ACICLICO))

    def test_orientaciones_coincide(self):
        self.assertEqual(self.recibo["tutte_orientaciones_aciclicas"],
                         auditar_tutte_orientaciones_aciclicas())

    def test_aciclico_k4_coincide(self):
        self.assertEqual(self.recibo["tutte_aciclico_k4_r1cs"],
                         construir_tutte_aciclico_k4_r1cs())

    def test_secciones_previas_intactas(self):
        for clave in ("tutte_flujo_nowhere_zero", "tutte_flujo_v4_r1cs",
                      "tutte_greene_zaslavsky",
                      "tutte_calibre_maleabilidad_r1cs",
                      "tutte_beta_bipolar", "tutte_bipolar_r1cs",
                      "tutte_potts_fk", "tutte_dag_aciclico_r1cs",
                      "tutte_flujos_sin_ceros", "circuitos_binarios",
                      "tutte_ciclos_cortes_f2", "tutte_ciclos_f2_r1cs",
                      "tutte_biciclos_f2", "tutte_biciclos_f2_r1cs"):
            self.assertIn(clave, self.recibo)

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_texto_verificador_define_v210(self):
        for nombre in ("v210_verificar_tutte_orientaciones_aciclicas",
                       "v210_teoria_orientaciones",
                       "v210_informe_orientaciones",
                       "v210_verificar_tutte_aciclico_k4_r1cs",
                       "v210_auditar_aciclico_esperado",
                       "v210_residuos_aciclico"):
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

    def test_verificador_rechaza_orientaciones_manipuladas(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_orientaciones_aciclicas"]["grafos"]["K4"][
            "aciclicas_polinomio"] = 23
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_aciclico_r1cs_manipulados(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_aciclico_k4_r1cs"][1]["resultado"][
            "rango_jacobiano_fp"] = 5
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_un_byte_del_modulo(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_aciclico_k4_r1cs"][0]
        hex_actual = entrada["modulo"]["r1cs_hex"]
        entrada["modulo"]["r1cs_hex"] = (
            hex_actual[:-2] + ("00" if hex_actual[-2:] != "00" else "01"))
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_retrocompatibilidad_v29(self):
        anterior = copy.deepcopy(self.recibo)
        del anterior["tutte_orientaciones_aciclicas"]
        del anterior["tutte_aciclico_k4_r1cs"]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v29"
        anterior["version"] = "2.9.0"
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


def _comparar_orientaciones(filas, grafos):
    claves = []
    for fila in filas:
        clave = CLAVES[_grafo(fila[0])]
        claves.append(clave)
        informe = grafos[clave]
        if int(fila[1]) != informe["aciclicas_polinomio"]:
            raise AssertionError("%s: T_G(2,0) no coincide" % clave)
        if int(fila[2]) != informe["totalmente_ciclicas_polinomio"]:
            raise AssertionError("%s: T_G(0,2) no coincide" % clave)
        if int(fila[3]) != informe["dual_aciclicas_polinomio"]:
            raise AssertionError("%s: dual aciclicas no coincide" % clave)
        if int(fila[4]) != informe["dual_totalmente_ciclicas_polinomio"]:
            raise AssertionError("%s: dual ciclicas no coincide" % clave)
        if fila[5] != ("sí" if informe["identidad_estanley"] else "no"):
            raise AssertionError("%s: Stanley no coincide" % clave)
        if fila[6] != ("sí" if informe["reciprocidad_planar"] else "no"):
            raise AssertionError("%s: reciprocidad no coincide" % clave)
    if set(claves) != set(GRAFOS_ORIENTACIONES_ACICLICAS):
        raise AssertionError("faltan o sobran grafos: %r" % sorted(claves))


def _comparar_aciclico_r1cs(filas, entradas):
    nombres = []
    for fila in filas:
        nombre = fila[0].strip("`")
        nombres.append(nombre)
        resultado = entradas[nombre]
        if int(fila[1]) != resultado["n_wires"]:
            raise AssertionError("%s: cables no coinciden" % nombre)
        if int(fila[2]) != resultado["n_constraints"]:
            raise AssertionError("%s: restricciones no coinciden" % nombre)
        if int(fila[3]) != resultado["n_modelos_binarios"]:
            raise AssertionError("%s: modelos no coinciden" % nombre)
        if fila[4] != ("sí" if resultado["booleanas_completas"] else "no"):
            raise AssertionError("%s: booleanas no coinciden" % nombre)
        if fila[5] != ("sí" if resultado["compuerta_t3"] else "no"):
            raise AssertionError("%s: compuerta T3 no coincide" % nombre)
        if int(fila[6]) != resultado["rango_jacobiano_fp"]:
            raise AssertionError("%s: rango no coincide" % nombre)
        if int(fila[7]) != resultado["grados_libertad_locales"]:
            raise AssertionError("%s: grados de libertad no coinciden"
                                 % nombre)
        if int(fila[8]) != (resultado["n_constraints"]
                            - resultado["rango_jacobiano_fp"]):
            raise AssertionError("%s: redundancia no coincide" % nombre)
        if fila[9] != ("sí" if resultado["hay_forja"] else "no"):
            raise AssertionError("%s: forja no coincide" % nombre)
        if int(fila[10]) != resultado["rc"]:
            raise AssertionError("%s: RC no coincide" % nombre)
        if fila[11].strip("`") != resultado["clasificacion"]:
            raise AssertionError("%s: clasificacion no coincide" % nombre)
    if set(nombres) != set(NOMBRES_ACICLICO):
        raise AssertionError("faltan o sobran casos: %r" % sorted(nombres))


def _comparar_redundancia(filas, fixtures):
    nombres = []
    for fila in filas:
        nombre = fila[0].strip("`")
        nombres.append(nombre)
        fixture = fixtures[nombre]
        if fila[1].strip("`") != fixture["familia"]:
            raise AssertionError("%s: familia no coincide" % nombre)
        if int(fila[2]) != fixture["n_constraints"]:
            raise AssertionError("%s: restricciones no coinciden" % nombre)
        if int(fila[3]) != fixture["rango_jacobiano_fp"]:
            raise AssertionError("%s: rango no coincide" % nombre)
        if int(fila[4]) != fixture["redundancia_restricciones"]:
            raise AssertionError("%s: redundancia no coincide" % nombre)
        identidad = ((fixture["n_wires"] - 1)
                     - fixture["grados_libertad_locales"]
                     == fixture["n_constraints"]
                     - fixture["redundancia_restricciones"]
                     == fixture["rango_jacobiano_fp"])
        if fila[5] != ("sí" if identidad else "no"):
            raise AssertionError("%s: identidad de redundancia no coincide"
                                 % nombre)
        if int(fila[6]) != fixture["rc"]:
            raise AssertionError("%s: RC no coincide" % nombre)
    if set(nombres) != set(fixtures):
        raise AssertionError("faltan o sobran fixtures: %r"
                             % sorted(nombres))


class TestGuardiaDocumentalV210(unittest.TestCase):
    """H_ZK_68..H_ZK_70: tablas nuevas de README y TEORIA."""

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

    def test_tabla_de_orientaciones(self):
        grafos = self.recibo["tutte_orientaciones_aciclicas"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Dual totalmente cíclicas")
            _comparar_orientaciones(filas, grafos)

    def test_tabla_de_aciclico_r1cs(self):
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_aciclico_k4_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Compuerta T3")
            _comparar_aciclico_r1cs(filas, entradas)

    def test_tabla_de_redundancia(self):
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "\\(m-r\\)")
            _comparar_redundancia(filas, self.fixtures_kit)

    def test_guardia_detecta_deriva(self):
        grafos = self.recibo["tutte_orientaciones_aciclicas"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Dual totalmente cíclicas")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][1] = "23"
            with self.assertRaises(AssertionError):
                _comparar_orientaciones(alteradas, grafos)
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["tutte_aciclico_k4_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Compuerta T3")
            alteradas = [list(fila) for fila in filas]
            alteradas[1][8] = "4"
            with self.assertRaises(AssertionError):
                _comparar_aciclico_r1cs(alteradas, entradas)
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "\\(m-r\\)")
            alteradas = [list(fila) for fila in filas]
            alteradas[15][4] = "4"
            with self.assertRaises(AssertionError):
                _comparar_redundancia(alteradas, self.fixtures_kit)


if __name__ == "__main__":
    unittest.main()
