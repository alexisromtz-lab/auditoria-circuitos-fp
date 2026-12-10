"""Pruebas de H_ZK_39 (Tutte bivariado y flujos) y H_ZK_40 (R1CS de flujos).

Cubren la recurrencia exacta de contraccion-delecion sobre ``K4``, ``C3``,
``B3``, ``K_{1,3}``, ``L3``, ``C4``, el puente de Wheatstone y la pata, la
dualidad plana de Whitney por sistemas de rotacion, las evaluaciones
estructurales (arboles, bosques, subgrafos conexos, orientaciones aciclicas
y totalmente ciclicas), el polinomio de flujos nulos en ningun lugar sobre
``F_5`` y la auditoria binaria de los flujos de ``K4`` tanto sellada
(``f_e * nu_e = 1`` por arista) como forjable (arista ``f23`` muerta con
las cuatro KCL intactas), incluidas las rutas de linea de comandos, la
retrocompatibilidad con ``recibo-v19`` y la verificacion independiente del
recibo ``recibo-v217``.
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
from auditoria_fp.casos import (P_BN254,  # noqa: E402
                                tutte_flujos_r1cs_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    construir_tutte_flujos)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, auditar_tutte_flujos_r1cs,
    construir_tutte_flujos_r1cs_bn254, parsear_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, sha256_canonico, verificar_recibo)
from auditoria_fp.tutte import auditar_tutte_flujos  # noqa: E402
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
NOMBRES = ("tutte_flujos_sellada_bn254",
           "tutte_flujos_forjable_bn254")
CABLES = ["one", "f01", "f02", "f03", "f12", "f13", "f23",
          "nu01", "nu02", "nu03", "nu12", "nu13", "nu23"]
T_K4 = [[0, 1, 2], [0, 2, 3], [0, 3, 1], [1, 0, 2], [1, 1, 4],
        [2, 0, 3], [3, 0, 1]]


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
    return auditar_tutte_flujos_r1cs(
        bytes.fromhex(modulo["r1cs_hex"]),
        modulo["sym"].encode("utf-8"),
        bytes.fromhex(modulo["wtns_hex"]))


class TestTutteTeoria(unittest.TestCase):
    """H_ZK_39: polinomio de Tutte, dualidad de Whitney y flujos F_p."""

    @classmethod
    def setUpClass(cls):
        cls.teoria = auditar_tutte_flujos()
        cls.grafos = cls.teoria["grafos"]
        cls.dualidad = cls.teoria["dualidad"]

    def test_metodo_y_primo(self):
        self.assertEqual(self.teoria["metodo"],
                         "tutte_polinomio_dualidad_flujos")
        self.assertEqual(self.teoria["p"], 5)
        self.assertEqual(set(self.grafos),
                         {"K4", "C3", "B3", "K13", "L3", "C4", "W",
                          "Pata"})

    def test_k4_polinomio(self):
        self.assertEqual(self.grafos["K4"]["polinomio"], T_K4)

    def test_k4_evaluaciones(self):
        k4 = self.grafos["K4"]
        self.assertEqual(k4["T_1_1"], 16)
        self.assertEqual(k4["T_2_1"], 38)
        self.assertEqual(k4["T_1_2"], 38)
        self.assertEqual(k4["T_2_0"], 24)
        self.assertEqual(k4["T_0_2"], 24)

    def test_k4_conteos_independientes(self):
        k4 = self.grafos["K4"]
        self.assertEqual(k4["arboles"], 16)
        self.assertEqual(k4["bosques"], 38)
        self.assertEqual(k4["conexos"], 38)
        self.assertEqual(k4["orientaciones_aciclicas"], 24)
        self.assertEqual(k4["orientaciones_totalmente_ciclicas"], 24)
        for clave in ("identidad_arboles", "identidad_bosques",
                      "identidad_conexos", "identidad_aciclicas",
                      "identidad_totalmente_ciclicas",
                      "identidad_flujos"):
            self.assertTrue(k4[clave], clave)

    def test_k4_flujos_cinco(self):
        self.assertEqual(self.grafos["K4"]["flujos_F_p"], 24)
        self.assertEqual(self.grafos["K4"]["tutte_flujos_F_p"], 24)

    def test_c3_y_b3_dualidad(self):
        c3 = self.grafos["C3"]
        b3 = self.grafos["B3"]
        self.assertEqual(c3["polinomio"],
                         [[0, 1, 1], [1, 0, 1], [2, 0, 1]])
        self.assertEqual(b3["polinomio"],
                         [[0, 1, 1], [0, 2, 1], [1, 0, 1]])
        self.assertEqual(c3["flujos_F_p"], 4)
        self.assertEqual(self.dualidad["C3"]["dual_nodos"], 2)
        self.assertEqual(self.dualidad["C3"]["dual_grados"], [3, 3])

    def test_estrella_y_lazos(self):
        self.assertEqual(self.grafos["K13"]["polinomio"], [[3, 0, 1]])
        self.assertEqual(self.grafos["L3"]["polinomio"], [[0, 3, 1]])
        self.assertEqual(self.dualidad["K13"]["dual_nodos"], 1)
        self.assertEqual(self.dualidad["K13"]["dual_grados"], [6])

    def test_pata_anula_flujos(self):
        pata = self.grafos["Pata"]
        self.assertEqual(pata["puentes"], [6])
        self.assertEqual(pata["flujos_F_p"], 0)
        self.assertEqual(pata["tutte_flujos_F_p"], 0)
        self.assertTrue(pata["identidad_flujos"])

    def test_dualidad_whitney(self):
        for nombre in ("K4", "C3", "K13", "C4", "W"):
            self.assertTrue(self.dualidad[nombre]["identidad"], nombre)
            self.assertEqual(
                self.dualidad[nombre]["polinomio_dual"],
                self.dualidad[nombre]["intercambio"], nombre)
        self.assertEqual(self.dualidad["K4"]["dual_nodos"], 4)
        self.assertEqual(self.dualidad["K4"]["dual_grados"], [3, 3, 3, 3])
        self.assertTrue(self.dualidad["K4"]["dual_simple"])

    def test_todas_las_identidades(self):
        for nombre, informe in self.grafos.items():
            self.assertTrue(informe["identidad_flujos"], nombre)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.teoria))


class TestFlujosR1CS(unittest.TestCase):
    """H_ZK_40: auditoria binaria de flujos nulos en ningun lugar."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_flujos_r1cs_bn254(True)
        cls.forjable = construir_tutte_flujos_r1cs_bn254(False)
        cls.r_sellada = _auditar(cls.sellada)
        cls.r_forjable = _auditar(cls.forjable)

    def test_sellada_diez_restricciones(self):
        self.assertEqual(self.sellada["n_constraints"], 10)
        self.assertEqual(self.r_sellada["n_constraints"], 10)

    def test_forjable_cuatro_restricciones(self):
        self.assertEqual(self.forjable["n_constraints"], 4)
        self.assertEqual(self.r_forjable["n_constraints"], 4)

    def test_nombres_de_cables(self):
        self.assertEqual(self.sellada["nombres"], CABLES)
        self.assertEqual(self.r_sellada["cables"],
                         {nombre: i for i, nombre in enumerate(CABLES)})

    def test_testigo_valido(self):
        testigo = self.sellada["testigo"]
        self.assertEqual(len(testigo), 13)
        self.assertEqual(testigo[0], 1)
        self.assertEqual(testigo[1:7], [3, P - 1, P - 2, 4, P - 1, 3])
        for flujo, inverso in zip(testigo[1:7], testigo[7:13]):
            self.assertEqual(flujo * inverso % P, 1)

    def test_sellada_clasifica_seguro(self):
        self.assertEqual(self.r_sellada["clasificacion"],
                         "flujo_valido_sin_ceros")
        self.assertEqual(self.r_sellada["rc"], 0)
        self.assertTrue(self.r_sellada["bezout_sellado"])
        self.assertTrue(self.r_sellada["certificado_bezout"])
        self.assertFalse(self.r_sellada["hay_forja"])
        self.assertIsNone(self.r_sellada["testigo_forjado"])
        for sello in self.r_sellada["sellos_bezout"].values():
            self.assertTrue(sello["sellado"])

    def test_sellada_flujo_sin_ceros(self):
        self.assertTrue(self.r_sellada["flujo_sin_ceros"])
        self.assertEqual(self.r_sellada["num_ceros"], 0)
        self.assertTrue(self.r_sellada["residuos"]["kcl_valida"])
        self.assertTrue(self.r_sellada["residuos"]["bezout_valido"])
        for residuo in self.r_sellada["residuos"]["kcl"].values():
            self.assertEqual(residuo, 0)

    def test_rango_y_ciclos(self):
        for resultado in (self.r_sellada, self.r_forjable):
            self.assertEqual(resultado["rango_incidencia"], 3)
            self.assertEqual(resultado["dimension_ciclos"], 3)

    def test_forjable_clasifica_forja(self):
        self.assertEqual(self.r_forjable["clasificacion"],
                         "vulnerable_flujo_con_ceros")
        self.assertEqual(self.r_forjable["rc"], 2)
        self.assertFalse(self.r_forjable["bezout_sellado"])
        self.assertFalse(self.r_forjable["certificado_bezout"])
        self.assertTrue(self.r_forjable["hay_forja"])

    def test_forjable_arista_muerta(self):
        residuos = self.r_forjable["residuos_forjado"]
        self.assertEqual(residuos["flujos"],
                         [3, P - 1, P - 2, 1, 2, 0])
        self.assertEqual(residuos["flujos"][5], 0)
        self.assertEqual(residuos["num_ceros"], 1)
        self.assertTrue(residuos["kcl_valida"])
        self.assertFalse(residuos["flujo_sin_ceros"])
        self.assertEqual(self.r_forjable["num_aristas_muertas"], 1)

    def test_wtns_forjado_reparsea(self):
        self.assertTrue(self.r_forjable["forjado_reparsea"])
        self.assertTrue(self.r_forjable["forjado_satisface_r1cs"])
        datos = bytes.fromhex(self.r_forjable["wtns_forjado_hex"])
        self.assertEqual(parsear_wtns(datos)["witness"],
                         self.r_forjable["testigo_forjado"])

    def test_fixture_coincide(self):
        casos = {caso["nombre"]: caso for caso in tutte_flujos_r1cs_bn254()}
        self.assertEqual(set(casos), set(NOMBRES))
        sellada = casos["tutte_flujos_sellada_bn254"]
        forjable = casos["tutte_flujos_forjable_bn254"]
        self.assertEqual(sellada["testigo"], self.sellada["testigo"])
        self.assertEqual(forjable["testigo"], self.forjable["testigo"])
        self.assertEqual(
            forjable["testigo_forjado"],
            self.r_forjable["testigo_forjado"])

    def test_auditoria_rechaza_wtns_corrupto(self):
        testigo = list(self.sellada["testigo"])
        testigo[1] = 0
        from auditoria_fp.r1cs_binario import serializar_wtns
        datos = serializar_wtns(P, 32, testigo)
        with self.assertRaises(Exception):
            auditar_tutte_flujos_r1cs(
                bytes.fromhex(self.sellada["r1cs_hex"]),
                self.sellada["sym"].encode("utf-8"), datos)

    def test_auditoria_exige_sym(self):
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_tutte_flujos_r1cs(
                bytes.fromhex(self.sellada["r1cs_hex"]), None,
                bytes.fromhex(self.sellada["wtns_hex"]))

    def test_auditoria_rechaza_r1cs_truncado(self):
        datos = bytes.fromhex(self.sellada["r1cs_hex"])[:-8]
        with self.assertRaises(Exception):
            auditar_tutte_flujos_r1cs(
                datos, self.sellada["sym"].encode("utf-8"),
                bytes.fromhex(self.sellada["wtns_hex"]))


class TestCliTutteFlujos(unittest.TestCase):
    """Rutas de linea de comandos de ``--auditar-tutte-flujos-r1cs``."""

    @classmethod
    def setUpClass(cls):
        cls.sellada = construir_tutte_flujos_r1cs_bn254(True)
        cls.forjable = construir_tutte_flujos_r1cs_bn254(False)

    def setUp(self):
        self._temporal = tempfile.TemporaryDirectory()
        self.temporal = self._temporal.name

    def tearDown(self):
        self._temporal.cleanup()

    def _rutas(self, prefijo, modulo):
        return _escribir_modulo(self.temporal, prefijo, modulo)

    def _argumentos(self, rutas):
        return ["--auditar-tutte-flujos-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]]

    def test_sellada_rc0(self):
        rutas = self._rutas("sellada", self.sellada)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 0, salida)
        self.assertIn("flujo_valido_sin_ceros", salida)

    def test_forjable_rc2(self):
        rutas = self._rutas("forjable", self.forjable)
        rc, salida = _ejecutar_cli(self._argumentos(rutas), self.temporal)
        self.assertEqual(rc, 2, salida)
        self.assertIn("vulnerable_flujo_con_ceros", salida)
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

    def test_sym_ausente_rc1(self):
        rutas = self._rutas("sinsym", self.sellada)
        argumentos = ["--auditar-tutte-flujos-r1cs", rutas["r1cs"],
                      "--wtns", rutas["wtns"]]
        rc, salida = _ejecutar_cli(argumentos, self.temporal)
        self.assertEqual(rc, 2, salida)

    def test_json_sellado(self):
        rutas = self._rutas("json_sellada", self.sellada)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 0, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"], "flujo_valido_sin_ceros")
        self.assertEqual(datos["rc"], 0)

    def test_json_forjable(self):
        rutas = self._rutas("json_forjable", self.forjable)
        rc, salida = _ejecutar_cli(
            self._argumentos(rutas) + ["--json"], self.temporal)
        self.assertEqual(rc, 2, salida)
        datos = json.loads(salida)
        self.assertEqual(datos["clasificacion"],
                         "vulnerable_flujo_con_ceros")
        self.assertTrue(datos["hay_forja"])


class TestReciboV20(unittest.TestCase):
    """Recibo ``recibo-v217``, retrocompatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.19.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.19.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v219")

    def test_seccion_nueva_presente(self):
        self.assertIn("tutte_y_flujos_fp", self.recibo)
        bloque = self.recibo["tutte_y_flujos_fp"]
        self.assertEqual(set(bloque), {"teoria", "r1cs"})
        self.assertEqual({entrada["nombre"] for entrada in bloque["r1cs"]},
                         set(NOMBRES))

    def test_teoria_coincide_con_auditoria(self):
        self.assertEqual(self.recibo["tutte_y_flujos_fp"]["teoria"],
                         auditar_tutte_flujos())

    def test_r1cs_coincide_con_construccion(self):
        self.assertEqual(self.recibo["tutte_y_flujos_fp"]["r1cs"],
                         construir_tutte_flujos())

    def test_secciones_previas_intactas(self):
        for clave in ("energia_red", "thomson_malla", "flujo_malla",
                      "kron_kennelly", "estrella_triangulo",
                      "simanzik_whitney"):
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

    def test_texto_verificador_define_v20(self):
        for nombre in ("v20_verificar_tutte_y_flujos",
                       "v20_verificar_teoria",
                       "v20_verificar_r1cs"):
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

    def test_verificador_rechaza_teoria_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_y_flujos_fp"]["teoria"]["grafos"]["K4"][
            "T_1_1"] = 15
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_flujo_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_y_flujos_fp"]["r1cs"][1]
        entrada["resultado"]["residuos_forjado"]["flujos"][5] = 1
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_r1cs_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["tutte_y_flujos_fp"]["r1cs"][0]
        hex_actual = entrada["modulo"]["r1cs_hex"]
        entrada["modulo"]["r1cs_hex"] = (
            hex_actual[:-2] + ("00" if hex_actual[-2:] != "00" else "01"))
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_retrocompatibilidad_v19(self):
        anterior = copy.deepcopy(self.recibo)
        del anterior["tutte_y_flujos_fp"]
        del anterior["tutte_coloracion"]
        del anterior["tutte_fiabilidad"]
        del anterior["tutte_conectividad"]
        del anterior["tutte_flujos_sin_ceros"]
        del anterior["tutte_flujo_sin_ceros_r1cs"]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v19"
        anterior["version"] = "1.9.0"
        anterior = sellar(anterior)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_verificador(
                temporal, anterior)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)


if __name__ == "__main__":
    unittest.main()
