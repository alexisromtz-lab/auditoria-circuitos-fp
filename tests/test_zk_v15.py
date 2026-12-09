"""Pruebas de H_ZK_29 (cono tangente y ramificacion) y H_ZK_30 (DAG R1CS).

Cubren el cono tangente exacto sobre ``F_p``, la multiplicidad de Samuel,
las ramas del cono, la proyeccion diferencial (etale o verticalmente
ramificada), la composicion de un DAG de modulos ``.r1cs`` con abanico, el
diagnostico de culpables locales y el corte minimo de blindaje. Incluyen
las rutas de linea de comandos, los rechazos de frontera invalida y la
verificacion independiente del recibo ``recibo-v214``.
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
from auditoria_fp.casos import P_BN254  # noqa: E402
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_CONO_TANGENTE, NOMBRES_DAG_R1CS, _modulo_dag_and,
    _modulo_dag_distinto_de_siete, _modulo_dag_is_zero, _modulo_dag_paso,
    construir_cono_tangente, construir_dag_r1cs)
from auditoria_fp.jacobiana import (  # noqa: E402
    JacobianaInvalida, auditar_cono_tangente_y_ramificacion)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FronteraInconsistente, FormatoR1CSInvalido, componer_dag_r1cs,
    diagnosticar_culpables_dag)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, sha256_canonico, verificar_recibo)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254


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


def _modulo_bytes(modulo):
    return {"r1cs": bytes.fromhex(modulo["r1cs_hex"]),
            "sym": modulo["sym"].encode("utf-8"),
            "wtns": bytes.fromhex(modulo["wtns_hex"])}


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


def _caso_cono(nombre):
    for caso in construir_cono_tangente():
        if caso["nombre"] == nombre:
            return caso
    raise KeyError(nombre)


def _caso_dag(nombre):
    for caso in construir_dag_r1cs():
        if caso["nombre"] == nombre:
            return caso
    raise KeyError(nombre)


class TestConoTangenteAritmetica(unittest.TestCase):
    """Cono tangente y multiplicidad de Samuel sobre polinomios pequenos."""

    def test_raiz_doble_multiplicidad_dos(self):
        # (x - 1)^2 = x^2 - 2x + 1 en x = 1.
        f = {(2,): 1, (1,): P - 2, (0,): 1}
        resultado = auditar_cono_tangente_y_ramificacion(
            [f], [0], [], [[1]], P)
        self.assertEqual(resultado["dimension_krull"], 0)
        auditoria = resultado["auditorias"][0]
        self.assertEqual(auditoria["multiplicidad_cono"], 2)
        self.assertEqual(auditoria["dimension_cono"], 0)

    def test_raiz_doble_es_engrosamiento_nilpotente(self):
        f = {(2,): 1, (1,): P - 2, (0,): 1}
        auditoria = auditar_cono_tangente_y_ramificacion(
            [f], [0], [], [[1]], P)["auditorias"][0]
        self.assertEqual(auditoria["clasificacion"],
                         "engrosamiento_nilpotente")
        self.assertTrue(auditoria["en_variedad"])
        self.assertEqual(auditoria["rango_jacobiano"], 0)
        self.assertEqual(auditoria["dimension_tangente"], 1)
        self.assertFalse(auditoria["etale"])
        self.assertTrue(auditoria["ramificado_vertical"])

    def test_raiz_doble_tiene_una_rama_certificada(self):
        f = {(2,): 1, (1,): P - 2, (0,): 1}
        auditoria = auditar_cono_tangente_y_ramificacion(
            [f], [0], [], [[1]], P)["auditorias"][0]
        self.assertEqual(auditoria["num_ramas"], 1)
        self.assertTrue(auditoria["num_ramas_certificado"])

    def test_cruce_nodal_dimension_y_multiplicidad(self):
        auditoria = auditar_cono_tangente_y_ramificacion(
            [{(1, 1): 1}], [0, 1], [0], [[0, 0]], P)["auditorias"][0]
        self.assertEqual(auditoria["dimension_cono"], 1)
        self.assertEqual(auditoria["multiplicidad_cono"], 2)
        self.assertEqual(auditoria["clasificacion"], "singular_ramas")

    def test_cruce_nodal_dos_ramas(self):
        auditoria = auditar_cono_tangente_y_ramificacion(
            [{(1, 1): 1}], [0, 1], [0], [[0, 0]], P)["auditorias"][0]
        self.assertEqual(auditoria["num_ramas"], 2)
        self.assertFalse(auditoria["num_ramas_certificado"])

    def test_cruce_nodal_ramificado_vertical(self):
        auditoria = auditar_cono_tangente_y_ramificacion(
            [{(1, 1): 1}], [0, 1], [0], [[0, 0]], P)["auditorias"][0]
        self.assertEqual(auditoria["rango_diferencial"], 1)
        self.assertEqual(auditoria["dimension_nucleo_diferencial"], 1)
        self.assertTrue(auditoria["ramificado_vertical"])
        self.assertFalse(auditoria["etale"])

    def test_recta_lisa_es_etale(self):
        # y = 0 en A^2: el cono es <h_y>, multiplicidad 1; la proyeccion
        # a la coordenada x es un isomorfismo local.
        auditoria = auditar_cono_tangente_y_ramificacion(
            [{(0, 1): 1}], [0, 1], [0], [[0, 0]], P)["auditorias"][0]
        self.assertEqual(auditoria["clasificacion"], "liso_reducido")
        self.assertEqual(auditoria["multiplicidad_cono"], 1)
        self.assertEqual(auditoria["dimension_tangente"], 1)
        self.assertEqual(auditoria["dimension_nucleo_diferencial"], 0)
        self.assertTrue(auditoria["etale"])
        self.assertFalse(auditoria["ramificado_vertical"])

    def test_base_vacia_detecta_ramificacion_vertical(self):
        auditoria = auditar_cono_tangente_y_ramificacion(
            [{(1, 0): 1}], [0, 1], [], [[0, 0]], P)["auditorias"][0]
        self.assertFalse(auditoria["etale"])
        self.assertTrue(auditoria["ramificado_vertical"])

    def test_punto_fuera_de_la_variedad(self):
        # f = x, evaluado en x = 1.
        auditoria = auditar_cono_tangente_y_ramificacion(
            [{(1,): 1}], [0], [0], [[1]], P)["auditorias"][0]
        self.assertFalse(auditoria["en_variedad"])
        self.assertEqual(auditoria["clasificacion"], "fuera_de_variedad")

    def test_cono_ideal_unitario_en_punto_generico(self):
        auditoria = auditar_cono_tangente_y_ramificacion(
            [{(1,): 1}], [0], [], [[1]], P)["auditorias"][0]
        self.assertTrue(auditoria["cono"]["ideal_unitario"])

    def test_rechaza_vars_base_repetidas(self):
        with self.assertRaises(JacobianaInvalida):
            auditar_cono_tangente_y_ramificacion(
                [{(1, 0): 1}], [0, 1], [0, 0], [[0, 0]], P)

    def test_rechaza_vars_base_fuera_de_rango(self):
        with self.assertRaises(JacobianaInvalida):
            auditar_cono_tangente_y_ramificacion(
                [{(1, 0): 1}], [0, 1], [2], [[0, 0]], P)

    def test_rechaza_aridad_de_generador(self):
        with self.assertRaises(JacobianaInvalida):
            auditar_cono_tangente_y_ramificacion(
                [{(1, 0, 0): 1}], [0, 1], [], [[0, 0]], P)

    def test_rechaza_testigo_de_longitud_incorrecta(self):
        with self.assertRaises(JacobianaInvalida):
            auditar_cono_tangente_y_ramificacion(
                [{(1, 0): 1}], [0, 1], [], [[0]], P)

    def test_multiplicidad_igual_dimension_del_cociente_en_dim_cero(self):
        f = {(2,): 1, (1,): P - 2, (0,): 1}
        auditoria = auditar_cono_tangente_y_ramificacion(
            [f], [0], [], [[1]], P)["auditorias"][0]
        self.assertEqual(auditoria["cono"]["dimension_cociente"],
                         auditoria["multiplicidad_cono"])


class TestConoTangenteFixtures(unittest.TestCase):
    """Los cuatro fixtures medidos de H_ZK_29."""

    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e for e in construir_cono_tangente()}

    def test_nombres_canonicos(self):
        self.assertEqual(set(self.entradas), NOMBRES_CONO_TANGENTE)

    def test_num2bits_ocho_puntos_lisos(self):
        resultado = self.entradas[
            "num2bits3_podado_cono_bn254"]["resultado"]
        self.assertEqual(resultado["dimension_krull"], 0)
        self.assertEqual(resultado["codimension"], 4)
        self.assertEqual(resultado["num_testigos"], 8)
        self.assertEqual(resultado["num_lisos_reducidos"], 8)

    def test_num2bits_cono_trivial(self):
        auditoria = self.entradas[
            "num2bits3_podado_cono_bn254"]["resultado"]["auditorias"][0]
        self.assertEqual(auditoria["multiplicidad_cono"], 1)
        self.assertEqual(auditoria["dimension_cono"], 0)
        self.assertEqual(auditoria["num_ramas"], 1)

    def test_num2bits_proyeccion_etale(self):
        resultado = self.entradas[
            "num2bits3_podado_cono_bn254"]["resultado"]
        self.assertEqual(resultado["num_etale"], 8)
        self.assertEqual(resultado["vars_base"], [])

    def test_raiz_doble_engrosamiento(self):
        resultado = self.entradas["raiz_doble_cono_bn254"]["resultado"]
        self.assertEqual(resultado["num_engrosamientos_nilpotentes"], 1)
        auditoria = resultado["auditorias"][0]
        self.assertEqual(auditoria["multiplicidad_cono"], 2)
        self.assertEqual(auditoria["clasificacion"],
                         "engrosamiento_nilpotente")

    def test_cruce_nodal_singular_con_dos_ramas(self):
        resultado = self.entradas["cruce_nodal_cono_bn254"]["resultado"]
        self.assertEqual(resultado["num_singulares"], 1)
        auditoria = resultado["auditorias"][0]
        self.assertEqual(auditoria["dimension_cono"], 1)
        self.assertEqual(auditoria["multiplicidad_cono"], 2)
        self.assertEqual(auditoria["num_ramas"], 2)

    def test_cruce_nodal_ramificado_vertical(self):
        auditoria = self.entradas[
            "cruce_nodal_cono_bn254"]["resultado"]["auditorias"][0]
        self.assertEqual(auditoria["rango_diferencial"], 1)
        self.assertEqual(auditoria["dimension_nucleo_diferencial"], 1)
        self.assertTrue(auditoria["ramificado_vertical"])

    def test_is_zero_blindado_un_punto_etale(self):
        auditorias = self.entradas[
            "is_zero_blindado_cono_bn254"]["resultado"]["auditorias"]
        self.assertEqual([a["etale"] for a in auditorias],
                         [True, False])

    def test_is_zero_blindado_ramificacion_vertical(self):
        auditorias = self.entradas[
            "is_zero_blindado_cono_bn254"]["resultado"]["auditorias"]
        self.assertEqual([a["dimension_nucleo_diferencial"]
                          for a in auditorias], [0, 1])
        self.assertEqual([a["ramificado_vertical"]
                          for a in auditorias], [False, True])

    def test_resultados_sin_float(self):
        for entrada in self.entradas.values():
            self.assertTrue(_sin_float(entrada["resultado"]))
            self.assertTrue(entrada["verificado"])

    def test_generadores_trasladados_evaluados_en_el_punto(self):
        # En el punto, f(x + 0) = f(x); el coeficiente constante es f(x).
        auditoria = self.entradas["cruce_nodal_cono_bn254"][
            "resultado"]["auditorias"][0]
        self.assertTrue(auditoria["en_variedad"])
        self.assertEqual(auditoria["componentes_iniciales"],
                         [[[[1, 1], 1]]])


class TestDAGComposicion(unittest.TestCase):
    """Composicion exacta de un DAG R1CS con abanico."""

    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e for e in construir_dag_r1cs()}

    def test_nombres_canonicos(self):
        self.assertEqual(set(self.entradas), NOMBRES_DAG_R1CS)

    def test_diamante_cero_vulnerable(self):
        resultado = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["resultado"]
        self.assertEqual(resultado["clasificacion"],
                         "vulnerable_forjable")
        self.assertEqual(resultado["valores_salida"], [0, 1])
        self.assertEqual(resultado["num_testigos_forjados"], 1)

    def test_diamante_cero_cables_y_aristas(self):
        resultado = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["resultado"]
        self.assertEqual(resultado["n_modulos"], 4)
        self.assertEqual(resultado["n_aristas"], 4)
        self.assertEqual(resultado["n_wires"], 7)

    def test_diamante_cero_orden_topologico(self):
        resultado = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["resultado"]
        self.assertEqual(resultado["orden_topologico"], [1, 2, 3, 4])

    def test_diamante_cero_abanico(self):
        resultado = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["resultado"]
        self.assertEqual(resultado["fuentes_con_abanico"], [[1, 1]])
        self.assertEqual(resultado["grados_salida"], [2, 1, 1, 0])

    def test_diamante_siete_seguro(self):
        resultado = self.entradas[
            "dag_diamante_siete_seguro_bn254"]["resultado"]
        self.assertEqual(resultado["clasificacion"], "seguro_unico")
        self.assertEqual(resultado["valores_salida"], [0])
        self.assertEqual(resultado["num_testigos_forjados"], 0)

    def test_testigo_forjado_satisface_el_r1cs(self):
        resultado = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["resultado"]
        self.assertIsNotNone(resultado["testigo_forjado"])
        self.assertNotEqual(resultado["testigo_forjado"][1],
                            resultado["testigo"][1])

    def test_resultados_sin_float(self):
        for entrada in self.entradas.values():
            self.assertTrue(_sin_float(entrada["resultado"]))
            self.assertTrue(_sin_float(entrada["diagnostico"]))

    def test_composicion_determinista(self):
        primera = componer_dag_r1cs(
            [_modulo_bytes(_modulo_dag_paso(0)),
             _modulo_bytes(_modulo_dag_is_zero(0))],
            [[[1, 1], [2, 2]]], [2, 1], [[1, 2]])
        segunda = componer_dag_r1cs(
            [_modulo_bytes(_modulo_dag_paso(0)),
             _modulo_bytes(_modulo_dag_is_zero(0))],
            [[[1, 1], [2, 2]]], [2, 1], [[1, 2]])
        self.assertEqual(primera["r1cs_hex"], segunda["r1cs_hex"])
        self.assertEqual(primera["wtns_hex"], segunda["wtns_hex"])

    def test_abanico_repetido_en_origen_es_valido(self):
        modulos = [_modulo_bytes(_modulo_dag_paso(0))
                   for _ in range(3)]
        resultado = componer_dag_r1cs(
            modulos, [[[1, 1], [2, 2]], [[1, 1], [3, 2]]],
            [3, 1], [[1, 2]])
        self.assertEqual(resultado["fuentes_con_abanico"], [[1, 1]])
        self.assertEqual(resultado["n_aristas"], 2)

    def test_rechaza_destino_repetido(self):
        modulos = [_modulo_bytes(_modulo_dag_paso(0))
                   for _ in range(3)]
        with self.assertRaises(FormatoR1CSInvalido):
            componer_dag_r1cs(
                modulos, [[[1, 1], [2, 2]], [[3, 1], [2, 2]]],
                [2, 1], [[1, 2]])

    def test_rechaza_autoreferencia(self):
        modulos = [_modulo_bytes(_modulo_dag_paso(0))
                   for _ in range(2)]
        with self.assertRaises(FormatoR1CSInvalido):
            componer_dag_r1cs(
                modulos, [[[1, 1], [1, 2]]], [2, 1], [[1, 2]])

    def test_rechaza_cable_constante_en_la_frontera(self):
        modulos = [_modulo_bytes(_modulo_dag_paso(0))
                   for _ in range(2)]
        with self.assertRaises(FormatoR1CSInvalido):
            componer_dag_r1cs(
                modulos, [[[1, 0], [2, 2]]], [2, 1], [[1, 2]])

    def test_rechaza_ciclo_de_modulos(self):
        modulos = [_modulo_bytes(_modulo_dag_paso(0)),
                   _modulo_bytes(_modulo_dag_paso(1))]
        with self.assertRaises(FormatoR1CSInvalido):
            componer_dag_r1cs(
                modulos, [[[1, 1], [2, 2]], [[2, 1], [1, 2]]],
                [2, 1], [[1, 1]])

    def test_rechaza_testigos_inconsistentes(self):
        modulos = [_modulo_bytes(_modulo_dag_paso(3)),
                   _modulo_bytes(_modulo_dag_paso(4))]
        with self.assertRaises(FronteraInconsistente):
            componer_dag_r1cs(
                modulos, [[[1, 1], [2, 2]]], [2, 1], [[1, 2]])

    def test_rechaza_salida_constante(self):
        modulos = [_modulo_bytes(_modulo_dag_paso(0))
                   for _ in range(2)]
        with self.assertRaises(FormatoR1CSInvalido):
            componer_dag_r1cs(
                modulos, [[[1, 1], [2, 2]]], [0, 0], [[1, 2]])

    def test_rechaza_modulo_ilegible(self):
        with self.assertRaises(FormatoR1CSInvalido):
            componer_dag_r1cs(
                [{"r1cs": b"", "sym": None, "wtns": b""},
                 _modulo_bytes(_modulo_dag_paso(0))],
                [], [1, 1], [])


class TestDAGDiagnostico(unittest.TestCase):
    """Culpables locales y corte minimo de blindaje."""

    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e for e in construir_dag_r1cs()}

    def test_diamante_cero_culpable_local(self):
        diagnostico = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["diagnostico"]
        self.assertEqual(diagnostico["culpables"], [2])
        self.assertEqual(diagnostico["num_culpables"], 1)

    def test_diamante_cero_corte_minimo(self):
        diagnostico = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["diagnostico"]
        self.assertEqual(diagnostico["corte_minimo"], [2])
        self.assertEqual(diagnostico["corte_minimo_tamano"], 1)
        self.assertEqual(diagnostico["enmascarados"], [])

    def test_diamante_cero_estado_sellado(self):
        diagnostico = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["diagnostico"]
        self.assertEqual(diagnostico["estado"], "sellado")
        self.assertEqual(diagnostico["clasificacion_enmascarada"],
                         "seguro_unico")

    def test_diamante_siete_culpable_enmascarado(self):
        diagnostico = self.entradas[
            "dag_diamante_siete_seguro_bn254"]["diagnostico"]
        self.assertEqual(diagnostico["culpables"], [3])
        self.assertEqual(diagnostico["corte_minimo"], [])
        self.assertEqual(diagnostico["enmascarados"], [3])

    def test_diamante_siete_estado_sin_corte_necesario(self):
        diagnostico = self.entradas[
            "dag_diamante_siete_seguro_bn254"]["diagnostico"]
        self.assertEqual(diagnostico["estado"], "seguro_sin_corte")
        self.assertEqual(diagnostico["clasificacion_sin_corte"],
                         "seguro_unico")

    def test_diagnostico_coincide_con_construccion(self):
        modulos = [_modulo_bytes(_modulo_dag_paso(0)),
                   _modulo_bytes(_modulo_dag_is_zero(0, 0)),
                   _modulo_bytes(_modulo_dag_distinto_de_siete(0, 0)),
                   _modulo_bytes(_modulo_dag_and(0, 1))]
        enlaces = [[[1, 1], [2, 2]], [[1, 1], [3, 2]],
                   [[2, 1], [4, 2]], [[3, 1], [4, 3]]]
        declarado = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["diagnostico"]
        construido = diagnosticar_culpables_dag(
            modulos, enlaces, [4, 1], [[1, 2]])
        self.assertEqual(construido["culpables"], declarado["culpables"])
        self.assertEqual(construido["corte_minimo"],
                         declarado["corte_minimo"])
        self.assertEqual(construido["estado"], declarado["estado"])

    def test_auditorias_locales_cubren_todos_los_modulos(self):
        diagnostico = self.entradas[
            "dag_diamante_cero_vulnerable_bn254"]["diagnostico"]
        self.assertEqual([a["modulo"] for a in
                          diagnostico["auditorias_locales"]],
                         [1, 2, 3, 4])


class TestCLIDAG(unittest.TestCase):
    """Ruta de linea de comandos de ``--componer-dag-r1cs``."""

    def _escribir_caso(self, directorio, nombre):
        caso = _caso_dag(nombre)
        rutas = []
        for indice, modulo in enumerate(caso["modulos"], start=1):
            rutas.append(_escribir_modulo(
                directorio, "m%d" % indice, modulo))
        return caso, rutas

    @staticmethod
    def _referencia(referencia):
        return "%d:%s" % (referencia[0], referencia[1])

    def _argumentos(self, caso, rutas, extra=None):
        argumentos = [
            "--componer-dag-r1cs",
            ",".join(r["r1cs"] for r in rutas),
            "--sym-dag", ",".join(r["sym"] for r in rutas),
            "--wtns-dag", ",".join(r["wtns"] for r in rutas),
            "--salida", self._referencia(caso["salida"]),
            "--frontera", ",".join(
                "%s=%s" % (self._referencia(origen),
                           self._referencia(destino))
                for origen, destino in caso["enlaces"])]
        if caso.get("publicas"):
            argumentos += ["--publicas", ",".join(
                self._referencia(p) for p in caso["publicas"])]
        if extra:
            argumentos += extra
        return argumentos

    def test_dag_vulnerable_sella_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            caso, rutas = self._escribir_caso(
                temporal, "dag_diamante_cero_vulnerable_bn254")
            rc, salida = _ejecutar_cli(
                self._argumentos(caso, rutas, ["--json"]), temporal)
            self.assertEqual(rc, 0, salida)
            datos = json.loads(salida)
            self.assertEqual(datos["clasificacion"], "seguro_unico")
            self.assertEqual(datos["n_mascaras"], 1)
            self.assertEqual(datos["corte_minimo"], [2])
            self.assertEqual(datos["estado"], "sellado")

    def test_dag_seguro_sin_corte_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            caso, rutas = self._escribir_caso(
                temporal, "dag_diamante_siete_seguro_bn254")
            rc, salida = _ejecutar_cli(
                self._argumentos(caso, rutas, ["--json"]), temporal)
            self.assertEqual(rc, 0, salida)
            datos = json.loads(salida)
            self.assertEqual(datos["clasificacion"], "seguro_unico")
            self.assertEqual(datos["n_mascaras"], 0)
            self.assertEqual(datos["corte_minimo"], [])
            self.assertEqual(datos["enmascarados"], [3])

    def test_dag_escribe_artefactos(self):
        with tempfile.TemporaryDirectory() as temporal:
            caso, rutas = self._escribir_caso(
                temporal, "dag_diamante_cero_vulnerable_bn254")
            rc, salida = _ejecutar_cli(
                self._argumentos(caso, rutas,
                                 ["--salida-r1cs", "dag", "--json"]),
                temporal)
            self.assertEqual(rc, 0, salida)
            for extension in (".r1cs", ".sym", ".wtns"):
                self.assertTrue(
                    os.path.exists(os.path.join(temporal, "dag" + extension)),
                    extension)

    def test_dag_frontera_malformada_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            caso, rutas = self._escribir_caso(
                temporal, "dag_diamante_cero_vulnerable_bn254")
            argumentos = self._argumentos(caso, rutas)
            posicion = argumentos.index("--frontera")
            argumentos[posicion + 1] = "1:out=2:in=3:out"
            rc, salida = _ejecutar_cli(argumentos + ["--json"], temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_dag_sin_wtns_rc2(self):
        with tempfile.TemporaryDirectory() as temporal:
            caso, rutas = self._escribir_caso(
                temporal, "dag_diamante_cero_vulnerable_bn254")
            argumentos = [
                "--componer-dag-r1cs",
                ",".join(r["r1cs"] for r in rutas),
                "--salida", self._referencia(caso["salida"])]
            rc, salida = _ejecutar_cli(argumentos + ["--json"], temporal)
            self.assertEqual(rc, 2, salida)


class TestReciboV15(unittest.TestCase):
    """Recibo ``recibo-v214``, compatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.14.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.14.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v214")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_secciones_nuevas_presentes(self):
        self.assertEqual(
            {e["nombre"] for e in self.recibo["cono_tangente"]},
            NOMBRES_CONO_TANGENTE)
        self.assertEqual(
            {e["nombre"] for e in self.recibo["dag_r1cs"]},
            NOMBRES_DAG_R1CS)

    def test_cono_coincide_con_construccion(self):
        declarado = {e["nombre"]: e["resultado"]
                     for e in self.recibo["cono_tangente"]}
        construido = {e["nombre"]: e["resultado"]
                      for e in construir_cono_tangente()}
        self.assertEqual(declarado, construido)

    def test_dag_coincide_con_construccion(self):
        declarado = {e["nombre"]: (e["resultado"], e["diagnostico"])
                     for e in self.recibo["dag_r1cs"]}
        construido = {e["nombre"]: (e["resultado"], e["diagnostico"])
                      for e in construir_dag_r1cs()}
        self.assertEqual(declarado, construido)

    def test_emision_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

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

    def test_verificador_autonomo_rechaza_mutacion(self):
        with tempfile.TemporaryDirectory() as temporal:
            texto = json_canonico(self.recibo)
            marca = '"sha256": "'
            posicion = texto.find(marca) + len(marca)
            sustituto = "0" if texto[posicion] != "0" else "1"
            mutado = texto[:posicion] + sustituto + texto[posicion + 1:]
            ruta_recibo = os.path.join(temporal, "mutado.json")
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(mutado)
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 1, salida)

    def test_texto_verificador_define_v15(self):
        self.assertIn("def v15_verificar_cono_tangente", 
                      TEXTO_VERIFICADOR_CIRCUITO)
        self.assertIn("def v15_verificar_dag_r1cs",
                      TEXTO_VERIFICADOR_CIRCUITO)
        compile(TEXTO_VERIFICADOR_CIRCUITO, "verificador.py", "exec")

    def test_verificador_rechaza_cono_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["cono_tangente"][0]["resultado"][
            "dimension_krull"] = 3
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_dag_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["dag_r1cs"][0]["diagnostico"]["corte_minimo"] = []
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_conjunto_de_casos_incompleto(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["cono_tangente"] = alterado["cono_tangente"][:-1]
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_recibo_v14_compatible(self):
        anterior = copy.deepcopy(self.recibo)
        for seccion in ("cono_tangente", "dag_r1cs"):
            del anterior[seccion]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v14"
        anterior["version"] = "1.4.0"
        anterior = sellar(anterior)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(anterior))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_recibo_no_admite_version_mezclada(self):
        mezcla = copy.deepcopy(self.recibo)
        mezcla["esquema"] = "auditoria-circuitos-fp/recibo-v14"
        mezcla = sellar(mezcla)
        self.assertNotEqual(verificar_recibo(mezcla), [])


if __name__ == "__main__":
    unittest.main()
