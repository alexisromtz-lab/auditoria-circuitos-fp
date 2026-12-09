"""Pruebas de H_ZK_33 (Thomson, mallas y silla-nodo) y H_ZK_34 (R1CS).

Cubren el principio variacional de Thomson (KKT identico a KVL), las
corrientes circulantes que respetan KCL pero disipan mas, la curva
``(P, Q)`` con bifurcacion silla-nodo de multiplicidad de Samuel 2 y
ramificacion vertical, el flujo de malla Thomson en ``.r1cs`` binario con
forja de potencia, las rutas de linea de comandos y la verificacion
independiente del recibo ``recibo-v217``.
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
from auditoria_fp.casos import (P_BN254, flujo_malla_r1cs_bn254,  # noqa: E402
                                thomson_malla_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_FLUJO_MALLA, construir_flujo_malla_r1cs, construir_thomson_malla)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, FormatoWtnsInvalido, auditar_flujo_malla_r1cs,
    construir_malla_thomson_r1cs_bn254, parsear_r1cs, parsear_sym,
    parsear_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, sha256_canonico, verificar_recibo)
from auditoria_fp.thomson_malla import (  # noqa: E402
    CASOS_SILLA_NODO, auditar_variacional_thomson_malla,
    construir_malla_thomson)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254
ARISTAS = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
CICLOS = [[0, 1, 2, 3], [4, 2, 3]]
R = [1, 2, 3, 4, 5]
J = [6, -2, -1, -3]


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


class TestThomsonMalla(unittest.TestCase):
    """Principio de Thomson, corrientes circulantes y silla-nodo."""

    @classmethod
    def setUpClass(cls):
        cls.resultado = auditar_variacional_thomson_malla(P)
        cls.thomson = cls.resultado["thomson"]
        cls.sellado = cls.resultado["conservacion"]["sellado"]
        cls.sin_kvl = cls.resultado["conservacion"]["sin_kvl"]

    def test_metodo_y_primo(self):
        self.assertEqual(self.resultado["metodo"],
                         "thomson_kkt_kvl_mallas_y_silla_nodo")
        self.assertEqual(self.resultado["p"], P)

    def test_malla_cuatro_nudos_cinco_aristas(self):
        malla = self.resultado["malla"]
        self.assertEqual(malla["nudos"], 4)
        self.assertEqual(malla["aristas"], 5)
        self.assertEqual(malla["aristas_lista"], [list(a) for a in ARISTAS])
        self.assertEqual(malla["ciclos"], CICLOS)
        self.assertEqual(malla["resistencias"], R)
        self.assertEqual(malla["inyecciones"], [j % P for j in J])

    def test_incidencia_correcta(self):
        incidencia = self.resultado["malla"]["incidencia"]
        self.assertEqual(incidencia, [[1, 0, 0, -1, 1],
                                      [-1, 1, 0, 0, 0],
                                      [0, -1, 1, 0, -1],
                                      [0, 0, -1, 1, 0]])

    def test_inyecciones_equilibradas(self):
        self.assertEqual(sum(self.resultado["malla"]["inyecciones"]) % P, 0)

    def test_corrientes_fisicas(self):
        self.assertEqual(self.thomson["corrientes"],
                         [3, 1, 1, P - 2, 1])

    def test_tensiones_fisicas(self):
        self.assertEqual(self.thomson["tensiones"], [0, P - 3, P - 5, P - 8])

    def test_potencia_minima(self):
        self.assertEqual(self.thomson["potencia_minima"], 35)

    def test_kcl_se_satisface(self):
        I = self.thomson["corrientes"]
        incidencia = self.resultado["malla"]["incidencia"]
        for nudo in range(4):
            residuo = sum(incidencia[nudo][e] * I[e]
                          for e in range(5)) % P
            self.assertEqual(residuo, J[nudo] % P)

    def test_ohm_se_satisface(self):
        V = self.thomson["tensiones"]
        I = self.thomson["corrientes"]
        for arista, (u, v) in enumerate(ARISTAS):
            self.assertEqual((V[u] - V[v] - R[arista] * I[arista]) % P, 0)

    def test_joule_cierra(self):
        I = self.thomson["corrientes"]
        self.assertEqual(sum(R[e] * I[e] * I[e] for e in range(5)) % P,
                         self.thomson["potencia_minima"])

    def test_thomson_identico_a_kvl(self):
        self.assertTrue(self.thomson["thomson_kvl_identico"])
        self.assertTrue(self.thomson["kkt_estacionario"])
        self.assertEqual(self.thomson["residuos_ciclo"], [[], []])

    def test_gradiente_en_el_espacio_fila(self):
        self.assertEqual(self.thomson["rango_incidencia"],
                         self.thomson["rango_incidencia_aumentada"])

    def test_testigo_optimo(self):
        self.assertEqual(self.thomson["testigo_optimo"],
                         self.thomson["corrientes"]
                         + [self.thomson["potencia_minima"]])

    def test_sellado_cero_dimensional(self):
        self.assertEqual(self.sellado["dimension_krull"], 0)
        self.assertTrue(self.sellado["cero_dim"])
        self.assertEqual(self.sellado["multiplicidad"], 1)

    def test_sellado_sin_circulantes(self):
        self.assertEqual(self.sellado["numero_corrientes_circulantes"], 0)
        self.assertTrue(self.sellado["tellegen_kvl"])

    def test_sin_kvl_dimension_dos(self):
        self.assertEqual(self.sin_kvl["dimension_krull"], 2)
        self.assertFalse(self.sin_kvl["cero_dim"])
        self.assertEqual(self.sin_kvl["multiplicidad"], 2)
        self.assertEqual(self.sin_kvl["dimension_circulante"], 2)

    def test_dos_ciclos_circulantes(self):
        self.assertEqual(self.sin_kvl["numero_corrientes_circulantes"], 2)
        self.assertEqual([c["ciclo"] for c in
                          self.sin_kvl["corrientes_circulantes"]], CICLOS)

    def test_delta_respeta_kcl(self):
        incidencia = self.resultado["malla"]["incidencia"]
        for ciclo in self.sin_kvl["corrientes_circulantes"]:
            delta = ciclo["delta"]
            self.assertTrue(any(delta))
            for nudo in range(4):
                self.assertEqual(
                    sum(incidencia[nudo][e] * delta[e]
                        for e in range(5)) % P, 0)

    def test_derivada_primera_nula(self):
        for ciclo in self.sin_kvl["corrientes_circulantes"]:
            self.assertEqual(ciclo["derivada_primera"], 0)

    def test_disolacion_extra_positiva(self):
        extras = [c["disipacion_extra"]
                  for c in self.sin_kvl["corrientes_circulantes"]]
        self.assertEqual(extras, [10, 12])
        for ciclo in self.sin_kvl["corrientes_circulantes"]:
            esperado = sum(R[e] * ciclo["delta"][e] * ciclo["delta"][e]
                           for e in range(5)) % P
            self.assertEqual(ciclo["disipacion_extra"], esperado)

    def test_potencias_fantasma(self):
        potencias = [c["potencia_fantasma"]
                     for c in self.sin_kvl["corrientes_circulantes"]]
        self.assertEqual(potencias, [45, 47])
        self.assertEqual(self.sin_kvl["testigo_fisico"],
                         self.thomson["corrientes"]
                         + [self.thomson["potencia_minima"]])

    def test_testigo_fantasma_recomputa(self):
        I = self.thomson["corrientes"]
        for ciclo in self.sin_kvl["corrientes_circulantes"]:
            nuevas = [(I[e] + ciclo["delta"][e]) % P for e in range(5)]
            self.assertEqual(ciclo["testigo_fantasma"],
                             nuevas + [ciclo["potencia_fantasma"]])
            self.assertEqual(
                ciclo["potencia_fantasma"],
                sum(R[e] * nuevas[e] * nuevas[e] for e in range(5)) % P)

    def test_silla_nodo_cuatro_casos(self):
        nombres = {caso["nombre"] for caso in self.resultado["silla_nodo"]}
        self.assertEqual(nombres, {caso["nombre"] for caso in CASOS_SILLA_NODO})

    def test_regular_dos_raices_simples(self):
        caso = {c["nombre"]: c for c in self.resultado["silla_nodo"]}[
            "silla_nodo_regular_bn254"]
        self.assertEqual(caso["regimen"], "regular")
        self.assertEqual(caso["discriminante"], 225)
        self.assertEqual([r["raiz"] for r in caso["raices"]], [1, 16])
        for raiz in caso["raices"]:
            self.assertTrue(raiz["etale"])
            self.assertFalse(raiz["ramificado_vertical"])
            self.assertEqual(raiz["multiplicidad_samuel"], 1)

    def test_regular_reactivo_discriminante_no_nulo(self):
        caso = {c["nombre"]: c for c in self.resultado["silla_nodo"]}[
            "silla_nodo_reactivo_regular_bn254"]
        self.assertEqual(caso["regimen"], "regular")
        self.assertNotEqual(caso["discriminante"], 0)
        self.assertEqual(len(caso["raices"]), 2)
        for raiz in caso["raices"]:
            self.assertEqual((raiz["raiz"] * raiz["raiz"]
                              - caso["b"] * raiz["raiz"]
                              + caso["c"]) % P, 0)

    def test_critico_raiz_doble(self):
        caso = {c["nombre"]: c for c in self.resultado["silla_nodo"]}[
            "silla_nodo_critico_bn254"]
        self.assertEqual(caso["regimen"], "silla_nodo")
        self.assertEqual(caso["discriminante"], 0)
        self.assertEqual([r["raiz"] for r in caso["raices"]], [9])
        self.assertEqual((2 * caso["raices"][0]["raiz"] - caso["b"]) % P, 0)

    def test_critico_multiplicidad_dos(self):
        caso = {c["nombre"]: c for c in self.resultado["silla_nodo"]}[
            "silla_nodo_critico_bn254"]
        raiz = caso["raices"][0]
        self.assertEqual(raiz["multiplicidad_samuel"], 2)
        self.assertTrue(raiz["ramificado_vertical"])
        self.assertFalse(raiz["etale"])
        self.assertEqual(raiz["familia"]["dimension_nucleo_diferencial"], 1)

    def test_critico_reactivo_raiz_diez(self):
        caso = {c["nombre"]: c for c in self.resultado["silla_nodo"]}[
            "silla_nodo_reactivo_critico_bn254"]
        self.assertEqual(caso["discriminante"], 0)
        self.assertEqual(caso["raices"][0]["raiz"], 10)
        self.assertEqual(caso["raices"][0]["multiplicidad_samuel"], 2)

    def test_validaciones_de_entrada(self):
        with self.assertRaises(ValueError):
            construir_malla_thomson(P, (1, 2), (6, -2, -1, -3))
        with self.assertRaises(ValueError):
            construir_malla_thomson(P, (1, 0, 3, 4, 5), (6, -2, -1, -3))
        with self.assertRaises(ValueError):
            construir_malla_thomson(P, (1, 2, 3, 4, 5), (6, -2, -1, 1))
        with self.assertRaises(ValueError):
            auditar_variacional_thomson_malla(1)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.resultado))

    def test_construir_thomson_malla(self):
        construido = construir_thomson_malla()
        self.assertTrue(construido["verificado"])
        self.assertEqual(len(construido["silla_nodo"]),
                         len(CASOS_SILLA_NODO))

    def test_fixtures_de_casos(self):
        fixture = thomson_malla_bn254()
        self.assertEqual(fixture["corrientes"], [3, 1, 1, -2, 1])
        self.assertEqual(fixture["potencia_minima"], 35)
        self.assertEqual([c["nombre"] for c in fixture["conservacion"]],
                         ["malla_thomson_sellada_bn254",
                          "malla_thomson_sin_kvl_bn254"])
        self.assertEqual([c["potencia_fantasma"] for c in fixture["circulantes"]],
                         [45, 47])


class TestFlujoMallaR1CS(unittest.TestCase):
    """Flujo de malla Thomson en ``.r1cs`` binario: sellado y vulnerable."""

    @classmethod
    def setUpClass(cls):
        cls.modulos = {
            True: construir_malla_thomson_r1cs_bn254(True),
            False: construir_malla_thomson_r1cs_bn254(False),
        }
        cls.resultados = {}
        for blindada, modulo in cls.modulos.items():
            cls.resultados[blindada] = auditar_flujo_malla_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))

    def _auditar(self, blindada, **cambios):
        modulo = self.modulos[blindada]
        datos = {
            "r1cs": bytes.fromhex(modulo["r1cs_hex"]),
            "sym": modulo["sym"].encode("utf-8"),
            "wtns": bytes.fromhex(modulo["wtns_hex"]),
        }
        datos.update(cambios)
        return auditar_flujo_malla_r1cs(datos["r1cs"], datos["sym"],
                                        datos["wtns"])

    def test_metodo(self):
        for blindada in (True, False):
            self.assertEqual(
                self.resultados[blindada]["metodo"],
                "auditoria_flujo_malla_thomson_r1cs")

    def test_doce_cables(self):
        for blindada in (True, False):
            self.assertEqual(self.resultados[blindada]["n_wires"], 12)

    def test_nombres_de_cables(self):
        esperados = ["one", "P", "I_0", "I_1", "I_2", "I_3", "I_4",
                     "S_0", "S_1", "S_2", "S_3", "S_4"]
        for blindada in (True, False):
            self.assertEqual(self.resultados[blindada]["nombres"], esperados)

    def test_mapa_de_cables(self):
        for blindada in (True, False):
            cables = self.resultados[blindada]["cables"]
            self.assertEqual(cables["P"], 1)
            self.assertEqual([cables["I_%d" % e] for e in range(5)],
                             [2, 3, 4, 5, 6])
            self.assertEqual([cables["S_%d" % e] for e in range(5)],
                             [7, 8, 9, 10, 11])

    def test_testigo_fisico_valido(self):
        for blindada in (True, False):
            resultado = self.resultados[blindada]
            self.assertTrue(resultado["flujo_original_valido"])
            self.assertEqual(resultado["corrientes_originales"],
                             [3, 1, 1, P - 2, 1])
            self.assertEqual(resultado["potencia_original"], 35)
            self.assertEqual(resultado["residuos"]["kcl"], [0, 0, 0, 0])
            self.assertEqual(resultado["residuos"]["joule"], 0)

    def test_testigo_fisico_sin_kvl(self):
        for blindada in (True, False):
            self.assertEqual(self.resultados[blindada]["residuos"]["kvl"],
                             [0, 0])

    def test_n_constraints(self):
        self.assertEqual(self.resultados[True]["n_constraints"], 12)
        self.assertEqual(self.resultados[False]["n_constraints"], 10)

    def test_sellada_unica(self):
        resultado = self.resultados[True]
        self.assertTrue(resultado["kvl_sellada"])
        self.assertEqual(resultado["clasificacion"], "seguro_unico")
        self.assertEqual(resultado["rc"], 0)
        self.assertEqual(resultado["dimension_krull"], 0)
        self.assertEqual(resultado["multiplicidad"], 1)

    def test_sellada_valores_de_salida(self):
        resultado = self.resultados[True]
        self.assertEqual(resultado["valores_salida"], [35])
        self.assertEqual(resultado["num_valores_salida"], 1)
        self.assertFalse(resultado["ambiguedad_de_salida"])

    def test_sellada_sin_forja(self):
        resultado = self.resultados[True]
        self.assertIsNone(resultado["testigo_forjado"])
        self.assertEqual(resultado["num_testigos_forjados"], 0)
        self.assertFalse(resultado["hay_corriente_circulante"])

    def test_formas_ciclo_selladas(self):
        resultado = self.resultados[True]
        self.assertEqual([f["forma_normal"] for f in resultado["formas_ciclo"]],
                         [[], []])
        self.assertTrue(all(f["kvl_sellada"]
                            for f in resultado["formas_ciclo"]))

    def test_vulnerable_forjable(self):
        resultado = self.resultados[False]
        self.assertFalse(resultado["kvl_sellada"])
        self.assertEqual(resultado["clasificacion"],
                         "vulnerable_forjable")
        self.assertEqual(resultado["rc"], 2)
        self.assertEqual(resultado["dimension_krull"], 2)
        self.assertEqual(resultado["multiplicidad"], 4)

    def test_vulnerable_formas_positivas(self):
        resultado = self.resultados[False]
        for forma in resultado["formas_ciclo"]:
            self.assertFalse(forma["kvl_sellada"])
            self.assertNotEqual(forma["forma_normal"], [])

    def test_vulnerable_sin_salida_unica(self):
        resultado = self.resultados[False]
        self.assertIsNone(resultado["valores_salida"])
        self.assertEqual(resultado["num_valores_salida"], P)
        self.assertTrue(resultado["ambiguedad_de_salida"])

    def test_forja_satisface_r1cs(self):
        resultado = self.resultados[False]
        self.assertTrue(resultado["forjado_satisface_r1cs"])
        self.assertTrue(resultado["forjado_reparsea"])
        self.assertTrue(resultado["flujo_forjado_valido"])
        self.assertEqual(resultado["num_testigos_forjados"], 1)

    def test_forja_corrientes_y_potencia(self):
        resultado = self.resultados[False]
        self.assertEqual(resultado["corriente_forjada"],
                         [4, 2, 2, P - 1, 1])
        self.assertEqual(resultado["potencia_forjada"], 45)
        self.assertEqual(resultado["disipacion_extra"], 10)

    def test_forja_corriente_circulante(self):
        resultado = self.resultados[False]
        circulante = resultado["corriente_circulante"]
        self.assertEqual(circulante["delta"], [1, 1, 1, 1, 0])
        self.assertTrue(circulante["no_nulo"])
        self.assertEqual(circulante["kcl"], [0, 0, 0, 0])
        self.assertTrue(resultado["hay_corriente_circulante"])

    def test_forja_serializa_sha256(self):
        import hashlib
        resultado = self.resultados[False]
        datos = bytes.fromhex(resultado["wtns_forjado_hex"])
        self.assertEqual(hashlib.sha256(datos).hexdigest(),
                         resultado["wtns_forjado_sha256"])
        self.assertEqual(parsear_wtns(datos)["witness"],
                         resultado["testigo_forjado"])

    def test_forja_es_fixture(self):
        fixture = flujo_malla_r1cs_bn254()[1]
        self.assertEqual(self.resultados[False]["testigo_forjado"],
                         fixture["testigo_forjado"])
        self.assertEqual(self.resultados[False]["corriente_circulante"]["delta"],
                         fixture["corriente_circulante"])

    def test_serializacion_reparsea(self):
        for modulo in self.modulos.values():
            binario = parsear_r1cs(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = parsear_sym(modulo["sym"])
            wtns = parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
            self.assertEqual(binario["n_wires"], 12)
            self.assertEqual(wtns["witness"], modulo["testigo"])
            self.assertEqual(len(simbolos), 12)
            self.assertEqual(simbolos[1]["nombre"], "P")

    def test_mutacion_de_magic_rechazada(self):
        modulo = self.modulos[True]
        datos = bytearray(bytes.fromhex(modulo["r1cs_hex"]))
        datos[0] ^= 1
        with self.assertRaises(FormatoR1CSInvalido):
            self._auditar(True, r1cs=bytes(datos))

    def test_mutacion_de_testigo_rechazada(self):
        modulo = self.modulos[True]
        datos = bytearray(bytes.fromhex(modulo["wtns_hex"]))
        datos[-1] ^= 1
        with self.assertRaises(FormatoWtnsInvalido):
            self._auditar(True, wtns=bytes(datos))

    def test_sym_sin_nombre_rechazado(self):
        modulo = self.modulos[True]
        lineas = [linea for linea in modulo["sym"].splitlines()
                  if not linea.endswith(",P")]
        with self.assertRaises(FormatoR1CSInvalido):
            self._auditar(True, sym="\n".join(lineas).encode("utf-8"))

    def test_sym_ausente_rechazado(self):
        with self.assertRaises(FormatoR1CSInvalido):
            self._auditar(True, sym=None)

    def test_sin_float(self):
        for resultado in self.resultados.values():
            self.assertTrue(_sin_float(resultado))

    def test_construir_flujo_malla_r1cs(self):
        entradas = construir_flujo_malla_r1cs()
        self.assertEqual({e["nombre"] for e in entradas},
                         NOMBRES_FLUJO_MALLA)
        self.assertTrue(all(e["verificado"] is True for e in entradas))
        self.assertEqual(
            [e["resultado"]["clasificacion"] for e in entradas],
            ["seguro_unico", "vulnerable_forjable"])

    def test_fixtures_de_casos(self):
        fixture = flujo_malla_r1cs_bn254()
        self.assertEqual([e["n_constraints_esperado"] for e in fixture],
                         [12, 10])
        self.assertEqual([e["rc_esperado"] for e in fixture], [0, 2])
        self.assertEqual(fixture[0]["testigo"],
                         self.resultados[True]["witness_original"])


class TestCLIFlujoMalla(unittest.TestCase):
    """Ruta ``--auditar-flujo-malla-r1cs`` de la linea de comandos."""

    def _escribir(self, temporal, blindada):
        modulo = construir_malla_thomson_r1cs_bn254(blindada)
        return _escribir_modulo(temporal, "malla", modulo)

    def test_sellada_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, True)
            rc, salida = _ejecutar_cli([
                "--auditar-flujo-malla-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)
            self.assertIn("seguro_unico", salida)

    def test_vulnerable_rc2(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, False)
            rc, salida = _ejecutar_cli([
                "--auditar-flujo-malla-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 2, salida)
            self.assertIn("vulnerable_forjable", salida)
            self.assertIn("ciclo fantasma", salida)

    def test_json_estructura(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, False)
            rc, salida = _ejecutar_cli([
                "--auditar-flujo-malla-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"],
                "--json"], temporal)
            self.assertEqual(rc, 2, salida)
            datos = json.loads(salida)
            self.assertEqual(datos["clasificacion"],
                             "vulnerable_forjable")
            self.assertEqual(datos["rc"], 2)
            self.assertEqual(datos["potencia_forjada"], 45)
            self.assertEqual(datos["disipacion_extra"], 10)
            self.assertEqual(datos["corriente_circulante"]["delta"],
                             [1, 1, 1, 1, 0])

    def test_r1cs_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, True)
            with open(rutas["r1cs"], "rb") as f:
                datos = bytearray(f.read())
            datos[0] ^= 1
            with open(rutas["r1cs"], "wb") as f:
                f.write(bytes(datos))
            rc, salida = _ejecutar_cli([
                "--auditar-flujo-malla-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_wtns_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, True)
            with open(rutas["wtns"], "rb") as f:
                datos = bytearray(f.read())
            datos[-1] ^= 1
            with open(rutas["wtns"], "wb") as f:
                f.write(bytes(datos))
            rc, salida = _ejecutar_cli([
                "--auditar-flujo-malla-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)

    def test_sym_corrupto_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, True)
            with open(rutas["sym"], "wb") as f:
                f.write(b"basura sin formato")
            rc, salida = _ejecutar_cli([
                "--auditar-flujo-malla-r1cs", rutas["r1cs"],
                "--sym", rutas["sym"], "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)


class TestReciboV17(unittest.TestCase):
    """Recibo ``recibo-v217``, compatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.18.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.18.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v218")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_secciones_nuevas_presentes(self):
        self.assertIn("thomson_malla", self.recibo)
        self.assertIn("flujo_malla", self.recibo)
        self.assertEqual(
            {e["nombre"] for e in self.recibo["flujo_malla"]},
            NOMBRES_FLUJO_MALLA)

    def test_thomson_coincide_con_construccion(self):
        self.assertEqual(self.recibo["thomson_malla"],
                         construir_thomson_malla())

    def test_flujo_coincide_con_construccion(self):
        self.assertEqual(self.recibo["flujo_malla"],
                         construir_flujo_malla_r1cs())

    def test_emision_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

    def _escribir_autonomo(self, temporal, recibo):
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
            ruta_verificador, ruta_recibo = self._escribir_autonomo(
                temporal, self.recibo)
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

    def test_texto_verificador_define_v17(self):
        self.assertIn("def v17_verificar_thomson_malla",
                      TEXTO_VERIFICADOR_CIRCUITO)
        self.assertIn("def v17_verificar_flujo_malla",
                      TEXTO_VERIFICADOR_CIRCUITO)
        compile(TEXTO_VERIFICADOR_CIRCUITO, "verificador.py", "exec")

    def test_verificador_rechaza_thomson_manipulada(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["thomson_malla"]["thomson"]["potencia_minima"] = 0
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_flujo_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["flujo_malla"][1]["resultado"]["disipacion_extra"] = 0
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_verificador_rechaza_conjunto_incompleto(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["flujo_malla"] = alterado["flujo_malla"][:-1]
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])

    def test_recibo_v16_compatible(self):
        anterior = copy.deepcopy(self.recibo)
        for seccion in ("thomson_malla", "flujo_malla"):
            del anterior[seccion]
        anterior["esquema"] = "auditoria-circuitos-fp/recibo-v16"
        anterior["version"] = "1.6.0"
        anterior = sellar(anterior)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_verificador, ruta_recibo = self._escribir_autonomo(
                temporal, anterior)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_recibo_no_admite_version_mezclada(self):
        mezcla = copy.deepcopy(self.recibo)
        mezcla["esquema"] = "auditoria-circuitos-fp/recibo-v16"
        mezcla = sellar(mezcla)
        self.assertNotEqual(verificar_recibo(mezcla), [])


if __name__ == "__main__":
    unittest.main()
