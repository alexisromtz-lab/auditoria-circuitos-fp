"""Pruebas de H_ZK_27 (jacobiano formal y suavidad de Zariski) y H_ZK_28.

Cubren el jacobiano formal exacto sobre ``F_p``, el rango, la dimension
tangente ``dim T_x = n - rango``, la cota ``dim T_x >= dim R/I``, la
clasificacion liso/singular, la construccion de ``Sing(I)`` mediante
menores y la composicion de cadenas homogeneas de ``k >= 2`` modulos
``.r1cs`` con propagacion exacta del blindaje. Incluyen las rutas de linea
de comandos, el rechazo de una frontera inconsistente y la verificacion
independiente del recibo ``recibo-v211``.
"""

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

from auditoria_fp.casos import (  # noqa: E402
    P_BN254, cadenas_r1cs_bn254, hilbert_bn254, jacobiana_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_CADENA_R1CS, NOMBRES_JACOBIANA, _ideal_denso,
    _modulo_is_zero_binario, construir_cadena_r1cs, construir_jacobiana)
from auditoria_fp.jacobiana import (  # noqa: E402
    JacobianaInvalida, auditar_suavidad_zariski, derivada_parcial,
    evaluar_polinomio, jacobiana_formal, menores_jacobiano)
from auditoria_fp.nullstellensatz import serializar_polinomio  # noqa: E402
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FronteraInconsistente, blindar_is_zero_r1cs, componer_cadena_r1cs,
    parsear_r1cs, parsear_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, sha256_canonico, verificar_recibo)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254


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


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(v) for v in obj.values())
    if isinstance(obj, list):
        return all(_sin_float(v) for v in obj)
    return True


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


def _modulo(testigo, blindado=False):
    """Modulo IsZero con un testigo concreto (vulnerable o blindado)."""
    base = _modulo_is_zero_binario(False, testigo["in"], testigo.get("out"))
    if not blindado:
        return base
    blindado_res = blindar_is_zero_r1cs(
        bytes.fromhex(base["r1cs_hex"]), base["sym"].encode("utf-8"),
        bytes.fromhex(base["wtns_hex"]))
    return {"r1cs_hex": blindado_res["r1cs_hex"],
            "sym": blindado_res["sym"],
            "wtns_hex": blindado_res["wtns_hex"]}


def _satisface(binario, testigo):
    p = binario["p"]
    for restriccion in binario["restricciones"]:
        productos = []
        for campo in ("A", "B", "C"):
            valor = 0
            for cable, coeficiente in restriccion.get(campo) or []:
                valor = (valor + coeficiente * testigo[cable]) % p
            productos.append(valor)
        if (productos[0] * productos[1] - productos[2]) % p != 0:
            return False
    return True


def _caso_jacobiana(nombre):
    for caso in jacobiana_bn254():
        if caso["nombre"] == nombre:
            return caso
    raise KeyError(nombre)


def _caso_cadena(nombre):
    for caso in cadenas_r1cs_bn254():
        if caso["nombre"] == nombre:
            return caso
    raise KeyError(nombre)


class TestJacobianaFormal(unittest.TestCase):
    """Aritmetica exacta del jacobiano y de los menores."""

    def test_derivada_parcial_exacta(self):
        # f = 3 x^2 y + 5 x - 7 y^3
        f = {(2, 1): 3, (1, 0): 5, (0, 3): P - 7}
        dx = derivada_parcial(f, 0, P)
        dy = derivada_parcial(f, 1, P)
        self.assertEqual(dx, {(1, 1): 6, (0, 0): 5})
        self.assertEqual(dy, {(2, 0): 3, (0, 2): (P - 21) % P})

    def test_derivada_de_constante_es_cero(self):
        self.assertEqual(derivada_parcial({(0, 0): 9}, 0, P), {})
        self.assertEqual(derivada_parcial({}, 1, P), {})

    def test_evaluar_polinomio_modular(self):
        f = {(2, 0): 1, (0, 1): P - 1, (0, 0): 4}
        # x^2 - y + 4 en (3, 5) = 9 - 5 + 4 = 8
        self.assertEqual(evaluar_polinomio(f, [3, 5], P), 8)
        # y se reduce modulo p
        self.assertEqual(
            evaluar_polinomio(f, [3, 5 + P], P), 8)

    def test_jacobiana_formal_tiene_forma_correcta(self):
        f = {(1, 1): 1}          # x y
        g = {(2, 0): 1, (0, 2): 1}  # x^2 + y^2
        jacobiana = jacobiana_formal([f, g], 2, P)
        self.assertEqual(jacobiana, [[{(0, 1): 1}, {(1, 0): 1}],
                                     [{(1, 0): 2}, {(0, 1): 2}]])

    def test_jacobiana_formal_respeta_orden_de_columnas(self):
        f = {(1, 2): 1}
        jacobiana = jacobiana_formal([f], [1, 0], P)
        self.assertEqual(jacobiana, [[{(1, 1): 2}, {(0, 2): 1}]])

    def test_jacobiana_rechaza_aridad(self):
        with self.assertRaises(JacobianaInvalida):
            jacobiana_formal([{(1, 0, 0): 1}], 2, P)

    def test_jacobiana_rechaza_numero_de_variables(self):
        with self.assertRaises(JacobianaInvalida):
            jacobiana_formal([], 0, P)

    def test_jacobiana_rechaza_indices_repetidos(self):
        with self.assertRaises(JacobianaInvalida):
            jacobiana_formal([{(1, 0): 1}], [0, 0], P)

    def test_jacobiana_rechaza_indices_con_huecos(self):
        with self.assertRaises(JacobianaInvalida):
            jacobiana_formal([{(1, 0, 0, 0): 1}], [0, 2], P)

    def test_menores_detecta_determinante(self):
        # matriz [[x, 1], [1, y]] -> xy - 1
        jacobiana = [[{(1, 0): 1}, {(0, 0): 1}],
                     [{(0, 0): 1}, {(0, 1): 1}]]
        menores = menores_jacobiano(jacobiana, 2, 2, P)
        self.assertEqual(len(menores), 1)
        self.assertEqual(menores[0], {(1, 1): 1, (0, 0): P - 1})

    def test_menores_elimina_duplicados(self):
        # todas las entradas constantes: los cuatro menores 1x1 valen 1.
        jacobiana = [[{(0, 0): 1}, {(0, 0): 1}],
                     [{(0, 0): 1}, {(0, 0): 1}]]
        menores = menores_jacobiano(jacobiana, 1, 2, P)
        self.assertEqual(len(menores), 1)
        self.assertEqual(menores[0], {(0, 0): 1})

    def test_menores_rango_invalido(self):
        jacobiana = [[{(1, 0): 1}]]
        self.assertEqual(menores_jacobiano(jacobiana, 0, 1, P), [])
        self.assertEqual(menores_jacobiano(jacobiana, 2, 1, P), [])


class TestJacobianaCasos(unittest.TestCase):
    """Los tres casos canonicos medidos de H_ZK_27."""

    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e for e in construir_jacobiana()}

    def test_casos_presentes(self):
        self.assertEqual(set(self.entradas), NOMBRES_JACOBIANA)
        self.assertEqual(len(self.entradas), 3)

    def test_estructura_del_resultado(self):
        for entrada in self.entradas.values():
            resultado = entrada["resultado"]
            for clave in ("generadores", "jacobiana", "dimension_krull",
                          "codimension", "auditorias", "menores",
                          "num_menores", "sing", "sing_generadores",
                          "sing_ideal_unitario", "sing_locus_vacio",
                          "sing_verificado", "verificado"):
                self.assertIn(clave, resultado)
            self.assertEqual(resultado["metodo"],
                             "jacobiano_formal_y_criterio_zariski")

    def test_cada_caso_verificado(self):
        for entrada in self.entradas.values():
            self.assertIs(entrada["verificado"], True)
            self.assertIs(entrada["resultado"]["verificado"], True)
            self.assertIs(entrada["resultado"]["sing_verificado"], True)

    def test_num2bits_dimension_y_codimension(self):
        resultado = self.entradas["num2bits3_podado_suavidad_bn254"][
            "resultado"]
        self.assertEqual(resultado["dimension_krull"], 0)
        self.assertEqual(resultado["codimension"], 4)
        self.assertEqual(resultado["k"], 4)
        self.assertEqual(resultado["num_testigos"], 8)

    def test_num2bits_todos_lisos(self):
        resultado = self.entradas["num2bits3_podado_suavidad_bn254"][
            "resultado"]
        self.assertEqual(resultado["num_lisos"], 8)
        self.assertEqual(resultado["num_singulares"], 0)
        for auditoria in resultado["auditorias"]:
            self.assertEqual(auditoria["clasificacion"], "liso")
            self.assertEqual(auditoria["dimension_tangente"], 0)
            self.assertEqual(auditoria["rango"], 4)
            self.assertTrue(auditoria["en_variedad"])
            self.assertEqual(auditoria["base_nucleo"], [])

    def test_num2bits_sing_es_unitario(self):
        resultado = self.entradas["num2bits3_podado_suavidad_bn254"][
            "resultado"]
        self.assertTrue(resultado["sing_ideal_unitario"])
        self.assertTrue(resultado["sing_locus_vacio"])
        self.assertEqual(resultado["sing"]["dimension"], -1)
        self.assertGreater(resultado["num_menores"], 0)

    def test_is_zero_dimension_y_codimension(self):
        resultado = self.entradas["is_zero_blindado_suavidad_bn254"][
            "resultado"]
        self.assertEqual(resultado["dimension_krull"], 1)
        self.assertEqual(resultado["codimension"], 3)
        self.assertEqual(resultado["k"], 4)
        self.assertEqual(resultado["num_testigos"], 2)

    def test_is_zero_dos_puntos_lisos(self):
        resultado = self.entradas["is_zero_blindado_suavidad_bn254"][
            "resultado"]
        self.assertEqual(resultado["num_lisos"], 2)
        self.assertEqual(resultado["num_singulares"], 0)
        for auditoria in resultado["auditorias"]:
            self.assertEqual(auditoria["clasificacion"], "liso")
            self.assertEqual(auditoria["rango"], 3)
            self.assertEqual(auditoria["dimension_tangente"], 1)
            self.assertEqual(len(auditoria["base_nucleo"]), 1)

    def test_is_zero_sing_es_unitario(self):
        resultado = self.entradas["is_zero_blindado_suavidad_bn254"][
            "resultado"]
        self.assertTrue(resultado["sing_ideal_unitario"])
        self.assertTrue(resultado["sing_locus_vacio"])

    def test_correccion_del_punto_cero(self):
        """(in,out,inv,w) = (0,1,0,1) es liso, no singular."""
        entrada = self.entradas["is_zero_blindado_suavidad_bn254"]
        self.assertIn("correccion", entrada)
        self.assertIn("no-planitud", entrada["correccion"])
        auditorias = entrada["resultado"]["auditorias"]
        cero = [a for a in auditorias if a["punto"] == [0, 1, 0, 1]]
        self.assertEqual(len(cero), 1)
        self.assertEqual(cero[0]["clasificacion"], "liso")
        self.assertEqual(cero[0]["dimension_tangente"], 1)
        self.assertTrue(cero[0]["en_variedad"])

    def test_raiz_doble_dimension_y_singularidad(self):
        resultado = self.entradas["raiz_doble_nilpotente_suavidad_bn254"][
            "resultado"]
        self.assertEqual(resultado["dimension_krull"], 0)
        self.assertEqual(resultado["codimension"], 1)
        self.assertEqual(resultado["num_singulares"], 1)
        auditoria = resultado["auditorias"][0]
        self.assertEqual(auditoria["punto"], [1])
        self.assertEqual(auditoria["rango"], 0)
        self.assertEqual(auditoria["dimension_tangente"], 1)
        self.assertEqual(auditoria["clasificacion"], "singular")

    def test_raiz_doble_sing_es_x_menos_1(self):
        resultado = self.entradas["raiz_doble_nilpotente_suavidad_bn254"][
            "resultado"]
        self.assertFalse(resultado["sing_ideal_unitario"])
        self.assertFalse(resultado["sing_locus_vacio"])
        self.assertEqual(resultado["sing"]["dimension"], 0)
        self.assertEqual(resultado["sing"]["base_reducida"],
                         [[[[0], (P - 1) % P], [[1], 1]]])

    def test_cota_tangente_en_todos_los_testigos(self):
        for entrada in self.entradas.values():
            for auditoria in entrada["resultado"]["auditorias"]:
                self.assertTrue(auditoria["cota_tangente"])
                self.assertGreaterEqual(
                    auditoria["dimension_tangente"],
                    auditoria["dimension_krull"])

    def test_jacobiano_evaluado_recomputa(self):
        for entrada in self.entradas.values():
            resultado = entrada["resultado"]
            k = resultado["k"]
            generadores = [_ideal_denso(k, terminos, P)
                           for terminos in resultado["generadores"]]
            jacobiana = [[_ideal_denso(k, terminos, P) for terminos in fila]
                         for fila in resultado["jacobiana"]]
            for auditoria in resultado["auditorias"]:
                punto = auditoria["punto"]
                esperado = [[evaluar_polinomio(f, punto, P) for f in fila]
                            for fila in jacobiana]
                self.assertEqual(auditoria["jacobiano_evaluado"], esperado)

    def test_menores_recomputan(self):
        for entrada in self.entradas.values():
            resultado = entrada["resultado"]
            k = resultado["k"]
            jacobiana = [[_ideal_denso(k, terminos, P) for terminos in fila]
                         for fila in resultado["jacobiana"]]
            if resultado["dimension_krull"] < 0:
                continue
            r = resultado["codimension"]
            if r == 0:
                continue
            menores = menores_jacobiano(jacobiana, r, k, P)
            self.assertEqual(resultado["num_menores"], len(menores))
            self.assertEqual(resultado["menores"],
                             [serializar_polinomio(f) for f in menores])

    def test_punto_fuera_de_variedad(self):
        caso = _caso_jacobiana("raiz_doble_nilpotente_suavidad_bn254")
        generadores = [_ideal_denso(1, terminos, P)
                       for terminos in caso["generadores"]]
        resultado = auditar_suavidad_zariski(generadores, 1, [[0]], P)
        auditoria = resultado["auditorias"][0]
        self.assertFalse(auditoria["en_variedad"])
        self.assertEqual(auditoria["clasificacion"], "fuera_de_variedad")
        self.assertIsNone(auditoria["cota_tangente"])
        self.assertEqual(resultado["num_lisos"], 0)
        self.assertEqual(resultado["num_singulares"], 0)


class TestCadenaR1CS(unittest.TestCase):
    """Los seis recorridos medidos de H_ZK_28."""

    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e for e in construir_cadena_r1cs()}

    def _con_resultado(self):
        for nombre, entrada in self.entradas.items():
            if "resultado" in entrada:
                yield nombre, entrada

    def test_casos_presentes(self):
        self.assertEqual(set(self.entradas), NOMBRES_CADENA_R1CS)
        self.assertEqual(len(self.entradas), 6)

    def test_cada_caso_verificado(self):
        for entrada in self.entradas.values():
            self.assertIs(entrada["verificado"], True)
            self.assertEqual(entrada["n_modulos"], 3)

    def test_clasificaciones(self):
        esperado = {
            "cadena3_is_zero_vulnerable_bn254": "vulnerable_forjable",
            "cadena3_is_zero_blindada_bn254": "seguro_unico",
            "cadena3_is_zero_primer_eslabon_vulnerable_bn254":
                "vulnerable_forjable",
            "cadena3_is_zero_eslabon_central_vulnerable_bn254":
                "vulnerable_forjable",
            "cadena3_is_zero_ultimo_eslabon_vulnerable_bn254":
                "vulnerable_forjable",
        }
        for nombre, clasificacion in esperado.items():
            self.assertEqual(
                self.entradas[nombre]["resultado"]["clasificacion"],
                clasificacion, nombre)

    def test_todos_vulnerables_es_forjable(self):
        resultado = self.entradas["cadena3_is_zero_vulnerable_bn254"][
            "resultado"]
        self.assertEqual(resultado["valores_salida"], [0, 1])
        self.assertEqual(resultado["num_testigos_forjados"], 1)
        self.assertEqual(resultado["n_wires"], 5)

    def test_cadena_blindada_es_segura(self):
        resultado = self.entradas["cadena3_is_zero_blindada_bn254"][
            "resultado"]
        self.assertEqual(resultado["valores_salida"], [1])
        self.assertEqual(resultado["num_testigos_forjados"], 0)
        self.assertEqual(resultado["n_wires"], 8)
        self.assertIsNone(resultado["testigo_forjado"])
        self.assertIsNone(resultado["wtns_forjado_hex"])

    def test_un_solo_eslabon_vulnerable_propaga(self):
        for nombre in (
                "cadena3_is_zero_primer_eslabon_vulnerable_bn254",
                "cadena3_is_zero_eslabon_central_vulnerable_bn254",
                "cadena3_is_zero_ultimo_eslabon_vulnerable_bn254"):
            resultado = self.entradas[nombre]["resultado"]
            self.assertEqual(resultado["clasificacion"],
                             "vulnerable_forjable", nombre)
            self.assertEqual(resultado["valores_salida"], [0, 1], nombre)
            self.assertEqual(resultado["num_testigos_forjados"], 1, nombre)
            self.assertEqual(resultado["n_wires"], 7, nombre)

    def test_frontera_inconsistente_se_rechaza(self):
        entrada = self.entradas[
            "cadena3_is_zero_frontera_inconsistente_bn254"]
        self.assertNotIn("resultado", entrada)
        self.assertIn("rechazo", entrada)
        self.assertIn("motivo", entrada["rechazo"])
        self.assertEqual(len(entrada["rechazo"]["modulos"]), 3)

    def test_salida_y_publicas_canonicas(self):
        for nombre, entrada in self._con_resultado():
            resultado = entrada["resultado"]
            self.assertEqual(resultado["cable_salida"], 1, nombre)
            self.assertEqual(resultado["publicas"], [2], nombre)
            self.assertEqual(resultado["n_pub_out"], 1, nombre)
            self.assertEqual(resultado["n_pub_in"], 1, nombre)
            self.assertEqual(resultado["n_wires"], len(resultado["testigo"]),
                             nombre)

    def test_r1cs_compuesto_reparsea(self):
        for nombre, entrada in self._con_resultado():
            resultado = entrada["resultado"]
            binario = parsear_r1cs(bytes.fromhex(resultado["r1cs_hex"]))
            self.assertEqual(binario["n_wires"], resultado["n_wires"],
                             nombre)
            self.assertEqual(binario["n_pub_out"], 1, nombre)
            self.assertEqual(binario["n_pub_in"], 1, nombre)

    def test_wtns_compuesto_coincide(self):
        for nombre, entrada in self._con_resultado():
            resultado = entrada["resultado"]
            wtns = parsear_wtns(bytes.fromhex(resultado["wtns_hex"]))
            self.assertEqual(wtns["witness"], resultado["testigo"], nombre)
            self.assertEqual(wtns["n_witness"], resultado["n_wires"], nombre)

    def test_testigo_satisface_el_r1cs(self):
        for nombre, entrada in self._con_resultado():
            resultado = entrada["resultado"]
            binario = parsear_r1cs(bytes.fromhex(resultado["r1cs_hex"]))
            self.assertTrue(
                _satisface(binario, resultado["testigo"]), nombre)

    def test_forja_completa_cuando_es_vulnerable(self):
        for nombre, entrada in self._con_resultado():
            resultado = entrada["resultado"]
            if resultado["clasificacion"] != "vulnerable_forjable":
                continue
            binario = parsear_r1cs(bytes.fromhex(resultado["r1cs_hex"]))
            forjado = parsear_wtns(
                bytes.fromhex(resultado["wtns_forjado_hex"]))
            testigo = forjado["witness"]
            self.assertEqual(len(testigo), resultado["n_wires"], nombre)
            self.assertTrue(_satisface(binario, testigo), nombre)
            self.assertNotEqual(testigo[1], resultado["testigo"][1], nombre)
            for cable in resultado["publicas"]:
                self.assertEqual(testigo[cable],
                                 resultado["testigo"][cable], nombre)

    def test_frontera_coincide_con_los_enlaces(self):
        for nombre, entrada in self._con_resultado():
            resultado = entrada["resultado"]
            self.assertEqual(len(resultado["frontera"]), 2, nombre)
            for enlace in resultado["frontera"]:
                self.assertEqual(len(enlace), 2)
                self.assertNotEqual(enlace[0], enlace[1])

    def test_sym_cubre_todos_los_cables(self):
        for nombre, entrada in self._con_resultado():
            resultado = entrada["resultado"]
            lineas = [l for l in resultado["sym"].splitlines()
                      if l.strip() and not l.startswith("#")]
            self.assertEqual(len(lineas), resultado["n_wires"], nombre)
            self.assertEqual(lineas[0].split(",")[0], "0", nombre)

    def test_composicion_directa_coincide(self):
        caso = _caso_cadena("cadena3_is_zero_blindada_bn254")
        modulos = []
        for modulo in caso["modulos"]:
            base = _modulo_is_zero_binario(False, modulo["entrada"],
                                           modulo.get("salida"))
            blindado = blindar_is_zero_r1cs(
                bytes.fromhex(base["r1cs_hex"]),
                base["sym"].encode("utf-8"),
                bytes.fromhex(base["wtns_hex"]))
            modulos.append({"r1cs": bytes.fromhex(blindado["r1cs_hex"]),
                            "sym": blindado["sym"],
                            "wtns": bytes.fromhex(blindado["wtns_hex"])})
        resultado = componer_cadena_r1cs(
            modulos, caso["enlaces"], caso["salida"], caso["publicas"])
        self.assertEqual(resultado["clasificacion"], "seguro_unico")
        self.assertEqual(resultado["num_testigos_forjados"], 0)
        self.assertEqual(resultado["n_wires"], 8)

    def test_frontera_inconsistente_directa(self):
        modulos = [
            {"r1cs": bytes.fromhex(_modulo(test)["r1cs_hex"]),
             "sym": _modulo(test)["sym"],
             "wtns": bytes.fromhex(_modulo(test)["wtns_hex"])}
            for test in ({"in": 0, "out": 0}, {"in": 1}, {"in": 0})]
        with self.assertRaises(FronteraInconsistente):
            componer_cadena_r1cs(
                modulos,
                [[[1, "out"], [2, "in"]], [[2, "out"], [3, "in"]]],
                [3, "out"], [[1, "in"]])

    def test_rechaza_un_solo_modulo(self):
        with self.assertRaises(ValueError):
            componer_cadena_r1cs(
                [{"r1cs": b"", "sym": "", "wtns": b""}], [], [1, "out"])


class TestCLICadena(unittest.TestCase):
    """Rutas de linea de comandos de ``--componer-cadena-r1cs``."""

    def _escribir(self, directorio, nombres, blindados, entradas,
                  salidas=None):
        rutas = {}
        if salidas is None:
            salidas = [None] * len(nombres)
        for nombre, blindado, entrada, salida in zip(
                nombres, blindados, entradas, salidas):
            modulo = _modulo({"in": entrada, "out": salida},
                             blindado=blindado)
            rutas[nombre] = _escribir_modulo(directorio, nombre, modulo)
        return rutas

    def test_cadena_blindada_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, ["a", "b", "c"],
                                   [True, True, True], [0, 1, 0])
            rc, salida = _ejecutar_cli(
                ["--componer-cadena-r1cs",
                 ",".join(rutas[n]["r1cs"] for n in "abc"),
                 "--sym-cadena", ",".join(rutas[n]["sym"] for n in "abc"),
                 "--wtns-cadena",
                 ",".join(rutas[n]["wtns"] for n in "abc"),
                 "--frontera", "1:out=2:in,2:out=3:in",
                 "--salida", "3:out", "--publicas", "1:in", "--json"],
                temporal)
            self.assertEqual(rc, 0, salida)
            datos = json.loads(salida)
            self.assertEqual(datos["clasificacion"], "seguro_unico")
            self.assertEqual(datos["n_modulos"], 3)
            self.assertEqual(datos["num_testigos_forjados"], 0)

    def test_cadena_vulnerable_rc2_y_artefactos(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, ["a", "b", "c"],
                                   [False, False, False], [0, 1, 0])
            rc, salida = _ejecutar_cli(
                ["--componer-cadena-r1cs",
                 ",".join(rutas[n]["r1cs"] for n in "abc"),
                 "--sym-cadena", ",".join(rutas[n]["sym"] for n in "abc"),
                 "--wtns-cadena",
                 ",".join(rutas[n]["wtns"] for n in "abc"),
                 "--frontera", "1:out=2:in,2:out=3:in",
                 "--salida", "3:out", "--publicas", "1:in",
                 "--salida-r1cs", "cadena", "--json"],
                temporal)
            self.assertEqual(rc, 2, salida)
            datos = json.loads(salida)
            self.assertEqual(datos["clasificacion"], "vulnerable_forjable")
            self.assertEqual(datos["num_testigos_forjados"], 1)
            for extension in (".r1cs", ".sym", ".wtns"):
                self.assertTrue(
                    os.path.exists(os.path.join(temporal,
                                                "cadena" + extension)),
                    extension)

    def test_cadena_un_eslabon_vulnerable_rc2(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, ["a", "b", "c"],
                                   [False, True, True], [0, 1, 0])
            rc, salida = _ejecutar_cli(
                ["--componer-cadena-r1cs",
                 ",".join(rutas[n]["r1cs"] for n in "abc"),
                 "--sym-cadena", ",".join(rutas[n]["sym"] for n in "abc"),
                 "--wtns-cadena",
                 ",".join(rutas[n]["wtns"] for n in "abc"),
                 "--frontera", "1:out=2:in,2:out=3:in",
                 "--salida", "3:out", "--publicas", "1:in", "--json"],
                temporal)
            self.assertEqual(rc, 2, salida)
            self.assertEqual(json.loads(salida)["clasificacion"],
                             "vulnerable_forjable")

    def test_frontera_inconsistente_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, ["a", "b", "c"],
                                   [False, False, False], [0, 1, 0],
                                   [0, None, None])
            rc, salida = _ejecutar_cli(
                ["--componer-cadena-r1cs",
                 ",".join(rutas[n]["r1cs"] for n in "abc"),
                 "--sym-cadena", ",".join(rutas[n]["sym"] for n in "abc"),
                 "--wtns-cadena",
                 ",".join(rutas[n]["wtns"] for n in "abc"),
                 "--frontera", "1:out=2:in,2:out=3:in",
                 "--salida", "3:out", "--publicas", "1:in", "--json"],
                temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_un_solo_modulo_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, ["a"], [False], [0])
            rc, salida = _ejecutar_cli(
                ["--componer-cadena-r1cs", rutas["a"]["r1cs"],
                 "--sym-cadena", rutas["a"]["sym"],
                 "--wtns-cadena", rutas["a"]["wtns"],
                 "--frontera", "1:out=2:in", "--salida", "1:out",
                 "--json"], temporal)
            self.assertEqual(rc, 1, salida)

    def test_sin_wtns_rc2_por_parser(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, ["a", "b"], [False, False],
                                   [0, 1])
            rc, salida = _ejecutar_cli(
                ["--componer-cadena-r1cs",
                 rutas["a"]["r1cs"] + "," + rutas["b"]["r1cs"],
                 "--frontera", "1:out=2:in", "--salida", "2:out"],
                temporal)
            self.assertNotEqual(rc, 0, salida)

    def test_wtns_desalineados_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, ["a", "b"], [False, False],
                                   [0, 1])
            rc, salida = _ejecutar_cli(
                ["--componer-cadena-r1cs",
                 rutas["a"]["r1cs"] + "," + rutas["b"]["r1cs"],
                 "--wtns-cadena", rutas["a"]["wtns"],
                 "--frontera", "1:out=2:in", "--salida", "2:out"],
                temporal)
            self.assertEqual(rc, 1, salida)


class TestReciboV14(unittest.TestCase):
    """Recibo ``recibo-v211`` y su verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.11.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v211")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_secciones_nuevas_presentes(self):
        for seccion in ("jacobiana", "cadena_r1cs"):
            self.assertIn(seccion, self.recibo)
        self.assertEqual(
            {e["nombre"] for e in self.recibo["jacobiana"]},
            NOMBRES_JACOBIANA)
        self.assertEqual(
            {e["nombre"] for e in self.recibo["cadena_r1cs"]},
            NOMBRES_CADENA_R1CS)

    def test_jacobiana_coincide_con_construccion(self):
        declarado = {e["nombre"]: e["resultado"]
                     for e in self.recibo["jacobiana"]}
        construido = {e["nombre"]: e["resultado"]
                      for e in construir_jacobiana()}
        self.assertEqual(declarado, construido)

    def test_cadena_coincide_con_construccion(self):
        declarado = {e["nombre"]: e.get("resultado", e.get("rechazo"))
                     for e in self.recibo["cadena_r1cs"]}
        construido = {e["nombre"]: e.get("resultado", e.get("rechazo"))
                      for e in construir_cadena_r1cs()}
        self.assertEqual(declarado, construido)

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
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            texto = json_canonico(self.recibo)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(texto)
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            marca = '"sha256": "'
            posicion = texto.find(marca) + len(marca)
            sustituto = "0" if texto[posicion] != "0" else "1"
            mutado = texto[:posicion] + sustituto + texto[posicion + 1:]
            self.assertEqual(sum(a != b for a, b in zip(texto, mutado)), 1)
            ruta_mutada = os.path.join(temporal, "mutado.json")
            with open(ruta_mutada, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(mutado)
            rc, salida = _ejecutar(ruta_verificador, ruta_mutada)
            self.assertEqual(rc, 1, salida)
            self.assertIn("sha256", salida)

    def _verificar_como(self, recibo):
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            return _ejecutar(ruta_verificador, ruta_recibo)

    def test_recibo_v13_compatible(self):
        actual = self.recibo
        v13 = dict(actual)
        for seccion in ("jacobiana", "cadena_r1cs"):
            del v13[seccion]
        v13["esquema"] = "auditoria-circuitos-fp/recibo-v13"
        v13["version"] = "1.3.0"
        v13 = sellar(v13)
        self.assertNotIn("jacobiana", v13)
        rc, salida = self._verificar_como(v13)
        self.assertEqual(rc, 0, salida)

    def test_recibo_v12_compatible(self):
        actual = self.recibo
        v12 = dict(actual)
        for seccion in ("jacobiana", "cadena_r1cs", "discriminante",
                        "blindaje_r1cs", "composicion_r1cs"):
            del v12[seccion]
        v12["esquema"] = "auditoria-circuitos-fp/recibo-v12"
        v12["version"] = "1.2.0"
        v12 = sellar(v12)
        rc, salida = self._verificar_como(v12)
        self.assertEqual(rc, 0, salida)

    def test_recibo_no_admite_version_mezclada(self):
        actual = self.recibo
        mezcla = dict(actual)
        mezcla["esquema"] = "auditoria-circuitos-fp/recibo-v13"
        mezcla = sellar(mezcla)
        rc, salida = self._verificar_como(mezcla)
        self.assertEqual(rc, 1, salida)


if __name__ == "__main__":
    unittest.main()
