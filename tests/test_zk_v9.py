"""Pruebas de H_ZK_17 (saturacion) y H_ZK_18 (Hilbert), vigentes en v1.0.0."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _cache_recibo import recibo_cacheado  # noqa: E402

from auditoria_fp.casos import P_BN254, hilbert_bn254, saturaciones_bn254  # noqa: E402
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_HILBERT, NOMBRES_SATURACION, construir_hilbert,
    construir_saturacion)
from auditoria_fp.hilbert import (  # noqa: E402
    LIMITE_GRADO_HILBERT, LIMITE_MONOMIOS_HILBERT, auditar_hilbert,
    funcion_hilbert, multiplicidad_hilbert, polinomio_por_diferencias)
from auditoria_fp.polinomios import (  # noqa: E402
    dividir, es_groebner, es_reducida, normalizar)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, escribir_artefactos,
    json_canonico, sellar, verificar_recibo)
from auditoria_fp.saturacion import (  # noqa: E402
    LIMITE_EXPONENTE_SATURACION, auditar_saturacion, saturar_ideal)
from auditoria_fp.nullstellensatz import (  # noqa: E402
    deserializar_polinomio, deserializar_sistema)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402


def _ejecutar(ruta_verificador, ruta_recibo):
    proceso = subprocess.run(
        [sys.executable, "-B", ruta_verificador, ruta_recibo],
        capture_output=True, text=True)
    return proceso.returncode, proceso.stdout + proceso.stderr


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(v) for v in obj.values())
    if isinstance(obj, list):
        return all(_sin_float(v) for v in obj)
    return True


def _generadores(caso):
    from auditoria_fp.circuitos_binarios import _ideal_denso

    return [_ideal_denso(caso["k"], terminos, P_BN254)
            for terminos in caso["generadores"]]


def _polinomios_de(serializados):
    return [deserializar_polinomio(f, P_BN254) for f in serializados]


def _multiplicar(f, g, p):
    h = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            h[m] = (h.get(m, 0) + c1 * c2) % p
    return {m: c for m, c in h.items() if c}


def _sumar(f, g, p):
    h = dict(f)
    for m, c in g.items():
        h[m] = (h.get(m, 0) + c) % p
        if not h[m]:
            del h[m]
    return h


def _potencia(f, exponente, p):
    n = len(next(iter(f)))
    resultado = {(0,) * n: 1}
    for _ in range(exponente):
        resultado = _multiplicar(resultado, f, p)
    return resultado


def _sin_float_valores(valores):
    return all(isinstance(x, int) and not isinstance(x, bool)
               for x in valores)


def _evaluar(coeficientes, x):
    acc = Fraction(0)
    for c in reversed(coeficientes):
        acc = acc * x + c
    return acc


class TestSaturacionV9(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.auditorias = {entrada["nombre"]: entrada["resultado"]
                          for entrada in construir_saturacion()}
        cls.casos = {caso["nombre"]: caso for caso in saturaciones_bn254()}

    def test_nombres_registrados(self):
        self.assertEqual(
            NOMBRES_SATURACION,
            {"is_zero_vulnerable_saturacion_bn254",
             "is_zero_blindado_saturacion_bn254"})
        self.assertEqual(set(self.auditorias), NOMBRES_SATURACION)

    def test_metadatos_de_descomposicion(self):
        for resultado in self.auditorias.values():
            self.assertEqual(resultado["k"], 4)
            self.assertEqual(resultado["internas"], [2, 3])
            self.assertEqual(resultado["frontera"], [0, 1])
            self.assertEqual(resultado["variable_saturante"], 0)
            self.assertEqual(resultado["salida"], 1)
            self.assertEqual(resultado["metodo"],
                             "saturacion_rabinowitsch_block_lex")

    def test_generica_vulnerable_es_out(self):
        resultado = self.auditorias["is_zero_vulnerable_saturacion_bn254"]
        base = _polinomios_de(resultado["generico"]["base_frontera"])
        self.assertEqual(len(base), 1)
        self.assertEqual(base[0], {(0, 1, 0, 0): 1})
        self.assertEqual(resultado["generico"]["krull"], 1)

    def test_fibra_vulnerable_anade_out_cero_y_uno(self):
        resultado = self.auditorias["is_zero_vulnerable_saturacion_bn254"]
        self.assertEqual(resultado["comparacion"]["salidas_generico"], [0])
        self.assertEqual(resultado["comparacion"]["salidas_fibra"], [0, 1])
        self.assertEqual(
            resultado["comparacion"]["estado"], "fibra_anade_puntos")
        self.assertEqual(
            resultado["comparacion"]["salidas_solo_en_fibra"], [1])

    def test_fibra_vulnerable_es_in_y_out2_menos_out(self):
        resultado = self.auditorias["is_zero_vulnerable_saturacion_bn254"]
        comprimida = _polinomios_de(
            resultado["fibra"]["base_frontera_comprimida"])
        self.assertEqual(len(comprimida), 2)
        self.assertIn({(1, 0): 1}, comprimida)
        self.assertIn({(0, 2): 1, (0, 1): P_BN254 - 1}, comprimida)
        self.assertEqual(resultado["fibra"]["krull"], 0)
        self.assertEqual(resultado["fibra"]["dimension_cociente"], 2)

    def test_generica_blindada_es_out(self):
        resultado = self.auditorias["is_zero_blindado_saturacion_bn254"]
        base = _polinomios_de(resultado["generico"]["base_frontera"])
        self.assertEqual(base, [{(0, 1, 0, 0): 1}])
        self.assertEqual(resultado["generico"]["krull"], 1)

    def test_fibra_blindada_fija_out_uno(self):
        resultado = self.auditorias["is_zero_blindado_saturacion_bn254"]
        self.assertEqual(resultado["comparacion"]["salidas_generico"], [0])
        self.assertEqual(resultado["comparacion"]["salidas_fibra"], [1])
        self.assertEqual(
            resultado["comparacion"]["estado"],
            "fibra_anade_y_excluye_puntos")
        self.assertEqual(
            resultado["comparacion"]["salidas_solo_en_fibra"], [1])
        self.assertEqual(
            resultado["comparacion"]["salidas_solo_en_generico"], [0])

    def test_fibra_blindada_fija_in_y_out(self):
        resultado = self.auditorias["is_zero_blindado_saturacion_bn254"]
        self.assertEqual(resultado["fibra"]["krull"], 0)
        self.assertEqual(resultado["fibra"]["dimension_cociente"], 1)
        self.assertFalse(resultado["fibra"]["dimension_positiva"])
        comprimida = _polinomios_de(
            resultado["fibra"]["base_frontera_comprimida"])
        self.assertIn({(1, 0): 1}, comprimida)
        self.assertIn({(0, 1): 1, (0, 0): P_BN254 - 1}, comprimida)

    def test_base_saturada_vulnerable_es_out_y_w(self):
        resultado = self.auditorias["is_zero_vulnerable_saturacion_bn254"]
        base = _polinomios_de(resultado["saturacion"]["base_saturada"])
        self.assertEqual(len(base), 2)
        self.assertIn({(0, 1, 0, 0): 1}, base)
        self.assertIn({(0, 0, 0, 1): 1}, base)

    def test_base_saturada_blindada_incluye_inv(self):
        resultado = self.auditorias["is_zero_blindado_saturacion_bn254"]
        base = _polinomios_de(resultado["saturacion"]["base_saturada"])
        self.assertEqual(len(base), 3)
        self.assertIn({(1, 0, 1, 0): 1, (0, 0, 0, 0): P_BN254 - 1}, base)

    def test_exponente_global_positivo(self):
        for nombre, resultado in self.auditorias.items():
            self.assertGreaterEqual(
                resultado["saturacion"]["exponente_global"], 1, nombre)
            self.assertLessEqual(
                resultado["saturacion"]["exponente_global"],
                LIMITE_EXPONENTE_SATURACION)

    def test_cofactores_reproducen_la_identidad(self):
        for nombre, resultado in self.auditorias.items():
            caso = self.casos[nombre]
            generadores = _generadores(caso)
            k = caso["k"]
            variable = [0] * k
            variable[caso["variable_saturante"]] = 1
            f = {tuple(variable): 1}
            for registro in resultado["saturacion"][
                    "generadores_saturados"]:
                g = deserializar_polinomio(registro["polinomio"], P_BN254)
                exponente = registro["exponente_minimo"]
                cofactores = [deserializar_polinomio(h, P_BN254)
                              for h in registro["cofactores"]]
                self.assertEqual(len(cofactores), len(generadores))
                izquierda = _multiplicar(
                    _potencia(f, exponente, P_BN254), g, P_BN254)
                derecha = {}
                for factor, h in zip(generadores, cofactores):
                    derecha = _sumar(
                        derecha, _multiplicar(factor, h, P_BN254), P_BN254)
                self.assertEqual(izquierda, derecha, nombre)

    def test_exponentes_minimos(self):
        for nombre, resultado in self.auditorias.items():
            caso = self.casos[nombre]
            generadores = _generadores(caso)
            k = caso["k"]
            f = {}
            variable = [0] * k
            variable[caso["variable_saturante"]] = 1
            f[tuple(variable)] = 1
            G_I = _base_reducida(generadores)
            for registro in resultado["saturacion"][
                    "generadores_saturados"]:
                g = deserializar_polinomio(registro["polinomio"], P_BN254)
                exponente = registro["exponente_minimo"]
                self.assertGreaterEqual(exponente, 1)
                for menor in range(1, exponente):
                    objetivo = _multiplicar(
                        _potencia(f, menor, P_BN254), g, P_BN254)
                    _, resto = dividir(objetivo, G_I, P_BN254)
                    self.assertTrue(resto, "%s: exponente no minimo" % nombre)

    def test_saturar_ideal_coincide_con_auditoria(self):
        for nombre, resultado in self.auditorias.items():
            caso = self.casos[nombre]
            generadores = _generadores(caso)
            k = caso["k"]
            f = {}
            variable = [0] * k
            variable[caso["variable_saturante"]] = 1
            f[tuple(variable)] = 1
            directo = saturar_ideal(generadores, f, k, P_BN254)
            self.assertEqual(directo["base_saturada"],
                             resultado["saturacion"]["base_saturada"])
            self.assertEqual(directo["exponente_global"],
                             resultado["saturacion"]["exponente_global"])

    def test_auditoria_coincide_con_funcion_directa(self):
        for nombre, caso in self.casos.items():
            directo = auditar_saturacion(
                _generadores(caso), caso["k"], caso["internas"],
                caso["frontera"], caso["variable_saturante"], caso["salida"],
                P_BN254)
            self.assertEqual(directo, self.auditorias[nombre])

    def test_rechaza_variable_saturante_invalida(self):
        caso = self.casos["is_zero_vulnerable_saturacion_bn254"]
        with self.assertRaises(ValueError):
            auditar_saturacion(
                _generadores(caso), caso["k"], caso["internas"],
                caso["frontera"], caso["k"], caso["salida"], P_BN254)

    def test_rechaza_salida_invalida(self):
        caso = self.casos["is_zero_vulnerable_saturacion_bn254"]
        with self.assertRaises(ValueError):
            auditar_saturacion(
                _generadores(caso), caso["k"], caso["internas"],
                caso["frontera"], caso["variable_saturante"], -1, P_BN254)

    def test_rechaza_saturante_nulo(self):
        generadores = [{(1, 0): 1}]
        with self.assertRaises(ValueError):
            saturar_ideal(generadores, {}, 2, P_BN254)

    def test_serializacion_json(self):
        for nombre, resultado in self.auditorias.items():
            texto = json.dumps(resultado, sort_keys=True)
            self.assertEqual(json.loads(texto), resultado)
        self.assertTrue(_sin_float(self.auditorias))


class TestHilbertV9(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.auditorias = {entrada["nombre"]: entrada["resultado"]
                          for entrada in construir_hilbert()}
        cls.casos = {caso["nombre"]: caso for caso in hilbert_bn254()}

    def test_nombres_registrados(self):
        self.assertEqual(len(NOMBRES_HILBERT), 7)
        self.assertEqual(set(self.auditorias), NOMBRES_HILBERT)

    def test_dimensiones_esperadas(self):
        for nombre, caso in self.casos.items():
            self.assertEqual(
                self.auditorias[nombre]["dimension_krull"],
                caso["dimension_esperada"], nombre)

    def test_grado_igual_a_dimension(self):
        for nombre, resultado in self.auditorias.items():
            self.assertEqual(resultado["grado_polinomio"],
                             resultado["dimension_krull"], nombre)
            self.assertTrue(resultado["coincide_dimension"], nombre)

    def test_dimension_cero_multiplicidades(self):
        esperadas = {
            "num2bits3_blindado_bn254": 1,
            "raiz_doble_nilpotente_bn254": 2,
            "bifurcacion_semisimple_bn254": 2,
        }
        for nombre, esperada in esperadas.items():
            resultado = self.auditorias[nombre]
            self.assertEqual(resultado["multiplicidad"], esperada, nombre)
            self.assertEqual(resultado["dimension_cociente"], esperada)
            self.assertTrue(resultado["cero_dim"])
            self.assertEqual(resultado["tamano_base_lex"], esperada)
            self.assertEqual(resultado["tamano_base_grlex"], esperada)

    def test_dimension_uno_blindado(self):
        resultado = self.auditorias["is_zero_blindado_bn254"]
        self.assertEqual(resultado["dimension_krull"], 1)
        self.assertEqual(resultado["grado_polinomio"], 1)
        self.assertEqual(resultado["multiplicidad"], 3)
        self.assertIsNone(resultado["dimension_cociente"])
        self.assertFalse(resultado["cero_dim"])

    def test_dimension_dos(self):
        for nombre, multiplicidad in (
                ("num2bits3_vulnerable_bn254", 1),
                ("mux1_aritmetico_bn254", 2)):
            resultado = self.auditorias[nombre]
            self.assertEqual(resultado["dimension_krull"], 2)
            self.assertEqual(resultado["grado_polinomio"], 2)
            self.assertEqual(resultado["multiplicidad"], multiplicidad)

    def test_dimension_tres_sin_booleano(self):
        resultado = self.auditorias["mux1_aritmetico_sin_booleano_bn254"]
        self.assertEqual(resultado["dimension_krull"], 3)
        self.assertEqual(resultado["grado_polinomio"], 3)
        self.assertEqual(resultado["multiplicidad"], 3)

    def test_polinomio_estabiliza_sobre_la_funcion(self):
        for nombre, resultado in self.auditorias.items():
            polinomio = [Fraction(n, d) for n, d in
                         resultado["hilbert_polynomial"]]
            valores = resultado["valores_hilbert"]
            for s in range(resultado["s_0"], resultado["s_max"] + 1):
                self.assertEqual(_evaluar(polinomio, s), valores[s],
                                 "%s en s=%d" % (nombre, s))

    def test_s_0_dentro_de_la_cota(self):
        for nombre, resultado in self.auditorias.items():
            self.assertLessEqual(resultado["s_0"],
                                 resultado["cota_estabilizacion"], nombre)

    def test_funcion_de_hilbert_empieza_en_uno(self):
        for nombre, resultado in self.auditorias.items():
            self.assertEqual(resultado["valores_hilbert"][0], 1, nombre)

    def test_multiplicidad_es_entera_y_positiva(self):
        for nombre, resultado in self.auditorias.items():
            valor = resultado["multiplicidad"]
            self.assertIs(type(valor), int, nombre)
            self.assertGreaterEqual(valor, 1, nombre)

    def test_polinomio_explicito_blindado(self):
        resultado = self.auditorias["is_zero_blindado_bn254"]
        self.assertEqual(resultado["hilbert_polynomial"],
                         [[1, 1], [3, 1]])

    def test_polinomio_explicito_vulnerable(self):
        resultado = self.auditorias["num2bits3_vulnerable_bn254"]
        self.assertEqual(resultado["hilbert_polynomial"],
                         [[1, 1], [3, 2], [1, 2]])

    def test_polinomio_explicito_mux(self):
        self.assertEqual(
            self.auditorias["mux1_aritmetico_bn254"]["hilbert_polynomial"],
            [[2, 1], [3, 1], [1, 1]])
        self.assertEqual(
            self.auditorias[
                "mux1_aritmetico_sin_booleano_bn254"]["hilbert_polynomial"],
            [[1, 1], [5, 2], [2, 1], [1, 2]])

    def test_bases_lex_y_grlex_coinciden_en_tamano(self):
        for nombre, resultado in self.auditorias.items():
            self.assertEqual(resultado["tamano_base_lex"],
                             resultado["tamano_base_grlex"], nombre)

    def test_base_grlex_reducida(self):
        for nombre, caso in self.casos.items():
            resultado = self.auditorias[nombre]
            base = deserializar_sistema(
                resultado["base_reducida_grlex"], P_BN254)
            self.assertTrue(es_groebner(base, P_BN254, "grlex"), nombre)
            self.assertTrue(es_reducida(base, P_BN254, "grlex"), nombre)

    def test_auditoria_coincide_con_funcion_directa(self):
        for nombre, caso in self.casos.items():
            directo = auditar_hilbert(
                _generadores(caso), caso["k"], P_BN254)
            self.assertEqual(directo, self.auditorias[nombre])

    def test_funcion_hilbert_directa(self):
        principales = [(2,), ]
        valores, por_grado = funcion_hilbert(principales, 1, 3)
        self.assertEqual(por_grado, [1, 1, 0, 0])
        self.assertEqual(valores, [1, 2, 2, 2])

    def test_polinomio_por_diferencias_constante(self):
        polinomio = polinomio_por_diferencias([5, 5, 5, 5], 0)
        self.assertEqual(polinomio, [Fraction(5)])

    def test_multiplicidad_hilbert(self):
        self.assertEqual(multiplicidad_hilbert([Fraction(1), Fraction(3)], 1),
                         3)
        self.assertEqual(
            multiplicidad_hilbert(
                [Fraction(1), Fraction(0), Fraction(1, 2)], 2),
            1)

    def test_rechaza_primo_compuesto(self):
        with self.assertRaises(ValueError):
            auditar_hilbert([{(1,): 1}], 1, 15)

    def test_rechaza_k_invalido(self):
        with self.assertRaises(ValueError):
            auditar_hilbert([], 0, P_BN254)

    def test_limites_positivos(self):
        self.assertGreater(LIMITE_MONOMIOS_HILBERT, 0)
        self.assertGreater(LIMITE_GRADO_HILBERT, 0)

    def test_serializacion_json(self):
        for nombre, resultado in self.auditorias.items():
            texto = json.dumps(resultado, sort_keys=True)
            self.assertEqual(json.loads(texto), resultado)
        self.assertTrue(_sin_float(self.auditorias))


def _base_reducida(generadores):
    from auditoria_fp.polinomios import buchberger, reducida

    return reducida(buchberger(generadores, P_BN254), P_BN254)


class TestReciboV9(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.19.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v219")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_secciones_nuevas_presentes(self):
        self.assertIn("saturacion", self.recibo)
        self.assertIn("hilbert", self.recibo)
        self.assertEqual({e["nombre"] for e in self.recibo["saturacion"]},
                         NOMBRES_SATURACION)
        self.assertEqual({e["nombre"] for e in self.recibo["hilbert"]},
                         NOMBRES_HILBERT)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_secciones_coinciden_con_construccion(self):
        declarado = {e["nombre"]: e["resultado"]
                     for e in self.recibo["saturacion"]}
        directo = {e["nombre"]: e["resultado"]
                   for e in construir_saturacion()}
        self.assertEqual(declarado, directo)
        declarado = {e["nombre"]: e["resultado"]
                     for e in self.recibo["hilbert"]}
        directo = {e["nombre"]: e["resultado"]
                   for e in construir_hilbert()}
        self.assertEqual(declarado, directo)

    def test_construccion_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

    def test_mutacion_cambia_un_byte(self):
        texto = json_canonico(self.recibo)
        posicion = texto.find('"sha256": "') + len('"sha256": "')
        sustituto = "0" if texto[posicion] != "0" else "1"
        mutado = texto[:posicion] + sustituto + texto[posicion + 1:]
        self.assertEqual(sum(a != b for a, b in zip(texto, mutado)), 1)
        self.assertTrue(verificar_recibo(json.loads(mutado)))

    def test_mutacion_hilbert_resellada_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["hilbert"]
                       if e["nombre"] == "is_zero_blindado_bn254")
        entrada["resultado"]["multiplicidad"] = 99
        recibo = sellar(recibo)
        self.assertTrue(any("hilbert" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_saturacion_resellada_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["saturacion"]
                       if e["nombre"] ==
                       "is_zero_vulnerable_saturacion_bn254")
        entrada["resultado"]["comparacion"]["salidas_fibra"] = [0]
        recibo = sellar(recibo)
        self.assertTrue(any("saturacion" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_verificador_autonomo_acepta(self):
        with tempfile.TemporaryDirectory() as temporal:
            escribir_artefactos(temporal)
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "r", encoding="utf-8") as f:
                self.assertEqual(f.read(), TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)

    def test_verificador_autonomo_rechaza_mutacion(self):
        with tempfile.TemporaryDirectory() as temporal:
            escribir_artefactos(temporal)
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_recibo, "r", encoding="utf-8") as f:
                texto = f.read()
            marca = '"sha256": "'
            posicion = texto.find(marca) + len(marca)
            sustituto = "0" if texto[posicion] != "0" else "1"
            mutado = texto[:posicion] + sustituto + texto[posicion + 1:]
            self.assertEqual(
                sum(a != b for a, b in zip(texto, mutado)), 1)
            ruta_mutada = os.path.join(temporal, "mutado.json")
            with open(ruta_mutada, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(mutado)
            rc, salida = _ejecutar(ruta_verificador, ruta_mutada)
            self.assertEqual(rc, 1, salida)
            self.assertIn("sha256", salida)

    def test_recibo_v8_sigue_siendo_aceptado(self):
        actual = self.recibo
        v8 = sellar({
            "esquema": "auditoria-circuitos-fp/recibo-v8",
            "version": "0.8.0",
            "p": actual["p"],
            "casos": actual["casos"],
            "algebra": actual["algebra"],
            "nullstellensatz": actual["nullstellensatz"],
            "hensel": actual["hensel"],
            "hensel_multivariado": actual["hensel_multivariado"],
            "implicacion": actual["implicacion"],
            "obstruccion_p_adica": actual["obstruccion_p_adica"],
            "circuitos_binarios": actual["circuitos_binarios"],
            "stickelberger": actual["stickelberger"],
            "eliminacion": actual["eliminacion"],
            "jacobson": actual["jacobson"],
            "equivalencia": actual["equivalencia"],
        })
        self.assertNotIn("saturacion", v8)
        self.assertNotIn("hilbert", v8)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(v8))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)

    def test_doble_emision_es_identica(self):
        with tempfile.TemporaryDirectory() as a, \
                tempfile.TemporaryDirectory() as b:
            escribir_artefactos(a)
            escribir_artefactos(b)
            for nombre in (NOMBRE_RECIBO, NOMBRE_VERIFICADOR):
                with open(os.path.join(a, nombre), "rb") as fa, \
                        open(os.path.join(b, nombre), "rb") as fb:
                    self.assertEqual(fa.read(), fb.read(), nombre)


if __name__ == "__main__":
    unittest.main()
