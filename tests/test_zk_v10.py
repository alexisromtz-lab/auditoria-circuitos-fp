"""Pruebas de H_ZK_19 (radical exacto) y H_ZK_20 (sizigias y poda)."""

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
    P_BN254, radical_bn254, sizigias_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_RADICAL, NOMBRES_SIZIGIAS, _ideal_denso, construir_radical,
    construir_sizigias)
from auditoria_fp.nullstellensatz import (  # noqa: E402
    deserializar_polinomio, deserializar_sistema)
from auditoria_fp.polinomios import (  # noqa: E402
    buchberger, dividir, normalizar, reducida)
from auditoria_fp.radical import (  # noqa: E402
    LIMITE_EXPONENTE_RADICAL, descomponer_ideal, interseccion_ideales,
    radical_ideal, strong_nullstellensatz)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, escribir_artefactos,
    json_canonico, sellar, verificar_recibo)
from auditoria_fp.sizigias import (  # noqa: E402
    detectar_redundantes, podar_sistema, sizigias_ideales)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254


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


def _sumar(f, g, p):
    h = dict(f)
    for m, c in g.items():
        h[m] = (h.get(m, 0) + c) % p
        if not h[m]:
            del h[m]
    return h


def _multiplicar(f, g, p):
    h = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            h[m] = (h.get(m, 0) + c1 * c2) % p
    return {m: c for m, c in h.items() if c}


def _potencia(f, exponente, p):
    n = len(next(iter(f)))
    resultado = {(0,) * n: 1}
    for _ in range(exponente):
        resultado = _multiplicar(resultado, f, p)
    return resultado


def _generadores(resultado):
    return deserializar_sistema(resultado["generadores"], P)


class TestInterseccionV10(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.casos = {entrada["nombre"]: entrada
                     for entrada in construir_radical()}
        cls.resultado = cls.casos["interseccion_ideal_simple_bn254"]

    def test_nombres_registrados(self):
        self.assertEqual(set(self.casos), NOMBRES_RADICAL)
        self.assertIn("interseccion_ideal_simple_bn254", self.casos)

    def test_base_es_x0_por_x1(self):
        base = deserializar_sistema(self.resultado["resultado"]["base"], P)
        self.assertEqual(base, [{(1, 1): 1}])

    def test_monomios_principales(self):
        self.assertEqual(self.resultado["resultado"]["monomios_principales"],
                         [[1, 1]])

    def test_teorema_de_eliminacion(self):
        self.assertTrue(
            self.resultado["resultado"]["teorema_eliminacion"])
        self.assertEqual(self.resultado["resultado"]["metodo"],
                         "interseccion_rabinowitsch_block_lex")

    def test_base_vive_en_ambos_ideales(self):
        resultado = self.resultado["resultado"]
        gen_I = deserializar_sistema(resultado["generadores_I"], P)
        gen_J = deserializar_sistema(resultado["generadores_J"], P)
        G_I = buchberger(gen_I, P)
        G_J = buchberger(gen_J, P)
        for f in deserializar_sistema(resultado["base"], P):
            self.assertEqual(dividir(f, G_I, P)[1], {})
            self.assertEqual(dividir(f, G_J, P)[1], {})

    def test_bloque_aumentado_usa_t(self):
        resultado = self.resultado["resultado"]
        bloque = deserializar_sistema(resultado["generadores_aumentados"], P)
        self.assertEqual(len(bloque), 2)
        self.assertTrue(all(len(m) == 3 for f in bloque for m in f))
        self.assertTrue(any(m[0] for f in bloque for m in f))

    def test_api_directa_interseccion(self):
        x0 = {(1, 0): 1}
        x1 = {(0, 1): 1}
        salida = interseccion_ideales([x0], [x1], 2, P)
        self.assertEqual(deserializar_sistema(salida["base"], P),
                         [{(1, 1): 1}])
        self.assertTrue(salida["teorema_eliminacion"])


class TestDescomposicionV10(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.casos = {entrada["nombre"]: entrada["resultado"]
                     for entrada in construir_radical()}

    def test_ambas_descomposiciones_presentes(self):
        self.assertIn("is_zero_vulnerable_descomposicion_bn254", self.casos)
        self.assertIn("is_zero_blindado_descomposicion_bn254", self.casos)

    def test_exponente_uno_y_marca(self):
        for nombre in ("is_zero_vulnerable_descomposicion_bn254",
                       "is_zero_blindado_descomposicion_bn254"):
            resultado = self.casos[nombre]
            self.assertEqual(resultado["exponente_m"], 1)
            self.assertTrue(resultado["igual_a_ideal"])
            self.assertTrue(resultado["teorema_descomposicion"])

    def test_pruebas_uno_dos_tres(self):
        for nombre in ("is_zero_vulnerable_descomposicion_bn254",
                       "is_zero_blindado_descomposicion_bn254"):
            pruebas = self.casos[nombre]["pruebas"]
            self.assertEqual([p["exponente"] for p in pruebas], [1, 2, 3])
            self.assertTrue(all(p["igual_a_I"] for p in pruebas))

    def test_saturacion_y_fibra_son_exactas(self):
        for nombre in ("is_zero_vulnerable_descomposicion_bn254",
                       "is_zero_blindado_descomposicion_bn254"):
            resultado = self.casos[nombre]
            generadores = _generadores(resultado)
            f = deserializar_polinomio(resultado["saturante"], P)
            pruebas = {p["exponente"]: p["interseccion"]
                       for p in resultado["pruebas"]}
            for m in (1, 2, 3):
                fibra = list(generadores) + [_potencia(f, m, P)]
                salida = interseccion_ideales(
                    deserializar_sistema(resultado["base_saturada"], P),
                    fibra, resultado["k"], P)
                self.assertEqual(
                    deserializar_sistema(salida["base"], P),
                    deserializar_sistema(pruebas[m], P))

    def test_cofactores_de_la_interseccion(self):
        for nombre in ("is_zero_vulnerable_descomposicion_bn254",
                       "is_zero_blindado_descomposicion_bn254"):
            resultado = self.casos[nombre]
            generadores = _generadores(resultado)
            for registro in resultado["cofactores_interseccion_en_I"]:
                h = deserializar_polinomio(registro["polinomio"], P)
                cofactores = [deserializar_polinomio(c, P)
                              for c in registro["cofactores"]]
                self.assertEqual(len(cofactores), len(generadores))
                total = {}
                for factor, coef in zip(generadores, cofactores):
                    total = _sumar(total, _multiplicar(factor, coef, P), P)
                self.assertEqual(total, h)
                self.assertTrue(registro["identidad_verificada"])

    def test_api_directa_raiz_doble(self):
        generador = {(2,): 1, (1,): (P - 2) % P, (0,): 1}
        f = {(1,): 1, (0,): (P - 1) % P}
        salida = descomponer_ideal([generador], f, 1, P)
        self.assertEqual(salida["exponente_m"], 2)
        self.assertEqual([p["igual_a_I"] for p in salida["pruebas"]],
                         [False, True, True])


class TestStrongNullstellensatzV10(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raiz = next(
            entrada["resultado"] for entrada in construir_radical()
            if entrada["nombre"] == "raiz_doble_nilpotente_radical_bn254")
        cls.fuerte = cls.raiz["strong_nullstellensatz"]

    def test_en_radical_pero_no_en_ideal(self):
        self.assertFalse(self.fuerte["en_ideal"])
        self.assertTrue(self.fuerte["en_radical"])
        self.assertTrue(self.fuerte["ideal_aumentado_unitario"])

    def test_exponente_minimo_dos(self):
        self.assertEqual(self.fuerte["exponente_minimo"], 2)
        self.assertTrue(self.fuerte["minimalidad_verificada"])

    def test_cofactores_reproducen_la_potencia(self):
        generadores = _generadores(self.fuerte)
        g = deserializar_polinomio(self.fuerte["objetivo"], P)
        cofactores = [deserializar_polinomio(c, P)
                      for c in self.fuerte["cofactores"]]
        self.assertEqual(len(cofactores), len(generadores))
        total = {}
        for factor, coef in zip(generadores, cofactores):
            total = _sumar(total, _multiplicar(factor, coef, P), P)
        self.assertEqual(total, _potencia(g, 2, P))
        self.assertTrue(self.fuerte["identidad_verificada"])

    def test_base_aumentada_unitario(self):
        base = deserializar_sistema(self.fuerte["base_aumentada"], P)
        self.assertIn({(0, 0): 1}, base)

    def test_casos_sin_objetivo_no_llevan_bloque(self):
        casos = {entrada["nombre"]: entrada["resultado"]
                 for entrada in construir_radical()}
        for nombre in ("bifurcacion_semisimple_radical_bn254",
                       "num2bits3_blindado_radical_bn254"):
            self.assertIsNone(casos[nombre]["strong_nullstellensatz"])

    def test_api_directa(self):
        generador = {(2,): 1, (1,): (P - 2) % P, (0,): 1}
        g = {(1,): 1, (0,): (P - 1) % P}
        salida = strong_nullstellensatz([generador], g, 1, P)
        self.assertFalse(salida["en_ideal"])
        self.assertTrue(salida["en_radical"])
        self.assertEqual(salida["exponente_minimo"], 2)
        self.assertGreaterEqual(LIMITE_EXPONENTE_RADICAL, 2)


class TestRadicalV10(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.casos = {entrada["nombre"]: entrada["resultado"]
                     for entrada in construir_radical()}

    def test_base_radical_de_la_raiz_doble(self):
        base = deserializar_sistema(
            self.casos["raiz_doble_nilpotente_radical_bn254"]
            ["radical"]["base_radical"], P)
        self.assertEqual(base, [{(1,): 1, (0,): (P - 1) % P}])

    def test_radical_idempotente(self):
        for nombre, resultado in self.casos.items():
            if resultado.get("tipo") != "radical":
                continue
            self.assertTrue(resultado["radical"]["radical_idempotente"])

    def test_raiz_doble_baja_de_dos_a_uno(self):
        comparacion = self.casos["raiz_doble_nilpotente_radical_bn254"][
            "comparacion"]
        self.assertEqual(comparacion["multiplicidad_original"], 2)
        self.assertEqual(comparacion["multiplicidad_radical"], 1)
        self.assertTrue(comparacion["desigualdad_multiplicidad"])
        self.assertTrue(comparacion["estrictamente_mayor"])

    def test_bifurcacion_conserva_dos(self):
        comparacion = self.casos["bifurcacion_semisimple_radical_bn254"][
            "comparacion"]
        self.assertEqual(comparacion["multiplicidad_original"], 2)
        self.assertEqual(comparacion["multiplicidad_radical"], 2)
        self.assertFalse(comparacion["estrictamente_mayor"])

    def test_num2bits_conserva_uno(self):
        comparacion = self.casos["num2bits3_blindado_radical_bn254"][
            "comparacion"]
        self.assertEqual(comparacion["multiplicidad_original"], 1)
        self.assertEqual(comparacion["multiplicidad_radical"], 1)
        self.assertFalse(comparacion["estrictamente_mayor"])

    def test_dimension_cero_en_todos(self):
        for nombre, resultado in self.casos.items():
            if resultado.get("tipo") != "radical":
                continue
            self.assertEqual(resultado["radical"]["dimension_krull"], 0)
            self.assertEqual(resultado["comparacion"]["dimension_original"], 0)
            self.assertEqual(resultado["comparacion"]["dimension_radical"], 0)

    def test_registros_de_eliminacion(self):
        for nombre, resultado in self.casos.items():
            if resultado.get("tipo") != "radical":
                continue
            registros = resultado["radical"]["eliminacion"]
            self.assertEqual([r["variable"] for r in registros],
                             list(range(resultado["k"])))
            for registro in registros:
                self.assertIn("grados", registro)
                self.assertGreaterEqual(registro["exponente_minimo"], 1)

    def test_cofactores_radicales(self):
        for nombre, resultado in self.casos.items():
            if resultado.get("tipo") != "radical":
                continue
            generadores = _generadores(resultado)
            for registro in resultado["radical"]["eliminacion"]:
                polinomio = deserializar_polinomio(
                    registro["parte_sin_cuadrados"], P)
                cofactores = [deserializar_polinomio(c, P)
                              for c in registro["cofactores"]]
                self.assertEqual(len(cofactores), len(generadores))
                total = {}
                for factor, coef in zip(generadores, cofactores):
                    total = _sumar(total, _multiplicar(factor, coef, P), P)
                self.assertEqual(
                    total, _potencia(polinomio,
                                     registro["exponente_minimo"], P))

    def test_api_directa(self):
        generador = {(2,): 1, (1,): (P - 2) % P, (0,): 1}
        salida = radical_ideal([generador], 1, P)
        self.assertTrue(salida["radical_idempotente"])
        self.assertEqual(deserializar_sistema(salida["base_radical"], P),
                         [{(1,): 1, (0,): (P - 1) % P}])

    def test_rechaza_dimension_positiva(self):
        with self.assertRaises(ValueError):
            radical_ideal([{(1, 0): 1}], 2, P)


class TestSizigiasV10(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.casos = {entrada["nombre"]: entrada["resultado"]
                     for entrada in construir_sizigias()}

    def test_nombres_registrados(self):
        self.assertEqual(set(self.casos), NOMBRES_SIZIGIAS)
        self.assertEqual(NOMBRES_SIZIGIAS,
                         {"num2bits3_redundante_bn254",
                          "mux1_redundante_bn254"})

    def test_base_reducida_coincide(self):
        for nombre, resultado in self.casos.items():
            generadores = _generadores(resultado)
            esperada = reducida(buchberger(generadores, P), P)
            declarada = deserializar_sistema(
                resultado["sizigias"]["base_reducida"], P)
            self.assertEqual(declarada, esperada)

    def test_numero_de_sizigias(self):
        self.assertGreaterEqual(
            self.casos["num2bits3_redundante_bn254"]
            ["sizigias"]["numero_sizigias"], 1)
        self.assertGreaterEqual(
            self.casos["mux1_redundante_bn254"]
            ["sizigias"]["numero_sizigias"], 1)

    def test_cada_sizigia_se_anula(self):
        for nombre, resultado in self.casos.items():
            generadores = _generadores(resultado)
            for registro in resultado["sizigias"]["sizigias"]:
                coefs = [deserializar_polinomio(c, P)
                         for c in registro["coeficientes"]]
                self.assertEqual(len(coefs), len(generadores))
                total = {}
                for factor, coef in zip(generadores, coefs):
                    total = _sumar(total, _multiplicar(factor, coef, P), P)
                self.assertEqual(total, {})
                self.assertTrue(registro["verificada"])

    def test_modulo_de_sizigias_marcado(self):
        for resultado in self.casos.values():
            self.assertTrue(
                resultado["sizigias"]["modulo_sizigias_generado"])

    def test_poda_elimina_solo_el_extra(self):
        for nombre, resultado in self.casos.items():
            poda = resultado["poda"]
            self.assertEqual(poda["indices_activos"], [0, 1, 2, 3])
            self.assertEqual([r["indice"] for r in poda["eliminados"]], [4])
            self.assertEqual(poda["m"], 5)
            self.assertEqual(poda["m_podado"], 4)

    def test_poda_conserva_el_ideal(self):
        for resultado in self.casos.values():
            poda = resultado["poda"]
            self.assertTrue(poda["ideal_igual"])
            original = _generadores(resultado)
            podado = deserializar_sistema(poda["sistema_podado"], P)
            self.assertEqual(reducida(buchberger(original, P), P),
                             reducida(buchberger(podado, P), P))

    def test_invariantes_de_la_poda(self):
        for resultado in self.casos.values():
            invariantes = resultado["invariantes"]
            for clave in ("dimension_igual", "multiplicidad_igual",
                          "grado_igual", "hilbert_polynomial_igual",
                          "valores_hilbert_iguales",
                          "conteos_por_grado_iguales"):
                self.assertTrue(invariantes[clave], clave)

    def test_mux_conserva_multiplicidad_dos(self):
        invariantes = self.casos["mux1_redundante_bn254"]["invariantes"]
        self.assertEqual(invariantes["multiplicidad_original"], 2)
        self.assertEqual(invariantes["multiplicidad_podado"], 2)

    def test_cofactores_de_los_eliminados(self):
        for resultado in self.casos.values():
            generadores = _generadores(resultado)
            for registro in resultado["poda"]["eliminados"]:
                h = deserializar_polinomio(registro["polinomio"], P)
                cofactores = [deserializar_polinomio(c, P)
                              for c in registro["cofactores"]]
                self.assertEqual(len(cofactores), len(generadores))
                total = {}
                for factor, coef in zip(generadores, cofactores):
                    total = _sumar(total, _multiplicar(factor, coef, P), P)
                self.assertEqual(total, h)
                self.assertTrue(registro["identidad_verificada"])


class TestModuloSizigiasV10(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.caso = sizigias_bn254()[0]
        cls.generadores = [_ideal_denso(cls.caso["k"], terminos, P)
                           for terminos in cls.caso["generadores"]]

    def test_api_directa_sizigias(self):
        salida = sizigias_ideales(self.generadores, self.caso["k"], P)
        self.assertEqual(salida["numero_sizigias"], len(salida["sizigias"]))
        esperada = reducida(buchberger(self.generadores, P), P)
        self.assertEqual(deserializar_sistema(salida["base_reducida"], P),
                         esperada)

    def test_api_directa_redundantes(self):
        registros = detectar_redundantes(
            self.generadores, self.caso["k"], P)
        self.assertIn(4, [r["indice"] for r in registros])

    def test_api_directa_poda(self):
        salida = podar_sistema(self.generadores, self.caso["k"], P)
        self.assertEqual(salida["indices_activos"], [0, 1, 2, 3])
        self.assertEqual([r["indice"] for r in salida["eliminados"]], [4])
        self.assertEqual(len(salida["sistema_podado"]), 4)


class TestReciboV10(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.20.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v220")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_secciones_nuevas_presentes(self):
        self.assertIn("radical", self.recibo)
        self.assertIn("sizigias", self.recibo)
        self.assertEqual({e["nombre"] for e in self.recibo["radical"]},
                         NOMBRES_RADICAL)
        self.assertEqual({e["nombre"] for e in self.recibo["sizigias"]},
                         NOMBRES_SIZIGIAS)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_secciones_coinciden_con_construccion(self):
        for seccion, constructor in (("radical", construir_radical),
                                     ("sizigias", construir_sizigias)):
            declarado = {e["nombre"]: e["resultado"]
                         for e in self.recibo[seccion]}
            directo = {e["nombre"]: e["resultado"]
                       for e in constructor()}
            self.assertEqual(declarado, directo)

    def test_construccion_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

    def test_mutacion_radical_resellada_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["radical"]
                       if e["nombre"] == "raiz_doble_nilpotente_radical_bn254")
        entrada["resultado"]["comparacion"]["multiplicidad_radical"] = 2
        recibo = sellar(recibo)
        self.assertTrue(any("radical" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_sizigias_resellada_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["sizigias"]
                       if e["nombre"] == "num2bits3_redundante_bn254")
        entrada["resultado"]["poda"]["m_podado"] = 5
        recibo = sellar(recibo)
        self.assertTrue(any("sizigias" in fallo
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

    def test_recibo_v9_sigue_siendo_aceptado(self):
        actual = self.recibo
        v9 = sellar({
            "esquema": "auditoria-circuitos-fp/recibo-v9",
            "version": "0.9.0",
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
            "saturacion": actual["saturacion"],
            "hilbert": actual["hilbert"],
        })
        self.assertNotIn("radical", v9)
        self.assertNotIn("sizigias", v9)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(v9))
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
