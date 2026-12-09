"""Pruebas de H_ZK_15 (Jacobson) y H_ZK_16 (equivalencia) en v0.8.0."""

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

from auditoria_fp.casos import P_BN254  # noqa: E402
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_EQUIVALENCIA, NOMBRES_JACOBSON,
    construir_equivalencia, construir_jacobson)
from auditoria_fp.equivalencia import (  # noqa: E402
    LIMITE_VARIABLES_EQUIVALENCIA, equivalencia_frontera)
from auditoria_fp.jacobson import (  # noqa: E402
    LIMITE_DIMENSION_JACOBSON, auditar_jacobson)
from auditoria_fp.polinomios import PresupuestoAgotado  # noqa: E402
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo,
    escribir_artefactos, json_canonico, verificar_recibo)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402


def _matmul(A, B, p):
    d = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(d)) % p
             for j in range(d)] for i in range(d)]


def _identidad(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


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


class TestJacobsonV8(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.auditorias = {entrada["nombre"]: entrada["resultado"]
                          for entrada in construir_jacobson()}

    def test_nombres_registrados(self):
        self.assertEqual(
            NOMBRES_JACOBSON,
            {"raiz_doble_nilpotente_bn254",
             "bifurcacion_semisimple_bn254"})
        self.assertEqual(set(self.auditorias), NOMBRES_JACOBSON)

    def test_raiz_doble_dimension_y_estado(self):
        resultado = self.auditorias["raiz_doble_nilpotente_bn254"]
        self.assertEqual(resultado["dimension"], 2)
        self.assertEqual(resultado["estado"], "punto_unico_nilpotente")
        self.assertEqual(resultado["base_estandar"], [[0], [1]])
        self.assertEqual(len(resultado["matrices"]), 1)

    def test_raiz_doble_traza_dickson(self):
        resultado = self.auditorias["raiz_doble_nilpotente_bn254"]
        traza = resultado["traza_dickson"]
        self.assertEqual(traza["matriz"], [[2, 2], [2, 2]])
        self.assertEqual(traza["rango"], 1)
        self.assertEqual(traza["nulidad"], 1)
        self.assertEqual(traza["dimension_jacobson"], 1)
        self.assertFalse(traza["es_radical"])
        self.assertEqual(traza["clasificacion"], "radical_no_trivial")

    def test_raiz_doble_nucleo_nilpotente(self):
        resultado = self.auditorias["raiz_doble_nilpotente_bn254"]
        traza = resultado["traza_dickson"]
        self.assertEqual(len(traza["nucleo"]), 1)
        vector = traza["nucleo"][0]
        self.assertEqual(len(vector), 2)
        for fila in traza["matriz"]:
            self.assertEqual(
                sum(fila[c] * vector[c] for c in range(2)) % P_BN254, 0)
        radical = resultado["radical"]
        self.assertEqual(radical["dimension"], 1)
        self.assertTrue(radical["ideal_verificado"])
        self.assertTrue(radical["nilpotente"])
        self.assertEqual(radical["cota_nilpotencia"], 2)
        self.assertEqual(radical["base"][0]["indice_nilpotencia"], 2)

    def test_raiz_doble_minimo(self):
        resultado = self.auditorias["raiz_doble_nilpotente_bn254"]
        minimo = resultado["minimo_salida"]
        self.assertEqual(minimo["grado"], 2)
        self.assertEqual(minimo["q0"], [1])
        self.assertEqual(
            minimo["factorizacion"],
            [{"raiz": 1, "multiplicidad": 2}])
        self.assertTrue(minimo["factoriza"])

    def test_raiz_doble_idempotente_unico(self):
        resultado = self.auditorias["raiz_doble_nilpotente_bn254"]
        idempotentes = resultado["idempotentes"]
        self.assertEqual(len(idempotentes["componentes"]), 1)
        componente = idempotentes["componentes"][0]
        self.assertEqual(componente["rango"], 2)
        self.assertEqual(componente["clase"], "nilpotente")
        self.assertEqual(componente["factor"]["tipo"], "lineal")
        self.assertEqual(componente["factor"]["raiz"], 1)
        self.assertEqual(componente["factor"]["multiplicidad"], 2)
        self.assertTrue(idempotentes["idempotentes"])
        self.assertTrue(idempotentes["ortogonales"])
        self.assertTrue(idempotentes["suma_identidad"])

    def test_raiz_doble_proyector_es_identidad(self):
        resultado = self.auditorias["raiz_doble_nilpotente_bn254"]
        componente = resultado["idempotentes"]["componentes"][0]
        self.assertEqual(componente["matriz"], _identidad(2))
        self.assertEqual(componente["proyector"], [1])

    def test_bifurcacion_traza_y_estado(self):
        resultado = self.auditorias["bifurcacion_semisimple_bn254"]
        self.assertEqual(resultado["dimension"], 2)
        self.assertEqual(resultado["estado"], "ambiguedad_de_salida")
        traza = resultado["traza_dickson"]
        self.assertEqual(traza["rango"], 2)
        self.assertEqual(traza["dimension_jacobson"], 0)
        self.assertTrue(traza["es_radical"])
        self.assertEqual(traza["nucleo"], [])
        self.assertEqual(traza["clasificacion"], "reducido")

    def test_bifurcacion_minimo(self):
        resultado = self.auditorias["bifurcacion_semisimple_bn254"]
        minimo = resultado["minimo_salida"]
        self.assertEqual(minimo["grado"], 2)
        self.assertEqual(minimo["q0"], [1])
        self.assertEqual(
            minimo["factorizacion"],
            [{"raiz": 0, "multiplicidad": 1},
             {"raiz": 1, "multiplicidad": 1}])
        self.assertTrue(minimo["factoriza"])

    def test_bifurcacion_dos_idempotentes(self):
        resultado = self.auditorias["bifurcacion_semisimple_bn254"]
        componentes = resultado["idempotentes"]["componentes"]
        self.assertEqual(len(componentes), 2)
        self.assertEqual([c["rango"] for c in componentes], [1, 1])
        self.assertEqual([c["clase"] for c in componentes],
                         ["simple", "simple"])
        self.assertEqual([c["factor"]["raiz"] for c in componentes], [0, 1])

    def test_bifurcacion_idempotentes_ortogonales(self):
        resultado = self.auditorias["bifurcacion_semisimple_bn254"]
        idempotentes = resultado["idempotentes"]
        matrices = [c["matriz"] for c in idempotentes["componentes"]]
        for H in matrices:
            self.assertEqual(_matmul(H, H, P_BN254), H)
        self.assertEqual(_matmul(matrices[0], matrices[1], P_BN254),
                         [[0, 0], [0, 0]])
        suma = [[(matrices[0][i][j] + matrices[1][i][j]) % P_BN254
                 for j in range(2)] for i in range(2)]
        self.assertEqual(suma, _identidad(2))
        self.assertTrue(idempotentes["suma_identidad"])
        self.assertEqual(idempotentes["suma_rangos"], 2)

    def test_bifurcacion_proyectores_separan_salida(self):
        resultado = self.auditorias["bifurcacion_semisimple_bn254"]
        M = resultado["matrices"][resultado["salida"]]
        E0 = resultado["idempotentes"]["componentes"][0]["matriz"]
        E1 = resultado["idempotentes"]["componentes"][1]["matriz"]
        self.assertEqual(_matmul(M, E0, P_BN254), [[0, 0], [0, 0]])
        self.assertEqual(_matmul(M, E1, P_BN254), M)

    def test_auditoria_coincide_con_funcion_directa(self):
        directo = auditar_jacobson([{(2,): 1, (1,): P_BN254 - 2, (0,): 1}],
                                   1, P_BN254, 0)
        self.assertEqual(directo, self.auditorias["raiz_doble_nilpotente_bn254"])

    def test_rechaza_salida_invalida(self):
        with self.assertRaises(ValueError):
            auditar_jacobson([{(0,): 1}], 1, P_BN254, 1)
        with self.assertRaises(ValueError):
            auditar_jacobson([{(0,): 1}], 1, P_BN254, -1)

    def test_rechaza_k_invalido(self):
        with self.assertRaises(ValueError):
            auditar_jacobson([{(0,): 1}], 0, P_BN254, 0)

    def test_limite_de_dimension(self):
        self.assertEqual(LIMITE_DIMENSION_JACOBSON, 16)
        generadores = [{(0,): 1}]
        with self.assertRaises(PresupuestoAgotado):
            auditar_jacobson(generadores, LIMITE_DIMENSION_JACOBSON + 1,
                             P_BN254, 0)

    def test_serializacion_json(self):
        for resultado in self.auditorias.values():
            texto = json.dumps(resultado, sort_keys=True)
            self.assertEqual(json.loads(texto), resultado)
            self.assertTrue(_sin_float(resultado))


class TestEquivalenciaV8(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.auditorias = {entrada["nombre"]: entrada["resultado"]
                          for entrada in construir_equivalencia()}

    def test_nombres_registrados(self):
        self.assertEqual(
            NOMBRES_EQUIVALENCIA,
            {"mux1_aritmetico_vs_cuadratico_bn254",
             "is_zero_esquema_bn254"})
        self.assertEqual(set(self.auditorias), NOMBRES_EQUIVALENCIA)

    def test_mux_equivalentes(self):
        resultado = self.auditorias["mux1_aritmetico_vs_cuadratico_bn254"]
        equivalencia = resultado["equivalencia"]
        self.assertTrue(equivalencia["equivalentes"])
        self.assertIsNone(equivalencia["testigo_separador"])
        self.assertEqual(resultado["vars_ext"], [0, 1, 2, 3])
        self.assertEqual(resultado["sistema_1"]["internas"], [4, 5])
        self.assertEqual(resultado["sistema_2"]["internas"], [4])

    def test_mux_bases_frontera_iguales(self):
        resultado = self.auditorias["mux1_aritmetico_vs_cuadratico_bn254"]
        self.assertEqual(resultado["sistema_1"]["base_frontera"],
                         resultado["sistema_2"]["base_frontera"])

    def test_mux_inclusiones_cubren_las_bases(self):
        resultado = self.auditorias["mux1_aritmetico_vs_cuadratico_bn254"]
        equivalencia = resultado["equivalencia"]
        self.assertEqual(len(equivalencia["inclusion_1_en_2"]),
                         len(resultado["sistema_1"]["base_frontera"]))
        self.assertEqual(len(equivalencia["inclusion_2_en_1"]),
                         len(resultado["sistema_2"]["base_frontera"]))
        for campo in ("inclusion_1_en_2", "inclusion_2_en_1"):
            for registro in equivalencia[campo]:
                self.assertTrue(registro["pertenece"])
                self.assertEqual(registro["resto"], [])

    def test_mux_contiene_la_relacion_del_mux(self):
        from auditoria_fp.nullstellensatz import serializar_polinomio

        resultado = self.auditorias["mux1_aritmetico_vs_cuadratico_bn254"]
        base = resultado["sistema_1"]["base_frontera"]
        booleano = serializar_polinomio(
            {(0, 1, 0, 0): P_BN254 - 1, (0, 2, 0, 0): 1})
        relacion = serializar_polinomio(
            {(1, 0, 0, 0): 1, (0, 0, 1, 0): P_BN254 - 1,
             (0, 1, 1, 0): 1, (0, 1, 0, 1): P_BN254 - 1})
        self.assertIn(booleano, base)
        self.assertIn(relacion, base)
        self.assertEqual(resultado["sistema_1"]["base_frontera"], base)

    def test_is_zero_equivalentes(self):
        resultado = self.auditorias["is_zero_esquema_bn254"]
        equivalencia = resultado["equivalencia"]
        self.assertTrue(equivalencia["equivalentes"])
        self.assertIsNone(equivalencia["testigo_separador"])
        self.assertEqual(resultado["vars_ext"], [0, 1])

    def test_is_zero_misma_clausura(self):
        resultado = self.auditorias["is_zero_esquema_bn254"]
        self.assertEqual(resultado["sistema_1"]["base_frontera"],
                         resultado["sistema_2"]["base_frontera"])
        base = resultado["sistema_1"]["base_frontera"]
        self.assertEqual(len(base), 2)

    def test_is_zero_especializacion_difiere(self):
        resultado = self.auditorias["is_zero_esquema_bn254"]
        self.assertEqual(len(resultado["especializaciones"]), 1)
        especializacion = resultado["especializaciones"][0]
        self.assertEqual(especializacion["variable"], 0)
        self.assertEqual(especializacion["valor"], 0)
        self.assertEqual(especializacion["salida"], 1)
        self.assertTrue(especializacion["difieren"])

    def test_is_zero_vulnerable_ambiguedad(self):
        resultado = self.auditorias["is_zero_esquema_bn254"]
        especializacion = resultado["especializaciones"][0]
        vulnerable = especializacion["sistema_1"]
        self.assertEqual(vulnerable["estado"], "ambiguedad_de_salida")
        self.assertEqual(vulnerable["salidas"], [0, 1])

    def test_is_zero_blindado_maleabilidad(self):
        resultado = self.auditorias["is_zero_esquema_bn254"]
        especializacion = resultado["especializaciones"][0]
        blindado = especializacion["sistema_2"]
        self.assertEqual(blindado["estado"], "maleabilidad_benigna")
        self.assertEqual(blindado["salidas"], [1])

    def test_testigo_separador_no_equivalente(self):
        p = 101
        # out = 0 frente a out = 1 sobre F_101: no son equivalentes.
        sistema_1 = [{(1, 0): 1}]
        sistema_2 = [{(0, 0): 100, (1, 0): 1}]
        resultado = equivalencia_frontera(
            sistema_1, sistema_2, [1], [1], [0], p)
        equivalencia = resultado["equivalencia"]
        self.assertFalse(equivalencia["equivalentes"])
        testigo = equivalencia["testigo_separador"]
        self.assertIsNotNone(testigo)
        self.assertIn(testigo["origen"], (1, 2))
        self.assertNotEqual(testigo["resto"], [])

    def test_rechaza_fronteras_distintas(self):
        p = 101
        with self.assertRaises(ValueError):
            equivalencia_frontera(
                [{(0, 0): 1}], [{(0, 0): 1}], [1], [1], [1], p)

    def test_rechaza_internas_invalidas(self):
        p = 101
        with self.assertRaises(ValueError):
            equivalencia_frontera(
                [{(0, 0): 1}], [{(0, 0): 1}], [0], [0], [0], p)
        with self.assertRaises(ValueError):
            equivalencia_frontera(
                [{(0, 0): 1}], [{(0, 0): 1}], [1, 1], [1], [0], p)

    def test_limite_de_variables(self):
        self.assertEqual(LIMITE_VARIABLES_EQUIVALENCIA, 14)

    def test_serializacion_json(self):
        for resultado in self.auditorias.values():
            texto = json.dumps(resultado, sort_keys=True)
            self.assertEqual(json.loads(texto), resultado)
            self.assertTrue(_sin_float(resultado))


class TestReciboV8(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.14.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v214")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_secciones_nuevas_presentes(self):
        self.assertIn("jacobson", self.recibo)
        self.assertIn("equivalencia", self.recibo)
        self.assertEqual({e["nombre"] for e in self.recibo["jacobson"]},
                         NOMBRES_JACOBSON)
        self.assertEqual({e["nombre"] for e in self.recibo["equivalencia"]},
                         NOMBRES_EQUIVALENCIA)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_jacobson_coincide_con_construccion(self):
        declarado = {e["nombre"]: e["resultado"]
                     for e in self.recibo["jacobson"]}
        directo = {e["nombre"]: e["resultado"]
                   for e in construir_jacobson()}
        self.assertEqual(declarado, directo)

    def test_equivalencia_coincide_con_construccion(self):
        declarado = {e["nombre"]: e["resultado"]
                     for e in self.recibo["equivalencia"]}
        directo = {e["nombre"]: e["resultado"]
                   for e in construir_equivalencia()}
        self.assertEqual(declarado, directo)

    def test_construccion_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

    def test_mutacion_un_byte_se_rechaza_en_proceso(self):
        texto = json.dumps(self.recibo)
        mutado = json.loads(texto)
        mutado["sha256"] = ("0" if mutado["sha256"][0] != "0" else "1") \
            + mutado["sha256"][1:]
        self.assertTrue(verificar_recibo(mutado))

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
            self.assertEqual(len(texto), len(mutado))
            self.assertEqual(
                sum(a != b for a, b in zip(texto, mutado)), 1)
            ruta_mutada = os.path.join(temporal, "mutado.json")
            with open(ruta_mutada, "w", encoding="utf-8", newline="\n") as f:
                f.write(mutado)
            rc, salida = _ejecutar(ruta_verificador, ruta_mutada)
            self.assertEqual(rc, 1, salida)
            self.assertIn("sha256", salida)

    def test_verificador_autonomo_emite_y_acepta(self):
        with tempfile.TemporaryDirectory() as temporal:
            escribir_artefactos(temporal)
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "r", encoding="utf-8") as f:
                self.assertEqual(f.read(), TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)


if __name__ == "__main__":
    unittest.main()
