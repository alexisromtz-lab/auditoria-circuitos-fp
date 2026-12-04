import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import casos  # noqa: E402
from auditoria_fp.nullstellensatz import (  # noqa: E402
    certificado_circuito, certificado_unitario, deserializar_sistema,
    generadores_privados, serializar_sistema, verificar_identidad)
from auditoria_fp.polinomios import (  # noqa: E402
    buchberger_con_filas, multiplicar, normalizar, sumar)


def _suma_filas(filas, generadores, p):
    resultado = []
    for fila in filas:
        total = {}
        for cofactor, generador in zip(fila, generadores):
            total = sumar(total, multiplicar(cofactor, generador, p), p)
        resultado.append(total)
    return resultado


class TestFilas(unittest.TestCase):
    def test_las_filas_reconstruyen_cada_elemento(self):
        p = 101
        generadores = [{(2,): 1, (0,): 100},
                       {(1,): 1, (0,): 99},
                       {(1,): 1}]
        G, filas = buchberger_con_filas(generadores, p)
        reconstruidos = _suma_filas(filas, generadores, p)
        self.assertEqual(reconstruidos, G)

    def test_generador_nulo_conserva_indices(self):
        p = 101
        generadores = [{}, {(1,): 1}, {}, {(1,): 1, (0,): 100}]
        G, filas = buchberger_con_filas(generadores, p)
        self.assertEqual(len(filas[0]), 4)
        self.assertEqual(_suma_filas(filas, generadores, p), G)
        self.assertTrue(all(fila[0] == {} and fila[2] == {}
                            for fila in filas))

    def test_cofactores_lineales(self):
        p = 101
        generadores = [{(1,): 1}, {(1,): 1, (0,): 100}]
        G, filas = buchberger_con_filas(generadores, p)
        self.assertEqual(G, [{(0,): 1}])
        self.assertEqual(filas[0], [{(0,): 1}, {(0,): 100}])

    def test_presupuesto_se_agota(self):
        with self.assertRaises(Exception):
            buchberger_con_filas(
                [{(2,): 1, (0,): 100}, {(2,): 1, (0,): 99}], 101,
                max_pasos=0)


class TestNullstellensatz(unittest.TestCase):
    def test_identidad_lineal_verifica(self):
        p = 101
        generadores = [{(1,): 1}, {(1,): 1, (0,): 100}]
        cofactores = [{(0,): 1}, {(0,): 100}]
        self.assertTrue(verificar_identidad(generadores, cofactores, p))

    def test_identidad_falsa_no_verifica(self):
        p = 101
        generadores = [{(1,): 1}, {(1,): 1, (0,): 100}]
        self.assertFalse(verificar_identidad(generadores, [{}, {}], p))

    def test_identidad_exige_igual_longitud(self):
        with self.assertRaises(ValueError):
            verificar_identidad([{(1,): 1}], [], 101)

    def test_identidad_exige_coeficientes_reducidos(self):
        with self.assertRaises(ValueError):
            verificar_identidad([{(1,): 101}], [{(0,): 1}], 101)

    def test_identidad_exige_dimension_uniforme(self):
        with self.assertRaises(ValueError):
            verificar_identidad([{(1,): 1}], [{(0, 0): 1}], 101)

    def test_unitario_booleano(self):
        p = 101
        generadores = [{(2,): 1, (1,): 100}, {(1,): 1, (0,): 99}]
        r = certificado_unitario(generadores, p)
        self.assertEqual(r["estado"], "insatisfacible_clausura")
        self.assertTrue(r["identidad_verificada"])
        cofactores = deserializar_sistema(r["cofactores"], p)
        self.assertTrue(verificar_identidad(generadores, cofactores, p))

    def test_unitario_gcd_cuadratica(self):
        p = 101
        generadores = [{(2,): 1, (0,): 100}, {(1,): 1, (0,): 99}]
        r = certificado_unitario(generadores, p)
        self.assertEqual(r["estado"], "insatisfacible_clausura")
        self.assertEqual(r["base_reducida"], [[[[0], 1]]])

    def test_negativo_x2_menos_2(self):
        p = 101
        r = certificado_unitario([{(2,): 1, (0,): 99}], p)
        self.assertEqual(r["estado"], "sin_solucion_fp_sin_certificado")
        self.assertIsNone(r["cofactores"])
        self.assertEqual(r["soluciones_fp"], [])
        self.assertEqual(r["dimension_cociente"], 2)

    def test_satisfacible_x2_menos_1(self):
        p = 101
        r = certificado_unitario([{(2,): 1, (0,): 100}], p)
        self.assertEqual(r["estado"], "satisfacible")
        self.assertEqual(r["soluciones_fp"], [[1], [100]])

    def test_indeterminado_ideal_positivo(self):
        r = certificado_unitario([{(1, 0): 1}], 101)
        self.assertEqual(r["estado"], "indeterminado")
        self.assertIsNone(r["dimension_cociente"])

    def test_presupuesto_agotado(self):
        r = certificado_unitario(
            [{(2,): 1, (0,): 100}, {(2,): 1, (0,): 99}], 101, max_pasos=0)
        self.assertEqual(r["estado"], "presupuesto_agotado")
        self.assertIsNone(r["base_reducida"])
        self.assertIsNone(r["cofactores"])

    def test_circuito_con_publico_incompatible(self):
        circuito = casos.circuito_unsat_publico(101)
        r = certificado_circuito(circuito, [1])
        self.assertEqual(r["estado"], "insatisfacible_clausura")
        generadores = generadores_privados(circuito, [1])
        cofactores = deserializar_sistema(r["cofactores"], 101)
        self.assertTrue(verificar_identidad(generadores, cofactores, 101))

    def test_serializacion_ida_y_vuelta(self):
        generadores = [{(1,): 1}, {(1,): 1, (0,): 100}]
        datos = serializar_sistema(generadores)
        self.assertEqual(deserializar_sistema(datos, 101), generadores)


if __name__ == "__main__":
    unittest.main()
