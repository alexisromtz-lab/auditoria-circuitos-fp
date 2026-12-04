import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.implicacion import (  # noqa: E402
    certificado_membresia, evaluar, verificar_combinacion)
from auditoria_fp.nullstellensatz import (  # noqa: E402
    deserializar_polinomio, deserializar_sistema)
from auditoria_fp.polinomios import (  # noqa: E402
    constante, multiplicar, restar, sumar, variable)

P = 101


def _generadores_cuspide(p=P):
    """``I = (x^2, y - x)`` sobre ``F_p``."""
    return [{(2, 0): 1}, {(0, 1): 1, (1, 0): p - 1}]


def _elevar(f):
    return {monomio + (0,): coef for monomio, coef in f.items()}


def _verificar_rabinowitsch(resultado, generadores, objetivo, p, k):
    """Reconstruye ``1 = sum h_i f_i + h_t (1 - t g)`` de forma independiente."""
    cofactores = deserializar_sistema(resultado["cofactores"], p)
    cofactor_rab = deserializar_polinomio(
        resultado["cofactor_rabinowitsch"], p)
    n = k + 1
    elevados = [_elevar(f) for f in generadores]
    g = _elevar(objetivo)
    t = variable(k, n)
    rabinowitsch = restar(
        constante(1, n, p), multiplicar(t, g, p), p)
    total = {}
    for f, h in zip(elevados, cofactores):
        total = sumar(total, multiplicar(f, h, p), p)
    total = sumar(total, multiplicar(rabinowitsch, cofactor_rab, p), p)
    return total == constante(1, n, p)


class TestEvaluacion(unittest.TestCase):
    def test_evaluar_reduce_modulo_p(self):
        self.assertEqual(evaluar({(1,): 1, (0,): 2}, [3], 5), 0)
        self.assertEqual(evaluar({(2,): 1}, [2], 5), 4)
        self.assertEqual(evaluar({(1, 1): 3}, [2, 4], 7), 3)

    def test_evaluar_polinomio_nulo(self):
        self.assertEqual(evaluar({}, [1, 2], 7), 0)


class TestCombinacion(unittest.TestCase):
    def test_reconstruye_combinacion_valida(self):
        generadores = [{(1,): 1}, {(0,): 1}]
        cofactores = [{}, {(0,): 5}]
        objetivo = {(0,): 5}
        self.assertTrue(verificar_combinacion(
            generadores, cofactores, objetivo, 7))

    def test_detecta_combinacion_incorrecta(self):
        generadores = [{(1,): 1}]
        cofactores = [{(0,): 2}]
        self.assertFalse(verificar_combinacion(
            generadores, cofactores, {(0,): 3}, 7))

    def test_rechaza_campo_no_primo(self):
        with self.assertRaises(ValueError):
            verificar_combinacion(
                [{(1,): 1}], [{(0,): 1}], {(1,): 1}, 100)

    def test_rechaza_coeficientes_fuera_de_rango(self):
        with self.assertRaises(ValueError):
            verificar_combinacion(
                [{(1,): 1}], [{(0,): 8}], {(1,): 1}, 7)

    def test_rechaza_longitudes_distintas(self):
        with self.assertRaises(ValueError):
            verificar_combinacion(
                [{(1,): 1}], [], {(1,): 1}, 7)


class TestMembresia(unittest.TestCase):
    def test_objetivo_en_el_ideal(self):
        resultado = certificado_membresia(
            _generadores_cuspide(), {(2, 0): 1}, P)
        self.assertEqual(resultado["estado"], "implicado_ideal")
        self.assertEqual(resultado["tipo_certificado"], "ideal")
        self.assertTrue(resultado["identidad_verificada"])
        self.assertIsNone(resultado["testigo"])
        generadores = _generadores_cuspide()
        cofactores = deserializar_sistema(resultado["cofactores"], P)
        total = {}
        for f, h in zip(generadores, cofactores):
            total = sumar(total, multiplicar(f, h, P), P)
        self.assertEqual(total, {(2, 0): 1})

    def test_objetivo_solo_en_el_radical(self):
        resultado = certificado_membresia(
            _generadores_cuspide(), {(1, 0): 1}, P)
        self.assertEqual(resultado["estado"], "implicado_radical")
        self.assertEqual(resultado["tipo_certificado"], "rabinowitsch")
        self.assertEqual(resultado["dimension"], 2)
        self.assertEqual(resultado["dimension_extension"], 3)
        self.assertTrue(resultado["identidad_verificada"])
        self.assertTrue(_verificar_rabinowitsch(
            resultado, _generadores_cuspide(), {(1, 0): 1}, P, 2))

    def test_objetivo_nulo_es_del_ideal(self):
        resultado = certificado_membresia(
            _generadores_cuspide(), {}, P)
        self.assertEqual(resultado["estado"], "implicado_ideal")
        self.assertTrue(resultado["identidad_verificada"])

    def test_ideal_unitario_implica_uno(self):
        generadores = [{(1,): 1}, {(1,): 1, (0,): P - 1}]
        resultado = certificado_membresia(generadores, {(0,): 1}, P)
        self.assertEqual(resultado["estado"], "implicado_ideal")
        cofactores = deserializar_sistema(resultado["cofactores"], P)
        total = {}
        for f, h in zip(generadores, cofactores):
            total = sumar(total, multiplicar(f, h, P), P)
        self.assertEqual(total, {(0,): 1})

    def test_no_implicado_exhibe_punto(self):
        objetivo = {(1, 0): 1, (0, 0): P - 1}
        resultado = certificado_membresia(
            _generadores_cuspide(), objetivo, P)
        self.assertEqual(resultado["estado"], "no_implicado")
        self.assertEqual(resultado["tipo_certificado"], "evaluacion")
        testigo = resultado["testigo"]
        self.assertEqual(testigo, [0, 0])
        self.assertTrue(all(
            evaluar(f, testigo, P) == 0 for f in _generadores_cuspide()))
        self.assertEqual(evaluar(objetivo, testigo, P),
                         resultado["valor_objetivo"])
        self.assertNotEqual(resultado["valor_objetivo"], 0)
        self.assertIsNone(resultado["cofactores"])

    def test_normaliza_coeficientes_negativos(self):
        generadores = [{(1,): 1, (0,): P - 1}]
        objetivo = {(1,): -1, (0,): 1}
        resultado = certificado_membresia(generadores, objetivo, P)
        self.assertEqual(resultado["estado"], "implicado_ideal")
        self.assertTrue(resultado["identidad_verificada"])

    def test_no_decidido_cuando_no_hay_punto_en_fp(self):
        # I = (x^2 - 2) no tiene raices en F_101 y x no esta en su radical:
        # no hay certificado ni contraejemplo en F_101.
        resultado = certificado_membresia(
            [{(2,): 1, (0,): P - 2}], {(1,): 1}, P)
        self.assertEqual(resultado["estado"], "no_decidido")
        self.assertIsNone(resultado["cofactores"])
        self.assertIsNone(resultado["testigo"])

    def test_presupuesto_agotado_no_concluye(self):
        resultado = certificado_membresia(
            _generadores_cuspide(), {(1, 0): 1}, P, max_pasos=0)
        self.assertEqual(resultado["estado"], "presupuesto_agotado")
        self.assertIsNone(resultado["cofactores"])
        self.assertIsNone(resultado["base_reducida"])
        self.assertIsNone(resultado["identidad_verificada"])

    def test_resultado_determinista_y_sin_float(self):
        uno = certificado_membresia(
            _generadores_cuspide(), {(1, 0): 1}, P)
        dos = certificado_membresia(
            _generadores_cuspide(), {(1, 0): 1}, P)
        self.assertEqual(uno, dos)

        def sin_float(obj):
            if isinstance(obj, bool) or isinstance(obj, int) or isinstance(obj, str):
                return True
            if isinstance(obj, float):
                return False
            if isinstance(obj, list):
                return all(sin_float(x) for x in obj)
            if isinstance(obj, dict):
                return all(sin_float(x) for x in obj.values())
            return obj is None

        self.assertTrue(sin_float(uno))


if __name__ == "__main__":
    unittest.main()
