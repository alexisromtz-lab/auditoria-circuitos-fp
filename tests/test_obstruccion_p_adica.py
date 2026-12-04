import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.hensel_mv import evaluar_sistema  # noqa: E402
from auditoria_fp.obstruccion_p_adica import (  # noqa: E402
    certificado_obstruccion, resolver_rectangular)


def _sin_float(obj):
    if isinstance(obj, bool) or isinstance(obj, int) or isinstance(obj, str):
        return True
    if isinstance(obj, float):
        return False
    if isinstance(obj, list):
        return all(_sin_float(x) for x in obj)
    if isinstance(obj, dict):
        return all(_sin_float(x) for x in obj.values())
    return obj is None


class TestObstruccionP2(unittest.TestCase):
    def test_estructura_de_la_obstruccion(self):
        p = 5
        resultado = certificado_obstruccion([{(2,): 1, (0,): -p}], p, [0])
        self.assertEqual(resultado["rango_jacobiano"], 0)
        self.assertEqual(resultado["nulidad_jacobiano"], 1)
        nivel = resultado["nivel_p2"]
        self.assertEqual(nivel["estado"], "obstruccion_lineal_p2")
        self.assertEqual(nivel["c"], [p - 1])
        self.assertEqual(nivel["testigo_dual"], [1])
        self.assertEqual(nivel["producto_dual_jacobiano"], [0])
        self.assertEqual(nivel["producto_dual_c"], p - 1)
        self.assertTrue(nivel["identidad_verificada"])
        self.assertIsNone(resultado["nivel_p3"])

    def test_obstruccion_para_todos_los_a_no_nulos(self):
        p = 5
        for a in range(1, p):
            resultado = certificado_obstruccion(
                [{(2,): 1, (0,): -p * a}], p, [0])
            self.assertEqual(resultado["nivel_p2"]["estado"],
                             "obstruccion_lineal_p2", a)

    def test_ningun_levantamiento_anula_modulo_p2(self):
        p = 5
        F = [{(2,): 1, (0,): -p}]
        for u in range(p):
            w = [u * p]
            self.assertTrue(all(valor % (p * p)
                                for valor in evaluar_sistema(F, w, p * p)))


class TestRamificacionP3(unittest.TestCase):
    def test_residuo_da_dos_ramas(self):
        p = 5
        resultado = certificado_obstruccion(
            [{(2,): 1, (0,): -p * p}], p, [0])
        nivel = resultado["nivel_p3"]
        self.assertEqual(nivel["estado"], "ramificacion")
        self.assertEqual(nivel["cantidad_ramas"], 2)
        self.assertEqual(sorted(rama["parametros"][0]
                                for rama in nivel["ramas"]), [1, 4])
        self.assertEqual(sorted(rama["w"][0]
                                for rama in nivel["ramas"]), [5, 20])

    def test_no_residuo_no_da_ramas(self):
        p = 5
        resultado = certificado_obstruccion(
            [{(2,): 1, (0,): -2 * p * p}], p, [0])
        nivel = resultado["nivel_p3"]
        self.assertEqual(nivel["estado"], "sin_ramificacion")
        self.assertEqual(nivel["cantidad_ramas"], 0)
        self.assertEqual(nivel["ramas"], [])

    def test_cero_da_una_rama(self):
        p = 5
        resultado = certificado_obstruccion([{(2,): 1}], p, [0])
        nivel = resultado["nivel_p3"]
        self.assertEqual(nivel["estado"], "ramificacion")
        self.assertEqual(nivel["cantidad_ramas"], 1)
        self.assertEqual(nivel["ramas"][0]["parametros"], [0])

    def test_polinomio_proyectado_cuadratico(self):
        p = 5
        resultado = certificado_obstruccion(
            [{(2,): 1, (0,): -p * p}], p, [0])
        nivel = resultado["nivel_p3"]
        polinomio = nivel["polinomio_proyectado"]
        self.assertEqual(polinomio["coeficientes"], [4, 0, 1])
        self.assertEqual(polinomio["grado"], 2)
        self.assertEqual(polinomio["raices"], [1, 4])
        self.assertEqual(nivel["clasificacion"], "cuadratica")
        self.assertEqual(nivel["discriminante_mod_p"], 4)

    def test_ramas_verifican_la_congruencia(self):
        p = 5
        casos = [
            ([{(2,): 1, (0,): -p * p}], [0]),
            ([{(2, 0): 1}, {(0, 1): 1, (1, 0): -1}], [0, 0]),
        ]
        modulo = p ** 3
        for F, base in casos:
            resultado = certificado_obstruccion(F, p, base)
            self.assertEqual(resultado["nivel_p3"]["estado"], "ramificacion")
            for rama in resultado["nivel_p3"]["ramas"]:
                w = rama["w"]
                esperado = [
                    (base[j] + p * rama["u"][j] + p * p * rama["v"][j])
                    % modulo for j in range(len(base))]
                self.assertEqual(w, esperado)
                self.assertTrue(all(valor % modulo == 0
                                    for valor in evaluar_sistema(F, w, modulo)))

    def test_levantamiento_con_correccion_v_no_nula(self):
        p = 5
        F = [{(2, 0): 1, (0, 0): -p * p},
             {(0, 1): 1, (0, 0): -p * p}]
        resultado = certificado_obstruccion(F, p, [0, 0])
        nivel = resultado["nivel_p3"]
        self.assertEqual(nivel["estado"], "ramificacion")
        self.assertEqual(nivel["cantidad_ramas"], 2)
        for rama in nivel["ramas"]:
            self.assertEqual(rama["v"][1] % p, 1)
            self.assertEqual(rama["w"][1], p * p)
            self.assertTrue(all(valor % (p ** 3) == 0
                                for valor in evaluar_sistema(
                                    F, rama["w"], p ** 3)))

    def test_jacobiano_invertible_da_una_rama(self):
        p = 5
        resultado = certificado_obstruccion(
            [{(1,): 1, (0,): -1}], p, [1])
        self.assertEqual(resultado["rango_jacobiano"], 1)
        self.assertEqual(resultado["nulidad_jacobiano"], 0)
        self.assertEqual(resultado["nivel_p2"]["estado"], "compatible_p2")
        nivel = resultado["nivel_p3"]
        self.assertEqual(nivel["estado"], "ramificacion")
        self.assertEqual(nivel["cantidad_ramas"], 1)
        self.assertEqual(nivel["ramas"][0]["w"], [1])
        self.assertEqual(nivel["clasificacion"], "trivial")

    def test_presupuesto_agotado(self):
        p = 5
        F = [{(2, 0): 1, (0, 0): -p * p},
             {(0, 2): 1, (0, 0): -p * p}]
        resultado = certificado_obstruccion(F, p, [0, 0], max_ramas=10)
        nivel = resultado["nivel_p3"]
        self.assertEqual(nivel["estado"], "presupuesto_agotado")
        self.assertEqual(nivel["dimension_libre"], 2)
        self.assertEqual(nivel["max_ramas"], 10)
        self.assertFalse(nivel["verificado"])
        self.assertNotIn("ramas", nivel)

    def test_cuspide_tiene_una_rama(self):
        p = 5
        F = [{(2, 0): 1}, {(0, 1): 1, (1, 0): -1}]
        resultado = certificado_obstruccion(F, p, [0, 0])
        nivel = resultado["nivel_p3"]
        self.assertEqual(nivel["estado"], "ramificacion")
        self.assertEqual(nivel["cantidad_ramas"], 1)
        self.assertEqual(nivel["ramas"][0]["parametros"], [0])
        self.assertEqual(nivel["polinomio_proyectado"]["coeficientes"],
                         [0, 0, 1])
        self.assertEqual(nivel["polinomio_proyectado"]["raices"], [0])
        self.assertEqual(nivel["discriminante_mod_p"], 0)


class TestValidacion(unittest.TestCase):
    def test_rechaza_primo_invalido(self):
        with self.assertRaises(ValueError):
            certificado_obstruccion([{(2,): 1}], 4, [0])

    def test_rechaza_sistema_vacio(self):
        with self.assertRaises(ValueError):
            certificado_obstruccion([], 5, [0])

    def test_rechaza_base_vacia(self):
        with self.assertRaises(ValueError):
            certificado_obstruccion([{(2,): 1}], 5, [])

    def test_rechaza_base_que_no_anula(self):
        with self.assertRaises(ValueError):
            certificado_obstruccion([{(2,): 1, (0,): -25}], 5, [1])

    def test_rechaza_base_no_entera(self):
        with self.assertRaises(ValueError):
            certificado_obstruccion([{(2,): 1}], 5, [0.0])

    def test_rechaza_coeficiente_no_entero(self):
        with self.assertRaises(ValueError):
            certificado_obstruccion([{(2,): 1.0}], 5, [0])

    def test_rechaza_presupuesto_invalido(self):
        with self.assertRaises(ValueError):
            certificado_obstruccion([{(2,): 1}], 5, [0], max_ramas=0)

    def test_resolver_rectangular_compatible_e_incompatible(self):
        A = [[1, 0], [0, 0]]
        self.assertIsNone(resolver_rectangular(A, [1, 1], 7))
        particular, nucleo = resolver_rectangular(A, [1, 0], 7)
        self.assertEqual(particular, [1, 0])
        self.assertEqual(nucleo, [[0, 1]])


class TestDeterminismo(unittest.TestCase):
    def test_sin_float_y_repetible(self):
        p = 5
        F = [{(2,): 1, (0,): -p * p}]
        uno = certificado_obstruccion(F, p, [0])
        dos = certificado_obstruccion(F, p, [0])
        self.assertEqual(uno, dos)
        self.assertTrue(_sin_float(uno))


if __name__ == "__main__":
    unittest.main()
