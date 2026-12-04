import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.polinomios import (PresupuestoAgotado, buchberger,  # noqa: E402
                                    cociente_monomios, constante,
                                    desde_univariada, dimension_cociente,
                                    dividir, divisible, es_groebner,
                                    es_reducida, escala, gcd_con_xp_x,
                                    gcd_univariado, monico, multiplicar,
                                    normalizar, raices_fp, raiz_cuadrada_mod,
                                    restar, s_polinomio, solucion_maximal,
                                    sumar, termino_principal, univariada,
                                    variable)


class TestPolinomios(unittest.TestCase):
    def test_normalizar_descarta_coeficientes_nulos(self):
        self.assertEqual(normalizar({(1, 0): 5, (0, 1): 101}, 101),
                         {(1, 0): 5})
        self.assertEqual(normalizar({}, 101), {})
        self.assertEqual(normalizar({(0, 0): -1}, 101), {(0, 0): 100})

    def test_constante_y_variable(self):
        self.assertEqual(constante(0, 2, 101), {})
        self.assertEqual(constante(5, 2, 101), {(0, 0): 5})
        self.assertEqual(variable(0, 2), {(1, 0): 1})
        self.assertEqual(variable(1, 2), {(0, 1): 1})

    def test_suma_resta_escala(self):
        f = {(1, 0): 2}
        g = {(1, 0): 99, (0, 1): 3}
        self.assertEqual(sumar(f, g, 101), {(0, 1): 3})
        self.assertEqual(restar(f, g, 101), {(1, 0): 4, (0, 1): 98})
        self.assertEqual(escala(f, 0, 101), {})
        self.assertEqual(escala(f, 2, 101), {(1, 0): 4})

    def test_multiplicar_y_termino_principal(self):
        f = {(1, 0): 1, (0, 0): 1}
        g = {(1, 0): 1, (0, 0): 100}
        h = multiplicar(f, g, 101)
        self.assertEqual(h, {(2, 0): 1, (0, 0): 100})
        self.assertEqual(termino_principal(h), ((2, 0), 1))
        self.assertEqual(monico({(2, 0): 3}, 101), {(2, 0): 1})
        self.assertEqual(multiplicar(f, {}, 101), {})

    def test_divisibilidad_y_cociente_de_monomios(self):
        self.assertTrue(divisible((2, 1), (1, 0)))
        self.assertFalse(divisible((1, 0), (0, 1)))
        self.assertEqual(cociente_monomios((2, 1), (1, 0)), (1, 1))

    def test_division_exacta(self):
        f = {(2, 0): 1, (0, 0): 100}
        cocientes, resto = dividir(f, [{(1, 0): 1, (0, 0): 100}], 101)
        self.assertEqual(resto, {})
        self.assertEqual(cocientes[0], {(1, 0): 1, (0, 0): 1})

    def test_division_con_resto(self):
        f = {(2, 0): 1, (0, 0): 1}
        cocientes, resto = dividir(f, [{(1, 0): 1, (0, 0): 100}], 101)
        self.assertEqual(cocientes[0], {(1, 0): 1, (0, 0): 1})
        self.assertEqual(resto, {(0, 0): 2})

    def test_s_polinomio_de_multiplos_es_cero(self):
        self.assertEqual(
            s_polinomio({(2, 0): 1}, {(1, 1): 1}, 101), {})

    def test_buchberger_booleano_reduce_la_base(self):
        generadores = [
            {(1, 0): 1, (0, 1): 2, (0, 0): 100},
            {(2, 0): 1, (1, 0): 100},
            {(0, 2): 1, (0, 1): 100},
        ]
        G = buchberger(generadores, 101)
        self.assertEqual(G, [{(0, 1): 1}, {(1, 0): 1, (0, 0): 100}])

    def test_buchberger_es_groebner_y_reducida(self):
        generadores = [
            {(1, 0): 1, (0, 1): 2, (0, 0): 100},
            {(2, 0): 1, (1, 0): 100},
            {(0, 2): 1, (0, 1): 100},
        ]
        G = buchberger(generadores, 101)
        self.assertTrue(es_groebner(G, 101))
        self.assertTrue(es_reducida(G, 101))

    def test_presupuesto_de_buchberger(self):
        with self.assertRaises(PresupuestoAgotado):
            buchberger([{(1, 0): 1, (0, 1): 1},
                        {(2, 0): 1, (0, 0): 100}], 101, max_pasos=0)

    def test_solucion_maximal(self):
        G = [{(0, 1): 1}, {(1, 0): 1, (0, 0): 100}]
        self.assertEqual(solucion_maximal(G, 2, 101), [1, 0])
        self.assertIsNone(solucion_maximal(G, 3, 101))
        self.assertIsNone(solucion_maximal([{(2, 0): 1}], 1, 101))

    def test_dimension_del_cociente(self):
        G = [{(2, 0): 1}, {(0, 2): 1}]
        self.assertEqual(dimension_cociente(G, 2, 101), 4)
        self.assertIsNone(dimension_cociente([], 2, 101))
        self.assertIsNone(dimension_cociente([{(1, 0): 1}], 2, 101))

    def test_univariada_ida_y_vuelta(self):
        f = desde_univariada([6, 99, 98, 1], 1, 2, 101)
        self.assertEqual(univariada(f, 1, 2), [6, 99, 98, 1])
        self.assertIsNone(univariada({(1, 1): 1}, 1, 2))

    def test_gcd_univariado(self):
        self.assertEqual(gcd_univariado([100, 0, 1], [100, 1], 101),
                         [100, 1])
        self.assertEqual(gcd_univariado([1, 0, 1], [100, 1], 101), [1])

    def test_gcd_con_xp_x_extrae_solo_raices_en_fp(self):
        self.assertEqual(gcd_con_xp_x([6, 99, 98, 1], 101), [98, 1])
        self.assertEqual(gcd_con_xp_x([100, 0, 1], 101), [100, 0, 1])
        self.assertEqual(gcd_con_xp_x([99, 0, 1], 101), [1])

    def test_raices_fp_sin_multiplicidad(self):
        self.assertEqual(raices_fp([9, 95, 1], 101), [3])
        self.assertEqual(raices_fp([100, 0, 1], 101), [1, 100])
        self.assertEqual(raices_fp([99, 0, 1], 101), [])
        self.assertEqual(raices_fp([0], 101), [])

    def test_raiz_cuadrada_modular(self):
        for a in (1, 4, 9, 100):
            r = raiz_cuadrada_mod(a, 101)
            self.assertEqual((r * r) % 101, a)
        self.assertIsNone(raiz_cuadrada_mod(2, 101))
        self.assertEqual(raiz_cuadrada_mod(0, 101), 0)


if __name__ == "__main__":
    unittest.main()
