import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import hensel_mv as H  # noqa: E402

P = 101
UNICO = [{(2, 0): 1, (1, 0): 3, (0, 0): 31},
         {(0, 1): 1, (1, 0): -1}]
SINGULAR = [{(2, 0): 1},
            {(0, 1): 1, (1, 0): -1}]


class TestHenselMultivariado(unittest.TestCase):
    def test_evaluar_polinomio(self):
        self.assertEqual(
            H.evaluar_polinomio({(2, 0): 1, (1, 0): 3, (0, 0): 31},
                                [7], P), 0)
        self.assertEqual(
            H.evaluar_polinomio({(1, 1): 1, (0, 0): 100}, [2, 3], P), 5)

    def test_derivada_parcial(self):
        f = {(2, 0): 1, (1, 1): 3, (0, 2): 5}
        self.assertEqual(H.derivada_parcial(f, 0), {(1, 0): 2, (0, 1): 3})
        self.assertEqual(H.derivada_parcial(f, 1), {(1, 0): 3, (0, 1): 10})

    def test_jacobiano_y_determinante(self):
        J = H.jacobiano_sistema(UNICO, [7, 7], P)
        self.assertEqual(J, [[17, 0], [100, 1]])
        self.assertEqual(H.determinante_mod(J, P), 17)
        self.assertEqual(
            H.determinante_mod([[0, 0], [100, 1]], P), 0)

    def test_resolver_cuadrado(self):
        J = [[17, 0], [100, 1]]
        solucion = H.resolver_cuadrado(J, [1, 2], P)
        self.assertIsNotNone(solucion)
        for fila, valor in zip(J, [1, 2]):
            self.assertEqual(
                sum(a * b for a, b in zip(fila, solucion)) % P, valor)
        self.assertIsNone(
            H.resolver_cuadrado([[0, 0], [0, 1]], [1, 0], P))

    def test_levantar_sistema_simple(self):
        lev = H.levantar_sistema(UNICO, P, 2, [7, 7])
        self.assertEqual(lev, [9602, 9602])
        self.assertTrue(all(v % (P * P) == 0
                            for v in H.evaluar_sistema(UNICO, lev, P * P)))

    def test_certificado_unico(self):
        r = H.certificado_hensel_mv(UNICO, P, 2, [7, 7])
        self.assertEqual(r["tipo"], "unico")
        self.assertTrue(r["unico"])
        self.assertTrue(r["verificado"])
        self.assertEqual(r["det_mod_p"], 17)
        self.assertEqual(r["levantamiento"], [9602, 9602])
        self.assertEqual(r["modulo"], P * P)

    def test_certificado_singular(self):
        r = H.certificado_hensel_mv(SINGULAR, P, 2, [0, 0])
        self.assertEqual(r["tipo"], "singular")
        self.assertTrue(r["singular"])
        self.assertEqual(r["det_mod_p"], 0)
        self.assertNotIn("levantamiento", r)

    def test_levantar_rechaza_jacobiano_singular(self):
        with self.assertRaises(ValueError):
            H.levantar_sistema(SINGULAR, P, 2, [0, 0])

    def test_testigos_fantasma_de_la_cuspide(self):
        r = H.testigos_fantasma_cuspide(P, 2)
        self.assertEqual(r["cantidad"], P)
        self.assertTrue(r["verificado"])
        self.assertEqual(r["solucion_unica_mod_p"], [[0, 0]])
        self.assertEqual(r["testigos"][0], [0, 0])
        self.assertEqual(r["testigos"][1], [P, P])
        self.assertEqual(r["testigos"][-1], [P * P - P, P * P - P])
        self.assertTrue(all((x * x) % (P * P) == 0 and y == x
                            for x, y in r["testigos"]))

    def test_testigos_fantasma_solo_para_e_dos(self):
        with self.assertRaises(ValueError):
            H.testigos_fantasma_cuspide(P, 3)

    def test_levantamiento_de_modulo_uno_es_la_base_reducida(self):
        self.assertEqual(H.levantar_sistema(UNICO, P, 1, [7, 7]),
                         [7 % P, 7 % P])


if __name__ == "__main__":
    unittest.main()
