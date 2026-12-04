import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.aritmetica import (es_primo, inv_mod, producto_punto,  # noqa: E402
                                     rango, resolver, rref)


class TestAritmetica(unittest.TestCase):
    def test_inverso_modular(self):
        p = 101
        for a in range(1, p):
            self.assertEqual((a * inv_mod(a, p)) % p, 1)

    def test_cero_no_invertible(self):
        with self.assertRaises(ValueError):
            inv_mod(0, 101)

    def test_primalidad_exacta(self):
        for n in (2, 3, 5, 101, 1009):
            self.assertTrue(es_primo(n))
        for n in (0, 1, 4, 9, 100, 10201):
            self.assertFalse(es_primo(n))

    def test_rref_y_rango(self):
        A = [[1, 2, 3],
             [2, 4, 6],
             [0, 1, 1]]
        R, pivotes = rref(A, 101)
        self.assertEqual(pivotes, [0, 1])
        self.assertEqual(rango(A, 101), 2)
        self.assertEqual(rango([[0, 0], [0, 0]], 101), 0)

    def test_resolver_particular_y_nucleo(self):
        p = 101
        A = [[1, 2, 3],
             [0, 1, 4]]
        b = [7, 9]
        solucion = resolver(A, b, p)
        self.assertIsNotNone(solucion)
        x, base, _ = solucion
        self.assertEqual([producto_punto(fila, x, p) for fila in A],
                         [7, 9])
        self.assertEqual(len(base), 1)
        for v in base:
            self.assertEqual([producto_punto(fila, v, p) for fila in A],
                             [0, 0])

    def test_sistema_incompatible(self):
        self.assertIsNone(resolver([[1, 0], [0, 0]], [0, 1], 101))


if __name__ == "__main__":
    unittest.main()
