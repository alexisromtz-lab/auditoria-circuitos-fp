import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.casos import (circuito_blindado, circuito_cuadratico,  # noqa: E402
                                circuito_vulnerable)
from auditoria_fp.r1cs import (dimension_tangente, es_valido, evaluar,  # noqa: E402
                               jacobiano_privado, publico, rango_jacobiano,
                               validar_circuito)


class TestR1CS(unittest.TestCase):
    def test_los_tres_circuitos_son_validos(self):
        for circuito in (circuito_vulnerable(), circuito_blindado(),
                         circuito_cuadratico()):
            self.assertTrue(validar_circuito(circuito))
            self.assertTrue(es_valido(circuito, circuito["witness"]))
            self.assertEqual(circuito["witness"][0] % circuito["p"], 1)

    def test_evaluacion(self):
        circuito = circuito_vulnerable()
        self.assertEqual(evaluar(circuito, circuito["witness"]), [0])
        self.assertNotEqual(evaluar(circuito, [1, 1, 0, 0]), [0])

    def test_rango_tangente(self):
        vulnerable = circuito_vulnerable()
        blindado = circuito_blindado()
        cuadratico = circuito_cuadratico()
        self.assertEqual(rango_jacobiano(vulnerable, vulnerable["witness"]), 1)
        self.assertEqual(dimension_tangente(vulnerable, vulnerable["witness"]),
                         (1, 1))
        self.assertEqual(rango_jacobiano(blindado, blindado["witness"]), 2)
        self.assertEqual(dimension_tangente(blindado, blindado["witness"]),
                         (2, 0))
        self.assertEqual(rango_jacobiano(cuadratico, cuadratico["witness"]), 1)
        self.assertEqual(dimension_tangente(cuadratico, cuadratico["witness"]),
                         (1, 1))

    def test_jacobiano_privado_tiene_dos_columnas(self):
        circuito = circuito_vulnerable()
        J = jacobiano_privado(circuito, circuito["witness"])
        self.assertEqual(len(J), 1)
        self.assertEqual(len(J[0]), 2)

    def test_vector_publico(self):
        circuito = circuito_vulnerable()
        self.assertEqual(publico(circuito, circuito["witness"]), [1, 1])


if __name__ == "__main__":
    unittest.main()
