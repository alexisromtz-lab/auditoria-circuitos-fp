import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.casos import (circuito_blindado, circuito_cuadratico,  # noqa: E402
                                circuito_vulnerable)
from auditoria_fp.colisiones import decidir  # noqa: E402
from auditoria_fp.r1cs import es_valido, publico  # noqa: E402


class TestColisiones(unittest.TestCase):
    def test_vulnerable_exhibe_colision(self):
        circuito = circuito_vulnerable()
        decision = decidir(circuito)
        self.assertEqual(decision["nivel"], "colision")
        self.assertEqual(decision["metodo"], "lineal")
        testigo = decision["testigo_colision"]
        self.assertTrue(es_valido(circuito, testigo))
        self.assertEqual(publico(circuito, testigo),
                         publico(circuito, circuito["witness"]))
        self.assertNotEqual(testigo, circuito["witness"])

    def test_blindado_certifica_unicidad_en_el_dominio(self):
        circuito = circuito_blindado()
        decision = decidir(circuito, {2: [0, 1], 3: [0, 1]})
        self.assertEqual(decision["nivel"], "unico_global")
        self.assertEqual(decision["metodo"], "dominio_finito")
        self.assertEqual(decision["soluciones"], 1)
        self.assertEqual(decision["cardinalidad_dominio"], 4)
        self.assertEqual(decision["dimension_tangente"], 0)

    def test_cuadratico_enumera_todas_las_aperturas(self):
        circuito = circuito_cuadratico()
        decision = decidir(circuito, {2: list(range(101)),
                                      3: list(range(101))})
        self.assertEqual(decision["nivel"], "colision")
        self.assertEqual(decision["metodo"], "dominio_finito")
        self.assertEqual(decision["soluciones"], 100)
        self.assertTrue(es_valido(circuito, decision["testigo_colision"]))

    def test_cuadratico_sin_dominio_no_declara_unicidad(self):
        circuito = circuito_cuadratico()
        decision = decidir(circuito)
        self.assertEqual(decision["nivel"], "no_decidido")
        self.assertEqual(decision["metodo"], "jacobiano")
        self.assertEqual(decision["dimension_tangente"], 1)
        self.assertNotIn("testigo_colision", decision)

    def test_circuito_sin_restricciones_es_colision(self):
        circuito = {
            "p": 101,
            "n_vars": 2,
            "n_pub": 1,
            "restricciones": [],
            "witness": [1, 0],
        }
        decision = decidir(circuito)
        self.assertEqual(decision["nivel"], "colision")
        self.assertEqual(decision["metodo"], "lineal")
        self.assertTrue(es_valido(circuito, decision["testigo_colision"]))
        self.assertEqual(publico(circuito, decision["testigo_colision"]), [1])

    def test_testigo_invalido_es_rechazado(self):
        circuito = circuito_vulnerable()
        circuito = dict(circuito)
        circuito["witness"] = [1, 1, 0, 0]
        with self.assertRaises(ValueError):
            decidir(circuito)


if __name__ == "__main__":
    unittest.main()
