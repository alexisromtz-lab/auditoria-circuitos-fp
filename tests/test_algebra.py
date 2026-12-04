import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import algebra, casos  # noqa: E402
from auditoria_fp.polinomios import buchberger  # noqa: E402
from auditoria_fp.r1cs import publico  # noqa: E402


class TestAlgebra(unittest.TestCase):
    def test_unico_blindado_p_pequeno(self):
        circuito = casos.circuito_blindado(101)
        r = algebra.certificado_unico(circuito, circuito["witness"], [2, 3])
        self.assertEqual(r["nivel"], "unico_algebraico")
        self.assertEqual(r["solucion_unica"], [1, 0])
        self.assertEqual(r["dimension_tangente"], 0)
        self.assertEqual(r["dimension_algebraica"], 1)
        self.assertTrue(r["certificado"]["ideal_maximal"])

    def test_unico_blindado_p_grande(self):
        circuito = casos.circuito_blindado(casos.P_GRANDE)
        r = algebra.certificado_unico(circuito, circuito["witness"], [2, 3])
        self.assertEqual(r["nivel"], "unico_algebraico")
        self.assertEqual(r["solucion_unica"], [1, 0])
        self.assertEqual(r["alcance"], "todo_F_p_k_sin_enumerar")

    def test_unico_rechaza_circuito_vulnerable(self):
        circuito = casos.circuito_vulnerable(101)
        self.assertIsNone(
            algebra.certificado_unico(circuito, circuito["witness"], [2, 3]))

    def test_unico_rechaza_publico_sin_solucion(self):
        circuito = casos.circuito_blindado(101)
        self.assertIsNone(
            algebra.certificado_unico(circuito, [1, 1, 0, 1], [2, 3]))

    def test_ideal_nulo_exhibe_colision(self):
        circuito = casos.circuito_is_zero_vulnerable(101)
        r = algebra.certificado_ideal_nulo(circuito, circuito["witness"])
        self.assertEqual(r["nivel"], "colision")
        self.assertEqual(r["testigo_base"], [1, 0, 0])
        self.assertEqual(r["testigo_colision"], [1, 0, 1])
        self.assertEqual(r["variables_libres"], [2])

    def test_ideal_nulo_rechaza_restricciones_no_nulas(self):
        circuito = casos.circuito_is_zero_blindado(101, 0)
        self.assertIsNone(
            algebra.certificado_ideal_nulo(circuito, circuito["witness"]))

    def test_is_zero_blindado_con_entrada_cero(self):
        circuito = casos.circuito_is_zero_blindado(casos.P_GRANDE, 0)
        r = algebra.certificado_unico(circuito, circuito["witness"], [2, 3])
        self.assertEqual(r["nivel"], "unico_algebraico")
        self.assertEqual(r["solucion_unica"], [1, 0])

    def test_is_zero_blindado_con_entrada_no_cero(self):
        p = casos.P_GRANDE
        circuito = casos.circuito_is_zero_blindado(p, 5)
        r = algebra.certificado_unico(circuito, circuito["witness"], [2, 3])
        self.assertEqual(r["nivel"], "unico_algebraico")
        self.assertEqual(r["solucion_unica"], [0, pow(5, p - 2, p)])

    def test_aritmetico_una_raiz_en_fp_y_tres_algebraicas(self):
        circuito = casos.circuito_aritmetico(101)
        r = algebra.certificado_aritmetico(
            circuito, circuito["witness"], [3, 2, 1])
        self.assertEqual(r["nivel"], "unico_aritmetico_fp")
        self.assertEqual(r["eliminante"], [6, 99, 98, 1])
        self.assertEqual(r["gcd_con_xp_x"], [98, 1])
        self.assertEqual(r["raiz_fp"], 3)
        self.assertEqual(r["solucion_fp"], [27, 9, 3])
        self.assertEqual(r["dimension_algebraica"], 3)
        self.assertEqual(r["soluciones_fp"], 1)

    def test_colision_curva_conica(self):
        circuito = casos.circuito_conica_rotacion(101)
        r = algebra.certificado_colision_curva(
            circuito, circuito["witness"], [1, 2, 3, 4], 0, 0, 1)
        self.assertEqual(r["nivel"], "colision")
        self.assertEqual(r["testigo_base"], [1, 1, 0, 1, 0])
        self.assertEqual(r["testigo_colision"], [1, 0, 1, 0, 1])
        self.assertEqual(r["raices_fp"], [1, 100])
        self.assertEqual(r["polinomio_eliminante"], [100, 0, 1])
        self.assertEqual(r["corte"],
                         {"variable": 1, "posicion": 0, "valor": 0})
        tangente = r["direcciones_tangentes_probadas"][0]
        self.assertEqual(tangente["direccion"], [0, 0, 1, 0, 0])
        self.assertEqual(tangente["segundo_orden"], 1)

    def test_colision_curva_corte_sin_colision(self):
        circuito = casos.circuito_conica_rotacion(101)
        self.assertIsNone(algebra.certificado_colision_curva(
            circuito, circuito["witness"], [1, 2, 3, 4], 0, 1, 1))

    def test_generadores_reducen_a_cero_en_la_base(self):
        circuito = casos.circuito_conica_rotacion(101)
        orden = [1, 2, 3, 4]
        fijo = publico(circuito, circuito["witness"])
        G = buchberger(
            algebra._construir_generadores(circuito, fijo, orden), 101)
        self.assertTrue(
            algebra.verificar_generadores_reducen(circuito, fijo, orden, G, 101))
        self.assertFalse(algebra.verificar_generadores_reducen(
            circuito, fijo, orden,
            [{(1, 0, 0, 0): 1, (0, 0, 0, 0): 100}], 101))

    def test_certificar_caso_despacha_todos(self):
        for caso in casos.casos_algebraicos():
            r = algebra.certificar_caso(caso)
            self.assertIsNotNone(r, caso["nombre"])
            self.assertIn(r["nivel"],
                          ("unico_algebraico", "unico_aritmetico_fp",
                           "colision"))

    def test_metodo_desconocido(self):
        with self.assertRaises(ValueError):
            algebra.certificar_caso({
                "circuito": casos.circuito_vulnerable(),
                "metodo": "inexistente",
            })


if __name__ == "__main__":
    unittest.main()
