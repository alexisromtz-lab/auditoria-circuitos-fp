import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.hensel import (certificado_unico, contar_raices,  # noqa: E402
                                 evaluar, levantar_unico, raices_mod)


class TestHensel(unittest.TestCase):
    def test_cien_levantamientos_unicos(self):
        p = 101
        modulo = p * p
        for i in range(100):
            a = (i % 100) + 1
            c = (i % 7) + 1
            while (2 * a + c) % p == 0:
                c += 1
            coefs = [-(a * a + c * a) + p, c, 1]
            self.assertEqual(evaluar(coefs, a, p), 0)
            r = levantar_unico(coefs, p, 2, a)
            self.assertEqual(evaluar(coefs, r, modulo), 0)
            self.assertEqual(r % p, a)

    def test_el_levantamiento_no_es_trivial(self):
        p = 101
        coefs = [-70 + p, 3, 1]
        r = levantar_unico(coefs, p, 2, 7)
        self.assertNotEqual(r, 7)
        self.assertEqual(evaluar(coefs, r, p * p), 0)

    def test_certificado_unico(self):
        p = 101
        coefs = [-70 + p, 3, 1]
        certificado = certificado_unico(coefs, p, 2, 7)
        self.assertTrue(certificado["verificado"])
        self.assertEqual(certificado["raices_congruentes"], 1)
        self.assertEqual(certificado["raiz_mod_pk"] % p, 7)

    def test_raiz_doble_tiene_p_levantamientos(self):
        p = 101
        a = 7
        coefs = [a * a, -2 * a, 1]
        self.assertEqual(raices_mod(coefs, p), [a])
        self.assertEqual(contar_raices(coefs, p, 2), p)
        self.assertEqual(len(raices_mod(coefs, p * p)), p)

    def test_derivada_nula_impide_levantamiento_unico(self):
        coefs = [49, -14, 1]
        with self.assertRaises(ValueError):
            levantar_unico(coefs, 101, 2, 7)

    def test_raiz_que_no_anula_es_rechazada(self):
        with self.assertRaises(ValueError):
            levantar_unico([1, 1], 101, 2, 3)


if __name__ == "__main__":
    unittest.main()
