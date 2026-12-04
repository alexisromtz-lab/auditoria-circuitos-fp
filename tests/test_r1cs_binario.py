import os
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.aritmetica import es_primo  # noqa: E402
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    PRIMO_BN254, casos_binarios, construir_circuitos_binarios,
    gadget_num2bits, leer_witness, resumen_inspeccion)
from auditoria_fp.r1cs import es_valido, publico  # noqa: E402
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, a_circuito_interno, parsear_r1cs, parsear_sym,
    serializar_r1cs, serializar_sym)


def _seccion(datos, tipo):
    n_sec = int.from_bytes(datos[8:12], "little")
    pos = 12
    for _ in range(n_sec):
        actual = int.from_bytes(datos[pos:pos + 4], "little")
        tam = int.from_bytes(datos[pos + 4:pos + 12], "little")
        pos += 12
        if actual == tipo:
            return pos, tam
        pos += tam
    raise AssertionError("seccion ausente")


def _parche(datos, offset, valor, ancho):
    bruto = bytearray(datos)
    bruto[offset:offset + ancho] = valor.to_bytes(ancho, "little")
    return bytes(bruto)


class TestParserBinario(unittest.TestCase):
    def setUp(self):
        self.binario, self.simbolos = gadget_num2bits(True)
        self.datos = serializar_r1cs(self.binario)

    def test_round_trip_r1cs(self):
        leido = parsear_r1cs(self.datos)
        self.assertEqual(leido["p"], PRIMO_BN254)
        self.assertEqual(leido["field_size"], 32)
        self.assertEqual(leido["n_wires"], 5)
        self.assertEqual(leido["n_pub_out"], 0)
        self.assertEqual(leido["n_pub_in"], 1)
        self.assertEqual(leido["n_prv_in"], 3)
        self.assertEqual(leido["n_constraints"], 4)
        self.assertEqual(serializar_r1cs(leido), self.datos)

    def test_serializacion_determinista(self):
        self.assertEqual(serializar_r1cs(self.binario),
                         serializar_r1cs(parsear_r1cs(self.datos)))

    def test_round_trip_sym(self):
        texto = serializar_sym(self.simbolos)
        self.assertEqual(parsear_sym(texto), self.simbolos)
        self.assertEqual(serializar_sym(parsear_sym(texto)), texto)
        self.assertIn("main.bits[2]", texto)

    def test_magic_invalido(self):
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(b"r1cX" + self.datos[4:])

    def test_version_invalida(self):
        datos = _parche(self.datos, 4, 2, 4)
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(datos)

    def test_truncamiento(self):
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(self.datos[:-1])

    def test_bytes_sobrantes(self):
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(self.datos + b"\x00")

    def test_primo_no_primo(self):
        datos = _parche(self.datos, 52, 15, 32)
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(datos)

    def test_field_size_incoherente(self):
        datos = _parche(self.datos, 48, 31, 4)
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(datos)

    def test_coeficiente_no_reducido(self):
        inicio, _ = _seccion(self.datos, 2)
        datos = _parche(self.datos, inicio + 8, PRIMO_BN254, 32)
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(datos)

    def test_cable_fuera_de_rango(self):
        inicio, _ = _seccion(self.datos, 2)
        datos = _parche(self.datos, inicio + 4, 5, 4)
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(datos)

    def test_cable_repetido(self):
        inicio, _ = _seccion(self.datos, 2)
        datos = _parche(self.datos, inicio + 4 + 4 + 32, 1, 4)
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(datos)

    def test_wire2label_incoherente(self):
        inicio, _ = _seccion(self.datos, 3)
        datos = _parche(self.datos, inicio, 4, 8)
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_r1cs(datos)

    def test_sym_con_campos_invalidos(self):
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_sym("0,0,0\n")
        with self.assertRaises(FormatoR1CSInvalido):
            parsear_sym("0,0,0,a\n0,0,1,b\n")

    def test_circuito_interno(self):
        leido = parsear_r1cs(self.datos)
        circuito = a_circuito_interno(leido, [1, 0, 0, 0, 0])
        self.assertEqual(circuito["n_vars"], 5)
        self.assertEqual(circuito["n_pub"], 2)
        self.assertTrue(es_valido(circuito, circuito["witness"]))
        with self.assertRaises(FormatoR1CSInvalido):
            a_circuito_interno(leido, [0, 0, 0, 0, 0])


class TestGadgetsBinarios(unittest.TestCase):
    def test_primalidad_bn254(self):
        self.assertTrue(es_primo(PRIMO_BN254))
        self.assertFalse(es_primo(PRIMO_BN254 + 2))
        self.assertTrue(es_primo(2 ** 127 - 1))
        self.assertFalse(es_primo((2 ** 127 - 1) * 3))

    def test_colision_vulnerable(self):
        vulnerable = next(e for e in construir_circuitos_binarios()
                          if e["nombre"].endswith("vulnerable_bn254"))
        auditoria = vulnerable["auditoria"]
        self.assertEqual(auditoria["tipo"], "colision_explicita")
        circuito = vulnerable["circuito"]
        a = auditoria["testigo_a"]
        b = auditoria["testigo_b"]
        self.assertTrue(es_valido(circuito, a))
        self.assertTrue(es_valido(circuito, b))
        self.assertEqual(publico(circuito, a), publico(circuito, b))
        self.assertNotEqual(a[circuito["n_pub"]:], b[circuito["n_pub"]:])
        resultado = vulnerable["implicacion"]["resultado"]
        self.assertEqual(resultado["estado"], "no_implicado")
        self.assertEqual(resultado["tipo_certificado"], "evaluacion")

    def test_unicidad_blindada(self):
        blindado = next(e for e in construir_circuitos_binarios()
                        if e["nombre"].endswith("blindado_bn254"))
        auditoria = blindado["auditoria"]
        self.assertEqual(auditoria["tipo"], "unico_booleano_enumerado")
        self.assertEqual(auditoria["soluciones_por_entrada"], [1] * 8)
        resultado = blindado["implicacion"]["resultado"]
        self.assertEqual(resultado["estado"], "implicado_ideal")
        self.assertTrue(resultado["identidad_verificada"])

    def test_casos_declarados(self):
        self.assertEqual({caso["nombre"] for caso in casos_binarios()},
                         {"num2bits3_vulnerable_bn254",
                          "num2bits3_blindado_bn254"})

    def test_resumen_inspeccion(self):
        binario, simbolos = gadget_num2bits(True)
        datos = serializar_r1cs(binario)
        resumen = resumen_inspeccion(datos, serializar_sym(simbolos),
                                     [1, 0, 0, 0, 0])
        self.assertEqual(resumen["n_constraints"], 4)
        self.assertEqual(resumen["n_intermedios"], 0)
        self.assertTrue(resumen["witness"]["valido"])
        self.assertEqual(resumen["dimension_tangente"], 0)
        self.assertEqual(len(resumen["simbolos"]), 5)

    def test_leer_witness(self):
        self.assertEqual(leer_witness("1, 0 0\n0,0"), [1, 0, 0, 0, 0])
        with self.assertRaises(ValueError):
            leer_witness("")
        with self.assertRaises(ValueError):
            leer_witness("1,x")

    def test_inspeccionar_cli_detecta_mutacion(self):
        import contextlib
        import io
        from auditoria_fp.cli import inspeccionar
        binario, simbolos = gadget_num2bits(True)
        datos = serializar_r1cs(binario)
        with tempfile.TemporaryDirectory() as temporal:
            ruta = os.path.join(temporal, "c.r1cs")
            with open(ruta, "wb") as f:
                f.write(datos)
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(inspeccionar(ruta), 0)
            with open(ruta, "wb") as f:
                f.write(datos[:-1])
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(inspeccionar(ruta), 1)


if __name__ == "__main__":
    unittest.main()
