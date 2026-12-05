import os
import struct
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.aritmetica import es_primo  # noqa: E402
from auditoria_fp.cociente import (  # noqa: E402
    certificado_cociente, criterio_potencias_puras, base_estandar)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    PRIMO_BN254, casos_binarios, construir_circuitos_binarios,
    gadget_less_than3, gadget_num2bits, leer_witness, resumen_inspeccion)
from auditoria_fp.polinomios import PresupuestoAgotado  # noqa: E402
from auditoria_fp.nullstellensatz import generadores_privados  # noqa: E402
from auditoria_fp.r1cs import es_valido, publico  # noqa: E402
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, FormatoWtnsInvalido, a_circuito_interno,
    parsear_r1cs, parsear_sym, parsear_wtns, serializar_r1cs,
    serializar_sym, serializar_wtns, validar_wtns_para_circuito)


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
                          "num2bits3_blindado_bn254",
                          "less_than3_vulnerable_bn254",
                          "less_than3_blindado_bn254"})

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


class TestWtnsBinario(unittest.TestCase):
    def setUp(self):
        self.binario, _ = gadget_num2bits(True)
        self.testigo = [1, 5, 1, 0, 1]
        self.datos = serializar_wtns(
            PRIMO_BN254, self.binario["field_size"], self.testigo)

    def test_round_trip_wtns(self):
        leido = parsear_wtns(self.datos)
        self.assertEqual(leido["formato"], "iden3-wtns-v2")
        self.assertEqual(leido["p"], PRIMO_BN254)
        self.assertEqual(leido["field_size"], 32)
        self.assertEqual(leido["n_witness"], 5)
        self.assertEqual(leido["witness"], self.testigo)
        self.assertEqual(serializar_wtns(
            leido["p"], leido["field_size"], leido["witness"]), self.datos)

    def test_magic_version_y_truncamiento(self):
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(b"wtnX" + self.datos[4:])
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 4, 1, 4))
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(self.datos[:-1])
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(self.datos + b"\x00")

    def test_valor_no_reducido(self):
        inicio, _ = _seccion(self.datos, 2)
        datos = _parche(self.datos, inicio, PRIMO_BN254, 32)
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(datos)

    def test_constante_distinta_de_uno(self):
        inicio, _ = _seccion(self.datos, 2)
        datos = _parche(self.datos, inicio, 2, 32)
        wtns = parsear_wtns(datos)
        with self.assertRaises(FormatoWtnsInvalido):
            validar_wtns_para_circuito(
                wtns, parsear_r1cs(serializar_r1cs(self.binario)))

    def test_compatibilidad_con_r1cs(self):
        leido = parsear_r1cs(serializar_r1cs(self.binario))
        wtns = parsear_wtns(self.datos)
        self.assertTrue(validar_wtns_para_circuito(wtns, leido))
        wtns_corto = parsear_wtns(serializar_wtns(
            PRIMO_BN254, 32, [1, 5, 1, 0]))
        with self.assertRaises(FormatoWtnsInvalido):
            validar_wtns_para_circuito(wtns_corto, leido)

    def test_mutacion_wtns_cambia_testigo_y_sha(self):
        inicio, _ = _seccion(self.datos, 2)
        datos = _parche(self.datos, inicio + 32, 6, 32)
        original = parsear_wtns(self.datos)
        alterado = parsear_wtns(datos)
        self.assertEqual(alterado["witness"][1], 6)
        self.assertNotEqual(alterado["sha256"], original["sha256"])
        self.assertNotEqual(alterado["witness"], original["witness"])


class TestCocienteYComparador(unittest.TestCase):
    def test_criterio_potencias_puras(self):
        # ideal (x^2, y^3): cotas (2, 3) y dimension 6.
        p = 101
        from auditoria_fp.polinomios import (normalizar, multiplicar,
                                             variable)
        x = variable(0, 2)
        y = variable(1, 2)
        G = [normalizar(multiplicar(x, x, p), p),
             normalizar(multiplicar(multiplicar(y, y, p), y, p), p)]
        self.assertEqual(criterio_potencias_puras(G, 2), [2, 3])
        self.assertEqual(len(base_estandar(G, 2, p)), 6)
        G_pos = [normalizar(multiplicar(x, y, p), p)]
        self.assertEqual(criterio_potencias_puras(G_pos, 2), [None, None])
        self.assertIsNone(base_estandar(G_pos, 2, p))

    def test_dimension_uno_blindado_y_positiva_vulnerable(self):
        entradas = {e["nombre"]: e for e in construir_circuitos_binarios()}
        blindado = entradas["num2bits3_blindado_bn254"]
        circuito = blindado["circuito"]
        orden = list(range(circuito["n_pub"], circuito["n_vars"]))
        generadores = generadores_privados(circuito, orden)
        cert = certificado_cociente(generadores, len(orden), PRIMO_BN254)
        self.assertEqual(cert["dimension"], 1)
        self.assertFalse(cert["dimension_positiva"])
        self.assertTrue(cert["unico_algebraico_global"])
        self.assertIsNotNone(cert["solucion_unica"])
        vulnerable = entradas["num2bits3_vulnerable_bn254"]
        circuito_v = vulnerable["circuito"]
        orden_v = list(range(circuito_v["n_pub"], circuito_v["n_vars"]))
        cert_v = certificado_cociente(
            generadores_privados(circuito_v, orden_v),
            len(orden_v), PRIMO_BN254)
        self.assertIsNone(cert_v["dimension"])
        self.assertTrue(cert_v["dimension_positiva"])

    def test_menos_que_tres_colision_modular(self):
        entradas = {e["nombre"]: e for e in construir_circuitos_binarios()}
        vulnerable = entradas["less_than3_vulnerable_bn254"]
        circuito = vulnerable["circuito"]
        colision = vulnerable["colision_modular"]
        a = colision["declaracion_a"]["testigo"]
        b = colision["declaracion_b"]["testigo"]
        self.assertTrue(es_valido(circuito, a))
        self.assertTrue(es_valido(circuito, b))
        self.assertEqual(publico(circuito, a)[1], 1)
        self.assertEqual(publico(circuito, b)[1], 1)
        self.assertNotEqual(publico(circuito, a), publico(circuito, b))
        self.assertEqual(colision["declaracion_a"]["a_menor_que_b"], True)
        self.assertEqual(colision["declaracion_b"]["a_menor_que_b"], False)

    def test_comparador_blindado_dimension_uno(self):
        entradas = {e["nombre"]: e for e in construir_circuitos_binarios()}
        blindado = entradas["less_than3_blindado_bn254"]
        auditoria = blindado["auditoria"]
        self.assertEqual(auditoria["tipo"], "unico_cociente")
        chequeo = blindado["cociente"]["chequeos"][0]
        cert = chequeo["certificado"]
        self.assertEqual(cert["dimension"], 1)
        self.assertTrue(cert["unico_algebraico_global"])
        self.assertEqual(cert["solucion_unica"], [1, 1, 1, 0])

    def test_wtns_en_recibo(self):
        for entrada in construir_circuitos_binarios():
            leido = parsear_wtns(bytes.fromhex(entrada["wtns_hex"]))
            self.assertEqual(leido["witness"], entrada["circuito"]["witness"])
            self.assertEqual(leido["n_witness"], entrada["n_wires"])

    def test_todos_los_testigos_canonicos_satisfacen(self):
        for entrada in construir_circuitos_binarios():
            circuito = entrada["circuito"]
            self.assertTrue(es_valido(circuito, circuito["witness"]))
            self.assertEqual(circuito["witness"][0], 1)

    def test_disposicion_de_cables_less_than(self):
        binario, simbolos = gadget_less_than3(True)
        self.assertEqual(binario["n_wires"], 8)
        self.assertEqual(binario["n_pub_out"], 1)
        self.assertEqual(binario["n_pub_in"], 2)
        self.assertEqual(binario["n_prv_in"], 4)
        self.assertEqual([s["nombre"] for s in simbolos],
                         ["1", "main.out", "main.a", "main.b",
                          "main.bits[0]", "main.bits[1]",
                          "main.bits[2]", "main.bits[3]"])

    def test_colision_no_booleana_less_than(self):
        entradas = {e["nombre"]: e for e in construir_circuitos_binarios()}
        vulnerable = entradas["less_than3_vulnerable_bn254"]
        auditoria = vulnerable["auditoria"]
        self.assertEqual(auditoria["tipo"], "colision_explicita")
        a = auditoria["testigo_a"]
        b = auditoria["testigo_b"]
        circuito = vulnerable["circuito"]
        self.assertTrue(es_valido(circuito, a))
        self.assertTrue(es_valido(circuito, b))
        self.assertEqual(publico(circuito, a), publico(circuito, b))
        self.assertNotEqual(a[circuito["n_pub"]:], b[circuito["n_pub"]:])
        self.assertTrue(any(bit > 1 for bit in b[circuito["n_pub"]:]))

    def test_unicidad_booleana_less_than_blindado(self):
        binario, _ = gadget_less_than3(True)
        from auditoria_fp.r1cs_binario import a_circuito_interno
        testigo = [1, 1, 0, 1, 1, 1, 1, 0]
        circuito = a_circuito_interno(parsear_r1cs(serializar_r1cs(binario)),
                                      testigo)
        soluciones = []
        for mascara in range(16):
            bits = [(mascara >> i) & 1 for i in range(4)]
            if es_valido(circuito, [1, 1, 0, 1] + bits):
                soluciones.append(bits)
        self.assertEqual(soluciones, [[1, 1, 1, 0]])

    def test_dimension_uno_en_todos_los_publicos_num2bits(self):
        entradas = {e["nombre"]: e for e in construir_circuitos_binarios()}
        blindado = entradas["num2bits3_blindado_bn254"]
        for chequeo in blindado["cociente"]["chequeos"]:
            if chequeo["publico_fijo"][1] < 8:
                self.assertEqual(
                    chequeo["certificado"]["dimension"], 1)
                self.assertTrue(
                    chequeo["certificado"]["unico_algebraico_global"])
            else:
                self.assertTrue(chequeo["certificado"]["uno_en_ideal"])


class TestWtnsErrores(unittest.TestCase):
    def setUp(self):
        self.binario, _ = gadget_num2bits(True)
        self.datos = serializar_wtns(PRIMO_BN254, 32, [1, 5, 1, 0, 1])

    def test_numero_de_secciones_invalido(self):
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 8, 0, 4))
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 8, 3, 4))

    def test_seccion_desconocida_y_repetida(self):
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 64, 3, 4))
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 64, 1, 4))

    def test_tamanos_de_seccion_incoherentes(self):
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 16, 39, 8))
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 68, 31 * 5 - 1, 8))

    def test_field_size_y_nwitness_invalidos(self):
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 24, 0, 4))
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 24, 257, 4))
        with self.assertRaises(FormatoWtnsInvalido):
            parsear_wtns(_parche(self.datos, 56, 0, 4))

    def test_serializador_rechaza_testigos_invalidos(self):
        with self.assertRaises(FormatoWtnsInvalido):
            serializar_wtns(PRIMO_BN254, 32, [])
        with self.assertRaises(FormatoWtnsInvalido):
            serializar_wtns(PRIMO_BN254, 32, [1, "x"])
        with self.assertRaises(FormatoWtnsInvalido):
            serializar_wtns(PRIMO_BN254, 32, [1, True])
        with self.assertRaises(FormatoWtnsInvalido):
            serializar_wtns(PRIMO_BN254, 32, [1, PRIMO_BN254])
        with self.assertRaises(FormatoWtnsInvalido):
            serializar_wtns(PRIMO_BN254, 32, [2, 0])

    def test_primo_incompatible_con_r1cs(self):
        p_otro = 2 ** 255 - 19
        self.assertTrue(es_primo(p_otro))
        otro = parsear_wtns(serializar_wtns(p_otro, 32, [1, 0]))
        binario = parsear_r1cs(serializar_r1cs(self.binario))
        with self.assertRaises(FormatoWtnsInvalido):
            validar_wtns_para_circuito(otro, binario)

    def test_resumen_inspeccion_wtns(self):
        resumen = resumen_inspeccion(
            serializar_r1cs(self.binario), None, None, self.datos)
        self.assertEqual(resumen["wtns"]["formato"], "iden3-wtns-v2")
        self.assertEqual(resumen["wtns"]["valores"], [1, 5, 1, 0, 1])
        self.assertTrue(resumen["witness"]["valido"])
        with self.assertRaises(ValueError):
            resumen_inspeccion(serializar_r1cs(self.binario), None,
                               [1, 4, 1, 0, 1], self.datos)


class TestInspeccionCli(unittest.TestCase):
    def test_exportar_fixtures_completo(self):
        import contextlib
        import io
        from auditoria_fp.cli import exportar_fixtures, inspeccionar
        with tempfile.TemporaryDirectory() as temporal:
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(exportar_fixtures(temporal), 0)
            nombres = sorted(os.listdir(temporal))
            self.assertEqual(len(nombres), 12)
            for nombre in nombres:
                self.assertTrue(nombre.endswith((".r1cs", ".sym", ".wtns")))
            for caso in casos_binarios():
                base = os.path.join(temporal, caso["nombre"])
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(inspeccionar(
                        base + ".r1cs", base + ".sym", None, False,
                        base + ".wtns"), 0)

    def test_inspeccionar_wtns_mutado_da_rc_1(self):
        import contextlib
        import io
        from auditoria_fp.cli import inspeccionar
        binario, simbolos = gadget_num2bits(True)
        datos = serializar_wtns(PRIMO_BN254, 32, [1, 5, 1, 0, 1])
        inicio = 12 + 12 + 32 + 4 + 4 + 12
        # Se corrompe un valor del testigo: 5 -> 6.
        datos = _parche(datos, inicio + 32, 6, 32)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_r1cs = os.path.join(temporal, "c.r1cs")
            ruta_wtns = os.path.join(temporal, "c.wtns")
            with open(ruta_r1cs, "wb") as f:
                f.write(serializar_r1cs(binario))
            with open(ruta_wtns, "wb") as f:
                f.write(datos)
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(inspeccionar(
                    ruta_r1cs, None, "1,5,1,0,1", False, ruta_wtns), 1)

    def test_inspeccionar_r1cs_mutado_da_rc_1(self):
        import contextlib
        import io
        from auditoria_fp.cli import inspeccionar
        binario, _ = gadget_less_than3(True)
        datos = serializar_r1cs(binario)
        inicio, _ = _seccion(datos, 2)
        # Salta la restriccion 0 completa (A, B, C).
        pos = inicio
        for _ in range(3):
            n = int.from_bytes(datos[pos:pos + 4], "little")
            pos += 4 + n * (4 + 32)
        # Primer coeficiente de A en la restriccion 1: out 1 -> 2.
        datos = _parche(datos, pos + 8, 2, 32)
        wtns = serializar_wtns(PRIMO_BN254, 32, [1, 1, 0, 1, 1, 1, 1, 0])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_r1cs = os.path.join(temporal, "c.r1cs")
            ruta_wtns = os.path.join(temporal, "c.wtns")
            with open(ruta_r1cs, "wb") as f:
                f.write(datos)
            with open(ruta_wtns, "wb") as f:
                f.write(wtns)
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(inspeccionar(
                    ruta_r1cs, None, None, False, ruta_wtns), 1)

    def test_fixture_r1cs_mutado_un_byte_da_rc_1(self):
        import contextlib
        import io
        from auditoria_fp.cli import exportar_fixtures, inspeccionar
        with tempfile.TemporaryDirectory() as temporal:
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(exportar_fixtures(temporal), 0)
            casos = (
                # El cable del sumando `in` deja de ser 1 y pasa a ser 0.
                ("num2bits3_blindado_bn254", 4, 0),
                # El coeficiente de `out` en la implicacion 1 -> 2.
                ("less_than3_blindado_bn254", None, 2),
            )
            for nombre, offset, valor in casos:
                base = os.path.join(temporal, nombre)
                with open(base + ".r1cs", "rb") as f:
                    datos = f.read()
                inicio, _ = _seccion(datos, 2)
                if offset is None:
                    pos = inicio
                    for _ in range(3):
                        n = int.from_bytes(datos[pos:pos + 4], "little")
                        pos += 4 + n * (4 + 32)
                    offset = pos - inicio + 8
                mutado = _parche(datos, inicio + offset, valor, 4)
                self.assertEqual(
                    sum(1 for a, b in zip(datos, mutado) if a != b), 1)
                with open(base + ".r1cs", "wb") as f:
                    f.write(mutado)
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(inspeccionar(
                        base + ".r1cs", None, None, False,
                        base + ".wtns"), 1)
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(exportar_fixtures(temporal), 0)

    def test_inspeccionar_wtns_valido_da_rc_0(self):
        import contextlib
        import io
        from auditoria_fp.cli import inspeccionar
        binario, _ = gadget_num2bits(True)
        datos = serializar_wtns(PRIMO_BN254, 32, [1, 5, 1, 0, 1])
        with tempfile.TemporaryDirectory() as temporal:
            ruta_r1cs = os.path.join(temporal, "c.r1cs")
            ruta_wtns = os.path.join(temporal, "c.wtns")
            with open(ruta_r1cs, "wb") as f:
                f.write(serializar_r1cs(binario))
            with open(ruta_wtns, "wb") as f:
                f.write(datos)
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(inspeccionar(
                    ruta_r1cs, None, None, False, ruta_wtns), 0)


class TestCocienteCasos(unittest.TestCase):
    def test_ideal_principal_lineal_dim_uno(self):
        from auditoria_fp.polinomios import (constante, normalizar, restar,
                                             variable)
        p = 101
        f0 = normalizar(restar(variable(0, 2), constante(1, 2, p), p), p)
        f1 = variable(1, 2)
        cert = certificado_cociente([f0, f1], 2, p)
        self.assertEqual(cert["dimension"], 1)
        self.assertTrue(cert["unico_algebraico_global"])
        self.assertEqual(cert["solucion_unica"], [1, 0])

    def test_ideal_unitario_dim_cero(self):
        from auditoria_fp.polinomios import constante
        cert = certificado_cociente([constante(1, 2, 101)], 2, 101)
        self.assertEqual(cert["dimension"], 0)
        self.assertTrue(cert["uno_en_ideal"])
        self.assertFalse(cert["unico_algebraico_global"])
        self.assertIsNone(cert["solucion_unica"])

    def test_ideal_vacio_dimension_positiva(self):
        cert = certificado_cociente([], 2, 101)
        self.assertTrue(cert["dimension_positiva"])
        self.assertIsNone(cert["dimension"])

    def test_presupuesto_base_estandar(self):
        from auditoria_fp.polinomios import (multiplicar, normalizar,
                                             variable)
        p = 101
        x = variable(0, 1)
        g = normalizar(multiplicar(x, x, p), p)
        G = [g]
        with self.assertRaises(PresupuestoAgotado):
            base_estandar(G, 1, p, limite=1)

    def test_cociente_less_than_publico_invertido_es_unitario(self):
        entradas = {e["nombre"]: e for e in construir_circuitos_binarios()}
        blindado = entradas["less_than3_blindado_bn254"]
        chequeo = next(ch for ch in blindado["cociente"]["chequeos"]
                       if ch["publico_fijo"] == [1, 0, 8, 0])
        self.assertTrue(chequeo["certificado"]["uno_en_ideal"])
        self.assertEqual(chequeo["certificado"]["dimension"], 0)


if __name__ == "__main__":
    unittest.main()
