"""Pruebas de H_ZK_23 (homologia de Koszul y fibra de Noether) y H_ZK_24.

Cubren la anulacion de ``H_1(K_bullet(F))``, el criterio de interseccion
completa con testigo no Koszul explicito, la especializacion de una fibra de
Noether plana y no plana, y la auditoria binaria de ambiguedad de salida con
sintesis de un ``.wtns`` forjado valido.
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _cache_recibo import recibo_cacheado  # noqa: E402

from auditoria_fp.casos import P_BN254  # noqa: E402
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_FIBRA_NOETHER, NOMBRES_KOSZUL, _ideal_denso, construir_fibra_noether,
    construir_koszul, gadget_is_zero)
from auditoria_fp.koszul import (  # noqa: E402
    auditar_koszul, especializar_fibra_noether)
from auditoria_fp.nullstellensatz import (  # noqa: E402
    deserializar_polinomio, deserializar_sistema)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, FormatoWtnsInvalido, auditar_r1cs_binario,
    parsear_r1cs, parsear_wtns, serializar_r1cs, serializar_sym,
    serializar_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, verificar_recibo)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254


def _ejecutar(ruta_verificador, ruta_recibo):
    proceso = subprocess.run(
        [sys.executable, "-B", ruta_verificador, ruta_recibo],
        capture_output=True, text=True)
    return proceso.returncode, proceso.stdout + proceso.stderr


def _ejecutar_cli(argumentos, directorio):
    proceso = subprocess.run(
        [sys.executable, "-B", os.path.join(RAIZ, "auditoria_fp.py")]
        + argumentos,
        capture_output=True, text=True, cwd=directorio)
    return proceso.returncode, proceso.stdout + proceso.stderr


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(v) for v in obj.values())
    if isinstance(obj, list):
        return all(_sin_float(v) for v in obj)
    return True


def _generadores(nombre):
    """Generadores densos del caso de Hilbert homonimo."""
    from auditoria_fp.casos import hilbert_bn254

    for caso in hilbert_bn254():
        if caso["nombre"] == nombre:
            return ([_ideal_denso(caso["k"], terminos, P)
                     for terminos in caso["generadores"]], caso["k"])
    raise KeyError(nombre)


class TestKoszulV12(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e["resultado"]
                        for e in construir_koszul()}

    def test_nombres_registrados(self):
        self.assertEqual(set(self.entradas), NOMBRES_KOSZUL)

    def test_num2bits_podado_dim_h1_cero(self):
        self.assertEqual(
            self.entradas["num2bits3_podado_bn254"]["dim_h1_koszul"], 0)

    def test_num2bits_podado_interseccion_completa(self):
        resultado = self.entradas["num2bits3_podado_bn254"]
        self.assertTrue(resultado["es_interseccion_completa"])
        self.assertIsNone(resultado["testigo_no_koszul"])

    def test_num2bits_podado_codimension(self):
        resultado = self.entradas["num2bits3_podado_bn254"]
        self.assertEqual(resultado["num_generadores"], 4)
        self.assertEqual(resultado["codimension"], 4)
        self.assertEqual(resultado["dimension_krull"], 0)
        self.assertEqual(resultado["num_koszul"], 6)

    def test_no_koszul_dim_h1_uno(self):
        resultado = self.entradas["no_koszul_bn254"]
        self.assertEqual(resultado["dim_h1_koszul"], 1)
        self.assertEqual(resultado["num_generadores"], 2)
        self.assertEqual(resultado["num_koszul"], 1)
        self.assertEqual(resultado["indices_no_koszul"], [0])

    def test_no_koszul_no_interseccion_completa(self):
        resultado = self.entradas["no_koszul_bn254"]
        self.assertFalse(resultado["es_interseccion_completa"])
        self.assertEqual(resultado["codimension"], 1)
        self.assertEqual(resultado["dimension_krull"], 2)

    def test_no_koszul_testigo_explicito(self):
        resultado = self.entradas["no_koszul_bn254"]
        testigo = resultado["testigo_no_koszul"]
        self.assertIsNotNone(testigo)
        self.assertTrue(testigo["no_pertenece_a_k2"])
        self.assertEqual(testigo["indice"], 0)
        self.assertEqual(testigo["normal_forma"], resultado["sizigias"][0][
            "normal_forma"])

    def test_identidades_koszul_se_anulan(self):
        for resultado in self.entradas.values():
            self.assertTrue(resultado["identidades_verificadas"])
            generadores = deserializar_sistema(resultado["generadores"], P)
            for vector in resultado["generadores_koszul"]:
                combinacion = {}
                for coef, factor in zip(
                        [deserializar_polinomio(f, P) for f in vector],
                        generadores):
                    for m1, c1 in coef.items():
                        for m2, c2 in factor.items():
                            m = tuple(a + b for a, b in zip(m1, m2))
                            combinacion[m] = (
                                combinacion.get(m, 0) + c1 * c2) % P
                combinacion = {m: c for m, c in combinacion.items() if c}
                self.assertEqual(combinacion, {})

    def test_api_directa_determinista(self):
        generadores, k = _generadores("num2bits3_vulnerable_bn254")
        primero = auditar_koszul(generadores, k, P)
        segundo = auditar_koszul(generadores, k, P)
        self.assertEqual(primero["dim_h1_koszul"], 0)
        self.assertEqual(primero, segundo)

    def test_api_directa_no_koszul(self):
        f = {(1, 0): 1}
        g = {(0, 1): 1}
        h = {(1, 0): 1, (0, 0): 0}
        resultado = auditar_koszul([f, g], 2, P)
        self.assertEqual(resultado["dim_h1_koszul"], 0)
        resultado = auditar_koszul(
            [{(1,): 1}, {(1,): 2}], 1, P)
        self.assertEqual(resultado["dim_h1_koszul"], 0)
        self.assertFalse(resultado["es_interseccion_completa"])

    def test_rechaza_primo_no_primo(self):
        with self.assertRaises(ValueError):
            auditar_koszul([{(1, 0): 1}], 1, 4)

    def test_rechaza_generador_vacio(self):
        with self.assertRaises(ValueError):
            auditar_koszul([{}, {(1, 0): 1}], 1, P)

    def test_rechaza_generador_nulo(self):
        with self.assertRaises(ValueError):
            auditar_koszul([{(1, 0): 0}], 1, P)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.entradas))


class TestFibraNoetherV12(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e["resultado"]
                        for e in construir_fibra_noether()}

    def test_nombres_registrados(self):
        self.assertEqual(set(self.entradas), NOMBRES_FIBRA_NOETHER)
        self.assertEqual(len(NOMBRES_FIBRA_NOETHER), 5)

    def test_num2bits_plano(self):
        resultado = self.entradas["num2bits3_vulnerable_fibra_bn254"]
        self.assertTrue(resultado["plano"])
        self.assertEqual(resultado["conjunto_libre"], [0, 1])
        self.assertEqual(resultado["valores"], [2, 2])
        self.assertEqual(resultado["multiplicidad_global"], 1)
        self.assertEqual(resultado["multiplicidad_fibra"], 1)

    def test_mux_plano(self):
        resultado = self.entradas["mux1_aritmetico_fibra_bn254"]
        self.assertTrue(resultado["plano"])
        self.assertEqual(resultado["conjunto_libre"], [2, 3])
        self.assertEqual(resultado["multiplicidad_global"], 2)
        self.assertEqual(resultado["multiplicidad_fibra"], 2)

    def test_is_zero_no_plano(self):
        resultado = self.entradas["is_zero_blindado_fibra_bn254"]
        self.assertFalse(resultado["plano"])
        self.assertEqual(resultado["multiplicidad_global"], 3)
        self.assertEqual(resultado["multiplicidad_fibra"], 2)

    def test_sin_booleano_no_plano(self):
        resultado = self.entradas[
            "mux1_aritmetico_sin_booleano_fibra_bn254"]
        self.assertFalse(resultado["plano"])
        self.assertEqual(resultado["conjunto_libre"], [2, 4, 5])
        self.assertEqual(resultado["multiplicidad_global"], 3)
        self.assertEqual(resultado["multiplicidad_fibra"], 1)

    def test_conjunto_maximal_no_plano(self):
        resultado = self.entradas[
            "mux1_aritmetico_conjunto_maximal_fibra_bn254"]
        self.assertFalse(resultado["plano"])
        self.assertEqual(resultado["conjunto_libre"], [2, 4])
        self.assertEqual(resultado["origen_conjunto_libre"], "H_ZK_13")

    def test_fibras_cero_dimension(self):
        for resultado in self.entradas.values():
            self.assertEqual(resultado["dimension_fibra"], 0)

    def test_independencia_algebraica(self):
        for resultado in self.entradas.values():
            self.assertTrue(resultado["algebraicamente_independiente"])
            self.assertEqual(resultado["generadores_eliminacion"], [])

    def test_finitud_monica_coincide_con_planitud(self):
        for resultado in self.entradas.values():
            self.assertEqual(resultado["finitud_monica"], resultado["plano"])

    def test_multiplicidad_igual_coincide(self):
        for resultado in self.entradas.values():
            igual = (resultado["multiplicidad_fibra"]
                     == resultado["multiplicidad_global"])
            self.assertEqual(resultado["multiplicidad_igual"], igual)

    def test_asignaciones_cubren_las_libres(self):
        for resultado in self.entradas.values():
            libres = resultado["conjunto_libre"]
            asignaciones = dict(
                (fila[0], fila[1]) for fila in resultado["asignaciones"])
            self.assertEqual(sorted(asignaciones), sorted(libres))

    def test_api_directa(self):
        resultado = especializar_fibra_noether(
            [{(1, 0): 1, (0, 1): (P - 1) % P}], 2, P,
            libres=[0], valores=[2])
        self.assertEqual(resultado["dimension_fibra"], 0)
        self.assertEqual(resultado["valores"], [2])
        self.assertEqual(resultado["multiplicidad_global"], 1)
        self.assertEqual(resultado["multiplicidad_fibra"], 1)
        self.assertTrue(resultado["plano"])

    def test_api_rechaza_tamano_de_libres(self):
        generadores, k = _generadores("num2bits3_vulnerable_bn254")
        with self.assertRaises(ValueError):
            especializar_fibra_noether(generadores, k, P, libres=[0])

    def test_api_rechaza_variable_repetida(self):
        generadores, k = _generadores("num2bits3_vulnerable_bn254")
        with self.assertRaises(ValueError):
            especializar_fibra_noether(
                generadores, k, P, libres=[0, 0], valores=[2, 2])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.entradas))


class TestAuditoriaBinariaV12(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixtures = {}
        for blindado, nombre in (
                (False, "is_zero_vulnerable_bn254"),
                (True, "is_zero_blindado_binario_bn254")):
            binario, simbolos, testigo = gadget_is_zero(blindado)
            r1cs = serializar_r1cs(binario)
            sym = serializar_sym(simbolos)
            wtns = serializar_wtns(P, binario["field_size"], testigo)
            resultado = auditar_r1cs_binario(
                r1cs, sym.encode("utf-8"), wtns, "out", ["in"])
            cls.fixtures[nombre] = {
                "binario": binario, "simbolos": simbolos, "testigo": testigo,
                "r1cs": r1cs, "sym": sym, "wtns": wtns,
                "resultado": resultado,
            }

    def test_nombres_registrados(self):
        self.assertEqual(
            set(self.fixtures),
            {"is_zero_vulnerable_bn254",
             "is_zero_blindado_binario_bn254"})

    def test_vulnerable_clasificacion(self):
        resultado = self.fixtures["is_zero_vulnerable_bn254"]["resultado"]
        self.assertEqual(resultado["clasificacion"], "vulnerable_forjable")
        self.assertTrue(resultado["ambiguedad_de_salida"])
        self.assertFalse(resultado["seguro"])

    def test_vulnerable_valores_salida(self):
        resultado = self.fixtures["is_zero_vulnerable_bn254"]["resultado"]
        self.assertEqual(resultado["valores_salida"], [0, 1])
        self.assertEqual(resultado["num_valores_salida"], 2)
        self.assertEqual(resultado["m_out_univariado"],
                         [0, (P - 1) % P, 1])

    def test_vulnerable_testigo_forjado(self):
        resultado = self.fixtures["is_zero_vulnerable_bn254"]["resultado"]
        self.assertEqual(resultado["testigo_forjado"], [1, 0, 0])
        self.assertEqual(resultado["num_testigos_forjados"], 1)

    def test_vulnerable_forjado_reparsea_y_satisface(self):
        fixture = self.fixtures["is_zero_vulnerable_bn254"]
        resultado = fixture["resultado"]
        self.assertTrue(resultado["forjado_reparsea"])
        self.assertTrue(resultado["forjado_satisface_r1cs"])
        forjado = parsear_wtns(
            bytes.fromhex(resultado["wtns_forjado_hex"]))
        self.assertEqual(forjado["witness"], resultado["testigo_forjado"])
        binario = parsear_r1cs(fixture["r1cs"])
        w = forjado["witness"]
        for restriccion in binario["restricciones"]:
            a = sum(coef * w[wire]
                    for wire, coef in restriccion["A"]) % P
            b = sum(coef * w[wire]
                    for wire, coef in restriccion["B"]) % P
            c = sum(coef * w[wire]
                    for wire, coef in restriccion["C"]) % P
            self.assertEqual((a * b - c) % P, 0)

    def test_vulnerable_conserva_publicas(self):
        fixture = self.fixtures["is_zero_vulnerable_bn254"]
        resultado = fixture["resultado"]
        original = fixture["testigo"]
        forjado = resultado["testigo_forjado"]
        self.assertEqual(forjado[0], 1)
        for cable in resultado["variables_publicas"]:
            self.assertEqual(forjado[cable], original[cable])
        self.assertNotEqual(forjado[1], original[1])

    def test_vulnerable_wtns_forjado_sha256(self):
        resultado = self.fixtures["is_zero_vulnerable_bn254"]["resultado"]
        import hashlib
        datos = bytes.fromhex(resultado["wtns_forjado_hex"])
        self.assertEqual(hashlib.sha256(datos).hexdigest(),
                         resultado["wtns_forjado_sha256"])

    def test_vulnerable_hilbert_y_jacobiano(self):
        resultado = self.fixtures["is_zero_vulnerable_bn254"]["resultado"]
        self.assertEqual(resultado["dimension_krull"], 0)
        self.assertEqual(resultado["multiplicidad"], 2)
        self.assertEqual(resultado["jacobiano"]["rango"], 1)

    def test_blindado_clasificacion(self):
        resultado = self.fixtures["is_zero_blindado_binario_bn254"][
            "resultado"]
        self.assertEqual(resultado["clasificacion"], "seguro_unico")
        self.assertFalse(resultado["ambiguedad_de_salida"])
        self.assertTrue(resultado["seguro"])

    def test_blindado_salida_unica(self):
        resultado = self.fixtures["is_zero_blindado_binario_bn254"][
            "resultado"]
        self.assertEqual(resultado["valores_salida"], [1])
        self.assertEqual(resultado["num_valores_salida"], 1)
        self.assertEqual(resultado["m_out_univariado"], [(P - 1) % P, 1])
        self.assertEqual(resultado["dimension_krull"], 1)
        self.assertEqual(resultado["multiplicidad"], 1)

    def test_blindado_sin_forja(self):
        resultado = self.fixtures["is_zero_blindado_binario_bn254"][
            "resultado"]
        self.assertIsNone(resultado["testigo_forjado"])
        self.assertIsNone(resultado["wtns_forjado_hex"])
        self.assertEqual(resultado["num_testigos_forjados"], 0)

    def test_witness_original_valido(self):
        for fixture in self.fixtures.values():
            resultado = fixture["resultado"]
            self.assertTrue(resultado["testigo_valido"])
            self.assertEqual(resultado["witness_original"],
                             fixture["testigo"])

    def test_nombre_de_salida(self):
        for fixture in self.fixtures.values():
            self.assertEqual(fixture["resultado"]["nombre_salida"], "out")
            self.assertEqual(fixture["resultado"]["variables_publicas"], [2])

    def test_api_rechaza_r1cs_corrupto(self):
        fixture = self.fixtures["is_zero_vulnerable_bn254"]
        corrupto = bytes([fixture["r1cs"][0] ^ 1]) + fixture["r1cs"][1:]
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_r1cs_binario(
                corrupto, fixture["sym"].encode("utf-8"),
                fixture["wtns"], "out", ["in"])

    def test_api_rechaza_wtns_corrupto(self):
        fixture = self.fixtures["is_zero_vulnerable_bn254"]
        corrupto = bytes([fixture["wtns"][0] ^ 1]) + fixture["wtns"][1:]
        with self.assertRaises(FormatoWtnsInvalido):
            auditar_r1cs_binario(
                fixture["r1cs"], fixture["sym"].encode("utf-8"),
                corrupto, "out", ["in"])

    def test_api_rechaza_testigo_que_no_satisface(self):
        fixture = self.fixtures["is_zero_vulnerable_bn254"]
        malo = serializar_wtns(
            P, fixture["binario"]["field_size"], [1, 1, 1])
        with self.assertRaises(FormatoWtnsInvalido):
            auditar_r1cs_binario(
                fixture["r1cs"], fixture["sym"].encode("utf-8"),
                malo, "out", ["in"])

    def test_api_rechaza_salida_fuera_de_rango(self):
        fixture = self.fixtures["is_zero_vulnerable_bn254"]
        with self.assertRaises(FormatoR1CSInvalido):
            auditar_r1cs_binario(
                fixture["r1cs"], fixture["sym"].encode("utf-8"),
                fixture["wtns"], 99, ["in"])

    def test_api_determinista(self):
        fixture = self.fixtures["is_zero_vulnerable_bn254"]
        primero = auditar_r1cs_binario(
            fixture["r1cs"], fixture["sym"].encode("utf-8"),
            fixture["wtns"], "out", ["in"])
        segundo = auditar_r1cs_binario(
            fixture["r1cs"], fixture["sym"].encode("utf-8"),
            fixture["wtns"], "out", ["in"])
        self.assertEqual(primero, segundo)

    def test_sin_float(self):
        for fixture in self.fixtures.values():
            self.assertTrue(_sin_float(fixture["resultado"]))


class TestCLIAuditarR1CSV12(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixtures = {}
        for blindado, nombre in (
                (False, "vuln"), (True, "blind")):
            binario, simbolos, testigo = gadget_is_zero(blindado)
            cls.fixtures[nombre] = {
                "r1cs": serializar_r1cs(binario),
                "sym": serializar_sym(simbolos),
                "wtns": serializar_wtns(
                    P, binario["field_size"], testigo),
            }

    def _escribir(self, directorio, nombre):
        fixture = self.fixtures[nombre]
        rutas = {
            "r1cs": os.path.join(directorio, nombre + ".r1cs"),
            "sym": os.path.join(directorio, nombre + ".sym"),
            "wtns": os.path.join(directorio, nombre + ".wtns"),
            "forjado": os.path.join(directorio, nombre + ".forjado.wtns"),
        }
        with open(rutas["r1cs"], "wb") as f:
            f.write(fixture["r1cs"])
        with open(rutas["sym"], "wb") as f:
            f.write(fixture["sym"].encode("utf-8"))
        with open(rutas["wtns"], "wb") as f:
            f.write(fixture["wtns"])
        return rutas

    def test_vulnerable_rc_2(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "vuln")
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "out",
                 "--publicas", "in"], temporal)
            self.assertEqual(rc, 2, salida)
            self.assertIn("vulnerable_forjable", salida)

    def test_vulnerable_json(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "vuln")
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "out",
                 "--publicas", "in", "--json"], temporal)
            self.assertEqual(rc, 2, salida)
            resumen = json.loads(salida)
            self.assertEqual(resumen["clasificacion"],
                             "vulnerable_forjable")
            self.assertEqual(resumen["valores_salida"], [0, 1])
            self.assertEqual(resumen["testigo_forjado"], [1, 0, 0])
            self.assertTrue(resumen["forjado_reparsea"])
            self.assertTrue(resumen["forjado_satisface_r1cs"])

    def test_vulnerable_forja_archivo(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "vuln")
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "1",
                 "--publicas", "2", "--forjar-wtns", rutas["forjado"]],
                temporal)
            self.assertEqual(rc, 2, salida)
            self.assertTrue(os.path.isfile(rutas["forjado"]))
            with open(rutas["forjado"], "rb") as f:
                datos = f.read()
            forjado = parsear_wtns(datos)
            self.assertEqual(forjado["witness"], [1, 0, 0])
            self.assertEqual(forjado["n_witness"], 3)

    def test_blindado_rc_0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "blind")
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "out",
                 "--publicas", "in"], temporal)
            self.assertEqual(rc, 0, salida)
            self.assertIn("seguro_unico", salida)

    def test_blindado_json(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "blind")
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "out",
                 "--publicas", "in", "--json"], temporal)
            self.assertEqual(rc, 0, salida)
            resumen = json.loads(salida)
            self.assertEqual(resumen["clasificacion"], "seguro_unico")
            self.assertEqual(resumen["valores_salida"], [1])
            self.assertIsNone(resumen["testigo_forjado"])
            self.assertEqual(resumen["num_testigos_forjados"], 0)

    def test_blindado_no_forja(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "blind")
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "out",
                 "--forjar-wtns", rutas["forjado"]], temporal)
            self.assertEqual(rc, 0, salida)
            self.assertFalse(os.path.exists(rutas["forjado"]))

    def test_rechaza_r1cs_byte_mutado(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "vuln")
            with open(rutas["r1cs"], "rb") as f:
                datos = f.read()
            mutado = bytes([datos[0] ^ 1]) + datos[1:]
            self.assertEqual(
                sum(a != b for a, b in zip(datos, mutado)), 1)
            with open(rutas["r1cs"], "wb") as f:
                f.write(mutado)
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "out"], temporal)
            self.assertEqual(rc, 1, salida)

    def test_rechaza_wtns_byte_mutado(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "vuln")
            with open(rutas["wtns"], "rb") as f:
                datos = f.read()
            mutado = bytes([datos[0] ^ 1]) + datos[1:]
            self.assertEqual(
                sum(a != b for a, b in zip(datos, mutado)), 1)
            with open(rutas["wtns"], "wb") as f:
                f.write(mutado)
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "out"], temporal)
            self.assertEqual(rc, 1, salida)

    def test_rechaza_sym_corrupto(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "vuln")
            with open(rutas["sym"], "w", encoding="utf-8") as f:
                f.write("esto no es un .sym\n")
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "out"], temporal)
            self.assertEqual(rc, 1, salida)

    def test_rechaza_salida_desconocida(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "vuln")
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida", "nada"], temporal)
            self.assertEqual(rc, 1, salida)

    def test_rechaza_ruta_inexistente(self):
        with tempfile.TemporaryDirectory() as temporal:
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", os.path.join(temporal, "nada.r1cs"),
                 "--wtns", os.path.join(temporal, "nada.wtns"),
                 "--salida", "out"], temporal)
            self.assertEqual(rc, 1, salida)

    def test_rechaza_wtns_inexistente(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, "vuln")
            rc, salida = _ejecutar_cli(
                ["--auditar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", os.path.join(temporal, "nada.wtns"),
                 "--salida", "out"], temporal)
            self.assertEqual(rc, 1, salida)


class TestReciboV12(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.11.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v211")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_secciones_nuevas_presentes(self):
        for seccion in ("koszul", "fibra_noether", "auditoria_binaria"):
            self.assertIn(seccion, self.recibo)
        self.assertEqual({e["nombre"] for e in self.recibo["koszul"]},
                         NOMBRES_KOSZUL)
        self.assertEqual(
            {e["nombre"] for e in self.recibo["fibra_noether"]},
            NOMBRES_FIBRA_NOETHER)
        self.assertEqual(
            {e["nombre"] for e in self.recibo["auditoria_binaria"]},
            {"is_zero_vulnerable_bn254",
             "is_zero_blindado_binario_bn254"})

    def test_secciones_coinciden_con_construccion(self):
        declarado = {e["nombre"]: e["resultado"]
                     for e in self.recibo["koszul"]}
        referencia = {e["nombre"]: e["resultado"]
                      for e in construir_koszul()}
        self.assertEqual(declarado, referencia)
        declarado = {e["nombre"]: e["resultado"]
                     for e in self.recibo["fibra_noether"]}
        referencia = {e["nombre"]: e["resultado"]
                      for e in construir_fibra_noether()}
        self.assertEqual(declarado, referencia)

    def test_conserva_las_secciones_anteriores(self):
        for seccion in ("casos", "algebra", "nullstellensatz", "hensel",
                        "hensel_multivariado", "implicacion",
                        "obstruccion_p_adica", "circuitos_binarios",
                        "stickelberger", "eliminacion", "jacobson",
                        "equivalencia", "saturacion", "hilbert", "radical",
                        "sizigias", "primaria", "resolucion", "poda_binaria"):
            self.assertIn(seccion, self.recibo)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_construccion_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

    def test_mutacion_koszul_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["koszul"]
                       if e["nombre"] == "no_koszul_bn254")
        entrada["resultado"]["dim_h1_koszul"] = 0
        recibo = sellar(recibo)
        self.assertTrue(any("koszul" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_fibra_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["fibra_noether"]
                       if e["nombre"] == "mux1_aritmetico_fibra_bn254")
        entrada["resultado"]["multiplicidad_fibra"] = 1
        recibo = sellar(recibo)
        self.assertTrue(any("fibra_noether" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_auditoria_binaria_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["auditoria_binaria"]
                       if e["nombre"] == "is_zero_vulnerable_bn254")
        entrada["resultado"]["testigo_forjado"] = [1, 1, 0]
        recibo = sellar(recibo)
        self.assertTrue(any("auditoria_binaria" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_wtns_forjado_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["auditoria_binaria"]
                       if e["nombre"] == "is_zero_vulnerable_bn254")
        hexadecimal = entrada["resultado"]["wtns_forjado_hex"]
        sustituto = "0" if hexadecimal[0] != "0" else "1"
        entrada["resultado"]["wtns_forjado_hex"] = (
            sustituto + hexadecimal[1:])
        recibo = sellar(recibo)
        self.assertTrue(any("auditoria_binaria" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_verificador_autonomo_acepta(self):
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(self.recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)

    def test_verificador_autonomo_rechaza_mutacion(self):
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            texto = json_canonico(self.recibo)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(texto)
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            marca = '"sha256": "'
            posicion = texto.find(marca) + len(marca)
            sustituto = "0" if texto[posicion] != "0" else "1"
            mutado = texto[:posicion] + sustituto + texto[posicion + 1:]
            self.assertEqual(
                sum(a != b for a, b in zip(texto, mutado)), 1)
            ruta_mutada = os.path.join(temporal, "mutado.json")
            with open(ruta_mutada, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(mutado)
            rc, salida = _ejecutar(ruta_verificador, ruta_mutada)
            self.assertEqual(rc, 1, salida)
            self.assertIn("sha256", salida)

    def _verificar_como(self, recibo):
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            return _ejecutar(ruta_verificador, ruta_recibo)

    def test_recibo_v11_compatible(self):
        actual = self.recibo
        v11 = dict(actual)
        for seccion in ("koszul", "fibra_noether", "auditoria_binaria"):
            del v11[seccion]
        v11["esquema"] = "auditoria-circuitos-fp/recibo-v11"
        v11["version"] = "1.1.0"
        v11 = sellar(v11)
        self.assertNotIn("koszul", v11)
        rc, salida = self._verificar_como(v11)
        self.assertEqual(rc, 0, salida)

    def test_recibo_v10_compatible(self):
        actual = self.recibo
        v10 = {
            "esquema": "auditoria-circuitos-fp/recibo-v10",
            "version": "1.0.0",
            "p": actual["p"],
            "casos": actual["casos"],
            "algebra": actual["algebra"],
            "nullstellensatz": actual["nullstellensatz"],
            "hensel": actual["hensel"],
            "hensel_multivariado": actual["hensel_multivariado"],
            "implicacion": actual["implicacion"],
            "obstruccion_p_adica": actual["obstruccion_p_adica"],
            "circuitos_binarios": actual["circuitos_binarios"],
            "stickelberger": actual["stickelberger"],
            "eliminacion": actual["eliminacion"],
            "jacobson": actual["jacobson"],
            "equivalencia": actual["equivalencia"],
            "saturacion": actual["saturacion"],
            "hilbert": actual["hilbert"],
            "radical": actual["radical"],
            "sizigias": actual["sizigias"],
        }
        v10 = sellar(v10)
        self.assertNotIn("primaria", v10)
        rc, salida = self._verificar_como(v10)
        self.assertEqual(rc, 0, salida)


if __name__ == "__main__":
    unittest.main()
