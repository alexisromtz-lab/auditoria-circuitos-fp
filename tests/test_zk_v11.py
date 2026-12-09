"""Pruebas de H_ZK_21 (descomposicion primaria y Syz_2) y H_ZK_22.

Cubren la descomposicion primaria por la variable de salida con aditividad de
Hilbert-Samuel, la resolucion truncada con segundas sizigias reducidas y la
poda end-to-end de un ``.r1cs`` binario con testigo e invariantes.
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
    NOMBRES_PODA_BINARIA, NOMBRES_PRIMARIA, NOMBRES_RESOLUCION,
    _ideal_denso, construir_poda_binaria, construir_primaria,
    construir_resolucion, gadget_asignacion_lineal)
from auditoria_fp.nullstellensatz import (  # noqa: E402
    deserializar_polinomio, deserializar_sistema)
from auditoria_fp.polinomios import (  # noqa: E402
    buchberger, dividir, multiplicar_univariado, normalizar, sumar)
from auditoria_fp.primaria import (  # noqa: E402
    auditar_primaria, descomposicion_primaria)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FormatoR1CSInvalido, FormatoWtnsInvalido, parsear_r1cs, parsear_wtns,
    podar_r1cs_binario, serializar_r1cs, serializar_sym, serializar_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, verificar_recibo)
from auditoria_fp.sizigias import (  # noqa: E402
    sizigias_ideales, sizigias_segundo_orden)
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


def _sumar(f, g, p):
    h = dict(f)
    for m, c in g.items():
        h[m] = (h.get(m, 0) + c) % p
        if not h[m]:
            del h[m]
    return h


def _multiplicar(f, g, p):
    h = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            h[m] = (h.get(m, 0) + c1 * c2) % p
    return {m: c for m, c in h.items() if c}


def _evaluar(f, testigo, p):
    total = 0
    for monomio, coef in f.items():
        valor = coef % p
        for variable, exponente in enumerate(monomio):
            if exponente:
                valor = (valor
                         * pow(testigo[variable] % p, exponente, p)) % p
        total = (total + valor) % p
    return total


def _restriccion_a_polinomio(restriccion, n_wires, p):
    def combinacion(terminos):
        f = {}
        for wire, coef in terminos:
            monomio = [0] * n_wires
            monomio[wire] = 1
            clave = tuple(monomio)
            f[clave] = (f.get(clave, 0) + coef) % p
        return {m: c for m, c in f.items() if c}

    A = combinacion(restriccion["A"])
    B = combinacion(restriccion["B"])
    C = combinacion(restriccion["C"])
    producto = _multiplicar(A, B, p)
    return _sumar(producto, {m: (p - c) % p for m, c in C.items()}, p)


class TestPrimariaV11(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entradas = {entrada["nombre"]: entrada
                        for entrada in construir_primaria()}
        cls.casos = {nombre: entrada["resultado"]
                     for nombre, entrada in cls.entradas.items()}

    def test_nombres_registrados(self):
        self.assertEqual(set(self.casos), NOMBRES_PRIMARIA)
        self.assertEqual(NOMBRES_PRIMARIA,
                         {"raiz_doble_nilpotente_bn254",
                          "bifurcacion_semisimple_bn254"})

    def test_bifurcacion_dos_componentes_reducidas(self):
        resultado = self.casos["bifurcacion_semisimple_bn254"]
        self.assertEqual(len(resultado["componentes"]), 2)
        self.assertEqual([c["multiplicidad"] for c in
                          resultado["componentes"]], [1, 1])
        self.assertEqual([c["raiz"] for c in resultado["componentes"]],
                         [0, 1])
        self.assertTrue(all(c["multiplicidad_radical"] == 1
                            for c in resultado["componentes"]))

    def test_raiz_doble_una_componente_no_reducida(self):
        resultado = self.casos["raiz_doble_nilpotente_bn254"]
        self.assertEqual(len(resultado["componentes"]), 1)
        componente = resultado["componentes"][0]
        self.assertEqual(componente["raiz"], 1)
        self.assertEqual(componente["multiplicidad"], 2)
        self.assertEqual(componente["multiplicidad_radical"], 1)

    def test_aditividad_global(self):
        for nombre, resultado in self.casos.items():
            aditividad = resultado["aditividad"]
            self.assertTrue(aditividad["suma_igual_global"], nombre)
            self.assertEqual(
                aditividad["suma_multiplicidades"],
                aditividad["multiplicidad_global"], nombre)
            self.assertEqual(
                aditividad["suma_multiplicidades"],
                sum(aditividad["multiplicidades_componentes"]), nombre)
            self.assertEqual(
                aditividad["suma_multiplicidades_radicales"],
                len(resultado["componentes"]), nombre)
        self.assertEqual(
            self.casos["bifurcacion_semisimple_bn254"]["aditividad"][
                "suma_multiplicidades"], 2)
        self.assertEqual(
            self.casos["raiz_doble_nilpotente_bn254"]["aditividad"][
                "suma_multiplicidades"], 2)

    def test_componentes_son_I_mas_la_potencia(self):
        for nombre, resultado in self.casos.items():
            generadores = deserializar_sistema(resultado["generadores"], P)
            for componente in resultado["componentes"]:
                declarados = deserializar_sistema(
                    componente["generadores"], P)
                self.assertEqual(declarados[:len(generadores)],
                                 [normalizar(g, P) for g in generadores])
                factor = deserializar_polinomio(componente["factor"], P)
                self.assertEqual(declarados[-1], normalizar(factor, P))

    def test_minimo_y_factorizacion(self):
        for nombre, resultado in self.casos.items():
            minimo = resultado["minimo_salida"]
            self.assertEqual(minimo["grado"],
                             len(minimo["coeficientes"]) - 1)
            producto = [1]
            for factor in minimo["factorizacion"]:
                producto = multiplicar_univariado(
                    producto, factor["polinomio"], P)
            producto = multiplicar_univariado(
                producto, minimo["q0"], P)
            self.assertEqual([c % P for c in producto],
                             [c % P for c in minimo["coeficientes"]])

    def test_interseccion_reconstruye_el_ideal(self):
        for nombre, resultado in self.casos.items():
            generadores = deserializar_sistema(resultado["generadores"], P)
            base = deserializar_sistema(
                resultado["interseccion"]["base"], P)
            self.assertEqual(base, buchberger(generadores, P))
            self.assertTrue(resultado["interseccion"]["base_igual_a_I"])
            self.assertTrue(resultado["interseccion"]["doble_inclusion"])

    def test_cofactores_de_la_interseccion(self):
        for nombre, resultado in self.casos.items():
            generadores = deserializar_sistema(resultado["generadores"], P)
            G = buchberger(generadores, P)
            registros = resultado["interseccion"][
                "cofactores_interseccion_en_I"]
            self.assertEqual(len(registros), len(G))
            for registro in registros:
                h = deserializar_polinomio(registro["polinomio"], P)
                cofactores = [deserializar_polinomio(c, P)
                              for c in registro["cofactores"]]
                self.assertEqual(len(cofactores), len(generadores))
                total = {}
                for factor, coef in zip(generadores, cofactores):
                    total = _sumar(total, _multiplicar(factor, coef, P), P)
                self.assertEqual(total, normalizar(h, P))
                self.assertTrue(registro["identidad_verificada"])
                self.assertEqual(dividir(h, G, P)[1], {})

    def test_radical_idempotente_por_componente(self):
        for nombre, resultado in self.casos.items():
            for componente in resultado["componentes"]:
                self.assertTrue(
                    componente["radical"]["radical_idempotente"], nombre)

    def test_hilbert_coincide_con_las_multiplicidades(self):
        for nombre, resultado in self.casos.items():
            for componente in resultado["componentes"]:
                self.assertEqual(componente["multiplicidad"],
                                 componente["hilbert"]["multiplicidad"])
                self.assertEqual(
                    componente["multiplicidad_radical"],
                    componente["hilbert_radical"]["multiplicidad"])
            self.assertEqual(
                resultado["hilbert_global"]["multiplicidad"],
                resultado["aditividad"]["multiplicidad_global"])

    def test_api_directa_raiz_doble(self):
        generador = {(2,): 1, (1,): (P - 2) % P, (0,): 1}
        salida = descomposicion_primaria([generador], 1, 0, P)
        self.assertEqual(salida["variable_salida"], 0)
        self.assertEqual(len(salida["componentes"]), 1)
        self.assertEqual(salida["componentes"][0]["multiplicidad"], 2)
        self.assertTrue(salida["aditividad"]["suma_igual_global"])

    def test_api_directa_bifurcacion(self):
        x0 = {(1, 0): 1}
        x1 = {(0, 1): 1}
        cuadratica = {(0, 2): 1, (0, 1): (P - 1) % P}
        generadores = [_sumar(x0, {m: (P - c) % P
                                   for m, c in x1.items()}, P), cuadratica]
        salida = auditar_primaria(generadores, 2, P, 0)
        self.assertEqual(len(salida["componentes"]), 2)
        self.assertEqual(salida["aditividad"]["multiplicidades_componentes"],
                         [1, 1])
        self.assertEqual(salida["dimension_krull"], 0)

    def test_rechaza_salida_sin_polinomio_minimo(self):
        with self.assertRaises(ValueError):
            descomposicion_primaria([{(0, 1): 1}], 2, 0, P)

    def test_rechaza_factor_no_descompuesto(self):
        with self.assertRaises(ValueError):
            descomposicion_primaria([{(2,): 1, (0,): 1}], 1, 0, 3)

    def test_rechaza_variable_de_salida_invalida(self):
        with self.assertRaises(ValueError):
            descomposicion_primaria([{(2,): 1, (1,): (P - 1) % P}], 1, 1, P)

    def test_sin_float(self):
        for resultado in self.casos.values():
            self.assertTrue(_sin_float(resultado))


class TestResolucionV11(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entradas = {entrada["nombre"]: entrada
                        for entrada in construir_resolucion()}
        cls.casos = {nombre: entrada["resultado"]
                     for nombre, entrada in cls.entradas.items()}

    def test_nombres_registrados(self):
        self.assertEqual(set(self.casos), NOMBRES_RESOLUCION)
        self.assertEqual(NOMBRES_RESOLUCION,
                         {"num2bits3_redundante_bn254",
                          "mux1_redundante_bn254"})

    def test_recuentos_esperados(self):
        num = self.casos["num2bits3_redundante_bn254"]
        self.assertEqual(num["numero_primero"], 3)
        self.assertEqual(num["total_bruto"], 4)
        self.assertEqual(num["total_reducido"], 4)
        mux = self.casos["mux1_redundante_bn254"]
        self.assertEqual(mux["numero_primero"], 13)
        self.assertEqual(mux["total_bruto"], 37)
        self.assertEqual(mux["total_reducido"], 36)

    def test_estructura_de_resolucion_truncada(self):
        for nombre, resultado in self.casos.items():
            self.assertEqual(resultado["tipo"], "resolucion_truncada")
            self.assertTrue(resultado["complejo_truncado"], nombre)
            self.assertTrue(resultado["segundo_orden_nulo"], nombre)
            self.assertTrue(resultado["reduccion_no_aumenta"], nombre)
            self.assertEqual(resultado["numero_bloques"],
                             len(resultado["bloques"]))
            self.assertEqual(resultado["numero_primero"],
                             len(resultado["primero"]["sizigias"]))

    def test_segundas_sizigias_anulan_a_las_primeras(self):
        for nombre, resultado in self.casos.items():
            primero = resultado["primero"]["sizigias"]
            for bloque in resultado["bloques"]:
                indice = bloque["indice_primera"]
                coefs_primera = [deserializar_polinomio(c, P)
                                 for c in primero[indice]["coeficientes"]]
                posiciones = bloque["posiciones"]
                self.assertEqual(
                    posiciones,
                    [i for i, c in enumerate(coefs_primera) if c])
                componentes = deserializar_sistema(
                    bloque["componentes"], P)
                self.assertEqual(len(componentes), len(posiciones))
                for posicion, componente in zip(posiciones, componentes):
                    self.assertEqual(
                        normalizar(coefs_primera[posicion], P),
                        normalizar(componente, P))
                for registros, objetivo in (
                        (bloque["bruto"], componentes),
                        (bloque["reducido"],
                         [componentes[i] for i in
                          bloque.get("poda", {}).get("indices_activos",
                                                     range(len(componentes)))])):
                    for registro in registros:
                        segundo = [deserializar_polinomio(c, P)
                                   for c in registro["coeficientes"]]
                        self.assertEqual(len(segundo), len(objetivo))
                        total = {}
                        for factor, coef in zip(objetivo, segundo):
                            total = _sumar(
                                total, _multiplicar(factor, coef, P), P)
                        self.assertEqual(total, {})
                        self.assertTrue(registro["producto_nulo"])

    def test_bloques_marcan_anulacion(self):
        for nombre, resultado in self.casos.items():
            for bloque in resultado["bloques"]:
                self.assertTrue(bloque["segundo_orden_nulo"], nombre)
                self.assertEqual(bloque["numero_bruto"],
                                 len(bloque["bruto"]))
                self.assertEqual(bloque["numero_reducido"],
                                 len(bloque["reducido"]))
                self.assertLessEqual(bloque["numero_reducido"],
                                     bloque["numero_bruto"])

    def test_poda_de_componentes_conserva_el_ideal(self):
        for nombre, resultado in self.casos.items():
            for bloque in resultado["bloques"]:
                if "poda" not in bloque:
                    continue
                self.assertTrue(bloque["poda"]["ideal_igual"], nombre)
                self.assertEqual(bloque["poda"]["m"],
                                 bloque["m_componentes"])
                self.assertEqual(bloque["poda"]["m_reducido"],
                                 bloque["m_reducido"])

    def test_el_mux_reduce_una_relacion(self):
        mux = self.casos["mux1_redundante_bn254"]
        self.assertEqual(mux["total_bruto"] - mux["total_reducido"], 1)
        self.assertTrue(any(bloque["numero_reducido"]
                            < bloque["numero_bruto"]
                            for bloque in mux["bloques"]))

    def test_api_directa(self):
        caso = self.casos["num2bits3_redundante_bn254"]
        generadores = deserializar_sistema(caso["generadores"], P)
        salida = sizigias_segundo_orden(generadores, caso["k"], P)
        self.assertEqual(salida["total_bruto"], caso["total_bruto"])
        self.assertEqual(salida["total_reducido"], caso["total_reducido"])
        self.assertTrue(salida["segundo_orden_nulo"])
        primera = sizigias_ideales(generadores, caso["k"], P)
        self.assertEqual(primera["numero_sizigias"],
                         salida["numero_primero"])

    def test_reduccion_no_aumenta(self):
        for resultado in self.casos.values():
            self.assertLessEqual(resultado["total_reducido"],
                                 resultado["total_bruto"])

    def test_sin_float(self):
        for resultado in self.casos.values():
            self.assertTrue(_sin_float(resultado))


class TestPodaBinariaV11(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.poda = construir_poda_binaria()
        cls.binario, cls.simbolos, cls.testigo = gadget_asignacion_lineal()
        cls.r1cs = serializar_r1cs(cls.binario)
        cls.sym = serializar_sym(cls.simbolos)
        cls.wtns = serializar_wtns(P, cls.binario["field_size"], cls.testigo)

    def test_nombre_y_recuentos(self):
        self.assertIn(self.poda["nombre"], NOMBRES_PODA_BINARIA)
        self.assertEqual(self.poda["m_antes"], 5)
        self.assertEqual(self.poda["m_despues"], 4)
        self.assertEqual(self.poda["indices_activos"], [0, 1, 2, 3])
        self.assertEqual([r["indice"] for r in self.poda["eliminados"]], [4])

    def test_ideal_y_hilbert_se_conservan(self):
        self.assertTrue(self.poda["ideal_igual"])
        self.assertTrue(self.poda["hilbert_igual"])
        self.assertTrue(self.poda["multiplicidad_igual"])
        self.assertEqual(self.poda["multiplicidad"], 1)
        self.assertEqual(self.poda["hilbert_original"]["multiplicidad"],
                         self.poda["hilbert_podado"]["multiplicidad"])
        self.assertEqual(
            self.poda["hilbert_original"]["hilbert_polynomial"],
            self.poda["hilbert_podado"]["hilbert_polynomial"])

    def test_testigo_satisface_ambos_sistemas(self):
        self.assertTrue(self.poda["testigo_original_valido"])
        self.assertTrue(self.poda["testigo_podado_valido"])
        for clave in ("sistema_original", "sistema_podado"):
            for generador in deserializar_sistema(self.poda[clave], P):
                self.assertEqual(
                    _evaluar(generador, self.poda["testigo"], P), 0)

    def test_frontera_equivalente(self):
        self.assertTrue(self.poda["frontera_equivalente"])
        self.assertTrue(
            self.poda["equivalencia_frontera"]["equivalentes"])
        self.assertEqual(
            self.poda["equivalencia_frontera"]["internas"], [0])

    def test_r1cs_podado_reparsea(self):
        datos = bytes.fromhex(self.poda["r1cs_podado_hex"])
        podado = parsear_r1cs(datos)
        self.assertEqual(podado["n_constraints"], 4)
        self.assertEqual(podado["n_wires"], self.poda["n_wires"])
        self.assertEqual(podado["wire2label"],
                         self.poda["r1cs_podado_parseado"]["wire2label"])
        self.assertEqual(
            self.poda["r1cs_podado_sha256"],
            parsear_r1cs(datos)["sha256"])

    def test_sistema_podado_coincide_con_el_r1cs(self):
        podado = parsear_r1cs(bytes.fromhex(self.poda["r1cs_podado_hex"]))
        esperado = [_restriccion_a_polinomio(
            restriccion, podado["n_wires"], P)
            for restriccion in podado["restricciones"]]
        declarado = deserializar_sistema(self.poda["sistema_podado"], P)
        self.assertEqual(declarado[1:],
                         [normalizar(f, P) for f in esperado])

    def test_cofactores_de_los_eliminados(self):
        generadores = deserializar_sistema(self.poda["sistema_original"], P)[1:]
        for registro in self.poda["eliminados"]:
            h = deserializar_polinomio(registro["polinomio"], P)
            cofactores = [deserializar_polinomio(c, P)
                          for c in registro["cofactores"]]
            self.assertEqual(len(cofactores), len(generadores))
            total = {}
            for factor, coef in zip(generadores, cofactores):
                total = _sumar(total, _multiplicar(factor, coef, P), P)
            self.assertEqual(total, normalizar(h, P))
            self.assertTrue(registro["identidad_verificada"])

    def test_api_directa_determinista(self):
        uno = podar_r1cs_binario(self.r1cs, self.sym, self.wtns)
        dos = podar_r1cs_binario(self.r1cs, self.sym, self.wtns)
        self.assertEqual(uno["r1cs_podado_sha256"],
                         dos["r1cs_podado_sha256"])
        self.assertEqual(uno["r1cs_podado_bytes"],
                         dos["r1cs_podado_bytes"])
        self.assertEqual(uno["m_antes"], 5)
        self.assertEqual(uno["m_despues"], 4)

    def test_api_directa_sin_testigo(self):
        salida = podar_r1cs_binario(self.r1cs, self.sym)
        self.assertIsNone(salida["testigo"])
        self.assertTrue(salida["ideal_igual"])
        self.assertIsNone(salida["testigo_original_valido"])

    def test_api_directa_rechaza_testigo_invalido(self):
        wtns_malo = serializar_wtns(
            P, self.binario["field_size"], [1, 3] + self.testigo[2:])
        with self.assertRaises(FormatoWtnsInvalido):
            podar_r1cs_binario(self.r1cs, self.sym, wtns_malo)

    def test_api_directa_rechaza_r1cs_corrupto(self):
        corrupto = b"r1cX" + self.r1cs[4:]
        with self.assertRaises(FormatoR1CSInvalido):
            podar_r1cs_binario(corrupto, self.sym, self.wtns)

    def test_api_directa_rechaza_sym_corrupto(self):
        with self.assertRaises(ValueError):
            podar_r1cs_binario(self.r1cs, b"no-es-sym", self.wtns)

    def test_parseo_del_testigo(self):
        wtns = parsear_wtns(self.wtns)
        self.assertEqual(wtns["witness"], self.testigo)
        self.assertEqual(wtns["p"], P)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.poda))


class TestCLIPodaBinariaV11(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.binario, cls.simbolos, cls.testigo = gadget_asignacion_lineal()
        cls.r1cs = serializar_r1cs(cls.binario)
        cls.sym = serializar_sym(cls.simbolos)
        cls.wtns = serializar_wtns(P, cls.binario["field_size"], cls.testigo)

    def _escribir_fixture(self, directorio):
        rutas = {
            "r1cs": os.path.join(directorio, "circuito.r1cs"),
            "sym": os.path.join(directorio, "circuito.sym"),
            "wtns": os.path.join(directorio, "circuito.wtns"),
        }
        with open(rutas["r1cs"], "wb") as f:
            f.write(self.r1cs)
        with open(rutas["sym"], "wb") as f:
            f.write(self.sym.encode("utf-8"))
        with open(rutas["wtns"], "wb") as f:
            f.write(self.wtns)
        return rutas

    def test_poda_con_json(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_fixture(temporal)
            rc, salida = _ejecutar_cli(
                ["--podar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--json"], temporal)
            self.assertEqual(rc, 0, salida)
            resumen = json.loads(salida)
            self.assertEqual(resumen["m_antes"], 5)
            self.assertEqual(resumen["m_despues"], 4)
            self.assertTrue(resumen["ideal_igual"])
            self.assertTrue(resumen["hilbert_igual"])
            self.assertTrue(resumen["frontera_equivalente"])

    def test_poda_escribe_salida_identica(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_fixture(temporal)
            salida_ruta = os.path.join(temporal, "podado.r1cs")
            rc, salida = _ejecutar_cli(
                ["--podar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida-r1cs", salida_ruta],
                temporal)
            self.assertEqual(rc, 0, salida)
            with open(salida_ruta, "rb") as f:
                datos = f.read()
            directo = podar_r1cs_binario(
                self.r1cs, self.sym, self.wtns)["r1cs_podado_bytes"]
            self.assertEqual(datos, directo)
            self.assertEqual(parsear_r1cs(datos)["n_constraints"], 4)

    def test_rechaza_testigo_invalido(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_fixture(temporal)
            with open(rutas["wtns"], "wb") as f:
                f.write(serializar_wtns(
                    P, self.binario["field_size"], [1, 3] + self.testigo[2:]))
            rc, salida = _ejecutar_cli(
                ["--podar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_rechaza_r1cs_con_un_byte_mutado(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_fixture(temporal)
            with open(rutas["r1cs"], "rb") as f:
                datos = f.read()
            mutado = bytes([datos[0] ^ 1]) + datos[1:]
            self.assertEqual(
                sum(a != b for a, b in zip(datos, mutado)), 1)
            with open(rutas["r1cs"], "wb") as f:
                f.write(mutado)
            rc, salida = _ejecutar_cli(
                ["--podar-r1cs", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)
            self.assertIn("RC 1", salida)

    def test_rechaza_r1cs_truncado(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_fixture(temporal)
            with open(rutas["r1cs"], "wb") as f:
                f.write(self.r1cs[:-1])
            rc, salida = _ejecutar_cli(
                ["--podar-r1cs", rutas["r1cs"], "--sym", rutas["sym"]],
                temporal)
            self.assertEqual(rc, 1, salida)

    def test_rechaza_ruta_inexistente(self):
        with tempfile.TemporaryDirectory() as temporal:
            rc, salida = _ejecutar_cli(
                ["--podar-r1cs", os.path.join(temporal, "nada.r1cs")],
                temporal)
            self.assertEqual(rc, 1, salida)


class TestReciboV11(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.15.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v215")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_secciones_nuevas_presentes(self):
        for seccion in ("primaria", "resolucion", "poda_binaria"):
            self.assertIn(seccion, self.recibo)
        self.assertEqual({e["nombre"] for e in self.recibo["primaria"]},
                         NOMBRES_PRIMARIA)
        self.assertEqual({e["nombre"] for e in self.recibo["resolucion"]},
                         NOMBRES_RESOLUCION)
        self.assertEqual(self.recibo["poda_binaria"]["nombre"],
                         next(iter(NOMBRES_PODA_BINARIA)))

    def test_secciones_coinciden_con_construccion(self):
        for seccion, constructor in (
                ("primaria", construir_primaria),
                ("resolucion", construir_resolucion),
                ("poda_binaria", construir_poda_binaria)):
            directo = constructor()
            if isinstance(directo, list):
                declarado = {e["nombre"]: e["resultado"]
                             for e in self.recibo[seccion]}
                referencia = {e["nombre"]: e["resultado"] for e in directo}
                self.assertEqual(declarado, referencia, seccion)
            else:
                self.assertEqual(self.recibo[seccion], directo, seccion)

    def test_conserva_las_secciones_anteriores(self):
        for seccion in ("casos", "algebra", "nullstellensatz", "hensel",
                        "hensel_multivariado", "implicacion",
                        "obstruccion_p_adica", "circuitos_binarios",
                        "stickelberger", "eliminacion", "jacobson",
                        "equivalencia", "saturacion", "hilbert", "radical",
                        "sizigias"):
            self.assertIn(seccion, self.recibo)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_construccion_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

    def test_mutacion_primaria_resellada_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["primaria"]
                       if e["nombre"] == "raiz_doble_nilpotente_bn254")
        entrada["resultado"]["aditividad"]["suma_multiplicidades"] = 1
        recibo = sellar(recibo)
        self.assertTrue(any("primaria" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_resolucion_resellada_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["resolucion"]
                       if e["nombre"] == "num2bits3_redundante_bn254")
        entrada["resultado"]["total_bruto"] = 5
        recibo = sellar(recibo)
        self.assertTrue(any("resolucion" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_poda_resellada_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        recibo["poda_binaria"]["m_despues"] = 5
        recibo = sellar(recibo)
        self.assertTrue(any("poda_binaria" in fallo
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

    def test_recibo_v10_sigue_siendo_aceptado(self):
        actual = self.recibo
        v10 = sellar({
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
        })
        self.assertNotIn("primaria", v10)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(v10))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)


if __name__ == "__main__":
    unittest.main()
