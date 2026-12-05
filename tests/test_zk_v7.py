"""Pruebas de H_ZK_13 (Stickelberger) y H_ZK_14 (eliminacion) en v0.7.0."""

import json
import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.casos import (P_BN254, ideales_stickelberger_bn254,  # noqa: E402
                                pares_compuestos_bn254)
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_ELIMINACION, NOMBRES_STICKELBERGER,
    construir_eliminacion, construir_stickelberger)
from auditoria_fp.eliminacion import (  # noqa: E402
    certificado_unicidad_por_pares, especializar, ideal_eliminacion,
    solucion_completa)
from auditoria_fp.nullstellensatz import deserializar_polinomio  # noqa: E402
from auditoria_fp.polinomios import (multiplicar, normalizar,  # noqa: E402
                                     sumar)
from auditoria_fp.stickelberger import (  # noqa: E402
    auditar_stickelberger, certificado_krull, polinomio_minimo_matriz,
    raices_de_polinomio)


def _denso(k, terminos, p):
    f = {}
    for exponentes, coeficiente in terminos:
        clave = tuple(exponentes)
        f[clave] = (f.get(clave, 0) + coeficiente) % p
    return {m: c for m, c in f.items() if c}


def _evaluar(f, punto, p):
    total = 0
    for monomio, coeficiente in f.items():
        termino = coeficiente % p
        for valor, exponente in zip(punto, monomio):
            if exponente:
                termino = (termino * pow(valor, exponente, p)) % p
        total = (total + termino) % p
    return total


def _identidad(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def _matmul(A, B, p):
    d = len(A)
    C = [[0] * d for _ in range(d)]
    for i in range(d):
        for k in range(d):
            if not A[i][k] % p:
                continue
            for j in range(d):
                C[i][j] = (C[i][j] + A[i][k] * B[k][j]) % p
    return C


def _horner(coeficientes, M, p):
    d = len(M)
    R = [[0] * d for _ in range(d)]
    for coeficiente in reversed(coeficientes):
        R = _matmul(R, M, p)
        for i in range(d):
            R[i][i] = (R[i][i] + coeficiente) % p
    return R


def _generadores_stickelberger(caso):
    k = caso["k"]
    return [_denso(k, terminos, P_BN254)
            for terminos in caso["generadores"]]


class TestStickelberger(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.casos = {caso["nombre"]: caso
                     for caso in ideales_stickelberger_bn254()}
        cls.auditorias = {entrada["nombre"]: entrada["resultado"]
                          for entrada in construir_stickelberger()}

    def test_nombres_registrados(self):
        self.assertEqual(
            NOMBRES_STICKELBERGER,
            {"num2bits3_vulnerable_bn254", "less_than3_vulnerable_bn254",
             "maleabilidad_benigna_bn254", "ambiguedad_salida_bn254"})
        self.assertEqual(set(self.auditorias), NOMBRES_STICKELBERGER)

    def test_krull_num2bits_es_dos(self):
        resultado = self.auditorias["num2bits3_vulnerable_bn254"]
        self.assertEqual(resultado["estado"], "dimension_positiva")
        self.assertIsNone(resultado["dimension"])
        self.assertEqual(resultado["krull"]["dimension"], 2)
        self.assertEqual(resultado["krull"]["conjunto_maximal_libre"], [1, 2])
        self.assertTrue(resultado["krull"]["verificado"])

    def test_krull_less_than_es_dos(self):
        resultado = self.auditorias["less_than3_vulnerable_bn254"]
        self.assertEqual(resultado["estado"], "dimension_positiva")
        self.assertEqual(resultado["krull"]["dimension"], 2)
        self.assertEqual(resultado["krull"]["conjunto_maximal_libre"], [1, 2])

    def test_krull_certificado_directo(self):
        caso = self.casos["num2bits3_vulnerable_bn254"]
        certificado = certificado_krull(
            _generadores_stickelberger(caso), caso["k"], P_BN254)
        self.assertEqual(certificado["dimension"], 2)
        self.assertEqual(certificado["conjunto_articulacion_minimo"], [0])
        self.assertFalse(certificado["ideal_unitario"])
        libres = set(certificado["conjunto_maximal_libre"])
        for lm in certificado["monomios_principales"]:
            self.assertFalse(
                {i for i, e in enumerate(lm) if e}.issubset(libres))

    def test_krull_ideal_unitario(self):
        certificado = certificado_krull([{(0,): 1}], 1, 101)
        self.assertTrue(certificado["ideal_unitario"])
        self.assertEqual(certificado["dimension"], -1)
        self.assertEqual(certificado["conjunto_maximal_libre"], [])

    def test_maleabilidad_benigna(self):
        resultado = self.auditorias["maleabilidad_benigna_bn254"]
        self.assertEqual(resultado["estado"], "maleabilidad_benigna")
        self.assertEqual(resultado["dimension"], 8)
        self.assertTrue(resultado["conmutan"])
        self.assertEqual(resultado["salida_escalar"],
                         {"es_escalar": True, "constante": 0})

    def test_maleabilidad_benigna_minimo_de_salida(self):
        resultado = self.auditorias["maleabilidad_benigna_bn254"]
        salida = resultado["salida"]
        minimo = resultado["minimos"][salida]
        self.assertEqual(minimo["grado"], 1)
        self.assertEqual(minimo["coeficientes"], [0, 1])
        self.assertEqual(minimo["gcd_grado"], 1)
        self.assertEqual(minimo["raices"], [0])

    def test_maleabilidad_benigna_testigos(self):
        resultado = self.auditorias["maleabilidad_benigna_bn254"]
        generadores = _generadores_stickelberger(
            self.casos["maleabilidad_benigna_bn254"])
        testigos = resultado["testigos"]
        self.assertEqual(len(testigos), 2)
        self.assertTrue(resultado["testigos_verificados"])
        for testigo in testigos:
            self.assertEqual(_evaluar(generadores[0], testigo, P_BN254), 0)
            self.assertEqual(testigo[0], 0)
        self.assertNotEqual(testigos[0], testigos[1])

    def test_ambiguedad_de_salida(self):
        resultado = self.auditorias["ambiguedad_salida_bn254"]
        self.assertEqual(resultado["estado"], "ambiguedad_de_salida")
        self.assertEqual(resultado["dimension"], 8)
        self.assertFalse(resultado["salida_escalar"]["es_escalar"])
        self.assertIsNone(resultado["salida_escalar"]["constante"])

    def test_ambiguedad_minimo_de_salida(self):
        resultado = self.auditorias["ambiguedad_salida_bn254"]
        minimo = resultado["minimos"][resultado["salida"]]
        self.assertEqual(minimo["grado"], 8)
        self.assertEqual(minimo["gcd_grado"], 8)
        self.assertEqual(minimo["raices"], list(range(8)))

    def test_ambiguedad_testigos_separan_salida(self):
        resultado = self.auditorias["ambiguedad_salida_bn254"]
        generadores = _generadores_stickelberger(
            self.casos["ambiguedad_salida_bn254"])
        testigos = resultado["testigos"]
        self.assertTrue(resultado["testigos_verificados"])
        for testigo in testigos:
            for f in generadores:
                self.assertEqual(_evaluar(f, testigo, P_BN254), 0)
        salidas = [testigo[resultado["salida"]] for testigo in testigos]
        self.assertEqual(sorted(salidas), [0, 1])
        self.assertEqual(len(set(salidas)), 2)

    def test_matrices_conmutan(self):
        for nombre in ("maleabilidad_benigna_bn254",
                       "ambiguedad_salida_bn254"):
            resultado = self.auditorias[nombre]
            matrices = resultado["matrices"]
            self.assertEqual(len(matrices), resultado["k"])
            for i in range(len(matrices)):
                for j in range(i + 1, len(matrices)):
                    self.assertEqual(
                        _matmul(matrices[i], matrices[j], P_BN254),
                        _matmul(matrices[j], matrices[i], P_BN254))

    def test_minimos_anulan_las_matrices(self):
        resultado = self.auditorias["ambiguedad_salida_bn254"]
        d = resultado["dimension"]
        cero = [[0] * d for _ in range(d)]
        for j, minimo in enumerate(resultado["minimos"]):
            self.assertTrue(minimo["anula"])
            self.assertEqual(minimo["variable"], j)
            self.assertEqual(
                _horner(minimo["coeficientes"], resultado["matrices"][j],
                        P_BN254), cero)

    def test_minimo_de_salida_es_minimal(self):
        resultado = self.auditorias["ambiguedad_salida_bn254"]
        salida = resultado["salida"]
        M = resultado["matrices"][salida]
        d = len(M)
        potencias = [_identidad(d)]
        for _ in range(d - 1):
            potencias.append(_matmul(potencias[-1], M, P_BN254))

        def rango(filas):
            A = [list(fila) for fila in filas]
            fila = 0
            for columna in range(len(A[0])):
                pivote = next((i for i in range(fila, len(A))
                               if A[i][columna] % P_BN254), None)
                if pivote is None:
                    continue
                A[fila], A[pivote] = A[pivote], A[fila]
                inverso = pow(A[fila][columna], P_BN254 - 2, P_BN254)
                A[fila] = [(x * inverso) % P_BN254 for x in A[fila]]
                for i in range(len(A)):
                    if i != fila and A[i][columna] % P_BN254:
                        factor = A[i][columna]
                        A[i] = [(a - factor * b) % P_BN254
                                for a, b in zip(A[i], A[fila])]
                fila += 1
            return fila

        aplanadas = [[x for fila in P for x in fila] for P in potencias]
        self.assertEqual(rango(aplanadas),
                         resultado["minimos"][salida]["grado"])
        self.assertEqual(resultado["minimos"][salida]["grado"], 8)

    def test_determinismo(self):
        uno = auditar_stickelberger(
            _generadores_stickelberger(
                self.casos["ambiguedad_salida_bn254"]), 4, P_BN254, 0)
        dos = auditar_stickelberger(
            _generadores_stickelberger(
                self.casos["ambiguedad_salida_bn254"]), 4, P_BN254, 0)
        self.assertEqual(json.dumps(uno, sort_keys=True),
                         json.dumps(dos, sort_keys=True))

    def test_testigo_invalido_es_rechazado(self):
        caso = self.casos["maleabilidad_benigna_bn254"]
        with self.assertRaises(ValueError):
            auditar_stickelberger(
                _generadores_stickelberger(caso), caso["k"], P_BN254, 0,
                testigos=[[1, 0, 0, 0]])

    def test_raices_cuadratica(self):
        self.assertEqual(raices_de_polinomio([100, 0, 1], 101), [1, 100])

    def test_polinomio_minimo_matriz_simple(self):
        M = [[0, 1], [1, 0]]
        self.assertEqual(polinomio_minimo_matriz(M, 101), [100, 0, 1])

    def test_sin_float(self):
        def sin_float(obj):
            if isinstance(obj, bool):
                return True
            if isinstance(obj, float):
                return False
            if isinstance(obj, list):
                return all(sin_float(x) for x in obj)
            if isinstance(obj, dict):
                return all(sin_float(x) for x in obj.values())
            return True

        self.assertTrue(sin_float(
            [entrada["resultado"]
             for entrada in construir_stickelberger()]))


class TestEliminacion(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entradas = {entrada["nombre"]: entrada
                        for entrada in construir_eliminacion()}
        cls.vulnerable = cls.entradas["less_than3_compuesto_bn254"]
        cls.blindado = cls.entradas["less_than3_compuesto_blindado_bn254"]

    def test_nombres_registrados(self):
        self.assertEqual(NOMBRES_ELIMINACION,
                         {"less_than3_compuesto_bn254",
                          "less_than3_compuesto_blindado_bn254"})
        self.assertEqual(set(self.entradas), NOMBRES_ELIMINACION)

    def test_vulnerable_dos_anuladores(self):
        eliminacion = self.vulnerable["eliminacion"]
        self.assertEqual(len(eliminacion["eliminacion"]), 2)
        grados = sorted(len(polinomio) for polinomio in
                        eliminacion["eliminacion"])
        self.assertEqual(grados, [8, 8])

    def test_vulnerable_anuladores_de_rango(self):
        p = P_BN254
        k = self.vulnerable["k"]
        anuladores = self.vulnerable["anuladores_rango"]
        for clave, indice in (("a", 1), ("b", 2)):
            f = deserializar_polinomio(anuladores[clave], p)
            esperado = {(0,) * k: 1}
            for i in range(8):
                factor = {tuple(1 if j == indice else 0 for j in range(k)): 1,
                          (0,) * k: (p - i) % p}
                esperado = multiplicar(esperado, factor, p)
            self.assertEqual(f, normalizar(esperado, p))
            for i in range(8):
                punto = [0] * k
                punto[indice] = i
                self.assertEqual(_evaluar(f, punto, p), 0)

    def test_vulnerable_identidad_de_cofactores(self):
        generadores = [deserializar_polinomio(f, P_BN254)
                       for f in self.vulnerable["generadores"]]
        eliminacion = self.vulnerable["eliminacion"]
        polinomios = [deserializar_polinomio(f, P_BN254)
                      for f in eliminacion["eliminacion"]]
        cofactores = [[deserializar_polinomio(h, P_BN254) for h in fila]
                      for fila in eliminacion["cofactores"]]
        for g, fila in zip(polinomios, cofactores):
            self.assertEqual(len(fila), len(generadores))
            total = {}
            for f, h in zip(generadores, fila):
                total = sumar(total, multiplicar(f, h, P_BN254), P_BN254)
            self.assertEqual(total, g)

    def test_vulnerable_desbordamiento_refutado(self):
        desbordamiento = self.vulnerable["desbordamiento"]
        p = P_BN254
        self.assertEqual(desbordamiento["publico_invalido"], p - 8)
        self.assertNotEqual(desbordamiento["evaluacion_a"], 0)
        self.assertNotEqual(desbordamiento["evaluacion_b"], 0)
        self.assertTrue(desbordamiento["refutado"])
        k = self.vulnerable["k"]
        anulador = deserializar_polinomio(
            self.vulnerable["anuladores_rango"]["a"], p)
        punto = [0] * k
        punto[1] = p - 8
        self.assertEqual(_evaluar(anulador, punto, p),
                         desbordamiento["evaluacion_a"])

    def test_vulnerable_salida_ambigua(self):
        ambiguedad = self.vulnerable["ambiguedad_salida"]
        self.assertTrue(ambiguedad["salida_ambigua"])
        self.assertEqual(ambiguedad["salidas"], [1, 0])
        generadores = [deserializar_polinomio(f, P_BN254)
                       for f in self.vulnerable["generadores"]]
        for testigo in ambiguedad["testigos"]:
            self.assertTrue(all(_evaluar(f, testigo[1:], P_BN254) == 0
                                for f in generadores))

    def test_vulnerable_por_pares_positivo(self):
        resumen = self.vulnerable["resumen_pares"]
        self.assertEqual(resumen["pares"], 64)
        self.assertEqual(resumen["dimension_positiva"], 64)
        self.assertEqual(resumen["dimension_uno"], 0)
        self.assertEqual(len(self.vulnerable["por_pares"]), 64)
        self.assertFalse(self.vulnerable["unico_algebraico_global"])

    def test_blindado_por_pares_unico(self):
        resumen = self.blindado["resumen_pares"]
        self.assertEqual(resumen["pares"], 64)
        self.assertEqual(resumen["dimension_uno"], 64)
        self.assertEqual(resumen["dimension_positiva"], 0)
        self.assertTrue(self.blindado["unico_algebraico_global"])

    def test_blindado_tabla_out_menor_que(self):
        self.assertTrue(self.blindado["tabla_correcta"])
        self.assertEqual(len(self.blindado["tabla_salida"]), 64)
        for a, b, salida in self.blindado["tabla_salida"]:
            self.assertEqual(salida, 1 if a < b else 0)

    def test_blindado_testigo_canonico(self):
        testigo = self.blindado["testigo_canonico"]
        generadores = [deserializar_polinomio(f, P_BN254)
                       for f in self.blindado["generadores"]]
        self.assertTrue(all(_evaluar(f, testigo[1:], P_BN254) == 0
                            for f in generadores))

    def test_eliminacion_simple(self):
        p = 101
        generadores = [{(1, 0): 1, (0, 0): p - 1}, {(1, 1): 1}]
        resultado = ideal_eliminacion(generadores, 2, [0], [1], p)
        esperado = [{(0, 1): 1}]
        self.assertEqual(resultado["eliminacion"], [serializar(esperado[0])])
        self.assertEqual(resultado["variables_eliminadas"], 1)

    def test_eliminacion_sin_relacion(self):
        p = 101
        f = {(1, 0): 1, (0, 1): 1}
        resultado = ideal_eliminacion([f], 2, [0], [1], p)
        self.assertEqual(resultado["eliminacion"], [])

    def test_eliminacion_bloques_invalidos(self):
        with self.assertRaises(ValueError):
            ideal_eliminacion([{(1, 1): 1}], 2, [0], [0, 1], 101)
        with self.assertRaises(ValueError):
            ideal_eliminacion([{(1, 1): 1}], 2, [], [0, 1], 101)

    def test_especializar_y_solucion_completa(self):
        p = 101
        f = {(1, 0): 1, (0, 1): 1, (0, 0): p - 3}
        polinomios, libres = especializar([f], 2, {0: 1}, p)
        self.assertEqual(libres, [1])
        self.assertEqual(polinomios, [{(1,): 1, (0,): p - 2}])
        self.assertEqual(
            solucion_completa({0: 1}, libres, [2], 2, p), [1, 2])

    def test_unicidad_por_pares_simple(self):
        p = 101
        generadores = [{(1, 0): 1, (0, 1): 1, (0, 0): p - 3},
                       {(1, 0): 1, (0, 1): p - 1, (0, 0): p - 1}]
        registro = certificado_unicidad_por_pares(
            generadores, 2, [{0: 2}], p)[0]
        self.assertEqual(registro["dimension"], 1)
        self.assertTrue(registro["unico"])
        self.assertEqual(registro["solucion"], [2, 1])
        self.assertEqual(registro["asignacion"], [[0, 2]])

    def test_determinismo_de_la_eliminacion(self):
        uno = construir_eliminacion()
        self.assertEqual(json.dumps(uno, sort_keys=True),
                         json.dumps(construir_eliminacion(), sort_keys=True))

    def test_sin_float(self):
        def sin_float(obj):
            if isinstance(obj, bool):
                return True
            if isinstance(obj, float):
                return False
            if isinstance(obj, list):
                return all(sin_float(x) for x in obj)
            if isinstance(obj, dict):
                return all(sin_float(x) for x in obj.values())
            return True

        self.assertTrue(sin_float(list(self.entradas.values())))

    def test_pares_canonicos_cubren_la_frontera(self):
        pares = pares_compuestos_bn254()
        self.assertEqual(len(pares), 64)
        self.assertEqual(len(set(pares)), 64)
        self.assertEqual(sorted(pares), [(a, b) for a in range(8)
                                         for b in range(8)])


def serializar(f):
    from auditoria_fp.nullstellensatz import serializar_polinomio
    return serializar_polinomio(f)


if __name__ == "__main__":
    unittest.main()
