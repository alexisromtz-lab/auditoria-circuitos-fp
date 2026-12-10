"""Pruebas de H_ZK_101 a H_ZK_103 (ciclo v2.20.0).

Cubren la anchura afin de Chevalley-Warning con el exponente de Ax-Katz y el
puente de Legendre en ``Z[phi]`` (H_ZK_101), la tabla de conicas afines con la
unicidad por Galois y el muro de Hasse de las cubicas (H_ZK_102), y los
canarios de flujo de Tutte con la inclusion-exclusion por el complemento
(H_ZK_103). Todo con enteros y cero ``float``.
"""

import copy
import os
import subprocess
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))
sys.path.insert(0, os.path.join(RAIZ, "tests"))

from auditoria_fp import anchura_afin as aa  # noqa: E402
from auditoria_fp import conicas_afines as ca  # noqa: E402
from auditoria_fp import flujo_tutte as ft  # noqa: E402
from auditoria_fp.recibo import (ESQUEMA, json_canonico,  # noqa: E402
                                 sellar)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

from _cache_recibo import recibo_cacheado  # noqa: E402


def _texto(nombre):
    with open(os.path.join(RAIZ, nombre), "r", encoding="utf-8") as archivo:
        return archivo.read()


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(clave) and _sin_float(valor)
                   for clave, valor in obj.items())
    if isinstance(obj, (list, tuple)):
        return all(_sin_float(valor) for valor in obj)
    return True


class TestAnchuraAfin(unittest.TestCase):
    """H_ZK_101: anchura afin, exponente y puente de Legendre."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = aa.auditar_anchura_afin()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_censo_exacto(self):
        censo = self.bloque["censo"]
        self.assertEqual(censo["total"], 15625)
        self.assertEqual(censo["cero"], 96)
        self.assertEqual(censo["delta_negativo"], 2185)
        self.assertEqual(censo["delta_rango_negativo"], 3465)
        self.assertEqual(censo["violaciones"], 0)
        self.assertEqual(censo["exponente_ajustado"], 1812)
        self.assertEqual(censo["unicos"], 24)
        self.assertEqual(censo["minimo_delta_entre_unicos"], 1)

    def test_colapso_gana_por_rango(self):
        filas = {fila["p"]: fila for fila in self.bloque["colapsos"]}
        self.assertEqual(filas[5]["delta"], 0)
        self.assertEqual(filas[5]["delta_rango"], -1)
        self.assertEqual(filas[5]["exponente"], 1)
        self.assertEqual(filas[5]["testigos"], 45)
        self.assertEqual(filas[7]["testigos"], 91)
        for fila in filas.values():
            self.assertEqual(fila["testigos"] % fila["p"], 0)

    def test_anchura_del_colapso(self):
        plano = [(list(A), list(B), list(C)) for A, B, C in aa.COLAPSO]
        informe = aa.anchura(plano, 1, 5)
        self.assertEqual(informe["m2"], 1)
        self.assertEqual(informe["m1"], 2)
        self.assertEqual(informe["rango_lin"], 1)
        self.assertEqual(informe["delta"], 0)
        self.assertEqual(informe["delta_rango"], -1)
        self.assertEqual(informe["exponente"], 1)
        self.assertTrue(informe["certifica"])

    def test_puente_de_legendre(self):
        self.assertEqual(len(self.bloque["puentes"]), len(aa.PRIMOS_PUENTE))
        for fila in self.bloque["puentes"]:
            p = fila["p"]
            self.assertEqual(fila["simbolo"], aa.simbolo_legendre(5, p))
            self.assertIn(fila["soluciones"], (1, 2 * p - 1))
            if fila["simbolo"] == -1:
                self.assertEqual(fila["soluciones"], 1)
                self.assertFalse(fila["phi_en_Fp"])
                self.assertTrue(fila["medio_menos_identidad"])
                self.assertFalse(fila["p_menos_uno_identidad"])
            else:
                self.assertEqual(fila["soluciones"], 2 * p - 1)
                self.assertTrue(fila["phi_en_Fp"])
                self.assertFalse(fila["medio_menos_identidad"])
                self.assertTrue(fila["p_menos_uno_identidad"])

    def test_portabilidad_zk(self):
        tabla = {fila["nombre"]: fila for fila in self.bloque["portabilidad"]}
        self.assertTrue(tabla["BN254"]["unico"])
        self.assertEqual(tabla["BN254"]["p_mod4"], 1)
        self.assertEqual(tabla["BN254"]["p_mod5"], 2)
        self.assertFalse(tabla["Goldilocks"]["unico"])
        self.assertFalse(tabla["BabyBear"]["unico"])
        self.assertTrue(tabla["BLS12-381"]["unico"])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_puente_alterado(self):
        fila = aa.puente(7)
        self.assertTrue(aa.puente_valido(fila))
        rota = dict(fila)
        rota["simbolo"] = -fila["simbolo"]
        self.assertFalse(aa.puente_valido(rota))


class TestConicasAfines(unittest.TestCase):
    """H_ZK_102: tabla de conicas, unicidad y muro de Hasse."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = ca.auditar_conicas_afines()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_censo_p5(self):
        censo = self.bloque["censo"]["5"]
        self.assertEqual(censo["total"], 15625)
        self.assertEqual(censo["n_discrepancias"], 0)
        self.assertEqual(censo["cuentas"], ca.CENSO_ESPERADO[5])

    def test_rebanada_p7(self):
        self.assertEqual(self.bloque["rebanada_7"]["total"], 16807)
        self.assertEqual(self.bloque["rebanada_7"]["n_discrepancias"], 0)
        self.assertEqual(self.bloque["censo"]["7"]["cuentas"],
                         ca.CENSO_ESPERADO[7])
        self.assertEqual(self.bloque["censo"]["7"]["cuentas"]["cono"], 6174)

    def test_unicidad(self):
        self.assertEqual(self.bloque["unicos"]["5"]["con_un_punto"], 1000)
        self.assertEqual(self.bloque["unicos"]["5"]["cumplen_criterio"], 1000)
        self.assertEqual(self.bloque["unicos"]["5"]["fallos"], [])
        self.assertEqual(self.bloque["unicos"]["7"]["con_un_punto"], 1029)
        self.assertEqual(self.bloque["unicos"]["7"]["cumplen_criterio"], 1029)

    def test_formula_lisa(self):
        for p, (c1, c2) in ca.TESTIGOS.items():
            delta = c2[1] ** 2 - 4 * c2[0] * c2[2]
            self.assertEqual(len(ca.ceros(p, *c2)),
                             p - ca.caracter(delta, p))

    def test_tabla_por_rangos(self):
        # Cada fila de la tabla con su recuento medido en p = 5.
        filas = [
            ((0, 0, 0, 0, 0, 0), "constante_nula", 25),
            ((0, 0, 0, 0, 0, 1), "constante", 0),
            ((0, 0, 0, 1, 0, 0), "recta", 5),
            ((1, 0, 0, 0, 0, 0), "recta_doble", 5),
            ((1, 0, 0, 0, 0, 4), "paralelas_escindidas", 10),
            ((1, 0, 0, 0, 0, 2), "paralelas_conjugadas", 0),
            ((1, 0, 0, 0, 1, 0), "parabola", 5),
        ]
        for coeficientes, tipo, recuento in filas:
            clase, teorico, _ = ca.clasificar(5, *coeficientes)
            self.assertEqual(clase, tipo)
            self.assertEqual(teorico, recuento)
            self.assertEqual(len(ca.ceros(5, *coeficientes)), recuento)

    def test_par_testigo(self):
        for p in ca.PRIMOS_CENSO:
            datos = ca.par_testigo(p)
            self.assertIsNotNone(datos, p)
            self.assertFalse(datos["tangente"])
            self.assertFalse(datos["infinito_comun"])
            self.assertEqual(len(ca.ceros(p, *datos["conica1"])), p
                             - ca.caracter(
                                 datos["conica1"][1] ** 2
                                 - 4 * datos["conica1"][0]
                                 * datos["conica1"][2], p))
            comunes = [pt for pt in ca.ceros(p, *datos["conica1"])
                       if ca.evaluar(p, *datos["conica2"], *pt) == 0]
            self.assertEqual(comunes, [tuple(datos["punto"])])

    def test_muro_de_hasse(self):
        muro = self.bloque["muro"]
        self.assertFalse(muro["5"]["garantiza_dos_puntos"])
        self.assertTrue((5 - 1) ** 2 <= 4 * 5)
        for p in ("7", "11", "13"):
            self.assertTrue(muro[p]["garantiza_dos_puntos"])
            self.assertTrue((int(p) - 1) ** 2 > 4 * int(p))

    def test_cubicas(self):
        self.assertEqual(self.bloque["cubicas"]["5"]["minimo_afin"], 1)
        self.assertEqual(self.bloque["cubicas"]["5"]["testigo_un_punto"],
                         [2, 0])
        self.assertGreaterEqual(
            self.bloque["cubicas"]["7"]["minimo_afin"], 2)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_par_alterado(self):
        original = ca.TESTIGOS[5]
        ca.TESTIGOS[5] = (original[0], (1, 0, 0, 0, 0, 1))
        try:
            self.assertIsNone(ca.par_testigo(5))
        finally:
            ca.TESTIGOS[5] = original


class TestFlujoTutte(unittest.TestCase):
    """H_ZK_103: identidad de flujo, puentes y rango de la incidencia."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = ft.auditar_flujo_tutte()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_referencia_p5(self):
        for nombre, valor in ft.REFERENCIA_P5.items():
            self.assertEqual(
                self.bloque["grafos"][nombre]["flujos"]["5"]["tutte"],
                valor, nombre)

    def test_identidad_y_brutos(self):
        for nombre, grafo in self.bloque["grafos"].items():
            for p, fila in grafo["flujos"].items():
                self.assertEqual(fila["inclusion_exclusion"], fila["tutte"],
                                 (nombre, p))
                if fila["bruto"] is not None:
                    self.assertEqual(fila["bruto"], fila["tutte"],
                                     (nombre, p))

    def test_puente_anula(self):
        for nombre, grafo in self.bloque["grafos"].items():
            tiene_puente = bool(grafo["puentes"])
            for p, fila in grafo["flujos"].items():
                if tiene_puente:
                    self.assertEqual(fila["tutte"], 0, (nombre, p))
                else:
                    self.assertGreater(fila["tutte"], 0, (nombre, p))

    def test_rango_de_la_incidencia(self):
        for nombre, grafo in self.bloque["grafos"].items():
            nodos = grafo["nodos"]
            aristas = ft.GRAFOS[nombre]["aristas"]
            for p in ft.PRIMOS:
                informe = ft.dimension_rango(nodos, aristas, p)
                self.assertEqual(informe["fallos"], 0, (nombre, p))
                self.assertEqual(informe["total"], 1 << len(aristas))

    def test_complemento_necesario(self):
        self.assertTrue(self.bloque["ingenuas_discrepan"])
        self.assertEqual(len(self.bloque["ingenuas_discrepan"]), 16)
        # La version sin complemento falla en B3 con p = 5: da -12 en vez de 12.
        nodos = ft.GRAFOS["B3"]["nodos"]
        aristas = ft.GRAFOS["B3"]["aristas"]
        mal = ft.flujos_inclusion_exclusion(nodos, aristas, 5,
                                            complemento=False)
        bien = ft.flujos_inclusion_exclusion(nodos, aristas, 5)
        self.assertEqual(bien, 12)
        self.assertEqual(mal, -12)
        self.assertNotEqual(mal, bien)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_flujo_alterado(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["grafos"]["K4"]["flujos"]["5"]["tutte"] = 25
        with self.assertRaises(AssertionError):
            ft._comprobar_flujo_tutte(mutado)


class TestVerificadorAutonomoV220(unittest.TestCase):
    """H_ZK_101 a H_ZK_103: el texto autonomo recomputa los bloques."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             cls.espacio)

    def test_recomputa_anchura_afin(self):
        esperado = self.espacio["v220_teoria_anchura_afin"]()
        self.assertEqual(esperado, self.recibo["anchura_afin"])

    def test_recomputa_conicas_afines(self):
        esperado = self.espacio["v220_teoria_conicas_afines"]()
        self.assertEqual(esperado, self.recibo["conicas_afines"])

    def test_recomputa_flujo_tutte(self):
        esperado = self.espacio["v220_teoria_flujo_tutte"]()
        self.assertEqual(esperado, self.recibo["flujo_tutte"])

    def test_rechaza_anchura_alterada(self):
        mutado = copy.deepcopy(self.recibo["anchura_afin"])
        mutado["censo"]["unicos"] = 23
        fallos = []
        self.espacio["v220_verificar_anchura_afin"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_conicas_alteradas(self):
        mutado = copy.deepcopy(self.recibo["conicas_afines"])
        mutado["muro"]["5"]["garantiza_dos_puntos"] = True
        fallos = []
        self.espacio["v220_verificar_conicas_afines"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_flujo_alterado(self):
        mutado = copy.deepcopy(self.recibo["flujo_tutte"])
        mutado["grafos"]["K4"]["flujos"]["5"]["tutte"] = 25
        fallos = []
        self.espacio["v220_verificar_flujo_tutte"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_verificador_completo_sobre_el_recibo(self):
        with tempfile.TemporaryDirectory() as temporal:
            for nombre, contenido in (
                    ("recibo.json", json_canonico(self.recibo)),
                    ("verificador.py", TEXTO_VERIFICADOR_CIRCUITO)):
                with open(os.path.join(temporal, nombre), "w",
                          encoding="utf-8", newline="\n") as archivo:
                    archivo.write(contenido)
            entorno = dict(os.environ)
            entorno["PYTHONDONTWRITEBYTECODE"] = "1"
            proceso = subprocess.run(
                [sys.executable, "-B",
                 os.path.join(temporal, "verificador.py"),
                 os.path.join(temporal, "recibo.json")],
                cwd=temporal, env=entorno, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, universal_newlines=True)
            self.assertEqual(proceso.returncode, 0, proceso.stdout[-2000:])

    def test_recibo_resellado_con_bloque_alterado(self):
        from auditoria_fp.recibo import verificar_recibo
        mutado = copy.deepcopy(self.recibo)
        mutado["flujo_tutte"]["grafos"]["K4"]["flujos"]["5"]["tutte"] = 25
        mutado = sellar(mutado)
        fallos = verificar_recibo(mutado)
        self.assertTrue(any("flujo_tutte" in fallo for fallo in fallos))


class TestDocumentosV220(unittest.TestCase):
    """H_ZK_101 a H_ZK_103: las secciones aparecen en los documentos."""

    @classmethod
    def setUpClass(cls):
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_secciones_en_la_teoria(self):
        teoria = self.textos["TEORIA_CIRCUITOS_FP.md"]
        for seccion in (
                "## 101. Anchura afín y puente de Legendre (H_ZK_101)",
                "## 102. Cónicas afines y muro de género (H_ZK_102)",
                "## 103. Canarios de flujo de Tutte (H_ZK_103)",
                "## 104. Recibo y verificación",
                "## 105. Hipótesis revisadas",
                "## 106. Fronteras"):
            self.assertIn(seccion, teoria)

    def test_secciones_en_el_readme(self):
        readme = self.textos["README.md"]
        for seccion in (
                "## Anchura afín y puente de Legendre `v2.20.0`: H_ZK_101",
                "## Cónicas afines y muro de género `v2.20.0`: H_ZK_102",
                "## Canarios de flujo de Tutte `v2.20.0`: H_ZK_103"):
            self.assertIn(seccion, readme)

    def test_leyes_citadas(self):
        for nombre, texto in self.textos.items():
            for etiqueta in ("H_ZK_101", "H_ZK_102", "H_ZK_103"):
                self.assertIn(etiqueta, texto, nombre)
            self.assertIn("2.20.0", texto)
            self.assertIn("auditoria-circuitos-fp/recibo-v220", texto)


class TestCorteV220(unittest.TestCase):
    """El ritual de corte: version, esquema y bloques en el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_y_esquema(self):
        import auditoria_fp
        self.assertEqual(auditoria_fp.__version__, "2.20.0")
        self.assertEqual(ESQUEMA, "auditoria-circuitos-fp/recibo-v220")
        self.assertEqual(self.recibo["version"], "2.20.0")
        self.assertEqual(self.recibo["esquema"], ESQUEMA)

    def test_bloques_nuevos_en_el_recibo(self):
        constructores = {
            "anchura_afin": aa.auditar_anchura_afin,
            "conicas_afines": ca.auditar_conicas_afines,
            "flujo_tutte": ft.auditar_flujo_tutte,
        }
        for clave, constructor in constructores.items():
            self.assertIn(clave, self.recibo)
            self.assertEqual(self.recibo[clave], constructor(), clave)

    def test_estado_incluye_los_tres_hitos(self):
        from auditoria_fp.estado_progresivo import HITOS
        etiquetas = [hito[0] for hito in HITOS]
        claves = [hito[3] for hito in HITOS]
        for etiqueta, clave in (("H_ZK_101", "anchura_afin"),
                                ("H_ZK_102", "conicas_afines"),
                                ("H_ZK_103", "flujo_tutte")):
            self.assertIn(etiqueta, etiquetas)
            self.assertIn(clave, claves)
        self.assertEqual(len(self.recibo["estado_progresivo"]["hitos"]),
                         len(HITOS))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo["anchura_afin"]))
        self.assertTrue(_sin_float(self.recibo["conicas_afines"]))
        self.assertTrue(_sin_float(self.recibo["flujo_tutte"]))


if __name__ == "__main__":
    unittest.main()
