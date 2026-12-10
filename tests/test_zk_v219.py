"""Pruebas de H_ZK_98 a H_ZK_100 (ciclo v2.19.0).

Cubren la restriccion cristalografica ``phi(n) <= d`` para matrices enteras
de orden finito y el falsador de ``Phi_5`` (H_ZK_98), el Gauss-Bonnet
discreto con el 12 de los fullerenos y la homologia del toro de Csaszar
(H_ZK_99), y el modulo de frecuencias ``Z[phi]^2`` con la escision por 5
(H_ZK_100). Todas las comprobaciones son exactas: enteros y cero ``float``.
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

from auditoria_fp import aureo as au  # noqa: E402
from auditoria_fp import cristalografia as cr  # noqa: E402
from auditoria_fp import gauss_bonnet as gb  # noqa: E402
from auditoria_fp.colisiones import decidir  # noqa: E402
from auditoria_fp.holonomia_red import _informe_rango  # noqa: E402
from auditoria_fp.r1cs import es_valido, publico  # noqa: E402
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


class TestCristalografia(unittest.TestCase):
    """H_ZK_98: la cota de Euler decide los ordenes admisibles."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = cr.auditar_cristalografia()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_plano_y_espacio(self):
        self.assertEqual(self.bloque["plano"], [1, 2, 3, 4, 6])
        self.assertEqual(self.bloque["espacio"], [1, 2, 3, 4, 6])

    def test_cuatro_dimensiones(self):
        self.assertEqual(self.bloque["cuatro"],
                         [1, 2, 3, 4, 5, 6, 8, 10, 12])

    def test_falsador_phi_cinco(self):
        cinco = self.bloque["cinco"]
        self.assertEqual(cinco["grado"], 4)
        self.assertEqual(cinco["polinomio"], [1, 1, 1, 1, 1])
        self.assertFalse(cinco["cabe_en_dos"])
        self.assertFalse(cinco["cabe_en_tres"])
        self.assertTrue(cinco["cabe_en_cuatro"])
        self.assertEqual(cinco["orden_companera"], 5)

    def test_tabla_por_dimension(self):
        por_dimension = {fila["d"]: fila for fila in self.bloque["tabla"]}
        self.assertEqual(por_dimension[1]["admite"], [1, 2])
        self.assertEqual(por_dimension[2]["admite"], [1, 2, 3, 4, 6])
        self.assertEqual(por_dimension[4]["admite"],
                         [1, 2, 3, 4, 5, 6, 8, 10, 12])
        self.assertIn(7, por_dimension[6]["admite"])
        self.assertIn(15, por_dimension[8]["admite"])

    def test_contraste_familia(self):
        contraste = self.bloque["contraste"]
        self.assertEqual(contraste["familia"], 625)
        self.assertEqual(contraste["ordenes_lista"], [1, 2, 3, 4, 6])
        self.assertTrue(contraste["divisibilidad"])

    def test_puente_aureo(self):
        aureo = self.bloque["aureo"]
        self.assertTrue(aureo["anula"])
        self.assertEqual(aureo["cos_doble_72"], [-1, 1])
        self.assertEqual(aureo["cos_36_es_phi"], [0, 1])
        self.assertEqual(aureo["norma"], -1)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_tabla_alterada(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["plano"] = [1, 2, 3, 4]
        with self.assertRaises(AssertionError):
            cr._comprobar_cristalografia(mutado)


class TestGaussBonnet(unittest.TestCase):
    """H_ZK_99: curvatura discreta, fullerenos y homologia del toro."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = gb.auditar_gauss_bonnet()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_primales(self):
        por_nombre = {fila["nombre"]: fila
                      for fila in self.bloque["primales"]}
        self.assertEqual(por_nombre["tetraedro"]["curvatura"], 12)
        self.assertEqual(por_nombre["octaedro"]["curvatura"], 12)
        self.assertEqual(por_nombre["icosaedro"]["curvatura"], 12)
        self.assertEqual(por_nombre["csaszar"]["curvatura"], 0)
        self.assertEqual(por_nombre["csaszar"]["chi"], 0)
        self.assertEqual(por_nombre["csaszar"]["V"], 7)
        self.assertEqual(por_nombre["csaszar"]["E"], 21)
        self.assertEqual(por_nombre["csaszar"]["F"], 14)

    def test_dual_dodecaedro(self):
        dodecaedro = self.bloque["duales"]
        self.assertEqual(len(dodecaedro), 1)
        self.assertEqual(dodecaedro[0]["nombre"], "dodecaedro")
        self.assertEqual(dodecaedro[0]["curvatura"], 12)
        self.assertEqual(dodecaedro[0]["tamanos"], [5])

    def test_fullerenos(self):
        fullerenos = self.bloque["fullerenos"]
        self.assertEqual([fila["F5"] for fila in fullerenos], [12, 12, 0])
        self.assertEqual([fila["F6"] for fila in fullerenos], [0, 20, 4])
        self.assertEqual([fila["V"] for fila in fullerenos], [20, 60, 8])

    def test_seiscientos(self):
        seiscientos = self.bloque["seiscientos"]
        self.assertEqual(seiscientos["f_vector"], [120, 720, 1200, 600])
        self.assertEqual(seiscientos["euler"], 0)
        self.assertEqual(seiscientos["enlace"]["V"], 12)
        self.assertEqual(seiscientos["enlace"]["E"], 30)
        self.assertEqual(seiscientos["enlace"]["F"], 20)
        self.assertEqual(seiscientos["curvatura_2_esqueleto"], -720)

    def test_homologia_del_toro(self):
        homologia = self.bloque["homologia"]
        self.assertEqual(homologia["b0"], 1)
        self.assertEqual(homologia["b1"], 2)
        self.assertEqual(homologia["b2"], 1)
        self.assertTrue(homologia["torsion"])
        self.assertEqual(homologia["borde1"]["rango"], 6)
        self.assertEqual(homologia["borde2"]["rango"], 13)
        for borde in ("borde1", "borde2"):
            self.assertEqual(set(homologia[borde]["forma"]), {1})

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_fullereno_alterado(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["fullerenos"][0]["F5"] = 11
        with self.assertRaises(AssertionError):
            gb._comprobar_gauss_bonnet(mutado)


class TestAureo(unittest.TestCase):
    """H_ZK_100: rango 4, autovalores exactos y escision por 5."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = au.auditar_aureo()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_matrices(self):
        self.assertEqual(self.bloque["matriz_fibonacci"], [[1, 1], [1, 0]])
        self.assertEqual(self.bloque["matriz_frecuencia"], [[2, 1], [1, 1]])
        self.assertEqual(self.bloque["det_fibonacci"], -1)
        self.assertEqual(self.bloque["det_frecuencia"], 1)

    def test_modulo_de_rango_cuatro(self):
        modulo = self.bloque["modulo"]
        self.assertEqual(modulo["dimension"], 4)
        self.assertEqual(modulo["rango"], 4)
        self.assertEqual(modulo["factores"], [1, 1, 1, 1])
        self.assertFalse(modulo["periodico"])

    def test_autovalores_exactos(self):
        autovalores = self.bloque["autovalores"]
        self.assertEqual(autovalores["dominante"], [1, 1])
        self.assertEqual(autovalores["inverso"], [2, -1])
        self.assertEqual(autovalores["traza"], [3, 0])
        self.assertEqual(autovalores["determinante"], [1, 0])
        self.assertTrue(autovalores["dominante_exacto"])
        self.assertTrue(autovalores["inverso_exacto"])

    def test_sin_punto_fijo(self):
        self.assertEqual(self.bloque["det_n_menos_i"], -1)
        self.assertEqual(self.bloque["det_f_menos_i"], -1)

    def test_cassini(self):
        cassini = self.bloque["cassini"]
        self.assertTrue(cassini["potencias"])
        self.assertTrue(cassini["cassini"])
        self.assertEqual(len(cassini["filas"]), 21)

    def test_escision_por_cinco(self):
        filas = self.bloque["escision"]["filas"]
        self.assertEqual(len(filas), 23)
        for fila in filas:
            self.assertTrue(fila["uno"])
            esperado = fila["p"] - 1 if fila["signo_mod_5"] == 1 \
                else fila["p"] + 1
            self.assertEqual(fila["exponente"], esperado)
            self.assertTrue(fila["divide"])
        por_primo = {fila["p"]: fila for fila in filas}
        self.assertEqual(por_primo[11]["orden"], 5)
        self.assertEqual(por_primo[11]["signo_mod_5"], 1)
        self.assertEqual(por_primo[19]["orden"], 9)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_escision_alterada(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["escision"]["filas"][0]["uno"] = False
        with self.assertRaises(AssertionError):
            au._comprobar_aureo(mutado)


class TestHipotesisBN254(unittest.TestCase):
    """Hipótesis A y B: contraejemplo colgante y tríada cuadrática."""

    P_BN = 21888242871839275222246405745257275088548364400416034343698204186575808495617

    @staticmethod
    def _cono(p, k):
        """R1CS de ``x^2 = k y^2`` con auxiliar ``u = y^2``."""
        return {
            "p": p, "n_vars": 4, "n_pub": 1, "witness": [1, 0, 0, 0],
            "restricciones": [
                {"A": [0, 0, 1, 0], "B": [0, 0, 1, 0],
                 "C": [0, 0, 0, 1]},
                {"A": [0, 1, 0, 0], "B": [0, 1, 0, 0],
                 "C": [0, 0, 0, k % p]},
            ],
        }

    @staticmethod
    def _grueso(p, x0):
        """R1CS de ``(x - x0)^2 = 0`` con auxiliar ``u = x^2``."""
        x0 %= p
        return {
            "p": p, "n_vars": 3, "n_pub": 1,
            "witness": [1, x0, x0 * x0 % p],
            "restricciones": [
                {"A": [0, 1, 0], "B": [0, 1, 0], "C": [0, 0, 1]},
                {"A": [x0 * x0 % p, (-2 * x0) % p, 1], "B": [1, 0, 0],
                 "C": [0, 0, 0]},
            ],
        }

    def test_criterio_de_euler_en_bn254(self):
        p = self.P_BN
        self.assertEqual(p % 4, 1)
        self.assertEqual(p % 5, 2)
        self.assertEqual(pow(-1, (p - 1) // 2, p), 1)
        self.assertEqual(pow(5, (p - 1) // 2, p), p - 1)

    def test_recuento_exacto_en_primos_pequenos(self):
        casos = (
            (11, 5, "colision", 2 * 11 - 1),
            (11, 10, "unico_global", 1),
            (11, 1, "colision", 2 * 11 - 1),
            (13, 5, "unico_global", 1),
            (13, 12, "colision", 2 * 13 - 1),
            (13, 1, "colision", 2 * 13 - 1),
        )
        for p, k, nivel, soluciones in casos:
            with self.subTest(p=p, k=k):
                dominio = {j: list(range(p)) for j in (1, 2, 3)}
                decision = decidir(self._cono(p, k), dominio)
                self.assertEqual(decision["nivel"], nivel)
                self.assertEqual(decision["soluciones"], soluciones)
                self.assertEqual(decision["cardinalidad_dominio"], p ** 3)
        for p in (11, 13):
            with self.subTest(p=p, punto="grueso"):
                dominio = {j: list(range(p)) for j in (1, 2)}
                decision = decidir(self._grueso(p, 3), dominio)
                self.assertEqual(decision["nivel"], "unico_global")
                self.assertEqual(decision["soluciones"], 1)

    def test_bn254_sin_certificado_simbolico(self):
        p = self.P_BN
        circuitos = (
            self._cono(p, 5),
            self._cono(p, p - 1),
            self._cono(p, 1),
            self._grueso(p, 3),
        )
        for circuito in circuitos:
            with self.subTest(k=circuito["restricciones"][-1]["C"][-1]):
                decision = decidir(circuito)
                self.assertEqual(decision["nivel"], "no_decidido")
                self.assertEqual(decision["metodo"], "jacobiano")
                self.assertGreaterEqual(decision["dimension_tangente"], 1)
                self.assertIn("sin certificado global", decision["motivo"])

    def test_colision_exhibe_segundo_testigo(self):
        circuito = self._cono(11, 1)
        dominio = {j: list(range(11)) for j in (1, 2, 3)}
        decision = decidir(circuito, dominio)
        self.assertEqual(decision["nivel"], "colision")
        testigo = decision["testigo_colision"]
        self.assertNotEqual(testigo, circuito["witness"])
        self.assertTrue(es_valido(circuito, testigo))
        self.assertEqual(publico(circuito, testigo),
                         publico(circuito, circuito["witness"]))

    def test_hipotesis_a_contraejemplo_minimo(self):
        info = _informe_rango("camino3", 3, [(1, 0), (2, 1)], (1, 2), (1, 1))
        self.assertEqual(info["snf"], [1, 1])
        self.assertEqual(info["torsion"], 1)
        self.assertEqual(info["D_r"]["mcd"], 1)
        self.assertTrue(info["D_r"]["completo"])
        producto_hojas = 1 * 2
        self.assertEqual(producto_hojas, 2)
        self.assertNotEqual(info["torsion"], producto_hojas)


class TestVerificadorAutonomo(unittest.TestCase):
    """H_ZK_98 a H_ZK_100: el texto autonomo recomputa los bloques."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             cls.espacio)

    def test_recomputa_cristalografia(self):
        esperado = self.espacio["v219x_teoria_cristalografia"]()
        self.assertEqual(esperado, self.recibo["cristalografia"])

    def test_recomputa_gauss_bonnet(self):
        esperado = self.espacio["v219y_teoria_gauss_bonnet"]()
        self.assertEqual(esperado, self.recibo["gauss_bonnet"])

    def test_recomputa_aureo(self):
        esperado = self.espacio["v219z_teoria_aureo"]()
        self.assertEqual(esperado, self.recibo["aureo"])

    def test_rechaza_cristalografia_alterada(self):
        mutado = copy.deepcopy(self.recibo["cristalografia"])
        mutado["cinco"]["grado"] = 3
        fallos = []
        self.espacio["v219_verificar_cristalografia"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_gauss_bonnet_alterado(self):
        mutado = copy.deepcopy(self.recibo["gauss_bonnet"])
        mutado["homologia"]["b1"] = 1
        fallos = []
        self.espacio["v219_verificar_gauss_bonnet"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_aureo_alterado(self):
        mutado = copy.deepcopy(self.recibo["aureo"])
        mutado["modulo"]["rango"] = 2
        fallos = []
        self.espacio["v219_verificar_aureo"](mutado, fallos)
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
        mutado["gauss_bonnet"]["fullerenos"][1]["F5"] = 11
        mutado = sellar(mutado)
        fallos = verificar_recibo(mutado)
        self.assertTrue(any("gauss_bonnet" in fallo for fallo in fallos))


class TestDocumentosV219(unittest.TestCase):
    """H_ZK_98 a H_ZK_100: las secciones aparecen en los documentos."""

    @classmethod
    def setUpClass(cls):
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_secciones_en_la_teoria(self):
        teoria = self.textos["TEORIA_CIRCUITOS_FP.md"]
        for seccion in (
                "## 98. Restricción cristalográfica y el 5 en "
                "\\(\\mathbb Z[\\varphi]\\) (H_ZK_98)",
                "## 99. Gauss–Bonnet discreto y el 12 de los fullerenos "
                "(H_ZK_99)",
                "## 100. Módulo de frecuencias \\(\\mathbb Z[\\varphi]^2\\) "
                "y escisión por \\(5\\) (H_ZK_100)",
                "## 104. Recibo y verificación",
                "## 105. Hipótesis revisadas",
                "## 106. Fronteras"):
            self.assertIn(seccion, teoria)

    def test_secciones_en_el_readme(self):
        readme = self.textos["README.md"]
        for seccion in (
                "## Restricción cristalográfica y el 5 en "
                "\\(\\mathbb Z[\\varphi]\\) `v2.19.0`: H_ZK_98",
                "## Gauss–Bonnet discreto y el 12 de los fullerenos "
                "`v2.19.0`: H_ZK_99",
                "## Módulo de frecuencias \\(\\mathbb Z[\\varphi]^2\\) y "
                "escisión por 5 `v2.19.0`: H_ZK_100"):
            self.assertIn(seccion, readme)

    def test_leyes_citadas(self):
        for nombre, texto in self.textos.items():
            for etiqueta in ("H_ZK_98", "H_ZK_99", "H_ZK_100"):
                self.assertIn(etiqueta, texto, nombre)
            self.assertIn("2.20.0", texto)
            self.assertIn("auditoria-circuitos-fp/recibo-v220", texto)


class TestCorteV219(unittest.TestCase):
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
            "cristalografia": cr.auditar_cristalografia,
            "gauss_bonnet": gb.auditar_gauss_bonnet,
            "aureo": au.auditar_aureo,
        }
        for clave, constructor in constructores.items():
            self.assertIn(clave, self.recibo)
            self.assertEqual(self.recibo[clave], constructor(), clave)

    def test_estado_incluye_los_tres_hitos(self):
        from auditoria_fp.estado_progresivo import HITOS
        etiquetas = [hito[0] for hito in HITOS]
        claves = [hito[3] for hito in HITOS]
        for etiqueta, clave in (("H_ZK_98", "cristalografia"),
                                ("H_ZK_99", "gauss_bonnet"),
                                ("H_ZK_100", "aureo")):
            self.assertIn(etiqueta, etiquetas)
            self.assertIn(clave, claves)
        self.assertEqual(len(self.recibo["estado_progresivo"]["hitos"]),
                         len(HITOS))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo["cristalografia"]))
        self.assertTrue(_sin_float(self.recibo["gauss_bonnet"]))
        self.assertTrue(_sin_float(self.recibo["aureo"]))


if __name__ == "__main__":
    unittest.main()
