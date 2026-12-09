"""Pruebas de H_ZK_85 (ciclo v2.15.0).

Cubren el espectro 2-adico del grupo critico del hipercubo, el exponente
medido con la SNF local en ``Z_(p)``, el contraste con la SNF entera del
laplaciano reducido y las leyes del anillo de grupo. Todas las comprobaciones
son exactas: enteros y cero ``float``.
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

from auditoria_fp import hipercubo_sandpile as hs  # noqa: E402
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


class TestEspectro2Adico(unittest.TestCase):
    """H_ZK_85: el espectro medido y su maximo siguen la formula."""

    ESPECTROS = {
        2: {0: 2, 2: 1},
        3: {0: 4, 1: 1, 3: 2},
        4: {0: 8, 1: 2, 3: 4, 5: 1},
        5: {0: 16, 1: 6, 3: 4, 4: 1, 6: 4},
        6: {0: 32, 1: 12, 2: 4, 3: 1, 5: 4, 6: 10},
        7: {0: 64, 1: 28, 2: 1, 4: 8, 5: 6, 6: 14, 7: 6},
        8: {0: 128, 1: 56, 2: 2, 4: 16, 5: 12, 6: 28, 7: 12, 10: 1},
    }

    def test_espectros_medidos(self):
        for d in range(2, 9):
            self.assertEqual(dict(hs.espectro_2_adico(d)),
                             self.ESPECTROS[d], "d=%d" % d)

    def test_numero_de_factores(self):
        for d in range(2, 9):
            espectro = hs.espectro_2_adico(d)
            self.assertEqual(sum(espectro.values()), 2 ** d - 1, "d=%d" % d)
            self.assertEqual(espectro.get(0, 0), 2 ** (d - 1), "d=%d" % d)

    def test_maximo_sigue_la_formula(self):
        for d in range(2, 9):
            self.assertEqual(max(hs.espectro_2_adico(d)),
                             hs.ley_dos_adic(d), "d=%d" % d)

    def test_ley_dos_adic_valores(self):
        self.assertEqual([hs.ley_dos_adic(d) for d in range(2, 13)],
                         [2, 3, 5, 6, 6, 7, 10, 11, 11, 11, 13])

    def test_valoracion(self):
        self.assertEqual(hs.valoracion(0, 2), 0)
        self.assertEqual(hs.valoracion(96, 2), 5)
        self.assertEqual(hs.valoracion(3465, 3), 2)
        self.assertEqual(hs.valoracion(3465, 5), 1)

    def test_aristas_hipercubo(self):
        for d in range(2, 6):
            aristas = hs.aristas_hipercubo(d)
            self.assertEqual(len(aristas), d * 2 ** (d - 1))
            self.assertEqual(len(set(aristas)), len(aristas))
            for u, v in aristas:
                self.assertNotEqual(u, v)
                self.assertEqual(bin(u ^ v).count("1"), 1)

    def test_matriz_y_base_triangular(self):
        for d in range(2, 6):
            matriz = hs.matriz_y_base(d)
            n = 1 << d
            for S in range(n):
                self.assertEqual(matriz[S][S], 2 * bin(S).count("1"))
                for T in range(n):
                    if T == S:
                        continue
                    if T & S == S and bin(T ^ S).count("1") == 1:
                        self.assertEqual(matriz[T][S], 1)
                    else:
                        self.assertEqual(matriz[T][S], 0)


class TestExponente(unittest.TestCase):
    """H_ZK_85: exponente medido, parte impar y leyes."""

    @classmethod
    def setUpClass(cls):
        cls.informes = {d: hs._informe_exponente(d)
                        for d in range(2, hs.D_MAX_EXPONENTE + 1)}

    def test_exponente_medido_coincide(self):
        for d, informe in self.informes.items():
            self.assertEqual(informe["exponente_medido"],
                             informe["exponente_predicho"], "d=%d" % d)

    def test_valores_medidos(self):
        esperado = {2: 4, 3: 24, 4: 96, 5: 960, 6: 960, 7: 13440}
        for d, valor in esperado.items():
            self.assertEqual(self.informes[d]["exponente_medido"], valor)

    def test_parte_impar(self):
        for d, informe in self.informes.items():
            self.assertEqual(informe["parte_impar_medida"],
                             informe["parte_impar_predicha"], "d=%d" % d)
        self.assertEqual(hs.factor_impar(10), 315)
        self.assertEqual(hs.factor_impar(11), 3465)
        self.assertEqual(hs.factor_impar(12), 3465)

    def test_factorizacion(self):
        for d in range(2, 13):
            exponente = hs.exponente_predicho(d)
            self.assertEqual(hs.valoracion(exponente, 2), hs.ley_dos_adic(d))
            self.assertEqual(exponente >> hs.valoracion(exponente, 2),
                             hs.factor_impar(d))

    def test_arboles(self):
        self.assertEqual(hs.arboles_hipercubo(2), 4)
        self.assertEqual(hs.arboles_hipercubo(3), 384)
        self.assertEqual(hs.arboles_hipercubo(4), 42467328)
        self.assertEqual(hs.arboles_hipercubo(5),
                         20776019874734407680)


class TestContrasteSmith(unittest.TestCase):
    """H_ZK_85: la SNF entera del laplaciano reducido coincide."""

    def test_orden_y_espectro(self):
        for d in range(2, hs.D_MAX_CONTRASTE + 1):
            informe = hs._informe_contraste(d)
            self.assertTrue(informe["coincide"], "d=%d" % d)
            self.assertEqual(informe["orden"], hs.arboles_hipercubo(d))
            self.assertEqual(
                dict(informe["espectro_smith"]),
                dict(hs.espectro_2_adico(d)), "d=%d" % d)

    def test_factores_invariantes_dos(self):
        self.assertEqual(hs._informe_contraste(2)["factores_invariantes"],
                         [1, 1, 4])


class TestAuditoriaCompleta(unittest.TestCase):
    """H_ZK_85: el bloque completo y sus predicciones."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = hs.auditar_hipercubo_sandpile()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_rangos(self):
        self.assertEqual(len(self.bloque["exponentes"]),
                         hs.D_MAX_EXPONENTE - 1)
        self.assertEqual(len(self.bloque["espectro_v2"]),
                         hs.D_MAX_ESPECTRO - 1)
        self.assertEqual(len(self.bloque["contraste_smith"]),
                         hs.D_MAX_CONTRASTE - 1)

    def test_predicciones(self):
        predichas = [(p["d"], p["v2"], p["parte_impar"], p["medido"])
                     for p in self.bloque["predicciones"]]
        self.assertEqual(predichas,
                         [(9, 11, 315, False), (10, 11, 315, False),
                          (11, 11, 3465, False), (12, 13, 3465, False)])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))


class TestVerificadorAutonomo(unittest.TestCase):
    """H_ZK_85: el texto autonomo recomputa el bloque."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             cls.espacio)

    def test_recomputa_el_bloque(self):
        esperado = self.espacio["v215_teoria_hipercubo_sandpile"]()
        self.assertEqual(esperado, self.recibo["hipercubo_sandpile"])

    def test_rechaza_un_exponente_alterado(self):
        mutado = copy.deepcopy(self.recibo["hipercubo_sandpile"])
        mutado["exponentes"][0]["exponente_medido"] += 1
        fallos = []
        self.espacio["v215_verificar_hipercubo_sandpile"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_un_espectro_alterado(self):
        mutado = copy.deepcopy(self.recibo["hipercubo_sandpile"])
        mutado["espectro_v2"][0]["maximo_v2"] += 1
        fallos = []
        self.espacio["v215_verificar_hipercubo_sandpile"](mutado, fallos)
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
        mutado["hipercubo_sandpile"]["predicciones"][2]["v2"] = 12
        mutado = sellar(mutado)
        fallos = verificar_recibo(mutado)
        self.assertTrue(any("hipercubo_sandpile" in fallo
                            for fallo in fallos))


class TestDocumentosV215(unittest.TestCase):
    """H_ZK_85: la tabla del bloque aparece en los dos documentos."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = recibo_cacheado()["hipercubo_sandpile"]
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_seccion_presente(self):
        self.assertIn("## 85. Espectro 2-ádico y exponente del hipercubo "
                      "(H_ZK_85)", self.textos["TEORIA_CIRCUITOS_FP.md"])
        self.assertIn("## Espectro 2-ádico y exponente del hipercubo "
                      "`v2.15.0`: H_ZK_85", self.textos["README.md"])

    def test_tabla_en_los_documentos(self):
        filas = []
        for informe in self.bloque["espectro_v2"]:
            d = informe["d"]
            exponente = hs.exponente_predicho(d)
            filas.append(
                "| %d | %d | %d | %d | %d | %d | %d | medido |" % (
                    d, 1 << d, informe["factores_ciclicos"],
                    informe["pares_no_triviales"], informe["maximo_v2"],
                    hs.factor_impar(d), exponente))
        for prediccion in self.bloque["predicciones"]:
            filas.append(
                "| %d | %d | %d | %d | %d | %d | %d | predicción |" % (
                    prediccion["d"], prediccion["vertices"],
                    2 ** prediccion["d"] - 1,
                    2 ** (prediccion["d"] - 1) - 1, prediccion["v2"],
                    prediccion["parte_impar"], prediccion["exponente"]))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_leyes_citadas(self):
        for nombre, texto in self.textos.items():
            self.assertIn("H_ZK_85", texto)
            self.assertIn("2.15.0", texto)
            self.assertIn("auditoria-circuitos-fp/recibo-v215", texto)


class TestCorteV215(unittest.TestCase):
    """El ritual de corte: version, esquema y bloque en el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_y_esquema(self):
        import auditoria_fp
        self.assertEqual(auditoria_fp.__version__, "2.15.0")
        self.assertEqual(ESQUEMA, "auditoria-circuitos-fp/recibo-v215")
        self.assertEqual(self.recibo["version"], "2.15.0")
        self.assertEqual(self.recibo["esquema"], ESQUEMA)

    def test_bloque_en_el_recibo(self):
        self.assertIn("hipercubo_sandpile", self.recibo)
        self.assertEqual(self.recibo["hipercubo_sandpile"],
                         hs.auditar_hipercubo_sandpile())

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo["hipercubo_sandpile"]))


if __name__ == "__main__":
    unittest.main()
