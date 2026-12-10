"""Pruebas de H_ZK_92 a H_ZK_97 (ciclo v2.18.0).

Cubren la interseccion de conicas en el plano proyectivo con ``k_p = 3``
(H_ZK_92), la torsion global de redes de gadgets frente a las holonomias de
arbol (H_ZK_93), la obstruccion de paridad con la autodualidad de matroides
(H_ZK_94), el recuento proyectivo exacto del cono cuadratico (H_ZK_95), la
factorizacion de menores y la frontera de ``Delta_red`` (H_ZK_96) y el
matroide ortogonal explicito con la determinante apilada (H_ZK_97). Todas las
comprobaciones son exactas: enteros y cero ``float``.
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

from auditoria_fp import autodualidad as au  # noqa: E402
from auditoria_fp import cono_cuadratico as cc  # noqa: E402
from auditoria_fp import holonomia_red as hr  # noqa: E402
from auditoria_fp import interseccion_conicas as ic  # noqa: E402
from auditoria_fp import matroide_ortogonal as mo  # noqa: E402
from auditoria_fp import red_gadgets as rg  # noqa: E402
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


class TestInterseccionConicas(unittest.TestCase):
    """H_ZK_92: el plano proyectivo se decide por subespacios, no enumerando."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = ic.auditar_interseccion_conicas()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_testigo_sin_punto(self):
        sin = self.bloque["sin_punto"]
        self.assertEqual(sin["p"], ic.P_PRIMO)
        self.assertEqual(sin["pares_activos"], 3)
        self.assertFalse(sin["levanta"])
        self.assertIsNone(sin["testigo"])
        self.assertFalse(sin["enumera_el_campo"])

    def test_cuatro_puntos_en_dos_pares(self):
        puntos = self.bloque["sin_punto"]["puntos_dos_primeros_pares"]
        self.assertEqual(len(puntos), 4)
        self.assertEqual(puntos,
                         [[1, 0, 1], [1, 1, 51], [1, 6, 56], [1, 68, 85]])
        for valor in self.bloque["sin_punto"]["valores_tercer_par"]:
            self.assertNotEqual(valor, 0)

    def test_con_punto(self):
        con = self.bloque["con_punto"]
        self.assertTrue(con["levanta"])
        self.assertTrue(con["verifica"])
        self.assertEqual(con["testigo"], [0, 1, 0])

    def test_obstruccion_minimal(self):
        casos = self.bloque["obstruccion_minimal"]
        self.assertEqual([caso["omitido"] for caso in casos], [0, 1, 2])
        for caso in casos:
            self.assertTrue(caso["levanta"], caso["omitido"])
            self.assertTrue(caso["verifica_pares_restantes"])

    def test_resultante_sylvester(self):
        resultante = self.bloque["resultante"]
        self.assertEqual(resultante["grado"], 3)
        self.assertEqual(resultante["grado_mcd"], 3)
        self.assertEqual(resultante["raices"], [1, 17, 52])
        self.assertEqual(resultante["raices"],
                         resultante["raices_esperadas"])
        self.assertTrue(resultante["coincide_con_las_intersecciones"])
        self.assertEqual(resultante["puntos_finitos"], 3)
        self.assertEqual(resultante["puntos_en_el_infinito"], 1)

    def test_diagonalizacion_ternaria(self):
        diagonal = self.bloque["diagonalizacion"]
        self.assertEqual(diagonal["diagonal"], [4, 79, 0])
        self.assertEqual(diagonal["rango"], 2)
        self.assertTrue(diagonal["congruente"])
        self.assertTrue(diagonal["coordenada_nula"])
        self.assertTrue(diagonal["forma_anula"])
        self.assertTrue(diagonal["producto_anula"])

    def test_tonelli_shanks(self):
        tonelli = self.bloque["tonelli_shanks"]
        self.assertEqual(tonelli["raiz_de_menos_uno"], 91)
        self.assertEqual((91 * 91) % 101, 100)
        self.assertTrue(tonelli["raiz_cuadrada_correcta"])
        self.assertEqual(tonelli["isotropo"], [91, 1, 0])
        self.assertTrue(tonelli["verifica"])

    def test_contraste_enumeracion(self):
        casos = self.bloque["contraste_enumeracion"]
        self.assertEqual({caso["p"] for caso in casos}, {5, 7})
        for caso in casos:
            enumeracion = caso["enumeracion"]
            self.assertEqual(enumeracion["rayas_totales"],
                             caso["p"] * caso["p"] + caso["p"] + 1)
            self.assertEqual(enumeracion["levantan"],
                             caso["rayas_esperadas"])
            self.assertEqual(len(enumeracion["testigos"]),
                             caso["rayas_esperadas"])
            self.assertTrue(caso["coincide"])

    def test_solucionador_igual_a_enumeracion(self):
        for caso in self.bloque["contraste_enumeracion"]:
            resuelto = ic.resolver_cono_proyectivo(
                caso["A"], caso["B"], caso["p"])
            enumerado = ic.enumerar_cono_proyectivo(
                caso["A"], caso["B"], caso["p"])
            self.assertEqual(resuelto["levanta"], caso["levanta"])
            self.assertEqual(enumerado["levantan"],
                             caso["rayas_esperadas"])
            if resuelto["testigo"] is not None:
                self.assertTrue(ic._anula(caso["A"], caso["B"],
                                           resuelto["testigo"], caso["p"]))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_testigo_alterado(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["sin_punto"]["levanta"] = True
        with self.assertRaises(AssertionError):
            ic._comprobar_interseccion_conicas(mutado)


class TestRedGadgets(unittest.TestCase):
    """H_ZK_93: la torsion global es el mcd de menores maximales."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = rg.auditar_red_gadgets()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_theta_seis(self):
        theta = self.bloque["theta_seis"]
        self.assertEqual(theta["forma_smith"], [1, 6])
        self.assertEqual(theta["orden_torsion"], 6)
        self.assertEqual(theta["menores_maximales"], [6, 12])
        self.assertEqual(theta["delta_red"], 6)
        self.assertEqual(theta["mcd_holonomias"], 6)

    def test_theta_cinco_colapsa(self):
        theta = self.bloque["theta_cinco"]
        self.assertEqual(theta["forma_smith"], [1, 1])
        self.assertEqual(theta["orden_torsion"], 1)
        self.assertEqual(theta["menores_maximales"], [1, 5, 6, 7, 12])
        self.assertEqual(theta["delta_red"], 1)
        self.assertEqual(theta["mcd_holonomias"], 1)

    def test_colapso_coprimo(self):
        colapso = self.bloque["colapso"]
        self.assertTrue(colapso["coprimo"])
        self.assertTrue(colapso["menores_theta_intactos"])
        self.assertEqual(colapso["forma_smith_theta"], [1, 6])
        self.assertEqual(colapso["forma_smith_colapsada"], [1, 1])
        self.assertEqual(colapso["producto_holonomias"], 360)
        self.assertEqual(colapso["torsion_theta"], 6)
        self.assertEqual(colapso["torsion_colapsada"], 1)

    def test_ce_fundamentales(self):
        ce = self.bloque["ce_fundamentales"]
        self.assertEqual(ce["forma_smith"], [1, 1, 1, 2])
        self.assertEqual(ce["orden_torsion"], 2)
        self.assertEqual(ce["delta_red"], 2)
        self.assertEqual(ce["holonomias_fundamentales"], [4, 4])
        self.assertEqual(ce["mcd_holonomias"], 4)

    def test_arbol_alterno(self):
        alterno = self.bloque["ce_arbol_alterno"]
        self.assertEqual(alterno["arbol"], [0, 1, 4])
        self.assertEqual(alterno["holonomias_fundamentales"], [4, 2])
        self.assertEqual(alterno["mcd_holonomias"], 2)

    def test_delta_red_es_la_torsion(self):
        for clave in ("theta_seis", "theta_cinco", "ce_fundamentales"):
            red = self.bloque[clave]
            self.assertEqual(red["delta_red"], red["orden_torsion"], clave)
            self.assertEqual(rg._delta_red(red["nodos"], red["aristas"]),
                             red["orden_torsion"], clave)
            self.assertEqual(rg._orden(red["nodos"], red["aristas"]),
                             red["orden_torsion"], clave)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_colapso_alterado(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["theta_cinco"]["orden_torsion"] = 6
        with self.assertRaises(AssertionError):
            rg._comprobar_red_gadgets(mutado)


class TestAutodualidad(unittest.TestCase):
    """H_ZK_94: paridad, dualidad de Tutte y permutaciones explicitas."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = au.auditar_autodualidad()
        cls.grafos = {informe["nombre"]: informe
                      for informe in cls.bloque["grafos"]}

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_paridad(self):
        paridad = self.bloque["paridad"]
        self.assertEqual(paridad["k33_elementos"], 9)
        self.assertEqual(paridad["k33_paridad"], 1)
        self.assertTrue(paridad["k33_excluido"])
        self.assertEqual(paridad["k5_elementos"], 10)
        self.assertEqual(paridad["k5_paridad"], 0)
        self.assertTrue(paridad["k5_par_no_basta"])
        self.assertTrue(paridad["identidad_suma"])

    def test_suma_de_rangos(self):
        for nombre, informe in self.grafos.items():
            self.assertEqual(informe["rango"] + informe["rango_dual"],
                             informe["elementos"], nombre)

    def test_dualidad_de_tutte(self):
        for caso in self.bloque["dualidad_tutte"]:
            self.assertTrue(caso["intercambia"], caso["nombre"])
            self.assertEqual(caso["tutte_dual_21"], caso["tutte_12"],
                             caso["nombre"])
            self.assertEqual(caso["tutte_dual_12"], caso["tutte_21"],
                             caso["nombre"])
        self.assertEqual(self.grafos["K5"]["tutte_21"], 291)
        self.assertEqual(self.grafos["K5"]["tutte_12"], 728)
        self.assertEqual(self.grafos["K33"]["tutte_21"], 328)
        self.assertEqual(self.grafos["K33"]["tutte_12"], 205)

    def test_permutaciones_autoduales(self):
        self.assertEqual(self.grafos["K4"]["permutacion"],
                         [0, 1, 3, 2, 4, 5])
        self.assertEqual(self.grafos["W4"]["permutacion"],
                         [4, 5, 6, 7, 3, 0, 1, 2])
        self.assertTrue(self.grafos["K4"]["autodual_por_permutacion"])
        self.assertTrue(self.grafos["W4"]["autodual_por_permutacion"])
        self.assertIsNone(self.grafos["K5"]["autodual_por_permutacion"])

    def test_controles_negativos(self):
        for nombre in ("K5", "K33", "K23"):
            informe = self.grafos[nombre]
            self.assertFalse(informe["tutte_21"] == informe["tutte_12"],
                             nombre)
        self.assertEqual(self.grafos["K23"]["rango"], 4)
        self.assertEqual(self.grafos["K23"]["rango_dual"], 2)

    def test_grupo_critico_del_par(self):
        for nombre, informe in self.grafos.items():
            self.assertTrue(informe["grupo_critico_autodual"], nombre)
            self.assertEqual(informe["torsion_primal"],
                             informe["torsion_dual"], nombre)
            self.assertEqual(informe["volumen_primal"],
                             informe["volumen_dual"], nombre)

    def test_es_autodual_por_rangos(self):
        k4 = self.grafos["K4"]
        self.assertTrue(au._es_autodual(k4["nodos"], k4["aristas"],
                                        k4["permutacion"]))
        identidad = list(range(len(k4["aristas"])))
        self.assertFalse(au._es_autodual(k4["nodos"], k4["aristas"],
                                         identidad))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_paridad_alterada(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["paridad"]["k33_paridad"] = 0
        with self.assertRaises(AssertionError):
            au._comprobar_autodualidad(mutado)


class TestConoCuadratico(unittest.TestCase):
    """H_ZK_95: recuento proyectivo por subespacios e inclusion-exclusion."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = cc.auditar_cono_cuadratico()

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_mersenne(self):
        grande = self.bloque["casos"]["linea_y_punto_grande"]
        self.assertEqual(grande["primo"], (1 << 127) - 1)
        self.assertEqual(grande["puntos"], (1 << 127) + 1)

    def test_casos_pequenos(self):
        casos = self.bloque["casos"]
        self.assertEqual(casos["linea_y_punto_pequeno"]["puntos"], 7)
        self.assertEqual(casos["sin_punto"]["puntos"], 0)
        self.assertEqual(casos["una_forma"]["puntos"], 11)
        self.assertEqual(casos["proporcional"]["puntos"], 6)
        self.assertEqual(casos["plano_nulo"]["puntos"], 31)
        self.assertEqual(casos["tres_planos"]["puntos"], 0)
        for clave in ("linea_y_punto_pequeno", "sin_punto", "una_forma",
                      "proporcional", "plano_nulo", "tres_planos"):
            self.assertTrue(casos[clave]["coincide"], clave)

    def test_puntos_de_subespacio(self):
        self.assertEqual(cc._puntos(0, 7), 0)
        self.assertEqual(cc._puntos(1, 7), 1)
        self.assertEqual(cc._puntos(2, 7), 8)
        self.assertEqual(cc._puntos(3, 7), 57)

    def test_barrido(self):
        barrido = self.bloque["barrido"]
        self.assertEqual(barrido["total"], 540)
        self.assertEqual(barrido["coinciden"], 540)
        self.assertEqual(barrido["fallos"], 0)
        self.assertIsNone(barrido["primer_fallo"])

    def test_control_una_forma(self):
        control = self.bloque["control_una_forma"]
        self.assertEqual(control["total"], 120)
        self.assertTrue(control["siempre_hay_raya"])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_barrido_alterado(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["barrido"]["fallos"] = 1
        with self.assertRaises(AssertionError):
            cc._comprobar_cono_cuadratico(mutado)


class TestHolonomiaRed(unittest.TestCase):
    """H_ZK_96: factorizacion de menores y frontera de ``Delta_ciclo``."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = hr.auditar_holonomia_red()
        cls.casos = {caso["nombre"]: caso for caso in cls.bloque["casos"]}

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_contraejemplo(self):
        contra = self.bloque["contraejemplo"]
        self.assertEqual(contra["torsion"], 12)
        self.assertEqual(contra["delta_ciclo"], 6)
        self.assertEqual(contra["delta_ciclo_distintos"], [6])
        self.assertEqual(contra["snf"], [1, 1, 1, 1, 12])
        self.assertFalse(contra["delta_ciclo_igual_torsion"])
        self.assertTrue(contra["factorizacion"])

    def test_corpus(self):
        esperados = {"figura8": 2, "theta": 18, "K4": 1,
                     "C3": 13, "C4": 35, "C5": 2311}
        for nombre, torsion in esperados.items():
            self.assertEqual(self.casos[nombre]["torsion"], torsion, nombre)
            self.assertEqual(self.casos[nombre]["delta_ciclo"], torsion, nombre)
            self.assertTrue(self.casos[nombre]["factorizacion"], nombre)

    def test_barrido(self):
        barrido = self.bloque["barrido"]
        self.assertEqual(barrido["total"], 480)
        self.assertEqual(barrido["coinciden"], 104)
        self.assertEqual(barrido["fallos"], 376)
        self.assertEqual(barrido["dependientes_del_arbol"], 301)

    def test_rango_y_holonomia(self):
        rango = self.bloque["rango"]
        self.assertTrue(all(rango["leyes"].values()))
        self.assertEqual(rango["barrido"]["total"], 720)
        self.assertEqual(rango["barrido"]["planos"], 40)
        self.assertEqual(rango["barrido"]["coinciden_D_r"], 720)
        self.assertEqual(rango["barrido"]["coinciden_holonomia"], 720)
        self.assertEqual(rango["barrido"]["coinciden_factor_colgante"], 680)

    def test_contraejemplo_plano(self):
        contra = self.bloque["rango"]["contraejemplo"]
        self.assertEqual((contra["nodos"], contra["rango"]), (3, 2))
        self.assertEqual(contra["D_V"]["mcd"], 0)
        self.assertEqual(contra["D_r"]["mcd"], 1)
        self.assertEqual(contra["torsion"], 1)
        self.assertTrue(contra["holonomia_trivial"])

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_contraejemplo_alterado(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["contraejemplo"]["torsion"] = 6
        with self.assertRaises(AssertionError):
            hr._comprobar_holonomia_red(mutado)


class TestMatroideOrtogonal(unittest.TestCase):
    """H_ZK_97: ``A*`` explicito, unimodularidad y determinante apilada."""

    @classmethod
    def setUpClass(cls):
        cls.bloque = mo.auditar_matroide_ortogonal()
        cls.grafos = {informe["nombre"]: informe
                      for informe in cls.bloque["grafos"]}

    def test_leyes(self):
        self.assertTrue(all(self.bloque["leyes"].values()))
        self.assertTrue(self.bloque["verificado"])

    def test_corpus_tau(self):
        esperados = {"K4": 16, "K5": 125, "K6": 1296, "K33": 81,
                     "K34": 432, "C3": 3, "C4": 4, "C5": 5,
                     "W4": 45, "Q3": 384, "theta": 12}
        for nombre, tau in esperados.items():
            self.assertEqual(self.grafos[nombre]["tau"], tau, nombre)

    def test_ortogonal_y_apilada(self):
        for nombre, informe in self.grafos.items():
            self.assertTrue(informe["ortogonal"], nombre)
            self.assertTrue(informe["ley_determinante"], nombre)
            self.assertEqual(informe["determinante_apilada"],
                             informe["tau"], nombre)

    def test_totalmente_unimodular(self):
        for nombre, informe in self.grafos.items():
            self.assertTrue(informe["tu_ok"], nombre)
            self.assertEqual(informe["unimodular_B"]["malos"], 0, nombre)
            self.assertTrue(informe["b_unitario"], nombre)

    def test_ley_de_unos(self):
        for nombre, informe in self.grafos.items():
            self.assertTrue(informe["ley_unos"], nombre)

    def test_no_planares(self):
        self.assertEqual(set(self.bloque["no_planares"]),
                         {"K5", "K6", "K33", "K34"})
        for nombre in self.bloque["no_planares"]:
            self.assertFalse(self.grafos[nombre]["cota_euler"]["cumple"],
                             nombre)

    def test_muestreo(self):
        muestreo = self.bloque["muestreo"]
        self.assertEqual(muestreo["total"], 120)
        self.assertEqual(muestreo["fallos"], 0)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.bloque))

    def test_rechaza_tau_alterada(self):
        mutado = copy.deepcopy(self.bloque)
        mutado["grafos"][0]["tau"] = 1
        with self.assertRaises(AssertionError):
            mo._comprobar_matroide_ortogonal(mutado)


class TestVerificadorAutonomo(unittest.TestCase):
    """H_ZK_92 a H_ZK_94: el texto autonomo recomputa los bloques."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             cls.espacio)

    def test_recomputa_interseccion(self):
        esperado = self.espacio["v218c_teoria_interseccion_conicas"]()
        self.assertEqual(esperado, self.recibo["interseccion_conicas"])

    def test_recomputa_red_gadgets(self):
        esperado = self.espacio["v218r_teoria_red_gadgets"]()
        self.assertEqual(esperado, self.recibo["red_gadgets"])

    def test_recomputa_autodualidad(self):
        esperado = self.espacio["v218a_teoria_autodualidad"]()
        self.assertEqual(esperado, self.recibo["autodualidad"])

    def test_rechaza_interseccion_alterada(self):
        mutado = copy.deepcopy(self.recibo["interseccion_conicas"])
        mutado["resultante"]["grado_mcd"] = 2
        fallos = []
        self.espacio["v218_verificar_interseccion_conicas"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_red_alterada(self):
        mutado = copy.deepcopy(self.recibo["red_gadgets"])
        mutado["ce_fundamentales"]["mcd_holonomias"] = 2
        fallos = []
        self.espacio["v218_verificar_red_gadgets"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_autodualidad_alterada(self):
        mutado = copy.deepcopy(self.recibo["autodualidad"])
        mutado["grafos"][0]["permutacion"] = [0, 1, 2, 3, 4, 5]
        fallos = []
        self.espacio["v218_verificar_autodualidad"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_recomputa_cono_cuadratico(self):
        esperado = self.espacio["v218q_teoria_cono_cuadratico"]()
        self.assertEqual(esperado, self.recibo["cono_cuadratico"])

    def test_recomputa_holonomia_red(self):
        esperado = self.espacio["v218n_teoria_holonomia_red"]()
        self.assertEqual(esperado, self.recibo["holonomia_red"])

    def test_recomputa_matroide_ortogonal(self):
        esperado = self.espacio["v218o_teoria_matroide_ortogonal"]()
        self.assertEqual(esperado, self.recibo["matroide_ortogonal"])

    def test_rechaza_cono_alterado(self):
        mutado = copy.deepcopy(self.recibo["cono_cuadratico"])
        mutado["barrido"]["fallos"] = 1
        fallos = []
        self.espacio["v218_verificar_cono_cuadratico"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_holonomia_alterada(self):
        mutado = copy.deepcopy(self.recibo["holonomia_red"])
        mutado["contraejemplo"]["torsion"] = 6
        fallos = []
        self.espacio["v218_verificar_holonomia_red"](mutado, fallos)
        self.assertTrue(any("no recomputa" in fallo for fallo in fallos))

    def test_rechaza_ortogonal_alterada(self):
        mutado = copy.deepcopy(self.recibo["matroide_ortogonal"])
        mutado["grafos"][0]["tau"] = 1
        fallos = []
        self.espacio["v218_verificar_matroide_ortogonal"](mutado, fallos)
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
        mutado["red_gadgets"]["theta_seis"]["orden_torsion"] = 1
        mutado = sellar(mutado)
        fallos = verificar_recibo(mutado)
        self.assertTrue(any("red_gadgets" in fallo for fallo in fallos))


class TestDocumentosV218(unittest.TestCase):
    """H_ZK_92 a H_ZK_94: las secciones aparecen en los dos documentos."""

    @classmethod
    def setUpClass(cls):
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_secciones_en_la_teoria(self):
        teoria = self.textos["TEORIA_CIRCUITOS_FP.md"]
        for seccion in (
                "## 92. Intersección de cónicas y cono isótropo en "
                "\\(k_p=3\\) (H_ZK_92)",
                "## 93. Torsión global de redes de gadgets (H_ZK_93)",
                "## 94. Obstrucción de paridad y autodualidad de matroides "
                "(H_ZK_94)",
                "## 95. Recuento proyectivo exacto del cono cuadrático "
                "(H_ZK_95)",
                "## 96. Factorización de menores y frontera de "
                "\\(\\Delta_{\\text{ciclo}}\\) (H_ZK_96)",
                "## 97. Matroide ortogonal explícito y determinante apilada "
                "(H_ZK_97)"):
            self.assertIn(seccion, teoria)

    def test_secciones_en_el_readme(self):
        readme = self.textos["README.md"]
        for seccion in (
                "## Intersección de cónicas y cono isótropo en "
                "\\(k_p=3\\) `v2.18.0`: H_ZK_92",
                "## Torsión global de redes de gadgets `v2.18.0`: H_ZK_93",
                "## Obstrucción de paridad y autodualidad `v2.18.0`: H_ZK_94",
                "## Recuento proyectivo exacto del cono cuadrático "
                "`v2.18.0`: H_ZK_95",
                "## Factorización de menores y frontera de "
                "\\(\\Delta_{\\mathrm{ciclo}}\\) `v2.18.0`: H_ZK_96",
                "## Matroide ortogonal explícito y determinante apilada "
                "`v2.18.0`: H_ZK_97"):
            self.assertIn(seccion, readme)

    def test_leyes_citadas(self):
        for nombre, texto in self.textos.items():
            for etiqueta in ("H_ZK_92", "H_ZK_93", "H_ZK_94",
                             "H_ZK_95", "H_ZK_96", "H_ZK_97"):
                self.assertIn(etiqueta, texto, nombre)
            self.assertIn("2.19.0", texto)
            self.assertIn("auditoria-circuitos-fp/recibo-v219", texto)


class TestCorteV218(unittest.TestCase):
    """El ritual de corte: version, esquema y bloques en el recibo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_y_esquema(self):
        import auditoria_fp
        self.assertEqual(auditoria_fp.__version__, "2.19.0")
        self.assertEqual(ESQUEMA, "auditoria-circuitos-fp/recibo-v219")
        self.assertEqual(self.recibo["version"], "2.19.0")
        self.assertEqual(self.recibo["esquema"], ESQUEMA)

    def test_bloques_nuevos_en_el_recibo(self):
        constructores = {
            "interseccion_conicas": ic.auditar_interseccion_conicas,
            "red_gadgets": rg.auditar_red_gadgets,
            "autodualidad": au.auditar_autodualidad,
            "cono_cuadratico": cc.auditar_cono_cuadratico,
            "holonomia_red": hr.auditar_holonomia_red,
            "matroide_ortogonal": mo.auditar_matroide_ortogonal,
        }
        for clave, constructor in constructores.items():
            self.assertIn(clave, self.recibo)
            self.assertEqual(self.recibo[clave], constructor(), clave)

    def test_estado_incluye_los_seis_hitos(self):
        from auditoria_fp.estado_progresivo import HITOS
        etiquetas = [hito[0] for hito in HITOS]
        claves = [hito[3] for hito in HITOS]
        for etiqueta, clave in (("H_ZK_92", "interseccion_conicas"),
                                ("H_ZK_93", "red_gadgets"),
                                ("H_ZK_94", "autodualidad"),
                                ("H_ZK_95", "cono_cuadratico"),
                                ("H_ZK_96", "holonomia_red"),
                                ("H_ZK_97", "matroide_ortogonal")):
            self.assertIn(etiqueta, etiquetas)
            self.assertIn(clave, claves)
        self.assertEqual(len(self.recibo["estado_progresivo"]["hitos"]),
                         len(HITOS))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo["interseccion_conicas"]))
        self.assertTrue(_sin_float(self.recibo["red_gadgets"]))
        self.assertTrue(_sin_float(self.recibo["autodualidad"]))
        self.assertTrue(_sin_float(self.recibo["cono_cuadratico"]))
        self.assertTrue(_sin_float(self.recibo["holonomia_red"]))
        self.assertTrue(_sin_float(self.recibo["matroide_ortogonal"]))


if __name__ == "__main__":
    unittest.main()
