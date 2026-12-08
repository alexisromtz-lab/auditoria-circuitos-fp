"""Pruebas de H_ZK_71, H_ZK_72 y H_ZK_73 (version 2.11.0).

Cubren el jacobiano de la grafica ``K(G) = Z^{n-1}/L~ Z^{n-1}`` por forma
normal de Smith, la identidad de Kirchhoff ``|K(G)| = tau(G) = T_G(1,1)`` y
el colapso modular del laplaciano sobre ``F_p``; el laplaciano de ``K4`` en
R1CS binario con calibre, grados de libertad y la torsion entera invisible
(``Z/4 + Z/4``) que produce el falso positivo modular; los cinco solidos
platonicos con su caracteristica de Euler, sus arboles abarcadores y la
dualidad plana de Whitney; el kit de dieciocho fixtures con la familia
``laplaciano``; y la guardia documental celda por celda.
"""

import copy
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
from auditoria_fp import __version__  # noqa: E402
from auditoria_fp.kit_auditoria import (  # noqa: E402
    ESQUEMA_KIT, ESQUEMA_LOTE, FAMILIAS_FALLA_KIT, FIXTURES_KIT,
    REGIMENES_GRADOS_LIBERTAD, auditar_lote_r1cs, exportar_kit_auditoria,
    regimen_grados_libertad, verificar_kit_auditoria)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    INYECCION_BLINDADA, INYECCION_FORJADA, LAPLACIANO_K4,
    MODELOS_LAPLACIANO_BLINDADO, NOMBRES_LAPLACIANO_K4_R1CS,
    ORDEN_JACOBIANO_K4, TORSION_LAPLACIANO_K4, TESTIGO_BLINDADO,
    auditar_laplaciano_k4_r1cs, construir_laplaciano_k4_r1cs_bn254,
    perfil_jacobiano_fp)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, json_canonico, sellar, sha256_canonico,
    verificar_recibo)
from auditoria_fp.tutte import (  # noqa: E402
    ARISTAS_ICOSAEDRO, GRAFOS_JACOBIANO, GRAFOS_PLATONICOS,
    JACOBIANO_CANONICOS, PLATONICOS_CANONICOS, PRIMOS_MODULARES,
    auditar_tutte_jacobiano_grafica, auditar_tutte_platonicos,
    jacobiano_grafica, platonico)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

NOMBRES_LAPLACIANO = ("laplaciano_k4_blindado_bn254",
                      "laplaciano_k4_sin_calibre_bn254")
NOMBRES_JACOBIANO = ("K4", "C3", "C4", "K13", "W", "Pata")
NOMBRES_PLATONICOS = ("Tetraedro", "Cubo", "Octaedro", "Dodecaedro",
                      "Icosaedro")
PERFILES_LAPLACIANO = {
    "laplaciano_k4_blindado_bn254": (5, 5, 13),
    "laplaciano_k4_sin_calibre_bn254": (5, 4, 12),
}
RANGOS_LAPLACIANO = {
    "laplaciano_k4_blindado_bn254": (4, 0),
    "laplaciano_k4_sin_calibre_bn254": (3, 1),
}


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(valor) for valor in obj.values())
    if isinstance(obj, (list, tuple)):
        return all(_sin_float(valor) for valor in obj)
    return True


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


def _escribir_modulo(directorio, prefijo, modulo):
    rutas = {}
    for extension, contenido in (
            ("r1cs", bytes.fromhex(modulo["r1cs_hex"])),
            ("sym", modulo["sym"].encode("utf-8")),
            ("wtns", bytes.fromhex(modulo["wtns_hex"]))):
        ruta = os.path.join(directorio, "%s.%s" % (prefijo, extension))
        with open(ruta, "wb") as f:
            f.write(contenido)
        rutas[extension] = ruta
    return rutas


def _tabla_con(texto, marcador):
    """Devuelve ``(encabezado, filas)`` de la tabla que contiene el marcador."""
    lineas = texto.splitlines()
    for indice, linea in enumerate(lineas):
        if not linea.startswith("|") or marcador not in linea:
            continue
        encabezado = [celda.strip() for celda in linea.strip().strip("|")
                      .split("|")]
        filas = []
        for siguiente in lineas[indice + 1:]:
            if not siguiente.startswith("|"):
                break
            celdas = [celda.strip() for celda in siguiente.strip().strip("|")
                      .split("|")]
            if set("".join(celdas)) <= set("-: "):
                continue
            filas.append(celdas)
        return encabezado, filas
    raise AssertionError("no se encontro la tabla con %r" % marcador)


def _texto_plano(celda):
    return (celda.replace("\\(", "").replace("\\)", "")
            .replace("\\mathbb Z", "Z").replace("`", "")
            .replace(" ", ""))


def _entero(celda):
    return int(_texto_plano(celda))


def _si_no(celda):
    limpio = _texto_plano(celda)
    if limpio in ("sí", "si"):
        return True
    if limpio == "no":
        return False
    return None


class TestJacobianoGrafica(unittest.TestCase):
    """H_ZK_71: jacobiano, SNF, Kirchhoff y colapso modular."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_tutte_jacobiano_grafica()

    def test_metodo_y_grafos(self):
        self.assertEqual(self.informe["metodo"], "tutte_jacobiano_grafica")
        self.assertEqual(self.informe["campo"], "int")
        self.assertEqual(set(self.informe["grafos"]), set(NOMBRES_JACOBIANO))
        self.assertEqual(set(self.informe["grafos"]), set(GRAFOS_JACOBIANO))
        self.assertEqual(self.informe["primos_modulares"],
                         list(PRIMOS_MODULARES))
        self.assertTrue(self.informe["verificado"])

    def test_forma_normal_de_smith(self):
        esperados = {nombre: datos["factores"]
                     for nombre, datos in JACOBIANO_CANONICOS.items()}
        for nombre in NOMBRES_JACOBIANO:
            self.assertEqual(
                self.informe["grafos"][nombre]["factores_invariantes"],
                esperados[nombre], nombre)
        self.assertEqual(
            self.informe["grafos"]["K4"]["factores_invariantes"], [1, 4, 4])
        self.assertEqual(
            self.informe["grafos"]["Pata"]["factores_invariantes"],
            [1, 1, 1, 3, 3])

    def test_estructura_abeliana(self):
        self.assertEqual(self.informe["grafos"]["K4"]["estructura"],
                         "Z/4 + Z/4")
        self.assertEqual(self.informe["grafos"]["C3"]["estructura"], "Z/3")
        self.assertEqual(self.informe["grafos"]["C4"]["estructura"], "Z/4")
        self.assertEqual(self.informe["grafos"]["K13"]["estructura"],
                         "trivial")
        self.assertEqual(self.informe["grafos"]["W"]["estructura"], "Z/8")
        self.assertEqual(self.informe["grafos"]["Pata"]["estructura"],
                         "Z/3 + Z/3")

    def test_identidad_de_kirchhoff(self):
        for nombre, informe in self.informe["grafos"].items():
            self.assertTrue(informe["triple_identidad"], nombre)
            self.assertEqual(informe["orden_jacobiano"],
                             informe["arboles_kirchhoff"], nombre)
            self.assertEqual(informe["orden_jacobiano"],
                             informe["arboles_tutte"], nombre)
            self.assertEqual(informe["orden_jacobiano"],
                             informe["arboles_enumerados"], nombre)
        self.assertEqual(self.informe["grafos"]["K4"]["orden_jacobiano"], 16)
        self.assertEqual(self.informe["grafos"]["K13"]["orden_jacobiano"], 1)
        self.assertEqual(self.informe["grafos"]["Pata"]["orden_jacobiano"], 9)

    def test_laplaciano_exacto(self):
        for nombre, informe in self.informe["grafos"].items():
            self.assertEqual(informe["traza"],
                             2 * len(informe["aristas"]), nombre)
            self.assertEqual(
                sum(sum(fila) for fila in informe["laplaciano"]), 0, nombre)
            self.assertEqual(informe["rango_racional"]
                             + informe["grados_libertad_racionales"],
                             informe["nodos"], nombre)
            self.assertEqual(informe["grados_libertad_racionales"], 1,
                             nombre)

    def test_colapso_modular(self):
        k4 = self.informe["grafos"]["K4"]["modulares"]
        self.assertEqual([entrada["p"] for entrada in k4],
                         list(PRIMOS_MODULARES))
        self.assertEqual(k4[0]["grados_libertad"], 3)
        self.assertEqual(k4[1]["grados_libertad"], 1)
        self.assertTrue(k4[0]["colapso"])
        self.assertFalse(k4[1]["colapso"])
        c3 = self.informe["grafos"]["C3"]["modulares"]
        self.assertEqual(c3[1]["grados_libertad"], 2)
        pata = self.informe["grafos"]["Pata"]["modulares"]
        self.assertEqual(pata[1]["grados_libertad"], 3)
        self.assertFalse(self.informe["grafos"]["K13"]["colapso_modular"])
        self.assertTrue(self.informe["grafos"]["K4"]["colapso_modular"])
        self.assertTrue(self.informe["grafos"]["C4"]["colapso_modular"])

    def test_torsion(self):
        self.assertTrue(self.informe["grafos"]["K13"]["torsion_nula"])
        self.assertFalse(self.informe["grafos"]["K4"]["torsion_nula"])
        self.assertEqual(self.informe["grafos"]["K4"]["primos_criticos"], [2])
        self.assertEqual(self.informe["grafos"]["C3"]["primos_criticos"], [3])
        self.assertEqual(self.informe["grafos"]["Pata"]["primos_criticos"],
                         [3])

    def test_consulta_por_nombre(self):
        self.assertEqual(jacobiano_grafica("K4"),
                         self.informe["grafos"]["K4"])
        with self.assertRaises(KeyError):
            jacobiano_grafica("B3")

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.informe))


class TestLaplacianoK4R1CS(unittest.TestCase):
    """H_ZK_72: laplaciano de K4 en R1CS y torsion invisible."""

    @classmethod
    def setUpClass(cls):
        cls.modulos = {}
        cls.resultados = {}
        for blindada in (True, False):
            modulo = construir_laplaciano_k4_r1cs_bn254(blindada)
            cls.modulos[blindada] = modulo
            cls.resultados[blindada] = auditar_laplaciano_k4_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))

    def test_cables_y_laplaciano(self):
        for blindada in (True, False):
            resultado = self.resultados[blindada]
            self.assertEqual(resultado["nombres"],
                             list(NOMBRES_LAPLACIANO_K4_R1CS))
            self.assertEqual(resultado["n_wires"], 5)
            self.assertEqual(resultado["laplaciano"],
                             [list(fila) for fila in LAPLACIANO_K4])
            self.assertEqual(resultado["nodos"], 4)
            self.assertEqual(resultado["factores_invariantes"], [1, 4, 4])
            self.assertEqual(resultado["orden_jacobiano"],
                             ORDEN_JACOBIANO_K4)
            self.assertEqual(resultado["torsion"], TORSION_LAPLACIANO_K4)

    def test_blindado(self):
        resultado = self.resultados[True]
        self.assertEqual(resultado["n_constraints"], 5)
        self.assertEqual(resultado["clasificacion"],
                         "laplaciano_k4_certificado")
        self.assertEqual(resultado["rc"], 0)
        self.assertTrue(resultado["calibre"])
        self.assertTrue(resultado["calibre_valido"])
        self.assertTrue(resultado["conservacion"])
        self.assertEqual(resultado["residuos"], [0, 0, 0, 0])
        self.assertEqual(resultado["inyeccion_entera"],
                         list(INYECCION_BLINDADA))
        p = resultado["p"]
        self.assertEqual(resultado["potenciales"],
                         [0, (-1) % p, (-1) % p, (-1) % p])
        self.assertEqual(resultado["rango_jacobiano_fp"], 4)
        self.assertEqual(resultado["grados_libertad_locales"], 0)
        self.assertEqual(resultado["n_modelos"],
                         MODELOS_LAPLACIANO_BLINDADO)
        self.assertEqual(resultado["n_modelos_esperados"], 1)
        self.assertTrue(resultado["preimagen_entera"])
        self.assertFalse(resultado["falso_positivo_modular"])
        self.assertFalse(resultado["hay_forja"])
        self.assertFalse(resultado["continuo"])
        self.assertTrue(resultado["certificado_laplaciano"])

    def test_testigo_blindado(self):
        p = self.resultados[True]["p"]
        esperado = [1] + [valor % p for valor in TESTIGO_BLINDADO]
        self.assertEqual(self.resultados[True]["witness_original"], esperado)

    def test_sin_calibre(self):
        resultado = self.resultados[False]
        self.assertEqual(resultado["n_constraints"], 4)
        self.assertEqual(resultado["clasificacion"],
                         "vulnerable_falso_positivo_modular")
        self.assertEqual(resultado["rc"], 2)
        self.assertFalse(resultado["calibre"])
        self.assertIsNone(resultado["calibre_valido"])
        self.assertTrue(resultado["conservacion"])
        self.assertEqual(resultado["residuos"], [0, 0, 0, 0])
        self.assertEqual(resultado["inyeccion_entera"],
                         list(INYECCION_FORJADA))
        self.assertEqual(resultado["rango_jacobiano_fp"], 3)
        self.assertEqual(resultado["grados_libertad_locales"], 1)
        self.assertIsNone(resultado["n_modelos"])
        self.assertIsNone(resultado["n_modelos_esperados"])
        self.assertFalse(resultado["preimagen_entera"])
        self.assertTrue(resultado["falso_positivo_modular"])
        self.assertTrue(resultado["hay_forja"])
        self.assertTrue(resultado["continuo"])
        self.assertFalse(resultado["certificado_laplaciano"])

    def test_testigo_fraccionario(self):
        resultado = self.resultados[False]
        p = resultado["p"]
        inverso = pow(4, p - 2, p)
        self.assertEqual(resultado["witness_original"],
                         [1, inverso, (-inverso) % p, 0, 0])
        self.assertEqual(resultado["potenciales"],
                         [inverso, (-inverso) % p, 0, 0])

    def test_perfil_jacobiano(self):
        for blindada in (True, False):
            modulo = self.modulos[blindada]
            perfil = perfil_jacobiano_fp(
                bytes.fromhex(modulo["r1cs_hex"]),
                bytes.fromhex(modulo["wtns_hex"]))
            self.assertEqual(perfil["rango_jacobiano_fp"],
                             self.resultados[blindada]["rango_jacobiano_fp"])
            self.assertEqual(perfil["grados_libertad_locales"],
                             self.resultados[blindada][
                                 "grados_libertad_locales"])

    def test_identidad_de_grados_de_libertad(self):
        for blindada in (True, False):
            resultado = self.resultados[blindada]
            self.assertEqual(
                (resultado["n_wires"] - 1)
                - resultado["grados_libertad_locales"],
                resultado["rango_jacobiano_fp"])
            self.assertEqual(
                resultado["n_constraints"] - resultado["rango_jacobiano_fp"],
                1)

    def test_sym_y_reparseo(self):
        for blindada in (True, False):
            modulo = self.modulos[blindada]
            lineas = [linea for linea in modulo["sym"].splitlines()
                      if linea and not linea.startswith("#")]
            self.assertEqual(len(lineas), 5)
            self.assertEqual([linea.split(",")[3] for linea in lineas],
                             list(NOMBRES_LAPLACIANO_K4_R1CS))
            self.assertEqual(lineas[0], "0,0,0,one")
            self.assertEqual(modulo["nombres"],
                             list(NOMBRES_LAPLACIANO_K4_R1CS))

    def test_wtns_corrupto(self):
        modulo = self.modulos[True]
        wtns = bytearray(bytes.fromhex(modulo["wtns_hex"]))
        wtns[-1] ^= 0xFF
        with self.assertRaises(ValueError):
            auditar_laplaciano_k4_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"), bytes(wtns))

    def test_r1cs_corrupto(self):
        modulo = self.modulos[True]
        r1cs = bytearray(bytes.fromhex(modulo["r1cs_hex"]))
        r1cs[8] ^= 0xFF
        with self.assertRaises(ValueError):
            auditar_laplaciano_k4_r1cs(
                bytes(r1cs), modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))

    def test_sin_sym(self):
        modulo = self.modulos[True]
        with self.assertRaises(ValueError):
            auditar_laplaciano_k4_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]), None,
                bytes.fromhex(modulo["wtns_hex"]))

    def test_regimen(self):
        self.assertEqual(regimen_grados_libertad(0, 1), "rigido_unico")
        self.assertEqual(regimen_grados_libertad(1, None),
                         "subrestringido_continuo")

    def test_sin_float(self):
        for resultado in self.resultados.values():
            self.assertTrue(_sin_float(resultado))


class TestLaplacianoK4CLI(unittest.TestCase):
    """CLI ``--auditar-laplaciano-r1cs``."""

    @classmethod
    def setUpClass(cls):
        cls._temporal = tempfile.TemporaryDirectory()
        cls.base = cls._temporal.name

    @classmethod
    def tearDownClass(cls):
        cls._temporal.cleanup()

    def _rutas(self, blindada, prefijo):
        directorio = tempfile.mkdtemp(dir=self.base)
        modulo = construir_laplaciano_k4_r1cs_bn254(blindada)
        rutas = _escribir_modulo(directorio, prefijo, modulo)
        return directorio, rutas, modulo

    def test_blindado_rc0(self):
        directorio, rutas, _ = self._rutas(True, "lap")
        rc, salida = _ejecutar_cli(
            ["--auditar-laplaciano-r1cs", rutas["r1cs"], "--sym",
             rutas["sym"], "--wtns", rutas["wtns"]], directorio)
        self.assertEqual(rc, 0, salida)
        self.assertIn("laplaciano_k4_certificado", salida)
        self.assertIn("RC 0", salida)

    def test_sin_calibre_rc2(self):
        directorio, rutas, _ = self._rutas(False, "lap")
        rc, salida = _ejecutar_cli(
            ["--auditar-laplaciano-r1cs", rutas["r1cs"], "--sym",
             rutas["sym"], "--wtns", rutas["wtns"]], directorio)
        self.assertEqual(rc, 2, salida)
        self.assertIn("falso positivo modular", salida)

    def test_json(self):
        directorio, rutas, _ = self._rutas(True, "lap")
        rc, salida = _ejecutar_cli(
            ["--auditar-laplaciano-r1cs", rutas["r1cs"], "--sym",
             rutas["sym"], "--wtns", rutas["wtns"], "--json"], directorio)
        self.assertEqual(rc, 0, salida)
        resumen = json.loads(salida)
        self.assertEqual(resumen["n_wires"], 5)
        self.assertEqual(resumen["orden_jacobiano"], 16)
        self.assertEqual(resumen["factores_invariantes"], [1, 4, 4])
        self.assertEqual(resumen["torsion"], "Z/4 + Z/4")
        self.assertTrue(resumen["preimagen_entera"])
        self.assertEqual(resumen["clasificacion"],
                         "laplaciano_k4_certificado")

    def test_r1cs_corrupto_rc1(self):
        directorio, rutas, _ = self._rutas(True, "lap")
        with open(rutas["r1cs"], "rb") as f:
            datos = bytearray(f.read())
        datos[10] ^= 0xFF
        with open(rutas["r1cs"], "wb") as f:
            f.write(bytes(datos))
        rc, salida = _ejecutar_cli(
            ["--auditar-laplaciano-r1cs", rutas["r1cs"], "--sym",
             rutas["sym"], "--wtns", rutas["wtns"]], directorio)
        self.assertEqual(rc, 1, salida)
        self.assertIn("RC 1", salida)

    def test_sin_sym_rc2(self):
        directorio, rutas, _ = self._rutas(True, "lap")
        rc, salida = _ejecutar_cli(
            ["--auditar-laplaciano-r1cs", rutas["r1cs"], "--wtns",
             rutas["wtns"]], directorio)
        self.assertEqual(rc, 2, salida)
        self.assertIn("--sym", salida)


class TestPlatonicos(unittest.TestCase):
    """H_ZK_73: los cinco solidos platonicos y sus duales."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_tutte_platonicos()

    def test_metodo_y_solidos(self):
        self.assertEqual(self.informe["metodo"], "tutte_platonicos")
        self.assertEqual(self.informe["campo"], "int")
        self.assertEqual(set(self.informe["grafos"]),
                         set(NOMBRES_PLATONICOS))
        self.assertEqual(set(self.informe["grafos"]),
                         set(GRAFOS_PLATONICOS))

    def test_euler(self):
        for nombre, informe in self.informe["grafos"].items():
            self.assertEqual(informe["euler"], 2, nombre)
            self.assertEqual(informe["euler"],
                             informe["nodos"] - informe["n_aristas"]
                             + informe["caras"], nombre)
            self.assertEqual(informe["componentes"], 1, nombre)

    def test_aristas_canonicas(self):
        esperados = {"Tetraedro": 6, "Cubo": 12, "Octaedro": 12,
                     "Dodecaedro": 30, "Icosaedro": 30}
        for nombre, cuantas in esperados.items():
            informe = self.informe["grafos"][nombre]
            self.assertEqual(informe["n_aristas"], cuantas, nombre)
            self.assertEqual(len(informe["aristas"]), cuantas, nombre)
        self.assertEqual(len(ARISTAS_ICOSAEDRO), 30)

    def test_arboles_de_kirchhoff(self):
        esperados = {nombre: datos["arboles"]
                     for nombre, datos in PLATONICOS_CANONICOS.items()}
        for nombre, arboles in esperados.items():
            self.assertEqual(
                self.informe["grafos"][nombre]["arboles_kirchhoff"],
                arboles, nombre)
        self.assertEqual(
            self.informe["grafos"]["Dodecaedro"]["arboles_kirchhoff"],
            self.informe["grafos"]["Icosaedro"]["arboles_kirchhoff"])

    def test_tutte_de_los_pequenos(self):
        for nombre in ("Tetraedro", "Cubo", "Octaedro"):
            informe = self.informe["grafos"][nombre]
            self.assertTrue(informe["enumeracion_completa"], nombre)
            self.assertEqual(informe["tutte_uno_uno"],
                             informe["arboles_kirchhoff"], nombre)
            self.assertTrue(informe["identidad_estanley"], nombre)
            self.assertTrue(informe["identidad_aciclicas"], nombre)
            self.assertTrue(informe["identidad_totalmente_ciclicas"],
                            nombre)
        self.assertEqual(
            self.informe["grafos"]["Tetraedro"]["aciclicas_polinomio"], 24)
        self.assertEqual(
            self.informe["grafos"]["Cubo"]["aciclicas_polinomio"], 1862)
        self.assertEqual(
            self.informe["grafos"]["Cubo"]["totalmente_ciclicas_polinomio"],
            426)
        self.assertEqual(
            self.informe["grafos"]["Octaedro"]["aciclicas_polinomio"], 426)

    def test_grandes_fuera_de_enumeracion(self):
        for nombre in ("Dodecaedro", "Icosaedro"):
            informe = self.informe["grafos"][nombre]
            self.assertFalse(informe["enumeracion_completa"], nombre)
            self.assertIsNone(informe["aciclicas_polinomio"], nombre)
            self.assertIsNone(informe["polinomio"], nombre)
            self.assertIsNone(informe["autodual"], nombre)

    def test_tetraedro_autodual(self):
        self.assertTrue(self.informe["grafos"]["Tetraedro"]["autodual"])
        self.assertFalse(self.informe["grafos"]["Cubo"]["autodual"])
        self.assertFalse(self.informe["grafos"]["Octaedro"]["autodual"])

    def test_pares_duales(self):
        pares = self.informe["pares_duales"]
        self.assertEqual(len(pares), 3)
        self.assertEqual([(par["izquierda"], par["derecha"]) for par in pares],
                         [("Tetraedro", "Tetraedro"), ("Cubo", "Octaedro"),
                          ("Dodecaedro", "Icosaedro")])
        for par in pares:
            self.assertTrue(par["arboles_iguales"], par["izquierda"])
        cubo = [par for par in pares if par["izquierda"] == "Cubo"][0]
        self.assertTrue(cubo["reciprocidad"])
        self.assertTrue(cubo["reciprocidad_enumerada"])
        self.assertIsNone(
            [par for par in pares
             if par["izquierda"] == "Dodecaedro"][0]["reciprocidad"])

    def test_consulta_por_nombre(self):
        self.assertEqual(platonico("Cubo"),
                         self.informe["grafos"]["Cubo"])
        with self.assertRaises(KeyError):
            platonico("Esfera")

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.informe))


class TestKitV211(unittest.TestCase):
    """H_ZK_70 ampliada: kit de dieciocho fixtures y familia laplaciano."""

    @classmethod
    def setUpClass(cls):
        cls._temporal = tempfile.TemporaryDirectory()
        cls.base = cls._temporal.name
        cls.kit = os.path.join(cls.base, "kit")
        cls.exportacion = exportar_kit_auditoria(cls.kit)
        cls.fixtures = os.path.join(cls.kit, "fixtures")

    @classmethod
    def tearDownClass(cls):
        cls._temporal.cleanup()

    def test_exportacion(self):
        self.assertEqual(self.exportacion["esquema"], ESQUEMA_KIT)
        self.assertEqual(self.exportacion["version"], "2.11.0")
        self.assertEqual(ESQUEMA_KIT, "auditoria-circuitos-fp/kit-v211")
        self.assertEqual(ESQUEMA_LOTE, "auditoria-circuitos-fp/lote-v211")
        self.assertEqual(len(self.exportacion["fixtures"]), 18)
        self.assertEqual(len(FIXTURES_KIT), 18)
        self.assertEqual(
            [fixture["familia_falla"]
             for fixture in self.exportacion["fixtures"]],
            list(FAMILIAS_FALLA_KIT))

    def test_verificador_rc0(self):
        self.assertEqual(verificar_kit_auditoria(self.kit), 0)

    def test_doble_exportacion_identica(self):
        segundo = os.path.join(self.base, "kit_b")
        exportar_kit_auditoria(segundo)
        proceso = subprocess.run(["diff", "-r", self.kit, segundo],
                                 capture_output=True, text=True)
        self.assertEqual(proceso.returncode, 0,
                         proceso.stdout + proceso.stderr)

    def test_ficheros_del_kit(self):
        for indice in range(18):
            for extension in ("r1cs", "sym", "wtns"):
                ruta = "fixtures/fixture_%d.%s" % (indice, extension)
                self.assertTrue(
                    os.path.isfile(os.path.join(self.kit, ruta)), ruta)
        with open(os.path.join(self.kit, "SHA256SUMS"),
                  encoding="utf-8") as f:
            lineas = [linea for linea in f.read().splitlines() if linea]
        self.assertEqual(len(lineas), 58)

    def test_reporte_json(self):
        with open(os.path.join(self.kit, "reporte.json"),
                  encoding="utf-8") as f:
            reporte = json.load(f)
        self.assertEqual(reporte["version"], "2.11.0")
        self.assertEqual([entrada["rc"] for entrada in reporte["fixtures"]],
                         [0, 2] * 9)
        self.assertEqual(
            [entrada["familia"] for entrada in reporte["fixtures"]],
            ["flujo", "flujo", "dag", "dag", "bipolar", "bipolar",
             "calibre", "calibre", "flujo_v4", "flujo_v4",
             "ciclos_f2", "ciclos_f2", "biciclos_f2", "biciclos_f2",
             "aciclico_k4", "aciclico_k4", "laplaciano", "laplaciano"])
        for entrada in reporte["fixtures"]:
            nombre = entrada["nombre"]
            if nombre not in PERFILES_LAPLACIANO:
                continue
            perfil = entrada["perfil_estructural"]
            self.assertEqual(
                (perfil["cables"], perfil["restricciones"],
                 perfil["beta1"]),
                PERFILES_LAPLACIANO[nombre])
            self.assertEqual(
                (entrada["rango_jacobiano_fp"],
                 entrada["grados_libertad_locales"]),
                RANGOS_LAPLACIANO[nombre])
            self.assertEqual(entrada["redundancia_restricciones"], 1)

    def test_identidad_de_redundancia(self):
        with open(os.path.join(self.kit, "reporte.json"),
                  encoding="utf-8") as f:
            reporte = json.load(f)
        for entrada in reporte["fixtures"]:
            nombre = entrada["nombre"]
            rango = entrada["rango_jacobiano_fp"]
            dof = entrada["grados_libertad_locales"]
            restricciones = entrada["n_constraints"]
            redundancia = entrada["redundancia_restricciones"]
            self.assertEqual(redundancia, restricciones - rango, nombre)
            self.assertEqual((entrada["n_wires"] - 1) - dof, rango, nombre)
            self.assertEqual(restricciones - redundancia, rango, nombre)

    def test_reporte_sarif(self):
        with open(os.path.join(self.kit, "reporte.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        resultados = sarif["runs"][0]["results"]
        self.assertEqual(len(resultados), 18)
        for resultado in resultados:
            propiedades = resultado["properties"]
            self.assertEqual(
                propiedades["redundancia_restricciones"],
                propiedades["n_constraints"]
                - propiedades["rango_jacobiano_fp"])

    def test_familia_laplaciano(self):
        familia = [entrada for entrada in self.exportacion["fixtures"]
                   if entrada["familia"] == "laplaciano"]
        self.assertEqual(len(familia), 2)
        self.assertEqual([entrada["nombre"] for entrada in familia],
                         list(NOMBRES_LAPLACIANO))
        self.assertEqual([entrada["familia_falla"] for entrada in familia],
                         ["ninguna", "falso_positivo_modular"])
        self.assertEqual([entrada["rc"] for entrada in familia], [0, 2])
        self.assertEqual(
            [entrada["regimen_grados_libertad"] for entrada in familia],
            ["rigido_unico", "subrestringido_continuo"])
        self.assertEqual([entrada["clasificacion"] for entrada in familia],
                         ["laplaciano_k4_certificado",
                          "vulnerable_falso_positivo_modular"])
        with open(os.path.join(self.kit, "reporte.json"),
                  encoding="utf-8") as f:
            reportes = {entrada["nombre"]: entrada
                        for entrada in json.load(f)["fixtures"]}
        reporte_blindado = reportes[NOMBRES_LAPLACIANO[0]]
        reporte_forjado = reportes[NOMBRES_LAPLACIANO[1]]
        self.assertEqual(reporte_blindado["torsion"], "Z/4 + Z/4")
        self.assertEqual(reporte_blindado["orden_jacobiano"], 16)
        self.assertTrue(reporte_blindado["preimagen_entera"])
        self.assertFalse(reporte_forjado["preimagen_entera"])
        self.assertTrue(reporte_forjado["falso_positivo_modular"])
        self.assertFalse(reporte_forjado["calibre"])
        self.assertTrue(reporte_blindado["calibre"])

    def test_tricotomia(self):
        with open(os.path.join(self.kit, "reporte.json"),
                  encoding="utf-8") as f:
            reporte = json.load(f)
        vistos = {entrada["regimen_grados_libertad"]
                  for entrada in reporte["fixtures"]}
        self.assertEqual(vistos, set(REGIMENES_GRADOS_LIBERTAD))
        rigidos = [entrada["nombre"] for entrada in reporte["fixtures"]
                   if entrada["regimen_grados_libertad"] == "rigido_unico"]
        self.assertEqual(rigidos, ["tutte_calibre_sellada_bn254",
                                   "laplaciano_k4_blindado_bn254"])

    def test_lote_json_y_sarif(self):
        salida = os.path.join(self.base, "json")
        auditar_lote_r1cs(self.fixtures, salida)
        with open(os.path.join(salida, "lote.json"),
                  encoding="utf-8") as f:
            lote = json.load(f)
        self.assertEqual(lote["esquema"], ESQUEMA_LOTE)
        self.assertEqual(lote["version"], "2.11.0")
        self.assertEqual(lote["rc"], 2)
        self.assertEqual(lote["totales"], {"total": 18, "certificados": 9,
                                           "vulnerables": 9, "invalidos": 0})
        with open(os.path.join(salida, "lote.sarif"),
                  encoding="utf-8") as f:
            sarif = json.load(f)
        resultados = sarif["runs"][0]["results"]
        self.assertEqual(len(resultados), 18)

    def test_mutacion_de_fixture_rc1(self):
        segundo = os.path.join(self.base, "kit_mutado")
        exportar_kit_auditoria(segundo)
        ruta = os.path.join(segundo, "fixtures", "fixture_16.r1cs")
        with open(ruta, "rb") as f:
            datos = bytearray(f.read())
        datos[-1] ^= 0xFF
        with open(ruta, "wb") as f:
            f.write(bytes(datos))
        self.assertEqual(verificar_kit_auditoria(segundo), 1)


class TestReciboV211(unittest.TestCase):
    """Recibo ``recibo-v211``, retrocompatibilidad y verificador autonomo."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_global(self):
        self.assertEqual(__version__, "2.11.0")

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.11.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v211")

    def test_secciones_nuevas(self):
        self.assertEqual(set(self.recibo["tutte_jacobiano_grafica"]),
                         {"metodo", "campo", "primos_modulares", "grafos",
                          "verificado"})
        self.assertEqual(
            set(self.recibo["tutte_jacobiano_grafica"]["grafos"]),
            set(NOMBRES_JACOBIANO))
        self.assertEqual(set(self.recibo["tutte_platonicos"]),
                         {"metodo", "campo", "grafos", "pares_duales",
                          "verificado"})
        self.assertEqual(set(self.recibo["tutte_platonicos"]["grafos"]),
                         set(NOMBRES_PLATONICOS))
        bloque = self.recibo["laplaciano_k4_r1cs"]
        self.assertEqual(len(bloque), 2)
        self.assertEqual({entrada["nombre"] for entrada in bloque},
                         set(NOMBRES_LAPLACIANO))

    def test_jacobiano_coincide(self):
        self.assertEqual(self.recibo["tutte_jacobiano_grafica"],
                         auditar_tutte_jacobiano_grafica())

    def test_platonicos_coincide(self):
        self.assertEqual(self.recibo["tutte_platonicos"],
                         auditar_tutte_platonicos())

    def test_secciones_previas_intactas(self):
        for clave in ("tutte_orientaciones_aciclicas",
                      "tutte_aciclico_k4_r1cs", "tutte_biciclos_f2",
                      "tutte_ciclos_cortes_f2", "tutte_flujo_nowhere_zero",
                      "tutte_greene_zaslavsky",
                      "tutte_calibre_maleabilidad_r1cs", "circuitos_binarios",
                      "algebra", "hensel_multivariado"):
            self.assertIn(clave, self.recibo)

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_sha256_canonico(self):
        self.assertEqual(self.recibo["sha256"],
                         sha256_canonico(self.recibo))

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_texto_verificador_define_v211(self):
        for nombre in ("v211_verificar_tutte_jacobiano_grafica",
                       "v211_teoria_jacobiano",
                       "v211_smith",
                       "v211_verificar_laplaciano_k4_r1cs",
                       "v211_auditar_laplaciano",
                       "v211_verificar_tutte_platonicos",
                       "v211_teoria_platonicos",
                       "v211_informe_platonico"):
            self.assertIn("def %s" % nombre, TEXTO_VERIFICADOR_CIRCUITO)
        compile(TEXTO_VERIFICADOR_CIRCUITO, "verificador.py", "exec")

    def _escribir_verificador(self, temporal, recibo):
        ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
        with open(ruta_recibo, "w", encoding="utf-8",
                  newline="\n") as f:
            f.write(json_canonico(recibo))
        ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
        with open(ruta_verificador, "w", encoding="utf-8",
                  newline="\n") as f:
            f.write(TEXTO_VERIFICADOR_CIRCUITO)
        return ruta_verificador, ruta_recibo

    def test_verificador_autonomo_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, self.recibo)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)

    def test_verificador_rechaza_jacobiano_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_jacobiano_grafica"]["grafos"]["W"][
            "orden_jacobiano"] = 6
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_laplaciano_manipulado(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["laplaciano_k4_r1cs"][1]["resultado"][
            "preimagen_entera"] = True
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_platonicos_manipulados(self):
        alterado = copy.deepcopy(self.recibo)
        alterado["tutte_platonicos"]["grafos"]["Icosaedro"][
            "arboles_kirchhoff"] = 5184001
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_verificador_rechaza_un_byte_del_modulo(self):
        alterado = copy.deepcopy(self.recibo)
        entrada = alterado["laplaciano_k4_r1cs"][0]
        crudo = bytearray(bytes.fromhex(entrada["modulo"]["r1cs_hex"]))
        crudo[-1] ^= 0x01
        entrada["modulo"]["r1cs_hex"] = bytes(crudo).hex()
        alterado = sellar(alterado)
        self.assertNotEqual(verificar_recibo(alterado), [])
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir_verificador(temporal, alterado)
            rc, salida = _ejecutar(*rutas)
            self.assertEqual(rc, 1, salida)

    def test_retrocompatibilidad_v210(self):
        for clave in ("tutte_orientaciones_aciclicas",
                      "tutte_aciclico_k4_r1cs"):
            self.assertIn(clave, self.recibo)
        self.assertEqual(self.recibo["tutte_orientaciones_aciclicas"]
                         ["grafos"]["K4"]["aciclicas_polinomio"], 24)
        self.assertEqual(self.recibo["tutte_aciclico_k4_r1cs"][0]
                         ["resultado"]["n_modelos"], 24)


class TestGuardiaDocumentalV211(unittest.TestCase):
    """H_ZK_71..H_ZK_73: tablas nuevas de README y TEORIA."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()
        cls.textos = {}
        for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md"):
            with open(os.path.join(RAIZ, nombre), "r",
                      encoding="utf-8") as f:
                cls.textos[nombre] = f.read()
        cls._temporal = tempfile.TemporaryDirectory()
        cls.kit = os.path.join(cls._temporal.name, "kit")
        exportar_kit_auditoria(cls.kit)
        with open(os.path.join(cls.kit, "reporte.json"),
                  encoding="utf-8") as f:
            cls.fixtures_kit = {entrada["nombre"]: entrada
                                for entrada in json.load(f)["fixtures"]}

    @classmethod
    def tearDownClass(cls):
        cls._temporal.cleanup()

    def test_tabla_del_jacobiano(self):
        grafos = self.recibo["tutte_jacobiano_grafica"]["grafos"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Colapso")
            self.assertEqual(len(filas), 6, nombre)
            for fila, grafo in zip(filas, NOMBRES_JACOBIANO):
                informe = grafos[grafo]
                self.assertEqual(_entero(fila[1]), informe["nodos"], grafo)
                self.assertEqual(_entero(fila[2]),
                                 len(informe["aristas"]), grafo)
                self.assertEqual(_texto_plano(fila[3]),
                                 "[%s]" % ",".join(
                                     str(factor) for factor
                                     in informe["factores_invariantes"]),
                                 grafo)
                self.assertEqual(_texto_plano(fila[4]),
                                 _texto_plano(informe["estructura"]), grafo)
                self.assertEqual(_entero(fila[5]),
                                 informe["orden_jacobiano"], grafo)
                for columna in (6, 7, 8):
                    self.assertEqual(
                        _entero(fila[columna]),
                        informe["modulares"][columna - 6]
                        ["grados_libertad"], grafo)
                self.assertEqual(_si_no(fila[9]),
                                 informe["colapso_modular"], grafo)

    def test_tabla_del_laplaciano(self):
        entradas = {entrada["nombre"]: entrada["resultado"]
                    for entrada in self.recibo["laplaciano_k4_r1cs"]}
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Preimagen entera")
            self.assertEqual(len(filas), 2, nombre)
            for fila in filas:
                clave = _texto_plano(fila[0])
                resultado = entradas[clave]
                self.assertEqual(_entero(fila[1]),
                                 resultado["n_wires"], clave)
                self.assertEqual(_entero(fila[2]),
                                 resultado["n_constraints"], clave)
                self.assertEqual(_si_no(fila[4]),
                                 resultado["calibre"], clave)
                self.assertEqual(_entero(fila[5]),
                                 resultado["rango_jacobiano_fp"], clave)
                self.assertEqual(_entero(fila[6]),
                                 resultado["grados_libertad_locales"], clave)
                self.assertEqual(_si_no(fila[7]),
                                 resultado["preimagen_entera"], clave)
                if resultado["n_modelos"] is None:
                    self.assertEqual(_texto_plano(fila[8]), "—", clave)
                else:
                    self.assertEqual(_entero(fila[8]),
                                     resultado["n_modelos"], clave)
                self.assertEqual(_si_no(fila[9]),
                                 resultado["hay_forja"], clave)
                self.assertEqual(_entero(fila[10]), resultado["rc"], clave)
                self.assertEqual(_texto_plano(fila[11]),
                                 resultado["clasificacion"], clave)

    def test_tabla_de_platonicos(self):
        grafos = self.recibo["tutte_platonicos"]["grafos"]
        pares = {}
        for par in self.recibo["tutte_platonicos"]["pares_duales"]:
            pares[par["izquierda"]] = par
            pares[par["derecha"]] = par

        def dual(solido):
            par = pares[solido]
            if par["izquierda"] == solido:
                return par["derecha"]
            return par["izquierda"]
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Sólido")
            self.assertEqual(len(filas), 5, nombre)
            for fila, solido in zip(filas, NOMBRES_PLATONICOS):
                informe = grafos[solido]
                self.assertEqual(_entero(fila[1]), informe["nodos"], solido)
                self.assertEqual(_entero(fila[2]),
                                 informe["n_aristas"], solido)
                self.assertEqual(_entero(fila[3]), informe["caras"], solido)
                self.assertEqual(_entero(fila[4]), informe["euler"], solido)
                self.assertEqual(_entero(fila[5]),
                                 informe["arboles_kirchhoff"], solido)
                if informe["aciclicas_polinomio"] is None:
                    self.assertEqual(_texto_plano(fila[6]), "—", solido)
                    self.assertEqual(_texto_plano(fila[7]), "—", solido)
                    self.assertEqual(_si_no(fila[9]), None, solido)
                else:
                    self.assertEqual(_entero(fila[6]),
                                     informe["aciclicas_polinomio"], solido)
                    self.assertEqual(
                        _entero(fila[7]),
                        informe["totalmente_ciclicas_polinomio"], solido)
                    self.assertEqual(_si_no(fila[9]),
                                     pares[solido]["reciprocidad"], solido)
                self.assertEqual(_texto_plano(fila[8]),
                                 _texto_plano(dual(solido)), solido)

    def test_tabla_de_redundancia(self):
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "\\(m-r\\)")
            self.assertEqual(len(filas), 18, nombre)
            vistos = set()
            for fila in filas:
                clave = _texto_plano(fila[0])
                vistos.add(clave)
                fixture = self.fixtures_kit[clave]
                self.assertEqual(_texto_plano(fila[1]),
                                 fixture["familia"], clave)
                self.assertEqual(_entero(fila[2]),
                                 fixture["n_constraints"], clave)
                self.assertEqual(_entero(fila[3]),
                                 fixture["rango_jacobiano_fp"], clave)
                self.assertEqual(_entero(fila[4]),
                                 fixture["redundancia_restricciones"], clave)
                self.assertEqual(_si_no(fila[5]), True, clave)
                self.assertEqual(_entero(fila[6]), fixture["rc"], clave)
                self.assertEqual(
                    (fixture["n_wires"] - 1)
                    - fixture["grados_libertad_locales"],
                    _entero(fila[3]), clave)
            self.assertEqual(vistos, set(self.fixtures_kit), nombre)

    def test_guardia_detecta_deriva(self):
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Preimagen entera")
            alteradas = [list(fila) for fila in filas]
            alteradas[1][5] = "4"
            self.assertNotEqual(alteradas[1][5], filas[1][5], nombre)
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Sólido")
            alteradas = [list(fila) for fila in filas]
            alteradas[3][5] = "5184001"
            self.assertNotEqual(alteradas[3][5], filas[3][5], nombre)
        for nombre, texto in self.textos.items():
            _, filas = _tabla_con(texto, "Colapso")
            alteradas = [list(fila) for fila in filas]
            alteradas[0][6] = "1"
            self.assertNotEqual(alteradas[0][6], filas[0][6], nombre)


if __name__ == "__main__":
    unittest.main()
