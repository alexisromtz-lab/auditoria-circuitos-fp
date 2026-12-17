#!/usr/bin/env python3
"""Tests de ``H_ZK_ECO_1``: traductor y auditor de ecosistema FF."""

import json
import os
import shutil
import sys
import tempfile
import unittest
from functools import lru_cache

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import auditoria_ecosistema_ff as eco
import portabilidad_ff_c3_anatomia as ant

RUTA_19 = os.path.join(RAIZ, eco.RUTA_19)


@lru_cache(maxsize=1)
def _recibo():
    cwd = os.getcwd()
    os.chdir(RAIZ)
    try:
        return eco.construir_recibo()
    finally:
        os.chdir(cwd)


@lru_cache(maxsize=1)
def _en_disco():
    with open(os.path.join(RAIZ, eco.RUTA_RECIBO), encoding="utf-8") as fh:
        return json.load(fh)


def _sin_float(obj, ruta="recibo"):
    hallados = []
    if isinstance(obj, float):
        hallados.append(ruta)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            hallados.extend(_sin_float(v, "%s.%s" % (ruta, k)))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            hallados.extend(_sin_float(v, "%s[%d]" % (ruta, i)))
    return hallados


class TestAritmetica(unittest.TestCase):
    def test_bits_min_exacto(self):
        for w, m, t in ((12, 22, 6), (29, 9, 8), (125, 3, 5), (126, 3, 3)):
            b = eco.bits_min(w, m, t)
            x = t * m * ((1 << w) - 1)
            self.assertLess(x, 1 << b)
            self.assertGreaterEqual(x, 1 << (b - 1))

    def test_t_de_bits_inverso(self):
        for w, m, t in ((12, 22, 6), (29, 9, 8), (125, 3, 5), (126, 3, 3)):
            b = eco.bits_min(w, m, t)
            self.assertGreaterEqual(eco.t_de_bits(b, w, m), t)
            self.assertLess(eco.t_de_bits(b - 1, w, m), t)

    def test_resolutor_general_igual_a_port20(self):
        """El resolutor con M explicito coincide con el de PORT_20 en BN254."""
        casos = [(p, w, m) for _n, p, w, m in eco.REFERENCIA]
        casos.append((2 ** 255 - 19, 70, 4))
        for p, w, m in casos:
            n = 2 * m - 1
            for k0 in range(m):
                u = [0] * n
                u[k0] = -1
                a = eco.resolver_gen(p, eco.M_EXTERNO, w, m, u)
                b = ant.resolver(p, w, m, u)
                if b is None or a is None:
                    self.assertEqual(a, b)
                    continue
                self.assertEqual(a["Q"], b["Q_int"])
                self.assertEqual(a["R"], b["R_int"])
                self.assertEqual(a["K"], b["K"])
                self.assertEqual(a["t"], b["t"])


class TestReferencia(unittest.TestCase):
    def setUp(self):
        self.filas = _recibo()["parte_a_referencia"]["cuerpos"]

    def test_cinco_cuerpos(self):
        self.assertEqual([f["cuerpo"] for f in self.filas],
                         ["M31", "BabyBear", "Goldilocks", "BN254",
                          "BLS12-381"])

    def test_reproduce_port19(self):
        for f in self.filas:
            self.assertTrue(f["coincide_port19"], f["cuerpo"])
            self.assertEqual(f["t_min"], f["t_min_port19"])

    def test_umbrales_canonicos(self):
        self.assertEqual({f["cuerpo"]: f["t_min"] for f in self.filas},
                         {"M31": 6, "BabyBear": 6, "Goldilocks": 8,
                          "BN254": 5, "BLS12-381": 3})
        self.assertEqual({f["cuerpo"]: f["w"] for f in self.filas},
                         {"M31": 12, "BabyBear": 12, "Goldilocks": 29,
                          "BN254": 125, "BLS12-381": 126})

    def test_nunca_w86_con_umbral_canonico(self):
        for f in self.filas:
            self.assertNotEqual(f["w"], 86)

    def test_c1_c2(self):
        for f in self.filas:
            self.assertTrue(f["separado_C1_C2"], f["cuerpo"])
            self.assertGreater(f["t_min"], f["t_max_C1"])

    def test_holgura(self):
        h = {f["cuerpo"]: f["bits_min"] - f["w"] for f in self.filas}
        self.assertEqual(h, {"M31": 8, "BabyBear": 8, "Goldilocks": 7,
                             "BN254": 4, "BLS12-381": 4})


class TestVerificador(unittest.TestCase):
    def setUp(self):
        self.casos = _recibo()["parte_c_verificador"]["casos"]

    def test_testigo_en_t_min_y_fallo_en_menos_uno(self):
        for c in self.casos:
            self.assertTrue(c["poliedro_t_min"], c["cuerpo"])
            self.assertFalse(c["poliedro_t_min_menos_1"], c["cuerpo"])

    def test_motivo_del_fallo(self):
        for c in self.casos:
            self.assertTrue(c["motivo_menos_1"])

    def test_testigo_no_vacio(self):
        for c in self.casos:
            self.assertTrue(c["u"])
            self.assertEqual(len(c["u"]), 1)


class TestTraduccion(unittest.TestCase):
    def setUp(self):
        self.b = _recibo()["parte_b_traduccion"]

    def test_cuatro_adaptadores(self):
        claves = [a["clave"] for a in self.b["adaptadores"]]
        self.assertEqual(claves, ["gnark", "circom-ecdsa", "halo2-lib",
                                  "plonky3-sp1"])

    def test_sin_cifras_de_libreria(self):
        """El recibo sellado no atribuye ningun numero a una libreria."""
        for a in self.b["adaptadores"]:
            self.assertIsNone(a["parametros"], a["clave"])
            self.assertEqual(a["estado"], "INDETERMINADO", a["clave"])

    def test_campos_no_confirmados(self):
        for a in self.b["adaptadores"]:
            self.assertFalse(a["campos_confirmados"], a["clave"])

    def test_campos_nativos_declarados(self):
        campos = {a["clave"]: a["campos_nativos"]
                  for a in self.b["adaptadores"]}
        self.assertIn("NbLimbs", campos["gnark"].values())
        self.assertIn("NbBits", campos["gnark"].values())
        self.assertIn("max_limb_bits", campos["halo2-lib"].values())

    def test_semantica(self):
        self.assertIn("t_equiv", self.b["semantica"])
        self.assertIn("insatisfacible", self.b["semantica"])


class TestAuditor(unittest.TestCase):
    def test_sintetico_nunca_afirma(self):
        for clave, params in eco.SINTETICO.items():
            res = eco.auditar(clave, params, False)
            self.assertTrue(res["veredicto"].startswith("PROYECCION-"),
                            res["veredicto"])
            self.assertIn(res["veredicto"].split("-")[1], ("PASS", "FALLA"))

    def test_confirmado_emite_veredicto(self):
        res = eco.auditar("gnark",
                          {"objetivo": "BN254", "M": "BN254", "w": 125,
                           "m": 3, "bits_check": 129}, True)
        self.assertEqual(res["veredicto"], "PASS")
        self.assertEqual(res["t_min"], 5)
        self.assertEqual(res["t_equiv"], 5)
        self.assertEqual(res["margen"], 0)

    def test_cota_insuficiente_falla(self):
        res = eco.auditar("gnark",
                          {"objetivo": "BN254", "M": "BN254", "w": 125,
                           "m": 3, "bits_check": 128}, True)
        self.assertEqual(res["veredicto"], "FALLA")
        self.assertLess(res["t_equiv"], res["t_min"])

    def test_lleva_supuesto(self):
        res = eco.auditar("gnark", eco.SINTETICO["gnark"], False)
        self.assertEqual(res["supuesto_modelo"], eco.SUPUESTO_MODELO)


class TestBorradores(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.mkdtemp(prefix="borradores-")
        eco.generar_borradores(_recibo()["parte_a_referencia"]["cuerpos"],
                               self.dir)

    def tearDown(self):
        shutil.rmtree(self.dir, ignore_errors=True)

    def _leer(self, nombre):
        with open(os.path.join(self.dir, nombre), encoding="utf-8") as fh:
            return fh.read()

    def test_tres_borradores(self):
        self.assertEqual(sorted(os.listdir(self.dir)),
                         ["BORRADOR_CORREOS_B2B.md", "BORRADOR_HN.md",
                          "BORRADOR_ZENODO.md"])

    def test_marcados_y_frenados(self):
        for nombre in os.listdir(self.dir):
            texto = self._leer(nombre)
            self.assertIn("NO publicar", texto)
            self.assertIn("DOI pendiente", texto)

    def test_markdown_sin_rst(self):
        """Sin literales RST; los cercados de codigo son markdown valido."""
        for nombre in os.listdir(self.dir):
            for linea in self._leer(nombre).splitlines():
                if linea.strip().startswith("```"):
                    continue
                self.assertNotIn("``", linea, "%s: %s" % (nombre, linea))

    def test_tabla_certificada(self):
        for nombre in os.listdir(self.dir):
            texto = self._leer(nombre)
            self.assertIn("| BLS12-381 | 255 | 126 | 3 | 3 | 1 | 130 | 4 |",
                          texto)

    def test_w86_no_se_pega_a_umbral_canonico(self):
        """``w=86`` nunca se afirma con ``t_min`` 5 o 3; solo se niega."""
        negaciones = ("no hereda", "no corresponde", "no se traslada",
                      "no debe asociarse", "ni `t_min=3`")
        for nombre in os.listdir(self.dir):
            for linea in self._leer(nombre).splitlines():
                if "w=86" not in linea:
                    continue
                pega = "t_min=5" in linea or "t_min=3" in linea
                if pega:
                    self.assertTrue(
                        any(n in linea for n in negaciones),
                        "afirmacion no negada: %s" % linea)

    def test_la_correccion_esta_presente(self):
        """El borrador corrige explicitamente el error historico de w=86."""
        texto = self._leer("BORRADOR_ZENODO.md")
        self.assertIn("w=86", texto)
        self.assertIn("no debe asociarse", texto)

    def test_correos_anclados(self):
        texto = self._leer("BORRADOR_CORREOS_B2B.md")
        for ad in eco.ADAPTADORES:
            self.assertIn(ad["libreria"], texto)
            self.assertIn(ad["formula"], texto)
        self.assertIn("NbLimbs", texto)
        self.assertIn("max_limb_bits", texto)

    def test_regeneracion_determinista(self):
        otro = tempfile.mkdtemp(prefix="borradores2-")
        try:
            eco.generar_borradores(
                _recibo()["parte_a_referencia"]["cuerpos"], otro)
            for nombre in os.listdir(self.dir):
                with open(os.path.join(otro, nombre), encoding="utf-8") as fh:
                    self.assertEqual(fh.read(), self._leer(nombre))
        finally:
            shutil.rmtree(otro, ignore_errors=True)

    def test_carpeta_propia_sin_colision(self):
        """Los borradores van a una subcarpeta: no pisan a otra sesion."""
        padre = os.path.join("docs", "publicaciones", "borradores")
        self.assertNotEqual(eco.RUTA_BORRADORES, padre)
        self.assertTrue(eco.RUTA_BORRADORES.endswith("h-zk-eco-1"))

    def test_no_toca_la_carpeta_padre(self):
        """Generar no escribe en el repo: solo en un destino explicito."""
        padre = os.path.join(RAIZ, "docs", "publicaciones", "borradores")
        if not os.path.isdir(padre):
            self.skipTest("borradores archivados")
        antes = {}
        for nombre in os.listdir(padre):
            ruta = os.path.join(padre, nombre)
            if os.path.isfile(ruta):
                with open(ruta, "rb") as fh:
                    antes[nombre] = fh.read()
        otro = tempfile.mkdtemp(prefix="padre-")
        try:
            eco.generar_borradores(
                _recibo()["parte_a_referencia"]["cuerpos"], otro)
        finally:
            shutil.rmtree(otro, ignore_errors=True)
        for nombre, contenido in antes.items():
            with open(os.path.join(padre, nombre), "rb") as fh:
                self.assertEqual(fh.read(), contenido,
                                 "%s fue modificado" % nombre)


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertEqual(_sin_float(_recibo()), [])

    def test_sha_y_encadenado(self):
        r = _recibo()
        self.assertEqual(r["sha256"], _en_disco()["sha256"])
        with open(RUTA_19, encoding="utf-8") as fh:
            self.assertEqual(r["refina"]["h-zk-port-19"],
                             json.load(fh)["sha256"])
        self.assertIn("h-zk-port-20", r["refina"])
        self.assertIn("h-zk-port-21", r["refina"])

    def test_en_disco_coincide(self):
        self.assertEqual(_recibo(), _en_disco())

    def test_verifica(self):
        self.assertEqual(eco.verificar_recibo(_en_disco(), rapido=True), [])

    def test_verifica_completo(self):
        if os.environ.get("ECO_RAPIDO") == "1":
            self.skipTest("ECO_RAPIDO=1")
        self.assertEqual(eco.verificar_recibo(_en_disco()), [])

    def test_rechaza_cifra_de_libreria(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_b_traduccion"]["adaptadores"][0]["parametros"] = {
            "w": 64, "m": 4}
        self.assertTrue(any("sella cifras de libreria" in f
                            for f in eco.verificar_recibo(malo, rapido=True)))

    def test_rechaza_campos_confirmados(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_b_traduccion"]["adaptadores"][0][
            "campos_confirmados"] = True
        self.assertTrue(any("confirmados" in f
                            for f in eco.verificar_recibo(malo, rapido=True)))

    def test_rechaza_t_min_alterado(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_a_referencia"]["cuerpos"][0]["t_min"] = 5
        self.assertTrue(any("PORT_19" in f
                            for f in eco.verificar_recibo(malo, rapido=True)))

    def test_rechaza_verificador(self):
        malo = json.loads(json.dumps(_en_disco()))
        casos = malo["parte_c_verificador"]["casos"]
        casos[0]["poliedro_t_min_menos_1"] = True
        self.assertTrue(any("acepta t_min-1" in f
                            for f in eco.verificar_recibo(malo, rapido=True)))

    def test_rechaza_supuesto(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_d_afirmaciones"]["supuesto_modelo"] = "otro"
        self.assertTrue(any("supuesto del modelo" in f
                            for f in eco.verificar_recibo(malo, rapido=True)))

    def test_rechaza_sha(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["sha256"] = "0" * 64
        self.assertIn("sha256 no reproduce", eco.verificar_recibo(malo))

    def test_veredicto(self):
        r = _recibo()
        self.assertIn("DOI pendiente", r["parte_e_veredicto"])
        self.assertEqual(r["esquema"],
                         "auditoria-circuitos-fp/h-zk-eco-1")


if __name__ == "__main__":
    unittest.main()
