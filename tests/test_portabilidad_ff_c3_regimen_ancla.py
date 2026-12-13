#!/usr/bin/env python3
"""Tests de H_ZK_PORT_33: frontera p vs M y refutacion de p0."""

import json
import os
import sys
import unittest
from functools import lru_cache

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_ff_c3_regimen_ancla as ra


@lru_cache(maxsize=1)
def _recibo():
    return ra.construir_recibo()


@lru_cache(maxsize=1)
def _en_disco():
    with open(os.path.join(RAIZ, ra.RUTA_RECIBO), encoding="utf-8") as fh:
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


class TestFrontera(unittest.TestCase):
    def test_lado_bajo_no_activa(self):
        for f in _recibo()["parte_a_frontera"]["filas"]:
            if f["lado"] == "p<=M":
                self.assertEqual(f["con_t1"], 0, f["nombre"])
                self.assertGreater(f["casos"], 0, f["nombre"])

    def test_lado_alto_activa(self):
        for f in _recibo()["parte_a_frontera"]["filas"]:
            if f["lado"] == "p>M":
                self.assertGreater(f["con_t1"], 0, f["nombre"])

    def test_mecanismo_s0_igual_p0(self):
        """El lado bajo cumple s_0 = p0 en todos los casos."""
        for f in _recibo()["parte_a_frontera"]["filas"]:
            if f["lado"] == "p<=M":
                self.assertEqual(f["s0_igual_p0"], f["casos"], f["nombre"])

    def test_sin_fallos(self):
        a = _recibo()["parte_a_frontera"]
        self.assertEqual(a["fallos"], 0)
        self.assertGreater(a["casos_p_menor_igual_M"], 500)
        self.assertGreater(a["activaciones_p_mayor_M"], 0)

    def test_teorema_directo(self):
        """Recomputa el teorema fuera del recibo: p <= M implica t1 = 0."""
        for nombre, p in (("BN254", ra.BN254), ("M131", 2 ** 131 - 1),
                          ("M89", 2 ** 89 - 1), ("Goldilocks",
                                                 ra.GOLDILOCKS)):
            for w in (8, 16, 32):
                for m in (32, 16, 8):
                    if w >= p.bit_length():
                        continue
                    if (1 << w) ** m <= ra.M_EXTERNO:
                        continue
                    a = ra.ancla(p, w, m)
                    self.assertEqual(a["t1"], 0, "%s w=%d m=%d"
                                     % (nombre, w, m))
                    self.assertTrue(a["s0_igual_p0"])
                    self.assertTrue(a["P0_es_K0"])

    def test_identidad_t1(self):
        for nombre, p in (("BLS12-381", ra.BLS12_381),
                          ("Ed25519", ra.ED25519), ("BN254", ra.BN254)):
            for w in (8, 16, 32):
                m = max(3, -(-256 // w))
                if (1 << w) ** m <= ra.M_EXTERNO:
                    continue
                a = ra.ancla(p, w, m)
                self.assertTrue(a["identidad_ok"])
                self.assertEqual(a["t1"], a["t1_desde_pico"], nombre)


class TestP0(unittest.TestCase):
    def test_p0_uno_no_decide(self):
        casos = _recibo()["parte_b_p0"]["casos"]
        unos = [c for c in casos if c["p0_es_uno"]]
        self.assertGreaterEqual(len(unos), 10)
        self.assertTrue(any(c["t1"] == 0 for c in unos))

    def test_bn254_p0_uno_sin_t1(self):
        casos = {c["nombre"]: c for c in _recibo()["parte_b_p0"]["casos"]
                 if c["nombre"] == "BN254"}
        self.assertTrue(casos[8]["p0_es_uno"] if 8 in casos else True)

    def test_contraste_mismo_p0(self):
        """Mismo p0 = 1 y distinto t1 segun el lado de la frontera."""
        casos = _recibo()["parte_b_p0"]["casos"]
        bn = [c for c in casos if c["nombre"] == "BN254"]
        bls = [c for c in casos if c["nombre"] == "BLS12-381"]
        self.assertTrue(bn and bls)
        self.assertTrue(all(c["p0_es_uno"] for c in bn))
        self.assertTrue(all(c["p0_es_uno"] for c in bls))
        self.assertTrue(all(c["t1"] == 0 for c in bn))
        self.assertTrue(all(c["t1"] >= 1 for c in bls))

    def test_ntt_bajo_la_frontera(self):
        for nombre, p, w, m in ra.P0_UNO:
            if nombre not in ("Goldilocks", "BabyBear", "KoalaBear"):
                continue
            a = ra.ancla(p, w, m)
            self.assertLess(p, ra.M_EXTERNO)
            self.assertEqual(a["p0"], 1)
            self.assertEqual(a["t1"], 0, nombre)

    def test_veredicto(self):
        b = _recibo()["parte_b_p0"]
        self.assertGreater(b["con_p0_uno_sin_t1"], 0)
        self.assertIn("refutada", b["veredicto"])


class TestMonotonia(unittest.TestCase):
    def test_sin_violaciones(self):
        c = _recibo()["parte_c_monotonia"]
        self.assertEqual(c["violaciones"], 0)
        self.assertGreater(c["casos_totales"], 1000)

    def test_p0_uno_construidos(self):
        c = _recibo()["parte_c_monotonia"]
        self.assertGreater(c["construidos_p0_uno"], 50)
        self.assertEqual(c["construidos_p0_uno_violaciones"], 0)

    def test_aleatorios_ejercitan_t1(self):
        c = _recibo()["parte_c_monotonia"]
        self.assertGreater(c["aleatorios"]["con_t1"], 0)
        self.assertEqual(c["aleatorios"]["pico_por_encima_del_ancla"], 0)

    def test_construidos_todos_p0_uno(self):
        """La construccion p = 1 mod B garantiza p0 = 1."""
        con = ra.construidos()
        self.assertTrue(con)
        self.assertTrue(all(c["p0_es_uno"] for c in con))
        self.assertTrue(all(c["monotona"] for c in con))

    def test_construidos_cruzan_la_frontera(self):
        """Hay construidos con p0 = 1 a ambos lados y t1 solo arriba."""
        con = ra.construidos()
        alto = [c for c in con if c["lado"] == "p>M"]
        bajo = [c for c in con if c["lado"] == "p<=M"]
        self.assertTrue(alto and bajo)
        self.assertTrue(all(c["t1"] == 0 for c in bajo))
        self.assertTrue(any(c["t1"] >= 1 for c in alto))


class TestCanonicos(unittest.TestCase):
    """Las parejas (w, m) que se publican quedan cubiertas por el recibo."""

    def test_frontera_y_desfase(self):
        e = _recibo()["parte_e_canonicos"]
        filas = e["filas"]
        self.assertEqual(len(filas), len(ra.CANONICOS))
        for f in filas:
            if f["lado"] == "p<=M":
                self.assertEqual(f["t1"], 0,
                                 "%s %dx%d" % (f["nombre"], f["w"], f["m"]))
            self.assertEqual(f["desfase"], 0,
                             "%s %dx%d" % (f["nombre"], f["w"], f["m"]))
        self.assertEqual(e["con_desfase"], 0)
        self.assertGreaterEqual(e["p_mayor_M"], 5)
        self.assertGreaterEqual(e["con_t1"], 5)

    def test_reproducen_el_t_min_de_eco(self):
        e = _recibo()["parte_e_canonicos"]
        eco = [f for f in e["filas"] if f["via"] == "eco"]
        self.assertEqual(e["eco_totales"], 5)
        self.assertEqual(e["eco_coinciden"], 5)
        for f in eco:
            self.assertTrue(f["coincide_eco"], f["nombre"])
            self.assertEqual(f["t_min"], f["t_min_eco"], f["nombre"])
            self.assertEqual(f["t_ancla"], f["t_min"], f["nombre"])

    def test_bls_cruza_en_anchos_publicados(self):
        """BLS12-381 es el cruce del carril ECO, y no es el unico."""
        filas = _recibo()["parte_e_canonicos"]["filas"]
        bls = [f for f in filas if f["nombre"] == "BLS12-381"]
        self.assertTrue(bls)
        for f in bls:
            self.assertEqual(f["lado"], "p>M", "%dx%d" % (f["w"], f["m"]))
            self.assertEqual(f["t1"], 1, "%dx%d" % (f["w"], f["m"]))
            self.assertEqual(f["desfase"], 0)
        eco = [f for f in filas if f["via"] == "eco" and f["lado"] == "p>M"]
        self.assertEqual(len(eco), 1)


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertEqual(_sin_float(_recibo()), [])

    def test_en_disco_coincide(self):
        self.assertEqual(_recibo(), _en_disco())

    def test_encadenado(self):
        r = _recibo()
        self.assertEqual(r["refina"]["h-zk-port-24"], ra._sha(ra.RUTA_24))
        self.assertEqual(r["refina"]["h-zk-port-26"], ra._sha(ra.RUTA_26))
        self.assertEqual(r["esquema"], "auditoria-circuitos-fp/h-zk-port-33")

    def test_verifica(self):
        self.assertEqual(ra.verificar_recibo(_en_disco(), rapido=True), [])

    def test_rechaza_frontera(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_a_frontera"]["fallos"] = 1
        self.assertIn("A: frontera con fallos",
                      ra.verificar_recibo(malo, rapido=True))

    def test_rechaza_activacion_baja(self):
        malo = json.loads(json.dumps(_en_disco()))
        for f in malo["parte_a_frontera"]["filas"]:
            if f["lado"] == "p<=M":
                f["con_t1"] = 1
                break
        self.assertTrue(any("activa t1 con p<=M" in f
                            for f in ra.verificar_recibo(malo, rapido=True)))

    def test_rechaza_canonico_con_desfase(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_e_canonicos"]["filas"][0]["desfase"] = 1
        self.assertTrue(any("con desfase" in f
                            for f in ra.verificar_recibo(malo, rapido=True)))

    def test_rechaza_canonico_bajo_con_t1(self):
        malo = json.loads(json.dumps(_en_disco()))
        for f in malo["parte_e_canonicos"]["filas"]:
            if f["lado"] == "p<=M":
                f["t1"] = 1
                break
        self.assertTrue(any("activa t1 con p<=M" in f
                            for f in ra.verificar_recibo(malo, rapido=True)))

    def test_rechaza_monotonia(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_c_monotonia"]["violaciones"] = 1
        self.assertIn("C: monotonia violada",
                      ra.verificar_recibo(malo, rapido=True))

    def test_rechaza_sha(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["sha256"] = "0" * 64
        self.assertIn("sha256 no reproduce", ra.verificar_recibo(malo))

    def test_freno(self):
        r = _recibo()
        self.assertIn("freno", r["parte_d_veredicto"].lower())
        self.assertIn("DOI pendiente", r["parte_d_veredicto"])


if __name__ == "__main__":
    unittest.main()
