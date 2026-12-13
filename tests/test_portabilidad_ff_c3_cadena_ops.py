#!/usr/bin/env python3
"""Tests de ``H_ZK_CADENA_34``: encadenamiento sin reduccion intermedia."""

import json
import os
import sys
import unittest
from functools import lru_cache

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_ff_c3_cadena_ops as co

LIMITES = ("C1", "caja", "cociente", "caja_insuficiente",
           "cociente_insuficiente")


@lru_cache(maxsize=1)
def _recibo():
    return co.construir_recibo()


@lru_cache(maxsize=1)
def _en_disco():
    with open(os.path.join(RAIZ, co.RUTA_RECIBO), encoding="utf-8") as fh:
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


class TestModelo(unittest.TestCase):
    def test_desfase_no_aplica(self):
        a = _recibo()["parte_a_modelo"]
        self.assertIsNone(a["desfase"])
        self.assertIn("pliegue", a["motivo_desfase"])

    def test_las_tres_cotas(self):
        a = _recibo()["parte_a_modelo"]
        self.assertEqual(a["k_max"], "min(k_C1, k_caja, k_cociente)")
        self.assertIn("afina", a["crecimiento"])

    def test_k_c1_coincide_con_e_ff_t(self):
        for nombre, p, w, m in co.CANONICOS:
            k = co.k_c1(p, m, w)
            if k is None:
                continue
            self.assertLess(co.lote.E_ff_t(k, m, w), p, (nombre, w, m))
            self.assertGreaterEqual(co.lote.E_ff_t(k + 1, m, w), p,
                                    (nombre, w, m))

    def test_k_cociente_coincide_con_la_identidad(self):
        M = co.M_EXTERNO
        for nombre, _p, w, m in co.CANONICOS:
            k = co.k_cociente(M, w, m)
            if k < 1:
                continue
            tope = 1 << (w * m)
            self.assertLess(k * (M - 1) ** 2 // M, tope)
            self.assertGreaterEqual((k + 1) * (M - 1) ** 2 // M, tope)

    def test_cociente_no_depende_del_cuerpo_nativo(self):
        """El cociente se divide por el modulo descompuesto M, no por p."""
        valores = {co.k_cociente(co.M_EXTERNO, 86, 3) for _ in co.CUERPOS}
        self.assertEqual(valores, {21})
        self.assertEqual(co.k_cociente(co.M_EXTERNO, 88, 3), 1354)
        self.assertEqual(co.k_cociente(co.M_EXTERNO, 64, 4), 5)
        for nombre, p in co.CUERPOS:
            self.assertGreater(p.bit_length(), co.M_EXTERNO.bit_length() - 1,
                               nombre)

    def test_k_caja_coincide_con_cotas_batch(self):
        for nombre, p in co.CUERPOS[:2]:
            for w, m in co.ARQUITECTURAS:
                if (1 << w) ** m <= p:
                    continue
                b = co.bits_caja(p, m, w, 1) + 2
                k = co.k_caja(p, m, w, b)
                self.assertLessEqual(co.bits_caja(p, m, w, k), b)
                self.assertGreater(co.bits_caja(p, m, w, k + 1), b)


class TestTabla(unittest.TestCase):
    def test_k_max_es_el_minimo(self):
        for f in _recibo()["parte_c_tabla"]["filas"]:
            if f["k_max"] == 0:
                continue
            self.assertEqual(
                f["k_max"],
                min(f["k_c1"], f["k_caja"], f["k_cociente"]),
                (f["cuerpo"], f["w"], f["m"], f["b"]))

    def test_limite_valido(self):
        for f in _recibo()["parte_c_tabla"]["filas"]:
            self.assertIn(f["limite"], LIMITES)

    def test_limite_corresponde_al_minimo(self):
        for f in _recibo()["parte_c_tabla"]["filas"]:
            if f["k_max"] == 0:
                continue
            esperado = min((f["k_c1"], "C1"), (f["k_caja"], "caja"),
                           (f["k_cociente"], "cociente"))[1]
            self.assertEqual(f["limite"], esperado)

    def test_monotona_en_b(self):
        grupos = {}
        for f in _recibo()["parte_c_tabla"]["filas"]:
            grupos.setdefault((f["cuerpo"], f["w"], f["m"]), []).append(f)
        for clave, fs in grupos.items():
            fs.sort(key=lambda x: x["b"])
            for a, b in zip(fs, fs[1:]):
                self.assertLessEqual(a["k_max"], b["k_max"], clave)

    def test_ningun_nulo_es_por_cociente_con_M_de_254_bits(self):
        """Con un solo producto Q ~ M cabe en estos anchos: solo corta la caja."""
        filas = _recibo()["parte_c_tabla"]["filas"]
        for f in filas:
            self.assertGreaterEqual(f["k_cociente"], 1,
                                    (f["cuerpo"], f["w"], f["m"]))
        for f in filas:
            if f["k_max"] == 0:
                self.assertEqual(f["limite"], "caja_insuficiente",
                                 (f["cuerpo"], f["w"], f["m"]))


class TestCertificado(unittest.TestCase):
    def test_todo_k_max_aceptado(self):
        d = _recibo()["parte_d_certificado"]
        self.assertEqual(d["fallos_en_k_max"], 0)
        self.assertEqual(d["aceptados"], d["testigos_en_k_max"])

    def test_k_max_mas_1_siempre_falla(self):
        d = _recibo()["parte_d_certificado"]
        self.assertEqual(d["rechazos_en_k_max_mas_1"],
                         d["testigos_en_k_max"])
        for f in _recibo()["parte_c_tabla"]["filas"]:
            if f["k_max"] >= 1:
                self.assertTrue(f["fallos_max_mas_1"],
                                (f["cuerpo"], f["w"], f["m"], f["b"]))

    def test_fallo_coherente_con_el_limite(self):
        for f in _recibo()["parte_c_tabla"]["filas"]:
            if f["k_max"] < 1:
                continue
            fallos = f["fallos_max_mas_1"]
            if f["limite"] == "caja":
                self.assertIn("FALLA_C2", fallos)
            elif f["limite"] == "cociente":
                self.assertIn("FALLA_COCIENTE", fallos)
            elif f["limite"] == "C1":
                self.assertIn("FALLA_C1", fallos)

    def test_crecimiento_duplica(self):
        e = _recibo()["parte_e_crecimiento"]
        self.assertGreater(e["grupos_que_duplican"], 0)
        for g in e["grupos"]:
            for p in g["pasos"]:
                self.assertGreater(p["k_siguiente"], p["k"])


class TestCanonicos(unittest.TestCase):
    def test_bn254_125x3_tres(self):
        fila = next(c for c in _recibo()["parte_b_canonicos"]["filas"]
                    if c["cuerpo"] == "BN254" and c["w"] == 125)
        self.assertEqual(fila["k_C1"], 3)

    def test_bls_126x3_uno(self):
        fila = next(c for c in _recibo()["parte_b_canonicos"]["filas"]
                    if c["cuerpo"] == "BLS12-381" and c["w"] == 126)
        self.assertEqual(fila["k_C1"], 1)

    def test_parejas_publicadas(self):
        filas = _recibo()["parte_b_canonicos"]["filas"]
        claves = {(f["cuerpo"], f["w"], f["m"]) for f in filas}
        self.assertIn(("BN254", 125, 3), claves)
        self.assertIn(("BLS12-381", 126, 3), claves)
        self.assertIn(("BN254", 86, 3), claves)


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertEqual(_sin_float(_recibo()), [])

    def test_en_disco_coincide(self):
        self.assertEqual(_recibo(), _en_disco())

    def test_encadenado(self):
        r = _recibo()
        self.assertEqual(r["refina"]["h-zk-port-33"], co._sha(co.RUTA_33))
        self.assertEqual(r["esquema"],
                         "auditoria-circuitos-fp/h-zk-cadena-34")

    def test_verifica(self):
        self.assertEqual(co.verificar_recibo(_en_disco(), rapido=True), [])

    def test_rechaza_sha(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["sha256"] = "0" * 64
        self.assertIn("sha256 no reproduce", co.verificar_recibo(malo))

    def test_rechaza_testigo_en_k_max(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_d_certificado"]["fallos_en_k_max"] = 1
        self.assertIn("D: testigo rechazado en k_max",
                      co.verificar_recibo(malo, rapido=True))

    def test_rechaza_desfase(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_a_modelo"]["desfase"] = 0
        self.assertTrue(any("desfase" in f
                            for f in co.verificar_recibo(malo, rapido=True)))

    def test_rechaza_k_max_por_encima(self):
        malo = json.loads(json.dumps(_en_disco()))
        for f in malo["parte_c_tabla"]["filas"]:
            if f["k_max"] >= 1:
                f["k_max"] = f["k_cociente"] + 1
                break
        self.assertIn("C: k_max excede alguna de las tres cotas",
                      co.verificar_recibo(malo, rapido=True))

    def test_freno(self):
        self.assertIn("freno",
                      _recibo()["parte_f_veredicto"].lower())


if __name__ == "__main__":
    unittest.main()
