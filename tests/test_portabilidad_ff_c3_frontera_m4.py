#!/usr/bin/env python3
"""Tests de ``H_ZK_PORT_21``: frontera m in {4,5} y condicion de no-desfase."""

import json
import os
import sys
import unittest
from functools import lru_cache

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)

import portabilidad_ff_c3_anatomia as ant
import portabilidad_ff_c3_frontera_m4 as fr

RAPIDO = os.environ.get("PORT21_RAPIDO") == "1"


@lru_cache(maxsize=1)
def _recibo():
    return fr.construir_recibo()


@lru_cache(maxsize=1)
def _en_disco():
    with open(os.path.join(RAIZ, fr.RUTA_RECIBO), encoding="utf-8") as fh:
        return json.load(fh)


def _sin_float(obj, ruta="recibo"):
    """Cero ``float`` en el recibo."""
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


class TestAlcance(unittest.TestCase):
    def setUp(self):
        self.a = _recibo()["parte_a_alcance"]

    def test_barrido(self):
        b = self.a["barrido"]
        self.assertEqual(b["casos"], 312)
        self.assertEqual(b["con_desfase"], 57)
        self.assertEqual(b["desfases_observados"], [0, 1])

    def test_barrido_cubre_m345(self):
        self.assertEqual(set(self.a["barrido"]["por_m"]), {"3", "4", "5"})
        for m in ("3", "4", "5"):
            self.assertGreater(self.a["barrido"]["por_m"][m]["con_desfase"], 0)

    def test_desfase_no_es_solo_ed25519(self):
        con = [n for n, v in self.a["barrido"]["por_primo"].items()
               if v["con_desfase"] > 0]
        self.assertGreaterEqual(len(con), 3)
        self.assertIn("secp256k1", con)
        self.assertIn("BLS12-381", con)

    def test_m131_es_131_bits(self):
        self.assertEqual(fr.M131.bit_length(), 131)
        caso = [c for c in self.a["corpus"] if c["nombre"] == "M131"][0]
        self.assertEqual(caso["desfase"], 1)
        self.assertEqual((caso["t_single"], caso["t_ancla"]), (2, 3))

    def test_corpus_roles(self):
        for c in self.a["corpus"]:
            if c["rol"] == "desfase":
                self.assertGreater(c["desfase"], 0)
            else:
                self.assertEqual(c["desfase"], 0)
            self.assertGreaterEqual(c["t_ancla"], c["t_single"])


class TestTeoremas(unittest.TestCase):
    def setUp(self):
        self.t = _recibo()["parte_b_teoremas"]
        self.corpus = _recibo()["parte_a_alcance"]["corpus"]

    def test_t1_sin_fallos(self):
        self.assertEqual(self.t["teorema_1"]["fallos"], 0)
        no_sat = sum(1 for c in self.corpus if c["t_ancla"] >= 2)
        self.assertEqual(self.t["teorema_1"]["casos"], no_sat)

    def test_t1_criterio_equivalente(self):
        """Con t_ancla >= 2: delta_P <= Delta_P_max  <=>  desfase > 0."""
        vistos = 0
        for c in self.corpus:
            if c["t_ancla"] < 2:
                self.assertEqual(c["desfase"], 0)
                continue
            self.assertEqual(c["delta_P"] <= c["delta_P_max"],
                             c["desfase"] > 0,
                             "%s/%s" % (c["nombre"], c["etiqueta"]))
            self.assertEqual(c["delta_P"], c["delta_c"] - c["delta_ancla"],
                             "%s/%s" % (c["nombre"], c["etiqueta"]))
            vistos += 1
        self.assertEqual(vistos, self.t["teorema_1"]["casos"])

    def test_referencia_del_criterio(self):
        """delta_P se refiere a P0 = K_0, no a c, y t1 no es negativo."""
        for c in self.corpus:
            self.assertEqual(c["P0"], c["c"] - c["delta_ancla"])
            self.assertGreaterEqual(c["delta_ancla"], 0)
            self.assertGreaterEqual(c["delta_P"], 1)
            self.assertLessEqual(c["delta_P"], c["m_L"])

    def test_corolario_uno_sin_excepcion(self):
        """desfase <= 1 en todo el corpus y en el barrido."""
        for c in self.corpus:
            if c["desfase"] is not None:
                self.assertLessEqual(c["desfase"], 1,
                                     "%s/%s" % (c["nombre"], c["etiqueta"]))
        self.assertEqual(self.t["corolario_3"]["violaciones_dos"], 0)
        self.assertEqual(self.t["corolario_3"]["desfase_maximo_observado"], 1)

    def test_t1_hipotesis_declarada(self):
        self.assertEqual(self.t["teorema_1"]["hipotesis"],
                         "t_ancla >= 2 (sin saturacion en t=1)")
        self.assertTrue(self.t["teorema_1"]["saturados_sin_desfase"])

    def test_t1_saturacion_no_pierde_casos(self):
        """Todo caso del barrido cae en una de las dos ramas del teorema."""
        saturados = 0
        no_saturados = 0
        for _, p in fr.PRIMOS_BARRIDO:
            for w in fr.ANCHOS_BARRIDO:
                if w >= p.bit_length():
                    continue
                m = fr.m_de(w)
                if m < 3 or (1 << w) ** m <= p:
                    continue
                per = fr.perfil(p, w, m)
                if per["t_single"] is None or per["delta_max"] is None:
                    continue
                if per["t_ancla"] < 2:
                    saturados += 1
                    self.assertEqual(per["desfase"], 0)
                else:
                    no_saturados += 1
        self.assertGreater(saturados, 0)
        self.assertGreater(no_saturados, 0)

    def test_t1_criterio_recalculado(self):
        """El criterio se sostiene sobre el barrido, no solo el corpus."""
        b = fr.barrido()
        self.assertEqual(b["con_desfase"], 57)
        hallados = 0
        for _, p in fr.PRIMOS_BARRIDO:
            for w in fr.ANCHOS_BARRIDO:
                if w >= p.bit_length():
                    continue
                m = fr.m_de(w)
                if m < 3 or (1 << w) ** m <= p:
                    continue
                per = fr.perfil(p, w, m)
                if per["t_single"] is None or per["delta_max"] is None:
                    continue
                if per["t_ancla"] < 2:
                    self.assertEqual(per["desfase"], 0)
                    continue
                pred = per["delta_P"] <= per["delta_P_max"]
                if pred != (per["desfase"] > 0):
                    self.fail("criterio roto en %s w=%d" % (p, w))
                hallados += per["desfase"]
        self.assertEqual(hallados, 57)

    def test_t2_cota(self):
        self.assertEqual(self.t["teorema_2"]["violaciones"], 0)
        self.assertGreater(self.t["teorema_2"]["pliegues_verificados"], 0)

    def test_t2_cota_recalculada(self):
        """Delta(k0) <= m L + 1 para todo pliegue factible desplazado."""
        vistos = 0
        for _, etiqueta, p, w, m, _rol in fr.CASOS:
            per = fr.perfil(p, w, m)
            mL = per["m_L"]
            for fila in per["por_k0"]:
                if not fila["factible"] or fila["k0"] == 0:
                    continue
                self.assertLessEqual(fila["delta_k0"], mL + 1)
                forzado = mL * (1 << w)
                self.assertLessEqual(fila["delta_k0"], forzado)
                vistos += 1
        self.assertEqual(vistos, self.t["teorema_2"]["pliegues_verificados"])

    def test_t2_margen_estricto(self):
        num, den = self.t["teorema_2"]["margen_maximo"].split("/")
        self.assertLess(int(num), int(den))

    def test_corolario(self):
        c = self.t["corolario_3"]
        self.assertEqual(c["violaciones_dos"], 0)
        self.assertEqual(c["violaciones_uno"], 0)
        self.assertLessEqual(c["desfase_maximo_observado"], 1)


class TestAdversario(unittest.TestCase):
    def setUp(self):
        self.p = _recibo()["parte_c_adversario_delta_1"]["casos"]

    def test_delta_uno(self):
        for caso in self.p:
            self.assertEqual(caso["delta"], 1)

    def test_construccion_por_congruencia(self):
        for caso in self.p:
            w, m = caso["w"], caso["m"]
            B = 1 << w
            mL = m * (B - 1)
            p = caso["p"]
            self.assertEqual(p % B, B - 1)
            self.assertEqual((p // B) % mL, 1)

    def test_no_alcanza_dos(self):
        for caso in self.p:
            self.assertLessEqual(caso["desfase"], 1)

    def test_muestrea_tres_fronteras(self):
        self.assertEqual({(c["w"], c["m"]) for c in self.p},
                         {(70, 4), (64, 4), (59, 5)})


class TestBateria(unittest.TestCase):
    def setUp(self):
        self.d = _recibo()["parte_d_bateria_multipliegue"]

    def test_sin_mejoras(self):
        self.assertEqual(self.d["mejoras"], 0)
        for caso in self.d["casos"]:
            self.assertFalse(caso["mejora"], caso["nombre"])
            if caso["min_cubo"] is not None:
                self.assertEqual(caso["min_cubo"], caso["t_single"])

    def test_cubos_exhaustivos(self):
        for caso in self.d["casos"]:
            cubo = caso["cubo"]
            self.assertFalse(cubo["omitido"], caso["nombre"])
            self.assertTrue(cubo["cubre"], caso["nombre"])
        tam = {caso["m"]: caso["cubo"]["dominio"] for caso in self.d["casos"]}
        self.assertEqual(tam[3], 4 ** 5)
        self.assertEqual(tam[4], 4 ** 7)
        self.assertEqual(tam[5], 4 ** 9)

    def test_pares_no_ganan(self):
        for caso in self.d["casos"]:
            pares = caso["pares"]
            self.assertGreater(pares["probados"], 0)
            if pares["min_t"] is not None:
                self.assertGreaterEqual(pares["min_t"], caso["t_single"])

    def test_vectores_declarados(self):
        self.assertEqual(self.d["vectores"], 4 ** 5 * 2 + 4 ** 7 * 6 + 4 ** 9)


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertEqual(_sin_float(_recibo()), [])

    def test_sha(self):
        r = _recibo()
        self.assertEqual(len(r["sha256"]), 64)
        self.assertEqual(r["sha256"], _en_disco()["sha256"])

    def test_encadenado(self):
        r = _recibo()
        self.assertEqual(r["refina"]["sha256"], fr.SHA_20)
        self.assertEqual(ant._sha20 if False else fr._sha20(), fr.SHA_20)

    def test_en_disco_coincide(self):
        self.assertEqual(_recibo(), _en_disco())

    def test_verifica(self):
        self.assertEqual(fr.verificar_recibo(_en_disco(), rapido=True), [])

    def test_verifica_completo(self):
        if RAPIDO:
            self.skipTest("PORT21_RAPIDO=1")
        self.assertEqual(fr.verificar_recibo(_en_disco()), [])

    def test_rechaza_sha(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["sha256"] = "0" * 64
        self.assertIn("sha256 no reproduce",
                      fr.verificar_recibo(malo))

    def test_rechaza_refina(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["refina"]["sha256"] = "0" * 64
        self.assertIn("refina: sha de H_ZK_PORT_20",
                      fr.verificar_recibo(malo, rapido=True))

    def test_rechaza_control_con_desfase(self):
        malo = json.loads(json.dumps(_en_disco()))
        for c in malo["parte_a_alcance"]["corpus"]:
            if c["rol"] == "control":
                c["desfase"] = 1
                break
        self.assertTrue(any("control con desfase" in f
                            for f in fr.verificar_recibo(malo, rapido=True)))

    def test_rechaza_t2(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_b_teoremas"]["teorema_2"]["violaciones"] = 1
        self.assertIn("B: Teorema 2 con violaciones",
                      fr.verificar_recibo(malo, rapido=True))

    def test_rechaza_mejora(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_d_bateria_multipliegue"]["mejoras"] = 1
        self.assertIn("D: la bateria hallo una mejora",
                      fr.verificar_recibo(malo, rapido=True))

    def test_rechaza_cubo_sin_cobertura(self):
        malo = json.loads(json.dumps(_en_disco()))
        caso = malo["parte_d_bateria_multipliegue"]["casos"][0]
        caso["cubo"]["cubre"] = False
        self.assertTrue(any("cubo no cubre" in f
                            for f in fr.verificar_recibo(malo, rapido=True)))

    def test_rechaza_adv(self):
        malo = json.loads(json.dumps(_en_disco()))
        malo["parte_c_adversario_delta_1"]["casos"][0]["delta"] = 2
        self.assertTrue(any("delta distinto de 1" in f
                            for f in fr.verificar_recibo(malo, rapido=True)))

    def test_veredicto(self):
        r = _recibo()
        self.assertIn("generico", r["parte_a_alcance"]["veredicto"])
        self.assertIn("M131", r["parte_a_alcance"]["correccion"])
        self.assertIn("H_ZK_PORT_20", r["parte_e_veredicto"])
        self.assertEqual(r["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-21")

    def test_version(self):
        self.assertEqual(_recibo()["version"], fr.VERSION)


if __name__ == "__main__":
    unittest.main()
