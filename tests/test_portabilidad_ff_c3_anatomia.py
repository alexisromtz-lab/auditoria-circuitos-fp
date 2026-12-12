#!/usr/bin/env python3
"""Tests de H_ZK_PORT_20: anatomia del pliegue unico y separacion C1/C2."""

import copy
import functools
import json
import os
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c3_anatomia as op
from portabilidad_multilimb import sha256_canonico

RUTA = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_ANATOMIA.json"
RUTA19 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_DIRECTO.json"
RAPIDO = os.environ.get("PORT20_RAPIDO") == "1"


@functools.lru_cache(maxsize=None)
def _recibo():
    return op.construir_recibo()


def _param(nombre):
    for n, p, _, _ in lote.CASOS_T:
        if n == nombre:
            w = lote.w_ff_solido(p, lote.B_OBJETIVO)["w_ff"]
            return p, w, op.m_de(w)
    raise KeyError(nombre)


def _sin_float(x):
    if isinstance(x, float):
        return False
    if isinstance(x, dict):
        return all(_sin_float(v) for v in x.values())
    if isinstance(x, (list, tuple)):
        return all(_sin_float(v) for v in x)
    return True


class TestCotasAfinadas(unittest.TestCase):
    def test_cinco_cuerpos(self):
        for nombre, _, _, _ in lote.CASOS_T:
            p, w, m = _param(nombre)
            tmin = op.T_MIN_19[nombre]
            datos = op.cotas_afiladas(p, w, m, (1, 2, 3, tmin, 2 * tmin))
            self.assertTrue(datos["techo_exacto"], nombre)
            self.assertTrue(datos["piso_exacto"], nombre)
            self.assertTrue(datos["condicion_en_rango"], nombre)

    def test_contraejemplo(self):
        datos = op.cotas_afiladas(op.CASO_P, op.CASO_W, op.CASO_M,
                                  (1, 2, 3, 7, 11))
        self.assertTrue(datos["techo_exacto"])
        self.assertTrue(datos["piso_exacto"])

    def test_caja_valores(self):
        p, w, m = op.CASO_P, op.CASO_W, op.CASO_M
        mL = m * ((1 << w) - 1)
        for t in (1, 3, 17):
            cj = op.caja(p, w, m, t)
            self.assertEqual(cj["techo"], t * mL)
            self.assertEqual(cj["piso"], -(mL + 1))
            self.assertEqual(cj["techo"], cj["techo_batch"])
            self.assertEqual(cj["piso"], cj["piso_batch"])
            self.assertTrue(cj["condicion_forma"])

    def test_piso_independiente_de_t(self):
        p, w, m = _param("Goldilocks")
        pisos = {op.caja(p, w, m, t)["piso"] for t in (1, 2, 5, 8, 13)}
        self.assertEqual(len(pisos), 1)
        techos = [op.caja(p, w, m, t)["techo"] for t in (1, 2, 3)]
        self.assertEqual(techos, [techos[0], 2 * techos[0], 3 * techos[0]])


class TestFormula(unittest.TestCase):
    def test_reproduce_port19(self):
        for nombre, _, _, _ in lote.CASOS_T:
            p, w, m = _param(nombre)
            pu = op.pliegue_unico(p, w, m)
            self.assertEqual(pu["t_single"], op.T_MIN_19[nombre], nombre)
            self.assertTrue(pu["forma_exacta"], nombre)

    def test_signo_maximo_positivo(self):
        # Acarreos negativos grandes: el numerador es max(K), no |K|.
        p, w, m = op.CASO_P, 130, 2
        u = [0, -1, 0]
        res = op.resolver(p, w, m, u)
        self.assertIsNotNone(res)
        self.assertEqual(res["max_K"], max(res["K"]))
        self.assertEqual(res["min_K"], min(res["K"]))
        self.assertLess(res["min_K"], 0)
        self.assertLess(res["min_K"], -res["max_K"])
        self.assertEqual(res["t"], 1)
        self.assertGreater(abs(res["min_K"]), res["max_K"])

    def test_piso_obliga_factibilidad(self):
        # Un K por debajo del piso no es viable para ningun t.
        p, w, m = op.CASO_P, op.CASO_W, op.CASO_M
        n = 2 * m - 1
        mL = m * ((1 << w) - 1)
        ctx = op.resolver(p, w, m, [0, -1] + [0] * (n - 2))
        self.assertIsNotNone(ctx)
        for k in range(n):
            self.assertGreaterEqual(ctx["K"][k], -(mL + 1))

    def test_pliegue_k0(self):
        pu = op.pliegue_unico(op.CASO_P, op.CASO_W, op.CASO_M)
        self.assertEqual([f["k0"] for f in pu["filas"]], [0, 1, 2, 3])
        self.assertTrue(all(f["factible"] for f in pu["filas"]))
        self.assertEqual(pu["k0_optimo"], 1)


class TestAnatomia(unittest.TestCase):
    def setUp(self):
        self.caso = _recibo()["parte_b_anatomia"]["caso"]

    def test_parametros(self):
        caso = self.caso
        self.assertEqual(caso["p"], 2 ** 255 - 19)
        self.assertEqual((caso["m"], caso["w"]), (4, 70))
        self.assertEqual(caso["m_L"], 4 * ((1 << 70) - 1))
        self.assertEqual(caso["c"], (2 ** 255 - 19) // (1 << 70))
        self.assertEqual(caso["c"], 2 ** 185 - 1)

    def test_residuo(self):
        caso = self.caso
        self.assertEqual(caso["delta"], 2 ** 45 - 1)
        self.assertEqual(caso["delta"], caso["c"] % caso["m_L"])
        self.assertTrue(caso["c_menos_1_mas_delta"])
        self.assertEqual(caso["t_pred"],
                         (caso["c"] + caso["m_L"] - 1) // caso["m_L"])

    def test_congruencias(self):
        caso = self.caso
        B = caso["B"]
        mL = caso["m_L"]
        self.assertEqual(B, 1 << 70)
        self.assertTrue(caso["congruencias"]["m_divide_B"])
        self.assertEqual((B * B) % mL, B % mL)
        self.assertEqual(pow(2, 115, mL), pow(2, 45, mL))
        self.assertEqual(caso["congruencias"]["delta_desde_congruencia"],
                         caso["delta"])
        self.assertEqual(caso["c"], 2 ** 45 * B * B - 1)

    def test_ancla_rebasa_por_delta(self):
        ancla = self.caso["ancla"]
        self.assertEqual(ancla["k0"], 0)
        self.assertEqual(ancla["exceso_sobre_techo_pred"], self.caso["delta"])
        self.assertTrue(ancla["exceso_es_delta"])
        self.assertEqual(self.caso["techo_pred"],
                         (self.caso["t_pred"] - 1) * self.caso["m_L"])

    def test_desplazada_cierra(self):
        desp = self.caso["desplazada_k1"]
        self.assertEqual(desp["k0"], 1)
        self.assertEqual(desp["u_nz"], [[1, -1]])
        self.assertGreaterEqual(desp["holgura_bajo_techo_pred"],
                                self.caso["delta"])
        self.assertTrue(desp["recupera_al_menos_delta"])
        self.assertEqual(desp["t"], self.caso["t_single"])

    def test_desfase_exacto(self):
        self.assertEqual(self.caso["desfase_ancla"], 1)
        self.assertEqual(self.caso["ancla"]["t"] - 1, self.caso["t_single"])

    def test_exhaustivo(self):
        exh = self.caso["exhaustivo"]
        self.assertEqual(exh["t_exhaustivo"], self.caso["t_single"])
        self.assertFalse(exh["dispara"])
        self.assertTrue(exh["caja_cubre"])
        self.assertGreater(exh["evaluados"], 0)

    @unittest.skipIf(RAPIDO, "PORT20_RAPIDO=1")
    def test_exhaustivo_independiente(self):
        fals = op.falsificador(op.CASO_P, op.CASO_W, op.CASO_M)
        self.assertEqual(fals["t_exhaustivo"], self.caso["t_single"])
        self.assertFalse(fals["dispara"])

    def test_barrido(self):
        barrido = _recibo()["parte_b_anatomia"]["barrido"]
        self.assertEqual(barrido["desfases"], [0, 1])
        self.assertEqual(
            [(f["cuerpo"], f["w"], f["m"]) for f in barrido["con_desfase"]],
            [("Ed25519", 70, 4), ("Ed25519", 76, 4), ("Ed25519", 80, 4)])
        for f in barrido["filas"]:
            self.assertEqual(f["desfase"], f["t_ancla"] - f["t_single"])
            self.assertIn(f["desfase"], (0, 1))


class TestMalla(unittest.TestCase):
    def test_veintinueve(self):
        puntos = op.malla()
        self.assertEqual(len(puntos), 29)
        self.assertEqual(sum(1 for p in puntos if p["origen"] == "cuerpo"), 5)
        self.assertEqual(sum(1 for p in puntos if p["m"] in (2, 3)), 26)

    def test_invariantes(self):
        for punto in op.malla():
            p, w, m = punto["p"], punto["w"], punto["m"]
            self.assertLess((1 << w) - 1, p, (punto["cuerpo"], w))
            self.assertGreater((1 << w) ** m, p, (punto["cuerpo"], w))
            self.assertEqual(m, op.m_de(w))
            self.assertIn(m, (2, 3, 9, 22))

    def test_filas(self):
        filas = _recibo()["parte_c_malla"]["filas"]
        self.assertEqual(len(filas), 29)
        for f in filas:
            self.assertIsNotNone(f["t_single"])
            self.assertTrue(f["forma_exacta"], (f["cuerpo"], f["w"]))
            self.assertEqual(len(f["t_por_k0"]), f["m"])
            if f["origen"] == "cuerpo":
                self.assertEqual(f["t_single"], op.T_MIN_19[f["cuerpo"]])
            else:
                self.assertIn(f["m"], (2, 3))


class TestFalsificador(unittest.TestCase):
    def setUp(self):
        self.d = _recibo()["parte_d_pliegue_unico"]

    def test_sin_fallos(self):
        self.assertEqual(self.d["fallos"], 0)
        self.assertEqual(self.d["puntos_evaluados"], 26)
        self.assertGreater(self.d["vectores"], 0)

    def test_coincide_en_todos(self):
        for f in self.d["puntos"]:
            self.assertIn(f["m"], (2, 3))
            self.assertEqual(f["t_exhaustivo"], f["t_single"],
                             (f["cuerpo"], f["w"]))
            self.assertFalse(f["dispara"])
            self.assertTrue(f["caja_cubre"])

    def test_m2_trivial(self):
        for f in self.d["puntos"]:
            if f["m"] == 2:
                self.assertEqual(f["t_single"], 1)
                self.assertEqual(f["t_exhaustivo"], 1)
                self.assertEqual(f["dominio"], 0)
                self.assertEqual(f["evaluados"], 0)
                self.assertIn("sin margen", f["motivo"])

    def test_m3_enumera(self):
        m3 = [f for f in self.d["puntos"] if f["m"] == 3]
        self.assertEqual(len(m3), 18)
        for f in m3:
            self.assertEqual(f["dominio"], 4 ** (2 * f["m"] - 1))
            self.assertGreater(f["evaluados"], 0)
            self.assertGreaterEqual(f["evaluados_activas"], 1)

    def test_cubo_y_vectores(self):
        self.assertEqual(self.d["cubo"], 18 * 4 ** 5)
        self.assertEqual(self.d["vectores"],
                         sum(f["evaluados"] for f in self.d["puntos"]))
        self.assertGreaterEqual(self.d["vectores"], 792)

    def test_poda_casi_vacia(self):
        # El dominio podado no aporta: el umbral lo fija el pliegue unico.
        poda = [f for f in self.d["puntos"] if f["m"] == 3]
        vacios = sum(1 for f in poda if f["evaluados_activas"] == 1)
        self.assertGreaterEqual(vacios, 12)

    def test_formula_explicita(self):
        self.assertIn("max_k K_k", self.d["formula"])
        self.assertIn("max_k K_k", self.d["signo"])
        self.assertIn("-(m L + 1)", self.d["signo"])


class TestSeparacionC1C2(unittest.TestCase):
    def test_cinco(self):
        e = _recibo()["parte_e_c1_c2"]
        self.assertEqual(e["separados"], 5)
        for f in e["filas"]:
            p, w, m = _param(f["cuerpo"])
            self.assertGreater(f["t_min_modelo_b"], f["t_max_C1"], f["cuerpo"])
            self.assertEqual(f["t_min_modelo_b"], op.T_MIN_19[f["cuerpo"]])
            self.assertEqual(f["t_max_C1"], lote.t_max(p, lote.B_OBJETIVO, w))

    def test_umbral_medido(self):
        e = _recibo()["parte_e_c1_c2"]
        esperado = {"M31": 4, "BabyBear": 4, "Goldilocks": 6,
                    "BN254": 3, "BLS12-381": 1}
        self.assertEqual({f["cuerpo"]: f["t_max_C1"] for f in e["filas"]},
                         esperado)
        for f in e["filas"]:
            p, w, m = _param(f["cuerpo"])
            self.assertEqual(f["t_C2_ancho"],
                             c2.umbrales(p, lote.B_OBJETIVO, w)["t_C2"])


class TestRecibo(unittest.TestCase):
    def test_sin_float(self):
        self.assertTrue(_sin_float(_recibo()))
        json.dumps(_recibo(), sort_keys=True)

    def test_sha256(self):
        recibo = _recibo()
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))

    def test_refina_port19(self):
        sha = json.loads(RUTA19.read_text(encoding="utf-8"))["sha256"]
        self.assertEqual(_recibo()["refina"]["sha256"], sha)
        self.assertTrue(sha.startswith("672d8fa6"))
        self.assertEqual(_recibo()["refina"]["esquema"],
                         "auditoria-circuitos-fp/h-zk-port-19")

    def test_verifica_rapido(self):
        self.assertEqual(op.verificar_recibo(_recibo(), rapido=True), [])

    @unittest.skipIf(RAPIDO, "PORT20_RAPIDO=1")
    def test_verifica_completo(self):
        self.assertEqual(op.verificar_recibo(_recibo(), rapido=False), [])

    def test_en_disco(self):
        self.assertTrue(RUTA.exists())
        recibo = json.loads(RUTA.read_text(encoding="utf-8"))
        self.assertEqual(recibo["sha256"], sha256_canonico(recibo))
        self.assertEqual(op.verificar_recibo(recibo, rapido=True), [])

    def test_rechaza_delta_alterado(self):
        mutado = copy.deepcopy(_recibo())
        mutado["parte_b_anatomia"]["caso"]["delta"] += 2
        mutado["sha256"] = sha256_canonico(mutado)
        fallos = op.verificar_recibo(mutado, rapido=True)
        self.assertTrue(any("delta" in f for f in fallos), fallos)

    def test_rechaza_desfase_alterado(self):
        mutado = copy.deepcopy(_recibo())
        mutado["parte_b_anatomia"]["caso"]["desfase_ancla"] = 0
        mutado["sha256"] = sha256_canonico(mutado)
        fallos = op.verificar_recibo(mutado, rapido=True)
        self.assertTrue(any("desfase" in f for f in fallos), fallos)

    def test_rechaza_falsificador_alterado(self):
        mutado = copy.deepcopy(_recibo())
        mutado["parte_d_pliegue_unico"]["puntos"][0]["dispara"] = True
        mutado["sha256"] = sha256_canonico(mutado)
        fallos = op.verificar_recibo(mutado, rapido=True)
        self.assertTrue(any("multi-pliegue" in f for f in fallos), fallos)

    def test_rechaza_fallos_alterados(self):
        mutado = copy.deepcopy(_recibo())
        mutado["parte_d_pliegue_unico"]["fallos"] = 1
        mutado["sha256"] = sha256_canonico(mutado)
        fallos = op.verificar_recibo(mutado, rapido=True)
        self.assertTrue(any("falsificador" in f for f in fallos), fallos)

    def test_rechaza_sha_alterado(self):
        mutado = copy.deepcopy(_recibo())
        mutado["sha256"] = "0" * 64
        fallos = op.verificar_recibo(mutado, rapido=True)
        self.assertTrue(any("sha256" in f for f in fallos), fallos)

    def test_rechaza_malla_alterada(self):
        mutado = copy.deepcopy(_recibo())
        mutado["parte_c_malla"]["puntos"] = 28
        mutado["sha256"] = sha256_canonico(mutado)
        fallos = op.verificar_recibo(mutado, rapido=True)
        self.assertTrue(any("malla" in f for f in fallos), fallos)

    def test_veredicto(self):
        texto = _recibo()["parte_f_veredicto"]
        self.assertIn("H_ZK_PORT_20", texto)
        self.assertIn("6,6,8,5,3", texto)
        self.assertIn("2^255-19", texto)


if __name__ == "__main__":
    unittest.main()
