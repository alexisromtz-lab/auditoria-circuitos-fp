#!/usr/bin/env python3
"""Contrato fail-closed de publicaciones: la cadena de plegadura tambien.

Complementa ``tests/test_orquestar_publicaciones.py`` sin editarlo: aqui solo
se comprueba que el gate previo al staging incluye los cinco recibos de la
cadena y que un eslabon desactualizado aborta con RC 2.
"""

import os
import sys
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if RAIZ not in sys.path:
    sys.path.insert(0, RAIZ)
if os.path.join(RAIZ, "scripts") not in sys.path:
    sys.path.insert(0, os.path.join(RAIZ, "scripts"))

import orquestar_publicaciones as op

ESLABONES = (
    "cadena:H_ZK_PORT_21",
    "cadena:H_ZK_PORT_24",
    "cadena:H_ZK_PORT_26",
    "cadena:H_ZK_PORT_33",
    "cadena:H_ZK_CADENA_34",
    "cadena:H_ZK_ECO_1",
)


def _runner_ok(comando, raiz):
    return 0, "RC 0", ""


def _runner_falla_si(fragmento, rc=2):
    def runner(comando, raiz):
        if any(fragmento in parte for parte in comando):
            return rc, "", "FALLA"
        return 0, "RC 0", ""

    return runner


class TestCadenaGate(unittest.TestCase):
    def test_incluye_los_cinco_eslabones(self):
        cadena = op.verificar_cadena(RAIZ, runner=_runner_ok)
        nombres = [e["eslabon"] for e in cadena["eslabones"]]
        self.assertEqual(nombres, [n.split(":")[1] for n in ESLABONES])
        self.assertEqual(cadena["errores"], [])

    def test_contrato_conserva_sus_dos_chequeos(self):
        contrato = op.verificar_contrato(RAIZ, runner=_runner_ok)
        self.assertEqual(len(contrato["comprobaciones"]), 2)

    def test_eslabon_desactualizado_aborta(self):
        cadena = op.verificar_cadena(
            RAIZ, runner=_runner_falla_si("regimen_ancla.py"))
        self.assertIn("cadena:H_ZK_PORT_33:RC 2", cadena["errores"])
        fallida = [e for e in cadena["eslabones"]
                   if e["eslabon"] == "H_ZK_PORT_33"]
        self.assertFalse(fallida[0]["ok"])

    def test_cualquier_eslabon_aborta(self):
        for modulo in ("frontera_m4.py", "cota_afilada.py",
                       "certificado_om2.py", "regimen_ancla.py",
                       "cadena_ops.py", "ecosistema_ff.py"):
            cadena = op.verificar_cadena(
                RAIZ, runner=_runner_falla_si(modulo))
            self.assertTrue(any(e.startswith("cadena:")
                                for e in cadena["errores"]), modulo)

    def test_comando_es_check_del_modulo(self):
        visto = []

        def runner(comando, raiz):
            visto.append(list(comando))
            return 0, "RC 0", ""

        op.verificar_cadena(RAIZ, runner=runner)
        self.assertEqual(len(visto), 6)
        for comando in visto:
            self.assertEqual(comando[-1], "--check")
            self.assertEqual(comando[1], "-B")
            self.assertTrue(comando[2].endswith(".py"))

    def test_dry_run_aborta_si_la_cadena_falla(self):
        reporte = op.orquestar(
            RAIZ, "dry-run",
            runner=_runner_falla_si("regimen_ancla.py"), environ={})
        self.assertEqual(reporte["rc"], 2)
        self.assertIn("cadena:H_ZK_PORT_33:RC 2", reporte["errores"])
        self.assertEqual(reporte["modo"], "dry-run")


class TestSinOptimalidadUniversal(unittest.TestCase):
    """El enunciado publicado es soundness con error acotado."""

    NEGACION = "no se afirma optimalidad universal"

    def test_orquestador_no_lo_afirma(self):
        with open(os.path.join(RAIZ, "scripts",
                               "orquestar_publicaciones.py"),
                  encoding="utf-8") as fh:
            self.assertNotIn("optimalidad universal", fh.read().lower())

    def test_texto_publicado_enuncia_la_cota(self):
        import json
        with open(os.path.join(
                RAIZ, "RECIBO_PORTABILIDAD_FF_C3_REGIMEN_ANCLA.json"),
                encoding="utf-8") as fh:
            veredicto = json.load(fh)["parte_d_veredicto"].lower()
        self.assertIn(self.NEGACION, veredicto)
        self.assertNotIn("universal", veredicto.replace(self.NEGACION, ""))

    def test_recibo_enuncia_la_cota(self):
        import json
        with open(os.path.join(
                RAIZ, "RECIBO_PORTABILIDAD_FF_C3_REGIMEN_ANCLA.json"),
                encoding="utf-8") as fh:
            veredicto = json.load(fh)["parte_d_veredicto"].lower()
        self.assertIn(self.NEGACION, veredicto)
        self.assertIn("sin push", veredicto)


if __name__ == "__main__":
    unittest.main()
