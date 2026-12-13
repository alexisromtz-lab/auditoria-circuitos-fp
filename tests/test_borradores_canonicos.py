#!/usr/bin/env python3
"""Higiene de los borradores: ancla, margenes de lookup y sha citado."""

import json
import re
import sys
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import auditar_config_zk as az

DIR = RAIZ / "docs" / "publicaciones" / "borradores"
CANONICO = DIR / "h-zk-eco-1" / "BORRADOR_ZENODO.md"

_OBSOLETO = re.compile(r"delta\s*<=\s*Delta_max")
_NEGACION = re.compile(r"\b(no|NO|obsolet\w*|corregid\w*|errone\w*)\b")
_LOOKUP = re.compile(r"\+(\d+)\s*\|\s*\+(\d+)")
_SHA_RECIBO = (
    re.compile(r"RECIBO_AUDITORIA_CONFIG_ZK(?:\.json)?[^\n]{0,80}?"
               r"sha256\s+([0-9a-f]{8,64})"),
    re.compile(r"sha256\s+([0-9a-f]{8,64})[^\n]{0,80}?"
               r"RECIBO_AUDITORIA_CONFIG_ZK"),
)


def _docs():
    return sorted(DIR.rglob("*.md"))


class TestAncla(unittest.TestCase):
    def test_sin_criterio_obsoleto(self):
        for p in _docs():
            lineas = p.read_text(encoding="utf-8").splitlines()
            for i, linea in enumerate(lineas):
                if not _OBSOLETO.search(linea):
                    continue
                contexto = linea + " " + (lineas[i - 1] if i else "")
                self.assertRegex(
                    contexto, _NEGACION,
                    "%s:%d cita el criterio obsoleto sin negacion"
                    % (p, i + 1))


class TestLookup(unittest.TestCase):
    def test_bloque_canonico_existe(self):
        texto = CANONICO.read_text(encoding="utf-8")
        self.assertEqual(texto.count("<!-- lookup-margin:start -->"), 1)
        self.assertEqual(texto.count("<!-- lookup-margin:end -->"), 1)

    def test_invariante_sin_signo_menos_uno(self):
        texto = CANONICO.read_text(encoding="utf-8")
        bloque = texto.split("<!-- lookup-margin:start -->")[1]
        bloque = bloque.split("<!-- lookup-margin:end -->")[0]
        pares = _LOOKUP.findall(bloque)
        self.assertEqual(len(pares), 4)
        for con, sin in pares:
            self.assertEqual(int(sin), int(con) + 1,
                             "par +%s/+%s viola la invariante" % (con, sin))

    def test_caja_descompuesta_no_marcada(self):
        cabeceras = (
            "| libreria | representacion | caja descomp.",
            "| libreria | caja descomp.",
        )
        for p in _docs():
            texto = p.read_text(encoding="utf-8")
            if any(c in texto for c in cabeceras):
                self.assertNotIn("<!-- lookup-margin:start -->", texto, p)


class TestShaCitado(unittest.TestCase):
    def test_sha_del_recibo_si_se_cita(self):
        if not az.RUTA_RECIBO.exists():
            self.skipTest("recibo no generado")
        actual = json.loads(
            az.RUTA_RECIBO.read_text(encoding="utf-8"))["sha256"]
        for p in _docs():
            texto = p.read_text(encoding="utf-8")
            for patron in _SHA_RECIBO:
                for citado in patron.findall(texto):
                    self.assertTrue(
                        actual.startswith(citado),
                        "%s cita %s; recibo vigente %s"
                        % (p, citado, actual[:16]))


_COCIENTE = re.compile(r"cociente|k_cociente|k\{cociente\}", re.IGNORECASE)
_OCHENTA_Y_SEIS = re.compile(r"86\s*[x×]\s*3")
_DOS_EXCEPCIONES = re.compile(r"secp256k1|P-256")
_DISCLAIMER = re.compile(
    r"desbord|overflow|258|259|88\s*[x×]\s*3|m\s*=\s*4|no admite|"
    r"\bnot\b|only as|solo como|requiere|need", re.IGNORECASE)


class TestCotaDeCociente(unittest.TestCase):
    """El tope de caja no es el tope real: Q crece con k (H_ZK_CADENA_34)."""

    def test_indice_declara_la_regla(self):
        texto = (DIR / "INDICE_BORRADORES.md").read_text(encoding="utf-8")
        self.assertIn("k_cociente", texto)
        self.assertIn("CADENA_34", texto)
        self.assertIn("68d1d423", texto)

    def test_borradores_que_citan_k_ops_crit_declaran_la_cota(self):
        for p in _docs():
            texto = p.read_text(encoding="utf-8")
            if "k_ops_crit" not in texto and "349525" not in texto \
                    and "349 525" not in texto:
                continue
            self.assertTrue(
                _COCIENTE.search(texto),
                "%s cita k_ops_crit sin declarar la cota de cociente" % p)

    def test_86x3_con_secp_o_p256_lleva_aviso(self):
        for p in _docs():
            lineas = p.read_text(encoding="utf-8").splitlines()
            for i, linea in enumerate(lineas):
                if not _OCHENTA_Y_SEIS.search(linea):
                    continue
                if not _DOS_EXCEPCIONES.search(linea):
                    continue
                ventana = " ".join(lineas[i:i + 10])
                self.assertTrue(
                    _DISCLAIMER.search(ventana),
                    "%s:%d afirma 86x3 cerca de secp256k1/P-256 sin aviso"
                    % (p.name, i + 1))


if __name__ == "__main__":
    unittest.main()
