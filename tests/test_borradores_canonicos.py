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
_SIN_BORRADORES = not DIR.is_dir()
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


@unittest.skipIf(_SIN_BORRADORES, "borradores archivados")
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


@unittest.skipIf(_SIN_BORRADORES, "borradores archivados")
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


@unittest.skipIf(_SIN_BORRADORES, "borradores archivados")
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
_TECHO = re.compile(r"349\s*525|87\s*381|16\s*384|131\s*072")
_AVISO_TECHO = re.compile(
    r"techo|ceiling|caja|box|no alcanz|inalcanz|unreachable", re.IGNORECASE)
_OCHENTA_Y_SEIS = re.compile(r"86\s*[x×]\s*3")
_DOS_EXCEPCIONES = re.compile(r"secp256k1|P-256")
_DISCLAIMER = re.compile(
    r"desbord|overflow|258|259|88\s*[x×]\s*3|m\s*=\s*4|no admite|"
    r"\bnot\b|only as|solo como|requiere|need", re.IGNORECASE)


@unittest.skipIf(_SIN_BORRADORES, "borradores archivados")
class TestCotaDeCociente(unittest.TestCase):
    """El tope de caja no es el tope real: Q crece con k (H_ZK_CADENA_34)."""

    def test_indice_declara_la_regla(self):
        texto = (DIR / "INDICE_BORRADORES.md").read_text(encoding="utf-8")
        self.assertIn("k_cociente", texto)
        self.assertIn("CADENA_34", texto)
        recibo = json.loads((RAIZ / "RECIBO_PORTABILIDAD_FF_C3_CADENA_OPS.json")
                            .read_text(encoding="utf-8"))
        self.assertIn(recibo["sha256"][:8], texto)

    def test_borradores_que_citan_k_ops_crit_declaran_la_cota(self):
        for p in _docs():
            texto = p.read_text(encoding="utf-8")
            if "k_ops_crit" not in texto and "349525" not in texto \
                    and "349 525" not in texto:
                continue
            self.assertTrue(
                _COCIENTE.search(texto),
                "%s cita k_ops_crit sin declarar la cota de cociente" % p)

    def test_k_ops_crit_de_caja_no_se_presenta_como_alcanzable(self):
        """349525 y 87381 son techos de caja, no profundidades."""
        for p in _docs():
            lineas = p.read_text(encoding="utf-8").splitlines()
            for i, linea in enumerate(lineas):
                if not _TECHO.search(linea):
                    continue
                ventana = " ".join(lineas[max(0, i - 10):i + 11])
                self.assertTrue(
                    _AVISO_TECHO.search(ventana),
                    "%s:%d cita un techo de caja como profundidad alcanzable"
                    % (p.name, i + 1))


if __name__ == "__main__":
    unittest.main()
