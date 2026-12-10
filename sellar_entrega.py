#!/usr/bin/env python3
"""Sello de entrega S1a: manifiesto sha256 de los archivos publicos.

Uso:
  python3 -B sellar_entrega.py --sell
  python3 -B sellar_entrega.py --check

``--sell`` escribe ``ENTREGA_S1A.json``; ``--check`` recomputa cada
sha256 y detecta cualquier byte alterado. Solo ``int``, sin ``float``,
sin red y sin reloj.
"""

import argparse
import hashlib
import json
import os
import sys

RAIZ = os.path.dirname(os.path.abspath(__file__))
RUTA_ENTREGA = os.path.join(RAIZ, "ENTREGA_S1A.json")

#: Archivos publicos de la entrega S1a. El manifiesto no se incluye a si
#: mismo para evitar una referencia circular.
ARCHIVOS = (
    "goldilocks_lessthan64/lessthan64_goldilocks.py",
    "goldilocks_lessthan64/RECIBOS_S1A.json",
    "goldilocks_lessthan64/NOTA_S1A_GOLDILOCKS.md",
    "recibos.py",
    "sellar_entrega.py",
    "test_portabilidad_externa.py",
    "OUTBOUND_AUDITORES.md",
)


def sha256_archivo(ruta):
    """sha256 de un archivo leido en bloques."""
    digest = hashlib.sha256()
    with open(ruta, "rb") as f:
        for bloque in iter(lambda: f.read(1 << 20), b""):
            digest.update(bloque)
    return digest.hexdigest()


def sha256_canonico(objeto):
    """sha256 del JSON canonico, excluyendo el propio campo ``sha256``."""
    copia = {clave: valor for clave, valor in objeto.items()
             if clave != "sha256"}
    texto = json.dumps(copia, sort_keys=True, separators=(",", ":"),
                       ensure_ascii=False)
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def construir_manifiesto():
    """Construye el manifiesto canonico de la entrega."""
    entradas = []
    for relativa in ARCHIVOS:
        ruta = os.path.join(RAIZ, relativa)
        entradas.append({
            "ruta": relativa,
            "sha256": sha256_archivo(ruta),
        })
    manifiesto = {
        "esquema": "auditoria-circuitos-fp/entrega-s1a",
        "version": "1.0.0",
        "archivos": entradas,
    }
    manifiesto["sha256"] = sha256_canonico(manifiesto)
    return manifiesto


def verificar_manifiesto(manifiesto):
    """Devuelve la lista de fallos del manifiesto, vacia si es valido."""
    if not isinstance(manifiesto, dict):
        return ["el manifiesto no es un objeto JSON"]
    fallos = []
    if manifiesto.get("esquema") != "auditoria-circuitos-fp/entrega-s1a":
        fallos.append("esquema inesperado")
    if manifiesto.get("sha256") != sha256_canonico(manifiesto):
        fallos.append("el sha256 del manifiesto no coincide")
    entradas = manifiesto.get("archivos")
    if not isinstance(entradas, list):
        return fallos + ["la lista de archivos no es una lista"]
    rutas = [entrada.get("ruta") for entrada in entradas
             if isinstance(entrada, dict)]
    if tuple(rutas) != ARCHIVOS:
        fallos.append("la lista de archivos no coincide con el kit")
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("entrada de archivo invalida")
            continue
        relativa = entrada.get("ruta")
        esperado = entrada.get("sha256")
        if not isinstance(relativa, str) or not isinstance(esperado, str):
            fallos.append("entrada de archivo incompleta")
            continue
        ruta = os.path.join(RAIZ, relativa)
        try:
            obtenido = sha256_archivo(ruta)
        except OSError:
            fallos.append("%s: no se pudo leer" % relativa)
            continue
        if obtenido != esperado:
            fallos.append("%s: sha256 no coincide" % relativa)
    return fallos


def _escribir_manifiesto(ruta, manifiesto):
    with open(ruta, "w", encoding="utf-8", newline="\n") as f:
        f.write(json.dumps(manifiesto, indent=2, sort_keys=True,
                           ensure_ascii=False) + "\n")


def main(argv):
    parser = argparse.ArgumentParser(
        prog="sellar_entrega.py",
        description="Manifiesto sha256 de la entrega S1a.")
    grupo = parser.add_mutually_exclusive_group(required=True)
    grupo.add_argument("--sell", action="store_true",
                       help="escribe el manifiesto de entrega")
    grupo.add_argument("--check", action="store_true",
                       help="verifica el manifiesto de entrega")
    parser.add_argument("--ruta", default=RUTA_ENTREGA,
                        help="ruta del manifiesto (por defecto ENTREGA_S1A.json)")
    args = parser.parse_args(argv)

    if args.sell:
        manifiesto = construir_manifiesto()
        _escribir_manifiesto(args.ruta, manifiesto)
        print("RC 0: manifiesto emitido en %s" % args.ruta)
        print("sha256: %s" % manifiesto["sha256"])
        return 0

    try:
        with open(args.ruta, "r", encoding="utf-8") as f:
            manifiesto = json.load(f)
    except (OSError, ValueError) as error:
        print("RC 1: manifiesto ilegible: %s" % error)
        return 1
    fallos = verificar_manifiesto(manifiesto)
    if fallos:
        print("RC 1: entrega S1a invalida con %d fallo(s)" % len(fallos))
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1
    print("archivo                                        sha256")
    for entrada in manifiesto["archivos"]:
        print("%-46s %s" % (entrada["ruta"], entrada["sha256"][:16]))
    print("RC 0: entrega S1a valida (sha256 %s)"
          % manifiesto["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
