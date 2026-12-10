#!/usr/bin/env python3
"""Comprobador del recibo S1a de Goldilocks.

Uso:
  python3 -B recibos.py --check
  python3 -B recibos.py --check goldilocks_lessthan64/RECIBOS_S1A.json

Verifica el sha256 canonico, las 67 restricciones del gadget y la
colision de testigos. Solo ``int``, sin ``float``, sin red y sin reloj.
"""

import argparse
import json
import os
import sys

RAIZ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(RAIZ, "goldilocks_lessthan64"))

import lessthan64_goldilocks as s1a  # noqa: E402

RUTA_RECIBO = os.path.join(RAIZ, "goldilocks_lessthan64",
                           "RECIBOS_S1A.json")


def main(argv):
    parser = argparse.ArgumentParser(
        prog="recibos.py",
        description="Comprueba el recibo S1a de LessThan(64).")
    parser.add_argument("--check", nargs="?", const=RUTA_RECIBO, default=None,
                        metavar="JSON",
                        help="ruta del recibo (por defecto RECIBOS_S1A.json)")
    args = parser.parse_args(argv)
    if args.check is None:
        parser.error("se requiere --check")

    try:
        with open(args.check, "r", encoding="utf-8") as f:
            recibo = json.load(f)
    except (OSError, ValueError) as error:
        print("RC 1: recibo ilegible: %s" % error)
        return 1

    fallos = s1a.verificar_recibo(recibo)
    if fallos:
        print("RC 1: recibo invalido con %d fallo(s)" % len(fallos))
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1

    print("p = %d" % s1a.P)
    print("publico = a=%d, b=%d, out=%d"
          % (recibo["publico"]["a"], recibo["publico"]["b"],
             recibo["publico"]["out"]))
    print("k_int = %d" % recibo["k_int"])
    print("w != w_prima: %s" % recibo["verificacion"]["distintos"])
    print("RC 0: recibo S1a valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
