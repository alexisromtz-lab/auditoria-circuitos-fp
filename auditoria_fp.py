#!/usr/bin/env python3
"""Punto de entrada de auditoria-circuitos-fp.

Uso:
  python3 -B auditoria_fp.py --generar
  python3 -B auditoria_fp.py --json
  python3 -B auditoria_fp.py --verificar
  python3 -B auditoria_fp.py --mutacion
  python3 -B auditoria_fp.py --self-test
"""

import os
import sys

RAIZ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.cli import main  # noqa: E402


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
