#!/usr/bin/env python3
"""Lanzador del contrato estricto para un ``.r1cs`` externo.

Uso:
  python3 -B contrato_externo.py --r1cs mi.r1cs --sym mi.sym \
      --testigo mi.wtns [--dominios dominios.json] [--zk-bench DIR] [--json]
"""

import os
import sys

RAIZ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.contrato_externo import main  # noqa: E402


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
