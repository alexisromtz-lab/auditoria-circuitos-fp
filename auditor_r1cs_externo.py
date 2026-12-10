#!/usr/bin/env python3
"""Lanzador de H_ZK_EXT_1: auditor estatico de portabilidad sobre .r1cs.

Uso:
  python3 -B auditor_r1cs_externo.py
  python3 -B auditor_r1cs_externo.py --escribir RECIBO_AUDITOR_R1CS_EXTERNO.json
  python3 -B auditor_r1cs_externo.py --verificar RECIBO_AUDITOR_R1CS_EXTERNO.json
  python3 -B auditor_r1cs_externo.py --r1cs circuito.r1cs --sym circuito.sym \
      --dominios dominios.json [--testigo testigo.wtns]
"""

import os
import sys

RAIZ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.auditor_r1cs_externo import main  # noqa: E402


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
