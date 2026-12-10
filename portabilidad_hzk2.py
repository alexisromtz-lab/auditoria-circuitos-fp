#!/usr/bin/env python3
"""Lanzador de H_ZK_PORT_2: portabilidad multi-cuerpo y plegado modular.

Uso:
  python3 -B portabilidad_hzk2.py
  python3 -B portabilidad_hzk2.py --escribir RECIBO_PORTABILIDAD_HZK2.json
  python3 -B portabilidad_hzk2.py --verificar RECIBO_PORTABILIDAD_HZK2.json
"""

import os
import sys

RAIZ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp.portabilidad_cuerpos import main  # noqa: E402


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
