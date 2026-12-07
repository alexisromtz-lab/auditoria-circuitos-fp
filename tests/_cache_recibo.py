"""Cache determinista del recibo base para los tests de solo lectura.

``construir_recibo()`` cuesta alrededor de ocho segundos y muchos tests lo
invocan solo para leer secciones. Aqui se construye una vez por proceso y se
entrega siempre una copia profunda, de modo que ninguna mutacion de un test
contamine a otro ni cambie ninguna asercion.

Solo stdlib. El recibo es determinista, asi que la copia cacheada es
indistinguible de una construccion fresca.
"""

import copy
import functools
import os
import sys

_RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(_RAIZ, "src"))

from auditoria_fp.recibo import construir_recibo as _construir  # noqa: E402


@functools.lru_cache(maxsize=None)
def _base():
    return _construir()


def recibo_cacheado():
    """Copia profunda del recibo construido una sola vez por proceso."""
    return copy.deepcopy(_base())
