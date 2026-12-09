"""Redes de gadgets, holonomias de ciclo y torsion global (H_ZK_93).

``H_ZK_90`` midio la torsion de un unico gadget como el orden del grupo
finito que define su matriz de ciclo. Al apilar gadgets en una red aparecen
ciclos que no viven en un solo gadget y la pregunta natural es si la torsion
global se obtiene multiplicando (o tomando el ``mcd`` de) las holonomias de
los ciclos fundamentales de un arbol de expansion.

La respuesta es **no**. Este bloque documenta el fallo con dos mecanismos
independientes y a la vez aisla la igualdad que si es cierta.

Sea ``M`` la matriz de incidencia ``E x V`` de la red, con una fila por
arista ``(u, v, a, b)`` que suma ``a`` en ``u`` y ``b`` en ``v``. Si la red
es conexa, ``M`` tiene rango columna completo ``V``. La **torsion global** es
el producto de los invariantes de Smith mayores que ``1``, y el teorema de
los menores dice que ese producto coincide con el ``mcd`` de los **menores
maximales** (los determinantes ``V x V`` de todas las elecciones de ``V``
aristas). Llamamos ``Delta_red`` a ese ``mcd``; la ley

    ``Delta_red == orden de torsion``

es exacta y se comprueba en todas las redes del bloque.

Lo que falla es sustituir ``Delta_red`` por las holonomias de los ciclos
fundamentales de **un** arbol de expansion:

* en la red ``CE_FUNDAMENTALES`` la torsion es ``2`` y sin embargo el arbol
  de expansion por omision produce holonomias ``4`` y ``4``, cuyo ``mcd`` es
  ``4``. El ``mcd`` fundamental divide a ``Delta_red`` pero puede ser
  estrictamente mayor; para otra eleccion de arbol baja a ``2``, de modo que
  ni siquiera es un invariante de la red;
* el par ``Theta(6)`` / ``Theta(6, 5)`` muestra el mismo efecto con un
  argumento aritmetico limpio. El primero tiene menores ``6`` y ``12`` y
  torsion ``6``; anadir una rama de holonomia ``5``, coprima con ``6``, deja
  los menores ``6`` y ``12`` intactos pero colapsa la forma de Smith a
  ``[1, 1]``: la torsion pasa a ser ``1``. Multiplicar las holonomias
  (``6 * 12 * 5``) o quedarse con la primera (``6``) predice cualquier cosa
  menos ``1``.

La conclusion operativa es que la torsion global no es un producto de
holonomias locales: es el ``mcd`` de los menores maximales, y ese ``mcd``
solo puede calcularse mirando todas las elecciones de ``V`` aristas, no un
arbol. Toda la aritmetica es entera exacta: cero ``float``, cero red y cero
azar del sistema.
"""

from itertools import combinations
from math import gcd

from .r1cs_smith import _smith_rectangular
from .tutte import _determinante_bareiss

#: Theta de holonomias ``6`` y ``12``: forma de Smith ``[1, 6]``.
THETA_SEIS = ((0, 1, 1, 1), (0, 1, 7, 1), (0, 1, 13, 1))

#: El mismo Theta con una rama de holonomia ``5``: la torsion colapsa.
THETA_CINCO = THETA_SEIS + ((0, 1, 6, 1),)

#: Red conexa con torsion ``2`` y holonomias fundamentales ``4`` y ``4``.
CE_FUNDAMENTALES = ((0, 1, 1, 1), (0, 2, 1, 1), (0, 3, 2, 2),
                    (1, 2, 1, 1), (1, 3, 1, 1))

#: Arbol de expansion por omision de ``CE_FUNDAMENTALES`` (indices 0, 1, 2).
ARBOL_CE = (0, 1, 2)

#: Arbol alternativo de ``CE_FUNDAMENTALES`` que si da ``Delta_red``.
ARBOL_CE_ALTERNO = (0, 1, 4)


# ---------------------------------------------------------------------------
# Incidencia, forma de Smith y menores.
# ---------------------------------------------------------------------------

def _matriz(nodos, aristas):
    """Matriz de incidencia ``E x V`` con pesos ``(u, v, a, b)``."""
    matriz = [[0] * nodos for _ in aristas]
    for i, (u, v, a, b) in enumerate(aristas):
        matriz[i][u] += a
        matriz[i][v] += b
    return matriz


def _snf(nodos, aristas):
    """Factores invariantes de Smith de la incidencia."""
    return [int(factor) for factor in _smith_rectangular(
        _matriz(nodos, aristas))[0]]


def _rango(nodos, aristas):
    return len(_snf(nodos, aristas))


def _orden(nodos, aristas):
    """Orden de la torsion: producto de los invariantes mayores que ``1``."""
    orden = 1
    for factor in _snf(nodos, aristas):
        if factor > 1:
            orden *= factor
    return orden


def _menores(nodos, aristas):
    """Menores maximales ``V x V`` distintos en valor absoluto, ordenados."""
    matriz = _matriz(nodos, aristas)
    menores = set()
    for filas in combinations(range(len(aristas)), nodos):
        menor = _determinante_bareiss(
            [[matriz[i][j] for j in range(nodos)] for i in filas])
        menores.add(abs(menor))
    return sorted(menores)


def _delta_red(nodos, aristas):
    """``mcd`` de los menores maximales: la torsion por el teorema de menores."""
    valor = 0
    for menor in _menores(nodos, aristas):
        valor = gcd(valor, menor)
    return valor


# ---------------------------------------------------------------------------
# Arbol de expansion y holonomias de los ciclos fundamentales.
# ---------------------------------------------------------------------------

def _arbol_expansion(nodos, aristas):
    """Indices del arbol de expansion por omision, o ``None`` si no conexa."""
    padre = list(range(nodos))

    def raiz(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    arbol = []
    for i, (u, v, _, _) in enumerate(aristas):
        ru, rv = raiz(u), raiz(v)
        if ru != rv:
            padre[ru] = rv
            arbol.append(i)
    return arbol if len(arbol) == nodos - 1 else None


def _holonomias_fundamentales(nodos, aristas, arbol=None):
    """Determinantes de las filas del arbol mas cada arista de cierre."""
    if arbol is None:
        arbol = _arbol_expansion(nodos, aristas)
    if arbol is None:
        return None
    matriz = _matriz(nodos, aristas)
    holonomias = []
    for i in range(len(aristas)):
        if i in arbol:
            continue
        holonomias.append(abs(_determinante_bareiss(
            [matriz[j] for j in list(arbol) + [i]])))
    return holonomias


def _mcd_holonomias(nodos, aristas, arbol=None):
    valor = 0
    for holonomia in _holonomias_fundamentales(nodos, aristas, arbol):
        valor = gcd(valor, holonomia)
    return valor


# ---------------------------------------------------------------------------
# Auditoria del bloque.
# ---------------------------------------------------------------------------

def _informe(nombre, nodos, aristas):
    arbol = _arbol_expansion(nodos, aristas)
    holonomias = _holonomias_fundamentales(nodos, aristas, arbol)
    return {
        "nombre": nombre,
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "rango": _rango(nodos, aristas),
        "forma_smith": _snf(nodos, aristas),
        "orden_torsion": _orden(nodos, aristas),
        "menores_maximales": _menores(nodos, aristas),
        "delta_red": _delta_red(nodos, aristas),
        "arbol": list(arbol) if arbol is not None else None,
        "holonomias_fundamentales": holonomias,
        "mcd_holonomias": _mcd_holonomias(nodos, aristas, arbol),
    }


def auditar_red_gadgets():
    """H_ZK_93: torsion global frente a holonomias de ciclos fundamentales."""
    theta_seis = _informe("Theta_6_12", 2, THETA_SEIS)
    theta_cinco = _informe("Theta_6_12_5", 2, THETA_CINCO)
    ce = _informe("CE_fundamentales", 4, CE_FUNDAMENTALES)

    ce_alterno = {
        "arbol": list(ARBOL_CE_ALTERNO),
        "holonomias_fundamentales": _holonomias_fundamentales(
            4, CE_FUNDAMENTALES, ARBOL_CE_ALTERNO),
        "mcd_holonomias": _mcd_holonomias(
            4, CE_FUNDAMENTALES, ARBOL_CE_ALTERNO),
    }

    # El colapso del Theta solo depende de que 5 sea coprima con 6.
    colapso = {
        "menores_theta_intactos": bool(
            6 in theta_cinco["menores_maximales"]
            and 12 in theta_cinco["menores_maximales"]),
        "forma_smith_theta": theta_seis["forma_smith"],
        "forma_smith_colapsada": theta_cinco["forma_smith"],
        "torsion_theta": theta_seis["orden_torsion"],
        "torsion_colapsada": theta_cinco["orden_torsion"],
        "producto_holonomias": (theta_cinco["holonomias_fundamentales"][0]
                                * theta_cinco["holonomias_fundamentales"][1]
                                * theta_cinco["holonomias_fundamentales"][2]),
        "coprimo": gcd(5, 6) == 1,
    }

    redes = (theta_seis, theta_cinco, ce)
    leyes = {
        "delta_red_es_la_torsion": bool(
            all(red["delta_red"] == red["orden_torsion"] for red in redes)),
        "theta_seis_torsion_6": bool(
            theta_seis["forma_smith"] == [1, 6]
            and theta_seis["orden_torsion"] == 6
            and theta_seis["delta_red"] == 6),
        "theta_seis_menores_6_12": bool(
            theta_seis["menores_maximales"] == [6, 12]),
        "theta_cinco_colapsa": bool(
            theta_cinco["forma_smith"] == [1, 1]
            and theta_cinco["orden_torsion"] == 1
            and theta_cinco["delta_red"] == 1),
        "rama_5_conserva_menores_6_12": bool(
            colapso["menores_theta_intactos"]
            and 5 in theta_cinco["menores_maximales"]),
        "producto_holonomias_no_es_torsion": bool(
            colapso["coprimo"]
            and colapso["producto_holonomias"] != theta_cinco["orden_torsion"]),
        "fundamentales_sobreestiman": bool(
            ce["holonomias_fundamentales"] == [4, 4]
            and ce["mcd_holonomias"] == 4
            and ce["delta_red"] == 2
            and ce["orden_torsion"] == 2),
        "delta_divide_al_mcd_fundamental": bool(
            ce["mcd_holonomias"] % ce["delta_red"] == 0),
        "arbol_cambia_el_mcd": bool(
            ce_alterno["mcd_holonomias"] == ce["delta_red"]),
        "ce_forma_smith": bool(ce["forma_smith"] == [1, 1, 1, 2]),
    }
    return {
        "metodo": "menores_maximales_y_holonomias_de_arbol",
        "campo": "int",
        "theta_seis": theta_seis,
        "theta_cinco": theta_cinco,
        "colapso": colapso,
        "ce_fundamentales": ce,
        "ce_arbol_alterno": ce_alterno,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_red_gadgets(resultado):
    """Recomputa el bloque y exige el colapso del Theta y el contraejemplo."""
    esperado = auditar_red_gadgets()
    if resultado != esperado:
        raise AssertionError("el bloque de redes de gadgets no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de redes de gadgets falla")
    if resultado["theta_seis"]["orden_torsion"] != 6:
        raise AssertionError("Theta(6, 12) no tiene torsion 6")
    if resultado["theta_cinco"]["orden_torsion"] != 1:
        raise AssertionError("la rama de holonomia 5 no colapsa la torsion")
    if resultado["ce_fundamentales"]["mcd_holonomias"] != 4:
        raise AssertionError("el contraejemplo no sobreestima la torsion")
    if resultado["ce_fundamentales"]["delta_red"] != 2:
        raise AssertionError("el contraejemplo no tiene Delta_red 2")
    if resultado["ce_arbol_alterno"]["mcd_holonomias"] != 2:
        raise AssertionError("el arbol alterno no recupera Delta_red")
