"""Canarios de flujo de Tutte: identidad, puentes y rango (H_ZK_103).

Un **flujo nulo en ningun lugar** sobre ``F_p`` es una asignacion
``f: E -> F_p \\ {0}`` que satisface la ley de Kirchhoff en cada vertice. El
polinomio de flujos de Tutte los cuenta:

    N_G(p) = #flujos sin ceros  =  (-1)^{|E|-|V|+c} T_G(0, 1 - p).

Este bloque anade tres certificados que no estaban en ``H_ZK_39``/``H_ZK_47``:

**1. Inclusion-exclusion por el complemento.** Forzar a cero un conjunto ``S``
de aristas deja un flujo sin ceros en ``E \\ S`` si y solo si el flujo restante
es una circulacion sobre ``E \\ S``. El numero de circulaciones de un subgrafo
con aristas ``F`` es ``p^{dim}`` con

    dim = |F| - rango(B_F) = |F| - (|V| - c(F)),

donde ``B_F`` es la matriz de incidencia **orientada** restringida a ``F``. Por
tanto

    N_G(p) = sum_{S subconjunto de E} (-1)^{|S|} p^{|E \\ S| - rango(B_{E \\ S})}.

El error tipico es usar ``|S| - rango(B_S)``; el bloque exhibe un grafo donde
esa version ingenua da otro numero, de modo que el complemento no es cosmetico.

**2. El puente como canario.** Si ``G`` tiene un puente, todo flujo lo mata:
el corte de una sola arista obliga ``f_e = 0``, luego ``N_G(p) = 0`` para todo
``p``. Reciprocamente, en el censo de grafos canonicos ``N_G(p) > 0`` equivale
a no tener puentes. La direccion segura (puente ``=>`` cero) es universal; la
reciproca se certifica sobre el censo finito.

**3. La dimension del subgrafo.** Para todo subconjunto ``F`` de aristas,
``rango(B_F) = |V| - c(F)``; se comprueba con eliminacion exacta sobre ``F_p``.
Esto enlaza el canario de flujo con el rango de la matriz de incidencia y con
la regla ``dim = |E \\ S| - rank(B_{E \\ S})`` que se usa en los gadgets.

Todo con ``int`` y ``Fraction``, sin ``float``, sin red y sin reloj.
"""

from .aritmetica import rango
from .tutte import (GRAFOS, _componentes, _contar_flujos,
                    _evaluar_polinomio, _es_puente)

#: Primos del censo de flujos (todos impares: el criterio de puentes es
#: universal, pero la reciproca sobre bridgeless falla en ``p = 2``).
PRIMOS = (5, 7, 11, 13)

#: Cota de fuerza bruta: solo se enumera si ``p^{|E|}`` no la supera.
LIMITE_BRUTO = 200000

#: Recuentos de referencia a ``p = 5`` (los ya certificados en ``H_ZK_39``).
REFERENCIA_P5 = {
    "B3": 12, "C3": 4, "C4": 4, "K13": 0,
    "K4": 24, "L3": 64, "Pata": 0, "W": 12,
}


# ---------------------------------------------------------------------------
# Incidencia y dimension
# ---------------------------------------------------------------------------

def incidencia(nodos, aristas):
    """Matriz de incidencia orientada ``V x |E|`` (lazos: columna nula)."""
    matriz = [[0] * len(aristas) for _ in range(nodos)]
    for j, (u, v) in enumerate(aristas):
        if u == v:
            continue
        matriz[u][j] = 1
        matriz[v][j] = -1
    return matriz


def rango_incidencia(nodos, aristas, p):
    """Rango exacto sobre ``F_p`` de la incidencia orientada."""
    if not aristas:
        return 0
    return rango(incidencia(nodos, aristas), p)


def puentes(nodos, aristas):
    """Indices de las aristas que son puente."""
    return [j for j in range(len(aristas)) if _es_puente(nodos, aristas, j)]


def dimension_rango(nodos, aristas, p):
    """Comprueba ``rank(B_F) = |V| - c(F)`` para *todos* los subconjuntos."""
    fallos = 0
    total = 0
    for mascara in range(1 << len(aristas)):
        F = [aristas[j] for j in range(len(aristas)) if mascara >> j & 1]
        componentes = _componentes(nodos, F)
        if rango_incidencia(nodos, F, p) != nodos - componentes:
            fallos += 1
        total += 1
    return {"total": total, "fallos": fallos}


# ---------------------------------------------------------------------------
# Tres conteos
# ---------------------------------------------------------------------------

def flujos_inclusion_exclusion(nodos, aristas, p, complemento=True):
    """Flujos sin ceros por inclusion-exclusion (con o sin el complemento)."""
    total = 0
    for mascara in range(1 << len(aristas)):
        S = [j for j in range(len(aristas)) if mascara >> j & 1]
        if complemento:
            F = [aristas[j] for j in range(len(aristas)) if not mascara >> j & 1]
        else:
            F = [aristas[j] for j in S]
        dimension = len(F) - rango_incidencia(nodos, F, p)
        total += (-1) ** len(S) * p ** dimension
    return total


def flujos_tutte(nodos, aristas, p):
    """``N_G(p) = (-1)^{|E|-|V|+c} T_G(0, 1 - p)``."""
    signo = (-1) ** (len(aristas) - nodos + _componentes(nodos, aristas))
    return signo * int(_evaluar_polinomio(nodos, aristas, 0, 1 - p))


def flujos_brutos(nodos, aristas, p):
    """Enumeracion directa de ``(F_p \\ {0})^{|E|}`` con Kirchhoff."""
    return _contar_flujos(nodos, aristas, p)


# ---------------------------------------------------------------------------
# Certificado
# ---------------------------------------------------------------------------

def auditar_flujo_tutte():
    """H_ZK_103: canarios de flujo, puentes y rango de la incidencia."""
    grafos = {}
    for nombre in sorted(GRAFOS):
        grafo = GRAFOS[nombre]
        nodos, aristas = grafo["nodos"], grafo["aristas"]
        filas = {}
        for p in PRIMOS:
            ie = flujos_inclusion_exclusion(nodos, aristas, p)
            tut = flujos_tutte(nodos, aristas, p)
            bruto = (flujos_brutos(nodos, aristas, p)
                     if p ** len(aristas) <= LIMITE_BRUTO else None)
            filas[str(p)] = {
                "inclusion_exclusion": ie,
                "tutte": tut,
                "bruto": bruto,
                "coincide": ie == tut and (bruto is None or bruto == ie),
            }
        grafos[nombre] = {
            "nodos": nodos,
            "aristas": len(aristas),
            "componentes": _componentes(nodos, aristas),
            "puentes": puentes(nodos, aristas),
            "flujos": filas,
        }
    dimensiones = {
        nombre: {str(p): dimension_rango(g["nodos"], g["aristas"], p)
                 for p in PRIMOS}
        for nombre, g in GRAFOS.items()
    }
    # El complemento importa: la version ingenua discrepa en algun caso.
    ingenuas = {}
    for nombre in sorted(GRAFOS):
        grafo = GRAFOS[nombre]
        for p in PRIMOS:
            mal = flujos_inclusion_exclusion(
                grafo["nodos"], grafo["aristas"], p, complemento=False)
            bien = grafos[nombre]["flujos"][str(p)]["inclusion_exclusion"]
            if mal != bien:
                ingenuas["%s/%d" % (nombre, p)] = {"ingenua": mal, "correcta": bien}

    todas = [(nombre, p, fila)
             for nombre, g in grafos.items()
             for p, fila in g["flujos"].items()]
    leyes = {
        "identidad_tutte": bool(all(f["inclusion_exclusion"] == f["tutte"]
                                    for _, _, f in todas)),
        "brutos_coinciden": bool(all(f["bruto"] is None or f["bruto"] == f["tutte"]
                                     for _, _, f in todas)),
        "dimension_exacta": bool(all(d["fallos"] == 0
                                     for g in dimensiones.values()
                                     for d in g.values())),
        "puente_anula": bool(all(
            g["flujos"][p]["tutte"] == 0
            for g in grafos.values() if g["puentes"]
            for p in g["flujos"])),
        "sin_puente_positivo": bool(all(
            g["flujos"][p]["tutte"] > 0
            for g in grafos.values() if not g["puentes"]
            for p in g["flujos"])),
        "referencia_p5": bool(all(
            grafos[nombre]["flujos"]["5"]["tutte"] == valor
            for nombre, valor in REFERENCIA_P5.items())),
        "complemento_necesario": bool(ingenuas),
    }
    return {
        "hito": "H_ZK_103",
        "esquema": "auditoria-circuitos-fp/recibo-v220",
        "primos": list(PRIMOS),
        "grafos": grafos,
        "dimensiones": dimensiones,
        "ingenuas_discrepan": ingenuas,
        "leyes": leyes,
        "verificado": all(leyes.values()),
    }


def _comprobar_flujo_tutte(resultado):
    """Recomputa el certificado y exige todas las leyes."""
    if resultado != auditar_flujo_tutte():
        raise AssertionError("H_ZK_103 no recomputa")
    if not resultado["verificado"]:
        raise AssertionError("H_ZK_103: alguna ley falla")
    k4 = resultado["grafos"]["K4"]["flujos"]["5"]["tutte"]
    if k4 != 24:
        raise AssertionError("H_ZK_103: K4/p=5 ya no da 24 flujos")
    if resultado["grafos"]["K13"]["flujos"]["5"]["tutte"] != 0:
        raise AssertionError("H_ZK_103: la estrella K13 deja de anular")
    if resultado["grafos"]["Pata"]["flujos"]["5"]["tutte"] != 0:
        raise AssertionError("H_ZK_103: la pata deja de anular")
    if len(resultado["grafos"]) != len(GRAFOS):
        raise AssertionError("H_ZK_103: faltan grafos del censo")
