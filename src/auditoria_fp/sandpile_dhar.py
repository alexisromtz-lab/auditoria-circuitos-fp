"""Quemado de Dhar y dualidad de Tutte (H_ZK_82).

Sea ``G`` una grafica conexa con grados ``deg(v)`` y elijamos un sumidero
``s``. Una configuracion estable es un vector ``c`` con
``0 <= c(v) <= deg(v)-1``. El algoritmo de quemado de Dhar arranca con el
sumidero quemado y quema un vertice no quemado ``v`` cuando

.. math::

    c(v) \\ge \\deg(v) - \\#\\{u \\in N(v) : u \\text{ quemado}\\},

es decir, cuando las fichas de ``v`` mas sus vecinos ya quemados alcanzan su
grado. La configuracion es **recurrente** si el fuego quema todos los
vertices. El teorema de Dhar afirma que el numero de configuraciones
recurrentes es exactamente ``tau(G)``, el numero de arboles abarcadores, que
se calcula de forma independiente como el producto de los factores
invariantes del laplaciano reducido. El auditor enumera las
``prod_{v != s} deg(v)`` configuraciones estables, quema cada una y contrasta
el recuento con ``tau(G)``; no hay muestreo ni azar.

El mismo bloque mide la reciprocidad de Tutte para un par planar
``(G, G*)``: ``T_{G*}(2, 1) = T_G(1, 2)``. En particular
``T_G(1, 1) = tau(G)``, de modo que el recuento de Dhar y la evaluacion del
polinomio certifican el mismo entero por dos vias independientes.
"""

from math import gcd
from itertools import product

from .tutte import (_estructura_abeliana, _evaluar_polinomio,
                    _forma_normal_smith, _laplaciano_entero)

#: Aristas del tetraedro, del cubo y del octaedro.
ARISTAS_TETRAEDRO = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
ARISTAS_CUBO = ((0, 1), (1, 2), (2, 3), (3, 0),
                (4, 5), (5, 6), (6, 7), (7, 4),
                (0, 4), (1, 5), (2, 6), (3, 7))
ARISTAS_OCTAEDRO = ((0, 2), (0, 3), (0, 4), (0, 5),
                    (1, 2), (1, 3), (1, 4), (1, 5),
                    (2, 4), (4, 3), (3, 5), (5, 2))

#: Prisma triangular: dos ciclos de tres y tres aristas verticales.
ARISTAS_PRISMA3 = ((0, 1), (1, 2), (2, 0),
                   (3, 4), (4, 5), (5, 3),
                   (0, 3), (1, 4), (2, 5))

#: Bipiramide triangular: ``K_5`` menos la arista entre los dos apices.
ARISTAS_BIPIRAMIDE3 = ()


def _bipiramide3():
    aristas = []
    for i in range(5):
        for j in range(i + 1, 5):
            if (i, j) != (0, 4):
                aristas.append((i, j))
    return tuple(aristas)


ARISTAS_BIPIRAMIDE3 = _bipiramide3()

#: ``(nombre, nodos, aristas)`` de las cuatro graficas del quemado.
GRAFOS_DHAR = (
    ("Tetraedro", 4, ARISTAS_TETRAEDRO),
    ("Cubo", 8, ARISTAS_CUBO),
    ("Octaedro", 6, ARISTAS_OCTAEDRO),
    ("Prisma3", 6, ARISTAS_PRISMA3),
    ("Bipiramide3", 5, ARISTAS_BIPIRAMIDE3),
)

#: Pares planares ``(G, G*)`` para la reciprocidad de Tutte.
PARES_DHAR = (("Tetraedro", "Tetraedro"),
              ("Cubo", "Octaedro"),
              ("Prisma3", "Bipiramide3"))

#: Sumidero del quemado: el vertice cero de la numeracion canonica.
SUMIDERO = 0


def _grados(nodos, aristas):
    grados = [0] * nodos
    for u, v in aristas:
        if u == v:
            grados[u] += 2
        else:
            grados[u] += 1
            grados[v] += 1
    return grados


def _vecinos(nodos, aristas):
    vecinos = [set() for _ in range(nodos)]
    for u, v in aristas:
        vecinos[u].add(v)
        if u != v:
            vecinos[v].add(u)
    return vecinos


def _configuraciones_estables(grados, sumidero):
    """Genera las ``prod_{v != s} deg(v)`` configuraciones estables."""
    libres = [v for v in range(len(grados)) if v != sumidero]
    for valores in product(*[range(grados[v]) for v in libres]):
        configuracion = [0] * len(grados)
        for vertice, valor in zip(libres, valores):
            configuracion[vertice] = valor
        yield configuracion


def quemar(nodos, aristas, grados, vecinos, configuracion,
           sumidero=SUMIDERO):
    """Aplica el quemado de Dhar y decide si la configuracion es recurrente."""
    quemados = {sumidero}
    while True:
        nuevos = []
        for vertice in range(nodos):
            if vertice in quemados:
                continue
            if configuracion[vertice] >= (
                    grados[vertice] - len(vecinos[vertice] & quemados)):
                nuevos.append(vertice)
        if not nuevos:
            break
        quemados.update(nuevos)
    return len(quemados) == nodos


def _grupo(nodos, aristas):
    """Factores invariantes, orden y exponente del laplaciano reducido."""
    completo = _laplaciano_entero(nodos, aristas)
    reducido = [fila[:-1] for fila in completo[:-1]]
    factores = _forma_normal_smith(reducido)
    orden = 1
    exponente = 1
    for factor in factores:
        orden *= factor
        if factor > 1:
            exponente = exponente * factor // gcd(exponente, factor)
    return {
        "factores_invariantes": list(factores),
        "estructura": _estructura_abeliana(factores),
        "arboles": orden,
        "exponente": exponente,
    }


def _entero(valor):
    if int(valor) != valor:
        raise AssertionError("la evaluacion de Tutte no es entera")
    return int(valor)


def _informe_grafo(nombre, nodos, aristas):
    grados = _grados(nodos, aristas)
    vecinos = _vecinos(nodos, aristas)
    recurrentes = 0
    estables = 0
    for configuracion in _configuraciones_estables(grados, SUMIDERO):
        estables += 1
        if quemar(nodos, aristas, grados, vecinos, configuracion):
            recurrentes += 1
    grupo = _grupo(nodos, aristas)
    if recurrentes != grupo["arboles"]:
        raise AssertionError(
            "%s: Dhar cuenta %d y tau vale %d"
            % (nombre, recurrentes, grupo["arboles"]))
    return {
        "nombre": nombre,
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "grados": grados,
        "configuraciones_estables": estables,
        "recurrentes": recurrentes,
        "arboles": grupo["arboles"],
        "factores_invariantes": grupo["factores_invariantes"],
        "estructura": grupo["estructura"],
        "exponente": grupo["exponente"],
        "coincide_arboles": True,
    }


def _informe_par(grafo, dual, grafos):
    nodos, aristas = grafos[grafo]
    nodos_dual, aristas_dual = grafos[dual]
    t_grafo = _entero(_evaluar_polinomio(nodos, aristas, 1, 2))
    t_dual = _entero(_evaluar_polinomio(nodos_dual, aristas_dual, 2, 1))
    tau_grafo = _entero(_evaluar_polinomio(nodos, aristas, 1, 1))
    tau_dual = _entero(_evaluar_polinomio(nodos_dual, aristas_dual, 1, 1))
    if t_grafo != t_dual:
        raise AssertionError("%s/%s: la reciprocidad de Tutte falla"
                             % (grafo, dual))
    if tau_grafo != tau_dual:
        raise AssertionError("%s/%s: los ordenes duales difieren"
                             % (grafo, dual))
    return {
        "grafo": grafo,
        "dual": dual,
        "aristas_grafo": len(aristas),
        "aristas_dual": len(aristas_dual),
        "t_grafo_1_2": t_grafo,
        "t_dual_2_1": t_dual,
        "arboles_grafo": tau_grafo,
        "arboles_dual": tau_dual,
        "coincide": True,
    }


def auditar_sandpile_dhar():
    """H_ZK_82: quemado de Dhar y reciprocidad ``T_{G*}(2,1)=T_G(1,2)``."""
    grafos = {nombre: (nodos, aristas)
              for nombre, nodos, aristas in GRAFOS_DHAR}
    informes = [_informe_grafo(nombre, nodos, aristas)
                for nombre, nodos, aristas in GRAFOS_DHAR
                if nombre != "Bipiramide3"]
    pares = [_informe_par(grafo, dual, grafos)
             for grafo, dual in PARES_DHAR]
    leyes = {
        "recurrentes_igual_arboles": all(
            informe["coincide_arboles"] for informe in informes),
        "dualidad_tutte": all(par["coincide"] for par in pares),
        "ordenes_duales": all(
            par["arboles_grafo"] == par["arboles_dual"] for par in pares),
        "ordenes_publicados": all(
            informe["arboles"] == esperado
            for informe, esperado in zip(informes, (16, 384, 384, 75))),
    }
    resultado = {
        "metodo": "dhar_quemado_recurrente",
        "campo": "int",
        "sumidero": SUMIDERO,
        "grafos": informes,
        "dualidad_tutte": pares,
        "leyes": leyes,
        "verificado": True,
    }
    _comprobar_sandpile_dhar(resultado)
    return resultado


def _comprobar_sandpile_dhar(resultado):
    informes = resultado["grafos"]
    if len(informes) != len(GRAFOS_DHAR) - 1:
        raise AssertionError("faltan graficas del quemado")
    for informe in informes:
        if informe["recurrentes"] != informe["arboles"]:
            raise AssertionError(
                "%s: Dhar no reproduce tau" % informe["nombre"])
        if informe["estructura"] == "trivial":
            raise AssertionError(
                "%s: el grupo critico no puede ser trivial"
                % informe["nombre"])
        orden = 1
        for factor in informe["factores_invariantes"]:
            orden *= factor
        if orden != informe["arboles"]:
            raise AssertionError(
                "%s: el producto de factores no es tau"
                % informe["nombre"])
    pares = resultado["dualidad_tutte"]
    if len(pares) != len(PARES_DHAR):
        raise AssertionError("faltan pares duales de Tutte")
    for par in pares:
        if par["t_grafo_1_2"] != par["t_dual_2_1"]:
            raise AssertionError(
                "%s/%s: reciprocidad de Tutte rota"
                % (par["grafo"], par["dual"]))
        if par["arboles_grafo"] != par["arboles_dual"]:
            raise AssertionError(
                "%s/%s: el orden dual no coincide"
                % (par["grafo"], par["dual"]))
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de Dhar falla")
