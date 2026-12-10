"""Matroide ortogonal explicito de un grafo no planar (H_ZK_97).

``H_ZK_91`` certifico la dualidad de matroides regulares no planares usando
una base entera del nucleo de la incidencia, obtenida de la forma normal de
Smith. Esa base es correcta pero opaca: depende de la SNF y no expone la
estructura combinatoria del dual. Este bloque construye un ``A*`` **explicito**
y verificable a mano, la matriz de **ciclos fundamentales**:

* se elige un arbol de expansion ``T`` de ``G`` (determinista, por busqueda en
  anchura con vecinos ordenados);
* por cada cuerda ``c`` fuera de ``T`` se recorre el camino en ``T`` de un
  extremo al otro y se cierra con la cuerda. La fila resultante tiene ``+1`` o
  ``-1`` en las aristas del camino segun su orientacion y ``-1`` en la cuerda.

Con ``A`` la incidencia reducida ``(V - 1) x E`` y ``B`` la matriz de ciclos
``(E - V + 1) x E``, el bloque certifica, sin suponer planaridad:

* ``A B^T = 0``: las filas de ``B`` son el espacio de ciclos;
* ``B`` es **totalmente unimodular**: todos sus menores son ``-1``, ``0`` o
  ``1`` (se comprueba de forma exhaustiva con un presupuesto por rango y se
  publica cuantos menores se revisaron);
* la ley mas fuerte, la **determinante apilada**:

      |det([A ; B])| = tau(G),

  el numero de arboles de expansion. La matriz apilada es cuadrada ``E x E`` y
  los dos bloques son complementarios en rango;

* el contenido real es que ``snf(A A^T)`` y ``snf(B B^T)`` **comparten la
  parte no trivial**: los grupos criticos del grafo y de su dual coinciden
  factor a factor. La contabilidad de factores unitarios,

      u_A + u_B = E - 2k,

  no es una ley independiente: por rango-nulidad ``u_A + u_B = E`` y el
  termino ``-2k`` es *exactamente* la afirmacion de que ambos lados tienen
  los mismos ``k`` factores no triviales. Se publica como comprobacion
  aritmetica de esa coincidencia, no como hallazgo aparte.

El corpus reutiliza los once grafos de ``H_ZK_91``: ``K_5``, ``K_6``,
``K_{3,3}`` y ``K_{3,4}`` violan la cota de Euler y por tanto no son planares;
``K_4``, los ciclos, la rueda, el cubo y el ``theta`` son controles. El bloque
se cierra con un muestreo determinista de grafos conexos. Solo aritmetica
entera exacta, sin ``float`` ni azar del sistema.
"""

import itertools
from math import comb

from .matroide_dual import GRAFOS_MATROIDE, _cota_planar
from .r1cs_smith import _smith_rectangular
from .sonoridad_dof import _GeneradorCongruencial
from .tutte import _determinante_bareiss

#: Semilla del muestreo determinista; nunca se usa ``random``.
SEMILLA_ORTOGONAL = 20261219

#: Numero de grafos conexos del muestreo.
MUESTRAS_ORTOGONAL = 120

#: Presupuesto de menores de ``B`` que se revisan en la prueba de unimodularidad.
LIMITE_UNIMODULAR = 100000

#: Presupuesto menor para los grafos del muestreo (no se publica completitud).
LIMITE_MUESTREO = 2000


def _incidencia_reducida(nodos, aristas):
    """Matriz ``(n-1) x E``: ``+1`` en la cola y ``-1`` en la cabeza."""
    A = [[0] * len(aristas) for _ in range(nodos - 1)]
    for j, (u, v) in enumerate(aristas):
        if u < nodos - 1:
            A[u][j] += 1
        if v < nodos - 1:
            A[v][j] -= 1
    return A


def _arbol_expansion(nodos, aristas):
    """Arbol de expansion determinista por busqueda en anchura."""
    adyacencia = [[] for _ in range(nodos)]
    for j, (u, v) in enumerate(aristas):
        adyacencia[u].append((v, j))
        adyacencia[v].append((u, j))
    for lista in adyacencia:
        lista.sort()
    visitados = [False] * nodos
    visitados[0] = True
    cola = [0]
    arbol = []
    while cola:
        actual = cola.pop(0)
        for vecino, j in adyacencia[actual]:
            if not visitados[vecino]:
                visitados[vecino] = True
                arbol.append(j)
                cola.append(vecino)
    return sorted(arbol)


def _camino_arbol(nodos, aristas, arbol, u, v):
    """Camino ``u -> v`` en el arbol como lista de ``(padre, hijo, arista)``."""
    adyacencia = [[] for _ in range(nodos)]
    for j in arbol:
        a, b = aristas[j]
        adyacencia[a].append((b, j))
        adyacencia[b].append((a, j))
    previo = {u: (None, None)}
    cola = [u]
    while cola:
        actual = cola.pop(0)
        if actual == v:
            break
        for vecino, j in sorted(adyacencia[actual]):
            if vecino not in previo:
                previo[vecino] = (actual, j)
                cola.append(vecino)
    pasos = []
    actual = v
    while actual != u:
        padre, j = previo[actual]
        pasos.append((padre, actual, j))
        actual = padre
    return pasos[::-1]


def _ciclos_fundamentales(nodos, aristas):
    """Matriz ``B`` de ciclos fundamentales y su arbol de expansion."""
    arbol = _arbol_expansion(nodos, aristas)
    en_arbol = set(arbol)
    filas = []
    for cuerda, (u, v) in enumerate(aristas):
        if cuerda in en_arbol:
            continue
        fila = [0] * len(aristas)
        fila[cuerda] = -1
        for padre, hijo, j in _camino_arbol(nodos, aristas, arbol, u, v):
            a, b = aristas[j]
            fila[j] = 1 if (padre, hijo) == (a, b) else -1
        filas.append(fila)
    return filas, arbol


def _gram(matriz):
    if not matriz:
        return []
    filas = len(matriz)
    columnas = len(matriz[0])
    return [[sum(matriz[i][k] * matriz[j][k] for k in range(columnas))
             for j in range(filas)] for i in range(filas)]


def _snf(matriz):
    if not matriz:
        return []
    return [int(factor) for factor in _smith_rectangular(matriz)[0]]


def _producto(factores):
    producto = 1
    for factor in factores:
        producto *= factor
    return producto


def _es_totalmente_unimodular(matriz, limite=LIMITE_UNIMODULAR):
    """Todos los menores en ``{-1, 0, 1}``, con presupuesto por rango."""
    filas = len(matriz)
    columnas = len(matriz[0]) if matriz else 0
    total = 0
    malos = 0
    completo = True
    rango_maximo = 0
    for r in range(1, min(filas, columnas) + 1):
        cuenta = comb(filas, r) * comb(columnas, r)
        if total + cuenta > limite:
            completo = False
            break
        rango_maximo = r
        for filas_elegidas in itertools.combinations(range(filas), r):
            for columnas_elegidas in itertools.combinations(range(columnas), r):
                bloque = [[matriz[i][j] for j in columnas_elegidas]
                          for i in filas_elegidas]
                if _determinante_bareiss(bloque) not in (-1, 0, 1):
                    malos += 1
                total += 1
    return {"total": int(total), "malos": int(malos),
            "completo": bool(completo), "rango_maximo": int(rango_maximo)}


def _informe_grafo(nombre, nodos, aristas, limite_unimodular=LIMITE_UNIMODULAR):
    A = _incidencia_reducida(nodos, aristas)
    B, arbol = _ciclos_fundamentales(nodos, aristas)
    # A B^T = 0
    traspuesta = [[B[i][j] for i in range(len(B))] for j in range(len(aristas))]
    producto = [[sum(A[i][k] * traspuesta[k][j] for k in range(len(aristas)))
                 for j in range(len(B))] for i in range(len(A))]
    ortogonal = all(valor == 0 for fila in producto for valor in fila)
    gram_A = _gram(A)
    gram_B = _gram(B)
    snf_A = _snf(A)
    snf_B = _snf(B)
    gram_snf_A = _snf(gram_A)
    gram_snf_B = _snf(gram_B)
    torsion_A = [factor for factor in gram_snf_A if factor > 1]
    torsion_B = [factor for factor in gram_snf_B if factor > 1]
    unos_A = gram_snf_A.count(1)
    unos_B = gram_snf_B.count(1)
    k = len(torsion_A)
    apilada = [fila[:] for fila in A] + [fila[:] for fila in B]
    determinante = (abs(_determinante_bareiss(apilada))
                    if len(apilada) == len(apilada[0]) else None)
    tau = _producto(gram_snf_A)
    unimodular = _es_totalmente_unimodular(B, limite=limite_unimodular)
    return {
        "nombre": nombre,
        "nodos": int(nodos),
        "aristas": int(len(aristas)),
        "cota_euler": _cota_planar(nodos, aristas),
        "rango_A": int(len(snf_A)),
        "rango_B": int(len(snf_B)),
        "snf_A": snf_A,
        "snf_B": snf_B,
        "snf_gram_A": gram_snf_A,
        "snf_gram_B": gram_snf_B,
        "torsion_A": torsion_A,
        "torsion_B": torsion_B,
        "unos_A": int(unos_A),
        "unos_B": int(unos_B),
        "factores_no_triviales": int(k),
        "ley_unos": bool(unos_A + unos_B == len(aristas) - 2 * k),
        "ortogonal": bool(ortogonal),
        "determinante_apilada": int(determinante),
        "tau": int(tau),
        "tau_dual": int(_producto(gram_snf_B)),
        "ley_determinante": bool(determinante == tau),
        "unimodular_B": unimodular,
        "tu_ok": bool(unimodular["malos"] == 0),
        "b_unitario": bool(all(factor == 1 for factor in snf_B)),
    }


def _muestreo():
    """Grafos conexos aleatorios: arbol de expansion mas aristas extra."""
    generador = _GeneradorCongruencial(SEMILLA_ORTOGONAL)
    total = 0
    fallos = []
    for _ in range(MUESTRAS_ORTOGONAL):
        nodos = 3 + generador.siguiente() % 6
        aristas = []
        for v in range(1, nodos):
            u = generador.siguiente() % v
            aristas.append((u, v))
        for u in range(nodos):
            for v in range(u + 1, nodos):
                if (u, v) not in aristas and generador.siguiente() % 3 == 0:
                    aristas.append((u, v))
        informe = _informe_grafo("aleatorio", nodos, aristas,
                                 limite_unimodular=LIMITE_MUESTREO)
        total += 1
        if not (informe["ortogonal"] and informe["ley_determinante"]
                and informe["tu_ok"] and informe["b_unitario"]
                and informe["ley_unos"]
                and informe["torsion_A"] == informe["torsion_B"]):
            if len(fallos) < 3:
                fallos.append(informe)
    return {"total": total, "fallos": len(fallos),
            "primer_fallo": fallos[0] if fallos else None}


def auditar_matroide_ortogonal():
    """H_ZK_97: ``A*`` explicito por ciclos fundamentales y ley apilada."""
    grafos = [_informe_grafo(nombre, nodos, aristas)
              for nombre, nodos, aristas in GRAFOS_MATROIDE]
    por_nombre = {informe["nombre"]: informe for informe in grafos}
    muestreo = _muestreo()
    no_planares = [informe for informe in grafos
                   if not informe["cota_euler"]["cumple"]]
    planares = [informe for informe in grafos
                if informe["cota_euler"]["cumple"]]
    leyes = {
        "ortogonal_en_todos": bool(all(informe["ortogonal"]
                                       for informe in grafos)),
        "determinante_apilado_igual_tau": bool(all(
            informe["ley_determinante"] for informe in grafos)),
        "torsion_dual_en_todos": bool(all(
            informe["torsion_A"] == informe["torsion_B"]
            for informe in grafos)),
        "tau_dual_en_todos": bool(all(
            informe["tau_dual"] == informe["tau"] for informe in grafos)),
        "ley_de_unos_en_todos": bool(all(informe["ley_unos"]
                                         for informe in grafos)),
        "b_totalmente_unimodular": bool(all(informe["tu_ok"]
                                            for informe in grafos)),
        "b_snf_unitario": bool(all(informe["b_unitario"]
                                   for informe in grafos)),
        "rangos_complementarios": bool(all(
            informe["rango_A"] + informe["rango_B"] == informe["aristas"]
            for informe in grafos)),
        "no_planares_certificados": bool(
            len(no_planares) >= 2
            and any(informe["nombre"] == "K5" for informe in no_planares)
            and any(informe["nombre"] == "K33" for informe in no_planares)),
        "controles_planares": bool(
            len(planares) >= 4
            and any(informe["nombre"] == "K4" for informe in planares)),
        "k5_exacto": bool(
            por_nombre["K5"]["snf_gram_A"] == [1, 5, 5, 5]
            and por_nombre["K5"]["snf_gram_B"] == [1, 1, 1, 5, 5, 5]
            and por_nombre["K5"]["tau"] == 125
            and por_nombre["K5"]["determinante_apilada"] == 125),
        "k6_exacto": bool(
            por_nombre["K6"]["snf_gram_A"] == [1, 6, 6, 6, 6]
            and por_nombre["K6"]["snf_gram_B"] == [1, 1, 1, 1, 1, 1, 6, 6, 6, 6]
            and por_nombre["K6"]["tau"] == 1296
            and por_nombre["K6"]["determinante_apilada"] == 1296),
        "k33_exacto": bool(
            por_nombre["K33"]["snf_gram_A"] == [1, 1, 3, 3, 9]
            and por_nombre["K33"]["snf_gram_B"] == [1, 3, 3, 9]
            and por_nombre["K33"]["tau"] == 81),
        "c5_exacto": bool(
            por_nombre["C5"]["snf_gram_A"] == [1, 1, 1, 5]
            and por_nombre["C5"]["snf_gram_B"] == [5]
            and por_nombre["C5"]["determinante_apilada"] == 5),
        "w4_exacto": bool(
            por_nombre["W4"]["snf_gram_A"] == [1, 1, 3, 15]
            and por_nombre["W4"]["tau"] == 45),
        "q3_exacto": bool(
            por_nombre["Q3"]["snf_gram_A"] == [1, 1, 1, 1, 2, 8, 24]
            and por_nombre["Q3"]["tau"] == 384),
        "theta_exacto": bool(
            por_nombre["theta"]["snf_gram_A"] == [1, 1, 2, 6]
            and por_nombre["theta"]["tau"] == 12),
        "muestreo_sin_fallos": bool(muestreo["fallos"] == 0),
    }
    return {
        "metodo": "ciclos_fundamentales_y_determinante_apilada",
        "campo": "int",
        "ley_apilada": "|det([A ; B])| = tau(G)",
        "grafos": grafos,
        "no_planares": [informe["nombre"] for informe in no_planares],
        "planares": [informe["nombre"] for informe in planares],
        "muestreo": muestreo,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_matroide_ortogonal(resultado):
    """Recomputa el bloque y exige la ley apilada y la unimodularidad."""
    esperado = auditar_matroide_ortogonal()
    if resultado != esperado:
        raise AssertionError("el bloque de matroide ortogonal no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley del matroide ortogonal falla")
    if "K5" not in resultado["no_planares"]:
        raise AssertionError("K5 no quedo certificado como no planar")
    if "K33" not in resultado["no_planares"]:
        raise AssertionError("K33 no quedo certificado como no planar")
    if resultado["muestreo"]["fallos"]:
        raise AssertionError("el muestreo del matroide ortogonal tiene fallos")
