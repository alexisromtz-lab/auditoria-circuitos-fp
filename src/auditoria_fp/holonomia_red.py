"""Holonomia de redes de gadgets y la frontera de ``Delta_red`` (H_ZK_96).

``H_ZK_90`` resolvio el ciclo ponderado: una red de ``N`` gadgets de torsion
con relaciones ``alfa_t x_t + beta_t x_{t+1} = 0`` da una matriz que es la
incidencia ponderada de ``C_N``. Al pasar a una red con ramas (``b_1 >= 2``,
es decir, con mas de un ciclo independiente) la matriz deja de ser cuadrada.
El objeto correcto es la matriz de incidencia ponderada ``M`` de ``E`` aristas
y ``V`` vertices con dos pesos no nulos por arista,

    M[e][u] = alfa_e,   M[e][v] = beta_e.

Su torsion entera es el producto de los factores invariantes no nulos de la
forma normal de Smith, y por el teorema de los menores maximales coincide con
el **maximo comun divisor de todos los menores de tamano ``V x V``**. Esta es
la ley que se certifica aqui y que vale para cualquier red conexa conexa con
pesos no nulos.

La tentacion (una version ingenua de la formula ciclica) es leer la torsion
como el ``mcd`` de los *defectos de ciclo fundamental*: fijado un arbol de
expansion ``T``, cada cuerda ``c`` define un ciclo y su defecto es el
determinante del bloque de incidencia de ese ciclo. El bloque demuestra que
este atajo **no** es un teorema:

* el determinante del menor ``V x V`` de ``T union {c}`` factoriza como

      |det M[T union {c}]| = |peso colgante(T, c)| * |defecto del ciclo(T, c)|,

  donde el peso colgante es el producto de los pesos de las aristas del
  arbol que cuelgan del ciclo. La ``Delta_red`` ignora ese factor, de modo que
  puede ser un divisor propio de la torsion;

* en un grafo **unicyclico** (``E = V``) no hay aristas colgantes y la
  identidad si vale: ``Delta_red = torsion``;

* el contraejemplo minimo esta en el ``figura8``: con
  ``alfa = (-1, 3, -1, 1, 2, 3)``, ``beta = (-1, 3, 3, 2, -1, 3)`` la torsion
  es ``12`` mientras que ``Delta_red = 6`` para *todos* los arboles de
  expansion.

Se anade un barrido determinista que mide cuantas redes satisfacen el atajo y
publica el primer contraejemplo. Todo es aritmetica entera exacta; la
``factorizacion del menor`` se comprueba sobre todos los pares ``(T, c)``.
"""

import itertools
from math import comb, gcd

from .r1cs_smith import _smith_rectangular
from .sonoridad_dof import _GeneradorCongruencial
from .tutte import _determinante_bareiss

#: Semilla del barrido determinista; nunca se usa ``random``.
SEMILLA_RED = 20261209

#: Redes muestreadas por grafo del barrido.
MUESTRAS_RED = 120

#: Valores no nulos de los pesos del barrido.
VALORES_RED = (-3, -2, -1, 1, 2, 3)

#: Cota de menores enumerados en la comprobacion de los casos publicados.
LIMITE_MENORES = 200000


def _completo(n):
    return tuple((i, j) for i in range(n) for j in range(i + 1, n))


def _ciclo(n):
    return tuple((i, (i + 1) % n) for i in range(n))


#: Aristas del ``figura8``: dos triangulos que comparten el vertice ``0``.
ARISTAS_FIGURA8 = ((0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0))

#: Aristas del ``theta``: tres caminos de longitud dos entre ``0`` y ``1``.
ARISTAS_THETA = ((0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1))

#: Aristas de la rueda ``W_4``: buje ``0`` y aro ``1..4``.
ARISTAS_W4 = ((1, 2), (2, 3), (3, 4), (4, 1),
              (0, 1), (0, 2), (0, 3), (0, 4))

#: ``(nombre, nodos, aristas, alfa, beta)`` del corpus publicado.
CASOS_RED = (
    ("figura8", 5, ARISTAS_FIGURA8,
     (2, -1, 3, -2, 1, 2), (1, 2, -1, 3, -2, 1)),
    ("theta", 5, ARISTAS_THETA,
     (2, -1, 3, -2, 1, 2), (1, 2, -1, 3, -2, 1)),
    ("K4", 4, _completo(4),
     (2, -1, 3, -2, 1, 2), (1, 2, -1, 3, 2, 1)),
    ("C3", 3, _ciclo(3), (2, 3, 2), (1, 1, 1)),
    ("C4", 4, _ciclo(4), (2, 3, 2, 3), (1, 1, 1, 1)),
    ("C5", 5, _ciclo(5), (2, 3, 5, 7, 11), (1, 1, 1, 1, 1)),
)

#: Contraejemplo minimo: torsion ``12`` frente a ``Delta_red = 6``.
CONTRA_RED = ("figura8", 5, ARISTAS_FIGURA8,
              (-1, 3, -1, 1, 2, 3), (-1, 3, 3, 2, -1, 3))


def _matriz_gadget(nodos, aristas, alfa, beta):
    """Matriz ``E x V`` con los dos pesos de cada arista."""
    if len(alfa) != len(aristas) or len(beta) != len(aristas):
        raise AssertionError("cada arista necesita dos pesos")
    matriz = [[0] * nodos for _ in aristas]
    for j, (u, v) in enumerate(aristas):
        matriz[j][u] = alfa[j]
        matriz[j][v] = beta[j]
    return matriz


def _snf(matriz):
    if not matriz:
        return []
    return [int(factor) for factor in _smith_rectangular(matriz)[0]]


def _producto(factores):
    producto = 1
    for factor in factores:
        producto *= factor
    return producto


def _torsion(nodos, aristas, alfa, beta):
    return _producto(_snf(_matriz_gadget(nodos, aristas, alfa, beta)))


def _menores_maximos(nodos, aristas, alfa, beta, limite=LIMITE_MENORES):
    """``mcd`` de los menores ``V x V`` (y recuento de los no nulos)."""
    if comb(len(aristas), nodos) > limite:
        return {"mcd": None, "no_nulos": 0, "total": 0, "completo": False}
    matriz = _matriz_gadget(nodos, aristas, alfa, beta)
    mcd = 0
    no_nulos = 0
    total = 0
    for combinacion in itertools.combinations(range(len(aristas)), nodos):
        total += 1
        determinante = _determinante_bareiss(
            [matriz[j][:] for j in combinacion])
        if determinante:
            no_nulos += 1
            mcd = gcd(mcd, determinante)
    return {"mcd": int(mcd), "no_nulos": int(no_nulos), "total": int(total),
            "completo": True}


def _arboles(nodos, aristas):
    """Todos los arboles de expansion, deterministas y ordenados."""
    salida = []
    for combinacion in itertools.combinations(range(len(aristas)), nodos - 1):
        padre = list(range(nodos))

        def raiz(x):
            while padre[x] != x:
                padre[x] = padre[padre[x]]
                x = padre[x]
            return x

        valido = True
        for j in combinacion:
            u, v = aristas[j]
            a, b = raiz(u), raiz(v)
            if a == b:
                valido = False
                break
            padre[a] = b
        if valido and len({raiz(x) for x in range(nodos)}) == 1:
            salida.append(combinacion)
    return salida


def _camino(aristas, arbol, u, v):
    """Camino ``u -> v`` en el arbol, como lista de ``(padre, hijo, arista)``."""
    adyacencia = {}
    for j in arbol:
        a, b = aristas[j]
        adyacencia.setdefault(a, []).append((b, j))
        adyacencia.setdefault(b, []).append((a, j))
    previo = {u: (None, None)}
    cola = [u]
    while cola:
        actual = cola.pop(0)
        if actual == v:
            break
        for vecino, j in sorted(adyacencia.get(actual, ())):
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


def _ciclo_fundamental(aristas, arbol, cuerda):
    """Vertices y aristas del ciclo que cierra la cuerda."""
    u, v = aristas[cuerda]
    vertices = {u, v}
    conjunto = {cuerda}
    for padre, hijo, j in _camino(aristas, arbol, u, v):
        vertices.add(padre)
        vertices.add(hijo)
        conjunto.add(j)
    return sorted(vertices), sorted(conjunto)


def _defecto(nodos, aristas, alfa, beta, arbol, cuerda):
    """Determinante del bloque de incidencia del ciclo fundamental."""
    vertices, conjunto = _ciclo_fundamental(aristas, arbol, cuerda)
    indice = {vertice: k for k, vertice in enumerate(vertices)}
    bloque = [[0] * len(vertices) for _ in conjunto]
    for fila, j in enumerate(conjunto):
        u, v = aristas[j]
        bloque[fila][indice[u]] = alfa[j]
        bloque[fila][indice[v]] = beta[j]
    return _determinante_bareiss(bloque)


def _peso_colgante(aristas, alfa, beta, arbol, cuerda):
    """Producto de los pesos del arbol que cuelgan del ciclo."""
    vertices, conjunto = _ciclo_fundamental(aristas, arbol, cuerda)
    en_ciclo = set(vertices)
    adyacencia = {}
    for j in arbol:
        a, b = aristas[j]
        adyacencia.setdefault(a, []).append((b, j))
        adyacencia.setdefault(b, []).append((a, j))
    visitados = set(en_ciclo)
    cola = sorted(en_ciclo)
    peso = 1
    while cola:
        actual = cola.pop(0)
        for hijo, j in sorted(adyacencia.get(actual, ())):
            if hijo in visitados:
                continue
            visitados.add(hijo)
            cola.append(hijo)
            u, v = aristas[j]
            if hijo == v:
                peso *= beta[j]
            elif hijo == u:
                peso *= alfa[j]
            else:  # pragma: no cover - imposible en un arbol
                raise AssertionError("orientacion de arista invalida")
    return peso


def _delta_red(nodos, aristas, alfa, beta, arbol):
    """``mcd`` de los defectos de ciclo fundamental de un arbol fijo."""
    mcd = 0
    for cuerda in range(len(aristas)):
        if cuerda in arbol:
            continue
        mcd = gcd(mcd, _defecto(nodos, aristas, alfa, beta, arbol, cuerda))
    return mcd


def _informe(nombre, nodos, aristas, alfa, beta):
    matriz = _matriz_gadget(nodos, aristas, alfa, beta)
    factores = _snf(matriz)
    torsion = _producto(factores)
    menores = _menores_maximos(nodos, aristas, alfa, beta)
    arboles = _arboles(nodos, aristas)
    distintos = sorted({_delta_red(nodos, aristas, alfa, beta, arbol)
                        for arbol in arboles})
    factoriza = True
    pares = 0
    for arbol in arboles:
        for cuerda in range(len(aristas)):
            if cuerda in arbol:
                continue
            filas = sorted(set(arbol) | {cuerda})
            determinante = _determinante_bareiss([matriz[j][:] for j in filas])
            esperado = (_peso_colgante(aristas, alfa, beta, arbol, cuerda)
                        * _defecto(nodos, aristas, alfa, beta, arbol, cuerda))
            pares += 1
            if determinante != esperado and determinante != -esperado:
                factoriza = False
    return {
        "nombre": nombre,
        "nodos": int(nodos),
        "aristas": int(len(aristas)),
        "alfa": [int(x) for x in alfa],
        "beta": [int(x) for x in beta],
        "snf": factores,
        "torsion": int(torsion),
        "no_triviales": [factor for factor in factores if factor > 1],
        "menores_maximos": menores,
        "arboles": int(len(arboles)),
        "delta_red": int(distintos[0]) if distintos else 0,
        "delta_red_distintos": [int(x) for x in distintos],
        "delta_red_igual_torsion": bool(distintos == [torsion]),
        "factorizacion": bool(factoriza),
        "pares_factorizacion": int(pares),
    }


def _barrido():
    """Mide cuanto falla el atajo ``Delta_red = torsion``."""
    generador = _GeneradorCongruencial(SEMILLA_RED)
    grafos = (
        ("figura8", 5, ARISTAS_FIGURA8),
        ("theta", 5, ARISTAS_THETA),
        ("K4", 4, _completo(4)),
        ("W4", 5, ARISTAS_W4),
    )
    total = 0
    coinciden = 0
    dependientes = 0
    fallos = []
    for nombre, nodos, aristas in grafos:
        arboles = _arboles(nodos, aristas)
        for _ in range(MUESTRAS_RED):
            alfa = tuple(generador.eleccion(VALORES_RED) for _ in aristas)
            beta = tuple(generador.eleccion(VALORES_RED) for _ in aristas)
            torsion = _torsion(nodos, aristas, alfa, beta)
            distintos = sorted({_delta_red(nodos, aristas, alfa, beta, arbol)
                                for arbol in arboles})
            total += 1
            if len(distintos) > 1:
                dependientes += 1
            if distintos == [torsion]:
                coinciden += 1
            elif len(fallos) < 3:
                fallos.append({"grafo": nombre,
                               "alfa": [int(x) for x in alfa],
                               "beta": [int(x) for x in beta],
                               "torsion": int(torsion),
                               "delta_red": [int(x) for x in distintos]})
    return {"total": total, "coinciden": coinciden,
            "fallos": total - coinciden,
            "dependientes_del_arbol": dependientes,
            "primer_fallo": fallos[0] if fallos else None}


def auditar_holonomia_red():
    """H_ZK_96: torsion de redes de gadgets y frontera de ``Delta_red``."""
    casos = [_informe(*caso) for caso in CASOS_RED]
    por_nombre = {informe["nombre"]: informe for informe in casos}
    contra = _informe(*CONTRA_RED)
    barrido = _barrido()
    unicyclicos = [informe for informe in casos
                   if informe["aristas"] == informe["nodos"]]
    leyes = {
        "torsion_igual_mcd_menores": bool(all(
            informe["menores_maximos"]["completo"]
            and informe["menores_maximos"]["mcd"] == informe["torsion"]
            for informe in casos)),
        "factorizacion_del_menor": bool(all(
            informe["factorizacion"] for informe in casos)),
        "factorizacion_en_contraejemplo": bool(contra["factorizacion"]),
        "unicyclicos_sin_colgante": bool(
            len(unicyclicos) >= 3
            and all(informe["delta_red_igual_torsion"]
                    for informe in unicyclicos)),
        "contraejemplo_explicito": bool(
            contra["torsion"] == 12
            and contra["delta_red"] == 6
            and not contra["delta_red_igual_torsion"]),
        "contraejemplo_independiente_del_arbol": bool(
            len(contra["delta_red_distintos"]) == 1),
        "barrido_tiene_fallas": bool(barrido["fallos"] > 0),
        "barrido_publica_contraejemplo": bool(barrido["primer_fallo"] is not None),
        "figura8_canonico": bool(por_nombre["figura8"]["torsion"] == 2),
        "theta_canonico": bool(por_nombre["theta"]["torsion"] == 18),
        "c4_canonico": bool(por_nombre["C4"]["torsion"] == 35),
    }
    return {
        "metodo": "snf_incidencia_ponderada_y_menores_maximales",
        "campo": "int",
        "ley_menores": "torsion = mcd de los menores V x V",
        "ley_factorizacion": "|det M[T+c]| = |peso colgante| * |defecto|",
        "casos": casos,
        "contraejemplo": contra,
        "barrido": barrido,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_holonomia_red(resultado):
    """Recomputa el bloque y exige la frontera exacta del atajo."""
    esperado = auditar_holonomia_red()
    if resultado != esperado:
        raise AssertionError("el bloque de holonomia de red no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de holonomia de red falla")
    contra = resultado["contraejemplo"]
    if contra["torsion"] != 12 or contra["delta_red"] != 6:
        raise AssertionError("el contraejemplo de Delta_red no es el esperado")
    if resultado["barrido"]["fallos"] == 0:
        raise AssertionError("el barrido no exhibe la frontera de Delta_red")
