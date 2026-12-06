"""H_ZK_37: Symanzik-Kirchhoff, dualidad de Whitney y resonancia de Schur.

Se estudia el polinomio de bosques de un grafo ponderado

    T_G(g) = sum_{A arbol abarcador} prod_{e in A} g_e,

que es el determinante de cualquier menor principal del laplaciano ``L``.
El teorema de **Symanzik-Kirchhoff** factoriza la eliminacion de los nodos
interiores ``I`` frente a los de borde ``B``:

    T_G(g) = det(L_II) * T_{G_red}(g_eff),

donde ``g_eff`` es el complemento de Schur

    S = L_BB - L_BI L_II^{-1} L_IB

interpretado como el laplaciano reducido de la red contraida. Sobre ``K_4``
con conductancias unidad, ``T_G = 16``, ``det(L_II) = det [[3,-1],[-1,3]]
= 8`` y ``g_eff = 2``: ``8 * 2 = 16``. La identidad se comprueba sobre ``Q``
y sobre ``F_p`` con el primo real de BN254.

La **dualidad plana de Whitney** relaciona un grafo plano ``G`` y su dual
``G*`` construido con un sistema de rotacion (dardos y permutacion de
caras):

    T_{G*}(r) = (prod_e r_e) T_G(g),   r_e = 1/g_e.

Se comprueba en ``K_4 ~ K_4*`` y en el par no autodual prisma triangular
``Y_3`` frente a ``K_5`` menos una arista, que aparece como el dual de la
rotacion del prisma. El criterio de regularidad

    dim(ker B cap im B^T) = n - rango(L) - 1

se anula exactamente cuando ``T_G(1) = tau(G)`` no es divisible por ``p``.
Para ``K_4``, ``tau = 16``: ``p = 2`` es resonante y el primo de BN254 es
regular.

La **resonancia de Schur** compara dos regimenes del bloque interior:

* primo regular: ``det(L_II)`` invertible, certificado de Bezout
  ``det(L_II) * lambda_inv = 1``, fibra de dimension 0 y multiplicidad 1
  (etale);
* primo resonante ``p | det(L_II)``: no existe inverso, la fibra interior
  tiene dimension ``>= 1`` y admite corrientes internas fantasma ``k`` con
  ``L_II k = 0`` y ``L_BI k = 0``: la corriente no cambia la potencia en
  los puertos, pero el estado interno deja de ser unico.

Todo es ``int`` y ``Fraction`` exactos: cero ``float``, cero red, cero
reloj. Las fracciones se serializan como pares ``[numerador, denominador]``.
"""

from fractions import Fraction
from itertools import combinations

from .aritmetica import inv_mod
from .energia_red import PRIMO_BN254

# ---------------------------------------------------------------------------
# Grafos planos y sistemas de rotacion.
# ---------------------------------------------------------------------------

# K4: tetraedro con vertices 0,1,2,3. La lista de cada vertice es el orden
# ciclico de sus vecinos en la esfera.
ARISTAS_K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
ROTACION_K4 = [[1, 2, 3], [0, 3, 2], [0, 1, 3], [0, 2, 1]]

# Prisma triangular Y3: dos triangulos 0-1-2 y 3-4-5 unidos por las aristas
# 0-3, 1-4 y 2-5. La rotacion dibuja el triangulo exterior y el interior.
ARISTAS_PRISMA = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4),
                  (2, 5), (3, 4), (3, 5), (4, 5)]
ROTACION_PRISMA = [[1, 3, 2], [2, 4, 0], [0, 5, 1],
                   [0, 4, 5], [5, 3, 1], [3, 4, 2]]

# Particion del K4 para la factorizacion de Symanzik-Kirchhoff.
BORDE_K4 = [0, 1]
INTERIOR_K4 = [2, 3]

PESOS_K4 = (Fraction(1), Fraction(1), Fraction(1),
            Fraction(1), Fraction(1), Fraction(1))
PESOS_K4_GENERALES = (Fraction(1), Fraction(2), Fraction(3),
                      Fraction(4), Fraction(5), Fraction(6))
PESOS_PRISMA = tuple(Fraction(i) for i in range(1, 10))

T_K4 = 16
DET_LL_K4 = 8
G_EFECTIVA_K4 = 2


def _fraccion(valor):
    """Serializa una ``Fraction`` como ``[numerador, denominador]``."""
    valor = Fraction(valor)
    return [valor.numerator, valor.denominator]


def _matriz_fracciones(matriz):
    return [[_fraccion(valor) for valor in fila] for fila in matriz]


def _entero_fraccion(valor, p):
    """Inmersion exacta de una fraccion en ``F_p``."""
    valor = Fraction(valor)
    return (valor.numerator % p) * inv_mod(valor.denominator % p, p) % p


def _det_fracciones(matriz):
    """Determinante exacto por eliminacion gaussiana sobre ``Q``."""
    A = [[Fraction(x) for x in fila] for fila in matriz]
    n = len(A)
    determinante = Fraction(1)
    for columna in range(n):
        pivote = None
        for fila in range(columna, n):
            if A[fila][columna] != 0:
                pivote = fila
                break
        if pivote is None:
            return Fraction(0)
        if pivote != columna:
            A[columna], A[pivote] = A[pivote], A[columna]
            determinante = -determinante
        valor = A[columna][columna]
        determinante *= valor
        for fila in range(columna + 1, n):
            factor = A[fila][columna] / valor
            if factor:
                for k in range(columna, n):
                    A[fila][k] -= factor * A[columna][k]
    return determinante


def _inversa_fracciones(matriz):
    """Inversa exacta de una matriz cuadrada sobre ``Q``."""
    n = len(matriz)
    A = [[Fraction(x) for x in fila]
         + [Fraction(1 if i == j else 0) for j in range(n)]
         for i, fila in enumerate(matriz)]
    for columna in range(n):
        pivote = None
        for fila in range(columna, n):
            if A[fila][columna] != 0:
                pivote = fila
                break
        if pivote is None:
            raise ZeroDivisionError("matriz singular")
        A[columna], A[pivote] = A[pivote], A[columna]
        valor = A[columna][columna]
        A[columna] = [x / valor for x in A[columna]]
        for fila in range(n):
            if fila == columna:
                continue
            factor = A[fila][columna]
            if factor:
                A[fila] = [a - factor * b
                           for a, b in zip(A[fila], A[columna])]
    return [fila[n:] for fila in A]


def _rango_mod(matriz, p):
    """Rango de una matriz sobre ``F_p``."""
    A = [[x % p for x in fila] for fila in matriz]
    filas = len(A)
    columnas = len(A[0]) if A else 0
    rango = 0
    for columna in range(columnas):
        pivote = None
        for fila in range(rango, filas):
            if A[fila][columna] % p:
                pivote = fila
                break
        if pivote is None:
            continue
        A[rango], A[pivote] = A[pivote], A[rango]
        inverso = inv_mod(A[rango][columna] % p, p)
        A[rango] = [(x * inverso) % p for x in A[rango]]
        for fila in range(filas):
            if fila != rango and A[fila][columna] % p:
                factor = A[fila][columna] % p
                A[fila] = [(A[fila][k] - factor * A[rango][k]) % p
                           for k in range(columnas)]
        rango += 1
        if rango == filas:
            break
    return rango


def _det_mod(matriz, p):
    """Determinante de una matriz sobre ``F_p``."""
    A = [[x % p for x in fila] for fila in matriz]
    n = len(A)
    determinante = 1
    for columna in range(n):
        pivote = None
        for fila in range(columna, n):
            if A[fila][columna] % p:
                pivote = fila
                break
        if pivote is None:
            return 0
        if pivote != columna:
            A[columna], A[pivote] = A[pivote], A[columna]
            determinante = (-determinante) % p
        valor = A[columna][columna] % p
        determinante = determinante * valor % p
        inverso = inv_mod(valor, p)
        for fila in range(columna + 1, n):
            factor = A[fila][columna] % p * inverso % p
            if factor:
                for k in range(columna, n):
                    A[fila][k] = (A[fila][k] - factor * A[columna][k]) % p
    return determinante


def _laplaciano(nodos, aristas, pesos):
    """Laplaciano ponderado exacto."""
    L = [[Fraction(0) for _ in range(nodos)] for _ in range(nodos)]
    for (u, v), peso in zip(aristas, pesos):
        peso = Fraction(peso)
        L[u][u] += peso
        L[v][v] += peso
        L[u][v] -= peso
        L[v][u] -= peso
    return L


def _laplaciano_mod(nodos, aristas, pesos, p):
    L = [[0 for _ in range(nodos)] for _ in range(nodos)]
    for (u, v), peso in zip(aristas, pesos):
        peso = _entero_fraccion(peso, p)
        L[u][u] = (L[u][u] + peso) % p
        L[v][v] = (L[v][v] + peso) % p
        L[u][v] = (L[u][v] - peso) % p
        L[v][u] = (L[v][u] - peso) % p
    return L


# ---------------------------------------------------------------------------
# Dardos, caras y dual plano.
# ---------------------------------------------------------------------------

def _dardos(aristas):
    """Asigna ``2e`` a ``u -> v`` y ``2e+1`` a ``v -> u``."""
    dardo = {}
    origen = []
    destino = []
    for indice, (u, v) in enumerate(aristas):
        dardo[(u, v)] = 2 * indice
        dardo[(v, u)] = 2 * indice + 1
        origen.append(u)
        origen.append(v)
        destino.append(v)
        destino.append(u)
    alpha = [d ^ 1 for d in range(2 * len(aristas))]
    return dardo, origen, destino, alpha


def _sigma_desde_rotacion(nodos, aristas, rotacion):
    """Permutacion ``sigma`` que gira los dardos en cada vertice."""
    dardo, _, _, _ = _dardos(aristas)
    sigma = [None] * (2 * len(aristas))
    for vertice in range(nodos):
        orden = list(rotacion[vertice])
        if len(set(orden)) != len(orden):
            raise ValueError("rotacion con vecinos repetidos")
        dardos_vertice = []
        for vecino in orden:
            if (vertice, vecino) not in dardo:
                raise ValueError("la rotacion usa una arista inexistente")
            dardos_vertice.append(dardo[(vertice, vecino)])
        if len(dardos_vertice) != len(orden):
            raise ValueError("rotacion invalida")
        for k, d in enumerate(dardos_vertice):
            sigma[d] = dardos_vertice[(k + 1) % len(dardos_vertice)]
    if any(s is None for s in sigma):
        raise ValueError("rotacion incompleta")
    return sigma


def _caras(sigma, alpha):
    """Caras como ciclos de ``phi = sigma . alpha``."""
    phi = [sigma[alpha[d]] for d in range(len(sigma))]
    visitado = [False] * len(sigma)
    ciclos = []
    for d in range(len(sigma)):
        if visitado[d]:
            continue
        ciclo = []
        actual = d
        while not visitado[actual]:
            visitado[actual] = True
            ciclo.append(actual)
            actual = phi[actual]
        ciclos.append(ciclo)
    orden = sorted(range(len(ciclos)), key=lambda i: min(ciclos[i]))
    remapeo = {viejo: nuevo for nuevo, viejo in enumerate(orden)}
    caras = [ciclos[viejo] for viejo in orden]
    cara_de = [0] * len(sigma)
    for indice, ciclo in enumerate(caras):
        for d in ciclo:
            cara_de[d] = indice
    return caras, cara_de, phi, remapeo


def _descriptor(nombre, nodos, aristas, rotacion):
    sigma = _sigma_desde_rotacion(nodos, aristas, rotacion)
    return {
        "nombre": nombre,
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "rotacion": [list(fila) for fila in rotacion],
        "sigma": sigma,
    }


def _dual(descriptor):
    """Construye el grafo dual a partir del sistema de rotacion."""
    nodos = descriptor["nodos"]
    aristas = [tuple(a) for a in descriptor["aristas"]]
    sigma = list(descriptor["sigma"])
    _, _, _, alpha = _dardos(aristas)
    caras, cara_de, phi, _ = _caras(sigma, alpha)
    dual_aristas = [(cara_de[2 * e], cara_de[2 * e + 1])
                    for e in range(len(aristas))]
    dual_rotacion = []
    for ciclo in caras:
        dual_rotacion.append([cara_de[alpha[d]] for d in ciclo])
    dual_nodos = len(caras)
    dual_sigma = phi
    return {
        "nombre": descriptor["nombre"] + "*",
        "nodos": dual_nodos,
        "aristas": [list(arista) for arista in dual_aristas],
        "rotacion": dual_rotacion,
        "sigma": dual_sigma,
    }


def _grados(nodos, aristas):
    grados = [0] * nodos
    for u, v in aristas:
        grados[u] += 1
        grados[v] += 1
    return grados


def _es_simple(nodos, aristas):
    vistos = set()
    for u, v in aristas:
        if u == v:
            return False
        clave = (min(u, v), max(u, v))
        if clave in vistos:
            return False
        vistos.add(clave)
    return True


def _tiene_triangulo(aristas):
    adyacencia = {}
    for u, v in aristas:
        adyacencia.setdefault(u, set()).add(v)
        adyacencia.setdefault(v, set()).add(u)
    for u in adyacencia:
        vecinos = sorted(adyacencia[u])
        for i, a in enumerate(vecinos):
            for b in vecinos[i + 1:]:
                if b in adyacencia.get(a, set()):
                    return True
    return False


# ---------------------------------------------------------------------------
# Arboles abarcadores y evaluacion del polinomio.
# ---------------------------------------------------------------------------

def _arboles_abarcadores(nodos, aristas):
    """Lista determinista de arboles abarcadores (subconjuntos de aristas)."""
    resultado = []
    for subconjunto in combinations(range(len(aristas)), nodos - 1):
        padre = list(range(nodos))

        def raiz(x):
            while padre[x] != x:
                padre[x] = padre[padre[x]]
                x = padre[x]
            return x

        valido = True
        for indice in subconjunto:
            u, v = aristas[indice]
            ru, rv = raiz(u), raiz(v)
            if ru == rv:
                valido = False
                break
            padre[ru] = rv
        if valido and len({raiz(i) for i in range(nodos)}) == 1:
            resultado.append(list(subconjunto))
    return resultado


def _evaluar_arboles(nodos, aristas, pesos, arboles=None):
    if arboles is None:
        arboles = _arboles_abarcadores(nodos, aristas)
    total = Fraction(0)
    for subconjunto in arboles:
        producto = Fraction(1)
        for indice in subconjunto:
            producto *= Fraction(pesos[indice])
        total += producto
    return total


def _evaluar_arboles_mod(nodos, aristas, pesos, p, arboles=None):
    if arboles is None:
        arboles = _arboles_abarcadores(nodos, aristas)
    total = 0
    for subconjunto in arboles:
        producto = 1
        for indice in subconjunto:
            producto = producto * _entero_fraccion(pesos[indice], p) % p
        total = (total + producto) % p
    return total


# ---------------------------------------------------------------------------
# Symanzik-Kirchhoff sobre K4.
# ---------------------------------------------------------------------------

def _bloques(L, borde, interior):
    L_BB = [[L[i][j] for j in borde] for i in borde]
    L_BI = [[L[i][j] for j in interior] for i in borde]
    L_II = [[L[i][j] for j in interior] for i in interior]
    L_IB = [[L[i][j] for j in borde] for i in interior]
    return L_BB, L_BI, L_II, L_IB


def _producto(A, B):
    filas = len(A)
    columnas = len(B[0]) if B else 0
    interno = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(interno))
             for j in range(columnas)] for i in range(filas)]


def _restar_matrices(A, B):
    return [[a - b for a, b in zip(fila_a, fila_b)]
            for fila_a, fila_b in zip(A, B)]


def _factorizacion(pesos, p):
    """Factoriza ``T_G = det(L_II) * g_eff`` sobre ``Q`` y ``F_p``."""
    L = _laplaciano(4, ARISTAS_K4, pesos)
    L_BB, L_BI, L_II, L_IB = _bloques(L, BORDE_K4, INTERIOR_K4)
    det_ll = _det_fracciones(L_II)
    inversa = _inversa_fracciones(L_II)
    S = _restar_matrices(L_BB, _producto(_producto(L_BI, inversa), L_IB))
    g_efectiva = S[0][0]
    arboles = _arboles_abarcadores(4, ARISTAS_K4)
    T = _evaluar_arboles(4, ARISTAS_K4, pesos, arboles)

    L_mod = _laplaciano_mod(4, ARISTAS_K4, pesos, p)
    L_II_mod = [[L_mod[i][j] for j in INTERIOR_K4] for i in INTERIOR_K4]
    det_mod = _det_mod(L_II_mod, p)
    g_mod = _entero_fraccion(g_efectiva, p)
    T_mod = _evaluar_arboles_mod(4, ARISTAS_K4, pesos, p, arboles)
    return {
        "laplaciano": _matriz_fracciones(L),
        "L_II": _matriz_fracciones(L_II),
        "det_L_II": _fraccion(det_ll),
        "schur": _matriz_fracciones(S),
        "g_efectiva": _fraccion(g_efectiva),
        "T_G": _fraccion(T),
        "T_G_reducido": _fraccion(g_efectiva),
        "identidad": det_ll * g_efectiva == T,
        "numero_arboles": len(arboles),
        "arboles": arboles,
        "modulo_p": {
            "p": p,
            "det_L_II": det_mod,
            "g_efectiva": g_mod,
            "T_G": T_mod,
            "producto": det_mod * g_mod % p,
            "identidad": det_mod * g_mod % p == T_mod,
        },
    }


# ---------------------------------------------------------------------------
# Dualidad de Whitney y criterio de regularidad.
# ---------------------------------------------------------------------------

def _dualidad(nombre, nodos, aristas, rotacion, pesos, p):
    G = _descriptor(nombre, nodos, aristas, rotacion)
    G_estrella = _dual(G)
    aristas_dual = [tuple(a) for a in G_estrella["aristas"]]
    pesos_inversos = [Fraction(1) / Fraction(w) for w in pesos]
    T_G = _evaluar_arboles(nodos, aristas, pesos)
    T_dual = _evaluar_arboles(G_estrella["nodos"], aristas_dual,
                              pesos_inversos)
    producto = Fraction(1)
    for w in pesos:
        producto *= Fraction(1) / Fraction(w)
    identidad = T_dual == producto * T_G

    T_G_mod = _evaluar_arboles_mod(nodos, aristas, pesos, p)
    inversos_mod = [inv_mod(int(Fraction(w)), p) for w in pesos]
    T_dual_mod = _evaluar_arboles_mod(G_estrella["nodos"], aristas_dual,
                                      inversos_mod, p)
    producto_mod = 1
    for inverso in inversos_mod:
        producto_mod = producto_mod * inverso % p
    identidad_mod = T_dual_mod == producto_mod * T_G_mod % p

    return {
        "G": G,
        "G_estrella": G_estrella,
        "pesos": [_fraccion(w) for w in pesos],
        "inversos": [_fraccion(1 / Fraction(w)) for w in pesos],
        "T_G": _fraccion(T_G),
        "T_dual": _fraccion(T_dual),
        "producto_inversos": _fraccion(producto),
        "identidad": identidad,
        "identidad_mod_p": identidad_mod,
        "T_G_mod_p": T_G_mod,
        "T_dual_mod_p": T_dual_mod,
        "producto_inversos_mod_p": producto_mod,
        "dual_simple": _es_simple(G_estrella["nodos"], aristas_dual),
        "dual_nodos": G_estrella["nodos"],
        "dual_aristas": len(aristas_dual),
        "dual_grados": sorted(_grados(G_estrella["nodos"], aristas_dual)),
        "dual_tiene_triangulo": _tiene_triangulo(aristas_dual),
    }


def _criterio_regular(pesos, p):
    """``dim(ker B cap im B^T)`` frente a ``tau mod p``."""
    L = _laplaciano_mod(4, ARISTAS_K4, pesos, p)
    rango = _rango_mod(L, p)
    dimension = 4 - rango - 1
    tau = _evaluar_arboles_mod(4, ARISTAS_K4, pesos, p)
    return {
        "p": p,
        "rango_laplaciano": rango,
        "dimension_interseccion": dimension,
        "tau_mod_p": tau,
        "regular": tau % p != 0,
        "criterio": (dimension == 0) == (tau % p != 0),
    }


def _resonancia_schur(p, pesos):
    """Certificado de Bezout o corriente fantasma segun ``p | det L_II``."""
    L = _laplaciano_mod(4, ARISTAS_K4, pesos, p)
    L_BI = [[L[i][j] for j in INTERIOR_K4] for i in BORDE_K4]
    L_II = [[L[i][j] for j in INTERIOR_K4] for i in INTERIOR_K4]
    determinante = _det_mod(L_II, p)
    rango = _rango_mod(L_II, p)
    nulidad = 2 - rango
    invertible = determinante % p != 0
    lambda_inv = inv_mod(determinante, p) if invertible else None
    certificado = bool(invertible and determinante * lambda_inv % p == 1)
    fantasma = None
    imagen = None
    if not invertible:
        # Primer vector no nulo del nucleo de L_II por eliminacion exacta.
        for candidato in ([1, 0], [0, 1], [1, 1]):
            k = list(candidato)
            if all(sum(L_II[i][j] * k[j] for j in range(2)) % p == 0
                   for i in range(2)):
                fantasma = k
                break
        if fantasma is not None:
            imagen = [sum(L_BI[i][j] * fantasma[j] for j in range(2)) % p
                      for i in range(2)]
    return {
        "p": p,
        "L_II_mod_p": L_II,
        "det_mod_p": determinante,
        "rango": rango,
        "nulidad": nulidad,
        "invertible": invertible,
        "lambda_inv": lambda_inv,
        "certificado_bezout": certificado,
        "dimension_fibra": 0 if invertible else nulidad,
        "multiplicidad": 1 if invertible else None,
        "etale": invertible,
        "testigo_fantasma": fantasma,
        "imagen_puertos": imagen,
        "fantasma_invisible": (imagen is not None
                               and all(x == 0 for x in imagen)),
    }


# ---------------------------------------------------------------------------
# Resultado H_ZK_37.
# ---------------------------------------------------------------------------

def auditar_simanzik_whitney():
    """Ejecuta las tres partes de H_ZK_37 y devuelve el resultado exacto."""
    p = PRIMO_BN254

    factorizacion = _factorizacion(PESOS_K4, p)
    factorizacion_general = _factorizacion(PESOS_K4_GENERALES, p)

    K4 = _descriptor("K4", 4, ARISTAS_K4, ROTACION_K4)
    dualidad_k4 = _dualidad("K4", 4, ARISTAS_K4, ROTACION_K4,
                            PESOS_K4_GENERALES, p)
    dualidad_prisma = _dualidad("Y3", 6, ARISTAS_PRISMA, ROTACION_PRISMA,
                                PESOS_PRISMA, p)

    # El dual del prisma es K5 menos una arista; el dual de ese dual es un
    # grafo cubico con triangulos, necesariamente el prisma.
    doble_dual = _dual(_dual(_descriptor("Y3", 6, ARISTAS_PRISMA,
                                         ROTACION_PRISMA)))
    doble_dual_info = {
        "nodos": doble_dual["nodos"],
        "aristas": len(doble_dual["aristas"]),
        "grados": sorted(_grados(doble_dual["nodos"],
                                 [tuple(a) for a in doble_dual["aristas"]])),
        "tiene_triangulo": _tiene_triangulo(
            [tuple(a) for a in doble_dual["aristas"]]),
        "simple": _es_simple(doble_dual["nodos"],
                             [tuple(a) for a in doble_dual["aristas"]]),
        "es_prisma": (doble_dual["nodos"] == 6
                      and len(doble_dual["aristas"]) == 9
                      and sorted(_grados(
                          doble_dual["nodos"],
                          [tuple(a) for a in doble_dual["aristas"]]))
                      == [3, 3, 3, 3, 3, 3]
                      and _tiene_triangulo(
                          [tuple(a) for a in doble_dual["aristas"]])),
    }

    regular_bn254 = _criterio_regular(PESOS_K4, p)
    regular_dos = _criterio_regular(PESOS_K4, 2)

    schur_bn254 = _resonancia_schur(p, PESOS_K4)
    schur_dos = _resonancia_schur(2, PESOS_K4)

    resultado = {
        "metodo": "simanzik_kirchhoff_whitney_schur",
        "p": p,
        "grafo_k4": K4,
        "arboles_k4": {
            "numero": factorizacion["numero_arboles"],
            "lista": factorizacion["arboles"],
            "tau": _fraccion(Fraction(T_K4)),
        },
        "factorizacion": factorizacion,
        "factorizacion_general": factorizacion_general,
        "dualidad_k4": dualidad_k4,
        "dualidad_prisma": dualidad_prisma,
        "doble_dual_prisma": doble_dual_info,
        "regularidad": {
            "bn254": regular_bn254,
            "p_dos": regular_dos,
        },
        "schur": {
            "bn254": schur_bn254,
            "p_dos": schur_dos,
        },
        "verificado": True,
    }
    _comprobar_invariantes(resultado)
    return resultado


def _comprobar_invariantes(resultado):
    """Aborta si alguna identidad aritmetica deja de cumplirse."""
    factorizacion = resultado["factorizacion"]
    if factorizacion["T_G"] != _fraccion(Fraction(T_K4)):
        raise AssertionError("T(K4) != 16")
    if factorizacion["det_L_II"] != _fraccion(Fraction(DET_LL_K4)):
        raise AssertionError("det(L_II) != 8")
    if factorizacion["g_efectiva"] != _fraccion(Fraction(G_EFECTIVA_K4)):
        raise AssertionError("g_eff != 2")
    if not factorizacion["identidad"]:
        raise AssertionError("Symanzik-Kirchhoff no factoriza sobre Q")
    if not factorizacion["modulo_p"]["identidad"]:
        raise AssertionError("Symanzik-Kirchhoff no factoriza en F_p")
    general = resultado["factorizacion_general"]
    if not general["identidad"]:
        raise AssertionError("la factorizacion general no cierra sobre Q")
    if not general["modulo_p"]["identidad"]:
        raise AssertionError("la factorizacion general no cierra en F_p")
    if not resultado["dualidad_k4"]["identidad"]:
        raise AssertionError("K4 no es autodual sobre Q")
    if not resultado["dualidad_k4"]["identidad_mod_p"]:
        raise AssertionError("K4 no es autodual en F_p")
    if not resultado["dualidad_prisma"]["identidad"]:
        raise AssertionError("la dualidad prisma/K5-e falla sobre Q")
    if not resultado["dualidad_prisma"]["identidad_mod_p"]:
        raise AssertionError("la dualidad prisma/K5-e falla en F_p")
    if resultado["dualidad_k4"]["dual_nodos"] != 4:
        raise AssertionError("K4* no tiene 4 caras")
    if resultado["dualidad_k4"]["dual_aristas"] != 6:
        raise AssertionError("K4* no tiene 6 aristas")
    if resultado["dualidad_prisma"]["dual_nodos"] != 5:
        raise AssertionError("Y3* no tiene 5 caras")
    if resultado["dualidad_prisma"]["dual_aristas"] != 9:
        raise AssertionError("Y3* no tiene 9 aristas")
    if resultado["dualidad_prisma"]["dual_grados"] != [3, 3, 4, 4, 4]:
        raise AssertionError("Y3* no tiene el espectro de K5-e")
    if not resultado["doble_dual_prisma"]["es_prisma"]:
        raise AssertionError("el doble dual del prisma no es el prisma")
    regularidad = resultado["regularidad"]
    if not regularidad["bn254"]["regular"]:
        raise AssertionError("BN254 no es un primo regular para K4")
    if regularidad["bn254"]["dimension_interseccion"] != 0:
        raise AssertionError("K4 no tiene interseccion nula en BN254")
    if regularidad["p_dos"]["regular"]:
        raise AssertionError("p = 2 deberia ser resonante para K4")
    if regularidad["p_dos"]["dimension_interseccion"] <= 0:
        raise AssertionError("p = 2 deberia abrir la interseccion")
    schur = resultado["schur"]
    if not schur["bn254"]["certificado_bezout"]:
        raise AssertionError("falta el certificado de Bezout en BN254")
    if schur["bn254"]["dimension_fibra"] != 0:
        raise AssertionError("la fibra regular no es cero-dimensional")
    if schur["bn254"]["multiplicidad"] != 1:
        raise AssertionError("la fibra regular no es simple")
    if schur["p_dos"]["invertible"]:
        raise AssertionError("p = 2 no deberia invertir det(L_II)")
    if schur["p_dos"]["nulidad"] != 1:
        raise AssertionError("la resonancia p = 2 no tiene nulidad 1")
    if not schur["p_dos"]["fantasma_invisible"]:
        raise AssertionError("la corriente fantasma no es invisible")
