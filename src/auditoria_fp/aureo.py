"""El modulo de frecuencias ``Z[phi]^2`` y la escision por ``(5/p)`` (H_ZK_100).

``H_ZK_98`` demostro que el orden 5 no cabe en ``Z^2`` y que su coseno vive en
``Z[phi]``. Este bloque cierra la otra mitad de la historia: un cristal con
frecuencias en ``Z[phi]`` no es periodico, y la razon es un rango, no una
intuicion geometrica.

**El anillo.** ``phi = (1 + sqrt 5)/2`` cumple ``phi^2 = phi + 1``. En la base
``(1, phi)`` un elemento es un par ``(a, b)`` que representa ``a + b phi``, con

    (a, b)(c, d) = (ac + bd, ad + bc + bd).

La multiplicacion por ``phi`` es la matriz ``F = [[1, 1], [1, 0]]``: su
determinante es ``-1`` (la norma de ``phi``), de modo que ``phi`` es una unidad
de ``Z[phi]``. La sustitucion de Fibonacci ``1 -> 12``, ``2 -> 1`` tiene
exactamente esa matriz de incidencia.

**El modulo de frecuencias.** Un cristal periodico del plano tiene un modulo de
frecuencias de **rango 2**: dos periodos independientes. ``Z[phi]`` tiene rango
2 sobre ``Z``, luego ``Z[phi]^2`` tiene rango **4**. El bloque certifica que es
un grupo abeliano libre de rango 4: la multiplicacion por ``phi`` en la base
``((1,0), (phi,0), (0,1), (0,phi))`` es una matriz ``4 x 4`` de determinante 1
cuya forma normal de Smith es ``(1,1,1,1)``. Como ``4 != 2``, ningun cristal
con ese modulo de frecuencias es periodico: el cuasicristal de Penrose existe
porque su modulo de frecuencias es mas grande, no porque su simetria sea
"aproximada".

**La matriz de frecuencia.** Con ``N = F^2``,

    N = [[2, 1], [1, 1]],   det N = 1,   tr N = 3,
    polinomio caracteristico  x^2 - 3x + 1 = (x - phi^2)(x - phi^-2).

Los dos autovalores son elementos **exactos** de ``Z[phi]``:
``phi^2 = (1, 1)`` y ``phi^-2 = 2 - phi = (2, -1)``. Se certifica sin
``float``: su suma es ``3`` y su producto es ``1``, y los autovectores
``(phi, 1)`` y ``(1, -phi)`` satisfacen ``N v = lambda v`` en ``Z[phi]^2``.
El autovalor dominante ``phi^2`` es el factor de crecimiento de la
sustitucion.

**La no periodicidad, en una linea.** ``det(N - I) = det [[1,1],[1,0]] = -1``.
Como ``N - I`` es unimodular, no hay ningun vector no nulo fijo: la sustitucion
no tiene punto periodico. Lo mismo vale para ``F``.

**La escision por ``(5/p)``.** El discriminante de ``x^2 - 3x + 1`` es ``5``.
Modulo un primo ``p != 5``:

* si ``(5/p) = 1`` (es decir ``p = +-1 mod 5``), el polinomio escinde y
  ``N^(p-1) = I``;
* si ``(5/p) = -1`` (``p = +-2 mod 5``), queda inerte y ``N^(p+1) = I``.

La segunda igualdad es el argumento de Frobenius: los autovalores viven en
``F_{p^2}`` y su producto (la norma) es ``det N = 1``, luego ``lambda^(p+1) = 1``.
Se verifica con potencias exactas de matrices modulo ``p`` y con el criterio de
Euler ``5^((p-1)/2) mod p``; cero ``float``, cero red.

Todo es aritmetica entera exacta: cero ``float``, cero red, cero azar.
"""

from .r1cs_smith import _smith_rectangular

#: Matriz de la sustitucion de Fibonacci ``1 -> 12``, ``2 -> 1``.
MATRIZ_FIBONACCI = ((1, 1), (1, 0))

#: ``N = F^2``: multiplicacion por ``phi^2``.
MATRIZ_FRECUENCIA = ((2, 1), (1, 1))

#: Primos de la escision (se excluye el 5, donde el polinomio tiene raiz doble).
PRIMOS_ESCISION = (3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                   53, 59, 61, 67, 71, 73, 79, 83, 89, 97)

#: Tope de la identidad de Cassini.
TOPE_CASSINI = 20


# ---------------------------------------------------------------------------
# Aritmetica de ``Z[phi]``: pares ``(a, b)`` que representan ``a + b phi``.
# ---------------------------------------------------------------------------

def _suma(izquierda, derecha):
    return (izquierda[0] + derecha[0], izquierda[1] + derecha[1])


def _producto(izquierda, derecha):
    a, b = izquierda
    c, d = derecha
    return (a * c + b * d, a * d + b * c + b * d)


def _norma(valor):
    """Norma de ``a + b phi``: ``a^2 + a b - b^2``."""
    a, b = valor
    return a * a + a * b - b * b


#: ``phi`` en la base ``(1, phi)``.
PHI = (0, 1)

#: ``phi^2 = phi + 1``.
PHI_CUADRADO = (1, 1)

#: ``phi^-2 = 2 - phi`` (la otra raiz de ``x^2 - 3x + 1``).
PHI_INVERSO_CUADRADO = (2, -1)


# ---------------------------------------------------------------------------
# Matrices enteras.
# ---------------------------------------------------------------------------

def _identidad(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def _matmul(izquierda, derecha):
    filas = len(izquierda)
    comun = len(derecha)
    columnas = len(derecha[0])
    return [[sum(izquierda[i][k] * derecha[k][j] for k in range(comun))
             for j in range(columnas)] for i in range(filas)]


def _determinante(matriz):
    """Determinante exacto por eliminacion de Bareiss."""
    n = len(matriz)
    A = [list(map(int, fila)) for fila in matriz]
    signo = 1
    anterior = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            cambio = None
            for i in range(k + 1, n):
                if A[i][k]:
                    cambio = i
                    break
            if cambio is None:
                return 0
            A[k], A[cambio] = A[cambio], A[k]
            signo = -signo
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k]
                           - A[i][k] * A[k][j]) // anterior
        anterior = A[k][k]
    return signo * A[n - 1][n - 1]


def _potencia_mod(matriz, exponente, p):
    """``matriz^exponente`` modulo ``p`` por cuadrados sucesivos."""
    resultado = _identidad(len(matriz))
    base = [[entrada % p for entrada in fila] for fila in matriz]
    while exponente:
        if exponente & 1:
            resultado = [[entrada % p for entrada in fila]
                         for fila in _matmul(resultado, base)]
        base = [[entrada % p for entrada in fila]
                for fila in _matmul(base, base)]
        exponente >>= 1
    return resultado


def _orden_mod(matriz, p, tope):
    """Menor exponente positivo con ``matriz^e = I`` modulo ``p``."""
    identidad = _identidad(len(matriz))
    potencia = _identidad(len(matriz))
    for exponente in range(1, tope + 1):
        potencia = [[entrada % p for entrada in fila]
                    for fila in _matmul(potencia, matriz)]
        if potencia == identidad:
            return exponente
    return 0


def _simbolo_cinco(p):
    """Simbolo de Legendre ``(5/p)`` por el criterio de Euler."""
    if p == 5:
        return 0
    valor = pow(5, (p - 1) // 2, p)
    if valor == 1:
        return 1
    if valor == p - 1:
        return -1
    raise AssertionError("el criterio de Euler no da +-1")


# ---------------------------------------------------------------------------
# Certificados del bloque.
# ---------------------------------------------------------------------------

def _autovalores():
    """Verifica ``phi^2`` y ``phi^-2`` como autovalores exactos de ``N``."""
    traza = _suma(PHI_CUADRADO, PHI_INVERSO_CUADRADO)
    determinante = _producto(PHI_CUADRADO, PHI_INVERSO_CUADRADO)
    # Autovector (phi, 1): N (phi, 1) = phi^2 (phi, 1).
    imagen_dominante = (_suma(_producto((2, 0), PHI), (1, 0)),
                        _suma(PHI, (1, 0)))
    esperado_dominante = (_producto(PHI_CUADRADO, PHI),
                          _producto(PHI_CUADRADO, (1, 0)))
    # Autovector (1, -phi): N (1, -phi) = phi^-2 (1, -phi).
    negado = (0, -1)
    imagen_inverso = (_suma((2, 0), negado), _suma((1, 0), negado))
    esperado_inverso = (_producto(PHI_INVERSO_CUADRADO, (1, 0)),
                        _producto(PHI_INVERSO_CUADRADO, negado))
    return {
        "traza": list(traza),
        "determinante": list(determinante),
        "dominante": list(PHI_CUADRADO),
        "inverso": list(PHI_INVERSO_CUADRADO),
        "vector_dominante": [[list(x) for x in imagen_dominante],
                             [list(x) for x in esperado_dominante]],
        "vector_inverso": [[list(x) for x in imagen_inverso],
                           [list(x) for x in esperado_inverso]],
        "dominante_exacto": bool(imagen_dominante == esperado_dominante),
        "inverso_exacto": bool(imagen_inverso == esperado_inverso),
        "suma_es_traza": bool(traza == (3, 0)),
        "producto_es_det": bool(determinante == (1, 0)),
    }


def _rango_del_modulo():
    """``Z[phi]^2`` como ``Z``-modulo: matriz de ``phi`` en la base de rango 4."""
    # Base ((1,0), (phi,0), (0,1), (0,phi)).
    # phi (1,0) = (phi,0); phi (phi,0) = (1,0) + (phi,0);
    # phi (0,1) = (0,phi); phi (0,phi) = (0,1) + (0,phi).
    matriz = [[0, 1, 0, 0],
              [1, 1, 0, 0],
              [0, 0, 0, 1],
              [0, 0, 1, 1]]
    factores, _u, _v = _smith_rectangular(matriz)
    return {
        "dimension": 4,
        "matriz": matriz,
        "determinante": _determinante(matriz),
        "factores": [int(f) for f in factores],
        "unos": sum(1 for f in factores if f == 1),
        "rango": sum(1 for f in factores if f != 0),
        "periodico": False,
    }


def _cassini():
    """Identidad de Cassini ``F_n F_{n+2} - F_{n+1}^2 = (-1)^{n+1}``."""
    fib = [0, 1]
    for _ in range(TOPE_CASSINI + 2):
        fib.append(fib[-1] + fib[-2])
    filas = []
    for n in range(0, TOPE_CASSINI + 1):
        residuo = fib[n] * fib[n + 2] - fib[n + 1] * fib[n + 1]
        filas.append({"n": int(n), "residuo": int(residuo),
                      "esperado": int((-1) ** (n + 1)),
                      "cumple": bool(residuo == (-1) ** (n + 1))})
    # F^n = [[F_{n+1}, F_n], [F_n, F_{n-1}]] para n >= 1.
    potencias = True
    potencia = _identidad(2)
    for n in range(1, TOPE_CASSINI + 1):
        potencia = _matmul(potencia, [list(fila) for fila in MATRIZ_FIBONACCI])
        esperado = [[fib[n + 1], fib[n]], [fib[n], fib[n - 1]]]
        if potencia != esperado:
            potencias = False
    return {"filas": filas, "potencias": bool(potencias),
            "cassini": bool(all(fila["cumple"] for fila in filas))}


def _escision():
    """``N^(p-1) = I`` si ``(5/p) = 1``; ``N^(p+1) = I`` si ``(5/p) = -1``."""
    filas = []
    for p in PRIMOS_ESCISION:
        simbolo = _simbolo_cinco(p)
        exponente = p - 1 if simbolo == 1 else p + 1
        identidad = _potencia_mod(MATRIZ_FRECUENCIA, exponente, p)
        orden = _orden_mod(MATRIZ_FRECUENCIA, p, exponente)
        filas.append({
            "p": int(p),
            "simbolo": int(simbolo),
            "exponente": int(exponente),
            "uno": bool(identidad == _identidad(2)),
            "orden": int(orden),
            "divide": bool(orden and exponente % orden == 0),
            "residuo_mod_5": int(p % 5),
            "signo_mod_5": int(1 if p % 5 in (1, 4) else -1),
        })
    return {
        "filas": filas,
        "todos_uno": bool(all(fila["uno"] for fila in filas)),
        "todos_dividen": bool(all(fila["divide"] for fila in filas)),
        "simbolo_es_signo": bool(
            all(fila["simbolo"] == fila["signo_mod_5"] for fila in filas)),
    }


def auditar_aureo():
    """H_ZK_100: ``Z[phi]^2`` de rango 4, no periodico, escindido por ``5``."""
    autovalores = _autovalores()
    modulo = _rango_del_modulo()
    cassini = _cassini()
    escision = _escision()

    # Identidades basicas de phi.
    phi_cuadrado = _producto(PHI, PHI)
    phi_menos_uno = (-1, 1)
    cuadrado_del_coseno = _producto(phi_menos_uno, phi_menos_uno)
    anula_coseno = _suma(_suma(cuadrado_del_coseno, phi_menos_uno), (-1, 0))

    # Matrices de sustitucion y sus determinantes.
    det_f = _determinante([list(fila) for fila in MATRIZ_FIBONACCI])
    det_n = _determinante([list(fila) for fila in MATRIZ_FRECUENCIA])
    n_menos_i = [[MATRIZ_FRECUENCIA[i][j] - (1 if i == j else 0)
                  for j in range(2)] for i in range(2)]
    f_menos_i = [[MATRIZ_FIBONACCI[i][j] - (1 if i == j else 0)
                  for j in range(2)] for i in range(2)]

    leyes = {
        "phi_cumple_su_polinomio": bool(phi_cuadrado == PHI_CUADRADO),
        "norma_de_phi": bool(_norma(PHI) == -1),
        "coseno_en_z_phi": bool(anula_coseno == (0, 0)),
        "det_f_menos_uno": bool(det_f == -1),
        "det_n_mas_uno": bool(det_n == 1),
        "autovalores_exactos": bool(
            autovalores["dominante_exacto"] and autovalores["inverso_exacto"]
            and autovalores["suma_es_traza"]
            and autovalores["producto_es_det"]),
        "modulo_de_rango_4": bool(
            modulo["determinante"] == 1 and modulo["unos"] == 4
            and modulo["rango"] == 4),
        "no_periodico": bool(
            modulo["rango"] != 2
            and _determinante(n_menos_i) != 0
            and _determinante(f_menos_i) != 0),
        "cassini": bool(cassini["cassini"] and cassini["potencias"]),
        "escision_por_cinco": bool(
            escision["todos_uno"] and escision["todos_dividen"]
            and escision["simbolo_es_signo"]),
    }
    return {
        "metodo": "z_phi_y_criterio_de_euler",
        "campo": "int",
        "matriz_fibonacci": [list(fila) for fila in MATRIZ_FIBONACCI],
        "matriz_frecuencia": [list(fila) for fila in MATRIZ_FRECUENCIA],
        "det_fibonacci": int(det_f),
        "det_frecuencia": int(det_n),
        "det_n_menos_i": int(_determinante(n_menos_i)),
        "det_f_menos_i": int(_determinante(f_menos_i)),
        "phi": list(PHI),
        "phi_cuadrado": list(phi_cuadrado),
        "phi_menos_uno": list(phi_menos_uno),
        "coseno_anula": list(anula_coseno),
        "autovalores": autovalores,
        "modulo": modulo,
        "cassini": cassini,
        "escision": escision,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_aureo(resultado):
    """Recomputa el bloque y exige rango 4, no periodico y escision."""
    esperado = auditar_aureo()
    if resultado != esperado:
        raise AssertionError("el bloque aureo no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley del bloque aureo falla")
    if resultado["modulo"]["rango"] != 4:
        raise AssertionError("Z[phi]^2 no tiene rango 4")
    if resultado["det_n_menos_i"] == 0:
        raise AssertionError("N - I no es invertible: habria periodicidad")
    if resultado["autovalores"]["traza"] != [3, 0]:
        raise AssertionError("los autovalores no suman 3")
    if resultado["det_frecuencia"] != 1:
        raise AssertionError("det N no es 1")
