"""Hensel multivariado exacto sobre Z/p^e Z.

Un sistema es una lista de polinomios enteros. Cada polinomio es un
diccionario ``{monomio: coeficiente entero}``. No se usa ``float``.
"""

from .aritmetica import inv_mod


def evaluar_polinomio(f, valores, modulo):
    acc = 0
    for monomio, coef in f.items():
        termino = coef
        for valor, exponente in zip(valores, monomio):
            if exponente:
                termino *= pow(valor, exponente, modulo)
        acc = (acc + termino) % modulo
    return acc


def evaluar_sistema(F, valores, modulo):
    return [evaluar_polinomio(f, valores, modulo) for f in F]


def derivada_parcial(f, variable):
    g = {}
    for monomio, coef in f.items():
        exponente = monomio[variable]
        if exponente:
            nuevo = list(monomio)
            nuevo[variable] -= 1
            nuevo = tuple(nuevo)
            g[nuevo] = g.get(nuevo, 0) + coef * exponente
    return {m: c for m, c in g.items() if c}


def jacobiano_sistema(F, valores, p):
    n = len(valores)
    return [[evaluar_polinomio(derivada_parcial(f, j), valores, p)
             for j in range(n)] for f in F]


def determinante_mod(M, p):
    n = len(M)
    A = [[x % p for x in fila] for fila in M]
    det = 1
    for col in range(n):
        pivote = None
        for i in range(col, n):
            if A[i][col]:
                pivote = i
                break
        if pivote is None:
            return 0
        if pivote != col:
            A[col], A[pivote] = A[pivote], A[col]
            det = (-det) % p
        det = (det * A[col][col]) % p
        inverso = inv_mod(A[col][col], p)
        A[col] = [(x * inverso) % p for x in A[col]]
        for i in range(col + 1, n):
            if A[i][col]:
                factor = A[i][col]
                A[i] = [(x - factor * y) % p
                        for x, y in zip(A[i], A[col])]
    return det


def resolver_cuadrado(A, b, p):
    n = len(A)
    if len(b) != n:
        raise ValueError("dimensiones incompatibles")
    M = [[A[i][j] % p for j in range(n)] + [b[i] % p] for i in range(n)]
    for col in range(n):
        pivote = None
        for i in range(col, n):
            if M[i][col]:
                pivote = i
                break
        if pivote is None:
            return None
        M[col], M[pivote] = M[pivote], M[col]
        inverso = inv_mod(M[col][col], p)
        M[col] = [(x * inverso) % p for x in M[col]]
        for i in range(n):
            if i != col and M[i][col]:
                factor = M[i][col]
                M[i] = [(x - factor * y) % p
                        for x, y in zip(M[i], M[col])]
    return [M[i][n] for i in range(n)]


def levantar_sistema(F, p, e, base):
    """Levanta una solucion simple de modulo p a modulo p**e."""
    if e < 1:
        raise ValueError("e debe ser positivo")
    n = len(base)
    J0 = jacobiano_sistema(F, base, p)
    if determinante_mod(J0, p) == 0:
        raise ValueError("jacobiano singular modulo p")
    w = [x % p for x in base]
    for r in range(1, e):
        modulo = p ** r
        siguiente = p ** (r + 1)
        # Se evalua modulo p**(r+1): el residuo es divisible por p**r si la
        # base es solucion modulo p**r, y el cociente da la correccion.
        Fw = evaluar_sistema(F, w, siguiente)
        if any(valor % modulo for valor in Fw):
            raise ValueError("la base no es solucion modulo p**r")
        cocientes = [(Fw[i] // modulo) % p for i in range(n)]
        J = jacobiano_sistema(F, w, p)
        delta = resolver_cuadrado(J, [(-c) % p for c in cocientes], p)
        if delta is None:
            raise ValueError("el jacobiano dejo de ser invertible")
        w = [(w[i] + delta[i] * modulo) % siguiente for i in range(n)]
    return w


def certificado_hensel_mv(F, p, e, base):
    """Certificado de levantamiento unico o de singularidad del jacobiano."""
    J0 = jacobiano_sistema(F, base, p)
    det = determinante_mod(J0, p)
    modulo = p ** e
    if det:
        levantamiento = levantar_sistema(F, p, e, base)
        verificado = (all(valor % modulo == 0
                          for valor in evaluar_sistema(F, levantamiento, modulo))
                      and all(levantamiento[i] % p == base[i] % p
                              for i in range(len(base))))
        return {
            "tipo": "unico",
            "p": p,
            "e": e,
            "modulo": modulo,
            "base": list(base),
            "jacobiano_mod_p": J0,
            "det_mod_p": det,
            "levantamiento": levantamiento,
            "verificado": verificado,
            "unico": True,
        }
    return {
        "tipo": "singular",
        "p": p,
        "e": e,
        "modulo": modulo,
        "base": list(base),
        "jacobiano_mod_p": J0,
        "det_mod_p": 0,
        "singular": True,
    }


def testigos_fantasma_cuspide(p, e):
    """Cuenta los testigos de ``x^2 = 0, y - x = 0`` modulo ``p**e``.

    La solucion sobre ``F_p`` es unica, ``(0, 0)``, pero el jacobiano es
    singular. Para ``e = 2`` hay exactamente ``p`` levantamientos
    ``(p*t, p*t)``. El conteo se hace por la parametrizacion exacta y se
    comprueba que cada testigo anula las dos ecuaciones.
    """
    if e != 2:
        raise ValueError("el conteo exacto implementado cubre e = 2")
    modulo = p * p
    testigos = []
    for t in range(p):
        x = (p * t) % modulo
        y = x
        if (x * x) % modulo == 0:
            testigos.append([x, y])
    raices_mod_p = [x for x in range(p) if (x * x) % p == 0]
    valido = (all((x * x) % modulo == 0 and y == x for x, y in testigos)
              and len(testigos) == p)
    return {
        "p": p,
        "e": e,
        "modulo": modulo,
        "solucion_unica_mod_p": [[x, x] for x in raices_mod_p],
        "testigos": testigos,
        "cantidad": len(testigos),
        "ejemplos": testigos[:2] + testigos[-1:],
        "verificado": valido,
    }
