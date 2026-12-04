"""Aritmetica modular exacta sobre F_p.

Todas las operaciones usan `int`; no se usa `float` ni division real.
"""


def mod(a, p):
    return a % p


def es_primo(n):
    """Primalidad por division trial exacta, sin float ni aleatoriedad."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def inv_mod(a, p):
    """Inverso modular por Euclides extendido. Eleva si no existe."""
    a %= p
    if a == 0:
        raise ValueError("cero no invertible")
    r0, r1 = p, a
    s0, s1 = 0, 1
    while r1:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if r0 != 1:
        raise ValueError("no invertible")
    return s0 % p


def rref(matriz, p):
    """Forma escalonada reducida por filas sobre F_p.

    Devuelve `(rref, pivotes)`. No usa division real: multiplica por el
    inverso modular.
    """
    A = [[x % p for x in fila] for fila in matriz]
    m = len(A)
    n = len(A[0]) if m else 0
    pivotes = []
    fila = 0
    for col in range(n):
        piv = None
        for i in range(fila, m):
            if A[i][col]:
                piv = i
                break
        if piv is None:
            continue
        A[fila], A[piv] = A[piv], A[fila]
        inv = inv_mod(A[fila][col], p)
        A[fila] = [(x * inv) % p for x in A[fila]]
        for i in range(m):
            if i != fila and A[i][col]:
                factor = A[i][col]
                A[i] = [(x - factor * y) % p
                        for x, y in zip(A[i], A[fila])]
        pivotes.append(col)
        fila += 1
        if fila == m:
            break
    return A, pivotes


def rango(matriz, p):
    if not matriz:
        return 0
    return len(rref(matriz, p)[1])


def resolver(A, b, p):
    """Resuelve A x = b sobre F_p.

    Devuelve `(x_particular, base_nucleo, pivotes)` o `None` si el sistema
    es incompatible. La solucion particular fija las variables libres a cero.
    """
    m = len(A)
    n = len(A[0]) if m else 0
    if len(b) != m:
        raise ValueError("dimensiones incompatibles")
    M = [[x % p for x in fila] + [b[i] % p]
         for i, fila in enumerate(A)]
    R, pivotes = rref(M, p)
    if n in pivotes:
        return None
    x = [0] * n
    for i, col in enumerate(pivotes):
        x[col] = R[i][n]
    libres = [j for j in range(n) if j not in pivotes]
    base = []
    for j in libres:
        v = [0] * n
        v[j] = 1
        for i, col in enumerate(pivotes):
            v[col] = (-R[i][j]) % p
        base.append(v)
    return x, base, pivotes


def producto_punto(a, b, p):
    return sum(x * y for x, y in zip(a, b)) % p


def suma(a, b, p):
    return [(x + y) % p for x, y in zip(a, b)]


def resta(a, b, p):
    return [(x - y) % p for x, y in zip(a, b)]


def escala(a, c, p):
    return [(x * c) % p for x in a]
