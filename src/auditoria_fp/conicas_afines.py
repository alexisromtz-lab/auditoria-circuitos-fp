"""Conicas afines sobre ``F_p``: tabla exacta, unicidad y muro de genero (H_ZK_102).

Un polinomio de grado ``<= 2`` en dos variables

    f(x, y) = a x^2 + b x y + c y^2 + d x + e y + f

se clasifica por el rango de su parte cuadratica ``Q_2`` y el de la matriz
ampliada ``M_3`` (la matriz simetrica ``3 x 3`` de la forma homogeneizada), y
por el caracter cuadratico del discriminante ``Delta = b^2 - 4 a c``. La tabla
completa, valida para todo primo impar, es

    rango Q_2  rango M_3  tipo                         #Z(F_p^2)
    ---------  ---------  ---------------------------  -----------
        0          0      constante nula                      p^2
        0          1      constante no nula                    0
        0          2      recta                                p
        1          1      recta doble                          p
        1          2      par de paralelas escindidas         2p
        1          2      par de paralelas conjugadas          0
        1          3      parabola                             p
        2          2      par de rectas concurrentes        2p - 1
        2          2      cono anisotropo (un punto)           1
        2          3      conica lisa escindida              p - 1
        2          3      conica lisa no escindida           p + 1

En el caso liso la tabla se escribe en una sola linea,

    #Z = p - (Delta / p),

con ``(Delta / p)`` el simbolo de Legendre: ``+1`` da la hiperbola ``p - 1`` y
``-1`` la conica no escindida ``p + 1``.

**Unicidad.** Una sola conica tiene un unico punto racional exactamente en la
fila ``(2, 2, -1)``: parte cuadratica no degenerada, conica degenerada
(``det M_3 = 0``) y discriminante no residuo. Es el cono anisotropo
``x^2 - r y^2 = 0`` con ``r`` no residuo, que solo se anula en el origen. En
formula,

    1 = #Z  <=>  rango Q_2 = 2  y  det M_3 = 0  y  (Delta / p) = -1.

**Dos conicas y el muro que no existe.** Para dos conicas lisas con partes
cuadraticas no proporcionales, tener **un solo** punto racional comun *no*
exige tangencia ni degeneracion: existen pares lisos, no tangentes y sin punto
comun en el infinito con un unico punto afin racional. Por Bezout la
interseccion proyectiva tiene a lo sumo ``4`` puntos; el testigo certifica la
estructura ``1 + 3`` (un punto racional y tres conjugados bajo un ``S_3`` de
Galois). La unicidad es, por tanto, un fenomeno de Galois y no un muro de
genero. El muro de Hasse real aparece en las **cubicas** (genero ``1``): una
cubica lisa tiene ``#Z_afin >= 2`` para todo primo ``p >= 7``, porque

    (p - 1)^2 > 4p   =>   p - 2 sqrt(p) > 1   =>   #Z_afin >= 2,

y la comprobacion es entera, sin raices. En ``p = 5`` el muro esta vacio y
``y^2 = x^3 + 2x`` tiene un unico punto afin.

Todo con ``int`` y ``Fraction`` implicitos en los rangos; sin ``float``, sin
red y sin reloj.
"""

from .aritmetica import inv_mod, rango

#: Primos del censo exhaustivo.
PRIMOS_CENSO = (5, 7)

#: Recuento por clase medido en el censo (clave: ``p``).
CENSO_ESPERADO = {
    5: {
        "constante_nula": 1, "constante": 4, "recta": 120,
        "recta_doble": 120, "paralelas_escindidas": 240,
        "paralelas_conjugadas": 240, "parabola": 2400,
        "par_rectas": 1500, "cono": 1000,
        "lisa_escindida": 6000, "lisa_no_escindida": 4000,
    },
    7: {
        "constante_nula": 1, "constante": 6, "recta": 336,
        "recta_doble": 336, "paralelas_escindidas": 1008,
        "paralelas_conjugadas": 1008, "parabola": 14112,
        "par_rectas": 8232, "cono": 6174,
        "lisa_escindida": 49392, "lisa_no_escindida": 37044,
    },
}

#: Tipos de la tabla con su formula de recuento, en funcion de ``p``.
FORMULAS = {
    "constante_nula": lambda p: p * p,
    "constante": lambda p: 0,
    "recta": lambda p: p,
    "recta_doble": lambda p: p,
    "paralelas_escindidas": lambda p: 2 * p,
    "paralelas_conjugadas": lambda p: 0,
    "parabola": lambda p: p,
    "par_rectas": lambda p: 2 * p - 1,
    "cono": lambda p: 1,
    "lisa_escindida": lambda p: p - 1,
    "lisa_no_escindida": lambda p: p + 1,
}


# ---------------------------------------------------------------------------
# Invariantes exactos
# ---------------------------------------------------------------------------

def caracter(a, p):
    """Caracter cuadratico de Legendre de ``a`` modulo ``p``: ``-1, 0, 1``."""
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def matriz_cuadratica(a, b, c, p):
    return [[2 * a % p, b % p], [b % p, 2 * c % p]]


def matriz_ampliada(a, b, c, d, e, f, p):
    return [[2 * a % p, b % p, d % p],
            [b % p, 2 * c % p, e % p],
            [d % p, e % p, 2 * f % p]]


def determinante_ampliada(a, b, c, d, e, f, p):
    """``det M_3``: cero exactamente cuando la conica es degenerada."""
    return (2 * a * (4 * c * f - e * e)
            - b * (2 * b * f - e * d)
            + d * (b * e - 2 * c * d)) % p


def evaluar(p, a, b, c, d, e, f, x, y):
    return (a * x * x + b * x * y + c * y * y + d * x + e * y + f) % p


def gradiente(p, a, b, c, d, e, f, x, y):
    return ((2 * a * x + b * y + d) % p, (b * x + 2 * c * y + e) % p)


def ceros(p, a, b, c, d, e, f):
    """Todos los puntos racionales de la conica (enumeracion exacta)."""
    return [(x, y) for x in range(p) for y in range(p)
            if evaluar(p, a, b, c, d, e, f, x, y) == 0]


# ---------------------------------------------------------------------------
# Clasificacion
# ---------------------------------------------------------------------------

def _paralelas_escindidas(p, a, b, c, d, e, f):
    """En la rama ``(rango Q_2, rango M_3) = (1, 2)``: ``1`` escindidas, ``-1`` no.

    Se completa el cuadrado: ``f = s L^2 + t L + k`` y el par de rectas
    paralelas es racional si y solo si ``-m / s`` es un cuadrado, con
    ``m = k - t^2 / (4 s)``.
    """
    if a % p:
        inverso = inv_mod(2 * a % p, p)
        pendiente = b * inverso % p          # L = x + pendiente * y
        s, t = a % p, d % p                  # d = t
        if (e - t * pendiente) % p:
            raise AssertionError("rama (1, 2) con parte lineal no paralela")
    else:
        if b % p:
            raise AssertionError("rama (1, 2) con a = 0 y b != 0")
        s, t = c % p, e % p                  # L = y
        if d % p:
            raise AssertionError("rama (1, 2) con parte lineal no paralela")
    m = (f - t * t * inv_mod(4 * s % p, p)) % p
    valor = (-m * inv_mod(s, p)) % p
    if valor == 0:
        return 1                             # recta doble: no llega aqui
    return 1 if caracter(valor, p) == 1 else -1


def _rango2(a, b, c, p):
    """Rango exacto de ``[[2a, b], [b, 2c]]`` por el determinante."""
    if (4 * a * c - b * b) % p:
        return 2
    if (2 * a) % p or b % p or (2 * c) % p:
        return 1
    return 0


def _rango3(a, b, c, d, e, f, p):
    """Rango exacto de ``M_3`` por el determinante y los tres menores ``2 x 2``."""
    if determinante_ampliada(a, b, c, d, e, f, p):
        return 3
    if ((4 * a * c - b * b) % p or (4 * a * f - d * d) % p
            or (4 * c * f - e * e) % p):
        return 2
    if any(v % p for v in (2 * a, b, d, 2 * c, e, 2 * f)):
        return 1
    return 0


def rangos_coinciden(p):
    """Comprueba los rangos rapidos contra ``aritmetica.rango`` (censo completo)."""
    import itertools

    fallos = 0
    for a, b, c, d, e, f in itertools.product(range(p), repeat=6):
        if _rango2(a, b, c, p) != rango(matriz_cuadratica(a, b, c, p), p):
            fallos += 1
        if _rango3(a, b, c, d, e, f, p) != rango(
                matriz_ampliada(a, b, c, d, e, f, p), p):
            fallos += 1
    return {"p": p, "fallos": fallos}


def clasificar(p, a, b, c, d, e, f):
    """Tipo de la conica y numero de ceros que predice la tabla."""
    r2 = _rango2(a, b, c, p)
    r3 = _rango3(a, b, c, d, e, f, p)
    delta = caracter(b * b - 4 * a * c, p)
    if r2 == 0:
        tipo = {0: "constante_nula", 1: "constante", 2: "recta"}[r3]
    elif r2 == 1:
        if r3 == 1:
            tipo = "recta_doble"
        elif r3 == 2:
            tipo = ("paralelas_escindidas"
                    if _paralelas_escindidas(p, a, b, c, d, e, f) == 1
                    else "paralelas_conjugadas")
        else:
            tipo = "parabola"
    else:
        if r3 == 2:
            tipo = "par_rectas" if delta == 1 else "cono"
        else:
            tipo = "lisa_escindida" if delta == 1 else "lisa_no_escindida"
    return tipo, FORMULAS[tipo](p), (r2, r3, delta)


def censo(p, enumerar=True):
    """Censo de todas las conicas de ``F_p[x, y]`` de grado ``<= 2``."""
    import itertools

    cuentas = {tipo: 0 for tipo in FORMULAS}
    discrepancias = []
    total = 0
    for a, b, c, d, e, f in itertools.product(range(p), repeat=6):
        tipo, teorico, _ = clasificar(p, a, b, c, d, e, f)
        if enumerar:
            real = len(ceros(p, a, b, c, d, e, f))
            if real != teorico:
                discrepancias.append((a, b, c, d, e, f, tipo, real, teorico))
        cuentas[tipo] += 1
        total += 1
    return {
        "p": p, "total": total, "cuentas": cuentas,
        "discrepancias": discrepancias[:8], "n_discrepancias": len(discrepancias),
    }


def censo_rebanada(p):
    """Censo de la rebanada ``a = 1``: verificacion independiente para ``p`` grande."""
    import itertools

    cuentas = {tipo: 0 for tipo in FORMULAS}
    discrepancias = 0
    for b, c, d, e, f in itertools.product(range(p), repeat=5):
        tipo, teorico, _ = clasificar(p, 1, b, c, d, e, f)
        if len(ceros(p, 1, b, c, d, e, f)) != teorico:
            discrepancias += 1
        cuentas[tipo] += 1
    return {"p": p, "total": p ** 5, "cuentas": cuentas,
            "n_discrepancias": discrepancias}


def unicos(p, fijo_a=False):
    """Conicas con un unico punto racional y su criterio exacto.

    Con ``fijo_a`` recorre solo la rebanada ``a = 1`` (para primos grandes).
    """
    import itertools

    con_un_punto = 0
    criterio = 0
    fallos = []
    if fijo_a:
        iterador = (itertools.chain((1,), resto)
                    for resto in itertools.product(range(p), repeat=5))
    else:
        iterador = itertools.product(range(p), repeat=6)
    for a, b, c, d, e, f in iterador:
        if len(ceros(p, a, b, c, d, e, f)) != 1:
            continue
        con_un_punto += 1
        r2 = _rango2(a, b, c, p)
        delta = caracter(b * b - 4 * a * c, p)
        det = determinante_ampliada(a, b, c, d, e, f, p)
        if r2 == 2 and det == 0 and delta == -1:
            criterio += 1
        else:
            fallos.append((a, b, c, d, e, f))
    return {"p": p, "con_un_punto": con_un_punto,
            "cumplen_criterio": criterio, "fallos": fallos}


# ---------------------------------------------------------------------------
# Dos conicas
# ---------------------------------------------------------------------------

def _proporcionales(u, v, p):
    a1, b1, c1 = u
    a2, b2, c2 = v
    return ((a1 * b2 - a2 * b1) % p == 0
            and (a1 * c2 - a2 * c1) % p == 0
            and (b1 * c2 - b2 * c1) % p == 0)


def _infinitos(a, b, c, p):
    """Puntos racionales en el infinito de la parte cuadratica, como ``t``.

    ``t`` representa ``[1 : t]``; ``None`` representa ``[0 : 1]``.
    """
    puntos = {t for t in range(p) if (a + b * t + c * t * t) % p == 0}
    if c % p == 0:
        puntos.add(None)                     # [0 : 1]
    return puntos


#: Pares testigo de la estructura ``1 + 3`` (un punto racional, tres conjugados).
#: Ambas conicas son lisas, sus partes cuadraticas no son proporcionales, no son
#: tangentes en el punto comun y no comparten punto racional en el infinito.
TESTIGOS = {
    5: ((1, 0, 0, 1, 1, 0), (1, 0, 1, 0, 0, 2)),
    7: ((1, 0, 0, 1, 1, 0), (1, 0, 1, 0, 0, 1)),
}


def par_testigo(p):
    """Certifica el par testigo: un unico punto afin y ninguna explicacion trivial.

    Devuelve los datos si el par cumple *todas* las condiciones; si alguna falla
    devuelve ``None`` y la ley correspondiente del certificado se cae.
    """
    c1, c2 = TESTIGOS[p]
    if determinante_ampliada(*c1, p) == 0 or determinante_ampliada(*c2, p) == 0:
        return None
    if _proporcionales(c1[0:3], c2[0:3], p):
        return None
    if _infinitos(*c1[0:3], p) & _infinitos(*c2[0:3], p):
        return None
    comunes = [pt for pt in ceros(p, *c1) if evaluar(p, *c2, *pt) == 0]
    if len(comunes) != 1:
        return None
    x, y = comunes[0]
    g1 = gradiente(p, *c1, x, y)
    g2 = gradiente(p, *c2, x, y)
    tangente = (g1[0] * g2[1] - g1[1] * g2[0]) % p == 0
    if tangente:
        return None
    return {"p": p, "conica1": list(c1), "conica2": list(c2),
            "punto": [x, y], "tangente": False, "infinito_comun": False}


# ---------------------------------------------------------------------------
# Muro de genero
# ---------------------------------------------------------------------------

def muro_hasse(p):
    """Cubicas lisas: ``#Z_afin >= 2`` certificado si ``(p - 1)^2 > 4 p``."""
    return {
        "p": p,
        "desigualdad_entera": (p - 1) ** 2 > 4 * p,
        "garantiza_dos_puntos": bool((p - 1) ** 2 > 4 * p),
    }


def cubicas(p):
    """Recuento de puntos afines de las cubicas ``y^2 = x^3 + a x + b`` lisas."""
    import itertools

    minimo = None
    con_uno = 0
    testigo_uno = None
    for a, b in itertools.product(range(p), repeat=2):
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue                             # singular
        n = 0
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            for y in range(p):
                if (y * y - rhs) % p == 0:
                    n += 1
        if minimo is None or n < minimo:
            minimo = n
        if n == 1:
            con_uno += 1
            if testigo_uno is None:
                testigo_uno = [a, b]
    return {"p": p, "minimo_afin": minimo, "con_un_punto": con_uno,
            "testigo_un_punto": testigo_uno}


# ---------------------------------------------------------------------------
# Certificado
# ---------------------------------------------------------------------------

def auditar_conicas_afines():
    """H_ZK_102: tabla de conicas afines, unicidad y muro de genero."""
    censos = {5: censo(5, enumerar=True), 7: censo(7, enumerar=False)}
    rebanada = censo_rebanada(7)
    unicos_5 = unicos(5)
    unicos_7 = unicos(7, fijo_a=True)
    testigos = [par_testigo(p) for p in PRIMOS_CENSO]
    muros = {p: muro_hasse(p) for p in (5, 7, 11, 13)}
    cúbicas = {p: cubicas(p) for p in (5, 7)}

    leyes = {
        "censo_5_sin_discrepancias": bool(censos[5]["n_discrepancias"] == 0),
        "censo_5_cuentas": bool(
            censos[5]["cuentas"] == CENSO_ESPERADO[5]),
        "censo_7_cuentas": bool(
            censos[7]["cuentas"] == CENSO_ESPERADO[7]),
        "rebanada_7_sin_discrepancias": bool(
            rebanada["n_discrepancias"] == 0),
        "lisas_formula": bool(
            all(len(ceros(p, *TESTIGOS[p][1]))
                == p - caracter(TESTIGOS[p][1][1] ** 2
                                - 4 * TESTIGOS[p][1][0] * TESTIGOS[p][1][2], p)
                for p in PRIMOS_CENSO)),
        "unicidad_5": bool(
            unicos_5["con_un_punto"] == unicos_5["cumplen_criterio"]
            and unicos_5["con_un_punto"] == CENSO_ESPERADO[5]["cono"]),
        "unicidad_7_rebanada": bool(
            unicos_7["con_un_punto"] == unicos_7["cumplen_criterio"]
            and unicos_7["con_un_punto"] > 0),
        "cono_7_total": bool(
            censos[7]["cuentas"]["cono"] == CENSO_ESPERADO[7]["cono"]),
        "par_unico_existe": bool(
            all(t is not None and not t["tangente"]
                and not t["infinito_comun"] for t in testigos)),
        "muro_5_vacio": bool(not muros[5]["garantiza_dos_puntos"]),
        "muro_7_lleno": bool(muros[7]["garantiza_dos_puntos"]),
        "muro_11_lleno": bool(muros[11]["garantiza_dos_puntos"]),
        "cubica_5_un_punto": bool(cúbicas[5]["minimo_afin"] == 1),
        "cubica_7_dos_puntos": bool(cúbicas[7]["minimo_afin"] >= 2),
    }
    return {
        "hito": "H_ZK_102",
        "esquema": "auditoria-circuitos-fp/recibo-v220",
        "censo": {str(p): {"total": c["total"], "cuentas": c["cuentas"],
                           "n_discrepancias": c["n_discrepancias"]}
                  for p, c in censos.items()},
        "rebanada_7": rebanada,
        "unicos": {str(p): u for p, u in ((5, unicos_5), (7, unicos_7))},
        "testigos": testigos,
        "muro": {str(p): m for p, m in muros.items()},
        "cubicas": {str(p): c for p, c in cúbicas.items()},
        "leyes": leyes,
        "verificado": all(leyes.values()),
    }


def _comprobar_conicas_afines(resultado):
    """Recomputa el certificado y exige todas las leyes."""
    if resultado != auditar_conicas_afines():
        raise AssertionError("H_ZK_102 no recomputa")
    if not resultado["verificado"]:
        raise AssertionError("H_ZK_102: alguna ley falla")
    if resultado["censo"]["5"]["cuentas"] != CENSO_ESPERADO[5]:
        raise AssertionError("H_ZK_102: la tabla de p = 5 cambia")
    if resultado["censo"]["7"]["cuentas"] != CENSO_ESPERADO[7]:
        raise AssertionError("H_ZK_102: la tabla de p = 7 cambia")
    if resultado["unicos"]["5"]["con_un_punto"] != 1000:
        raise AssertionError("H_ZK_102: cambia la unicidad en p = 5")
    if resultado["unicos"]["7"]["con_un_punto"] != 1029:
        raise AssertionError("H_ZK_102: cambia la unicidad en la rebanada p = 7")
    if resultado["censo"]["7"]["cuentas"]["cono"] != 6174:
        raise AssertionError("H_ZK_102: cambia el recuento de conos en p = 7")
    if resultado["cubicas"]["5"]["testigo_un_punto"] != [2, 0]:
        raise AssertionError("H_ZK_102: cambia el testigo de genero 1")
