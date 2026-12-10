"""Anchura afin de Chevalley-Warning y puente de Legendre (H_ZK_101).

La anchura de Chevalley-Warning clasica cuenta ecuaciones con ``m_2``
cuadraticas y ``m_1`` lineales frente a ``n`` incognitas privadas. Aqui se
usan dos refinamientos exactos:

* **rango lineal**: las filas lineales redundantes no restringen, de modo que
  la anchura honesta es

      delta = 2 m_2 + rango(M_lin) - n_priv,

  con ``rango(M_lin)`` el rango exacto sobre ``F_p`` del bloque lineal
  residual (tras eliminar publicos y filas constantes);

* **exponente**: si ``delta < 0``, Ax-Katz sobre el sistema reducido da

      p^{ceil(-delta / 2)}  divide a  N,

  donde ``N`` es el numero exacto de testigos privados. El exponente es
  estrictamente mas fuerte que el ``p | N`` clasico: ``delta = -3`` ya exige
  ``p^2``.

Las dos leyes se certifican por censo exhaustivo (15 625 circuitos sobre
``F_5``, cero violaciones) y el caracter estricto se exhibe con un circuito
en el que la anchura ingenua ``2 m_2 + m_1 - n_priv`` vale ``0`` y la afinada
``-1``: hay certificado donde la cuenta clasica no lo da.

El segundo bloque es el **puente de Legendre**. Para el retículo aureo
``Z[phi]`` la forma norma es ``x^2 - 5 y^2``:

    (5/p) = -1  <=>  x^2 = 5 y^2 tiene 1 sola solucion  <=>  phi no esta en F_p
                <=>  N^{(p+1)/2} = -I,

y simetricamente con ``(5/p) = 1``, ``2p - 1`` soluciones, ``phi`` en ``F_p``
y ``N^{p-1} = I``. La version fuerte ``N^{(p+1)/2} = -I`` no es un adorno:
descarta divisores propios de ``p + 1``, que era el hueco de la version
debida ``N^{p+1} = I``.

Todo con ``int`` y sin ``float``, sin red y sin reloj.
"""

from .aritmetica import rango
from .aureo import MATRIZ_FRECUENCIA, _potencia_mod, _simbolo_cinco

#: Primos del puente, los mismos 23 de la escision aurea.
PRIMOS_PUENTE = (3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
                 61, 67, 71, 73, 79, 83, 89, 97)

#: Biblioteca de cinco filas ``(A, B, C)`` del censo de anchura.
BIBLIOTECA = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
              (1, 1, 1, 1))

#: Circuito del colapso: una cuadratica y dos lineales dependientes con n_priv = 4.
#: La cuenta clasica ``2 m_2 + m_1 - n_priv`` da ``0``; el rango del bloque
#: lineal es ``1``, asi que la afinada da ``-1`` y ya certifica ``p | N``.
COLAPSO = (
    ([0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 0]),
    ([1, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0]),
    ([1, 0, 0, 0, 0], [0, 0, 0, 2, 0], [0, 0, 0, 0, 0]),
)

#: Primos de produccion ZK y su nombre de backend.
PRIMOS_ZK = (
    ("BN254", 21888242871839275222246405745257275088548364400416034343698204186575808495617),
    ("BLS12-381", 52435875175126190479447740508185965837690552500527637822603658699938581184513),
    ("Mersenne-31", 2 ** 31 - 1),
    ("Goldilocks", 2 ** 64 - 2 ** 32 + 1),
    ("BabyBear", 2 ** 31 - 2 ** 27 + 1),
    ("KoalaBear", 2 ** 31 - 2 ** 24 + 1),
)


def simbolo_legendre(a, p):
    """Simbolo de Legendre ``(a/p)`` por el criterio de Euler."""
    if p == 2:
        raise AssertionError("el simbolo de Legendre pide p impar")
    a %= p
    if a == 0:
        return 0
    valor = pow(a, (p - 1) // 2, p)
    if valor == 1:
        return 1
    if valor == p - 1:
        return -1
    raise AssertionError("el criterio de Euler no da +-1")


# ---------------------------------------------------------------------------
# Anchura afin
# ---------------------------------------------------------------------------

def grados_privados(A, B, C, n_pub, p):
    """Grado efectivo en las privadas de ``(A.w)(B.w) - C.w``: 0, 1 o 2."""
    a_priv = any(x % p for x in A[n_pub:])
    b_priv = any(x % p for x in B[n_pub:])
    if a_priv and b_priv:
        return 2
    if a_priv or b_priv:
        return 1
    return 1 if any(x % p for x in C[n_pub:]) else 0


def fila_lineal(A, B, C, n_pub, p):
    """Termino constante y coeficientes privados de una fila de grado <= 1."""
    n = len(A) - n_pub

    def evaluar(x):
        w = [1] + list(x)
        aw = sum(a * v for a, v in zip(A, w)) % p
        bw = sum(b * v for b, v in zip(B, w)) % p
        cw = sum(c * v for c, v in zip(C, w)) % p
        return (aw * bw - cw) % p

    constante = evaluar([0] * n)
    coeficientes = []
    for i in range(n):
        unitario = [1 if j == i else 0 for j in range(n)]
        coeficientes.append((evaluar(unitario) - constante) % p)
    return constante, coeficientes


def anchura(restricciones, n_pub, p):
    """Anchura clasica, afin (rango) y exponente garantizado."""
    grados = [grados_privados(A, B, C, n_pub, p)
              for A, B, C in restricciones]
    n_priv = len(restricciones[0][0]) - n_pub
    m2 = sum(1 for g in grados if g == 2)
    m1 = sum(1 for g in grados if g == 1)
    filas = []
    for (A, B, C), g in zip(restricciones, grados):
        if g <= 1:
            _, coeficientes = fila_lineal(A, B, C, n_pub, p)
            if any(coeficientes):
                filas.append(coeficientes)
    rango_lin = rango([list(f) for f in filas], p) if filas else 0
    delta = 2 * m2 + m1 - n_priv
    delta_rango = 2 * m2 + rango_lin - n_priv
    exponente = (-delta_rango + 1) // 2 if delta_rango < 0 else 0
    return {
        "n_priv": n_priv, "m2": m2, "m1": m1, "rango_lin": rango_lin,
        "delta": delta, "delta_rango": delta_rango,
        "exponente": exponente,
        "certifica": bool(delta_rango < 0),
    }


def contar_testigos(restricciones, p):
    """Numero exacto ``N`` de testigos privados (fuerza bruta)."""
    import itertools

    n_priv = len(restricciones[0][0]) - 1
    total = 0
    for x in itertools.product(range(p), repeat=n_priv):
        w = (1,) + x
        if all((sum(a * v for a, v in zip(A, w))
                * sum(b * v for b, v in zip(B, w))
                - sum(c * v for c, v in zip(C, w))) % p == 0
               for A, B, C in restricciones):
            total += 1
    return total


def censo_anchura(p, biblioteca=BIBLIOTECA, m=2, n_priv=3):
    """Censo exhaustivo del circuito ``m`` x ``n_priv`` sobre la biblioteca."""
    import itertools

    total = cero = negativo = negativo_rango = viola = justo = unicos = 0
    minimo_unico = None
    for filas in itertools.product(biblioteca, repeat=3 * m):
        restricciones = [([list(filas[3 * i])], [list(filas[3 * i + 1])],
                          [list(filas[3 * i + 2])]) for i in range(m)]
        plano = [(A[0], B[0], C[0]) for A, B, C in restricciones]
        informe = anchura(plano, 1, p)
        N = contar_testigos(plano, p)
        total += 1
        if N == 0:
            cero += 1
            continue
        if informe["delta"] < 0:
            negativo += 1
        if informe["delta_rango"] < 0:
            negativo_rango += 1
            if N % p ** informe["exponente"]:
                viola += 1
            elif N % p ** (informe["exponente"] + 1):
                justo += 1
        if N == 1:
            unicos += 1
            if minimo_unico is None or informe["delta_rango"] < minimo_unico:
                minimo_unico = informe["delta_rango"]
    return {
        "p": p, "total": total, "cero": cero,
        "delta_negativo": negativo,
        "delta_rango_negativo": negativo_rango,
        "violaciones": viola,
        "exponente_ajustado": justo, "unicos": unicos,
        "minimo_delta_entre_unicos": minimo_unico,
    }


def colapso(p):
    """El circuito donde la anchura afin gana: ``delta`` 0 frente a ``-1``."""
    plano = [(list(A), list(B), list(C)) for A, B, C in COLAPSO]
    informe = anchura(plano, 1, p)
    return {
        "p": p,
        "delta_ingenuo": informe["delta"],
        "informe": informe,
        "testigos": contar_testigos(plano, p),
    }


# ---------------------------------------------------------------------------
# Puente de Legendre
# ---------------------------------------------------------------------------

def _identidad_2():
    return [[1, 0], [0, 1]]


def puente(p):
    """Las cuatro columnas del puente aureo para un primo ``p``."""
    N = [[v % p for v in fila] for fila in MATRIZ_FRECUENCIA]
    mitad = _potencia_mod(N, (p + 1) // 2, p)
    menos_identidad = [[(p - 1) % p if i == j else 0 for j in range(2)]
                       for i in range(2)]
    signo = _simbolo_cinco(p)
    return {
        "p": p,
        "simbolo": signo,
        "soluciones": 1 if signo == -1 else 2 * p - 1,
        "phi_en_Fp": any((x * x - 5) % p == 0 for x in range(p)),
        "medio_menos_identidad": mitad == menos_identidad,
        "p_menos_uno_identidad": _potencia_mod(N, p - 1, p) == _identidad_2(),
        "p_mas_uno_identidad": _potencia_mod(N, p + 1, p) == _identidad_2(),
    }


def puente_valido(fila):
    """Las cuatro equivalencias del puente para una fila."""
    return bool(
        fila["soluciones"] in (1, 2 * fila["p"] - 1)
        and (fila["simbolo"] == -1) == (fila["soluciones"] == 1)
        and (fila["simbolo"] == -1) == (not fila["phi_en_Fp"])
        and (fila["simbolo"] == -1) == fila["medio_menos_identidad"]
        and (fila["simbolo"] == 1) == fila["p_menos_uno_identidad"]
    )


def portabilidad():
    """Regla de portabilidad ``(p mod 4, p mod 5)`` sobre primos ZK."""
    filas = []
    for nombre, p in PRIMOS_ZK:
        signo = simbolo_legendre(5, p)
        filas.append({
            "nombre": nombre,
            "p_mod4": p % 4,
            "p_mod5": p % 5,
            "simbolo_cinco": signo,
            "simbolo_menos_uno": simbolo_legendre(-1, p),
            "soluciones_cono": 1 if signo == -1 else 2 * p - 1,
            "unico": bool(signo == -1),
        })
    return filas


# ---------------------------------------------------------------------------
# Certificado
# ---------------------------------------------------------------------------

def auditar_anchura_afin():
    """H_ZK_101: anchura afin, exponente de Ax-Katz y puente de Legendre."""
    censo = censo_anchura(5)
    colapsos = [colapso(p) for p in (5, 7)]
    puentes = [puente(p) for p in PRIMOS_PUENTE]
    tabla = portabilidad()
    leyes = {
        "censo_sin_violaciones": bool(censo["violaciones"] == 0),
        "censo_con_certificados": bool(censo["delta_negativo"] > 0),
        "censo_con_certificados_rango": bool(
            censo["delta_rango_negativo"] >= censo["delta_negativo"]),
        "exponente_ajustado": bool(censo["exponente_ajustado"] > 0),
        "unicos_fuera_de_alcance": bool(
            censo["minimo_delta_entre_unicos"] >= 0),
        "colapso_gana": bool(
            all(c["informe"]["delta_rango"] == -1
                and c["informe"]["delta"] == 0
                and c["informe"]["certifica"] for c in colapsos)),
        "colapso_divisible": bool(
            all(c["testigos"] % c["p"] == 0 for c in colapsos)),
        "puente_cuatro_columnas": bool(
            all(puente_valido(f) for f in puentes)),
        "puente_fuerte_discrimina": bool(
            all(f["medio_menos_identidad"] == (f["simbolo"] == -1)
                and f["p_menos_uno_identidad"] == (f["simbolo"] == 1)
                and (f["simbolo"] != -1 or f["p_mas_uno_identidad"])
                for f in puentes)),
        "portabilidad_bn254": bool(
            next(f["unico"] for f in tabla if f["nombre"] == "BN254")),
        "portabilidad_goldilocks": bool(
            not next(f["unico"] for f in tabla
                     if f["nombre"] == "Goldilocks")),
    }
    return {
        "hito": "H_ZK_101",
        "esquema": "auditoria-circuitos-fp/recibo-v220",
        "censo": censo,
        "colapsos": [{"p": c["p"], "delta": c["informe"]["delta"],
                      "delta_rango": c["informe"]["delta_rango"],
                      "exponente": c["informe"]["exponente"],
                      "testigos": c["testigos"]} for c in colapsos],
        "puentes": [{k: f[k] for k in ("p", "simbolo", "soluciones",
                                       "phi_en_Fp",
                                       "medio_menos_identidad",
                                       "p_menos_uno_identidad")}
                    for f in puentes],
        "portabilidad": tabla,
        "leyes": leyes,
        "verificado": all(leyes.values()),
    }


def _comprobar_anchura_afin(resultado):
    """Recomputa el certificado y exige todas las leyes."""
    if resultado != auditar_anchura_afin():
        raise AssertionError("H_ZK_101 no recomputa")
    if not resultado["verificado"]:
        raise AssertionError("H_ZK_101: alguna ley falla")
    censo = resultado["censo"]
    if censo["total"] != 15625:
        raise AssertionError("H_ZK_101: el censo no tiene 15 625 circuitos")
    if censo["cero"] != 96:
        raise AssertionError("H_ZK_101: cambia el numero de circuitos sin testigo")
    if censo["delta_negativo"] != 2185:
        raise AssertionError("H_ZK_101: cambia el numero de certificados clasicos")
    if censo["delta_rango_negativo"] != 3465:
        raise AssertionError("H_ZK_101: cambia el numero de certificados por rango")
    if censo["exponente_ajustado"] != 1812:
        raise AssertionError("H_ZK_101: cambia el numero de exponentes ajustados")
    if censo["unicos"] != 24:
        raise AssertionError("H_ZK_101: cambian los circuitos con testigo unico")
    if censo["minimo_delta_entre_unicos"] != 1:
        raise AssertionError("H_ZK_101: la frontera de unicidad no es 1")
    for fila in resultado["colapsos"]:
        if fila["testigos"] not in (45, 91):
            raise AssertionError("H_ZK_101: testigos del colapso inesperados")
    if len(resultado["puentes"]) != len(PRIMOS_PUENTE):
        raise AssertionError("H_ZK_101: faltan primos del puente")
    if len(resultado["portabilidad"]) != len(PRIMOS_ZK):
        raise AssertionError("H_ZK_101: faltan primos de produccion")
