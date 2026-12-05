"""Funcion y polinomio de Hilbert afin y multiplicidad de Hilbert-Samuel.

Para un ideal ``I`` de ``R = F_p[x_1, ..., x_k]`` se considera la filtracion
por grado total

    R_{<=s} = { f in R : deg(f) <= s }

y la funcion de Hilbert afin

    HF_{R/I}(s) = dim_{F_p} ( R_{<=s} / (I interseccion R_{<=s}) ).

Si ``G`` es una base de Groebner reducida respecto de un orden compatible
con el grado (``grlex``), los monomios estandar de grado total ``<= s``
forman una base de ``R_{<=s} / (I interseccion R_{<=s})``; por tanto

    HF_{R/I}(s) = #{ m monomio : deg(m) <= s y m no es divisible por LM(G) }.

La funcion es eventualmente un polinomio de grado igual a la dimension de
Krull ``r = dim(R/I)``. El certificado calcula ``r`` de forma exacta (con el
conjunto libre maximal de ``H_ZK_13``), interpola ``HP_{R/I}(s)`` con
diferencias finitas y coeficientes ``Fraction`` y localiza el indice de
estabilizacion ``s_0`` comprobando ``HP(s) = HF(s)`` para todo
``s_0 <= s <= s_max``. La cota teorica de estabilizacion es el grado maximo
de los monomios principales de la base ``grlex``.

La multiplicidad de Hilbert-Samuel es

    e(R/I) = r! * (coeficiente lider de HP_{R/I}) in Z_{>=0}.

En dimension ``0`` esto coincide con ``dim_{F_p} R/I``. Todo es exacto: se
usa ``Fraction`` para el polinomio y nunca ``float``, red ni reloj.
"""

from fractions import Fraction
from math import factorial

from .aritmetica import es_primo
from .cociente import base_estandar
from .nullstellensatz import (MAX_PASOS_GROEBNER, serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger, divisible,
                         es_groebner, es_reducida, normalizar,
                         termino_principal)
from .stickelberger import certificado_krull

LIMITE_MONOMIOS_HILBERT = 400000
LIMITE_GRADO_HILBERT = 64


def _monomios_grado(k, grado):
    """Todos los monomios de ``k`` variables con grado total ``grado``."""
    if k == 1:
        yield (grado,)
        return
    for exponente in range(grado + 1):
        for resto in _monomios_grado(k - 1, grado - exponente):
            yield (exponente,) + resto


def _divisible_por_alguno(monomio, principales):
    for lm in principales:
        if divisible(monomio, lm):
            return True
    return False


def funcion_hilbert(principales, k, s_max):
    """``HF(s)`` para ``s = 0..s_max`` contando monomios estandar.

    Devuelve ``(valores_acumulados, conteos_por_grado)``. ``principales`` es
    la lista de monomios principales de una base de Groebner compatible con
    el grado.
    """
    if s_max < 0:
        raise ValueError("s_max debe ser no negativo")
    por_grado = []
    for grado in range(s_max + 1):
        conteo = 0
        for monomio in _monomios_grado(k, grado):
            if not _divisible_por_alguno(monomio, principales):
                conteo += 1
        por_grado.append(conteo)
    valores = []
    acumulado = 0
    for conteo in por_grado:
        acumulado += conteo
        valores.append(acumulado)
    return valores, por_grado


def _sumar_polinomios(a, b):
    n = max(len(a), len(b))
    return [ (a[i] if i < len(a) else Fraction(0))
             + (b[i] if i < len(b) else Fraction(0)) for i in range(n) ]


def _multiplicar_polinomios(a, b):
    if not a or not b:
        return []
    resultado = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            resultado[i + j] += x * y
    return resultado


def _escalar_polinomio(a, c):
    return [x * c for x in a]


def _evaluar_polinomio(a, x):
    acc = Fraction(0)
    for coeficiente in reversed(a):
        acc = acc * x + coeficiente
    return acc


def _binomio(j):
    """Polinomio ``C(t, j) = t (t-1) ... (t-j+1) / j!`` en base de potencias."""
    resultado = [Fraction(1)]
    for i in range(j):
        resultado = _multiplicar_polinomios(resultado, [Fraction(-i), Fraction(1)])
    return _escalar_polinomio(resultado, Fraction(1, factorial(j)))


def _desplazar(a, centro):
    """Devuelve ``a(s - centro)`` en la variable ``s``."""
    if not a:
        return []
    resultado = [Fraction(0)]
    for grado, coeficiente in enumerate(a):
        if not coeficiente:
            continue
        # (s - centro)^grado
        potencia = [Fraction(1)]
        for _ in range(grado):
            potencia = _multiplicar_polinomios(
                potencia, [Fraction(-centro), Fraction(1)])
        resultado = _sumar_polinomios(
            resultado, _escalar_polinomio(potencia, coeficiente))
    while len(resultado) > 1 and resultado[-1] == 0:
        resultado.pop()
    return resultado


def polinomio_por_diferencias(valores, nodo):
    """Interpola exactamente el polinomio de grado ``len(valores)-1``.

    ``valores[i]`` es el valor en ``nodo + i``. Se usa la formula de Newton
    con diferencias finitas; todos los coeficientes son ``Fraction``.
    """
    valores = [Fraction(v) for v in valores]
    if not valores:
        raise ValueError("hacen falta valores para interpolar")
    diferencias = []
    actual = valores[:]
    while actual:
        diferencias.append(actual[0])
        actual = [actual[i + 1] - actual[i] for i in range(len(actual) - 1)]
    resultado = [Fraction(0)]
    for j, diferencia in enumerate(diferencias):
        if not diferencia:
            continue
        resultado = _sumar_polinomios(
            resultado, _escalar_polinomio(_binomio(j), diferencia))
    return _desplazar(resultado, nodo)


def _grado_polinomio(a):
    grado = len(a) - 1
    while grado > 0 and a[grado] == 0:
        grado -= 1
    return grado if any(a) else -1


def _serializar_coeficientes(a):
    return [[coeficiente.numerator, coeficiente.denominator]
            for coeficiente in a]


def multiplicidad_hilbert(polinomio, dimension):
    """``e = dimension! * lc(HP)`` como entero exacto no negativo."""
    if dimension < 0:
        return 0
    grado = _grado_polinomio(polinomio)
    if grado < 0:
        return 0
    if grado != dimension:
        raise AssertionError(
            "el grado del polinomio de Hilbert no coincide con la dimension")
    lider = polinomio[dimension]
    valor = lider * factorial(dimension)
    if valor.denominator != 1:
        raise AssertionError("la multiplicidad no es entera")
    if valor < 0:
        raise AssertionError("la multiplicidad no es no negativa")
    return int(valor)


def _cota_estabilizacion(principales):
    return max((sum(lm) for lm in principales), default=0)


def auditar_hilbert(generadores, k, p, max_pasos=MAX_PASOS_GROEBNER,
                    limite=LIMITE_MONOMIOS_HILBERT):
    """Certificado H_ZK_18 de ``HF``, ``HP``, ``s_0`` y multiplicidad."""
    if not isinstance(k, int) or isinstance(k, bool) or k < 1:
        raise ValueError("k debe ser un entero positivo")
    if not isinstance(p, int) or isinstance(p, bool) or not es_primo(p):
        raise ValueError("p debe ser primo")
    if k > LIMITE_GRADO_HILBERT:
        raise PresupuestoAgotado("demasiadas variables para H_ZK_18")
    generadores = [normalizar(f, p) for f in generadores]
    G_lex = buchberger(generadores, p, max_pasos, "lex")
    G_grlex = buchberger(generadores, p, max_pasos, "grlex")
    if not es_groebner(G_grlex, p, "grlex"):
        raise AssertionError("la base grlex no es de Groebner")
    if not es_reducida(G_grlex, p, "grlex"):
        raise AssertionError("la base grlex no es reducida")

    principales_lex = [termino_principal(g, "lex")[0] for g in G_lex if g]
    principales_grlex = [termino_principal(g, "grlex")[0]
                         for g in G_grlex if g]
    unitario = any(g == {(0,) * k: 1} for g in G_lex)

    base_lex = base_estandar(G_lex, k, p, limite, "lex")
    base_grlex = base_estandar(G_grlex, k, p, limite, "grlex")
    cero_dim = base_lex is not None and base_grlex is not None
    if cero_dim:
        if len(base_lex) != len(base_grlex):
            raise AssertionError("las bases estandar no coinciden en tamano")
        dimension_cociente = len(base_lex)
    else:
        dimension_cociente = None

    krull = certificado_krull(generadores, k, p, max_pasos)
    dimension = krull["dimension"]

    resultado = {
        "metodo": "hilbert_afin_grlex_diferencias_finitas",
        "k": k,
        "p": p,
        "max_pasos": max_pasos,
        "limite_monomios": limite,
        "generadores": serializar_sistema(generadores),
        "base_reducida_lex": serializar_sistema(G_lex),
        "base_reducida_grlex": serializar_sistema(G_grlex),
        "monomios_principales_lex": [list(lm) for lm in principales_lex],
        "monomios_principales_grlex": [list(lm) for lm in principales_grlex],
        "dimension_krull": dimension,
        "dimension_cociente": dimension_cociente,
        "cero_dim": cero_dim,
        "base_estandar_lex": base_lex,
        "base_estandar_grlex": base_grlex,
        "tamano_base_lex": len(base_lex) if base_lex is not None else None,
        "tamano_base_grlex": (len(base_grlex)
                              if base_grlex is not None else None),
        "ideal_unitario": unitario,
        "valores_hilbert": [],
        "conteos_por_grado": [],
        "s_max": 0,
        "s_0": 0,
        "cota_estabilizacion": 0,
        "hilbert_polynomial": [[0, 1]],
        "grado_polinomio": -1,
        "multiplicidad": 0,
        "coincide_dimension": True,
        "verificado": True,
    }

    if unitario or dimension < 0:
        resultado.update({
            "valores_hilbert": [0],
            "conteos_por_grado": [0],
            "s_max": 0,
            "s_0": 0,
            "hilbert_polynomial": [[0, 1]],
            "grado_polinomio": -1,
            "multiplicidad": 0,
            "coincide_dimension": True,
        })
        return resultado

    cota = _cota_estabilizacion(principales_grlex)
    r = dimension
    if r > LIMITE_GRADO_HILBERT:
        raise PresupuestoAgotado("dimension de Krull demasiado grande")
    s_max = max(cota + 2 * (r + 1), 2 * (r + 1), 4)
    valores = None
    polinomio = None
    s_0 = None
    while s_max <= LIMITE_GRADO_HILBERT:
        valores, por_grado = funcion_hilbert(
            principales_grlex, k, s_max)
        if len(valores) > limite:
            raise PresupuestoAgotado("demasiados valores de Hilbert")
        # Interpola con r+1 valores en la zona ya estable (>= cota).
        inicio = max(cota, s_max - r)
        if inicio + r > s_max:
            s_max += 2
            continue
        candidato = polinomio_por_diferencias(
            valores[inicio:inicio + r + 1], inicio)
        candidato_s_0 = None
        for s in range(0, inicio + 1):
            if all(_evaluar_polinomio(candidato, t) == valores[t]
                   for t in range(s, s_max + 1)):
                candidato_s_0 = s
                break
        if (candidato_s_0 is not None
                and _grado_polinomio(candidato) == r
                and candidato_s_0 <= cota):
            polinomio = candidato
            s_0 = candidato_s_0
            break
        s_max += 2
    if polinomio is None or s_0 is None:
        raise PresupuestoAgotado(
            "no se estabilizo la funcion de Hilbert dentro del limite")

    multiplicidad = multiplicidad_hilbert(polinomio, r)
    coincide_dimension = _grado_polinomio(polinomio) == dimension
    if not coincide_dimension:
        raise AssertionError("grado de HP distinto de la dimension de Krull")
    if s_0 > cota:
        raise AssertionError("s_0 excede la cota de estabilizacion")
    for s in range(s_0, s_max + 1):
        if _evaluar_polinomio(polinomio, s) != valores[s]:
            raise AssertionError("HP no coincide con HF en la ventana")
    if cero_dim and multiplicidad != dimension_cociente:
        raise AssertionError(
            "en dimension 0 la multiplicidad no es la dimension del cociente")

    resultado.update({
        "valores_hilbert": valores,
        "conteos_por_grado": por_grado,
        "s_max": s_max,
        "s_0": s_0,
        "cota_estabilizacion": cota,
        "hilbert_polynomial": _serializar_coeficientes(polinomio),
        "grado_polinomio": _grado_polinomio(polinomio),
        "multiplicidad": multiplicidad,
        "coincide_dimension": coincide_dimension,
        "verificado": True,
    })
    return resultado


__all__ = [
    "LIMITE_GRADO_HILBERT",
    "LIMITE_MONOMIOS_HILBERT",
    "auditar_hilbert",
    "funcion_hilbert",
    "multiplicidad_hilbert",
    "polinomio_por_diferencias",
]
