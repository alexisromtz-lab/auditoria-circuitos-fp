"""Lugar discriminante de Noether y fibras planas (H_ZK_25).

Sea ``I`` un ideal de ``F_p[x_0, ..., x_{k-1}]`` con dimension de Krull
``d >= 1`` y sea ``U`` un conjunto de ``d`` variables algebraicamente
independientes modulo ``I``. Escribimos ``W = variables \\ U`` y ordenamos
las coordenadas fisicamente como

    W > U

para calcular la base de Groebner reducida ``G`` respecto del orden de
bloques (lex puro en esa permutacion). Cada ``g`` de ``G`` se lee como
polinomio en las variables internas ``W`` con coeficientes en ``F_p[U]``:

    g = sum_alpha c_alpha(U) x^alpha,   x^alpha en F_p[W].

El coeficiente lider ``c_{alpha*}(U)`` corresponde al monomio ``alpha*``
maximo. El lugar discriminante de Noether es el producto de los coeficientes
lideres monicos distintos que no son constantes:

    Delta_Noether(U) = prod_{c in C} monico(c)  en  F_p[U],

donde ``C`` es el conjunto de coeficientes lideres no constantes.

Sobre un punto generico ``u0`` con ``Delta(u0) != 0`` la fibra ``I_{u0}`` es
cero dimensional, plana y de multiplicidad constante ``e_gen``. Sobre un
punto singular ``Delta(u0) = 0`` la planitud se rompe de forma exacta: la
fibra tiene dimension positiva, es el ideal unitario (fibra vacia) o su
multiplicidad salta. El certificado incluye la base reducida de bloques, los
coeficientes lideres, ``Delta`` y la auditoria explicita de puntos genericos
y singulares.

Todo es ``int`` exacto: sin ``float``, sin red, sin reloj y sin enumerar
``F_p^k``.
"""

from .aritmetica import es_primo
from .eliminacion import (despermutar_variables, especializar,
                          permutar_variables)
from .hilbert import auditar_hilbert
from .nullstellensatz import (MAX_PASOS_GROEBNER, serializar_polinomio,
                              serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger, es_groebner,
                         monico, multiplicar, normalizar, termino_principal)
from .stickelberger import certificado_krull


class DiscriminanteInvalido(ValueError):
    """El conjunto ``U`` no es un lugar libre con fibra generica finita."""


def _dimension_variables(generadores):
    for f in generadores:
        if f:
            return len(next(iter(f)))
    raise DiscriminanteInvalido("hace falta un generador no nulo")


def _validar_libres(U, k):
    U = list(U)
    if not U:
        raise DiscriminanteInvalido("el conjunto libre U esta vacio")
    if len(set(U)) != len(U):
        raise DiscriminanteInvalido("el conjunto libre U tiene repetidos")
    for indice in U:
        if type(indice) is not int or not 0 <= indice < k:
            raise DiscriminanteInvalido(
                "variable libre %r fuera de rango" % (indice,))
    if len(U) == k:
        raise DiscriminanteInvalido(
            "U cubre todas las variables: no hay fibra generica finita")
    return U


def _grupo_lider_W(g, n_internas):
    """Devuelve el monomio lider en ``W`` y su coeficiente en ``F_p[U]``."""
    grupos = {}
    for monomio, coeficiente in g.items():
        grupos.setdefault(tuple(monomio[:n_internas]), {})[monomio] = \
            coeficiente
    lider = max(grupos)
    coeficiente = {}
    for monomio, coef in grupos[lider].items():
        proyectado = (0,) * n_internas + tuple(monomio[n_internas:])
        coeficiente[proyectado] = (
            coeficiente.get(proyectado, 0) + coef)
    return lider, {m: c for m, c in coeficiente.items() if c}


def _es_constante(f):
    return len(f) == 1 and (0,) * len(next(iter(f))) in f


def _restriccion_a_libres(f, U, p):
    """Proyecta un polinomio de ``F_p[U]`` a las coordenadas de ``U``."""
    libres = set(U)
    g = {}
    for monomio, coeficiente in f.items():
        if any(monomio[i] for i in range(len(monomio)) if i not in libres):
            raise ValueError("el polinomio no vive en F_p[U]")
        clave = tuple(monomio[i] for i in U)
        g[clave] = (g.get(clave, 0) + coeficiente) % p
    return {m: c for m, c in g.items() if c}


def _grado_total(f):
    return max((sum(m) for m in f), default=0)


def _es_cuadrado_libre(discriminante, U, p, max_pasos):
    """``gcd(Delta, dDelta/du) = 1`` para toda ``u`` de ``U``."""
    if not discriminante or _es_constante(discriminante):
        return True
    d = len(U)
    polinomio = _restriccion_a_libres(discriminante, U, p)
    if not polinomio:
        return True
    for posicion in range(d):
        derivada = {}
        for monomio, coeficiente in polinomio.items():
            exponente = monomio[posicion]
            if not exponente:
                continue
            nuevo = list(monomio)
            nuevo[posicion] -= 1
            clave = tuple(nuevo)
            derivada[clave] = (derivada.get(clave, 0)
                               + coeficiente * exponente) % p
        derivada = {m: c for m, c in derivada.items() if c}
        if not derivada:
            continue
        base = buchberger([polinomio, derivada], p, max_pasos)
        if not any(g == {(0,) * d: 1} for g in base):
            return False
    return True


def lugar_discriminante_noether(generadores, vars, p,
                                max_pasos=MAX_PASOS_GROEBNER):
    """H_ZK_25: ``Delta_Noether(U)`` y control de independencia/finitud.

    ``vars`` es la lista ``U`` de variables libres (indices). Se rechaza con
    ``DiscriminanteInvalido`` si ``p`` no es primo, si ``U`` no tiene
    exactamente ``dim(I)`` elementos, si ``U`` no es algebraicamente
    independiente o si la fibra generica no es finita.
    """
    if type(p) is not int or p < 3 or not es_primo(p):
        raise DiscriminanteInvalido("p debe ser primo")
    if type(max_pasos) is not int or max_pasos < 1:
        raise DiscriminanteInvalido("max_pasos debe ser positivo")
    generadores = [normalizar(f, p) for f in generadores]
    generadores = [f for f in generadores if f]
    if not generadores:
        raise DiscriminanteInvalido("hace falta un generador no nulo")
    k = _dimension_variables(generadores)
    if any(len(m) != k for f in generadores for m in f):
        raise DiscriminanteInvalido("dimensiones de monomio incompatibles")
    U = _validar_libres(vars, k)

    krull = certificado_krull(generadores, k, p, max_pasos)
    dimension = krull["dimension"]
    if dimension < 1:
        raise DiscriminanteInvalido(
            "la dimension de Krull es %d (< 1): no hay lugar "
            "discriminante" % dimension)
    if len(U) != dimension:
        raise DiscriminanteInvalido(
            "dimension_insuficiente: |U| = %d y dim(I) = %d"
            % (len(U), dimension))

    W = [i for i in range(k) if i not in set(U)]
    orden = W + U
    bloque = [permutar_variables(f, orden, p) for f in generadores]
    try:
        base = buchberger(bloque, p, max_pasos)
    except PresupuestoAgotado as error:
        raise DiscriminanteInvalido(str(error))
    if not es_groebner(base, p):
        raise AssertionError("la base de bloques no es de Groebner")

    n_internas = len(W)
    relacion = []
    for g in base:
        if not g:
            continue
        if all(not any(m[i] for i in range(n_internas)) for m in g):
            relacion.append(g)
    if relacion:
        raise DiscriminanteInvalido(
            "no_independiente: I interseccion F_p[U] contiene un polinomio "
            "no nulo de grado %d" % _grado_total(relacion[0]))

    purezas = [False] * n_internas
    coeficientes = []
    vistos = set()
    for g in base:
        if not g:
            continue
        lider, coeficiente = _grupo_lider_W(g, n_internas)
        soporte = [i for i, exponente in enumerate(lider) if exponente]
        if len(soporte) == 1:
            purezas[soporte[0]] = True
        if not _es_constante(coeficiente):
            monico_coef = monico(coeficiente, p)
            clave = tuple(sorted(monico_coef.items()))
            if clave not in vistos:
                vistos.add(clave)
                coeficientes.append(monico_coef)
    if not all(purezas):
        raise DiscriminanteInvalido(
            "finitud_generica: la fibra generica no es cero dimensional en "
            "las variables internas %r" % (W,))

    discriminante = {(0,) * k: 1}
    depermutados = []
    for coeficiente in coeficientes:
        original = despermutar_variables(coeficiente, orden, k, p)
        depermutados.append(original)
        discriminante = multiplicar(discriminante, original, p)
    discriminante = normalizar(discriminante, p)

    libres = set(U)
    for f in depermutados + [discriminante]:
        for monomio in f:
            if any(monomio[i] for i in range(k) if i not in libres):
                raise AssertionError("el discriminante depende de W")

    return {
        "metodo": "discriminante_noether_bloques_lex",
        "p": p,
        "k": k,
        "max_pasos": max_pasos,
        "dimension_krull": dimension,
        "conjunto_libre_certificado": krull["conjunto_maximal_libre"],
        "variables_libres": U,
        "variables_internas": W,
        "orden_bloque": orden,
        "generadores": serializar_sistema(generadores),
        "base_reducida_bloque": serializar_sistema(base),
        "monomios_principales_bloque": [
            list(termino_principal(g)[0]) for g in base if g],
        "algebraicamente_independiente": True,
        "genericamente_finita": True,
        "coeficientes_lideres": [serializar_polinomio(f)
                                 for f in depermutados],
        "num_factores": len(depermutados),
        "discriminante": serializar_polinomio(discriminante),
        "grado_discriminante": _grado_total(discriminante),
        "cuadrado_libre": _es_cuadrado_libre(discriminante, U, p, max_pasos),
        "verificado": True,
    }


def evaluar_discriminante(discriminante, U, valores, p):
    """Evalua ``Delta`` en ``valores`` (un valor por variable de ``U``)."""
    U = list(U)
    if not isinstance(discriminante, dict):
        raise ValueError("el discriminante debe ser un polinomio")
    if len(valores) != len(U):
        raise ValueError("numero de valores incompatible con U")
    libres = set(U)
    total = 0
    for monomio, coeficiente in discriminante.items():
        termino = coeficiente % p
        for i, exponente in enumerate(monomio):
            if not exponente:
                continue
            if i not in libres:
                raise ValueError("el discriminante depende de variables de W")
            posicion = U.index(i)
            termino = (termino * pow(valores[posicion], exponente, p)) % p
        total = (total + termino) % p
    return total


def auditar_fibra_noether(generadores, k, U, discriminante, valores, p,
                          max_pasos=MAX_PASOS_GROEBNER):
    """Especializa ``I`` en ``U = valores`` y mide la fibra exacta.

    ``discriminante`` puede ser el polinomio (diccionario) ya calculado o su
    serializacion JSON. Devuelve un diccionario determinista con la
    evaluacion ``Delta(u0)``, la clase del punto y el certificado de Hilbert
    de la fibra.
    """
    from .nullstellensatz import deserializar_polinomio

    if isinstance(discriminante, (list, tuple)):
        discriminante = deserializar_polinomio(discriminante, p)
    U = list(U)
    if len(valores) != len(U):
        raise ValueError("numero de valores incompatible con U")
    for valor in valores:
        if type(valor) is not int or not 0 <= valor < p:
            raise ValueError("valor de U fuera de F_p")
    valor_discriminante = evaluar_discriminante(
        discriminante, U, valores, p)

    asignaciones = {U[i]: valores[i] for i in range(len(U))}
    residual, libres = especializar(generadores, k, asignaciones, p)
    residual = [f for f in residual if f]
    if not libres:
        raise ValueError("la fibra no conserva variables internas")
    if residual:
        hilbert = auditar_hilbert(residual, len(libres), p, max_pasos)
        dimension = hilbert["dimension_krull"]
        multiplicidad = hilbert["multiplicidad"]
        cociente = hilbert["dimension_cociente"]
        unitario = hilbert["ideal_unitario"]
    else:
        hilbert = None
        dimension = len(libres)
        multiplicidad = None
        cociente = None
        unitario = False

    if unitario or dimension < 0:
        tipo = "vacia_unitaria"
    elif dimension == 0:
        tipo = "dim0_plana" if valor_discriminante else "dim0_singular"
    else:
        tipo = "dim_positiva_singular"

    return {
        "valores": list(valores),
        "discriminante_valor": valor_discriminante,
        "punto_singular": valor_discriminante == 0,
        "clase": "singular" if valor_discriminante == 0 else "generica",
        "dimension_krull": dimension,
        "dimension_cociente": cociente,
        "multiplicidad": multiplicidad,
        "ideal_unitario": unitario,
        "tipo_fibra": tipo,
        "hilbert": hilbert,
        "verificado": True,
    }
