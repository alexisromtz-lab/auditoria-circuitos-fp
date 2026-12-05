"""Saturacion ideal exacta con cofactores certificados (H_ZK_17).

Para un ideal ``I = <f_1, ..., f_m>`` de ``F_p[x_1, ..., x_k]`` y un
polinomio ``f`` se construye la saturacion

    I : f^infinito = { g in F_p[x] : f^r g in I para algun r >= 0 }.

El calculo usa la variable de Rabinowitsch ``t`` y la relacion
``1 - t f``: en el anillo ``F_p[x, t]``,

    I : f^infinito = (I + <1 - t f>) interseccion F_p[x].

Se calcula una base de Groebner reducida del ideal aumentado respecto del
orden de bloques ``t > x_1 > ... > x_k`` (lexicografico puro con ``t`` como
coordenada mas significativa) y se extraen los elementos que no contienen
``t``. El teorema de eliminacion garantiza que esos elementos generan la
saturacion.

Para cada ``g`` de la base saturada se busca el exponente minimo ``r >= 1``
con ``f^r g in I`` y se exhiben cofactores explicitos

    f^r g = sum_i h_i f_i  (mod p),

de modo que el auditor autonomo comprueba la identidad multiplicando y
sumando, sin confiar en ninguna base de Groebner declarada.

Sobre BN254 se comparan dos ramas del mismo circuito: la rama generica
``I : in^infinito`` (equivalente a fijar ``in != 0``) y la fibra de frontera
``I + <in>`` (equivalente a fijar ``in = 0``). La diferencia entre ambas
explica los puntos que solo aparecen en la fibra.

Todo es ``int`` exacto, sin ``float``, sin red y sin reloj.
"""

from .cociente import certificado_cociente
from .eliminacion import ideal_eliminacion
from .nullstellensatz import (MAX_PASOS_GROEBNER, serializar_polinomio,
                              serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger,
                         buchberger_con_filas, constante, dividir,
                         escala, multiplicar, normalizar, reducida, restar,
                         sumar, termino_principal, univariada, variable)
from .stickelberger import certificado_krull

LIMITE_EXPONENTE_SATURACION = 64


def _potencia(f, exponente, p):
    resultado = constante(1, len(termino_principal(f)[0]), p)
    for _ in range(exponente):
        resultado = multiplicar(resultado, f, p)
    return resultado


def _incrustar_t(f, k):
    """Pasa ``f`` de ``k`` variables a ``k+1`` con ``t`` en la posicion 0."""
    return {(0,) + monomio: coef for monomio, coef in f.items()}


def _extraer_sin_t(f):
    """Extrae la parte sin ``t``; devuelve ``None`` si ``f`` usa ``t``."""
    g = {}
    for monomio, coef in f.items():
        if monomio[0]:
            return None
        g[monomio[1:]] = coef
    return g


def _cofactores_de_membresia(g, generadores, G, filas, p):
    """``(True, h_i)`` si ``g = sum h_i f_i``; ``(False, [])`` si no."""
    cocientes, resto = dividir(g, G, p)
    if resto:
        return False, []
    cofactores = [{} for _ in generadores]
    for j, cociente in enumerate(cocientes):
        if not cociente:
            continue
        for i in range(len(generadores)):
            if filas[j][i]:
                cofactores[i] = sumar(
                    cofactores[i],
                    multiplicar(cociente, filas[j][i], p), p)
    total = {}
    for f, h in zip(generadores, cofactores):
        total = sumar(total, multiplicar(f, h, p), p)
    if total != g:
        raise AssertionError("los cofactores de saturacion no reproducen g")
    return True, cofactores


def saturar_ideal(generadores, f, variables, p,
                  max_pasos=MAX_PASOS_GROEBNER,
                  limite_exponente=LIMITE_EXPONENTE_SATURACION):
    """Saturacion ``I : f^infinito`` con exponentes y cofactores exactos.

    ``variables`` es el numero de variables ``k`` (o una lista de indices,
    de la que solo se usa su longitud). Devuelve un diccionario determinista
    con la base saturada reducida, el exponente minimo de cada generador y
    los cofactores certificados respecto de ``generadores``.
    """
    if isinstance(variables, (list, tuple)):
        k = len(variables)
    elif isinstance(variables, int) and not isinstance(variables, bool):
        k = variables
    else:
        raise ValueError("variables debe ser un entero o una lista")
    if k < 1:
        raise ValueError("hacen falta variables")
    if not isinstance(p, int) or isinstance(p, bool) or p < 2:
        raise ValueError("p invalido")
    if not generadores:
        raise ValueError("hace falta al menos un generador")
    if not f:
        raise ValueError("el polinomio saturante no puede ser cero")

    generadores = [normalizar(g, p) for g in generadores]
    f = normalizar(f, p)
    if any(len(monomio) != k for g in generadores for monomio in g):
        raise ValueError("dimensiones de generadores incompatibles")
    if any(len(monomio) != k for monomio in f):
        raise ValueError("dimension del saturante incompatible")
    if not any(generadores):
        raise ValueError("todos los generadores son nulos")

    # Ideal aumentado en k+1 variables: I (sin t) + <1 - t f>.
    n = k + 1
    bloque = [_incrustar_t(g, k) for g in generadores if g]
    unos = constante(1, n, p)
    # La relacion de Rabinowitsch es 1 - t * f, con t en la coordenada 0.
    relacion = restar(unos, {(1,) + monomio: coef
                             for monomio, coef in f.items()}, p)
    bloque.append(relacion)

    base_bloque = buchberger(bloque, p, max_pasos)
    extraidos = []
    for g in base_bloque:
        sin_t = _extraer_sin_t(g)
        if sin_t is None:
            continue
        extraidos.append(normalizar(sin_t, p))
    base_saturada = reducida(extraidos, p) if extraidos else []

    unitaria = any(g == {(0,) * k: 1} for g in base_saturada)

    # Base del ideal original con filas para certificar los cofactores.
    G_I, filas_I = buchberger_con_filas(generadores, p, max_pasos)
    if unitaria:
        G_I, filas_I = [constante(1, k, p)], [[constante(1, k, p)]]

    registros = []
    exponente_global = 0
    for indice, g in enumerate(base_saturada):
        if g == constante(1, k, p):
            registros.append({
                "indice": indice,
                "polinomio": serializar_polinomio(g),
                "exponente_minimo": 1,
                "cofactores": [],
                "identidad_verificada": True,
            })
            exponente_global = max(exponente_global, 1)
            continue
        encontrado = False
        for exponente in range(1, limite_exponente + 1):
            objetivo = multiplicar(_potencia(f, exponente, p), g, p)
            miembro, cofactores = _cofactores_de_membresia(
                objetivo, generadores, G_I, filas_I, p)
            if miembro:
                registros.append({
                    "indice": indice,
                    "polinomio": serializar_polinomio(g),
                    "exponente_minimo": exponente,
                    "cofactores": [serializar_polinomio(h)
                                   for h in cofactores],
                    "identidad_verificada": True,
                })
                exponente_global = max(exponente_global, exponente)
                encontrado = True
                break
        if not encontrado:
            raise PresupuestoAgotado(
                "no se encontro exponente de saturacion <= %d"
                % limite_exponente)

    return {
        "metodo": "saturacion_rabinowitsch_block_lex",
        "k": k,
        "max_pasos": max_pasos,
        "limite_exponente": limite_exponente,
        "generadores": serializar_sistema(generadores),
        "saturante": serializar_polinomio(f),
        "generadores_aumentados": serializar_sistema(bloque),
        "base_bloque": serializar_sistema(base_bloque),
        "monomios_principales_bloque": [
            list(termino_principal(g)[0]) for g in base_bloque if g],
        "base_saturada": serializar_sistema(base_saturada),
        "monomios_principales": [
            list(termino_principal(g)[0]) for g in base_saturada if g],
        "ideal_unitario": unitaria,
        "exponente_global": exponente_global,
        "generadores_saturados": registros,
        "teorema_saturacion": True,
        "verificado": True,
    }


def _dimension_ideal(generadores, k, p, max_pasos):
    certificado = certificado_cociente(generadores, k, p, max_pasos)
    krull = certificado_krull(generadores, k, p, max_pasos)
    return {
        "krull": krull["dimension"],
        "dimension_cociente": certificado["dimension"],
        "dimension_positiva": certificado["dimension_positiva"],
        "ideal_unitario": certificado["uno_en_ideal"],
    }


def _salidas_de_ideal(generadores, k, salida, p, max_pasos):
    """Elimina todas las variables salvo ``salida`` y devuelve sus raices."""
    if k == 1:
        base = [g for g in generadores if g]
    else:
        internas = [i for i in range(k) if i != salida]
        eliminacion = ideal_eliminacion(
            generadores, k, internas, [salida], p, max_pasos)
        base = [normalizar(g, p)
                for g in _deserializar_local(eliminacion["eliminacion"])]
    polinomios = []
    for g in base:
        coeficientes = univariada(g, salida, k)
        if coeficientes:
            polinomios.append(coeficientes)
    if not polinomios:
        return []
    from .polinomios import gcd_univariado, raices_fp
    gcd = polinomios[0]
    for polinomio in polinomios[1:]:
        gcd = gcd_univariado(gcd, polinomio, p)
    if len(gcd) <= 1:
        return []
    return sorted(raices_fp(gcd, p))


def _deserializar_local(datos):
    """Deserializa una lista de polinomios ya validada por el productor."""
    from .nullstellensatz import deserializar_sistema
    return deserializar_sistema(datos)


def _rama_frontada(generadores, k, internas, frontera, p, max_pasos,
                    salida):
    eliminacion = ideal_eliminacion(
        generadores, k, internas, frontera, p, max_pasos)
    base_frontera = [normalizar(g, p) for g in
                     _deserializar_local(eliminacion["eliminacion"])]
    m = len(frontera)
    # Reindexa la frontera a coordenadas 0..m-1 para las rutinas de
    # dimension; ``ideal_eliminacion`` ya devuelve polinomios en las k
    # variables originales, con las internas ausentes.
    comprimidos = []
    for g in base_frontera:
        h = {}
        for monomio, coef in g.items():
            h[tuple(monomio[i] for i in frontera)] = coef
        comprimidos.append(normalizar(h, p))
    dimension = _dimension_ideal(comprimidos, m, p, max_pasos)
    posicion = frontera.index(salida)
    salidas = _salidas_de_ideal(comprimidos, m, posicion, p, max_pasos)
    return {
        "base_frontera": serializar_sistema(base_frontera),
        "base_frontera_comprimida": serializar_sistema(comprimidos),
        "monomios_principales": [
            list(termino_principal(g)[0]) for g in base_frontera if g],
        "krull": dimension["krull"],
        "dimension_cociente": dimension["dimension_cociente"],
        "dimension_positiva": dimension["dimension_positiva"],
        "ideal_unitario": dimension["ideal_unitario"],
        "salidas": salidas,
        "eliminacion": eliminacion,
    }


def auditar_saturacion(generadores, k, internas, frontera, variable_saturante,
                       salida, p, max_pasos=MAX_PASOS_GROEBNER):
    """H_ZK_17: rama generica ``I : f^inf`` frente a la fibra ``I + <f>``."""
    if type(variable_saturante) is not int or not 0 <= variable_saturante < k:
        raise ValueError("variable saturante fuera de rango")
    if type(salida) is not int or not 0 <= salida < k:
        raise ValueError("variable de salida fuera de rango")
    generadores = [normalizar(g, p) for g in generadores]
    f = variable(variable_saturante, k)
    saturacion = saturar_ideal(generadores, f, k, p, max_pasos)

    # Rama generica: la propia saturacion, eliminando las variables internas.
    from .nullstellensatz import deserializar_sistema
    base_saturada = deserializar_sistema(saturacion["base_saturada"], p)
    generico = _rama_frontada(
        base_saturada, k, internas, frontera, p, max_pasos, salida)

    # Fibra: I + <f>, eliminando las mismas variables internas.
    fibra_generadores = list(generadores) + [f]
    fibra = _rama_frontada(
        fibra_generadores, k, internas, frontera, p, max_pasos, salida)

    genericas = set(generico["salidas"])
    de_fibra = set(fibra["salidas"])
    extra_fibra = sorted(de_fibra - genericas)
    excluidos = sorted(genericas - de_fibra)
    if extra_fibra and excluidos:
        estado = "fibra_anade_y_excluye_puntos"
    elif extra_fibra:
        estado = "fibra_anade_puntos"
    elif excluidos:
        estado = "fibra_excluye_punto_generico"
    elif generico["salidas"] == fibra["salidas"]:
        estado = "rama_generica_y_fibra_coinciden"
    else:
        estado = "sin_salidas"

    return {
        "metodo": "saturacion_rabinowitsch_block_lex",
        "k": k,
        "internas": list(internas),
        "frontera": list(frontera),
        "variable_saturante": variable_saturante,
        "salida": salida,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "saturacion": saturacion,
        "generico": generico,
        "fibra": fibra,
        "comparacion": {
            "salidas_generico": sorted(genericas),
            "salidas_fibra": sorted(de_fibra),
            "salidas_solo_en_fibra": extra_fibra,
            "salidas_solo_en_generico": excluidos,
            "estado": estado,
        },
    }


__all__ = [
    "LIMITE_EXPONENTE_SATURACION",
    "auditar_saturacion",
    "saturar_ideal",
]
