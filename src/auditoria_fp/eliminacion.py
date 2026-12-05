"""Eliminacion de ideales con orden de bloques lex (H_ZK_14).

Para un ideal ``I`` de ``F_p[x_0, ..., x_{k-1}]`` y una particion de las
variables en *internas* (las que se eliminan) y *frontera* (las que se
conservan) se construye la base de Groebner reducida respecto del orden de
bloques

    internas > frontera

que en ``polinomios.py`` se realiza reordenando las coordenadas. El teorema
de eliminacion garantiza entonces que

    G_ext = G interseccion F_p[frontera]

es una base de Groebner de ``I interseccion F_p[frontera]``. El certificado
incluye los cofactores explicitos de cada ``g_ext`` respecto de los
generadores originales:

    g_ext = sum_i h_i * f_i  (mod p),

de modo que el auditor autonomo comprueba la identidad sin confiar en la
base de Groebner declarada. Tambien se certifica la unicidad por pares:
fijado un valor de la frontera, se especializa el ideal y se calcula la
dimension exacta del cociente con ``certificado_cociente``; ``dim = 1``
significa un unico punto algebraico global.

Todo es ``int`` exacto, sin ``float``, sin red y sin reloj.
"""

from .cociente import certificado_cociente
from .nullstellensatz import (MAX_PASOS_GROEBNER, serializar_polinomio,
                              serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger,
                         buchberger_con_filas, es_groebner, multiplicar,
                         normalizar, reducida, sumar, termino_principal)

LIMITE_VARIABLES_ELIMINACION = 14


def _validar_bloques(k, internas, frontera):
    internas = list(internas)
    frontera = list(frontera)
    for nombre, bloque in (("internas", internas), ("frontera", frontera)):
        for indice in bloque:
            if type(indice) is not int or not 0 <= indice < k:
                raise ValueError("%s: variable fuera de rango" % nombre)
        if len(set(bloque)) != len(bloque):
            raise ValueError("%s: variables repetidas" % nombre)
    if set(internas) & set(frontera):
        raise ValueError("los bloques se solapan")
    if set(internas) | set(frontera) != set(range(k)):
        raise ValueError("los bloques deben cubrir todas las variables")
    if not internas:
        raise ValueError("no hay variables internas que eliminar")
    if not frontera:
        raise ValueError("no hay variables de frontera")
    return internas, frontera


def permutar_variables(f, orden, p):
    """Reescribe ``f`` en las coordenadas del orden de bloques ``orden``."""
    g = {}
    for monomio, coef in f.items():
        nuevo = tuple(monomio[indice] for indice in orden)
        g[nuevo] = coef % p
    return normalizar(g, p)


def despermutar_variables(f, orden, k, p):
    """Inversa de ``permutar_variables``."""
    g = {}
    for monomio, coef in f.items():
        original = [0] * k
        for posicion, indice in enumerate(orden):
            original[indice] = monomio[posicion]
        g[tuple(original)] = coef % p
    return normalizar(g, p)


def _solo_frontera(f, n_internas):
    for monomio in f:
        if any(monomio[i] for i in range(n_internas)):
            return False
    return True


def ideal_eliminacion(generadores, k, internas, frontera, p,
                      max_pasos=MAX_PASOS_GROEBNER):
    """Base de eliminacion con cofactores explicitos.

    Devuelve un diccionario determinista con la base reducida en el orden de
    bloques, los generadores de ``I interseccion F_p[frontera]`` y, para
    cada uno, sus cofactores respecto de ``generadores``.
    """
    internas, frontera = _validar_bloques(k, internas, frontera)
    if k > LIMITE_VARIABLES_ELIMINACION:
        raise PresupuestoAgotado(
            "demasiadas variables para la eliminacion")
    generadores = [normalizar(f, p) for f in generadores]
    if not generadores:
        raise ValueError("hace falta al menos un generador")
    orden = internas + frontera
    bloque = [permutar_variables(f, orden, p) for f in generadores]
    G, filas = buchberger_con_filas(bloque, p, max_pasos)
    canonica = buchberger(bloque, p, max_pasos)
    if canonica != G:
        raise AssertionError("la base con filas no coincide con la canonica")
    if not es_groebner(G, p):
        raise AssertionError("la base calculada no es de Groebner")
    n_internas = len(internas)
    extraidos = []
    for g, fila in zip(G, filas):
        if not g or not _solo_frontera(g, n_internas):
            continue
        g_original = despermutar_variables(g, orden, k, p)
        fila_original = [despermutar_variables(h, orden, k, p)
                         for h in fila]
        total = {}
        for f, h in zip(generadores, fila_original):
            total = sumar(total, multiplicar(f, h, p), p)
        if total != g_original:
            raise AssertionError(
                "los cofactores no reproducen el eliminador")
        extraidos.append({
            "polinomio": g_original,
            "cofactores": fila_original,
        })
    return {
        "metodo": "eliminacion_block_lex_cofactores",
        "k": k,
        "internas": internas,
        "frontera": frontera,
        "orden_bloque": orden,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "generadores_bloque": serializar_sistema(bloque),
        "base_reducida_bloque": serializar_sistema(G),
        "monomios_principales_bloque": [
            list(termino_principal(g)[0]) for g in G if g],
        "eliminacion": [serializar_polinomio(item["polinomio"])
                        for item in extraidos],
        "cofactores": [[serializar_polinomio(h) for h in item["cofactores"]]
                       for item in extraidos],
        "identidad_verificada": True,
        "teorema_eliminacion": True,
        "variables_eliminadas": len(internas),
    }


def especializar(generadores, k, asignaciones, p):
    """Fija ``asignaciones`` (indice -> valor) y renumera las libres.

    Devuelve ``(polinomios, libres)`` donde ``libres`` son los indices
    originales que no se fijaron, en orden creciente. La coordenada ``c`` de
    los polinomios devueltos corresponde a ``libres[c]``.
    """
    if not isinstance(asignaciones, dict):
        raise ValueError("las asignaciones deben ser un diccionario")
    for indice, valor in asignaciones.items():
        if type(indice) is not int or not 0 <= indice < k:
            raise ValueError("variable asignada fuera de rango")
        if type(valor) is not int or not 0 <= valor < p:
            raise ValueError("valor asignado fuera de rango")
    libres = [i for i in range(k) if i not in asignaciones]
    posicion = {indice: c for c, indice in enumerate(libres)}
    salida = []
    for f in generadores:
        g = {}
        for monomio, coef in f.items():
            factor = coef % p
            exponentes = [0] * len(libres)
            for i, exponente in enumerate(monomio):
                if not exponente:
                    continue
                if i in asignaciones:
                    factor = (factor * pow(asignaciones[i], exponente, p)) % p
                else:
                    exponentes[posicion[i]] = exponente
            if factor:
                clave = tuple(exponentes)
                g[clave] = (g.get(clave, 0) + factor) % p
        salida.append(normalizar(g, p))
    return salida, libres


def solucion_completa(asignaciones, libres, solucion, k, p):
    """Reconstruye el vector de ``k`` valores a partir de una especializacion."""
    if solucion is None or len(solucion) != len(libres):
        raise ValueError("solucion incompatible con las variables libres")
    valores = [None] * k
    for indice, valor in asignaciones.items():
        valores[indice] = valor % p
    for posicion, indice in enumerate(libres):
        valores[indice] = solucion[posicion] % p
    if any(valor is None for valor in valores):
        raise ValueError("faltan valores en la solucion")
    return valores


def certificado_unicidad_por_pares(generadores, k, pares, p,
                                   max_pasos=MAX_PASOS_GROEBNER,
                                   limite=200000):
    """Certifica ``dim = 1`` tras fijar la frontera en cada par.

    ``pares`` es una lista de diccionarios ``{indice: valor}``. Para cada uno
    se especializan los generadores, se calcula la dimension exacta del
    cociente de las variables libres y, si es ``1``, se reconstruye la unica
    solucion sobre las ``k`` variables.
    """
    registros = []
    for par in pares:
        if not isinstance(par, dict):
            raise ValueError("par invalido")
        especializados, libres = especializar(generadores, k, par, p)
        certificado = certificado_cociente(
            especializados, len(libres), p, max_pasos, limite)
        unico = (certificado["dimension"] == 1
                 and not certificado["dimension_positiva"])
        registros.append({
            "asignacion": [[i, par[i] % p] for i in sorted(par)],
            "dimension": certificado["dimension"],
            "dimension_positiva": certificado["dimension_positiva"],
            "unico": unico,
            "solucion": (solucion_completa(
                {i: par[i] % p for i in par}, libres,
                certificado["solucion_unica"], k, p)
                if unico else None),
        })
    return registros


__all__ = [
    "LIMITE_VARIABLES_ELIMINACION",
    "certificado_unicidad_por_pares",
    "despermutar_variables",
    "especializar",
    "ideal_eliminacion",
    "permutar_variables",
    "solucion_completa",
]
