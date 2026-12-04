"""Certificados de insatisfacibilidad por Nullstellensatz efectivo.

El objetivo de H_ZK_7 es certificar ``1 in I`` sin que el auditor tenga que
volver a ejecutar Buchberger: el recibo lleva generadores ``f_i`` y
cofactores ``h_i``, y la comprobacion directa es ``sum_i h_i f_i = 1``.

Se distinguen estados mutuamente excluyentes:

* ``insatisfacible_clausura``: la base reducida contiene ``1`` y la
  identidad de cofactores se verifica.
* ``sin_solucion_fp_sin_certificado``: no hay raiz en ``F_p``, pero la base
  reducida no es ``[1]``; no existe certificado de Nullstellensatz, como en
  ``x^2 - 2`` sobre ``F_101``.
* ``presupuesto_agotado``: Buchberger no cerro dentro del limite
  deterministico; no se emite un falso negativo.
* ``satisfacible`` / ``indeterminado``: controles honestos para los casos
  que no son de insatisfacibilidad o que no se pueden decidir con el
  presupuesto actual.

Ninguna rutina usa ``float``, red, reloj ni enumeracion de ``F_p^k``.
"""

from .aritmetica import es_primo
from .polinomios import (PresupuestoAgotado, buchberger, buchberger_con_filas,
                         constante, dimension_cociente, escala, multiplicar,
                         normalizar, raices_fp, restar, sumar,
                         termino_principal, univariada, variable)
from .r1cs import publico, validar_circuito

MAX_PASOS_GROEBNER = 20000
LIMITE_SOLUCIONES = 10000


def serializar_polinomio(f):
    return [[list(monomio), coef] for monomio, coef in sorted(f.items())]


def serializar_sistema(generadores):
    return [serializar_polinomio(f) for f in generadores]


def deserializar_polinomio(datos, p=None):
    if not isinstance(datos, list):
        raise ValueError("polinomio invalido")
    f = {}
    for termino in datos:
        if (not isinstance(termino, list) or len(termino) != 2
                or not isinstance(termino[0], list)
                or not isinstance(termino[1], int)
                or isinstance(termino[1], bool)):
            raise ValueError("termino invalido")
        monomio = tuple(termino[0])
        if any(not isinstance(e, int) or isinstance(e, bool) or e < 0
               for e in monomio):
            raise ValueError("exponente invalido")
        coef = termino[1]
        if p is not None and not 0 <= coef < p:
            raise ValueError("coeficiente fuera de rango")
        f[monomio] = coef
    return f


def deserializar_sistema(datos, p=None):
    if not isinstance(datos, list):
        raise ValueError("sistema invalido")
    return [deserializar_polinomio(f, p) for f in datos]


def _dimension_sistema(generadores):
    for f in generadores:
        if f:
            return len(next(iter(f)))
    return 0


def _es_uno(f, k):
    return f == {(0,) * k: 1}


def verificar_identidad(generadores, cofactores, p):
    """Comprueba estrictamente ``sum_i h_i f_i = 1`` sobre ``F_p``.

    Exige igual longitud positiva, dimension uniforme en todos los monomios,
    coeficientes ya reducidos en ``[0, p-1]`` y campo primo. Lanza
    ``ValueError`` si la estructura es invalida y devuelve ``True`` o
    ``False`` segun la identidad.
    """
    if not isinstance(p, int) or isinstance(p, bool) or not es_primo(p):
        raise ValueError("p debe ser primo")
    if not isinstance(generadores, list) or not isinstance(cofactores, list):
        raise ValueError("generadores y cofactores deben ser listas")
    if len(generadores) != len(cofactores) or not generadores:
        raise ValueError("generadores y cofactores deben tener igual longitud")
    k = None
    for f in list(generadores) + list(cofactores):
        if not isinstance(f, dict):
            raise ValueError("polinomio invalido")
        for monomio, coef in f.items():
            if not isinstance(monomio, tuple):
                raise ValueError("monomio invalido")
            if k is None:
                k = len(monomio)
            elif len(monomio) != k:
                raise ValueError("dimensiones incompatibles")
            if (not isinstance(coef, int) or isinstance(coef, bool)
                    or coef < 0 or coef >= p):
                raise ValueError("coeficiente fuera de rango")
    if k is None:
        k = 0
    total = {}
    for f, h in zip(generadores, cofactores):
        total = sumar(total, multiplicar(f, h, p), p)
    return total == constante(1, k, p)


def _eliminante(G, variable_objetivo):
    candidatos = []
    for g in G:
        coefs = univariada(g, variable_objetivo, len(termino_principal(g)[0]))
        if coefs and len(coefs) > 1:
            candidatos.append(coefs)
    if not candidatos:
        return None
    return min(candidatos, key=len)


def _sustituir(generadores, posicion, valor, p):
    nuevos = []
    for f in generadores:
        g = {}
        for monomio, coef in f.items():
            exponente = monomio[posicion]
            resto = monomio[:posicion] + monomio[posicion + 1:]
            g[resto] = (g.get(resto, 0)
                        + coef * pow(valor, exponente, p)) % p
        g = {m: c for m, c in g.items() if c}
        if g:
            nuevos.append(g)
    return nuevos


def _soluciones_fp(generadores, k, p, limite=LIMITE_SOLUCIONES):
    """Todas las soluciones en ``F_p^k`` por eliminacion triangular.

    Devuelve ``None`` si no puede decidir (ideal no cero-dimensional o
    demasiadas soluciones). Una lista vacia es una prueba de ausencia de
    raices en ``F_p``.
    """
    G = buchberger(generadores, p, MAX_PASOS_GROEBNER)
    if any(_es_uno(g, k) for g in G):
        return []
    if k == 0:
        return [[]]
    eliminante = _eliminante(G, k - 1)
    if eliminante is None:
        return None
    raices = raices_fp(eliminante, p)
    soluciones = []
    for raiz in raices:
        nuevos = _sustituir(generadores, k - 1, raiz, p)
        resto = _soluciones_fp(nuevos, k - 1, p, limite)
        if resto is None:
            return None
        for solucion in resto:
            soluciones.append(solucion + [raiz])
            if len(soluciones) > limite:
                return None
    return soluciones


def _resultado(estado, k, max_pasos, base=None, cofactores=None,
               identidad=None, dimension=None, soluciones=None):
    return {
        "estado": estado,
        "dimension": k,
        "max_pasos": max_pasos,
        "base_reducida": (serializar_sistema(base)
                          if base is not None else None),
        "cofactores": (serializar_sistema(cofactores)
                       if cofactores is not None else None),
        "identidad_verificada": identidad,
        "dimension_cociente": dimension,
        "soluciones_fp": soluciones,
    }


def certificado_unitario(generadores, p, max_pasos=MAX_PASOS_GROEBNER):
    """Certifica el estado del ideal generado por ``generadores``."""
    if not isinstance(p, int) or isinstance(p, bool) or not es_primo(p):
        raise ValueError("p debe ser primo")
    generadores = [normalizar(f, p) for f in generadores]
    k = _dimension_sistema(generadores)
    try:
        G, filas = buchberger_con_filas(generadores, p, max_pasos)
    except PresupuestoAgotado:
        return _resultado("presupuesto_agotado", k, max_pasos)
    if any(_es_uno(g, k) for g in G):
        indice = next(i for i, g in enumerate(G) if _es_uno(g, k))
        cofactores = filas[indice]
        if not verificar_identidad(generadores, cofactores, p):
            raise ValueError("el cofactor no reconstruye la identidad")
        return _resultado("insatisfacible_clausura", k, max_pasos,
                          base=G, cofactores=cofactores, identidad=True,
                          dimension=0, soluciones=[])
    dimension = dimension_cociente(G, k, p)
    if dimension is None:
        return _resultado("indeterminado", k, max_pasos, base=G)
    try:
        soluciones = _soluciones_fp(generadores, k, p)
    except PresupuestoAgotado:
        return _resultado("presupuesto_agotado", k, max_pasos)
    if soluciones is None:
        return _resultado("indeterminado", k, max_pasos, base=G,
                          dimension=dimension)
    if not soluciones:
        return _resultado("sin_solucion_fp_sin_certificado", k, max_pasos,
                          base=G, dimension=dimension, soluciones=[])
    return _resultado("satisfacible", k, max_pasos, base=G,
                      dimension=dimension, soluciones=soluciones)


def generadores_privados(circuito, orden):
    """Ideal de las restricciones privadas con el publico fijado."""
    validar_circuito(circuito)
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    k = len(orden)
    posicion = {indice: i for i, indice in enumerate(orden)}
    publico_fijo = publico(circuito, circuito["witness"])

    def lineal(coeficientes):
        termino_constante = sum(
            coeficientes[j] * publico_fijo[j] for j in range(n_pub)) % p
        f = constante(termino_constante, k, p)
        for indice in orden:
            coef = coeficientes[indice] % p
            if coef:
                f = sumar(f, escala(variable(posicion[indice], k), coef, p), p)
        return f

    generadores = []
    for restriccion in circuito["restricciones"]:
        a = lineal(restriccion["A"])
        b = lineal(restriccion["B"])
        c = lineal(restriccion["C"])
        f = restar(multiplicar(a, b, p), c, p)
        if f:
            generadores.append(normalizar(f, p))
    return generadores


def certificado_circuito(circuito, orden, max_pasos=MAX_PASOS_GROEBNER):
    """Certificado de insatisfacibilidad de un R1CS con publico fijado."""
    generadores = generadores_privados(circuito, orden)
    return certificado_unitario(generadores, circuito["p"], max_pasos)
