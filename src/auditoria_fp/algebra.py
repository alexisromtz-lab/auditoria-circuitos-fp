"""Certificados algebraicos sobre F_p: Groebner, unicidad y curvas.

Este modulo separa tres certificados nuevos de los de ``v0.1.0``:

* ``unico_algebraico``: la base de Groebner reducida es ``[x_i - a_i]``.
* ``unico_aritmetico_fp``: el eliminante tiene una sola raiz en ``F_p``
  aunque su grado algebraico sea mayor; se resuelve por sustitucion.
* ``colision`` por ``eliminacion_curva``: se corta una variedad de dimension
  positiva con una ecuacion lineal y se extraen raices exactas.

Ningun certificado usa ``float``, red, reloj ni enumeracion de ``F_p^k``.
"""

from .aritmetica import producto_punto, resolver
from .polinomios import (PresupuestoAgotado, buchberger, constante,
                         dimension_cociente, dividir, es_groebner,
                         es_reducida, escala, gcd_con_xp_x,
                         multiplicar, normalizar, raices_fp, restar,
                         solucion_maximal, sumar, termino_principal,
                         univariada, variable)
from .r1cs import (dimension_tangente, es_valido, jacobiano_privado,
                   publico, validar_circuito)

MAX_PASOS_GROEBNER = 20000


def _construir_generadores(circuito, publico_fijo, orden):
    """Ideal de las restricciones privadas con el publico fijado.

    ``orden`` es la lista de indices de variables privadas en el orden del
    anillo polinomial: el primero es el mayor para ``lex`` y el ultimo es la
    variable que se elimina.
    """
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    k = len(orden)
    posicion = {indice: i for i, indice in enumerate(orden)}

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


def _serializar_polinomio(f):
    return [[list(monomio), coef] for monomio, coef in sorted(f.items())]


def _serializar_base(G):
    return [_serializar_polinomio(g) for g in G]


def _sustituir(generadores, posicion, valor, p):
    """Sustituye ``x_posicion = valor`` y elimina esa variable."""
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


def _eliminante(G, variable_objetivo):
    candidatos = []
    for g in G:
        coefs = univariada(g, variable_objetivo, len(termino_principal(g)[0]))
        if coefs and len(coefs) > 1:
            candidatos.append(coefs)
    if not candidatos:
        return None
    return min(candidatos, key=len)


def _resolver_eliminando(generadores, k, p, permitir_multiples):
    """Resuelve por eliminacion triangular. Devuelve valores en orden del anillo."""
    if k == 0:
        return []
    G = buchberger(generadores, p, MAX_PASOS_GROEBNER)
    if not G:
        return None
    solucion = solucion_maximal(G, k, p)
    if solucion is not None:
        return solucion
    eliminante = _eliminante(G, k - 1)
    if eliminante is None:
        return None
    raices = raices_fp(eliminante, p)
    if not raices:
        return None
    if not permitir_multiples and len(raices) != 1:
        return None
    for raiz in raices:
        nuevos = _sustituir(generadores, k - 1, raiz, p)
        resto = _resolver_eliminando(nuevos, k - 1, p, permitir_multiples)
        if resto is not None:
            return resto + [raiz]
    return None


def _privadas_desde_orden(circuito, w, orden):
    return [w[indice] % circuito["p"] for indice in orden]


def certificado_ideal_nulo(circuito, w):
    """Si todas las restricciones son el polinomio cero, hay colision trivial."""
    validar_circuito(circuito)
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    n = circuito["n_vars"]
    k = n - n_pub
    if k == 0:
        return None
    publico_fijo = publico(circuito, w)
    generadores = _construir_generadores(
        circuito, publico_fijo, list(range(n_pub, n)))
    if any(generadores):
        return None
    testigo = list(w)
    indice = n_pub
    testigo[indice] = (testigo[indice] + 1) % p
    if not es_valido(circuito, testigo):
        return None
    if publico(circuito, testigo) != publico_fijo:
        return None
    _, dimension = dimension_tangente(circuito, w)
    return {
        "nivel": "colision",
        "metodo": "ideal_nulo",
        "alcance": "privadas_libres",
        "dimension_tangente": dimension,
        "variables_privadas": k,
        "testigo_base": list(w),
        "testigo_colision": testigo,
        "variables_libres": list(range(n_pub, n)),
        "soluciones": None,
    }


def certificado_unico(circuito, w, orden):
    """Certifica unicidad algebraica si la base reducida es ``[x_i - a_i]``."""
    validar_circuito(circuito)
    p = circuito["p"]
    k = len(orden)
    publico_fijo = publico(circuito, w)
    generadores = _construir_generadores(circuito, publico_fijo, orden)
    if not generadores:
        return None
    G = buchberger(generadores, p, MAX_PASOS_GROEBNER)
    if not G or not es_groebner(G, p) or not es_reducida(G, p):
        return None
    solucion = solucion_maximal(G, k, p)
    if solucion is None:
        return None
    if solucion != _privadas_desde_orden(circuito, w, orden):
        return None
    return {
        "nivel": "unico_algebraico",
        "metodo": "groebner_lex",
        "alcance": "todo_F_p_k_sin_enumerar",
        "dimension_tangente": dimension_tangente(circuito, w)[1],
        "dimension_algebraica": 1,
        "soluciones_fp": 1,
        "variables_privadas": k,
        "base_groebner": _serializar_base(G),
        "solucion_unica": solucion,
        "certificado": {
            "base_es_groebner": True,
            "base_reducida": True,
            "ideal_maximal": True,
        },
    }


def certificado_aritmetico(circuito, w, orden):
    """Certifica unicidad sobre ``F_p`` aunque haya varias raices algebraicas."""
    validar_circuito(circuito)
    p = circuito["p"]
    k = len(orden)
    publico_fijo = publico(circuito, w)
    generadores = _construir_generadores(circuito, publico_fijo, orden)
    if not generadores:
        return None
    G = buchberger(generadores, p, MAX_PASOS_GROEBNER)
    if not G or not es_groebner(G, p) or not es_reducida(G, p):
        return None
    dimension = dimension_cociente(G, k, p)
    if dimension is None or dimension < 2:
        return None
    eliminante = _eliminante(G, k - 1)
    if eliminante is None:
        return None
    h = gcd_con_xp_x(eliminante, p)
    raices = raices_fp(eliminante, p)
    if len(raices) != 1:
        return None
    solucion = _resolver_eliminando(generadores, k, p, False)
    if solucion is None:
        return None
    if solucion != _privadas_desde_orden(circuito, w, orden):
        return None
    return {
        "nivel": "unico_aritmetico_fp",
        "metodo": "eliminacion_triangular",
        "alcance": "todo_F_p_k_sin_enumerar",
        "dimension_tangente": dimension_tangente(circuito, w)[1],
        "dimension_algebraica": dimension,
        "soluciones_fp": 1,
        "variables_privadas": k,
        "variable_eliminada": orden[-1],
        "base_groebner": _serializar_base(G),
        "eliminante": eliminante,
        "gcd_con_xp_x": h,
        "raiz_fp": raices[0],
        "solucion_fp": solucion,
        "certificado": {
            "base_es_groebner": True,
            "base_reducida": True,
            "eliminante_unico_en_fp": True,
        },
    }


def _direcciones_tangentes(circuito, w):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    n_priv = circuito["n_vars"] - n_pub
    J = jacobiano_privado(circuito, w)
    if not J:
        return []
    solucion = resolver(J, [0] * len(J), p)
    if solucion is None:
        return []
    _, base, _ = solucion
    candidatas = [list(v) for v in base]
    for i in range(len(base)):
        for j in range(i + 1, len(base)):
            candidatas.append([(base[i][k] + base[j][k]) % p
                               for k in range(n_priv)])
    resultado = []
    for direccion in candidatas:
        completa = [0] * n_pub + direccion
        segundo = 0
        for r in circuito["restricciones"]:
            a = producto_punto(r["A"], completa, p)
            b = producto_punto(r["B"], completa, p)
            segundo = (a * b) % p
            if segundo:
                break
        resultado.append({"direccion": completa, "segundo_orden": segundo})
    return resultado


def certificado_colision_curva(circuito, w, orden, corte_pos, corte_valor,
                               objetivo_pos):
    """Corta la variedad con ``x_corte = valor`` y extrae una colision."""
    validar_circuito(circuito)
    p = circuito["p"]
    k = len(orden)
    publico_fijo = publico(circuito, w)
    generadores = _construir_generadores(circuito, publico_fijo, orden)
    if not generadores:
        return None
    corte = restar(variable(corte_pos, k),
                   constante(corte_valor, k, p), p)
    aumentados = generadores + [corte]
    G = buchberger(aumentados, p, MAX_PASOS_GROEBNER)
    if not G:
        return None
    eliminante = _eliminante(G, objetivo_pos)
    if eliminante is None:
        return None
    raices = raices_fp(eliminante, p)
    if not raices:
        return None
    solucion = _resolver_eliminando(aumentados, k, p, True)
    if solucion is None:
        return None
    testigo = list(w)
    for posicion, indice in enumerate(orden):
        testigo[indice] = solucion[posicion] % p
    if not es_valido(circuito, testigo):
        return None
    if publico(circuito, testigo) != publico_fijo:
        return None
    if testigo == list(w):
        return None
    _, dimension = dimension_tangente(circuito, w)
    direcciones = _direcciones_tangentes(circuito, w)
    return {
        "nivel": "colision",
        "metodo": "eliminacion_curva",
        "alcance": "variedad_positiva_cortada",
        "dimension_tangente": dimension,
        "variables_privadas": k,
        "base_groebner_corte": _serializar_base(G),
        "corte": {"variable": orden[corte_pos], "posicion": corte_pos,
                  "valor": corte_valor % p},
        "variable_eliminada": orden[objetivo_pos],
        "polinomio_eliminante": eliminante,
        "raices_fp": raices,
        "solucion_corte": solucion,
        "testigo_base": list(w),
        "testigo_colision": testigo,
        "direcciones_tangentes_probadas": direcciones,
    }


def verificar_generadores_reducen(circuito, publico_fijo, orden, G, p):
    """Comprueba que los generadores del circuito reducen a cero modulo ``G``."""
    generadores = _construir_generadores(circuito, publico_fijo, orden)
    for f in generadores:
        _, resto = dividir(f, G, p)
        if resto:
            return False
    return True


def certificar_caso(caso):
    """Despacha el certificado declarado por una entrada de ``casos.py``."""
    circuito = caso["circuito"]
    testigo = circuito["witness"]
    metodo = caso["metodo"]
    if metodo == "unico_groebner":
        return certificado_unico(circuito, testigo, caso["orden"])
    if metodo == "unico_aritmetico":
        return certificado_aritmetico(circuito, testigo, caso["orden"])
    if metodo == "ideal_nulo":
        return certificado_ideal_nulo(circuito, testigo)
    if metodo == "colision_curva":
        return certificado_colision_curva(
            circuito, testigo, caso["orden"], caso["corte_pos"],
            caso["corte_valor"], caso["objetivo_pos"])
    raise ValueError("metodo algebraico desconocido: %r" % (metodo,))
