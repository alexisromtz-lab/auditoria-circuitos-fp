"""Dimension exacta del algebra cociente ``F_p[x]/I`` (H_ZK_11).

La dimension se certifica de forma *sintactica* a partir de los monomios
principales de una base de Groebner reducida ``G``:

* el ideal es cero-dimensional si y solo si para cada variable existe una
  potencia pura ``x_i^{a_i}`` entre los ``LM(G)`` (criterio de finitud);
* en ese caso los monomios estandar (los no divisibles por ningun ``LM(G)``)
  forman una base de ``F_p[x]/I`` y su numero es la dimension exacta;
* si ``dim = 1`` el cociente es el propio ``F_p``, de modo que el ideal es
  radical y tiene un unico punto en la clausura algebraica, necesariamente
  racional: se certifica ``unico_algebraico_global``;
* si el criterio de finitud falla, el ideal es de dimension positiva y no se
  emite una dimension falsa: se marca ``dimension_positiva``.

No se enumera ``F_p^k`` en ningun punto. Todo es ``int`` exacto, sin ``float``,
sin red y sin reloj.
"""

from .nullstellensatz import (MAX_PASOS_GROEBNER, serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger, constante,
                         divisible, escala, multiplicar, normalizar,
                         reducida, restar, solucion_maximal, sumar,
                         termino_principal, variable)

LIMITE_BASE_ESTANDAR = 200000


def _producto_rango(cotas):
    """Producto cartesiano ``[0, c_0) x ... x [0, c_k)`` en orden lex."""
    if not cotas:
        yield ()
        return
    indices = [0] * len(cotas)
    while True:
        yield tuple(indices)
        i = len(cotas) - 1
        while i >= 0:
            indices[i] += 1
            if indices[i] < cotas[i]:
                break
            indices[i] = 0
            i -= 1
        if i < 0:
            return


def criterio_potencias_puras(G, k, orden="lex"):
    """Cotas ``a_i`` con ``x_i^{a_i} in LM(G)`` o ``None`` si no existe.

    Devuelve la lista de cotas minimas (una por variable). Un ``None`` en la
    posicion ``i`` prueba que el ideal no es cero-dimensional.
    """
    cotas = [None] * k
    for g in G:
        if not g:
            continue
        lm = termino_principal(g, orden)[0]
        soporte = [i for i, exponente in enumerate(lm) if exponente]
        if len(soporte) == 1:
            i = soporte[0]
            if cotas[i] is None or lm[i] < cotas[i]:
                cotas[i] = lm[i]
    return cotas


def base_estandar(G, k, p, limite=LIMITE_BASE_ESTANDAR, orden="lex"):
    """Monimios estandar de ``F_p[x]/I`` o ``None`` si es positivo-dimensional.

    ``G`` debe ser una base de Groebner (idealmente reducida). El resultado se
    devuelve como lista de listas de exponentes en orden lexicografico. La
    ``orden`` monomial debe coincidir con aquella en la que ``G`` es base de
    Groebner.
    """
    cotas = criterio_potencias_puras(G, k, orden)
    if any(cota is None for cota in cotas):
        return None
    total = 1
    for cota in cotas:
        total *= cota
    if total > limite:
        raise PresupuestoAgotado(
            "la base estandar excede %d monomios" % limite)
    principales = [termino_principal(g, orden)[0] for g in G if g]
    base = []
    for exponentes in _producto_rango(cotas):
        if not any(divisible(exponentes, lm) for lm in principales):
            base.append(list(exponentes))
    return base


def _es_uno(f, k):
    return f == {(0,) * k: 1}


def certificado_cociente(generadores, k, p,
                         max_pasos=MAX_PASOS_GROEBNER,
                         limite=LIMITE_BASE_ESTANDAR):
    """Certificado completo de la dimension de ``F_p[x]/I``.

    Incluye generadores, base de Groebner reducida, monomios principales,
    criterio de finitud, base estandar y, cuando ``dim = 1``, la solucion
    unica y la marca ``unico_algebraico_global``.
    """
    generadores = [normalizar(f, p) for f in generadores]
    G = buchberger(generadores, p, max_pasos)
    R = reducida(G, p)
    principales = [termino_principal(g)[0] for g in R if g]
    uno = any(_es_uno(g, k) for g in R)
    cotas = criterio_potencias_puras(R, k)

    resultado = {
        "metodo": "dimension_cociente_groebner",
        "k": k,
        "max_pasos": max_pasos,
        "limite_base": limite,
        "generadores": serializar_sistema(generadores),
        "base_reducida": serializar_sistema(R),
        "monomios_principales": [list(lm) for lm in principales],
        "criterio_potencias_puras": cotas,
    }

    if uno:
        resultado.update({
            "finito": True,
            "dimension_positiva": False,
            "dimension": 0,
            "base_estandar": [],
            "uno_en_ideal": True,
            "unico_algebraico_global": False,
            "solucion_unica": None,
        })
        return resultado

    base = base_estandar(R, k, p, limite)
    finito = base is not None
    resultado.update({
        "finito": finito,
        "dimension_positiva": not finito,
        "dimension": len(base) if finito else None,
        "base_estandar": base,
        "uno_en_ideal": False,
        "unico_algebraico_global": bool(finito and len(base) == 1),
        "solucion_unica": (solucion_maximal(R, k, p)
                           if finito and len(base) == 1 else None),
    })
    return resultado


def _generadores_con_publico(circuito, publico_fijo, orden):
    """Ideal de restricciones privadas con un vector publico explicito."""
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    k = len(orden)
    if len(publico_fijo) != n_pub:
        raise ValueError("el vector publico no coincide con n_pub")
    for valor in publico_fijo:
        if not isinstance(valor, int) or isinstance(valor, bool):
            raise ValueError("vector publico no entero")
    posicion = {indice: i for i, indice in enumerate(orden)}

    def lineal(coeficientes):
        termino_constante = sum(
            coeficientes[j] * publico_fijo[j] for j in range(n_pub)) % p
        f = constante(termino_constante, k, p)
        for indice in orden:
            coef = coeficientes[indice] % p
            if coef:
                f = sumar(
                    f, escala(variable(posicion[indice], k), coef, p), p)
        return f

    generadores = []
    for restriccion in circuito["restricciones"]:
        a = lineal(restriccion["A"])
        b = lineal(restriccion["B"])
        c = lineal(restriccion["C"])
        f = normalizar(restar(multiplicar(a, b, p), c, p), p)
        if f:
            generadores.append(f)
    return generadores


def auditar_cociente(circuito, publicos, max_pasos=MAX_PASOS_GROEBNER,
                     limite=LIMITE_BASE_ESTANDAR):
    """Audita una lista de vectores publicos contra el cociente privado.

    Para cada vector publico se fija el ideal de las restricciones privadas y
    se calcula su certificado de dimension. La salida es determinista.
    """
    n_pub = circuito["n_pub"]
    orden = list(range(n_pub, circuito["n_vars"]))
    k = len(orden)
    chequeos = []
    for publico_fijo in publicos:
        if len(publico_fijo) != n_pub:
            raise ValueError("vector publico de longitud incorrecta")
        generadores = _generadores_con_publico(
            circuito, publico_fijo, orden)
        certificado = certificado_cociente(
            generadores, k, circuito["p"], max_pasos, limite)
        chequeos.append({
            "publico_fijo": list(publico_fijo),
            "orden": orden,
            "certificado": certificado,
        })
    return {
        "metodo": "dimension_cociente_groebner",
        "n_pub": n_pub,
        "orden": orden,
        "chequeos": chequeos,
    }


__all__ = [
    "LIMITE_BASE_ESTANDAR",
    "auditar_cociente",
    "base_estandar",
    "certificado_cociente",
    "criterio_potencias_puras",
]
