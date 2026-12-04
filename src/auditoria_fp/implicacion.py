"""Certificados efectivos de pertenencia al ideal y al radical (H_ZK_8).

Dado un ideal ``I = <f_1, ..., f_m>`` de ``F_p[x_1, ..., x_k]`` y un
polinomio objetivo ``g``, se distinguen cuatro estados:

* ``implicado_ideal``: se exhiben cofactores ``h_i`` con
  ``g = sum_i h_i f_i``. El auditor lo comprueba multiplicando y sumando.
* ``implicado_radical``: ``g`` no esta en ``I`` pero si en ``sqrt(I)``. Se
  exhibe el testigo de Rabinowitsch en ``F_p[x_1, ..., x_k, t]``:
  ``1 = sum_i h_i f_i + h_t (1 - t g)``.
* ``no_implicado``: se exhibe un punto ``w`` con ``f_i(w) = 0`` para todo
  ``i`` y ``g(w) != 0``. Ese punto prueba ``g`` no pertenece a ``sqrt(I)``.
* ``presupuesto_agotado``: Buchberger no cerro dentro del limite
  deterministico; no se emite un falso positivo ni un falso negativo.

``no_decidido`` queda como salida honesta cuando no hay certificado y no se
encuentra contraejemplo en ``F_p``.

Ninguna rutina usa ``float``, red, reloj ni enumeracion de ``F_p^k`` salvo
la busqueda acotada y declarada de un contraejemplo.
"""

from itertools import product

from .aritmetica import es_primo
from .nullstellensatz import (_dimension_sistema, _soluciones_fp,
                              serializar_polinomio, serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger_con_filas, constante,
                         dividir, multiplicar, normalizar, restar, sumar,
                         variable)

MAX_PASOS_GROEBNER = 20000
LIMITE_CONTRAEJEMPLO = 200000


def _dimension(polys):
    """Dimension uniforme de una lista de polinomios."""
    for f in polys:
        if f:
            return len(next(iter(f)))
    return 0


def evaluar(f, punto, p):
    """Evalua un polinomio multivariado sobre ``F_p`` sin usar ``float``."""
    acc = 0
    for monomio, coef in f.items():
        termino = coef % p
        for valor, exponente in zip(punto, monomio):
            if exponente:
                termino = (termino * pow(valor, exponente, p)) % p
        acc = (acc + termino) % p
    return acc


def verificar_combinacion(generadores, cofactores, objetivo, p):
    """Comprueba ``sum_i h_i f_i = g`` con validacion estructural estricta.

    Exige campo primo, igual longitud positiva, dimension uniforme,
    coeficientes reducidos en ``[0, p-1]`` y objetivos bien formados. Lanza
    ``ValueError`` si la estructura es invalida.
    """
    if not isinstance(p, int) or isinstance(p, bool) or not es_primo(p):
        raise ValueError("p debe ser primo")
    if not isinstance(generadores, list) or not isinstance(cofactores, list):
        raise ValueError("generadores y cofactores deben ser listas")
    if len(generadores) != len(cofactores) or not generadores:
        raise ValueError("generadores y cofactores deben tener igual longitud")
    if not isinstance(objetivo, dict):
        raise ValueError("objetivo invalido")
    k = None
    for f in list(generadores) + list(cofactores) + [objetivo]:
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
    total = {}
    for f, h in zip(generadores, cofactores):
        total = sumar(total, multiplicar(f, h, p), p)
    return total == normalizar(objetivo, p)


def _elevar(f):
    """Anade una variable ``t`` con exponente cero a cada monomio."""
    return {monomio + (0,): coef for monomio, coef in f.items()}


def _extension_rabinowitsch(generadores, objetivo, p):
    """Ideal ``I + (1 - t g)`` en ``F_p[x, t]``."""
    k = _dimension(generadores + [objetivo])
    n = k + 1
    elevados = [_elevar(f) for f in generadores]
    g = _elevar(objetivo)
    t = variable(k, n)
    uno = constante(1, n, p)
    rabinowitsch = restar(uno, multiplicar(t, g, p), p)
    return elevados + [rabinowitsch], n


def _contraejemplo(generadores, objetivo, k, p):
    """Punto ``w`` con ``f_i(w) = 0`` y ``g(w) != 0``, si existe."""
    soluciones = _soluciones_fp(generadores, k, p)
    if soluciones is not None:
        for w in soluciones:
            if evaluar(objetivo, w, p) != 0:
                return list(w)
        return None
    if p ** k > LIMITE_CONTRAEJEMPLO:
        return None
    for punto in product(range(p), repeat=k):
        if all(evaluar(f, list(punto), p) == 0 for f in generadores):
            if evaluar(objetivo, list(punto), p) != 0:
                return list(punto)
    return None


def _resultado(estado, k, max_pasos, base=None, cofactores=None,
               cofactor_rabinowitsch=None, identidad=None, tipo=None,
               testigo=None, valor_objetivo=None, dimension_extension=None):
    return {
        "estado": estado,
        "dimension": k,
        "dimension_extension": dimension_extension,
        "max_pasos": max_pasos,
        "tipo_certificado": tipo,
        "base_reducida": (serializar_sistema(base)
                          if base is not None else None),
        "cofactores": (serializar_sistema(cofactores)
                       if cofactores is not None else None),
        "cofactor_rabinowitsch": (
            serializar_polinomio(cofactor_rabinowitsch)
            if cofactor_rabinowitsch is not None else None),
        "identidad_verificada": identidad,
        "testigo": testigo,
        "valor_objetivo": valor_objetivo,
    }


def certificado_membresia(generadores, objetivo, p,
                          max_pasos=MAX_PASOS_GROEBNER, testigo=None):
    """Certifica la relacion algebraica entre ``I`` y ``g``.

    El orden de decision es determinista: primero pertenencia exacta al
    ideal, despues un contraejemplo explicito si se aporta (por ejemplo, el
    testigo de una colision ya exhibida) y, si no, pertenencia al radical
    por Rabinowitsch. Cuando no hay certificado, se busca un contraejemplo
    en ``F_p`` dentro de la cota declarada.

    Un ``testigo`` explicito solo se acepta si anula todos los generadores y
    no anula el objetivo; en ese caso refuta ``g`` en ``sqrt(I)`` sin
    enumerar el campo ni ejecutar Buchberger adicional.
    """
    if not isinstance(p, int) or isinstance(p, bool) or not es_primo(p):
        raise ValueError("p debe ser primo")
    generadores = [normalizar(f, p) for f in generadores]
    objetivo = normalizar(objetivo, p)
    k = _dimension(generadores + [objetivo])

    if not objetivo:
        cofactores = [{} for _ in generadores]
        if not verificar_combinacion(generadores, cofactores, objetivo, p):
            raise ValueError("el objetivo nulo no reconstruye")
        return _resultado("implicado_ideal", k, max_pasos,
                          cofactores=cofactores, identidad=True,
                          tipo="ideal")

    try:
        G, filas = buchberger_con_filas(generadores, p, max_pasos)
    except PresupuestoAgotado:
        return _resultado("presupuesto_agotado", k, max_pasos)

    if G:
        cocientes, resto = dividir(objetivo, G, p)
    else:
        cocientes, resto = [], objetivo

    if not resto:
        cofactores = [{} for _ in generadores]
        for j, cociente in enumerate(cocientes):
            if cociente:
                for i in range(len(generadores)):
                    cofactores[i] = sumar(
                        cofactores[i],
                        multiplicar(cociente, filas[j][i], p), p)
        if not verificar_combinacion(generadores, cofactores, objetivo, p):
            raise ValueError("el cofactor no reconstruye la identidad")
        return _resultado("implicado_ideal", k, max_pasos, base=G,
                          cofactores=cofactores, identidad=True,
                          tipo="ideal")

    if testigo is not None:
        if (not isinstance(testigo, (list, tuple))
                or len(testigo) != k
                or not all(isinstance(x, int) and not isinstance(x, bool)
                           and 0 <= x < p for x in testigo)):
            raise ValueError("el testigo explicito no pertenece a F_p^k")
        punto = list(testigo)
        if any(evaluar(f, punto, p) != 0 for f in generadores):
            raise ValueError("el testigo explicito no anula el ideal")
        valor = evaluar(objetivo, punto, p)
        if valor == 0:
            raise ValueError("el testigo explicito no refuta el objetivo")
        return _resultado("no_implicado", k, max_pasos, testigo=punto,
                          valor_objetivo=valor, identidad=False,
                          tipo="evaluacion")

    try:
        extension, n = _extension_rabinowitsch(generadores, objetivo, p)
        Gext, filasext = buchberger_con_filas(extension, p, max_pasos)
    except PresupuestoAgotado:
        return _resultado("presupuesto_agotado", k, max_pasos)

    uno = constante(1, n, p)
    if any(g == uno for g in Gext):
        indice = next(i for i, g in enumerate(Gext) if g == uno)
        fila = filasext[indice]
        m = len(generadores)
        cofactores = fila[:m]
        cofactor_rab = fila[m]
        if not verificar_combinacion(extension, fila, uno, p):
            raise ValueError("el testigo de Rabinowitsch no reconstruye")
        return _resultado("implicado_radical", k, max_pasos, base=Gext,
                          cofactores=cofactores,
                          cofactor_rabinowitsch=cofactor_rab,
                          identidad=True, tipo="rabinowitsch",
                          dimension_extension=n)

    try:
        testigo = _contraejemplo(generadores, objetivo, k, p)
    except PresupuestoAgotado:
        return _resultado("presupuesto_agotado", k, max_pasos)

    if testigo is not None:
        valor = evaluar(objetivo, testigo, p)
        if valor == 0:
            raise ValueError("el contraejemplo no separa el objetivo")
        return _resultado("no_implicado", k, max_pasos, testigo=testigo,
                          valor_objetivo=valor, identidad=False,
                          tipo="evaluacion")

    return _resultado("no_decidido", k, max_pasos)
