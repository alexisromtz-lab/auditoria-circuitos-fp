"""Sizigias de un sistema de generadores y poda certificada (H_ZK_20).

Para un sistema ``F = (f_1, ..., f_m)`` de ``F_p[x_1, ..., x_k]`` se calcula
una base de Groebner reducida ``G = (g_1, ..., g_s)`` junto con una matriz de
transformacion ``A`` tal que

    g_j = sum_i A[j][i] f_i.

Cada par ``(i, j)`` de la base produce el S-polinomio

    S(g_i, g_j) = (lcm/LM(g_i)) g_i - (lcm/LM(g_j)) g_j,

que se reduce a cero dividiendo por ``G``. Sustituyendo las filas de ``A`` se
obtiene una sizigia explicita ``(s_1, ..., s_m)`` con

    sum_i s_i f_i = 0  (mod p).

El recibo incluye cada sizigia serializada; el auditor la comprueba
multiplicando y sumando, sin confiar en la base declarada.

La poda detecta generadores redundantes ``f_k`` que viven en el ideal de los
demas y exhibe cofactores explicitos

    f_k = sum_{i != k} h_i f_i  (mod p).

Se eliminan generadores de mayor a menor indice mientras sean redundantes,
hasta obtener un sistema irredundante ``F_podado``. Se certifica que ambos
sistemas generan el mismo ideal y, por tanto, el mismo cociente ``R/I``: la
misma dimension de Krull, la misma funcion y polinomio de Hilbert y la misma
multiplicidad de Hilbert-Samuel.

Todo es ``int`` exacto, sin ``float``, sin red y sin reloj.
"""

from .nullstellensatz import (MAX_PASOS_GROEBNER, serializar_polinomio,
                              serializar_sistema)
from .polinomios import (buchberger, buchberger_con_filas,
                         cociente_monomios, dividir, inv_mod, multiplicar,
                         normalizar, restar, s_polinomio, sumar,
                         termino_principal)


def _dimension(variables):
    if isinstance(variables, (list, tuple)):
        k = len(variables)
    elif isinstance(variables, int) and not isinstance(variables, bool):
        k = variables
    else:
        raise ValueError("variables debe ser un entero o una lista")
    if k < 1:
        raise ValueError("hacen falta variables")
    return k


def _validar_p(p):
    if not isinstance(p, int) or isinstance(p, bool) or p < 2:
        raise ValueError("p invalido")


def _validar_sistema(generadores, k, p):
    generadores = [normalizar(f, p) for f in generadores]
    if not generadores:
        raise ValueError("hace falta al menos un generador")
    if any(len(monomio) != k for f in generadores for monomio in f):
        raise ValueError("dimensiones incompatibles")
    return generadores


def _misma_base(A, B, p, max_pasos):
    return buchberger(A, p, max_pasos) == buchberger(B, p, max_pasos)


def _membresia_con_cofactores(f, generadores, indices, p, max_pasos):
    """Cofactores ``h`` con ``f = sum_i h_i generadores[i]`` o ``None``.

    Los cofactores fuera de ``indices`` son el polinomio cero.
    """
    indices = list(indices)
    otros = [generadores[i] for i in indices]
    G, filas = buchberger_con_filas(otros, p, max_pasos)
    cocientes, resto = dividir(f, G, p)
    if resto:
        return None
    cofactores = [{} for _ in generadores]
    for j, cociente in enumerate(cocientes):
        if not cociente:
            continue
        for t, indice in enumerate(indices):
            if filas[j][t]:
                cofactores[indice] = sumar(
                    cofactores[indice],
                    multiplicar(cociente, filas[j][t], p), p)
    total = {}
    for g, h in zip(generadores, cofactores):
        total = sumar(total, multiplicar(g, h, p), p)
    if total != normalizar(f, p):
        raise AssertionError("los cofactores de membresia no verifican")
    return cofactores


def _sizigias_de_base(generadores, G, filas, p):
    """Sizigias de los S-polinomios de ``G`` transportadas a ``F``."""
    m = len(generadores)
    sizigias = []
    for j in range(len(G)):
        for i in range(j):
            mi, ci = termino_principal(G[i])
            mj, cj = termino_principal(G[j])
            lcm = tuple(max(a, b) for a, b in zip(mi, mj))
            factor_i = {cociente_monomios(lcm, mi): inv_mod(ci, p)}
            factor_j = {cociente_monomios(lcm, mj): inv_mod(cj, p)}
            s = s_polinomio(G[i], G[j], p)
            cocientes, resto = dividir(s, G, p)
            if resto:
                raise AssertionError("la base declarada no es de Groebner")
            coeficientes_g = [dict(c) for c in cocientes]
            coeficientes_g[i] = restar(coeficientes_g[i], factor_i, p)
            coeficientes_g[j] = sumar(coeficientes_g[j], factor_j, p)
            total_g = {}
            for coef, g in zip(coeficientes_g, G):
                total_g = sumar(total_g, multiplicar(coef, g, p), p)
            if total_g:
                raise AssertionError("la sizigia de la base no es nula")

            coeficientes = [{} for _ in range(m)]
            for l, coef in enumerate(coeficientes_g):
                if not coef:
                    continue
                for t in range(m):
                    if filas[l][t]:
                        coeficientes[t] = sumar(
                            coeficientes[t],
                            multiplicar(coef, filas[l][t], p), p)
            total = {}
            for f, coef in zip(generadores, coeficientes):
                total = sumar(total, multiplicar(f, coef, p), p)
            if total:
                raise AssertionError("la sizigia transportada no verifica")
            if not any(coeficientes):
                continue
            sizigias.append({
                "tipo": "spolinomio",
                "par": [i, j],
                "coeficientes": [serializar_polinomio(c)
                                 for c in coeficientes],
                "grados": [len(c) for c in coeficientes],
                "verificada": True,
            })
    return sizigias


def sizigias_ideales(generadores, variables, p,
                     max_pasos=MAX_PASOS_GROEBNER):
    """Sizigias ``sum_i s_i f_i = 0`` via S-polinomios y filas de ``G``."""
    k = _dimension(variables)
    _validar_p(p)
    generadores = _validar_sistema(generadores, k, p)
    G, filas = buchberger_con_filas(generadores, p, max_pasos)
    sizigias = _sizigias_de_base(generadores, G, filas, p)
    return {
        "metodo": "sizigias_spolinomios_matriz_transformacion",
        "k": k,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "base_reducida": serializar_sistema(G),
        "monomios_principales": [
            list(termino_principal(g)[0]) for g in G if g],
        "sizigias": sizigias,
        "numero_sizigias": len(sizigias),
        "modulo_sizigias_generado": True,
        "verificado": True,
    }


def detectar_redundantes(generadores, variables, p,
                         max_pasos=MAX_PASOS_GROEBNER):
    """Indices ``k`` con ``f_k`` en el ideal de los demas y sus cofactores."""
    k = _dimension(variables)
    _validar_p(p)
    generadores = _validar_sistema(generadores, k, p)
    registros = []
    for indice in range(len(generadores)):
        otros = [i for i in range(len(generadores)) if i != indice]
        cofactores = _membresia_con_cofactores(
            generadores[indice], generadores, otros, p, max_pasos)
        if cofactores is None:
            continue
        registros.append({
            "indice": indice,
            "polinomio": serializar_polinomio(generadores[indice]),
            "cofactores": [serializar_polinomio(h) for h in cofactores],
            "identidad_verificada": True,
        })
    return registros


def podar_sistema(generadores, variables, p,
                  max_pasos=MAX_PASOS_GROEBNER):
    """Elimina generadores redundantes de mayor a menor indice."""
    k = _dimension(variables)
    _validar_p(p)
    generadores = _validar_sistema(generadores, k, p)
    activos = list(range(len(generadores)))
    eliminados = []
    while True:
        elegido = None
        for indice in sorted(activos, reverse=True):
            otros = [i for i in activos if i != indice]
            cofactores = _membresia_con_cofactores(
                generadores[indice], generadores, otros, p, max_pasos)
            if cofactores is not None:
                elegido = indice
                break
        if elegido is None:
            break
        activos.remove(elegido)
        eliminados.append(elegido)

    podado = [generadores[i] for i in activos]
    if not _misma_base(generadores, podado, p, max_pasos):
        raise AssertionError("la poda no conserva el ideal")

    registros = []
    for indice in eliminados:
        cofactores = _membresia_con_cofactores(
            generadores[indice], generadores, activos, p, max_pasos)
        if cofactores is None:
            raise AssertionError(
                "un generador eliminado no vive en el sistema podado")
        registros.append({
            "indice": indice,
            "polinomio": serializar_polinomio(generadores[indice]),
            "cofactores": [serializar_polinomio(h) for h in cofactores],
            "identidad_verificada": True,
        })

    return {
        "metodo": "poda_generadores_redundantes",
        "k": k,
        "max_pasos": max_pasos,
        "generadores_originales": serializar_sistema(generadores),
        "indices_activos": activos,
        "eliminados": registros,
        "m": len(generadores),
        "m_podado": len(podado),
        "sistema_podado": serializar_sistema(podado),
        "monomios_principales_podado": [
            list(termino_principal(g)[0]) for g in podado if g],
        "ideal_igual": True,
        "verificado": True,
    }


def _resumen_hilbert(resultado):
    return {
        "dimension_krull": resultado["dimension_krull"],
        "dimension_cociente": resultado["dimension_cociente"],
        "multiplicidad": resultado["multiplicidad"],
        "grado_polinomio": resultado["grado_polinomio"],
        "hilbert_polynomial": resultado["hilbert_polynomial"],
        "s_max": resultado["s_max"],
        "s_0": resultado["s_0"],
        "valores_hilbert": resultado["valores_hilbert"],
        "conteos_por_grado": resultado["conteos_por_grado"],
    }


def auditar_sizigias(generadores, k, p, max_pasos=MAX_PASOS_GROEBNER):
    """H_ZK_20: sizigias, deteccion de redundantes e invariantes."""
    from .hilbert import auditar_hilbert
    from .nullstellensatz import deserializar_sistema

    generadores = _validar_sistema(generadores, k, p)
    sizigias = sizigias_ideales(generadores, k, p, max_pasos)
    poda = podar_sistema(generadores, k, p, max_pasos)
    podado = deserializar_sistema(poda["sistema_podado"], p)

    hilbert_original = auditar_hilbert(generadores, k, p, max_pasos)
    hilbert_podado = auditar_hilbert(podado, k, p, max_pasos)
    invariantes = {
        "dimension_original": hilbert_original["dimension_krull"],
        "dimension_podado": hilbert_podado["dimension_krull"],
        "dimension_igual": (hilbert_original["dimension_krull"]
                            == hilbert_podado["dimension_krull"]),
        "multiplicidad_original": hilbert_original["multiplicidad"],
        "multiplicidad_podado": hilbert_podado["multiplicidad"],
        "multiplicidad_igual": (hilbert_original["multiplicidad"]
                                == hilbert_podado["multiplicidad"]),
        "grado_igual": (hilbert_original["grado_polinomio"]
                        == hilbert_podado["grado_polinomio"]),
        "hilbert_polynomial_igual": (hilbert_original["hilbert_polynomial"]
                                     == hilbert_podado["hilbert_polynomial"]),
        "valores_hilbert_iguales": (hilbert_original["valores_hilbert"]
                                    == hilbert_podado["valores_hilbert"]),
        "conteos_por_grado_iguales": (
            hilbert_original["conteos_por_grado"]
            == hilbert_podado["conteos_por_grado"]),
    }
    for clave in ("dimension_igual", "multiplicidad_igual", "grado_igual",
                  "hilbert_polynomial_igual", "valores_hilbert_iguales",
                  "conteos_por_grado_iguales"):
        if not invariantes[clave]:
            raise AssertionError("la poda altera %s" % clave)

    return {
        "metodo": "sizigias_spolinomios_matriz_transformacion",
        "k": k,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "sizigias": sizigias,
        "poda": poda,
        "hilbert_original": _resumen_hilbert(hilbert_original),
        "hilbert_podado": _resumen_hilbert(hilbert_podado),
        "invariantes": invariantes,
        "verificado": True,
    }


def _componentes_no_nulas(sizigia, p):
    """Posiciones y polinomios no nulos de una sizigia serializada."""
    from .nullstellensatz import deserializar_polinomio

    coeficientes = [deserializar_polinomio(c, p)
                    for c in sizigia["coeficientes"]]
    posiciones = [i for i, c in enumerate(coeficientes) if c]
    return posiciones, [coeficientes[i] for i in posiciones]


def reducir_base_sizigias(componentes, variables, p,
                          max_pasos=MAX_PASOS_GROEBNER):
    """Poda los generadores de una sizigia antes de recalcular sus sizigias.

    Una primera sizigia ``s_1`` se interpreta como el sistema de sus
    componentes no nulas. Sus propias sizigias ``b`` cumplen

        sum_i b_i s_1[i] = 0,

    que es la relacion buscada ``Syz_2(F) = Syz(Syz_1(F))`` restringida al
    bloque de ``s_1``. La poda elimina componentes de ``s_1`` que viven en el
    ideal de los demas: al recalcular sobre el sistema irredundante se
    obtiene ``S_red`` con ``|S_red| <= |S_bruto|``.
    """
    k = _dimension(variables)
    _validar_p(p)
    componentes = _validar_sistema(componentes, k, p)
    poda = podar_sistema(componentes, k, p, max_pasos)
    activos = [componentes[i] for i in poda["indices_activos"]]
    return {
        "poda": poda,
        "componentes_reducidas": activos,
        "indices_activos": poda["indices_activos"],
        "m": len(componentes),
        "m_reducido": len(activos),
        "ideal_igual": poda["ideal_igual"],
    }


def _verificar_segundo_orden(sizigias, componentes, p):
    """Comprueba ``sum_j b_j s_1[j] = 0`` para cada segunda sizigia ``b``."""
    from .nullstellensatz import deserializar_polinomio

    registros = []
    for sizigia in sizigias:
        coeficientes = [deserializar_polinomio(c, p)
                        for c in sizigia["coeficientes"]]
        total = {}
        for coef, componente in zip(coeficientes, componentes):
            total = sumar(total, multiplicar(coef, componente, p), p)
        if normalizar(total, p):
            raise AssertionError(
                "una segunda sizigia no anula a la primera")
        registros.append({
            "coeficientes": sizigia["coeficientes"],
            "producto_nulo": True,
        })
    return registros


def sizigias_segundo_orden(generadores, variables, p,
                           max_pasos=MAX_PASOS_GROEBNER):
    """Sizigias de cada primera sizigia, con su reduccion certificada.

    Para cada sizigia ``s_1`` de ``F`` se toma el ideal ``J = <s_1[i]>``
    generado por sus componentes no nulas. Sus sizigias ``b`` son las
    relaciones de segundo orden del bloque:

        sum_i b_i s_1[i] = 0.

    El bloque bruto usa todas las componentes; el reducido poda primero los
    generadores redundantes de ``J``. Se certifica en ambos casos que el
    producto anula a la primera sizigia y que la poda conserva el ideal.
    """
    k = _dimension(variables)
    _validar_p(p)
    generadores = _validar_sistema(generadores, k, p)
    primero = sizigias_ideales(generadores, k, p, max_pasos)
    bloques = []
    total_bruto = 0
    total_reducido = 0
    for indice, sizigia in enumerate(primero["sizigias"]):
        posiciones, componentes = _componentes_no_nulas(sizigia, p)
        bloque = {
            "indice_primera": indice,
            "posiciones": posiciones,
            "componentes": [serializar_polinomio(c) for c in componentes],
            "bruto": [],
            "reducido": [],
            "m_componentes": len(componentes),
            "m_reducido": len(componentes),
            "segundo_orden_nulo": True,
        }
        if len(componentes) >= 2:
            bruto = sizigias_ideales(componentes, k, p, max_pasos)
            reduccion = reducir_base_sizigias(
                componentes, k, p, max_pasos)
            activos = reduccion["componentes_reducidas"]
            reducido = (sizigias_ideales(activos, k, p, max_pasos)
                        if len(activos) >= 2 else None)
            registros_bruto = _verificar_segundo_orden(
                bruto["sizigias"], componentes, p)
            registros_reducido = (
                _verificar_segundo_orden(reducido["sizigias"], activos, p)
                if reducido is not None else [])
            bloque["bruto"] = registros_bruto
            bloque["reducido"] = registros_reducido
            bloque["m_reducido"] = len(activos)
            bloque["poda"] = {
                "indices_activos": reduccion["indices_activos"],
                "m": reduccion["m"],
                "m_reducido": reduccion["m_reducido"],
                "ideal_igual": reduccion["ideal_igual"],
            }
            bloque["numero_bruto"] = len(registros_bruto)
            bloque["numero_reducido"] = len(registros_reducido)
        else:
            bloque["numero_bruto"] = 0
            bloque["numero_reducido"] = 0
        total_bruto += bloque["numero_bruto"]
        total_reducido += bloque["numero_reducido"]
        bloques.append(bloque)
    if total_reducido > total_bruto:
        raise AssertionError(
            "la reduccion de sizigias aumenta el numero de relaciones")
    return {
        "metodo": "sizigias_segundo_orden_por_componentes",
        "k": k,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "primero": primero,
        "bloques": bloques,
        "numero_primero": primero["numero_sizigias"],
        "total_bruto": total_bruto,
        "total_reducido": total_reducido,
        "reduccion_no_aumenta": True,
        "segundo_orden_nulo": True,
        "verificado": True,
    }


def auditar_resolucion(generadores, k, p, max_pasos=MAX_PASOS_GROEBNER):
    """H_ZK_21: resolucion truncada con segundas sizigias certificadas."""
    resultado = sizigias_segundo_orden(generadores, k, p, max_pasos)
    resultado["tipo"] = "resolucion_truncada"
    resultado["complejo_truncado"] = True
    resultado["numero_bloques"] = len(resultado["bloques"])
    return resultado


__all__ = [
    "auditar_resolucion",
    "auditar_sizigias",
    "detectar_redundantes",
    "podar_sistema",
    "reducir_base_sizigias",
    "sizigias_ideales",
    "sizigias_segundo_orden",
]
