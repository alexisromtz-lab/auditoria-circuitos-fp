"""Descomposicion primaria exacta por la variable de salida (H_ZK_21).

Para un ideal cero-dimensional ``I`` de ``R = F_p[x_1, ..., x_k]`` y una
variable de salida ``x_s`` se calcula el generador monico de
``I interseccion F_p[x_s]``. Si ese polinomio minimo se descompone
completamente en ``F_p``,

    m(x_s) = prod_i P_i(x_s)^{k_i},

se proponen las componentes

    Q_i = I + <P_i(x_s)^{k_i}>.

Bajo la hipotesis de separacion de la salida (el polinomio minimo separa las
componentes primarias y cada ``Q_i`` aisla una de ellas) se certifica la
reconstruccion exacta

    I = Q_1 interseccion ... interseccion Q_t

por doble inclusion: los generadores de ``I`` viven en cada ``Q_i`` y cada
generador de la interseccion se reescribe como combinacion de los generadores
de ``I`` con cofactores explicitos. Para cada componente se calcula ademas su
radical exacto ``radical(Q_i)`` y las multiplicidades de Hilbert-Samuel
``e(R/Q_i)`` y ``e(R/radical(Q_i))``, y se comprueba la aditividad

    e(R/I) = sum_i e(R/Q_i).

Todo es ``int`` exacto, sin ``float``, sin red y sin reloj.
"""

from .hilbert import auditar_hilbert
from .jacobson import factorizar_minimo
from .nullstellensatz import (MAX_PASOS_GROEBNER, deserializar_sistema,
                              serializar_polinomio, serializar_sistema)
from .polinomios import (buchberger, buchberger_con_filas, desde_univariada,
                         dividir, multiplicar, multiplicar_univariado,
                         normalizar, sumar, termino_principal)
from .radical import (_generador_univariado, interseccion_ideales,
                      radical_ideal)


def _validar_p(p):
    if not isinstance(p, int) or isinstance(p, bool) or p < 2:
        raise ValueError("p invalido")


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


def _cofactores_en_ideal(f, generadores, p, max_pasos):
    """Cofactores ``h`` con ``f = sum h_i generadores[i]`` o ``None``."""
    G, filas = buchberger_con_filas(generadores, p, max_pasos)
    cocientes, resto = dividir(f, G, p)
    if resto:
        return None
    cofactores = [{} for _ in generadores]
    for j, cociente in enumerate(cocientes):
        if not cociente:
            continue
        for i, fila in enumerate(filas[j]):
            if fila:
                cofactores[i] = sumar(
                    cofactores[i], multiplicar(cociente, fila, p), p)
    total = {}
    for factor, cofactor in zip(generadores, cofactores):
        total = sumar(total, multiplicar(factor, cofactor, p), p)
    if total != normalizar(f, p):
        raise AssertionError("los cofactores de la interseccion no verifican")
    return cofactores


def _misma_base(A, B, p, max_pasos):
    return buchberger(A, p, max_pasos) == buchberger(B, p, max_pasos)


def _producto_factores(factores, p):
    producto = [1]
    for factor in factores:
        producto = multiplicar_univariado(producto, factor, p)
    return producto


def descomposicion_primaria(generadores, variables, var_salida, p,
                            max_pasos=MAX_PASOS_GROEBNER):
    """Descompone ``I`` en las componentes ``Q_i = I + <P_i^{k_i}>``.

    Devuelve el polinomio minimo de la salida con su factorizacion, las
    componentes con su radical y sus multiplicidades, y la certificacion de
    ``interseccion Q_i = I`` y de la aditividad de Hilbert-Samuel.
    """
    if isinstance(variables, (list, tuple)):
        k = len(variables)
    elif isinstance(variables, int) and not isinstance(variables, bool):
        k = variables
    else:
        raise ValueError("variables debe ser un entero o una lista")
    if k < 1:
        raise ValueError("hacen falta variables")
    _validar_p(p)
    if (not isinstance(var_salida, int) or isinstance(var_salida, bool)
            or not 0 <= var_salida < k):
        raise ValueError("variable de salida fuera de rango")
    generadores = [normalizar(f, p) for f in generadores]
    if not generadores or not any(generadores):
        raise ValueError("hace falta al menos un generador no nulo")
    if any(len(monomio) != k for f in generadores for monomio in f):
        raise ValueError("dimensiones incompatibles")

    minimo = _generador_univariado(
        generadores, k, var_salida, p, max_pasos)
    if minimo is None or len(minimo) <= 1:
        raise ValueError(
            "la salida no tiene polinomio minimo no constante")
    factores, q0 = factorizar_minimo(minimo, p)
    if len(q0) > 1:
        raise ValueError(
            "el polinomio minimo de salida no se descompone en F_p")
    if not factores:
        raise ValueError("el polinomio minimo no tiene raices en F_p")
    producto = _producto_factores(
        [factor["polinomio"] for factor in factores], p)
    if [(c % p) for c in producto] != [(c % p) for c in minimo]:
        raise AssertionError("los factores no reproducen el minimo de salida")

    componentes = []
    generadores_componentes = []
    for indice, factor in enumerate(factores):
        potencia = desde_univariada(
            factor["polinomio"], var_salida, k, p)
        generadores_q = list(generadores) + [potencia]
        G_q = buchberger(generadores_q, p, max_pasos)
        radical = radical_ideal(generadores_q, k, p, max_pasos)
        base_radical = deserializar_sistema(radical["base_radical"], p)
        hilbert = auditar_hilbert(generadores_q, k, p, max_pasos)
        hilbert_radical = auditar_hilbert(base_radical, k, p, max_pasos)
        if not radical["radical_idempotente"]:
            raise AssertionError("el radical de una componente no es idempotente")
        if hilbert["multiplicidad"] < hilbert_radical["multiplicidad"]:
            raise AssertionError(
                "e(R/Q_i) < e(R/radical(Q_i)) en una componente")
        componentes.append({
            "indice": indice,
            "raiz": factor["raiz"],
            "multiplicidad": factor["multiplicidad"],
            "factor": serializar_polinomio(potencia),
            "generadores": serializar_sistema(generadores_q),
            "base_reducida": serializar_sistema(G_q),
            "monomios_principales": [
                list(termino_principal(g)[0]) for g in G_q if g],
            "radical": {
                "base_radical": radical["base_radical"],
                "monomios_principales": radical["monomios_principales"],
                "radical_idempotente": radical["radical_idempotente"],
            },
            "hilbert": _resumen_hilbert(hilbert),
            "hilbert_radical": _resumen_hilbert(hilbert_radical),
            "multiplicidad": hilbert["multiplicidad"],
            "multiplicidad_radical": hilbert_radical["multiplicidad"],
        })
        generadores_componentes.append(generadores_q)

    # Interseccion encadenada de las componentes.
    base_interseccion = list(generadores_componentes[0])
    for siguiente in generadores_componentes[1:]:
        interseccion = interseccion_ideales(
            base_interseccion, siguiente, k, p, max_pasos)
        base_interseccion = deserializar_sistema(
            interseccion["base"], p)
    G_interseccion = buchberger(base_interseccion, p, max_pasos)
    G_original = buchberger(generadores, p, max_pasos)
    if G_interseccion != G_original:
        raise AssertionError(
            "la interseccion de componentes no reconstruye el ideal original")
    inclusion_interseccion = []
    for h in G_interseccion:
        cofactores = _cofactores_en_ideal(h, generadores, p, max_pasos)
        if cofactores is None:
            raise AssertionError(
                "un generador de la interseccion no vive en I")
        inclusion_interseccion.append({
            "polinomio": serializar_polinomio(h),
            "cofactores": [serializar_polinomio(c) for c in cofactores],
            "identidad_verificada": True,
        })
    # I esta contenido en cada Q_i porque Q_i incluye todos sus generadores.
    for indice, generadores_q in enumerate(generadores_componentes):
        for f in generadores:
            if not any(f == g for g in generadores_q):
                raise AssertionError("una componente no contiene a I")

    hilbert_global = auditar_hilbert(generadores, k, p, max_pasos)
    multiplicidades = [c["multiplicidad"] for c in componentes]
    multiplicidades_radicales = [
        c["multiplicidad_radical"] for c in componentes]
    suma = sum(multiplicidades)
    if suma != hilbert_global["multiplicidad"]:
        raise AssertionError(
            "la aditividad e(R/I) = suma e(R/Q_i) no se cumple")
    if sum(multiplicidades_radicales) != len(componentes):
        raise AssertionError(
            "las componentes radicales no suman el numero de componentes")

    return {
        "metodo": "descomposicion_primaria_salida_univariada",
        "tipo": "primaria",
        "k": k,
        "p": p,
        "max_pasos": max_pasos,
        "variable_salida": var_salida,
        "generadores": serializar_sistema(generadores),
        "minimo_salida": {
            "coeficientes": minimo,
            "grado": len(minimo) - 1,
            "factorizacion": [
                {"raiz": factor["raiz"],
                 "multiplicidad": factor["multiplicidad"],
                 "polinomio": factor["polinomio"]}
                for factor in factores],
            "q0": q0,
        },
        "componentes": componentes,
        "interseccion": {
            "base": serializar_sistema(G_interseccion),
            "monomios_principales": [
                list(termino_principal(g)[0]) for g in G_interseccion if g],
            "base_igual_a_I": True,
            "cofactores_interseccion_en_I": inclusion_interseccion,
            "doble_inclusion": True,
        },
        "hilbert_global": _resumen_hilbert(hilbert_global),
        "aditividad": {
            "multiplicidades_componentes": multiplicidades,
            "suma_multiplicidades": suma,
            "multiplicidad_global": hilbert_global["multiplicidad"],
            "suma_igual_global": True,
            "multiplicidades_radicales": multiplicidades_radicales,
            "suma_multiplicidades_radicales": sum(multiplicidades_radicales),
            "numero_componentes": len(componentes),
        },
        "verificado": True,
    }


def auditar_primaria(generadores, k, p, var_salida,
                     max_pasos=MAX_PASOS_GROEBNER):
    """H_ZK_21: descomposicion primaria y aditividad certificadas."""
    resultado = descomposicion_primaria(
        generadores, k, var_salida, p, max_pasos)
    resultado["dimension_krull"] = resultado["hilbert_global"][
        "dimension_krull"]
    return resultado


__all__ = [
    "auditar_primaria",
    "descomposicion_primaria",
]
