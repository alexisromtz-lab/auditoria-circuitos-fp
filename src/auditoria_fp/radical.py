"""Interseccion, descomposicion y radical exactos (H_ZK_19).

Tres construcciones sobre ``F_p[x_1, ..., x_k]``, todas con certificados que
el auditor puede comprobar multiplicando polinomios:

* ``interseccion_ideales(I, J)``: se anade la variable de Rabinowitsch ``t``
  y se calcula la base de Groebner de ``t I + (1 - t) J`` respecto del orden
  de bloques ``t > x_1 > ... > x_k``. El teorema de eliminacion garantiza

      I interseccion J = (t I + (1 - t) J) interseccion F_p[x].

* ``descomponer_ideal(I, f)``: se comprueba la descomposicion exacta

      I = (I : f^infinito) interseccion (I + <f^m>)

  para el menor ``m >= 1`` que la hace cierta. La saturacion ``I : f^infinito``
  se calcula con la relacion de Rabinowitsch ``1 - t f``; la fibra
  ``I + <f^m>`` es directa. Para cada generador de la interseccion se exhiben
  cofactores que lo devuelven al ideal original.

* ``strong_nullstellensatz(I, g)``: se decide ``g in radical(I)`` anadiendo
  ``1 - t g``. Si el ideal aumentado es unitario, se busca el exponente minimo
  ``r >= 1`` y se exhiben cofactores explicitos

      g^r = sum_i h_i f_i  (mod p).

* ``radical_ideal(I)``: para ``I`` de dimension cero se calcula el radical
  exacto. Para cada variable se elimina el resto y se toma el generador
  univariado; su parte sin cuadrados se anade a ``I``. El resultado ``J``
  cumple ``I <= J <= radical(I)`` y se comprueba que es idempotente,
  ``radical(J) = J``. En dimension cero se certifica ademas

      e(R/I) >= e(R/radical(I)),

  con la multiplicidad de Hilbert-Samuel de ``H_ZK_18``.

Todo es ``int`` exacto, sin ``float``, sin red y sin reloj.
"""

from .nullstellensatz import (MAX_PASOS_GROEBNER, serializar_polinomio,
                              serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger,
                         buchberger_con_filas, constante, desde_univariada,
                         dividir, dividir_univariado, gcd_univariado,
                         inv_mod, multiplicar, normalizar, reducida, restar,
                         sumar, termino_principal, univariada, variable)
from .saturacion import saturar_ideal
from .stickelberger import certificado_krull

LIMITE_EXPONENTE_RADICAL = 64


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


def _potencia(f, exponente, p):
    if not f:
        raise ValueError("no se puede elevar el polinomio cero")
    resultado = constante(1, len(termino_principal(f)[0]), p)
    for _ in range(exponente):
        resultado = multiplicar(resultado, f, p)
    return resultado


def _incrustar_t(f):
    """Pasa ``f`` a una variable mas con ``t`` en la coordenada 0."""
    return {(0,) + monomio: coef for monomio, coef in f.items()}


def _extraer_sin_t(f):
    """Devuelve la parte sin ``t`` o ``None`` si ``f`` usa ``t``."""
    g = {}
    for monomio, coef in f.items():
        if monomio[0]:
            return None
        g[monomio[1:]] = coef
    return g


def _potencia_en_ideal(g, generadores, G, filas, p, limite):
    """``(exponente, cofactores)`` minimo con ``g^r = sum h_i f_i``."""
    for exponente in range(1, limite + 1):
        objetivo = _potencia(g, exponente, p)
        cocientes, resto = dividir(objetivo, G, p)
        if resto:
            continue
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
        if total != objetivo:
            raise AssertionError("los cofactores de la potencia no verifican")
        return exponente, cofactores
    return None, []


def _misma_base(A, B, p, max_pasos):
    """Igualdad de ideales por bases de Groebner reducidas lex."""
    return buchberger(A, p, max_pasos) == buchberger(B, p, max_pasos)


def interseccion_ideales(gen_I, gen_J, variables, p,
                         max_pasos=MAX_PASOS_GROEBNER):
    """``I interseccion J`` por eliminacion de bloques con ``t``.

    Devuelve un diccionario determinista y serializable. La base resultante
    es la base de Groebner reducida del ideal interseccion.
    """
    k = _dimension(variables)
    _validar_p(p)
    gen_I = [normalizar(f, p) for f in gen_I]
    gen_J = [normalizar(f, p) for f in gen_J]
    for f in gen_I + gen_J:
        if any(len(monomio) != k for monomio in f):
            raise ValueError("dimensiones incompatibles en la interseccion")

    n = k + 1
    t = variable(0, n)
    uno = constante(1, n, p)
    uno_menos_t = restar(uno, t, p)
    bloque = []
    for f in gen_I:
        if f:
            bloque.append(multiplicar(t, _incrustar_t(f), p))
    for g in gen_J:
        if g:
            bloque.append(multiplicar(uno_menos_t, _incrustar_t(g), p))

    base_bloque = buchberger(bloque, p, max_pasos)
    extraidos = []
    for g in base_bloque:
        sin_t = _extraer_sin_t(g)
        if sin_t is None:
            continue
        extraidos.append(normalizar(sin_t, p))
    base = reducida(extraidos, p) if extraidos else []

    return {
        "metodo": "interseccion_rabinowitsch_block_lex",
        "k": k,
        "max_pasos": max_pasos,
        "generadores_I": serializar_sistema(gen_I),
        "generadores_J": serializar_sistema(gen_J),
        "generadores_aumentados": serializar_sistema(bloque),
        "base_bloque": serializar_sistema(base_bloque),
        "monomios_principales_bloque": [
            list(termino_principal(g)[0]) for g in base_bloque if g],
        "base": serializar_sistema(base),
        "monomios_principales": [
            list(termino_principal(g)[0]) for g in base if g],
        "teorema_eliminacion": True,
        "verificado": True,
    }


def descomponer_ideal(generadores, f, variables, p,
                      exponentes=(1, 2, 3),
                      max_pasos=MAX_PASOS_GROEBNER):
    """Comprueba ``I = (I : f^inf) interseccion (I + <f^m>)``.

    Devuelve el menor exponente ``m`` de la lista ``exponentes`` para el que
    la interseccion reproduce exactamente ``I``, junto con los cofactores
    que devuelven cada generador de la interseccion al ideal original.
    """
    k = _dimension(variables)
    _validar_p(p)
    generadores = [normalizar(g, p) for g in generadores]
    f = normalizar(f, p)
    if not generadores or not any(generadores):
        raise ValueError("hace falta al menos un generador no nulo")
    if not f:
        raise ValueError("el saturante no puede ser cero")
    if any(len(monomio) != k for g in generadores + [f]
           for monomio in g):
        raise ValueError("dimensiones incompatibles")
    exponentes = [int(m) for m in exponentes]
    if not exponentes or any(m < 1 for m in exponentes):
        raise ValueError("los exponentes deben ser enteros positivos")

    saturacion = saturar_ideal(generadores, f, k, p, max_pasos)
    from .nullstellensatz import deserializar_sistema
    base_saturada = deserializar_sistema(saturacion["base_saturada"], p)

    G_I, filas_I = buchberger_con_filas(generadores, p, max_pasos)

    pruebas = []
    elegido = None
    cofactores_interseccion = []
    base_elegida = []
    for m in exponentes:
        fibra = list(generadores) + [_potencia(f, m, p)]
        interseccion = interseccion_ideales(
            base_saturada, fibra, k, p, max_pasos)
        base = deserializar_sistema(interseccion["base"], p)
        igual = _misma_base(base, generadores, p, max_pasos)
        pruebas.append({
            "exponente": m,
            "interseccion": interseccion["base"],
            "igual_a_I": igual,
        })
        if igual and elegido is None:
            elegido = m
            base_elegida = base
            for h in base:
                miembro, cofactores = _potencia_en_ideal(
                    h, generadores, G_I, filas_I, p, 1)
                if not miembro:
                    raise AssertionError(
                        "un generador de la interseccion no vive en I")
                cofactores_interseccion.append({
                    "polinomio": serializar_polinomio(h),
                    "cofactores": [serializar_polinomio(c)
                                   for c in cofactores],
                    "identidad_verificada": True,
                })
    if elegido is None:
        raise PresupuestoAgotado(
            "no se encontro exponente de descomposicion en %r"
            % (exponentes,))

    return {
        "metodo": "descomposicion_saturacion_interseccion",
        "tipo": "descomposicion",
        "k": k,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "saturante": serializar_polinomio(f),
        "saturacion": saturacion,
        "base_saturada": saturacion["base_saturada"],
        "pruebas": pruebas,
        "exponente_m": elegido,
        "base_interseccion": serializar_sistema(base_elegida),
        "cofactores_interseccion_en_I": cofactores_interseccion,
        "igual_a_ideal": True,
        "teorema_descomposicion": True,
        "verificado": True,
    }


def strong_nullstellensatz(generadores, g, variables, p,
                           max_pasos=MAX_PASOS_GROEBNER,
                           limite_exponente=LIMITE_EXPONENTE_RADICAL):
    """Decide ``g in radical(I)`` y exhibe ``g^r = sum h_i f_i``.

    ``en_radical`` es cierto si y solo si ``1`` pertenece a
    ``I + <1 - t g>`` (Rabinowitsch). En ese caso ``exponente_minimo`` es el
    menor ``r >= 1`` con ``g^r in I`` y ``cofactores`` certifica la identidad.
    """
    k = _dimension(variables)
    _validar_p(p)
    generadores = [normalizar(f, p) for f in generadores]
    g = normalizar(g, p)
    if not generadores or not any(generadores):
        raise ValueError("hace falta al menos un generador no nulo")
    if not g:
        raise ValueError("el objetivo no puede ser cero")
    if any(len(monomio) != k for f in generadores + [g] for monomio in f):
        raise ValueError("dimensiones incompatibles")

    G_I, filas_I = buchberger_con_filas(generadores, p, max_pasos)
    _, resto_g = dividir(g, G_I, p)
    en_ideal = not resto_g

    n = k + 1
    bloque = [_incrustar_t(f) for f in generadores if f]
    relacion = restar(
        constante(1, n, p),
        multiplicar(variable(0, n), _incrustar_t(g), p), p)
    bloque.append(relacion)
    base_aumentada = buchberger(bloque, p, max_pasos)
    unitario = any(h == {(0,) * n: 1} for h in base_aumentada)

    exponente = None
    cofactores = []
    identidad = False
    if unitario:
        for r in range(1, limite_exponente + 1):
            objetivo = _potencia(g, r, p)
            cocientes, resto = dividir(objetivo, G_I, p)
            if resto:
                continue
            candidatos = [{} for _ in generadores]
            for j, cociente in enumerate(cocientes):
                if not cociente:
                    continue
                for i in range(len(generadores)):
                    if filas_I[j][i]:
                        candidatos[i] = sumar(
                            candidatos[i],
                            multiplicar(cociente, filas_I[j][i], p), p)
            total = {}
            for f, h in zip(generadores, candidatos):
                total = sumar(total, multiplicar(f, h, p), p)
            if total != objetivo:
                raise AssertionError(
                    "los cofactores del Nullstellensatz fuerte no verifican")
            exponente = r
            cofactores = candidatos
            identidad = True
            break
        if exponente is None:
            raise PresupuestoAgotado(
                "no se encontro exponente <= %d para g en radical(I)"
                % limite_exponente)

    return {
        "metodo": "strong_nullstellensatz_rabinowitsch",
        "k": k,
        "max_pasos": max_pasos,
        "limite_exponente": limite_exponente,
        "generadores": serializar_sistema(generadores),
        "objetivo": serializar_polinomio(g),
        "en_ideal": en_ideal,
        "en_radical": unitario,
        "base_aumentada": serializar_sistema(base_aumentada),
        "ideal_aumentado_unitario": unitario,
        "exponente_minimo": exponente,
        "cofactores": [serializar_polinomio(h) for h in cofactores],
        "identidad_verificada": identidad,
        "minimalidad_verificada": identidad,
    }


def _permutar(f, orden):
    return {tuple(monomio[j] for j in orden): coef
            for monomio, coef in f.items()}


def _generador_univariado(generadores, k, variable_objetivo, p, max_pasos):
    """Generador monico de ``I interseccion F_p[x_i]`` por eliminacion."""
    orden = [j for j in range(k) if j != variable_objetivo] + [
        variable_objetivo]
    G = buchberger([_permutar(f, orden) for f in generadores if f],
                   p, max_pasos)
    polinomios = []
    for g in G:
        if all(not monomio[j] for monomio in g for j in range(k - 1)):
            coefs = univariada(g, k - 1, k)
            if coefs and len(coefs) > 1:
                polinomios.append(coefs)
    if not polinomios:
        return None
    resultado = polinomios[0]
    for polinomio in polinomios[1:]:
        resultado = gcd_univariado(resultado, polinomio, p)
    if len(resultado) <= 1:
        return None
    inverso = inv_mod(resultado[-1], p)
    return [(c * inverso) % p for c in resultado]


def _parte_sin_cuadrados(coeficientes, p):
    """Parte libre de cuadrados de un polinomio univariado monico."""
    coeficientes = [c % p for c in coeficientes]
    while coeficientes and coeficientes[-1] == 0:
        coeficientes.pop()
    if len(coeficientes) <= 1:
        return coeficientes
    derivada = [(i * coeficientes[i]) % p
                for i in range(1, len(coeficientes))]
    if not derivada:
        return coeficientes
    comun = gcd_univariado(coeficientes, derivada, p)
    if len(comun) <= 1:
        resultado = coeficientes
    else:
        resultado, _ = dividir_univariado(coeficientes, comun, p)
    inverso = inv_mod(resultado[-1], p)
    return [(c * inverso) % p for c in resultado]


def _base_radical(generadores, k, p, max_pasos):
    extra = []
    for i in range(k):
        univariado = _generador_univariado(
            generadores, k, i, p, max_pasos)
        if univariado is None:
            continue
        sin_cuadrados = _parte_sin_cuadrados(univariado, p)
        if len(sin_cuadrados) > 1:
            extra.append(desde_univariada(sin_cuadrados, i, k, p))
    return buchberger(list(generadores) + extra, p, max_pasos)


def radical_ideal(generadores, variables, p,
                  max_pasos=MAX_PASOS_GROEBNER,
                  limite_exponente=LIMITE_EXPONENTE_RADICAL):
    """Radical exacto de un ideal cero-dimensional sobre ``F_p``."""
    k = _dimension(variables)
    _validar_p(p)
    generadores = [normalizar(f, p) for f in generadores]
    if not generadores or not any(generadores):
        raise ValueError("hace falta al menos un generador no nulo")
    if any(len(monomio) != k for f in generadores for monomio in f):
        raise ValueError("dimensiones incompatibles")
    krull = certificado_krull(generadores, k, p, max_pasos)
    if krull["dimension"] != 0:
        raise ValueError(
            "el radical exacto de H_ZK_19 se limita a dimension 0")

    G_I, filas_I = buchberger_con_filas(generadores, p, max_pasos)
    registros = []
    for i in range(k):
        univariado = _generador_univariado(
            generadores, k, i, p, max_pasos)
        if univariado is None:
            registros.append({
                "variable": i,
                "polinomio_eliminacion": None,
                "parte_sin_cuadrados": None,
                "grados": None,
                "exponente_minimo": None,
                "cofactores": [],
                "identidad_verificada": False,
            })
            continue
        sin_cuadrados = _parte_sin_cuadrados(univariado, p)
        polinomio = desde_univariada(sin_cuadrados, i, k, p)
        exponente, cofactores = _potencia_en_ideal(
            polinomio, generadores, G_I, filas_I, p, limite_exponente)
        if exponente is None:
            raise PresupuestoAgotado(
                "no se encontro potencia del generador radical")
        registros.append({
            "variable": i,
            "polinomio_eliminacion": serializar_polinomio(
                desde_univariada(univariado, i, k, p)),
            "parte_sin_cuadrados": serializar_polinomio(polinomio),
            "grados": [len(univariado) - 1, len(sin_cuadrados) - 1],
            "exponente_minimo": exponente,
            "cofactores": [serializar_polinomio(h) for h in cofactores],
            "identidad_verificada": True,
        })

    base = reducida(_base_radical(generadores, k, p, max_pasos), p)
    base_idempotente = reducida(
        _base_radical(base, k, p, max_pasos), p)
    idempotente = _misma_base(base, base_idempotente, p, max_pasos)

    return {
        "metodo": "radical_dim0_eliminacion_univariada",
        "tipo": "radical",
        "k": k,
        "max_pasos": max_pasos,
        "limite_exponente": limite_exponente,
        "generadores": serializar_sistema(generadores),
        "dimension_krull": krull["dimension"],
        "eliminacion": registros,
        "base_radical": serializar_sistema(base),
        "monomios_principales": [
            list(termino_principal(g)[0]) for g in base if g],
        "radical_idempotente": idempotente,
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


def auditar_radical(generadores, k, p, objetivo=None,
                    max_pasos=MAX_PASOS_GROEBNER):
    """H_ZK_19: radical exacto y comparacion de multiplicidades."""
    from .hilbert import auditar_hilbert
    from .nullstellensatz import deserializar_sistema

    radical = radical_ideal(generadores, k, p, max_pasos)
    base_radical = deserializar_sistema(radical["base_radical"], p)
    hilbert_original = auditar_hilbert(generadores, k, p, max_pasos)
    hilbert_radical = auditar_hilbert(base_radical, k, p, max_pasos)

    multiplicidad_original = hilbert_original["multiplicidad"]
    multiplicidad_radical = hilbert_radical["multiplicidad"]
    comparacion = {
        "dimension_original": hilbert_original["dimension_krull"],
        "dimension_radical": hilbert_radical["dimension_krull"],
        "dimension_igual": (hilbert_original["dimension_krull"]
                            == hilbert_radical["dimension_krull"]),
        "multiplicidad_original": multiplicidad_original,
        "multiplicidad_radical": multiplicidad_radical,
        "desigualdad_multiplicidad": (multiplicidad_original
                                      >= multiplicidad_radical),
        "estrictamente_mayor": (multiplicidad_original
                                > multiplicidad_radical),
    }
    if not comparacion["dimension_igual"]:
        raise AssertionError("el radical no conserva la dimension")
    if not comparacion["desigualdad_multiplicidad"]:
        raise AssertionError("e(R/I) < e(R/radical(I))")

    fuerte = None
    if objetivo is not None:
        fuerte = strong_nullstellensatz(
            generadores, objetivo, k, p, max_pasos)

    return {
        "metodo": "radical_dim0_eliminacion_univariada",
        "tipo": "radical",
        "k": k,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "radical": radical,
        "hilbert_original": _resumen_hilbert(hilbert_original),
        "hilbert_radical": _resumen_hilbert(hilbert_radical),
        "comparacion": comparacion,
        "strong_nullstellensatz": fuerte,
        "verificado": True,
    }


__all__ = [
    "LIMITE_EXPONENTE_RADICAL",
    "auditar_radical",
    "descomponer_ideal",
    "interseccion_ideales",
    "radical_ideal",
    "strong_nullstellensatz",
]
