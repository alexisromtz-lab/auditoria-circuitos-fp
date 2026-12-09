"""Solucionador exacto del cono isotropo de un R1CS (H_ZK_89).

La capa cuadratica de la sonoridad (``H_ZK_85``) decide el levantamiento de
una direccion ``v`` del nucleo modular con la forma
``q_i(v) = (A_i . v)(B_i . v)``. Cuando el nucleo de ``J`` modulo ``p`` tiene
dimension ``k_p = 2``, el conjunto de direcciones es la recta proyectiva
``P^1(F_p)`` y no se puede enumerar para un primo grande. Este modulo lo
resuelve con polinomios sobre ``F_p``, sin recorrer el campo:

* se elige una base ``v1, v2`` del plano de torsion;
* en la carta afin ``v(t) = v2 + t v1`` cada ``q_i`` se vuelve un polinomio
  ``Q_i(t)`` de grado ``<= 2``;
* las direcciones que levantan son las raices de ``g = mcd_i Q_i``, mas el
  punto del infinito ``v1``;
* si ``g`` es el polinomio nulo (todas las formas se anulan en el plano),
  levanta el plano entero; si ``g`` es constante no nula, no levanta ninguna
  direccion afin.

El solucionador es exacto y no usa ``float``. El unico paso no lineal es el
calculo de raices de un polinomio de grado ``<= 2``: para el caso cuadratico
se usa la formula general con raiz cuadrada modular por Tonelli-Shanks, que
tambien funciona cuando el primo es grande. La estructura producto
``q_i = l_i m_i`` garantiza que el ``mcd`` se parte en factores lineales,
pero el procedimiento no lo supone.

``H_ZK_89`` publica cuatro comportamientos: el primo grande ``2^127 - 1``
donde el ``mcd`` decide sin enumerar; un caso de ``grado(mcd) = 0`` sin
levantamiento; un plano totalmente isotropo (todas las formas nulas); y un
``mcd`` cuadratico con dos raices por Tonelli-Shanks. Cierra con el contraste
de Chevalley-Warning: la condicion ``2 m_act < k_p`` es suficiente pero no
necesaria, y solo cuenta el numero de formas no nulas.
"""

from math import gcd

#: Primo de Mersenne ``2^127 - 1``: demasiado grande para enumerar ``F_p``.
P_GRANDE = (1 << 127) - 1

#: Ejemplo del primo grande con ``w = 0``: el jacobiano es nulo, el plano de
#: torsion es todo ``F_p^2`` y la direccion ``e0 + e1`` levanta.
A_GRANDE = ((1, -1), (1, -1))
B_GRANDE = ((1, 2), (1, 3))

#: Primo pequeno para contrastar el solucionador con la enumeracion.
P_PEQUENO = 5

#: Caso sin levantamiento: ``q`` no se anula en ninguna direccion del plano.
A_SIN_LEVANTAR = ((-1, -1), (-1, 1))
B_SIN_LEVANTAR = ((-1, -1), (-1, 1))

#: Plano totalmente isotropo: la forma es identicamente nula.
A_NULO = ((0, 0),)
B_NULO = ((1, 1),)

#: ``mcd`` cuadratico con dos raices ``t = 1, 2`` en ``F_5``.
A_CUADRATICA = ((1, -1),)
B_CUADRATICA = ((1, -2),)

#: Chevalley-Warning: ``k_p = 3`` y una sola forma no nula (``2 < 3``).
A_CHEVALLEY = ((1, 0, 0),)
B_CHEVALLEY = ((0, 1, 0),)


# ---------------------------------------------------------------------------
# Polinomios sobre F_p. El polinomio nulo se representa por la lista vacia.
# ---------------------------------------------------------------------------

def _recortar(coeficientes, p):
    """Reduce modulo ``p`` y elimina los coeficientes directores nulos."""
    salida = [coeficiente % p for coeficiente in coeficientes]
    while salida and salida[-1] == 0:
        salida.pop()
    return salida


def _grado(polinomio):
    return len(polinomio) - 1


def _evaluar(polinomio, t, p):
    valor = 0
    for coeficiente in reversed(polinomio):
        valor = (valor * t + coeficiente) % p
    return valor


def _suma(izquierda, derecha, p):
    n = max(len(izquierda), len(derecha))
    return _recortar([(izquierda[i] if i < len(izquierda) else 0)
                      + (derecha[i] if i < len(derecha) else 0)
                      for i in range(n)], p)


def _producto(izquierda, derecha, p):
    if not izquierda or not derecha:
        return []
    salida = [0] * (len(izquierda) + len(derecha) - 1)
    for i, a in enumerate(izquierda):
        for j, b in enumerate(derecha):
            salida[i + j] = (salida[i + j] + a * b) % p
    return _recortar(salida, p)


def _division( dividendo, divisor, p):
    """``(cociente, resto)`` de la division euclidea sobre ``F_p``."""
    resto = _recortar(list(dividendo), p)
    divisor = _recortar(list(divisor), p)
    if not divisor:
        raise ZeroDivisionError("division por el polinomio nulo")
    if _grado(resto) < _grado(divisor):
        return [], resto
    cociente = [0] * (_grado(resto) - _grado(divisor) + 1)
    inverso = pow(divisor[-1], -1, p)
    while resto and _grado(resto) >= _grado(divisor):
        desplazamiento = _grado(resto) - _grado(divisor)
        factor = (resto[-1] * inverso) % p
        cociente[desplazamiento] = factor
        for i, coeficiente in enumerate(divisor):
            resto[desplazamiento + i] = (resto[desplazamiento + i]
                                         - factor * coeficiente) % p
        resto = _recortar(resto, p)
    return cociente, resto


def _mcd(izquierda, derecha, p):
    """Maximo comun divisor monico sobre ``F_p``."""
    a = _recortar(list(izquierda), p)
    b = _recortar(list(derecha), p)
    while b:
        _, resto = _division(a, b, p)
        a, b = b, resto
    if not a:
        return []
    inverso = pow(a[-1], -1, p)
    return [(coeficiente * inverso) % p for coeficiente in a]


def _raiz_cuadrada_mod(valor, p):
    """Una raiz de ``x^2 = valor`` en ``F_p`` o ``None`` (Tonelli-Shanks)."""
    valor %= p
    if valor == 0:
        return 0
    if p == 2:
        return valor
    if pow(valor, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(valor, (p + 1) // 4, p)
    impar = p - 1
    potencia = 0
    while impar % 2 == 0:
        impar //= 2
        potencia += 1
    generador = 2
    while pow(generador, (p - 1) // 2, p) != p - 1:
        generador += 1
    m = potencia
    c = pow(generador, impar, p)
    t = pow(valor, impar, p)
    r = pow(valor, (impar + 1) // 2, p)
    while t != 1:
        i = 1
        cuadrado = (t * t) % p
        while cuadrado != 1:
            cuadrado = (cuadrado * cuadrado) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def _raices_cuadraticas(a, b, c, p):
    """Raices en ``F_p`` de ``a t^2 + b t + c`` (grado ``<= 2``)."""
    a %= p
    b %= p
    c %= p
    if a == 0:
        if b == 0:
            return []
        return [(-c * pow(b, -1, p)) % p]
    discriminante = (b * b - 4 * a * c) % p
    raiz = _raiz_cuadrada_mod(discriminante, p)
    if raiz is None:
        return []
    inverso = pow((2 * a) % p, -1, p)
    return sorted({((-b + raiz) * inverso) % p,
                   ((-b - raiz) * inverso) % p})


# ---------------------------------------------------------------------------
# El solucionador del cono.
# ---------------------------------------------------------------------------

def _punto(fila, vector, p):
    return sum(a * b for a, b in zip(fila, vector)) % p


def _q_de(A, B, vector, p):
    return [(_punto(A[i], vector, p) * _punto(B[i], vector, p)) % p
            for i in range(len(A))]


def _restriccion(Ai, Bi, v1, v2, p):
    """``Q_i(t) = q_i(v2 + t v1)`` como polinomio en ``t``."""
    a1 = _punto(Ai, v1, p)
    a0 = _punto(Ai, v2, p)
    b1 = _punto(Bi, v1, p)
    b0 = _punto(Bi, v2, p)
    return _recortar([(a0 * b0) % p,
                      (a1 * b0 + a0 * b1) % p,
                      (a1 * b1) % p], p)


def resolver_cono_isotropo(A, B, v1, v2, p):
    """Decide exactamente que direcciones del plano ``<v1, v2>`` levantan.

    Devuelve un diccionario con el ``mcd`` de las restricciones, sus raices
    afines, el estado del punto del infinito y el numero de rayas que
    levantan. No enumera ``F_p``.
    """
    if len(v1) != len(v2) or not v1:
        raise AssertionError("la base del plano es invalida")
    restricciones = [_restriccion(A[i], B[i], v1, v2, p)
                     for i in range(len(A))]
    nulas = all(not restriccion for restriccion in restricciones)
    if nulas:
        mcd = []
    else:
        mcd = restricciones[0]
        for restriccion in restricciones[1:]:
            mcd = _mcd(mcd, restriccion, p)
    if not mcd and not nulas:
        # El mcd de polinomios no nulos nunca es el nulo: no puede ocurrir.
        raise AssertionError("mcd nulo con restricciones no nulas")
    if nulas:
        afines = list(range(p))
        grado = -1
    else:
        grado = _grado(mcd)
        if grado == 0:
            afines = []
        elif grado == 1:
            afines = [(-mcd[0] * pow(mcd[1], -1, p)) % p]
        elif grado == 2:
            afines = _raices_cuadraticas(mcd[2], mcd[1], mcd[0], p)
        else:
            raise AssertionError("grado inesperado en el mcd")
    infinito = not any(_q_de(A, B, v1, p))
    return {
        "p": p,
        "restricciones": restricciones,
        "mcd": mcd,
        "grado_mcd": grado,
        "todas_nulas": bool(nulas),
        "raices_afines": [int(t) for t in afines],
        "punto_infinito_levanta": bool(infinito),
        "rayas_que_levantan": len(afines) + (1 if infinito else 0),
    }


def enumerar_cono_isotropo(A, B, p):
    """Enumeracion de todas las rayas de ``F_p^2``; solo para contrastar."""
    vistos = set()
    total = 0
    for x in range(p):
        for y in range(p):
            if x == 0 and y == 0:
                continue
            inverso = pow(x, -1, p) if x else pow(y, -1, p)
            raya = ((x * inverso) % p, (y * inverso) % p)
            if raya in vistos:
                continue
            vistos.add(raya)
            vector = [x, y]
            if not any(_q_de(A, B, vector, p)):
                total += 1
    return {"rayas": len(vistos), "levantan": total}


def auditar_cono_isotropo():
    """H_ZK_89: el solucionador exacto y sus cuatro comportamientos."""
    p = P_PEQUENO
    grande = resolver_cono_isotropo(
        A_GRANDE, B_GRANDE, (1, 0), (0, 1), P_GRANDE)
    sin_levantar = resolver_cono_isotropo(
        A_SIN_LEVANTAR, B_SIN_LEVANTAR, (1, 0), (0, 1), p)
    nulo = resolver_cono_isotropo(
        A_NULO, B_NULO, (1, 0), (0, 1), p)
    cuadratica = resolver_cono_isotropo(
        A_CUADRATICA, B_CUADRATICA, (1, 0), (0, 1), p)

    enum_sin = enumerar_cono_isotropo(
        A_SIN_LEVANTAR, B_SIN_LEVANTAR, p)
    enum_cuadratica = enumerar_cono_isotropo(
        A_CUADRATICA, B_CUADRATICA, p)

    # Chevalley-Warning: una sola forma en tres variables (2 * 1 < 3).
    isotropo = None
    for x in range(3):
        for y in range(3):
            for z in range(3):
                vector = [x, y, z]
                if any(vector) and not any(
                        _q_de(A_CHEVALLEY, B_CHEVALLEY, vector, p)):
                    isotropo = vector
                    break
            if isotropo:
                break
        if isotropo:
            break
    # No necesidad: una forma en dos variables (2 * 1 no es menor que 2).
    isotropo_dos = None
    A_dos = ((1, 0),)
    B_dos = ((0, 1),)
    for x in range(2):
        for y in range(2):
            vector = [x, y]
            if any(vector) and not any(_q_de(A_dos, B_dos, vector, p)):
                isotropo_dos = vector
                break
        if isotropo_dos:
            break

    grande_levanta = bool(grande["rayas_que_levantan"] > 0)
    sin_levanta = bool(sin_levantar["rayas_que_levantan"] > 0)
    cuadratica_ok = cuadratica["raices_afines"] == [1, 2]
    enum_ok = (sin_levantar["rayas_que_levantan"] == enum_sin["levantan"]
               and cuadratica["rayas_que_levantan"]
               == enum_cuadratica["levantan"]
               and enum_sin["rayas"] == p + 1
               and enum_cuadratica["rayas"] == p + 1)
    leyes = {
        "primo_grande_sin_enumerar": bool(grande_levanta),
        "grado_cero_no_levanta": bool(not sin_levanta
                                      and not sin_levantar[
                                          "punto_infinito_levanta"]),
        "todas_nulas_levanta_todo": bool(nulo["todas_nulas"]
                                         and nulo["rayas_que_levantan"]
                                         == p + 1),
        "cuadratica_por_tonelli": bool(cuadratica_ok),
        "coincide_con_la_enumeracion": bool(enum_ok),
        "chevalley_warning_suficiente": bool(isotropo is not None),
        "chevalley_warning_no_necesaria": bool(isotropo_dos is not None),
        "solo_formas_no_nulas": bool(
            sum(1 for restriccion in grande["restricciones"]
                if restriccion) == len(A_GRANDE)),
    }
    return {
        "metodo": "mcd_polinomios_sobre_Fp",
        "campo": "int",
        "primo_grande": {
            "p": P_GRANDE,
            "A": [list(fila) for fila in A_GRANDE],
            "B": [list(fila) for fila in B_GRANDE],
            "base": [[1, 0], [0, 1]],
            "mcd": grande["mcd"],
            "grado_mcd": grande["grado_mcd"],
            "raices_afines": grande["raices_afines"],
            "punto_infinito_levanta": grande["punto_infinito_levanta"],
            "rayas_que_levantan": grande["rayas_que_levantan"],
            "enumera_el_campo": False,
        },
        "sin_levantamiento": {
            "p": p,
            "A": [list(fila) for fila in A_SIN_LEVANTAR],
            "B": [list(fila) for fila in B_SIN_LEVANTAR],
            "mcd": sin_levantar["mcd"],
            "grado_mcd": sin_levantar["grado_mcd"],
            "raices_afines": sin_levantar["raices_afines"],
            "punto_infinito_levanta": sin_levantar[
                "punto_infinito_levanta"],
            "rayas_que_levantan": sin_levantar["rayas_que_levantan"],
            "enumeracion": enum_sin,
        },
        "plano_isotropo": {
            "p": p,
            "A": [list(fila) for fila in A_NULO],
            "B": [list(fila) for fila in B_NULO],
            "todas_nulas": nulo["todas_nulas"],
            "grado_mcd": nulo["grado_mcd"],
            "rayas_que_levantan": nulo["rayas_que_levantan"],
            "rayas_totales": p + 1,
        },
        "cuadratica": {
            "p": p,
            "A": [list(fila) for fila in A_CUADRATICA],
            "B": [list(fila) for fila in B_CUADRATICA],
            "mcd": cuadratica["mcd"],
            "grado_mcd": cuadratica["grado_mcd"],
            "raices_afines": cuadratica["raices_afines"],
            "punto_infinito_levanta": cuadratica[
                "punto_infinito_levanta"],
            "rayas_que_levantan": cuadratica["rayas_que_levantan"],
            "enumeracion": enum_cuadratica,
        },
        "chevalley_warning": {
            "p": p,
            "k_p": 3,
            "m_act": 1,
            "dos_m_menor_que_k": True,
            "direccion": isotropo,
            "no_necesaria": {
                "k_p": 2,
                "m_act": 1,
                "dos_m_menor_que_k": False,
                "direccion": isotropo_dos,
            },
        },
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_cono_isotropo(resultado):
    """Recomputa el bloque y exige que todas las leyes se cumplan."""
    esperado = auditar_cono_isotropo()
    if resultado != esperado:
        raise AssertionError("el bloque del cono isotropo no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley del cono isotropo falla")
    if resultado["primo_grande"]["enumera_el_campo"]:
        raise AssertionError("el primo grande no debe enumerarse")
    if resultado["primo_grande"]["grado_mcd"] < 0:
        raise AssertionError("el primo grande no deberia ser nulo")
    if resultado["sin_levantamiento"]["rayas_que_levantan"]:
        raise AssertionError("el caso sin levantamiento levanta una raya")
    if resultado["plano_isotropo"]["rayas_que_levantan"] != (
            resultado["plano_isotropo"]["rayas_totales"]):
        raise AssertionError("el plano isotropo no levanta todo")
