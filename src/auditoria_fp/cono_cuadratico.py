"""Descomposicion en subespacios del cono cuadratico de un R1CS (H_ZK_95).

La capa cuadratica de la sonoridad (``H_ZK_85``) pregunta por las direcciones
``v`` del nucleo de ``J`` modulo ``p`` que anulan

    q_i(v) = (A_i . v)(B_i . v),   i = 1, ..., m.

Cuando ``k_p = 3`` el conjunto de direcciones es el plano proyectivo
``P^2(F_p)`` y no se puede enumerar para un primo grande. ``H_ZK_89`` lo
resolvio para ``k_p = 2`` con polinomios de grado ``<= 2``. Este bloque
explotan una estructura mas fina que el solucionador polinomico no ve: cada
``q_i`` **factoriza** en dos formas lineales, de modo que su conjunto de ceros
es la union de dos rectas proyectivas,

    Z(q_i) = ker(A_i)  union  ker(B_i).

Por tanto el conjunto de ceros del sistema es

    Z = union_{sigma en {A, B}^m}  interseccion_i ker(l_i^{sigma_i}),

una union finita de subespacios proyectivos. Cada interseccion se calcula con
rango exacto sobre ``F_p`` y el cardinal de la union sale por
**inclusion-exclusion**, contando los puntos de un subespacio de dimension
``d`` con

    [d]_p = (p^d - 1) / (p - 1),   [0]_p = 0.

El coste es ``O(2^D)`` con ``D <= 2^m`` subespacios distintos, independiente
de ``p``. Asi se certifica por ejemplo que para el primo de Mersenne
``2^127 - 1`` una recta mas un punto aislado suman ``p + 2`` direcciones, o
que tres formas concretas sobre ``F_7`` no dejan ninguna direccion.

Leyes exactas que se publican (todas con enteros y sin ``float``):

* con ``m = 1`` y ``A, B`` linealmente independientes el conjunto de ceros es
  la union de dos rectas distintas de ``P^2``, que se cortan en un punto, de
  modo que ``|Z| = 2p + 1``; si ``A`` y ``B`` son proporcionales las dos
  rectas coinciden y ``|Z| = p + 1``;
* si todas las formas son nulas, ``Z = P^2`` y ``|Z| = p^2 + p + 1``;
* la condicion de Chevalley-Warning ``2m < k_p`` es **suficiente** pero no
  necesaria: con ``m = 1`` y ``k_p = 3`` siempre hay direccion, mientras que
  ``m = 3`` puede no dejar ninguna aunque ``2m = 6 > 3``.

El bloque se cierra con un barrido determinista de primos pequenos que
contrasta inclusion-exclusion contra la enumeracion directa de las rayas.
"""

from .sonoridad_dof import _GeneradorCongruencial

#: Primo de Mersenne ``2^127 - 1``: demasiado grande para enumerar ``F_p``.
P_GRANDE = (1 << 127) - 1

#: Primo pequeno para contrastar con la enumeracion directa.
P_PEQUENO = 5

#: Primo del ejemplo sin direccion de levantamiento (tres formas, ``m = 3``).
P_SIN_PUNTO = 7

#: Primos del barrido determinista.
PRIMOS_BARRIDO = (3, 5, 7)

#: Semilla del generador congruencial del barrido; nunca se usa ``random``.
SEMILLA_CONO = 20261209

#: Casos por primo y numero de formas del barrido.
MUESTRAS_CONO = 60

#: Casos por primo del control ``m = 1`` (Chevalley-Warning suficiente).
MUESTRAS_UNA_FORMA = 40

#: Recta ``v0 = 0`` mas el punto aislado ``[1 : 0 : 0]``: ``|Z| = p + 2``.
A_LINEA_Y_PUNTO = ((1, 0, 0), (1, 0, 0))
B_LINEA_Y_PUNTO = ((0, 1, 0), (0, 0, 1))

#: Tres formas sobre ``F_7`` cuya interseccion de ceros es vacia.
A_SIN_PUNTO = ((0, 0, 3), (0, 1, 2), (1, 1, 5))
B_SIN_PUNTO = ((6, 2, 6), (5, 0, 0), (3, 1, 2))

#: Una sola forma no nula e independiente: dos rectas distintas, ``2p + 1``.
A_UNA_FORMA = ((1, 0, 0),)
B_UNA_FORMA = ((0, 1, 0),)

#: Una sola forma con ``B`` proporcional a ``A``: una sola recta, ``p + 1``.
A_PROPORCIONAL = ((1, 0, 0),)
B_PROPORCIONAL = ((2, 0, 0),)

#: Forma identicamente nula: ``Z = P^2``.
A_NULO = ((0, 0, 0),)
B_NULO = ((0, 0, 0),)

#: Tres formas ``v_i^2``: la interseccion es solo el origen, sin rayas.
A_TRES_PLANOS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
B_TRES_PLANOS = A_TRES_PLANOS


def _rref(filas, p):
    """Base reducida de filas de un subespacio de ``F_p^k``."""
    matriz = [[valor % p for valor in fila] for fila in filas]
    if not matriz:
        return []
    columnas = len(matriz[0])
    pivote_fila = 0
    for columna in range(columnas):
        pivote = None
        for i in range(pivote_fila, len(matriz)):
            if matriz[i][columna] % p:
                pivote = i
                break
        if pivote is None:
            continue
        matriz[pivote_fila], matriz[pivote] = matriz[pivote], matriz[pivote_fila]
        inverso = pow(matriz[pivote_fila][columna] % p, -1, p)
        matriz[pivote_fila] = [(valor * inverso) % p
                               for valor in matriz[pivote_fila]]
        for i in range(len(matriz)):
            if i != pivote_fila and matriz[i][columna] % p:
                factor = matriz[i][columna] % p
                matriz[i] = [(matriz[i][j] - factor * matriz[pivote_fila][j]) % p
                             for j in range(columnas)]
        pivote_fila += 1
        if pivote_fila == len(matriz):
            break
    return [fila for fila in matriz if any(valor % p for valor in fila)]


def _rango(filas, p):
    return len(_rref(filas, p))


def _puntos(dimension, p):
    """``[dimension]_p``: puntos de ``P^{dimension - 1}(F_p)``; ``[0]_p = 0``."""
    if dimension <= 0:
        return 0
    return (p ** dimension - 1) // (p - 1)


def _clave(filas, p):
    return tuple(tuple(fila) for fila in _rref(filas, p))


def _componentes(A, B, p):
    """Subespacios distintos de la union, con su dimension de nucleo."""
    dimension_ambiente = len(A[0])
    vistos = {}
    for mascara in range(1 << len(A)):
        filas = [B[i] if (mascara >> i) & 1 else A[i] for i in range(len(A))]
        clave = _clave(filas, p)
        vistos[clave] = dimension_ambiente - len(clave)
    return sorted(vistos.items())


def _union_proyectiva(A, B, p):
    """Cardinal exacto de la union por inclusion-exclusion."""
    dimension_ambiente = len(A[0])
    componentes = _componentes(A, B, p)
    total = 0
    for subconjunto in range(1, 1 << len(componentes)):
        filas = []
        bits = 0
        for j, (clave, _) in enumerate(componentes):
            if (subconjunto >> j) & 1:
                bits += 1
                filas.extend(clave)
        total += (_puntos(dimension_ambiente - _rango(filas, p), p)
                  if bits % 2 else -_puntos(dimension_ambiente - _rango(filas, p), p))
    return total


def _rayas(k, p):
    """Todas las rayas de ``P^{k - 1}(F_p)``, normalizadas por su primer 1."""
    vistas = set()
    for valor in range(1, p ** k):
        vector = []
        resto = valor
        for _ in range(k):
            vector.append(resto % p)
            resto //= p
        primera = next(i for i, coordenada in enumerate(vector) if coordenada)
        inverso = pow(vector[primera], -1, p)
        raya = tuple((coordenada * inverso) % p for coordenada in vector)
        if raya not in vistas:
            vistas.add(raya)
            yield raya


def _anula(A, B, vector, p):
    for Ai, Bi in zip(A, B):
        lineal_a = sum(a * x for a, x in zip(Ai, vector)) % p
        lineal_b = sum(b * x for b, x in zip(Bi, vector)) % p
        if (lineal_a * lineal_b) % p:
            return False
    return True


def _fuerza_bruta(A, B, p):
    return sum(1 for raya in _rayas(len(A[0]), p) if _anula(A, B, raya, p))


def _informe(nombre, A, B, p, enumerar=False):
    componentes = _componentes(A, B, p)
    informe = {
        "nombre": nombre,
        "formas": int(len(A)),
        "dimension": int(len(A[0])),
        "primo": int(p),
        "componentes": [
            {"rango": int(len(clave)), "dimension": int(dimension),
             "puntos": int(_puntos(dimension, p))}
            for clave, dimension in componentes
        ],
        "puntos": int(_union_proyectiva(A, B, p)),
    }
    if enumerar:
        bruto = _fuerza_bruta(A, B, p)
        informe["puntos_fuerza_bruta"] = int(bruto)
        informe["coincide"] = bool(informe["puntos"] == bruto)
    return informe


def _barrido():
    """Contraste determinista de inclusion-exclusion contra la enumeracion."""
    generador = _GeneradorCongruencial(SEMILLA_CONO)
    total = 0
    coinciden = 0
    fallos = []
    for p in PRIMOS_BARRIDO:
        for formas in (1, 2, 3):
            for _ in range(MUESTRAS_CONO):
                A = tuple(tuple(generador.siguiente() % p for _ in range(3))
                          for _ in range(formas))
                B = tuple(tuple(generador.siguiente() % p for _ in range(3))
                          for _ in range(formas))
                exacto = _union_proyectiva(A, B, p)
                bruto = _fuerza_bruta(A, B, p)
                total += 1
                if exacto == bruto:
                    coinciden += 1
                elif len(fallos) < 3:
                    fallos.append({"primo": p,
                                   "A": [list(fila) for fila in A],
                                   "B": [list(fila) for fila in B],
                                   "exacto": int(exacto), "bruto": int(bruto)})
    return {"total": total, "coinciden": coinciden,
            "fallos": total - coinciden,
            "primer_fallo": fallos[0] if fallos else None}


def _control_una_forma():
    """Con ``m = 1`` y ``k_p = 3`` siempre hay raya (Chevalley-Warning)."""
    generador = _GeneradorCongruencial(SEMILLA_CONO + 1)
    total = 0
    minimo = None
    for p in PRIMOS_BARRIDO:
        for _ in range(MUESTRAS_UNA_FORMA):
            A = (tuple(generador.siguiente() % p for _ in range(3)),)
            B = (tuple(generador.siguiente() % p for _ in range(3)),)
            puntos = _union_proyectiva(A, B, p)
            total += 1
            if minimo is None or puntos < minimo:
                minimo = puntos
    return {"total": total, "minimo": int(minimo),
            "siempre_hay_raya": bool(minimo is not None and minimo >= 1)}


def auditar_cono_cuadratico():
    """H_ZK_95: descomposicion en subespacios del cono cuadratico."""
    grande = _informe("linea_y_punto_grande", A_LINEA_Y_PUNTO, B_LINEA_Y_PUNTO,
                      P_GRANDE)
    pequeno = _informe("linea_y_punto_pequeno", A_LINEA_Y_PUNTO, B_LINEA_Y_PUNTO,
                       P_PEQUENO, enumerar=True)
    sin_punto = _informe("sin_punto", A_SIN_PUNTO, B_SIN_PUNTO, P_SIN_PUNTO,
                         enumerar=True)
    una_forma = _informe("una_forma", A_UNA_FORMA, B_UNA_FORMA, P_PEQUENO,
                         enumerar=True)
    proporcional = _informe("proporcional", A_PROPORCIONAL, B_PROPORCIONAL,
                            P_PEQUENO, enumerar=True)
    plano_nulo = _informe("plano_nulo", A_NULO, B_NULO, P_PEQUENO, enumerar=True)
    tres_planos = _informe("tres_planos", A_TRES_PLANOS, B_TRES_PLANOS,
                           P_PEQUENO, enumerar=True)
    barrido = _barrido()
    control = _control_una_forma()
    suma_componentes = sum(componente["puntos"]
                           for componente in grande["componentes"])
    leyes = {
        "recta_y_punto_primo_grande": bool(grande["puntos"] == P_GRANDE + 2),
        "recta_y_punto_primo_pequeno": bool(
            pequeno["puntos"] == P_PEQUENO + 2 and pequeno["coincide"]),
        "componentes_anidadas": bool(
            len(grande["componentes"]) == 4
            and grande["puntos"] != suma_componentes),
        "sin_punto": bool(sin_punto["puntos"] == 0 and sin_punto["coincide"]),
        "una_forma_independiente": bool(
            una_forma["puntos"] == 2 * P_PEQUENO + 1 and una_forma["coincide"]),
        "forma_proporcional": bool(
            proporcional["puntos"] == P_PEQUENO + 1 and proporcional["coincide"]),
        "plano_totalmente_nulo": bool(
            plano_nulo["puntos"] == P_PEQUENO ** 2 + P_PEQUENO + 1
            and plano_nulo["coincide"]),
        "tres_planos_sin_raya": bool(
            tres_planos["puntos"] == 0 and tres_planos["coincide"]),
        "chevalley_suficiente": bool(control["siempre_hay_raya"]),
        "chevalley_no_necesaria": bool(
            sin_punto["puntos"] == 0 and 2 * sin_punto["formas"] >= sin_punto["dimension"]),
        "inclusion_exclusion_exacta": bool(barrido["fallos"] == 0),
    }
    return {
        "metodo": "union_de_subespacios_proyectivos_por_rango",
        "campo": "F_p con p entero",
        "ley_puntos_subespacio": "[d]_p = (p^d - 1) / (p - 1)",
        "casos": {
            "linea_y_punto_grande": grande,
            "linea_y_punto_pequeno": pequeno,
            "sin_punto": sin_punto,
            "una_forma": una_forma,
            "proporcional": proporcional,
            "plano_nulo": plano_nulo,
            "tres_planos": tres_planos,
        },
        "barrido": barrido,
        "control_una_forma": control,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_cono_cuadratico(resultado):
    """Recomputa el bloque y exige la descomposicion exacta."""
    esperado = auditar_cono_cuadratico()
    if resultado != esperado:
        raise AssertionError("el bloque de cono cuadratico no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley del cono cuadratico falla")
    if resultado["casos"]["linea_y_punto_grande"]["puntos"] != P_GRANDE + 2:
        raise AssertionError("el primo grande no da p + 2 direcciones")
    if resultado["barrido"]["total"] != 3 * 3 * MUESTRAS_CONO:
        raise AssertionError("el barrido no cubre los casos previstos")
    if resultado["barrido"]["fallos"]:
        raise AssertionError("inclusion-exclusion no coincide con la enumeracion")
    if resultado["casos"]["sin_punto"]["puntos"] != 0:
        raise AssertionError("el ejemplo de F_7 deberia no dejar direccion")
