"""Restriccion cristalografica: ``phi(n) <= d`` (H_ZK_98).

Un cristal es un reticulo ``Z^d`` con un grupo finito de simetrias. La
pregunta basica es que ordenes de rotacion caben. La respuesta no es
geometrica sino aritmetica, y es el primer eslabon serio de la capa de
simetria del corpus (``H_ZK_74..H_ZK_76`` midio la torsion de los solidos
platonicos; aqui se mide que simetrias son *posibles*).

**El teorema.** Si ``M`` es una matriz entera ``d x d`` de orden finito
``n``, entonces

    phi(n) <= d,

donde ``phi`` es la funcion de Euler. La prueba es de dos lineas: ``M`` tiene
un autovalor ``zeta`` que es raiz ``n``-esima primitiva de la unidad, luego el
polinomio minimo de ``M`` es multiplo del polinomio ciclotomico ``Phi_n``, y

    deg(charpoly M) = d  >=  deg(minpoly M)  >=  deg(Phi_n) = phi(n).

No se usa geometria, ni ``float``, ni el teorema de Bieberbach: solo que
``Phi_n`` es irreducible sobre ``Q`` y tiene grado ``phi(n)``.

**Consecuencias exactas que se certifican.**

* En el plano (``d = 2``) los ordenes posibles son exactamente
  ``1, 2, 3, 4, 6``. El orden 5 es imposible porque ``phi(5) = 4 > 2``.
* En el espacio (``d = 3``) los ordenes posibles son **los mismos** ``1, 2, 3,
  4, 6``: ``phi(8) = 4 > 3`` y ``phi(5) = 4 > 3``. La tridimensionalidad no
  compra ninguna simetria nueva.
* En ``d = 4`` aparecen ``5, 8, 10, 12`` (todos con ``phi(n) = 4``). El primer
  orden nuevo es el 5, y exige *cuatro* dimensiones enteras.

**El puente con lo cuasipériodico.** Que el 5 no quepa en ``Z^2`` no significa
que no exista: significa que no existe *periodicamente*. La rotacion de 72
grados tiene coseno ``2cos(72) = (sqrt(5) - 1)/2 = phi - 1``, que vive en
``Z[phi]`` (el anillo de enteros de ``Q(sqrt(5))``), no en ``Z``. El bloque
certifica esa identidad con aritmetica exacta de pares ``(a, b)`` que
representan ``a + b*phi``:

    (phi - 1)^2 + (phi - 1) - 1 = 0,

de modo que ``2cos(72)`` es raiz de ``x^2 + x - 1``. Esa es la razon
aritmetica por la que el Penrose existe y el cristal de orden 5 no: el mismo
numero, distinto anillo.

**Contraste exhaustivo.** Sobre la familia acotada de matrices ``2 x 2`` con
entradas en ``[-2, 2]`` se calcula el orden exacto por potencias (hasta 12;
si no vuelve a la identidad, el orden es infinito). Los ordenes finitos que
aparecen son exactamente ``1, 2, 3, 4, 6``, y en todos ellos ``Phi_n`` divide
al polinomio caracteristico. El contraste no sustituye al teorema: lo ilustra
y detecta errores de implementacion.

Todo es aritmetica entera exacta: cero ``float``, cero red, cero azar.
"""

#: Dimensiones que se tabulan.
DIMENSIONES = (1, 2, 3, 4, 5, 6, 7, 8)

#: Cota de ordenes que se examinan.
ORDEN_MAXIMO = 30

#: Entradas de la familia acotada de matrices ``2 x 2``.
ENTRADAS = (-2, -1, 0, 1, 2)

#: Exponente hasta el que se busca la identidad en la familia acotada.
POTENCIA_MAXIMA = 12


# ---------------------------------------------------------------------------
# Polinomios con coeficientes enteros: lista con el grado en la ultima posicion.
# ---------------------------------------------------------------------------

def _limpiar(poli):
    poli = list(poli)
    while len(poli) > 1 and poli[-1] == 0:
        poli.pop()
    return poli


def _suma(izquierda, derecha):
    n = max(len(izquierda), len(derecha))
    return _limpiar([(izquierda[i] if i < len(izquierda) else 0)
                     + (derecha[i] if i < len(derecha) else 0)
                     for i in range(n)])


def _resta(izquierda, derecha):
    n = max(len(izquierda), len(derecha))
    return _limpiar([(izquierda[i] if i < len(izquierda) else 0)
                     - (derecha[i] if i < len(derecha) else 0)
                     for i in range(n)])


def _producto(izquierda, derecha):
    salida = [0] * (len(izquierda) + len(derecha) - 1)
    for i, a in enumerate(izquierda):
        if a:
            for j, b in enumerate(derecha):
                if b:
                    salida[i + j] += a * b
    return _limpiar(salida)


def _division_exacta(numerador, denominador):
    """Cociente entero exacto, o ``None`` si la division no es exacta."""
    resto = _limpiar(numerador)
    denominador = _limpiar(denominador)
    if denominador == [0]:
        raise ZeroDivisionError("divisor nulo")
    grado = len(denominador) - 1
    cociente = [0] * max(1, len(resto) - grado)
    while len(resto) - 1 >= grado and resto != [0]:
        if resto[-1] % denominador[-1]:
            return None
        coeficiente = resto[-1] // denominador[-1]
        desplazamiento = len(resto) - grado - 1
        cociente[desplazamiento] = coeficiente
        for i in range(len(denominador)):
            resto[desplazamiento + i] -= coeficiente * denominador[i]
        resto = _limpiar(resto)
    if resto != [0]:
        return None
    return _limpiar(cociente)


def _grado(poli):
    return len(_limpiar(poli)) - 1


def _es_cero(poli):
    return _limpiar(poli) == [0]


# ---------------------------------------------------------------------------
# Aritmetica de Z[phi]: pares (a, b) que representan a + b*phi, phi^2 = phi + 1.
# ---------------------------------------------------------------------------

def _f_suma(izquierda, derecha):
    return (izquierda[0] + derecha[0], izquierda[1] + derecha[1])


def _f_producto(izquierda, derecha):
    a, b = izquierda
    c, d = derecha
    # (a + b phi)(c + d phi) = ac + (ad + bc) phi + bd phi^2
    #                        = (ac + bd) + (ad + bc + bd) phi
    return (a * c + b * d, a * d + b * c + b * d)


def _f_norma(valor):
    """Norma de ``a + b*phi``: ``a^2 + a b - b^2``."""
    a, b = valor
    return a * a + a * b - b * b


#: ``phi - 1``: el coseno doble de 72 grados.
COS_DOBLE_72 = (-1, 1)


# ---------------------------------------------------------------------------
# Polinomios ciclotomicos y funcion de Euler.
# ---------------------------------------------------------------------------

def _divisores(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def _totiente(n):
    """Funcion de Euler por factorizacion exacta, sin tablas."""
    resultado = 1
    resto = n
    factor = 2
    while factor * factor <= resto:
        if resto % factor == 0:
            potencia = 1
            while resto % factor == 0:
                resto //= factor
                potencia *= factor
            resultado *= potencia - potencia // factor
        factor += 1
    if resto > 1:
        resultado *= resto - 1
    return resultado


def _ciclotomica(n, cache):
    """``Phi_n`` por la recursion ``x^n - 1 = prod_{d|n} Phi_d``."""
    if n in cache:
        return cache[n]
    poli = [-1] + [0] * (n - 1) + [1]
    for d in _divisores(n):
        if d < n:
            poli = _division_exacta(poli, _ciclotomica(d, cache))
    cache[n] = poli
    return poli


# ---------------------------------------------------------------------------
# Matrices enteras y su orden exacto.
# ---------------------------------------------------------------------------

def _identidad(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def _matmul(izquierda, derecha):
    d = len(izquierda)
    return [[sum(izquierda[i][k] * derecha[k][j] for k in range(d))
             for j in range(d)] for i in range(d)]


def _orden_exacto(matriz, limite):
    """Orden de la matriz, o ``0`` si no vuelve a la identidad hasta ``limite``."""
    d = len(matriz)
    identidad = _identidad(d)
    potencia = _identidad(d)
    for exponente in range(1, limite + 1):
        potencia = _matmul(potencia, matriz)
        if potencia == identidad:
            return exponente
    return 0


def _companera(poli):
    """Matriz companera de un polinomio monico (autovalores = raices)."""
    poli = _limpiar(poli)
    d = len(poli) - 1
    matriz = [[0] * d for _ in range(d)]
    for i in range(1, d):
        matriz[i][i - 1] = 1
    for i in range(d):
        matriz[i][d - 1] = -poli[i]
    return matriz


def _charpoly(matriz):
    """Polinomio caracteristico por el algoritmo de Faddeev-Le Verrier."""
    d = len(matriz)
    identidad = _identidad(d)
    coeficientes = [1]
    acumulada = [[0] * d for _ in range(d)]
    for k in range(1, d + 1):
        acumulada = _matmul(matriz,
                            [[acumulada[i][j] + (coeficientes[-1] if i == j
                                                 else 0)
                              for j in range(d)] for i in range(d)])
        traza = sum(acumulada[i][i] for i in range(d))
        if traza % k:
            raise AssertionError("Faddeev-Le Verrier deja de ser entero")
        coeficientes.append(-(traza // k))
    # coeficientes = [1, c_{d-1}, ..., c_0] -> lista con el grado al final
    return _limpiar(list(reversed(coeficientes)))


def _familia_acotada():
    """Las ``5^4`` matrices ``2 x 2`` con entradas en ``ENTRADAS``."""
    salida = []
    for a in ENTRADAS:
        for b in ENTRADAS:
            for c in ENTRADAS:
                for d in ENTRADAS:
                    salida.append([[a, b], [c, d]])
    return salida


# ---------------------------------------------------------------------------
# Certificados del bloque.
# ---------------------------------------------------------------------------

def _tabla_dimensiones(cache, construcciones):
    """Ordenes admisibles por dimension, con testigo construido."""
    tabla = []
    for d in DIMENSIONES:
        teorico = [n for n in range(1, ORDEN_MAXIMO + 1)
                   if _totiente(n) <= d]
        construidos = []
        for n in teorico:
            if n not in construcciones:
                construcciones[n] = _companera(_ciclotomica(n, cache))
            matriz = construcciones[n]
            if len(matriz) < d:
                matriz = [fila + [0] * (d - len(fila)) for fila in matriz]
                matriz += [[0] * d for _ in range(d - len(matriz))]
                for i in range(len(construcciones[n]), d):
                    matriz[i][i] = 1
            if _orden_exacto(matriz, n) != n:
                raise AssertionError("el testigo ciclotomico no tiene orden n")
            construidos.append(n)
        tabla.append({"d": int(d), "admite": teorico,
                      "construidos": construidos,
                      "grados": {str(n): _grado(_ciclotomica(n, cache))
                                 for n in teorico}})
    return tabla


def _contraste_familia(cache):
    """Ordenes finitos que aparecen en la familia acotada ``2 x 2``."""
    observados = {}
    divisibles = True
    ejemplos = []
    for matriz in _familia_acotada():
        orden = _orden_exacto(matriz, POTENCIA_MAXIMA)
        if not orden:
            continue
        observados[orden] = observados.get(orden, 0) + 1
        caracteristico = _charpoly(matriz)
        if _division_exacta(caracteristico,
                            _ciclotomica(orden, cache)) is None:
            divisibles = False
        if len(ejemplos) < 6 and orden not in [e["orden"] for e in ejemplos]:
            ejemplos.append({"matriz": [fila[:] for fila in matriz],
                             "orden": int(orden),
                             "charpoly": caracteristico})
    return {
        "familia": len(_familia_acotada()),
        "ordenes": {str(n): observados[n] for n in sorted(observados)},
        "ordenes_lista": sorted(observados),
        "divisibilidad": bool(divisibles),
        "ejemplos": ejemplos,
        "potencia_maxima": POTENCIA_MAXIMA,
    }


def _cota_de_phi(d, orden):
    return _totiente(orden) <= d


def auditar_cristalografia():
    """H_ZK_98: ``phi(n) <= d`` para toda simetria entera de orden ``n``."""
    cache = {1: [-1, 1]}
    construcciones = {}

    # 1. Las ciclotomicas se verifican contra x^n - 1 y contra phi(n).
    verificadas = True
    grados = {}
    for n in range(1, ORDEN_MAXIMO + 1):
        poli = _ciclotomica(n, cache)
        grados[n] = _grado(poli)
        if _grado(poli) != _totiente(n):
            verificadas = False
        if _division_exacta([-1] + [0] * (n - 1) + [1], poli) is None:
            verificadas = False
        for k in range(1, n):
            if _division_exacta([-1] + [0] * (k - 1) + [1], poli) is not None:
                verificadas = False

    # 2. Tabla por dimension y construccion reciproca.
    tabla = _tabla_dimensiones(cache, construcciones)
    plano = [fila for fila in tabla if fila["d"] == 2][0]["admite"]
    espacio = [fila for fila in tabla if fila["d"] == 3][0]["admite"]
    cuatro = [fila for fila in tabla if fila["d"] == 4][0]["admite"]

    # 3. El orden 5 exige cuatro dimensiones.
    phi_cinco = _ciclotomica(5, cache)
    cinco = {
        "grado": _grado(phi_cinco),
        "polinomio": phi_cinco,
        "cabe_en_dos": _grado(phi_cinco) <= 2,
        "cabe_en_tres": _grado(phi_cinco) <= 3,
        "cabe_en_cuatro": _grado(phi_cinco) <= 4,
        "orden_companera": _orden_exacto(_companera(phi_cinco), 5),
        "cinco_en_plano": 5 in plano,
        "cinco_en_espacio": 5 in espacio,
        "cinco_en_cuatro": 5 in cuatro,
    }

    # 4. El 5 vive en Z[phi]: 2cos(72) = phi - 1 es raiz de x^2 + x - 1.
    cuadrado = _f_producto(COS_DOBLE_72, COS_DOBLE_72)
    combinacion = _f_suma(_f_suma(cuadrado, COS_DOBLE_72), (-1, 0))
    aureo = {
        "cos_doble_72": list(COS_DOBLE_72),
        "cuadrado": list(cuadrado),
        "identidad": list(combinacion),
        "anula": combinacion == (0, 0),
        "norma": _f_norma(COS_DOBLE_72),
        "phi_cumple": (1 * 1 - 1 - 1) == -1,
        "cos_36_es_phi": [0, 1],
    }

    # 5. Contraste exhaustivo sobre la familia acotada.
    contraste = _contraste_familia(cache)

    # 6. Falsadores: no hay orden 5 con d < 4.
    falsadores = {
        "orden_5_en_dos": bool(5 in plano),
        "orden_5_en_tres": bool(5 in espacio),
        "orden_8_en_tres": bool(8 in espacio),
        "orden_12_en_tres": bool(12 in espacio),
        "orden_5_en_cuatro": bool(5 in cuatro),
        "orden_12_en_cuatro": bool(12 in cuatro),
    }

    leyes = {
        "ciclotomicas_exactas": bool(verificadas),
        "grados_iguales_a_phi": bool(
            all(grados[n] == _totiente(n) for n in grados)),
        "cota_phi_en_la_familia": bool(
            all(_cota_de_phi(2, orden)
                for orden in contraste["ordenes_lista"])),
        "divisibilidad_en_la_familia": bool(contraste["divisibilidad"]),
        "construccion_reciproca": bool(
            all(fila["admite"] == fila["construidos"] for fila in tabla)),
        "plano_y_espacio_iguales": bool(plano == espacio),
        "plano_es_clasico": bool(plano == [1, 2, 3, 4, 6]),
        "cinco_exige_cuatro": bool(
            cinco["grado"] == 4
            and not cinco["cabe_en_dos"]
            and not cinco["cabe_en_tres"]
            and cinco["cabe_en_cuatro"]
            and cinco["orden_companera"] == 5
            and not cinco["cinco_en_plano"]
            and not cinco["cinco_en_espacio"]
            and cinco["cinco_en_cuatro"]),
        "cinco_vive_en_z_phi": bool(aureo["anula"]),
    }
    return {
        "metodo": "ciclotomica_y_cota_de_euler",
        "campo": "int",
        "dimensiones": list(DIMENSIONES),
        "orden_maximo": ORDEN_MAXIMO,
        "tabla": tabla,
        "plano": plano,
        "espacio": espacio,
        "cuatro": cuatro,
        "cinco": cinco,
        "aureo": aureo,
        "contraste": contraste,
        "falsadores": falsadores,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_cristalografia(resultado):
    """Recomputa el bloque y exige la cota, el 5 y el contraste."""
    esperado = auditar_cristalografia()
    if resultado != esperado:
        raise AssertionError("el bloque de cristalografia no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de cristalografia falla")
    if resultado["plano"] != [1, 2, 3, 4, 6]:
        raise AssertionError("el plano no admite exactamente 1,2,3,4,6")
    if resultado["cinco"]["grado"] != 4:
        raise AssertionError("Phi_5 no tiene grado 4")
    if not resultado["cinco"]["cabe_en_cuatro"]:
        raise AssertionError("el orden 5 no cabe en cuatro dimensiones")
    if not resultado["aureo"]["anula"]:
        raise AssertionError("2cos(72) no anula x^2 + x - 1")
    if resultado["contraste"]["ordenes_lista"] != [1, 2, 3, 4, 6]:
        raise AssertionError("la familia acotada no da solo 1,2,3,4,6")
