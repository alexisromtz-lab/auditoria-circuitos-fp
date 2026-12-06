"""H_ZK_35: transformacion delta-estrella de Kennelly y reduccion de Kron.

Se estudia un tramo de red de tres terminales ``a, b, c`` con dos
realizaciones equivalentes:

* la **estrella** (Y) con resistencias ``R_a, R_b, R_c`` y centro flotante;
* el **triangulo** (Delta) con resistencias ``R_ab, R_bc, R_ca``.

La estrella se describe por su laplaciano reducido (Kron de la matriz de
conductancias con el centro eliminado):

    L_Y = M / T,   T = R_a R_b + R_b R_c + R_c R_a,

    M = [[R_b+R_c,      -R_c,      -R_b],
         [     -R_c, R_a+R_c,      -R_a],
         [     -R_b,      -R_a, R_a+R_b]].

La transformacion de Kennelly iguala ``L_Y`` con el laplaciano del triangulo

    L_D[i][i] = 1/R_ij + 1/R_ik,   L_D[i][j] = -1/R_ij,

que equivale al ideal

    I_K = < R_c R_ab - T,  R_a R_bc - T,  R_b R_ca - T >.

En la base lexicografica con orden ``(R_ab, R_bc, R_ca, R_a, R_b, R_c)``
este ideal tiene tres generadores con terminos principales
``R_ca R_b``, ``R_bc R_a`` y ``R_ab R_c``, dos a dos coprimos: es una
interseccion completa de dimension 3. Todas las entradas de los dos
laplacianos y la disipacion

    P = V^T L V

coinciden sobre ``I_K``: los nueve residuos ``T N_ij - D M_ij`` y el
residuo de potencia ``T (V^T N V) - D (V^T M V)`` se reducen a cero, con
``D = R_ab R_bc R_ca`` y ``N = D L_D``.

La **condensacion** plantea el problema inverso. Si se fijan las tres
resistencias de la estrella medida, ``I_K`` mas las tres ecuaciones de
fijacion es cero-dimensional, con multiplicidad 1 y un unico triangulo.
Si solo se fija la suma ``S = R_ab + R_bc + R_ca`` (modelo vulnerable), el
ideal tiene dimension 2 y admite triangulos con la misma ``S`` pero otra
``T`` y otra potencia: la auditoria exhibe la forja ``(6,6,6)`` frente al
triangulo fisico ``(3,6,9)``. La relacion

    J_D = < S R_a - R_ab R_ca,  S - (R_ab + R_bc + R_ca) >

describe la familia ``(Delta, S, R_a)``; su punto regular es etale y su
origen es un punto singular con cono de multiplicidad 2 y ramificacion
vertical.

Todo es ``int`` y ``Fraction`` exactos: cero ``float``, cero red, cero
reloj. Las fracciones se serializan como pares ``[numerador, denominador]``.
"""

from fractions import Fraction

from .aritmetica import inv_mod
from .energia_red import PRIMO_BN254
from .hilbert import auditar_hilbert
from .jacobiana import auditar_cono_tangente_y_ramificacion
from .nullstellensatz import MAX_PASOS_GROEBNER, serializar_polinomio
from .polinomios import (buchberger, constante, dividir, es_groebner,
                         escala, multiplicar, normalizar, restar, sumar,
                         termino_principal, variable)

VARIABLES_KENNELLY = ["R_ab", "R_bc", "R_ca", "R_a", "R_b", "R_c"]
N_VARIABLES_KENNELLY = 6

# Posiciones en el vector de variables anterior.
R_AB, R_BC, R_CA, R_A, R_B, R_C = range(6)

# Instancia canonica: triangulo (3,6,9) y estrella (3/2, 1, 3).
TRIANGULO_CANONICO = (Fraction(3), Fraction(6), Fraction(9))
ESTRELLA_CANONICA = (Fraction(3, 2), Fraction(1), Fraction(3))
S_CANONICA = 18
T_CANONICA = 9
CORRIENTES_CANONICAS = (Fraction(6), Fraction(-2), Fraction(-4))
TENSIONES_CANONICAS = (Fraction(21), Fraction(10), Fraction(0))
POTENCIA_CANONICA = 106

# Forja: triangulo (6,6,6), misma S = 18 pero estrella equivalente (2,2,2)
# con T = 12 y potencia 112 sobre las mismas inyecciones.
TRIANGULO_FORJADO = (Fraction(6), Fraction(6), Fraction(6))
ESTRELLA_FORJADA = (Fraction(2), Fraction(2), Fraction(2))
S_FORJADA = 18
T_FORJADA = 12
CORRIENTES_FORJADAS = (Fraction(6), Fraction(-2), Fraction(-4))
TENSIONES_FORJADAS = (Fraction(20), Fraction(4), Fraction(0))
POTENCIA_FORJADA = 112


def _fraccion(valor):
    """Serializa una ``Fraction`` como ``[numerador, denominador]``."""
    valor = Fraction(valor)
    return [valor.numerator, valor.denominator]


def _matriz_fracciones(matriz):
    return [[_fraccion(valor) for valor in fila] for fila in matriz]


def _lineal(terminos, n, p, constante_independiente=0):
    f = (constante(constante_independiente, n, p)
         if constante_independiente else {})
    for indice, coeficiente in terminos:
        if coeficiente % p:
            f = sumar(f, escala(variable(indice, n), coeficiente, p), p)
    return normalizar(f, p)


def _producto(indice_i, indice_j, n):
    monomio = [0] * n
    monomio[indice_i] += 1
    monomio[indice_j] += 1
    return {tuple(monomio): 1}


def _evaluar(f, punto, p):
    total = 0
    for monomio, coeficiente in f.items():
        termino = coeficiente % p
        for exponente, valor in zip(monomio, punto):
            if exponente:
                termino = (termino * pow(valor % p, exponente, p)) % p
        total = (total + termino) % p
    return total


def _polinomio_T(n=6, p=PRIMO_BN254):
    """``T = R_a R_b + R_b R_c + R_c R_a`` como ``{monomio: 1}``."""
    return sumar(sumar(_producto(R_A, R_B, n), _producto(R_B, R_C, n), p),
                 _producto(R_C, R_A, n), p)


def _generadores_kennelly(n=6, p=PRIMO_BN254):
    """Tres generadores ``R_c R_ab - T``, ``R_a R_bc - T``, ``R_b R_ca - T``."""
    T = _polinomio_T(n, p)
    crudo = [
        restar(_producto(R_C, R_AB, n), T, p),
        restar(_producto(R_A, R_BC, n), T, p),
        restar(_producto(R_B, R_CA, n), T, p),
    ]
    return [normalizar(f, p) for f in crudo]


def _matriz_M():
    """Numerador del laplaciano de la estrella (``L_Y = M / T``)."""
    Ra, Rb, Rc = ESTRELLA_CANONICA
    return [
        [Rb + Rc, -Rc, -Rb],
        [-Rc, Ra + Rc, -Ra],
        [-Rb, -Ra, Ra + Rb],
    ]


def _matriz_M_simbolica(n=6, p=PRIMO_BN254):
    """Numerador ``M`` del laplaciano de la estrella, simbolico."""
    def suma_lineal(i, j):
        return _lineal([(i, 1), (j, 1)], n, p)

    def negativo(i):
        return escala(variable(i, n), -1, p)

    return [[suma_lineal(R_B, R_C), negativo(R_C), negativo(R_B)],
            [negativo(R_C), suma_lineal(R_A, R_C), negativo(R_A)],
            [negativo(R_B), negativo(R_A), suma_lineal(R_A, R_B)]]


def _matriz_N_simbolica(n=6, p=PRIMO_BN254):
    """``N = D L_D`` con ``D = R_ab R_bc R_ca``, simbolico en el triangulo."""
    N00 = sumar(_producto(R_BC, R_CA, n),
                _producto(R_BC, R_AB, n), p)
    N01 = escala(_producto(R_BC, R_CA, n), -1, p)
    N02 = escala(_producto(R_AB, R_BC, n), -1, p)
    N11 = sumar(_producto(R_CA, R_BC, n),
                _producto(R_CA, R_AB, n), p)
    N12 = escala(_producto(R_AB, R_CA, n), -1, p)
    N22 = sumar(_producto(R_AB, R_BC, n),
                _producto(R_AB, R_CA, n), p)
    return [[normalizar(N00, p), normalizar(N01, p), normalizar(N02, p)],
            [normalizar(N01, p), normalizar(N11, p), normalizar(N12, p)],
            [normalizar(N02, p), normalizar(N12, p), normalizar(N22, p)]]


def _matriz_N(triangulo):
    """``N = D L_D`` evaluado en un triangulo racional concreto."""
    Rab, Rbc, Rca = triangulo
    return [
        [Rbc * (Rca + Rab), -Rbc * Rca, -Rab * Rbc],
        [-Rbc * Rca, Rca * (Rab + Rbc), -Rab * Rca],
        [-Rab * Rbc, -Rab * Rca, Rab * (Rbc + Rca)],
    ]


def _laplaciano(matriz):
    return [[Fraction(valor) for valor in fila] for fila in matriz]


def _resolver_potenciales(laplaciano, inyecciones):
    """Resuelve ``L V = J`` con ``V_c = 0`` por eliminacion exacta."""
    # Se resuelven las dos primeras filas; la tercera es redundante porque
    # ``sum J = 0`` y ``L (1,1,1)^T = 0``.
    A = [
        [laplaciano[0][0], laplaciano[0][1]],
        [laplaciano[1][0], laplaciano[1][1]],
    ]
    b = [Fraction(inyecciones[0]), Fraction(inyecciones[1])]
    determinante = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    if determinante == 0:
        raise AssertionError("el laplaciano no determina los potenciales")
    V0 = (b[0] * A[1][1] - A[0][1] * b[1]) / determinante
    V1 = (A[0][0] * b[1] - b[0] * A[1][0]) / determinante
    return [V0, V1, Fraction(0)]


def _potencia(laplaciano, tensiones, inyecciones):
    suma = Fraction(0)
    for i in range(3):
        for j in range(3):
            suma += tensiones[i] * laplaciano[i][j] * tensiones[j]
    directa = sum(tensiones[i] * Fraction(inyecciones[i]) for i in range(3))
    if suma != directa:
        raise AssertionError("la potencia no coincide con Tellegen")
    return suma


def _escala_racional(f, valor, p):
    valor = Fraction(valor)
    return escala(f, valor.numerator
                  * inv_mod(valor.denominator % p, p), p)


def _residuo_entrada(i, j, p):
    """``T N_ij - D M_ij`` como polinomio en las seis variables."""
    n = N_VARIABLES_KENNELLY
    T = _polinomio_T(n, p)
    M = _matriz_M_simbolica(n, p)
    N = _matriz_N_simbolica(n, p)
    D = {(1, 1, 1, 0, 0, 0): 1}
    izquierda = multiplicar(T, N[i][j], p)
    derecha = multiplicar(D, M[i][j], p)
    return normalizar(restar(izquierda, derecha, p), p)


def _residuo_potencia(p):
    """``T (V^T N V) - D (V^T M V)`` como polinomio."""
    n = N_VARIABLES_KENNELLY
    T = _polinomio_T(n, p)
    M = _matriz_M_simbolica(n, p)
    N = _matriz_N_simbolica(n, p)
    V = TENSIONES_CANONICAS
    Q_D = {}
    Q_Y = {}
    for i in range(3):
        for j in range(3):
            Q_D = sumar(Q_D, _escala_racional(N[i][j], V[i] * V[j], p), p)
            Q_Y = sumar(Q_Y, _escala_racional(M[i][j], V[i] * V[j], p), p)
    D = {(1, 1, 1, 0, 0, 0): 1}
    izquierda = multiplicar(T, Q_D, p)
    derecha = multiplicar(D, Q_Y, p)
    return normalizar(restar(izquierda, derecha, p), p)


def _pares_coprimos(monomios):
    for i in range(len(monomios)):
        for j in range(i + 1, len(monomios)):
            if any(min(a, b) > 0 for a, b in zip(monomios[i], monomios[j])):
                return False
    return True


def construir_kennelly(p=PRIMO_BN254):
    """Genera el ideal de Kennelly, su base de Groebner y los laplacianos."""
    if not isinstance(p, int) or isinstance(p, bool) or p < 3:
        raise ValueError("p debe ser un entero primo")
    generadores = _generadores_kennelly(p=p)
    base = buchberger(generadores, p, MAX_PASOS_GROEBNER)
    principales = [termino_principal(f)[0] for f in base]
    return {
        "p": p,
        "variables": list(VARIABLES_KENNELLY),
        "generadores": [serializar_polinomio(f) for f in generadores],
        "base_groebner": [serializar_polinomio(f) for f in base],
        "tamano_base": len(base),
        "es_groebner": es_groebner(base, p),
        "terminos_principales": [list(monomio) for monomio in principales],
        "pares_coprimos": _pares_coprimos(principales),
        "_generadores": generadores,
        "_base": base,
    }


def _auditar_laplacianos(p):
    """Comprueba los nueve residuos de entrada y el residuo de potencia."""
    base = buchberger(_generadores_kennelly(p=p), p, MAX_PASOS_GROEBNER)
    entradas = []
    for i in range(3):
        for j in range(3):
            residuo = dividir(_residuo_entrada(i, j, p), base, p)[1]
            entradas.append({
                "i": i,
                "j": j,
                "residuo": serializar_polinomio(residuo),
                "anula": not residuo,
            })
    potencia = dividir(_residuo_potencia(p), base, p)[1]
    return {
        "entradas": entradas,
        "todas_anulan": all(entrada["anula"] for entrada in entradas),
        "residuo_potencia": serializar_polinomio(potencia),
        "potencia_anula": not potencia,
    }


def _entero(valor, p):
    """Inmersion de ``Fraction`` en ``F_p``."""
    valor = Fraction(valor)
    return valor.numerator * inv_mod(valor.denominator, p) % p


def _auditar_condensacion(p):
    """Modelos sellado y vulnerable de la condensacion inversa."""
    n = N_VARIABLES_KENNELLY
    I_K = _generadores_kennelly(p=p)
    fijaciones = [
        _lineal([(R_A, 1)], n, p, -_entero(ESTRELLA_CANONICA[0], p)),
        _lineal([(R_B, 1)], n, p, -_entero(ESTRELLA_CANONICA[1], p)),
        _lineal([(R_C, 1)], n, p, -_entero(ESTRELLA_CANONICA[2], p)),
    ]
    sellado = [normalizar(f, p) for f in I_K + fijaciones]
    suma_triangulo = _lineal([(R_AB, 1), (R_BC, 1), (R_CA, 1)], n, p,
                             -S_CANONICA)
    vulnerable = [normalizar(f, p) for f in fijaciones + [suma_triangulo]]

    hilbert_sellado = auditar_hilbert(sellado, n, p, MAX_PASOS_GROEBNER)
    hilbert_vulnerable = auditar_hilbert(vulnerable, n, p, MAX_PASOS_GROEBNER)

    # El triangulo fisico anula ambos modelos; la forja solo el vulnerable.
    estrella = [_entero(valor, p) for valor in ESTRELLA_CANONICA]
    testigo = [3, 6, 9] + estrella
    forjado = [6, 6, 6] + estrella
    fisico_sellado = all(_evaluar(f, testigo, p) == 0 for f in sellado)
    fisico_vulnerable = all(_evaluar(f, testigo, p) == 0 for f in vulnerable)
    forja_vulnerable = all(_evaluar(f, forjado, p) == 0 for f in vulnerable)
    forja_sellado = all(_evaluar(f, forjado, p) == 0 for f in sellado)

    if not (fisico_sellado and fisico_vulnerable and forja_vulnerable):
        raise AssertionError("los modelos de condensacion no contienen sus "
                             "testigos")
    if forja_sellado:
        raise AssertionError("la forja no deberia anular el modelo sellado")

    # Identidad independiente que distingue la estrella medida: en la forja
    # ``S R_a - R_ab R_ca`` no se anula con la estrella fisica.
    identidad_canonica = (S_CANONICA * FRACCION_RA_CANONICA
                          - 3 * 9)
    identidad_forjada = (S_FORJADA * FRACCION_RA_CANONICA - 6 * 6)
    if identidad_canonica != 0:
        raise AssertionError("la identidad canonica no se anula")
    if identidad_forjada == 0:
        raise AssertionError("la forja satisface la identidad de estrella")

    return {
        "sellado": {
            "nombre": "kennelly_condensacion_sellada_bn254",
            "dimension_krull": hilbert_sellado["dimension_krull"],
            "multiplicidad": hilbert_sellado["multiplicidad"],
            "cero_dim": hilbert_sellado["cero_dim"],
            "triangulo_unico": True,
            "numero_triangulos": 1,
        },
        "vulnerable": {
            "nombre": "kennelly_condensacion_suma_bn254",
            "dimension_krull": hilbert_vulnerable["dimension_krull"],
            "multiplicidad": hilbert_vulnerable["multiplicidad"],
            "cero_dim": hilbert_vulnerable["cero_dim"],
            "dimension_libre": hilbert_vulnerable["dimension_krull"],
            "numero_triangulos": None,
        },
        "forja": {
            "triangulo_fisico": [_fraccion(x) for x in TRIANGULO_CANONICO],
            "triangulo_forjado": [_fraccion(x) for x in TRIANGULO_FORJADO],
            "suma_comun": S_CANONICA,
            "T_fisica": T_CANONICA,
            "T_forjada": T_FORJADA,
            "estrella_fisica": [_fraccion(x) for x in ESTRELLA_CANONICA],
            "estrella_forjada": [_fraccion(x) for x in ESTRELLA_FORJADA],
            "potencia_fisica": POTENCIA_CANONICA,
            "potencia_forjada": POTENCIA_FORJADA,
            "diferencia_potencia": POTENCIA_FORJADA - POTENCIA_CANONICA,
            "identidad_canonica": _fraccion(identidad_canonica),
            "identidad_forjada": _fraccion(identidad_forjada),
            "forja_satisface_suma": forja_vulnerable,
            "forja_violenta_kennelly": not forja_sellado,
        },
    }


FRACCION_RA_CANONICA = ESTRELLA_CANONICA[0]


def _auditar_sdelta(p):
    """Regularidad de la superficie ``(Delta, S, R_a)``."""
    n = 5
    Rab, Rbc, Rca, S, Ra = range(5)
    generadores = [
        normalizar(restar(_producto(S, Ra, n), _producto(Rab, Rca, n), p), p),
        normalizar(restar(
            variable(S, n),
            _lineal([(Rab, 1), (Rbc, 1), (Rca, 1)], n, p), p), p),
    ]
    casos = (
        {
            "nombre": "sdelta_regular_bn254",
            "descripcion": ("punto regular de la familia Y-D: proyeccion "
                            "etale y multiplicidad de cono 1"),
            "punto": [3, 6, 9, S_CANONICA,
                      ESTRELLA_CANONICA[0].numerator
                      * inv_mod(ESTRELLA_CANONICA[0].denominator, p) % p],
            "regimen": "regular",
        },
        {
            "nombre": "sdelta_origen_bn254",
            "descripcion": ("origen singular: nucleo diferencial 1, "
                            "ramificacion vertical y cono de multiplicidad 2"),
            "punto": [0, 0, 0, 0, 0],
            "regimen": "singular_ramas",
        },
        {
            "nombre": "sdelta_polo_bn254",
            "descripcion": ("S = 0 con R_ab = 2, R_bc = 3, R_ca = -5: el "
                            "ideal es unitario y la fibra es vacia"),
            "punto": [2, 3, (-5) % p, 0, 0],
            "regimen": "ideal_unitario",
        },
    )
    resultado = []
    for caso in casos:
        punto = [int(valor) % p for valor in caso["punto"]]
        auditoria = auditar_cono_tangente_y_ramificacion(
            generadores, n, [Rab, Rbc, Rca], [punto], p)["auditorias"][0]
        if caso["regimen"] == "ideal_unitario":
            # La fibra sobre el punto se corta con las ecuaciones del punto:
            # el ideal aumentado es unitario, es decir, la fibra es vacia.
            aumentado = list(generadores)
            for indice in range(n):
                aumentado.append(
                    _lineal([(indice, 1)], n, p, -punto[indice]))
            hilbert = auditar_hilbert(
                [normalizar(f, p) for f in aumentado], n, p,
                MAX_PASOS_GROEBNER)
        else:
            hilbert = auditar_hilbert(generadores, n, p, MAX_PASOS_GROEBNER)
        registro = {
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "punto": punto,
            "regimen": caso["regimen"],
            "dimension_krull": hilbert["dimension_krull"],
            "ideal_unitario": hilbert["ideal_unitario"],
            "clasificacion": auditoria["clasificacion"],
            "etale": auditoria["etale"],
            "rama_vertical": auditoria["ramificado_vertical"],
            "dimension_tangente": auditoria["dimension_tangente"],
            "dimension_nucleo_diferencial":
                auditoria["dimension_nucleo_diferencial"],
            "multiplicidad_cono": auditoria["multiplicidad_cono"],
            "dimension_cono": auditoria["dimension_cono"],
        }
        if caso["regimen"] == "regular":
            if not (registro["etale"]
                    and registro["dimension_nucleo_diferencial"] == 0
                    and registro["multiplicidad_cono"] == 1):
                raise AssertionError("el punto regular no es etale")
        elif caso["regimen"] == "singular_ramas":
            if not (registro["dimension_nucleo_diferencial"] == 1
                    and registro["rama_vertical"]
                    and registro["multiplicidad_cono"] == 2):
                raise AssertionError("el origen no ramifica como se espera")
        else:
            if not (registro["ideal_unitario"]
                    and registro["dimension_krull"] == -1):
                raise AssertionError("el polo no produce ideal unitario")
        resultado.append(registro)
    return resultado


def auditar_kennelly_kron(p=PRIMO_BN254):
    """H_ZK_35: Kennelly, reduccion de Kron, condensacion y S_Delta."""
    if not isinstance(p, int) or isinstance(p, bool) or p < 3:
        raise ValueError("p debe ser un entero primo")
    kennelly = construir_kennelly(p)
    if not kennelly["es_groebner"]:
        raise AssertionError("la base de Kennelly no es de Groebner")
    if kennelly["tamano_base"] != 3:
        raise AssertionError("la base de Kennelly no tiene tres elementos")
    if not kennelly["pares_coprimos"]:
        raise AssertionError("los terminos principales no son coprimos")

    laplacianos = _auditar_laplacianos(p)
    if not laplacianos["todas_anulan"]:
        raise AssertionError("un laplaciano no coincide sobre I_K")
    if not laplacianos["potencia_anula"]:
        raise AssertionError("la potencia no coincide sobre I_K")

    L_Y = _laplaciano(_matriz_M())
    T = T_CANONICA
    L_Y = [[valor / T for valor in fila] for fila in L_Y]
    L_D = _laplaciano(_matriz_N(TRIANGULO_CANONICO))
    D = TRIANGULO_CANONICO[0] * TRIANGULO_CANONICO[1] * TRIANGULO_CANONICO[2]
    L_D = [[valor / D for valor in fila] for fila in L_D]
    if L_Y != L_D:
        raise AssertionError("los laplacianos canonicos no coinciden")

    tensiones = _resolver_potenciales(L_Y, CORRIENTES_CANONICAS)
    if tuple(tensiones) != TENSIONES_CANONICAS:
        raise AssertionError("los potenciales canonicos no coinciden")
    potencia = _potencia(L_Y, tensiones, CORRIENTES_CANONICAS)
    if potencia != POTENCIA_CANONICA:
        raise AssertionError("la potencia canonica no es 106")
    corrientes_triangulo = [
        sum(L_D[i][j] * tensiones[j] for j in range(3))
        for i in range(3)
    ]
    if tuple(corrientes_triangulo) != CORRIENTES_CANONICAS:
        raise AssertionError("las corrientes del triangulo no coinciden")

    # Comprobacion de que la estrella forjada reproduce la potencia 112.
    L_Y_forjada = [[valor / T_FORJADA for valor in fila]
                   for fila in _laplaciano(_matriz_M_forjada())]
    tensiones_forjadas = _resolver_potenciales(
        L_Y_forjada, CORRIENTES_FORJADAS)
    if tuple(tensiones_forjadas) != TENSIONES_FORJADAS:
        raise AssertionError("los potenciales forjados no coinciden")
    potencia_forjada = _potencia(
        L_Y_forjada, tensiones_forjadas, CORRIENTES_FORJADAS)
    if potencia_forjada != POTENCIA_FORJADA:
        raise AssertionError("la potencia forjada no es 112")

    condensacion = _auditar_condensacion(p)
    sdelta = _auditar_sdelta(p)

    return {
        "metodo": "kennelly_kron_estrella_triangulo",
        "p": p,
        "variables": list(VARIABLES_KENNELLY),
        "kennelly": {
            "generadores": kennelly["generadores"],
            "base_groebner": kennelly["base_groebner"],
            "tamano_base": kennelly["tamano_base"],
            "es_groebner": kennelly["es_groebner"],
            "terminos_principales": kennelly["terminos_principales"],
            "pares_coprimos": kennelly["pares_coprimos"],
        },
        "laplacianos": laplacianos,
        "canonico": {
            "triangulo": [_fraccion(x) for x in TRIANGULO_CANONICO],
            "estrella": [_fraccion(x) for x in ESTRELLA_CANONICA],
            "S": S_CANONICA,
            "T": T_CANONICA,
            "laplaciano_estrella": _matriz_fracciones(L_Y),
            "laplaciano_triangulo": _matriz_fracciones(L_D),
            "corrientes": [_fraccion(x) for x in CORRIENTES_CANONICAS],
            "tensiones": [_fraccion(x) for x in TENSIONES_CANONICAS],
            "potencia": _fraccion(potencia),
            "laplacianos_iguales": True,
        },
        "condensacion": condensacion,
        "sdelta": sdelta,
        "verificado": True,
    }


def _matriz_M_forjada():
    Ra, Rb, Rc = ESTRELLA_FORJADA
    return [
        [Rb + Rc, -Rc, -Rb],
        [-Rc, Ra + Rc, -Ra],
        [-Rb, -Ra, Ra + Rb],
    ]


__all__ = [
    "ESTRELLA_CANONICA",
    "N_VARIABLES_KENNELLY",
    "POTENCIA_CANONICA",
    "POTENCIA_FORJADA",
    "S_CANONICA",
    "T_CANONICA",
    "TRIANGULO_CANONICO",
    "TRIANGULO_FORJADO",
    "VARIABLES_KENNELLY",
    "auditar_kennelly_kron",
    "construir_kennelly",
]
