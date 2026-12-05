"""H_ZK_33: principio variacional de Thomson, mallas y silla-nodo (P, Q).

Se estudia una red mallada de cuatro nudos ``0, 1, 2, 3`` y cinco aristas

    (0, 1), (1, 2), (2, 3), (3, 0), (0, 2),

con resistencias ``R_e`` no nulas, corrientes de rama ``I_e`` e inyecciones
nodales equilibradas ``J_v`` (``sum_v J_v = 0``). La matriz de incidencia
``B`` (nudos x aristas) codifica las ecuaciones de nudo

    B I = J .

El principio de Thomson afirma que el reparto fisico de corrientes minimiza
la disipacion de Joule

    P(I) = sum_e R_e I_e^2

sujeta a ``B I = J``. Las condiciones de primer orden de Lagrange,

    grad P(I) = 2 R I = B^T lambda,

coinciden identicamente con la ley de Kirchhoff de tensiones: existe un
vector de potenciales ``V`` con ``R_e I_e = V_u - V_v``. Equivalentemente,
``2 R I`` es ortogonal al espacio de ciclos ``ker(B)``; si se omiten esas
ecuaciones de ciclo (KVL), queda un subespacio de **corrientes circulantes**
``delta I in ker(B)`` que respeta KCL pero incrementa estrictamente la
disipacion:

    P(I + delta I) - P(I) = 2 (R I) . delta I + sum_e R_e (delta I_e)^2,

donde el primer termino se anula en el optimo y el segundo es positivo.

La curva de silla-nodo ``(P, Q)`` se modela con el ideal

    I_nariz = < V^2 - (V_src^2 - 2(RP + XQ)) V + (R^2 + X^2)(P^2 + Q^2) >

en ``F_p[V_src, R, X, P, Q, V]``. Su discriminante

    Delta = (V_src^2 - 2(RP + XQ))^2 - 4(R^2 + X^2)(P^2 + Q^2)

separa el regimen operativo regular (``Delta != 0``, fibra etale y
multiplicidad 1) del lugar de bifurcacion silla-nodo (``Delta = 0``, raiz
doble, multiplicidad de Samuel 2 y ramificacion vertical).

Todo es ``int`` exacto y ``Fraction`` en los certificados auxiliares: cero
``float``, cero red y cero reloj. La decision matematica es del auditor.
"""

from .aritmetica import rango, resolver
from .energia_red import PRIMO_BN254
from .hilbert import auditar_hilbert
from .jacobiana import auditar_cono_tangente_y_ramificacion
from .nullstellensatz import serializar_polinomio
from .polinomios import (buchberger, constante, dividir, escala, normalizar,
                         restar, sumar, variable)

ARISTAS_MALLA = ((0, 1), (1, 2), (2, 3), (3, 0), (0, 2))
CICLOS_MALLA = ((0, 1, 2, 3), (4, 2, 3))
NUDOS_MALLA = 4
ARISTAS = len(ARISTAS_MALLA)
N_VARIABLES_MALLA = ARISTAS + 1  # I_0..I_4, P
VARIABLES_MALLA = ["I_0", "I_1", "I_2", "I_3", "I_4", "P"]

RESISTENCIAS_MALLA = (1, 2, 3, 4, 5)
INYECCIONES_MALLA = (6, -2, -1, -3)

# Solucion fisica canonica con R = (1,2,3,4,5) y J = (6,-2,-1,-3).
CORRIENTES_MALLA = (3, 1, 1, -2, 1)
TENSIONES_MALLA = (0, -3, -5, -8)
POTENCIA_MALLA = 35

CASOS_SILLA_NODO = (
    {
        "nombre": "silla_nodo_regular_bn254",
        "descripcion": ("regimen operativo regular: discriminante 225, "
                        "raices 1 y 16, proyeccion etale y multiplicidad 1"),
        "v_src": 5,
        "R": 1,
        "X": 0,
        "P": 4,
        "Q": 0,
        "raices": [1, 16],
        "regimen": "regular",
    },
    {
        "nombre": "silla_nodo_reactivo_regular_bn254",
        "descripcion": ("regimen regular con carga reactiva Q = 2: dos "
                        "raices simples sobre F_p y proyeccion etale"),
        "v_src": 5,
        "R": 3,
        "X": 4,
        "P": 1,
        "Q": 2,
        "raices": [14520659455743933151036798462006464613531189538466739841988689041051470434786,
                   7367583416095342071209607283250810475017174861949294501709515145524338060834],
        "regimen": "regular",
    },
    {
        "nombre": "silla_nodo_critico_bn254",
        "descripcion": ("bifurcacion silla-nodo: discriminante nulo, raiz "
                        "doble 9, multiplicidad 2 y ramificacion vertical"),
        "v_src": 6,
        "R": 1,
        "X": 0,
        "P": 9,
        "Q": 0,
        "raices": [9],
        "regimen": "silla_nodo",
    },
    {
        "nombre": "silla_nodo_reactivo_critico_bn254",
        "descripcion": ("bifurcacion silla-nodo con Q = 6: raiz doble 10, "
                        "multiplicidad 2 y ramificacion vertical"),
        "v_src": 6,
        "R": 1,
        "X": 0,
        "P": 8,
        "Q": 6,
        "raices": [10],
        "regimen": "silla_nodo",
    },
)


def _lineal(terminos, n, p, constante_independiente=0):
    """Polinomio lineal ``constante_independiente + sum a_i x_i``."""
    f = (constante(constante_independiente, n, p)
         if constante_independiente else {})
    for indice, coeficiente in terminos:
        if coeficiente % p:
            f = sumar(f, escala(variable(indice, n), coeficiente, p), p)
    return normalizar(f, p)


def _cuadrado(indice, n, p):
    monomio = [0] * n
    monomio[indice] = 2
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


def construir_malla_thomson(p=PRIMO_BN254, resistencias=RESISTENCIAS_MALLA,
                            inyecciones=INYECCIONES_MALLA):
    """Genera los ideales KCL, KVL, Joule y la matriz de incidencia."""
    R = [int(valor) % p for valor in resistencias]
    J = [int(valor) % p for valor in inyecciones]
    n = N_VARIABLES_MALLA
    if len(R) != ARISTAS or len(J) != NUDOS_MALLA:
        raise ValueError("la malla exige cinco resistencias y cuatro "
                         "inyecciones")
    if any(valor == 0 for valor in R):
        raise ValueError("las resistencias deben ser no nulas en F_p")
    if sum(J) % p != 0:
        raise ValueError("las inyecciones deben estar equilibradas")

    incidencia = [[0] * ARISTAS for _ in range(NUDOS_MALLA)]
    for arista, (u, v) in enumerate(ARISTAS_MALLA):
        incidencia[u][arista] = 1
        incidencia[v][arista] = -1

    kcl = []
    for nudo in range(NUDOS_MALLA):
        terminos = [(arista, incidencia[nudo][arista])
                    for arista in range(ARISTAS)
                    if incidencia[nudo][arista]]
        kcl.append(_lineal(terminos, n, p, -J[nudo]))

    kvl = [
        _lineal([(arista, R[arista]) for arista in ciclo], n, p)
        for ciclo in CICLOS_MALLA
    ]

    joule = variable(ARISTAS, n)
    for arista in range(ARISTAS):
        joule = restar(joule,
                       escala(_cuadrado(arista, n, p), R[arista], p), p)
    joule = normalizar(joule, p)

    sellado = [normalizar(f, p) for f in kcl + kvl + [joule]]
    sin_kvl = [normalizar(f, p) for f in kcl + [joule]]
    return {
        "p": p,
        "resistencias": R,
        "inyecciones": J,
        "aristas": [list(arista) for arista in ARISTAS_MALLA],
        "ciclos": [list(ciclo) for ciclo in CICLOS_MALLA],
        "variables": list(VARIABLES_MALLA),
        "nudos": NUDOS_MALLA,
        "incidencia": incidencia,
        "kcl": [serializar_polinomio(f) for f in kcl],
        "kvl": [serializar_polinomio(f) for f in kvl],
        "joule": serializar_polinomio(joule),
        "sellado": sellado,
        "sin_kvl": sin_kvl,
        "_kcl": kcl,
        "_kvl": kvl,
        "_joule": joule,
    }


def _resolver_corrientes(red, p):
    """Resuelve KCL + KVL de forma exacta y devuelve la corriente fisica."""
    n = N_VARIABLES_MALLA
    incidencia = red["incidencia"]
    J = red["inyecciones"]
    R = red["resistencias"]
    A = [list(fila) for fila in incidencia]
    b = list(J)
    for ciclo in CICLOS_MALLA:
        fila = [0] * ARISTAS
        for arista in ciclo:
            fila[arista] = R[arista]
        A.append(fila)
        b.append(0)
    solucion = resolver(A, b, p)
    if solucion is None or solucion[1]:
        raise AssertionError("la malla fisica no tiene solucion unica")
    corrientes = [valor % p for valor in solucion[0]]
    potencia = sum(R[e] * corrientes[e] * corrientes[e]
                   for e in range(ARISTAS)) % p
    testigo = corrientes + [potencia]
    for f in red["sellado"]:
        if _evaluar(f, testigo, p) != 0:
            raise AssertionError("la corriente fisica no anula el ideal")
    return {"I": corrientes, "P": potencia, "testigo": testigo}


def _integral_de_tension(red, corrientes, p):
    """Reconstruye los potenciales nodales con ``V_0 = 0`` sobre el arbol."""
    R = red["resistencias"]
    tensiones = [0] * NUDOS_MALLA
    # Arbol de enganche: aristas 0, 1, 2 (0->1->2->3).
    for arista in (0, 1, 2):
        u, v = ARISTAS_MALLA[arista]
        tensiones[v] = (tensiones[u] - R[arista] * corrientes[arista]) % p
    for arista in range(ARISTAS):
        u, v = ARISTAS_MALLA[arista]
        if (tensiones[u] - tensiones[v] - R[arista] * corrientes[arista]) % p:
            raise AssertionError("la tension reconstruida viola Ohm")
    return tensiones


def _residuos_ciclo(red, p):
    """Forma normal de la KVL de ciclo respecto del ideal sellado."""
    base = buchberger(red["sellado"], p)
    residuos = []
    for ciclo in CICLOS_MALLA:
        polinomio = _lineal([(arista, red["resistencias"][arista])
                             for arista in ciclo],
                            N_VARIABLES_MALLA, p)
        residuos.append(serializar_polinomio(dividir(polinomio, base, p)[1]))
    return residuos


def _rango_aumentado(red, corrientes, p):
    """Rango de ``[B^T | 2 R I]``: certifica ``grad P`` en el espacio fila."""
    incidencia = red["incidencia"]
    Bt = [[incidencia[nudo][arista] for nudo in range(NUDOS_MALLA)]
          for arista in range(ARISTAS)]
    aumentada = [fila + [2 * red["resistencias"][arista] * corrientes[arista]]
                 for arista, fila in enumerate(Bt)]
    return rango(Bt, p), rango(aumentada, p)


def _auditar_silla_nodo(caso, p):
    """Clasifica la fibra de silla-nodo ``(P, Q)`` con H_ZK_27 y H_ZK_29."""
    v_src = int(caso["v_src"]) % p
    R = int(caso["R"]) % p
    X = int(caso["X"]) % p
    potencia = int(caso["P"]) % p
    reactiva = int(caso["Q"]) % p
    if R == 0 and X == 0:
        raise ValueError("la impedancia no puede ser nula")

    b = (v_src * v_src - 2 * (R * potencia + X * reactiva)) % p
    c = ((R * R + X * X) * (potencia * potencia + reactiva * reactiva)) % p
    familia = [{
        (0, 0, 0, 0, 0, 2): 1,
        (2, 0, 0, 0, 0, 1): (-1) % p,
        (0, 1, 0, 1, 0, 1): 2,
        (0, 0, 1, 0, 1, 1): 2,
        (0, 2, 0, 2, 0, 0): 1,
        (0, 2, 0, 0, 2, 0): 1,
        (0, 0, 2, 2, 0, 0): 1,
        (0, 0, 2, 0, 2, 0): 1,
    }]
    discriminante = (b * b - 4 * c) % p
    regimen_esperado = "regular" if discriminante else "silla_nodo"
    if regimen_esperado != caso["regimen"]:
        raise AssertionError("regimen de silla-nodo inesperado")

    resultados = []
    for raiz in caso["raices"]:
        V = int(raiz) % p
        punto = [v_src, R, X, potencia, reactiva, V]
        auditoria_familia = auditar_cono_tangente_y_ramificacion(
            familia, 6, [0, 1, 2, 3, 4], [punto], p)["auditorias"][0]
        fibra = [{(2,): 1, (1,): (-b) % p, (0,): c}]
        auditoria_fibra = auditar_cono_tangente_y_ramificacion(
            fibra, 1, [], [[V]], p)["auditorias"][0]
        if auditoria_familia["clasificacion"] == "fuera_de_variedad":
            raise AssertionError("la raiz declarada no pertenece a la fibra")
        resultados.append({
            "raiz": V,
            "familia": {
                "dimension_tangente":
                    auditoria_familia["dimension_tangente"],
                "rango_jacobiano": auditoria_familia["rango_jacobiano"],
                "dimension_nucleo_diferencial":
                    auditoria_familia["dimension_nucleo_diferencial"],
                "etale": auditoria_familia["etale"],
                "ramificado_vertical":
                    auditoria_familia["ramificado_vertical"],
                "clasificacion": auditoria_familia["clasificacion"],
            },
            "fibra": {
                "dimension_cono": auditoria_fibra["dimension_cono"],
                "multiplicidad_samuel":
                    auditoria_fibra["multiplicidad_cono"],
                "num_ramas": auditoria_fibra["num_ramas"],
                "clasificacion": auditoria_fibra["clasificacion"],
            },
            "etale": auditoria_familia["etale"],
            "ramificado_vertical":
                auditoria_familia["ramificado_vertical"],
            "multiplicidad_samuel":
                auditoria_fibra["multiplicidad_cono"],
        })
    return {
        "nombre": caso["nombre"],
        "descripcion": caso["descripcion"],
        "p": p,
        "v_src": v_src,
        "R": R,
        "X": X,
        "P": potencia,
        "Q": reactiva,
        "b": b,
        "c": c,
        "discriminante": discriminante,
        "regimen": regimen_esperado,
        "raices": resultados,
        "verificado": True,
    }


def auditar_variacional_thomson_malla(p=PRIMO_BN254,
                                      resistencias=RESISTENCIAS_MALLA,
                                      inyecciones=INYECCIONES_MALLA):
    """H_ZK_33: KKT-Thomson, corrientes circulantes y silla-nodo (P, Q)."""
    if not isinstance(p, int) or isinstance(p, bool) or p < 3:
        raise ValueError("p debe ser un entero primo")
    red = construir_malla_thomson(p, resistencias, inyecciones)
    sellado = auditar_hilbert(red["sellado"], N_VARIABLES_MALLA, p)
    sin_kvl = auditar_hilbert(red["sin_kvl"], N_VARIABLES_MALLA, p)

    residuos = _residuos_ciclo(red, p)
    estado = _resolver_corrientes(red, p)
    tensiones = _integral_de_tension(red, estado["I"], p)
    rango_base, rango_aumentado = _rango_aumentado(red, estado["I"], p)
    kkt_estacionario = (rango_base == rango_aumentado)
    thomson_kvl_identico = bool(
        kkt_estacionario and all(residuo == [] for residuo in residuos))

    ciclos = []
    for ciclo in CICLOS_MALLA:
        delta = [0] * ARISTAS
        for arista in ciclo:
            delta[arista] = 1
        fantasma = [(estado["I"][e] + delta[e]) % p
                   for e in range(ARISTAS)]
        potencia_fantasma = sum(
            red["resistencias"][e] * fantasma[e] * fantasma[e]
            for e in range(ARISTAS)) % p
        derivada_primera = (2 * sum(
            red["resistencias"][e] * estado["I"][e] * delta[e]
            for e in range(ARISTAS))) % p
        derivada_fantasma = (2 * sum(
            red["resistencias"][e] * fantasma[e] * delta[e]
            for e in range(ARISTAS))) % p
        ciclos.append({
            "ciclo": list(ciclo),
            "delta": delta,
            "testigo_fantasma": fantasma + [potencia_fantasma],
            "potencia_fantasma": potencia_fantasma,
            "disipacion_extra": (potencia_fantasma - estado["P"]) % p,
            "derivada_primera": derivada_primera,
            "derivada_en_fantasma": derivada_fantasma,
        })

    silla_nodo = [_auditar_silla_nodo(caso, p) for caso in CASOS_SILLA_NODO]

    return {
        "metodo": "thomson_kkt_kvl_mallas_y_silla_nodo",
        "p": p,
        "malla": {
            "nudos": NUDOS_MALLA,
            "aristas": ARISTAS,
            "aristas_lista": red["aristas"],
            "ciclos": red["ciclos"],
            "resistencias": red["resistencias"],
            "inyecciones": red["inyecciones"],
            "variables": red["variables"],
            "incidencia": red["incidencia"],
            "kcl": red["kcl"],
            "kvl": red["kvl"],
            "joule": red["joule"],
        },
        "thomson": {
            "thomson_kvl_identico": thomson_kvl_identico,
            "kkt_estacionario": kkt_estacionario,
            "rango_incidencia": rango_base,
            "rango_incidencia_aumentada": rango_aumentado,
            "residuos_ciclo": residuos,
            "corrientes": estado["I"],
            "tensiones": tensiones,
            "potencia_minima": estado["P"],
            "testigo_optimo": estado["testigo"],
            "verificado": True,
        },
        "conservacion": {
            "sellado": {
                "nombre": "malla_thomson_sellada_bn254",
                "dimension_krull": sellado["dimension_krull"],
                "dimension_cociente": sellado["dimension_cociente"],
                "multiplicidad": sellado["multiplicidad"],
                "cero_dim": sellado["cero_dim"],
                "tellegen_kvl": thomson_kvl_identico,
                "corrientes": estado["I"],
                "potencia_minima": estado["P"],
                "numero_corrientes_circulantes": 0,
            },
            "sin_kvl": {
                "nombre": "malla_thomson_sin_kvl_bn254",
                "dimension_krull": sin_kvl["dimension_krull"],
                "dimension_cociente": sin_kvl["dimension_cociente"],
                "multiplicidad": sin_kvl["multiplicidad"],
                "cero_dim": sin_kvl["cero_dim"],
                "tellegen_kvl": thomson_kvl_identico,
                "dimension_circulante": sin_kvl["dimension_krull"],
                "corrientes_circulantes": ciclos,
                "numero_corrientes_circulantes": len(ciclos),
                "testigo_fisico": estado["testigo"],
            },
        },
        "silla_nodo": silla_nodo,
        "verificado": True,
    }
