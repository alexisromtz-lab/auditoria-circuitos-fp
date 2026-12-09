"""Holonomia de ciclos de gadgets y torsion del ciclo ponderado (H_ZK_90).

Un *gadget* de torsion de un R1CS puede realizarse con una variable privada
``x_t`` y dos restricciones que imponen una relacion entera primitiva
``alfa_t x_t + beta_t x_{t+1} = 0``. Al pegar ``N`` bloques en ciclo se
obtiene la matriz

    M[t][t] = alfa_t,   M[t][t+1] = beta_t   (indices modulo N),

que es la matriz de incidencia ponderada del ciclo ``C_N``. Su determinante
tiene una forma cerrada: en el desarrollo por permutaciones, las unicas que
sobreviven son "quedarse en la diagonal" o "avanzar en todo el ciclo", asi
que

    det M = prod_t alfa_t - (-1)^N prod_t beta_t.

El determinante mide el **monodromio**: el sistema homogeneo tiene solucion
no nula exactamente cuando ``prod alfa = (-1)^N prod beta``. Esa es la
holonomia del ciclo.

La tentacion es leer el determinante como la forma normal de Smith completa,
``diag(1, ..., 1, |det|)``. Este bloque demuestra que eso solo vale para
``N = 3``:

* con ``N = 3`` y filas primitivas (``mcd(alfa_t, beta_t) = 1``) siempre se
  tiene ``mcd`` de menores ``2 x 2`` igual a ``1`` por el principio del
  palomar, de modo que ``SNF(M) = diag(1, 1, |det|)`` si ``det != 0`` y
  ``diag(1, 1)`` (rango 2) si ``det = 0``;
* con ``N >= 4`` el palomar deja de morder y aparecen varios factores no
  triviales antes del ultimo. El contraejemplo minimo es ``N = 4``,
  ``alfa = (-1, -3, -1, -3)``, ``beta = (3, 1, -3, 1)``: ``det = 18`` y
  ``SNF = [1, 1, 3, 6]``, no ``[1, 1, 1, 18]``.

El bloque barre ``N = 3`` de forma exhaustiva sobre un alfabeto pequeno y
``N = 4`` con un generador congruencial lineal reproducible; publica los
recuentos y el primer contraejemplo. No usa azar del sistema ni ``float``.
"""

from math import gcd

from .r1cs_smith import _smith_rectangular
from .sonoridad_dof import _GeneradorCongruencial
from .tutte import _determinante_bareiss

#: Alfabeto del barrido exhaustivo de ``N = 3``.
VALORES_N3 = (-2, -1, 0, 1, 2)

#: Muestras deterministas para ``N = 4``.
MUESTRAS_N4 = 240

#: Semilla del generador congruencial lineal; nunca se usa ``random``.
SEMILLA_N4 = 20261209

#: Valores no nulos del muestreo de ``N = 4``.
VALORES_N4 = (-3, -2, -1, 1, 2, 3)

#: Casos publicados de ``N = 3`` y ``N = 4``.
CASOS_N3 = (
    ((1, 1, 1), (1, 1, 1)),
    ((1, 1, 1), (-1, -1, -1)),
    ((2, -1, 3), (1, 2, -1)),
    ((-2, -3, 1), (-1, -2, -3)),
)

#: Contraejemplo minimo de ``N = 4`` y un caso canonico de control.
CASO_N4_CANONICO = ((1, 1, 1, 1), (1, 2, 3, 4))
CASO_N4_CONTRA = ((-1, -3, -1, -3), (3, 1, -3, 1))


def _matriz_ciclo(alfa, beta):
    """Matriz de incidencia ponderada del ciclo: ``alfa_t`` y ``beta_t``."""
    N = len(alfa)
    if len(beta) != N:
        raise AssertionError("alfa y beta deben tener la misma longitud")
    M = [[0] * N for _ in range(N)]
    for t in range(N):
        M[t][t] = alfa[t]
        M[t][(t + 1) % N] = beta[t]
    return M


def _formula(alfa, beta):
    """``prod alfa - (-1)^N prod beta``, el determinante del ciclo."""
    producto_alfa = 1
    producto_beta = 1
    for valor in alfa:
        producto_alfa *= valor
    for valor in beta:
        producto_beta *= valor
    return producto_alfa - ((-1) ** len(alfa)) * producto_beta


def _snf(matriz):
    return [int(factor) for factor in _smith_rectangular(matriz)[0]]


def _es_primitiva(alfa, beta):
    return all(gcd(abs(alfa[i]), abs(beta[i])) == 1
               for i in range(len(alfa)))


def _es_canonico(alfa, beta, factores):
    """``SNF = [1, ..., 1, |det|]`` (o ``[1, ..., 1]`` si ``det = 0``)."""
    det = _formula(alfa, beta)
    N = len(alfa)
    if det == 0:
        return factores == [1] * (N - 1)
    return factores == [1] * (N - 1) + [abs(det)]


def _informe(alfa, beta):
    matriz = _matriz_ciclo(alfa, beta)
    determinante = _determinante_bareiss(matriz)
    factores = _snf(matriz)
    return {
        "N": len(alfa),
        "alfa": list(alfa),
        "beta": list(beta),
        "det": int(determinante),
        "det_formula": int(_formula(alfa, beta)),
        "det_coincide": bool(determinante == _formula(alfa, beta)),
        "snf": factores,
        "torsion": [factor for factor in factores if factor > 1],
        "canonico": bool(_es_canonico(alfa, beta, factores)),
    }


def _barrido_n3():
    """Exhaustivo sobre ``VALORES_N3``, sin repetir casos no primitivos."""
    total = 0
    canonicos = 0
    no_canonicos = []
    valores = VALORES_N3
    for a0 in valores:
        for a1 in valores:
            for a2 in valores:
                alfa = (a0, a1, a2)
                for b0 in valores:
                    for b1 in valores:
                        for b2 in valores:
                            beta = (b0, b1, b2)
                            if not _es_primitiva(alfa, beta):
                                continue
                            total += 1
                            informe = _informe(alfa, beta)
                            if informe["canonico"]:
                                canonicos += 1
                            elif len(no_canonicos) < 1:
                                no_canonicos.append(informe)
    return {"total": total, "canonicos": canonicos,
            "no_canonicos": len(no_canonicos),
            "primer_no_canonico": no_canonicos[0] if no_canonicos else None}


def _barrido_n4():
    """Muestreo determinista de ``N = 4`` con un generador congruencial."""
    generador = _GeneradorCongruencial(SEMILLA_N4)
    total = 0
    canonicos = 0
    no_canonicos = []
    intentos = 0
    while total < MUESTRAS_N4 and intentos < 100000:
        intentos += 1
        alfa = tuple(generador.eleccion(VALORES_N4) for _ in range(4))
        beta = tuple(generador.eleccion(VALORES_N4) for _ in range(4))
        if not _es_primitiva(alfa, beta):
            continue
        total += 1
        informe = _informe(alfa, beta)
        if informe["canonico"]:
            canonicos += 1
        elif len(no_canonicos) < 1:
            no_canonicos.append(informe)
    return {"total": total, "canonicos": canonicos,
            "no_canonicos": total - canonicos,
            "muestras_con_falla": len(no_canonicos),
            "primer_no_canonico": no_canonicos[0] if no_canonicos else None}


def auditar_holonomia_gadgets():
    """H_ZK_90: determinante ciclico, monodromio y limite de ``N = 3``."""
    casos_n3 = [_informe(alfa, beta) for alfa, beta in CASOS_N3]
    canonico_n4 = _informe(*CASO_N4_CANONICO)
    contra_n4 = _informe(*CASO_N4_CONTRA)
    barrido_n3 = _barrido_n3()
    barrido_n4 = _barrido_n4()

    # Monodromio: det = 0 <-> solucion homogenea no nula.
    degenerado = _informe((1, 1, 1), (-1, -1, -1))
    no_degenerado = _informe((1, 1, 1), (1, 1, 1))
    leyes = {
        "determinante_formula": bool(
            all(caso["det_coincide"] for caso in casos_n3)
            and canonico_n4["det_coincide"]
            and contra_n4["det_coincide"]),
        "monodromio_degenerado": bool(degenerado["det"] == 0
                                      and degenerado["snf"] == [1, 1]),
        "monodromio_no_degenerado": bool(no_degenerado["det"] == 2
                                         and no_degenerado["snf"]
                                         == [1, 1, 2]),
        "n3_siempre_canonico": bool(barrido_n3["no_canonicos"] == 0),
        "n4_tiene_fallas": bool(barrido_n4["no_canonicos"] > 0),
        "contraejemplo_explicito": bool(
            contra_n4["det"] == 18
            and contra_n4["snf"] == [1, 1, 3, 6]
            and not contra_n4["canonico"]),
        "n4_canonico_control": bool(canonico_n4["canonico"]),
        "formula_es_solo_determinante": bool(
            all(caso["det_coincide"] for caso in casos_n3)
            and contra_n4["det_coincide"]
            and contra_n4["snf"] != [1, 1, 1, 18]),
    }
    return {
        "metodo": "snf_ciclo_ponderado",
        "campo": "int",
        "formula": "prod(alfa) - (-1)^N prod(beta)",
        "monodromio": {
            "degenerado": degenerado,
            "no_degenerado": no_degenerado,
        },
        "casos_n3": casos_n3,
        "caso_n4_canonico": canonico_n4,
        "caso_n4_contraejemplo": contra_n4,
        "barrido_n3": barrido_n3,
        "barrido_n4": barrido_n4,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_holonomia_gadgets(resultado):
    """Recomputa el bloque y exige el contraejemplo y el limite ``N = 3``."""
    esperado = auditar_holonomia_gadgets()
    if resultado != esperado:
        raise AssertionError("el bloque de holonomia no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de holonomia falla")
    contra = resultado["caso_n4_contraejemplo"]
    if contra["snf"] != [1, 1, 3, 6] or contra["det"] != 18:
        raise AssertionError("el contraejemplo de N = 4 no es el esperado")
    if resultado["barrido_n3"]["no_canonicos"]:
        raise AssertionError("N = 3 dejo de ser canonico")
    if not resultado["barrido_n4"]["no_canonicos"]:
        raise AssertionError("N = 4 no exhibe la falla")
