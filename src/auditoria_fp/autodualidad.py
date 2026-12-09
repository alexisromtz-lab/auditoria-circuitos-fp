"""Autodualidad de matroides regulares y su obstruccion de paridad (H_ZK_94).

El matroide dual ``M*`` de un matroide regular se obtiene de su
representacion: si ``A`` es una matriz de ``M`` sobre un cuerpo, el nucleo
entero ``B`` de ``A`` representa ``M*`` y el grupo critico ``K(M*)`` es el
cociente definido por ``B B^T``. ``H_ZK_91`` ya comparo los dos matroides de
varios grafos; este bloque aisla cuando un matroide regular puede ser
**isomorfo a su dual**.

Hay una obstruccion puramente numerica. Para cualquier matroide,
``r(M) + r(M*) = |E|``. Si ``M`` es autodual entonces ``r(M) = r(M*)`` y por
tanto ``|E| = 2 r(M)``: el numero de elementos debe ser **par**. La
obstruccion es necesaria pero no suficiente: ``K_5`` tiene ``|E| = 10`` par y
sin embargo no es autodual.

El bloque verifica tres invariantes exactos y los cruza con cinco grafos:

* **rango y paridad**. ``r + r* = |E|`` en todos; ``K_{3,3}`` con ``|E| = 9``
  queda excluido por paridad, y ``K_{2,3}`` con ``r = 4 != 2 = r*`` tampoco
  puede serlo;
* **dualidad de Tutte**. El polinomio de Tutte del dual intercambia
  variables, ``T_{M*}(x, y) = T_M(y, x)``; en particular
  ``T_{M*}(2, 1) = T_M(1, 2)``. Para ``K_5`` eso da ``291`` frente a ``728``,
  y para ``K_{3,3}`` ``328`` frente a ``205``: como un isomorfismo
  forzaria ``T_M(x, y) = T_M(y, x)``, ambos quedan descartados;
* **grupo critico autodual**. ``K(M)`` y ``K(M*)`` son isomorfos como grupos
  finitos en todos los casos, incluidos los no autoduales. Es un invariante
  del par, no una prueba de autodualidad.

La parte positiva se certifica con permutaciones explicitas de las aristas.
Se comprueba que ``K_4`` (``[0, 1, 3, 2, 4, 5]``) y la rueda ``W_4``
(``[4, 5, 6, 7, 3, 0, 1, 2]``) inducen un isomorfismo ``M -> M*``
verificando la igualdad de rangos en **todos** los subconjuntos de aristas,
no solo en los de tamano fijo. Toda la aritmetica es entera exacta: cero
``float``, cero red y cero azar del sistema.
"""

from .matroide_dual import (_bipartito_completo, _completo,
                            _incidencia_reducida, _nucleo, _producto,
                            _rueda, _snf)

#: ``(nombre, nodos, aristas, permutacion_autodual)`` del corpus.
#: ``None`` en la permutacion significa que el grafo se usa como control
#: negativo; su no autodualidad se certifica por otro invariante.
GRAFOS = (
    ("K4", 4, _completo(4), (0, 1, 3, 2, 4, 5)),
    ("K5", 5, _completo(5), None),
    ("K33", 6, _bipartito_completo(3, 3), None),
    ("W4", 5, _rueda(4), (4, 5, 6, 7, 3, 0, 1, 2)),
    ("K23", 5, _bipartito_completo(2, 3), None),
)


# ---------------------------------------------------------------------------
# Rangos del matroide grafico y de su dual.
# ---------------------------------------------------------------------------

def _componentes(nodos, aristas):
    """Numero de componentes conexas del subgrafo ``aristas``."""
    padre = list(range(nodos))

    def raiz(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    for u, v in aristas:
        ru, rv = raiz(u), raiz(v)
        if ru != rv:
            padre[ru] = rv
    return len({raiz(i) for i in range(nodos)})


def _rango_grafo(nodos, aristas):
    """Rango del matroide grafico: ``|V| - componentes``."""
    return nodos - _componentes(nodos, aristas)


def _rangos(nodos, aristas):
    """Rango de cada subconjunto de aristas, indexado por su mascara."""
    total = len(aristas)
    return [_rango_grafo(nodos, [aristas[i] for i in range(total)
                                 if mascara >> i & 1])
            for mascara in range(1 << total)]


def _rangos_dual(nodos, aristas):
    """Rango en ``M*`` de cada subconjunto: ``|S| - r + r(E \\ S)``."""
    total = len(aristas)
    rango = _rango_grafo(nodos, aristas)
    rangos = _rangos(nodos, aristas)
    completa = (1 << total) - 1
    resultado = []
    for mascara in range(1 << total):
        tamano = bin(mascara).count("1")
        complemento = rangos[completa ^ mascara]
        resultado.append(tamano - rango + complemento)
    return resultado


def _es_autodual(nodos, aristas, permutacion):
    """Comprueba ``r_G(perm(S)) == r_{G*}(S)`` para todo subconjunto ``S``."""
    primal = _rangos(nodos, aristas)
    dual = _rangos_dual(nodos, aristas)
    for mascara in range(1 << len(aristas)):
        imagen = 0
        for i in range(len(aristas)):
            if mascara >> i & 1:
                imagen |= 1 << permutacion[i]
        if primal[imagen] != dual[mascara]:
            return False
    return True


def _tutte(nodos, aristas, x, y):
    """``T_M(x, y)`` por suma sobre subconjuntos, con rango exacto."""
    rango = _rango_grafo(nodos, aristas)
    total = 0
    for mascara in range(1 << len(aristas)):
        tamano = bin(mascara).count("1")
        subconjunto = [aristas[i] for i in range(len(aristas))
                       if mascara >> i & 1]
        rango_sub = _rango_grafo(nodos, subconjunto)
        total += (x - 1) ** (rango - rango_sub) * (y - 1) ** (tamano - rango_sub)
    return total


def _tutte_dual(nodos, aristas, x, y):
    """``T_{M*}(x, y)`` usando los rangos del matroide dual."""
    rango_dual = len(aristas) - _rango_grafo(nodos, aristas)
    total = 0
    for mascara, rango_sub in enumerate(_rangos_dual(nodos, aristas)):
        tamano = bin(mascara).count("1")
        total += (x - 1) ** (rango_dual - rango_sub) * (y - 1) ** (tamano - rango_sub)
    return total


# ---------------------------------------------------------------------------
# Auditoria del bloque.
# ---------------------------------------------------------------------------

def _informe(nombre, nodos, aristas, permutacion):
    A = _incidencia_reducida(nodos, aristas)
    B = _nucleo(A)
    factores_primal = _snf(
        [[sum(A[i][k] * A[j][k] for k in range(len(aristas)))
          for j in range(len(A))] for i in range(len(A))])
    factores_dual = _snf(
        [[sum(B[i][k] * B[j][k] for k in range(len(aristas)))
          for j in range(len(B))] for i in range(len(B))])
    torsion_primal = [factor for factor in factores_primal if factor > 1]
    torsion_dual = [factor for factor in factores_dual if factor > 1]

    rango = _rango_grafo(nodos, aristas)
    rango_dual = len(aristas) - rango

    autodual = None
    if permutacion is not None:
        autodual = _es_autodual(nodos, aristas, permutacion)

    return {
        "nombre": nombre,
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "elementos": len(aristas),
        "rango": rango,
        "rango_dual": rango_dual,
        "suma_rangos": rango + rango_dual,
        "paridad_elementos": len(aristas) % 2,
        "forma_smith_primal": factores_primal,
        "forma_smith_dual": factores_dual,
        "torsion_primal": torsion_primal,
        "torsion_dual": torsion_dual,
        "grupo_critico_autodual": torsion_primal == torsion_dual,
        "volumen_primal": _producto(
            [[sum(A[i][k] * A[j][k] for k in range(len(aristas)))
              for j in range(len(A))] for i in range(len(A))]),
        "volumen_dual": _producto(
            [[sum(B[i][k] * B[j][k] for k in range(len(aristas)))
              for j in range(len(B))] for i in range(len(B))]),
        "tutte_21": _tutte(nodos, aristas, 2, 1),
        "tutte_12": _tutte(nodos, aristas, 1, 2),
        "tutte_dual_21": _tutte_dual(nodos, aristas, 2, 1),
        "tutte_dual_12": _tutte_dual(nodos, aristas, 1, 2),
        "permutacion": list(permutacion) if permutacion is not None else None,
        "autodual_por_permutacion": autodual,
    }


def auditar_autodualidad():
    """H_ZK_94: obstruccion de paridad, dualidad de Tutte y grupo critico."""
    informes = [_informe(nombre, nodos, aristas, permutacion)
                for nombre, nodos, aristas, permutacion in GRAFOS]
    por_nombre = {informe["nombre"]: informe for informe in informes}

    k4 = por_nombre["K4"]
    k5 = por_nombre["K5"]
    k33 = por_nombre["K33"]
    w4 = por_nombre["W4"]
    k23 = por_nombre["K23"]

    paridad = {
        "k33_elementos": k33["elementos"],
        "k33_paridad": k33["paridad_elementos"],
        "k33_excluido": k33["paridad_elementos"] == 1,
        "k5_elementos": k5["elementos"],
        "k5_paridad": k5["paridad_elementos"],
        "k5_par_no_basta": (k5["paridad_elementos"] == 0
                            and k5["tutte_21"] != k5["tutte_12"]),
        "identidad_suma": all(informe["suma_rangos"] == informe["elementos"]
                              for informe in informes),
    }

    dualidad_tutte = [
        {
            "nombre": informe["nombre"],
            "tutte_21": informe["tutte_21"],
            "tutte_12": informe["tutte_12"],
            "tutte_dual_21": informe["tutte_dual_21"],
            "tutte_dual_12": informe["tutte_dual_12"],
            "intercambia": (informe["tutte_dual_21"] == informe["tutte_12"]
                            and informe["tutte_dual_12"] == informe["tutte_21"]),
            "simetrico": informe["tutte_21"] == informe["tutte_12"],
        }
        for informe in informes
    ]

    leyes = {
        "identidad_rango_dual": paridad["identidad_suma"],
        "k33_excluido_por_paridad": paridad["k33_excluido"],
        "par_no_basta_para_k5": paridad["k5_par_no_basta"],
        "dualidad_de_tutte": all(caso["intercambia"]
                                 for caso in dualidad_tutte),
        "grupo_critico_autodual": all(
            informe["grupo_critico_autodual"] for informe in informes),
        "k4_autodual": bool(k4["autodual_por_permutacion"] is True),
        "w4_autodual": bool(w4["autodual_por_permutacion"] is True),
        "k5_no_autodual": bool(k5["tutte_21"] != k5["tutte_12"]),
        "k33_no_autodual": bool(k33["elementos"] % 2 == 1),
        "k23_no_autodual": bool(k23["rango"] != k23["rango_dual"]),
        "k4_tutte_simetrico": bool(k4["tutte_21"] == k4["tutte_12"] == 38),
        "k5_tutte_no_simetrico": bool(
            k5["tutte_21"] == 291 and k5["tutte_12"] == 728),
        "k33_tutte_no_simetrico": bool(
            k33["tutte_21"] == 328 and k33["tutte_12"] == 205),
    }
    return {
        "metodo": "paridad_y_dualidad_de_tutte",
        "campo": "int",
        "grafos": informes,
        "paridad": paridad,
        "dualidad_tutte": dualidad_tutte,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_autodualidad(resultado):
    """Recomputa el bloque y exige paridad, dualidad y las permutaciones."""
    esperado = auditar_autodualidad()
    if resultado != esperado:
        raise AssertionError("el bloque de autodualidad no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de autodualidad falla")
    por_nombre = {informe["nombre"]: informe
                  for informe in resultado["grafos"]}
    if not por_nombre["K4"]["autodual_por_permutacion"]:
        raise AssertionError("K_4 no certifica autodualidad")
    if not por_nombre["W4"]["autodual_por_permutacion"]:
        raise AssertionError("W_4 no certifica autodualidad")
    if por_nombre["K5"]["autodual_por_permutacion"] is not None:
        raise AssertionError("K_5 no deberia traer permutacion autodual")
    if resultado["paridad"]["k33_paridad"] != 1:
        raise AssertionError("K_{3,3} no queda excluido por paridad")
    if not all(caso["intercambia"] for caso in resultado["dualidad_tutte"]):
        raise AssertionError("la dualidad de Tutte no se cumple")
