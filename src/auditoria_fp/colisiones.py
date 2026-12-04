"""Decision exacta acotada de colisiones y unicidad de testigos.

Se distinguen tres niveles de evidencia:

* ``dimension_tangente``: nulidad del jacobiano en el testigo. Es informacion
  local; no decide unicidad global.
* ``colision``: dos testigos distintos, validos y con el mismo vector
  publico. Es una refutacion exhibida.
* ``unico_global``: solo se declara con un certificado de enumeracion
  exhaustiva sobre un dominio finito declarado y acotado.

No se declara unicidad global a partir de un jacobiano de rango completo.
"""

from itertools import product

from .aritmetica import producto_punto, resolver
from .r1cs import (dimension_tangente, es_valido, jacobiano_privado,
                   publico, validar_circuito)

LIMITE_ENUMERACION = 200000


def _es_lineal(circuito):
    """Cierto si cada restriccion es lineal en las variables privadas.

    El producto ``(A w)(B w)`` es lineal si a lo sumo uno de ``A`` o ``B``
    tiene soporte en variables privadas. Es una condicion suficiente, no
    necesaria.
    """
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    n = circuito["n_vars"]
    for r in circuito["restricciones"]:
        a_priv = any(r["A"][j] % p for j in range(n_pub, n))
        b_priv = any(r["B"][j] % p for j in range(n_pub, n))
        if a_priv and b_priv:
            return False
    return True


def _sistema_lineal_privado(circuito, w):
    """Matriz y termino independiente del sistema en las privadas."""
    p = circuito["p"]
    n = circuito["n_vars"]
    n_pub = circuito["n_pub"]
    M = []
    rhs = []
    for r in circuito["restricciones"]:
        a = sum(r["A"][j] * w[j] for j in range(n_pub)) % p
        b = sum(r["B"][j] * w[j] for j in range(n_pub)) % p
        c = sum(r["C"][j] * w[j] for j in range(n_pub)) % p
        coef = []
        for j in range(n_pub, n):
            coef.append((b * r["A"][j] + a * r["B"][j] - r["C"][j]) % p)
        M.append(coef)
        rhs.append((-((a * b - c) % p)) % p)
    return M, rhs


def _decidir_lineal(circuito, w):
    p = circuito["p"]
    n_priv = circuito["n_vars"] - circuito["n_pub"]
    M, rhs = _sistema_lineal_privado(circuito, w)
    _, dimension = dimension_tangente(circuito, w)
    if not M:
        if n_priv == 0:
            return {"nivel": "unico_global", "metodo": "lineal",
                    "alcance": "privadas_para_publico_fijo",
                    "dimension_tangente": 0, "rango_privado": 0,
                    "soluciones": 1}
        testigo = publico(circuito, w) + [1] + [0] * (n_priv - 1)
        return {"nivel": "colision", "metodo": "lineal",
                "alcance": "privadas_para_publico_fijo",
                "dimension_tangente": dimension, "rango_privado": 0,
                "testigo_colision": testigo, "soluciones": None}
    solucion = resolver(M, rhs, p)
    if solucion is None:
        return {"nivel": "sin_solucion", "metodo": "lineal",
                "dimension_tangente": dimension, "soluciones": 0}
    particular, base, _ = solucion
    if not base:
        return {"nivel": "unico_global", "metodo": "lineal",
                "alcance": "privadas_para_publico_fijo",
                "dimension_tangente": dimension, "rango_privado": n_priv,
                "soluciones": 1}
    direccion = base[0]
    colision = [(particular[j] + direccion[j]) % p for j in range(n_priv)]
    testigo = publico(circuito, w) + colision
    if not es_valido(circuito, testigo):
        raise AssertionError("la solucion lineal propuesta no es valida")
    return {"nivel": "colision", "metodo": "lineal",
            "alcance": "privadas_para_publico_fijo",
            "dimension_tangente": dimension, "rango_privado": n_priv - len(base),
            "testigo_colision": testigo, "soluciones": None}


def _dominio_exhaustivo(circuito, dominio):
    """Prepara la enumeracion o devuelve ``None`` si no es acotada."""
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    privadas = list(range(n_pub, circuito["n_vars"]))
    if set(privadas) - set(dominio):
        return None
    valores = []
    total = 1
    for j in privadas:
        vals = sorted({v % p for v in dominio[j]})
        valores.append(vals)
        total *= len(vals)
    if total > LIMITE_ENUMERACION:
        return None
    return privadas, valores, total


def _decidir_dominio(circuito, w, dominio):
    preparado = _dominio_exhaustivo(circuito, dominio)
    if preparado is None:
        return None
    privadas, valores, total = preparado
    publico_fijo = publico(circuito, w)
    soluciones = []
    for combinacion in product(*valores):
        testigo = publico_fijo + list(combinacion)
        if es_valido(circuito, testigo):
            soluciones.append(testigo)
    _, dimension = dimension_tangente(circuito, w)
    base = {"metodo": "dominio_finito",
            "alcance": "dominio_declarado_acotado",
            "dimension_tangente": dimension,
            "cardinalidad_dominio": total,
            "soluciones": len(soluciones)}
    if not soluciones:
        base["nivel"] = "sin_solucion"
        return base
    if len(soluciones) == 1:
        base["nivel"] = "unico_global"
        base["testigo_unico"] = soluciones[0]
        return base
    base["nivel"] = "colision"
    base["testigo_colision"] = soluciones[1]
    base["testigo_base"] = soluciones[0]
    return base


def _segundo_orden_nulo(circuito, direccion):
    p = circuito["p"]
    for r in circuito["restricciones"]:
        a = producto_punto(r["A"], direccion, p)
        b = producto_punto(r["B"], direccion, p)
        if (a * b) % p:
            return False
    return True


def _direccion_util(circuito, w):
    """Busca una direccion nula cuyo segundo orden se anule siempre."""
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    n_priv = circuito["n_vars"] - n_pub
    J = jacobiano_privado(circuito, w)
    if not J:
        return None
    solucion = resolver(J, [0] * len(J), p)
    if solucion is None:
        return None
    _, base, _ = solucion
    candidatas = list(base)
    for i in range(len(base)):
        for j in range(i + 1, len(base)):
            candidatas.append([(base[i][k] + base[j][k]) % p
                               for k in range(n_priv)])
    for direccion in candidatas:
        completa = [0] * n_pub + direccion
        if _segundo_orden_nulo(circuito, completa):
            return completa
    return None


def decidir(circuito, dominio=None):
    """Decide lo que sea decidible y reporta honestamente el resto.

    ``dominio`` es un diccionario ``{indice_de_variable: [valores]}`` para
    todas las variables privadas. Si esta completo y el producto de sus
    cardinalidades no excede ``LIMITE_ENUMERACION``, la decision es exacta
    sobre ese dominio.
    """
    validar_circuito(circuito)
    w = list(circuito["witness"])
    if not es_valido(circuito, w):
        raise ValueError("el testigo declarado no satisface el circuito")
    if dominio:
        decision = _decidir_dominio(circuito, w, dominio)
        if decision is not None:
            return decision
    rango, dimension = dimension_tangente(circuito, w)
    if _es_lineal(circuito):
        decision = _decidir_lineal(circuito, w)
        decision["dimension_tangente"] = dimension
        return decision
    if dimension > 0:
        direccion = _direccion_util(circuito, w)
        if direccion is not None:
            p = circuito["p"]
            testigo = [(w[j] + direccion[j]) % p
                       for j in range(circuito["n_vars"])]
            if not es_valido(circuito, testigo):
                raise AssertionError("la direccion nula no produce colision")
            return {"nivel": "colision", "metodo": "direccion_nula",
                    "alcance": "privadas_para_publico_fijo",
                    "dimension_tangente": dimension,
                    "testigo_colision": testigo,
                    "direccion": direccion}
    return {"nivel": "no_decidido", "metodo": "jacobiano",
            "alcance": "solo_dimension_tangente",
            "dimension_tangente": dimension,
            "rango_jacobiano": rango,
            "motivo": ("sin certificado global; el rango tangente no "
                       "decide unicidad sobre F_p")}
