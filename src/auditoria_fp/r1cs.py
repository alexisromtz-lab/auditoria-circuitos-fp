"""Circuito R1CS sobre F_p: evaluacion, testigo y jacobiano.

Una restriccion es `(A w) * (B w) - (C w) = 0`. El indice 0 es la variable
constante fijada a 1; las primeras `n_pub` variables son publicas.
"""

from .aritmetica import es_primo, producto_punto, rango

CAMPOS = ("A", "B", "C")


def validar_circuito(circuito):
    p = circuito["p"]
    n = circuito["n_vars"]
    n_pub = circuito["n_pub"]
    if n_pub < 1 or n_pub > n:
        raise ValueError("n_pub fuera de rango")
    if not es_primo(p):
        raise ValueError("p debe ser primo")
    for k, restriccion in enumerate(circuito["restricciones"]):
        for campo in CAMPOS:
            if len(restriccion[campo]) != n:
                raise ValueError("restriccion %d campo %s" % (k, campo))
    if len(circuito["witness"]) != n:
        raise ValueError("witness de longitud incorrecta")
    if circuito["witness"][0] % p != 1:
        raise ValueError("la variable constante debe valer 1")
    return True


def evaluar_restriccion(restriccion, w, p):
    a = producto_punto(restriccion["A"], w, p)
    b = producto_punto(restriccion["B"], w, p)
    c = producto_punto(restriccion["C"], w, p)
    return (a * b - c) % p


def evaluar(circuito, w):
    p = circuito["p"]
    return [evaluar_restriccion(r, w, p)
            for r in circuito["restricciones"]]


def es_valido(circuito, w):
    return all(v == 0 for v in evaluar(circuito, w))


def publico(circuito, w):
    return list(w[:circuito["n_pub"]])


def privado(circuito, w):
    return list(w[circuito["n_pub"]:])


def jacobiano(circuito, w):
    """Jacobiano de `(A w) * (B w) - C w` respecto de todas las variables."""
    p = circuito["p"]
    J = []
    for restriccion in circuito["restricciones"]:
        a = producto_punto(restriccion["A"], w, p)
        b = producto_punto(restriccion["B"], w, p)
        fila = [(b * restriccion["A"][j]
                 + a * restriccion["B"][j]
                 - restriccion["C"][j]) % p
                for j in range(circuito["n_vars"])]
        J.append(fila)
    return J


def jacobiano_privado(circuito, w):
    J = jacobiano(circuito, w)
    n_pub = circuito["n_pub"]
    return [fila[n_pub:] for fila in J]


def rango_jacobiano(circuito, w):
    return rango(jacobiano_privado(circuito, w), circuito["p"])


def dimension_tangente(circuito, w):
    """Devuelve `(rango, n_priv - rango)` en el testigo `w`."""
    n_priv = circuito["n_vars"] - circuito["n_pub"]
    r = rango_jacobiano(circuito, w)
    return r, n_priv - r


def variables_privadas(circuito):
    return list(range(circuito["n_pub"], circuito["n_vars"]))
