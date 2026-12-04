"""Casos canonicos de la auditoria v0.1.0.

Todos los numeros son enteros. El campo ``dominio`` solo se declara cuando
la decision se toma por enumeracion exacta y acotada; no se deduce del
jacobiano.
"""

P = 101


def _restriccion(a, b, c):
    return {"A": [x % P for x in a],
            "B": [x % P for x in b],
            "C": [x % P for x in c]}


def circuito_vulnerable():
    """x = b0 + 2 b1, sin restricciones sobre b0 y b1.

    El testigo base es [1, 1, 1, 0]. La relacion lineal deja una direccion
    libre en las privadas, de modo que el mismo x admite otra apertura.
    """
    return {
        "p": P,
        "n_vars": 4,
        "n_pub": 2,
        "restricciones": [
            _restriccion([0, 1, -1, -2], [1, 0, 0, 0], [0, 0, 0, 0]),
        ],
        "witness": [1, 1, 1, 0],
    }


def circuito_blindado():
    """Igual que el vulnerable, con b0 y b1 forzados a ser booleanos.

    Las restricciones adicionales son b0^2 - b0 = 0 y b1^2 - b1 = 0. El
    jacobiano privado tiene rango 2 en el testigo, pero la unicidad global
    se certifica enumerando el dominio {0,1}^2, no por el rango.
    """
    return {
        "p": P,
        "n_vars": 4,
        "n_pub": 2,
        "restricciones": [
            _restriccion([0, 1, -1, -2], [1, 0, 0, 0], [0, 0, 0, 0]),
            _restriccion([0, 0, 1, 0], [0, 0, 1, 0], [0, 0, 1, 0]),
            _restriccion([0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1]),
        ],
        "witness": [1, 1, 1, 0],
    }


def circuito_cuadratico():
    """x = b0 * b1 sobre F_101, con x = 1.

    El jacobiano tiene rango 1 y dimension tangente 1. La unicidad no se
    decide por ese dato: sobre el dominio completo F_101 x F_101 hay 100
    aperturas validas, que se exhiben por enumeracion exacta.
    """
    return {
        "p": P,
        "n_vars": 4,
        "n_pub": 2,
        "restricciones": [
            _restriccion([0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0]),
        ],
        "witness": [1, 1, 1, 1],
    }


def casos():
    """Lista ordenada de casos con su dominio declarado, si existe."""
    return [
        {
            "nombre": "vulnerable_lineal",
            "descripcion": "x = b0 + 2 b1 sin dominio booleano",
            "circuito": circuito_vulnerable(),
            "dominio": None,
        },
        {
            "nombre": "blindado_booleano",
            "descripcion": "x = b0 + 2 b1 con b0, b1 en {0,1}",
            "circuito": circuito_blindado(),
            "dominio": {2: [0, 1], 3: [0, 1]},
        },
        {
            "nombre": "cuadratico_producto",
            "descripcion": "x = b0 * b1 sobre F_101 x F_101, x = 1",
            "circuito": circuito_cuadratico(),
            "dominio": {2: list(range(P)), 3: list(range(P))},
        },
    ]
