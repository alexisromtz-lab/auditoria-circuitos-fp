"""Casos canonicos de la auditoria.

Los casos de ``v0.1.0`` se conservan sin cambios sobre ``F_101``. Los casos
algebraicos de ``v0.2.0`` usan el mismo formato R1CS pero se certifican con
Groebner, eliminacion o Hensel multivariado; no se enumeran dominios grandes.

Todos los numeros son enteros. El campo ``dominio`` solo se declara cuando
la decision se toma por enumeracion exacta y acotada; no se deduce del
jacobiano.
"""

P = 101
P_GRANDE = 1000003

# Primo real de BN254. Vive aqui para que las definiciones canonicas de
# ``v0.7.0`` (H_ZK_13 y H_ZK_14) tengan un unico origen de verdad.
P_BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617


def _restriccion(a, b, c, p=P):
    return {"A": [x % p for x in a],
            "B": [x % p for x in b],
            "C": [x % p for x in c]}


def circuito_vulnerable(p=P):
    """x = b0 + 2 b1, sin restricciones sobre b0 y b1.

    El testigo base es [1, 1, 1, 0]. La relacion lineal deja una direccion
    libre en las privadas, de modo que el mismo x admite otra apertura.
    """
    return {
        "p": p,
        "n_vars": 4,
        "n_pub": 2,
        "restricciones": [
            _restriccion([0, 1, -1, -2], [1, 0, 0, 0], [0, 0, 0, 0], p),
        ],
        "witness": [1, 1, 1, 0],
    }


def circuito_blindado(p=P):
    """Igual que el vulnerable, con b0 y b1 forzados a ser booleanos.

    Las restricciones adicionales son b0^2 - b0 = 0 y b1^2 - b1 = 0. El
    jacobiano privado tiene rango 2 en el testigo. El caso canonico de
    ``v0.1.0`` certifica unicidad enumerando ``{0,1}^2``; la variante de
    ``v0.2.0`` la certifica con la base de Groebner reducida.
    """
    return {
        "p": p,
        "n_vars": 4,
        "n_pub": 2,
        "restricciones": [
            _restriccion([0, 1, -1, -2], [1, 0, 0, 0], [0, 0, 0, 0], p),
            _restriccion([0, 0, 1, 0], [0, 0, 1, 0], [0, 0, 1, 0], p),
            _restriccion([0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], p),
        ],
        "witness": [1, 1, 1, 0],
    }


def circuito_cuadratico(p=P):
    """x = b0 * b1 sobre F_p, con x = 1.

    El jacobiano tiene rango 1 y dimension tangente 1. La unicidad no se
    decide por ese dato: sobre el dominio completo F_p x F_p hay p-1
    aperturas validas, que se exhiben por enumeracion exacta.
    """
    return {
        "p": p,
        "n_vars": 4,
        "n_pub": 2,
        "restricciones": [
            _restriccion([0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], p),
        ],
        "witness": [1, 1, 1, 1],
    }


def circuito_is_zero_vulnerable(p=P_GRANDE):
    """``in * out = 0`` sin la restriccion que fija ``out``.

    Con ``in = 0`` el ideal de las privadas es nulo: ``out`` es libre y
    ``(in=0, out=0)`` colisiona con ``(in=0, out=1)``.
    """
    return {
        "p": p,
        "n_vars": 3,
        "n_pub": 2,
        "restricciones": [
            _restriccion([0, 1, 0], [0, 0, 1], [0, 0, 0], p),
        ],
        "witness": [1, 0, 0],
    }


def circuito_is_zero_blindado(p=P_GRANDE, entrada=0):
    """Version blindada de ``is_zero``.

    Restricciones:

    * ``in * inv + out = 1``  (es decir ``in * inv = 1 - out``),
    * ``in * out = 0``,
    * ``out * inv = 0``.

    Con ``in = 0`` la base reducida es ``[out - 1, inv]`` y el testigo
    privado es unico. Con ``in != 0`` la base es ``[out, inv - in^{-1}]``.
    """
    valor = entrada % p
    inverso = 0 if valor == 0 else pow(valor, p - 2, p)
    return {
        "p": p,
        "n_vars": 4,
        "n_pub": 2,
        "restricciones": [
            _restriccion([0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0], p),
            _restriccion([0, 1, 0, 0], [0, 0, 0, 1], [1, 0, -1, 0], p),
            _restriccion([0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0], p),
        ],
        "witness": [1, valor, 1 if valor == 0 else 0, inverso],
    }


def circuito_aritmetico(p=P):
    """Circuito cubico ``y = x^2``, ``z = x*y``, ``z - 3y - 2x + 6 = 0``.

    Eliminando ``y`` y ``z`` queda ``x^3 - 3x^2 - 2x + 6 =
    (x-3)(x^2-2)``. Sobre ``F_101`` solo hay una raiz, ``x = 3``; sobre la
    clausura algebraica hay tres. Es el ejemplo que separa unicidad sobre
    ``F_p`` de unicidad sobre ``\\overline{F_p}``.
    """
    return {
        "p": p,
        "n_vars": 4,
        "n_pub": 1,
        "restricciones": [
            _restriccion([0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], p),
            _restriccion([0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], p),
            _restriccion([1, 0, 0, 0], [6, -2, -3, 1], [0, 0, 0, 0], p),
        ],
        "witness": [1, 3, 9, 27],
    }


def circuito_conica_rotacion(p=P):
    """Conica ``u^2 + v^2 = 1`` con testigo ``(u, v) = (1, 0)``.

    Se introduce ``t = u^2`` y ``s = v^2`` para expresar la forma
    cuadratica como tres restricciones R1CS. La unica variable publica es
    la constante ``1``; por tanto, cualquier otro punto de la conica es una
    colision. En ``(1, 0)`` la direccion tangente es ``(0, 1)``, pero el
    segundo orden es ``1``: la busqueda lineal falla y hace falta cortar la
    curva.
    """
    return {
        "p": p,
        "n_vars": 5,
        "n_pub": 1,
        "restricciones": [
            _restriccion([0, 1, 0, 0, 0], [0, 1, 0, 0, 0],
                         [0, 0, 0, 1, 0], p),
            _restriccion([0, 0, 1, 0, 0], [0, 0, 1, 0, 0],
                         [0, 0, 0, 0, 1], p),
            _restriccion([0, 0, 0, 1, 1], [1, 0, 0, 0, 0],
                         [1, 0, 0, 0, 0], p),
        ],
        "witness": [1, 1, 0, 1, 0],
    }


def circuito_unsat_publico(p=P):
    """Dos restricciones incompatibles sobre el mismo publico fijado.

    Con la variable publica constante igual a ``1``, las privadas son
    ``x = 0`` y ``x - 1 = 0``. El ideal privado es ``(1)``: no existe
    testigo para ese publico.
    """
    return {
        "p": p,
        "n_vars": 2,
        "n_pub": 1,
        "restricciones": [
            _restriccion([0, 1], [1, 0], [0, 0], p),
            _restriccion([0, 1], [1, 0], [1, 0], p),
        ],
        "witness": [1, 0],
    }


def _univariado(coefs, p=P):
    """Coeficientes ascendentes a un polinomio de una variable."""
    return {(i,): c % p for i, c in enumerate(coefs) if c % p}


def casos_unsat():
    """Controles de insatisfacibilidad de ``v0.3.0``.

    Los tres primeros son ideales unitarios. El cuarto es el control
    negativo: ``x^2 - 2`` no tiene raiz en ``F_101``, pero su ideal no es
    ``(1)``, de modo que no admite certificado de Nullstellensatz. El quinto
    deriva el ideal de un R1CS con dos restricciones incompatibles. El sexto
    agota el presupuesto de forma deliberada para comprobar que no se emite
    un falso negativo.
    """
    return [
        {
            "nombre": "unsat_lineal_x0_x1",
            "descripcion": "x = 0 y x - 1 = 0 sobre F_101; cofactores 1 y -1",
            "p": P,
            "generadores": [_univariado([0, 1]),
                            _univariado([-1, 1])],
        },
        {
            "nombre": "unsat_booleano_b2_b",
            "descripcion": ("b^2 - b = 0 y b - 2 = 0 sobre F_101; "
                            "contradiccion no lineal"),
            "p": P,
            "generadores": [_univariado([0, -1, 1]),
                            _univariado([-2, 1])],
        },
        {
            "nombre": "unsat_gcd_x2_menos_1_x_menos_2",
            "descripcion": ("x^2 - 1 = 0 y x - 2 = 0 sobre F_101; "
                            "gcd unitario por Euclides"),
            "p": P,
            "generadores": [_univariado([-1, 0, 1]),
                            _univariado([-2, 1])],
        },
        {
            "nombre": "falso_unsat_x2_menos_2",
            "descripcion": ("x^2 - 2 sobre F_101: sin raiz en F_101 pero "
                            "con raiz en F_101^2; no hay certificado"),
            "p": P,
            "generadores": [_univariado([-2, 0, 1])],
        },
        {
            "nombre": "unsat_circuito_publico",
            "descripcion": ("R1CS con x = 0 y x - 1 = 0 para el mismo "
                            "publico; ideal privado unitario"),
            "p": P,
            "circuito": circuito_unsat_publico(P),
            "orden": [1],
        },
        {
            "nombre": "presupuesto_control",
            "descripcion": ("x^2 - 1 y x^2 - 2 con max_pasos = 0: el "
                            "presupuesto se agota sin emitir falso negativo"),
            "p": P,
            "generadores": [_univariado([-1, 0, 1]),
                            _univariado([-2, 0, 1])],
            "max_pasos": 0,
        },
    ]


def casos_implicacion():
    """Casos de pertenencia al ideal y al radical de ``v0.4.0``.

    El ideal ``I = (x^2, y - x)`` tiene a ``x`` en su radical pero no en
    ``I``: el certificado de Rabinowitsch lo prueba con ``1 - t x``. El
    objetivo ``x - 1`` no pertenece al radical y se refuta con el punto
    ``(0, 0)``. El ultimo caso agota el presupuesto de Buchberger.
    """
    p = P
    generadores = [{(2, 0): 1}, {(0, 1): 1, (1, 0): p - 1}]
    return [
        {
            "nombre": "implicado_ideal_x2_yx",
            "descripcion": ("I = (x^2, y - x); x^2 esta en I con "
                            "cofactor 1"),
            "p": p,
            "generadores": generadores,
            "objetivo": {(2, 0): 1},
        },
        {
            "nombre": "implicado_radical_x2_yx",
            "descripcion": ("I = (x^2, y - x); x esta en sqrt(I) pero no "
                            "en I: testigo de Rabinowitsch"),
            "p": p,
            "generadores": generadores,
            "objetivo": {(1, 0): 1},
        },
        {
            "nombre": "no_implicado_x_menos_1",
            "descripcion": ("I = (x^2, y - x); x - 1 no esta en sqrt(I): "
                            "el punto (0, 0) lo refuta"),
            "p": p,
            "generadores": generadores,
            "objetivo": {(1, 0): 1, (0, 0): p - 1},
        },
        {
            "nombre": "presupuesto_implicacion",
            "descripcion": ("I = (x^2, y - x) con max_pasos = 0: el "
                            "presupuesto se agota sin emitir conclusion"),
            "p": p,
            "generadores": generadores,
            "objetivo": {(1, 0): 1},
            "max_pasos": 0,
        },
    ]


def casos_obstruccion():
    """Casos de obstruccion y ramificacion p-adica de ``v0.4.0``.

    Todos parten de una solucion modulo ``p`` con jacobiano singular. El
    primero no levanta a ``p^2`` por incompatibilidad lineal. Los siguientes
    estudian ``x^2 - p^2 a``: dos ramas si ``a`` es residuo cuadratico no
    nulo, una si ``a = 0`` y ninguna si no es residuo. El ultimo es la
    cúspide ``(x^2, y - x)`` en dos variables.
    """
    p = 5
    return [
        {
            "nombre": "obstruccion_lineal_p2",
            "descripcion": ("x^2 - p sobre F_5: el jacobiano nulo impide "
                            "levantar a p^2 (testigo dual)"),
            "p": p,
            "sistema": [{(2,): 1, (0,): -p}],
            "base": [0],
        },
        {
            "nombre": "ramificacion_residuo",
            "descripcion": ("x^2 - p^2 sobre F_5: a = 1 es residuo, dos "
                            "ramas u = +-1 en p^3"),
            "p": p,
            "sistema": [{(2,): 1, (0,): -p * p}],
            "base": [0],
        },
        {
            "nombre": "ramificacion_no_residuo",
            "descripcion": ("x^2 - 2 p^2 sobre F_5: a = 2 no es residuo, "
                            "ninguna rama en p^3"),
            "p": p,
            "sistema": [{(2,): 1, (0,): -2 * p * p}],
            "base": [0],
        },
        {
            "nombre": "ramificacion_cero",
            "descripcion": ("x^2 sobre F_5: a = 0, una sola rama u = 0"),
            "p": p,
            "sistema": [{(2,): 1}],
            "base": [0],
        },
        {
            "nombre": "cuspide_p3",
            "descripcion": ("(x^2, y - x) en (0, 0) sobre F_5: jacobiano "
                            "singular y una rama proyectada en p^3"),
            "p": p,
            "sistema": [{(2, 0): 1}, {(0, 1): 1, (1, 0): -1}],
            "base": [0, 0],
        },
    ]


def casos():
    """Casos canonicos de ``v0.1.0``, con su dominio declarado si existe."""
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


def casos_algebraicos():
    """Casos de ``v0.2.0`` certificados sin enumerar ``F_p^k``.

    Cada entrada declara el motor de certificacion y sus parametros. El
    recibo y el verificador autonomo recomputan el certificado.
    """
    return [
        {
            "nombre": "blindado_booleano_p1000003",
            "descripcion": ("x = b0 + 2 b1 con b0, b1 booleanos sobre "
                            "F_1000003; unicidad por Groebner"),
            "circuito": circuito_blindado(P_GRANDE),
            "metodo": "unico_groebner",
            "orden": [2, 3],
        },
        {
            "nombre": "is_zero_blindado",
            "descripcion": ("is_zero blindado con in = 0 sobre F_1000003; "
                            "unica apertura (out=1, inv=0)"),
            "circuito": circuito_is_zero_blindado(P_GRANDE, 0),
            "metodo": "unico_groebner",
            "orden": [2, 3],
        },
        {
            "nombre": "is_zero_vulnerable",
            "descripcion": ("is_zero sin blindaje con in = 0 sobre "
                            "F_1000003; ideal nulo y colision out=0/out=1"),
            "circuito": circuito_is_zero_vulnerable(P_GRANDE),
            "metodo": "ideal_nulo",
        },
        {
            "nombre": "aritmetico_cubica",
            "descripcion": ("(x-3)(x^2-2) sobre F_101: grado 3 sobre la "
                            "clausura, una sola raiz en F_101"),
            "circuito": circuito_aritmetico(),
            "metodo": "unico_aritmetico",
            "orden": [3, 2, 1],
        },
        {
            "nombre": "conica_rotacion",
            "descripcion": ("u^2 + v^2 = 1 sobre F_101; en (1,0) la "
                            "tangente falla y la curva da la colision (0,1)"),
            "circuito": circuito_conica_rotacion(),
            "metodo": "colision_curva",
            "orden": [1, 2, 3, 4],
            "corte_pos": 0,
            "corte_valor": 0,
            "objetivo_pos": 1,
        },
    ]


# ---------------------------------------------------------------------------
# Casos canonicos de ``v0.7.0`` sobre el primo real de BN254.
# ---------------------------------------------------------------------------
#
# Los ideales de H_ZK_13 se describen con exponentes densos (uno por
# variable) y coeficientes enteros; el constructor de polinomios vive en
# ``polinomios.py`` y se aplica en ``circuitos_binarios.py``. No hay
# ``float``, red ni reloj.

def ideales_stickelberger_bn254():
    """Ideales cero-dimensionales canonicos de H_ZK_13 sobre BN254.

    Los dos primeros son de dimension positiva y se usan para la dimension
    de Krull; los dos ultimos son cero-dimensionales y separan la
    maleabilidad benigna (salida escalar constante con varias aperturas)
    de la ambiguedad de salida (la salida recorre varios valores de ``F_p``).
    """
    p = P_BN254
    return [
        {
            "nombre": "num2bits3_vulnerable_bn254",
            "descripcion": ("Ideal privado de Num2Bits(3) con in = 0 fijado: "
                            "b0 + 2 b1 + 4 b2 = 0, dimension de Krull 2"),
            "k": 3,
            "salida": 0,
            "generadores": [
                [[[1, 0, 0], 1], [[0, 1, 0], 2], [[0, 0, 1], 4]],
            ],
            "testigos": None,
        },
        {
            "nombre": "less_than3_vulnerable_bn254",
            "descripcion": ("Ideal privado de LessThan(3) con publico "
                            "(out,a,b) = (1,0,1) fijado: d3 = 0 y "
                            "d0 + 2 d1 + 4 d2 = 7, dimension de Krull 2"),
            "k": 4,
            "salida": 0,
            "generadores": [
                [[[1, 0, 0, 0], 1], [[0, 1, 0, 0], 2],
                 [[0, 0, 1, 0], 4], [[0, 0, 0, 1], 8],
                 [[0, 0, 0, 0], (p - 7) % p]],
                [[[0, 0, 0, 1], 1]],
            ],
            "testigos": None,
        },
        {
            "nombre": "maleabilidad_benigna_bn254",
            "descripcion": ("out = 0 con tres bits booleanos libres: ocho "
                            "aperturas internas y una sola salida"),
            "k": 4,
            "salida": 0,
            "generadores": [
                [[[1, 0, 0, 0], 1]],
                [[[0, 2, 0, 0], 1], [[0, 1, 0, 0], (p - 1) % p]],
                [[[0, 0, 2, 0], 1], [[0, 0, 1, 0], (p - 1) % p]],
                [[[0, 0, 0, 2], 1], [[0, 0, 0, 1], (p - 1) % p]],
            ],
            "testigos": [[0, 0, 0, 0], [0, 1, 1, 1]],
        },
        {
            "nombre": "ambiguedad_salida_bn254",
            "descripcion": ("out = b0 + 2 b1 + 4 b2 con bits booleanos: la "
                            "salida recorre 0..7, gcd(out) de grado 8"),
            "k": 4,
            "salida": 0,
            "generadores": [
                [[[1, 0, 0, 0], 1], [[0, 1, 0, 0], (p - 1) % p],
                 [[0, 0, 1, 0], (p - 2) % p], [[0, 0, 0, 1], (p - 4) % p]],
                [[[0, 2, 0, 0], 1], [[0, 1, 0, 0], (p - 1) % p]],
                [[[0, 0, 2, 0], 1], [[0, 0, 1, 0], (p - 1) % p]],
                [[[0, 0, 0, 2], 1], [[0, 0, 0, 1], (p - 1) % p]],
            ],
            "testigos": [[0, 0, 0, 0], [1, 1, 0, 0]],
        },
    ]


def pares_compuestos_bn254():
    """Los 64 pares ``(a, b)`` de tres bits que certifica H_ZK_14."""
    return [(a, b) for a in range(8) for b in range(8)]


def testigos_compuestos_bn254():
    """Testigo canonico y ambiguedad de salida de la composicion (a, b)=(0,1).

    La diferencia ``a + 8 - b`` vale 7 en ambos. El testigo canonico usa
    ``d = (1,1,1,0)`` y declara ``out = 1``. El testigo ambiguo usa
    ``d = (p-1,0,0,1)``, que tambien suma 7 modulo ``p``, y declara
    ``out = 0``: la variante vulnerable del comparador no fija la salida.
    """
    p = P_BN254
    return {
        "a": 0,
        "b": 1,
        "diferencia": 7,
        "canonico": {"salida": 1, "bits_d": [1, 1, 1, 0]},
        "ambiguo": {"salida": 0, "bits_d": [p - 1, 0, 0, 1]},
    }


# ---------------------------------------------------------------------------
# Casos canonicos de ``v0.8.0`` sobre el primo real de BN254.
# ---------------------------------------------------------------------------
#
# H_ZK_15: traza de Dickson, radical de Jacobson e idempotentes ortogonales.
# H_ZK_16: equivalencia bilateral de ideales de frontera y diferencia de
# esquema al especializar una entrada.

def ideales_jacobson_bn254():
    """Ideales cero-dimensionales canonicos de H_ZK_15 sobre BN254.

    ``raiz_doble_nilpotente_bn254`` es ``(x - 1)^2``: el algebra tiene
    dimension 2, la traza de Dickson tiene rango 1 y ``dim Jac = 1``; el
    unico idempotente es la identidad y su componente es nilpotente.

    ``bifurcacion_semisimple_bn254`` es ``out = x`` con ``x^2 - x = 0``: el
    algebra tiene dimension 2 y es reducida (``rango(T) = 2``); los dos
    idempotentes ``E_0`` y ``E_1`` tienen rango 1 y descomponen la salida en
    los dos valores racionales 0 y 1.
    """
    p = P_BN254
    return [
        {
            "nombre": "raiz_doble_nilpotente_bn254",
            "descripcion": ("(x - 1)^2 = 0: dimension 2, rango de la traza 1, "
                            "radical de Jacobson de dimension 1 e idempotente "
                            "unico igual a la identidad"),
            "k": 1,
            "salida": 0,
            "generadores": [
                [[[2], 1], [[1], (p - 2) % p], [[0], 1]],
            ],
        },
        {
            "nombre": "bifurcacion_semisimple_bn254",
            "descripcion": ("out = x con x^2 - x = 0: dimension 2, algebra "
                            "reducida y dos idempotentes ortogonales de rango "
                            "1 que separan las salidas 0 y 1"),
            "k": 2,
            "salida": 0,
            "generadores": [
                [[[1, 0], 1], [[0, 1], (p - 1) % p]],
                [[[0, 2], 1], [[0, 1], (p - 1) % p]],
            ],
        },
    ]


def equivalencias_bn254():
    """Pares de sistemas canonicos de H_ZK_16 sobre BN254.

    * ``mux1`` aritmetico frente a cuadratico: el primero factoriza la
      seleccion con una variable interna ``t = s b``; el segundo impone la
      relacion directamente. Ambos eliminan a
      ``I_ext = <s^2 - s, out - a - s b + s a>`` y son equivalentes.
    * ``is_zero`` vulnerable frente a blindado: comparten la misma clausura
      de Zariski en la frontera ``<in out, out^2 - out>``, pero al fijar
      ``in = 0`` el vulnerable declara una salida ambigua ``out in {0, 1}``
      y el blindado fuerza ``out = 1`` con maleabilidad benigna en ``inv``.
    """
    p = P_BN254
    return [
        {
            "nombre": "mux1_aritmetico_vs_cuadratico_bn254",
            "descripcion": ("Dos codificaciones de out = a + s (b - a) con s "
                            "booleano: la aritmetica introduce t = s b y la "
                            "cuadratica impone la relacion directamente; "
                            "eliminan al mismo ideal de frontera"),
            "vars_ext": [0, 1, 2, 3],
            "salida": 0,
            "sistema_1": {
                "nombre": "mux1_aritmetico_bn254",
                "k": 6,
                "internas": [4, 5],
                "frontera": [0, 1, 2, 3],
                "generadores": [
                    [[[0, 0, 0, 0, 1, 0], 1],
                     [[0, 1, 0, 1, 0, 0], (p - 1) % p]],
                    [[[1, 0, 0, 0, 0, 0], 1],
                     [[0, 0, 1, 0, 0, 0], (p - 1) % p],
                     [[0, 1, 0, 1, 0, 0], (p - 1) % p],
                     [[0, 1, 1, 0, 0, 0], 1]],
                    [[[0, 0, 0, 0, 0, 1], 1],
                     [[0, 1, 0, 0, 0, 0], (p - 1) % p]],
                    [[[0, 0, 0, 0, 0, 2], 1],
                     [[0, 0, 0, 0, 0, 1], (p - 1) % p]],
                ],
            },
            "sistema_2": {
                "nombre": "mux1_cuadratico_bn254",
                "k": 5,
                "internas": [4],
                "frontera": [0, 1, 2, 3],
                "generadores": [
                    [[[1, 0, 0, 0, 0], 1],
                     [[0, 0, 1, 0, 0], (p - 1) % p],
                     [[0, 1, 0, 1, 0], (p - 1) % p],
                     [[0, 1, 1, 0, 0], 1]],
                    [[[0, 0, 0, 0, 1], 1],
                     [[0, 1, 0, 0, 0], (p - 1) % p]],
                    [[[0, 0, 0, 0, 2], 1],
                     [[0, 0, 0, 0, 1], (p - 1) % p]],
                ],
            },
            "especializaciones": [],
        },
        {
            "nombre": "is_zero_esquema_bn254",
            "descripcion": ("IsZero vulnerable frente a blindado: misma "
                            "clausura de Zariski <in out, out^2 - out>; al "
                            "fijar in = 0 el vulnerable deja out ambiguo en "
                            "{0, 1} y el blindado fuerza out = 1"),
            "vars_ext": [0, 1],
            "salida": 1,
            "sistema_1": {
                "nombre": "is_zero_vulnerable_bn254",
                "k": 4,
                "internas": [2, 3],
                "frontera": [0, 1],
                "generadores": [
                    [[[1, 1, 0, 0], 1]],
                    [[[0, 2, 0, 0], 1], [[0, 1, 0, 0], (p - 1) % p]],
                    [[[0, 0, 0, 1], 1], [[0, 1, 0, 0], (p - 1) % p]],
                ],
            },
            "sistema_2": {
                "nombre": "is_zero_blindado_bn254",
                "k": 4,
                "internas": [2, 3],
                "frontera": [0, 1],
                "generadores": [
                    [[[1, 1, 0, 0], 1]],
                    [[[1, 0, 1, 0], 1], [[0, 0, 0, 0], (p - 1) % p],
                     [[0, 1, 0, 0], 1]],
                    [[[0, 0, 0, 1], 1], [[0, 1, 0, 0], (p - 1) % p]],
                ],
            },
            "especializaciones": [
                {"variable": 0, "valor": 0, "salida": 1},
            ],
        },
    ]


# ---------------------------------------------------------------------------
# Casos canonicos de ``v0.9.0`` sobre el primo real de BN254.
# ---------------------------------------------------------------------------
#
# H_ZK_17: saturacion exacta ``I : in^infinito`` con cofactores. Se comparan
# la rama generica ``in != 0`` y la fibra de frontera ``in = 0`` del mismo
# circuito IsZero.
# H_ZK_18: funcion y polinomio de Hilbert afin, indice de estabilizacion y
# multiplicidad de Hilbert-Samuel sobre ideales de dimension 0, 1, 2 y 3.

def saturaciones_bn254():
    """Casos canonicos de H_ZK_17 sobre BN254.

    El saturante es la variable de entrada ``in``. La rama generica
    ``I : in^infinito`` describe el circuito con ``in != 0``; la fibra
    ``I + <in>`` describe la frontera ``in = 0``.
    """
    p = P_BN254
    comun = {
        "k": 4,
        "internas": [2, 3],
        "frontera": [0, 1],
        "variable_saturante": 0,
        "salida": 1,
    }
    return [
        {
            "nombre": "is_zero_vulnerable_saturacion_bn254",
            "descripcion": ("IsZero vulnerable: I = <in out, out^2 - out, "
                            "w - out>. La rama generica es <out> y la fibra "
                            "in = 0 es <in, out^2 - out> con out en {0, 1}"),
            "generadores": [
                [[[1, 1, 0, 0], 1]],
                [[[0, 2, 0, 0], 1], [[0, 1, 0, 0], (p - 1) % p]],
                [[[0, 0, 0, 1], 1], [[0, 1, 0, 0], (p - 1) % p]],
            ],
            **comun
        },
        {
            "nombre": "is_zero_blindado_saturacion_bn254",
            "descripcion": ("IsZero blindado: I = <in out, in inv + out - 1, "
                            "w - out>. La rama generica es <out> y la fibra "
                            "in = 0 es <in, out - 1, w - 1> con out = 1"),
            "generadores": [
                [[[1, 1, 0, 0], 1]],
                [[[1, 0, 1, 0], 1], [[0, 0, 0, 0], (p - 1) % p],
                 [[0, 1, 0, 0], 1]],
                [[[0, 0, 0, 1], 1], [[0, 1, 0, 0], (p - 1) % p]],
            ],
            **comun
        },
    ]


def hilbert_bn254():
    """Casos canonicos de H_ZK_18 sobre BN254.

    Incluye ideales cero-dimensionales de dimension de cociente 1 y 2, y
    ideales de dimension positiva 1, 2 y 3 para medir el grado del polinomio
    de Hilbert y la multiplicidad de Hilbert-Samuel.
    """
    p = P_BN254
    return [
        {
            "nombre": "num2bits3_blindado_bn254",
            "descripcion": ("Num2Bits(3) blindado con in = 1: bits booleanos "
                            "y b0 + 2 b1 + 4 b2 = 1; dimension 0 y "
                            "dim F_p[b]/I = 1"),
            "k": 3,
            "dimension_esperada": 0,
            "multiplicidad_esperada": 1,
            "generadores": [
                [[[0, 0, 0], 1], [[1, 0, 0], (p - 1) % p],
                 [[0, 1, 0], (p - 2) % p], [[0, 0, 1], (p - 4) % p]],
                [[[2, 0, 0], 1], [[1, 0, 0], (p - 1) % p]],
                [[[0, 2, 0], 1], [[0, 1, 0], (p - 1) % p]],
                [[[0, 0, 2], 1], [[0, 0, 1], (p - 1) % p]],
            ],
        },
        {
            "nombre": "raiz_doble_nilpotente_bn254",
            "descripcion": ("(x - 1)^2 = 0: dimension 0, dimension del "
                            "cociente 2 y multiplicidad 2"),
            "k": 1,
            "dimension_esperada": 0,
            "multiplicidad_esperada": 2,
            "generadores": [
                [[[2], 1], [[1], (p - 2) % p], [[0], 1]],
            ],
        },
        {
            "nombre": "bifurcacion_semisimple_bn254",
            "descripcion": ("out = x con x^2 - x = 0: dimension 0, dos "
                            "puntos racionales y multiplicidad 2"),
            "k": 2,
            "dimension_esperada": 0,
            "multiplicidad_esperada": 2,
            "generadores": [
                [[[1, 0], 1], [[0, 1], (p - 1) % p]],
                [[[0, 2], 1], [[0, 1], (p - 1) % p]],
            ],
        },
        {
            "nombre": "is_zero_blindado_bn254",
            "descripcion": ("IsZero blindado <in out, in inv + out - 1, "
                            "w - out>: dimension de Krull 1 y multiplicidad "
                            "afin de Hilbert-Samuel"),
            "k": 4,
            "dimension_esperada": 1,
            "multiplicidad_esperada": None,
            "generadores": [
                [[[1, 1, 0, 0], 1]],
                [[[1, 0, 1, 0], 1], [[0, 0, 0, 0], (p - 1) % p],
                 [[0, 1, 0, 0], 1]],
                [[[0, 0, 0, 1], 1], [[0, 1, 0, 0], (p - 1) % p]],
            ],
        },
        {
            "nombre": "num2bits3_vulnerable_bn254",
            "descripcion": ("Num2Bits(3) vulnerable con in = 0: "
                            "b0 + 2 b1 + 4 b2 = 0, dimension de Krull 2"),
            "k": 3,
            "dimension_esperada": 2,
            "multiplicidad_esperada": None,
            "generadores": [
                [[[1, 0, 0], 1], [[0, 1, 0], 2], [[0, 0, 1], 4]],
            ],
        },
        {
            "nombre": "mux1_aritmetico_bn254",
            "descripcion": ("Mux1 aritmetico completo: t = s b, "
                            "out = a + s (b - a), u = s y u^2 - u = 0; el "
                            "selector s queda booleano y a, b son libres, de "
                            "modo que la dimension de Krull es 2"),
            "k": 6,
            "dimension_esperada": 2,
            "multiplicidad_esperada": None,
            "generadores": [
                [[[0, 0, 0, 0, 1, 0], 1],
                 [[0, 1, 0, 1, 0, 0], (p - 1) % p]],
                [[[1, 0, 0, 0, 0, 0], 1],
                 [[0, 0, 1, 0, 0, 0], (p - 1) % p],
                 [[0, 1, 0, 1, 0, 0], (p - 1) % p],
                 [[0, 1, 1, 0, 0, 0], 1]],
                [[[0, 0, 0, 0, 0, 1], 1],
                 [[0, 1, 0, 0, 0, 0], (p - 1) % p]],
                [[[0, 0, 0, 0, 0, 2], 1],
                 [[0, 0, 0, 0, 0, 1], (p - 1) % p]],
            ],
        },
        {
            "nombre": "mux1_aritmetico_sin_booleano_bn254",
            "descripcion": ("Mux1 aritmetico sin la restriccion booleana "
                            "u^2 - u = 0: quedan libres a, b y el selector s, "
                            "de modo que la dimension de Krull es 3"),
            "k": 6,
            "dimension_esperada": 3,
            "multiplicidad_esperada": None,
            "generadores": [
                [[[0, 0, 0, 0, 1, 0], 1],
                 [[0, 1, 0, 1, 0, 0], (p - 1) % p]],
                [[[1, 0, 0, 0, 0, 0], 1],
                 [[0, 0, 1, 0, 0, 0], (p - 1) % p],
                 [[0, 1, 0, 1, 0, 0], (p - 1) % p],
                 [[0, 1, 1, 0, 0, 0], 1]],
                [[[0, 0, 0, 0, 0, 1], 1],
                 [[0, 1, 0, 0, 0, 0], (p - 1) % p]],
            ],
        },
    ]


def _suma_terminos(a, b, p):
    """Suma dos polinomios en formato ``[exponentes, coeficiente]``."""
    acumulado = {}
    for terminos in (a, b):
        for exponentes, coeficiente in terminos:
            clave = tuple(exponentes)
            acumulado[clave] = (acumulado.get(clave, 0) + coeficiente) % p
    return [[list(clave), coeficiente]
            for clave, coeficiente in sorted(acumulado.items())
            if coeficiente]


def radical_bn254():
    """Casos canonicos de H_ZK_19 sobre BN254.

    Incluye una interseccion de ideales monomiales, las dos descomposiciones
    ``I = (I : in^infinito) interseccion (I + <in^m>)`` del circuito IsZero
    y tres radicales de dimension cero: la raiz doble nilpotente (donde la
    multiplicidad cae de 2 a 1), la bifurcacion semisimple (2 a 2) y el
    Num2Bits(3) blindado (1 a 1).
    """
    p = P_BN254
    saturaciones = {caso["nombre"]: caso for caso in saturaciones_bn254()}
    hilbert = {caso["nombre"]: caso for caso in hilbert_bn254()}
    casos = [{
        "nombre": "interseccion_ideal_simple_bn254",
        "tipo": "interseccion",
        "descripcion": ("<x0> interseccion <x1> = <x0 x1> en "
                        "F_p[x0, x1] por eliminacion de bloques"),
        "k": 2,
        "generadores_I": [[[[1, 0], 1]]],
        "generadores_J": [[[[0, 1], 1]]],
        "base_esperada": [[[[1, 1], 1]]],
    }]
    for nombre in ("is_zero_vulnerable_saturacion_bn254",
                   "is_zero_blindado_saturacion_bn254"):
        origen = saturaciones[nombre]
        casos.append({
            "nombre": nombre.replace("_saturacion_", "_descomposicion_"),
            "tipo": "descomposicion",
            "descripcion": ("Descomposicion exacta de %s por la saturacion "
                            "y la fibra del saturante in" % nombre),
            "k": origen["k"],
            "generadores": origen["generadores"],
            "saturante": [[[1, 0, 0, 0], 1]],
        })
    for nombre, descripcion, objetivo in (
            ("raiz_doble_nilpotente_bn254",
             ("Radical de <(x - 1)^2>: la base pasa a <x - 1> y la "
              "multiplicidad cae de 2 a 1; x - 1 esta en el radical pero "
              "no en el ideal, con exponente minimo r = 2"),
             [[[1], 1], [[0], (p - 1) % p]]),
            ("bifurcacion_semisimple_bn254",
             ("Radical de <x0 - x1, x1^2 - x1>: el ideal ya es radical, "
              "la multiplicidad se conserva en 2"),
             None),
            ("num2bits3_blindado_bn254",
             ("Radical del Num2Bits(3) blindado: ideal radical de "
              "dimension cero y multiplicidad 1"),
             None)):
        origen = hilbert[nombre]
        casos.append({
            "nombre": nombre.replace("_bn254", "_radical_bn254"),
            "tipo": "radical",
            "descripcion": descripcion,
            "k": origen["k"],
            "generadores": origen["generadores"],
            "objetivo": objetivo,
            "multiplicidad_esperada": origen["multiplicidad_esperada"],
        })
    return casos


def sizigias_bn254():
    """Casos canonicos de H_ZK_20 sobre BN254.

    Se parte de los sistemas blindados de Num2Bits(3) y del Mux1 aritmetico
    y se anade el generador redundante ``f0 + f1``. La poda certificada
    elimina ese generador y conserva el ideal, la dimension de Krull, la
    funcion de Hilbert y la multiplicidad.
    """
    p = P_BN254
    hilbert = {caso["nombre"]: caso for caso in hilbert_bn254()}
    casos = []
    for origen_nombre, nombre, descripcion, multiplicidad in (
            ("num2bits3_blindado_bn254",
             "num2bits3_redundante_bn254",
             ("Num2Bits(3) blindado con el generador redundante f0 + f1: "
              "la poda lo elimina y conserva el cociente de dimension 1"),
             1),
            ("mux1_aritmetico_bn254",
             "mux1_redundante_bn254",
             ("Mux1 aritmetico con el generador redundante f0 + f1: la "
              "poda lo elimina y conserva la dimension 2 y la "
              "multiplicidad 2"),
             2)):
        origen = hilbert[origen_nombre]
        generadores = [list(terminos) for terminos in origen["generadores"]]
        extra = _suma_terminos(generadores[0], generadores[1], p)
        casos.append({
            "nombre": nombre,
            "descripcion": descripcion,
            "k": origen["k"],
            "generadores": generadores + [extra],
            "dimension_esperada": origen["dimension_esperada"],
            "multiplicidad_esperada": multiplicidad,
            "indice_redundante": len(generadores),
            "m_podado_esperado": len(generadores),
        })
    return casos



def primarias_bn254():
    """Casos canonicos de H_ZK_21 (descomposicion primaria por la salida).

    * ``bifurcacion_semisimple_bn254``: ``<out - x1, x1^2 - x1>`` tiene dos
      componentes reducidas ``<out, x1>`` y ``<out - 1, x1 - 1>``; la
      multiplicidad global ``2`` se reparte como ``1 + 1``.
    * ``raiz_doble_nilpotente_bn254``: ``<(x - 1)^2>`` es una unica
      componente no reducida con multiplicidad ``2``; la aditividad es
      ``2 = 2``.
    """
    p = P_BN254
    origen = {caso["nombre"]: caso for caso in hilbert_bn254()}
    return [
        {
            "nombre": "raiz_doble_nilpotente_bn254",
            "descripcion": ("<(x - 1)^2> con x = out: una sola componente "
                            "primaria no reducida, e(R/I) = 2 = 2"),
            "k": 1,
            "salida": 0,
            "generadores": origen["raiz_doble_nilpotente_bn254"][
                "generadores"],
            "multiplicidad_esperada": 2,
            "componentes_esperadas": 1,
            "suma_componentes_esperada": [2],
        },
        {
            "nombre": "bifurcacion_semisimple_bn254",
            "descripcion": ("out = x1 con x1^2 - x1 = 0: dos componentes "
                            "reducidas, e(R/I) = 2 = 1 + 1"),
            "k": 2,
            "salida": 0,
            "generadores": origen["bifurcacion_semisimple_bn254"][
                "generadores"],
            "multiplicidad_esperada": 2,
            "componentes_esperadas": 2,
            "suma_componentes_esperada": [1, 1],
        },
    ]


def resoluciones_bn254():
    """Casos de H_ZK_21 para la resolucion truncada con Syz_2."""
    return [
        {
            "nombre": "num2bits3_redundante_bn254",
            "descripcion": ("Num2Bits(3) con f0 + f1 redundante: 3 primeras "
                            "sizigias y Syz_2 con 4 relaciones brutas"),
            "k": 3,
            "salida_sizigias": "num2bits3_redundante_bn254",
            "primero_esperado": 3,
            "bruto_esperado": 4,
            "reducido_esperado": 4,
        },
        {
            "nombre": "mux1_redundante_bn254",
            "descripcion": ("Mux1 aritmetico con f0 + f1 redundante: 13 "
                            "primeras sizigias y Syz_2 con 37 relaciones "
                            "brutas que se reducen a 36"),
            "k": 5,
            "salida_sizigias": "mux1_redundante_bn254",
            "primero_esperado": 13,
            "bruto_esperado": 37,
            "reducido_esperado": 36,
        },
    ]


def poda_binaria_bn254():
    """Fixture de H_ZK_22: R1CS con 5 restricciones y una redundante."""
    p = P_BN254
    return {
        "nombre": "asignacion_lineal_redundante_bn254",
        "descripcion": ("circuito lineal con 5 restricciones donde "
                        "w1 + w2 - 5 = 0 es combinacion de w1 - 2 y "
                        "w2 - 3; la poda deja 4 restricciones, conserva el "
                        "testigo y el ideal de un unico punto (e = 1)"),
        "p": p,
        "m_antes": 5,
        "m_despues": 4,
        "multiplicidad_esperada": 1,
        "n_wires": 5,
        "testigo": [1, 2, 3, 4, 6],
        "restricciones": [
            {"A": [[1, 1], [0, (p - 2) % p]], "B": [[0, 1]], "C": []},
            {"A": [[2, 1], [0, (p - 3) % p]], "B": [[0, 1]], "C": []},
            {"A": [[1, 1]], "B": [[1, 1]], "C": [[3, 1]]},
            {"A": [[1, 1]], "B": [[2, 1]], "C": [[4, 1]]},
            {"A": [[1, 1], [2, 1], [0, (p - 5) % p]], "B": [[0, 1]], "C": []},
        ],
        "simbolos": [
            {"id": 0, "wire": 0, "componente": 0, "nombre": "one"},
            {"id": 1, "wire": 1, "componente": 0, "nombre": "out"},
            {"id": 2, "wire": 2, "componente": 0, "nombre": "in"},
            {"id": 3, "wire": 3, "componente": 0, "nombre": "sq"},
            {"id": 4, "wire": 4, "componente": 0, "nombre": "prod"},
        ],
    }


def koszul_bn254():
    """Fixtures de H_ZK_23a sobre BN254.

    ``num2bits3_podado_bn254`` es la sucesion de cuatro generadores del
    propio R1CS de ``Num2Bits(3)`` sin eliminar el cable de entrada
    (``x0``): ``x0 - x1 - 2 x2 - 4 x3`` y las tres restricciones booleanas.
    En ``F_p[x0, x1, x2, x3]`` el ideal tiene dimension 0 y codimension 4,
    de modo que la sucesion de cuatro generadores es regular y
    ``H_1(K_bullet(F)) = 0``.

    ``no_koszul_bn254`` es ``<x0 x1, x0 x2>``, cuyos generadores no forman
    sucesion regular: el ideal tiene dimension 2 y codimension 1, luego no
    es interseccion completa con esos dos generadores y ``H_1`` es no nulo.
    El testigo explicito es ``s = x2 e_1 - x1 e_2``.
    """
    p = P_BN254
    return [
        {
            "nombre": "num2bits3_podado_bn254",
            "descripcion": ("Num2Bits(3) con la entrada como cable x0: "
                            "x0 - x1 - 2 x2 - 4 x3 y las tres restricciones "
                            "booleanas; interseccion completa de codimension "
                            "4 con H_1 de Koszul nulo"),
            "k": 4,
            "dimension_esperada": 0,
            "num_generadores": 4,
            "num_koszul_esperado": 6,
            "dim_h1_esperada": 0,
            "interseccion_completa_esperada": True,
            "generadores": [
                [[[1, 0, 0, 0], 1], [[0, 1, 0, 0], (p - 1) % p],
                 [[0, 0, 1, 0], (p - 2) % p], [[0, 0, 0, 1], (p - 4) % p]],
                [[[0, 2, 0, 0], 1], [[0, 1, 0, 0], (p - 1) % p]],
                [[[0, 0, 2, 0], 1], [[0, 0, 1, 0], (p - 1) % p]],
                [[[0, 0, 0, 2], 1], [[0, 0, 0, 1], (p - 1) % p]],
            ],
        },
        {
            "nombre": "no_koszul_bn254",
            "descripcion": ("<x0 x1, x0 x2>: dos generadores que no forman "
                            "sucesion regular; dimension 2, codimension 1 y "
                            "H_1(K_bullet(F)) no nulo con testigo "
                            "s = x2 e_1 - x1 e_2"),
            "k": 3,
            "dimension_esperada": 2,
            "num_generadores": 2,
            "num_koszul_esperado": 1,
            "dim_h1_esperada": 1,
            "interseccion_completa_esperada": False,
            "generadores": [
                [[[1, 1, 0], 1]],
                [[[1, 0, 1], 1]],
            ],
        },
    ]


def fibras_noether_bn254():
    """Fixtures de H_ZK_23b: especializacion de una fibra de Noether.

    Cada entrada elige un conjunto ``U`` de ``d = dim R/I`` variables. En las
    familias planas (``num2bits3_vulnerable`` y ``mux1_aritmetico``) la
    multiplicidad de la fibra coincide con la global. Las otras tres entradas
    son fronteras no planas: el conjunto ``U`` es algebraicamente
    independiente pero la proyeccion no es finita o la multiplicidad cae.
    """
    return [
        {
            "nombre": "num2bits3_vulnerable_fibra_bn254",
            "origen": "num2bits3_vulnerable_bn254",
            "descripcion": ("Num2Bits(3) sin booleanos; U = (b0, b1), "
                            "u0 = (2, 2): fibra cero-dimensional con la "
                            "misma multiplicidad global"),
            "libres": [0, 1],
            "valores": [2, 2],
            "dimension_esperada": 2,
            "multiplicidad_global_esperada": 1,
            "multiplicidad_fibra_esperada": 1,
            "independiente_esperada": True,
            "finitud_esperada": True,
            "plana_esperada": True,
        },
        {
            "nombre": "mux1_aritmetico_fibra_bn254",
            "origen": "mux1_aritmetico_bn254",
            "descripcion": ("Mux1 aritmetico; U = (a, b), u0 = (2, 2): la "
                            "fibra conserva la multiplicidad e = 2 y la "
                            "proyeccion es finita"),
            "libres": [2, 3],
            "valores": [2, 2],
            "dimension_esperada": 2,
            "multiplicidad_global_esperada": 2,
            "multiplicidad_fibra_esperada": 2,
            "independiente_esperada": True,
            "finitud_esperada": True,
            "plana_esperada": True,
        },
        {
            "nombre": "is_zero_blindado_fibra_bn254",
            "origen": "is_zero_blindado_bn254",
            "descripcion": ("IsZero blindado; U = (inv), u0 = 2: frontera "
                            "no plana con multiplicidad global 3 y fibra 2"),
            "libres": [2],
            "valores": [2],
            "dimension_esperada": 1,
            "multiplicidad_global_esperada": 3,
            "multiplicidad_fibra_esperada": 2,
            "independiente_esperada": True,
            "finitud_esperada": False,
            "plana_esperada": False,
        },
        {
            "nombre": "mux1_aritmetico_sin_booleano_fibra_bn254",
            "origen": "mux1_aritmetico_sin_booleano_bn254",
            "descripcion": ("Mux1 sin restriccion booleana; U = (a, t, u), "
                            "u0 = (2, 2, 2): frontera no plana con "
                            "multiplicidad global 3 y fibra 1"),
            "libres": [2, 4, 5],
            "valores": [2, 2, 2],
            "dimension_esperada": 3,
            "multiplicidad_global_esperada": 3,
            "multiplicidad_fibra_esperada": 1,
            "independiente_esperada": True,
            "finitud_esperada": False,
            "plana_esperada": False,
        },
        {
            "nombre": "mux1_aritmetico_conjunto_maximal_fibra_bn254",
            "origen": "mux1_aritmetico_bn254",
            "descripcion": ("Mux1 aritmetico con el conjunto maximal libre "
                            "por defecto U = (a, t) de H_ZK_13: es "
                            "algebraicamente independiente pero la "
                            "proyeccion no es finita (frontera explicita)"),
            "libres": None,
            "valores": None,
            "dimension_esperada": 2,
            "multiplicidad_global_esperada": 2,
            "multiplicidad_fibra_esperada": 1,
            "independiente_esperada": True,
            "finitud_esperada": False,
            "plana_esperada": False,
        },
    ]


def discriminante_bn254():
    """Casos canonicos de H_ZK_25 sobre BN254.

    Cada caso elige un conjunto ``U`` de variables libres y publica el
    discriminante de Noether ``Delta_Noether(U)``. Se distingue entre puntos
    genericos (``Delta(u0) != 0``), donde la fibra es cero dimensional y
    plana, y puntos singulares (``Delta(u0) = 0``), donde la planitud se
    rompe. Cuando ``Delta = 1`` no hay lugar singular en ``F_p`` y se declara
    como frontera, sin inventar puntos.
    """
    p = P_BN254
    return [
        {
            "nombre": "is_zero_blindado_discriminante_bn254",
            "origen": "is_zero_blindado_bn254",
            "descripcion": (
                "IsZero blindado: U = [in] y Delta = in. En in = 0 la "
                "fibra tiene dimension 1 (inv libre); en in != 0 es cero "
                "dimensional y plana con multiplicidad 1"),
            "variables_libres": [0],
            "dimension_esperada": 1,
            "discriminante_esperado": [[[1, 0, 0, 0], 1]],
            "grado_esperado": 1,
            "cuadrado_libre_esperado": True,
            "num_factores_esperados": 1,
            "puntos_genericos": [
                {"valores": [1], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [2], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [3], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
            ],
            "puntos_singulares": [
                {"valores": [0], "dimension": 1, "multiplicidad": 1,
                 "ideal_unitario": False,
                 "tipo_fibra": "dim_positiva_singular"},
            ],
            "rechazos": [],
            "frontera": None,
        },
        {
            "nombre": "num2bits3_vulnerable_discriminante_bn254",
            "origen": "num2bits3_vulnerable_bn254",
            "descripcion": (
                "Num2Bits(3) vulnerable con U = [b0, b1] y Delta = 1: la "
                "fibra es plana en todo F_p^2 y no hay lugar singular "
                "racional"),
            "variables_libres": [0, 1],
            "dimension_esperada": 2,
            "discriminante_esperado": [[[0, 0, 0], 1]],
            "grado_esperado": 0,
            "cuadrado_libre_esperado": True,
            "num_factores_esperados": 0,
            "puntos_genericos": [
                {"valores": [0, 0], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [0, 1], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [1, 0], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [1, 1], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
            ],
            "puntos_singulares": [],
            "rechazos": [],
            "frontera": ("Delta = 1: no existe lugar singular en F_p; "
                         "la fibra es plana en los cuatro puntos de F_p^2"),
        },
        {
            "nombre": "mux1_aritmetico_discriminante_bn254",
            "origen": "mux1_aritmetico_bn254",
            "descripcion": (
                "Mux1 aritmetico con U = [a, b] y Delta = 1: la fibra es "
                "plana con multiplicidad 2 en todo F_p^2 (el selector "
                "booleano aporta dos testigos) y no hay lugar singular"),
            "variables_libres": [2, 3],
            "dimension_esperada": 2,
            "discriminante_esperado": [[[0, 0, 0, 0, 0, 0], 1]],
            "grado_esperado": 0,
            "cuadrado_libre_esperado": True,
            "num_factores_esperados": 0,
            "puntos_genericos": [
                {"valores": [0, 0], "dimension": 0, "multiplicidad": 2,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [0, 1], "dimension": 0, "multiplicidad": 2,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [1, 0], "dimension": 0, "multiplicidad": 2,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [1, 1], "dimension": 0, "multiplicidad": 2,
                 "tipo_fibra": "dim0_plana"},
            ],
            "puntos_singulares": [],
            "rechazos": [
                {"variables_libres": [1, 2, 3],
                 "motivo": "dimension_insuficiente"},
                {"variables_libres": [0, 4],
                 "motivo": "no_independiente"},
            ],
            "frontera": ("Delta = 1: no existe lugar singular en F_p; "
                         "la multiplicidad generica es e_gen = 2"),
        },
        {
            "nombre": "mux1_sin_booleano_discriminante_bn254",
            "origen": "mux1_aritmetico_sin_booleano_bn254",
            "descripcion": (
                "Mux1 sin la restriccion booleana con U = [a, t, u] y "
                "Delta = u: en u != 0 la fibra es plana con multiplicidad "
                "1; en u = 0 se rompe la planitud (dimension positiva o "
                "ideal unitario)"),
            "variables_libres": [2, 4, 5],
            "dimension_esperada": 3,
            "discriminante_esperado": [[[0, 0, 0, 0, 0, 1], 1]],
            "grado_esperado": 1,
            "cuadrado_libre_esperado": True,
            "num_factores_esperados": 1,
            "puntos_genericos": [
                {"valores": [1, 1, 1], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [0, 0, 1], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [2, 1, 1], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
            ],
            "puntos_singulares": [
                {"valores": [0, 0, 0], "dimension": 1, "multiplicidad": 1,
                 "ideal_unitario": False,
                 "tipo_fibra": "dim_positiva_singular"},
                {"valores": [1, 0, 0], "dimension": 1, "multiplicidad": 1,
                 "ideal_unitario": False,
                 "tipo_fibra": "dim_positiva_singular"},
                {"valores": [2, 0, 0], "dimension": 1, "multiplicidad": 1,
                 "ideal_unitario": False,
                 "tipo_fibra": "dim_positiva_singular"},
                {"valores": [0, 1, 0], "dimension": -1, "multiplicidad": 0,
                 "ideal_unitario": True,
                 "tipo_fibra": "vacia_unitaria"},
                {"valores": [0, 2, 0], "dimension": -1, "multiplicidad": 0,
                 "ideal_unitario": True,
                 "tipo_fibra": "vacia_unitaria"},
                {"valores": [1, 1, 0], "dimension": -1, "multiplicidad": 0,
                 "ideal_unitario": True,
                 "tipo_fibra": "vacia_unitaria"},
            ],
            "rechazos": [],
            "frontera": None,
        },
        {
            "nombre": "ramificacion_nilpotente_discriminante_bn254",
            "descripcion": (
                "Caso sintetico I = <x0^2, x0 x1> con U = [x1] y "
                "Delta = x1: en x1 != 0 la fibra es <x0> con "
                "multiplicidad 1; en x1 = 0 es <x0^2> y la multiplicidad "
                "salta a 2"),
            "k": 2,
            "generadores": [
                [[[2, 0], 1]],
                [[[1, 1], 1]],
            ],
            "variables_libres": [1],
            "dimension_esperada": 1,
            "discriminante_esperado": [[[0, 1], 1]],
            "grado_esperado": 1,
            "cuadrado_libre_esperado": True,
            "num_factores_esperados": 1,
            "puntos_genericos": [
                {"valores": [1], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
                {"valores": [2], "dimension": 0, "multiplicidad": 1,
                 "tipo_fibra": "dim0_plana"},
            ],
            "puntos_singulares": [
                {"valores": [0], "dimension": 0, "multiplicidad": 2,
                 "ideal_unitario": False,
                 "tipo_fibra": "dim0_singular"},
            ],
            "rechazos": [],
            "frontera": None,
        },
    ]


# ---------------------------------------------------------------------------
# Casos canonicos de v1.4.0: H_ZK_27 (suavidad de Zariski) y H_ZK_28
# (composicion de cadenas R1CS).
# ---------------------------------------------------------------------------

def jacobiana_bn254():
    """Fixtures medidos de H_ZK_27 sobre el primo real de BN254.

    * ``num2bits3_podado_bn254``: ideal cero-dimensional de 8 puntos
      racionales; en cada uno el jacobiano 4x4 es invertible, la dimension
      tangente es 0 y ``Sing(I) = <1>``.
    * ``is_zero_blindado_bn254``: ideal de dimension 1. Los dos puntos
      racionales medidos son lisos con ``dim T = 1``; en particular el
      punto ``(in,out,inv,w) = (0,1,0,1)`` es liso, no singular, y
      ``Sing(I) = <1>``. La no-planitud de la fibra ``in = 0`` detectada por
      ``Delta_Noether = in`` no es una singularidad de la variedad.
    * ``raiz_doble_nilpotente_bn254``: ``I = <(x-1)^2>`` tiene dimension 0
      pero en ``x = 1`` el jacobiano se anula: ``dim T = 1 > 0`` y
      ``Sing(I) = <x - 1>``. Es la frontera honesta entre no-planitud y
      singularidad.
    """
    p = P_BN254
    koszul = {caso["nombre"]: caso for caso in koszul_bn254()}
    hilbert = {caso["nombre"]: caso for caso in hilbert_bn254()}
    jacobson = {caso["nombre"]: caso for caso in ideales_jacobson_bn254()}

    num2bits = koszul["num2bits3_podado_bn254"]
    testigos_num2bits = []
    for b0 in (0, 1):
        for b1 in (0, 1):
            for b2 in (0, 1):
                testigos_num2bits.append(
                    [b0 + 2 * b1 + 4 * b2, b0, b1, b2])

    is_zero = hilbert["is_zero_blindado_bn254"]
    inverso_7 = pow(7, p - 2, p)
    raiz = jacobson["raiz_doble_nilpotente_bn254"]

    return [
        {
            "nombre": "num2bits3_podado_suavidad_bn254",
            "descripcion": (
                "Num2Bits(3) con la entrada como cable: los 8 puntos "
                "booleanos son lisos con dim T = 0 y Sing(I) = <1>"),
            "k": num2bits["k"],
            "generadores": num2bits["generadores"],
            "testigos": testigos_num2bits,
            "dimension_esperada": 0,
            "codimension_esperada": 4,
            "clasificaciones_esperadas": ["liso"] * 8,
            "dimensiones_tangentes_esperadas": [0] * 8,
            "sing_unitario_esperado": True,
        },
        {
            "nombre": "is_zero_blindado_suavidad_bn254",
            "descripcion": (
                "IsZero blindado <in out, in inv + out - 1, w - out>: "
                "dimension 1, dos puntos racionales lisos y Sing(I) = <1>"),
            "k": is_zero["k"],
            "generadores": is_zero["generadores"],
            "testigos": [
                [7, 0, inverso_7, 0],
                [0, 1, 0, 1],
            ],
            "dimension_esperada": 1,
            "codimension_esperada": 3,
            "clasificaciones_esperadas": ["liso", "liso"],
            "dimensiones_tangentes_esperadas": [1, 1],
            "sing_unitario_esperado": True,
            "correccion": (
                "El punto (in,out,inv,w) = (0,1,0,1) es liso: el rango "
                "jacobiano es 3 y dim T = 4 - 3 = 1 = dim R/I. El "
                "discriminante de Noether Delta(in) = in mide no-planitud "
                "de la fibra, no una singularidad de la variedad."),
        },
        {
            "nombre": "raiz_doble_nilpotente_suavidad_bn254",
            "descripcion": (
                "(x - 1)^2 = 0: dimension 0 pero el jacobiano se anula en "
                "x = 1, luego dim T = 1 y Sing(I) = <x - 1>"),
            "k": raiz["k"],
            "generadores": raiz["generadores"],
            "testigos": [[1]],
            "dimension_esperada": 0,
            "codimension_esperada": 1,
            "clasificaciones_esperadas": ["singular"],
            "dimensiones_tangentes_esperadas": [1],
            "sing_unitario_esperado": False,
            "sing_dimension_esperada": 0,
            "sing_base_esperada": [
                [[[0], (p - 1) % p], [[1], 1]],
            ],
        },
    ]


def cadenas_r1cs_bn254():
    """Recetas de H_ZK_28: cadenas homogeneas de tres modulos IsZero.

    ``blindar_r1cs`` indica que el modulo se obtiene aplicando
    ``blindar_is_zero_r1cs`` a un IsZero vulnerable (anade el cable
    ``inv``). Las cadenas miden la propagacion del blindaje: cualquier
    eslabon vulnerable hace forjable la cadena completa y solo la cadena
    con los tres eslabones blindados es ``seguro_unico``.
    """
    enlaces = [[[1, "out"], [2, "in"]],
               [[2, "out"], [3, "in"]]]
    comunes = {
        "n_modulos": 3,
        "enlaces": enlaces,
        "salida": [3, "out"],
        "publicas": [[1, "in"]],
    }
    return [
        {
            "nombre": "cadena3_is_zero_vulnerable_bn254",
            "descripcion": (
                "Tres IsZero vulnerables encadenados: la salida final "
                "admite dos valores y se forja un .wtns completo"),
            "modulos": [
                {"blindar_r1cs": False, "entrada": 0},
                {"blindar_r1cs": False, "entrada": 1},
                {"blindar_r1cs": False, "entrada": 0},
            ],
            "clasificacion_esperada": "vulnerable_forjable",
            "valores_esperados": [0, 1],
            "forjas_esperadas": 1,
            "n_wires_esperado": 5,
            **comunes
        },
        {
            "nombre": "cadena3_is_zero_blindada_bn254",
            "descripcion": (
                "Tres IsZero blindados con blindar_is_zero_r1cs: la "
                "cadena queda sellada, con una sola salida y cero forjas"),
            "modulos": [
                {"blindar_r1cs": True, "entrada": 0},
                {"blindar_r1cs": True, "entrada": 1},
                {"blindar_r1cs": True, "entrada": 0},
            ],
            "clasificacion_esperada": "seguro_unico",
            "valores_esperados": [1],
            "forjas_esperadas": 0,
            "n_wires_esperado": 8,
            **comunes
        },
        {
            "nombre": "cadena3_is_zero_primer_eslabon_vulnerable_bn254",
            "descripcion": (
                "Solo el primer eslabon es vulnerable: la ambiguedad de "
                "out_1 se propaga por los dos escudos y la salida final "
                "vuelve a admitir dos valores"),
            "modulos": [
                {"blindar_r1cs": False, "entrada": 0},
                {"blindar_r1cs": True, "entrada": 1},
                {"blindar_r1cs": True, "entrada": 0},
            ],
            "clasificacion_esperada": "vulnerable_forjable",
            "valores_esperados": [0, 1],
            "forjas_esperadas": 1,
            "n_wires_esperado": 7,
            **comunes
        },
        {
            "nombre": "cadena3_is_zero_eslabon_central_vulnerable_bn254",
            "descripcion": (
                "Solo el eslabon central es vulnerable: con in_1 = 7 el "
                "primer escudo fija out_1 = 0 y la ambiguedad de out_2 "
                "atraviesa el tercer escudo"),
            "modulos": [
                {"blindar_r1cs": True, "entrada": 7},
                {"blindar_r1cs": False, "entrada": 0, "salida": 0},
                {"blindar_r1cs": True, "entrada": 0},
            ],
            "clasificacion_esperada": "vulnerable_forjable",
            "valores_esperados": [0, 1],
            "forjas_esperadas": 1,
            "n_wires_esperado": 7,
            **comunes
        },
        {
            "nombre": "cadena3_is_zero_ultimo_eslabon_vulnerable_bn254",
            "descripcion": (
                "Solo el ultimo eslabon es vulnerable: la salida de la "
                "cadena es exactamente la salida ambigua de ese gadget"),
            "modulos": [
                {"blindar_r1cs": True, "entrada": 0},
                {"blindar_r1cs": True, "entrada": 1},
                {"blindar_r1cs": False, "entrada": 0},
            ],
            "clasificacion_esperada": "vulnerable_forjable",
            "valores_esperados": [0, 1],
            "forjas_esperadas": 1,
            "n_wires_esperado": 7,
            **comunes
        },
        {
            "nombre": "cadena3_is_zero_frontera_inconsistente_bn254",
            "descripcion": (
                "El primer modulo declara out_1 = 0 y el segundo declara "
                "in_2 = 1: los .wtns no coinciden en la frontera y la "
                "composicion se rechaza"),
            "modulos": [
                {"blindar_r1cs": False, "entrada": 0, "salida": 0},
                {"blindar_r1cs": False, "entrada": 1},
                {"blindar_r1cs": False, "entrada": 0},
            ],
            "rechazo_esperado": True,
            **comunes
        },
    ]


# ---------------------------------------------------------------------------
# Casos canonicos de v1.5.0: H_ZK_29 (cono tangente y ramificacion) y
# H_ZK_30 (composicion de un DAG R1CS con abanico y corte minimo).
# ---------------------------------------------------------------------------

def cono_tangente_bn254():
    """Fixtures medidos de H_ZK_29 sobre el primo real de BN254.

    * ``num2bits3_podado_cono_bn254``: ocho puntos booleanos lisos; el cono
      tangente es el origen, ``e(R/I) = 1`` y la proyeccion a ``Spec F_p``
      es etale.
    * ``raiz_doble_cono_bn254``: ``(x - 1)^2`` en ``x = 1``. El cono es
      ``<h^2>``, cero-dimensional y de multiplicidad 2: un engrosamiento
      nilpotente con una sola rama.
    * ``cruce_nodal_cono_bn254``: ``<xy>`` en el origen. El cono tiene
      dimension 1, multiplicidad 2 y dos ramas; la proyeccion a ``x`` es
      verticalmente ramificada.
    * ``is_zero_blindado_cono_bn254``: dos puntos lisos. En ``in = 7`` la
      proyeccion a ``in`` es etale; en ``in = 0`` aparece una direccion
      tangente vertical ``d/d inv`` y la proyeccion deja de ser etale.
    """
    p = P_BN254
    koszul = {caso["nombre"]: caso for caso in koszul_bn254()}
    hilbert = {caso["nombre"]: caso for caso in hilbert_bn254()}
    jacobson = {caso["nombre"]: caso for caso in ideales_jacobson_bn254()}

    num2bits = koszul["num2bits3_podado_bn254"]
    testigos_num2bits = []
    for b0 in (0, 1):
        for b1 in (0, 1):
            for b2 in (0, 1):
                testigos_num2bits.append(
                    [b0 + 2 * b1 + 4 * b2, b0, b1, b2])

    is_zero = hilbert["is_zero_blindado_bn254"]
    inverso_7 = pow(7, p - 2, p)
    raiz = jacobson["raiz_doble_nilpotente_bn254"]

    return [
        {
            "nombre": "num2bits3_podado_cono_bn254",
            "descripcion": (
                "Num2Bits(3) con la entrada como cable: los 8 puntos "
                "booleanos tienen cono <h> de multiplicidad 1, una rama y "
                "proyeccion etale"),
            "k": num2bits["k"],
            "generadores": num2bits["generadores"],
            "variables_base": [],
            "testigos": testigos_num2bits,
            "clasificaciones_esperadas": ["liso_reducido"] * 8,
            "dimensiones_cono_esperadas": [0] * 8,
            "multiplicidades_esperadas": [1] * 8,
            "ramas_esperadas": [1] * 8,
            "etale_esperado": [True] * 8,
            "rango_diferencial_esperado": [0] * 8,
            "nucleo_diferencial_esperado": [0] * 8,
        },
        {
            "nombre": "raiz_doble_cono_bn254",
            "descripcion": (
                "(x - 1)^2 = 0 en x = 1: cono <h^2> cero-dimensional de "
                "multiplicidad 2; una rama y engrosamiento nilpotente"),
            "k": raiz["k"],
            "generadores": raiz["generadores"],
            "variables_base": [],
            "testigos": [[1]],
            "clasificaciones_esperadas": ["engrosamiento_nilpotente"],
            "dimensiones_cono_esperadas": [0],
            "multiplicidades_esperadas": [2],
            "ramas_esperadas": [1],
            "etale_esperado": [False],
            "rango_diferencial_esperado": [0],
            "nucleo_diferencial_esperado": [1],
        },
        {
            "nombre": "cruce_nodal_cono_bn254",
            "descripcion": (
                "<xy> en el origen: cono de dimension 1 y multiplicidad 2 "
                "con dos ramas; dim T = 2 y la proyeccion a x es "
                "verticalmente ramificada"),
            "k": 2,
            "generadores": [[[[1, 1], 1]]],
            "variables_base": [0],
            "testigos": [[0, 0]],
            "clasificaciones_esperadas": ["singular_ramas"],
            "dimensiones_cono_esperadas": [1],
            "multiplicidades_esperadas": [2],
            "ramas_esperadas": [2],
            "etale_esperado": [False],
            "rango_diferencial_esperado": [1],
            "nucleo_diferencial_esperado": [1],
            "ramificado_vertical_esperado": [True],
        },
        {
            "nombre": "is_zero_blindado_cono_bn254",
            "descripcion": (
                "IsZero blindado <in out, in inv + out - 1, w - out>: dos "
                "puntos lisos; en in = 7 la proyeccion a in es etale y en "
                "in = 0 hay una direccion vertical d/d inv"),
            "k": is_zero["k"],
            "generadores": is_zero["generadores"],
            "variables_base": [0],
            "testigos": [
                [7, 0, inverso_7, 0],
                [0, 1, 0, 1],
            ],
            "clasificaciones_esperadas": ["liso_reducido", "liso_reducido"],
            "dimensiones_cono_esperadas": [1, 1],
            "multiplicidades_esperadas": [1, 1],
            "ramas_esperadas": [1, 1],
            "etale_esperado": [True, False],
            "rango_diferencial_esperado": [1, 0],
            "nucleo_diferencial_esperado": [0, 1],
            "ramificado_vertical_esperado": [False, True],
        },
    ]


def dag_r1cs_bn254():
    """Recetas de H_ZK_30: un diamante con abanico y corte minimo.

    ``M0`` es el paso lineal ``out = in``; ``M1`` es un IsZero vulnerable;
    ``M2`` calcula ``out = 1 - IsZero(in - 7)`` (un IsZero desplazado); y
    ``M3`` recombina ``out = a b``. El cable de ``M0`` alimenta a ``M1`` y
    ``M2`` (abanico) y ambos alimentan a ``M3``.

    * Con ``in = 0``: ``M1`` es vulnerable (``out in {0,1}``), ``M2`` queda
      fijado a ``1`` y la salida del diamante hereda la ambiguedad. El
      corte minimo es ``{M1}``.
    * Con ``in = 7``: ``M1`` queda fijado a ``0`` y aunque ``M2`` sea
      vulnerable, ``a b = 0`` para todo ``b``: el diamante ya es seguro y
      ``M2`` queda enmascarado por el contexto.
    """
    enlaces = [[[1, "out"], [2, "in"]],
               [[1, "out"], [3, "in"]],
               [[2, "out"], [4, "a"]],
               [[3, "out"], [4, "b"]]]
    comunes = {
        "n_modulos": 4,
        "enlaces": enlaces,
        "salida": [4, "out"],
        "publicas": [[1, "in"]],
    }
    return [
        {
            "nombre": "dag_diamante_cero_vulnerable_bn254",
            "descripcion": (
                "Diamante con in = 0: M1 vulnerable, M2 fijado a 1 y la "
                "salida admite 0 y 1; el corte minimo es {M1}"),
            "modulos": [
                {"tipo": "paso", "valor": 0},
                {"tipo": "is_zero", "valor": 0, "salida": 0},
                {"tipo": "distinto_de_siete", "valor": 0, "auxiliar": 0},
                {"tipo": "and", "a": 0, "b": 1},
            ],
            "clasificacion_esperada": "vulnerable_forjable",
            "valores_esperados": [0, 1],
            "forjas_esperadas": 1,
            "n_wires_esperado": 7,
            "orden_topologico_esperado": [1, 2, 3, 4],
            "culpables_esperados": [2],
            "corte_esperado": [2],
            "enmascarados_esperados": [],
            "estado_esperado": "sellado",
            **comunes
        },
        {
            "nombre": "dag_diamante_siete_seguro_bn254",
            "descripcion": (
                "Diamante con in = 7: M1 fijado a 0, M2 vulnerable pero "
                "aniquilado por a b = 0; la salida es unica y M2 queda "
                "enmascarado"),
            "modulos": [
                {"tipo": "paso", "valor": 7},
                {"tipo": "is_zero", "valor": 7, "salida": 0},
                {"tipo": "distinto_de_siete", "valor": 7, "auxiliar": 0},
                {"tipo": "and", "a": 0, "b": 1},
            ],
            "clasificacion_esperada": "seguro_unico",
            "valores_esperados": [0],
            "forjas_esperadas": 0,
            "n_wires_esperado": 7,
            "orden_topologico_esperado": [1, 2, 3, 4],
            "culpables_esperados": [3],
            "corte_esperado": [],
            "enmascarados_esperados": [3],
            "estado_esperado": "seguro_sin_corte",
            **comunes
        },
    ]


# ---------------------------------------------------------------------------
# Casos canonicos de v1.6.0: H_ZK_31 (Tellegen-Joule, simetria trifasica y
# colapso de tension) y H_ZK_32 (micro-red de energia en R1CS binario).
# ---------------------------------------------------------------------------

def energia_red_bn254():
    """Fixtures medidos de H_ZK_31 sobre el primo real de BN254.

    La red de tres nudos en anillo ``1-2-3`` usa ``R = (1, 1, 1)`` e
    inyecciones ``J = (3, -1, -2)``. La rama sellada anade ``P = sum R I^2``
    y tiene solucion unica; la rama sin disipacion deja ``P`` libre y admite
    energia fantasma. El colapso de tension se mide en la fibra
    ``V^2 - V_src V + R P``: discriminante no nulo (dos raices simples,
    proyeccion etale) frente a discriminante nulo (raiz doble, multiplicidad
    de Samuel 2 y ramificacion vertical).
    """
    return {
        "resistencias": [1, 1, 1],
        "inyecciones": [3, -1, -2],
        "conservacion": [
            {
                "nombre": "red_energia_tellegen_sellada_bn254",
                "descripcion": ("red con Joule sellado: potencia unica y "
                                "Tellegen identico"),
                "dimension_krull_esperada": 0,
                "multiplicidad_esperada": 1,
                "energia_determinada": True,
                "tellegen_identico": True,
            },
            {
                "nombre": "red_energia_sin_disipacion_bn254",
                "descripcion": ("red sin Joule: P libre, dimension de Krull "
                                "1 y energia fantasma"),
                "dimension_krull_esperada": 1,
                "multiplicidad_esperada": None,
                "energia_determinada": False,
                "tellegen_identico": True,
            },
        ],
        "trifasico": {
            "nombre": "red_trifasica_z3_bn254",
            "descripcion": ("corrientes (a, omega a, omega^2 a) con "
                            "1 + omega + omega^2 = 0 y simetria Z/3Z"),
            "simetria_z3_esperada": True,
            "suma_corrientes_esperada": 0,
            "suma_cuadrados_esperada": 0,
        },
        "colapso": [
            {
                "nombre": "colapso_tension_normal_bn254",
                "descripcion": ("discriminante 1, raices 2 y 3, proyeccion "
                                "etale y multiplicidad 1"),
                "v_src": 5,
                "P": 6,
                "R": 1,
                "discriminante_esperado": 1,
                "raices_esperadas": [2, 3],
                "multiplicidades_esperadas": [1, 1],
                "etale_esperado": [True, True],
                "regimen_esperado": "normal",
            },
            {
                "nombre": "colapso_tension_critico_bn254",
                "descripcion": ("discriminante 0, raiz doble 2, "
                                "multiplicidad 2, nucleo diferencial 1 y "
                                "ramificacion vertical"),
                "v_src": 4,
                "P": 4,
                "R": 1,
                "discriminante_esperado": 0,
                "raices_esperadas": [2],
                "multiplicidades_esperadas": [2],
                "etale_esperado": [False],
                "regimen_esperado": "colapso_critico",
            },
        ],
    }


def energia_r1cs_bn254():
    """Fixtures de H_ZK_32: micro-red R1CS sellada y vulnerable.

    Ambas variantes comparten el testigo fisico
    ``[1, 6, 5, 2, 3, 9, 9, 6]`` (``one, P_load, V_src, V, I, I_sq,
    P_loss, P_true``). La variante blindada anade ``P_load = P_true`` y
    ``V_src I = P_load + P_loss``: la potencia es unica. La variante sin
    ecuacion de fuente solo impone ``P_load (P_load - P_true) = 0`` y admite
    la forja ``P_load = 0`` con balance de fuente ``6``.
    """
    return [
        {
            "nombre": "microred_energia_sellada_bn254",
            "descripcion": ("micro-red con ecuacion de fuente: potencia "
                            "unica y conservacion forzada"),
            "blindada": True,
            "testigo": [1, 6, 5, 2, 3, 9, 9, 6],
            "clasificacion_esperada": "seguro_unico",
            "rc_esperado": 0,
            "valores_salida_esperados": [6],
            "forjas_esperadas": 0,
        },
        {
            "nombre": "microred_energia_vulnerable_bn254",
            "descripcion": ("micro-red sin ecuacion de fuente: P_load "
                            "forjable a 0 con balance fantasma 6"),
            "blindada": False,
            "testigo": [1, 6, 5, 2, 3, 9, 9, 6],
            "clasificacion_esperada": "vulnerable_forjable",
            "rc_esperado": 2,
            "valores_salida_esperados": [0, 6],
            "forjas_esperadas": 1,
        },
    ]


# ---------------------------------------------------------------------------
# Casos canonicos de v1.7.0: H_ZK_33 (Thomson, mallas y silla-nodo) y
# H_ZK_34 (flujo de malla Thomson en R1CS binario).
# ---------------------------------------------------------------------------

def thomson_malla_bn254():
    """Fixtures medidos de H_ZK_33 sobre el primo real de BN254.

    La malla de cuatro nudos usa ``R = (1, 2, 3, 4, 5)`` e inyecciones
    ``J = (6, -2, -1, -3)``. La solucion fisica es
    ``I = (3, 1, 1, -2, 1)`` con ``P = 35`` y tensiones
    ``V = (0, -3, -5, -8)``. El reparto minimiza Joule y satisface KVL
    (Thomson identico a KKT). Sin las ecuaciones de ciclo, los dos ciclos
    ``(0,1,2,3)`` y ``(4,2,3)`` admiten corrientes circulantes que suben la
    potencia a 45 y 47. La curva ``(P, Q)`` reproduce el regimen regular
    (dos raices simples) y la bifurcacion silla-nodo (raiz doble,
    multiplicidad de Samuel 2 y ramificacion vertical).
    """
    return {
        "resistencias": [1, 2, 3, 4, 5],
        "inyecciones": [6, -2, -1, -3],
        "corrientes": [3, 1, 1, -2, 1],
        "tensiones": [0, -3, -5, -8],
        "potencia_minima": 35,
        "conservacion": [
            {
                "nombre": "malla_thomson_sellada_bn254",
                "dimension_krull_esperada": 0,
                "multiplicidad_esperada": 1,
                "numero_circulantes_esperado": 0,
            },
            {
                "nombre": "malla_thomson_sin_kvl_bn254",
                "dimension_krull_esperada": 2,
                "multiplicidad_esperada": 2,
                "numero_circulantes_esperado": 2,
            },
        ],
        "circulantes": [
            {
                "ciclo": [0, 1, 2, 3],
                "delta": [1, 1, 1, 1, 0],
                "potencia_fantasma": 45,
                "disipacion_extra": 10,
            },
            {
                "ciclo": [4, 2, 3],
                "delta": [0, 0, 1, 1, 1],
                "potencia_fantasma": 47,
                "disipacion_extra": 12,
            },
        ],
        "silla_nodo": [
            {
                "nombre": "silla_nodo_regular_bn254",
                "regimen_esperado": "regular",
                "discriminante_esperado": 225,
                "raices_esperadas": [1, 16],
                "multiplicidades_esperadas": [1, 1],
                "etale_esperado": [True, True],
            },
            {
                "nombre": "silla_nodo_reactivo_regular_bn254",
                "regimen_esperado": "regular",
                "raices_esperadas": [
                    14520659455743933151036798462006464613531189538466739841988689041051470434786,
                    7367583416095342071209607283250810475017174861949294501709515145524338060834,
                ],
                "multiplicidades_esperadas": [1, 1],
                "etale_esperado": [True, True],
            },
            {
                "nombre": "silla_nodo_critico_bn254",
                "regimen_esperado": "silla_nodo",
                "discriminante_esperado": 0,
                "raices_esperadas": [9],
                "multiplicidades_esperadas": [2],
                "etale_esperado": [False],
            },
            {
                "nombre": "silla_nodo_reactivo_critico_bn254",
                "regimen_esperado": "silla_nodo",
                "discriminante_esperado": 0,
                "raices_esperadas": [10],
                "multiplicidades_esperadas": [2],
                "etale_esperado": [False],
            },
        ],
    }


def flujo_malla_r1cs_bn254():
    """Fixtures de H_ZK_34: flujo de malla R1CS sellado y vulnerable.

    Ambas variantes comparten el testigo fisico
    ``[1, 35, 3, 1, 1, -2, 1, 9, 1, 1, 4, 1]`` (``one, P, I_0..I_4,
    S_0..S_4``). La variante blindada anade las dos ecuaciones de ciclo
    (KVL) y fija la potencia; la variante sin KVL admite la corriente
    circulante ``delta = (1, 1, 1, 1, 0)`` que respeta KCL pero disipa 10
    unidades mas: ``P = 45`` con corrientes ``(4, 2, 2, -1, 1)``.
    """
    return [
        {
            "nombre": "malla_thomson_sellada_bn254",
            "descripcion": ("malla Thomson con KVL sellada: flujo unico y "
                            "KCL/Joule/KVL satisfechos"),
            "blindada": True,
            "testigo": [1, 35, 3, 1, 1, P_BN254 - 2, 1,
                        9, 1, 1, 4, 1],
            "clasificacion_esperada": "seguro_unico",
            "rc_esperado": 0,
            "n_constraints_esperado": 12,
            "forjas_esperadas": 0,
        },
        {
            "nombre": "malla_thomson_sin_kvl_bn254",
            "descripcion": ("malla Thomson sin KVL: corriente circulante "
                            "forjable con potencia 45"),
            "blindada": False,
            "testigo": [1, 35, 3, 1, 1, P_BN254 - 2, 1,
                        9, 1, 1, 4, 1],
            "testigo_forjado": [1, 45, 4, 2, 2, P_BN254 - 1, 1,
                                16, 4, 4, 1, 1],
            "corriente_circulante": [1, 1, 1, 1, 0],
            "potencia_forjada": 45,
            "disipacion_extra": 10,
            "clasificacion_esperada": "vulnerable_forjable",
            "rc_esperado": 2,
            "n_constraints_esperado": 10,
            "forjas_esperadas": 1,
        },
    ]


def condensacion_estrella_triangulo_bn254():
    """Fixtures de H_ZK_36: condensacion delta-estrella sellada y forjable.

    El testigo fisico es ``[1, 106, 1/3, 1/6, 1/9, 1/18, 1/54, 1/27, 3]``
    en ``F_p`` (``one, P, g_ab, g_bc, g_ca, D_ab, D_bc, D_ca, inv_ab``),
    con estrella equivalente ``g_a = 2/3, g_b = 1, g_c = 1/3``. La variante
    sellada anade las tres ecuaciones de Kennelly y fija ``P = 106``. Sin
    ellas, el triangulo ``(1/2, 1/2, 1/2)`` satisface el mismo R1CS con
    ``P = 331``: la diferencia de disipacion es 225.
    """
    from .aritmetica import inv_mod

    def entero(numerador, denominador):
        return numerador * inv_mod(denominador, P_BN254) % P_BN254

    testigo = [
        1, 106,
        entero(1, 3), entero(1, 6), entero(1, 9),
        entero(1, 18), entero(1, 54), entero(1, 27),
        entero(3, 1),
    ]
    forjado = [
        1, 331,
        entero(1, 2), entero(1, 2), entero(1, 2),
        entero(1, 4), entero(1, 4), entero(1, 4),
        entero(2, 1),
    ]
    return [
        {
            "nombre": "estrella_triangulo_sellada_bn254",
            "descripcion": ("condensacion delta-estrella con Kennelly "
                            "sellada: potencia unica 106"),
            "blindada": True,
            "testigo": testigo,
            "clasificacion_esperada": "seguro_unico",
            "rc_esperado": 0,
            "n_constraints_esperado": 8,
            "dimension_krull_esperada": 0,
            "multiplicidad_esperada": 1,
            "forjas_esperadas": 0,
        },
        {
            "nombre": "estrella_triangulo_suma_forjable_bn254",
            "descripcion": ("condensacion sin Kennelly: triangulo "
                            "(1/2,1/2,1/2) forjable con potencia 331"),
            "blindada": False,
            "testigo": testigo,
            "testigo_forjado": forjado,
            "potencia_forjada": 331,
            "diferencia_potencia": 225,
            "clasificacion_esperada": "vulnerable_forjable",
            "rc_esperado": 2,
            "n_constraints_esperado": 5,
            "dimension_krull_esperada": 3,
            "multiplicidad_esperada": 7,
            "forjas_esperadas": 1,
        },
    ]


def simanzik_whitney_r1cs_bn254():
    """Fixtures de H_ZK_38: red K4 de Schur sellada y resonante.

    Cables: ``one, det, V0..V3, g01..g23, I01..I23, sq23, invd`` (20).
    El testigo fisico usa ``g = 1`` y ``V = (0, 1, 1/2, 1/2)``: ``det = 8``,
    ``sq23 = 1``, ``invd = 1/8`` y potencia disipada 2. La variante sellada
    anade ``det * invd = 1`` (Bezout), de modo que ``L_II`` nunca es
    singular. Sin esa restriccion, la familia ``V2 = 1 + t, V3 = t`` con
    ``g = (1, -1, 1, 1, -1, 1)`` tiene ``det = 0`` y corrientes fantasma
    invisibles en los puertos.
    """
    from .aritmetica import inv_mod

    def entero(numerador, denominador):
        return numerador * inv_mod(denominador, P_BN254) % P_BN254

    mitad = entero(1, 2)
    testigo = [
        1, 8,
        0, 1, mitad, mitad,
        1, 1, 1, 1, 1, 1,
        P_BN254 - 1, P_BN254 - mitad, P_BN254 - mitad, mitad, mitad, 0,
        1, entero(1, 8),
    ]
    resonante = [
        1, 0,
        0, 1, 2, 1,
        1, P_BN254 - 1, 1, 1, P_BN254 - 1, 1,
        P_BN254 - 1, 2, P_BN254 - 1, P_BN254 - 1, 0, 1,
        1, 1,
    ]
    alterno = [
        1, 0,
        0, 1, 1, 0,
        1, P_BN254 - 1, 1, 1, P_BN254 - 1, 1,
        P_BN254 - 1, 1, 0, 0, P_BN254 - 1, 1,
        1, 1,
    ]
    return [
        {
            "nombre": "simanzik_whitney_sellada_bn254",
            "descripcion": ("dualidad plana de K4 con certificado de Bezout "
                            "sobre L_II: Schur no singular y fibra etale"),
            "blindada": True,
            "testigo": testigo,
            "clasificacion_esperada": "schur_no_singular",
            "rc_esperado": 0,
            "n_constraints_esperado": 13,
            "det_esperado": 8,
            "nulidad_esperada": 0,
            "kernel_esperado": None,
            "potencia_esperada": 2,
            "resonancias_esperadas": 0,
        },
        {
            "nombre": "simanzik_whitney_resonante_bn254",
            "descripcion": ("dualidad plana de K4 sin Bezout: L_II resonante "
                            "con corrientes fantasma invisibles en los "
                            "puertos"),
            "blindada": False,
            "testigo": testigo,
            "testigo_resonante": resonante,
            "testigo_alterno": alterno,
            "clasificacion_esperada": "vulnerable_resonancia_schur",
            "rc_esperado": 2,
            "n_constraints_esperado": 12,
            "det_esperado": 8,
            "nulidad_esperada": 0,
            "kernel_esperado": [1, 1],
            "potencia_esperada": 2,
            "resonancias_esperadas": 2,
        },
    ]


def tutte_coloracion_r1cs_bn254():
    """Fixtures de H_ZK_42: coloracion de K4 sellada y monocromatica.

    Cables sellados: ``one, c0..c3, d01..d23`` (11). La coloracion propia
    ``(0, 1, 2, 3)`` con ``d_uv = (c_u - c_v)^{-1}`` satisface las seis
    restricciones de Bezout. Sin los inversos, la coloracion ``(1, 1, 1, 1)``
    satisface la unica restriccion trivial y colapsa las seis aristas.
    """
    from .aritmetica import inv_mod

    colores = [0, 1, 2, 3]
    aristas = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    deltas = [inv_mod((colores[u] - colores[v]) % P_BN254, P_BN254)
              for u, v in aristas]
    testigo = [1] + colores + deltas
    testigo_forjado = [1, 1, 1, 1, 1]
    testigo_forjable = [1] + colores
    return [
        {
            "nombre": "tutte_coloracion_sellada_bn254",
            "descripcion": ("coloracion propia de K4 con certificado de "
                            "Bezout por arista"),
            "blindada": True,
            "testigo": testigo,
            "colores_esperados": colores,
            "clasificacion_esperada": "coloracion_propia_valida",
            "rc_esperado": 0,
            "n_wires_esperado": 11,
            "n_constraints_esperado": 6,
            "monocromaticas_esperadas": 0,
            "forjas_esperadas": 0,
        },
        {
            "nombre": "tutte_coloracion_forjable_bn254",
            "descripcion": ("coloracion de K4 sin inversos: el testigo "
                            "monocromatico (1,1,1,1) pasa el .r1cs"),
            "blindada": False,
            "testigo": testigo_forjable,
            "testigo_forjado": testigo_forjado,
            "colores_esperados": colores,
            "colores_forjados": [1, 1, 1, 1],
            "clasificacion_esperada": "vulnerable_coloracion_monocromatica",
            "rc_esperado": 2,
            "n_wires_esperado": 5,
            "n_constraints_esperado": 1,
            "monocromaticas_esperadas": 0,
            "monocromaticas_forjadas_esperadas": 6,
            "forjas_esperadas": 1,
        },
    ]


def tutte_flujos_r1cs_bn254():
    """Fixtures de H_ZK_40: flujo K4 sellado y flujo forjable.

    Cables: ``one, f01..f23, nu01..nu23`` (13). El flujo circulante
    ``(3, -1, -2, 4, -1, 3)`` no tiene ceros y satisface las cuatro KCL.
    La variante sellada anade ``f_e * nu_e = 1`` por arista (10
    restricciones). Sin esos seis sellos, el flujo ``(3, -1, -2, 1, 2, 0)``
    mata la arista ``f23`` y sigue cerrando las cuatro KCL al 100 %.
    """
    from .aritmetica import inv_mod

    flujos = [3, P_BN254 - 1, P_BN254 - 2, 4, P_BN254 - 1, 3]
    inversos = [inv_mod(valor, P_BN254) for valor in flujos]
    testigo = [1] + flujos + inversos
    flujos_forjados = [3, P_BN254 - 1, P_BN254 - 2, 1, 2, 0]
    inversos_forjados = [inv_mod(valor, P_BN254) if valor % P_BN254 else 1
                         for valor in flujos_forjados]
    testigo_forjado = [1] + flujos_forjados + inversos_forjados
    return [
        {
            "nombre": "tutte_flujos_sellada_bn254",
            "descripcion": ("flujo de K4 sin ceros con certificado de "
                            "Bezout por arista"),
            "blindada": True,
            "testigo": testigo,
            "flujos_esperados": flujos,
            "clasificacion_esperada": "flujo_valido_sin_ceros",
            "rc_esperado": 0,
            "n_constraints_esperado": 10,
            "rango_incidencia_esperado": 3,
            "dimension_ciclos_esperada": 3,
            "ceros_esperados": 0,
            "forjas_esperadas": 0,
        },
        {
            "nombre": "tutte_flujos_forjable_bn254",
            "descripcion": ("flujo de K4 sin Bezout: la arista f23 se puede "
                            "matar conservando las cuatro KCL"),
            "blindada": False,
            "testigo": testigo,
            "testigo_forjado": testigo_forjado,
            "flujos_esperados": flujos,
            "flujos_forjados": flujos_forjados,
            "clasificacion_esperada": "vulnerable_flujo_con_ceros",
            "rc_esperado": 2,
            "n_constraints_esperado": 4,
            "rango_incidencia_esperado": 3,
            "dimension_ciclos_esperada": 3,
            "ceros_esperados": 0,
            "ceros_forjados_esperados": 1,
            "forjas_esperadas": 1,
        },
    ]


def tutte_conectividad_r1cs_bn254():
    """Fixtures de H_ZK_45: conectividad de K4 sellada y fantasma.

    Cables: ``one, s01..s23, f01..f23`` (13). La estrella en el vertice 0
    elige ``(1, 1, 1, 0, 0, 0)`` y lleva el mismo flujo: tres unidades salen
    del 0 y una entra en cada otro vertice, de modo que el subgrafo es
    conexo. Sin las seis restricciones ``(1 - s_e) f_e = 0`` el subgrafo
    vacio ``s = 0`` con el flujo fantasma ``(1, 1, 1, 0, 0, 0)`` satisface
    el ``.r1cs`` y deja cuatro componentes.
    """
    seleccion = [1, 1, 1, 0, 0, 0]
    testigo = [1] + seleccion + seleccion
    testigo_forjado = [1] + [0] * 6 + seleccion
    return [
        {
            "nombre": "tutte_conectividad_sellada_bn254",
            "descripcion": ("conectividad de K4 con activacion "
                            "(1 - s_e) f_e = 0 por arista"),
            "blindada": True,
            "testigo": testigo,
            "seleccion_esperada": seleccion,
            "flujos_esperados": seleccion,
            "clasificacion_esperada": "conectividad_certificada",
            "rc_esperado": 0,
            "n_wires_esperado": 13,
            "n_constraints_esperado": 16,
            "componentes_esperadas": 1,
            "aristas_fantasma_esperadas": 0,
            "forjas_esperadas": 0,
        },
        {
            "nombre": "tutte_conectividad_forjable_bn254",
            "descripcion": ("conectividad de K4 sin activacion: el subgrafo "
                            "vacio con flujo fantasma pasa el .r1cs y deja "
                            "cuatro componentes"),
            "blindada": False,
            "testigo": testigo,
            "testigo_forjado": testigo_forjado,
            "seleccion_esperada": seleccion,
            "flujos_esperados": seleccion,
            "seleccion_forjada": [0, 0, 0, 0, 0, 0],
            "flujos_forjados": seleccion,
            "clasificacion_esperada": "vulnerable_conectividad_forjada",
            "rc_esperado": 2,
            "n_wires_esperado": 13,
            "n_constraints_esperado": 10,
            "componentes_esperadas": 1,
            "componentes_forjadas_esperadas": 4,
            "aristas_fantasma_esperadas": 3,
            "forjas_esperadas": 1,
        },
    ]


def tutte_flujo_sin_ceros_r1cs_bn254():
    """Fixtures de H_ZK_48: flujo mod 4 sellado y flujo nulo forjable.

    Cables: ``one``, doce bits ``f00..f51``, ocho bits ``qp00..qp31`` y
    ocho bits ``qm00..qm31`` (29). El flujo ``f = (1, 2, 1, 3, 2, 1)`` no
    tiene ceros y cierra las cuatro KCL modulo 4 con ``q = (1, 1, -1, -1)``.
    Sin los seis sellos ``(1 - f_{e,0})(1 - f_{e,1}) = 0`` el flujo nulo
    ``f = 0`` satisface el ``.r1cs`` con seis ceros.
    """
    bits = [1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]
    positivos = [1, 0, 1, 0, 0, 0, 0, 0]
    negativos = [0, 0, 0, 0, 1, 0, 1, 0]
    testigo = [1] + bits + positivos + negativos
    testigo_forjado = [1] + [0] * 28
    return [
        {
            "nombre": "tutte_flujo_sin_ceros_sellada_bn254",
            "descripcion": ("flujo mod 4 de K4 sin ceros con sellos "
                            "(1 - f_e0)(1 - f_e1) = 0"),
            "blindada": True,
            "testigo": testigo,
            "flujos_esperados": [1, 2, 1, 3, 2, 1],
            "clasificacion_esperada": "flujo_mod4_sin_ceros_certificado",
            "rc_esperado": 0,
            "n_wires_esperado": 29,
            "n_constraints_esperado": 38,
            "flujos_cero_esperados": 0,
            "forjas_esperadas": 0,
        },
        {
            "nombre": "tutte_flujo_sin_ceros_forjable_bn254",
            "descripcion": ("flujo mod 4 de K4 sin sellos: el flujo nulo "
                            "f = 0 pasa el .r1cs con seis ceros"),
            "blindada": False,
            "testigo": testigo,
            "testigo_forjado": testigo_forjado,
            "flujos_esperados": [1, 2, 1, 3, 2, 1],
            "flujos_forjados": [0, 0, 0, 0, 0, 0],
            "clasificacion_esperada": "vulnerable_flujo_mod4_con_ceros",
            "rc_esperado": 2,
            "n_wires_esperado": 29,
            "n_constraints_esperado": 32,
            "flujos_cero_esperados": 0,
            "flujos_cero_forjados_esperados": 6,
            "forjas_esperadas": 1,
        },
    ]


def tutte_dag_aciclico_r1cs_bn254():
    """Fixtures de H_ZK_51: orientaciones aciclicas de K4 selladas y forjables.

    Cables: ``one``, seis bits ``o0..o5``, ocho bits ``u00..u31`` y doce
    bits ``d00..d51`` (27). La orientacion total ``o = 1`` con
    ``u = (0, 1, 2, 3)`` es aciclica y deja ``d = (0, 1, 2, 0, 1, 0)``.
    Sin los doce sellos booleanos sobre ``d`` el ciclo ``0 -> 1 -> 2 -> 0``
    se satisface con ``u = 0`` y doce bits de holgura en ``p - 1``.
    """
    orientaciones = [1] * 6
    potenciales = [0, 0, 1, 0, 0, 1, 1, 1]
    holguras = [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0]
    testigo = [1] + orientaciones + potenciales + holguras
    testigo_forjado = ([1] + [1, 0, 1, 1, 1, 1] + [0] * 8
                       + [P_BN254 - 1, 0] * 6)
    return [
        {
            "nombre": "tutte_dag_aciclico_sellada_bn254",
            "descripcion": ("orientaciones aciclicas de K4 con sellos "
                            "booleanos sobre las holguras d"),
            "blindada": True,
            "testigo": testigo,
            "orientaciones_esperadas": [1, 1, 1, 1, 1, 1],
            "potenciales_esperados": [0, 1, 2, 3],
            "holguras_esperadas": [0, 1, 2, 0, 1, 0],
            "clasificacion_esperada": "dag_aciclico_certificado",
            "rc_esperado": 0,
            "n_wires_esperado": 27,
            "n_constraints_esperado": 32,
            "orientaciones_aciclicas_esperadas": 24,
            "forjas_esperadas": 0,
        },
        {
            "nombre": "tutte_dag_aciclico_forjable_bn254",
            "descripcion": ("orientaciones aciclicas de K4 sin sellos: el "
                            "ciclo 0 -> 1 -> 2 -> 0 pasa el .r1cs con "
                            "holguras d = -1"),
            "blindada": False,
            "testigo": testigo,
            "testigo_forjado": testigo_forjado,
            "orientaciones_esperadas": [1, 1, 1, 1, 1, 1],
            "potenciales_esperados": [0, 1, 2, 3],
            "holguras_esperadas": [0, 1, 2, 0, 1, 0],
            "orientaciones_forjadas": [1, 0, 1, 1, 1, 1],
            "potenciales_forjados": [0, 0, 0, 0],
            "clasificacion_esperada": "vulnerable_dag_con_ciclo",
            "rc_esperado": 2,
            "n_wires_esperado": 27,
            "n_constraints_esperado": 20,
            "orientaciones_aciclicas_esperadas": 24,
            "holguras_negativas_forjadas_esperadas": 6,
            "forjas_esperadas": 1,
        },
    ]


def tutte_bipolar_r1cs_bn254():
    """Fixtures de H_ZK_54: orientaciones bipolares de K4 (sellada y muerta).

    Cables: ``one``, seis bits ``o0..o5``, ocho bits ``u00..u31``, doce
    bits ``d00..d51`` y cuatro auxiliares de producto ``c1s, c1t, c2s,
    c2t`` (31). El testigo blindado es ``o = 1`` con ``u = (0, 1, 2, 3)``;
    la variante sub-restringida omite las compuertas de no-bloqueo y
    admite el sumidero muerto ``o = (1,1,1,1,1,0)`` con
    ``u = (0, 1, 3, 2)``.
    """
    testigo = ([1] + [1] * 6 + [0, 0, 1, 0, 0, 1, 1, 1]
               + [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0]
               + [0, 0, 0, 1])
    testigo_muerto = ([1] + [1, 1, 1, 1, 1, 0]
                      + [0, 0, 1, 0, 1, 1, 0, 1]
                      + [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0]
                      + [0, 0, 0, 0])
    return [
        {
            "nombre": "tutte_bipolar_sellada_bn254",
            "descripcion": ("orientaciones bipolares (0, 3) de K4 con "
                            "sellos de holgura, ancla u_0 = 0 y compuertas "
                            "de no-bloqueo"),
            "blindada": True,
            "testigo": testigo,
            "orientaciones_esperadas": [1, 1, 1, 1, 1, 1],
            "potenciales_esperados": [0, 1, 2, 3],
            "holguras_esperadas": [0, 1, 2, 0, 1, 0],
            "clasificacion_esperada": "bipolar_certificado",
            "rc_esperado": 0,
            "n_wires_esperado": 31,
            "n_constraints_esperado": 42,
            "orientaciones_bipolares_esperadas": 2,
            "beta_k4_esperado": 2,
            "forjas_esperadas": 0,
        },
        {
            "nombre": "tutte_bipolar_forjable_bn254",
            "descripcion": ("orientaciones bipolares de K4 sin compuertas: "
                            "el sumidero muerto o = (1,1,1,1,1,0) con "
                            "u = (0,1,3,2) satisface el .r1cs"),
            "blindada": False,
            "testigo": testigo_muerto,
            "testigo_forjado": testigo_muerto,
            "orientaciones_esperadas": [1, 1, 1, 1, 1, 0],
            "potenciales_esperados": [0, 1, 3, 2],
            "holguras_esperadas": [0, 2, 1, 1, 0, 0],
            "fuentes_esperadas": [0],
            "sumideros_esperados": [2],
            "clasificacion_esperada": "vulnerable_bipolar_sin_bloqueo",
            "familia_falla_esperada": "sumidero_muerto",
            "rc_esperado": 2,
            "n_wires_esperado": 31,
            "n_constraints_esperado": 34,
            "orientaciones_bipolares_esperadas": 2,
            "beta_k4_esperado": 2,
            "forjas_esperadas": 1,
        },
    ]


def tutte_calibre_r1cs_bn254():
    """Fixtures de H_ZK_57: fijacion de calibre de K4 (rigida y maleable).

    Cables: los 31 del circuito bipolar de H_ZK_54 mas dos bits
    ``delta0, delta1`` (33). La variante rigida anade las dos filas
    booleanas de ``delta`` y la fila ``u_2 - u_1 = 1 + delta0 + 2 delta1``
    (45 restricciones) y solo admite el modelo canonico. La variante
    maleable las omite (42 restricciones) y admite tambien el modelo
    permutado ``o = (1,1,1,0,1,1)`` con ``u = (0,2,1,3)``.
    """
    testigo = ([1] + [1] * 6 + [0, 0, 1, 0, 0, 1, 1, 1]
               + [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0]
               + [0, 0, 0, 1] + [0, 0])
    testigo_permutado = ([1] + [1, 1, 1, 0, 1, 1]
                         + [0, 0, 0, 1, 1, 0, 1, 1]
                         + [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
                         + [0, 1, 0, 0] + [0, 0])
    return [
        {
            "nombre": "tutte_calibre_sellada_bn254",
            "descripcion": ("fijacion de calibre u_2 - u_1 = 1 + delta0 + "
                            "2 delta1 sobre las orientaciones bipolares de "
                            "K4: un unico modelo"),
            "blindada": True,
            "testigo": testigo,
            "orientaciones_esperadas": [1, 1, 1, 1, 1, 1],
            "potenciales_esperados": [0, 1, 2, 3],
            "holguras_esperadas": [0, 1, 2, 0, 1, 0],
            "deltas_esperados": [0, 0],
            "clasificacion_esperada": "calibre_certificado",
            "familia_falla_esperada": "ninguna",
            "rc_esperado": 0,
            "n_wires_esperado": 33,
            "n_constraints_esperado": 45,
            "n_modelos_esperados": 1,
        },
        {
            "nombre": "tutte_calibre_maleable_bn254",
            "descripcion": ("orientaciones bipolares de K4 sin la fila de "
                            "calibre: el testigo permutado "
                            "o = (1,1,1,0,1,1) con u = (0,2,1,3) "
                            "satisface el .r1cs"),
            "blindada": False,
            "testigo": testigo_permutado,
            "orientaciones_esperadas": [1, 1, 1, 0, 1, 1],
            "potenciales_esperados": [0, 2, 1, 3],
            "holguras_esperadas": [1, 0, 2, 0, 0, 1],
            "deltas_esperados": [0, 0],
            "clasificacion_esperada": "vulnerable_calibre_maleable",
            "familia_falla_esperada": "calibre_maleable",
            "rc_esperado": 2,
            "n_wires_esperado": 33,
            "n_constraints_esperado": 42,
            "n_modelos_esperados": 2,
        },
    ]
