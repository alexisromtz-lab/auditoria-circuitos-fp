#!/usr/bin/env python3
"""H_ZK_PORT_8: compilacion R1CS, profundidad de lote y optimo de coste.

Modelo
------
La reduccion foreign-field A*B = Q*M + R se compila a R1CS sobre F_p con
limbs de w bits. Para un lote de t productos

    T = sum_(r=1)^t A^(r) B^(r)

la identidad por coeficiente de grado k es

    D_k(P,Q,R) + K_(k-1) - K_k 2^w = 0,      K_(-1) = K_(n-1) = 0,

    D_k = sum_(r,i+j=k) A_i^(r) B_j^(r) - sum_(i+j=k) Q_i M_j - R_k,

con n = 2m-1 y P_(ij)^(r) = A_i^(r) B_j^(r) como variables auxiliares.
El compilador materializa las matrices R1CS (A_r1cs, B_r1cs, C_r1cs), las
restricciones booleanas de todos los bits, la recomposicion binaria de los
limbs y de los acarreos desplazados K_k + offset, y las n identidades.

Dos capas de aceptacion
-----------------------
``modelo_global`` es la relajacion de H_ZK_PORT_7: solo comprueba la
identidad global S = sum_k D_k 2^(kw) == 0 (mod p) y las condiciones
C1..C4. Esta capa es debil: el testigo A=1, B=p, Q=0, R=0 tiene S=p,
cumple C1..C4 y no satisface las identidades por coeficiente. Por eso la
cota E_ff^(t) no impide un plegado global ya en t=1.

``modelo_exacto`` impone las n identidades por coeficiente sobre los
enteros. En este modelo el telescopio con K_(n-1)=0 fuerza S=0 en Z y el
plegado global queda descartado. La cota E_ff^(t) < p es entonces la
condicion de inyectividad por coeficiente: W_max(t) < p para t = t_max y
W_max(t_max+1) >= p, con W_max la anchura alcanzable exacta.

Parte A
-------
El jacobiano R1CS compilado tiene rango completo en el testigo honesto
(k_int = nulidad = 0) tanto en el circuito solido como en las variantes
con C1, C2, C3 o C4 omitidas. Ningun analizador de rango lineal distingue
una implementacion solida de una vulnerable.

Parte B
-------
t_max(p,B,w) = floor((p - 1 - (2^w - 1)) / (m (2^w - 1)^2)) - 1, con
m = ceil(B/w). Se publica el falsificador global explicito en t=1 y se
declara la refutacion de la lectura "0 colisiones en t_max" bajo la capa
global, junto con la transicion exacta de la anchura por coeficiente.

Parte C
-------
Cost_R1CS(p,B,w) cuenta las restricciones del compilador (booleanas,
recomposiciones, productos, identidades y C3). El minimo exacto sobre el
rango solido 1 <= w <= w_ff determina w*(p,B).

Solo int/Fraction implicito, cero float, sin reloj ni red.
"""

import argparse
import json
import os
import sys

import portabilidad_ff_completo as ff
from portabilidad_multilimb import sha256_canonico

RAIZ = os.path.dirname(os.path.abspath(__file__))
RUTA_RECIBO = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_FF_BATCH.json")

M31 = (1 << 31) - 1
BABYBEAR = (1 << 31) - (1 << 27) + 1
GOLDILOCKS = (1 << 64) - (1 << 32) + 1
BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BLS12_381 = 52435875175126190479447740508185965837690552500527637822603658699938581184513

CUERPOS = (
    ("M31", M31),
    ("BabyBear", BABYBEAR),
    ("Goldilocks", GOLDILOCKS),
    ("BN254", BN254),
    ("BLS12-381", BLS12_381),
)

B_OBJETIVO = 256
M_EXTERNO = BN254

#: (cuerpo, p, w_ff, m) con B = 256.
CASOS_T = (
    ("M31", M31, 12, 22),
    ("BabyBear", BABYBEAR, 12, 22),
    ("Goldilocks", GOLDILOCKS, 29, 9),
    ("BN254", BN254, 125, 3),
    ("BLS12-381", BLS12_381, 126, 3),
)

#: Anchos objetivo de la Parte C.
B_CASOS = (254, 256, 381)


def _entero(valor):
    if isinstance(valor, bool) or not isinstance(valor, int):
        raise TypeError("se requiere int exacto")
    return valor


def L_de(w):
    """2^w - 1."""
    w = _entero(w)
    if w < 1:
        raise ValueError("w >= 1")
    return (1 << w) - 1


def E_ff(m, w):
    """Anchura exacta del intervalo de un coeficiente (t = 1)."""
    return E_ff_t(1, m, w)


def E_ff_t(t, m, w):
    """Anchura de la envolvente por coeficiente con t productos.

    E_ff^(t)(m,w) = (t + 1) m L^2 + L,  L = 2^w - 1.
    """
    t = _entero(t)
    m = _entero(m)
    w = _entero(w)
    if t < 1 or m < 1 or w < 1:
        raise ValueError("t >= 1, m >= 1 y w >= 1")
    limpio = L_de(w)
    return (t + 1) * m * limpio * limpio + limpio


def t_max(p, B, w):
    """Profundidad maxima de acumulacion con E_ff^(t) < p.

    t_max = floor((p - 1 - L) / (m L^2)) - 1,  m = ceil(B/w).
    Devuelve None si ni siquiera t = 1 es solido.
    """
    p = _entero(p)
    B = _entero(B)
    w = _entero(w)
    if p <= 2 or B < 1 or w < 1:
        raise ValueError("p > 2, B >= 1 y w >= 1")
    m = (B + w - 1) // w
    limpio = L_de(w)
    denominador = m * limpio * limpio
    numerador = p - 1 - limpio
    if numerador < denominador:
        return None
    return numerador // denominador - 1


def cotas_acarreo_exactas(p, m, w):
    """Cotas enteras del acarreo, validas tambien para w = 1."""
    p = _entero(p)
    m = _entero(m)
    w = _entero(w)
    if m < 1 or w < 1:
        raise ValueError("m >= 1 y w >= 1")
    limpio = L_de(w)
    d_max = m * limpio * limpio
    d_min = -(m * limpio * limpio + limpio)
    base = 1 << w
    pasos = 2 * m - 1
    k_max = 0
    for _ in range(pasos):
        k_max = -((-(d_max + k_max)) // base)
    k_min = 0
    for _ in range(pasos):
        k_min = (d_min + k_min) // base
    rango = k_max - k_min
    return {
        "m": m,
        "w": w,
        "D_max": d_max,
        "D_min": d_min,
        "K_min": k_min,
        "K_max": k_max,
        "rango": rango,
        "offset": -k_min,
        "bits_acarreo": rango.bit_length(),
        "rango_menor_p": rango < p,
    }


def rango_carreo_bits(p, m, w):
    return cotas_acarreo_exactas(p, m, w)["bits_acarreo"]


def w_ff_solido(p, B=B_OBJETIVO):
    """Mayor w y lista completa de anchos con E_ff(m,w) < p."""
    p = _entero(p)
    B = _entero(B)
    if p <= 2 or B < 1:
        raise ValueError("p > 2 y B >= 1")
    solidos = []
    for w in range(1, B + 1):
        m = (B + w - 1) // w
        anchura = E_ff(m, w)
        if anchura < p:
            solidos.append({"w": w, "m": m, "E_ff": anchura})
    if not solidos:
        return {
            "B": B,
            "seguro": False,
            "w_ff": None,
            "m_ff": None,
            "E_ff": None,
            "solidos": [],
        }
    ultimo = solidos[-1]
    return {
        "B": B,
        "seguro": True,
        "w_ff": ultimo["w"],
        "m_ff": ultimo["m"],
        "E_ff": ultimo["E_ff"],
        "solidos": solidos,
    }


def _digestos(x, w, m):
    return ff.digestos(x, w, m)


def _valor(limbs, w):
    return ff.valor(limbs, w)


def _coeficientes_batch(pares, Q, R, m_limbs, w, m):
    """D_k del lote T - Q*M - R, y los productos P_k por separado."""
    n = 2 * m - 1
    productos = [0] * n
    qm = [0] * n
    for A, B in pares:
        for i in range(m):
            for j in range(m):
                productos[i + j] += A[i] * B[j]
    for i in range(m):
        for j in range(m):
            qm[i + j] += Q[i] * m_limbs[j]
    r_limbs = R + [0] * (m - 1)
    return ([productos[k] - qm[k] - r_limbs[k] for k in range(n)],
            productos, qm)


def _carry_exacto(D, w):
    base = 1 << w
    mascara = base - 1
    carry = 0
    outs = []
    carries = []
    for coeficiente in D:
        total = coeficiente + carry
        outs.append(total & mascara)
        carry = total >> w
        carries.append(carry)
    outs.append(carry)
    return outs, carries


def _carry_modp(D, w, p):
    base = 1 << w
    inv = pow(base, -1, p)
    carry = 0
    carries = []
    for coeficiente in D:
        carry = ((coeficiente + carry) * inv) % p
        carries.append(carry)
    return carries


def testigo_honesto(pares, w, m, m_limbs):
    """Testigo exacto del lote: Q = T // M, R = T % M y acarreo euclideo."""
    m_val = _valor(m_limbs, w)
    total = 0
    for A_int, B_int in pares:
        total += A_int * B_int
    q_int = total // m_val
    r_int = total % m_val
    A_limbs = [_digestos(a, w, m) for a, _ in pares]
    B_limbs = [_digestos(b, w, m) for _, b in pares]
    Q = _digestos(q_int, w, m)
    R = _digestos(r_int, w, m)
    D, productos, qm = _coeficientes_batch(
        list(zip(A_limbs, B_limbs)), Q, R, m_limbs, w, m)
    outs, K = _carry_exacto(D, w)
    S = sum(D[k] << (k * w) for k in range(len(D)))
    exacto = all(D[k] + (K[k - 1] if k else 0) == K[k] * (1 << w)
                 for k in range(len(D)))
    return {
        "A": A_limbs,
        "B": B_limbs,
        "Q": Q,
        "R": R,
        "K": K,
        "D": D,
        "P": productos,
        "QM": qm,
        "outs": outs,
        "S": S,
        "S_cero": S == 0,
        "K_final": K[-1],
        "K_final_cero": K[-1] == 0,
        "exacto_por_coeficiente": exacto,
        "total": total,
        "Q_int": q_int,
        "R_int": r_int,
    }


def _nuevo_indice(indice, nombre):
    valor = len(indice)
    indice[nombre] = valor
    return valor


def compilar_r1cs_ff(p, w, m, pares=None, incluir_rango_acarreo=True,
                     incluir_C3=True):
    """Compila el R1CS exacto del lote a matrices (A_r1cs, B_r1cs, C_r1cs).

    ``pares`` es una lista de (A_int, B_int). Si es None se usa el par
    (M-1, M-1) repetido. Devuelve el indice de variables, el testigo y las
    filas del jacobiano sobre las variables no constantes.
    """
    p = _entero(p)
    w = _entero(w)
    m = _entero(m)
    if pares is None:
        pares = [(M_EXTERNO - 1, M_EXTERNO - 1)]
    t = len(pares)
    if t < 1:
        raise ValueError("se requiere al menos un par")
    m_limbs = _digestos(M_EXTERNO, w, m)
    tst = testigo_honesto(pares, w, m, m_limbs)
    n = 2 * m - 1
    cotas = cotas_acarreo_exactas(p, m, w)
    w_k = cotas["bits_acarreo"]

    indice = {}
    valores = [1]
    _nuevo_indice(indice, ("const",))
    for r in range(t):
        for i in range(m):
            _nuevo_indice(indice, ("A", r, i))
            valores.append(tst["A"][r][i])
        for i in range(m):
            _nuevo_indice(indice, ("B", r, i))
            valores.append(tst["B"][r][i])
    for i in range(m):
        _nuevo_indice(indice, ("Q", i))
        valores.append(tst["Q"][i])
    for i in range(m):
        _nuevo_indice(indice, ("R", i))
        valores.append(tst["R"][i])
    for k in range(n):
        _nuevo_indice(indice, ("K", k))
        valores.append(tst["K"][k])
    for r in range(t):
        for i in range(m):
            for j in range(m):
                _nuevo_indice(indice, ("P", r, i, j))
                valores.append(tst["A"][r][i] * tst["B"][r][j])

    filas = []

    def linea(coeficientes):
        filas.append((dict(coeficientes), {0: 1}, {}))

    def booleana(var, bit):
        filas.append(({var: 1}, {var: 1}, {var: 1}))

    def producto(var_a, var_b, var_p):
        filas.append(({var_a: 1}, {var_b: 1}, {var_p: 1}))

    for r in range(t):
        for nombre in ("A", "B"):
            for i in range(m):
                limb = tst[nombre][r][i]
                for b in range(w):
                    var_bit = _nuevo_indice(
                        indice, ("bit", nombre, r, i, b))
                    valores.append((limb >> b) & 1)
                    booleana(var_bit, (limb >> b) & 1)
                fila = {indice[(nombre, r, i)]: 1}
                for b in range(w):
                    var_bit = indice[("bit", nombre, r, i, b)]
                    fila[var_bit] = fila.get(var_bit, 0) - (1 << b)
                linea(fila)
    for nombre in ("Q", "R"):
        for i in range(m):
            limb = tst[nombre][i]
            for b in range(w):
                var_bit = _nuevo_indice(
                    indice, ("bit", nombre, None, i, b))
                valores.append((limb >> b) & 1)
                booleana(var_bit, (limb >> b) & 1)
            fila = {indice[(nombre, i)]: 1}
            for b in range(w):
                var_bit = indice[("bit", nombre, None, i, b)]
                fila[var_bit] = fila.get(var_bit, 0) - (1 << b)
            linea(fila)

    if incluir_rango_acarreo:
        for k in range(n):
            desplazado = tst["K"][k] + cotas["offset"]
            for b in range(w_k):
                var_bit = _nuevo_indice(indice, ("bitk", k, b))
                valores.append((desplazado >> b) & 1)
                booleana(var_bit, (desplazado >> b) & 1)
            fila = {indice[("K", k)]: 1, 0: cotas["offset"]}
            for b in range(w_k):
                var_bit = indice[("bitk", k, b)]
                fila[var_bit] = fila.get(var_bit, 0) - (1 << b)
            linea(fila)

    for r in range(t):
        for i in range(m):
            for j in range(m):
                producto(indice[("A", r, i)], indice[("B", r, j)],
                         indice[("P", r, i, j)])

    for k in range(n):
        fila = {}
        for r in range(t):
            for i in range(m):
                j = k - i
                if 0 <= j < m:
                    var = indice[("P", r, i, j)]
                    fila[var] = fila.get(var, 0) + 1
        for i in range(m):
            j = k - i
            if 0 <= j < m:
                var = indice[("Q", i)]
                fila[var] = fila.get(var, 0) - m_limbs[j]
        if k < m:
            var = indice[("R", k)]
            fila[var] = fila.get(var, 0) - 1
        if k - 1 >= 0:
            var = indice[("K", k - 1)]
            fila[var] = fila.get(var, 0) + 1
        var = indice[("K", k)]
        fila[var] = fila.get(var, 0) - (1 << w)
        linea(fila)

    if incluir_C3:
        linea({indice[("K", n - 1)]: 1})

    jacobiano = []
    for fila_a, fila_b, fila_c in filas:
        aw = sum(coef * valores[var] for var, coef in fila_a.items()) % p
        bw = sum(coef * valores[var] for var, coef in fila_b.items()) % p
        claves = set(fila_a) | set(fila_b) | set(fila_c)
        fila = {}
        for var in claves:
            if var == 0:
                continue
            coef = (bw * fila_a.get(var, 0) + aw * fila_b.get(var, 0)
                    - fila_c.get(var, 0)) % p
            if coef:
                fila[var - 1] = coef
        if fila:
            jacobiano.append(fila)

    return {
        "p": p,
        "w": w,
        "m": m,
        "t": t,
        "n": n,
        "n_vars": len(valores),
        "n_restricciones": len(filas),
        "indice": indice,
        "valores": valores,
        "filas": filas,
        "jacobiano": jacobiano,
        "testigo": tst,
        "cotas": cotas,
    }


def rango_mod_p(filas, n_columnas, p):
    """Rango exacto de una matriz dispersa sobre F_p."""
    p = _entero(p)
    n_columnas = _entero(n_columnas)
    filas = [dict(fila) for fila in filas if fila]
    total = len(filas)
    pivoteada = [False] * total
    frecuencia = [0] * n_columnas
    for fila in filas:
        for col in fila:
            if 0 <= col < n_columnas:
                frecuencia[col] += 1
    orden = sorted(range(n_columnas), key=lambda col: frecuencia[col])
    rango = 0
    for col in orden:
        mejor = -1
        for i in range(total):
            if pivoteada[i] or not filas[i].get(col):
                continue
            if mejor < 0 or len(filas[i]) < len(filas[mejor]):
                mejor = i
        if mejor < 0:
            continue
        inverso = pow(filas[mejor][col], -1, p)
        fila_pivote = {j: (valor * inverso) % p
                       for j, valor in filas[mejor].items()}
        for i in range(total):
            if i == mejor or pivoteada[i]:
                continue
            factor = filas[i].get(col)
            if not factor:
                continue
            for j, valor in fila_pivote.items():
                nuevo = (filas[i].get(j, 0) - factor * valor) % p
                if nuevo:
                    filas[i][j] = nuevo
                elif j in filas[i]:
                    del filas[i][j]
        pivoteada[mejor] = True
        rango += 1
    return rango


def certificar_jacobiano(cuerpo, p, w, m, incluir_rango_acarreo=True,
                         incluir_C3=True, pares=None, nota=""):
    comp = compilar_r1cs_ff(p, w, m, pares=pares,
                           incluir_rango_acarreo=incluir_rango_acarreo,
                           incluir_C3=incluir_C3)
    columnas = comp["n_vars"] - 1
    rango = rango_mod_p(comp["jacobiano"], columnas, p)
    return {
        "cuerpo": cuerpo,
        "p": p,
        "w": w,
        "m": m,
        "t": comp["t"],
        "n_vars": comp["n_vars"],
        "n_vars_no_constantes": columnas,
        "n_restricciones": comp["n_restricciones"],
        "rango_jacobiano": rango,
        "k_int": columnas - rango,
        "rango_completo": rango == columnas,
        "incluye_rango_acarreo": incluir_rango_acarreo,
        "incluye_C3": incluir_C3,
        "nota": nota,
    }


def evaluar_exacto(p, w, m, pares, Q, R, K, c1=True, c2=True,
                   c3=True, c4=True):
    """Modelo exacto: identidades por coeficiente sobre Z."""
    m_limbs = _digestos(M_EXTERNO, w, m)
    t = len(pares)
    D, _, _ = _coeficientes_batch(pares, Q, R, m_limbs, w, m)
    residuos = []
    for k in range(len(D)):
        previo = K[k - 1] if k else 0
        residuos.append(D[k] + previo - K[k] * (1 << w))
    fallos = []
    base = 1 << w
    if len(K) != len(D):
        fallos.append("longitud_carreo")
    if not all(0 <= x < base for A, B in pares for x in A + B):
        fallos.append("limbs_fuera_de_rango")
    if not all(0 <= x < base for x in Q + R + m_limbs):
        fallos.append("limbs_fuera_de_rango")
    if any(residuos):
        fallos.append("identidad_coeficiente")
    cotas = cotas_acarreo_exactas(p, m, w)
    if c1 and not (E_ff_t(t, m, w) < p):
        fallos.append("FALLA_C1")
    if c2 and not all(cotas["K_min"] <= x <= cotas["K_max"] for x in K):
        fallos.append("FALLA_C2")
    if c3 and K[-1] != 0:
        fallos.append("FALLA_C3")
    if c4 and not (0 <= _valor(R, w) < _valor(m_limbs, w)):
        fallos.append("FALLA_C4")
    return {
        "aceptado": not fallos,
        "fallos": fallos,
        "residuos": residuos,
        "residuo_max": max(abs(x) for x in residuos) if residuos else 0,
        "S": sum(D[k] << (k * w) for k in range(len(D))),
    }


def _caso_falsificador(codigo):
    if codigo == "FALLA_C1":
        caso = ff.falsificador_c1()
        w, m = caso["w"], caso["m"]
        A = [ff.digestos(1, w, m)]
        B = [ff.digestos(M_EXTERNO, w, m)]
        Q = ff.digestos(0, w, m)
        R = ff.digestos(M_EXTERNO - caso["p"], w, m)
        m_limbs = ff.digestos(M_EXTERNO, w, m)
        D, _, _ = ff._coeficientes(A[0], B[0], Q, R, m_limbs, w, m)
        _, K = ff._carry_exacto(D, w)
        return codigo, w, m, list(zip(A, B)), Q, R, K
    if codigo == "FALLA_C2":
        caso = ff.falsificador_c2()
        w, m = caso["w"], caso["m"]
        A = [ff.digestos(0, w, m)]
        B = [ff.digestos(0, w, m)]
        Q = ff.digestos(0, w, m)
        R = ff.digestos(caso["p"], w, m)
        m_limbs = ff.digestos(M_EXTERNO, w, m)
        D, _, _ = ff._coeficientes(A[0], B[0], Q, R, m_limbs, w, m)
        K = ff._carry_modp(D, w, caso["p"])
        return codigo, w, m, list(zip(A, B)), Q, R, K
    if codigo == "FALLA_C3":
        caso = ff.falsificador_c3()
        w, m = caso["w"], caso["m"]
        A = [ff.digestos(0, w, m)]
        B = [ff.digestos(0, w, m)]
        Q = ff.digestos(0, w, m)
        R = ff.digestos(caso["p"], w, m)
        m_limbs = ff.digestos(M_EXTERNO, w, m)
        D, _, _ = ff._coeficientes(A[0], B[0], Q, R, m_limbs, w, m)
        _, K = ff._carry_exacto(D, w)
        return codigo, w, m, list(zip(A, B)), Q, R, K
    if codigo == "FALLA_C4":
        caso = ff.falsificador_c4()
        w, m = caso["w"], caso["m"]
        A = [ff.digestos(M_EXTERNO, w, m)]
        B = [ff.digestos(1, w, m)]
        Q = ff.digestos(0, w, m)
        R = ff.digestos(M_EXTERNO, w, m)
        m_limbs = ff.digestos(M_EXTERNO, w, m)
        D, _, _ = ff._coeficientes(A[0], B[0], Q, R, m_limbs, w, m)
        _, K = ff._carry_exacto(D, w)
        return codigo, w, m, list(zip(A, B)), Q, R, K
    raise ValueError("codigo desconocido")


def evaluar_falsificadores():
    """Evalua los cuatro testigos de H_ZK_PORT_7 en ambos modelos."""
    resultado = []
    for codigo in ("FALLA_C1", "FALLA_C2", "FALLA_C3", "FALLA_C4"):
        nombre, w, m, pares, Q, R, K = _caso_falsificador(codigo)
        p = GOLDILOCKS
        m_limbs = ff.digestos(M_EXTERNO, w, m)
        A0, B0 = pares[0]
        # Capa global de H_ZK_PORT_7: solo S == 0 (mod p).
        c1 = nombre != "FALLA_C1"
        c2 = nombre != "FALLA_C2"
        c3 = nombre != "FALLA_C3"
        c4 = nombre != "FALLA_C4"
        global_sin = ff.acepta(p, w, m, m_limbs, A0, B0, Q, R, K,
                               c1, c2, c3, c4)
        # Con la condicion activa (para C4 el par alternativo sigue sin C4).
        global_con = ff.acepta(p, w, m, m_limbs, A0, B0, Q, R, K,
                               True, True, True, True)
        exacto = evaluar_exacto(p, w, m, pares, Q, R, K,
                                c1, c2, c3, c4)
        resultado.append({
            "codigo": nombre,
            "w": w,
            "m": m,
            "aceptado_global_sin_condicion": global_sin["aceptado"],
            "fallos_global_sin_condicion": global_sin["fallos"],
            "aceptado_global_con_condicion": global_con["aceptado"],
            "fallos_global_con_condicion": global_con["fallos"],
            "S": global_sin["S"],
            "S_mod_p": global_sin["S_mod_p"],
            "aceptado_exacto": exacto["aceptado"],
            "residuo_exacto_max": exacto["residuo_max"],
            "fallos_exacto": exacto["fallos"],
        })
    return resultado


def _anchos_alcanzables(p, w, m):
    """Anchura por coeficiente W_k(t) sobre todos los limbs admisibles."""
    limpio = L_de(w)
    m_limbs = _digestos(M_EXTERNO, w, m)
    n = 2 * m - 1
    cuentas = [0] * n
    sumas_m = [0] * n
    for i in range(m):
        for j in range(m):
            cuentas[i + j] += 1
            sumas_m[i + j] += m_limbs[j]
    return cuentas, sumas_m


def anchura_max(p, w, m, t):
    cuentas, sumas_m = _anchos_alcanzables(p, w, m)
    limpio = L_de(w)
    return max(t * cuentas[k] * limpio * limpio + limpio * sumas_m[k] + limpio
               for k in range(len(cuentas)))


def falsificador_global_t1():
    """A=1, B=p, Q=0, R=0: S=p, capa global acepta y capa exacta no."""
    p = GOLDILOCKS
    w, m = 29, 9
    A = _digestos(1, w, m)
    B = _digestos(p, w, m)
    Q = _digestos(0, w, m)
    R = _digestos(0, w, m)
    m_limbs = _digestos(M_EXTERNO, w, m)
    D, _, _ = _coeficientes_batch([(A, B)], Q, R, m_limbs, w, m)
    K = [0] * (2 * m - 1)
    global_ = ff.acepta(p, w, m, m_limbs, A, B, Q, R, K,
                        True, True, True, True)
    exacto = evaluar_exacto(p, w, m, [(A, B)], Q, R, K,
                            True, True, True, True)
    return {
        "cuerpo": "Goldilocks",
        "p": p,
        "w": w,
        "m": m,
        "A_int": 1,
        "B_int": p,
        "Q_int": 0,
        "R_int": 0,
        "S": global_["S"],
        "S_es_p": global_["S"] == p,
        "S_mod_p": global_["S_mod_p"],
        "E_ff_menor_p": E_ff(m, w) < p,
        "K_final": K[-1],
        "aceptado_global": global_["aceptado"],
        "fallos_global": global_["fallos"],
        "aceptado_exacto": exacto["aceptado"],
        "residuo_exacto_max": exacto["residuo_max"],
        "fallos_exacto": exacto["fallos"],
        "veredicto_global": "REFUTADO: el plegado global existe ya en t=1; "
                            "E_ff^(t) no impide que S sea un multiplo no nulo "
                            "de p.",
        "veredicto_exacto": "El modelo exacto rechaza el plegado global; la "
                            "anchura por coeficiente cruza p en t_max+1.",
    }


def coste_r1cs(p, B, w):
    """Numero exacto de restricciones del compilador para t = 1."""
    p = _entero(p)
    B = _entero(B)
    w = _entero(w)
    m = (B + w - 1) // w
    n = 2 * m - 1
    cotas = cotas_acarreo_exactas(p, m, w)
    w_k = cotas["bits_acarreo"]
    booleanas_limbs = 4 * m * w
    recomp_limbs = 4 * m
    booleanas_carreo = n * w_k
    recomp_carreo = n
    productos = m * m
    identidades = n
    borde = 1
    total = (booleanas_limbs + recomp_limbs + booleanas_carreo
             + recomp_carreo + productos + identidades + borde)
    return {
        "p": p,
        "B": B,
        "w": w,
        "m": m,
        "n": n,
        "bits_acarreo": w_k,
        "booleanas_limbs": booleanas_limbs,
        "recomp_limbs": recomp_limbs,
        "booleanas_carreo": booleanas_carreo,
        "recomp_carreo": recomp_carreo,
        "productos": productos,
        "identidades": identidades,
        "borde_C3": borde,
        "total": total,
    }


def optimo_coste(p, B):
    solido = w_ff_solido(p, B)
    if not solido["seguro"]:
        return {"p": p, "B": B, "seguro": False, "curva": []}
    curva = []
    for fila in solido["solidos"]:
        w = fila["w"]
        costo = coste_r1cs(p, B, w)
        curva.append({
            "w": w,
            "m": fila["m"],
            "E_ff": fila["E_ff"],
            "coste": costo["total"],
        })
    mejor = min(curva, key=lambda fila: (fila["coste"], fila["w"]))
    en_ff = next(fila for fila in curva if fila["w"] == solido["w_ff"])
    return {
        "p": p,
        "B": B,
        "seguro": True,
        "w_ff": solido["w_ff"],
        "m_ff": solido["m_ff"],
        "coste_ff": en_ff["coste"],
        "w_optimo": mejor["w"],
        "m_optimo": mejor["m"],
        "coste_optimo": mejor["coste"],
        "coincide_con_w_ff": mejor["w"] == solido["w_ff"],
        "ahorro": en_ff["coste"] - mejor["coste"],
        "curva": curva,
    }


def construir_recibo():
    variantes = [
        certificar_jacobiano(
            "Goldilocks", GOLDILOCKS, 29, 9, True, True,
            nota="SOLIDO_EN_Z: C1^C2^C3^C4"),
        certificar_jacobiano(
            "Goldilocks", GOLDILOCKS, 30, 9, True, True,
            nota="FALLA_C1: E_ff(9,30) >= p"),
        certificar_jacobiano(
            "Goldilocks", GOLDILOCKS, 29, 9, False, True,
            nota="FALLA_C2: sin rango de acarreo"),
        certificar_jacobiano(
            "Goldilocks", GOLDILOCKS, 29, 9, True, False,
            nota="FALLA_C3: sin K_final = 0"),
        certificar_jacobiano(
            "Goldilocks", GOLDILOCKS, 29, 9, True, True,
            nota="FALLA_C4: la matriz R1CS es identica; C4 es semantica"),
    ]
    # Marca explicita de la variante C4.
    variantes[4]["matriz_identica_a_solido"] = True
    for i in (0, 1, 2, 3):
        variantes[i]["matriz_identica_a_solido"] = False

    falsificadores = evaluar_falsificadores()

    campos = []
    for nombre, p, w, m in CASOS_T:
        tm = t_max(p, B_OBJETIVO, w)
        campos.append({
            "cuerpo": nombre,
            "p": p,
            "B": B_OBJETIVO,
            "w": w,
            "m": m,
            "t_max": tm,
            "E_ff_tmax": E_ff_t(tm, m, w),
            "E_ff_tmax_menor_p": E_ff_t(tm, m, w) < p,
            "E_ff_tmax_mas_1": E_ff_t(tm + 1, m, w),
            "E_ff_tmax_mas_1_menor_p": E_ff_t(tm + 1, m, w) < p,
        })

    tm_g = t_max(GOLDILOCKS, B_OBJETIVO, 29)
    transicion = {
        "cuerpo": "Goldilocks",
        "p": GOLDILOCKS,
        "w": 29,
        "m": 9,
        "t_max": tm_g,
        "anchos": [
            {
                "t": t,
                "W_max": anchura_max(GOLDILOCKS, 29, 9, t),
                "W_max_menor_p": anchura_max(GOLDILOCKS, 29, 9, t) < GOLDILOCKS,
            }
            for t in (tm_g, tm_g + 1)
        ],
        "falsificador_global_t1": falsificador_global_t1(),
        "falsificador_local_tmax_mas_1": None,
        "nota_local": "La anchura alcanzable cruza p en t_max+1, condicion "
                      "necesaria para un plegado local. No se exhibe un "
                      "testigo de limbs que lo realice con el acarreo en "
                      "rango; la anchura no se presenta como suficiencia.",
        "veredicto": "La cota E_ff^(t) es necesaria para la inyectividad por "
                     "coeficiente, pero por si sola no impide un plegado "
                     "global: el falsificador A=1,B=p,Q=0,R=0 ya existe en "
                     "t=1. El modelo exacto por coeficiente lo rechaza.",
    }

    optimos = []
    for B in B_CASOS:
        for nombre, p in CUERPOS:
            fila = optimo_coste(p, B)
            fila["cuerpo"] = nombre
            optimos.append(fila)

    recibo = {
        "esquema": "auditoria-circuitos-fp/h-zk-port-8",
        "version": "1.0.0",
        "teorema": {
            "compilacion":
                "A*B = Q*M + R por coeficientes con P_(ij)=A_i B_j, "
                "booleanas de bits, recomposicion de limbs y de K_k+offset, "
                "n=2m-1 identidades y K_final=0.",
            "jacobiano":
                "El jacobiano R1CS compilado tiene rango completo en el "
                "testigo honesto: k_int = nulidad = 0 en el circuito solido "
                "y en las variantes que omiten C1, C2, C3 o C4.",
            "t_max":
                "E_ff^(t)=(t+1)mL^2+L; t_max = floor((p-1-L)/(mL^2))-1.",
            "capa_global":
                "La relajacion que solo impone S == 0 (mod p) no es solida: "
                "A=1, B=p, Q=0, R=0 tiene S=p y k_int=0.",
            "capa_exacta":
                "Las identidades por coeficiente con K_final=0 fuerzan S=0 "
                "en Z; la anchura por coeficiente cruza p en t_max+1.",
            "coste":
                "Cost_R1CS cuenta booleanas, recomposiciones, productos, "
                "identidades y C3; w* minimiza el total en 1 <= w <= w_ff.",
        },
        "parte_a_jacobiano": {
            "variantes": variantes,
            "falsificadores": falsificadores,
        },
        "parte_b_acumulacion": {
            "campos": campos,
            "transicion_goldilocks": transicion,
        },
        "parte_c_optimo": optimos,
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo):
    fallos = []
    if not isinstance(recibo, dict):
        return ["el recibo no es un objeto"]
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256 canonico no coincide")
    esperado = construir_recibo()
    if recibo != esperado:
        for clave in sorted(set(recibo) | set(esperado)):
            if recibo.get(clave) != esperado.get(clave):
                fallos.append("%s no recomputa" % clave)

    for fila in recibo.get("parte_a_jacobiano", {}).get("variantes", []):
        try:
            if fila["k_int"] != 0:
                fallos.append("A/%s: k_int != 0" % fila["nota"])
            if fila["rango_jacobiano"] != fila["n_vars_no_constantes"]:
                fallos.append("A/%s: rango incompleto" % fila["nota"])
            if not fila["rango_completo"]:
                fallos.append("A/%s: rango no completo" % fila["nota"])
        except (KeyError, TypeError) as error:
            fallos.append("A fila mal formada: %s" % error)

    exacto_esperado = {
        "FALLA_C1": False,
        "FALLA_C2": False,
        "FALLA_C3": False,
        "FALLA_C4": True,
    }
    for fila in recibo.get("parte_a_jacobiano", {}).get("falsificadores", []):
        try:
            if not fila["aceptado_global_sin_condicion"]:
                fallos.append("%s: la capa global no acepta el testigo"
                              % fila["codigo"])
            if fila["aceptado_global_con_condicion"]:
                fallos.append("%s: la capa global acepta con la condicion"
                              % fila["codigo"])
            if fila["aceptado_exacto"] != exacto_esperado[fila["codigo"]]:
                fallos.append("%s: el modelo exacto no coincide"
                              % fila["codigo"])
        except (KeyError, TypeError) as error:
            fallos.append("A falsificador mal formado: %s" % error)

    for fila in recibo.get("parte_b_acumulacion", {}).get("campos", []):
        try:
            if fila["t_max"] != t_max(fila["p"], fila["B"], fila["w"]):
                fallos.append("B/%s: t_max no recomputa" % fila["cuerpo"])
            if not fila["E_ff_tmax_menor_p"]:
                fallos.append("B/%s: E_ff(t_max) no es < p" % fila["cuerpo"])
            if fila["E_ff_tmax_mas_1_menor_p"]:
                fallos.append("B/%s: E_ff(t_max+1) es < p" % fila["cuerpo"])
        except (KeyError, TypeError) as error:
            fallos.append("B fila mal formada: %s" % error)

    trans = recibo.get("parte_b_acumulacion", {}).get(
        "transicion_goldilocks", {})
    try:
        fals = trans["falsificador_global_t1"]
        if fals["S"] != GOLDILOCKS:
            fallos.append("B: el falsificador global no tiene S = p")
        if not fals["aceptado_global"]:
            fallos.append("B: la capa global no acepta el falsificador")
        if fals["aceptado_exacto"]:
            fallos.append("B: la capa exacta acepta el falsificador")
        for fila in trans["anchos"]:
            if fila["W_max"] != anchura_max(GOLDILOCKS, 29, 9, fila["t"]):
                fallos.append("B: W_max no recomputa")
        if not trans["anchos"][0]["W_max_menor_p"]:
            fallos.append("B: W_max(t_max) no es < p")
        if trans["anchos"][1]["W_max_menor_p"]:
            fallos.append("B: W_max(t_max+1) es < p")
    except (KeyError, TypeError) as error:
        fallos.append("B transicion mal formada: %s" % error)

    for fila in recibo.get("parte_c_optimo", []):
        try:
            if not fila["seguro"]:
                continue
            recalculado = optimo_coste(fila["p"], fila["B"])
            if fila["curva"] != recalculado["curva"]:
                fallos.append("C/%s B=%d: curva no recomputa"
                              % (fila["cuerpo"], fila["B"]))
            if fila["w_optimo"] != recalculado["w_optimo"]:
                fallos.append("C/%s B=%d: w* no recomputa"
                              % (fila["cuerpo"], fila["B"]))
            if fila["coste_optimo"] != recalculado["coste_optimo"]:
                fallos.append("C/%s B=%d: coste* no recomputa"
                              % (fila["cuerpo"], fila["B"]))
            if fila["w_optimo"] > fila["w_ff"]:
                fallos.append("C/%s B=%d: w* fuera del rango solido"
                              % (fila["cuerpo"], fila["B"]))
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("C fila mal formada: %s" % error)
    return fallos


def _tabla(recibo):
    print("PARTE A: jacobiano R1CS compilado")
    print("%-12s %4s %3s %7s %8s %6s %8s"
          % ("variante", "w", "m", "n_vars", "restr", "k_int", "nota"))
    for fila in recibo["parte_a_jacobiano"]["variantes"]:
        print("%-12s %4d %3d %7d %8d %6d %8s"
              % (fila["cuerpo"], fila["w"], fila["m"],
                 fila["n_vars"], fila["n_restricciones"], fila["k_int"],
                 "C4" if fila["matriz_identica_a_solido"] else ""))
    print("PARTE A: falsificadores en ambos modelos")
    print("%-10s %5s %5s %8s %8s %8s"
          % ("codigo", "w", "m", "global_s", "global_c", "exacto"))
    for fila in recibo["parte_a_jacobiano"]["falsificadores"]:
        print("%-10s %5d %5d %8s %8s %8s"
              % (fila["codigo"], fila["w"], fila["m"],
                 fila["aceptado_global_sin_condicion"],
                 fila["aceptado_global_con_condicion"],
                 fila["aceptado_exacto"]))
    print("PARTE B: profundidad de acumulacion")
    print("%-12s %4s %3s %7s %12s %12s"
          % ("cuerpo", "w", "m", "t_max", "E(t_max)<p", "E(t_max+1)<p"))
    for fila in recibo["parte_b_acumulacion"]["campos"]:
        print("%-12s %4d %3d %7d %12s %12s"
              % (fila["cuerpo"], fila["w"], fila["m"], fila["t_max"],
                 fila["E_ff_tmax_menor_p"],
                 fila["E_ff_tmax_mas_1_menor_p"]))
    trans = recibo["parte_b_acumulacion"]["transicion_goldilocks"]
    print("Goldilocks: W_max(t_max=%d) < p: %s; W_max(t_max+1) < p: %s"
          % (trans["t_max"], trans["anchos"][0]["W_max_menor_p"],
             trans["anchos"][1]["W_max_menor_p"]))
    fals = trans["falsificador_global_t1"]
    print("Falsificador global t=1: S=p %s, global=%s, exacto=%s"
          % (fals["S_es_p"], fals["aceptado_global"], fals["aceptado_exacto"]))
    print("PARTE C: optimo de coste R1CS")
    print("%-12s %4s %5s %7s %7s %9s %8s"
          % ("cuerpo", "B", "w_ff", "w*", "coste*", "coste_ff", "ahorro"))
    for fila in recibo["parte_c_optimo"]:
        if not fila["seguro"]:
            continue
        print("%-12s %4d %5d %7d %7d %9d %8d"
              % (fila["cuerpo"], fila["B"], fila["w_ff"],
                 fila["w_optimo"], fila["coste_optimo"],
                 fila["coste_ff"], fila["ahorro"]))


def main(argv):
    parser = argparse.ArgumentParser(
        description="H_ZK_PORT_8: R1CS, lote y optimo foreign-field")
    grupo = parser.add_mutually_exclusive_group(required=True)
    grupo.add_argument("--emitir", action="store_true",
                       help="escribe el recibo determinista")
    grupo.add_argument("--check", action="store_true",
                       help="verifica el recibo existente")
    parser.add_argument("--ruta", default=RUTA_RECIBO,
                        help="ruta del recibo JSON")
    args = parser.parse_args(argv)

    if args.emitir:
        recibo = construir_recibo()
        with open(args.ruta, "w", encoding="utf-8") as f:
            json.dump(recibo, f, indent=2, sort_keys=True,
                      ensure_ascii=False)
            f.write("\n")
        print("RC 0: recibo H_ZK_PORT_8 emitido en %s" % args.ruta)
        print("sha256: %s" % recibo["sha256"])
        return 0

    try:
        with open(args.ruta, "r", encoding="utf-8") as f:
            recibo = json.load(f)
    except (OSError, ValueError):
        print("RC 1: no se pudo leer %s" % args.ruta)
        return 1
    fallos = verificar_recibo(recibo)
    if fallos:
        print("RC 1: recibo H_ZK_PORT_8 invalido")
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1
    _tabla(recibo)
    print("RC 0: H_ZK_PORT_8 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
