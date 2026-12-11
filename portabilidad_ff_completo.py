#!/usr/bin/env python3
"""H_ZK_PORT_7: condiciones necesarias y suficientes de solidez foreign-field.

Modelo
------
La reduccion modular foreign-field A*B = Q*M + R con limbs de w bits se
verifica en R1CS sobre el cuerpo primo F_p (p = cuerpo huesped) mediante
la identidad polinomica

    A*B - Q*M - R = 0

por coeficientes. Para el coeficiente de grado k (0 <= k <= 2m-2) se define

    D_k = P_k - QM_k - R_k,
    P_k = sum_(i+j=k) A_i B_j,   QM_k = sum_(i+j=k) Q_i M_j,

con R_k el limb de R para k < m y R_k = 0 para k >= m. El acarreo K_k
(entero) satisface la ecuacion exacta

    D_k + K_(k-1) = K_k 2^w + O_k,     O_k in [0, 2^w),  K_(-1) = 0,

donde O_k es el limb de salida. El sistema tiene por tanto dos capas:

  * capa de campo (lo que R1CS comprueba de forma nativa, modulo p): las
    congruencias D_k + K_(k-1) - K_k 2^w == 0 (mod p) y la identidad global
    sum_k D_k 2^(kw) == 0 (mod p);
  * capa entera (lo que se necesita para que "modulo p" sea "sobre Z"):
    las cuatro condiciones (C1)-(C4).

Condiciones (necesarias y suficientes de solidez entera)
-------------------------------------------------------
(C1) Inyectividad por coeficiente: E_ff(m,w) = 2 m L^2 + L < p con
     L = 2^w - 1. El intervalo de D_k tiene anchura E_ff; al ser < p, la
     residencia modulo p determina D_k sin ambiguedad.
(C2) Rango de acarreo sin envoltura: offset = -K_min y K_k in [K_min, K_max]
     con rango = K_max - K_min < p. Ademas la cota de unicidad de acarreo
     rango * 2^w + (2^w - 1) < p (que C1 implica en estos cuerpos) fija el
     acarreo entero: no hay envoltura de un acarreo negativo a p - |K_k|.
(C3) Frontera cerrada: K_(-1) = 0 y K_final = K_(n-1) = 0 (k_int = 1). Con
     (C1)+(C2) cada D_k es igual a K_k 2^w - K_(k-1) en Z; multiplicando por
     2^(kw) y sumando, la suma telescopa a K_final 2^(nw) - K_(-1) = 0, luego
     A*B - Q*M - R = 0 en Z.
(C4) Canonico: 0 <= R < M. Elimina la ambiguedad (Q,R) <-> (Q-1, R+M).

Si (C1) ^ (C2) ^ (C3) ^ (C4) entonces (Q,R) = (A*B // M, A*B % M) es unico y
el sistema R1CS no admite testigos falsos. Si se omite cualquiera de las
cuatro, existe un testigo falsificador explicito (Parte B).

Solo int/Fraction implicito, cero float, sin reloj ni red.
"""

import argparse
import json
import os
import sys

from portabilidad_foreign_field import E_ff, cotas_acarreo
from portabilidad_multilimb import sha256_canonico

RAIZ = os.path.dirname(os.path.abspath(__file__))
RUTA_RECIBO = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_FF_COMPLETO.json")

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

#: Configuracion de referencia de la Parte A: (cuerpo, p, w, m) en w_ff.
CASOS_SUFICIENCIA = (
    ("M31", M31, 12, 22),
    ("BabyBear", BABYBEAR, 12, 22),
    ("Goldilocks", GOLDILOCKS, 29, 9),
    ("BN254", BN254, 125, 3),
    ("BLS12-381", BLS12_381, 126, 3),
)

CODIGOS = {
    "C1": "FALLA_C1",
    "C2": "FALLA_C2",
    "C3": "FALLA_C3",
    "C4": "FALLA_C4",
}


def _entero(valor):
    if isinstance(valor, bool) or not isinstance(valor, int):
        raise TypeError("se requiere int exacto")
    return valor


def digestos(x, w, m):
    """m digitos base 2^w de x (little-endian). x debe caber."""
    x = _entero(x)
    w = _entero(w)
    m = _entero(m)
    if x < 0:
        raise ValueError("x debe ser >= 0")
    if x >= (1 << (w * m)):
        raise ValueError("x no cabe en m palabras de w bits")
    mascara = (1 << w) - 1
    return [(x >> (j * w)) & mascara for j in range(m)]


def valor(limbs, w):
    """Valor entero de una lista de limbs base 2^w."""
    return sum(limb << (j * w) for j, limb in enumerate(limbs))


def _coeficientes(A, B, Q, R, m_limbs, w, m):
    """Coeficientes D_k = P_k - QM_k - R_k del polinomio A*B - Q*M - R."""
    n = 2 * m - 1
    ab = [0] * n
    qm = [0] * n
    for i in range(m):
        for j in range(m):
            ab[i + j] += A[i] * B[j]
            qm[i + j] += Q[i] * m_limbs[j]
    r_limbs = R + [0] * (m - 1)
    return [ab[k] - qm[k] - r_limbs[k] for k in range(n)], ab, qm


def _carry_exacto(D, w):
    """Cadena de acarreo euclidea: D_k + K_(k-1) = K_k 2^w + O_k, O_k en rango."""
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
    """Solucion de acarreo modulo p: K_k = (D_k + K_(k-1)) * 2^(-w) mod p."""
    base = 1 << w
    inv = pow(base, -1, p)
    carry = 0
    carries = []
    for coeficiente in D:
        carry = ((coeficiente + carry) * inv) % p
        carries.append(carry)
    return carries


def _exacto(D, K, w):
    """True si D_k + K_(k-1) = K_k 2^w para todo k (K_(-1) = 0)."""
    base = 1 << w
    prev = 0
    for k in range(len(D)):
        if D[k] + prev != K[k] * base:
            return False
        prev = K[k]
    return True


def _cota_unicidad_acarreo(p, m, w):
    """Cota rango*2^w + (2^w - 1) < p que fija el acarreo entero."""
    cotas = cotas_acarreo(p, m, w)
    cota = cotas["rango"] * (1 << w) + ((1 << w) - 1)
    return cota, cota < p


def acepta(p, w, m, m_limbs, A, B, Q, R, K, c1, c2, c3, c4):
    """Predicado de aceptacion R1CS (modelo de campo) de un testigo.

    Capa de campo: limbns en rango y ecuacion global S == 0 (mod p).
    Cada Ci activada impone su condicion de solidez entera.
    Devuelve el dictamen y la lista de fallos.
    """
    p = _entero(p)
    w = _entero(w)
    m = _entero(m)
    base = 1 << w
    n = 2 * m - 1
    fallos = []
    limbs_ok = (all(0 <= x < base for x in A + B + Q + R)
                and all(0 <= x < base for x in m_limbs))
    if not limbs_ok:
        fallos.append("limbs_fuera_de_rango")
    if len(K) != n:
        fallos.append("longitud_carreo")
    S = (valor(A, w) * valor(B, w)
         - valor(Q, w) * valor(m_limbs, w)
         - valor(R, w))
    if S % p != 0:
        fallos.append("ecuacion_campo")
    if c1 and not (E_ff(m, w) < p):
        fallos.append(CODIGOS["C1"])
    if c2:
        cotas = cotas_acarreo(p, m, w)
        if not all(cotas["K_min"] <= x <= cotas["K_max"] for x in K):
            fallos.append(CODIGOS["C2"])
    if c3 and K[-1] != 0:
        fallos.append(CODIGOS["C3"])
    if c4 and not (0 <= valor(R, w) < valor(m_limbs, w)):
        fallos.append(CODIGOS["C4"])
    return {
        "aceptado": not fallos,
        "fallos": fallos,
        "S": S,
        "S_mod_p": S % p,
        "S_no_nulo": S != 0,
    }


def testigo_exacto(a_int, b_int, w, m, m_limbs):
    """Testigo verdadero Q = A*B // M, R = A*B % M con acarreo euclideo."""
    w = _entero(w)
    m = _entero(m)
    m_val = valor(m_limbs, w)
    A = digestos(a_int, w, m)
    B = digestos(b_int, w, m)
    producto = a_int * b_int
    q_int = producto // m_val
    r_int = producto % m_val
    Q = digestos(q_int, w, m)
    R = digestos(r_int, w, m)
    D, ab, qm = _coeficientes(A, B, Q, R, m_limbs, w, m)
    outs, K = _carry_exacto(D, w)
    n = 2 * m - 1
    S = sum(D[k] << (k * w) for k in range(n))
    exacto = _exacto(D, K, w)
    telescopio = K[-1] * (1 << (n * w))
    cotas = cotas_acarreo(m_val, m, w)
    return {
        "A_int": a_int,
        "B_int": b_int,
        "Q_int": q_int,
        "R_int": r_int,
        "A": A,
        "B": B,
        "Q": Q,
        "R": R,
        "D": D,
        "K": K,
        "outs": outs,
        "S": S,
        "S_cero": S == 0,
        "exacto_por_coeficiente": exacto,
        "carry_final": K[-1],
        "carry_final_cero": K[-1] == 0,
        "carries_en_rango": all(
            cotas["K_min"] <= x <= cotas["K_max"] for x in K),
        "R_canonico": 0 <= r_int < m_val,
        "Q_exacto": q_int == producto // m_val,
        "R_exacto": r_int == producto % m_val,
        "telescopio_cero": telescopio == 0,
        "suma_reconstruye": valor(outs, w) == S,
    }


def _testigo_valido_bajo_cuatro(t, p, w, m, m_limbs):
    """El testigo exacto es aceptado con las cuatro condiciones activas."""
    return acepta(p, w, m, m_limbs, t["A"], t["B"], t["Q"], t["R"],
                  t["K"], True, True, True, True)


def _perturbaciones(t, p, w, m, m_limbs):
    """Busca colisiones: variaciones de Q, R, limbs y acarreos deben fallar."""
    base = 1 << w
    n = 2 * m - 1
    m_val = valor(m_limbs, w)
    probadas = 0
    colisiones = []

    # (Q-1, R+M): mantiene A*B - Q*M - R = 0 en Z pero R+M >= M viola C4.
    if t["Q_int"] - 1 >= 0 and t["R_int"] + m_val < (1 << (w * m)):
        probadas += 1
        Q2 = digestos(t["Q_int"] - 1, w, m)
        R2 = digestos(t["R_int"] + m_val, w, m)
        ver = acepta(p, w, m, m_limbs, t["A"], t["B"], Q2, R2,
                     t["K"], True, True, True, True)
        if ver["aceptado"]:
            colisiones.append("Q-1,R+M aceptado")

    # (Q+1, R-M): R < M hace R-M < 0, no representable y no canonico.
    probadas += 1
    if t["R_int"] - m_val >= 0:
        Q3 = digestos(t["Q_int"] + 1, w, m)
        R3 = digestos(t["R_int"] - m_val, w, m)
        ver = acepta(p, w, m, m_limbs, t["A"], t["B"], Q3, R3,
                     t["K"], True, True, True, True)
        if ver["aceptado"]:
            colisiones.append("Q+1,R-M aceptado")

    # Perturbacion de un limb de A: rompe la igualdad entera.
    probadas += 1
    A2 = list(t["A"])
    if A2[0] + 1 < base:
        A2[0] += 1
        D2, _, _ = _coeficientes(A2, t["B"], t["Q"], t["R"],
                                 m_limbs, w, m)
        if _exacto(D2, t["K"], w):
            colisiones.append("perturbacion de A aceptada")

    # Perturbacion de un acarreo: rompe la ecuacion por coeficiente.
    probadas += 1
    K2 = list(t["K"])
    K2[0] += 1
    if _exacto(t["D"], K2, w):
        colisiones.append("perturbacion de acarreo aceptada")

    return {"probadas": probadas, "colisiones": colisiones}


def certificar_suficiencia(nombre, p, w, m):
    """Parte A: suficiencia (C1)^(C2)^(C3)^(C4) => unicidad entera."""
    m_limbs = digestos(M_EXTERNO, w, m)
    e_ff = E_ff(m, w)
    cotas = cotas_acarreo(p, m, w)
    cota_unicidad, unicidad_ok = _cota_unicidad_acarreo(p, m, w)
    c1 = e_ff < p
    c2 = cotas["rango"] < p
    c1c2_unicidad = c1 and c2 and unicidad_ok

    instancias_src = (
        ((1 << (w * m)) - 1, M_EXTERNO),
        (M_EXTERNO, 1),
        (M_EXTERNO - 1, M_EXTERNO - 1),
        (1, 1),
    )
    instancias = []
    colisiones_total = 0
    for a_int, b_int in instancias_src:
        t = testigo_exacto(a_int, b_int, w, m, m_limbs)
        ver = _testigo_valido_bajo_cuatro(t, p, w, m, m_limbs)
        pert = _perturbaciones(t, p, w, m, m_limbs)
        colisiones_total += len(pert["colisiones"])
        instancias.append({
            "A_int": a_int,
            "B_int": b_int,
            "Q_int": t["Q_int"],
            "R_int": t["R_int"],
            "S_cero": t["S_cero"],
            "exacto_por_coeficiente": t["exacto_por_coeficiente"],
            "carry_final_cero": t["carry_final_cero"],
            "carries_en_rango": t["carries_en_rango"],
            "R_canonico": t["R_canonico"],
            "telescopio_cero": t["telescopio_cero"],
            "suma_reconstruye": t["suma_reconstruye"],
            "aceptado_cuatro": ver["aceptado"],
            "perturbaciones_probadas": pert["probadas"],
            "colisiones": pert["colisiones"],
        })

    return {
        "cuerpo": nombre,
        "p": p,
        "p_hex": hex(p),
        "w": w,
        "m": m,
        "E_ff": e_ff,
        "E_ff_menor_p": c1,
        "K_min": cotas["K_min"],
        "K_max": cotas["K_max"],
        "rango": cotas["rango"],
        "offset": cotas["offset"],
        "rango_menor_p": c2,
        "cota_unicidad_acarreo": cota_unicidad,
        "cota_unicidad_menor_p": unicidad_ok,
        "condiciones_activas": {
            "C1": c1, "C2": c2, "C3": True, "C4": True,
        },
        "c1c2_fijan_acarreo_exacto": c1c2_unicidad,
        "instancias": instancias,
        "colisiones_encontradas": colisiones_total,
    }


def _resumen_limbs(limbs, w, limite=6):
    v = valor(limbs, w)
    return {
        "n_limbs": len(limbs),
        "valor": v,
        "valor_hex": hex(v),
        "limbs_prefijo": limbs[:limite],
    }


def falsificador_c1():
    """FALLA_C1_COEF: Goldilocks w=30, m=9, acarreo cerrado y R<M.

    A=1, B=M, Q=0, R=M-p: S = A*B - Q*M - R = p != 0. Con acarreo euclideo
    K_final=0 y K en rango, R<M. Solo C1 falla (E_ff(9,30) >= p): el pliegue
    local de un coeficiente produce un R falso.
    """
    p = GOLDILOCKS
    w = 30
    m = 9
    m_limbs = digestos(M_EXTERNO, w, m)
    A_int, B_int, Q_int, R_int = 1, M_EXTERNO, 0, M_EXTERNO - p
    A = digestos(A_int, w, m)
    B = digestos(B_int, w, m)
    Q = digestos(Q_int, w, m)
    R = digestos(R_int, w, m)
    D, _, _ = _coeficientes(A, B, Q, R, m_limbs, w, m)
    outs, K = _carry_exacto(D, w)
    S = sum(D[k] << (k * w) for k in range(len(D)))
    sin = acepta(p, w, m, m_limbs, A, B, Q, R, K, False, True, True, True)
    con = acepta(p, w, m, m_limbs, A, B, Q, R, K, True, True, True, True)
    return {
        "codigo": CODIGOS["C1"],
        "cuerpo": "Goldilocks",
        "p": p,
        "w": w,
        "m": m,
        "A": A_int,
        "B": B_int,
        "Q": Q_int,
        "R": R_int,
        "carry_mode": "euclideo",
        "carry_final": K[-1],
        "E_ff": E_ff(m, w),
        "E_ff_menor_p": E_ff(m, w) < p,
        "S": S,
        "S_es_p": S == p,
        "statement_falso": (A_int * B_int - Q_int * M_EXTERNO
                            - R_int) != 0,
        "R_menor_M": R_int < M_EXTERNO,
        "aceptado_sin_C1": sin["aceptado"],
        "fallos_sin_C1": sin["fallos"],
        "aceptado_con_C1": con["aceptado"],
        "fallos_con_C1": con["fallos"],
        "publico_A": _resumen_limbs(A, w),
        "publico_B": _resumen_limbs(B, w),
    }


def _testigo_modp_negativo():
    """Publico A=B=Q=0, R=p (S=-p) junto con su cadena de acarreo modulo p."""
    p = GOLDILOCKS
    w = 29
    m = 9
    m_limbs = digestos(M_EXTERNO, w, m)
    A = [0] * m
    B = [0] * m
    Q = [0] * m
    R = digestos(p, w, m)
    D, _, _ = _coeficientes(A, B, Q, R, m_limbs, w, m)
    K_modp = _carry_modp(D, w, p)
    outs_e, K_euc = _carry_exacto(D, w)
    return {
        "p": p, "w": w, "m": m, "m_limbs": m_limbs,
        "A": A, "B": B, "Q": Q, "R": R, "D": D,
        "K_modp": K_modp, "K_euc": K_euc, "outs_euc": outs_e,
    }


def falsificador_c2():
    """FALLA_C2_CARRY_WRAP: Goldilocks w=29, m=9, mismo publico que C3.

    Publico A=B=Q=0, R=p (S=-p). Se usa la cadena de acarreo modulo p: fija
    K_final=0, pero algun K_k = p-|K| queda fuera de [K_min,K_max]. Sin
    offset, ese acarreo negativo "envuelve" y pasa; C1, C3 y C4 se cumplen.
    """
    t = _testigo_modp_negativo()
    p, w, m, m_limbs = t["p"], t["w"], t["m"], t["m_limbs"]
    K = t["K_modp"]
    sin = acepta(p, w, m, m_limbs, t["A"], t["B"], t["Q"], t["R"],
                 K, True, False, True, True)
    con = acepta(p, w, m, m_limbs, t["A"], t["B"], t["Q"], t["R"],
                 K, True, True, True, True)
    cotas = cotas_acarreo(p, m, w)
    fuera_rango = [x for x in K
                   if not (cotas["K_min"] <= x <= cotas["K_max"])]
    return {
        "codigo": CODIGOS["C2"],
        "cuerpo": "Goldilocks",
        "p": p,
        "w": w,
        "m": m,
        "A": 0, "B": 0, "Q": 0, "R": p,
        "carry_mode": "modp",
        "carry_final": K[-1],
        "K_min": cotas["K_min"],
        "K_max": cotas["K_max"],
        "carries_fuera_rango": len(fuera_rango),
        "ejemplo_fuera_rango_hex": hex(fuera_rango[0]) if fuera_rango else None,
        "S": sin["S"],
        "S_es_menos_p": sin["S"] == -p,
        "statement_falso": True,
        "R_menor_M": p < M_EXTERNO,
        "aceptado_sin_C2": sin["aceptado"],
        "fallos_sin_C2": sin["fallos"],
        "aceptado_con_C2": con["aceptado"],
        "fallos_con_C2": con["fallos"],
    }


def falsificador_c3():
    """FALLA_C3_CARRY_ABIERTO: Goldilocks w=29, m=9, mismo publico que C2.

    Publico A=B=Q=0, R=p (S=-p) con acarreo euclideo: K_final=-1. En rango y
    con C1/C2/C4 satisfechas, pero sin fijar K_final=0 (k_int=0) el testigo
    K_final=-1, R=p se acepta. Reproduce el testigo de H_ZK_PORT_6.
    """
    t = _testigo_modp_negativo()
    p, w, m, m_limbs = t["p"], t["w"], t["m"], t["m_limbs"]
    K = t["K_euc"]
    sin = acepta(p, w, m, m_limbs, t["A"], t["B"], t["Q"], t["R"],
                 K, True, True, False, True)
    con = acepta(p, w, m, m_limbs, t["A"], t["B"], t["Q"], t["R"],
                 K, True, True, True, True)
    return {
        "codigo": CODIGOS["C3"],
        "cuerpo": "Goldilocks",
        "p": p,
        "w": w,
        "m": m,
        "A": 0, "B": 0, "Q": 0, "R": p,
        "carry_mode": "euclideo",
        "carry_final": K[-1],
        "S": sin["S"],
        "S_es_menos_p": sin["S"] == -p,
        "statement_falso": True,
        "R_menor_M": p < M_EXTERNO,
        "aceptado_sin_C3": sin["aceptado"],
        "fallos_sin_C3": sin["fallos"],
        "aceptado_con_C3": con["aceptado"],
        "fallos_con_C3": con["fallos"],
    }


def falsificador_c4():
    """FALLA_C4_RESIDUO_NO_CANONICO: Goldilocks w=29, m=9.

    A=M, B=1: el par canonico es (Q=1, R=0). El par (Q=0, R=M) satisface
    A*B = Q*M + R en Z (S=0), con acarreo cerrado y en rango, pero R=M no es
    canonico. Sin C4 ambos pares se aceptan: la unicidad (Q,R) falla.
    """
    p = GOLDILOCKS
    w = 29
    m = 9
    m_limbs = digestos(M_EXTERNO, w, m)
    base = 1 << w

    def _witness(q_int, r_int):
        A = digestos(M_EXTERNO, w, m)
        B = digestos(1, w, m)
        Q = digestos(q_int, w, m)
        R = digestos(r_int, w, m)
        D, _, _ = _coeficientes(A, B, Q, R, m_limbs, w, m)
        outs, K = _carry_exacto(D, w)
        S = sum(D[k] << (k * w) for k in range(len(D)))
        return A, B, Q, R, K, S

    A, B, Q_t, R_t, K_t, S_t = _witness(1, 0)      # canonico
    _, _, Q_a, R_a, K_a, S_a = _witness(0, M_EXTERNO)  # alternativo
    sin = acepta(p, w, m, m_limbs, A, B, Q_a, R_a, K_a,
                 True, True, True, False)
    con = acepta(p, w, m, m_limbs, A, B, Q_a, R_a, K_a,
                 True, True, True, True)
    canon = acepta(p, w, m, m_limbs, A, B, Q_t, R_t, K_t,
                   True, True, True, False)
    return {
        "codigo": CODIGOS["C4"],
        "cuerpo": "Goldilocks",
        "p": p,
        "w": w,
        "m": m,
        "A": M_EXTERNO,
        "B": 1,
        "Q_canonico": 1,
        "R_canonico": 0,
        "Q_alternativo": 0,
        "R_alternativo": M_EXTERNO,
        "carry_mode": "euclideo",
        "S_canonico": S_t,
        "S_alternativo": S_a,
        "ambos_S_cero": S_t == 0 and S_a == 0,
        "statement_ambos_validos": True,
        "R_alternativo_menor_M": M_EXTERNO < M_EXTERNO,
        "aceptado_alternativo_sin_C4": sin["aceptado"],
        "aceptado_canonico_sin_C4": canon["aceptado"],
        "aceptado_alternativo_con_C4": con["aceptado"],
        "fallos_con_C4": con["fallos"],
        "no_unicidad_sin_C4": sin["aceptado"] and canon["aceptado"],
    }


def auditar_contrato_ff(cuerpo, B, w, m, c1, c2, c3, c4):
    """Parte C: clasifica una configuracion foreign-field.

    Emite ``SOLIDO_EN_Z`` si (C1)^(C2)^(C3)^(C4); en otro caso la lista
    exacta de codigos ``FALLA_C*`` de las condiciones no satisfechas.
    """
    p = dict(CUERPOS)[cuerpo]
    e_ff = E_ff(m, w)
    cotas = cotas_acarreo(p, m, w)
    cota_unicidad, unicidad_ok = _cota_unicidad_acarreo(p, m, w)
    codigos = []
    if not c1:
        codigos.append(CODIGOS["C1"])
    if not c2:
        codigos.append(CODIGOS["C2"])
    if not c3:
        codigos.append(CODIGOS["C3"])
    if not c4:
        codigos.append(CODIGOS["C4"])
    return {
        "cuerpo": cuerpo,
        "B": B,
        "w": w,
        "m": m,
        "condiciones": {"C1": c1, "C2": c2, "C3": c3, "C4": c4},
        "E_ff": e_ff,
        "E_ff_menor_p": e_ff < p,
        "rango": cotas["rango"],
        "rango_menor_p": cotas["rango"] < p,
        "cota_unicidad_menor_p": unicidad_ok,
        "coherente_C1": c1 == (e_ff < p),
        "coherente_C2": c2 == (cotas["rango"] < p),
        "clasificacion": "SOLIDO_EN_Z" if not codigos else "INSEGURO",
        "codigos": codigos,
    }


def construir_recibo():
    parte_a = [certificar_suficiencia(*caso) for caso in CASOS_SUFICIENCIA]
    parte_b = [falsificador_c1(), falsificador_c2(),
               falsificador_c3(), falsificador_c4()]

    auditoria = []
    for nombre, p, w, m in CASOS_SUFICIENCIA:
        auditoria.append(auditar_contrato_ff(
            nombre, B_OBJETIVO, w, m, True, True, True, True))
    for caso in parte_b:
        codigos = [caso["codigo"]]
        flags = {
            "C1": codigos != [CODIGOS["C1"]],
            "C2": codigos != [CODIGOS["C2"]],
            "C3": codigos != [CODIGOS["C3"]],
            "C4": codigos != [CODIGOS["C4"]],
        }
        auditoria.append(auditar_contrato_ff(
            caso["cuerpo"], B_OBJETIVO, caso["w"], caso["m"],
            flags["C1"], flags["C2"], flags["C3"], flags["C4"]))

    recibo = {
        "esquema": "auditoria-circuitos-fp/h-zk-port-7",
        "version": "1.0.0",
        "teorema": {
            "C1_inyectividad":
                "E_ff(m,w) = 2mL^2 + L < p: el intervalo de cada D_k tiene "
                "anchura < p, la residencia modulo p determina D_k.",
            "C2_rango_acarreo":
                "offset = -K_min, K_k in [K_min,K_max] y rango < p; ademas "
                "rango*2^w + (2^w-1) < p fija el acarreo entero sin envoltura.",
            "C3_frontera_cerrada":
                "K_(-1) = K_final = 0 (k_int=1): la suma por coeficientes "
                "telescopa a K_final 2^(nw) - K_(-1) = 0, luego A*B-Q*M-R=0 "
                "en Z.",
            "C4_residuo_canonico":
                "0 <= R < M elimina la ambiguedad (Q,R) <-> (Q-1,R+M).",
            "suficiencia":
                "(C1)^(C2)^(C3)^(C4) => (Q,R) = (A*B//M, A*B%M) unico; "
                "el sistema R1CS no admite testigos falsos.",
            "necesidad":
                "Omitir cualquiera de C1..C4 admite un testigo falsificador "
                "explicito (Parte B).",
            "modelo":
                "k_int=1; M publico; limbs de A,B,Q,R en [0,2^w-1]; "
                "acarreo K en [K_min,K_max] con offset.",
        },
        "parte_a_suficiencia": parte_a,
        "parte_b_independencia": parte_b,
        "parte_c_auditor": auditoria,
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo):
    """Recomputa cada bloque del recibo y compara con el original."""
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
    # Verificacion semantica independiente de la Parte A.
    for fila in recibo.get("parte_a_suficiencia", []):
        try:
            if not fila["E_ff_menor_p"]:
                fallos.append("A/%s: E_ff no es < p" % fila["cuerpo"])
            if not fila["rango_menor_p"]:
                fallos.append("A/%s: rango no es < p" % fila["cuerpo"])
            if not fila["cota_unicidad_menor_p"]:
                fallos.append("A/%s: cota de unicidad no es < p"
                              % fila["cuerpo"])
            if fila["colisiones_encontradas"] != 0:
                fallos.append("A/%s: hay colisiones" % fila["cuerpo"])
            for inst in fila["instancias"]:
                for campo in ("S_cero", "exacto_por_coeficiente",
                              "carry_final_cero", "carries_en_rango",
                              "R_canonico", "telescopio_cero",
                              "suma_reconstruye", "aceptado_cuatro"):
                    if not inst[campo]:
                        fallos.append("A/%s instancia: %s falso"
                                      % (fila["cuerpo"], campo))
                if inst["colisiones"]:
                    fallos.append("A/%s instancia: perturbacion aceptada"
                                  % fila["cuerpo"])
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("A fila mal formada: %s" % error)
    # Verificacion semantica de la Parte B.
    for caso in recibo.get("parte_b_independencia", []):
        try:
            codigo = caso["codigo"]
            if codigo == CODIGOS["C4"]:
                if not caso["aceptado_alternativo_sin_C4"]:
                    fallos.append("FALLA_C4: testigo alternativo no aceptado "
                                  "sin C4")
                if caso["aceptado_alternativo_con_C4"]:
                    fallos.append("FALLA_C4: testigo alternativo sobrevive "
                                  "con C4")
                if not caso["no_unicidad_sin_C4"]:
                    fallos.append("FALLA_C4: no se reproduce la no unicidad")
            else:
                etiqueta = {"FALLA_C1": "sin_C1", "FALLA_C2": "sin_C2",
                            "FALLA_C3": "sin_C3"}[codigo]
                con = {"FALLA_C1": "con_C1", "FALLA_C2": "con_C2",
                       "FALLA_C3": "con_C3"}[codigo]
                if not caso["aceptado_" + etiqueta]:
                    fallos.append("%s: el testigo no se acepta sin su "
                                  "condicion" % codigo)
                if caso["aceptado_" + con]:
                    fallos.append("%s: el testigo sobrevive con su condicion"
                                  % codigo)
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("B fila mal formada: %s" % error)
    # Verificacion semantica de la Parte C.
    clasif_esperada = ["SOLIDO_EN_Z"] * len(CASOS_SUFICIENCIA)
    clasif_esperada += [c["codigo"] for c in
                        recibo.get("parte_b_independencia", [])]
    for fila, esperado_c in zip(recibo.get("parte_c_auditor", []),
                                clasif_esperada):
        if esperado_c == "SOLIDO_EN_Z":
            if fila["clasificacion"] != "SOLIDO_EN_Z" or fila["codigos"]:
                fallos.append("C/%s: deberia ser SOLIDO_EN_Z" % fila["cuerpo"])
        else:
            if fila["codigos"] != [esperado_c]:
                fallos.append("C/%s: codigos %r != %r"
                              % (fila["cuerpo"], fila["codigos"],
                                 [esperado_c]))
    return fallos


def _tabla(recibo):
    print("PARTE A: suficiencia (C1)^(C2)^(C3)^(C4) => unicidad")
    print("%-11s %4s %3s %5s %5s %5s %5s %10s %10s"
          % ("cuerpo", "w", "m", "E<p", "r<p", "uniq", "S=0",
             "colisiones", "exacto"))
    for fila in recibo["parte_a_suficiencia"]:
        exacto = all(i["exacto_por_coeficiente"] for i in fila["instancias"])
        print("%-11s %4d %3d %5s %5s %5s %5s %10d %10s"
              % (fila["cuerpo"], fila["w"], fila["m"],
                 fila["E_ff_menor_p"], fila["rango_menor_p"],
                 fila["cota_unicidad_menor_p"],
                 all(i["S_cero"] for i in fila["instancias"]),
                 fila["colisiones_encontradas"], exacto))
    print("PARTE B: independencia (un testigo por condicion omitida)")
    print("%-12s %-11s %4s %3s %7s %5s %5s %8s"
          % ("codigo", "cuerpo", "w", "m", "S", "sin", "con", "falso"))
    for caso in recibo["parte_b_independencia"]:
        codigo = caso["codigo"]
        if codigo == CODIGOS["C4"]:
            sin_val = caso["aceptado_alternativo_sin_C4"]
            con_val = caso["aceptado_alternativo_con_C4"]
            falso = caso["no_unicidad_sin_C4"]
            S_txt = "%d/%d" % (caso["S_canonico"], caso["S_alternativo"])
        else:
            sin_k = {"FALLA_C1": "sin_C1", "FALLA_C2": "sin_C2",
                     "FALLA_C3": "sin_C3"}[codigo]
            con_k = {"FALLA_C1": "con_C1", "FALLA_C2": "con_C2",
                     "FALLA_C3": "con_C3"}[codigo]
            sin_val = caso["aceptado_" + sin_k]
            con_val = caso["aceptado_" + con_k]
            falso = caso.get("statement_falso", False)
            S_txt = str(caso["S"])[:7]
        print("%-12s %-11s %4d %3d %9s %5s %5s %8s"
              % (codigo, caso["cuerpo"], caso["w"], caso["m"],
                 S_txt, sin_val, con_val, falso))
    print("PARTE C: auditor")
    print("%-11s %4s %3s %-12s %-30s"
          % ("cuerpo", "w", "m", "clasificacion", "codigos"))
    for fila in recibo["parte_c_auditor"]:
        print("%-11s %4d %3d %-12s %-30s"
              % (fila["cuerpo"], fila["w"], fila["m"],
                 fila["clasificacion"], ",".join(fila["codigos"]) or "-"))


def main(argv):
    parser = argparse.ArgumentParser(
        description="H_ZK_PORT_7: solidez entera foreign-field completa")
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
        print("RC 0: recibo H_ZK_PORT_7 emitido en %s" % args.ruta)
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
        print("RC 1: recibo H_ZK_PORT_7 invalido")
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1
    _tabla(recibo)
    print("RC 0: H_ZK_PORT_7 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
