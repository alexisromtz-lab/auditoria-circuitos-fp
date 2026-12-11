#!/usr/bin/env python3
"""H_ZK_PORT_11: cascada de acarreos M1 y absorcion M2 en foreign-field.

H_ZK_PORT_10 midio el umbral del salto positivo ``t_jump`` y probo que el
patron *simple* (un solo ``delta_K = c`` y descarga en el limb siguiente)
no es realizable porque exige ``R'_{k0+1} = c > L``.  Este modulo cierra
ese hueco con la cascada de acarreos:

    delta_K[k0]     = c
    delta_K[k0+j]   = c_j          (j = 1..r-1)
    delta_K[k0+r]   = 0
    delta_R[k0]     = p mod 2^w
    delta_R[k0+j]   = c_{j-1}      (j = 1..r)

donde ``c = floor(p/2^w)`` y ``c_0,..,c_{r-1}`` son sus digitos base
``2^w``.  Todos los ``delta_R`` son digitos, luego caben en ``[0,L]``; la
cascada solo necesita ``k0 + r < m`` (ventana de limbs R) y
``K_max(t) >= c`` (rango global del acarreo).  Para Goldilocks
``w=29, m=9, r=2``, ``k0=6`` y ``t=8``: el testigo resultante pasa las 17
filas H2 con ``0`` fallos, ``O_{k0} = -p`` y ``S = -p 2^{k0 w} != 0``.

Si ``p >= M`` el resto ``R' = p 2^{k0 w}`` no cabe en ``[0,M)``; el canal
M2 permite ``Q' != 0``.  Para BN254 (``p = M``) basta ``Q'=1, R'=0``.
Para BLS12-381 (``p != M``) la linea ``Q'M + R' = p 2^{k0 w}`` no corta
``R' < M`` en la ventana de la cascada y queda pendiente el solver
HNF + ILP completo.

Aritmetica exacta ``int``/``Fraction``, sin ``float``, reloj ni red.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from math import ceil, floor, lcm
from pathlib import Path

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_crt as crt
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C2_CASCADA.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-11"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T


def _entero(x):
    if isinstance(x, bool) or not isinstance(x, int):
        raise TypeError("se requiere int exacto: %r" % (x,))
    return x


def digitos_base(x, w):
    """Digitos base 2^w de x >= 0, de menor a mayor."""
    if x < 0:
        raise ValueError("x >= 0")
    base = 1 << w
    digitos = []
    while x:
        digitos.append(x & (base - 1))
        x >>= w
    return digitos or [0]


def datos_cascada(p, w, m):
    """c, sus digitos y la ventana valida de k0."""
    c = p >> w
    digitos_c = digitos_base(c, w)
    r = len(digitos_c)
    return {
        "c": c,
        "digitos_c": digitos_c,
        "r": r,
        "k0_max": m - 1 - r,
    }


def perfil_local(p, w, m, t):
    """K_max,k(t) por posicion, con n_k pares en el coeficiente k."""
    limpio = (1 << w) - 1
    base = 1 << w
    n = 2 * m - 1
    perfil = []
    for k in range(n):
        pares = min(k + 1, m, n - k)
        d_max = t * pares * limpio * limpio
        previo = perfil[k - 1] if k else 0
        perfil.append(-((-(d_max + previo)) // base))
    return perfil


def t_cascade_local(p, w, m, tope=64):
    """Primer t con K_max,k0(t) >= c para algun k0 en la ventana R."""
    datos = datos_cascada(p, w, m)
    if datos["k0_max"] < 0:
        return None, None
    for t in range(1, tope + 1):
        perfil = perfil_local(p, w, m, t)
        for k0 in range(0, datos["k0_max"] + 1):
            if perfil[k0] >= datos["c"]:
                return t, {"k0": k0, "K_max_k0": perfil[k0]}
    return None, None


def _delta_cascada(p, w, k0):
    c = p >> w
    base = 1 << w
    digitos_c = digitos_base(c, w)
    r = len(digitos_c)
    delta_k = {k0: c}
    for j in range(1, r):
        delta_k[k0 + j] = digitos_c[j]
    delta_r = {k0: p % base}
    for j in range(1, r + 1):
        delta_r[k0 + j] = digitos_c[j - 1]
    return delta_k, delta_r, r


def compilar_h2_lote(p, w, m, pares):
    """Compila H2 usando cotas de acarreo del lote t = len(pares)."""
    comp = lote.compilar_r1cs_ff(
        p, w, m, pares=pares, incluir_rango_acarreo=False,
        incluir_C3=False)
    t = len(pares)
    cotas = c2.cotas_batch(p, m, w, t)
    indice = comp["indice"]
    valores = comp["valores"]
    n = 2 * m - 1
    w_k = cotas["bits_acarreo"]
    for k in range(n):
        desplazado = valores[indice[("K", k)]] + cotas["offset"]
        for b in range(w_k):
            var = len(valores)
            indice[("bitk", k, b)] = var
            valores.append((desplazado >> b) & 1)
            comp["filas"].append(({var: 1}, {var: 1}, {var: 1}))
        fila = {indice[("K", k)]: 1, 0: cotas["offset"]}
        for b in range(w_k):
            fila[indice[("bitk", k, b)]] = (
                fila.get(indice[("bitk", k, b)], 0) - (1 << b))
        comp["filas"].append((fila, {0: 1}, {}))
    global_row = crt.fila_global(comp, lote._digestos(M_EXTERNO, w, m))
    comp["filas"].append((dict(global_row), {0: 1}, {}))
    comp["n_vars"] = len(valores)
    comp["n_restricciones"] = len(comp["filas"])
    comp["modo"] = "H2_CASCADA"
    comp["cotas"] = cotas
    return comp, cotas


def _valores_falsos(comp, cotas, w, Qp, Rp, Kp):
    indice = comp["indice"]
    valores = list(comp["valores"])
    for nombre, limbs in (("Q", Qp), ("R", Rp)):
        for i, limb in enumerate(limbs):
            valores[indice[(nombre, i)]] = limb
            for b in range(w):
                valores[indice[("bit", nombre, None, i, b)]] = (
                    (limb >> b) & 1)
    for k, kval in enumerate(Kp):
        valores[indice[("K", k)]] = kval
        desplazado = kval + cotas["offset"]
        for b in range(cotas["bits_acarreo"]):
            valores[indice[("bitk", k, b)]] = (desplazado >> b) & 1
    return valores


def evaluar_filas(comp, valores):
    p = comp["p"]
    fallos = []
    for idx, (fila_a, fila_b, fila_c) in enumerate(comp["filas"]):
        a = sum(coef * valores[var]
                for var, coef in fila_a.items()) % p
        b = sum(coef * valores[var]
                for var, coef in fila_b.items()) % p
        c = sum(coef * valores[var]
                for var, coef in fila_c.items()) % p
        if (a * b - c) % p:
            fallos.append(idx)
    return fallos


def jacobiano_filas(comp, valores):
    p = comp["p"]
    columnas = len(valores) - 1
    jac = []
    for fila_a, fila_b, fila_c in comp["filas"]:
        a = sum(coef * valores[var]
                for var, coef in fila_a.items()) % p
        b = sum(coef * valores[var]
                for var, coef in fila_b.items()) % p
        derivada = {}
        for var, coef in fila_a.items():
            if var != 0:
                derivada[var - 1] = (
                    derivada.get(var - 1, 0) + b * coef) % p
        for var, coef in fila_b.items():
            if var != 0:
                derivada[var - 1] = (
                    derivada.get(var - 1, 0) + a * coef) % p
        for var, coef in fila_c.items():
            if var != 0:
                derivada[var - 1] = (
                    derivada.get(var - 1, 0) - coef) % p
        jac.append({var: coef % p for var, coef in derivada.items()
                    if coef % p})
    rango = lote.rango_mod_p(jac, columnas, p)
    return {
        "columnas": columnas,
        "rango": rango,
        "dof_jac": columnas - rango,
    }


def verificar_cascada(p, w, m, t, k0, Qp, Rp, Kp):
    """Verifica residuales, cota de limb y ventana R para una cascada."""
    base = 1 << w
    n = 2 * m - 1
    m_limbs = lote._digestos(M_EXTERNO, w, m)
    m_val = lote._valor(m_limbs, w)
    r = len(digitos_base(p >> w, w))
    if k0 < 0 or k0 + r >= m:
        return {"ok": False, "motivo": "ventana_R", "k0": k0, "r": r}
    if any(not (0 <= limb <= base - 1) for limb in Qp):
        return {"ok": False, "motivo": "limb_Q"}
    if any(not (0 <= limb <= base - 1) for limb in Rp):
        return {"ok": False, "motivo": "limb_R"}
    R_int = lote._valor(Rp, w)
    if R_int >= m_val:
        return {"ok": False, "motivo": "R_mayor_M"}
    if Kp[-1] != 0:
        return {"ok": False, "motivo": "K_final"}
    P = [0] * n
    Dp = []
    for k in range(n):
        qm = sum(Qp[i] * m_limbs[k - i]
                 for i in range(m) if 0 <= k - i < m)
        Dp.append(P[k] - qm - (Rp[k] if k < m else 0))
    O = [Dp[k] + (Kp[k - 1] if k else 0) - Kp[k] * base
         for k in range(n)]
    if O[k0] != -p or any(O[j] != 0 for j in range(n) if j != k0):
        return {"ok": False, "motivo": "residual", "O": O}
    S = sum(Dp[k] << (k * w) for k in range(n))
    if S == 0 or S % p:
        return {"ok": False, "motivo": "S"}
    T = 0
    if T - lote._valor(Qp, w) * m_val - R_int != S:
        return {"ok": False, "motivo": "identidad"}
    return {
        "ok": True,
        "k0": k0,
        "r": r,
        "O": O,
        "S": S,
        "Q": Qp,
        "R": Rp,
        "K": Kp,
        "R_int": R_int,
        "D": Dp,
        "K_final": Kp[-1],
    }


def testigo_cascada(p, w, m, t, k0, pares=None, Qp=None, Rp=None,
                    con_dof=True):
    if pares is None:
        pares = [(0, 0)] * t
    if any(a != 0 or b != 0 for a, b in pares):
        return {"ok": False, "motivo": "solo_A_cero"}
    datos = datos_cascada(p, w, m)
    if k0 < 0 or k0 + datos["r"] >= m:
        return {"ok": False, "motivo": "ventana_R"}
    comp, cotas = compilar_h2_lote(p, w, m, pares)
    honesto = lote.testigo_honesto(
        pares, w, m, lote._digestos(M_EXTERNO, w, m))
    delta_k, delta_r, _ = _delta_cascada(p, w, k0)
    Kp = list(honesto["K"])
    for idx, val in delta_k.items():
        Kp[idx] += val
    if Qp is None:
        Qp = list(honesto["Q"])
    if Rp is None:
        Rp = list(honesto["R"])
        for idx, val in delta_r.items():
            Rp[idx] += val
    base = 1 << w
    if any(not (cotas["K_min"] <= kval <= cotas["K_max"])
           for kval in Kp):
        return {"ok": False, "motivo": "K_rango"}
    verif = verificar_cascada(p, w, m, t, k0, Qp, Rp, Kp)
    if not verif["ok"]:
        return verif
    vf = _valores_falsos(comp, cotas, w, Qp, Rp, Kp)
    fallos = evaluar_filas(comp, vf)
    if con_dof:
        jac = jacobiano_filas(comp, list(comp["valores"]))
    else:
        columnas = len(comp["valores"]) - 1
        jac = {"columnas": columnas, "rango": columnas, "dof_jac": 0}
    verif.update({
        "ok": True,
        "filas_fallos": len(fallos),
        "filas_total": len(comp["filas"]),
        "dof_jac": jac["dof_jac"],
        "columnas": jac["columnas"],
        "rango": jac["rango"],
        "k_int": 0,
        "cotas": cotas,
        "reduccion_falsa": True,
        "R_menor_M": True,
        "p_menor_M": p < lote.M_EXTERNO,
    })
    return verif


def _rref_m2(rhs, w, m):
    return c2._rref(rhs, w, m)


def _valor_fraction(limbs, w):
    return sum(limbs[k] * (1 << (k * w)) for k in range(len(limbs)))


def buscar_m2(p, w, m, t, k0, pares=None):
    """Canal M2: Q' libre en Q'M + R' = p 2^(k0 w), con R' < M."""
    base = 1 << w
    L = base - 1
    X = p << (k0 * w)
    digitos = digitos_base(X, w)
    rhs = [0] * (2 * m - 1)
    for j, dig in enumerate(digitos):
        rhs[j] = dig
    res = _rref_m2(rhs, w, m)
    if res is None:
        return {"encontrado": False, "motivo": "sistema_inconsistente"}
    particular, direcciones = res
    if len(direcciones) != 1:
        return {"encontrado": False,
                "motivo": "dimension_libre_%d" % len(direcciones)}
    direccion = direcciones[0]
    lo = None
    hi = None
    for j in range(2 * m):
        if direccion[j] == 0:
            continue
        t1 = (Fraction(0) - particular[j]) / direccion[j]
        t2 = (Fraction(L) - particular[j]) / direccion[j]
        if t1 > t2:
            t1, t2 = t2, t1
        lo = t1 if lo is None or t1 > lo else lo
        hi = t2 if hi is None or t2 < hi else hi
    part_r = particular[m:]
    dir_r = direccion[m:]
    pr = _valor_fraction(part_r, w)
    vr = _valor_fraction(dir_r, w)
    if vr == 0:
        if pr >= M_EXTERNO:
            return {"encontrado": False, "motivo": "R_int_fijo_mayor_M"}
    else:
        tlim = Fraction(M_EXTERNO - pr, vr)
        if vr > 0:
            hi = tlim if hi is None or tlim < hi else hi
        else:
            lo = tlim if lo is None or tlim > lo else lo
    if lo is None or hi is None or lo > hi:
        return {"encontrado": False, "motivo": "intervalo_vacio"}
    t0 = ceil(lo)
    t1 = floor(hi)
    periodo = 1
    for j in range(2 * m):
        periodo = lcm(periodo, direccion[j].denominator,
                      particular[j].denominator)
    for tt in range(t0, min(t1, t0 + periodo - 1) + 1):
        punto = [particular[j] + tt * direccion[j]
                 for j in range(2 * m)]
        if not all(val.denominator == 1 for val in punto):
            continue
        yi = [int(val) for val in punto]
        Qp = yi[:m]
        Rp = yi[m:]
        if (all(0 <= z <= L for z in Qp)
                and all(0 <= z <= L for z in Rp)
                and _valor_fraction(Rp, w) < M_EXTERNO):
            return {
                "encontrado": True,
                "Q": Qp,
                "R": Rp,
                "tt": tt,
                "R_int": _valor_fraction(Rp, w),
            }
    return {"encontrado": False, "motivo": "sin_entero_en_caja"}


def certificar_parte_a():
    campos = []
    for nombre, p, _, _ in CASOS_T:
        solido = lote.w_ff_solido(p, B_OBJETIVO)
        w = solido["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        u = c2.umbrales(p, B_OBJETIVO, w)
        datos = datos_cascada(p, w, m)
        t_local, detalle_local = t_cascade_local(p, w, m)
        p_menor_m = p < M_EXTERNO
        m1 = p_menor_m and datos["k0_max"] >= 0
        m2_degenerado = (p == M_EXTERNO)
        m2_pendiente = (not p_menor_m) and (not m2_degenerado)
        campos.append({
            "cuerpo": nombre,
            "p": p,
            "w": w,
            "m": m,
            "t_max": u["t_max"],
            "t_C2": u["t_C2"],
            "t_jump": u["t_jump_pos"],
            "t_cascade_local": t_local,
            "detalle_local": detalle_local,
            "c": datos["c"],
            "digitos_c": datos["digitos_c"],
            "r": datos["r"],
            "k0_max": datos["k0_max"],
            "p_menor_M": p_menor_m,
            "m1_aplica": m1,
            "m2_degenerado": m2_degenerado,
            "m2_pendiente": m2_pendiente,
        })
    return {
        "campos": campos,
        "veredicto": (
            "La cascada M1 (Q'=0) necesita k0+r<m y K_max(t)>=c. "
            "M31, BabyBear y Goldilocks tienen p<M: M1 aplica. "
            "BN254 es degenerado p=M: M2 con Q'=1, R'=0. "
            "BLS12-381 tiene p!=M y requiere HNF+ILP. "
            "t_jump usa la cota global implementada; t_cascade_local usa "
            "el perfil K_max,k(t) por posicion y es mayor: el testigo de "
            "t=8 vale bajo la cota global, no bajo el perfil local."
        ),
    }


def certificar_parte_b():
    p = lote.GOLDILOCKS
    w = 29
    m = 9
    t = 8
    k0 = 6
    testigo = testigo_cascada(p, w, m, t, k0)
    return {
        "cuerpo": "Goldilocks",
        "t": t,
        "k0": k0,
        "r": testigo.get("r"),
        "Q": testigo.get("Q"),
        "R": testigo.get("R"),
        "K": testigo.get("K"),
        "S": testigo.get("S"),
        "O": testigo.get("O"),
        "filas_fallos": testigo.get("filas_fallos"),
        "filas_total": testigo.get("filas_total"),
        "dof_jac": testigo.get("dof_jac"),
        "k_int": testigo.get("k_int"),
        "R_menor_M": testigo.get("R_menor_M"),
        "reduccion_falsa": testigo.get("reduccion_falsa"),
        "ok": testigo.get("ok"),
        "veredicto": (
            "Cascada M1 explicita en t=8, k0=6: Q'=0, R' son los digitos "
            "de p 2^(6w), K'=(c, c_1, 0). Las filas H2 aceptan el testigo "
            "falso; t=8 queda CONFIRMADO por la cascada M1, no por el "
            "patron simple de H_ZK_PORT_10."
        ),
    }


def certificar_parte_c():
    filas = []
    for nombre, p, _, _ in CASOS_T:
        solido = lote.w_ff_solido(p, B_OBJETIVO)
        w = solido["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        u = c2.umbrales(p, B_OBJETIVO, w)
        t = u["t_jump_pos"]
        datos = datos_cascada(p, w, m)
        k0 = 0 if datos["k0_max"] >= 0 else None
        fila = {
            "cuerpo": nombre,
            "t": t,
            "k0": k0,
            "p_menor_M": p < M_EXTERNO,
            "p_igual_M": p == M_EXTERNO,
        }
        if k0 is None:
            fila.update({"encontrado": False, "motivo": "ventana_R_vacia"})
            filas.append(fila)
            continue
        if p < M_EXTERNO:
            delta_k, delta_r, _ = _delta_cascada(p, w, k0)
            Qp = [0] * m
            Rp = [0] * m
            for idx, val in delta_r.items():
                Rp[idx] += val
            Kp = [0] * (2 * m - 1)
            for idx, val in delta_k.items():
                Kp[idx] += val
            fila.update({"canal": "M1", "Q": Qp, "R": Rp, "K": Kp,
                         "encontrado": True})
            filas.append(fila)
            continue
        m2 = buscar_m2(p, w, m, t, k0)
        fila.update({"canal": "M2", "m2": m2})
        if not m2["encontrado"]:
            fila.update({"encontrado": False,
                         "motivo": m2.get("motivo"),
                         "m2_pendiente": True})
        else:
            Qp = m2["Q"]
            Rp = m2["R"]
            delta_k, _, _ = _delta_cascada(p, w, k0)
            Kp = [0] * (2 * m - 1)
            for idx, val in delta_k.items():
                Kp[idx] += val
            fila.update({"Q": Qp, "R": Rp, "K": Kp, "encontrado": True,
                         "m2_pendiente": False})
        filas.append(fila)
    return {
        "campos": filas,
        "veredicto": (
            "M1 con Q'=0 para p<M; BN254 (p=M) usa M2 con Q'=1, R'=0; "
            "BLS12-381 no tiene punto en la linea de la cascada con "
            "R'<M y queda pendiente del solver HNF+ILP."
        ),
    }


def construir_recibo():
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_cascada": certificar_parte_a(),
        "parte_b_testigo": certificar_parte_b(),
        "parte_c_canales": certificar_parte_c(),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_11  sha256=%s" % recibo["sha256"][:16])
    print("Parte A: cascada M1")
    print("%-11s %4s %5s %5s %5s %5s %5s %5s %6s %6s"
          % ("cuerpo", "w", "m", "t_jmp", "t_loc", "r", "k0max", "c",
             "p<M", "M1"))
    for fila in recibo["parte_a_cascada"]["campos"]:
        print("%-11s %4d %5d %5s %5s %5d %5d %5d %6s %6s"
              % (fila["cuerpo"], fila["w"], fila["m"],
                 str(fila["t_jump"]), str(fila["t_cascade_local"]),
                 fila["r"], fila["k0_max"],
                 fila["c"], str(fila["p_menor_M"]),
                 str(fila["m1_aplica"])))
    b = recibo["parte_b_testigo"]
    print()
    print("Parte B: Goldilocks t=%d k0=%d" % (b["t"], b["k0"]))
    print("  Q=%s" % b["Q"])
    print("  R=%s" % b["R"])
    print("  K=%s" % b["K"])
    print("  filas_fallos=%s/%s dof_jac=%s k_int=%s R<M=%s"
          % (b["filas_fallos"], b["filas_total"], b["dof_jac"],
             b["k_int"], b["R_menor_M"]))
    print()
    print("Parte C: canales")
    print("%-11s %5s %4s %4s %8s %8s"
          % ("cuerpo", "t", "k0", "canal", "encontr", "motivo"))
    for fila in recibo["parte_c_canales"]["campos"]:
        print("%-11s %5d %4s %8s %8s %8s"
              % (fila["cuerpo"], fila["t"], str(fila["k0"]),
                 str(fila.get("canal")), str(fila["encontrado"]),
                 str(fila.get("motivo", ""))))


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256 no coincide")
    if recibo != construir_recibo():
        fallos.append("el recibo en disco no coincide con el recalculado")
    b = recibo.get("parte_b_testigo", {})
    if not b.get("ok"):
        fallos.append("B: cascada no valida")
    if b.get("filas_fallos") != 0:
        fallos.append("B: filas H2 con fallos")
    if b.get("dof_jac") != 0:
        fallos.append("B: dof_jac != 0")
    if not b.get("R_menor_M"):
        fallos.append("B: R' >= M")
    campos = recibo.get("parte_a_cascada", {}).get("campos", [])
    if len(campos) != 5:
        fallos.append("A: se esperaban 5 cuerpos")
    for fila in campos:
        datos = datos_cascada(fila["p"], fila["w"], fila["m"])
        if fila["c"] != datos["c"]:
            fallos.append("A: c en %s" % fila["cuerpo"])
        if fila["r"] != datos["r"]:
            fallos.append("A: r en %s" % fila["cuerpo"])
        if fila["k0_max"] != datos["k0_max"]:
            fallos.append("A: k0_max en %s" % fila["cuerpo"])
        t_local, detalle_local = t_cascade_local(
            fila["p"], fila["w"], fila["m"])
        if fila["t_cascade_local"] != t_local:
            fallos.append("A: t_cascade_local en %s" % fila["cuerpo"])
        if fila["detalle_local"] != detalle_local:
            fallos.append("A: detalle_local en %s" % fila["cuerpo"])
        if fila["m1_aplica"] and not (fila["p_menor_M"]
                                      and datos["k0_max"] >= 0):
            fallos.append("A: m1_aplica en %s" % fila["cuerpo"])
    return fallos


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    grupo = parser.add_mutually_exclusive_group(required=True)
    grupo.add_argument("--emitir", action="store_true")
    grupo.add_argument("--check", action="store_true")
    parser.add_argument("--ruta", default=str(RUTA_RECIBO))
    args = parser.parse_args(argv)
    ruta = Path(args.ruta)
    if args.emitir:
        recibo = construir_recibo()
        ruta.write_text(
            json.dumps(recibo, ensure_ascii=False, sort_keys=True, indent=2)
            + "\n", encoding="utf-8")
        _tabla(recibo)
        print()
        print("RC 0: recibo H_ZK_PORT_11 emitido en %s" % ruta)
        print("sha256: %s" % recibo["sha256"])
        return 0
    if not ruta.exists():
        print("RC 1: no existe %s" % ruta)
        return 1
    recibo = json.loads(ruta.read_text(encoding="utf-8"))
    fallos = verificar_recibo(recibo)
    _tabla(recibo)
    print()
    if fallos:
        print("RC 1: H_ZK_PORT_11 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_11 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
