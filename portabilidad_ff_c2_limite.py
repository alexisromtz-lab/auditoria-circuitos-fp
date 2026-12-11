#!/usr/bin/env python3
"""H_ZK_PORT_10: frontera exacta de absorcion de acarreos (t_max vs t_C2).

Este modulo separa dos umbrales que la lectura de H_C mezclaba:

* ``t_max``: mayor ``t`` con ``E_ff^(t) < p`` (C1 valida).
* ``t_C2``: mayor ``t`` con ``rango_acarreo(t) < p / 2^w`` (anchura del
  intervalo de acarreo menor que un salto unitario).
* ``t_jump``: primer ``t`` con ``K_max(t) >= floor(p / 2^w)``.  Es el umbral
  del salto *positivo*; la frontera negativa usa ``-K_min(t)`` y puede ser
  inalcanzable porque ``K_min`` satura.

El punto delicado es que ``t_jump`` es una condicion **necesaria** para que
el acarreo absorba un pliegue ``-p`` en un coeficiente, pero no suficiente:
el resto desplazado exige un limb de tamano ``c = floor(p / 2^w)``.  En
Goldilocks ``c = 34 359 738 360 > L = 536 870 911``, de modo que el sistema
lineal exacto ``Q'M + R' = P - delta_D`` no tiene punto en ``[0, L]^{2m}``
para ningun ``k0`` en la familia del salto simple.  La busqueda Monte Carlo
sobre testigos honestos aleatorios tampoco encuentra testigo.  El recibo
reporta ``NO CONFIRMADO`` en ``t = 8`` y la obstruccion exacta, sin maquillar.

Aritmetica exacta ``int``/``Fraction``, sin ``float``, reloj ni red.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
from fractions import Fraction
from math import ceil, floor, lcm
from pathlib import Path

import portabilidad_ff_batch as lote

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C2_LIMITE.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-10"
VERSION = "1.0.0"

M31 = lote.M31
BABYBEAR = lote.BABYBEAR
GOLDILOCKS = lote.GOLDILOCKS
BN254 = lote.BN254
BLS12_381 = lote.BLS12_381
M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T


def _entero(x):
    if isinstance(x, bool) or not isinstance(x, int):
        raise TypeError("se requiere int exacto: %r" % (x,))
    return x


def _digestos(x, w, m):
    return lote._digestos(_entero(x), _entero(w), _entero(m))


def _valor(limbs, w):
    return lote._valor(limbs, _entero(w))


def cotas_batch(p, m, w, t):
    """Cotas de acarreo para t productos, con el mismo redondeo que H_ZK_PORT_8."""
    p = _entero(p)
    m = _entero(m)
    w = _entero(w)
    t = _entero(t)
    limpio = (1 << w) - 1
    base = 1 << w
    d_max = t * m * limpio * limpio
    d_min = -(m * limpio * limpio + limpio)
    pasos = 2 * m - 1
    k_max = 0
    for _ in range(pasos):
        k_max = -((-(d_max + k_max)) // base)
    k_min = 0
    for _ in range(pasos):
        k_min = (d_min + k_min) // base
    rango = k_max - k_min
    return {
        "t": t,
        "D_max": d_max,
        "D_min": d_min,
        "K_min": k_min,
        "K_max": k_max,
        "rango": rango,
        "offset": -k_min,
        "bits_acarreo": rango.bit_length(),
        "rango_menor_p": rango < p,
    }


def umbrales(p, B, w):
    """Calcula t_max, t_C2, t_jump positivo y negativo en exacto."""
    p = _entero(p)
    B = _entero(B)
    w = _entero(w)
    m = (B + w - 1) // w
    t_max = lote.t_max(p, B, w)
    salto = Fraction(p, 1 << w)
    salto_floor = p // (1 << w)
    limite = max(2 * (t_max or 1) + 6, 16)
    t_c2 = 0
    t_jump_pos = None
    t_jump_neg = None
    tabla = []
    for t in range(1, limite + 1):
        cb = cotas_batch(p, m, w, t)
        menor_salto = Fraction(cb["rango"], 1) < salto
        pos = cb["K_max"] >= salto_floor
        neg = -cb["K_min"] >= salto_floor
        if menor_salto:
            t_c2 = t
        if t_jump_pos is None and pos:
            t_jump_pos = t
        if t_jump_neg is None and neg:
            t_jump_neg = t
        tabla.append({
            "t": t,
            "K_min": cb["K_min"],
            "K_max": cb["K_max"],
            "rango": cb["rango"],
            "rango_menor_salto": menor_salto,
            "K_max_alcanza_salto": pos,
            "menos_K_min_alcanza_salto": neg,
        })
    return {
        "p": p,
        "B": B,
        "w": w,
        "m": m,
        "t_max": t_max,
        "salto": "%d/%d" % (p, 1 << w),
        "salto_floor": salto_floor,
        "t_C2": t_c2,
        "t_jump_pos": t_jump_pos,
        "t_jump_neg": t_jump_neg,
        "tabla": tabla,
        "limite": limite,
    }


def _rref(rhs, w, m):
    """Resuelve Q'M + R' = rhs (2m incognitas, 2m-1 ecuaciones)."""
    n = 2 * m - 1
    m_limbs = _digestos(M_EXTERNO, w, m)
    nv = 2 * m
    matriz = []
    vector = []
    for k in range(n):
        fila = [Fraction(0) for _ in range(nv)]
        for i in range(m):
            j = k - i
            if 0 <= j < m:
                fila[i] += m_limbs[j]
        if k < m:
            fila[m + k] = Fraction(1)
        matriz.append(fila)
        vector.append(Fraction(rhs[k]))
    pivotes = []
    r = 0
    for col in range(nv):
        elegido = None
        for i in range(r, len(matriz)):
            if matriz[i][col] != 0:
                elegido = i
                break
        if elegido is None:
            continue
        matriz[r], matriz[elegido] = matriz[elegido], matriz[r]
        vector[r], vector[elegido] = vector[elegido], vector[r]
        factor = matriz[r][col]
        matriz[r] = [v / factor for v in matriz[r]]
        vector[r] /= factor
        for i in range(len(matriz)):
            if i != r and matriz[i][col] != 0:
                factor = matriz[i][col]
                matriz[i] = [matriz[i][j] - factor * matriz[r][j]
                             for j in range(nv)]
                vector[i] -= factor * vector[r]
        pivotes.append(col)
        r += 1
        if r == len(matriz):
            break
    for i in range(r, len(matriz)):
        if all(matriz[i][j] == 0 for j in range(nv)) and vector[i] != 0:
            return None
    libres = [j for j in range(nv) if j not in pivotes]
    particular = [Fraction(0) for _ in range(nv)]
    for i, col in enumerate(pivotes):
        particular[col] = vector[i]
    base = []
    for libre in libres:
        direccion = [Fraction(0) for _ in range(nv)]
        direccion[libre] = Fraction(1)
        for i, col in enumerate(pivotes):
            direccion[col] = -matriz[i][libre]
        base.append(direccion)
    return particular, base


def _punto_caja(particular, direccion, limite):
    """Busca un punto entero de la linea en [0, limite]^dim."""
    lo = None
    hi = None
    for j in range(len(particular)):
        if direccion[j] == 0:
            continue
        t1 = (Fraction(0) - particular[j]) / direccion[j]
        t2 = (Fraction(limite) - particular[j]) / direccion[j]
        if t1 > t2:
            t1, t2 = t2, t1
        lo = t1 if lo is None or t1 > lo else lo
        hi = t2 if hi is None or t2 < hi else hi
    if lo is None or hi is None or lo > hi:
        return None
    t0 = ceil(lo)
    t1 = floor(hi)
    if t0 > t1:
        return None
    periodo = 1
    for j in range(len(direccion)):
        periodo = lcm(periodo, direccion[j].denominator,
                      particular[j].denominator)
    for t in range(t0, min(t1, t0 + periodo - 1) + 1):
        punto = [particular[j] + t * direccion[j]
                 for j in range(len(direccion))]
        if all(valor.denominator == 1 for valor in punto):
            return [int(valor) for valor in punto]
    return None


def _coef_producto(a_limbs, b_limbs, w, m):
    n = 2 * m - 1
    coef = [0] * n
    for i in range(m):
        for j in range(m):
            coef[i + j] += a_limbs[i] * b_limbs[j]
    return coef


def _honesto_lote(pares, w, m):
    m_val = _valor(_digestos(M_EXTERNO, w, m), w)
    total = 0
    productos = [0] * (2 * m - 1)
    for a_int, b_int in pares:
        a_limbs = _digestos(a_int, w, m)
        b_limbs = _digestos(b_int, w, m)
        total += a_int * b_int
        coef = _coef_producto(a_limbs, b_limbs, w, m)
        for k in range(len(coef)):
            productos[k] += coef[k]
    q_int = total // m_val
    r_int = total % m_val
    Q = _digestos(q_int, w, m)
    R = _digestos(r_int, w, m)
    m_limbs = _digestos(M_EXTERNO, w, m)
    D = []
    for k in range(2 * m - 1):
        qm = sum(Q[i] * m_limbs[k - i]
                 for i in range(m) if 0 <= k - i < m)
        D.append(productos[k] - qm - (R[k] if k < m else 0))
    K = []
    carry = 0
    base = 1 << w
    for coef in D:
        total_k = coef + carry
        carry = total_k >> w
        K.append(carry)
    return {
        "total": total,
        "Q": Q,
        "R": R,
        "D": D,
        "K": K,
        "P": productos,
        "Q_int": q_int,
        "R_int": r_int,
        "K_final": K[-1],
        "exacto": all(
            D[k] + (K[k - 1] if k else 0) == K[k] * base
            for k in range(len(D))),
    }


def _patron_simple(p, w, m, k0):
    base = 1 << w
    c = p // base
    delta = [0] * (2 * m - 1)
    delta[k0] = -1
    delta[k0 + 1] = -c
    return delta, c


def _probar_k0(p, w, m, t, k0, honesto, cotas):
    n = 2 * m - 1
    base = 1 << w
    c = p // base
    if honesto["K"][k0] + c > cotas["K_max"]:
        return None
    delta, _ = _patron_simple(p, w, m, k0)
    rhs = [honesto["P"][k] - delta[k] for k in range(n)]
    res = _rref(rhs, w, m)
    if res is None:
        return None
    particular, direcciones = res
    if len(direcciones) != 1:
        return None
    punto = _punto_caja(particular, direcciones[0], base - 1)
    if punto is None:
        return None
    Qp = punto[:m]
    Rp = punto[m:]
    if _valor(Rp, w) >= _valor(_digestos(M_EXTERNO, w, m), w):
        return None
    Kp = list(honesto["K"])
    Kp[k0] += c
    if any(not (cotas["K_min"] <= k <= cotas["K_max"]) for k in Kp):
        return None
    if Kp[-1] != 0:
        return None
    m_limbs = _digestos(M_EXTERNO, w, m)
    Dp = []
    for k in range(n):
        qm = sum(Qp[i] * m_limbs[k - i]
                 for i in range(m) if 0 <= k - i < m)
        Dp.append(honesto["P"][k] - qm - (Rp[k] if k < m else 0))
    residuales = [
        Dp[k] + (Kp[k - 1] if k else 0) - Kp[k] * base
        for k in range(n)
    ]
    if any(res % p != 0 for res in residuales):
        return None
    S = sum(Dp[k] << (k * w) for k in range(n))
    if S == 0 or S % p != 0:
        return None
    if honesto["total"] - _valor(Qp, w) * _valor(m_limbs, w) - _valor(Rp, w) != S:
        return None
    if honesto["total"] % _valor(m_limbs, w) == _valor(Rp, w):
        return None
    return {
        "encontrado": True,
        "k0": k0,
        "Q": Qp,
        "R": Rp,
        "K": Kp,
        "D": Dp,
        "S": S,
        "residuales": residuales,
        "Q_int": _valor(Qp, w),
        "R_int": _valor(Rp, w),
        "K_final": Kp[-1],
    }


def buscar_pliegue(t, trials=50, semilla=12345):
    """Busca un testigo realizable de pliegue -p en Goldilocks w=29,m=9."""
    p = GOLDILOCKS
    w = 29
    m = 9
    n = 2 * m - 1
    base = 1 << w
    L = base - 1
    cotas = cotas_batch(p, m, w, t)
    c = p // base
    if cotas["K_max"] < c and -cotas["K_min"] < c:
        return {
            "t": t,
            "encontrado": False,
            "motivo": "salto_fuera_de_rango",
            "salto_floor": c,
            "L": L,
            "K_min": cotas["K_min"],
            "K_max": cotas["K_max"],
            "trials": 0,
            "c_mayor_que_L": c > L,
        }

    pares_fijos = [(1, 1), (M_EXTERNO - 1, 1), (M_EXTERNO - 1, M_EXTERNO - 1)]
    candidatos = []
    for a_int, b_int in pares_fijos:
        candidatos.append([(a_int, b_int)] * t)
    generador = random.Random(semilla)
    for _ in range(trials):
        candidatos.append([
            (generador.randrange(0, M_EXTERNO),
             generador.randrange(0, M_EXTERNO))
            for _ in range(t)
        ])

    for indice, pares in enumerate(candidatos):
        honesto = _honesto_lote(pares, w, m)
        if honesto["K_final"] != 0:
            continue
        for k0 in range(0, n - 1):
            testigo = _probar_k0(p, w, m, t, k0, honesto, cotas)
            if testigo is not None:
                testigo.update({
                    "t": t,
                    "pares": pares,
                    "trials": indice,
                    "salto_floor": c,
                    "L": L,
                    "c_mayor_que_L": c > L,
                })
                return testigo

    return {
        "t": t,
        "encontrado": False,
        "motivo": "sin_solucion_acotada",
        "salto_floor": c,
        "L": L,
        "K_min": cotas["K_min"],
        "K_max": cotas["K_max"],
        "trials": len(candidatos),
        "k0_probados": n - 1,
        "c_mayor_que_L": c > L,
        "obstruccion": (
            "el resto desplazado exige un limb de tamano c = floor(p/2^w); "
            "si c > L no existe punto entero en [0,L]^(2m) para el patron "
            "delta_D = {-1, -c} en la linea Q'M + R' = P - delta_D"
        ),
    }


def certificar_parte_a():
    campos = []
    for nombre, p, _, _ in CASOS_T:
        solido = lote.w_ff_solido(p, B_OBJETIVO)
        u = umbrales(p, B_OBJETIVO, solido["w_ff"])
        campos.append({
            "cuerpo": nombre,
            "p": p,
            "B": B_OBJETIVO,
            "w_ff": solido["w_ff"],
            "m": u["m"],
            "t_max": u["t_max"],
            "t_C2": u["t_C2"],
            "t_jump_pos": u["t_jump_pos"],
            "t_jump_neg": u["t_jump_neg"],
            "salto": u["salto"],
            "salto_floor": u["salto_floor"],
            "tabla": u["tabla"],
        })
    return {
        "campos": campos,
        "veredicto": (
            "t_max es el umbral de C1; t_C2 el de la anchura del acarreo; "
            "t_jump_pos el del salto positivo. Son tres umbrales distintos "
            "y el intervalo de acarreo es asimetrico: K_min satura y "
            "K_max crece con t."
        ),
    }


def certificar_parte_b():
    casos = []
    u = umbrales(GOLDILOCKS, B_OBJETIVO, 29)
    for t in (6, 7, 8):
        resultado = buscar_pliegue(t, trials=10, semilla=12345)
        resultado["t_max"] = u["t_max"]
        resultado["t_C2"] = u["t_C2"]
        resultado["t_jump_pos"] = u["t_jump_pos"]
        casos.append(resultado)
    return {
        "casos": casos,
        "veredicto": (
            "t=6: C1 y C2 estrictas, 0 testigos. t=7: C1 falla pero "
            "K_max(7) < floor(p/2^w), el salto positivo no cabe. t=8: "
            "K_max(8) alcanza el salto, pero el resto desplazado exige un "
            "limb c > L y el sistema lineal no tiene solucion acotada; "
            "la busqueda Monte Carlo tampoco encuentra testigo. t=8 queda "
            "NO CONFIRMADO como testigo realizable, no como imposible."
        ),
    }


def construir_recibo():
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_umbrales": certificar_parte_a(),
        "parte_b_busqueda": certificar_parte_b(),
    }
    from portabilidad_multilimb import sha256_canonico
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_10  sha256=%s" % recibo["sha256"][:16])
    print("Parte A: umbrales")
    print("%-11s %4s %5s %6s %6s %8s %8s"
          % ("cuerpo", "w", "t_max", "t_C2", "t_jump", "salto", "t_jump_neg"))
    for fila in recibo["parte_a_umbrales"]["campos"]:
        print("%-11s %4d %6s %6d %6s %8d %8s"
              % (fila["cuerpo"], fila["w_ff"], str(fila["t_max"]),
                 fila["t_C2"], str(fila["t_jump_pos"]),
                 fila["salto_floor"], str(fila["t_jump_neg"])))
    print()
    print("Parte B: busqueda Goldilocks w=29,m=9")
    print("%4s %8s %8s %8s %10s"
          % ("t", "K_min", "K_max", "salto", "resultado"))
    for fila in recibo["parte_b_busqueda"]["casos"]:
        print("%4d %8d %8d %8d %10s"
              % (fila["t"], fila["K_min"], fila["K_max"],
                 fila["salto_floor"],
                 "ENCONTRADO" if fila["encontrado"]
                 else fila["motivo"]))


def verificar_recibo(recibo):
    fallos = []
    from portabilidad_multilimb import sha256_canonico
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256 no coincide")
    actual = construir_recibo()
    if recibo != actual:
        fallos.append("el recibo en disco no coincide con el recalculado")

    campos = recibo.get("parte_a_umbrales", {}).get("campos", [])
    if len(campos) != 5:
        fallos.append("A: se esperaban 5 cuerpos")
    for fila in campos:
        u = umbrales(fila["p"], fila["B"], fila["w_ff"])
        if fila["t_max"] != u["t_max"]:
            fallos.append("A: t_max en %s" % fila["cuerpo"])
        if fila["t_C2"] != u["t_C2"]:
            fallos.append("A: t_C2 en %s" % fila["cuerpo"])
        if fila["t_jump_pos"] != u["t_jump_pos"]:
            fallos.append("A: t_jump_pos en %s" % fila["cuerpo"])
        if fila["t_jump_neg"] != u["t_jump_neg"]:
            fallos.append("A: t_jump_neg en %s" % fila["cuerpo"])

    casos = recibo.get("parte_b_busqueda", {}).get("casos", [])
    esperado = {6: "salto_fuera_de_rango", 7: "salto_fuera_de_rango",
                8: "sin_solucion_acotada"}
    for fila in casos:
        if fila["encontrado"]:
            fallos.append("B: testigo encontrado en t=%d" % fila["t"])
        if fila["motivo"] != esperado.get(fila["t"]):
            fallos.append("B: motivo inesperado en t=%d" % fila["t"])
        if fila["t"] == 8 and not fila["c_mayor_que_L"]:
            fallos.append("B: t=8 sin obstruccion c > L")
    if "NO CONFIRMADO" not in recibo["parte_b_busqueda"]["veredicto"]:
        fallos.append("B: falta el veredicto NO CONFIRMADO")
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
        print("RC 0: recibo H_ZK_PORT_10 emitido en %s" % ruta)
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
        print("RC 1: H_ZK_PORT_10 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_10 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
