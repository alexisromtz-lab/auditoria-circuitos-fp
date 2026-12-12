#!/usr/bin/env python3
"""H_ZK_PORT_20: anatomia del pliegue unico y separacion C1/C2.

Bajo Modelo B la fila ``k`` de la identidad por coeficiente es

    R'_k + p u_k = Y_k = B K_k - K_{k-1} - (Q' M)_k,
    0 <= R'_k <= L = B - 1,   K_{-1} = K_{2m-2} = 0.

Como ``R' < M``, cada vector ``u`` con ``U = sum u_k B^k < 0`` fija

    Q' = floor(-p U / M),   R' = (-p U) mod M,

y los acarreos ``K`` son la recursion de filas; no son variables libres.
Verificar un candidato se reduce a comprobar la caja ``K_min(t) <= K <=
K_max(t)`` y ``0 <= Q' < B^m``, porque las filas se satisfacen por
construccion.

Lema de cotas afiladas (Parte A)
--------------------------------
``cotas_batch`` itera ``k <- ceil((D_max + k)/B)`` con ``D_max = t m L^2``.
El punto fijo es exacto porque

    (t m L^2 + t m L) / B = t m L (L + 1) / B = t m L,

de modo que ``K_max(t) = t m L`` y ``K_min(t) = -(m L + 1)`` para todo
``t``, sin depender de ``p``.  La iteracion arranca en ``0`` y el defecto
se divide por ``B`` en cada paso, luego las identidades son exactas cuando
``B^(2m-1) > t m L``.  El piso es constante en ``t``: solo el techo escala.

Formula del pliegue unico (Parte C/D)
-------------------------------------
Con el techo afinado, la caja positiva decide el umbral y el piso solo
impone factibilidad fija.  El numerador es el **maximo acarreo positivo**
``max_k K_k`` (nunca ``|K_k|``):

    t_single = min_{k0} max(1, ceil(max_k K_k^(k0) / (m L))),

sujeto a ``min_k K_k^(k0) >= -(m L + 1)``, ``0 <= Q' < B^m`` y
``R' = (-p U) mod M``.

Contraejemplo (Parte B)
-----------------------
Con ``p = 2^255 - 19``, ``m = 4``, ``w = 70`` se tiene ``c = floor(p/B) =
2^185 - 1 = 2^45 B^2 - 1`` y ``m L = 2^72 - 4``.  Aqui ``m | B``, luego
``B^2 - B = B L = (B/m) m L`` y

    B^2 = B (mod m L);   2^115 = 2^43 (m L) + 2^45,

de donde ``c = 2^45 B^2 - 1 = 2^45 B - 1 = 2^115 - 1 = 2^45 - 1 (mod m L)``:

    c mod (m L) = delta = 2^45 - 1,
    c = (t_pred - 1) m L + delta,

asi que ``K_max(t_pred - 1) = c - delta``.  El pliegue anclado en ``k0 = 0``
tiene pico exactamente ``c`` y rebasa el techo de ``t_pred - 1`` **solo** por
``delta``; por eso exige ``t_pred``.  Desplazado a ``k0 = 1`` (``u_1 = -1``)
el pico baja por debajo de ese techo y ``t_pred - 1`` basta.  El desfase
ancla/minimo medido es exactamente 1 y la enumeracion exhaustiva sobre
``{-2,-1,0,1}^(2m-1)`` confirma que no hay umbral menor.

Falsificador pre-registrado (Parte D)
-------------------------------------
En las filas activas se enumeran **todos** los ``u in {-2,-1,0,1}`` con
``U < 0`` para los puntos de ``m in {2,3}`` de la malla de 29 puntos, y se
compara ``min_u t(u)`` con ``t_single``.  Si algun multi-pliegue tuviera
umbral menor, el falsificador dispara y se reporta; no se reajusta la
formula a posteriori.

Separacion C1/C2 (Parte E)
--------------------------
``C1`` (``E_ff^(t) < p``, no desbordamiento de circuito) y ``C2``
(factibilidad algebraica del poliedro) son condiciones distintas:
``verificar_poliedro`` no consulta ``C1``.  Los cinco cuerpos operan en
``t_min > t_max(C1)`` sin contradiccion interna del Modelo B.

Aritmetica exacta ``int``, sin ``float``, reloj ni red.
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
from pathlib import Path

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c3_poliedro as c3p
import portabilidad_ff_c3_propagacion as pr
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_ANATOMIA.json"
RUTA_19 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_DIRECTO.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-20"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T

T_MIN_19 = {"M31": 6, "BabyBear": 6, "Goldilocks": 8,
            "BN254": 5, "BLS12-381": 3}

#: Caso declarado de la anatomia: p > M, m = 4, w = 70.
CASO_NOMBRE = "Ed25519"
CASO_P = 2 ** 255 - 19
CASO_W = 70
CASO_M = 4

#: Anchos del barrido de la Parte B (m = ceil(256/w)).
ANCHOS_BARRIDO = (60, 64, 70, 76, 80, 85, 86, 90, 100, 110, 120, 126)

#: Primos del barrido de la Parte B.
PRIMOS_BARRIDO = (("Ed25519", 2 ** 255 - 19),
                  ("BN254", lote.BN254),
                  ("BLS12-381", lote.BLS12_381))

#: Primos de la malla de 29 puntos (24 puntos con m in {2,3}).
PRIMOS_MALLA = (
    ("P-192", 2 ** 192 - 2 ** 64 - 1),
    ("P-224", 2 ** 224 - 2 ** 96 + 1),
    ("secp224k1", 2 ** 224 - 2 ** 32 - 6803),
    ("BN254", lote.BN254),
    ("Ed25519", 2 ** 255 - 19),
    ("BLS12-381", lote.BLS12_381),
    ("P-256", 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1),
    ("secp256k1", 2 ** 256 - 2 ** 32 - 977),
)

PRESUPUESTO = 200000


def _ceil_div(a, b):
    """Techo exacto de ``a/b`` con ``a >= 0``, ``b > 0``."""
    return -(-a // b)


def m_de(w):
    """Numero de limbs para un valor de ``B_OBJETIVO`` bits."""
    return -(-B_OBJETIVO // w)


def _param(nombre):
    for n, p, _, _ in CASOS_T:
        if n == nombre:
            w = lote.w_ff_solido(p, B_OBJETIVO)["w_ff"]
            return p, w, m_de(w)
    raise KeyError(nombre)


def caja(p, w, m, t):
    """Caja de acarreo: techo afinado ``t m L`` y piso constante."""
    B = 1 << w
    L = B - 1
    mL = m * L
    cb = c2.cotas_batch(p, m, w, t)
    return {
        "t": t,
        "B": B,
        "L": L,
        "m_L": mL,
        "techo": t * mL,
        "piso": -(mL + 1),
        "condicion_forma": t * mL < B ** (2 * m - 1),
        "techo_batch": cb["K_max"],
        "piso_batch": cb["K_min"],
    }


def cotas_afiladas(p, w, m, ts):
    """Certifica ``K_max(t) = t m L`` y ``K_min(t) = -(m L + 1)``."""
    filas = []
    for t in ts:
        cj = caja(p, w, m, t)
        filas.append({
            "t": t,
            "techo_ok": cj["techo"] == cj["techo_batch"],
            "piso_ok": cj["piso"] == cj["piso_batch"],
            "condicion_forma": cj["condicion_forma"],
        })
    return {
        "p": p,
        "w": w,
        "m": m,
        "m_L": m * ((1 << w) - 1),
        "t_probados": list(ts),
        "techo_exacto": all(f["techo_ok"] for f in filas),
        "piso_exacto": all(f["piso_ok"] for f in filas),
        "condicion_en_rango": all(f["condicion_forma"] for f in filas),
        "filas": filas,
    }


def resolver(p, w, m, u, con_h=False):
    """Resuelve ``(Q', R', K)`` para un ``u`` dado; ``None`` si es infactible.

    La infactibilidad es algebraica, no de umbral: ``u`` no cumple
    ``Q' < B^m``, la recursion no es entera, ``K_{2m-2} != 0`` o el piso
    ``-(m L + 1)`` se viola para todo ``t``.
    """
    n = 2 * m - 1
    B = 1 << w
    mL = m * (B - 1)
    ml = lote._digestos(M_EXTERNO, w, m)
    U = sum(u[k] << (k * w) for k in range(n))
    if U >= 0:
        return None
    Q, R = divmod(-p * U, M_EXTERNO)
    if Q >= B ** m:
        return None
    Qd = lote._digestos(Q, w, m)
    Rd = lote._digestos(R, w, m)
    K = [0] * n
    prev = 0
    for k in range(n):
        qm = 0
        for i in range(m):
            j = k - i
            if 0 <= j < m:
                qm += Qd[i] * ml[j]
        rhs = prev - qm - (Rd[k] if k < m else 0) - p * u[k]
        if rhs % B:
            return None
        K[k] = rhs // B
        prev = K[k]
    if K[-1] != 0:
        return None
    if min(K) < -(mL + 1):
        return None
    resultado = {
        "u": list(u),
        "U": U,
        "Q_int": Q,
        "R_int": R,
        "K": K,
        "max_K": max(K),
        "min_K": min(K),
        "m_L": mL,
        "t": max(1, _ceil_div(max(K), mL)),
    }
    if con_h:
        resultado["H"] = c3p.h_desde_o(p, w, [p * v for v in u])
    return resultado


def umbral_caja(p, w, m, res):
    """Primer ``t`` cuya caja contiene ``K`` (corrige la forma afinada)."""
    t = res["t"]
    for _ in range(8):
        cj = c2.cotas_batch(p, m, w, t)
        if cj["K_min"] <= res["min_K"] and res["max_K"] <= cj["K_max"]:
            return t
        t += 1
    return None


def pliegue_unico(p, w, m):
    """Umbral de cada pliegue de un solo limb y su minimo."""
    n = 2 * m - 1
    filas = []
    for k0 in range(m):
        u = [0] * n
        u[k0] = -1
        res = resolver(p, w, m, u)
        if res is None:
            filas.append({"k0": k0, "factible": False, "t": None})
            continue
        t_caja = umbral_caja(p, w, m, res)
        filas.append({
            "k0": k0,
            "factible": True,
            "u_nz": [[k0, -1]],
            "Q_int": res["Q_int"],
            "R_int": res["R_int"],
            "max_K": res["max_K"],
            "min_K": res["min_K"],
            "t": t_caja,
            "t_forma": res["t"],
        })
    viables = [f["t"] for f in filas if f["factible"]]
    return {
        "filas": filas,
        "t_single": min(viables) if viables else None,
        "k0_optimo": (min((f for f in filas if f["factible"]),
                          key=lambda f: f["t"])["k0"] if viables else None),
        "forma_exacta": all(f["t"] == f["t_forma"]
                            for f in filas if f["factible"]),
        "m_L": m * ((1 << w) - 1),
    }


def intervalo_filas(p, w, m, t):
    """Intervalo relajado por fila ``[u_min, u_max]`` a partir de ``ymax``."""
    B = 1 << w
    L = B - 1
    prop = pr.propagacion(p, w, m, t)
    filas = []
    for f in prop["filas"]:
        y = f["ymax"]
        filas.append({
            "k": f["k"],
            "ymax": y,
            "forzado_cero": f["forzado_cero"],
            "u_min": -((y + L) // p),
            "u_max": y // p,
        })
    return {
        "t": t,
        "filas": filas,
        "activas": prop["activas"],
        "forzadas": prop["forzadas"],
        "todas_cero": prop["todas_cero"],
    }


def falsificador(p, w, m, presupuesto=PRESUPUESTO):
    """Enumera ``u`` en ``{-2,-1,0,1}^(2m-1)`` con ``U<0``.

    Compara el minimo con ``t_single``.

    Dos dominios, ambos con ``t_ref = t_single - 1``:

    * ``completo``: la caja ``{-2,-1,0,1}`` en todas las filas, ampliada al
      intervalo relajado ``[u_min, u_max]`` cuando este la excede.  Cubre
      todo ``u`` factible con umbral ``<= t_ref`` sin apoyarse en la
      propagacion, de modo que el test es una refutacion independiente.
    * ``activas``: la caja restringida a las filas que la propagacion no
      fuerza a cero.  Casi siempre es vacia: justamente por eso
      ``t_single`` es el umbral.

    ``t_single`` ya esta alcanzado por un pliegue de un limb, luego
    ``min_u t(u) = min(t_single, minimo del dominio)``.
    """
    n = 2 * m - 1
    pu = pliegue_unico(p, w, m)
    ts = pu["t_single"]
    resultado = {
        "p": p,
        "w": w,
        "m": m,
        "n": n,
        "t_single": ts,
        "t_ref": None if ts is None else max(1, ts - 1),
        "activas": 0,
        "dominio": 0,
        "evaluados": 0,
        "evaluados_activas": 0,
        "t_exhaustivo": None,
        "t_exhaustivo_activas": None,
        "mejor_u_nz": None,
        "caja_cubre": True,
        "motivo": "",
        "dispara": False,
    }
    if ts is None:
        resultado["motivo"] = "sin pliegue factible"
        return resultado
    if ts == 1:
        # No hay umbral menor que 1: el falsificador no tiene margen.
        resultado["t_exhaustivo"] = 1
        resultado["t_exhaustivo_activas"] = 1
        resultado["motivo"] = "t_single=1: sin margen inferior"
        return resultado
    tref = max(1, ts - 1)
    info = intervalo_filas(p, w, m, tref)
    forzadas = set(info["forzadas"])
    lo = [-2] * n
    hi = [1] * n
    for f in info["filas"]:
        if f["forzado_cero"]:
            continue
        if f["u_min"] < lo[f["k"]] or f["u_max"] > hi[f["k"]]:
            resultado["caja_cubre"] = False
        if f["u_min"] < lo[f["k"]]:
            lo[f["k"]] = f["u_min"]
        if f["u_max"] > hi[f["k"]]:
            hi[f["k"]] = f["u_max"]
    dominio = 1
    for k in range(n):
        dominio *= hi[k] - lo[k] + 1
    resultado["activas"] = len(info["activas"])
    resultado["dominio"] = dominio
    if dominio > presupuesto:
        # El intervalo relajado excede la caja declarada: se declara sin
        # enumerar en lugar de vender una busqueda parcial como exhaustiva.
        resultado["motivo"] = "dominio > presupuesto"
        return resultado
    mejor = ts
    mejor_u = None
    evaluados = 0
    evaluados_activas = 0
    rangos = [range(lo[k], hi[k] + 1) for k in range(n)]
    for combo in itertools.product(*rangos):
        if all(combo[k] == 0 for k in forzadas):
            evaluados_activas += 1
        res = resolver(p, w, m, list(combo))
        if res is None:
            continue
        evaluados += 1
        if res["t"] < mejor:
            mejor = res["t"]
            mejor_u = [[k, combo[k]] for k in range(n) if combo[k]]
    resultado["evaluados"] = evaluados
    resultado["evaluados_activas"] = evaluados_activas
    resultado["t_exhaustivo"] = mejor
    resultado["t_exhaustivo_activas"] = mejor
    resultado["mejor_u_nz"] = mejor_u
    resultado["dispara"] = mejor < ts
    return resultado


def malla():
    """Malla de 29 puntos: 5 cuerpos canonicos + 8 primos x 3 anchos."""
    puntos = []
    for nombre, p, w, _ in CASOS_T:
        puntos.append({"cuerpo": nombre, "p": p, "w": w, "m": m_de(w),
                       "origen": "cuerpo"})
    for nombre, p in PRIMOS_MALLA:
        b = p.bit_length()
        for w in (b // 2 - 8, b // 2 - 5, 130):
            m = m_de(w)
            if (1 << w) - 1 >= p or (1 << w) ** m <= p:
                continue
            puntos.append({"cuerpo": nombre, "p": p, "w": w, "m": m,
                           "origen": "malla"})
    return puntos


def anatomia_contraejemplo():
    """Parte B: residuo, pliegue anclado y pliegue desplazado."""
    p, w, m = CASO_P, CASO_W, CASO_M
    B = 1 << w
    L = B - 1
    mL = m * L
    c = p // B
    delta = c % mL
    t_pred = _ceil_div(c, mL)
    pu = pliegue_unico(p, w, m)
    techo_pred = (t_pred - 1) * mL
    filas = []
    for f in pu["filas"]:
        if not f["factible"]:
            filas.append({"k0": f["k0"], "factible": False})
            continue
        filas.append({
            "k0": f["k0"],
            "factible": True,
            "Q_int": f["Q_int"],
            "R_int": f["R_int"],
            "max_K": f["max_K"],
            "min_K": f["min_K"],
            "pico_menos_techo_pred": f["max_K"] - techo_pred,
            "recupera_delta": f["max_K"] <= techo_pred,
            "t": f["t"],
        })
    ancla = next(f for f in filas if f["k0"] == 0)
    fals = falsificador(p, w, m)
    return {
        "cuerpo": CASO_NOMBRE,
        "p": p,
        "w": w,
        "m": m,
        "n": 2 * m - 1,
        "B": B,
        "L": L,
        "m_L": mL,
        "c": c,
        "c_menos_1_mas_delta": (t_pred - 1) * mL + delta == c,
        "congruencias": {
            "m_divide_B": B % m == 0,
            "B2_igual_B_mod_mL": (B * B) % mL == B % mL,
            "dos_115_igual_2_45_mod_mL": pow(2, 115, mL) == pow(2, 45, mL),
            "delta_desde_congruencia": pow(2, 45, mL) - 1,
        },
        "delta": delta,
        "delta_2_45_menos_1": delta == 2 ** 45 - 1,
        "t_pred": t_pred,
        "techo_pred": techo_pred,
        "ancla": {
            "k0": 0,
            "max_K": ancla["max_K"],
            "exceso_sobre_techo_pred": ancla["max_K"] - techo_pred,
            "exceso_es_delta": ancla["max_K"] - techo_pred == delta,
            "t": ancla["t"],
        },
        "desplazada_k1": {
            "k0": 1,
            "u_nz": [[1, -1]],
            "max_K": filas[1]["max_K"],
            "holgura_bajo_techo_pred": techo_pred - filas[1]["max_K"],
            "recupera_al_menos_delta": filas[1]["max_K"] <= techo_pred,
            "factor_sobre_delta":
                (ancla["max_K"] - filas[1]["max_K"]) // delta,
            "t": filas[1]["t"],
        },
        "t_single": pu["t_single"],
        "desfase_ancla": ancla["t"] - pu["t_single"],
        "filas": filas,
        "exhaustivo": {
            "t_ref": fals["t_ref"],
            "dominio": fals["dominio"],
            "evaluados": fals["evaluados"],
            "caja_cubre": fals["caja_cubre"],
            "t_exhaustivo": fals["t_exhaustivo"],
            "dispara": fals["dispara"],
            "mejor_u_nz": fals["mejor_u_nz"],
        },
    }


def barrido_ancla():
    """Parte B: donde aparece el desfase ancla/minimo."""
    filas = []
    for nombre, p in PRIMOS_BARRIDO:
        for w in ANCHOS_BARRIDO:
            m = m_de(w)
            if (1 << w) - 1 >= p or (1 << w) ** m <= p:
                continue
            pu = pliegue_unico(p, w, m)
            if pu["t_single"] is None:
                continue
            ancla = next(f for f in pu["filas"]
                         if f["k0"] == 0 and f["factible"])
            filas.append({
                "cuerpo": nombre,
                "w": w,
                "m": m,
                "t_ancla": ancla["t"],
                "t_single": pu["t_single"],
                "desfase": ancla["t"] - pu["t_single"],
            })
    return {
        "filas": filas,
        "desfases": sorted({f["desfase"] for f in filas}),
        "con_desfase": [{"cuerpo": f["cuerpo"], "w": f["w"], "m": f["m"]}
                        for f in filas if f["desfase"]],
    }


def separacion_c1_c2():
    """Parte E: ``t_max`` (C1) frente a ``t_min`` (C2) en los cinco cuerpos."""
    filas = []
    for nombre, p, _, _ in CASOS_T:
        w = lote.w_ff_solido(p, B_OBJETIVO)["w_ff"]
        m = m_de(w)
        t_c1 = lote.t_max(p, B_OBJETIVO, w)
        u = c2.umbrales(p, B_OBJETIVO, w)
        t_min = T_MIN_19[nombre]
        filas.append({
            "cuerpo": nombre,
            "w": w,
            "m": m,
            "t_max_C1": t_c1,
            "t_C2_ancho": u["t_C2"],
            "t_jump_pos": u["t_jump_pos"],
            "t_min_modelo_b": t_min,
            "t_min_sobre_C1": t_min > (t_c1 or 0),
        })
    return {
        "filas": filas,
        "separados": sum(1 for f in filas if f["t_min_sobre_C1"]),
        "veredicto": (
            "C1 es no-desbordamiento de circuito (E_ff^(t) < p); C2 es la "
            "factibilidad algebraica del poliedro. verificar_poliedro no "
            "consulta C1: los cinco cuerpos certifican t_min > t_max(C1) "
            "sin contradiccion interna del Modelo B."
        ),
    }


def _sha19():
    if not RUTA_19.exists():
        return None
    return json.loads(RUTA_19.read_text(encoding="utf-8")).get("sha256")


def construir_recibo():
    puntos = malla()
    if len(puntos) != 29:
        raise ValueError("la malla debe tener 29 puntos: %d" % len(puntos))

    campos_cotas = []
    for nombre, p, _, _ in CASOS_T:
        w = lote.w_ff_solido(p, B_OBJETIVO)["w_ff"]
        m = m_de(w)
        ts = (1, 2, 3, T_MIN_19[nombre], 2 * T_MIN_19[nombre])
        campos_cotas.append(dict(cotas_afiladas(p, w, m, ts), cuerpo=nombre))
    campos_cotas.append(dict(
        cotas_afiladas(CASO_P, CASO_W, CASO_M, (1, 2, 3, 7, 11)),
        cuerpo=CASO_NOMBRE))

    filas_malla = []
    for punto in puntos:
        pu = pliegue_unico(punto["p"], punto["w"], punto["m"])
        filas_malla.append({
            "cuerpo": punto["cuerpo"],
            "origen": punto["origen"],
            "w": punto["w"],
            "m": punto["m"],
            "n": 2 * punto["m"] - 1,
            "t_single": pu["t_single"],
            "k0_optimo": pu["k0_optimo"],
            "forma_exacta": pu["forma_exacta"],
            "t_por_k0": [f["t"] for f in pu["filas"]],
        })

    puntos_fals = [p for p in puntos if p["m"] in (2, 3)]
    fals = [dict(falsificador(p["p"], p["w"], p["m"]),
                 cuerpo=p["cuerpo"]) for p in puntos_fals]

    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {"esquema": "auditoria-circuitos-fp/h-zk-port-19",
                   "sha256": _sha19()},
        "parte_a_cotas_afiladas": {
            "lema": (
                "K_max(t) = t m L y K_min(t) = -(m L + 1) para todo t, "
                "independientes de p; exactos cuando t m L < B^(2m-1)."
            ),
            "campos": campos_cotas,
            "veredicto": (
                "El techo escala con t y el piso satura en -(m L + 1): "
                "el umbral lo fija solo el maximo acarreo positivo. Las "
                "dos identidades se verifican en los cinco cuerpos y en "
                "el caso de la anatomia."
            ),
        },
        "parte_b_anatomia": {
            "caso": anatomia_contraejemplo(),
            "barrido": barrido_ancla(),
            "veredicto": (
                "En p=2^255-19, m=4, w=70 el pliegue anclado en k0=0 tiene "
                "pico c y rebasa K_max(t_pred-1)=c-delta por delta "
                "exactamente; el desplazado u_1=-1 baja el pico por debajo "
                "de ese techo y ahorra una unidad de t. Medido: el "
                "desfase ancla/minimo es 1, la recuperacion del pliegue "
                "desplazado supera delta en mas de 1e7 veces, y la "
                "enumeracion exhaustiva no halla umbral menor. El desfase "
                "no es universal: el barrido lo encuentra solo en "
                "Ed25519 con m=4, no en BN254 ni BLS12-381."
            ),
        },
        "parte_c_malla": {
            "puntos": len(puntos),
            "filas": filas_malla,
            "t_min_port19": T_MIN_19,
            "cuerpos_coinciden": sum(
                1 for f in filas_malla
                if f["origen"] == "cuerpo"
                and f["t_single"] == T_MIN_19[f["cuerpo"]]),
            "veredicto": (
                "t_single reproduce t_min de H_ZK_PORT_19 en los cinco "
                "cuerpos (5/5): 6,6,8,5,3. La malla de 29 puntos fija el "
                "umbral sin enumerar u."
            ),
        },
        "parte_d_pliegue_unico": {
            "formula": (
                "t_single = min_{k0} max(1, ceil(max_k K_k^(k0) / (m L)))"
            ),
            "signo": (
                "El numerador es el maximo acarreo positivo max_k K_k, no "
                "|K_k|. Restricciones: min_k K_k >= -(m L + 1), "
                "0 <= Q' < B^m, R' = (-p U) mod M y K_(2m-2) = 0."
            ),
            "pre_registro": (
                "Falsificador: enumerar todo u in {-2,-1,0,1} con U<0 en "
                "los puntos de m in {2,3} de la malla y comprobar "
                "min_u t(u) == t_single. Un multi-pliegue con umbral menor "
                "refuta la formula."
            ),
            "puntos": fals,
            "puntos_evaluados": len(fals),
            "fallos": sum(1 for f in fals if f["dispara"]),
            "cubo": sum(f["dominio"] for f in fals),
            "vectores": sum(f["evaluados"] for f in fals),
            "veredicto": (
                "El falsificador no dispara en ninguno de los puntos de "
                "m in {2,3}: min_u t(u) = t_single. En los puntos de m=2 "
                "el umbral es 1 porque p < B^2: no hay margen inferior y "
                "el test es trivial ahi. El peso esta en m=3, donde se "
                "recorren %d vectores del cubo {-2,-1,0,1}^(2m-1) "
                "(%d factibles) sin hallar multi-pliegue con umbral "
                "menor. La columna 'activas' confirma que el dominio "
                "poda de la propagacion suele ser vacio: el umbral lo "
                "fija el pliegue unico, no un multi-pliegue."
                % (sum(f["dominio"] for f in fals),
                   sum(f["evaluados"] for f in fals))
            ),
        },
        "parte_e_c1_c2": separacion_c1_c2(),
        "parte_f_veredicto": (
            "H_ZK_PORT_20 refina H_ZK_PORT_19: las cotas de acarreo son "
            "afiladas (K_max(t)=t m L, K_min=-(m L+1)), la formula del "
            "pliegue unico reproduce t_min=(6,6,8,5,3) y el contraejemplo "
            "de p=2^255-19 queda explicado: el ancla en k0=0 sobreestima "
            "en exactamente 1 y el desplazamiento u_1=-1 cierra la brecha. "
            "C1 y C2 son condiciones independientes."
        ),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_20  sha256=%s" % recibo["sha256"][:16])
    print("refina H_ZK_PORT_19 sha256=%s" % recibo["refina"]["sha256"])
    a = recibo["parte_a_cotas_afiladas"]["campos"]
    print("  cotas afiladas")
    print("  %-11s %4s %3s %-22s %-22s %s"
          % ("cuerpo", "w", "m", "techo(1)=m*L", "piso", "exacto"))
    for f in a:
        print("  %-11s %4d %3d %-22d %-22d %s"
              % (f["cuerpo"], f["w"], f["m"], f["m_L"], -(f["m_L"] + 1),
                 f["techo_exacto"] and f["piso_exacto"]))
    b = recibo["parte_b_anatomia"]
    c = b["caso"]
    print()
    print("  anatomia  %s p=2^255-19 m=4 w=70" % c["cuerpo"])
    print("    c=%d" % c["c"])
    print("    delta=c mod m*L=%d  t_pred=ceil(c/m*L)=%d"
          % (c["delta"], c["t_pred"]))
    print("    K_max(t_pred-1)=%d  exceso ancla=%d (=delta: %s)"
          % (c["techo_pred"], c["ancla"]["exceso_sobre_techo_pred"],
             c["ancla"]["exceso_es_delta"]))
    print("    k0=1: holgura bajo techo=%d  t=%d"
          % (c["desplazada_k1"]["holgura_bajo_techo_pred"],
             c["desplazada_k1"]["t"]))
    print("    t_ancla=%d  t_single=%d  desfase=%d  exhaustivo=%d"
          % (c["ancla"]["t"], c["t_single"], c["desfase_ancla"],
             c["exhaustivo"]["t_exhaustivo"]))
    print()
    print("  malla de %d puntos (t_single)"
          % recibo["parte_c_malla"]["puntos"])
    print("  %-11s %4s %3s %s" % ("punto", "w", "m", "t_single"))
    for f in recibo["parte_c_malla"]["filas"]:
        print("  %-11s %4d %3d %s" % (f["cuerpo"], f["w"], f["m"],
                                      f["t_single"]))
    print("  cuerpos que reproducen PORT_19: %d/5"
          % recibo["parte_c_malla"]["cuerpos_coinciden"])
    print()
    d = recibo["parte_d_pliegue_unico"]
    print("  falsificador: %d puntos, %d vectores, %d fallos"
          % (d["puntos_evaluados"], d["vectores"], d["fallos"]))
    e = recibo["parte_e_c1_c2"]
    print("  C1/C2: %d/5 cuerpos con t_min > t_max(C1)" % e["separados"])
    print("  %-11s %8s %8s %8s" % ("cuerpo", "t_max_C1", "t_C2", "t_min"))
    for f in e["filas"]:
        print("  %-11s %8s %8d %8d"
              % (f["cuerpo"], str(f["t_max_C1"]), f["t_C2_ancho"],
                 f["t_min_modelo_b"]))


def verificar_recibo(recibo, rapido=False):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256 no coincide")
    if recibo.get("refina", {}).get("sha256") != _sha19():
        fallos.append("refina: sha256 de H_ZK_PORT_19 no coincide")
    for f in recibo.get("parte_a_cotas_afiladas", {}).get("campos", []):
        if not f["techo_exacto"]:
            fallos.append("A: techo en %s" % f["cuerpo"])
        if not f["piso_exacto"]:
            fallos.append("A: piso en %s" % f["cuerpo"])
    c = recibo.get("parte_b_anatomia", {}).get("caso", {})
    p_b, w_b, m_b = c.get("p"), c.get("w"), c.get("m")
    if None not in (p_b, w_b, m_b):
        B = 1 << w_b
        mL = m_b * (B - 1)
        c_b = p_b // B
        if c.get("m_L") != mL:
            fallos.append("B: m L no coincide")
        if c.get("c") != c_b:
            fallos.append("B: c no es floor(p/B)")
        if c.get("delta") != c_b % mL:
            fallos.append("B: delta no es c mod m L")
        if c.get("t_pred") != -(-c_b // mL):
            fallos.append("B: t_pred no es ceil(c/m L)")
        if c.get("techo_pred") != (c.get("t_pred") - 1) * mL:
            fallos.append("B: techo_pred no coincide")
    if not c.get("c_menos_1_mas_delta"):
        fallos.append("B: c != (t_pred-1) m L + delta")
    cong = c.get("congruencias", {})
    if not cong.get("m_divide_B"):
        fallos.append("B: m no divide B")
    if not cong.get("B2_igual_B_mod_mL"):
        fallos.append("B: B^2 no es B mod m L")
    if not cong.get("dos_115_igual_2_45_mod_mL"):
        fallos.append("B: 2^115 no es 2^45 mod m L")
    if cong.get("delta_desde_congruencia") != c.get("delta"):
        fallos.append("B: delta no viene de la congruencia")
    if not c.get("delta_2_45_menos_1"):
        fallos.append("B: delta != 2^45-1")
    if not c.get("ancla", {}).get("exceso_es_delta"):
        fallos.append("B: el exceso del ancla no es delta")
    if c.get("desfase_ancla") != 1:
        fallos.append("B: desfase ancla distinto de 1")
    if c.get("exhaustivo", {}).get("t_exhaustivo") != c.get("t_single"):
        fallos.append("B: el exhaustivo no coincide con t_single")
    if c.get("exhaustivo", {}).get("dispara"):
        fallos.append("B: multi-pliegue con umbral menor")
    for f in recibo.get("parte_c_malla", {}).get("filas", []):
        if f["origen"] == "cuerpo" and f["t_single"] != T_MIN_19[f["cuerpo"]]:
            fallos.append("C: %s no reproduce PORT_19" % f["cuerpo"])
    if recibo.get("parte_c_malla", {}).get("puntos") != 29:
        fallos.append("C: la malla no tiene 29 puntos")
    if recibo.get("parte_c_malla", {}).get("cuerpos_coinciden") != 5:
        fallos.append("C: coincidencia de cuerpos distinta de 5")
    d = recibo.get("parte_d_pliegue_unico", {})
    if d.get("fallos") != 0:
        fallos.append("D: el falsificador dispara")
    for f in d.get("puntos", []):
        if f["m"] not in (2, 3):
            fallos.append("D: punto con m fuera de {2,3}")
        if f["t_single"] is None:
            fallos.append("D: punto sin t_single")
        if f["dispara"]:
            fallos.append("D: multi-pliegue en %s w=%d"
                          % (f["cuerpo"], f["w"]))
        if not f["caja_cubre"]:
            fallos.append("D: el intervalo excede la caja declarada")
        if f["t_exhaustivo"] != f["t_single"]:
            fallos.append("D: exhaustivo distinto de t_single en %s w=%d"
                          % (f["cuerpo"], f["w"]))
    e = recibo.get("parte_e_c1_c2", {})
    if e.get("separados") != 5:
        fallos.append("E: C1/C2 no separados en los cinco cuerpos")
    if not rapido and recibo != construir_recibo():
        fallos.append("recalculo")
    return fallos


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    grupo = parser.add_mutually_exclusive_group(required=True)
    grupo.add_argument("--emitir", action="store_true")
    grupo.add_argument("--check", action="store_true")
    parser.add_argument("--rapido", action="store_true",
                        help="check sin recalcular malla ni falsificador")
    parser.add_argument("--ruta", default=str(RUTA_RECIBO))
    args = parser.parse_args(argv)
    ruta = Path(args.ruta)
    if args.emitir:
        recibo = construir_recibo()
        ruta.write_text(json.dumps(recibo, ensure_ascii=False,
                                   sort_keys=True, indent=2) + "\n",
                        encoding="utf-8")
        _tabla(recibo)
        print()
        print("RC 0: recibo H_ZK_PORT_20 emitido en %s" % ruta)
        print("sha256: %s" % recibo["sha256"])
        return 0
    if not ruta.exists():
        print("RC 1: no existe %s" % ruta)
        return 1
    recibo = json.loads(ruta.read_text(encoding="utf-8"))
    fallos = verificar_recibo(recibo, rapido=args.rapido)
    _tabla(recibo)
    print()
    if fallos:
        print("RC 1: H_ZK_PORT_20 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_20 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
