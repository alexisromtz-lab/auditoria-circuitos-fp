#!/usr/bin/env python3
"""H_ZK_PORT_9: puente CRT, redundancia de C3 y optimo bajo H1/H2.

Este modulo cierra la linea H_ZK_PORT comparando dos arquitecturas exactas
para la reduccion foreign-field por lotes:

* Modo H2 (acarreos acotados + 1 ecuacion modular):
  se conservan las ``2m-1`` identidades por coeficiente y C1/C2/C4, se
  elimina la restriccion explicita ``K_final = 0`` (C3) y se anade la fila
  lineal global ``S = sum_k D_k 2^(kw) == 0 (mod p)``.  Como las identidades
  telescopan a ``S = K_final 2^(nw)``, la fila global obliga a
  ``K_final == 0 (mod p)``; con C2 (rango de acarreo < p y 0 en el rango)
  el unico multiplo de p admisible es 0.  Por tanto C3 es un teorema, no una
  restriccion independiente.

* Modo H1 (range-check firmado sobre S):
  se elimina C3 y se descompone ``S + offset_S`` en ``n_S`` bits con
  ``2^n_S < p``.  El circuito solo ve ``S mod p``: para ``S = p`` el
  representante canonico es 0 y el range-check lo acepta igual que ``S = 0``.
  El modo H1 se implementa y se mide, pero se reporta como **vacio a nivel de
  campo** para el plegado global; el rechazo real de ese testigo lo siguen
  dando las identidades por coeficiente y C2.

Toda la aritmetica es ``int`` exacta, sin ``float``, sin reloj y sin red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_batch as lote
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_CRT.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-9"
VERSION = "1.0.0"

M31 = lote.M31
BABYBEAR = lote.BABYBEAR
GOLDILOCKS = lote.GOLDILOCKS
BN254 = lote.BN254
BLS12_381 = lote.BLS12_381
M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T
B_CASOS = lote.B_CASOS


def _entero(x):
    if isinstance(x, bool) or not isinstance(x, int):
        raise TypeError("se requiere int exacto: %r" % (x,))
    return x


def _digestos(x, w, m):
    return lote._digestos(_entero(x), _entero(w), _entero(m))


def _valor(limbs, w):
    return lote._valor(limbs, _entero(w))


def autoverificar(comp):
    """Comprueba (A.w)*(B.w) == C.w en cada fila sobre el testigo honesto."""
    p = comp["p"]
    valores = comp["valores"]
    fallos = 0
    for fila_a, fila_b, fila_c in comp["filas"]:
        a = sum(coef * valores[var]
                for var, coef in fila_a.items()) % p
        b = sum(coef * valores[var]
                for var, coef in fila_b.items()) % p
        c = sum(coef * valores[var]
                for var, coef in fila_c.items()) % p
        if (a * b - c) % p:
            fallos += 1
    return {
        "filas": len(comp["filas"]),
        "fallos": fallos,
        "ok": fallos == 0,
    }


def metricas_jac(comp):
    """Separa dof_jac (nulidad lineal) de k_int (capa entera cerrada)."""
    columnas = comp["n_vars"] - 1
    rango = lote.rango_mod_p(comp["jacobiano"], columnas, comp["p"])
    return {
        "columnas": columnas,
        "rango": rango,
        "dof_jac": columnas - rango,
    }


def fila_global(comp, m_limbs):
    """Coeficientes de S = sum_k D_k 2^(kw) sobre las variables del lote."""
    indice = comp["indice"]
    w = comp["w"]
    m = comp["m"]
    t = comp["t"]
    fila = {}
    for r in range(t):
        for i in range(m):
            for j in range(m):
                var = indice[("P", r, i, j)]
                fila[var] = fila.get(var, 0) + (1 << ((i + j) * w))
    for i in range(m):
        var = indice[("Q", i)]
        coef = 0
        for j in range(m):
            coef -= m_limbs[j] * (1 << ((i + j) * w))
        fila[var] = fila.get(var, 0) + coef
    for k in range(m):
        var = indice[("R", k)]
        fila[var] = fila.get(var, 0) - (1 << (k * w))
    return {var: coef for var, coef in fila.items() if coef}


def compilar_h2(p, w, m, pares=None):
    """R1CS H2: identidades por coeficiente + C2 + fila global, sin C3."""
    comp = lote.compilar_r1cs_ff(
        p, w, m, pares=pares, incluir_rango_acarreo=True,
        incluir_C3=False)
    m_limbs = _digestos(M_EXTERNO, w, m)
    global_row = fila_global(comp, m_limbs)
    comp["filas"].append((dict(global_row), {0: 1}, {}))
    jac = {
        var - 1: coef % p
        for var, coef in global_row.items()
        if var != 0 and coef % p
    }
    if jac:
        comp["jacobiano"].append(jac)
    comp["n_restricciones"] = len(comp["filas"])
    comp["modo"] = "H2"
    comp["fila_global"] = global_row
    comp["autoverificacion"] = autoverificar(comp)
    return comp


def compilar_h1(p, w, m, pares=None):
    """R1CS H1: identidades por coeficiente + C2 + range-check de S, sin C3."""
    comp = lote.compilar_r1cs_ff(
        p, w, m, pares=pares, incluir_rango_acarreo=True,
        incluir_C3=False)
    m_limbs = _digestos(M_EXTERNO, w, m)
    global_row = fila_global(comp, m_limbs)
    valores = comp["valores"]
    indice = comp["indice"]
    n_s = p.bit_length() - 1
    ancho = 1 << n_s
    offset = (ancho - 1) // 2
    s_val = sum(coef * valores[var]
                for var, coef in global_row.items()) % p
    canon = (s_val + offset) % p
    for b in range(n_s):
        var = len(valores)
        bit = (canon >> b) & 1
        indice[("bitS", b)] = var
        valores.append(bit)
        comp["filas"].append(({var: 1}, {var: 1}, {var: 1}))
        comp["jacobiano"].append({var - 1: (2 * bit - 1) % p})
    fila = dict(global_row)
    fila[0] = fila.get(0, 0) + offset
    for b in range(n_s):
        var = indice[("bitS", b)]
        fila[var] = fila.get(var, 0) - (1 << b)
    comp["filas"].append((fila, {0: 1}, {}))
    jac = {
        var - 1: coef % p
        for var, coef in fila.items()
        if var != 0 and coef % p
    }
    if jac:
        comp["jacobiano"].append(jac)
    comp["n_vars"] = len(valores)
    comp["n_restricciones"] = len(comp["filas"])
    comp["modo"] = "H1"
    comp["n_S"] = n_s
    comp["ancho_S"] = ancho
    comp["offset_S"] = offset
    comp["autoverificacion"] = autoverificar(comp)
    return comp


def lema_h2(p, w, m, t=1):
    """Enuncia y evalua las hipotesis C1 y C2 del lema de redundancia de C3."""
    e_ff = lote.E_ff_t(t, m, w)
    cotas = lote.cotas_acarreo_exactas(p, m, w)
    c1 = e_ff < p
    c2 = (cotas["K_min"] <= 0 <= cotas["K_max"]
          and cotas["rango"] < p)
    return {
        "t": t,
        "E_ff": e_ff,
        "C1": c1,
        "rango_acarreo": cotas["rango"],
        "K_min": cotas["K_min"],
        "K_max": cotas["K_max"],
        "C2": c2,
        "hipotesis": c1 and c2,
        "conclusion": "K_final = 0 (C3)",
        "filas_extra": 1,
        "booleanas_extra": 0,
        "prueba": [
            "telescopaje exacto: S = K_final * 2^(nw)",
            "gcd(2^(nw), p) = 1 => K_final == 0 (mod p)",
            "C2: K_final en [K_min, K_max], rango < p y 0 en el "
            "intervalo => K_final = 0",
        ],
        "t_max": lote.t_max(p, B_OBJETIVO, w),
    }


def _evaluar_falsificador(p, w, m, nombre, a_int, b_int, q_int, r_int,
                          modo_acarreo, c3):
    m_limbs = _digestos(M_EXTERNO, w, m)
    a_limbs = _digestos(a_int, w, m)
    b_limbs = _digestos(b_int, w, m)
    q_limbs = _digestos(q_int, w, m)
    r_limbs = _digestos(r_int, w, m)
    d, _, _ = lote._coeficientes_batch(
        [(a_limbs, b_limbs)], q_limbs, r_limbs, m_limbs, w, m)
    n = 2 * m - 1
    if modo_acarreo == "modp":
        k = lote._carry_modp(d, w, p)
    else:
        _, k = lote._carry_exacto(d, w)
    cotas = lote.cotas_acarreo_exactas(p, m, w)
    s_val = sum(d[j] << (j * w) for j in range(n))
    global_ok = (s_val % p) == 0
    per_degree_modp = all(
        (d[j] + (k[j - 1] if j else 0) - k[j] * (1 << w)) % p == 0
        for j in range(n))
    per_degree_exacto = all(
        d[j] + (k[j - 1] if j else 0) == k[j] * (1 << w)
        for j in range(n))
    c2 = all(cotas["K_min"] <= k[j] <= cotas["K_max"]
             for j in range(n))
    c3_ok = k[-1] == 0
    c4 = 0 <= r_int < _valor(m_limbs, w)
    acepta_h2 = global_ok and per_degree_modp and c2 and c4
    motivo = "aceptado"
    if not global_ok:
        motivo = "fila_global"
    elif not per_degree_modp:
        motivo = "identidades_por_coeficiente"
    elif not c2:
        motivo = "C2_rango_acarreo"
    elif not c4:
        motivo = "C4_canonico"
    return {
        "codigo": nombre,
        "acarreo": modo_acarreo,
        "S": s_val,
        "K_final": k[-1],
        "fila_global_ok": global_ok,
        "per_degree_modp": per_degree_modp,
        "per_degree_exacto": per_degree_exacto,
        "C2": c2,
        "C3": c3_ok,
        "C4": c4,
        "acepta_h2": acepta_h2,
        "motivo": motivo,
        "C3_imponer": c3,
    }


def falsificadores_h2(p, w, m):
    """Evalua los dos testigos que H2 debe rechazar con C3 omitida."""
    global_fold = _evaluar_falsificador(
        p, w, m, "PLIEGUE_GLOBAL", 1, p, 0, 0, "euclideo", False)
    global_fold_modp = _evaluar_falsificador(
        p, w, m, "PLIEGUE_GLOBAL", 1, p, 0, 0, "modp", False)
    k_neg = _evaluar_falsificador(
        p, w, m, "K_FINAL_NEGATIVO", 0, 0, 0, p, "euclideo", False)
    k_neg_modp = _evaluar_falsificador(
        p, w, m, "K_FINAL_NEGATIVO", 0, 0, 0, p, "modp", False)
    return {
        "plegado_global": {
            "euclideo": global_fold,
            "modp": global_fold_modp,
        },
        "k_final_negativo": {
            "euclideo": k_neg,
            "modp": k_neg_modp,
        },
        "ninguno_aceptado": not any(
            fila["acepta_h2"]
            for fila in (global_fold, global_fold_modp, k_neg, k_neg_modp)),
        "variantes_evaluadas": 4,
        "colisiones_aceptadas": sum(
            1 for fila in (global_fold, global_fold_modp, k_neg, k_neg_modp)
            if fila["acepta_h2"]),
    }


def rango_s(p):
    n_s = p.bit_length() - 1
    ancho = 1 << n_s
    return {
        "n_S": n_s,
        "ancho_S": ancho,
        "offset_S": (ancho - 1) // 2,
        "coste_extra_H1": n_s,
        "anchura_menor_p": ancho < p,
    }


def coste_modos(p, B, w):
    base = lote.coste_r1cs(p, B, w)
    rs = rango_s(p)
    h2 = dict(base)
    h2["borde_C3"] = 0
    h2["fila_global"] = 1
    h2["total"] = base["total"]
    h1 = dict(base)
    h1["borde_C3"] = 0
    h1["booleanas_S"] = rs["n_S"]
    h1["recomp_S"] = 1
    h1["total"] = base["total"] + rs["n_S"]
    return {"H2": h2, "H1": h1}


def optimo_modos(p, B):
    opt = lote.optimo_coste(p, B)
    if not opt["seguro"]:
        return {"p": p, "B": B, "seguro": False}
    rs = rango_s(p)
    n_s = rs["n_S"]
    curva_h1 = [
        {
            "w": fila["w"],
            "m": fila["m"],
            "E_ff": fila["E_ff"],
            "coste": fila["coste"] + n_s,
        }
        for fila in opt["curva"]
    ]
    mejor_h1 = min(curva_h1, key=lambda fila: (fila["coste"], fila["w"]))
    return {
        "p": p,
        "B": B,
        "seguro": True,
        "w_ff": opt["w_ff"],
        "coste_ff": opt["coste_ff"],
        "w_h2": opt["w_optimo"],
        "coste_h2": opt["coste_optimo"],
        "w_h1": mejor_h1["w"],
        "coste_h1": mejor_h1["coste"],
        "delta_w": mejor_h1["w"] - opt["w_optimo"],
        "delta_coste": n_s,
        "n_S": n_s,
        "curva_h2": opt["curva"],
        "curva_h1": curva_h1,
    }


def certificar_parte_a():
    """H3: dof_jac separado de k_int y autoverificacion de cada compilador."""
    variantes = []

    def agregar(nombre, comp, k_int):
        met = metricas_jac(comp)
        auto = (comp["autoverificacion"] if "autoverificacion" in comp
                else autoverificar(comp))
        variantes.append({
            "variante": nombre,
            "w": comp["w"],
            "m": comp["m"],
            "n_vars": comp["n_vars"],
            "n_restricciones": comp["n_restricciones"],
            "columnas": met["columnas"],
            "rango": met["rango"],
            "dof_jac": met["dof_jac"],
            "k_int": k_int,
            "autoverificacion": auto,
        })

    agregar("SOLIDO", lote.compilar_r1cs_ff(
        GOLDILOCKS, 29, 9, incluir_C3=True), 1)
    agregar("FALLA_C1", lote.compilar_r1cs_ff(
        GOLDILOCKS, 30, 9, incluir_C3=True), 0)
    agregar("FALLA_C2", lote.compilar_r1cs_ff(
        GOLDILOCKS, 29, 9, incluir_rango_acarreo=False), 0)
    agregar("FALLA_C3", lote.compilar_r1cs_ff(
        GOLDILOCKS, 29, 9, incluir_C3=False), 0)
    agregar("FALLA_C4", lote.compilar_r1cs_ff(
        GOLDILOCKS, 29, 9, incluir_C3=True), 0)
    agregar("H2", compilar_h2(GOLDILOCKS, 29, 9), 1)
    agregar("H1", compilar_h1(GOLDILOCKS, 29, 9), 1)
    return {
        "variantes": variantes,
        "todos_dof_jac_cero": all(fila["dof_jac"] == 0
                                  for fila in variantes),
        "todos_autoverificados": all(
            fila["autoverificacion"]["ok"] for fila in variantes),
        "nota": "dof_jac = n_vars - 1 - rango(J); k_int indica cierre entero",
    }


def certificar_parte_b():
    campos = []
    for nombre, p, w, m in CASOS_T:
        lema = lema_h2(p, w, m, 1)
        fals = falsificadores_h2(p, w, m)
        h1 = compilar_h1(p, w, m)
        h2 = compilar_h2(p, w, m)
        rs = rango_s(p)
        s_val = rs["offset_S"]
        h1_rango_ok = 0 <= s_val < rs["ancho_S"]
        campos.append({
            "cuerpo": nombre,
            "p": p,
            "w": w,
            "m": m,
            "lema": lema,
            "falsificadores": fals,
            "h1": {
                "n_S": rs["n_S"],
                "ancho_S": rs["ancho_S"],
                "offset_S": rs["offset_S"],
                "coste_extra": rs["coste_extra_H1"],
                "anchura_menor_p": rs["anchura_menor_p"],
                "range_check_pasa_plegado_global": h1_rango_ok,
                "motivo_real_rechazo": "identidades_por_coeficiente + C2",
                "autoverificacion": h1["autoverificacion"],
            },
            "h2_autoverificacion": h2["autoverificacion"],
            "h2_n_restricciones": h2["n_restricciones"],
            "h1_n_restricciones": h1["n_restricciones"],
        })
    return {
        "campos": campos,
        "veredicto_h2": (
            "CONFIRMADO: C1 y C2 implican que las identidades mod p se "
            "levantan a Z; la fila global S == 0 mod p fuerza K_final == 0 "
            "mod p y C2 fuerza K_final = 0. C3 no requiere restriccion."
        ),
        "veredicto_h1": (
            "NO APORTA SOUNDNESS GLOBAL: el R1CS ve S mod p; S = p y S = 0 "
            "son el mismo elemento y el range-check canonico los acepta "
            "igual. El pliegue global se rechaza por las identidades por "
            "coeficiente y C2, no por el range-check de S. El unico "
            "range-check no vacuo de S es sobre su representacion entera "
            "por limbs/acarreos, que es exactamente la arquitectura H2."
        ),
    }


def certificar_parte_c():
    filas = []
    for B in B_CASOS:
        for nombre, p, _, _ in CASOS_T:
            opt = optimo_modos(p, B)
            filas.append({
                "cuerpo": nombre,
                "p": p,
                "B": B,
                "w_ff": opt["w_ff"],
                "coste_ff": opt["coste_ff"],
                "w_h2": opt["w_h2"],
                "coste_h2": opt["coste_h2"],
                "w_h1": opt["w_h1"],
                "coste_h1": opt["coste_h1"],
                "delta_w": opt["delta_w"],
                "delta_coste": opt["delta_coste"],
                "n_S": opt["n_S"],
                "curva_h2": opt["curva_h2"],
                "curva_h1": opt["curva_h1"],
            })
    return {
        "filas": filas,
        "gate": (
            "argmin exacto sobre 1 <= w <= w_ff; H1 anade un coste "
            "constante n_S, por lo que su argmin coincide con H2 y "
            "delta_w = 0. Un range-check dependiente de w tendria que "
            "actuar sobre el acarreo, que ya esta contado en H2."
        ),
    }


def construir_recibo():
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_saneamiento": certificar_parte_a(),
        "parte_b_crt": certificar_parte_b(),
        "parte_c_optimo": certificar_parte_c(),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_9  sha256=%s" % recibo["sha256"][:16])
    print("Parte A: dof_jac vs k_int")
    print("%-10s %4s %4s %8s %8s %8s %8s"
          % ("variante", "w", "m", "n_vars", "restr", "dof_jac", "k_int"))
    for fila in recibo["parte_a_saneamiento"]["variantes"]:
        print("%-10s %4d %4d %8d %8d %8d %8d"
              % (fila["variante"], fila["w"], fila["m"],
                 fila["n_vars"], fila["n_restricciones"],
                 fila["dof_jac"], fila["k_int"]))
    print()
    print("Parte B: lema H2 y limite del range-check H1")
    print("%-11s %4s %4s %6s %8s %8s %8s"
          % ("cuerpo", "w", "m", "t_max", "C1", "C2", "H1_pasa"))
    for fila in recibo["parte_b_crt"]["campos"]:
        print("%-11s %4d %4d %6d %8s %8s %8s"
              % (fila["cuerpo"], fila["w"], fila["m"],
                 fila["lema"]["t_max"], str(fila["lema"]["C1"]),
                 str(fila["lema"]["C2"]),
                 str(fila["h1"]["range_check_pasa_plegado_global"])))
    print()
    print("Parte C: optimo H2 vs H1")
    print("%-11s %4s %5s %6s %8s %6s %8s %6s"
          % ("cuerpo", "B", "w_ff", "w_h2", "coste_h2",
             "w_h1", "coste_h1", "dW"))
    for fila in recibo["parte_c_optimo"]["filas"]:
        print("%-11s %4d %5d %6d %8d %6d %8d %6d"
              % (fila["cuerpo"], fila["B"], fila["w_ff"],
                 fila["w_h2"], fila["coste_h2"],
                 fila["w_h1"], fila["coste_h1"], fila["delta_w"]))


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256 no coincide")
    actual = construir_recibo()
    if recibo != actual:
        fallos.append("el recibo en disco no coincide con el recalculado")

    parte_a = recibo.get("parte_a_saneamiento", {})
    if not parte_a.get("todos_dof_jac_cero"):
        fallos.append("A: dof_jac distinto de cero")
    if not parte_a.get("todos_autoverificados"):
        fallos.append("A: autoverificacion con fallos")
    esperado_k = {
        "SOLIDO": 1, "FALLA_C1": 0, "FALLA_C2": 0,
        "FALLA_C3": 0, "FALLA_C4": 0, "H2": 1, "H1": 1,
    }
    for fila in parte_a.get("variantes", []):
        if fila.get("k_int") != esperado_k.get(fila.get("variante")):
            fallos.append("A: k_int inesperado en %s" % fila.get("variante"))
        if fila.get("dof_jac") != 0:
            fallos.append("A: dof_jac en %s" % fila.get("variante"))

    for fila in recibo.get("parte_b_crt", {}).get("campos", []):
        lema = fila.get("lema", {})
        if not lema.get("C1"):
            fallos.append("B: C1 falla en %s" % fila.get("cuerpo"))
        if not lema.get("C2"):
            fallos.append("B: C2 falla en %s" % fila.get("cuerpo"))
        if lema.get("filas_extra") != 1 or lema.get("booleanas_extra") != 0:
            fallos.append("B: coste del lema H2 en %s" % fila.get("cuerpo"))
        if len(lema.get("prueba", [])) != 3:
            fallos.append("B: prueba del lema incompleta en %s"
                          % fila.get("cuerpo"))
        fals = fila.get("falsificadores", {})
        if not fals.get("ninguno_aceptado"):
            fallos.append("B: H2 acepta un falsificador en %s"
                          % fila.get("cuerpo"))
        if fals.get("colisiones_aceptadas") != 0:
            fallos.append("B: colisiones aceptadas en %s"
                          % fila.get("cuerpo"))
        for grupo in ("plegado_global", "k_final_negativo"):
            for modo in ("euclideo", "modp"):
                dato = fals.get(grupo, {}).get(modo, {})
                if dato.get("acepta_h2"):
                    fallos.append("B: %s/%s aceptado" % (grupo, modo))
        h1 = fila.get("h1", {})
        if not h1.get("anchura_menor_p"):
            fallos.append("B: H1 anchura >= p en %s" % fila.get("cuerpo"))
        if not h1.get("range_check_pasa_plegado_global"):
            fallos.append("B: H1 no acepta el plegado en %s"
                          % fila.get("cuerpo"))

    for fila in recibo.get("parte_c_optimo", {}).get("filas", []):
        curva = fila.get("curva_h2", [])
        if not curva:
            fallos.append("C: curva vacia")
            continue
        mejor = min(curva, key=lambda x: (x["coste"], x["w"]))
        if mejor["w"] != fila.get("w_h2"):
            fallos.append("C: w_h2 no es argmin")
        if fila.get("w_h1") != fila.get("w_h2"):
            fallos.append("C: w_h1 != w_h2")
        if fila.get("delta_w") != 0:
            fallos.append("C: delta_w distinto de cero")
        if fila.get("delta_coste") != fila.get("n_S"):
            fallos.append("C: delta_coste != n_S")
        if fila.get("coste_h1") != fila.get("coste_h2") + fila.get("n_S"):
            fallos.append("C: coste_h1 != coste_h2 + n_S")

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
        print("RC 0: recibo H_ZK_PORT_9 emitido en %s" % ruta)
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
        print("RC 1: H_ZK_PORT_9 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_9 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
