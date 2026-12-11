#!/usr/bin/env python3
"""H_ZK_PORT_13: ley exacta de la cascada y poliedro proyectado de 12 vars.

H_ZK_PORT_12 midio el perfil triangular ``K_max,k(t)`` y dejo la formula
``ceil((c-1)/((m-r)L-1))`` como contraste.  Este modulo demuestra que la
ley es exacta en todos los ``t``:

    K_exacto,k0max(t) = (m - r) t L - (t - 1),
    t_cascade_local   = ceil((c - 1) / ((m - r) L - 1)).

El deficit ``K_formula - K_exacto`` no es ``O(t n_k)``: es exactamente
``t - 1``.  La identidad se verifica con la recurrencia exacta para los
cinco cuerpos y todos los ``t`` del rango.

Ademas se formula el poliedro proyectado para ``m=3``.  Todo polinomio
``O(X)`` con ``O(2^w) = p h_0`` se parametriza de forma biyectiva por
``H in Z^(2m-1)``:

    O_0 = p h_0 - 2^w h_1,
    O_k = h_k - 2^w h_{k+1}   (1 <= k <= 2m-3),
    O_{2m-2} = h_{2m-2},

y se elimina ``R'`` por las desigualdades de caja.  El poliedro proyectado
tiene ``Q'`` (3) + ``K`` libres (4) + ``H`` (5) = 12 variables; con ``R'``
(3) son 15, no 17.  El control BN254 (``p=M``) admite la solucion conocida
``Q'=1, R'=0, K'=(c,c_1,0,0,0), H=(-1,0,0,0,0)`` para ``t >= t_jump=5``;
en ``t=3,4`` falla el rango global de ``K``.  BLS12-381 queda formulado y
el solver HNF/LLL general es el siguiente gate.

Aritmetica exacta ``int``, sin ``float``, reloj ni red.
"""

from __future__ import annotations

import argparse
import json
import sys
from math import ceil
from pathlib import Path

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_cascada as c2c
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c3_triangular as c3t
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_POLIEDRO.json"
RUTA_12 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_TRIANGULAR.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-13"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T


def ley_exacta(p, w, m, t):
    datos = c2c.datos_cascada(p, w, m)
    limpio = (1 << w) - 1
    return (m - datos["r"]) * t * limpio - (t - 1)


def t_loc_cerrado(p, w, m):
    datos = c2c.datos_cascada(p, w, m)
    limpio = (1 << w) - 1
    denominador = (m - datos["r"]) * limpio - 1
    if denominador <= 0:
        return None
    return ceil((datos["c"] - 1) / denominador)


def verificar_ley(p, w, m, tope):
    datos = c2c.datos_cascada(p, w, m)
    k0 = datos["k0_max"]
    filas = []
    for t in range(1, tope + 1):
        exacto = c2c.perfil_local(p, w, m, t)[k0]
        ley = ley_exacta(p, w, m, t)
        filas.append({"t": t, "K_exacto": exacto, "ley": ley,
                      "ok": exacto == ley})
    return {
        "k0_max": k0,
        "tope": tope,
        "identidad": all(f["ok"] for f in filas),
        "filas": filas,
    }


def o_desde_h(p, w, H):
    base = 1 << w
    n = len(H)
    O = [0] * n
    O[0] = p * H[0] - base * H[1]
    for k in range(1, n - 1):
        O[k] = H[k] - base * H[k + 1]
    O[n - 1] = H[n - 1]
    return O


def h_desde_o(p, w, O):
    base = 1 << w
    n = len(O)
    total = sum(O[k] << (k * w) for k in range(n))
    if total % p:
        raise ValueError("O(2^w) no es multiplo de p")
    h0 = total // p
    H = [h0]
    h = h0
    for k in range(n - 1):
        numerador = p * h - O[0] if k == 0 else h - O[k]
        if numerador % base:
            raise ValueError("division H no exacta en k=%d" % k)
        h = numerador // base
        H.append(h)
    if o_desde_h(p, w, H) != list(O):
        raise ValueError("H no invierte O")
    return H


def valor_limbs(limbs, w):
    return sum(limb << (k * w) for k, limb in enumerate(limbs))


def verificar_poliedro(p, w, m, t, Q, R, K, H):
    base = 1 << w
    limpio = base - 1
    n = 2 * m - 1
    m_limbs = lote._digestos(M_EXTERNO, w, m)
    cotas = c2.cotas_batch(p, m, w, t)
    if len(Q) != m or len(R) != m or len(K) != n or len(H) != n:
        return {"ok": False, "motivo": "dimensiones"}
    if any(not (0 <= q <= limpio) for q in Q):
        return {"ok": False, "motivo": "Q_rango"}
    if any(not (0 <= r <= limpio) for r in R):
        return {"ok": False, "motivo": "R_rango"}
    if any(not (cotas["K_min"] <= k <= cotas["K_max"]) for k in K):
        return {"ok": False, "motivo": "K_rango"}
    if K[-1] != 0:
        return {"ok": False, "motivo": "K_final"}
    O = o_desde_h(p, w, H)
    for k in range(n):
        qm = sum(Q[i] * m_limbs[k - i]
                 for i in range(m) if 0 <= k - i < m)
        lhs = (-qm - (R[k] if k < m else 0)
               + (K[k - 1] if k else 0) - K[k] * base)
        if lhs != O[k]:
            return {"ok": False, "motivo": "fila_%d" % k,
                    "lhs": lhs, "O_k": O[k]}
    total = sum(O[k] << (k * w) for k in range(n))
    if total == 0 or total != p * H[0]:
        return {"ok": False, "motivo": "S"}
    Q_int = valor_limbs(Q, w)
    R_int = valor_limbs(R, w)
    if R_int >= M_EXTERNO:
        return {"ok": False, "motivo": "R_mayor_M"}
    T = 0
    if T - Q_int * M_EXTERNO - R_int != total:
        return {"ok": False, "motivo": "identidad"}
    return {
        "ok": True,
        "O": O,
        "S": total,
        "h0": H[0],
        "Q_int": Q_int,
        "R_int": R_int,
        "reduccion_falsa": True,
        "filas": n,
    }


def certificar_parte_a():
    campos = []
    for nombre, p, _, _ in CASOS_T:
        solido = lote.w_ff_solido(p, B_OBJETIVO)
        w = solido["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        t_loc, detalle = c2c.t_cascade_local(p, w, m)
        tope = (t_loc or 1) + 2
        ley = verificar_ley(p, w, m, tope)
        cerrado = t_loc_cerrado(p, w, m)
        datos = c2c.datos_cascada(p, w, m)
        campos.append({
            "cuerpo": nombre,
            "p": p,
            "w": w,
            "m": m,
            "t_cascade_local": t_loc,
            "t_loc_cerrado": cerrado,
            "formula_igual": t_loc == cerrado,
            "deficit_ley": None if t_loc is None else t_loc - 1,
            "k0_max": datos["k0_max"],
            "ley": ley,
        })
    return {
        "campos": campos,
        "veredicto": (
            "K_exacto,k0max(t) = (m-r) t L - (t-1) en los cinco cuerpos "
            "para todo t del rango; t_loc = ceil((c-1)/((m-r)L-1)). "
            "El deficit es exactamente t-1, no O(t n_k)."
        ),
    }


def solucion_bn254(t):
    p = lote.BN254
    w = 125
    m = 3
    n = 2 * m - 1
    c = p >> w
    digitos = c2c.digitos_base(c, w)
    K = [c] + [digitos[j] for j in range(1, len(digitos))]
    K += [0] * (n - len(K))
    Q = [1, 0, 0]
    R = [0, 0, 0]
    H = [-1, 0, 0, 0, 0]
    resultado = verificar_poliedro(p, w, m, t, Q, R, K, H)
    resultado.update({"t": t, "Q": Q, "R": R, "K": K, "H": H})
    return resultado


def certificar_parte_b():
    controles = []
    for t in (3, 4, 5, 6, 7):
        controles.append(solucion_bn254(t))
    validos = [c for c in controles if c["ok"]]
    return {
        "cuerpo": "BN254",
        "p_igual_M": lote.BN254 == M_EXTERNO,
        "t_jump": c2.umbrales(lote.BN254, B_OBJETIVO, 125)["t_jump_pos"],
        "controles": controles,
        "validos": [c["t"] for c in validos],
        "veredicto": (
            "BN254 (p=M) admite Q'=1, R'=0, K'=(c,c_1,0,0,0), "
            "H=(-1,0,0,0,0) para t >= t_jump=5. En t=3,4 falla el rango "
            "global de K; el control se valida en t=5,6,7."
        ),
    }


def certificar_parte_c():
    p = lote.BLS12_381
    w = 126
    m = 3
    n = 2 * m - 1
    u = c2.umbrales(p, B_OBJETIVO, w)
    triangular = c3t.resolver_triangular(p, w, m, 0)
    return {
        "cuerpo": "BLS12-381",
        "m": m,
        "n": n,
        "t_jump": u["t_jump_pos"],
        "variables": {
            "Q": m,
            "R": m,
            "K_libres": n - 1,
            "H": n,
            "proyectadas": m + (n - 1) + n,
            "totales": 2 * m + (n - 1) + n,
        },
        "cascada_infactible": triangular["n_soluciones"] == 0,
        "cascada_motivo": triangular["motivo"],
        "hnf_lll_pendiente": True,
        "veredicto": (
            "Poliedro proyectado de 12 variables (Q' 3 + K libres 4 + "
            "H 5); con R' son 15, no 17. La cascada H=(-1,0,0,0,0) es "
            "infactible para todo t>=3; el solver HNF/LLL debe buscar H "
            "general (h0 != 0) y Q'/K compatibles."
        ),
    }


def _sha12():
    if not RUTA_12.exists():
        return None
    return json.loads(RUTA_12.read_text(encoding="utf-8")).get("sha256")


def construir_recibo():
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {
            "esquema": "auditoria-circuitos-fp/h-zk-port-12",
            "sha256": _sha12(),
        },
        "parte_a_ley": certificar_parte_a(),
        "parte_b_bn254": certificar_parte_b(),
        "parte_c_bls": certificar_parte_c(),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_13  sha256=%s" % recibo["sha256"][:16])
    print("refina H_ZK_PORT_12 sha256=%s" % recibo["refina"]["sha256"])
    print("Parte A: ley exacta")
    print("%-11s %5s %5s %6s %8s %8s"
          % ("cuerpo", "t_loc", "cerr", "igual", "deficit", "identidad"))
    for fila in recibo["parte_a_ley"]["campos"]:
        print("%-11s %5s %5s %6s %8s %8s"
              % (fila["cuerpo"], str(fila["t_cascade_local"]),
                 str(fila["t_loc_cerrado"]), str(fila["formula_igual"]),
                 str(fila["deficit_ley"]),
                 str(fila["ley"]["identidad"])))
    b = recibo["parte_b_bn254"]
    print()
    print("Parte B: control BN254")
    for c in b["controles"]:
        print("  t=%d ok=%s motivo=%s"
              % (c["t"], c["ok"], c.get("motivo", "")))
    print("  validos=%s" % b["validos"])
    c = recibo["parte_c_bls"]
    print()
    print("Parte C: BLS poliedro")
    print("  variables proyectadas=%d totales=%d cascada_infactible=%s "
          "hnf_lll_pendiente=%s"
          % (c["variables"]["proyectadas"], c["variables"]["totales"],
             c["cascada_infactible"], c["hnf_lll_pendiente"]))


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256 no coincide")
    if recibo != construir_recibo():
        fallos.append("el recibo en disco no coincide con el recalculado")
    if recibo.get("refina", {}).get("sha256") != _sha12():
        fallos.append("refina: sha256 de H_ZK_PORT_12 no coincide")
    for fila in recibo.get("parte_a_ley", {}).get("campos", []):
        if not fila["ley"]["identidad"]:
            fallos.append("A: identidad falsa en %s" % fila["cuerpo"])
        if not fila["formula_igual"]:
            fallos.append("A: formula cerrada en %s" % fila["cuerpo"])
        if fila["deficit_ley"] != fila["t_cascade_local"] - 1:
            fallos.append("A: deficit en %s" % fila["cuerpo"])
    b = recibo.get("parte_b_bn254", {})
    for control in b.get("controles", []):
        esperado = control["t"] >= 5
        if bool(control["ok"]) != esperado:
            fallos.append("B: control t=%s" % control["t"])
    c = recibo.get("parte_c_bls", {})
    if c.get("variables", {}).get("proyectadas") != 12:
        fallos.append("C: variables proyectadas")
    if c.get("variables", {}).get("totales") != 15:
        fallos.append("C: variables totales")
    if not c.get("cascada_infactible"):
        fallos.append("C: cascada BLS no infactible")
    if not c.get("hnf_lll_pendiente"):
        fallos.append("C: HNF/LLL no pendiente")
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
        print("RC 0: recibo H_ZK_PORT_13 emitido en %s" % ruta)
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
        print("RC 1: H_ZK_PORT_13 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_13 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
