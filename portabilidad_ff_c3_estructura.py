#!/usr/bin/env python3
"""H_ZK_PORT_15: estructura de O(X) y colapso del modelo con H libre.

H_ZK_PORT_13/14 verifican filas y cotas de K pero dejan H libre.  Con
H libre, el testigo ``Q'=floor(p/M)``, ``R'=p mod M``, ``K=0`` pasa en
``t=1`` en los cinco cuerpos: el modelo es demasiado permisivo y ``t_loc``
es un umbral de la familia restringida, no de soundness.

Este modulo certifica el colapso y contrasta la estructura candidata
``O(X) = S(X) P_mod(X)`` (``P_mod`` = polinomio de digitos del modulo M)
contra los testigos conocidos.  Si el testigo M1/M2 tampoco es multiplo
de ``P_mod``, la estructura correcta no es esa; el recibo lo declara en
lugar de forzarla.

Aritmetica exacta (``Fraction`` e ``int``); sin ``float``, reloj ni red.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_cascada as c2c
import portabilidad_ff_c3_poliedro as c3p
import portabilidad_ff_c3_cociente as c14
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_ESTRUCTURA.json"
RUTA_14 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_COCIENTE.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-15"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T


def _residual(p, w, m, Q, R, K):
    base = 1 << w
    n = 2 * m - 1
    ml = lote._digestos(M_EXTERNO, w, m)
    O = []
    for k in range(n):
        qm = sum(Q[i] * ml[k - i] for i in range(m) if 0 <= k - i < m)
        O.append(-qm - (R[k] if k < m else 0)
                 + (K[k - 1] if k else 0) - K[k] * base)
    return O


def _cascada(p, w, m):
    datos = c2c.datos_cascada(p, w, m)
    k0 = datos["k0_max"]
    c = p >> w
    digitos_c = c2c.digitos_base(c, w)
    n = 2 * m - 1
    K = [0] * n
    K[k0] = c
    for j in range(1, datos["r"]):
        K[k0 + j] = digitos_c[j]
    return K, k0, c


def _limbs(valor, w, m):
    return c14._limbs(valor, w, m)


def _h_libre(p, w, m):
    """Testigo Q'M+R'=p, K=0, H inducido (colapso)."""
    Q_int = p // M_EXTERNO
    R_int = p % M_EXTERNO
    Q = _limbs(Q_int, w, m)
    R = _limbs(R_int, w, m)
    K = [0] * (2 * m - 1)
    O = _residual(p, w, m, Q, R, K)
    H = c3p.h_desde_o(p, w, O)
    return {"Q": Q, "R": R, "K": K, "O": O, "H": H,
            "Q_int": Q_int, "R_int": R_int}


def _testigo_m1(p, w, m):
    """M1: Q'=0, R'=p con cascada de K en k0_max; H inducido."""
    Q = [0] * m
    R = _limbs(p, w, m)
    K, k0, c = _cascada(p, w, m)
    O = _residual(p, w, m, Q, R, K)
    H = c3p.h_desde_o(p, w, O)
    return {"Q": Q, "R": R, "K": K, "O": O, "H": H,
            "Q_int": 0, "R_int": p, "k0": k0, "c": c}


def p_mod(p, w, m):
    return lote._digestos(M_EXTERNO, w, m)


def dividir_polinomio(O, P):
    """Division exacta O/P sobre Q. Devuelve (S, R) con S*P+R=O."""
    O = [Fraction(x) for x in O]
    P = [Fraction(x) for x in P]
    n = len(O)
    grad_p = len(P) - 1
    rem = list(O)
    S = [Fraction(0)] * (n - grad_p)
    for k in range(n - 1, grad_p - 1, -1):
        coef = rem[k] / P[grad_p]
        S[k - grad_p] = coef
        if coef:
            for j in range(grad_p + 1):
                rem[k - grad_p + j] -= coef * P[j]
    return S, rem


def _entero(S):
    return all(x.denominator == 1 for x in S)


def _valor(S, w):
    return sum(int(x) << (k * w) for k, x in enumerate(S))


def analizar(p, w, m):
    P = p_mod(p, w, m)
    libre = _h_libre(p, w, m)
    m1 = _testigo_m1(p, w, m)
    filas = {}
    for nombre, testigo in (("libre_K0", libre), ("m1_cascada", m1)):
        S, rem = dividir_polinomio(testigo["O"], P)
        divisible = all(x == 0 for x in rem)
        entero = _entero(S)
        s_int = [int(x) for x in S] if entero else None
        h0_entero = None
        if entero and (M_EXTERNO * _valor(S, w)) % p == 0:
            h0_entero = M_EXTERNO * _valor(S, w) // p
        filas[nombre] = {
            "divisible_P_mod": divisible,
            "S_entero": entero,
            "S": s_int,
            "resto": [str(x) for x in rem],
            "h0_entero": h0_entero,
            "O_B_igual_p_h0": (h0_entero is not None and
                               _valor(testigo["O"], w) == p * h0_entero),
            "h_max_abs": max(abs(h) for h in testigo["H"]),
            "H": testigo["H"],
        }
    return {"P_mod": P, "testigos": filas}


def colapso_cinco():
    filas = []
    for nombre, p, _, _ in CASOS_T:
        solido = lote.w_ff_solido(p, B_OBJETIVO)
        w = solido["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        libre = _h_libre(p, w, m)
        res = c3p.verificar_poliedro(p, w, m, 1, libre["Q"], libre["R"],
                                     libre["K"], libre["H"])
        filas.append({
            "cuerpo": nombre, "p": p, "w": w, "m": m,
            "Q_int": libre["Q_int"], "R_int": libre["R_int"],
            "R_menor_M": libre["R_int"] < M_EXTERNO,
            "t": 1, "ok": bool(res.get("ok")),
            "motivo": res.get("motivo"),
            "S": res.get("S"), "h0": res.get("h0"),
        })
    return filas


def _campos():
    filas = []
    for nombre, p, _, _ in CASOS_T:
        solido = lote.w_ff_solido(p, B_OBJETIVO)
        w = solido["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        analisis = analizar(p, w, m)
        filas.append({"cuerpo": nombre, "p": p, "w": w, "m": m,
                      "analisis": analisis})
    return filas


def _sha14():
    if not RUTA_14.exists():
        return None
    return json.loads(RUTA_14.read_text(encoding="utf-8")).get("sha256")


def construir_recibo():
    colapso = colapso_cinco()
    campos = _campos()
    libre_div = sum(1 for f in campos
                    if not f["analisis"]["testigos"]["libre_K0"]
                    ["divisible_P_mod"])
    m1_div = sum(1 for f in campos
                 if f["analisis"]["testigos"]["m1_cascada"]
                 ["divisible_P_mod"])
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {
            "esquema": "auditoria-circuitos-fp/h-zk-port-14",
            "sha256": _sha14(),
        },
        "parte_a_colapso": {
            "campos": colapso,
            "veredicto": (
                "Con H libre, Q'=floor(p/M), R'=p mod M, K=0 pasa en t=1 "
                "en los cinco cuerpos; t_loc es umbral de la familia "
                "restringida, no de soundness."
            ),
        },
        "parte_b_estructura": {
            "campos": campos,
            "divisibles_P_mod": {
                "libre_K0": libre_div,
                "m1_cascada": m1_div,
                "total": len(campos),
            },
            "veredicto": (
                "O=S*P_mod no es la estructura del circuito si los "
                "testigos M1/M2 conocidos no son multiplos de P_mod."
            ),
        },
        "parte_c_veredicto": (
            "El colapso K=0 obliga a imponer una estructura sobre O/H "
            "antes de certificar optimalidad; si O=S*P_mod no la captura, "
            "hay que modelar la variable H del circuito, no la H derivada."
        ),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_15  sha256=%s" % recibo["sha256"][:16])
    print("refina H_ZK_PORT_14 sha256=%s" % recibo["refina"]["sha256"])
    print("Parte A: colapso H libre, K=0, t=1")
    for f in recibo["parte_a_colapso"]["campos"]:
        print("  %-11s Qint=%-3d R<M=%-5s ok=%s S=%s"
              % (f["cuerpo"], f["Q_int"], f["R_menor_M"], f["ok"],
                 str(f["S"])[:18] + "..."))
    print("Parte B: O = S*P_mod")
    for f in recibo["parte_b_estructura"]["campos"]:
        t = f["analisis"]["testigos"]
        print("  %-11s libre_div=%-5s m1_div=%-5s"
              % (f["cuerpo"], t["libre_K0"]["divisible_P_mod"],
                 t["m1_cascada"]["divisible_P_mod"]))
    d = recibo["parte_b_estructura"]["divisibles_P_mod"]
    print("  divisibles P_mod: libre=%d/%d m1=%d/%d"
          % (d["libre_K0"], d["total"], d["m1_cascada"], d["total"]))


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256")
    if recibo != construir_recibo():
        fallos.append("recalculo")
    if recibo.get("refina", {}).get("sha256") != _sha14():
        fallos.append("refina")
    for f in recibo.get("parte_a_colapso", {}).get("campos", []):
        if not f["ok"] or not f["R_menor_M"]:
            fallos.append("A: %s" % f["cuerpo"])
    for f in recibo.get("parte_b_estructura", {}).get("campos", []):
        for nombre, t in f["analisis"]["testigos"].items():
            if t["divisible_P_mod"] and not t["S_entero"]:
                fallos.append("B: %s %s" % (f["cuerpo"], nombre))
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
        ruta.write_text(json.dumps(recibo, ensure_ascii=False,
                                   sort_keys=True, indent=2) + "\n",
                        encoding="utf-8")
        _tabla(recibo)
        print()
        print("RC 0: recibo H_ZK_PORT_15 emitido en %s" % ruta)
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
        print("RC 1: H_ZK_PORT_15 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_15 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
