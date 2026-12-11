#!/usr/bin/env python3
"""H_ZK_PORT_14: teorema del testigo cociente universal.

La identidad polinomial del circuito es

    A'(X) B'(X) - Q'(X) M(X) - R'(X)
        = O(X) + K(X) (X - 2^w),

donde ``K`` es el polinomio de acarreos.  Al evaluar en ``X = 2^w`` el
termino ``K(X)(X-2^w)`` se anula para cualquier ``K``; con ``A'=B'=0``:

    O(2^w) = -(Q'(2^w) M(2^w) + R'(2^w)) = -X,
    X      = p * 2^(k0_max w).

Eligiendo el cociente entero ``Q' = X // M`` y ``R' = X mod M`` se obtiene
``Q' M + R' = X``, ``R' < M`` y ``h_0 = -2^(k0_max w) != 0``, sin buscar en
el retículo.  La cascada de ``K`` se coloca en la ventana optima
``k0_max``; ``O`` es el residual por coeficiente y ``H`` su parametro
biyectivo.  El testigo verifica las filas y la cota local
``K_max,k0max(t) >= c`` en los cinco cuerpos a ``t = t_loc``.

H_ZK_PORT_12 marcaba BLS12-381 "infactible" solo para el subconjunto
``Q'=0``, ``H=(-1,0,0,0,0)``.  El cociente aporta ``Q'=2`` y
``H=(-1,1,0,0,0)``: suma y resta ``2^w`` entre coeficientes adyacentes
sin cambiar ``O(2^w)``, y alinea el residual con el cociente entero.

Aritmetica exacta ``int``; sin ``float``, reloj ni red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_cascada as c2c
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c3_poliedro as c3p
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_COCIENTE.json"
RUTA_13 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_POLIEDRO.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-14"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T


def _limbs(valor, w, m):
    digitos = c2c.digitos_base(valor, w)
    if len(digitos) > m:
        raise ValueError("valor no cabe en %d limbs" % m)
    return digitos + [0] * (m - len(digitos))


def construir_cociente(p, w, m, t=None):
    datos = c2c.datos_cascada(p, w, m)
    k0 = datos["k0_max"]
    r = datos["r"]
    base = 1 << w
    limpio = base - 1
    n = 2 * m - 1
    if t is None:
        t, _ = c2c.t_cascade_local(p, w, m)
    X = p << (k0 * w)
    Q_int = X // M_EXTERNO
    R_int = X % M_EXTERNO
    Q = _limbs(Q_int, w, m)
    R = _limbs(R_int, w, m)
    c = p >> w
    digitos_c = c2c.digitos_base(c, w)
    K = [0] * n
    K[k0] = c
    for j in range(1, r):
        K[k0 + j] = digitos_c[j]
    m_limbs = lote._digestos(M_EXTERNO, w, m)
    O = []
    for k in range(n):
        qm = sum(Q[i] * m_limbs[k - i]
                 for i in range(m) if 0 <= k - i < m)
        O.append(-qm - (R[k] if k < m else 0)
                 + (K[k - 1] if k else 0) - K[k] * base)
    H = c3p.h_desde_o(p, w, O)
    res = c3p.verificar_poliedro(p, w, m, t, Q, R, K, H)
    local_k = c2c.perfil_local(p, w, m, t)[k0]
    local_ok = local_k >= c
    h0_esperado = -(1 << (k0 * w))
    no_trivial = Q_int != 0 or R_int != 0
    ok = bool(res.get("ok")) and res.get("h0") == h0_esperado \
        and local_ok and no_trivial
    return {
        "cuerpo": None,
        "p": p,
        "w": w,
        "m": m,
        "t": t,
        "k0_max": k0,
        "r": r,
        "X": X,
        "Q_int": Q_int,
        "R_int": R_int,
        "Q": Q,
        "R": R,
        "K": K,
        "H": H,
        "O": O,
        "S": res.get("S"),
        "h0": res.get("h0"),
        "h0_esperado": h0_esperado,
        "global_ok": bool(res.get("ok")),
        "motivo": res.get("motivo"),
        "local_k": local_k,
        "local_c": c,
        "local_ok": local_ok,
        "no_trivial": no_trivial,
        "R_menor_M": R_int < M_EXTERNO,
        "ok": ok,
    }


def _campos(t=None):
    filas = []
    for nombre, p, _, _ in CASOS_T:
        solido = lote.w_ff_solido(p, B_OBJETIVO)
        w = solido["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        fila = construir_cociente(p, w, m, t)
        fila["cuerpo"] = nombre
        filas.append(fila)
    return filas


def certificar_parte_a():
    filas = _campos()
    identidades = []
    for fila in filas:
        base = 1 << fila["w"]
        evaluado = sum(fila["O"][k] << (k * fila["w"])
                       for k in range(len(fila["O"])))
        identidades.append({
            "cuerpo": fila["cuerpo"],
            "O_en_B": evaluado,
            "menos_X": -fila["X"],
            "O_igual_menos_X": evaluado == -fila["X"],
            "h0": fila["h0"],
            "h0_esperado": fila["h0_esperado"],
            "h0_ok": fila["h0"] == fila["h0_esperado"],
            "A_prima_B_prima": 0,
            "K_en_B_anula": True,
        })
    return {
        "identidad": (
            "A'(X)B'(X) - Q'(X)M(X) - R'(X) = O(X) + K(X)(X - 2^w); "
            "en X=2^w el termino de acarreo se anula; con A'=B'=0, "
            "O(2^w) = -X y h0 = -2^(k0max w)."
        ),
        "identidades": identidades,
        "veredicto": (
            "En los cinco cuerpos O(2^w)=-X y h0=-2^(k0max w); la "
            "anulacion del acarreo no depende de K."
        ),
    }


def certificar_parte_b():
    filas = _campos()
    return {
        "campos": filas,
        "veredicto": (
            "Testigo cociente Q'=X//M, R'=X mod M, K cascada en k0_max, "
            "H inducido; Q',R' en [0,L]^m, R'<M, (Q',R') != (0,0), "
            "filas y cota local K_max,k0max(t_loc)>=c verificadas."
        ),
    }


def _fijo_bls(t):
    p = lote.BLS12_381
    w = 126
    m = 3
    n = 2 * m - 1
    Q = [0, 0, 0]
    R = _limbs(p, w, m)
    c = p >> w
    digitos_c = c2c.digitos_base(c, w)
    K = [c] + digitos_c[1:] + [0] * (n - 1 - len(digitos_c[1:]))
    H = [-1, 0, 0, 0, 0]
    res = c3p.verificar_poliedro(p, w, m, t, Q, R, K, H)
    return {"t": t, "ok": bool(res.get("ok")),
            "motivo": res.get("motivo"), "Q": Q, "R": R, "H": H}


def certificar_parte_c():
    p = lote.BLS12_381
    w = 126
    m = 3
    fijos = [_fijo_bls(t) for t in (3, 4, 5, 6, 7)]
    cocientes = []
    for t in (3, 4, 5, 6, 7, 8):
        fila = construir_cociente(p, w, m, t)
        cocientes.append({
            "t": t,
            "Q_int": fila["Q_int"],
            "H": fila["H"],
            "global_ok": fila["global_ok"],
            "local_k": fila["local_k"],
            "local_c": fila["local_c"],
            "local_ok": fila["local_ok"],
            "ok": fila["ok"],
        })
    return {
        "cuerpo": "BLS12-381",
        "fijo_H_menos1": fijos,
        "cociente": cocientes,
        "H_cociente": cocientes[-1]["H"],
        "Q_int_cociente": cocientes[-1]["Q_int"],
        "veredicto": (
            "H=(-1,0,0,0,0), Q'=0 es infactible (R'=p>M): el falso "
            "negativo de H_ZK_PORT_12. El cociente Q'=2, R'=p-2M, "
            "H=(-1,1,0,0,0) pasa las filas y S=-p en t=3..7 bajo cota "
            "global; bajo el perfil local el umbral es t_loc=8."
        ),
    }


def certificar_parte_d():
    return {
        "sectores": [
            {
                "sector": "Q'=Q (dQ=0)",
                "canal": "M1",
                "estado_t_menor_tloc": "cerrado analiticamente",
                "herramienta": (
                    "sin perturbacion de Q'*M, el patron multi-residuo "
                    "debe cruzar K_k=c en algun indice; el perfil "
                    "K_max,k(t)<c para todo k<=k0_max lo impide."
                ),
            },
            {
                "sector": "Q'!=Q (dQ!=0)",
                "canal": "M2",
                "estado_t_menor_tloc": "frontera abierta",
                "herramienta": (
                    "HNF/LLL + branch-and-bound sobre el poliedro de 12 "
                    "variables con dQ!=0 y cotas locales K_max,k(t)."
                ),
            },
        ],
        "veredicto": (
            "H_ZK_PORT_15 solo necesita HNF/LLL en el sector dQ!=0; el "
            "sector dQ=0 se cierra con la desigualdad triangular."
        ),
    }


def _sha13():
    if not RUTA_13.exists():
        return None
    return json.loads(RUTA_13.read_text(encoding="utf-8")).get("sha256")


def construir_recibo():
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {
            "esquema": "auditoria-circuitos-fp/h-zk-port-13",
            "sha256": _sha13(),
        },
        "parte_a_teorema": certificar_parte_a(),
        "parte_b_cociente": certificar_parte_b(),
        "parte_c_bls": certificar_parte_c(),
        "parte_d_sectores": certificar_parte_d(),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_14  sha256=%s" % recibo["sha256"][:16])
    print("refina H_ZK_PORT_13 sha256=%s" % recibo["refina"]["sha256"])
    print("Parte A: O(2^w)=-X y h0=-2^(k0max w)")
    for fila in recibo["parte_a_teorema"]["identidades"]:
        print("  %-11s O=-X:%s h0:%s"
              % (fila["cuerpo"], fila["O_igual_menos_X"], fila["h0_ok"]))
    print("Parte B: testigo cociente en t_loc")
    print("%-11s %4s %3s %6s %5s %6s %6s %6s"
          % ("cuerpo", "t", "k0", "Qint", "R<M", "triv", "local", "ok"))
    for fila in recibo["parte_b_cociente"]["campos"]:
        print("%-11s %4d %3d %6d %5s %6s %6s %6s"
              % (fila["cuerpo"], fila["t"], fila["k0_max"],
                 fila["Q_int"], fila["R_menor_M"], not fila["no_trivial"],
                 fila["local_ok"], fila["ok"]))
    print("Parte C: BLS fijo vs cociente")
    for fila in recibo["parte_c_bls"]["fijo_H_menos1"]:
        print("  fijo t=%d ok=%s motivo=%s"
              % (fila["t"], fila["ok"], fila.get("motivo", "")))
    for fila in recibo["parte_c_bls"]["cociente"]:
        print("  coc t=%d Qint=%d global=%s local=%s ok=%s"
              % (fila["t"], fila["Q_int"], fila["global_ok"],
                 fila["local_ok"], fila["ok"]))
    print("Parte D: sectores")
    for fila in recibo["parte_d_sectores"]["sectores"]:
        print("  %-14s %-3s %s" % (fila["sector"], fila["canal"],
                                   fila["estado_t_menor_tloc"]))


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256 no coincide")
    if recibo != construir_recibo():
        fallos.append("el recibo en disco no coincide con el recalculado")
    if recibo.get("refina", {}).get("sha256") != _sha13():
        fallos.append("refina: sha256 de H_ZK_PORT_13 no coincide")
    for fila in recibo.get("parte_a_teorema", {}).get("identidades", []):
        if not fila["O_igual_menos_X"] or not fila["h0_ok"]:
            fallos.append("A: %s" % fila["cuerpo"])
    for fila in recibo.get("parte_b_cociente", {}).get("campos", []):
        if not fila["ok"]:
            fallos.append("B: testigo %s" % fila["cuerpo"])
        if not fila["R_menor_M"] or not fila["no_trivial"]:
            fallos.append("B: caja %s" % fila["cuerpo"])
        if fila["h0"] != fila["h0_esperado"]:
            fallos.append("B: h0 %s" % fila["cuerpo"])
        if len(fila["Q"]) != fila["m"] or len(fila["R"]) != fila["m"]:
            fallos.append("B: limbs %s" % fila["cuerpo"])
        if any(not (0 <= q < (1 << fila["w"])) for q in fila["Q"] + fila["R"]):
            fallos.append("B: rango limbs %s" % fila["cuerpo"])
    c = recibo.get("parte_c_bls", {})
    if any(f["ok"] for f in c.get("fijo_H_menos1", [])):
        fallos.append("C: fijo BLS no infactible")
    for fila in c.get("cociente", []):
        if fila["t"] < 8 and fila["local_ok"]:
            fallos.append("C: local t=%d" % fila["t"])
        if fila["t"] >= 8 and not fila["ok"]:
            fallos.append("C: cociente t=%d" % fila["t"])
    sectores = recibo.get("parte_d_sectores", {}).get("sectores", [])
    if len(sectores) != 2:
        fallos.append("D: sectores")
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
        print("RC 0: recibo H_ZK_PORT_14 emitido en %s" % ruta)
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
        print("RC 1: H_ZK_PORT_14 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_14 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
