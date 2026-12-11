#!/usr/bin/env python3
"""H_ZK_PORT_18: propagacion exacta u_k=0 y cierre de t_min.

Bajo Modelo B, Y_k = B K_k - K_{k-1} - (Q'*M)_k = p u_k + R'_k con
0 <= R'_k <= L.  Si en la caja (Q',K) se cumple

    |Y_k|_max = B K_max + K_max + max(Q'*M)_k < p - L,

entonces u_k = 0 queda forzado (ningun multiplo no nulo de p cabe).

Si en una fila t todas las filas fuerzan u=0, la identidad telescopica
global da R' + Q' M = 0.  Con Q',M,R' >= 0, esto exige Q'=0 y R'=0: la
inyeccion trivial (sin colision).  Por tanto el sector ΔQ!=0 es
infactible en ese t.

Resultado: t_min exacto en M31 (6), BabyBear (6) y BLS12-381 (3).
Goldilocks queda en t_min ∈ {7,8} (t=7 activo, 12 filas) y BN254 en
{4,5} (t=4 activo, 4 filas), con |u|<=1.  El HNF/LLL que cierra esos
dos residuales es H_ZK_PORT_19.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c3_modelo_h as m16
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_PROPAGACION.json"
RUTA_17 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_OPTIMALIDAD.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-18"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T


def _conv_max(ml, m, k, L):
    return sum(L * ml[k - i] for i in range(m) if 0 <= k - i < m)


def propagacion(p, w, m, t):
    """Cota exacta por fila; u_k=0 forzado si |Y_k|_max < p-L."""
    n = 2 * m - 1
    B = 1 << w
    L = B - 1
    ml = lote._digestos(M_EXTERNO, w, m)
    kmax = c2.cotas_batch(p, m, w, t)["K_max"]
    filas = []
    for k in range(n):
        conv = _conv_max(ml, m, k, L)
        ymax = B * kmax + kmax + conv
        forced = ymax < p - L
        filas.append({
            "k": k,
            "ymax": ymax,
            "forzado_cero": forced,
            "u_rango": 0 if forced else ymax // p,
        })
    forzadas = [f["k"] for f in filas if f["forzado_cero"]]
    activas = [f["k"] for f in filas if not f["forzado_cero"]]
    return {
        "t": t,
        "K_max": kmax,
        "filas": filas,
        "forzadas": forzadas,
        "activas": activas,
        "todas_cero": len(activas) == 0,
        "u_rango_max": max((f["u_rango"] for f in filas), default=0),
    }


def analizar(p, w, m):
    k0 = m16._k0(p, w, m)
    tmin, _ = m16.t_min(p, w, m, k0)
    filas = []
    for t in range(1, tmin + 1):
        prop = propagacion(p, w, m, t)
        cerrado = prop["todas_cero"]
        filas.append({
            "t": t,
            "cerrado_dq": cerrado,
            "forzadas": len(prop["forzadas"]),
            "activas": len(prop["activas"]),
            "u_rango_max": prop["u_rango_max"],
        })
    cerrados = [f["t"] for f in filas if f["cerrado_dq"]]
    abiertos = [f["t"] for f in filas if not f["cerrado_dq"]]
    t_cert = max(cerrados) if cerrados else 0
    exacto = t_cert == tmin - 1
    prop_t = propagacion(p, w, m, t_cert + 1) if abiertos else None
    return {
        "k0": k0,
        "t_min_testigo": tmin,
        "filas": filas,
        "t_cerrados": cerrados,
        "t_abiertos": abiertos,
        "t_min_certificado": t_cert + 1,
        "exacto": exacto,
        "residual": None if exacto or prop_t is None
        or prop_t["todas_cero"]
        else {"t": prop_t["t"], "activas": prop_t["activas"],
              "forzadas": prop_t["forzadas"],
              "u_rango_max": prop_t["u_rango_max"]},
    }


def _campos():
    filas = []
    for nombre, p, _, _ in CASOS_T:
        w = lote.w_ff_solido(p, B_OBJETIVO)["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        filas.append({"cuerpo": nombre, "p": p, "w": w, "m": m,
                      "datos": analizar(p, w, m)})
    return filas


def _sha17():
    if not RUTA_17.exists():
        return None
    return json.loads(RUTA_17.read_text(encoding="utf-8")).get("sha256")


def construir_recibo():
    campos = _campos()
    exactos = {f["cuerpo"]: f["datos"]["t_min_certificado"]
               for f in campos if f["datos"]["exacto"]}
    residuales = {f["cuerpo"]: f["datos"]["residual"]
                  for f in campos if f["datos"]["residual"]}
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {"esquema": "auditoria-circuitos-fp/h-zk-port-17",
                   "sha256": _sha17()},
        "parte_a_propagacion": {
            "campos": campos,
            "veredicto": (
                "La cota exacta |Y_k|_max = B Kmax + Kmax + max(Q'*M)_k "
                "fuerza u_k=0 en todas las filas de M31/BabyBear para "
                "t<=5, de BLS12-381 para t<=2, de Goldilocks para t<=6 "
                "y de BN254 para t<=3."
            ),
        },
        "parte_b_cierre": {
            "t_min_exacto": exactos,
            "residuales": residuales,
            "veredicto": (
                "u=0 en todas las filas implica R'+Q'M=0, luego Q'=R'=0 "
                "(inyeccion trivial): ΔQ!=0 infactible. t_min exacto: "
                "M31=6, BabyBear=6, BLS12-381=3. Goldilocks t_min∈{7,8} "
                "y BN254 t_min∈{4,5}, con |u|<=1 en el residual."
            ),
        },
        "parte_c_veredicto": (
            "La correccion de la cota importa: el termino dominante es "
            "max(Q'*M)_k ~ L*sum(M_i), no 2^177. El HNF/LLL + branch-and-"
            "bound sobre los residuales (Goldilocks t=7, BN254 t=4) es "
            "H_ZK_PORT_19; ambos quedan con |u|<=1 y pocas filas activas."
        ),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_18  sha256=%s" % recibo["sha256"][:16])
    print("refina H_ZK_PORT_17 sha256=%s" % recibo["refina"]["sha256"])
    print("  cuerpo      t_min  certificado  residual (t, activas, |u|max)")
    for f in _campos():
        d = f["datos"]
        r = d["residual"]
        rt = "-" if r is None else "%d, %d, %d" % (
            r["t"], len(r["activas"]), r["u_rango_max"])
        print("  %-11s %5d  %s          %s"
              % (f["cuerpo"], d["t_min_certificado"],
                 "si" if d["exacto"] else "no", rt))


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256")
    if recibo != construir_recibo():
        fallos.append("recalculo")
    if recibo.get("refina", {}).get("sha256") != _sha17():
        fallos.append("refina")
    for f in _campos():
        d = f["datos"]
        if d["t_min_certificado"] > d["t_min_testigo"]:
            fallos.append("B: %s certificado>testigo" % f["cuerpo"])
        if d["exacto"] and d["t_min_certificado"] != d["t_min_testigo"]:
            fallos.append("B: %s exacto inconsistente" % f["cuerpo"])
        for t in d["t_cerrados"]:
            if t >= d["t_min_testigo"] and not d["exacto"]:
                fallos.append("B: %s cierra t_min" % f["cuerpo"])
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
        print("RC 0: recibo H_ZK_PORT_18 emitido en %s" % ruta)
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
        print("RC 1: H_ZK_PORT_18 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_18 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
