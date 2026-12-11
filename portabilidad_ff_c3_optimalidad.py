#!/usr/bin/env python3
"""H_ZK_PORT_17: cierre ΔQ=0, poliedro reducido y barrido de inyeccion.

Bajo Modelo B (O_k = p u_k) y A'=B'=0, cada fila k es

    R'_k + p u_k = Y_k(Q',K) = B K_k - K_{k-1} - (Q' * M)_k,
    0 <= R'_k <= L = B-1,  K_{-1} = K_{2m-2} = 0.

Como L < p, para cada (Q',K) hay a lo sumo un u_k y un R'_k:
u_k = floor(Y_k/p), R'_k = Y_k mod p, con la condicion R'_k <= L.
La proyeccion efectiva es (Q',K): 3m-2 variables (7 en m=3, 64 en m=22).

Sector ΔQ=0 (Q'=0, solo p<M): el primer u no nulo k0 cumple
k0 <= k0_q0max; las filas j<k0 fuerzan K_j=0; en k0 se tiene |K_k0|>=c,
de modo que t >= t_q0 := primer t con K_max(t) >= c.  El testigo Q'=0
es O=-p en k0 y K con la cascada c; t_min = t_q0 en M31/BabyBear/
Goldilocks.  Para BN254 y BLS12-381 (p>=M) el sector Q'=0 esta vacio:
el umbral 5 y 3 proviene de Q'=1 y Q'=2 (ΔQ!=0).

El barrido de k0 (0..m-1) da t_min invariante; el HNF/LLL + branch-and-
bound sobre la proyeccion (Q',K) queda como H_ZK_PORT_18.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_cascada as c2c
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c3_modelo_h as m16
import portabilidad_ff_c3_poliedro as c3p
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_OPTIMALIDAD.json"
RUTA_16 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_MODELO_H.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-17"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T
TOPE = 64


def _k0_q0max(p, w, m):
    """Mayor k0 con p*B^k0 < M (sector Q'=0); None si no existe."""
    if p >= M_EXTERNO:
        return None
    mejor = None
    X = p
    for k0 in range(m):
        if X >= M_EXTERNO:
            break
        mejor = k0
        X <<= w
    return mejor


def t_q0(p, w, m):
    """Primer t con K_max(t) >= c, K_max global de cotas_batch."""
    datos = c2c.datos_cascada(p, w, m)
    c = datos["c"]
    for t in range(1, TOPE + 1):
        if c2.cotas_batch(p, m, w, t)["K_max"] >= c:
            return t
    return None


def sector_dq0(p, w, m):
    k0 = _k0_q0max(p, w, m)
    if k0 is None:
        return {"aplica": False, "k0": None, "t_q0": None,
                "t_min": None, "exacto": False,
                "motivo": "p>=M: Q'=0 invalido; umbral por ΔQ!=0"}
    tq = t_q0(p, w, m)
    testigo = m16.testigo_u(p, w, m, k0)
    if testigo is None:
        return {"aplica": False, "k0": k0, "t_q0": tq,
                "t_min": None, "exacto": False, "motivo": "sin testigo"}
    tmin = None
    for t in range(1, TOPE + 1):
        if c3p.verificar_poliedro(p, w, m, t, testigo["Q"],
                                  testigo["R"], testigo["K"],
                                  testigo["H"]).get("ok"):
            tmin = t
            break
    return {
        "aplica": True, "k0": k0, "t_q0": tq, "t_min": tmin,
        "Q_int": testigo["Q_int"], "exacto": tq == tmin,
        "motivo": "Q'=0; |K_k0|>=c",
    }


def poliedro_reducido(p, w, m):
    L = (1 << w) - 1
    return {
        "L": L,
        "L_menor_p": L < p,
        "K_unico": L < (1 << w),
        "dim_Q": m,
        "dim_K": 2 * m - 2,
        "dim_efectiva": 3 * m - 2,
        "restricciones": [
            "Q' in [0,L]^m",
            "|K_k| <= K_max(t)",
            "u_k=floor(Y_k/p), R'_k=Y_k mod p, R'_k<=L",
            "R'(B)=sum R'_k B^k < M",
            "K_-1=K_{2m-2}=0",
        ],
    }


def barrido_k0(p, w, m, tope=40):
    filas = []
    for k0 in range(m):
        t, _ = m16.t_min(p, w, m, k0, tope=tope)
        if t is not None:
            filas.append({"k0": k0, "t_min": t})
    if not filas:
        return {"filas": [], "t_min": None, "invariante": False}
    valores = {f["t_min"] for f in filas}
    return {
        "filas": filas,
        "t_min": min(valores),
        "invariante": len(valores) == 1,
    }


def analizar(p, w, m):
    return {
        "sector_dq0": sector_dq0(p, w, m),
        "poliedro": poliedro_reducido(p, w, m),
        "barrido": barrido_k0(p, w, m),
        "t_min_global": m16.t_min(p, w, m, m16._k0(p, w, m))[0],
    }


def _campos():
    filas = []
    for nombre, p, _, _ in CASOS_T:
        w = lote.w_ff_solido(p, B_OBJETIVO)["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        filas.append({"cuerpo": nombre, "p": p, "w": w, "m": m,
                      "datos": analizar(p, w, m)})
    return filas


def _sha16():
    if not RUTA_16.exists():
        return None
    return json.loads(RUTA_16.read_text(encoding="utf-8")).get("sha256")


def construir_recibo():
    campos = _campos()
    sector = {}
    barrido = {}
    for f in campos:
        d = f["datos"]
        sector[f["cuerpo"]] = d["sector_dq0"]
        barrido[f["cuerpo"]] = d["barrido"]
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {"esquema": "auditoria-circuitos-fp/h-zk-port-16",
                   "sha256": _sha16()},
        "parte_a_sector_dq0": {
            "campos": sector,
            "veredicto": (
                "En p<M el sector Q'=0 exige t>=t_q0 y el testigo O=-p "
                "lo alcanza: t_min=t_q0 en M31/BabyBear/Goldilocks (6,6,8). "
                "En p>=M el sector Q'=0 esta vacio; los umbrales 5 y 3 "
                "son ΔQ!=0 (Q'=1 BN254, Q'=2 BLS12-381)."
            ),
        },
        "parte_b_poliedro": {
            "campos": {f["cuerpo"]: f["datos"]["poliedro"]
                       for f in campos},
            "veredicto": (
                "L<p elimina (u_k,R'_k); la longitud L/B<1 hace unico K_k "
                "dado (Q',K_{k-1},u_k). La proyeccion es (Q',K): 3m-2 "
                "variables (7 en m=3, 64 en m=22), no las 12 de PORT_13."
            ),
        },
        "parte_c_barrido": {
            "campos": barrido,
            "veredicto": (
                "t_min es invariante en k0 (6,6,8,5,3): el minimo global "
                "no esta en un punto de inyeccion oculto."
            ),
        },
        "parte_d_veredicto": (
            "t_min=(6,6,8,5,3) certificado exacto en ΔQ=0 (los tres "
            "p<M) y como familia de inyeccion; falta el HNF/LLL + "
            "branch-and-bound (H_ZK_PORT_18) sobre (Q',K) para excluir "
            "ΔQ!=0 libre en BN254 t=1..4, BLS12-381 t=1,2 y "
            "M31/BabyBear t=5. El claim M=2^{mw} no aplica: M_EXTERNO "
            "tiene limbs bajos no nulos."
        ),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_17  sha256=%s" % recibo["sha256"][:16])
    print("refina H_ZK_PORT_16 sha256=%s" % recibo["refina"]["sha256"])
    print("  cuerpo      k0_q0  t_q0  t_min(q0)  t_min_glob  barrido")
    for f in _campos():
        d = f["datos"]
        s = d["sector_dq0"]
        print("  %-11s %5s  %5s  %9s  %10s  %s"
              % (f["cuerpo"], s["k0"], s["t_q0"], s["t_min"],
                 d["t_min_global"], d["barrido"]["invariante"]))
    print("  dim m=3: 7   dim m=22: 64")


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256")
    if recibo != construir_recibo():
        fallos.append("recalculo")
    if recibo.get("refina", {}).get("sha256") != _sha16():
        fallos.append("refina")
    for f in _campos():
        d = f["datos"]
        s = d["sector_dq0"]
        if s["aplica"] and not s["exacto"]:
            fallos.append("A: %s q0 no exacto" % f["cuerpo"])
        if not d["barrido"]["invariante"]:
            fallos.append("C: %s barrido no invariante" % f["cuerpo"])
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
        print("RC 0: recibo H_ZK_PORT_17 emitido en %s" % ruta)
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
        print("RC 1: H_ZK_PORT_17 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_17 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
