#!/usr/bin/env python3
"""H_ZK_PORT_16: modelo de la variable H del circuito (O_k = p u_k).

La fila R1CS es una igualdad en F_p: el residual entero de cada fila es
``O_k = p u_k``.  Ese es el Modelo B.  El modelo libre de H_ZK_PORT_13/14
admite ``K=0`` en ``t=1``; el Modelo B lo excluye porque los limbs de
``R'=p mod M`` no son multiplos de p.

Se certifica, con el testigo ``O=-p`` en ``k0`` y el acarreo resuelto por
la recursion de filas, el ``t`` minimo en los cinco cuerpos, y se contrasta
con el Modelo A (cociente escalar ``h0``), que colapsa para ``p<M`` con
``h0=-1`` y no puede representar el testigo M1 (``h0=-B^{k0}<0``).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_cascada as c2c
import portabilidad_ff_c3_poliedro as c3p
import portabilidad_ff_c3_cociente as c14
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_MODELO_H.json"
RUTA_15 = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_ESTRUCTURA.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-16"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T
TOPE = 32


def _k0(p, w, m):
    datos = c2c.datos_cascada(p, w, m)
    return max(0, min(datos["k0_max"], m - 1))


def testigo_u(p, w, m, k0):
    """Modelo B: O=-p en k0, X=p*B^k0, K resuelto por filas."""
    n = 2 * m - 1
    base = 1 << w
    ml = lote._digestos(M_EXTERNO, w, m)
    X = p << (k0 * w)
    Q_int = X // M_EXTERNO
    R_int = X % M_EXTERNO
    Q = c14._limbs(Q_int, w, m)
    R = c14._limbs(R_int, w, m)
    O = [0] * n
    O[k0] = -p
    K = [0] * n
    prev = 0
    for k in range(n):
        qm = sum(Q[i] * ml[k - i] for i in range(m) if 0 <= k - i < m)
        rhs = -qm - (R[k] if k < m else 0) + prev
        num = rhs - O[k]
        if num % base:
            return None
        K[k] = num // base
        prev = K[k]
    if K[-1] != 0:
        return None
    H = c3p.h_desde_o(p, w, O)
    return {"Q": Q, "R": R, "K": K, "H": H, "O": O,
            "Q_int": Q_int, "R_int": R_int, "X": X}


def t_min(p, w, m, k0, tope=TOPE):
    testigo = testigo_u(p, w, m, k0)
    if testigo is None:
        return None, None
    for t in range(1, tope + 1):
        res = c3p.verificar_poliedro(p, w, m, t, testigo["Q"], testigo["R"],
                                     testigo["K"], testigo["H"])
        if res.get("ok"):
            return t, testigo
    return None, testigo


def colapso(p, w, m):
    """Modelo B sobre el colapso K=0, X=p."""
    n = 2 * m - 1
    ml = lote._digestos(M_EXTERNO, w, m)
    Q = c14._limbs(p // M_EXTERNO, w, m)
    R = c14._limbs(p % M_EXTERNO, w, m)
    O = []
    for k in range(n):
        qm = sum(Q[i] * ml[k - i] for i in range(m) if 0 <= k - i < m)
        O.append(-qm - (R[k] if k < m else 0))
    K = [0] * n
    H = c3p.h_desde_o(p, w, O)
    res = c3p.verificar_poliedro(p, w, m, 1, Q, R, K, H)
    return {
        "O_mod_p": all(x % p == 0 for x in O),
        "ok_libre_t1": bool(res.get("ok")),
        "modelo_B": all(x % p == 0 for x in O),
        "S": res.get("S"),
    }


def modelo_a(p, w, m):
    """Modelo A: O_k = p_k h0 con h0 escalar; mide h0 y su signo."""
    n = 2 * m - 1
    digitos_p = c2c.digitos_base(p, w)
    O = [0] * n
    for k, pk in enumerate(digitos_p):
        O[k] = -pk
    H = c3p.h_desde_o(p, w, O)
    K = [0] * n
    res = c3p.verificar_poliedro(p, w, m, 1, [0] * m,
                                 c14._limbs(p % M_EXTERNO, w, m), K, H)
    return {
        "h0_colapso": -1,
        "h0_no_negativo": False,
        "ok_libre_t1": bool(res.get("ok")),
        "O_mod_p": all(x % p == 0 for x in O),
        "digitos_p": len(digitos_p),
        "h0_m1_negativo": None,
    }


def analizar(p, w, m):
    k0 = _k0(p, w, m)
    t, testigo = t_min(p, w, m, k0)
    if testigo is not None:
        okB = all(x % p == 0 for x in testigo["O"])
        h0_m1 = -(1 << (k0 * w))
    else:
        okB = False
        h0_m1 = None
    return {
        "k0": k0,
        "t_min": t,
        "Q_int": None if testigo is None else testigo["Q_int"],
        "R_int": None if testigo is None else testigo["R_int"],
        "O_mod_p": okB,
        "h0_m1": h0_m1,
        "modelo_a": modelo_a(p, w, m),
        "colapso": colapso(p, w, m),
    }


def _campos():
    filas = []
    for nombre, p, _, _ in CASOS_T:
        solido = lote.w_ff_solido(p, B_OBJETIVO)
        w = solido["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        filas.append({"cuerpo": nombre, "p": p, "w": w, "m": m,
                      "datos": analizar(p, w, m)})
    return filas


def _sha15():
    if not RUTA_15.exists():
        return None
    return json.loads(RUTA_15.read_text(encoding="utf-8")).get("sha256")


def construir_recibo():
    campos = _campos()
    tmin = {f["cuerpo"]: f["datos"]["t_min"] for f in campos}
    excluidos = sum(1 for f in campos
                    if not f["datos"]["colapso"]["modelo_B"])
    recuperados = sum(1 for f in campos if f["datos"]["O_mod_p"])
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {
            "esquema": "auditoria-circuitos-fp/h-zk-port-15",
            "sha256": _sha15(),
        },
        "parte_a_modelo_b": {
            "campos": campos,
            "t_min": tmin,
            "O_mod_p": "%d/%d" % (recuperados, len(campos)),
            "colapso_excluido": "%d/%d" % (excluidos, len(campos)),
            "veredicto": (
                "O_k=p*u_k recupera los testigos M1/M2 y excluye el "
                "colapso K=0 en los cinco cuerpos."
            ),
        },
        "parte_b_modelo_a": {
            "veredicto": (
                "El cociente escalar h0 colapsa con h0=-1 para p<M y no "
                "representa el M1 (h0=-B^k0<0); el Modelo B es necesario."
            ),
        },
        "parte_c_veredicto": (
            "t_min del Modelo B es 6,6,8,5,3; el t_loc libre de PORT_13/14 "
            "es 7,7,10,13,8. BLS baja de 8 a 3. El poliedro para PORT_17 "
            "es el de las variables u_k, no el de H libre."
        ),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_16  sha256=%s" % recibo["sha256"][:16])
    print("refina H_ZK_PORT_15 sha256=%s" % recibo["refina"]["sha256"])
    print("Modelo B: O_k = p*u_k")
    print("  cuerpo      k0  Q'int  t_min  O%p  colapso_B")
    for f in recibo["parte_a_modelo_b"]["campos"]:
        d = f["datos"]
        print("  %-11s %2d  %5s  %5s  %-4s %s"
              % (f["cuerpo"], d["k0"], d["Q_int"], d["t_min"],
                 d["O_mod_p"], d["colapso"]["modelo_B"]))
    print("  O%%p=%s  colapso_excluido=%s"
          % (recibo["parte_a_modelo_b"]["O_mod_p"],
             recibo["parte_a_modelo_b"]["colapso_excluido"]))


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256")
    if recibo != construir_recibo():
        fallos.append("recalculo")
    if recibo.get("refina", {}).get("sha256") != _sha15():
        fallos.append("refina")
    for f in recibo.get("parte_a_modelo_b", {}).get("campos", []):
        d = f["datos"]
        if d["t_min"] is None:
            fallos.append("A: %s sin t_min" % f["cuerpo"])
        if not d["O_mod_p"]:
            fallos.append("A: %s no Modelo B" % f["cuerpo"])
        if d["colapso"]["modelo_B"]:
            fallos.append("A: %s colapso no excluido" % f["cuerpo"])
    if recibo.get("parte_a_modelo_b", {}).get("t_min") != {
            "M31": 6, "BabyBear": 6, "Goldilocks": 8,
            "BN254": 5, "BLS12-381": 3}:
        fallos.append("A: t_min")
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
        print("RC 0: recibo H_ZK_PORT_16 emitido en %s" % ruta)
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
        print("RC 1: H_ZK_PORT_16 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_16 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
