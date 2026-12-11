#!/usr/bin/env python3
"""H_ZK_PORT_12: perfil triangular de acarreo y despeje exacto de BLS.

H_ZK_PORT_11 encontro el testigo de Goldilocks ``t=8, k0=6`` bajo la cota
global de ``K`` y midio ``t_cascade_local`` con el perfil por posicion.
Este modulo cierra dos preguntas:

1. **Coste del endurecimiento triangular.**  Sustituir el rango uniforme
   ``K_k in [K_min(t), K_max(t)]`` por el perfil
   ``K_k in [K_min(t), K_max,k(t)]`` no anade filas de rango: solo estrecha
   el bit-width de cada acarreo.  El recibo mide el ahorro exacto de bits
   Booleanos para los cinco cuerpos.  El testigo de Goldilocks ``t=8`` queda
   bloqueado porque ``K_max,6(8) < c``; el umbral M1 sube a
   ``t_cascade_local = 10``.

2. **Despeje triangular exacto de BLS12-381 (M2).**  Con ``m=3`` y
   ``M_0 = M mod 2^126`` de 126 bits, la condicion ``Q'M + R' = p`` tiene un
   unico candidato ``Q'=0``, ``R'=p > M``; no hay testigo M2 en el patron
   cascada.  El sistema no contiene ``t``: la infactibilidad vale para todo
   ``t >= t_jump = 3``.  La linea exacta de H_ZK_PORT_11
   (``buscar_m2``) da el mismo veredicto por un metodo independiente.

La formula cerrada ``t_loc = ceil(c / ((m-r) L))`` acierta los cinco casos,
pero no es identidad exacta: el deficit ``K_formula - K_exacto`` es
``O(t n_k)`` (6, 6, 9, 12, 7 en la tabla).  La recurrencia exacta es el
certificado; la formula se guarda como contraste.

Aritmetica exacta ``int``/``Fraction``, sin ``float``, reloj ni red.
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
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_TRIANGULAR.json"
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-12"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T


def bits_uniforme(p, w, m, t):
    cotas = c2.cotas_batch(p, m, w, t)
    return (2 * m - 1) * cotas["bits_acarreo"], cotas


def bits_triangular(p, w, m, t, cotas):
    perfil = c2c.perfil_local(p, w, m, t)
    return sum((perfil[k] - cotas["K_min"]).bit_length()
               for k in range(2 * m - 1)), perfil


def formula_t_loc(p, w, m):
    datos = c2c.datos_cascada(p, w, m)
    limpio = (1 << w) - 1
    denominador = (m - datos["r"]) * limpio
    if denominador <= 0:
        return None
    return ceil(datos["c"] / denominador)


def certificar_parte_a():
    campos = []
    for nombre, p, _, _ in CASOS_T:
        solido = lote.w_ff_solido(p, B_OBJETIVO)
        w = solido["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        u = c2.umbrales(p, B_OBJETIVO, w)
        t_jump = u["t_jump_pos"]
        datos = c2c.datos_cascada(p, w, m)
        t_loc, detalle = c2c.t_cascade_local(p, w, m)
        t_formula = formula_t_loc(p, w, m)
        uniforme, cotas = bits_uniforme(p, w, m, t_jump)
        triangular, perfil = bits_triangular(p, w, m, t_jump, cotas)
        if t_loc is not None:
            k0max = datos["k0_max"]
            perfil_loc = c2c.perfil_local(p, w, m, t_loc)
            k_exacto = perfil_loc[k0max]
            k_formula = (m - datos["r"]) * t_loc * ((1 << w) - 1)
            deficit = k_formula - k_exacto
        else:
            k_exacto = None
            k_formula = None
            deficit = None
        campos.append({
            "cuerpo": nombre,
            "p": p,
            "w": w,
            "m": m,
            "t_jump": t_jump,
            "t_cascade_local": t_loc,
            "t_loc_formula": t_formula,
            "formula_igual": (t_loc == t_formula),
            "detalle_local": detalle,
            "K_exacto_k0max": k_exacto,
            "K_formula": k_formula,
            "deficit_formula": deficit,
            "bits_uniforme": uniforme,
            "bits_triangular": triangular,
            "ahorro_bits": uniforme - triangular,
            "r": datos["r"],
            "k0_max": datos["k0_max"],
            "c": datos["c"],
        })
    return {
        "campos": campos,
        "veredicto": (
            "El perfil triangular no anade filas de rango y reduce el "
            "bit-width de K: ahorro positivo en los cinco cuerpos. "
            "La formula ceil(c/((m-r)L)) acierta los cinco t_loc, con "
            "deficit O(t n_k); la recurrencia exacta certifica. "
            "El testigo Goldilocks t=8 queda bloqueado por el perfil: "
            "K_max,6(8) < c y t_cascade_local = 10."
        ),
    }


def valor_limbs(limbs, w):
    return sum(limb << (k * w) for k, limb in enumerate(limbs))


def resolver_triangular(p, w, m, k0, tope=4096):
    """Despeje exacto de Q'M + R' = p 2^(k0 w) con R' < M.

    Recorre Q_0..Q_{m-1} con la cota ``Q_k M_0 <= resto`` y filtra las
    filas de consistencia ``k = m..2m-2``.  Devuelve todas las soluciones
    con ``R' < M`` y el numero de candidatos para ``Q_0``.
    """
    base = 1 << w
    limpio = base - 1
    m_limbs = lote._digestos(M_EXTERNO, w, m)
    if m_limbs[0] <= 0:
        return {"ok": False, "motivo": "M0_cero"}
    x = p << (k0 * w)
    rhs = [0] * (2 * m - 1)
    for j in range(len(rhs)):
        rhs[j] = x & limpio
        x >>= w
    if x:
        return {"ok": False, "motivo": "rhs_excede_limbs"}
    soluciones = []
    candidatos_q0 = 0
    truncado = False

    def rec(k, Q, R):
        nonlocal candidatos_q0, truncado
        if k == m:
            for kk in range(m, 2 * m - 1):
                total = sum(Q[i] * m_limbs[kk - i]
                            for i in range(m) if 0 <= kk - i < m)
                if total != rhs[kk]:
                    return
            if valor_limbs(R, w) < M_EXTERNO:
                soluciones.append({"Q": list(Q), "R": list(R),
                                   "R_int": valor_limbs(R, w)})
            return
        base_sum = sum(Q[i] * m_limbs[k - i] for i in range(k))
        resto = rhs[k] - base_sum
        if resto < 0:
            return
        qmax = resto // m_limbs[0]
        if qmax > limpio:
            qmax = limpio
        if qmax > tope:
            truncado = True
            qmax = tope
        for qk in range(0, qmax + 1):
            rk = resto - qk * m_limbs[0]
            if not (0 <= rk <= limpio):
                continue
            if k == 0:
                candidatos_q0 += 1
            Q.append(qk)
            R.append(rk)
            rec(k + 1, Q, R)
            Q.pop()
            R.pop()

    rec(0, [], [])
    return {
        "ok": True,
        "k0": k0,
        "rhs": rhs,
        "candidatos_q0": candidatos_q0,
        "truncado": truncado,
        "soluciones": soluciones,
        "n_soluciones": len(soluciones),
        "motivo": ("con_solucion" if soluciones else "sin_solucion"),
    }


def certificar_parte_b():
    p = lote.BLS12_381
    w = 126
    m = 3
    u = c2.umbrales(p, B_OBJETIVO, w)
    t_jump = u["t_jump_pos"]
    triangular = resolver_triangular(p, w, m, 0)
    linea = c2c.buscar_m2(p, w, m, t_jump, 0)
    datos = c2c.datos_cascada(p, w, m)
    certificados = []
    for t in (t_jump, t_jump + 2, t_jump + 4):
        res_t = c2c.buscar_m2(p, w, m, t, 0)
        certificados.append({
            "t": t,
            "linea_encontrado": res_t["encontrado"],
            "linea_motivo": res_t.get("motivo"),
            "triangular_soluciones": triangular["n_soluciones"],
        })
    return {
        "cuerpo": "BLS12-381",
        "w": w,
        "m": m,
        "t_jump": t_jump,
        "r": datos["r"],
        "k0_max": datos["k0_max"],
        "M0": lote._digestos(M_EXTERNO, w, m)[0],
        "M0_bits": lote._digestos(M_EXTERNO, w, m)[0].bit_length(),
        "rhs": triangular["rhs"],
        "triangular": triangular,
        "linea": linea,
        "doble_certificacion": (
            (not triangular["soluciones"]) and (not linea["encontrado"])),
        "t_independiente": True,
        "t_certificados": certificados,
        "veredicto": (
            "BLS12-381: M0 tiene 126 bits y rhs0 < M0, luego el unico "
            "candidato es Q'=0, R'=p > M. No hay testigo M2 en el patron "
            "cascada. El sistema Q'M+R'=p no contiene t: la "
            "infactibilidad vale para todo t >= 3. La linea exacta de "
            "H_ZK_PORT_11 confirma el mismo resultado."
        ),
    }


def certificar_parte_c():
    p = lote.BLS12_381
    w = 126
    m = 3
    datos = c2c.datos_cascada(p, w, m)
    return {
        "ventana_R": {
            "m": m,
            "r": datos["r"],
            "k0_max": datos["k0_max"],
            "ventanas": datos["k0_max"] + 1,
        },
        "patrones_cascada": 1,
        "hnf_ilp_pendiente": True,
        "motivo": (
            "Con m=3 y r=2 solo cabe una cascada en k0=0; no hay espacio "
            "para un segundo residuo sin salir de la ventana R. El "
            "despeje triangular agota Q' y demuestra que el patron cascada "
            "M2 es infactible para todo t. El HNF+ILP general debe variar "
            "el vector de residuos delta_D/delta_K y la descomposicion "
            "Q'M+R', no solo Q'."
        ),
    }


def construir_recibo():
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_triangular": certificar_parte_a(),
        "parte_b_bls": certificar_parte_b(),
        "parte_c_patrones": certificar_parte_c(),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def _tabla(recibo):
    print("H_ZK_PORT_12  sha256=%s" % recibo["sha256"][:16])
    print("Parte A: perfil triangular")
    print("%-11s %5s %5s %5s %6s %8s %8s %7s"
          % ("cuerpo", "t_jmp", "t_loc", "form", "deficit", "bits_unif",
             "bits_tri", "ahorro"))
    for fila in recibo["parte_a_triangular"]["campos"]:
        print("%-11s %5s %5s %5s %6s %8d %8d %7d"
              % (fila["cuerpo"], str(fila["t_jump"]),
                 str(fila["t_cascade_local"]),
                 str(fila["t_loc_formula"]),
                 str(fila["deficit_formula"]),
                 fila["bits_uniforme"], fila["bits_triangular"],
                 fila["ahorro_bits"]))
    b = recibo["parte_b_bls"]
    print()
    print("Parte B: BLS12-381 triangular")
    print("  M0_bits=%d candidatos_q0=%d soluciones=%d doble=%s"
          % (b["M0_bits"], b["triangular"]["candidatos_q0"],
             b["triangular"]["n_soluciones"], b["doble_certificacion"]))
    print("  rhs=%s" % b["rhs"])
    print("  linea=%s/%s"
          % (b["linea"]["encontrado"], b["linea"].get("motivo")))
    for cert in b["t_certificados"]:
        print("  t=%d linea=%s triangular_sol=%d"
              % (cert["t"], cert["linea_encontrado"],
                 cert["triangular_soluciones"]))
    print()
    print("Parte C: patrones")
    print("  ventanas=%d patrones_cascada=%d hnf_ilp_pendiente=%s"
          % (recibo["parte_c_patrones"]["ventana_R"]["ventanas"],
             recibo["parte_c_patrones"]["patrones_cascada"],
             recibo["parte_c_patrones"]["hnf_ilp_pendiente"]))


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256 no coincide")
    if recibo != construir_recibo():
        fallos.append("el recibo en disco no coincide con el recalculado")
    for fila in recibo.get("parte_a_triangular", {}).get("campos", []):
        if fila["formula_igual"] != (
                fila["t_cascade_local"] == fila["t_loc_formula"]):
            fallos.append("A: formula_igual en %s" % fila["cuerpo"])
        if fila["ahorro_bits"] != (
                fila["bits_uniforme"] - fila["bits_triangular"]):
            fallos.append("A: ahorro en %s" % fila["cuerpo"])
        if fila["ahorro_bits"] < 0:
            fallos.append("A: ahorro negativo en %s" % fila["cuerpo"])
        if fila["deficit_formula"] is not None and fila["deficit_formula"] < 0:
            fallos.append("A: deficit negativo en %s" % fila["cuerpo"])
    b = recibo.get("parte_b_bls", {})
    if b.get("triangular", {}).get("n_soluciones") != 0:
        fallos.append("B: BLS triangular encontro solucion")
    if b.get("linea", {}).get("encontrado"):
        fallos.append("B: BLS linea encontro solucion")
    if not b.get("doble_certificacion"):
        fallos.append("B: doble certificacion fallida")
    if not b.get("t_independiente"):
        fallos.append("B: t_independiente falso")
    for cert in b.get("t_certificados", []):
        if cert["linea_encontrado"] or cert["triangular_soluciones"] != 0:
            fallos.append("B: t=%s con solucion" % cert["t"])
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
        print("RC 0: recibo H_ZK_PORT_12 emitido en %s" % ruta)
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
        print("RC 1: H_ZK_PORT_12 invalido")
        for fallo in fallos:
            print(" - %s" % fallo)
        return 1
    print("RC 0: H_ZK_PORT_12 valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
