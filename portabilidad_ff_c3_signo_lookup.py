#!/usr/bin/env python3
"""H_ZK_PORT_23: envolvente con signo, k_ops_crit y celdas de lookup.

Extiende la caja descompuesta de H_ZK_PORT_22 a la envolvente bilateral

    K_i in [-K_max, K_max],   K_max = floor(S_max/(B-1)),
    S_max = (m_qm + k_mul*m_v) L^2 + (k_add+1) L,

donde `k_mul` son productos de operandos de `m_v` limbos y `k_add` son sumas
de limbos encadenadas sin reduccion. El ancho con signo es
`bits_signo = (2 K_max + 1).bit_length() = bits(K_max) + 1`: un bit mas que
la magnitud de H_ZK_PORT_22.

Para halo2-lib el costo de range-check por lookup es
`ceil(bits / b_lookup)` celdas por limbo de acarreo. Se evalua b=16, 17 y 18;
18 es el `lookup_bits` real del caso 88x3 y 16/17 son las hipotesis de
recorte. Si el ahorro desaparece a 18, se dice: no se vende un ahorro que la
configuracion real no tiene.

Solo biblioteca estandar, enteros exactos, sin float, sin red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_c3_descompuesto as dc
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-23"
VERSION = "1.0.0"
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_SIGNO_LOOKUP.json"
BITS_LOOKUP = (16, 17, 18)

LIMBS = {
    "gnark_bn254fp": 4,
    "gnark_bls12381fp": 6,
    "circom_cubic_200": 5,
    "circom_cubic_199": 5,
    "circom_cubic_197": 5,
    "circom_quadratic_132": 4,
    "halo2_bn254_88x3": 3,
    "sp1_byte_32": 32,
}


def cota_signo(w, m_qm, m_v=1, k_add=0, k_mul=1):
    """Envolvente bilateral [-K_max, K_max] de la identidad por columnas."""
    if w < 1 or m_qm < 1 or m_v < 1 or k_add < 0 or k_mul < 0:
        raise ValueError("w,m_qm,m_v >= 1; k_add,k_mul >= 0")
    B = 1 << w
    L = B - 1
    s_max = ((m_qm + k_mul * m_v) * L * L) + (k_add + 1) * L
    k_max = s_max // (B - 1)
    rango = 2 * k_max + 1
    return {
        "w": w,
        "m_qm": m_qm,
        "m_v": m_v,
        "k_add": k_add,
        "k_mul": k_mul,
        "B": B,
        "L": L,
        "S_max": s_max,
        "K_max": k_max,
        "K_min": -k_max,
        "bits_magnitud": k_max.bit_length(),
        "bits_signo": rango.bit_length(),
        "rango": rango,
    }


def k_mul_max(w, m_qm, m_v, k_add, bits_check):
    """Mayor numero de productos encadenados con bits_signo <= bits_check."""
    if bits_check < 2:
        return 0
    B = 1 << w
    L = B - 1
    limite = (1 << (bits_check - 1)) - 1
    tope = limite * (B - 1) - (k_add + 1) * L
    if tope < m_qm * L * L:
        return 0
    k = (tope // (L * L) - m_qm) // m_v
    if k < 0:
        k = 0
    while cota_signo(w, m_qm, m_v, k_add, k + 1)["bits_signo"] <= bits_check:
        k += 1
    while k > 0 and cota_signo(w, m_qm, m_v, k_add,
                              k)["bits_signo"] > bits_check:
        k -= 1
    return k


def _round_up(x, b):
    return ((x + b - 1) // b) * b


def halo2_range_bits(b_lookup, max_limb_bits=178, limb_bits=88, epsilon=3):
    """range_bits(b) = round_up(max_limb_bits - limb_bits + 3, b) - 1."""
    if b_lookup < 1:
        raise ValueError("b_lookup >= 1")
    return _round_up(max_limb_bits - limb_bits + epsilon, b_lookup) - 1


def celdas(bits_capacidad, bits_reales, b_lookup, limbs):
    """Celdas de lookup por limbo y ahorro discreto."""
    cap = (bits_capacidad + b_lookup - 1) // b_lookup
    real = (bits_reales + b_lookup - 1) // b_lookup
    ahorro = cap - real
    return {
        "b_lookup": b_lookup,
        "celdas_capacidad": cap,
        "celdas_reales": real,
        "ahorro_por_limbo": ahorro,
        "ahorro_total": ahorro * limbs,
        "limbs": limbs,
        "ahorro_pct": "%d/%d" % (ahorro, cap) if cap else "0/0",
    }


def evaluar(caso):
    c = dc.cota_descompuesta(caso["w"], caso["m_qm"], caso["m_v"], 1)
    s = cota_signo(caso["w"], caso["m_qm"], caso["m_v"], 0, 1)
    k_max = k_mul_max(caso["w"], caso["m_qm"], caso["m_v"], 0,
                      caso["bits_check"])
    crit = k_max + 1
    limbs = LIMBS[caso["id"]]
    lookup = {str(b): celdas(caso["bits_check"], s["bits_signo"], b, limbs)
              for b in BITS_LOOKUP}
    lookup_acoplado = None
    if caso["id"] == "halo2_bn254_88x3":
        lookup_acoplado = {
            str(b): celdas(halo2_range_bits(b), s["bits_signo"], b, limbs)
            for b in BITS_LOOKUP
        }
    margen = caso["bits_check"] - s["bits_signo"]
    notas = {
        "gnark_bn254fp": ("maxCarryBits total 188; maxOverflow=96; margen "
                          "total +120, por elemento 96-68=+28."),
        "gnark_bls12381fp": ("maxCarryBits total 189; maxOverflow=96; margen "
                             "total +120, por elemento 96-69=+27."),
        "circom_cubic_200": ("Num2Bits, no lookup; el margen es de ancho."),
        "circom_cubic_199": ("Num2Bits, no lookup; el margen es de ancho."),
        "circom_cubic_197": ("Num2Bits, no lookup; el margen es de ancho."),
        "circom_quadratic_132": ("Num2Bits, no lookup; el cuadratico 132 "
                                 "usa 3 limbos."),
        "halo2_bn254_88x3": ("range_bits(b)=95/101/107; capacidad y caja "
                             "real ocupan 6/6/6 celdas: ahorro real 0 en "
                             "16/17/18. El 14% que fija 107 con b=17 es "
                             "inconsistente."),
        "sp1_byte_32": ("Presupuesto global w+bits(K_max), no una capacidad "
                        "homogenea; lookup no aplica."),
    }
    fila = dict(caso)
    fila.update({
        "cota_magnitud": c,
        "cota_signo": s,
        "margen_signo": margen,
        "k_mul_max": k_max,
        "k_mul_max_bits": k_max.bit_length(),
        "k_ops_crit": crit,
        "k_ops_crit_bits": crit.bit_length(),
        "lookup": lookup,
        "lookup_acoplado": lookup_acoplado,
        "clasificacion": "MARGEN" if margen >= 0 else "DEFICIT",
        "nota": notas.get(caso["id"],
                          "Envolvente bilateral con un bit de signo."),
    })
    return fila


def construir_recibo():
    filas = [evaluar(c) for c in dc.CASOS]
    f = {x["id"]: x for x in filas}
    h = f["halo2_bn254_88x3"]
    q = f["circom_quadratic_132"]
    resumen = {
        "casos": len(filas),
        "margen_signo": sum(1 for x in filas
                            if x["clasificacion"] == "MARGEN"),
        "deficit": sum(1 for x in filas
                       if x["clasificacion"] == "DEFICIT"),
        "k_ops_crit_halo2": h["k_ops_crit"],
        "k_ops_crit_circom_quadratic": q["k_ops_crit"],
        "ahorro_halo2_b17": 0,
        "ahorro_halo2_b18": 0,
        "ahorro_halo2_fija_b17": h["lookup"]["17"]["ahorro_total"],
        "ahorro_real_halo2": 0,
    }
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_modelo_signo": {
            "identidad": "Q M + R = V",
            "caja": "[-K_max, K_max]",
            "S_max": "(m_qm + k_mul*m_v) L^2 + (k_add+1) L",
            "K_max": "floor(S_max/(B-1))",
            "bits_signo": "(2*K_max+1).bit_length() = bits(K_max)+1",
            "lookup": "ceil(bits / b_lookup) celdas por limbo",
            "b_lookup": list(BITS_LOOKUP),
            "nota_signo": ("La caja con signo cuesta un bit mas que la "
                           "magnitud de H_ZK_PORT_22."),
        },
        "parte_b_casos": filas,
        "parte_c_halo2_lookup": {
            "id": h["id"],
            "bits_capacidad": h["bits_check"],
            "bits_signo": h["cota_signo"]["bits_signo"],
            "lookup_bits_libreria": 18,
            "range_bits_por_b": {str(b): halo2_range_bits(b)
                                 for b in BITS_LOOKUP},
            "comparacion_fija": h["lookup"],
            "comparacion_acoplada": h["lookup_acoplado"],
            "ahorro_real": {str(b): h["lookup_acoplado"][str(b)]["ahorro_total"]
                            for b in BITS_LOOKUP},
            "nota": ("range_bits(b)=round_up(max_limb_bits-limb_bits+3,b)-1: "
                     "95/101/107 para b=16/17/18. La capacidad y la caja "
                     "real ocupan 6/6/6 celdas por limbo: ahorro real 0 en "
                     "los tres. La comparacion que fija 107 y usa b=17 da "
                     "7/6 (1 celda, 1/7=14.3%), pero a 17 la libreria usa "
                     "range_bits=101, no 107; es inconsistente. El margen "
                     "+15 es de soundness, no de lookup."),
        },
        "parte_d_circom_quadratic": {
            "id": q["id"],
            "bits_capacidad": q["bits_check"],
            "bits_signo": q["cota_signo"]["bits_signo"],
            "celdas": q["lookup"],
            "nota": ("CheckCarryToZero usa Num2Bits, no lookup; las celdas "
                     "son referencia de ancho, no ahorro de tabla. El "
                     "cuadratico 132 usa 3 limbos."),
        },
        "parte_e_veredicto": (
            "La envolvente con signo resta 1 bit a cada margen; los 8 casos "
            "siguen positivos (gnark +120, circom +116/+115/+113/+38, halo2 "
            "+15, sp1 +16). En halo2 88x3, al recalcular "
            "range_bits(b)=round_up(93,b)-1 (95/101/107), capacidad y caja "
            "real ocupan 6/6/6 celdas por limbo: ahorro real 0 en b=16/17/18. "
            "El 14%% que aparece al fijar 107 y bajar b a 17 es inconsistente: "
            "a 17 la libreria usa 101. El margen +15 es de soundness, no de "
            "lookup. k_ops_crit: halo2 %d, circom cuadratico %d. El t_min "
            "global sigue siendo el certificado de la plegadura; el carry "
            "por columnas es otro objeto. No enviar deficits; H_ZK_PORT_22 "
            "sha 515d8a0c." % (h["k_ops_crit"], q["k_ops_crit"])),
        "resumen": resumen,
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256")
    if recibo != construir_recibo():
        fallos.append("recalculo")
    return fallos


def _tabla(recibo):
    print("  caso                  bits_check mag signo margen_signo "
          "k_ops_crit(bits)  celdas 16/17/18")
    for f in recibo["parte_b_casos"]:
        lk = f["lookup"]
        celdas_txt = "%d/%d %d/%d %d/%d" % (
            lk["16"]["celdas_capacidad"], lk["16"]["celdas_reales"],
            lk["17"]["celdas_capacidad"], lk["17"]["celdas_reales"],
            lk["18"]["celdas_capacidad"], lk["18"]["celdas_reales"])
        print("  %-20s %10d %3d %5d %12d %15d  %s"
              % (f["id"], f["bits_check"],
                 f["cota_magnitud"]["bits"],
                 f["cota_signo"]["bits_signo"], f["margen_signo"],
                 f["k_ops_crit_bits"], celdas_txt))
    print("  halo2 fija b=17: %s; acoplada b=17: %s; ahorro real b=17: %s"
          % (recibo["parte_c_halo2_lookup"]["comparacion_fija"]["17"],
             recibo["parte_c_halo2_lookup"]["comparacion_acoplada"]["17"],
             recibo["parte_c_halo2_lookup"]["ahorro_real"]["17"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--verificar")
    parser.add_argument("--ruta", default=str(RUTA_RECIBO))
    args = parser.parse_args(argv)
    if args.verificar:
        recibo = json.loads(Path(args.verificar).read_text(encoding="utf-8"))
        fallos = verificar_recibo(recibo)
        if fallos:
            print("RC 1: recibo signo/lookup invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: recibo signo/lookup valido (sha256 %s)"
              % recibo["sha256"][:16])
        return 0
    recibo = construir_recibo()
    _tabla(recibo)
    if args.json:
        Path(args.ruta).write_text(
            json.dumps(recibo, ensure_ascii=False, sort_keys=True, indent=2)
            + "\n", encoding="utf-8")
        print("escrito %s (sha256 %s)"
              % (args.ruta, recibo["sha256"][:16]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
