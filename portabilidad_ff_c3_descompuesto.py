#!/usr/bin/env python3
"""H_ZK_PORT_22: caja de acarreo con Q y R descompuestos en limbos.

Identidad de la libreria (no la plegadura global de PORT_19/20):

    Q M + R = V,

con ``Q = sum_{i=0}^{m-1} Q_i B^i``, ``R = sum R_i B^i``,
``0 <= Q_i, R_i <= B-1``, ``B = 2^w``, y ``V`` un producto o una suma de
``k_ops`` productos de operandos emulados de ``m_v`` limbos cada uno.

Cada columna suma a lo sumo ``m_qm + k_ops * m_v`` terminos ``<= L^2``,
mas ``R_k <= L``. La caja certificada (cota superior valida para toda
instancia de la identidad por columnas) es

    S_max = (m_qm + k_ops * m_v) L^2 + L
    K_max = floor(S_max / (B - 1)),    K_min = -K_max.

No es la caja global ``t m L`` de PORT_19/20: aquella incluye el pliegue
nativo ``-p U = Q M + R`` y el cociente ``Q`` global; esta es la caja de
la identidad emulada columna a columna. La diferencia entre ambas es la
que produjo los margenes negativos del adaptador.

Solo biblioteca estandar, enteros exactos, sin float, sin red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-22"
VERSION = "1.0.0"
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_DESCOMPUESTO.json"
RUTA_ADAPTADOR = RAIZ / "RECIBO_ADAPTADOR_ECOSISTEMA_FF.json"

CASOS = (
    {
        "id": "gnark_bn254fp",
        "libreria": "Consensys/gnark",
        "campo": "BN254Fp 64x4",
        "w": 64, "m_qm": 4, "m_v": 4, "bits_check": 188,
        "k_ops_gadget": 1,
        "fuente": ("emparams/emparams.go (NbLimbs=4, BitsPerLimb=64); "
                   "field.go (maxCarryBits=188)"),
    },
    {
        "id": "gnark_bls12381fp",
        "libreria": "Consensys/gnark",
        "campo": "BLS12381Fp 64x6",
        "w": 64, "m_qm": 6, "m_v": 6, "bits_check": 189,
        "k_ops_gadget": 1,
        "fuente": ("emparams/emparams.go (NbLimbs=6, BitsPerLimb=64); "
                   "field.go (maxCarryBits=189)"),
    },
    {
        "id": "circom_cubic_200",
        "libreria": "0xPARC/circom-ecdsa",
        "campo": "CheckCarryToZero(64, 246, 6)",
        "w": 64, "m_qm": 4, "m_v": 4, "bits_check": 184,
        "k_ops_gadget": 1,
        "fuente": "secp256k1_utils.circom: CheckCubicModPIsZero(200)",
    },
    {
        "id": "circom_cubic_199",
        "libreria": "0xPARC/circom-ecdsa",
        "campo": "CheckCarryToZero(64, 245, 6)",
        "w": 64, "m_qm": 4, "m_v": 4, "bits_check": 183,
        "k_ops_gadget": 1,
        "fuente": "secp256k1_utils.circom: CheckCubicModPIsZero(199)",
    },
    {
        "id": "circom_cubic_197",
        "libreria": "0xPARC/circom-ecdsa",
        "campo": "CheckCarryToZero(64, 243, 6)",
        "w": 64, "m_qm": 4, "m_v": 4, "bits_check": 181,
        "k_ops_gadget": 1,
        "fuente": "secp256k1_utils.circom: CheckCubicModPIsZero(197)",
    },
    {
        "id": "circom_quadratic_132",
        "libreria": "0xPARC/circom-ecdsa",
        "campo": "CheckCarryToZero(64, 168, 5)",
        "w": 64, "m_qm": 4, "m_v": 3, "bits_check": 106,
        "k_ops_gadget": 1,
        "fuente": ("secp256k1_utils.circom: CheckQuadraticModPIsZero(132); "
                   "132 bits = 3 limbos de 64"),
    },
    {
        "id": "halo2_bn254_88x3",
        "libreria": "axiom-crypto/halo2-lib",
        "campo": "BN254 88x3",
        "w": 88, "m_qm": 3, "m_v": 3, "bits_check": 107,
        "k_ops_gadget": 1,
        "fuente": ("check_carry_to_zero.rs: range_bits=107; "
                   "FpChip::new(&range, 88, 3)"),
    },
    {
        "id": "sp1_byte_32",
        "libreria": "succinctlabs/sp1",
        "campo": "256-bit byte limbs",
        "w": 8, "m_qm": 32, "m_v": 32, "bits_check": 31,
        "k_ops_gadget": 1,
        "fuente": ("params.rs: NB_BITS_PER_LIMB=8; "
                   "presupuesto w+bits(K_max)=31 del certificado"),
    },
)


def cota_descompuesta(w, m_qm, m_v=1, k_ops=1):
    """Caja certificada de la identidad Q M + R = V por columnas."""
    if w < 1 or m_qm < 1 or m_v < 1 or k_ops < 1:
        raise ValueError("w, m_qm, m_v, k_ops >= 1")
    B = 1 << w
    L = B - 1
    terminos = m_qm + k_ops * m_v
    s_max = terminos * L * L + L
    k_max = s_max // (B - 1)
    return {
        "w": w,
        "m_qm": m_qm,
        "m_v": m_v,
        "k_ops": k_ops,
        "B": B,
        "L": L,
        "terminos": terminos,
        "S_max": s_max,
        "K_max": k_max,
        "K_min": -k_max,
        "bits": k_max.bit_length(),
        "rango": 2 * k_max + 1,
    }


def k_ops_max(w, m_qm, m_v, bits_check):
    """Mayor numero de productos encadenados que cabe en bits_check."""
    if bits_check < 1:
        return 0
    B = 1 << w
    L = B - 1
    num = (1 << bits_check) * (B - 1) - 1 - L
    if num < m_qm * L * L:
        return 0
    k = (num // (L * L) - m_qm) // m_v
    if k < 0:
        k = 0
    while cota_descompuesta(w, m_qm, m_v, k + 1)["bits"] <= bits_check:
        k += 1
    while k > 0 and cota_descompuesta(w, m_qm, m_v, k)["bits"] > bits_check:
        k -= 1
    return k


def evaluar(caso):
    c = cota_descompuesta(caso["w"], caso["m_qm"], caso["m_v"], 1)
    kmax = k_ops_max(caso["w"], caso["m_qm"], caso["m_v"],
                     caso["bits_check"])
    margen_bits = caso["bits_check"] - c["bits"]
    margen_ops = kmax - caso["k_ops_gadget"]
    clase = "MARGEN" if margen_bits >= 0 and margen_ops >= 0 else "DEFICIT"
    fila = dict(caso)
    fila.update({
        "cota": c,
        "k_ops_max": kmax,
        "k_ops_max_bits": kmax.bit_length(),
        "margen_bits": margen_bits,
        "margen_ops": margen_ops,
        "clasificacion": clase,
        "nota": ("Cota superior valida para la identidad por columnas; "
                 "el maximo real de una instancia puede ser menor."),
    })
    return fila


def comparar_adapter(filas):
    if not RUTA_ADAPTADOR.exists():
        return []
    ad = {f["id"]: f for f in
          json.loads(RUTA_ADAPTADOR.read_text(encoding="utf-8"))["filas"]}
    comp = []
    for f in filas:
        a = ad.get(f["id"])
        if a is None:
            continue
        am = a.get("margen_bits")
        dm = f["margen_bits"]
        if am is None:
            clase = "ANALITICO"
        elif am < 0 and dm >= 0:
            clase = "DIFERENCIA_MODELO"
        elif am < 0 and dm < 0:
            clase = "DEFICIT"
        else:
            clase = "MARGEN"
        comp.append({
            "id": f["id"],
            "margen_global_modelo_b": am,
            "margen_descompuesto": dm,
            "clasificacion": clase,
        })
    return comp


def construir_recibo():
    filas = [evaluar(c) for c in CASOS]
    comp = comparar_adapter(filas)
    resumen = {
        "casos": len(filas),
        "margen": sum(1 for f in filas if f["clasificacion"] == "MARGEN"),
        "deficit": sum(1 for f in filas
                       if f["clasificacion"] == "DEFICIT"),
        "diferencia_modelo": sum(1 for c in comp
                                  if c["clasificacion"]
                                  == "DIFERENCIA_MODELO"),
    }
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_modelo": {
            "identidad": "Q M + R = V",
            "Q": "sum Q_i B^i, 0 <= Q_i <= B-1",
            "R": "sum R_i B^i, 0 <= R_i <= B-1",
            "V": "k_ops productos de operandos de m_v limbos",
            "S_max": "(m_qm + k_ops*m_v) L^2 + L",
            "K_max": "floor(S_max/(B-1))",
            "nota": ("No es la caja global t m L de PORT_19/20; esta "
                     "incluye el pliegue nativo -pU y el cociente global."),
        },
        "parte_b_casos": filas,
        "parte_c_comparacion_adapter": comp,
        "parte_d_veredicto": (
            "Los margenes negativos del adaptador son diferencia de modelo, "
            "no deficits: el Modelo B global incluye el pliegue nativo -pU y "
            "el cociente Q global; las librerias usan Q y R descompuestos y "
            "acarreo por columna. Bajo la caja descompuesta todos los casos "
            "tienen margen positivo (gnark +121, circom +117/+116/+114/+39, "
            "halo2 +16, sp1 +17 bits). No enviar los negativos en B2B. El "
            "t_min=(6,6,8,5,3) sigue siendo el certificado de la plegadura "
            "global; no es el carry de las librerias."),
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
    print("  caso                  w   m_qm m_v bits_check bits_dec margen_bits "
          "k_ops_max(bits)  clase")
    for f in recibo["parte_b_casos"]:
        print("  %-20s %3d %4d %3d %10d %8d %11d %14d  %s"
              % (f["id"], f["w"], f["m_qm"], f["m_v"], f["bits_check"],
                 f["cota"]["bits"], f["margen_bits"], f["k_ops_max_bits"],
                 f["clasificacion"]))
    if recibo["parte_c_comparacion_adapter"]:
        print("  comparacion con adaptador:")
        for c in recibo["parte_c_comparacion_adapter"]:
            print("    %-20s global=%6s descompuesto=%6d %s"
                  % (c["id"], c["margen_global_modelo_b"],
                     c["margen_descompuesto"], c["clasificacion"]))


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
            print("RC 1: recibo descompuesto invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: recibo descompuesto valido (sha256 %s)"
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
