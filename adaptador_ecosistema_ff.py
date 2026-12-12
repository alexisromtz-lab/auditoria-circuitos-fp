#!/usr/bin/env python3
"""Adaptador explicito de ecosistema foreign-field a Modelo B.

Traduce los parametros reales de cada libreria a la terna ``(p, M, w, m)``
del certificado ``certificado_ff`` y compara su capacidad de carry con el
intervalo certificado ``[K_min, K_max(t_min)]``.

Clasificaciones:

- ``MARGEN``: la capacidad de carry declarada cubre ``bits(K_max)``.
- ``DEFICIT``: no lo cubre; es una **observacion bajo la convencion
  declarada**, no una afirmacion de soundness hasta validar el gadget.
- ``ANALITICO``: la enumeracion exacta se omitio (p. ej. 32 limbos de byte);
  se usa la cota analitica de pliegue unico.
- ``NO_COMPARABLE``: la libreria no expone una capacidad de carry homogenea.

Aritmetica exacta ``int``, sin ``float``, reloj ni red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import certificado_ff as cf
import portabilidad_ff_batch as lote
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "RECIBO_ADAPTADOR_ECOSISTEMA_FF.json"
ESQUEMA = "auditoria-circuitos-fp/adaptador-ecosistema-ff"
VERSION = "1.0.0"

BN254 = lote.BN254
BLS12_381 = lote.BLS12_381
SECP256K1 = 2 ** 256 - 2 ** 32 - 977
BABYBEAR = 2 ** 31 - 2 ** 27 + 1

CAP = 2_000_000
_CACHE = {}


def _cert(p, M, w, m):
    clave = (p, M, w, m)
    if clave not in _CACHE:
        _CACHE[clave] = cf.certificar(p, M, w, m, 0, cap=CAP)
    return _CACHE[clave]


def _gnark(nombre, campo, p, M, w, m):
    native_bits = p.bit_length()
    max_carry = native_bits - 2 - w
    max_overflow = min(max(0, max_carry - 4), 96)
    return {
        "id": nombre,
        "libreria": "Consensys/gnark",
        "campo": campo,
        "fuente": ("std/math/emulated/emparams/emparams.go; "
                   "std/math/emulated/field.go (maxCarryBits)"),
        "p": p, "M": M, "w": w, "m": m,
        "max_overflow": max_overflow,
        "max_carry_bits": max_carry,
        "capacidad_bits": max_carry if max_carry > 0 else None,
        "capacidad_tipo": "maxCarryBits = FieldBitLen(native)-2-BitsPerLimb",
        "convencion": ("maxCarryBits es la mayor magnitud de carry entera "
                       "que mantiene el coeficiente bajo el primo nativo"),
    }


def _circom(nombre, m_param, tipo):
    offset = 46 if tipo == "cubico" else 36
    n = 64
    epsilon = 3
    m_carry = m_param + offset
    ancho = m_carry + epsilon - n
    return {
        "id": nombre,
        "libreria": "0xPARC/circom-ecdsa",
        "campo": "secp256k1 %s" % tipo,
        "fuente": ("circuits/bigint.circom (CheckCarryToZero); "
                   "circuits/secp256k1.circom"),
        "p": BN254, "M": SECP256K1, "w": 64, "m": 4,
        "m_param": m_param,
        "m_carry": m_carry,
        "num2bits_ancho": ancho,
        "capacidad_bits": ancho - 1,
        "capacidad_tipo": ("Num2Bits(m_carry+EPSILON-n) con "
                            "m_carry=%d" % m_carry),
        "convencion": ("capacidad = ancho-1; m_carry=m_param+%d; "
                       "n=64; EPSILON=3" % offset),
    }


def _halo2(nombre="halo2_bn254_88x3"):
    limb_bits = 88
    num_limbs = 3
    log2_ceil = 2
    max_limb_bits = log2_ceil + 2 * limb_bits
    epsilon = 3
    lookup_bits = 18
    rango = max_limb_bits - limb_bits + epsilon
    range_bits = ((rango + lookup_bits) // lookup_bits) * lookup_bits - 1
    return {
        "id": nombre,
        "libreria": "axiom-crypto/halo2-lib",
        "campo": "BN254 CRTInteger 88x3",
        "fuente": ("halo2-ecc/src/bigint/check_carry_to_zero.rs; "
                   "halo2-ecc/src/fields/tests/fp/mod.rs"),
        "p": BN254, "M": BN254, "w": limb_bits, "m": num_limbs,
        "limb_bits": limb_bits,
        "max_limb_bits": max_limb_bits,
        "lookup_bits": lookup_bits,
        "range_bits": range_bits,
        "capacidad_bits": range_bits,
        "capacidad_tipo": ("range_bits = round_up(max_limb_bits-limb_bits+3, "
                            "lookup_bits)-1"),
        "convencion": ("limb_bits=88, num_limbs=3 y lookup_bits=18 son el "
                       "caso de prueba de halo2-lib; la libreria es parametrizable"),
    }


def _sp1(nombre="sp1_byte_32"):
    return {
        "id": nombre,
        "libreria": "succinctlabs/sp1",
        "campo": "256-bit precompile con limbos de byte",
        "fuente": ("crates/curves/src/params.rs (NB_BITS_PER_LIMB=8); "
                   "crates/core/machine/src/operations/field/range.rs"),
        "p": BABYBEAR, "M": SECP256K1, "w": 8, "m": 32,
        "capacidad_bits": None,
        "capacidad_tipo": "limbos de byte; sin capacidad K homogenea",
        "convencion": ("El rango nativo es byte a byte; el certificado da "
                       "t_min y bits(K_max) en modo analitico"),
    }


CASOS = [
    _gnark("gnark_bn254fp", "BN254Fp (fourLimbPrimeField)",
           BN254, BN254, 64, 4),
    _gnark("gnark_bls12381fp", "BLS12381Fp (sixLimbPrimeField)",
           BLS12_381, BLS12_381, 64, 6),
    _circom("circom_cubic_200", 200, "cubico"),
    _circom("circom_cubic_199", 199, "cubico"),
    _circom("circom_cubic_197", 197, "cubico"),
    _circom("circom_quadratic_132", 132, "cuadratico"),
    _halo2(),
    _sp1(),
]


def evaluar(caso):
    p, M, w, m = caso["p"], caso["M"], caso["w"], caso["m"]
    r = _cert(p, M, w, m)
    out = r["resultado"]
    cotas = r["cotas"]
    bits_k = cotas["bits_acarreo"]
    certificado = {
        "t_min": out["t_min"],
        "exacto": out["exacto"],
        "metodo": out["metodo"],
        "sector": out["sector"],
        "K_min": cotas["K_min"],
        "K_max": cotas["K_max"],
        "bits_K": bits_k,
        "w_mas_bits_K": w + bits_k,
        "infactibilidad_omitida": r["infactibilidad"]["omitido"],
        "espacio": r["infactibilidad"]["espacio"],
    }
    cap = caso.get("capacidad_bits")
    if not out["exacto"]:
        margen = None if cap is None else cap - bits_k
        clase = "ANALITICO"
    elif cap is None:
        margen = None
        clase = "NO_COMPARABLE"
    else:
        margen = cap - bits_k
        clase = "MARGEN" if margen >= 0 else "DEFICIT"
    fila = dict(caso)
    fila["certificado"] = certificado
    fila["margen_bits"] = margen
    fila["clasificacion"] = clase
    fila["nota"] = (
        "La comparacion usa la convencion declarada; no es una afirmacion "
        "de soundness hasta validar el gadget concreto contra el testigo."
    )
    return fila


def construir_recibo():
    filas = [evaluar(caso) for caso in CASOS]
    resumen = {
        "casos": len(filas),
        "margen": sum(1 for f in filas if f["clasificacion"] == "MARGEN"),
        "deficit": sum(1 for f in filas if f["clasificacion"] == "DEFICIT"),
        "analitico": sum(1 for f in filas
                          if f["clasificacion"] == "ANALITICO"),
        "no_comparable": sum(1 for f in filas
                             if f["clasificacion"] == "NO_COMPARABLE"),
        "deficit_ids": [f["id"] for f in filas
                        if f["clasificacion"] == "DEFICIT"],
        "margen_ids": [f["id"] for f in filas
                       if f["clasificacion"] == "MARGEN"],
    }
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "filas": filas,
        "resumen": resumen,
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256")
    recomputado = construir_recibo()
    if recomputado != recibo:
        fallos.append("recalculo")
    return fallos


def _tabla(recibo):
    print("  caso                  w   m  t_min  exacto  bits_K  w+bits  "
          "cap  margen  clase")
    for f in recibo["filas"]:
        c = f["certificado"]
        cap = f.get("capacidad_bits")
        margen = f.get("margen_bits")
        print("  %-20s %3d %3d %6s %6s %7d %7d %4s %7s  %s"
              % (f["id"], f["w"], f["m"], str(c["t_min"])[:6],
                 c["exacto"], c["bits_K"], c["w_mas_bits_K"],
                 "-" if cap is None else cap,
                 "-" if margen is None else margen,
                 f["clasificacion"]))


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
            print("RC 1: adaptador invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: adaptador valido (sha256 %s)"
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
