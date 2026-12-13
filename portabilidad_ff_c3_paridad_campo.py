#!/usr/bin/env python3
"""H_ZK_PORT_30: ley de paridad del campo nativo y diagrama de fases (N, r).

PORT_25/27/28/29 barren ``(w, m)`` y miden el margen ``Delta``, pero no
codifican *por que* BN254 admite ``127x2`` y BLS12-381 no, ni por que
``128x2`` no es una opcion real.  Aqui se hacen explicitas las tres
restricciones de admisibilidad sobre el ancho de limbo ``w``:

    C1       (cobertura)        w * m >= bits_p
    C2_bits  (no desborde)      2 * w <= bits_p
    C2_primo (no envolvente)    S_max(w, m, k_mul=1, k_add=0) < p

``S_max = (m_qm + k_mul*m_v) L^2 + (k_add+1) L`` con ``L = 2^w - 1`` (la caja
de H_ZK_PORT_23), y ``p`` el primo del campo nativo (escalar de la curva).

Con ``C1 & C2_bits`` la asimetria queda explicada por la *paridad* de
``bits_p``:

  * BN254 (254, par): ``127x2`` cumple C1 (254 >= 254) y C2_bits (254 <= 254):
    existe un 2-limbo de 32 filas con margen +13.
  * BLS12-381 (255, impar): ``m = 2`` exigiria ``2w >= 255`` (C1) y
    ``2w <= 255`` (C2_bits); como ``2w = 255`` es imposible, **no existe
    ningun 2-limbo**.  ``128x2`` cae por C2_bits (256 > 255), no por el tope
    ``[64, 128)`` del barrido de PORT_25.

Con ``C2_primo`` se afina el nivel:

  * BN254: ``p ~ 2^253.6 < 2^254``.  Para ``127x2``, ``L^2 = (2^127-1)^2 ~
    2^254 > p``, de modo que ``S_max > p`` y la reduccion modular envolveria:
    ``127x2`` queda excluido y BN254 converge a ``86x3``.
  * BLS12-381: todas las configuraciones legales tienen ``S_max << p``
    (``86x3 ~ 2^174``), asi que C2_primo no cambia nada.

Sobre las configuraciones legales se construye el diagrama de fases
``(N, r)`` con dos contabilidades de ``Reduce()`` (``pre(r) =
floor(r/(r_crit+1))`` pre-reducciones por multiplicacion, de H_ZK_PORT_29):

    aditiva:    ceil(N / k_mul_max) + N * pre(r)
    compartida: max(ceil(N / k_mul_max), N * pre(r))

Se verifica que ``64x4`` en BLS12-381 solo gana en el rectangulo
``{2 <= N <= 15} x {0 <= r <= 1}`` y que ``86x3`` domina fuera, tanto con
contabilidad aditiva como compartida (sin acoplamiento cruzado en el borde).

Solo biblioteca estandar, enteros exactos, sin float, sin red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_c3_costo_amortizado as ca
import portabilidad_ff_c3_fanin_aditivo as fa
import portabilidad_ff_c3_perfiles_ecc as pe
import portabilidad_ff_c3_signo_lookup as sl
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-30"
VERSION = "1.0.0"
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_PARIDAD_CAMPO.json"

CAMPOS = ca.CAMPOS
BITS = dict(CAMPOS)
B_REAL = ca.B_REAL
CONFIGS = ca.CONFIGS
REGLAS = pe.REGLAS

PRIMOS = {
    "bn254": 21888242871839275222246405745257275088548364400416034343698204186575808495617,
    "bls12_381": 52435875175126190479447740508185965837690552500527637822603658699938581184513,
}

# Candidatos que el barrido [64,128) de PORT_25 no explora y que aqui si se
# juzgan explicitamente (128x2 debe caer por C2_bits, no por el tope).
EXTRA = {
    "bn254": ((128, 2),),
    "bls12_381": ((127, 2), (128, 2)),
}

N_GRID = (2, 4, 8, 15, 16, 32, 256)
R_GRID = (0, 1, 2, 5, 89, 90, 417, 418)
ACCOUNT = ("aditiva", "compartida")
REGLA_DIAGRAMA = "pass"

_PCACHE = {}


def _p(campo, w, m):
    clave = (campo, w, m)
    if clave not in _PCACHE:
        _PCACHE[clave] = ca.config(campo, BITS[campo], w, m)
    return _PCACHE[clave]


def candidatos(campo):
    vistos = []
    for par in CONFIGS[campo] + EXTRA.get(campo, ()):
        if par not in vistos:
            vistos.append(par)
    return vistos


def admisibilidad(campo, w, m):
    bits_p = BITS[campo]
    p = PRIMOS[campo]
    L = (1 << w) - 1
    L2 = L * L
    s_max = sl.cota_signo(w, m, m, 0, 1)["S_max"]
    c1 = w * m >= bits_p
    c2b = 2 * w <= bits_p
    c2p = s_max < p
    if not c1:
        motivo = "C1"
    elif not c2b:
        motivo = "C2_bits"
    elif not c2p:
        motivo = "C2_primo"
    else:
        motivo = "legal"
    return {
        "w": w,
        "m": m,
        "bits_p": bits_p,
        "p_bits": p.bit_length(),
        "C1_cobertura": c1,
        "C2_bits": c2b,
        "C2_primo": c2p,
        "legal_c2bits": c1 and c2b,
        "legal_primo": c1 and c2b and c2p,
        "L2": L2,
        "S_max": s_max,
        "L2_mayor_p": L2 >= p,
        "S_max_mayor_p": s_max >= p,
        "motivo": motivo,
    }


def legales(campo, modo):
    out = []
    for w, m in candidatos(campo):
        a = admisibilidad(campo, w, m)
        ok = a["legal_c2bits"] if modo == "C2_bits" else a["legal_primo"]
        if ok:
            out.append((w, m))
    return out


def coste_paridad(p, N, r, c_red, modo):
    rc = fa.r_crit(p)
    pre = fa.pre_reducciones(r, rc)
    k = ca.k_mul_max_r(p, r)
    if k < 1:
        return None
    red_cadena = (N + k - 1) // k
    red_fanin = N * pre
    if modo == "aditiva":
        red = red_cadena + red_fanin
    else:
        red = max(red_cadena, red_fanin)
    return {
        "config": "%dx%d" % (p["w"], p["m"]),
        "pre": pre,
        "red_cadena": red_cadena,
        "red_fanin": red_fanin,
        "reducciones": red,
        "C_red": c_red,
        "coste": N * p["filas_totales"] + red * c_red,
    }


def ganador(campo, N, r, pares, nombre_regla, modo):
    regla = REGLAS[nombre_regla]
    filas = []
    for w, m in pares:
        c = coste_paridad(_p(campo, w, m), N, r, regla(_p(campo, w, m)),
                          modo)
        if c is not None:
            filas.append(c)
    if not filas:
        return {"ganador": None, "ganadores": [], "costes": []}
    mejor = min(f["coste"] for f in filas)
    gan = sorted(f["config"] for f in filas if f["coste"] == mejor)
    return {"ganador": gan[0], "ganadores": gan, "costes": filas}


def diagrama(campo, modo_legal, modo_acct, nombre_regla=REGLA_DIAGRAMA):
    pares = legales(campo, modo_legal)
    filas = []
    for N in N_GRID:
        gs = []
        for r in R_GRID:
            res = ganador(campo, N, r, pares, nombre_regla, modo_acct)
            gs.append(res["ganador"])
        filas.append({"N": N, "ganadores": gs})
    return {"pares": ["%dx%d" % p for p in pares], "filas": filas}


def region_64x4(campo, modo_legal, modo_acct, nombre_regla):
    pares = legales(campo, modo_legal)
    dentro = True
    fuera = True
    for N in range(2, 41):
        for r in range(0, 4):
            g = ganador(campo, N, r, pares, nombre_regla, modo_acct)["ganador"]
            en_rect = (2 <= N <= 15 and 0 <= r <= 1)
            if en_rect and g != "64x4":
                dentro = False
            if not en_rect and g == "64x4":
                fuera = False
    return {"todo_rect_64x4": dentro, "64x4_fuera_rect": fuera,
            "region_exacta": dentro and fuera}


def bn_127x2_c2bits(nombre_regla, modo_acct, N=8):
    pares = legales("bn254", "C2_bits")
    bajo = all(ganador("bn254", N, r, pares, nombre_regla,
                        modo_acct)["ganador"] == "127x2"
               for r in range(0, 90))
    alto = all(ganador("bn254", N, r, pares, nombre_regla,
                        modo_acct)["ganador"] != "127x2"
               for r in (90, 100, 417, 418))
    return bajo and alto


def bn_86x3_primo(nombre_regla, modo_acct):
    pares = legales("bn254", "primo")
    return all(ganador("bn254", N, r, pares, nombre_regla,
                        modo_acct)["ganador"] == "86x3"
               for N in N_GRID for r in R_GRID)


def convergencia_86x3_primo(nombre_regla, modo_acct):
    for campo in ("bn254", "bls12_381"):
        pares = legales(campo, "primo")
        for N in N_GRID:
            for r in R_GRID:
                if N > 15 or r > 1:
                    g = ganador(campo, N, r, pares, nombre_regla,
                                modo_acct)["ganador"]
                    if g != "86x3":
                        return False
    return True


def acuerdo_aditiva_compartida(campo, modo_legal, nombre_regla):
    pares = legales(campo, modo_legal)
    for N in N_GRID:
        for r in R_GRID:
            a = ganador(campo, N, r, pares, nombre_regla,
                        "aditiva")["ganador"]
            b = ganador(campo, N, r, pares, nombre_regla,
                        "compartida")["ganador"]
            if a != b:
                return False
    return True


def construir_recibo():
    adm = {campo: {"%dx%d" % (w, m): admisibilidad(campo, w, m)
                   for w, m in candidatos(campo)}
           for campo, _ in CAMPOS}
    leg = {campo: {"C2_bits": ["%dx%d" % p for p in legales(campo, "C2_bits")],
                   "primo": ["%dx%d" % p for p in legales(campo, "primo")]}
           for campo, _ in CAMPOS}

    diag = {
        campo: {modo_legal: {acct: diagrama(campo, modo_legal, acct)
                             for acct in ACCOUNT}
                for modo_legal in ("C2_bits", "primo")}
        for campo, _ in CAMPOS
    }

    reglas = {}
    for nombre in REGLAS:
        reglas[nombre] = {
            "bls_64x4_region": {
                acct: region_64x4("bls12_381", "primo", acct, nombre)
                for acct in ACCOUNT
            },
            "bn_127x2_c2bits": {
                acct: bn_127x2_c2bits(nombre, acct) for acct in ACCOUNT
            },
            "bn_86x3_primo": {
                acct: bn_86x3_primo(nombre, acct) for acct in ACCOUNT
            },
            "convergencia_86x3_primo": {
                acct: convergencia_86x3_primo(nombre, acct)
                for acct in ACCOUNT
            },
            "acuerdo_aditiva_compartida": {
                campo: {
                    modo_legal: acuerdo_aditiva_compartida(campo, modo_legal,
                                                           nombre)
                    for modo_legal in ("C2_bits", "primo")
                }
                for campo, _ in CAMPOS
            },
        }

    principal = REGLA_DIAGRAMA
    rp = reglas[principal]
    predicciones = {
        "primos_bits_coinciden_bits_p": all(
            PRIMOS[campo].bit_length() == BITS[campo] for campo, _ in CAMPOS),
        "128x2_bls_motivo": adm["bls12_381"]["128x2"]["motivo"],
        "127x2_bls_motivo": adm["bls12_381"]["127x2"]["motivo"],
        "127x2_bn_motivo": adm["bn254"]["127x2"]["motivo"],
        "64x4_bls_legal_primo": adm["bls12_381"]["64x4"]["legal_primo"],
        "86x3_bls_legal_primo": adm["bls12_381"]["86x3"]["legal_primo"],
        "86x3_bn_legal_primo": adm["bn254"]["86x3"]["legal_primo"],
        "bls_64x4_region_exacta_aditiva":
            rp["bls_64x4_region"]["aditiva"]["region_exacta"],
        "bls_64x4_region_exacta_compartida":
            rp["bls_64x4_region"]["compartida"]["region_exacta"],
        "bls_64x4_region_exacta_reglas_pas_fullq_double": all(
            reglas[n]["bls_64x4_region"][acct]["region_exacta"]
            for n in ("pass", "full_q", "double") for acct in ACCOUNT),
        "bls_64x4_reaparece_fuera_rect_min": any(
            not reglas["min"]["bls_64x4_region"][acct]["64x4_fuera_rect"]
            for acct in ACCOUNT),
        "bls_64x4_ausente_m_scaled": all(
            not reglas["m_scaled"]["bls_64x4_region"][acct]["todo_rect_64x4"]
            and reglas["m_scaled"]["bls_64x4_region"][acct]["64x4_fuera_rect"]
            for acct in ACCOUNT),
        "bn_127x2_c2bits_gana_hasta_r89_aditiva":
            rp["bn_127x2_c2bits"]["aditiva"],
        "bn_86x3_primo_todo_aditiva": rp["bn_86x3_primo"]["aditiva"],
        "convergencia_86x3_primo_aditiva":
            rp["convergencia_86x3_primo"]["aditiva"],
        "acuerdo_aditiva_compartida_bls12_381_C2_bits":
            rp["acuerdo_aditiva_compartida"]["bls12_381"]["C2_bits"],
        "acuerdo_aditiva_compartida_bls12_381_primo":
            rp["acuerdo_aditiva_compartida"]["bls12_381"]["primo"],
        "acuerdo_aditiva_compartida_bn254_C2_bits":
            rp["acuerdo_aditiva_compartida"]["bn254"]["C2_bits"],
    }

    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_modelo": {
            "restricciones": {
                "C1": "w * m >= bits_p (cobertura)",
                "C2_bits": "2 * w <= bits_p (no desborde del cuadrado)",
                "C2_primo": ("S_max(w, m, k_mul=1, k_add=0) < p "
                             "(no envolvente modulo p nativo)"),
            },
            "S_max": "S_max = (m_qm + k_mul*m_v) L^2 + (k_add+1) L, L = 2^w-1",
            "contabilidad": {
                "aditiva": "ceil(N/k_mul_max) + N*floor(r/(r_crit+1))",
                "compartida": "max(ceil(N/k_mul_max), N*floor(r/(r_crit+1)))",
            },
            "sumas": "gratis en filas (cobrar_suma=False); r via pre-reduccion",
            "regla_canonica": principal,
            "N_grid": list(N_GRID),
            "R_grid": list(R_GRID),
            "b": B_REAL,
            "nota": ("C_red reutiliza las reglas de PORT_28. C2_primo usa el "
                     "primo escalar exacto; es una cota de no-envolvente, no "
                     "una medicion de halo2-lib."),
        },
        "parte_b_admisibilidad": adm,
        "parte_c_legales": leg,
        "parte_d_diagrama": diag,
        "parte_e_predicciones": predicciones,
        "parte_f_reglas": reglas,
        "parte_g_veredicto": (
            "La asimetria BN254/BLS12-381 no es de costo sino de paridad: "
            "con C1&C2_bits, BN254 (254, par) admite 127x2 (desborde exacto "
            "2w=bits_p) mientras BLS12-381 (255, impar) no admite ningun "
            "2-limbo (2w=255 imposible), forzando m>=3; 128x2 en BLS cae por "
            "C2_bits (256>255), no por el tope [64,128) del barrido.  Al "
            "anadir C2_primo, 127x2 tambien sale de BN254 (L^2>p, S_max>p) y "
            "ambas curvas convergen a 86x3 fuera del rectangulo "
            "{2<=N<=15}x{0<=r<=1}.  En BLS, 64x4 solo gana dentro de ese "
            "rectangulo cuando Reduce es caro de fila (pass/full_q/double), "
            "con contabilidad aditiva y compartida por igual (sin "
            "acoplamiento cruzado en el borde); con C_red barato y casi igual "
            "entre configs (min, C64=16 ~ C86=15) el ahorro de 1 fila/op "
            "reaparece en bandas de N grande (efecto sierra), y con "
            "amortizacion proporcional a limbos (m_scaled, C64=128 > "
            "C86=99) 64x4 no gana nunca."),
        "resumen": {
            "campos": len(CAMPOS),
            "candidatos": sum(len(candidatos(c)) for c, _ in CAMPOS),
            "legales_c2bits": {c: len(legales(c, "C2_bits")) for c, _ in CAMPOS},
            "legales_primo": {c: len(legales(c, "primo")) for c, _ in CAMPOS},
            "reglas": len(REGLAS),
            "todas_predicciones_ok": all(
                v for k, v in predicciones.items()
                if isinstance(v, bool)),
        },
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


def _grid(recibo, campo, modo_legal, modo_acct):
    g = recibo["parte_d_diagrama"][campo][modo_legal][modo_acct]
    print("  diagrama %s / %s / %s  (filas N, cols r=%s)"
          % (campo, modo_legal, modo_acct, list(R_GRID)))
    print("    %-8s" % "N\\r" + "".join("%7s" % r for r in R_GRID))
    for row in g["filas"]:
        print("    %-8d" % row["N"]
              + "".join("%7s" % (c or "-") for c in row["ganadores"]))


def _tabla(recibo):
    print("  admisibilidad por restricciones:")
    for campo, d in recibo["parte_b_admisibilidad"].items():
        for cfg, a in d.items():
            print("    %-9s %-6s C1=%-5s C2_bits=%-5s C2_primo=%-5s -> %s"
                  % (campo, cfg, a["C1_cobertura"], a["C2_bits"],
                     a["C2_primo"], a["motivo"]))
    print("  legales:")
    for campo, d in recibo["parte_c_legales"].items():
        print("    %-9s C2_bits=%s  primo=%s"
              % (campo, d["C2_bits"], d["primo"]))
    _grid(recibo, "bls12_381", "C2_bits", "aditiva")
    _grid(recibo, "bn254", "C2_bits", "aditiva")
    _grid(recibo, "bn254", "primo", "aditiva")
    p = recibo["parte_e_predicciones"]
    print("  predicciones:")
    for k in ("primos_bits_coinciden_bits_p",
              "128x2_bls_motivo",
              "127x2_bls_motivo",
              "127x2_bn_motivo",
              "bls_64x4_region_exacta_aditiva",
              "bls_64x4_region_exacta_reglas_pas_fullq_double",
              "bls_64x4_reaparece_fuera_rect_min",
              "bls_64x4_ausente_m_scaled",
              "bn_127x2_c2bits_gana_hasta_r89_aditiva",
              "bn_86x3_primo_todo_aditiva",
              "convergencia_86x3_primo_aditiva",
              "acuerdo_aditiva_compartida_bls12_381_C2_bits",
              "acuerdo_aditiva_compartida_bn254_C2_bits"):
        print("    %-46s %s" % (k, p[k]))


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
            print("RC 1: recibo paridad de campo invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: recibo paridad de campo valido (sha256 %s)"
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
