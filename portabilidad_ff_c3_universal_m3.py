#!/usr/bin/env python3
"""H_ZK_PORT_31: universalidad de m >= 3 y sintesis multi-curva (254-256 bits).

PORT_30 mostro que la paridad de ``bits_p`` gobierna la cota debil
``C2_bits`` (``2w <= bits_p``): BN254 (254, par) admite ``127x2`` y
BLS12-381 (255, impar) no admite ningun 2-limbo.  Aqui se prueba que la
condicion fisica de no-envolvente ``C2_primo`` (``S_max < p``) vuelve
**vacio el regimen m = 2 para todo primo p >= 8**, sin excepcion de paridad.

Teorema (exclusion de m = 2 bajo C1 & C2_primo).  Sea ``p >= 8`` primo y
``bits_p = bit_length(p)``.  C1 (``w*m >= bits_p`` con m = 2) obliga a
``2w >= bits_p``, luego ``w >= 2`` y ``p < 2^{bits_p} <= 2^{2w}``.  El
coeficiente central de la convolucion de dos operandos de 2 limbos es
``a0*b1 + a1*b0`` con ``a_i, b_i <= L = 2^w - 1``, de modo que

    S_max >= 2 L^2 = 2 (2^w - 1)^2 = 2^{2w+1} - 2^{w+2} + 2.

Para ``w >= 2``, ``2 L^2 >= 2^{2w} > p``; por tanto ``S_max > p`` y
``C2_primo`` falla.  La paridad de ``bits_p`` solo decide si existe el
2-limbo en la cota *debil* ``C2_bits`` (par: w = bits_p/2; impar: ninguno),
pero no rescata a m = 2 frente a ``C2_primo``.

Sobre las cinco curvas estandar ``BN254(254)``, ``BLS12-381(255)``,
``Ed25519(255)``, ``secp256k1(256)``, ``P-256(256)`` se evalua la frontera
de Pareto ``(filas_totales, k_ops_crit, margen_signo)`` con
``b = 18`` bajo ``C1 & C2_primo`` y el diagrama de fases ``(N, r)``:

    aditiva:    ceil(N/k_mul_max) + N*floor(r/(r_crit+1))
    compartida: max(ceil(N/k_mul_max), N*floor(r/(r_crit+1)))

Se verifica que ``86x3`` esta en la frontera de las cinco curvas, que
``85x3`` desaparece en las de 256 bits (C1: 3*85 = 255 < 256), que ``64x4``
solo gana en ``{2 <= N <= 15} x {0 <= r <= 1}`` y que ``86x3`` es el ganador
unico fuera de ese rectangulo en las cinco curvas.

Solo biblioteca estandar, enteros exactos, sin float, sin red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_c3_costo_amortizado as ca
import portabilidad_ff_c3_fanin_aditivo as fa
import portabilidad_ff_c3_pareto_limbs as pl
import portabilidad_ff_c3_perfiles_ecc as pe
import portabilidad_ff_c3_signo_lookup as sl
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-31"
VERSION = "1.0.0"
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_UNIVERSAL_M3.json"

B_REAL = ca.B_REAL
REGLAS = pe.REGLAS

CURVAS = (
    ("bn254", 254,
     21888242871839275222246405745257275088548364400416034343698204186575808495617),
    ("bls12_381", 255,
     52435875175126190479447740508185965837690552500527637822603658699938581184513),
    ("ed25519", 255,
     57896044618658097711785492504343953926634992332820282019728792003956564819949),
    ("secp256k1", 256,
     115792089237316195423570985008687907853269984665640564039457584007908834671663),
    ("p256", 256,
     115792089210356248762697446949407573530086143415290314195533631308867097853951),
)

W_MIN, W_MAX = 64, 128
M_MIN, M_MAX = 2, 6
N_GRID = (2, 4, 8, 15, 16, 32, 256)
R_GRID = (0, 1, 2, 5, 89, 90, 417, 418)
ACCOUNT = ("aditiva", "compartida")
REGLA_DIAGRAMA = "pass"

_PCACHE = {}


def _p(campo, bits_p, w, m):
    clave = (campo, w, m)
    if clave not in _PCACHE:
        _PCACHE[clave] = pl.punto(campo, bits_p, w, m, B_REAL)
    return _PCACHE[clave]


def c2_bits_admite(bits_p):
    """Configuraciones m = 2 legales bajo C1 & C2_bits (solo paridad)."""
    if bits_p % 2 == 0:
        return "%.0fx2" % (bits_p // 2)
    return None


def teorema_m2(bits_p, p):
    """Exclusion exacta de m = 2 bajo C1 & C2_primo."""
    w0 = (bits_p + 1) // 2
    fallos = []
    for w in range(w0, W_MAX + 1):
        L = (1 << w) - 1
        central = 2 * L * L
        s_max = sl.cota_signo(w, 2, 2, 0, 1)["S_max"]
        if not (central > p and s_max > p):
            fallos.append(w)
    L0 = (1 << w0) - 1
    return {
        "bits_p": bits_p,
        "paridad": "par" if bits_p % 2 == 0 else "impar",
        "p": p,
        "p_bits": p.bit_length(),
        "w_min_C1": w0,
        "central_min": 2 * L0 * L0,
        "S_max_min": sl.cota_signo(w0, 2, 2, 0, 1)["S_max"],
        "central_min_gt_p": 2 * L0 * L0 > p,
        "S_max_min_gt_p": sl.cota_signo(w0, 2, 2, 0, 1)["S_max"] > p,
        "m2_imposible": not fallos,
        "w_fallos": fallos,
        "c2_bits_admite": c2_bits_admite(bits_p),
    }


def barrido(campo, bits_p, p):
    """Candidatos bajo C1 & C2_primo, con factibilidad del check."""
    candidatos = []
    for m in range(M_MIN, M_MAX + 1):
        for w in range(W_MIN, W_MAX + 1):
            if w * m < bits_p:
                continue
            if sl.cota_signo(w, m, m, 0, 1)["S_max"] >= p:
                continue
            pt = _p(campo, bits_p, w, m)
            if pt["factible"]:
                candidatos.append(pt)
    return candidatos


def frontera_curva(campo, bits_p, p):
    return pl.frontera(barrido(campo, bits_p, p))


def _resumen_pt(pt):
    claves = ("campo", "w", "m", "b", "range_bits", "bits_signo",
              "margen_signo", "k_mul_max", "k_ops_crit", "filas_totales")
    return {k: pt[k] for k in claves}


def _coste(pt, N, r, c_red, modo):
    rc = fa.r_crit(pt)
    pre = fa.pre_reducciones(r, rc)
    k = ca.k_mul_max_r(pt, r)
    if k < 1:
        return None
    red_cadena = (N + k - 1) // k
    red_fanin = N * pre
    if modo == "aditiva":
        red = red_cadena + red_fanin
    else:
        red = max(red_cadena, red_fanin)
    return {"config": "%dx%d" % (pt["w"], pt["m"]),
            "coste": N * pt["filas_totales"] + red * c_red}


def ganador(frontera, N, r, nombre_regla, modo):
    regla = REGLAS[nombre_regla]
    cs = []
    for pt in frontera:
        c = _coste(pt, N, r, regla(pt), modo)
        if c is not None:
            cs.append(c)
    if not cs:
        return None
    mejor = min(c["coste"] for c in cs)
    return sorted(c["config"] for c in cs if c["coste"] == mejor)[0]


def diagrama(frontera, modo_acct, nombre_regla=REGLA_DIAGRAMA):
    filas = []
    for N in N_GRID:
        filas.append({
            "N": N,
            "ganadores": [ganador(frontera, N, r, nombre_regla, modo_acct)
                          for r in R_GRID],
        })
    return {"pares": sorted({"%dx%d" % (pt["w"], pt["m"])
                             for pt in frontera},
                            key=lambda s: (int(s.split("x")[0]),
                                           int(s.split("x")[1]))),
            "filas": filas}


def region_64x4(frontera, modo_acct, nombre_regla):
    dentro = True
    fuera = True
    for N in range(2, 41):
        for r in range(0, 4):
            g = ganador(frontera, N, r, nombre_regla, modo_acct)
            en_rect = (2 <= N <= 15 and 0 <= r <= 1)
            if en_rect and g != "64x4":
                dentro = False
            if not en_rect and g == "64x4":
                fuera = False
    return {"todo_rect_64x4": dentro, "64x4_fuera_rect": fuera,
            "region_exacta": dentro and fuera}


def unico_86x3_fuera_rect(frontera, modo_acct, nombre_regla):
    for N in N_GRID:
        for r in R_GRID:
            if N > 15 or r > 1:
                if ganador(frontera, N, r, nombre_regla, modo_acct) != "86x3":
                    return False
    return True


def construir_recibo():
    curvas = {}
    for campo, bits_p, p in CURVAS:
        curvas[campo] = {
            "bits_p": bits_p,
            "p_bits": p.bit_length(),
            "teorema_m2": teorema_m2(bits_p, p),
        }

    fronteras = {}
    diagramas = {}
    reglas_tabla = {}
    for campo, bits_p, p in CURVAS:
        fr = frontera_curva(campo, bits_p, p)
        fronteras[campo] = [_resumen_pt(pt) for pt in fr]
        diagramas[campo] = {acct: diagrama(fr, acct) for acct in ACCOUNT}
        reglas_tabla[campo] = {
            nombre: {
                "64x4_region": {acct: region_64x4(fr, acct, nombre)
                                for acct in ACCOUNT},
                "86x3_unico_fuera_rect": {
                    acct: unico_86x3_fuera_rect(fr, acct, nombre)
                    for acct in ACCOUNT},
            }
            for nombre in REGLAS
        }

    principal = REGLA_DIAGRAMA
    predicciones = {
        "bits_coinciden_5": all(c["p_bits"] == c["bits_p"]
                                for c in curvas.values()),
        "m2_vacio_en_5_curvas": all(
            c["teorema_m2"]["m2_imposible"] for c in curvas.values()),
        "m2_vacio_bits_par_e_impar": (
            any(c["teorema_m2"]["paridad"] == "par"
                for c in curvas.values())
            and any(c["teorema_m2"]["paridad"] == "impar"
                    for c in curvas.values())
            and all(c["teorema_m2"]["m2_imposible"]
                    for c in curvas.values())),
        "c2_bits_admite_2limbos": {campo: curvas[campo]["teorema_m2"]
                                   ["c2_bits_admite"]
                                   for campo, _, _ in CURVAS},
        "86x3_en_frontera_5": all(
            any(pt["w"] == 86 and pt["m"] == 3 for pt in fronteras[campo])
            for campo, _, _ in CURVAS),
        "85x3_excluido_en_256": all(
            not any(pt["w"] == 85 and pt["m"] == 3
                    for pt in fronteras[campo])
            for campo, bits_p, _ in CURVAS if bits_p == 256),
        "86x3_unico_fuera_rect_5_pas": all(
            reglas_tabla[campo][principal]["86x3_unico_fuera_rect"]["aditiva"]
            for campo, _, _ in CURVAS),
        "86x3_unico_fuera_rect_5_todas_reglas": all(
            reglas_tabla[campo][n]["86x3_unico_fuera_rect"][acct]
            for campo, _, _ in CURVAS for n in REGLAS for acct in ACCOUNT),
        "64x4_region_exacta_pas_5": all(
            reglas_tabla[campo][principal]["64x4_region"]["aditiva"]
            ["region_exacta"]
            for campo, _, _ in CURVAS),
        "fronteras": {campo: ["%dx%d" % (pt["w"], pt["m"])
                              for pt in fronteras[campo]]
                      for campo, _, _ in CURVAS},
    }

    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_modelo": {
            "curvas": [{"campo": c, "bits_p": b, "p": p}
                       for c, b, p in CURVAS],
            "restricciones": {
                "C1": "w * m >= bits_p (cobertura)",
                "C2_bits": "2 * w <= bits_p (paridad, cota debil)",
                "C2_primo": ("S_max(w, m, k_mul=1, k_add=0) < p "
                             "(no envolvente modulo p nativo)"),
            },
            "teorema_m2": ("C1 con m=2 => 2w>=bits_p => p<2^{2w}; "
                           "S_max>=2L^2>=2^{2w}>p para w>=2 => C2_primo "
                           "falla. Vacio sin excepcion de paridad."),
            "S_max": "S_max = (m_qm + k_mul*m_v) L^2 + (k_add+1) L, L=2^w-1",
            "contabilidad": {
                "aditiva": "ceil(N/k_mul_max) + N*floor(r/(r_crit+1))",
                "compartida": "max(ceil(N/k_mul_max), N*floor(r/(r_crit+1)))",
            },
            "frontera": "Pareto (filas_totales min, k_ops_crit max, margen max)",
            "barrido": {"w": [W_MIN, W_MAX], "m": [M_MIN, M_MAX],
                        "b": B_REAL},
            "regla_canonica": principal,
            "N_grid": list(N_GRID),
            "R_grid": list(R_GRID),
        },
        "parte_b_teorema_m2": curvas,
        "parte_c_fronteras": fronteras,
        "parte_d_diagramas": diagramas,
        "parte_e_reglas": reglas_tabla,
        "parte_f_predicciones": predicciones,
        "parte_g_veredicto": (
            "Bajo C1 & C2_primo, m=2 es vacio para todo primo p>=8: C1 "
            "fuerza 2w>=bits_p, luego p<2^{2w}, mientras S_max>=2L^2>=2^{2w} "
            "para w>=2. La paridad de bits_p solo gobierna C2_bits (BN254 y "
            "las de 256 bits admiten 127x2/128x2; BLS12-381 y Ed25519, "
            "impares, ninguno), pero C2_primo excluye a todas. En las cinco "
            "curvas 86x3 esta en la frontera, 85x3 desaparece en las de 256 "
            "bits (3*85=255<256), 64x4 solo gana en "
            "{2<=N<=15}x{0<=r<=1} y 86x3 es el ganador unico fuera de ese "
            "rectangulo, con contabilidad aditiva y compartida por igual."),
        "resumen": {
            "curvas": len(CURVAS),
            "m2_imposible_5": all(c["teorema_m2"]["m2_imposible"]
                                  for c in curvas.values()),
            "frontera_tamanos": {campo: len(fronteras[campo])
                                 for campo, _, _ in CURVAS},
            "todas_predicciones_ok": all(
                v for v in predicciones.values() if isinstance(v, bool)),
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


def _tabla(recibo):
    print("  teorema m=2 (C1 & C2_primo) y admision bajo C2_bits:")
    for campo, d in recibo["parte_b_teorema_m2"].items():
        t = d["teorema_m2"]
        print("    %-10s bits=%3d %-5s C2_bits_admite=%-5s "
              "central>p=%s S_max>p=%s m2_vacio=%s"
              % (campo, d["bits_p"], t["paridad"],
                 str(t["c2_bits_admite"]), t["central_min_gt_p"],
                 t["S_max_min_gt_p"], t["m2_imposible"]))
    print("  fronteras de Pareto (b=18, C1 & C2_primo):")
    for campo, pts in recibo["parte_c_fronteras"].items():
        txt = " ".join("%dx%d(filas=%d,k=%d,margen=%+d)"
                       % (p["w"], p["m"], p["filas_totales"],
                          p["k_ops_crit"], p["margen_signo"])
                       for p in pts)
        print("    %-10s %s" % (campo, txt))
    print("  diagrama (N filas, r cols=%s), regla pass, aditiva:"
          % list(R_GRID))
    for campo in ("bn254", "secp256k1"):
        g = recibo["parte_d_diagramas"][campo]["aditiva"]
        print("    %s" % campo)
        print("      %-8s" % "N\\r" + "".join("%7s" % r for r in R_GRID))
        for row in g["filas"]:
            print("      %-8d" % row["N"]
                  + "".join("%7s" % (c or "-") for c in row["ganadores"]))
    p = recibo["parte_f_predicciones"]
    print("  predicciones:")
    for k in ("bits_coinciden_5", "m2_vacio_en_5_curvas",
              "m2_vacio_bits_par_e_impar", "86x3_en_frontera_5",
              "85x3_excluido_en_256", "86x3_unico_fuera_rect_5_pas",
              "86x3_unico_fuera_rect_5_todas_reglas",
              "64x4_region_exacta_pas_5"):
        print("    %-46s %s" % (k, p[k]))
    for campo, f in p["fronteras"].items():
        print("    %-46s %s" % ("frontera_" + campo, f))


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
            print("RC 1: recibo universal m>=3 invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: recibo universal m>=3 valido (sha256 %s)"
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
