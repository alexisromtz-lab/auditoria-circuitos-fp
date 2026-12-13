#!/usr/bin/env python3
"""H_ZK_PORT_28: costo completo de Reduce() y perfiles ECC / pairing.

H_ZK_PORT_27 uso el piso ``C_red_min = m * ceil(w/b)`` (rango de los limbos
reducidos).  Aqui se modela el costo completo de una reduccion modular
``V - Q*M = R`` con cinco reglas transparentes:

    min      = m * ceil(w/b)              (solo limbos de R)
    pass     = filas_totales              (R + carry)
    full_q   = filas_totales + filas_limb (R + carry + Q)
    double   = 2 * filas_totales          (producto Q*M + R + carry)
    m_scaled = m * filas_totales          (cota superior por limb)

No se afirma que una regla sea el costo medido de ``halo2-lib``: son
escenarios.  Lo que si es exacto es el costo de una carga de ``N``
multiplicaciones con ``k_mul_max`` productos por reduccion:

    Cost(N) = N * filas_op + ceil(N/k) * C_red.

``64x4`` reduce cada 15 productos, asi que su costo no es lineal: el
ganador en BLS12-381 puede oscilar.  Por eso no se reporta un unico
``N_crit``; se reporta el mapa exacto de fases para N=1..60 y, aparte, el
costo amortizado ``filas_op + C_red/k``.

Resultado central: con ``pass`` (64x4:32, 86x3:33) el primer cambio
64x4 -> 86x3 es N=16, no N=8-9.  Con ``min`` hay serrucho (64x4 vuelve en
17-30, 33-45, 49-60).  Con ``m_scaled`` 64x4 desaparece.  Para obtener un
cruce en 8-9 haria falta ``C64 - C86 = 8``; ninguna regla lo produce.
Amortizado, 86x3 gana en BLS en todas las reglas porque ``C64/15 > 1``.

Perfiles: se usan cargas explicitas ``(N, r)``; ``r`` es un escenario de
sumas por multiplicacion, no una derivacion de ``3M+4S``.  Con sumas
gratis, BN254 prefiere 127x2 y BLS prefiere 64x4 en cargas cortas; con
cada suma pagando limb y r>=4, 86x3 gana en ambas curvas.  La dominancia
de 86x3 es condicional, no universal.

Solo biblioteca estandar, enteros exactos, sin float, sin red.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

import portabilidad_ff_c3_costo_amortizado as ca
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-28"
VERSION = "1.0.0"
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_PERFILES_ECC.json"

CAMPOS = (("bn254", 254), ("bls12_381", 255))
CONFIGS = ca.CONFIGS
B_REAL = ca.B_REAL

REGLAS = {
    "min": lambda p: p["filas_limb"],
    "pass": lambda p: p["filas_totales"],
    "full_q": lambda p: p["filas_totales"] + p["filas_limb"],
    "double": lambda p: 2 * p["filas_totales"],
    "m_scaled": lambda p: p["m"] * p["filas_totales"],
}

PERFILES = (
    {
        "id": "duplicacion_jacobiana",
        "N": 7, "r": 5,
        "desc": "3M+4S: 7 multiplicaciones de campo; r=5 escenario",
    },
    {
        "id": "suma_mixta_jacobiana",
        "N": 11, "r": 4,
        "desc": "7M+4S: 11 multiplicaciones de campo; r=4 escenario",
    },
    {
        "id": "fp2_karatsuba",
        "N": 3, "r": 5,
        "desc": "Karatsuba 3M; r=5 escenario (no derivado de M/S)",
    },
    {
        "id": "escalar_256",
        "N": 3200, "r": 5,
        "desc": "256 duplicaciones x7 + 128 sumas x11 = 3200 M; r=5",
    },
)

N_FASES = 60


def config(campo, w, m):
    return ca.config(campo, dict(CAMPOS)[campo], w, m)


def comparar(campo, N, r, regla, cobrar_suma):
    return ca.comparar(campo, N, r, regla, cobrar_suma)


def mapa_fases(campo, regla, cobrar_suma, N_max=N_FASES):
    runs = []
    ultimo = None
    inicio = 1
    for N in range(1, N_max + 1):
        g = comparar(campo, N, 0, regla, cobrar_suma)["ganador"]
        if g != ultimo:
            if ultimo is not None:
                runs.append({"desde": inicio, "hasta": N - 1,
                             "ganador": ultimo})
            inicio = N
            ultimo = g
    runs.append({"desde": inicio, "hasta": N_max, "ganador": ultimo})

    primer_64_86 = None
    vuelve_64 = False
    for i, run in enumerate(runs):
        if i == 0:
            continue
        prev = runs[i - 1]["ganador"]
        if prev == "64x4" and run["ganador"] == "86x3" \
                and primer_64_86 is None:
            primer_64_86 = run["desde"]
        if primer_64_86 is not None and run["ganador"] == "64x4":
            vuelve_64 = True
    return {
        "runs": runs,
        "primer_cambio_64_86": primer_64_86,
        "vuelve_64": vuelve_64,
        "cambio_en_8_9": any(r["desde"] in (8, 9) for r in runs[1:]),
    }


def amortizado(campo, regla, cobrar_suma):
    filas = []
    for w, m in CONFIGS[campo]:
        p = config(campo, w, m)
        c_red = regla(p)
        filas.append({
            "config": "%dx%d" % (w, m),
            "filas_op": ca.filas_op(p, 0, cobrar_suma),
            "k_mul_max": ca.k_mul_max_r(p, 0),
            "C_red": c_red,
            "coste_amortizado": str(ca.coste_amortizado(
                p, 0, c_red, cobrar_suma)),
        })
    mejor = min(Fraction(f["coste_amortizado"]) for f in filas)
    ganadores = sorted(f["config"] for f in filas
                       if Fraction(f["coste_amortizado"]) == mejor)
    return {"ganador": ganadores[0], "ganadores": ganadores,
            "costes": filas}


def umbral_amortizado(campo, regla):
    """Umbral exacto de C_red del retador para ganar amortizado.

    BN254, 127x2 vs 86x3:
        32 + C127/16383 < 33 + C86/349524
        C127 < 16383 + 16383*C86/349524
    BLS, 64x4 vs 86x3:
        32 + C64/15 < 33 + C86/349524
        C64 < 15 + 15*C86/349524
    """
    p86 = config(campo, 86, 3)
    c86 = regla(p86)
    if campo == "bn254":
        retador, w, m, k = "127x2", 127, 2, 16383
    else:
        retador, w, m, k = "64x4", 64, 4, 15
    p = config(campo, w, m)
    c = regla(p)
    umbral = Fraction(k, 1) + Fraction(k * c86, 349524)
    return {
        "retador": retador,
        "C_retador": c,
        "C_86x3": c86,
        "umbral_C_retador": str(umbral),
        "retador_gana_amortizado": Fraction(c, 1) < umbral,
        "delta_para_cruce": str(Fraction(c, 1) - umbral),
    }


def perfiles(campo, regla, cobrar_suma):
    filas = []
    for perfil in PERFILES:
        res = comparar(campo, perfil["N"], perfil["r"], regla,
                       cobrar_suma)
        filas.append({
            "perfil": perfil["id"],
            "N": perfil["N"],
            "r": perfil["r"],
            "desc": perfil["desc"],
            "ganador": res["ganador"],
            "ganadores": res["ganadores"],
            "costes": res["costes"],
        })
    return filas


def construir_recibo():
    reglas = {}
    for campo, _ in CAMPOS:
        reglas[campo] = {}
        for nombre, regla in REGLAS.items():
            reglas[campo][nombre] = {
                "C_red": {
                    "%dx%d" % (w, m): regla(config(campo, w, m))
                    for w, m in CONFIGS[campo]
                },
                "mapa_fases_libre": mapa_fases(campo, regla, False),
                "mapa_fases_limb": mapa_fases(campo, regla, True),
                "amortizado_libre": amortizado(campo, regla, False),
                "amortizado_limb": amortizado(campo, regla, True),
                "umbral_amortizado": umbral_amortizado(campo, regla),
            }
    perfiles_tabla = {}
    for campo, _ in CAMPOS:
        perfiles_tabla[campo] = {}
        for nombre, regla in REGLAS.items():
            perfiles_tabla[campo][nombre] = {
                "libre": perfiles(campo, regla, False),
                "limb": perfiles(campo, regla, True),
            }
    predicciones = {}
    for campo, _ in CAMPOS:
        for nombre in REGLAS:
            mf = reglas[campo][nombre]
            predicciones["cruce_8_9_%s_%s" % (campo, nombre)] = \
                mf["mapa_fases_libre"]["cambio_en_8_9"] or \
                mf["mapa_fases_limb"]["cambio_en_8_9"]
            predicciones["cruce_16_%s_%s" % (campo, nombre)] = (
                mf["mapa_fases_libre"]["primer_cambio_64_86"] == 16
                or mf["mapa_fases_limb"]["primer_cambio_64_86"] == 16)
            predicciones["serrucho_%s_%s" % (campo, nombre)] = (
                mf["mapa_fases_libre"]["vuelve_64"]
                or mf["mapa_fases_limb"]["vuelve_64"])
            predicciones["amortizado_86_%s_%s" % (campo, nombre)] = \
                mf["amortizado_libre"]["ganador"] == "86x3"
    # Perfiles: dominancia condicional.
    for campo, _ in CAMPOS:
        for nombre in REGLAS:
            libres = perfiles_tabla[campo][nombre]["libre"]
            limb = perfiles_tabla[campo][nombre]["limb"]
            predicciones["perfiles_libre_%s_%s" % (campo, nombre)] = \
                sorted({f["ganador"] for f in libres})
            predicciones["perfiles_limb_%s_%s" % (campo, nombre)] = \
                sorted({f["ganador"] for f in limb})
    circom = ca._circom()
    predicciones["circom_desacople_total"] = \
        circom["ahorro_desacople_total"]
    predicciones["circom_desacople_132"] = 390
    predicciones["circom_hasta_caja_132"] = 580
    predicciones["margen_compartido_132"] = 116
    predicciones["margen_aislado_132"] = 38

    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_modelo": {
            "formula_finita": "N*filas_op + ceil(N/k)*C_red",
            "formula_amortizada": "filas_op + C_red/k",
            "reglas": {
                "min": "m*ceil(w/b)",
                "pass": "filas_totales (R+carry)",
                "full_q": "filas_totales + filas_limb (R+carry+Q)",
                "double": "2*filas_totales (Q*M+R+carry)",
                "m_scaled": "m*filas_totales (cota superior)",
            },
            "nota_reglas": ("Escenarios, no medicion de halo2-lib. "
                            "Ninguna regla produce C64-C86=8."),
            "perfiles_nota": ("(N,r) explicitos; r es escenario de sumas "
                              "por multiplicacion, no derivado de 3M+4S."),
            "N_fases": N_FASES,
        },
        "parte_b_reglas": reglas,
        "parte_c_perfiles": perfiles_tabla,
        "parte_d_circom": circom,
        "parte_e_predicciones": predicciones,
        "parte_f_veredicto": (
            "No hay N_crit=8-9. En BLS, con pass (64x4:32, 86x3:33) el "
            "primer cambio 64x4->86x3 es N=16; con min el ganador oscila "
            "(64x4 en 2-15, 86x3 en 16, 64x4 en 17-30, ...); con m_scaled "
            "64x4 desaparece. Para 8-9 haria falta C64-C86=8; ninguna "
            "regla lo produce. Amortizado, 86x3 gana en BLS en todas las "
            "reglas porque C64/15 > 1. En BN254, 127x2 gana con sumas "
            "gratis; 86x3 gana si cada suma paga limb y r>=4. Los perfiles "
            "ECC confirman dominancia condicional, no universal. Circom: "
            "390 por el 132 (no 580), 414 total, margen +38 aislado frente "
            "a +116 compartido; 580 exige margen 0/1."),
        "resumen": {
            "campos": len(CAMPOS),
            "reglas": len(REGLAS),
            "perfiles": len(PERFILES),
            "cruce_8_9_verdadero": sum(
                1 for k, v in predicciones.items()
                if k.startswith("cruce_8_9_") and v),
            "cruce_16_verdadero": sum(
                1 for k, v in predicciones.items()
                if k.startswith("cruce_16_") and v),
            "circom_total": circom["ahorro_desacople_total"],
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
    print("  reglas de C_red:")
    for campo, d in recibo["parte_b_reglas"].items():
        print("  %s" % campo)
        for nombre, r in d.items():
            print("    %-8s %s" % (nombre, r["C_red"]))
    print("  fases BLS (libre):")
    for nombre, r in recibo["parte_b_reglas"]["bls12_381"].items():
        runs = " ".join("%d-%d:%s" % (x["desde"], x["hasta"],
                                      x["ganador"])
                        for x in r["mapa_fases_libre"]["runs"])
        print("    %-8s %s" % (nombre, runs))
    print("  perfiles (pass, libre/limb):")
    for campo, d in recibo["parte_c_perfiles"].items():
        for etiqueta in ("libre", "limb"):
            txt = " ".join("%s:%s" % (f["perfil"], f["ganador"])
                           for f in d["pass"][etiqueta])
            print("    %-9s %-5s %s" % (campo, etiqueta, txt))
    c = recibo["parte_d_circom"]
    print("  circom: total=%d quad=%d hasta_caja=%d margen %d->%d"
          % (c["ahorro_desacople_total"],
             c["cuadratico_132"]["ahorro_desacople"],
             c["cuadratico_132"]["ahorro_hasta_caja"],
             c["cuadratico_132"]["margen_compartido"],
             c["cuadratico_132"]["margen_aislado"]))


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
            print("RC 1: recibo perfiles ECC invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: recibo perfiles ECC valido (sha256 %s)"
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
