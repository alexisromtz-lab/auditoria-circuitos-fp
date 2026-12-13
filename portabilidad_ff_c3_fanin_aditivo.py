#!/usr/bin/env python3
"""H_ZK_PORT_29: fan-in aditivo r y pre-reduccion forzada en halo2-lib.

H_ZK_PORT_28 mide el costo de ``Reduce()`` sobre una carga de ``N``
multiplicaciones, pero trata ``r`` (sumas por multiplicacion) solo como
``k_add`` en ``k_mul_max``.  Aqui se modela el efecto geometrico que falta:
si un operando acumula ``r`` sumas sin reducir, su cota de limbo crece de
``L`` a ``(r+1)L`` y el termino cuadratico de la caja se amplifica por
``(r+1)^2``:

    S_max(f) = (m_qm + k_mul*m_v) f^2 L^2 + (k_add+1) f L,   f = r+1.

Con ``m_qm = m_v = m`` y ``k_mul = 1`` la caja base (f=1) reproduce
``cota_signo`` de H_ZK_PORT_23.  Se define

    r_crit = max r tal que bits_signo(cota_fanin(r+1)) <= range_bits,

es decir el mayor fan-in aditivo que no desborda el check estatico.  Al
pasar a ``r_crit + 1`` el operando ya no cabe y se fuerza una pre-reduccion
(``carry_mod``) por cada ``r_crit + 1`` sumas:

    pre(r) = floor(r / (r_crit + 1))   pre-reducciones por multiplicacion.

Las sumas siguen siendo gratis en filas (``cobrar_suma = False``): el unico
costo de ``r`` es la pre-reduccion forzada, cobrada con el mismo ``C_red``
de H_ZK_PORT_28.  El costo de la carga es

    Cost(N) = N * (filas_totales + pre(r) * C_red)
              + ceil(N / k_mul_max(r)) * C_red.

Con b=18: 64x4 (range_bits 71, caja 68) admite r_crit=1, y r=2 (f=3) da
72 > 71, forzando una pre-reduccion; 127x2 (143, 130) admite r_crit=89 y
86x3 (107, 90) admite r_crit=417, ambos sin pre-reduccion para r=5.  Al
reevaluar los perfiles ECC/pairing de PORT_28 bajo sumas gratis + penalidad
de fan-in, 64x4 cae en BLS12-381 desde r=2 y 86x3 queda como ganador unico;
en BN254 127x2 gana todos los perfiles.

No se afirma que halo2-lib cobre exactamente esta regla: es un escenario
transparente, como las cinco reglas de ``C_red`` de PORT_28.  Solo
biblioteca estandar, enteros exactos, sin float, sin red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_c3_costo_amortizado as ca
import portabilidad_ff_c3_perfiles_ecc as pe
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-29"
VERSION = "1.0.0"
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_FANIN_ADITIVO.json"

CAMPOS = ca.CAMPOS
CONFIGS = ca.CONFIGS
B_REAL = ca.B_REAL
REGLAS = pe.REGLAS
PERFILES = pe.PERFILES

RMAX_BARRIDO = 8
N_BARRIDO = 7

_RCACHE = {}


def cota_fanin(w, m_qm, m_v, k_add, k_mul, f):
    """Caja con signo bajo fan-in aditivo f = r+1 sobre ambos operandos."""
    if w < 1 or m_qm < 1 or m_v < 1 or k_add < 0 or k_mul < 0 or f < 1:
        raise ValueError("w,m_qm,m_v,f >= 1; k_add,k_mul >= 0")
    B = 1 << w
    L = B - 1
    s_max = ((m_qm + k_mul * m_v) * f * f * L * L) + (k_add + 1) * f * L
    k_max = s_max // (B - 1)
    rango = 2 * k_max + 1
    return {
        "w": w,
        "m_qm": m_qm,
        "m_v": m_v,
        "k_add": k_add,
        "k_mul": k_mul,
        "f": f,
        "B": B,
        "L": L,
        "S_max": s_max,
        "K_max": k_max,
        "rango": rango,
        "bits_magnitud": k_max.bit_length(),
        "bits_signo": rango.bit_length(),
    }


def r_crit(p):
    """Mayor r con cota_fanin(r+1) dentro de range_bits; cacheado."""
    clave = (p["campo"], p["w"], p["m"])
    if clave not in _RCACHE:
        rb = p["range_bits"]
        w = p["w"]
        m = p["m"]
        r = 0
        while cota_fanin(w, m, m, 0, 1, r + 2)["bits_signo"] <= rb:
            r += 1
        _RCACHE[clave] = r
    return _RCACHE[clave]


def primer_r_forzado(p):
    return r_crit(p) + 1


def pre_reducciones(r, rc):
    """Pre-reducciones forzadas por multiplicacion con fan-in r."""
    if r < 0 or rc < 0:
        raise ValueError("r, rc >= 0")
    return r // (rc + 1)


def coste_fanin(p, N, r, c_red):
    """Costo de N productos con sumas gratis y pre-reduccion forzada."""
    rc = r_crit(p)
    pre = pre_reducciones(r, rc)
    filas = p["filas_totales"] + pre * c_red
    k = ca.k_mul_max_r(p, r)
    if k < 1:
        return None
    red = (N + k - 1) // k
    return {
        "config": "%dx%d" % (p["w"], p["m"]),
        "filas_op": filas,
        "r_crit": rc,
        "pre_reducciones": pre,
        "k_mul_max": k,
        "reducciones": red,
        "C_red": c_red,
        "coste": N * filas + red * c_red,
    }


def comparar_fanin(campo, N, r, regla):
    bits_p = dict(CAMPOS)[campo]
    filas = []
    for w, m in CONFIGS[campo]:
        p = ca.config(campo, bits_p, w, m)
        c = coste_fanin(p, N, r, regla(p))
        if c is not None:
            filas.append(c)
    if not filas:
        return {"ganador": None, "ganadores": [], "costes": []}
    mejor = min(f["coste"] for f in filas)
    ganadores = sorted(f["config"] for f in filas if f["coste"] == mejor)
    return {"ganador": ganadores[0], "ganadores": ganadores,
            "costes": filas}


def perfiles(campo, regla):
    filas = []
    for perfil in PERFILES:
        res = comparar_fanin(campo, perfil["N"], perfil["r"], regla)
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


def barrido_r(campo, regla, rmax=RMAX_BARRIDO, N=N_BARRIDO):
    filas = []
    for r in range(rmax + 1):
        res = comparar_fanin(campo, N, r, regla)
        filas.append({
            "r": r,
            "N": N,
            "ganador": res["ganador"],
            "ganadores": res["ganadores"],
            "costes": res["costes"],
        })
    return filas


def umbrales(campo):
    bits_p = dict(CAMPOS)[campo]
    salida = {}
    for w, m in CONFIGS[campo]:
        p = ca.config(campo, bits_p, w, m)
        rc = r_crit(p)
        b0 = cota_fanin(w, m, m, 0, 1, 1)["bits_signo"]
        bf = cota_fanin(w, m, m, 0, 1, rc + 2)["bits_signo"]
        salida["%dx%d" % (w, m)] = {
            "w": w,
            "m": m,
            "b": B_REAL,
            "range_bits": p["range_bits"],
            "bits_signo_base": b0,
            "margen": p["range_bits"] - b0,
            "r_crit": rc,
            "primer_r_forzado": rc + 1,
            "bits_primer_forzado": bf,
            "desborda_en_primer_forzado": bf > p["range_bits"],
            "pre_red_r2": pre_reducciones(2, rc),
            "pre_red_r5": pre_reducciones(5, rc),
        }
    return salida


def construir_recibo():
    umb = {campo: umbrales(campo) for campo, _ in CAMPOS}
    perfiles_tabla = {
        campo: {nombre: perfiles(campo, regla) for nombre, regla in
                REGLAS.items()}
        for campo, _ in CAMPOS
    }
    barrido = {
        campo: {nombre: barrido_r(campo, regla) for nombre, regla in
                REGLAS.items()}
        for campo, _ in CAMPOS
    }

    predicciones = {}
    u_bls = umb["bls12_381"]
    u_bn = umb["bn254"]
    predicciones["rcrit_64x4"] = u_bls["64x4"]["r_crit"]
    predicciones["primer_r_64x4"] = u_bls["64x4"]["primer_r_forzado"]
    predicciones["bits_64x4_r2"] = u_bls["64x4"]["bits_primer_forzado"]
    predicciones["desborde_64x4_r2"] = \
        u_bls["64x4"]["desborda_en_primer_forzado"]
    predicciones["rcrit_127x2"] = u_bn["127x2"]["r_crit"]
    predicciones["rcrit_86x3"] = u_bls["86x3"]["r_crit"]
    predicciones["rcrit_85x3"] = u_bls["85x3"]["r_crit"]
    predicciones["pre_red_64x4_r2"] = u_bls["64x4"]["pre_red_r2"]
    predicciones["pre_red_86x3_r5"] = u_bls["86x3"]["pre_red_r5"]

    for nombre in REGLAS:
        seq_bls = [f["ganador"] for f in barrido["bls12_381"][nombre]]
        seq_bn = [f["ganador"] for f in barrido["bn254"][nombre]]
        predicciones["bls_64x4_solo_r01_%s" % nombre] = (
            seq_bls[0] == "64x4" and seq_bls[1] == "64x4"
            and all(g == "86x3" for g in seq_bls[2:]))
        predicciones["bls_86x3_desde_r2_%s" % nombre] = all(
            g == "86x3" for g in seq_bls[2:])
        predicciones["bn254_127x2_todo_%s" % nombre] = all(
            g == "127x2" for g in seq_bn)

    for campo, _ in CAMPOS:
        for nombre in REGLAS:
            ganadores = sorted({f["ganador"]
                                for f in perfiles_tabla[campo][nombre]})
            predicciones["perfiles_%s_%s" % (campo, nombre)] = ganadores

    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_modelo": {
            "cota_base": "S_max = (m_qm + k_mul*m_v) L^2 + (k_add+1) L",
            "cota_fanin": ("S_max(f) = (m_qm + k_mul*m_v) f^2 L^2 + "
                           "(k_add+1) f L, f = r+1"),
            "r_crit": ("max r tal que bits_signo(cota_fanin(r+1)) "
                       "<= range_bits"),
            "primer_r_forzado": "r_crit + 1 (desborda range_bits)",
            "pre_reducciones": "floor(r / (r_crit+1)) por multiplicacion",
            "coste": ("N*(filas_totales + pre*C_red) + "
                      "ceil(N/k_mul_max)*C_red"),
            "sumas": ("gratis en filas (cobrar_suma=False); el unico costo "
                      "de r es la pre-reduccion forzada"),
            "nota": ("Escenario, no medicion de halo2-lib. C_red reutiliza "
                     "las reglas de PORT_28 (min/pass/full_q/double/"
                     "m_scaled)."),
            "b": B_REAL,
            "barrido_r_max": RMAX_BARRIDO,
            "barrido_N": N_BARRIDO,
        },
        "parte_b_umbrales": umb,
        "parte_c_perfiles": perfiles_tabla,
        "parte_d_barrido_r": barrido,
        "parte_e_predicciones": predicciones,
        "parte_f_veredicto": (
            "El fan-in aditivo r entra por la caja: "
            "S_max(f)=(m_qm+k_mul*m_v) f^2 L^2+(k_add+1) f L, f=r+1. Con "
            "b=18, 64x4 (range_bits 71, caja 68) admite r_crit=1; r=2 (f=3) "
            "da 72>71 y fuerza una pre-reduccion. 127x2 (143, 130) admite "
            "r_crit=89 y 86x3 (107, 90) admite r_crit=417: ambos sin "
            "pre-reduccion para r=5. Con sumas gratis pero pre-reduccion "
            "forzada, en BLS12-381 64x4 solo gana en r=0,1 y 86x3 es ganador "
            "unico desde r=2 en todos los perfiles ECC/pairing; en BN254 "
            "127x2 gana todos los perfiles. No se afirma que halo2-lib cobre "
            "esta regla: se modela floor(r/(r_crit+1)) pre-reducciones por "
            "multiplicacion con el mismo C_red de PORT_28."),
        "resumen": {
            "campos": len(CAMPOS),
            "configs": sum(len(v) for v in CONFIGS.values()),
            "reglas": len(REGLAS),
            "perfiles": len(PERFILES),
            "rcrit": {campo: {k: v["r_crit"]
                              for k, v in umb[campo].items()}
                      for campo, _ in CAMPOS},
            "bls_86x3_unico_perfiles": all(
                sorted({f["ganador"]
                        for f in perfiles_tabla["bls12_381"][nombre]})
                == ["86x3"] for nombre in REGLAS),
            "bn254_127x2_unico_perfiles": all(
                sorted({f["ganador"]
                        for f in perfiles_tabla["bn254"][nombre]})
                == ["127x2"] for nombre in REGLAS),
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
    print("  r_crit por config (b=18):")
    for campo, d in recibo["parte_b_umbrales"].items():
        print("  %s" % campo)
        for cfg, u in d.items():
            print("    %-5s range_bits=%3d caja=%3d margen=%+d r_crit=%-4d "
                  "primer_r=%-4d bits=%d pre(r2)=%d pre(r5)=%d"
                  % (cfg, u["range_bits"], u["bits_signo_base"],
                     u["margen"], u["r_crit"], u["primer_r_forzado"],
                     u["bits_primer_forzado"], u["pre_red_r2"],
                     u["pre_red_r5"]))
    print("  perfiles (sumas gratis + pre-reduccion forzada):")
    for campo, d in recibo["parte_c_perfiles"].items():
        for nombre in REGLAS:
            txt = " ".join("%s:%s" % (f["perfil"], f["ganador"])
                           for f in d[nombre])
            print("    %-9s %-8s %s" % (campo, nombre, txt))
    print("  barrido r (N=%d, regla pass):" % recibo["parte_a_modelo"][
        "barrido_N"])
    for campo in ("bn254", "bls12_381"):
        seq = " ".join("r%d:%s" % (f["r"], f["ganador"])
                       for f in recibo["parte_d_barrido_r"][campo]["pass"])
        print("    %-9s %s" % (campo, seq))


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
            print("RC 1: recibo fan-in aditivo invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: recibo fan-in aditivo valido (sha256 %s)"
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
