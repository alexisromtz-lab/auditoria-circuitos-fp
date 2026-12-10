#!/usr/bin/env python3
"""H_ZK_PORT_6: reduccion modular foreign-field y anchura segura.

Ley 1
-----
Para A*B = Q*M + R con limbs de w bits, el coeficiente de grado k de

    A*B - Q*M - R

es D_k = P_k - QM_k - R_k con

    0 <= P_k, QM_k <= m (2^w - 1)^2,   0 <= R_k <= 2^w - 1.

El intervalo exacto es

    D_k in [-m L^2 - L, m L^2],   L = 2^w - 1,

cuya anchura es

    E_ff(m,w) = 2 m L^2 + L.

La condicion E_ff(m,w) < p garantiza que la residencia modulo p determina
D_k sin ambiguedad. El ancho foreign-field es

    w_ff(p,B) = max{w : E_ff(ceil(B/w), w) < p}.

Ley 2
-----
El acarreo K_k de D_k = K_k 2^w - K_(k-1) puede ser negativo. Sobre la
relajacion de intervalo, los extremos enteros exactos se obtienen iterando

    K_max = ceil((D_max + K_max)/2^w),
    K_min = floor((D_min + K_min)/2^w)

durante 2m-1 pasos, con D_max = m L^2 y D_min = -(m L^2 + L).
El desplazamiento O = -K_min deja K_k + O in [0, K_max - K_min] sin
plegado modular cuando K_max - K_min < p.

Testigo global
--------------
En w = w_safe la anchura E_ff supera p, pero el testigo

    A = 0, B = 0, M = BN254, R = p, Q = 0 o Q = p

ya pliega globalmente: la suma de campo es 0, las sumas enteras son -p y
-p(M+1), y el enunciado A*B = R (mod M) es falso. El mismo testigo
sobrevive en w = w_ff: E_ff < p no bloquea el pliegue global. Para
bloquearlo hace falta k_int = 1 o forzar el carry final cero / la
relacion exacta con Q = floor(A*B/M).

Solo int, cero float, sin reloj ni red.
"""

import argparse
import json
import os
import sys

from portabilidad_acarreo import w_safe as w_safe_mult
from portabilidad_multilimb import sha256_canonico

RAIZ = os.path.dirname(os.path.abspath(__file__))
RUTA_RECIBO = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_FOREIGN_FIELD.json")

M31 = (1 << 31) - 1
BABYBEAR = (1 << 31) - (1 << 27) + 1
GOLDILOCKS = (1 << 64) - (1 << 32) + 1
BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BLS12_381 = 52435875175126190479447740508185965837690552500527637822603658699938581184513

CUERPOS = (
    ("M31", M31),
    ("BabyBear", BABYBEAR),
    ("Goldilocks", GOLDILOCKS),
    ("BN254", BN254),
    ("BLS12-381", BLS12_381),
)

B_OBJETIVO = 256
M_EXTERNO = BN254

CASOS_W_SAFE = (
    ("Goldilocks", GOLDILOCKS, 30, 9),
    ("BabyBear", BABYBEAR, 13, 20),
)

CASOS_W_FF = (
    ("Goldilocks", GOLDILOCKS, 29, 9),
    ("BabyBear", BABYBEAR, 12, 22),
    ("M31", M31, 12, 22),
)


def _entero(valor):
    if isinstance(valor, bool) or not isinstance(valor, int):
        raise TypeError("se requiere int exacto")
    return valor


def E_ff(m, w):
    """Anchura exacta del intervalo de un coeficiente foreign-field."""
    m = _entero(m)
    w = _entero(w)
    if m < 1 or w < 2:
        raise ValueError("m >= 1 y w >= 2")
    L = (1 << w) - 1
    return 2 * m * L * L + L


def w_ff(p, B=B_OBJETIVO):
    """Maximo w con E_ff(ceil(B/w), w) < p."""
    p = _entero(p)
    B = _entero(B)
    if p <= 2 or B < 1:
        raise ValueError("p > 2 y B >= 1")
    mejor = None
    for w in range(2, B + 1):
        m = (B + w - 1) // w
        anchura = E_ff(m, w)
        if anchura < p:
            mejor = (w, m, anchura)
    if mejor is None:
        return {
            "B": B,
            "seguro": False,
            "w_ff": None,
            "razon": "ningun w en [2,B] cumple E_ff < p",
        }
    w_opt, m_opt, anchura_opt = mejor
    candidatos = []
    for w in sorted({w_opt - 2, w_opt - 1, w_opt, w_opt + 1, w_opt + 2}):
        if 2 <= w <= B:
            m = (B + w - 1) // w
            anchura = E_ff(m, w)
            candidatos.append({
                "w": w,
                "m": m,
                "E_ff": anchura,
                "E_menor_p": anchura < p,
                "Delta_ff": p - 1 - anchura,
            })
    return {
        "B": B,
        "seguro": anchura_opt < p and (p - 1 - anchura_opt) >= 0,
        "w_ff": w_opt,
        "m_ff": m_opt,
        "E_ff": anchura_opt,
        "Delta_ff": p - 1 - anchura_opt,
        "cobertura_bits": w_opt * m_opt,
        "cobertura_suficiente": w_opt * m_opt >= B,
        "candidatos": candidatos,
    }


def cotas_acarreo(p, m, w):
    """Extremos enteros exactos del acarreo sobre la relajacion de intervalo."""
    p = _entero(p)
    m = _entero(m)
    w = _entero(w)
    if m < 1 or w < 2:
        raise ValueError("m >= 1 y w >= 2")
    L = (1 << w) - 1
    d_max = m * L * L
    d_min = -(m * L * L + L)
    base = 1 << w
    pasos = 2 * m - 1
    k_max = 0
    for _ in range(pasos):
        k_max = -((-(d_max + k_max)) // base)
    k_min = 0
    for _ in range(pasos):
        k_min = (d_min + k_min) // base
    rango = k_max - k_min
    return {
        "m": m,
        "w": w,
        "D_max": d_max,
        "D_min": d_min,
        "E_ff": d_max - d_min,
        "K_min": k_min,
        "K_max": k_max,
        "K_min_mas_K_max": k_min + k_max,
        "K_min_abs": -k_min,
        "rango": rango,
        "offset": -k_min,
        "rango_menor_p": rango < p,
        "holgura": p - 1 - rango,
    }


def _digitos(x, w, m):
    return [(x >> (j * w)) & ((1 << w) - 1) for j in range(m)]


def _coeficientes_ff(a, b, q, m_limbs, r, w, m):
    n = 2 * m - 1
    ab = [0] * n
    qm = [0] * n
    for i in range(m):
        for j in range(m):
            ab[i + j] += a[i] * b[j]
            qm[i + j] += q[i] * m_limbs[j]
    r_limbs = _digitos(r, w, m) + [0] * (m - 1)
    d = [ab[k] - qm[k] - r_limbs[k] for k in range(n)]
    return d, ab, qm, r_limbs


def _carry(d, w):
    base = 1 << w
    mascara = base - 1
    carry = 0
    outs = []
    carries = []
    for coeficiente in d:
        total = coeficiente + carry
        outs.append(total & mascara)
        carry = total >> w
        carries.append(carry)
    outs.append(carry)
    return outs, carries


def testigo_global(p, w, m, modo_q, m_externo=M_EXTERNO):
    """Testigo A=0, B=0, R=p con Q=0 o Q=p."""
    p = _entero(p)
    w = _entero(w)
    m = _entero(m)
    m_externo = _entero(m_externo)
    if modo_q not in ("cero", "p"):
        raise ValueError("modo_q debe ser 'cero' o 'p'")
    a = [0] * m
    b = [0] * m
    m_limbs = _digitos(m_externo, w, m)
    r = p
    r_limbs = _digitos(r, w, m)
    q = [0] * m if modo_q == "cero" else _digitos(p, w, m)
    d, ab, qm, r_digits = _coeficientes_ff(a, b, q, m_limbs, r, w, m)
    suma_entera = sum(d[k] << (k * w) for k in range(2 * m - 1))
    suma_campo = suma_entera % p
    outs, carries = _carry(d, w)
    cotas = cotas_acarreo(p, m, w)
    d_abs_max = max(abs(x) for x in d)
    raw_max = m * ((1 << w) - 1) ** 2
    anchura = E_ff(m, w)
    limbs_ok = all(0 <= x < (1 << w) for x in a + b + q + r_limbs)
    m_limbs_ok = all(0 <= x < (1 << w) for x in m_limbs)
    outs_limbs_ok = all(0 <= x < (1 << w) for x in outs[:-1])
    reconstruye = (sum(outs[k] << (k * w)
                       for k in range(len(outs))) == suma_entera)
    carries_dentro = (cotas["K_min"] <= min(carries)
                      and max(carries) <= cotas["K_max"])
    statement_false = (0 - r) % m_externo != 0
    fallos = []
    if suma_campo != 0:
        fallos.append("la suma de campo no es cero")
    if suma_entera == 0:
        fallos.append("la suma entera es cero")
    if not statement_false:
        fallos.append("el enunciado no es falso")
    if not limbs_ok:
        fallos.append("limbs de A,B,Q,R fuera de rango")
    if not m_limbs_ok:
        fallos.append("limbs de M fuera de rango")
    if not outs_limbs_ok:
        fallos.append("outputs fuera de rango")
    if not reconstruye:
        fallos.append("los outputs no reconstruyen la suma entera")
    if not carries_dentro:
        fallos.append("acarreos fuera de las cotas")
    return {
        "modo_q": modo_q,
        "p": p,
        "p_hex": hex(p),
        "w": w,
        "m": m,
        "m_externo": m_externo,
        "m_externo_hex": hex(m_externo),
        "A": a,
        "B": b,
        "Q": q,
        "M_limbs": m_limbs,
        "R": r,
        "R_limbs": r_limbs,
        "D": d,
        "AB": ab,
        "QM": qm,
        "R_digits": r_digits,
        "suma_entera": suma_entera,
        "suma_campo": suma_campo,
        "outs": outs,
        "carries": carries,
        "carry_final": outs[-1],
        "K_min": cotas["K_min"],
        "K_max": cotas["K_max"],
        "rango": cotas["rango"],
        "offset": cotas["offset"],
        "carries_dentro": carries_dentro,
        "D_abs_max": d_abs_max,
        "D_abs_menor_p": d_abs_max < p,
        "raw_max": raw_max,
        "raw_menor_p": raw_max < p,
        "E_ff": anchura,
        "E_ff_menor_p": anchura < p,
        "limbs_ok": limbs_ok,
        "M_limbs_ok": m_limbs_ok,
        "outs_limbs_ok": outs_limbs_ok,
        "reconstruye": reconstruye,
        "statement_false": statement_false,
        "k_int": 0,
        "restricciones": {
            "booleanas_limbs": 4 * m * w,
            "descomposicion_limbs": 4 * m,
            "ecuaciones_coeficientes": 2 * m - 1,
            "ecuacion_reduccion": 1,
            "total": 4 * m * w + 6 * m,
            "k_int": 0,
            "M_publico": True,
        },
        "verificacion": {
            "valida": not fallos,
            "fallos": fallos,
        },
    }


def _resumen_testigo(t):
    claves = ("modo_q", "p", "w", "m", "m_externo", "Q", "suma_entera",
              "suma_campo", "carry_final", "K_min", "K_max", "rango",
              "offset", "carries_dentro", "D_abs_max", "D_abs_menor_p",
              "raw_max", "raw_menor_p", "E_ff", "E_ff_menor_p",
              "limbs_ok", "M_limbs_ok", "outs_limbs_ok", "reconstruye",
              "statement_false", "k_int", "restricciones", "verificacion")
    return {clave: t[clave] for clave in claves if clave in t}


def _comparacion(t0, tp):
    return {
        "mismo_publico": (t0["A"] == tp["A"] and t0["B"] == tp["B"]
                          and t0["M_limbs"] == tp["M_limbs"]
                          and t0["R"] == tp["R"]),
        "Q_distinto": t0["Q"] != tp["Q"],
        "suma_campo_ambas_cero": (t0["suma_campo"] == 0
                                  and tp["suma_campo"] == 0),
        "suma_entera_distinta": t0["suma_entera"] != tp["suma_entera"],
        "carries_distintos": t0["carries"] != tp["carries"],
        "statement_false": (t0["statement_false"]
                            and tp["statement_false"]),
        "k_int": 0,
    }


def _caso_w_safe(nombre, p, w, m):
    t0 = testigo_global(p, w, m, "cero")
    tp = testigo_global(p, w, m, "p")
    return {
        "cuerpo": nombre,
        "p": p,
        "p_hex": hex(p),
        "w": w,
        "m": m,
        "publico": {
            "A": t0["A"],
            "B": t0["B"],
            "M": t0["m_externo"],
            "R": t0["R"],
        },
        "raw_producto_menor_p": t0["raw_menor_p"],
        "E_ff_mayor_p": not t0["E_ff_menor_p"],
        "witness_q0": t0,
        "witness_qp": tp,
        "comparacion": _comparacion(t0, tp),
    }


def _caso_w_ff(nombre, p, w, m):
    t0 = testigo_global(p, w, m, "cero")
    tp = testigo_global(p, w, m, "p")
    return {
        "cuerpo": nombre,
        "p": p,
        "p_hex": hex(p),
        "w": w,
        "m": m,
        "publico": {
            "A": t0["A"],
            "B": t0["B"],
            "M": t0["m_externo"],
            "R": t0["R"],
        },
        "raw_producto_menor_p": t0["raw_menor_p"],
        "E_ff_menor_p": t0["E_ff_menor_p"],
        "witness_q0": _resumen_testigo(t0),
        "witness_qp": _resumen_testigo(tp),
        "comparacion": _comparacion(t0, tp),
    }


def construir_recibo():
    ley1 = []
    ley2 = []
    for nombre, p in CUERPOS:
        ws = w_safe_mult(p, B_OBJETIVO)
        wf = w_ff(p, B_OBJETIVO)
        e_safe = E_ff(ws["m_safe"], ws["w_safe"])
        ley1.append({
            "cuerpo": nombre,
            "p": p,
            "p_hex": hex(p),
            "bits_p": p.bit_length(),
            "B": B_OBJETIVO,
            "w_safe": ws["w_safe"],
            "m_safe": ws["m_safe"],
            "E_safe": e_safe,
            "E_safe_mayor_p": e_safe >= p,
            "w_ff": wf["w_ff"],
            "m_ff": wf["m_ff"],
            "E_ff": wf["E_ff"],
            "E_ff_menor_p": wf["E_ff"] < p,
            "Delta_ff": wf["Delta_ff"],
            "drop": ws["w_safe"] - wf["w_ff"],
            "caida_estricta": wf["w_ff"] < ws["w_safe"],
            "cobertura_ff": wf["cobertura_suficiente"],
            "candidatos_ff": wf["candidatos"],
        })
        ley2.append({
            "cuerpo": nombre,
            "p": p,
            "p_hex": hex(p),
            "B": B_OBJETIVO,
            "w_safe": ws["w_safe"],
            "m_safe": ws["m_safe"],
            "cotas_safe": cotas_acarreo(p, ws["m_safe"], ws["w_safe"]),
            "w_ff": wf["w_ff"],
            "m_ff": wf["m_ff"],
            "cotas_ff": cotas_acarreo(p, wf["m_ff"], wf["w_ff"]),
            "nota": "rango < p tambien en w_safe; el offset de acarreo "
                    "no es el cuello de botella",
        })

    testigos_w_safe = [_caso_w_safe(*caso) for caso in CASOS_W_SAFE]
    contraejemplo_w_ff = [_caso_w_ff(*caso) for caso in CASOS_W_FF]

    recibo = {
        "esquema": "auditoria-circuitos-fp/h-zk-port-6",
        "version": "1.0.0",
        "teorema": {
            "ley1_E_ff":
                "D_k in [-mL^2-L, mL^2]; E_ff(m,w) = 2mL^2+L es la "
                "anchura. E_ff < p garantiza inyectividad del coeficiente "
                "modulo p.",
            "ley1_caidas":
                "M31 13->12, BabyBear 13->12, Goldilocks 30->29, "
                "BN254 126->125; BLS12-381 126->126 (sin caida).",
            "ley2_acarreo":
                "K_min/K_max exactos por relajacion de intervalo; "
                "rango = K_max-K_min < p en w_ff y tambien en w_safe. "
                "El offset -K_min deja [0,rango] sin plegado.",
            "testigo_global":
                "A=0, B=0, M=BN254, R=p, Q=0 o Q=p: suma de campo 0; "
                "sumas enteras -p y -p(M+1); A*B = R (mod M) es falso; "
                "ningun coeficiente individual supera p.",
            "suficiencia_w_ff":
                "El mismo testigo sobrevive en w_ff (Goldilocks 29, "
                "BabyBear 12, M31 12). E_ff < p no bloquea el pliegue "
                "global; hace falta k_int=1 o carry final cero / "
                "Q = floor(A*B/M).",
            "modelo":
                "k_int=0; M publico; limbs de A, B, Q, R en [0,2^w-1].",
        },
        "ley1": ley1,
        "ley2": ley2,
        "testigos_w_safe": testigos_w_safe,
        "contraejemplo_w_ff": contraejemplo_w_ff,
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo):
    fallos = []
    if not isinstance(recibo, dict):
        return ["el recibo no es un objeto"]
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256 canonico no coincide")
    esperado = construir_recibo()
    if recibo != esperado:
        for clave in sorted(set(recibo) | set(esperado)):
            if recibo.get(clave) != esperado.get(clave):
                fallos.append("%s no recomputa" % clave)
    for fila in recibo.get("ley1", []):
        try:
            p = fila["p"]
            ws = w_safe_mult(p, fila["B"])
            wf = w_ff(p, fila["B"])
            if fila["w_safe"] != ws["w_safe"]:
                fallos.append("ley1 w_safe no recomputa")
            if fila["w_ff"] != wf["w_ff"]:
                fallos.append("ley1 w_ff no recomputa")
            if fila["E_ff"] != E_ff(fila["m_ff"], fila["w_ff"]):
                fallos.append("ley1 E_ff no recomputa")
            if fila["E_safe"] != E_ff(fila["m_safe"], fila["w_safe"]):
                fallos.append("ley1 E_safe no recomputa")
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("ley1 fila mal formada: %s" % error)
    for fila in recibo.get("ley2", []):
        try:
            p = fila["p"]
            for etiqueta, m, w in (
                    ("safe", fila["m_safe"], fila["w_safe"]),
                    ("ff", fila["m_ff"], fila["w_ff"])):
                esperado_cotas = cotas_acarreo(p, m, w)
                if fila["cotas_" + etiqueta] != esperado_cotas:
                    fallos.append("ley2 cotas_%s no recomputa" % etiqueta)
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("ley2 fila mal formada: %s" % error)
    try:
        for caso in recibo["testigos_w_safe"]:
            t0 = testigo_global(caso["p"], caso["w"], caso["m"], "cero")
            tp = testigo_global(caso["p"], caso["w"], caso["m"], "p")
            if caso["witness_q0"] != t0:
                fallos.append("testigo w_safe Q=0 no recomputa")
            if caso["witness_qp"] != tp:
                fallos.append("testigo w_safe Q=p no recomputa")
    except (KeyError, TypeError, ValueError) as error:
        fallos.append("testigos_w_safe mal formados: %s" % error)
    try:
        for caso in recibo["contraejemplo_w_ff"]:
            t0 = testigo_global(caso["p"], caso["w"], caso["m"], "cero")
            tp = testigo_global(caso["p"], caso["w"], caso["m"], "p")
            if caso["witness_q0"] != _resumen_testigo(t0):
                fallos.append("contraejemplo w_ff Q=0 no recomputa")
            if caso["witness_qp"] != _resumen_testigo(tp):
                fallos.append("contraejemplo w_ff Q=p no recomputa")
    except (KeyError, TypeError, ValueError) as error:
        fallos.append("contraejemplo_w_ff mal formado: %s" % error)
    return fallos


def _tabla(recibo):
    print("LEY 1: w_safe vs w_ff")
    print("%-12s %7s %7s %6s %7s %6s %6s %10s"
          % ("cuerpo", "w_safe", "w_ff", "drop", "E_safe>=p",
             "E_ff<p", "m_ff", "Delta_ff"))
    for fila in recibo["ley1"]:
        print("%-12s %7d %7d %6d %7s %7s %6d %10s"
              % (fila["cuerpo"], fila["w_safe"], fila["w_ff"],
                 fila["drop"], fila["E_safe_mayor_p"],
                 fila["E_ff_menor_p"], fila["m_ff"],
                 fila["Delta_ff"]))
    print("LEY 2: cotas de acarreo")
    print("%-12s %6s %7s %7s %10s %8s %10s"
          % ("cuerpo", "w", "K_min", "K_max", "rango", "rango<p", "offset"))
    for fila in recibo["ley2"]:
        for etiqueta in ("cotas_safe", "cotas_ff"):
            cotas = fila[etiqueta]
            print("%-12s %6d %7d %7d %10d %8s %10d"
                  % (fila["cuerpo"], cotas["w"], cotas["K_min"],
                     cotas["K_max"], cotas["rango"],
                     cotas["rango_menor_p"], cotas["offset"]))
    print("Testigos en w_safe")
    for caso in recibo["testigos_w_safe"]:
        t0 = caso["witness_q0"]
        tp = caso["witness_qp"]
        print("%-12s w=%d m=%d E_ff>p=%s raw<p=%s field0=%s "
              "int0=%s intp=%s false=%s"
              % (caso["cuerpo"], caso["w"], caso["m"],
                 caso["E_ff_mayor_p"], caso["raw_producto_menor_p"],
                 t0["suma_campo"] == 0 and tp["suma_campo"] == 0,
                 str(t0["suma_entera"])[:18] + "...",
                 str(tp["suma_entera"])[:18] + "...",
                 caso["comparacion"]["statement_false"]))
    print("Contraejemplo en w_ff (el testigo sobrevive)")
    for caso in recibo["contraejemplo_w_ff"]:
        t0 = caso["witness_q0"]
        tp = caso["witness_qp"]
        print("%-12s w=%d m=%d E_ff<p=%s field0=%s int0=%s "
              "intp=%s false=%s"
              % (caso["cuerpo"], caso["w"], caso["m"],
                 caso["E_ff_menor_p"],
                 t0["suma_campo"] == 0 and tp["suma_campo"] == 0,
                 str(t0["suma_entera"])[:18] + "...",
                 str(tp["suma_entera"])[:18] + "...",
                 caso["comparacion"]["statement_false"]))


def main(argv):
    parser = argparse.ArgumentParser(
        description="H_ZK_PORT_6: reduccion foreign-field")
    grupo = parser.add_mutually_exclusive_group(required=True)
    grupo.add_argument("--emitir", action="store_true",
                       help="escribe el recibo determinista")
    grupo.add_argument("--check", action="store_true",
                       help="verifica el recibo existente")
    parser.add_argument("--ruta", default=RUTA_RECIBO,
                        help="ruta del recibo JSON")
    args = parser.parse_args(argv)

    if args.emitir:
        recibo = construir_recibo()
        with open(args.ruta, "w", encoding="utf-8") as f:
            json.dump(recibo, f, indent=2, sort_keys=True,
                      ensure_ascii=False)
            f.write("\n")
        print("RC 0: recibo H_ZK_PORT_6 emitido en %s" % args.ruta)
        print("sha256: %s" % recibo["sha256"])
        return 0

    try:
        with open(args.ruta, "r", encoding="utf-8") as f:
            recibo = json.load(f)
    except (OSError, ValueError):
        print("RC 1: no se pudo leer %s" % args.ruta)
        return 1
    fallos = verificar_recibo(recibo)
    if fallos:
        print("RC 1: recibo H_ZK_PORT_6 invalido")
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1
    _tabla(recibo)
    print("RC 0: H_ZK_PORT_6 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
