#!/usr/bin/env python3
"""Certificado verificable de umbrales de acarreo foreign-field.

Entrada: ``(p, M, w, m, t_declarado)``.  El motor:

1. calcula la semilla de pliegue unico ``t_seed = min_k0 t_single(k0)``;
2. baja desde ``t_seed`` con enumeracion exhaustiva del semiespacio ``U<0``
   en ``t-1`` (si aparece un testigo multi-pliegue, sigue bajando);
3. emite un testigo explicito en ``t_min`` y la infactibilidad exacta en
   ``t_min-1``, declarando el sector ``Q=0`` o ``Q>=1``;
4. sella el recibo con ``sha256`` canonico y devuelve ``PASS``/``FAIL``
   frente a ``t_declarado``.

Aritmetica exacta ``int``, sin ``float``, reloj ni red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c3_poliedro as c3p
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
RUTA_RECIBO = RAIZ / "CERTIFICADO_FF.json"
ESQUEMA = "auditoria-circuitos-fp/certificado-ff"
VERSION = "1.0.0"

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO
CASOS_T = lote.CASOS_T
T_MIN = {"M31": 6, "BabyBear": 6, "Goldilocks": 8,
         "BN254": 5, "BLS12-381": 3}
CAP = 2_000_000


def _param(nombre):
    for n, p, _, _ in CASOS_T:
        if n == nombre:
            w = lote.w_ff_solido(p, B_OBJETIVO)["w_ff"]
            m = (B_OBJETIVO + w - 1) // w
            return p, w, m
    raise KeyError(nombre)


def _digestos(M, w, m):
    return lote._digestos(M, w, m)


def _conv_max(ml, m, k, L):
    return sum(L * ml[k - i] for i in range(m) if 0 <= k - i < m)


def propagacion(p, M, w, m, t):
    """Cota por fila con el M dado; u_k=0 forzado si |Y_k|_max < p-L."""
    n = 2 * m - 1
    B = 1 << w
    L = B - 1
    ml = _digestos(M, w, m)
    kmax = c2.cotas_batch(p, m, w, t)["K_max"]
    filas = []
    for k in range(n):
        conv = _conv_max(ml, m, k, L)
        ymax = B * kmax + kmax + conv
        filas.append({
            "k": k,
            "ymax": ymax,
            "forzado_cero": ymax < p - L,
            "u_min": -((ymax + L) // p),
            "u_max": ymax // p,
        })
    forzadas = [f["k"] for f in filas if f["forzado_cero"]]
    activas = [f["k"] for f in filas if not f["forzado_cero"]]
    return {
        "t": t,
        "K_max": kmax,
        "filas": filas,
        "forzadas": forzadas,
        "activas": activas,
        "todas_cero": len(activas) == 0,
    }


def verificar(p, M, w, m, t, Q, R, K, H):
    """Copia de ``verificar_poliedro`` con ``M`` como parametro."""
    base = 1 << w
    limpio = base - 1
    n = 2 * m - 1
    m_limbs = _digestos(M, w, m)
    cotas = c2.cotas_batch(p, m, w, t)
    if len(Q) != m or len(R) != m or len(K) != n or len(H) != n:
        return {"ok": False, "motivo": "dimensiones"}
    if any(not (0 <= q <= limpio) for q in Q):
        return {"ok": False, "motivo": "Q_rango"}
    if any(not (0 <= r <= limpio) for r in R):
        return {"ok": False, "motivo": "R_rango"}
    if any(not (cotas["K_min"] <= k <= cotas["K_max"]) for k in K):
        return {"ok": False, "motivo": "K_rango"}
    if K[-1] != 0:
        return {"ok": False, "motivo": "K_final"}
    O = c3p.o_desde_h(p, w, H)
    for k in range(n):
        qm = sum(Q[i] * m_limbs[k - i]
                 for i in range(m) if 0 <= k - i < m)
        lhs = (-qm - (R[k] if k < m else 0)
               + (K[k - 1] if k else 0) - K[k] * base)
        if lhs != O[k]:
            return {"ok": False, "motivo": "fila_%d" % k}
    total = sum(O[k] << (k * w) for k in range(n))
    if total == 0 or total != p * H[0]:
        return {"ok": False, "motivo": "S"}
    Q_int = c3p.valor_limbs(Q, w)
    R_int = c3p.valor_limbs(R, w)
    if R_int >= M:
        return {"ok": False, "motivo": "R_mayor_M"}
    if -Q_int * M - R_int != total:
        return {"ok": False, "motivo": "identidad"}
    return {"ok": True, "O": O, "Q_int": Q_int, "R_int": R_int,
            "sector": "Q=0" if Q_int == 0 else "Q>=1"}


def perfil_u(p, M, w, m, u, ml=None):
    """Resuelve (Q,R) y la recursion de acarreos, sin caja de t."""
    base = 1 << w
    n = 2 * m - 1
    if ml is None:
        ml = _digestos(M, w, m)
    U = sum(u[k] << (k * w) for k in range(n))
    if U >= 0:
        return None
    Q_int, R_int = divmod(-p * U, M)
    if Q_int >= base ** m:
        return None
    Q = _digestos(Q_int, w, m)
    R = _digestos(R_int, w, m)
    O = [p * u[k] for k in range(n)]
    try:
        H = c3p.h_desde_o(p, w, O)
    except ValueError:
        return None
    K = [0] * n
    prev = 0
    for k in range(n):
        qm = sum(Q[i] * ml[k - i]
                 for i in range(m) if 0 <= k - i < m)
        rhs = -qm - (R[k] if k < m else 0) + prev
        num = rhs - O[k]
        if num % base:
            return None
        K[k] = num // base
        prev = K[k]
    if K[-1] != 0:
        return None
    return {
        "u_nz": [[k, u[k]] for k in range(n) if u[k]],
        "Q_int": Q_int,
        "R_int": R_int,
        "Q": Q,
        "R": R,
        "K": K,
        "H": H,
        "sector": "Q=0" if Q_int == 0 else "Q>=1",
    }


def resolver_u(p, M, w, m, t, u, ml=None):
    """Dado u, resuelve (Q,R) y verifica el testigo en t."""
    perfil = perfil_u(p, M, w, m, u, ml)
    if perfil is None:
        return None
    res = verificar(p, M, w, m, t, perfil["Q"], perfil["R"],
                    perfil["K"], perfil["H"])
    if not res.get("ok"):
        return None
    return {
        "t": t,
        "u_nz": perfil["u_nz"],
        "Q_int": perfil["Q_int"],
        "R_int": perfil["R_int"],
        "K": perfil["K"],
        "H": perfil["H"],
        "sector": res["sector"],
        "verifica": True,
    }


def t_single_analitico(p, M, w, m, k0, ml=None):
    """Semilla O(m^2): t = ceil(max_k K_k / (m L)) sobre el pliegue unico."""
    n = 2 * m - 1
    u = [0] * n
    u[k0] = -1
    perfil = perfil_u(p, M, w, m, u, ml)
    if perfil is None:
        return None
    L = (1 << w) - 1
    mL = m * L
    maxK = max(perfil["K"])
    minK = min(perfil["K"])
    if minK < -(mL + 1):
        return {"t": None, "motivo": "piso", "max_K": maxK, "min_K": minK}
    t = max(1, _ceildiv(maxK, mL)) if maxK > 0 else 1
    cb = c2.cotas_batch(p, m, w, t)
    if any(not (cb["K_min"] <= k <= cb["K_max"]) for k in perfil["K"]):
        return {"t": None, "motivo": "caja", "max_K": maxK, "min_K": minK}
    chk = verificar(p, M, w, m, t, perfil["Q"], perfil["R"],
                    perfil["K"], perfil["H"])
    if not chk.get("ok"):
        return {"t": None, "motivo": "verificar",
                "max_K": maxK, "min_K": minK}
    return {"t": t, "max_K": maxK, "min_K": minK,
            "sector": chk["sector"], "Q_int": perfil["Q_int"],
            "perfil": perfil}


def _ceildiv(a, b):
    return -((-a) // b)


def t_formula(p, w, m):
    """Heuristica cerrada; puede sobreestimar en el borde."""
    L = (1 << w) - 1
    return max(1, _ceildiv(p >> w, m * L))


def t_kmax(p, w, m):
    """Primer t con K_max(t)=tmL >= c; identico a la formula naive."""
    return t_formula(p, w, m)


def espacio(valores, r):
    if r == 0:
        return 0
    neg = sum(1 for v in valores if v < 0)
    q = len(valores)
    if q == 1:
        return neg
    return neg * ((q ** r - 1) // (q - 1))


def enumerar(p, M, w, m, t, cap=CAP):
    """Enumera el semiespacio U<0 en t; 0 testigos = infactible."""
    info = propagacion(p, M, w, m, t)
    activas = list(info["activas"])
    r = len(activas)
    if r == 0:
        return {"t": t, "activas": [], "espacio": 0, "testigos": 0,
                "omitido": False, "testigo": None}
    filas = info["filas"]
    u_min = min(filas[k]["u_min"] for k in activas)
    u_max = max(filas[k]["u_max"] for k in activas)
    valores = list(range(u_min, u_max + 1))
    esp = espacio(valores, r)
    res = {"t": t, "activas": activas, "u_min": u_min, "u_max": u_max,
           "espacio": esp, "testigos": None, "omitido": False,
           "testigo": None}
    if esp > cap:
        res["omitido"] = True
        return res
    n = 2 * m - 1
    Bk = [1 << (k * w) for k in range(n)]
    u = [0] * n
    ml = _digestos(M, w, m)
    testigos = []

    def hoja(U):
        N = -p * U
        if N <= 0:
            return
        Q, R = divmod(N, M)
        if Q >= (1 << (w * m)):
            return
        Qd = _digestos(Q, w, m)
        Rd = _digestos(R, w, m)
        K = [0] * n
        prev = 0
        for k in range(n):
            qm = sum(Qd[i] * ml[k - i]
                     for i in range(m) if 0 <= k - i < m)
            rhs = -qm - (Rd[k] if k < m else 0) + prev
            num = rhs - p * u[k]
            if num % (1 << w):
                return
            K[k] = num // (1 << w)
            prev = K[k]
        if K[-1] != 0:
            return
        O = [p * u[k] for k in range(n)]
        try:
            H = c3p.h_desde_o(p, w, O)
        except ValueError:
            return
        chk = verificar(p, M, w, m, t, Qd, Rd, K, H)
        if chk.get("ok"):
            testigos.append({
                "t": t,
                "u_nz": [[k, u[k]] for k in range(n) if u[k]],
                "Q_int": Q, "R_int": R, "K": K, "H": H,
                "sector": chk["sector"], "verifica": True,
            })

    activas_desc = sorted(activas, reverse=True)

    def rec(idx, U, lider):
        if idx == r:
            if lider:
                hoja(U)
            return
        k = activas_desc[idx]
        for v in valores:
            if not lider and v > 0:
                continue
            u[k] = v
            rec(idx + 1, U + v * Bk[k], lider or v != 0)
        u[k] = 0

    rec(0, 0, False)
    res["testigos"] = len(testigos)
    res["testigo"] = testigos[0] if testigos else None
    return res


def certificar(p, M, w, m, t_declarado, cap=CAP):
    """Certificado exacto o cota superior si la enumeracion se omite."""
    if p <= 2 or M <= 0 or w < 1 or m < 1:
        raise ValueError("p>2, M>0, w>=1, m>=1")
    if M >= (1 << (w * m)):
        raise ValueError("M debe ser < B^m; M=2^256 no cabe en 32 bytes")
    singles = []
    ml = _digestos(M, w, m)
    for k0 in range(m):
        r = t_single_analitico(p, M, w, m, k0, ml)
        if r is not None and r["t"] is not None:
            singles.append({"k0": k0, "t": r["t"], "sector": r["sector"],
                            "Q_int": r["Q_int"]})
    if not singles:
        raise ValueError("sin pliegue unico factible")
    best = min(singles, key=lambda s: (s["t"], s["k0"]))
    t_seed = best["t"]
    testigo = resolver_u(
        p, M, w, m, t_seed,
        [(-1 if k == best["k0"] else 0) for k in range(2 * m - 1)])
    semilla = testigo
    t = t_seed
    exacto = True
    inf = None
    while t > 1:
        inf = enumerar(p, M, w, m, t - 1, cap)
        if inf["omitido"]:
            exacto = False
            break
        if inf["testigos"] == 0:
            break
        t -= 1
        testigo = inf["testigo"]
    if inf is None:
        inf = {"t": t - 1, "activas": [], "espacio": 0, "testigos": 0,
               "omitido": False, "testigo": None}
    if testigo is None or not testigo.get("verifica"):
        raise ValueError("testigo no verifica en t=%d" % t)
    q0 = [s["t"] for s in singles if s["sector"] == "Q=0"]
    q1 = [s["t"] for s in singles if s["sector"] == "Q>=1"]
    sector = testigo["sector"]
    ventaja_multi = t_seed - t
    cb = c2.cotas_batch(p, m, w, t)
    t_single_formula = max(
        1, _ceildiv(max(semilla["K"]), m * ((1 << w) - 1)))
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "entrada": {"p": p, "M": M, "w": w, "m": m,
                    "t_declarado": t_declarado},
        "semillas": {
            "t_single": t_seed,
            "k0": best["k0"],
            "t_single_q0": min(q0) if q0 else None,
            "t_single_q1": min(q1) if q1 else None,
            "t_single_formula": t_single_formula,
            "t_formula_naive": t_formula(p, w, m),
            "t_kmax_naive": t_kmax(p, w, m),
        },
        "resultado": {
            "t_min": t,
            "exacto": exacto,
            "metodo": "exhaustivo" if exacto else "analitico",
            "sector": sector,
            "ventaja_multi": ventaja_multi,
            "veredicto": "PASS" if t_declarado >= t else "FAIL",
        },
        "cotas": {
            "t": t,
            "K_min": cb["K_min"],
            "K_max": cb["K_max"],
            "rango": cb["rango"],
            "bits_acarreo": cb["bits_acarreo"],
        },
        "testigo": testigo,
        "infactibilidad": {
            "t": inf["t"],
            "activas": inf["activas"],
            "espacio": inf["espacio"],
            "testigos": inf["testigos"],
            "omitido": inf["omitido"],
        },
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256")
    e = recibo.get("entrada", {})
    try:
        recomputado = certificar(e["p"], e["M"], e["w"], e["m"],
                                 e["t_declarado"])
    except (KeyError, ValueError, ZeroDivisionError):
        return fallos + ["entrada invalida"]
    if recomputado != recibo:
        fallos.append("recalculo")
    return fallos


def _casos():
    filas = []
    for nombre, p, _, _ in CASOS_T:
        w = lote.w_ff_solido(p, B_OBJETIVO)["w_ff"]
        m = (B_OBJETIVO + w - 1) // w
        filas.append((nombre, p, M_EXTERNO, w, m, T_MIN[nombre]))
    filas.append(("borde132", 2722258935367507707706996859454145691687,
                  M_EXTERNO, 64, 4, 2))
    return filas


def _es_primo(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def bateria(m_valores=(4, 5), deltas=range(1, 40, 2), cap=CAP):
    """Busca un multi-pliegue que bata al mejor pliegue unico."""
    casos = []
    pares = [(4, 64), (5, 52)]
    for m, w in pares:
        if m not in m_valores:
            continue
        B = 1 << w
        L = B - 1
        bases = [m * L * B]
        bases += [1 << e for e in range(2 * w, 2 * w + 6)]
        for base in bases:
            for delta in deltas:
                for p in (base - delta, base + delta):
                    if p <= 2 or not _es_primo(p):
                        continue
                    for M in (1 << (2 * w + 20),
                              1 << (w + 30), M_EXTERNO):
                        if M > (1 << (w * m)):
                            continue
                        casos.append((p, M, w, m))
    multi = []
    formula_fallos = []
    kmax_fallos = []
    for p, M, w, m in casos:
        try:
            r = certificar(p, M, w, m, 0, cap=cap)
        except ValueError:
            continue
        t_seed = r["semillas"]["t_single"]
        t_min = r["resultado"]["t_min"]
        if t_min < t_seed:
            multi.append({"p": p, "M": M, "w": w, "m": m,
                          "t_single": t_seed, "t_min": t_min,
                          "ventaja": t_seed - t_min,
                          "sector": r["resultado"]["sector"]})
        if r["semillas"]["t_formula_naive"] != t_min:
            formula_fallos.append({"p": p, "M": M, "w": w, "m": m,
                                   "t_formula_naive":
                                       r["semillas"]["t_formula_naive"],
                                   "t_min": t_min})
        if r["semillas"]["t_kmax_naive"] != t_min:
            kmax_fallos.append({"p": p, "M": M, "w": w, "m": m,
                                "t_kmax_naive":
                                    r["semillas"]["t_kmax_naive"],
                                "t_min": t_min})
    return {
        "casos": len(casos),
        "multi": multi,
        "max_ventaja": max((x["ventaja"] for x in multi), default=0),
        "formula_naive_fallos": len(formula_fallos),
        "formula_naive_ejemplos": formula_fallos[:5],
        "kmax_naive_fallos": len(kmax_fallos),
        "kmax_naive_ejemplos": kmax_fallos[:5],
    }


def _tabla(casos):
    print("  caso        p_bits  w    m   t_dec  t_single  t_f_naive  "
          "t_kmax_n  t_min  exacto  sector   ventaja  veredicto")
    for nombre, p, M, w, m, td in casos:
        r = certificar(p, M, w, m, td)
        s = r["semillas"]
        out = r["resultado"]
        print("  %-10s %6d %3d %3d %7d %9d %10d %9s %6d %6s %7s %8d  %s"
              % (nombre, p.bit_length(), w, m, td, s["t_single"],
                 s["t_formula_naive"], s["t_kmax_naive"], out["t_min"],
                 out["exacto"], out["sector"], out["ventaja_multi"],
                 out["veredicto"]))
    return casos


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    grupo = parser.add_mutually_exclusive_group(required=True)
    grupo.add_argument("--certificar", nargs=5,
                       metavar=("P", "M", "W", "M_LIMBS", "T"))
    grupo.add_argument("--casos", action="store_true")
    grupo.add_argument("--bateria", action="store_true")
    grupo.add_argument("--verificar")
    parser.add_argument("--ruta", default=str(RUTA_RECIBO))
    args = parser.parse_args(argv)
    if args.casos:
        _tabla(_casos())
        return 0
    if args.bateria:
        resumen = bateria()
        print(json.dumps(resumen, ensure_ascii=False, sort_keys=True,
                         indent=2))
        return 0
    if args.certificar:
        p, M, w, m, td = (int(x) for x in args.certificar)
        recibo = certificar(p, M, w, m, td)
        Path(args.ruta).write_text(
            json.dumps(recibo, ensure_ascii=False, sort_keys=True,
                       indent=2) + "\n", encoding="utf-8")
        print(json.dumps(recibo, ensure_ascii=False, sort_keys=True,
                         indent=2))
        return 0
    recibo = json.loads(Path(args.verificar).read_text(encoding="utf-8"))
    fallos = verificar_recibo(recibo)
    if fallos:
        print("RC 1: certificado invalido")
        for f in fallos:
            print(" - %s" % f)
        return 1
    print("RC 0: certificado valido (sha256 %s)"
          % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
