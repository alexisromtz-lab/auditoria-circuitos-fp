#!/usr/bin/env python3
"""H_ZK_PORT_26: certificador exacto sin cubo y regimen del acarreo bajo.

``H_ZK_PORT_24`` dejo cerrado ``desfase = t_ancla - t_single in {0, 1}`` con
la forma cerrada

    t_single = t_ancla - [ t_ancla >= 2  y  delta_P <= Delta_P_max ],

referida al pico del ancla ``P0 = K_0``.  Con eso, certificar ``t_single``
ya no exige enumerar el cubo ``4^(2m-1)`` de la bateria multi-pliegue de
``H_ZK_PORT_21``, que es inviable para limbos estrechos (``w = 8, m = 32``
daria ``4^63`` vectores).  Este modulo lo reemplaza por tres piezas:

1. Testigo explicito.  Para ``k0 = k0_optimo`` se resuelve ``(Q', R')`` con
   ``Q' M + R' = p B^{k0}``, se reproducen los digitos y la recursion de
   filas, y se comprueba que ``K`` cabe en la caja ``[-（m L + 1), t m L]``.
   El testigo se guarda y se reverifica desde sus datos, sin confiar en el
   resolutor.

2. Prueba de infactibilidad en ``t_single - 1``.  Como
   ``pico_min = min_{k0 factible} pico(k0) = P0 - Delta_P_max``, basta
   comprobar ``pico_min > (t_single - 1) m L``: ningun pliegue de un solo
   limb baja de ``t_single``.  Es la misma desigualdad cerrada
   ``P0 - Delta_P_max > (t_single - 1) m L``.

3. Regimen del acarreo bajo.  ``t1 = (s_0 - p0)/B = c - P0`` es entero y no
   negativo, y ``t1 >= 1`` si y solo si ``s_0 >= B + p0``.  Es la cantidad
   que la version 1.0.0 de ``H_ZK_PORT_21`` ignoraba.

Alcance y coste.  Las funciones resuelven los ``m`` pliegues, ``O(m^2)``
cada uno, luego ``O(m^3)``; el cubo desaparece.  Se mide ademas el atajo
monotono: ``pico(k0)`` es no creciente en ``k0`` en toda la malla probada,
de modo que el maximo se alcanza en el ultimo pliegue factible y bastan dos
pliegues (``O(m^2)``).  El atajo se declara medido, no demostrado, y el
modulo no depende de el.

Solo biblioteca estandar, aritmetica entera exacta, cero ``float``.
"""

import argparse
import json
import sys

import portabilidad_ff_batch as lote
import portabilidad_ff_c3_anatomia as ant
import portabilidad_ff_c3_frontera_m4 as fr

RAIZ_ESQ = "auditoria-circuitos-fp"
ESQUEMA = RAIZ_ESQ + "/h-zk-port-26"
VERSION = "1.0.0"
RUTA_RECIBO = "RECIBO_PORTABILIDAD_FF_C3_CERTIFICADO_OM2.json"
RUTA_21 = "RECIBO_PORTABILIDAD_FF_C3_FRONTERA_M4.json"
RUTA_24 = "RECIBO_PORTABILIDAD_FF_C3_COTA_AFILADA.json"

M_EXTERNO = lote.M_EXTERNO
BN254 = lote.BN254
BLS12_381 = lote.BLS12_381
M31 = 2 ** 31 - 1
GOLDILOCKS = 2 ** 64 - 2 ** 32 + 1

ESCALA = (
    ("BN254", "byte", BN254, 8, 32),
    ("BN254", "half", BN254, 16, 16),
    ("BN254", "word", BN254, 32, 8),
    ("BLS12-381", "byte", BLS12_381, 8, 32),
    ("BLS12-381", "half", BLS12_381, 16, 16),
    ("BLS12-381", "word", BLS12_381, 32, 8),
    ("M31", "byte", M31, 8, 32),
    ("Goldilocks", "byte", GOLDILOCKS, 8, 32),
)

CUBO = (
    ("Ed25519", "w_ff126", 2 ** 255 - 19, 126, 3),
    ("Ed25519", "w70", 2 ** 255 - 19, 70, 4),
    ("BLS12-381", "w59", BLS12_381, 59, 5),
)

REGIMEN = (
    ("BN254", BN254),
    ("BLS12-381", BLS12_381),
)

MS_REGIMEN = (4, 8, 16, 32)
ANCHO_MAX = 64


def _ceil_div(a, b):
    return -((-a) // b)


def _u(k0, m):
    u = [0] * (2 * m - 1)
    u[k0] = -1
    return u


def testigo(p, w, m, k0):
    """Resuelve el pliegue en ``k0`` y reverifica desde sus datos."""
    res = ant.resolver(p, w, m, _u(k0, m))
    if res is None:
        return None
    B = 1 << w
    mL = m * (B - 1)
    Q, R = res["Q_int"], res["R_int"]
    Qd = lote._digestos(Q, w, m)
    Rd = lote._digestos(R, w, m)
    ml = lote._digestos(M_EXTERNO, w, m)
    ident = Q * M_EXTERNO + R == p * B ** k0
    rec = [0] * (2 * m - 1)
    vector = _u(k0, m)
    prev = 0
    entera = True
    for k in range(2 * m - 1):
        qm = 0
        for i in range(m):
            j = k - i
            if 0 <= j < m:
                qm += Qd[i] * ml[j]
        rhs = prev - qm - (Rd[k] if k < m else 0) - p * vector[k]
        if rhs % B:
            entera = False
            break
        rec[k] = rhs // B
        prev = rec[k]
    t = max(1, _ceil_div(max(rec), mL)) if entera else None
    return {
        "k0": k0,
        "Q_hex": format(Q, "x"),
        "R_hex": format(R, "x"),
        "Q_bits": Q.bit_length(),
        "R_bits": R.bit_length(),
        "identidad": ident,
        "recursion_entera": entera,
        "cierre": rec[-1] == 0 if entera else False,
        "reset": rec == res["K"],
        "max_K": max(rec) if entera else None,
        "min_K": min(rec) if entera else None,
        "piso_ok": (min(rec) >= -(mL + 1)) if entera else False,
        "t": t,
        "techo_ok": (max(rec) <= t * mL) if (entera and t) else False,
        "pico": max(rec) if entera else None,
    }


def certificado(p, w, m):
    """Certificado completo: forma cerrada, testigo y no-mejora."""
    per = fr.perfil(p, w, m)
    if per is None or per["t_single"] is None:
        return None
    mL = per["m_L"]
    T = per["t_single"]
    k0 = per["k0_optimo"]
    tes = testigo(p, w, m, k0)
    fac = [f for f in per["por_k0"] if f["factible"]]
    pico_min = min(f["pico"] for f in fac)
    umbral = (T - 1) * mL
    sin_desplazadas = per["delta_P_max"] is None
    dpm = per["delta_P_max"] if not sin_desplazadas else 0
    return {
        "p": p,
        "w": w,
        "m": m,
        "m_L": mL,
        "P0": per["P0"],
        "delta_ancla": per["delta_ancla"],
        "delta_P": per["delta_P"],
        "delta_P_max": per["delta_P_max"],
        "t_ancla": per["t_ancla"],
        "t_single": T,
        "desfase": per["desfase"],
        "k0_optimo": k0,
        "pliegues_factibles": len(fac),
        "pico_min": pico_min,
        "umbral_t_menos_1": umbral,
        "holgura": pico_min - umbral,
        "no_mejora": pico_min > umbral,
        "sin_pliegues_desplazados": sin_desplazadas,
        "forma_cerrada": (per["P0"] - dpm) > umbral,
        "identidad_pico": pico_min == per["P0"] - dpm,
        "testigo": tes,
        "atajo_ok": None,
    }


def atajo(p, w, m):
    """Atajo monotono: ``P0`` y el ultimo pliegue, dos resoluciones."""
    r0 = ant.resolver(p, w, m, _u(0, m))
    if r0 is None:
        return None
    P0 = r0["max_K"]
    rm = ant.resolver(p, w, m, _u(m - 1, m))
    if rm is None:
        return None
    return {"P0": P0, "pico_ultimo": rm["max_K"]}


def regimen_t1(p, w, m):
    """Identidad exacta de ``t1`` y su caracterizacion."""
    d = ant.resolver(p, w, m, _u(0, m))
    if d is None:
        return None
    B = 1 << w
    ml = lote._digestos(M_EXTERNO, w, m)
    Qd = lote._digestos(d["Q_int"], w, m)
    Rd = lote._digestos(d["R_int"], w, m)
    s0 = Qd[0] * ml[0] + Rd[0]
    p0 = p % B
    return {
        "p_cero": p0,
        "s_cero": s0,
        "t1": (s0 - p0) // B,
        "identidad_ok": (s0 - p0) % B == 0,
        "c_menos_P0": (p // B) - d["max_K"],
        "caracterizacion_ok": ((s0 >= B + p0) == ((s0 - p0) // B >= 1)),
        "B": B,
    }


def _anchos_validos(p, m):
    """Anchos con ``B^m > max(p, M)`` y ``w < bits(p)``."""
    minimo = max(p, M_EXTERNO)
    salida = []
    for w in range(2, ANCHO_MAX + 1):
        if w >= p.bit_length():
            continue
        if (1 << w) ** m <= minimo:
            continue
        salida.append(w)
    return salida


def regimen_filas():
    """Barrido de ``w`` por primo y ``m``: donde aparece ``t1 >= 1``."""
    filas = []
    for nombre, p in REGIMEN:
        for m in MS_REGIMEN:
            anchos = _anchos_validos(p, m)
            if not anchos:
                continue
            unos = []
            for w in anchos:
                r = regimen_t1(p, w, m)
                if r is None:
                    continue
                if not r["identidad_ok"] or not r["caracterizacion_ok"]:
                    filas.append({"nombre": nombre, "m": m, "w": w,
                                  "fallo": True})
                if r["t1"] >= 1:
                    unos.append(w)
                if r["c_menos_P0"] != r["t1"]:
                    filas.append({"nombre": nombre, "m": m, "w": w,
                                  "fallo_identidad": True})
            filas.append({
                "nombre": nombre,
                "m": m,
                "anchos_probados": len(anchos),
                "anchos_con_t1": len(unos),
                "w_minimo_con_t1": (min(unos) if unos else None),
                "w_maximo_con_t1": (max(unos) if unos else None),
            })
    return filas


def escala_casos():
    """Certificados en limbos estrechos, ``m in {8, 16, 32}``."""
    filas = []
    for nombre, etiqueta, p, w, m in ESCALA:
        c = certificado(p, w, m)
        if c is None:
            continue
        c["nombre"] = nombre
        c["etiqueta"] = etiqueta
        a = atajo(p, w, m)
        if a is not None:
            c["atajo_ok"] = (a["P0"] == c["P0"]
                             and a["pico_ultimo"] == c["pico_min"])
        filas.append(c)
    return filas


def cubo_casos():
    """Coincidencia con el cubo exhaustivo en ``m in {3, 4, 5}``."""
    filas = []
    for nombre, etiqueta, p, w, m in CUBO:
        c = certificado(p, w, m)
        b = fr.bateria(p, w, m)
        if c is None:
            continue
        filas.append({
            "nombre": nombre,
            "etiqueta": etiqueta,
            "w": w,
            "m": m,
            "dominio": b["cubo"].get("dominio", 0),
            "factibles": b["cubo"].get("factibles", 0),
            "min_cubo": b.get("min_cubo"),
            "t_single": c["t_single"],
            "coincide": b.get("min_cubo") == c["t_single"],
            "mejora": b.get("mejora"),
        })
    return filas


def monotonia():
    """``pico(k0)`` no creciente en ``k0`` sobre una malla declarada."""
    casos = 0
    fallos = 0
    atajo_fallos = 0
    for _nombre, p in fr.PRIMOS_BARRIDO:
        for w in range(2, 129, 2):
            if w >= p.bit_length():
                continue
            m = fr.m_de(w)
            if m < 3 or (1 << w) ** m <= max(p, M_EXTERNO):
                continue
            per = fr.perfil(p, w, m)
            if per is None or per["t_single"] is None:
                continue
            casos += 1
            fac = [f for f in per["por_k0"] if f["factible"]]
            picos = [f["pico"] for f in fac]
            if any(picos[i + 1] > picos[i] for i in range(len(picos) - 1)):
                fallos += 1
            a = atajo(p, w, m)
            if a is None:
                continue
            pico_min = min(picos)
            if a["P0"] != per["P0"] or a["pico_ultimo"] != pico_min:
                atajo_fallos += 1
    return {"casos": casos, "no_monotonos": fallos,
            "atajo_fallos": atajo_fallos}


def construir_recibo():
    """Arma el recibo y lo sella con ``sha256``."""
    import hashlib
    esc = escala_casos()
    cub = cubo_casos()
    reg = regimen_filas()
    mon = monotonia()
    cert = [c for c in esc]
    fallos_cert = sum(
        1 for c in cert
        if not (c["testigo"]["identidad"] and c["testigo"]["recursion_entera"]
                and c["testigo"]["cierre"] and c["testigo"]["reset"]
                and c["testigo"]["piso_ok"] and c["testigo"]["techo_ok"]
                and c["testigo"]["t"] == c["t_single"]))
    fallos_no_mejora = sum(1 for c in cert if not c["no_mejora"])
    fallos_forma = sum(1 for c in cert
                       if c["forma_cerrada"] != c["no_mejora"])
    regimen_fallos = sum(1 for f in reg if f.get("fallo")
                         or f.get("fallo_identidad"))
    con_t1 = [f for f in reg if f.get("anchos_con_t1")]
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {"h-zk-port-21": _sha(RUTA_21),
                   "h-zk-port-24": _sha(RUTA_24)},
        "parte_a_certificador": {
            "enunciado": (
                "t_single se certifica con un testigo explicito en "
                "k0_optimo, la comprobacion pico_min > (t_single-1) m L y "
                "la forma cerrada de H_ZK_PORT_24, sin cubo multi-pliegue"),
            "casos": cert,
            "fallos_testigo": fallos_cert,
            "fallos_no_mejora": fallos_no_mejora,
            "fallos_forma_cerrada": fallos_forma,
            "veredicto": (
                "Testigo y prueba de no-mejora verificados desde sus datos "
                "en %d casos (m = 8, 16, 32): %d fallos de testigo, %d de "
                "no-mejora y %d de forma cerrada."
                % (len(cert), fallos_cert, fallos_no_mejora,
                   fallos_forma)),
        },
        "parte_b_cubo": {
            "casos": cub,
            "coincidencias": sum(1 for c in cub if c["coincide"]),
            "mejoras": sum(1 for c in cub if c["mejora"]),
            "veredicto": (
                "El certificador coincide con el cubo exhaustivo en %d/%d "
                "casos (m = 3, 4, 5) y ningun multi-pliegue mejora "
                "t_single: el cubo confirma, ya no decide."
                % (sum(1 for c in cub if c["coincide"]), len(cub))),
        },
        "parte_c_regimen_t1": {
            "identidad": (
                "t1 = c - P0 = (s_0 - p0)/B es entero y no negativo, y "
                "t1 >= 1 si y solo si s_0 >= B + p0"),
            "filas": reg,
            "fallos": regimen_fallos,
            "bloques_con_t1": len(con_t1),
            "veredicto": (
                "t1 se anula en la mayoria de la malla pero no siempre: %d "
                "de %d bloques (primo, m) alcanzan t1 >= 1 al estrechar los "
                "limbos, y la identidad y su caracterizacion se cumplen sin "
                "fallos (%d)."
                % (len(con_t1), len([f for f in reg if "anchos_probados"
                                     in f]), regimen_fallos)),
        },
        "parte_d_coste": {
            "exacto": (
                "m pliegues, O(m^2) cada uno: O(m^3) en operaciones "
                "escalares, sin cubo 4^(2m-1)"),
            "atajo": (
                "pico(k0) no creciente en k0: P0 con k0=0 y el ultimo "
                "pliegue bastan (O(m^2)); medido, no demostrado"),
            "malla": mon,
            "veredicto": (
                "En %d casos el pico es no creciente en k0 (%d fallos) y el "
                "atajo de dos pliegues reproduce el minimo exacto (%d "
                "fallos). El modulo no depende del atajo: calcula todos los "
                "pliegues." % (mon["casos"], mon["no_monotonos"],
                               mon["atajo_fallos"])),
        },
        "parte_e_veredicto": (
            "H_ZK_PORT_26 reemplaza el cubo 4^(2m-1) por un certificado de "
            "tres piezas --testigo explicito, no-mejora en t_single-1 y "
            "forma cerrada-- que escala a m = 32 (limbos de 8 bits) donde "
            "el cubo es inalcanzable. Confirma contra el cubo en m = 3, 4, "
            "5 y cierra el regimen del acarreo bajo t1 que la version 1.0.0 "
            "de H_ZK_PORT_21 no veia. Freno de difusion activo: no se "
            "publica ni se envia nada; DOI pendiente."),
        "sha256": "",
    }
    canon = json.dumps(recibo, sort_keys=True, ensure_ascii=True,
                       separators=(",", ":"))
    recibo["sha256"] = hashlib.sha256(canon.encode("ascii")).hexdigest()
    return recibo


def _sha(ruta):
    with open(ruta, encoding="utf-8") as fh:
        return json.load(fh)["sha256"]


def _tabla(recibo):
    lineas = ["H_ZK_PORT_26  sha256=%s" % recibo["sha256"][:16]]
    lineas.append("  escala:  nombre       w   m  fact  t_single(bits)  "
                  "desf  testigo  no_mejora")
    for c in recibo["parte_a_certificador"]["casos"]:
        t = c["testigo"]
        lineas.append("           %-17s %2d %3d  %2d   %6d  %4d     %s  "
                      "%s"
                      % ("%s/%s" % (c["nombre"], c["etiqueta"]), c["w"],
                         c["m"],
                         c["pliegues_factibles"],
                         c["t_single"].bit_length(), c["desfase"],
                         all([t["identidad"], t["recursion_entera"],
                              t["cierre"], t["reset"], t["piso_ok"],
                              t["techo_ok"]]), c["no_mejora"]))
    lineas.append("")
    lineas.append("  cubo:  caso    m  dominio  min_cubo==t_single  mejora")
    for c in recibo["parte_b_cubo"]["casos"]:
        lineas.append("         %-6s %2d %7d  %s  %s"
                      % (c["etiqueta"], c["m"], c["dominio"],
                         c["coincide"], c["mejora"]))
    lineas.append("")
    lineas.append("  t1:  nombre      m  anchos  con_t1  w_min")
    for f in recibo["parte_c_regimen_t1"]["filas"]:
        if "anchos_probados" not in f:
            continue
        lineas.append("       %-10s %2d %6d %7d  %s"
                      % (f["nombre"], f["m"], f["anchos_probados"],
                         f["anchos_con_t1"], f["w_minimo_con_t1"]))
    mon = recibo["parte_d_coste"]["malla"]
    lineas.append("")
    lineas.append("  monotonia: %d casos, no_monotonos=%d, atajo_fallos=%d"
                  % (mon["casos"], mon["no_monotonos"],
                     mon["atajo_fallos"]))
    return "\n".join(lineas)


def verificar_recibo(recibo, rapido=False):
    """Recomputa y verifica el recibo."""
    fallos = []
    if recibo.get("esquema") != ESQUEMA:
        fallos.append("esquema")
    if recibo.get("version") != VERSION:
        fallos.append("version")
    if recibo.get("refina", {}).get("h-zk-port-21") != _sha(RUTA_21):
        fallos.append("refina: sha de H_ZK_PORT_21")
    if recibo.get("refina", {}).get("h-zk-port-24") != _sha(RUTA_24):
        fallos.append("refina: sha de H_ZK_PORT_24")
    a = recibo.get("parte_a_certificador", {})
    if a.get("fallos_testigo") != 0:
        fallos.append("A: testigo con fallos")
    if a.get("fallos_no_mejora") != 0:
        fallos.append("A: no-mejora violada")
    if a.get("fallos_forma_cerrada") != 0:
        fallos.append("A: forma cerrada no equivale")
    if not a.get("casos"):
        fallos.append("A: sin casos")
    for c in a.get("casos", []):
        t = c["testigo"]
        for clave in ("identidad", "recursion_entera", "cierre", "reset",
                      "piso_ok", "techo_ok"):
            if t.get(clave) is not True:
                fallos.append("A: testigo %s en %s"
                              % (clave, c["etiqueta"]))
        if t.get("t") != c["t_single"]:
            fallos.append("A: testigo con t distinto en %s" % c["etiqueta"])
        if c["desfase"] is not None and c["desfase"] > 1:
            fallos.append("A: desfase > 1 en %s" % c["etiqueta"])
        if not c["identidad_pico"]:
            fallos.append("A: pico_min distinto de P0 - Delta_P_max en %s"
                          % c["etiqueta"])
    b = recibo.get("parte_b_cubo", {})
    for c in b.get("casos", []):
        if not c["coincide"]:
            fallos.append("B: cubo no coincide en %s" % c["etiqueta"])
        if c["mejora"]:
            fallos.append("B: multi-pliegue mejora en %s" % c["etiqueta"])
    c_ = recibo.get("parte_c_regimen_t1", {})
    if c_.get("fallos") != 0:
        fallos.append("C: regimen t1 con fallos")
    d = recibo.get("parte_d_coste", {})
    if d.get("malla", {}).get("no_monotonos") != 0:
        fallos.append("D: pico no monotono")
    if d.get("malla", {}).get("atajo_fallos") != 0:
        fallos.append("D: atajo no reproduce el minimo")
    if "freno" not in recibo.get("parte_e_veredicto", "").lower():
        fallos.append("E: falta el freno de difusion")
    if not rapido:
        real = construir_recibo()
        if real["sha256"] != recibo.get("sha256"):
            fallos.append("sha256 no reproduce")
    return fallos


def main():
    ap = argparse.ArgumentParser(
        description="H_ZK_PORT_26: certificador exacto sin cubo")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--emitir", action="store_true")
    g.add_argument("--check", action="store_true")
    g.add_argument("--tabla", action="store_true")
    g.add_argument("--rapido", action="store_true")
    args = ap.parse_args()
    if args.emitir:
        recibo = construir_recibo()
        with open(RUTA_RECIBO, "w", encoding="utf-8") as fh:
            json.dump(recibo, fh, sort_keys=True, indent=1, ensure_ascii=True)
            fh.write("\n")
        print("escrito %s sha256=%s" % (RUTA_RECIBO, recibo["sha256"]))
        return 0
    if args.tabla:
        print(_tabla(construir_recibo()))
        return 0
    if args.rapido:
        fallos = verificar_recibo(construir_recibo(), rapido=True)
        if fallos:
            for f in fallos:
                print("FALLA:", f, file=sys.stderr)
            return 1
        print("RC 0: H_ZK_PORT_26 valido en memoria")
        return 0
    with open(RUTA_RECIBO, encoding="utf-8") as fh:
        recibo = json.load(fh)
    fallos = verificar_recibo(recibo)
    if fallos:
        for f in fallos:
            print("FALLA:", f, file=sys.stderr)
        return 1
    print("RC 0: H_ZK_PORT_26 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
