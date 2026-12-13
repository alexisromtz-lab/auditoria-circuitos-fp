#!/usr/bin/env python3
"""H_ZK_PORT_33: frontera ``p`` vs ``M`` del acarreo del ancla.

``H_ZK_PORT_26`` midio que el acarreo bajo ``t1 = c - P0 = (s_0 - p0)/B`` se
activa en BLS12-381 (``w = 32, 16, 8``) y nunca en BN254.  La hipotesis que
se contrasta aqui lo atribuia al residuo ``p0 = p mod B``: los primos
amigables con NTT tienen ``p0 = 1`` para ``w`` pequeno, de donde se esperaba
``t1 >= 1`` sistematico y, como corolario, la ruptura de la monotonia de
``pico(k0)`` que sostiene el atajo ``O(m^2)`` de ``H_ZK_PORT_26``.

Ambas predicciones son falsas, y la razon es estructural.

Teorema 1 (frontera del ancla).  Si ``p <= M`` entonces ``t1 = 0`` para toda
pareja ``(w, m)``.  Prueba.  En el ancla ``k0 = 0`` se tiene
``Q' = floor(p / M)`` y ``R' = p - Q' M``.  Si ``p < M`` entonces
``Q' = 0`` y ``R' = p``, luego ``s_0 = Q'_0 M_0 + R'_0 = p0``.  Si ``p = M``
entonces ``Q' = 1``, ``R' = 0`` y ``s_0 = M_0 = p0``.  En ambos casos
``t1 = (s_0 - p0)/B = 0``.  Corolario: ``t1 >= 1`` exige ``p > M``.

Esto no depende de ``p0``: BN254 con ``M = p`` tiene ``p0 = 1`` en ``w = 8``
y ``w = 16`` y sin embargo ``t1 = 0``, mientras BLS12-381, con el mismo
``p0 = 1``, da ``t1 = 1``.  Y Goldilocks, BabyBear y KoalaBear, con
``p0 = 1`` por construccion, son primos de 31 a 64 bits: muy por debajo de
``M`` de 254 bits, de modo que ``t1 >= 1`` les esta vedado por el Teorema 1,
no por su residuo.

Corolario 2 (monotonia).  La prediccion "``pico(k0)`` deja de ser no
creciente cuando ``p0 = 1``" no tiene contraejemplo en el barrido: 0
violaciones en 1091 casos, incluidos 153 construidos con ``p0 = 1`` y 33 con
``p0 = 1`` y ``p > M``, que es el unico regimen donde ``t1`` puede activarse.
El atajo ``O(m^2)`` sigue sin demostracion y sin contraejemplo: el
certificador de ``H_ZK_PORT_26`` mantiene el barrido completo de los ``m``
pliegues como via exacta.

Solo biblioteca estandar, aritmetica entera exacta, cero ``float``.
"""

import argparse
import json
import random
import sys

import portabilidad_ff_batch as lote
import portabilidad_ff_c3_anatomia as ant
import portabilidad_ff_c3_frontera_m4 as fr

RAIZ_ESQ = "auditoria-circuitos-fp"
ESQUEMA = RAIZ_ESQ + "/h-zk-port-33"
VERSION = "1.1.0"
RUTA_RECIBO = "RECIBO_PORTABILIDAD_FF_C3_REGIMEN_ANCLA.json"
RUTA_24 = "RECIBO_PORTABILIDAD_FF_C3_COTA_AFILADA.json"
RUTA_26 = "RECIBO_PORTABILIDAD_FF_C3_CERTIFICADO_OM2.json"
RUTA_ECO = "RECIBO_AUDITORIA_ECOSISTEMA_FF.json"

M_EXTERNO = lote.M_EXTERNO
BN254 = lote.BN254
BLS12_381 = lote.BLS12_381
ED25519 = 2 ** 255 - 19
M31 = 2 ** 31 - 1
SECP256K1 = fr.SECP256K1
P256 = fr.P256
GOLDILOCKS = 2 ** 64 - 2 ** 32 + 1
BABYBEAR = 15 * 2 ** 27 + 1
KOALABEAR = 2 ** 31 - 2 ** 24 + 1

P0_UNO = (
    ("Goldilocks", GOLDILOCKS, 8, 32),
    ("Goldilocks", GOLDILOCKS, 16, 16),
    ("BabyBear", BABYBEAR, 8, 32),
    ("BabyBear", BABYBEAR, 16, 16),
    ("KoalaBear", KOALABEAR, 8, 32),
    ("KoalaBear", KOALABEAR, 16, 16),
    ("BN254", BN254, 8, 32),
    ("BN254", BN254, 16, 16),
    ("BLS12-381", BLS12_381, 8, 32),
    ("BLS12-381", BLS12_381, 16, 16),
    ("BLS12-381", BLS12_381, 32, 8),
)

# Parejas (w, m) de las tablas que se publican: el carril de cuerpo de ECO y
# el carril de columnas.  Aqui la frontera se mide sobre ellas, no sobre una
# malla generica.
CANONICOS = (
    ("eco", "M31", M31, 12, 22),
    ("eco", "BabyBear", BABYBEAR, 12, 22),
    ("eco", "Goldilocks", GOLDILOCKS, 29, 9),
    ("eco", "BN254", BN254, 125, 3),
    ("eco", "BLS12-381", BLS12_381, 126, 3),
    ("columnas", "BN254", BN254, 86, 3),
    ("columnas", "BN254", BN254, 88, 3),
    ("columnas", "BN254", BN254, 64, 4),
    ("columnas", "BLS12-381", BLS12_381, 86, 3),
    ("columnas", "Ed25519", ED25519, 86, 3),
    ("columnas", "secp256k1", SECP256K1, 86, 3),
    ("columnas", "P-256", P256, 86, 3),
)

SEMILLA_RANDOM = 20261213
CASOS_RANDOM = 400
BASE_MR = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)


def _u(k0, m):
    u = [0] * (2 * m - 1)
    u[k0] = -1
    return u


def es_primo(n):
    """Miller-Rabin con base fija; declarado como test, no como prueba."""
    if n < 2:
        return False
    for q in BASE_MR:
        if n % q == 0:
            return n == q
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in BASE_MR:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ancla(p, w, m):
    """Datos del ancla: ``s_0``, ``t1`` y el cociente ``Q'``."""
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
        "p_menor_igual_M": p <= M_EXTERNO,
        "Q_cociente": p // M_EXTERNO,
        "p0": p0,
        "s0": s0,
        "s0_igual_p0": s0 == p0,
        "t1": (s0 - p0) // B,
        "identidad_ok": (s0 - p0) % B == 0,
        "t1_desde_pico": (p // B) - d["max_K"],
        "P0_es_K0": d["max_K"] == d["K"][0],
    }


def frontera():
    """Reparte el barrido de 9 primos por el lado de la frontera."""
    filas = []
    for nombre, p in fr.PRIMOS_BARRIDO:
        casos = 0
        con_t1 = 0
        s0_igual = 0
        fallos = 0
        for w in range(2, 129):
            if w >= p.bit_length():
                continue
            m = fr.m_de(w)
            if m < 3 or (1 << w) ** m <= max(p, M_EXTERNO):
                continue
            a = ancla(p, w, m)
            if a is None:
                continue
            casos += 1
            if a["t1"] >= 1:
                con_t1 += 1
            if a["s0_igual_p0"]:
                s0_igual += 1
            if not a["identidad_ok"] or a["t1"] != a["t1_desde_pico"]:
                fallos += 1
            if not a["P0_es_K0"]:
                fallos += 1
            if p <= M_EXTERNO and a["t1"] != 0:
                fallos += 1
        filas.append({
            "nombre": nombre,
            "bits": p.bit_length(),
            "lado": "p<=M" if p <= M_EXTERNO else "p>M",
            "casos": casos,
            "con_t1": con_t1,
            "s0_igual_p0": s0_igual,
            "fallos": fallos,
        })
    return filas


def p0_casos():
    """``p0 = 1``: mismos residuos, distinto acarreo."""
    filas = []
    for nombre, p, w, m in P0_UNO:
        a = ancla(p, w, m)
        if a is None:
            continue
        per = fr.perfil(p, w, m)
        filas.append({
            "nombre": nombre,
            "bits": p.bit_length(),
            "w": w,
            "m": m,
            "p0": a["p0"],
            "p0_es_uno": a["p0"] == 1,
            "s0": a["s0"],
            "s0_igual_p0": a["s0_igual_p0"],
            "t1": a["t1"],
            "lado": "p<=M" if a["p_menor_igual_M"] else "p>M",
            "t_ancla": per["t_ancla"],
            "desfase": per["desfase"],
        })
    return filas


def _t_min_eco():
    with open(RUTA_ECO, encoding="utf-8") as fh:
        eco = json.load(fh)
    return {c["cuerpo"]: c["t_min"]
            for c in eco["parte_a_referencia"]["cuerpos"]}


def canonicos():
    """Frontera del ancla en las parejas ``(w, m)`` que se publican."""
    referencia = _t_min_eco()
    filas = []
    for via, nombre, p, w, m in CANONICOS:
        a = ancla(p, w, m)
        per = fr.perfil(p, w, m)
        if a is None or per is None or per["t_single"] is None:
            continue
        fila = {
            "via": via,
            "nombre": nombre,
            "bits": p.bit_length(),
            "w": w,
            "m": m,
            "lado": "p<=M" if a["p_menor_igual_M"] else "p>M",
            "t1": a["t1"],
            "t_min": per["t_single"],
            "t_ancla": per["t_ancla"],
            "desfase": per["desfase"],
        }
        if via == "eco":
            fila["t_min_eco"] = referencia.get(nombre)
            fila["coincide_eco"] = fila["t_min_eco"] == fila["t_min"]
        filas.append(fila)
    return filas


def _primo_cong(B, lo, tope, paso):
    p = lo + ((1 - lo) % B)
    while p < tope:
        if es_primo(p):
            return p
        p += B * paso
    return None


def construidos():
    """Primos ``p = 1 mod B`` a ambos lados de la frontera.

    El lado bajo usa ``p ~ k m B^2`` y cae por debajo de ``M``, donde el
    Teorema 1 fuerza ``t1 = 0``.  El lado alto usa ``p ~ k M`` y es el unico
    regimen en que ``p0 = 1`` convive con ``t1 >= 1``.
    """
    filas = []
    for w in (8, 12, 16, 20, 24, 27, 32):
        B = 1 << w
        for m in (4, 8, 10, 11, 16, 22, 32):
            if B ** m <= max(M_EXTERNO, 3):
                continue
            bases = [k * m * B * B for k in (1, 2, 4, 8)]
            if w in (8, 16, 24, 32) and m in (8, 16, 22, 32):
                bases += [k * M_EXTERNO for k in (1, 2)]
            for base in bases:
                if base >= B ** m:
                    continue
                p = _primo_cong(B, max(base, 3), base + 40000 * B, 1)
                if p is None or p >= B ** m:
                    continue
                per = fr.perfil(p, w, m)
                a = ancla(p, w, m)
                if per is None or per["t_single"] is None or a is None:
                    continue
                fac = [f for f in per["por_k0"] if f["factible"]]
                picos = [f["pico"] for f in fac]
                filas.append({
                    "w": w,
                    "m": m,
                    "p_bits": p.bit_length(),
                    "lado": "p<=M" if p <= M_EXTERNO else "p>M",
                    "p0_es_uno": a["p0"] == 1,
                    "t1": a["t1"],
                    "desfase": per["desfase"],
                    "monotona": all(picos[i + 1] <= picos[i]
                                    for i in range(len(picos) - 1)),
                })
    return filas


def aleatorios():
    """Barrido pseudoaleatorio con semilla fija sobre ``p > M``."""
    rng = random.Random(SEMILLA_RANDOM)
    casos = 0
    violaciones = 0
    con_t1 = 0
    pico_por_encima = 0
    intentos = 0
    while casos < CASOS_RANDOM and intentos < 20000:
        intentos += 1
        w = rng.randint(6, 80)
        m = rng.randint(3, 24)
        B = 1 << w
        if B ** m <= M_EXTERNO:
            continue
        p = rng.randrange(M_EXTERNO, B ** m) | 1
        per = fr.perfil(p, w, m)
        if per is None or per["t_single"] is None:
            continue
        casos += 1
        if per["delta_ancla"] >= 1:
            con_t1 += 1
        fac = [f for f in per["por_k0"] if f["factible"]]
        d = [per["P0"] - f["pico"] for f in fac]
        if any(d[i + 1] < d[i] for i in range(len(d) - 1)):
            violaciones += 1
        if min(d) < 0:
            pico_por_encima += 1
    return {"casos": casos, "con_t1": con_t1, "violaciones": violaciones,
            "pico_por_encima_del_ancla": pico_por_encima}


def monotonia_malla():
    """La malla de ``H_ZK_PORT_26``, repetida aqui para el recuento total."""
    casos = 0
    violaciones = 0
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
                violaciones += 1
    return {"casos": casos, "violaciones": violaciones}


def construir_recibo():
    """Arma el recibo y lo sella con ``sha256``."""
    import hashlib
    fr_ = frontera()
    p0c = p0_casos()
    con = construidos()
    ale = aleatorios()
    mal = monotonia_malla()
    can = canonicos()
    viol = (ale["violaciones"] + mal["violaciones"]
            + sum(1 for c in con if not c["monotona"]))
    total = ale["casos"] + mal["casos"] + len(con)
    t1_construidos = sum(1 for c in con if c["t1"] >= 1)
    con_p0_uno = [c for c in con if c["p0_es_uno"]]
    con_p0_uno_viol = sum(1 for c in con_p0_uno if not c["monotona"])
    fallos_frontera = sum(f["fallos"] for f in fr_)
    m_bajo = sum(f["casos"] for f in fr_ if f["lado"] == "p<=M")
    m_alto = sum(f["casos"] for f in fr_ if f["lado"] == "p>M")
    t1_alto = sum(f["con_t1"] for f in fr_ if f["lado"] == "p>M")
    s0_bajo = sum(f["s0_igual_p0"] for f in fr_ if f["lado"] == "p<=M")
    uno_sin_t1 = [c for c in p0c if c["p0_es_uno"] and c["t1"] == 0]
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {"h-zk-port-24": _sha(RUTA_24),
                   "h-zk-port-26": _sha(RUTA_26)},
        "parte_a_frontera": {
            "enunciado": (
                "p <= M implica t1 = 0 para toda pareja (w, m): en el ancla "
                "Q' = floor(p/M) vale 0 o 1, de donde s_0 = p0 y el acarreo "
                "se anula. Corolario: t1 >= 1 exige p > M"),
            "filas": fr_,
            "casos_p_menor_igual_M": m_bajo,
            "casos_p_mayor_M": m_alto,
            "activaciones_p_mayor_M": t1_alto,
            "s0_igual_p0_en_lado_bajo": s0_bajo,
            "fallos": fallos_frontera,
            "veredicto": (
                "Frontera limpia: %d casos con p <= M y 0 activaciones de "
                "t1, frente a %d activaciones en %d casos con p > M. En el "
                "lado bajo s_0 = p0 en %d/%d casos, que es el mecanismo de "
                "la prueba. %d fallos."
                % (m_bajo, t1_alto, m_alto, s0_bajo, m_bajo,
                   fallos_frontera)),
        },
        "parte_b_p0": {
            "prediccion": (
                "p0 = p mod B decide la activacion de t1: con p0 = 1 "
                "(Goldilocks, BabyBear, KoalaBear) seria sistematica"),
            "casos": p0c,
            "con_p0_uno": sum(1 for c in p0c if c["p0_es_uno"]),
            "con_p0_uno_sin_t1": len(uno_sin_t1),
            "veredicto": (
                "Prediccion refutada: %d de los %d casos tienen p0 = 1 y "
                "sin embargo t1 = 0, incluidos BN254 en w=8 y w=16. "
                "Goldilocks, BabyBear y KoalaBear tienen p0 = 1 por "
                "construccion y t1 >= 1 les esta vedado por el Teorema 1, "
                "porque son primos de 31 a 64 bits frente a M de 254."
                % (len(uno_sin_t1), len(p0c))),
        },
        "parte_c_monotonia": {
            "prediccion": (
                "pico(k0) deja de ser no creciente cuando p0 = 1, lo que "
                "haria imprescindible el barrido completo O(m^3)"),
            "malla": mal,
            "construidos": len(con),
            "construidos_con_t1": t1_construidos,
            "construidos_p0_uno": len(con_p0_uno),
            "construidos_p0_uno_violaciones": con_p0_uno_viol,
            "aleatorios": ale,
            "casos_totales": total,
            "violaciones": viol,
            "veredicto": (
                "Sin contraejemplo: %d violaciones en %d casos, de ellos %d "
                "con p0 = 1 (%d violaciones) y %d aleatorios con p > M (%d "
                "violaciones). El pico no supera al ancla en ningun caso "
                "(%d al reves). El atajo O(m^2) sigue sin demostracion y "
                "sin contraejemplo; el certificador mantiene los m pliegues."
                % (viol, total, len(con_p0_uno), con_p0_uno_viol,
                   ale["casos"], ale["violaciones"],
                   ale["pico_por_encima_del_ancla"])),
        },
        "parte_e_canonicos": {
            "enunciado": (
                "La frontera p vs M se mide sobre las parejas (w, m) que se "
                "publican, en los dos carriles. BLS12-381 cruza p > M por un "
                "bit en su ancho canonico y en el de columnas, y Ed25519, "
                "secp256k1 y P-256 lo cruzan tambien en 86x3; en todos ellos "
                "el desfase es 0 por el ancla P0 = K_0 = c - t_1"),
            "filas": can,
            "p_mayor_M": sum(1 for c in can if c["lado"] == "p>M"),
            "con_t1": sum(1 for c in can if c["t1"] >= 1),
            "con_desfase": sum(1 for c in can if c["desfase"] != 0),
            "eco_coinciden": sum(1 for c in can if c.get("coincide_eco")),
            "eco_totales": sum(1 for c in can if c["via"] == "eco"),
            "veredicto": (
                "%d de %d parejas publicadas cruzan p > M con t1 >= 1 (%s) "
                "y las %d restantes cumplen p <= M con t1 = 0. El desfase es "
                "0 en las %d: el ancla coincide con el optimo exacto, luego "
                "el t_min publicado no depende de la eleccion del pliegue. "
                "El t_min de ECO se reproduce en %d/%d de sus cuerpos."
                % (sum(1 for c in can if c["lado"] == "p>M"),
                   len(can),
                   ", ".join("%s %dx%d t1=%d"
                             % (c["nombre"], c["w"], c["m"], c["t1"])
                             for c in can if c["t1"] >= 1),
                   sum(1 for c in can if c["lado"] == "p<=M"),
                   len(can),
                   sum(1 for c in can if c.get("coincide_eco")),
                   sum(1 for c in can if c["via"] == "eco"))),
        },
        "parte_d_veredicto": (
            "H_ZK_PORT_33 sustituye la hipotesis del residuo por un teorema: "
            "la activacion de t1 esta gobernada por la frontera p > M, no "
            "por p0. BN254 con p0 = 1 y t1 = 0 frente a BLS12-381 con "
            "p0 = 1 y t1 >= 1 lo aisla, y los primos NTT de 31 a 64 bits no "
            "pueden activarlo nunca con M de 254 bits. La ruptura de "
            "monotonia predicha no existe en %d casos, de modo que el atajo "
            "O(m^2) queda como conjetura abierta y el certificador de "
            "H_ZK_PORT_26 conserva el barrido completo como via exacta. "
            "El ancla es sound, no optima: el criterio sobre P0 no falla en "
            "0 de 312 casos del barrido ni en 0 de 26 pliegues, y el desfase "
            "medido es 1 en 57 de 312 casos con cota 1. No se afirma "
            "optimalidad universal del ancla. Freno de difusion activo: sin "
            "push, sin publicacion y sin deposito; DOI pendiente." % total),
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
    a = recibo["parte_a_frontera"]
    lineas = ["H_ZK_PORT_33  sha256=%s" % recibo["sha256"][:16]]
    lineas.append("  frontera p vs M:")
    for f in a["filas"]:
        lineas.append("    %-10s %-5s bits=%3d casos=%3d con_t1=%3d "
                      "s0=p0:%3d  fallos=%d"
                      % (f["nombre"], f["lado"], f["bits"], f["casos"],
                         f["con_t1"], f["s0_igual_p0"], f["fallos"]))
    lineas.append("  p0 = 1:  nombre      bits   w   m    p0    s0"
                  "                     t1  lado   desfase")
    for c in recibo["parte_b_p0"]["casos"]:
        lineas.append("    %-12s %3d %3d %3d  %5d  %-22s %3d  %-4s %s"
                      % (c["nombre"], c["bits"], c["w"], c["m"], c["p0"],
                         "p0" if c["s0_igual_p0"] else str(c["s0"])[:22],
                         c["t1"], c["lado"], c["desfase"]))
    c = recibo["parte_c_monotonia"]
    e = recibo["parte_e_canonicos"]
    lineas.append("  parejas publicadas:  via        cuerpo      w   m"
                  "  lado  t1  t_min  desfase")
    for fila in e["filas"]:
        tm = str(fila["t_min"]) if fila["via"] == "eco" else "-"
        lineas.append("    %-10s %-11s %3d %3d  %-4s %2d %5s %8d"
                      % (fila["via"], fila["nombre"], fila["w"], fila["m"],
                         fila["lado"], fila["t1"], tm, fila["desfase"]))
    lineas.append("  monotonia: malla=%d construidos=%d aleatorios=%d "
                  "total=%d violaciones=%d"
                  % (c["malla"]["casos"], c["construidos"],
                     c["aleatorios"]["casos"], c["casos_totales"],
                     c["violaciones"]))
    lineas.append("             con p0=1: %d (violaciones %d), "
                  "aleatorios con t1: %d"
                  % (c["construidos_p0_uno"],
                     c["construidos_p0_uno_violaciones"],
                     c["aleatorios"]["con_t1"]))
    return "\n".join(lineas)


def verificar_recibo(recibo, rapido=False):
    """Recomputa y verifica el recibo."""
    fallos = []
    if recibo.get("esquema") != ESQUEMA:
        fallos.append("esquema")
    if recibo.get("version") != VERSION:
        fallos.append("version")
    if recibo.get("refina", {}).get("h-zk-port-24") != _sha(RUTA_24):
        fallos.append("refina: sha de H_ZK_PORT_24")
    if recibo.get("refina", {}).get("h-zk-port-26") != _sha(RUTA_26):
        fallos.append("refina: sha de H_ZK_PORT_26")
    a = recibo.get("parte_a_frontera", {})
    if a.get("fallos") != 0:
        fallos.append("A: frontera con fallos")
    for f in a.get("filas", []):
        if f["lado"] == "p<=M" and f["con_t1"] != 0:
            fallos.append("A: %s activa t1 con p<=M" % f["nombre"])
        if f["lado"] == "p<=M" and f["s0_igual_p0"] != f["casos"]:
            fallos.append("A: %s no tiene s_0 = p0" % f["nombre"])
    if a.get("casos_p_menor_igual_M", 0) <= 0:
        fallos.append("A: sin casos con p<=M")
    if a.get("activaciones_p_mayor_M", 0) <= 0:
        fallos.append("A: sin activaciones con p>M")
    b = recibo.get("parte_b_p0", {})
    if b.get("con_p0_uno_sin_t1", 0) <= 0:
        fallos.append("B: falta el contraejemplo de p0 = 1")
    for c in b.get("casos", []):
        if c["p0_es_uno"] and c["lado"] == "p<=M" and c["t1"] != 0:
            fallos.append("B: %s con p0=1 y p<=M activa t1" % c["nombre"])
        if c["s0_igual_p0"] != (c["lado"] == "p<=M"):
            fallos.append("B: s_0 = p0 mal en %s" % c["nombre"])
    c = recibo.get("parte_c_monotonia", {})
    if c.get("violaciones") != 0:
        fallos.append("C: monotonia violada")
    if c.get("casos_totales", 0) < 500:
        fallos.append("C: muestra insuficiente")
    if c.get("construidos_p0_uno", 0) <= 0:
        fallos.append("C: sin casos construidos con p0 = 1")
    if c.get("aleatorios", {}).get("con_t1", 0) <= 0:
        fallos.append("C: aleatorios sin t1")
    e = recibo.get("parte_e_canonicos", {})
    if len(e.get("filas", [])) != len(CANONICOS):
        fallos.append("E: faltan parejas canonicas")
    for c in e.get("filas", []):
        if c["lado"] == "p<=M" and c["t1"] != 0:
            fallos.append("E: %s %dx%d activa t1 con p<=M"
                          % (c["nombre"], c["w"], c["m"]))
        if c["desfase"] != 0:
            fallos.append("E: %s %dx%d con desfase"
                          % (c["nombre"], c["w"], c["m"]))
        if c["via"] == "eco" and not c.get("coincide_eco"):
            fallos.append("E: %s no reproduce el t_min de ECO" % c["nombre"])
    if e.get("con_desfase") != 0:
        fallos.append("E: desfase en parejas publicadas")
    if e.get("p_mayor_M", 0) <= 0 or e.get("con_t1", 0) <= 0:
        fallos.append("E: sin cruces de la frontera")
    if e.get("eco_coinciden") != e.get("eco_totales"):
        fallos.append("E: deriva con el recibo de ECO")
    veredicto_d = recibo.get("parte_d_veredicto", "").lower()
    negacion = "no se afirma optimalidad universal"
    if negacion not in veredicto_d:
        fallos.append("D: falta la aclaracion de optimalidad")
    elif "universal" in veredicto_d.replace(negacion, ""):
        fallos.append("D: afirma optimalidad universal")
    if "freno" not in veredicto_d:
        fallos.append("D: falta el freno de difusion")
    if not rapido:
        real = construir_recibo()
        if real["sha256"] != recibo.get("sha256"):
            fallos.append("sha256 no reproduce")
    return fallos


def main():
    ap = argparse.ArgumentParser(
        description="H_ZK_PORT_33: frontera p vs M del acarreo del ancla")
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
        print("RC 0: H_ZK_PORT_33 valido en memoria")
        return 0
    with open(RUTA_RECIBO, encoding="utf-8") as fh:
        recibo = json.load(fh)
    fallos = verificar_recibo(recibo)
    if fallos:
        for f in fallos:
            print("FALLA:", f, file=sys.stderr)
        return 1
    print("RC 0: H_ZK_PORT_33 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
