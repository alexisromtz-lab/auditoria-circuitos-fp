#!/usr/bin/env python3
"""H_ZK_PORT_21: frontera ``m in {4,5}`` y condicion de no-desfase.

Refina ``H_ZK_PORT_20``.  Fija el alcance real del desfase, demuestra dos
teoremas sobre el ancla ``k0 = 0`` y certifica por enumeracion exhaustiva
los casos de ``m = 4`` y ``m = 5`` en los que el desfase si ocurre.

Correccion 1 (alcance del desfase).  ``H_ZK_PORT_20`` barrio 3 primos por
12 anchos y concluyo que el desfase vivia solo en Ed25519 con ``m = 4``.
El barrido de 312 casos (9 primos por 37 anchos) muestra que el desfase es
generico, no exotico: 57 casos repartidos en ``m = 3, 4, 5`` (Ed25519
20/36, secp256k1 20/36, P-256 13/36, BLS12-381 3/36, M131 1/36; BN254 y
los Mersenne 89/107/127 no lo presentan en ningun ancho).  El "primo de
132 bits" de los informes previos es ``M131 = 2^131 - 1``, que tiene 131
bits, con ``w = 64`` y ``m = 4``: ``t_single = 2`` frente a ``t_ancla = 3``.

Correccion 2 (coste de la enumeracion).  El cubo completo no es inviable
en ``m = 4, 5``: ``4^7 = 16384`` y ``4^9 = 262144`` se recorren en menos de
cuatro segundos con enteros exactos, de modo que la bateria se certifica de
forma exhaustiva y no solo sobre la familia de pares.

Teorema 1 (criterio exacto).  Con ``K_max(t) = t m L`` exacto (lema de
``H_ZK_PORT_20``), el umbral de un pliegue de un solo limb en ``k0`` es
``t(k0) = ceil(pico(k0) / (m L))`` con ``pico(k0) = max_k K_k``.  Luego

    t_single = min_{k0} ceil(pico(k0) / (m L)).

La referencia del criterio es el pico real del ancla, ``P0 = pico(0) = K_0``,
no ``c = p // B``: por el Teorema 3 de ``H_ZK_PORT_24``,
``K_0 = c - t1`` con ``t1 = (s_0 - p0)/B >= 0`` el acarreo bajo del ancla.
Con ``t_ancla = ceil(P0 / (m L))``, ``delta_P = P0 - (t_ancla - 1) m L``
(en ``(0, m L]``) y ``Delta_P(k0) = P0 - pico(k0)``, el ancla ``k0 = 0`` es
optima si y solo si

    delta_P <= Delta_P_max,   Delta_P_max = max_{k0 >= 1} Delta_P(k0),

y no hace falta buscar testigos: se evalua en ``O(m^2)``.

La equivalencia exige ``t_ancla >= 2``: si ``P0 < m L`` entonces ``t = 1`` en
todas las posiciones, el umbral no puede bajar y ``desfase = 0`` aunque
``delta_P <= Delta_P_max``.  La saturacion en ``t = 1`` se declara aparte y
se verifica como ``desfase = 0``; no es una excepcion del criterio sino del
piso ``max(1, .)`` de la caja.

Correccion 3 (referencia del criterio).  La version 1.0.0 de este recibo
enuncio el criterio sobre ``c``, suponiendo ``pico(0) = c``.  Vale solo si
``t1 = 0``; con ``t1 >= 1`` los dos criterios discrepan.  En el barrido y el
corpus de 1.0.0 se tenia ``t1 = 0`` en todos los casos medidos, por lo que
sus veredictos se mantienen, pero el enunciado general era falso.  Aqui el
criterio se refiere a ``P0`` y los campos ``delta_c`` y ``delta_max_c``
conservan la forma antigua para dejar constancia de la diferencia.

Teorema 2 (cota del dano).  Todo pliegue factible cumple

    Delta(k0) = c - pico(k0) <= m L + 1.

Prueba.  Por la recursion de filas,
``K_{k0} = (K_{k0-1} - (Q'M)_{k0} - R'_{k0} + p) / B``, y una fila factible
tiene ``K_{k0-1} >= -(m L + 1)`` (piso de la caja).  Ademas
``(Q'M)_{k0} <= m (B-1)^2`` (a lo sumo ``m`` terminos, cada uno acotado por
``(B-1)^2``) y ``R'_{k0} <= B-1``.  Entonces

    K_{k0} >= (p - (m L + 1)(B - 1) - (B - 1) - (m L + 1)) / B
           = (p - (m L + 1) B) / B >= c - (m L + 1),

pues ``(m L + 1)(L + 1) = (m L + 1) B`` y ``p / B >= c``.  Como
``pico(k0) >= K_{k0}``, se sigue ``Delta(k0) <= m L + 1``.  El Teorema 4 de
``H_ZK_PORT_24`` afila esto a ``Delta(k0) <= m L``.

Corolario 3.  ``desfase = t_ancla - t_single <= 1`` para todo pliegue
factible; la prueba esta en el Corolario 5 de ``H_ZK_PORT_24`` y no depende
de ``delta``.  La version 1.0.0 solo alcanzaba ``<= 2``, y ``<= 1`` bajo
``delta >= 2``.  Anclar en ``k0 = 0`` nunca subestima ``t``: es cota
superior exacta salvo una unidad, y en el corpus medido sobreestima a lo
sumo ``1``.

El adversario ``delta = c mod (m L) = 1`` se construye por congruencia: con
``c = 1 + j (m L)`` y ``p = c B + s`` se tiene ``delta = 1`` para todo
``s in [0, B)``, de modo que el borde del Teorema 2 se puede muestrear sin
buscar primos.  Ese borde es justo el regimen donde ``t1`` deja de anularse
y el criterio antiguo falla.

Solo biblioteca estandar, aritmetica entera exacta, cero ``float``.
"""

import argparse
import itertools
import json
import sys

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c3_anatomia as ant

RAIZ = "auditoria-circuitos-fp"
ESQUEMA = RAIZ + "/h-zk-port-21"
VERSION = "1.1.0"
RUTA_RECIBO = "RECIBO_PORTABILIDAD_FF_C3_FRONTERA_M4.json"
RUTA_20 = "RECIBO_PORTABILIDAD_FF_C3_ANATOMIA.json"
SHA_20 = ("3426980dba2658981cd791d417bd09448d6fab11"
          "dfe2a40b5f71bf2579c01bdc")

M_EXTERNO = ant.M_EXTERNO
BN254 = lote.BN254
BLS12_381 = lote.BLS12_381
ED25519 = 2 ** 255 - 19
M131 = 2 ** 131 - 1
SECP256K1 = 2 ** 256 - 2 ** 32 - 977
P256 = 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1
M89 = 2 ** 89 - 1
M107 = 2 ** 107 - 1
M127 = 2 ** 127 - 1

PRIMOS_BARRIDO = (
    ("Ed25519", ED25519),
    ("secp256k1", SECP256K1),
    ("P-256", P256),
    ("BN254", BN254),
    ("BLS12-381", BLS12_381),
    ("M131", M131),
    ("M127", M127),
    ("M107", M107),
    ("M89", M89),
)

ANCHOS_BARRIDO = tuple(range(58, 86)) + (
    88, 94, 100, 107, 110, 120, 125, 126, 128)

PRESUPUESTO = 400000
CUBO_MAXIMO = 9


def m_de(w):
    """Numero de limbs para un valor de 256 bits."""
    return -(-lote.B_OBJETIVO // w)


def p_delta_1(w, m, salto=0, s=None):
    """Construye ``p`` con ``delta = c mod (m L) = 1`` por congruencia."""
    B = 1 << w
    mL = m * (B - 1)
    j = (1 << (255 - w)) // mL
    c = 1 + (j + salto) * mL
    s = (B - 1) if s is None else s
    return c * B + s


CASOS = (
    ("Ed25519", "w70", ED25519, 70, 4, "desfase"),
    ("Ed25519", "w76", ED25519, 76, 4, "desfase"),
    ("Ed25519", "w80", ED25519, 80, 4, "desfase"),
    ("Ed25519", "w_ff126", ED25519, 126, 3, "control"),
    ("secp256k1", "w71", SECP256K1, 71, 4, "desfase"),
    ("P-256", "w100", P256, 100, 3, "desfase"),
    ("BLS12-381", "w59", BLS12_381, 59, 5, "desfase"),
    ("M131", "w64", M131, 64, 4, "desfase"),
    ("BN254", "w64", BN254, 64, 4, "control"),
)

ADVERSARIOS = (
    ("adv70", 70, 4, 0),
    ("adv64", 64, 4, 0),
    ("adv59", 59, 5, 0),
)


def perfil(p, w, m):
    """Perfil exacto del pliegue unico: umbrales, residuo y caidas."""
    d = ant.pliegue_unico(p, w, m)
    B = 1 << w
    mL = m * (B - 1)
    c = p // B
    filas = d["filas"]
    ancla = filas[0]
    por_k0 = []
    for f in filas:
        fila = {"k0": f["k0"], "factible": f["factible"]}
        if f["factible"]:
            D = c - f["max_K"]
            fila["t"] = f["t"]
            fila["pico"] = f["max_K"]
            fila["delta_k0"] = D
            fila["delta_sobre_mL"] = "%d/%d" % (D, mL)
        por_k0.append(fila)
    factibles = [f for f in filas if f["factible"]]
    desplazadas = [f for f in factibles if f["k0"] >= 1]
    delta_max_c = (max(c - f["max_K"] for f in desplazadas)
                   if desplazadas else None)
    P0 = ancla["max_K"] if ancla["factible"] else None
    t_ancla = ancla["t"] if ancla["factible"] else None
    delta_P = (P0 - (t_ancla - 1) * mL) if P0 is not None else None
    delta_P_max = (max(P0 - f["max_K"] for f in desplazadas)
                   if desplazadas and P0 is not None else None)
    return {
        "p": p,
        "w": w,
        "m": m,
        "c": c,
        "P0": P0,
        "m_L": mL,
        "delta": c % mL,
        "delta_c": c % mL,
        "delta_ancla": (c - P0) if P0 is not None else None,
        "delta_P": delta_P,
        "delta_P_max": delta_P_max,
        "t_ancla": t_ancla,
        "t_single": d["t_single"],
        "k0_optimo": d["k0_optimo"],
        "desfase": ((t_ancla - d["t_single"])
                    if t_ancla is not None else None),
        "delta_max": delta_max_c,
        "delta_max_c": delta_max_c,
        "criterio_c": (None if delta_max_c is None
                       else (c % mL) <= delta_max_c),
        "criterio": (None if delta_P_max is None
                     else delta_P <= delta_P_max),
        "por_k0": por_k0,
    }


def corpus():
    """Perfiles de los casos declarados, con su rol."""
    filas = []
    for nombre, etiqueta, p, w, m, rol in CASOS:
        per = perfil(p, w, m)
        per["nombre"] = nombre
        per["etiqueta"] = etiqueta
        per["rol"] = rol
        filas.append(per)
    return filas


def barrido():
    """Barrido 9 primos por 37 anchos: donde aparece el desfase."""
    por_primo = {n: {"casos": 0, "con_desfase": 0} for n, _ in PRIMOS_BARRIDO}
    por_m = {}
    casos = 0
    con_desfase = 0
    desfases = set()
    for nombre, p in PRIMOS_BARRIDO:
        for w in ANCHOS_BARRIDO:
            if w >= p.bit_length():
                continue
            m = m_de(w)
            if m < 3:
                continue
            if (1 << w) ** m <= p:
                continue
            per = perfil(p, w, m)
            if per["t_single"] is None or per["t_ancla"] is None:
                continue
            casos += 1
            por_primo[nombre]["casos"] += 1
            ranura = por_m.setdefault(m, {"casos": 0, "con_desfase": 0})
            ranura["casos"] += 1
            desfases.add(per["desfase"])
            if per["desfase"] > 0:
                con_desfase += 1
                por_primo[nombre]["con_desfase"] += 1
                ranura["con_desfase"] += 1
    return {
        "primos": [n for n, _ in PRIMOS_BARRIDO],
        "anchos": len(ANCHOS_BARRIDO),
        "casos": casos,
        "con_desfase": con_desfase,
        "por_primo": por_primo,
        "por_m": {str(k): por_m[k] for k in sorted(por_m)},
        "desfases_observados": sorted(desfases),
    }


def teoremas(corpus_filas):
    """Verifica Teorema 1, Teorema 2 y Corolario 3 sobre el corpus."""
    ver_t2 = 0
    viol_t2 = 0
    ver_t1 = 0
    fallos_t1 = 0
    ver_sat = 0
    fallos_sat = 0
    fallos_c = 0
    margen_num = 0
    margen_den = 1
    for per in corpus_filas:
        mL = per["m_L"]
        for fila in per["por_k0"]:
            if not fila["factible"] or fila["k0"] == 0:
                continue
            D = fila["delta_k0"]
            ver_t2 += 1
            if D > mL + 1:
                viol_t2 += 1
            if D * margen_den > margen_num * mL:
                margen_num, margen_den = D, mL
        if per["delta_max"] is None:
            continue
        if per["t_ancla"] >= 2:
            ver_t1 += 1
            esperado = per["delta_P"] <= per["delta_P_max"]
            if esperado != per["criterio"]:
                fallos_t1 += 1
            if esperado != (per["desfase"] > 0):
                fallos_t1 += 1
            if per["criterio_c"] != (per["desfase"] > 0):
                fallos_c += 1
        else:
            ver_sat += 1
            if per["desfase"] != 0:
                fallos_sat += 1
    return {
        "teorema_1": {
            "enunciado": (
                "con t_ancla >= 2: t_single = min_k0 ceil(pico(k0)/(m L)) y "
                "el ancla k0=0 es optima si y solo si delta_P <= Delta_P_max, "
                "con delta_P y Delta_P referidos a P0 = K_0"),
            "fallos_criterio_sobre_c": fallos_c,
            "nota": (
                "fallos_criterio_sobre_c cuenta las discrepancias de la "
                "referencia antigua (c) frente al desfase observado"),
            "hipotesis": "t_ancla >= 2 (sin saturacion en t=1)",
            "casos": ver_t1,
            "casos_saturados": ver_sat,
            "fallos": fallos_t1,
            "fallos_saturados": fallos_sat,
            "saturados_sin_desfase": fallos_sat == 0,
        },
        "teorema_2": {
            "enunciado": "Delta(k0) = c - pico(k0) <= m L + 1 "
                         "(afilado a m L en H_ZK_PORT_24)",
            "prueba": (
                "K_{k0} >= (p - (m L + 1) B)/B >= c - (m L + 1) usando el "
                "piso K_{k0-1} >= -(m L + 1), (Q'M)_{k0} <= m (B-1)^2 y "
                "R'_{k0} <= B-1"),
            "pliegues_verificados": ver_t2,
            "violaciones": viol_t2,
            "margen_maximo": "%d/%d" % (margen_num, margen_den),
        },
        "corolario_3": {
            "enunciado": ("desfase <= 1 para todo pliegue factible "
                          "(prueba en H_ZK_PORT_24, Corolario 5); la "
                          "version 1.0.0 solo probaba <= 2, y <= 1 bajo "
                          "delta >= 2"),
            "desfase_maximo_observado": max(
                per["desfase"] for per in corpus_filas
                if per["desfase"] is not None),
            "violaciones_dos": sum(1 for per in corpus_filas
                                   if (per["desfase"] or 0) > 2),
            "violaciones_uno": sum(
                1 for per in corpus_filas
                if (per["desfase"] or 0) > 1 and per["delta"] >= 2),
        },
    }


def adversario_delta_1():
    """Muestrea el borde ``delta = 1`` construyendo ``p`` por congruencia."""
    filas = []
    for nombre, w, m, salto in ADVERSARIOS:
        p = p_delta_1(w, m, salto)
        per = perfil(p, w, m)
        filas.append({
            "nombre": nombre,
            "w": w,
            "m": m,
            "salto": salto,
            "p": p,
            "delta": per["delta"],
            "delta_c": per["delta_c"],
            "delta_P": per["delta_P"],
            "delta_ancla": per["delta_ancla"],
            "P0": per["P0"],
            "delta_P_max": per["delta_P_max"],
            "criterio": per["criterio"],
            "criterio_c": per["criterio_c"],
            "t_ancla": per["t_ancla"],
            "t_single": per["t_single"],
            "desfase": per["desfase"],
            "delta_max": per["delta_max"],
        })
    return filas


def _dominio(p, w, m, ts):
    """Cubo ``{-2..1}^n`` ampliado al intervalo certificado en ``t_ref``."""
    n = 2 * m - 1
    if n > CUBO_MAXIMO:
        return None
    t_ref = max(1, ts - 1)
    info = ant.intervalo_filas(p, w, m, t_ref)
    lo = [-2] * n
    hi = [1] * n
    cubre = True
    for f in info["filas"]:
        if f["forzado_cero"]:
            continue
        if f["u_min"] < -2 or f["u_max"] > 1:
            cubre = False
        lo[f["k"]] = min(lo[f["k"]], f["u_min"])
        hi[f["k"]] = max(hi[f["k"]], f["u_max"])
    total = 1
    for k in range(n):
        total *= hi[k] - lo[k] + 1
    return {"t_ref": t_ref, "lo": lo, "hi": hi, "cubre": cubre,
            "dominio": total, "activas": len(info["activas"])}


def _pares(p, w, m, k0_opt):
    """Familia declarada: ``u_k0 = -1`` y ``u_k1 in {-2,-1,+1}``, ``k1<k0``."""
    n = 2 * m - 1
    mejor = None
    probados = 0
    for k0, k1 in itertools.permutations(range(m), 2):
        if k1 >= k0:
            continue
        for v in (-2, -1, 1):
            u = [0] * n
            u[k0] = -1
            u[k1] = v
            res = ant.resolver(p, w, m, u)
            probados += 1
            if res is None:
                continue
            if mejor is None or res["t"] < mejor:
                mejor = res["t"]
    return {"probados": probados, "min_t": mejor}


def bateria(p, w, m, presupuesto=PRESUPUESTO):
    """Enumera el cubo completo y la familia de pares frente a ``t_single``."""
    d = ant.pliegue_unico(p, w, m)
    ts = d["t_single"]
    dom = _dominio(p, w, m, ts)
    salida = {"t_single": ts, "k0_optimo": d["k0_optimo"]}
    if dom is None:
        salida["cubo"] = {"omitido": True, "motivo": "2m-1 > %d" % CUBO_MAXIMO}
        salida["min_cubo"] = None
    elif ts <= 1:
        salida["cubo"] = {"omitido": True, "motivo": "t_single=1: sin margen"}
        salida["min_cubo"] = ts
    elif dom["dominio"] > presupuesto:
        salida["cubo"] = {"omitido": True, "motivo": "presupuesto",
                          "dominio": dom["dominio"]}
        salida["min_cubo"] = None
    else:
        mejor = ts
        factibles = 0
        cotas_k = [range(dom["lo"][k], dom["hi"][k] + 1)
                   for k in range(2 * m - 1)]
        for combo in itertools.product(*cotas_k):
            res = ant.resolver(p, w, m, list(combo))
            if res is None:
                continue
            factibles += 1
            if res["t"] < mejor:
                mejor = res["t"]
        salida["cubo"] = {
            "omitido": False,
            "dominio": dom["dominio"],
            "factibles": factibles,
            "cubre": dom["cubre"],
            "activas": dom["activas"],
        }
        salida["min_cubo"] = mejor
    salida["pares"] = _pares(p, w, m, d["k0_optimo"])
    salida["mejora"] = (None if salida["min_cubo"] is None
                        else salida["min_cubo"] < ts)
    return salida


def _sha20():
    with open(RUTA_20, encoding="utf-8") as fh:
        return json.load(fh)["sha256"]


def construir_recibo():
    """Arma el recibo completo y lo sella con ``sha256``."""
    filas = corpus()
    filas_b = barrido()
    teo = teoremas(filas)
    adv = adversario_delta_1()
    bat = []
    for nombre, etiqueta, p, w, m, rol in CASOS:
        b = bateria(p, w, m)
        b["nombre"] = nombre
        b["etiqueta"] = etiqueta
        b["w"] = w
        b["m"] = m
        b["rol"] = rol
        bat.append(b)
    con_desfase = [f for f in filas if f["desfase"]]
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {"esquema": RAIZ + "/h-zk-port-20", "sha256": _sha20()},
        "parte_a_alcance": {
            "barrido": filas_b,
            "corpus": filas,
            "correccion": (
                "H_ZK_PORT_20 acoto el desfase a Ed25519 con m=4 sobre un "
                "barrido de 3 primos; el barrido de %d casos (9 primos) lo "
                "halla en m=3, m=4 y m=5, de modo que es generico. El "
                "'primo de 132 bits' es M131 = 2^131-1 (131 bits), w=64, "
                "m=4." % filas_b["casos"]),
            "veredicto": (
                "El desfase es generico (%d de %d casos barridos) y no es "
                "exclusivo de m=4 ni de Ed25519; el corpus declara %d casos "
                "con desfase y %d controles."
                % (filas_b["con_desfase"], filas_b["casos"],
                   len(con_desfase), len(filas) - len(con_desfase))),
        },
        "parte_b_teoremas": {
            **teo,
            "veredicto": (
                "Teorema 1 sin fallos (%d casos con t_ancla >= 2; %d casos "
                "saturados en t=1, todos sin desfase): el criterio "
                "delta_P vs Delta_P_max, referido a P0 = K_0, decide el "
                "desfase en O(m^2) sin buscar testigos. La referencia "
                "antigua (c) discrepa en %d casos. "
                "Teorema 2 sin violaciones (%d pliegues): Delta <= m L + 1, "
                "margen maximo %s de m L."
                % (teo["teorema_1"]["casos"],
                   teo["teorema_1"]["casos_saturados"],
                   teo["teorema_1"]["fallos_criterio_sobre_c"],
                   teo["teorema_2"]["pliegues_verificados"],
                   teo["teorema_2"]["margen_maximo"])),
        },
        "parte_c_adversario_delta_1": {
            "construccion": (
                "c = 1 + j (m L), p = c B + (B-1): delta = 1 para todo j"),
            "casos": adv,
            "veredicto": (
                "En el borde delta=1 el desfase medido es %s: la cota del "
                "Corolario 3 se cumple y no se alcanza. La muestra de "
                "adversarios de esta parte usa s = B-1 y solo alcanza "
                "t1 = c - P0 en %s; con s mas pequeno (H_ZK_PORT_24) se "
                "alcanza t1 >= 1, que es el unico regimen donde el criterio "
                "de 1.0.0 fallaba y el de 1.1.0 no."
                % (sorted({str(a["desfase"]) for a in adv}),
                   sorted({str(a["delta_ancla"]) for a in adv}))),
        },
        "parte_d_bateria_multipliegue": {
            "casos": bat,
            "mejoras": sum(1 for b in bat if b["mejora"]),
            "vectores": sum(b["cubo"].get("dominio", 0) for b in bat),
            "factibles": sum(b["cubo"].get("factibles", 0) for b in bat),
            "veredicto": (
                "Bateria exhaustiva sobre 4^(2m-1) en m=3,4,5: %d vectores "
                "y %d factibles, sin multi-pliegue que baje de t_single."
                % (sum(b["cubo"].get("dominio", 0) for b in bat),
                   sum(b["cubo"].get("factibles", 0) for b in bat))),
        },
        "parte_e_veredicto": (
            "H_ZK_PORT_21 (v1.1.0) refina H_ZK_PORT_20: el desfase es "
            "generico (57/312, en m=3,4,5), el criterio delta_P <= "
            "Delta_P_max, referido a P0 = K_0, lo decide exactamente, y la "
            "caida del pico nunca pasa de m L + 1 (afilada a m L por "
            "H_ZK_PORT_24). Anclar en k0=0 sobreestima t en a lo sumo 1 en "
            "todo el corpus y, por el Corolario 5 de H_ZK_PORT_24, en a lo "
            "sumo 1 siempre. La bateria exhaustiva en m=4 y m=5 no halla "
            "multi-pliegue ganador. La v1.0.0 enunciaba el criterio sobre "
            "c = p // B, lo que solo vale cuando el acarreo bajo del ancla "
            "t1 se anula."),
        "sha256": "",
    }
    canon = json.dumps(recibo, sort_keys=True, ensure_ascii=True,
                       separators=(",", ":"))
    import hashlib
    recibo["sha256"] = hashlib.sha256(canon.encode("ascii")).hexdigest()
    return recibo


def _tabla(recibo):
    lineas = []
    lineas.append("H_ZK_PORT_21  sha256=%s" % recibo["sha256"][:16])
    lineas.append("refina H_ZK_PORT_20 sha256=%s"
                  % recibo["refina"]["sha256"])
    b = recibo["parte_a_alcance"]["barrido"]
    lineas.append("  barrido: %d casos, %d con desfase, desfases %s"
                  % (b["casos"], b["con_desfase"],
                     b["desfases_observados"]))
    lineas.append("  por m: " + "  ".join(
        "m=%s %d/%d" % (k, v["con_desfase"], v["casos"])
        for k, v in b["por_m"].items()))
    lineas.append("")
    lineas.append("  corpus      caso         w   m   delta  t_ancla"
                  "  t_single  desfase  Delta_max")
    for f in recibo["parte_a_alcance"]["corpus"]:
        dm = "None" if f["delta_max"] is None else str(f["delta_max"])
        lineas.append("  %-11s %-10s %3d %3d  %6s  %s  %s  %s  %s"
                      % (f["nombre"], f["etiqueta"], f["w"], f["m"],
                         f["delta"], f["t_ancla"], f["t_single"],
                         f["desfase"], dm[:18]))
    lineas.append("")
    t = recibo["parte_b_teoremas"]
    lineas.append("  T1 casos=%d fallos=%d | T2 pliegues=%d viol=%d "
                  "margen=%s | desfase_max=%d"
                  % (t["teorema_1"]["casos"], t["teorema_1"]["fallos"],
                     t["teorema_2"]["pliegues_verificados"],
                     t["teorema_2"]["violaciones"],
                     t["teorema_2"]["margen_maximo"],
                     t["corolario_3"]["desfase_maximo_observado"]))
    lineas.append("")
    lineas.append("  bateria     caso         cubo      factibles  min_cubo"
                  "      mejora")
    for b2 in recibo["parte_d_bateria_multipliegue"]["casos"]:
        lineas.append("  %-11s %-10s %8s  %8s  %s  %s"
                      % (b2["nombre"], b2["etiqueta"],
                         b2["cubo"].get("dominio", "-"),
                         b2["cubo"].get("factibles", "-"),
                         str(b2["min_cubo"])[:14], b2["mejora"]))
    lineas.append("")
    lineas.append("  adv delta=1: " + "  ".join(
        "%s desfase=%s" % (a["nombre"], a["desfase"])
        for a in recibo["parte_c_adversario_delta_1"]["casos"]))
    return "\n".join(lineas)


def verificar_recibo(recibo, rapido=False):
    """Recomputa y verifica el recibo."""
    fallos = []
    if recibo.get("esquema") != ESQUEMA:
        fallos.append("esquema")
    if recibo.get("version") != VERSION:
        fallos.append("version")
    if recibo.get("refina", {}).get("sha256") != SHA_20:
        fallos.append("refina: sha de H_ZK_PORT_20")
    if _sha20() != SHA_20:
        fallos.append("H_ZK_PORT_20 en disco no es el declarado")
    a = recibo.get("parte_a_alcance", {})
    bar = a.get("barrido", {})
    if bar.get("con_desfase", 0) <= 0:
        fallos.append("A: barrido sin desfase")
    if set(bar.get("desfases_observados", [])) != {0, 1}:
        fallos.append("A: desfases observados fuera de {0,1}")
    if set(bar.get("por_m", {})) < {"3", "4", "5"}:
        fallos.append("A: el barrido no cubre m=3,4,5")
    for f in a.get("corpus", []):
        if f["rol"] == "desfase" and not f["desfase"]:
            fallos.append("A: caso declarado sin desfase %s/%s"
                          % (f["nombre"], f["etiqueta"]))
        if f["rol"] == "control" and f["desfase"]:
            fallos.append("A: control con desfase %s/%s"
                          % (f["nombre"], f["etiqueta"]))
        if f["t_single"] is not None and f["t_ancla"] is not None:
            if f["t_ancla"] < f["t_single"]:
                fallos.append("A: ancla menor que t_single %s" % f["nombre"])
    t = recibo.get("parte_b_teoremas", {})
    if t.get("teorema_1", {}).get("fallos") != 0:
        fallos.append("B: Teorema 1 con fallos")
    if t.get("teorema_1", {}).get("fallos_saturados") != 0:
        fallos.append("B: saturacion en t=1 con desfase")
    if t.get("teorema_2", {}).get("violaciones") != 0:
        fallos.append("B: Teorema 2 con violaciones")
    if t.get("corolario_3", {}).get("violaciones_dos") != 0:
        fallos.append("B: Corolario 3 (cota 2) violado")
    if t.get("corolario_3", {}).get("violaciones_uno") != 0:
        fallos.append("B: Corolario 3 (cota 1) violado")
    for fila in recibo.get("parte_c_adversario_delta_1", {}).get("casos", []):
        if fila.get("delta") != 1:
            fallos.append("C: delta distinto de 1 en %s" % fila.get("nombre"))
        if fila.get("desfase") is not None and fila["desfase"] > 1:
            fallos.append("C: desfase 2 alcanzado en %s" % fila.get("nombre"))
    d = recibo.get("parte_d_bateria_multipliegue", {})
    if d.get("mejoras") != 0:
        fallos.append("D: la bateria hallo una mejora")
    for b in d.get("casos", []):
        cubo = b.get("cubo", {})
        if cubo.get("omitido") is False and cubo.get("cubre") is False:
            fallos.append("D: cubo no cubre el intervalo en %s" % b["nombre"])
        if b.get("min_cubo") is not None and b["min_cubo"] < b["t_single"]:
            fallos.append("D: min del cubo bajo t_single en %s" % b["nombre"])
        pares = b.get("pares", {})
        if pares.get("min_t") is not None and pares["min_t"] < b["t_single"]:
            fallos.append("D: par multi-pliegue gano en %s" % b["nombre"])
    if not rapido:
        real = construir_recibo()
        if real["sha256"] != recibo.get("sha256"):
            fallos.append("sha256 no reproduce")
    return fallos


def main():
    ap = argparse.ArgumentParser(
        description="H_ZK_PORT_21: frontera m in {4,5} y no-desfase")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--emitir", action="store_true")
    g.add_argument("--check", action="store_true")
    g.add_argument("--tabla", action="store_true")
    g.add_argument("--rapido", action="store_true")
    args = ap.parse_args()
    if args.emitir:
        recibo = construir_recibo()
        with open(RUTA_RECIBO, "w", encoding="utf-8") as fh:
            json.dump(recibo, fh, sort_keys=True, indent=1,
                      ensure_ascii=True)
            fh.write("\n")
        print("escrito %s sha256=%s" % (RUTA_RECIBO, recibo["sha256"]))
        return 0
    if args.tabla:
        print(_tabla(construir_recibo()))
        return 0
    if args.rapido:
        recibo = construir_recibo()
        fallos = verificar_recibo(recibo, rapido=True)
        if fallos:
            for f in fallos:
                print("FALLA:", f, file=sys.stderr)
            return 1
        print("RC 0: H_ZK_PORT_21 valido en memoria (sha256 %s)"
              % recibo["sha256"][:16])
        return 0
    with open(RUTA_RECIBO, encoding="utf-8") as fh:
        recibo = json.load(fh)
    fallos = verificar_recibo(recibo)
    if fallos:
        for f in fallos:
            print("FALLA:", f, file=sys.stderr)
        return 1
    print("RC 0: H_ZK_PORT_21 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
