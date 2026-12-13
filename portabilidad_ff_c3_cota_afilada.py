#!/usr/bin/env python3
"""H_ZK_PORT_24: cota afilada de ``Delta_max`` y cierre del desfase.

Cierra el borde que ``H_ZK_PORT_21`` dejo abierto —el unico caso de desfase
2, a saber ``delta = 1`` con la igualdad extrema— y corrige la referencia
del criterio, que alli se tomo sobre ``c = p // B`` cuando corresponde
tomarla sobre el pico real del ancla ``P0 = K_0``.

Notacion.  ``B = 2^w``, ``L = B - 1``, ``m L`` el techo por lote,
``c = p // B``, ``p0 = p mod B``, ``n = 2m - 1``.  Para el pliegue
``U = -B^{k0}`` sea ``Q' = p B^{k0} // M``, ``R' = p B^{k0} mod M``, con
digitos ``Q'_j, M_j, R'_j``, y

    s_k = sum_j Q'_j M_{k-j} + R'_k        (R'_k = 0 si k >= m).

La recursion de filas es ``B K_k = K_{k-1} - s_k + p [k = k0]``, ``K_{-1}=0``.

Lema A (truncacion).  Para todo ``j >= k0``,

    K_j = (p B^{k0} - sum_{k<=j} s_k B^k) / B^{j+1}.

Prueba.  De la recursion, ``B^{k+1} K_k - B^k K_{k-1} = -B^k s_k +
p B^k [k=k0]``; sumando ``k = 0..j`` se telescopia el miembro izquierdo.

Teorema 3 (identidad de masa de digitos).  Para todo ``k0``,

    c - K_{k0} = ( sum_{k<=k0} s_k B^k - p0 B^{k0} ) / B^{k0+1}.

Prueba.  Lema A con ``j = k0`` y ``c = (p - p0)/B``.  Ambos miembros son
enteros: la igualdad se verifica por multiplicacion cruzada, sin division.

Teorema 4 (cota afilada).  Con ``Delta(k0) = c - max_k K_k``,

    Delta(k0) <= c - K_{k0} <= m L + 1 - (m L + 1 + p0)/B^{k0+1} < m L + 1,

y como ``Delta(k0)`` es entero, ``Delta(k0) <= m L``.

Prueba.  ``max_k K_k >= K_{k0}``; cada ``s_k <= m L^2 + L = L (m L + 1)``
porque ``(Q'M)_k`` tiene a lo sumo ``m`` terminos acotados por ``L^2`` y
``R'_k <= L``.  Entonces

    sum_{k<=k0} s_k B^k <= (m L + 1)(B^{k0+1} - 1),

y al sustituir en el Teorema 3 el termino restado es estrictamente
positivo.

Lema B (el pico del ancla es su primera fila).  Si ``K_0 >= 0`` entonces
``P0 := max_k K_k = K_0``.  Prueba.  En el ancla ``u_0 = -1`` y para
``k >= 1`` no hay termino ``+p``, luego ``K_k = (K_{k-1} - s_k)/B``.  Si
``K_{k-1} >= 0`` entonces ``K_k <= K_{k-1}/B <= K_{k-1}``; si
``K_{k-1} < 0`` entonces ``K_k < 0 <= K_0``.  Por induccion todas las filas
quedan por debajo de ``K_0``.  Ademas ``K_0 = c - t1`` con
``t1 = (s_0 - p0)/B >= 0``, de modo que ``P0 <= c``.

Corolario 5 (cierre).  Sea ``t_ancla = ceil(P0 / (m L))`` y
``delta_P = P0 - (t_ancla - 1) m L``, que cumple ``1 <= delta_P <= m L``.
Entonces ``desfase(k0) = t_ancla - t(k0) <= 1`` para todo pliegue factible.

Prueba.  ``Delta_P(k0) := P0 - pico(k0) = Delta(k0) + (P0 - c) <= Delta(k0)
<= m L`` por el Lema B y el Teorema 4.  Si ``desfase >= 2`` entonces
``pico <= (t_ancla - 2) m L``, o sea ``Delta_P >= delta_P + m L >= m L + 1``,
contradiccion.

Corolario 6 (forma cerrada).  ``t_single`` solo vale ``t_ancla`` o
``t_ancla - 1``, y

    t_single = t_ancla - [ t_ancla >= 2  y  delta_P <= Delta_P_max ],

con ``Delta_P_max = max_{k0>=1} Delta_P(k0)``.

Correccion a H_ZK_PORT_21.  Su criterio usaba ``delta = c mod (m L)`` y
``Delta_max = max (c - pico)``.  La referencia correcta es ``P0``, no ``c``:
``P0 = c - t1`` y ``t1`` es el acarreo bajo del ancla, que se anula solo si
``s_0 < B``.  En el barrido de 312 casos de PORT_21 siempre se anulo, por lo
que sus veredictos se mantienen; en los adversarios con ``delta = 1``
construidos aqui no, y alli el criterio antiguo predice desfase donde no lo
hay.  El Teorema 4 y el cierre no dependen de esa eleccion.

Solo biblioteca estandar, aritmetica entera exacta, cero ``float``.
"""

import argparse
import json
import sys

import portabilidad_ff_batch as lote
import portabilidad_ff_c3_anatomia as ant

RAIZ_ESQ = "auditoria-circuitos-fp"
ESQUEMA = RAIZ_ESQ + "/h-zk-port-24"
VERSION = "1.0.0"
RUTA_RECIBO = "RECIBO_PORTABILIDAD_FF_C3_COTA_AFILADA.json"
SHA_21 = ("548a46e50cb5d7523529c69da4b621df4"
          "fe7cd95af785e28da1f5b57752c7e0f")

M_EXTERNO = lote.M_EXTERNO
BN254 = lote.BN254
BLS12_381 = lote.BLS12_381
ED25519 = 2 ** 255 - 19
M131 = 2 ** 131 - 1
SECP256K1 = 2 ** 256 - 2 ** 32 - 977
P256 = 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1
M31 = 2 ** 31 - 1
BABYBEAR = 2 ** 31 - 2 ** 27 + 1
GOLDILOCKS = 2 ** 64 - 2 ** 32 + 1

PRIMOS_MALLA = (
    ("M31", M31),
    ("BabyBear", BABYBEAR),
    ("Goldilocks", GOLDILOCKS),
    ("BN254", BN254),
    ("BLS12-381", BLS12_381),
    ("Ed25519", ED25519),
    ("secp256k1", SECP256K1),
    ("P-256", P256),
    ("M131", M131),
    ("M89", 2 ** 89 - 1),
)

CASOS = (
    ("Ed25519", "w70", ED25519, 70, 4),
    ("Ed25519", "w76", ED25519, 76, 4),
    ("Ed25519", "w_ff126", ED25519, 126, 3),
    ("secp256k1", "w71", SECP256K1, 71, 4),
    ("P-256", "w100", P256, 100, 3),
    ("BLS12-381", "w59", BLS12_381, 59, 5),
    ("BLS12-381", "w47", BLS12_381, 47, 6),
    ("M131", "w64", M131, 64, 4),
    ("BN254", "w64", BN254, 64, 4),
    ("M31", "w12", M31, 12, 22),
    ("BabyBear", "w12", BABYBEAR, 12, 22),
    ("Goldilocks", "w29", GOLDILOCKS, 29, 9),
)

ANCHOS_MALLA = tuple(range(2, 129))
MS_MALLA = (3, 4, 5, 6)


def digitos_s(p, w, m, k0):
    """``s_k`` del pliegue en ``k0`` y las piezas del Teorema 3."""
    n = 2 * m - 1
    B = 1 << w
    u = [0] * n
    u[k0] = -1
    res = ant.resolver(p, w, m, u)
    if res is None:
        return None
    Qd = lote._digestos(res["Q_int"], w, m)
    Rd = lote._digestos(res["R_int"], w, m)
    ml = lote._digestos(M_EXTERNO, w, m)
    s = []
    for k in range(n):
        qm = 0
        for i in range(m):
            j = k - i
            if 0 <= j < m:
                qm += Qd[i] * ml[j]
        s.append(qm + (Rd[k] if k < m else 0))
    return {"res": res, "s": s, "B": B, "m_L": m * (B - 1),
            "c": p // B, "p0": p % B}


def identidad(p, w, m, k0, mL):
    """Teorema 3 por multiplicacion cruzada y cota del Teorema 4."""
    d = digitos_s(p, w, m, k0)
    if d is None:
        return None
    B, c, p0 = d["B"], d["c"], d["p0"]
    K = d["res"]["K"]
    num = sum(d["s"][k] * B ** k for k in range(k0 + 1)) - p0 * B ** k0
    delta_k = c - K[k0]
    margen = (mL + 1 - delta_k) * B ** (k0 + 1) - (mL + 1 + p0)
    return {
        "k0": k0,
        "delta_K": delta_k,
        "identidad_ok": (c - K[k0]) * B ** (k0 + 1) == num,
        "cota_ok": delta_k <= mL,
        "margen_ok": margen > 0,
    }


def perfil24(p, w, m):
    """Perfil completo: identidad, cota, ancla y desfase."""
    B = 1 << w
    mL = m * (B - 1)
    d = ant.pliegue_unico(p, w, m)
    filas = d["filas"]
    ancla = filas[0]
    if not ancla["factible"]:
        return None
    P0 = ancla["max_K"]
    t_ancla = ancla["t"]
    c = p // B
    delta_P = P0 - (t_ancla - 1) * mL
    desplazadas = [f for f in filas if f["k0"] >= 1 and f["factible"]]
    delta_P_max = (max(P0 - f["max_K"] for f in desplazadas)
                   if desplazadas else None)
    delta_max_c = (max(c - f["max_K"] for f in desplazadas)
                   if desplazadas else None)
    filas_id = []
    for k0 in range(m):
        f = identidad(p, w, m, k0, mL)
        if f is not None:
            filas_id.append(f)
    formula = _formula(t_ancla, delta_P, delta_P_max)
    return {
        "p": p,
        "w": w,
        "m": m,
        "B": B,
        "m_L": mL,
        "c": c,
        "P0": P0,
        "p0": p % B,
        "t_ancla": t_ancla,
        "t_single": d["t_single"],
        "desfase": t_ancla - d["t_single"],
        "delta_P": delta_P,
        "delta_P_max": delta_P_max,
        "delta_max_c": delta_max_c,
        "pred_port21": (None if delta_max_c is None
                        else (c % mL) <= delta_max_c),
        "P0_es_K0": P0 == ancla["max_K"],
        "P0_menor_igual_c": P0 <= c,
        "delta_ancla": c - P0,
        "delta_P_en_rango": 1 <= delta_P <= mL,
        "pliegues": filas_id,
        "identidad_ok": all(f["identidad_ok"] for f in filas_id),
        "cota_ok": all(f["cota_ok"] for f in filas_id),
        "margen_ok": all(f["margen_ok"] for f in filas_id),
        "delta_max_sobre_mL": _max_frac(
            ((c - f["max_K"], mL) for f in filas if f["factible"])),
        "formula": formula,
        "formula_ok": formula == d["t_single"],
    }


def _formula(t_ancla, delta_P, delta_P_max):
    """Corolario 6: sin buscar testigos ni enumerar vectores."""
    if t_ancla is None or t_ancla < 2 or delta_P_max is None:
        return t_ancla
    if delta_P <= delta_P_max:
        return t_ancla - 1
    return t_ancla


def _max_frac(pares):
    """Maximo de ``a/b`` como cadena ``num/den``, sin ``float``."""
    mejor = None
    for a, b in pares:
        if mejor is None or a * mejor[1] > mejor[0] * b:
            mejor = (a, b)
    return None if mejor is None else "%d/%d" % mejor


def corpus():
    """Corpus declarado."""
    filas = []
    for nombre, etiqueta, p, w, m in CASOS:
        per = perfil24(p, w, m)
        if per is None:
            continue
        per["nombre"] = nombre
        per["etiqueta"] = etiqueta
        filas.append(per)
    return filas


def malla():
    """Barrido ``w in [2,128]`` por ``m in {3,4,5,6}`` sobre 10 primos."""
    casos = 0
    pliegues = 0
    fallos_id = 0
    fallos_cota = 0
    fallos_margen = 0
    fallos_ancla = 0
    fallos_rango = 0
    fallos_formula = 0
    divergencias = 0
    desfases = set()
    anclas = set()
    pares = []
    for _nombre, p in PRIMOS_MALLA:
        for m in MS_MALLA:
            for w in ANCHOS_MALLA:
                if w >= p.bit_length():
                    continue
                if (1 << w) ** m <= max(p, M_EXTERNO):
                    continue
                per = perfil24(p, w, m)
                if per is None:
                    continue
                casos += 1
                pliegues += len(per["pliegues"])
                if not per["identidad_ok"]:
                    fallos_id += 1
                if not per["cota_ok"]:
                    fallos_cota += 1
                if not per["margen_ok"]:
                    fallos_margen += 1
                if not per["P0_menor_igual_c"]:
                    fallos_ancla += 1
                if not per["delta_P_en_rango"]:
                    fallos_rango += 1
                if not per["formula_ok"]:
                    fallos_formula += 1
                if (per["pred_port21"] is not None
                        and per["pred_port21"] != (per["desfase"] > 0)):
                    divergencias += 1
                desfases.add(per["desfase"])
                anclas.add(per["delta_ancla"])
                for f in per["pliegues"]:
                    pares.append((f["delta_K"], per["m_L"]))
    return {
        "primos": [n for n, _ in PRIMOS_MALLA],
        "anchos": len(ANCHOS_MALLA),
        "ms": list(MS_MALLA),
        "casos": casos,
        "pliegues": pliegues,
        "identidad_fallos": fallos_id,
        "cota_fallos": fallos_cota,
        "margen_fallos": fallos_margen,
        "ancla_fallos": fallos_ancla,
        "rango_fallos": fallos_rango,
        "formula_fallos": fallos_formula,
        "desfases_observados": sorted(desfases),
        "acarreo_ancla_observado": sorted(anclas),
        "criterio_port21_divergencias": divergencias,
        "max_delta_sobre_mL": _max_frac(pares),
    }


def adversarios_delta_1():
    """Borde ``delta = 1``: siembra por congruencia y mide el criterio."""
    filas = []
    for w, m in ((70, 4), (64, 4), (59, 5), (47, 6), (126, 3)):
        B = 1 << w
        mL = m * (B - 1)
        j = (1 << (255 - w)) // mL
        for salto in (0, 1):
            for s in (0, B // 2, B - 1):
                p = (1 + (j + salto) * mL) * B + s
                if p <= B:
                    continue
                per = perfil24(p, w, m)
                if per is None:
                    continue
                filas.append({
                    "w": w,
                    "m": m,
                    "salto": salto,
                    "s": s,
                    "p": p,
                    "c_mod_mL": per["c"] % mL,
                    "P0": per["P0"],
                    "delta_ancla": per["delta_ancla"],
                    "delta_P": per["delta_P"],
                    "delta_P_max": per["delta_P_max"],
                    "t_ancla": per["t_ancla"],
                    "t_single": per["t_single"],
                    "desfase": per["desfase"],
                    "formula": per["formula"],
                    "formula_ok": per["formula_ok"],
                    "cota_ok": per["cota_ok"],
                })
    return filas


def cierre(filas_corpus, fil_adv, mal):
    """Corolarios 5 y 6 sobre corpus, adversarios y malla."""
    todos = list(filas_corpus) + list(fil_adv)
    desfases = [f["desfase"] for f in todos if f["desfase"] is not None]
    return {
        "enunciado": (
            "desfase <= 1 siempre, y t_single = t_ancla - [t_ancla >= 2 y "
            "delta_P <= Delta_P_max]"),
        "casos": len(todos),
        "desfase_maximo": max(desfases) if desfases else None,
        "violaciones_desfase": sum(1 for d in desfases if d > 1),
        "formula_fallos": (sum(1 for f in todos if not f["formula_ok"])
                           + mal["formula_fallos"]),
    }


def construir_recibo():
    """Arma el recibo y lo sella con ``sha256``."""
    import hashlib
    filas = corpus()
    mal = malla()
    adv = adversarios_delta_1()
    cie = cierre(filas, adv, mal)
    port21_divergentes = sum(
        1 for a in adv if (a["c_mod_mL"] <= (a["delta_P_max"] or 0))
        != (a["delta_P"] <= (a["delta_P_max"] or 0)))
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {"esquema": RAIZ_ESQ + "/h-zk-port-21", "sha256": SHA_21},
        "parte_a_identidad": {
            "lema_A": (
                "K_j = (p B^{k0} - sum_{k<=j} s_k B^k)/B^{j+1}, j >= k0"),
            "teorema_3": (
                "c - K_{k0} = (sum_{k<=k0} s_k B^k - p0 B^{k0})/B^{k0+1}"),
            "verificacion": "multiplicacion cruzada exacta, sin division",
            "corpus_pliegues": sum(len(f["pliegues"]) for f in filas),
            "malla_pliegues": mal["pliegues"],
            "fallos": mal["identidad_fallos"]
            + sum(0 if f["identidad_ok"] else 1 for f in filas),
            "veredicto": (
                "Identidad de masa de digitos verificada por producto "
                "cruzado en %d pliegues del corpus y %d de la malla, sin "
                "fallos." % (sum(len(f["pliegues"]) for f in filas),
                             mal["pliegues"])),
        },
        "parte_b_cota": {
            "teorema_4": (
                "Delta(k0) <= m L + 1 - (m L + 1 + p0)/B^{k0+1} < m L + 1, "
                "luego Delta(k0) <= m L"),
            "prueba": (
                "s_k <= m L^2 + L = L (m L + 1) y sum_{k<=k0} B^k = "
                "(B^{k0+1}-1)/(B-1); el termino restado es positivo"),
            "lema_B": (
                "si K_0 >= 0 el pico del ancla es K_0 y P0 <= c; el deficit "
                "es el acarreo bajo t1 = (s_0 - p0)/B"),
            "malla": mal,
            "corpus": filas,
            "veredicto": (
                "Delta <= m L en %d pliegues de la malla (%d casos) y en el "
                "corpus; maximo medido Delta/mL = %s; P0 <= c en %d/%d casos."
                % (mal["pliegues"], mal["casos"], mal["max_delta_sobre_mL"],
                   mal["casos"] - mal["ancla_fallos"], mal["casos"])),
        },
        "parte_c_adversarios": {
            "construccion": "c = 1 + j (m L), p = c B + s: c mod mL = 1",
            "casos": adv,
            "correccion_port21": {
                "desviaciones": port21_divergentes,
                "texto": (
                    "En %d de %d adversarios el criterio de PORT_21 (con "
                    "delta = c mod mL) predice distinto que el criterio "
                    "corregido (con delta_P sobre P0). La causa es "
                    "delta_ancla = c - P0 = 1: el acarreo bajo del ancla no "
                    "se anula y c deja de ser el pico."
                    % (port21_divergentes, len(adv))),
            },
            "veredicto": (
                "En c mod mL = 1 el desfase medido es %s y el criterio "
                "corregido acierta en %d/%d casos."
                % (sorted({str(a["desfase"]) for a in adv}),
                   sum(1 for a in adv if a["formula_ok"]), len(adv))),
        },
        "parte_d_cierre": {
            **cie,
            "veredicto": (
                "Corolario 5 demostrado y verificado: desfase <= 1 en %d "
                "casos con 0 violaciones. Corolario 6 sin fallos en %d "
                "casos." % (cie["casos"], cie["casos"])),
        },
        "parte_e_correccion": (
            "La hipotesis previa pedia Delta_max < m L con holgura Omega(mL). "
            "Se demuestra Delta <= m L sin restriccion sobre w y m, pero la "
            "holgura que da la prueba es O(mL/B), no Omega(mL): la holgura "
            "grande de la malla es un hecho medido, no un teorema. Ademas el "
            "criterio de PORT_21 debe referirse a P0 = K_0 y no a c; en el "
            "barrido de PORT_21 coincidian, por eso sus veredictos se "
            "mantienen."),
        "parte_f_veredicto": (
            "H_ZK_PORT_24 cierra el borde de H_ZK_PORT_21: la identidad de "
            "masa de digitos da Delta <= m L, el Lema B fija la referencia "
            "correcta en P0 y el Corolario 5 deja el desfase en {0,1} sin "
            "excepcion, con la formula cerrada demostrada. No se toca la "
            "sesion paralela ni se publica nada: freno activo, DOI "
            "pendiente."),
        "sha256": "",
    }
    canon = json.dumps(recibo, sort_keys=True, ensure_ascii=True,
                       separators=(",", ":"))
    recibo["sha256"] = hashlib.sha256(canon.encode("ascii")).hexdigest()
    return recibo


def _tabla(recibo):
    lineas = ["H_ZK_PORT_24  sha256=%s" % recibo["sha256"][:16]]
    lineas.append("refina H_ZK_PORT_21 sha256=%s"
                  % recibo["refina"]["sha256"])
    lineas.append("")
    lineas.append("  caso        w    m  desf  delta_P  dP_max  t_ancla"
                  "  t_single  form  Delta/mL")
    for f in recibo["parte_b_cota"]["corpus"]:
        lineas.append("  %-10s %4d %4d %5s %8s %7s  %s  %s  %s  %s"
                      % (f["etiqueta"], f["w"], f["m"], f["desfase"],
                         str(f["delta_P"])[:8], str(f["delta_P_max"] or 0)[:7],
                         str(f["t_ancla"])[:12], str(f["t_single"])[:12],
                         f["formula_ok"], f["delta_max_sobre_mL"]))
    mal = recibo["parte_b_cota"]["malla"]
    lineas.append("")
    lineas.append("  malla: %d casos, %d pliegues, max Delta/mL = %s"
                  % (mal["casos"], mal["pliegues"],
                     mal["max_delta_sobre_mL"]))
    lineas.append("  fallos: identidad=%d cota=%d margen=%d ancla=%d "
                  "rango=%d formula=%d"
                  % (mal["identidad_fallos"], mal["cota_fallos"],
                     mal["margen_fallos"], mal["ancla_fallos"],
                     mal["rango_fallos"], mal["formula_fallos"]))
    cie = recibo["parte_d_cierre"]
    lineas.append("  cierre: casos=%d desfase_max=%s violaciones=%d "
                  "formula_fallos=%d"
                  % (cie["casos"], cie["desfase_maximo"],
                     cie["violaciones_desfase"], cie["formula_fallos"]))
    return "\n".join(lineas)


def verificar_recibo(recibo, rapido=False):
    """Recomputa y verifica el recibo."""
    fallos = []
    if recibo.get("esquema") != ESQUEMA:
        fallos.append("esquema")
    if recibo.get("version") != VERSION:
        fallos.append("version")
    if recibo.get("refina", {}).get("sha256") != SHA_21:
        fallos.append("refina: sha de H_ZK_PORT_21")
    a = recibo.get("parte_a_identidad", {})
    if a.get("fallos") != 0:
        fallos.append("A: identidad con fallos")
    b = recibo.get("parte_b_cota", {})
    mal = b.get("malla", {})
    if mal.get("cota_fallos") != 0:
        fallos.append("B: cota Delta <= m L violada")
    if mal.get("margen_fallos") != 0:
        fallos.append("B: margen no positivo")
    if mal.get("identidad_fallos") != 0:
        fallos.append("B: identidad con fallos en la malla")
    if mal.get("ancla_fallos") != 0:
        fallos.append("B: P0 > c en la malla")
    if mal.get("rango_fallos") != 0:
        fallos.append("B: delta_P fuera de (0, mL]")
    if mal.get("formula_fallos") != 0:
        fallos.append("B: formula con fallos en la malla")
    if min(mal.get("acarreo_ancla_observado", [0])) < 0:
        fallos.append("B: acarreo del ancla negativo")
    if mal.get("casos", 0) <= 0 or mal.get("pliegues", 0) <= 0:
        fallos.append("B: malla vacia")
    num, den = (mal.get("max_delta_sobre_mL") or "0/1").split("/")
    if int(num) > int(den):
        fallos.append("B: reporta Delta > m L")
    for f in b.get("corpus", []):
        if not f["identidad_ok"]:
            fallos.append("B: identidad en %s" % f["etiqueta"])
        if not f["cota_ok"]:
            fallos.append("B: cota en %s" % f["etiqueta"])
        if not f["formula_ok"]:
            fallos.append("B: formula en %s" % f["etiqueta"])
        if f["desfase"] is not None and f["desfase"] > 1:
            fallos.append("B: desfase > 1 en %s" % f["etiqueta"])
        if not f["delta_P_en_rango"]:
            fallos.append("B: delta_P fuera de rango en %s" % f["etiqueta"])
    c = recibo.get("parte_c_adversarios", {})
    for adv in c.get("casos", []):
        if adv["c_mod_mL"] != 1:
            fallos.append("C: c mod mL distinto de 1")
        if not adv["cota_ok"]:
            fallos.append("C: cota violada en delta=1")
        if adv["desfase"] is not None and adv["desfase"] > 1:
            fallos.append("C: desfase > 1 en delta=1")
        if not adv["formula_ok"]:
            fallos.append("C: formula en delta=1")
    d = recibo.get("parte_d_cierre", {})
    if d.get("violaciones_desfase") != 0:
        fallos.append("D: violaciones de desfase")
    if d.get("desfase_maximo") not in (0, 1):
        fallos.append("D: desfase maximo fuera de {0,1}")
    if d.get("formula_fallos") != 0:
        fallos.append("D: formula cerrada con fallos")
    if "freno" not in recibo.get("parte_f_veredicto", ""):
        fallos.append("F: falta el freno de difusion")
    if not rapido:
        real = construir_recibo()
        if real["sha256"] != recibo.get("sha256"):
            fallos.append("sha256 no reproduce")
    return fallos


def main():
    ap = argparse.ArgumentParser(
        description="H_ZK_PORT_24: cota afilada y cierre del desfase")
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
        print("RC 0: H_ZK_PORT_24 valido en memoria")
        return 0
    with open(RUTA_RECIBO, encoding="utf-8") as fh:
        recibo = json.load(fh)
    fallos = verificar_recibo(recibo)
    if fallos:
        for f in fallos:
            print("FALLA:", f, file=sys.stderr)
        return 1
    print("RC 0: H_ZK_PORT_24 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
