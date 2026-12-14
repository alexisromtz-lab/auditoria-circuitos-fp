#!/usr/bin/env python3
"""H_ZK_PORT_25: frontera de Pareto (filas, k_ops_crit, margen) en (w, m, b).

Corrige el punto de H_ZK_PORT_25 que atribuia a 64x4 un ahorro de lookup
"sin sacrificar k_ops_crit".  El costo de halo2-lib no es ``ceil(caja/b)``:
es el check estatico que la libreria asigna,

    range_bits(w, b) = round_up(max_limb_bits - limb_bits + 3, b) - 1,
    max_limb_bits = 2 w + 2,
    check_bits(w, b) = range_bits + 1 = round_up(w + 5, b),

con lo que cada limbo de acarreo paga ``check_bits / b`` filas, no
``ceil(caja_signo / b)``.  La caja con signo solo decide factibilidad:

    bits_signo(w, m, k_mul) <= check_bits(w, b).

Se barren ``64 <= w < 128``, ``m in {2..6}``, ``b in {16,17,18}`` para
BN254 (254 bits) y BLS12-381 (255 bits), con tres ejes:

    filas_totales = m * check_bits/b + m * ceil(w/b)   (menor mejor)
    k_ops_crit    = k_mul_max(w, m, b) + 1             (mayor mejor)
    margen_signo  = range_bits - bits_signo            (mayor mejor)

``k_ops_crit`` usa la capacidad conservadora ``range_bits`` de PORT_23
(ancla 88x3 = 87381); ``margen_check`` usa los ``range_bits + 1`` que la
libreria realmente impone.  La diferencia de un bit se reporta, no se
esconde.

El acoplamiento de circom es otro objeto: ``CheckCarryToZero(64, m+offset,
columnas)`` paga ``columnas * ancho`` restricciones ``Num2Bits``, no celdas
de lookup.  ``m_carry`` se comparte entre plantillas, de modo que el ancho
del sistema lo fija el peor llamador instanciado (max), no el minimo local.

Solo biblioteca estandar, enteros exactos, sin float, sin red.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import portabilidad_ff_c3_cadena_ops as cadena
import portabilidad_ff_c3_signo_lookup as sl
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-25"
VERSION = "1.2.0"
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_PARETO_LIMBS.json"

#: ``(campo, bits del primo nativo, primo)``.  El primo es el modulo de los
#: valores descompuestos: en este carril se audita la configuracion *de* ese
#: campo, de modo que ``M = p``.  El cuerpo nativo solo entra en ``C1``.
CAMPOS = (
    ("bn254", 254,
     21888242871839275222246405745257275088548364400416034343698204186575808495617),
    ("bls12_381", 255,
     52435875175126190479447740508185965837690552500527637822603658699938581184513),
    ("ed25519", 255, (1 << 255) - 19),
    ("secp256k1", 256, (1 << 256) - (1 << 32) - 977),
    ("p256", 256, (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1),
)
BITS_LOOKUP = (16, 17, 18)
W_MIN, W_MAX = 64, 128
M_MIN, M_MAX = 2, 6
EPSILON = 3
K_UMBRAL = 87381
B_REAL = 18

CIRCOM = (
    {
        "id": "circom_cubic_200", "m_param": 200, "offset": 46,
        "columnas": 6, "m_qm": 4, "m_v": 4,
    },
    {
        "id": "circom_cubic_199", "m_param": 199, "offset": 46,
        "columnas": 6, "m_qm": 4, "m_v": 4,
    },
    {
        "id": "circom_cubic_197", "m_param": 197, "offset": 46,
        "columnas": 6, "m_qm": 4, "m_v": 4,
    },
    {
        "id": "circom_quadratic_132", "m_param": 132, "offset": 36,
        "columnas": 5, "m_qm": 4, "m_v": 3,
    },
)


def _round_up(x, b):
    return ((x + b - 1) // b) * b


def range_bits(w, b):
    """Check estatico de halo2-lib: round_up(2w+2-w+3, b) - 1."""
    return _round_up(w + 2 + EPSILON, b) - 1


def check_bits(w, b):
    """Bits que impone range_check(..., range_bits + 1)."""
    return range_bits(w, b) + 1


def filas_carry(w, m, b):
    """Filas de lookup del check de acarreo, no de la caja real."""
    return m * (check_bits(w, b) // b)


def filas_limb(w, m, b):
    """Filas de lookup del rango de los limbos del operando."""
    return m * ((w + b - 1) // b)


def punto(campo, bits_p, w, m, b, M=None):
    """Punto del espacio (w, m, b) con los tres ejes de la frontera.

    ``M`` es el modulo de los valores descompuestos.  Si no se da, el punto
    es solo el de caja (``k_ops_crit``); con ``M`` se anade el techo de
    cociente y el presupuesto efectivo ``min(k_signo, k_cociente)``.
    """
    rb = range_bits(w, b)
    cb = check_bits(w, b)
    caja = sl.cota_signo(w, m, m, 0, 1)
    signo = caja["bits_signo"]
    k_max = sl.k_mul_max(w, m, m, 0, rb)
    carry = filas_carry(w, m, b)
    limb = filas_limb(w, m, b)
    return {
        "campo": campo,
        "bits_p": bits_p,
        "M": M,
        "w": w,
        "m": m,
        "b": b,
        "range_bits": rb,
        "check_bits": cb,
        "bits_signo": signo,
        "margen_signo": rb - signo,
        "margen_check": cb - signo,
        "k_mul_max": k_max,
        "k_ops_crit": k_max + 1,
        "k_cociente": (None if M is None
                       else cadena.k_cociente(M, w, m)),
        "k_ops_crit_efectivo": (
            k_max + 1 if M is None
            else min(k_max, cadena.k_cociente(M, w, m)) + 1),
        "acotado_por": (
            "signo" if M is None
            else ("cociente" if cadena.k_cociente(M, w, m) < k_max
                  else "signo")),
        "filas_carry": carry,
        "filas_limb": limb,
        "filas_totales": carry + limb,
        "factible": signo <= cb,
    }


def barrido(campo, bits_p, b, M=None):
    """Todos los candidatos factibles o no, para poder contar el espacio."""
    puntos = []
    for m in range(M_MIN, M_MAX + 1):
        for w in range(W_MIN, W_MAX):
            if w * m < bits_p:
                continue
            puntos.append(punto(campo, bits_p, w, m, b, M))
    return puntos


def domina(q, p):
    """q domina a p: no peor en los tres ejes y estricto en alguno."""
    if q["campo"] != p["campo"]:
        return False
    no_peor = (q["filas_totales"] <= p["filas_totales"]
               and q["k_ops_crit_efectivo"] >= p["k_ops_crit_efectivo"]
               and q["margen_signo"] >= p["margen_signo"])
    estricto = (q["filas_totales"] < p["filas_totales"]
                or q["k_ops_crit_efectivo"] > p["k_ops_crit_efectivo"]
                or q["margen_signo"] > p["margen_signo"])
    return no_peor and estricto


def frontera(puntos):
    """Puntos no dominados, ordenados de forma determinista."""
    f = [p for p in puntos
         if not any(domina(q, p) for q in puntos if q is not p)]
    return sorted(f, key=lambda p: (p["filas_totales"],
                                    -p["k_ops_crit_efectivo"],
                                    -p["margen_signo"], p["b"], p["w"],
                                    p["m"]))


def _resumen(p):
    claves = ("campo", "bits_p", "w", "m", "b", "range_bits",
              "check_bits", "bits_signo", "margen_signo", "margen_check",
              "k_mul_max", "k_ops_crit", "k_cociente",
              "k_ops_crit_efectivo", "acotado_por", "filas_carry",
              "filas_limb", "filas_totales")
    return {k: p[k] for k in claves}


def _indice(todos):
    return {(p["campo"], p["b"], p["w"], p["m"]): p for p in todos}


def _anclas(todos):
    idx = _indice(todos)
    etiquetas = (
        ("bn254_88x3_b18", "bn254", 18, 88, 3),
        ("bn254_86x3_b18", "bn254", 18, 86, 3),
        ("bn254_85x3_b18", "bn254", 18, 85, 3),
        ("bn254_68x4_b18", "bn254", 18, 68, 4),
        ("bn254_64x4_b18", "bn254", 18, 64, 4),
        ("bn254_64x4_b17", "bn254", 17, 64, 4),
        ("bn254_127x2_b18", "bn254", 18, 127, 2),
        ("bls12_381_88x3_b18", "bls12_381", 18, 88, 3),
        ("bls12_381_86x3_b18", "bls12_381", 18, 86, 3),
        ("bls12_381_85x3_b18", "bls12_381", 18, 85, 3),
        ("bls12_381_127x2_b18", "bls12_381", 18, 127, 2),
    )
    anclas = {}
    for nombre, campo, b, w, m in etiquetas:
        p = idx.get((campo, b, w, m))
        anclas[nombre] = _resumen(p) if p is not None else None
    return anclas


def _predicciones(todos):
    idx = _indice(todos)
    p64 = idx[("bn254", 18, 64, 4)]
    p127 = idx[("bn254", 18, 127, 2)]
    p88 = idx[("bn254", 18, 88, 3)]
    p86 = idx[("bn254", 18, 86, 3)]
    p85 = idx[("bn254", 18, 85, 3)]
    p640 = idx[("bn254", 17, 64, 4)]
    bn18 = [p for p in todos if p["campo"] == "bn254" and p["b"] == B_REAL]
    malos = [p for p in bn18
             if p["filas_carry"] < 18 and p["k_ops_crit"] >= K_UMBRAL]
    con_umbral = [p for p in bn18 if p["k_ops_crit"] >= K_UMBRAL]
    coc_86 = {p["k_cociente"] for p in todos
              if p["w"] == 86 and p["m"] == 3 and p["b"] == B_REAL}
    coc_88 = {p["k_cociente"] for p in todos
              if p["w"] == 88 and p["m"] == 3 and p["b"] == B_REAL}
    manda = [p for p in bn18 if p["acotado_por"] == "cociente"]
    return {
        "127x2_domina_64x4_bn254_b18": domina(p127, p64),
        "86x3_domina_88x3_bn254_b18": domina(p86, p88),
        "88x3_domina_86x3_bn254_b18": domina(p88, p86),
        "puntos_donde_el_cociente_muerde_bn254_b18": sum(
            1 for p in bn18
            if p["k_ops_crit_efectivo"] < p["k_ops_crit"]),
        "127x2_excluido_bls12_381_b18":
            ("bls12_381", 18, 127, 2) not in idx,
        "85x3_filas_totales_bn254_b18": p85["filas_totales"],
        "85x3_k_mul_max_bn254_b18": p85["k_mul_max"],
        "85x3_k_ops_crit_bn254_b18": p85["k_ops_crit"],
        "85x3_margen_signo_bn254_b18": p85["margen_signo"],
        "85x3_margen_check_bn254_b18": p85["margen_check"],
        "85x3_factible_bls12_381_b18":
            ("bls12_381", 18, 85, 3) in idx,
        "sin_carry_menor_18_con_k_87381_bn254_b18": len(malos) == 0,
        "min_filas_carry_con_k_87381_bn254_b18":
            min(p["filas_carry"] for p in con_umbral),
        "86x3_k_ops_crit_caja_bn254_b18": p86["k_ops_crit"],
        "86x3_k_cociente_bn254_b18": p86["k_cociente"],
        "86x3_k_ops_crit_efectivo_bn254_b18": p86["k_ops_crit_efectivo"],
        "86x3_acotado_por_bn254_b18": p86["acotado_por"],
        "88x3_k_ops_crit_caja_bn254_b18": p88["k_ops_crit"],
        "88x3_k_cociente_bn254_b18": p88["k_cociente"],
        "88x3_k_ops_crit_efectivo_bn254_b18": p88["k_ops_crit_efectivo"],
        "64x4_k_ops_crit_efectivo_bn254_b18": p64["k_ops_crit_efectivo"],
        "cociente_86x3_igual_en_los_campos": sorted(coc_86),
        "cociente_88x3_igual_en_los_campos": sorted(coc_88),
        "puntos_con_cociente_mandando_bn254_b18": len(manda),
        "64x4_b18_filas_carry": p64["filas_carry"],
        "64x4_b18_filas_totales": p64["filas_totales"],
        "64x4_b18_k_ops_crit": p64["k_ops_crit"],
        "64x4_b17_filas_carry": p640["filas_carry"],
        "64x4_b17_filas_totales": p640["filas_totales"],
        "64x4_b17_k_ops_crit": p640["k_ops_crit"],
        "127x2_filas_totales": p127["filas_totales"],
        "127x2_k_ops_crit": p127["k_ops_crit"],
        "86x3_filas_totales": p86["filas_totales"],
        "86x3_k_ops_crit": p86["k_ops_crit"],
        "88x3_filas_totales": p88["filas_totales"],
        "88x3_k_ops_crit": p88["k_ops_crit"],
    }


PREDICCIONES_DECLARADAS = {
    "127x2_excluido_bls12_381_b18": True,
    "85x3_factible_bls12_381_b18": True,
    "sin_carry_menor_18_con_k_87381_bn254_b18": True,
}

HALLAZGOS_DOMINANCIA = (
    "127x2_domina_64x4_bn254_b18",
    "86x3_domina_88x3_bn254_b18",
    "88x3_domina_86x3_bn254_b18",
)


def _contador_predicciones(predicciones):
    """Separa predicciones declaradas de antemano de hallazgos medidos.

    Las tres dominancias se miden y se reportan como hallazgos: no llevan
    valor esperado escrito antes, asi que no se cuentan como aciertos.  Se
    evita el ``6/6`` que sale de contar despues de ver el resultado.
    """
    fallidas = [k for k, v in PREDICCIONES_DECLARADAS.items()
                if predicciones.get(k) is not v and predicciones.get(k) != v]
    return {
        "declaradas": len(PREDICCIONES_DECLARADAS),
        "cumplidas": len(PREDICCIONES_DECLARADAS) - len(fallidas),
        "fallidas": fallidas,
        "hallazgos_dominancia": [
            {"clave": k, "valor": predicciones.get(k)}
            for k in HALLAZGOS_DOMINANCIA],
        "nota": ("Solo las tres primeras claves tienen valor esperado "
                 "fijado antes de medir. Las tres dominancias no son "
                 "predicciones: son hallazgos del barrido y se cuentan "
                 "aparte. Por eso no se publica 6/6."),
    }


def k_cociente_forma(M, w, m):
    """Forma cerrada de ``cadena.k_cociente``, sin busqueda binaria.

    Identidad: ``(M-1)^2 = M (M-2) + 1``, luego
    ``k (M-1)^2 // M = k (M-2) + k // M``.  Vale el mayor ``k`` con
    ``k (M-2) + k // M < 2^(w m)``.
    """
    tope = 1 << (w * m)
    if M - 2 >= tope:
        return 0
    k = (tope - 1) // (M - 2)
    while k > 0 and k * (M - 2) + k // M >= tope:
        k -= 1
    return k


def k_mul_max_forma(w, m, range_bits):
    """Forma cerrada de ``sl.k_mul_max(w, m, m, 0, range_bits)``.

    Con ``cota_signo(w, m, m, 0, k)``: ``K_max = m (k+1) (2^w - 1) + 1``
    y ``bits_signo = bit_length(2 K_max + 1)``.  El limite
    ``bits_signo <= range_bits`` equivale a
    ``K_max <= 2^(range_bits - 1) - 1``, o sea
    ``k <= (2^(range_bits-1) - 2) // (m (2^w - 1)) - 1``.
    """
    if range_bits < 2:
        return 0
    L = (1 << w) - 1
    k = ((1 << (range_bits - 1)) - 2) // (m * L) - 1
    return max(k, 0)


def _frontera_regimen(todos):
    """H_FP_REGIME_BOUNDARY: quien manda, signo o cociente, y su forma.

    Compara las dos capacidades en cada punto medido.  ``cociente`` manda
    si ``k_cociente < k_mul_max``; el empate se deja en ``signo``, como en
    ``punto()``.  Tambien comprueba que las formas cerradas reproducen las
    funciones de busqueda.
    """
    coinciden = 0
    fallos_cociente = []
    fallos_mul = []
    for p in todos:
        kc = k_cociente_forma(p["M"], p["w"], p["m"])
        km = k_mul_max_forma(p["w"], p["m"], p["range_bits"])
        if kc != p["k_cociente"]:
            fallos_cociente.append([p["campo"], p["b"], p["w"], p["m"]])
        if km != p["k_mul_max"]:
            fallos_mul.append([p["campo"], p["b"], p["w"], p["m"]])
        predicho = "cociente" if kc < km else "signo"
        if predicho == p["acotado_por"]:
            coinciden += 1
    return {
        "identidad_cociente": (
            "max k con k (M-2) + k // M < 2^(w m); sale de "
            "(M-1)^2 = M (M-2) + 1"),
        "identidad_signo": (
            "k_mul_max = (2^(range_bits-1) - 2) // (m (2^w - 1)) - 1; "
            "sale de K_max = m (k+1) (2^w - 1) + 1"),
        "regla": ("cociente manda si k_cociente < k_mul_max; en empate "
                  "manda signo"),
        "forma_logaritmica": (
            "cociente manda aproximadamente si "
            "w (m+1) < bits_p + range_bits - 1 - bit_length(m); la forma "
            "entera de arriba es la exacta"),
        "puntos": len(todos),
        "coinciden": coinciden,
        "n_fallos_cociente": len(fallos_cociente),
        "n_fallos_mul": len(fallos_mul),
        "fallos_cociente": fallos_cociente[:8],
        "fallos_mul": fallos_mul[:8],
    }


def _circom_caso(caso, capacidad, signo):
    columnas = caso["columnas"]
    ahorro_col = capacidad - signo
    ancho_col = (capacidad + 1) - signo
    return {
        "id": caso["id"],
        "m_param": caso["m_param"],
        "offset": caso["offset"],
        "columnas": columnas,
        "m_carry": caso["m_param"] + caso["offset"],
        "capacidad": capacidad,
        "bits_signo": signo,
        "ahorro_por_columna": ahorro_col,
        "ahorro_total": columnas * ahorro_col,
        "ahorro_ancho_por_columna": ancho_col,
        "ahorro_ancho_total": columnas * ancho_col,
    }


def _circom():
    aislados = []
    for caso in CIRCOM:
        m_carry = caso["m_param"] + caso["offset"]
        ancho = m_carry + EPSILON - 64
        capacidad = ancho - 1
        signo = sl.cota_signo(64, caso["m_qm"], caso["m_v"],
                              0, 1)["bits_signo"]
        aislados.append(_circom_caso(caso, capacidad, signo))
    m_carry_sistema = max(c["m_param"] + c["offset"] for c in CIRCOM)
    capacidad_sistema = m_carry_sistema + EPSILON - 64 - 1
    acoplados = []
    for caso in CIRCOM:
        signo = sl.cota_signo(64, caso["m_qm"], caso["m_v"],
                              0, 1)["bits_signo"]
        acoplados.append(_circom_caso(caso, capacidad_sistema, signo))
    return {
        "regla": ("m_carry se comparte entre plantillas del mismo circuito: "
                  "el ancho lo fija max sobre los llamadores instanciados."),
        "columnas": "5 en cuadratico, 6 en cubico (no m=4: m son limbos).",
        "aislados": aislados,
        "sistema": {
            "m_carry_sistema": m_carry_sistema,
            "capacidad_sistema": capacidad_sistema,
            "casos": acoplados,
        },
        "nota": ("El 132 aislado son 5 x 38 = 190 restricciones Num2Bits, "
                 "no 4 x 38 = 152; el 4 es m_qm. Con un cubico presente, "
                 "el mismo cuadratico paga 5 x 116 = 580."),
    }


def construir_recibo():
    todos = []
    por_b = {}
    for campo, bits_p, M in CAMPOS:
        por_b[campo] = {}
        for b in BITS_LOOKUP:
            pts = barrido(campo, bits_p, b, M)
            todos.extend(pts)
            factibles = [p for p in pts if p["factible"]]
            por_b[campo][str(b)] = {
                "evaluados": len(pts),
                "factibles": len(factibles),
                "frontera": [_resumen(p) for p in frontera(factibles)],
            }
    global_ = {}
    for campo, _, _M in CAMPOS:
        pts = [p for p in todos if p["campo"] == campo and p["factible"]]
        global_[campo] = [_resumen(p) for p in frontera(pts)]
    predicciones = _predicciones(todos)
    contador = _contador_predicciones(predicciones)
    regimen = _frontera_regimen(todos)
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_modelo": {
            "identidad": "Q M + R = V",
            "caja": "[-K_max, K_max]",
            "range_bits": ("round_up(2w+2-w+3, b) - 1 = "
                           "round_up(w+5, b) - 1"),
            "check_bits": "range_bits + 1 (lo que range_check impone)",
            "filas_carry": "m * check_bits / b (check estatico, no caja)",
            "filas_limb": "m * ceil(w / b)",
            "ejes": {
                "filas_totales": "menor mejor",
                "k_ops_crit": "mayor mejor; k_mul_max + 1 (PORT_23)",
                "margen_signo": "mayor mejor; range_bits - bits_signo",
            },
            "barrido": {
                "w": "[%d, %d)" % (W_MIN, W_MAX),
                "m": "[%d, %d]" % (M_MIN, M_MAX),
                "b": list(BITS_LOOKUP),
                "campos": [{"campo": c, "bits_p": p} for c, p, _M in CAMPOS],
            },
            "convencion": ("k_ops_crit usa la capacidad conservadora "
                           "range_bits de PORT_23; margen_check usa "
                           "range_bits+1. La diferencia de un bit se "
                           "reporta, no se esconde."),
        },
        "parte_b_frontera_por_b": por_b,
        "parte_c_frontera_global": global_,
        "parte_d_anclas": _anclas(todos),
        "parte_e_predicciones": predicciones,
        "parte_e2_contador_predicciones": contador,
        "parte_f_circom": _circom(),
        "parte_h_frontera_regimen": regimen,
        "parte_g_veredicto": (
            "Dos ejes estaban mal y uno solo era visible. (1) La hipotesis "
            "de 64x4 como ahorro sin coste es falsa en b=18: paga 16 filas "
            "de carry pero su k efectivo cae a 6; en b=17 el check real es "
            "85 bits y paga 20 filas. El total con limb es 33->32 (1 fila, "
            "~3%). (2) El eje k_ops_crit publicado (k_mul_max + 1) es un "
            "techo de CAJA, no una profundidad alcanzable: al encadenar k "
            "productos el cociente Q ~ k M debe caber en m limbos, y eso "
            "corta antes. Con M = 254 bits, 86x3 da k <= 21 y 88x3 k <= "
            "1354; el 349525 publicado no se alcanza en ningun punto "
            "medido. (3) El cociente depende del campo auditado, no del "
            "cuerpo nativo: 86x3 admite 21 en BN254, 8 en BLS12-381 y "
            "Ed25519 y 4 en secp256k1 y P-256 (nunca 0: un solo producto "
            "siempre cabe). Por eso 86x3 deja de dominar a 88x3: mismas 33 "
            "filas y +2 de margen frente a 64x mas profundidad de "
            "encadenamiento, y la frontera conserva los dos. 85x3 sigue "
            "siendo el minimo de filas (30) con reduccion inmediata. El "
            "carril de circom no cambia: 132 aislado son 190 restricciones "
            "(5x38) y acoplado a un cubico 580 (5x116)."),
        "resumen": {
            "campos": len(CAMPOS),
            "puntos_evaluados": len(todos),
            "puntos_factibles": sum(1 for p in todos if p["factible"]),
            "acotado_por_signo": sum(1 for p in todos
                                     if p["acotado_por"] == "signo"),
            "acotado_por_cociente": sum(1 for p in todos
                                        if p["acotado_por"] == "cociente"),
            "frontera_global_bn254": len(global_["bn254"]),
            "frontera_global_bls12_381": len(global_["bls12_381"]),
            "predicciones_ok": sum(1 for v in predicciones.values()
                                   if v is True),
            "predicciones_bool": sum(1 for v in predicciones.values()
                                     if isinstance(v, bool)),
            "predicciones_declaradas": contador["declaradas"],
            "predicciones_cumplidas": contador["cumplidas"],
            "regimen_coinciden": regimen["coinciden"],
            "k_umbral": K_UMBRAL,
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
    print("  frontera global (filas = carry + limb; k = efectivo, "
          "caja entre parentesis):")
    for campo, pts in recibo["parte_c_frontera_global"].items():
        print("  %s" % campo)
        for p in pts:
            print("    w=%-3d m=%d b=%2d filas=%2d (%2d+%2d) k=%-6d (%d) "
                  "margen=%+d coc=%s" % (
                      p["w"], p["m"], p["b"], p["filas_totales"],
                      p["filas_carry"], p["filas_limb"],
                      p["k_ops_crit_efectivo"], p["k_ops_crit"],
                      p["margen_signo"], p["k_cociente"]))
    print("  anclas:")
    for nombre, p in recibo["parte_d_anclas"].items():
        if p is None:
            print("    %-22s no existe" % nombre)
        else:
            print("    %-22s w=%d m=%d b=%d filas=%d k=%d (%d) margen=%+d"
                  % (nombre, p["w"], p["m"], p["b"],
                     p["filas_totales"], p["k_ops_crit_efectivo"],
                     p["k_ops_crit"], p["margen_signo"]))
    print("  predicciones:")
    for k, v in recibo["parte_e_predicciones"].items():
        print("    %-48s %s" % (k, v))
    print("  circom 132 aislado: %d restricciones; acoplado: %d"
          % (recibo["parte_f_circom"]["aislados"][3]["ahorro_total"],
             recibo["parte_f_circom"]["sistema"]["casos"][3]
             ["ahorro_total"]))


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
            print("RC 1: recibo pareto/limbs invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: recibo pareto/limbs valido (sha256 %s)"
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
