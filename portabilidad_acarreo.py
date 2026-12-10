#!/usr/bin/env python3
"""H_ZK_PORT_5: cota de Minkowski-Solinas y desbordamiento de acarreo.

Ley 1
-----
El nucleo Lambda_p(w,m) = {Delta in Z^m : sum_j 2^(j*w) Delta_j = 0 mod p}
tiene determinante p. El umbral de palomar

    m_crit(p,w) = floor(log2(p)/w) + 1

coincide identicamente con

    m_mink(p,w) = ceil(bit_length(p)/w).

La cota volumetrica estricta de Minkowski para la bola l_inf de radio
2^w - 1 es distinta:

    m_vol(p,w) = min{m : (2^w - 1)^m > p}.

Puede haber brecha m_vol - m_crit > 0. En Goldilocks con w=32,
m_crit=2 y m_vol=3: el testigo base tiene norma 2^32 - 1, mientras que
la resonancia 2^64 = 2^32 - 1 da (1,0,1)/(0,1,0), norma 1, en m=3.
En M31 con w=16 la resonancia es (2,0,-1), norma 2, en m=3; no hay
vector de norma 1 en m=2.

Ley 2
-----
En el producto escolar de dos enteros de m limbs de w bits, el
coeficiente central cumple

    C_(m-1) = sum_(i+j=m-1) A_i B_j <= m (2^w - 1)^2.

Si m (2^w - 1)^2 >= p, el coeficiente se pliega modulo p antes de
verificar los acarreos. Con k_int = 0 (sin ligadura entera), C y
C' = C con C_(m-1) reducido en p son dos testigos distintos con el
mismo producto de campo. El ancho seguro para B bits es

    w_safe(p,B) = max{w : m (2^w - 1)^2 < p, m = ceil(B/w)}

y el margen exacto es Delta_acarreo = p - 1 - m (2^w - 1)^2 >= 0.

Solo int/Fraction implicito, cero float, sin reloj ni red.
"""

import argparse
import hashlib
import json
import os
import sys

from portabilidad_cuerpos import floor_log2
from portabilidad_multilimb import (
    m_crit,
    digitos_base,
    colision_resonante_goldilocks,
    sha256_canonico,
)

RAIZ = os.path.dirname(os.path.abspath(__file__))
RUTA_RECIBO = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_ACARREO.json")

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

MATRIZ_LEY1 = (
    ("M31", M31, 16),
    ("M31", M31, 30),
    ("M31", M31, 31),
    ("BabyBear", BABYBEAR, 16),
    ("BabyBear", BABYBEAR, 30),
    ("BabyBear", BABYBEAR, 31),
    ("Goldilocks", GOLDILOCKS, 32),
    ("Goldilocks", GOLDILOCKS, 63),
    ("Goldilocks", GOLDILOCKS, 64),
    ("BN254", BN254, 64),
    ("BN254", BN254, 128),
    ("BN254", BN254, 253),
    ("BLS12-381", BLS12_381, 64),
    ("BLS12-381", BLS12_381, 128),
    ("BLS12-381", BLS12_381, 254),
)

B_OBJETIVO = 256


def _entero(valor):
    if isinstance(valor, bool) or not isinstance(valor, int):
        raise TypeError("se requiere int exacto")
    return valor


def m_mink(p, w):
    """ceil(bit_length(p)/w), con comparacion exacta 2^(w*m) > p."""
    p = _entero(p)
    w = _entero(w)
    if p <= 2 or w < 1:
        raise ValueError("p > 2 y w >= 1")
    m = -(-p.bit_length() // w)
    if not (1 << (w * m)) > p:
        raise AssertionError("m_mink no supera p")
    if m > 1 and (1 << (w * (m - 1))) > p:
        raise AssertionError("m_mink no es minimal")
    return m


def m_vol(p, w):
    """min{m : (2^w - 1)^m > p}."""
    p = _entero(p)
    w = _entero(w)
    if p <= 2 or w < 2:
        raise ValueError("p > 2 y w >= 2")
    base = (1 << w) - 1
    m = 1
    valor = base
    while valor <= p:
        m += 1
        valor *= base
    return m


def norma_linf(limbs):
    if not limbs:
        raise ValueError("limbs no puede estar vacio")
    return max(abs(_entero(x)) for x in limbs)


def testigo_base(p, w):
    """Testigo base: digitos base 2^w de p contra cero."""
    m = m_crit(p, w)
    limbs = digitos_base(p, w, m)
    return {
        "m": m,
        "limbs": limbs,
        "delta": limbs,
        "norma_linf": norma_linf(limbs),
        "publico": 0,
        "suma_entera": p,
        "k_int": 0,
    }


def _coeficientes_escolares(a, b):
    m = len(a)
    if len(b) != m:
        raise ValueError("a y b deben tener la misma longitud")
    coeficientes = [0] * (2 * m - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            coeficientes[i + j] += ai * bj
    return coeficientes


def _carry_recurrencia(coeficientes, w):
    mascara = (1 << w) - 1
    carry = 0
    outs = []
    carries = []
    for coeficiente in coeficientes:
        total = coeficiente + carry
        outs.append(total & mascara)
        carry = total >> w
        carries.append(carry)
    outs.append(carry)
    return outs, carries


def _reconstruir(outs, w):
    return sum(limb << (k * w) for k, limb in enumerate(outs))


def colision_acarreo(p, w, m):
    """Dos testigos de producto escolar con el mismo producto de campo."""
    p = _entero(p)
    w = _entero(w)
    m = _entero(m)
    if w < 2 or m < 1:
        raise ValueError("w >= 2 y m >= 1")
    limb_max = (1 << w) - 1
    a = [limb_max] * m
    b = [limb_max] * m
    coeficientes = _coeficientes_escolares(a, b)
    k_central = m - 1
    maximo = coeficientes[k_central]
    if maximo < p:
        return {
            "colision": False,
            "p": p,
            "w": w,
            "m": m,
            "M": maximo,
            "desborde": maximo - p,
            "razon": "M < p: no hay plegado en el coeficiente central",
        }
    primos = list(coeficientes)
    primos[k_central] = maximo - p
    p_int = sum(coeficientes[k] << (k * w)
                for k in range(2 * m - 1))
    p_prima_int = sum(primos[k] << (k * w)
                      for k in range(2 * m - 1))
    publico = p_int % p
    publico_prima = p_prima_int % p
    outs, carries = _carry_recurrencia(coeficientes, w)
    outs_prima, carries_prima = _carry_recurrencia(primos, w)
    inputs_en_rango = all(0 <= limb <= limb_max for limb in a + b)
    fallos = []
    if publico != publico_prima:
        fallos.append("productos de campo distintos")
    if p_int - p_prima_int != p * (1 << (k_central * w)):
        fallos.append("delta entero no es p * 2^(k_central*w)")
    if not inputs_en_rango:
        fallos.append("input limb fuera de rango")
    if outs == outs_prima:
        fallos.append("los outputs no cambian")
    if carries == carries_prima:
        fallos.append("los acarreos no cambian")
    for k in range(2 * m - 1):
        if coeficientes[k] % p != primos[k] % p:
            fallos.append("coeficiente %d no congruente" % k)
    if _reconstruir(outs, w) != p_int:
        fallos.append("outs no reconstruyen el producto entero")
    if _reconstruir(outs_prima, w) != p_prima_int:
        fallos.append("outs' no reconstruyen el producto entero")
    if outs[-1] >= (1 << w):
        fallos.append("el carry final no cabe en w bits")
    return {
        "colision": True,
        "p": p,
        "p_hex": hex(p),
        "w": w,
        "m": m,
        "limb_max": limb_max,
        "A": a,
        "B": b,
        "C": coeficientes,
        "C_prima": primos,
        "k_central": k_central,
        "M": maximo,
        "M_prima": maximo - p,
        "desborde": maximo - p,
        "p_int": p_int,
        "p_prima_int": p_prima_int,
        "delta_int": p_int - p_prima_int,
        "publico": publico,
        "publico_prima": publico_prima,
        "publico_igual": publico == publico_prima,
        "outs": outs,
        "outs_prima": outs_prima,
        "outs_distintos": outs != outs_prima,
        "carries": carries,
        "carries_prima": carries_prima,
        "carries_distintos": carries != carries_prima,
        "inputs_en_rango": inputs_en_rango,
        "k_int": 0,
        "restricciones": {
            "booleanas_inputs": 2 * m * w,
            "descomposicion_inputs": 2 * m,
            "ecuaciones_coeficientes": 2 * m - 1,
            "ecuacion_producto": 1,
            "total": 2 * m * w + 4 * m,
            "k_int": 0,
            "acarreo_impuesto": False,
        },
        "verificacion": {
            "valida": not fallos,
            "fallos": fallos,
        },
    }


def w_safe(p, B=B_OBJETIVO):
    """Maximo w con m(2^w - 1)^2 < p, m = ceil(B/w)."""
    p = _entero(p)
    B = _entero(B)
    if p <= 2 or B < 1:
        raise ValueError("p > 2 y B >= 1")
    mejor = None
    for w in range(2, B + 1):
        m = (B + w - 1) // w
        maximo = m * ((1 << w) - 1) ** 2
        if maximo < p:
            mejor = (w, m, maximo)
    if mejor is None:
        return {
            "B": B,
            "seguro": False,
            "w_safe": None,
            "razon": "ningun w en [2,B] cumple la cota",
        }
    w_opt, m_opt, maximo_opt = mejor
    candidatos = []
    for w in sorted({w_opt - 2, w_opt - 1, w_opt, w_opt + 1, w_opt + 2,
                     16, 32}):
        if 2 <= w <= B:
            m = (B + w - 1) // w
            maximo = m * ((1 << w) - 1) ** 2
            candidatos.append({
                "w": w,
                "m": m,
                "M": maximo,
                "M_menor_p": maximo < p,
                "delta_acarreo": p - 1 - maximo,
            })
    return {
        "B": B,
        "seguro": maximo_opt < p and (p - 1 - maximo_opt) >= 0,
        "w_safe": w_opt,
        "m_safe": m_opt,
        "M_safe": maximo_opt,
        "delta_safe": p - 1 - maximo_opt,
        "cobertura_bits": w_opt * m_opt,
        "cobertura_suficiente": w_opt * m_opt >= B,
        "candidatos": candidatos,
    }


def resonancia_goldilocks():
    """Resonancia Solinas: (1,0,1)/(0,1,0), norma 1, en m=3."""
    r = colision_resonante_goldilocks()
    return {
        "cuerpo": "Goldilocks",
        "p": r["p"],
        "w": r["w"],
        "m": r["m"],
        "m_crit": r["m_crit"],
        "norma_linf": norma_linf(r["delta"]),
        "limbs_a": r["limbs_a"],
        "limbs_b": r["limbs_b"],
        "delta": r["delta"],
        "publico": r["publico"],
        "es_minima": r["es_minima"],
        "referencia": "RECIBO_PORTABILIDAD_MULTILIMB.json",
    }


def resonancia_m31():
    """Resonancia Mersenne: (2,0,-1), norma 2, en m=3 (no norma 1 en m=2)."""
    p = M31
    w = 16
    m = 3
    limbs_a = [2, 0, 0]
    limbs_b = [0, 0, 1]
    pesos = [(1 << (j * w)) % p for j in range(m)]
    suma_a = sum(pesos[j] * limbs_a[j] for j in range(m)) % p
    suma_b = sum(pesos[j] * limbs_b[j] for j in range(m)) % p
    delta = [a - b for a, b in zip(limbs_a, limbs_b)]
    return {
        "cuerpo": "M31",
        "p": p,
        "w": w,
        "m": m,
        "m_crit": m_crit(p, w),
        "norma_linf": norma_linf(delta),
        "limbs_a": limbs_a,
        "limbs_b": limbs_b,
        "delta": delta,
        "pesos": pesos,
        "publico": suma_a,
        "publico_b": suma_b,
        "publico_igual": suma_a == suma_b,
        "es_minima": False,
        "nota": "2^32 = 2 mod p; la resonancia Mersenne da norma 2 en m=3, "
                "no norma 1 en m=2",
    }


def _resumen_colision(r):
    claves = ("colision", "p", "w", "m", "M", "M_prima", "desborde",
              "publico", "publico_prima", "publico_igual",
              "outs_distintos", "carries_distintos", "delta_int",
              "k_int", "inputs_en_rango", "restricciones", "verificacion")
    return {clave: r[clave] for clave in claves if clave in r}


def _testigo_completo(r):
    claves = ("colision", "p", "p_hex", "w", "m", "limb_max", "A", "B",
              "C", "C_prima", "k_central", "M", "M_prima", "desborde",
              "p_int", "p_prima_int", "delta_int", "publico",
              "publico_prima", "publico_igual", "outs", "outs_prima",
              "outs_distintos", "carries", "carries_prima",
              "carries_distintos", "inputs_en_rango", "k_int",
              "restricciones", "verificacion")
    return {clave: r[clave] for clave in claves if clave in r}


def construir_recibo():
    ley1 = []
    for nombre, p, w in MATRIZ_LEY1:
        critico = m_crit(p, w)
        mink = m_mink(p, w)
        volumen = m_vol(p, w)
        base = testigo_base(p, w)
        ley1.append({
            "cuerpo": nombre,
            "p": p,
            "p_hex": hex(p),
            "w": w,
            "m_crit": critico,
            "m_mink": mink,
            "m_mink_igual_m_crit": mink == critico,
            "m_vol": volumen,
            "brecha_vol": volumen - critico,
            "det_lambda": p,
            "norma_linf_testigo_base": base["norma_linf"],
            "testigo_base_limbs": base["limbs"],
            "testigo_base_delta": base["delta"],
            "publico": base["publico"],
            "suma_entera": base["suma_entera"],
            "k_int": 0,
        })

    ley2 = []
    for nombre, p in CUERPOS:
        seguro = w_safe(p, B_OBJETIVO)
        if nombre == "Goldilocks":
            caso = colision_acarreo(p, 32, 8)
        elif nombre == "BabyBear":
            caso = colision_acarreo(p, 16, 16)
        elif nombre == "M31":
            caso = colision_acarreo(p, 16, 16)
        elif nombre == "BN254":
            caso = colision_acarreo(p, 128, 2)
        else:
            caso = colision_acarreo(p, 128, 2)
        ley2.append({
            "cuerpo": nombre,
            "p": p,
            "p_hex": hex(p),
            "bits_p": p.bit_length(),
            "B": B_OBJETIVO,
            "w_safe": seguro,
            "caso_especifico": _resumen_colision(caso),
        })

    recibo = {
        "esquema": "auditoria-circuitos-fp/h-zk-port-5",
        "version": "1.0.0",
        "teorema": {
            "ley1_m_mink":
                "m_mink(p,w) = ceil(bit_length(p)/w) = floor(log2(p)/w)+1 "
                "= m_crit(p,w), identidad exacta",
            "ley1_m_vol":
                "m_vol(p,w) = min{m : (2^w - 1)^m > p}; la brecha "
                "m_vol - m_crit puede ser positiva",
            "ley1_resonancia":
                "Goldilocks w=32,m=3: norma 1 con (1,0,1)/(0,1,0); "
                "M31 w=16,m=3: norma 2 con (2,0,-1), no norma 1 en m=2",
            "ley2_cota":
                "C_(m-1) <= m(2^w - 1)^2; si es >= p, el coeficiente "
                "central puede plegarse modulo p",
            "ley2_w_safe":
                "w_safe(p,B) = max{w : m(2^w - 1)^2 < p, m = ceil(B/w)}; "
                "Delta_acarreo = p - 1 - m(2^w - 1)^2 >= 0",
            "ley2_modelo":
                "producto escolar con coeficientes en F_p y k_int=0: "
                "la identidad entera y el acarreo no se imponen; "
                "un range-check de coeficientes o la ligadura entera "
                "bloquea la colision",
        },
        "ley1": ley1,
        "ley2": ley2,
        "resonancias": {
            "goldilocks_w32": resonancia_goldilocks(),
            "m31_w16": resonancia_m31(),
        },
        "testigos_acarreo": {
            "goldilocks_w32_m8": _testigo_completo(
                colision_acarreo(GOLDILOCKS, 32, 8)),
            "babybear_w16_m16": _testigo_completo(
                colision_acarreo(BABYBEAR, 16, 16)),
        },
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
            w = fila["w"]
            if fila["m_crit"] != m_crit(p, w):
                fallos.append("ley1 m_crit no recomputa")
            if fila["m_mink"] != m_mink(p, w):
                fallos.append("ley1 m_mink no recomputa")
            if fila["m_vol"] != m_vol(p, w):
                fallos.append("ley1 m_vol no recomputa")
            if fila["m_mink"] != fila["m_crit"]:
                fallos.append("ley1 m_mink != m_crit")
            base = testigo_base(p, w)
            if fila["norma_linf_testigo_base"] != base["norma_linf"]:
                fallos.append("ley1 norma base no recomputa")
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("ley1 fila mal formada: %s" % error)
    for fila in recibo.get("ley2", []):
        try:
            p = fila["p"]
            esperado_w = w_safe(p, fila["B"])
            if fila["w_safe"] != esperado_w:
                fallos.append("ley2 w_safe no recomputa")
            caso = fila["caso_especifico"]
            if caso.get("colision"):
                if not caso.get("publico_igual"):
                    fallos.append("ley2 producto de campo distinto")
                if not caso.get("outs_distintos"):
                    fallos.append("ley2 outputs iguales")
                if not caso.get("carries_distintos"):
                    fallos.append("ley2 acarreos iguales")
                if caso.get("k_int") != 0:
                    fallos.append("ley2 k_int no es cero")
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("ley2 fila mal formada: %s" % error)
    try:
        for clave, (p, w, m) in {
            "goldilocks_w32_m8": (GOLDILOCKS, 32, 8),
            "babybear_w16_m16": (BABYBEAR, 16, 16),
        }.items():
            esperado_caso = colision_acarreo(p, w, m)
            if recibo["testigos_acarreo"][clave] != esperado_caso:
                fallos.append("%s no recomputa" % clave)
    except (KeyError, TypeError, ValueError) as error:
        fallos.append("testigos_acarreo mal formados: %s" % error)
    try:
        if recibo["resonancias"]["goldilocks_w32"] != resonancia_goldilocks():
            fallos.append("resonancia Goldilocks no recomputa")
        if recibo["resonancias"]["m31_w16"] != resonancia_m31():
            fallos.append("resonancia M31 no recomputa")
    except (KeyError, TypeError, ValueError) as error:
        fallos.append("resonancias mal formadas: %s" % error)
    return fallos


def _tabla(recibo):
    print("LEY 1: m_crit, m_mink y m_vol")
    print("%-12s %4s %7s %7s %6s %6s %18s"
          % ("cuerpo", "w", "m_crit", "m_mink", "m_vol", "brecha",
             "norma_base"))
    for fila in recibo["ley1"]:
        print("%-12s %4d %7d %7d %6d %6d %18d"
              % (fila["cuerpo"], fila["w"], fila["m_crit"],
                 fila["m_mink"], fila["m_vol"], fila["brecha_vol"],
                 fila["norma_linf_testigo_base"]))
    print("LEY 2: ancho seguro para B=256")
    print("%-12s %6s %7s %7s %8s %14s"
          % ("cuerpo", "bits_p", "w_safe", "m_safe", "M<p", "Delta_safe"))
    for fila in recibo["ley2"]:
        seguro = fila["w_safe"]
        print("%-12s %6d %7s %7s %8s %14s"
              % (fila["cuerpo"], fila["bits_p"], seguro["w_safe"],
                 seguro["m_safe"], seguro["seguro"],
                 seguro["delta_safe"]))
    print("Testigos de acarreo")
    for clave, caso in recibo["testigos_acarreo"].items():
        print("%-22s w=%d m=%d M-p=%d P=P'=%s outs!=%s carries!=%s"
              % (clave, caso["w"], caso["m"], caso["desborde"],
                 caso["publico_igual"], caso["outs_distintos"],
                 caso["carries_distintos"]))


def main(argv):
    parser = argparse.ArgumentParser(
        description="H_ZK_PORT_5: Minkowski-Solinas y acarreo")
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
        print("RC 0: recibo H_ZK_PORT_5 emitido en %s" % args.ruta)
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
        print("RC 1: recibo H_ZK_PORT_5 invalido")
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1
    _tabla(recibo)
    print("RC 0: H_ZK_PORT_5 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
