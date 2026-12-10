#!/usr/bin/env python3
"""H_ZK_PORT_3: portabilidad exacta entre cuerpos primos.

Ley de inyectividad
-------------------
Para bits ``b_0, ..., b_{k-1}`` y ``Phi_k(b) = sum 2^i b_i mod p``:

    Phi_k es inyectiva  <=>  2^k <= p.

``LessThan(n)`` usa ``k = n + 1`` bits, asi que el umbral de
descomposicion es ``n_crit(p) = floor(log2(p - 1))``.

El par ``0 / p`` cambia el bit ``n`` cuando ``p >= 2^n``. Por eso la
colision con la misma salida publica aparece un bit despues:

    n_salida(p) = n_crit(p) + 1.

S1a (Goldilocks, ``n = 64``) es exactamente ``n_salida(63) = 64``.

Margen entero
-------------
Para una forma lineal con dominios acotados,

    Delta_p = p - 1 - (M_max - M_min).

``Delta_p >= 0`` garantiza que la envolvente entera no se pliega.

Solo ``int``/``Fraction``, sin ``float``, sin reloj y sin red.
"""

import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction

RAIZ = os.path.dirname(os.path.abspath(__file__))
RUTA_RECIBO = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_CUERPOS.json")

CUERPOS = (
    {"id": "M31", "nombre": "Mersenne-31", "tipo": "base",
     "p": (1 << 31) - 1},
    {"id": "BabyBear", "nombre": "BabyBear", "tipo": "base",
     "p": (1 << 31) - (1 << 27) + 1},
    {"id": "Goldilocks", "nombre": "Goldilocks", "tipo": "base",
     "p": (1 << 64) - (1 << 32) + 1},
    {"id": "BN254", "nombre": "BN254 (escalar)", "tipo": "escalar",
     "p": 21888242871839275222246405745257275088548364400416034343698204186575808495617},
    {"id": "BLS12-381", "nombre": "BLS12-381 (escalar)", "tipo": "escalar",
     "p": 52435875175126190479447740508185965837690552500527637822603658699938581184513},
)


def _entero(valor):
    """Valida un entero exacto (no bool, no float)."""
    if isinstance(valor, bool) or not isinstance(valor, int):
        raise TypeError("se requiere int exacto")
    return valor


def _fraccion(valor):
    """Convierte int o Fraction a Fraction exacta."""
    if isinstance(valor, Fraction):
        return valor
    if isinstance(valor, int) and not isinstance(valor, bool):
        return Fraction(valor, 1)
    raise TypeError("se requiere int o Fraction")


def floor_log2(n):
    """floor(log2(n)) exacto, sin float."""
    n = _entero(n)
    if n <= 0:
        raise ValueError("floor_log2 requiere n > 0")
    return n.bit_length() - 1


def umbral_critico(p):
    """Umbrales exactos de descomposicion y de misma salida."""
    p = _entero(p)
    if p <= 2:
        raise ValueError("p debe ser un primo impar")
    n_crit = floor_log2(p - 1)
    return {
        "p": p,
        "p_hex": hex(p),
        "bits_p": p.bit_length(),
        "n_crit": n_crit,
        "k_crit": n_crit + 1,
        "n_sano": n_crit - 1,
        "k_sano": n_crit,
        "n_salida": n_crit + 1,
        "k_salida": n_crit + 2,
        "dos_a_n_crit": 1 << n_crit,
        "dos_a_n_crit_mas_1": 1 << (n_crit + 1),
        "dos_a_n_salida": 1 << (n_crit + 2),
        "n_sano_inyectivo": (1 << n_crit) <= p,
        "n_crit_no_inyectivo": (1 << (n_crit + 1)) > p,
        "n_salida_conserva_out": p < (1 << (n_crit + 1)),
        "p_menor_que_dos_a_n_salida": p < (1 << (n_crit + 2)),
    }


def margen_entero(coeficientes, dominios, p):
    """Margen exacto de no-plegado para una forma lineal.

    ``dominios`` es una lista de pares ``(L_j, U_j)``. Cada coeficiente
    puede ser ``int`` o ``Fraction``. Devuelve ``M_min``, ``M_max``,
    ``W = M_max - M_min`` y ``Delta_p = p - 1 - W`` como cadenas
    exactas.
    """
    if len(coeficientes) != len(dominios):
        raise ValueError("coeficientes y dominios deben tener igual longitud")
    p = _fraccion(p)
    minimo = Fraction(0, 1)
    maximo = Fraction(0, 1)
    for coeficiente, dominio in zip(coeficientes, dominios):
        if len(dominio) != 2:
            raise ValueError("cada dominio debe ser (L, U)")
        c = _fraccion(coeficiente)
        inferior = _fraccion(dominio[0])
        superior = _fraccion(dominio[1])
        if inferior > superior:
            raise ValueError("dominio con L > U")
        if c >= 0:
            minimo += c * inferior
            maximo += c * superior
        else:
            minimo += c * superior
            maximo += c * inferior
    ancho = maximo - minimo
    delta = (p - 1) - ancho
    return {
        "M_min": str(minimo),
        "M_max": str(maximo),
        "W": str(ancho),
        "Delta_p": str(delta),
        "sin_plegado": ancho < p,
        "delta_no_negativo": delta >= 0,
        "p": str(p),
    }


def evaluar_lessthan(p, n, w):
    """Evalua un testigo completo de ``LessThan(n)`` sobre ``p``."""
    p = _entero(p)
    n = _entero(n)
    if n < 1:
        raise ValueError("n debe ser >= 1")
    k = n + 1
    fallos = []
    if not isinstance(w, list) or len(w) != 4 + k:
        return {"valido": False, "fallos": ["longitud de testigo"]}
    if any(isinstance(x, bool) or not isinstance(x, int) for x in w):
        return {"valido": False, "fallos": ["cable no entero"]}
    if w[0] != 1:
        fallos.append("cable constante distinto de 1")
    a, b, out = w[1], w[2], w[3]
    bits = w[4:]
    if not 0 <= a < p:
        fallos.append("a fuera de F_p")
    if not 0 <= b < p:
        fallos.append("b fuera de F_p")
    if out not in (0, 1):
        fallos.append("out no booleano")
    if any(bit not in (0, 1) for bit in bits):
        fallos.append("bit no booleano")
    suma = sum((1 << i) * bits[i] for i in range(k))
    objetivo = (a + ((1 << n) % p) - b) % p
    ecuacion = (suma - objetivo) % p == 0
    atadura = (out + bits[n] - 1) % p == 0
    if not ecuacion:
        fallos.append("ecuacion de campo")
    if not atadura:
        fallos.append("atadura de salida")
    return {
        "valido": not fallos,
        "fallos": fallos,
        "suma_entera": suma,
        "suma_mod_p": suma % p,
        "objetivo_mod_p": objetivo,
        "bit_n": bits[n],
        "out": out,
    }


def _testigo_desde_bits(a, b, bits):
    n = len(bits) - 1
    out = 1 - bits[n]
    return [1, a, b, out] + list(bits)


def sintetizar_testigos(p, n, misma_salida=False):
    """Sintetiza el par ``0 / p`` para ``LessThan(n)``.

    Con ``misma_salida=False`` detecta la colision de descomposicion en
    ``n >= n_crit``. Con ``misma_salida=True`` exige que el bit ``n``
    coincida, lo que ocurre en ``n >= n_crit + 1``.
    """
    p = _entero(p)
    n = _entero(n)
    if n < 1:
        raise ValueError("n debe ser >= 1")
    k = n + 1
    if (1 << k) <= p:
        return {
            "n": n,
            "k": k,
            "colision": False,
            "misma_salida": False,
            "razon": "2^k <= p: Phi_k es inyectiva",
        }
    if misma_salida and not (p < (1 << n)):
        return {
            "n": n,
            "k": k,
            "colision": False,
            "misma_salida": False,
            "razon": "p >= 2^n: el par 0/p cambia el bit n",
        }
    if p >= (1 << k):
        raise ValueError("p no cabe en k bits")
    a = 0
    b = (1 << n) % p
    bits_w = [0] * k
    bits_wp = [(p >> i) & 1 for i in range(k)]
    w = _testigo_desde_bits(a, b, bits_w)
    wp = _testigo_desde_bits(a, b, bits_wp)
    ev_w = evaluar_lessthan(p, n, w)
    ev_wp = evaluar_lessthan(p, n, wp)
    out_igual = w[3] == wp[3]
    valido = ev_w["valido"] and ev_wp["valido"] and w != wp
    if misma_salida:
        valido = valido and out_igual
    return {
        "n": n,
        "k": k,
        "misma_salida": out_igual,
        "colision": valido,
        "publico": {"a": a, "b": b},
        "w": {
            "cables": w,
            "bits": bits_w,
            "suma_entera": ev_w["suma_entera"],
            "suma_mod_p": ev_w["suma_mod_p"],
            "bit_n": ev_w["bit_n"],
            "out": ev_w["out"],
            "valido": ev_w["valido"],
        },
        "w_prima": {
            "cables": wp,
            "bits": bits_wp,
            "suma_entera": ev_wp["suma_entera"],
            "suma_mod_p": ev_wp["suma_mod_p"],
            "bit_n": ev_wp["bit_n"],
            "out": ev_wp["out"],
            "valido": ev_wp["valido"],
        },
        "w_distintos": w != wp,
        "k_int": 0,
    }


def sha256_canonico(objeto):
    """sha256 de un objeto JSON sin el campo ``sha256``."""
    copia = {clave: valor for clave, valor in objeto.items()
             if clave != "sha256"}
    texto = json.dumps(copia, sort_keys=True, separators=(",", ":"),
                       ensure_ascii=False)
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def construir_recibo():
    """Construye el recibo determinista de H_ZK_PORT_3."""
    cuerpos = []
    for cuerpo in CUERPOS:
        p = cuerpo["p"]
        u = umbral_critico(p)
        n_crit = u["n_crit"]
        syn_sano = sintetizar_testigos(p, n_crit - 1, misma_salida=False)
        syn_crit = sintetizar_testigos(p, n_crit, misma_salida=False)
        syn_salida = sintetizar_testigos(p, n_crit + 1, misma_salida=True)
        margen_sano = margen_entero(
            [1 << i for i in range(n_crit)], [(0, 1)] * n_crit, p)
        margen_crit = margen_entero(
            [1 << i for i in range(n_crit + 1)], [(0, 1)] * (n_crit + 1), p)
        margen_salida = margen_entero(
            [1 << i for i in range(n_crit + 2)], [(0, 1)] * (n_crit + 2), p)
        cuerpos.append({
            "id": cuerpo["id"],
            "nombre": cuerpo["nombre"],
            "tipo": cuerpo["tipo"],
            "p": p,
            "p_hex": hex(p),
            "bits_p": p.bit_length(),
            "umbral": u,
            "transicion": {
                "n_sano": {
                    "n": n_crit - 1,
                    "k": n_crit,
                    "margen": margen_sano,
                    "colision": syn_sano["colision"],
                },
                "n_crit": {
                    "n": n_crit,
                    "k": n_crit + 1,
                    "margen": margen_crit,
                    "colision": syn_crit["colision"],
                    "misma_salida": syn_crit["misma_salida"],
                },
                "n_salida": {
                    "n": n_crit + 1,
                    "k": n_crit + 2,
                    "margen": margen_salida,
                    "colision": syn_salida["colision"],
                    "misma_salida": syn_salida["misma_salida"],
                },
            },
            "testigos": {
                "n_crit": syn_crit,
                "n_salida": syn_salida,
            },
        })
    recibo = {
        "esquema": "auditoria-circuitos-fp/h-zk-port-3",
        "version": "1.0.0",
        "ley": {
            "inyectividad": "Phi_k es inyectiva si y solo si 2^k <= p",
            "umbral_descomposicion":
                "n_crit(p) = floor(log2(p - 1)); LessThan(n) usa n+1 bits",
            "umbral_misma_salida":
                "n_salida(p) = n_crit(p) + 1; el par 0/p conserva el bit n",
            "margen_entero":
                "Delta_p = p - 1 - (M_max - M_min); sin plegado si Delta_p >= 0",
            "s1a_goldilocks":
                "Goldilocks n_crit=63, n_salida=64; S1a usa n=64",
        },
        "cuerpos": cuerpos,
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo):
    """Verifica el recibo y recomputa los testigos."""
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
    for cuerpo in recibo.get("cuerpos", []):
        try:
            p = cuerpo["p"]
            n_crit = cuerpo["umbral"]["n_crit"]
            for clave, n, misma in (("n_crit", n_crit, False),
                                    ("n_salida", n_crit + 1, True)):
                bloque = cuerpo["testigos"][clave]
                w = bloque["w"]["cables"]
                wp = bloque["w_prima"]["cables"]
                ev_w = evaluar_lessthan(p, n, w)
                ev_wp = evaluar_lessthan(p, n, wp)
                if not ev_w["valido"] or not ev_wp["valido"]:
                    fallos.append("%s/%s: testigo invalido"
                                  % (cuerpo.get("id"), clave))
                if w == wp:
                    fallos.append("%s/%s: testigos iguales"
                                  % (cuerpo.get("id"), clave))
                if w[1:3] != wp[1:3]:
                    fallos.append("%s/%s: publico distinto"
                                  % (cuerpo.get("id"), clave))
                if misma and w[3] != wp[3]:
                    fallos.append("%s/%s: salida distinta"
                                  % (cuerpo.get("id"), clave))
                if bloque.get("k_int") != 0:
                    fallos.append("%s/%s: k_int distinto de 0"
                                  % (cuerpo.get("id"), clave))
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("cuerpo mal formado: %s" % error)
    return fallos


def _tabla(recibo):
    print("%-12s %6s %7s %7s %8s %14s %8s %9s"
          % ("cuerpo", "bits_p", "n_crit", "n_sano", "n_salida",
             "Delta_crit", "col_crit", "col_salida"))
    for cuerpo in recibo["cuerpos"]:
        u = cuerpo["umbral"]
        transicion = cuerpo["transicion"]
        print("%-12s %6d %7d %7d %8d %14s %8s %9s"
              % (cuerpo["id"], cuerpo["bits_p"], u["n_crit"],
                 transicion["n_sano"]["n"], transicion["n_salida"]["n"],
                 transicion["n_crit"]["margen"]["Delta_p"],
                 transicion["n_crit"]["colision"],
                 transicion["n_salida"]["colision"]))


def main(argv):
    parser = argparse.ArgumentParser(
        description="H_ZK_PORT_3: portabilidad exacta entre cuerpos primos")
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
        print("RC 0: recibo H_ZK_PORT_3 emitido en %s" % args.ruta)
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
        print("RC 1: recibo H_ZK_PORT_3 invalido")
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1
    _tabla(recibo)
    print("RC 0: H_ZK_PORT_3 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
