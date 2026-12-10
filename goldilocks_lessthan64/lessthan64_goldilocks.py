#!/usr/bin/env python3
"""S1a: colision modular de LessThan(64) en Goldilocks.

Modelo R1CS minimo y autocontenido del gadget ``LessThan(64)`` sobre

    p = 2^64 - 2^32 + 1.

La constante ``2^64`` se pliega a ``2^32 - 1``. El testigo usa 65 bits
para la diferencia ``a + 2^64 - b``, pero ``2^65 > p``: la descomposicion
no es unica. Los bits de ``0`` y los bits de ``p`` suman ``0`` y ``p``,
ambos congruentes con cero, y ambos dejan ``bit_64 = 0``. El resultado es
un par de testigos distintos con el mismo vector publico y ``k_int = 0``.

Solo ``int``, sin ``float``, sin red y sin reloj.
"""

import argparse
import hashlib
import json
import os
import sys

#: Primo de Goldilocks.
P = (1 << 64) - (1 << 32) + 1

#: Bits de la comparacion.
N_BITS = 64

#: Bits del testigo: uno mas que la comparacion.
N_BITS_TESTIGO = N_BITS + 1

#: Plegado modular de la constante ``2^64``.
DOS_A_64_MOD_P = (1 << 64) % P

#: Restricciones de levantamiento entero. El gadget solo impone la
#: ecuacion de campo, de modo que ``k_int = 0``.
RESTRICCIONES_ENTERAS = ()

#: Numero de restricciones enteras del modelo.
K_INT = len(RESTRICCIONES_ENTERAS)

#: Disposicion de cables: 0 constante, 1 ``a``, 2 ``b``, 3 ``out``,
#: 4..4+64 bits privados.
IDX_CONST = 0
IDX_A = 1
IDX_B = 2
IDX_OUT = 3
IDX_BITS = 4
N_CABLES = IDX_BITS + N_BITS_TESTIGO

RUTA_RECIBO = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "RECIBOS_S1A.json")


def bits_de(valor):
    """Descompone ``valor`` en ``N_BITS_TESTIGO`` bits, de menor a mayor."""
    if not isinstance(valor, int) or isinstance(valor, bool):
        raise AssertionError("se esperaba un entero")
    if valor < 0 or valor >= (1 << N_BITS_TESTIGO):
        raise AssertionError("valor fuera del rango de %d bits"
                             % N_BITS_TESTIGO)
    return [(valor >> i) & 1 for i in range(N_BITS_TESTIGO)]


def testigo(bits, a=0, b=DOS_A_64_MOD_P):
    """Construye el vector de cables a partir de los bits privados."""
    if len(bits) != N_BITS_TESTIGO:
        raise AssertionError("se esperaban %d bits" % N_BITS_TESTIGO)
    out = (1 - bits[N_BITS]) % P
    return [1, a % P, b % P, out] + [int(bit) % P for bit in bits]


def publico(w):
    """Vector publico ``(a, b, out)`` del testigo."""
    return {"a": w[IDX_A], "b": w[IDX_B], "out": w[IDX_OUT]}


def evaluar_testigo(w):
    """Comprueba las 67 restricciones del modelo sobre un testigo."""
    fallos = []
    if not isinstance(w, list) or len(w) != N_CABLES:
        return {
            "valido": False,
            "fallos": ["el testigo debe ser una lista de %d cables" % N_CABLES],
            "suma_entera": None,
            "suma_mod_p": None,
            "bit_64": None,
            "booleana": False,
            "ecuacion_campo": False,
            "salida": False,
        }
    if any(not isinstance(x, int) or isinstance(x, bool) for x in w):
        fallos.append("todos los cables deben ser enteros")
    if any(x < 0 or x >= P for x in w):
        fallos.append("algun cable no esta reducido en [0, p-1]")
    if fallos:
        return {
            "valido": False,
            "fallos": fallos,
            "suma_entera": None,
            "suma_mod_p": None,
            "bit_64": None,
            "booleana": False,
            "ecuacion_campo": False,
            "salida": False,
        }

    bits = w[IDX_BITS:]
    booleana = all((bit * bit - bit) % P == 0 for bit in bits)
    if not booleana:
        fallos.append("alguna restriccion booleana falla")

    suma_entera = sum((1 << i) * bits[i] for i in range(N_BITS_TESTIGO))
    objetivo = (w[IDX_A] + DOS_A_64_MOD_P - w[IDX_B]) % P
    ecuacion_campo = (suma_entera - objetivo) % P == 0
    if not ecuacion_campo:
        fallos.append("la ecuacion de campo no se cumple")

    salida = (w[IDX_OUT] + bits[N_BITS] - 1) % P == 0
    if not salida:
        fallos.append("la atadura de salida no se cumple")

    return {
        "valido": not fallos,
        "fallos": fallos,
        "suma_entera": suma_entera,
        "suma_mod_p": suma_entera % P,
        "bit_64": bits[N_BITS],
        "booleana": booleana,
        "ecuacion_campo": ecuacion_campo,
        "salida": salida,
    }


def sha256_canonico(objeto):
    """sha256 del JSON canonico, excluyendo el propio campo ``sha256``."""
    copia = {clave: valor for clave, valor in objeto.items()
             if clave != "sha256"}
    texto = json.dumps(copia, sort_keys=True, separators=(",", ":"),
                       ensure_ascii=False)
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def construir_recibo():
    """Construye el recibo S1a completo y determinista."""
    w = testigo(bits_de(0))
    w_prima = testigo(bits_de(P))
    informe_w = evaluar_testigo(w)
    informe_w_prima = evaluar_testigo(w_prima)
    if not informe_w["valido"] or not informe_w_prima["valido"]:
        raise AssertionError("los testigos canonicos no son validos")
    if w == w_prima:
        raise AssertionError("los testigos canonicos no son distintos")
    if publico(w) != publico(w_prima):
        raise AssertionError("los testigos no comparten el vector publico")
    if informe_w["bit_64"] != informe_w_prima["bit_64"]:
        raise AssertionError("los testigos no comparten la salida")
    if K_INT != 0:
        raise AssertionError("el modelo debe tener k_int = 0")

    recibo = {
        "esquema": "auditoria-circuitos-fp/s1a-goldilocks-lessthan64",
        "version": "1.0.0",
        "campo": {
            "nombre": "Goldilocks",
            "p": P,
            "p_hex": hex(P),
            "dos_a_64_mod_p": DOS_A_64_MOD_P,
            "identidad": "2^64 = 2^32 - 1 (mod p)",
        },
        "gadget": {
            "nombre": "LessThan",
            "n": N_BITS,
            "bits_testigo": N_BITS_TESTIGO,
            "constante_plegada": DOS_A_64_MOD_P,
            "condicion_soundness": "2^(n+1) <= p",
            "condicion_cumplida": (1 << N_BITS_TESTIGO) <= P,
        },
        "k_int": K_INT,
        "publico": publico(w),
        "testigos": {
            "w": {
                "bits": w[IDX_BITS:],
                "suma_entera": informe_w["suma_entera"],
                "suma_mod_p": informe_w["suma_mod_p"],
                "bit_64": informe_w["bit_64"],
            },
            "w_prima": {
                "bits": w_prima[IDX_BITS:],
                "suma_entera": informe_w_prima["suma_entera"],
                "suma_mod_p": informe_w_prima["suma_mod_p"],
                "bit_64": informe_w_prima["bit_64"],
            },
        },
        "verificacion": {
            "w_valido": informe_w["valido"],
            "w_prima_valido": informe_w_prima["valido"],
            "publico_igual": publico(w) == publico(w_prima),
            "distintos": w != w_prima,
            "mismo_out": informe_w["bit_64"] == informe_w_prima["bit_64"],
            "k_int_cero": K_INT == 0,
            "colision": True,
        },
        "conteo_restricciones": {
            "booleanas": N_BITS_TESTIGO,
            "ecuacion_campo": 1,
            "atadura_salida": 1,
            "total": N_BITS_TESTIGO + 2,
        },
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo):
    """Devuelve la lista de fallos del recibo, vacia si es valido."""
    if not isinstance(recibo, dict):
        return ["el recibo no es un objeto JSON"]
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("el sha256 no coincide con el contenido canonico")
    esperado = construir_recibo()
    if recibo != esperado:
        for clave in sorted(set(recibo) | set(esperado)):
            if recibo.get(clave) != esperado.get(clave):
                fallos.append("%s no coincide con la construccion canonica"
                              % clave)
    return fallos


def _leer_recibo(ruta):
    with open(ruta, "r", encoding="utf-8") as f:
        return json.load(f)


def _escribir_recibo(ruta, recibo):
    with open(ruta, "w", encoding="utf-8", newline="\n") as f:
        f.write(json.dumps(recibo, indent=2, sort_keys=True,
                           ensure_ascii=False) + "\n")


def main(argv):
    parser = argparse.ArgumentParser(
        prog="lessthan64_goldilocks.py",
        description="Colision S1a de LessThan(64) en Goldilocks.")
    grupo = parser.add_mutually_exclusive_group(required=True)
    grupo.add_argument("--emitir", action="store_true",
                       help="escribe el recibo canonico")
    grupo.add_argument("--check", action="store_true",
                       help="verifica el recibo canonico")
    parser.add_argument("--ruta", default=RUTA_RECIBO,
                        help="ruta del recibo (por defecto RECIBOS_S1A.json)")
    args = parser.parse_args(argv)

    if args.emitir:
        recibo = construir_recibo()
        _escribir_recibo(args.ruta, recibo)
        print("RC 0: recibo emitido en %s" % args.ruta)
        print("sha256: %s" % recibo["sha256"])
        return 0

    try:
        recibo = _leer_recibo(args.ruta)
    except (OSError, ValueError) as error:
        print("RC 1: recibo ilegible: %s" % error)
        return 1
    fallos = verificar_recibo(recibo)
    if fallos:
        print("RC 1: recibo S1a invalido con %d fallo(s)" % len(fallos))
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1
    print("p = %d (%s)" % (P, hex(P)))
    print("2^64 mod p = %d" % DOS_A_64_MOD_P)
    print("publico = a=%d, b=%d, out=%d"
          % (recibo["publico"]["a"], recibo["publico"]["b"],
             recibo["publico"]["out"]))
    print("k_int = %d" % recibo["k_int"])
    print("w: suma_entera=%d, suma_mod_p=%d, bit_64=%d"
          % (recibo["testigos"]["w"]["suma_entera"],
             recibo["testigos"]["w"]["suma_mod_p"],
             recibo["testigos"]["w"]["bit_64"]))
    print("w_prima: suma_entera=%d, suma_mod_p=%d, bit_64=%d"
          % (recibo["testigos"]["w_prima"]["suma_entera"],
             recibo["testigos"]["w_prima"]["suma_mod_p"],
             recibo["testigos"]["w_prima"]["bit_64"]))
    print("RC 0: recibo S1a valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
