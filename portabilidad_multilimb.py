#!/usr/bin/env python3
"""H_ZK_PORT_4: acoplamiento multi-limb y nucleo reticular de acarreo.

Teorema exacto
--------------
Para ``m`` limbs ``L_j in [0, 2^w - 1]`` y pesos ``2^(j*w)``, la
representacion

    L -> sum_j 2^(j*w) L_j  (mod p)

es inyectiva si y solo si ``2^(w*m) <= p``. El entero
``sum_j 2^(j*w) L_j`` recorre exactamente ``[0, 2^(w*m) - 1]``; reducirlo
mod p es inyectivo justo cuando ese intervalo no contiene dos elementos
distintos separados por un multiplo no nulo de p.

Por tanto,

    m_crit(p, w) = floor(log2(p) / w) + 1.

El criterio con coeficientes en ``{-1, 0, 1}`` es necesario pero no
suficiente: el nucleo completo es la caja de diferencias
``[-(2^w - 1), 2^w - 1]^m``. Las relaciones resonantes (por ejemplo
``2^64 = 2^32 - 1`` en Goldilocks) producen colisiones de bajo soporte,
pero no bajan el umbral de ancho total.

Solo ``int``/``Fraction``, sin ``float``, sin reloj y sin red.
"""

import argparse
import hashlib
import json
import os
import sys

from portabilidad_cuerpos import floor_log2

RAIZ = os.path.dirname(os.path.abspath(__file__))
RUTA_RECIBO = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_MULTILIMB.json")

M31 = (1 << 31) - 1
BABYBEAR = (1 << 31) - (1 << 27) + 1
GOLDILOCKS = (1 << 64) - (1 << 32) + 1

MATRIZ = (
    ("M31", M31, 16),
    ("M31", M31, 30),
    ("M31", M31, 31),
    ("BabyBear", BABYBEAR, 16),
    ("BabyBear", BABYBEAR, 30),
    ("BabyBear", BABYBEAR, 31),
    ("Goldilocks", GOLDILOCKS, 32),
    ("Goldilocks", GOLDILOCKS, 63),
    ("Goldilocks", GOLDILOCKS, 64),
)


def _entero(valor):
    if isinstance(valor, bool) or not isinstance(valor, int):
        raise TypeError("se requiere int exacto")
    return valor


def m_crit(p, w):
    """Menor numero de palabras con colision, exacto y sin float."""
    p = _entero(p)
    w = _entero(w)
    if p <= 2:
        raise ValueError("p debe ser un primo impar")
    if w < 1:
        raise ValueError("w debe ser >= 1")
    return floor_log2(p) // w + 1


def nucleo_trivial(p, w, m):
    """El nucleo es trivial si y solo si 2^(w*m) <= p."""
    p = _entero(p)
    w = _entero(w)
    m = _entero(m)
    if m < 0:
        raise ValueError("m debe ser >= 0")
    return (1 << (w * m)) <= p


def digitos_base(x, w, m):
    """m digitos base 2^w de x, little-endian."""
    x = _entero(x)
    w = _entero(w)
    m = _entero(m)
    if x < 0:
        raise ValueError("x debe ser >= 0")
    if x >= (1 << (w * m)):
        raise ValueError("x no cabe en m palabras de w bits")
    mascara = (1 << w) - 1
    return [(x >> (j * w)) & mascara for j in range(m)]


def evaluar_limbs(p, w, limbs):
    """Suma entera y modular de una lista de limbs."""
    p = _entero(p)
    w = _entero(w)
    if not isinstance(limbs, (list, tuple)) or not limbs:
        raise ValueError("limbs debe ser una lista no vacia")
    for limb in limbs:
        limb = _entero(limb)
        if not 0 <= limb < (1 << w):
            raise ValueError("limb fuera de [0, 2^w - 1]")
    suma = sum((1 << (j * w)) * limb for j, limb in enumerate(limbs))
    return {
        "suma_entera": suma,
        "suma_mod_p": suma % p,
        "limbs_en_rango": True,
    }


def verificar_colision_limbs(p, w, limbs_a, limbs_b, publico):
    """Verifica una colision de dos vectores de limbs."""
    p = _entero(p)
    publico = _entero(publico)
    if len(limbs_a) != len(limbs_b):
        return {"valida": False, "fallos": ["longitudes distintas"]}
    ev_a = evaluar_limbs(p, w, limbs_a)
    ev_b = evaluar_limbs(p, w, limbs_b)
    fallos = []
    if limbs_a == limbs_b:
        fallos.append("limbs iguales")
    if ev_a["suma_mod_p"] != publico % p:
        fallos.append("limbs_a no representa el publico")
    if ev_b["suma_mod_p"] != publico % p:
        fallos.append("limbs_b no representa el publico")
    if ev_a["suma_mod_p"] != ev_b["suma_mod_p"]:
        fallos.append("sumas de campo distintas")
    return {
        "valida": not fallos,
        "fallos": fallos,
        "publico": publico,
        "suma_entera_a": ev_a["suma_entera"],
        "suma_entera_b": ev_b["suma_entera"],
        "suma_mod_p_a": ev_a["suma_mod_p"],
        "suma_mod_p_b": ev_b["suma_mod_p"],
        "delta_entero": ev_a["suma_entera"] - ev_b["suma_entera"],
        "k_int": 0,
    }


def colision_base(p, w, m):
    """Colision minima: los digitos base 2^w de p contra cero."""
    p = _entero(p)
    w = _entero(w)
    m = _entero(m)
    if nucleo_trivial(p, w, m):
        return {
            "colision": False,
            "m": m,
            "w": w,
            "razon": "2^(w*m) <= p: el nucleo es trivial",
        }
    limbs_p = digitos_base(p, w, m)
    limbs_0 = [0] * m
    verificacion = verificar_colision_limbs(p, w, limbs_p, limbs_0, 0)
    return {
        "colision": verificacion["valida"],
        "m": m,
        "w": w,
        "limbs_a": limbs_p,
        "limbs_b": limbs_0,
        "delta": [a - b for a, b in zip(limbs_p, limbs_0)],
        "publico": 0,
        "suma_entera_a": verificacion["suma_entera_a"],
        "suma_entera_b": verificacion["suma_entera_b"],
        "suma_mod_p": verificacion["suma_mod_p_a"],
        "delta_entero": verificacion["delta_entero"],
        "k_int": 0,
        "max_abs_delta": max(abs(a - b) for a, b in zip(limbs_p, limbs_0)),
        "verificacion": verificacion,
    }


def _bits_de(limb, w):
    return [(limb >> i) & 1 for i in range(w)]


def colision_resonante_goldilocks():
    """Testigo de 3 palabras de 32 bits: (1,0,1) vs (0,1,0)."""
    p = GOLDILOCKS
    w = 32
    m = 3
    limbs_a = [1, 0, 1]
    limbs_b = [0, 1, 0]
    publico = 1 << 32
    pesos = [(1 << (j * w)) % p for j in range(m)]
    suma_campo_a = sum(pesos[j] * limbs_a[j] for j in range(m)) % p
    suma_campo_b = sum(pesos[j] * limbs_b[j] for j in range(m)) % p
    verificacion = verificar_colision_limbs(
        p, w, limbs_a, limbs_b, publico)
    bits_a = [_bits_de(limb, w) for limb in limbs_a]
    bits_b = [_bits_de(limb, w) for limb in limbs_b]
    return {
        "p": p,
        "p_hex": hex(p),
        "w": w,
        "m": m,
        "m_crit": m_crit(p, w),
        "es_minima": m == m_crit(p, w),
        "publico": publico,
        "pesos": pesos,
        "limbs_a": limbs_a,
        "limbs_b": limbs_b,
        "bits_a": bits_a,
        "bits_b": bits_b,
        "delta": [a - b for a, b in zip(limbs_a, limbs_b)],
        "suma_campo_a": suma_campo_a,
        "suma_campo_b": suma_campo_b,
        "suma_entera_a": verificacion["suma_entera_a"],
        "suma_entera_b": verificacion["suma_entera_b"],
        "delta_entero": verificacion["delta_entero"],
        "delta_es_multiplo_p": verificacion["delta_entero"] % p == 0,
        "k_int": 0,
        "restricciones": {
            "booleanas_limbs": m * w,
            "descomposicion_limbs": m,
            "ecuacion_global": 1,
            "total": m * w + m + 1,
            "k_int": 0,
        },
        "verificacion": verificacion,
    }


def sha256_canonico(objeto):
    copia = {clave: valor for clave, valor in objeto.items()
             if clave != "sha256"}
    texto = json.dumps(copia, sort_keys=True, separators=(",", ":"),
                       ensure_ascii=False)
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def construir_recibo():
    """Construye el recibo determinista de H_ZK_PORT_4."""
    matriz = []
    for nombre, p, w in MATRIZ:
        n_crit = floor_log2(p - 1)
        m = m_crit(p, w)
        base = colision_base(p, w, m)
        matriz.append({
            "cuerpo": nombre,
            "p": p,
            "p_hex": hex(p),
            "bits_p": p.bit_length(),
            "w": w,
            "n_crit": n_crit,
            "w_menor_que_n_crit": w < n_crit,
            "m_crit": m,
            "nucleo_m_menos_1_trivial": nucleo_trivial(p, w, m - 1),
            "nucleo_m_trivial": nucleo_trivial(p, w, m),
            "colision": base,
        })
    recibo = {
        "esquema": "auditoria-circuitos-fp/h-zk-port-4",
        "version": "1.0.0",
        "teorema": {
            "inyectividad":
                "La representacion de m limbs de w bits es inyectiva mod p "
                "si y solo si 2^(w*m) <= p",
            "m_crit":
                "m_crit(p,w) = floor(log2(p)/w) + 1",
            "nucleo":
                "Lambda_p(w,m) = {Delta in [-(2^w-1), 2^w-1]^m : "
                "sum_j 2^(j*w) Delta_j = 0 mod p}; trivial si y solo si "
                "2^(w*m) <= p",
            "subconjunto_pm1":
                "El criterio con coeficientes en {-1,0,1} es necesario "
                "pero no suficiente: el nucleo completo admite coeficientes "
                "hasta 2^w - 1",
            "resonancia":
                "Relaciones como 2^64 = 2^32 - 1 producen colisiones de "
                "bajo soporte, pero no bajan el umbral de ancho total",
        },
        "matriz": matriz,
        "goldilocks_32_resonante": colision_resonante_goldilocks(),
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo):
    """Verifica el recibo y recomputa cada colision."""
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
    for fila in recibo.get("matriz", []):
        try:
            p = fila["p"]
            w = fila["w"]
            m = fila["m_crit"]
            base = fila["colision"]
            if not base["colision"]:
                fallos.append("%s/w=%d: no hay colision" % (
                    fila.get("cuerpo"), w))
                continue
            verificacion = verificar_colision_limbs(
                p, w, base["limbs_a"], base["limbs_b"], base["publico"])
            if not verificacion["valida"]:
                fallos.append("%s/w=%d: colision invalida" % (
                    fila.get("cuerpo"), w))
            if nucleo_trivial(p, w, m - 1):
                pass
            else:
                fallos.append("%s/w=%d: m_crit no es minimo" % (
                    fila.get("cuerpo"), w))
            if not nucleo_trivial(p, w, m):
                pass
            else:
                fallos.append("%s/w=%d: m_crit no colisiona" % (
                    fila.get("cuerpo"), w))
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("fila mal formada: %s" % error)
    try:
        resonante = recibo["goldilocks_32_resonante"]
        verificacion = verificar_colision_limbs(
            resonante["p"], resonante["w"], resonante["limbs_a"],
            resonante["limbs_b"], resonante["publico"])
        if not verificacion["valida"]:
            fallos.append("goldilocks_32_resonante: colision invalida")
        if resonante["m_crit"] != 2 or resonante["m"] != 3:
            fallos.append("goldilocks_32_resonante: umbral esperado 2/3")
        if not resonante["delta_es_multiplo_p"]:
            fallos.append("goldilocks_32_resonante: delta no es multiplo de p")
    except (KeyError, TypeError, ValueError) as error:
        fallos.append("resonante mal formado: %s" % error)
    return fallos


def _tabla(recibo):
    print("%-12s %6s %3s %7s %7s %9s %11s %12s"
          % ("cuerpo", "bits_p", "w", "n_crit", "m_crit", "w<n_crit",
             "nucleo(m-1)", "max|Delta|"))
    for fila in recibo["matriz"]:
        print("%-12s %6d %3d %7d %7d %9s %11s %12d"
              % (fila["cuerpo"], fila["bits_p"], fila["w"],
                 fila["n_crit"], fila["m_crit"],
                 fila["w_menor_que_n_crit"],
                 fila["nucleo_m_menos_1_trivial"],
                 fila["colision"]["max_abs_delta"]))
    resonante = recibo["goldilocks_32_resonante"]
    print("Goldilocks w=32 resonante: m=%d, m_crit=%d, minima=%s"
          % (resonante["m"], resonante["m_crit"], resonante["es_minima"]))


def main(argv):
    parser = argparse.ArgumentParser(
        description="H_ZK_PORT_4: multi-limb y nucleo reticular de acarreo")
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
        print("RC 0: recibo H_ZK_PORT_4 emitido en %s" % args.ruta)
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
        print("RC 1: recibo H_ZK_PORT_4 invalido")
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1
    _tabla(recibo)
    print("RC 0: H_ZK_PORT_4 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
