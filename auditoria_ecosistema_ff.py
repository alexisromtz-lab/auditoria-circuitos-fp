#!/usr/bin/env python3
"""H_ZK_ECO_1: traductor y auditor de ecosistema FF.

Capa de traduccion entre las convenciones nativas de cuatro familias de
implementaciones de aritmetica emulada y el Modelo B certificado en
``H_ZK_PORT_19``/``H_ZK_PORT_20``/``H_ZK_PORT_21``.

Regla de oro (sin falsos positivos): este modulo **no adivina** parametros
de ninguna libreria.  Los parametros nativos son entradas declaradas, con
procedencia explicita.  Sin parametros confirmados el veredicto es
``INDETERMINADO`` y el recibo sellado no contiene ninguna cifra atribuida a
una libreria.  Con parametros confirmados (``confirmado: true``) el
veredicto es ``PASS``/``FALLA``; con parametros no confirmados es
``PROYECCION-PASS``/``PROYECCION-FALLA`` y nunca se sella.

Semantica del veredicto.  Para ``(p, M, w, m)`` el certificado fija
``t_min``: el menor tamano de lote para el que existe un testigo en la caja
``[-(m L + 1), t m L]``.  Una implementacion que declara una cota de acarreo
de ``bits_check`` bits admite lotes hasta

    t_equiv = (2^bits_check - 1) // (m L),

pues ``K_max(t) = t m L`` (lema de ``H_ZK_PORT_20``).  Si
``t_equiv < t_min`` la instancia acotada no admite testigo: la caja
declarada es insatisfacible.  Si ``t_equiv >= t_min`` el margen
``t_equiv - t_min`` son los productos que se pueden encadenar antes de
forzar reduccion.

Traduccion por familia (formulas declaradas, no verificadas contra codigo):

    gnark (emulated)     bits_check = NbBits + MaxOverflow
    circom-ecdsa         bits_check = argumento de LessThan(...)
    halo2-lib (CRT)      bits_check = max_limb_bits
    plonky3 / sp1        bits_check = ancho del range-check de carry

Los nombres de campo se citan como referencia de API y quedan marcados
``campos_confirmados: false``: hay que cotejarlos contra el tag auditado.

Solo biblioteca estandar, aritmetica entera exacta, cero ``float``.
"""

import argparse
import json
import os
import sys

import portabilidad_ff_batch as lote
import portabilidad_ff_c3_poliedro as c3p

RAIZ_ESQ = "auditoria-circuitos-fp"
ESQUEMA = RAIZ_ESQ + "/h-zk-eco-1"
VERSION = "1.0.0"
RUTA_RECIBO = "RECIBO_AUDITORIA_ECOSISTEMA_FF.json"
RUTA_19 = "RECIBO_PORTABILIDAD_FF_C3_DIRECTO.json"
RUTA_C2 = "RECIBO_PORTABILIDAD_FF_C2_LIMITE.json"
RUTA_BORRADORES = os.path.join("docs", "publicaciones", "borradores",
                               "h-zk-eco-1")

M_EXTERNO = lote.M_EXTERNO
B_OBJETIVO = lote.B_OBJETIVO

CUERPOS = {
    "M31": lote.M31,
    "BabyBear": lote.BABYBEAR,
    "Goldilocks": lote.GOLDILOCKS,
    "BN254": lote.BN254,
    "BLS12-381": lote.BLS12_381,
    "Ed25519": 2 ** 255 - 19,
    "secp256k1": 2 ** 256 - 2 ** 32 - 977,
    "P-256": 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1,
    "M131": 2 ** 131 - 1,
}

REFERENCIA = lote.CASOS_T

ADAPTADORES = (
    {
        "clave": "gnark",
        "libreria": "consensys/gnark (std/math/emulated)",
        "campos": {
            "m": "NbLimbs",
            "w": "NbBits",
            "bits_check": "NbBits + MaxOverflow",
        },
        "formula": "bits_check = w + maxOverflow",
        "supuesto": (
            "MaxOverflow acota los bits de crecimiento de una limb antes de "
            "Reduce; el lote admisible es el que la cota de acarreo "
            "sostiene."),
        "campos_confirmados": False,
    },
    {
        "clave": "circom-ecdsa",
        "libreria": "0xPARC/circom-ecdsa (bigint.circom)",
        "campos": {
            "m": "k",
            "w": "n",
            "bits_check": "argumento de LessThan(2n + log2 k)",
        },
        "formula": "bits_check = ancho declarado del range-check de acarreo",
        "supuesto": (
            "El range-check acota directamente el acarreo del lote; se "
            "compara su ancho con el que exige la caja certificada."),
        "campos_confirmados": False,
    },
    {
        "clave": "halo2-lib",
        "libreria": "axiom-crypto/halo2-lib (CRTInteger / OverflowInteger)",
        "campos": {
            "m": "num_limbs",
            "w": "limb_bits",
            "bits_check": "max_limb_bits",
        },
        "formula": "bits_check = max_limb_bits",
        "supuesto": (
            "La rama entera modulo 2^T acota el acarreo acumulado; la rama "
            "congruencial modulo p se audita aparte."),
        "campos_confirmados": False,
    },
    {
        "clave": "plonky3-sp1",
        "libreria": "Plonky3 / succinctlabs/sp1 (precompilados 256-bit)",
        "campos": {
            "m": "num_limbs",
            "w": "limb_bits",
            "bits_check": "ancho del range-check de carry",
            "M": "campo nativo del circuito",
        },
        "formula": "bits_check = ancho del range-check de carry",
        "supuesto": (
            "El campo nativo no es necesariamente BN254: M se declara en los "
            "parametros y el certificado se recalcula con ese M."),
        "campos_confirmados": False,
    },
)

SINTETICO = {
    "gnark": {"objetivo": "BN254", "M": "BN254", "w": 125, "m": 3,
              "bits_check": 129},
    "circom-ecdsa": {"objetivo": "BLS12-381", "M": "BN254", "w": 126, "m": 3,
                     "bits_check": 130},
    "halo2-lib": {"objetivo": "BN254", "M": "BN254", "w": 125, "m": 3,
                  "bits_check": 128},
    "plonky3-sp1": {"objetivo": "BabyBear", "M": "BabyBear", "w": 12, "m": 22,
                    "bits_check": 20},
}

SUPUESTO_MODELO = (
    "La comparacion t_equiv vs t_min solo se pronuncia dentro del Modelo B: "
    "supone que la cota declarada es la cota de la caja de acarreo. Si el "
    "ancho declarado queda fuera del regimen certificado, una discrepancia "
    "es una diferencia de modelo, no un bug de la libreria: se reporta y se "
    "detiene ahi.")


def m_de(w):
    """Numero de limbs para un valor de 256 bits."""
    return -(-B_OBJETIVO // w)


def bits_min(w, m, t):
    """Menor ``b`` con ``t m L < 2^b`` (exacto, sin logaritmos)."""
    return (t * m * ((1 << w) - 1)).bit_length()


def t_de_bits(bits, w, m):
    """Mayor lote ``t`` con ``bits_min(w, m, t) <= bits``."""
    return ((1 << bits) - 1) // (m * ((1 << w) - 1))


def resolver_gen(p, M, w, m, u):
    """Resuelve ``(Q', R', K)`` para un ``u`` con ``M`` explicito."""
    n = 2 * m - 1
    B = 1 << w
    mL = m * (B - 1)
    m_limbs = lote._digestos(M, w, m)
    U = sum(u[k] << (k * w) for k in range(n))
    if U >= 0:
        return None
    Q, R = divmod(-p * U, M)
    if Q >= B ** m:
        return None
    Qd = lote._digestos(Q, w, m)
    Rd = lote._digestos(R, w, m)
    K = [0] * n
    prev = 0
    for k in range(n):
        qm = 0
        for i in range(m):
            j = k - i
            if 0 <= j < m:
                qm += Qd[i] * m_limbs[j]
        rhs = prev - qm - (Rd[k] if k < m else 0) - p * u[k]
        if rhs % B:
            return None
        K[k] = rhs // B
        prev = K[k]
    if K[-1] != 0:
        return None
    if min(K) < -(mL + 1):
        return None
    return {
        "u": list(u),
        "U": U,
        "Q": Q,
        "R": R,
        "K": K,
        "max_K": max(K),
        "min_K": min(K),
        "m_L": mL,
        "t": max(1, -(-max(K) // mL)),
    }


def t_minimo(p, M, w, m):
    """Umbral exacto del pliegue unico: minimo sobre ``k0``."""
    n = 2 * m - 1
    mejor = None
    k0_mejor = None
    for k0 in range(m):
        u = [0] * n
        u[k0] = -1
        res = resolver_gen(p, M, w, m, u)
        if res is None:
            continue
        if mejor is None or res["t"] < mejor:
            mejor = res["t"]
            k0_mejor = k0
    return mejor, k0_mejor


def _leer(ruta):
    with open(ruta, encoding="utf-8") as fh:
        return json.load(fh)


def referencia():
    """Tabla certificada de los cinco cuerpos, recomputada y cotejada."""
    r19 = _leer(RUTA_19)["parte_b_t_min"]["t_min"]
    r_c2 = {c["cuerpo"]: c["t_max"]
            for c in _leer(RUTA_C2)["parte_a_umbrales"]["campos"]}
    filas = []
    for nombre, p, w, m in REFERENCIA:
        t, k0 = t_minimo(p, M_EXTERNO, w, m)
        filas.append({
            "cuerpo": nombre,
            "p_bits": p.bit_length(),
            "w": w,
            "m": m,
            "m_L": m * ((1 << w) - 1),
            "t_min": t,
            "t_min_port19": r19.get(nombre),
            "coincide_port19": t == r19.get(nombre),
            "k0": k0,
            "bits_min": bits_min(w, m, t),
            "t_max_C1": r_c2.get(nombre),
            "separado_C1_C2": (r_c2.get(nombre) is not None
                               and t > r_c2[nombre]),
        })
    return filas


def verificador(filas):
    """Certificado PASS/FAIL por cuerpo: testigo en ``t_min``, fallo en -1."""
    salida = []
    for fila in filas:
        nombre, w, m = fila["cuerpo"], fila["w"], fila["m"]
        p = dict((n, q) for n, q, _, _ in REFERENCIA)[nombre]
        n = 2 * m - 1
        u = [0] * n
        u[fila["k0"]] = -1
        res = resolver_gen(p, M_EXTERNO, w, m, u)
        O = [p * v for v in u]
        H = c3p.h_desde_o(p, w, O)
        Qd = lote._digestos(res["Q"], w, m)
        Rd = lote._digestos(res["R"], w, m)
        ok_min = c3p.verificar_poliedro(p, w, m, fila["t_min"],
                                        Qd, Rd, res["K"], H)
        ok_menos = c3p.verificar_poliedro(p, w, m, fila["t_min"] - 1,
                                          Qd, Rd, res["K"], H)
        salida.append({
            "cuerpo": nombre,
            "u": [[k, v] for k, v in enumerate(u) if v],
            "t_min": fila["t_min"],
            "poliedro_t_min": ok_min["ok"],
            "poliedro_t_min_menos_1": ok_menos["ok"],
            "motivo_menos_1": ok_menos.get("motivo", ""),
            "bits_min": fila["bits_min"],
        })
    return salida


def _cuerpo(valor):
    if isinstance(valor, int):
        return valor
    if valor in CUERPOS:
        return CUERPOS[valor]
    raise KeyError("cuerpo desconocido: %r" % (valor,))


def auditar(clave, params, confirmado):
    """Aplica la traduccion declarada y emite el veredicto."""
    ad = next(a for a in ADAPTADORES if a["clave"] == clave)
    w = int(params["w"])
    m = int(params["m"])
    bits = int(params["bits_check"])
    objetivo = params.get("objetivo", "BN254")
    M = _cuerpo(params.get("M", "BN254"))
    p = _cuerpo(objetivo)
    t_min, k0 = t_minimo(p, M, w, m)
    t_equiv = t_de_bits(bits, w, m)
    if t_min is None:
        base = "INDETERMINADO"
        motivo = "sin testigo de pliegue unico para (p, M, w, m)"
    elif t_equiv >= t_min:
        base = "PASS"
        motivo = "caja satisfacible: margen %d lotes" % (t_equiv - t_min)
    else:
        base = "FALLA"
        motivo = ("caja insatisfacible: t_equiv=%d < t_min=%d"
                  % (t_equiv, t_min))
    return {
        "clave": clave,
        "libreria": ad["libreria"],
        "objetivo": objetivo,
        "M": params.get("M", "BN254"),
        "w": w,
        "m": m,
        "bits_check": bits,
        "bits_min": None if t_min is None else bits_min(w, m, t_min),
        "t_min": t_min,
        "t_equiv": t_equiv,
        "margen": None if t_min is None else t_equiv - t_min,
        "k0": k0,
        "veredicto": base if confirmado else "PROYECCION-" + base,
        "motivo": motivo,
        "supuesto_modelo": SUPUESTO_MODELO,
    }


def traduccion():
    """Contratos de traduccion declarados, sin cifras de libreria."""
    filas = []
    for ad in ADAPTADORES:
        filas.append({
            "clave": ad["clave"],
            "libreria": ad["libreria"],
            "campos_nativos": ad["campos"],
            "formula": ad["formula"],
            "supuesto": ad["supuesto"],
            "campos_confirmados": ad["campos_confirmados"],
            "parametros": None,
            "estado": "INDETERMINADO",
            "requiere": sorted(["w", "m", "bits_check", "objetivo", "M"]),
        })
    return filas


def construir_recibo():
    """Recibo sellado: solo lo certificado, sin cifras de libreria."""
    import hashlib
    filas = referencia()
    cert = verificador(filas)
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {
            "h-zk-port-19": _leer(RUTA_19)["sha256"],
            "h-zk-port-20": _leer("RECIBO_PORTABILIDAD_FF_C3_ANATOMIA.json")[
                "sha256"],
            "h-zk-port-21": _leer(
                "RECIBO_PORTABILIDAD_FF_C3_FRONTERA_M4.json")["sha256"],
        },
        "parte_a_referencia": {
            "cuerpos": filas,
            "veredicto": (
                "Los cinco cuerpos reproducen t_min de H_ZK_PORT_19 (%d/5) "
                "recomputando con el resolutor general (M=BN254): %s."
                % (sum(1 for f in filas if f["coincide_port19"]),
                   ", ".join("%s=%s" % (f["cuerpo"], f["t_min"])
                             for f in filas))),
        },
        "parte_b_traduccion": {
            "adaptadores": traduccion(),
            "semantica": (
                "t_equiv = (2^bits_check - 1) // (m L) es el mayor lote que "
                "la cota declarada admite; t_min es el menor lote con "
                "testigo. t_equiv < t_min implica caja insatisfacible."),
            "veredicto": (
                "Cuatro contratos de traduccion declarados. Ninguno lleva "
                "cifras: sin parametros confirmados el estado es "
                "INDETERMINADO y el recibo no atribuye numeros a ninguna "
                "libreria."),
        },
        "parte_c_verificador": {
            "casos": cert,
            "veredicto": (
                "Certificado PASS/FAIL autocontenido en los cinco cuerpos: "
                "el poliedro acepta el testigo en t_min y lo rechaza en "
                "t_min-1 (%d/5)."
                % sum(1 for c in cert
                      if c["poliedro_t_min"]
                      and not c["poliedro_t_min_menos_1"])),
        },
        "parte_d_afirmaciones": {
            "certificado": [
                "t_min exacto y testigo explicito en los cinco cuerpos",
                "infactibilidad en t_min-1 para el pliegue unico",
                "K_max(t) = t m L y K_min(t) = -(m L + 1)",
                "el ancla k0=0 sobreestima t en a lo sumo 1 (corpus)",
            ],
            "holgura_certificada": [
                {
                    "cuerpo": f["cuerpo"],
                    "w": f["w"],
                    "bits_min": f["bits_min"],
                    "overflow_minimo": f["bits_min"] - f["w"],
                }
                for f in filas
            ],
            "no_afirmado": [
                "ningun parametro de gnark, circom-ecdsa, halo2-lib ni "
                "plonky3/sp1 se toma por verificado",
                "ningun veredicto PASS/FALLA se emite sin confirmado: true",
                "la traduccion bits_check es una hipotesis declarada",
                "una discrepancia en anchos fuera del regimen certificado "
                "es diferencia de modelo, no bug de la libreria",
            ],
            "supuesto_modelo": SUPUESTO_MODELO,
        },
        "parte_e_veredicto": (
            "H_ZK_ECO_1 separa lo certificado de lo declarado: la tabla de "
            "los cinco cuerpos y el verificador PASS/FAIL son exactos y se "
            "reproducen; para las cuatro familias el auditor entrega el "
            "contrato de traduccion y exige los parametros confirmados antes "
            "de pronunciarse. Freno de difusion activo: borradores locales, "
            "sin publicar ni enviar, DOI pendiente."),
        "sha256": "",
    }
    canon = json.dumps(recibo, sort_keys=True, ensure_ascii=True,
                       separators=(",", ":"))
    recibo["sha256"] = hashlib.sha256(canon.encode("ascii")).hexdigest()
    return recibo


def _tabla(recibo):
    lineas = ["H_ZK_ECO_1  sha256=%s" % recibo["sha256"][:16]]
    lineas.append("  cuerpo      bits p    w   m  t_min  PORT19  bits_min"
                  "  t_max(C1)")
    for f in recibo["parte_a_referencia"]["cuerpos"]:
        lineas.append("  %-11s %6d %4d %3d %6d  %6s  %8d  %8s"
                      % (f["cuerpo"], f["p_bits"], f["w"], f["m"],
                         f["t_min"], f["coincide_port19"], f["bits_min"],
                         f["t_max_C1"]))
    lineas.append("")
    for c in recibo["parte_c_verificador"]["casos"]:
        lineas.append("  %-11s t_min=%-4d poliedro(t_min)=%s "
                      "poliedro(t_min-1)=%s"
                      % (c["cuerpo"], c["t_min"], c["poliedro_t_min"],
                         c["poliedro_t_min_menos_1"]))
    lineas.append("")
    lineas.append("  adaptador       campos nativos"
                  "                          estado")
    for a in recibo["parte_b_traduccion"]["adaptadores"]:
        campos = ", ".join("%s=%s" % (k, v)
                           for k, v in sorted(a["campos_nativos"].items()))
        lineas.append("  %-15s %-42s %s"
                      % (a["clave"], campos, a["estado"]))
    return "\n".join(lineas)


def verificar_recibo(recibo, rapido=False):
    """Verifica el recibo y aplica el freno de falsos positivos."""
    fallos = []
    if recibo.get("esquema") != ESQUEMA:
        fallos.append("esquema")
    if recibo.get("version") != VERSION:
        fallos.append("version")
    a = recibo.get("parte_a_referencia", {})
    cuerpos = a.get("cuerpos", [])
    if len(cuerpos) != 5:
        fallos.append("A: se esperaban 5 cuerpos")
    for f in cuerpos:
        if not f["coincide_port19"]:
            fallos.append("A: %s no reproduce PORT_19" % f.get("cuerpo"))
        if f["t_min"] != f["t_min_port19"]:
            fallos.append("A: t_min distinto de PORT_19 %s" % f.get("cuerpo"))
        if bits_min(f["w"], f["m"], f["t_min"]) != f["bits_min"]:
            fallos.append("A: bits_min inconsistente %s" % f.get("cuerpo"))
        if not f["separado_C1_C2"]:
            fallos.append("A: C1/C2 no separados %s" % f.get("cuerpo"))
        if t_de_bits(f["bits_min"] - 1, f["w"], f["m"]) >= f["t_min"]:
            fallos.append("A: bits_min-1 alcanza t_min %s"
                          % f.get("cuerpo"))
    for c in recibo.get("parte_c_verificador", {}).get("casos", []):
        if not c["poliedro_t_min"]:
            fallos.append("C: poliedro rechaza t_min %s" % c.get("cuerpo"))
        if c["poliedro_t_min_menos_1"]:
            fallos.append("C: poliedro acepta t_min-1 %s" % c.get("cuerpo"))
    b = recibo.get("parte_b_traduccion", {})
    if len(b.get("adaptadores", [])) != len(ADAPTADORES):
        fallos.append("B: faltan adaptadores")
    for a2 in b.get("adaptadores", []):
        if a2.get("parametros") is not None:
            fallos.append("B: el recibo sella cifras de libreria %s"
                          % a2.get("clave"))
        if a2.get("estado") != "INDETERMINADO":
            fallos.append("B: adaptador sin estado INDETERMINADO %s"
                          % a2.get("clave"))
        if a2.get("campos_confirmados") is not False:
            fallos.append("B: campos marcados como confirmados sin cotejo %s"
                          % a2.get("clave"))
    d = recibo.get("parte_d_afirmaciones", {})
    if not d.get("no_afirmado"):
        fallos.append("D: falta la lista de no afirmado")
    if d.get("supuesto_modelo") != SUPUESTO_MODELO:
        fallos.append("D: falta el supuesto del modelo")
    for h in d.get("holgura_certificada", []):
        if h["overflow_minimo"] != h["bits_min"] - h["w"]:
            fallos.append("D: holgura inconsistente %s" % h.get("cuerpo"))
        if h["overflow_minimo"] <= 0:
            fallos.append("D: holgura no positiva %s" % h.get("cuerpo"))
    if not rapido:
        real = construir_recibo()
        if real["sha256"] != recibo.get("sha256"):
            fallos.append("sha256 no reproduce")
    return fallos


def _tabla_md(filas):
    out = ["| cuerpo | bits p | w | m | t_min | t_max(C1) | bits_min "
           "| holgura |",
           "|---|---|---|---|---|---|---|---|"]
    for f in filas:
        out.append("| %s | %d | %d | %d | %d | %s | %d | %d |"
                   % (f["cuerpo"], f["p_bits"], f["w"], f["m"], f["t_min"],
                      f["t_max_C1"], f["bits_min"],
                      f["bits_min"] - f["w"]))
    return "\n".join(out)


def _cabecera(titulo):
    return ("<!-- BORRADOR interno. NO publicar, NO enviar, NO subir. "
            "Requiere OK explicito. DOI pendiente. -->\n\n"
            "<!-- Carpeta propia (h-zk-eco-1): no sobrescribe los borradores "
            "de la sesion paralela. -->\n\n"
            "# " + titulo + "\n")


NOTA_SEPARACION = (
    "Los parametros concretos de cada libreria, cuando esten cotejados, "
    "viven en un artefacto separado (RECIBO_ADAPTADOR_ECOSISTEMA_FF.json). "
    "Este documento usa solo la tabla certificada y los contratos de "
    "traduccion: no atribuye cifras a ninguna libreria.")


def borrador_zenodo(filas):
    t = [_cabecera("Umbrales exactos de acarreo para aritmetica emulada")]
    t.append("""
## Resumen

Certificamos el umbral de acumulacion `t_min` de la caja de acarreo de un
lote de productos en aritmetica emulada, con aritmetica entera exacta y sin
dependencias. Para un cuerpo objetivo `p`, un campo nativo `M` y una
representacion de `m` limbs de `w` bits, la caja certificada es

    K_max(t) = t m (2^w - 1),      K_min(t) = -(m (2^w - 1) + 1),

identidades exactas, no cotas. El certificado incluye un testigo explicito
en `t_min` y la infactibilidad en `t_min - 1`.

## Tabla certificada

""")
    t.append(_tabla_md(filas))
    t.append("""
`bits_min` es el ancho minimo de la cota de acarreo que sostiene `t_min`; la
columna `holgura` es cuantos bits por encima de `w` hacen falta. En los
anchos canonicos son 8 bits en M31 y BabyBear, 7 en Goldilocks y 4 en BN254
y BLS12-381.

Los anchos son los canonicos por cuerpo: M31 y BabyBear en `w=12`,
Goldilocks en `w=29`, BN254 en `w=125` y BLS12-381 en `w=126`. Cualquier otra
pareja `(w, m)` tiene su propio `t_min` certificado; en particular, `w=86`
no corresponde a ninguno de estos umbrales y no debe asociarse a `t_min=5`
ni a `t_min=3`.

## Dos resultados sobre el ancla

El umbral se puede calcular con un solo pliegue en `k0 = 0`, pero esa
eleccion puede sobreestimar `t` en exactamente una unidad. El criterio
correcto es el pico del ancla `P0 = K_0 = c - t_1` (`t_1` = acarreo bajo),
no `delta = c mod (m L)`: ambos coinciden solo si `t_1 = 0` y divergen en
277/1781 casos de la malla nueva (`PORT_21 v1.1.0`, `sha256 548a46e5`). El
desfase esta acotado por `1`, luego el ancla sobreestima `t` en a lo sumo
una unidad en el corpus medido (312 casos).

## Que no afirma este trabajo

No se pronuncia sobre los parametros de ninguna implementacion concreta sin
cotejarlos contra su codigo. El auditor entrega el contrato de traduccion y
exige `w`, `m` y la cota de acarreo declarada antes de emitir PASS/FALLA.

## Separacion de artefactos

""" + NOTA_SEPARACION + """

## Estado

DOI pendiente. Borrador interno.
""")
    return "\n".join(t)


def borrador_hn(filas):
    t = [_cabecera("Umbrales de acarreo exactos en aritmetica emulada")]
    t.append("""
## El resultado en una tabla

""")
    t.append(_tabla_md(filas))
    t.append("""
`holgura` es lo que hay que anadir a `w` para que la caja admita el testigo
certificado: 4 bits en BN254 (`w=125`, `t_min=5`) y en BLS12-381
(`w=126`, `t_min=3`), 7 en Goldilocks, 8 en M31 y BabyBear.

## Por que importa

El acarreo de un lote de productos se puede acotar de forma exacta, no
asintotica: `K_max(t) = t m (2^w - 1)`. Eso convierte una pregunta de
soundness (cuantos productos puedo encadenar antes de reducir) en un calculo
entero de coste `O(m^2)`, con testigo en `t_min` e infactibilidad en
`t_min - 1`.

## Un contraejemplo que conviene conocer

Para `p = 2^255 - 19` con `m=4` y `w=70`, anclar el pliegue en `k0=0`
sobreestima `t` en exactamente una unidad: el pico del ancla
`P0 = K_0 = c - t_1` (con `t_1` el acarreo bajo; coincide con
`c mod (m L)` solo si `t_1 = 0`) supera el techo `K_max(t-1)` en `2^45 - 1`,
y desplazar el pliegue a `k0=1` lo salva. El desfase no es
exotico: aparece en 57 de 312 casos barridos, en `m=3`, `m=4` y `m=5`
(`PORT_21 v1.1.0`, `sha256 548a46e5`).

## Reproducibilidad

Biblioteca estandar, sin red, sin reloj, sin `float`. Cada recibo lleva
`sha256` canonico y se recomputa con `--check`.
""")
    return "\n".join(t)


def borrador_correos(filas):
    t = [_cabecera("Correos B2B anclados a la traduccion")]
    t.append("""
Cada correo cita el contrato de traduccion y pide tres numeros. No se envia
ningun veredicto sin cotejar esos numeros contra el codigo auditado.

Tabla certificada de referencia (comun a los cuatro correos). `holgura` es
el minimo de bits sobre `w` que sostiene el umbral:

""")
    t.append(_tabla_md(filas))
    for ad in ADAPTADORES:
        campos = "; ".join("%s = %s" % (k, v)
                           for k, v in sorted(ad["campos"].items()))
        t.append("""
---

## %s

**Asunto:** Umbral exacto de acarreo en %s: PASS/FALLA en una tabla

**Cuerpo.** Auditoria aritmetica exacta sobre aritmetica emulada. Para el
campo objetivo y la representacion que declaren calculamos el umbral minimo
de acumulacion `t_min`, exhibimos el testigo y demostramos la infactibilidad
en `t_min - 1`. Sin heuristicas ni punto flotante: enteros y `sha256`.

**Parametros a confirmar (en su codigo, no en el nuestro).**
%s

**Traduccion declarada.**
%s

**Hipotesis asumida.**
%s

**Lo que devolvemos.** Una tabla PASS/FALLA por circuito con `t_equiv`
frente a `t_min`, el margen en lotes y el ancho de range-check minimo que
sostiene el umbral. Si su convencion no encaja con el modelo, lo decimos
antes de emitir veredicto.

**Anclaje.** Los nombres de campo se citan como referencia de API
(`campos_confirmados: false`) y se cotejan contra el tag auditado antes de
emitir el veredicto.

**Alcance.** Cada pareja `(w, m)` tiene su propio `t_min` certificado: no se
traslada el umbral de un ancho a otro (`w=86` no hereda `t_min=5` ni `3`).

**Certificado de referencia.** %s
""" % (ad["clave"], ad["libreria"], campos, ad["formula"], ad["supuesto"],
            _tabla_md(filas)))
    t.append("""
---

*Borrador interno. No enviar sin OK explicito.*
""")
    return "\n".join(t)


def generar_borradores(filas, destino=RUTA_BORRADORES):
    """Escribe los tres borradores locales (no publica nada).

    Los borradores canonicos del repo viven en ``RUTA_BORRADORES`` y los
    mantiene ``tests/test_borradores_canonicos.py``; esta funcion es la
    version de referencia del carril, no la fuente de esos ficheros.  Llamar
    sin ``destino`` reescribe el repo, asi que las pruebas siempre pasan un
    directorio temporal.
    """
    os.makedirs(destino, exist_ok=True)
    piezas = {
        "BORRADOR_ZENODO.md": borrador_zenodo(filas),
        "BORRADOR_HN.md": borrador_hn(filas),
        "BORRADOR_CORREOS_B2B.md": borrador_correos(filas),
    }
    for nombre, texto in piezas.items():
        with open(os.path.join(destino, nombre), "w",
                  encoding="utf-8") as fh:
            fh.write(texto if texto.endswith("\n") else texto + "\n")
    return sorted(piezas)


def main():
    ap = argparse.ArgumentParser(
        description="H_ZK_ECO_1: traductor y auditor de ecosistema FF")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--emitir", action="store_true")
    g.add_argument("--check", action="store_true")
    g.add_argument("--tabla", action="store_true")
    g.add_argument("--rapido", action="store_true")
    g.add_argument("--sintetico", action="store_true",
                   help="proyeccion con parametros sinteticos del auditor")
    g.add_argument("--auditar", metavar="JSON",
                   help="parametros declarados por el usuario")
    g.add_argument("--borradores", nargs="?", const=RUTA_BORRADORES,
                   metavar="DIR", help="genera borradores locales")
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
        print("RC 0: H_ZK_ECO_1 valido en memoria")
        return 0
    if args.borradores:
        nombres = generar_borradores(referencia(), args.borradores)
        for n in nombres:
            print("escrito %s" % os.path.join(args.borradores, n))
        return 0
    if args.sintetico or args.auditar:
        if args.sintetico:
            cfg = {k: dict(v, confirmado=False) for k, v in SINTETICO.items()}
            nota = ("valores sinteticos del auditor para ejercitar el "
                    "verificador; no corresponden a ninguna libreria")
        else:
            with open(args.auditar, encoding="utf-8") as fh:
                cfg = json.load(fh)
            nota = "parametros declarados por el usuario"
        print("modo: %s" % nota)
        print("%-15s %5s %3s %4s %6s %8s %10s  %s"
              % ("adaptador", "w", "m", "bits", "t_min", "t_equiv", "margen",
                 "veredicto"))
        for clave in sorted(cfg):
            params = cfg[clave]
            res = auditar(clave, params, bool(params.get("confirmado")))
            print("%-15s %5d %3d %4d %6s %8s %10s  %s"
                  % (res["clave"], res["w"], res["m"], res["bits_check"],
                     res["t_min"], res["t_equiv"], res["margen"],
                     res["veredicto"]))
        return 0
    with open(RUTA_RECIBO, encoding="utf-8") as fh:
        recibo = json.load(fh)
    fallos = verificar_recibo(recibo)
    if fallos:
        for f in fallos:
            print("FALLA:", f, file=sys.stderr)
        return 1
    print("RC 0: H_ZK_ECO_1 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
