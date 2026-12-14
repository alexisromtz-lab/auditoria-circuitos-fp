#!/usr/bin/env python3
"""H_ZK_PORT_32: auditor determinista de configuraciones ZK (CLI de producto).

Lee una especificacion JSON o un archivo fuente real y audita la
descomposicion en limbos de la aritmetica de campo externo (FF) de un
circuito ZK.  Es un producto autocontenido: solo biblioteca estandar, sin
float, sin red, sin dependencias externas.

Contrato fail-closed
--------------------
``confirmado`` significa *datos suficientes para decidir*, no "config
valida".  Si falta el primo ``p``, la descomposicion ``(w, m)`` o el ancho
de lookup ``b``, el resultado es ``INDETERMINADO`` (``confirmado: false``)
y el CLI devuelve RC 2.  ``admisible`` es el veredicto de sonido:
``C1`` (cobertura ``w*m >= bits_p``) y ``C2_primo`` (no envolvente
``S_max < p``) y el check estatico factible.

Que calcula
-----------
Para cada configuracion:

  * ``C1``: ``w*m >= bits_p`` (cobertura).
  * ``C2_bits``: ``2w <= bits_p`` (cota debil de paridad; informativa).
  * ``C2_primo``: ``S_max(w, m, k_mul=1, k_add=0) < p`` (no envolvente
    modulo ``p`` nativo).
  * ``Delta = range_bits - bits_signo`` (margen de caja), ``k_ops_crit``
    (productos encadenados antes de reducir) y ``r_crit`` (fan-in aditivo
    sin pre-reducir).
  * regimen de carga ``(N, r)`` con contabilidad aditiva y compartida.

Recomendaciones
---------------
  * Halo2-lib / manual: si la config no es admisible (p. ej. ``m=2``) o
    esta dominada por un punto de la frontera de Pareto, recomienda el
    punto ganador para ``(N, r)`` con ganancia cuantificada
    (``filas_totales``, ``k_ops_crit``, ``Delta``, coste).
  * Circom: a partir de ``CheckCarryToZero(maxBits, m_carry, columnas)``
    calcula el ahorro exacto de Num2Bits al desacoplar ``m_carry`` por
    grado de llamador: ``sum(columnas*(m_sys - m_local))`` (el conjunto
    real de circom-ecdsa da 414).

Carril de plegadura global (opcional)
-------------------------------------
Con ``--plegadura`` el CLI anade, por configuracion, el certificado del
carril de plegadura global (PORT_21/24/26) anclado en ``P0 = K_0 = c - t1``
via ``portabilidad_ff_c3_certificado_om2.certificado``, reportando
``desfase``, ``no_mejora``, ``forma_cerrada`` y ``holgura``.  Si ``C1``
falla (``p`` no cabe en ``m`` palabras de ``w`` bits) o no hay certificado,
el bloque queda ``INDETERMINADO`` y el CLI devuelve RC 2 con ``--plegadura``.

Entradas
--------
  * ``--spec archivo.json``: caso o lista de casos con claves
    ``id, fuente, campo|p+bits_p, w, m, b, N, r, circom``.
  * ``--archivo fuente.(circom|rs|go)``: anotacion
    ``// @zk-audit fuente=... campo=... w=... m=... b=... N=... r=...``
    (fail-closed si falta).  En ``.circom`` ademas se leen los
    ``CheckCarryToZero`` literales.
  * Sin entradas: emite el recibo reproducible de los casos integrados.
  * ``--informe-md [--recibo R] [--salida-md F]``: renderiza un informe
    Markdown a partir del recibo **re-verificado** (RC 1 si el ``sha256`` no
    coincide), con resumen ejecutivo, tabla de margenes con y sin signo,
    recomendaciones cuantificadas, bloque de plegadura y comando de
    verificacion.
  * ``--paquete-b2b DIR [--force]``: exporta un paquete autocontenido
    determinista (recibo, informe y ``MANIFIESTO_B2B.json`` con hashes).
    Fail-closed ``RC 2`` ante ``INDETERMINADO``, ``--strict`` inadmisible o
    destino no vacio sin ``--force``.
  * ``--verificar-paquete DIR``: recomputa todos los hashes del manifiesto y
    contrasta el recibo y el informe (``RC 0`` integro, ``RC 1`` alterado).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import tempfile
from pathlib import Path

import portabilidad_ff_c3_costo_amortizado as ca
import portabilidad_ff_c3_fanin_aditivo as fa
import portabilidad_ff_c3_pareto_limbs as pl
import portabilidad_ff_c3_perfiles_ecc as pe
import portabilidad_ff_c3_signo_lookup as sl
import portabilidad_ff_c3_certificado_om2 as om
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-32"
VERSION = "1.6.0"
RUTA_RECIBO = RAIZ / "RECIBO_AUDITORIA_CONFIG_ZK.json"

CAMPOS = {
    "bn254": (254, 21888242871839275222246405745257275088548364400416034343698204186575808495617),
    "bls12_381": (255, 52435875175126190479447740508185965837690552500527637822603658699938581184513),
    "ed25519": (255, 57896044618658097711785492504343953926634992332820282019728792003956564819949),
    "secp256k1": (256, 115792089237316195423570985008687907853269984665640564039457584007908834671663),
    "p256": (256, 115792089210356248762697446949407573530086143415290314195533631308867097853951),
}

REGLAS = pe.REGLAS
REGLA = "pass"

#: Arquitecturas canonicas desplegadas. El barrido denso anade 87x3/89x3/90x3,
#: que no son configuraciones de producto; el recomendador de cadena solo
#: elige entre estas.
CONFIGS_CADENA = ((85, 3), (86, 3), (88, 3), (64, 4), (127, 2), (8, 32))

_ANOT = re.compile(r"@zk-audit\s+(.*)")
_KV = re.compile(r"(\w+)=([^\s]+)")
_CARRY = re.compile(r"CheckCarryToZero\s*\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)")


CASOS = (
    {
        "id": "halo2_bn254_88x3",
        "fuente": "halo2",
        "campo": "bn254",
        "w": 88, "m": 3, "b": 18, "N": 16, "r": 0,
    },
    {
        "id": "halo2_secp256k1_86x3",
        "fuente": "halo2",
        "campo": "secp256k1",
        "w": 86, "m": 3, "b": 18, "N": 16, "r": 0,
    },
    {
        "id": "circom_ecdsa_secp256k1",
        "fuente": "circom",
        "campo": "secp256k1",
        "w": 64, "m": 4, "b": 18, "N": 16, "r": 0,
        "circom": ((64, 246, 6), (64, 245, 6), (64, 243, 6), (64, 168, 5)),
    },
    {
        "id": "bn254_127x2_ilegal",
        "fuente": "manual",
        "campo": "bn254",
        "w": 127, "m": 2, "b": 18, "N": 16, "r": 0,
    },
)

# Casos del carril de plegadura global (PORT_21/24/26): limbos estrechos,
# m hasta 32.  Se certifican con portabilidad_ff_c3_certificado_om2.
PLEGADURA_CASOS = (
    {"id": "bn254_byte_8x32", "campo": "bn254", "w": 8, "m": 32},
    {"id": "bls12_381_half_16x16", "campo": "bls12_381", "w": 16, "m": 16},
    {"id": "bn254_w86x3", "campo": "bn254", "w": 86, "m": 3},
)

_FRONTERA_CACHE = {}


def _resolver_campo(caso):
    if "p" in caso and "bits_p" in caso:
        nombre = caso.get("campo") or "custom"
        return nombre, int(caso["bits_p"]), int(caso["p"])
    nombre = caso.get("campo")
    if nombre in CAMPOS:
        bits_p, p = CAMPOS[nombre]
        return nombre, bits_p, p
    return None, None, None


def _campo_id(nombre, p):
    return nombre if nombre in CAMPOS else "custom:%s" % p


def _frontera(campo, bits_p, p):
    """Frontera de Pareto sobre las arquitecturas canonicas con ``M = p``.

    El barrido denso incluye ``87x3``/``89x3``/``90x3``, que no son
    configuraciones de producto, y calcularlo sin ``M`` deja ``k_cociente``
    en ``None``: eso hacia que ``86x3`` dominara a ``88x3`` por el techo de
    caja. Aqui cada punto lleva su cota de cociente y la frontera solo
    conserva configuraciones desplegadas.
    """
    clave = (campo, bits_p, p)
    if clave not in _FRONTERA_CACHE:
        puntos = []
        for w, m in CONFIGS_CADENA:
            if w * m < bits_p:
                continue
            pt = pl.punto(campo, bits_p, w, m, 18, p)
            if not pt["factible"]:
                continue
            if sl.cota_signo(w, m, m, 0, 1)["S_max"] >= p:
                continue
            puntos.append(pt)
        _FRONTERA_CACHE[clave] = pl.frontera(puntos)
    return _FRONTERA_CACHE[clave]


def _coste(pt, N, r, c_red, modo):
    rc = fa.r_crit(pt)
    pre = fa.pre_reducciones(r, rc)
    k = ca.k_mul_max_r(pt, r)
    if k < 1:
        return None
    red_cadena = (N + k - 1) // k
    red_fanin = N * pre
    if modo == "aditiva":
        red = red_cadena + red_fanin
    else:
        red = max(red_cadena, red_fanin)
    return {
        "config": "%dx%d" % (pt["w"], pt["m"]),
        "pre_reducciones": pre,
        "reducciones_cadena": red_cadena,
        "reducciones_fanin": red_fanin,
        "reducciones": red,
        "C_red": c_red,
        "coste": N * pt["filas_totales"] + red * c_red,
    }


def _advertencias_cociente(pt):
    """El techo de caja no es la profundidad alcanzable (CADENA_34)."""
    avisos = []
    if pt["k_cociente"] is not None and pt["k_cociente"] < 1:
        avisos.append("sin encadenamiento: el cociente de un solo producto "
                      "no cabe en m limbos; reduce tras cada producto")
    elif pt["k_ops_crit_efectivo"] < pt["k_ops_crit"]:
        avisos.append("k_ops_crit=%d es techo de caja; el cociente lo acota "
                      "a %d productos encadenados (M=%s)"
                      % (pt["k_ops_crit"], pt["k_ops_crit_efectivo"],
                         "campo auditado"))
    return avisos


def _mejor(frontera, N, r, nombre_regla, modo):
    regla = REGLAS[nombre_regla]
    mejor_pt = None
    mejor_cost = None
    for pt in frontera:
        c = _coste(pt, N, r, regla(pt), modo)
        if c is None:
            continue
        if mejor_cost is None or c["coste"] < mejor_cost:
            mejor_cost = c["coste"]
            mejor_pt = pt
    return mejor_pt, mejor_cost


def _delta(a, b, N, r):
    regla = REGLAS[REGLA]
    ca_ = _coste(a, N, r, regla(a), "aditiva")
    cb_ = _coste(b, N, r, regla(b), "aditiva")
    return {
        "filas_totales": a["filas_totales"] - b["filas_totales"],
        "k_ops_crit": a["k_ops_crit"] - b["k_ops_crit"],
        "margen_signo": a["margen_signo"] - b["margen_signo"],
        "r_crit": fa.r_crit(a) - fa.r_crit(b),
        "coste_Nr": (None if ca_ is None or cb_ is None
                     else ca_["coste"] - cb_["coste"]),
    }


def _coste_txt(valor):
    return "n/a" if valor is None else "%+d" % valor


def recomendar_cadena(campo, k_chain, r=0, N=None, modo="aditiva"):
    """Config canonica con ``k_chain <= k_cociente`` y menor coste.

    El cociente se evalua sobre ``M = p``, el primo del campo auditado: los
    operandos descompuestos son limbos de ``p``, no de otro cuerpo. Se
    consideran solo arquitecturas canonicas desplegadas (``CONFIGS_CADENA``);
    el barrido denso anade ``87x3``/``89x3``/``90x3``, que no son
    configuraciones de producto. ``N`` es la carga total (por defecto
    ``k_chain``) y ``r`` el fan-in aditivo. El coste usa
    ``min(k_mul_max, k_cociente)`` y desempata por margen de signo. Solo
    enteros exactos.
    """
    if campo not in CAMPOS:
        raise KeyError("campo desconocido: %s" % campo)
    bits_p, p = CAMPOS[campo]
    N = int(k_chain if N is None else N)
    regla = REGLAS[REGLA]
    candidatos = []
    for w, m in CONFIGS_CADENA:
        if w * m < bits_p:
            continue
        pt = pl.punto(campo, bits_p, w, m, 18, p)
        if not pt["factible"]:
            continue
        if sl.cota_signo(w, m, m, 0, 1)["S_max"] >= p:
            continue
        coc = pt["k_cociente"]
        if coc is None or coc < k_chain:
            continue
        c = _coste(pt, N, r, regla(pt), modo)
        if c is None:
            continue
        candidatos.append({
            "config": "%dx%d" % (w, m),
            "w": w,
            "m": m,
            "p": p,
            "filas_totales": pt["filas_totales"],
            "margen_signo": pt["margen_signo"],
            "k_ops_crit": pt["k_ops_crit"],
            "k_cociente": coc,
            "k_mul_max_efectivo": ca.k_mul_max_r(pt, r),
            "r_crit": fa.r_crit(pt),
            "coste": c["coste"],
            "reducciones_cadena": c["reducciones_cadena"],
            "reducciones": c["reducciones"],
        })
    if not candidatos:
        return {
            "campo": campo, "k_chain": k_chain, "N": N, "r": r,
            "modo": modo, "ganador": None, "config": None,
            "candidatos": [],
            "motivo": "ninguna config canonica admite k_chain=%d" % k_chain,
        }
    candidatos.sort(key=lambda c: (c["coste"], -c["margen_signo"],
                                   -c["k_cociente"], c["w"], c["m"]))
    return {
        "campo": campo, "k_chain": k_chain, "N": N, "r": r, "modo": modo,
        "ganador": candidatos[0]["config"], "config": candidatos[0],
        "candidatos": candidatos,
    }


def analizar_circom(callers):
    """Ahorro Num2Bits al desacoplar m_carry por grado de llamador."""
    if not callers:
        return None
    filas = [(int(wb), int(mc), int(col)) for wb, mc, col in callers]
    m_sys = max(f[1] for f in filas)
    detalle = []
    total = 0
    for wb, mc, col in filas:
        ahorro = col * (m_sys - mc)
        total += ahorro
        detalle.append({"w_bits": wb, "m_carry": mc, "columnas": col,
                        "m_sys": m_sys, "ahorro_num2bits": ahorro})
    return {"m_sys": m_sys, "callers": detalle,
            "ahorro_total_num2bits": total, "confirmado": True}


def auditar_plegadura(p, w, m, c1):
    """Carril de plegadura global (PORT_26), anclado en P0 = K_0 = c - t1."""
    if not c1:
        return {"confirmado": False, "estado": "INDETERMINADO",
                "motivo": "C1: p no cabe en m palabras de w bits"}
    try:
        c = om.certificado(p, w, m)
    except (ValueError, ArithmeticError):
        c = None
    if c is None:
        return {"confirmado": False, "estado": "INDETERMINADO",
                "motivo": "certificado no disponible"}
    return {
        "confirmado": True,
        "estado": "CONFIRMADO",
        "P0": c["P0"],
        "desfase": c["desfase"],
        "t_single": c["t_single"],
        "no_mejora": c["no_mejora"],
        "forma_cerrada": c["forma_cerrada"],
        "holgura": c["holgura"],
        "identidad_pico": c["identidad_pico"],
    }


def auditar_config(caso, incluir_plegadura=False):
    faltantes = []
    nombre, bits_p, p = _resolver_campo(caso)
    if nombre is None:
        faltantes.append("campo/p")
    for k in ("w", "m", "b"):
        if k not in caso:
            faltantes.append(k)
    if faltantes:
        return {
            "id": caso.get("id"),
            "fuente": caso.get("fuente", "manual"),
            "confirmado": False,
            "estado": "INDETERMINADO",
            "faltantes": faltantes,
        }

    campo = _campo_id(nombre, p)
    w = int(caso["w"])
    m = int(caso["m"])
    b = int(caso["b"])
    N = int(caso.get("N", 16))
    r = int(caso.get("r", 0))
    regla = REGLAS[REGLA]

    pt = pl.punto(campo, bits_p, w, m, b, p)
    caja = sl.cota_signo(w, m, m, 0, 1)
    c1 = w * m >= bits_p
    c2b = 2 * w <= bits_p
    c2p = caja["S_max"] < p
    factible = pt["factible"]
    admisible = c1 and c2p and factible
    if not c1:
        motivo = "C1 (cobertura w*m < bits_p)"
    elif not c2b:
        motivo = "C2_bits (2w > bits_p)"
    elif not c2p:
        motivo = "C2_primo (S_max >= p: envolvente nativo)"
    elif not factible:
        motivo = "check (bits_signo > check_bits)"
    else:
        motivo = "legal"

    carga = {
        "aditiva": _coste(pt, N, r, regla(pt), "aditiva"),
        "compartida": _coste(pt, N, r, regla(pt), "compartida"),
    }

    recomendaciones = []
    if not admisible:
        fr = _frontera(campo, bits_p, p)
        best, best_cost = _mejor(fr, N, r, REGLA, "aditiva")
        if best is not None:
            recomendaciones.append({
                "tipo": "admisibilidad",
                "de": "%dx%d" % (w, m),
                "a": "%dx%d" % (best["w"], best["m"]),
                "motivo": motivo,
                "ganancia": _delta(best, pt, N, r),
            })
    elif caso.get("fuente") in ("halo2", "manual", None):
        fr = _frontera(campo, bits_p, p)
        best, best_cost = _mejor(fr, N, r, REGLA, "aditiva")
        if best is not None and (best["w"], best["m"]) != (w, m):
            mejora = pl.domina(best, pt)
            if mejora:
                recomendaciones.append({
                    "tipo": "frontera",
                    "de": "%dx%d" % (w, m),
                    "a": "%dx%d" % (best["w"], best["m"]),
                    "motivo": ("punto de Pareto dominante para "
                               "(N=%d, r=%d)" % (N, r)),
                    "ganancia": _delta(best, pt, N, r),
                })

    if (admisible and nombre in CAMPOS
            and pt["k_cociente"] is not None and N > pt["k_cociente"]):
        rec = recomendar_cadena(nombre, N, r)
        if (rec["ganador"] is not None
                and rec["ganador"] != "%dx%d" % (w, m)):
            elegido = rec["config"]
            coste_actual = _coste(pt, N, r, regla(pt), "aditiva")
            coste_actual_txt = ("n/a" if coste_actual is None
                                else str(coste_actual["coste"]))
            recomendaciones.append({
                "tipo": "cadena",
                "de": "%dx%d" % (w, m),
                "a": rec["ganador"],
                "motivo": (
                    "k_chain=%d excede k_cociente=%d; %s admite %d y "
                    "cuesta %d frente a %s"
                    % (N, pt["k_cociente"], rec["ganador"],
                       elegido["k_cociente"], elegido["coste"],
                       coste_actual_txt)),
                "ganancia": {
                    "filas_totales": (elegido["filas_totales"]
                                      - pt["filas_totales"]),
                    "k_ops_crit": (elegido["k_ops_crit"]
                                   - pt["k_ops_crit"]),
                    "margen_signo": (elegido["margen_signo"]
                                     - pt["margen_signo"]),
                    "r_crit": elegido["r_crit"] - fa.r_crit(pt),
                    "coste_Nr": (None if coste_actual is None
                                 else elegido["coste"]
                                 - coste_actual["coste"]),
                },
            })

    circom = analizar_circom(caso.get("circom"))
    if circom is not None:
        recomendaciones.append({
            "tipo": "circom_desacople",
            "motivo": "desacoplar CheckCarryToZero por grado de llamador",
            "ahorro_num2bits": circom["ahorro_total_num2bits"],
        })

    resultado = {
        "id": caso.get("id"),
        "fuente": caso.get("fuente", "manual"),
        "confirmado": True,
        "estado": "CONFIRMADO",
        "campo": nombre,
        "bits_p": bits_p,
        "p": p,
        "config": {"w": w, "m": m, "b": b},
        "carga": {"N": N, "r": r, "regla": REGLA},
        "restricciones": {
            "C1_cobertura": c1,
            "C2_bits": c2b,
            "C2_primo": c2p,
            "factible": factible,
            "admisible": admisible,
            "motivo": motivo,
        },
        "metricas": {
            "range_bits": pt["range_bits"],
            "check_bits": pt["check_bits"],
            "bits_signo": pt["bits_signo"],
            "delta_margen": pt["margen_signo"],
            "k_mul_max": pt["k_mul_max"],
            "k_ops_crit": pt["k_ops_crit"],
            "k_cociente": pt["k_cociente"],
            "k_ops_crit_efectivo": pt["k_ops_crit_efectivo"],
            "acotado_por": pt["acotado_por"],
            "r_crit": fa.r_crit(pt),
            "filas_carry": pt["filas_carry"],
            "filas_limb": pt["filas_limb"],
            "filas_totales": pt["filas_totales"],
            "S_max": caja["S_max"],
        },
        "advertencias": _advertencias_cociente(pt),
        "carga_coste": carga,
        "recomendaciones": recomendaciones,
        "circom": circom,
    }
    if incluir_plegadura:
        resultado["plegadura"] = auditar_plegadura(p, w, m, c1)
    return resultado


def leer_archivo(ruta):
    path = Path(ruta)
    txt = path.read_text(encoding="utf-8", errors="replace")
    sufijo = path.suffix.lower()
    fuente = {".circom": "circom", ".rs": "halo2", ".go": "gnark"}.get(
        sufijo, "manual")
    caso = {"id": path.stem, "fuente": fuente}
    for linea in txt.splitlines():
        mm = _ANOT.search(linea)
        if mm:
            for k, v in _KV.findall(mm.group(1)):
                caso[k] = v
            break
    for k in ("w", "m", "b", "N", "r", "bits_p", "p"):
        if k in caso:
            try:
                caso[k] = int(caso[k])
            except (TypeError, ValueError):
                pass
    if sufijo == ".circom":
        calls = tuple((int(a), int(b), int(c))
                      for a, b, c in _CARRY.findall(txt))
        if calls:
            caso["circom"] = calls
    return caso


def _resumen(resultado):
    if not resultado.get("confirmado"):
        return ("%s: INDETERMINADO (faltan %s)"
                % (resultado["id"], ", ".join(resultado["faltantes"])))
    met = resultado["metricas"]
    restr = resultado["restricciones"]
    est = "OK" if restr["admisible"] else "INADMISIBLE"
    return ("%s [%s] %s %dx%d b=%d: %s (%s) Delta=%+d k_ops=%d r_crit=%d "
            "filas=%d"
            % (resultado["id"], resultado["fuente"], resultado["campo"],
               resultado["config"]["w"], resultado["config"]["m"],
               resultado["config"]["b"], est, restr["motivo"],
               met["delta_margen"], met["k_ops_crit"], met["r_crit"],
               met["filas_totales"]))


def _tabla_resultados(resultados):
    for res in resultados:
        print("  " + _resumen(res))
        for rec in res.get("recomendaciones", []):
            if rec["tipo"] == "circom_desacople":
                print("    -> circom: desacople de CheckCarryToZero ahorra "
                      "%d Num2Bits" % rec["ahorro_num2bits"])
            else:
                g = rec["ganancia"]
                print("    -> %s: %s -> %s (%s); dFilas=%+d dk_ops=%+d "
                      "dMargen=%+d dCoste=%s"
                      % (rec["tipo"], rec["de"], rec["a"], rec["motivo"],
                         g["filas_totales"], g["k_ops_crit"],
                         g["margen_signo"], _coste_txt(g["coste_Nr"])))
        plg = res.get("plegadura")
        if plg:
            if plg["confirmado"]:
                print("    -> plegadura: desfase=%d no_mejora=%s "
                      "forma_cerrada=%s holgura=%+d"
                      % (plg["desfase"], plg["no_mejora"],
                         plg["forma_cerrada"], plg["holgura"]))
            else:
                print("    -> plegadura: INDETERMINADO (%s)" % plg["motivo"])


def _plegadura_casos():
    out = []
    for caso in PLEGADURA_CASOS:
        nombre, bits_p, p = _resolver_campo(caso)
        w, m = int(caso["w"]), int(caso["m"])
        bloque = auditar_plegadura(p, w, m, w * m >= bits_p)
        out.append({"id": caso["id"], "campo": nombre,
                    "w": w, "m": m, "bits_p": bits_p, **bloque})
    return out


def _tabla_plegadura(pleg):
    print("  plegadura global (PORT_26, ancla P0 = K_0 = c - t1):")
    for b in pleg:
        if not b["confirmado"]:
            print("    %-20s INDETERMINADO (%s)" % (b["id"], b["motivo"]))
            continue
        print("    %-20s %-8s %dx%d: OK desfase=%d no_mejora=%s "
              "forma_cerrada=%s holgura=%+d"
              % (b["id"], b["campo"], b["w"], b["m"], b["desfase"],
                 b["no_mejora"], b["forma_cerrada"], b["holgura"]))


def construir_recibo(casos=None):
    casos = CASOS if casos is None else casos
    resultados = [auditar_config(caso) for caso in casos]
    plegadura = _plegadura_casos()
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_modelo": {
            "contrato": ("confirmado=True => datos suficientes; "
                         "admisible=True => C1 & C2_primo & check factible"),
            "restricciones": {
                "C1": "w * m >= bits_p",
                "C2_bits": "2 * w <= bits_p",
                "C2_primo": "S_max(w, m, 1, 0) < p",
            },
            "metricas": ["Delta = range_bits - bits_signo", "k_ops_crit",
                         "r_crit", "filas_totales"],
            "carga": {
                "aditiva": "ceil(N/k_mul_max) + N*floor(r/(r_crit+1))",
                "compartida": "max(ceil(N/k_mul_max), N*floor(r/(r_crit+1)))",
            },
            "circom_desacople": "sum(columnas*(m_sys - m_local)) Num2Bits",
            "regla": REGLA,
            "cadena": ("k_chain <= k_cociente(M, w, m), con M = p el primo "
                       "auditado; el recomendador canonico filtra por esa "
                       "regla y el coste usa min(k_mul_max, k_cociente)"),
        },
        "parte_b_auditorias": resultados,
        "parte_c_recomendaciones": {
            r["id"]: r["recomendaciones"]
            for r in resultados if r.get("recomendaciones")
        },
        "parte_d_plegadura": plegadura,
        "resumen": {
            "casos": len(resultados),
            "confirmados": sum(1 for r in resultados if r["confirmado"]),
            "indeterminados": sum(1 for r in resultados
                                  if not r["confirmado"]),
            "inadmisibles": sum(1 for r in resultados
                                if r.get("restricciones")
                                and not r["restricciones"]["admisible"]),
            "plegadura_confirmados": sum(1 for b in plegadura
                                         if b["confirmado"]),
            "plegadura_desfase_ok": all(b["desfase"] in (0, 1)
                                        for b in plegadura
                                        if b["confirmado"]),
        },
    }
    recibo["sha256"] = sha256_canonico(recibo)
    return recibo


def verificar_recibo(recibo, casos=None):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256")
    if recibo != construir_recibo(casos):
        fallos.append("recalculo")
    return fallos


def _margen_sin_signo(met):
    return met["range_bits"] - (met["bits_signo"] - 1)


def cargar_recibo_verificado(ruta):
    p = Path(ruta)
    if not p.exists():
        return None, ["recibo inexistente"]
    recibo = json.loads(p.read_text(encoding="utf-8"))
    return recibo, verificar_recibo(recibo)


def render_informe(recibo):
    """Informe Markdown derivado exclusivamente de un recibo verificado."""
    r = recibo
    out = []
    add = out.append
    add("# Informe de auditoria ZK (derivado del recibo)")
    add("")
    add("`%s` v%s — recibo `sha256 %s`."
        % (r["esquema"], r["version"], r["sha256"]))
    add("")
    add("## Resumen ejecutivo")
    add("")
    rs = r["resumen"]
    add("- Casos auditados: **%d** (confirmados %d, indeterminados %d, "
        "inadmisibles %d)."
        % (rs["casos"], rs["confirmados"], rs["indeterminados"],
           rs["inadmisibles"]))
    add("- Plegadura global (PORT_26): **%d** certificados; "
        "`desfase in {0,1}`: **%s**."
        % (rs.get("plegadura_confirmados", 0),
           rs.get("plegadura_desfase_ok")))
    add("- Contrato: `confirmado` = datos suficientes; `admisible` = "
        "`C1 & C2_primo & check factible`.")
    add("")
    add("## Configuraciones por columnas")
    add("")
    add("| id | campo | config | C1 | C2_primo | admisible | "
        "margen con signo | margen sin signo | k_ops_crit | k_efec | "
        "r_crit | filas |")
    add("|---|---|---|:--:|:--:|:--:|---:|---:|---:|---:|---:|---:|")
    for c in r["parte_b_auditorias"]:
        if not c.get("confirmado"):
            add("| %s | - | - | - | - | INDETERMINADO | - | - | - | - | - |"
                % c["id"])
            continue
        met = c["metricas"]
        restr = c["restricciones"]
        cfg = c["config"]
        add("| %s | %s | %dx%d | %s | %s | %s | %+d | %+d | %d | %d | %d | %d |"
            % (c["id"], c["campo"], cfg["w"], cfg["m"],
               "si" if restr["C1_cobertura"] else "no",
               "si" if restr["C2_primo"] else "no",
               "si" if restr["admisible"] else "no",
               met["delta_margen"], _margen_sin_signo(met),
               met["k_ops_crit"], met.get("k_ops_crit_efectivo",
                                          met["k_ops_crit"]),
               met["r_crit"], met["filas_totales"]))
    add("")
    add("`margen con signo = range_bits - bits_signo`. "
        "`margen sin signo = range_bits - (bits_signo - 1)`.")
    add("La caja con signo ocupa un bit mas: "
        "`margen_con_signo = margen_sin_signo - 1` para toda fila.")
    add("No se restan entre si: son metricas distintas.")
    add("")
    add("`k_ops_crit` es el techo de caja; `k_max = k_ops_crit - 1` es el "
        "mayor `k` que cabe; `k_efec = min(k_max, k_cociente) + 1` es el "
        "presupuesto que de verdad se alcanza al encadenar sin reducir "
        "(H_ZK_CADENA_34).")
    add("")
    add("## Recomendaciones cuantificadas")
    add("")
    hay = False
    for c in r["parte_b_auditorias"]:
        for rec in c.get("recomendaciones", []):
            hay = True
            if rec["tipo"] == "circom_desacople":
                add("- **%s** (%s): desacoplar `CheckCarryToZero` ahorra "
                    "**%d Num2Bits**."
                    % (c["id"], c["campo"], rec["ahorro_num2bits"]))
            else:
                g = rec["ganancia"]
                add("- **%s** (%s): `%s -> %s` (%s); dFilas=%+d, "
                    "dk_ops=%+d, dMargen=%+d, dCoste(N,r)=%s."
                    % (c["id"], c["campo"], rec["de"], rec["a"],
                       rec["motivo"], g["filas_totales"], g["k_ops_crit"],
                       g["margen_signo"], _coste_txt(g["coste_Nr"])))
    if not hay:
        add("- Sin recomendaciones registradas.")
    add("")
    add("## Plegadura global (PORT_21/24/26)")
    add("")
    add("Ancla: `P0 = K_0 = c - t_1`, con `t_1` el acarreo bajo. "
        "NO es `delta = c mod (m L)`;")
    add("ambos coinciden solo si `t_1 = 0` y divergen en 277/1781 casos "
        "de la malla nueva.")
    add("")
    add("| id | campo | w x m | estado | desfase | no_mejora | "
        "forma_cerrada | holgura |")
    add("|---|---|---|:--:|---:|:--:|:--:|---:|")
    for b in r.get("parte_d_plegadura", []):
        if not b["confirmado"]:
            add("| %s | %s | %dx%d | INDETERMINADO (%s) | - | - | - | - |"
                % (b["id"], b["campo"], b["w"], b["m"], b["motivo"]))
            continue
        add("| %s | %s | %dx%d | OK | %d | %s | %s | %+d |"
            % (b["id"], b["campo"], b["w"], b["m"], b["desfase"],
               b["no_mejora"], b["forma_cerrada"], b["holgura"]))
    add("")
    add("## Verificacion")
    add("")
    add("```")
    add("python3 auditar_config_zk.py --verificar "
        "RECIBO_AUDITORIA_CONFIG_ZK.json")
    add("```")
    add("")
    add("El informe se deriva **exclusivamente** del recibo verificado; si "
        "el `sha256`")
    add("no coincide, el CLI devuelve RC 1 y no emite informe.")
    return "\n".join(out) + "\n"


VEREDICTOS_KEYS = ("casos", "confirmados", "indeterminados", "inadmisibles",
                   "plegadura_confirmados", "plegadura_desfase_ok")
NOMBRE_RECIBO = "RECIBO_AUDITORIA_CONFIG_ZK.json"
NOMBRE_INFORME = "INFORME_AUDITORIA_ZK.md"
NOMBRE_MANIFIESTO = "MANIFIESTO_B2B.json"


def _sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def _escribir_atomico(ruta, data):
    ruta = Path(ruta)
    ruta.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".tmp-", dir=str(ruta.parent))
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
        os.replace(tmp, ruta)
    except BaseException:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise


def _json_paquete(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2) + "\n"


def _rutas_entrada(args):
    out = []
    if args.spec:
        out.append(Path(args.spec))
    out.extend(Path(r) for r in args.archivo)
    return out


def _recolectar_casos(args):
    casos = []
    if args.spec:
        obj = json.loads(Path(args.spec).read_text(encoding="utf-8"))
        casos.extend(obj if isinstance(obj, list) else obj.get("casos", [obj]))
    for ruta in args.archivo:
        casos.append(leer_archivo(ruta))
    return casos


def exportar_paquete(destino, recibo, md, entradas=(), force=False):
    """Escribe un paquete B2B determinista.  Sin timestamps ni rutas absolutas."""
    dest = Path(destino)
    if dest.exists() and not dest.is_dir():
        return None, ["destino no es un directorio"]
    if dest.is_dir() and any(dest.iterdir()) and not force:
        return None, ["destino no vacio (usa --force)"]
    dest.mkdir(parents=True, exist_ok=True)

    archivos = {}
    data_recibo = _json_paquete(recibo).encode("utf-8")
    _escribir_atomico(dest / NOMBRE_RECIBO, data_recibo)
    archivos[NOMBRE_RECIBO] = ("recibo", _sha256_bytes(data_recibo))
    data_md = md.encode("utf-8")
    _escribir_atomico(dest / NOMBRE_INFORME, data_md)
    archivos[NOMBRE_INFORME] = ("informe", _sha256_bytes(data_md))

    vistos = {}
    ordenadas = sorted({Path(e).resolve() for e in entradas},
                       key=lambda p: (p.name, str(p)))
    for ruta in ordenadas:
        base = ruta.name
        n = vistos.get(base, 0)
        vistos[base] = n + 1
        if n:
            base = "%02d_%s" % (n, base)
        data = ruta.read_bytes()
        rel = "entradas/" + base
        _escribir_atomico(dest / rel, data)
        archivos[rel] = ("entrada", _sha256_bytes(data))

    manifiesto = {
        "schema": ESQUEMA + "/paquete-b2b",
        "version": VERSION,
        "recibo_sha256": recibo["sha256"],
        "informe_sha256": archivos[NOMBRE_INFORME][1],
        "archivos": [
            {"ruta": ruta, "rol": rol, "sha256": h}
            for ruta, (rol, h) in sorted(archivos.items())
        ],
        "veredictos": {k: recibo["resumen"][k] for k in VEREDICTOS_KEYS},
        "comando_verificacion":
            "python3 auditar_config_zk.py --verificar-paquete .",
    }
    _escribir_atomico(dest / NOMBRE_MANIFIESTO,
                       _json_paquete(manifiesto).encode("utf-8"))
    return manifiesto, []


def verificar_paquete(destino):
    """Recomputa hashes y contrasta el paquete.  Sin red, sin dependencias."""
    dest = Path(destino)
    man_path = dest / NOMBRE_MANIFIESTO
    if not man_path.is_file():
        return None, ["manifiesto faltante"]
    try:
        man = json.loads(man_path.read_text(encoding="utf-8"))
    except ValueError as exc:
        return None, ["manifiesto ilegible: %s" % exc]

    fallos = []
    if man.get("schema") != ESQUEMA + "/paquete-b2b":
        fallos.append("schema")
    if man.get("version") != VERSION:
        fallos.append("version")

    esperados = {}
    for a in man.get("archivos", []):
        ruta, h = a.get("ruta"), a.get("sha256")
        if not ruta or not h:
            fallos.append("archivo mal formado")
            continue
        esperados[ruta] = h
        p = dest / ruta
        if not p.is_file():
            fallos.append("faltante: %s" % ruta)
        elif _sha256_bytes(p.read_bytes()) != h:
            fallos.append("hash: %s" % ruta)

    reales = set()
    for p in sorted(dest.rglob("*")):
        if p.is_file():
            rel = p.relative_to(dest).as_posix()
            if rel != NOMBRE_MANIFIESTO:
                reales.add(rel)
    for r in sorted(reales - set(esperados)):
        fallos.append("extra: %s" % r)

    rb = None
    rp = dest / NOMBRE_RECIBO
    if not rp.is_file():
        fallos.append("faltante: %s" % NOMBRE_RECIBO)
    else:
        try:
            rb = json.loads(rp.read_text(encoding="utf-8"))
        except ValueError:
            fallos.append("recibo ilegible")
        else:
            if rb.get("sha256") != sha256_canonico(rb):
                fallos.append("recibo: sha256")
            if man.get("recibo_sha256") != rb.get("sha256"):
                fallos.append("manifiesto: recibo_sha256")
            ip = dest / NOMBRE_INFORME
            if ip.is_file():
                try:
                    if ip.read_text(encoding="utf-8") != render_informe(rb):
                        fallos.append("informe: no derivado del recibo")
                except Exception:
                    fallos.append("informe ilegible")
            veredictos = {k: rb.get("resumen", {}).get(k)
                          for k in VEREDICTOS_KEYS}
            if man.get("veredictos") != veredictos:
                fallos.append("manifiesto: veredictos")
    return rb, fallos


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec")
    parser.add_argument("--archivo", action="append", default=[])
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--verificar")
    parser.add_argument("--ruta", default=str(RUTA_RECIBO))
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--plegadura", action="store_true",
                        help="incluye el carril de plegadura global (PORT_26)")
    parser.add_argument("--informe-md", action="store_true",
                        help="emite un informe Markdown del recibo verificado")
    parser.add_argument("--recibo", default=str(RUTA_RECIBO))
    parser.add_argument("--salida-md")
    parser.add_argument("--paquete-b2b")
    parser.add_argument("--verificar-paquete")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args(argv)

    if args.informe_md:
        recibo, fallos = cargar_recibo_verificado(args.recibo)
        if fallos:
            print("RC 1: recibo no verificado; no se emite informe")
            for f in fallos:
                print(" - %s" % f)
            return 1
        md = render_informe(recibo)
        if args.salida_md:
            Path(args.salida_md).write_text(md, encoding="utf-8")
            print("informe escrito %s (recibo sha256 %s)"
                  % (args.salida_md, recibo["sha256"][:16]))
        else:
            sys.stdout.write(md)
        return 0

    if args.verificar:
        recibo = json.loads(Path(args.verificar).read_text(encoding="utf-8"))
        fallos = verificar_recibo(recibo)
        if fallos:
            print("RC 1: recibo auditoria config ZK invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: recibo auditoria config ZK valido (sha256 %s)"
              % recibo["sha256"][:16])
        return 0

    if args.verificar_paquete:
        recibo, fallos = verificar_paquete(args.verificar_paquete)
        if fallos:
            print("RC 1: paquete B2B alterado o incompleto")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: paquete B2B integro (recibo sha256 %s)"
              % recibo["sha256"][:16])
        return 0

    if args.paquete_b2b:
        recibo = construir_recibo(_recolectar_casos(args) or None)
        rs = recibo["resumen"]
        if rs["indeterminados"]:
            print("RC 2: paquete rechazado: %d INDETERMINADO(s)"
                  % rs["indeterminados"])
            return 2
        if any(not b["confirmado"] for b in recibo["parte_d_plegadura"]):
            print("RC 2: paquete rechazado: plegadura INDETERMINADA")
            return 2
        if args.strict and rs["inadmisibles"]:
            print("RC 2: paquete rechazado (--strict): %d inadmisible(s)"
                  % rs["inadmisibles"])
            return 2
        md = render_informe(recibo)
        manifiesto, fallos = exportar_paquete(
            args.paquete_b2b, recibo, md, _rutas_entrada(args), args.force)
        if fallos:
            print("RC 2: paquete no generado")
            for f in fallos:
                print(" - %s" % f)
            return 2
        print("paquete escrito %s (recibo sha256 %s)"
              % (args.paquete_b2b, recibo["sha256"][:16]))
        print("  archivos: %s"
              % ", ".join(a["ruta"] for a in manifiesto["archivos"]))
        return 0

    casos = _recolectar_casos(args)

    if not casos:
        recibo = construir_recibo()
        _tabla_resultados(recibo["parte_b_auditorias"])
        _tabla_plegadura(recibo["parte_d_plegadura"])
        print("  resumen: %s" % recibo["resumen"])
        if args.json:
            Path(args.ruta).write_text(
                json.dumps(recibo, ensure_ascii=False, sort_keys=True,
                           indent=2) + "\n", encoding="utf-8")
            print("escrito %s (sha256 %s)"
                  % (args.ruta, recibo["sha256"][:16]))
        return 0

    resultados = [auditar_config(caso, incluir_plegadura=args.plegadura)
                  for caso in casos]
    _tabla_resultados(resultados)
    if args.json:
        print(json.dumps(resultados, ensure_ascii=False, sort_keys=True,
                         indent=2))
    if any(not r["confirmado"] for r in resultados):
        return 2
    if args.plegadura and any(not r.get("plegadura", {}).get("confirmado")
                              for r in resultados):
        return 2
    if args.strict and any(not r["restricciones"]["admisible"]
                           for r in resultados):
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
