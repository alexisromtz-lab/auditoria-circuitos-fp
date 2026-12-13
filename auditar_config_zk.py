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
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

import portabilidad_ff_c3_costo_amortizado as ca
import portabilidad_ff_c3_fanin_aditivo as fa
import portabilidad_ff_c3_pareto_limbs as pl
import portabilidad_ff_c3_perfiles_ecc as pe
import portabilidad_ff_c3_signo_lookup as sl
import portabilidad_ff_c3_certificado_om2 as om
import portabilidad_ff_c3_universal_m3 as u3
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-32"
VERSION = "1.2.0"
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
    clave = (campo, bits_p, p)
    if clave not in _FRONTERA_CACHE:
        _FRONTERA_CACHE[clave] = u3.frontera_curva(campo, bits_p, p)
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
        "coste_Nr": ca_["coste"] - cb_["coste"],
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

    pt = pl.punto(campo, bits_p, w, m, b)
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
            "r_crit": fa.r_crit(pt),
            "filas_carry": pt["filas_carry"],
            "filas_limb": pt["filas_limb"],
            "filas_totales": pt["filas_totales"],
            "S_max": caja["S_max"],
        },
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
                      "dMargen=%+d dCoste=%+d"
                      % (rec["tipo"], rec["de"], rec["a"], rec["motivo"],
                         g["filas_totales"], g["k_ops_crit"],
                         g["margen_signo"], g["coste_Nr"]))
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


def construir_recibo():
    resultados = [auditar_config(caso) for caso in CASOS]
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


def verificar_recibo(recibo):
    fallos = []
    if recibo.get("sha256") != sha256_canonico(recibo):
        fallos.append("sha256")
    if recibo != construir_recibo():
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
        "margen con signo | margen sin signo | k_ops_crit | r_crit | filas |")
    add("|---|---|---|:--:|:--:|:--:|---:|---:|---:|---:|---:|")
    for c in r["parte_b_auditorias"]:
        if not c.get("confirmado"):
            add("| %s | - | - | - | - | INDETERMINADO | - | - | - | - | - |"
                % c["id"])
            continue
        met = c["metricas"]
        restr = c["restricciones"]
        cfg = c["config"]
        add("| %s | %s | %dx%d | %s | %s | %s | %+d | %+d | %d | %d | %d |"
            % (c["id"], c["campo"], cfg["w"], cfg["m"],
               "si" if restr["C1_cobertura"] else "no",
               "si" if restr["C2_primo"] else "no",
               "si" if restr["admisible"] else "no",
               met["delta_margen"], _margen_sin_signo(met),
               met["k_ops_crit"], met["r_crit"], met["filas_totales"]))
    add("")
    add("`margen con signo = range_bits - bits_signo`. "
        "`margen sin signo = range_bits - (bits_signo - 1)`.")
    add("La caja con signo ocupa un bit mas: "
        "`margen_con_signo = margen_sin_signo - 1` para toda fila.")
    add("No se restan entre si: son metricas distintas.")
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
                    "dk_ops=%+d, dMargen=%+d, dCoste(N,r)=%+d."
                    % (c["id"], c["campo"], rec["de"], rec["a"],
                       rec["motivo"], g["filas_totales"], g["k_ops_crit"],
                       g["margen_signo"], g["coste_Nr"]))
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

    casos = []
    if args.spec:
        obj = json.loads(Path(args.spec).read_text(encoding="utf-8"))
        casos.extend(obj if isinstance(obj, list) else obj.get("casos", [obj]))
    for ruta in args.archivo:
        casos.append(leer_archivo(ruta))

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
