#!/usr/bin/env python3
"""H_ZK_PORT_27: costo amortizado con Reduce() y desacople de m_carry.

H_ZK_PORT_25 mide filas por operacion aislada.  Aqui se paga la reduccion
que cierra el ciclo: si ``k_mul_max`` productos encadenados agotan la caja,
una carga de ``N`` multiplicaciones necesita

    reducciones(N, k) = ceil(N / k)

llamadas a ``Reduce()``, cada una de costo ``C_red`` filas.  El costo exacto
de la carga es

    Cost(N) = N * filas_op + reducciones(N, k) * C_red,

y el costo amortizado por producto es ``filas_op + C_red / k`` (formula de
la hipotesis).  ``C_red`` no se inventa: se usan dos cotas inferiores del
mismo modelo,

    C_red_min  = m * ceil(w / b)   (rango de los limbos reducidos)
    C_red_full = filas_totales     (pasada completa de check)

y un barrido de escenarios enteros.  Como ``C_red_min >= 15`` en los puntos
reales, el umbral de colapso de 85x3 (``C_red < 3`` asintotico frente a
86x3) se supera con holgura.

El ratio ``r = sumas/multiplicaciones`` entra por ``cota_signo(..., k_add=r,
k_mul=1)`` y, si se cobra, por ``r * filas_limb``.  En este modelo el
termino lineal ``(r+1)L`` es despreciable frente a ``L^2``: ``r`` no mueve
``k_mul_max``; solo pesa si cada suma paga rango de limbos.

Circom se trata aparte: ``CheckCarryToZero`` paga ``columnas * ancho``
restricciones ``Num2Bits``.  Desacoplar el ``m_carry`` compartido lleva al
cuadratico de capacidad 184 a 106 y ahorra ``5 * 78 = 390`` restricciones,
conservando su margen +38.  El ``5 * 116 = 580`` de la hipotesis exige
llevar la capacidad hasta la caja (margen 0/1), no conserva el +38.

Solo biblioteca estandar, enteros exactos, sin float, sin red.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

import portabilidad_ff_c3_pareto_limbs as pl
import portabilidad_ff_c3_signo_lookup as sl
from portabilidad_multilimb import sha256_canonico

RAIZ = Path(__file__).resolve().parent
ESQUEMA = "auditoria-circuitos-fp/h-zk-port-27"
VERSION = "1.1.0"
RUTA_RECIBO = RAIZ / "RECIBO_PORTABILIDAD_FF_C3_COSTO_AMORTIZADO.json"

CAMPOS = (("bn254", 254), ("bls12_381", 255))
CONFIGS = {
    "bn254": ((85, 3), (127, 2), (86, 3)),
    "bls12_381": ((85, 3), (64, 4), (86, 3)),
}
B_REAL = 18
R_RATIOS = (0, 2, 4, 6)
N_VALUES = (1, 2, 4, 8, 16, 64, 256, 1024, 4096, 16384, 65536)
C_SCENARIOS = (1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 18, 30, 32, 33)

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

_CACHE = {}


def config(campo, bits_p, w, m):
    return pl.punto(campo, bits_p, w, m, B_REAL)


def k_mul_max_r(p, r):
    """Productos encadenados con k_add=r; cacheado por punto y r.

    ``k_mul_max`` es el techo de caja, no la profundidad alcanzable: al
    encadenar ``k`` productos el cociente ``Q`` crece como ``k M`` y debe
    caber en ``m`` limbos. Si el punto declara ``k_cociente`` (modulo
    descompuesto conocido), el presupuesto efectivo es
    ``min(k_mul_max, k_cociente)`` (H_ZK_CADENA_34). El punto se cachea junto
    con su cota para no mezclar el valor acotado con el de caja.
    """
    clave = (p["campo"], p["w"], p["m"], r, p.get("k_cociente"))
    if clave not in _CACHE:
        k = sl.k_mul_max(p["w"], p["m"], p["m"], r, p["range_bits"])
        coc = p.get("k_cociente")
        if coc is not None:
            k = min(k, coc)
        _CACHE[clave] = k
    return _CACHE[clave]


def reducciones(N, k):
    if k < 1:
        raise ValueError("k >= 1")
    return (N + k - 1) // k


def filas_op(p, r=0, cobrar_suma=False):
    extra = r * p["filas_limb"] if cobrar_suma else 0
    return p["filas_totales"] + extra


def c_red_min(p):
    return p["filas_limb"]


def c_red_full(p):
    return p["filas_totales"]


def coste(p, N, r, c_red, cobrar_suma=False):
    k = k_mul_max_r(p, r)
    if k < 1:
        return None
    f = filas_op(p, r, cobrar_suma)
    red = reducciones(N, k)
    return {
        "config": "%dx%d" % (p["w"], p["m"]),
        "filas_op": f,
        "k_mul_max": k,
        "reducciones": red,
        "C_red": c_red,
        "coste": N * f + red * c_red,
    }


def coste_amortizado(p, r, c_red, cobrar_suma=False):
    """Formula de la hipotesis: filas_op + C_red / k_mul_max."""
    k = k_mul_max_r(p, r)
    if k < 1:
        return None
    return Fraction(filas_op(p, r, cobrar_suma), 1) + Fraction(c_red, k)


def comparar(campo, N, r, c_red_fn, cobrar_suma=False):
    filas = []
    for w, m in CONFIGS[campo]:
        p = config(campo, {c: b for c, b in CAMPOS}[campo], w, m)
        c = coste(p, N, r, c_red_fn(p), cobrar_suma)
        if c is not None:
            filas.append(c)
    mejor = min(f["coste"] for f in filas)
    ganadores = sorted(f["config"] for f in filas if f["coste"] == mejor)
    return {"ganador": ganadores[0], "ganadores": ganadores,
            "costes": filas}


def _umbral_rival(campo, bits_p, p85, rival, r, cobrar_suma):
    F = filas_op(p85, r, cobrar_suma)
    R = filas_op(rival, r, cobrar_suma)
    K = k_mul_max_r(rival, r)
    c2 = 2 * (R - F)
    c4 = Fraction(4 * (R - F), 3)
    cinf = R - F
    formula = Fraction((R - F) * K, K - 1)
    return {
        "rival": "%dx%d" % (rival["w"], rival["m"]),
        "filas_85": F,
        "filas_rival": R,
        "k_rival": K,
        "C_2": c2,
        "C_4": str(c4),
        "C_inf": cinf,
        "C_formula": str(formula),
        "C_red_min_85": c_red_min(p85),
        "colapsa": c_red_min(p85) > cinf,
    }


def umbral_85(campo, r=0, cobrar_suma=False):
    bits_p = dict(CAMPOS)[campo]
    p85 = config(campo, bits_p, 85, 3)
    salida = []
    for w, m in CONFIGS[campo]:
        if (w, m) == (85, 3):
            continue
        rival = config(campo, bits_p, w, m)
        salida.append(_umbral_rival(campo, bits_p, p85, rival, r,
                                    cobrar_suma))
    return salida


def tabla_ganadores(campo, cobrar_suma=False):
    tabla = []
    for N in N_VALUES:
        for r in R_RATIOS:
            res = comparar(campo, N, r, c_red_min, cobrar_suma)
            tabla.append({
                "N": N,
                "r": r,
                "ganador": res["ganador"],
                "ganadores": res["ganadores"],
                "costes": res["costes"],
            })
    return tabla


def frontera_practica(campo, cobrar_suma=False):
    tabla = tabla_ganadores(campo, cobrar_suma)
    return sorted({fila["ganador"] for fila in tabla if fila["N"] >= 2})


def _circom():
    m_carry_sistema = max(c["m_param"] + c["offset"] for c in CIRCOM)
    ancho_sistema = m_carry_sistema + 3 - 64
    cap_sistema = ancho_sistema - 1
    filas = []
    for caso in CIRCOM:
        m_carry = caso["m_param"] + caso["offset"]
        ancho = m_carry + 3 - 64
        cap = ancho - 1
        signo = sl.cota_signo(64, caso["m_qm"], caso["m_v"],
                              0, 1)["bits_signo"]
        coste_compartido = caso["columnas"] * ancho_sistema
        coste_aislado = caso["columnas"] * ancho
        filas.append({
            "id": caso["id"],
            "columnas": caso["columnas"],
            "m_carry_compartido": m_carry_sistema,
            "capacidad_compartida": cap_sistema,
            "ancho_compartido": ancho_sistema,
            "m_carry_aislado": m_carry,
            "capacidad_aislada": cap,
            "ancho_aislado": ancho,
            "bits_signo": signo,
            "margen_compartido": cap_sistema - signo,
            "margen_aislado": cap - signo,
            "coste_compartido": coste_compartido,
            "coste_aislado": coste_aislado,
            "ahorro_desacople": coste_compartido - coste_aislado,
            "ahorro_hasta_caja": caso["columnas"] * (cap_sistema - signo),
            "ahorro_hasta_caja_ancho":
                caso["columnas"] * (ancho_sistema - signo),
        })
    total = sum(f["ahorro_desacople"] for f in filas)
    q = {f["id"]: f for f in filas}["circom_quadratic_132"]
    return {
        "sistema": {
            "m_carry": m_carry_sistema,
            "capacidad": cap_sistema,
            "ancho": ancho_sistema,
            "regla": ("max sobre llamadores instanciados; desacoplar por "
                      "grado usa el m_carry propio de cada plantilla."),
        },
        "casos": filas,
        "cuadratico_132": {
            "ahorro_desacople": q["ahorro_desacople"],
            "ahorro_hasta_caja": q["ahorro_hasta_caja"],
            "margen_compartido": q["margen_compartido"],
            "margen_aislado": q["margen_aislado"],
        },
        "ahorro_desacople_total": total,
        "nota": ("Desacoplar el 132 ahorra 5x78=390 y conserva margen +38. "
                 "El 5x116=580 exige capacidad 68, margen 0/1; no conserva "
                 "el +38. Desacoplar cambia el margen de +116 a +38."),
    }


def _escenarios_85(campo, cobrar_suma=False):
    filas = []
    for C in C_SCENARIOS:
        for N in (1, 2, 4, 16):
            res = comparar(campo, N, 0, lambda p, C=C: C, cobrar_suma)
            filas.append({"C_red": C, "N": N, "ganador": res["ganador"],
                          "costes": res["costes"]})
    return filas


def construir_recibo():
    configs = {}
    for campo, bits_p in CAMPOS:
        configs[campo] = []
        for w, m in CONFIGS[campo]:
            p = config(campo, bits_p, w, m)
            configs[campo].append({
                "config": "%dx%d" % (w, m),
                "w": w, "m": m, "b": B_REAL,
                "filas_carry": p["filas_carry"],
                "filas_limb": p["filas_limb"],
                "filas_totales": p["filas_totales"],
                "bits_signo": p["bits_signo"],
                "margen_signo": p["margen_signo"],
                "k_mul_max": {str(r): k_mul_max_r(p, r) for r in R_RATIOS},
                "C_red_min": c_red_min(p),
                "C_red_full": c_red_full(p),
            })
    umbrales = {}
    for campo, _ in CAMPOS:
        umbrales[campo] = {
            "libre": umbral_85(campo, r=0, cobrar_suma=False),
            "limb": umbral_85(campo, r=0, cobrar_suma=True),
        }
    ganadores = {}
    for campo, _ in CAMPOS:
        ganadores[campo] = {
            "libre": tabla_ganadores(campo, False),
            "limb": tabla_ganadores(campo, True),
            "frontera_practica_libre": frontera_practica(campo, False),
            "frontera_practica_limb": frontera_practica(campo, True),
        }
    predicciones = {}
    for campo, _ in CAMPOS:
        for etiqueta, cobrar in (("libre", False), ("limb", True)):
            filas = [f for f in ganadores[campo][etiqueta] if f["N"] >= 2]
            predicciones["85x3_colapsa_%s_%s" % (campo, etiqueta)] = \
                all(f["ganador"] != "85x3" for f in filas)
            predicciones["frontera_%s_%s" % (campo, etiqueta)] = \
                ganadores[campo]["frontera_practica_%s" % etiqueta]
    p85 = config("bn254", 254, 85, 3)
    predicciones["C_red_min_85"] = c_red_min(p85)
    predicciones["umbral_85_vs_86_C_inf"] = 3
    predicciones["umbral_85_vs_127_C_inf"] = 2
    predicciones["circom_desacople_132"] = 390
    predicciones["circom_hasta_caja_132"] = 580
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "parte_a_modelo": {
            "formula_finita": "N * filas_op + ceil(N/k) * C_red",
            "formula_amortizada": "filas_op + C_red / k",
            "C_red_min": "m * ceil(w/b) (rango de limbos reducidos)",
            "C_red_full": "filas_totales (pasada completa)",
            "r": "sumas por multiplicacion; entra por k_add=r",
            "N": list(N_VALUES),
            "r_valores": list(R_RATIOS),
            "convencion": ("C_red_min es cota inferior del costo de "
                           "Reduce(); los escenarios enteros se reportan "
                           "aparte. Sin float: Fraction solo para umbrales."),
        },
        "parte_b_configs": configs,
        "parte_c_umbral_85": umbrales,
        "parte_d_ganadores": ganadores,
        "parte_e_escenarios": {
            campo: _escenarios_85(campo, False) for campo, _ in CAMPOS
        },
        "parte_f_circom": _circom(),
        "parte_g_predicciones": predicciones,
        "parte_h_veredicto": (
            "Con C_red_min (15 filas en 85x3), 85x3 no gana para N>=2: "
            "pierde contra 127x2 (BN254) o 64x4 (BLS) si las sumas son "
            "gratis, y contra 86x3 si cada suma paga limb. El umbral exacto "
            "es C_red < 2 asintotico frente a 127x2/64x4 y C_red < 3 "
            "frente a 86x3; a N=2 son 4 y 6. Como C_red_min=15, el colapso "
            "no depende del escenario. BN254 deja dos puntos (127x2 por "
            "costo, 86x3 por margen/amortizacion); BLS deja 64x4 y 86x3, "
            "con cruce en N=16 cuando C_red=16. En circom, desacoplar el "
            "132 ahorra 390 restricciones (5x78) y conserva margen +38; "
            "580 (5x116) es el ahorro hasta la caja, que deja margen 0/1."),
        "resumen": {
            "campos": len(CAMPOS),
            "configs": sum(len(v) for v in CONFIGS.values()),
            "frontera_bn254_libre": ganadores["bn254"][
                "frontera_practica_libre"],
            "frontera_bn254_limb": ganadores["bn254"][
                "frontera_practica_limb"],
            "frontera_bls_libre": ganadores["bls12_381"][
                "frontera_practica_libre"],
            "frontera_bls_limb": ganadores["bls12_381"][
                "frontera_practica_limb"],
            "predicciones_bool": sum(1 for v in predicciones.values()
                                     if isinstance(v, bool)),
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
    print("  configs (b=18):")
    for campo, filas in recibo["parte_b_configs"].items():
        print("  %s" % campo)
        for f in filas:
            print("    %-6s filas=%2d (%2d+%2d) k(r=0/2/6)=%s Cmin=%d"
                  % (f["config"], f["filas_totales"], f["filas_carry"],
                     f["filas_limb"],
                     [f["k_mul_max"][str(r)] for r in (0, 2, 6)],
                     f["C_red_min"]))
    print("  umbrales de 85x3 (C_red_min=15):")
    for campo, d in recibo["parte_c_umbral_85"].items():
        for u in d["libre"]:
            print("    %-9s vs %-5s C2=%d C4=%s Cinf=%d colapsa=%s"
                  % (campo, u["rival"], u["C_2"], u["C_4"], u["C_inf"],
                     u["colapsa"]))
    print("  ganadores con C_red_min (N, r=0/6):")
    for campo, d in recibo["parte_d_ganadores"].items():
        for etiqueta in ("libre", "limb"):
            txt = []
            for N in (2, 4, 16, 256):
                fila = [f for f in d[etiqueta]
                        if f["N"] == N and f["r"] == 0][0]
                txt.append("N=%d:%s" % (N, fila["ganador"]))
            print("    %-9s %-4s %s" % (campo, etiqueta, " ".join(txt)))
    c = recibo["parte_f_circom"]
    print("  circom 132: desacople=%d hasta_caja=%d margen %d->%d"
          % (c["cuadratico_132"]["ahorro_desacople"],
             c["cuadratico_132"]["ahorro_hasta_caja"],
             c["cuadratico_132"]["margen_compartido"],
             c["cuadratico_132"]["margen_aislado"]))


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
            print("RC 1: recibo costo amortizado invalido")
            for f in fallos:
                print(" - %s" % f)
            return 1
        print("RC 0: recibo costo amortizado valido (sha256 %s)"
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
