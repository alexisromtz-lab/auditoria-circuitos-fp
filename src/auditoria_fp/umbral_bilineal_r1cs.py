"""H_ZK_EXT_7: umbral bilineal, semantica P1 y septima clase INDETERMINADO_SVP.

Cierra la ambiguedad de la escalera EXT y convierte la conexion con PORT en una
ley cuantitativa medible.

Semantica P1
------------
Toda la linea EXT se lee bajo **P1 = inyectividad de la reduccion**
``f(B) -> Z/pZ``: una colision es un par de enteros **distintos** ``v != v'`` de
``f(B)`` con ``v = v' (mod p)``.  Las colisiones enteras ``f(w) = f(w')`` son
inocuas bajo P1 (mismo entero, misma clase).  Bajo P2 (binding) casi todo
producto seria colision y la taxonomia colapsaria: P1 es la semantica
foreign-field, la unica que hace coherente ``SEGURO_EXACTO``.

Dos regimenes
-------------
Para ``f(w) = x^T M y``:

    f(w') - f(w) = (M y).dx + (M^T x).dy + dx^T M dy

* Regimen B (``M`` unitaria): la amplitud ``amp = caja^2 * sum|M_ij|`` debe
  alcanzar ``p``.  ``amp < p  =>  0`` colisiones P1 (teorema).
  Umbral seguro exacto: ``caja^2 * sum|M| < p``.
* Regimen A (``M`` generica en ``F_p``): la escala del vector corto del
  reticulo lineal ``Lambda_p`` (``det = p``, dimension ``2d``) es
  ``~ p^{1/(2d)}`` (heuristica gaussiana).  Se mide; la colision *completa*
  exige resolver una congruencia cuadratica (muro SVP) y, si no se halla
  testigo, el veredicto honesto es ``INDETERMINADO_SVP``.
* Regimen C (radix foreign-field ``M_ij = 2^{w(i+j)}``): diagnostico del ancho
  optimo ``w*`` de PORT frente a la amplitud ``E_ff``.  No modifica PORT.

Aritmetica exacta ``int``/``Fraction``; sin reloj ni red; ``python3 -B``.
"""

import argparse
import copy
import hashlib
import json
import os
import shutil
import sys
from fractions import Fraction
from itertools import product
from math import isqrt

if __package__ in (None, ""):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from auditoria_fp import pipeline_portabilidad_r1cs as p5
    from auditoria_fp import reticulo_bilineal_r1cs as e6
    from auditoria_fp import cierre_afin_r1cs as ext3
    from auditoria_fp import propagador_dominios_r1cs as prop
    from auditoria_fp import zonotopo_colision_r1cs as ext4
    from auditoria_fp.auditor_r1cs_externo import (CUERPOS, json_canonico,
                                                  sha256_canonico)
    from auditoria_fp.r1cs import dimension_tangente, es_valido, publico
    from auditoria_fp.r1cs_binario import (a_circuito_interno, parsear_r1cs,
                                          parsear_sym)
else:
    from . import pipeline_portabilidad_r1cs as p5
    from . import reticulo_bilineal_r1cs as e6
    from . import cierre_afin_r1cs as ext3
    from . import propagador_dominios_r1cs as prop
    from . import zonotopo_colision_r1cs as ext4
    from .auditor_r1cs_externo import CUERPOS, json_canonico, sha256_canonico
    from .r1cs import dimension_tangente, es_valido, publico
    from .r1cs_binario import a_circuito_interno, parsear_r1cs, parsear_sym

P = e6.P
N = e6.N
COTA = e6.COTA

P1 = "P1_inyectividad_reduccion"
INDETERMINADO_SVP = "INDETERMINADO_SVP"
SEGURO = e6.SEGURO_EXACTO
COLISION = e6.COLISION_DENSA
FALSO = e6.FALSO_RETICULAR
FUGA = e6.FUGA

MAX_DIVISOR = 1 << 20

# w* documentados en RECIBO_PORTABILIDAD_FF_BATCH (B=256), para el puente.
W_ESTRELLA_B256 = {
    "M31": 12,
    "BabyBear": 12,
    "Goldilocks": 29,
    "BN254": 86,
    "BLS12-381": 86,
}


def _sha_archivo(ruta):
    with open(ruta, "rb") as archivo:
        return hashlib.sha256(archivo.read()).hexdigest()


def _bits(valor, n_bits):
    return [(valor >> i) & 1 for i in range(n_bits)]


def _lcg(semilla, n):
    """Secuencia entera determinista (sin ``random``)."""
    estado = semilla & ((1 << 64) - 1)
    salida = []
    for _ in range(n):
        estado = (estado * 6364136223846793005 + 1442695040888963407) & \
            ((1 << 64) - 1)
        salida.append(estado)
    return salida


# ---------------------------------------------------------------------------
# Algebra exacta de la forma bilineal.
# ---------------------------------------------------------------------------

def mat_vec(matriz, vector):
    return [sum(matriz[i][j] * vector[j] for j in range(len(vector)))
            for i in range(len(matriz))]


def mat_t_vec(matriz, vector):
    n = len(matriz)
    m = len(matriz[0]) if n else 0
    return [sum(matriz[i][j] * vector[i] for i in range(n))
            for j in range(m)]


def evaluar_forma(matriz, x, y):
    return sum(x[i] * matriz[i][j] * y[j]
               for i in range(len(matriz)) for j in range(len(matriz[i])))


def coefs_lineales(matriz, x, y):
    return mat_vec(matriz, y) + mat_t_vec(matriz, x)


def delta_forma(matriz, w0, z):
    """``f(w0 + z) - f(w0)`` exacto, con ``z = (dx, dy)``."""
    d = len(matriz)
    dx, dy = z[:d], z[d:]
    lineal = sum(coefs_lineales(matriz, w0[:d], w0[d:])[k] * z[k]
                 for k in range(2 * d))
    cuadratico = sum(dx[i] * matriz[i][j] * dy[j]
                     for i in range(d) for j in range(d))
    return lineal + cuadratico


def _b_minimo(norma):
    """Menor ``b`` con ``2^b - 1 >= norma``."""
    if norma <= 0:
        return 0
    b = 0
    while (1 << b) - 1 < norma:
        b += 1
    return b


def _prediccion_b(p, d):
    """``ceil(log2(p^{1/(2d)}))`` sin flotantes."""
    return (p.bit_length() + 2 * d - 1) // (2 * d)


# ---------------------------------------------------------------------------
# Escala del canal lineal (Lambda_p) y busqueda de colision completa.
# ---------------------------------------------------------------------------

def escala_canal_lineal(matriz, base, p):
    d = len(matriz)
    coefs = coefs_lineales(matriz, base[:d], base[d:])
    reducida = e6.lll_int(e6.base_lambda(coefs, p))
    normas = [sum(v * v for v in vector) for vector in reducida if any(vector)]
    norma_sq = min(normas) if normas else 0
    norma = isqrt(norma_sq)
    potencia = norma_sq ** d if norma_sq else 0
    return {
        "base": list(base),
        "coefs": coefs,
        "det": e6.det_int(reducida),
        "dim": 2 * d,
        "norma_sq": norma_sq,
        "norma": norma,
        "b_que_contiene": _b_minimo(norma),
        "norma_sq_pow_d": potencia,
        "ratio_bits_vs_p": (potencia.bit_length() - p.bit_length())
                           if potencia else None,
        "gaussiana_compatible": bool(
            potencia and abs(potencia.bit_length() - p.bit_length()) <= 2 * d),
    }


def decidir_lambda(matriz, caja, p, bases, radio=2):
    """Busca un testigo P1 en ``Lambda_p(base)`` con filtro exacto completo."""
    d = len(matriz)
    for base in bases:
        if not all(0 <= base[k] <= caja for k in range(2 * d)):
            continue
        coefs = coefs_lineales(matriz, base[:d], base[d:])
        reducida = e6.lll_int(e6.base_lambda(coefs, p))
        if not all(e6.en_reticulo(v, coefs, p) for v in reducida):
            continue
        for coeficientes in product(range(-radio, radio + 1), repeat=2 * d):
            if not any(coeficientes):
                continue
            vector = [sum(coeficientes[i] * reducida[i][k]
                          for i in range(2 * d)) for k in range(2 * d)]
            w1 = [base[k] + vector[k] for k in range(2 * d)]
            if not all(0 <= w1[k] <= caja for k in range(2 * d)):
                continue
            delta = delta_forma(matriz, base, vector)
            if delta % p == 0 and delta != 0:
                return {
                    "colision": True, "base": list(base), "vector": vector,
                    "w1": w1, "delta": delta, "en_caja": True,
                    "cuadratico": sum(vector[i] * matriz[i][j] * vector[d + j]
                                      for i in range(d) for j in range(d)),
                }
    return {"colision": False, "motivo": "sin testigo en la busqueda acotada"}


def bases_deterministas(caja, d, extra=2, semilla=20261210):
    puntos = [[0] * (2 * d), [caja // 2] * (2 * d), [caja] * (2 * d)]
    for valor in _lcg(semilla, extra * 2 * d):
        puntos.append([valor % (caja + 1) for _ in range(2 * d)])
    vistos = set()
    unicos = []
    for punto in puntos:
        clave = tuple(punto)
        if clave not in vistos:
            vistos.add(clave)
            unicos.append(punto)
    return unicos


# ---------------------------------------------------------------------------
# Familias de matrices.
# ---------------------------------------------------------------------------

def matriz_unitaria(d):
    """``I + superdiagonal``: rango ``d``, no factorizable para ``d >= 2``."""
    return [[1 if (i == j or j == i + 1) else 0 for j in range(d)]
            for i in range(d)]


def matriz_generica(d, semilla=1061109567):
    flujo = _lcg(semilla, d * d)
    matriz = [[0] * d for _ in range(d)]
    k = 0
    for i in range(d):
        for j in range(d):
            valor = flujo[k] % P
            matriz[i][j] = valor if valor >= 2 else 2
            k += 1
    return matriz


def suma_absoluta(matriz):
    return sum(abs(valor) for fila in matriz for valor in fila)


def cota_amplitud(matriz, caja):
    """Cota exacta ``caja^2 * sum|M|`` de ``|f(w)-f(w')|`` en la caja."""
    return caja * caja * suma_absoluta(matriz)


# ---------------------------------------------------------------------------
# Semantica P1 y septima clase.
# ---------------------------------------------------------------------------

def separar_preimagenes_de_clases(p, cota):
    espectro = p5.espectro_fermat(p, cota)
    clase = (cota * cota) % p
    return {
        "cota": cota,
        "clase_colisionante": clase,
        "preimagenes_enteras": [list(par) for par in espectro["pares"]],
        "n_preimagenes_enteras": espectro["n_pares"],
        "tau": espectro["tau"],
        "producto_preimagenes": cota * cota - p,
        "colision_entre_valores": [cota * cota, cota * cota - p],
        "residuos_iguales": (cota * cota) % p == (cota * cota - p) % p,
        "delta_entre_valores": p,
        "nota": "las 16 preimagenes comparten el entero 2^32-1; la colision "
                "modular real es entre la clase {2^32-1} y la clase {2^64}",
        "espectro": espectro,
    }


def analizar_forma(matriz, caja, p, bases=None, radio=2):
    """Auditor de una forma ponderada ``x^T M y`` sobre ``[0,caja]^{2d}``."""
    d = len(matriz)
    if bases is None:
        bases = bases_deterministas(caja, d, extra=2)
    escala = escala_canal_lineal(matriz, bases[0], p)
    cota = cota_amplitud(matriz, caja)
    if cota < p:
        return {"veredicto": SEGURO, "motivo": "amplitud < p (teorema)",
                "cota_amplitud": cota, "escala": escala,
                "septima_clase": False}
    busqueda = decidir_lambda(matriz, caja, p, bases, radio=radio)
    if busqueda["colision"]:
        return {"veredicto": COLISION, "motivo": "testigo P1 exacto",
                "cota_amplitud": cota, "escala": escala,
                "testigo": busqueda, "septima_clase": False}
    return {
        "veredicto": INDETERMINADO_SVP,
        "motivo": "amplitud >= p pero sin testigo P1 en la busqueda acotada; "
                  "no hay prueba de inyectividad (muro SVP)",
        "cota_amplitud": cota, "escala": escala,
        "frontera_inferior_lll": escala["norma"],
        "frontera_superior_amplitud": cota,
        "septima_clase": True,
    }


def clasificar_p1(modelo, simbolos, dominios):
    """Envuelve EXT6 para el caso no ponderado; anota la semantica P1."""
    resultado = e6.auditar_portabilidad_r1cs_unificado4(
        modelo, simbolos, dominios)
    salida = dict(resultado)
    salida["semantica"] = P1
    if resultado.get("veredicto") == e6.INDETERMINADO:
        salida["veredicto"] = INDETERMINADO_SVP
        salida["septima_clase"] = True
    return salida


# ---------------------------------------------------------------------------
# Barridos de calibracion.
# ---------------------------------------------------------------------------

def barrer_familia_B(d, p, bases_extra=1):
    matriz = matriz_unitaria(d)
    norma1 = suma_absoluta(matriz)
    caja_segura = isqrt((p - 1) // norma1)
    while norma1 * (caja_segura + 1) * (caja_segura + 1) < p:
        caja_segura += 1
    while caja_segura > 0 and norma1 * caja_segura * caja_segura >= p:
        caja_segura -= 1
    caja_critica = caja_segura + 1
    bases = bases_deterministas(caja_critica, d, extra=bases_extra)
    busqueda = decidir_lambda(matriz, caja_critica, p, bases, radio=2)
    escala = escala_canal_lineal(
        matriz, bases_aleatorias(caja_critica, d, n=1)[0], p)
    return {
        "d": d,
        "matriz": matriz,
        "norma_1": norma1,
        "caja_segura_max": caja_segura,
        "cota_segura": norma1 * caja_segura * caja_segura,
        "cota_segura_bajo_p": norma1 * caja_segura * caja_segura < p,
        "caja_critica": caja_critica,
        "cota_critica": norma1 * caja_critica * caja_critica,
        "cota_critica_sobre_p": norma1 * caja_critica * caja_critica >= p,
        "testigo_en_critica": busqueda["colision"],
        "veredicto_critica": (COLISION if busqueda["colision"]
                              else INDETERMINADO_SVP),
        "escala_lineal_informativa": escala,
        "gaussiana_aplica": False,
        "frontera_superior_amplitud": norma1 * caja_critica * caja_critica,
        "nota": "amp < p en la caja segura (teorema); en la critica no se "
                "halla testigo con busqueda acotada => INDETERMINADO_SVP",
    }


def bases_aleatorias(caja, d, n=5, semilla=99991):
    """Puntos interiores pseudoaleatorios (sin simetrias de progresion)."""
    if caja < 3:
        return [[max(0, caja // 2)] * (2 * d)]
    flujo = _lcg(semilla, n * 2 * d)
    salida = []
    k = 0
    for _ in range(n):
        salida.append([1 + flujo[k + i] % (caja - 1) for i in range(2 * d)])
        k += 2 * d
    return salida


def barrer_familia_A(d, p, semilla=1061109567):
    matriz = matriz_generica(d, semilla)
    bases = bases_aleatorias(COTA, d, n=5)
    escalas = [escala_canal_lineal(matriz, base, p) for base in bases]
    b_lista = sorted(escala["b_que_contiene"] for escala in escalas)
    b_medido = b_lista[len(b_lista) // 2]
    prediccion = _prediccion_b(p, d)
    compatibles = sum(1 for escala in escalas if escala["gaussiana_compatible"])
    # intento de colision completa en una caja pequena (septima clase)
    caja_chica = (1 << 4) - 1
    intento = decidir_lambda(matriz, caja_chica, p,
                             bases_deterministas(caja_chica, d, extra=2),
                             radio=2)
    return {
        "d": d,
        "semilla": semilla,
        "matriz": matriz,
        "prediccion_b": prediccion,
        "b_medido": b_medido,
        "b_min": b_lista[0],
        "b_max": b_lista[-1],
        "gaussiana_confirmada": abs(b_medido - prediccion) <= 1,
        "norma_sq_min": min(escala["norma_sq"] for escala in escalas),
        "norma_sq_max": max(escala["norma_sq"] for escala in escalas),
        "norma_min": min(escala["norma"] for escala in escalas),
        "norma_max": max(escala["norma"] for escala in escalas),
        "escalas": escalas,
        "bases_compatibles": compatibles,
        "bases_totales": len(escalas),
        "caja_chica": caja_chica,
        "colision_completa_en_caja_chica": intento["colision"],
        "veredicto": (INDETERMINADO_SVP if not intento["colision"]
                      else COLISION),
        "ley_gaussiana": "norma_sq ~ p^{1/d}, norma ~ p^{1/(2d)}",
        "desviacion_bits": b_medido - prediccion,
    }


# ---------------------------------------------------------------------------
# Puente PORT (diagnostico).
# ---------------------------------------------------------------------------

def e_ff(m, w):
    limite = (1 << w) - 1
    return 2 * m * limite * limite + limite


def w_ff(p, B):
    mejor = None
    for w in range(1, B + 1):
        m = -(-B // w)
        if e_ff(m, w) < p:
            mejor = w
    return mejor


def puente_port(p, B, w_estrella, nombre, max_dim_lll=8):
    m = -(-B // w_estrella)
    matriz = [[pow(2, w_estrella * (i + j), p) for j in range(m)]
              for i in range(m)]
    escala = None
    if 2 * m <= max_dim_lll:
        caja_limb = (1 << w_estrella) - 1
        base = bases_aleatorias(caja_limb, m, n=1)[0]
        escala = escala_canal_lineal(matriz, base, p)
    solido = w_ff(p, B)
    return {
        "cuerpo": nombre,
        "p": str(p),
        "B": B,
        "w_estrella": w_estrella,
        "m": m,
        "w_ff_solido": solido,
        "coincide_w_estrella_y_w_ff": w_estrella == solido,
        "e_ff_w": e_ff(m, w_estrella),
        "e_ff_bajo_p": e_ff(m, w_estrella) < p,
        "lll_omitido": escala is None,
        "escala_lll": escala,
        "nota": "diagnostico; no modifica PORT",
    }


# ---------------------------------------------------------------------------
# Circuito .r1cs de una forma ponderada (certificado binario).
# ---------------------------------------------------------------------------

def modelo_forma(p, matriz, n_bits):
    d = len(matriz)
    wz = 1
    wx = [2 + i for i in range(d)]
    wy = [2 + d + i for i in range(d)]
    desplazamiento = 2 + 2 * d
    grupos = []
    for _ in range(2 * d):
        grupos.append([desplazamiento + i for i in range(n_bits)])
        desplazamiento += n_bits
    bits_x = grupos[:d]
    bits_y = grupos[d:]
    productos = {}
    restricciones = []
    for i in range(d):
        for j in range(d):
            if matriz[i][j] == 0:
                continue
            cable = desplazamiento
            desplazamiento += 1
            productos[(i, j)] = cable
            restricciones.append({"A": [(wx[i], 1)], "B": [(wy[j], 1)],
                                  "C": [(cable, 1)]})
    for cables in bits_x + bits_y:
        for cable in cables:
            restricciones.append({"A": [(cable, 1)], "B": [(cable, 1)],
                                  "C": [(cable, 1)]})
    for cable, bits in list(zip(wx, bits_x)) + list(zip(wy, bits_y)):
        restricciones.append({"A": [(cable, 1)], "B": [(0, 1)],
                              "C": [(b, 1 << i) for i, b in enumerate(bits)]})
    fila = [(productos[(i, j)], matriz[i][j])
            for i in range(d) for j in range(d) if matriz[i][j] != 0]
    restricciones.append({"A": [(0, 1)], "B": fila, "C": [(wz, 1)]})
    n_wires = desplazamiento
    n_prv = len(wx) + len(wy) + 2 * d * n_bits + len(productos)
    binario = ext4._binario(p, n_wires, 1, 0, n_prv, restricciones)
    nombres = ["1", "main.z"]
    nombres += ["main.x_%d" % i for i in range(d)]
    nombres += ["main.y_%d" % i for i in range(d)]
    for i in range(d):
        nombres += ["main.bx_%d_%d" % (i, k) for k in range(n_bits)]
    for j in range(d):
        nombres += ["main.by_%d_%d" % (j, k) for k in range(n_bits)]
    for i in range(d):
        for j in range(d):
            if matriz[i][j] != 0:
                nombres.append("main.t_%d_%d" % (i, j))
    return binario, ext4._simbolos(nombres)


def dominios_forma(cota, d, n_bits):
    dominios = {}
    for i in range(d):
        dominios["main.x_%d" % i] = [0, cota]
    for j in range(d):
        dominios["main.y_%d" % j] = [0, cota]
    for i in range(d):
        for k in range(n_bits):
            dominios["main.bx_%d_%d" % (i, k)] = [0, 1]
    for j in range(d):
        for k in range(n_bits):
            dominios["main.by_%d_%d" % (j, k)] = [0, 1]
    return dominios


def testigo_forma(x, y, p, matriz, n_bits):
    d = len(matriz)
    total = 2 + 2 * d + 2 * d * n_bits
    total += sum(1 for i in range(d) for j in range(d) if matriz[i][j] != 0)
    testigo = [0] * total
    testigo[0] = 1
    z = sum(x[i] * matriz[i][j] * y[j]
            for i in range(d) for j in range(d)) % p
    testigo[1] = z
    for i in range(d):
        testigo[2 + i] = x[i]
    for j in range(d):
        testigo[2 + d + j] = y[j]
    base = 2 + 2 * d
    for valor in list(x) + list(y):
        for k in range(n_bits):
            testigo[base + k] = (valor >> k) & 1
        base += n_bits
    for i in range(d):
        for j in range(d):
            if matriz[i][j] == 0:
                continue
            testigo[base] = (x[i] * y[j]) % p
            base += 1
    return testigo


def _caso_certificado_producto():
    """Certificado binario real: ``z = u v`` con el par de Fermat (k=1)."""
    p = P
    matriz = [[1]]
    n_bits = 33
    caja = N
    binario, simbolos = modelo_forma(p, matriz, n_bits)
    dominios = dominios_forma(caja, 1, n_bits)
    temporal, r1cs, sym, dom = ext4._escribir_temporal(
        binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos = ext4._cargar(r1cs, sym)
        pares = [([N], [N]), ([3], [1431655765])]
        registros = []
        for x, y in pares:
            testigo = testigo_forma(x, y, p, matriz, n_bits)
            circuito = a_circuito_interno(modelo, testigo)
            rango, dof = dimension_tangente(circuito, testigo)
            registros.append({
                "u": x[0], "v": y[0],
                "producto": x[0] * y[0],
                "residuo": (x[0] * y[0]) % p,
                "valido": es_valido(circuito, testigo),
                "publico": publico(circuito, testigo),
                "rango": rango, "dof": dof,
            })
        return {
            "nombre": "certificado_producto",
            "caja": caja,
            "n_bits": n_bits,
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "n_prv": modelo["n_prv_in"],
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "testigos": registros,
            "delta": N * N - (3 * 1431655765),
            "delta_es_p": N * N - (3 * 1431655765) == p,
            "publicos_iguales": registros[0]["publico"] ==
                                registros[1]["publico"],
            "todos_validos": all(r["valido"] for r in registros),
        }
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


# ---------------------------------------------------------------------------
# Recibo.
# ---------------------------------------------------------------------------

def _parte_a():
    separacion = separar_preimagenes_de_clases(P, N)
    referencia = e6._casos_parte_c()
    clasificacion = [
        {"nombre": caso["nombre"], "veredicto": caso["veredicto"],
         "etapa": caso["etapa"], "semantica": P1}
        for caso in referencia]
    d7 = 2
    matriz = matriz_generica(d7, semilla=7)
    caja = (1 << 4) - 1
    septima = analizar_forma(matriz, caja, P,
                             bases_deterministas(caja, d7, extra=2))
    return {
        "nombre": "semantica_p1_y_septima_clase",
        "descripcion": "P1 separa preimagenes enteras de colisiones entre "
                       "clases; INDETERMINADO_SVP es la frontera SVP",
        "separacion": separacion,
        "clasificacion_referencia_p1": clasificacion,
        "caso_indeterminado_svp": septima,
    }


def _parte_b():
    d = 2
    resultado = barrer_familia_B(d, P)
    return resultado


def _parte_c():
    resultados = [barrer_familia_A(d, P) for d in (1, 2, 3)]
    return {
        "descripcion": "escala del canal lineal Lambda_p frente a la ley "
                       "gaussiana p^{1/(2d)}",
        "resultados": resultados,
        "certificado_d1": _caso_certificado_producto(),
        "ley_observada": [
            {"d": r["d"], "b_medido": r["b_medido"],
             "b_predicho": r["prediccion_b"],
             "desviacion_bits": r["desviacion_bits"]}
            for r in resultados],
    }


def _parte_d():
    filas = []
    for nombre, p in CUERPOS:
        w_estrella = W_ESTRELLA_B256.get(nombre)
        if w_estrella is None:
            continue
        filas.append(puente_port(p, 256, w_estrella, nombre))
    return {
        "descripcion": "w* de PORT frente a E_ff y la escala LLL del radix",
        "filas": filas,
    }


_RECIBO = None


def construir_recibo():
    global _RECIBO
    if _RECIBO is None:
        parte_a = _parte_a()
        parte_b = _parte_b()
        parte_c = _parte_c()
        parte_d = _parte_d()
        doc = {
            "esquema": "auditoria-fp/auditor-r1cs-ext7-v1",
            "hipotesis": "H_ZK_EXT_7",
            "semantica": P1,
            "ley_regimenes": (
                "B unitaria: amp = caja^2 sum|M| < p => 0 colisiones "
                "(teorema); A generica: ||vector corto Lambda_p|| ~ "
                "p^{1/(2d)} (gaussiana); C radix: w* de PORT como "
                "diagnostico"),
            "cuerpos": [{"nombre": nombre, "p": str(p)}
                        for nombre, p in CUERPOS],
            "parte_a": parte_a,
            "parte_b": parte_b,
            "parte_c": parte_c,
            "parte_d": parte_d,
            "septima_clase": INDETERMINADO_SVP,
            "clases": [
                FUGA, SEGURO, e6.FALSO_CONSERVADOR, e6.COLISION_REAL,
                FALSO, COLISION, INDETERMINADO_SVP],
        }
        doc["digest"] = sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"})
        _RECIBO = doc
    return copy.deepcopy(_RECIBO)


def _verificar_parte_a(parte, fallos):
    sep = parte.get("separacion", {})
    if sep.get("tau") != 32:
        fallos.append("parte_a: tau distinto de 32")
    if sep.get("n_preimagenes_enteras") != 16:
        fallos.append("parte_a: se esperaban 16 preimagenes enteras")
    if not sep.get("residuos_iguales"):
        fallos.append("parte_a: los residuos entre valores no coinciden")
    if sep.get("delta_entre_valores") != P:
        fallos.append("parte_a: la colision entre valores no es p")
    septima = parte.get("caso_indeterminado_svp", {})
    if septima.get("veredicto") != INDETERMINADO_SVP:
        fallos.append("parte_a: el caso d>=2 generico no dio INDETERMINADO_SVP")
    if not septima.get("septima_clase"):
        fallos.append("parte_a: septima_clase no marcada")
    if not (septima.get("frontera_superior_amplitud", 0) >= P):
        fallos.append("parte_a: la cota de amplitud no supera p")


def _verificar_parte_b(parte, fallos):
    if not parte.get("cota_segura_bajo_p"):
        fallos.append("parte_b: la cota segura no queda bajo p")
    if not parte.get("cota_critica_sobre_p"):
        fallos.append("parte_b: la cota critica no supera p")
    if parte.get("caja_critica") != parte.get("caja_segura_max", 0) + 1:
        fallos.append("parte_b: caja critica inconsistente")
    if parte.get("veredicto_critica") not in (COLISION, INDETERMINADO_SVP):
        fallos.append("parte_b: veredicto critico invalido")


def _verificar_parte_c(parte, fallos):
    resultados = parte.get("resultados", [])
    if [r.get("d") for r in resultados] != [1, 2, 3]:
        fallos.append("parte_c: faltan d=1,2,3")
    for r in resultados:
        if r.get("b_medido") is None:
            fallos.append("parte_c: b_medido ausente en d=%s" % r.get("d"))
        if r.get("prediccion_b") != _prediccion_b(P, r.get("d", 1)):
            fallos.append("parte_c: prediccion_b inconsistente")
        if r.get("veredicto") not in (INDETERMINADO_SVP, COLISION):
            fallos.append("parte_c: veredicto invalido")
        if r.get("colision_completa_en_caja_chica"):
            fallos.append("parte_c: la caja chica no deberia certificar "
                          "colision completa")
        escala = r.get("escalas", [{}])[0]
        if escala.get("det") in (None, 0):
            fallos.append("parte_c: det del reticulo nulo")
    certificado = parte.get("certificado_d1", {})
    if not certificado.get("delta_es_p"):
        fallos.append("parte_c: el certificado d=1 no tiene delta = p")
    if not certificado.get("publicos_iguales"):
        fallos.append("parte_c: el certificado d=1 no comparte publico")
    if not certificado.get("todos_validos"):
        fallos.append("parte_c: el certificado d=1 tiene testigos invalidos")


def _verificar_parte_d(parte, fallos):
    filas = parte.get("filas", [])
    if not filas:
        fallos.append("parte_d: sin filas")
    for fila in filas:
        if not fila.get("e_ff_bajo_p"):
            fallos.append("parte_d: E_ff(w*) no queda bajo p")
        m = fila.get("m")
        w = fila.get("w_estrella")
        if m != -(-256 // w):
            fallos.append("parte_d: m inconsistente")


def verificar_recibo(doc):
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/auditor-r1cs-ext7-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_EXT_7":
        fallos.append("hipotesis distinta")
    if doc.get("semantica") != P1:
        fallos.append("semantica distinta de P1")
    if doc.get("digest") != sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}):
        fallos.append("el digest no recomputa")
    try:
        _verificar_parte_a(doc.get("parte_a", {}), fallos)
        _verificar_parte_b(doc.get("parte_b", {}), fallos)
        _verificar_parte_c(doc.get("parte_c", {}), fallos)
        _verificar_parte_d(doc.get("parte_d", {}), fallos)
    except (KeyError, TypeError, ValueError) as error:
        fallos.append("recibo mal formado: %s" % error)
    esperado = construir_recibo()
    if json_canonico(doc) != json_canonico(esperado):
        fallos.append("el recibo no coincide con la reconstruccion "
                      "determinista")
    return fallos


def _resumen(doc):
    lineas = ["umbral bilineal y semantica P1  H_ZK_EXT_7",
              "  digest %s" % doc["digest"]]
    a = doc["parte_a"]
    lineas.append("  A preimagenes enteras=%d tau=%d colision_entre_valores=%s"
                  % (a["separacion"]["n_preimagenes_enteras"],
                     a["separacion"]["tau"],
                     a["separacion"]["colision_entre_valores"]))
    lineas.append("    septima clase: %s"
                  % a["caso_indeterminado_svp"]["veredicto"])
    b = doc["parte_b"]
    lineas.append("  B unitaria d=%d norma1=%d caja_segura=%d caja_critica=%d "
                  "veredicto=%s"
                  % (b["d"], b["norma_1"], b["caja_segura_max"],
                     b["caja_critica"], b["veredicto_critica"]))
    for r in doc["parte_c"]["resultados"]:
        lineas.append("  C d=%d b_medido=%d b_predicho=%d desv=%d "
                      "norma_sq=%d"
                      % (r["d"], r["b_medido"], r["prediccion_b"],
                         r["desviacion_bits"], r["norma_sq_min"]))
    for fila in doc["parte_d"]["filas"]:
        lineas.append("  D %-11s w*=%d m=%d w_ff=%s E_ff<p:%s lll:%s"
                      % (fila["cuerpo"], fila["w_estrella"], fila["m"],
                         fila["w_ff_solido"], fila["e_ff_bajo_p"],
                         "omitido" if fila["lll_omitido"] else "ok"))
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="umbral_bilineal_r1cs")
    ap.add_argument("--escribir", default=None)
    ap.add_argument("--verificar", default=None)
    ap.add_argument("--formato", choices=("json", "texto"), default="texto")
    return ap


def main(argv=None):
    args = _parser().parse_args(argv)
    if args.verificar:
        with open(args.verificar, encoding="utf-8") as archivo:
            doc = json.load(archivo)
        fallos = verificar_recibo(doc)
        if fallos:
            for fallo in fallos:
                sys.stderr.write("FALLA %s\n" % fallo)
            return 1
        print("RC 0: el recibo de H_ZK_EXT_7 recomputa")
        return 0
    doc = construir_recibo()
    fallos = verificar_recibo(doc)
    if fallos:
        for fallo in fallos:
            sys.stderr.write("FALLA %s\n" % fallo)
        return 1
    if args.escribir:
        with open(args.escribir, "w", encoding="utf-8") as archivo:
            archivo.write(json.dumps(doc, indent=1, sort_keys=True,
                                     ensure_ascii=False) + "\n")
        print("escrito: %s" % args.escribir)
    if args.formato == "json":
        print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False))
    else:
        print(_resumen(doc))
    return 0


if __name__ == "__main__":
    sys.exit(main())
