"""H_ZK_EXT_6: retículo de Minkowski Lambda_p y auditor bilineal de 4 etapas.

Cierra el hueco que deja ``H_ZK_EXT_5``: una forma bilineal **densa**
``z = x^T M y`` (o una acumulación de productos ``z = sum x_i y_i``) puede
tener cada termino por debajo de ``p`` y, sin embargo, sumar una amplitud
``>= p``.

Parte A  reticulo de colision ``Lambda_p``.

  Dado el punto base ``(x, y)``, la diferencia ``f(x+dx, y+dy) - f(x, y)``
  vale exactamente

      (M y).dx + (M^T x).dy + dx^T M dy.

  La parte lineal define el reticulo ``Lambda_p(x,y) = {z : c.z = 0 mod p}``
  con ``c = (M y, M^T x)``; la parte cuadratica ``dx^T M dy`` actua como
  filtro exacto.  Se construye una base de ``Lambda_p`` de determinante
  ``p``, se reduce con LLL entero exacto (Gram-Schmidt en ``Fraction``,
  cero ``float``) y se certifican vectores de colision dentro de ``B - B``.

Parte B  colision densa con testigos aislados ``k_int = 0``.

  ``z = x1 y1 + x2 y2`` con ``x_i, y_i in [0, 2^32 - 1]``: cada producto
  queda por debajo de ``p``, pero la suma alcanza ``p`` exacto.  Con las
  descomposiciones binarias de 32 bits de los cuatro operandos
  (136 cables, 135 restricciones) se tiene ``dof = 0`` y ``k_int = 0``.

Parte C  auditor de 4 etapas.

  1 ``FUGA_SIN_COTA``; 2 ``SEGURO_EXACTO`` (amplitud agregada < p);
  3 ``FALSO_POSITIVO_CONSERVADOR`` / ``COLISION_REAL_CERTIFICADA``;
  4 ``FALSO_POSITIVO_RETICULAR`` / ``COLISION_BILINEAL_DENSA``.

Aritmetica exacta ``int``/``Fraction``; sin reloj ni red; ``python3 -B``.
"""

import argparse
import hashlib
import json
import os
import shutil
import sys
from fractions import Fraction
from math import isqrt

if __package__ in (None, ""):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from auditoria_fp import cierre_afin_r1cs as ext3
    from auditoria_fp import pipeline_portabilidad_r1cs as p5
    from auditoria_fp import propagador_dominios_r1cs as prop
    from auditoria_fp import zonotopo_colision_r1cs as ext4
    from auditoria_fp.auditor_r1cs_externo import (CUERPOS, json_canonico,
                                                  sha256_canonico)
    from auditoria_fp.r1cs import dimension_tangente, es_valido, publico
    from auditoria_fp.r1cs_binario import (a_circuito_interno, parsear_r1cs,
                                          parsear_sym)
else:
    from . import cierre_afin_r1cs as ext3
    from . import pipeline_portabilidad_r1cs as p5
    from . import propagador_dominios_r1cs as prop
    from . import zonotopo_colision_r1cs as ext4
    from .auditor_r1cs_externo import CUERPOS, json_canonico, sha256_canonico
    from .r1cs import dimension_tangente, es_valido, publico
    from .r1cs_binario import (a_circuito_interno, parsear_r1cs, parsear_sym)

P = ext4.P_GOLDILOCKS
N = ext4.N_DOMINIO
COTA = N - 1
NB = 32

FUGA = ext3.FUGAB
SEGURO_EXACTO = p5.SEGURO_EXACTO
FALSO_CONSERVADOR = p5.FALSO_POSITIVO
COLISION_REAL = p5.COLISION_REAL
FALSO_RETICULAR = "FALSO_POSITIVO_RETICULAR"
COLISION_DENSA = "COLISION_BILINEAL_DENSA"
INDETERMINADO = "INDETERMINADO_RETICULAR"

MAX_DIVISOR = 1 << 24


def _sha_archivo(ruta):
    with open(ruta, "rb") as archivo:
        return hashlib.sha256(archivo.read()).hexdigest()


# ---------------------------------------------------------------------------
# Parte A: reticulo Lambda_p y reduccion exacta.
# ---------------------------------------------------------------------------

def base_lambda(coefs, p):
    """Base de ``{z in Z^n : coefs . z = 0 mod p}`` de determinante ``p``."""
    n = len(coefs)
    pivote = next((i for i, c in enumerate(coefs) if c % p), None)
    if pivote is None:
        return [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    inverso = pow(coefs[pivote] % p, p - 2, p)
    base = []
    for i in range(n):
        if i == pivote:
            continue
        vector = [0] * n
        vector[i] = 1
        vector[pivote] = (-coefs[i] * inverso) % p
        base.append(vector)
    ultimo = [0] * n
    ultimo[pivote] = p
    base.append(ultimo)
    return base


def det_int(matriz):
    """Determinante exacto por Bareiss (enteros, sin divisiones no exactas)."""
    a = [fila[:] for fila in matriz]
    n = len(a)
    signo = 1
    anterior = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    a[k], a[i] = a[i], a[k]
                    signo = -signo
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // anterior
        anterior = a[k][k]
        for i in range(k + 1, n):
            a[i][k] = 0
    return signo * a[n - 1][n - 1]


def lll_int(base, delta=Fraction(3, 4), max_pasos=10000):
    """LLL exacto: Gram-Schmidt en ``Fraction``, cero ``float``."""
    b = [[int(x) for x in vector] for vector in base]
    n = len(b)
    m = len(b[0])

    def gram():
        b_star = []
        mu = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            vector = [Fraction(x) for x in b[i]]
            for j in range(i):
                denominador = sum(x * x for x in b_star[j])
                if denominador:
                    mu[i][j] = sum(Fraction(b[i][k]) * b_star[j][k]
                                   for k in range(m)) / denominador
                for k in range(m):
                    vector[k] -= mu[i][j] * b_star[j][k]
            b_star.append(vector)
        return b_star, mu

    b_star, mu = gram()
    k = 1
    pasos = 0
    while k < n and pasos < max_pasos:
        pasos += 1
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                b[k] = [b[k][i] - q * b[j][i] for i in range(m)]
                b_star, mu = gram()
        if sum(x * x for x in b_star[k]) >= (
                delta - mu[k][k - 1] ** 2) * sum(x * x for x in b_star[k - 1]):
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            b_star, mu = gram()
            k = max(k - 1, 1)
    return b


def en_reticulo(vector, coefs, p):
    return sum(c * z for c, z in zip(coefs, vector)) % p == 0


def _divisores_cap(n, cap=MAX_DIVISOR):
    if n <= 0:
        return []
    salida = []
    for d in range(1, min(isqrt(n), cap) + 1):
        if n % d == 0:
            salida.append(d)
            salida.append(n // d)
    return sorted(set(salida))


# ---------------------------------------------------------------------------
# Construccion de colisiones densas: suma de productos.
# ---------------------------------------------------------------------------

def colision_suma_productos(cota, d, p):
    """``sum x_i y_i = k p`` con ``x_i, y_i in [0, cota]``."""
    for k in range(1, d + 1):
        objetivo = k * p - (d - 1) * cota * cota
        if objetivo < 0 or objetivo > cota * cota:
            continue
        if objetivo == 0:
            xs = [cota] * (d - 1) + [0]
            ys = [cota] * (d - 1) + [0]
            if sum(x * y for x, y in zip(xs, ys)) == k * p:
                return xs, ys, k
            continue
        for a in _divisores_cap(objetivo):
            b = objetivo // a
            if a <= cota and b <= cota:
                xs = [cota] * (d - 1) + [a]
                ys = [cota] * (d - 1) + [b]
                if sum(x * y for x, y in zip(xs, ys)) == k * p:
                    return xs, ys, k
    return None


# ---------------------------------------------------------------------------
# Circuitos .r1cs de la parte B/C.
# ---------------------------------------------------------------------------

def modelo_denso(p, n_bits=NB):
    """``z = x1 y1 + x2 y2`` con descomposicion binaria de los 4 operandos."""
    wz = 1
    wx1, wy1, wx2, wy2 = 2, 3, 4, 5
    desplazamiento = 6
    grupos = []
    for _ in range(4):
        grupos.append([desplazamiento + i for i in range(n_bits)])
        desplazamiento += n_bits
    bx1, by1, bx2, by2 = grupos
    wt1 = desplazamiento
    wt2 = desplazamiento + 1
    n_wires = desplazamiento + 2
    restricciones = []
    for cable in bx1 + by1 + bx2 + by2:
        restricciones.append({"A": [(cable, 1)], "B": [(cable, 1)],
                              "C": [(cable, 1)]})
    for cable, bits in ((wx1, bx1), (wy1, by1), (wx2, bx2), (wy2, by2)):
        restricciones.append({"A": [(cable, 1)], "B": [(0, 1)],
                              "C": [(b, 1 << i) for i, b in enumerate(bits)]})
    restricciones.append({"A": [(wx1, 1)], "B": [(wy1, 1)], "C": [(wt1, 1)]})
    restricciones.append({"A": [(wx2, 1)], "B": [(wy2, 1)], "C": [(wt2, 1)]})
    restricciones.append({"A": [(0, 1)], "B": [(wt1, 1), (wt2, 1)],
                          "C": [(wz, 1)]})
    n_prv = 4 + 4 * n_bits + 2
    binario = ext4._binario(p, n_wires, 1, 0, n_prv, restricciones)
    nombres = ["1", "main.z", "main.x1", "main.y1", "main.x2", "main.y2"]
    nombres += ["main.bx1_%d" % i for i in range(n_bits)]
    nombres += ["main.by1_%d" % i for i in range(n_bits)]
    nombres += ["main.bx2_%d" % i for i in range(n_bits)]
    nombres += ["main.by2_%d" % i for i in range(n_bits)]
    nombres += ["main.t1", "main.t2"]
    return binario, ext4._simbolos(nombres)


def dominios_denso(cota, n_bits=NB):
    dominios = {"main.x1": [0, cota], "main.y1": [0, cota],
                "main.x2": [0, cota], "main.y2": [0, cota]}
    for prefijo in ("bx1", "by1", "bx2", "by2"):
        for i in range(n_bits):
            dominios["main.%s_%d" % (prefijo, i)] = [0, 1]
    return dominios


def _bits(valor, n_bits):
    return [(valor >> i) & 1 for i in range(n_bits)]


def testigo_denso(x1, y1, x2, y2, p, n_bits=NB):
    desplazamiento = 6
    testigo = [0] * (desplazamiento + 4 * n_bits + 2)
    testigo[0] = 1
    testigo[1] = (x1 * y1 + x2 * y2) % p
    testigo[2], testigo[3], testigo[4], testigo[5] = x1, y1, x2, y2
    base = desplazamiento
    for valor in (x1, y1, x2, y2):
        for i in range(n_bits):
            testigo[base + i] = (valor >> i) & 1
        base += n_bits
    testigo[desplazamiento + 4 * n_bits] = (x1 * y1) % p
    testigo[desplazamiento + 4 * n_bits + 1] = (x2 * y2) % p
    return testigo


def modelo_cuadratica_shift(p, k_shift, n_bits=NB):
    """``z = x (x + k_shift)``: una sola fila bilineal, inyectiva mod p."""
    wz = 1
    wx = 2
    bits = [3 + i for i in range(n_bits)]
    n_wires = 3 + n_bits
    restricciones = []
    for cable in bits:
        restricciones.append({"A": [(cable, 1)], "B": [(cable, 1)],
                              "C": [(cable, 1)]})
    restricciones.append({"A": [(wx, 1)], "B": [(0, 1)],
                          "C": [(b, 1 << i) for i, b in enumerate(bits)]})
    restricciones.append({"A": [(wx, 1)], "B": [(0, k_shift), (wx, 1)],
                          "C": [(wz, 1)]})
    n_prv = 1 + n_bits
    binario = ext4._binario(p, n_wires, 1, 0, n_prv, restricciones)
    nombres = ["1", "main.z", "main.x"] + ["main.b_%d" % i
                                           for i in range(n_bits)]
    return binario, ext4._simbolos(nombres)


def dominios_cuadratica_shift(cota, n_bits=NB):
    dominios = {"main.x": [0, cota]}
    for i in range(n_bits):
        dominios["main.b_%d" % i] = [0, 1]
    return dominios


def testigo_cuadratica_shift(x, p, k_shift, n_bits=NB):
    testigo = [0] * (3 + n_bits)
    testigo[0] = 1
    testigo[1] = (x * (x + k_shift)) % p
    testigo[2] = x
    for i in range(n_bits):
        testigo[3 + i] = (x >> i) & 1
    return testigo


# ---------------------------------------------------------------------------
# Auditor de 4 etapas.
# ---------------------------------------------------------------------------

def _desglose_amplitudes(modelo, zon):
    p = modelo["p"]
    intervalos = zon["intervalos"]
    expresiones = zon["expresiones"]
    bilineales = []
    total = 0
    for _, afin_a, afin_b in p5._formas(modelo, expresiones):
        rango = ext4.rango_producto_zonotopo(afin_a, afin_b, intervalos)
        bilineales.append(rango["amplitud"])
        total += rango["amplitud"]
    incompleto = False
    for restriccion in modelo["restricciones"]:
        forma_a = prop._forma(restriccion["A"], p)
        forma_b = prop._forma(restriccion["B"], p)
        forma_c = prop._forma(restriccion["C"], p)
        if prop._forma_lineal(forma_a, forma_b, forma_c) is None:
            continue
        for forma in (forma_a, forma_b, forma_c):
            intervalo = ext3._intervalo_frac(forma, intervalos)
            if intervalo is None:
                if any(base != 0 for base in forma):
                    incompleto = True
            else:
                total += _entero(intervalo[1] - intervalo[0])
    return {"bilineales": bilineales, "total": total,
            "incompleto": incompleto}


def _entero(valor):
    if isinstance(valor, Fraction):
        if valor.denominator != 1:
            raise ValueError("coeficiente no entero: %s" % valor)
        return valor.numerator
    return int(valor)


def _detectar_univariada(afin_a, afin_b):
    bases = {b for b in list(afin_a) + list(afin_b) if b != 0}
    if len(bases) != 1:
        return None
    base = next(iter(bases))
    alfa = afin_a.get(base, 0)
    gamma = afin_a.get(0, 0)
    beta = afin_b.get(base, 0)
    delta = afin_b.get(0, 0)
    return (base, _entero(alfa * beta),
            _entero(alfa * delta + beta * gamma), _entero(gamma * delta))


def _filas_densas(modelo, zon):
    """Productos independientes ``A_i B_i`` de bases distintas."""
    filas = []
    for _, afin_a, afin_b in p5._formas(modelo, zon["expresiones"]):
        sa = [b for b in afin_a if b != 0]
        sb = [b for b in afin_b if b != 0]
        if len(sa) != 1 or len(sb) != 1 or sa[0] == sb[0]:
            continue
        if afin_a.get(0, 0) != 0 or afin_b.get(0, 0) != 0:
            continue
        filas.append((sa[0], afin_a[sa[0]], sb[0], afin_b[sb[0]]))
    return filas or None


def decidir_etapa4(modelo, zon, p):
    decisiones = []
    for _, afin_a, afin_b in p5._formas(modelo, zon["expresiones"]):
        univariada = _detectar_univariada(afin_a, afin_b)
        if univariada is None:
            decisiones = None
            break
        base, a, b, c = univariada
        bajo, alto = zon["intervalos"][base]
        cert = p5.certificar_cuadratica(a, b, c, bajo, alto, p)
        cert["base"] = base
        decisiones.append(cert)
    if decisiones is not None and all(d["inyectivo"] is True
                                      for d in decisiones):
        return {"clase": FALSO_RETICULAR, "via": "cuadratica_univariada",
                "certificados": decisiones}

    filas = _filas_densas(modelo, zon)
    if filas:
        cotas = [zon["intervalos"][b] for fila in filas for b in (fila[0], fila[2])]
        misma_cota = all(c == cotas[0] for c in cotas)
        if misma_cota and cotas[0][0] == 0:
            cota = cotas[0][1]
            coefs = 1
            for _, ca, _, cb in filas:
                coefs *= abs(ca * cb)
            if coefs == 1:
                construccion = colision_suma_productos(cota, len(filas), p)
                if construccion is not None:
                    xs, ys, k = construccion
                    total = sum(x * y for x, y in zip(xs, ys))
                    return {
                        "clase": COLISION_DENSA, "via": "suma_productos",
                        "cota": cota, "n_productos": len(filas),
                        "k": k, "xs": xs, "ys": ys,
                        "suma": total, "es_kp": total == k * p,
                        "en_dominio": all(0 <= v <= cota for v in xs + ys),
                    }
    return {"clase": INDETERMINADO, "via": "sin_decision",
            "nota": "la busqueda reticular acotada no certifica colision y "
                    "no hay prueba de inyectividad"}


def auditar_portabilidad_r1cs_unificado4(modelo, simbolos, dominios):
    p = modelo["p"]
    clasificacion = ext3.clasificar_cables(modelo, simbolos, dominios)
    intervalos = clasificacion["intervalos"]
    n_publicos = modelo["n_pub_out"] + modelo["n_pub_in"]
    cables_publicos = set(range(n_publicos + 1))

    acotados_bilineales = set()
    for restriccion in modelo["restricciones"]:
        forma_a = prop._forma(restriccion["A"], p)
        forma_b = prop._forma(restriccion["B"], p)
        forma_c = prop._forma(restriccion["C"], p)
        if prop._forma_lineal(forma_a, forma_b, forma_c) is not None:
            continue
        if not (prop._todos_conocidos(forma_a, intervalos)
                and prop._todos_conocidos(forma_b, intervalos)):
            continue
        bases_c = [b for b in forma_c if b != 0]
        if len(bases_c) == 1 and abs(forma_c[bases_c[0]]) == 1:
            acotados_bilineales.add(bases_c[0])

    no_acotados_privados = [
        c["nombre"] for c in clasificacion["clases"]
        if c["clase"] == ext3.NO_ACOTADO
        and c["wire"] not in cables_publicos
        and c["wire"] not in acotados_bilineales]
    if no_acotados_privados:
        return {"veredicto": FUGA, "etapa": 1,
                "cables_no_acotados": no_acotados_privados}

    zon = ext4.analizar_zonotopo(modelo, simbolos, dominios)
    desglose = _desglose_amplitudes(modelo, zon)
    if desglose["total"] < p and not desglose["incompleto"]:
        return {"veredicto": SEGURO_EXACTO, "etapa": 2,
                "amplitud_agregada": desglose["total"],
                "amplitudes_bilineales": desglose["bilineales"]}

    if len(desglose["bilineales"]) == 1:
        etapa3 = p5.decidir_diofantico(modelo, zon, p)
        if etapa3["clase"] == COLISION_REAL:
            return {"veredicto": COLISION_REAL, "etapa": 3,
                    "amplitud_agregada": desglose["total"],
                    "decisiones": etapa3["decisiones"]}
        if etapa3["clase"] == FALSO_CONSERVADOR:
            return {"veredicto": FALSO_CONSERVADOR, "etapa": 3,
                    "amplitud_agregada": desglose["total"],
                    "decisiones": etapa3["decisiones"]}

    etapa4 = decidir_etapa4(modelo, zon, p)
    return {"veredicto": etapa4["clase"], "etapa": 4,
            "amplitud_agregada": desglose["total"],
            "amplitudes_bilineales": desglose["bilineales"],
            "detalle": etapa4}


def _caso_pipeline(nombre, binario, simbolos, dominios, descripcion):
    temporal, r1cs, sym, dom = ext4._escribir_temporal(
        binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos = ext4._cargar(r1cs, sym)
        resultado = auditar_portabilidad_r1cs_unificado4(
            modelo, simbolos_leidos, dominios)
        return {
            "nombre": nombre,
            "descripcion": descripcion,
            "veredicto": resultado["veredicto"],
            "etapa": resultado["etapa"],
            "p_fuente": str(modelo["p"]),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "resumen": resultado,
        }
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


# ---------------------------------------------------------------------------
# Construccion del recibo.
# ---------------------------------------------------------------------------

def _caso_parte_a():
    p = P
    coefs = [COTA, COTA, 1 << 16, 1 << 16]
    base = base_lambda(coefs, p)
    reducida = lll_int(base)
    punto_a = [COTA, COTA, 1 << 16, 1 << 16]
    punto_b = [0, 0, 0, 0]
    delta_vector = [punto_b[i] - punto_a[i] for i in range(4)]
    lineal = sum(c * z for c, z in zip(coefs, delta_vector))
    cuadratico = delta_vector[0] * delta_vector[1] + \
        delta_vector[2] * delta_vector[3]
    delta = lineal + cuadratico
    return {
        "nombre": "reticulo_minkowski",
        "descripcion": "Lambda_p(x,y) = {z : (M y).dx + (M^T x).dy = 0 "
                       "mod p}; base de determinante p y LLL entero exacto",
        "p_fuente": str(p),
        "coefs": coefs,
        "base": base,
        "det_base": det_int(base),
        "det_es_p": abs(det_int(base)) == p,
        "base_en_lambda": all(en_reticulo(v, coefs, p) for v in base),
        "base_reducida": reducida,
        "det_reducida": det_int(reducida),
        "det_reducida_es_p": abs(det_int(reducida)) == p,
        "reducida_en_lambda": all(en_reticulo(v, coefs, p)
                                  for v in reducida),
        "normas_reducida": sorted(sum(x * x for x in v) for v in reducida),
        "punto_a": punto_a,
        "punto_b": punto_b,
        "delta_vector": delta_vector,
        "en_caja_diferencias": all(abs(z) <= COTA for z in delta_vector),
        "parte_lineal": lineal,
        "parte_cuadratica": cuadratico,
        "delta": delta,
        "delta_mod_p": delta % p,
        "lineal_mod_p": lineal % p,
        "cuadratico_mod_p": cuadratico % p,
        "es_colision": delta % p == 0 and delta != 0,
        "delta_es_menos_p": delta == -p,
    }


def _caso_parte_b():
    p = P
    binario, simbolos = modelo_denso(p)
    dominios = dominios_denso(COTA)
    temporal, r1cs, sym, dom = ext4._escribir_temporal(
        binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos = ext4._cargar(r1cs, sym)
        construccion = colision_suma_productos(COTA, 2, p)
        xs, ys, k = construccion
        objetivo = k * p - COTA * COTA
        pares = [([COTA, xs[1]], [COTA, ys[1]])]
        vistos = {(xs[1], ys[1])}
        for a in _divisores_cap(objetivo):
            b = objetivo // a
            if a > COTA or b > COTA or (a, b) in vistos:
                continue
            xs2 = [COTA, a]
            ys2 = [COTA, b]
            if sum(x * y for x, y in zip(xs2, ys2)) == k * p:
                pares.append((xs2, ys2))
                vistos.add((a, b))
                if len(pares) >= 3:
                    break
        testigos = []
        for xsi, ysi in pares:
            w_a = testigo_denso(xsi[0], ysi[0], xsi[1], ysi[1], p)
            w_b = testigo_denso(0, 0, 0, 0, p)
            circuito = a_circuito_interno(modelo, w_a)
            rango_a, dof_a = dimension_tangente(circuito, w_a)
            rango_b, dof_b = dimension_tangente(circuito, w_b)
            suma = sum(x * y for x, y in zip(xsi, ysi))
            testigos.append({
                "xs": xsi, "ys": ysi,
                "w_a": w_a, "w_b": w_b,
                "valido_a": es_valido(circuito, w_a),
                "valido_b": es_valido(circuito, w_b),
                "publico_a": publico(circuito, w_a),
                "publico_b": publico(circuito, w_b),
                "publicos_iguales": publico(circuito, w_a) ==
                                     publico(circuito, w_b),
                "suma": suma,
                "delta": suma - 0,
                "delta_es_kp": suma == k * p,
                "rango_a": rango_a, "dof_a": dof_a,
                "rango_b": rango_b, "dof_b": dof_b,
            })
        return {
            "nombre": "colision_densa",
            "tipo": COLISION_DENSA,
            "descripcion": "z = x1 y1 + x2 y2 con x_i,y_i in [0,2^32-1]: "
                           "cada producto < p, la suma alcanza p; 136 "
                           "cables, 135 restricciones, testigos aislados",
            "p_fuente": str(p),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "n_prv": modelo["n_prv_in"],
            "n_pub": 1 + modelo["n_pub_out"] + modelo["n_pub_in"],
            "cota": COTA,
            "amp_por_producto": COTA * COTA,
            "amp_por_producto_bajo_p": COTA * COTA < p,
            "amp_agregada": 2 * COTA * COTA,
            "amp_agregada_sobre_p": 2 * COTA * COTA >= p,
            "k": k,
            "testigos": testigos,
            "todos_validos": all(t["valido_a"] and t["valido_b"]
                                 for t in testigos),
            "mismo_publico": all(t["publicos_iguales"] for t in testigos),
            "k_int": testigos[0]["dof_a"],
            "dof": testigos[0]["dof_a"],
            "rango": testigos[0]["rango_a"],
        }
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def _casos_parte_c():
    p = P
    casos = []

    binario_fuga, simbolos_fuga, cota = ext3.modelo_fuga(p, (1 << 31) - 1)
    casos.append(_caso_pipeline(
        "fuga_sin_cota", binario_fuga, simbolos_fuga,
        {"main.x": [0, cota]}, "y = x + aux con aux libre"))

    binario_seg, simbolos_seg = ext4.circuito_producto(p)
    casos.append(_caso_pipeline(
        "seguro_exacto", binario_seg, simbolos_seg,
        {"main.u": [0, 1 << 31], "main.v": [0, 1 << 31]},
        "z = u v con u,v in [0,2^31]: amplitud 2^62 < p"))

    binario_fal, simbolos_fal = ext4.circuito_cuadrado(p, False)
    casos.append(_caso_pipeline(
        "falso_conservador", binario_fal, simbolos_fal,
        {"main.x": [0, N]}, "z = x^2 inyectivo con amplitud 2^64 > p"))

    binario_col, simbolos_col = ext4.circuito_producto(p)
    casos.append(_caso_pipeline(
        "colision_real", binario_col, simbolos_col,
        {"main.u": [0, N], "main.v": [0, N]},
        "z = u v con u,v in [0,2^32]: colision rango-2"))

    binario_den, simbolos_den = modelo_denso(p)
    casos.append(_caso_pipeline(
        "colision_densa", binario_den, simbolos_den, dominios_denso(COTA),
        "z = x1 y1 + x2 y2: cada producto < p pero la suma alcanza p"))

    binario_ret, simbolos_ret = modelo_cuadratica_shift(p, (1 << 32) + 1)
    casos.append(_caso_pipeline(
        "falso_reticular", binario_ret, simbolos_ret,
        dominios_cuadratica_shift(COTA),
        "z = x (x + 2^32 + 1) con x in [0,2^32-1]: amplitud > p pero "
        "inyectivo mod p"))
    return casos


def construir_recibo():
    parte_a = _caso_parte_a()
    parte_b = _caso_parte_b()
    parte_c = _casos_parte_c()
    conteo = {}
    for caso in parte_c:
        conteo[caso["veredicto"]] = conteo.get(caso["veredicto"], 0) + 1
    doc = {
        "esquema": "auditoria-fp/auditor-r1cs-ext6-v1",
        "hipotesis": "H_ZK_EXT_6",
        "ley_reticular": (
            "f(x+dx,y+dy)-f(x,y) = (M y).dx + (M^T x).dy + dx^T M dy; la "
            "parte lineal define Lambda_p de determinante p y la cuadratica "
            "es el filtro exacto"),
        "ley_pipeline": (
            "1 FUGA_SIN_COTA; 2 SEGURO_EXACTO (amplitud agregada < p); "
            "3 FALSO_POSITIVO_CONSERVADOR / COLISION_REAL_CERTIFICADA; "
            "4 FALSO_POSITIVO_RETICULAR / COLISION_BILINEAL_DENSA"),
        "cuerpos": [{"nombre": nombre, "p": str(p)} for nombre, p in CUERPOS],
        "parte_a": parte_a,
        "parte_b": parte_b,
        "parte_c": {"casos": parte_c, "conteo": conteo,
                    "seis_clases": set(conteo) == {
                        FUGA, SEGURO_EXACTO, FALSO_CONSERVADOR,
                        COLISION_REAL, FALSO_RETICULAR, COLISION_DENSA}},
    }
    doc["digest"] = sha256_canonico(
        {k: v for k, v in doc.items() if k != "digest"})
    return doc


def _verificar_parte_a(parte, fallos):
    if not parte.get("det_es_p"):
        fallos.append("parte_a: la base no tiene determinante p")
    if not parte.get("base_en_lambda"):
        fallos.append("parte_a: la base no vive en Lambda_p")
    if not parte.get("det_reducida_es_p"):
        fallos.append("parte_a: LLL cambio el determinante")
    if not parte.get("reducida_en_lambda"):
        fallos.append("parte_a: la base reducida no vive en Lambda_p")
    if not parte.get("es_colision"):
        fallos.append("parte_a: el testigo no es colision")
    if not parte.get("delta_es_menos_p"):
        fallos.append("parte_a: delta distinto de -p")
    if not parte.get("en_caja_diferencias"):
        fallos.append("parte_a: el vector sale de B-B")
    if parte.get("lineal_mod_p") != 0:
        fallos.append("parte_a: la parte lineal no es 0 mod p")
    if parte.get("cuadratico_mod_p") != 0:
        fallos.append("parte_a: el filtro cuadratico no es 0 mod p")


def _verificar_parte_b(parte, fallos):
    if parte.get("n_wires") != 136:
        fallos.append("parte_b: n_wires distinto de 136")
    if parte.get("n_constraints") != 135:
        fallos.append("parte_b: n_constraints distinto de 135")
    if parte.get("n_prv") != 134:
        fallos.append("parte_b: n_prv distinto de 134")
    if parte.get("rango") != 134:
        fallos.append("parte_b: rango distinto de 134")
    if parte.get("dof") != 0:
        fallos.append("parte_b: dof distinto de 0")
    if parte.get("k_int") != 0:
        fallos.append("parte_b: k_int distinto de 0")
    if not parte.get("todos_validos"):
        fallos.append("parte_b: hay testigos invalidos")
    if not parte.get("mismo_publico"):
        fallos.append("parte_b: el publico no coincide")
    if not (parte.get("amp_por_producto_bajo_p")
            and parte.get("amp_agregada_sobre_p")):
        fallos.append("parte_b: la acumulacion no cruza p")
    for testigo in parte.get("testigos", []):
        if not testigo["delta_es_kp"]:
            fallos.append("parte_b: suma distinta de k p")
        if testigo["publico_a"] != testigo["publico_b"]:
            fallos.append("parte_b: publicos distintos")
        if testigo["dof_a"] != 0 or testigo["dof_b"] != 0:
            fallos.append("parte_b: dof distinto de 0")


def _verificar_parte_c(parte, fallos):
    casos = parte.get("casos", [])
    if set(c["veredicto"] for c in casos) != {
            FUGA, SEGURO_EXACTO, FALSO_CONSERVADOR, COLISION_REAL,
            FALSO_RETICULAR, COLISION_DENSA}:
        fallos.append("parte_c: no cubre las seis clases")
    if not parte.get("seis_clases"):
        fallos.append("parte_c: el conteo no marca seis clases")
    esperado = {
        "fuga_sin_cota": (FUGA, 1),
        "seguro_exacto": (SEGURO_EXACTO, 2),
        "falso_conservador": (FALSO_CONSERVADOR, 3),
        "colision_real": (COLISION_REAL, 3),
        "colision_densa": (COLISION_DENSA, 4),
        "falso_reticular": (FALSO_RETICULAR, 4),
    }
    for caso in casos:
        if caso["nombre"] in esperado:
            veredicto, etapa = esperado[caso["nombre"]]
            if caso["veredicto"] != veredicto or caso["etapa"] != etapa:
                fallos.append("parte_c: %s mal clasificado" % caso["nombre"])
    for caso in casos:
        if caso["nombre"] == "colision_densa":
            detalle = caso["resumen"].get("detalle", {})
            if not detalle.get("es_kp") or not detalle.get("en_dominio"):
                fallos.append("parte_c: colision densa mal certificada")
        if caso["nombre"] == "falso_reticular":
            detalle = caso["resumen"].get("detalle", {})
            if detalle.get("clase") != FALSO_RETICULAR:
                fallos.append("parte_c: falso reticular mal clasificado")


def verificar_recibo(doc):
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/auditor-r1cs-ext6-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_EXT_6":
        fallos.append("hipotesis distinta")
    if doc.get("digest") != sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}):
        fallos.append("el digest no recomputa")
    try:
        _verificar_parte_a(doc.get("parte_a", {}), fallos)
        _verificar_parte_b(doc.get("parte_b", {}), fallos)
        _verificar_parte_c(doc.get("parte_c", {}), fallos)
    except (KeyError, TypeError, ValueError) as error:
        fallos.append("recibo mal formado: %s" % error)
    esperado = construir_recibo()
    if json_canonico(doc) != json_canonico(esperado):
        fallos.append("el recibo no coincide con la reconstruccion "
                      "determinista")
    return fallos


def _resumen(doc):
    lineas = ["reticulo bilineal y auditor de 4 etapas  H_ZK_EXT_6",
              "  digest %s" % doc["digest"]]
    a = doc["parte_a"]
    lineas.append("  A Lambda_p: det=%s (=p:%s) normas reducidas=%s "
                  "delta=%s (-p:%s) colision:%s"
                  % (a["det_base"], a["det_es_p"], a["normas_reducida"],
                     a["delta"], a["delta_es_menos_p"], a["es_colision"]))
    b = doc["parte_b"]
    lineas.append("  B densa: %d cables/%d restr rank=%d dof=%d k_int=%d "
                  "amp/producto<p:%s amp/suma>=p:%s testigos=%d"
                  % (b["n_wires"], b["n_constraints"], b["rango"], b["dof"],
                     b["k_int"], b["amp_por_producto_bajo_p"],
                     b["amp_agregada_sobre_p"], len(b["testigos"])))
    for caso in doc["parte_c"]["casos"]:
        lineas.append("  C %-18s -> %-30s etapa %d"
                      % (caso["nombre"], caso["veredicto"], caso["etapa"]))
    lineas.append("  seis clases: %s" % doc["parte_c"]["seis_clases"])
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="reticulo_bilineal_r1cs")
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
        print("RC 0: el recibo de H_ZK_EXT_6 recomputa")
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
