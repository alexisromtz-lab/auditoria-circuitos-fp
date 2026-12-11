"""H_ZK_EXT_8: el muro P1 es sqrt(p), no la dimension.

La propuesta de EXT8a (barrer ``dx=(1,u)`` y resolver el reticulo 2D) acierta la
reduccion: con ``dy = 0`` el termino cuadratico desaparece y

    f(dx, y) - f(0, y) = (dx^T M) y.

Pero la escala no es ``p^{1/(2d)}``.  El reticulo ``Lambda_2*(dx)`` tiene
determinante ``p`` y dimension ``d``; en ``d = 2`` su vector corto mide
``~sqrt(p)``, no ``p^{1/4}``.  Para la caja ``M = floor(p^{1/(2d)})`` la
familia completa tiene ``(M+1)^d = p^{1/2}`` elementos: el coste del barrido
unilateral exacto es ``Theta(sqrt(p))`` y **no depende de d**.  El muro real es
el tamano del campo, no la dimension del reticulo.

Semantica P1
------------
Igual que en EXT7: una colision es un par de enteros **distintos**
``v != v'`` de la imagen con ``v = v' (mod p)``.  El testigo unilateral es

    (x, y) = (dx, y)   frente a   (x', y') = (0, y),

con ``f(dx, y) = k p != 0 = f(0, y)``; ambas preimagenes estan en la caja.

Resultados exactos (pre-registrados)
------------------------------------
* M31 y BabyBear (``d = 2``): el barrido completo encuentra testigos P1 en
  segundos.  El septimo problema es decidible para estos campos.
* Goldilocks (``d = 2``): la rebanada ``dx = (1, u)`` no contiene ningun punto
  de la caja (minimo ``||b1|| = 15 262 807`` frente a ``sqrt(2) M = 92 681``).
  El barrido completo son ``2^32`` familias y queda fuera del presupuesto de
  la puerta; se publica la prediccion exacta ``(M+1)^4 / p``.
* BN254 y BLS12-381: ``sqrt(p) ~ 2^127`` familias; fuera de alcance y
  genuinamente duros.
* Caja 15 de Goldilocks (instancia de EXT7): la enumeracion exacta
  ``16^4`` prueba ``SIN_COLISION_EXACTA_EN_CAJA`` en 0.13 s.  La septima clase
  de EXT7 era un artefacto del presupuesto de busqueda, no un muro SVP.

Aritmetica exacta ``int``/``Fraction``; sin reloj, sin red, sin ``float``.
"""

import argparse
import copy
import json
import os
import sys
from fractions import Fraction
from itertools import product
from math import isqrt

if __package__ in (None, ""):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from auditoria_fp import reticulo_bilineal_r1cs as e6
    from auditoria_fp import umbral_bilineal_r1cs as e7
    from auditoria_fp.auditor_r1cs_externo import (CUERPOS, json_canonico,
                                                  sha256_canonico)
else:
    from . import reticulo_bilineal_r1cs as e6
    from . import umbral_bilineal_r1cs as e7
    from .auditor_r1cs_externo import CUERPOS, json_canonico, sha256_canonico

P = e7.P
P1 = e7.P1
INDETERMINADO = e7.INDETERMINADO_SVP
COLISION = e7.COLISION
SEGURO = e7.SEGURO
SIN_COLISION_EXACTA = "SIN_COLISION_EXACTA_EN_CAJA"

B_OBJETIVO = 256
LIMITE_FAMILIAS = 1 << 20

#: Semilla determinista del barrido ejecutado en M31 y BabyBear.
SEMILLAS = {
    "M31": 3,
    "BabyBear": 1061109567,
}
SEMILLA_POR_DEFECTO = 1061109567

#: w* documentados en RECIBO_PORTABILIDAD_FF_BATCH (B = 256).
W_ESTRELLA_REF = {
    "M31": 12,
    "BabyBear": 12,
    "Goldilocks": 29,
    "BN254": 86,
    "BLS12-381": 86,
}


# ---------------------------------------------------------------------------
# Raices exactas y matrices deterministas.
# ---------------------------------------------------------------------------

def raiz_entera(n, k):
    """``floor(n^{1/k})`` exacto, sin float."""
    if n < 0 or k < 1:
        raise ValueError("n >= 0 y k >= 1")
    if n < 2:
        return n
    bajo = 1
    alto = 1 << ((n.bit_length() + k - 1) // k)
    while bajo < alto:
        medio = (bajo + alto + 1) // 2
        if medio ** k <= n:
            bajo = medio
        else:
            alto = medio - 1
    return bajo


def caja_gaussiana(p, d):
    """``floor(p^{1/(2d)})``: umbral donde el canal lineal es denso."""
    return raiz_entera(p, 2 * d)


def matriz_generica(d, p, semilla=SEMILLA_POR_DEFECTO):
    """Matriz ``d x d`` determinista con entradas en ``[2, p)``."""
    estado = semilla & ((1 << 64) - 1)
    valores = []
    for _ in range(d * d):
        estado = (estado * 6364136223846793005 +
                  1442695040888963407) & ((1 << 64) - 1)
        valor = estado % p
        valores.append(valor if valor >= 2 else 2)
    return [[valores[i * d + j] for j in range(d)] for i in range(d)]


def norma_cuadrada(vector):
    return sum(v * v for v in vector)


def evaluar_forma(matriz, x, y):
    return sum(x[i] * matriz[i][j] * y[j]
               for i in range(len(matriz)) for j in range(len(matriz[i])))


# ---------------------------------------------------------------------------
# Gauss 2D exacto (Lagrange-Gauss) y busqueda unilateral.
# ---------------------------------------------------------------------------

def gauss_2d(base):
    """Reduccion de Lagrange-Gauss exacta: ``base[0]`` es el vector corto."""
    b1 = [int(v) for v in base[0]]
    b2 = [int(v) for v in base[1]]
    while True:
        if norma_cuadrada(b2) < norma_cuadrada(b1):
            b1, b2 = b2, b1
        denominador = norma_cuadrada(b1)
        if denominador == 0:
            raise ValueError("base degenerada")
        mu = int(round(Fraction(b1[0] * b2[0] + b1[1] * b2[1],
                                denominador)))
        if mu == 0:
            return [b1, b2]
        b2 = [b2[i] - mu * b1[i] for i in range(2)]


def _k_max_en_caja(vector, caja):
    """Mayor ``k >= 0`` con ``k*|v_i| <= caja`` en todas las coordenadas."""
    limites = [caja // abs(v) for v in vector if v]
    return min(limites) if limites else 0


def _punto_en_caja(reducida, coefs_int, caja, p):
    """Primer punto no nulo de la reducida dentro de ``[0, caja]^2``.

    Devuelve ``{"y", "delta", "p1"}`` o ``None``.  Para ``d = 2`` y
    ``2*caja^2 < p`` un punto de la caja solo puede ser multiplo de ``b1``
    (el segundo vector de la base reducida es demasiado largo).
    """
    primero = None
    for vector in reducida:
        k_max = _k_max_en_caja(vector, caja)
        for k in range(1, k_max + 1):
            for signo in (1, -1):
                y = [signo * k * vector[0], signo * k * vector[1]]
                if not (0 <= y[0] <= caja and 0 <= y[1] <= caja):
                    continue
                delta = y[0] * coefs_int[0] + y[1] * coefs_int[1]
                punto = {"y": y, "delta": delta,
                         "p1": delta % p == 0 and delta != 0}
                if punto["p1"]:
                    return punto
                if primero is None:
                    primero = punto
    return primero


def testigo_unilateral(matriz, caja, p):
    """Barre ``dx in [0,caja]^2`` y busca ``(dx^T M) y = k p != 0``."""
    if len(matriz) != 2:
        raise ValueError("este barrido exacto es para d = 2")
    familias = 0
    for a in range(caja + 1):
        for b in range(caja + 1):
            if a == 0 and b == 0:
                continue
            familias += 1
            coefs_int = [a * matriz[0][0] + b * matriz[1][0],
                         a * matriz[0][1] + b * matriz[1][1]]
            coefs = [coefs_int[0] % p, coefs_int[1] % p]
            if coefs == [0, 0]:
                continue
            reducida = gauss_2d(e6.base_lambda(coefs, p))
            if abs(reducida[0][0] * reducida[1][1] -
                   reducida[0][1] * reducida[1][0]) != p:
                raise ValueError("determinante distinto de p")
            punto = _punto_en_caja(reducida, coefs_int, caja, p)
            if punto is None or not punto["p1"]:
                continue
            x = [a, b]
            f1 = evaluar_forma(matriz, x, punto["y"])
            if f1 != punto["delta"]:
                raise ValueError("la forma no coincide con el canal lineal")
            return {
                "colision": True,
                "x": x,
                "x_prima": [0, 0],
                "y": punto["y"],
                "f_x_y": f1,
                "f_x_prima_y": 0,
                "delta": f1,
                "k_delta": f1 // p,
                "familias": familias,
            }
    return {"colision": False, "familias": familias}


def rebanada_eje(matriz, caja, p):
    """Barrido ``dx = (1, u)``: minimo de ``||b1||`` y puntos en la caja."""
    minimo = None
    u_minimo = None
    familias = 0
    degeneradas = 0
    con_punto = 0
    con_testigo = 0
    for u in range(1, caja + 1):
        familias += 1
        coefs_int = [matriz[0][0] + u * matriz[1][0],
                     matriz[0][1] + u * matriz[1][1]]
        coefs = [coefs_int[0] % p, coefs_int[1] % p]
        if coefs == [0, 0]:
            degeneradas += 1
            continue
        reducida = gauss_2d(e6.base_lambda(coefs, p))
        norma = isqrt(norma_cuadrada(reducida[0]))
        if minimo is None or norma < minimo:
            minimo = norma
            u_minimo = u
        punto = _punto_en_caja(reducida, coefs_int, caja, p)
        if punto is not None:
            con_punto += 1
            if punto["p1"]:
                con_testigo += 1
    return {
        "caja": caja,
        "familias": familias,
        "degeneradas": degeneradas,
        "min_norma": minimo,
        "u_minimo": u_minimo,
        "cota_caja": isqrt(2 * caja * caja),
        "familias_con_punto": con_punto,
        "familias_con_testigo": con_testigo,
        "esperados": Fraction(caja * (caja + 1) * (caja + 1), p),
    }


# ---------------------------------------------------------------------------
# w* de PORT: piso de representacion del minimo numero de limbs.
# ---------------------------------------------------------------------------

def e_ff(m, w):
    limite = (1 << w) - 1
    return 2 * m * limite * limite + limite


def w_ff_(p, B):
    """Mayor ``w`` con ``E_ff(ceil(B/w), w) < p``."""
    mejor = None
    for w in range(1, B + 1):
        m = -(-B // w)
        if e_ff(m, w) < p:
            mejor = w
    return mejor


def w_estrella(p, B=B_OBJETIVO):
    """``ceil(B / m_ff)`` con ``m_ff = ceil(B / w_ff)``."""
    w = w_ff_(p, B)
    if w is None:
        return None
    m = -(-B // w)
    return {"w_ff": w, "m_ff": m, "w_estrella": -(-B // m),
            "e_ff_w": e_ff(m, -(-B // m))}


# ---------------------------------------------------------------------------
# Caja 15 exacta (instancia de la septima clase de EXT7).
# ---------------------------------------------------------------------------

def caja_quince(matriz, caja=15, p=P):
    """Enumeracion exacta de ``[0,caja]^4``: colisiones P1 reales."""
    grupos = {}
    pares = set()
    entradas = 0
    for x1, x2, y1, y2 in product(range(caja + 1), repeat=4):
        valor = (x1 * matriz[0][0] * y1 + x1 * matriz[0][1] * y2 +
                 x2 * matriz[1][0] * y1 + x2 * matriz[1][1] * y2)
        residuo = valor % p
        grupos.setdefault(residuo, set()).add(valor)
        pares.add((residuo, valor))
        entradas += 1
    colisiones = sum(1 for valores in grupos.values() if len(valores) > 1)
    duplicados = entradas - len(pares)
    return {
        "caja": caja,
        "matriz": matriz,
        "entradas": entradas,
        "residuos": len(grupos),
        "duplicados_enteros": duplicados,
        "colisiones_p1": colisiones,
        "veredicto": SIN_COLISION_EXACTA if colisiones == 0
                     else COLISION,
    }


# ---------------------------------------------------------------------------
# Serializacion exacta de racionales y probabilidades.
# ---------------------------------------------------------------------------

def _racional_texto(valor):
    return "%d/%d" % (valor.numerator, valor.denominator)


def _decimal(valor, digitos=6):
    """Redondeo half-up exacto de un ``Fraction`` a texto decimal."""
    signo = "-" if valor < 0 else ""
    valor = abs(valor)
    escala = 10 ** digitos
    entero = (2 * valor.numerator * escala + valor.denominator) // \
        (2 * valor.denominator)
    return "%s%d.%0*d" % (signo, entero // escala, digitos, entero % escala)


def _exp_neg(x, terminos=30):
    total = Fraction(0)
    termino = Fraction(1)
    for k in range(terminos):
        if k:
            termino = termino * (-x) / k
        total += termino
    return total


def p_al_menos_uno(esperados, terminos=30):
    """``1 - exp(-esperados)`` aproximado por serie exacta de Fracciones."""
    return 1 - _exp_neg(esperados, terminos)


# ---------------------------------------------------------------------------
# Recibo.
# ---------------------------------------------------------------------------

def _fila_cuerpo(nombre, p):
    semilla = SEMILLAS.get(nombre, SEMILLA_POR_DEFECTO)
    d = 2
    caja = caja_gaussiana(p, d)
    matriz = matriz_generica(d, p, semilla)
    total = (caja + 1) ** d - 1
    esperados = Fraction((caja + 1) ** (2 * d), p)
    fila = {
        "cuerpo": nombre,
        "p": str(p),
        "bits_p": p.bit_length(),
        "d": d,
        "caja": caja,
        "semilla": semilla,
        "matriz": matriz,
        "familias_totales": total,
        "familias_barridas": 0,
        "esperados": _racional_texto(esperados),
        "esperados_decimal": _decimal(esperados),
        "p_al_menos_uno": _decimal(p_al_menos_uno(esperados)),
        "veredicto": INDETERMINADO,
        "barrido": "pre_registrado_no_ejecutado",
        "testigo": None,
    }
    if total > LIMITE_FAMILIAS:
        fila["motivo"] = ("barrido completo fuera de presupuesto: %d "
                          "familias > %d" % (total, LIMITE_FAMILIAS))
        return fila
    resultado = testigo_unilateral(matriz, caja, p)
    fila["familias_barridas"] = resultado["familias"]
    if resultado["colision"]:
        fila["veredicto"] = COLISION
        fila["barrido"] = "hasta_testigo"
        fila["testigo"] = {
            "x": resultado["x"],
            "x_prima": resultado["x_prima"],
            "y": resultado["y"],
            "f_x_y": resultado["f_x_y"],
            "f_x_prima_y": resultado["f_x_prima_y"],
            "delta": resultado["delta"],
            "k_delta": resultado["k_delta"],
        }
    else:
        fila["barrido"] = "completo_sin_testigo"
    return fila


def _parte_a():
    return {
        "descripcion": "barrido unilateral exacto (dx^T M) y = k p en la "
                       "caja p^{1/(2d)}; testigo (dx, y) frente a (0, y)",
        "ley": "coste ~ (caja+1)^d = p^{1/2} familias, independiente de d; "
               "el muro es sqrt(p), no la dimension",
        "filas": [_fila_cuerpo(nombre, p) for nombre, p in CUERPOS],
    }


def _parte_b():
    filas = []
    for nombre, p in CUERPOS:
        datos = w_estrella(p, B_OBJETIVO)
        referencia = W_ESTRELLA_REF.get(nombre)
        filas.append({
            "cuerpo": nombre,
            "p": str(p),
            "B": B_OBJETIVO,
            "w_ff": datos["w_ff"],
            "m_ff": datos["m_ff"],
            "w_estrella": datos["w_estrella"],
            "formula": "ceil(B/m_ff)",
            "referencia": referencia,
            "coincide": datos["w_estrella"] == referencia,
            "e_ff_bajo_p": datos["e_ff_w"] < p,
        })
    return {
        "descripcion": "w* = ceil(B/m_ff) con m_ff = ceil(B/w_ff); el minimo "
                       "exacto del coste esta en el piso de representacion "
                       "del minimo numero de limbs",
        "filas": filas,
    }


def _parte_c():
    matriz = e7.matriz_generica(2, semilla=7)
    return caja_quince(matriz, caja=15, p=P)


def _parte_d():
    matriz = matriz_generica(2, P, SEMILLA_POR_DEFECTO)
    rebanada = rebanada_eje(matriz, caja_gaussiana(P, 2), P)
    rebanada["cuerpo"] = "Goldilocks"
    rebanada["p"] = str(P)
    rebanada["matriz"] = matriz
    rebanada["margen"] = _racional_texto(
        Fraction(rebanada["min_norma"], rebanada["cota_caja"]))
    rebanada["margen_decimal"] = _decimal(
        Fraction(rebanada["min_norma"], rebanada["cota_caja"]), 2)
    esperados = rebanada["esperados"]
    rebanada["esperados"] = _racional_texto(esperados)
    rebanada["esperados_decimal"] = _decimal(esperados)
    return rebanada


_RECIBO = None


def construir_recibo():
    global _RECIBO
    if _RECIBO is None:
        doc = {
            "esquema": "auditoria-fp/auditor-r1cs-ext8-v1",
            "hipotesis": "H_ZK_EXT_8",
            "semantica": P1,
            "ley": "el barrido unilateral exacto cuesta ~sqrt(p) familias; "
                   "M31/BabyBear resuelven d=2 en segundos, Goldilocks en "
                   "2^32 familias, BN254/BLS en 2^127",
            "cuerpos": [{"nombre": nombre, "p": str(p)}
                        for nombre, p in CUERPOS],
            "parte_a": _parte_a(),
            "parte_b": _parte_b(),
            "parte_c": _parte_c(),
            "parte_d": _parte_d(),
            "septima_clase": INDETERMINADO,
            "octava_clase": SIN_COLISION_EXACTA,
            "clases": [
                e6.FUGA, SEGURO, e6.FALSO_CONSERVADOR, e6.COLISION_REAL,
                e6.FALSO_RETICULAR, COLISION, INDETERMINADO,
                SIN_COLISION_EXACTA],
        }
        doc["digest"] = sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"})
        _RECIBO = doc
    return copy.deepcopy(_RECIBO)


def _verificar_testigo(fila, fallos):
    testigo = fila.get("testigo") or {}
    p = int(fila["p"])
    caja = fila["caja"]
    matriz = fila["matriz"]
    try:
        x = testigo["x"]
        x_prima = testigo["x_prima"]
        y = testigo["y"]
        f1 = evaluar_forma(matriz, x, y)
        f0 = evaluar_forma(matriz, x_prima, y)
        if f1 != testigo["f_x_y"] or f0 != 0:
            fallos.append("parte_a: la forma del testigo no recomputa")
        if f1 % p != 0 or f1 == 0:
            fallos.append("parte_a: el testigo no es una colision P1")
        if testigo["delta"] != f1 or testigo["k_delta"] != f1 // p:
            fallos.append("parte_a: delta/k del testigo inconsistente")
        if not all(0 <= v <= caja for v in x + y + x_prima):
            fallos.append("parte_a: el testigo sale de la caja")
        if x == x_prima:
            fallos.append("parte_a: preimagenes no distintas")
    except (KeyError, TypeError, ValueError) as error:
        fallos.append("parte_a: testigo mal formado: %s" % error)


def _verificar_parte_a(parte, fallos):
    filas = parte.get("filas", [])
    if [f.get("cuerpo") for f in filas] != [n for n, _ in CUERPOS]:
        fallos.append("parte_a: faltan cuerpos")
    for fila in filas:
        p = int(fila.get("p", 0))
        if fila.get("caja") != caja_gaussiana(p, 2):
            fallos.append("parte_a: caja inconsistente en %s" % fila.get("cuerpo"))
        esperados = Fraction((fila.get("caja", 0) + 1) ** 4, p)
        if fila.get("esperados") != _racional_texto(esperados):
            fallos.append("parte_a: esperados inconsistentes en %s"
                          % fila.get("cuerpo"))
        if fila.get("barrido") == "pre_registrado_no_ejecutado":
            if fila.get("testigo") is not None:
                fallos.append("parte_a: barrido no ejecutado con testigo")
            if fila.get("familias_totales", 0) <= LIMITE_FAMILIAS:
                fallos.append("parte_a: barrido omitido sin motivo")
        elif fila.get("barrido") == "hasta_testigo":
            if fila.get("veredicto") != COLISION:
                fallos.append("parte_a: testigo sin veredicto de colision")
            _verificar_testigo(fila, fallos)
        elif fila.get("barrido") == "completo_sin_testigo":
            if fila.get("veredicto") != INDETERMINADO:
                fallos.append("parte_a: barrido completo con veredicto invalido")
        else:
            fallos.append("parte_a: estado de barrido invalido")


def _verificar_parte_b(parte, fallos):
    filas = parte.get("filas", [])
    if len(filas) != len(CUERPOS):
        fallos.append("parte_b: faltan filas")
    for fila in filas:
        p = int(fila.get("p", 0))
        datos = w_estrella(p, fila.get("B", B_OBJETIVO))
        if datos["w_ff"] != fila.get("w_ff"):
            fallos.append("parte_b: w_ff inconsistente")
        if datos["m_ff"] != fila.get("m_ff"):
            fallos.append("parte_b: m_ff inconsistente")
        if datos["w_estrella"] != fila.get("w_estrella"):
            fallos.append("parte_b: w* inconsistente")
        if fila.get("w_estrella") != -(-fila.get("B", 0) // fila.get("m_ff", 1)):
            fallos.append("parte_b: la formula w* = ceil(B/m_ff) falla")
        if not fila.get("coincide"):
            fallos.append("parte_b: w* no coincide con PORT")
        if not fila.get("e_ff_bajo_p"):
            fallos.append("parte_b: E_ff(w*) no queda bajo p")


def _verificar_parte_c(parte, fallos):
    if parte.get("colisiones_p1") != 0:
        fallos.append("parte_c: la caja 15 no es exactamente segura")
    if parte.get("veredicto") != SIN_COLISION_EXACTA:
        fallos.append("parte_c: veredicto distinto de SIN_COLISION_EXACTA")
    if parte.get("entradas") != 16 ** 4:
        fallos.append("parte_c: numero de entradas inconsistente")
    if parte.get("duplicados_enteros") != 7490:
        fallos.append("parte_c: duplicados enteros inesperados")


def _verificar_parte_d(parte, fallos):
    if parte.get("familias") != parte.get("caja"):
        fallos.append("parte_d: familias de la rebanada inconsistentes")
    if parte.get("familias_con_punto") != 0:
        fallos.append("parte_d: la rebanada tiene puntos en la caja")
    if parte.get("familias_con_testigo") != 0:
        fallos.append("parte_d: la rebanada tiene testigos")
    if parte.get("min_norma", 0) <= parte.get("cota_caja", 0):
        fallos.append("parte_d: el minimo no supera la cota de caja")
    if parte.get("min_norma") != 15262807:
        fallos.append("parte_d: minimo de la rebanada inesperado")
    esperados = Fraction(parte.get("caja", 0) *
                         (parte.get("caja", 0) + 1) ** 2, P)
    if parte.get("esperados") != _racional_texto(esperados):
        fallos.append("parte_d: esperados de la rebanada inconsistentes")


def verificar_recibo(doc):
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/auditor-r1cs-ext8-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_EXT_8":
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
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        fallos.append("recibo mal formado: %s" % error)
    if json_canonico(doc) != json_canonico(construir_recibo()):
        fallos.append("el recibo no coincide con la reconstruccion determinista")
    return fallos


def _resumen(doc):
    lineas = ["barrido unilateral y ley sqrt(p)  H_ZK_EXT_8",
              "  digest %s" % doc["digest"]]
    for fila in doc["parte_a"]["filas"]:
        lineas.append("  A %-11s p=%d bits caja=%d familias=%d barrido=%s "
                      "veredicto=%s"
                      % (fila["cuerpo"], fila["bits_p"], fila["caja"],
                         fila["familias_totales"], fila["barrido"],
                         fila["veredicto"]))
        if fila.get("testigo"):
            t = fila["testigo"]
            lineas.append("      testigo x=%s y=%s delta=%d (k=%d)"
                          % (t["x"], t["y"], t["delta"], t["k_delta"]))
    for fila in doc["parte_b"]["filas"]:
        lineas.append("  B %-11s w_ff=%d m_ff=%d w*=%d formula=%s coincide=%s"
                      % (fila["cuerpo"], fila["w_ff"], fila["m_ff"],
                         fila["w_estrella"], fila["w_estrella"] ==
                         -(-fila["B"] // fila["m_ff"]), fila["coincide"]))
    c = doc["parte_c"]
    lineas.append("  C caja=%d entradas=%d residuos=%d P1=%d veredicto=%s"
                  % (c["caja"], c["entradas"], c["residuos"],
                     c["colisiones_p1"], c["veredicto"]))
    d = doc["parte_d"]
    lineas.append("  D rebanada (1,u) caja=%d min_norma=%d cota=%d margen=%s "
                  "puntos=%d testigos=%d"
                  % (d["caja"], d["min_norma"], d["cota_caja"],
                     d["margen_decimal"], d["familias_con_punto"],
                     d["familias_con_testigo"]))
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="barrido_unilateral_r1cs")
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
        print("RC 0: el recibo de H_ZK_EXT_8 recomputa")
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
