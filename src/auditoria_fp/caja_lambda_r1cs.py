"""H_ZK_EXT_9: caja ``lambda p)^{1/3}`` y certificado de intervalo.

Parte 9a: caja determinista y colision estrictamente positiva
-------------------------------------------------------------
En EXT8 la caja era ``M = floor(p^{1/(2d)}) = p^{1/4}`` (``d = 2``).  El
barrido de la rebanada ``dx = (1, u)`` recorre ``M`` familias y cada familia
aporta, en promedio, ``M^2 / p`` puntos del reticulo dentro de ``[0, M]^2``;
el numero esperado de testigos es ``M^3 / p``.  Con ``M = p^{1/3}`` ese valor
es 1 y ``P(0) = e^{-1} ~ 37 %``: demasiado alto para Goldilocks.

Se sustituye

    M = ceil((lambda p)^{1/3}),   lambda = 10,

de modo que ``M^3 / p ~ lambda`` y ``P(0) ~ e^{-lambda} ~ 4.5e-5``.  La
deteccion deja de depender de la suerte: el primer testigo de Goldilocks
aparece en ``u = 1 203 520``, el 21 % del recorrido.

La enumeracion de la caja es **2D completa**: no se acepta solo el multiplo
corto ``b1``.  Se enumeran exactamente los puntos
``{k1 b1 + k2 b2} cap [0, M]^2`` invirtiendo la base ``2 x 2`` sobre las
cuatro esquinas de la caja, con aritmetica entera.  En Goldilocks el segundo
minimo es ``> 10^5 M`` y casi todos los testigos son multiplos de ``b1``, pero
en M31 y BabyBear intervienen combinaciones ``k1 b1 + k2 b2``.

El testigo unilateral ``(x, y)`` frente a ``(0, y)`` se levanta a una
colision entre entradas **estrictamente positivas**: con
``x2 in [1, M - max x]^2`` y ``x1 = x2 + x``, ``y1 = y2 = y``,

    f(x1, y1) - f(x2, y2) = (x1 - x2)^T M y = x^T M y = k p != 0,

y ``f(x1, y1) = f(x2, y2) (mod p)``.  Se usa ``x2 = (1, 1)``.

Parte 9b: certificado de intervalo sobre ``[1, B]``
---------------------------------------------------
Tres predicados exactos, evaluados para ``B = 256``:

1. Admisibilidad sin huecos:
   ``{w in [1, B] : E_ff(ceil(B/w), w) < p} = [1, w_ff]``.
2. Minimizador global de coste:
   ``w* = argmin_{w in [1, w_ff]} coste(ceil(B/w), w) = ceil(B / m_ff)``.
3. Particion optimo -> seguro: ``[1, w* - 1]`` admisible suboptimo y
   ``[w*, w_ff]`` ventana de ``m_ff`` minimo.

Aritmetica exacta ``int``/``Fraction``; sin reloj, sin red, sin ``float``.
"""

import argparse
import copy
import json
import os
import sys
from fractions import Fraction

if __package__ in (None, ""):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from auditoria_fp import barrido_unilateral_r1cs as e8
    from auditoria_fp import reticulo_bilineal_r1cs as e6
    from auditoria_fp import umbral_bilineal_r1cs as e7
    from auditoria_fp.auditor_r1cs_externo import (CUERPOS, json_canonico,
                                                  sha256_canonico)
else:
    from . import barrido_unilateral_r1cs as e8
    from . import reticulo_bilineal_r1cs as e6
    from . import umbral_bilineal_r1cs as e7
    from .auditor_r1cs_externo import CUERPOS, json_canonico, sha256_canonico

P = e7.P
P1 = e7.P1
COLISION = e7.COLISION
INDETERMINADO = e7.INDETERMINADO_SVP
SIN_COLISION_EXACTA = e8.SIN_COLISION_EXACTA

B_OBJETIVO = 256
LAMBDA = 10

#: Presupuesto de familias del detector constructivo con parada temprana.
PRESUPUESTO_FAMILIAS = 1 << 21

#: Caja maxima que se barre; por encima se publica la prediccion sin ejecutar.
CAJA_MAX_EJECUTABLE = 1 << 23

#: Semilla determinista por cuerpo.
SEMILLAS = e8.SEMILLAS
SEMILLA_POR_DEFECTO = e8.SEMILLA_POR_DEFECTO

#: Testigos de EXT8 (caja p^{1/4}) que se levantan dentro de la caja lambda.
LEGADO_EXT8 = {
    "M31": {"x": [79, 197], "y": [100, 71], "delta": 73175505271525,
            "k_delta": 34075},
    "BabyBear": {"x": [153, 145], "y": [183, 197], "delta": 146924120382738,
                 "k_delta": 72978},
}

#: w* documentados en RECIBO_PORTABILIDAD_FF_BATCH (B = 256).
W_ESTRELLA_REF = {
    "M31": 12,
    "BabyBear": 12,
    "Goldilocks": 29,
    "BN254": 86,
    "BLS12-381": 86,
}


# ---------------------------------------------------------------------------
# Caja lambda y raices exactas.
# ---------------------------------------------------------------------------

def raiz_entera(n, k):
    """``floor(n^{1/k})`` exacto, sin float."""
    return e8.raiz_entera(n, k)


def caja_lambda(p, lam=LAMBDA):
    """``ceil((lam p)^{1/3})`` exacto."""
    if p < 1 or lam < 1:
        raise ValueError("p >= 1 y lambda >= 1")
    n = lam * p
    floor = raiz_entera(n, 3)
    return floor if floor ** 3 == n else floor + 1


def esperados_barrido(caja, p):
    """Numero esperado de puntos de reticulo en el barrido ``u <= caja``."""
    return Fraction(caja ** 3, p)


# ---------------------------------------------------------------------------
# Retículo 2D: base especializada, Gauss entero y caja exacta.
# ---------------------------------------------------------------------------

def base_lambda_2d(c0, c1, p):
    """Base de ``{z : c0 z0 + c1 z1 = 0 mod p}`` de determinante ``p``."""
    c0 %= p
    c1 %= p
    if c0:
        inverso = pow(c0, -1, p)
        return [[(-c1 * inverso) % p, 1], [p, 0]]
    if c1:
        inverso = pow(c1, -1, p)
        return [[1, (-c0 * inverso) % p], [0, p]]
    raise ValueError("coeficientes nulos")


def gauss_2d_entero(base):
    """Lagrange-Gauss exacto con redondeo entero half-even, cero ``float``."""
    x1, y1 = int(base[0][0]), int(base[0][1])
    x2, y2 = int(base[1][0]), int(base[1][1])
    n1 = x1 * x1 + y1 * y1
    n2 = x2 * x2 + y2 * y2
    if n1 == 0:
        raise ValueError("base degenerada")
    while True:
        if n2 < n1:
            x1, x2 = x2, x1
            y1, y2 = y2, y1
            n1, n2 = n2, n1
        punto = x1 * x2 + y1 * y2
        cociente, resto = divmod(punto, n1)
        doble = 2 * resto
        if doble < n1:
            mu = cociente
        elif doble > n1:
            mu = cociente + 1
        else:
            mu = cociente if cociente % 2 == 0 else cociente + 1
        if mu == 0:
            return [[x1, y1], [x2, y2]]
        x2 -= mu * x1
        y2 -= mu * y1
        n2 = x2 * x2 + y2 * y2


def _rangos_caja(base, caja):
    """Rangos enteros exactos de ``(k1, k2)`` con la caja dentro de la base."""
    x1, y1 = base[0]
    x2, y2 = base[1]
    determinante = x1 * y2 - x2 * y1
    if determinante == 0:
        raise ValueError("base degenerada")
    if determinante < 0:
        x2, y2 = -x2, -y2
        determinante = -determinante
    limites = None
    for esquina_x in (0, caja):
        for esquina_y in (0, caja):
            numerador_1 = esquina_x * y2 - esquina_y * x2
            numerador_2 = x1 * esquina_y - y1 * esquina_x
            actual = (
                numerador_1 // determinante,
                -((-numerador_1) // determinante),
                numerador_2 // determinante,
                -((-numerador_2) // determinante),
            )
            if limites is None:
                limites = list(actual)
            else:
                limites[0] = min(limites[0], actual[0])
                limites[1] = max(limites[1], actual[1])
                limites[2] = min(limites[2], actual[2])
                limites[3] = max(limites[3], actual[3])
    return limites[0], limites[1], limites[2], limites[3], [x1, y1], [x2, y2]


def puntos_en_caja(base, caja):
    """Todos los puntos del reticulo en ``[0, caja]^2`` salvo el origen.

    Enumeracion 2D completa: no se restringe a multiplos de ``b1``.
    """
    bajo_1, alto_1, bajo_2, alto_2, b1, b2 = _rangos_caja(base, caja)
    puntos = []
    for k1 in range(bajo_1, alto_1 + 1):
        for k2 in range(bajo_2, alto_2 + 1):
            if k1 == 0 and k2 == 0:
                continue
            y0 = k1 * b1[0] + k2 * b2[0]
            y1 = k1 * b1[1] + k2 * b2[1]
            if 0 <= y0 <= caja and 0 <= y1 <= caja:
                puntos.append([y0, y1])
    return puntos


def testigo_slice(matriz, p, caja, u):
    """Primer testigo ``(dx^T M) y = k p != 0`` con ``dx = (1, u)``."""
    coefs = [matriz[0][0] + u * matriz[1][0],
             matriz[0][1] + u * matriz[1][1]]
    c0 = coefs[0] % p
    c1 = coefs[1] % p
    if c0 == 0 and c1 == 0:
        for y in ([1, 0], [0, 1]):
            delta = coefs[0] * y[0] + coefs[1] * y[1]
            if delta != 0 and delta % p == 0:
                return {"u": u, "y": y, "delta": delta, "k": delta // p}
        return None
    reducida = gauss_2d_entero(base_lambda_2d(c0, c1, p))
    if e8.norma_cuadrada(reducida[0]) > 2 * caja * caja:
        return None
    for y in puntos_en_caja(reducida, caja):
        delta = coefs[0] * y[0] + coefs[1] * y[1]
        if delta % p == 0 and delta != 0:
            return {"u": u, "y": y, "delta": delta, "k": delta // p}
    return None


def barrido_slice(matriz, p, caja, detener_en_primer_testigo=True,
                  limite_familias=PRESUPUESTO_FAMILIAS):
    """Barre ``u in [1, caja]``; parada temprana opcional."""
    testigos = []
    familias = 0
    completo = False
    for u in range(1, caja + 1):
        if familias >= limite_familias:
            break
        familias += 1
        testigo = testigo_slice(matriz, p, caja, u)
        if testigo is not None:
            testigos.append(testigo)
            if detener_en_primer_testigo:
                break
    else:
        completo = True
    if testigos:
        estado = "testigo"
    elif completo:
        estado = "completo_sin_testigo"
    else:
        estado = "limite_alcanzado"
    return {
        "estado": estado,
        "completo": completo,
        "familias_barridas": familias,
        "testigos": testigos,
    }


def levantar_testigo(matriz, p, x, y, desplazamiento=(1, 1)):
    """Colision entre preimagenes estrictamente positivas ``x1 != x2``."""
    x2 = [int(desplazamiento[0]), int(desplazamiento[1])]
    x1 = [x2[i] + int(x[i]) for i in range(2)]
    y1 = [int(y[0]), int(y[1])]
    y2 = [int(y[0]), int(y[1])]
    f1 = e8.evaluar_forma(matriz, x1, y1)
    f2 = e8.evaluar_forma(matriz, x2, y2)
    delta = f1 - f2
    return {
        "x_1": x1,
        "x_2": x2,
        "y_1": y1,
        "y_2": y2,
        "f_1": f1,
        "f_2": f2,
        "delta": delta,
        "k_delta": delta // p if delta % p == 0 else None,
        "coordenadas_positivas": all(v > 0 for v in x1 + x2 + y1 + y2),
        "preimagenes_distintas": x1 != x2,
        "productos_no_nulos": f1 != 0 and f2 != 0,
        "delta_multiplo": delta % p == 0,
        "delta_no_nulo": delta != 0,
    }


# ---------------------------------------------------------------------------
# Certificado de intervalo de anchura de limb.
# ---------------------------------------------------------------------------

def _cotas_acarreo(p, m, w):
    """Cotas enteras del acarreo, validas tambien para ``w = 1``."""
    limpio = (1 << w) - 1
    d_max = m * limpio * limpio
    d_min = -(m * limpio * limpio + limpio)
    base = 1 << w
    pasos = 2 * m - 1
    k_max = 0
    for _ in range(pasos):
        k_max = -((-(d_max + k_max)) // base)
    k_min = 0
    for _ in range(pasos):
        k_min = (d_min + k_min) // base
    return {
        "K_min": k_min,
        "K_max": k_max,
        "rango": k_max - k_min,
        "bits_acarreo": (k_max - k_min).bit_length(),
    }


def coste_r1cs(p, B, w):
    """Restricciones exactas del compilador para ``t = 1`` (misma ley que PORT)."""
    m = -(-B // w)
    n = 2 * m - 1
    cotas = _cotas_acarreo(p, m, w)
    booleanas_limbs = 4 * m * w
    recomp_limbs = 4 * m
    booleanas_carreo = n * cotas["bits_acarreo"]
    recomp_carreo = n
    productos = m * m
    identidades = n
    borde = 1
    total = (booleanas_limbs + recomp_limbs + booleanas_carreo
             + recomp_carreo + productos + identidades + borde)
    return {
        "m": m,
        "n": n,
        "bits_acarreo": cotas["bits_acarreo"],
        "total": total,
    }


def admisibles(p, B):
    """``w in [1, B]`` con ``E_ff(ceil(B/w), w) < p``."""
    return [w for w in range(1, B + 1)
            if e8.e_ff(-(-B // w), w) < p]


def certificado_intervalo(p, B=B_OBJETIVO):
    """Tres predicados exactos sobre ``[1, B]``."""
    conjunto = admisibles(p, B)
    if not conjunto:
        return None
    w_ff = conjunto[-1]
    m_ff = -(-B // w_ff)
    w_estrella = -(-B // m_ff)

    esperado = list(range(1, w_ff + 1))
    admisibles_fuera = [w for w in conjunto if w > w_ff]
    no_admisibles_dentro = [w for w in esperado if w not in conjunto]
    sin_huecos = conjunto == esperado

    costes = []
    for w in esperado:
        costes.append([w, coste_r1cs(p, B, w)["total"]])
    coste_optimo = min(total for _, total in costes)
    minimizadores = [w for w, total in costes if total == coste_optimo]
    w_canonico = min(minimizadores)
    no_mejora_w_menor = all(total > coste_optimo
                            for w, total in costes if w < w_estrella)

    prefijo = list(range(1, w_estrella))
    ventana = list(range(w_estrella, w_ff + 1))
    prefijo_admisible = all(w in conjunto for w in prefijo)
    prefijo_suboptimo = all(
        coste_r1cs(p, B, w)["total"] > coste_optimo for w in prefijo)
    ventana_m_ff = all(-(-B // w) == m_ff for w in ventana)

    return {
        "B": B,
        "w_ff": w_ff,
        "m_ff": m_ff,
        "w_estrella": w_estrella,
        "predicado_1": {
            "conjunto": "[1, w_ff]",
            "n_admisibles": len(conjunto),
            "admisibles_fuera": admisibles_fuera,
            "no_admisibles_dentro": no_admisibles_dentro,
            "sin_huecos": sin_huecos,
        },
        "predicado_2": {
            "coste_optimo": coste_optimo,
            "minimizadores": minimizadores,
            "w_canonico": w_canonico,
            "no_mejora_w_menor": no_mejora_w_menor,
            "costes": costes,
        },
        "predicado_3": {
            "prefijo": prefijo,
            "ventana": ventana,
            "prefijo_admisible": prefijo_admisible,
            "prefijo_suboptimo": prefijo_suboptimo,
            "ventana_m_ff": ventana_m_ff,
            "rigido": w_estrella == w_ff,
        },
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


def exp_negativo(x, terminos=120):
    """``exp(-x)`` por serie de Taylor exacta en ``Fraction``."""
    total = Fraction(0)
    termino = Fraction(1)
    for k in range(terminos):
        if k:
            termino = termino * (-x) / k
        total += termino
    return total


# ---------------------------------------------------------------------------
# Recibo.
# ---------------------------------------------------------------------------

def _fila_cuerpo(nombre, p):
    semilla = SEMILLAS.get(nombre, SEMILLA_POR_DEFECTO)
    matriz = e8.matriz_generica(2, p, semilla)
    caja = caja_lambda(p)
    esperados = esperados_barrido(caja, p)
    fila = {
        "cuerpo": nombre,
        "p": str(p),
        "bits_p": p.bit_length(),
        "semilla": semilla,
        "lambda": LAMBDA,
        "caja": caja,
        "matriz": matriz,
        "esperados": _racional_texto(esperados),
        "esperados_decimal": _decimal(esperados),
        "p_cero": _decimal(exp_negativo(esperados)),
        "familias_barridas": 0,
        "n_familias_con_testigo": 0,
        "deteccion": [],
        "testigo": None,
        "levantamiento": None,
        "veredicto": INDETERMINADO,
    }
    if caja > CAJA_MAX_EJECUTABLE:
        fila["barrido"] = "pre_registrado_no_ejecutado"
        fila["estado_deteccion"] = "no_ejecutado"
        fila["motivo"] = ("caja %d > caja_max_ejecutable %d"
                          % (caja, CAJA_MAX_EJECUTABLE))
        return fila

    parada = caja > PRESUPUESTO_FAMILIAS
    barrido = barrido_slice(matriz, p, caja, parada,
                            PRESUPUESTO_FAMILIAS)
    fila["familias_barridas"] = barrido["familias_barridas"]
    fila["estado_deteccion"] = barrido["estado"]
    fila["deteccion"] = barrido["testigos"]
    fila["n_familias_con_testigo"] = len(barrido["testigos"])
    fila["barrido"] = ("hasta_testigo" if parada
                       else "completo_con_testigo")

    legado = LEGADO_EXT8.get(nombre)
    if legado is not None:
        testigo = {
            "x": list(legado["x"]),
            "y": list(legado["y"]),
            "delta": legado["delta"],
            "k_delta": legado["k_delta"],
            "fuente": "ext8",
        }
    elif barrido["testigos"]:
        primero = barrido["testigos"][0]
        testigo = {
            "x": [1, primero["u"]],
            "y": list(primero["y"]),
            "delta": primero["delta"],
            "k_delta": primero["k"],
            "fuente": "barrido_lambda",
        }
    else:
        testigo = None

    if testigo is not None:
        fila["testigo"] = testigo
        fila["levantamiento"] = levantar_testigo(
            matriz, p, testigo["x"], testigo["y"])
        fila["veredicto"] = COLISION
    return fila


def _parte_a():
    filas = [_fila_cuerpo(nombre, p) for nombre, p in CUERPOS]
    ejecutados = sum(1 for fila in filas
                     if fila["barrido"] != "pre_registrado_no_ejecutado")
    return {
        "descripcion": "caja M = ceil((lambda p)^{1/3}); barrido (1,u) con "
                       "enumeracion 2D exacta y levantamiento a colision "
                       "estrictamente positiva",
        "ley": "E[#puntos] ~ M^3/p = lambda; P(0) ~ e^{-lambda}",
        "presupuesto_familias": PRESUPUESTO_FAMILIAS,
        "caja_max_ejecutable": CAJA_MAX_EJECUTABLE,
        "filas": filas,
        "resumen": {
            "cuerpos_ejecutados": ejecutados,
            "cuerpos_pre_registrados": len(filas) - ejecutados,
        },
    }


def _parte_b():
    filas = []
    for nombre, p in CUERPOS:
        datos = certificado_intervalo(p, B_OBJETIVO)
        referencia = W_ESTRELLA_REF.get(nombre)
        filas.append({
            "cuerpo": nombre,
            "p": str(p),
            "B": datos["B"],
            "w_ff": datos["w_ff"],
            "m_ff": datos["m_ff"],
            "w_estrella": datos["w_estrella"],
            "referencia": referencia,
            "coincide": datos["w_estrella"] == referencia,
            "predicado_1": datos["predicado_1"],
            "predicado_2": datos["predicado_2"],
            "predicado_3": datos["predicado_3"],
        })
    return {
        "descripcion": "certificado de intervalo sobre [1, B]: admisibilidad "
                       "sin huecos, minimizador global de coste y particion "
                       "optimo -> seguro",
        "B": B_OBJETIVO,
        "filas": filas,
    }


_RECIBO = None


def construir_recibo():
    global _RECIBO
    if _RECIBO is None:
        doc = {
            "esquema": "auditoria-fp/auditor-r1cs-ext9-v1",
            "hipotesis": "H_ZK_EXT_9",
            "semantica": P1,
            "ley": "M = ceil((lambda p)^{1/3}) con lambda = 10 reduce "
                   "P(0) a e^{-10} y promueve Goldilocks a colision "
                   "bilineal densa en 64 bits",
            "lambda": LAMBDA,
            "cuerpos": [{"nombre": nombre, "p": str(p)}
                        for nombre, p in CUERPOS],
            "parte_a": _parte_a(),
            "parte_b": _parte_b(),
            "clases": [
                e6.FUGA, e7.SEGURO, e6.FALSO_CONSERVADOR, e6.COLISION_REAL,
                e6.FALSO_RETICULAR, COLISION, INDETERMINADO,
                SIN_COLISION_EXACTA],
        }
        doc["digest"] = sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"})
        _RECIBO = doc
    return copy.deepcopy(_RECIBO)


def _verificar_deteccion(fila, fallos):
    matriz = fila["matriz"]
    p = int(fila["p"])
    caja = fila["caja"]
    vistos = set()
    for item in fila.get("deteccion", []):
        try:
            u = item["u"]
            y = item["y"]
        except (KeyError, TypeError):
            fallos.append("parte_a: deteccion mal formada en %s"
                          % fila.get("cuerpo"))
            return
        if not 1 <= u <= caja:
            fallos.append("parte_a: u fuera de la caja en %s"
                          % fila.get("cuerpo"))
        if not all(0 <= v <= caja for v in y):
            fallos.append("parte_a: y fuera de la caja en %s"
                          % fila.get("cuerpo"))
        x = [1, u]
        delta = e8.evaluar_forma(matriz, x, y)
        if delta != item.get("delta"):
            fallos.append("parte_a: delta de deteccion no recomputa en %s"
                          % fila.get("cuerpo"))
        if delta % p != 0 or delta == 0:
            fallos.append("parte_a: deteccion no es colision P1 en %s"
                          % fila.get("cuerpo"))
        if item.get("k") != delta // p:
            fallos.append("parte_a: k de deteccion inconsistente en %s"
                          % fila.get("cuerpo"))
        if u in vistos:
            fallos.append("parte_a: familia repetida en %s"
                          % fila.get("cuerpo"))
        vistos.add(u)


def _verificar_testigo(fila, fallos):
    testigo = fila.get("testigo")
    if testigo is None:
        fallos.append("parte_a: fila sin testigo")
        return
    matriz = fila["matriz"]
    p = int(fila["p"])
    caja = fila["caja"]
    try:
        x = testigo["x"]
        y = testigo["y"]
    except (KeyError, TypeError):
        fallos.append("parte_a: testigo mal formado")
        return
    if not all(0 <= v <= caja for v in x + y):
        fallos.append("parte_a: testigo fuera de la caja en %s"
                      % fila.get("cuerpo"))
    delta = e8.evaluar_forma(matriz, x, y)
    if delta != testigo.get("delta"):
        fallos.append("parte_a: delta del testigo no recomputa en %s"
                      % fila.get("cuerpo"))
    if delta % p != 0 or delta == 0:
        fallos.append("parte_a: el testigo no es colision P1 en %s"
                      % fila.get("cuerpo"))
    if testigo.get("k_delta") != delta // p:
        fallos.append("parte_a: k del testigo inconsistente en %s"
                      % fila.get("cuerpo"))

    levantamiento = fila.get("levantamiento") or {}
    try:
        x1 = levantamiento["x_1"]
        x2 = levantamiento["x_2"]
        y1 = levantamiento["y_1"]
        y2 = levantamiento["y_2"]
    except KeyError:
        fallos.append("parte_a: levantamiento ausente en %s"
                      % fila.get("cuerpo"))
        return
    if [x1[i] - x2[i] for i in range(2)] != x:
        fallos.append("parte_a: x_1 - x_2 != x en %s" % fila.get("cuerpo"))
    if y1 != y or y2 != y:
        fallos.append("parte_a: y_1 o y_2 distinto de y en %s"
                      % fila.get("cuerpo"))
    if not all(v > 0 for v in x1 + x2 + y1 + y2):
        fallos.append("parte_a: el levantamiento no es positivo en %s"
                      % fila.get("cuerpo"))
    if x1 == x2:
        fallos.append("parte_a: preimagenes iguales en %s" % fila.get("cuerpo"))
    if not all(1 <= v <= caja for v in x1 + x2):
        fallos.append("parte_a: levantamiento fuera de [1, caja] en %s"
                      % fila.get("cuerpo"))
    f1 = e8.evaluar_forma(matriz, x1, y1)
    f2 = e8.evaluar_forma(matriz, x2, y2)
    if f1 != levantamiento.get("f_1") or f2 != levantamiento.get("f_2"):
        fallos.append("parte_a: la forma del levantamiento no recomputa en %s"
                      % fila.get("cuerpo"))
    if f1 - f2 != delta:
        fallos.append("parte_a: f_1 - f_2 != delta en %s"
                      % fila.get("cuerpo"))
    if f1 % p != f2 % p:
        fallos.append("parte_a: el levantamiento no colisiona mod p en %s"
                      % fila.get("cuerpo"))
    if f1 == 0 or f2 == 0:
        fallos.append("parte_a: producto nulo en el levantamiento de %s"
                      % fila.get("cuerpo"))
    for clave in ("coordenadas_positivas", "preimagenes_distintas",
                  "productos_no_nulos", "delta_multiplo", "delta_no_nulo"):
        if not levantamiento.get(clave):
            fallos.append("parte_a: %s falso en %s"
                          % (clave, fila.get("cuerpo")))


def _verificar_parte_a(parte, fallos):
    filas = parte.get("filas", [])
    if [f.get("cuerpo") for f in filas] != [n for n, _ in CUERPOS]:
        fallos.append("parte_a: faltan cuerpos")
        return
    for fila in filas:
        nombre = fila.get("cuerpo")
        p = int(fila.get("p", 0))
        if fila.get("lambda") != LAMBDA:
            fallos.append("parte_a: lambda distinto en %s" % nombre)
        if fila.get("caja") != caja_lambda(p):
            fallos.append("parte_a: caja inconsistente en %s" % nombre)
        esperados = esperados_barrido(fila.get("caja", 0), p)
        if fila.get("esperados") != _racional_texto(esperados):
            fallos.append("parte_a: esperados inconsistentes en %s" % nombre)
        if fila.get("p_cero") != _decimal(exp_negativo(esperados)):
            fallos.append("parte_a: p_cero inconsistente en %s" % nombre)

        if fila.get("barrido") == "pre_registrado_no_ejecutado":
            if fila.get("testigo") is not None:
                fallos.append("parte_a: pre_registrado con testigo en %s"
                              % nombre)
            if fila.get("veredicto") != INDETERMINADO:
                fallos.append("parte_a: pre_registrado con veredicto invalido")
            if fila.get("caja", 0) <= CAJA_MAX_EJECUTABLE:
                fallos.append("parte_a: barrido omitido sin motivo en %s"
                              % nombre)
            if not fila.get("motivo"):
                fallos.append("parte_a: falta motivo en %s" % nombre)
            continue

        if fila.get("veredicto") != COLISION:
            fallos.append("parte_a: fila ejecutada sin colision en %s"
                          % nombre)
        _verificar_deteccion(fila, fallos)
        if fila.get("n_familias_con_testigo") != len(fila.get("deteccion", [])):
            fallos.append("parte_a: recuento de testigos inconsistente en %s"
                          % nombre)
        if fila.get("barrido") == "hasta_testigo":
            if fila.get("familias_barridas") != fila["deteccion"][0]["u"]:
                fallos.append("parte_a: parada temprana mal medida en %s"
                              % nombre)
        elif fila.get("barrido") == "completo_con_testigo":
            if fila.get("familias_barridas") != fila.get("caja"):
                fallos.append("parte_a: barrido completo incompleto en %s"
                              % nombre)
        else:
            fallos.append("parte_a: estado de barrido invalido en %s" % nombre)
        if fila.get("barrido") == "hasta_testigo" and fila.get("deteccion"):
            if len(fila["deteccion"]) != 1:
                fallos.append("parte_a: parada temprana con varios testigos")
        _verificar_testigo(fila, fallos)


def _verificar_parte_b(parte, fallos):
    filas = parte.get("filas", [])
    if len(filas) != len(CUERPOS):
        fallos.append("parte_b: faltan filas")
        return
    if [f.get("cuerpo") for f in filas] != [n for n, _ in CUERPOS]:
        fallos.append("parte_b: orden de cuerpos distinto")
    for fila in filas:
        nombre = fila.get("cuerpo")
        p = int(fila.get("p", 0))
        datos = certificado_intervalo(p, fila.get("B", B_OBJETIVO))
        if datos is None:
            fallos.append("parte_b: sin admisibles en %s" % nombre)
            continue
        for clave in ("w_ff", "m_ff", "w_estrella"):
            if fila.get(clave) != datos[clave]:
                fallos.append("parte_b: %s inconsistente en %s"
                              % (clave, nombre))
        if fila.get("w_estrella") != fila.get("referencia"):
            fallos.append("parte_b: w* no coincide con PORT en %s" % nombre)
        if not fila.get("coincide"):
            fallos.append("parte_b: bandera coincide falsa en %s" % nombre)
        if fila.get("w_estrella") != -(-fila.get("B", 0) // fila.get("m_ff", 1)):
            fallos.append("parte_b: formula w* = ceil(B/m_ff) falla en %s"
                          % nombre)

        uno = fila.get("predicado_1", {})
        if uno != datos["predicado_1"]:
            fallos.append("parte_b: predicado 1 no recomputa en %s" % nombre)
        if not uno.get("sin_huecos"):
            fallos.append("parte_b: admisibilidad con huecos en %s" % nombre)

        dos = fila.get("predicado_2", {})
        if dos != datos["predicado_2"]:
            fallos.append("parte_b: predicado 2 no recomputa en %s" % nombre)
        if dos.get("w_canonico") != fila.get("w_estrella"):
            fallos.append("parte_b: argmin distinto de w* en %s" % nombre)
        if not dos.get("no_mejora_w_menor"):
            fallos.append("parte_b: algun w < w* mejora el coste en %s"
                          % nombre)

        tres = fila.get("predicado_3", {})
        if tres != datos["predicado_3"]:
            fallos.append("parte_b: predicado 3 no recomputa en %s" % nombre)
        for clave in ("prefijo_admisible", "prefijo_suboptimo",
                      "ventana_m_ff"):
            if not tres.get(clave):
                fallos.append("parte_b: %s falso en %s" % (clave, nombre))


def verificar_recibo(doc):
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/auditor-r1cs-ext9-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_EXT_9":
        fallos.append("hipotesis distinta")
    if doc.get("semantica") != P1:
        fallos.append("semantica distinta de P1")
    if doc.get("lambda") != LAMBDA:
        fallos.append("lambda distinto")
    if doc.get("digest") != sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}):
        fallos.append("el digest no recomputa")
    try:
        _verificar_parte_a(doc.get("parte_a", {}), fallos)
        _verificar_parte_b(doc.get("parte_b", {}), fallos)
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        fallos.append("recibo mal formado: %s" % error)
    if json_canonico(doc) != json_canonico(construir_recibo()):
        fallos.append("el recibo no coincide con la reconstruccion determinista")
    return fallos


def _resumen(doc):
    lineas = ["caja lambda y certificado de intervalo  H_ZK_EXT_9",
              "  digest %s" % doc["digest"]]
    for fila in doc["parte_a"]["filas"]:
        lineas.append("  A %-11s p=%d bits caja=%d lambda=%d esperados=%s "
                      "P(0)=%s barrido=%s familias=%d testigos=%d veredicto=%s"
                      % (fila["cuerpo"], fila["bits_p"], fila["caja"],
                         fila["lambda"], fila["esperados_decimal"],
                         fila["p_cero"], fila["barrido"],
                         fila["familias_barridas"],
                         fila["n_familias_con_testigo"], fila["veredicto"]))
        if fila.get("testigo"):
            t = fila["testigo"]
            lineas.append("      testigo x=%s y=%s delta=%d (k=%d, %s)"
                          % (t["x"], t["y"], t["delta"], t["k_delta"],
                             t["fuente"]))
        if fila.get("levantamiento"):
            lev = fila["levantamiento"]
            lineas.append("      levantamiento x1=%s x2=%s delta=%d k=%d"
                          % (lev["x_1"], lev["x_2"], lev["delta"],
                             lev["k_delta"]))
    for fila in doc["parte_b"]["filas"]:
        p3 = fila["predicado_3"]
        lineas.append("  B %-11s w_ff=%d m_ff=%d w*=%d ref=%d rigido=%s "
                      "P1=%s P2=%s P3=%s"
                      % (fila["cuerpo"], fila["w_ff"], fila["m_ff"],
                         fila["w_estrella"], fila["referencia"],
                         p3["rigido"], fila["predicado_1"]["sin_huecos"],
                         fila["predicado_2"]["no_mejora_w_menor"],
                         p3["ventana_m_ff"]))
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="caja_lambda_r1cs")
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
        print("RC 0: el recibo de H_ZK_EXT_9 recomputa")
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
