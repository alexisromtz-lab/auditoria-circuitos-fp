"""H_ZK_EXT_3: sustitucion afin simbolica y clausura de cables en ``.r1cs``.

El propagador de ``H_ZK_EXT_2`` trata todo cable intermedio como una variable
independiente.  Eso produce dos artefactos opuestos:

1. **Falsos positivos por correlacion lineal.**  Si un ``.r1cs`` define
   ``u = x + y`` y ``v = x - y`` mediante filas lineales, la aritmetica de
   intervalos pura acota ``u`` y ``v`` por separado y sobreestima
   ``u * v``.  Aqui se resuelven primero las definiciones afines exactas
   (coeficientes en ``Fraction``) y se sustituyen en las filas bilineales,
   con lo que ``u * v = (x + y)(x - y) = x^2 - y^2`` se acota sobre la caja
   real de ``(x, y)`` en lugar de sobre variables independientes.

2. **Fuga de dominio en cables sin cota.**  Todo cable que no es booleano ni
   esta determinado afinnmente por cables acotados queda libre en ``[0, p-1]``
   (``FUGA_SIN_COTA``), lo que permite inyectar representantes modulo ``p``.

Este modulo **mide y reporta** los valores exactos.  En particular la
hipotesis original afirma que para ``x, y in [0, 2^32 - 1]`` la envolvente
real ``x^2 - y^2`` cumple ``2 (2^32 - 1)^2 + 1 < p_Goldilocks``; eso es
falso (ver ``RECIBO_AUDITOR_R1CS_EXT3.json``): la medicion exacta da
``2 (2^32 - 1)^2 + 1 > p_Goldilocks``.  Se incluye ademas el caso corregido
``x, y in [0, 2^31]`` donde el falso positivo si se elimina de verdad.

Aritmetica exacta ``int``/``Fraction``: cero ``float``, sin reloj ni red.
Los binarios temporales se escriben fuera de ``build/`` y se limpian en
``finally``.
"""

import argparse
import hashlib
import json
import os
import shutil
import sys
import tempfile
from fractions import Fraction

if __package__ in (None, ""):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from auditoria_fp import propagador_dominios_r1cs as prop
    from auditoria_fp.auditor_r1cs_externo import (CUERPOS, json_canonico,
                                                  sha256_canonico)
    from auditoria_fp.r1cs import dimension_tangente, es_valido, publico
    from auditoria_fp.r1cs_binario import (a_circuito_interno, parsear_r1cs,
                                          parsear_sym, serializar_r1cs,
                                          serializar_sym, validar_binario)
else:
    from . import propagador_dominios_r1cs as prop
    from .auditor_r1cs_externo import CUERPOS, json_canonico, sha256_canonico
    from .r1cs import dimension_tangente, es_valido, publico
    from .r1cs_binario import (a_circuito_interno, parsear_r1cs, parsear_sym,
                              serializar_r1cs, serializar_sym, validar_binario)

SEGURO = prop.SEGURO
BILINEAL = prop.BILINEAL
COLAPSO = prop.COLAPSO
ENVOLVENTE = prop.ENVOLVENTE

FUGAB = "FUGA_SIN_COTA"
ACOTADO = "ACOTADO_EXPLICITO"
BOOLEANO = "INFERIDO_BOOLEANO"
AFIN = "INFERIDO_AFIN"
NO_ACOTADO = "NO_ACOTADO"
CONSTANTE = "CONSTANTE"

P_GOLDILOCKS = prop.P_GOLDILOCKS
MAX_SUPPORT = 12
FRACCION_CERO = Fraction(0)


class AfinInconsistente(ValueError):
    """La sustitucion afin no es compatible con los intervalos base."""


def _sha_archivo(ruta):
    with open(ruta, "rb") as archivo:
        return hashlib.sha256(archivo.read()).hexdigest()


def _amplitud(intervalo):
    return intervalo[1] - intervalo[0]


def _integral(valor):
    """Devuelve ``int`` si la ``Fraction`` es entera; si no, la conserva."""
    if isinstance(valor, Fraction) and valor.denominator == 1:
        return valor.numerator
    return valor


# ---------------------------------------------------------------------------
# Mecanismo 1: resolucion simbolica de definiciones afines.
# ---------------------------------------------------------------------------

def _nombre_a_cable(simbolos):
    return {s["nombre"]: s["wire"] for s in simbolos}


def resolver_definiciones(modelo, simbolos, dominios):
    """Resuelve cables definidos por filas lineales como combinacion afin.

    Devuelve ``(expresiones, declarados)``.  ``expresiones[cable]`` es un
    ``dict`` ``{base: Fraction}`` (``0`` es la constante), de modo que
    ``cable = sum coeficiente * base``.
    """
    p = modelo["p"]
    nombre_a_cable = _nombre_a_cable(simbolos)
    declarados = set()
    for nombre in dominios:
        cable = nombre_a_cable.get(nombre)
        if cable is not None and cable != 0:
            declarados.add(cable)
    filas = [(prop._forma(r["A"], p), prop._forma(r["B"], p),
              prop._forma(r["C"], p)) for r in modelo["restricciones"]]
    expresiones = {}
    cambio = True
    while cambio:
        cambio = False
        for forma_a, forma_b, forma_c in filas:
            forma = prop._forma_lineal(forma_a, forma_b, forma_c)
            if forma is None:
                continue
            for cable in list(forma):
                if cable == 0 or cable in expresiones or cable in declarados:
                    continue
                if abs(forma[cable]) != 1:
                    continue
                resoluble = True
                for otro in forma:
                    if otro == cable:
                        continue
                    if otro == 0 or otro in declarados or otro in expresiones:
                        continue
                    resoluble = False
                    break
                if not resoluble:
                    continue
                coeficiente = forma[cable]
                acumulado = {}
                for otro, coef in forma.items():
                    if otro == cable:
                        continue
                    factor = Fraction(-coef, coeficiente)
                    if otro in expresiones:
                        for base, c_base in expresiones[otro].items():
                            acumulado[base] = (acumulado.get(base, FRACCION_CERO)
                                              + factor * c_base)
                    else:
                        acumulado[otro] = (acumulado.get(otro, FRACCION_CERO)
                                           + factor)
                expresiones[cable] = {base: c for base, c in acumulado.items()
                                      if c}
                cambio = True
    return expresiones, declarados


def _sustituir(forma, expresiones):
    """Sustituye cada cable por su expresion afin en cables base."""
    salida = {}
    for cable, coef in forma.items():
        if cable in expresiones:
            for base, c_base in expresiones[cable].items():
                salida[base] = salida.get(base, FRACCION_CERO) + coef * c_base
        else:
            salida[cable] = salida.get(cable, FRACCION_CERO) + coef
    return {base: c for base, c in salida.items() if c}


def _evaluar(expresion, punto):
    total = FRACCION_CERO
    for base, coef in expresion.items():
        valor = 1 if base == 0 else punto[base]
        total += coef * valor
    return total


def _intervalo_frac(expresion, intervalos):
    bajo = alto = FRACCION_CERO
    for base, coef in expresion.items():
        if base == 0:
            bajo += coef
            alto += coef
            continue
        if base not in intervalos:
            return None
        minimo, maximo = intervalos[base]
        if coef >= 0:
            bajo += coef * minimo
            alto += coef * maximo
        else:
            bajo += coef * maximo
            alto += coef * minimo
    return bajo, alto


def _parte_lineal_independiente(expr_a, expr_b, soporte):
    a = [expr_a.get(base, FRACCION_CERO) for base in soporte]
    b = [expr_b.get(base, FRACCION_CERO) for base in soporte]
    for i in range(len(soporte)):
        for j in range(i + 1, len(soporte)):
            if a[i] * b[j] - a[j] * b[i] != 0:
                return True
    return False


def rango_producto_afin(expr_a, expr_b, intervalos):
    """Rango exacto de ``A(x) * B(x)`` sobre la caja de cables base.

    Si las partes lineales de ``A`` y ``B`` son independientes, el producto
    es una forma cuadratica indefinida cuyos extremos sobre la caja estan en
    los vertices del soporte; se enumeran exactamente.  En otro caso se
    devuelve una cota de intervalos (sound) marcada como no exacta.
    """
    soporte = sorted({base for base in list(expr_a) + list(expr_b)
                      if base != 0})
    if soporte and len(soporte) <= MAX_SUPPORT and \
            _parte_lineal_independiente(expr_a, expr_b, soporte):
        valores = []
        for mascara in range(1 << len(soporte)):
            punto = {}
            for i, base in enumerate(soporte):
                minimo, maximo = intervalos[base]
                punto[base] = maximo if (mascara >> i) & 1 else minimo
            valores.append(_evaluar(expr_a, punto) * _evaluar(expr_b, punto))
        return min(valores), max(valores), True, "vertices_independiente"
    rango_a = _intervalo_frac(expr_a, intervalos)
    rango_b = _intervalo_frac(expr_b, intervalos)
    if rango_a is None or rango_b is None:
        return None
    producto = prop._producto_intervalos((rango_a[0], rango_a[1]),
                                         (rango_b[0], rango_b[1]))
    return producto[0], producto[1], False, "intervalos"


def _piso_lineal(modelo, intervalos):
    """``p_lin_floor`` sobre las filas lineales (sin el termino bilineal)."""
    p = modelo["p"]
    max_abs = 0
    max_rango = -1
    for restriccion in modelo["restricciones"]:
        forma_a = prop._forma(restriccion["A"], p)
        forma_b = prop._forma(restriccion["B"], p)
        forma_c = prop._forma(restriccion["C"], p)
        for forma in (forma_a, forma_b, forma_c):
            for coef in forma.values():
                max_abs = max(max_abs, abs(coef))
        if prop._forma_lineal(forma_a, forma_b, forma_c) is None:
            continue
        for forma in (forma_a, forma_b, forma_c):
            if prop._todos_conocidos(forma, intervalos):
                bajo, alto = prop._intervalo(forma, intervalos)
                max_rango = max(max_rango, alto - bajo)
    if max_rango < 0:
        max_rango = 0
    return max(max_abs, max_rango) + 1, max_abs, max_rango


def analizar_afin(modelo, simbolos, dominios):
    """Compara la envolvente bilineal ingenua con la afin exacta."""
    intervalos, inferidos, informacion = prop.propagar_dominios(
        modelo, simbolos, dominios)
    expresiones, declarados = resolver_definiciones(
        modelo, simbolos, dominios)
    p = modelo["p"]
    p_lin, max_abs, max_rango_lin = _piso_lineal(modelo, intervalos)

    filas = []
    max_ingenuo = -1
    max_afin = -1
    fila_ingenuo = None
    fila_afin = None
    no_exactas = 0
    for k, restriccion in enumerate(modelo["restricciones"]):
        forma_a = prop._forma(restriccion["A"], p)
        forma_b = prop._forma(restriccion["B"], p)
        forma_c = prop._forma(restriccion["C"], p)
        if prop._forma_lineal(forma_a, forma_b, forma_c) is not None:
            continue
        if not (prop._todos_conocidos(forma_a, intervalos)
                and prop._todos_conocidos(forma_b, intervalos)):
            continue
        ingenuo = _amplitud(prop._producto_intervalos(
            prop._intervalo(forma_a, intervalos),
            prop._intervalo(forma_b, intervalos)))
        if ingenuo > max_ingenuo:
            max_ingenuo = ingenuo
            fila_ingenuo = {"restriccion": k}

        afin_a = _sustituir(forma_a, expresiones)
        afin_b = _sustituir(forma_b, expresiones)
        rango = rango_producto_afin(afin_a, afin_b, intervalos)
        if rango is None:
            continue
        if not rango[2]:
            no_exactas += 1
        afin = _integral(rango[1] - rango[0])
        if afin > max_afin:
            max_afin = afin
            fila_afin = {
                "restriccion": k,
                "producto": [str(rango[0]), str(rango[1])],
                "exacto": rango[2],
                "metodo": rango[3],
                "sustitucion_A": {str(b): str(c) for b, c in
                                  sorted(afin_a.items())},
                "sustitucion_B": {str(b): str(c) for b, c in
                                  sorted(afin_b.items())},
            }
    if max_ingenuo < 0:
        max_ingenuo = 0
    if max_afin < 0:
        max_afin = 0
    p_quad_ingenuo = max(p_lin, max_ingenuo + 1)
    p_quad_afin = max(p_lin, max_afin + 1)
    return {
        "intervalos": intervalos,
        "inferidos": inferidos,
        "inferencia": informacion,
        "expresiones": expresiones,
        "declarados": sorted(declarados),
        "p_lin_floor": p_lin,
        "max_abs": max_abs,
        "max_rango_lineal": max_rango_lin,
        "max_envolvente_ingenuo": max_ingenuo,
        "max_envolvente_afin": max_afin,
        "fila_envolvente_ingenuo": fila_ingenuo,
        "fila_envolvente_afin": fila_afin,
        "sustituciones_no_exactas": no_exactas,
        "p_quad_floor_ingenuo": p_quad_ingenuo,
        "p_quad_floor_afin": p_quad_afin,
    }


# ---------------------------------------------------------------------------
# Mecanismo 2: clasificacion de clausura de cables.
# ---------------------------------------------------------------------------

def clasificar_cables(modelo, simbolos, dominios):
    p = modelo["p"]
    intervalos, inferidos, informacion = prop.propagar_dominios(
        modelo, simbolos, dominios)
    expresiones, declarados = resolver_definiciones(
        modelo, simbolos, dominios)
    booleanas = set()
    for restriccion in modelo["restricciones"]:
        cable = prop._es_booleana(prop._forma(restriccion["A"], p),
                                  prop._forma(restriccion["B"], p),
                                  prop._forma(restriccion["C"], p))
        if cable is not None:
            booleanas.add(cable)
    clases = []
    for simbolo in simbolos:
        cable = simbolo["wire"]
        if cable == 0:
            clase = CONSTANTE
        elif cable in declarados:
            clase = ACOTADO
        elif cable in booleanas:
            clase = BOOLEANO
        elif cable in expresiones and all(
                base == 0 or base in intervalos
                for base in expresiones[cable]):
            clase = AFIN
        else:
            clase = NO_ACOTADO
        clases.append({"wire": cable, "nombre": simbolo["nombre"],
                       "clase": clase})
    no_acotados = [c["nombre"] for c in clases if c["clase"] == NO_ACOTADO]
    return {
        "intervalos": intervalos,
        "inferidos": inferidos,
        "inferencia": informacion,
        "expresiones": expresiones,
        "declarados": sorted(declarados),
        "clases": clases,
        "cables_no_acotados": no_acotados,
        "fuga": bool(no_acotados),
    }


# ---------------------------------------------------------------------------
# Construccion de binarios .r1cs temporales.
# ---------------------------------------------------------------------------

def modelo_correlacion(p, limite):
    """``u = x + y``, ``v = x - y``, ``z = u v`` con ``x, y in [0, limite]``.

    Cables: ``0 = 1``, ``1 = x``, ``2 = y`` (privados), ``3 = u``,
    ``4 = v`` (intermedios afines), ``5 = z`` (salida publica).  Las filas
    bilineales se auditan por su termino producto ``L_A L_B``.
    """
    restricciones = [
        {"A": [(3, 1)], "B": [(0, 1)], "C": [(1, 1), (2, 1)]},
        {"A": [(4, 1)], "B": [(0, 1)], "C": [(1, 1), (2, p - 1)]},
        {"A": [(3, 1)], "B": [(4, 1)], "C": [(5, 1)]},
    ]
    n_wires = 6
    binario = {
        "p": p,
        "field_size": (p.bit_length() + 7) // 8,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": 4,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    simbolos = [
        {"id": 0, "wire": 0, "componente": 0, "nombre": "1"},
        {"id": 1, "wire": 1, "componente": 0, "nombre": "main.x"},
        {"id": 2, "wire": 2, "componente": 0, "nombre": "main.y"},
        {"id": 3, "wire": 3, "componente": 0, "nombre": "main.u"},
        {"id": 4, "wire": 4, "componente": 0, "nombre": "main.v"},
        {"id": 5, "wire": 5, "componente": 0, "nombre": "main.z"},
    ]
    return binario, simbolos


def testigo_correlacion(x, y, p):
    u = (x + y) % p
    v = (x - y) % p
    z = (u * v) % p
    return [1, x % p, y % p, u, v, z]


def modelo_fuga(p, cota_x):
    """``y = x + aux`` con ``x in [0, cota_x]`` y ``aux`` libre.

    Cables: ``0 = 1``, ``1 = x`` (entrada publica), ``2 = aux`` (privado
    libre), ``3 = y`` (privado).  Publico = ``[1, x]``.
    """
    restricciones = [
        {"A": [(3, 1)], "B": [(0, 1)], "C": [(1, 1), (2, 1)]},
    ]
    n_wires = 4
    binario = {
        "p": p,
        "field_size": (p.bit_length() + 7) // 8,
        "n_wires": n_wires,
        "n_pub_out": 0,
        "n_pub_in": 1,
        "n_prv_in": 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    simbolos = [
        {"id": 0, "wire": 0, "componente": 0, "nombre": "1"},
        {"id": 1, "wire": 1, "componente": 0, "nombre": "main.x"},
        {"id": 2, "wire": 2, "componente": 0, "nombre": "main.aux"},
        {"id": 3, "wire": 3, "componente": 0, "nombre": "main.y"},
    ]
    return binario, simbolos, cota_x


def testigo_fuga(x, aux, p):
    return [1, x % p, aux, (x + aux) % p]


def _escribir_temporal(binario, simbolos, dominios):
    temporal = tempfile.mkdtemp(prefix="cierre-afin-ext3-")
    r1cs = os.path.join(temporal, "circuito.r1cs")
    sym = os.path.join(temporal, "circuito.sym")
    dom = os.path.join(temporal, "dominios.json")
    with open(r1cs, "wb") as archivo:
        archivo.write(serializar_r1cs(binario))
    with open(sym, "w", encoding="utf-8") as archivo:
        archivo.write(serializar_sym(simbolos))
    with open(dom, "w", encoding="utf-8") as archivo:
        archivo.write(json.dumps(dominios, indent=1, sort_keys=True,
                                 ensure_ascii=False) + "\n")
    return temporal, r1cs, sym, dom


def _veredicto_piso(p_quad, p_lin, max_abs, p_destino):
    if max_abs >= p_destino:
        return COLAPSO
    if p_lin > p_destino:
        return ENVOLVENTE
    if p_quad > p_destino:
        return BILINEAL
    return SEGURO


def _cuerpos_desde_pisos(p_lin, p_quad, max_abs):
    cuerpos = []
    for nombre, p_destino in CUERPOS:
        cuerpos.append({
            "cuerpo": nombre,
            "p": str(p_destino),
            "veredicto": _veredicto_piso(p_quad, p_lin, max_abs, p_destino),
            "p_lin_le_p": p_lin <= p_destino,
            "p_quad_gt_p": p_quad > p_destino,
        })
    return cuerpos


def _caso_correlacion(nombre, limite, descripcion):
    p = P_GOLDILOCKS
    binario, simbolos = modelo_correlacion(p, limite)
    dominios = {"main.x": [0, limite], "main.y": [0, limite]}
    temporal, r1cs, sym, dom = _escribir_temporal(binario, simbolos, dominios)
    try:
        with open(r1cs, "rb") as archivo:
            modelo = parsear_r1cs(archivo.read())
        with open(sym, encoding="utf-8") as archivo:
            simbolos_leidos = parsear_sym(archivo.read())
        analisis = analizar_afin(modelo, simbolos_leidos, dominios)
        p_lin = analisis["p_lin_floor"]
        max_abs = analisis["max_abs"]
        p_quad_ingenuo = analisis["p_quad_floor_ingenuo"]
        p_quad_afin = analisis["p_quad_floor_afin"]

        testigo = testigo_correlacion(limite, 0, p)
        circuito = a_circuito_interno(modelo, testigo)
        valido = es_valido(circuito, testigo)
        rango, dof = dimension_tangente(circuito, testigo)

        cuerpos_ingenuo = _cuerpos_desde_pisos(
            p_lin, p_quad_ingenuo, max_abs)
        cuerpos_afin = _cuerpos_desde_pisos(p_lin, p_quad_afin, max_abs)
        for cuerpo, ingenuo in zip(cuerpos_afin, cuerpos_ingenuo):
            cuerpo["veredicto_ingenuo"] = ingenuo["veredicto"]
            cuerpo["falso_positivo_evitado"] = (
                ingenuo["veredicto"] == BILINEAL
                and cuerpo["veredicto"] == SEGURO)

        gold_ingenuo = next(c for c in cuerpos_ingenuo
                             if c["cuerpo"] == "Goldilocks")
        gold_afin = next(c for c in cuerpos_afin
                         if c["cuerpo"] == "Goldilocks")
        caso = {
            "nombre": nombre,
            "tipo": "CORRELACION_AFIN",
            "descripcion": descripcion,
            "limite": str(limite),
            "p_fuente": str(p),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "n_pub": 1 + modelo["n_pub_out"] + modelo["n_pub_in"],
            "dominios_declarados": {
                nombre_dom: [str(min(vals)), str(max(vals))]
                for nombre_dom, vals in sorted(dominios.items())
            },
            "dominios_inferidos": {
                nombre_dom: [str(bajo), str(alto)]
                for nombre_dom, (bajo, alto) in
                sorted(analisis["inferidos"].items())
            },
            "expresiones_afines": {
                _nombre_afin(simbolos_leidos, cable):
                {str(base): str(coef) for base, coef in sorted(expr.items())}
                for cable, expr in sorted(analisis["expresiones"].items())
            },
            "inferencia": analisis["inferencia"],
            "p_lin_floor": str(p_lin),
            "max_abs": str(max_abs),
            "max_rango_lineal": str(analisis["max_rango_lineal"]),
            "max_envolvente_ingenuo": str(
                analisis["max_envolvente_ingenuo"]),
            "max_envolvente_afin": str(analisis["max_envolvente_afin"]),
            "fila_envolvente_ingenuo": analisis["fila_envolvente_ingenuo"],
            "fila_envolvente_afin": analisis["fila_envolvente_afin"],
            "sustituciones_no_exactas": analisis["sustituciones_no_exactas"],
            "p_quad_floor_ingenuo": str(p_quad_ingenuo),
            "p_quad_floor_afin": str(p_quad_afin),
            "reduccion_envolvente": "2",
            "veredicto_goldilocks_ingenuo": gold_ingenuo["veredicto"],
            "veredicto_goldilocks_afin": gold_afin["veredicto"],
            "falso_positivo_evitado": gold_afin["falso_positivo_evitado"],
            "cuerpos": cuerpos_afin,
            "testigo_sano": {
                "valido": valido,
                "rango": rango,
                "dof": dof,
                "publico": publico(circuito, testigo),
            },
        }
        return caso
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def _nombre_afin(simbolos, cable):
    for simbolo in simbolos:
        if simbolo["wire"] == cable:
            return simbolo["nombre"]
    return "w%d" % cable


def _caso_fuga():
    p = P_GOLDILOCKS
    cota_x = (1 << 31) - 1
    binario, simbolos, _ = modelo_fuga(p, cota_x)
    dominios = {"main.x": [0, cota_x]}
    temporal, r1cs, sym, dom = _escribir_temporal(binario, simbolos, dominios)
    try:
        with open(r1cs, "rb") as archivo:
            modelo = parsear_r1cs(archivo.read())
        with open(sym, encoding="utf-8") as archivo:
            simbolos_leidos = parsear_sym(archivo.read())
        clasificacion = clasificar_cables(modelo, simbolos_leidos, dominios)

        x = 0
        w_a = testigo_fuga(x, 0, p)
        w_b = testigo_fuga(x, p, p)
        circuito = a_circuito_interno(modelo, w_a)
        a = {
            "testigo": w_a,
            "valido": es_valido(circuito, w_a),
            "publico": publico(circuito, w_a),
        }
        b = {
            "testigo": w_b,
            "valido": es_valido(circuito, w_b),
            "publico": publico(circuito, w_b),
        }
        rango_a, dof_a = dimension_tangente(circuito, w_a)
        rango_b, dof_b = dimension_tangente(circuito, w_b)
        caso = {
            "nombre": "fuga_sin_cota_aux_libre",
            "tipo": "FUGA_SIN_COTA",
            "descripcion": "y = x + aux con x in [0, 2^31-1] y aux libre: el "
                           "propagador no puede acotar aux ni y; el testigo "
                           "aux = p_Goldilocks demuestra representantes "
                           "modulo p no canonicos",
            "p_fuente": str(p),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "n_pub": 1 + modelo["n_pub_out"] + modelo["n_pub_in"],
            "dominios_declarados": {
                nombre_dom: [str(min(vals)), str(max(vals))]
                for nombre_dom, vals in sorted(dominios.items())
            },
            "clases": clasificacion["clases"],
            "cables_no_acotados": clasificacion["cables_no_acotados"],
            "fuga": clasificacion["fuga"],
            "testigo_falsificador": {
                "p": str(p),
                "w_a": a["testigo"],
                "w_b": b["testigo"],
                "publico_a": a["publico"],
                "publico_b": b["publico"],
                "publicos_iguales": a["publico"] == b["publico"],
                "ambos_validos": a["valido"] and b["valido"],
                "testigos_distintos": a["testigo"] != b["testigo"],
                "rango_a": rango_a,
                "dof_a": dof_a,
                "rango_b": rango_b,
                "dof_b": dof_b,
                "k_int": dof_a,
                "nota_k_int": "un cable sin cota es un grado de libertad "
                              "privado: dof=k_int>=1; k_int=0 exigiria "
                              "testigos aislados, incompatible con la fuga",
            },
        }
        return caso
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def _caso_correlacion_especificada():
    limite = (1 << 32) - 1
    return _caso_correlacion(
        "correlacion_32bits_medido",
        limite,
        "u=x+y, v=x-y, z=u v con x,y in [0,2^32-1]. El propagador "
        "ingenuo da amplitud 4(2^32-1)^2; la sustitucion afin la reduce a "
        "2(2^32-1)^2, pero MEDIDO 2(2^32-1)^2+1 > p_Goldilocks, luego el "
        "veredicto exacto sigue siendo DESBORDE_BILINEAL: la prediccion "
        "SEGURO_EN_CUERPO no se cumple")


def _caso_control_31bits():
    limite = 1 << 31
    return _caso_correlacion(
        "control_31bits_falso_positivo_real",
        limite,
        "u=x+y, v=x-y, z=u v con x,y in [0,2^31]. El propagador ingenuo "
        "da amplitud 4(2^31)^2 = 2^64 > p_Goldilocks (falso positivo); la "
        "sustitucion afin exacta da 2(2^31)^2 = 2^63 < p_Goldilocks y el "
        "veredicto pasa a SEGURO_EN_CUERPO: falso positivo eliminado")


def construir_recibo():
    casos = [
        _caso_correlacion_especificada(),
        _caso_control_31bits(),
        _caso_fuga(),
    ]
    doc = {
        "esquema": "auditoria-fp/auditor-r1cs-ext3-v1",
        "hipotesis": "H_ZK_EXT_3",
        "ley_sustitucion_afin": (
            "tras resolver w_k = sum alpha_j x_j (alpha en Fraction) se "
            "sustituye en las filas bilineales; la envolvente del producto "
            "se mide sobre la caja real de los cables base"),
        "ley_fuga": (
            "un cable no booleano ni afin-determinado por cables acotados "
            "queda libre en [0,p-1] y se marca FUGA_SIN_COTA"),
        "cuerpos": [{"nombre": nombre, "p": str(p)} for nombre, p in CUERPOS],
        "casos": casos,
    }
    doc["digest"] = sha256_canonico(
        {k: v for k, v in doc.items() if k != "digest"})
    return doc


def _verificar_caso_correlacion(caso, fallos):
    etiqueta = caso["nombre"]
    p = P_GOLDILOCKS
    p_lin = int(caso["p_lin_floor"])
    ingenuo = int(caso["max_envolvente_ingenuo"])
    afin = int(caso["max_envolvente_afin"])
    p_quad_ingenuo = int(caso["p_quad_floor_ingenuo"])
    p_quad_afin = int(caso["p_quad_floor_afin"])
    if p_quad_ingenuo != max(p_lin, ingenuo + 1):
        fallos.append("%s: p_quad_floor_ingenuo no recomputa" % etiqueta)
    if p_quad_afin != max(p_lin, afin + 1):
        fallos.append("%s: p_quad_floor_afin no recomputa" % etiqueta)
    if not (afin <= ingenuo):
        fallos.append("%s: la sustitucion afin no reduce la envolvente"
                      % etiqueta)
    if caso["sustituciones_no_exactas"] != 0:
        fallos.append("%s: hay sustituciones no exactas" % etiqueta)
    gold_ing = next(c for c in caso["cuerpos"]
                    if c["cuerpo"] == "Goldilocks")
    vered_ing = _veredicto_piso(p_quad_ingenuo, p_lin, int(caso["max_abs"]), p)
    vered_af = _veredicto_piso(p_quad_afin, p_lin, int(caso["max_abs"]), p)
    if caso["veredicto_goldilocks_ingenuo"] != vered_ing:
        fallos.append("%s: veredicto ingenuo no recomputa" % etiqueta)
    if caso["veredicto_goldilocks_afin"] != vered_af:
        fallos.append("%s: veredicto afin no recomputa" % etiqueta)
    if gold_ing["falso_positivo_evitado"] != (
            vered_ing == BILINEAL and vered_af == SEGURO):
        fallos.append("%s: la marca de falso positivo no recomputa"
                      % etiqueta)
    if not caso["testigo_sano"]["valido"]:
        fallos.append("%s: el testigo sano no es valido" % etiqueta)
    # Medicion literal: la prediccion del limite de 32 bits no se cumple.
    if int(caso["limite"]) == (1 << 32) - 1:
        if p_quad_afin <= p:
            fallos.append("%s: la medicion de 32 bits no supera p" % etiqueta)
    if int(caso["limite"]) == (1 << 31):
        if not (p_quad_ingenuo > p and p_quad_afin < p):
            fallos.append("%s: el control no separa ingenuo de afin"
                          % etiqueta)


def _verificar_caso_fuga(caso, fallos):
    etiqueta = caso["nombre"]
    if caso["fuga"] is not True:
        fallos.append("%s: no se detecta la fuga" % etiqueta)
    if "main.aux" not in caso["cables_no_acotados"]:
        fallos.append("%s: aux no figura como no acotado" % etiqueta)
    if "main.y" not in caso["cables_no_acotados"]:
        fallos.append("%s: y no hereda la falta de cota" % etiqueta)
    par = caso["testigo_falsificador"]
    if not par["ambos_validos"]:
        fallos.append("%s: el par falsificador no es valido" % etiqueta)
    if not par["publicos_iguales"]:
        fallos.append("%s: los publicos del par difieren" % etiqueta)
    if not par["testigos_distintos"]:
        fallos.append("%s: los testigos no son distintos" % etiqueta)
    if par["dof_a"] != par["k_int"]:
        fallos.append("%s: k_int no coincide con dof" % etiqueta)


def verificar_recibo(doc):
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/auditor-r1cs-ext3-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_EXT_3":
        fallos.append("hipotesis distinta")
    if doc.get("digest") != sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}):
        fallos.append("el digest no recomputa")
    for caso in doc.get("casos", []):
        try:
            if caso.get("tipo") == "CORRELACION_AFIN":
                _verificar_caso_correlacion(caso, fallos)
            elif caso.get("tipo") == "FUGA_SIN_COTA":
                _verificar_caso_fuga(caso, fallos)
            else:
                fallos.append("caso de tipo desconocido")
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("caso mal formado: %s" % error)
    esperado = construir_recibo()
    if json_canonico(doc) != json_canonico(esperado):
        fallos.append("el recibo no coincide con la reconstruccion "
                      "determinista")
    return fallos


def _resumen(doc):
    lineas = ["sustitucion afin y clausura de cables  H_ZK_EXT_3",
              "  digest %s" % doc["digest"]]
    for caso in doc["casos"]:
        lineas.append("  %s" % caso["nombre"])
        if caso["tipo"] == "CORRELACION_AFIN":
            lineas.append("    env_ingenuo=%s  env_afin=%s  p_quad_afin=%s"
                          % (caso["max_envolvente_ingenuo"],
                             caso["max_envolvente_afin"],
                             caso["p_quad_floor_afin"]))
            lineas.append("    Goldilocks: ingenuo=%s afin=%s falso_evitado=%s"
                          % (caso["veredicto_goldilocks_ingenuo"],
                             caso["veredicto_goldilocks_afin"],
                             caso["falso_positivo_evitado"]))
        else:
            lineas.append("    fuga=%s no_acotados=%s k_int=%s"
                          % (caso["fuga"], caso["cables_no_acotados"],
                             caso["testigo_falsificador"]["k_int"]))
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="cierre_afin_r1cs")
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
        print("RC 0: el recibo de H_ZK_EXT_3 recomputa")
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
