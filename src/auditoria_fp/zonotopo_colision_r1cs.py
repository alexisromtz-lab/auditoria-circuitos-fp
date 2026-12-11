"""H_ZK_EXT_4: clausura exacta por zonotopo 2D y completitud diofantica.

``H_ZK_EXT_3`` acota el producto bilineal enumerando vertices de la caja de
cables base.  Eso falla cuando el extremo cae en el **interior de una arista**
del conjunto alcanzable.  El objeto correcto no es la caja sino la imagen
afin exacta de la caja:

    Z = { (L_A(x), L_B(x)) : x in prod_i [L_i, U_i] }

que es un **zonotopo** (aqui 2D, un zonogono).  Como ``g(s, t) = s * t`` es
armonica (``d2/ds2 = d2/dt2 = 0``), sus extremos sobre ``Z`` viven en la
frontera; en cada arista ``e(lambda)`` el producto es un polinomio cuadratico
en ``lambda`` y su extremo interior es el unico punto estacionario racional

    lambda* = -(s1 * dt + t1 * ds) / (2 * ds * dt)  in (0, 1).

Evaluar vertices **y** esos puntos estacionarios da el rango exacto y elimina
el fallo de la enumeracion solo en vertices.

El piso ``p_quad_zonotopo`` sigue siendo **necesario pero no suficiente** para
una colision modular: una amplitud ``>= p`` no garantiza que exista un par
``x != x'`` con ``f(x) - f(x') = k * p``.  Por eso, ademas, se resuelve la
completitud diofantica en ``int`` exacto, separando:

* ``FALSO_POSITIVO_CONSERVADOR``: ``p_quad_zonotopo > p`` pero ``0`` soluciones
  enteras (inyectivo modulo ``p``).
* ``COLISION_REAL_CERTIFICADA``: existe un par exacto ``Delta = k * p``.

Aritmetica exacta ``int``/``Fraction``: cero ``float``, sin reloj ni red.
Los binarios ``.r1cs`` temporales se escriben fuera de ``build/`` y se
limpian en ``finally``.
"""

import argparse
import functools
import hashlib
import json
import os
import shutil
import sys
import tempfile
from fractions import Fraction
from math import isqrt

if __package__ in (None, ""):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from auditoria_fp import cierre_afin_r1cs as ext3
    from auditoria_fp import propagador_dominios_r1cs as prop
    from auditoria_fp.auditor_r1cs_externo import (CUERPOS, json_canonico,
                                                  sha256_canonico)
    from auditoria_fp.r1cs import dimension_tangente, es_valido, publico
    from auditoria_fp.r1cs_binario import (a_circuito_interno, parsear_r1cs,
                                          parsear_sym, serializar_r1cs,
                                          serializar_sym, validar_binario)
else:
    from . import cierre_afin_r1cs as ext3
    from . import propagador_dominios_r1cs as prop
    from .auditor_r1cs_externo import CUERPOS, json_canonico, sha256_canonico
    from .r1cs import dimension_tangente, es_valido, publico
    from .r1cs_binario import (a_circuito_interno, parsear_r1cs, parsear_sym,
                              serializar_r1cs, serializar_sym, validar_binario)

SEGURO = prop.SEGURO
BILINEAL = prop.BILINEAL
FALSO_POSITIVO = "FALSO_POSITIVO_CONSERVADOR"
COLISION_REAL = "COLISION_REAL_CERTIFICADA"

P_GOLDILOCKS = prop.P_GOLDILOCKS
N_DOMINIO = 1 << 32
COTA_CONTRAEJEMPLO = 2
MAX_SUPPORT = 12

CERO = Fraction(0)


def _sha_archivo(ruta):
    with open(ruta, "rb") as archivo:
        return hashlib.sha256(archivo.read()).hexdigest()


# ---------------------------------------------------------------------------
# Mecanismo 1: zonogono exacto.
# ---------------------------------------------------------------------------

def _mitad(generador):
    x, y = generador
    return 0 if (y > 0 or (y == 0 and x >= 0)) else 1


def _comparar_generadores(u, v):
    hu, hv = _mitad(u), _mitad(v)
    if hu != hv:
        return -1 if hu < hv else 1
    cruce = u[0] * v[1] - u[1] * v[0]
    if cruce > 0:
        return -1
    if cruce < 0:
        return 1
    return 0


def _punto_medio(intervalos, soporte):
    return {base: Fraction(intervalos[base][0] + intervalos[base][1], 2)
            for base in soporte}


def vertices_zonotopo(expr_a, expr_b, intervalos):
    """Vertices del zonogono ``Z`` en ``Fraction`` exacto."""
    soporte = sorted({base for base in list(expr_a) + list(expr_b)
                      if base != 0})
    punto = _punto_medio(intervalos, soporte)
    centro = (ext3._evaluar(expr_a, punto), ext3._evaluar(expr_b, punto))
    generadores = []
    for base in soporte:
        coef_a = expr_a.get(base, CERO)
        coef_b = expr_b.get(base, CERO)
        bajo, alto = intervalos[base]
        delta = Fraction(alto - bajo, 2)
        generador = (delta * coef_a, delta * coef_b)
        if generador != (CERO, CERO):
            generadores.append(generador)
    generadores.sort(key=functools.cmp_to_key(_comparar_generadores))
    if not generadores:
        return [centro], centro
    suma = (sum((g[0] for g in generadores), CERO),
            sum((g[1] for g in generadores), CERO))
    inicio = (centro[0] - suma[0], centro[1] - suma[1])
    vertices = [inicio]
    for generador in generadores:
        vertices.append((vertices[-1][0] + 2 * generador[0],
                         vertices[-1][1] + 2 * generador[1]))
    for generador in generadores:
        vertices.append((vertices[-1][0] - 2 * generador[0],
                         vertices[-1][1] - 2 * generador[1]))
    vertices.pop()
    return vertices, centro


def _extraer_extremos(valores):
    bajo = min(valores)
    alto = max(valores)
    return ext3._integral(bajo), ext3._integral(alto)


def rango_producto_zonotopo(expr_a, expr_b, intervalos):
    """Rango exacto de ``L_A * L_B`` sobre el zonogono: vertices + aristas."""
    vertices, centro = vertices_zonotopo(expr_a, expr_b, intervalos)
    valores = [s * t for s, t in vertices]
    estacionarios = []
    n = len(vertices)
    for k in range(n):
        s1, t1 = vertices[k]
        s2, t2 = vertices[(k + 1) % n]
        ds = s2 - s1
        dt = t2 - t1
        if ds == 0 or dt == 0:
            continue
        lam = -(s1 * dt + t1 * ds) / (2 * ds * dt)
        if 0 < lam < 1:
            estacionarios.append(
                (s1 + lam * ds) * (t1 + lam * dt))
    valores.extend(estacionarios)
    bajo, alto = _extraer_extremos(valores)
    return {
        "min": bajo,
        "max": alto,
        "amplitud": ext3._integral(alto - bajo),
        "n_vertices": len(vertices),
        "n_estacionarios": len(estacionarios),
    }


def rango_vertices_caja(expr_a, expr_b, intervalos):
    """Enumeracion ingenua solo en vertices de la caja base (referencia)."""
    soporte = sorted({base for base in list(expr_a) + list(expr_b)
                      if base != 0})
    if len(soporte) > MAX_SUPPORT:
        return None
    valores = []
    for mascara in range(1 << len(soporte)):
        punto = {}
        for i, base in enumerate(soporte):
            bajo, alto = intervalos[base]
            punto[base] = alto if (mascara >> i) & 1 else bajo
        valores.append(ext3._evaluar(expr_a, punto)
                       * ext3._evaluar(expr_b, punto))
    bajo, alto = _extraer_extremos(valores)
    return {"min": bajo, "max": alto,
            "amplitud": ext3._integral(alto - bajo)}


def analizar_zonotopo(modelo, simbolos, dominios):
    p = modelo["p"]
    nombre_a_cable = {s["nombre"]: s["wire"] for s in simbolos}
    intervalos = {0: (1, 1)}
    for nombre, dominio in dominios.items():
        cable = nombre_a_cable.get(nombre)
        if cable is not None and cable != 0 and dominio:
            intervalos[cable] = (min(dominio), max(dominio))
    expresiones, declarados = ext3.resolver_definiciones(
        modelo, simbolos, dominios)

    max_zon = -1
    max_caja = -1
    fila_zon = None
    incompletas = []
    for k, restriccion in enumerate(modelo["restricciones"]):
        forma_a = prop._forma(restriccion["A"], p)
        forma_b = prop._forma(restriccion["B"], p)
        forma_c = prop._forma(restriccion["C"], p)
        if prop._forma_lineal(forma_a, forma_b, forma_c) is not None:
            continue
        afin_a = ext3._sustituir(forma_a, expresiones)
        afin_b = ext3._sustituir(forma_b, expresiones)
        soporte = {base for base in list(afin_a) + list(afin_b) if base != 0}
        if any(base not in intervalos for base in soporte):
            incompletas.append(k)
            continue
        zon = rango_producto_zonotopo(afin_a, afin_b, intervalos)
        caja = rango_vertices_caja(afin_a, afin_b, intervalos)
        if zon["amplitud"] > max_zon:
            max_zon = zon["amplitud"]
            fila_zon = {
                "restriccion": k,
                "sustitucion_A": {str(b): str(c) for b, c in
                                  sorted(afin_a.items())},
                "sustitucion_B": {str(b): str(c) for b, c in
                                  sorted(afin_b.items())},
                "zonotopo": zon,
                "vertices_caja": caja,
            }
        if caja is not None and caja["amplitud"] > max_caja:
            max_caja = caja["amplitud"]
    if max_zon < 0:
        max_zon = 0
    if max_caja < 0:
        max_caja = 0

    max_abs = 0
    max_rango = -1
    for restriccion in modelo["restricciones"]:
        for campo in ("A", "B", "C"):
            forma = prop._forma(restriccion[campo], p)
            for coef in forma.values():
                max_abs = max(max_abs, abs(coef))
            if prop._todos_conocidos(forma, intervalos):
                bajo, alto = prop._intervalo(forma, intervalos)
                max_rango = max(max_rango, alto - bajo)
    if max_rango < 0:
        max_rango = 0
    p_lin = max(max_abs, max_rango) + 1
    return {
        "intervalos": intervalos,
        "expresiones": expresiones,
        "declarados": sorted(declarados),
        "max_abs": max_abs,
        "max_rango_lineal": max_rango,
        "p_lin_floor": p_lin,
        "max_amplitud_zonotopo": max_zon,
        "max_amplitud_caja": max_caja,
        "fila_zonotopo": fila_zon,
        "p_quad_zonotopo": max(p_lin, max_zon + 1),
        "p_quad_caja": max(p_lin, max_caja + 1),
        "filas_incompletas": incompletas,
    }


# ---------------------------------------------------------------------------
# Mecanismo 2: completitud diofantica.
# ---------------------------------------------------------------------------

def multiplos_posibles(amplitud, p):
    if amplitud <= 0:
        return 0
    return amplitud // p


def certificar_cuadrado(cota, p):
    """Decide si ``f(x) = x^2`` es inyectivo mod ``p`` en ``[0, cota]``.

    Si ``2 * cota < p``, para cualquier par ``x != x'`` el producto
    ``(x - x')(x + x') = k p`` con ambos factores en ``(-p, p)``; como ``p``
    es primo, ``p`` divide a un factor, imposible salvo el factor nulo.  Por
    tanto ``0`` colisiones para todo ``k``.
    """
    amplitud = cota * cota
    k_max = multiplos_posibles(amplitud, p)
    if 2 * cota < p:
        return {
            "amplitud": amplitud,
            "k_max": k_max,
            "inyectivo": True,
            "colisiones": [],
            "prueba": "2*cota < p y p primo: (x-x')(x+x') multiple de p "
                      "obliga a un factor 0 mod p, imposible con x != x'",
        }
    return {
        "amplitud": amplitud,
        "k_max": k_max,
        "inyectivo": None,
        "colisiones": [],
        "prueba": "fuera del regimen demostrado 2*cota < p",
    }


def _factor_par(objetivo, cota, limite=1 << 20):
    """Busca ``a * b = objetivo`` con ``a, b <= cota`` por division trial."""
    if objetivo <= 0:
        return None
    tope = min(isqrt(objetivo), cota, limite)
    for a in range(2, tope + 1):
        if objetivo % a == 0:
            b = objetivo // a
            if b <= cota:
                return a, b
    return None


def certificar_producto(cota, p):
    """Busca un par ``(u v) - (u' v') = k p`` exacto en ``[0, cota]^2``.

    Para ``(u, v) = (cota, cota)`` y ``u' v' = cota^2 - p`` (si es positivo) se
    factoriza ``cota^2 - p``; si los factores caben en el dominio, el par es
    una colision real con ``k = 1``.
    """
    amplitud = cota * cota
    k_max = multiplos_posibles(amplitud, p)
    if amplitud <= p:
        return {"amplitud": amplitud, "k_max": k_max,
                "colision_real": False, "inyectivo": True,
                "detalle": "amplitud <= p"}
    objetivo = amplitud - p
    par = _factor_par(objetivo, cota)
    if par is None:
        return {"amplitud": amplitud, "k_max": k_max,
                "colision_real": False, "inyectivo": None,
                "detalle": "no se hallo factorizacion en el dominio"}
    a, b = par
    producto_a = cota * cota
    producto_b = a * b
    delta = producto_a - producto_b
    return {
        "amplitud": amplitud,
        "k_max": k_max,
        "colision_real": delta == p and (a, b) != (cota, cota),
        "inyectivo": False,
        "k": delta // p if delta % p == 0 else None,
        "par_a": [cota, cota],
        "par_b": [a, b],
        "producto_a": producto_a,
        "producto_b": producto_b,
        "delta": delta,
        "delta_es_p": delta == p,
        "residuo_a": producto_a % p,
        "residuo_b": producto_b % p,
        "residuos_iguales": producto_a % p == producto_b % p,
        "en_dominio": all(0 <= t <= cota for t in (a, b)),
    }


# ---------------------------------------------------------------------------
# Construccion de binarios .r1cs temporales.
# ---------------------------------------------------------------------------

def _binario(p, n_wires, n_pub_out, n_pub_in, n_prv, restricciones):
    binario = {
        "p": p,
        "field_size": (p.bit_length() + 7) // 8,
        "n_wires": n_wires,
        "n_pub_out": n_pub_out,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _simbolos(nombres):
    return [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
            for i, nombre in enumerate(nombres)]


def circuito_cuadrado(p, mas_uno=False):
    constante_c = [(1, 1), (0, p - 1)] if mas_uno else [(1, 1)]
    restricciones = [
        {"A": [(2, 1)], "B": [(2, 1)], "C": constante_c},
    ]
    binario = _binario(p, 3, 1, 0, 1, restricciones)
    simbolos = _simbolos(["1", "main.z", "main.x"])
    return binario, simbolos


def circuito_producto(p):
    restricciones = [
        {"A": [(2, 1)], "B": [(3, 1)], "C": [(1, 1)]},
    ]
    binario = _binario(p, 4, 1, 0, 2, restricciones)
    simbolos = _simbolos(["1", "main.z", "main.u", "main.v"])
    return binario, simbolos


def circuito_contraejemplo(p):
    restricciones = [
        {"A": [(3, 1)], "B": [(0, 1)], "C": [(1, 1), (2, 1)]},
        {"A": [(3, 1)], "B": [(3, 1)], "C": [(4, 1)]},
    ]
    binario = _binario(p, 5, 1, 0, 3, restricciones)
    simbolos = _simbolos(["1", "main.x", "main.y", "main.s", "main.z"])
    return binario, simbolos


def testigo_cuadrado(x, p, mas_uno=False):
    return [1, (x * x + (1 if mas_uno else 0)) % p, x % p]


def testigo_producto(u, v, p):
    return [1, (u * v) % p, u % p, v % p]


def testigo_contraejemplo(x, y, p):
    s = (x + y) % p
    return [1, x % p, y % p, s, (s * s) % p]


def _escribir_temporal(binario, simbolos, dominios):
    temporal = tempfile.mkdtemp(prefix="zonotopo-ext4-")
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


def _cargar(r1cs, sym):
    with open(r1cs, "rb") as archivo:
        modelo = parsear_r1cs(archivo.read())
    with open(sym, encoding="utf-8") as archivo:
        simbolos = parsear_sym(archivo.read())
    return modelo, simbolos


def _caso_contraejemplo():
    p = P_GOLDILOCKS
    binario, simbolos = circuito_contraejemplo(p)
    dominios = {"main.x": [-1, COTA_CONTRAEJEMPLO],
                "main.y": [-1, COTA_CONTRAEJEMPLO]}
    temporal, r1cs, sym, dom = _escribir_temporal(binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos = _cargar(r1cs, sym)
        analisis = analizar_zonotopo(modelo, simbolos_leidos, dominios)
        fila = analisis["fila_zonotopo"]
        testigo = testigo_contraejemplo(0, 0, p)
        circuito = a_circuito_interno(modelo, testigo)
        return {
            "nombre": "contraejemplo_arista_interior",
            "tipo": "ZONOTOPO_EXACTO",
            "descripcion": "s = t = x + y con x, y in [-1,2]: la "
                           "enumeracion de vertices de la caja da [1,16], "
                           "el zonogono con puntos estacionarios de arista "
                           "da [0,16]",
            "p_fuente": str(p),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "dominios_declarados": {n: [str(min(v)), str(max(v))]
                                    for n, v in sorted(dominios.items())},
            "p_lin_floor": str(analisis["p_lin_floor"]),
            "max_amplitud_zonotopo": str(analisis["max_amplitud_zonotopo"]),
            "max_amplitud_caja": str(analisis["max_amplitud_caja"]),
            "p_quad_zonotopo": str(analisis["p_quad_zonotopo"]),
            "p_quad_caja": str(analisis["p_quad_caja"]),
            "fila": fila,
            "testigo": {"valido": es_valido(circuito, testigo),
                        "publico": publico(circuito, testigo)},
        }
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def _caso_cuadrado(mas_uno):
    p = P_GOLDILOCKS
    binario, simbolos = circuito_cuadrado(p, mas_uno)
    dominios = {"main.x": [0, N_DOMINIO]}
    temporal, r1cs, sym, dom = _escribir_temporal(binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos = _cargar(r1cs, sym)
        analisis = analizar_zonotopo(modelo, simbolos_leidos, dominios)
        cert = certificar_cuadrado(N_DOMINIO, p)
        testigo = testigo_cuadrado(N_DOMINIO, p, mas_uno)
        circuito = a_circuito_interno(modelo, testigo)
        p_quad = analisis["p_quad_zonotopo"]
        if p_quad <= p:
            tipo = SEGURO
        elif cert["inyectivo"]:
            tipo = FALSO_POSITIVO
        else:
            tipo = COLISION_REAL
        caso = {
            "nombre": ("cuadrado_mas_uno" if mas_uno else "cuadrado"),
            "tipo": tipo,
            "descripcion": ("circuito z = x^2%s con x in [0,2^32]: la "
                            "amplitud 2^64 supera p y p_quad_zonotopo > p, "
                            "pero la busqueda diofantica certifica 0 "
                            "colisiones (inyectivo mod p)"
                            % (" + 1" if mas_uno else "")),
            "p_fuente": str(p),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "dominios_declarados": {n: [str(min(v)), str(max(v))]
                                    for n, v in sorted(dominios.items())},
            "p_lin_floor": str(analisis["p_lin_floor"]),
            "max_amplitud_zonotopo": str(analisis["max_amplitud_zonotopo"]),
            "p_quad_zonotopo": str(p_quad),
            "p_quad_supera_p": p_quad > p,
            "completitud": cert,
            "testigo": {"valido": es_valido(circuito, testigo),
                        "publico": publico(circuito, testigo)},
        }
        if mas_uno:
            xa = N_DOMINIO
            xb = 1 << 16
            caso["par_hipotesis"] = {
                "x_a": xa, "x_b": xb,
                "residuo_a": (xa * xa + 1) % p,
                "residuo_b": (xb * xb + 1) % p,
                "colisiona": (xa * xa + 1) % p == (xb * xb + 1) % p,
                "nota": "el par x=2^32, x'=2^16 NO colisiona: difieren en 1",
            }
        return caso
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def _caso_producto():
    p = P_GOLDILOCKS
    binario, simbolos = circuito_producto(p)
    dominios = {"main.u": [0, N_DOMINIO], "main.v": [0, N_DOMINIO]}
    temporal, r1cs, sym, dom = _escribir_temporal(binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos = _cargar(r1cs, sym)
        analisis = analizar_zonotopo(modelo, simbolos_leidos, dominios)
        cert = certificar_producto(N_DOMINIO, p)
        testigo_a = testigo_producto(cert["par_a"][0], cert["par_a"][1], p)
        testigo_b = testigo_producto(cert["par_b"][0], cert["par_b"][1], p)
        circuito = a_circuito_interno(modelo, testigo_a)
        rango_a, dof_a = dimension_tangente(circuito, testigo_a)
        rango_b, dof_b = dimension_tangente(circuito, testigo_b)
        valido_a = es_valido(circuito, testigo_a)
        valido_b = es_valido(circuito, testigo_b)
        publico_a = publico(circuito, testigo_a)
        publico_b = publico(circuito, testigo_b)
        p_quad = analisis["p_quad_zonotopo"]
        if p_quad <= p:
            tipo = SEGURO
        elif cert["colision_real"]:
            tipo = COLISION_REAL
        else:
            tipo = FALSO_POSITIVO
        return {
            "nombre": "producto_colision_real",
            "tipo": tipo,
            "descripcion": "circuito z = u v con u,v in [0,2^32]: el par "
                           "(2^32,2^32) y (3,(2^32-1)/3) cumple u v - u' v' "
                           "= p exacto y comparte z = 2^32 - 1",
            "p_fuente": str(p),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "dominios_declarados": {n: [str(min(v)), str(max(v))]
                                    for n, v in sorted(dominios.items())},
            "p_lin_floor": str(analisis["p_lin_floor"]),
            "max_amplitud_zonotopo": str(analisis["max_amplitud_zonotopo"]),
            "p_quad_zonotopo": str(p_quad),
            "p_quad_supera_p": p_quad > p,
            "completitud": cert,
            "testigo_falsificador": {
                "p": str(p),
                "w_a": testigo_a,
                "w_b": testigo_b,
                "publico_a": publico_a,
                "publico_b": publico_b,
                "publicos_iguales": publico_a == publico_b,
                "ambos_validos": valido_a and valido_b,
                "testigos_distintos": testigo_a != testigo_b,
                "rango_a": rango_a,
                "dof_a": dof_a,
                "rango_b": rango_b,
                "dof_b": dof_b,
                "k_int": dof_a,
                "nota_k_int": "u y v son dos privados con una sola "
                              "restriccion: dof = 2 - 1 = 1; k_int=0 "
                              "exigiria testigos aislados (p.ej. bits)",
            },
        }
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def construir_recibo():
    casos = [
        _caso_contraejemplo(),
        _caso_cuadrado(False),
        _caso_cuadrado(True),
        _caso_producto(),
    ]
    doc = {
        "esquema": "auditoria-fp/auditor-r1cs-ext4-v1",
        "hipotesis": "H_ZK_EXT_4",
        "ley_zonotopo": (
            "Z = {(L_A(x), L_B(x))} es un zonotopo; s*t es armonica, luego "
            "los extremos estan en la frontera; en cada arista el extremo "
            "interior es lambda* = -(s1*dt + t1*ds)/(2*ds*dt) en (0,1)"),
        "ley_completitud": (
            "p_quad_zonotopo > p es necesario pero no suficiente; se decide "
            "la existencia de x != x' con f(x)-f(x') = k*p en int exacto"),
        "cuerpos": [{"nombre": nombre, "p": str(p)} for nombre, p in CUERPOS],
        "casos": casos,
    }
    doc["digest"] = sha256_canonico(
        {k: v for k, v in doc.items() if k != "digest"})
    return doc


def _verificar_contraejemplo(caso, fallos):
    etiqueta = caso["nombre"]
    fila = caso["fila"]
    zon = fila["zonotopo"]
    caja = fila["vertices_caja"]
    if (zon["min"], zon["max"]) != (0, 16):
        fallos.append("%s: el zonotopo no da [0,16]" % etiqueta)
    if (caja["min"], caja["max"]) != (1, 16):
        fallos.append("%s: la caja no da [1,16]" % etiqueta)
    if int(caso["p_quad_zonotopo"]) != 17:
        fallos.append("%s: p_quad_zonotopo distinto de 17" % etiqueta)
    if zon["n_estacionarios"] < 1:
        fallos.append("%s: no se detecta punto estacionario de arista"
                      % etiqueta)
    if not caso["testigo"]["valido"]:
        fallos.append("%s: el testigo no es valido" % etiqueta)


def _verificar_cuadrado(caso, fallos):
    etiqueta = caso["nombre"]
    p = P_GOLDILOCKS
    p_quad = int(caso["p_quad_zonotopo"])
    cert = caso["completitud"]
    if not caso["p_quad_supera_p"]:
        fallos.append("%s: p_quad no supera p" % etiqueta)
    if p_quad != max(int(caso["p_lin_floor"]),
                     int(caso["max_amplitud_zonotopo"]) + 1):
        fallos.append("%s: p_quad_zonotopo no recomputa" % etiqueta)
    if cert["inyectivo"] is not True:
        fallos.append("%s: no se certifica inyectividad" % etiqueta)
    if cert["colisiones"]:
        fallos.append("%s: aparecen colisiones inesperadas" % etiqueta)
    if caso["tipo"] != FALSO_POSITIVO:
        fallos.append("%s: el tipo no es FALSO_POSITIVO_CONSERVADOR"
                      % etiqueta)
    if "par_hipotesis" in caso:
        par = caso["par_hipotesis"]
        if par["colisiona"]:
            fallos.append("%s: el par de la hipotesis no deberia colisionar"
                          % etiqueta)
        if par["residuo_a"] == par["residuo_b"]:
            fallos.append("%s: los residuos del par coinciden" % etiqueta)
    if not caso["testigo"]["valido"]:
        fallos.append("%s: el testigo no es valido" % etiqueta)


def _verificar_producto(caso, fallos):
    etiqueta = caso["nombre"]
    p = P_GOLDILOCKS
    cert = caso["completitud"]
    if not caso["p_quad_supera_p"]:
        fallos.append("%s: p_quad no supera p" % etiqueta)
    if not cert["colision_real"]:
        fallos.append("%s: no se certifica colision real" % etiqueta)
    if cert["delta"] != p or not cert["delta_es_p"]:
        fallos.append("%s: la diferencia no es exactamente p" % etiqueta)
    if not cert["residuos_iguales"]:
        fallos.append("%s: los residuos difieren" % etiqueta)
    if not cert["en_dominio"]:
        fallos.append("%s: el par sale del dominio" % etiqueta)
    if cert["k"] != 1:
        fallos.append("%s: k distinto de 1" % etiqueta)
    if caso["tipo"] != COLISION_REAL:
        fallos.append("%s: el tipo no es COLISION_REAL_CERTIFICADA"
                      % etiqueta)
    par = caso["testigo_falsificador"]
    if not par["ambos_validos"]:
        fallos.append("%s: el par no es valido" % etiqueta)
    if not par["publicos_iguales"]:
        fallos.append("%s: los publicos difieren" % etiqueta)
    if not par["testigos_distintos"]:
        fallos.append("%s: los testigos no difieren" % etiqueta)
    if par["k_int"] != par["dof_a"]:
        fallos.append("%s: k_int no coincide con dof" % etiqueta)


def verificar_recibo(doc):
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/auditor-r1cs-ext4-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_EXT_4":
        fallos.append("hipotesis distinta")
    if doc.get("digest") != sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}):
        fallos.append("el digest no recomputa")
    for caso in doc.get("casos", []):
        try:
            tipo = caso.get("tipo")
            if tipo == "ZONOTOPO_EXACTO":
                _verificar_contraejemplo(caso, fallos)
            elif tipo in (FALSO_POSITIVO, SEGURO):
                _verificar_cuadrado(caso, fallos)
            elif tipo == COLISION_REAL:
                _verificar_producto(caso, fallos)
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
    lineas = ["zonotopo exacto y completitud diofantica  H_ZK_EXT_4",
              "  digest %s" % doc["digest"]]
    for caso in doc["casos"]:
        lineas.append("  %s  [%s]" % (caso["nombre"], caso["tipo"]))
        if caso["tipo"] == "ZONOTOPO_EXACTO":
            lineas.append("    zonotopo=[%s,%s] caja=[%s,%s] p_quad=%s"
                          % (caso["fila"]["zonotopo"]["min"],
                             caso["fila"]["zonotopo"]["max"],
                             caso["fila"]["vertices_caja"]["min"],
                             caso["fila"]["vertices_caja"]["max"],
                             caso["p_quad_zonotopo"]))
        elif caso["tipo"] == COLISION_REAL:
            c = caso["completitud"]
            lineas.append("    p_quad=%s colision=%s delta=p:%s k=%s k_int=%s"
                          % (caso["p_quad_zonotopo"], c["colision_real"],
                             c["delta_es_p"], c["k"],
                             caso["testigo_falsificador"]["k_int"]))
        else:
            lineas.append("    p_quad=%s inyectivo=%s colisiones=%d"
                          % (caso["p_quad_zonotopo"],
                             caso["completitud"]["inyectivo"],
                             len(caso["completitud"]["colisiones"])))
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="zonotopo_colision_r1cs")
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
        print("RC 0: el recibo de H_ZK_EXT_4 recomputa")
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
