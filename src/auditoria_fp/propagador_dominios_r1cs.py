"""H_ZK_EXT_2: propagacion exacta de dominios y piso bilineal sobre ``.r1cs``.

El auditor ``H_ZK_EXT_1`` acota cada forma lineal por separado y exige que
``dominios.json`` declare todos los cables.  Sobre binarios reales eso deja
dos puntos ciegos:

1. **Inferencia exacta de dominios internos.**  Muchos ``.r1cs`` solo acotan
   las entradas primarias.  Aqui se detectan restricciones booleanas exactas
   (``w (w - 1) = 0`` y ``(1 - w) w = 0``) para fijar ``w in [0, 1]`` y se
   propagan intervalos enteros exactos ``[L_j, U_j]`` por punto fijo a traves
   de combinaciones lineales definidas y de productos de intervalos
   ``[a1, a2] * [b1, b2]``, de modo que los cables intermedios omitidos en
   ``dominios.json`` quedan acotados sin relajacion heuristica.

2. **Piso bilineal.**  En una fila ``L_A(w) L_B(w) - L_C(w) = 0`` cada forma
   lineal puede caber holgadamente en ``F_p`` mientras su producto desborda
   el primo.  El piso primo verdadero incorpora la envolvente cuadratica:

       p_quad_floor = max(p_lin_floor,
                          max_k (max(L_A L_B - L_C) - min(L_A L_B - L_C)) + 1)

   Cuando ``p_lin_floor <= p < p_quad_floor`` se marca el punto ciego
   bilineal ``DESBORDE_BILINEAL``.

Todo es ``int`` puro: cero ``float``, sin reloj ni red, sin ``Fraction``.
Los artefactos ``.r1cs``/``.sym``/``dominios.json`` se escriben en un
directorio temporal fuera de ``build/`` y se borran en ``finally``.
"""

import argparse
import hashlib
import json
import os
import shutil
import sys
import tempfile

from .auditor_r1cs_externo import (CUERPOS, P_BN254, P_BLS12_381,
                                   json_canonico, residuo_simetrico,
                                   sha256_canonico)
from .r1cs import dimension_tangente, es_valido, publico
from .r1cs_binario import (a_circuito_interno, parsear_r1cs, parsear_sym,
                           serializar_r1cs, serializar_sym, validar_binario)

SEGURO = "SEGURO_EN_CUERPO"
COLAPSO = "COLAPSO_COEFICIENTE"
ENVOLVENTE = "DESBORDE_ENVOLVENTE"
BILINEAL = "DESBORDE_BILINEAL"
INCOMPLETO = "DOMINIO_INCOMPLETO"

P_GOLDILOCKS = dict(CUERPOS)["Goldilocks"]

# Caso de colision: multiplicacion 33x33 con salida declarada de 33 bits.
COLISION_N_BX = 33
COLISION_N_BY = 33
COLISION_N_Z = 33
COLISION_X = 1 << 32
COLISION_Y = 1 << 32
COLISION_Z = (1 << 32) - 1
COLISION_X_B = 1
COLISION_Y_B = (1 << 32) - 1
COLISION_Z_B = (1 << 32) - 1

# Caso control: multiplicacion 31x31 con salida de 62 bits, sin desborde.
CONTROL_N_BX = 31
CONTROL_N_BY = 31
CONTROL_N_Z = 62
CONTROL_X = 1 << 30
CONTROL_Y = 1 << 30
CONTROL_Z = 1 << 60

MAX_ITERACIONES = 10000


class DominiosInconsistente(ValueError):
    """Los intervalos propagados se contradicen."""


def _sha_archivo(ruta):
    with open(ruta, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def _floor_div(a, b):
    if b == 0:
        raise ZeroDivisionError("division entera por cero")
    return a // b


def _ceil_div(a, b):
    if b == 0:
        raise ZeroDivisionError("division entera por cero")
    return -((-a) // b)


def _forma(terminos, p):
    """Convierte ``[(wire, coef)]`` a un dict de coeficientes simetricos."""
    forma = {}
    for wire, coef in terminos:
        simetrico = residuo_simetrico(coef, p)
        if not simetrico:
            continue
        forma[wire] = forma.get(wire, 0) + simetrico
    return {wire: coef for wire, coef in forma.items() if coef}


def _es_booleana(forma_a, forma_b, forma_c):
    """Devuelve el cable ``w`` si la fila es exactamente ``w(w-1)=0``."""
    if forma_c:
        return None
    for forma, otra in ((forma_a, forma_b), (forma_b, forma_a)):
        if len(forma) == 1 and otra:
            wire, coef = next(iter(forma.items()))
            if wire == 0 or coef != 1:
                continue
            if otra == {wire: 1, 0: -1}:
                return wire
    return None


def _todos_conocidos(forma, intervalos):
    return all(wire in intervalos for wire in forma)


def _intervalo(forma, intervalos):
    """Intervalo entero exacto de ``sum coef * x`` con coeficientes simetricos."""
    bajo = alto = 0
    for wire, coef in forma.items():
        minimo, maximo = intervalos[wire]
        if coef >= 0:
            bajo += coef * minimo
            alto += coef * maximo
        else:
            bajo += coef * maximo
            alto += coef * minimo
    return bajo, alto


def _producto_intervalos(a, b):
    a1, a2 = a
    b1, b2 = b
    valores = (a1 * b1, a1 * b2, a2 * b1, a2 * b2)
    return min(valores), max(valores)


def _intersectar(intervalos, wire, bajo, alto):
    """Intersecta el intervalo del cable; devuelve ``True`` si se estrecha."""
    if bajo > alto:
        raise DominiosInconsistente(
            "el cable %d tiene cota vacia [%d, %d]" % (wire, bajo, alto))
    if wire in intervalos:
        previo_bajo, previo_alto = intervalos[wire]
        nuevo_bajo = max(previo_bajo, bajo)
        nuevo_alto = min(previo_alto, alto)
        if nuevo_bajo > nuevo_alto:
            raise DominiosInconsistente(
                "el cable %d contradice su dominio previo" % wire)
        if (nuevo_bajo, nuevo_alto) != (previo_bajo, previo_alto):
            intervalos[wire] = (nuevo_bajo, nuevo_alto)
            return True
        return False
    intervalos[wire] = (bajo, alto)
    return True


def _solver_cable(forma, cable, desplazamiento, intervalos):
    """Despeja ``forma[cable] * x = desplazamiento`` con el resto conocido."""
    coef = forma[cable]
    for wire in forma:
        if wire == cable:
            continue
        if wire not in intervalos:
            return None
    bajo, alto = desplazamiento
    if coef > 0:
        return _ceil_div(bajo, coef), _floor_div(alto, coef)
    return _ceil_div(alto, coef), _floor_div(bajo, coef)


def _propagar_lineal(forma, intervalos):
    """Propaga la igualdad ``sum coef * x = 0`` despejando cada cable."""
    cambio = False
    for cable in list(forma):
        if cable == 0:
            continue
        bajo = alto = 0
        for wire, coef in forma.items():
            if wire == cable:
                continue
            if wire not in intervalos:
                break
            minimo, maximo = intervalos[wire]
            if coef >= 0:
                bajo += coef * minimo
                alto += coef * maximo
            else:
                bajo += coef * maximo
                alto += coef * minimo
        else:
            cota = _solver_cable(forma, cable, (-alto, -bajo), intervalos)
            if cota is not None:
                cambio |= _intersectar(intervalos, cable, cota[0], cota[1])
    return cambio


def _forma_lineal(forma_a, forma_b, forma_c):
    """Reduce ``(A.w)(B.w) - C.w = 0`` a una forma lineal si es posible."""
    a_constante = all(wire == 0 for wire in forma_a)
    b_constante = all(wire == 0 for wire in forma_b)
    if b_constante:
        escala = forma_b.get(0, 0)
        forma = {}
        for wire, coef in forma_a.items():
            forma[wire] = forma.get(wire, 0) + escala * coef
        for wire, coef in forma_c.items():
            forma[wire] = forma.get(wire, 0) - coef
        return {w: c for w, c in forma.items() if c}
    if a_constante:
        escala = forma_a.get(0, 0)
        forma = {}
        for wire, coef in forma_b.items():
            forma[wire] = forma.get(wire, 0) + escala * coef
        for wire, coef in forma_c.items():
            forma[wire] = forma.get(wire, 0) - coef
        return {w: c for w, c in forma.items() if c}
    return None


def _propagar_producto(forma_a, forma_b, forma_c, intervalos):
    """Acota un cable de ``C`` usando el producto de intervalos ``A * B``."""
    if not _todos_conocidos(forma_a, intervalos):
        return False
    if not _todos_conocidos(forma_b, intervalos):
        return False
    producto = _producto_intervalos(
        _intervalo(forma_a, intervalos), _intervalo(forma_b, intervalos))
    cambio = False
    for cable in list(forma_c):
        if cable == 0:
            continue
        bajo = alto = 0
        for wire, coef in forma_c.items():
            if wire == cable:
                continue
            if wire not in intervalos:
                break
            minimo, maximo = intervalos[wire]
            if coef >= 0:
                bajo += coef * minimo
                alto += coef * maximo
            else:
                bajo += coef * maximo
                alto += coef * minimo
        else:
            cota = _solver_cable(
                forma_c, cable,
                (producto[0] - alto, producto[1] - bajo), intervalos)
            if cota is not None:
                cambio |= _intersectar(intervalos, cable, cota[0], cota[1])
    return cambio


def propagar_dominios(modelo, simbolos, dominios):
    """Punto fijo exacto de intervalos enteros sobre el ``.r1cs``.

    Devuelve ``(intervalos, informacion)`` donde ``intervalos`` mapea
    ``wire -> (L, U)`` e ``informacion`` resume que se infirio sin declarar.
    """
    p = modelo["p"]
    filas = []
    booleanas = []
    for restriccion in modelo["restricciones"]:
        forma_a = _forma(restriccion["A"], p)
        forma_b = _forma(restriccion["B"], p)
        forma_c = _forma(restriccion["C"], p)
        cable = _es_booleana(forma_a, forma_b, forma_c)
        filas.append((forma_a, forma_b, forma_c, cable is not None))
        if cable is not None:
            booleanas.append(cable)

    nombre_a_cable = {s["nombre"]: s["wire"] for s in simbolos}
    intervalos = {0: (1, 1)}
    declarados = set()
    for nombre, dominio in dominios.items():
        if not dominio:
            continue
        cable = nombre_a_cable.get(nombre)
        if cable is None or cable == 0:
            continue
        intervalos[cable] = (min(dominio), max(dominio))
        declarados.add(cable)

    cambio = True
    for cable in booleanas:
        cambio |= _intersectar(intervalos, cable, 0, 1)
    booleanas_inferidas = sorted({c for c in booleanas if c in intervalos})

    iteraciones = 0
    while cambio and iteraciones < MAX_ITERACIONES:
        cambio = False
        iteraciones += 1
        for forma_a, forma_b, forma_c, es_booleana in filas:
            if es_booleana:
                continue
            forma = _forma_lineal(forma_a, forma_b, forma_c)
            if forma is not None:
                cambio |= _propagar_lineal(forma, intervalos)
            else:
                cambio |= _propagar_producto(
                    forma_a, forma_b, forma_c, intervalos)

    nombre_por_cable = {s["wire"]: s["nombre"] for s in simbolos}
    inferidos = {}
    for cable, (bajo, alto) in sorted(intervalos.items()):
        if cable in declarados or cable == 0:
            continue
        nombre = nombre_por_cable.get(cable)
        if nombre is not None:
            inferidos[nombre] = (bajo, alto)
    informacion = {
        "iteraciones": iteraciones,
        "convergido": not cambio,
        "booleanas_inferidas": [nombre_por_cable.get(c) for c in booleanas_inferidas],
        "cables_inferidos": len(inferidos),
        "declarados": len(declarados),
    }
    return intervalos, inferidos, informacion


def analizar(modelo, intervalos):
    """Calcula ``p_lin_floor``, la envolvente por fila y ``p_quad_floor``."""
    p = modelo["p"]
    filas = []
    for restriccion in modelo["restricciones"]:
        filas.append((
            _forma(restriccion["A"], p),
            _forma(restriccion["B"], p),
            _forma(restriccion["C"], p),
        ))

    max_abs = 0
    for forma_a, forma_b, forma_c in filas:
        for forma in (forma_a, forma_b, forma_c):
            for coef in forma.values():
                if abs(coef) > max_abs:
                    max_abs = abs(coef)

    incompletas = []
    max_rango = -1
    fila_max_rango = None
    max_envolvente = -1
    fila_max_envolvente = None
    for k, (forma_a, forma_b, forma_c) in enumerate(filas):
        faltan = set()
        for campo, forma in (("A", forma_a), ("B", forma_b), ("C", forma_c)):
            for wire in forma:
                if wire not in intervalos:
                    faltan.add(wire)
        if faltan:
            incompletas.append({"restriccion": k,
                                "faltan": sorted(faltan)})
            continue
        for campo, forma in (("A", forma_a), ("B", forma_b), ("C", forma_c)):
            bajo, alto = _intervalo(forma, intervalos)
            rango = alto - bajo
            if rango > max_rango:
                max_rango = rango
                fila_max_rango = {
                    "restriccion": k, "campo": campo,
                    "cota": [str(bajo), str(alto)],
                    "rango": str(rango),
                }
        a_bajo, a_alto = _intervalo(forma_a, intervalos)
        b_bajo, b_alto = _intervalo(forma_b, intervalos)
        c_bajo, c_alto = _intervalo(forma_c, intervalos)
        prod_bajo, prod_alto = _producto_intervalos(
            (a_bajo, a_alto), (b_bajo, b_alto))
        envolvente = (prod_alto - prod_bajo) + (c_alto - c_bajo)
        if envolvente > max_envolvente:
            max_envolvente = envolvente
            fila_max_envolvente = {
                "restriccion": k,
                "producto": [str(prod_bajo), str(prod_alto)],
                "c": [str(c_bajo), str(c_alto)],
                "envolvente": str(envolvente),
            }

    completo = not incompletas
    if completo and max_rango >= 0:
        p_lin_floor = max(max_abs, max_rango) + 1
        p_quad_floor = max(p_lin_floor, max_envolvente + 1)
    else:
        p_lin_floor = None
        p_quad_floor = None
    return {
        "max_abs": max_abs,
        "max_rango_lineal": max_rango if max_rango >= 0 else None,
        "fila_max_rango_lineal": fila_max_rango,
        "max_envolvente": max_envolvente if max_envolvente >= 0 else None,
        "fila_max_envolvente": fila_max_envolvente,
        "p_lin_floor": p_lin_floor,
        "p_quad_floor": p_quad_floor,
        "dominio_completo": completo,
        "filas_incompletas": incompletas,
    }


def veredicto(resumen, p_destino):
    if not resumen["dominio_completo"]:
        return INCOMPLETO
    if resumen["max_abs"] >= p_destino:
        return COLAPSO
    if resumen["p_lin_floor"] > p_destino:
        return ENVOLVENTE
    if resumen["p_quad_floor"] > p_destino:
        return BILINEAL
    return SEGURO


# ---------------------------------------------------------------------------
# Construccion del .r1cs de multiplicacion.
# ---------------------------------------------------------------------------

def modelo_multiplicacion(n_bx, n_by, n_z, p):
    """Circuito ``z = x * y`` con ``x``/``y`` descompuestos en bits exactos.

    Cables: ``0 = 1``, ``1 = z`` (salida publica), ``2 = x`` y ``3 = y``
    (privados), ``4..4+n_bx-1`` bits de ``x`` y luego los de ``y``.  Las
    restricciones son ``x = sum 2^i bx_i``, ``y = sum 2^j by_j``, la
    booleanidad de cada bit y el producto ``x y = z``.
    """
    inicio_bx = 4
    inicio_by = inicio_bx + n_bx
    n_wires = inicio_by + n_by
    n_prv = 2 + n_bx + n_by
    restricciones = []
    restricciones.append({
        "A": [(2, 1)],
        "B": [(0, 1)],
        "C": [(inicio_bx + i, 1 << i) for i in range(n_bx)],
    })
    for i in range(n_bx):
        wire = inicio_bx + i
        restricciones.append({
            "A": [(wire, 1)],
            "B": [(wire, 1), (0, p - 1)],
            "C": [],
        })
    restricciones.append({
        "A": [(3, 1)],
        "B": [(0, 1)],
        "C": [(inicio_by + j, 1 << j) for j in range(n_by)],
    })
    for j in range(n_by):
        wire = inicio_by + j
        restricciones.append({
            "A": [(wire, 1)],
            "B": [(wire, 1), (0, p - 1)],
            "C": [],
        })
    restricciones.append({
        "A": [(2, 1)],
        "B": [(3, 1)],
        "C": [(1, 1)],
    })
    binario = {
        "p": p,
        "field_size": (p.bit_length() + 7) // 8,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_prv,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    simbolos = [
        {"id": 0, "wire": 0, "componente": 0, "nombre": "1"},
        {"id": 1, "wire": 1, "componente": 0, "nombre": "main.z"},
        {"id": 2, "wire": 2, "componente": 0, "nombre": "main.x"},
        {"id": 3, "wire": 3, "componente": 0, "nombre": "main.y"},
    ]
    for i in range(n_bx):
        simbolos.append({"id": inicio_bx + i, "wire": inicio_bx + i,
                         "componente": 0, "nombre": "main.bx[%d]" % i})
    for j in range(n_by):
        simbolos.append({"id": inicio_by + j, "wire": inicio_by + j,
                         "componente": 0, "nombre": "main.by[%d]" % j})
    return binario, simbolos


def testigo_multiplicacion(binario, x, y, z, n_bx, n_by, p):
    inicio_bx = 4
    inicio_by = inicio_bx + n_bx
    if not (0 <= x < (1 << n_bx)):
        raise ValueError("x no cabe en n_bx bits")
    if not (0 <= y < (1 << n_by)):
        raise ValueError("y no cabe en n_by bits")
    testigo = [0] * binario["n_wires"]
    testigo[0] = 1
    testigo[1] = z % p
    testigo[2] = x % p
    testigo[3] = y % p
    for i in range(n_bx):
        testigo[inicio_bx + i] = (x >> i) & 1
    for j in range(n_by):
        testigo[inicio_by + j] = (y >> j) & 1
    return testigo


def _escribir_temporal(binario, simbolos, dominios):
    temporal = tempfile.mkdtemp(prefix="propagador-ext2-")
    r1cs = os.path.join(temporal, "circuito.r1cs")
    sym = os.path.join(temporal, "circuito.sym")
    dom = os.path.join(temporal, "dominios.json")
    with open(r1cs, "wb") as f:
        f.write(serializar_r1cs(binario))
    with open(sym, "w", encoding="utf-8") as f:
        f.write(serializar_sym(simbolos))
    with open(dom, "w", encoding="utf-8") as f:
        f.write(json.dumps(dominios, indent=1, sort_keys=True,
                           ensure_ascii=False) + "\n")
    return temporal, r1cs, sym, dom


def _analizar_multiplicacion(nombre, tipo, descripcion, n_bx, n_by, n_z,
                             p, pares):
    binario, simbolos = modelo_multiplicacion(n_bx, n_by, n_z, p)
    dominios = {"main.z": [0, (1 << n_z) - 1]}
    temporal, r1cs, sym, dom = _escribir_temporal(binario, simbolos, dominios)
    try:
        with open(r1cs, "rb") as f:
            modelo = parsear_r1cs(f.read())
        with open(sym, encoding="utf-8") as f:
            simbolos_leidos = parsear_sym(f.read())
        intervalos, inferidos, informacion = propagar_dominios(
            modelo, simbolos_leidos, dominios)
        resumen = analizar(modelo, intervalos)

        testimonios = {}
        for etiqueta, (x, y, z) in pares.items():
            testigo = testigo_multiplicacion(
                modelo, x, y, z, n_bx, n_by, p)
            circuito = a_circuito_interno(modelo, testigo)
            valido = es_valido(circuito, testigo)
            if valido:
                rango, dof = dimension_tangente(circuito, testigo)
            else:
                rango, dof = None, None
            testimonios[etiqueta] = {
                "x": str(x), "y": str(y), "z": str(z),
                "testigo": testigo,
                "publico": publico(circuito, testigo),
                "valido": valido,
                "rango": rango,
                "dof": dof,
            }

        cuerpos = []
        for nombre_cuerpo, p_destino in CUERPOS:
            v = veredicto(resumen, p_destino)
            p_lin = resumen["p_lin_floor"]
            p_quad = resumen["p_quad_floor"]
            lin_le_p = p_lin is not None and p_lin <= p_destino
            quad_gt_p = p_quad is not None and p_quad > p_destino
            cuerpos.append({
                "cuerpo": nombre_cuerpo,
                "p": str(p_destino),
                "veredicto": v,
                "max_abs_ge_p": resumen["max_abs"] >= p_destino,
                "p_lin_le_p": lin_le_p,
                "p_quad_gt_p": quad_gt_p,
                "punto_ciego_bilineal": lin_le_p and quad_gt_p,
            })

        caso = {
            "nombre": nombre,
            "tipo": tipo,
            "descripcion": descripcion,
            "n_bits_x": n_bx,
            "n_bits_y": n_by,
            "n_bits_z": n_z,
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
                for nombre_dom, (bajo, alto) in sorted(inferidos.items())
            },
            "inferencia": informacion,
            "coeficientes": {"max_abs": str(resumen["max_abs"])},
            "max_rango_lineal": (str(resumen["max_rango_lineal"])
                                 if resumen["max_rango_lineal"] is not None
                                 else None),
            "fila_max_rango_lineal": resumen["fila_max_rango_lineal"],
            "max_envolvente": (str(resumen["max_envolvente"])
                               if resumen["max_envolvente"] is not None
                               else None),
            "fila_max_envolvente": resumen["fila_max_envolvente"],
            "p_lin_floor": (str(resumen["p_lin_floor"])
                            if resumen["p_lin_floor"] is not None else None),
            "p_quad_floor": (str(resumen["p_quad_floor"])
                             if resumen["p_quad_floor"] is not None else None),
            "dominio_completo": resumen["dominio_completo"],
            "cuerpos": cuerpos,
            "testigos": testimonios,
        }
        if tipo == BILINEAL:
            caso["colision"] = _colision_desde_testigos(testimonios, p)
        return caso
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def _colision_desde_testigos(testimonios, p):
    a = testimonios["a"]
    b = testimonios["b"]
    return {
        "p": str(p),
        "w_a": a["testigo"],
        "w_b": b["testigo"],
        "x_a": a["x"], "y_a": a["y"], "z_a": a["z"],
        "x_b": b["x"], "y_b": b["y"], "z_b": b["z"],
        "publico_a": a["publico"],
        "publico_b": b["publico"],
        "publicos_iguales": a["publico"] == b["publico"],
        "ambos_validos": a["valido"] and b["valido"],
        "rango_a": a["rango"], "dof_a": a["dof"],
        "rango_b": b["rango"], "dof_b": b["dof"],
        "k_int": a["dof"],
        "testigos_distintos": a["testigo"] != b["testigo"],
        "colision": (a["valido"] and b["valido"]
                     and a["publico"] == b["publico"]
                     and a["testigo"] != b["testigo"]
                     and a["dof"] == 0 and b["dof"] == 0),
    }


def caso_colision():
    pares = {
        "a": (COLISION_X, COLISION_Y, COLISION_Z),
        "b": (COLISION_X_B, COLISION_Y_B, COLISION_Z_B),
    }
    return _analizar_multiplicacion(
        "multiplicacion_33x33_punto_ciego_bilineal",
        BILINEAL,
        "multiplicacion 33x33 con salida declarada de 33 bits sobre "
        "Goldilocks: cada forma lineal cabe en F_p, pero la envolvente "
        "(2^33-1)^2+(2^33-1) desborda; los testigos (2^32,2^32) y "
        "(1,2^32-1) comparten z=2^32-1 con k_int=0",
        COLISION_N_BX, COLISION_N_BY, COLISION_N_Z,
        P_GOLDILOCKS, pares)


def caso_control():
    pares = {"a": (CONTROL_X, CONTROL_Y, CONTROL_Z)}
    return _analizar_multiplicacion(
        "control_multiplicacion_31x31_seguro",
        SEGURO,
        "multiplicacion 31x31 con salida de 62 bits sobre Goldilocks: la "
        "envolvente (2^31-1)^2+(2^62-1) no alcanza p, luego "
        "p_quad_floor < p y el veredicto es SEGURO_EN_CUERPO",
        CONTROL_N_BX, CONTROL_N_BY, CONTROL_N_Z,
        P_GOLDILOCKS, pares)


def construir_recibo():
    casos = [caso_colision(), caso_control()]
    doc = {
        "esquema": "auditoria-fp/auditor-r1cs-ext2-v1",
        "hipotesis": "H_ZK_EXT_2",
        "ley_p_quad_floor": (
            "p_quad_floor = max(p_lin_floor, max_k (max(L_A L_B - L_C) - "
            "min(L_A L_B - L_C)) + 1); si p_lin_floor <= p < p_quad_floor "
            "hay DESBORDE_BILINEAL"),
        "cuerpos": [{"nombre": nombre, "p": str(p)} for nombre, p in CUERPOS],
        "casos": casos,
    }
    doc["digest"] = sha256_canonico(
        {k: v for k, v in doc.items() if k != "digest"})
    return doc


def _verificar_caso(caso, fallos):
    etiqueta = caso.get("nombre", "caso")
    if caso.get("dominio_completo") is not True:
        fallos.append("%s: el dominio no esta completo" % etiqueta)
        return
    p_lin = int(caso["p_lin_floor"])
    p_quad = int(caso["p_quad_floor"])
    max_abs = int(caso["coeficientes"]["max_abs"])
    max_rango = int(caso["max_rango_lineal"])
    max_env = int(caso["max_envolvente"])
    if p_lin != max(max_abs, max_rango) + 1:
        fallos.append("%s: p_lin_floor no recomputa" % etiqueta)
    if p_quad != max(p_lin, max_env + 1):
        fallos.append("%s: p_quad_floor no recomputa" % etiqueta)
    if max_env < max_rango:
        fallos.append("%s: la envolvente no domina el rango lineal" % etiqueta)
    esperados = {"M31": COLAPSO, "BabyBear": COLAPSO}
    for cuerpo in caso["cuerpos"]:
        p = int(cuerpo["p"])
        esperado = veredicto({
            "dominio_completo": True,
            "max_abs": max_abs,
            "p_lin_floor": p_lin,
            "p_quad_floor": p_quad,
        }, p)
        if cuerpo["veredicto"] != esperado:
            fallos.append("%s/%s: veredicto incorrecto"
                          % (etiqueta, cuerpo["cuerpo"]))
        if cuerpo["punto_ciego_bilineal"] != (
                cuerpo["p_lin_le_p"] and cuerpo["p_quad_gt_p"]):
            fallos.append("%s/%s: la marca de punto ciego no recomputa"
                          % (etiqueta, cuerpo["cuerpo"]))
    del esperados

    if caso["tipo"] == BILINEAL:
        gold = next(c for c in caso["cuerpos"] if c["cuerpo"] == "Goldilocks")
        if gold["veredicto"] != BILINEAL:
            fallos.append("%s: Goldilocks no clasifica bilineal" % etiqueta)
        if not gold["punto_ciego_bilineal"]:
            fallos.append("%s: falta el punto ciego en Goldilocks" % etiqueta)
        if not (p_lin <= P_GOLDILOCKS < p_quad):
            fallos.append("%s: no se cumple p_lin <= p < p_quad"
                          % etiqueta)
        colision = caso.get("colision")
        if colision is None:
            fallos.append("%s: falta el bloque de colision" % etiqueta)
            return
        if not colision["ambos_validos"]:
            fallos.append("%s: el par no es valido" % etiqueta)
        if not colision["publicos_iguales"]:
            fallos.append("%s: los publicos del par difieren" % etiqueta)
        if not colision["testigos_distintos"]:
            fallos.append("%s: los testigos no son distintos" % etiqueta)
        if colision["dof_a"] != 0 or colision["dof_b"] != 0:
            fallos.append("%s: dof distinto de cero" % etiqueta)
        if colision["k_int"] != 0:
            fallos.append("%s: k_int distinto de cero" % etiqueta)
        if colision["rango_a"] != colision["rango_b"]:
            fallos.append("%s: el rango jacobiano no es invariante" % etiqueta)
        if not colision["colision"]:
            fallos.append("%s: la colision no se certifica" % etiqueta)
    elif caso["tipo"] == SEGURO:
        gold = next(c for c in caso["cuerpos"] if c["cuerpo"] == "Goldilocks")
        if gold["veredicto"] != SEGURO:
            fallos.append("%s: el control no es seguro" % etiqueta)
        if not (p_quad < P_GOLDILOCKS):
            fallos.append("%s: p_quad_floor no es menor que p" % etiqueta)
        if gold["punto_ciego_bilineal"]:
            fallos.append("%s: el control no debe tener punto ciego"
                          % etiqueta)
    else:
        fallos.append("%s: tipo desconocido" % etiqueta)


def verificar_recibo(doc):
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/auditor-r1cs-ext2-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_EXT_2":
        fallos.append("hipotesis distinta")
    if doc.get("digest") != sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}):
        fallos.append("el digest no recomputa")
    for caso in doc.get("casos", []):
        try:
            _verificar_caso(caso, fallos)
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("caso mal formado: %s" % error)
    esperado = construir_recibo()
    if json_canonico(doc) != json_canonico(esperado):
        fallos.append("el recibo no coincide con la reconstruccion "
                      "determinista")
    return fallos


def _resumen(doc):
    lineas = ["propagador de dominios y piso bilineal  H_ZK_EXT_2",
              "  digest %s" % doc["digest"]]
    for caso in doc["casos"]:
        lineas.append("  %s" % caso["nombre"])
        lineas.append("    p_lin_floor=%s  p_quad_floor=%s  inferidos=%d"
                      % (caso["p_lin_floor"], caso["p_quad_floor"],
                         caso["inferencia"]["cables_inferidos"]))
        for cuerpo in caso["cuerpos"]:
            lineas.append("    %-12s %-22s p_lin<=p=%s p_quad>p=%s"
                          % (cuerpo["cuerpo"], cuerpo["veredicto"],
                             "si" if cuerpo["p_lin_le_p"] else "no",
                             "si" if cuerpo["p_quad_gt_p"] else "no"))
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="propagador_dominios_r1cs")
    ap.add_argument("--escribir", default=None)
    ap.add_argument("--verificar", default=None)
    ap.add_argument("--formato", choices=("json", "texto"), default="texto")
    return ap


def main(argv=None):
    args = _parser().parse_args(argv)
    if args.verificar:
        with open(args.verificar, encoding="utf-8") as f:
            doc = json.load(f)
        fallos = verificar_recibo(doc)
        if fallos:
            for fallo in fallos:
                sys.stderr.write("FALLA %s\n" % fallo)
            return 1
        print("RC 0: el recibo de H_ZK_EXT_2 recomputa")
        return 0
    doc = construir_recibo()
    fallos = verificar_recibo(doc)
    if fallos:
        for fallo in fallos:
            sys.stderr.write("FALLA %s\n" % fallo)
        return 1
    if args.escribir:
        with open(args.escribir, "w", encoding="utf-8") as f:
            f.write(json.dumps(doc, indent=1, sort_keys=True,
                               ensure_ascii=False) + "\n")
        print("escrito: %s" % args.escribir)
    if args.formato == "json":
        print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False))
    else:
        print(_resumen(doc))
    return 0


if __name__ == "__main__":
    sys.exit(main())
