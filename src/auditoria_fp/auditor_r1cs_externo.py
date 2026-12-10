"""Auditor estatico de portabilidad sobre binarios ``.r1cs`` reales.

H_ZK_EXT_1 conecta la invariancia del rango del jacobiano con un criterio
entero sobre el propio archivo ``.r1cs``:

* se levantan los coeficientes de ``F_p`` a enteros simetricos en
  ``(-p/2, p/2]``;
* se calcula ``p_floor = max(max_abs_c, max_rango_fila) + 1`` usando los
  intervalos ``[L_j, U_j]`` declarados en ``dominios.json`` (el minimo y el
  maximo de cada lista);
* para cada cuerpo destino se distingue ``SEGURO_EN_CUERPO``,
  ``COLAPSO_COEFICIENTE`` y ``DESBORDE_ENVOLVENTE``.

Solo ``int``/``Fraction`` implicito por enteros, cero ``float``, sin reloj ni
red.  El lector tolera la inconsistencia ``wire2label`` del artefacto sellado
de ``zk-bench``: usa ``parsear_r1cs`` cuando el archivo es coherente y cae a
la cabecera de ``contrato_externo`` cuando no lo es.
"""

import argparse
import hashlib
import json
import os
import shutil
import struct
import sys
import tempfile
from collections import Counter

from .aritmetica import es_primo
from .circuitos_binarios import gadget_less_than3
from .contrato_externo import (ContratoInvalido, leer_cabecera_r1cs,
                               validar_dominios, validar_sym)
from .r1cs import dimension_tangente, es_valido, publico, validar_circuito
from .r1cs_binario import (FormatoR1CSInvalido, parsear_r1cs, parsear_wtns,
                           serializar_r1cs, serializar_sym,
                           validar_wtns_para_circuito)

P_BN254 = (
    21888242871839275222246405745257275088548364400416034343698204186575808495617
)
P_BLS12_381 = (
    52435875175126190479447740508185965837690552500527637822603658699938581184513
)

CUERPOS = (
    ("M31", (1 << 31) - 1),
    ("BabyBear", (1 << 31) - (1 << 27) + 1),
    ("Goldilocks", (1 << 64) - (1 << 32) + 1),
    ("BN254", P_BN254),
    ("BLS12-381", P_BLS12_381),
)

SEGURO = "SEGURO_EN_CUERPO"
COLAPSO = "COLAPSO_COEFICIENTE"
ENVOLVENTE = "DESBORDE_ENVOLVENTE"
INCOMPLETO = "DOMINIO_INCOMPLETO"


def json_canonico(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)


def sha256_canonico(obj):
    return hashlib.sha256(json_canonico(obj).encode("utf-8")).hexdigest()


def sha256_bytes(datos):
    return hashlib.sha256(datos).hexdigest()


def _sha_archivo(ruta):
    with open(ruta, "rb") as f:
        return sha256_bytes(f.read())


def residuo_simetrico(c, p):
    """Representante entero en ``(-p/2, p/2]``."""
    c %= p
    if c > p // 2:
        c -= p
    return c


def _u32(datos, pos):
    if pos + 4 > len(datos):
        raise ContratoInvalido("archivo truncado en el byte %d" % pos)
    return struct.unpack("<I", datos[pos:pos + 4])[0]


def _u64(datos, pos):
    if pos + 8 > len(datos):
        raise ContratoInvalido("archivo truncado en el byte %d" % pos)
    return struct.unpack("<Q", datos[pos:pos + 8])[0]


def _seccion(datos, tipo):
    if len(datos) < 12 or datos[:4] != b"r1cs":
        raise ContratoInvalido("no es un archivo .r1cs")
    n_secciones = _u32(datos, 8)
    pos = 12
    for _ in range(n_secciones):
        actual = _u32(datos, pos)
        pos += 4
        tamano = _u64(datos, pos)
        pos += 8
        if tamano > len(datos) - pos:
            raise ContratoInvalido("seccion %d excede el archivo" % actual)
        if actual == tipo:
            return datos[pos:pos + tamano]
        pos += tamano
    raise ContratoInvalido("falta la seccion %d" % tipo)


def _parsear_restricciones_local(seccion, cabecera):
    p = cabecera["p"]
    field_size = cabecera["field_size"]
    n_wires = cabecera["n_wires"]
    pos = 0
    restricciones = []
    for k in range(cabecera["n_constraints"]):
        restriccion = {}
        for campo in ("A", "B", "C"):
            n_terminos = _u32(seccion, pos)
            pos += 4
            if n_terminos > n_wires:
                raise ContratoInvalido(
                    "restriccion %d %s declara demasiados terminos" % (k, campo))
            terminos = []
            vistos = set()
            for _ in range(n_terminos):
                wire = _u32(seccion, pos)
                pos += 4
                if wire >= n_wires:
                    raise ContratoInvalido(
                        "restriccion %d %s: cable %d fuera de rango"
                        % (k, campo, wire))
                if wire in vistos:
                    raise ContratoInvalido(
                        "restriccion %d %s: cable %d repetido"
                        % (k, campo, wire))
                if pos + field_size > len(seccion):
                    raise ContratoInvalido("restriccion truncada")
                coef = int.from_bytes(seccion[pos:pos + field_size], "little")
                pos += field_size
                if coef >= p:
                    raise ContratoInvalido(
                        "restriccion %d %s: coeficiente no reducido"
                        % (k, campo))
                vistos.add(wire)
                if coef:
                    terminos.append((wire, coef))
            restriccion[campo] = terminos
        restricciones.append(restriccion)
    if pos != len(seccion):
        raise ContratoInvalido("seccion de restricciones con bytes sobrantes")
    return restricciones


def cargar_r1cs(ruta):
    """Carga un ``.r1cs`` real; tolera ``wire2label`` incoherente."""
    with open(ruta, "rb") as f:
        datos = f.read()
    try:
        modelo = parsear_r1cs(datos)
        modelo["tolerante"] = False
        modelo["aviso"] = None
        return modelo, datos
    except FormatoR1CSInvalido as error:
        cabecera = leer_cabecera_r1cs(datos)
        seccion = _seccion(datos, 2)
        restricciones = _parsear_restricciones_local(seccion, cabecera)
        modelo = dict(cabecera)
        modelo["restricciones"] = restricciones
        modelo["wire2label"] = None
        modelo["tolerante"] = True
        modelo["aviso"] = str(error)
        modelo["sha256"] = sha256_bytes(datos)
        return modelo, datos


def cargar_sym(ruta, n_wires):
    if not ruta:
        return []
    return validar_sym(ruta, n_wires)


def cargar_dominios(ruta, p_source, nombres_sym):
    if not ruta:
        return {}, {"claves": 0, "valores": 0,
                    "claves_presentes_en_sym": [],
                    "claves_ausentes_en_sym": []}, {}
    with open(ruta, "rb") as f:
        datos = f.read()
    doc = json.loads(datos.decode("utf-8"))
    resumen = validar_dominios(doc, p_source, nombres_sym)
    cotas = {}
    for nombre, dominio in doc.items():
        if dominio is None or not dominio:
            continue
        cotas[nombre] = (min(dominio), max(dominio))
    return doc, resumen, cotas


def _cotas_por_cable(n_wires, simbolos, cotas_por_nombre):
    cotas = {0: (1, 1)}
    for simbolo in simbolos:
        if simbolo["nombre"] in cotas_por_nombre:
            cotas[simbolo["wire"]] = cotas_por_nombre[simbolo["nombre"]]
    cotas[0] = (1, 1)
    return cotas


def _analizar_filas(modelo, cotas):
    p = modelo["p"]
    max_abs = 0
    espectro = Counter()
    max_rango = -1
    fila_max = None
    filas = []
    incompletas = []
    for k, restriccion in enumerate(modelo["restricciones"]):
        for campo in ("A", "B", "C"):
            terminos = []
            for wire, coef in restriccion[campo]:
                simetrico = residuo_simetrico(coef, p)
                if not simetrico:
                    continue
                terminos.append((wire, simetrico))
                valor = abs(simetrico)
                espectro[valor] += 1
                if valor > max_abs:
                    max_abs = valor
            bajo = alto = 0
            faltan = []
            for wire, coef in terminos:
                if wire not in cotas:
                    faltan.append(wire)
                    continue
                minimo, maximo = cotas[wire]
                if coef > 0:
                    bajo += coef * minimo
                    alto += coef * maximo
                else:
                    bajo += coef * maximo
                    alto += coef * minimo
            if faltan:
                filas.append({"restriccion": k, "campo": campo,
                              "rango": None,
                              "faltan": sorted(set(faltan))})
                incompletas.append({"restriccion": k, "campo": campo,
                                    "faltan": sorted(set(faltan))})
                continue
            rango = alto - bajo
            filas.append({"restriccion": k, "campo": campo,
                          "cota": [str(bajo), str(alto)],
                          "rango": rango,
                          "excede_p": None})
            if rango > max_rango:
                max_rango = rango
                fila_max = {"restriccion": k, "campo": campo,
                            "cota": [str(bajo), str(alto)],
                            "rango": str(rango)}
    completo = not incompletas
    p_floor = None
    if completo and max_rango >= 0:
        p_floor = max(max_abs, max_rango) + 1
    resumen = {
        "max_abs": max_abs,
        "max_rango": max_rango if max_rango >= 0 else None,
        "fila_max_rango": fila_max,
        "dominio_completo": completo,
        "filas_incompletas": incompletas,
        "p_floor": p_floor,
        "espectro": [
            {"abs": str(valor), "cuenta": espectro[valor]}
            for valor in sorted(espectro)
        ],
        "coeficientes_no_nulos": sum(espectro.values()),
    }
    return resumen, filas


def _veredicto(max_abs, max_rango, p_destino, completo):
    if not completo or max_rango is None:
        return INCOMPLETO
    if max_abs >= p_destino:
        return COLAPSO
    if max_rango >= p_destino:
        return ENVOLVENTE
    return SEGURO


def _proyectar(modelo, p_source, p_destino, testigo=None):
    n = modelo["n_wires"]
    restricciones = []
    for restriccion in modelo["restricciones"]:
        densa = {}
        for campo in ("A", "B", "C"):
            fila = [0] * n
            for wire, coef in restriccion[campo]:
                valor = residuo_simetrico(coef, p_source) % p_destino
                fila[wire] = (fila[wire] + valor) % p_destino
            densa[campo] = fila
        restricciones.append(densa)
    if testigo is None:
        witness = [0] * n
        witness[0] = 1
    else:
        witness = [valor % p_destino for valor in testigo]
        witness[0] = 1
    circuito = {
        "p": p_destino,
        "n_vars": n,
        "n_pub": 1 + modelo["n_pub_out"] + modelo["n_pub_in"],
        "restricciones": restricciones,
        "witness": witness,
    }
    validar_circuito(circuito)
    return circuito


def _bits(x, n):
    if not 0 <= x < (1 << n):
        raise ValueError("el entero no cabe en %d bits" % n)
    return [(x >> i) & 1 for i in range(n)]


def testigo_less_than(a, b, n, p):
    t = (a + (1 << n) - b) % p
    if t >= (1 << (n + 1)):
        raise ValueError("la diferencia no cabe en n + 1 bits")
    bits = _bits(t, n + 1)
    salida = 1 - bits[n]
    return [1, salida, a % p, b % p] + bits


def par_colision_binario(n, p):
    """Par ``(w, w')`` para el gadget ``LessThan(n)`` en el cuerpo ``p``."""
    a = p - 1
    b = 0
    salida = 1
    if a >= (1 << n):
        return None
    t = (a + (1 << n) - b) % p
    x2 = t + p
    if x2 >= (1 << n):
        return None
    bits_a = _bits(t, n) + [0]
    bits_b = _bits(x2, n) + [0]
    w_a = [1, salida, a, b] + bits_a
    w_b = [1, salida, a, b] + bits_b
    return w_a, w_b, {"a": a, "b": b, "out": salida,
                      "x_a": t, "x_b": x2}


def _analisis_cuerpo(modelo, resumen, p_destino, testigo=None):
    p = p_destino
    veredicto = _veredicto(resumen["max_abs"], resumen["max_rango"], p,
                           resumen["dominio_completo"])
    resultado = {
        "cuerpo": None,
        "p": str(p),
        "veredicto": veredicto,
        "max_abs_ge_p": resumen["max_abs"] >= p,
        "max_rango_ge_p": (resumen["max_rango"] is not None
                           and resumen["max_rango"] >= p),
        "p_floor": (str(resumen["p_floor"])
                    if resumen["p_floor"] is not None else None),
        "dominio_completo": resumen["dominio_completo"],
    }
    if testigo is not None:
        circuito = _proyectar(modelo, modelo["p"], p, testigo)
        witness = circuito["witness"]
        valido = es_valido(circuito, witness)
        resultado["testigo_valido"] = valido
        if valido:
            rango, dof = dimension_tangente(circuito, witness)
            resultado["rango"] = rango
            resultado["dof"] = dof
            resultado["publico"] = publico(circuito, witness)
        else:
            resultado["rango"] = None
            resultado["dof"] = None
    return resultado


def _escribir_temporal(binario, simbolos, dominios):
    temporal = tempfile.mkdtemp(prefix="auditor-hzk-ext-")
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


def _leer_caso(r1cs, sym, dom):
    modelo, datos = cargar_r1cs(r1cs)
    simbolos = cargar_sym(sym, modelo["n_wires"])
    nombres = {simbolo["nombre"] for simbolo in simbolos}
    _, resumen_dominios, cotas_nombre = cargar_dominios(
        dom, modelo["p"], nombres)
    cotas = _cotas_por_cable(modelo["n_wires"], simbolos, cotas_nombre)
    resumen, filas = _analizar_filas(modelo, cotas)
    return modelo, simbolos, resumen_dominios, resumen, filas


def _caso_colapso():
    binario, simbolos = gadget_less_than3(True, n_bits=64, p=P_BN254)
    dominios = {
        "main.out": [0, 1],
        "main.a": [0, (1 << 64) - 1],
        "main.b": [0, (1 << 64) - 1],
    }
    for i in range(65):
        dominios["main.bits[%d]" % i] = [0, 1]
    temporal, r1cs, sym, dom = _escribir_temporal(binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos, resumen_dominios, resumen, filas = _leer_caso(
            r1cs, sym, dom)
        testigo_origen = testigo_less_than(200, 5, 64, P_BN254)
        cuerpos = []
        for nombre, p in CUERPOS:
            analisis = _analisis_cuerpo(modelo, resumen, p, testigo_origen)
            analisis["cuerpo"] = nombre
            par = par_colision_binario(64, p)
            if par is None:
                analisis["par"] = None
                analisis["par_motivo"] = (
                    "no hay dos representantes de 64 bits separados por p")
            else:
                w_a, w_b, meta = par
                c_a = _proyectar(modelo, modelo["p"], p, w_a)
                c_b = _proyectar(modelo, modelo["p"], p, w_b)
                v_a = es_valido(c_a, c_a["witness"])
                v_b = es_valido(c_b, c_b["witness"])
                pub_a = publico(c_a, c_a["witness"])
                pub_b = publico(c_b, c_b["witness"])
                r_a = dimension_tangente(c_a, c_a["witness"]) if v_a else (None, None)
                r_b = dimension_tangente(c_b, c_b["witness"]) if v_b else (None, None)
                analisis["par"] = {
                    "w_a": w_a,
                    "w_b": w_b,
                    "publicos_iguales": pub_a == pub_b,
                    "publico": pub_a,
                    "ambos_validos": v_a and v_b,
                    "rango_a": r_a[0],
                    "dof_a": r_a[1],
                    "rango_b": r_b[0],
                    "dof_b": r_b[1],
                    "falso": meta["a"] >= meta["b"] and meta["out"] == 1,
                    "x_a": str(meta["x_a"]),
                    "x_b": str(meta["x_b"]),
                }
            cuerpos.append(analisis)
        return {
            "nombre": "caso1_colapso_coeficiente_lessthan64",
            "tipo": COLAPSO,
            "descripcion": (
                "LessThan(64) binario: 2^64 colapsa en Goldilocks y los "
                "primos pequenos; BN254 conserva la inyectividad"),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "n_pub": 1 + modelo["n_pub_out"] + modelo["n_pub_in"],
            "tolerante_wire2label": modelo["tolerante"],
            "aviso_wire2label": modelo["aviso"],
            "dominios_resumen": resumen_dominios,
            "coeficientes": {
                "max_abs": str(resumen["max_abs"]),
                "espectro": resumen["espectro"],
                "no_nulos": resumen["coeficientes_no_nulos"],
            },
            "dominio_completo": resumen["dominio_completo"],
            "max_rango_fila": resumen["fila_max_rango"],
            "p_floor": (str(resumen["p_floor"])
                        if resumen["p_floor"] is not None else None),
            "cuerpos": cuerpos,
        }
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def _modelo_envolvente(n_bits=63, pesos=(1, 2, 3, 4)):
    n_senales = len(pesos)
    n_wires = 2 + n_senales + n_senales * n_bits
    simbolos = [
        {"id": 0, "wire": 0, "componente": 0, "nombre": "1"},
        {"id": 1, "wire": 1, "componente": 0, "nombre": "main.t"},
    ]
    for j in range(n_senales):
        simbolos.append({"id": 2 + j, "wire": 2 + j, "componente": 0,
                         "nombre": "main.s[%d]" % j})
    inicio_bits = 2 + n_senales
    for j in range(n_senales):
        for i in range(n_bits):
            wire = inicio_bits + j * n_bits + i
            simbolos.append({"id": wire, "wire": wire, "componente": 0,
                             "nombre": "main.bits[%d][%d]" % (j, i)})
    restricciones = []
    for j in range(n_senales):
        terminos = [(2 + j, 1)]
        for i in range(n_bits):
            wire = inicio_bits + j * n_bits + i
            terminos.append((wire, -(1 << i)))
        restricciones.append({"A": [], "B": [], "C": terminos})
    for j in range(n_senales):
        for i in range(n_bits):
            wire = inicio_bits + j * n_bits + i
            restricciones.append({
                "A": [(wire, 1)],
                "B": [(wire, 1), (0, -1)],
                "C": [],
            })
    suma = [(2 + j, pesos[j]) for j in range(n_senales)] + [(1, -1)]
    restricciones.append({"A": [], "B": [], "C": suma})
    binario = {
        "p": P_BN254,
        "field_size": (P_BN254.bit_length() + 7) // 8,
        "n_wires": n_wires,
        "n_pub_out": 0,
        "n_pub_in": 1,
        "n_prv_in": n_senales + n_senales * n_bits,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    return binario, simbolos


def _testigo_envolvente(binario, valores, n_bits=63):
    n_senales = len(valores)
    inicio_bits = 2 + n_senales
    testigo = [0] * binario["n_wires"]
    testigo[0] = 1
    testigo[1] = 0
    for j, valor in enumerate(valores):
        testigo[2 + j] = valor
        for i, bit in enumerate(_bits(valor, n_bits)):
            testigo[inicio_bits + j * n_bits + i] = bit
    return testigo


def _caso_envolvente():
    pesos = (1, 2, 3, 4)
    binario, simbolos = _modelo_envolvente(pesos=pesos)
    dominios = {"main.t": [0]}
    for j in range(4):
        dominios["main.s[%d]" % j] = [0, (1 << 63) - 1]
    for j in range(4):
        for i in range(63):
            dominios["main.bits[%d][%d]" % (j, i)] = [0, 1]
    temporal, r1cs, sym, dom = _escribir_temporal(binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos, resumen_dominios, resumen, filas = _leer_caso(
            r1cs, sym, dom)
        w_a = _testigo_envolvente(modelo, [0, 0, 0, 0])
        w_b = _testigo_envolvente(
            modelo, [1, 0, 0, (1 << 62) - (1 << 30)])
        p_goldilocks = dict(CUERPOS)["Goldilocks"]
        cuerpos = []
        for nombre, p in CUERPOS:
            analisis = _analisis_cuerpo(modelo, resumen, p, w_a)
            analisis["cuerpo"] = nombre
            if any(valor >= p for valor in w_b):
                analisis["par"] = None
                analisis["par_motivo"] = (
                    "el testigo w_b tiene valores fuera de F_p")
                analisis["candidato_b_fuera_de_cuerpo"] = True
            else:
                c_b = _proyectar(modelo, modelo["p"], p, w_b)
                v_b = es_valido(c_b, c_b["witness"])
                analisis["candidato_b_valido"] = v_b
                if v_b:
                    r_b = dimension_tangente(c_b, c_b["witness"])
                    c_a = _proyectar(modelo, modelo["p"], p, w_a)
                    v_a = es_valido(c_a, c_a["witness"])
                    r_a = dimension_tangente(c_a, c_a["witness"])
                    analisis["par"] = {
                        "w_a": w_a,
                        "w_b": w_b,
                        "publicos_iguales": (publico(c_a, c_a["witness"])
                                             == publico(c_b, c_b["witness"])),
                        "publico": publico(c_a, c_a["witness"]),
                        "ambos_validos": v_a and v_b,
                        "rango_a": r_a[0],
                        "dof_a": r_a[1],
                        "rango_b": r_b[0],
                        "dof_b": r_b[1],
                        "suma_b": str(sum(
                            peso * valor for peso, valor in
                            zip(pesos, [1, 0, 0, (1 << 62) - (1 << 30)]))),
                        "p_goldilocks": str(p_goldilocks),
                    }
                else:
                    analisis["par"] = None
                    analisis["par_motivo"] = (
                        "la suma entera de w_b no es congruente con 0 modulo p")
            cuerpos.append(analisis)
        return {
            "nombre": "caso2_desborde_envolvente_4x63",
            "tipo": ENVOLVENTE,
            "descripcion": (
                "suma ponderada 1,2,3,4 de cuatro senales de 63 bits: el "
                "coeficiente mayor 2^62 es menor que Goldilocks, pero la "
                "envolvente 5*2^64-10 desborda p"),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "n_pub": 1 + modelo["n_pub_out"] + modelo["n_pub_in"],
            "tolerante_wire2label": modelo["tolerante"],
            "aviso_wire2label": modelo["aviso"],
            "dominios_resumen": resumen_dominios,
            "coeficientes": {
                "max_abs": str(resumen["max_abs"]),
                "espectro": resumen["espectro"],
                "no_nulos": resumen["coeficientes_no_nulos"],
            },
            "dominio_completo": resumen["dominio_completo"],
            "max_rango_fila": resumen["fila_max_rango"],
            "p_floor": (str(resumen["p_floor"])
                        if resumen["p_floor"] is not None else None),
            "cuerpos": cuerpos,
        }
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def construir_recibo():
    casos = [_caso_colapso(), _caso_envolvente()]
    doc = {
        "esquema": "auditoria-fp/auditor-r1cs-externo-v1",
        "hipotesis": "H_ZK_EXT_1",
        "ley_p_floor": (
            "p_floor = max(max_abs_coeficiente, max_rango_fila) + 1; "
            "el rango del jacobiano no decide la portabilidad"),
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
    max_abs = int(caso["coeficientes"]["max_abs"])
    max_rango = int(caso["max_rango_fila"]["rango"])
    p_floor = int(caso["p_floor"])
    if p_floor != max(max_abs, max_rango) + 1:
        fallos.append("%s: p_floor no recomputa" % etiqueta)
    for cuerpo in caso["cuerpos"]:
        p = int(cuerpo["p"])
        esperado = _veredicto(max_abs, max_rango, p, True)
        if cuerpo["veredicto"] != esperado:
            fallos.append("%s/%s: veredicto incorrecto"
                          % (etiqueta, cuerpo["cuerpo"]))
        if cuerpo.get("par") is not None:
            par = cuerpo["par"]
            if not par.get("ambos_validos"):
                fallos.append("%s/%s: el par no es valido"
                              % (etiqueta, cuerpo["cuerpo"]))
            if not par.get("publicos_iguales"):
                fallos.append("%s/%s: los publicos del par difieren"
                              % (etiqueta, cuerpo["cuerpo"]))
            if par.get("dof_a") != 0 or par.get("dof_b") != 0:
                fallos.append("%s/%s: dof distinto de cero"
                              % (etiqueta, cuerpo["cuerpo"]))
    if caso.get("tipo") == ENVOLVENTE:
        gold = next(c for c in caso["cuerpos"] if c["cuerpo"] == "Goldilocks")
        if gold["veredicto"] != ENVOLVENTE:
            fallos.append("%s: Goldilocks no clasifica como envolvente"
                          % etiqueta)
        if gold.get("par") is None:
            fallos.append("%s: falta el par de Goldilocks" % etiqueta)


def verificar_recibo(doc):
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/auditor-r1cs-externo-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_EXT_1":
        fallos.append("hipotesis distinta")
    if doc.get("digest") != sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}):
        fallos.append("el digest no recomputa")
    esperado = construir_recibo()
    if json_canonico(doc) != json_canonico(esperado):
        fallos.append("el recibo no coincide con la reconstruccion determinista")
    for caso in doc.get("casos", []):
        try:
            _verificar_caso(caso, fallos)
        except (KeyError, TypeError, ValueError) as error:
            fallos.append("caso mal formado: %s" % error)
    return fallos


def _cargar_testigo(ruta, modelo):
    if not ruta:
        return None
    with open(ruta, "rb") as f:
        datos = f.read()
    if datos[:4] == b"wtns":
        wtns = parsear_wtns(datos)
        validar_wtns_para_circuito(wtns, modelo)
        return wtns["witness"]
    testigo = json.loads(datos.decode("utf-8"))
    if not isinstance(testigo, list) or len(testigo) != modelo["n_wires"]:
        raise ContratoInvalido("el testigo JSON no tiene n_wires valores")
    for valor in testigo:
        if isinstance(valor, bool) or not isinstance(valor, int):
            raise ContratoInvalido("el testigo JSON contiene un no entero")
        if not 0 <= valor < modelo["p"]:
            raise ContratoInvalido("el testigo JSON sale de F_p")
    return testigo


def analizar_externo(ruta_r1cs, ruta_sym=None, ruta_dominios=None,
                     ruta_testigo=None):
    modelo, datos = cargar_r1cs(ruta_r1cs)
    if ruta_dominios and not ruta_sym:
        raise ContratoInvalido("--dominios exige --sym para mapear nombres")
    simbolos = cargar_sym(ruta_sym, modelo["n_wires"])
    nombres = {simbolo["nombre"] for simbolo in simbolos}
    _, resumen_dominios, cotas_nombre = cargar_dominios(
        ruta_dominios, modelo["p"], nombres)
    cotas = _cotas_por_cable(modelo["n_wires"], simbolos, cotas_nombre)
    resumen, filas = _analizar_filas(modelo, cotas)
    testigo = _cargar_testigo(ruta_testigo, modelo)
    cuerpos = []
    for nombre, p in CUERPOS:
        analisis = _analisis_cuerpo(modelo, resumen, p, testigo)
        analisis["cuerpo"] = nombre
        cuerpos.append(analisis)
    return {
        "esquema": "auditoria-fp/auditor-r1cs-externo-analisis-v1",
        "r1cs_sha256": modelo.get("sha256", sha256_bytes(datos)),
        "sym_sha256": _sha_archivo(ruta_sym) if ruta_sym else None,
        "dominios_sha256": (_sha_archivo(ruta_dominios)
                            if ruta_dominios else None),
        "primo_origen": str(modelo["p"]),
        "n_wires": modelo["n_wires"],
        "n_constraints": modelo["n_constraints"],
        "n_pub": 1 + modelo["n_pub_out"] + modelo["n_pub_in"],
        "tolerante_wire2label": modelo["tolerante"],
        "aviso_wire2label": modelo["aviso"],
        "dominios_resumen": resumen_dominios,
        "coeficientes": {
            "max_abs": str(resumen["max_abs"]),
            "espectro": resumen["espectro"],
            "no_nulos": resumen["coeficientes_no_nulos"],
        },
        "dominio_completo": resumen["dominio_completo"],
        "filas_incompletas": resumen["filas_incompletas"],
        "max_rango_fila": resumen["fila_max_rango"],
        "p_floor": (str(resumen["p_floor"])
                    if resumen["p_floor"] is not None else None),
        "cuerpos": cuerpos,
    }


def _resumen(doc):
    lineas = ["auditor .r1cs externo  H_ZK_EXT_1",
              "  digest %s" % doc["digest"]]
    for caso in doc["casos"]:
        lineas.append("  %s" % caso["nombre"])
        lineas.append("    max_abs=%s  max_rango=%s  p_floor=%s"
                      % (caso["coeficientes"]["max_abs"],
                         caso["max_rango_fila"]["rango"],
                         caso["p_floor"]))
        for cuerpo in caso["cuerpos"]:
            lineas.append("    %-12s %-22s p_floor=%s"
                          % (cuerpo["cuerpo"], cuerpo["veredicto"],
                             cuerpo["p_floor"]))
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="auditor_r1cs_externo")
    ap.add_argument("--r1cs", default=None)
    ap.add_argument("--sym", default=None)
    ap.add_argument("--dominios", default=None)
    ap.add_argument("--testigo", default=None)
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
        print("RC 0: el recibo de auditor .r1cs externo recomputa")
        return 0
    if args.r1cs:
        try:
            doc = analizar_externo(args.r1cs, args.sym, args.dominios,
                                   args.testigo)
        except (OSError, ValueError) as error:
            sys.stderr.write("entrada invalida: %s\n" % error)
            return 2
        if args.formato == "json":
            print(json.dumps(doc, indent=1, sort_keys=True,
                             ensure_ascii=False))
        else:
            print("r1cs %s  p=%s  n_wires=%d  p_floor=%s"
                  % (doc["r1cs_sha256"][:16], doc["primo_origen"],
                     doc["n_wires"], doc["p_floor"]))
            for cuerpo in doc["cuerpos"]:
                print("  %-12s %s" % (cuerpo["cuerpo"],
                                      cuerpo["veredicto"]))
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
