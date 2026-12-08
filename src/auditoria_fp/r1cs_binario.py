"""Puente binario iden3 ``.r1cs`` v1 y mapa de senales ``.sym`` (H_ZK_10).

El formato que se implementa aqui es el estandar de la industria publicado
por iden3 y usado por Circom/snarkjs:

* cabecera: ``r1cs`` (4 bytes), version ``1`` (uint32 LE), numero de
  secciones (uint32 LE);
* directorio: por seccion, tipo (uint32 LE) y tamano (uint64 LE);
* seccion ``1`` (header): ``field_size`` (uint32 LE), primo en
  ``field_size`` bytes little-endian, ``nWires``, ``nPubOut``, ``nPubIn``,
  ``nPrvIn``, ``nLabels`` (uint64 LE) y ``nConstraints`` (uint32 LE);
* seccion ``2`` (constraints): combinaciones lineales dispersas ``A``, ``B``
  y ``C``; cada una con su numero de terminos (uint32 LE) y pares
  ``(wire_id uint32 LE, coeficiente field_size bytes LE)``;
* seccion ``3`` (wire2label): ``nWires`` (uint64 LE) y un ``label_id``
  (uint64 LE) por cable.

Todo se lee con ``int`` y ``struct``; no hay ``float``, red ni reloj. El
parser es estricto: rechaza magic o version incorrectos, truncamientos,
tamanos de seccion incoherentes, cables fuera de rango, coeficientes no
reducidos, terminos repetidos y bytes sobrantes. El serializador es
determinista y reconstruye exactamente los mismos bytes.
"""

import hashlib
import struct
from fractions import Fraction

from .aritmetica import es_primo

MAGIC = b"r1cs"
VERSION = 1
SECCION_CABECERA = 1
SECCION_RESTRICCIONES = 2
SECCION_WIRE2LABEL = 3
SECCIONES_ADMITIDAS = (SECCION_CABECERA, SECCION_RESTRICCIONES,
                       SECCION_WIRE2LABEL)
BYTES_CABECERA_FIJA = 32
MAX_SECCIONES = 16
MAX_FIELD_SIZE = 256


class FormatoR1CSInvalido(ValueError):
    """El archivo no cumple el formato iden3 ``.r1cs`` v1."""


def _leer_uint(datos, pos, ancho):
    if pos + ancho > len(datos):
        raise FormatoR1CSInvalido("archivo truncado en el byte %d" % pos)
    return int.from_bytes(datos[pos:pos + ancho], "little")


def _leer_u32(datos, pos):
    return _leer_uint(datos, pos, 4)


def _leer_u64(datos, pos):
    return _leer_uint(datos, pos, 8)


def _campo(datos, pos, field_size):
    if pos + field_size > len(datos):
        raise FormatoR1CSInvalido(
            "elemento de campo truncado en el byte %d" % pos)
    return int.from_bytes(datos[pos:pos + field_size], "little")


def _verificar_primo(p, que="p"):
    if not isinstance(p, int) or isinstance(p, bool) or p < 2:
        raise FormatoR1CSInvalido("%s no es un entero mayor que 1" % que)
    if p % 2 == 0:
        raise FormatoR1CSInvalido("%s debe ser impar" % que)
    if not es_primo(p):
        raise FormatoR1CSInvalido("%s no es primo" % que)


def _validar_field_size(p, field_size):
    if not isinstance(field_size, int) or isinstance(field_size, bool):
        raise FormatoR1CSInvalido("field_size invalido")
    if not 1 <= field_size <= MAX_FIELD_SIZE:
        raise FormatoR1CSInvalido("field_size fuera de rango")
    if p >= 1 << (8 * field_size):
        raise FormatoR1CSInvalido("el primo no cabe en field_size bytes")
    if p < 1 << (8 * (field_size - 1)):
        raise FormatoR1CSInvalido(
            "field_size tiene bytes iniciales nulos")


def _parsear_cabecera(datos):
    n8 = _leer_u32(datos, 0)
    if not 1 <= n8 <= MAX_FIELD_SIZE:
        raise FormatoR1CSInvalido("field_size fuera de rango")
    if len(datos) != BYTES_CABECERA_FIJA + n8:
        raise FormatoR1CSInvalido(
            "la seccion de cabecera tiene un tamano inesperado")
    p = _campo(datos, 4, n8)
    _verificar_primo(p)
    _validar_field_size(p, n8)
    pos = 4 + n8
    n_wires = _leer_u32(datos, pos)
    pos += 4
    n_pub_out = _leer_u32(datos, pos)
    pos += 4
    n_pub_in = _leer_u32(datos, pos)
    pos += 4
    n_prv_in = _leer_u32(datos, pos)
    pos += 4
    n_labels = _leer_u64(datos, pos)
    pos += 8
    n_constraints = _leer_u32(datos, pos)
    pos += 4
    if pos != len(datos):
        raise FormatoR1CSInvalido("cabecera con bytes sobrantes")
    if n_wires < 1:
        raise FormatoR1CSInvalido("nWires debe incluir el cable constante")
    publicos = 1 + n_pub_out + n_pub_in
    if publicos + n_prv_in > n_wires:
        raise FormatoR1CSInvalido(
            "la descomposicion de cables excede nWires")
    if n_labels > n_wires:
        raise FormatoR1CSInvalido("nLabels no puede superar nWires")
    return {
        "field_size": n8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": n_pub_out,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_labels": n_labels,
        "n_constraints": n_constraints,
    }


def _parsear_combinacion(datos, pos, field_size, n_wires, p, etiqueta):
    n_terminos = _leer_u32(datos, pos)
    pos += 4
    if n_terminos > n_wires:
        raise FormatoR1CSInvalido(
            "%s declara mas terminos que cables" % etiqueta)
    terminos = []
    vistos = set()
    for _ in range(n_terminos):
        wire = _leer_u32(datos, pos)
        pos += 4
        coef = _campo(datos, pos, field_size)
        pos += field_size
        if wire >= n_wires:
            raise FormatoR1CSInvalido(
                "%s referencia el cable %d fuera de rango" % (etiqueta, wire))
        if wire in vistos:
            raise FormatoR1CSInvalido(
                "%s repite el cable %d" % (etiqueta, wire))
        if coef >= p:
            raise FormatoR1CSInvalido(
                "%s tiene un coeficiente no reducido" % etiqueta)
        vistos.add(wire)
        if coef:
            terminos.append((wire, coef))
    return terminos, pos


def _parsear_restricciones(datos, cabecera):
    p = cabecera["p"]
    field_size = cabecera["field_size"]
    n_wires = cabecera["n_wires"]
    pos = 0
    restricciones = []
    for k in range(cabecera["n_constraints"]):
        restriccion = {}
        for campo in ("A", "B", "C"):
            terminos, pos = _parsear_combinacion(
                datos, pos, field_size, n_wires, p, "restriccion %d %s"
                % (k, campo))
            restriccion[campo] = terminos
        restricciones.append(restriccion)
    if pos != len(datos):
        raise FormatoR1CSInvalido("seccion de restricciones con bytes sobrantes")
    return restricciones


def _parsear_wire2label(datos, cabecera):
    n_wires = _leer_u64(datos, 0)
    if n_wires != cabecera["n_wires"]:
        raise FormatoR1CSInvalido(
            "wire2label declara %d cables y la cabecera %d"
            % (n_wires, cabecera["n_wires"]))
    pos = 8
    etiquetas = []
    for _ in range(n_wires):
        etiqueta = _leer_u64(datos, pos)
        pos += 8
        if etiqueta >= cabecera["n_labels"]:
            raise FormatoR1CSInvalido(
                "label_id %d fuera de nLabels" % etiqueta)
        etiquetas.append(etiqueta)
    if pos != len(datos):
        raise FormatoR1CSInvalido("wire2label con bytes sobrantes")
    return etiquetas


def parsear_r1cs(datos):
    """Parsea bytes ``iden3 .r1cs`` v1 y devuelve el modelo disperso."""
    if not isinstance(datos, (bytes, bytearray)):
        raise FormatoR1CSInvalido("se esperaban bytes")
    datos = bytes(datos)
    if len(datos) < 12:
        raise FormatoR1CSInvalido("archivo demasiado corto")
    if datos[:4] != MAGIC:
        raise FormatoR1CSInvalido("magic distinto de b'r1cs'")
    version = _leer_u32(datos, 4)
    if version != VERSION:
        raise FormatoR1CSInvalido("version no soportada: %d" % version)
    n_secciones = _leer_u32(datos, 8)
    if not 1 <= n_secciones <= MAX_SECCIONES:
        raise FormatoR1CSInvalido("numero de secciones fuera de rango")
    pos = 12
    directorio = {}
    for _ in range(n_secciones):
        tipo = _leer_u32(datos, pos)
        pos += 4
        tamano = _leer_u64(datos, pos)
        pos += 8
        if tipo not in SECCIONES_ADMITIDAS:
            raise FormatoR1CSInvalido("tipo de seccion desconocido: %d" % tipo)
        if tipo in directorio:
            raise FormatoR1CSInvalido("seccion %d repetida" % tipo)
        if tamano > len(datos) - pos:
            raise FormatoR1CSInvalido("la seccion %d excede el archivo" % tipo)
        directorio[tipo] = (pos, tamano)
        pos += tamano
    if pos != len(datos):
        raise FormatoR1CSInvalido("bytes sobrantes tras las secciones")
    if SECCION_CABECERA not in directorio:
        raise FormatoR1CSInvalido("falta la seccion de cabecera")
    if SECCION_RESTRICCIONES not in directorio:
        raise FormatoR1CSInvalido("falta la seccion de restricciones")
    inicio, tamano = directorio[SECCION_CABECERA]
    cabecera = _parsear_cabecera(datos[inicio:inicio + tamano])
    inicio, tamano = directorio[SECCION_RESTRICCIONES]
    restricciones = _parsear_restricciones(
        datos[inicio:inicio + tamano], cabecera)
    if SECCION_WIRE2LABEL in directorio:
        inicio, tamano = directorio[SECCION_WIRE2LABEL]
        etiquetas = _parsear_wire2label(
            datos[inicio:inicio + tamano], cabecera)
    else:
        etiquetas = None
    resultado = dict(cabecera)
    resultado["version"] = VERSION
    resultado["restricciones"] = restricciones
    resultado["wire2label"] = etiquetas
    resultado["bytes"] = len(datos)
    resultado["sha256"] = hashlib.sha256(datos).hexdigest()
    return resultado


def _combinacion_a_bytes(terminos, field_size, p, n_wires, etiqueta):
    limpios = []
    vistos = set()
    for wire, coef in terminos:
        if not isinstance(wire, int) or isinstance(wire, bool):
            raise FormatoR1CSInvalido("%s: cable invalido" % etiqueta)
        if not 0 <= wire < n_wires:
            raise FormatoR1CSInvalido("%s: cable %d fuera de rango"
                                      % (etiqueta, wire))
        if wire in vistos:
            raise FormatoR1CSInvalido("%s: cable %d repetido"
                                      % (etiqueta, wire))
        vistos.add(wire)
        if not isinstance(coef, int) or isinstance(coef, bool):
            raise FormatoR1CSInvalido("%s: coeficiente invalido" % etiqueta)
        coef %= p
        if coef:
            limpios.append((wire, coef))
    limpios.sort()
    partes = [struct.pack("<I", len(limpios))]
    for wire, coef in limpios:
        partes.append(struct.pack("<I", wire))
        partes.append(coef.to_bytes(field_size, "little"))
    return b"".join(partes)


def validar_binario(binario):
    """Valida un modelo disperso listo para serializar."""
    if not isinstance(binario, dict):
        raise FormatoR1CSInvalido("el circuito binario no es un objeto")
    p = binario.get("p")
    _verificar_primo(p)
    field_size = binario.get("field_size")
    _validar_field_size(p, field_size)
    n_wires = binario.get("n_wires")
    if not isinstance(n_wires, int) or isinstance(n_wires, bool) or n_wires < 1:
        raise FormatoR1CSInvalido("n_wires invalido")
    cuentas = {}
    for clave in ("n_pub_out", "n_pub_in", "n_prv_in", "n_constraints"):
        valor = binario.get(clave)
        if not isinstance(valor, int) or isinstance(valor, bool) or valor < 0:
            raise FormatoR1CSInvalido("%s invalido" % clave)
        cuentas[clave] = valor
    if 1 + cuentas["n_pub_out"] + cuentas["n_pub_in"] + cuentas["n_prv_in"] > n_wires:
        raise FormatoR1CSInvalido("la descomposicion de cables excede nWires")
    n_labels = binario.get("n_labels")
    if not isinstance(n_labels, int) or isinstance(n_labels, bool):
        raise FormatoR1CSInvalido("n_labels invalido")
    if not 0 < n_labels <= n_wires:
        raise FormatoR1CSInvalido("n_labels fuera de rango")
    restricciones = binario.get("restricciones")
    if not isinstance(restricciones, list):
        raise FormatoR1CSInvalido("restricciones invalidas")
    if len(restricciones) != cuentas["n_constraints"]:
        raise FormatoR1CSInvalido("n_constraints no coincide con la lista")
    for k, restriccion in enumerate(restricciones):
        if not isinstance(restriccion, dict):
            raise FormatoR1CSInvalido("restriccion %d invalida" % k)
        for campo in ("A", "B", "C"):
            terminos = restriccion.get(campo)
            if not isinstance(terminos, list):
                raise FormatoR1CSInvalido(
                    "restriccion %d campo %s invalido" % (k, campo))
            _combinacion_a_bytes(
                terminos, field_size, p, n_wires,
                "restriccion %d %s" % (k, campo))
    etiquetas = binario.get("wire2label")
    if etiquetas is not None:
        if not isinstance(etiquetas, list) or len(etiquetas) != n_wires:
            raise FormatoR1CSInvalido("wire2label invalido")
        for etiqueta in etiquetas:
            if (not isinstance(etiqueta, int) or isinstance(etiqueta, bool)
                    or not 0 <= etiqueta < n_labels):
                raise FormatoR1CSInvalido("label_id fuera de rango")
    return True


def serializar_r1cs(binario):
    """Serializa un modelo disperso a bytes ``.r1cs`` v1 deterministas."""
    validar_binario(binario)
    p = binario["p"]
    field_size = binario["field_size"]
    n_wires = binario["n_wires"]
    cabecera = b"".join([
        struct.pack("<I", field_size),
        p.to_bytes(field_size, "little"),
        struct.pack("<I", n_wires),
        struct.pack("<I", binario["n_pub_out"]),
        struct.pack("<I", binario["n_pub_in"]),
        struct.pack("<I", binario["n_prv_in"]),
        struct.pack("<Q", binario["n_labels"]),
        struct.pack("<I", binario["n_constraints"]),
    ])
    cuerpo = []
    for k, restriccion in enumerate(binario["restricciones"]):
        for campo in ("A", "B", "C"):
            cuerpo.append(_combinacion_a_bytes(
                restriccion[campo], field_size, p, n_wires,
                "restriccion %d %s" % (k, campo)))
    restricciones = b"".join(cuerpo)
    etiquetas = binario.get("wire2label")
    if etiquetas is None:
        etiquetas = list(range(n_wires))
    wire2label = struct.pack("<Q", n_wires) + b"".join(
        struct.pack("<Q", etiqueta) for etiqueta in etiquetas)
    secciones = ((SECCION_CABECERA, cabecera),
                 (SECCION_RESTRICCIONES, restricciones),
                 (SECCION_WIRE2LABEL, wire2label))
    partes = [MAGIC, struct.pack("<I", VERSION),
              struct.pack("<I", len(secciones))]
    for tipo, datos in secciones:
        partes.append(struct.pack("<I", tipo))
        partes.append(struct.pack("<Q", len(datos)))
        partes.append(datos)
    return b"".join(partes)


def _entero(texto, que):
    try:
        valor = int(texto, 10)
    except (TypeError, ValueError):
        raise FormatoR1CSInvalido("%s no es entero decimal" % que)
    if valor < 0:
        raise FormatoR1CSInvalido("%s es negativo" % que)
    return valor


def parsear_sym(texto):
    """Parsea un ``.sym``: lineas ``labelId,wireId,componentId,nombre``."""
    if not isinstance(texto, str):
        raise FormatoR1CSInvalido("se esperaba texto .sym")
    simbolos = []
    etiquetas = set()
    cables = set()
    for numero, linea in enumerate(texto.splitlines(), start=1):
        limpia = linea.strip()
        if not limpia or limpia.startswith("#"):
            continue
        partes = [parte.strip() for parte in limpia.split(",")]
        if len(partes) != 4:
            raise FormatoR1CSInvalido(
                "linea %d del .sym no tiene 4 campos" % numero)
        etiqueta = _entero(partes[0], "labelId")
        wire = _entero(partes[1], "wireId")
        componente = _entero(partes[2], "componentId")
        nombre = partes[3]
        if not nombre:
            raise FormatoR1CSInvalido("linea %d sin nombre" % numero)
        if etiqueta in etiquetas:
            raise FormatoR1CSInvalido(
                "labelId %d repetido en el .sym" % etiqueta)
        if wire in cables:
            raise FormatoR1CSInvalido(
                "wireId %d repetido en el .sym" % wire)
        etiquetas.add(etiqueta)
        cables.add(wire)
        simbolos.append({"id": etiqueta, "wire": wire,
                         "componente": componente, "nombre": nombre})
    simbolos.sort(key=lambda s: s["id"])
    return simbolos


def serializar_sym(simbolos):
    """Serializa el mapa de senales de forma determinista."""
    if not isinstance(simbolos, list):
        raise FormatoR1CSInvalido("simbolos invalidos")
    vistos_id = set()
    vistos_wire = set()
    lineas = ["# .sym generado por auditoria-circuitos-fp"]
    for simbolo in sorted(simbolos, key=lambda s: s["id"]):
        if not isinstance(simbolo, dict):
            raise FormatoR1CSInvalido("simbolo invalido")
        etiqueta = simbolo.get("id")
        wire = simbolo.get("wire")
        componente = simbolo.get("componente")
        nombre = simbolo.get("nombre")
        for valor in (etiqueta, wire, componente):
            if not isinstance(valor, int) or isinstance(valor, bool) or valor < 0:
                raise FormatoR1CSInvalido("campo numerico invalido")
        if not isinstance(nombre, str) or not nombre or "," in nombre:
            raise FormatoR1CSInvalido("nombre de senal invalido")
        if etiqueta in vistos_id or wire in vistos_wire:
            raise FormatoR1CSInvalido("label o cable repetido")
        vistos_id.add(etiqueta)
        vistos_wire.add(wire)
        lineas.append("%d,%d,%d,%s" % (etiqueta, wire, componente, nombre))
    return "\n".join(lineas) + "\n"


def a_circuito_interno(binario, witness=None):
    """Convierte el modelo disperso al R1CS denso de ``r1cs.py``.

    El cable 0 es la constante fijada a 1. Los cables publicos son la
    constante, las salidas publicas y las entradas publicas, en ese orden;
    ``n_pub = 1 + n_pub_out + n_pub_in``.
    """
    validar_binario(binario)
    p = binario["p"]
    n = binario["n_wires"]
    n_pub = 1 + binario["n_pub_out"] + binario["n_pub_in"]
    restricciones = []
    for k, restriccion in enumerate(binario["restricciones"]):
        densa = {}
        for campo in ("A", "B", "C"):
            fila = [0] * n
            for wire, coef in restriccion[campo]:
                if not 0 <= wire < n:
                    raise FormatoR1CSInvalido(
                        "restriccion %d campo %s: cable fuera de rango"
                        % (k, campo))
                fila[wire] = coef % p
            densa[campo] = fila
        restricciones.append(densa)
    if witness is None:
        witness = [0] * n
        witness[0] = 1
    else:
        witness = list(witness)
    if len(witness) != n:
        raise FormatoR1CSInvalido(
            "el testigo tiene %d valores y el circuito %d cables"
            % (len(witness), n))
    for valor in witness:
        if not isinstance(valor, int) or isinstance(valor, bool):
            raise FormatoR1CSInvalido("el testigo contiene un valor no entero")
        if not 0 <= valor < p:
            raise FormatoR1CSInvalido("el testigo tiene un valor fuera de F_p")
    if witness[0] % p != 1:
        raise FormatoR1CSInvalido("el cable constante debe valer 1")
    return {
        "p": p,
        "n_vars": n,
        "n_pub": n_pub,
        "restricciones": restricciones,
        "witness": witness,
    }


WTNS_MAGIC = b"wtns"
WTNS_VERSION = 2
SECCION_WTNS_CABECERA = 1
SECCION_WTNS_DATOS = 2
SECCIONES_WTNS_ADMITIDAS = (SECCION_WTNS_CABECERA, SECCION_WTNS_DATOS)


class FormatoWtnsInvalido(ValueError):
    """El archivo no cumple el formato iden3 ``.wtns`` v2."""


def _parsear_cabecera_wtns(datos):
    if len(datos) < 4:
        raise FormatoWtnsInvalido("cabecera .wtns truncada")
    field_size = _leer_u32(datos, 0)
    if not 1 <= field_size <= MAX_FIELD_SIZE:
        raise FormatoWtnsInvalido("field_size fuera de rango")
    if len(datos) != 4 + field_size + 4:
        raise FormatoWtnsInvalido(
            "la seccion de cabecera .wtns tiene un tamano inesperado")
    p = _campo(datos, 4, field_size)
    _verificar_primo(p, "el primo del .wtns")
    _validar_field_size(p, field_size)
    n_witness = _leer_u32(datos, 4 + field_size)
    if n_witness < 1:
        raise FormatoWtnsInvalido("nWitness debe incluir la constante")
    return field_size, p, n_witness


def _parsear_wtns(datos):
    """Implementacion interna; normaliza errores a ``FormatoWtnsInvalido``."""
    if not isinstance(datos, (bytes, bytearray)):
        raise FormatoWtnsInvalido("se esperaban bytes")
    datos = bytes(datos)
    if len(datos) < 12:
        raise FormatoWtnsInvalido("archivo demasiado corto")
    if datos[:4] != WTNS_MAGIC:
        raise FormatoWtnsInvalido("magic distinto de b'wtns'")
    version = _leer_u32(datos, 4)
    if version != WTNS_VERSION:
        raise FormatoWtnsInvalido("version no soportada: %d" % version)
    n_secciones = _leer_u32(datos, 8)
    if not 1 <= n_secciones <= MAX_SECCIONES:
        raise FormatoWtnsInvalido("numero de secciones fuera de rango")
    pos = 12
    directorio = {}
    for _ in range(n_secciones):
        tipo = _leer_u32(datos, pos)
        pos += 4
        tamano = _leer_u64(datos, pos)
        pos += 8
        if tipo not in SECCIONES_WTNS_ADMITIDAS:
            raise FormatoWtnsInvalido("tipo de seccion desconocido: %d" % tipo)
        if tipo in directorio:
            raise FormatoWtnsInvalido("seccion %d repetida" % tipo)
        if tamano > len(datos) - pos:
            raise FormatoWtnsInvalido("la seccion %d excede el archivo" % tipo)
        directorio[tipo] = (pos, tamano)
        pos += tamano
    if pos != len(datos):
        raise FormatoWtnsInvalido("bytes sobrantes tras las secciones")
    if SECCION_WTNS_CABECERA not in directorio:
        raise FormatoWtnsInvalido("falta la seccion de cabecera")
    if SECCION_WTNS_DATOS not in directorio:
        raise FormatoWtnsInvalido("falta la seccion de datos")
    inicio, tamano = directorio[SECCION_WTNS_CABECERA]
    field_size, p, n_witness = _parsear_cabecera_wtns(
        datos[inicio:inicio + tamano])
    inicio, tamano = directorio[SECCION_WTNS_DATOS]
    if tamano != field_size * n_witness:
        raise FormatoWtnsInvalido(
            "la seccion de datos no mide field_size * nWitness")
    testigo = []
    for i in range(n_witness):
        valor = _campo(datos[inicio:inicio + tamano], i * field_size,
                       field_size)
        if valor >= p:
            raise FormatoWtnsInvalido(
                "el testigo contiene un valor no reducido")
        testigo.append(valor)
    return {
        "formato": "iden3-wtns-v2",
        "version": WTNS_VERSION,
        "field_size": field_size,
        "p": p,
        "n_witness": n_witness,
        "witness": testigo,
        "bytes": len(datos),
        "sha256": hashlib.sha256(datos).hexdigest(),
    }


def parsear_wtns(datos):
    """Parsea bytes ``iden3 .wtns`` v2 y devuelve el testigo completo.

    Se rechazan magic/version incorrectos, truncamientos, secciones
    desconocidas o repetidas, tamanos incoherentes, bytes sobrantes y
    valores fuera de ``[0, p)``.
    """
    try:
        return _parsear_wtns(datos)
    except FormatoR1CSInvalido as error:
        raise FormatoWtnsInvalido(str(error))


def serializar_wtns(p, field_size, testigo):
    """Serializa un testigo a bytes ``.wtns`` v2 deterministas."""
    try:
        return _serializar_wtns(p, field_size, testigo)
    except FormatoR1CSInvalido as error:
        raise FormatoWtnsInvalido(str(error))


def _serializar_wtns(p, field_size, testigo):
    """Implementacion interna de ``serializar_wtns``."""
    _verificar_primo(p)
    _validar_field_size(p, field_size)
    if not isinstance(testigo, list) or not testigo:
        raise FormatoWtnsInvalido("el testigo debe ser una lista no vacia")
    for valor in testigo:
        if not isinstance(valor, int) or isinstance(valor, bool):
            raise FormatoWtnsInvalido("el testigo contiene un valor no entero")
        if not 0 <= valor < p:
            raise FormatoWtnsInvalido(
                "el testigo contiene un valor fuera de F_p")
    if testigo[0] % p != 1:
        raise FormatoWtnsInvalido("el cable constante debe valer 1")
    cabecera = b"".join([
        struct.pack("<I", field_size),
        p.to_bytes(field_size, "little"),
        struct.pack("<I", len(testigo)),
    ])
    cuerpo = b"".join(
        valor.to_bytes(field_size, "little") for valor in testigo)
    secciones = ((SECCION_WTNS_CABECERA, cabecera),
                 (SECCION_WTNS_DATOS, cuerpo))
    partes = [WTNS_MAGIC, struct.pack("<I", WTNS_VERSION),
              struct.pack("<I", len(secciones))]
    for tipo, datos in secciones:
        partes.append(struct.pack("<I", tipo))
        partes.append(struct.pack("<Q", len(datos)))
        partes.append(datos)
    return b"".join(partes)


def validar_wtns_para_circuito(wtns, binario):
    """Comprueba que un ``.wtns`` es compatible con un ``.r1cs``.

    Exige mismo primo, mismo ``field_size``, un valor por cable y la
    constante inicial igual a 1.
    """
    if wtns["p"] != binario["p"]:
        raise FormatoWtnsInvalido("el primo del .wtns no coincide")
    if wtns["field_size"] != binario["field_size"]:
        raise FormatoWtnsInvalido("field_size del .wtns no coincide")
    if wtns["n_witness"] != binario["n_wires"]:
        raise FormatoWtnsInvalido(
            "nWitness (%d) no coincide con nWires (%d)"
            % (wtns["n_witness"], binario["n_wires"]))
    if wtns["witness"][0] % binario["p"] != 1:
        raise FormatoWtnsInvalido("el cable constante del .wtns no vale 1")
    return True


def lectura_de_archivo(ruta):
    with open(ruta, "rb") as f:
        return f.read()


def escritura_de_archivo(ruta, datos):
    with open(ruta, "wb") as f:
        f.write(datos)


# ---------------------------------------------------------------------------
# H_ZK_22: poda algebraica de un R1CS binario conservando testigo e ideal.
# ---------------------------------------------------------------------------

def _combinacion_a_polinomio(terminos, n_wires, p):
    """Convierte ``[(wire, coef)]`` en un polinomio disperso."""
    f = {}
    for wire, coef in terminos:
        if not 0 <= wire < n_wires:
            raise FormatoR1CSInvalido("cable fuera de rango en la poda")
        monomio = [0] * n_wires
        monomio[wire] = 1
        clave = tuple(monomio)
        f[clave] = (f.get(clave, 0) + coef) % p
    return {monomio: coef for monomio, coef in f.items() if coef}


def _restriccion_a_polinomio(restriccion, n_wires, p):
    """Polinomio ``(A . w)(B . w) - C . w`` de una restriccion R1CS."""
    from .polinomios import multiplicar, restar

    A = _combinacion_a_polinomio(restriccion["A"], n_wires, p)
    B = _combinacion_a_polinomio(restriccion["B"], n_wires, p)
    C = _combinacion_a_polinomio(restriccion["C"], n_wires, p)
    return restar(multiplicar(A, B, p), C, p)


def _ecuacion_constante(n_wires, p):
    """Polinomio ``w_0 - 1`` que fija el cable constante."""
    uno = {}
    monomio = [0] * n_wires
    monomio[0] = 1
    uno[tuple(monomio)] = 1
    uno[(0,) * n_wires] = (p - 1) % p
    return {monomio: coef for monomio, coef in uno.items() if coef}


def _evaluar_polinomio(f, witness, p):
    total = 0
    for monomio, coef in f.items():
        valor = coef % p
        for variable, exponente in enumerate(monomio):
            if exponente:
                valor = (valor * pow(witness[variable] % p, exponente, p)) % p
        total = (total + valor) % p
    return total


def _resumen_hilbert(resultado):
    return {
        "dimension_krull": resultado["dimension_krull"],
        "dimension_cociente": resultado["dimension_cociente"],
        "multiplicidad": resultado["multiplicidad"],
        "grado_polinomio": resultado["grado_polinomio"],
        "hilbert_polynomial": resultado["hilbert_polynomial"],
        "s_max": resultado["s_max"],
        "s_0": resultado["s_0"],
        "valores_hilbert": resultado["valores_hilbert"],
        "conteos_por_grado": resultado["conteos_por_grado"],
    }


def _modelo_serializable(binario, restricciones):
    modelo = {clave: binario[clave] for clave in (
        "field_size", "p", "n_wires", "n_pub_out", "n_pub_in", "n_prv_in",
        "n_labels", "wire2label")}
    modelo["restricciones"] = restricciones
    modelo["n_constraints"] = len(restricciones)
    return modelo


def podar_r1cs_binario(r1cs_bytes, sym_bytes=None, wtns_bytes=None,
                       variables_internas=None, max_pasos=None):
    """H_ZK_22: poda algebraica de restricciones redundantes certificada.

    Convierte cada restriccion ``(A . w)(B . w) - C . w = 0`` en un
    polinomio sobre ``F_p`` y poda el sistema con ``podar_sistema`` (H_ZK_20),
    que elimina generadores redundantes exhibiendo cofactores. Se vuelve a
    serializar el ``.r1cs`` y se certifica:

    * el testigo original satisface el sistema original y el podado;
    * ambos sistemas generan el mismo ideal (misma base de Groebner con la
      ecuacion del cable constante ``w_0 - 1``);
    * tienen el mismo polinomio de Hilbert y la misma multiplicidad;
    * la equivalencia bilateral en la frontera (H_ZK_16) es cierta.

    El parametro ``variables_internas`` elige las variables que se eliminan
    para la comprobacion de frontera; por defecto se elimina el cable
    constante y la frontera son los cables restantes.
    """
    from .equivalencia import equivalencia_frontera
    from .hilbert import auditar_hilbert
    from .polinomios import buchberger
    from .sizigias import podar_sistema
    from .nullstellensatz import MAX_PASOS_GROEBNER, serializar_polinomio

    if max_pasos is None:
        max_pasos = MAX_PASOS_GROEBNER
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    n_wires = binario["n_wires"]
    simbolos = None
    if sym_bytes is not None:
        texto = sym_bytes
        if isinstance(texto, (bytes, bytearray)):
            texto = bytes(texto).decode("utf-8")
        simbolos = parsear_sym(texto)
    testigo = None
    wtns = None
    if wtns_bytes is not None:
        wtns = parsear_wtns(wtns_bytes)
        validar_wtns_para_circuito(wtns, binario)
        testigo = wtns["witness"]

    restricciones = binario["restricciones"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in restricciones]
    if any(not generador for generador in generadores):
        raise FormatoR1CSInvalido(
            "una restriccion es el polinomio nulo y no se puede podar")
    poda = podar_sistema(generadores, n_wires, p, max_pasos)
    activos = list(poda["indices_activos"])
    eliminados = list(poda["eliminados"])
    restricciones_podadas = [restricciones[i] for i in activos]
    modelo = _modelo_serializable(binario, restricciones_podadas)
    r1cs_podado = serializar_r1cs(modelo)
    podado = parsear_r1cs(r1cs_podado)
    if podado["n_constraints"] != len(restricciones_podadas):
        raise AssertionError("el .r1cs podado no conserva el recuento")
    if podado["n_wires"] != n_wires:
        raise AssertionError("el .r1cs podado altera el numero de cables")

    generadores_podados = [_restriccion_a_polinomio(
        restriccion, n_wires, p) for restriccion in restricciones_podadas]
    constante = _ecuacion_constante(n_wires, p)
    sistema_original = [constante] + generadores
    sistema_podado = [constante] + generadores_podados
    G_original = buchberger(sistema_original, p, max_pasos)
    G_podado = buchberger(sistema_podado, p, max_pasos)
    ideal_igual = G_original == G_podado
    if not ideal_igual:
        raise AssertionError("la poda binaria altera el ideal")

    hilbert_original = auditar_hilbert(
        sistema_original, n_wires, p, max_pasos)
    hilbert_podado = auditar_hilbert(
        sistema_podado, n_wires, p, max_pasos)
    hilbert_igual = (
        hilbert_original["hilbert_polynomial"]
        == hilbert_podado["hilbert_polynomial"]
        and hilbert_original["multiplicidad"]
        == hilbert_podado["multiplicidad"]
        and hilbert_original["dimension_krull"]
        == hilbert_podado["dimension_krull"])
    if not hilbert_igual:
        raise AssertionError(
            "la poda binaria altera el polinomio de Hilbert o la multiplicidad")

    testigo_original = None
    testigo_podado = None
    if testigo is not None:
        testigo_original = all(
            _evaluar_polinomio(g, testigo, p) == 0 for g in generadores)
        testigo_podado = all(
            _evaluar_polinomio(g, testigo, p) == 0
            for g in generadores_podados)
        if not testigo_original:
            raise FormatoWtnsInvalido(
                "el testigo no satisface el sistema original")
        if not testigo_podado:
            raise FormatoWtnsInvalido(
                "el testigo no satisface el sistema podado")

    internas = ([0] if variables_internas is None
                else list(variables_internas))
    frontera = [i for i in range(n_wires) if i not in set(internas)]
    if not internas:
        raise FormatoR1CSInvalido("hace falta al menos una variable interna")
    if not frontera:
        raise FormatoR1CSInvalido("hace falta al menos una variable de frontera")
    equivalencia = equivalencia_frontera(
        sistema_original, sistema_podado, internas, internas, frontera, p,
        max_pasos)
    if not equivalencia["equivalencia"]["equivalentes"]:
        raise AssertionError("la poda binaria rompe la equivalencia de frontera")

    return {
        "metodo": "poda_r1cs_binario_ideal_frontera",
        "p": p,
        "field_size": binario["field_size"],
        "n_wires": n_wires,
        "n_constraints_antes": len(restricciones),
        "n_constraints_despues": len(restricciones_podadas),
        "m_antes": len(restricciones),
        "m_despues": len(restricciones_podadas),
        "indices_activos": activos,
        "eliminados": eliminados,
        "sistema_original": [serializar_polinomio(g)
                             for g in sistema_original],
        "sistema_podado": [serializar_polinomio(g)
                           for g in sistema_podado],
        "base_original": [serializar_polinomio(g) for g in G_original],
        "base_podada": [serializar_polinomio(g) for g in G_podado],
        "ideal_igual": ideal_igual,
        "hilbert_original": _resumen_hilbert(hilbert_original),
        "hilbert_podado": _resumen_hilbert(hilbert_podado),
        "hilbert_igual": hilbert_igual,
        "multiplicidad": hilbert_original["multiplicidad"],
        "multiplicidad_igual": (
            hilbert_original["multiplicidad"]
            == hilbert_podado["multiplicidad"]),
        "testigo_original_valido": testigo_original,
        "testigo_podado_valido": testigo_podado,
        "testigo": None if testigo is None else list(testigo),
        "wtns": wtns,
        "simbolos": simbolos,
        "r1cs_original_bytes": len(r1cs_bytes),
        "r1cs_original_sha256": hashlib.sha256(r1cs_bytes).hexdigest(),
        "r1cs_podado_bytes": r1cs_podado,
        "r1cs_podado_sha256": hashlib.sha256(r1cs_podado).hexdigest(),
        "r1cs_podado_hex": r1cs_podado.hex(),
        "r1cs_podado_parseado": {
            "n_wires": podado["n_wires"],
            "n_constraints": podado["n_constraints"],
            "wire2label": podado["wire2label"],
            "sha256": podado["sha256"],
        },
        "equivalencia_frontera": {
            "internas": internas,
            "frontera": frontera,
            "equivalentes": equivalencia["equivalencia"]["equivalentes"],
            "base_frontera_1": equivalencia["sistema_1"]["base_frontera"],
            "base_frontera_2": equivalencia["sistema_2"]["base_frontera"],
        },
        "frontera_equivalente": True,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_24: ambiguedad de salida y forja controlada de testigo.
# ---------------------------------------------------------------------------

def _resolver_cable(valor, simbolos, n_wires, que):
    """Traduce un cable (indice) o un nombre del ``.sym`` a un indice."""
    if type(valor) is int:
        if not 0 <= valor < n_wires:
            raise FormatoR1CSInvalido("%s fuera de rango" % que)
        return valor
    if isinstance(valor, str):
        candidatos = []
        if simbolos is not None:
            for simbolo in simbolos:
                if simbolo["nombre"] == valor:
                    candidatos.append(simbolo["wire"])
        candidatos = sorted(set(candidatos))
        if len(candidatos) != 1:
            raise FormatoR1CSInvalido(
                "%s %r no identifica un cable unico" % (que, valor))
        return candidatos[0]
    raise FormatoR1CSInvalido("%s debe ser un cable o un nombre" % que)


def _derivada_parcial(f, variable, k, p):
    g = {}
    for monomio, coef in f.items():
        exponente = monomio[variable]
        if not exponente:
            continue
        nuevo = list(monomio)
        nuevo[variable] -= 1
        clave = tuple(nuevo)
        g[clave] = (g.get(clave, 0) + coef * exponente) % p
    return {m: c for m, c in g.items() if c}


def _gcd_univariados(polinomios, variable, k, p):
    """``gcd`` de los eliminadores univariados en ``variable``."""
    from .polinomios import gcd_univariado, univariada

    acumulado = []
    for f in polinomios:
        coeficientes = univariada(f, variable, k)
        if coeficientes is None:
            raise FormatoR1CSInvalido(
                "un eliminador conserva variables internas")
        if coeficientes:
            acumulado = (coeficientes if not acumulado
                         else gcd_univariado(acumulado, coeficientes, p))
    return acumulado


def _monico_univariado(coeficientes, p):
    from .aritmetica import inv_mod

    coefs = [c % p for c in coeficientes]
    while coefs and coefs[-1] == 0:
        coefs.pop()
    if not coefs:
        return []
    inverso = inv_mod(coefs[-1], p)
    return [(c * inverso) % p for c in coefs]


def _punto_racional(generadores, k, p, max_pasos):
    """Busca un punto en ``F_p^k`` que anule el sistema, sin enumerar ``F_p``."""
    from .eliminacion import especializar, ideal_eliminacion
    from .polinomios import gcd_univariado, raices_fp, univariada

    generadores = [f for f in generadores if f]
    if any(f == {(0,) * k: 1} for f in generadores):
        return None
    if k == 0:
        return [] if not generadores else None
    if k == 1:
        acumulado = []
        for f in generadores:
            coeficientes = univariada(f, 0, 1)
            if coeficientes is None:
                return None
            acumulado = (coeficientes if not acumulado
                         else gcd_univariado(acumulado, coeficientes, p))
        if not acumulado:
            return [0]
        raices = raices_fp(acumulado, p)
        return [raices[0]] if raices else None

    internas = list(range(k - 1))
    elim = ideal_eliminacion(
        generadores, k, internas, [k - 1], p, max_pasos)
    from .nullstellensatz import deserializar_polinomio

    eliminadores = [deserializar_polinomio(g, p)
                    for g in elim["eliminacion"]]
    acumulado = []
    for f in eliminadores:
        coeficientes = univariada(f, k - 1, k)
        if coeficientes is None:
            raise FormatoR1CSInvalido(
                "la eliminacion no es univariada")
        if coeficientes:
            acumulado = (coeficientes if not acumulado
                         else gcd_univariado(acumulado, coeficientes, p))
    candidatos = raices_fp(acumulado, p) if acumulado else [0, 2]
    for raiz in candidatos:
        sub, libres = especializar(generadores, k, {k - 1: raiz}, p)
        if libres != list(range(k - 1)):
            raise FormatoR1CSInvalido("renumeracion inesperada")
        solucion = _punto_racional(sub, k - 1, p, max_pasos)
        if solucion is not None:
            return list(solucion) + [raiz]
    return None


def auditar_r1cs_binario(r1cs_bytes, sym_bytes, wtns_bytes, var_salida,
                         vars_publicas=None, max_pasos=None):
    """H_ZK_24: auditoria algebraica de ambiguedad de salida de un R1CS.

    Convierte las restricciones ``(A . w)(B . w) = C . w`` en polinomios
    sobre ``F_p`` y fija el cable constante y las entradas publicas con los
    valores del ``.wtns`` original. El ideal residual ``I`` vive en los
    cables restantes (salida incluida). Se calcula:

    * ``dim_Krull(I)`` y su multiplicidad de Hilbert-Samuel;
    * el eliminador ``m_out = I interseccion F_p[out]`` y sus raices en
      ``F_p``, que son los valores de salida compatibles;
    * el jacobiano de ``I`` evaluado en el testigo original.

    Si la salida admite al menos dos valores se clasifica
    ``vulnerable_forjable`` y se sintetiza un segundo testigo ``w'`` con las
    mismas entradas publicas y otra salida. El ``.wtns`` forjado se vuelve a
    parsear y se comprueba contra el mismo ``.r1cs``. Con un unico valor de
    salida se clasifica ``seguro_unico``.
    """
    from .aritmetica import rango
    from .eliminacion import especializar, ideal_eliminacion
    from .hilbert import auditar_hilbert
    from .nullstellensatz import (MAX_PASOS_GROEBNER, deserializar_polinomio,
                                  serializar_polinomio)
    from .polinomios import raices_fp

    if max_pasos is None:
        max_pasos = MAX_PASOS_GROEBNER
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    n_wires = binario["n_wires"]
    field_size = binario["field_size"]

    simbolos = None
    if sym_bytes is not None:
        texto = sym_bytes
        if isinstance(texto, (bytes, bytearray)):
            texto = bytes(texto).decode("utf-8")
        simbolos = parsear_sym(texto)

    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    salida = _resolver_cable(var_salida, simbolos, n_wires, "la salida")
    if vars_publicas is None:
        publicas = [i for i in range(
            1, 1 + binario["n_pub_out"] + binario["n_pub_in"])
            if i != salida]
    else:
        publicas = []
        for valor in vars_publicas:
            cable = _resolver_cable(valor, simbolos, n_wires,
                                    "una variable publica")
            if cable in (0, salida) or cable in publicas:
                continue
            publicas.append(cable)
    publicas.sort()

    restricciones = binario["restricciones"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in restricciones]
    constante = _ecuacion_constante(n_wires, p)
    sistema = [constante] + generadores
    if any(_evaluar_polinomio(g, testigo, p) != 0 for g in sistema):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface el .r1cs")

    asignaciones = {0: 1}
    for cable in publicas:
        asignaciones[cable] = testigo[cable]
    residual, libres = especializar(sistema, n_wires, asignaciones, p)
    residual = [f for f in residual if f]
    if salida not in libres:
        raise FormatoR1CSInvalido(
            "la salida no queda entre las variables residuales")
    pos_salida = libres.index(salida)

    if residual:
        hilbert = auditar_hilbert(residual, len(libres), p, max_pasos)
        dimension_krull = hilbert["dimension_krull"]
        multiplicidad = hilbert["multiplicidad"]
    else:
        hilbert = None
        dimension_krull = len(libres)
        multiplicidad = None

    if not residual:
        eliminadores = []
        m_out = []
    elif len(libres) == 1:
        eliminadores = residual
        m_out = _gcd_univariados(eliminadores, pos_salida, len(libres), p)
    else:
        internas = [i for i in range(len(libres)) if i != pos_salida]
        eliminacion = ideal_eliminacion(
            residual, len(libres), internas, [pos_salida], p, max_pasos)
        eliminadores = [deserializar_polinomio(g, p)
                        for g in eliminacion["eliminacion"]]
        m_out = _gcd_univariados(eliminadores, pos_salida, len(libres), p)
    m_out = _monico_univariado(m_out, p)
    if m_out:
        valores_salida = raices_fp(m_out, p)
        num_valores_salida = len(valores_salida)
    else:
        valores_salida = None
        num_valores_salida = p

    w_restante = [testigo[i] for i in libres]
    matriz_jacobiana = []
    for f in residual:
        fila = []
        for variable in range(len(libres)):
            derivada = _derivada_parcial(f, variable, len(libres), p)
            fila.append(_evaluar_polinomio(derivada, w_restante, p))
        matriz_jacobiana.append(fila)
    rango_jacobiano = rango(matriz_jacobiana, p) if matriz_jacobiana else 0

    ambiguedad = num_valores_salida > 1
    clasificacion = ("vulnerable_forjable" if ambiguedad
                     else "seguro_unico")

    testigo_forjado = None
    wtns_forjado = None
    if ambiguedad and valores_salida is not None:
        for valor in valores_salida:
            if valor == testigo[salida]:
                continue
            asignaciones_forjadas = dict(asignaciones)
            asignaciones_forjadas[salida] = valor
            sub, libres_sub = especializar(
                sistema, n_wires, asignaciones_forjadas, p)
            sub = [f for f in sub if f]
            solucion = _punto_racional(sub, len(libres_sub), p, max_pasos)
            if solucion is None:
                continue
            candidato = [None] * n_wires
            for indice, val in asignaciones_forjadas.items():
                candidato[indice] = val % p
            for posicion, indice in enumerate(libres_sub):
                candidato[indice] = solucion[posicion] % p
            if any(val is None for val in candidato):
                continue
            if any(_evaluar_polinomio(g, candidato, p) != 0
                   for g in sistema):
                continue
            if candidato[salida] == testigo[salida]:
                continue
            testigo_forjado = candidato
            break

    forjado_reparsea = False
    forjado_satisface = False
    if testigo_forjado is not None:
        wtns_forjado = serializar_wtns(p, field_size, testigo_forjado)
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        forjado_satisface = all(
            _evaluar_polinomio(g, testigo_forjado, p) == 0
            for g in generadores)
        if not (forjado_reparsea and forjado_satisface):
            raise AssertionError("el testigo forjado no se sostiene")
    if clasificacion == "vulnerable_forjable" and testigo_forjado is None:
        raise AssertionError(
            "la ambiguedad declarada no produjo un testigo forjado")

    nombre_salida = None
    if simbolos is not None:
        for simbolo in simbolos:
            if simbolo["wire"] == salida and simbolo["componente"] == 0:
                nombre_salida = simbolo["nombre"]
                break

    return {
        "metodo": "auditoria_binaria_ambiguedad_salida",
        "p": p,
        "field_size": field_size,
        "n_wires": n_wires,
        "n_constraints": len(restricciones),
        "n_pub_out": binario["n_pub_out"],
        "n_pub_in": binario["n_pub_in"],
        "n_prv_in": binario["n_prv_in"],
        "simbolos": simbolos,
        "r1cs_bytes": len(r1cs_bytes),
        "r1cs_sha256": hashlib.sha256(r1cs_bytes).hexdigest(),
        "sym_sha256": (None if sym_bytes is None else hashlib.sha256(
            sym_bytes if isinstance(sym_bytes, (bytes, bytearray))
            else sym_bytes.encode("utf-8")).hexdigest()),
        "wtns_sha256": hashlib.sha256(wtns_bytes).hexdigest(),
        "wtns_parseado": {
            "formato": wtns["formato"],
            "version": wtns["version"],
            "n_witness": wtns["n_witness"],
            "sha256": wtns["sha256"],
        },
        "witness_original": testigo,
        "testigo_valido": True,
        "var_salida": salida,
        "nombre_salida": nombre_salida,
        "variables_publicas": publicas,
        "asignaciones_publicas": [[i, asignaciones[i]]
                                  for i in sorted(asignaciones)],
        "restantes": libres,
        "generadores_residuales": [serializar_polinomio(f)
                                   for f in residual],
        "eliminadores": [serializar_polinomio(f) for f in eliminadores],
        "m_out": ([] if not m_out else serializar_polinomio(
            _univariado_a_polinomio(m_out, pos_salida, len(libres), p))),
        "m_out_univariado": m_out,
        "valores_salida": valores_salida,
        "num_valores_salida": num_valores_salida,
        "ambiguedad_de_salida": ambiguedad,
        "jacobiano": {
            "columnas": libres,
            "punto": w_restante,
            "filas": matriz_jacobiana,
            "rango": rango_jacobiano,
        },
        "dimension_krull": dimension_krull,
        "multiplicidad": multiplicidad,
        "hilbert": hilbert,
        "clasificacion": clasificacion,
        "seguro": not ambiguedad,
        "testigo_forjado": testigo_forjado,
        "wtns_forjado_hex": (None if wtns_forjado is None
                             else wtns_forjado.hex()),
        "wtns_forjado_sha256": (None if wtns_forjado is None
                                else hashlib.sha256(wtns_forjado).hexdigest()),
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "num_testigos_forjados": (0 if testigo_forjado is None else 1),
        "verificado": True,
    }


def _univariado_a_polinomio(coeficientes, variable, k, p):
    from .polinomios import desde_univariada

    return desde_univariada(coeficientes, variable, k, p)


# ---------------------------------------------------------------------------
# H_ZK_26: blindaje constructivo de IsZero y composicion de dos modulos.
# ---------------------------------------------------------------------------

class FronteraInconsistente(FormatoR1CSInvalido):
    """Los testigos no coinciden en un cable de la frontera de composicion."""


def _nombres_por_cable(simbolos, n_wires):
    """Nombre canonico por cable; ``w<i>`` si el ``.sym`` no lo nombra."""
    nombres = {}
    if simbolos is not None:
        for simbolo in simbolos:
            cable = simbolo["wire"]
            if 0 <= cable < n_wires and cable not in nombres:
                nombres[cable] = simbolo["nombre"]
    return [nombres.get(i, "w%d" % i) for i in range(n_wires)]


def _verificar_satisfaccion(binario, testigo):
    """Comprueba ``(A . w)(B . w) = C . w`` para todas las restricciones."""
    p = binario["p"]
    n_wires = binario["n_wires"]
    for restriccion in binario["restricciones"]:
        polinomio = _restriccion_a_polinomio(restriccion, n_wires, p)
        if _evaluar_polinomio(polinomio, testigo, p) != 0:
            return False
    return True


def blindar_is_zero_r1cs(r1cs_bytes, sym_bytes, wtns_bytes, var_in=None,
                         var_out=None, max_pasos=None):
    """H_ZK_26a: blinda un IsZero anadiendo el cable ``inv``.

    Toma un ``.r1cs`` v1 con dos restricciones (``out^2 = out`` e
    ``in out = 0``), su ``.sym`` y un ``.wtns`` v2 valido. Anade un cable
    auxiliar ``inv`` (el siguiente indice libre) y la restriccion
    ``in inv = 1 - out``. El testigo se levanta con

        inv = 0                     si in = 0 (y entonces out = 1),
        inv = (1 - out) / in        si in != 0.

    El resultado se vuelve a parsear, se comprueba que el testigo levantado
    satisface las tres restricciones y se audita con
    ``auditar_r1cs_binario``: la salida queda unica y no hay testigos
    forjados.
    """
    from .aritmetica import inv_mod

    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    field_size = binario["field_size"]
    n_wires = binario["n_wires"]
    simbolos = None
    if sym_bytes is not None:
        texto = sym_bytes
        if isinstance(texto, (bytes, bytearray)):
            texto = bytes(texto).decode("utf-8")
        simbolos = parsear_sym(texto)
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    entrada = _resolver_cable(
        "in" if var_in is None else var_in, simbolos, n_wires, "la entrada")
    salida = _resolver_cable(
        "out" if var_out is None else var_out, simbolos, n_wires, "la salida")
    if entrada == 0 or salida == 0 or entrada == salida:
        raise FormatoR1CSInvalido(
            "entrada y salida deben ser cables no constantes y distintos")
    if simbolos is not None and any(s["nombre"] == "inv" for s in simbolos):
        raise FormatoR1CSInvalido("el circuito ya tiene un cable inv")

    restricciones = binario["restricciones"]
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface el .r1cs")
    variable_entrada = _combinacion_a_polinomio(
        [[entrada, 1]], n_wires, p)
    variable_salida = _combinacion_a_polinomio(
        [[salida, 1]], n_wires, p)
    tiene_cuadrado = False
    tiene_producto = False
    for restriccion in restricciones:
        A = _combinacion_a_polinomio(restriccion["A"], n_wires, p)
        B = _combinacion_a_polinomio(restriccion["B"], n_wires, p)
        C = _combinacion_a_polinomio(restriccion["C"], n_wires, p)
        if A == variable_salida and B == variable_salida \
                and C == variable_salida:
            tiene_cuadrado = True
        if not C and ((A == variable_entrada and B == variable_salida)
                      or (A == variable_salida and B == variable_entrada)):
            tiene_producto = True
    if not tiene_cuadrado:
        raise FormatoR1CSInvalido(
            "el circuito no contiene la restriccion out^2 = out")
    if not tiene_producto:
        raise FormatoR1CSInvalido(
            "el circuito no contiene la restriccion in out = 0")

    valor_in = testigo[entrada] % p
    valor_out = testigo[salida] % p
    if valor_in == 0:
        if valor_out != 1:
            raise FormatoWtnsInvalido(
                "no se puede blindar: in = 0 exige out = 1 y el testigo "
                "tiene out = %d" % valor_out)
        inv = 0
    else:
        inv = (inv_mod(valor_in, p) * ((1 - valor_out) % p)) % p
    inv_wire = n_wires
    testigo_blindado = testigo + [inv]

    blindada = {
        "field_size": field_size,
        "p": p,
        "n_wires": n_wires + 1,
        "n_pub_out": binario["n_pub_out"],
        "n_pub_in": binario["n_pub_in"],
        "n_prv_in": binario["n_prv_in"] + 1,
        "n_labels": n_wires + 1,
        "n_constraints": len(restricciones) + 1,
        "restricciones": list(restricciones) + [{
            "A": [[entrada, 1]],
            "B": [[inv_wire, 1]],
            "C": [[0, 1], [salida, (p - 1) % p]],
        }],
        "wire2label": list(range(n_wires + 1)),
    }
    validar_binario(blindada)
    if not _verificar_satisfaccion(blindada, testigo_blindado):
        raise AssertionError("el testigo blindado no satisface el .r1cs")

    nombres = _nombres_por_cable(simbolos, n_wires)
    nombre_inv = "inv"
    usados = set(nombres)
    sufijo = 1
    while nombre_inv in usados:
        nombre_inv = "inv_%d" % sufijo
        sufijo += 1
    nombres.append(nombre_inv)
    simbolos_blindado = [
        {"id": i, "wire": i, "componente": 0, "nombre": nombres[i]}
        for i in range(n_wires + 1)]

    r1cs = serializar_r1cs(blindada)
    sym = serializar_sym(simbolos_blindado)
    wtns_nuevo = serializar_wtns(p, field_size, testigo_blindado)
    auditoria = auditar_r1cs_binario(
        r1cs, sym.encode("utf-8"), wtns_nuevo, salida, [entrada], max_pasos)
    if auditoria["clasificacion"] != "seguro_unico":
        raise AssertionError("el circuito blindado no certifica salida unica")
    if auditoria["num_testigos_forjados"] != 0:
        raise AssertionError("el circuito blindado admite forja")

    return {
        "metodo": "blindaje_is_zero_r1cs",
        "p": p,
        "field_size": field_size,
        "cable_entrada": entrada,
        "cable_salida": salida,
        "cable_inv": inv_wire,
        "n_wires_original": n_wires,
        "n_wires_blindado": n_wires + 1,
        "n_constraints_original": len(restricciones),
        "n_constraints_blindado": len(restricciones) + 1,
        "r1cs_hex": r1cs.hex(),
        "sym": sym,
        "wtns_hex": wtns_nuevo.hex(),
        "testigo_original": testigo,
        "testigo_blindado": testigo_blindado,
        "inv": inv,
        "clasificacion": auditoria["clasificacion"],
        "valores_salida": auditoria["valores_salida"],
        "num_valores_salida": auditoria["num_valores_salida"],
        "num_testigos_forjados": auditoria["num_testigos_forjados"],
        "auditoria": {
            "dimension_krull": auditoria["dimension_krull"],
            "multiplicidad": auditoria["multiplicidad"],
            "valores_salida": auditoria["valores_salida"],
            "num_valores_salida": auditoria["num_valores_salida"],
            "clasificacion": auditoria["clasificacion"],
            "num_testigos_forjados": auditoria["num_testigos_forjados"],
        },
        "verificado": True,
    }


def _cable_de_modulo(valor, modulo, simbolos, n_wires, que):
    """Resuelve un cable de un modulo concreto (indice o nombre)."""
    if isinstance(valor, str):
        candidatos = sorted({s["wire"] for s in (simbolos or [])
                             if s["nombre"] == valor})
        if len(candidatos) != 1:
            raise FormatoR1CSInvalido(
                "%s %r no identifica un cable del modulo %d"
                % (que, valor, modulo))
        return candidatos[0]
    if type(valor) is int:
        if not 0 <= valor < n_wires:
            raise FormatoR1CSInvalido(
                "%s fuera de rango en el modulo %d" % (que, modulo))
        return valor
    raise FormatoR1CSInvalido(
        "%s debe ser un cable o un nombre del modulo %d" % (que, modulo))


def _fusionar_cables(n1, n2, mapa_frontera, simbolos_1, simbolos_2):
    """Union-find de cables y asignacion densa determinista."""
    padre = {}

    def encontrar(nodo):
        padre.setdefault(nodo, nodo)
        raiz = nodo
        while padre[raiz] != raiz:
            raiz = padre[raiz]
        while padre[nodo] != raiz:
            siguiente = padre[nodo]
            padre[nodo] = raiz
            nodo = siguiente
        return raiz

    def unir(a, b):
        ra, rb = encontrar(a), encontrar(b)
        if ra == rb:
            return False
        if ra > rb:
            ra, rb = rb, ra
        padre[rb] = ra
        return True

    for i in range(n1):
        encontrar((1, i))
    for j in range(n2):
        encontrar((2, j))
    unir((1, 0), (2, 0))

    pares = []
    vistos_1 = set()
    vistos_2 = set()
    for par in mapa_frontera:
        if (not isinstance(par, (list, tuple)) or len(par) != 2):
            raise FormatoR1CSInvalido(
                "cada par de frontera debe tener dos cables")
        w1 = _cable_de_modulo(par[0], 1, simbolos_1, n1,
                              "cable de frontera 1")
        w2 = _cable_de_modulo(par[1], 2, simbolos_2, n2,
                              "cable de frontera 2")
        if w1 == 0 or w2 == 0:
            raise FormatoR1CSInvalido(
                "el cable constante no puede entrar en la frontera")
        if w1 in vistos_1 or w2 in vistos_2:
            raise FormatoR1CSInvalido("frontera repetida")
        vistos_1.add(w1)
        vistos_2.add(w2)
        if not unir((1, w1), (2, w2)):
            raise FormatoR1CSInvalido("frontera redundante")
        pares.append((w1, w2))

    componentes = {}
    for nodo in list(padre):
        componentes.setdefault(encontrar(nodo), []).append(nodo)
    raiz_constante = encontrar((1, 0))
    orden_raices = [raiz_constante] + sorted(
        (raiz for raiz in componentes if raiz != raiz_constante),
        key=lambda raiz: min(componentes[raiz]))
    indice = {}
    for posicion, raiz in enumerate(orden_raices):
        for nodo in componentes[raiz]:
            indice[nodo] = posicion
    return indice, len(orden_raices), pares


def _remapear_combinacion(terminos, destino, p):
    """Suma coeficientes de cables que colapsan en el mismo destino."""
    acumulado = {}
    for cable, coeficiente in terminos:
        nuevo = destino(cable)
        acumulado[nuevo] = (acumulado.get(nuevo, 0) + coeficiente) % p
    return [[cable, coeficiente]
            for cable, coeficiente in sorted(acumulado.items())
            if coeficiente]


def _resolver_referencia(valor, indice, simbolos_por_modulo, n_por_modulo,
                         n_fusionado, que):
    """Resuelve ``(mod, cable)``, ``"mod:cable"``, nombre global o indice."""
    if isinstance(valor, (list, tuple)) and len(valor) == 2:
        modulo, cable = valor
        if type(modulo) is not int or modulo not in (1, 2):
            raise FormatoR1CSInvalido(
                "%s: el modulo debe ser 1 o 2" % que)
        cable = _cable_de_modulo(
            cable, modulo, simbolos_por_modulo[modulo],
            n_por_modulo[modulo], que)
        return indice[(modulo, cable)]
    if isinstance(valor, str) and ":" in valor:
        prefijo, resto = valor.split(":", 1)
        try:
            modulo = int(prefijo, 10)
        except ValueError:
            raise FormatoR1CSInvalido(
                "%s: prefijo de modulo invalido" % que)
        if modulo not in (1, 2):
            raise FormatoR1CSInvalido(
                "%s: el modulo debe ser 1 o 2" % que)
        cable = resto.strip()
        if cable.lstrip("-").isdigit():
            cable = int(cable, 10)
        cable = _cable_de_modulo(
            cable, modulo, simbolos_por_modulo[modulo],
            n_por_modulo[modulo], que)
        return indice[(modulo, cable)]
    if isinstance(valor, str):
        candidatos = []
        for modulo in (1, 2):
            for simbolo in (simbolos_por_modulo[modulo] or []):
                if simbolo["nombre"] == valor:
                    candidatos.append(indice[(modulo, simbolo["wire"])])
        candidatos = sorted(set(candidatos))
        if len(candidatos) != 1:
            raise FormatoR1CSInvalido(
                "%s %r es ambiguo o inexistente" % (que, valor))
        return candidatos[0]
    if type(valor) is int:
        if not 0 <= valor < n_fusionado:
            raise FormatoR1CSInvalido("%s fuera de rango" % que)
        return valor
    raise FormatoR1CSInvalido(
        "%s debe ser un cable, un nombre o una referencia (mod, cable)" % que)


def _normalizar_modulo(modulo):
    """Acepta ``dict`` o terna ``(r1cs, sym, wtns)`` y valida el modulo."""
    if isinstance(modulo, dict):
        r1cs = modulo.get("r1cs_bytes", modulo.get("r1cs"))
        sym = modulo.get("sym_bytes", modulo.get("sym"))
        wtns = modulo.get("wtns_bytes", modulo.get("wtns"))
    elif isinstance(modulo, (list, tuple)) and len(modulo) == 3:
        r1cs, sym, wtns = modulo
    else:
        raise FormatoR1CSInvalido(
            "cada modulo debe ser un objeto o una terna (r1cs, sym, wtns)")
    if not isinstance(r1cs, (bytes, bytearray)):
        raise FormatoR1CSInvalido("el .r1cs del modulo debe ser bytes")
    if sym is None:
        sym_bytes = None
    elif isinstance(sym, str):
        sym_bytes = sym.encode("utf-8")
    elif isinstance(sym, (bytes, bytearray)):
        sym_bytes = bytes(sym)
    else:
        raise FormatoR1CSInvalido("el .sym del modulo es invalido")
    if not isinstance(wtns, (bytes, bytearray)):
        raise FormatoR1CSInvalido("el .wtns del modulo debe ser bytes")
    binario = parsear_r1cs(r1cs)
    wtns_parseado = parsear_wtns(wtns)
    validar_wtns_para_circuito(wtns_parseado, binario)
    simbolos = None
    if sym_bytes is not None:
        simbolos = parsear_sym(sym_bytes.decode("utf-8"))
    return {
        "binario": binario,
        "simbolos": simbolos,
        "wtns": wtns_parseado,
        "r1cs_bytes": bytes(r1cs),
        "sym_bytes": sym_bytes,
        "wtns_bytes": bytes(wtns),
    }


def componer_y_auditar_r1cs(mod_1, mod_2, mapa_frontera, var_salida,
                            vars_publicas=None, max_pasos=None):
    """H_ZK_26b: fusiona dos R1CS por una frontera y audita la salida.

    Cada modulo es un ``dict`` con ``r1cs``, ``sym`` y ``wtns`` (bytes o
    texto) o una terna. ``mapa_frontera`` es una lista de pares
    ``(cable_1, cable_2)``; cada cable puede ser un indice del modulo o un
    nombre de su ``.sym``. Los pares se identifican en un unico cable
    (union-find) y el cable constante ``0`` se comparte.

    ``var_salida`` y ``vars_publicas`` se resuelven sobre los cables
    fusionados; se admiten indices fusionados, ``(modulo, cable)``,
    ``"modulo:cable"`` o nombres. La salida se coloca en el cable ``1`` de
    la composicion canonica y las entradas publicas a continuacion, de modo
    que el ``.r1cs`` emitido cumple la convencion iden3. Si dos testigos no
    coinciden en un cable identificado se lanza ``FronteraInconsistente``.
    """
    m1 = _normalizar_modulo(mod_1)
    m2 = _normalizar_modulo(mod_2)
    b1, b2 = m1["binario"], m2["binario"]
    p = b1["p"]
    field_size = b1["field_size"]
    if b2["p"] != p:
        raise FormatoR1CSInvalido("los modulos tienen primos distintos")
    if b2["field_size"] != field_size:
        raise FormatoR1CSInvalido("los modulos tienen field_size distinto")
    n1, n2 = b1["n_wires"], b2["n_wires"]
    if mapa_frontera is None:
        mapa_frontera = []
    if not isinstance(mapa_frontera, (list, tuple)):
        raise FormatoR1CSInvalido("la frontera debe ser una lista de pares")

    indice, n_fusionado, pares = _fusionar_cables(
        n1, n2, mapa_frontera, m1["simbolos"], m2["simbolos"])

    restricciones = []
    for modulo, datos in ((1, m1), (2, m2)):
        for restriccion in datos["binario"]["restricciones"]:
            restricciones.append({
                campo: _remapear_combinacion(
                    restriccion[campo],
                    lambda cable, modulo=modulo: indice[(modulo, cable)], p)
                for campo in ("A", "B", "C")})

    valores = {}
    for modulo, datos in ((1, m1), (2, m2)):
        testigo = datos["wtns"]["witness"]
        for cable, valor in enumerate(testigo):
            destino = indice[(modulo, cable)]
            if destino in valores and valores[destino] != valor:
                raise FronteraInconsistente(
                    "los testigos no coinciden en el cable fusionado %d: "
                    "%d != %d" % (destino, valores[destino], valor))
            valores[destino] = valor
    if set(valores) != set(range(n_fusionado)):
        raise FormatoR1CSInvalido("la fusion deja cables sin testigo")
    testigo = [valores[i] for i in range(n_fusionado)]
    if testigo[0] % p != 1:
        raise FormatoWtnsInvalido("el cable constante no vale 1")

    simbolos_por_modulo = {1: m1["simbolos"], 2: m2["simbolos"]}
    n_por_modulo = {1: n1, 2: n2}
    salida = _resolver_referencia(
        var_salida, indice, simbolos_por_modulo, n_por_modulo, n_fusionado,
        "la salida")
    if salida == 0:
        raise FormatoR1CSInvalido("la salida no puede ser el cable constante")
    publicas = []
    if vars_publicas is not None:
        for valor in vars_publicas:
            cable = _resolver_referencia(
                valor, indice, simbolos_por_modulo, n_por_modulo,
                n_fusionado, "una variable publica")
            if cable in (0, salida):
                raise FormatoR1CSInvalido(
                    "la salida y el cable constante no son variables "
                    "publicas")
            if cable not in publicas:
                publicas.append(cable)
    publicas.sort()

    orden = [0, salida] + publicas + [
        i for i in range(n_fusionado) if i not in set([0, salida] + publicas)]
    posicion = {viejo: nuevo for nuevo, viejo in enumerate(orden)}
    restricciones_canon = [{
        campo: _remapear_combinacion(
            restriccion[campo], lambda cable: posicion[cable], p)
        for campo in ("A", "B", "C")}
        for restriccion in restricciones]
    testigo_canon = [testigo[viejo] for viejo in orden]
    n_wires = n_fusionado
    n_pub_in = len(publicas)
    n_prv_in = n_wires - 1 - 1 - n_pub_in
    if n_prv_in < 0:
        raise FormatoR1CSInvalido("la descomposicion de cables es invalida")

    compuesta = {
        "field_size": field_size,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_labels": n_wires,
        "n_constraints": len(restricciones_canon),
        "restricciones": restricciones_canon,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(compuesta)
    if not _verificar_satisfaccion(compuesta, testigo_canon):
        raise AssertionError("el testigo compuesto no satisface el .r1cs")

    nombres_fusion = {}
    for modulo, datos in ((1, m1), (2, m2)):
        for simbolo in (datos["simbolos"] or []):
            destino = indice[(modulo, simbolo["wire"])]
            nombres_fusion.setdefault(destino, set()).add(simbolo["nombre"])
    simbolos_final = []
    usados = set()
    for nuevo, viejo in enumerate(orden):
        if nuevo == 0:
            nombre = "one"
        else:
            candidatos = sorted(nombres_fusion.get(viejo, ()))
            base = "_".join(candidatos) if candidatos else "w%d" % viejo
            nombre = base
            sufijo = 1
            while nombre in usados:
                nombre = "%s_%d" % (base, sufijo)
                sufijo += 1
        usados.add(nombre)
        simbolos_final.append(
            {"id": nuevo, "wire": nuevo, "componente": 0, "nombre": nombre})

    r1cs = serializar_r1cs(compuesta)
    sym = serializar_sym(simbolos_final)
    wtns_nuevo = serializar_wtns(p, field_size, testigo_canon)
    publicas_canon = list(range(2, 2 + n_pub_in))
    auditoria = auditar_r1cs_binario(
        r1cs, sym.encode("utf-8"), wtns_nuevo, 1, publicas_canon, max_pasos)

    return {
        "metodo": "composicion_r1cs_dos_modulos",
        "p": p,
        "field_size": field_size,
        "n_wires_modulo_1": n1,
        "n_wires_modulo_2": n2,
        "n_wires_fusionado": n_fusionado,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_constraints": len(restricciones_canon),
        "frontera": [[w1, w2] for w1, w2 in pares],
        "mapa_fusion": [
            [modulo, cable, indice[(modulo, cable)]]
            for modulo, n in ((1, n1), (2, n2))
            for cable in range(n)],
        "orden_canonico": orden,
        "cable_salida_fusionado": salida,
        "cable_salida": 1,
        "publicas_fusionadas": publicas,
        "publicas": publicas_canon,
        "simbolos": simbolos_final,
        "r1cs_hex": r1cs.hex(),
        "sym": sym,
        "wtns_hex": wtns_nuevo.hex(),
        "testigo": testigo_canon,
        "clasificacion": auditoria["clasificacion"],
        "valores_salida": auditoria["valores_salida"],
        "num_valores_salida": auditoria["num_valores_salida"],
        "num_testigos_forjados": auditoria["num_testigos_forjados"],
        "testigo_forjado": auditoria["testigo_forjado"],
        "wtns_forjado_hex": auditoria["wtns_forjado_hex"],
        "auditoria": {
            "dimension_krull": auditoria["dimension_krull"],
            "multiplicidad": auditoria["multiplicidad"],
            "valores_salida": auditoria["valores_salida"],
            "num_valores_salida": auditoria["num_valores_salida"],
            "clasificacion": auditoria["clasificacion"],
            "num_testigos_forjados": auditoria["num_testigos_forjados"],
        },
        "verificado": True,
    }


def _lado_enlace_cadena(lado, k, simbolos_por_modulo, n_por_modulo, que):
    """Resuelve un extremo ``(modulo, cable)`` o ``"modulo:cable"``."""
    if isinstance(lado, (list, tuple)) and len(lado) == 2:
        modulo, cable = lado
    elif isinstance(lado, str) and ":" in lado:
        prefijo, resto = lado.split(":", 1)
        try:
            modulo = int(prefijo, 10)
        except ValueError:
            raise FormatoR1CSInvalido(
                "%s: prefijo de modulo invalido" % que)
        texto = resto.strip()
        cable = int(texto, 10) if texto.lstrip("-").isdigit() else texto
    else:
        raise FormatoR1CSInvalido(
            "%s debe ser (modulo, cable) o 'modulo:cable'" % que)
    if type(modulo) is not int or not 1 <= modulo <= k:
        raise FormatoR1CSInvalido(
            "%s: el modulo debe estar entre 1 y %d" % (que, k))
    cable = _cable_de_modulo(
        cable, modulo, simbolos_por_modulo[modulo], n_por_modulo[modulo], que)
    return modulo, cable


def _fusionar_cables_cadena(n_por_modulo, enlaces, simbolos_por_modulo, k):
    """Union-find de ``k`` modulos y asignacion densa determinista."""
    padre = {}

    def encontrar(nodo):
        padre.setdefault(nodo, nodo)
        raiz = nodo
        while padre[raiz] != raiz:
            raiz = padre[raiz]
        while padre[nodo] != raiz:
            siguiente = padre[nodo]
            padre[nodo] = raiz
            nodo = siguiente
        return raiz

    def unir(a, b):
        ra, rb = encontrar(a), encontrar(b)
        if ra == rb:
            return False
        if ra > rb:
            ra, rb = rb, ra
        padre[rb] = ra
        return True

    for modulo in range(1, k + 1):
        for cable in range(n_por_modulo[modulo]):
            encontrar((modulo, cable))
        unir((modulo, 0), (1, 0))

    pares = []
    vistos = set()
    for enlace in enlaces:
        if not isinstance(enlace, (list, tuple)) or len(enlace) != 2:
            raise FormatoR1CSInvalido(
                "cada enlace de frontera debe tener dos extremos")
        origen = _lado_enlace_cadena(
            enlace[0], k, simbolos_por_modulo, n_por_modulo,
            "extremo de frontera")
        destino = _lado_enlace_cadena(
            enlace[1], k, simbolos_por_modulo, n_por_modulo,
            "extremo de frontera")
        if origen[1] == 0 or destino[1] == 0:
            raise FormatoR1CSInvalido(
                "el cable constante no puede entrar en la frontera")
        if origen == destino:
            raise FormatoR1CSInvalido("un enlace no puede unir un cable consigo mismo")
        for nodo in (origen, destino):
            if nodo in vistos:
                raise FormatoR1CSInvalido(
                    "el cable %s aparece en mas de un enlace"
                    % ("%d:%d" % nodo))
            vistos.add(nodo)
        if not unir(origen, destino):
            raise FormatoR1CSInvalido("frontera redundante")
        pares.append((origen, destino))

    componentes = {}
    for nodo in list(padre):
        componentes.setdefault(encontrar(nodo), []).append(nodo)
    raiz_constante = encontrar((1, 0))
    orden_raices = [raiz_constante] + sorted(
        (raiz for raiz in componentes if raiz != raiz_constante),
        key=lambda raiz: min(componentes[raiz]))
    indice = {}
    for posicion, raiz in enumerate(orden_raices):
        for nodo in componentes[raiz]:
            indice[nodo] = posicion
    return indice, len(orden_raices), pares


def _resolver_referencia_cadena(valor, indice, simbolos_por_modulo,
                                n_por_modulo, n_fusionado, k, que):
    """Resuelve ``(mod, cable)``, ``"mod:cable"``, nombre o indice."""
    if isinstance(valor, (list, tuple)) and len(valor) == 2:
        modulo, cable = _lado_enlace_cadena(
            valor, k, simbolos_por_modulo, n_por_modulo, que)
        return indice[(modulo, cable)]
    if isinstance(valor, str) and ":" in valor:
        modulo, cable = _lado_enlace_cadena(
            valor, k, simbolos_por_modulo, n_por_modulo, que)
        return indice[(modulo, cable)]
    if isinstance(valor, str):
        candidatos = []
        for modulo in range(1, k + 1):
            for simbolo in (simbolos_por_modulo[modulo] or []):
                if simbolo["nombre"] == valor:
                    candidatos.append(indice[(modulo, simbolo["wire"])])
        candidatos = sorted(set(candidatos))
        if len(candidatos) != 1:
            raise FormatoR1CSInvalido(
                "%s %r es ambiguo o inexistente" % (que, valor))
        return candidatos[0]
    if type(valor) is int:
        if not 0 <= valor < n_fusionado:
            raise FormatoR1CSInvalido("%s fuera de rango" % que)
        return valor
    raise FormatoR1CSInvalido(
        "%s debe ser un cable, un nombre o una referencia (mod, cable)" % que)


def componer_cadena_r1cs(modulos, enlaces_frontera, var_salida,
                         vars_publicas=None, max_pasos=None):
    """H_ZK_28: compone ``k >= 2`` modulos R1CS y audita la salida.

    ``modulos`` es una lista de objetos ``{"r1cs", "sym", "wtns"}`` o ternas
    ``(r1cs, sym, wtns)``. ``enlaces_frontera`` es una lista de pares de
    extremos; cada extremo es ``(modulo, cable)`` o ``"modulo:cable"``, con
    ``modulo`` entre 1 y ``k`` y ``cable`` un indice o un nombre del ``.sym``
    de ese modulo. Los cables constantes ``0`` de todos los modulos se
    identifican automaticamente. Cada cable no constante puede aparecer en
    como maximo un enlace.

    Los testigos se fusionan cable a cable; si dos modulos discrepan en un
    cable identificado se lanza ``FronteraInconsistente``. La salida se
    coloca en el cable ``1`` de la composicion canonica y las entradas
    publicas a continuacion, igual que en la composicion binaria, de modo
    que el ``.r1cs`` emitido cumple la convencion iden3.
    """
    if not isinstance(modulos, (list, tuple)) or len(modulos) < 2:
        raise FormatoR1CSInvalido("hacen falta al menos dos modulos")
    k = len(modulos)
    normalizados = [_normalizar_modulo(modulo) for modulo in modulos]
    p = normalizados[0]["binario"]["p"]
    field_size = normalizados[0]["binario"]["field_size"]
    for datos in normalizados[1:]:
        if datos["binario"]["p"] != p:
            raise FormatoR1CSInvalido("los modulos tienen primos distintos")
        if datos["binario"]["field_size"] != field_size:
            raise FormatoR1CSInvalido(
                "los modulos tienen field_size distinto")

    n_por_modulo = {modulo: datos["binario"]["n_wires"]
                    for modulo, datos in enumerate(normalizados, start=1)}
    simbolos_por_modulo = {modulo: datos["simbolos"]
                           for modulo, datos in enumerate(normalizados,
                                                          start=1)}
    if enlaces_frontera is None:
        enlaces_frontera = []
    if not isinstance(enlaces_frontera, (list, tuple)):
        raise FormatoR1CSInvalido(
            "la frontera debe ser una lista de enlaces")

    indice, n_fusionado, pares = _fusionar_cables_cadena(
        n_por_modulo, enlaces_frontera, simbolos_por_modulo, k)

    restricciones = []
    for modulo, datos in enumerate(normalizados, start=1):
        for restriccion in datos["binario"]["restricciones"]:
            restricciones.append({
                campo: _remapear_combinacion(
                    restriccion[campo],
                    lambda cable, modulo=modulo: indice[(modulo, cable)], p)
                for campo in ("A", "B", "C")})

    valores = {}
    for modulo, datos in enumerate(normalizados, start=1):
        testigo = datos["wtns"]["witness"]
        for cable, valor in enumerate(testigo):
            destino = indice[(modulo, cable)]
            if destino in valores and valores[destino] != valor:
                raise FronteraInconsistente(
                    "los testigos no coinciden en el cable fusionado %d: "
                    "%d != %d" % (destino, valores[destino], valor))
            valores[destino] = valor
    if set(valores) != set(range(n_fusionado)):
        raise FormatoR1CSInvalido("la fusion deja cables sin testigo")
    testigo = [valores[i] for i in range(n_fusionado)]
    if testigo[0] % p != 1:
        raise FormatoWtnsInvalido("el cable constante no vale 1")

    salida = _resolver_referencia_cadena(
        var_salida, indice, simbolos_por_modulo, n_por_modulo, n_fusionado,
        k, "la salida")
    if salida == 0:
        raise FormatoR1CSInvalido("la salida no puede ser el cable constante")
    publicas = []
    if vars_publicas is not None:
        for valor in vars_publicas:
            cable = _resolver_referencia_cadena(
                valor, indice, simbolos_por_modulo, n_por_modulo,
                n_fusionado, k, "una variable publica")
            if cable in (0, salida):
                raise FormatoR1CSInvalido(
                    "la salida y el cable constante no son variables "
                    "publicas")
            if cable not in publicas:
                publicas.append(cable)
    publicas.sort()

    orden = [0, salida] + publicas + [
        i for i in range(n_fusionado) if i not in set([0, salida] + publicas)]
    posicion = {viejo: nuevo for nuevo, viejo in enumerate(orden)}
    restricciones_canon = [{
        campo: _remapear_combinacion(
            restriccion[campo], lambda cable: posicion[cable], p)
        for campo in ("A", "B", "C")}
        for restriccion in restricciones]
    testigo_canon = [testigo[viejo] for viejo in orden]
    n_wires = n_fusionado
    n_pub_in = len(publicas)
    n_prv_in = n_wires - 1 - 1 - n_pub_in
    if n_prv_in < 0:
        raise FormatoR1CSInvalido("la descomposicion de cables es invalida")

    compuesta = {
        "field_size": field_size,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_labels": n_wires,
        "n_constraints": len(restricciones_canon),
        "restricciones": restricciones_canon,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(compuesta)
    if not _verificar_satisfaccion(compuesta, testigo_canon):
        raise AssertionError("el testigo de la cadena no satisface el .r1cs")

    nombres_fusion = {}
    for modulo, datos in enumerate(normalizados, start=1):
        for simbolo in (datos["simbolos"] or []):
            destino = indice[(modulo, simbolo["wire"])]
            nombres_fusion.setdefault(destino, set()).add(simbolo["nombre"])
    simbolos_final = []
    usados = set()
    for nuevo, viejo in enumerate(orden):
        if nuevo == 0:
            nombre = "one"
        else:
            candidatos = sorted(nombres_fusion.get(viejo, ()))
            base = "_".join(candidatos) if candidatos else "w%d" % viejo
            nombre = base
            sufijo = 1
            while nombre in usados:
                nombre = "%s_%d" % (base, sufijo)
                sufijo += 1
        usados.add(nombre)
        simbolos_final.append(
            {"id": nuevo, "wire": nuevo, "componente": 0, "nombre": nombre})

    r1cs = serializar_r1cs(compuesta)
    sym = serializar_sym(simbolos_final)
    wtns_nuevo = serializar_wtns(p, field_size, testigo_canon)
    publicas_canon = list(range(2, 2 + n_pub_in))
    auditoria = auditar_r1cs_binario(
        r1cs, sym.encode("utf-8"), wtns_nuevo, 1, publicas_canon, max_pasos)

    return {
        "metodo": "composicion_r1cs_cadena",
        "p": p,
        "field_size": field_size,
        "n_modulos": k,
        "n_wires_modulos": [n_por_modulo[modulo]
                            for modulo in range(1, k + 1)],
        "n_wires_fusionado": n_fusionado,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_constraints": len(restricciones_canon),
        "frontera": [[[origen[0], origen[1]],
                      [destino[0], destino[1]]]
                     for origen, destino in pares],
        "mapa_fusion": [
            [modulo, cable, indice[(modulo, cable)]]
            for modulo in range(1, k + 1)
            for cable in range(n_por_modulo[modulo])],
        "orden_canonico": orden,
        "cable_salida_fusionado": salida,
        "cable_salida": 1,
        "publicas_fusionadas": publicas,
        "publicas": publicas_canon,
        "simbolos": simbolos_final,
        "r1cs_hex": r1cs.hex(),
        "sym": sym,
        "wtns_hex": wtns_nuevo.hex(),
        "testigo": testigo_canon,
        "clasificacion": auditoria["clasificacion"],
        "valores_salida": auditoria["valores_salida"],
        "num_valores_salida": auditoria["num_valores_salida"],
        "num_testigos_forjados": auditoria["num_testigos_forjados"],
        "testigo_forjado": auditoria["testigo_forjado"],
        "wtns_forjado_hex": auditoria["wtns_forjado_hex"],
        "auditoria": {
            "dimension_krull": auditoria["dimension_krull"],
            "multiplicidad": auditoria["multiplicidad"],
            "valores_salida": auditoria["valores_salida"],
            "num_valores_salida": auditoria["num_valores_salida"],
            "clasificacion": auditoria["clasificacion"],
            "num_testigos_forjados": auditoria["num_testigos_forjados"],
        },
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_30: composicion de un DAG de modulos R1CS con abanico y diagnostico
# de culpables por corte minimo de blindaje.
# ---------------------------------------------------------------------------

def _orden_topologico_modulos(k, pares):
    """Orden topologico determinista del grafo de modulos.

    ``pares`` son enlaces ``((modulo_origen, cable),
    (modulo_destino, cable))``. Se rechazan los autoenlaces y los ciclos.
    """
    adyacencia = {modulo: set() for modulo in range(1, k + 1)}
    grado_entrada = {modulo: 0 for modulo in range(1, k + 1)}
    for origen, destino in pares:
        if origen[0] == destino[0]:
            raise FormatoR1CSInvalido(
                "un enlace no puede conectar un modulo consigo mismo")
        if destino[0] not in adyacencia[origen[0]]:
            adyacencia[origen[0]].add(destino[0])
            grado_entrada[destino[0]] += 1
    disponibles = [modulo for modulo in range(1, k + 1)
                   if grado_entrada[modulo] == 0]
    orden = []
    while disponibles:
        modulo = disponibles.pop(0)
        orden.append(modulo)
        for vecino in sorted(adyacencia[modulo]):
            grado_entrada[vecino] -= 1
            if grado_entrada[vecino] == 0:
                disponibles.append(vecino)
        disponibles.sort()
    if len(orden) != k:
        raise FormatoR1CSInvalido(
            "el grafo de modulos contiene un ciclo")
    return orden


def _fusionar_cables_dag(n_por_modulo, aristas, simbolos_por_modulo, k):
    """Union-find de un DAG con abanico de fuentes.

    Cada cable de destino puede recibir como maximo un enlace. Un cable de
    origen puede alimentar varios destinos: eso es precisamente el abanico
    que no admite ``componer_cadena_r1cs``. Los cables constantes ``0`` se
    identifican entre todos los modulos.
    """
    padre = {}

    def encontrar(nodo):
        padre.setdefault(nodo, nodo)
        raiz = nodo
        while padre[raiz] != raiz:
            raiz = padre[raiz]
        while padre[nodo] != raiz:
            siguiente = padre[nodo]
            padre[nodo] = raiz
            nodo = siguiente
        return raiz

    def unir(a, b):
        ra, rb = encontrar(a), encontrar(b)
        if ra == rb:
            return False
        if ra > rb:
            ra, rb = rb, ra
        padre[rb] = ra
        return True

    for modulo in range(1, k + 1):
        for cable in range(n_por_modulo[modulo]):
            encontrar((modulo, cable))
        unir((modulo, 0), (1, 0))

    pares = []
    destinos = set()
    for arista in aristas:
        if not isinstance(arista, (list, tuple)) or len(arista) != 2:
            raise FormatoR1CSInvalido(
                "cada arista de frontera debe tener dos extremos")
        origen = _lado_enlace_cadena(
            arista[0], k, simbolos_por_modulo, n_por_modulo,
            "extremo de frontera")
        destino = _lado_enlace_cadena(
            arista[1], k, simbolos_por_modulo, n_por_modulo,
            "extremo de frontera")
        if origen[1] == 0 or destino[1] == 0:
            raise FormatoR1CSInvalido(
                "el cable constante no puede entrar en la frontera")
        if origen == destino:
            raise FormatoR1CSInvalido(
                "un enlace no puede unir un cable consigo mismo")
        if origen[0] == destino[0]:
            raise FormatoR1CSInvalido(
                "un enlace no puede conectar un modulo consigo mismo")
        if destino in destinos:
            raise FormatoR1CSInvalido(
                "el cable destino %s aparece en mas de un enlace"
                % ("%d:%d" % destino))
        destinos.add(destino)
        if not unir(origen, destino):
            raise FormatoR1CSInvalido("frontera redundante")
        pares.append((origen, destino))

    orden_topologico = _orden_topologico_modulos(k, pares)

    componentes = {}
    for nodo in list(padre):
        componentes.setdefault(encontrar(nodo), []).append(nodo)
    raiz_constante = encontrar((1, 0))
    orden_raices = [raiz_constante] + sorted(
        (raiz for raiz in componentes if raiz != raiz_constante),
        key=lambda raiz: min(componentes[raiz]))
    indice = {}
    for posicion, raiz in enumerate(orden_raices):
        for nodo in componentes[raiz]:
            indice[nodo] = posicion
    return indice, len(orden_raices), pares, orden_topologico


def _componer_dag_r1cs(nodos_modulos, aristas_frontera, var_salida,
                       vars_publicas=None, max_pasos=None, mascaras=()):
    """Implementacion interna de la composicion de un DAG R1CS."""
    if not isinstance(nodos_modulos, (list, tuple)) or not nodos_modulos:
        raise FormatoR1CSInvalido("hace falta al menos un modulo")
    k = len(nodos_modulos)
    normalizados = [_normalizar_modulo(modulo) for modulo in nodos_modulos]
    p = normalizados[0]["binario"]["p"]
    field_size = normalizados[0]["binario"]["field_size"]
    for datos in normalizados[1:]:
        if datos["binario"]["p"] != p:
            raise FormatoR1CSInvalido("los modulos tienen primos distintos")
        if datos["binario"]["field_size"] != field_size:
            raise FormatoR1CSInvalido(
                "los modulos tienen field_size distinto")

    n_por_modulo = {modulo: datos["binario"]["n_wires"]
                    for modulo, datos in enumerate(normalizados, start=1)}
    simbolos_por_modulo = {modulo: datos["simbolos"]
                           for modulo, datos in enumerate(normalizados,
                                                          start=1)}
    if aristas_frontera is None:
        aristas_frontera = []
    if not isinstance(aristas_frontera, (list, tuple)):
        raise FormatoR1CSInvalido(
            "la frontera debe ser una lista de aristas")

    indice, n_fusionado, pares, orden_topologico = _fusionar_cables_dag(
        n_por_modulo, aristas_frontera, simbolos_por_modulo, k)

    restricciones = []
    for modulo, datos in enumerate(normalizados, start=1):
        for restriccion in datos["binario"]["restricciones"]:
            restricciones.append({
                campo: _remapear_combinacion(
                    restriccion[campo],
                    lambda cable, modulo=modulo: indice[(modulo, cable)], p)
                for campo in ("A", "B", "C")})

    for modulo, cable, valor in mascaras:
        if modulo not in n_por_modulo:
            raise FormatoR1CSInvalido("mascara sobre un modulo inexistente")
        cable = _cable_de_modulo(
            cable, modulo, simbolos_por_modulo[modulo],
            n_por_modulo[modulo], "cable enmascarado")
        destino = indice[(modulo, cable)]
        restricciones.append({
            "A": [[destino, 1]],
            "B": [[0, 1]],
            "C": [[0, valor % p]],
        })

    valores = {}
    for modulo, datos in enumerate(normalizados, start=1):
        testigo = datos["wtns"]["witness"]
        for cable, valor in enumerate(testigo):
            destino = indice[(modulo, cable)]
            if destino in valores and valores[destino] != valor:
                raise FronteraInconsistente(
                    "los testigos no coinciden en el cable fusionado %d: "
                    "%d != %d" % (destino, valores[destino], valor))
            valores[destino] = valor
    if set(valores) != set(range(n_fusionado)):
        raise FormatoR1CSInvalido("la fusion deja cables sin testigo")
    testigo = [valores[i] for i in range(n_fusionado)]
    if testigo[0] % p != 1:
        raise FormatoWtnsInvalido("el cable constante no vale 1")

    salida = _resolver_referencia_cadena(
        var_salida, indice, simbolos_por_modulo, n_por_modulo, n_fusionado,
        k, "la salida")
    if salida == 0:
        raise FormatoR1CSInvalido("la salida no puede ser el cable constante")
    publicas = []
    if vars_publicas is not None:
        for valor in vars_publicas:
            cable = _resolver_referencia_cadena(
                valor, indice, simbolos_por_modulo, n_por_modulo,
                n_fusionado, k, "una variable publica")
            if cable in (0, salida):
                raise FormatoR1CSInvalido(
                    "la salida y el cable constante no son variables "
                    "publicas")
            if cable not in publicas:
                publicas.append(cable)
    publicas.sort()

    orden = [0, salida] + publicas + [
        i for i in range(n_fusionado) if i not in set([0, salida] + publicas)]
    posicion = {viejo: nuevo for nuevo, viejo in enumerate(orden)}
    restricciones_canon = [{
        campo: _remapear_combinacion(
            restriccion[campo], lambda cable: posicion[cable], p)
        for campo in ("A", "B", "C")}
        for restriccion in restricciones]
    testigo_canon = [testigo[viejo] for viejo in orden]
    n_wires = n_fusionado
    n_pub_in = len(publicas)
    n_prv_in = n_wires - 1 - 1 - n_pub_in
    if n_prv_in < 0:
        raise FormatoR1CSInvalido("la descomposicion de cables es invalida")

    compuesta = {
        "field_size": field_size,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_labels": n_wires,
        "n_constraints": len(restricciones_canon),
        "restricciones": restricciones_canon,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(compuesta)
    if not _verificar_satisfaccion(compuesta, testigo_canon):
        raise AssertionError("el testigo del DAG no satisface el .r1cs")

    nombres_fusion = {}
    for modulo, datos in enumerate(normalizados, start=1):
        for simbolo in (datos["simbolos"] or []):
            destino = indice[(modulo, simbolo["wire"])]
            nombres_fusion.setdefault(destino, set()).add(simbolo["nombre"])
    simbolos_final = []
    usados = set()
    for nuevo, viejo in enumerate(orden):
        if nuevo == 0:
            nombre = "one"
        else:
            candidatos = sorted(nombres_fusion.get(viejo, ()))
            base = "_".join(candidatos) if candidatos else "w%d" % viejo
            nombre = base
            sufijo = 1
            while nombre in usados:
                nombre = "%s_%d" % (base, sufijo)
                sufijo += 1
        usados.add(nombre)
        simbolos_final.append(
            {"id": nuevo, "wire": nuevo, "componente": 0, "nombre": nombre})

    r1cs = serializar_r1cs(compuesta)
    sym = serializar_sym(simbolos_final)
    wtns_nuevo = serializar_wtns(p, field_size, testigo_canon)
    publicas_canon = list(range(2, 2 + n_pub_in))
    auditoria = auditar_r1cs_binario(
        r1cs, sym.encode("utf-8"), wtns_nuevo, 1, publicas_canon, max_pasos)

    grados_entrada = {modulo: 0 for modulo in range(1, k + 1)}
    grados_salida = {modulo: 0 for modulo in range(1, k + 1)}
    fuentes = {}
    for origen, destino in pares:
        grados_entrada[destino[0]] += 1
        grados_salida[origen[0]] += 1
        fuentes.setdefault(origen, 0)
        fuentes[origen] += 1

    return {
        "metodo": "composicion_r1cs_dag",
        "p": p,
        "field_size": field_size,
        "n_modulos": k,
        "n_aristas": len(pares),
        "n_wires_modulos": [n_por_modulo[modulo]
                            for modulo in range(1, k + 1)],
        "n_wires_fusionado": n_fusionado,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_constraints": len(restricciones_canon),
        "n_mascaras": len(list(mascaras)),
        "frontera": [[[origen[0], origen[1]],
                      [destino[0], destino[1]]]
                     for origen, destino in pares],
        "aristas_frontera": [[[origen[0], origen[1]],
                              [destino[0], destino[1]]]
                             for origen, destino in pares],
        "orden_topologico": orden_topologico,
        "grados_entrada": [grados_entrada[modulo]
                           for modulo in range(1, k + 1)],
        "grados_salida": [grados_salida[modulo]
                          for modulo in range(1, k + 1)],
        "fuentes_con_abanico": sorted(
            [list(origen) for origen, cuenta in fuentes.items()
             if cuenta > 1]),
        "mapa_fusion": [
            [modulo, cable, indice[(modulo, cable)]]
            for modulo in range(1, k + 1)
            for cable in range(n_por_modulo[modulo])],
        "orden_canonico": orden,
        "cable_salida_fusionado": salida,
        "cable_salida": 1,
        "publicas_fusionadas": publicas,
        "publicas": publicas_canon,
        "simbolos": simbolos_final,
        "r1cs_hex": r1cs.hex(),
        "sym": sym,
        "wtns_hex": wtns_nuevo.hex(),
        "testigo": testigo_canon,
        "clasificacion": auditoria["clasificacion"],
        "valores_salida": auditoria["valores_salida"],
        "num_valores_salida": auditoria["num_valores_salida"],
        "num_testigos_forjados": auditoria["num_testigos_forjados"],
        "testigo_forjado": auditoria["testigo_forjado"],
        "wtns_forjado_hex": auditoria["wtns_forjado_hex"],
        "auditoria": {
            "dimension_krull": auditoria["dimension_krull"],
            "multiplicidad": auditoria["multiplicidad"],
            "valores_salida": auditoria["valores_salida"],
            "num_valores_salida": auditoria["num_valores_salida"],
            "clasificacion": auditoria["clasificacion"],
            "num_testigos_forjados": auditoria["num_testigos_forjados"],
        },
        "verificado": True,
    }


def componer_dag_r1cs(nodos_modulos, aristas_frontera, var_salida,
                      vars_publicas=None, max_pasos=None):
    """H_ZK_30: compone un DAG de modulos R1CS y audita la salida.

    A diferencia de ``componer_cadena_r1cs``, un cable de origen puede
    alimentar varios destinos (abanico). Cada cable de destino admite como
    maximo un enlace entrante y el grafo de modulos debe ser aciclico. Los
    testigos se fusionan cable a cable; una discrepancia lanza
    ``FronteraInconsistente``. La salida se coloca en el cable ``1`` y las
    entradas publicas a continuacion, igual que en la composicion canonica
    iden3.
    """
    return _componer_dag_r1cs(
        nodos_modulos, aristas_frontera, var_salida, vars_publicas,
        max_pasos)


def _auditar_modulo_local(datos, max_pasos=None):
    """Audita un modulo por separado con su salida en el cable 1."""
    binario = datos["binario"]
    publicas = list(range(2, 2 + binario["n_pub_in"]))
    return auditar_r1cs_binario(
        datos["r1cs_bytes"], datos["sym_bytes"], datos["wtns_bytes"],
        1, publicas, max_pasos)


def diagnosticar_culpables_dag(nodos_modulos, aristas_frontera, var_salida,
                               vars_publicas=None, max_pasos=None):
    """H_ZK_30: localiza modulos culpables y un corte minimo de blindaje.

    Primero audita cada modulo por separado: un modulo es ``culpable`` si
    por si solo admite dos valores de salida (``vulnerable_forjable``).
    Despues audita el DAG completo. Si ya es ``seguro_unico`` no hace falta
    cortar nada; los culpables quedan ``enmascarados`` por el contexto. Si
    no, enumera subconjuntos de culpables por cardinalidad creciente y, para
    cada uno, fija la salida de esos modulos al valor de su testigo y vuelve
    a auditar. El primer subconjunto que sella la salida global es el
    ``corte_minimo``; los culpables fuera de el son los ``enmascarados``.
    """
    if not isinstance(nodos_modulos, (list, tuple)) or not nodos_modulos:
        raise FormatoR1CSInvalido("hace falta al menos un modulo")
    normalizados = [_normalizar_modulo(modulo) for modulo in nodos_modulos]
    k = len(normalizados)

    auditorias_locales = []
    culpables = []
    for indice_modulo, datos in enumerate(normalizados, start=1):
        auditoria = _auditar_modulo_local(datos, max_pasos)
        entrada = {
            "modulo": indice_modulo,
            "clasificacion": auditoria["clasificacion"],
            "valores_salida": auditoria["valores_salida"],
            "num_valores_salida": auditoria["num_valores_salida"],
            "num_testigos_forjados": auditoria["num_testigos_forjados"],
        }
        auditorias_locales.append(entrada)
        if auditoria["clasificacion"] == "vulnerable_forjable":
            culpables.append(indice_modulo)

    global_sin_corte = _componer_dag_r1cs(
        nodos_modulos, aristas_frontera, var_salida, vars_publicas,
        max_pasos)

    probados = 0
    corte = None
    resultado_enmascarado = None
    if global_sin_corte["clasificacion"] == "seguro_unico":
        corte = []
        resultado_enmascarado = global_sin_corte
    else:
        from itertools import combinations

        for tamano in range(1, len(culpables) + 1):
            encontrado = False
            for subconjunto in combinations(culpables, tamano):
                mascaras = []
                for modulo in subconjunto:
                    testigo = normalizados[modulo - 1]["wtns"]["witness"]
                    if len(testigo) < 2:
                        raise FormatoWtnsInvalido(
                            "el modulo %d no tiene cable de salida" % modulo)
                    mascaras.append((modulo, 1, testigo[1]))
                resultado = _componer_dag_r1cs(
                    nodos_modulos, aristas_frontera, var_salida,
                    vars_publicas, max_pasos, mascaras)
                probados += 1
                if resultado["clasificacion"] == "seguro_unico":
                    corte = list(subconjunto)
                    resultado_enmascarado = resultado
                    encontrado = True
                    break
            if encontrado:
                break

    if corte is None:
        enmascarados = list(culpables)
        estado = "sin_corte"
    else:
        enmascarados = [modulo for modulo in culpables
                        if modulo not in set(corte)]
        estado = "sellado" if corte else "seguro_sin_corte"

    return {
        "metodo": "diagnostico_culpables_dag_r1cs",
        "p": normalizados[0]["binario"]["p"],
        "n_modulos": k,
        "n_aristas": len(global_sin_corte["aristas_frontera"]),
        "orden_topologico": global_sin_corte["orden_topologico"],
        "aristas_frontera": global_sin_corte["aristas_frontera"],
        "auditorias_locales": auditorias_locales,
        "culpables": culpables,
        "num_culpables": len(culpables),
        "clasificacion_sin_corte": global_sin_corte["clasificacion"],
        "valores_salida_sin_corte": global_sin_corte["valores_salida"],
        "num_testigos_forjados_sin_corte":
            global_sin_corte["num_testigos_forjados"],
        "corte_minimo": corte,
        "corte_minimo_tamano": None if corte is None else len(corte),
        "enmascarados": enmascarados,
        "num_subconjuntos_probados": probados,
        "estado": estado,
        "clasificacion_enmascarada": (
            None if resultado_enmascarado is None
            else resultado_enmascarado["clasificacion"]),
        "valores_salida_enmascarada": (
            None if resultado_enmascarado is None
            else resultado_enmascarado["valores_salida"]),
        "resultado_sin_corte": {
            "n_wires": global_sin_corte["n_wires"],
            "n_constraints": global_sin_corte["n_constraints"],
            "clasificacion": global_sin_corte["clasificacion"],
            "valores_salida": global_sin_corte["valores_salida"],
        },
        "resultado_enmascarado": (
            None if resultado_enmascarado is None
            else {
                "n_wires": resultado_enmascarado["n_wires"],
                "n_constraints": resultado_enmascarado["n_constraints"],
                "n_mascaras": resultado_enmascarado["n_mascaras"],
                "clasificacion": resultado_enmascarado["clasificacion"],
                "valores_salida": resultado_enmascarado["valores_salida"],
            }),
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_32: micro-red de energia sobre R1CS binario.
# ---------------------------------------------------------------------------

PRIMO_MICRORED_BN254 = (
    21888242871839275222246405745257275088548364400416034343698204186575808495617)

NOMBRES_MICRORED = ["one", "P_load", "V_src", "V", "I", "I_sq", "P_loss",
                    "P_true"]

# Testigo fisico canonico: V_src = 5, V = 2, I = 3, luego V_src - V - I = 0,
# P_true = V I = 6, la perdida es I^2 = 9 y el balance de fuente es
# V_src I = 15 = P_load + P_loss.
TESTIGO_MICRORED = [1, 6, 5, 2, 3, 9, 9, 6]


def _microred_binario(blindada):
    """Construye el ``binario`` R1CS de la micro-red (sellado o vulnerable)."""
    p = PRIMO_MICRORED_BN254
    restricciones = [
        {"A": [[4, 1]], "B": [[4, 1]], "C": [[5, 1]]},          # I I = I_sq
        {"A": [[5, 1]], "B": [[0, 1]], "C": [[6, 1]]},          # I_sq = P_loss
        {"A": [[3, 1]], "B": [[4, 1]], "C": [[7, 1]]},          # V I = P_true
        {"A": [[2, 1], [3, -1], [4, -1]], "B": [[0, 1]], "C": []},
    ]
    if blindada:
        # P_load = P_true y V_src I = P_load + P_loss sellan la conservacion.
        restricciones.append(
            {"A": [[1, 1]], "B": [[0, 1]], "C": [[7, 1]]})
        restricciones.append(
            {"A": [[2, 1]], "B": [[4, 1]], "C": [[1, 1], [6, 1]]})
    else:
        # Sin la ecuacion de fuente: P_load (P_load - P_true) = 0 deja libre
        # el valor fantasma P_load = 0.
        restricciones.append(
            {"A": [[1, 1]], "B": [[1, 1], [7, -1]], "C": []})
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": 8,
        "n_pub_out": 1,
        "n_pub_in": 3,
        "n_prv_in": 3,
        "n_labels": 8,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(8)),
    }
    validar_binario(binario)
    return binario, list(TESTIGO_MICRORED)


def construir_microred_r1cs_bn254(blindada=True):
    """H_ZK_32: serializa la micro-red de energia como ``.r1cs/.sym/.wtns``."""
    binario, testigo = _microred_binario(bool(blindada))
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_MICRORED)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_MICRORED),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _cable_por_nombre(simbolos, nombre):
    for simbolo in simbolos or []:
        if simbolo.get("nombre") == nombre:
            return simbolo.get("wire")
    raise FormatoR1CSInvalido(
        "el .sym no declara el cable %r" % (nombre,))


def _residuos_energia(cables, testigo, p):
    """Residuos exactos de Joule, entrega, medida y balance de fuente."""
    uno = testigo[0] % p
    if uno != 1:
        raise FormatoR1CSInvalido("el cable constante no vale 1")
    p_load = testigo[cables["P_load"]] % p
    v_src = testigo[cables["V_src"]] % p
    v = testigo[cables["V"]] % p
    corriente = testigo[cables["I"]] % p
    i_sq = testigo[cables["I_sq"]] % p
    p_loss = testigo[cables["P_loss"]] % p
    p_true = testigo[cables["P_true"]] % p
    joule = (corriente * corriente) % p
    return {
        "joule": (p_loss - joule) % p,
        "entrega": (p_true - v * corriente) % p,
        "medida": (i_sq - joule) % p,
        "balance": (v_src * corriente - (p_load + p_loss)) % p,
        "P_load": p_load,
        "potencia_disipada": joule,
        "potencia_entregada": (v * corriente) % p,
        "potencia_fuente": (v_src * corriente) % p,
    }


def auditar_energia_r1cs(r1cs_bytes, sym_bytes, wtns_bytes, max_pasos=None):
    """H_ZK_32: audita la conservacion de energia de una micro-red R1CS.

    Localiza por nombre los cables de la micro-red, comprueba los residuos
    fisicos del testigo original y audita la ambiguedad de la potencia de
    carga ``P_load``. Si el modelo omite la ecuacion de fuente, ``P_load``
    admite un segundo valor (``0``) con las mismas entradas publicas: el
    testigo forjado satisface el 100 % de las restricciones pero viola el
    balance energetico. Se clasifica ``vulnerable_forjable`` (RC 2). Si el
    modelo esta sellado, la potencia es unica y se clasifica
    ``seguro_unico`` (RC 0).
    """
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido("la auditoria de energia exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in ("P_load", "V_src", "V", "I", "I_sq",
                             "P_loss", "P_true")}
    cables["one"] = _cable_por_nombre(simbolos, "one")

    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la micro-red")

    residuos = _residuos_energia(cables, testigo, p)
    energia_original_valida = all(
        residuos[clave] == 0
        for clave in ("joule", "entrega", "medida", "balance"))

    salida = cables["P_load"]
    publicas = [cables["V_src"], cables["V"], cables["I"]]
    auditoria = auditar_r1cs_binario(
        r1cs_bytes, sym_bytes, wtns_bytes, salida, publicas, max_pasos)

    forjado = auditoria["testigo_forjado"]
    residuos_forjados = None
    energia_forjada_valida = None
    balance_fantasma = None
    if forjado is not None:
        residuos_forjados = _residuos_energia(cables, forjado, p)
        energia_forjada_valida = all(
            residuos_forjados[clave] == 0
            for clave in ("joule", "entrega", "medida", "balance"))
        balance_fantasma = residuos_forjados["balance"]

    energia_fantasma = bool(
        forjado is not None and auditoria["forjado_satisface_r1cs"]
        and not energia_forjada_valida)

    clasificacion = auditoria["clasificacion"]
    conservacion_energetica = bool(
        clasificacion == "seguro_unico" and energia_original_valida)
    codigo = 2 if clasificacion == "vulnerable_forjable" else 0

    return {
        "metodo": "auditoria_energia_microred_r1cs_tellegen_joule",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_MICRORED),
        "cables": cables,
        "witness_original": testigo,
        "testigo_valido": True,
        "residuos": residuos,
        "energia_original_valida": energia_original_valida,
        "var_salida": salida,
        "variables_publicas": publicas,
        "valores_salida": auditoria["valores_salida"],
        "num_valores_salida": auditoria["num_valores_salida"],
        "ambiguedad_de_salida": auditoria["ambiguedad_de_salida"],
        "dimension_krull": auditoria["dimension_krull"],
        "multiplicidad": auditoria["multiplicidad"],
        "testigo_forjado": forjado,
        "wtns_forjado_hex": auditoria["wtns_forjado_hex"],
        "wtns_forjado_sha256": auditoria["wtns_forjado_sha256"],
        "forjado_reparsea": auditoria["forjado_reparsea"],
        "forjado_satisface_r1cs": auditoria["forjado_satisface_r1cs"],
        "residuos_forjados": residuos_forjados,
        "energia_forjada_valida": energia_forjada_valida,
        "balance_fantasma": balance_fantasma,
        "energia_fantasma": energia_fantasma,
        "num_testigos_forjados": auditoria["num_testigos_forjados"],
        "clasificacion": clasificacion,
        "conservacion_energetica": conservacion_energetica,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_34: flujo de malla Thomson sobre R1CS binario.
# ---------------------------------------------------------------------------

NOMBRES_MALLA_THOMSON = (
    ["one", "P"]
    + ["I_%d" % arista for arista in range(5)]
    + ["S_%d" % arista for arista in range(5)]
)

CABLE_P_MALLA = 1
CABLES_I_MALLA = [2 + arista for arista in range(5)]
CABLES_S_MALLA = [7 + arista for arista in range(5)]


def _restriccion_lineal(terminos, n_wires, p):
    """Codifica ``sum a_i w_i = 0`` como ``(A . w)(one) = 0``."""
    coeficientes = {}
    for cable, valor in terminos:
        if cable < 0 or cable >= n_wires:
            raise FormatoR1CSInvalido("cable fuera de rango en la malla")
        coeficientes[cable] = (coeficientes.get(cable, 0) + valor) % p
    A = [[cable, valor] for cable, valor in sorted(coeficientes.items())
         if valor % p]
    return {"A": A, "B": [[0, 1]], "C": []}


def _malla_thomson_binario(blindada):
    """Construye el R1CS de la malla Thomson (sellado o sin KVL)."""
    from .thomson_malla import (ARISTAS_MALLA, CICLOS_MALLA,
                                INYECCIONES_MALLA, NUDOS_MALLA,
                                RESISTENCIAS_MALLA, _resolver_corrientes,
                                construir_malla_thomson)

    p = PRIMO_MICRORED_BN254
    red = construir_malla_thomson(p, RESISTENCIAS_MALLA, INYECCIONES_MALLA)
    R = red["resistencias"]
    J = red["inyecciones"]
    n_wires = len(NOMBRES_MALLA_THOMSON)

    restricciones = []
    for arista in range(5):
        restricciones.append({
            "A": [[CABLES_I_MALLA[arista], 1]],
            "B": [[CABLES_I_MALLA[arista], 1]],
            "C": [[CABLES_S_MALLA[arista], 1]],
        })
    for nudo in range(NUDOS_MALLA):
        terminos = [(0, -J[nudo])]
        for arista in range(5):
            if red["incidencia"][nudo][arista]:
                terminos.append((CABLES_I_MALLA[arista],
                                 red["incidencia"][nudo][arista]))
        restricciones.append(_restriccion_lineal(terminos, n_wires, p))
    terminos = [(CABLE_P_MALLA, 1)]
    for arista in range(5):
        terminos.append((CABLES_S_MALLA[arista], -R[arista]))
    restricciones.append(_restriccion_lineal(terminos, n_wires, p))
    if blindada:
        for ciclo in CICLOS_MALLA:
            restricciones.append(_restriccion_lineal(
                [(CABLES_I_MALLA[arista], R[arista]) for arista in ciclo],
                n_wires, p))

    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)

    estado = _resolver_corrientes(red, p)
    corrientes = list(estado["I"])
    testigo = [1, estado["P"]]
    testigo.extend(corrientes)
    testigo.extend([(corriente * corriente) % p for corriente in corrientes])
    return binario, testigo


def construir_malla_thomson_r1cs_bn254(blindada=True):
    """H_ZK_34: serializa la malla Thomson como ``.r1cs/.sym/.wtns``."""
    binario, testigo = _malla_thomson_binario(bool(blindada))
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_MALLA_THOMSON)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_MALLA_THOMSON),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _residuos_malla(cables, testigo, p):
    """Residuos exactos de KCL, Joule y KVL del testigo de malla."""
    from .thomson_malla import (ARISTAS_MALLA, CICLOS_MALLA,
                                INYECCIONES_MALLA, NUDOS_MALLA,
                                RESISTENCIAS_MALLA)

    uno = testigo[0] % p
    if uno != 1:
        raise FormatoWtnsInvalido("el cable constante no vale 1")
    corrientes = [testigo[cables["I_%d" % arista]] % p for arista in range(5)]
    cuadrados = [testigo[cables["S_%d" % arista]] % p for arista in range(5)]
    potencia = testigo[cables["P"]] % p
    incidencia = [[0] * 5 for _ in range(NUDOS_MALLA)]
    for arista, (u, v) in enumerate(ARISTAS_MALLA):
        incidencia[u][arista] = 1
        incidencia[v][arista] = -1
    kcl = []
    for nudo in range(NUDOS_MALLA):
        residuo = (-INYECCIONES_MALLA[nudo]) % p
        for arista in range(5):
            residuo = (residuo
                       + incidencia[nudo][arista] * corrientes[arista]) % p
        kcl.append(residuo)
    joule = (potencia
             - sum(RESISTENCIAS_MALLA[arista] * cuadrados[arista]
                   for arista in range(5))) % p
    kvl = []
    for ciclo in CICLOS_MALLA:
        kvl.append(sum(RESISTENCIAS_MALLA[arista] * corrientes[arista]
                       for arista in ciclo) % p)
    potencia_fisica = sum(RESISTENCIAS_MALLA[arista]
                          * corrientes[arista] * corrientes[arista]
                          for arista in range(5)) % p
    return {
        "kcl": kcl,
        "joule": joule,
        "kvl": kvl,
        "corrientes": corrientes,
        "cuadrados": cuadrados,
        "potencia": potencia,
        "potencia_fisica": potencia_fisica,
        "cuadrados_validos": all(
            cuadrados[arista] == corrientes[arista] * corrientes[arista] % p
            for arista in range(5)),
    }


def _corriente_circulante(corrientes, delta, p):
    """Comprueba que ``delta`` es un ciclo no nulo: ``B delta = 0``."""
    from .thomson_malla import ARISTAS_MALLA, NUDOS_MALLA

    incidencia = [[0] * 5 for _ in range(NUDOS_MALLA)]
    for arista, (u, v) in enumerate(ARISTAS_MALLA):
        incidencia[u][arista] = 1
        incidencia[v][arista] = -1
    return {
        "delta": delta,
        "no_nulo": any(valor % p for valor in delta),
        "kcl": [
            sum(incidencia[nudo][arista] * delta[arista]
                for arista in range(5)) % p
            for nudo in range(NUDOS_MALLA)
        ],
    }


def _sintetizar_corriente_circulante(binario, testigo, p):
    """Anade un ciclo ``delta`` al testigo y recalcula ``S_e`` y ``P``."""
    from .thomson_malla import CICLOS_MALLA, RESISTENCIAS_MALLA

    corrientes = [testigo[cable] % p for cable in CABLES_I_MALLA]
    potencia = testigo[CABLE_P_MALLA] % p
    for ciclo in CICLOS_MALLA:
        delta = [0] * 5
        for arista in ciclo:
            delta[arista] = 1
        nuevas = [(corrientes[arista] + delta[arista]) % p
                  for arista in range(5)]
        cuadrados = [(valor * valor) % p for valor in nuevas]
        potencia_nueva = sum(RESISTENCIAS_MALLA[arista] * cuadrados[arista]
                             for arista in range(5)) % p
        if potencia_nueva == potencia:
            continue
        candidato = list(testigo)
        for arista in range(5):
            candidato[CABLES_I_MALLA[arista]] = nuevas[arista]
            candidato[CABLES_S_MALLA[arista]] = cuadrados[arista]
        candidato[CABLE_P_MALLA] = potencia_nueva
        if _verificar_satisfaccion(binario, candidato):
            return candidato
    return None


def auditar_flujo_malla_r1cs(r1cs_bytes, sym_bytes, wtns_bytes,
                             max_pasos=None):
    """H_ZK_34: audita el flujo de malla Thomson de un R1CS binario.

    Localiza por nombre los cables ``P``, ``I_e`` y ``S_e``, comprueba los
    residuos de KCL, la definicion de Joule y las ecuaciones de ciclo (KVL)
    del testigo original. Despues calcula, con la base de Groebner del ideal
    R1CS, si cada forma de ciclo ``sum R_e I_e`` pertenece al ideal: eso
    decide si el modelo sella KVL o no.

    Si el modelo omite KVL, el ideal admite una corriente circulante
    ``delta in ker(B) \\ {0}``: se sintetiza un testigo forjado ``w'`` que
    respeta el 100 % de las restricciones y todas las inyecciones nodales
    externas, reparsea como ``.wtns`` v2, pero disipa mas potencia. Se
    clasifica ``vulnerable_forjable`` (RC 2) y se documenta el ciclo fantasma.
    Si el modelo esta sellado, ``P`` es unica y se clasifica
    ``seguro_unico`` (RC 0).
    """
    from .hilbert import auditar_hilbert
    from .nullstellensatz import MAX_PASOS_GROEBNER, serializar_polinomio
    from .polinomios import buchberger, dividir
    from .thomson_malla import CICLOS_MALLA, RESISTENCIAS_MALLA

    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido("la auditoria de malla exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_MALLA_THOMSON}

    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la malla Thomson")

    residuos = _residuos_malla(cables, testigo, p)
    flujo_original_valido = bool(
        all(residuo == 0 for residuo in residuos["kcl"])
        and residuos["joule"] == 0
        and residuos["cuadrados_validos"])

    if max_pasos is None:
        max_pasos = MAX_PASOS_GROEBNER
    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    constante = _ecuacion_constante(n_wires, p)
    base = buchberger([constante] + generadores, p, max_pasos)

    formas_ciclo = []
    for ciclo in CICLOS_MALLA:
        forma = _restriccion_a_polinomio(
            _restriccion_lineal([(CABLES_I_MALLA[arista],
                                  RESISTENCIAS_MALLA[arista])
                                 for arista in ciclo], n_wires, p),
            n_wires, p)
        resto = dividir(forma, base, p)[1]
        formas_ciclo.append({
            "ciclo": list(ciclo),
            "forma_normal": serializar_polinomio(resto),
            "kvl_sellada": not resto,
        })
    kvl_sellada = all(forma["kvl_sellada"] for forma in formas_ciclo)

    hilbert = auditar_hilbert([constante] + generadores, n_wires, p,
                              max_pasos)
    dimension_krull = hilbert["dimension_krull"]
    multiplicidad = hilbert["multiplicidad"]

    testigo_forjado = None
    if not kvl_sellada:
        testigo_forjado = _sintetizar_corriente_circulante(
            binario, testigo, p)
        if testigo_forjado is None:
            raise AssertionError(
                "un modelo sin KVL debe admitir corriente circulante")

    corriente_forjada = None
    corriente_circulante = None
    potencia_forjada = None
    disipacion_extra = None
    flujo_forjado_valido = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if testigo_forjado is not None:
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        forjado_satisface = _verificar_satisfaccion(binario, testigo_forjado)
        residuos_forjados = _residuos_malla(cables, testigo_forjado, p)
        potencia_forjada = residuos_forjados["potencia"]
        corriente_forjada = residuos_forjados["corrientes"]
        flujo_forjado_valido = bool(
            all(residuo == 0 for residuo in residuos_forjados["kcl"])
            and residuos_forjados["joule"] == 0
            and residuos_forjados["cuadrados_validos"])
        delta = [(corriente_forjada[arista]
                  - residuos["corrientes"][arista]) % p
                 for arista in range(5)]
        corriente_circulante = _corriente_circulante(delta, delta, p)
        corriente_circulante["kvl_forjada"] = residuos_forjados["kvl"]
        disipacion_extra = (potencia_forjada
                            - residuos["potencia_fisica"]) % p

    hay_fantasma = bool(
        testigo_forjado is not None
        and forjado_satisface
        and flujo_forjado_valido
        and corriente_circulante is not None
        and corriente_circulante["no_nulo"]
        and all(residuo == 0 for residuo in corriente_circulante["kcl"])
        and disipacion_extra)

    clasificacion = ("seguro_unico" if kvl_sellada
                     else "vulnerable_forjable")
    codigo = 0 if kvl_sellada else 2
    valores_salida = [residuos["potencia"]] if kvl_sellada else None
    num_valores_salida = 1 if kvl_sellada else p

    return {
        "metodo": "auditoria_flujo_malla_thomson_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_MALLA_THOMSON),
        "cables": cables,
        "witness_original": testigo,
        "residuos": {clave: valor for clave, valor in residuos.items()
                     if clave not in ("corrientes", "cuadrados")},
        "corrientes_originales": residuos["corrientes"],
        "potencia_original": residuos["potencia"],
        "flujo_original_valido": flujo_original_valido,
        "formas_ciclo": formas_ciclo,
        "kvl_sellada": kvl_sellada,
        "var_salida": cables["P"],
        "valores_salida": valores_salida,
        "num_valores_salida": num_valores_salida,
        "ambiguedad_de_salida": not kvl_sellada,
        "dimension_krull": dimension_krull,
        "multiplicidad": multiplicidad,
        "testigo_forjado": testigo_forjado,
        "corriente_forjada": corriente_forjada,
        "potencia_forjada": potencia_forjada,
        "disipacion_extra": disipacion_extra,
        "corriente_circulante": corriente_circulante,
        "flujo_forjado_valido": flujo_forjado_valido,
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_corriente_circulante": hay_fantasma,
        "num_testigos_forjados": (0 if testigo_forjado is None else 1),
        "resistencias": list(RESISTENCIAS_MALLA),
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_36: condensacion delta-estrella de Kennelly sobre R1CS binario.
# ---------------------------------------------------------------------------

NOMBRES_ESTRELLA_TRIANGULO = [
    "one", "P", "g_ab", "g_bc", "g_ca",
    "D_ab", "D_bc", "D_ca", "inv_ab",
]

CABLE_P_ESTRELLA = 1
CABLE_ONE_ESTRELLA = 0
CABLE_G_AB = 2
CABLE_G_BC = 3
CABLE_G_CA = 4
CABLE_D_AB = 5
CABLE_D_BC = 6
CABLE_D_CA = 7
CABLE_INV_AB = 8

# Estrella equivalente al triangulo (3, 6, 9): g_a = 2/3, g_b = 1, g_c = 1/3.
GA_ESTRELLA = Fraction(2, 3)
GB_ESTRELLA = Fraction(1)
GC_ESTRELLA = Fraction(1, 3)
TENSIONES_ESTRELLA = (Fraction(21), Fraction(10), Fraction(0))
COEFICIENTES_POTENCIA = (121, 100, 441)

CONDUCTANCIAS_CANONICAS = (Fraction(1, 3), Fraction(1, 6), Fraction(1, 9))
POTENCIA_CANONICA_ESTRELLA = 106

CONDUCTANCIAS_FORJADAS = (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
POTENCIA_FORJADA_ESTRELLA = 331


def _entero_estrella(valor, p):
    """Inmersion exacta de un racional en ``F_p``."""
    from .aritmetica import inv_mod

    valor = Fraction(valor)
    return valor.numerator % p * inv_mod(valor.denominator % p, p) % p


def _estrella_triangulo_binario(blindada):
    """Construye el R1CS de la condensacion delta-estrella (sellado o no)."""
    from .aritmetica import inv_mod

    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_ESTRELLA_TRIANGULO)
    ga = _entero_estrella(GA_ESTRELLA, p)
    gb = _entero_estrella(GB_ESTRELLA, p)
    gc = _entero_estrella(GC_ESTRELLA, p)

    restricciones = [
        {"A": [[CABLE_G_AB, 1]], "B": [[CABLE_G_BC, 1]],
         "C": [[CABLE_D_AB, 1]]},
        {"A": [[CABLE_G_BC, 1]], "B": [[CABLE_G_CA, 1]],
         "C": [[CABLE_D_BC, 1]]},
        {"A": [[CABLE_G_CA, 1]], "B": [[CABLE_G_AB, 1]],
         "C": [[CABLE_D_CA, 1]]},
        {"A": [[CABLE_G_AB, 1]], "B": [[CABLE_INV_AB, 1]],
         "C": [[CABLE_ONE_ESTRELLA, 1]]},
        _restriccion_lineal(
            [(CABLE_P_ESTRELLA, 1),
             (CABLE_G_AB, -COEFICIENTES_POTENCIA[0]),
             (CABLE_G_BC, -COEFICIENTES_POTENCIA[1]),
             (CABLE_G_CA, -COEFICIENTES_POTENCIA[2])], n_wires, p),
    ]
    if blindada:
        # Tres ecuaciones de Kennelly: g_a g_bc = g_b g_ca = g_c g_ab
        # = D_ab + D_bc + D_ca.
        for cable_g, constante in ((CABLE_G_BC, ga),
                                   (CABLE_G_CA, gb),
                                   (CABLE_G_AB, gc)):
            restricciones.append(_restriccion_lineal(
                [(cable_g, constante),
                 (CABLE_D_AB, -1), (CABLE_D_BC, -1),
                 (CABLE_D_CA, -1)], n_wires, p))

    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)

    gab, gbc, gca = CONDUCTANCIAS_CANONICAS
    dab = gab * gbc
    dbc = gbc * gca
    dca = gca * gab
    potencia = (COEFICIENTES_POTENCIA[0] * gab
                + COEFICIENTES_POTENCIA[1] * gbc
                + COEFICIENTES_POTENCIA[2] * gca)
    if potencia != POTENCIA_CANONICA_ESTRELLA:
        raise AssertionError("la potencia canonica no es 106")
    testigo = [
        1,
        _entero_estrella(potencia, p),
        _entero_estrella(gab, p),
        _entero_estrella(gbc, p),
        _entero_estrella(gca, p),
        _entero_estrella(dab, p),
        _entero_estrella(dbc, p),
        _entero_estrella(dca, p),
        _entero_estrella(1 / gab, p),
    ]
    return binario, testigo


def construir_estrella_triangulo_r1cs_bn254(blindada=True):
    """H_ZK_36: serializa la condensacion delta-estrella como R1CS."""
    binario, testigo = _estrella_triangulo_binario(bool(blindada))
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_ESTRELLA_TRIANGULO)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_ESTRELLA_TRIANGULO),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _residuos_estrella_triangulo(cables, testigo, p):
    """Residuos exactos de productos, inverso, potencia y Kennelly."""
    uno = testigo[cables["one"]] % p
    if uno != 1:
        raise FormatoWtnsInvalido("el cable constante no vale 1")
    gab = testigo[cables["g_ab"]] % p
    gbc = testigo[cables["g_bc"]] % p
    gca = testigo[cables["g_ca"]] % p
    dab = testigo[cables["D_ab"]] % p
    dbc = testigo[cables["D_bc"]] % p
    dca = testigo[cables["D_ca"]] % p
    inverso = testigo[cables["inv_ab"]] % p
    potencia = testigo[cables["P"]] % p
    ga = _entero_estrella(GA_ESTRELLA, p)
    gb = _entero_estrella(GB_ESTRELLA, p)
    gc = _entero_estrella(GC_ESTRELLA, p)
    suma_d = (dab + dbc + dca) % p
    potencia_esperada = (
        COEFICIENTES_POTENCIA[0] * gab
        + COEFICIENTES_POTENCIA[1] * gbc
        + COEFICIENTES_POTENCIA[2] * gca) % p
    return {
        "producto_ab": (dab - gab * gbc) % p,
        "producto_bc": (dbc - gbc * gca) % p,
        "producto_ca": (dca - gca * gab) % p,
        "inverso": (gab * inverso - uno) % p,
        "potencia": (potencia - potencia_esperada) % p,
        "kennelly_a": (ga * gbc - suma_d) % p,
        "kennelly_b": (gb * gca - suma_d) % p,
        "kennelly_c": (gc * gab - suma_d) % p,
        "conductancias": [gab, gbc, gca],
        "productos": [dab, dbc, dca],
        "inverso_valor": inverso,
        "potencia_valor": potencia,
        "suma_productos": suma_d,
        "productos_validos": (
            dab == gab * gbc % p and dbc == gbc * gca % p
            and dca == gca * gab % p),
        "inverso_valido": gab * inverso % p == uno,
        "kennelly_sellada": (ga * gbc % p == suma_d
                             and gb * gca % p == suma_d
                             and gc * gab % p == suma_d),
    }


def _sintetizar_triangulo_forjado(binario, testigo, p):
    """Forja ``g_ab = g_bc = g_ca = 1/2`` (misma suma, otra potencia)."""
    from .aritmetica import inv_mod

    mitad = inv_mod(2, p)
    cuarto = inv_mod(4, p)
    gab = gbc = gca = mitad
    dab = dbc = dca = cuarto
    potencia = (COEFICIENTES_POTENCIA[0] * gab
                + COEFICIENTES_POTENCIA[1] * gbc
                + COEFICIENTES_POTENCIA[2] * gca) % p
    candidato = [0] * len(NOMBRES_ESTRELLA_TRIANGULO)
    candidato[CABLE_ONE_ESTRELLA] = 1
    candidato[CABLE_P_ESTRELLA] = potencia
    candidato[CABLE_G_AB] = gab
    candidato[CABLE_G_BC] = gbc
    candidato[CABLE_G_CA] = gca
    candidato[CABLE_D_AB] = dab
    candidato[CABLE_D_BC] = dbc
    candidato[CABLE_D_CA] = dca
    candidato[CABLE_INV_AB] = inv_mod(gab, p)
    if not _verificar_satisfaccion(binario, candidato):
        raise AssertionError("la forja no satisface el modelo vulnerable")
    return candidato


def _formas_kennelly(n_wires, p):
    """Las tres ecuaciones de Kennelly como polinomios lineales."""
    ga = _entero_estrella(GA_ESTRELLA, p)
    gb = _entero_estrella(GB_ESTRELLA, p)
    gc = _entero_estrella(GC_ESTRELLA, p)
    formas = []
    for cable_g, constante in ((CABLE_G_BC, ga),
                               (CABLE_G_CA, gb),
                               (CABLE_G_AB, gc)):
        formas.append(_restriccion_a_polinomio(
            _restriccion_lineal(
                [(cable_g, constante),
                 (CABLE_D_AB, -1), (CABLE_D_BC, -1),
                 (CABLE_D_CA, -1)], n_wires, p), n_wires, p))
    return formas


def auditar_estrella_triangulo_r1cs(r1cs_bytes, sym_bytes, wtns_bytes,
                                    max_pasos=None):
    """H_ZK_36: audita la condensacion delta-estrella de un R1CS binario.

    Localiza los cables ``g_ab, g_bc, g_ca, D_ab, D_bc, D_ca, inv_ab, P``,
    comprueba los residuos de los tres productos, del inverso y de la
    potencia de disipacion ``P = 121 g_ab + 100 g_bc + 441 g_ca``.
    Despues reduce las tres formas de Kennelly modulo la base de Groebner
    del ideal R1CS: si las tres pertenecen al ideal, el modelo sella la
    equivalencia delta-estrella y ``P`` es unica (``seguro_unico``, RC 0).

    Si el modelo solo fija la suma de productos ``D_ab + D_bc + D_ca``, el
    ideal deja libres las conductancias y admite la forja
    ``(1/2, 1/2, 1/2)``, que respeta el 100 % de las restricciones y todas
    las entradas publicas, pero disipa ``331`` en lugar de ``106``. Se
    clasifica ``vulnerable_forjable`` (RC 2).
    """
    from .hilbert import auditar_hilbert
    from .nullstellensatz import MAX_PASOS_GROEBNER, serializar_polinomio
    from .polinomios import buchberger, dividir

    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria delta-estrella exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_ESTRELLA_TRIANGULO}

    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red delta-estrella")

    residuos = _residuos_estrella_triangulo(cables, testigo, p)
    original_valido = bool(
        residuos["productos_validos"] and residuos["inverso_valido"]
        and residuos["potencia"] == 0)

    if max_pasos is None:
        max_pasos = MAX_PASOS_GROEBNER
    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    constante = _ecuacion_constante(n_wires, p)
    base = buchberger([constante] + generadores, p, max_pasos)

    formas_kennelly = []
    for indice, forma in enumerate(_formas_kennelly(n_wires, p)):
        resto = dividir(forma, base, p)[1]
        formas_kennelly.append({
            "indice": indice,
            "forma_normal": serializar_polinomio(resto),
            "kennelly_sellada": not resto,
        })
    kennelly_sellada = all(forma["kennelly_sellada"]
                           for forma in formas_kennelly)

    hilbert = auditar_hilbert([constante] + generadores, n_wires, p,
                              max_pasos)
    dimension_krull = hilbert["dimension_krull"]
    multiplicidad = hilbert["multiplicidad"]

    testigo_forjado = None
    if not kennelly_sellada:
        testigo_forjado = _sintetizar_triangulo_forjado(
            binario, testigo, p)
        if testigo_forjado is None:
            raise AssertionError(
                "un modelo sin Kennelly debe admitir triangulo forjado")

    reservas_forjadas = None
    potencia_forjada = None
    diferencia_potencia = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if testigo_forjado is not None:
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        reservas_forjadas = _residuos_estrella_triangulo(
            cables, testigo_forjado, p)
        potencia_forjada = reservas_forjadas["potencia_valor"]
        diferencia_potencia = (
            potencia_forjada - residuos["potencia_valor"]) % p

    clasificacion = ("seguro_unico" if kennelly_sellada
                     else "vulnerable_forjable")
    codigo = 0 if kennelly_sellada else 2
    valores_salida = [residuos["potencia_valor"]] if kennelly_sellada else None
    num_valores_salida = 1 if kennelly_sellada else p

    return {
        "metodo": "auditoria_condensacion_estrella_triangulo_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_ESTRELLA_TRIANGULO),
        "cables": cables,
        "witness_original": testigo,
        "residuos": {clave: valor for clave, valor in residuos.items()
                     if clave not in ("conductancias", "productos")},
        "conductancias_originales": residuos["conductancias"],
        "productos_originales": residuos["productos"],
        "potencia_original": residuos["potencia_valor"],
        "original_valido": original_valido,
        "formas_kennelly": formas_kennelly,
        "kennelly_sellada": kennelly_sellada,
        "var_salida": cables["P"],
        "valores_salida": valores_salida,
        "num_valores_salida": num_valores_salida,
        "ambiguedad_de_salida": not kennelly_sellada,
        "dimension_krull": dimension_krull,
        "multiplicidad": multiplicidad,
        "testigo_forjado": testigo_forjado,
        "residuos_forjados": reservas_forjadas,
        "potencia_forjada": potencia_forjada,
        "diferencia_potencia": diferencia_potencia,
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(testigo_forjado is not None
                          and forjado_satisface
                          and diferencia_potencia),
        "num_testigos_forjados": (0 if testigo_forjado is None else 1),
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_38: dualidad plana y resonancia de Schur sobre R1CS binario (v1.9.0).
# ---------------------------------------------------------------------------

NOMBRES_SCHUR_R1CS = [
    "one", "det",
    "V0", "V1", "V2", "V3",
    "g01", "g02", "g03", "g12", "g13", "g23",
    "I01", "I02", "I03", "I12", "I13", "I23",
    "sq23", "invd",
]

CABLE_ONE_SCHUR = 0
CABLE_DET_SCHUR = 1
CABLE_V0_SCHUR = 2
CABLE_V1_SCHUR = 3
CABLE_V2_SCHUR = 4
CABLE_V3_SCHUR = 5
CABLE_G01_SCHUR = 6
CABLE_G02_SCHUR = 7
CABLE_G03_SCHUR = 8
CABLE_G12_SCHUR = 9
CABLE_G13_SCHUR = 10
CABLE_G23_SCHUR = 11
CABLE_I01_SCHUR = 12
CABLE_I02_SCHUR = 13
CABLE_I03_SCHUR = 14
CABLE_I12_SCHUR = 15
CABLE_I13_SCHUR = 16
CABLE_I23_SCHUR = 17
CABLE_SQ23_SCHUR = 18
CABLE_INVD_SCHUR = 19

# Aristas orientadas u < v: (conductancia, corriente, tension origen, tension
# destino).
ARISTAS_SCHUR_R1CS = [
    (CABLE_G01_SCHUR, CABLE_I01_SCHUR, CABLE_V0_SCHUR, CABLE_V1_SCHUR),
    (CABLE_G02_SCHUR, CABLE_I02_SCHUR, CABLE_V0_SCHUR, CABLE_V2_SCHUR),
    (CABLE_G03_SCHUR, CABLE_I03_SCHUR, CABLE_V0_SCHUR, CABLE_V3_SCHUR),
    (CABLE_G12_SCHUR, CABLE_I12_SCHUR, CABLE_V1_SCHUR, CABLE_V2_SCHUR),
    (CABLE_G13_SCHUR, CABLE_I13_SCHUR, CABLE_V1_SCHUR, CABLE_V3_SCHUR),
    (CABLE_G23_SCHUR, CABLE_I23_SCHUR, CABLE_V2_SCHUR, CABLE_V3_SCHUR),
]


def _entero_schur(valor, p):
    """Inmersion exacta de un racional en ``F_p``."""
    from .aritmetica import inv_mod

    valor = Fraction(valor)
    return valor.numerator % p * inv_mod(valor.denominator % p, p) % p


def _testigo_schur_fisico(p):
    """Testigo fisico canonico: ``g = 1`` y ``V = (0, 1, 1/2, 1/2)``."""
    mitad = _entero_schur(Fraction(1, 2), p)
    return [
        1, 8,
        0, 1, mitad, mitad,
        1, 1, 1, 1, 1, 1,
        p - 1, p - mitad, p - mitad, mitad, mitad, 0,
        1, _entero_schur(Fraction(1, 8), p),
    ]


def _testigo_schur_resonante(p, t):
    """Familia resonante ``det = 0``: ``V2 = 1 + t``, ``V3 = t``."""
    t %= p
    return [
        1, 0,
        0, 1, (1 + t) % p, t,
        1, p - 1, 1, 1, p - 1, 1,
        p - 1, (1 + t) % p, (-t) % p, (-t) % p, (t - 1) % p, 1,
        1, 1,
    ]


def _schur_r1cs_binario(blindada):
    """Construye el R1CS de H_ZK_38 (sellado con Bezout o vulnerable)."""
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_SCHUR_R1CS)

    restricciones = []
    for cable_g, cable_i, cable_u, cable_v in ARISTAS_SCHUR_R1CS:
        restricciones.append({
            "A": [[cable_g, 1]],
            "B": [[cable_u, 1], [cable_v, -1]],
            "C": [[cable_i, 1]],
        })
    restricciones.append(_restriccion_lineal(
        [(CABLE_I02_SCHUR, 1), (CABLE_I12_SCHUR, 1),
         (CABLE_I23_SCHUR, -1)], n_wires, p))
    restricciones.append(_restriccion_lineal(
        [(CABLE_I03_SCHUR, 1), (CABLE_I13_SCHUR, 1),
         (CABLE_I23_SCHUR, 1)], n_wires, p))
    restricciones.append({
        "A": [[CABLE_G02_SCHUR, 1], [CABLE_G12_SCHUR, 1],
              [CABLE_G23_SCHUR, 1]],
        "B": [[CABLE_G03_SCHUR, 1], [CABLE_G13_SCHUR, 1],
              [CABLE_G23_SCHUR, 1]],
        "C": [[CABLE_DET_SCHUR, 1], [CABLE_SQ23_SCHUR, 1]],
    })
    restricciones.append({
        "A": [[CABLE_G23_SCHUR, 1]],
        "B": [[CABLE_G23_SCHUR, 1]],
        "C": [[CABLE_SQ23_SCHUR, 1]],
    })
    restricciones.append(_restriccion_lineal(
        [(CABLE_V0_SCHUR, 1)], n_wires, p))
    restricciones.append(_restriccion_lineal(
        [(CABLE_V1_SCHUR, 1), (CABLE_ONE_SCHUR, -1)], n_wires, p))
    if blindada:
        restricciones.append({
            "A": [[CABLE_DET_SCHUR, 1]],
            "B": [[CABLE_INVD_SCHUR, 1]],
            "C": [[CABLE_ONE_SCHUR, 1]],
        })

    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def construir_simanzik_whitney_r1cs_bn254(blindada=True):
    """H_ZK_38: serializa la red K4 de Schur como R1CS binario."""
    binario = _schur_r1cs_binario(bool(blindada))
    testigo = _testigo_schur_fisico(binario["p"])
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError("el testigo fisico no satisface H_ZK_38")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_SCHUR_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_SCHUR_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _rango_schur(matriz, p):
    """Rango de una matriz sobre ``F_p``."""
    from .aritmetica import inv_mod

    A = [[x % p for x in fila] for fila in matriz]
    filas = len(A)
    columnas = len(A[0]) if A else 0
    rango = 0
    for columna in range(columnas):
        pivote = None
        for fila in range(rango, filas):
            if A[fila][columna] % p:
                pivote = fila
                break
        if pivote is None:
            continue
        A[rango], A[pivote] = A[pivote], A[rango]
        inverso = inv_mod(A[rango][columna] % p, p)
        A[rango] = [(x * inverso) % p for x in A[rango]]
        for fila in range(filas):
            if fila != rango and A[fila][columna] % p:
                factor = A[fila][columna] % p
                A[fila] = [(A[fila][k] - factor * A[rango][k]) % p
                           for k in range(columnas)]
        rango += 1
        if rango == filas:
            break
    return rango


def _nucleo_schur(matriz, p):
    """Vector no nulo del nucleo de una matriz 2x2 singular."""
    a, b = matriz[0][0] % p, matriz[0][1] % p
    c, d = matriz[1][0] % p, matriz[1][1] % p
    if a or b:
        candidato = [b, (-a) % p]
    elif c or d:
        candidato = [d, (-c) % p]
    else:
        candidato = [1, 0]
    if all(sum(matriz[i][j] * candidato[j] for j in range(2)) % p == 0
           for i in range(2)):
        from .aritmetica import inv_mod

        if candidato[0] % p:
            escala = inv_mod(candidato[0] % p, p)
            return [candidato[0] * escala % p,
                    candidato[1] * escala % p]
        if candidato[1] % p:
            escala = inv_mod(candidato[1] % p, p)
            return [candidato[0] * escala % p,
                    candidato[1] * escala % p]
        return candidato
    return None


def _residuos_schur(cables, testigo, p):
    """Residuos exactos de Ohm, KCL, determinante, cuadrado y Bezout."""
    from .aritmetica import inv_mod

    c = {nombre: testigo[cables[nombre]] % p
         for nombre in NOMBRES_SCHUR_R1CS}
    ohm = {}
    for cable_g, cable_i, cable_u, cable_v in ARISTAS_SCHUR_R1CS:
        clave = "ohm_%s" % NOMBRES_SCHUR_R1CS[cable_i][1:]
        ohm[clave] = (c[NOMBRES_SCHUR_R1CS[cable_i]]
                      - c[NOMBRES_SCHUR_R1CS[cable_g]]
                      * (c[NOMBRES_SCHUR_R1CS[cable_u]]
                         - c[NOMBRES_SCHUR_R1CS[cable_v]])) % p
    g02, g03 = c["g02"], c["g03"]
    g12, g13, g23 = c["g12"], c["g13"], c["g23"]
    fila_2 = (g02 + g12 + g23) % p
    fila_3 = (g03 + g13 + g23) % p
    producto = fila_2 * fila_3 % p
    det_wire = c["det"]
    sq23_wire = c["sq23"]
    det_calculado = (producto - g23 * g23) % p
    kcl_2 = (c["I02"] + c["I12"] - c["I23"]) % p
    kcl_3 = (c["I03"] + c["I13"] + c["I23"]) % p
    residuo_det = (producto - det_wire - sq23_wire) % p
    residuo_sq = (g23 * g23 - sq23_wire) % p
    residuo_bezout = (det_wire * c["invd"] - c["one"]) % p
    L_II = [[fila_2, (-g23) % p], [(-g23) % p, fila_3]]
    rango = _rango_schur(L_II, p)
    nulidad = 2 - rango
    nucleo = _nucleo_schur(L_II, p) if nulidad else None
    L_BI = [[(-g02) % p, (-g03) % p], [(-g12) % p, (-g13) % p]]
    imagen = None
    if nucleo is not None:
        imagen = [sum(L_BI[i][j] * nucleo[j] for j in range(2)) % p
                  for i in range(2)]
    potencia = 0
    for cable_g, cable_i, cable_u, cable_v in ARISTAS_SCHUR_R1CS:
        delta = (c[NOMBRES_SCHUR_R1CS[cable_u]]
                 - c[NOMBRES_SCHUR_R1CS[cable_v]]) % p
        potencia = (potencia
                    + c[NOMBRES_SCHUR_R1CS[cable_g]] * delta * delta) % p
    det_inverso = None
    if det_wire % p:
        det_inverso = inv_mod(det_wire % p, p)
    return {
        "ohm": ohm,
        "kcl_nodo_2": kcl_2,
        "kcl_nodo_3": kcl_3,
        "determinante": residuo_det,
        "cuadrado": residuo_sq,
        "bezout": residuo_bezout,
        "det_testigo": det_wire,
        "det_calculado": det_calculado,
        "sq23_testigo": sq23_wire,
        "sq23_calculado": g23 * g23 % p,
        "L_II": L_II,
        "rango_L_II": rango,
        "nulidad_L_II": nulidad,
        "nucleo_L_II": nucleo,
        "imagen_puertos": imagen,
        "fantasma_invisible": (imagen is not None
                               and all(x == 0 for x in imagen)),
        "det_inverso": det_inverso,
        "potencia_disipada": potencia,
        "conductancias": [c["g01"], c["g02"], c["g03"],
                          c["g12"], c["g13"], c["g23"]],
        "corrientes": [c["I01"], c["I02"], c["I03"],
                       c["I12"], c["I13"], c["I23"]],
        "tensiones": [c["V0"], c["V1"], c["V2"], c["V3"]],
        "ohm_valido": all(v == 0 for v in ohm.values()),
        "kcl_valida": kcl_2 == 0 and kcl_3 == 0,
        "det_valido": residuo_det == 0,
        "cuadrado_valido": residuo_sq == 0,
        "bezout_valido": residuo_bezout == 0,
    }


def _monico_schur(polinomio, p):
    """Forma canonica de un polinomio salvo multiplos escalares."""
    from .aritmetica import inv_mod

    if not polinomio:
        return ()
    clave = max(polinomio)
    escala = inv_mod(polinomio[clave] % p, p)
    return tuple(sorted((monomio, coef % p * escala % p)
                        for monomio, coef in polinomio.items()
                        if coef % p))


def _polinomio_bezout_schur(n_wires, p):
    return _restriccion_a_polinomio(
        {"A": [[CABLE_DET_SCHUR, 1]],
         "B": [[CABLE_INVD_SCHUR, 1]],
         "C": [[CABLE_ONE_SCHUR, 1]]}, n_wires, p)


def _en_span_schur(objetivo, generadores, p):
    """Pertenencia exacta a la envolvente lineal de los generadores."""
    monomios = sorted({monomio for f in generadores + [objetivo]
                       for monomio in f})
    indice = {monomio: i for i, monomio in enumerate(monomios)}

    def vector(f):
        fila = [0] * len(monomios)
        for monomio, coef in f.items():
            fila[indice[monomio]] = coef % p
        return fila

    filas = [vector(f) for f in generadores if f]
    objetivo_fila = vector(objetivo)
    rango = _rango_schur(filas, p) if filas else 0
    aumentada = _rango_schur(filas + [objetivo_fila], p) if filas else (
        0 if not any(objetivo_fila) else 1)
    return rango == aumentada


def auditar_simanzik_whitney_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_38: audita la red K4 de Schur con dualidad plana y Bezout.

    Reconstruye el laplaciano interior ``L_II`` desde las conductancias del
    testigo y comprueba las leyes de Ohm, las dos KCL interiores, el
    determinante ``det = (g02+g12+g23)(g03+g13+g23) - g23^2`` y el cuadrado
    ``sq23 = g23^2``. Despues decide si el ideal R1CS contiene la forma de
    Bezout ``det * invd - 1`` mediante pertenencia polinomica normalizada
    (coincidencia literal o envolvente lineal exacta); es una comprobacion
    suficiente, no una base de Groebner de 20 variables.

    * Si contiene Bezout, ``det`` es invertible para todo testigo: el
      complemento de Schur no resuena, la fibra interior es etale
      (``nulidad 0``, multiplicidad 1) y se devuelve ``RC 0`` con
      clasificacion ``schur_no_singular``.
    * Si no lo contiene, se sintetiza un testigo resonante con ``det = 0``
      (familia ``V2 = 1 + t``, ``V3 = t``) y se verifica que satisface el
      100 % del .r1cs. Las corrientes fantasma del nucleo ``(1, 1)`` no
      cambian las tensiones ni las corrientes de frontera, pero el estado
      interno deja de ser unico: ``RC 2`` y clasificacion
      ``vulnerable_resonancia_schur``.
    """
    from .aritmetica import inv_mod

    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria de Schur exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_SCHUR_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_SCHUR_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de Schur no siguen el orden canonico de 20 indices")

    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red de Schur")

    residuos = _residuos_schur(cables, testigo, p)
    if not (residuos["ohm_valido"] and residuos["kcl_valida"]
            and residuos["det_valido"] and residuos["cuadrado_valido"]):
        raise FormatoWtnsInvalido(
            "el testigo no cierra Ohm, KCL o el determinante")

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    bezout = _polinomio_bezout_schur(n_wires, p)
    monico = _monico_schur(bezout, p)
    bezout_en_generadores = monico in [
        _monico_schur(g, p) for g in generadores if g]
    bezout_en_span = _en_span_schur(bezout, generadores, p)
    bezout_sellado = bool(bezout_en_generadores or bezout_en_span)

    det = residuos["det_testigo"]
    certificado = bool(
        bezout_sellado and det % p
        and det * residuos["det_inverso"] % p == 1
        and residuos["bezout"] == 0)
    testigo_fantasma = None
    testigo_alterno = None
    residuos_fantasma = None
    residuos_alterno = None
    wtns_fantasma_hex = None
    wtns_fantasma_sha256 = None
    fantasma_reparsea = False
    fantasma_satisface = False
    alterno_satisface = False
    frontera_invariante = False
    internos_distintos = False

    if not bezout_sellado:
        testigo_fantasma = _testigo_schur_resonante(p, 1)
        testigo_alterno = _testigo_schur_resonante(p, 0)
        fantasma_satisface = _verificar_satisfaccion(
            binario, testigo_fantasma)
        alterno_satisface = _verificar_satisfaccion(
            binario, testigo_alterno)
        if not (fantasma_satisface and alterno_satisface):
            raise AssertionError(
                "un modelo sin Bezout debe admitir la familia resonante")
        wtns_fantasma = serializar_wtns(
            p, binario["field_size"], testigo_fantasma)
        wtns_fantasma_hex = wtns_fantasma.hex()
        wtns_fantasma_sha256 = hashlib.sha256(wtns_fantasma).hexdigest()
        reparseado = parsear_wtns(wtns_fantasma)
        validar_wtns_para_circuito(reparseado, binario)
        fantasma_reparsea = reparseado["witness"] == testigo_fantasma
        residuos_fantasma = _residuos_schur(
            cables, testigo_fantasma, p)
        residuos_alterno = _residuos_schur(cables, testigo_alterno, p)
        frontera = [CABLE_V0_SCHUR, CABLE_V1_SCHUR, CABLE_I01_SCHUR,
                    CABLE_DET_SCHUR]
        frontera_invariante = all(
            testigo_fantasma[cable] % p == testigo_alterno[cable] % p
            for cable in frontera)
        internos = [CABLE_V2_SCHUR, CABLE_V3_SCHUR, CABLE_I02_SCHUR,
                    CABLE_I03_SCHUR, CABLE_I12_SCHUR, CABLE_I13_SCHUR]
        internos_distintos = any(
            testigo_fantasma[cable] % p != testigo_alterno[cable] % p
            for cable in internos)

    clasificacion = ("schur_no_singular" if bezout_sellado
                     else "vulnerable_resonancia_schur")
    codigo = 0 if bezout_sellado else 2

    return {
        "metodo": "auditoria_simanzik_whitney_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_SCHUR_R1CS),
        "cables": cables,
        "witness_original": testigo,
        "residuos": {
            "ohm": residuos["ohm"],
            "kcl_nodo_2": residuos["kcl_nodo_2"],
            "kcl_nodo_3": residuos["kcl_nodo_3"],
            "determinante": residuos["determinante"],
            "cuadrado": residuos["cuadrado"],
            "bezout": residuos["bezout"],
            "ohm_valido": residuos["ohm_valido"],
            "kcl_valida": residuos["kcl_valida"],
            "det_valido": residuos["det_valido"],
            "cuadrado_valido": residuos["cuadrado_valido"],
        },
        "conductancias_originales": residuos["conductancias"],
        "corrientes_originales": residuos["corrientes"],
        "tensiones_originales": residuos["tensiones"],
        "det_original": det,
        "det_calculado": residuos["det_calculado"],
        "sq23_original": residuos["sq23_testigo"],
        "L_II_original": residuos["L_II"],
        "rango_L_II": residuos["rango_L_II"],
        "nulidad_L_II": residuos["nulidad_L_II"],
        "nucleo_L_II": residuos["nucleo_L_II"],
        "imagen_puertos_kernel": residuos["imagen_puertos"],
        "potencia_disipada": residuos["potencia_disipada"],
        "bezout_en_generadores": bezout_en_generadores,
        "bezout_en_span": bezout_en_span,
        "bezout_sellado": bezout_sellado,
        "certificado_bezout": certificado,
        "det_inverso": residuos["det_inverso"],
        "dimension_fibra_schur": 0 if bezout_sellado else 1,
        "multiplicidad_schur": 1 if bezout_sellado else None,
        "testigo_resonante": testigo_fantasma,
        "testigo_resonante_alterno": testigo_alterno,
        "residuos_resonante": (
            None if residuos_fantasma is None else {
                "det_testigo": residuos_fantasma["det_testigo"],
                "sq23_testigo": residuos_fantasma["sq23_testigo"],
                "rango_L_II": residuos_fantasma["rango_L_II"],
                "nulidad_L_II": residuos_fantasma["nulidad_L_II"],
                "nucleo_L_II": residuos_fantasma["nucleo_L_II"],
                "imagen_puertos": residuos_fantasma["imagen_puertos"],
                "potencia_disipada": residuos_fantasma[
                    "potencia_disipada"],
            }),
        "wtns_resonante_hex": wtns_fantasma_hex,
        "wtns_resonante_sha256": wtns_fantasma_sha256,
        "resonante_reparsea": fantasma_reparsea,
        "resonante_satisface_r1cs": fantasma_satisface,
        "alterno_satisface_r1cs": alterno_satisface,
        "frontera_invariante": frontera_invariante,
        "internos_distintos": internos_distintos,
        "hay_resonancia": bool(not bezout_sellado and fantasma_satisface),
        "num_testigos_resonantes": (0 if testigo_fantasma is None else 2),
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_40: flujos nulos en ningun lugar sobre R1CS binario (v2.0.0).
# ---------------------------------------------------------------------------

NOMBRES_FLUJOS_R1CS = [
    "one",
    "f01", "f02", "f03", "f12", "f13", "f23",
    "nu01", "nu02", "nu03", "nu12", "nu13", "nu23",
]

_CABLE_FLUJO = {nombre: indice
                for indice, nombre in enumerate(NOMBRES_FLUJOS_R1CS)}

# Aristas orientadas ``u < v``: (origen, destino, nombre del flujo).
ARISTAS_FLUJOS_R1CS = [
    (0, 1, "f01"),
    (0, 2, "f02"),
    (0, 3, "f03"),
    (1, 2, "f12"),
    (1, 3, "f13"),
    (2, 3, "f23"),
]

NODOS_FLUJOS_R1CS = 4


def _cable_flujo(nombre):
    return _CABLE_FLUJO[nombre]


def _terminos_kcl_flujos(nodos=NODOS_FLUJOS_R1CS):
    """Filas de la matriz de incidencia: ``+1`` sale, ``-1`` entra."""
    filas = []
    for vertice in range(nodos):
        fila = []
        for origen, destino, nombre in ARISTAS_FLUJOS_R1CS:
            if vertice == origen:
                fila.append((_cable_flujo(nombre), 1))
            elif vertice == destino:
                fila.append((_cable_flujo(nombre), -1))
        filas.append(fila)
    return filas


def _flujos_r1cs_binario(blindada):
    """Construye el R1CS de H_ZK_40 (KCL y Bezout, o solo KCL)."""
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_FLUJOS_R1CS)
    restricciones = [_restriccion_lineal(fila, n_wires, p)
                     for fila in _terminos_kcl_flujos()]
    if blindada:
        for _, _, nombre in ARISTAS_FLUJOS_R1CS:
            cable_f = _cable_flujo(nombre)
            cable_nu = _cable_flujo("nu" + nombre[1:])
            restricciones.append({
                "A": [[cable_f, 1]],
                "B": [[cable_nu, 1]],
                "C": [[_cable_flujo("one"), 1]],
            })
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _flujo_entero_a_testigo(p, flujos):
    """Inmersion de un flujo entero con sus inversos modulares."""
    from .aritmetica import inv_mod

    flujos = [valor % p for valor in flujos]
    inversos = [inv_mod(valor, p) if valor % p else 1 for valor in flujos]
    return [1] + flujos + inversos


def _testigo_flujo_valido(p):
    """Flujo circulante sin ceros: ``(3, -1, -2, 4, -1, 3)``."""
    return _flujo_entero_a_testigo(
        p, [3, -1, -2, 4, -1, 3])


def _testigo_flujo_forjado(p):
    """Flujo con la arista ``f23`` muerta: ``(3, -1, -2, 1, 2, 0)``."""
    return _flujo_entero_a_testigo(
        p, [3, -1, -2, 1, 2, 0])


# ---------------------------------------------------------------------------
# H_ZK_42: coloracion propia sobre K4 en F_p (v2.1.0).
# ---------------------------------------------------------------------------

NOMBRES_COLORACION_R1CS = [
    "one",
    "c0", "c1", "c2", "c3",
    "d01", "d02", "d03", "d12", "d13", "d23",
]

NOMBRES_COLORACION_FORJABLE = ["one", "c0", "c1", "c2", "c3"]

_CABLE_COLORACION = {nombre: indice
                     for indice, nombre in enumerate(NOMBRES_COLORACION_R1CS)}

# Aristas de K4 con el cable del inverso de la diferencia: (u, v, delta).
ARISTAS_COLORACION_R1CS = [
    (0, 1, "d01"),
    (0, 2, "d02"),
    (0, 3, "d03"),
    (1, 2, "d12"),
    (1, 3, "d13"),
    (2, 3, "d23"),
]



def _cable_coloracion(nombre):
    return _CABLE_COLORACION[nombre]


def _coloracion_r1cs_binario(blindada):
    """R1CS de coloracion propia de K4: Bezout por arista o una trivial."""
    p = PRIMO_MICRORED_BN254
    nombres = (NOMBRES_COLORACION_R1CS if blindada
               else NOMBRES_COLORACION_FORJABLE)
    n_wires = len(nombres)
    if blindada:
        restricciones = []
        for u, v, delta in ARISTAS_COLORACION_R1CS:
            restricciones.append({
                "A": [[_cable_coloracion("c%d" % u), 1],
                      [_cable_coloracion("c%d" % v), -1]],
                "B": [[_cable_coloracion(delta), 1]],
                "C": [[_cable_coloracion("one"), 1]],
            })
    else:
        # Sin los inversos solo queda una restriccion trivial de dominio.
        restricciones = [{
            "A": [[_cable_coloracion("one"), 1]],
            "B": [[_cable_coloracion("one"), 1]],
            "C": [[_cable_coloracion("one"), 1]],
        }]
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _testigo_coloracion_valido(p):
    """Coloracion propia ``(0, 1, 2, 3)`` con sus inversos de diferencia."""
    from .aritmetica import inv_mod

    colores = [0, 1, 2, 3]
    deltas = [inv_mod((colores[u] - colores[v]) % p, p)
              for u, v, _ in ARISTAS_COLORACION_R1CS]
    return [1] + colores + deltas


def construir_tutte_coloracion_r1cs_bn254(blindada=True):
    """H_ZK_42: serializa la coloracion propia de K4 como R1CS binario.

    Cables sellados: ``one, c0..c3, d01..d23`` (11). La variante blindada
    impone las seis restricciones de Bezout ``(c_u - c_v) * d_uv = 1``, una
    por arista. La forjable solo conserva una restriccion trivial de dominio
    y admite la coloracion monocromatica ``(1, 1, 1, 1)``.
    """
    binario = _coloracion_r1cs_binario(bool(blindada))
    testigo = _testigo_coloracion_valido(binario["p"])
    if blindada:
        nombres = list(NOMBRES_COLORACION_R1CS)
    else:
        nombres = list(NOMBRES_COLORACION_FORJABLE)
        testigo = testigo[:len(nombres)]
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError("la coloracion valida no satisface H_ZK_42")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(nombres)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": nombres,
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _coloraciones_propias(p, k=4):
    """Coloraciones propias de K4 en ``F_p``: ``p(p-1)(p-2)(p-3)``.

    ``K4`` exige cuatro colores distintos, de modo que el conteo se cierra
    exacto sin enumerar el cuerpo (``p`` es el primo de BN254).
    """
    total = 1
    for j in range(k):
        total *= p - j
    return total


def _residuos_coloracion(cables_colores, cables_delta, testigo, p):
    """Diferencias por arista, residuos de Bezout y aristas monocromaticas."""
    colores = {vertice: testigo[cables_colores["c%d" % vertice]] % p
               for vertice in range(4)}
    deltas = {}
    if cables_delta is not None:
        deltas = {delta: testigo[cables_delta[delta]] % p
                  for _, _, delta in ARISTAS_COLORACION_R1CS}
    diferencias = {}
    bezout = {}
    for u, v, delta in ARISTAS_COLORACION_R1CS:
        diferencia = (colores[u] - colores[v]) % p
        diferencias[delta] = diferencia
        if cables_delta is not None:
            bezout[delta] = (diferencia * deltas[delta] - 1) % p
    monocromaticas = sum(1 for valor in diferencias.values() if valor == 0)
    return {
        "colores": [colores[vertice] for vertice in range(4)],
        "deltas": ([deltas[delta] for _, _, delta in ARISTAS_COLORACION_R1CS]
                   if cables_delta is not None else None),
        "diferencias": diferencias,
        "bezout": bezout,
        "bezout_valido": (all(valor == 0 for valor in bezout.values())
                          if cables_delta is not None else False),
        "aristas_monocromaticas": monocromaticas,
        "coloracion_propia": monocromaticas == 0,
        "num_colores_distintos": len(set(colores.values())),
    }


def _polinomio_bezout_coloracion(delta, n_wires, p):
    u, v, _ = next(arista for arista in ARISTAS_COLORACION_R1CS
                   if arista[2] == delta)
    return _restriccion_a_polinomio(
        {"A": [[_cable_coloracion("c%d" % u), 1],
                [_cable_coloracion("c%d" % v), -1]],
         "B": [[_cable_coloracion(delta), 1]],
         "C": [[_cable_coloracion("one"), 1]]}, n_wires, p)


def auditar_tutte_coloracion_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_42: audita la coloracion propia de K4 sobre un R1CS binario.

    Reconstruye las diferencias de color por arista y decide, arista por
    arista, si el ideal R1CS contiene la forma de Bezout
    ``(c_u - c_v) * d_uv - 1`` por coincidencia polinomica normalizada o
    envolvente lineal exacta.

    * Con los seis sellos, ninguna coloracion puede igualar los extremos:
      la coloracion propia ``(0, 1, 2, 3)`` certifica ``RC 0`` y clasifica
      ``coloracion_propia_valida``.
    * Sin ellos se sintetiza la coloracion monocromatica ``(1, 1, 1, 1)``,
      que satisface el ``.r1cs`` con cero fallos y colapsa las seis aristas:
      ``RC 2`` y clasificacion ``vulnerable_coloracion_monocromatica``.
    """
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria de coloracion exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres_sym = [simbolo["nombre"] for simbolo in simbolos]
    if nombres_sym == list(NOMBRES_COLORACION_R1CS):
        nombres = list(NOMBRES_COLORACION_R1CS)
        con_deltas = True
    elif nombres_sym == list(NOMBRES_COLORACION_FORJABLE):
        nombres = list(NOMBRES_COLORACION_FORJABLE)
        con_deltas = False
    else:
        raise FormatoR1CSInvalido(
            "los cables de coloracion no siguen un orden canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in nombres}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(nombres)):
        raise FormatoR1CSInvalido(
            "los cables de coloracion no siguen el orden canonico")
    if binario["n_wires"] != len(nombres):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red de coloracion")

    cables_colores = {nombre: cables[nombre] for nombre in
                      ("c0", "c1", "c2", "c3")}
    cables_delta = ({delta: cables[delta]
                     for _, _, delta in ARISTAS_COLORACION_R1CS}
                    if con_deltas else None)
    residuos = _residuos_coloracion(
        cables_colores, cables_delta, testigo, p)

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]
    sellos = {}
    for _, _, delta in ARISTAS_COLORACION_R1CS:
        if con_deltas:
            bezout = _polinomio_bezout_coloracion(delta, n_wires, p)
            en_generadores = _monico_schur(bezout, p) in monicos
            en_span = _en_span_schur(bezout, generadores, p)
        else:
            en_generadores = False
            en_span = False
        sellos[delta] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellado": bool(en_generadores or en_span),
        }
    bezout_sellado = all(sello["sellado"] for sello in sellos.values())

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if bezout_sellado:
        certificado = bool(
            residuos["coloracion_propia"] and residuos["bezout_valido"])
    else:
        certificado = False
        colores = [1, 1, 1, 1]
        testigo_forjado = ([1] + colores + [1] * 6)[:len(nombres)]
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if not forjado_satisface:
            raise AssertionError(
                "un modelo sin Bezout debe admitir la coloracion monocromatica")
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = _residuos_coloracion(
            cables_colores, cables_delta, testigo_forjado, p)
        if residuos_forjado["aristas_monocromaticas"] != 6:
            raise AssertionError("la coloracion forjada no colapsa K4")

    clasificacion = ("coloracion_propia_valida" if bezout_sellado
                     else "vulnerable_coloracion_monocromatica")
    codigo = 0 if bezout_sellado else 2

    return {
        "metodo": "auditoria_tutte_coloracion_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": nombres,
        "cables": cables,
        "aristas": [[u, v, delta]
                    for u, v, delta in ARISTAS_COLORACION_R1CS],
        "coloraciones_propias": {
            "p": p,
            "total": _coloraciones_propias(p),
            "q_5": 120,
        },
        "witness_original": testigo,
        "colores_originales": residuos["colores"],
        "deltas_originales": residuos["deltas"],
        "residuos": {
            "diferencias": residuos["diferencias"],
            "bezout": residuos["bezout"],
            "bezout_valido": residuos["bezout_valido"],
        },
        "coloracion_propia": residuos["coloracion_propia"],
        "aristas_monocromaticas": residuos["aristas_monocromaticas"],
        "num_colores_distintos": residuos["num_colores_distintos"],
        "sellos_bezout": sellos,
        "bezout_sellado": bezout_sellado,
        "certificado_bezout": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "colores": residuos_forjado["colores"],
            "diferencias": residuos_forjado["diferencias"],
            "bezout": residuos_forjado["bezout"],
            "aristas_monocromaticas": residuos_forjado[
                "aristas_monocromaticas"],
            "coloracion_propia": residuos_forjado["coloracion_propia"],
            "num_colores_distintos": residuos_forjado[
                "num_colores_distintos"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not bezout_sellado and forjado_satisface),
        "num_aristas_muertas": (0 if residuos_forjado is None
                                else residuos_forjado[
                                    "aristas_monocromaticas"]),
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


def construir_tutte_flujos_r1cs_bn254(blindada=True):
    """H_ZK_40: serializa el circuito K4 de flujos como R1CS binario.

    Cables: ``one, f01..f23, nu01..nu23`` (13). La variante sellada anade
    las seis restricciones de Bezout ``f_e * nu_e = 1``; sin ellas el
    circuito solo impone las cuatro KCL y admite el flujo con ``f23 = 0``.
    """
    binario = _flujos_r1cs_binario(bool(blindada))
    testigo = _testigo_flujo_valido(binario["p"])
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError("el flujo valido no satisface H_ZK_40")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_FLUJOS_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_FLUJOS_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _rango_incidencia_flujos(p):
    """Rango exacto de la matriz de incidencia ``|V| x |E|``."""
    nodos = NODOS_FLUJOS_R1CS
    columnas = len(ARISTAS_FLUJOS_R1CS)
    matriz = [[0] * columnas for _ in range(nodos)]
    for columna, (origen, destino, _) in enumerate(ARISTAS_FLUJOS_R1CS):
        matriz[origen][columna] = 1
        matriz[destino][columna] = -1
    return _rango_schur(matriz, p)


def _residuos_flujos(cables, testigo, p):
    """Residuos exactos de KCL y Bezout, flujos e inversos."""
    c = {nombre: testigo[cables[nombre]] % p
         for nombre in NOMBRES_FLUJOS_R1CS}
    kcl = {}
    for vertice in range(NODOS_FLUJOS_R1CS):
        residuo = 0
        for origen, destino, nombre in ARISTAS_FLUJOS_R1CS:
            if vertice == origen:
                residuo += c[nombre]
            elif vertice == destino:
                residuo -= c[nombre]
        kcl["nodo_%d" % vertice] = residuo % p
    bezout = {}
    for _, _, nombre in ARISTAS_FLUJOS_R1CS:
        bezout[nombre] = (
            c[nombre] * c["nu" + nombre[1:]] - c["one"]) % p
    flujos = [c[nombre] for _, _, nombre in ARISTAS_FLUJOS_R1CS]
    inversos = [c["nu" + nombre[1:]] for _, _, nombre in ARISTAS_FLUJOS_R1CS]
    return {
        "kcl": kcl,
        "bezout": bezout,
        "flujos": flujos,
        "inversos": inversos,
        "kcl_valida": all(valor == 0 for valor in kcl.values()),
        "bezout_valido": all(valor == 0 for valor in bezout.values()),
        "flujo_sin_ceros": all(valor % p for valor in flujos),
        "num_ceros": sum(1 for valor in flujos if valor % p == 0),
    }


def _polinomio_bezout_flujo(nombre, n_wires, p):
    cable_f = _cable_flujo(nombre)
    cable_nu = _cable_flujo("nu" + nombre[1:])
    return _restriccion_a_polinomio(
        {"A": [[cable_f, 1]],
         "B": [[cable_nu, 1]],
         "C": [[_cable_flujo("one"), 1]]}, n_wires, p)


def auditar_tutte_flujos_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_40: audita flujos nulos en ningun lugar sobre K4.

    Reconstruye las cuatro KCL desde los cables ``f_e`` y decide, arista
    por arista, si el ideal R1CS contiene la forma de Bezout
    ``f_e * nu_e - 1`` por coincidencia polinomica normalizada o
    envolvente lineal exacta. Es una comprobacion suficiente, no una base
    de Groebner de trece variables.

    * Si las seis formas estan selladas, todo testigo tiene ``f_e != 0``:
      el flujo circula sin ceros, ``RC 0`` y clasificacion
      ``flujo_valido_sin_ceros``.
    * Si falta alguna, se sintetiza el flujo forjado ``f23 = 0`` (las
      cuatro KCL siguen cerrándose al 100 %), se serializa su ``.wtns``,
      se reparsea y se comprueba que el R1CS lo acepta: ``RC 2`` y
      clasificacion ``vulnerable_flujo_con_ceros``. Un puente forzaria el
      mismo desenlace: ningun ciclo lo atraviesa y todo flujo lo mata.
    """
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria de flujos exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_FLUJOS_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_FLUJOS_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de flujos no siguen el orden canonico de 13 indices")

    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red de flujos")

    residuos = _residuos_flujos(cables, testigo, p)
    if not residuos["kcl_valida"]:
        raise FormatoWtnsInvalido(
            "el testigo no conserva el flujo en algun nodo")

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]
    sellos = {}
    for _, _, nombre in ARISTAS_FLUJOS_R1CS:
        bezout = _polinomio_bezout_flujo(nombre, n_wires, p)
        en_generadores = _monico_schur(bezout, p) in monicos
        en_span = _en_span_schur(bezout, generadores, p)
        sellos[nombre] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellado": bool(en_generadores or en_span),
        }
    bezout_sellado = all(sello["sellado"] for sello in sellos.values())

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if bezout_sellado:
        certificado = bool(
            residuos["flujo_sin_ceros"] and residuos["bezout_valido"])
    else:
        certificado = False
        testigo_forjado = _testigo_flujo_forjado(p)
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if not forjado_satisface:
            raise AssertionError(
                "un modelo sin Bezout debe admitir el flujo forjado")
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = _residuos_flujos(cables, testigo_forjado, p)
        if not residuos_forjado["kcl_valida"]:
            raise AssertionError("el flujo forjado no conserva las KCL")

    clasificacion = ("flujo_valido_sin_ceros" if bezout_sellado
                     else "vulnerable_flujo_con_ceros")
    codigo = 0 if bezout_sellado else 2

    return {
        "metodo": "auditoria_tutte_flujos_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_FLUJOS_R1CS),
        "cables": cables,
        "aristas": [[origen, destino, nombre]
                    for origen, destino, nombre in ARISTAS_FLUJOS_R1CS],
        "rango_incidencia": _rango_incidencia_flujos(p),
        "dimension_ciclos": (len(ARISTAS_FLUJOS_R1CS)
                             - _rango_incidencia_flujos(p)),
        "witness_original": testigo,
        "flujos_originales": residuos["flujos"],
        "inversos_originales": residuos["inversos"],
        "residuos": {
            "kcl": residuos["kcl"],
            "bezout": residuos["bezout"],
            "kcl_valida": residuos["kcl_valida"],
            "bezout_valido": residuos["bezout_valido"],
        },
        "flujo_sin_ceros": residuos["flujo_sin_ceros"],
        "num_ceros": residuos["num_ceros"],
        "sellos_bezout": sellos,
        "bezout_sellado": bezout_sellado,
        "certificado_bezout": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "kcl": residuos_forjado["kcl"],
            "bezout": residuos_forjado["bezout"],
            "flujos": residuos_forjado["flujos"],
            "kcl_valida": residuos_forjado["kcl_valida"],
            "num_ceros": residuos_forjado["num_ceros"],
            "flujo_sin_ceros": residuos_forjado["flujo_sin_ceros"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not bezout_sellado and forjado_satisface),
        "num_aristas_muertas": (0 if residuos_forjado is None
                                else residuos_forjado["num_ceros"]),
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_45: conectividad de todas las terminales sobre K4 en F_p (v2.2.0).
#
# Un subgrafo de aristas elegidas es conexo si y solo si admite un flujo que
# inyecta 3 unidades en el vertice 0, extrae 1 en cada uno de los otros tres
# y solo usa aristas elegidas. La variable ``s_e`` marca la eleccion y
# ``f_e`` el flujo; sin el sello de activacion ``(1 - s_e) f_e = 0`` el
# circuito olvida la eleccion y certifica un subgrafo vacio con un flujo
# fantasma. El certificado conecta asi cada termino de ``R_G(p)``: un
# subgrafo aporta a la fiabilidad exactamente cuando el flujo se sostiene.
# ---------------------------------------------------------------------------

NOMBRES_CONECTIVIDAD_R1CS = [
    "one",
    "s01", "s02", "s03", "s12", "s13", "s23",
    "f01", "f02", "f03", "f12", "f13", "f23",
]

_CABLE_CONECTIVIDAD = {nombre: indice
                       for indice, nombre in enumerate(
                           NOMBRES_CONECTIVIDAD_R1CS)}

# Arista orientada ``u < v``: (origen, destino, seleccion, flujo).
ARISTAS_CONECTIVIDAD_R1CS = [
    (0, 1, "s01", "f01"),
    (0, 2, "s02", "f02"),
    (0, 3, "s03", "f03"),
    (1, 2, "s12", "f12"),
    (1, 3, "s13", "f13"),
    (2, 3, "s23", "f23"),
]

NODOS_CONECTIVIDAD_R1CS = 4

# El vertice 0 inyecta 3 unidades y cada otro vertice extrae 1.
SUMINISTRO_CONECTIVIDAD_R1CS = [3, -1, -1, -1]


def _cable_conectividad(nombre):
    return _CABLE_CONECTIVIDAD[nombre]


def _terminos_balance_conectividad(nodos=NODOS_CONECTIVIDAD_R1CS):
    """Filas ``salida - entrada - suministro = 0`` sobre el cable ``one``."""
    filas = []
    for vertice in range(nodos):
        fila = [(_cable_conectividad("one"),
                 -SUMINISTRO_CONECTIVIDAD_R1CS[vertice])]
        for origen, destino, _, flujo in ARISTAS_CONECTIVIDAD_R1CS:
            if vertice == origen:
                fila.append((_cable_conectividad(flujo), 1))
            elif vertice == destino:
                fila.append((_cable_conectividad(flujo), -1))
        filas.append(fila)
    return filas


def _conectividad_r1cs_binario(blindada):
    """R1CS de conectividad de K4: ``s_e`` booleana, balance y activacion."""
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_CONECTIVIDAD_R1CS)
    restricciones = []
    for _, _, seleccion, _ in ARISTAS_CONECTIVIDAD_R1CS:
        restricciones.append({
            "A": [[_cable_conectividad(seleccion), 1]],
            "B": [[_cable_conectividad(seleccion), 1],
                  [_cable_conectividad("one"), -1]],
            "C": [],
        })
    for fila in _terminos_balance_conectividad():
        restricciones.append(_restriccion_lineal(fila, n_wires, p))
    if blindada:
        for _, _, seleccion, flujo in ARISTAS_CONECTIVIDAD_R1CS:
            restricciones.append({
                "A": [[_cable_conectividad("one"), 1],
                      [_cable_conectividad(seleccion), -1]],
                "B": [[_cable_conectividad(flujo), 1]],
                "C": [],
            })
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _testigo_conectividad_valido():
    """Estrella en el vertice 0: ``s = f = (1, 1, 1, 0, 0, 0)``."""
    return [1] + [1, 1, 1, 0, 0, 0] + [1, 1, 1, 0, 0, 0]


def _testigo_conectividad_forjado():
    """Subgrafo vacio con flujo fantasma: ``s = 0`` y ``f`` inyectado."""
    return [1] + [0, 0, 0, 0, 0, 0] + [1, 1, 1, 0, 0, 0]


def construir_tutte_conectividad_r1cs_bn254(blindada=True):
    """H_ZK_45: serializa la conectividad de K4 como R1CS binario.

    Cables sellados: ``one, s01..s23, f01..f23`` (13). La variante blindada
    impone las seis restricciones de activacion ``(1 - s_e) f_e = 0``; sin
    ellas el circuito solo exige seleccion booleana y balance, de modo que
    ``s = 0`` con el flujo de la estrella pasa por conexo sin elegir arista.
    """
    binario = _conectividad_r1cs_binario(bool(blindada))
    testigo = _testigo_conectividad_valido()
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError("el testigo conectado no satisface H_ZK_45")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_CONECTIVIDAD_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_CONECTIVIDAD_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _componentes_conectividad(nodos, aristas):
    """Numero de componentes conexas de la seleccion ``aristas``."""
    padre = list(range(nodos))

    def raiz(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    for u, v in aristas:
        ru, rv = raiz(u), raiz(v)
        if ru != rv:
            padre[ru] = rv
    return len({raiz(i) for i in range(nodos)})


def _residuos_conectividad(cables, testigo, p):
    """Seleccion, flujos, balance, soporte y conectividad del testigo."""
    seleccion = {}
    flujos = {}
    for _, _, nombre_s, nombre_f in ARISTAS_CONECTIVIDAD_R1CS:
        seleccion[nombre_s] = testigo[cables[nombre_s]] % p
        flujos[nombre_f] = testigo[cables[nombre_f]] % p
    booleana = all(valor in (0, 1) for valor in seleccion.values())
    elegidas = [(u, v) for u, v, nombre_s, _ in ARISTAS_CONECTIVIDAD_R1CS
                if seleccion[nombre_s] == 1]
    componentes = _componentes_conectividad(
        NODOS_CONECTIVIDAD_R1CS, elegidas)
    balance = []
    for vertice in range(NODOS_CONECTIVIDAD_R1CS):
        neto = 0
        for origen, destino, _, nombre_f in ARISTAS_CONECTIVIDAD_R1CS:
            if vertice == origen:
                neto += flujos[nombre_f]
            elif vertice == destino:
                neto -= flujos[nombre_f]
        balance.append((neto - SUMINISTRO_CONECTIVIDAD_R1CS[vertice]) % p)
    soporte = [nombre_f for _, _, _, nombre_f in ARISTAS_CONECTIVIDAD_R1CS
               if flujos[nombre_f] != 0]
    fantasma = [nombre_f for _, _, nombre_s, nombre_f
                in ARISTAS_CONECTIVIDAD_R1CS
                if flujos[nombre_f] != 0 and seleccion[nombre_s] != 1]
    return {
        "seleccion": [seleccion[nombre_s] for _, _, nombre_s, _
                      in ARISTAS_CONECTIVIDAD_R1CS],
        "flujos": [flujos[nombre_f] for _, _, _, nombre_f
                   in ARISTAS_CONECTIVIDAD_R1CS],
        "booleana": booleana,
        "balance": balance,
        "balance_valido": all(valor == 0 for valor in balance),
        "aristas_elegidas": [list(arista) for arista in elegidas],
        "componentes": componentes,
        "conectado": componentes == 1,
        "soporte_flujo": soporte,
        "aristas_fantasma": fantasma,
        "soporte_elegido": not fantasma,
    }


def _polinomio_activacion_conectividad(seleccion, flujo, n_wires, p):
    return _restriccion_a_polinomio(
        {"A": [[_cable_conectividad("one"), 1],
               [_cable_conectividad(seleccion), -1]],
         "B": [[_cable_conectividad(flujo), 1]],
         "C": []}, n_wires, p)


def auditar_tutte_conectividad_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_45: audita la conectividad de K4 sobre un R1CS binario.

    Reconstruye la seleccion ``s_e`` y el flujo ``f_e`` y decide, arista por
    arista, si el ideal R1CS contiene la forma de activacion
    ``(1 - s_e) f_e`` por coincidencia polinomica normalizada o envolvente
    lineal exacta.

    * Con los seis sellos, el testigo de la estrella deja todo vertice
      alcanzable desde el 0: ``RC 0`` y clasificacion
      ``conectividad_certificada``.
    * Sin ellos se sintetiza el subgrafo vacio ``s = 0`` con el flujo
      fantasma ``f = (1, 1, 1, 0, 0, 0)``: satisface el ``.r1cs`` y deja
      cuatro componentes, ``RC 2`` y clasificacion
      ``vulnerable_conectividad_forjada``.
    """
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria de conectividad exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_CONECTIVIDAD_R1CS):
        raise FormatoR1CSInvalido(
            "los cables de conectividad no siguen el orden canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_CONECTIVIDAD_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_CONECTIVIDAD_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de conectividad no siguen el orden canonico")
    if binario["n_wires"] != len(NOMBRES_CONECTIVIDAD_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red de conectividad")

    residuos = _residuos_conectividad(cables, testigo, p)

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]
    sellos = {}
    for _, _, seleccion, flujo in ARISTAS_CONECTIVIDAD_R1CS:
        objetivo = _polinomio_activacion_conectividad(
            seleccion, flujo, n_wires, p)
        en_generadores = _monico_schur(objetivo, p) in monicos
        en_span = _en_span_schur(objetivo, generadores, p)
        sellos[flujo] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellado": bool(en_generadores or en_span),
        }
    activacion_sellada = all(sello["sellado"] for sello in sellos.values())

    certificado = bool(
        activacion_sellada
        and residuos["booleana"]
        and residuos["balance_valido"]
        and residuos["soporte_elegido"]
        and residuos["conectado"])

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if not activacion_sellada:
        testigo_forjado = _testigo_conectividad_forjado()
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if not forjado_satisface:
            raise AssertionError(
                "un modelo sin activacion debe admitir la conectividad "
                "fantasma")
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = _residuos_conectividad(
            cables, testigo_forjado, p)
        if residuos_forjado["componentes"] != NODOS_CONECTIVIDAD_R1CS:
            raise AssertionError(
                "la forja no deja K4 totalmente desconectado")
        if not residuos_forjado["aristas_fantasma"]:
            raise AssertionError("la forja no usa flujo fantasma")

    clasificacion = ("conectividad_certificada" if activacion_sellada
                     else "vulnerable_conectividad_forjada")
    codigo = 0 if activacion_sellada else 2

    return {
        "metodo": "auditoria_tutte_conectividad_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_CONECTIVIDAD_R1CS),
        "cables": cables,
        "aristas": [[u, v, seleccion, flujo]
                    for u, v, seleccion, flujo
                    in ARISTAS_CONECTIVIDAD_R1CS],
        "nodos": NODOS_CONECTIVIDAD_R1CS,
        "suministro": list(SUMINISTRO_CONECTIVIDAD_R1CS),
        "witness_original": testigo,
        "seleccion_original": residuos["seleccion"],
        "flujos_originales": residuos["flujos"],
        "booleana": residuos["booleana"],
        "balance": residuos["balance"],
        "balance_valido": residuos["balance_valido"],
        "aristas_elegidas": residuos["aristas_elegidas"],
        "componentes": residuos["componentes"],
        "conectado": residuos["conectado"],
        "soporte_flujo": residuos["soporte_flujo"],
        "aristas_fantasma": residuos["aristas_fantasma"],
        "soporte_elegido": residuos["soporte_elegido"],
        "sellos_activacion": sellos,
        "activacion_sellada": activacion_sellada,
        "certificado_conectividad": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "seleccion": residuos_forjado["seleccion"],
            "flujos": residuos_forjado["flujos"],
            "componentes": residuos_forjado["componentes"],
            "conectado": residuos_forjado["conectado"],
            "aristas_elegidas": residuos_forjado["aristas_elegidas"],
            "soporte_flujo": residuos_forjado["soporte_flujo"],
            "aristas_fantasma": residuos_forjado["aristas_fantasma"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not activacion_sellada and forjado_satisface),
        "num_aristas_fantasma": (0 if residuos_forjado is None
                                 else len(residuos_forjado[
                                     "aristas_fantasma"])),
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_48: flujo sin ceros en Z_4 sobre K4 en R1CS binario (v2.3.0).
#
# Cada arista transporta ``f_e = f_{e,0} + 2 f_{e,1}`` con bits booleanos,
# de modo que ``f_e`` recorre ``{0, 1, 2, 3}``. La KCL se impone modulo 4
# con dos bits de cociente con signo por vertice, ``q_v = q_{v,+} - q_{v,-}``
# y ``q_{v,\pm} = q_{v,\pm,0} + 2 q_{v,\pm,1}``; la fila lineal
# ``sum_e +- f_e - 4 q_v = 0`` fija la conservacion exacta en ``Z_4``. El
# sello ``(1 - f_{e,0})(1 - f_{e,1}) = 0`` prohibe ``f_e = 0``. Sin el, el
# flujo nulo satisface toda la red y certifica un flujo con seis ceros.
# ---------------------------------------------------------------------------

NOMBRES_FLUJO_SIN_CEROS_R1CS = (
    ["one"]
    + ["f%d%d" % (indice, bit)
       for indice in range(6) for bit in (0, 1)]
    + ["qp%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
    + ["qm%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
)

_CABLE_FLUJO_SIN_CEROS = {
    nombre: indice
    for indice, nombre in enumerate(NOMBRES_FLUJO_SIN_CEROS_R1CS)
}

# Arista orientada ``u < v`` con su indice canonico ``e``.
ARISTAS_FLUJO_SIN_CEROS_R1CS = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]

NODOS_FLUJO_SIN_CEROS_R1CS = 4


def _cable_flujo_sin_ceros(nombre):
    return _CABLE_FLUJO_SIN_CEROS[nombre]


def _cable_bit_flujo(indice, bit):
    return _cable_flujo_sin_ceros("f%d%d" % (indice, bit))


def _cable_cociente(vertice, signo, bit):
    return _cable_flujo_sin_ceros(
        "%s%d%d" % ("qp" if signo else "qm", vertice, bit))


def _terminos_kcl_flujo_sin_ceros(nodos=NODOS_FLUJO_SIN_CEROS_R1CS):
    """Filas ``sum_e +- f_e - 4 q_v = 0`` con ``f_e`` y ``q_v`` en bits."""
    filas = []
    for vertice in range(nodos):
        fila = []
        for origen, destino, indice in ARISTAS_FLUJO_SIN_CEROS_R1CS:
            if vertice == origen:
                signo = 1
            elif vertice == destino:
                signo = -1
            else:
                continue
            fila.append((_cable_bit_flujo(indice, 0), signo))
            fila.append((_cable_bit_flujo(indice, 1), 2 * signo))
        fila.append((_cable_cociente(vertice, True, 0), -4))
        fila.append((_cable_cociente(vertice, True, 1), -8))
        fila.append((_cable_cociente(vertice, False, 0), 4))
        fila.append((_cable_cociente(vertice, False, 1), 8))
        filas.append(fila)
    return filas


def _booleana_flujo_sin_ceros(nombre):
    cable = _cable_flujo_sin_ceros(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1],
              [_cable_flujo_sin_ceros("one"), -1]],
        "C": [],
    }


def _flujo_sin_ceros_r1cs_binario(blindada):
    """R1CS del flujo mod 4: bits, KCL con cocientes y sellos de no cero."""
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_FLUJO_SIN_CEROS_R1CS)
    restricciones = []
    for nombre in NOMBRES_FLUJO_SIN_CEROS_R1CS[1:]:
        restricciones.append(_booleana_flujo_sin_ceros(nombre))
    for fila in _terminos_kcl_flujo_sin_ceros():
        restricciones.append(_restriccion_lineal(fila, n_wires, p))
    if blindada:
        for _, _, indice in ARISTAS_FLUJO_SIN_CEROS_R1CS:
            restricciones.append({
                "A": [[_cable_flujo_sin_ceros("one"), 1],
                      [_cable_bit_flujo(indice, 0), -1]],
                "B": [[_cable_flujo_sin_ceros("one"), 1],
                      [_cable_bit_flujo(indice, 1), -1]],
                "C": [],
            })
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _testigo_flujo_sin_ceros_valido():
    """Flujo ``f = (1, 2, 1, 3, 2, 1)`` con ``q = (1, 1, -1, -1)``."""
    flujos = (1, 2, 1, 3, 2, 1)
    bits = []
    for valor in flujos:
        bits.extend((valor % 2, valor // 2))
    cocientes = (1, 1, -1, -1)
    positivos = []
    negativos = []
    for valor in cocientes:
        magnitud = abs(valor)
        positivos.extend((magnitud % 2, magnitud // 2) if valor > 0
                         else (0, 0))
        negativos.extend((magnitud % 2, magnitud // 2) if valor < 0
                         else (0, 0))
    return [1] + bits + positivos + negativos


def _testigo_flujo_sin_ceros_forjado():
    """Flujo nulo ``f = 0`` con todos los cocientes en cero."""
    return [1] + [0] * (len(NOMBRES_FLUJO_SIN_CEROS_R1CS) - 1)


def construir_tutte_flujo_sin_ceros_r1cs_bn254(blindada=True):
    """H_ZK_48: serializa el flujo mod 4 de K4 como R1CS binario.

    Cables sellados: ``one``, doce bits de flujo ``f00..f51``, ocho bits
    ``qp00..qp31`` y ocho bits ``qm00..qm31`` (29). La variante blindada
    impone seis sellos ``(1 - f_{e,0})(1 - f_{e,1}) = 0``; sin ellos el
    flujo nulo satisface las 32 restricciones restantes.
    """
    binario = _flujo_sin_ceros_r1cs_binario(bool(blindada))
    testigo = _testigo_flujo_sin_ceros_valido()
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError(
            "el flujo valido no satisface H_ZK_48")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_FLUJO_SIN_CEROS_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_FLUJO_SIN_CEROS_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _flujos_desde_bits_flujo_sin_ceros(cables, testigo, p):
    return [((testigo[cables["f%d0" % indice]]
             + 2 * testigo[cables["f%d1" % indice]]) % p)
            for indice in range(6)]


def _residuos_flujo_sin_ceros(cables, testigo, p):
    """Flujos, bits, KCL mod 4 y soporte del testigo."""
    bits = [testigo[cables[nombre]] % p
            for nombre in NOMBRES_FLUJO_SIN_CEROS_R1CS
            if nombre.startswith(("f", "q"))]
    flujos = _flujos_desde_bits_flujo_sin_ceros(cables, testigo, p)
    booleanos = all(valor in (0, 1) for valor in bits)
    kcl = []
    for vertice in range(NODOS_FLUJO_SIN_CEROS_R1CS):
        neto = 0
        for origen, destino, indice in ARISTAS_FLUJO_SIN_CEROS_R1CS:
            if vertice == origen:
                neto += flujos[indice]
            elif vertice == destino:
                neto -= flujos[indice]
        kcl.append({"neto": neto, "mod4": neto % 4})
    aristas_cero = ["e%d" % indice for indice, valor in enumerate(flujos)
                    if valor == 0]
    return {
        "bits": bits,
        "flujos": flujos,
        "booleanos": booleanos,
        "kcl": kcl,
        "kcl_mod4_valido": all(entrada["mod4"] == 0 for entrada in kcl),
        "flujos_sin_ceros": not aristas_cero,
        "aristas_cero": aristas_cero,
    }


def _polinomio_sello_flujo_sin_ceros(indice, n_wires, p):
    return _restriccion_a_polinomio(
        {"A": [[_cable_flujo_sin_ceros("one"), 1],
               [_cable_bit_flujo(indice, 0), -1]],
         "B": [[_cable_flujo_sin_ceros("one"), 1],
               [_cable_bit_flujo(indice, 1), -1]],
         "C": []}, n_wires, p)


def auditar_tutte_flujo_sin_ceros_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_48: audita el flujo mod 4 de K4 sobre un R1CS binario.

    Reconstruye los bits ``f_{e,b}`` y decide, arista por arista, si el
    ideal R1CS contiene el sello ``(1 - f_{e,0})(1 - f_{e,1})``.

    * Con los seis sellos, el flujo ``(1, 2, 1, 3, 2, 1)`` no tiene ceros y
      cierra las cuatro KCL modulo 4: ``RC 0`` y clasificacion
      ``flujo_mod4_sin_ceros_certificado``.
    * Sin ellos se sintetiza ``f = 0``, que satisface el ``.r1cs`` con seis
      flujos nulos: ``RC 2`` y clasificacion
      ``vulnerable_flujo_mod4_con_ceros``.
    """
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria de flujo sin ceros exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_FLUJO_SIN_CEROS_R1CS):
        raise FormatoR1CSInvalido(
            "los cables de flujo no siguen el orden canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_FLUJO_SIN_CEROS_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_FLUJO_SIN_CEROS_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de flujo no siguen el orden canonico")
    if binario["n_wires"] != len(NOMBRES_FLUJO_SIN_CEROS_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red de flujo mod 4")

    residuos = _residuos_flujo_sin_ceros(cables, testigo, p)

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]
    sellos = {}
    for _, _, indice in ARISTAS_FLUJO_SIN_CEROS_R1CS:
        objetivo = _polinomio_sello_flujo_sin_ceros(indice, n_wires, p)
        en_generadores = _monico_schur(objetivo, p) in monicos
        en_span = _en_span_schur(objetivo, generadores, p)
        sellos["e%d" % indice] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellado": bool(en_generadores or en_span),
        }
    sellos_presentes = all(sello["sellado"] for sello in sellos.values())

    certificado = bool(
        sellos_presentes
        and residuos["booleanos"]
        and residuos["kcl_mod4_valido"]
        and residuos["flujos_sin_ceros"])

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if not sellos_presentes:
        testigo_forjado = _testigo_flujo_sin_ceros_forjado()
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if not forjado_satisface:
            raise AssertionError(
                "un modelo sin sellos debe admitir el flujo nulo")
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = _residuos_flujo_sin_ceros(
            cables, testigo_forjado, p)
        if residuos_forjado["flujos_sin_ceros"]:
            raise AssertionError("la forja no anula los seis flujos")
        if not residuos_forjado["kcl_mod4_valido"]:
            raise AssertionError("la forja no cierra las KCL modulo 4")

    clasificacion = ("flujo_mod4_sin_ceros_certificado" if sellos_presentes
                     else "vulnerable_flujo_mod4_con_ceros")
    codigo = 0 if sellos_presentes else 2

    return {
        "metodo": "auditoria_tutte_flujo_sin_ceros_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_FLUJO_SIN_CEROS_R1CS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in ARISTAS_FLUJO_SIN_CEROS_R1CS],
        "nodos": NODOS_FLUJO_SIN_CEROS_R1CS,
        "witness_original": testigo,
        "bits_originales": residuos["bits"],
        "flujos_originales": residuos["flujos"],
        "booleanos": residuos["booleanos"],
        "kcl": residuos["kcl"],
        "kcl_mod4_valido": residuos["kcl_mod4_valido"],
        "flujos_sin_ceros": residuos["flujos_sin_ceros"],
        "aristas_cero": residuos["aristas_cero"],
        "sellos_no_cero": sellos,
        "sellos_presentes": sellos_presentes,
        "certificado_flujo_sin_ceros": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "flujos": residuos_forjado["flujos"],
            "booleanos": residuos_forjado["booleanos"],
            "kcl": residuos_forjado["kcl"],
            "kcl_mod4_valido": residuos_forjado["kcl_mod4_valido"],
            "flujos_sin_ceros": residuos_forjado["flujos_sin_ceros"],
            "aristas_cero": residuos_forjado["aristas_cero"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not sellos_presentes and forjado_satisface),
        "num_flujos_cero": (0 if residuos_forjado is None
                            else len(residuos_forjado["aristas_cero"])),
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_51: orientaciones aciclicas de K4 sobre R1CS binario (v2.4.0).
#
# Por el teorema de Stanley, ``T_G(2, 0)`` cuenta las orientaciones
# aciclicas de ``G``; en ``K4`` vale 24. El circuito codifica una
# orientacion ``o_e`` por arista y un potencial ``u_v`` en ``{0, 1, 2, 3}``
# con dos bits ``u_v = u_{v,0} + 2 u_{v,1}``. La fila
#
#     (2 o_e - 1) (u_{w_e} - u_{v_e}) - 1 = d_{e,0} + 2 d_{e,1}
#
# exige que el potencial crezca al menos uno en el sentido elegido; la
# holgura ``d_e`` mide el exceso. En la variante blindada los doce bits
# ``d_{e,b}`` llevan sellos booleanos ``d_{e,b}(d_{e,b} - 1) = 0``, de modo
# que ``d_e >= 0`` y ningun ciclo puede cerrarse. Sin esos sellos la
# orientacion ``0 -> 1 -> 2 -> 0`` se satisface con ``u = 0`` y
# ``d_e = -1`` (doce bits en ``p - 1``): el modelo admite un ciclo.
# ---------------------------------------------------------------------------

NOMBRES_TUTTE_DAG_ACICLICO_R1CS = (
    ["one"]
    + ["o%d" % indice for indice in range(6)]
    + ["u%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
    + ["d%d%d" % (indice, bit)
       for indice in range(6) for bit in (0, 1)]
)

_CABLE_TUTTE_DAG_ACICLICO = {
    nombre: indice
    for indice, nombre in enumerate(NOMBRES_TUTTE_DAG_ACICLICO_R1CS)
}

ARISTAS_TUTTE_DAG_ACICLICO_R1CS = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]

NODOS_TUTTE_DAG_ACICLICO_R1CS = 4
ARISTAS_TUTTE_DAG_ACICLICO_K4 = [(u, v) for u, v, _ in
                                 ARISTAS_TUTTE_DAG_ACICLICO_R1CS]
ORIENTACIONES_ACICLICAS_K4 = 24


def _cable_tutte_dag(nombre):
    return _CABLE_TUTTE_DAG_ACICLICO[nombre]


def _cable_orientacion(indice):
    return _cable_tutte_dag("o%d" % indice)


def _cable_potencial(vertice, bit):
    return _cable_tutte_dag("u%d%d" % (vertice, bit))


def _cable_holgura(indice, bit):
    return _cable_tutte_dag("d%d%d" % (indice, bit))


def _booleana_tutte_dag(nombre):
    cable = _cable_tutte_dag(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1],
              [_cable_tutte_dag("one"), -1]],
        "C": [],
    }


def _monotonia_tutte_dag(origen, destino, indice):
    """Fila ``(2 o_e - 1)(u_w - u_v) - 1 = 1 + d_{e,0} + 2 d_{e,1}``."""
    return {
        "A": [[_cable_orientacion(indice), 2],
              [_cable_tutte_dag("one"), -1]],
        "B": [[_cable_potencial(destino, 0), 1],
              [_cable_potencial(destino, 1), 2],
              [_cable_potencial(origen, 0), -1],
              [_cable_potencial(origen, 1), -2]],
        "C": [[_cable_tutte_dag("one"), 1],
              [_cable_holgura(indice, 0), 1],
              [_cable_holgura(indice, 1), 2]],
    }


def _tutte_dag_r1cs_binario(blindada):
    """R1CS de orientaciones aciclicas: bits, potenciales y monotonias."""
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_TUTTE_DAG_ACICLICO_R1CS)
    restricciones = []
    for nombre in NOMBRES_TUTTE_DAG_ACICLICO_R1CS[1:]:
        if nombre.startswith("d"):
            continue
        restricciones.append(_booleana_tutte_dag(nombre))
    for origen, destino, indice in ARISTAS_TUTTE_DAG_ACICLICO_R1CS:
        restricciones.append(_monotonia_tutte_dag(origen, destino, indice))
    if blindada:
        for indice in range(6):
            for bit in (0, 1):
                restricciones.append(
                    _booleana_tutte_dag("d%d%d" % (indice, bit)))
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _testigo_tutte_dag_valido():
    """Orientacion total ``o = 1`` con ``u = (0, 1, 2, 3)``.

    La holgura es ``d_e = (u_{w_e} - u_{v_e}) - 1``; en las aristas
    ``(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`` vale ``0, 1, 2, 0, 1, 0``.
    """
    orientaciones = [1] * 6
    potenciales = []
    for valor in (0, 1, 2, 3):
        potenciales.extend((valor % 2, valor // 2))
    holguras = []
    for valor in (0, 1, 2, 0, 1, 0):
        holguras.extend((valor % 2, valor // 2))
    return [1] + orientaciones + potenciales + holguras


def _testigo_tutte_dag_forjado(p=PRIMO_MICRORED_BN254):
    """Ciclo ``0 -> 1 -> 2 -> 0`` con ``u = 0`` y ``d_e = -1``."""
    orientaciones = [1, 0, 1, 1, 1, 1]
    potenciales = [0] * 8
    holguras = []
    for _ in range(6):
        holguras.extend((p - 1, 0))
    return [1] + orientaciones + potenciales + holguras


def construir_tutte_dag_aciclico_r1cs_bn254(blindada=True):
    """H_ZK_51: serializa las orientaciones aciclicas de K4 como R1CS.

    Cables: ``one``, seis bits de orientacion ``o0..o5``, ocho bits de
    potencial ``u00..u31`` y doce bits de holgura ``d00..d51`` (27). La
    variante blindada impone doce sellos booleanos sobre ``d``; sin ellos
    el ciclo ``0 -> 1 -> 2 -> 0`` satisface las 20 restricciones restantes
    con ``d_e = -1``.
    """
    binario = _tutte_dag_r1cs_binario(bool(blindada))
    testigo = _testigo_tutte_dag_valido()
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError(
            "la orientacion aciclica no satisface H_ZK_51")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_TUTTE_DAG_ACICLICO_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_DAG_ACICLICO_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _es_aciclica_tutte_dag(nodos, aristas, orientaciones):
    """``True`` si la orientacion ``o_e`` (1 = ``u -> v``) no tiene ciclos."""
    adyacencia = [[] for _ in range(nodos)]
    for (origen, destino, indice), sentido in zip(aristas, orientaciones):
        if sentido:
            adyacencia[origen].append(destino)
        else:
            adyacencia[destino].append(origen)
    color = [0] * nodos

    def visitar(vertice):
        color[vertice] = 1
        for vecino in adyacencia[vertice]:
            if color[vecino] == 1:
                return False
            if color[vecino] == 0 and not visitar(vecino):
                return False
        color[vertice] = 2
        return True

    return all(color[vertice] or visitar(vertice)
               for vertice in range(nodos))


def _contar_orientaciones_aciclicas(nodos, aristas):
    """Enumera las ``2^{|E|}`` orientaciones y cuenta las aciclicas."""
    total = 0
    for mascara in range(1 << len(aristas)):
        orientaciones = [bool((mascara >> indice) & 1)
                         for indice in range(len(aristas))]
        if _es_aciclica_tutte_dag(nodos, aristas, orientaciones):
            total += 1
    return total


def _tutte_dos_cero_k4():
    """``T_K4(2, 0)``, el numero de orientaciones aciclicas de Stanley."""
    from .tutte import _evaluar, _tutte

    return int(_evaluar(_tutte(NODOS_TUTTE_DAG_ACICLICO_R1CS,
                               ARISTAS_TUTTE_DAG_ACICLICO_K4), 2, 0))


def _residuos_tutte_dag(cables, testigo, p):
    """Orientaciones, potenciales, holguras y ciclo del testigo."""
    orientaciones = [testigo[cables["o%d" % indice]] % p
                     for indice in range(6)]
    potenciales = [(testigo[cables["u%d0" % vertice]]
                    + 2 * testigo[cables["u%d1" % vertice]]) % p
                   for vertice in range(4)]
    holguras = [(testigo[cables["d%d0" % indice]]
                 + 2 * testigo[cables["d%d1" % indice]]) % p
                for indice in range(6)]
    residuos = []
    for (origen, destino, indice), sentido in zip(
            ARISTAS_TUTTE_DAG_ACICLICO_R1CS, orientaciones):
        residuos.append(((2 * sentido - 1)
                         * (potenciales[destino] - potenciales[origen])
                         - 1) % p)
    bits = [testigo[cable] % p for cable in cables.values()]
    booleanos_o_u = all(valor in (0, 1) for valor in bits[:15])
    booleanos_d = all(valor in (0, 1) for valor in bits[15:])
    negativas = sum(1 for valor in holguras if valor > p // 2)
    return {
        "orientaciones": orientaciones,
        "potenciales": potenciales,
        "holguras": holguras,
        "residuos": residuos,
        "booleanos_o_u": booleanos_o_u,
        "booleanos_d": booleanos_d,
        "monotonia_valida": holguras == residuos,
        "orientacion_aciclica": _es_aciclica_tutte_dag(
            NODOS_TUTTE_DAG_ACICLICO_R1CS,
            ARISTAS_TUTTE_DAG_ACICLICO_R1CS, orientaciones),
        "holguras_negativas": negativas,
    }


def _polinomio_sello_tutte_dag(indice, bit, n_wires, p):
    """Polinomio booleano ``d_{e,b} (d_{e,b} - 1)`` de la holgura."""
    return _restriccion_a_polinomio(
        _booleana_tutte_dag("d%d%d" % (indice, bit)), n_wires, p)


def auditar_tutte_dag_aciclico_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_51: audita el circuito de orientaciones aciclicas de K4.

    Reconstruye las orientaciones ``o_e``, los potenciales ``u_v`` y las
    holguras ``d_e``, y decide si el ideal R1CS contiene los doce sellos
    booleanos sobre ``d``.

    * Con los sellos, la orientacion total ``o = 1`` y ``u = (0, 1, 2, 3)``
      es aciclica y ``T_K4(2, 0) = 24`` cierra el conteo: ``RC 0`` y
      clasificacion ``dag_aciclico_certificado``.
    * Sin ellos, el ciclo ``0 -> 1 -> 2 -> 0`` se satisface con ``u = 0`` y
      doce bits de holgura en ``p - 1``: ``RC 2`` y clasificacion
      ``vulnerable_dag_con_ciclo``.
    """
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria de orientaciones exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_TUTTE_DAG_ACICLICO_R1CS):
        raise FormatoR1CSInvalido(
            "los cables de orientacion no siguen el orden canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_TUTTE_DAG_ACICLICO_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(
               NOMBRES_TUTTE_DAG_ACICLICO_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de orientacion no siguen el orden canonico")
    if binario["n_wires"] != len(NOMBRES_TUTTE_DAG_ACICLICO_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface las orientaciones")

    residuos = _residuos_tutte_dag(cables, testigo, p)
    acliclicas = _contar_orientaciones_aciclicas(
        NODOS_TUTTE_DAG_ACICLICO_R1CS, ARISTAS_TUTTE_DAG_ACICLICO_R1CS)
    tutte = _tutte_dos_cero_k4()

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]
    sellos = {}
    for indice in range(6):
        bits = {}
        for bit in (0, 1):
            objetivo = _polinomio_sello_tutte_dag(
                indice, bit, n_wires, p)
            en_generadores = _monico_schur(objetivo, p) in monicos
            en_span = _en_span_schur(objetivo, generadores, p)
            bits["d%d%d" % (indice, bit)] = {
                "en_generadores": en_generadores,
                "en_span": en_span,
                "sellado": bool(en_generadores or en_span),
            }
        sellos["e%d" % indice] = {
            "sellado": all(sello["sellado"] for sello in bits.values()),
            "bits": bits,
        }
    sellos_presentes = all(sello["sellado"] for sello in sellos.values())

    certificado = bool(
        sellos_presentes
        and residuos["booleanos_o_u"]
        and residuos["booleanos_d"]
        and residuos["monotonia_valida"]
        and residuos["orientacion_aciclica"]
        and acliclicas == tutte)

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if not sellos_presentes:
        testigo_forjado = _testigo_tutte_dag_forjado(p)
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if not forjado_satisface:
            raise AssertionError(
                "un modelo sin sellos debe admitir un ciclo")
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = _residuos_tutte_dag(
            cables, testigo_forjado, p)
        if residuos_forjado["orientacion_aciclica"]:
            raise AssertionError("la forja no produce un ciclo")

    clasificacion = ("dag_aciclico_certificado" if sellos_presentes
                     else "vulnerable_dag_con_ciclo")
    codigo = 0 if sellos_presentes else 2

    return {
        "metodo": "auditoria_tutte_dag_aciclico_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_DAG_ACICLICO_R1CS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in ARISTAS_TUTTE_DAG_ACICLICO_R1CS],
        "nodos": NODOS_TUTTE_DAG_ACICLICO_R1CS,
        "witness_original": testigo,
        "orientaciones_originales": residuos["orientaciones"],
        "potenciales_originales": residuos["potenciales"],
        "holguras_originales": residuos["holguras"],
        "booleanos_o_u": residuos["booleanos_o_u"],
        "booleanos_d": residuos["booleanos_d"],
        "monotonia_valida": residuos["monotonia_valida"],
        "orientacion_aciclica": residuos["orientacion_aciclica"],
        "orientaciones_aciclicas": acliclicas,
        "tutte_k4_2_0": tutte,
        "orientaciones_iguales_tutte": acliclicas == tutte,
        "sellos_holgura": sellos,
        "sellos_presentes": sellos_presentes,
        "certificado_dag_aciclico": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "orientaciones": residuos_forjado["orientaciones"],
            "potenciales": residuos_forjado["potenciales"],
            "holguras": residuos_forjado["holguras"],
            "monotonia_valida": residuos_forjado["monotonia_valida"],
            "orientacion_aciclica":
                residuos_forjado["orientacion_aciclica"],
            "holguras_negativas": residuos_forjado["holguras_negativas"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not sellos_presentes and forjado_satisface),
        "num_holguras_negativas": (
            0 if residuos_forjado is None
            else residuos_forjado["holguras_negativas"]),
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_54: orientaciones bipolares de K4 sobre R1CS binario (v2.5.0).
#
# Una orientacion es bipolar con fuente ``s`` y sumidero ``t`` si es
# aciclica, tiene una unica fuente ``s`` y un unico sumidero ``t``. El
# teorema de Greene-Zaslavsky afirma que el numero de orientaciones
# bipolares con esos extremos fijos es el invariante beta de Crapo,
# ``beta(K4) = [x y^0] T = 2``. El circuito codifica la orientacion
# ``o_e`` y un potencial ``u_v`` en ``{0, 1, 2, 3}``; la fila de monotonia
#
#     (2 o_e - 1) (u_{w_e} - u_{v_e}) - 1 = d_{e,0} + 2 d_{e,1}
#
# fuerza que ``u`` crezca en el sentido elegido y los doce sellos
# booleanos sobre ``d`` impiden que una holgura negativa cierre un ciclo.
# El ancla ``u_0 = 0`` fija la fuente 0; las cuatro compuertas de
# no-bloqueo sobre ``v1`` y ``v2`` (productos de tres literales) impiden
# que esos vertices sean fuente o sumidero, de modo que el unico sumidero
# es necesariamente el 3 y ``u_3 = 3``. La variante sub-restringida omite
# las cuatro compuertas: el sumidero muerto ``o = (1,1,1,1,1,0)`` con
# ``u = (0,1,3,2)`` satisface el resto y deja el sumidero en 2.
# ---------------------------------------------------------------------------

NOMBRES_TUTTE_BIPOLAR_R1CS = (
    ["one"]
    + ["o%d" % indice for indice in range(6)]
    + ["u%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
    + ["d%d%d" % (indice, bit)
       for indice in range(6) for bit in (0, 1)]
    + ["c1s", "c1t", "c2s", "c2t"]
)

_CABLE_TUTTE_BIPOLAR = {
    nombre: indice
    for indice, nombre in enumerate(NOMBRES_TUTTE_BIPOLAR_R1CS)
}

ARISTAS_TUTTE_BIPOLAR_R1CS = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]

NODOS_TUTTE_BIPOLAR_R1CS = 4
BETA_CRAPO_K4 = 2
BIPOLARES_K4_FUENTE_0_SUMIDERO_3 = 2

# Compuertas de no-bloqueo: (auxiliar, literal1, literal2, literal3).
# Cada literal es ``(cable, signo)`` con ``signo = 1`` para ``o`` y
# ``signo = -1`` para ``1 - o``.
COMPUERTAS_TUTTE_BIPOLAR_R1CS = (
    ("c1s", ("o0", -1), ("o3", 1), ("o4", 1)),
    ("c1t", ("o0", 1), ("o3", -1), ("o4", -1)),
    ("c2s", ("o1", -1), ("o3", -1), ("o5", 1)),
    ("c2t", ("o1", 1), ("o3", 1), ("o5", -1)),
)


def _cable_tutte_bipolar(nombre):
    return _CABLE_TUTTE_BIPOLAR[nombre]


def _literal_tutte_bipolar(nombre, signo):
    combinacion = [[_cable_tutte_bipolar(nombre), signo]]
    if signo < 0:
        combinacion.append([_cable_tutte_bipolar("one"), 1])
    return combinacion


def _booleana_tutte_bipolar(nombre):
    cable = _cable_tutte_bipolar(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1],
              [_cable_tutte_bipolar("one"), -1]],
        "C": [],
    }


def _monotonia_tutte_bipolar(origen, destino, indice):
    """Fila ``(2 o_e - 1)(u_w - u_v) - 1 = d_{e,0} + 2 d_{e,1}``."""
    return {
        "A": [[_cable_tutte_bipolar("o%d" % indice), 2],
              [_cable_tutte_bipolar("one"), -1]],
        "B": [[_cable_tutte_bipolar("u%d0" % destino), 1],
              [_cable_tutte_bipolar("u%d1" % destino), 2],
              [_cable_tutte_bipolar("u%d0" % origen), -1],
              [_cable_tutte_bipolar("u%d1" % origen), -2]],
        "C": [[_cable_tutte_bipolar("one"), 1],
              [_cable_tutte_bipolar("d%d0" % indice), 1],
              [_cable_tutte_bipolar("d%d1" % indice), 2]],
    }


def _ancla_tutte_bipolar(vertice, bit, valor):
    """Fila lineal ``u_{v,b} = valor`` con ``valor`` en ``{0, 1}``."""
    cable = _cable_tutte_bipolar("u%d%d" % (vertice, bit))
    return {
        "A": [[cable, 1]],
        "B": [[_cable_tutte_bipolar("one"), 1]],
        "C": ([[_cable_tutte_bipolar("one"), 1]] if valor else []),
    }


def _compuerta_tutte_bipolar(auxiliar, literal1, literal2, literal3):
    """Dos filas que imponen ``literal1 * literal2 * literal3 = 0``."""
    return [
        {"A": _literal_tutte_bipolar(*literal1),
         "B": _literal_tutte_bipolar(*literal2),
         "C": [[_cable_tutte_bipolar(auxiliar), 1]]},
        {"A": [[_cable_tutte_bipolar(auxiliar), 1]],
         "B": _literal_tutte_bipolar(*literal3),
         "C": []},
    ]


def _tutte_bipolar_r1cs_binario(blindada):
    """R1CS bipolar: bits, potenciales, holguras, ancla y compuertas."""
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_TUTTE_BIPOLAR_R1CS)
    restricciones = []
    for nombre in NOMBRES_TUTTE_BIPOLAR_R1CS[1:]:
        if nombre.startswith("c"):
            continue
        restricciones.append(_booleana_tutte_bipolar(nombre))
    for origen, destino, indice in ARISTAS_TUTTE_BIPOLAR_R1CS:
        restricciones.append(
            _monotonia_tutte_bipolar(origen, destino, indice))
    restricciones.append(_ancla_tutte_bipolar(0, 0, 0))
    restricciones.append(_ancla_tutte_bipolar(0, 1, 0))
    if blindada:
        for compuerta in COMPUERTAS_TUTTE_BIPOLAR_R1CS:
            restricciones.extend(_compuerta_tutte_bipolar(*compuerta))
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _bits_de_potencial(valor):
    return [valor % 2, valor // 2]


def _testigo_tutte_bipolar_valido():
    """Orientacion total ``o = 1`` con ``u = (0, 1, 2, 3)``."""
    orientaciones = [1] * 6
    potenciales = []
    for valor in (0, 1, 2, 3):
        potenciales.extend(_bits_de_potencial(valor))
    holguras = []
    for valor in (0, 1, 2, 0, 1, 0):
        holguras.extend(_bits_de_potencial(valor))
    # Auxiliares de las cuatro compuertas con ``o = 1``.
    auxiliares = [0, 0, 0, 1]
    return [1] + orientaciones + potenciales + holguras + auxiliares


def _testigo_tutte_bipolar_sumidero_muerto():
    """Sumidero muerto: ``o = (1,1,1,1,1,0)`` con ``u = (0,1,3,2)``."""
    orientaciones = [1, 1, 1, 1, 1, 0]
    potenciales = []
    for valor in (0, 1, 3, 2):
        potenciales.extend(_bits_de_potencial(valor))
    holguras = []
    for valor in (0, 2, 1, 1, 0, 0):
        holguras.extend(_bits_de_potencial(valor))
    return [1] + orientaciones + potenciales + holguras + [0, 0, 0, 0]


def _testigo_tutte_bipolar_holgura_forjada(p=PRIMO_MICRORED_BN254):
    """Ciclo con ``u = 0`` y holguras ``d = -1`` (sin sellos booleanos)."""
    orientaciones = [0, 0, 0, 0, 1, 0]
    potenciales = [0] * 8
    holguras = []
    for _ in range(6):
        holguras.extend((p - 1, 0))
    return [1] + orientaciones + potenciales + holguras + [0, 0, 0, 0]


def construir_tutte_bipolar_r1cs_bn254(blindada=True):
    """H_ZK_54: serializa las orientaciones bipolares de K4 como R1CS.

    Cables: ``one``, seis bits ``o0..o5``, ocho bits ``u00..u31``, doce
    bits ``d00..d51`` y cuatro auxiliares de producto ``c1s, c1t, c2s,
    c2t`` (31). La variante blindada anade las cuatro compuertas de
    no-bloqueo (ocho filas) que impiden que ``v1`` o ``v2`` sean fuente o
    sumidero; la sub-restringida las omite y admite el sumidero muerto.
    """
    binario = _tutte_bipolar_r1cs_binario(bool(blindada))
    testigo = (_testigo_tutte_bipolar_valido() if blindada
               else _testigo_tutte_bipolar_sumidero_muerto())
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError(
            "el testigo bipolar no satisface H_ZK_54")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_TUTTE_BIPOLAR_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_BIPOLAR_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _fuentes_y_sumideros(nodos, aristas, orientaciones):
    entrada = [0] * nodos
    salida = [0] * nodos
    for (origen, destino, _), sentido in zip(aristas, orientaciones):
        if sentido:
            salida[origen] += 1
            entrada[destino] += 1
        else:
            salida[destino] += 1
            entrada[origen] += 1
    fuentes = [vertice for vertice in range(nodos) if entrada[vertice] == 0]
    sumideros = [vertice for vertice in range(nodos)
                 if salida[vertice] == 0]
    return fuentes, sumideros


def _contar_bipolares_k4(fuente=0, sumidero=3):
    """Enumera las ``2^6`` orientaciones y cuenta las bipolares pedidas."""
    total = 0
    for mascara in range(1 << len(ARISTAS_TUTTE_BIPOLAR_R1CS)):
        orientaciones = [bool((mascara >> indice) & 1)
                         for indice in range(
                             len(ARISTAS_TUTTE_BIPOLAR_R1CS))]
        if not _es_aciclica_tutte_dag(
                NODOS_TUTTE_BIPOLAR_R1CS,
                ARISTAS_TUTTE_BIPOLAR_R1CS, orientaciones):
            continue
        fuentes, sumideros = _fuentes_y_sumideros(
            NODOS_TUTTE_BIPOLAR_R1CS, ARISTAS_TUTTE_BIPOLAR_R1CS,
            orientaciones)
        if fuentes == [fuente] and sumideros == [sumidero]:
            total += 1
    return total


def _beta_k4():
    """``beta(K4) = [x y^0] T_{K4}``."""
    from .tutte import _tutte

    polinomio = _tutte(NODOS_TUTTE_BIPOLAR_R1CS,
                       [(u, v) for u, v, _ in ARISTAS_TUTTE_BIPOLAR_R1CS])
    return polinomio.get((1, 0), 0)


def _residuos_tutte_bipolar(cables, testigo, p):
    orientaciones = [testigo[cables["o%d" % indice]] % p
                     for indice in range(6)]
    potenciales = [(testigo[cables["u%d0" % vertice]]
                    + 2 * testigo[cables["u%d1" % vertice]]) % p
                   for vertice in range(4)]
    holguras = [(testigo[cables["d%d0" % indice]]
                 + 2 * testigo[cables["d%d1" % indice]]) % p
                for indice in range(6)]
    residuos = []
    for (origen, destino, indice), sentido in zip(
            ARISTAS_TUTTE_BIPOLAR_R1CS, orientaciones):
        residuos.append(((2 * sentido - 1)
                         * (potenciales[destino] - potenciales[origen])
                         - 1) % p)
    bits_o_u = [testigo[cables["o%d" % indice]] % p for indice in range(6)]
    bits_o_u += [testigo[cables["u%d%d" % (vertice, bit)]] % p
                 for vertice in range(4) for bit in (0, 1)]
    bits_d = [testigo[cables["d%d%d" % (indice, bit)]] % p
              for indice in range(6) for bit in (0, 1)]
    fuentes, sumideros = _fuentes_y_sumideros(
        NODOS_TUTTE_BIPOLAR_R1CS, ARISTAS_TUTTE_BIPOLAR_R1CS,
        orientaciones)
    return {
        "orientaciones": orientaciones,
        "potenciales": potenciales,
        "holguras": holguras,
        "residuos": residuos,
        "booleanos_o_u": all(valor in (0, 1) for valor in bits_o_u),
        "booleanos_d": all(valor in (0, 1) for valor in bits_d),
        "monotonia_valida": holguras == residuos,
        "holguras_en_rango": all(
            valor < p // 2 for valor in holguras),
        "orientacion_aciclica": _es_aciclica_tutte_dag(
            NODOS_TUTTE_BIPOLAR_R1CS, ARISTAS_TUTTE_BIPOLAR_R1CS,
            orientaciones),
        "fuentes": fuentes,
        "sumideros": sumideros,
        "fuente_unica": len(fuentes) == 1,
        "sumidero_unico": len(sumideros) == 1,
        "bipolar_0_3": fuentes == [0] and sumideros == [3],
        "holguras_negativas": sum(1 for valor in holguras
                                  if valor > p // 2),
    }


def _pertenece_al_ideal(objetivo, generadores, monicos, p):
    return bool(_monico_schur(objetivo, p) in monicos
                or _en_span_schur(objetivo, generadores, p))


def auditar_tutte_bipolar_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_54: audita el circuito de orientaciones bipolares de K4.

    Certifica ``RC 0`` solo si el ideal contiene los doce sellos de
    holgura, las dos anclas ``u_0 = 0`` y las cuatro compuertas de
    no-bloqueo, y el testigo es una orientacion aciclica con fuente unica
    0 y sumidero unico 3. El numero de orientaciones bipolares
    ``(0, 3)`` debe valer ``beta(K4) = 2``.

    * Variante blindada: ``RC 0`` y clasificacion
      ``bipolar_certificado``.
    * Sin compuertas: el sumidero muerto ``o = (1,1,1,1,1,0)`` con
      ``u = (0,1,3,2)`` satisface el .r1cs pero deja el sumidero en 2;
      ``RC 2`` y familia de falla ``sumidero_muerto``.
    * Sin sellos de holgura: el ciclo ``o = (0,0,0,0,1,0)`` con
      ``u = 0`` y ``d = -1`` satisface el .r1cs; ``RC 2`` y familia
      ``holgura_negativa``.
    * Sin anclas ``u_0 = 0``: ``RC 2`` y familia ``ancla_ausente``.
    """
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria bipolar exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_TUTTE_BIPOLAR_R1CS):
        raise FormatoR1CSInvalido(
            "los cables bipolares no siguen el orden canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_TUTTE_BIPOLAR_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_TUTTE_BIPOLAR_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables bipolares no siguen el orden canonico")
    if binario["n_wires"] != len(NOMBRES_TUTTE_BIPOLAR_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface el circuito bipolar")

    residuos = _residuos_tutte_bipolar(cables, testigo, p)
    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]

    sellos = {}
    for indice in range(6):
        bits = {}
        for bit in (0, 1):
            objetivo = _restriccion_a_polinomio(
                _booleana_tutte_bipolar("d%d%d" % (indice, bit)),
                n_wires, p)
            bits["d%d%d" % (indice, bit)] = {
                "sellado": _pertenece_al_ideal(
                    objetivo, generadores, monicos, p),
            }
        sellos["e%d" % indice] = {
            "sellado": all(sello["sellado"] for sello in bits.values()),
            "bits": bits,
        }
    sellos_presentes = all(sello["sellado"] for sello in sellos.values())

    anclas = {}
    for bit in (0, 1):
        objetivo = _restriccion_a_polinomio(
            _ancla_tutte_bipolar(0, bit, 0), n_wires, p)
        anclas["u0%d" % bit] = _pertenece_al_ideal(
            objetivo, generadores, monicos, p)
    anclas_presentes = all(anclas.values())

    compuertas = {}
    for auxiliar, literal1, literal2, literal3 in (
            COMPUERTAS_TUTTE_BIPOLAR_R1CS):
        filas = _compuerta_tutte_bipolar(
            auxiliar, literal1, literal2, literal3)
        detectadas = []
        for fila in filas:
            objetivo = _restriccion_a_polinomio(fila, n_wires, p)
            detectadas.append(_pertenece_al_ideal(
                objetivo, generadores, monicos, p))
        compuertas[auxiliar] = {
            "producto": detectadas[0],
            "anulacion": detectadas[1],
            "presente": all(detectadas),
        }
    compuertas_presentes = all(
        compuerta["presente"] for compuerta in compuertas.values())

    bipolares = _contar_bipolares_k4()
    beta = _beta_k4()
    bipolares_gate = 0
    for mascara in range(1 << len(ARISTAS_TUTTE_BIPOLAR_R1CS)):
        orientaciones = [bool((mascara >> indice) & 1)
                         for indice in range(
                             len(ARISTAS_TUTTE_BIPOLAR_R1CS))]
        if not _es_aciclica_tutte_dag(
                NODOS_TUTTE_BIPOLAR_R1CS,
                ARISTAS_TUTTE_BIPOLAR_R1CS, orientaciones):
            continue
        fuentes, sumideros = _fuentes_y_sumideros(
            NODOS_TUTTE_BIPOLAR_R1CS, ARISTAS_TUTTE_BIPOLAR_R1CS,
            orientaciones)
        if fuentes != [0] or sumideros != [3]:
            continue
        if _compuertas_satisfechas(orientaciones):
            bipolares_gate += 1

    certificado = bool(
        sellos_presentes and anclas_presentes and compuertas_presentes
        and residuos["booleanos_o_u"] and residuos["booleanos_d"]
        and residuos["monotonia_valida"] and residuos["holguras_en_rango"]
        and residuos["orientacion_aciclica"] and residuos["bipolar_0_3"]
        and bipolares == beta == BIPOLARES_K4_FUENTE_0_SUMIDERO_3
        and bipolares_gate == bipolares)

    familia_falla = "ninguna"
    if not certificado:
        if not sellos_presentes:
            familia_falla = "holgura_negativa"
        elif not anclas_presentes:
            familia_falla = "ancla_ausente"
        elif not compuertas_presentes:
            familia_falla = "sumidero_muerto"
        else:
            familia_falla = "testigo_no_bipolar"

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if not certificado:
        if familia_falla == "holgura_negativa":
            testigo_forjado = _testigo_tutte_bipolar_holgura_forjada(p)
        else:
            testigo_forjado = _testigo_tutte_bipolar_sumidero_muerto()
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if not forjado_satisface:
            raise AssertionError(
                "la variante sub-restringida debe admitir el testigo "
                "forjado")
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = _residuos_tutte_bipolar(
            cables, testigo_forjado, p)
        if residuos_forjado["bipolar_0_3"]:
            raise AssertionError("la forja no rompe la bipolaridad (0, 3)")

    if certificado:
        clasificacion = "bipolar_certificado"
    elif familia_falla == "holgura_negativa":
        clasificacion = "vulnerable_bipolar_holgura_sin_sellar"
    elif familia_falla == "ancla_ausente":
        clasificacion = "vulnerable_bipolar_sin_ancla"
    elif familia_falla == "sumidero_muerto":
        clasificacion = "vulnerable_bipolar_sin_bloqueo"
    else:
        clasificacion = "vulnerable_bipolar_testigo_invalido"
    codigo = 0 if certificado else 2

    return {
        "metodo": "auditoria_tutte_bipolar_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_BIPOLAR_R1CS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in ARISTAS_TUTTE_BIPOLAR_R1CS],
        "nodos": NODOS_TUTTE_BIPOLAR_R1CS,
        "witness_original": testigo,
        "orientaciones_originales": residuos["orientaciones"],
        "potenciales_originales": residuos["potenciales"],
        "holguras_originales": residuos["holguras"],
        "booleanos_o_u": residuos["booleanos_o_u"],
        "booleanos_d": residuos["booleanos_d"],
        "monotonia_valida": residuos["monotonia_valida"],
        "holguras_en_rango": residuos["holguras_en_rango"],
        "orientacion_aciclica": residuos["orientacion_aciclica"],
        "fuentes": residuos["fuentes"],
        "sumideros": residuos["sumideros"],
        "bipolar_0_3": residuos["bipolar_0_3"],
        "orientaciones_bipolares_0_3": bipolares,
        "beta_k4": beta,
        "bipolares_iguales_beta": bipolares == beta,
        "bipolares_con_compuertas": bipolares_gate,
        "compuertas_no_excluyen_bipolares": bipolares_gate == bipolares,
        "sellos_holgura": sellos,
        "sellos_d_presentes": sellos_presentes,
        "anclas_u0": anclas,
        "anclas_presentes": anclas_presentes,
        "compuertas": compuertas,
        "compuertas_presentes": compuertas_presentes,
        "certificado_bipolar": certificado,
        "familia_falla": familia_falla,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "orientaciones": residuos_forjado["orientaciones"],
            "potenciales": residuos_forjado["potenciales"],
            "holguras": residuos_forjado["holguras"],
            "monotonia_valida": residuos_forjado["monotonia_valida"],
            "orientacion_aciclica":
                residuos_forjado["orientacion_aciclica"],
            "fuentes": residuos_forjado["fuentes"],
            "sumideros": residuos_forjado["sumideros"],
            "bipolar_0_3": residuos_forjado["bipolar_0_3"],
            "holguras_negativas": residuos_forjado["holguras_negativas"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not certificado and forjado_satisface),
        "num_holguras_negativas": (
            0 if residuos_forjado is None
            else residuos_forjado["holguras_negativas"]),
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


def _compuertas_satisfechas(orientaciones):
    """Evalua las cuatro compuertas sobre una orientacion booleana."""
    o = [1 if sentido else 0 for sentido in orientaciones]
    return (
        (1 - o[0]) * o[3] * o[4]
        + o[0] * (1 - o[3]) * (1 - o[4])
        + (1 - o[1]) * (1 - o[3]) * o[5]
        + o[1] * o[3] * (1 - o[5])
    ) == 0


# ---------------------------------------------------------------------------
# H_ZK_57: fijacion de calibre y maleabilidad del testigo sobre K4 (v2.6.0).
#
# El circuito bipolar de H_ZK_54 admite dos modelos para la misma entrada
# publica: las orientaciones bipolares ``(0, 3)`` de K4. Sus potenciales son
# ``u = (0, 1, 2, 3)`` y ``u' = (0, 2, 1, 3)``; la diferencia ``u_2 - u_1``
# vale ``1`` en el primero y ``-1`` en el segundo. Como el testigo no queda
# fijado, la prueba es maleable: dos aperturas distintas certifican la misma
# sentencia.
#
# La fijacion de calibre anade dos bits ``delta0, delta1`` y tres filas:
#
#     delta0 (delta0 - 1) = 0,  delta1 (delta1 - 1) = 0,
#     (u_2 - u_1) * 1 = 1 + delta0 + 2 delta1.
#
# La ultima fila obliga a ``u_2 - u_1`` en ``{1, 2, 3}``, de modo que solo
# sobrevive el modelo canonico. Sin esas tres filas el circuito vuelve a
# admitir los dos modelos y el testigo permutado ``o' = (1,1,1,0,1,1)`` con
# ``u' = (0,2,1,3)`` lo demuestra.
# ---------------------------------------------------------------------------

NOMBRES_TUTTE_CALIBRE_R1CS = (
    tuple(NOMBRES_TUTTE_BIPOLAR_R1CS) + ("delta0", "delta1"))

_CABLE_TUTTE_CALIBRE = {
    nombre: indice
    for indice, nombre in enumerate(NOMBRES_TUTTE_CALIBRE_R1CS)
}

MODELOS_CALIBRE_RIGIDA = 1
MODELOS_CALIBRE_MALEABLE = 2


def _cable_tutte_calibre(nombre):
    return _CABLE_TUTTE_CALIBRE[nombre]


def _booleana_tutte_calibre(nombre):
    cable = _cable_tutte_calibre(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1],
              [_cable_tutte_calibre("one"), -1]],
        "C": [],
    }


def _fila_calibre():
    """``(u_2 - u_1) * 1 = 1 + delta0 + 2 delta1``."""
    return {
        "A": [[_cable_tutte_calibre("u20"), 1],
              [_cable_tutte_calibre("u21"), 2],
              [_cable_tutte_calibre("u10"), -1],
              [_cable_tutte_calibre("u11"), -2]],
        "B": [[_cable_tutte_calibre("one"), 1]],
        "C": [[_cable_tutte_calibre("one"), 1],
              [_cable_tutte_calibre("delta0"), 1],
              [_cable_tutte_calibre("delta1"), 2]],
    }


def _tutte_calibre_r1cs_binario(blindada):
    """Circuito bipolar de K4 mas (o sin) la fijacion de calibre."""
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_TUTTE_CALIBRE_R1CS)
    base = _tutte_bipolar_r1cs_binario(True)
    restricciones = [dict(restriccion)
                     for restriccion in base["restricciones"]]
    if blindada:
        restricciones.append(_booleana_tutte_calibre("delta0"))
        restricciones.append(_booleana_tutte_calibre("delta1"))
        restricciones.append(_fila_calibre())
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _testigo_tutte_calibre_canonico():
    """Modelo canonico: ``o = 1``, ``u = (0,1,2,3)``, ``delta = 0``."""
    orientaciones = [1] * 6
    potenciales = []
    for valor in (0, 1, 2, 3):
        potenciales.extend(_bits_de_potencial(valor))
    holguras = []
    for valor in (0, 1, 2, 0, 1, 0):
        holguras.extend(_bits_de_potencial(valor))
    return ([1] + orientaciones + potenciales + holguras
            + [0, 0, 0, 1] + [0, 0])


def _testigo_tutte_calibre_permutado():
    """Modelo permutado: ``o' = (1,1,1,0,1,1)``, ``u' = (0,2,1,3)``."""
    orientaciones = [1, 1, 1, 0, 1, 1]
    potenciales = []
    for valor in (0, 2, 1, 3):
        potenciales.extend(_bits_de_potencial(valor))
    holguras = []
    for valor in (1, 0, 2, 0, 0, 1):
        holguras.extend(_bits_de_potencial(valor))
    return ([1] + orientaciones + potenciales + holguras
            + [0, 1, 0, 0] + [0, 0])


def construir_tutte_calibre_maleabilidad_r1cs_bn254(blindada=True):
    """H_ZK_57: serializa el circuito de calibre y maleabilidad sobre BN254.

    Cables: los 31 del circuito bipolar de H_ZK_54 mas ``delta0`` y
    ``delta1`` (33). La variante blindada anade las dos filas booleanas de
    ``delta`` y la fila lineal de calibre (45 restricciones); la variante
    sub-restringida las omite (42 restricciones) y usa el testigo permutado.
    """
    binario = _tutte_calibre_r1cs_binario(bool(blindada))
    testigo = (_testigo_tutte_calibre_canonico() if blindada
               else _testigo_tutte_calibre_permutado())
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError(
            "el testigo de calibre no satisface H_ZK_57")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_TUTTE_CALIBRE_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_CALIBRE_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _modelos_calibre(con_calibre):
    """Enumera los pares ``(o, u)`` que satisfacen el circuito."""
    from itertools import product

    modelos = []
    for orientaciones in product((0, 1), repeat=6):
        if not _compuertas_satisfechas(orientaciones):
            continue
        for potenciales in product(range(4), repeat=4):
            if potenciales[0] != 0:
                continue
            residuos = []
            valido = True
            for (origen, destino, _), sentido in zip(
                    ARISTAS_TUTTE_BIPOLAR_R1CS, orientaciones):
                residuo = ((2 * sentido - 1)
                           * (potenciales[destino] - potenciales[origen])
                           - 1)
                if residuo not in (0, 1, 2, 3):
                    valido = False
                    break
                residuos.append(residuo)
            if not valido:
                continue
            if con_calibre:
                delta = potenciales[2] - potenciales[1] - 1
                if delta not in (0, 1, 2, 3):
                    continue
            else:
                delta = 0
            modelos.append({
                "orientaciones": list(orientaciones),
                "potenciales": list(potenciales),
                "holguras": residuos,
                "delta": delta,
            })
    return modelos


def _residuos_tutte_calibre(cables, testigo, p):
    orientaciones = [testigo[cables["o%d" % indice]] % p
                     for indice in range(6)]
    potenciales = [(testigo[cables["u%d0" % vertice]]
                    + 2 * testigo[cables["u%d1" % vertice]]) % p
                   for vertice in range(4)]
    holguras = [(testigo[cables["d%d0" % indice]]
                 + 2 * testigo[cables["d%d1" % indice]]) % p
                for indice in range(6)]
    deltas = [testigo[cables["delta0"]] % p,
              testigo[cables["delta1"]] % p]
    residuos = []
    for (origen, destino, indice), sentido in zip(
            ARISTAS_TUTTE_BIPOLAR_R1CS, orientaciones):
        residuos.append(((2 * sentido - 1)
                         * (potenciales[destino] - potenciales[origen])
                         - 1) % p)
    bits = [testigo[cables["o%d" % indice]] % p for indice in range(6)]
    bits += [testigo[cables["u%d%d" % (vertice, bit)]] % p
             for vertice in range(4) for bit in (0, 1)]
    bits_d = [testigo[cables["d%d%d" % (indice, bit)]] % p
              for indice in range(6) for bit in (0, 1)]
    fuentes, sumideros = _fuentes_y_sumideros(
        NODOS_TUTTE_BIPOLAR_R1CS, ARISTAS_TUTTE_BIPOLAR_R1CS,
        orientaciones)
    calibre = (potenciales[2] - potenciales[1] - 1
               - deltas[0] - 2 * deltas[1]) % p
    return {
        "orientaciones": orientaciones,
        "potenciales": potenciales,
        "holguras": holguras,
        "deltas": deltas,
        "residuos": residuos,
        "booleanos_o_u": all(valor in (0, 1) for valor in bits),
        "booleanos_d": all(valor in (0, 1) for valor in bits_d),
        "booleanos_delta": all(valor in (0, 1) for valor in deltas),
        "monotonia_valida": holguras == residuos,
        "holguras_en_rango": all(valor < p // 2 for valor in holguras),
        "orientacion_aciclica": _es_aciclica_tutte_dag(
            NODOS_TUTTE_BIPOLAR_R1CS, ARISTAS_TUTTE_BIPOLAR_R1CS,
            orientaciones),
        "fuentes": fuentes,
        "sumideros": sumideros,
        "bipolar_0_3": fuentes == [0] and sumideros == [3],
        "calibre_residuo": calibre,
        "calibre_valido": calibre == 0,
        "holguras_negativas": sum(1 for valor in holguras
                                  if valor > p // 2),
    }


def auditar_tutte_calibre_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_57: audita la fijacion de calibre y detecta el testigo maleable.

    * Variante blindada: las dos filas booleanas de ``delta`` y la fila de
      calibre pertenecen al ideal, el testigo canonico satisface la fila y
      el circuito admite un unico modelo. ``RC 0`` y clasificacion
      ``calibre_certificado``.
    * Sin esas tres filas el circuito admite los dos modelos bipolares;
      el testigo permutado lo demuestra y devuelve ``RC 2`` con familia
      ``calibre_maleable``.
    """
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido("la auditoria de calibre exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_TUTTE_CALIBRE_R1CS):
        raise FormatoR1CSInvalido(
            "los cables de calibre no siguen el orden canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_TUTTE_CALIBRE_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_TUTTE_CALIBRE_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de calibre no siguen el orden canonico")
    if binario["n_wires"] != len(NOMBRES_TUTTE_CALIBRE_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface el circuito de calibre")

    residuos = _residuos_tutte_calibre(cables, testigo, p)
    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]

    filas_calibre = {
        "booleana_delta0": _booleana_tutte_calibre("delta0"),
        "booleana_delta1": _booleana_tutte_calibre("delta1"),
        "lineal_u2_menos_u1": _fila_calibre(),
    }
    calibre = {}
    for nombre, fila in filas_calibre.items():
        objetivo = _restriccion_a_polinomio(fila, n_wires, p)
        calibre[nombre] = _pertenece_al_ideal(
            objetivo, generadores, monicos, p)
    calibre_presente = all(calibre.values())

    modelos_rigidos = _modelos_calibre(True)
    modelos_maleables = _modelos_calibre(False)
    modelos = (modelos_rigidos if calibre_presente
               else modelos_maleables)
    testigo_canonico = bool(
        residuos["orientaciones"] == [1] * 6
        and residuos["potenciales"] == [0, 1, 2, 3]
        and residuos["deltas"] == [0, 0])

    certificado = bool(
        calibre_presente
        and residuos["booleanos_o_u"] and residuos["booleanos_d"]
        and residuos["booleanos_delta"]
        and residuos["monotonia_valida"] and residuos["holguras_en_rango"]
        and residuos["orientacion_aciclica"] and residuos["bipolar_0_3"]
        and residuos["calibre_valido"] and testigo_canonico
        and len(modelos) == MODELOS_CALIBRE_RIGIDA)

    familia_falla = "ninguna"
    if not certificado:
        if not calibre_presente:
            familia_falla = "calibre_maleable"
        else:
            familia_falla = "testigo_no_canonico"

    if certificado:
        clasificacion = "calibre_certificado"
    elif familia_falla == "calibre_maleable":
        clasificacion = "vulnerable_calibre_maleable"
    else:
        clasificacion = "vulnerable_calibre_testigo_no_canonico"
    codigo = 0 if certificado else 2

    testigos_modelos = [
        {
            "orientaciones": modelo["orientaciones"],
            "potenciales": modelo["potenciales"],
            "holguras": modelo["holguras"],
            "delta": modelo["delta"],
        }
        for modelo in modelos
    ]
    return {
        "metodo": "auditoria_tutte_calibre_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_CALIBRE_R1CS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in ARISTAS_TUTTE_BIPOLAR_R1CS],
        "nodos": NODOS_TUTTE_BIPOLAR_R1CS,
        "witness_original": testigo,
        "orientaciones_originales": residuos["orientaciones"],
        "potenciales_originales": residuos["potenciales"],
        "holguras_originales": residuos["holguras"],
        "deltas_originales": residuos["deltas"],
        "booleanos_o_u": residuos["booleanos_o_u"],
        "booleanos_d": residuos["booleanos_d"],
        "booleanos_delta": residuos["booleanos_delta"],
        "monotonia_valida": residuos["monotonia_valida"],
        "holguras_en_rango": residuos["holguras_en_rango"],
        "orientacion_aciclica": residuos["orientacion_aciclica"],
        "fuentes": residuos["fuentes"],
        "sumideros": residuos["sumideros"],
        "bipolar_0_3": residuos["bipolar_0_3"],
        "calibre": calibre,
        "calibre_presente": calibre_presente,
        "calibre_residuo": residuos["calibre_residuo"],
        "calibre_valido": residuos["calibre_valido"],
        "modelos_rigidos": [m["orientaciones"] for m in modelos_rigidos],
        "modelos_maleables": [m["orientaciones"] for m in modelos_maleables],
        "n_modelos": len(modelos),
        "n_modelos_esperados": (MODELOS_CALIBRE_RIGIDA
                                if calibre_presente
                                else MODELOS_CALIBRE_MALEABLE),
        "testigos_modelos": testigos_modelos,
        "testigo_canonico": testigo_canonico,
        "certificado_calibre": certificado,
        "familia_falla": familia_falla,
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_60: flujo sin ceros sobre V4 = Z2 x Z2 en K4 (R1CS binario).
#
# Cada arista ``e`` transporta dos bits ``(x_e, y_e)``; el flujo vive en
# ``V4`` y es nulo en ningun lugar cuando ``(x_e, y_e) != (0, 0)``. Como en
# ``V4`` todo elemento es su propio inverso, la conservacion de Kirchhoff
# por vertice y coordenada es la condicion de paridad
#
#     sum_{e incidente a v} b_{e,c} - 2 c_{v,c} = 0,
#
# con ``c_{v,c}`` un bit de acarreo (la suma de tres bits es par, luego
# vale 0 o 2). El circuito usa ``1 + 12 + 8 = 21`` cables y, en la variante
# blindada, ``12 + 8 + 8 + 6 = 34`` restricciones: veinte sellos booleanos,
# ocho filas de paridad y seis compuertas
#
#     x_e y_e = x_e + y_e - 1,
#
# que prohiben exactamente ``(0, 0)``. El numero de modelos es
# ``F_K4(4) = (4-1)(4-2)(4-3) = 6``. Si se omite la compuerta de
# ``e5 = (2, 3)`` quedan 33 restricciones y el sistema admite 12 modelos:
# los seis sin ceros mas seis con ``e5 = 0`` (la cuenta correcta por
# enumeracion exhaustiva; la omision es la familia de falla
# ``omision_nowhere_zero``).
# ---------------------------------------------------------------------------

NOMBRES_TUTTE_FLUJO_V4_R1CS = (
    ["one"]
    + ["x%d" % indice for indice in range(6)]
    + ["y%d" % indice for indice in range(6)]
    + ["cx%d" % vertice for vertice in range(4)]
    + ["cy%d" % vertice for vertice in range(4)]
)

_CABLE_TUTTE_FLUJO_V4 = {
    nombre: indice
    for indice, nombre in enumerate(NOMBRES_TUTTE_FLUJO_V4_R1CS)
}

ARISTAS_TUTTE_FLUJO_V4_R1CS = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]

NODOS_TUTTE_FLUJO_V4_R1CS = 4
ELEMENTOS_V4 = ((0, 0), (1, 0), (0, 1), (1, 1))
MODELOS_FLUJO_V4_BLINDADO = 6
MODELOS_FLUJO_V4_CERO_PERMITIDO = 12


def _cable_flujo_v4(nombre):
    return _CABLE_TUTTE_FLUJO_V4[nombre]


def _booleana_flujo_v4(cable):
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1], [_cable_flujo_v4("one"), -1]],
        "C": [],
    }


def _terminos_paridad_flujo_v4():
    """Filas ``sum_{e incidente} b_{e,c} - 2 c_{v,c} = 0`` (sin signos)."""
    filas = []
    for vertice in range(NODOS_TUTTE_FLUJO_V4_R1CS):
        for coordenada in ("x", "y"):
            fila = []
            for origen, destino, indice in ARISTAS_TUTTE_FLUJO_V4_R1CS:
                if vertice in (origen, destino):
                    fila.append(
                        (_cable_flujo_v4("%s%d" % (coordenada, indice)), 1))
            fila.append(
                (_cable_flujo_v4("c%s%d" % (coordenada, vertice)), -2))
            filas.append(fila)
    return filas


def _compuerta_no_cero_flujo_v4(indice):
    """``x_e y_e - x_e - y_e + 1 = 0``: prohibe ``(x_e, y_e) = (0, 0)``."""
    cable_x = _cable_flujo_v4("x%d" % indice)
    cable_y = _cable_flujo_v4("y%d" % indice)
    return {
        "A": [[cable_x, 1]],
        "B": [[cable_y, 1]],
        "C": [[cable_x, 1], [cable_y, 1], [_cable_flujo_v4("one"), -1]],
    }


def _flujo_v4_r1cs_binario(blindada):
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_TUTTE_FLUJO_V4_R1CS)
    restricciones = [_booleana_flujo_v4(_cable_flujo_v4(nombre))
                     for nombre in NOMBRES_TUTTE_FLUJO_V4_R1CS[1:]]
    for fila in _terminos_paridad_flujo_v4():
        restricciones.append(_restriccion_lineal(fila, n_wires, p))
    for _, _, indice in ARISTAS_TUTTE_FLUJO_V4_R1CS:
        if not blindada and indice == 5:
            continue
        restricciones.append(_compuerta_no_cero_flujo_v4(indice))
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _acarreos_flujo_v4(flujos):
    """Acarreos ``c_{v,c} = (suma de bits incidentes) / 2`` o ``None``."""
    acarreos_x = []
    acarreos_y = []
    for vertice in range(NODOS_TUTTE_FLUJO_V4_R1CS):
        for coordenada, destino in ((0, acarreos_x), (1, acarreos_y)):
            total = sum(
                flujos[indice][coordenada]
                for origen, final, indice in ARISTAS_TUTTE_FLUJO_V4_R1CS
                if vertice in (origen, final))
            if total % 2:
                return None
            acarreo = total // 2
            if acarreo not in (0, 1):
                return None
            destino.append(acarreo)
    return acarreos_x + acarreos_y


def _testigo_flujo_v4(flujos):
    """Testigo canonico ``[one, x_e, y_e, cx_v, cy_v]`` o ``None``."""
    acarreos = _acarreos_flujo_v4(flujos)
    if acarreos is None:
        return None
    return ([1] + [flujo[0] for flujo in flujos]
            + [flujo[1] for flujo in flujos] + list(acarreos))


FLUJO_V4_CANONICO = (
    (1, 0), (0, 1), (1, 1), (1, 1), (0, 1), (1, 0))
FLUJO_V4_CERO_PERMITIDO = (
    (1, 0), (0, 1), (1, 1), (0, 1), (1, 1), (0, 0))


def _testigo_flujo_v4_valido():
    return _testigo_flujo_v4(FLUJO_V4_CANONICO)


def _testigo_flujo_v4_forjado():
    return _testigo_flujo_v4(FLUJO_V4_CERO_PERMITIDO)


def construir_tutte_flujo_v4_r1cs_bn254(blindada=True):
    """H_ZK_60: serializa el flujo sobre ``V4`` de K4 como R1CS binario.

    Cables: ``one``, doce bits ``x_e``/``y_e`` y ocho acarreos
    ``cx_v``/``cy_v`` (21). La variante blindada anade seis compuertas
    ``x_e y_e = x_e + y_e - 1``; sin la compuerta de ``e5`` el flujo con
    ``e5 = 0`` satisface las 33 restricciones restantes.
    """
    binario = _flujo_v4_r1cs_binario(bool(blindada))
    testigo = _testigo_flujo_v4_valido()
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError("el flujo V4 valido no satisface H_ZK_60")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_TUTTE_FLUJO_V4_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_FLUJO_V4_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _flujos_desde_bits_flujo_v4(cables, testigo, p):
    return [
        (testigo[cables["x%d" % indice]] % p,
         testigo[cables["y%d" % indice]] % p)
        for indice in range(len(ARISTAS_TUTTE_FLUJO_V4_R1CS))
    ]


def _residuos_flujo_v4(cables, testigo, p):
    bits = [testigo[cables[nombre]] % p
            for nombre in NOMBRES_TUTTE_FLUJO_V4_R1CS
            if nombre != "one"]
    flujos = _flujos_desde_bits_flujo_v4(cables, testigo, p)
    booleanos = all(valor in (0, 1) for valor in bits)
    paridad = []
    for vertice in range(NODOS_TUTTE_FLUJO_V4_R1CS):
        for coordenada in (0, 1):
            total = sum(flujos[indice][coordenada]
                        for origen, final, indice
                        in ARISTAS_TUTTE_FLUJO_V4_R1CS
                        if vertice in (origen, final))
            paridad.append({
                "vertice": vertice,
                "coordenada": "xy"[coordenada],
                "total": total,
                "par": total % 2,
                "valido": total % 2 == 0 and total // 2 in (0, 1),
            })
    aristas_cero = ["e%d" % indice
                    for indice, flujo in enumerate(flujos)
                    if flujo == (0, 0)]
    return {
        "bits": bits,
        "flujos": [[flujo[0], flujo[1]] for flujo in flujos],
        "booleanos": booleanos,
        "paridad": paridad,
        "paridad_valida": all(entrada["valido"] for entrada in paridad),
        "flujos_sin_ceros": not aristas_cero,
        "aristas_cero": aristas_cero,
    }


def _polinomio_compuerta_flujo_v4(indice, n_wires, p):
    return _restriccion_a_polinomio(
        _compuerta_no_cero_flujo_v4(indice), n_wires, p)


def _modelos_flujo_v4(binario):
    """Enumera los flujos de ``V4`` que satisfacen el R1CS dado."""
    from itertools import product

    p = binario["p"]
    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    modelos = []
    for combinacion in product(ELEMENTOS_V4,
                               repeat=len(ARISTAS_TUTTE_FLUJO_V4_R1CS)):
        testigo = _testigo_flujo_v4(combinacion)
        if testigo is None:
            continue
        if all(_evaluar_polinomio(generador, testigo, p) == 0
               for generador in generadores):
            modelos.append({"flujos": [[flujo[0], flujo[1]]
                                       for flujo in combinacion],
                            "testigo": testigo})
    return modelos


def auditar_tutte_flujo_v4_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_60: audita el flujo sobre ``V4`` de K4 en un R1CS binario.

    * Con las seis compuertas ``x_e y_e = x_e + y_e - 1`` el flujo
      ``(1,0),(0,1),(1,1),(1,1),(0,1),(1,0)`` no tiene ceros y cierra las
      ocho filas de paridad: ``RC 0`` y clasificacion
      ``flujo_v4_sin_ceros_certificado``.
    * Sin la compuerta de ``e5`` se sintetiza el modelo con ``e5 = (0,0)``
      que satisface las 33 restricciones restantes: ``RC 2`` y
      clasificacion ``vulnerable_flujo_v4_cero_permitido``.
    """
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria de flujo V4 exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_TUTTE_FLUJO_V4_R1CS):
        raise FormatoR1CSInvalido(
            "los cables de flujo V4 no siguen el orden canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_TUTTE_FLUJO_V4_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_TUTTE_FLUJO_V4_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de flujo V4 no siguen el orden canonico")
    if binario["n_wires"] != len(NOMBRES_TUTTE_FLUJO_V4_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red de flujo V4")

    residuos = _residuos_flujo_v4(cables, testigo, p)

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]
    compuertas = {}
    for _, _, indice in ARISTAS_TUTTE_FLUJO_V4_R1CS:
        objetivo = _polinomio_compuerta_flujo_v4(indice, n_wires, p)
        en_generadores = _monico_schur(objetivo, p) in monicos
        en_span = _en_span_schur(objetivo, generadores, p)
        compuertas["e%d" % indice] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellada": bool(en_generadores or en_span),
        }
    compuertas_presentes = all(compuerta["sellada"]
                               for compuerta in compuertas.values())

    certificado = bool(
        compuertas_presentes
        and residuos["booleanos"]
        and residuos["paridad_valida"]
        and residuos["flujos_sin_ceros"])

    modelos = _modelos_flujo_v4(binario)
    esperados = (MODELOS_FLUJO_V4_BLINDADO if compuertas_presentes
                 else MODELOS_FLUJO_V4_CERO_PERMITIDO)

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if not compuertas_presentes:
        for modelo in modelos:
            if any(flujo == [0, 0] for flujo in modelo["flujos"]):
                testigo_forjado = modelo["testigo"]
                break
        if testigo_forjado is None:
            raise AssertionError(
                "la compuerta ausente no sintetiza un flujo con cero")
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if not forjado_satisface:
            raise AssertionError(
                "el modelo con cero no satisface el R1CS")
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = _residuos_flujo_v4(
            cables, testigo_forjado, p)
        if residuos_forjado["flujos_sin_ceros"]:
            raise AssertionError("la forja no anula ninguna arista")
        if not residuos_forjado["paridad_valida"]:
            raise AssertionError("la forja no cierra la paridad")

    perfil = perfil_jacobiano_fp(r1cs_bytes, wtns_bytes)

    clasificacion = ("flujo_v4_sin_ceros_certificado"
                     if compuertas_presentes
                     else "vulnerable_flujo_v4_cero_permitido")
    codigo = 0 if compuertas_presentes else 2

    return {
        "metodo": "auditoria_tutte_flujo_v4_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_FLUJO_V4_R1CS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in ARISTAS_TUTTE_FLUJO_V4_R1CS],
        "nodos": NODOS_TUTTE_FLUJO_V4_R1CS,
        "witness_original": testigo,
        "bits_originales": residuos["bits"],
        "flujos_originales": residuos["flujos"],
        "booleanos": residuos["booleanos"],
        "paridad": residuos["paridad"],
        "paridad_valida": residuos["paridad_valida"],
        "flujos_sin_ceros": residuos["flujos_sin_ceros"],
        "aristas_cero": residuos["aristas_cero"],
        "compuertas_no_cero": compuertas,
        "compuertas_presentes": compuertas_presentes,
        "certificado_flujo_v4": certificado,
        "modelos": modelos,
        "n_modelos": len(modelos),
        "n_modelos_esperados": esperados,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "flujos": residuos_forjado["flujos"],
            "booleanos": residuos_forjado["booleanos"],
            "paridad_valida": residuos_forjado["paridad_valida"],
            "flujos_sin_ceros": residuos_forjado["flujos_sin_ceros"],
            "aristas_cero": residuos_forjado["aristas_cero"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not compuertas_presentes and forjado_satisface),
        "num_flujos_cero": (0 if residuos_forjado is None
                            else len(residuos_forjado["aristas_cero"])),
        "rango_jacobiano_fp": perfil["rango_jacobiano_fp"],
        "grados_libertad_locales": perfil["grados_libertad_locales"],
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_61: rango jacobiano exacto y grados de libertad locales sobre F_p.
#
# En el testigo ``w`` la fila ``i`` de la jacobiana de la red
#
#     (A w)_i (B w)_i - (C w)_i = 0
#
# es ``d/dw_j = A_{i,j} (B w)_i + B_{i,j} (A w)_i - C_{i,j}`` en ``F_p``.
# El rango se calcula por eliminacion gaussiana modular exacta y
#
#     dof(w) = (n_wires - 1) - rango_{F_p} J(w),
#
# descontando el cable constante ``one``. Un ``dof = 0`` con varias raices
# aisladas indica multiplicidad discreta (calibre); ``dof >= 1`` indica una
# restriccion continua abierta (sellos booleanos o compuertas ausentes).
# ---------------------------------------------------------------------------


def _fila_densa(combinacion, n_wires, p):
    fila = [0] * n_wires
    for cable, coeficiente in combinacion:
        fila[cable] = (fila[cable] + coeficiente) % p
    return fila


def _jacobiana_en_testigo(binario, testigo, con_constante=True):
    p = binario["p"]
    n_wires = binario["n_wires"]
    filas = []
    for restriccion in binario["restricciones"]:
        densa_a = _fila_densa(restriccion["A"], n_wires, p)
        densa_b = _fila_densa(restriccion["B"], n_wires, p)
        densa_c = _fila_densa(restriccion["C"], n_wires, p)
        valor_a = sum(a * w for a, w in zip(densa_a, testigo)) % p
        valor_b = sum(b * w for b, w in zip(densa_b, testigo)) % p
        fila = [(densa_a[j] * valor_b + densa_b[j] * valor_a
                 - densa_c[j]) % p for j in range(n_wires)]
        if not con_constante:
            fila = fila[1:]
        filas.append(fila)
    return filas


def rango_jacobiano_fp(binario, testigo):
    """Rango exacto de la jacobiana sobre los cables libres (sin ``one``)."""
    return _rango_schur(
        _jacobiana_en_testigo(binario, testigo, con_constante=False),
        binario["p"])


def grados_libertad_locales(binario, testigo):
    """``dof(w) = (n_wires - 1) - rango J(w)`` exacto sobre ``F_p``."""
    return ((binario["n_wires"] - 1)
            - rango_jacobiano_fp(binario, testigo))


def perfil_jacobiano_fp(r1cs_bytes, wtns_bytes):
    """H_ZK_61: rango jacobiano y grados de libertad de un fixture."""
    binario = parsear_r1cs(r1cs_bytes)
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])
    rango = rango_jacobiano_fp(binario, testigo)
    return {
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "rango_jacobiano_fp": rango,
        "grados_libertad_locales": binario["n_wires"] - 1 - rango,
    }


# ---------------------------------------------------------------------------
# H_ZK_63: pertenencia al espacio de ciclos F2 de K4 en R1CS binario.
#
# Cables: ``one``, seis indicadores ``z_e`` y cuatro acarreos ``c_v`` (11).
# Cada vertice impone la conservacion de paridad
#
#     sum_{e incidente a v} z_e - 2 c_v = 0,
#
# con ``z_e`` y ``c_v`` booleanos en la variante blindada: 4 lineales +
# 10 cuadraticas = 14 restricciones y exactamente 8 modelos, que son los
# 2^{beta1(K4)} subgrafos eulerianos (el espacio de ciclos sobre F2). El
# testigo del triangulo 0-1-2, ``z = (1,1,0,1,0,0)`` y
# ``c = (1,1,1,0)``, tiene jacobiana de rango 10 sobre F_p y ``dof = 0``.
#
# Si se omiten las booleanas de ``z5``, ``c2`` y ``c3`` (la arista
# ``e5 = (2,3)`` y sus dos vertices) quedan 11 restricciones que admiten
# la familia afin ``z = (0,0,0,0,0,2t)``, ``c = (0,0,t,t)`` para todo
# ``t`` en F_p. El testigo forjado ``t = 1`` satisface 11/11 restricciones,
# es no binario en F_p y colapsa el rango jacobiano a 9: ``dof = 1``, el
# primer grado de libertad continuo del kit.
# ---------------------------------------------------------------------------

NOMBRES_TUTTE_CICLOS_F2_R1CS = (
    ["one"]
    + ["z%d" % indice for indice in range(6)]
    + ["c%d" % vertice for vertice in range(4)]
)

_CABLE_TUTTE_CICLOS_F2 = {
    nombre: indice
    for indice, nombre in enumerate(NOMBRES_TUTTE_CICLOS_F2_R1CS)
}

ARISTAS_TUTTE_CICLOS_F2_R1CS = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]

NODOS_TUTTE_CICLOS_F2_R1CS = 4
MODELOS_CICLOS_F2_BLINDADO = 8
BOOLEANAS_OMITIDAS_CICLOS_F2 = ("z5", "c2", "c3")


def _cable_ciclos_f2(nombre):
    return _CABLE_TUTTE_CICLOS_F2[nombre]


def _booleana_ciclos_f2(cable):
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1], [_cable_ciclos_f2("one"), -1]],
        "C": [],
    }


def _terminos_paridad_ciclos_f2():
    """Filas ``sum_{e incidente a v} z_e - 2 c_v = 0``."""
    filas = []
    for vertice in range(NODOS_TUTTE_CICLOS_F2_R1CS):
        fila = []
        for origen, destino, indice in ARISTAS_TUTTE_CICLOS_F2_R1CS:
            if vertice in (origen, destino):
                fila.append((_cable_ciclos_f2("z%d" % indice), 1))
        fila.append((_cable_ciclos_f2("c%d" % vertice), -2))
        filas.append(fila)
    return filas


def _ciclos_f2_r1cs_binario(blindada):
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_TUTTE_CICLOS_F2_R1CS)
    restricciones = []
    for nombre in NOMBRES_TUTTE_CICLOS_F2_R1CS[1:]:
        if not blindada and nombre in BOOLEANAS_OMITIDAS_CICLOS_F2:
            continue
        restricciones.append(
            _booleana_ciclos_f2(_cable_ciclos_f2(nombre)))
    for fila in _terminos_paridad_ciclos_f2():
        restricciones.append(_restriccion_lineal(fila, n_wires, p))
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _acarreos_ciclos_f2(indicadores):
    """``c_v = (suma de z_e incidentes) / 2`` o ``None`` si no es entero."""
    acarreos = []
    for vertice in range(NODOS_TUTTE_CICLOS_F2_R1CS):
        total = sum(
            indicadores[indice]
            for origen, destino, indice in ARISTAS_TUTTE_CICLOS_F2_R1CS
            if vertice in (origen, destino))
        if total % 2:
            return None
        acarreo = total // 2
        if acarreo not in (0, 1):
            return None
        acarreos.append(acarreo)
    return acarreos


def _testigo_ciclos_f2(indicadores):
    acarreos = _acarreos_ciclos_f2(indicadores)
    if acarreos is None:
        return None
    return [1] + list(indicadores) + list(acarreos)


CICLOS_F2_CANONICO = (1, 1, 0, 1, 0, 0)
CICLOS_F2_FORJADO = (0, 0, 0, 0, 0, 2)


def _testigo_ciclos_f2_valido():
    return _testigo_ciclos_f2(CICLOS_F2_CANONICO)


def _testigo_ciclos_f2_forjado():
    return _testigo_ciclos_f2(CICLOS_F2_FORJADO)


def construir_tutte_ciclos_f2_r1cs_bn254(blindada=True):
    """H_ZK_63: serializa el espacio de ciclos F2 de K4 como R1CS binario."""
    binario = _ciclos_f2_r1cs_binario(bool(blindada))
    testigo = (_testigo_ciclos_f2_valido() if blindada
               else _testigo_ciclos_f2_forjado())
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError("el testigo de ciclos F2 no satisface H_ZK_63")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_TUTTE_CICLOS_F2_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_CICLOS_F2_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _residuos_ciclos_f2(cables, testigo, p):
    indicadores = [testigo[cables["z%d" % indice]] % p
                   for indice in range(len(ARISTAS_TUTTE_CICLOS_F2_R1CS))]
    acarreos = [testigo[cables["c%d" % vertice]] % p
                for vertice in range(NODOS_TUTTE_CICLOS_F2_R1CS)]
    booleanos = all(valor in (0, 1)
                    for valor in indicadores + acarreos)
    paridad = []
    for vertice in range(NODOS_TUTTE_CICLOS_F2_R1CS):
        total = sum(
            indicadores[indice]
            for origen, destino, indice in ARISTAS_TUTTE_CICLOS_F2_R1CS
            if vertice in (origen, destino))
        paridad.append({
            "vertice": vertice,
            "total": total,
            "par": total % 2,
            "acarreo": acarreos[vertice],
            "valido": (total - 2 * acarreos[vertice]) % p == 0,
            "par_entera": total % 2 == 0,
        })
    return {
        "z": indicadores,
        "c": acarreos,
        "booleanos": booleanos,
        "paridad": paridad,
        "paridad_valida": all(entrada["valido"]
                              for entrada in paridad),
        "en_kernel_f2": all(entrada["par_entera"]
                            for entrada in paridad),
        "z_no_binarios": ["z%d" % indice
                          for indice, valor in enumerate(indicadores)
                          if valor not in (0, 1)],
    }


def _modelos_ciclos_f2(binario):
    """Enumera los indicadores binarios ``z`` que satisfacen el R1CS."""
    from itertools import product

    p = binario["p"]
    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    modelos = []
    for indicadores in product((0, 1),
                               repeat=len(ARISTAS_TUTTE_CICLOS_F2_R1CS)):
        testigo = _testigo_ciclos_f2(indicadores)
        if testigo is None:
            continue
        if all(_evaluar_polinomio(generador, testigo, p) == 0
               for generador in generadores):
            modelos.append({
                "z": list(indicadores),
                "c": testigo[7:],
                "testigo": testigo,
            })
    return modelos


def auditar_tutte_ciclos_f2_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_63: audita el espacio de ciclos F2 de K4 en un R1CS binario."""
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido("la auditoria de ciclos F2 exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_TUTTE_CICLOS_F2_R1CS):
        raise FormatoR1CSInvalido(
            "los cables de ciclos F2 no siguen el orden canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_TUTTE_CICLOS_F2_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_TUTTE_CICLOS_F2_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de ciclos F2 no siguen el orden canonico")
    if binario["n_wires"] != len(NOMBRES_TUTTE_CICLOS_F2_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red de ciclos F2")

    residuos = _residuos_ciclos_f2(cables, testigo, p)

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]
    booleanas = {}
    for nombre in NOMBRES_TUTTE_CICLOS_F2_R1CS[1:]:
        objetivo = _restriccion_a_polinomio(
            _booleana_ciclos_f2(cables[nombre]), n_wires, p)
        en_generadores = _monico_schur(objetivo, p) in monicos
        en_span = _en_span_schur(objetivo, generadores, p)
        booleanas[nombre] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellada": bool(en_generadores or en_span),
        }
    completas = all(entrada["sellada"] for entrada in booleanas.values())

    certificado = bool(
        completas
        and residuos["booleanos"]
        and residuos["paridad_valida"]
        and residuos["en_kernel_f2"])

    modelos = _modelos_ciclos_f2(binario)
    esperados = MODELOS_CICLOS_F2_BLINDADO if completas else None

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if not completas:
        testigo_forjado = _testigo_ciclos_f2_forjado()
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if not forjado_satisface:
            raise AssertionError(
                "el testigo forjado de ciclos F2 no satisface el R1CS")
        wtns_forjado = serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = parsear_wtns(wtns_forjado)
        validar_wtns_para_circuito(reparseado, binario)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = _residuos_ciclos_f2(
            cables, testigo_forjado, p)
        if residuos_forjado["booleanos"]:
            raise AssertionError("la forja de ciclos F2 sigue siendo binaria")
        if not residuos_forjado["paridad_valida"]:
            raise AssertionError("la forja no cierra la paridad")
        if not residuos_forjado["en_kernel_f2"]:
            raise AssertionError(
                "la forja no pertenece al kernel F2 de K4")

    perfil = perfil_jacobiano_fp(r1cs_bytes, wtns_bytes)

    clasificacion = ("ciclos_f2_certificado" if completas
                     else "vulnerable_ciclos_f2_continuo")
    codigo = 0 if completas else 2

    return {
        "metodo": "auditoria_tutte_ciclos_f2_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_CICLOS_F2_R1CS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in ARISTAS_TUTTE_CICLOS_F2_R1CS],
        "nodos": NODOS_TUTTE_CICLOS_F2_R1CS,
        "witness_original": testigo,
        "z_originales": residuos["z"],
        "c_originales": residuos["c"],
        "booleanos": residuos["booleanos"],
        "paridad": residuos["paridad"],
        "paridad_valida": residuos["paridad_valida"],
        "en_kernel_f2": residuos["en_kernel_f2"],
        "z_no_binarios": residuos["z_no_binarios"],
        "booleanas": booleanas,
        "booleanas_completas": completas,
        "certificado_ciclos_f2": certificado,
        "modelos": modelos,
        "n_modelos": len(modelos) if completas else None,
        "n_modelos_binarios": len(modelos),
        "n_modelos_esperados": esperados,
        "continuo": not completas,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "z": residuos_forjado["z"],
            "c": residuos_forjado["c"],
            "booleanos": residuos_forjado["booleanos"],
            "paridad_valida": residuos_forjado["paridad_valida"],
            "en_kernel_f2": residuos_forjado["en_kernel_f2"],
            "z_no_binarios": residuos_forjado["z_no_binarios"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not completas and forjado_satisface),
        "rango_jacobiano_fp": perfil["rango_jacobiano_fp"],
        "grados_libertad_locales": perfil["grados_libertad_locales"],
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_66: espacio biciclico de K4 sobre F2 en R1CS binario.
#
# Cables (14): ``one``, seis indicadores ``z_e``, cuatro acarreos ``c_v`` y
# tres compuertas ``q_j``. Las cuatro filas de paridad de vertice
#
#     sum_{e incidente a v} z_e - 2 c_v = 0
#
# imponen ``z`` en el espacio de ciclos ``C(K4)``, de dimension 3 y ocho
# elementos. La compuerta contra el triangulo ``T1 = {e0, e1, e3}``
#
#     sum_{e en T1} z_e - 2 q2 = 0
#
# excluye los cuatro triangulos (interseccion impar) y deja exactamente
# los cuatro biciclos ``B(K4) = C(K4) interseccion Z(K4)``: el vacio y los
# tres 4-ciclos. Las dos compuertas contra los cortes estelares de ``v0`` y
# ``v1`` son vacuas sobre ciclos (todo ciclo corta un corte en 0 o 2
# aristas y su ``q_j`` es genuinamente booleano), y las trece filas
# booleanas ``x (x - 1) = 0`` sellan las trece variables no constantes.
#
# Variante blindada: 13 booleanas + 4 paridades + 3 compuertas = 20
# restricciones, 4 modelos (los biciclos), jacobiana de rango 13 y
# ``dof = 0``. Variante sub-restringida: se omiten la compuerta de ``T1``
# y la booleana de ``q2``, quedan 18 restricciones, vuelven los 8 ciclos,
# el rango cae a 12 y ``dof = 1``; el testigo forjado es el triangulo
# ``T1`` con ``z = (1,1,0,1,0,0)`` y ``q2 = 2``.
# ---------------------------------------------------------------------------

NOMBRES_TUTTE_BICICLOS_F2_R1CS = (
    ["one"]
    + ["z%d" % indice for indice in range(6)]
    + ["c%d" % vertice for vertice in range(4)]
    + ["q%d" % compuerta for compuerta in range(3)]
)

_CABLE_TUTTE_BICICLOS_F2 = {
    nombre: indice
    for indice, nombre in enumerate(NOMBRES_TUTTE_BICICLOS_F2_R1CS)
}

ARISTAS_TUTTE_BICICLOS_F2_R1CS = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]

NODOS_TUTTE_BICICLOS_F2_R1CS = 4
MODELOS_BICICLOS_F2_BLINDADO = 4

# Cortes estelares de los vertices 0 y 1 y triangulo 0-1-2.
CORTES_ESTELARES_BICICLOS_F2 = ((0, 1, 2), (0, 3, 4))
TRIANGULO_BICICLOS_F2 = (0, 1, 3)

BOOLEANAS_OMITIDAS_BICICLOS_F2 = ("q2",)

# Los ocho elementos de C(K4) como mascaras sobre las aristas e0..e5.
CICLOS_K4_MASCARAS = (0, 11, 21, 38, 56, 30, 45, 51)
BICICLOS_K4_MASCARAS = (0, 30, 45, 51)


def _cable_biciclos_f2(nombre):
    return _CABLE_TUTTE_BICICLOS_F2[nombre]


def _booleana_biciclos_f2(cable):
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1], [_cable_biciclos_f2("one"), -1]],
        "C": [],
    }


def _terminos_paridad_biciclos_f2():
    """Filas ``sum_{e incidente a v} z_e - 2 c_v = 0``."""
    filas = []
    for vertice in range(NODOS_TUTTE_BICICLOS_F2_R1CS):
        fila = []
        for origen, destino, indice in ARISTAS_TUTTE_BICICLOS_F2_R1CS:
            if vertice in (origen, destino):
                fila.append((_cable_biciclos_f2("z%d" % indice), 1))
        fila.append((_cable_biciclos_f2("c%d" % vertice), -2))
        filas.append(fila)
    return filas


def _terminos_compuerta_biciclos_f2(corte, compuerta):
    """Fila ``sum_{e en corte} z_e - 2 q_j = 0``."""
    return ([(_cable_biciclos_f2("z%d" % indice), 1) for indice in corte]
            + [(_cable_biciclos_f2("q%d" % compuerta), -2)])


def _biciclos_f2_r1cs_binario(blindada):
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_TUTTE_BICICLOS_F2_R1CS)
    restricciones = []
    for nombre in NOMBRES_TUTTE_BICICLOS_F2_R1CS[1:]:
        if not blindada and nombre in BOOLEANAS_OMITIDAS_BICICLOS_F2:
            continue
        restricciones.append(
            _booleana_biciclos_f2(_cable_biciclos_f2(nombre)))
    for fila in _terminos_paridad_biciclos_f2():
        restricciones.append(_restriccion_lineal(fila, n_wires, p))
    for compuerta, corte in enumerate(CORTES_ESTELARES_BICICLOS_F2):
        restricciones.append(_restriccion_lineal(
            _terminos_compuerta_biciclos_f2(corte, compuerta),
            n_wires, p))
    if blindada:
        restricciones.append(_restriccion_lineal(
            _terminos_compuerta_biciclos_f2(TRIANGULO_BICICLOS_F2, 2),
            n_wires, p))
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _acarreos_biciclos_f2(indicadores):
    """``c_v = (suma de z_e incidentes) / 2`` o ``None`` si no es entero."""
    acarreos = []
    for vertice in range(NODOS_TUTTE_BICICLOS_F2_R1CS):
        total = sum(
            indicadores[indice]
            for origen, destino, indice in ARISTAS_TUTTE_BICICLOS_F2_R1CS
            if vertice in (origen, destino))
        if total % 2:
            return None
        acarreo = total // 2
        if acarreo not in (0, 1):
            return None
        acarreos.append(acarreo)
    return acarreos


def _cargas_biciclos_f2(indicadores, con_compuerta_t1=True):
    """Cargas ``q_j`` determinadas por las compuertas de corte."""
    cargas = []
    for corte in CORTES_ESTELARES_BICICLOS_F2:
        total = sum(indicadores[indice] for indice in corte)
        if total % 2:
            return None
        carga = total // 2
        if carga not in (0, 1):
            return None
        cargas.append(carga)
    if con_compuerta_t1:
        total = sum(indicadores[indice] for indice in TRIANGULO_BICICLOS_F2)
        if total % 2:
            return None
        carga = total // 2
        if carga not in (0, 1):
            return None
        cargas.append(carga)
    else:
        cargas.append(0)
    return cargas


def _testigo_biciclos_f2(indicadores, con_compuerta_t1=True):
    acarreos = _acarreos_biciclos_f2(indicadores)
    if acarreos is None:
        return None
    cargas = _cargas_biciclos_f2(indicadores, con_compuerta_t1)
    if cargas is None:
        return None
    return [1] + list(indicadores) + list(acarreos) + list(cargas)


# 4-ciclo D2 = {e0, e1, e4, e5}: biciclo no trivial de B(K4).
BICICLOS_F2_CANONICO = (1, 1, 0, 0, 1, 1)
# Triangulo T1 = {e0, e1, e3}: ciclo que no es corte.
BICICLOS_F2_FORJADO = (1, 1, 0, 1, 0, 0)


def _testigo_biciclos_f2_valido():
    return _testigo_biciclos_f2(BICICLOS_F2_CANONICO)


def _testigo_biciclos_f2_forjado():
    acarreos = _acarreos_biciclos_f2(BICICLOS_F2_FORJADO)
    return [1] + list(BICICLOS_F2_FORJADO) + list(acarreos) + [1, 1, 2]


def construir_tutte_biciclos_f2_r1cs_bn254(blindada=True):
    """H_ZK_66: serializa el espacio biciclico de K4 como R1CS binario."""
    binario = _biciclos_f2_r1cs_binario(bool(blindada))
    testigo = (_testigo_biciclos_f2_valido() if blindada
               else _testigo_biciclos_f2_forjado())
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError("el testigo de biciclos F2 no satisface H_ZK_66")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_TUTTE_BICICLOS_F2_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_BICICLOS_F2_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def _mascara_biciclos_f2(indicadores):
    return sum(int(valor) << indice
               for indice, valor in enumerate(indicadores))


def _en_espacio_biciclos_k4(indicadores):
    """``z`` pertenece a ``C(K4)`` y es ortogonal a todos los ciclos."""
    mascara = _mascara_biciclos_f2(indicadores)
    if mascara not in CICLOS_K4_MASCARAS:
        return False
    for ciclo in CICLOS_K4_MASCARAS:
        if bin(mascara & ciclo).count("1") % 2:
            return False
    return mascara in BICICLOS_K4_MASCARAS


def _residuos_biciclos_f2(cables, testigo, p):
    indicadores = [testigo[cables["z%d" % indice]] % p
                   for indice in range(len(ARISTAS_TUTTE_BICICLOS_F2_R1CS))]
    acarreos = [testigo[cables["c%d" % vertice]] % p
                for vertice in range(NODOS_TUTTE_BICICLOS_F2_R1CS)]
    cargas = [testigo[cables["q%d" % compuerta]] % p
              for compuerta in range(3)]
    booleanos = all(valor in (0, 1)
                    for valor in indicadores + acarreos + cargas)
    paridad = []
    for vertice in range(NODOS_TUTTE_BICICLOS_F2_R1CS):
        total = sum(
            indicadores[indice]
            for origen, destino, indice in ARISTAS_TUTTE_BICICLOS_F2_R1CS
            if vertice in (origen, destino))
        paridad.append({
            "vertice": vertice,
            "total": total,
            "par": total % 2,
            "acarreo": acarreos[vertice],
            "valido": (total - 2 * acarreos[vertice]) % p == 0,
            "par_entera": total % 2 == 0,
        })
    compuertas = []
    cortes = list(CORTES_ESTELARES_BICICLOS_F2) + [TRIANGULO_BICICLOS_F2]
    for compuerta, corte in enumerate(cortes):
        total = sum(indicadores[indice] for indice in corte)
        compuertas.append({
            "compuerta": compuerta,
            "corte": list(corte),
            "total": total,
            "par": total % 2,
            "q": cargas[compuerta],
            "valido": (total - 2 * cargas[compuerta]) % p == 0,
            "par_entera": total % 2 == 0,
        })
    return {
        "z": indicadores,
        "c": acarreos,
        "q": cargas,
        "mascara": _mascara_biciclos_f2(indicadores),
        "booleanos": booleanos,
        "paridad": paridad,
        "compuertas": compuertas,
        "paridad_valida": all(entrada["valido"]
                              for entrada in paridad),
        "compuertas_validas": all(entrada["valido"]
                                  for entrada in compuertas),
        "en_kernel_f2": all(entrada["par_entera"]
                            for entrada in paridad),
        "en_biciclos": _en_espacio_biciclos_k4(indicadores),
        "z_no_binarios": ["z%d" % indice
                          for indice, valor in enumerate(indicadores)
                          if valor not in (0, 1)],
    }


def _modelos_biciclos_f2(binario, con_compuerta_t1):
    """Enumera los indicadores binarios ``z`` que satisfacen el R1CS."""
    from itertools import product

    p = binario["p"]
    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    modelos = []
    for indicadores in product((0, 1),
                               repeat=len(ARISTAS_TUTTE_BICICLOS_F2_R1CS)):
        testigo = _testigo_biciclos_f2(indicadores, con_compuerta_t1)
        if testigo is None:
            continue
        if all(_evaluar_polinomio(generador, testigo, p) == 0
               for generador in generadores):
            modelos.append({
                "z": list(indicadores),
                "c": testigo[7:11],
                "q": testigo[11:],
                "testigo": testigo,
            })
    return modelos


def auditar_tutte_biciclos_f2_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_66: audita el espacio biciclico de K4 en un R1CS binario."""
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria de biciclos F2 exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_TUTTE_BICICLOS_F2_R1CS):
        raise FormatoR1CSInvalido(
            "los cables de biciclos F2 no siguen el orden canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_TUTTE_BICICLOS_F2_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_TUTTE_BICICLOS_F2_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de biciclos F2 no siguen el orden canonico")
    if binario["n_wires"] != len(NOMBRES_TUTTE_BICICLOS_F2_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red de biciclos F2")

    residuos = _residuos_biciclos_f2(cables, testigo, p)

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]

    def sellada(terminos):
        objetivo = _restriccion_a_polinomio(
            _restriccion_lineal(terminos, n_wires, p), n_wires, p)
        en_generadores = _monico_schur(objetivo, p) in monicos
        en_span = _en_span_schur(objetivo, generadores, p)
        return bool(en_generadores or en_span), en_generadores, en_span

    booleanas = {}
    for nombre in NOMBRES_TUTTE_BICICLOS_F2_R1CS[1:]:
        cable = cables[nombre]
        objetivo = _restriccion_a_polinomio(
            _booleana_biciclos_f2(cable), n_wires, p)
        en_generadores = _monico_schur(objetivo, p) in monicos
        en_span = _en_span_schur(objetivo, generadores, p)
        booleanas[nombre] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellada": bool(en_generadores or en_span),
        }
    completas = all(entrada["sellada"] for entrada in booleanas.values())

    compuerta_t1, _, _ = sellada(
        _terminos_compuerta_biciclos_f2(TRIANGULO_BICICLOS_F2, 2))

    certificado = bool(
        completas
        and compuerta_t1
        and residuos["booleanos"]
        and residuos["paridad_valida"]
        and residuos["compuertas_validas"]
        and residuos["en_kernel_f2"]
        and residuos["en_biciclos"])

    modelos = _modelos_biciclos_f2(binario, compuerta_t1)
    if certificado and len(modelos) != MODELOS_BICICLOS_F2_BLINDADO:
        certificado = False
    esperados = MODELOS_BICICLOS_F2_BLINDADO if compuerta_t1 else None
    exactos = (len(modelos) == MODELOS_BICICLOS_F2_BLINDADO
               if compuerta_t1 else None)

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if not certificado:
        testigo_forjado = _testigo_biciclos_f2_forjado()
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if forjado_satisface:
            wtns_forjado = serializar_wtns(
                p, binario["field_size"], testigo_forjado)
            wtns_forjado_hex = wtns_forjado.hex()
            wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
            reparseado = parsear_wtns(wtns_forjado)
            validar_wtns_para_circuito(reparseado, binario)
            forjado_reparsea = reparseado["witness"] == testigo_forjado
            residuos_forjado = _residuos_biciclos_f2(
                cables, testigo_forjado, p)

    perfil = perfil_jacobiano_fp(r1cs_bytes, wtns_bytes)

    clasificacion = ("biciclos_f2_certificado" if certificado
                     else "vulnerable_biciclos_f2_continuo")
    codigo = 0 if certificado else 2

    return {
        "metodo": "auditoria_tutte_biciclos_f2_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_BICICLOS_F2_R1CS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in ARISTAS_TUTTE_BICICLOS_F2_R1CS],
        "nodos": NODOS_TUTTE_BICICLOS_F2_R1CS,
        "witness_original": testigo,
        "z_originales": residuos["z"],
        "c_originales": residuos["c"],
        "q_originales": residuos["q"],
        "mascara_biciclo": residuos["mascara"],
        "booleanos": residuos["booleanos"],
        "paridad": residuos["paridad"],
        "paridad_valida": residuos["paridad_valida"],
        "compuertas": residuos["compuertas"],
        "compuertas_validas": residuos["compuertas_validas"],
        "compuerta_t1": compuerta_t1,
        "en_kernel_f2": residuos["en_kernel_f2"],
        "en_biciclos": residuos["en_biciclos"],
        "z_no_binarios": residuos["z_no_binarios"],
        "booleanas": booleanas,
        "booleanas_completas": completas,
        "certificado_biciclos_f2": certificado,
        "modelos": modelos,
        "n_modelos": len(modelos) if certificado else None,
        "n_modelos_binarios": len(modelos),
        "n_modelos_esperados": esperados,
        "modelos_exactos": exactos,
        "continuo": not certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "z": residuos_forjado["z"],
            "c": residuos_forjado["c"],
            "q": residuos_forjado["q"],
            "mascara": residuos_forjado["mascara"],
            "booleanos": residuos_forjado["booleanos"],
            "paridad_valida": residuos_forjado["paridad_valida"],
            "compuertas_validas": residuos_forjado["compuertas_validas"],
            "en_kernel_f2": residuos_forjado["en_kernel_f2"],
            "en_biciclos": residuos_forjado["en_biciclos"],
            "z_no_binarios": residuos_forjado["z_no_binarios"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not certificado and forjado_satisface),
        "rango_jacobiano_fp": perfil["rango_jacobiano_fp"],
        "grados_libertad_locales": perfil["grados_libertad_locales"],
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_69: orientaciones aciclicas de K4 en R1CS binario.
#
# Stanley identifica las orientaciones aciclicas de un grafo con la
# evaluacion ``T_G(2, 0)``. Para ``K4`` hay 24 orientaciones aciclicas: la
# eleccion de las seis aristas es un bit ``d_e`` (``d_e = 1`` orienta
# ``u -> v``) y la aciclicidad equivale a que ninguno de los cuatro
# triangulos sea dirigido. Cada triangulo ``{a, b, c}`` se sella con la
# compuerta lineal ``u_j = d_a - d_b + d_c`` y la restriccion
#
#     u_j (u_j - 1) = 0,
#
# que sobre bits equivale a ``0 <= u_j <= 1``: las seis orientaciones
# transitivas de cada triangulo dan ``u_j = 0`` o ``1`` y las dos ciclicas
# dan ``u_j = -1`` o ``2``.
#
# Cables: ``one`` y los seis indicadores ``d_e`` (7). La variante blindada
# impone las seis booleanas ``d_e (d_e - 1) = 0`` y las cuatro compuertas
# de triangulo: 10 restricciones, 24 modelos (exactamente las orientaciones
# aciclicas), jacobiana de rango 6, ``dof = 0`` y redundancia 4. La variante
# sub-restringida omite la compuerta del cuarto triangulo: 9 restricciones,
# 28 modelos (los 24 aciclicos mas 4 orientaciones con un unico triangulo
# dirigido), rango 6, ``dof = 0`` y redundancia 3. El testigo forjado
# ``d = (1,1,1,1,0,1)`` satisface las 9 restricciones y no es aciclico.
#
# Las cuatro compuertas son combinaciones lineales de las seis booleanas,
# de modo que el rango jacobiano no crece con ellas y la redundancia
# publicada es exactamente ``m - r`` (10 - 6 = 4 y 9 - 6 = 3).
# ---------------------------------------------------------------------------

NOMBRES_TUTTE_ACICLICO_K4_R1CS = (
    ["one"] + ["d%d" % indice for indice in range(6)]
)

_CABLE_TUTTE_ACICLICO_K4 = {
    nombre: indice
    for indice, nombre in enumerate(NOMBRES_TUTTE_ACICLICO_K4_R1CS)
}

ARISTAS_TUTTE_ACICLICO_K4_R1CS = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]

NODOS_TUTTE_ACICLICO_K4_R1CS = 4

# Coeficientes ``(a, b, c)`` de cada triangulo sobre las seis aristas.
COMPUERTAS_ACICLICAS_K4 = (
    (1, -1, 0, 1, 0, 0),
    (1, 0, -1, 0, 1, 0),
    (0, 1, -1, 0, 0, 1),
    (0, 0, 0, 1, -1, 1),
)

TRIANGULOS_ACICLICOS_K4 = ((0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5))

MODELOS_ACICLICO_K4_BLINDADO = 24
MODELOS_ACICLICO_K4_SUBRESTRINGIDO = 28

# Orientacion transitiva ``0 -> 1 -> 2 -> 3`` con todos los bits a 1.
ACICLICO_K4_CANONICO = (1, 1, 1, 1, 1, 1)
# Ciclo ``0 -> 1 -> 2 -> 3 -> 0``: falla solo la compuerta del triangulo 3.
ACICLICO_K4_FORJADO = (1, 1, 1, 1, 0, 1)


def _cable_aciclico_k4(nombre):
    return _CABLE_TUTTE_ACICLICO_K4[nombre]


def _terminos_compuerta_aciclico_k4(coeficientes):
    return [(_cable_aciclico_k4("d%d" % indice), coeficiente)
            for indice, coeficiente in enumerate(coeficientes)
            if coeficiente]


def _cuadratica_booleana_aciclico_k4(terminos):
    """Restriccion ``u (u - 1) = 0`` para la forma lineal ``u``."""
    return {
        "A": list(terminos),
        "B": list(terminos) + [(_cable_aciclico_k4("one"), -1)],
        "C": [],
    }


def _booleana_aciclico_k4(cable):
    return _cuadratica_booleana_aciclico_k4([(cable, 1)])


def _aciclico_k4_r1cs_binario(blindada):
    p = PRIMO_MICRORED_BN254
    n_wires = len(NOMBRES_TUTTE_ACICLICO_K4_R1CS)
    restricciones = []
    for indice in range(6):
        restricciones.append(
            _booleana_aciclico_k4(_cable_aciclico_k4("d%d" % indice)))
    for compuerta, coeficientes in enumerate(COMPUERTAS_ACICLICAS_K4):
        if not blindada and compuerta == 3:
            continue
        restricciones.append(_cuadratica_booleana_aciclico_k4(
            _terminos_compuerta_aciclico_k4(coeficientes)))
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _valores_compuertas_aciclico_k4(indicadores):
    return [sum(coeficiente * valor
                for coeficiente, valor in zip(coeficientes, indicadores))
            for coeficientes in COMPUERTAS_ACICLICAS_K4]


def _orientacion_aciclica_k4(indicadores):
    """``d_e = 1`` orienta ``u -> v``; detecta ciclos dirigidos por DFS."""
    adyacencia = [[] for _ in range(NODOS_TUTTE_ACICLICO_K4_R1CS)]
    for indice, (origen, destino, _) in enumerate(
            ARISTAS_TUTTE_ACICLICO_K4_R1CS):
        if indicadores[indice]:
            adyacencia[origen].append(destino)
        else:
            adyacencia[destino].append(origen)
    color = [0] * NODOS_TUTTE_ACICLICO_K4_R1CS

    def visita(vertice):
        color[vertice] = 1
        for siguiente in adyacencia[vertice]:
            if color[siguiente] == 1:
                return True
            if color[siguiente] == 0 and visita(siguiente):
                return True
        color[vertice] = 2
        return False

    for vertice in range(NODOS_TUTTE_ACICLICO_K4_R1CS):
        if color[vertice] == 0 and visita(vertice):
            return False
    return True


def _orientacion_dirigida_k4(indicadores):
    return [[origen, destino, indice,
             1 if indicadores[indice] else 0]
            for origen, destino, indice in ARISTAS_TUTTE_ACICLICO_K4_R1CS]


def _residuos_aciclico_k4(cables, testigo, p):
    indicadores = [testigo[cables["d%d" % indice]] % p
                   for indice in range(6)]
    valores = _valores_compuertas_aciclico_k4(indicadores)
    booleanos = all(valor in (0, 1) for valor in indicadores + valores)
    compuertas = []
    for compuerta, coeficientes in enumerate(COMPUERTAS_ACICLICAS_K4):
        valor = valores[compuerta]
        compuertas.append({
            "compuerta": compuerta,
            "triangulo": list(TRIANGULOS_ACICLICOS_K4[compuerta]),
            "coeficientes": list(coeficientes),
            "u": valor,
            "valido": (valor * (valor - 1)) % p == 0,
            "en_rango": valor in (0, 1),
        })
    return {
        "d": indicadores,
        "u": valores,
        "booleanos": booleanos,
        "compuertas": compuertas,
        "compuertas_validas": all(entrada["valido"]
                                  for entrada in compuertas),
        "aciclico": _orientacion_aciclica_k4(indicadores),
        "orientacion": _orientacion_dirigida_k4(indicadores),
        "d_no_binarios": ["d%d" % indice
                          for indice, valor in enumerate(indicadores)
                          if valor not in (0, 1)],
    }


def _modelos_aciclico_k4(binario):
    """Enumera las orientaciones binarias que satisfacen el R1CS."""
    from itertools import product

    p = binario["p"]
    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    modelos = []
    for indicadores in product((0, 1), repeat=6):
        testigo = [1] + list(indicadores)
        if all(_evaluar_polinomio(generador, testigo, p) == 0
               for generador in generadores):
            valores = _valores_compuertas_aciclico_k4(indicadores)
            modelos.append({
                "d": list(indicadores),
                "u": valores,
                "testigo": testigo,
                "aciclico": _orientacion_aciclica_k4(indicadores),
            })
    return modelos


def construir_tutte_aciclico_k4_r1cs_bn254(blindada=True):
    """H_ZK_69: serializa las orientaciones aciclicas de K4 como R1CS."""
    binario = _aciclico_k4_r1cs_binario(bool(blindada))
    indicadores = (ACICLICO_K4_CANONICO if blindada
                   else ACICLICO_K4_FORJADO)
    testigo = [1] + list(indicadores)
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError(
            "el testigo de orientaciones aciclicas no satisface H_ZK_69")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_TUTTE_ACICLICO_K4_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_ACICLICO_K4_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def auditar_tutte_aciclico_k4_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_69: audita las orientaciones aciclicas de K4 en R1CS."""
    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria de orientaciones aciclicas exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_TUTTE_ACICLICO_K4_R1CS):
        raise FormatoR1CSInvalido(
            "los cables de orientaciones aciclicas no siguen el orden "
            "canonico")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_TUTTE_ACICLICO_K4_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_TUTTE_ACICLICO_K4_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables de orientaciones aciclicas no siguen el orden "
            "canonico")
    if binario["n_wires"] != len(NOMBRES_TUTTE_ACICLICO_K4_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface la red de orientaciones "
            "aciclicas")

    residuos = _residuos_aciclico_k4(cables, testigo, p)

    n_wires = binario["n_wires"]
    generadores = [_restriccion_a_polinomio(restriccion, n_wires, p)
                   for restriccion in binario["restricciones"]]
    monicos = [_monico_schur(g, p) for g in generadores if g]

    booleanas = {}
    for nombre in NOMBRES_TUTTE_ACICLICO_K4_R1CS[1:]:
        cable = cables[nombre]
        objetivo = _restriccion_a_polinomio(
            _booleana_aciclico_k4(cable), n_wires, p)
        en_generadores = _monico_schur(objetivo, p) in monicos
        en_span = _en_span_schur(objetivo, generadores, p)
        booleanas[nombre] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellada": bool(en_generadores or en_span),
        }
    completas = all(entrada["sellada"] for entrada in booleanas.values())

    objetivo_t3 = _restriccion_a_polinomio(
        _cuadratica_booleana_aciclico_k4(
            _terminos_compuerta_aciclico_k4(COMPUERTAS_ACICLICAS_K4[3])),
        n_wires, p)
    compuerta_t3 = bool(
        _monico_schur(objetivo_t3, p) in monicos
        or _en_span_schur(objetivo_t3, generadores, p))

    certificado = bool(
        completas
        and compuerta_t3
        and residuos["booleanos"]
        and residuos["compuertas_validas"]
        and residuos["aciclico"])

    modelos = _modelos_aciclico_k4(binario)
    if certificado and len(modelos) != MODELOS_ACICLICO_K4_BLINDADO:
        certificado = False
    esperados = MODELOS_ACICLICO_K4_BLINDADO if compuerta_t3 else None
    exactos = (len(modelos) == MODELOS_ACICLICO_K4_BLINDADO
               if compuerta_t3 else None)

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False

    if not certificado:
        testigo_forjado = [1] + list(ACICLICO_K4_FORJADO)
        forjado_satisface = _verificar_satisfaccion(
            binario, testigo_forjado)
        if forjado_satisface:
            wtns_forjado = serializar_wtns(
                p, binario["field_size"], testigo_forjado)
            wtns_forjado_hex = wtns_forjado.hex()
            wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
            reparseado = parsear_wtns(wtns_forjado)
            validar_wtns_para_circuito(reparseado, binario)
            forjado_reparsea = reparseado["witness"] == testigo_forjado
            residuos_forjado = _residuos_aciclico_k4(
                cables, testigo_forjado, p)

    perfil = perfil_jacobiano_fp(r1cs_bytes, wtns_bytes)

    clasificacion = ("aciclico_k4_certificado" if certificado
                     else "vulnerable_aciclico_k4_con_ciclo")
    codigo = 0 if certificado else 2

    return {
        "metodo": "auditoria_tutte_aciclico_k4_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_TUTTE_ACICLICO_K4_R1CS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in ARISTAS_TUTTE_ACICLICO_K4_R1CS],
        "nodos": NODOS_TUTTE_ACICLICO_K4_R1CS,
        "witness_original": testigo,
        "d_originales": residuos["d"],
        "u_originales": residuos["u"],
        "booleanos": residuos["booleanos"],
        "compuertas": residuos["compuertas"],
        "compuertas_validas": residuos["compuertas_validas"],
        "compuerta_t3": compuerta_t3,
        "aciclico": residuos["aciclico"],
        "orientacion": residuos["orientacion"],
        "d_no_binarios": residuos["d_no_binarios"],
        "booleanas": booleanas,
        "booleanas_completas": completas,
        "certificado_aciclico": certificado,
        "modelos": modelos,
        "n_modelos": len(modelos) if certificado else None,
        "n_modelos_binarios": len(modelos),
        "n_modelos_esperados": esperados,
        "modelos_exactos": exactos,
        "continuo": not certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "d": residuos_forjado["d"],
            "u": residuos_forjado["u"],
            "booleanos": residuos_forjado["booleanos"],
            "compuertas_validas": residuos_forjado["compuertas_validas"],
            "aciclico": residuos_forjado["aciclico"],
            "orientacion": residuos_forjado["orientacion"],
            "d_no_binarios": residuos_forjado["d_no_binarios"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not certificado and forjado_satisface),
        "rango_jacobiano_fp": perfil["rango_jacobiano_fp"],
        "grados_libertad_locales": perfil["grados_libertad_locales"],
        "clasificacion": clasificacion,
        "rc": codigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_72: el laplaciano de K4 en R1CS, el calibre como grado de libertad y
# la torsion entera invisible sobre F_p.
#
# Cables: ``one`` y cuatro potenciales ``x0..x3`` (5). La fila del vertice
# ``i`` impone la conservacion ``(L x)_i = b_i`` como producto
# ``((L x)_i - b_i) * 1 = 0``; la variante blindada anade ademas el calibre
# ``x0 = 0``. Sobre ``F_p`` el nucleo del laplaciano es la recta de las
# constantes, de modo que la fibra sin calibre es una familia afin de
# ``dof = 1``; el calibre la corta y deja un unico modelo con ``dof = 0``.
#
# La imagen entera ``L Z^4`` es un subreticulo de indice ``|K(K4)| = 16``
# dentro del hiperplano ``sum b = 0``, con ``K(K4) = Z/4 + Z/4``. La inyeccion
# ``b = e0 - e1`` vive en la imagen modular y no en la entera: sobre ``F_p``
# el testigo ``x = (1/4, -1/4, 0, 0)`` satisface las cuatro filas y no existe
# ningun flujo entero detras. Es un falso positivo modular, y ningun cuerpo
# puede detectarlo: la torsion no sobrevive a ``Z -> F_p``.
# ---------------------------------------------------------------------------

NOMBRES_LAPLACIANO_K4_R1CS = ("one", "x0", "x1", "x2", "x3")

_CABLE_LAPLACIANO_K4 = {
    nombre: indice
    for indice, nombre in enumerate(NOMBRES_LAPLACIANO_K4_R1CS)
}

NODOS_LAPLACIANO_K4_R1CS = 4

LAPLACIANO_K4 = (
    (3, -1, -1, -1),
    (-1, 3, -1, -1),
    (-1, -1, 3, -1),
    (-1, -1, -1, 3),
)

# ``b = L e0``: inyeccion con preimagen entera ``x = (1,0,0,0)``.
INYECCION_BLINDADA = (3, -1, -1, -1)
# ``b = e0 - e1``: en la imagen modular y fuera de la entera.
INYECCION_FORJADA = (1, -1, 0, 0)

# Con el calibre ``x0 = 0`` el flujo entero es ``e0 - 1 = (0,-1,-1,-1)``.
TESTIGO_BLINDADO = (0, -1, -1, -1)

ORDEN_JACOBIANO_K4 = 16
TORSION_LAPLACIANO_K4 = "Z/4 + Z/4"
MODELOS_LAPLACIANO_BLINDADO = 1


def _cable_laplaciano_k4(nombre):
    return _CABLE_LAPLACIANO_K4[nombre]


def _restriccion_conservacion(indice, inyeccion):
    terminos = [(_cable_laplaciano_k4("x%d" % columna), coeficiente)
                for columna, coeficiente
                in enumerate(LAPLACIANO_K4[indice]) if coeficiente]
    if inyeccion[indice]:
        terminos.append((_cable_laplaciano_k4("one"), -inyeccion[indice]))
    return {
        "A": terminos,
        "B": [(_cable_laplaciano_k4("one"), 1)],
        "C": [],
    }


def _restriccion_calibre():
    return {
        "A": [(_cable_laplaciano_k4("x0"), 1)],
        "B": [(_cable_laplaciano_k4("one"), 1)],
        "C": [],
    }


def _laplaciano_k4_r1cs_binario(blindada):
    p = PRIMO_MICRORED_BN254
    inyeccion = INYECCION_BLINDADA if blindada else INYECCION_FORJADA
    restricciones = [_restriccion_conservacion(indice, inyeccion)
                     for indice in range(NODOS_LAPLACIANO_K4_R1CS)]
    if blindada:
        restricciones.append(_restriccion_calibre())
    n_wires = len(NOMBRES_LAPLACIANO_K4_R1CS)
    binario = {
        "field_size": (p.bit_length() + 7) // 8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 0,
        "n_prv_in": n_wires - 2,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario


def _testigo_laplaciano_k4(blindada, p):
    if blindada:
        return [1] + [valor % p for valor in TESTIGO_BLINDADO]
    inverso = pow(4, p - 2, p)
    return [1, inverso, (-inverso) % p, 0, 0]


def _representante_entero(valor, p):
    """Representante con signo en ``(-p/2, p/2]`` de una clase de ``F_p``."""
    reducido = valor % p
    return reducido - p if reducido > p // 2 else reducido


def _fila_laplaciana(valores, cables, p):
    """Indice de la fila del laplaciano que reproduce ``valores``, si la hay."""
    for indice in range(NODOS_LAPLACIANO_K4_R1CS):
        if all(valores[cables["x%d" % columna]] % p
               == LAPLACIANO_K4[indice][columna] % p
               for columna in range(NODOS_LAPLACIANO_K4_R1CS)):
            return indice
    return None


def _detalle_laplaciano_k4(binario, cables, p):
    """Recupera la inyeccion y el calibre de la red, invariante a escala."""
    n_wires = binario["n_wires"]
    inyeccion = [None, None, None, None]
    calibre = False
    filas = []
    for restriccion in binario["restricciones"]:
        ancla = 0
        for cable, coeficiente in restriccion["B"]:
            if cable == cables["one"]:
                ancla = (ancla + coeficiente) % p
        if ancla == 0:
            raise FormatoR1CSInvalido(
                "cada fila laplaciana debe anclarse con el cable constante")
        inverso = pow(ancla, p - 2, p)
        valores = [0] * n_wires
        for cable, coeficiente in restriccion["A"]:
            valores[cable] = (valores[cable] + coeficiente * inverso) % p
        for cable, coeficiente in restriccion["B"]:
            if cable != cables["one"] and (coeficiente * inverso) % p:
                raise FormatoR1CSInvalido(
                    "la fila laplaciana no puede depender de B salvo en el "
                    "cable constante")
        for cable, coeficiente in restriccion["C"]:
            if coeficiente % p:
                raise FormatoR1CSInvalido(
                    "la fila laplaciana no puede tener termino C")
        indice = _fila_laplaciana(valores, cables, p)
        if indice is not None:
            if inyeccion[indice] is not None:
                raise FormatoR1CSInvalido(
                    "la fila del vertice %d aparece dos veces" % indice)
            inyeccion[indice] = (-valores[cables["one"]]) % p
            filas.append({"tipo": "conservacion", "vertice": indice})
        elif (valores[cables["x0"]] % p == 1
              and all(valores[cables["x%d" % columna]] == 0
                      for columna in (1, 2, 3))
              and valores[cables["one"]] % p == 0):
            calibre = True
            filas.append({"tipo": "calibre", "vertice": 0})
        else:
            raise FormatoR1CSInvalido(
                "fila ajena al laplaciano de K4 en el circuito auditado")
    if any(valor is None for valor in inyeccion):
        raise FormatoR1CSInvalido(
            "faltan filas de conservacion en el laplaciano de K4")
    entera = [_representante_entero(valor, p) for valor in inyeccion]
    return {
        "inyeccion": inyeccion,
        "inyeccion_entera": entera,
        "calibre": calibre,
        "filas": filas,
    }


def _residuos_laplaciano_k4(testigo, cables, inyeccion, p):
    potenciales = [testigo[cables["x%d" % columna]] % p
                   for columna in range(NODOS_LAPLACIANO_K4_R1CS)]
    residuos = [0] * NODOS_LAPLACIANO_K4_R1CS
    for fila in range(NODOS_LAPLACIANO_K4_R1CS):
        acumulado = 0
        for columna in range(NODOS_LAPLACIANO_K4_R1CS):
            acumulado += LAPLACIANO_K4[fila][columna] * potenciales[columna]
        residuos[fila] = (acumulado - inyeccion[fila]) % p
    return {
        "potenciales": potenciales,
        "residuos": residuos,
        "conservacion": all(valor == 0 for valor in residuos),
        "flujo_total": sum(inyeccion) % p,
    }


def construir_laplaciano_k4_r1cs_bn254(blindada=True):
    """H_ZK_72: serializa el laplaciano de K4 como R1CS sobre BN254."""
    binario = _laplaciano_k4_r1cs_binario(bool(blindada))
    testigo = _testigo_laplaciano_k4(bool(blindada), binario["p"])
    if not _verificar_satisfaccion(binario, testigo):
        raise AssertionError(
            "el testigo del laplaciano no satisface H_ZK_72")
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(NOMBRES_LAPLACIANO_K4_R1CS)]
    return {
        "blindada": bool(blindada),
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_LAPLACIANO_K4_R1CS),
        "testigo": testigo,
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            binario["p"], binario["field_size"], testigo).hex(),
    }


def auditar_laplaciano_k4_r1cs(r1cs_bytes, sym_bytes, wtns_bytes):
    """H_ZK_72: audita el laplaciano de K4 y la torsion invisible."""
    from .tutte import (_forma_normal_smith, _hay_preimagen_entera,
                        _laplaciano_reducido)

    binario = parsear_r1cs(r1cs_bytes)
    p = binario["p"]
    if p != PRIMO_MICRORED_BN254:
        raise FormatoR1CSInvalido("el primo no es el de BN254")
    wtns = parsear_wtns(wtns_bytes)
    validar_wtns_para_circuito(wtns, binario)
    testigo = list(wtns["witness"])

    if sym_bytes is None:
        raise FormatoR1CSInvalido(
            "la auditoria del laplaciano exige un .sym")
    texto = sym_bytes
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres != list(NOMBRES_LAPLACIANO_K4_R1CS):
        raise FormatoR1CSInvalido(
            "los cables del laplaciano no siguen el orden canonico")
    if binario["n_wires"] != len(NOMBRES_LAPLACIANO_K4_R1CS):
        raise FormatoR1CSInvalido(
            "el numero de cables no coincide con el mapa de senales")
    cables = {nombre: _cable_por_nombre(simbolos, nombre)
              for nombre in NOMBRES_LAPLACIANO_K4_R1CS}
    if any(cables[nombre] != indice
           for indice, nombre in enumerate(NOMBRES_LAPLACIANO_K4_R1CS)):
        raise FormatoR1CSInvalido(
            "los cables del laplaciano no siguen el orden canonico")
    if not _verificar_satisfaccion(binario, testigo):
        raise FormatoWtnsInvalido(
            "el testigo original no satisface el laplaciano de K4")

    detalle = _detalle_laplaciano_k4(binario, cables, p)
    residuos = _residuos_laplaciano_k4(
        testigo, cables, detalle["inyeccion"], p)
    calibre_valido = None
    if detalle["calibre"]:
        calibre_valido = residuos["potenciales"][0] % p == 0

    aristas = [(u, v) for u in range(NODOS_LAPLACIANO_K4_R1CS)
               for v in range(u + 1, NODOS_LAPLACIANO_K4_R1CS)]
    factores = _forma_normal_smith(
        _laplaciano_reducido(NODOS_LAPLACIANO_K4_R1CS, aristas))
    orden = 1
    for factor in factores:
        orden *= factor
    preimagen = _hay_preimagen_entera(
        [list(fila) for fila in LAPLACIANO_K4], detalle["inyeccion_entera"])

    perfil = perfil_jacobiano_fp(r1cs_bytes, wtns_bytes)
    rango = perfil["rango_jacobiano_fp"]
    dof = perfil["grados_libertad_locales"]

    certificado = bool(
        residuos["conservacion"]
        and detalle["calibre"]
        and calibre_valido
        and preimagen
        and dof == 0)
    falso_positivo = bool(residuos["conservacion"] and not preimagen)

    return {
        "metodo": "auditoria_laplaciano_k4_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(NOMBRES_LAPLACIANO_K4_R1CS),
        "cables": cables,
        "nodos": NODOS_LAPLACIANO_K4_R1CS,
        "laplaciano": [list(fila) for fila in LAPLACIANO_K4],
        "witness_original": testigo,
        "inyeccion": detalle["inyeccion"],
        "inyeccion_entera": detalle["inyeccion_entera"],
        "filas": detalle["filas"],
        "calibre": detalle["calibre"],
        "calibre_valido": calibre_valido,
        "potenciales": residuos["potenciales"],
        "residuos": residuos["residuos"],
        "conservacion": residuos["conservacion"],
        "flujo_total": residuos["flujo_total"],
        "factores_invariantes": factores,
        "orden_jacobiano": orden,
        "torsion": TORSION_LAPLACIANO_K4,
        "preimagen_entera": bool(preimagen),
        "falso_positivo_modular": falso_positivo,
        "rango_jacobiano_fp": rango,
        "grados_libertad_locales": dof,
        "n_modelos": MODELOS_LAPLACIANO_BLINDADO if certificado else None,
        "n_modelos_esperados": (MODELOS_LAPLACIANO_BLINDADO
                                if detalle["calibre"] else None),
        "continuo": bool(dof >= 1),
        "hay_forja": falso_positivo,
        "certificado_laplaciano": certificado,
        "clasificacion": ("laplaciano_k4_certificado" if certificado
                          else "vulnerable_falso_positivo_modular"),
        "rc": 0 if certificado else 2,
        "verificado": True,
    }
