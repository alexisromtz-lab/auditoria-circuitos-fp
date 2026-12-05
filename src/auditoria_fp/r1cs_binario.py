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
