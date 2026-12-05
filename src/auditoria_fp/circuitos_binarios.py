"""Gadgets binarios reales y auditoria end-to-end (H_ZK_10, H_ZK_11, H_ZK_12).

Se construyen dos familias de circuitos sobre el primo real de BN254:

* ``Num2Bits(3)``: descomposicion de una entrada publica en tres bits.
* ``LessThan(3)``: comparador ``out = (a < b)`` con bits de la diferencia
  ``a + 2^3 - b`` y un cable publico de salida.

Cada familia tiene una variante vulnerable (sin restricciones booleanas) y
una blindada. La variante vulnerable exhibe colisiones explicitas de testigo
para el mismo vector publico; la blindada se certifica por la dimension
exacta del algebra cociente ``F_p[x]/I`` (``dim = 1`` implica un unico punto
algebraico global). El comparador anade una colision modular de declaraciones
``(a=0,b=1)`` frente a ``(a=p-8,b=0)``: ambas producen ``out=1`` porque la
diferencia se reduce modulo ``p``.

Cada circuito se serializa tambien como ``.wtns`` v2 de iden3. Todo es
``int`` exacto: cero ``float``, cero red, cero reloj.
"""

import hashlib

from .aritmetica import es_primo
from .cociente import auditar_cociente
from .implicacion import certificado_membresia
from .nullstellensatz import (MAX_PASOS_GROEBNER, generadores_privados,
                              serializar_polinomio, serializar_sistema)
from .polinomios import normalizar
from .r1cs import dimension_tangente, es_valido, evaluar_restriccion, publico
from .r1cs_binario import (a_circuito_interno, parsear_r1cs, parsear_sym,
                           serializar_r1cs, serializar_sym, serializar_wtns,
                           parsear_wtns, validar_binario,
                           validar_wtns_para_circuito)

PRIMO_BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
N_BITS = 3
NOMBRES_BINARIOS = {
    "num2bits3_vulnerable_bn254",
    "num2bits3_blindado_bn254",
    "less_than3_vulnerable_bn254",
    "less_than3_blindado_bn254",
}


def _field_size(p):
    return (p.bit_length() + 7) // 8


def _combinacion(pares, p):
    return [(wire, coef % p) for wire, coef in pares if coef % p]


def gadget_num2bits(blindado, n_bits=N_BITS, p=PRIMO_BN254):
    """Modelo disperso ``Num2Bits`` (vulnerable o blindado) sobre ``F_p``."""
    if not isinstance(n_bits, int) or isinstance(n_bits, bool) or n_bits < 2:
        raise ValueError("n_bits debe ser un entero >= 2")
    if not es_primo(p):
        raise ValueError("p debe ser primo")
    field_size = _field_size(p)
    n_wires = n_bits + 2
    restricciones = []
    # in - sum(2^i * b_i) = 0, codificado como (A . w)(B . w) - C . w = 0.
    suma = [(1, 1)] + [(2 + i, -(1 << i)) for i in range(n_bits)]
    restricciones.append({"A": _combinacion(suma, p),
                          "B": [(0, 1)],
                          "C": []})
    if blindado:
        for i in range(n_bits):
            restricciones.append({
                "A": [(2 + i, 1)],
                "B": [(2 + i, 1), (0, -1)],
                "C": [],
            })
    simbolos = [{"id": 0, "wire": 0, "componente": 0, "nombre": "1"},
                {"id": 1, "wire": 1, "componente": 0, "nombre": "main.in"}]
    for i in range(n_bits):
        simbolos.append({"id": 2 + i, "wire": 2 + i, "componente": 0,
                         "nombre": "main.bits[%d]" % i})
    binario = {
        "p": p,
        "field_size": field_size,
        "n_wires": n_wires,
        "n_pub_out": 0,
        "n_pub_in": 1,
        "n_prv_in": n_bits,
        "n_labels": n_bits + 2,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_bits + 2)),
    }
    validar_binario(binario)
    return binario, simbolos


def gadget_less_than3(blindado, n_bits=N_BITS, p=PRIMO_BN254):
    """Modelo disperso ``LessThan(n_bits)`` con salida publica ``out``.

    Cables: ``0=1``, ``1=out`` (salida publica), ``2=a`` y ``3=b`` (entradas
    publicas), ``4..4+n_bits`` bits privados. La restriccion principal es
    ``a + 2^n_bits - b = sum 2^i bits_i`` y la salida se ata con
    ``out + bits_n_bits = 1``. La variante blindada anade ``bit_i^2=bit_i``.
    """
    if not isinstance(n_bits, int) or isinstance(n_bits, bool) or n_bits < 2:
        raise ValueError("n_bits debe ser un entero >= 2")
    if not es_primo(p):
        raise ValueError("p debe ser primo")
    field_size = _field_size(p)
    n_bits_cuenta = n_bits + 1
    primer_bit = 4
    n_wires = primer_bit + n_bits_cuenta
    restricciones = []
    diferencia = [(2, 1), (3, p - 1), (0, 1 << n_bits)]
    suma_bits = [(primer_bit + i, 1 << i) for i in range(n_bits_cuenta)]
    restricciones.append({"A": _combinacion(diferencia, p),
                          "B": [(0, 1)],
                          "C": _combinacion(suma_bits, p)})
    restricciones.append({
        "A": [(1, 1), (primer_bit + n_bits, 1)],
        "B": [(0, 1)],
        "C": [(0, 1)],
    })
    if blindado:
        for i in range(n_bits_cuenta):
            restricciones.append({
                "A": [(primer_bit + i, 1)],
                "B": [(primer_bit + i, 1), (0, p - 1)],
                "C": [],
            })
    simbolos = [
        {"id": 0, "wire": 0, "componente": 0, "nombre": "1"},
        {"id": 1, "wire": 1, "componente": 0, "nombre": "main.out"},
        {"id": 2, "wire": 2, "componente": 0, "nombre": "main.a"},
        {"id": 3, "wire": 3, "componente": 0, "nombre": "main.b"},
    ]
    for i in range(n_bits_cuenta):
        simbolos.append({"id": 4 + i, "wire": primer_bit + i,
                         "componente": 0, "nombre": "main.bits[%d]" % i})
    binario = {
        "p": p,
        "field_size": field_size,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 2,
        "n_prv_in": n_bits_cuenta,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario, simbolos


def bits_de(entrada, n_bits):
    """Descomposicion binaria canonica de ``entrada`` en ``n_bits`` bits."""
    if not 0 <= entrada < (1 << n_bits):
        raise ValueError("la entrada no cabe en n_bits")
    return [(entrada >> i) & 1 for i in range(n_bits)]


def _testigo(entrada, bits):
    return [1, entrada] + list(bits)


def _bits_diferencia(a, b, n_bits, p):
    """Bits de ``a + 2^n_bits - b`` si el valor reducido cabe entero."""
    valor = (a + (1 << n_bits) - b) % p
    if valor >= 1 << (n_bits + 1):
        raise ValueError("la diferencia no cabe en n_bits + 1 bits")
    return valor, bits_de(valor, n_bits + 1)


def _testigo_less_than(a, b, n_bits, p):
    valor, bits = _bits_diferencia(a, b, n_bits, p)
    salida = 1 - bits[n_bits]
    return [1, salida, a % p, b % p, ] + bits, valor, salida


def _colision(n_bits, p):
    """Dos testigos distintos para ``in = 0`` en el gadget vulnerable."""
    a = [0] * n_bits
    b = [0] * n_bits
    b[0] = (p - 2) % p
    b[1] = 1
    return _testigo(0, a), _testigo(0, b)


def _auditoria_colision(circuito, p):
    a, b = _colision(circuito["n_vars"] - circuito["n_pub"], p)
    if not es_valido(circuito, a) or not es_valido(circuito, b):
        raise AssertionError("la colision declarada no satisface el circuito")
    if publico(circuito, a) != publico(circuito, b):
        raise AssertionError("la colision no comparte el vector publico")
    if a[circuito["n_pub"]:] == b[circuito["n_pub"]:]:
        raise AssertionError("la colision no separa las privadas")
    return {
        "tipo": "colision_explicita",
        "entrada_publica": 0,
        "testigo_a": a,
        "testigo_b": b,
    }


def _es_restriccion_booleana(restriccion, indice, p):
    """Cierto si la restriccion es exactamente ``b^2 - b = 0``."""
    n = len(restriccion["A"])
    esperado_a = [0] * n
    esperado_a[indice] = 1
    esperado_b = [0] * n
    esperado_b[indice] = 1
    esperado_b[0] = p - 1
    return (restriccion["A"] == esperado_a
            and restriccion["B"] == esperado_b
            and all(x == 0 for x in restriccion["C"]))


def _indices_booleanos(circuito):
    p = circuito["p"]
    booleanas = list(range(circuito["n_pub"], circuito["n_vars"]))
    indices = []
    for indice in booleanas:
        encontrado = [
            k for k, restriccion in enumerate(circuito["restricciones"])
            if _es_restriccion_booleana(restriccion, indice, p)]
        if not encontrado:
            raise AssertionError(
                "la variable %d no tiene restriccion booleana" % indice)
        indices.append(encontrado[0])
    return booleanas, indices


def _auditoria_unicidad(circuito, n_bits):
    p = circuito["p"]
    booleanas, indices = _indices_booleanos(circuito)
    soluciones = []
    testigo_canonico = None
    for entrada in range(1 << n_bits):
        encontrados = []
        for mascara in range(1 << n_bits):
            bits = [(mascara >> i) & 1 for i in range(n_bits)]
            w = _testigo(entrada, bits)
            if all(evaluar_restriccion(r, w, p) == 0
                   for r in circuito["restricciones"]):
                encontrados.append(w)
        if len(encontrados) != 1:
            raise AssertionError(
                "la entrada %d tiene %d testigos booleanos"
                % (entrada, len(encontrados)))
        soluciones.append(len(encontrados))
        if entrada == 0:
            testigo_canonico = encontrados[0]
    return {
        "tipo": "unico_booleano_enumerado",
        "variables_booleanas": booleanas,
        "restricciones_booleanas": indices,
        "entrada_min": 0,
        "entrada_max": (1 << n_bits) - 1,
        "soluciones_por_entrada": soluciones,
        "testigo_canonico": testigo_canonico,
    }


def _objetivo_booleano(k, p):
    monomio_cuadrado = (2,) + (0,) * (k - 1)
    monomio_lineal = (1,) + (0,) * (k - 1)
    return normalizar({monomio_cuadrado: 1,
                       monomio_lineal: (p - 1) % p}, p)


def _auditoria_implicacion(circuito, entrada, testigo=None):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    orden = list(range(n_pub, circuito["n_vars"]))
    k = len(orden)
    generadores = generadores_privados(circuito, orden)
    objetivo = _objetivo_booleano(k, p)
    resultado = certificado_membresia(
        generadores, objetivo, p, MAX_PASOS_GROEBNER, testigo=testigo)
    return {
        "orden": orden,
        "entrada_publica": entrada,
        "publico_fijo": list(circuito["witness"][:n_pub]),
        "generadores": serializar_sistema(generadores),
        "objetivo": serializar_polinomio(objetivo),
        "max_pasos": MAX_PASOS_GROEBNER,
        "resultado": resultado,
    }


def _publicos_num2bits(p):
    return [[1, entrada] for entrada in range(1 << N_BITS)] + [
        [1, 1 << N_BITS], [1, p - 1]]


def _publicos_less_than(p):
    return [[1, 1, 0, 1], [1, 1, p - 8, 0], [1, 0, 8, 0]]


def _colision_modular_less_than(n_bits, p):
    """Dos declaraciones con ``out=1``: una correcta y otra desbordada."""
    testigo_a, valor_a, salida_a = _testigo_less_than(0, 1, n_bits, p)
    testigo_b, valor_b, salida_b = _testigo_less_than(p - 8, 0, n_bits, p)
    return {
        "tipo": "colision_modular_declaraciones",
        "n_bits": n_bits,
        "declaracion_a": {
            "publico": [1, salida_a, 0, 1],
            "testigo": testigo_a,
            "diferencia_reducida": valor_a,
            "a_menor_que_b": True,
        },
        "declaracion_b": {
            "publico": [1, salida_b, p - 8, 0],
            "testigo": testigo_b,
            "diferencia_reducida": valor_b,
            "a_menor_que_b": False,
        },
        "salida_compartida": 1,
    }


def _entrada_desde_binario(nombre, descripcion, binario, simbolos,
                           circuito, auditoria, implicacion, cociente,
                           colision_modular=None):
    p = binario["p"]
    datos = serializar_r1cs(binario)
    reparseado = parsear_r1cs(datos)
    if reparseado["sha256"] != hashlib.sha256(datos).hexdigest():
        raise AssertionError("el .r1cs no reparsea de forma estable")
    texto_sym = serializar_sym(simbolos)
    simbolos_reparseados = parsear_sym(texto_sym)
    wtns = serializar_wtns(p, binario["field_size"],
                           circuito["witness"])
    wtns_leido = parsear_wtns(wtns)
    validar_wtns_para_circuito(wtns_leido, reparseado)
    if wtns_leido["witness"] != circuito["witness"]:
        raise AssertionError("el .wtns no conserva el testigo")
    if not es_valido(circuito, circuito["witness"]):
        raise AssertionError("el testigo canonico no satisface el circuito")
    entrada = {
        "nombre": nombre,
        "descripcion": descripcion,
        "formato": "iden3-r1cs-v1",
        "formato_wtns": "iden3-wtns-v2",
        "p": p,
        "field_size": binario["field_size"],
        "n_wires": binario["n_wires"],
        "n_pub_out": binario["n_pub_out"],
        "n_pub_in": binario["n_pub_in"],
        "n_prv_in": binario["n_prv_in"],
        "n_labels": binario["n_labels"],
        "n_constraints": binario["n_constraints"],
        "r1cs_hex": datos.hex(),
        "r1cs_sha256": hashlib.sha256(datos).hexdigest(),
        "wtns_hex": wtns.hex(),
        "wtns_sha256": hashlib.sha256(wtns).hexdigest(),
        "sym": texto_sym,
        "simbolos": simbolos_reparseados,
        "circuito": circuito,
        "auditoria": auditoria,
        "colision_modular": colision_modular,
        "cociente": cociente,
        "implicacion": implicacion,
    }
    return entrada


def construir_entrada_binaria(nombre, descripcion, blindado,
                              n_bits=N_BITS, p=PRIMO_BN254,
                              familia="num2bits"):
    """Construye la entrada de recibo para un gadget binario."""
    if familia == "num2bits":
        binario, simbolos = gadget_num2bits(blindado, n_bits, p)
        bits = bits_de(0, n_bits)
        circuito = a_circuito_interno(parsear_r1cs(serializar_r1cs(binario)),
                                      _testigo(0, bits))
        if blindado:
            auditoria = _auditoria_unicidad(circuito, n_bits)
            implicacion = _auditoria_implicacion(circuito, 0)
        else:
            auditoria = _auditoria_colision(circuito, p)
            privadas = auditoria["testigo_b"][circuito["n_pub"]:]
            implicacion = _auditoria_implicacion(
                circuito, 0, testigo=privadas)
        cociente = auditar_cociente(
            circuito, _publicos_num2bits(p))
        return _entrada_desde_binario(
            nombre, descripcion, binario, simbolos, circuito,
            auditoria, implicacion, cociente)
    if familia == "less_than":
        binario, simbolos = gadget_less_than3(blindado, n_bits, p)
        testigo, _valor, _salida = _testigo_less_than(0, 1, n_bits, p)
        circuito = a_circuito_interno(
            parsear_r1cs(serializar_r1cs(binario)), testigo)
        colision_modular = _colision_modular_less_than(n_bits, p)
        if blindado:
            auditoria = {
                "tipo": "unico_cociente",
                "publico": [1, 1, 0, 1],
                "testigo": list(testigo),
                "solucion_unica": list(circuito["witness"][circuito["n_pub"]:]),
            }
            implicacion = _auditoria_implicacion(circuito, 1)
        else:
            bits_colision = [p - 1, 4] + [0] * (n_bits - 1)
            testigo_b = [1, 1, 0, 1] + bits_colision
            if not es_valido(circuito, testigo_b):
                raise AssertionError(
                    "la colision no booleana no satisface el circuito")
            auditoria = {
                "tipo": "colision_explicita",
                "entrada_publica": 1,
                "testigo_a": list(testigo),
                "testigo_b": testigo_b,
            }
            implicacion = _auditoria_implicacion(
                circuito, 1, testigo=testigo_b[circuito["n_pub"]:])
        cociente = auditar_cociente(circuito, _publicos_less_than(p))
        return _entrada_desde_binario(
            nombre, descripcion, binario, simbolos, circuito,
            auditoria, implicacion, cociente, colision_modular)
    raise ValueError("familia binaria desconocida: %r" % (familia,))


def casos_binarios():
    """Casos binarios canonicos de ``v0.6.0``."""
    return [
        {
            "nombre": "num2bits3_vulnerable_bn254",
            "descripcion": ("Num2Bits(3) sin restricciones booleanas sobre "
                            "BN254: in = 0 admite dos aperturas privadas"),
            "blindado": False,
            "familia": "num2bits",
        },
        {
            "nombre": "num2bits3_blindado_bn254",
            "descripcion": ("Num2Bits(3) con b_i(b_i-1) = 0 sobre BN254: "
                            "dim F_p[b]/I = 1 para in en [0, 7]"),
            "blindado": True,
            "familia": "num2bits",
        },
        {
            "nombre": "less_than3_vulnerable_bn254",
            "descripcion": ("LessThan(3) sin restricciones booleanas sobre "
                            "BN254: colision no booleana y desbordamiento "
                            "modular con out = 1"),
            "blindado": False,
            "familia": "less_than",
        },
        {
            "nombre": "less_than3_blindado_bn254",
            "descripcion": ("LessThan(3) con bits booleanos sobre BN254: "
                            "un unico testigo por publico, pero la "
                            "diferencia a + 8 - b sigue desbordando mod p"),
            "blindado": True,
            "familia": "less_than",
        },
    ]


def construir_circuitos_binarios():
    entradas = []
    for caso in casos_binarios():
        entradas.append(construir_entrada_binaria(
            caso["nombre"], caso["descripcion"], caso["blindado"],
            familia=caso["familia"]))
    return entradas


def resumen_inspeccion(datos, texto_sym=None, witness=None, wtns_datos=None):
    """Resumen legible de un ``.r1cs`` y, si hay, de ``.sym``/``.wtns``."""
    binario = parsear_r1cs(datos)
    simbolos = parsear_sym(texto_sym) if texto_sym is not None else None
    resumen = {
        "formato": "iden3-r1cs-v1",
        "version": binario["version"],
        "p": binario["p"],
        "field_size": binario["field_size"],
        "n_wires": binario["n_wires"],
        "n_pub_out": binario["n_pub_out"],
        "n_pub_in": binario["n_pub_in"],
        "n_prv_in": binario["n_prv_in"],
        "n_labels": binario["n_labels"],
        "n_constraints": binario["n_constraints"],
        "n_intermedios": (binario["n_wires"] - 1 - binario["n_pub_out"]
                          - binario["n_pub_in"] - binario["n_prv_in"]),
        "r1cs_sha256": binario["sha256"],
        "simbolos": simbolos,
        "witness": None,
        "rango_jacobiano": None,
        "dimension_tangente": None,
        "wtns": None,
    }
    if wtns_datos is not None:
        wtns = parsear_wtns(wtns_datos)
        validar_wtns_para_circuito(wtns, binario)
        if witness is not None and wtns["witness"] != witness:
            raise ValueError("el testigo del .wtns no coincide con --witness")
        resumen["wtns"] = {
            "formato": wtns["formato"],
            "n_witness": wtns["n_witness"],
            "sha256": wtns["sha256"],
            "valores": wtns["witness"],
        }
        if witness is None:
            witness = wtns["witness"]
    if witness is not None:
        circuito = a_circuito_interno(binario, witness)
        valido = es_valido(circuito, circuito["witness"])
        rango, dimension = dimension_tangente(circuito, circuito["witness"])
        resumen["witness"] = {"valido": valido,
                              "n_vars": circuito["n_vars"],
                              "n_pub": circuito["n_pub"]}
        resumen["rango_jacobiano"] = rango
        resumen["dimension_tangente"] = dimension
    return resumen


def leer_witness(texto):
    """Lee un testigo de una cadena ``a,b,c`` o de un archivo de enteros."""
    if texto is None:
        return None
    valores = []
    for trozo in texto.replace("\n", ",").replace(" ", ",").split(","):
        trozo = trozo.strip()
        if not trozo:
            continue
        try:
            valor = int(trozo, 10)
        except ValueError:
            raise ValueError("testigo con un valor no decimal")
        if valor < 0:
            raise ValueError("testigo con un valor negativo")
        valores.append(valor)
    if not valores:
        raise ValueError("testigo vacio")
    return valores
