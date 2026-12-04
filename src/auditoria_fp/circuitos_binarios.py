"""Gadgets binarios reales y auditoria end-to-end (H_ZK_10).

Se construyen dos circuitos ``Num2Bits`` sobre el primo real de BN254 y se
serializan en el formato binario de iden3. El vulnerable omite las
restricciones booleanas y admite una colision explicita de testigos para la
misma entrada publica. El blindado las incluye y se certifica por
enumeracion booleana acotada (``2^n`` asignaciones), no por muestreo.

Ademas de la colision/unicidad, cada caso se conecta al motor algebraico de
``H_ZK_8``: se construye el ideal de las restricciones privadas y se decide
si el invariante de seguridad ``b0^2 - b0`` esta forzado. En el vulnerable
el contraejemplo es la propia colision; en el blindado el cofactor se
verifica por multiplicacion directa.

Todo es ``int`` exacto: cero ``float``, cero red, cero reloj. La unica
enumeracion es ``2^n`` sobre variables que las restricciones demuestran
booleanas.
"""

import hashlib

from .aritmetica import es_primo
from .implicacion import certificado_membresia
from .nullstellensatz import (MAX_PASOS_GROEBNER, generadores_privados,
                              serializar_polinomio, serializar_sistema)
from .polinomios import normalizar
from .r1cs import dimension_tangente, es_valido, evaluar_restriccion, publico
from .r1cs_binario import (a_circuito_interno, parsear_r1cs, parsear_sym,
                           serializar_r1cs, serializar_sym, validar_binario)

PRIMO_BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
N_BITS = 3
NOMBRES_BINARIOS = {"num2bits3_vulnerable_bn254",
                    "num2bits3_blindado_bn254"}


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


def bits_de(entrada, n_bits):
    """Descomposicion binaria canonica de ``entrada`` en ``n_bits`` bits."""
    if not 0 <= entrada < (1 << n_bits):
        raise ValueError("la entrada no cabe en n_bits")
    return [(entrada >> i) & 1 for i in range(n_bits)]


def _testigo(entrada, bits):
    return [1, entrada] + list(bits)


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


def _auditoria_unicidad(circuito, n_bits):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    booleanas = list(range(n_pub, circuito["n_vars"]))
    indices = []
    for indice in booleanas:
        encontrado = [
            k for k, restriccion in enumerate(circuito["restricciones"])
            if _es_restriccion_booleana(restriccion, indice, p)]
        if not encontrado:
            raise AssertionError(
                "la variable %d no tiene restriccion booleana" % indice)
        indices.append(encontrado[0])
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


def construir_entrada_binaria(nombre, descripcion, blindado,
                              n_bits=N_BITS, p=PRIMO_BN254):
    """Construye la entrada de recibo para un gadget binario."""
    binario, simbolos = gadget_num2bits(blindado, n_bits, p)
    datos = serializar_r1cs(binario)
    reparseado = parsear_r1cs(datos)
    texto_sym = serializar_sym(simbolos)
    simbolos_reparseados = parsear_sym(texto_sym)
    bits = bits_de(0, n_bits)
    circuito = a_circuito_interno(reparseado, _testigo(0, bits))
    if not es_valido(circuito, circuito["witness"]):
        raise AssertionError("el testigo canonico no satisface el circuito")
    if blindado:
        auditoria = _auditoria_unicidad(circuito, n_bits)
        implicacion = _auditoria_implicacion(circuito, 0)
    else:
        auditoria = _auditoria_colision(circuito, p)
        privadas = auditoria["testigo_b"][circuito["n_pub"]:]
        implicacion = _auditoria_implicacion(
            circuito, 0, testigo=privadas)
    return {
        "nombre": nombre,
        "descripcion": descripcion,
        "formato": "iden3-r1cs-v1",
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
        "sym": texto_sym,
        "simbolos": simbolos_reparseados,
        "circuito": circuito,
        "auditoria": auditoria,
        "implicacion": implicacion,
    }


def casos_binarios():
    """Casos binarios canonicos de ``v0.5.0``."""
    return [
        {
            "nombre": "num2bits3_vulnerable_bn254",
            "descripcion": ("Num2Bits(3) sin restricciones booleanas sobre "
                            "BN254: in = 0 admite dos aperturas privadas"),
            "blindado": False,
        },
        {
            "nombre": "num2bits3_blindado_bn254",
            "descripcion": ("Num2Bits(3) con b_i(b_i-1) = 0 sobre BN254: "
                            "un unico testigo por entrada en [0, 7]"),
            "blindado": True,
        },
    ]


def construir_circuitos_binarios():
    entradas = []
    for caso in casos_binarios():
        entradas.append(construir_entrada_binaria(
            caso["nombre"], caso["descripcion"], caso["blindado"]))
    return entradas


def resumen_inspeccion(datos, texto_sym=None, witness=None):
    """Resumen legible de un ``.r1cs`` y, si hay testigo, de su tangente."""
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
    }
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
