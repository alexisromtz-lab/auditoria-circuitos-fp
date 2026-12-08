"""Gadgets binarios reales y auditoria end-to-end (H_ZK_10 a H_ZK_14).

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
from .casos import (P_BN254, cadenas_r1cs_bn254, cono_tangente_bn254,
                    dag_r1cs_bn254, discriminante_bn254,
                    equivalencias_bn254, fibras_noether_bn254, hilbert_bn254,
                    jacobiana_bn254,
                    ideales_jacobson_bn254, ideales_stickelberger_bn254,
                    koszul_bn254, pares_compuestos_bn254,
                    poda_binaria_bn254, primarias_bn254, radical_bn254,
                    resoluciones_bn254, saturaciones_bn254, sizigias_bn254,
                    testigos_compuestos_bn254)
from .cociente import auditar_cociente
from .eliminacion import (certificado_unicidad_por_pares, ideal_eliminacion)
from .implicacion import certificado_membresia
from .nullstellensatz import (MAX_PASOS_GROEBNER, generadores_privados,
                              serializar_polinomio, serializar_sistema)
from .polinomios import (constante, escala, multiplicar, normalizar, restar,
                         sumar, variable)
from .r1cs import dimension_tangente, es_valido, evaluar_restriccion, publico
from .r1cs_binario import (a_circuito_interno, parsear_r1cs, parsear_sym,
                           podar_r1cs_binario, serializar_r1cs,
                           serializar_sym, serializar_wtns,
                           parsear_wtns, validar_binario,
                           validar_wtns_para_circuito)

PRIMO_BN254 = P_BN254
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


def gadget_less_than3_compuesto(blindado, n_bits=N_BITS, p=PRIMO_BN254):
    """Composicion de dos ``Num2Bits`` blindados con ``LessThan``.

    Cables: ``0=1``, ``1=out`` (salida publica), ``2=a`` y ``3=b`` (entradas
    publicas), ``4..4+n_bits-1`` bits de ``a``, ``4+n_bits..4+2*n_bits-1``
    bits de ``b`` y ``4+2*n_bits..4+3*n_bits`` bits de la diferencia
    ``a + 2^n_bits - b``. Las entradas ``a`` y ``b`` siempre van blindadas
    (bits booleanos); ``blindado`` decide si los bits de la diferencia
    tambien lo estan. En la variante vulnerable esos bits siguen libres en
    ``F_p`` y por eso ``out`` no queda determinado por ``(a, b)``.
    """
    if not isinstance(n_bits, int) or isinstance(n_bits, bool) or n_bits < 2:
        raise ValueError("n_bits debe ser un entero >= 2")
    if not es_primo(p):
        raise ValueError("p debe ser primo")
    field_size = _field_size(p)
    inicio_a = 4
    inicio_b = inicio_a + n_bits
    inicio_d = inicio_b + n_bits
    n_wires = inicio_d + n_bits + 1
    restricciones = []
    # a = sum 2^i a_i.
    restricciones.append({
        "A": [(2, 1)],
        "B": [(0, 1)],
        "C": [(inicio_a + i, 1 << i) for i in range(n_bits)],
    })
    for i in range(n_bits):
        wire = inicio_a + i
        restricciones.append({"A": [(wire, 1)],
                              "B": [(wire, 1), (0, p - 1)],
                              "C": []})
    # b = sum 2^i b_i.
    restricciones.append({
        "A": [(3, 1)],
        "B": [(0, 1)],
        "C": [(inicio_b + i, 1 << i) for i in range(n_bits)],
    })
    for i in range(n_bits):
        wire = inicio_b + i
        restricciones.append({"A": [(wire, 1)],
                              "B": [(wire, 1), (0, p - 1)],
                              "C": []})
    # a + 2^n_bits - b = sum 2^i d_i.
    restricciones.append({
        "A": _combinacion([(2, 1), (3, p - 1), (0, 1 << n_bits)], p),
        "B": [(0, 1)],
        "C": [(inicio_d + i, 1 << i) for i in range(n_bits + 1)],
    })
    # out + d_n_bits = 1.
    restricciones.append({
        "A": [(1, 1), (inicio_d + n_bits, 1)],
        "B": [(0, 1)],
        "C": [(0, 1)],
    })
    if blindado:
        for i in range(n_bits + 1):
            wire = inicio_d + i
            restricciones.append({"A": [(wire, 1)],
                                  "B": [(wire, 1), (0, p - 1)],
                                  "C": []})
    simbolos = [
        {"id": 0, "wire": 0, "componente": 0, "nombre": "1"},
        {"id": 1, "wire": 1, "componente": 0, "nombre": "main.out"},
        {"id": 2, "wire": 2, "componente": 0, "nombre": "main.a"},
        {"id": 3, "wire": 3, "componente": 0, "nombre": "main.b"},
    ]
    for i in range(n_bits):
        simbolos.append({"id": inicio_a + i, "wire": inicio_a + i,
                         "componente": 0, "nombre": "main.a_bits[%d]" % i})
    for i in range(n_bits):
        simbolos.append({"id": inicio_b + i, "wire": inicio_b + i,
                         "componente": 0, "nombre": "main.b_bits[%d]" % i})
    for i in range(n_bits + 1):
        simbolos.append({"id": inicio_d + i, "wire": inicio_d + i,
                         "componente": 0, "nombre": "main.d_bits[%d]" % i})
    binario = {
        "p": p,
        "field_size": field_size,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 2,
        "n_prv_in": 3 * n_bits + 1,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    return binario, simbolos


def _testigo_compuesto(a, b, n_bits, p, salida=None, bits_d=None):
    """Testigo canonico de la composicion.

    Con ``salida``/``bits_d`` explicitos se puede construir una apertura
    alternativa de la diferencia (la que rompe el comparador vulnerable).
    """
    valor, bits_canonicos = _bits_diferencia(a, b, n_bits, p)
    if bits_d is None:
        bits_d = bits_canonicos
    if len(bits_d) != n_bits + 1:
        raise ValueError("bits de la diferencia con longitud incorrecta")
    if salida is None:
        salida = 1 - bits_d[n_bits]
    return ([1, salida % p, a % p, b % p]
            + bits_de(a, n_bits) + bits_de(b, n_bits) + list(bits_d))


def _generadores_totales(circuito):
    """Ideal R1CS en ``k = n_vars - 1`` variables (el cable 0 es la constante)."""
    p = circuito["p"]
    n = circuito["n_vars"]
    k = n - 1

    def lineal(coeficientes):
        f = constante(coeficientes[0] % p, k, p)
        for i in range(1, n):
            coef = coeficientes[i] % p
            if coef:
                f = sumar(f, escala(variable(i - 1, k), coef, p), p)
        return f

    generadores = []
    for restriccion in circuito["restricciones"]:
        a = lineal(restriccion["A"])
        b = lineal(restriccion["B"])
        c = lineal(restriccion["C"])
        f = normalizar(restar(multiplicar(a, b, p), c, p), p)
        if f:
            generadores.append(f)
    return generadores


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


# ---------------------------------------------------------------------------
# H_ZK_13: Stickelberger, polinomio minimo y dimension de Krull.
# ---------------------------------------------------------------------------

def _ideal_denso(k, terminos, p):
    """Convierte ``[exponentes, coeficiente]`` en un polinomio lex."""
    f = {}
    for exponentes, coeficiente in terminos:
        if len(exponentes) != k:
            raise ValueError("exponentes de longitud incompatible")
        clave = tuple(exponentes)
        f[clave] = (f.get(clave, 0) + coeficiente) % p
    return {m: c for m, c in f.items() if c}


def construir_stickelberger():
    """Casos canonicos de H_ZK_13 sobre BN254."""
    from .stickelberger import auditar_stickelberger

    entradas = []
    for caso in ideales_stickelberger_bn254():
        k = caso["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in caso["generadores"]]
        resultado = auditar_stickelberger(
            generadores, k, p, caso["salida"],
            testigos=caso["testigos"])
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "resultado": resultado,
        })
    return entradas


# ---------------------------------------------------------------------------
# H_ZK_14: eliminacion de ideales y reparacion composicional.
# ---------------------------------------------------------------------------

def _producto_lineal(variable_indice, cantidad, k, p):
    """``prod_{i=0}^{cantidad-1} (x_variable_indice - i)`` en lex."""
    f = {(0,) * k: 1}
    monomio = tuple(1 if j == variable_indice else 0 for j in range(k))
    for i in range(cantidad):
        factor = {monomio: 1, (0,) * k: (p - i) % p}
        factor = {m: c for m, c in factor.items() if c}
        f = multiplicar(f, factor, p)
    return normalizar(f, p)


def _evaluar_polinomio(f, punto, p):
    total = 0
    for monomio, coeficiente in f.items():
        termino = coeficiente % p
        for valor, exponente in zip(punto, monomio):
            if exponente:
                termino = (termino * pow(valor, exponente, p)) % p
        total = (total + termino) % p
    return total


def _sistema_compuesto(blindado):
    """Circuito compuesto y su ideal total en ``k = n_vars - 1`` variables.

    Cables: ``0=1``, ``1=out``, ``2=a``, ``3=b``, bits de ``a``, bits de
    ``b`` y bits de la diferencia. En el ideal total la variable ``i`` es el
    cable ``i + 1``, de modo que la frontera es ``(out, a, b) = (0, 1, 2)``
    y las variables internas son ``3..12``.
    """
    binario, _simbolos = gadget_less_than3_compuesto(blindado)
    testigo = _testigo_compuesto(0, 1, N_BITS, PRIMO_BN254)
    circuito = a_circuito_interno(
        parsear_r1cs(serializar_r1cs(binario)), testigo)
    return circuito, _generadores_totales(circuito)


def _entrada_eliminacion(nombre, descripcion, blindado):
    p = PRIMO_BN254
    k = 13
    internas = list(range(3, 13))
    frontera = [0, 1, 2]
    circuito, generadores = _sistema_compuesto(blindado)
    if not es_primo(p):
        raise AssertionError("p debe ser primo")

    if not blindado:
        eliminacion = ideal_eliminacion(
            generadores, k, internas, frontera, p, max_pasos=200000)
        anulador_a = _producto_lineal(1, 1 << N_BITS, k, p)
        anulador_b = _producto_lineal(2, 1 << N_BITS, k, p)
        extraidos = [
            {tuple(m): c for m, c in poly}
            for poly in eliminacion["eliminacion"]]
        if sorted(map(lambda f: tuple(sorted(f.items())), extraidos)) != sorted(
                map(lambda f: tuple(sorted(f.items())),
                    [anulador_a, anulador_b])):
            raise AssertionError(
                "la eliminacion no coincide con los anuladores de rango")
        publico_invalido = (p - (1 << N_BITS)) % p
        valor_a = _evaluar_polinomio(anulador_a, [0, publico_invalido, 0]
                                     + [0] * 10, p)
        valor_b = _evaluar_polinomio(anulador_b, [0, 0, publico_invalido]
                                     + [0] * 10, p)
        if valor_a == 0 or valor_b == 0:
            raise AssertionError("el publico desbordado no se refuta")
        amb = testigos_compuestos_bn254()
        testigos = []
        for clave in ("canonico", "ambiguo"):
            datos = amb[clave]
            testigos.append(_testigo_compuesto(
                amb["a"], amb["b"], N_BITS, p,
                salida=datos["salida"], bits_d=datos["bits_d"]))
        for testigo in testigos:
            if not es_valido(circuito, testigo):
                raise AssertionError(
                    "el testigo de ambiguedad no satisface el circuito")
        if testigos[0][1] == testigos[1][1]:
            raise AssertionError("los testigos no separan la salida")
        pares = certificado_unicidad_por_pares(
            generadores, k,
            [{1: a, 2: b} for a, b in pares_compuestos_bn254()],
            p, max_pasos=200000)
        resumen = {
            "pares": len(pares),
            "dimension_uno": sum(1 for x in pares if x["unico"]),
            "dimension_positiva": sum(
                1 for x in pares if x["dimension_positiva"]),
            "dimension_cero": sum(
                1 for x in pares if x["dimension"] == 0),
        }
        entrada = {
            "nombre": nombre,
            "descripcion": descripcion,
            "p": p,
            "k": k,
            "internas": internas,
            "frontera": frontera,
            "generadores": serializar_sistema(generadores),
            "eliminacion": eliminacion,
            "anuladores_rango": {
                "a": serializar_polinomio(anulador_a),
                "b": serializar_polinomio(anulador_b),
                "publicos_validos": [0, (1 << N_BITS) - 1],
            },
            "desbordamiento": {
                "variable": 1,
                "publico_invalido": publico_invalido,
                "evaluacion_a": valor_a,
                "evaluacion_b": valor_b,
                "refutado": True,
            },
            "ambiguedad_salida": {
                "publico_fijo": [amb["a"], amb["b"]],
                "testigos": testigos,
                "salidas": [testigos[0][1], testigos[1][1]],
                "salida_ambigua": True,
            },
            "por_pares": pares,
            "resumen_pares": resumen,
            "unico_algebraico_global": False,
        }
        return entrada

    # Composicion blindada: la eliminacion simbolica de 10 variables con
    # booleanos no termina en tiempo razonable, pero 64 certificados
    # exactos por par prueban ``dim = 1`` en cada punto de la frontera.
    pares = certificado_unicidad_por_pares(
        generadores, k,
        [{1: a, 2: b} for a, b in pares_compuestos_bn254()],
        p, max_pasos=200000)
    tabla = []
    tabla_correcta = True
    for (a, b), registro in zip(pares_compuestos_bn254(), pares):
        if registro["solucion"] is None:
            tabla_correcta = False
            tabla.append([a, b, None])
            continue
        salida = registro["solucion"][0]
        tabla.append([a, b, salida])
        if salida != (1 if a < b else 0):
            tabla_correcta = False
    unico = all(x["unico"] for x in pares)
    if not (unico and tabla_correcta):
        raise AssertionError("la composicion blindada no es unica")
    testigo = circuito["witness"]
    if not es_valido(circuito, testigo):
        raise AssertionError("el testigo canonico no satisface el circuito")
    return {
        "nombre": nombre,
        "descripcion": descripcion,
        "p": p,
        "k": k,
        "internas": internas,
        "frontera": frontera,
        "generadores": serializar_sistema(generadores),
        "metodo_frontera": "certificado_exacto_por_pares",
        "por_pares": pares,
        "resumen_pares": {
            "pares": len(pares),
            "dimension_uno": sum(1 for x in pares if x["unico"]),
            "dimension_positiva": sum(
                1 for x in pares if x["dimension_positiva"]),
            "dimension_cero": sum(
                1 for x in pares if x["dimension"] == 0),
        },
        "tabla_salida": tabla,
        "tabla_correcta": tabla_correcta,
        "testigo_canonico": list(testigo),
        "unico_algebraico_global": True,
    }


def construir_eliminacion():
    """Casos canonicos de H_ZK_14 sobre BN254."""
    return [
        _entrada_eliminacion(
            "less_than3_compuesto_bn254",
            ("LessThan(3) vulnerable con entradas a y b blindadas por dos "
             "Num2Bits(3): la eliminacion de los bits da los anuladores "
             "prod(a-i) y prod(b-j), refuta el publico a = p-8, pero la "
             "salida sigue siendo ambigua"),
            False),
        _entrada_eliminacion(
            "less_than3_compuesto_blindado_bn254",
            ("LessThan(3) blindado con entradas a y b blindadas: 64 "
             "certificados exactos prueban dim = 1 por par y out = 1 si y "
             "solo si a < b"),
            True),
    ]


NOMBRES_STICKELBERGER = {caso["nombre"]
                         for caso in ideales_stickelberger_bn254()}
NOMBRES_ELIMINACION = {
    "less_than3_compuesto_bn254",
    "less_than3_compuesto_blindado_bn254",
}


# ---------------------------------------------------------------------------
# H_ZK_15: radical de Jacobson e idempotentes sobre BN254.
# ---------------------------------------------------------------------------

def construir_jacobson():
    """Casos canonicos de H_ZK_15 sobre BN254."""
    from .jacobson import auditar_jacobson

    entradas = []
    for caso in ideales_jacobson_bn254():
        k = caso["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in caso["generadores"]]
        resultado = auditar_jacobson(generadores, k, p, caso["salida"])
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "resultado": resultado,
        })
    return entradas


# ---------------------------------------------------------------------------
# H_ZK_16: equivalencia bilateral de ideales de frontera.
# ---------------------------------------------------------------------------

def _sistema_equivalencia(bloque, p):
    k = bloque["k"]
    generadores = [_ideal_denso(k, terminos, p)
                   for terminos in bloque["generadores"]]
    return {
        "nombre": bloque["nombre"],
        "k": k,
        "internas": list(bloque["internas"]),
        "frontera": list(bloque["frontera"]),
        "generadores": generadores,
    }


def construir_equivalencia():
    """Casos canonicos de H_ZK_16 sobre BN254."""
    from .equivalencia import equivalencia_frontera

    entradas = []
    for caso in equivalencias_bn254():
        p = P_BN254
        sistema_1 = _sistema_equivalencia(caso["sistema_1"], p)
        sistema_2 = _sistema_equivalencia(caso["sistema_2"], p)
        resultado = equivalencia_frontera(
            sistema_1["generadores"], sistema_2["generadores"],
            sistema_1["internas"], sistema_2["internas"],
            caso["vars_ext"], p,
            especializaciones=caso["especializaciones"],
            nombres={"sistema_1": sistema_1["nombre"],
                     "sistema_2": sistema_2["nombre"]})
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "salida": caso["salida"],
            "resultado": resultado,
        })
    return entradas


NOMBRES_JACOBSON = {caso["nombre"] for caso in ideales_jacobson_bn254()}
NOMBRES_EQUIVALENCIA = {caso["nombre"] for caso in equivalencias_bn254()}
NOMBRES_EQUIVALENCIA_SISTEMAS = {
    caso[campo]["nombre"]
    for caso in equivalencias_bn254()
    for campo in ("sistema_1", "sistema_2")}


# ---------------------------------------------------------------------------
# H_ZK_17: saturacion exacta con cofactores sobre BN254.
# ---------------------------------------------------------------------------

def construir_saturacion():
    """Casos canonicos de H_ZK_17 sobre BN254."""
    from .saturacion import auditar_saturacion

    entradas = []
    for caso in saturaciones_bn254():
        k = caso["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in caso["generadores"]]
        resultado = auditar_saturacion(
            generadores, k, caso["internas"], caso["frontera"],
            caso["variable_saturante"], caso["salida"], p)
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "salida": caso["salida"],
            "resultado": resultado,
        })
    return entradas


# ---------------------------------------------------------------------------
# H_ZK_18: funcion y polinomio de Hilbert afines sobre BN254.
# ---------------------------------------------------------------------------

def construir_hilbert():
    """Casos canonicos de H_ZK_18 sobre BN254."""
    from .hilbert import auditar_hilbert

    entradas = []
    for caso in hilbert_bn254():
        k = caso["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in caso["generadores"]]
        resultado = auditar_hilbert(generadores, k, p)
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "salida": caso.get("salida"),
            "resultado": resultado,
        })
    return entradas


NOMBRES_SATURACION = {caso["nombre"] for caso in saturaciones_bn254()}
NOMBRES_HILBERT = {caso["nombre"] for caso in hilbert_bn254()}


# ---------------------------------------------------------------------------
# H_ZK_19: interseccion, descomposicion y radical exactos sobre BN254.
# ---------------------------------------------------------------------------

def construir_radical():
    """Casos canonicos de H_ZK_19 sobre BN254."""
    from .radical import (auditar_radical, descomponer_ideal,
                          interseccion_ideales)

    entradas = []
    for caso in radical_bn254():
        k = caso["k"]
        p = P_BN254
        tipo = caso["tipo"]
        if tipo == "interseccion":
            gen_I = [_ideal_denso(k, terminos, p)
                     for terminos in caso["generadores_I"]]
            gen_J = [_ideal_denso(k, terminos, p)
                     for terminos in caso["generadores_J"]]
            resultado = interseccion_ideales(gen_I, gen_J, k, p)
        elif tipo == "descomposicion":
            generadores = [_ideal_denso(k, terminos, p)
                           for terminos in caso["generadores"]]
            saturante = _ideal_denso(k, caso["saturante"], p)
            resultado = descomponer_ideal(
                generadores, saturante, k, p)
        else:
            generadores = [_ideal_denso(k, terminos, p)
                           for terminos in caso["generadores"]]
            objetivo = None
            if caso.get("objetivo") is not None:
                objetivo = _ideal_denso(k, caso["objetivo"], p)
            resultado = auditar_radical(generadores, k, p, objetivo)
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "tipo": tipo,
            "p": p,
            "resultado": resultado,
        })
    return entradas


# ---------------------------------------------------------------------------
# H_ZK_20: sizigias y poda certificada de restricciones sobre BN254.
# ---------------------------------------------------------------------------

def construir_sizigias():
    """Casos canonicos de H_ZK_20 sobre BN254."""
    from .sizigias import auditar_sizigias

    entradas = []
    for caso in sizigias_bn254():
        k = caso["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in caso["generadores"]]
        resultado = auditar_sizigias(generadores, k, p)
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "resultado": resultado,
        })
    return entradas


NOMBRES_RADICAL = {caso["nombre"] for caso in radical_bn254()}
NOMBRES_SIZIGIAS = {caso["nombre"] for caso in sizigias_bn254()}


# ---------------------------------------------------------------------------
# H_ZK_21: descomposicion primaria y resolucion truncada sobre BN254.
# ---------------------------------------------------------------------------

def construir_primaria():
    """Casos canonicos de H_ZK_21: componentes primarias y aditividad."""
    from .primaria import auditar_primaria

    entradas = []
    for caso in primarias_bn254():
        k = caso["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in caso["generadores"]]
        resultado = auditar_primaria(generadores, k, p, caso["salida"])
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "salida": caso["salida"],
            "multiplicidad_esperada": caso["multiplicidad_esperada"],
            "componentes_esperadas": caso["componentes_esperadas"],
            "suma_componentes_esperada": caso["suma_componentes_esperada"],
            "resultado": resultado,
        })
    return entradas


def construir_resolucion():
    """Casos canonicos de H_ZK_21: segundas sizigias y su reduccion."""
    from .sizigias import auditar_resolucion

    por_nombre = {caso["nombre"]: caso for caso in sizigias_bn254()}
    entradas = []
    for caso in resoluciones_bn254():
        origen = por_nombre[caso["salida_sizigias"]]
        k = origen["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in origen["generadores"]]
        resultado = auditar_resolucion(generadores, k, p)
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "primero_esperado": caso["primero_esperado"],
            "bruto_esperado": caso["bruto_esperado"],
            "reducido_esperado": caso["reducido_esperado"],
            "resultado": resultado,
        })
    return entradas


def gadget_asignacion_lineal(p=PRIMO_BN254):
    """Circuito lineal de 5 restricciones con una redundante certificable."""
    caso = poda_binaria_bn254()
    if caso["p"] != p:
        raise ValueError("el primo no coincide con el fixture")
    binario = {
        "field_size": _field_size(p),
        "p": p,
        "n_wires": caso["n_wires"],
        "n_pub_out": 1,
        "n_pub_in": 1,
        "n_prv_in": 2,
        "n_labels": caso["n_wires"],
        "n_constraints": len(caso["restricciones"]),
        "restricciones": [dict(restriccion)
                          for restriccion in caso["restricciones"]],
        "wire2label": list(range(caso["n_wires"])),
    }
    validar_binario(binario)
    identidad = [dict(simbolo) for simbolo in caso["simbolos"]]
    return binario, identidad, list(caso["testigo"])


def construir_poda_binaria():
    """H_ZK_22: poda end-to-end de un ``.r1cs`` con testigo e invariantes."""
    caso = poda_binaria_bn254()
    p = caso["p"]
    binario, simbolos, testigo = gadget_asignacion_lineal(p)
    r1cs = serializar_r1cs(binario)
    sym = serializar_sym(simbolos)
    wtns = serializar_wtns(p, binario["field_size"], testigo)
    resultado = podar_r1cs_binario(r1cs, sym, wtns)
    if resultado["multiplicidad"] != caso["multiplicidad_esperada"]:
        raise AssertionError("el fixture no tiene la multiplicidad esperada")
    if resultado["m_antes"] != caso["m_antes"]:
        raise AssertionError("el fixture no tiene m_antes esperado")
    if resultado["m_despues"] != caso["m_despues"]:
        raise AssertionError("el fixture no tiene m_despues esperado")
    return {
        "nombre": caso["nombre"],
        "descripcion": caso["descripcion"],
        "p": p,
        "field_size": binario["field_size"],
        "n_wires": binario["n_wires"],
        "m_antes": resultado["m_antes"],
        "m_despues": resultado["m_despues"],
        "multiplicidad_esperada": caso["multiplicidad_esperada"],
        "testigo": resultado["testigo"],
        "simbolos": simbolos,
        "r1cs_original_sha256": resultado["r1cs_original_sha256"],
        "r1cs_podado_sha256": resultado["r1cs_podado_sha256"],
        "r1cs_podado_hex": resultado["r1cs_podado_hex"],
        "r1cs_podado_parseado": resultado["r1cs_podado_parseado"],
        "indices_activos": resultado["indices_activos"],
        "eliminados": resultado["eliminados"],
        "sistema_original": resultado["sistema_original"],
        "sistema_podado": resultado["sistema_podado"],
        "base_original": resultado["base_original"],
        "base_podada": resultado["base_podada"],
        "ideal_igual": resultado["ideal_igual"],
        "hilbert_original": resultado["hilbert_original"],
        "hilbert_podado": resultado["hilbert_podado"],
        "hilbert_igual": resultado["hilbert_igual"],
        "multiplicidad": resultado["multiplicidad"],
        "multiplicidad_igual": resultado["multiplicidad_igual"],
        "testigo_original_valido": resultado["testigo_original_valido"],
        "testigo_podado_valido": resultado["testigo_podado_valido"],
        "equivalencia_frontera": resultado["equivalencia_frontera"],
        "frontera_equivalente": resultado["frontera_equivalente"],
        "verificado": resultado["verificado"],
    }


NOMBRES_PRIMARIA = {caso["nombre"] for caso in primarias_bn254()}
NOMBRES_RESOLUCION = {caso["nombre"] for caso in resoluciones_bn254()}
NOMBRES_PODA_BINARIA = {poda_binaria_bn254()["nombre"]}


# ---------------------------------------------------------------------------
# H_ZK_23: homologia de Koszul y fibra de Noether sobre BN254.
# ---------------------------------------------------------------------------

def construir_koszul():
    """Casos canonicos de H_ZK_23a sobre BN254."""
    from .koszul import auditar_koszul

    entradas = []
    for caso in koszul_bn254():
        k = caso["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in caso["generadores"]]
        resultado = auditar_koszul(generadores, k, p)
        if resultado["num_generadores"] != caso["num_generadores"]:
            raise AssertionError("numero de generadores inesperado")
        if resultado["num_koszul"] != caso["num_koszul_esperado"]:
            raise AssertionError("numero de sizigias de Koszul inesperado")
        if resultado["dim_h1_koszul"] != caso["dim_h1_esperada"]:
            raise AssertionError("dim H_1 inesperada")
        if (resultado["es_interseccion_completa"]
                != caso["interseccion_completa_esperada"]):
            raise AssertionError("criterio de interseccion completa inesperado")
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "resultado": resultado,
        })
    return entradas


def construir_fibra_noether():
    """Casos canonicos de H_ZK_23b sobre BN254."""
    from .koszul import especializar_fibra_noether

    originales = {caso["nombre"]: caso for caso in hilbert_bn254()}
    entradas = []
    for caso in fibras_noether_bn254():
        origen = originales[caso["origen"]]
        k = origen["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in origen["generadores"]]
        resultado = especializar_fibra_noether(
            generadores, k, p, libres=caso["libres"],
            valores=caso["valores"])
        if resultado["dimension_krull"] != caso["dimension_esperada"]:
            raise AssertionError("dimension de Krull inesperada")
        if (resultado["multiplicidad_global"]
                != caso["multiplicidad_global_esperada"]):
            raise AssertionError("multiplicidad global inesperada")
        if (resultado["multiplicidad_fibra"]
                != caso["multiplicidad_fibra_esperada"]):
            raise AssertionError("multiplicidad de fibra inesperada")
        if (resultado["algebraicamente_independiente"]
                != caso["independiente_esperada"]):
            raise AssertionError("independencia algebraica inesperada")
        if resultado["finitud_monica"] != caso["finitud_esperada"]:
            raise AssertionError("finitud monica inesperada")
        if resultado["plano"] != caso["plana_esperada"]:
            raise AssertionError("planitud inesperada")
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "origen": caso["origen"],
            "p": p,
            "resultado": resultado,
        })
    return entradas


NOMBRES_KOSZUL = {caso["nombre"] for caso in koszul_bn254()}
NOMBRES_FIBRA_NOETHER = {caso["nombre"] for caso in fibras_noether_bn254()}


# ---------------------------------------------------------------------------
# H_ZK_24: auditoria binaria de ambiguedad de salida y forja de testigo.
# ---------------------------------------------------------------------------

def gadget_is_zero(blindado, p=PRIMO_BN254):
    """IsZero: cables ``0=1``, ``1=out``, ``2=in`` (y ``3=inv`` si blinda).

    Restricciones: ``out^2 = out``, ``in out = 0`` y, en la variante
    blindada, ``in inv = 1 - out``. Con ``in = 0`` la variante vulnerable
    admite ``out in {0, 1}``; la blindada fuerza ``out = 1``.
    """
    if blindado:
        n_wires = 4
        n_prv_in = 1
    else:
        n_wires = 3
        n_prv_in = 0
    restricciones = [
        {"A": [[1, 1]], "B": [[1, 1]], "C": [[1, 1]]},
        {"A": [[2, 1]], "B": [[1, 1]], "C": []},
    ]
    if blindado:
        restricciones.append({
            "A": [[2, 1]], "B": [[3, 1]],
            "C": [[0, 1], [1, (p - 1) % p]],
        })
    binario = {
        "field_size": _field_size(p),
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": 1,
        "n_prv_in": n_prv_in,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    simbolos = [
        {"id": 0, "wire": 0, "componente": 0, "nombre": "one"},
        {"id": 1, "wire": 1, "componente": 0, "nombre": "out"},
        {"id": 2, "wire": 2, "componente": 0, "nombre": "in"},
    ]
    if blindado:
        simbolos.append(
            {"id": 3, "wire": 3, "componente": 0, "nombre": "inv"})
    testigo = [1, 1, 0] if not blindado else [1, 1, 0, 0]
    return binario, simbolos, testigo


def construir_auditoria_binaria():
    """Casos canonicos de H_ZK_24 sobre BN254."""
    from .r1cs_binario import auditar_r1cs_binario

    entradas = []
    for blindado, nombre, esperado in (
            (False, "is_zero_vulnerable_bn254", "vulnerable_forjable"),
            (True, "is_zero_blindado_binario_bn254", "seguro_unico")):
        binario, simbolos, testigo = gadget_is_zero(blindado)
        p = binario["p"]
        r1cs = serializar_r1cs(binario)
        sym = serializar_sym(simbolos)
        wtns = serializar_wtns(p, binario["field_size"], testigo)
        resultado = auditar_r1cs_binario(
            r1cs, sym.encode("utf-8"), wtns, "out", ["in"])
        if resultado["clasificacion"] != esperado:
            raise AssertionError("clasificacion binaria inesperada")
        if blindado:
            if resultado["testigo_forjado"] is not None:
                raise AssertionError("el circuito blindado admitio forja")
            if resultado["num_valores_salida"] != 1:
                raise AssertionError("la salida blindada no es unica")
        else:
            if resultado["valores_salida"] != [0, 1]:
                raise AssertionError("valores de salida inesperados")
            if resultado["testigo_forjado"] is None:
                raise AssertionError("no se sintetizo el testigo forjado")
            if resultado["testigo_forjado"][1] != 0:
                raise AssertionError("la salida forjada no es cero")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError("el testigo forjado no satisface el R1CS")
        entradas.append({
            "nombre": nombre,
            "descripcion": (
                "IsZero blindado: in inv = 1 - out fuerza una salida unica"
                if blindado else
                "IsZero vulnerable: out^2 = out e in out = 0 dejan dos "
                "salidas para la misma entrada publica in = 0"),
            "p": p,
            "blindado": blindado,
            "r1cs_hex": r1cs.hex(),
            "sym": sym,
            "wtns_hex": wtns.hex(),
            "resultado": resultado,
        })
    return entradas


# ---------------------------------------------------------------------------
# H_ZK_25: lugar discriminante de Noether y fibras planas.
# ---------------------------------------------------------------------------

def construir_discriminante():
    """Casos canonicos de H_ZK_25 sobre BN254."""
    from .discriminante import (DiscriminanteInvalido,
                                auditar_fibra_noether,
                                lugar_discriminante_noether)

    originales = {caso["nombre"]: caso for caso in hilbert_bn254()}
    entradas = []
    for caso in discriminante_bn254():
        p = P_BN254
        if "origen" in caso:
            origen = originales[caso["origen"]]
            k = origen["k"]
            generadores_datos = origen["generadores"]
        else:
            k = caso["k"]
            generadores_datos = caso["generadores"]
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in generadores_datos]
        resultado = lugar_discriminante_noether(
            generadores, caso["variables_libres"], p)
        if resultado["dimension_krull"] != caso["dimension_esperada"]:
            raise AssertionError("dimension de Krull inesperada en %s"
                                 % caso["nombre"])
        if resultado["discriminante"] != caso["discriminante_esperado"]:
            raise AssertionError("discriminante inesperado en %s"
                                 % caso["nombre"])
        if resultado["grado_discriminante"] != caso["grado_esperado"]:
            raise AssertionError("grado del discriminante inesperado en %s"
                                 % caso["nombre"])
        if (resultado["cuadrado_libre"]
                != caso["cuadrado_libre_esperado"]):
            raise AssertionError("cuadrado libre inesperado en %s"
                                 % caso["nombre"])
        if resultado["num_factores"] != caso["num_factores_esperados"]:
            raise AssertionError("numero de factores inesperado en %s"
                                 % caso["nombre"])

        fibras_genericas = []
        for punto in caso["puntos_genericos"]:
            fibra = auditar_fibra_noether(
                generadores, k, caso["variables_libres"],
                resultado["discriminante"], punto["valores"], p)
            if fibra["discriminante_valor"] == 0:
                raise AssertionError(
                    "un punto generico anula el discriminante en %s"
                    % caso["nombre"])
            if fibra["dimension_krull"] != punto["dimension"]:
                raise AssertionError("dimension generica inesperada en %s"
                                     % caso["nombre"])
            if fibra["multiplicidad"] != punto["multiplicidad"]:
                raise AssertionError(
                    "multiplicidad generica inesperada en %s"
                    % caso["nombre"])
            if fibra["tipo_fibra"] != punto["tipo_fibra"]:
                raise AssertionError("tipo de fibra inesperado en %s"
                                     % caso["nombre"])
            fibras_genericas.append(fibra)

        fibras_singulares = []
        for punto in caso["puntos_singulares"]:
            fibra = auditar_fibra_noether(
                generadores, k, caso["variables_libres"],
                resultado["discriminante"], punto["valores"], p)
            if fibra["discriminante_valor"] != 0:
                raise AssertionError(
                    "un punto singular no anula el discriminante en %s"
                    % caso["nombre"])
            if fibra["dimension_krull"] != punto["dimension"]:
                raise AssertionError("dimension singular inesperada en %s"
                                     % caso["nombre"])
            if fibra["multiplicidad"] != punto["multiplicidad"]:
                raise AssertionError(
                    "multiplicidad singular inesperada en %s"
                    % caso["nombre"])
            if fibra["ideal_unitario"] != punto["ideal_unitario"]:
                raise AssertionError(
                    "ideal unitario inesperado en %s" % caso["nombre"])
            if fibra["tipo_fibra"] != punto["tipo_fibra"]:
                raise AssertionError("tipo singular inesperado en %s"
                                     % caso["nombre"])
            fibras_singulares.append(fibra)

        rechazos = []
        for rechazo in caso["rechazos"]:
            try:
                lugar_discriminante_noether(
                    generadores, rechazo["variables_libres"], p)
            except DiscriminanteInvalido as error:
                if rechazo["motivo"] not in str(error):
                    raise AssertionError(
                        "motivo de rechazo inesperado en %s: %s"
                        % (caso["nombre"], error))
                rechazos.append({
                    "variables_libres": rechazo["variables_libres"],
                    "motivo": str(error),
                })
            else:
                raise AssertionError(
                    "no se rechazo el conjunto libre %r en %s"
                    % (rechazo["variables_libres"], caso["nombre"]))

        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "k": k,
            "variables_libres": caso["variables_libres"],
            "generadores": generadores_datos,
            "frontera": caso["frontera"],
            "resultado": resultado,
            "fibras_genericas": fibras_genericas,
            "fibras_singulares": fibras_singulares,
            "rechazos": rechazos,
            "verificado": True,
        })
    return entradas


NOMBRES_DISCRIMINANTE = {caso["nombre"]
                         for caso in discriminante_bn254()}


# ---------------------------------------------------------------------------
# H_ZK_26: blindaje constructivo de IsZero y composicion de dos modulos.
# ---------------------------------------------------------------------------

def _modulo_is_zero_binario(blindado, valor_in, valor_out=None,
                            p=PRIMO_BN254):
    """Construye un modulo IsZero con un testigo concreto."""
    binario, simbolos, _ = gadget_is_zero(blindado, p)
    if valor_out is None:
        valor_out = 1 if valor_in == 0 else 0
    if blindado:
        inv = 0 if valor_in == 0 else (
            pow(valor_in, p - 2, p) * ((1 - valor_out) % p)) % p
        testigo = [1, valor_out, valor_in, inv]
    else:
        testigo = [1, valor_out, valor_in]
    return {
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            p, binario["field_size"], testigo).hex(),
        "n_wires": binario["n_wires"],
        "testigo": testigo,
    }


def construir_blindaje_r1cs():
    """Casos canonicos de H_ZK_26a sobre BN254."""
    from .r1cs_binario import blindar_is_zero_r1cs

    entradas = []
    for etiqueta, valor_in in (("in_0", 0), ("in_7", 7)):
        modulo = _modulo_is_zero_binario(False, valor_in)
        p = PRIMO_BN254
        resultado = blindar_is_zero_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if resultado["clasificacion"] != "seguro_unico":
            raise AssertionError("el blindaje no certifica salida unica")
        if resultado["num_testigos_forjados"] != 0:
            raise AssertionError("el blindaje admite testigos forjados")
        testigo = resultado["testigo_blindado"]
        entrada = resultado["cable_entrada"]
        salida = resultado["cable_salida"]
        inv = resultado["cable_inv"]
        if resultado["inv"] != testigo[inv]:
            raise AssertionError("el cable inv no coincide con el testigo")
        if (testigo[entrada] * testigo[inv]
                + testigo[salida] - 1) % p != 0:
            raise AssertionError("el testigo blindado no satisface el escudo")
        esperado = [1] if valor_in == 0 else [0]
        if resultado["valores_salida"] != esperado:
            raise AssertionError("valores de salida blindados inesperados")
        entradas.append({
            "nombre": "is_zero_blindado_r1cs_%s_bn254" % etiqueta,
            "descripcion": (
                "IsZero vulnerable con in = %d blindado con el cable inv: "
                "la salida queda unica y no hay forja" % valor_in),
            "p": p,
            "entrada": valor_in,
            "modulo_original": modulo,
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_BLINDAJE_R1CS = {
    "is_zero_blindado_r1cs_in_0_bn254",
    "is_zero_blindado_r1cs_in_7_bn254",
}


def construir_composicion_r1cs():
    """Casos canonicos de H_ZK_26b sobre BN254.

    Se encadenan dos IsZero (la salida del primero alimenta la entrada del
    segundo) y se identifica ese cable. Con dos modulos vulnerables el
    compuesto sigue siendo forjable; con dos modulos blindados la
    composicion es ``seguro_unico``. Un tercer modulo con un testigo
    incompatible en la frontera se rechaza.
    """
    from .r1cs_binario import (FronteraInconsistente,
                               componer_y_auditar_r1cs)

    entradas = []
    for nombre, blindado, esperado in (
            ("cadena_is_zero_vulnerable_bn254", False,
             "vulnerable_forjable"),
            ("cadena_is_zero_blindada_bn254", True, "seguro_unico")):
        modulo_1 = _modulo_is_zero_binario(blindado, 0)
        modulo_2 = _modulo_is_zero_binario(blindado, 1)
        resultado = componer_y_auditar_r1cs(
            {"r1cs": bytes.fromhex(modulo_1["r1cs_hex"]),
             "sym": modulo_1["sym"],
             "wtns": bytes.fromhex(modulo_1["wtns_hex"])},
            {"r1cs": bytes.fromhex(modulo_2["r1cs_hex"]),
             "sym": modulo_2["sym"],
             "wtns": bytes.fromhex(modulo_2["wtns_hex"])},
            [(1, 2)], (2, 1), [(1, 2)])
        if resultado["clasificacion"] != esperado:
            raise AssertionError("clasificacion compuesta inesperada")
        if resultado["cable_salida"] != 1:
            raise AssertionError("la salida compuesta no esta en el cable 1")
        if resultado["n_pub_in"] != 1 or resultado["publicas"] != [2]:
            raise AssertionError("la entrada publica compuesta no es unica")
        if blindado:
            if resultado["valores_salida"] != [0]:
                raise AssertionError("la cadena blindada no fija out2 = 0")
            if resultado["num_testigos_forjados"] != 0:
                raise AssertionError("la cadena blindada admite forja")
        else:
            if resultado["valores_salida"] != [0, 1]:
                raise AssertionError("la cadena vulnerable no es ambigua")
            if resultado["num_testigos_forjados"] != 1:
                raise AssertionError("la cadena vulnerable no forja")
            forjado = resultado["testigo_forjado"]
            if forjado is None or forjado[1] == resultado["testigo"][1]:
                raise AssertionError("la forja no cambia la salida")
        entrada = {
            "nombre": nombre,
            "descripcion": (
                "Cadena IsZero(IsZero(in)) %s: la frontera identifica "
                "out_1 con in_2 y la salida es out_2"
                % ("blindada" if blindado else "vulnerable")),
            "p": PRIMO_BN254,
            "blindado": blindado,
            "frontera": [[1, 2]],
            "salida": [2, 1],
            "publicas": [[1, 2]],
            "modulo_1": modulo_1,
            "modulo_2": modulo_2,
            "resultado": resultado,
            "verificado": True,
        }
        if not blindado:
            inconsistente = _modulo_is_zero_binario(
                False, 0, valor_out=0)
            try:
                componer_y_auditar_r1cs(
                    {"r1cs": bytes.fromhex(inconsistente["r1cs_hex"]),
                     "sym": inconsistente["sym"],
                     "wtns": bytes.fromhex(inconsistente["wtns_hex"])},
                    {"r1cs": bytes.fromhex(modulo_2["r1cs_hex"]),
                     "sym": modulo_2["sym"],
                     "wtns": bytes.fromhex(modulo_2["wtns_hex"])},
                    [(1, 2)], (2, 1), [(1, 2)])
            except FronteraInconsistente as error:
                entrada["rechazo_frontera"] = {
                    "modulo_incompatible": inconsistente,
                    "motivo": str(error),
                }
            else:
                raise AssertionError(
                    "no se rechazo la frontera inconsistente")
        entradas.append(entrada)
    return entradas


NOMBRES_COMPOSICION_R1CS = {
    "cadena_is_zero_vulnerable_bn254",
    "cadena_is_zero_blindada_bn254",
}


# ---------------------------------------------------------------------------
# H_ZK_27: jacobiano formal y criterio de suavidad de Zariski.
# ---------------------------------------------------------------------------

def construir_jacobiana():
    """Casos canonicos de H_ZK_27 sobre BN254."""
    from .jacobiana import auditar_suavidad_zariski

    entradas = []
    for caso in jacobiana_bn254():
        k = caso["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in caso["generadores"]]
        resultado = auditar_suavidad_zariski(
            generadores, k, caso["testigos"], p)
        if resultado["dimension_krull"] != caso["dimension_esperada"]:
            raise AssertionError(
                "dimension de Krull inesperada en %s" % caso["nombre"])
        if resultado["codimension"] != caso["codimension_esperada"]:
            raise AssertionError(
                "codimension inesperada en %s" % caso["nombre"])
        clasificaciones = [auditoria["clasificacion"]
                           for auditoria in resultado["auditorias"]]
        if clasificaciones != caso["clasificaciones_esperadas"]:
            raise AssertionError(
                "clasificacion inesperada en %s" % caso["nombre"])
        tangentes = [auditoria["dimension_tangente"]
                     for auditoria in resultado["auditorias"]]
        if tangentes != caso["dimensiones_tangentes_esperadas"]:
            raise AssertionError(
                "dimension tangente inesperada en %s" % caso["nombre"])
        if not all(auditoria["cota_tangente"]
                   for auditoria in resultado["auditorias"]):
            raise AssertionError(
                "la cota tangente falla en %s" % caso["nombre"])
        if (resultado["sing_ideal_unitario"]
                != caso["sing_unitario_esperado"]):
            raise AssertionError(
                "Sing(I) inesperado en %s" % caso["nombre"])
        if "sing_dimension_esperada" in caso:
            if (resultado["sing"]["dimension"]
                    != caso["sing_dimension_esperada"]):
                raise AssertionError(
                    "dimension de Sing(I) inesperada en %s"
                    % caso["nombre"])
        if "sing_base_esperada" in caso:
            if (resultado["sing"]["base_reducida"]
                    != caso["sing_base_esperada"]):
                raise AssertionError(
                    "base de Sing(I) inesperada en %s" % caso["nombre"])
        entrada = {
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "resultado": resultado,
            "verificado": True,
        }
        if "correccion" in caso:
            entrada["correccion"] = caso["correccion"]
        entradas.append(entrada)
    return entradas


NOMBRES_JACOBIANA = {caso["nombre"] for caso in jacobiana_bn254()}


# ---------------------------------------------------------------------------
# H_ZK_28: composicion de cadenas de k >= 2 modulos R1CS.
# ---------------------------------------------------------------------------

def _modulo_cadena_is_zero(blindar_r1cs, entrada, salida=None):
    """Modulo IsZero vulnerable o blindado con ``blindar_is_zero_r1cs``."""
    from .r1cs_binario import blindar_is_zero_r1cs

    base = _modulo_is_zero_binario(False, entrada, salida)
    if not blindar_r1cs:
        return base
    blindado = blindar_is_zero_r1cs(
        bytes.fromhex(base["r1cs_hex"]),
        base["sym"].encode("utf-8"),
        bytes.fromhex(base["wtns_hex"]))
    return {
        "r1cs_hex": blindado["r1cs_hex"],
        "sym": blindado["sym"],
        "wtns_hex": blindado["wtns_hex"],
        "testigo": blindado["testigo_blindado"],
    }


def construir_cadena_r1cs():
    """Casos canonicos de H_ZK_28 sobre BN254."""
    from .r1cs_binario import (FronteraInconsistente,
                               componer_cadena_r1cs)

    entradas = []
    for caso in cadenas_r1cs_bn254():
        p = PRIMO_BN254
        modulos = [
            _modulo_cadena_is_zero(
                modulo["blindar_r1cs"], modulo["entrada"],
                modulo.get("salida"))
            for modulo in caso["modulos"]]
        argumentos = [
            {"r1cs": bytes.fromhex(modulo["r1cs_hex"]),
             "sym": modulo["sym"],
             "wtns": bytes.fromhex(modulo["wtns_hex"])}
            for modulo in modulos]
        entrada = {
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "n_modulos": caso["n_modulos"],
            "enlaces": caso["enlaces"],
            "salida": caso["salida"],
            "publicas": caso["publicas"],
            "modulos": modulos,
        }
        if caso.get("rechazo_esperado"):
            try:
                componer_cadena_r1cs(
                    argumentos, caso["enlaces"], caso["salida"],
                    caso["publicas"])
            except FronteraInconsistente as error:
                entrada["rechazo"] = {
                    "motivo": str(error),
                    "modulos": modulos,
                }
            else:
                raise AssertionError(
                    "no se rechazo la frontera inconsistente en %s"
                    % caso["nombre"])
            entrada["verificado"] = True
            entradas.append(entrada)
            continue
        resultado = componer_cadena_r1cs(
            argumentos, caso["enlaces"], caso["salida"], caso["publicas"])
        if resultado["n_modulos"] != caso["n_modulos"]:
            raise AssertionError("numero de modulos inesperado")
        if resultado["clasificacion"] != caso["clasificacion_esperada"]:
            raise AssertionError(
                "clasificacion inesperada en %s" % caso["nombre"])
        if resultado["valores_salida"] != caso["valores_esperados"]:
            raise AssertionError(
                "valores de salida inesperados en %s" % caso["nombre"])
        if (resultado["num_testigos_forjados"]
                != caso["forjas_esperadas"]):
            raise AssertionError(
                "recuento de forjas inesperado en %s" % caso["nombre"])
        if resultado["n_wires"] != caso["n_wires_esperado"]:
            raise AssertionError(
                "numero de cables inesperado en %s" % caso["nombre"])
        if resultado["cable_salida"] != 1 or resultado["publicas"] != [2]:
            raise AssertionError(
                "la convencion de salida/publicas no se conserva en %s"
                % caso["nombre"])
        if caso["clasificacion_esperada"] == "vulnerable_forjable":
            forjado = resultado["testigo_forjado"]
            if (forjado is None or resultado["wtns_forjado_hex"] is None
                    or forjado[1] == resultado["testigo"][1]):
                raise AssertionError(
                    "falta una forja completa en %s" % caso["nombre"])
        else:
            if (resultado["testigo_forjado"] is not None
                    or resultado["wtns_forjado_hex"] is not None):
                raise AssertionError(
                    "una cadena segura declara forja en %s" % caso["nombre"])
        entrada["resultado"] = resultado
        entrada["verificado"] = True
        entradas.append(entrada)
    return entradas


NOMBRES_CADENA_R1CS = {caso["nombre"] for caso in cadenas_r1cs_bn254()}


# ---------------------------------------------------------------------------
# H_ZK_29: cono tangente, multiplicidad de Samuel y ramificacion.
# ---------------------------------------------------------------------------

def construir_cono_tangente():
    """Casos canonicos de H_ZK_29 sobre BN254."""
    from .jacobiana import auditar_cono_tangente_y_ramificacion

    entradas = []
    for caso in cono_tangente_bn254():
        k = caso["k"]
        p = P_BN254
        generadores = [_ideal_denso(k, terminos, p)
                       for terminos in caso["generadores"]]
        resultado = auditar_cono_tangente_y_ramificacion(
            generadores, k, caso["variables_base"], caso["testigos"], p)
        auditorias = resultado["auditorias"]
        if not auditorias:
            raise AssertionError("sin auditorias en %s" % caso["nombre"])
        clasificaciones = [auditoria["clasificacion"]
                           for auditoria in auditorias]
        if clasificaciones != caso["clasificaciones_esperadas"]:
            raise AssertionError(
                "clasificacion inesperada en %s" % caso["nombre"])
        dimensiones = [auditoria["dimension_cono"]
                       for auditoria in auditorias]
        if dimensiones != caso["dimensiones_cono_esperadas"]:
            raise AssertionError(
                "dimension del cono inesperada en %s" % caso["nombre"])
        multiplicidades = [auditoria["multiplicidad_cono"]
                           for auditoria in auditorias]
        if multiplicidades != caso["multiplicidades_esperadas"]:
            raise AssertionError(
                "multiplicidad inesperada en %s" % caso["nombre"])
        ramas = [auditoria["num_ramas"] for auditoria in auditorias]
        if ramas != caso["ramas_esperadas"]:
            raise AssertionError(
                "numero de ramas inesperado en %s" % caso["nombre"])
        etale = [auditoria["etale"] for auditoria in auditorias]
        if etale != caso["etale_esperado"]:
            raise AssertionError(
                "etale inesperado en %s" % caso["nombre"])
        rangos = [auditoria["rango_diferencial"] for auditoria in auditorias]
        if rangos != caso["rango_diferencial_esperado"]:
            raise AssertionError(
                "rango diferencial inesperado en %s" % caso["nombre"])
        nucleos = [auditoria["dimension_nucleo_diferencial"]
                   for auditoria in auditorias]
        if nucleos != caso["nucleo_diferencial_esperado"]:
            raise AssertionError(
                "nucleo diferencial inesperado en %s" % caso["nombre"])
        if "ramificado_vertical_esperado" in caso:
            verticales = [auditoria["ramificado_vertical"]
                          for auditoria in auditorias]
            if verticales != caso["ramificado_vertical_esperado"]:
                raise AssertionError(
                    "ramificacion vertical inesperada en %s"
                    % caso["nombre"])
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_CONO_TANGENTE = {caso["nombre"] for caso in cono_tangente_bn254()}


# ---------------------------------------------------------------------------
# H_ZK_30: composicion de un DAG R1CS con abanico y corte minimo.
# ---------------------------------------------------------------------------

def _modulo_r1cs_dag(n_wires, n_pub_in, n_prv_in, restricciones, testigo,
                     nombres, p=PRIMO_BN254):
    """Modulo .r1cs minimo con la convencion ``0=one``, ``1=out``."""
    binario = {
        "field_size": _field_size(p),
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": 1,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_labels": n_wires,
        "n_constraints": len(restricciones),
        "restricciones": restricciones,
        "wire2label": list(range(n_wires)),
    }
    validar_binario(binario)
    simbolos = [{"id": i, "wire": i, "componente": 0, "nombre": nombre}
                for i, nombre in enumerate(nombres)]
    return {
        "r1cs_hex": serializar_r1cs(binario).hex(),
        "sym": serializar_sym(simbolos),
        "wtns_hex": serializar_wtns(
            p, binario["field_size"], testigo).hex(),
        "n_wires": n_wires,
        "testigo": testigo,
    }


def _modulo_dag_paso(valor, p=PRIMO_BN254):
    """``out = in`` en tres cables."""
    return _modulo_r1cs_dag(
        3, 1, 0,
        [{"A": [[1, 1]], "B": [[0, 1]], "C": [[2, 1]]}],
        [1, valor % p, valor % p],
        ["one", "out", "in"], p)


def _modulo_dag_is_zero(valor, salida=None, p=PRIMO_BN254):
    """IsZero vulnerable en tres cables."""
    modulo = _modulo_is_zero_binario(False, valor, salida, p)
    return {
        "r1cs_hex": modulo["r1cs_hex"],
        "sym": modulo["sym"],
        "wtns_hex": modulo["wtns_hex"],
        "n_wires": modulo["n_wires"],
        "testigo": modulo["testigo"],
    }


def _modulo_dag_distinto_de_siete(valor, auxiliar=0, p=PRIMO_BN254):
    """``out = 1 - IsZero(in - 7)`` con una variable privada ``z``."""
    z = auxiliar % p
    out = (1 - z) % p
    return _modulo_r1cs_dag(
        4, 1, 1,
        [
            {"A": [[2, 1], [0, (p - 7) % p]], "B": [[3, 1]], "C": []},
            {"A": [[3, 1]], "B": [[3, 1]], "C": [[3, 1]]},
            {"A": [[1, 1], [3, 1]], "B": [[0, 1]], "C": [[0, 1]]},
        ],
        [1, out, valor % p, z],
        ["one", "out", "in", "z"], p)


def _modulo_dag_and(a, b, p=PRIMO_BN254):
    """``out = a b`` con dos entradas publicas."""
    return _modulo_r1cs_dag(
        4, 2, 0,
        [{"A": [[2, 1]], "B": [[3, 1]], "C": [[1, 1]]}],
        [1, (a * b) % p, a % p, b % p],
        ["one", "out", "a", "b"], p)


def _modulo_desde_caso_dag(modulo, p=PRIMO_BN254):
    """Traduce una receta de ``dag_r1cs_bn254`` a un modulo .r1cs."""
    tipo = modulo["tipo"]
    if tipo == "paso":
        return _modulo_dag_paso(modulo["valor"], p)
    if tipo == "is_zero":
        return _modulo_dag_is_zero(
            modulo["valor"], modulo.get("salida"), p)
    if tipo == "distinto_de_siete":
        return _modulo_dag_distinto_de_siete(
            modulo["valor"], modulo.get("auxiliar", 0), p)
    if tipo == "and":
        return _modulo_dag_and(modulo["a"], modulo["b"], p)
    raise ValueError("tipo de modulo DAG desconocido: %r" % (tipo,))


def construir_dag_r1cs():
    """Casos canonicos de H_ZK_30 sobre BN254."""
    from .r1cs_binario import (componer_dag_r1cs,
                               diagnosticar_culpables_dag)

    entradas = []
    for caso in dag_r1cs_bn254():
        p = PRIMO_BN254
        modulos = [_modulo_desde_caso_dag(modulo, p)
                   for modulo in caso["modulos"]]
        argumentos = [
            {"r1cs": bytes.fromhex(modulo["r1cs_hex"]),
             "sym": modulo["sym"].encode("utf-8"),
             "wtns": bytes.fromhex(modulo["wtns_hex"])}
            for modulo in modulos]
        resultado = componer_dag_r1cs(
            argumentos, caso["enlaces"], caso["salida"], caso["publicas"])
        if resultado["n_modulos"] != caso["n_modulos"]:
            raise AssertionError("numero de modulos inesperado")
        if resultado["n_aristas"] != len(caso["enlaces"]):
            raise AssertionError("numero de aristas inesperado")
        if resultado["clasificacion"] != caso["clasificacion_esperada"]:
            raise AssertionError(
                "clasificacion inesperada en %s" % caso["nombre"])
        if resultado["valores_salida"] != caso["valores_esperados"]:
            raise AssertionError(
                "valores de salida inesperados en %s" % caso["nombre"])
        if (resultado["num_testigos_forjados"]
                != caso["forjas_esperadas"]):
            raise AssertionError(
                "recuento de forjas inesperado en %s" % caso["nombre"])
        if resultado["n_wires"] != caso["n_wires_esperado"]:
            raise AssertionError(
                "numero de cables inesperado en %s" % caso["nombre"])
        if (resultado["orden_topologico"]
                != caso["orden_topologico_esperado"]):
            raise AssertionError(
                "orden topologico inesperado en %s" % caso["nombre"])
        if resultado["cable_salida"] != 1:
            raise AssertionError("la salida no esta en el cable 1")
        if not resultado["fuentes_con_abanico"]:
            raise AssertionError(
                "el abanico del DAG no se detecto en %s" % caso["nombre"])

        diagnostico = diagnosticar_culpables_dag(
            argumentos, caso["enlaces"], caso["salida"], caso["publicas"])
        if diagnostico["culpables"] != caso["culpables_esperados"]:
            raise AssertionError(
                "culpables inesperados en %s" % caso["nombre"])
        if diagnostico["corte_minimo"] != caso["corte_esperado"]:
            raise AssertionError(
                "corte minimo inesperado en %s" % caso["nombre"])
        if diagnostico["enmascarados"] != caso["enmascarados_esperados"]:
            raise AssertionError(
                "enmascarados inesperados en %s" % caso["nombre"])
        if diagnostico["estado"] != caso["estado_esperado"]:
            raise AssertionError(
                "estado de diagnostico inesperado en %s" % caso["nombre"])
        if (diagnostico["clasificacion_sin_corte"]
                != caso["clasificacion_esperada"]):
            raise AssertionError(
                "clasificacion sin corte inesperada en %s" % caso["nombre"])
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": p,
            "n_modulos": caso["n_modulos"],
            "enlaces": caso["enlaces"],
            "salida": caso["salida"],
            "publicas": caso["publicas"],
            "modulos": modulos,
            "resultado": resultado,
            "diagnostico": diagnostico,
            "verificado": True,
        })
    return entradas


NOMBRES_DAG_R1CS = {caso["nombre"] for caso in dag_r1cs_bn254()}


# ---------------------------------------------------------------------------
# H_ZK_31: conservacion de energia y colapso de tension.
# ---------------------------------------------------------------------------

def construir_energia_red():
    """Certificados de H_ZK_31 sobre BN254: Tellegen-Joule y colapso."""
    from .energia_red import auditar_conservacion_energia_red

    resultado = auditar_conservacion_energia_red(P_BN254)
    conservacion = resultado["conservacion"]
    sellado = conservacion["sellado"]
    sin_disipacion = conservacion["sin_disipacion"]
    if sellado["dimension_krull"] != 0:
        raise AssertionError("la red sellada no es cero-dimensional")
    if not sellado["cero_dim"] or sellado["multiplicidad"] != 1:
        raise AssertionError("la red sellada no tiene un unico punto")
    if sin_disipacion["dimension_krull"] < 1:
        raise AssertionError("la red sin disipacion no es positiva")
    if not sellado["tellegen_identico"]:
        raise AssertionError("la identidad de Tellegen no se anula")
    if not resultado["trifasico"]["simetria_z3"]:
        raise AssertionError("la simetria trifasica no se certifica")
    if sin_disipacion["energia_fantasma"] == 0:
        raise AssertionError("no se exhibe energia fantasma")
    colapso = {caso["nombre"]: caso for caso in resultado["colapso"]}
    normal = colapso["colapso_tension_normal_bn254"]
    critico = colapso["colapso_tension_critico_bn254"]
    if normal["discriminante"] == 0 or len(normal["raices"]) != 2:
        raise AssertionError("el regimen normal no tiene dos raices")
    if not all(raiz["etale"] for raiz in normal["raices"]):
        raise AssertionError("el regimen normal no es etale")
    if critico["discriminante"] != 0:
        raise AssertionError("el colapso critico no anula el discriminante")
    raiz_critica = critico["raices"][0]
    if raiz_critica["multiplicidad_samuel"] != 2:
        raise AssertionError("la multiplicidad del colapso no es 2")
    if not raiz_critica["ramificado_vertical"]:
        raise AssertionError("el colapso critico no es vertical")
    if raiz_critica["familia"]["dimension_nucleo_diferencial"] != 1:
        raise AssertionError("el nucleo diferencial del colapso no es 1")
    resultado["verificado"] = True
    return resultado


NOMBRES_ENERGIA_RED = {
    "colapso_tension_normal_bn254",
    "colapso_tension_critico_bn254",
}


# ---------------------------------------------------------------------------
# H_ZK_32: micro-red de energia en R1CS binario.
# ---------------------------------------------------------------------------

def construir_energia_r1cs():
    """Casos sellado y vulnerable de H_ZK_32 sobre BN254."""
    from .r1cs_binario import (auditar_energia_r1cs,
                               construir_microred_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_microred_r1cs_bn254(blindada)
        resultado = auditar_energia_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["energia_original_valida"]:
            raise AssertionError("el testigo fisico no conserva la energia")
        if blindada:
            if resultado["clasificacion"] != "seguro_unico":
                raise AssertionError("la micro-red sellada no es unica")
            if resultado["rc"] != 0 or resultado["num_testigos_forjados"]:
                raise AssertionError("la micro-red sellada admite forjas")
            if not resultado["conservacion_energetica"]:
                raise AssertionError("la micro-red sellada no conserva")
        else:
            if resultado["clasificacion"] != "vulnerable_forjable":
                raise AssertionError("la micro-red vulnerable no es forjable")
            if resultado["rc"] != 2:
                raise AssertionError("la micro-red vulnerable no da RC 2")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError("la forja no satisface el .r1cs")
            if not resultado["energia_fantasma"]:
                raise AssertionError("la forja no exhibe energia fantasma")
            if resultado["balance_fantasma"] == 0:
                raise AssertionError("el balance forjado no es fantasma")
            if resultado["conservacion_energetica"]:
                raise AssertionError("la micro-red vulnerable conserva")
        entradas.append({
            "nombre": ("microred_energia_sellada_bn254" if blindada
                       else "microred_energia_vulnerable_bn254"),
            "descripcion": (
                "micro-red con ecuacion de fuente sellada: potencia unica"
                if blindada else
                "micro-red sin ecuacion de fuente: potencia forjable"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_ENERGIA_R1CS = {
    "microred_energia_sellada_bn254",
    "microred_energia_vulnerable_bn254",
}


# ---------------------------------------------------------------------------
# H_ZK_33: principio de Thomson, mallas y silla-nodo (P, Q).
# ---------------------------------------------------------------------------

def construir_thomson_malla():
    """Certificados de H_ZK_33 sobre BN254: Thomson y silla-nodo."""
    from .thomson_malla import auditar_variacional_thomson_malla

    resultado = auditar_variacional_thomson_malla(P_BN254)
    thomson = resultado["thomson"]
    if not thomson["thomson_kvl_identico"]:
        raise AssertionError("Thomson no coincide con KVL")
    if not thomson["kkt_estacionario"]:
        raise AssertionError("el optimo no es estacionario")
    if thomson["rango_incidencia"] != thomson["rango_incidencia_aumentada"]:
        raise AssertionError("el gradiente no vive en el espacio fila")
    if thomson["corrientes"] != [3, 1, 1, P_BN254 - 2, 1]:
        raise AssertionError("las corrientes fisicas no son canonicas")
    if thomson["potencia_minima"] != 35:
        raise AssertionError("la potencia minima no es 35")
    sellado = resultado["conservacion"]["sellado"]
    sin_kvl = resultado["conservacion"]["sin_kvl"]
    if sellado["dimension_krull"] != 0 or sellado["multiplicidad"] != 1:
        raise AssertionError("la malla sellada no tiene un unico punto")
    if sellado["numero_corrientes_circulantes"] != 0:
        raise AssertionError("la malla sellada admite circulantes")
    if sin_kvl["dimension_krull"] < 1:
        raise AssertionError("la malla sin KVL no es positiva")
    if sin_kvl["numero_corrientes_circulantes"] != 2:
        raise AssertionError("la malla sin KVL no exhibe dos ciclos")
    for ciclo in sin_kvl["corrientes_circulantes"]:
        if ciclo["derivada_primera"] % P_BN254 != 0:
            raise AssertionError("el optimo no anula la derivada primera")
        if ciclo["disipacion_extra"] % P_BN254 == 0:
            raise AssertionError("el ciclo fantasma no disipa de mas")
    for caso in resultado["silla_nodo"]:
        if caso["regimen"] == "regular":
            if caso["discriminante"] == 0:
                raise AssertionError("el regimen regular anula el "
                                     "discriminante")
            if len(caso["raices"]) != 2:
                raise AssertionError("el regimen regular no tiene dos raices")
            for raiz in caso["raices"]:
                if not raiz["etale"] or raiz["ramificado_vertical"]:
                    raise AssertionError("una raiz regular no es etale")
                if raiz["multiplicidad_samuel"] != 1:
                    raise AssertionError("una raiz regular no es simple")
        elif caso["regimen"] == "silla_nodo":
            if caso["discriminante"] != 0:
                raise AssertionError("la silla-nodo no anula el "
                                     "discriminante")
            if len(caso["raices"]) != 1:
                raise AssertionError("la silla-nodo no tiene raiz doble")
            raiz = caso["raices"][0]
            if raiz["multiplicidad_samuel"] != 2:
                raise AssertionError("la silla-nodo no tiene multiplicidad 2")
            if not raiz["ramificado_vertical"]:
                raise AssertionError("la silla-nodo no ramifica vertical")
            if raiz["familia"]["dimension_nucleo_diferencial"] != 1:
                raise AssertionError("el nucleo diferencial no es 1")
        else:
            raise AssertionError("regimen de silla-nodo desconocido")
    resultado["verificado"] = True
    return resultado


def construir_flujo_malla_r1cs():
    """Casos sellado y vulnerable de H_ZK_34 sobre BN254."""
    from .r1cs_binario import (auditar_flujo_malla_r1cs,
                               construir_malla_thomson_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_malla_thomson_r1cs_bn254(blindada)
        resultado = auditar_flujo_malla_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["flujo_original_valido"]:
            raise AssertionError("el testigo fisico no respeta la malla")
        if blindada:
            if resultado["clasificacion"] != "seguro_unico":
                raise AssertionError("la malla sellada no es unica")
            if resultado["rc"] != 0 or resultado["num_testigos_forjados"]:
                raise AssertionError("la malla sellada admite forjas")
            if not resultado["kvl_sellada"]:
                raise AssertionError("la malla sellada no contiene KVL")
            if resultado["hay_corriente_circulante"]:
                raise AssertionError("la malla sellada admite circulantes")
        else:
            if resultado["clasificacion"] != "vulnerable_forjable":
                raise AssertionError("la malla sin KVL no es forjable")
            if resultado["rc"] != 2:
                raise AssertionError("la malla sin KVL no da RC 2")
            if resultado["kvl_sellada"]:
                raise AssertionError("la malla sin KVL contiene KVL")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError("la forja no satisface el .r1cs")
            if not resultado["hay_corriente_circulante"]:
                raise AssertionError("la forja no exhibe un circulante")
            if resultado["disipacion_extra"] % P_BN254 == 0:
                raise AssertionError("la forja no disipa de mas")
        entradas.append({
            "nombre": ("malla_thomson_sellada_bn254" if blindada
                       else "malla_thomson_sin_kvl_bn254"),
            "descripcion": (
                "malla Thomson con KVL sellada: flujo unico" if blindada
                else "malla Thomson sin KVL: corriente circulante forjable"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_FLUJO_MALLA = {
    "malla_thomson_sellada_bn254",
    "malla_thomson_sin_kvl_bn254",
}


# ---------------------------------------------------------------------------
# H_ZK_36: condensacion delta-estrella de Kennelly sobre R1CS (v1.8.0).
# ---------------------------------------------------------------------------

def construir_condensacion_estrella_triangulo():
    """Casos sellado y vulnerable de H_ZK_36 sobre BN254."""
    from .r1cs_binario import (auditar_estrella_triangulo_r1cs,
                               construir_estrella_triangulo_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_estrella_triangulo_r1cs_bn254(blindada)
        resultado = auditar_estrella_triangulo_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["original_valido"]:
            raise AssertionError(
                "el testigo fisico no respeta delta-estrella")
        if blindada:
            if resultado["clasificacion"] != "seguro_unico":
                raise AssertionError("la estrella sellada no es unica")
            if resultado["rc"] != 0 or resultado["num_testigos_forjados"]:
                raise AssertionError("la estrella sellada admite forjas")
            if not resultado["kennelly_sellada"]:
                raise AssertionError("la estrella sellada no contiene Kennelly")
            if resultado["dimension_krull"] != 0:
                raise AssertionError("la estrella sellada no es cero-dimensional")
            if resultado["multiplicidad"] != 1:
                raise AssertionError("la estrella sellada no es simple")
        else:
            if resultado["clasificacion"] != "vulnerable_forjable":
                raise AssertionError("la estrella sin Kennelly no es forjable")
            if resultado["rc"] != 2:
                raise AssertionError("la estrella sin Kennelly no da RC 2")
            if resultado["kennelly_sellada"]:
                raise AssertionError("la estrella sin Kennelly contiene Kennelly")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError("la forja no satisface el .r1cs")
            if not resultado["hay_forja"]:
                raise AssertionError("la forja no exhibe otra potencia")
            if resultado["diferencia_potencia"] % P_BN254 != 225:
                raise AssertionError("la diferencia de potencia no es 225")
            if resultado["potencia_forjada"] % P_BN254 != 331:
                raise AssertionError("la potencia forjada no es 331")
        entradas.append({
            "nombre": ("estrella_triangulo_sellada_bn254" if blindada
                       else "estrella_triangulo_suma_forjable_bn254"),
            "descripcion": (
                "condensacion delta-estrella con Kennelly sellada: potencia "
                "unica 106" if blindada
                else "condensacion sin Kennelly: triangulo (1/2,1/2,1/2) "
                     "forjable con potencia 331"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_CONDENSACION_ESTRELLA_TRIANGULO = {
    "estrella_triangulo_sellada_bn254",
    "estrella_triangulo_suma_forjable_bn254",
}


# ---------------------------------------------------------------------------
# H_ZK_38: dualidad plana y resonancia de Schur sobre R1CS (v1.9.0).
# ---------------------------------------------------------------------------

def construir_condensacion_simanzik_whitney():
    """Casos sellado y resonante de H_ZK_38 sobre BN254."""
    from .r1cs_binario import (auditar_simanzik_whitney_r1cs,
                               construir_simanzik_whitney_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_simanzik_whitney_r1cs_bn254(blindada)
        resultado = auditar_simanzik_whitney_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if resultado["det_original"] != 8:
            raise AssertionError("el testigo fisico no tiene det = 8")
        if resultado["nulidad_L_II"] != 0:
            raise AssertionError("el testigo fisico no es no singular")
        if resultado["potencia_disipada"] != 2:
            raise AssertionError("la potencia fisica no es 2")
        if blindada:
            if resultado["clasificacion"] != "schur_no_singular":
                raise AssertionError("el modelo sellado no es no singular")
            if resultado["rc"] != 0 or resultado["hay_resonancia"]:
                raise AssertionError("el modelo sellado admite resonancia")
            if not resultado["certificado_bezout"]:
                raise AssertionError("falta el certificado de Bezout")
            if resultado["dimension_fibra_schur"] != 0:
                raise AssertionError("la fibra sellada no es cero-dimensional")
            if resultado["multiplicidad_schur"] != 1:
                raise AssertionError("la fibra sellada no es etale")
            if resultado["n_constraints"] != 13:
                raise AssertionError("el modelo sellado no tiene 13 restricciones")
        else:
            if resultado["clasificacion"] != "vulnerable_resonancia_schur":
                raise AssertionError("el modelo sin Bezout no resuena")
            if resultado["rc"] != 2:
                raise AssertionError("el modelo resonante no da RC 2")
            if resultado["bezout_sellado"]:
                raise AssertionError("el modelo sin Bezout contiene Bezout")
            if resultado["n_constraints"] != 12:
                raise AssertionError("el modelo resonante no tiene 12 restricciones")
            residuos = resultado["residuos_resonante"]
            if not isinstance(residuos, dict):
                raise AssertionError("falta el testigo resonante")
            if residuos["det_testigo"] != 0:
                raise AssertionError("el testigo resonante no tiene det = 0")
            if residuos["nulidad_L_II"] != 1:
                raise AssertionError("la resonancia no tiene nulidad 1")
            if residuos["nucleo_L_II"] != [1, 1]:
                raise AssertionError("el nucleo de Schur no es (1, 1)")
            if not resultado["resonante_satisface_r1cs"]:
                raise AssertionError("el testigo resonante no satisface el .r1cs")
            if not resultado["alterno_satisface_r1cs"]:
                raise AssertionError("el testigo alterno no satisface el .r1cs")
            if not resultado["frontera_invariante"]:
                raise AssertionError("la frontera no es invariante")
            if not resultado["internos_distintos"]:
                raise AssertionError("el estado interno no es maleable")
        entradas.append({
            "nombre": ("simanzik_whitney_sellada_bn254" if blindada
                       else "simanzik_whitney_resonante_bn254"),
            "descripcion": (
                "dualidad plana de K4 con certificado de Bezout sobre L_II: "
                "Schur no singular y fibra etale" if blindada
                else "dualidad plana de K4 sin Bezout: L_II resonante, "
                     "familia de corrientes fantasma invisibles en los puertos"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_CONDENSACION_SIMANZIK_WHITNEY = {
    "simanzik_whitney_sellada_bn254",
    "simanzik_whitney_resonante_bn254",
}


def construir_tutte_flujos():
    """Casos sellado y forjable de H_ZK_40 sobre BN254."""
    from .r1cs_binario import (auditar_tutte_flujos_r1cs,
                               construir_tutte_flujos_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_flujos_r1cs_bn254(blindada)
        resultado = auditar_tutte_flujos_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if resultado["rango_incidencia"] != 3:
            raise AssertionError("la incidencia de K4 no tiene rango 3")
        if resultado["dimension_ciclos"] != 3:
            raise AssertionError("el espacio de ciclos no tiene dimension 3")
        if not resultado["flujo_sin_ceros"]:
            raise AssertionError("el flujo original tiene un cero")
        if resultado["num_ceros"] != 0:
            raise AssertionError("el flujo original no es nulo en ningun lugar")
        if not resultado["residuos"]["kcl_valida"]:
            raise AssertionError("el flujo original no conserva las KCL")
        if blindada:
            if resultado["clasificacion"] != "flujo_valido_sin_ceros":
                raise AssertionError("el modelo sellado no es un flujo valido")
            if resultado["rc"] != 0 or resultado["hay_forja"]:
                raise AssertionError("el modelo sellado admite una forja")
            if not resultado["bezout_sellado"]:
                raise AssertionError("el modelo sellado no contiene Bezout")
            if not resultado["certificado_bezout"]:
                raise AssertionError("falta el certificado de Bezout")
            if resultado["n_constraints"] != 10:
                raise AssertionError(
                    "el modelo sellado no tiene 10 restricciones")
            if resultado["testigo_forjado"] is not None:
                raise AssertionError(
                    "el modelo sellado sintetizo un testigo forjado")
        else:
            if resultado["clasificacion"] != "vulnerable_flujo_con_ceros":
                raise AssertionError("el modelo sin Bezout no es forjable")
            if resultado["rc"] != 2:
                raise AssertionError("el modelo forjable no da RC 2")
            if resultado["bezout_sellado"]:
                raise AssertionError("el modelo sin Bezout contiene Bezout")
            if resultado["n_constraints"] != 4:
                raise AssertionError(
                    "el modelo forjable no tiene 4 restricciones")
            if not resultado["hay_forja"]:
                raise AssertionError("falta la forja del flujo muerto")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError("el flujo forjado no satisface el .r1cs")
            if not resultado["forjado_reparsea"]:
                raise AssertionError("el .wtns forjado no reparsea")
            residuos = resultado["residuos_forjado"]
            if not isinstance(residuos, dict):
                raise AssertionError("falta el testigo forjado")
            if residuos["flujos"][5] != 0:
                raise AssertionError("la arista f23 no esta muerta")
            if residuos["num_ceros"] != 1:
                raise AssertionError("el flujo forjado no tiene un solo cero")
            if not residuos["kcl_valida"]:
                raise AssertionError("el flujo forjado no conserva las KCL")
        entradas.append({
            "nombre": ("tutte_flujos_sellada_bn254" if blindada
                       else "tutte_flujos_forjable_bn254"),
            "descripcion": (
                "flujo de K4 sin ceros con certificado de Bezout por arista"
                if blindada
                else "flujo de K4 sin Bezout: la arista f23 se puede matar "
                     "conservando las cuatro KCL"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_FLUJOS = {
    "tutte_flujos_sellada_bn254",
    "tutte_flujos_forjable_bn254",
}


def construir_tutte_coloracion():
    """Casos sellado y monocromatico de H_ZK_42 sobre BN254."""
    from .r1cs_binario import (auditar_tutte_coloracion_r1cs,
                               construir_tutte_coloracion_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_coloracion_r1cs_bn254(blindada)
        resultado = auditar_tutte_coloracion_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["coloracion_propia"]:
            raise AssertionError("la coloracion original no es propia")
        if resultado["aristas_monocromaticas"] != 0:
            raise AssertionError("la coloracion original colapsa una arista")
        if resultado["num_colores_distintos"] != 4:
            raise AssertionError("la coloracion original no usa 4 colores")
        if resultado["coloraciones_propias"]["q_5"] != 120:
            raise AssertionError("P_K4(5) no es 120")
        if blindada:
            if resultado["clasificacion"] != "coloracion_propia_valida":
                raise AssertionError(
                    "el modelo sellado no certifica coloracion propia")
            if resultado["rc"] != 0 or resultado["hay_forja"]:
                raise AssertionError("el modelo sellado admite una forja")
            if not resultado["bezout_sellado"]:
                raise AssertionError("el modelo sellado no contiene Bezout")
            if not resultado["certificado_bezout"]:
                raise AssertionError("falta el certificado de coloracion")
            if resultado["n_constraints"] != 6:
                raise AssertionError(
                    "el modelo sellado no tiene 6 restricciones")
            if resultado["n_wires"] != 11:
                raise AssertionError("el modelo sellado no tiene 11 cables")
            if resultado["testigo_forjado"] is not None:
                raise AssertionError(
                    "el modelo sellado sintetizo un testigo forjado")
        else:
            if resultado["clasificacion"] != \
                    "vulnerable_coloracion_monocromatica":
                raise AssertionError(
                    "el modelo sin Bezout no es monocromatico-forjable")
            if resultado["rc"] != 2:
                raise AssertionError("el modelo forjable no da RC 2")
            if resultado["bezout_sellado"]:
                raise AssertionError("el modelo sin inversos contiene Bezout")
            if resultado["n_constraints"] != 1:
                raise AssertionError(
                    "el modelo forjable no tiene 1 restriccion trivial")
            if resultado["n_wires"] != 5:
                raise AssertionError("el modelo forjable no tiene 5 cables")
            if not resultado["hay_forja"]:
                raise AssertionError("falta la forja monocromatica")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError(
                    "la coloracion forjada no satisface el .r1cs")
            if not resultado["forjado_reparsea"]:
                raise AssertionError("el .wtns forjado no reparsea")
            residuos = resultado["residuos_forjado"]
            if not isinstance(residuos, dict):
                raise AssertionError("falta el testigo forjado")
            if residuos["colores"] != [1, 1, 1, 1]:
                raise AssertionError("la forja no es monocromatica")
            if residuos["aristas_monocromaticas"] != 6:
                raise AssertionError("la forja no colapsa las seis aristas")
            if residuos["num_colores_distintos"] != 1:
                raise AssertionError("la forja usa mas de un color")
        entradas.append({
            "nombre": ("tutte_coloracion_sellada_bn254" if blindada
                       else "tutte_coloracion_forjable_bn254"),
            "descripcion": (
                "coloracion propia de K4 con certificado de Bezout por arista"
                if blindada
                else "coloracion de K4 sin inversos: el testigo "
                     "monocromatico (1,1,1,1) satisface el .r1cs con cero "
                     "fallos"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_COLORACION = {
    "tutte_coloracion_sellada_bn254",
    "tutte_coloracion_forjable_bn254",
}


def construir_tutte_conectividad():
    """Casos sellado y fantasma de H_ZK_45 sobre BN254."""
    from .r1cs_binario import (auditar_tutte_conectividad_r1cs,
                               construir_tutte_conectividad_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_conectividad_r1cs_bn254(blindada)
        resultado = auditar_tutte_conectividad_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["booleana"]:
            raise AssertionError("la seleccion original no es booleana")
        if not resultado["balance_valido"]:
            raise AssertionError("el flujo original no conserva el balance")
        if not resultado["soporte_elegido"]:
            raise AssertionError("el flujo original usa aristas no elegidas")
        if not resultado["conectado"]:
            raise AssertionError("la seleccion original no es conexa")
        if blindada:
            if resultado["clasificacion"] != "conectividad_certificada":
                raise AssertionError(
                    "el modelo sellado no certifica conectividad")
            if resultado["rc"] != 0 or resultado["hay_forja"]:
                raise AssertionError("el modelo sellado admite una forja")
            if not resultado["activacion_sellada"]:
                raise AssertionError(
                    "el modelo sellado no contiene la activacion")
            if not resultado["certificado_conectividad"]:
                raise AssertionError("falta el certificado de conectividad")
            if resultado["n_constraints"] != 16:
                raise AssertionError(
                    "el modelo sellado no tiene 16 restricciones")
            if resultado["n_wires"] != 13:
                raise AssertionError("el modelo sellado no tiene 13 cables")
            if resultado["testigo_forjado"] is not None:
                raise AssertionError(
                    "el modelo sellado sintetizo un testigo forjado")
        else:
            if resultado["clasificacion"] != \
                    "vulnerable_conectividad_forjada":
                raise AssertionError(
                    "el modelo sin activacion no es conectividad-forjable")
            if resultado["rc"] != 2:
                raise AssertionError("el modelo forjable no da RC 2")
            if resultado["activacion_sellada"]:
                raise AssertionError(
                    "el modelo sin activacion contiene los sellos")
            if resultado["n_constraints"] != 10:
                raise AssertionError(
                    "el modelo forjable no tiene 10 restricciones")
            if resultado["n_wires"] != 13:
                raise AssertionError("el modelo forjable no tiene 13 cables")
            if not resultado["hay_forja"]:
                raise AssertionError("falta la forja de conectividad")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError(
                    "la conectividad forjada no satisface el .r1cs")
            if not resultado["forjado_reparsea"]:
                raise AssertionError("el .wtns forjado no reparsea")
            if resultado["num_aristas_fantasma"] != 3:
                raise AssertionError("la forja no usa tres aristas fantasma")
            residuos = resultado["residuos_forjado"]
            if not isinstance(residuos, dict):
                raise AssertionError("falta el testigo forjado")
            if any(residuos["seleccion"]):
                raise AssertionError("la forja elige alguna arista")
            if residuos["componentes"] != 4:
                raise AssertionError("la forja no desconecta K4")
            if residuos["conectado"]:
                raise AssertionError("la forja se declara conexa")
        entradas.append({
            "nombre": ("tutte_conectividad_sellada_bn254" if blindada
                       else "tutte_conectividad_forjable_bn254"),
            "descripcion": (
                "conectividad de K4 con activacion (1 - s_e) f_e = 0 por "
                "arista"
                if blindada
                else "conectividad de K4 sin activacion: el subgrafo vacio "
                     "con flujo fantasma satisface el .r1cs y deja cuatro "
                     "componentes"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_CONECTIVIDAD = {
    "tutte_conectividad_sellada_bn254",
    "tutte_conectividad_forjable_bn254",
}


def construir_tutte_flujo_sin_ceros():
    """Casos sellado y forjable de H_ZK_48 sobre BN254."""
    from .r1cs_binario import (
        auditar_tutte_flujo_sin_ceros_r1cs,
        construir_tutte_flujo_sin_ceros_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_flujo_sin_ceros_r1cs_bn254(blindada)
        resultado = auditar_tutte_flujo_sin_ceros_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["booleanos"]:
            raise AssertionError("los bits del flujo no son booleanos")
        if not resultado["kcl_mod4_valido"]:
            raise AssertionError("el flujo original no cierra la KCL mod 4")
        if not resultado["flujos_sin_ceros"]:
            raise AssertionError("el flujo original tiene algun cero")
        if resultado["flujos_originales"] != [1, 2, 1, 3, 2, 1]:
            raise AssertionError("el flujo original no es (1,2,1,3,2,1)")
        if blindada:
            if resultado["clasificacion"] != \
                    "flujo_mod4_sin_ceros_certificado":
                raise AssertionError(
                    "el modelo sellado no certifica el flujo sin ceros")
            if resultado["rc"] != 0 or resultado["hay_forja"]:
                raise AssertionError("el modelo sellado admite una forja")
            if not resultado["sellos_presentes"]:
                raise AssertionError("faltan los seis sellos de no cero")
            if not resultado["certificado_flujo_sin_ceros"]:
                raise AssertionError("falta el certificado de flujo")
            if resultado["n_constraints"] != 38:
                raise AssertionError(
                    "el modelo sellado no tiene 38 restricciones")
            if resultado["n_wires"] != 29:
                raise AssertionError("el modelo sellado no tiene 29 cables")
            if resultado["testigo_forjado"] is not None:
                raise AssertionError(
                    "el modelo sellado sintetizo un testigo forjado")
        else:
            if resultado["clasificacion"] != \
                    "vulnerable_flujo_mod4_con_ceros":
                raise AssertionError(
                    "el modelo sin sellos no es flujo-forjable")
            if resultado["rc"] != 2:
                raise AssertionError("el modelo forjable no da RC 2")
            if resultado["sellos_presentes"]:
                raise AssertionError(
                    "el modelo sin sellos contiene los sellos")
            if resultado["n_constraints"] != 32:
                raise AssertionError(
                    "el modelo forjable no tiene 32 restricciones")
            if resultado["n_wires"] != 29:
                raise AssertionError("el modelo forjable no tiene 29 cables")
            if not resultado["hay_forja"]:
                raise AssertionError("falta la forja del flujo nulo")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError(
                    "el flujo nulo no satisface el .r1cs sin sellos")
            if not resultado["forjado_reparsea"]:
                raise AssertionError("el .wtns forjado no reparsea")
            if resultado["num_flujos_cero"] != 6:
                raise AssertionError("la forja no anula los seis flujos")
            residuos = resultado["residuos_forjado"]
            if not isinstance(residuos, dict):
                raise AssertionError("falta el testigo forjado")
            if residuos["flujos"] != [0, 0, 0, 0, 0, 0]:
                raise AssertionError("la forja no usa el flujo nulo")
            if not residuos["kcl_mod4_valido"]:
                raise AssertionError("la forja no cierra las KCL mod 4")
            if residuos["flujos_sin_ceros"]:
                raise AssertionError("la forja se declara sin ceros")
        entradas.append({
            "nombre": ("tutte_flujo_sin_ceros_sellada_bn254" if blindada
                       else "tutte_flujo_sin_ceros_forjable_bn254"),
            "descripcion": (
                "flujo mod 4 de K4 sin ceros con sellos "
                "(1 - f_e0)(1 - f_e1) = 0 por arista"
                if blindada
                else "flujo mod 4 de K4 sin sellos: el flujo nulo f = 0 "
                     "satisface el .r1cs con seis ceros"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_FLUJO_SIN_CEROS = {
    "tutte_flujo_sin_ceros_sellada_bn254",
    "tutte_flujo_sin_ceros_forjable_bn254",
}


def construir_tutte_dag_aciclico():
    """Casos sellado y forjable de H_ZK_51 sobre BN254."""
    from .r1cs_binario import (
        auditar_tutte_dag_aciclico_r1cs,
        construir_tutte_dag_aciclico_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_dag_aciclico_r1cs_bn254(blindada)
        resultado = auditar_tutte_dag_aciclico_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["booleanos_o_u"]:
            raise AssertionError(
                "los bits de orientacion y potencial no son booleanos")
        if not resultado["monotonia_valida"]:
            raise AssertionError("el testigo original no respeta la monotonia")
        if not resultado["orientacion_aciclica"]:
            raise AssertionError("la orientacion original tiene un ciclo")
        if resultado["orientaciones_originales"] != [1, 1, 1, 1, 1, 1]:
            raise AssertionError("la orientacion original no es total")
        if resultado["potenciales_originales"] != [0, 1, 2, 3]:
            raise AssertionError("los potenciales no son (0, 1, 2, 3)")
        if resultado["holguras_originales"] != [0, 1, 2, 0, 1, 0]:
            raise AssertionError("las holguras no son (0, 1, 2, 0, 1, 0)")
        if resultado["orientaciones_aciclicas"] != 24:
            raise AssertionError("K4 no tiene 24 orientaciones aciclicas")
        if resultado["tutte_k4_2_0"] != 24:
            raise AssertionError("T_K4(2, 0) no vale 24")
        if not resultado["orientaciones_iguales_tutte"]:
            raise AssertionError("el conteo no coincide con T_K4(2, 0)")
        if blindada:
            if resultado["clasificacion"] != "dag_aciclico_certificado":
                raise AssertionError(
                    "el modelo sellado no certifica la aciclicidad")
            if resultado["rc"] != 0 or resultado["hay_forja"]:
                raise AssertionError("el modelo sellado admite una forja")
            if not resultado["sellos_presentes"]:
                raise AssertionError("faltan los doce sellos booleanos")
            if not resultado["certificado_dag_aciclico"]:
                raise AssertionError("falta el certificado de aciclicidad")
            if resultado["n_constraints"] != 32:
                raise AssertionError(
                    "el modelo sellado no tiene 32 restricciones")
            if resultado["n_wires"] != 27:
                raise AssertionError(
                    "el modelo sellado no tiene 27 cables")
            if resultado["testigo_forjado"] is not None:
                raise AssertionError(
                    "el modelo sellado sintetizo un testigo forjado")
        else:
            if resultado["clasificacion"] != "vulnerable_dag_con_ciclo":
                raise AssertionError(
                    "el modelo sin sellos no es ciclo-forjable")
            if resultado["rc"] != 2:
                raise AssertionError("el modelo forjable no da RC 2")
            if resultado["sellos_presentes"]:
                raise AssertionError(
                    "el modelo sin sellos contiene los sellos")
            if resultado["n_constraints"] != 20:
                raise AssertionError(
                    "el modelo forjable no tiene 20 restricciones")
            if resultado["n_wires"] != 27:
                raise AssertionError(
                    "el modelo forjable no tiene 27 cables")
            if not resultado["hay_forja"]:
                raise AssertionError("falta la forja del ciclo")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError(
                    "el ciclo no satisface el .r1cs sin sellos")
            if not resultado["forjado_reparsea"]:
                raise AssertionError("el .wtns forjado no reparsea")
            if resultado["num_holguras_negativas"] != 6:
                raise AssertionError(
                    "la forja no usa seis holguras negativas")
            residuos = resultado["residuos_forjado"]
            if not isinstance(residuos, dict):
                raise AssertionError("falta el testigo forjado")
            if residuos["orientaciones"] != [1, 0, 1, 1, 1, 1]:
                raise AssertionError("la forja no usa el ciclo 0 -> 1 -> 2")
            if residuos["potenciales"] != [0, 0, 0, 0]:
                raise AssertionError("la forja no anula los potenciales")
            if residuos["orientacion_aciclica"]:
                raise AssertionError("la forja se declara aciclica")
        entradas.append({
            "nombre": ("tutte_dag_aciclico_sellada_bn254" if blindada
                       else "tutte_dag_aciclico_forjable_bn254"),
            "descripcion": (
                "orientaciones aciclicas de K4 con sellos booleanos sobre "
                "las holguras d"
                if blindada
                else "orientaciones aciclicas de K4 sin sellos: el ciclo "
                     "0 -> 1 -> 2 -> 0 satisface el .r1cs con d = -1"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_DAG_ACICLICO = {
    "tutte_dag_aciclico_sellada_bn254",
    "tutte_dag_aciclico_forjable_bn254",
}


def construir_tutte_bipolar():
    """Casos certificado y sub-restringido de H_ZK_54 sobre BN254."""
    from .r1cs_binario import (
        auditar_tutte_bipolar_r1cs,
        construir_tutte_bipolar_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_bipolar_r1cs_bn254(blindada)
        resultado = auditar_tutte_bipolar_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["booleanos_o_u"]:
            raise AssertionError(
                "los bits de orientacion y potencial no son booleanos")
        if not resultado["booleanos_d"]:
            raise AssertionError("los bits de holgura no son booleanos")
        if not resultado["monotonia_valida"]:
            raise AssertionError("el testigo original no respeta la monotonia")
        if not resultado["orientacion_aciclica"]:
            raise AssertionError("la orientacion original tiene un ciclo")
        if resultado["orientaciones_originales"] != (
                [1, 1, 1, 1, 1, 1] if blindada
                else [1, 1, 1, 1, 1, 0]):
            raise AssertionError("la orientacion original no es la canonica")
        if resultado["potenciales_originales"] != (
                [0, 1, 2, 3] if blindada else [0, 1, 3, 2]):
            raise AssertionError("los potenciales no son los canonicos")
        if resultado["holguras_originales"] != (
                [0, 1, 2, 0, 1, 0] if blindada
                else [0, 2, 1, 1, 0, 0]):
            raise AssertionError("las holguras no son las canonicas")
        if resultado["orientaciones_bipolares_0_3"] != 2:
            raise AssertionError("K4 no tiene 2 bipolares (0, 3)")
        if resultado["beta_k4"] != 2:
            raise AssertionError("beta(K4) no vale 2")
        if not resultado["bipolares_iguales_beta"]:
            raise AssertionError("el conteo no coincide con beta(K4)")
        if not resultado["compuertas_no_excluyen_bipolares"]:
            raise AssertionError("las compuertas excluyen una bipolar")
        if blindada:
            if resultado["clasificacion"] != "bipolar_certificado":
                raise AssertionError(
                    "el modelo blindado no certifica la bipolaridad")
            if resultado["rc"] != 0 or resultado["hay_forja"]:
                raise AssertionError("el modelo blindado admite una forja")
            if not resultado["sellos_d_presentes"]:
                raise AssertionError("faltan los doce sellos de holgura")
            if not resultado["anclas_presentes"]:
                raise AssertionError("falta el ancla u_0 = 0")
            if not resultado["compuertas_presentes"]:
                raise AssertionError("faltan las compuertas de no-bloqueo")
            if not resultado["certificado_bipolar"]:
                raise AssertionError("falta el certificado bipolar")
            if resultado["n_constraints"] != 42:
                raise AssertionError(
                    "el modelo blindado no tiene 42 restricciones")
            if resultado["n_wires"] != 31:
                raise AssertionError(
                    "el modelo blindado no tiene 31 cables")
            if resultado["testigo_forjado"] is not None:
                raise AssertionError(
                    "el modelo blindado sintetizo un testigo forjado")
        else:
            if resultado["clasificacion"] != (
                    "vulnerable_bipolar_sin_bloqueo"):
                raise AssertionError(
                    "el modelo sub-restringido no es sumidero-muerto")
            if resultado["rc"] != 2:
                raise AssertionError("el modelo forjable no da RC 2")
            if resultado["compuertas_presentes"]:
                raise AssertionError(
                    "el modelo sub-restringido contiene las compuertas")
            if resultado["n_constraints"] != 34:
                raise AssertionError(
                    "el modelo forjable no tiene 34 restricciones")
            if resultado["n_wires"] != 31:
                raise AssertionError(
                    "el modelo forjable no tiene 31 cables")
            if resultado["bipolar_0_3"]:
                raise AssertionError(
                    "el sumidero muerto se declara bipolar (0, 3)")
            if resultado["fuentes"] != [0] or resultado["sumideros"] != [2]:
                raise AssertionError(
                    "el sumidero muerto no deja la fuente 0 y el sumidero 2")
            if not resultado["hay_forja"]:
                raise AssertionError("falta la forja del sumidero muerto")
            if not resultado["forjado_satisface_r1cs"]:
                raise AssertionError(
                    "el sumidero muerto no satisface el .r1cs")
            if not resultado["forjado_reparsea"]:
                raise AssertionError("el .wtns forjado no reparsea")
            residuos = resultado["residuos_forjado"]
            if not isinstance(residuos, dict):
                raise AssertionError("falta el testigo forjado")
            if residuos["orientaciones"] != [1, 1, 1, 1, 1, 0]:
                raise AssertionError(
                    "la forja no usa la orientacion del sumidero muerto")
            if residuos["potenciales"] != [0, 1, 3, 2]:
                raise AssertionError(
                    "la forja no usa los potenciales (0, 1, 3, 2)")
        entradas.append({
            "nombre": ("tutte_bipolar_sellada_bn254" if blindada
                       else "tutte_bipolar_forjable_bn254"),
            "descripcion": (
                "orientaciones bipolares (0, 3) de K4 con sellos de "
                "holgura, ancla u_0 = 0 y compuertas de no-bloqueo"
                if blindada
                else "orientaciones bipolares de K4 sin compuertas: el "
                     "sumidero muerto o = (1,1,1,1,1,0) con "
                     "u = (0,1,3,2) satisface el .r1cs"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_BIPOLAR = {
    "tutte_bipolar_sellada_bn254",
    "tutte_bipolar_forjable_bn254",
}


def construir_tutte_calibre():
    """Casos rigido y maleable de H_ZK_57 sobre BN254."""
    from .r1cs_binario import (
        auditar_tutte_calibre_r1cs,
        construir_tutte_calibre_maleabilidad_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_calibre_maleabilidad_r1cs_bn254(blindada)
        resultado = auditar_tutte_calibre_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["booleanos_o_u"]:
            raise AssertionError(
                "los bits de orientacion y potencial no son booleanos")
        if not resultado["booleanos_d"]:
            raise AssertionError("los bits de holgura no son booleanos")
        if not resultado["booleanos_delta"]:
            raise AssertionError("los bits de calibre no son booleanos")
        if not resultado["monotonia_valida"]:
            raise AssertionError("el testigo original no respeta la monotonia")
        if not resultado["orientacion_aciclica"]:
            raise AssertionError("la orientacion original tiene un ciclo")
        if not resultado["bipolar_0_3"]:
            raise AssertionError("la orientacion no es bipolar (0, 3)")
        if blindada:
            if resultado["clasificacion"] != "calibre_certificado":
                raise AssertionError("el modelo rigido no certifica el calibre")
            if resultado["rc"] != 0:
                raise AssertionError("el modelo rigido no da RC 0")
            if not resultado["calibre_presente"]:
                raise AssertionError("falta la compuerta de calibre")
            if not resultado["calibre_valido"]:
                raise AssertionError("el testigo canonico no fija el calibre")
            if resultado["n_wires"] != 33:
                raise AssertionError("el modelo rigido no tiene 33 cables")
            if resultado["n_constraints"] != 45:
                raise AssertionError(
                    "el modelo rigido no tiene 45 restricciones")
            if resultado["n_modelos"] != 1:
                raise AssertionError("el modelo rigido no es unico")
            if resultado["orientaciones_originales"] != [1] * 6:
                raise AssertionError(
                    "el modelo rigido no usa la orientacion canonica")
            if resultado["potenciales_originales"] != [0, 1, 2, 3]:
                raise AssertionError(
                    "el modelo rigido no usa los potenciales canonicos")
            if resultado["deltas_originales"] != [0, 0]:
                raise AssertionError(
                    "el modelo rigido no usa delta = (0, 0)")
        else:
            if resultado["clasificacion"] != (
                    "vulnerable_calibre_maleable"):
                raise AssertionError(
                    "el modelo maleable no se clasifica como tal")
            if resultado["familia_falla"] != "calibre_maleable":
                raise AssertionError("la familia de falla no es maleable")
            if resultado["rc"] != 2:
                raise AssertionError("el modelo maleable no da RC 2")
            if resultado["calibre_presente"]:
                raise AssertionError(
                    "el modelo maleable contiene la compuerta de calibre")
            if resultado["n_wires"] != 33:
                raise AssertionError("el modelo maleable no tiene 33 cables")
            if resultado["n_constraints"] != 42:
                raise AssertionError(
                    "el modelo maleable no tiene 42 restricciones")
            if resultado["n_modelos"] != 2:
                raise AssertionError("el modelo maleable no admite dos modelos")
            if resultado["orientaciones_originales"] != (
                    [1, 1, 1, 0, 1, 1]):
                raise AssertionError(
                    "el modelo maleable no usa la orientacion permutada")
            if resultado["potenciales_originales"] != [0, 2, 1, 3]:
                raise AssertionError(
                    "el modelo maleable no usa los potenciales permutados")
        entradas.append({
            "nombre": ("tutte_calibre_sellada_bn254" if blindada
                       else "tutte_calibre_maleable_bn254"),
            "descripcion": (
                "fijacion de calibre u_2 - u_1 = 1 + delta0 + 2 delta1 "
                "sobre las orientaciones bipolares de K4"
                if blindada
                else "orientaciones bipolares de K4 sin la fila de calibre: "
                     "el testigo permutado o = (1,1,1,0,1,1) con "
                     "u = (0,2,1,3) satisface el .r1cs"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_CALIBRE = {
    "tutte_calibre_sellada_bn254",
    "tutte_calibre_maleable_bn254",
}


def construir_tutte_flujo_v4():
    """Casos blindado y cero permitido de H_ZK_60 sobre BN254."""
    from .r1cs_binario import (auditar_tutte_flujo_v4_r1cs,
                               construir_tutte_flujo_v4_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_flujo_v4_r1cs_bn254(blindada)
        resultado = auditar_tutte_flujo_v4_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if not resultado["booleanos"]:
            raise AssertionError("los bits del flujo V4 no son booleanos")
        if not resultado["paridad_valida"]:
            raise AssertionError("el flujo V4 original no cierra la paridad")
        if not resultado["flujos_sin_ceros"]:
            raise AssertionError("el flujo V4 original tiene algun cero")
        if resultado["n_wires"] != 21:
            raise AssertionError("el flujo V4 no tiene 21 cables")
        if blindada:
            if resultado["clasificacion"] != (
                    "flujo_v4_sin_ceros_certificado"):
                raise AssertionError("el flujo V4 blindado no certifica")
            if resultado["rc"] != 0:
                raise AssertionError("el flujo V4 blindado no da RC 0")
            if not resultado["compuertas_presentes"]:
                raise AssertionError("faltan compuertas no cero")
            if resultado["n_constraints"] != 34:
                raise AssertionError(
                    "el flujo V4 blindado no tiene 34 restricciones")
            if resultado["n_modelos"] != 6:
                raise AssertionError("el flujo V4 blindado no tiene 6 modelos")
            if resultado["hay_forja"]:
                raise AssertionError("el flujo V4 blindado admite forja")
            if resultado["num_flujos_cero"] != 0:
                raise AssertionError("la forja del flujo V4 tiene ceros")
        else:
            if resultado["clasificacion"] != (
                    "vulnerable_flujo_v4_cero_permitido"):
                raise AssertionError(
                    "el flujo V4 cero permitido no se clasifica como tal")
            if resultado["rc"] != 2:
                raise AssertionError("el flujo V4 cero permitido no da RC 2")
            if resultado["compuertas_presentes"]:
                raise AssertionError(
                    "el flujo V4 cero permitido contiene la compuerta de e5")
            if resultado["n_constraints"] != 33:
                raise AssertionError(
                    "el flujo V4 cero permitido no tiene 33 restricciones")
            if resultado["n_modelos"] != 12:
                raise AssertionError(
                    "el flujo V4 cero permitido no admite 12 modelos")
            if not resultado["hay_forja"]:
                raise AssertionError("falta la forja con e5 = 0")
            if resultado["num_flujos_cero"] < 1:
                raise AssertionError("la forja no anula ninguna arista")
        entradas.append({
            "nombre": ("tutte_flujo_v4_blindado_bn254" if blindada
                       else "tutte_flujo_v4_cero_permitido_bn254"),
            "descripcion": (
                "flujo sin ceros sobre V4 = Z2 x Z2 en K4 con las seis "
                "compuertas x_e y_e = x_e + y_e - 1"
                if blindada
                else "flujo sobre V4 de K4 sin la compuerta de e5 = (2,3): "
                     "el flujo con e5 = (0,0) satisface las 33 restricciones "
                     "restantes"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_FLUJO_V4 = {
    "tutte_flujo_v4_blindado_bn254",
    "tutte_flujo_v4_cero_permitido_bn254",
}


def construir_tutte_ciclos_f2():
    """Casos blindado y sub-restringido de H_ZK_63 sobre BN254."""
    from .r1cs_binario import (auditar_tutte_ciclos_f2_r1cs,
                               construir_tutte_ciclos_f2_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_ciclos_f2_r1cs_bn254(blindada)
        resultado = auditar_tutte_ciclos_f2_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if resultado["n_wires"] != 11:
            raise AssertionError("los ciclos F2 no tienen 11 cables")
        if not resultado["paridad_valida"]:
            raise AssertionError("el testigo de ciclos F2 no cierra paridad")
        if not resultado["en_kernel_f2"]:
            raise AssertionError("el testigo de ciclos F2 no es euleriano")
        if blindada:
            if resultado["clasificacion"] != "ciclos_f2_certificado":
                raise AssertionError("los ciclos F2 blindados no certifican")
            if resultado["rc"] != 0:
                raise AssertionError("los ciclos F2 blindados no dan RC 0")
            if not resultado["booleanas_completas"]:
                raise AssertionError("faltan booleanas en ciclos F2")
            if resultado["n_constraints"] != 14:
                raise AssertionError(
                    "los ciclos F2 blindados no tienen 14 restricciones")
            if resultado["n_modelos"] != 8:
                raise AssertionError(
                    "los ciclos F2 blindados no admiten 8 modelos")
            if resultado["rango_jacobiano_fp"] != 10:
                raise AssertionError(
                    "el rango jacobiano de ciclos F2 no es 10")
            if resultado["grados_libertad_locales"] != 0:
                raise AssertionError("los ciclos F2 blindados no son rigidos")
            if resultado["hay_forja"]:
                raise AssertionError("los ciclos F2 blindados admiten forja")
        else:
            if resultado["clasificacion"] != (
                    "vulnerable_ciclos_f2_continuo"):
                raise AssertionError(
                    "los ciclos F2 sub-restringidos no se clasifican")
            if resultado["rc"] != 2:
                raise AssertionError(
                    "los ciclos F2 sub-restringidos no dan RC 2")
            if resultado["booleanas_completas"]:
                raise AssertionError(
                    "los ciclos F2 sub-restringidos tienen todas las booleanas")
            if resultado["n_constraints"] != 11:
                raise AssertionError(
                    "los ciclos F2 sub-restringidos no tienen 11 restricciones")
            if resultado["rango_jacobiano_fp"] != 9:
                raise AssertionError(
                    "el rango jacobiano sub-restringido no es 9")
            if resultado["grados_libertad_locales"] != 1:
                raise AssertionError(
                    "el grado de libertad continuo no es 1")
            if not resultado["hay_forja"]:
                raise AssertionError("falta el testigo continuo forjado")
            if resultado["booleanos"]:
                raise AssertionError(
                    "el testigo sub-restringido deberia ser no binario")
        entradas.append({
            "nombre": ("tutte_ciclos_f2_blindado_bn254" if blindada
                       else "tutte_ciclos_f2_subrestringido_bn254"),
            "descripcion": (
                "pertenencia al espacio de ciclos F2 de K4: 4 filas de "
                "conservacion de paridad, z_e y c_v booleanos, 8 modelos y "
                "jacobiana de rango 10"
                if blindada
                else "espacio de ciclos F2 de K4 sin las booleanas de z5, "
                     "c2 y c3: la familia z = (0,0,0,0,0,2t), "
                     "c = (0,0,t,t) satisface 11 restricciones y colapsa "
                     "el rango jacobiano a 9"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_CICLOS_F2 = {
    "tutte_ciclos_f2_blindado_bn254",
    "tutte_ciclos_f2_subrestringido_bn254",
}


def construir_tutte_biciclos_f2():
    """Casos blindado y sub-restringido de H_ZK_66 sobre BN254."""
    from .r1cs_binario import (auditar_tutte_biciclos_f2_r1cs,
                               construir_tutte_biciclos_f2_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_biciclos_f2_r1cs_bn254(blindada)
        resultado = auditar_tutte_biciclos_f2_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if resultado["n_wires"] != 14:
            raise AssertionError("los biciclos F2 no tienen 14 cables")
        if not resultado["paridad_valida"]:
            raise AssertionError("el testigo de biciclos F2 no cierra paridad")
        if not resultado["en_kernel_f2"]:
            raise AssertionError("el testigo de biciclos F2 no es euleriano")
        if blindada:
            if resultado["clasificacion"] != "biciclos_f2_certificado":
                raise AssertionError("los biciclos F2 blindados no certifican")
            if resultado["rc"] != 0:
                raise AssertionError("los biciclos F2 blindados no dan RC 0")
            if not resultado["booleanas_completas"]:
                raise AssertionError("faltan booleanas en biciclos F2")
            if not resultado["compuerta_t1"]:
                raise AssertionError("falta la compuerta del triangulo T1")
            if not resultado["en_biciclos"]:
                raise AssertionError(
                    "el testigo blindado no pertenece a B(K4)")
            if resultado["n_constraints"] != 20:
                raise AssertionError(
                    "los biciclos F2 blindados no tienen 20 restricciones")
            if resultado["n_modelos"] != 4:
                raise AssertionError(
                    "los biciclos F2 blindados no admiten 4 modelos")
            if resultado["rango_jacobiano_fp"] != 13:
                raise AssertionError(
                    "el rango jacobiano de biciclos F2 no es 13")
            if resultado["grados_libertad_locales"] != 0:
                raise AssertionError("los biciclos F2 blindados no son rigidos")
            if resultado["hay_forja"]:
                raise AssertionError("los biciclos F2 blindados admiten forja")
        else:
            if resultado["clasificacion"] != (
                    "vulnerable_biciclos_f2_continuo"):
                raise AssertionError(
                    "los biciclos F2 sub-restringidos no se clasifican")
            if resultado["rc"] != 2:
                raise AssertionError(
                    "los biciclos F2 sub-restringidos no dan RC 2")
            if resultado["booleanas_completas"]:
                raise AssertionError(
                    "los biciclos F2 sub-restringidos tienen todas las booleanas")
            if resultado["compuerta_t1"]:
                raise AssertionError(
                    "los biciclos F2 sub-restringidos conservan T1")
            if resultado["n_constraints"] != 18:
                raise AssertionError(
                    "los biciclos F2 sub-restringidos no tienen 18 restricciones")
            if resultado["n_modelos_binarios"] != 8:
                raise AssertionError(
                    "los biciclos F2 sub-restringidos no admiten 8 ciclos")
            if resultado["rango_jacobiano_fp"] != 12:
                raise AssertionError(
                    "el rango jacobiano sub-restringido no es 12")
            if resultado["grados_libertad_locales"] != 1:
                raise AssertionError(
                    "el grado de libertad continuo no es 1")
            if not resultado["hay_forja"]:
                raise AssertionError("falta el testigo continuo forjado")
            if resultado["booleanos"]:
                raise AssertionError(
                    "el testigo sub-restringido deberia ser no binario")
            if resultado["en_biciclos"]:
                raise AssertionError(
                    "el testigo forjado no deberia ser un biciclo")
        entradas.append({
            "nombre": ("tutte_biciclos_f2_blindado_bn254" if blindada
                       else "tutte_biciclos_f2_subrestringido_bn254"),
            "descripcion": (
                "espacio biciclico B(K4) = C(K4) interseccion Z(K4) en "
                "R1CS: 4 paridades, 13 booleanas y compuertas de corte y "
                "del triangulo T1; 4 modelos, jacobiana de rango 13"
                if blindada
                else "espacio de ciclos C(K4) sin la compuerta de T1 ni la "
                     "booleana de q2: vuelven los 8 ciclos, el triangulo "
                     "T1 se admite con q2 = 2 y el rango jacobiano cae a 12"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_BICICLOS_F2 = {
    "tutte_biciclos_f2_blindado_bn254",
    "tutte_biciclos_f2_subrestringido_bn254",
}


def construir_tutte_aciclico_k4_r1cs():
    """Casos blindado y con ciclo de H_ZK_69 sobre BN254."""
    from .r1cs_binario import (auditar_tutte_aciclico_k4_r1cs,
                               construir_tutte_aciclico_k4_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_tutte_aciclico_k4_r1cs_bn254(blindada)
        resultado = auditar_tutte_aciclico_k4_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if resultado["n_wires"] != 7:
            raise AssertionError(
                "las orientaciones aciclicas no tienen 7 cables")
        if resultado["rango_jacobiano_fp"] != 6:
            raise AssertionError(
                "el rango jacobiano de orientaciones aciclicas no es 6")
        if resultado["grados_libertad_locales"] != 0:
            raise AssertionError(
                "las orientaciones aciclicas no son rigidas")
        if blindada:
            if resultado["clasificacion"] != "aciclico_k4_certificado":
                raise AssertionError(
                    "las orientaciones aciclicas blindadas no certifican")
            if resultado["rc"] != 0:
                raise AssertionError(
                    "las orientaciones aciclicas blindadas no dan RC 0")
            if not resultado["booleanas_completas"]:
                raise AssertionError(
                    "faltan booleanas en orientaciones aciclicas")
            if not resultado["compuerta_t3"]:
                raise AssertionError(
                    "falta la compuerta del cuarto triangulo")
            if not resultado["aciclico"]:
                raise AssertionError(
                    "el testigo blindado no es una orientacion aciclica")
            if resultado["n_constraints"] != 10:
                raise AssertionError(
                    "las orientaciones aciclicas blindadas no tienen 10 "
                    "restricciones")
            if resultado["n_modelos"] != 24:
                raise AssertionError(
                    "las orientaciones aciclicas blindadas no admiten 24 "
                    "modelos")
            if resultado["hay_forja"]:
                raise AssertionError(
                    "las orientaciones aciclicas blindadas admiten forja")
        else:
            if resultado["clasificacion"] != (
                    "vulnerable_aciclico_k4_con_ciclo"):
                raise AssertionError(
                    "las orientaciones con ciclo no se clasifican")
            if resultado["rc"] != 2:
                raise AssertionError(
                    "las orientaciones con ciclo no dan RC 2")
            if not resultado["booleanas_completas"]:
                raise AssertionError(
                    "las orientaciones con ciclo pierden booleanas")
            if resultado["compuerta_t3"]:
                raise AssertionError(
                    "las orientaciones con ciclo conservan el cuarto "
                    "triangulo")
            if resultado["n_constraints"] != 9:
                raise AssertionError(
                    "las orientaciones con ciclo no tienen 9 restricciones")
            if resultado["n_modelos_binarios"] != 28:
                raise AssertionError(
                    "las orientaciones con ciclo no admiten 28 modelos")
            if resultado["aciclico"]:
                raise AssertionError(
                    "el testigo forjado no deberia ser aciclico")
            if not resultado["hay_forja"]:
                raise AssertionError(
                    "falta el testigo forjado con ciclo")
        entradas.append({
            "nombre": ("tutte_aciclico_k4_blindado_bn254" if blindada
                       else "tutte_aciclico_k4_con_ciclo_bn254"),
            "descripcion": (
                "orientaciones aciclicas de K4 en R1CS: seis booleanas y "
                "cuatro compuertas de triangulo; 24 modelos, jacobiana de "
                "rango 6 y redundancia 4"
                if blindada
                else "orientaciones de K4 sin la compuerta del cuarto "
                     "triangulo: 28 modelos, cuatro ciclos admitidos, "
                     "jacobiana de rango 6 y redundancia 3"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_TUTTE_ACICLICO_K4_R1CS = {
    "tutte_aciclico_k4_blindado_bn254",
    "tutte_aciclico_k4_con_ciclo_bn254",
}


def construir_laplaciano_k4_r1cs():
    """Casos blindado y sin calibre de H_ZK_72 sobre BN254."""
    from .r1cs_binario import (auditar_laplaciano_k4_r1cs,
                               construir_laplaciano_k4_r1cs_bn254)

    entradas = []
    for blindada in (True, False):
        modulo = construir_laplaciano_k4_r1cs_bn254(blindada)
        resultado = auditar_laplaciano_k4_r1cs(
            bytes.fromhex(modulo["r1cs_hex"]),
            modulo["sym"].encode("utf-8"),
            bytes.fromhex(modulo["wtns_hex"]))
        if resultado["n_wires"] != 5:
            raise AssertionError("el laplaciano no tiene 5 cables")
        if resultado["orden_jacobiano"] != 16:
            raise AssertionError("el jacobiano de K4 no tiene orden 16")
        if resultado["factores_invariantes"] != [1, 4, 4]:
            raise AssertionError("la SNF del laplaciano de K4 no es canonica")
        if resultado["torsion"] != "Z/4 + Z/4":
            raise AssertionError("la torsion del laplaciano no es canonica")
        if not resultado["conservacion"]:
            raise AssertionError("el testigo del laplaciano no conserva")
        if blindada:
            if resultado["clasificacion"] != "laplaciano_k4_certificado":
                raise AssertionError("el laplaciano blindado no certifica")
            if resultado["rc"] != 0:
                raise AssertionError("el laplaciano blindado no da RC 0")
            if not resultado["calibre"] or not resultado["calibre_valido"]:
                raise AssertionError("el laplaciano blindado pierde el calibre")
            if resultado["n_constraints"] != 5:
                raise AssertionError(
                    "el laplaciano blindado no tiene 5 restricciones")
            if resultado["grados_libertad_locales"] != 0:
                raise AssertionError("el laplaciano blindado no es rigido")
            if resultado["n_modelos"] != 1:
                raise AssertionError("el laplaciano blindado no tiene un solo"
                                     " modelo")
            if not resultado["preimagen_entera"]:
                raise AssertionError("el flujo blindado deberia ser entero")
            if resultado["falso_positivo_modular"]:
                raise AssertionError("el laplaciano blindado no puede ser un"
                                     " falso positivo")
        else:
            if resultado["clasificacion"] != (
                    "vulnerable_falso_positivo_modular"):
                raise AssertionError("el laplaciano sin calibre no se "
                                     "clasifica")
            if resultado["rc"] != 2:
                raise AssertionError("el laplaciano sin calibre no da RC 2")
            if resultado["calibre"]:
                raise AssertionError("el laplaciano sin calibre conserva el "
                                     "calibre")
            if resultado["n_constraints"] != 4:
                raise AssertionError(
                    "el laplaciano sin calibre no tiene 4 restricciones")
            if resultado["grados_libertad_locales"] != 1:
                raise AssertionError(
                    "el laplaciano sin calibre no tiene dof 1")
            if resultado["preimagen_entera"]:
                raise AssertionError(
                    "la inyeccion forjada no deberia ser entera")
            if not resultado["falso_positivo_modular"]:
                raise AssertionError("falta el falso positivo modular")
        entradas.append({
            "nombre": ("laplaciano_k4_blindado_bn254" if blindada
                       else "laplaciano_k4_sin_calibre_bn254"),
            "descripcion": (
                "laplaciano de K4 con calibre: cinco cables, cinco "
                "restricciones, rango 4, dof 0, un solo modelo y flujo "
                "entero (Z/4 + Z/4 de torsion)"
                if blindada
                else "laplaciano de K4 sin calibre y con la inyeccion "
                     "e0 - e1: cuatro restricciones, rango 3, dof 1 y un "
                     "testigo modular (1/4, -1/4, 0, 0) sin preimagen "
                     "entera (falso positivo modular)"),
            "blindada": blindada,
            "modulo": {
                "r1cs_hex": modulo["r1cs_hex"],
                "sym": modulo["sym"],
                "wtns_hex": modulo["wtns_hex"],
            },
            "resultado": resultado,
            "verificado": True,
        })
    return entradas


NOMBRES_LAPLACIANO_K4_R1CS = {
    "laplaciano_k4_blindado_bn254",
    "laplaciano_k4_sin_calibre_bn254",
}
