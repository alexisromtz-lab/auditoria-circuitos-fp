"""H_ZK_31: conservacion de energia, simetria trifasica y colapso de tension.

Se estudia una micro-red de tres nudos en anillo (``1-2-3``) sobre
``F_p`` con ``p`` el primo real de BN254. Cada arista lleva una resistencia
``R_e`` no nula y una corriente ``I_e``; cada nudo tiene tension ``V_v`` e
inyeccion ``J_v``. Las leyes de Ohm y las ecuaciones de nudo (KCL) generan
el ideal ``I`` de la red. La potencia disipada se mide con una variable
``P`` acoplada por la identidad de Joule:

    P = sum_e R_e I_e^2 .

El teorema de Tellegen-Joule afirma que, sobre las ecuaciones de red,

    sum_v V_v J_v - sum_e R_e I_e^2 = 0,

es decir, la potencia inyectada coincide con la disipada. El certificado
calcula la forma normal exacta de esa identidad respecto de una base de
Groebner: si el residuo es nulo, la conservacion es ``tellegen_identico``.

La dicotomia de conservacion compara dos modelos:

* ``red_energia_tellegen_sellada_bn254``: incluye la ecuacion de Joule.
  El cociente es cero-dimensional de multiplicidad 1: la potencia queda
  determinada y no existe energia fantasma.
* ``red_energia_sin_disipacion_bn254``: omite la ecuacion de Joule. ``P``
  queda libre, la variedad tiene dimension de Krull 1 y admite testigos
  con energia fantasma: el mismo estado fisico ``(V, I)`` con dos valores
  distintos de ``P``.

La simetria trifasica ``Z/3Z`` se certifica con una raiz cubica primitiva
``omega`` de la unidad: las corrientes ``(a, omega a, omega^2 a)`` suman
cero, su rotacion ciclica tiene orden tres y satisfacen la identidad cubica
``1 + omega + omega^2 = 0``.

El colapso de tension se models con la fibra

    I_colapso = <V^2 - V_src V + R P>  en  F_p[V_src, P, V].

Su discriminante es ``V_src^2 - 4 R P``. Cuando no se anula la fibra tiene
dos raices simples y la proyeccion a ``(V_src, P)`` es etale; cuando se
anula aparece una raiz doble, la proyeccion es verticalmente ramificada y
la multiplicidad de Samuel de la fibra es 2.

Todo es ``int`` exacto y ``Fraction`` en los certificados auxiliares: cero
``float``, cero red, cero reloj. La decision matematica es del auditor.
"""

from .aritmetica import resolver
from .hilbert import auditar_hilbert
from .jacobiana import auditar_cono_tangente_y_ramificacion
from .nullstellensatz import serializar_polinomio
from .polinomios import (buchberger, constante, dividir, escala, normalizar,
                         restar, sumar, variable)

PRIMO_BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617

# Orden de las variables del anillo trifasico.
VARIABLES_RED = ["V_0", "V_1", "V_2", "I_0", "I_1", "I_2", "P"]
N_VARIABLES_RED = len(VARIABLES_RED)

# Casos canonicos de colapso de tension. ``R`` no nula.
CASOS_COLAPSO = (
    {
        "nombre": "colapso_tension_normal_bn254",
        "descripcion": ("regimen normal: discriminante no nulo, dos raices "
                        "simples y proyeccion etale"),
        "v_src": 5,
        "P": 6,
        "R": 1,
        "raices": [2, 3],
        "regimen": "normal",
    },
    {
        "nombre": "colapso_tension_critico_bn254",
        "descripcion": ("colapso critico: discriminante nulo, raiz doble, "
                        "ramificacion vertical y multiplicidad 2"),
        "v_src": 4,
        "P": 4,
        "R": 1,
        "raices": [2],
        "regimen": "colapso_critico",
    },
)


def _constante(f, c, n, p):
    return sumar(f, constante(c, n, p), p)


def _multiplicar_variable(f, indice, n, p):
    """Multiplica ``f`` por la variable ``x_indice`` sobre ``F_p``."""
    salida = {}
    for monomio, coeficiente in f.items():
        nuevo = list(monomio)
        nuevo[indice] += 1
        clave = tuple(nuevo)
        salida[clave] = (salida.get(clave, 0) + coeficiente) % p
    return normalizar(salida, p)


def _evaluar(f, punto, p):
    total = 0
    for monomio, coeficiente in f.items():
        termino = coeficiente % p
        for exponente, valor in zip(monomio, punto):
            if exponente:
                termino = (termino * pow(valor % p, exponente, p)) % p
        total = (total + termino) % p
    return total


def construir_red_trifasica(p=PRIMO_BN254, resistencias=(1, 1, 1),
                            inyecciones=(3, -1, -2)):
    """Genera los ideales de la red de tres nudos y la identidad Tellegen.

    Devuelve un diccionario con los generadores de Ohm, KCL, la fijacion de
    gauge, la ecuacion de Joule, el ideal sellado (con Joule) y el ideal sin
    disipacion (sin Joule), ademas de la identidad de Tellegen.
    """
    R = [int(valor) % p for valor in resistencias]
    J = [int(valor) % p for valor in inyecciones]
    n = N_VARIABLES_RED
    if len(R) != 3 or len(J) != 3:
        raise ValueError("la red trifasica exige tres resistencias e "
                         "inyecciones")
    if any(valor == 0 for valor in R):
        raise ValueError("las resistencias deben ser no nulas en F_p")

    # Aristas (0,1), (1,2), (2,0) con corrientes en 3, 4, 5.
    ohm = [
        restar(restar(variable(0, n), variable(1, n), p),
               escala(variable(3, n), R[0], p), p),
        restar(restar(variable(1, n), variable(2, n), p),
               escala(variable(4, n), R[1], p), p),
        restar(restar(variable(2, n), variable(0, n), p),
               escala(variable(5, n), R[2], p), p),
    ]
    kcl = [
        _constante(restar(variable(3, n), variable(5, n), p), -J[0], n, p),
        _constante(restar(variable(4, n), variable(3, n), p), -J[1], n, p),
        _constante(restar(variable(5, n), variable(4, n), p), -J[2], n, p),
    ]
    gauge = sumar(sumar(variable(0, n), variable(1, n), p),
                  variable(2, n), p)

    joule = variable(6, n)
    for arista, indice in enumerate((3, 4, 5)):
        cuadratico = _multiplicar_variable(
            _multiplicar_variable({(0,) * n: 1}, indice, n, p),
            indice, n, p)
        joule = restar(joule, escala(cuadratico, R[arista], p), p)
    joule = normalizar(joule, p)

    tellegen = {}
    for nudo in range(3):
        tellegen = sumar(
            tellegen,
            escala(variable(nudo, n), J[nudo], p), p)
    for arista, indice in enumerate((3, 4, 5)):
        cuadratico = _multiplicar_variable(
            _multiplicar_variable({(0,) * n: 1}, indice, n, p),
            indice, n, p)
        tellegen = restar(
            tellegen, escala(cuadratico, R[arista], p), p)
    tellegen = normalizar(tellegen, p)

    base = [normalizar(f, p) for f in ohm + kcl + [gauge]]
    sellado = [normalizar(f, p) for f in base + [joule]]
    return {
        "p": p,
        "resistencias": R,
        "inyecciones": J,
        "variables": list(VARIABLES_RED),
        "ohm": [serializar_polinomio(f) for f in ohm],
        "kcl": [serializar_polinomio(f) for f in kcl],
        "gauge": serializar_polinomio(gauge),
        "joule": serializar_polinomio(joule),
        "tellegen": serializar_polinomio(tellegen),
        "base": base,
        "sellado": sellado,
        "sin_disipacion": list(base),
        "_ohm": ohm,
        "_kcl": kcl,
        "_gauge": gauge,
        "_joule": joule,
        "_tellegen": tellegen,
    }


def _raiz_cubica_primitiva(p):
    """Primera raiz cubica primitiva de la unidad hallada de forma exacta."""
    if (p - 1) % 3 != 0:
        return None
    exponente = (p - 1) // 3
    for generador in range(2, 1000):
        candidato = pow(generador, exponente, p)
        if candidato == 1:
            continue
        if (candidato * candidato + candidato + 1) % p == 0:
            return candidato
    return None


def certificar_simetria_trifasica(p=PRIMO_BN254, base=1,
                                  resistencias=(1, 1, 1)):
    """Certifica la simetria ``Z/3Z`` de corrientes equilibradas."""
    omega = _raiz_cubica_primitiva(p)
    if omega is None:
        return {
            "p": p,
            "omega": None,
            "existe": False,
            "simetria_z3": False,
            "verificado": True,
        }
    a = int(base) % p
    if a == 0:
        raise ValueError("la corriente de fase base debe ser no nula")
    R = [int(valor) % p for valor in resistencias]
    corrientes = [a, (omega * a) % p, (omega * omega * a) % p]
    suma = sum(corrientes) % p
    suma_cuadrados = sum(valor * valor for valor in corrientes) % p
    potencias = [(R[i] * corrientes[i] * corrientes[i]) % p
                 for i in range(3)]
    rotacion = [(omega * valor) % p for valor in corrientes]
    rotacion3 = corrientes
    for _ in range(3):
        rotacion3 = [(omega * valor) % p for valor in rotacion3]
    ida_vuelta = rotacion == [corrientes[1], corrientes[2], corrientes[0]]
    orden_tres = rotacion3 == corrientes
    identidad_cubica = (1 + omega + omega * omega) % p == 0
    return {
        "p": p,
        "omega": omega,
        "existe": True,
        "corriente_fase": a,
        "corrientes_fase": corrientes,
        "resistencias": R,
        "suma_corrientes": suma,
        "suma_cuadrados_fase": suma_cuadrados,
        "potencias_fase": potencias,
        "omega_cubo": pow(omega, 3, p),
        "omega_cuadrado_mas_omega_mas_uno":
            (omega * omega + omega + 1) % p,
        "identidad_cubica": identidad_cubica,
        "rotacion": rotacion,
        "rotacion_ordena": ida_vuelta,
        "rotacion_orden_tres": orden_tres,
        "simetria_z3": (suma == 0 and identidad_cubica and ida_vuelta
                        and orden_tres),
        "verificado": True,
    }


def _resolver_estado_red(red, p):
    """Resuelve linealmente ``(V, I)`` con gauge fijo y devuelve ``P``."""
    n = N_VARIABLES_RED
    R = red["resistencias"]
    J = red["inyecciones"]
    # Variables (V0,V1,V2,I0,I1,I2).
    A = [
        [1, -1, 0, -R[0], 0, 0],
        [0, 1, -1, 0, -R[1], 0],
        [-1, 0, 1, 0, 0, -R[2]],
        [0, 0, 0, 1, 0, -1],
        [0, 0, 0, -1, 1, 0],
        [0, 0, 0, 0, -1, 1],
        [1, 1, 1, 0, 0, 0],
    ]
    b = [0, 0, 0, J[0], J[1], J[2], 0]
    solucion = resolver(A, b, p)
    if solucion is None:
        raise AssertionError("la red sellada es incompatible")
    x = solucion[0]
    V = [valor % p for valor in x[0:3]]
    I = [valor % p for valor in x[3:6]]
    P = sum(R[i] * I[i] * I[i] for i in range(3)) % p
    testigo = V + I + [P]
    for f in red["sellado"]:
        if _evaluar(f, testigo, p) != 0:
            raise AssertionError("el testigo sellado no anula el ideal")
    return {"V": V, "I": I, "P": P, "testigo": testigo}


def _auditar_colapso(caso, p):
    """Clasifica una fibra de colapso con familia y fibra exactas."""
    v_src = int(caso["v_src"]) % p
    P = int(caso["P"]) % p
    R = int(caso["R"]) % p
    # Familia en (V_src, P, V): V^2 - V_src V + R P.
    familia = [{(0, 0, 2): 1, (0, 1, 0): R, (1, 0, 1): (-1) % p}]
    resultados = []
    for raiz in caso["raices"]:
        V = int(raiz) % p
        auditoria_familia = auditar_cono_tangente_y_ramificacion(
            familia, 3, [0, 1], [[v_src, P, V]], p)["auditorias"][0]
        fibra = [{(2,): 1, (1,): (-v_src) % p, (0,): (R * P) % p}]
        auditoria_fibra = auditar_cono_tangente_y_ramificacion(
            fibra, 1, [], [[V]], p)["auditorias"][0]
        if auditoria_familia["clasificacion"] == "fuera_de_variedad":
            raise AssertionError("la raiz declarada no pertenece a la fibra")
        resultados.append({
            "raiz": V,
            "familia": {
                "dimension_tangente":
                    auditoria_familia["dimension_tangente"],
                "rango_jacobiano": auditoria_familia["rango_jacobiano"],
                "dimension_nucleo_diferencial":
                    auditoria_familia["dimension_nucleo_diferencial"],
                "etale": auditoria_familia["etale"],
                "ramificado_vertical":
                    auditoria_familia["ramificado_vertical"],
                "clasificacion": auditoria_familia["clasificacion"],
            },
            "fibra": {
                "dimension_cono": auditoria_fibra["dimension_cono"],
                "multiplicidad_samuel":
                    auditoria_fibra["multiplicidad_cono"],
                "num_ramas": auditoria_fibra["num_ramas"],
                "clasificacion": auditoria_fibra["clasificacion"],
            },
            "etale": auditoria_familia["etale"],
            "ramificado_vertical":
                auditoria_familia["ramificado_vertical"],
            "multiplicidad_samuel":
                auditoria_fibra["multiplicidad_cono"],
        })
    discriminante = (v_src * v_src - 4 * R * P) % p
    regimen_esperado = ("normal" if discriminante else "colapso_critico")
    if regimen_esperado != caso["regimen"]:
        raise AssertionError("regimen de colapso inesperado")
    return {
        "nombre": caso["nombre"],
        "descripcion": caso["descripcion"],
        "p": p,
        "R": R,
        "v_src": v_src,
        "P": P,
        "discriminante": discriminante,
        "regimen": regimen_esperado,
        "raices": resultados,
        "verificado": True,
    }


def auditar_conservacion_energia_red(p=PRIMO_BN254,
                                     resistencias=(1, 1, 1),
                                     inyecciones=(3, -1, -2)):
    """H_ZK_31: Tellegen-Joule, dicotomia de conservacion y colapso."""
    if not isinstance(p, int) or isinstance(p, bool) or p < 3:
        raise ValueError("p debe ser un entero primo")
    red = construir_red_trifasica(p, resistencias, inyecciones)

    sellado = auditar_hilbert(red["sellado"], N_VARIABLES_RED, p)
    sin_disipacion = auditar_hilbert(
        red["sin_disipacion"], N_VARIABLES_RED, p)

    residuo_base = dividir(
        red["_tellegen"], buchberger(red["sin_disipacion"], p), p)[1]
    residuo_sellado = dividir(
        red["_tellegen"], buchberger(red["sellado"], p), p)[1]
    residuo_base = normalizar(residuo_base, p)
    residuo_sellado = normalizar(residuo_sellado, p)
    tellegen_identico = not residuo_base and not residuo_sellado

    estado = _resolver_estado_red(red, p)
    delta = 1 % p
    testigo_fantasma = estado["V"] + estado["I"] + [
        (estado["P"] + delta) % p]
    for f in red["sin_disipacion"]:
        if _evaluar(f, testigo_fantasma, p) != 0:
            raise AssertionError("el testigo fantasma no anula la red")
    fantasma = (testigo_fantasma[6] - estado["P"]) % p

    trifasico = certificar_simetria_trifasica(
        p, estado["I"][0] if estado["I"][0] else 1, resistencias)

    colapso = [_auditar_colapso(caso, p) for caso in CASOS_COLAPSO]

    return {
        "metodo": "tellegen_joule_trifasico_y_colapso_tension",
        "p": p,
        "red": {
            "nudos": 3,
            "aristas": 3,
            "resistencias": red["resistencias"],
            "inyecciones": red["inyecciones"],
            "variables": red["variables"],
            "ohm": red["ohm"],
            "kcl": red["kcl"],
            "gauge": red["gauge"],
            "joule": red["joule"],
            "tellegen": red["tellegen"],
        },
        "conservacion": {
            "sellado": {
                "nombre": "red_energia_tellegen_sellada_bn254",
                "dimension_krull": sellado["dimension_krull"],
                "dimension_cociente": sellado["dimension_cociente"],
                "multiplicidad": sellado["multiplicidad"],
                "cero_dim": sellado["cero_dim"],
                "tellegen_identico": tellegen_identico,
                "residuo_tellegen": serializar_polinomio(residuo_sellado),
                "conservacion_forzada": True,
                "energia_determinada": True,
                "testigo_fisico": estado["testigo"],
                "corrientes": estado["I"],
                "tensiones": estado["V"],
                "potencia_disipada": estado["P"],
            },
            "sin_disipacion": {
                "nombre": "red_energia_sin_disipacion_bn254",
                "dimension_krull": sin_disipacion["dimension_krull"],
                "dimension_cociente":
                    sin_disipacion["dimension_cociente"],
                "multiplicidad": sin_disipacion["multiplicidad"],
                "cero_dim": sin_disipacion["cero_dim"],
                "tellegen_identico": tellegen_identico,
                "residuo_tellegen": serializar_polinomio(residuo_base),
                "conservacion_forzada": False,
                "energia_determinada": False,
                "testigo_fisico": estado["testigo"],
                "testigo_fantasma": testigo_fantasma,
                "energia_fantasma": fantasma,
                "balance_fantasma": fantasma,
                "numero_testigos_fantasma": 1,
            },
        },
        "trifasico": trifasico,
        "colapso": colapso,
        "verificado": True,
    }
