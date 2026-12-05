"""Jacobiano formal y criterio de suavidad de Zariski (H_ZK_27).

Sea ``I = <f_1, ..., f_m>`` un ideal de ``F_p[x_0, ..., x_{n-1}]`` de
dimension de Krull ``d`` y sea ``V(I)`` su conjunto de ceros sobre
``\\overline{F_p}``. Para un punto racional ``x in F_p^n`` el espacio
tangente de Zariski es

    T_x V(I) = ker J_F(x),      J_F = (d f_i / d x_j),

de modo que ``dim T_x V(I) = n - rango J_F(x)``. El criterio jacobiano
garantiza, para ``x`` en la variedad,

    dim T_x V(I) >= dim_x V(I) >= dim V(I) = d,

con igualdad en ``x`` si y solo si ``x`` es un punto liso. El lugar
singular es

    Sing(I) = I + I_{n-d}(J_F),

donde ``I_{n-d}(J_F)`` es el ideal generado por los menores de tamano
``n-d`` de la matriz jacobiana. Si ``Sing(I)`` es el ideal unitario la
variedad es lisa en todos sus puntos; si no, sus generadores describen el
lugar singular exacto.

Todo es ``int`` exacto: derivadas formales, rango por eliminacion modular,
bases de nucleo y bases de Groebner. Sin ``float``, sin red y sin reloj.
"""

import itertools
import math

from .aritmetica import rango as rango_matriz
from .aritmetica import resolver
from .hilbert import auditar_hilbert
from .nullstellensatz import (MAX_PASOS_GROEBNER, deserializar_sistema,
                              serializar_polinomio, serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger, escala, multiplicar,
                         normalizar, reducida, sumar)
from .radical import radical_ideal
from .stickelberger import certificado_krull


class JacobianaInvalida(ValueError):
    """Los generadores, las variables o los testigos son incompatibles."""


def _dimension_ambiental(vars_):
    """Devuelve ``(n, indices)`` para un entero o una lista de indices.

    ``vars_`` puede ser el numero de variables o una lista que debe ser
    exactamente una permutacion de ``0, ..., n-1``. Las columnas del
    jacobiano se devuelven en el orden indicado por la lista.
    """
    if type(vars_) is int and not isinstance(vars_, bool):
        if vars_ < 1:
            raise JacobianaInvalida("hace falta al menos una variable")
        return vars_, list(range(vars_))
    if not isinstance(vars_, (list, tuple)) or not vars_:
        raise JacobianaInvalida("las variables deben ser un entero o una lista")
    indices = list(vars_)
    if any(type(i) is not int or isinstance(i, bool) or i < 0
           for i in indices):
        raise JacobianaInvalida("las variables deben ser indices no negativos")
    if len(set(indices)) != len(indices):
        raise JacobianaInvalida("las variables estan repetidas")
    n = max(indices) + 1
    if sorted(indices) != list(range(n)):
        raise JacobianaInvalida(
            "las variables deben cubrir exactamente 0, ..., n-1")
    return n, indices


def _aridad(generadores):
    for f in generadores:
        for monomio in f:
            return len(monomio)
    return None


def derivada_parcial(f, variable, p):
    """Derivada formal exacta de ``f`` respecto de ``variable``."""
    derivada = {}
    for monomio, coeficiente in f.items():
        exponente = monomio[variable]
        if not exponente:
            continue
        nuevo = list(monomio)
        nuevo[variable] = exponente - 1
        clave = tuple(nuevo)
        derivada[clave] = (
            derivada.get(clave, 0) + coeficiente * exponente) % p
    return {monomio: coeficiente for monomio, coeficiente in derivada.items()
            if coeficiente}


def evaluar_polinomio(f, punto, p):
    """Evalua ``f`` en ``punto`` sobre ``F_p`` sin usar ``float``."""
    total = 0
    for monomio, coeficiente in f.items():
        termino = coeficiente % p
        for valor, exponente in zip(punto, monomio):
            if exponente:
                termino = (termino * pow(valor % p, exponente, p)) % p
        total = (total + termino) % p
    return total


def jacobiana_formal(generadores, vars_, p):
    """Matriz jacobiana formal ``(d f_i / d x_j)`` sobre ``F_p``.

    Devuelve una lista de filas; cada entrada es un polinomio (diccionario
    ``{monomio: coeficiente}``). ``vars_`` fija el numero y el orden de las
    columnas.
    """
    n, indices = _dimension_ambiental(vars_)
    generadores = [normalizar(f, p) for f in generadores]
    aridad = _aridad(generadores)
    if aridad is not None and aridad != n:
        raise JacobianaInvalida(
            "los generadores viven en %d variables y se pidieron %d"
            % (aridad, n))
    return [[derivada_parcial(f, variable, p) for variable in indices]
            for f in generadores]


def _determinante_polinomios(matriz, k, p):
    """Determinante exacto de una matriz de polinomios en ``k`` variables."""
    n = len(matriz)
    if n == 0:
        return {}
    cero = (0,) * k
    total = {}
    for permutacion in itertools.permutations(range(n)):
        inversiones = 0
        for i in range(n):
            for j in range(i + 1, n):
                if permutacion[i] > permutacion[j]:
                    inversiones += 1
        signo = 1 if inversiones % 2 == 0 else (p - 1) % p
        termino = {cero: 1}
        for i in range(n):
            termino = multiplicar(termino, matriz[i][permutacion[i]], p)
            if not termino:
                break
        if termino:
            total = sumar(total, escala(termino, signo, p), p)
    return normalizar(total, p)


def menores_jacobiano(jacobiana, r, k, p):
    """Menores ``r x r`` no nulos del jacobiano, sin repeticiones."""
    filas = len(jacobiana)
    columnas = len(jacobiana[0]) if filas else 0
    if r <= 0 or r > filas or r > columnas:
        return []
    vistos = set()
    menores = []
    for seleccion_filas in itertools.combinations(range(filas), r):
        for seleccion_columnas in itertools.combinations(range(columnas), r):
            submatriz = [[jacobiana[i][j] for j in seleccion_columnas]
                         for i in seleccion_filas]
            determinante = _determinante_polinomios(submatriz, k, p)
            if not determinante:
                continue
            clave = tuple(sorted(determinante.items()))
            if clave in vistos:
                continue
            vistos.add(clave)
            menores.append(determinante)
    return menores


def _base_nucleo(jacobiana_valorada, k, p):
    """Base exacta del nucleo de la matriz jacobiana evaluada."""
    if not jacobiana_valorada:
        return [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    solucion = resolver(
        jacobiana_valorada, [0] * len(jacobiana_valorada), p)
    if solucion is None:
        raise AssertionError("el nucleo de una matriz homogenea no es vacio")
    return solucion[1]


def auditar_suavidad_zariski(generadores, vars_, testigos, p,
                             max_pasos=MAX_PASOS_GROEBNER):
    """Audita ``dim T_x`` y clasifica cada testigo como liso o singular.

    ``testigos`` es una lista de puntos racionales de ``F_p^n``. Para cada
    uno se calcula ``J_F(x)``, su rango exacto, la dimension tangente
    ``n - rango`` y una base del nucleo. Si el punto pertenece a ``V(I)`` se
    certifica ``dim T_x >= d`` y se compara con la dimension de Krull.

    Ademas se construye ``Sing(I) = I + I_{n-d}(J_F)`` con los menores
    ``(n-d) x (n-d)`` y se certifica con una base de Groebner. El resultado
    incluye el ideal unitario (variedad globalmente lisa) o los generadores
    del lugar singular.
    """
    n, indices = _dimension_ambiental(vars_)
    generadores = [normalizar(f, p) for f in generadores]
    aridad = _aridad(generadores)
    if aridad is not None and aridad != n:
        raise JacobianaInvalida(
            "los generadores viven en %d variables y se pidieron %d"
            % (aridad, n))
    jacobiana = jacobiana_formal(generadores, indices, p)

    krull = certificado_krull(generadores, n, p, max_pasos)
    dimension = krull["dimension"]
    codimension = n - dimension if dimension >= 0 else None

    auditorias = []
    for testigo in testigos:
        if not isinstance(testigo, (list, tuple)) or len(testigo) != n:
            raise JacobianaInvalida(
                "cada testigo debe tener %d coordenadas" % n)
        punto = [int(valor) % p for valor in testigo]
        en_variedad = all(evaluar_polinomio(f, punto, p) == 0
                          for f in generadores)
        jacobiana_valorada = [
            [evaluar_polinomio(entrada, punto, p) for entrada in fila]
            for fila in jacobiana]
        rango = rango_matriz(jacobiana_valorada, p)
        dimension_tangente = n - rango
        if not en_variedad:
            clasificacion = "fuera_de_variedad"
            cota = None
        elif dimension < 0:
            clasificacion = "inconsistente"
            cota = None
        elif dimension_tangente == dimension:
            clasificacion = "liso"
            cota = True
        elif dimension_tangente > dimension:
            clasificacion = "singular"
            cota = True
        else:
            clasificacion = "inconsistente"
            cota = False
        auditorias.append({
            "punto": punto,
            "en_variedad": en_variedad,
            "jacobiano_evaluado": jacobiana_valorada,
            "rango": rango,
            "dimension_tangente": dimension_tangente,
            "dimension_krull": dimension,
            "cota_tangente": cota,
            "clasificacion": clasificacion,
            "base_nucleo": _base_nucleo(jacobiana_valorada, n, p),
        })

    if dimension < 0:
        menores = []
        generadores_sing = generadores
        sing = {
            "metodo": "dimension_krull_conjunto_libre_maximal",
            "k": n,
            "generadores": serializar_sistema(generadores_sing),
            "base_reducida": [],
            "monomios_principales": [],
            "ideal_unitario": True,
            "dimension": -1,
            "conjunto_maximal_libre": [],
            "verificado": True,
        }
        locus_vacio = True
        sing_unitario = True
    elif codimension == 0:
        menores = []
        generadores_sing = generadores
        sing = krull
        locus_vacio = True
        sing_unitario = False
    else:
        menores = menores_jacobiano(jacobiana, codimension, n, p)
        generadores_sing = [normalizar(f, p)
                            for f in list(generadores) + list(menores)]
        sing = certificado_krull(generadores_sing, n, p, max_pasos)
        sing_unitario = sing["ideal_unitario"]
        locus_vacio = sing_unitario

    num_lisos = sum(1 for auditoria in auditorias
                    if auditoria["clasificacion"] == "liso")
    num_singulares = sum(1 for auditoria in auditorias
                         if auditoria["clasificacion"] == "singular")
    return {
        "metodo": "jacobiano_formal_y_criterio_zariski",
        "p": p,
        "k": n,
        "variables": indices,
        "generadores": serializar_sistema(generadores),
        "jacobiana": [[serializar_polinomio(entrada) for entrada in fila]
                      for fila in jacobiana],
        "dimension_krull": dimension,
        "codimension": codimension,
        "num_testigos": len(auditorias),
        "num_lisos": num_lisos,
        "num_singulares": num_singulares,
        "auditorias": auditorias,
        "menores": serializar_sistema(menores),
        "num_menores": len(menores),
        "sing": sing,
        "sing_generadores": serializar_sistema(generadores_sing),
        "sing_ideal_unitario": sing_unitario,
        "sing_locus_vacio": locus_vacio,
        "sing_verificado": True,
        "verificado": True,
    }


def _grado_total(monomio):
    """Grado total de un monomio."""
    return sum(monomio)


def _trasladar_polinomio(f, punto, p):
    """Devuelve ``g(h) = f(x + h)`` sobre ``F_p`` por binomio exacto.

    ``punto`` es ``x``; el resultado vive en las mismas ``len(punto)``
    variables ``h_j``. La expansion es exacta y determinista.
    """
    n = len(punto)
    resultado = {}
    for monomio, coeficiente in f.items():
        terminos = {(0,) * n: coeficiente % p}
        for variable, exponente in enumerate(monomio):
            if not exponente:
                continue
            valor = punto[variable] % p
            nuevo = {}
            for grado in range(exponente + 1):
                factor = (math.comb(exponente, grado)
                          * pow(valor, exponente - grado, p)) % p
                if not factor:
                    continue
                for mono, coef in terminos.items():
                    desplazado = list(mono)
                    desplazado[variable] += grado
                    clave = tuple(desplazado)
                    nuevo[clave] = (nuevo.get(clave, 0) + coef * factor) % p
            terminos = nuevo
            if not terminos:
                break
        for mono, coef in terminos.items():
            resultado[mono] = (resultado.get(mono, 0) + coef) % p
    return {mono: coef for mono, coef in resultado.items() if coef}


def _componente_inicial(f):
    """Componente homogenea de menor grado de ``f`` (o ``{}``)."""
    if not f:
        return {}
    grado = min(_grado_total(monomio) for monomio in f)
    return {monomio: coeficiente for monomio, coeficiente in f.items()
            if _grado_total(monomio) == grado}


def _nucleo_proyeccion(base_nucleo, indices, p):
    """Nucleo de la proyeccion de ``ker J`` sobre las variables base.

    Devuelve ``(dimension, base_vertical, rango_proyeccion)``. La base
    vertical son vectores tangentes con coordenadas nulas fuera de
    ``indices``, es decir, direcciones que no se ven en la base.
    """
    columnas = len(base_nucleo)
    if not columnas:
        return 0, [], 0
    if not indices:
        return columnas, [list(vector) for vector in base_nucleo], 0
    matriz = [[vector[indice] % p for vector in base_nucleo]
              for indice in indices]
    rango = rango_matriz(matriz, p)
    solucion = resolver(matriz, [0] * len(matriz), p)
    if solucion is None:
        raise AssertionError("el nucleo de una matriz homogenea no es vacio")
    coeficientes = solucion[1]
    base_vertical = []
    for combinacion in coeficientes:
        vector = [0] * len(base_nucleo[0])
        for escalar, generador in zip(combinacion, base_nucleo):
            for j in range(len(vector)):
                vector[j] = (vector[j] + escalar * generador[j]) % p
        base_vertical.append(vector)
    return columnas - rango, base_vertical, rango


def _ramas_del_cono(componentes, dimension_cono, multiplicidad, n, p,
                    max_pasos):
    """Numero de ramas del cono tangente con su certificado.

    Si el cono es cero-dimensional se toma el grado del radical exacto
    (numero de puntos distintos, certificado). En dimension positiva se
    usa la multiplicidad como cota de ramas y se marca ``certificado`` a
    ``False``: el dato es determinista pero no separa ramas de espesor.
    """
    if dimension_cono == 0 and componentes:
        try:
            radical = radical_ideal(componentes, n, p, max_pasos)
            base = deserializar_sistema(radical["base_radical"], p)
            if base:
                hilbert = auditar_hilbert(base, n, p, max_pasos)
                grado = hilbert["dimension_cociente"]
                if grado is not None and grado > 0:
                    return grado, True, "grado_radical_cono_dim0"
        except (ValueError, PresupuestoAgotado):
            pass
    return multiplicidad, False, "multiplicidad_cono"


def auditar_cono_tangente_y_ramificacion(generadores, vars_, vars_base,
                                         testigos, p,
                                         max_pasos=MAX_PASOS_GROEBNER):
    """H_ZK_29: cono tangente, multiplicidad de Samuel y ramificacion.

    Para cada testigo racional ``x`` se traslada el sistema, ``f(x + h)``,
    y se toma la componente homogenea de menor grado de cada generador.
    Esos componentes generan el ideal del cono tangente ``gr_m(R/I)``. La
    ``auditar_hilbert`` del cono da ``dimension_cono`` y su
    ``multiplicidad``, que es la multiplicidad de Samuel ``e(R/I)`` en el
    punto. Con el jacobiano evaluado se obtiene ``dim T_x`` y una base de
    ``ker J_F(x)``.

    ``vars_base`` selecciona las coordenadas de la proyeccion. El nucleo
    de ``d pi`` restringido a ``ker J_F(x)`` mide la ramificacion vertical:
    si es nulo y ``dim T_x == len(vars_base)`` la proyeccion es etale en el
    punto (``etale = True``); si no, hay direcciones tangentes invisibles en
    la base y se marca ``ramificado_vertical``.

    Cada testigo se clasifica como ``liso_reducido`` (misma dimension y
    multiplicidad 1), ``engrosamiento_nilpotente`` (misma dimension y
    multiplicidad > 1), ``singular_ramas`` (varias ramas), ``singular`` o
    ``fuera_de_variedad``. Todo es ``int`` exacto, sin red ni reloj.
    """
    n, indices = _dimension_ambiental(vars_)
    if not isinstance(vars_base, (list, tuple)):
        raise JacobianaInvalida("vars_base debe ser una lista de indices")
    base = []
    for indice in vars_base:
        if type(indice) is not int or isinstance(indice, bool):
            raise JacobianaInvalida("vars_base debe contener indices")
        if not 0 <= indice < n:
            raise JacobianaInvalida("indice de vars_base fuera de rango")
        if indice in base:
            raise JacobianaInvalida("vars_base no puede repetir indices")
        base.append(indice)
    generadores = [normalizar(f, p) for f in generadores]
    aridad = _aridad(generadores)
    if aridad is not None and aridad != n:
        raise JacobianaInvalida(
            "los generadores viven en %d variables y se pidieron %d"
            % (aridad, n))
    jacobiana = jacobiana_formal(generadores, indices, p)
    krull = certificado_krull(generadores, n, p, max_pasos)
    dimension = krull["dimension"]

    auditorias = []
    for testigo in testigos:
        if not isinstance(testigo, (list, tuple)) or len(testigo) != n:
            raise JacobianaInvalida(
                "cada testigo debe tener %d coordenadas" % n)
        punto = [int(valor) % p for valor in testigo]
        en_variedad = all(evaluar_polinomio(f, punto, p) == 0
                          for f in generadores)
        jacobiana_valorada = [
            [evaluar_polinomio(entrada, punto, p) for entrada in fila]
            for fila in jacobiana]
        rango = rango_matriz(jacobiana_valorada, p)
        dimension_tangente = n - rango
        base_nucleo = _base_nucleo(jacobiana_valorada, n, p)

        trasladados = [_trasladar_polinomio(f, punto, p)
                       for f in generadores]
        componentes = []
        for trasladado in trasladados:
            inicial = _componente_inicial(trasladado)
            if inicial:
                componentes.append(inicial)
        cono = auditar_hilbert(componentes, n, p, max_pasos)
        dimension_cono = cono["dimension_krull"]
        multiplicidad = cono["multiplicidad"]
        num_ramas, ramas_certificado, ramas_metodo = _ramas_del_cono(
            componentes, dimension_cono, multiplicidad, n, p, max_pasos)

        dimension_nucleo, base_vertical, rango_diferencial = (
            _nucleo_proyeccion(base_nucleo, base, p))
        etale = (dimension_tangente == len(base)
                 and dimension_nucleo == 0)
        ramificado_vertical = dimension_nucleo > 0

        if not en_variedad:
            clasificacion = "fuera_de_variedad"
        elif dimension < 0:
            clasificacion = "inconsistente"
        elif dimension_cono > dimension:
            clasificacion = ("singular_ramas" if num_ramas > 1
                             else "singular")
        elif dimension_cono == dimension:
            if multiplicidad == 1:
                clasificacion = "liso_reducido"
            elif dimension == 0:
                clasificacion = "engrosamiento_nilpotente"
            elif num_ramas > 1:
                clasificacion = "singular_ramas"
            else:
                clasificacion = "engrosamiento_nilpotente"
        else:
            clasificacion = "inconsistente"

        auditorias.append({
            "punto": punto,
            "en_variedad": en_variedad,
            "jacobiano_evaluado": jacobiana_valorada,
            "rango_jacobiano": rango,
            "dimension_tangente": dimension_tangente,
            "base_nucleo": base_nucleo,
            "generadores_trasladados": [
                serializar_polinomio(f) for f in trasladados],
            "componentes_iniciales": [
                serializar_polinomio(f) for f in componentes],
            "cono": {
                "dimension_krull": dimension_cono,
                "dimension_cociente": cono["dimension_cociente"],
                "multiplicidad": multiplicidad,
                "ideal_unitario": cono["ideal_unitario"],
                "base_reducida_grlex": cono["base_reducida_grlex"],
            },
            "dimension_cono": dimension_cono,
            "multiplicidad_cono": multiplicidad,
            "num_ramas": num_ramas,
            "num_ramas_certificado": ramas_certificado,
            "ramas_metodo": ramas_metodo,
            "clasificacion": clasificacion,
            "rango_diferencial": rango_diferencial,
            "dimension_nucleo_diferencial": dimension_nucleo,
            "base_nucleo_diferencial": base_vertical,
            "etale": etale,
            "ramificado_vertical": ramificado_vertical,
        })

    num_lisos = sum(1 for auditoria in auditorias
                    if auditoria["clasificacion"] == "liso_reducido")
    num_engrosamientos = sum(
        1 for auditoria in auditorias
        if auditoria["clasificacion"] == "engrosamiento_nilpotente")
    num_singulares = sum(
        1 for auditoria in auditorias
        if auditoria["clasificacion"] in ("singular", "singular_ramas"))
    return {
        "metodo": "cono_tangente_multiplicidad_samuel_y_ramificacion",
        "p": p,
        "k": n,
        "variables": indices,
        "vars_base": base,
        "generadores": serializar_sistema(generadores),
        "dimension_krull": dimension,
        "codimension": n - dimension if dimension >= 0 else None,
        "num_testigos": len(auditorias),
        "num_lisos_reducidos": num_lisos,
        "num_engrosamientos_nilpotentes": num_engrosamientos,
        "num_singulares": num_singulares,
        "num_ramificados_verticales": sum(
            1 for auditoria in auditorias
            if auditoria["ramificado_vertical"]),
        "num_etale": sum(1 for auditoria in auditorias
                         if auditoria["etale"]),
        "auditorias": auditorias,
        "verificado": True,
    }
