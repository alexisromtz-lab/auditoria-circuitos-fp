"""Torsion platonica y unificacion calibre--torsion (H_ZK_74..H_ZK_76).

``H_ZK_64`` midio los grados de libertad modulares del laplaciano y
``H_ZK_71`` midio la torsion entera del jacobiano; aqui se certifica la
identidad que las une. Para una grafica conexa de ``n`` vertices y un primo
``p``,

.. math::

    \\dim_{\\mathbb F_p}\\ker L
      = c(G) + \\#\\{i : p \\mid d_i\\},

donde ``d_i`` son los factores invariantes del laplaciano reducido
``L~ = L[0:n-1, 0:n-1]``. La razon es exacta y corta: sobre ``F_p`` la
matriz ``L~`` es equivalente a ``diag(d_i)``, luego
``rango_p(L~) = (n-1) - k_p`` con ``k_p = #{i : p | d_i}``, y la fila que
falta en ``L`` es menos la suma de las demas, de modo que
``rango_p(L) = rango_p(L~)``.

El corolario es el **criterio de deteccion**: el salto de grados de libertad
es positivo si y solo si ``p`` divide el numero de arboles,

.. math::

    \\dim_{\\mathbb F_p}\\ker L > c(G) \\iff p \\mid \\tau(G),

así que la torsion invisible de ``H_ZK_71`` se delata como calibre extra en
``H_ZK_64``. Ademas ``k_p <= v_p(\\tau)``, y la desigualdad puede ser
estricta: el salto cuenta **factores ciclicos** p-torsionados, no el
exponente p-adico del orden.

``H_ZK_75`` refina la dualidad de Whitney: ``T_G(1,1) = T_{G^*}(1,1)``
iguala el orden del grupo critico, y en los tres pares platonicos el grupo
completo coincide tras descartar los factores triviales. El orden no basta
en general: la pata y el ciclo ``C_9`` tienen ``tau = 9`` y grupos
``Z/3 + Z/3`` frente a ``Z/9``.

``H_ZK_76`` mide una conjetura estetica entre simetria y aritmetica: el
exponente del grupo critico es el orden del grupo de rotaciones en el cubo,
el octaedro, el dodecaedro y el icosaedro, y falla en el tetraedro
(``4`` frente a ``12``). No se eleva a ley: se publica como conjetura
refutada en ``1/5`` de los casos, la clase de resultado que la seccion
"Hipotesis revisadas" admite.

``H_ZK_77`` lee esas mismas filas como **leyes de conservacion** sobre el
objetivo: si ``U L~ V = diag(d_i)``, toda fila ``i`` con ``p | d_i`` anula
``L~`` modulo ``p``, luego cualquier ``b = L~ x`` la satisface. El recriproco
no es cierto: las leyes deciden la pertenencia a la imagen **exactamente**
cuando todos los ``d_i`` son libres de cuadrados; con ``p^2 | d_i`` el
testimonio entero se pierde, y el testigo minimo se exhibe en ``K_4``
(``b = (0,2,-2)`` satisface las dos leyes mod 2 y no tiene preimagen, pero
su doble si). La obstruccion que las leyes no ven vive, por tanto, en la
torsion ``p^2`` que ``H_ZK_74`` ya contaba con ``v_p`` frente a ``k_p``.

Solo aritmetica entera exacta; se reutilizan los nucleos de ``tutte`` para
no duplicar la forma normal de Smith ni el rango modular.
"""

from fractions import Fraction
from math import gcd

from .tutte import (
    DUALES_PLATONICOS, GRAFOS, GRAFOS_JACOBIANO, GRAFOS_PLATONICOS,
    _componentes, _estructura_abeliana, _forma_normal_smith,
    _hay_preimagen_entera, _laplaciano_entero, _rango_modular,
    _smith_con_transformacion)

PRIMOS_TORSION = (2, 3, 5, 7, 11, 13)

#: Multiplos de la base de Smith que recorre la familia de objetivos.
MULTIPLOS_OBJETIVOS = 6

#: Orden del grupo de rotaciones propias de cada solido (A4, S4, S4, A5, A5).
ROTACIONES_PLATONICAS = {
    "Tetraedro": 12,
    "Cubo": 24,
    "Octaedro": 24,
    "Dodecaedro": 60,
    "Icosaedro": 60,
}

#: Ciclo de nueve vertices: ``tau = 9`` y grupo ``Z/9``.
ARISTAS_C9 = tuple((i, (i + 1) % 9) for i in range(9))


def _laplaciano_y_factores(nodos, aristas):
    """Devuelve ``(L, L~, factores_invariantes, orden)`` de una grafica."""
    completo = _laplaciano_entero(nodos, aristas)
    reducido = [fila[:-1] for fila in completo[:-1]]
    factores = _forma_normal_smith(reducido)
    orden = 1
    for factor in factores:
        orden *= factor
    return completo, factores, orden


def _valoracion(orden, p):
    """``v_p(orden)`` por division exacta repetida."""
    valoracion = 0
    resto = orden
    while resto and resto % p == 0:
        resto //= p
        valoracion += 1
    return valoracion


def _minimo_comun_multiplo(a, b):
    return a * b // gcd(a, b)


def _exponente(factores):
    """Exponente del grupo abeliano dado por sus factores invariantes."""
    exponente = 1
    for factor in factores:
        if factor > 1:
            exponente = _minimo_comun_multiplo(exponente, factor)
    return exponente


def grupo_critico(nodos, aristas):
    """Grupo critico ``K(G) = Z^{n-1} / L~ Z^{n-1}`` de una grafica conexa."""
    if _componentes(nodos, aristas) != 1:
        raise ValueError("el grupo critico exige una grafica conexa")
    _, factores, orden = _laplaciano_y_factores(nodos, aristas)
    return {
        "nodos": nodos,
        "factores_invariantes": list(factores),
        "factores_no_triviales": [factor for factor in factores
                                  if factor > 1],
        "estructura": _estructura_abeliana(factores),
        "orden": orden,
        "exponente": _exponente(factores),
    }


def _informe_unificado(nombre, nodos, aristas, primos=PRIMOS_TORSION):
    """Fila de la identidad calibre--torsion para una grafica conexa."""
    completo, factores, orden = _laplaciano_y_factores(nodos, aristas)
    componentes = _componentes(nodos, aristas)
    if componentes != 1:
        raise ValueError(
            "la identidad se publica para graficas conexas, no para %s"
            % nombre)
    filas = []
    for p in primos:
        grados = nodos - _rango_modular(completo, p)
        torsionados = sum(1 for factor in factores if factor % p == 0)
        valoracion = _valoracion(orden, p)
        filas.append({
            "p": p,
            "grados_libertad": grados,
            "calibre": componentes,
            "factores_torsionados": torsionados,
            "valoracion_orden": valoracion,
            "identidad": bool(grados == componentes + torsionados),
            "detecta_torsion": bool(grados > componentes),
            "divide_arboles": bool(orden % p == 0),
            "factor_igual_a_valoracion": bool(torsionados == valoracion),
        })
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": componentes,
        "laplaciano": [list(fila) for fila in completo],
        "factores_invariantes": list(factores),
        "estructura": _estructura_abeliana(factores),
        "arboles": orden,
        "modulares": filas,
        "identidad_global": all(fila["identidad"] for fila in filas),
        "criterio_global": all(fila["detecta_torsion"] == fila["divide_arboles"]
                               for fila in filas),
        "refinamiento_global": all(
            fila["factores_torsionados"] <= fila["valoracion_orden"]
            for fila in filas),
    }


def auditar_torsion_calibre():
    """H_ZK_74: ``dim_Fp ker L = c(G) + k_p`` en once graficas canonicas."""
    grafos = {}
    for nombre in GRAFOS_JACOBIANO:
        grafo = GRAFOS[nombre]
        grafos[nombre] = _informe_unificado(
            nombre, grafo["nodos"],
            [tuple(arista) for arista in grafo["aristas"]])
    for nombre, grafo in GRAFOS_PLATONICOS.items():
        grafos[nombre] = _informe_unificado(
            nombre, grafo["nodos"],
            [tuple(arista) for arista in grafo["aristas"]])
    resultado = {
        "metodo": "torsion_calibre_unificada",
        "campo": "int",
        "primos": list(PRIMOS_TORSION),
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_torsion_calibre(resultado)
    return resultado


def _comprobar_torsion_calibre(resultado):
    grafos = resultado["grafos"]
    esperados = set(GRAFOS_JACOBIANO) | set(GRAFOS_PLATONICOS)
    if set(grafos) != esperados:
        raise AssertionError("faltan o sobran graficas de la identidad")
    for nombre, informe in grafos.items():
        if informe["componentes"] != 1:
            raise AssertionError("%s deberia ser conexa" % nombre)
        if not informe["identidad_global"]:
            raise AssertionError(
                "la identidad calibre--torsion falla en %s" % nombre)
        if not informe["criterio_global"]:
            raise AssertionError(
                "el criterio de deteccion falla en %s" % nombre)
        if not informe["refinamiento_global"]:
            raise AssertionError(
                "el salto de %s supera a la valoracion p-adica" % nombre)
        for fila in informe["modulares"]:
            if fila["grados_libertad"] < informe["componentes"]:
                raise AssertionError(
                    "el nucleo de %s en p=%d baja del calibre"
                    % (nombre, fila["p"]))
    # Anclas aritmeticas de la tabla publicada.
    referencia = {
        ("K4", 2): 3, ("K4", 3): 1, ("C3", 3): 2, ("Pata", 3): 3,
        ("Cubo", 2): 4, ("Cubo", 3): 2, ("Dodecaedro", 2): 6,
        ("Dodecaedro", 3): 5, ("Dodecaedro", 5): 4, ("Icosaedro", 5): 4,
    }
    for (nombre, primo), esperado in referencia.items():
        fila = next(entrada for entrada in grafos[nombre]["modulares"]
                    if entrada["p"] == primo)
        if fila["grados_libertad"] != esperado:
            raise AssertionError(
                "los grados de libertad de %s en p=%d no son %d"
                % (nombre, primo, esperado))
    cubo_dos = next(entrada for entrada in grafos["Cubo"]["modulares"]
                    if entrada["p"] == 2)
    if cubo_dos["factor_igual_a_valoracion"]:
        raise AssertionError(
            "el cubo deberia separar factores ciclicos de valoracion")


def auditar_torsion_dual():
    """H_ZK_75: el grupo critico de los pares duales platonicos."""
    cache = {}

    def informe(nombre):
        if nombre not in cache:
            grafo = GRAFOS_PLATONICOS[nombre]
            cache[nombre] = grupo_critico(
                grafo["nodos"], [tuple(arista) for arista in grafo["aristas"]])
        return cache[nombre]

    pares = []
    for izquierda, derecha in DUALES_PLATONICOS:
        informe_izquierda = informe(izquierda)
        informe_derecha = informe(derecha)
        pares.append({
            "izquierda": izquierda,
            "derecha": derecha,
            "autodual": bool(izquierda == derecha),
            "arboles_izquierda": informe_izquierda["orden"],
            "arboles_derecha": informe_derecha["orden"],
            "orden_igual": bool(informe_izquierda["orden"]
                                == informe_derecha["orden"]),
            "grupo_izquierda": informe_izquierda["estructura"],
            "grupo_derecha": informe_derecha["estructura"],
            "grupo_igual": bool(informe_izquierda["factores_no_triviales"]
                                == informe_derecha["factores_no_triviales"]),
            "exponente_izquierda": informe_izquierda["exponente"],
            "exponente_derecha": informe_derecha["exponente"],
            "exponente_igual": bool(informe_izquierda["exponente"]
                                    == informe_derecha["exponente"]),
        })
    pata = GRAFOS["Pata"]
    contraejemplo = {
        "izquierda": "Pata",
        "derecha": "C9",
        "grupo_pata": grupo_critico(
            pata["nodos"], [tuple(arista) for arista in pata["aristas"]]),
        "grupo_c9": grupo_critico(9, ARISTAS_C9),
    }
    contraejemplo["orden_igual"] = bool(
        contraejemplo["grupo_pata"]["orden"]
        == contraejemplo["grupo_c9"]["orden"])
    contraejemplo["grupo_igual"] = bool(
        contraejemplo["grupo_pata"]["factores_no_triviales"]
        == contraejemplo["grupo_c9"]["factores_no_triviales"])
    resultado = {
        "metodo": "torsion_dual_platonica",
        "campo": "int",
        "pares": pares,
        "contraejemplo": contraejemplo,
        "verificado": True,
    }
    _comprobar_torsion_dual(resultado)
    return resultado


def _comprobar_torsion_dual(resultado):
    if len(resultado["pares"]) != len(DUALES_PLATONICOS):
        raise AssertionError("faltan pares duales platonicos")
    for par in resultado["pares"]:
        if not par["orden_igual"]:
            raise AssertionError(
                "la dualidad de Whitney falla en %s/%s"
                % (par["izquierda"], par["derecha"]))
        if not par["grupo_igual"]:
            raise AssertionError(
                "el grupo critico de %s/%s no coincide"
                % (par["izquierda"], par["derecha"]))
        if not par["exponente_igual"]:
            raise AssertionError(
                "el exponente de %s/%s no coincide"
                % (par["izquierda"], par["derecha"]))
    contraejemplo = resultado["contraejemplo"]
    if not contraejemplo["orden_igual"]:
        raise AssertionError("el contraejemplo deberia igualar arboles")
    if contraejemplo["grupo_igual"]:
        raise AssertionError(
            "el contraejemplo deberia separar los grupos criticos")
    if contraejemplo["grupo_c9"]["orden"] != 9:
        raise AssertionError("el ciclo C9 deberia tener nueve arboles")
    if contraejemplo["grupo_pata"]["orden"] != 9:
        raise AssertionError("la pata deberia tener nueve arboles")


def auditar_exponente_simetria():
    """H_ZK_76: exponente del grupo critico frente al grupo de rotaciones."""
    filas = []
    for nombre in GRAFOS_PLATONICOS:
        grafo = GRAFOS_PLATONICOS[nombre]
        grupo = grupo_critico(
            grafo["nodos"], [tuple(arista) for arista in grafo["aristas"]])
        rotaciones = ROTACIONES_PLATONICAS[nombre]
        exponente = grupo["exponente"]
        filas.append({
            "solido": nombre,
            "estructura": grupo["estructura"],
            "orden": grupo["orden"],
            "exponente": exponente,
            "rotaciones": rotaciones,
            "cumple": bool(exponente == rotaciones),
            "cociente": (rotaciones // exponente
                         if rotaciones % exponente == 0 else None),
        })
    cumplen = sum(1 for fila in filas if fila["cumple"])
    resultado = {
        "metodo": "exponente_simetria_platonica",
        "campo": "int",
        "solidos": filas,
        "cumplen": cumplen,
        "total": len(filas),
        "es_ley": bool(cumplen == len(filas)),
        "verificado": True,
    }
    _comprobar_exponente_simetria(resultado)
    return resultado


def _comprobar_exponente_simetria(resultado):
    solidos = {fila["solido"]: fila for fila in resultado["solidos"]}
    if set(solidos) != set(GRAFOS_PLATONICOS):
        raise AssertionError("faltan o sobran solidos platonicos")
    if not solidos["Cubo"]["cumple"] or not solidos["Octaedro"]["cumple"]:
        raise AssertionError("los solidos de orden 24 deberian cumplir")
    if not solidos["Dodecaedro"]["cumple"]:
        raise AssertionError("el dodecaedro deberia cumplir")
    if not solidos["Icosaedro"]["cumple"]:
        raise AssertionError("el icosaedro deberia cumplir")
    if solidos["Tetraedro"]["cumple"]:
        raise AssertionError(
            "el tetraedro deberia refutar la conjetura")
    if solidos["Tetraedro"]["exponente"] != 4:
        raise AssertionError("el exponente del tetraedro deberia ser 4")
    if solidos["Tetraedro"]["cociente"] != 3:
        raise AssertionError(
            "el cociente del tetraedro deberia ser 3")
    if resultado["es_ley"]:
        raise AssertionError("la conjetura no es una ley")
    if resultado["cumplen"] != 4 or resultado["total"] != 5:
        raise AssertionError("el recuento de la conjetura no es 4/5")


# H_ZK_77: leyes de conservacion mod p y certificado de preimagen entera.


def _aplicar(matriz, vector):
    """``matriz * vector`` en aritmetica entera exacta."""
    return [sum(coeficiente * valor for coeficiente, valor in zip(fila, vector))
            for fila in matriz]


def _resolver_unimodular(transformacion, columna):
    """Resuelve ``U b = columna``; ``U`` unimodular garantiza ``b`` entero."""
    tamano = len(transformacion)
    aumentada = [[Fraction(transformacion[i][j]) for j in range(tamano)]
                 + [Fraction(columna[i])] for i in range(tamano)]
    for pivote in range(tamano):
        fila = next(indice for indice in range(pivote, tamano)
                    if aumentada[indice][pivote] != 0)
        aumentada[pivote], aumentada[fila] = (aumentada[fila],
                                              aumentada[pivote])
        escala = aumentada[pivote][pivote]
        aumentada[pivote] = [valor / escala for valor in aumentada[pivote]]
        for indice in range(tamano):
            if indice != pivote and aumentada[indice][pivote] != 0:
                factor = aumentada[indice][pivote]
                aumentada[indice] = [a - factor * b for a, b in
                                     zip(aumentada[indice],
                                         aumentada[pivote])]
    solucion = [aumentada[i][tamano] for i in range(tamano)]
    if any(valor.denominator != 1 for valor in solucion):
        raise AssertionError("la transformacion de Smith no es unimodular")
    return [int(valor) for valor in solucion]


def _es_libre_de_cuadrados(factores, primos=PRIMOS_TORSION):
    """Verdadero si ningun factor invariante es divisible por ``p^2``."""
    for factor in factores:
        for p in primos:
            if factor > 1 and factor % (p * p) == 0:
                return False
    return True


def leyes_conservacion(nodos, aristas, primos=PRIMOS_TORSION):
    """H_ZK_77: filas de ``U`` que anulan ``L~`` modulo ``p``.

    Para cada factor invariante ``d_i`` y cada primo ``p | d_i``, la fila
    ``i`` de la transformacion unimodular ``U`` cumple
    ``U_i L~ = d_i * (V^{-1})_i``, luego es nula sobre ``F_p``: es una ley de
    conservacion que todo objetivo alcanzable debe satisfacer.
    """
    if _componentes(nodos, aristas) != 1:
        raise ValueError("las leyes exigen una grafica conexa")
    completo = _laplaciano_entero(nodos, aristas)
    reducido = [fila[:-1] for fila in completo[:-1]]
    factores, transformacion = _smith_con_transformacion(reducido)
    leyes = []
    for indice, factor in enumerate(factores):
        for p in primos:
            if factor % p:
                continue
            fila = [valor % p for valor in transformacion[indice]]
            anula = all(sum(fila[k] * reducido[k][j]
                            for k in range(len(reducido))) % p == 0
                        for j in range(len(reducido)))
            leyes.append({
                "divisor": factor,
                "primo": p,
                "fila": fila,
                "anula": bool(anula),
            })
    return {
        "factores_invariantes": list(factores),
        "estructura": _estructura_abeliana(factores),
        "transformacion": [list(fila) for fila in transformacion],
        "reducido": [list(fila) for fila in reducido],
        "leyes": leyes,
    }


def _informe_obstruccion(nombre, nodos, aristas, primos=PRIMOS_TORSION):
    """Fila de H_ZK_77 para una grafica conexa."""
    informe = leyes_conservacion(nodos, aristas, primos)
    factores = informe["factores_invariantes"]
    transformacion = informe["transformacion"]
    leyes = informe["leyes"]
    dimension = len(informe["reducido"])

    def tiene_preimagen(objetivo):
        transformado = _aplicar(transformacion, objetivo)
        return all(transformado[i] % factor == 0
                   for i, factor in enumerate(factores))

    def cumple_leyes(objetivo):
        return all(sum(ley["fila"][k] * objetivo[k]
                       for k in range(dimension)) % ley["primo"] == 0
                   for ley in leyes)

    objetivos = []
    for indice in range(dimension):
        columna = _resolver_unimodular(
            transformacion,
            [1 if k == indice else 0 for k in range(dimension)])
        for multiplo in range(1, MULTIPLOS_OBJETIVOS + 1):
            objetivos.append([multiplo * valor for valor in columna])
    pares = [(tiene_preimagen(objetivo), cumple_leyes(objetivo))
             for objetivo in objetivos]
    discrepancias = sum(1 for exacto, cumple in pares if exacto != cumple)
    libre = _es_libre_de_cuadrados(factores, primos)
    return {
        "nodos": nodos,
        "factores_invariantes": factores,
        "estructura": informe["estructura"],
        "leyes": len(leyes),
        "leyes_validas": all(ley["anula"] for ley in leyes),
        "libre_cuadrados": bool(libre),
        "objetivos": len(objetivos),
        "discrepancias": discrepancias,
        "exacto_implica_ley": all(cumple for exacto, cumple in pares if exacto),
        "ley_implica_exacto": all(exacto for exacto, cumple in pares
                                  if cumple),
        "cabecera": nombre,
    }


def _testigo_k4(primos=PRIMOS_TORSION):
    """Primer objetivo de ``K_4`` que satisface las leyes y no es alcanzable."""
    grafo = GRAFOS["K4"]
    nodos = grafo["nodos"]
    aristas = [tuple(arista) for arista in grafo["aristas"]]
    informe = leyes_conservacion(nodos, aristas, primos)
    factores = informe["factores_invariantes"]
    transformacion = informe["transformacion"]
    reducido = informe["reducido"]
    leyes = informe["leyes"]
    for indice in range(len(reducido)):
        columna = _resolver_unimodular(
            transformacion, [1 if k == indice else 0
                             for k in range(len(reducido))])
        for multiplo in range(1, MULTIPLOS_OBJETIVOS + 1):
            objetivo = [multiplo * valor for valor in columna]
            cumple = all(sum(ley["fila"][k] * objetivo[k]
                             for k in range(len(objetivo)))
                         % ley["primo"] == 0 for ley in leyes)
            if not cumple:
                continue
            if _hay_preimagen_entera(reducido, objetivo):
                continue
            doble = [2 * valor for valor in objetivo]
            return {
                "grafo": "K4",
                "objetivo": objetivo,
                "imagen": _aplicar(transformacion, objetivo),
                "factores_invariantes": factores,
                "leyes": [{"primo": ley["primo"], "fila": ley["fila"]}
                          for ley in leyes],
                "leyes_satisfechas": True,
                "doble": doble,
                "imagen_doble": _aplicar(transformacion, doble),
                "doble_solubles": _hay_preimagen_entera(reducido, doble),
            }
    raise AssertionError("K4 deberia exhibir un testigo de la obstruccion p^2")


def auditar_obstruccion():
    """H_ZK_77: leyes mod p como certificado de preimagen entera."""
    grafos = {}
    for nombre in GRAFOS_JACOBIANO:
        grafo = GRAFOS[nombre]
        grafos[nombre] = _informe_obstruccion(
            nombre, grafo["nodos"],
            [tuple(arista) for arista in grafo["aristas"]])
    for nombre, grafo in GRAFOS_PLATONICOS.items():
        grafos[nombre] = _informe_obstruccion(
            nombre, grafo["nodos"],
            [tuple(arista) for arista in grafo["aristas"]])
    resultado = {
        "metodo": "obstruccion_conservacion_modular",
        "campo": "int",
        "primos": list(PRIMOS_TORSION),
        "multiplos": MULTIPLOS_OBJETIVOS,
        "grafos": grafos,
        "leyes_total": sum(informe["leyes"] for informe in grafos.values()),
        "objetivos_total": sum(informe["objetivos"]
                               for informe in grafos.values()),
        "discrepancias_total": sum(informe["discrepancias"]
                                   for informe in grafos.values()),
        "libres_de_cuadrados": sum(1 for informe in grafos.values()
                                  if informe["libre_cuadrados"]),
        "testigo": _testigo_k4(),
        "verificado": True,
    }
    _comprobar_obstruccion(resultado)
    return resultado


def _comprobar_obstruccion(resultado):
    grafos = resultado["grafos"]
    esperados = set(GRAFOS_JACOBIANO) | set(GRAFOS_PLATONICOS)
    if set(grafos) != esperados:
        raise AssertionError("faltan o sobran graficas de la obstruccion")
    for nombre, informe in grafos.items():
        if not informe["leyes_validas"]:
            raise AssertionError("%s tiene una ley que no anula L~" % nombre)
        if not informe["exacto_implica_ley"]:
            raise AssertionError(
                "%s viola una ley con un objetivo alcanzable" % nombre)
        if informe["ley_implica_exacto"] != informe["libre_cuadrados"]:
            raise AssertionError(
                "el certificado de %s no coincide con la libertad de "
                "cuadrados" % nombre)
        if informe["libre_cuadrados"] and informe["discrepancias"]:
            raise AssertionError(
                "%s separa objetivos con el grupo libre de cuadrados"
                % nombre)
    if resultado["leyes_total"] != 41:
        raise AssertionError("el corpus deberia sumar 41 leyes")
    if resultado["objetivos_total"] != 384:
        raise AssertionError("el corpus deberia sumar 384 objetivos")
    if resultado["discrepancias_total"] != 23:
        raise AssertionError("el corpus deberia sumar 23 discrepancias")
    if resultado["libres_de_cuadrados"] != 3:
        raise AssertionError("solo tres grupos deberian ser libres de "
                             "cuadrados")
    if grafos["K4"]["leyes"] != 2 or grafos["Cubo"]["leyes"] != 4:
        raise AssertionError("el recuento de leyes no cuadra")
    if grafos["Dodecaedro"]["leyes"] != 12:
        raise AssertionError("el dodecaedro deberia tener doce leyes")
    testigo = resultado["testigo"]
    if testigo["leyes_satisfechas"] is not True:
        raise AssertionError("el testigo deberia satisfacer las leyes")
    if not testigo["doble_solubles"]:
        raise AssertionError("el doble del testigo deberia ser alcanzable")
    if _hay_preimagen_entera(
            leyes_conservacion(4, [tuple(arista)
                                   for arista in GRAFOS["K4"]["aristas"]])["reducido"],
            testigo["objetivo"]):
        raise AssertionError("el testigo no deberia tener preimagen entera")

