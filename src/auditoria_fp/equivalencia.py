"""Equivalencia bilateral de ideales de frontera (H_ZK_16).

Dos sistemas de restricciones pueden describir el mismo comportamiento
externo aunque sus variables internas y sus generadores difieran. Para un
sistema con variables internas ``I`` y variables de frontera ``F`` se calcula
la base de eliminacion reducida

    G_ext = G interseccion F_p[F],

que genera el ideal de todas las consecuencias polinomiales observables sobre
la frontera (teorema de eliminacion). Dos sistemas son equivalentes sobre la
frontera cuando sus ideales de eliminacion coinciden:

    <G_ext^(1)> = <G_ext^(2)>  en  F_p[F].

El certificado incluye las dos inclusiones mediante cofactores explicitos:

    g = sum_i h_i * g_ext^(2)_i    y    h = sum_j k_j * g_ext^(1)_j,

comprobadas en el anillo de frontera. Si la equivalencia falla se exhibe un
testigo separador algebraico: un polinomio que pertenece a un ideal y no al
otro, junto con el resto distinto de cero de la division.

Tambien se puede certificar la diferencia de *esquema* en una
especializacion: dos sistemas con la misma clausura de Zariski pueden diferir
al fijar una entrada. Se especializa la frontera, se calcula la dimension
exacta del cociente y las salidas racionales; asi se distingue una
``ambiguedad_de_salida`` (varias salidas) de una ``maleabilidad_benigna``
(una sola salida con variables internas libres).

Todo es ``int`` exacto, sin ``float``, sin red y sin reloj.
"""

from .cociente import certificado_cociente
from .eliminacion import especializar, ideal_eliminacion
from .nullstellensatz import (MAX_PASOS_GROEBNER, deserializar_polinomio,
                              serializar_polinomio, serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger, dividir,
                         gcd_con_xp_x, normalizar, termino_principal)
from .stickelberger import raices_de_polinomio

LIMITE_VARIABLES_EQUIVALENCIA = 14


def _complemento(k, internas):
    conjunto = set(internas)
    return [i for i in range(k) if i not in conjunto]


def _dimension_sistema(generadores):
    for f in generadores:
        for monomio in f:
            return len(monomio)
    return 0


def _validar_sistema(generadores, k, internas, vars_ext):
    if not isinstance(k, int) or k < 1:
        raise ValueError("k debe ser un entero positivo")
    if k > LIMITE_VARIABLES_EQUIVALENCIA:
        raise PresupuestoAgotado(
            "demasiadas variables para la equivalencia")
    internas = list(internas)
    vars_ext = list(vars_ext)
    for nombre, bloque in (("internas", internas),
                           ("frontera", vars_ext)):
        for indice in bloque:
            if type(indice) is not int or not 0 <= indice < k:
                raise ValueError("%s: variable fuera de rango" % nombre)
        if len(set(bloque)) != len(bloque):
            raise ValueError("%s: variables repetidas" % nombre)
    if set(internas) & set(vars_ext):
        raise ValueError("los bloques se solapan")
    if set(internas) | set(vars_ext) != set(range(k)):
        raise ValueError("los bloques deben cubrir todas las variables")
    if not internas:
        raise ValueError("no hay variables internas que eliminar")
    if not vars_ext:
        raise ValueError("no hay variables de frontera")
    for f in generadores:
        for monomio in f:
            if len(monomio) != k:
                raise ValueError("dimension de generador incompatible")
    return internas, vars_ext


def _reindexar_frontera(f, k, internas, vars_ext, p):
    """Pasa un eliminador a coordenadas comunes de la frontera."""
    externas = _complemento(k, internas)
    if set(externas) != set(vars_ext):
        raise ValueError("la frontera no coincide con las variables libres")
    g = {}
    for monomio, coef in f.items():
        nuevo = tuple(monomio[indice] for indice in externas)
        g[nuevo] = (g.get(nuevo, 0) + coef) % p
    return normalizar(g, p)


def _inclusion(origen, destino, p):
    registros = []
    completa = True
    for g in origen:
        cofactores, resto = dividir(g, destino, p)
        pertenece = not resto
        if not pertenece:
            completa = False
        registros.append({
            "polinomio": serializar_polinomio(g),
            "cofactores": [serializar_polinomio(h) for h in cofactores],
            "resto": serializar_polinomio(resto),
            "pertenece": pertenece,
        })
    return completa, registros


def _coeficientes_univariados(f, posicion):
    if not f:
        return []
    grado = max(m[posicion] for m in f)
    coeficientes = [0] * (grado + 1)
    for monomio, coef in f.items():
        if any(exponente for i, exponente in enumerate(monomio)
               if i != posicion):
            raise AssertionError("el eliminador no es univariado")
        coeficientes[monomio[posicion]] = coef
    return coeficientes


def analizar_especializacion(generadores, k, asignaciones, salida, p,
                             max_pasos=MAX_PASOS_GROEBNER):
    """Especializa la frontera y clasifica las salidas racionales."""
    if not isinstance(asignaciones, dict):
        raise ValueError("las asignaciones deben ser un diccionario")
    especializados, libres = especializar(
        generadores, k, asignaciones, p)
    if salida in asignaciones:
        return {
            "asignacion": [[i, asignaciones[i] % p]
                           for i in sorted(asignaciones)],
            "libres": libres,
            "especializado": serializar_sistema(especializados),
            "dimension": 0,
            "dimension_positiva": False,
            "salidas": [asignaciones[salida] % p],
            "base_salida": [],
            "estado": "salida_fijada",
        }
    if salida not in libres:
        raise ValueError("variable de salida fuera de la frontera")
    posicion = libres.index(salida)
    G = buchberger(especializados, p, max_pasos)
    unitario = any(g == {(0,) * len(libres): 1} for g in G)
    if unitario:
        dimension = 0
        positivo = False
    else:
        certificado = certificado_cociente(
            especializados, len(libres), p, max_pasos)
        dimension = certificado["dimension"]
        positivo = certificado["dimension_positiva"]

    if unitario:
        base_salida = []
    elif len(libres) == 1:
        base_salida = list(G)
    else:
        internas = [i for i in range(len(libres)) if i != posicion]
        eliminacion = ideal_eliminacion(
            especializados, len(libres), internas, [posicion], p, max_pasos)
        base_salida = [deserializar_polinomio(f)
                       for f in eliminacion["eliminacion"]]

    salidas = None
    estado = "salida_libre"
    if unitario:
        salidas = []
        estado = "sin_punto"
    elif base_salida:
        polinomios = [_coeficientes_univariados(f, posicion)
                      for f in base_salida]
        polinomios = [f for f in polinomios if f]
        gcd_total = []
        for polinomio in polinomios:
            if not gcd_total:
                gcd_total = polinomio
            else:
                from .polinomios import gcd_univariado
                gcd_total = gcd_univariado(gcd_total, polinomio, p)
        grado_gcd = len(gcd_total) - 1
        if grado_gcd <= 0:
            salidas = []
            estado = "sin_punto_fp"
        else:
            raiz_pol = gcd_con_xp_x(gcd_total, p)
            salidas = raices_de_polinomio(raiz_pol, p)
            if len(salidas) >= 2:
                estado = "ambiguedad_de_salida"
            elif positivo:
                estado = "maleabilidad_benigna"
            elif dimension == 1:
                estado = "unico_algebraico_global"
            elif not salidas:
                estado = "sin_punto_fp"
            else:
                estado = "unico_en_fp_no_en_clausura"

    return {
        "asignacion": [[i, asignaciones[i] % p]
                       for i in sorted(asignaciones)],
        "libres": libres,
        "especializado": serializar_sistema(especializados),
        "dimension": dimension,
        "dimension_positiva": positivo,
        "salidas": salidas,
        "base_salida": serializar_sistema(base_salida),
        "estado": estado,
    }


def equivalencia_frontera(gen_1, gen_2, vars_int_1, vars_int_2, vars_ext, p,
                          max_pasos=MAX_PASOS_GROEBNER,
                          especializaciones=None, nombres=None):
    """Certifica la equivalencia bilateral de dos sistemas en la frontera."""
    k_1 = _dimension_sistema(gen_1)
    k_2 = _dimension_sistema(gen_2)
    if not gen_1 or not gen_2:
        raise ValueError("hacen falta generadores en ambos sistemas")
    internas_1, externas = _validar_sistema(gen_1, k_1, vars_int_1, vars_ext)
    internas_2, externas_2 = _validar_sistema(
        gen_2, k_2, vars_int_2, vars_ext)
    if externas != externas_2:
        raise ValueError("las fronteras no coinciden")
    gen_1 = [normalizar(f, p) for f in gen_1]
    gen_2 = [normalizar(f, p) for f in gen_2]

    elim_1 = ideal_eliminacion(
        gen_1, k_1, internas_1, externas, p, max_pasos)
    elim_2 = ideal_eliminacion(
        gen_2, k_2, internas_2, externas_2, p, max_pasos)
    base_1 = [_reindexar_frontera(
        deserializar_polinomio(f), k_1, internas_1, externas, p)
        for f in elim_1["eliminacion"]]
    base_2 = [_reindexar_frontera(
        deserializar_polinomio(f), k_2, internas_2, externas_2, p)
        for f in elim_2["eliminacion"]]

    inclusion_1, registros_1 = _inclusion(base_1, base_2, p)
    inclusion_2, registros_2 = _inclusion(base_2, base_1, p)
    equivalentes = inclusion_1 and inclusion_2

    testigo = None
    if not equivalentes:
        for origen, registros in ((1, registros_1), (2, registros_2)):
            for registro in registros:
                if not registro["pertenece"]:
                    testigo = {
                        "origen": origen,
                        "polinomio": registro["polinomio"],
                        "resto": registro["resto"],
                    }
                    break
            if testigo is not None:
                break

    especializaciones_resultado = []
    for solicitud in (especializaciones or []):
        if not isinstance(solicitud, dict):
            raise ValueError("especializacion invalida")
        variable = solicitud.get("variable")
        valor = solicitud.get("valor")
        salida = solicitud.get("salida")
        if (type(variable) is not int or not 0 <= variable < k_1
                or type(valor) is not int or not 0 <= valor < p
                or type(salida) is not int):
            raise ValueError("especializacion fuera de rango")
        resultado_1 = analizar_especializacion(
            gen_1, k_1, {variable: valor}, salida, p, max_pasos)
        resultado_2 = analizar_especializacion(
            gen_2, k_2, {variable: valor}, salida, p, max_pasos)
        especializaciones_resultado.append({
            "variable": variable,
            "valor": valor,
            "salida": salida,
            "sistema_1": resultado_1,
            "sistema_2": resultado_2,
            "difieren": (resultado_1["estado"] != resultado_2["estado"]
                         or resultado_1["salidas"] != resultado_2["salidas"]),
        })

    nombres = nombres or {}
    return {
        "metodo": "equivalencia_frontera_cofactores",
        "p": p,
        "max_pasos": max_pasos,
        "vars_ext": list(externas),
        "sistema_1": {
            "nombre": nombres.get("sistema_1"),
            "k": k_1,
            "internas": internas_1,
            "frontera": list(externas),
            "generadores": serializar_sistema(gen_1),
            "eliminacion": elim_1,
            "base_frontera": [serializar_polinomio(f) for f in base_1],
        },
        "sistema_2": {
            "nombre": nombres.get("sistema_2"),
            "k": k_2,
            "internas": internas_2,
            "frontera": list(externas_2),
            "generadores": serializar_sistema(gen_2),
            "eliminacion": elim_2,
            "base_frontera": [serializar_polinomio(f) for f in base_2],
        },
        "equivalencia": {
            "equivalentes": equivalentes,
            "inclusion_1_en_2": registros_1,
            "inclusion_2_en_1": registros_2,
            "testigo_separador": testigo,
        },
        "especializaciones": especializaciones_resultado,
    }


__all__ = [
    "LIMITE_VARIABLES_EQUIVALENCIA",
    "analizar_especializacion",
    "equivalencia_frontera",
]
