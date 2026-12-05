"""Homologia de Koszul ``H_1(K_bullet(F))`` y especializacion de Noether.

Para una sucesion ``F = (f_1, ..., f_c)`` en ``R = F_p[x_1, ..., x_k]`` el
complejo de Koszul ``K_bullet(F)`` es

    K_2 = R^{binom(c, 2)} --d_2--> K_1 = R^c --d_1--> R,

con ``d_1(e_i) = f_i`` y ``d_2(e_{ij}) = f_j e_i - f_i e_j``. Las imagenes
``kappa_{ij} = f_j e_i - f_i e_j`` son las sizigias triviales de Koszul y

    H_1(K_bullet(F)) = ker(d_1) / im(d_2) = Syz_1(F) / K_2(F).

La sucesion ``F`` es regular (es decir, ``I = (F)`` es interseccion completa
con ``c = codim(I)``) si y solo si ``H_1(K_bullet(F)) = 0`` para el anillo
``R``; este modulo certifica esa anulacion reduciendo una base de ``Syz_1(F)``
modulo el submodulo generado por las ``kappa_{ij}`` con bases de Groebner de
modulos y division exacta.

Ademas ``especializar_fibra_noether`` elige un conjunto ``U`` de ``d``
variables algebraicamente independientes modulo ``I`` (``d = dim R/I``), fija
``u_0`` en ``F_p^d`` y certifica que la fibra ``I_{u_0}`` es cero-dimensional
y que su multiplicidad de Hilbert-Samuel coincide con la global. La igualdad
de multiplicidades es la huella medible de que la familia se comporta como
una normalizacion de Noether plana en ``u_0``; cuando falla se reporta como
frontera explicita.

Todo se calcula con ``int`` y polinomios exactos; cero ``float``, cero red y
cero reloj.
"""

from itertools import combinations

from .aritmetica import es_primo, inv_mod, rango
from .eliminacion import especializar, permutar_variables, despermutar_variables
from .hilbert import auditar_hilbert
from .nullstellensatz import (MAX_PASOS_GROEBNER, deserializar_polinomio,
                              serializar_polinomio, serializar_sistema)
from .polinomios import (PresupuestoAgotado, buchberger, cociente_monomios,
                         divisible, escala, normalizar, restar,
                         termino_principal)
from .sizigias import sizigias_ideales
from .stickelberger import certificado_krull

LIMITE_VECTORES = 64
LIMITE_PASOS_MODULO = 200000


# ---------------------------------------------------------------------------
# Aritmetica de modulos libres R^m: vectores de polinomios.
# ---------------------------------------------------------------------------

def _vector_normalizado(vector, p):
    return tuple(normalizar(f, p) for f in vector)


def _vector_cero(vector):
    return all(not f for f in vector)


def _vector_termino_principal(vector, orden="lex"):
    """Termino principal del modulo: monomio lex y luego indice."""
    mejor = None
    for indice, f in enumerate(vector):
        if not f:
            continue
        monomio, coeficiente = termino_principal(f, orden)
        clave = (monomio, indice)
        if mejor is None or clave > mejor[0]:
            mejor = (clave, indice, monomio, coeficiente)
    if mejor is None:
        return None
    return mejor[1], mejor[2], mejor[3]


def _vector_escalar(vector, monomio, coeficiente, p):
    salida = []
    for f in vector:
        g = {}
        for exponentes, coef in f.items():
            nuevo = tuple(a + b for a, b in zip(exponentes, monomio))
            g[nuevo] = (g.get(nuevo, 0) + coef * coeficiente) % p
        salida.append({m: c for m, c in g.items() if c})
    return tuple(salida)


def _vector_restar(a, b, p):
    if len(a) != len(b):
        raise ValueError("vectores de distinta longitud")
    return tuple(restar(x, y, p) for x, y in zip(a, b))


def _vector_dividir(vector, base, p, max_pasos=LIMITE_PASOS_MODULO):
    """Forma normal de ``vector`` modulo el submodulo generado por ``base``."""
    vector = _vector_normalizado(vector, p)
    resto = tuple({} for _ in vector)
    pasos = 0
    while True:
        principal = _vector_termino_principal(vector)
        if principal is None:
            break
        indice, monomio, coeficiente = principal
        reducido = False
        for generador in base:
            cabecera = _vector_termino_principal(generador)
            if cabecera is None:
                continue
            j, monomio_g, coeficiente_g = cabecera
            if j != indice or not divisible(monomio, monomio_g):
                continue
            factor = cociente_monomios(monomio, monomio_g)
            multiplicador = (coeficiente * inv_mod(coeficiente_g, p)) % p
            vector = _vector_restar(
                vector,
                _vector_escalar(generador, factor, multiplicador, p), p)
            reducido = True
            pasos += 1
            break
        if not reducido:
            f = dict(vector[indice])
            del f[monomio]
            vector = tuple(f if k == indice else vector[k]
                           for k in range(len(vector)))
            r = dict(resto[indice])
            r[monomio] = (r.get(monomio, 0) + coeficiente) % p
            if not r[monomio]:
                del r[monomio]
            resto = tuple(r if k == indice else resto[k]
                          for k in range(len(resto)))
            pasos += 1
        if pasos > max_pasos:
            raise PresupuestoAgotado(
                "demasiados pasos en la division de modulos")
    return resto


def _vector_s_polinomio(a, b, p):
    cabecera_a = _vector_termino_principal(a)
    cabecera_b = _vector_termino_principal(b)
    if cabecera_a is None or cabecera_b is None:
        return None
    i, monomio_a, coeficiente_a = cabecera_a
    j, monomio_b, coeficiente_b = cabecera_b
    if i != j:
        return None
    lcm = tuple(max(x, y) for x, y in zip(monomio_a, monomio_b))
    factor_a = cociente_monomios(lcm, monomio_a)
    factor_b = cociente_monomios(lcm, monomio_b)
    primero = _vector_escalar(a, factor_a, inv_mod(coeficiente_a, p), p)
    segundo = _vector_escalar(b, factor_b, inv_mod(coeficiente_b, p), p)
    return _vector_restar(primero, segundo, p)


def _vector_buchberger(generadores, p, max_pasos=MAX_PASOS_GROEBNER):
    """Base de Groebner del submodulo generado por ``generadores``."""
    base = [g for g in generadores if not _vector_cero(g)]
    pares = [(i, j) for j in range(len(base)) for i in range(j)]
    pasos = 0
    while pares:
        i, j = pares.pop(0)
        s = _vector_s_polinomio(base[i], base[j], p)
        if s is None:
            continue
        resto = _vector_dividir(s, base, p)
        if not _vector_cero(resto):
            base.append(resto)
            nuevo = len(base) - 1
            pares.extend((k, nuevo) for k in range(nuevo))
        pasos += 1
        if pasos > max_pasos:
            raise PresupuestoAgotado(
                "demasiados pasos en la base de Groebner del modulo")
    return base


def _generadores_koszul(generadores, p):
    """Sizigias triviales ``kappa_{ij} = f_j e_i - f_i e_j``."""
    c = len(generadores)
    salida = []
    for i, j in combinations(range(c), 2):
        vector = [{} for _ in range(c)]
        vector[i] = dict(generadores[j])
        vector[j] = escala(generadores[i], (p - 1) % p, p)
        salida.append(_vector_normalizado(vector, p))
    return salida


def _combinacion_sizigia(coeficientes, generadores, p):
    """``sum_i s_i f_i``; el cero certifica que ``s`` es una sizigia."""
    total = {}
    for coef, factor in zip(coeficientes, generadores):
        for exponentes, valor in factor.items():
            for exponentes_s, valor_s in coef.items():
                nuevo = tuple(a + b for a, b in
                              zip(exponentes, exponentes_s))
                total[nuevo] = (total.get(nuevo, 0) + valor * valor_s) % p
    return {m: c for m, c in total.items() if c}


def _rango_formas(vectores, p):
    """Rango sobre ``F_p`` de una lista de vectores de polinomios."""
    columnas = {}
    filas = []
    for vector in vectores:
        fila = []
        for indice, f in enumerate(vector):
            for monomio, coef in sorted(f.items()):
                clave = (indice, monomio)
                if clave not in columnas:
                    columnas[clave] = len(columnas)
                fila.append((columnas[clave], coef % p))
        filas.append(fila)
    if not filas or not columnas:
        return 0
    matriz = [[0] * len(columnas) for _ in filas]
    for i, fila in enumerate(filas):
        for columna, coef in fila:
            matriz[i][columna] = coef
    return rango(matriz, p)


def _validar_sistema(generadores, k, p):
    if type(k) is not int or k < 1:
        raise ValueError("k debe ser un entero positivo")
    if type(p) is not int or not es_primo(p):
        raise ValueError("p debe ser primo")
    if not isinstance(generadores, (list, tuple)) or not generadores:
        raise ValueError("se requiere al menos un generador")
    if len(generadores) > LIMITE_VECTORES:
        raise PresupuestoAgotado("demasiados generadores")
    salida = []
    for f in generadores:
        if not isinstance(f, dict):
            raise ValueError("generador invalido")
        for monomio, coef in f.items():
            if len(monomio) != k:
                raise ValueError("monomio de dimension incorrecta")
            if type(coef) is not int:
                raise ValueError("coeficiente no entero")
        g = normalizar(f, p)
        if not g:
            raise ValueError("generador nulo")
        salida.append(g)
    return salida


# ---------------------------------------------------------------------------
# H_ZK_23a: homologia de Koszul.
# ---------------------------------------------------------------------------

def auditar_koszul(generadores, variables, p, max_pasos=MAX_PASOS_GROEBNER):
    """Certificado de ``H_1(K_bullet(F)) = Syz_1(F) / K_2(F)``.

    Devuelve las sizigias de Koszul ``kappa_{ij}`` con su identidad
    ``sum_k kappa_{ij,k} f_k = 0`` verificada, la base de Groebner del
    submodulo ``K_2(F)``, la reduccion exacta de cada generador de
    ``Syz_1(F)`` a su forma normal y el rango sobre ``F_p`` de las formas
    normales no nulas. El rango es ``0`` exactamente cuando la sucesion se
    comporta como regular; el criterio de interseccion completa exige ademas
    ``c = codim(I)``.
    """
    k = variables
    generadores = _validar_sistema(generadores, k, p)
    c = len(generadores)

    koszul = _generadores_koszul(generadores, p)
    identidades = []
    for vector in koszul:
        total = _combinacion_sizigia(vector, generadores, p)
        identidades.append(not total)
    if not all(identidades):
        raise AssertionError("una sizigia de Koszul no se anula")

    base_modulo = _vector_buchberger(koszul, p, max_pasos)

    sizigias = sizigias_ideales(generadores, k, p, max_pasos)
    registros = []
    formas_no_nulas = []
    for indice, registro in enumerate(sizigias["sizigias"]):
        coeficientes = tuple(
            deserializar_polinomio(c, p) for c in registro["coeficientes"])
        if len(coeficientes) != c:
            raise AssertionError("sizigia con numero de coeficientes erroneo")
        if _combinacion_sizigia(coeficientes, generadores, p):
            raise AssertionError("la sizigia declarada no se anula")
        forma = _vector_dividir(coeficientes, base_modulo, p)
        no_nula = not _vector_cero(forma)
        if no_nula:
            formas_no_nulas.append(forma)
        registros.append({
            "indice": indice,
            "coeficientes": list(registro["coeficientes"]),
            "normal_forma": [serializar_polinomio(f) for f in forma],
            "normal_forma_no_nula": no_nula,
            "identidad_sizigia": True,
        })

    dim_h1 = _rango_formas(formas_no_nulas, p)
    indices_no_koszul = [r["indice"] for r in registros if
                         r["normal_forma_no_nula"]]
    krull = certificado_krull(generadores, k, p, max_pasos)
    dimension = krull["dimension"]
    codimension = (k - dimension) if dimension >= 0 else None
    interseccion_completa = bool(
        not krull["ideal_unitario"] and dim_h1 == 0
        and codimension is not None and c == codimension)

    testigo = None
    for registro in registros:
        if registro["normal_forma_no_nula"]:
            testigo = {
                "indice": registro["indice"],
                "coeficientes": registro["coeficientes"],
                "normal_forma": registro["normal_forma"],
                "identidad_sizigia": True,
                "no_pertenece_a_k2": True,
            }
            break

    return {
        "metodo": "koszul_h1_bases_groebner_modulos",
        "k": k,
        "p": p,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "num_generadores": c,
        "num_koszul": len(koszul),
        "generadores_koszul": [[serializar_polinomio(f) for f in vector]
                               for vector in koszul],
        "identidades_verificadas": all(identidades),
        "base_modulo_koszul": [[serializar_polinomio(f) for f in vector]
                               for vector in base_modulo],
        "sizigias": registros,
        "num_sizigias": len(registros),
        "indices_no_koszul": indices_no_koszul,
        "num_no_koszul": len(indices_no_koszul),
        "dim_h1_koszul": dim_h1,
        "dimension_krull": dimension,
        "codimension": codimension,
        "es_interseccion_completa": interseccion_completa,
        "testigo_no_koszul": testigo,
        "verificado": True,
    }


# ---------------------------------------------------------------------------
# H_ZK_23b: fibra de Noether.
# ---------------------------------------------------------------------------

def _eliminacion_y_finitud(generadores, k, libres, p, max_pasos):
    """``I interseccion F_p[U]`` y relaciones monicas de finitud."""
    restantes = [i for i in range(k) if i not in set(libres)]
    orden = restantes + list(libres)
    permutados = [permutar_variables(f, orden, p) for f in generadores]
    base = buchberger(permutados, p, max_pasos=max_pasos)
    n_restantes = len(restantes)
    eliminacion = []
    monicas = {}
    for g in base:
        if not g:
            continue
        if all(all(monomio[pos] == 0 for pos in range(n_restantes))
               for monomio in g):
            eliminacion.append(despermutar_variables(g, orden, k, p))
            continue
        monomio, _ = termino_principal(g)
        for pos in range(n_restantes):
            if monomio[pos] > 0 and all(
                    monomio[otro] == 0 for otro in range(k) if otro != pos):
                monicas[pos] = despermutar_variables(g, orden, k, p)
    return {
        "restantes": restantes,
        "orden": orden,
        "base_permutada": base,
        "generadores_eliminacion": eliminacion,
        "variables_con_relacion_monica": sorted(
            restantes[pos] for pos in monicas),
        "relaciones_monicas": {
            str(restantes[pos]): serializar_polinomio(f)
            for pos, f in sorted(monicas.items())},
    }


def especializar_fibra_noether(generadores, variables, p, libres=None,
                               valores=None, max_pasos=MAX_PASOS_GROEBNER):
    """Especializa una fibra ``I_{u_0}`` y mide su multiplicidad.

    ``libres`` es un conjunto de ``d = dim R/I`` variables algebraicamente
    independientes modulo ``I``; si se omite se usa el conjunto maximal libre
    de ``H_ZK_13``. ``valores`` fija ``u_0`` (por defecto ``2`` en cada
    coordenada). El certificado comprueba ``I interseccion F_p[U] = 0``,
    ``dim I_{u_0} = 0`` y ``e(R/I_{u_0}) = e(R/I)``. La coincidencia de
    multiplicidades se cumple en las familias planas medidas y falla en las
    fronteras no planas documentadas.
    """
    k = variables
    generadores = _validar_sistema(generadores, k, p)
    krull = certificado_krull(generadores, k, p, max_pasos)
    if krull["ideal_unitario"]:
        raise ValueError("el ideal es unitario: no hay fibra que medir")
    dimension = krull["dimension"]
    if dimension < 1:
        raise ValueError("se requiere dimension de Krull al menos 1")

    if libres is None:
        conjunto = list(krull["conjunto_maximal_libre"])
        origen = "H_ZK_13"
    else:
        if not isinstance(libres, (list, tuple)):
            raise ValueError("libres debe ser una lista de indices")
        conjunto = []
        for indice in libres:
            if type(indice) is not int or not 0 <= indice < k:
                raise ValueError("variable libre fuera de rango")
            if indice in conjunto:
                raise ValueError("variable libre repetida")
            conjunto.append(indice)
        conjunto.sort()
        origen = "explicito"
    if len(conjunto) != dimension:
        raise ValueError(
            "el conjunto libre tiene %d variables y la dimension es %d"
            % (len(conjunto), dimension))

    finitud = _eliminacion_y_finitud(
        generadores, k, conjunto, p, max_pasos)
    independiente = not finitud["generadores_eliminacion"]

    if valores is None:
        asignados = [2] * dimension
    else:
        if not isinstance(valores, (list, tuple)) or len(valores) != dimension:
            raise ValueError("valores debe tener una entrada por variable")
        asignados = []
        for valor in valores:
            if type(valor) is not int or not 0 <= valor < p:
                raise ValueError("valor de especializacion fuera de F_p")
            asignados.append(valor)

    asignaciones = {conjunto[i]: asignados[i] for i in range(dimension)}
    fibra, restantes = especializar(generadores, k, asignaciones, p)
    fibra = [f for f in fibra if f]
    hilbert_global = auditar_hilbert(generadores, k, p, max_pasos)
    hilbert_fibra = auditar_hilbert(fibra, len(restantes), p, max_pasos)
    multiplicidad_global = hilbert_global["multiplicidad"]
    multiplicidad_fibra = hilbert_fibra["multiplicidad"]
    dimension_fibra = hilbert_fibra["dimension_krull"]
    igual = (dimension_fibra == 0
             and multiplicidad_fibra == multiplicidad_global)
    plano = bool(independiente and igual)

    return {
        "metodo": "fibra_noether_especializacion_exacta",
        "k": k,
        "p": p,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "dimension_krull": dimension,
        "conjunto_libre": conjunto,
        "origen_conjunto_libre": origen,
        "valores": asignados,
        "asignaciones": [[indice, asignaciones[indice]]
                         for indice in sorted(asignaciones)],
        "algebraicamente_independiente": independiente,
        "generadores_eliminacion": [
            serializar_polinomio(f)
            for f in finitud["generadores_eliminacion"]],
        "variables_con_relacion_monica":
            finitud["variables_con_relacion_monica"],
        "relaciones_monicas": finitud["relaciones_monicas"],
        "finitud_monica": (
            len(finitud["variables_con_relacion_monica"]) == len(
                finitud["restantes"])),
        "restantes": restantes,
        "generadores_fibra": serializar_sistema(fibra),
        "dimension_fibra": dimension_fibra,
        "hilbert_global": hilbert_global,
        "hilbert_fibra": hilbert_fibra,
        "multiplicidad_global": multiplicidad_global,
        "multiplicidad_fibra": multiplicidad_fibra,
        "multiplicidad_igual": igual,
        "plano": plano,
        "verificado": True,
    }
