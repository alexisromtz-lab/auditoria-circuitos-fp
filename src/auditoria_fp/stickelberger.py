"""Operadores de multiplicacion y dimension de Krull (H_ZK_13).

Para un ideal cero-dimensional ``I`` de ``F_p[x_1, ..., x_k]`` con base
estandar ``B = (e_1, ..., e_d)`` de ``F_p[x]/I`` se construye, para cada
variable ``x_j``, la matriz exacta ``M_{x_j}`` de la multiplicacion por
``x_j``:

    x_j * e_r = sum_i (M_{x_j})_{i,r} e_i  (mod I).

El certificado comprueba, con aritmetica entera y sin enumerar ``F_p^k``:

* que las matrices conmutan: ``[M_{x_i}, M_{x_j}] = 0``;
* que el polinomio minimo ``m_{x_j}(lambda)`` anula la matriz;
* que ``gcd(m_{x_j}(lambda), lambda^p - lambda)`` separa las raices en
  ``F_p`` (grados y raices explicitas);
* que una variable de salida constante ``M_salida = c I_d`` con ``d > 1``
  es *maleabilidad benigna*: hay varias aperturas internas pero una sola
  salida sobre todo ``F_p^k``;
* que un grado ``>= 2`` en el gcd es *ambiguedad de salida*: la salida toma
  al menos dos valores distintos en ``F_p`` y se exhiben testigos.

Si el criterio de finitud falla, se calcula la dimension de Krull exacta

    dim F_p[x]/I = max { |U| : U subconjunto de variables,
                         LM(G) interseccion F_p[U] = vacio }

junto con un conjunto libre maximal explicito. No se usa ``float``, red,
reloj ni enumeracion de ``F_p^k``.
"""

from itertools import combinations

from .aritmetica import inv_mod
from .cociente import (LIMITE_BASE_ESTANDAR, base_estandar,
                       criterio_potencias_puras)
from .nullstellensatz import MAX_PASOS_GROEBNER, serializar_sistema
from .polinomios import (PresupuestoAgotado, buchberger, dividir,
                         gcd_con_xp_x, gcd_univariado, multiplicar,
                         normalizar, potencia_modular_univariada,
                         raiz_cuadrada_mod, restar, termino_principal,
                         univariada, variable)

LIMITE_DIMENSION_STICKELBERGER = 16
LIMITE_VARIABLES_KRULL = 20


def _es_uno(f, k):
    return f == {(0,) * k: 1}


def _soportes_principales(G, k):
    soportes = []
    for g in G:
        if not g:
            continue
        lm = termino_principal(g)[0]
        soportes.append(frozenset(i for i, e in enumerate(lm) if e))
    return soportes


def _conjunto_articulacion(soportes, k):
    """Minimo conjunto ``H`` que corta todos los soportes ``LM(G)``.

    ``H`` es el complemento de un conjunto libre maximal: todo monomio
    principal usa al menos una variable de ``H``, luego ningun ``LM(G)``
    vive en ``F_p[U]`` con ``U = variables \\ H``. Se enumeran subconjuntos
    por tamano creciente y orden lexicografico, de modo que el resultado es
    determinista.
    """
    for tam in range(k + 1):
        for candidato in combinations(range(k), tam):
            conjunto = frozenset(candidato)
            if all(conjunto & soporte for soporte in soportes):
                return list(candidato)
    return list(range(k))


def certificado_krull(generadores, k, p,
                      max_pasos=MAX_PASOS_GROEBNER):
    """Dimension de Krull exacta y conjunto libre maximal explicito."""
    if k > LIMITE_VARIABLES_KRULL:
        raise PresupuestoAgotado(
            "demasiadas variables para la dimension de Krull")
    generadores = [normalizar(f, p) for f in generadores]
    R = buchberger(generadores, p, max_pasos)
    unitario = any(_es_uno(g, k) for g in R)
    principales = [termino_principal(g)[0] for g in R if g]
    if unitario:
        return {
            "metodo": "dimension_krull_conjunto_libre_maximal",
            "k": k,
            "max_pasos": max_pasos,
            "generadores": serializar_sistema(generadores),
            "base_reducida": serializar_sistema(R),
            "monomios_principales": [list(lm) for lm in principales],
            "ideal_unitario": True,
            "dimension": -1,
            "conjunto_maximal_libre": [],
            "conjunto_articulacion_minimo": list(range(k)),
            "verificado": True,
        }
    soportes = _soportes_principales(R, k)
    articulacion = _conjunto_articulacion(soportes, k)
    libres = [i for i in range(k) if i not in set(articulacion)]
    # Comprobacion directa del certificado: ningun LM vive solo en U.
    verificado = all(
        not soporte.issubset(set(libres)) for soporte in soportes)
    return {
        "metodo": "dimension_krull_conjunto_libre_maximal",
        "k": k,
        "max_pasos": max_pasos,
        "generadores": serializar_sistema(generadores),
        "base_reducida": serializar_sistema(R),
        "monomios_principales": [list(lm) for lm in principales],
        "ideal_unitario": False,
        "dimension": len(libres),
        "conjunto_maximal_libre": libres,
        "conjunto_articulacion_minimo": articulacion,
        "verificado": verificado,
    }


def _identidad(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def _matriz_multiplicar(A, B, p):
    d = len(A)
    C = [[0] * d for _ in range(d)]
    for i in range(d):
        Ai = A[i]
        Ci = C[i]
        for k in range(d):
            a = Ai[k]
            if not a:
                continue
            Bk = B[k]
            for j in range(d):
                Ci[j] = (Ci[j] + a * Bk[j]) % p
    return C


def _matriz_escalar(A, p):
    """Devuelve ``c`` si ``A = c I``; si no, ``None``."""
    d = len(A)
    c = A[0][0] % p if d else 0
    for i in range(d):
        for j in range(d):
            esperado = c if i == j else 0
            if A[i][j] % p != esperado:
                return None
    return c


def _matriz_horner(coeficientes, M, p):
    d = len(M)
    R = [[0] * d for _ in range(d)]
    for coef in reversed(coeficientes):
        R = _matriz_multiplicar(R, M, p)
        for i in range(d):
            R[i][i] = (R[i][i] + coef) % p
    return R


def _resolver_lineal(A, b, p):
    """Resuelve ``A x = b`` sobre ``F_p``; devuelve ``(x, rango)``.

    Si el sistema es incompatible devuelve ``(None, rango)``. Las variables
    libres se fijan a cero, lo que basta para localizar la primera relacion
    de dependencia (unica) en la construccion del polinomio minimo.
    """
    filas = len(A)
    columnas = len(A[0]) if filas else 0
    aumentada = [[A[i][j] % p for j in range(columnas)] + [b[i] % p]
                 for i in range(filas)]
    pivotes = []
    fila = 0
    for columna in range(columnas):
        pivote = None
        for i in range(fila, filas):
            if aumentada[i][columna]:
                pivote = i
                break
        if pivote is None:
            continue
        aumentada[fila], aumentada[pivote] = (
            aumentada[pivote], aumentada[fila])
        inverso = inv_mod(aumentada[fila][columna], p)
        aumentada[fila] = [(x * inverso) % p for x in aumentada[fila]]
        for i in range(filas):
            if i == fila:
                continue
            factor = aumentada[i][columna]
            if factor:
                aumentada[i] = [
                    (aumentada[i][j] - factor * aumentada[fila][j]) % p
                    for j in range(columnas + 1)]
        pivotes.append(columna)
        fila += 1
        if fila == filas:
            break
    for i in range(filas):
        if (all(x == 0 for x in aumentada[i][:columnas])
                and aumentada[i][columnas] != 0):
            return None, len(pivotes)
    solucion = [0] * columnas
    for i, columna in enumerate(pivotes):
        solucion[columna] = aumentada[i][columnas] % p
    return solucion, len(pivotes)


def _aplanar(M):
    return [x for fila in M for x in fila]


def polinomio_minimo_matriz(M, p):
    """Polinomio minimo monico de ``M`` sobre ``F_p`` (coeficientes asc.)."""
    d = len(M)
    if d == 0:
        return [1]
    potencia = _identidad(d)
    vectores = [_aplanar(potencia)]
    for grado in range(1, d + 1):
        potencia = _matriz_multiplicar(potencia, M, p)
        objetivo = _aplanar(potencia)
        vectores.append(objetivo)
        A = [[vectores[i][fila] for i in range(grado)]
             for fila in range(d * d)]
        solucion, _rango = _resolver_lineal(A, objetivo, p)
        if solucion is not None:
            coeficientes = [(-c) % p for c in solucion] + [1]
            if any(_matriz_horner(coeficientes, M, p)[i][j]
                   for i in range(d) for j in range(d)):
                raise AssertionError("el polinomio minimo no anula M")
            return coeficientes
    raise PresupuestoAgotado("no se encontro el polinomio minimo")


def _recortar(coeficientes, p):
    coefs = [c % p for c in coeficientes]
    while coefs and coefs[-1] == 0:
        coefs.pop()
    return coefs


def raices_de_polinomio(g, p, max_grado=8, intentos=64):
    """Raices distintas en ``F_p`` de un polinomio que divide ``x^p-x``.

    Se evita enumerar ``F_p``: se separan factores por gcd con
    ``(x+a)^((p-1)/2) - 1`` y se resuelven los grados 1 y 2 exactamente.
    """
    g = _recortar(g, p)
    grado = len(g) - 1
    if grado <= 0:
        return []
    if grado > max_grado:
        raise PresupuestoAgotado(
            "grado %d excede el limite de raices" % grado)
    if grado == 1:
        return [(-g[0] * inv_mod(g[1], p)) % p]
    if grado == 2:
        a, b, c = g[2], g[1], g[0]
        discriminante = (b * b - 4 * a * c) % p
        raiz = raiz_cuadrada_mod(discriminante, p)
        if raiz is None:
            return []
        inverso = inv_mod(2 * a, p)
        return sorted({((-b + raiz) * inverso) % p,
                       ((-b - raiz) * inverso) % p})
    for a in range(intentos):
        base = [a % p, 1]
        h = potencia_modular_univariada(base, (p - 1) // 2, g, p)
        h = _recortar(h, p)
        if not h:
            continue
        h[0] = (h[0] - 1) % p
        h = _recortar(h, p)
        if not h:
            continue
        d = gcd_univariado(g, h, p)
        grado_d = len(d) - 1
        if 0 < grado_d < grado:
            cociente, resto = _dividir_univariado(g, d, p)
            if resto:
                raise AssertionError("la separacion no divide al polinomio")
            return sorted(set(raices_de_polinomio(
                d, p, max_grado, intentos))
                | set(raices_de_polinomio(
                    cociente, p, max_grado, intentos)))
    raise PresupuestoAgotado("no se separaron las raices del polinomio")


def _dividir_univariado(a, b, p):
    from .polinomios import dividir_univariado
    return dividir_univariado(a, b, p)


def _evaluar(f, punto, p):
    total = 0
    for monomio, coef in f.items():
        termino = coef % p
        for valor, exponente in zip(punto, monomio):
            if exponente:
                termino = (termino * pow(valor, exponente, p)) % p
        total = (total + termino) % p
    return total


def matriz_multiplicacion(base, R, variable_indice, k, p):
    """Matriz de multiplicacion por ``x_j`` en la base estandar ``base``."""
    d = len(base)
    posicion = {tuple(m): i for i, m in enumerate(base)}
    M = [[0] * d for _ in range(d)]
    xj = variable(variable_indice, k)
    for r, exponentes in enumerate(base):
        monomio = {tuple(exponentes): 1}
        _, resto = dividir(multiplicar(monomio, xj, p), R, p)
        for m, coef in resto.items():
            clave = tuple(m)
            if clave not in posicion:
                raise AssertionError(
                    "el resto no es combinacion de la base estandar")
            M[posicion[clave]][r] = coef % p
    return M


def _verificar_testigos(generadores, k, p, salida, testigos):
    if testigos is None:
        return [], True
    verificados = []
    for testigo in testigos:
        if (not isinstance(testigo, list) or len(testigo) != k
                or not all(type(x) is int and 0 <= x < p
                           for x in testigo)):
            raise ValueError("testigo invalido")
        if any(_evaluar(f, testigo, p) for f in generadores):
            raise ValueError("el testigo no anula el ideal")
        verificados.append(list(testigo))
    if len(verificados) < 2:
        return verificados, False
    salidas = [w[salida] for w in verificados]
    internas = [tuple(w[i] for i in range(k) if i != salida)
                for w in verificados]
    return verificados, (len(set(salidas)) > 1
                         or len(set(internas)) > 1)


def auditar_stickelberger(generadores, k, p, salida,
                          max_pasos=MAX_PASOS_GROEBNER,
                          limite=LIMITE_BASE_ESTANDAR,
                          testigos=None):
    """Certificado H_ZK_13 para un ideal y una variable de salida."""
    if not isinstance(k, int) or k < 1:
        raise ValueError("k debe ser un entero positivo")
    if not isinstance(salida, int) or not 0 <= salida < k:
        raise ValueError("variable de salida fuera de rango")
    if k > LIMITE_DIMENSION_STICKELBERGER:
        raise PresupuestoAgotado("demasiadas variables para H_ZK_13")
    generadores = [normalizar(f, p) for f in generadores]
    base_reducida = buchberger(generadores, p, max_pasos)
    unitario = any(_es_uno(g, k) for g in base_reducida)
    principales = [termino_principal(g)[0] for g in base_reducida if g]
    cotas = criterio_potencias_puras(base_reducida, k)
    krull = certificado_krull(generadores, k, p, max_pasos)

    resultado = {
        "metodo": "stickelberger_matriz_multiplicacion",
        "k": k,
        "salida": salida,
        "max_pasos": max_pasos,
        "limite_base": limite,
        "generadores": serializar_sistema(generadores),
        "base_reducida": serializar_sistema(base_reducida),
        "monomios_principales": [list(lm) for lm in principales],
        "criterio_potencias_puras": cotas,
        "krull": krull,
        "dimension": None,
        "base_estandar": None,
        "matrices": None,
        "minimos": None,
        "conmutan": None,
        "salida_escalar": None,
        "estado": None,
        "testigos": None,
        "testigos_verificados": None,
    }
    if unitario:
        resultado["estado"] = "ideal_unitario"
        resultado["dimension"] = 0
        resultado["base_estandar"] = []
        return resultado
    base = base_estandar(base_reducida, k, p, limite)
    if base is None:
        resultado["estado"] = "dimension_positiva"
        return resultado
    d = len(base)
    if d > LIMITE_DIMENSION_STICKELBERGER:
        raise PresupuestoAgotado("dimension del cociente demasiado grande")
    resultado["dimension"] = d
    resultado["base_estandar"] = [list(m) for m in base]

    matrices = [matriz_multiplicacion(base, base_reducida, j, k, p)
                for j in range(k)]
    conmutan = True
    for i in range(k):
        for j in range(i + 1, k):
            if (_matriz_multiplicar(matrices[i], matrices[j], p)
                    != _matriz_multiplicar(matrices[j], matrices[i], p)):
                conmutan = False
    minimos = []
    for j in range(k):
        coefs = polinomio_minimo_matriz(matrices[j], p)
        anula = _matriz_horner(coefs, matrices[j], p) == [
            [0] * d for _ in range(d)]
        gcd_pol = gcd_con_xp_x(coefs, p)
        grado_gcd = len(gcd_pol) - 1
        raices = (raices_de_polinomio(gcd_pol, p)
                  if grado_gcd <= 8 else None)
        minimos.append({
            "variable": j,
            "coeficientes": [c % p for c in coefs],
            "grado": len(coefs) - 1,
            "anula": anula,
            "gcd_grado": grado_gcd,
            "raices": raices,
        })

    escalar = _matriz_escalar(matrices[salida], p)
    testigos_v, testigos_ok = _verificar_testigos(
        generadores, k, p, salida, testigos)
    gcd_salida = minimos[salida]["gcd_grado"]
    if d == 1:
        estado = "unico_algebraico_global"
    elif escalar is not None:
        estado = "maleabilidad_benigna"
    elif gcd_salida >= 2:
        estado = "ambiguedad_de_salida"
    elif gcd_salida == 1:
        estado = "unico_en_fp_no_en_clausura"
    else:
        estado = "sin_punto_fp"

    resultado.update({
        "matrices": matrices,
        "minimos": minimos,
        "conmutan": conmutan,
        "salida_escalar": {
            "es_escalar": escalar is not None,
            "constante": escalar,
        },
        "estado": estado,
        "testigos": testigos_v,
        "testigos_verificados": testigos_ok,
    })
    return resultado


__all__ = [
    "LIMITE_DIMENSION_STICKELBERGER",
    "LIMITE_VARIABLES_KRULL",
    "auditar_stickelberger",
    "certificado_krull",
    "matriz_multiplicacion",
    "polinomio_minimo_matriz",
    "raices_de_polinomio",
]
