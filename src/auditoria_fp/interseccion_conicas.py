"""Interseccion de conicas y el cono isotropo con ``k_p = 3`` (H_ZK_92).

La capa cuadratica del cono isotropo se resolvio en ``H_ZK_89`` para
``k_p = 2``: las direcciones del plano de torsion son la recta proyectiva
``P^1(F_p)`` y el problema se reduce a un ``mcd`` de polinomios de grado
``<= 2``. Con ``k_p = 3`` las direcciones son el plano proyectivo
``P^2(F_p)``, con ``p^2 + p + 1`` rayas. Enumerarlas deja de ser viable para
un primo grande, de modo que hace falta un solucionador algebraico.

Cada par ``(A_i, B_i)`` define la conica degenerada
``q_i(v) = (A_i . v)(B_i . v)``: la union de dos rectas proyectivas, las que
anulan ``A_i . v`` o ``B_i . v``. Buscar una direccion comun es intersectar
esas uniones. El solucionador recorre el arbol de decisiones "anular
``A_i`` o anular ``B_i``" podando con algebra lineal exacta sobre ``F_p``:
cada rama anade una ecuacion lineal y el subespacio restante se calcula por
reduccion de Gauss. Como solo hay tres variables, a lo sumo dos ecuaciones
independientes dejan una recta, y la comprobacion final es directa. No se
enumera ``F_p^3``.

El bloque publica tres piezas independientes:

* un testigo de tres pares sobre ``F_101`` sin ninguna direccion comun. Los
  dos primeros pares se cortan en exactamente cuatro rayas,
  ``(1,0,1)``, ``(1,1,51)``, ``(1,6,56)`` y ``(1,68,85)``, y el tercer par
  anula las cuatro. Quitar cualquiera de los tres pares devuelve solucion:
  la obstruccion es genuinamente tridimensional, no una falla de dos pares;
* la **resultante de Sylvester** de los dos primeros pares. Al eliminar
  ``z`` queda un polinomio ``R(t)`` de grado ``<= 4`` cuyas raices en
  ``F_p`` son las intersecciones finitas. ``mcd(R, t^p - t)`` certifica que
  todas son racionales sin factorizar ``R``; en el testigo el grado es
  ``3`` y el cuarto punto, ``(1,0,1)``, es el punto del infinito;
* la **diagonalizacion ternaria** de una conica degenerada y de la forma no
  degenerada ``x^2 + y^2 - z^2``. La primera tiene rango ``2`` y una
  coordenada diagonal nula, que entrega el vector isotropo; la segunda usa
  Tonelli-Shanks para la raiz cuadrada modular ``sqrt(-1)``.

El contraste con la enumeracion exhaustiva se hace sobre ``F_5`` y ``F_7``,
donde ``P^2`` tiene ``31`` y ``57`` rayas. Solo aritmetica entera exacta:
cero ``float``, cero red y cero azar del sistema.
"""

from .cono_cuadratico import _union_proyectiva
from .cono_isotropo import (_division, _evaluar, _grado, _mcd, _producto,
                            _raiz_cuadrada_mod, _recortar)

#: Primo del testigo principal: no se enumera ``F_p^3`` en ningun momento.
P_PRIMO = 101

#: Primo pequeno del contraste con la enumeracion exhaustiva de ``P^2``.
P_ENUMERACION = 7

#: Tres pares sobre ``F_101`` sin direccion comun (0 de las 10303 rayas).
A_SIN_PUNTO = ((1, -2, 2), (-4, -3, 4), (-3, 1, -4))
B_SIN_PUNTO = ((4, -1, -4), (-3, 2, 2), (-3, -1, -3))

#: Dos pares con direccion comun evidente: ``v = (0, 1, 0)``.
A_CON_PUNTO = ((1, 0, 0), (1, 0, 0))
B_CON_PUNTO = ((0, 1, 0), (0, 0, 1))

#: Pares de la diagonalizacion ternaria: la conica del primer par.
A_DIAGONAL = ((1, -2, 2),)
B_DIAGONAL = ((4, -1, -4),)

#: Forma no degenerada ``x^2 + y^2 - z^2`` sobre ``F_101``: ``10^2 + 1 = 101``.
A_TONELLI = ((1, 0, 0),)
B_TONELLI = ((1, 0, 0),)

#: ``(p, A, B, rayas_que_levantan)`` del contraste con la enumeracion.
CASOS_ENUMERACION = (
    (5, ((3, 0, 4), (1, 2, 2), (0, 2, 2)),
     ((0, 3, 0), (1, 1, 0), (0, 0, 3)), 0),
    (5, ((3, 4, 3), (3, 4, 4), (1, 1, 4)),
     ((3, 4, 1), (0, 3, 2), (1, 0, 4)), 2),
    (7, ((6, 3, 1), (5, 4, 1), (3, 4, 1)),
     ((5, 6, 1), (3, 5, 3), (0, 3, 3)), 0),
    (7, ((1, 0, 2), (6, 6, 4), (2, 0, 1)),
     ((1, 3, 6), (4, 5, 4), (0, 0, 1)), 1),
)


# ---------------------------------------------------------------------------
# Geometria proyectiva elemental sobre F_p.
# ---------------------------------------------------------------------------

def _normalizar(vector, p):
    """Raya proyectiva del vector: primera coordenada no nula igual a ``1``."""
    for coordenada in vector:
        if coordenada % p:
            inverso = pow(coordenada % p, -1, p)
            return tuple((x * inverso) % p for x in vector)
    return None


def _punto(fila, vector, p):
    return sum(a * b for a, b in zip(fila, vector)) % p


def _q_de(A, B, vector, p):
    return [(_punto(A[i], vector, p) * _punto(B[i], vector, p)) % p
            for i in range(len(A))]


def _anula(A, B, vector, p):
    return all(valor == 0 for valor in _q_de(A, B, vector, p))


def _producto_vectorial(izquierda, derecha, p):
    """Direccion de la recta interseccion de dos planos por el origen."""
    x = (izquierda[1] * derecha[2] - izquierda[2] * derecha[1]) % p
    y = (izquierda[2] * derecha[0] - izquierda[0] * derecha[2]) % p
    z = (izquierda[0] * derecha[1] - izquierda[1] * derecha[0]) % p
    return _normalizar((x, y, z), p)


def _pares_activos(A, B, p):
    """Pares con al menos un factor no nulo; los nulos no restringen nada."""
    pares = []
    for i in range(len(A)):
        if any(x % p for x in A[i]) or any(x % p for x in B[i]):
            pares.append((tuple(x % p for x in A[i]),
                          tuple(x % p for x in B[i])))
    return pares


# ---------------------------------------------------------------------------
# Algebra lineal exacta sobre F_p.
# ---------------------------------------------------------------------------

def _reducir(filas, p):
    """Forma escalonada reducida de las filas no nulas, con sus pivotes."""
    matriz = [[x % p for x in fila] for fila in filas
              if any(x % p for x in fila)]
    rango = 0
    pivotes = []
    for columna in range(3):
        elegida = None
        for i in range(rango, len(matriz)):
            if matriz[i][columna]:
                elegida = i
                break
        if elegida is None:
            continue
        matriz[rango], matriz[elegida] = matriz[elegida], matriz[rango]
        inverso = pow(matriz[rango][columna], -1, p)
        matriz[rango] = [(x * inverso) % p for x in matriz[rango]]
        for i in range(len(matriz)):
            if i != rango and matriz[i][columna]:
                factor = matriz[i][columna]
                matriz[i] = [(matriz[i][j] - factor * matriz[rango][j]) % p
                             for j in range(3)]
        pivotes.append(columna)
        rango += 1
        if rango == len(matriz):
            break
    return matriz, pivotes


def _nucleo(filas, p):
    """Base del subespacio ``{v : C v = 0}`` para las filas ``C``."""
    matriz, pivotes = _reducir(filas, p)
    libres = [columna for columna in range(3) if columna not in pivotes]
    base = []
    for libre in libres:
        vector = [0, 0, 0]
        vector[libre] = 1
        for i, pivote in enumerate(pivotes):
            vector[pivote] = (-matriz[i][libre]) % p
        base.append(tuple(vector))
    return base


def _clave_subespacio(base, p):
    if not base:
        return ()
    matriz, _ = _reducir(base, p)
    return tuple(tuple(x for x in fila) for fila in matriz)


# ---------------------------------------------------------------------------
# Solucionador exacto del cono proyectivo.
# ---------------------------------------------------------------------------

def resolver_cono_proyectivo(A, B, p):
    """Decide si existe una direccion no nula que anule todos los pares.

    Recorre el arbol "``A_i . v = 0`` o ``B_i . v = 0``" podando por
    subespacios. Devuelve el testigo normalizado cuando existe.
    """
    pares = _pares_activos(A, B, p)
    visitados = set()

    def buscar(filas, indice):
        base = _nucleo(filas, p)
        clave = (_clave_subespacio(base, p), indice)
        if clave in visitados:
            return None
        visitados.add(clave)
        if indice == len(pares):
            for vector in base:
                if any(vector):
                    return vector
            return None
        izquierda, derecha = pares[indice]
        ramas = [filas + [izquierda], filas + [derecha]]
        vistas = set()
        for nueva in ramas:
            subclave = _clave_subespacio(_nucleo(nueva, p), p)
            if subclave in vistas:
                continue
            vistas.add(subclave)
            testigo = buscar(nueva, indice + 1)
            if testigo is not None:
                return testigo
        return None

    testigo = buscar([], 0)
    return {
        "p": p,
        "pares_activos": len(pares),
        "levanta": bool(testigo is not None),
        "testigo": list(testigo) if testigo is not None else None,
    }


def enumerar_cono_proyectivo(A, B, p):
    """Enumeracion exhaustiva de las rayas de ``P^2(F_p)``; solo contraste."""
    vistas = set()
    levantantes = []
    for x in range(p):
        for y in range(p):
            for z in range(p):
                if x == 0 and y == 0 and z == 0:
                    continue
                raya = _normalizar((x, y, z), p)
                if raya in vistas:
                    continue
                vistas.add(raya)
                if _anula(A, B, raya, p):
                    levantantes.append(list(raya))
    return {
        "p": p,
        "rayas_totales": p * p + p + 1,
        "rayas": len(vistas),
        "levantan": len(levantantes),
        "testigos": sorted(levantantes),
    }


# ---------------------------------------------------------------------------
# Resultante de Sylvester y raices racionales.
# ---------------------------------------------------------------------------

def _determinante_mod(matriz, p):
    """Determinante por eliminacion de Gauss sobre ``F_p``."""
    copia = [[x % p for x in fila] for fila in matriz]
    n = len(copia)
    determinante = 1
    for columna in range(n):
        pivote = None
        for i in range(columna, n):
            if copia[i][columna]:
                pivote = i
                break
        if pivote is None:
            return 0
        if pivote != columna:
            copia[columna], copia[pivote] = copia[pivote], copia[columna]
            determinante = -determinante
        determinante = (determinante * copia[columna][columna]) % p
        inverso = pow(copia[columna][columna], -1, p)
        for i in range(columna + 1, n):
            factor = copia[i][columna] * inverso % p
            for j in range(columna, n):
                copia[i][j] = (copia[i][j] - factor * copia[columna][j]) % p
    return determinante % p


def _resultante_en(Ai, Bi, Aj, Bj, t, p):
    """``Res_z(q_i, q_j)`` evaluada en ``x = t, y = 1``."""
    ax = (Ai[0] * t + Ai[1]) % p
    bx = (Bi[0] * t + Bi[1]) % p
    a2 = Ai[2] * Bi[2] % p
    a1 = (Ai[2] * bx + Bi[2] * ax) % p
    a0 = ax * bx % p
    cx = (Aj[0] * t + Aj[1]) % p
    dx = (Bj[0] * t + Bj[1]) % p
    b2 = Aj[2] * Bj[2] % p
    b1 = (Aj[2] * dx + Bj[2] * cx) % p
    b0 = cx * dx % p
    return _determinante_mod(
        [[a2, a1, a0, 0],
         [0, a2, a1, a0],
         [b2, b1, b0, 0],
         [0, b2, b1, b0]], p)


def _resultante_pares(Ai, Bi, Aj, Bj, p):
    """``R(t)`` de grado ``<= 4`` por interpolacion en ``t = 0..4``."""
    if p <= 4:
        raise AssertionError("la interpolacion exige p > 4")
    valores = [_resultante_en(Ai, Bi, Aj, Bj, t, p) for t in range(5)]
    resultado = [0] * 5
    for i, t in enumerate(range(5)):
        numerador = [1]
        denominador = 1
        for j, otro in enumerate(range(5)):
            if i == j:
                continue
            numerador = _producto(numerador, [(-otro) % p, 1], p)
            denominador = denominador * (t - otro) % p
        factor = valores[i] * pow(denominador, -1, p) % p
        for grado, coeficiente in enumerate(numerador):
            resultado[grado] = (resultado[grado]
                                + factor * coeficiente) % p
    return _recortar(resultado, p)


def _evaluar_polinomio(polinomio, t, p):
    return _evaluar(polinomio, t % p, p)


def _potencia_mod(base, exponente, modulo, p):
    """``base^exponente mod modulo`` en ``F_p[t]`` por cuadrados sucesivos."""
    resultado = [1]
    actual = _recortar(list(base), p)
    while exponente:
        if exponente & 1:
            _, resultado = _division(_producto(resultado, actual, p),
                                     modulo, p)
        _, actual = _division(_producto(actual, actual, p), modulo, p)
        exponente >>= 1
    return _recortar(resultado, p)


def _mcd_con_xp_menos_x(polinomio, p):
    """``mcd(R, t^p - t)``: producto de los factores lineales racionales."""
    if _grado(polinomio) < 1:
        return []
    potencia = _potencia_mod([0, 1], p, polinomio, p)
    diferencia = [0] * max(len(potencia), 2)
    for i, coeficiente in enumerate(potencia):
        diferencia[i] = coeficiente
    diferencia[1] = (diferencia[1] - 1) % p
    return _mcd(polinomio, _recortar(diferencia, p), p)


def _raices_racionales(polinomio, p):
    """Raices en ``F_p`` de un polinomio de grado pequeno, por evaluacion."""
    return [t for t in range(p) if _evaluar_polinomio(polinomio, t, p) == 0]


# ---------------------------------------------------------------------------
# Diagonalizacion ternaria.
# ---------------------------------------------------------------------------

def _matriz_forma(A, B, p):
    """Matriz simetrica de ``(A . v)(B . v)`` sobre ``F_p`` (``p`` impar)."""
    inverso_dos = (p + 1) // 2
    return [[(A[i] * B[j] + B[i] * A[j]) * inverso_dos % p
             for j in range(3)] for i in range(3)]


def _diagonalizar_ternaria(matriz, p):
    """Congruencia ``T^T M T = diag(d)`` por eliminacion simetrica."""
    M = [[x % p for x in fila] for fila in matriz]
    T = [[1 if i == j else 0 for j in range(3)] for i in range(3)]

    def intercambiar(i, j):
        M[i], M[j] = M[j], M[i]
        for fila in range(3):
            M[fila][i], M[fila][j] = M[fila][j], M[fila][i]
        for fila in range(3):
            T[fila][i], T[fila][j] = T[fila][j], T[fila][i]

    def sumar(destino, origen, factor):
        for columna in range(3):
            M[destino][columna] = (M[destino][columna]
                                   + factor * M[origen][columna]) % p
        for fila in range(3):
            M[fila][destino] = (M[fila][destino]
                                + factor * M[fila][origen]) % p
        for fila in range(3):
            T[fila][destino] = (T[fila][destino]
                                + factor * T[fila][origen]) % p

    for pivote in range(3):
        if M[pivote][pivote] == 0:
            elegida = None
            for i in range(pivote + 1, 3):
                if M[i][i]:
                    elegida = i
                    break
            if elegida is not None:
                intercambiar(pivote, elegida)
            else:
                for i in range(pivote + 1, 3):
                    if M[pivote][i]:
                        sumar(pivote, i, 1)
                        break
        if M[pivote][pivote]:
            inverso = pow(M[pivote][pivote], -1, p)
            for i in range(3):
                if i != pivote and M[i][pivote]:
                    factor = M[i][pivote] * inverso % p
                    sumar(i, pivote, -factor)
    return [M[i][i] % p for i in range(3)], T


def _isotropo_diagonal(diagonal, p):
    """Vector isotropo de una forma diagonal sobre ``F_p`` si se encuentra."""
    for i, coeficiente in enumerate(diagonal):
        if coeficiente % p == 0:
            vector = [0] * len(diagonal)
            vector[i] = 1
            return vector
    for i in range(len(diagonal)):
        for j in range(i + 1, len(diagonal)):
            razon = (-diagonal[i] * pow(diagonal[j], -1, p)) % p
            raiz = _raiz_cuadrada_mod(razon, p)
            if raiz is not None:
                vector = [0] * len(diagonal)
                vector[i] = raiz
                vector[j] = 1
                return vector
    return None


def _congruencia(diagonal, T, M, p):
    """``T^T M T == diag(diagonal)`` con entradas enteras."""
    intermedio = [[sum(T[k][i] * M[k][j] for k in range(3)) % p
                   for j in range(3)] for i in range(3)]
    final = [[sum(intermedio[i][k] * T[k][j] for k in range(3)) % p
              for j in range(3)] for i in range(3)]
    esperado = [[diagonal[i] if i == j else 0 for j in range(3)]
                for i in range(3)]
    return final == esperado


def _forma_en(M, vector, p):
    return sum(vector[i] * M[i][j] * vector[j]
               for i in range(3) for j in range(3)) % p


# ---------------------------------------------------------------------------
# Auditoria del bloque.
# ---------------------------------------------------------------------------

def _interseccion_dos_pares(A1, B1, A2, B2, p):
    """Las cuatro rayas de ``(A1^perp U B1^perp) & (A2^perp U B2^perp)``."""
    puntos = set()
    for izquierda in (A1, B1):
        for derecha in (A2, B2):
            raya = _producto_vectorial(izquierda, derecha, p)
            if raya is not None:
                puntos.add(raya)
    return sorted(puntos)


def auditar_interseccion_conicas():
    """H_ZK_92: cono isotropo en ``k_p = 3``, resultante y diagonalizacion."""
    p = P_PRIMO
    sin_punto = resolver_cono_proyectivo(A_SIN_PUNTO, B_SIN_PUNTO, p)
    con_punto = resolver_cono_proyectivo(A_CON_PUNTO, B_CON_PUNTO, p)

    # Los dos primeros pares se cortan en cuatro rayas; el tercero las mata.
    puntos = _interseccion_dos_pares(
        A_SIN_PUNTO[0], B_SIN_PUNTO[0],
        A_SIN_PUNTO[1], B_SIN_PUNTO[1], p)
    en_dos_pares = all(_anula(A_SIN_PUNTO[:2], B_SIN_PUNTO[:2], punto, p)
                       for punto in puntos)
    valores_tercero = [_q_de(A_SIN_PUNTO[2:], B_SIN_PUNTO[2:], punto, p)[0]
                       for punto in puntos]
    tercero_elimina = all(valor != 0 for valor in valores_tercero)

    # Obstruction minimal: quitar cualquier par devuelve una direccion.
    minimos = []
    for omitido in range(3):
        A = [A_SIN_PUNTO[i] for i in range(3) if i != omitido]
        B = [B_SIN_PUNTO[i] for i in range(3) if i != omitido]
        resuelto = resolver_cono_proyectivo(A, B, p)
        valido = bool(resuelto["levanta"] and resuelto["testigo"] is not None
                      and _anula(A, B, resuelto["testigo"], p))
        minimos.append({
            "omitido": omitido,
            "levanta": resuelto["levanta"],
            "testigo": resuelto["testigo"],
            "verifica_pares_restantes": valido,
        })

    # Resultante de Sylvester de los dos primeros pares.
    polinomio = _resultante_pares(
        A_SIN_PUNTO[0], B_SIN_PUNTO[0],
        A_SIN_PUNTO[1], B_SIN_PUNTO[1], p)
    mcd = _mcd_con_xp_menos_x(polinomio, p)
    raices = _raices_racionales(polinomio, p)
    finitos = [punto for punto in puntos if punto[1] != 0]
    infinitos = [punto for punto in puntos if punto[1] == 0]
    raices_esperadas = sorted(
        punto[0] * pow(punto[1], -1, p) % p for punto in finitos)
    resultante = {
        "A": [list(fila) for fila in A_SIN_PUNTO[:2]],
        "B": [list(fila) for fila in B_SIN_PUNTO[:2]],
        "polinomio": polinomio,
        "grado": _grado(polinomio),
        "mcd_con_tp_menos_t": mcd,
        "grado_mcd": _grado(mcd),
        "raices": raices,
        "raices_esperadas": raices_esperadas,
        "coincide_con_las_intersecciones": raices == raices_esperadas,
        "puntos_finitos": len(finitos),
        "puntos_en_el_infinito": len(infinitos),
    }

    # Diagonalizacion ternaria de la conica del primer par.
    M = _matriz_forma(A_DIAGONAL[0], B_DIAGONAL[0], p)
    diagonal, T = _diagonalizar_ternaria(M, p)
    isotropo = _isotropo_diagonal(diagonal, p)
    rango = sum(1 for coeficiente in diagonal if coeficiente % p)
    imagen = [sum(T[i][j] * isotropo[j] for j in range(3)) % p
              for i in range(3)]
    diagonalizacion = {
        "A": list(A_DIAGONAL[0]),
        "B": list(B_DIAGONAL[0]),
        "matriz": M,
        "diagonal": diagonal,
        "transformacion": T,
        "congruente": _congruencia(diagonal, T, M, p),
        "rango": rango,
        "isotropo_diagonal": isotropo,
        "isotropo_imagen": imagen,
        "forma_anula": _forma_en(M, imagen, p) == 0,
        "producto_anula": _anula(A_DIAGONAL, B_DIAGONAL, imagen, p),
        "coordenada_nula": any(coeficiente % p == 0
                               for coeficiente in diagonal),
    }

    # Forma no degenerada x^2 + y^2 - z^2: raiz modular de -1 por Tonelli.
    raiz = _raiz_cuadrada_mod(p - 1, p)
    tonelli = {
        "p": p,
        "forma": [1, 1, -1],
        "razon": (-1) % p,
        "raiz_de_menos_uno": raiz,
        "raiz_cuadrada_correcta": (raiz * raiz) % p == (p - 1) % p,
        "isotropo": [raiz, 1, 0],
        "verifica": (raiz * raiz + 1) % p == 0,
    }

    # Contraste con la enumeracion exhaustiva de P^2.
    contrastes = []
    for primo, A, B, esperadas in CASOS_ENUMERACION:
        resuelto = resolver_cono_proyectivo(A, B, primo)
        enumerado = enumerar_cono_proyectivo(A, B, primo)
        contrastes.append({
            "p": primo,
            "A": [list(fila) for fila in A],
            "B": [list(fila) for fila in B],
            "levanta": resuelto["levanta"],
            "testigo": resuelto["testigo"],
            "enumeracion": enumerado,
            "rayas_esperadas": esperadas,
            "coincide": (resuelto["levanta"] == (enumerado["levantan"] > 0)
                         and enumerado["levantan"] == esperadas
                         and enumerado["rayas"] == primo * primo + primo + 1),
        })

    # Cruce 92 <-> 95: dos algoritmos independientes sobre el mismo sistema.
    # La resultante decide existencia; la inclusion-exclusion cuenta las
    # direcciones. Deben concordar en todos los casos y en la enumeracion
    # directa cuando ``p`` es pequeno.
    instancias = [("sin_punto", A_SIN_PUNTO, B_SIN_PUNTO, p),
                  ("con_punto", A_CON_PUNTO, B_CON_PUNTO, p)]
    for primo, A, B, _ in CASOS_ENUMERACION:
        instancias.append(("p=%d" % primo, A, B, primo))
    cruces = []
    for etiqueta, A, B, primo in instancias:
        union = _union_proyectiva(A, B, primo)
        resuelto = resolver_cono_proyectivo(A, B, primo)
        fila = {
            "caso": etiqueta,
            "p": primo,
            "inclusion_exclusion": int(union),
            "resultante_levanta": bool(resuelto["levanta"]),
        }
        if primo * primo + primo + 1 <= 57:
            enumerado = enumerar_cono_proyectivo(A, B, primo)["levantan"]
            fila["enumeracion"] = int(enumerado)
            fila["coincide"] = bool(
                (union > 0) == resuelto["levanta"] and union == enumerado)
        else:
            fila["coincide"] = bool((union > 0) == resuelto["levanta"])
        cruces.append(fila)

    testigo_verifica = bool(
        con_punto["levanta"]
        and _anula(A_CON_PUNTO, B_CON_PUNTO, con_punto["testigo"], p))
    leyes = {
        "primo_grande_sin_punto": not sin_punto["levanta"],
        "primo_grande_con_punto": testigo_verifica,
        "cuatro_puntos_en_dos_pares": bool(
            len(puntos) == 4 and en_dos_pares),
        "tercer_par_elimina_los_cuatro": tercero_elimina,
        "obstruccion_minimal": bool(
            all(minimo["levanta"] and minimo["verifica_pares_restantes"]
                for minimo in minimos)),
        "resultante_sylvester": bool(
            resultante["grado"] == 3
            and resultante["grado_mcd"] == 3
            and resultante["coincide_con_las_intersecciones"]
            and resultante["puntos_finitos"] == 3),
        "punto_en_el_infinito": bool(resultante["puntos_en_el_infinito"] == 1),
        "diagonalizacion_congruente": bool(
            diagonalizacion["congruente"] and diagonalizacion["rango"] == 2),
        "isotropo_por_diagonal": bool(
            diagonalizacion["coordenada_nula"]
            and diagonalizacion["forma_anula"]
            and diagonalizacion["producto_anula"]),
        "tonelli_shanks_cuadratica": bool(
            tonelli["raiz_cuadrada_correcta"] and tonelli["verifica"]),
        "coincide_con_la_enumeracion": bool(
            all(contraste["coincide"] for contraste in contrastes)),
        "rayas_proyectivas": bool(
            p * p + p + 1 == 10303),
        "cruce_resultante_inclusion_exclusion": bool(
            all(cruce["coincide"] for cruce in cruces)
            and cruces[0]["inclusion_exclusion"] == 0
            and cruces[1]["inclusion_exclusion"] >= 1),
    }
    return {
        "metodo": "subespacios_y_resultante_sylvester",
        "campo": "int",
        "p": p,
        "sin_punto": {
            "A": [list(fila) for fila in A_SIN_PUNTO],
            "B": [list(fila) for fila in B_SIN_PUNTO],
            **sin_punto,
            "puntos_dos_primeros_pares": [list(punto) for punto in puntos],
            "valores_tercer_par": valores_tercero,
            "enumera_el_campo": False,
        },
        "con_punto": {
            "A": [list(fila) for fila in A_CON_PUNTO],
            "B": [list(fila) for fila in B_CON_PUNTO],
            **con_punto,
            "verifica": testigo_verifica,
        },
        "obstruccion_minimal": minimos,
        "resultante": resultante,
        "diagonalizacion": diagonalizacion,
        "tonelli_shanks": tonelli,
        "contraste_enumeracion": contrastes,
        "cruce_inclusion_exclusion": cruces,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_interseccion_conicas(resultado):
    """Recomputa el bloque y exige el testigo, la resultante y Tonelli."""
    esperado = auditar_interseccion_conicas()
    if resultado != esperado:
        raise AssertionError("el bloque de interseccion de conicas no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de interseccion de conicas falla")
    if resultado["sin_punto"]["levanta"]:
        raise AssertionError("el testigo de tres pares levanta una direccion")
    if resultado["resultante"]["grado_mcd"] != 3:
        raise AssertionError("la resultante no certifica tres raices racionales")
    if len(resultado["sin_punto"]["puntos_dos_primeros_pares"]) != 4:
        raise AssertionError("los dos primeros pares no se cortan en cuatro rayas")
    if not resultado["diagonalizacion"]["congruente"]:
        raise AssertionError("la diagonalizacion ternaria no es una congruencia")
    if not resultado["tonelli_shanks"]["verifica"]:
        raise AssertionError("Tonelli-Shanks no encuentra sqrt(-1)")
