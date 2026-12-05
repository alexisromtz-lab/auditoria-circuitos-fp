"""Radical de Jacobson y traza de Dickson (H_ZK_15).

Para un ideal cero-dimensional ``I`` de ``F_p[x_1, ..., x_k]`` con base
estandar ``B = (e_1, ..., e_d)`` del algebra ``A = F_p[x]/I`` se construye la
matriz de traza de Dickson

    T_{rs} = Tr(M_{e_r} M_{e_s}) mod p,      1 <= r, s <= d,

donde ``M_{e_r}`` es la matriz de multiplicacion por el monomio estandar
``e_r`` y ``Tr`` es la traza de la matriz. La forma bilineal asociativa
``(x, y) -> Tr(M_{xy})`` tiene por radical el radical de Jacobson:

    Jac(A) = { x in A : Tr(M_{xy}) = 0 para todo y in A },

de modo que ``dim Jac(A) = d - rango(T)``. En particular ``A`` es reducido
(radical) si y solo si ``rango(T) = d``. Sobre un cuerpo perfecto como
``F_p`` todo nilpotente tiene traza nula, y el cociente por el radical es un
producto de extensiones separables donde la traza es no degenerada; eso
prueba la igualdad anterior sin enumerar ``F_p^k``.

El certificado incluye ademas:

* una base explicita del nucleo de ``T`` (elementos del radical), con su
  indice de nilpotencia y la comprobacion de que forman un ideal;
* el polinomio minimo ``m_out(lambda)`` de la variable de salida y su
  factorizacion ``m_out = q_0(lambda) prod (lambda - alpha_i)^{k_i}``;
* los idempotentes ortogonales ``E_i = P_i(M_out)`` construidos por Bézout y
  teorema chino del resto, verificando ``E_i^2 = E_i``, ``E_i E_j = 0`` y
  ``sum_i E_i = I_d``, con ``dim A_i = rango(E_i)``.

La multiplicidad nilpotente ``k_i > 1`` (por ejemplo ``(x-c)^2``) se separa
de la bifurcacion semisimple ``k_i = 1`` con ``rango(E_i) > 1`` (varios
puntos racionales con la misma salida). Todo es ``int`` exacto, sin ``float``,
sin red y sin reloj.
"""

from .aritmetica import inv_mod
from .cociente import LIMITE_BASE_ESTANDAR, base_estandar
from .nullstellensatz import MAX_PASOS_GROEBNER, serializar_sistema
from .polinomios import (PresupuestoAgotado, buchberger, dividir,
                         gcd_con_xp_x, multiplicar, normalizar,
                         termino_principal, variable)
from .stickelberger import raices_de_polinomio

LIMITE_DIMENSION_JACOBSON = 16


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


def _matriz_sumar(A, B, p):
    d = len(A)
    return [[(A[i][j] + B[i][j]) % p for j in range(d)]
            for i in range(d)]


def _matriz_horner(coeficientes, M, p):
    d = len(M)
    R = [[0] * d for _ in range(d)]
    for coef in reversed(coeficientes):
        R = _matriz_multiplicar(R, M, p)
        for i in range(d):
            R[i][i] = (R[i][i] + coef) % p
    return R


def _traza(M, p):
    return sum(M[i][i] for i in range(len(M))) % p


def _rango_y_nucleo(A, p):
    """Rango y base del nucleo de ``A`` sobre ``F_p`` (RREF exacta)."""
    m = len(A)
    n = len(A[0]) if m else 0
    R = [[x % p for x in fila] for fila in A]
    pivotes = []
    fila = 0
    for columna in range(n):
        pivote = None
        for i in range(fila, m):
            if R[i][columna]:
                pivote = i
                break
        if pivote is None:
            continue
        R[fila], R[pivote] = R[pivote], R[fila]
        inverso = inv_mod(R[fila][columna], p)
        R[fila] = [(x * inverso) % p for x in R[fila]]
        for i in range(m):
            if i == fila:
                continue
            factor = R[i][columna]
            if factor:
                R[i] = [(R[i][j] - factor * R[fila][j]) % p
                        for j in range(n)]
        pivotes.append(columna)
        fila += 1
        if fila == m:
            break
    rango = len(pivotes)
    conjunto = set(pivotes)
    nucleo = []
    for libre in range(n):
        if libre in conjunto:
            continue
        vector = [0] * n
        vector[libre] = 1
        for i, pivote in enumerate(pivotes):
            vector[pivote] = (-R[i][libre]) % p
        nucleo.append(vector)
    return rango, nucleo


def _matriz_monomio(matrices, exponentes, p):
    d = len(matrices[0]) if matrices else 0
    resultado = _identidad(d)
    for j, exponente in enumerate(exponentes):
        for _ in range(int(exponente)):
            resultado = _matriz_multiplicar(resultado, matrices[j], p)
    return resultado


def _columna(M, j):
    return [M[i][j] for i in range(len(M))]


def traza_dickson(matrices, base, p):
    """Matriz de traza de Dickson, su rango y el nucleo (H_ZK_15).

    ``matrices[j]`` es la multiplicacion por la variable ``x_j`` y ``base``
    la lista de exponentes de los monomios estandar.
    """
    d = len(base)
    if d == 0:
        return {
            "matriz": [],
            "rango": 0,
            "nulidad": 0,
            "dimension_jacobson": 0,
            "es_radical": True,
            "nucleo": [],
        }
    Ms = [_matriz_monomio(matrices, exponentes, p) for exponentes in base]
    T = [[0] * d for _ in range(d)]
    for r in range(d):
        for s in range(d):
            T[r][s] = _traza(
                _matriz_multiplicar(Ms[r], Ms[s], p), p)
    rango, nucleo = _rango_y_nucleo(T, p)
    return {
        "matriz": T,
        "rango": rango,
        "nulidad": d - rango,
        "dimension_jacobson": d - rango,
        "es_radical": rango == d,
        "nucleo": nucleo,
    }


def _certificado_radical(nucleo, base, matrices, T, p):
    """Comprueba que el nucleo de ``T`` es un ideal nilpotente explicito."""
    d = len(base)
    Ms = [_matriz_monomio(matrices, exponentes, p) for exponentes in base]
    registros = []
    cota = 0
    ideal = True
    for vector in nucleo:
        N = [[0] * d for _ in range(d)]
        for r, coef in enumerate(vector):
            if not coef:
                continue
            for i in range(d):
                Ni = N[i]
                Mi = Ms[r][i]
                for j in range(d):
                    Ni[j] = (Ni[j] + coef * Mi[j]) % p
        potencia = N
        indice = 1
        while any(any(x for x in fila) for fila in potencia):
            potencia = _matriz_multiplicar(potencia, N, p)
            indice += 1
            if indice > d + 1:
                break
        nilpotente = not any(any(x for x in fila) for fila in potencia)
        if not nilpotente:
            ideal = False
        for s in range(d):
            producto = _matriz_multiplicar(N, Ms[s], p)
            coordenadas = _columna(producto, 0)
            if any(sum(T[r][c] * coordenadas[c] for c in range(d)) % p
                   for r in range(d)):
                ideal = False
        cota = max(cota, indice)
        registros.append({
            "vector": list(vector),
            "indice_nilpotencia": indice,
            "nilpotente": nilpotente,
        })
    return {
        "dimension": len(nucleo),
        "base": registros,
        "ideal_verificado": ideal,
        "cota_nilpotencia": cota,
        "nilpotente": ideal and bool(nucleo),
    }


def _recortar(coeficientes, p):
    coefs = [c % p for c in coeficientes]
    while coefs and coefs[-1] == 0:
        coefs.pop()
    return coefs


def _u_multiplicar(a, b, p):
    if not a or not b:
        return []
    resultado = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            resultado[i + j] = (resultado[i + j] + x * y) % p
    return resultado


def _u_restar(a, b, p):
    resultado = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        resultado[i] = x
    for i, y in enumerate(b):
        resultado[i] = (resultado[i] - y) % p
    return _recortar(resultado, p)


def _u_escala(a, c, p):
    return _recortar([(x * c) % p for x in a], p)


def _u_dividir(a, b, p):
    from .polinomios import dividir_univariado
    return dividir_univariado(a, b, p)


def _bezout(a, b, p):
    """``s a + t b = g`` monico sobre ``F_p`` (algoritmo de Euclides)."""
    r0, r1 = _recortar(a, p), _recortar(b, p)
    s0, s1 = [1], []
    t0, t1 = [], [1]
    while r1:
        cociente, resto = _u_dividir(r0, r1, p)
        r0, r1 = r1, resto
        s0, s1 = s1, _u_restar(s0, _u_multiplicar(cociente, s1, p), p)
        t0, t1 = t1, _u_restar(t0, _u_multiplicar(cociente, t1, p), p)
    if not r0:
        raise AssertionError("Bézout con polinomios nulos")
    inverso = inv_mod(r0[-1], p)
    return (_u_escala(s0, inverso, p), _u_escala(t0, inverso, p),
            _u_escala(r0, inverso, p))


def factorizar_minimo(m, p, max_grado=8):
    """Factoriza ``m = q_0 * prod (lambda - alpha_i)^{k_i}`` sobre ``F_p``."""
    m = _recortar(m, p)
    if len(m) <= 1:
        return [], []
    raiz_pol = gcd_con_xp_x(m, p)
    grado_raiz = len(raiz_pol) - 1
    if grado_raiz > max_grado:
        raise PresupuestoAgotado(
            "grado de raices %d excede el limite" % grado_raiz)
    raices = raices_de_polinomio(raiz_pol, p, max_grado)
    factores = []
    resto = m[:]
    for raiz in raices:
        lineal = [(p - raiz) % p, 1]
        multiplicidad = 0
        while True:
            cociente, residuo = _u_dividir(resto, lineal, p)
            if residuo:
                break
            resto = cociente
            multiplicidad += 1
        factores.append({
            "raiz": raiz,
            "multiplicidad": multiplicidad,
            "polinomio": _u_potencia(lineal, multiplicidad, p),
        })
    q0 = _recortar(resto, p)
    return factores, q0


def _u_potencia(base, exponente, p):
    resultado = [1]
    for _ in range(exponente):
        resultado = _u_multiplicar(resultado, base, p)
    return resultado


def _proyectores(m, factores, q0, p):
    """Polinomios ``P_i`` con ``P_i = 1 mod f_i`` y ``0 mod f_j`` (j != i)."""
    polinomios = [f["polinomio"] for f in factores]
    if len(q0) > 1:
        polinomios.append(q0)
    proyectores = []
    for i, factor in enumerate(polinomios):
        cofactor = [1]
        for j, otro in enumerate(polinomios):
            if i == j:
                continue
            cofactor = _u_multiplicar(cofactor, otro, p)
        s, _t, gcd = _bezout(cofactor, factor, p)
        if len(gcd) != 1 or gcd[0] != 1:
            raise AssertionError("los factores no son coprimos")
        proyector = _u_multiplicar(s, cofactor, p)
        _, proyector = _u_dividir(proyector, m, p)
        proyectores.append(_recortar(proyector, p))
    return proyectores


def _verificar_idempotentes(M, proyectores, p):
    d = len(M)
    identidad = _identidad(d)
    matrices = [_matriz_horner(proyector, M, p) for proyector in proyectores]
    suma = [[0] * d for _ in range(d)]
    for matriz in matrices:
        suma = _matriz_sumar(suma, matriz, p)
    registros = []
    ortogonales = True
    idempotentes = True
    for i, matriz in enumerate(matrices):
        cuadrado = _matriz_multiplicar(matriz, matriz, p)
        if cuadrado != matriz:
            idempotentes = False
        rango, _nucleo = _rango_y_nucleo(matriz, p)
        registros.append({
            "matriz": matriz,
            "rango": rango,
            "traza": _traza(matriz, p),
        })
        for j in range(i):
            if any(any(x for x in fila)
                   for fila in _matriz_multiplicar(matriz, matrices[j], p)):
                ortogonales = False
    return {
        "matrices": matrices,
        "registros": registros,
        "ortogonales": ortogonales,
        "idempotentes": idempotentes,
        "suma_identidad": suma == identidad,
        "suma_rangos": sum(registro["rango"] for registro in registros),
    }


def _estado_salida(d, factorizacion, q0):
    if d == 1:
        return "unico_algebraico_global"
    raices = [f["raiz"] for f in factorizacion]
    if len(raices) >= 2:
        return "ambiguedad_de_salida"
    if len(raices) == 1:
        if factorizacion[0]["multiplicidad"] > 1:
            return "punto_unico_nilpotente"
        return "unico_en_fp"
    if len(q0) > 1:
        return "residual_sin_raiz_fp"
    return "sin_punto_fp"


def auditar_jacobson(generadores, k, p, salida,
                     max_pasos=MAX_PASOS_GROEBNER,
                     limite=LIMITE_BASE_ESTANDAR):
    """Certificado H_ZK_15: traza de Dickson, radical e idempotentes."""
    if not isinstance(k, int) or k < 1:
        raise ValueError("k debe ser un entero positivo")
    if not isinstance(salida, int) or not 0 <= salida < k:
        raise ValueError("variable de salida fuera de rango")
    if k > LIMITE_DIMENSION_JACOBSON:
        raise PresupuestoAgotado("demasiadas variables para H_ZK_15")
    generadores = [normalizar(f, p) for f in generadores]
    base_reducida = buchberger(generadores, p, max_pasos)
    unitario = any(g == {(0,) * k: 1} for g in base_reducida)
    principales = [termino_principal(g)[0] for g in base_reducida if g]

    resultado = {
        "metodo": "jacobson_traza_dickson",
        "k": k,
        "salida": salida,
        "max_pasos": max_pasos,
        "limite_base": limite,
        "generadores": serializar_sistema(generadores),
        "base_reducida": serializar_sistema(base_reducida),
        "monomios_principales": [list(lm) for lm in principales],
        "dimension": 0 if unitario else None,
        "base_estandar": [],
        "matrices": None,
        "traza_dickson": None,
        "radical": None,
        "minimo_salida": None,
        "idempotentes": None,
        "estado": None,
    }
    if unitario:
        resultado["estado"] = "ideal_unitario"
        resultado["traza_dickson"] = {
            "matriz": [], "rango": 0, "nulidad": 0,
            "dimension_jacobson": 0, "es_radical": True,
            "clasificacion": "reducido", "nucleo": [],
        }
        resultado["radical"] = {
            "dimension": 0, "base": [], "ideal_verificado": True,
            "cota_nilpotencia": 0, "nilpotente": False,
        }
        resultado["minimo_salida"] = {
            "coeficientes": [1], "grado": 0, "factorizacion": [],
            "q0": [1], "factoriza": True,
        }
        resultado["idempotentes"] = {
            "componentes": [], "ortogonales": True, "idempotentes": True,
            "suma_identidad": True, "suma_rangos": 0,
        }
        return resultado

    base = base_estandar(base_reducida, k, p, limite)
    if base is None:
        resultado["estado"] = "dimension_positiva"
        return resultado
    d = len(base)
    if d > LIMITE_DIMENSION_JACOBSON:
        raise PresupuestoAgotado("dimension del cociente demasiado grande")
    resultado["dimension"] = d
    resultado["base_estandar"] = [list(m) for m in base]

    matrices = []
    for j in range(k):
        matriz = [[0] * d for _ in range(d)]
        posicion = {tuple(m): i for i, m in enumerate(base)}
        xj = variable(j, k)
        for r, exponentes in enumerate(base):
            monomio = {tuple(exponentes): 1}
            _, resto = dividir(multiplicar(monomio, xj, p), base_reducida, p)
            for m, coef in resto.items():
                clave = tuple(m)
                if clave not in posicion:
                    raise AssertionError(
                        "el resto no es combinacion de la base estandar")
                matriz[posicion[clave]][r] = coef % p
        matrices.append(matriz)
    resultado["matrices"] = matrices

    traza = traza_dickson(matrices, base, p)
    traza["clasificacion"] = (
        "reducido" if traza["es_radical"] else "radical_no_trivial")
    radical = _certificado_radical(
        traza["nucleo"], base, matrices, traza["matriz"], p)
    resultado["traza_dickson"] = traza
    resultado["radical"] = radical

    from .stickelberger import polinomio_minimo_matriz
    minimo = polinomio_minimo_matriz(matrices[salida], p)
    factorizacion, q0 = factorizar_minimo(minimo, p)
    productorio = q0[:]
    for factor in factorizacion:
        productorio = _u_multiplicar(
            productorio, factor["polinomio"], p)
    factoriza = _recortar(productorio, p) == _recortar(minimo, p)
    resultado["minimo_salida"] = {
        "coeficientes": [c % p for c in minimo],
        "grado": len(minimo) - 1,
        "factorizacion": [
            {"raiz": factor["raiz"],
             "multiplicidad": factor["multiplicidad"]} for factor in factorizacion
        ],
        "q0": [c % p for c in q0],
        "factoriza": factoriza,
    }

    proyectores = _proyectores(minimo, factorizacion, q0, p)
    comprobacion = _verificar_idempotentes(
        matrices[salida], proyectores, p)
    componentes = []
    for proyector, registro in zip(proyectores, comprobacion["registros"]):
        componentes.append({
            "proyector": proyector,
            "matriz": registro["matriz"],
            "rango": registro["rango"],
            "traza": registro["traza"],
        })
    if len(factorizacion) + (1 if len(q0) > 1 else 0) == len(componentes):
        for i, factor in enumerate(factorizacion):
            if factor["multiplicidad"] > 1:
                clase = "nilpotente"
            elif componentes[i]["rango"] > 1:
                clase = "semisimple_multiple"
            else:
                clase = "simple"
            componentes[i]["factor"] = {
                "tipo": "lineal",
                "raiz": factor["raiz"],
                "multiplicidad": factor["multiplicidad"],
            }
            componentes[i]["clase"] = clase
        if len(q0) > 1:
            componentes[-1]["factor"] = {
                "tipo": "residual", "q0": [c % p for c in q0],
            }
            componentes[-1]["clase"] = "residual"
    resultado["idempotentes"] = {
        "componentes": componentes,
        "ortogonales": comprobacion["ortogonales"],
        "idempotentes": comprobacion["idempotentes"],
        "suma_identidad": comprobacion["suma_identidad"],
        "suma_rangos": comprobacion["suma_rangos"],
    }
    resultado["estado"] = _estado_salida(d, factorizacion, q0)
    return resultado


__all__ = [
    "LIMITE_DIMENSION_JACOBSON",
    "auditar_jacobson",
    "factorizar_minimo",
    "traza_dickson",
]
