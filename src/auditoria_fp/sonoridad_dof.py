"""Sonoridad efectiva y grados de libertad (H_ZK_85, H_ZK_86, H_ZK_87).

El jacobiano de un R1CS decide la capa **lineal** de la sonoridad: sus
factores invariantes sobre ``Z`` y sus resonancias sobre ``F_p``. Pero la
restriccion es cuadratica, ``f_i(w) = (A_i . w)(B_i . w) - C_i . w``, y la
capa cuadratica no queda determinada por ``J``. Este modulo separa tres
capas y las mide con aritmetica entera exacta, sin muestreo y sin ``float``:

* ``dof_Z = n - rango(J)``: grados de libertad continuos, la dimension del
  nucleo entero del jacobiano.
* ``torsion``: los factores invariantes ``d_i > 1`` y, para el primo ``p``
  del circuito, ``k_p = # {i : p | d_i}``. Una direccion ``v`` del nucleo
  modular (``J v = 0 mod p``) es una direccion de torsion emergente.
* ``levantamiento``: ``v`` levanta si ``w + t v`` satisface el circuito para
  todo ``t = 1, ..., p-1``. Con ``f(w) = 0`` y ``J v = 0 mod p``,
  ``f(w + t v) = t**2 q(v)`` con ``q_i(v) = (A_i . v)(B_i . v)``, asi que
  ``v`` levanta si y solo si ``q(v) = 0``. La capa cuadratica es, por tanto,
  decidible enumerando ``t``; no es una busqueda generica.

``H_ZK_85`` construye un testigo minimo (``p = 5``, ``n = m = 2``) y dos
realizaciones ``R1``, ``R2`` con el **mismo** ``J``, la misma forma normal de
Smith y el mismo ``dof``, pero con levantamiento opuesto: ``R1`` aporta
``p - 1`` testigos y ``R2`` ninguno. Despues muestra que revisar solo los
ejes de una torsion de dimension dos da un **falso negativo**: ningun eje
levanta y, sin embargo, la combinacion ``e0 + e1`` levanta. El conjunto de
direcciones que levantan es una union de subespacios, no una lista de ejes.

``H_ZK_86`` mide el reticulo de interfaz. Al pegar dos bloques R1CS que
comparten ``k`` variables publicas y tienen ``p_i`` privadas, la torsion del
sistema pegado ``M`` coincide con la del apilado de sus proyecciones al
cociente por las privadas. La frontera es exacta: con ``c_i = m_i - p_i``,
si ``k = 1`` o algun ``c_i >= k`` el reticulo es libre; solo puede haber
torsion si ``k >= 2`` y ambos ``c_i < k``.

``H_ZK_87`` cierra la dualidad planar: para cada par ``(G, G*)`` el laplaciano
reducido tiene la **misma parte de torsion factor a factor**. Si ``u(G)``
cuenta los factores iguales a ``1`` y ``k`` los no triviales, la identidad de
Euler da la ley de unos ``u(G) + u(G*) = E - 2k``.
"""

from itertools import product
from math import gcd

from .r1cs import evaluar, evaluar_restriccion, jacobiano
from .r1cs_smith import _centrado, _multiplicar, _smith_rectangular
from .sandpile_dhar import GRAFOS_DHAR, PARES_DHAR
from .tutte import _forma_normal_smith, _laplaciano_entero

# ---------------------------------------------------------------------------
# H_ZK_85: las tres capas de la sonoridad y el testigo minimo.
# ---------------------------------------------------------------------------

#: Primo del testigo minimo: en ``F_5`` la torsion ``Z/5`` es visible.
P_SONORIDAD = 5

#: Testigo minimo: ``w = (1, 0)`` y un jacobiano de determinante ``-5``.
W_SONORIDAD = (1, 0)
J_SONORIDAD = ((2, 1), (1, -2))

#: Dos realizaciones con el mismo ``J`` y levantamiento opuesto.
R1 = (((1, 3), (1, 3)), ((2, 0), (1, 0)))
R2 = (((1, 0), (1, 0)), ((2, 1), (1, 1)))

#: Bloque de torsion para el testigo de combinacion (dimension 2).
BLOQUE_SONORIDAD = ((2, 1), (1, -2))
W_COMBINACION = (1, 0, 0, 0)


def _jacobiano_centrado(circuito, w, p):
    return [[_centrado(valor, p) for valor in fila]
            for fila in jacobiano(circuito, w)]


def _c_de(A, B, J, w, p):
    """``C_i = (A_i . w) B_i + (B_i . w) A_i - J_i``.

    Con esta eleccion ``f(w) = 0`` y el jacobiano en ``w`` es exactamente
    ``J`` (modulo ``p``), sin tocar las variables publicas.
    """
    n = len(w)
    C = []
    for i in range(len(A)):
        aw = sum(A[i][k] * w[k] for k in range(n)) % p
        bw = sum(B[i][k] * w[k] for k in range(n)) % p
        C.append([(aw * B[i][j] + bw * A[i][j] - J[i][j]) % p
                  for j in range(n)])
    return C


def _circuito(A, B, C, w, p):
    return {
        "p": p,
        "n_vars": len(w),
        "n_pub": 1,
        "restricciones": [{"A": list(A[i]), "B": list(B[i]),
                           "C": list(C[i])} for i in range(len(A))],
        "witness": list(w),
    }


def _q_de(A, B, v, p):
    """``q_i(v) = (A_i . v)(B_i . v)``, la forma cuadratica del levantamiento."""
    return [((sum(A[i][j] * v[j] for j in range(len(v))) % p)
             * (sum(B[i][j] * v[j] for j in range(len(v))) % p)) % p
            for i in range(len(A))]


def _testigos_de_levantamiento(circuito, w, v, p):
    """``t = 1..p-1`` con ``w + t v`` factible; siempre ``p - 1`` o cero."""
    validos = []
    for t in range(1, p):
        x = [(w[j] + t * v[j]) % p for j in range(len(w))]
        if all(evaluar_restriccion(restriccion, x, p) == 0
               for restriccion in circuito["restricciones"]):
            validos.append([t, x])
    return validos


def _direcciones_torsion(J, p):
    """Factores, ``k_p``, ``dof_Z`` y una base de las direcciones de torsion.

    La base son las columnas de la transformacion de columnas de la SNF que
    corresponden a factores divisibles por ``p``: por construccion
    ``J v = 0 mod p``.
    """
    filas = len(J)
    columnas = len(J[0]) if J else 0
    factores, _, V = _smith_rectangular(J)
    rango = len(factores)
    columnas_torsion = [i for i, factor in enumerate(factores)
                        if factor % p == 0]
    base = [[V[i][j] for i in range(columnas)]
            for j in columnas_torsion]
    return {
        "factores_invariantes": list(factores),
        "torsion": [factor for factor in factores if factor > 1],
        "rango_entero": rango,
        "dof_Z": columnas - rango,
        "k_p": len(columnas_torsion),
        "columnas_torsion": columnas_torsion,
        "base_torsion": base,
    }


def _direccion_torsion(J, p):
    """Primera direccion de torsion (columna de ``V``) o ``None``."""
    informacion = _direcciones_torsion(J, p)
    if not informacion["base_torsion"]:
        return None, informacion
    return list(informacion["base_torsion"][0]), informacion


def _analizar_realizacion(nombre, A, B, J, w, p, v):
    """Mide las tres capas sobre una realizacion concreta de ``J``."""
    C = _c_de(A, B, J, w, p)
    circuito = _circuito(A, B, C, w, p)
    Jc = _jacobiano_centrado(circuito, w, p)
    Jc_mod = [[valor % p for valor in fila] for fila in Jc]
    J_mod = [[valor % p for valor in fila] for fila in J]
    q = _q_de(A, B, v, p)
    Jv = [sum(Jc_mod[i][j] * v[j] for j in range(len(v))) % p
          for i in range(len(Jc_mod))]
    testigos = _testigos_de_levantamiento(circuito, w, v, p)
    # La identidad f(w + t v) = t^2 q(v) se comprueba para cada t.
    identidad = True
    for t in range(1, p):
        x = [(w[j] + t * v[j]) % p for j in range(len(w))]
        f_x = [evaluar_restriccion(restriccion, x, p)
               for restriccion in circuito["restricciones"]]
        esperado = [(t * t * valor) % p for valor in q]
        if f_x != esperado:
            identidad = False
    return {
        "nombre": nombre,
        "A": [list(fila) for fila in A],
        "B": [list(fila) for fila in B],
        "C": [list(fila) for fila in C],
        "w": list(w),
        "f_eval": evaluar(circuito, w),
        "jacobiano": Jc,
        "jacobiano_coincide": Jc_mod == J_mod,
        "q_torsion": q,
        "Jv_mod_p": Jv,
        "levantamientos": len(testigos),
        "testigos": testigos[:1],
        "identidad_cuadratica": identidad,
    }


def _rayas(direcciones, p):
    """Canoniza vectores no nulos de ``F_p**d`` salvo escalares no nulos."""
    rayas = set()
    for vector in direcciones:
        for j, valor in enumerate(vector):
            if valor % p:
                inverso = pow(valor % p, -1, p)
                normalizado = tuple((x * inverso) % p for x in vector)
                rayas.add(normalizado)
                break
    return sorted(rayas)


def _informe_combinacion(p):
    """`H_ZK_85`: ningun eje levanta, una combinacion si."""
    bloque = BLOQUE_SONORIDAD
    J = [[0] * (2 * len(bloque)) for _ in range(2 * len(bloque))]
    for b in range(2):
        for i in range(len(bloque)):
            for j in range(len(bloque)):
                J[b * len(bloque) + i][b * len(bloque) + j] = bloque[i][j]
    informacion = _direcciones_torsion(J, p)
    if informacion["k_p"] != 2:
        raise AssertionError("el testigo de combinacion no tiene k_p = 2")
    e0 = list(informacion["base_torsion"][0])
    e1 = list(informacion["base_torsion"][1])
    w = list(W_COMBINACION)
    n = len(w)
    # A y B elegidos para que q(e0) != 0, q(e1) != 0 y q(e0 + e1) = 0.
    A = [[1, 0, -1, 0] for _ in range(n)]
    inverso3 = pow(3, p - 2, p)
    B = []
    for i in range(n):
        b0 = J[i][0] % p
        b1 = ((1 - b0) * inverso3) % p
        B.append([b0, b1, p - 1, 0])
    C = []
    for i in range(n):
        aw = sum(A[i][k] * w[k] for k in range(n)) % p
        bw = sum(B[i][k] * w[k] for k in range(n)) % p
        C.append([(aw * B[i][j] + bw * A[i][j] - J[i][j]) % p
                  for j in range(n)])
    circuito = _circuito(A, B, C, w, p)
    Jc = _jacobiano_centrado(circuito, w, p)
    J_mod = [[_centrado(valor, p) for valor in fila] for fila in J]

    def observar(nombre, v):
        q = _q_de(A, B, v, p)
        testigos = _testigos_de_levantamiento(circuito, w, v, p)
        return {
            "nombre": nombre,
            "direccion": list(v),
            "q": q,
            "levantamientos": len(testigos),
        }

    suma = [(e0[j] + e1[j]) % p for j in range(n)]
    resta = [(e0[j] - e1[j]) % p for j in range(n)]
    observadas = [observar("e0", e0), observar("e1", e1),
                  observar("e0+e1", suma), observar("e0-e1", resta)]
    # Barrido completo de la torsion: cada par de coeficientes no nulo.
    pares = []
    for coeficientes in product(range(p), repeat=2):
        if not any(coeficientes):
            continue
        v = [(coeficientes[0] * e0[j] + coeficientes[1] * e1[j]) % p
             for j in range(n)]
        if not any(v):
            continue
        q = _q_de(A, B, v, p)
        if not any(q):
            pares.append(list(coeficientes))
    rayas = _rayas([[coeficientes[0] * e0[j] + coeficientes[1] * e1[j]
                     for j in range(n)] for coeficientes in pares], p)
    return {
        "p": p,
        "w": w,
        "jacobiano": Jc,
        "jacobiano_coincide": Jc == J_mod,
        "factores_invariantes": informacion["factores_invariantes"],
        "torsion": informacion["torsion"],
        "dof_Z": informacion["dof_Z"],
        "k_p": informacion["k_p"],
        "base_torsion": [e0, e1],
        "direcciones_observadas": observadas,
        "coeficientes_que_levantan": pares,
        "rayas_que_levantan": [list(raya) for raya in rayas],
        "jacobiano_identico": J_mod,
    }


def auditar_sonoridad_dof():
    """H_ZK_85: tres capas de sonoridad y el testigo de combinacion."""
    p = P_SONORIDAD
    J = [list(fila) for fila in J_SONORIDAD]
    v, informacion = _direccion_torsion(J, p)
    if v is None:
        raise AssertionError("el testigo minimo no tiene torsion visible")
    w = list(W_SONORIDAD)
    re1 = _analizar_realizacion("R1", R1[0], R1[1], J, w, p, v)
    re2 = _analizar_realizacion("R2", R2[0], R2[1], J, w, p, v)
    combinacion = _informe_combinacion(p)
    observadas = {fila["nombre"]: fila
                  for fila in combinacion["direcciones_observadas"]}
    leyes = {
        "mismo_jacobiano": (re1["jacobiano_coincide"]
                            and re2["jacobiano_coincide"]),
        "misma_smith": informacion["factores_invariantes"] == [1, p],
        "mismo_dof": informacion["dof_Z"] == 0,
        "torsion_visible": informacion["k_p"] == 1,
        "direccion_de_torsion": all(valor == 0
                                    for valor in re1["Jv_mod_p"]),
        "capa_lineal_no_decide": (re1["levantamientos"] == p - 1
                                  and re2["levantamientos"] == 0),
        "capa_cuadratica": (not any(re1["q_torsion"])
                            and any(re2["q_torsion"])),
        "identidad_cuadratica": (re1["identidad_cuadratica"]
                                 and re2["identidad_cuadratica"]),
        "ningun_eje_levanta": all(
            observadas[nombre]["levantamientos"] == 0
            for nombre in ("e0", "e1")),
        "la_combinacion_levanta": (
            observadas["e0+e1"]["levantamientos"] == p - 1),
        "la_resta_no_levanta": (
            observadas["e0-e1"]["levantamientos"] == 0),
        "levantamiento_es_union": (
            len(combinacion["rayas_que_levantan"]) == 1
            and len(combinacion["coeficientes_que_levantan"]) == p - 1),
        "jacobiano_combinacion": combinacion["jacobiano_coincide"],
    }
    resultado = {
        "metodo": "tres_capas_sonoridad_dof",
        "campo": "int",
        "p": p,
        "capas": {
            "dof_Z": informacion["dof_Z"],
            "torsion": informacion["torsion"],
            "k_p": informacion["k_p"],
            "levantamiento": "q(v) = (A v)(B v) = 0 mod p",
        },
        "testigo_minimo": {
            "w": w,
            "jacobiano": J,
            "factores_invariantes": informacion["factores_invariantes"],
            "torsion": informacion["torsion"],
            "dof_Z": informacion["dof_Z"],
            "k_p": informacion["k_p"],
            "direccion": v,
            "Jv_mod_p": re1["Jv_mod_p"],
            "realizaciones": [re1, re2],
        },
        "combinacion": combinacion,
        "leyes": leyes,
        "verificado": True,
    }
    _comprobar_sonoridad_dof(resultado)
    return resultado


def _comprobar_sonoridad_dof(resultado):
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de la sonoridad-DOF falla")
    testigo = resultado["testigo_minimo"]
    if testigo["dof_Z"] != 0 or testigo["k_p"] != 1:
        raise AssertionError("el testigo minimo no aisla la torsion")
    if any(valor for valor in testigo["Jv_mod_p"]):
        raise AssertionError("la direccion de torsion no es del nucleo")
    r1, r2 = testigo["realizaciones"]
    if len(r1["testigos"]) != 1 or r1["levantamientos"] != resultado["p"] - 1:
        raise AssertionError("R1 deberia levantar")
    if r2["testigos"] or r2["levantamientos"] != 0:
        raise AssertionError("R2 no deberia levantar")
    combinacion = resultado["combinacion"]
    if combinacion["k_p"] != 2:
        raise AssertionError("el testigo de combinacion no tiene k_p = 2")
    for fila in combinacion["direcciones_observadas"]:
        if not any(fila["q"]) and fila["levantamientos"] != resultado["p"] - 1:
            raise AssertionError("%s: q = 0 pero no levanta" % fila["nombre"])
        if any(fila["q"]) and fila["levantamientos"]:
            raise AssertionError("%s: q != 0 pero levanta" % fila["nombre"])


# ---------------------------------------------------------------------------
# H_ZK_86: reticulo de interfaz y frontera c_i contra k.
# ---------------------------------------------------------------------------

#: Configuraciones ``(k, p, m)``: ``k`` publicas, ``p`` privadas por bloque,
#: ``m`` restricciones por bloque, sobre ``{-1, 0, 1}``.
CASOS_INTERFAZ = ((1, 1, 3), (1, 2, 3), (2, 1, 3), (2, 2, 3), (3, 1, 3),
                  (1, 3, 3), (2, 1, 4), (2, 2, 4), (3, 1, 4), (2, 3, 4),
                  (3, 2, 4), (3, 1, 5), (3, 2, 5), (4, 1, 5), (2, 2, 5),
                  (2, 1, 5), (2, 2, 6), (3, 3, 5))

#: Muestras deterministas por configuracion (generador congruencial lineal).
MUESTRAS_INTERFAZ = 24

#: Semilla del generador congruencial lineal; nunca se usa ``random``.
SEMILLA_INTERFAZ = 20261208


class _GeneradorCongruencial:
    """Generador congruencial lineal de 64 bits, reproducible y explicito."""

    def __init__(self, semilla):
        self.estado = semilla & 0xFFFFFFFFFFFFFFFF

    def siguiente(self):
        self.estado = (self.estado * 6364136223846793005
                       + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        return self.estado

    def eleccion(self, opciones):
        return opciones[self.siguiente() % len(opciones)]


def _es_primitiva(matriz):
    """``True`` si la SNF no tiene factores distintos de ``1``."""
    filas = len(matriz)
    columnas = len(matriz[0]) if matriz else 0
    factores = _smith_rectangular(matriz)[0]
    if len(factores) != min(filas, columnas):
        return False
    return all(factor == 1 for factor in factores)


def _bloque(m, k, p, generador, intentos=200000):
    """Bloque ``m x (k+p)`` primitivo cuya parte privada tambien lo es."""
    for _ in range(intentos):
        A = [[generador.eleccion((-1, 0, 1)) for _ in range(k + p)]
             for _ in range(m)]
        privada = [[A[i][k + j] for j in range(p)] for i in range(m)]
        if _es_primitiva(A) and _es_primitiva(privada):
            return A
    raise AssertionError("no se encontro un bloque primitivo (%d, %d, %d)"
                         % (k, p, m))


def _pegar(A, B, k, p1, p2):
    """Pega dos bloques compartiendo las ``k`` columnas publicas."""
    m1, m2 = len(A), len(B)
    M = [[0] * (k + p1 + p2) for _ in range(m1 + m2)]
    for i in range(m1):
        for j in range(k):
            M[i][j] = A[i][j]
        for j in range(p1):
            M[i][k + j] = A[i][k + j]
    for i in range(m2):
        for j in range(k):
            M[m1 + i][j] = B[i][j]
        for j in range(p2):
            M[m1 + i][k + p1 + j] = B[i][k + j]
    return M


def _proyectar(A, k, p):
    """Proyeccion de ``A`` al cociente ``Z^m / col(A_priv)``."""
    m = len(A)
    publica = [[A[i][j] for j in range(k)] for i in range(m)]
    privada = [[A[i][k + j] for j in range(p)] for i in range(m)]
    _, U, _ = _smith_rectangular(privada)
    C = [U[i][:] for i in range(p, m)]
    return _multiplicar(C, publica)


def _torsion(matriz):
    return [factor for factor in _smith_rectangular(matriz)[0]
            if factor > 1]


def auditar_reticulo_interfaz():
    """H_ZK_86: ``torsion(M) = torsion(N)`` y la frontera ``c_i`` contra ``k``."""
    generador = _GeneradorCongruencial(SEMILLA_INTERFAZ)
    informes = []
    pares = 0
    coincidencias = 0
    con_torsion = 0
    violaciones_frontera = 0
    for k, p, m in CASOS_INTERFAZ:
        c = m - p
        muestra_torsiones = set()
        libres = 0
        torsionadas = 0
        for _ in range(MUESTRAS_INTERFAZ):
            A = _bloque(m, k, p, generador)
            B = _bloque(m, k, p, generador)
            M = _pegar(A, B, k, p, p)
            N = _proyectar(A, k, p) + _proyectar(B, k, p)
            tM = _torsion(M)
            tN = _torsion(N) if N else []
            pares += 1
            if tM == tN:
                coincidencias += 1
            if tM:
                torsionadas += 1
                con_torsion += 1
                muestra_torsiones.add(tuple(tM))
            else:
                libres += 1
            libre_predicho = (k == 1) or (c >= k)
            if libre_predicho and tM:
                violaciones_frontera += 1
        informes.append({
            "configuracion": [k, p, m],
            "c": c,
            "muestras": MUESTRAS_INTERFAZ,
            "libres": libres,
            "con_torsion": torsionadas,
            "frontera_libre": bool((k == 1) or (c >= k)),
            "torsiones": [list(torsion) for torsion in
                          sorted(muestra_torsiones)],
        })
    leyes = {
        "torsion_interfaz": coincidencias == pares,
        "frontera_c_i": violaciones_frontera == 0,
        "torsion_solo_con_c_menor": all(
            (informe["con_torsion"] == 0)
            or (informe["configuracion"][0] >= 2
                and informe["c"] < informe["configuracion"][0])
            for informe in informes),
        "configuraciones_exactas": tuple(
            tuple(informe["configuracion"]) for informe in informes
        ) == CASOS_INTERFAZ,
        "hay_torsion_y_libertad": con_torsion > 0 and (
            pares - con_torsion) > 0,
    }
    resultado = {
        "metodo": "proyeccion_interfaz_pegado",
        "campo": "int",
        "semilla": SEMILLA_INTERFAZ,
        "muestras_por_configuracion": MUESTRAS_INTERFAZ,
        "pares": pares,
        "coincidencias": coincidencias,
        "con_torsion": con_torsion,
        "violaciones_frontera": violaciones_frontera,
        "configuraciones": informes,
        "leyes": leyes,
        "verificado": True,
    }
    _comprobar_reticulo_interfaz(resultado)
    return resultado


def _comprobar_reticulo_interfaz(resultado):
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley del reticulo de interfaz falla")
    if resultado["coincidencias"] != resultado["pares"]:
        raise AssertionError("la torsion del pegado no coincide con la proyectada")
    if resultado["violaciones_frontera"]:
        raise AssertionError("la frontera c_i >= k no es libre")
    for informe in resultado["configuraciones"]:
        k, _, m = informe["configuracion"]
        c = informe["c"]
        if c != m - informe["configuracion"][1]:
            raise AssertionError("c no es m - p")
        if informe["frontera_libre"] and informe["con_torsion"]:
            raise AssertionError("una configuracion libre tiene torsion")
        if informe["con_torsion"] and not (k >= 2 and c < k):
            raise AssertionError("torsion fuera de la frontera")


# ---------------------------------------------------------------------------
# H_ZK_87: dualidad planar y ley de unos.
# ---------------------------------------------------------------------------

def _informe_grafo_unos(nombre, nodos, aristas):
    """Factores del laplaciano reducido, unos y parte de torsion."""
    completo = _laplaciano_entero(nodos, aristas)
    reducido = [fila[:-1] for fila in completo[:-1]]
    factores = [int(factor) for factor in _forma_normal_smith(reducido)]
    unos = sum(1 for factor in factores if factor == 1)
    torsion = [factor for factor in factores if factor > 1]
    orden = 1
    for factor in factores:
        orden *= factor
    exponente = 1
    for factor in torsion:
        exponente = exponente * factor // gcd(exponente, factor)
    return {
        "nombre": nombre,
        "nodos": nodos,
        "aristas": len(aristas),
        "laplaciano_reducido": reducido,
        "factores_invariantes": factores,
        "unos": unos,
        "torsion": torsion,
        "orden": orden,
        "exponente": exponente,
    }


def auditar_dualidad_unos():
    """H_ZK_87: la parte de torsion coincide y ``u + u* = E - 2k``."""
    grafos = {nombre: _informe_grafo_unos(nombre, nodos, aristas)
              for nombre, nodos, aristas in GRAFOS_DHAR}
    pares = []
    for grafo, dual in PARES_DHAR:
        a = grafos[grafo]
        b = grafos[dual]
        k = len(a["torsion"])
        aristas = a["aristas"]
        suma_unos = a["unos"] + b["unos"]
        torsion_identica = a["torsion"] == b["torsion"]
        euler = a["nodos"] + b["nodos"] == aristas + 2
        pares.append({
            "grafo": grafo,
            "dual": dual,
            "aristas": aristas,
            "u_grafo": a["unos"],
            "u_dual": b["unos"],
            "suma_unos": suma_unos,
            "k": k,
            "E_menos_2k": aristas - 2 * k,
            "torsion_grafo": a["torsion"],
            "torsion_dual": b["torsion"],
            "torsion_identica": torsion_identica,
            "euler": euler,
            "coincide": bool(torsion_identica
                             and suma_unos == aristas - 2 * k and euler),
        })
    leyes = {
        "torsion_identica": all(par["torsion_identica"] for par in pares),
        "ley_de_unos": all(par["suma_unos"] == par["E_menos_2k"]
                           for par in pares),
        "euler": all(par["euler"] for par in pares),
        "pares_completos": tuple((par["grafo"], par["dual"])
                                 for par in pares) == PARES_DHAR,
    }
    resultado = {
        "metodo": "dualidad_planar_unos",
        "campo": "int",
        "grafos": [grafos[nombre] for nombre in grafos],
        "pares": pares,
        "leyes": leyes,
        "verificado": True,
    }
    _comprobar_dualidad_unos(resultado)
    return resultado


def _comprobar_dualidad_unos(resultado):
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de la dualidad de unos falla")
    for par in resultado["pares"]:
        if par["torsion_grafo"] != par["torsion_dual"]:
            raise AssertionError("%s/%s: la torsion no coincide"
                                 % (par["grafo"], par["dual"]))
        if par["suma_unos"] != par["E_menos_2k"]:
            raise AssertionError("%s/%s: la ley de unos falla"
                                 % (par["grafo"], par["dual"]))
    for grafo in resultado["grafos"]:
        orden = 1
        for factor in grafo["factores_invariantes"]:
            orden *= factor
        if orden != grafo["orden"]:
            raise AssertionError("%s: el producto de factores no es el orden"
                                 % grafo["nombre"])
