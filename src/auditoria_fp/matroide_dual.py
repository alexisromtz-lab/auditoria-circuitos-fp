"""Dualidad de matroides regulares no planares (H_ZK_91).

La dualidad planar de ``H_ZK_87`` usa la simetria de Whitney para grafos
planos: el dual ``G*`` existe como grafo y su grupo critico coincide con el
de ``G``. La pregunta natural es que ocurre cuando el grafo **no** es
planar. Entonces el dual ``M*(G)`` ya no es grafico, pero el matroide sigue
siendo regular y admite una representacion entera: las filas de la matriz
de ciclos.

Este bloque construye esa representacion sin suponer planaridad. Dada la
matriz de incidencia reducida ``A`` de ``G`` (``(n-1) x E``), se calcula una
base entera ``B`` del nucleo de ``A`` a partir de la forma normal de Smith
``U A V = D``: las ultimas ``E - rango(A)`` columnas de ``V`` generan
``ker(A)``. La matriz ``B`` (``(E-n+1) x E``) es una representacion del
matroide dual, porque sus filas son el espacio de ciclos y ``A B^T = 0``.

La torsion del reticulo se lee en las formas de Gram:

* ``A A^T`` es el laplaciano reducido de ``G``; su SNF da el grupo critico
  ``Z/d_1 + ... + Z/d_{n-1}`` y el producto de los factores no nulos es el
  numero de arboles de expansion ``tau(G)``.
* ``B B^T`` es la forma de Gram del reticulo dual; su SNF da el grupo
  critico del matroide dual.

La ley que se certifica es que ambos grupos coinciden **tambien** cuando
``G`` no es planar. Para ``K_5`` el laplaciano reducido tiene
``SNF = [1, 5, 5, 5]`` (``tau = 125``) y el dual ``[1, 1, 1, 5, 5, 5]``:
la torsion ``[5, 5, 5]`` es identica. Para ``K_{3,3}`` ocurre lo mismo con
``[1, 1, 3, 3, 9]`` frente a ``[1, 3, 3, 9]`` y torsion ``[3, 3, 9]``.

La no planaridad no se postula: se certifica con la cota de Euler. Un grafo
simple planar con ``n >= 3`` cumple ``E <= 3n - 6``; si ademas es bipartito,
``E <= 2n - 4``. ``K_5`` (``10 > 9``), ``K_6`` (``15 > 12``),
``K_{3,3}`` (``9 > 8``) y ``K_{3,4}`` (``12 > 10``) violan su cota, luego
no son planares. Los controles planos (``K_4``, ciclos, rueda, cubo,
``K_{2,3}``) no la violan y conservan la dualidad.

Se anade la **ley de unos**: si ``u_1`` y ``u_2`` cuentan los factores
unitarios de las SNF de ``A A^T`` y ``B B^T``, y ``k`` es el numero de
factores no triviales de cada una (iguales por dualidad), entonces

    u_1 + u_2 = E - 2k.

La involution del dual se comprueba tomando el nucleo de ``B``: vuelve a
dar la torsion de ``A``. Un muestreo determinista de grafos conexos cierra
el bloque. Solo aritmetica entera exacta, sin ``float`` ni azar del sistema.
"""

from .r1cs_smith import _smith_rectangular
from .sonoridad_dof import _GeneradorCongruencial

#: Semilla del muestreo determinista; nunca se usa ``random``.
SEMILLA_MATROIDE = 20261209

#: Numero de grafos conexos aleatorios del muestreo.
MUESTRAS_MATROIDE = 160


def _completo(n):
    return tuple((i, j) for i in range(n) for j in range(i + 1, n))


def _bipartito_completo(a, b):
    return tuple((i, a + j) for i in range(a) for j in range(b))


def _ciclo(n):
    return tuple((i, (i + 1) % n) for i in range(n))


def _rueda(k):
    """Rueda ``W_k``: buje ``0`` y aro ``1..k``."""
    aro = tuple((1 + i, 1 + ((i + 1) % k)) for i in range(k))
    radios = tuple((0, 1 + i) for i in range(k))
    return aro + radios


def _cubo():
    aristas = set()
    for i in range(8):
        for bit in (1, 2, 4):
            aristas.add(tuple(sorted((i, i ^ bit))))
    return tuple(sorted(aristas))


#: ``(nombre, nodos, aristas)`` del corpus. ``K_5``, ``K_6``, ``K_{3,3}`` y
#: ``K_{3,4}`` son no planares por la cota de Euler; el resto son controles.
GRAFOS_MATROIDE = (
    ("K4", 4, _completo(4)),
    ("K5", 5, _completo(5)),
    ("K6", 6, _completo(6)),
    ("K33", 6, _bipartito_completo(3, 3)),
    ("K34", 7, _bipartito_completo(3, 4)),
    ("C3", 3, _ciclo(3)),
    ("C4", 4, _ciclo(4)),
    ("C5", 5, _ciclo(5)),
    ("W4", 5, _rueda(4)),
    ("Q3", 8, _cubo()),
    ("theta", 5, _bipartito_completo(2, 3)),
)


def _es_bipartito(nodos, aristas):
    vecinos = [[] for _ in range(nodos)]
    for u, v in aristas:
        vecinos[u].append(v)
        vecinos[v].append(u)
    color = [None] * nodos
    for inicio in range(nodos):
        if color[inicio] is not None:
            continue
        color[inicio] = 0
        pila = [inicio]
        while pila:
            actual = pila.pop()
            for vecino in vecinos[actual]:
                if color[vecino] is None:
                    color[vecino] = 1 - color[actual]
                    pila.append(vecino)
                elif color[vecino] == color[actual]:
                    return False
    return True


def _cota_planar(nodos, aristas):
    """Cota necesaria de Euler; violarla certifica no planaridad."""
    if nodos < 3:
        return {"aplica": False, "bipartito": bool(_es_bipartito(nodos, aristas)),
                "cota": None, "cumple": True}
    bipartito = _es_bipartito(nodos, aristas)
    cota = 2 * nodos - 4 if bipartito else 3 * nodos - 6
    return {"aplica": True, "bipartito": bool(bipartito), "cota": int(cota),
            "cumple": bool(len(aristas) <= cota)}


def _incidencia_reducida(nodos, aristas):
    """Matriz ``(n-1) x E`` con ``+1`` en la cola y ``-1`` en la cabeza."""
    A = [[0] * len(aristas) for _ in range(nodos - 1)]
    for j, (u, v) in enumerate(aristas):
        if u < nodos - 1:
            A[u][j] += 1
        if v < nodos - 1:
            A[v][j] -= 1
    return A


def _snf(matriz):
    return [int(factor) for factor in _smith_rectangular(matriz)[0]]


def _torsion(matriz):
    return [factor for factor in _snf(matriz) if factor > 1]


def _rango(matriz):
    return len(_smith_rectangular(matriz)[0])


def _nucleo(matriz):
    """Base entera de ``ker(A)``: las columnas de ``V`` tras el rango."""
    if not matriz:
        return []
    factores, _, V = _smith_rectangular(matriz)
    rango = len(factores)
    columnas = len(matriz[0])
    return [[V[j][i] for j in range(columnas)] for i in range(rango, columnas)]


def _gram(matriz):
    n = len(matriz)
    if n == 0:
        return []
    m = len(matriz[0])
    return [[sum(matriz[i][k] * matriz[j][k] for k in range(m))
             for j in range(n)] for i in range(n)]


def _producto(matriz):
    producto = 1
    for factor in _snf(matriz):
        producto *= factor
    return producto


def _informe_grafo(nombre, nodos, aristas):
    A = _incidencia_reducida(nodos, aristas)
    B = _nucleo(A)
    C = _nucleo(B) if B else []
    gram_A = _gram(A)
    gram_B = _gram(B)
    gram_C = _gram(C)
    factores_A = _snf(gram_A)
    factores_B = _snf(gram_B)
    torsion_A = [factor for factor in factores_A if factor > 1]
    torsion_B = [factor for factor in factores_B if factor > 1]
    torsion_C = _torsion(gram_C)
    unos_A = factores_A.count(1)
    unos_B = factores_B.count(1)
    k = len(torsion_A)
    return {
        "nombre": nombre,
        "nodos": int(nodos),
        "aristas": int(len(aristas)),
        "cota_euler": _cota_planar(nodos, aristas),
        "rango_A": int(_rango(A)),
        "rango_B": int(_rango(B)),
        "snf_A": factores_A,
        "snf_B": factores_B,
        "torsion_A": torsion_A,
        "torsion_B": torsion_B,
        "torsion_doble_dual": torsion_C,
        "tau": int(_producto(gram_A)),
        "tau_dual": int(_producto(gram_B)),
        "unos_A": int(unos_A),
        "unos_B": int(unos_B),
        "factores_no_triviales": int(k),
        "ley_unos": bool(unos_A + unos_B == len(aristas) - 2 * k),
        "torsion_dual": bool(torsion_A == torsion_B),
        "determinante_dual": bool(_producto(gram_A) == _producto(gram_B)),
        "involucion": bool(torsion_A == torsion_C),
    }


def _muestreo():
    """Grafos conexos aleatorios: arbol de expansion mas aristas extra."""
    generador = _GeneradorCongruencial(SEMILLA_MATROIDE)
    total = 0
    con_torsion = 0
    fallos = []
    for _ in range(MUESTRAS_MATROIDE):
        nodos = 3 + generador.siguiente() % 5
        aristas = []
        for v in range(1, nodos):
            u = generador.siguiente() % v
            aristas.append((u, v))
        for u in range(nodos):
            for v in range(u + 1, nodos):
                if (u, v) not in aristas and generador.siguiente() % 3 == 0:
                    aristas.append((u, v))
        informe = _informe_grafo("aleatorio", nodos, aristas)
        total += 1
        if informe["torsion_A"]:
            con_torsion += 1
        if not (informe["torsion_dual"] and informe["determinante_dual"]
                and informe["ley_unos"] and informe["involucion"]):
            if len(fallos) < 3:
                fallos.append(informe)
    return {"total": total, "con_torsion": con_torsion,
            "fallos": len(fallos),
            "primer_fallo": fallos[0] if fallos else None}


def auditar_matroide_dual():
    """H_ZK_91: dualidad de matroides regulares no planares."""
    grafos = [_informe_grafo(nombre, nodos, aristas)
              for nombre, nodos, aristas in GRAFOS_MATROIDE]
    por_nombre = {informe["nombre"]: informe for informe in grafos}
    k5 = por_nombre["K5"]
    k33 = por_nombre["K33"]
    muestreo = _muestreo()
    no_planares = [informe for informe in grafos
                   if not informe["cota_euler"]["cumple"]]
    planares = [informe for informe in grafos
                if informe["cota_euler"]["cumple"]]
    leyes = {
        "torsion_dual_en_todos": all(informe["torsion_dual"]
                                     for informe in grafos),
        "determinante_dual_en_todos": all(informe["determinante_dual"]
                                          for informe in grafos),
        "involucion_en_todos": all(informe["involucion"]
                                   for informe in grafos),
        "ley_de_unos_en_todos": all(informe["ley_unos"]
                                    for informe in grafos),
        "rangos_complementarios": all(
            informe["rango_A"] + informe["rango_B"] == informe["aristas"]
            for informe in grafos),
        "no_planares_certificados": bool(
            len(no_planares) >= 2
            and any(informe["nombre"] == "K5" for informe in no_planares)
            and any(informe["nombre"] == "K33" for informe in no_planares)),
        "controles_planares": bool(
            len(planares) >= 4
            and any(informe["nombre"] == "K4" for informe in planares)),
        "k5_exacto": bool(
            k5["snf_A"] == [1, 5, 5, 5]
            and k5["snf_B"] == [1, 1, 1, 5, 5, 5]
            and k5["torsion_A"] == [5, 5, 5]
            and k5["torsion_B"] == [5, 5, 5]
            and k5["tau"] == 125),
        "k33_exacto": bool(
            k33["snf_A"] == [1, 1, 3, 3, 9]
            and k33["snf_B"] == [1, 3, 3, 9]
            and k33["torsion_A"] == [3, 3, 9]
            and k33["torsion_B"] == [3, 3, 9]
            and k33["tau"] == 81),
        "muestreo_sin_fallos": bool(muestreo["fallos"] == 0),
    }
    return {
        "metodo": "snf_gram_incidencia_y_nucleo",
        "campo": "int",
        "grafos": grafos,
        "no_planares": [informe["nombre"] for informe in no_planares],
        "planares": [informe["nombre"] for informe in planares],
        "muestreo": muestreo,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_matroide_dual(resultado):
    """Recomputa el bloque y exige la dualidad fuera del caso planar."""
    esperado = auditar_matroide_dual()
    if resultado != esperado:
        raise AssertionError("el bloque de matroide dual no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley del matroide dual falla")
    if "K5" not in resultado["no_planares"]:
        raise AssertionError("K5 no quedo certificado como no planar")
    if "K33" not in resultado["no_planares"]:
        raise AssertionError("K33 no quedo certificado como no planar")
    if resultado["muestreo"]["fallos"]:
        raise AssertionError("el muestreo del matroide dual tiene fallos")
