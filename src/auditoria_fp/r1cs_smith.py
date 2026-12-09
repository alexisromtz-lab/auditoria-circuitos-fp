"""Forma normal de Smith rectangular del jacobiano de un R1CS (H_ZK_81).

El jacobiano de un circuito R1CS vive sobre ``F_p``. Para auditar su
aritmetica se levanta a una matriz entera centrando cada residuo en
``(-p/2, p/2]``. Esa elevacion ``J in Z^{m x n}`` es la que decide, sin
perder informacion modular, cuatro cantidades independientes:

* ``rango_entero``: rango sobre ``Q`` (y sobre ``Z``), el de la SNF.
* ``dof_continuos = n - rango_entero``: dimension del nucleo continuo.
* ``factores_invariantes``: la SNF rectangular ``d_1 | ... | d_r``; su
  producto no nulo es el indice del reticulo columna.
* ``primos_resonantes``: los primos que dividen algun ``d_i``, es decir,
  aquellos en los que ``rango(J mod q) < rango(J)``. El campo ``p`` del
  circuito puede no estar entre ellos: la torsion del reticulo es invisible
  a la evaluacion modular que el circuito ejecuta.

La obstruccion entera se mide sobre un objetivo canonico: el ultimo vector
de la base de ``Z^m``. Si no tiene preimagen entera, el reticulo columna no
es todo ``Z^m`` y el sistema linealizado no admite cualquier residuo entero.
La prueba usa la matriz unimodular de filas que devuelve la SNF, de modo que
es una decision exacta, no una busqueda.

Cuatro circuitos puramente lineales (``A = B = 0``, ``C = -J``) realizan
matrices prescritas y sirven de testigos: el jacobiano coincide fila a fila
con la matriz declarada y el testigo satisface las restricciones. Al ser
lineales, el jacobiano es constante y aisla el algebra del reticulo de
cualquier dependencia del punto de evaluacion.
"""

from .r1cs import es_valido, jacobiano
from .tutte import (_estructura_abeliana, _factorizar_entero,
                    _hay_preimagen_entera, _rango_modular)

#: Primo del campo de los cuatro testigos lineales.
P_SMITH = 101

#: Nombres de los regimenes que el auditor debe cubrir.
NOMBRES_SMITH = ("subrestringido_puro", "rigido_con_torsion_16",
                 "resonante_mod_3_y_5", "inconsistente_rango")


def _centrado(valor, p):
    """Eleva un residuo de ``F_p`` al entero de ``(-p/2, p/2]``."""
    residuo = valor % p
    if residuo > p // 2:
        residuo -= p
    return residuo


def _multiplicar(izquierda, derecha):
    """Producto de matrices enteras, sin flotantes."""
    filas = len(izquierda)
    columnas = len(derecha[0]) if derecha else 0
    comun = len(derecha)
    return [[sum(izquierda[i][k] * derecha[k][j]
                 for k in range(comun))
             for j in range(columnas)]
            for i in range(filas)]


def _smith_rectangular(matriz):
    """SNF rectangular completa: ``(factores, U, V)`` con ``U A V = D``.

    A diferencia de :func:`tutte._smith_con_transformacion`, que solo
    conserva la transformacion de filas, aqui se registran tambien las
    operaciones de columna. La ``V`` resultante es unimodular y permite
    certificar la descomposicion ``U J V = diag(d_1, ..., d_r)`` sin
    confiar en los factores declarados.
    """
    A = [list(map(int, fila)) for fila in matriz]
    filas = len(A)
    columnas = len(A[0]) if A else 0
    U = [[1 if i == j else 0 for j in range(filas)] for i in range(filas)]
    V = [[1 if i == j else 0 for j in range(columnas)]
         for i in range(columnas)]

    def sumar_fila(destino, origen, factor):
        for j in range(columnas):
            A[destino][j] += factor * A[origen][j]
        for j in range(filas):
            U[destino][j] += factor * U[origen][j]

    def intercambiar_filas(i, j):
        A[i], A[j] = A[j], A[i]
        U[i], U[j] = U[j], U[i]

    def sumar_columna(destino, origen, factor):
        for i in range(filas):
            A[i][destino] += factor * A[i][origen]
        for i in range(columnas):
            V[i][destino] += factor * V[i][origen]

    def intercambiar_columnas(i, j):
        for fila in A:
            fila[i], fila[j] = fila[j], fila[i]
        for fila in V:
            fila[i], fila[j] = fila[j], fila[i]

    factores = []
    diagonal = 0
    while diagonal < min(filas, columnas):
        mejor = None
        for i in range(diagonal, filas):
            for j in range(diagonal, columnas):
                if A[i][j] and (mejor is None
                                or abs(A[i][j])
                                < abs(A[mejor[0]][mejor[1]])):
                    mejor = (i, j)
        if mejor is None:
            break
        if mejor[0] != diagonal:
            intercambiar_filas(diagonal, mejor[0])
        if mejor[1] != diagonal:
            intercambiar_columnas(diagonal, mejor[1])
        while True:
            reducido = False
            for i in range(diagonal + 1, filas):
                if A[i][diagonal]:
                    sumar_fila(i, diagonal, -(A[i][diagonal]
                                              // A[diagonal][diagonal]))
                    if A[i][diagonal]:
                        intercambiar_filas(diagonal, i)
                        reducido = True
                        break
            if reducido:
                continue
            for j in range(diagonal + 1, columnas):
                if A[diagonal][j]:
                    sumar_columna(j, diagonal, -(A[diagonal][j]
                                                 // A[diagonal][diagonal]))
                    if A[diagonal][j]:
                        intercambiar_columnas(diagonal, j)
                        reducido = True
                        break
            if reducido:
                continue
            desalineado = None
            for i in range(diagonal + 1, filas):
                for j in range(diagonal + 1, columnas):
                    if A[i][j] % A[diagonal][diagonal]:
                        desalineado = j
                        break
                if desalineado is not None:
                    break
            if desalineado is None:
                break
            sumar_columna(diagonal, desalineado, 1)
        if A[diagonal][diagonal] < 0:
            sumar_fila(diagonal, diagonal, -2)
        factores.append(abs(A[diagonal][diagonal]))
        diagonal += 1
    return factores, U, V


def _diagonal(factores, filas, columnas):
    return [[factores[i] if i == j and i < len(factores) else 0
             for j in range(columnas)]
            for i in range(filas)]


def _circuito_lineal(p, matriz, testigo):
    """Circuito R1CS con ``A = B = 0`` y ``C = -matriz``.

    La restriccion ``k`` es ``-(matriz[k] . w) = 0``, de modo que su
    jacobiano es exactamente ``matriz`` sobre ``F_p``. El testigo debe estar
    en el nucleo modular de la matriz.
    """
    n = len(testigo)
    restricciones = []
    for fila in matriz:
        restricciones.append({
            "A": [0] * n,
            "B": [0] * n,
            "C": [(-valor) % p for valor in fila],
        })
    return {
        "p": p,
        "n_vars": n,
        "n_pub": 1,
        "restricciones": restricciones,
        "witness": list(testigo),
    }


#: Matriz y testigo de ``subrestringido_puro``: 3 filas, 5 columnas, rango 3.
MATRIZ_SUBRESTRINGIDO = (
    (1, -1, 0, 0, 0),
    (0, 1, 0, -1, 0),
    (0, 0, 1, 0, -1),
)
TESTIGO_SUBRESTRINGIDO = (1, 1, 1, 1, 1)

#: ``M`` es el laplaciano reducido de ``K_4``: SNF ``[1, 4, 4]``.
MATRIZ_RIGIDA = (
    (-1, 3, -1, -1),
    (-1, -1, 3, -1),
    (-1, -1, -1, 3),
)
TESTIGO_RIGIDO = (1, 1, 1, 1)

#: Reticulo columna ``diag(3, 5) Z^2``, de SNF ``[1, 15]``.
MATRIZ_RESONANTE = (
    (-3, 3, 0),
    (-5, 0, 5),
)
TESTIGO_RESONANTE = (1, 1, 1)

#: Tercera fila nula: rango 2 < 3, sin imagen sobre esa coordenada.
MATRIZ_INCONSISTENTE = (
    (1, -1, 0, 0),
    (0, 1, -1, 0),
    (0, 0, 0, 0),
)
TESTIGO_INCONSISTENTE = (1, 1, 1, 1)

DEFINICIONES = (
    (NOMBRES_SMITH[0], MATRIZ_SUBRESTRINGIDO, TESTIGO_SUBRESTRINGIDO),
    (NOMBRES_SMITH[1], MATRIZ_RIGIDA, TESTIGO_RIGIDO),
    (NOMBRES_SMITH[2], MATRIZ_RESONANTE, TESTIGO_RESONANTE),
    (NOMBRES_SMITH[3], MATRIZ_INCONSISTENTE, TESTIGO_INCONSISTENTE),
)


def _objetivo(filas):
    """Ultimo vector de la base de ``Z^filas``."""
    return [0] * (filas - 1) + [1]


def _primos_resonantes(factores):
    primos = set()
    for factor in factores:
        if factor > 1:
            primos.update(_factorizar_entero(factor))
    return sorted(primos)


def _resonancias(centrado, factores, columnas):
    """Salto de ``dof`` en cada primo que divide un factor invariante."""
    rango = len(factores)
    filas = []
    for primo in _primos_resonantes(factores):
        rango_mod = _rango_modular(centrado, primo)
        filas.append({
            "primo": primo,
            "rango_mod": rango_mod,
            "dof_mod": columnas - rango_mod,
            "salto": columnas - rango_mod - (columnas - rango),
        })
    return filas


def _informe(nombre, matriz, testigo):
    p = P_SMITH
    circuito = _circuito_lineal(p, matriz, testigo)
    residuos = jacobiano(circuito, testigo)
    esperado = [[valor % p for valor in fila] for fila in matriz]
    if residuos != esperado:
        raise AssertionError("%s: el jacobiano no coincide" % nombre)
    if not es_valido(circuito, testigo):
        raise AssertionError("%s: el testigo no satisface el circuito"
                             % nombre)
    filas = len(residuos)
    columnas = len(residuos[0]) if residuos else 0
    centrado = [[_centrado(valor, p) for valor in fila]
                for fila in residuos]
    factores, U, V = _smith_rectangular(centrado)
    rango = len(factores)
    diagonal = _diagonal(factores, filas, columnas)
    if _multiplicar(_multiplicar(U, centrado), V) != diagonal:
        raise AssertionError("%s: U J V no reconstruye la diagonal"
                             % nombre)
    for anterior, siguiente in zip(factores, factores[1:]):
        if anterior == 0 or siguiente % anterior:
            raise AssertionError("%s: la SNF no divide" % nombre)
    indice = 1
    for factor in factores:
        indice *= factor
    rango_mod_p = _rango_modular(residuos, p)
    objetivo = _objetivo(filas)
    return {
        "nombre": nombre,
        "p": p,
        "filas": filas,
        "columnas": columnas,
        "jacobiano_centrado": [list(fila) for fila in centrado],
        "factores_invariantes": list(factores),
        "diagonal_smith": diagonal,
        "transformacion_filas": U,
        "transformacion_columnas": V,
        "reconstruccion_exacta": True,
        "rango_entero": rango,
        "rango_mod_p": rango_mod_p,
        "dof_continuos": columnas - rango,
        "dof_mod_p": columnas - rango_mod_p,
        "primos_resonantes": _primos_resonantes(factores),
        "resonancias": _resonancias(centrado, factores, columnas),
        "estructura": _estructura_abeliana(factores),
        "indice_latticola": indice,
        "saturado": all(factor <= 1 for factor in factores),
        "imagen_completa": rango == filas,
        "objetivo": objetivo,
        "obstruccion_entera": not _hay_preimagen_entera(centrado, objetivo),
        "testigo_valido": True,
        "jacobiano_coincide": True,
    }


def auditar_r1cs_smith():
    """H_ZK_81: SNF rectangular y diagnostico de los cuatro regimenes."""
    circuitos = [_informe(nombre, matriz, testigo)
                 for nombre, matriz, testigo in DEFINICIONES]
    por_nombre = {entrada["nombre"]: entrada for entrada in circuitos}
    leyes = {
        "cuatro_regimenes": bool(
            tuple(por_nombre) == NOMBRES_SMITH),
        "testigos_validos": all(entrada["testigo_valido"]
                                for entrada in circuitos),
        "jacobianos_coinciden": all(entrada["jacobiano_coincide"]
                                    for entrada in circuitos),
        "rango_mod_p_estable": all(
            entrada["rango_mod_p"] == entrada["rango_entero"]
            for entrada in circuitos),
        "smith_divisibilidad": True,
        "saturacion_exacta": all(
            entrada["saturado"] == (entrada["indice_latticola"] == 1)
            for entrada in circuitos),
        "resonancias_positivas": all(
            fila["salto"] > 0
            for entrada in circuitos for fila in entrada["resonancias"]),
    }
    resultado = {
        "metodo": "smith_rectangular_jacobiano",
        "campo": "int",
        "p": P_SMITH,
        "circuitos": circuitos,
        "primos_resonantes_globales": sorted({
            primo for entrada in circuitos
            for primo in entrada["primos_resonantes"]}),
        "leyes": leyes,
        "verificado": True,
    }
    _comprobar_r1cs_smith(resultado)
    return resultado


def _comprobar_r1cs_smith(resultado):
    circuitos = resultado["circuitos"]
    if len(circuitos) != len(NOMBRES_SMITH):
        raise AssertionError("faltan regimenes de Smith")
    if tuple(entrada["nombre"] for entrada in circuitos) != NOMBRES_SMITH:
        raise AssertionError("los regimenes no estan en orden canonico")
    for entrada in circuitos:
        if not entrada["testigo_valido"]:
            raise AssertionError("%s: testigo invalido" % entrada["nombre"])
        if not entrada["jacobiano_coincide"]:
            raise AssertionError("%s: jacobiano distinto"
                                 % entrada["nombre"])
        if not entrada["reconstruccion_exacta"]:
            raise AssertionError("%s: U J V no es diagonal"
                                 % entrada["nombre"])
        if entrada["rango_entero"] > min(entrada["filas"],
                                         entrada["columnas"]):
            raise AssertionError("%s: rango imposible" % entrada["nombre"])
        if entrada["dof_continuos"] < 0 or entrada["dof_mod_p"] < 0:
            raise AssertionError("%s: dof negativo" % entrada["nombre"])
        for fila in entrada["resonancias"]:
            if fila["salto"] <= 0:
                raise AssertionError(
                    "%s: un primo resonante no baja el rango"
                    % entrada["nombre"])
        if entrada["rango_mod_p"] != entrada["rango_entero"]:
            raise AssertionError(
                "%s: el campo del circuito detecta torsion inesperada"
                % entrada["nombre"])
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de Smith falla")
