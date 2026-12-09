"""Auditor externo de un R1CS o de su jacobiano entero (H_ZK_83).

El auditor recibe un documento JSON con una de dos formas:

* ``{"p": ..., "jacobiano": [[...], ...]}``: la matriz se usa tal cual.
* ``{"p": ..., "A": ..., "B": ..., "C": ..., "testigo": [...]}``: cada
  restriccion ``(A_i . w)(B_i . w) - (C_i . w) = 0`` se linealiza en el
  punto ``w`` como ``(B_i . w) A_i + (A_i . w) B_i - C_i``. Para circuitos
  puramente lineales (``A = B = 0``) el jacobiano es ``-C``.

Sobre la matriz resultante se levanta cada residuo al entero centrado en
``(-p/2, p/2]`` y se calcula la forma normal de Smith rectangular completa,
con sus dos transformaciones unimodulares. El veredicto es determinista y
lleva un ``sha256`` canonico: no depende del orden de claves ni de marcas de
tiempo. La clasificacion distingue cuatro regimenes:

* ``inconsistente_rango``: hay filas sin imagen entera.
* ``resonante_torsion``: la imagen tiene indice mayor que uno.
* ``subrestringido``: el nucleo continuo es no trivial.
* ``rigido``: rango completo por filas y columnas e indice uno.
"""

import hashlib
import json

from .r1cs_smith import (_centrado, _diagonal, _multiplicar,
                         _primos_resonantes, _smith_rectangular)
from .tutte import (_estructura_abeliana, _hay_preimagen_entera,
                    _rango_modular)

#: Primo por defecto cuando el documento no lo declara.
P_EXTERNO = 101

#: Ejemplo directo: retículo columna ``diag(3, 5) Z^2``.
EJEMPLO_DIRECTO = {
    "nombre": "matriz_directa",
    "p": P_EXTERNO,
    "jacobiano": [[3, 0], [0, 5]],
}

#: Ejemplo R1CS cuadratico con testigo ``w = (1, 2, 2)``.
EJEMPLO_R1CS = {
    "nombre": "r1cs_cuadratico",
    "p": P_EXTERNO,
    "n_vars": 3,
    "n_pub": 1,
    "A": [[1, 0, 0], [1, 0, 0]],
    "B": [[0, 1, 0], [1, 0, 0]],
    "C": [[0, 0, 1], [1, 0, 0]],
    "testigo": [1, 2, 2],
}


def json_canonico(obj):
    return json.dumps(obj, indent=2, sort_keys=True,
                      ensure_ascii=False) + "\n"


def sha256_canonico(obj):
    base = {k: v for k, v in obj.items() if k != "sha256"}
    return hashlib.sha256(
        json_canonico(base).encode("utf-8")).hexdigest()


def _producto(fila, vector, p):
    if len(fila) != len(vector):
        raise ValueError("dimension incompatible en el producto")
    return sum(int(a) * int(b) for a, b in zip(fila, vector)) % p


def linearizar_r1cs(p, matriz_a, matriz_b, matriz_c, testigo):
    """Jacobiano entero mod ``p`` de ``(A w)(B w) - (C w)`` en ``w``."""
    if not (len(matriz_a) == len(matriz_b) == len(matriz_c)):
        raise ValueError("A, B y C deben tener el mismo numero de filas")
    filas = len(matriz_a)
    columnas = len(testigo)
    jacobiano = []
    for i in range(filas):
        av = _producto(matriz_a[i], testigo, p)
        bv = _producto(matriz_b[i], testigo, p)
        fila = [(bv * int(matriz_a[i][j])
                 + av * int(matriz_b[i][j])
                 - int(matriz_c[i][j])) % p
                for j in range(columnas)]
        jacobiano.append(fila)
    return jacobiano


def _residuos_r1cs(p, matriz_a, matriz_b, matriz_c, testigo):
    residuos = []
    for i in range(len(matriz_a)):
        av = _producto(matriz_a[i], testigo, p)
        bv = _producto(matriz_b[i], testigo, p)
        cv = _producto(matriz_c[i], testigo, p)
        residuos.append((av * bv - cv) % p)
    return residuos


def _objetivo(filas):
    return [0] * (filas - 1) + [1]


def _resonancias(centrado, factores, columnas):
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


def _clasificar(filas, columnas, rango, indice, obstruccion):
    if rango < filas and obstruccion:
        return "inconsistente_rango"
    if indice > 1:
        return "resonante_torsion"
    if columnas - rango > 0:
        return "subrestringido"
    return "rigido"


def veredicto(p, matriz):
    """Veredicto determinista de una matriz entera, sin el sello."""
    if not matriz or not matriz[0]:
        raise ValueError("el jacobiano es vacio")
    filas = len(matriz)
    columnas = len(matriz[0])
    for fila in matriz:
        if len(fila) != columnas:
            raise ValueError("filas de longitud distinta")
    residuos = [[int(valor) % p for valor in fila] for fila in matriz]
    centrado = [[_centrado(valor, p) for valor in fila]
                for fila in residuos]
    factores, fila_transformacion, columna_transformacion = (
        _smith_rectangular(centrado))
    rango = len(factores)
    diagonal = _diagonal(factores, filas, columnas)
    reconstruccion = _multiplicar(
        _multiplicar(fila_transformacion, centrado), columna_transformacion)
    if reconstruccion != diagonal:
        raise AssertionError("U J V no reconstruye la diagonal de Smith")
    indice = 1
    for factor in factores:
        indice *= factor
    rango_mod_p = _rango_modular(residuos, p)
    obstruccion = not _hay_preimagen_entera(centrado, _objetivo(filas))
    resultado = {
        "p": p,
        "filas": filas,
        "columnas": columnas,
        "jacobiano": [list(fila) for fila in residuos],
        "jacobiano_centrado": [list(fila) for fila in centrado],
        "factores_invariantes": list(factores),
        "diagonal_smith": diagonal,
        "rango_entero": rango,
        "rango_mod_p": rango_mod_p,
        "dof_continuos": columnas - rango,
        "dof_mod_p": columnas - rango_mod_p,
        "indice_latticola": indice,
        "estructura": _estructura_abeliana(factores),
        "reconstruccion_exacta": True,
        "saturado": all(factor <= 1 for factor in factores),
        "imagen_completa": rango == filas,
        "obstruccion_entera": obstruccion,
        "resonancias": _resonancias(centrado, factores, columnas),
        "primos_resonantes": _primos_resonantes(factores),
        "clasificacion": _clasificar(filas, columnas, rango, indice,
                                     obstruccion),
        "verificado": True,
    }
    return resultado


def auditar_matriz(p, matriz):
    """Veredicto sellado de una matriz entera."""
    resultado = veredicto(p, matriz)
    resultado["sha256"] = sha256_canonico(resultado)
    return resultado


def auditar_documento(documento):
    """Audita un documento JSON directo o en forma R1CS."""
    if not isinstance(documento, dict):
        raise ValueError("el documento no es un objeto JSON")
    p = documento.get("p", P_EXTERNO)
    if not isinstance(p, int) or isinstance(p, bool) or p < 3:
        raise ValueError("p debe ser un entero mayor que dos")
    if "jacobiano" in documento or "J" in documento:
        matriz = documento.get("jacobiano", documento.get("J"))
        fuente = "matriz_directa"
        satisfechas = None
        testigo = None
    else:
        claves = ("A", "B", "C")
        if not all(clave in documento for clave in claves):
            raise ValueError(
                "se requiere 'jacobiano'/'J' o las claves A, B y C")
        testigo = documento.get("testigo", documento.get("w"))
        if not isinstance(testigo, list) or not testigo:
            raise ValueError("falta el testigo")
        matriz_a = documento["A"]
        matriz_b = documento["B"]
        matriz_c = documento["C"]
        residuos = _residuos_r1cs(p, matriz_a, matriz_b, matriz_c, testigo)
        matriz = linearizar_r1cs(p, matriz_a, matriz_b, matriz_c, testigo)
        fuente = "r1cs_linealizado"
        satisfechas = all(residuo == 0 for residuo in residuos)
    resultado = veredicto(p, matriz)
    resultado["fuente"] = fuente
    resultado["restricciones_satisfechas"] = satisfechas
    resultado["testigo"] = testigo
    resultado["nombre"] = documento.get("nombre")
    resultado["sha256"] = sha256_canonico(resultado)
    return resultado


def auditar_externo():
    """H_ZK_83: dos ejemplos canonicos y sus leyes de auditoria."""
    directo = auditar_documento(EJEMPLO_DIRECTO)
    cuadratico = auditar_documento(EJEMPLO_R1CS)
    esperado = [[2, 1, -1], [1, 0, 0]]
    linealizado = linearizar_r1cs(
        EJEMPLO_R1CS["p"], EJEMPLO_R1CS["A"], EJEMPLO_R1CS["B"],
        EJEMPLO_R1CS["C"], EJEMPLO_R1CS["testigo"])
    leyes = {
        "directo_torsion": directo["clasificacion"] == "resonante_torsion",
        "directo_indice_15": directo["indice_latticola"] == 15,
        "directo_resonante_3_y_5": directo["primos_resonantes"] == [3, 5],
        "cuadratico_satisface": cuadratico[
            "restricciones_satisfechas"] is True,
        "cuadratico_linealizado": (
            [[_centrado(valor, EJEMPLO_R1CS["p"]) for valor in fila]
             for fila in linealizado]
            == cuadratico["jacobiano_centrado"]),
        "cuadratico_coincide_manual": (
            [[_centrado(valor, EJEMPLO_R1CS["p"]) for valor in fila]
             for fila in esperado]
            == cuadratico["jacobiano_centrado"]),
        "cuadratico_subrestringido": (
            cuadratico["clasificacion"] == "subrestringido"),
        "sellos_recomputan": (
            directo["sha256"] == sha256_canonico(directo)
            and cuadratico["sha256"] == sha256_canonico(cuadratico)),
    }
    resultado = {
        "metodo": "auditoria_r1cs_externa",
        "campo": "int",
        "p": P_EXTERNO,
        "ejemplos": [directo, cuadratico],
        "leyes": leyes,
        "verificado": True,
    }
    _comprobar_externo(resultado)
    return resultado


def _comprobar_externo(resultado):
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley del auditor externo falla")
    for ejemplo in resultado["ejemplos"]:
        if ejemplo["sha256"] != sha256_canonico(ejemplo):
            raise AssertionError("%s: el sello no recomputa"
                                 % ejemplo["nombre"])
        if ejemplo["rango_entero"] > min(ejemplo["filas"],
                                         ejemplo["columnas"]):
            raise AssertionError("%s: rango imposible" % ejemplo["nombre"])
    directo, cuadratico = resultado["ejemplos"]
    if directo["clasificacion"] != "resonante_torsion":
        raise AssertionError("el ejemplo directo deberia resonar")
    if cuadratico["clasificacion"] != "subrestringido":
        raise AssertionError("el ejemplo cuadratico deberia ser laxo")
