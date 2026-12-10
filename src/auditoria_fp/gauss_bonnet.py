"""Gauss-Bonnet discreto: ``sum_v (6 - deg v) = 6 chi`` (H_ZK_99).

``H_ZK_74..H_ZK_76`` midieron la torsion de los solidos platonicos como
complejos de cadenas. Este bloque mide la *curvatura combinatoria* de una
superficie y demuestra que no es un invariante nuevo: es la caracteristica de
Euler, y por tanto un numero entero que se puede calcular sin geometria.

**La identidad primal.** Para una triangulacion de una superficie cerrada,

    sum_v (6 - deg v) = 6 chi.

La prueba es de una linea y no usa angulos: ``sum_v deg v = 2E`` y ``3F = 2E``,
luego

    sum_v (6 - deg v) = 6V - 2E = 6V - 3F = 6(V - E + F) = 6 chi.

El mismo calculo con signo opuesto da la forma **dual**, valida para mapas
tricubicos (todos los vertices de grado 3):

    sum_f (6 - |f|) = 6 chi.

De aqui sale el hecho clasico de los fullerenos: si todas las caras son
pentagonos o hexagonos, entonces ``5 F5 + 6 F6 = 2E = 3V`` y ``F = F5 + F6``,
de modo que

    F5 = 6 chi.

En la esfera (``chi = 2``) todo fullerene tiene **exactamente 12 pentagonos**;
en el toro (``chi = 0``) tiene **cero**, y en genero 2 la cuenta pediria
``-12``, que es imposible: no hay fullerenos de genero 2.

**Los testigos.**

* El tetraedro, el octaedro y el icosaedro dan ``12`` (esfera).
* El toro de Csaszar, la triangulacion de 7 vertices con 21 aristas y 14
  triangulos, da ``0``: todos sus vertices tienen grado 6, de modo que cada
  termino de la suma es nulo. Es el ejemplo minimo de ``chi = 0`` y sirve de
  falsador: si la formula dependiera de la geometria y no de la topologia, un
  toro "plano" como este no podria dar exactamente cero.
* El dodecaedro (dual del icosaedro, 12 pentagonos) confirma la forma dual.

**La homologacion exacta.** Para el toro de Csaszar se calcula la homologacion
entera por la forma normal de Smith de las matrices de borde. El resultado es
``H_0 = Z``, ``H_1 = Z^2``, ``H_2 = Z``, sin torsion: los factores de Smith son
todos ``1``. Esto cierra el circuito ``curvatura -> chi -> Betti`` sin usar
``float`` ni geometria.

**La frontera: el 600-cell.** El 600-cell es un complejo de 120 vertices,
720 aristas, 1200 triangulos y 600 tetraedros. Su frontera es una 3-esfera, con
``chi(S^3) = 0`` por la suma alternada de Euler-Poincare:

    120 - 720 + 1200 - 600 = 0.

La formula de superficies **no** se le puede aplicar a su 2-esqueleto: el
enlace de cada vertice es un icosaedro (12 vertices, 30 aristas, 20 triangulos,
``chi = 2``), no un circulo. La suma primal da ``120 (6 - 12) = -720``, que no
es ``6 chi`` de nada: la curvatura de una 3-variedad se concentra en los
enlaces, no en los vertices. Esa es la frontera exacta del bloque.

Todo es aritmetica entera exacta: cero ``float``, cero red, cero azar.
"""

from fractions import Fraction

from .r1cs_smith import _smith_rectangular

# ---------------------------------------------------------------------------
# Complejos explicitos. Cada cara se orienta para poder calcular la rotacion.
# ---------------------------------------------------------------------------

#: Tetraedro: 4 triangulos, 6 aristas, 4 vertices.
CARAS_TETRAEDRO = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))

#: Cubo: 6 cuadrados, 12 aristas, 8 vertices.
CARAS_CUBO = ((0, 1, 2, 3), (4, 7, 6, 5),
              (0, 4, 5, 1), (1, 5, 6, 2),
              (2, 6, 7, 3), (3, 7, 4, 0))

#: Octaedro: una cara por cada eleccion de eje.
CARAS_OCTAEDRO = tuple((a, b, c)
                       for a in (0, 1) for b in (2, 3) for c in (4, 5))


def _caras_icosaedro():
    """Icosaedro como antiprisma pentagonal: 20 triangulos, 12 vertices."""
    arriba, abajo = 0, 6
    superior = [1, 2, 3, 4, 5]
    inferior = [7, 8, 9, 10, 11]
    caras = []
    for i in range(5):
        caras.append((arriba, superior[i], superior[(i + 1) % 5]))
        caras.append((abajo, inferior[(i + 1) % 5], inferior[i]))
        caras.append((superior[i], inferior[i], inferior[(i + 1) % 5]))
        caras.append((superior[i], inferior[(i + 1) % 5],
                      superior[(i + 1) % 5]))
    return tuple(caras)


CARAS_ICOSAEDRO = _caras_icosaedro()

#: Toro de Csaszar: orbitas de ``(0,1,3)`` y ``(0,1,5)`` bajo ``Z_7``.
CARAS_CSASZAR = tuple(sorted({tuple(sorted((x + k) % 7 for x in cara))
                              for k in range(7)
                              for cara in ((0, 1, 3), (0, 1, 5))}))

#: F-vector del 600-cell: vertices, aristas, triangulos, tetraedros.
F_VECTOR_600 = (120, 720, 1200, 600)


# ---------------------------------------------------------------------------
# Incidencia y caracteristica de Euler.
# ---------------------------------------------------------------------------

def _aristas(caras):
    """Aristas sin repetir de una lista de caras."""
    vistas = set()
    for cara in caras:
        n = len(cara)
        for i in range(n):
            vistas.add(tuple(sorted((cara[i], cara[(i + 1) % n]))))
    return sorted(vistas)


def _grados(caras):
    """Grado de cada vertice."""
    grados = {}
    for cara in caras:
        for vertice in cara:
            grados[vertice] = grados.get(vertice, 0) + 1
    return grados


def _complejo(nombre, caras):
    """F-vector, grados, chi y comprobacion de superficie cerrada."""
    aristas = _aristas(caras)
    grados = _grados(caras)
    vertices = sorted(grados)
    # Cada arista debe estar en exactamente dos caras.
    incidencia = {}
    for cara in caras:
        n = len(cara)
        for i in range(n):
            arista = tuple(sorted((cara[i], cara[(i + 1) % n])))
            incidencia[arista] = incidencia.get(arista, 0) + 1
    cerrada = bool(incidencia) and all(v == 2 for v in incidencia.values())
    return {
        "nombre": nombre,
        "V": len(vertices),
        "E": len(aristas),
        "F": len(caras),
        "chi": len(vertices) - len(aristas) + len(caras),
        "grados": {str(v): int(grados[v]) for v in vertices},
        "caras": [[int(x) for x in cara] for cara in caras],
        "grado_min": min(grados.values()),
        "grado_max": max(grados.values()),
        "cerrada": bool(cerrada),
        "triangular": bool(all(len(c) == 3 for c in caras)),
        "tamanos": sorted({len(c) for c in caras}),
    }


def _dual(caras):
    """Dual combinatorio: un vertice por cara y una cara por vertice.

    La rotacion alrededor de un vertice ``v`` se obtiene de las caras
    orientadas: la cara ``(v, a, b)`` da ``a -> b``. Recorrer ese ciclo
    produce, en orden, las caras del complejo original que contienen ``v``:
    esa es la cara del dual.
    """
    rotacion = {}
    for cara in caras:
        n = len(cara)
        for i in range(n):
            a = cara[i]
            b = cara[(i + 1) % n]
            c = cara[(i + 2) % n]
            rotacion[(a, b)] = c
    indice = {tuple(sorted(cara)): i for i, cara in enumerate(caras)}
    duales = []
    for vertice in sorted({v for cara in caras for v in cara}):
        primero = next(b for (a, b) in rotacion if a == vertice)
        ciclo = [primero]
        actual = rotacion[(vertice, primero)]
        while actual != primero:
            ciclo.append(actual)
            actual = rotacion[(vertice, actual)]
        cara_dual = []
        for i in range(len(ciclo)):
            a = ciclo[i]
            b = ciclo[(i + 1) % len(ciclo)]
            cara_dual.append(indice[tuple(sorted((vertice, a, b)))])
        duales.append(tuple(cara_dual))
    return tuple(duales)


def _curvatura_primal(complejo):
    """``sum_v (6 - deg v)`` a partir de los grados."""
    return sum(6 - int(grado) for grado in complejo["grados"].values())


def _curvatura_dual(complejo):
    """``sum_f (6 - |f|)`` a partir de los tamanos de cara."""
    caras = complejo["caras"]
    return sum(6 - len(cara) for cara in caras)


def _fullerene(vertices, chi=2):
    """Resuelve ``F5`` y ``F6`` para un mapa tricubico de caras de 5 y 6 lados.

    Sistema exacto: ``3V = 2E``, ``V - E + F = chi``, ``F = F5 + F6``,
    ``2E = 5 F5 + 6 F6``. Despejando,

        F5 = 6 chi,   F6 = V/2 - 5 chi.
    """
    vertice = Fraction(vertices)
    aristas = 3 * vertice / 2
    caras = vertice / 2 + chi
    pentagonos = 6 * chi
    hexagonos = caras - pentagonos
    return {
        "V": int(vertices),
        "chi": int(chi),
        "E": int(aristas),
        "F": int(caras),
        "F5": int(pentagonos),
        "F6": int(hexagonos),
        "no_negativo": bool(pentagonos >= 0 and hexagonos >= 0),
        "euler": bool(vertice - aristas + caras == chi),
        "lados": bool(5 * pentagonos + 6 * hexagonos == 2 * aristas),
        "tricubico": bool(3 * vertice == 2 * aristas),
    }


def _homologia_toro():
    """Homologia entera del toro de Csaszar por forma normal de Smith."""
    caras = CARAS_CSASZAR
    aristas = _aristas(caras)
    vertices = sorted({v for cara in caras for v in cara})
    posicion_arista = {arista: i for i, arista in enumerate(aristas)}
    # Borde de cada cara (21 x 14): +1 / -1 segun la orientacion.
    borde2 = [[0] * len(caras) for _ in range(len(aristas))]
    for j, cara in enumerate(caras):
        n = len(cara)
        for i in range(n):
            a, b = cara[i], cara[(i + 1) % n]
            borde2[posicion_arista[tuple(sorted((a, b)))]][j] += (
                1 if (a, b) == tuple(sorted((a, b))) else -1)
    # Borde de cada arista (7 x 21).
    posicion_vertice = {v: i for i, v in enumerate(vertices)}
    borde1 = [[0] * len(aristas) for _ in range(len(vertices))]
    for j, (a, b) in enumerate(aristas):
        borde1[posicion_vertice[a]][j] -= 1
        borde1[posicion_vertice[b]][j] += 1

    def resumen(matriz):
        factores, _u, _v = _smith_rectangular(matriz)
        unos = sum(1 for f in factores if f == 1)
        otros = [f for f in factores if f != 1]
        return {
            "forma": [int(f) for f in factores],
            "unos": unos,
            "otros": otros,
            "rango": unos,
            "libre_de_torsion": bool(all(f == 0 for f in otros)),
        }

    d2 = resumen(borde2)
    d1 = resumen(borde1)
    b0 = len(vertices) - d1["rango"]
    b1 = len(aristas) - d2["rango"] - d1["rango"]
    b2 = len(caras) - d2["rango"]
    return {
        "borde1": d1,
        "borde2": d2,
        "b0": int(b0),
        "b1": int(b1),
        "b2": int(b2),
        "torsion": bool(d1["libre_de_torsion"] and d2["libre_de_torsion"]),
        "genero": int((2 - (b0 - b1 + b2)) // 2),
    }


def auditar_gauss_bonnet():
    """H_ZK_99: Gauss-Bonnet discreto y el 12 de los fullerenos."""
    tetraedro = _complejo("tetraedro", CARAS_TETRAEDRO)
    cubo = _complejo("cubo", CARAS_CUBO)
    octaedro = _complejo("octaedro", CARAS_OCTAEDRO)
    icosaedro = _complejo("icosaedro", CARAS_ICOSAEDRO)
    dodecaedro = _complejo("dodecaedro", _dual(CARAS_ICOSAEDRO))
    toro = _complejo("csaszar", CARAS_CSASZAR)

    # La forma dual necesita los tamanos de cara, ya en ``complejo["caras"]``.
    primales = [tetraedro, octaedro, icosaedro, toro]
    duales = [dodecaedro]
    for complejo in primales:
        complejo["curvatura"] = _curvatura_primal(complejo)
    for complejo in duales:
        complejo["curvatura"] = _curvatura_dual(complejo)

    # Fullerenos: esfera con V = 20 (12 pentagonos) y V = 60 (12 + 20).
    fullerenos = [_fullerene(20), _fullerene(60), _fullerene(8, 0)]
    # El C60 se contrasta ademas con su f-vector conocido.
    c60 = {
        "V": 60, "E": 90, "F": 32, "F5": 12, "F6": 20,
        "euler": bool(60 - 90 + 32 == 2),
        "tricubico": bool(3 * 60 == 2 * 90),
        "lados": bool(5 * 12 + 6 * 20 == 2 * 90),
    }

    # 600-cell: 3-esfera y enlace icosaedrico.
    v600, e600, f600, c600 = F_VECTOR_600
    seiscientos = {
        "f_vector": list(F_VECTOR_600),
        "euler": int(v600 - e600 + f600 - c600),
        "regular": bool(12 * v600 == 2 * e600),
        "aristas_en_triangulos": bool(5 * e600 == 3 * f600),
        "triangulos_en_celdas": bool(2 * f600 == 4 * c600),
        "enlace": {"V": 12, "E": 30, "F": 20, "chi": 12 - 30 + 20},
        "curvatura_2_esqueleto": int(v600 * (6 - 12)),
        "chi_2_esqueleto": int(v600 - e600 + f600),
    }

    homologia = _homologia_toro()

    leyes = {
        "superficies_cerradas": bool(
            all(c["cerrada"] for c in primales + duales)),
        "primal_es_6_chi": bool(
            all(c["triangular"] and c["curvatura"] == 6 * c["chi"]
                for c in primales)),
        "dual_es_6_chi": bool(
            all(c["curvatura"] == 6 * c["chi"] for c in duales)),
        "fullerene_es_6_chi": bool(
            all(f["F5"] == 6 * f["chi"] and f["euler"] and f["lados"]
                and f["tricubico"] for f in fullerenos)),
        "fullerene_es_12": bool(
            all(f["F5"] == 12 for f in fullerenos if f["chi"] == 2)),
        "toro_sin_pentagonos": bool(
            fullerenos[2]["F5"] == 0 and fullerenos[2]["F6"] == 4),
        "c60_coherente": bool(all(c60[k] for k in
                                  ("euler", "tricubico", "lados"))),
        "toro_da_cero": bool(
            toro["chi"] == 0 and toro["curvatura"] == 0
            and toro["grados"] and min(toro["grados"].values()) == 6),
        "dodecaedro_es_12": bool(
            dodecaedro["tamanos"] == [5] and dodecaedro["F"] == 12
            and dodecaedro["curvatura"] == 12),
        "seiscientos_es_3_esfera": bool(
            seiscientos["euler"] == 0
            and seiscientos["regular"]
            and seiscientos["aristas_en_triangulos"]
            and seiscientos["triangulos_en_celdas"]),
        "enlace_es_icosaedro": bool(seiscientos["enlace"]["chi"] == 2),
        "frontera_600": bool(
            seiscientos["curvatura_2_esqueleto"] == -720
            and seiscientos["chi_2_esqueleto"] == 600
            and 6 * seiscientos["chi_2_esqueleto"] != -720),
        "homologia_sin_torsion": bool(homologia["torsion"]),
        "homologia_del_toro": bool(
            homologia["b0"] == 1 and homologia["b1"] == 2
            and homologia["b2"] == 1 and homologia["genero"] == 1),
        "euler_es_betti": bool(
            toro["chi"] == homologia["b0"] - homologia["b1"]
            + homologia["b2"]),
    }
    return {
        "metodo": "euler_poincare_y_smith",
        "campo": "int",
        "primales": primales,
        "duales": duales,
        "fullerenos": fullerenos,
        "c60": c60,
        "seiscientos": seiscientos,
        "homologia": homologia,
        "leyes": leyes,
        "verificado": True,
    }


def _comprobar_gauss_bonnet(resultado):
    """Recomputa el bloque y exige el 12, el 0 del toro y la homologacion."""
    esperado = auditar_gauss_bonnet()
    if resultado != esperado:
        raise AssertionError("el bloque de Gauss-Bonnet no recomputa")
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley de Gauss-Bonnet falla")
    for complejo in resultado["primales"]:
        if complejo["curvatura"] != 6 * complejo["chi"]:
            raise AssertionError("la curvatura primal no es 6 chi")
    if [f["F5"] for f in resultado["fullerenos"]] != [12, 12, 0]:
        raise AssertionError("un fullerene no tiene 12 pentagonos")
    if resultado["seiscientos"]["euler"] != 0:
        raise AssertionError("el 600-cell no tiene Euler 0")
    if not resultado["homologia"]["torsion"]:
        raise AssertionError("la homologacion del toro tiene torsion")
