"""H_ZK_39: polinomio bivariado de Tutte, dualidad de Whitney y flujos.

Se calcula el polinomio de Tutte

    T_G(x, y) = sum_{A subconjunto de aristas} (x-1)^{c(A)-c(G)}
                (y-1)^{|A|-|V|+c(A)}

de forma exacta mediante la recurrencia de contraccion-delecion:

* arista regular: ``T_G = T_{G \\ e} + T_{G / e}``;
* puente: ``T_G = x T_{G / e}``;
* lazo: ``T_G = y T_{G \\ e}``.

El resultado es un diccionario ``(i, j) -> coeficiente`` con coeficientes
enteros. La implementacion usa solo ``int``; las evaluaciones se hacen con
``Fraction`` cuando el punto no es entero. La memoizacion compara formas
canonicas de los multigrafos ( componentes conexas y minimo sobre todas las
permutaciones de sus vertices), de modo que dos grafos isomorfos comparten
entrada sin confundir grafos distintos.

Evaluaciones certificadas:

    T_G(1, 1) = arboles abarcadores
    T_G(2, 1) = bosques abarcadores
    T_G(1, 2) = subgrafos conexos abarcadores
    T_G(2, 0) = orientaciones aciclicas
    T_G(0, 2) = orientaciones totalmente ciclicas

La dualidad plana de Whitney se comprueba con el constructor de duales por
sistemas de rotacion (dardos y permutacion de caras): ``T_{G*}(x, y) =
T_G(y, x)``. Se certifican ``K4 ~ K4*``, ``C3 ~ B3`` (triangulo y banana de
tres aristas paralelas), ``K_{1,3} ~ L3`` (estrella y vertice con tres
lazos) y el puente de Wheatstone frente a su dual.

Finalmente, el polinomio de flujos ``F_p`` nulos en ningun lugar es

    F_G(p) = (-1)^{|E|-|V|+c} T_G(0, 1-p),

y se contrasta con el conteo bruto sobre ``F_p``. En ``K4`` y ``p = 5`` hay
24 flujos sin ceros; en la pata (dos triangulos unidos por un puente) el
polinomio se anula porque todo flujo mata el puente.

Todo es exacto: cero ``float``, cero red, cero reloj.
"""

from fractions import Fraction
from itertools import combinations, permutations, product

PRIMO_FLUJOS = 5

# ---------------------------------------------------------------------------
# Grafos canonicos y sistemas de rotacion.
# ---------------------------------------------------------------------------

ARISTAS_K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
ROTACION_K4 = [[1, 2, 3], [0, 3, 2], [0, 1, 3], [0, 2, 1]]

ARISTAS_C3 = [(0, 1), (0, 2), (1, 2)]
ROTACION_C3 = [[1, 2], [2, 0], [0, 1]]

ARISTAS_B3 = [(0, 1), (0, 1), (0, 1)]

ARISTAS_K13 = [(0, 1), (0, 2), (0, 3)]
ROTACION_K13 = [[1, 2, 3], [0], [0], [0]]

ARISTAS_L3 = [(0, 0), (0, 0), (0, 0)]

ARISTAS_C4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
ROTACION_C4 = [[1, 3], [2, 0], [3, 1], [0, 2]]

# Puente de Wheatstone: K4 menos la arista 0-3.
ARISTAS_WHEATSTONE = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
ROTACION_WHEATSTONE = [[1, 2], [2, 3, 0], [0, 3, 1], [1, 2]]

# Pata: dos triangulos (0,1,2) y (3,4,5) unidos por el puente 2-3.
ARISTAS_PATA = [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (2, 3)]

GRAFOS = {
    "K4": {"nodos": 4, "aristas": ARISTAS_K4,
           "rotacion": ROTACION_K4},
    "C3": {"nodos": 3, "aristas": ARISTAS_C3,
           "rotacion": ROTACION_C3},
    "B3": {"nodos": 2, "aristas": ARISTAS_B3, "rotacion": None},
    "K13": {"nodos": 4, "aristas": ARISTAS_K13,
            "rotacion": ROTACION_K13},
    "L3": {"nodos": 1, "aristas": ARISTAS_L3, "rotacion": None},
    "C4": {"nodos": 4, "aristas": ARISTAS_C4,
           "rotacion": ROTACION_C4},
    "W": {"nodos": 4, "aristas": ARISTAS_WHEATSTONE,
          "rotacion": ROTACION_WHEATSTONE},
    "Pata": {"nodos": 6, "aristas": ARISTAS_PATA, "rotacion": None},
}

PARES_DUALES = ("K4", "C3", "K13", "C4", "W")

T_K4 = {
    (3, 0): 1, (2, 0): 3, (1, 0): 2, (1, 1): 4,
    (0, 1): 2, (0, 2): 3, (0, 3): 1,
}


# ---------------------------------------------------------------------------
# Utilidades de polinomios exactos.
# ---------------------------------------------------------------------------

def _sumar(a, b):
    resultado = dict(a)
    for monomio, coeficiente in b.items():
        resultado[monomio] = resultado.get(monomio, 0) + coeficiente
        if not resultado[monomio]:
            del resultado[monomio]
    return resultado


def _desplazar(polinomio, x=0, y=0):
    return {(i + x, j + y): coeficiente
            for (i, j), coeficiente in polinomio.items()
            if coeficiente}


def _evaluar(polinomio, x, y):
    total = Fraction(0)
    for (i, j), coeficiente in polinomio.items():
        total += Fraction(coeficiente) * Fraction(x) ** i * Fraction(y) ** j
    return total


def _intercambiar(polinomio):
    return {(j, i): coeficiente for (i, j), coeficiente in polinomio.items()}


def _serializar(polinomio):
    return [[i, j, coeficiente]
            for (i, j), coeficiente in sorted(polinomio.items())
            if coeficiente]


# ---------------------------------------------------------------------------
# Grafos: componentes, puentes, contraccion y forma canonica.
# ---------------------------------------------------------------------------

def _raices(nodos, aristas):
    padre = list(range(nodos))

    def raiz(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    for u, v in aristas:
        if u != v:
            ru, rv = raiz(u), raiz(v)
            if ru != rv:
                padre[ru] = rv
    return [raiz(i) for i in range(nodos)]


def _componentes(nodos, aristas):
    return len(set(_raices(nodos, aristas)))


def _es_puente(nodos, aristas, indice):
    u, v = aristas[indice]
    if u == v:
        return False
    antes = _componentes(nodos, aristas)
    despues = _componentes(
        nodos, [arista for k, arista in enumerate(aristas) if k != indice])
    return despues == antes + 1


def _contratar(nodos, aristas, indice):
    """Contrae la arista ``indice`` (``u`` y ``v`` se fusionan en ``u``)."""
    u, v = aristas[indice]
    if u == v:
        return nodos, list(aristas)
    mapa = {u: u, v: u}
    nuevas = []
    for k, (a, b) in enumerate(aristas):
        if k == indice:
            continue
        nuevas.append((mapa.get(a, a), mapa.get(b, b)))
    return nodos, nuevas


def _clave_componente(vertices, aristas):
    """Minimo de la lista de aristas sobre todas las reetiquetaciones."""
    vertices = sorted(vertices)
    conjunto = set(vertices)
    propias = [(u, v) for (u, v) in aristas
               if u in conjunto and v in conjunto]
    mejor = None
    for perm in permutations(vertices):
        mapa = {viejo: nuevo for nuevo, viejo in enumerate(perm)}
        etiquetadas = sorted(
            (min(mapa[u], mapa[v]), max(mapa[u], mapa[v]))
            for u, v in propias)
        clave = tuple(etiquetadas)
        if mejor is None or clave < mejor:
            mejor = clave
    return mejor


def _clave_canonica(nodos, aristas):
    """Forma canonica exacta salvo isomorfismo (ignora vertices aislados)."""
    raices = _raices(nodos, aristas)
    grupos = {}
    for vertice, raiz in enumerate(raices):
        grupos.setdefault(raiz, []).append(vertice)
    componentes = []
    for vertices in grupos.values():
        conjunto = set(vertices)
        propias = [(u, v) for (u, v) in aristas
                   if u in conjunto and v in conjunto]
        if not propias:
            continue
        componentes.append(_clave_componente(vertices, propias))
    componentes.sort()
    return tuple(componentes)


_MEMO_TUTTE = {}


def _tutte(nodos, aristas):
    """Polinomio de Tutte exacto por contraccion-delecion memoizada."""
    aristas = list(aristas)
    clave = _clave_canonica(nodos, aristas)
    if clave in _MEMO_TUTTE:
        return dict(_MEMO_TUTTE[clave])
    if not aristas:
        resultado = {(0, 0): 1}
    else:
        u, v = aristas[0]
        if u == v:
            resultado = _desplazar(
                _tutte(nodos, aristas[1:]), y=1)
        elif _es_puente(nodos, aristas, 0):
            nodos_c, aristas_c = _contratar(nodos, aristas, 0)
            resultado = _desplazar(
                _tutte(nodos_c, aristas_c), x=1)
        else:
            borrada = _tutte(nodos, aristas[1:])
            nodos_c, aristas_c = _contratar(nodos, aristas, 0)
            resultado = _sumar(borrada, _tutte(nodos_c, aristas_c))
    _MEMO_TUTTE[clave] = dict(resultado)
    return resultado


def _evaluar_polinomio(nodos, aristas, x, y):
    return _evaluar(_tutte(nodos, aristas), x, y)


# ---------------------------------------------------------------------------
# Conteos independientes para certificar las evaluaciones.
# ---------------------------------------------------------------------------

def _subconjuntos(aristas):
    for mascara in range(1 << len(aristas)):
        yield [aristas[k] for k in range(len(aristas)) if mascara >> k & 1]


def _aciclico(nodos, aristas):
    padre = list(range(nodos))

    def raiz(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    for u, v in aristas:
        ru, rv = raiz(u), raiz(v)
        if ru == rv:
            return False
        padre[ru] = rv
    return True


def _conexo(nodos, aristas):
    if nodos == 0:
        return True
    return len(set(_raices(nodos, aristas))) == 1


def _contar_arboles(nodos, aristas):
    return sum(1 for sub in _subconjuntos(aristas)
               if len(sub) == nodos - 1 and _conexo(nodos, sub))


def _contar_bosques(nodos, aristas):
    return sum(1 for sub in _subconjuntos(aristas)
               if _aciclico(nodos, sub))


def _contar_conexos(nodos, aristas):
    return sum(1 for sub in _subconjuntos(aristas)
               if _conexo(nodos, sub))


def _orientaciones(nodos, aristas):
    for bits in product((0, 1), repeat=len(aristas)):
        yield [(u, v) if bit else (v, u)
               for (u, v), bit in zip(aristas, bits)]


def _dir_aciclico(nodos, dirigidas):
    adyacencia = [[] for _ in range(nodos)]
    for u, v in dirigidas:
        adyacencia[u].append(v)
    color = [0] * nodos

    def visita(x):
        color[x] = 1
        for y in adyacencia[x]:
            if color[y] == 1:
                return False
            if color[y] == 0 and not visita(y):
                return False
        color[x] = 2
        return True

    for v in range(nodos):
        if color[v] == 0 and not visita(v):
            return False
    return True


def _fuertemente_conexo(nodos, dirigidas):
    if nodos == 1:
        return True
    avance = [[] for _ in range(nodos)]
    retroceso = [[] for _ in range(nodos)]
    for u, v in dirigidas:
        avance[u].append(v)
        retroceso[v].append(u)

    def alcanza(grafo):
        visto = [False] * nodos
        pila = [0]
        visto[0] = True
        while pila:
            x = pila.pop()
            for y in grafo[x]:
                if not visto[y]:
                    visto[y] = True
                    pila.append(y)
        return all(visto)

    return alcanza(avance) and alcanza(retroceso)


def _contar_orientaciones_aciclicas(nodos, aristas):
    return sum(1 for dirigidas in _orientaciones(nodos, aristas)
               if _dir_aciclico(nodos, dirigidas))


def _contar_totalmente_ciclicas(nodos, aristas):
    return sum(1 for dirigidas in _orientaciones(nodos, aristas)
               if _fuertemente_conexo(nodos, dirigidas))


# ---------------------------------------------------------------------------
# Flujos nulos en ningun lugar sobre F_p.
# ---------------------------------------------------------------------------

def _kcl(nodos, aristas, flujo, p):
    residuos = [0] * nodos
    for (u, v), valor in zip(aristas, flujo):
        residuos[u] = (residuos[u] + valor) % p
        residuos[v] = (residuos[v] - valor) % p
    return residuos


def _contar_flujos(nodos, aristas, p):
    total = 0
    for flujo in product(range(p), repeat=len(aristas)):
        if any(valor == 0 for valor in flujo):
            continue
        if all(residuo == 0
               for residuo in _kcl(nodos, aristas, flujo, p)):
            total += 1
    return total


def _flujos_de_tutte(polinomio, nodos, aristas, p):
    signo = (-1) ** (len(aristas) - nodos + _componentes(nodos, aristas))
    return signo * int(_evaluar(polinomio, 0, 1 - p))


def _puentes(nodos, aristas):
    return [indice for indice in range(len(aristas))
            if _es_puente(nodos, aristas, indice)]


# ---------------------------------------------------------------------------
# Dual plano por sistemas de rotacion.
# ---------------------------------------------------------------------------

def _dardos(aristas):
    dardo = {}
    for indice, (u, v) in enumerate(aristas):
        if u == v:
            raise ValueError("el sistema de rotacion no admite lazos")
        dardo[(u, v)] = 2 * indice
        dardo[(v, u)] = 2 * indice + 1
    return dardo, [d ^ 1 for d in range(2 * len(aristas))]


def _sigma(nodos, aristas, rotacion):
    dardo, _ = _dardos(aristas)
    sigma = [None] * (2 * len(aristas))
    for vertice in range(nodos):
        orden = list(rotacion[vertice])
        if len(set(orden)) != len(orden):
            raise ValueError("rotacion con vecinos repetidos")
        dardos_vertice = []
        for vecino in orden:
            if (vertice, vecino) not in dardo:
                raise ValueError("la rotacion usa una arista inexistente")
            dardos_vertice.append(dardo[(vertice, vecino)])
        if len(dardos_vertice) != len(orden):
            raise ValueError("rotacion invalida")
        for k, d in enumerate(dardos_vertice):
            sigma[d] = dardos_vertice[(k + 1) % len(dardos_vertice)]
    if any(s is None for s in sigma):
        raise ValueError("rotacion incompleta")
    return sigma


def _caras(sigma, alpha):
    phi = [sigma[alpha[d]] for d in range(len(sigma))]
    visto = [False] * len(sigma)
    ciclos = []
    for d in range(len(sigma)):
        if visto[d]:
            continue
        ciclo = []
        actual = d
        while not visto[actual]:
            visto[actual] = True
            ciclo.append(actual)
            actual = phi[actual]
        ciclos.append(ciclo)
    orden = sorted(range(len(ciclos)), key=lambda i: min(ciclos[i]))
    caras = [ciclos[viejo] for viejo in orden]
    cara_de = [0] * len(sigma)
    for indice, ciclo in enumerate(caras):
        for d in ciclo:
            cara_de[d] = indice
    return caras, cara_de, phi


def _dual(nodos, aristas, rotacion):
    sigma = _sigma(nodos, aristas, rotacion)
    _, alpha = _dardos(aristas)
    caras, cara_de, phi = _caras(sigma, alpha)
    dual_aristas = [(cara_de[2 * e], cara_de[2 * e + 1])
                    for e in range(len(aristas))]
    dual_rotacion = [[cara_de[alpha[d]] for d in ciclo]
                     for ciclo in caras]
    return {
        "nodos": len(caras),
        "aristas": dual_aristas,
        "rotacion": dual_rotacion,
        "sigma": phi,
    }


def _grados(nodos, aristas):
    grados = [0] * nodos
    for u, v in aristas:
        if u == v:
            grados[u] += 2
        else:
            grados[u] += 1
            grados[v] += 1
    return grados


# ---------------------------------------------------------------------------
# H_ZK_41: polinomio cromatico y dualidad planar coloracion-flujo.
# ---------------------------------------------------------------------------

PRIMO_COLORACION = 5


def _binomial(n, k):
    if k < 0 or k > n:
        return 0
    resultado = 1
    for j in range(k):
        resultado = resultado * (n - j) // (j + 1)
    return resultado


def _cromatico(nodos, aristas):
    """``P_G(q) = (-1)^{|V|-c} q^c T_G(1-q, 0)`` como ``{exponente: coef}``.

    Solo sobreviven los monomios ``(i, 0)`` del polinomio de Tutte, porque
    ``0^j = 0`` para ``j > 0``. La expansion ``(1-q)^i = sum_k C(i,k)``
    ``(-q)^k`` es exacta sobre ``int``.
    """
    polinomio = _tutte(nodos, aristas)
    componentes = _componentes(nodos, aristas)
    signo = (-1) ** (nodos - componentes)
    resultado = {}
    for (i, j), coeficiente in polinomio.items():
        if j:
            continue
        for k in range(i + 1):
            exponente = componentes + k
            termino = (signo * coeficiente * _binomial(i, k)
                       * (-1) ** k)
            resultado[exponente] = resultado.get(exponente, 0) + termino
    return {e: v for e, v in resultado.items() if v}


def _flujos_polinomio(nodos, aristas):
    """``F_G(q) = (-1)^{|E|-|V|+c} T_G(0, 1-q)`` como ``{exponente: coef}``.

    Solo sobreviven los monomios ``(0, j)``, porque ``x = 0``. La expansion
    ``(1-q)^j = sum_k C(j,k) (-q)^k`` es exacta sobre ``int``.
    """
    polinomio = _tutte(nodos, aristas)
    componentes = _componentes(nodos, aristas)
    signo = (-1) ** (len(aristas) - nodos + componentes)
    resultado = {}
    for (i, j), coeficiente in polinomio.items():
        if i:
            continue
        for k in range(j + 1):
            termino = (signo * coeficiente * _binomial(j, k)
                       * (-1) ** k)
            resultado[k] = resultado.get(k, 0) + termino
    return {e: v for e, v in resultado.items() if v}


def _evaluar_univariado(polinomio, q):
    total = 0
    for exponente, coeficiente in polinomio.items():
        total += coeficiente * q ** exponente
    return total


def _serializar_univariado(polinomio):
    return [[exponente, coeficiente]
            for exponente, coeficiente in sorted(polinomio.items())
            if coeficiente]


def _contar_coloraciones(nodos, aristas, q):
    """Coloraciones propias con ``q`` colores por fuerza bruta."""
    total = 0
    for colores in product(range(q), repeat=nodos):
        if all(colores[u] != colores[v] for u, v in aristas):
            total += 1
    return total


def _numero_cromatico(polinomio):
    """Minimo ``q >= 1`` con ``P_G(q) > 0``."""
    for q in range(1, len(polinomio) + 2):
        if _evaluar_univariado(polinomio, q) > 0:
            return q
    return None


def _numero_cromatico_bruto(nodos, aristas):
    for q in range(1, nodos + 2):
        if _contar_coloraciones(nodos, aristas, q) > 0:
            return q
    return None


def _desplazar_univariado(polinomio, desplazamiento):
    return {exponente + desplazamiento: coeficiente
            for exponente, coeficiente in polinomio.items()
            if coeficiente}


def _informe_cromatico(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = grafo["aristas"]
    cromatico = _cromatico(nodos, aristas)
    evaluaciones = {str(q): _evaluar_univariado(cromatico, q)
                    for q in range(1, PRIMO_COLORACION + 1)}
    brutos = {str(q): _contar_coloraciones(nodos, aristas, q)
              for q in range(1, PRIMO_COLORACION + 1)}
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": _componentes(nodos, aristas),
        "cromatico": _serializar_univariado(cromatico),
        "evaluaciones": evaluaciones,
        "conteos_brutos": brutos,
        "identidad_conteo": all(evaluaciones[q] == brutos[q]
                                for q in evaluaciones),
        "numero_cromatico": _numero_cromatico(cromatico),
        "numero_cromatico_bruto": _numero_cromatico_bruto(
            nodos, aristas),
    }


def _informe_dualidad_cromatica(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = grafo["aristas"]
    rotacion = grafo["rotacion"]
    if rotacion is None:
        raise ValueError("%s no tiene sistema de rotacion" % nombre)
    dual = _dual(nodos, aristas, rotacion)
    cromatico = _cromatico(nodos, aristas)
    flujos_dual = _flujos_polinomio(dual["nodos"], dual["aristas"])
    q_por_flujos = _desplazar_univariado(flujos_dual, 1)
    evaluaciones = {}
    for q in range(2, PRIMO_COLORACION + 1):
        evaluaciones[str(q)] = {
            "P_G": _evaluar_univariado(cromatico, q),
            "q_F_dual": _evaluar_univariado(q_por_flujos, q),
        }
    return {
        "G": nombre,
        "dual_nodos": dual["nodos"],
        "dual_aristas": [list(arista) for arista in dual["aristas"]],
        "dual_grados": sorted(_grados(dual["nodos"], dual["aristas"])),
        "cromatico": _serializar_univariado(cromatico),
        "flujos_dual": _serializar_univariado(flujos_dual),
        "q_por_flujos_dual": _serializar_univariado(q_por_flujos),
        "identidad": cromatico == q_por_flujos,
        "evaluaciones": evaluaciones,
    }


CROMATICOS_CANONICOS = {
    "K4": {4: 1, 3: -6, 2: 11, 1: -6},
    "C3": {3: 1, 2: -3, 1: 2},
    "B3": {2: 1, 1: -1},
    "K13": {4: 1, 3: -3, 2: 3, 1: -1},
    "C4": {4: 1, 3: -4, 2: 6, 1: -3},
}

NUMEROS_CROMATICOS = {
    "K4": 4, "C3": 3, "B3": 2, "K13": 2, "C4": 2, "W": 3, "Pata": 3,
}


def auditar_tutte_coloracion():
    """Ejecuta H_ZK_41: cromatico por Tutte y dualidad planar de flujos."""
    p = PRIMO_COLORACION
    _MEMO_TUTTE.clear()
    grafos = {}
    for nombre in ("K4", "C3", "B3", "K13", "C4", "W", "Pata"):
        grafos[nombre] = _informe_cromatico(nombre)
    dualidad = {nombre: _informe_dualidad_cromatica(nombre)
                for nombre in PARES_DUALES}
    resultado = {
        "metodo": "tutte_coloracion_dualidad_planar",
        "p": p,
        "grafos": grafos,
        "dualidad": dualidad,
        "verificado": True,
    }
    _comprobar_invariantes_coloracion(resultado)
    return resultado


def _comprobar_invariantes_coloracion(resultado):
    if resultado["p"] != PRIMO_COLORACION:
        raise AssertionError("el primo de coloracion no es 5")
    grafos = resultado["grafos"]
    for nombre, esperado in CROMATICOS_CANONICOS.items():
        if grafos[nombre]["cromatico"] != _serializar_univariado(esperado):
            raise AssertionError(
                "el cromatico de %s no coincide con la forma cerrada" % nombre)
    for nombre, chi in NUMEROS_CROMATICOS.items():
        if grafos[nombre]["numero_cromatico"] != chi:
            raise AssertionError(
                "el numero cromatico de %s no es %d" % (nombre, chi))
        if grafos[nombre]["numero_cromatico_bruto"] != chi:
            raise AssertionError(
                "la fuerza bruta no da chi = %d para %s" % (chi, nombre))
    for nombre, informe in grafos.items():
        if not informe["identidad_conteo"]:
            raise AssertionError(
                "el cromatico de %s no coincide con el conteo bruto" % nombre)
    if grafos["K4"]["evaluaciones"]["5"] != 120:
        raise AssertionError("P_K4(5) no es 120")
    dualidad = resultado["dualidad"]
    for nombre, informe in dualidad.items():
        if not informe["identidad"]:
            raise AssertionError(
                "la dualidad cromatica falla para %s" % nombre)
        for q, valores in informe["evaluaciones"].items():
            if valores["P_G"] != valores["q_F_dual"]:
                raise AssertionError(
                    "la dualidad cromatica falla para %s en q = %s"
                    % (nombre, q))
    if dualidad["K4"]["dual_nodos"] != 4:
        raise AssertionError("K4* no tiene 4 caras")
    if dualidad["C3"]["dual_grados"] != [3, 3]:
        raise AssertionError("C3* no es la banana de tres aristas")
    if dualidad["C4"]["dual_grados"] != [4, 4]:
        raise AssertionError("C4* no es la banana de cuatro aristas")
    if dualidad["W"]["dual_nodos"] != 3:
        raise AssertionError("W* no tiene 3 caras")


def cromatico_polinomio(nombre):
    """Polinomio cromatico serializado de un grafo canonico."""
    grafo = GRAFOS[nombre]
    return _serializar_univariado(
        _cromatico(grafo["nodos"], grafo["aristas"]))


# ---------------------------------------------------------------------------
# H_ZK_44: polinomio de fiabilidad de todas las terminales (v2.2.0).
# ---------------------------------------------------------------------------

PUNTOS_FIABILIDAD = (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4))

GRAFOS_FIABILIDAD = ("K4", "C3", "C4", "K13", "W", "Pata")


def _fiabilidad(nodos, aristas):
    """``R_G(p) = sum_{A conexo} p^{|A|} (1-p)^{|E|-|A|}`` sobre ``int``.

    Recorre los ``2^{|E|}`` subconjuntos, retiene los conexos y expande
    ``(1-p)^k = sum_j C(k,j) (-1)^j p^j`` con coeficientes binomiales
    exactos. Devuelve ``{exponente: coeficiente}``.
    """
    total_aristas = len(aristas)
    resultado = {}
    for subconjunto in _subconjuntos(aristas):
        if not _conexo(nodos, subconjunto):
            continue
        libres = total_aristas - len(subconjunto)
        for j in range(libres + 1):
            coeficiente = _binomial(libres, j) * (-1) ** j
            exponente = len(subconjunto) + j
            resultado[exponente] = resultado.get(exponente, 0) + coeficiente
    return {exponente: coeficiente
            for exponente, coeficiente in resultado.items() if coeficiente}


def _fiabilidad_desde_tutte(polinomio, nodos, aristas):
    """``p^{|V|-1} sum_j t_j (1-p)^{|E|-|V|+1-j}`` con ``t_j = sum_i T[i,j]``.

    Es la especializacion ``T_G(1, 1/(1-p))`` multiplicada por
    ``p^{|V|-1} (1-p)^{|E|-|V|+1}``, escrita como identidad polinomica
    exacta para no dividir por ``1-p`` en ningun punto.
    """
    if _componentes(nodos, aristas) != 1:
        raise ValueError("la fiabilidad exige un grafo conexo")
    total_aristas = len(aristas)
    por_j = {}
    for (i, j), coeficiente in polinomio.items():
        por_j[j] = por_j.get(j, 0) + coeficiente
    resultado = {}
    for j, coeficiente in por_j.items():
        libres = total_aristas - nodos + 1 - j
        if libres < 0:
            raise AssertionError("monomio de Tutte fuera del ciclo espacio")
        for k in range(libres + 1):
            exponente = nodos - 1 + k
            termino = coeficiente * _binomial(libres, k) * (-1) ** k
            resultado[exponente] = resultado.get(exponente, 0) + termino
    return {exponente: coeficiente
            for exponente, coeficiente in resultado.items() if coeficiente}


def _serializar_fraccion(valor):
    valor = Fraction(valor)
    return [valor.numerator, valor.denominator]


def _informe_fiabilidad(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = grafo["aristas"]
    polinomio = _fiabilidad(nodos, aristas)
    desde_tutte = _fiabilidad_desde_tutte(
        _tutte(nodos, aristas), nodos, aristas)
    evaluaciones = {}
    for punto in PUNTOS_FIABILIDAD:
        clave = "%d/%d" % (punto.numerator, punto.denominator)
        evaluaciones[clave] = _serializar_fraccion(
            _evaluar_univariado(polinomio, punto))
    medio = PUNTOS_FIABILIDAD[1]
    t_1_2 = int(_evaluar(_tutte(nodos, aristas), 1, 2))
    dos_e = 1 << len(aristas)
    valor_medio = _evaluar_univariado(polinomio, medio)
    valores = [Fraction(_evaluar_univariado(polinomio, punto))
               for punto in PUNTOS_FIABILIDAD]
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": _componentes(nodos, aristas),
        "fiabilidad": _serializar_univariado(polinomio),
        "evaluaciones": evaluaciones,
        "R_0": _serializar_fraccion(_evaluar_univariado(polinomio, 0)),
        "R_1": _serializar_fraccion(_evaluar_univariado(polinomio, 1)),
        "identidad_tutte": polinomio == desde_tutte,
        "identidad_medio": {
            "T_1_2": t_1_2,
            "dos_E": dos_e,
            "valor": _serializar_fraccion(valor_medio),
            "identidad": valor_medio == Fraction(t_1_2, dos_e),
        },
        "monotono": bool(0 < valores[0] < valores[1] < valores[2] < 1),
    }


FIABILIDADES_CANONICAS = {
    "K4": {3: 16, 4: -33, 5: 24, 6: -6},
    "C3": {2: 3, 3: -2},
    "C4": {3: 4, 4: -3},
    "K13": {3: 1},
    "W": {3: 8, 4: -11, 5: 4},
    "Pata": {5: 9, 6: -12, 7: 4},
}

FIABILIDAD_MEDIA_CANONICA = {
    "K4": Fraction(19, 32),
    "C3": Fraction(1, 2),
    "K13": Fraction(1, 8),
    "C4": Fraction(5, 16),
    "W": Fraction(7, 16),
    "Pata": Fraction(1, 8),
}


def auditar_tutte_fiabilidad():
    """Ejecuta H_ZK_44: fiabilidad de todas las terminales desde Tutte."""
    grafos = {nombre: _informe_fiabilidad(nombre)
              for nombre in GRAFOS_FIABILIDAD}
    resultado = {
        "metodo": "tutte_fiabilidad_terminales",
        "variable": "p",
        "puntos": ["%d/%d" % (punto.numerator, punto.denominator)
                   for punto in PUNTOS_FIABILIDAD],
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_invariantes_fiabilidad(resultado)
    return resultado


def _comprobar_invariantes_fiabilidad(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_FIABILIDAD):
        raise AssertionError("faltan o sobran grafos de fiabilidad")
    for nombre, esperado in FIABILIDADES_CANONICAS.items():
        if grafos[nombre]["fiabilidad"] != _serializar_univariado(esperado):
            raise AssertionError(
                "la fiabilidad de %s no coincide con la forma cerrada"
                % nombre)
    for nombre, esperado in FIABILIDAD_MEDIA_CANONICA.items():
        valor = grafos[nombre]["evaluaciones"]["1/2"]
        if Fraction(valor[0], valor[1]) != esperado:
            raise AssertionError(
                "R_%s(1/2) no vale %s" % (nombre, esperado))
    for nombre, informe in grafos.items():
        if not informe["identidad_tutte"]:
            raise AssertionError(
                "la fiabilidad de %s no coincide con Tutte" % nombre)
        if not informe["identidad_medio"]["identidad"]:
            raise AssertionError(
                "R_%s(1/2) no coincide con T(1,2)/2^|E|" % nombre)
        if informe["R_0"] != [0, 1]:
            raise AssertionError("R_%s(0) no es 0" % nombre)
        if informe["R_1"] != [1, 1]:
            raise AssertionError("R_%s(1) no es 1" % nombre)
        if not informe["monotono"]:
            raise AssertionError(
                "la fiabilidad de %s no es estrictamente monotona" % nombre)
    if grafos["K4"]["identidad_medio"]["T_1_2"] != 38:
        raise AssertionError("K4 no tiene 38 subgrafos conexos")


def fiabilidad_polinomio(nombre):
    """Polinomio de fiabilidad serializado de un grafo canonico."""
    grafo = GRAFOS[nombre]
    return _serializar_univariado(
        _fiabilidad(grafo["nodos"], grafo["aristas"]))


# ---------------------------------------------------------------------------
# H_ZK_47: polinomio de flujos sin ceros sobre Z_k.
#
# Un flujo sin ceros es una asignacion ``f: E -> Z_k \ {0}`` con
# ``B f = 0`` en ``Z_k``. Su numero ``F_G(k)`` coincide con la
# especializacion ``(-1)^{|E|-|V|+c} T_G(0, 1-k)`` del polinomio de Tutte.
# La auditoria enumera los ``(k-1)^{|E|}`` flujos para ``k = 2, 3, 4, 5`` y
# compara el conteo bruto con el polinomio extraido de Tutte.
# ---------------------------------------------------------------------------

VALORES_FLUJOS_SIN_CEROS = (2, 3, 4, 5)

GRAFOS_FLUJOS_SIN_CEROS = ("K4", "C3", "C4", "K13", "W", "Pata")

FLUJOS_SIN_CEROS_CANONICOS = {
    "K4": {0: -6, 1: 11, 2: -6, 3: 1},
    "C3": {0: -1, 1: 1},
    "C4": {0: -1, 1: 1},
    "K13": {},
    "W": {0: 2, 1: -3, 2: 1},
    "Pata": {},
}


def _flujo_sin_ceros(nodos, aristas, k):
    """Cuenta los flujos sin ceros sobre ``Z_k`` por fuerza bruta."""
    return _contar_flujos(nodos, aristas, k)


def _flujos_sin_ceros_desde_tutte(polinomio, nodos, aristas, k):
    """``(-1)^{|E|-|V|+c} T_G(0, 1-k)`` evaluado en un entero ``k``."""
    return _flujos_de_tutte(polinomio, nodos, aristas, k)


def _informe_flujos_sin_ceros(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = grafo["aristas"]
    tuttes = _tutte(nodos, aristas)
    polinomio = _flujos_polinomio(nodos, aristas)
    brutos = {}
    tuttes_k = {}
    polinomios_k = {}
    for k in VALORES_FLUJOS_SIN_CEROS:
        clave = str(k)
        brutos[clave] = _flujo_sin_ceros(nodos, aristas, k)
        tuttes_k[clave] = _flujos_sin_ceros_desde_tutte(
            tuttes, nodos, aristas, k)
        polinomios_k[clave] = _evaluar_univariado(polinomio, k)
    identidad_bruta = all(brutos[clave] == polinomios_k[clave]
                          for clave in brutos)
    identidad_tutte = all(brutos[clave] == tuttes_k[clave]
                          for clave in brutos)
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": _componentes(nodos, aristas),
        "flujos": _serializar_univariado(polinomio),
        "evaluaciones": brutos,
        "evaluaciones_polinomio": polinomios_k,
        "evaluaciones_tutte": tuttes_k,
        "identidad_bruta": identidad_bruta,
        "identidad_tutte": identidad_tutte,
    }


def _dualidad_flujos_k4():
    grafo = GRAFOS["K4"]
    nodos = grafo["nodos"]
    aristas = grafo["aristas"]
    cromatico = _cromatico(nodos, aristas)
    flujos = _flujos_polinomio(nodos, aristas)
    producto = _desplazar_univariado(flujos, 1)
    evaluaciones = {}
    for k in VALORES_FLUJOS_SIN_CEROS:
        evaluaciones[str(k)] = {
            "P_K4": _evaluar_univariado(cromatico, k),
            "k_F_K4": k * _evaluar_univariado(flujos, k),
        }
    return {
        "P_K4": _serializar_univariado(cromatico),
        "k_F_K4": _serializar_univariado(producto),
        "evaluaciones": evaluaciones,
        "identidad": cromatico == producto,
    }


def auditar_tutte_flujos_sin_ceros():
    """Ejecuta H_ZK_47: flujos sin ceros sobre ``Z_k`` desde Tutte."""
    grafos = {nombre: _informe_flujos_sin_ceros(nombre)
              for nombre in GRAFOS_FLUJOS_SIN_CEROS}
    resultado = {
        "metodo": "tutte_flujos_sin_ceros",
        "variable": "k",
        "valores": list(VALORES_FLUJOS_SIN_CEROS),
        "grafos": grafos,
        "dualidad_k4": _dualidad_flujos_k4(),
        "verificado": True,
    }
    _comprobar_invariantes_flujos_sin_ceros(resultado)
    return resultado


def _comprobar_invariantes_flujos_sin_ceros(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_FLUJOS_SIN_CEROS):
        raise AssertionError("faltan o sobran grafos de flujos sin ceros")
    for nombre, esperado in FLUJOS_SIN_CEROS_CANONICOS.items():
        if grafos[nombre]["flujos"] != _serializar_univariado(esperado):
            raise AssertionError(
                "el polinomio de flujos de %s no coincide con la forma "
                "cerrada" % nombre)
    for nombre, informe in grafos.items():
        if not informe["identidad_bruta"]:
            raise AssertionError(
                "los flujos de %s no coinciden con el polinomio" % nombre)
        if not informe["identidad_tutte"]:
            raise AssertionError(
                "los flujos de %s no coinciden con Tutte" % nombre)
    k4 = grafos["K4"]["evaluaciones"]
    if [k4[str(k)] for k in VALORES_FLUJOS_SIN_CEROS] != [0, 0, 6, 24]:
        raise AssertionError("F_K4 no vale (k-1)(k-2)(k-3)")
    for nombre in ("C3", "C4"):
        valores = grafos[nombre]["evaluaciones"]
        if [valores[str(k)] for k in VALORES_FLUJOS_SIN_CEROS] != \
                [1, 2, 3, 4]:
            raise AssertionError("F_%s no vale k-1" % nombre)
    valores_w = grafos["W"]["evaluaciones"]
    if [valores_w[str(k)] for k in VALORES_FLUJOS_SIN_CEROS] != \
            [0, 2, 6, 12]:
        raise AssertionError("F_W no vale (k-1)(k-2)")
    for nombre in ("K13", "Pata"):
        valores = grafos[nombre]["evaluaciones"]
        if any(valores[str(k)] for k in VALORES_FLUJOS_SIN_CEROS):
            raise AssertionError("F_%s deberia anularse" % nombre)
    dualidad = resultado["dualidad_k4"]
    if not dualidad["identidad"]:
        raise AssertionError("P_K4 no vale k por F_K4")
    if dualidad["P_K4"] != [[1, -6], [2, 11], [3, -6], [4, 1]]:
        raise AssertionError("P_K4 no es k(k-1)(k-2)(k-3)")


def flujos_sin_ceros_polinomio(nombre):
    """Polinomio de flujos sin ceros serializado de un grafo canonico."""
    grafo = GRAFOS[nombre]
    return _serializar_univariado(
        _flujos_polinomio(grafo["nodos"], grafo["aristas"]))


# ---------------------------------------------------------------------------
# H_ZK_59: polinomio de flujos nulos en ningun lugar ``F_G(lambda)``.
#
# El polinomio de flujos es
#
#     F_G(lambda) = (-1)^{|E|-|V|+c} T_G(0, 1-lambda),
#
# de coeficientes enteros. ``F_G(k)`` cuenta los flujos sin ceros sobre
# ``Z_k`` (``B f = 0`` con ``f_e != 0``). Se contrasta la evaluacion del
# polinomio con la enumeracion bruta de ``(Z_k \ {0})^|E|`` para
# ``k = 2, 3, 4, 5`` y se certifica la dualidad plana
#
#     F_G(lambda) = P_{G*}(lambda) / lambda
#
# coeficiente a coeficiente sobre los seis grafos (la pata usa el dual
# explicito de H_ZK_56). Finalmente, para grafos conexos sin puentes con
# ``|E| >= 2`` la derivada en ``lambda = 1`` recupera el invariante beta:
#
#     beta(G) = (-1)^{|E|-|V|} F'_G(1),
#
# con ``K4 -> 2``, ``C3 -> 1``, ``C4 -> 1`` y ``W -> 1``.
# ---------------------------------------------------------------------------

VALORES_FLUJO_NOWHERE_ZERO = (2, 3, 4, 5)

GRAFOS_FLUJO_NOWHERE_ZERO = ("K4", "C3", "C4", "K13", "W", "Pata")

FLUJO_NOWHERE_ZERO_CANONICOS = {
    "K4": {0: -6, 1: 11, 2: -6, 3: 1},
    "C3": {0: -1, 1: 1},
    "C4": {0: -1, 1: 1},
    "K13": {},
    "W": {0: 2, 1: -3, 2: 1},
    "Pata": {},
}


def _flujo_nowhere_zero_polinomio(nodos, aristas):
    """``F_G(lambda) = (-1)^{|E|-|V|+c} T_G(0, 1-lambda)`` exacto."""
    return _flujos_polinomio(nodos, aristas)


def _flujos_kirchhoff_brutos(nodos, aristas, k):
    """Enumera ``(Z_k \\ {0})^|E|`` y cuenta los flujos de Kirchhoff."""
    return _contar_flujos(nodos, aristas, k)


def _derivada_univariado_en_uno(polinomio):
    """``F'(1) = sum_e e * [lambda^e] F`` exacto sobre ``int``."""
    return sum(exponente * coeficiente
               for exponente, coeficiente in polinomio.items())


def _signo_aristas_vertices(nodos, aristas):
    """``(-1)^{|E|-|V|}`` para la identidad de la derivada."""
    return -1 if (len(aristas) - nodos) % 2 else 1


def _dual_flujo(nombre):
    """Dual plano: por rotacion o el dual explicito de la pata."""
    grafo = GRAFOS[nombre]
    if nombre in PARES_DUALES:
        dual = _dual(grafo["nodos"], grafo["aristas"],
                     grafo["rotacion"])
        return dual["nodos"], list(dual["aristas"]), "rotacion"
    return (DUAL_PATA["nodos"], list(DUAL_PATA["aristas"]), "explicito")


def _cromatico_reducido_dual(nodos, aristas):
    """``P_{G*}(lambda) / lambda`` como ``{exponente: coeficiente}``."""
    return {exponente - 1: coeficiente
            for exponente, coeficiente in _cromatico(nodos, aristas).items()
            if exponente >= 1 and coeficiente}


def _informe_flujo_nowhere_zero(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = list(grafo["aristas"])
    polinomio = _flujo_nowhere_zero_polinomio(nodos, aristas)
    brutos = {}
    polinomios_k = {}
    for k in VALORES_FLUJO_NOWHERE_ZERO:
        clave = str(k)
        brutos[clave] = _flujos_kirchhoff_brutos(nodos, aristas, k)
        polinomios_k[clave] = _evaluar_univariado(polinomio, k)
    identidad_bruta = all(brutos[clave] == polinomios_k[clave]
                          for clave in brutos)
    dual_nodos, dual_aristas, dual_origen = _dual_flujo(nombre)
    dual_cromatico = _cromatico(dual_nodos, dual_aristas)
    dual_reducido = _cromatico_reducido_dual(dual_nodos, dual_aristas)
    dualidad_valida = polinomio == dual_reducido
    derivada = _derivada_univariado_en_uno(polinomio)
    signo = _signo_aristas_vertices(nodos, aristas)
    beta = signo * derivada
    puentes = _puentes(nodos, aristas)
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": _componentes(nodos, aristas),
        "puentes": [{"indice": indice, "arista": list(aristas[indice])}
                    for indice in puentes],
        "flujos": _serializar_univariado(polinomio),
        "evaluaciones": brutos,
        "evaluaciones_polinomio": polinomios_k,
        "identidad_bruta": identidad_bruta,
        "dual_origen": dual_origen,
        "dual_nodos": dual_nodos,
        "dual_aristas": [list(arista) for arista in dual_aristas],
        "dual_cromatico": _serializar_univariado(dual_cromatico),
        "dual_cromatico_reducido":
            _serializar_univariado(dual_reducido),
        "dualidad_valida": dualidad_valida,
        "derivada_en_uno": derivada,
        "signo_derivada": signo,
        "beta_derivada": beta,
        "beta_coincide": beta == BETA_CRAPO_CANONICOS[nombre],
        "sin_puentes": not puentes,
    }


def auditar_tutte_flujo_nowhere_zero():
    """Ejecuta H_ZK_59: ``F_G``, dualidad cromatica y derivada de beta."""
    grafos = {nombre: _informe_flujo_nowhere_zero(nombre)
              for nombre in GRAFOS_FLUJO_NOWHERE_ZERO}
    resultado = {
        "metodo": "tutte_flujo_nowhere_zero",
        "variable": "lambda",
        "valores": list(VALORES_FLUJO_NOWHERE_ZERO),
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_invariantes_flujo_nowhere_zero(resultado)
    return resultado


def _comprobar_invariantes_flujo_nowhere_zero(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_FLUJO_NOWHERE_ZERO):
        raise AssertionError("faltan o sobran grafos de flujo sin ceros")
    if list(resultado["valores"]) != list(VALORES_FLUJO_NOWHERE_ZERO):
        raise AssertionError("los valores de lambda no son canonicos")
    for nombre, esperado in FLUJO_NOWHERE_ZERO_CANONICOS.items():
        if grafos[nombre]["flujos"] != _serializar_univariado(esperado):
            raise AssertionError(
                "el polinomio de flujos de %s no coincide con la forma "
                "cerrada" % nombre)
    for nombre, informe in grafos.items():
        if not informe["identidad_bruta"]:
            raise AssertionError(
                "los flujos de %s no coinciden con el polinomio" % nombre)
        if not informe["dualidad_valida"]:
            raise AssertionError(
                "F_%s no coincide con P_{G*}/lambda" % nombre)
        if informe["beta_derivada"] != BETA_CRAPO_CANONICOS[nombre]:
            raise AssertionError(
                "la derivada de F_%s no recupera beta" % nombre)
        if not informe["beta_coincide"]:
            raise AssertionError(
                "beta de %s no coincide con el canonico" % nombre)
        if informe["dual_nodos"] != DUAL_NODOS_CANONICOS[nombre]:
            raise AssertionError(
                "el dual de %s no tiene el numero de caras canonico"
                % nombre)
        if len(informe["dual_aristas"]) != len(informe["aristas"]):
            raise AssertionError(
                "el dual de %s no conserva el numero de aristas" % nombre)
        if (informe["beta_derivada"] == 0) != bool(informe["puentes"]):
            raise AssertionError(
                "beta de %s no se anula exactamente con sus puentes"
                % nombre)
    k4 = grafos["K4"]["evaluaciones"]
    if [k4[str(k)] for k in VALORES_FLUJO_NOWHERE_ZERO] != [0, 0, 6, 24]:
        raise AssertionError("F_K4 no vale (lambda-1)(lambda-2)(lambda-3)")
    for nombre in ("C3", "C4"):
        valores = grafos[nombre]["evaluaciones"]
        if [valores[str(k)] for k in VALORES_FLUJO_NOWHERE_ZERO] != \
                [1, 2, 3, 4]:
            raise AssertionError("F_%s no vale lambda-1" % nombre)
    valores_w = grafos["W"]["evaluaciones"]
    if [valores_w[str(k)] for k in VALORES_FLUJO_NOWHERE_ZERO] != \
            [0, 2, 6, 12]:
        raise AssertionError("F_W no vale (lambda-1)(lambda-2)")
    for nombre in ("K13", "Pata"):
        valores = grafos[nombre]["evaluaciones"]
        if any(valores[str(k)] for k in VALORES_FLUJO_NOWHERE_ZERO):
            raise AssertionError("F_%s deberia anularse" % nombre)
    if grafos["K4"]["beta_derivada"] != 2:
        raise AssertionError("la derivada de F_K4 no vale 2")
    for nombre in ("C3", "C4", "W"):
        if grafos[nombre]["beta_derivada"] != 1:
            raise AssertionError(
                "la derivada de F_%s no vale 1" % nombre)
    if grafos["K13"]["beta_derivada"] != 0:
        raise AssertionError("la derivada de F_K13 no vale 0")
    if grafos["Pata"]["beta_derivada"] != 0:
        raise AssertionError("la derivada de F_Pata no vale 0")
    if grafos["Pata"]["dual_origen"] != "explicito":
        raise AssertionError("el dual de la pata debe ser explicito")
    if grafos["K4"]["dual_origen"] != "rotacion":
        raise AssertionError("el dual de K4 debe venir de la rotacion")


def flujo_nowhere_zero_polinomio(nombre):
    """Polinomio de flujos nulos en ningun lugar de un grafo canonico."""
    grafo = GRAFOS[nombre]
    return _serializar_univariado(
        _flujo_nowhere_zero_polinomio(grafo["nodos"], grafo["aristas"]))


# ---------------------------------------------------------------------------
# H_ZK_50: particion de Potts / Fortuin-Kasteleyn sobre Z.
#
#     Z_G(q, v) = sum_{A subconjunto E} q^{c(A)} v^{|A|}
#               = q^{c(G)} v^{|V|-c(G)} T_G(1 + q/v, 1 + v).
#
# La auditoria enumera los ``2^{|E|}`` subconjuntos y contrasta el
# polinomio bivariado con la sustitucion exacta en el polinomio de Tutte.
# Se certifican ``Z_G(1,1) = 2^{|E|}``, la especializacion cromatica
# ``Z_G(k,-1) = P_G(k)`` para ``k = 2, 3, 4`` y la funcion de particion de
# Ising ``Z_G(2,1)`` y ``Z_G(2,2)``. El coeficiente ``[q^1] Z_G`` enumera
# los subgrafos conexos abarcadores por numero de aristas; en ``K4`` son
# ``16 v^3 + 15 v^4 + 6 v^5 + v^6`` (38 subgrafos), de donde
# ``R_K4(1/2) = 38/64 = 19/32``.
# ---------------------------------------------------------------------------

VALORES_POTTS_FK = ((1, 1), (2, 1), (2, 2), (2, -1), (3, -1), (4, -1))

GRAFOS_POTTS_FK = ("K4", "C3", "C4", "K13", "W", "Pata")

POTTS_FK_CANONICOS = {
    "K4": {(4, 0): 1, (3, 1): 6, (2, 2): 15, (2, 3): 4,
           (1, 3): 16, (1, 4): 15, (1, 5): 6, (1, 6): 1},
    "C3": {(3, 0): 1, (2, 1): 3, (1, 2): 3, (1, 3): 1},
    "C4": {(4, 0): 1, (3, 1): 4, (2, 2): 6, (1, 3): 4, (1, 4): 1},
    "K13": {(4, 0): 1, (3, 1): 3, (2, 2): 3, (1, 3): 1},
    "W": {(4, 0): 1, (3, 1): 5, (2, 2): 10, (2, 3): 2,
          (1, 3): 8, (1, 4): 5, (1, 5): 1},
    "Pata": {(6, 0): 1, (5, 1): 7, (4, 2): 21, (4, 3): 2,
             (3, 3): 33, (3, 4): 8, (2, 4): 27, (2, 5): 12,
             (2, 6): 1, (1, 5): 9, (1, 6): 6, (1, 7): 1},
}

POTTS_FK_EVALUACIONES = {
    "K4": {"1,1": 64, "2,1": 216, "2,2": 1728,
           "2,-1": 0, "3,-1": 0, "4,-1": 24},
    "C3": {"1,1": 8, "2,1": 28, "2,2": 72,
           "2,-1": 0, "3,-1": 6, "4,-1": 24},
    "C4": {"1,1": 16, "2,1": 82, "2,2": 272,
           "2,-1": 2, "3,-1": 18, "4,-1": 84},
    "K13": {"1,1": 8, "2,1": 54, "2,2": 128,
            "2,-1": 2, "3,-1": 24, "4,-1": 108},
    "W": {"1,1": 32, "2,1": 132, "2,2": 672,
          "2,-1": 0, "3,-1": 6, "4,-1": 48},
    "Pata": {"1,1": 128, "2,1": 1176, "2,2": 10368,
             "2,-1": 0, "3,-1": 24, "4,-1": 432},
}


def _potts_fk_bruto(nodos, aristas):
    """``{(c(A), |A|): numero de subconjuntos}`` por fuerza bruta."""
    resultado = {}
    for subconjunto in _subconjuntos(aristas):
        clave = (_componentes(nodos, subconjunto), len(subconjunto))
        resultado[clave] = resultado.get(clave, 0) + 1
    return {clave: valor for clave, valor in resultado.items() if valor}


def _potts_fk_desde_tutte(polinomio, nodos, aristas):
    """Sustitucion exacta ``q^c v^{|V|-c} T_G(1+q/v, 1+v)``.

    Expande ``(1+q/v)^i (1+v)^j`` con coeficientes binomiales enteros; no
    divide por ``v`` en ningun punto. Devuelve ``{(i, j): coeficiente}``.
    """
    componentes = _componentes(nodos, aristas)
    desplazamiento = nodos - componentes
    resultado = {}
    for (i, j), coeficiente in polinomio.items():
        for a in range(i + 1):
            for b in range(j + 1):
                exponente_q = componentes + a
                exponente_v = desplazamiento - a + b
                termino = (coeficiente * _binomial(i, a)
                           * _binomial(j, b))
                clave = (exponente_q, exponente_v)
                resultado[clave] = resultado.get(clave, 0) + termino
    return {clave: valor for clave, valor in resultado.items() if valor}


def _potts_fk_coeficiente_conexo(nodos, aristas):
    """``[q^1] Z_G``: subgrafos conexos abarcadores por numero de aristas."""
    polinomio = _potts_fk_bruto(nodos, aristas)
    return {j: coeficiente for (i, j), coeficiente in polinomio.items()
            if i == 1}


def _informe_potts_fk(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = grafo["aristas"]
    tuttes = _tutte(nodos, aristas)
    bruto = _potts_fk_bruto(nodos, aristas)
    desde_tutte = _potts_fk_desde_tutte(tuttes, nodos, aristas)
    evaluaciones = {}
    evaluaciones_tutte = {}
    for q, v in VALORES_POTTS_FK:
        clave = "%d,%d" % (q, v)
        evaluaciones[clave] = int(_evaluar(bruto, q, v))
        evaluaciones_tutte[clave] = int(_evaluar(desde_tutte, q, v))
    cromatico = _cromatico(nodos, aristas)
    cromaticas = {str(k): _evaluar_univariado(cromatico, k)
                  for k in (2, 3, 4)}
    conexos = _potts_fk_coeficiente_conexo(nodos, aristas)
    total_conexos = sum(conexos.values())
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": _componentes(nodos, aristas),
        "potts": _serializar(bruto),
        "evaluaciones": evaluaciones,
        "evaluaciones_tutte": evaluaciones_tutte,
        "identidad_bruta": bruto == desde_tutte,
        "identidad_tutte": evaluaciones == evaluaciones_tutte,
        "ising": {"2,1": evaluaciones["2,1"],
                  "2,2": evaluaciones["2,2"]},
        "cromatico": _serializar_univariado(cromatico),
        "evaluaciones_cromaticas": cromaticas,
        "identidad_cromatica": all(
            evaluaciones["%d,-1" % k] == cromaticas[str(k)]
            for k in (2, 3, 4)),
        "conexos_por_aristas": _serializar_univariado(conexos),
        "total_conexos": total_conexos,
        "fiabilidad_medio": _serializar_fraccion(
            Fraction(total_conexos, 1 << len(aristas))),
    }


def auditar_tutte_potts_fk():
    """Ejecuta H_ZK_50: particion de Potts / Fortuin-Kasteleyn."""
    grafos = {nombre: _informe_potts_fk(nombre)
              for nombre in GRAFOS_POTTS_FK}
    resultado = {
        "metodo": "tutte_potts_fk",
        "valores": [[q, v] for q, v in VALORES_POTTS_FK],
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_invariantes_potts_fk(resultado)
    return resultado


def _comprobar_invariantes_potts_fk(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_POTTS_FK):
        raise AssertionError("faltan o sobran grafos de Potts/FK")
    for nombre, esperado in POTTS_FK_CANONICOS.items():
        if grafos[nombre]["potts"] != _serializar(esperado):
            raise AssertionError(
                "el polinomio de Potts de %s no coincide con la forma "
                "cerrada" % nombre)
    for nombre, informe in grafos.items():
        if not informe["identidad_bruta"]:
            raise AssertionError(
                "el polinomio de Potts de %s no coincide con Tutte" % nombre)
        if not informe["identidad_tutte"]:
            raise AssertionError(
                "las evaluaciones de Potts de %s no coinciden con Tutte"
                % nombre)
        if not informe["identidad_cromatica"]:
            raise AssertionError(
                "Z_%s(k,-1) no coincide con P_%s(k)" % (nombre, nombre))
        if informe["evaluaciones"] != POTTS_FK_EVALUACIONES[nombre]:
            raise AssertionError(
                "las evaluaciones de Potts de %s no coinciden" % nombre)
        aristas = GRAFOS[nombre]["aristas"]
        if informe["evaluaciones"]["1,1"] != 1 << len(aristas):
            raise AssertionError(
                "Z_%s(1,1) no vale 2^{|E|}" % nombre)
    k4 = grafos["K4"]
    if k4["conexos_por_aristas"] != [[3, 16], [4, 15], [5, 6], [6, 1]]:
        raise AssertionError(
            "los conexos de K4 no son 16v^3+15v^4+6v^5+v^6")
    if k4["total_conexos"] != 38:
        raise AssertionError("K4 no tiene 38 subgrafos conexos")
    if k4["fiabilidad_medio"] != [19, 32]:
        raise AssertionError("R_K4(1/2) no vale 19/32")
    if k4["ising"] != {"2,1": 216, "2,2": 1728}:
        raise AssertionError("el Ising de K4 no coincide")
    if grafos["C3"]["ising"] != {"2,1": 28, "2,2": 72}:
        raise AssertionError("el Ising de C3 no coincide")
    if grafos["K13"]["ising"] != {"2,1": 54, "2,2": 128}:
        raise AssertionError("el Ising de K13 no coincide")


def potts_fk_polinomio(nombre):
    """Polinomio de Potts serializado de un grafo canonico."""
    grafo = GRAFOS[nombre]
    return _serializar(_potts_fk_bruto(grafo["nodos"], grafo["aristas"]))


# ---------------------------------------------------------------------------
# Resultado H_ZK_39.
# ---------------------------------------------------------------------------

def _informe_grafo(nombre, nodos, aristas, p, con_orientaciones=True):
    polinomio = _tutte(nodos, aristas)
    if polinomio != _tutte(nodos, aristas):
        raise AssertionError("el polinomio de Tutte no es determinista")
    flujos = _contar_flujos(nodos, aristas, p)
    flujos_tutte = _flujos_de_tutte(polinomio, nodos, aristas, p)
    informe = {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": _componentes(nodos, aristas),
        "puentes": _puentes(nodos, aristas),
        "polinomio": _serializar(polinomio),
        "T_1_1": int(_evaluar(polinomio, 1, 1)),
        "T_2_1": int(_evaluar(polinomio, 2, 1)),
        "T_1_2": int(_evaluar(polinomio, 1, 2)),
        "T_2_0": int(_evaluar(polinomio, 2, 0)),
        "T_0_2": int(_evaluar(polinomio, 0, 2)),
        "flujos_F_p": flujos,
        "tutte_flujos_F_p": flujos_tutte,
        "identidad_flujos": flujos == flujos_tutte,
    }
    if con_orientaciones:
        informe["arboles"] = _contar_arboles(nodos, aristas)
        informe["bosques"] = _contar_bosques(nodos, aristas)
        informe["conexos"] = _contar_conexos(nodos, aristas)
        informe["orientaciones_aciclicas"] = _contar_orientaciones_aciclicas(
            nodos, aristas)
        informe["orientaciones_totalmente_ciclicas"] = (
            _contar_totalmente_ciclicas(nodos, aristas))
        informe["identidad_arboles"] = informe["arboles"] == informe["T_1_1"]
        informe["identidad_bosques"] = informe["bosques"] == informe["T_2_1"]
        informe["identidad_conexos"] = informe["conexos"] == informe["T_1_2"]
        informe["identidad_aciclicas"] = (
            informe["orientaciones_aciclicas"] == informe["T_2_0"])
        informe["identidad_totalmente_ciclicas"] = (
            informe["orientaciones_totalmente_ciclicas"]
            == informe["T_0_2"])
    return informe


def _informe_dual(nombre, p):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = grafo["aristas"]
    rotacion = grafo["rotacion"]
    if rotacion is None:
        raise ValueError("%s no tiene sistema de rotacion" % nombre)
    dual = _dual(nodos, aristas, rotacion)
    polinomio = _tutte(nodos, aristas)
    polinomio_dual = _tutte(dual["nodos"], dual["aristas"])
    return {
        "G": nombre,
        "dual_nodos": dual["nodos"],
        "dual_aristas": [list(arista) for arista in dual["aristas"]],
        "dual_grados": sorted(_grados(dual["nodos"], dual["aristas"])),
        "polinomio_dual": _serializar(polinomio_dual),
        "intercambio": _serializar(_intercambiar(polinomio)),
        "identidad": polinomio_dual == _intercambiar(polinomio),
        "dual_simple": (len(set((min(u, v), max(u, v))
                               for u, v in dual["aristas"]))
                        == len(dual["aristas"])
                        and all(u != v for u, v in dual["aristas"])),
    }


def auditar_tutte_flujos():
    """Ejecuta H_ZK_39: Tutte, dualidad de Whitney y flujos en F_p."""
    p = PRIMO_FLUJOS
    _MEMO_TUTTE.clear()

    grafos = {}
    for nombre in ("K4", "C3", "B3", "K13", "L3", "C4", "W", "Pata"):
        grafo = GRAFOS[nombre]
        grafos[nombre] = _informe_grafo(
            nombre, grafo["nodos"], grafo["aristas"], p,
            con_orientaciones=nombre not in ("L3",))

    dualidad = {nombre: _informe_dual(nombre, p)
                for nombre in PARES_DUALES}

    resultado = {
        "metodo": "tutte_polinomio_dualidad_flujos",
        "p": p,
        "grafos": grafos,
        "dualidad": dualidad,
        "verificado": True,
    }
    _comprobar_invariantes(resultado)
    return resultado


def _comprobar_invariantes(resultado):
    if resultado["p"] != PRIMO_FLUJOS:
        raise AssertionError("el primo de flujos no es 5")
    grafos = resultado["grafos"]
    k4 = grafos["K4"]
    if k4["polinomio"] != _serializar(T_K4):
        raise AssertionError("el polinomio de K4 no coincide")
    if k4["T_1_1"] != 16 or k4["arboles"] != 16:
        raise AssertionError("K4 no tiene 16 arboles")
    if k4["T_2_1"] != 38 or k4["bosques"] != 38:
        raise AssertionError("K4 no tiene 38 bosques")
    if k4["T_1_2"] != 38 or k4["conexos"] != 38:
        raise AssertionError("K4 no tiene 38 subgrafos conexos")
    if k4["T_2_0"] != 24 or k4["orientaciones_aciclicas"] != 24:
        raise AssertionError("K4 no tiene 24 orientaciones aciclicas")
    if k4["T_0_2"] != 24 or k4["orientaciones_totalmente_ciclicas"] != 24:
        raise AssertionError("K4 no tiene 24 orientaciones totalmente ciclicas")
    if k4["flujos_F_p"] != 24 or k4["tutte_flujos_F_p"] != 24:
        raise AssertionError("K4 no tiene 24 flujos nulos en ningun lugar")

    c3 = grafos["C3"]
    if c3["polinomio"] != [[0, 1, 1], [1, 0, 1], [2, 0, 1]]:
        raise AssertionError("el polinomio de C3 no es x^2 + x + y")
    if c3["flujos_F_p"] != 4:
        raise AssertionError("C3 no tiene 4 flujos en F5")

    b3 = grafos["B3"]
    if b3["polinomio"] != [[0, 1, 1], [0, 2, 1], [1, 0, 1]]:
        raise AssertionError("el polinomio de B3 no es y^2 + y + x")

    k13 = grafos["K13"]
    if k13["polinomio"] != [[3, 0, 1]]:
        raise AssertionError("el polinomio de K13 no es x^3")
    l3 = grafos["L3"]
    if l3["polinomio"] != [[0, 3, 1]]:
        raise AssertionError("el polinomio de L3 no es y^3")

    pata = grafos["Pata"]
    if not pata["puentes"]:
        raise AssertionError("la pata no declara su puente")
    if pata["flujos_F_p"] != 0 or pata["tutte_flujos_F_p"] != 0:
        raise AssertionError("la pata no anula el polinomio de flujos")

    for nombre, informe in grafos.items():
        if not informe["identidad_flujos"]:
            raise AssertionError(
                "el conteo de flujos de %s no coincide con Tutte" % nombre)
        if "identidad_arboles" in informe:
            for clave in ("identidad_arboles", "identidad_bosques",
                          "identidad_conexos", "identidad_aciclicas",
                          "identidad_totalmente_ciclicas"):
                if not informe[clave]:
                    raise AssertionError(
                        "%s no cumple %s" % (nombre, clave))

    dualidad = resultado["dualidad"]
    for nombre, informe in dualidad.items():
        if not informe["identidad"]:
            raise AssertionError(
                "la dualidad de Whitney falla para %s" % nombre)
    if dualidad["K4"]["dual_nodos"] != 4:
        raise AssertionError("K4* no tiene 4 caras")
    if dualidad["K4"]["dual_aristas"].__len__() != 6:
        raise AssertionError("K4* no tiene 6 aristas")
    if dualidad["K4"]["dual_grados"] != [3, 3, 3, 3]:
        raise AssertionError("K4* no es cubico")
    if dualidad["C3"]["dual_nodos"] != 2:
        raise AssertionError("C3* no tiene 2 caras")
    if dualidad["C3"]["dual_grados"] != [3, 3]:
        raise AssertionError("C3* no es una banana de tres aristas")
    if dualidad["K13"]["dual_nodos"] != 1:
        raise AssertionError("K13* no tiene una sola cara")
    if dualidad["K13"]["dual_grados"] != [6]:
        raise AssertionError("K13* no es un vertice con tres lazos")
    if dualidad["C4"]["dual_nodos"] != 2:
        raise AssertionError("C4* no tiene 2 caras")
    if dualidad["W"]["dual_nodos"] != 3:
        raise AssertionError("W* no tiene 3 caras")


# ---------------------------------------------------------------------------
# H_ZK_53: invariante beta de Crapo y orientaciones bipolares.
#
# El invariante beta de Crapo es el coeficiente comun
#
#     beta(G) = [x^1 y^0] T_G(x, y) = [x^0 y^1] T_G(x, y),
#
# y se anula exactamente cuando ``G`` tiene un puente (o es disconexo). El
# teorema de Greene-Zaslavsky identifica ``T_G(1, 0)`` con el numero de
# orientaciones aciclicas con fuente unica: para cada vertice fijo el conteo
# es el mismo ``T_G(1, 0)``. La auditoria enumera las ``2^{|E|}``
# orientaciones y contrasta:
#
# * ``beta(G) = T_G(1, 0)`` por vertice fuente y por vertice sumidero;
# * el numero de orientaciones bipolares (fuente unica ``s`` y sumidero
#   unico ``t``) para cada par ordenado ``(s, t)``;
# * ``beta(G) = 0`` si y solo si el grafo tiene un puente.
#
# En ``K4``, ``C3`` y ``C4`` toda pareja ordenada admite ``beta``
# orientaciones bipolares; en el puente de Wheatstone la pareja no adyacente
# ``(0, 3)`` admite 2, y en la pata solo las parejas que cruzan el puente
# admiten una. En la estrella ``K_{1,3}`` no hay ninguna.
# ---------------------------------------------------------------------------

GRAFOS_BETA_BIPOLAR = ("K4", "C3", "C4", "K13", "W", "Pata")

BETA_CRAPO_CANONICOS = {
    "K4": 2, "C3": 1, "C4": 1, "K13": 0, "W": 1, "Pata": 0,
}

TUTTE_UNO_CERO_CANONICOS = {
    "K4": 6, "C3": 2, "C4": 3, "K13": 1, "W": 4, "Pata": 4,
}

TUTTE_DOS_CERO_CANONICOS = {
    "K4": 24, "C3": 6, "C4": 14, "K13": 8, "W": 18, "Pata": 72,
}


def _pares_ordenados(nodos):
    return [(s, t) for s in range(nodos) for t in range(nodos) if s != t]


BIPOLARES_CANONICOS = {
    "K4": {par: 2 for par in _pares_ordenados(4)},
    "C3": {par: 1 for par in _pares_ordenados(3)},
    "C4": {par: 1 for par in _pares_ordenados(4)},
    "K13": {},
    "W": {par: (2 if set(par) == {0, 3} else 1)
          for par in _pares_ordenados(4)},
    "Pata": {(s, t): 1 for s, t in ((0, 4), (0, 5), (1, 4), (1, 5),
                                    (4, 0), (5, 0), (4, 1), (5, 1))},
}


def _orientaciones_unicas(nodos, aristas):
    """Enumera las orientaciones aciclicas con fuente o sumidero unico."""
    fuentes = {vertice: 0 for vertice in range(nodos)}
    sumideros = {vertice: 0 for vertice in range(nodos)}
    bipolares = {}
    for dirigidas in _orientaciones(nodos, aristas):
        if not _dir_aciclico(nodos, dirigidas):
            continue
        entrada = [0] * nodos
        salida = [0] * nodos
        for u, v in dirigidas:
            salida[u] += 1
            entrada[v] += 1
        fuentes_v = [v for v in range(nodos) if entrada[v] == 0]
        sumideros_v = [v for v in range(nodos) if salida[v] == 0]
        if len(fuentes_v) == 1:
            fuentes[fuentes_v[0]] += 1
        if len(sumideros_v) == 1:
            sumideros[sumideros_v[0]] += 1
        if len(fuentes_v) == 1 and len(sumideros_v) == 1:
            clave = (fuentes_v[0], sumideros_v[0])
            bipolares[clave] = bipolares.get(clave, 0) + 1
    return fuentes, sumideros, bipolares


def _beta_crapo(polinomio):
    """Coeficiente ``[x^1 y^0] T`` (igual a ``[x^0 y^1] T``)."""
    return polinomio.get((1, 0), 0)


def _informe_beta_bipolar(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = grafo["aristas"]
    tuttes = _tutte(nodos, aristas)
    beta = _beta_crapo(tuttes)
    beta_dual = tuttes.get((0, 1), 0)
    tutte_uno_cero = int(_evaluar(tuttes, 1, 0))
    tutte_dos_cero = int(_evaluar(tuttes, 2, 0))
    fuentes, sumideros, bipolares = _orientaciones_unicas(nodos, aristas)
    puentes = _puentes(nodos, aristas)
    por_fuente = {vertice: 0 for vertice in range(nodos)}
    for (fuente, _), cantidad in bipolares.items():
        por_fuente[fuente] += cantidad
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": _componentes(nodos, aristas),
        "puentes": [{"indice": indice, "arista": list(aristas[indice])}
                    for indice in puentes],
        "tutte": _serializar(tuttes),
        "beta": beta,
        "beta_dual": beta_dual,
        "beta_iguales": beta == beta_dual,
        "tutte_1_0": tutte_uno_cero,
        "fuentes_unicas": {str(v): fuentes[v] for v in range(nodos)},
        "sumideros_unicos": {str(v): sumideros[v] for v in range(nodos)},
        "fuentes_iguales_tutte": all(
            fuentes[v] == tutte_uno_cero for v in range(nodos)),
        "sumideros_iguales_tutte": all(
            sumideros[v] == tutte_uno_cero for v in range(nodos)),
        "bipolares": [[s, t, bipolares[(s, t)]]
                     for s, t in sorted(bipolares)],
        "bipolares_por_fuente": {str(v): por_fuente[v]
                                 for v in range(nodos)},
        "total_bipolares": sum(bipolares.values()),
        "tutte_2_0": tutte_dos_cero,
        "bipolares_iguales_tutte_2_0":
            sum(bipolares.values()) == tutte_dos_cero,
        "beta_nulo_con_puente": (beta == 0) == bool(puentes),
    }


def auditar_tutte_beta_bipolar():
    """Ejecuta H_ZK_53: beta de Crapo y orientaciones bipolares."""
    grafos = {nombre: _informe_beta_bipolar(nombre)
              for nombre in GRAFOS_BETA_BIPOLAR}
    resultado = {
        "metodo": "tutte_beta_bipolar",
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_invariantes_beta_bipolar(resultado)
    return resultado


def _comprobar_invariantes_beta_bipolar(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_BETA_BIPOLAR):
        raise AssertionError("faltan o sobran grafos bipolares")
    for nombre, informe in grafos.items():
        if informe["beta"] != BETA_CRAPO_CANONICOS[nombre]:
            raise AssertionError(
                "beta de %s no coincide con el canonico" % nombre)
        if not informe["beta_iguales"]:
            raise AssertionError(
                "beta de %s no coincide en x e y" % nombre)
        if informe["tutte_1_0"] != TUTTE_UNO_CERO_CANONICOS[nombre]:
            raise AssertionError(
                "T_%s(1,0) no coincide con el canonico" % nombre)
        if informe["tutte_2_0"] != TUTTE_DOS_CERO_CANONICOS[nombre]:
            raise AssertionError(
                "T_%s(2,0) no coincide con el canonico" % nombre)
        if not informe["fuentes_iguales_tutte"]:
            raise AssertionError(
                "las fuentes unicas de %s no valen T(1,0)" % nombre)
        if not informe["sumideros_iguales_tutte"]:
            raise AssertionError(
                "los sumideros unicos de %s no valen T(1,0)" % nombre)
        esperados = BIPOLARES_CANONICOS[nombre]
        obtenidos = {(s, t): c for s, t, c in informe["bipolares"]}
        if obtenidos != esperados:
            raise AssertionError(
                "las orientaciones bipolares de %s no coinciden" % nombre)
        if informe["total_bipolares"] != sum(esperados.values()):
            raise AssertionError(
                "el total bipolar de %s no coincide" % nombre)
        if not informe["beta_nulo_con_puente"]:
            raise AssertionError(
                "beta de %s no se anula exactamente con sus puentes"
                % nombre)
    k4 = grafos["K4"]
    if k4["total_bipolares"] != k4["beta"] * 12:
        raise AssertionError("K4 no tiene beta bipolares por pareja")
    if k4["beta"] != 2:
        raise AssertionError("beta de K4 no vale 2")
    if k4["fuentes_unicas"] != {"0": 6, "1": 6, "2": 6, "3": 6}:
        raise AssertionError("K4 no tiene seis fuentes unicas por vertice")
    if grafos["C4"]["total_bipolares"] != 12:
        raise AssertionError("C4 no tiene 12 orientaciones bipolares")
    if grafos["K13"]["bipolares"]:
        raise AssertionError("K13 no deberia admitir orientaciones bipolares")
    if grafos["Pata"]["total_bipolares"] != 8:
        raise AssertionError("la pata no tiene 8 orientaciones bipolares")
    if not grafos["Pata"]["puentes"]:
        raise AssertionError("la pata deberia tener un puente")
    if grafos["W"]["puentes"]:
        raise AssertionError("el puente de Wheatstone no tiene puentes")


def beta_crapo(nombre):
    """Invariante beta de Crapo de un grafo canonico."""
    grafo = GRAFOS[nombre]
    return _beta_crapo(_tutte(grafo["nodos"], grafo["aristas"]))


# ---------------------------------------------------------------------------
# H_ZK_56: beta de Crapo como derivada del polinomio cromatico.
#
# El invariante beta de Crapo es el coeficiente comun
#
#     beta(G) = [x^1 y^0] T_G(x, y) = [x^0 y^1] T_G(x, y).
#
# Para un grafo conexo el polinomio cromatico factoriza ``P_G(q) = q Q(q)``
# con ``Q(0) != 0``, y la identidad de Greene-Zaslavsky se escribe como
#
#     beta(G) = (-1)^{|V|-2} (d/dq)(P_G(q)/q) |_{q=1}.
#
# La auditoria certifica, sobre las seis graficas canonicas:
#
# * la identidad anterior frente al coeficiente de Tutte;
# * la recurrencia de contraccion-delecion ``beta(G) = beta(G \\ e) +
#   beta(G / e)`` en cada arista ordinaria (no lazo y no puente);
# * la dualidad plana ``beta(G) = beta(G*)``;
# * la cota ``T_G(2, 0) >= |V| beta(G)``;
# * la equivalencia ``beta(G) > 0`` si y solo si ``G`` es 2-conexo.
#
# La pata no admite sistema de rotacion en ``GRAFOS``; su dual se declara de
# forma explicita (tres caras y siete aristas, con el lazo de la cara
# exterior) sin tocar el diccionario canonico, que debe permanecer byte a
# byte identico a versiones anteriores.
# ---------------------------------------------------------------------------

GRAFOS_GREENE_ZASLAVSKY = ("K4", "C3", "C4", "K13", "W", "Pata")

DUAL_PATA = {
    "nodos": 3,
    "aristas": [(1, 0), (1, 0), (1, 0),
                (2, 0), (2, 0), (2, 0),
                (0, 0)],
}

DUAL_NODOS_CANONICOS = {
    "K4": 4, "C3": 2, "C4": 2, "K13": 1, "W": 3, "Pata": 3,
}

ARISTAS_ORDINARIAS_CANONICAS = {
    "K4": 6, "C3": 3, "C4": 4, "K13": 0, "W": 5, "Pata": 6,
}


def _vertices_activos(aristas):
    return sorted({vertice for arista in aristas for vertice in arista})


def _compactar(nodos, aristas):
    """Reetiqueta ``0..n-1`` los vertices que tocan alguna arista."""
    activos = _vertices_activos(aristas)
    mapa = {viejo: nuevo for nuevo, viejo in enumerate(activos)}
    return len(activos), [(mapa[u], mapa[v]) for u, v in aristas]


def _cromatico_reducido(nodos, aristas):
    """``P_G(q)/q`` como ``{exponente: coeficiente}`` entero."""
    return {exponente - 1: coeficiente
            for exponente, coeficiente in _cromatico(nodos, aristas).items()
            if exponente >= 1 and coeficiente}


def _derivada_cromatico_en_uno(nodos, aristas):
    """``(d/dq)(P_G(q)/q)`` evaluada en ``q = 1`` (entero)."""
    reducido = _cromatico_reducido(nodos, aristas)
    return sum(exponente * coeficiente
               for exponente, coeficiente in reducido.items())


def _signo_vertices(efectivos):
    """``(-1)^{|V|-2}`` sin exponentes negativos."""
    return -1 if efectivos % 2 else 1


def _beta_derivada(nodos, aristas):
    """``beta(G) = (-1)^{|V|-2} (P_G/q)'(1)`` para ``G`` conexo."""
    aristas = list(aristas)
    if not aristas:
        return 0
    efectivos, compactas = _compactar(nodos, aristas)
    return (_signo_vertices(efectivos)
            * _derivada_cromatico_en_uno(efectivos, compactas))


def _aristas_ordinarias(nodos, aristas):
    """Indices de aristas que no son lazos ni puentes."""
    return [indice for indice in range(len(aristas))
            if aristas[indice][0] != aristas[indice][1]
            and not _es_puente(nodos, aristas, indice)]


def _es_dos_conexo(nodos, aristas):
    """``G`` conexo y sin vertice de corte (con al menos tres vertices)."""
    efectivos, compactas = _compactar(nodos, aristas)
    if efectivos < 3 or _componentes(efectivos, compactas) != 1:
        return False
    for vertice in range(efectivos):
        restantes = [(u, v) for u, v in compactas
                     if u != vertice and v != vertice]
        raices = _raices(efectivos, restantes)
        grupos = {raices[otro] for otro in range(efectivos)
                  if otro != vertice}
        if len(grupos) != 1:
            return False
    return True


def _informe_greene_zaslavsky(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = list(grafo["aristas"])
    efectivos, _ = _compactar(nodos, aristas)
    cromatico = _cromatico(nodos, aristas)
    derivada = _derivada_cromatico_en_uno(nodos, aristas)
    signo = _signo_vertices(efectivos)
    beta = signo * derivada
    tutte = _tutte(nodos, aristas)
    beta_tutte = _beta_crapo(tutte)
    beta_tutte_dual = tutte.get((0, 1), 0)
    ordinarias = _aristas_ordinarias(nodos, aristas)
    contraccion_delecion = []
    for indice in ordinarias:
        borrada = [arista for k, arista in enumerate(aristas)
                   if k != indice]
        nodos_contraidos, aristas_contraidas = _contratar(
            nodos, aristas, indice)
        beta_delecion = _beta_derivada(nodos, borrada)
        beta_contraccion = _beta_derivada(
            nodos_contraidos, aristas_contraidas)
        contraccion_delecion.append({
            "indice": indice,
            "arista": list(aristas[indice]),
            "beta_delecion": beta_delecion,
            "beta_contraccion": beta_contraccion,
            "suma": beta_delecion + beta_contraccion,
            "identidad": (beta_delecion + beta_contraccion == beta),
        })
    if nombre in PARES_DUALES:
        dual = _dual(nodos, aristas, grafo["rotacion"])
        dual_nodos = dual["nodos"]
        dual_aristas = list(dual["aristas"])
        dual_origen = "rotacion"
    else:
        dual_nodos = DUAL_PATA["nodos"]
        dual_aristas = list(DUAL_PATA["aristas"])
        dual_origen = "explicito"
    beta_dual = _beta_derivada(dual_nodos, dual_aristas)
    tutte_2_0 = int(_evaluar(tutte, 2, 0))
    biconectado = _es_dos_conexo(nodos, aristas)
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": _componentes(nodos, aristas),
        "cromatico": _serializar_univariado(cromatico),
        "derivada_reducida": derivada,
        "signo": signo,
        "beta_derivada": beta,
        "beta_tutte": beta_tutte,
        "beta_tutte_dual": beta_tutte_dual,
        "beta_coincide": (beta == beta_tutte
                          and beta_tutte == beta_tutte_dual),
        "aristas_ordinarias": [list(aristas[indice])
                               for indice in ordinarias],
        "contraccion_delecion": contraccion_delecion,
        "contraccion_delecion_valida": all(
            entrada["identidad"] for entrada in contraccion_delecion),
        "dual_origen": dual_origen,
        "dual_nodos": dual_nodos,
        "dual_aristas": [list(arista) for arista in dual_aristas],
        "beta_dual": beta_dual,
        "dualidad_valida": beta_dual == beta,
        "tutte_2_0": tutte_2_0,
        "cota": nodos * beta,
        "cota_valida": tutte_2_0 >= nodos * beta,
        "dos_conexo": biconectado,
        "beta_positivo": beta > 0,
        "equivalencia_dos_conexo": (beta > 0) == biconectado,
    }


def auditar_tutte_greene_zaslavsky():
    """Ejecuta H_ZK_56: beta por la derivada del polinomio cromatico."""
    grafos = {nombre: _informe_greene_zaslavsky(nombre)
              for nombre in GRAFOS_GREENE_ZASLAVSKY}
    resultado = {
        "metodo": "tutte_greene_zaslavsky",
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_invariantes_greene_zaslavsky(resultado)
    return resultado


def _comprobar_invariantes_greene_zaslavsky(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_GREENE_ZASLAVSKY):
        raise AssertionError("faltan o sobran grafos Greene-Zaslavsky")
    for nombre, informe in grafos.items():
        if informe["beta_derivada"] != BETA_CRAPO_CANONICOS[nombre]:
            raise AssertionError(
                "la derivada cromatica de %s no da beta" % nombre)
        if informe["beta_derivada"] != informe["signo"] * informe["derivada_reducida"]:
            raise AssertionError(
                "el signo de la derivada de %s no coincide" % nombre)
        if not informe["beta_coincide"]:
            raise AssertionError(
                "beta de %s no coincide con el coeficiente de Tutte"
                % nombre)
        if len(informe["aristas_ordinarias"]) != \
                ARISTAS_ORDINARIAS_CANONICAS[nombre]:
            raise AssertionError(
                "el numero de aristas ordinarias de %s no coincide"
                % nombre)
        if not informe["contraccion_delecion_valida"]:
            raise AssertionError(
                "la contraccion-delecion falla en %s" % nombre)
        if informe["dual_nodos"] != DUAL_NODOS_CANONICOS[nombre]:
            raise AssertionError(
                "el dual de %s no tiene el numero de caras canonico"
                % nombre)
        if len(informe["dual_aristas"]) != len(informe["aristas"]):
            raise AssertionError(
                "el dual de %s no conserva el numero de aristas" % nombre)
        if not informe["dualidad_valida"]:
            raise AssertionError(
                "la dualidad plana de %s no conserva beta" % nombre)
        if not informe["cota_valida"]:
            raise AssertionError(
                "la cota T(2,0) de %s no domina a |V| beta" % nombre)
        if not informe["equivalencia_dos_conexo"]:
            raise AssertionError(
                "beta de %s no equivale a la 2-conexion" % nombre)
    if grafos["K4"]["beta_derivada"] != 2:
        raise AssertionError("la derivada cromatica de K4 no vale 2")
    if grafos["C3"]["beta_derivada"] != 1:
        raise AssertionError("la derivada cromatica de C3 no vale 1")
    if grafos["C4"]["beta_derivada"] != 1:
        raise AssertionError("la derivada cromatica de C4 no vale 1")
    if grafos["K13"]["beta_derivada"] != 0:
        raise AssertionError("la derivada cromatica de K13 no vale 0")
    if grafos["W"]["beta_derivada"] != 1:
        raise AssertionError("la derivada cromatica de W no vale 1")
    if grafos["Pata"]["beta_derivada"] != 0:
        raise AssertionError("la derivada cromatica de Pata no vale 0")
    if grafos["K13"]["contraccion_delecion"]:
        raise AssertionError("K13 no tiene aristas ordinarias que expandir")
    if not grafos["K4"]["dos_conexo"]:
        raise AssertionError("K4 deberia ser 2-conexo")
    if grafos["K13"]["dos_conexo"]:
        raise AssertionError("K13 no deberia ser 2-conexo")
    if grafos["Pata"]["dos_conexo"]:
        raise AssertionError("la pata no deberia ser 2-conexa")
    if grafos["Pata"]["dual_origen"] != "explicito":
        raise AssertionError("el dual de la pata debe ser explicito")
    if grafos["K4"]["dual_origen"] != "rotacion":
        raise AssertionError("el dual de K4 debe venir de la rotacion")


def beta_derivada(nombre):
    """``beta`` de un grafo canonico via la derivada cromatica."""
    grafo = GRAFOS[nombre]
    return _beta_derivada(grafo["nodos"], grafo["aristas"])


# ---------------------------------------------------------------------------
# H_ZK_62: espacios de ciclos y cortes sobre F2 y evaluacion euleriana.
#
# La matriz de incidencia sin signos ``B`` de un grafo define, sobre F2,
# el espacio de cortes ``im_{F2}(B^T)`` y el espacio de ciclos
# ``ker_{F2}(B)``. Sus dimensiones son
#
#     dim cortes = |V| - c(G),   dim ciclos = |E| - |V| + c(G),
#
# de modo que las cardinalidades se multiplican exactamente:
#
#     2^{|V|-c} * 2^{|E|-|V|+c} = 2^{|E|}.
#
# Dos precisiones que el informe certifica sin adornos:
#
# 1. Es falso identificar esas cardinalidades con ``T_G(2,1)`` (bosques
#    abarcadores) y ``T_G(1,2)`` (subgrafos conexos abarcadores). En ``K4``
#    se cumple ``T(2,1) = T(1,2) = 38``, cuyo producto ``1444`` dista de
#    ``2^6 = 64``. La identidad correcta es ``T_G(2,2) = 2^{|E|}``.
# 2. En caracteristica 2 los espacios de cortes y ciclos son ortogonales,
#    pero no necesariamente complementarios: un ciclo puede ser a la vez
#    un corte (en ``K4`` el 4-ciclo 0-2-1-3-0 es el corte {0,1}|{2,3}; en
#    ``C4`` el ciclo total es el corte bipartito). El radical de la forma
#    es exactamente ``cortes interseccion ciclos`` y se mide aqui.
#
# El criterio euleriano de 2-flujo queda
#
#     F_G(2) = 1  <=>  el vector todo-unos esta en ker_{F2}(B)
#                    <=>  todos los grados son pares.
#
# En los seis grafos canonicos: ``C3`` y ``C4`` dan ``F_G(2) = 1``;
# ``K4``, ``K13``, ``W`` y ``Pata`` dan ``F_G(2) = 0``.
# ---------------------------------------------------------------------------

GRAFOS_CICLOS_CORTES_F2 = ("K4", "C3", "C4", "K13", "W", "Pata")

CICLOS_CORTES_F2_CANONICOS = {
    "K4": {"dim_cortes": 3, "dim_ciclos": 3, "euleriano": False},
    "C3": {"dim_cortes": 2, "dim_ciclos": 1, "euleriano": True},
    "C4": {"dim_cortes": 3, "dim_ciclos": 1, "euleriano": True},
    "K13": {"dim_cortes": 3, "dim_ciclos": 0, "euleriano": False},
    "W": {"dim_cortes": 3, "dim_ciclos": 2, "euleriano": False},
    "Pata": {"dim_cortes": 5, "dim_ciclos": 2, "euleriano": False},
}


def _matriz_incidencia_f2(nodos, aristas):
    """``B[v][e] = 1`` si ``v`` incide en ``e``; los lazos cuentan ``0``."""
    filas = []
    for vertice in range(nodos):
        fila = []
        for u, v in aristas:
            incidencias = (1 if u == vertice else 0) \
                + (1 if v == vertice else 0)
            fila.append(incidencias % 2)
        filas.append(fila)
    return filas


def _rango_f2(filas, columnas):
    """Rango exacto sobre F2 por eliminacion gaussiana booleana."""
    matriz = [list(fila) for fila in filas]
    rango = 0
    for columna in range(columnas):
        pivote = None
        for fila in range(rango, len(matriz)):
            if matriz[fila][columna]:
                pivote = fila
                break
        if pivote is None:
            continue
        matriz[rango], matriz[pivote] = matriz[pivote], matriz[rango]
        for fila in range(len(matriz)):
            if fila != rango and matriz[fila][columna]:
                matriz[fila] = [a ^ b for a, b
                                in zip(matriz[fila], matriz[rango])]
        rango += 1
    return rango


def _vector_f2(mascara, ancho):
    return [(mascara >> posicion) & 1 for posicion in range(ancho)]


def _en_kernel_f2(matriz, vector):
    for fila in matriz:
        if sum(a * b for a, b in zip(fila, vector)) % 2:
            return False
    return True


def _en_fila_f2(matriz, vector):
    """Membresia en el espacio de filas: el rango no crece al anadir."""
    columnas = len(vector)
    return _rango_f2(matriz, columnas) == _rango_f2(
        [list(fila) for fila in matriz] + [list(vector)], columnas)


def _base_f2(vectores, columnas):
    """Base determinista de un subespacio, recorriendo en orden."""
    base = []
    rango = 0
    for vector in vectores:
        candidato = base + [list(vector)]
        nuevo = _rango_f2(candidato, columnas)
        if nuevo > rango:
            base.append(list(vector))
            rango = nuevo
    return base


def _grados_f2(nodos, aristas):
    grados = [0] * nodos
    for u, v in aristas:
        if u == v:
            grados[u] += 2
        else:
            grados[u] += 1
            grados[v] += 1
    return grados


def _informe_ciclos_cortes_f2(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = list(grafo["aristas"])
    componentes = _componentes(nodos, aristas)
    incidencia = _matriz_incidencia_f2(nodos, aristas)
    columnas = len(aristas)
    rango = _rango_f2(incidencia, columnas)
    dim_cortes = rango
    dim_ciclos = columnas - rango
    if dim_cortes != nodos - componentes:
        raise AssertionError("el rango de B no vale |V| - c(G)")
    cortes = []
    ciclos = []
    interseccion = []
    for mascara in range(1 << columnas):
        vector = _vector_f2(mascara, columnas)
        es_ciclo = _en_kernel_f2(incidencia, vector)
        es_corte = _en_fila_f2(incidencia, vector)
        if es_ciclo:
            ciclos.append(vector)
        if es_corte:
            cortes.append(vector)
        if es_ciclo and es_corte:
            interseccion.append(vector)
    ortogonal = True
    for corte in cortes:
        for ciclo in ciclos:
            if sum(a * b for a, b in zip(corte, ciclo)) % 2:
                ortogonal = False
                break
        if not ortogonal:
            break
    suma = set()
    for corte in cortes:
        for ciclo in ciclos:
            suma.add(tuple(a ^ b for a, b in zip(corte, ciclo)))
    dim_interseccion = (dim_cortes + dim_ciclos
                        - (len(suma).bit_length() - 1))
    if len(suma) != (1 << (dim_cortes + dim_ciclos
                           - dim_interseccion)):
        raise AssertionError("la dimension de la suma no es exacta")
    polinomio = _flujo_nowhere_zero_polinomio(nodos, aristas)
    todas_tutte_22 = _evaluar_polinomio(nodos, aristas, 2, 2)
    tutte_21 = _evaluar_polinomio(nodos, aristas, 2, 1)
    tutte_12 = _evaluar_polinomio(nodos, aristas, 1, 2)
    grados = _grados_f2(nodos, aristas)
    todos_pares = all(grado % 2 == 0 for grado in grados)
    unos = [1] * columnas
    unos_en_ciclos = _en_kernel_f2(incidencia, unos)
    flujo_2 = _evaluar_univariado(polinomio, 2)
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": componentes,
        "grados": grados,
        "rango_incidencia_f2": rango,
        "dim_cortes": dim_cortes,
        "dim_ciclos": dim_ciclos,
        "cardinalidad_cortes": len(cortes),
        "cardinalidad_ciclos": len(ciclos),
        "producto_cortes_ciclos": len(cortes) * len(ciclos),
        "aristas_potencia_dos": 1 << columnas,
        "base_cortes": _base_f2(cortes, columnas),
        "base_ciclos": _base_f2(ciclos, columnas),
        "ortogonal": ortogonal,
        "cardinalidad_interseccion": len(interseccion),
        "dim_interseccion": dim_interseccion,
        "cardinalidad_suma": len(suma),
        "descomposicion_directa": len(interseccion) == 1,
        "tutte_2_2": int(todas_tutte_22),
        "tutte_2_1": int(tutte_21),
        "tutte_1_2": int(tutte_12),
        "producto_bosques_conexos": int(tutte_21 * tutte_12),
        "identidad_tutte_2_2": todas_tutte_22 == (1 << columnas),
        "factorizacion_tutte_valida":
            tutte_21 * tutte_12 == (1 << columnas),
        "todos_grados_pares": todos_pares,
        "unos_en_ciclos": unos_en_ciclos,
        "flujo_2": flujo_2,
        "euleriano": flujo_2 == 1,
    }


def auditar_tutte_ciclos_cortes_f2():
    """H_ZK_62: cortes/ciclos sobre F2, ``T_G(2,2)`` y criterio euleriano."""
    grafos = {nombre: _informe_ciclos_cortes_f2(nombre)
              for nombre in GRAFOS_CICLOS_CORTES_F2}
    resultado = {
        "metodo": "tutte_ciclos_cortes_f2",
        "campo": "F2",
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_invariantes_ciclos_cortes_f2(resultado)
    return resultado


def _comprobar_invariantes_ciclos_cortes_f2(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_CICLOS_CORTES_F2):
        raise AssertionError("faltan o sobran grafos de ciclos/cortes F2")
    for nombre, canonico in CICLOS_CORTES_F2_CANONICOS.items():
        informe = grafos[nombre]
        if informe["dim_cortes"] != canonico["dim_cortes"]:
            raise AssertionError(
                "la dimension de cortes de %s no es canonica" % nombre)
        if informe["dim_ciclos"] != canonico["dim_ciclos"]:
            raise AssertionError(
                "la dimension de ciclos de %s no es canonica" % nombre)
        if informe["euleriano"] != canonico["euleriano"]:
            raise AssertionError(
                "el criterio euleriano de %s no es canonico" % nombre)
    for nombre, informe in grafos.items():
        if (informe["dim_cortes"] + informe["dim_ciclos"]
                != len(informe["aristas"])):
            raise AssertionError(
                "las dimensiones de %s no suman |E|" % nombre)
        if informe["dim_cortes"] != (informe["nodos"]
                                     - informe["componentes"]):
            raise AssertionError(
                "dim cortes de %s no vale |V| - c(G)" % nombre)
        if informe["cardinalidad_cortes"] != 1 << informe["dim_cortes"]:
            raise AssertionError(
                "la cardinalidad de cortes de %s no es 2^r" % nombre)
        if informe["cardinalidad_ciclos"] != 1 << informe["dim_ciclos"]:
            raise AssertionError(
                "la cardinalidad de ciclos de %s no es 2^beta1" % nombre)
        if not informe["ortogonal"]:
            raise AssertionError(
                "cortes y ciclos de %s no son ortogonales" % nombre)
        if (informe["cardinalidad_interseccion"]
                != 1 << informe["dim_interseccion"]):
            raise AssertionError(
                "la interseccion de %s no es un subespacio" % nombre)
        if (informe["cardinalidad_cortes"]
                * informe["cardinalidad_ciclos"]
                != (1 << len(informe["aristas"]))):
            raise AssertionError(
                "el producto cortes*ciclos de %s no vale 2^|E|" % nombre)
        if informe["cardinalidad_suma"] != (
                1 << (informe["dim_cortes"] + informe["dim_ciclos"]
                      - informe["dim_interseccion"])):
            raise AssertionError(
                "la cardinalidad de la suma de %s no es exacta" % nombre)
        if informe["tutte_2_2"] != (1 << len(informe["aristas"])):
            raise AssertionError(
                "T_%s(2,2) no vale 2^|E|" % nombre)
        if informe["todos_grados_pares"] != informe["unos_en_ciclos"]:
            raise AssertionError(
                "el vector unos de %s no coincide con grados pares" % nombre)
        if informe["unos_en_ciclos"] != informe["euleriano"]:
            raise AssertionError(
                "F_%s(2) no coincide con el criterio euleriano" % nombre)
        if len(informe["base_cortes"]) != informe["dim_cortes"]:
            raise AssertionError("la base de cortes de %s es incorrecta"
                                 % nombre)
        if len(informe["base_ciclos"]) != informe["dim_ciclos"]:
            raise AssertionError("la base de ciclos de %s es incorrecta"
                                 % nombre)
    if grafos["K4"]["cardinalidad_cortes"] != 8:
        raise AssertionError("K4 no tiene 8 cortes")
    if grafos["K4"]["cardinalidad_ciclos"] != 8:
        raise AssertionError("K4 no tiene 8 ciclos")
    if grafos["C3"]["cardinalidad_cortes"] != 4:
        raise AssertionError("C3 no tiene 4 cortes")
    if grafos["C3"]["cardinalidad_ciclos"] != 2:
        raise AssertionError("C3 no tiene 2 ciclos")
    if grafos["C4"]["cardinalidad_cortes"] != 8:
        raise AssertionError("C4 no tiene 8 cortes")
    if grafos["C4"]["cardinalidad_ciclos"] != 2:
        raise AssertionError("C4 no tiene 2 ciclos")
    if grafos["K13"]["cardinalidad_cortes"] != 8:
        raise AssertionError("K13 no tiene 8 cortes")
    if grafos["K13"]["cardinalidad_ciclos"] != 1:
        raise AssertionError("K13 no tiene un unico ciclo nulo")
    if grafos["W"]["cardinalidad_cortes"] != 8:
        raise AssertionError("W no tiene 8 cortes")
    if grafos["W"]["cardinalidad_ciclos"] != 4:
        raise AssertionError("W no tiene 4 ciclos")
    if grafos["Pata"]["cardinalidad_cortes"] != 32:
        raise AssertionError("Pata no tiene 32 cortes")
    if grafos["Pata"]["cardinalidad_ciclos"] != 4:
        raise AssertionError("Pata no tiene 4 ciclos")
    for nombre in ("C3", "C4"):
        if grafos[nombre]["flujo_2"] != 1:
            raise AssertionError("F_%s(2) deberia valer 1" % nombre)
    for nombre in ("K4", "K13", "W", "Pata"):
        if grafos[nombre]["flujo_2"] != 0:
            raise AssertionError("F_%s(2) deberia valer 0" % nombre)
    k4 = grafos["K4"]
    if k4["tutte_2_1"] != 38 or k4["tutte_1_2"] != 38:
        raise AssertionError(
            "los conteos de bosques/conexos de K4 no son 38 y 38")
    if k4["factorizacion_tutte_valida"]:
        raise AssertionError(
            "T_K4(2,1) T_K4(1,2) no puede factorizar 2^6")
    if k4["producto_bosques_conexos"] != 1444:
        raise AssertionError("el producto 38*38 de K4 no vale 1444")
    if not grafos["K13"]["factorizacion_tutte_valida"]:
        raise AssertionError(
            "en un arbol T(2,1) T(1,2) si factoriza 2^|E|")
    for nombre, esperada in (("K4", 2), ("C3", 0), ("C4", 1),
                             ("K13", 0), ("W", 1), ("Pata", 0)):
        if grafos[nombre]["dim_interseccion"] != esperada:
            raise AssertionError(
                "la dimension del radical de %s no es %d"
                % (nombre, esperada))
    for nombre in ("K4", "C4", "W"):
        if grafos[nombre]["descomposicion_directa"]:
            raise AssertionError(
                "%s tiene un ciclo que tambien es corte" % nombre)


def ciclos_cortes_f2(nombre):
    """Informe de ciclos/cortes F2 de un grafo canonico."""
    if nombre not in GRAFOS_CICLOS_CORTES_F2:
        raise KeyError(nombre)
    return _informe_ciclos_cortes_f2(nombre)


# ---------------------------------------------------------------------------
# H_ZK_65: biciclos sobre F2 e identidad de Rosenstiehl--Read.
#
# En caracteristica 2 el espacio de cortes ``Z(G) = im_{F2}(B^T)`` y el
# espacio de ciclos ``C(G) = ker_{F2}(B)`` verifican la ortogonalidad
# exacta
#
#     C(G) = Z(G)^\perp,
#
# no solo ``C(G) contencion Z(G)^\perp``. Por tanto sus dimensiones suman
# ``|E|`` y las cardinalidades multiplican ``2^{|E|}``. Como en ``K4``,
# ``C4`` y ``W`` hay ciclos que tambien son cortes, la suma no es directa
# salvo que el espacio biciclico
#
#     B(G) = C(G) interseccion Z(G)
#
# sea trivial. Su dimension ``b(G)`` es exactamente la mitad de la
# multiplicidad de ``-2`` en la identidad de Rosenstiehl--Read
#
#     T_G(-1, -1) = (-1)^{|E|} (-2)^{b(G)},
#
# que se comprueba aqui sin evaluar el polinomio en ningun punto flotante.
# El mismo ``b(G)`` aparece en el radical de la forma de interseccion:
#
#     dim ker_{F2}(B B^T) = c(G) + b(G),
#
# porque ``B B^T`` es la laplaciana sin signos reducida modulo 2.
#
# Valores canonicos exactos (``b``/``T_G(-1,-1)``):
# ``K4`` 2/4, ``C3`` 0/-1, ``C4`` 1/-2, ``K13`` 0/-1, ``W`` 1/2,
# ``Pata`` 0/-1.
# ---------------------------------------------------------------------------

GRAFOS_BICICLOS_F2 = GRAFOS_CICLOS_CORTES_F2

BICICLOS_F2_CANONICOS = {
    "K4": {"dim_biciclos": 2, "tutte_menos1": 4},
    "C3": {"dim_biciclos": 0, "tutte_menos1": -1},
    "C4": {"dim_biciclos": 1, "tutte_menos1": -2},
    "K13": {"dim_biciclos": 0, "tutte_menos1": -1},
    "W": {"dim_biciclos": 1, "tutte_menos1": 2},
    "Pata": {"dim_biciclos": 0, "tutte_menos1": -1},
}


def _matriz_laplaciana_f2(incidencia, nodos, aristas):
    """``B B^T`` modulo 2: laplaciana sin signos de ``G`` sobre F2."""
    columnas = len(aristas)
    filas = []
    for i in range(nodos):
        fila = []
        for j in range(nodos):
            fila.append(sum(incidencia[i][k] * incidencia[j][k]
                            for k in range(columnas)) % 2)
        filas.append(fila)
    return filas


def _informe_biciclos_f2(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = list(grafo["aristas"])
    columnas = len(aristas)
    componentes = _componentes(nodos, aristas)
    incidencia = _matriz_incidencia_f2(nodos, aristas)
    rango = _rango_f2(incidencia, columnas)
    dim_cortes = rango
    dim_ciclos = columnas - rango
    if dim_cortes != nodos - componentes:
        raise AssertionError("el rango de B no vale |V| - c(G)")

    todos = [tuple(_vector_f2(mascara, columnas))
             for mascara in range(1 << columnas)]
    ciclos = [vector for vector in todos
              if _en_kernel_f2(incidencia, vector)]
    cortes = [vector for vector in todos
              if _en_fila_f2(incidencia, vector)]
    conjunto_ciclos = set(ciclos)
    conjunto_cortes = set(cortes)
    biciclos = [vector for vector in todos
                if vector in conjunto_ciclos and vector in conjunto_cortes]

    ortogonal = True
    for corte in cortes:
        for ciclo in ciclos:
            if sum(a * b for a, b in zip(corte, ciclo)) % 2:
                ortogonal = False
                break
        if not ortogonal:
            break

    complemento_ortogonal_cortes = [
        vector for vector in todos
        if all(sum(a * b for a, b in zip(vector, corte)) % 2 == 0
               for corte in cortes)]
    igualdad_ortogonal = (set(complemento_ortogonal_cortes)
                          == conjunto_ciclos)

    dim_biciclos = _rango_f2([list(vector) for vector in biciclos],
                             columnas)
    if len(biciclos) != 1 << dim_biciclos:
        raise AssertionError(
            "los biciclos de %s no forman un subespacio" % nombre)

    laplaciana = _matriz_laplaciana_f2(incidencia, nodos, aristas)
    rango_laplaciana = _rango_f2(laplaciana, nodos)
    dim_kernel_bbt = nodos - rango_laplaciana

    tutte_menos1 = _evaluar_polinomio(nodos, aristas, -1, -1)
    if tutte_menos1.denominator != 1:
        raise AssertionError(
            "T_%s(-1,-1) no es entero" % nombre)
    tutte_menos1 = int(tutte_menos1)
    signo_aristas = -1 if columnas % 2 else 1
    identidad = tutte_menos1 == signo_aristas * (-2) ** dim_biciclos

    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": componentes,
        "rango_incidencia_f2": rango,
        "dim_cortes": dim_cortes,
        "dim_ciclos": dim_ciclos,
        "cardinalidad_cortes": len(cortes),
        "cardinalidad_ciclos": len(ciclos),
        "base_cortes": _base_f2(cortes, columnas),
        "base_ciclos": _base_f2(ciclos, columnas),
        "ortogonal": ortogonal,
        "igualdad_ortogonal": igualdad_ortogonal,
        "cardinalidad_complemento_ortogonal": len(
            complemento_ortogonal_cortes),
        "dim_biciclos": dim_biciclos,
        "cardinalidad_biciclos": len(biciclos),
        "base_biciclos": _base_f2(biciclos, columnas),
        "aristas_potencia_dos": 1 << columnas,
        "tutte_menos1": tutte_menos1,
        "signo_aristas": signo_aristas,
        "identidad_rosenstiehl_read": identidad,
        "laplaciana_f2": laplaciana,
        "rango_laplaciana_f2": rango_laplaciana,
        "dim_kernel_bbt": dim_kernel_bbt,
        "c_mas_b": componentes + dim_biciclos,
        "identidad_laplaciana": dim_kernel_bbt == (
            componentes + dim_biciclos),
    }


def auditar_tutte_biciclos_f2():
    """H_ZK_65: biciclos F2 y ``T_G(-1,-1) = (-1)^{|E|} (-2)^b``."""
    grafos = {nombre: _informe_biciclos_f2(nombre)
              for nombre in GRAFOS_BICICLOS_F2}
    resultado = {
        "metodo": "tutte_biciclos_f2",
        "campo": "F2",
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_invariantes_biciclos_f2(resultado)
    return resultado


def _comprobar_invariantes_biciclos_f2(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_BICICLOS_F2):
        raise AssertionError("faltan o sobran grafos de biciclos F2")
    for nombre, canonico in BICICLOS_F2_CANONICOS.items():
        informe = grafos[nombre]
        if informe["dim_biciclos"] != canonico["dim_biciclos"]:
            raise AssertionError(
                "la dimension biciclica de %s no es canonica" % nombre)
        if informe["tutte_menos1"] != canonico["tutte_menos1"]:
            raise AssertionError(
                "T_%s(-1,-1) no es canonica" % nombre)
    for nombre, informe in grafos.items():
        if not informe["ortogonal"]:
            raise AssertionError(
                "cortes y ciclos de %s no son ortogonales" % nombre)
        if not informe["igualdad_ortogonal"]:
            raise AssertionError(
                "C_%s no es exactamente Z_%s^perp" % (nombre, nombre))
        if (informe["cardinalidad_complemento_ortogonal"]
                != 1 << informe["dim_ciclos"]):
            raise AssertionError(
                "la cardinalidad de Z_%s^perp no es 2^beta1" % nombre)
        if (informe["dim_cortes"] + informe["dim_ciclos"]
                != len(informe["aristas"])):
            raise AssertionError(
                "las dimensiones de %s no suman |E|" % nombre)
        if informe["dim_biciclos"] > min(informe["dim_cortes"],
                                         informe["dim_ciclos"]):
            raise AssertionError(
                "el espacio biciclico de %s excede un sumando" % nombre)
        if (informe["cardinalidad_biciclos"]
                != 1 << informe["dim_biciclos"]):
            raise AssertionError(
                "la cardinalidad biciclica de %s no es 2^b" % nombre)
        if len(informe["base_biciclos"]) != informe["dim_biciclos"]:
            raise AssertionError(
                "la base biciclica de %s es incorrecta" % nombre)
        if (informe["cardinalidad_ciclos"]
                != informe["cardinalidad_complemento_ortogonal"]):
            raise AssertionError(
                "C_%s no coincide en cardinalidad con Z_%s^perp"
                % (nombre, nombre))
        if not informe["identidad_rosenstiehl_read"]:
            raise AssertionError(
                "la identidad de Rosenstiehl--Read falla en %s" % nombre)
        if not informe["identidad_laplaciana"]:
            raise AssertionError(
                "dim ker(BB^T) no vale c+b en %s" % nombre)
        if (informe["dim_kernel_bbt"]
                + informe["rango_laplaciana_f2"] != informe["nodos"]):
            raise AssertionError(
                "el rango de la laplaciana no cuadra en %s" % nombre)
    if grafos["K4"]["dim_biciclos"] != 2:
        raise AssertionError("K4 no tiene b = 2")
    if grafos["K4"]["cardinalidad_biciclos"] != 4:
        raise AssertionError("K4 no tiene 4 biciclos")
    if grafos["K4"]["tutte_menos1"] != 4:
        raise AssertionError("T_K4(-1,-1) no vale 4")
    if grafos["C3"]["dim_biciclos"] != 0:
        raise AssertionError("C3 no tiene b = 0")
    if grafos["C3"]["tutte_menos1"] != -1:
        raise AssertionError("T_C3(-1,-1) no vale -1")
    if grafos["C4"]["dim_biciclos"] != 1:
        raise AssertionError("C4 no tiene b = 1")
    if grafos["C4"]["tutte_menos1"] != -2:
        raise AssertionError("T_C4(-1,-1) no vale -2")
    if grafos["K13"]["dim_biciclos"] != 0:
        raise AssertionError("K13 no tiene b = 0")
    if grafos["W"]["dim_biciclos"] != 1:
        raise AssertionError("W no tiene b = 1")
    if grafos["W"]["tutte_menos1"] != 2:
        raise AssertionError("T_W(-1,-1) no vale 2")
    if grafos["Pata"]["dim_biciclos"] != 0:
        raise AssertionError("Pata no tiene b = 0")
    if grafos["Pata"]["tutte_menos1"] != -1:
        raise AssertionError("T_Pata(-1,-1) no vale -1")
    for nombre in ("K4", "C4", "W"):
        if grafos[nombre]["dim_biciclos"] == 0:
            raise AssertionError(
                "%s deberia tener un biciclo no trivial" % nombre)
    for nombre in ("C3", "K13", "Pata"):
        if grafos[nombre]["dim_biciclos"] != 0:
            raise AssertionError(
                "%s no deberia tener biciclos" % nombre)


def biciclos_f2(nombre):
    """Informe de biciclos F2 de un grafo canonico."""
    if nombre not in GRAFOS_BICICLOS_F2:
        raise KeyError(nombre)
    return _informe_biciclos_f2(nombre)


# ---------------------------------------------------------------------------
# H_ZK_68: orientaciones aciclicas y totalmente ciclicas.
#
# El teorema de Stanley identifica las orientaciones aciclicas con la
# evaluacion del polinomio de Tutte en ``(2, 0)``:
#
#     T_G(2, 0) = #(orientaciones aciclicas) = (-1)^{|V|} P_G(-1),
#
# donde ``P_G`` es el polinomio cromatico. La segunda igualdad usa el signo
# ``(-1)^{|V|}`` y no ``(-1)^{|V|-c(G)}``: para ``K4`` se tiene
# ``P_K4(-1) = 24``, luego ``(-1)^{4} P(-1) = 24``, mientras que el signo con
# ``|V|-c`` daria ``-24`` y contradiria la enumeracion exacta. Las
# orientaciones totalmente ciclicas son ``T_G(0, 2)``. En ambos casos se
# contrasta la evaluacion del polinomio con la enumeracion exhaustiva de las
# ``2^{|E|}`` orientaciones.
#
# La dualidad planar de Whitney ``T_{G^*}(x, y) = T_G(y, x)`` implica
#
#     T_G(2, 0) = T_{G^*}(0, 2),      T_G(0, 2) = T_{G^*}(2, 0).
#
# Valores canonicos (aciclicas/totalmente ciclicas):
# ``K4`` 24/24, ``C3`` 6/2, ``C4`` 14/2, ``K13`` 8/0, ``W`` 18/6,
# ``Pata`` 72/0.
# ---------------------------------------------------------------------------

GRAFOS_ORIENTACIONES_ACICLICAS = GRAFOS_CICLOS_CORTES_F2

ORIENTACIONES_ACICLICAS_CANONICAS = {
    "K4": {"aciclicas": 24, "totalmente_ciclicas": 24,
           "dual_aciclicas": 24, "dual_totalmente_ciclicas": 24},
    "C3": {"aciclicas": 6, "totalmente_ciclicas": 2,
           "dual_aciclicas": 2, "dual_totalmente_ciclicas": 6},
    "C4": {"aciclicas": 14, "totalmente_ciclicas": 2,
           "dual_aciclicas": 2, "dual_totalmente_ciclicas": 14},
    "K13": {"aciclicas": 8, "totalmente_ciclicas": 0,
            "dual_aciclicas": 0, "dual_totalmente_ciclicas": 8},
    "W": {"aciclicas": 18, "totalmente_ciclicas": 6,
          "dual_aciclicas": 6, "dual_totalmente_ciclicas": 18},
    "Pata": {"aciclicas": 72, "totalmente_ciclicas": 0,
             "dual_aciclicas": 0, "dual_totalmente_ciclicas": 72},
}


def _orientacion_dirigida(aristas, mascara):
    """Aristas dirigidas: el bit ``e`` orienta ``u -> v`` si vale 1."""
    return [(u, v) if (mascara >> indice) & 1 else (v, u)
            for indice, (u, v) in enumerate(aristas)]


def _hay_ciclo_dirigido(nodos, dirigidas):
    """Deteccion exacta de ciclos dirigidos por coloracion DFS."""
    adyacencia = [[] for _ in range(nodos)]
    for u, v in dirigidas:
        adyacencia[u].append(v)
    color = [0] * nodos

    def visita(vertice):
        color[vertice] = 1
        for destino in adyacencia[vertice]:
            if color[destino] == 1:
                return True
            if color[destino] == 0 and visita(destino):
                return True
        color[vertice] = 2
        return False

    for vertice in range(nodos):
        if color[vertice] == 0 and visita(vertice):
            return True
    return False


def _alcanza_dirigido(nodos, adyacencia, origen, destino):
    if origen == destino:
        return True
    visto = [False] * nodos
    visto[origen] = True
    pila = [origen]
    while pila:
        actual = pila.pop()
        for siguiente in adyacencia[actual]:
            if siguiente == destino:
                return True
            if not visto[siguiente]:
                visto[siguiente] = True
                pila.append(siguiente)
    return False


def _es_totalmente_ciclica(nodos, dirigidas):
    """Toda arista pertenece a algun ciclo dirigido."""
    adyacencia = [[] for _ in range(nodos)]
    for u, v in dirigidas:
        adyacencia[u].append(v)
    for u, v in dirigidas:
        if not _alcanza_dirigido(nodos, adyacencia, v, u):
            return False
    return True


def _enumerar_orientaciones(nodos, aristas):
    """Cuenta orientaciones aciclicas y totalmente ciclicas."""
    totales = 1 << len(aristas)
    aciclicas = 0
    totalmente = 0
    for mascara in range(totales):
        dirigidas = _orientacion_dirigida(aristas, mascara)
        if not _hay_ciclo_dirigido(nodos, dirigidas):
            aciclicas += 1
        if _es_totalmente_ciclica(nodos, dirigidas):
            totalmente += 1
    return aciclicas, totalmente, totales


def _evaluacion_entera(nodos, aristas, x, y):
    valor = _evaluar_polinomio(nodos, aristas, x, y)
    if valor.denominator != 1:
        raise AssertionError("la evaluacion de Tutte no es entera")
    return int(valor)


def _informe_orientaciones_aciclicas(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = [tuple(arista) for arista in grafo["aristas"]]
    componentes = _componentes(nodos, aristas)
    aciclicas_polinomio = _evaluacion_entera(nodos, aristas, 2, 0)
    totalmente_polinomio = _evaluacion_entera(nodos, aristas, 0, 2)
    aciclicas, totalmente, totales = _enumerar_orientaciones(nodos, aristas)
    cromatico = _cromatico(nodos, aristas)
    cromatico_menos1 = sum(
        coeficiente * ((-1) ** exponente)
        for exponente, coeficiente in cromatico.items())
    signo_vertices = -1 if nodos % 2 else 1
    identidad_estanley = (
        aciclicas_polinomio == signo_vertices * cromatico_menos1)

    dual_nodos, dual_aristas, dual_origen = _dual_flujo(nombre)
    dual_aristas = [tuple(arista) for arista in dual_aristas]
    dual_aciclicas_polinomio = _evaluacion_entera(
        dual_nodos, dual_aristas, 2, 0)
    dual_totalmente_polinomio = _evaluacion_entera(
        dual_nodos, dual_aristas, 0, 2)
    dual_aciclicas, dual_totalmente, dual_totales = _enumerar_orientaciones(
        dual_nodos, dual_aristas)

    reciprocidad_1 = aciclicas_polinomio == dual_totalmente_polinomio
    reciprocidad_2 = totalmente_polinomio == dual_aciclicas_polinomio
    reciprocidad_enumerada_1 = aciclicas == dual_totalmente
    reciprocidad_enumerada_2 = totalmente == dual_aciclicas

    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": componentes,
        "orientaciones_totales": totales,
        "aciclicas_polinomio": aciclicas_polinomio,
        "aciclicas_enumeradas": aciclicas,
        "totalmente_ciclicas_polinomio": totalmente_polinomio,
        "totalmente_ciclicas_enumeradas": totalmente,
        "identidad_aciclicas": aciclicas_polinomio == aciclicas,
        "identidad_totalmente_ciclicas": (
            totalmente_polinomio == totalmente),
        "polinomio_cromatico_menos1": cromatico_menos1,
        "signo_vertices": signo_vertices,
        "identidad_estanley": identidad_estanley,
        "dual_nodos": dual_nodos,
        "dual_aristas": [list(arista) for arista in dual_aristas],
        "dual_origen": dual_origen,
        "dual_orientaciones_totales": dual_totales,
        "dual_aciclicas_polinomio": dual_aciclicas_polinomio,
        "dual_aciclicas_enumeradas": dual_aciclicas,
        "dual_totalmente_ciclicas_polinomio": dual_totalmente_polinomio,
        "dual_totalmente_ciclicas_enumeradas": dual_totalmente,
        "reciprocidad_planar": bool(reciprocidad_1 and reciprocidad_2),
        "reciprocidad_enumerada": bool(
            reciprocidad_enumerada_1 and reciprocidad_enumerada_2),
    }


def auditar_tutte_orientaciones_aciclicas():
    """H_ZK_68: orientaciones aciclicas, totalmente ciclicas y dualidad."""
    grafos = {nombre: _informe_orientaciones_aciclicas(nombre)
              for nombre in GRAFOS_ORIENTACIONES_ACICLICAS}
    resultado = {
        "metodo": "tutte_orientaciones_aciclicas",
        "campo": "int",
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_invariantes_orientaciones_aciclicas(resultado)
    return resultado


def _comprobar_invariantes_orientaciones_aciclicas(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_ORIENTACIONES_ACICLICAS):
        raise AssertionError("faltan o sobran grafos de orientaciones")
    for nombre, canonico in ORIENTACIONES_ACICLICAS_CANONICAS.items():
        informe = grafos[nombre]
        if informe["aciclicas_polinomio"] != canonico["aciclicas"]:
            raise AssertionError(
                "las orientaciones aciclicas de %s no son canonicas" % nombre)
        if (informe["totalmente_ciclicas_polinomio"]
                != canonico["totalmente_ciclicas"]):
            raise AssertionError(
                "las orientaciones totalmente ciclicas de %s no son "
                "canonicas" % nombre)
        if (informe["dual_aciclicas_polinomio"]
                != canonico["dual_aciclicas"]):
            raise AssertionError(
                "las orientaciones aciclicas del dual de %s no son "
                "canonicas" % nombre)
        if (informe["dual_totalmente_ciclicas_polinomio"]
                != canonico["dual_totalmente_ciclicas"]):
            raise AssertionError(
                "las orientaciones totalmente ciclicas del dual de %s no "
                "son canonicas" % nombre)
    for nombre, informe in grafos.items():
        if not informe["identidad_aciclicas"]:
            raise AssertionError(
                "T_%s(2,0) no coincide con la enumeracion" % nombre)
        if not informe["identidad_totalmente_ciclicas"]:
            raise AssertionError(
                "T_%s(0,2) no coincide con la enumeracion" % nombre)
        if not informe["identidad_estanley"]:
            raise AssertionError(
                "la identidad de Stanley falla en %s" % nombre)
        if not informe["reciprocidad_planar"]:
            raise AssertionError(
                "la reciprocidad planar falla en %s" % nombre)
        if not informe["reciprocidad_enumerada"]:
            raise AssertionError(
                "la reciprocidad enumerada falla en %s" % nombre)
        if informe["aciclicas_enumeradas"] + (
                informe["orientaciones_totales"]
                - informe["aciclicas_enumeradas"]) != (
                    informe["orientaciones_totales"]):
            raise AssertionError(
                "las orientaciones de %s no cubren el espacio" % nombre)
        if (informe["dual_aciclicas_enumeradas"]
                + informe["dual_totalmente_ciclicas_enumeradas"]
                > informe["dual_orientaciones_totales"]):
            raise AssertionError(
                "los conteos del dual de %s exceden 2^|E|" % nombre)
    if grafos["K4"]["aciclicas_polinomio"] != 24:
        raise AssertionError("K4 no tiene 24 orientaciones aciclicas")
    if grafos["K4"]["totalmente_ciclicas_polinomio"] != 24:
        raise AssertionError("K4 no tiene 24 orientaciones totalmente ciclicas")
    if grafos["C3"]["aciclicas_polinomio"] != 6:
        raise AssertionError("C3 no tiene 6 orientaciones aciclicas")
    if grafos["C3"]["totalmente_ciclicas_polinomio"] != 2:
        raise AssertionError("C3 no tiene 2 orientaciones totalmente ciclicas")
    if grafos["C4"]["aciclicas_polinomio"] != 14:
        raise AssertionError("C4 no tiene 14 orientaciones aciclicas")
    if grafos["K13"]["aciclicas_polinomio"] != 8:
        raise AssertionError("K13 no tiene 8 orientaciones aciclicas")
    if grafos["K13"]["totalmente_ciclicas_polinomio"] != 0:
        raise AssertionError("K13 no deberia tener orientaciones ciclicas")
    if grafos["W"]["aciclicas_polinomio"] != 18:
        raise AssertionError("W no tiene 18 orientaciones aciclicas")
    if grafos["W"]["totalmente_ciclicas_polinomio"] != 6:
        raise AssertionError("W no tiene 6 orientaciones totalmente ciclicas")
    if grafos["Pata"]["aciclicas_polinomio"] != 72:
        raise AssertionError("Pata no tiene 72 orientaciones aciclicas")
    if grafos["Pata"]["totalmente_ciclicas_polinomio"] != 0:
        raise AssertionError("Pata no deberia tener orientaciones ciclicas")


def orientaciones_aciclicas(nombre):
    """Informe de orientaciones aciclicas de un grafo canonico."""
    if nombre not in GRAFOS_ORIENTACIONES_ACICLICAS:
        raise KeyError(nombre)
    return _informe_orientaciones_aciclicas(nombre)


# ---------------------------------------------------------------------------
# H_ZK_71: jacobiano de la grafica, forma normal de Smith y colapso modular.
# ---------------------------------------------------------------------------
#
# El jacobiano (grupo critico o grupo de sandpile) de una grafica conexa es
#
#     K(G) = Z^{n-1} / L~ Z^{n-1},
#
# con ``L~`` el laplaciano reducido. Su orden es el numero de arboles
# abarcadores ``tau(G) = T_G(1, 1)`` (teorema de Kirchhoff), y su estructura
# se lee en la forma normal de Smith de ``L~``. Todo se calcula con ``int``:
# el determinante por el algoritmo fraccion-libre de Bareiss y la SNF por
# operaciones enteras de fila y columna.
#
# Sobre un cuerpo ``F_p`` no hay torsion: el conucleo de ``L`` es un espacio
# vectorial y la parte de torsion de ``K(G)`` se anula. El laplaciano puede
# ademas degenerar: ``dim ker L = n - rango_p(L)`` salta por encima del
# numero de componentes ``c(G)`` cuando ``p`` divide los grados. Ese salto es
# el "colapso modular" y explica por que un certificado sobre ``F_p`` no
# prueba la existencia de un flujo entero.

GRAFOS_JACOBIANO = GRAFOS_CICLOS_CORTES_F2

PRIMOS_MODULARES = (2, 3, 5, 7)

JACOBIANO_CANONICOS = {
    "K4": {"factores": [1, 4, 4], "orden": 16,
           "estructura": "Z/4 + Z/4",
           "modulares": {2: 3, 3: 1, 5: 1, 7: 1}},
    "C3": {"factores": [1, 3], "orden": 3,
           "estructura": "Z/3",
           "modulares": {2: 1, 3: 2, 5: 1, 7: 1}},
    "C4": {"factores": [1, 1, 4], "orden": 4,
           "estructura": "Z/4",
           "modulares": {2: 2, 3: 1, 5: 1, 7: 1}},
    "K13": {"factores": [1, 1, 1], "orden": 1,
            "estructura": "trivial",
            "modulares": {2: 1, 3: 1, 5: 1, 7: 1}},
    "W": {"factores": [1, 1, 8], "orden": 8,
          "estructura": "Z/8",
          "modulares": {2: 2, 3: 1, 5: 1, 7: 1}},
    "Pata": {"factores": [1, 1, 1, 3, 3], "orden": 9,
             "estructura": "Z/3 + Z/3",
             "modulares": {2: 1, 3: 3, 5: 1, 7: 1}},
}


def _laplaciano_entero(nodos, aristas):
    """Laplaciano ``L = D - A`` exacto en ``int``."""
    matriz = [[0] * nodos for _ in range(nodos)]
    for u, v in aristas:
        if u == v:
            matriz[u][u] += 2
            continue
        matriz[u][u] += 1
        matriz[v][v] += 1
        matriz[u][v] -= 1
        matriz[v][u] -= 1
    return matriz


def _laplaciano_reducido(nodos, aristas):
    """Laplaciano con la ultima fila y la ultima columna suprimidas."""
    completo = _laplaciano_entero(nodos, aristas)
    return [fila[:-1] for fila in completo[:-1]]


def _determinante_bareiss(matriz):
    """Determinante exacto por el algoritmo fraccion-libre de Bareiss."""
    A = [list(map(int, fila)) for fila in matriz]
    n = len(A)
    if n == 0:
        return 1
    if any(len(fila) != n for fila in A):
        raise AssertionError("el determinante exige una matriz cuadrada")
    signo = 1
    previo = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            cambio = False
            for i in range(k + 1, n):
                if A[i][k]:
                    A[k], A[i] = A[i], A[k]
                    signo = -signo
                    cambio = True
                    break
            if not cambio:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // previo
        previo = A[k][k]
        for i in range(k + 1, n):
            A[i][k] = 0
    return signo * A[n - 1][n - 1]


def _smith_con_transformacion(matriz):
    """SNF exacta: ``(factores, U)`` con ``U A V = diag(factores)``.

    Solo se usan operaciones enteras de fila y columna; ``U`` es la matriz
    unimodular de filas, necesaria para decidir la solubilidad entera de
    ``A x = b``. Los factores salen no negativos y con ``d_i | d_{i+1}``.
    """
    A = [list(map(int, fila)) for fila in matriz]
    filas = len(A)
    columnas = len(A[0]) if A else 0
    U = [[1 if i == j else 0 for j in range(filas)] for i in range(filas)]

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

    def intercambiar_columnas(i, j):
        for fila in A:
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
        factores.append(abs(A[diagonal][diagonal]))
        diagonal += 1
    return factores, U


def _forma_normal_smith(matriz):
    """Factores invariantes de la forma normal de Smith de ``matriz``."""
    return _smith_con_transformacion(matriz)[0]


def _hay_preimagen_entera(matriz, vector):
    """Decide si ``A x = b`` tiene solucion entera usando la SNF."""
    factores, U = _smith_con_transformacion(matriz)
    transformado = [sum(U[i][j] * vector[j] for j in range(len(vector)))
                    for i in range(len(U))]
    for indice, factor in enumerate(factores):
        if factor == 0:
            if transformado[indice] != 0:
                return False
            continue
        if transformado[indice] % factor:
            return False
    for indice in range(len(factores), len(transformado)):
        if transformado[indice] != 0:
            return False
    return True


def _rango_modular(matriz, p):
    """Rango exacto sobre ``F_p`` por eliminacion de Gauss entera."""
    A = [[valor % p for valor in fila] for fila in matriz]
    filas = len(A)
    columnas = len(A[0]) if A else 0
    rango = 0
    for columna in range(columnas):
        pivote = None
        for i in range(rango, filas):
            if A[i][columna]:
                pivote = i
                break
        if pivote is None:
            continue
        A[rango], A[pivote] = A[pivote], A[rango]
        inverso = pow(A[rango][columna], p - 2, p)
        A[rango] = [(valor * inverso) % p for valor in A[rango]]
        for i in range(filas):
            if i != rango and A[i][columna]:
                factor = A[i][columna]
                A[i] = [(a - factor * b) % p
                        for a, b in zip(A[i], A[rango])]
        rango += 1
    return rango


def _estructura_abeliana(factores):
    """Escribe ``[1, 4, 4]`` como ``Z/4 + Z/4``."""
    partes = ["Z/%d" % factor for factor in factores if factor > 1]
    return " + ".join(partes) if partes else "trivial"


def _factorizar_entero(numero):
    """Factorizacion por primos de un entero no negativo."""
    factores = {}
    resto = abs(numero)
    divisor = 2
    while divisor * divisor <= resto:
        while resto % divisor == 0:
            factores[divisor] = factores.get(divisor, 0) + 1
            resto //= divisor
        divisor += 1
    if resto > 1:
        factores[resto] = factores.get(resto, 0) + 1
    return factores


def _informe_jacobiano(nombre):
    grafo = GRAFOS[nombre]
    nodos = grafo["nodos"]
    aristas = [tuple(arista) for arista in grafo["aristas"]]
    componentes = _componentes(nodos, aristas)
    laplaciano = _laplaciano_entero(nodos, aristas)
    reducido = [fila[:-1] for fila in laplaciano[:-1]]
    factores = _forma_normal_smith(reducido)
    orden = 1
    for factor in factores:
        orden *= factor
    kirchhoff = _determinante_bareiss(reducido)
    tutte = int(_evaluar_polinomio(nodos, aristas, 1, 1))
    enumerados = _contar_arboles(nodos, aristas)
    modulares = []
    for p in PRIMOS_MODULARES:
        rango = _rango_modular(laplaciano, p)
        modulares.append({
            "p": p,
            "rango": rango,
            "grados_libertad": nodos - rango,
            "colapso": bool(nodos - rango > componentes),
        })
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": componentes,
        "laplaciano": [list(fila) for fila in laplaciano],
        "traza": sum(laplaciano[i][i] for i in range(nodos)),
        "factores_invariantes": factores,
        "orden_jacobiano": orden,
        "estructura": _estructura_abeliana(factores),
        "arboles_kirchhoff": kirchhoff,
        "arboles_tutte": tutte,
        "arboles_enumerados": enumerados,
        "triple_identidad": bool(orden == kirchhoff == tutte == enumerados),
        "rango_racional": nodos - componentes,
        "grados_libertad_racionales": componentes,
        "modulares": modulares,
        "primos_criticos": sorted(_factorizar_entero(orden)),
        "torsion_nula": bool(orden == 1),
        "colapso_modular": any(entrada["colapso"] for entrada in modulares),
    }


def auditar_tutte_jacobiano_grafica():
    """H_ZK_71: jacobiano, SNF, Kirchhoff y colapso modular."""
    grafos = {nombre: _informe_jacobiano(nombre)
              for nombre in GRAFOS_JACOBIANO}
    resultado = {
        "metodo": "tutte_jacobiano_grafica",
        "campo": "int",
        "primos_modulares": list(PRIMOS_MODULARES),
        "grafos": grafos,
        "verificado": True,
    }
    _comprobar_invariantes_jacobiano(resultado)
    return resultado


def _comprobar_invariantes_jacobiano(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_JACOBIANO):
        raise AssertionError("faltan o sobran grafos del jacobiano")
    for nombre, canonico in JACOBIANO_CANONICOS.items():
        informe = grafos[nombre]
        if informe["factores_invariantes"] != canonico["factores"]:
            raise AssertionError(
                "los factores invariantes de %s no son canonicos" % nombre)
        if informe["orden_jacobiano"] != canonico["orden"]:
            raise AssertionError(
                "el orden del jacobiano de %s no es canonico" % nombre)
        if informe["estructura"] != canonico["estructura"]:
            raise AssertionError(
                "la estructura de %s no es canonica" % nombre)
        for entrada in informe["modulares"]:
            esperado = canonico["modulares"][entrada["p"]]
            if entrada["grados_libertad"] != esperado:
                raise AssertionError(
                    "los grados de libertad modulares de %s en p=%d no son "
                    "canonicos" % (nombre, entrada["p"]))
    for nombre, informe in grafos.items():
        if not informe["triple_identidad"]:
            raise AssertionError(
                "SNF, Kirchhoff, Tutte y enumeracion no coinciden en %s"
                % nombre)
        if informe["traza"] != 2 * len(informe["aristas"]):
            raise AssertionError(
                "la traza del laplaciano de %s no vale 2|E|" % nombre)
        if sum(sum(fila) for fila in informe["laplaciano"]) != 0:
            raise AssertionError(
                "las filas del laplaciano de %s no suman cero" % nombre)
        if not all(informe["laplaciano"][i][i] >= 0
                   for i in range(informe["nodos"])):
            raise AssertionError(
                "la diagonal del laplaciano de %s es negativa" % nombre)
        if (informe["rango_racional"] + informe["grados_libertad_racionales"]
                != informe["nodos"]):
            raise AssertionError(
                "rango y grados de libertad no suman |V| en %s" % nombre)
        if len(informe["factores_invariantes"]) != (
                informe["rango_racional"]):
            raise AssertionError(
                "el numero de factores de %s no es el rango" % nombre)
        for anterior, siguiente in zip(informe["factores_invariantes"],
                                      informe["factores_invariantes"][1:]):
            if siguiente % anterior:
                raise AssertionError(
                    "los factores de %s no se dividen en cadena" % nombre)
        for entrada in informe["modulares"]:
            if entrada["grados_libertad"] < (
                    informe["grados_libertad_racionales"]):
                raise AssertionError(
                    "la nulidad modular de %s no domina a c(G)" % nombre)
            if entrada["colapso"] != (entrada["grados_libertad"]
                                      > informe["grados_libertad_racionales"]):
                raise AssertionError(
                    "la marca de colapso de %s no coincide" % nombre)
    if grafos["K4"]["orden_jacobiano"] != 16:
        raise AssertionError("el jacobiano de K4 no tiene orden 16")
    if grafos["C3"]["orden_jacobiano"] != 3:
        raise AssertionError("el jacobiano de C3 no tiene orden 3")
    if grafos["Pata"]["orden_jacobiano"] != 9:
        raise AssertionError("el jacobiano de Pata no tiene orden 9")
    if not grafos["K13"]["torsion_nula"]:
        raise AssertionError("K13 deberia tener jacobiano trivial")
    if not grafos["K4"]["colapso_modular"]:
        raise AssertionError("K4 deberia colapsar en algun primo")
    if grafos["K13"]["colapso_modular"]:
        raise AssertionError("K13 no deberia colapsar en ningun primo")
    if _hay_preimagen_entera(
            grafos["K4"]["laplaciano"], [1, -1, 0, 0]):
        raise AssertionError("K4 no deberia admitir preimagen entera de e0-e1")
    if not _hay_preimagen_entera(
            grafos["K4"]["laplaciano"], [3, -1, -1, -1]):
        raise AssertionError("K4 deberia admitir preimagen entera de L e0")


def jacobiano_grafica(nombre):
    """Informe del jacobiano de un grafo canonico."""
    if nombre not in GRAFOS_JACOBIANO:
        raise KeyError(nombre)
    return _informe_jacobiano(nombre)


# ---------------------------------------------------------------------------
# H_ZK_73: geometria sagrada de los cinco solidos platonicos y sus duales.
# ---------------------------------------------------------------------------
#
# Los cinco solidos platonicos son las unicas graficas 3-conexas planas con
# caras regulares identicas, y su combinatoria cumple ``V - E + F = 2``. Sus
# duales son el propio tetraedro (autodual), el cubo<->octaedro y el
# dodecaedro<->icosaedro. La dualidad plana de Whitney da ``T_G(1,1) =
# T_{G*}(1,1)``, de modo que cada pareja dual comparte su numero de arboles
# abarcadores, y la reciprocidad ``T_G(2,0) = T_{G*}(0,2)`` cuando el
# tamano permite enumerar las ``2^{|E|}`` orientaciones.

ARISTAS_TETRAEDRO = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

ARISTAS_CUBO = [(0, 1), (1, 2), (2, 3), (3, 0),
                (4, 5), (5, 6), (6, 7), (7, 4),
                (0, 4), (1, 5), (2, 6), (3, 7)]

ARISTAS_OCTAEDRO = [(0, 2), (0, 3), (0, 4), (0, 5),
                    (1, 2), (1, 3), (1, 4), (1, 5),
                    (2, 4), (4, 3), (3, 5), (5, 2)]

ARISTAS_DODECAEDRO = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
                      (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
                      (5, 10), (5, 14), (6, 10), (6, 11),
                      (7, 11), (7, 12), (8, 12), (8, 13),
                      (9, 13), (9, 14),
                      (10, 15), (11, 16), (12, 17), (13, 18), (14, 19),
                      (15, 16), (16, 17), (17, 18), (18, 19), (19, 15)]

ARISTAS_ICOSAEDRO = [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
                     (1, 7), (1, 8), (1, 9), (1, 10), (1, 11),
                     (2, 3), (3, 4), (4, 5), (5, 6), (6, 2),
                     (7, 8), (8, 9), (9, 10), (10, 11), (11, 7),
                     (2, 7), (2, 8), (3, 8), (3, 9), (4, 9),
                     (4, 10), (5, 10), (5, 11), (6, 11), (6, 7)]

GRAFOS_PLATONICOS = {
    "Tetraedro": {"nodos": 4, "aristas": ARISTAS_TETRAEDRO, "caras": 4},
    "Cubo": {"nodos": 8, "aristas": ARISTAS_CUBO, "caras": 6},
    "Octaedro": {"nodos": 6, "aristas": ARISTAS_OCTAEDRO, "caras": 8},
    "Dodecaedro": {"nodos": 20, "aristas": ARISTAS_DODECAEDRO,
                   "caras": 12},
    "Icosaedro": {"nodos": 12, "aristas": ARISTAS_ICOSAEDRO, "caras": 20},
}

DUALES_PLATONICOS = (("Tetraedro", "Tetraedro"),
                     ("Cubo", "Octaedro"),
                     ("Dodecaedro", "Icosaedro"))

PLATONICOS_CANONICOS = {
    "Tetraedro": {"aristas": 6, "arboles": 16, "aciclicas": 24,
                  "totalmente_ciclicas": 24, "autodual": True},
    "Cubo": {"aristas": 12, "arboles": 384, "aciclicas": 1862,
             "totalmente_ciclicas": 426, "autodual": False},
    "Octaedro": {"aristas": 12, "arboles": 384, "aciclicas": 426,
                 "totalmente_ciclicas": 1862, "autodual": False},
    "Dodecaedro": {"aristas": 30, "arboles": 5184000, "aciclicas": None,
                   "totalmente_ciclicas": None, "autodual": False},
    "Icosaedro": {"aristas": 30, "arboles": 5184000, "aciclicas": None,
                  "totalmente_ciclicas": None, "autodual": False},
}

LIMITE_ENUMERACION_PLATONICA = 12


def _informe_platonico(nombre):
    grafo = GRAFOS_PLATONICOS[nombre]
    nodos = grafo["nodos"]
    aristas = [tuple(arista) for arista in grafo["aristas"]]
    caras = grafo["caras"]
    reducido = _laplaciano_reducido(nodos, aristas)
    arboles = _determinante_bareiss(reducido)
    verificable = len(aristas) <= LIMITE_ENUMERACION_PLATONICA
    informe = {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "n_aristas": len(aristas),
        "caras": caras,
        "euler": nodos - len(aristas) + caras,
        "componentes": _componentes(nodos, aristas),
        "arboles_kirchhoff": arboles,
        "enumeracion_completa": verificable,
        "tutte_uno_uno": None,
        "aciclicas_polinomio": None,
        "aciclicas_enumeradas": None,
        "totalmente_ciclicas_polinomio": None,
        "totalmente_ciclicas_enumeradas": None,
        "cromatico_menos1": None,
        "identidad_estanley": None,
        "identidad_aciclicas": None,
        "identidad_totalmente_ciclicas": None,
        "autodual": None,
        "polinomio": None,
    }
    if verificable:
        polinomio = _tutte(nodos, aristas)
        aciclicas, totalmente, _ = _enumerar_orientaciones(nodos, aristas)
        cromatico = _cromatico(nodos, aristas)
        cromatico_menos1 = sum(coeficiente * ((-1) ** exponente)
                               for exponente, coeficiente in cromatico.items())
        signo = -1 if nodos % 2 else 1
        aciclicas_polinomio = int(_evaluar(polinomio, 2, 0))
        totalmente_polinomio = int(_evaluar(polinomio, 0, 2))
        informe.update({
            "tutte_uno_uno": int(_evaluar(polinomio, 1, 1)),
            "aciclicas_polinomio": aciclicas_polinomio,
            "aciclicas_enumeradas": aciclicas,
            "totalmente_ciclicas_polinomio": totalmente_polinomio,
            "totalmente_ciclicas_enumeradas": totalmente,
            "cromatico_menos1": cromatico_menos1,
            "identidad_estanley": bool(
                aciclicas_polinomio == signo * cromatico_menos1),
            "identidad_aciclicas": bool(aciclicas_polinomio == aciclicas),
            "identidad_totalmente_ciclicas": bool(
                totalmente_polinomio == totalmente),
            "autodual": bool(
                polinomio == {(j, i): coeficiente
                              for (i, j), coeficiente
                              in polinomio.items()}),
            "polinomio": _serializar(polinomio),
        })
    return informe


def auditar_tutte_platonicos():
    """H_ZK_73: los cinco solidos platonicos, duales y arboles."""
    grafos = {nombre: _informe_platonico(nombre)
              for nombre in GRAFOS_PLATONICOS}
    pares = []
    for izquierda, derecha in DUALES_PLATONICOS:
        informe_izquierda = grafos[izquierda]
        informe_derecha = grafos[derecha]
        arboles_iguales = (informe_izquierda["arboles_kirchhoff"]
                           == informe_derecha["arboles_kirchhoff"])
        reciprocidad = None
        reciprocidad_enumerada = None
        if (informe_izquierda["enumeracion_completa"]
                and informe_derecha["enumeracion_completa"]):
            reciprocidad = bool(
                informe_izquierda["aciclicas_polinomio"]
                == informe_derecha["totalmente_ciclicas_polinomio"]
                and informe_izquierda["totalmente_ciclicas_polinomio"]
                == informe_derecha["aciclicas_polinomio"])
            reciprocidad_enumerada = bool(
                informe_izquierda["aciclicas_enumeradas"]
                == informe_derecha["totalmente_ciclicas_enumeradas"]
                and informe_izquierda["totalmente_ciclicas_enumeradas"]
                == informe_derecha["aciclicas_enumeradas"])
        pares.append({
            "izquierda": izquierda,
            "derecha": derecha,
            "autodual": bool(izquierda == derecha),
            "arboles_iguales": bool(arboles_iguales),
            "arboles": informe_izquierda["arboles_kirchhoff"],
            "reciprocidad": reciprocidad,
            "reciprocidad_enumerada": reciprocidad_enumerada,
        })
    resultado = {
        "metodo": "tutte_platonicos",
        "campo": "int",
        "grafos": grafos,
        "pares_duales": pares,
        "verificado": True,
    }
    _comprobar_invariantes_platonicos(resultado)
    return resultado


def _comprobar_invariantes_platonicos(resultado):
    grafos = resultado["grafos"]
    if set(grafos) != set(GRAFOS_PLATONICOS):
        raise AssertionError("faltan o sobran solidos platonicos")
    for nombre, canonico in PLATONICOS_CANONICOS.items():
        informe = grafos[nombre]
        if informe["n_aristas"] != canonico["aristas"]:
            raise AssertionError(
                "el numero de aristas de %s no es canonico" % nombre)
        if informe["arboles_kirchhoff"] != canonico["arboles"]:
            raise AssertionError(
                "el numero de arboles de %s no es canonico" % nombre)
        if canonico["aciclicas"] is None:
            if informe["enumeracion_completa"]:
                raise AssertionError(
                    "%s deberia quedar fuera de la enumeracion" % nombre)
            continue
        if not informe["enumeracion_completa"]:
            raise AssertionError(
                "%s deberia entrar en la enumeracion" % nombre)
        if informe["aciclicas_polinomio"] != canonico["aciclicas"]:
            raise AssertionError(
                "las orientaciones aciclicas de %s no son canonicas"
                % nombre)
        if (informe["totalmente_ciclicas_polinomio"]
                != canonico["totalmente_ciclicas"]):
            raise AssertionError(
                "las orientaciones totalmente ciclicas de %s no son "
                "canonicas" % nombre)
        if canonico["autodual"] and not informe["autodual"]:
            raise AssertionError("el polinomio de %s deberia ser simetrico"
                                 % nombre)
    for nombre, informe in grafos.items():
        if informe["euler"] != 2:
            raise AssertionError(
                "la caracteristica de Euler de %s no vale 2" % nombre)
        if informe["componentes"] != 1:
            raise AssertionError("%s no es conexo" % nombre)
        if informe["autodual"] is True and nombre != "Tetraedro":
            raise AssertionError(
                "solo el tetraedro deberia ser autodual, no %s" % nombre)
        if informe["enumeracion_completa"]:
            if informe["tutte_uno_uno"] != informe["arboles_kirchhoff"]:
                raise AssertionError(
                    "T(1,1) de %s no coincide con Kirchhoff" % nombre)
            if not informe["identidad_estanley"]:
                raise AssertionError(
                    "la identidad de Stanley falla en %s" % nombre)
            if not informe["identidad_aciclicas"]:
                raise AssertionError(
                    "T(2,0) de %s no coincide con la enumeracion" % nombre)
            if not informe["identidad_totalmente_ciclicas"]:
                raise AssertionError(
                    "T(0,2) de %s no coincide con la enumeracion" % nombre)
            if not informe["polinomio"]:
                raise AssertionError("%s no publica su polinomio" % nombre)
    for par in resultado["pares_duales"]:
        if not par["arboles_iguales"]:
            raise AssertionError(
                "la pareja %s/%s no comparte arboles"
                % (par["izquierda"], par["derecha"]))
        if par["reciprocidad"] is not None and not par["reciprocidad"]:
            raise AssertionError(
                "la reciprocidad plana falla en %s/%s"
                % (par["izquierda"], par["derecha"]))
        if (par["reciprocidad_enumerada"] is not None
                and not par["reciprocidad_enumerada"]):
            raise AssertionError(
                "la reciprocidad enumerada falla en %s/%s"
                % (par["izquierda"], par["derecha"]))
    if grafos["Tetraedro"]["aciclicas_polinomio"] != 24:
        raise AssertionError("el tetraedro no tiene 24 orientaciones aciclicas")
    if grafos["Cubo"]["arboles_kirchhoff"] != 384:
        raise AssertionError("el cubo no tiene 384 arboles")
    if grafos["Dodecaedro"]["arboles_kirchhoff"] != 5184000:
        raise AssertionError("el dodecaedro no tiene 5184000 arboles")
    if not grafos["Tetraedro"]["autodual"]:
        raise AssertionError("el tetraedro deberia ser autodual")


def platonico(nombre):
    """Informe de un solido platonico canonico."""
    if nombre not in GRAFOS_PLATONICOS:
        raise KeyError(nombre)
    return _informe_platonico(nombre)
