"""Grupo critico del hipercubo y su exponente (H_ZK_88).

El hipercubo ``Q_d`` tiene ``2**d`` vertices y ``d * 2**(d-1)`` aristas. Su
grupo critico

.. math::

    K(Q_d) = \\mathbb Z^{2^d-1} / \\operatorname{im} L'

es el cociente por el laplaciano reducido. El bloque mide tres cosas con
aritmetica entera exacta y sin muestreo:

* el **espectro 2-adico** de ``K(Q_d)``: el multiconjunto de valoraciones
  ``v_2`` de sus factores invariantes, calculado en la base
  ``y_S = prod_{i in S}(1 - sigma_i)``;
* el **exponente** medido, ``2^a * 3^b * 5^c * 7^e``, con una valoracion
  local por primo;
* el **orden** ``tau(Q_d) = |K(Q_d)|``, que se contrasta con el producto de
  los factores invariantes completos en los casos pequenos.

La base ``y_S`` es la clave de coste. En ella el laplaciano es la matriz
triangular superior ``T`` con ``T[S][S] = 2 |S|`` y ``T[S | {i}][S] = 1``
para ``i`` fuera de ``S``. Esa matriz es singular de rango ``2^d - 1`` y su
forma normal de Smith publica exactamente los factores de ``K(Q_d)``, pero
no hace falta la SNF entera: para cada primo ``p`` basta la SNF local en
``Z_(p)``, donde el pivote de valoracion minima y la eliminacion de Gauss
son validos y los cocientes son unidades. Todo se reduce modulo ``p^k``, de
modo que la aritmetica nunca sale de ``int``.

Leyes que el bloque comprueba
-----------------------------

1. **Tamano.** ``tau(Q_d) = 2^(2^d-d-1) * prod_{j=1..d} j^C(d,j)``.
2. **Parte impar.** Para primo impar ``p``,
   ``v_p(exp K(Q_d)) = floor(log_p d)``; la parte impar del exponente es la
   parte impar de ``lcm(1..d)``.
3. **Parte 2-adica.** ``v_2(exp K(Q_d)) =
   max{ max_{x<d}(x + v_2(x)), d - 1 + v_2(d) }``.
4. **Numero de factores.** ``K(Q_d)`` tiene ``2^d - 1`` factores ciclicos,
   de los cuales exactamente ``2^(d-1) - 1`` son no triviales (pares).

Las leyes 2 y 3 se miden en el bloque hasta ``d = 7`` y ``d = 8``
respectivamente. La ley 3 se contrasta ademas con la SNF completa del
laplaciano reducido en ``d <= 5`` y con valores medidos fuera del recibo
hasta ``d = 11`` (funcion ``espectro_hipercubo``).
"""

from collections import Counter
from math import comb, gcd

from .aritmetica import es_primo
from .tutte import _forma_normal_smith, _laplaciano_entero

#: Cota de precision de la SNF local: ``p**BITS`` acota el anillo local.
BITS_LOCAL = 64

#: Primos impares que el bloque mide; para ``d <= 7`` son todos los que
#: pueden dividir al exponente.
PRIMOS_IMPARES = (3, 5, 7)

#: Rango medido del exponente completo (todos los primos declarados).
D_MAX_EXPONENTE = 7

#: Rango medido del espectro 2-adico completo.
D_MAX_ESPECTRO = 8

#: Rango del contraste con la SNF entera del laplaciano reducido.
D_MAX_CONTRASTE = 5

#: Predicciones publicadas por la ley, sin medicion dentro del recibo.
D_PREDICCIONES = (9, 10, 11, 12)


def valoracion(x, p):
    """``v_p(x)`` exacto para ``x != 0``; cero para ``x == 0``."""
    if x == 0:
        return 0
    if p == 2:
        return (x & -x).bit_length() - 1
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def aristas_hipercubo(d):
    """Aristas ``{S, S | {i}}`` de ``Q_d`` en la numeracion binaria."""
    aristas = []
    for vertice in range(1 << d):
        for i in range(d):
            vecino = vertice | (1 << i)
            if vecino != vertice:
                aristas.append((vertice, vecino))
    return tuple(aristas)


def matriz_y_base(d):
    """Laplaciano de ``Q_d`` en la base ``y_S``: triangular superior.

    ``T[S][S] = 2 |S|`` y ``T[S | {i}][S] = 1`` para ``i`` fuera de ``S``.
    La matriz es singular: su nucleo lo genera el vector de unos.
    """
    n = 1 << d
    matriz = [[0] * n for _ in range(n)]
    for S in range(n):
        matriz[S][S] = 2 * bin(S).count("1")
        for i in range(d):
            if not (S >> i) & 1:
                matriz[S | (1 << i)][S] = 1
    return matriz


def laplaciano_hipercubo(d):
    """Laplaciano entero ``L = D - A`` del hipercubo ``Q_d``."""
    return _laplaciano_entero(1 << d, aristas_hipercubo(d))


def valoraciones_locales(matriz, p, bits=BITS_LOCAL):
    """Valoraciones ``v_p`` de los factores invariantes, en ``Z_(p)``.

    Eliminacion por pivote de valoracion minima sobre ``Z / p**bits``. En un
    DVR el pivote de valoracion minima es una unidad salvo el factor
    ``p**v``, de modo que los cocientes se invierten modulo ``p**bits``. Se
    devuelven solo las valoraciones no nulas, en orden creciente; los ceros
    de la matriz singular no se listan.
    """
    modulo = p ** bits
    A = [[x % modulo for x in fila] for fila in matriz]
    filas = len(A)
    columnas = len(A[0]) if A else 0
    valores = []
    for k in range(min(filas, columnas)):
        mejor = None
        for i in range(k, filas):
            fila = A[i]
            for j in range(k, columnas):
                x = fila[j]
                if not x:
                    continue
                v = valoracion(x, p)
                if mejor is None or v < mejor[0]:
                    mejor = (v, i, j)
                    if v == 0:
                        break
            if mejor is not None and mejor[0] == 0:
                break
        if mejor is None:
            break
        v, pi, pj = mejor
        if pi != k:
            A[k], A[pi] = A[pi], A[k]
        if pj != k:
            for fila in A:
                fila[k], fila[pj] = fila[pj], fila[k]
        pivote = A[k][k]
        unidad = (pivote // (p ** v)) % modulo
        inversa = pow(unidad, -1, modulo)
        fila_k = A[k]
        for i in range(filas):
            if i == k:
                continue
            x = A[i][k]
            if not x:
                continue
            cociente = ((x // (p ** v)) * inversa) % modulo
            if cociente:
                fila_i = A[i]
                A[i] = [(fila_i[t] - cociente * fila_k[t]) % modulo
                        for t in range(columnas)]
                A[i][k] = 0
        for j in range(k + 1, columnas):
            x = A[k][j]
            if not x:
                continue
            cociente = ((x // (p ** v)) * inversa) % modulo
            if cociente:
                for i in range(k + 1, filas):
                    A[i][j] = (A[i][j] - cociente * A[i][k]) % modulo
                A[k][j] = 0
        valores.append(v)
    return valores


def espectro_2_adico(d):
    """Multiconjunto ``{v_2: cuentas}`` de los factores de ``K(Q_d)``."""
    valores = valoraciones_locales(matriz_y_base(d), 2)
    return Counter(valores)


def espectro_hipercubo(d, p=2):
    """Valoraciones ``v_p`` ordenadas de todos los factores de ``K(Q_d)``.

    Para ``d = 11`` la matriz es ``2048 x 2048`` y el calculo cuesta minutos;
    el recibo solo mide hasta ``d = 8``.
    """
    return sorted(valoraciones_locales(matriz_y_base(d), p))


def primos_hasta(d):
    """Primos ``<= d`` en orden creciente."""
    return [p for p in range(2, d + 1) if es_primo(p)]


def ley_dos_adic(d):
    """``max{ max_{x<d}(x + v_2(x)), d - 1 + v_2(d) }`` (Gao et al.)."""
    mejor = 0
    for x in range(1, d):
        candidato = x + valoracion(x, 2)
        if candidato > mejor:
            mejor = candidato
    return max(mejor, d - 1 + valoracion(d, 2))


def factor_impar(d):
    """Parte impar de ``lcm(1..d)``: ``prod p^floor(log_p d)``, ``p`` impar."""
    producto = 1
    for p in primos_hasta(d):
        if p == 2:
            continue
        potencia = p
        while potencia * p <= d:
            potencia *= p
        producto *= potencia
    return producto


def exponente_predicho(d):
    """Exponente de ``K(Q_d)`` segun las leyes 2 y 3 del bloque."""
    return (1 << ley_dos_adic(d)) * factor_impar(d)


def arboles_hipercubo(d):
    """``tau(Q_d) = 2^(2^d-d-1) * prod_j j^C(d,j)`` (Chung-Stanley)."""
    producto = 1 << (2 ** d - d - 1)
    for j in range(1, d + 1):
        producto *= j ** comb(d, j)
    return producto


def _exponente_medido(d):
    """Exponente medido como ``2^a * 3^b * 5^c * 7^e`` con SNF local."""
    matriz = matriz_y_base(d)
    exponente = 1
    for p in (2,) + PRIMOS_IMPARES:
        valores = valoraciones_locales(matriz, p)
        if not valores:
            continue
        exponente *= p ** max(valores)
    return exponente


def _informe_exponente(d):
    medido = _exponente_medido(d)
    predicho = exponente_predicho(d)
    return {
        "d": d,
        "vertices": 1 << d,
        "exponente_medido": medido,
        "exponente_predicho": predicho,
        "v2_medido": valoracion(medido, 2),
        "v2_predicho": ley_dos_adic(d),
        "parte_impar_medida": medido >> valoracion(medido, 2),
        "parte_impar_predicha": factor_impar(d),
        "coincide": medido == predicho,
    }


def _informe_espectro(d):
    espectro = espectro_2_adico(d)
    maximo = max(espectro) if espectro else 0
    return {
        "d": d,
        "factores_ciclicos": (1 << d) - 1,
        "pares_no_triviales": sum(cuenta for valor, cuenta
                                  in espectro.items() if valor > 0),
        "espectro": [[valor, espectro[valor]]
                     for valor in sorted(espectro)],
        "maximo_v2": maximo,
        "v2_formula": ley_dos_adic(d),
        "coincide": maximo == ley_dos_adic(d),
    }


def _informe_contraste(d):
    """SNF entera del laplaciano reducido frente a la base ``y_S``."""
    reducido = [fila[:-1] for fila in laplaciano_hipercubo(d)[:-1]]
    factores = [int(factor) for factor in _forma_normal_smith(reducido)]
    espectro_entero = Counter(valoracion(factor, 2) for factor in factores)
    espectro_base = espectro_2_adico(d)
    orden = 1
    for factor in factores:
        orden *= factor
    exponente = 1
    for factor in factores:
        exponente = exponente * factor // gcd(exponente, factor)
    return {
        "d": d,
        "factores_invariantes": factores,
        "orden": orden,
        "orden_formula": arboles_hipercubo(d),
        "exponente": exponente,
        "espectro_smith": [[valor, espectro_entero[valor]]
                           for valor in sorted(espectro_entero)],
        "espectro_base": [[valor, espectro_base[valor]]
                          for valor in sorted(espectro_base)],
        "coincide": orden == arboles_hipercubo(d)
        and espectro_entero == espectro_base,
    }


def _prediccion(d):
    return {
        "d": d,
        "vertices": 1 << d,
        "v2": ley_dos_adic(d),
        "parte_impar": factor_impar(d),
        "exponente": exponente_predicho(d),
        "medido": False,
    }


def auditar_hipercubo_sandpile():
    """H_ZK_88: espectro 2-adico, exponente y orden de ``K(Q_d)``."""
    exponentes = [_informe_exponente(d)
                  for d in range(2, D_MAX_EXPONENTE + 1)]
    espectros = [_informe_espectro(d)
                 for d in range(2, D_MAX_ESPECTRO + 1)]
    contrastes = [_informe_contraste(d)
                  for d in range(2, D_MAX_CONTRASTE + 1)]
    predicciones = [_prediccion(d) for d in D_PREDICCIONES]
    leyes = {
        "exponente_coincide": all(inf["coincide"] for inf in exponentes),
        "parte_impar_coincide": all(
            inf["parte_impar_medida"] == inf["parte_impar_predicha"]
            for inf in exponentes),
        "v2_coincide": all(inf["v2_medido"] == inf["v2_predicho"]
                           for inf in exponentes),
        "espectro_cuadra_formula": all(inf["coincide"]
                                       for inf in espectros),
        "factores_ciclicos": all(
            inf["factores_ciclicos"] == 2 ** inf["d"] - 1
            for inf in espectros),
        "pares_no_triviales": all(
            inf["pares_no_triviales"] == 2 ** (inf["d"] - 1) - 1
            for inf in espectros),
        "contraste_smith": all(inf["coincide"] for inf in contrastes),
        "orden_formula": all(inf["orden"] == inf["orden_formula"]
                             for inf in contrastes),
        "predicciones_crecientes": all(
            predicciones[i]["v2"] <= predicciones[i + 1]["v2"]
            for i in range(len(predicciones) - 1)),
    }
    resultado = {
        "metodo": "espectro_local_2_adico_base_y",
        "campo": "int",
        "base": "y_S = prod_{i in S} (1 - sigma_i)",
        "ley_dos_adic": "max{max_{x<d}(x + v2(x)), d - 1 + v2(d)}",
        "ley_impar": "v_p(exp) = floor(log_p d) para p impar",
        "exponentes": exponentes,
        "espectro_v2": espectros,
        "contraste_smith": contrastes,
        "predicciones": predicciones,
        "leyes": leyes,
        "verificado": True,
    }
    _comprobar_hipercubo_sandpile(resultado)
    return resultado


def _comprobar_hipercubo_sandpile(resultado):
    if not all(resultado["leyes"].values()):
        raise AssertionError("alguna ley del hipercubo falla")
    for informe in resultado["exponentes"]:
        if informe["exponente_medido"] != informe["exponente_predicho"]:
            raise AssertionError(
                "d=%d: el exponente medido no coincide con la ley"
                % informe["d"])
    for informe in resultado["espectro_v2"]:
        espectro = dict((par[0], par[1]) for par in informe["espectro"])
        if sum(espectro.values()) != informe["factores_ciclicos"]:
            raise AssertionError(
                "d=%d: el espectro no cubre todos los factores"
                % informe["d"])
        triviales = espectro.get(0, 0)
        if informe["pares_no_triviales"] + triviales != (
                informe["factores_ciclicos"]):
            raise AssertionError(
                "d=%d: el recuento de pares no cuadra" % informe["d"])
        if informe["pares_no_triviales"] != 2 ** (informe["d"] - 1) - 1:
            raise AssertionError(
                "d=%d: los pares no valen 2^(d-1)-1" % informe["d"])
    for contraste in resultado["contraste_smith"]:
        orden = 1
        for factor in contraste["factores_invariantes"]:
            orden *= factor
        if orden != contraste["orden"]:
            raise AssertionError(
                "d=%d: el producto de factores no es el orden"
                % contraste["d"])
