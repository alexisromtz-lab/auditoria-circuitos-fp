"""Texto del verificador autonomo emitido junto al recibo.

El verificador no importa ``auditoria_fp``: reimplementa las comprobaciones
con la biblioteca estandar para que el recibo sea auditable por separado.
"""

TEXTO_VERIFICADOR_CIRCUITO = r'''#!/usr/bin/env python3
"""Verificador autonomo de RECIBO_CIRCUITO_FP.json.

No importa auditoria_fp ni ningun modulo del proyecto. Solo stdlib.
Uso: python3 -B verificar_circuito_autonomo.py [ruta_del_recibo]
"""

import hashlib
import itertools
import json
import os
import sys
from fractions import Fraction

HEX = "0123456789abcdef"
LIMITE_ENUMERACION = 200000


def json_canonico(obj):
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def sha256_texto(texto):
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def sha256_canonico(obj):
    base = {k: v for k, v in obj.items() if k != "sha256"}
    return sha256_texto(json_canonico(base))


def es_hex64(valor):
    return (isinstance(valor, str) and len(valor) == 64
            and all(c in HEX for c in valor))


def problemas_tipos(obj, ruta="recibo"):
    fallos = []
    if isinstance(obj, bool) or isinstance(obj, int) or isinstance(obj, str) or obj is None:
        return fallos
    if isinstance(obj, float):
        fallos.append("%s: hay un float" % ruta)
        return fallos
    if isinstance(obj, list):
        for i, valor in enumerate(obj):
            fallos.extend(problemas_tipos(valor, "%s[%d]" % (ruta, i)))
        return fallos
    if isinstance(obj, dict):
        for clave, valor in obj.items():
            if not isinstance(clave, str):
                fallos.append("%s: clave no textual" % ruta)
            fallos.extend(problemas_tipos(valor, "%s.%s" % (ruta, clave)))
        return fallos
    fallos.append("%s: tipo no admitido" % ruta)
    return fallos


def es_primo(n):
    if n < 2:
        return False
    for base in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == base:
            return True
        if n % base == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for base in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(base, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def inv_mod(a, p):
    a %= p
    if a == 0:
        raise ValueError("cero no invertible")
    r0, r1 = p, a
    s0, s1 = 0, 1
    while r1:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if r0 != 1:
        raise ValueError("no invertible")
    return s0 % p


def rref(matriz, p):
    A = [[x % p for x in fila] for fila in matriz]
    m = len(A)
    n = len(A[0]) if m else 0
    pivotes = []
    fila = 0
    for col in range(n):
        piv = None
        for i in range(fila, m):
            if A[i][col]:
                piv = i
                break
        if piv is None:
            continue
        A[fila], A[piv] = A[piv], A[fila]
        inver = inv_mod(A[fila][col], p)
        A[fila] = [(x * inver) % p for x in A[fila]]
        for i in range(m):
            if i != fila and A[i][col]:
                factor = A[i][col]
                A[i] = [(x - factor * y) % p for x, y in zip(A[i], A[fila])]
        pivotes.append(col)
        fila += 1
        if fila == m:
            break
    return A, pivotes


def resolver(A, b, p):
    m = len(A)
    n = len(A[0]) if m else 0
    if len(b) != m:
        raise ValueError("dimensiones incompatibles")
    M = [[x % p for x in fila] + [b[i] % p] for i, fila in enumerate(A)]
    R, pivotes = rref(M, p)
    if n in pivotes:
        return None
    x = [0] * n
    for i, col in enumerate(pivotes):
        x[col] = R[i][n]
    libres = [j for j in range(n) if j not in pivotes]
    base = []
    for j in libres:
        v = [0] * n
        v[j] = 1
        for i, col in enumerate(pivotes):
            v[col] = (-R[i][j]) % p
        base.append(v)
    return x, base


def producto_punto(a, b, p):
    return sum(x * y for x, y in zip(a, b)) % p


def evaluar_restriccion(r, w, p):
    a = producto_punto(r["A"], w, p)
    b = producto_punto(r["B"], w, p)
    c = producto_punto(r["C"], w, p)
    return (a * b - c) % p


def es_valido(circuito, w):
    p = circuito["p"]
    return all(evaluar_restriccion(r, w, p) == 0
               for r in circuito["restricciones"])


def publico(circuito, w):
    return list(w[:circuito["n_pub"]])


def validar_circuito(circuito, etiqueta, fallos):
    if not isinstance(circuito, dict):
        fallos.append("%s: circuito no es objeto" % etiqueta)
        return False
    for campo in ("p", "n_vars", "n_pub", "restricciones", "witness"):
        if campo not in circuito:
            fallos.append("%s: falta %s" % (etiqueta, campo))
            return False
    p, n, n_pub = circuito["p"], circuito["n_vars"], circuito["n_pub"]
    if not all(type(x) is int for x in (p, n, n_pub)):
        fallos.append("%s: p/n_vars/n_pub deben ser enteros" % etiqueta)
        return False
    if not es_primo(p) or n < 1 or not (1 <= n_pub <= n):
        fallos.append("%s: p no es primo o dimensiones invalidas" % etiqueta)
        return False
    w = circuito["witness"]
    if not isinstance(w, list) or len(w) != n or not all(type(x) is int for x in w):
        fallos.append("%s: witness invalido" % etiqueta)
        return False
    if any(x < 0 or x >= p for x in w):
        fallos.append("%s: witness fuera de F_p" % etiqueta)
        return False
    if w[0] % p != 1:
        fallos.append("%s: la variable constante no vale 1" % etiqueta)
        return False
    for k, r in enumerate(circuito["restricciones"]):
        if not isinstance(r, dict):
            fallos.append("%s: restriccion %d no es objeto" % (etiqueta, k))
            return False
        for campo in ("A", "B", "C"):
            fila = r.get(campo)
            if (not isinstance(fila, list) or len(fila) != n
                    or not all(type(x) is int for x in fila)):
                fallos.append("%s: restriccion %d campo %s invalido"
                              % (etiqueta, k, campo))
                return False
            if any(x < 0 or x >= p for x in fila):
                fallos.append("%s: restriccion %d campo %s fuera de F_p"
                              % (etiqueta, k, campo))
                return False
    return True


def jacobiano_privado(circuito, w):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    J = []
    for r in circuito["restricciones"]:
        a = producto_punto(r["A"], w, p)
        b = producto_punto(r["B"], w, p)
        J.append([(b * r["A"][j] + a * r["B"][j] - r["C"][j]) % p
                  for j in range(n_pub, circuito["n_vars"])])
    return J


def rango(matriz, p):
    if not matriz:
        return 0
    return len(rref(matriz, p)[1])


def dimension_tangente(circuito, w):
    n_priv = circuito["n_vars"] - circuito["n_pub"]
    r = rango(jacobiano_privado(circuito, w), circuito["p"])
    return r, n_priv - r


def sistema_lineal(circuito, w):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    n = circuito["n_vars"]
    M, rhs = [], []
    for r in circuito["restricciones"]:
        a = sum(r["A"][j] * w[j] for j in range(n_pub)) % p
        b = sum(r["B"][j] * w[j] for j in range(n_pub)) % p
        c = sum(r["C"][j] * w[j] for j in range(n_pub)) % p
        M.append([(b * r["A"][j] + a * r["B"][j] - r["C"][j]) % p
                  for j in range(n_pub, n)])
        rhs.append((-((a * b - c) % p)) % p)
    return M, rhs


def enumerar(circuito, dominio):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    privadas = list(range(n_pub, circuito["n_vars"]))
    mapa = {}
    for par in dominio:
        if not isinstance(par, list) or len(par) != 2:
            return None
        indice, valores = par
        if type(indice) is not int or not isinstance(valores, list):
            return None
        mapa[indice] = sorted({v % p for v in valores if type(v) is int})
    if set(privadas) - set(mapa):
        return None
    valores = [mapa[j] for j in privadas]
    total = 1
    for vals in valores:
        total *= len(vals)
    if total > LIMITE_ENUMERACION:
        return None
    publico_fijo = publico(circuito, circuito["witness"])
    soluciones = []
    for combinacion in itertools.product(*valores):
        candidato = publico_fijo + list(combinacion)
        if es_valido(circuito, candidato):
            soluciones.append(candidato)
    return total, soluciones


def iguales_publicos(circuito, a, b):
    return publico(circuito, a) == publico(circuito, b)


def testigo_entero(circuito, testigo):
    p = circuito["p"]
    n = circuito["n_vars"]
    return (isinstance(testigo, list) and len(testigo) == n
            and all(type(x) is int and 0 <= x < p for x in testigo))


def verificar_testigo_colision(circuito, resultado, etiqueta, fallos):
    testigo = resultado.get("testigo_colision")
    if not testigo_entero(circuito, testigo):
        fallos.append("%s: testigo_colision ausente o invalido" % etiqueta)
        return
    if not es_valido(circuito, testigo):
        fallos.append("%s: testigo_colision no satisface el circuito" % etiqueta)
    if not iguales_publicos(circuito, circuito["witness"], testigo):
        fallos.append("%s: la colision cambia el vector publico" % etiqueta)
    if list(testigo) == list(circuito["witness"]):
        fallos.append("%s: la colision repite el testigo base" % etiqueta)


def verificar_caso(caso, fallos):
    if not isinstance(caso, dict):
        fallos.append("caso no es objeto")
        return
    nombre = caso.get("nombre")
    if not isinstance(nombre, str) or not nombre:
        fallos.append("caso sin nombre")
        return
    etiqueta = "caso %s" % nombre
    circuito = caso.get("circuito")
    if not validar_circuito(circuito, etiqueta, fallos):
        return
    if not es_valido(circuito, circuito["witness"]):
        fallos.append("%s: el testigo base no satisface el circuito" % etiqueta)
        return
    resultado = caso.get("resultado")
    if not isinstance(resultado, dict):
        fallos.append("%s: falta resultado" % etiqueta)
        return
    r, d = dimension_tangente(circuito, circuito["witness"])
    if resultado.get("dimension_tangente") != d:
        fallos.append("%s: dimension_tangente no recomputa" % etiqueta)
    metodo = resultado.get("metodo")
    nivel = resultado.get("nivel")
    if metodo == "lineal":
        M, rhs = sistema_lineal(circuito, circuito["witness"])
        if not M:
            n_priv = circuito["n_vars"] - circuito["n_pub"]
            esperado = "unico_global" if n_priv == 0 else "colision"
        else:
            sol = resolver(M, rhs, circuito["p"])
            if sol is None:
                esperado = "sin_solucion"
            else:
                _, base = sol
                esperado = "unico_global" if not base else "colision"
        if nivel != esperado:
            fallos.append("%s: nivel lineal no recomputa (%s != %s)"
                          % (etiqueta, nivel, esperado))
        if esperado == "colision":
            verificar_testigo_colision(circuito, resultado, etiqueta, fallos)
        if esperado == "unico_global":
            if resultado.get("rango_privado") != circuito["n_vars"] - circuito["n_pub"]:
                fallos.append("%s: rango_privado no certifica unicidad" % etiqueta)
    elif metodo == "dominio_finito":
        dominio = caso.get("dominio")
        if not isinstance(dominio, list):
            fallos.append("%s: falta dominio" % etiqueta)
            return
        enumerado = enumerar(circuito, dominio)
        if enumerado is None:
            fallos.append("%s: dominio no enumerable" % etiqueta)
            return
        total, soluciones = enumerado
        if resultado.get("cardinalidad_dominio") != total:
            fallos.append("%s: cardinalidad_dominio no recomputa" % etiqueta)
        if resultado.get("soluciones") != len(soluciones):
            fallos.append("%s: numero de soluciones no recomputa" % etiqueta)
        if nivel == "unico_global":
            if len(soluciones) != 1:
                fallos.append("%s: no hay unicidad en el dominio" % etiqueta)
            unico = resultado.get("testigo_unico")
            if not testigo_entero(circuito, unico) or not es_valido(circuito, unico):
                fallos.append("%s: testigo_unico invalido" % etiqueta)
        elif nivel == "colision":
            if len(soluciones) < 2:
                fallos.append("%s: no hay colision en el dominio" % etiqueta)
            verificar_testigo_colision(circuito, resultado, etiqueta, fallos)
        elif nivel == "sin_solucion":
            if soluciones:
                fallos.append("%s: se declaro sin solucion pero hay %d"
                              % (etiqueta, len(soluciones)))
        else:
            fallos.append("%s: nivel de dominio desconocido" % etiqueta)
    elif metodo == "direccion_nula":
        verificar_testigo_colision(circuito, resultado, etiqueta, fallos)
        direccion = resultado.get("direccion")
        if not testigo_entero(circuito, direccion):
            fallos.append("%s: direccion nula invalida" % etiqueta)
        else:
            p = circuito["p"]
            for r in circuito["restricciones"]:
                a = producto_punto(r["A"], direccion, p)
                b = producto_punto(r["B"], direccion, p)
                if (a * b) % p:
                    fallos.append("%s: segundo orden no nulo" % etiqueta)
                    break
            J = jacobiano_privado(circuito, circuito["witness"])
            v = direccion[circuito["n_pub"]:]
            for fila in J:
                if producto_punto(fila, v, p):
                    fallos.append("%s: la direccion no es nula" % etiqueta)
                    break
    elif metodo == "jacobiano":
        if nivel != "no_decidido":
            fallos.append("%s: el metodo tangente no puede declarar %s"
                          % (etiqueta, nivel))
    else:
        fallos.append("%s: metodo desconocido %r" % (etiqueta, metodo))


def evaluar_polinomio(coefs, x, m):
    acc = 0
    for c in reversed(coefs):
        acc = (acc * x + c) % m
    return acc


def p_normalizar(f, p):
    return {m: c % p for m, c in f.items() if c % p}


def p_constante(c, n, p):
    c %= p
    return {} if not c else {(0,) * n: c}


def p_variable(i, n):
    exponentes = [0] * n
    exponentes[i] = 1
    return {tuple(exponentes): 1}


def p_sumar(f, g, p):
    h = dict(f)
    for m, c in g.items():
        h[m] = (h.get(m, 0) + c) % p
        if not h[m]:
            del h[m]
    return h


def p_restar(f, g, p):
    h = dict(f)
    for m, c in g.items():
        h[m] = (h.get(m, 0) - c) % p
        if not h[m]:
            del h[m]
    return h


def p_escala(f, c, p):
    c %= p
    return {} if not c else {m: (v * c) % p for m, v in f.items()}


def p_multiplicar(f, g, p):
    if not f or not g:
        return {}
    h = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            h[m] = (h.get(m, 0) + c1 * c2) % p
    return {m: c for m, c in h.items() if c}


def p_termino_principal(f):
    m = max(f)
    return m, f[m]


def p_monico(f, p):
    if not f:
        return {}
    _, c = p_termino_principal(f)
    return p_escala(f, inv_mod(c, p), p)


def p_divisible(a, b):
    return all(x >= y for x, y in zip(a, b))


def p_cociente_monomios(a, b):
    return tuple(x - y for x, y in zip(a, b))


def p_dividir(f, divisores, p):
    f = p_normalizar(f, p)
    G = [p_normalizar(g, p) for g in divisores]
    G = [g for g in G if g]
    dimensiones = {len(m) for m in f}
    for g in G:
        dimensiones.update(len(m) for m in g)
    if len(dimensiones) > 1:
        raise ValueError("dimensiones incompatibles en la division")
    cocientes = [{} for _ in G]
    resto = {}
    while f:
        lm, lc = p_termino_principal(f)
        encontrado = False
        for i, g in enumerate(G):
            gm, gc = p_termino_principal(g)
            if p_divisible(lm, gm):
                exponente = p_cociente_monomios(lm, gm)
                coeficiente = (lc * inv_mod(gc, p)) % p
                termino = {exponente: coeficiente}
                cocientes[i] = p_sumar(cocientes[i], termino, p)
                f = p_restar(f, p_multiplicar(termino, g, p), p)
                encontrado = True
                break
        if not encontrado:
            resto[lm] = (resto.get(lm, 0) + lc) % p
            if not resto[lm]:
                del resto[lm]
            del f[lm]
    return cocientes, resto


def p_s_polinomio(f, g, p):
    mf, cf = p_termino_principal(f)
    mg, cg = p_termino_principal(g)
    lcm = tuple(max(a, b) for a, b in zip(mf, mg))
    factor_f = {p_cociente_monomios(lcm, mf): inv_mod(cf, p)}
    factor_g = {p_cociente_monomios(lcm, mg): inv_mod(cg, p)}
    return p_restar(p_multiplicar(factor_f, f, p),
                    p_multiplicar(factor_g, g, p), p)


def p_coprimos(a, b):
    return all(min(x, y) == 0 for x, y in zip(a, b))


def p_buchberger(generadores, p, max_pasos=20000):
    G = [p_monico(g, p) for g in generadores if g]
    vistos = set()
    unicos = []
    for g in G:
        clave = tuple(sorted(g.items()))
        if clave not in vistos:
            vistos.add(clave)
            unicos.append(g)
    G = unicos
    pares = [(i, j) for j in range(len(G)) for i in range(j)]
    pasos = 0
    while pares:
        i, j = pares.pop(0)
        pasos += 1
        if pasos > max_pasos:
            raise ValueError("Buchberger excedio el presupuesto")
        mi = p_termino_principal(G[i])[0]
        mj = p_termino_principal(G[j])[0]
        if p_coprimos(mi, mj):
            continue
        s = p_s_polinomio(G[i], G[j], p)
        _, resto = p_dividir(s, G, p)
        if resto:
            resto = p_monico(resto, p)
            G.append(resto)
            for k in range(len(G) - 1):
                pares.append((k, len(G) - 1))
    return p_reducida(G, p)


def p_reducida(G, p):
    G = [p_monico(g, p) for g in G if g]
    vistos = set()
    unicos = []
    for g in G:
        clave = tuple(sorted(g.items()))
        if clave not in vistos:
            vistos.add(clave)
            unicos.append(g)
    G = unicos
    while True:
        if not G:
            return []
        LMs = [p_termino_principal(g)[0] for g in G]
        conservar = []
        for i, g in enumerate(G):
            redundante = False
            for j, h in enumerate(G):
                if i == j:
                    continue
                if p_divisible(LMs[i], LMs[j]):
                    if LMs[i] != LMs[j] or j < i:
                        redundante = True
                        break
            if not redundante:
                conservar.append(g)
        if len(conservar) != len(G):
            G = conservar
            continue
        nuevos = []
        cambio = False
        for i, g in enumerate(G):
            otros = G[:i] + G[i + 1:]
            _, resto = p_dividir(g, otros, p)
            resto = p_monico(resto, p)
            if resto != g:
                cambio = True
            if resto:
                nuevos.append(resto)
        G = nuevos
        if not cambio:
            break
    return sorted(G, key=p_termino_principal)


def p_es_groebner(G, p):
    G = [g for g in G if g]
    for i in range(len(G)):
        for j in range(i):
            s = p_s_polinomio(G[i], G[j], p)
            _, resto = p_dividir(s, G, p)
            if resto:
                return False
    return True


def p_es_reducida(G, p):
    G = [g for g in G if g]
    for g in G:
        if p_monico(g, p) != g:
            return False
    for i, g in enumerate(G):
        for j, h in enumerate(G):
            if i == j:
                continue
            lm_h = p_termino_principal(h)[0]
            for m in g:
                if p_divisible(m, lm_h):
                    return False
    return True


def p_clave_orden(m, orden):
    if orden == "grlex":
        return (sum(m), m)
    return m


def p_termino_principal_orden(f, orden):
    m = max(f, key=lambda x: p_clave_orden(x, orden))
    return m, f[m]


def p_monico_orden(f, p, orden):
    if not f:
        return {}
    _, c = p_termino_principal_orden(f, orden)
    return p_escala(f, inv_mod(c, p), p)


def p_dividir_orden(f, divisores, p, orden):
    f = p_normalizar(f, p)
    G = [p_normalizar(g, p) for g in divisores]
    G = [g for g in G if g]
    dimensiones = {len(m) for m in f}
    for g in G:
        dimensiones.update(len(m) for m in g)
    if len(dimensiones) > 1:
        raise ValueError("dimensiones incompatibles en la division")
    cocientes = [{} for _ in G]
    resto = {}
    while f:
        lm, lc = p_termino_principal_orden(f, orden)
        encontrado = False
        for i, g in enumerate(G):
            gm, gc = p_termino_principal_orden(g, orden)
            if p_divisible(lm, gm):
                exponente = p_cociente_monomios(lm, gm)
                coeficiente = (lc * inv_mod(gc, p)) % p
                termino = {exponente: coeficiente}
                cocientes[i] = p_sumar(cocientes[i], termino, p)
                f = p_restar(f, p_multiplicar(termino, g, p), p)
                encontrado = True
                break
        if not encontrado:
            resto[lm] = (resto.get(lm, 0) + lc) % p
            if not resto[lm]:
                del resto[lm]
            del f[lm]
    return cocientes, resto


def p_s_polinomio_orden(f, g, p, orden):
    mf, cf = p_termino_principal_orden(f, orden)
    mg, cg = p_termino_principal_orden(g, orden)
    lcm = tuple(max(a, b) for a, b in zip(mf, mg))
    factor_f = {p_cociente_monomios(lcm, mf): inv_mod(cf, p)}
    factor_g = {p_cociente_monomios(lcm, mg): inv_mod(cg, p)}
    return p_restar(p_multiplicar(factor_f, f, p),
                    p_multiplicar(factor_g, g, p), p)


def p_reducida_orden(G, p, orden):
    G = [p_monico_orden(g, p, orden) for g in G if g]
    vistos = set()
    unicos = []
    for g in G:
        clave = tuple(sorted(g.items()))
        if clave not in vistos:
            vistos.add(clave)
            unicos.append(g)
    G = unicos
    while True:
        if not G:
            return []
        LMs = [p_termino_principal_orden(g, orden)[0] for g in G]
        conservar = []
        for i, g in enumerate(G):
            redundante = False
            for j, h in enumerate(G):
                if i == j:
                    continue
                if p_divisible(LMs[i], LMs[j]):
                    if LMs[i] != LMs[j] or j < i:
                        redundante = True
                        break
            if not redundante:
                conservar.append(g)
        if len(conservar) != len(G):
            G = conservar
            continue
        nuevos = []
        cambio = False
        for i, g in enumerate(G):
            otros = G[:i] + G[i + 1:]
            _, resto = p_dividir_orden(g, otros, p, orden)
            resto = p_monico_orden(resto, p, orden)
            if resto != g:
                cambio = True
            if resto:
                nuevos.append(resto)
        G = nuevos
        if not cambio:
            break
    return sorted(G, key=lambda g: p_clave_orden(
        p_termino_principal_orden(g, orden)[0], orden))


def p_buchberger_orden(generadores, p, max_pasos=20000, orden="grlex"):
    G = [p_monico_orden(g, p, orden) for g in generadores if g]
    vistos = set()
    unicos = []
    for g in G:
        clave = tuple(sorted(g.items()))
        if clave not in vistos:
            vistos.add(clave)
            unicos.append(g)
    G = unicos
    pares = [(i, j) for j in range(len(G)) for i in range(j)]
    pasos = 0
    while pares:
        i, j = pares.pop(0)
        pasos += 1
        if pasos > max_pasos:
            raise ValueError("Buchberger excedio el presupuesto")
        mi = p_termino_principal_orden(G[i], orden)[0]
        mj = p_termino_principal_orden(G[j], orden)[0]
        if p_coprimos(mi, mj):
            continue
        s = p_s_polinomio_orden(G[i], G[j], p, orden)
        _, resto = p_dividir_orden(s, G, p, orden)
        if resto:
            resto = p_monico_orden(resto, p, orden)
            G.append(resto)
            for k in range(len(G) - 1):
                pares.append((k, len(G) - 1))
    return p_reducida_orden(G, p, orden)


def p_es_groebner_orden(G, p, orden):
    G = [g for g in G if g]
    for i in range(len(G)):
        for j in range(i):
            s = p_s_polinomio_orden(G[i], G[j], p, orden)
            _, resto = p_dividir_orden(s, G, p, orden)
            if resto:
                return False
    return True


def p_es_reducida_orden(G, p, orden):
    G = [g for g in G if g]
    for g in G:
        if p_monico_orden(g, p, orden) != g:
            return False
    for i, g in enumerate(G):
        for j, h in enumerate(G):
            if i == j:
                continue
            lm_h = p_termino_principal_orden(h, orden)[0]
            for m in g:
                if p_divisible(m, lm_h):
                    return False
    return True


def p_dimension_krull(G, k, p):
    principales = [p_termino_principal(g)[0] for g in G if g]
    if any(g == {(0,) * k: 1} for g in G):
        return -1
    soportes = [frozenset(i for i, e in enumerate(lm) if e)
                for lm in principales]
    for tam in range(k + 1):
        for candidato in itertools.combinations(range(k), tam):
            conjunto = frozenset(candidato)
            if all(conjunto & soporte for soporte in soportes):
                return k - tam
    return 0


def p_base_estandar_orden(G, k, orden, limite=200000):
    cotas = [None] * k
    for g in G:
        lm = p_termino_principal_orden(g, orden)[0]
        soporte = [i for i, e in enumerate(lm) if e]
        if len(soporte) == 1:
            i = soporte[0]
            if cotas[i] is None or lm[i] < cotas[i]:
                cotas[i] = lm[i]
    if any(c is None for c in cotas):
        return None
    total = 1
    for c in cotas:
        total *= c
    if total > limite:
        return None
    LMs = [p_termino_principal_orden(g, orden)[0] for g in G if g]
    base = []
    for exponentes in p_producto_rango(cotas):
        if not any(p_divisible(exponentes, lm) for lm in LMs):
            base.append(exponentes)
    return base


def p_monomios_grado(k, grado):
    if k == 1:
        return [(grado,)]
    resultado = []
    for exponente in range(grado + 1):
        for resto in p_monomios_grado(k - 1, grado - exponente):
            resultado.append((exponente,) + resto)
    return resultado


def p_funcion_hilbert(principales, k, s_max):
    por_grado = []
    for grado in range(s_max + 1):
        conteo = 0
        for monomio in p_monomios_grado(k, grado):
            if not any(p_divisible(monomio, lm) for lm in principales):
                conteo += 1
        por_grado.append(conteo)
    valores = []
    acumulado = 0
    for conteo in por_grado:
        acumulado += conteo
        valores.append(acumulado)
    return valores, por_grado


def p_potencia(f, exponente, p, n):
    resultado = p_constante(1, n, p)
    for _ in range(exponente):
        resultado = p_multiplicar(resultado, f, p)
    return resultado


def p_solucion_maximal(G, k, p):
    if len(G) != k:
        return None
    solucion = [None] * k
    cero = (0,) * k
    for g in G:
        lm, lc = p_termino_principal(g)
        if lc != 1 or sum(lm) != 1:
            return None
        i = lm.index(1)
        if solucion[i] is not None:
            return None
        for m in g:
            if m != lm and m != cero:
                return None
        solucion[i] = (-g.get(cero, 0)) % p
    if any(x is None for x in solucion):
        return None
    return solucion


def p_producto_rango(cotas):
    if not cotas:
        yield ()
        return
    indices = [0] * len(cotas)
    while True:
        yield tuple(indices)
        i = len(cotas) - 1
        while i >= 0:
            indices[i] += 1
            if indices[i] < cotas[i]:
                break
            indices[i] = 0
            i -= 1
        if i < 0:
            return


def p_dimension_cociente(G, k, p, limite=200000):
    if not G:
        return None
    cotas = [None] * k
    for g in G:
        lm = p_termino_principal(g)[0]
        soporte = [i for i, e in enumerate(lm) if e]
        if len(soporte) == 1:
            i = soporte[0]
            if cotas[i] is None or lm[i] < cotas[i]:
                cotas[i] = lm[i]
    if any(c is None for c in cotas):
        return None
    total = 1
    for c in cotas:
        total *= c
    if total > limite:
        return None
    LMs = [p_termino_principal(g)[0] for g in G]
    dimension = 0
    for exponentes in p_producto_rango(cotas):
        if not any(p_divisible(exponentes, lm) for lm in LMs):
            dimension += 1
    return dimension


def p_univariada(f, var, n):
    coeficientes = {}
    for m, c in f.items():
        for j, e in enumerate(m):
            if j != var and e:
                return None
        coeficientes[m[var]] = c
    if not coeficientes:
        return []
    grado = max(coeficientes)
    return [coeficientes.get(i, 0) for i in range(grado + 1)]


def p_recortar(coeficientes, p):
    coefs = [c % p for c in coeficientes]
    while coefs and coefs[-1] == 0:
        coefs.pop()
    return coefs


def p_evaluar_univariado(coeficientes, x, p):
    acc = 0
    for c in reversed(coeficientes):
        acc = (acc * x + c) % p
    return acc


def p_multiplicar_univariado(a, b, p):
    if not a or not b:
        return []
    resultado = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            resultado[i + j] = (resultado[i + j] + x * y) % p
    return p_recortar(resultado, p)


def p_dividir_univariado(a, b, p):
    a = p_recortar(a, p)
    b = p_recortar(b, p)
    if not b:
        raise ZeroDivisionError("division por el polinomio cero")
    if len(a) < len(b):
        return [], a
    cociente = [0] * (len(a) - len(b) + 1)
    resto = a[:]
    inverso = inv_mod(b[-1], p)
    for i in range(len(a) - len(b), -1, -1):
        coef = (resto[i + len(b) - 1] * inverso) % p
        cociente[i] = coef
        if coef:
            for j in range(len(b)):
                resto[i + j] = (resto[i + j] - coef * b[j]) % p
    return p_recortar(cociente, p), p_recortar(resto, p)


def p_gcd_univariado(a, b, p):
    a = p_recortar(a, p)
    b = p_recortar(b, p)
    while b:
        _, resto = p_dividir_univariado(a, b, p)
        a, b = b, resto
    if not a:
        return []
    inverso = inv_mod(a[-1], p)
    return [(c * inverso) % p for c in a]


def p_potencia_modular_univariada(base, exponente, modulo, p):
    base = p_dividir_univariado(base, modulo, p)[1]
    resultado = [1]
    while exponente:
        if exponente & 1:
            resultado = p_dividir_univariado(
                p_multiplicar_univariado(resultado, base, p), modulo, p)[1]
        base = p_dividir_univariado(
            p_multiplicar_univariado(base, base, p), modulo, p)[1]
        exponente >>= 1
    return resultado


def p_gcd_con_xp_x(g, p):
    g = p_recortar(g, p)
    if len(g) <= 1:
        return g
    xp = p_potencia_modular_univariada([0, 1], p, g, p)
    diferencia = xp[:]
    if len(diferencia) < 2:
        diferencia += [0] * (2 - len(diferencia))
    diferencia[1] = (diferencia[1] - 1) % p
    return p_gcd_univariado(g, diferencia, p)


def p_raices_fp(g, p, limite=2000000):
    g = p_recortar(g, p)
    if len(g) <= 1:
        return []
    h = p_gcd_con_xp_x(g, p)
    if p > limite:
        raise ValueError("p demasiado grande para enumerar raices")
    return [x for x in range(p) if p_evaluar_univariado(h, x, p) == 0]


def p_eliminante(G, variable_objetivo):
    candidatos = []
    for g in G:
        coefs = p_univariada(g, variable_objetivo,
                             len(p_termino_principal(g)[0]))
        if coefs and len(coefs) > 1:
            candidatos.append(coefs)
    if not candidatos:
        return None
    return min(candidatos, key=len)


def p_sustituir(generadores, posicion, valor, p):
    nuevos = []
    for f in generadores:
        g = {}
        for m, c in f.items():
            exponente = m[posicion]
            resto = m[:posicion] + m[posicion + 1:]
            g[resto] = (g.get(resto, 0) + c * pow(valor, exponente, p)) % p
        g = {m: c for m, c in g.items() if c}
        if g:
            nuevos.append(g)
    return nuevos


def p_construir_generadores(circuito, publico_fijo, orden):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    k = len(orden)
    posicion = {indice: i for i, indice in enumerate(orden)}

    def lineal(coeficientes):
        termino = sum(coeficientes[j] * publico_fijo[j]
                      for j in range(n_pub)) % p
        f = p_constante(termino, k, p)
        for indice in orden:
            coef = coeficientes[indice] % p
            if coef:
                f = p_sumar(f, p_escala(p_variable(posicion[indice], k),
                                        coef, p), p)
        return f

    generadores = []
    for r in circuito["restricciones"]:
        a = lineal(r["A"])
        b = lineal(r["B"])
        c = lineal(r["C"])
        f = p_restar(p_multiplicar(a, b, p), c, p)
        if f:
            generadores.append(p_normalizar(f, p))
    return generadores


def p_serializar_polinomio(f):
    return [[list(m), c] for m, c in sorted(f.items())]


def p_serializar_base(G):
    return [p_serializar_polinomio(g) for g in G]


def p_resolver_eliminando(generadores, k, p, permitir_multiples):
    if k == 0:
        return []
    G = p_buchberger(generadores, p)
    if not G:
        return None
    solucion = p_solucion_maximal(G, k, p)
    if solucion is not None:
        return solucion
    eliminante = p_eliminante(G, k - 1)
    if eliminante is None:
        return None
    raices = p_raices_fp(eliminante, p)
    if not raices:
        return None
    if not permitir_multiples and len(raices) != 1:
        return None
    for raiz in raices:
        nuevos = p_sustituir(generadores, k - 1, raiz, p)
        resto = p_resolver_eliminando(nuevos, k - 1, p, permitir_multiples)
        if resto is not None:
            return resto + [raiz]
    return None


def p_direcciones_tangentes(circuito, w):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    n_priv = circuito["n_vars"] - n_pub
    J = jacobiano_privado(circuito, w)
    if not J:
        return []
    solucion = resolver(J, [0] * len(J), p)
    if solucion is None:
        return []
    base = solucion[1]
    candidatas = [list(v) for v in base]
    for i in range(len(base)):
        for j in range(i + 1, len(base)):
            candidatas.append([(base[i][k] + base[j][k]) % p
                               for k in range(n_priv)])
    resultado = []
    for direccion in candidatas:
        completa = [0] * n_pub + direccion
        segundo = 0
        for r in circuito["restricciones"]:
            a = producto_punto(r["A"], completa, p)
            b = producto_punto(r["B"], completa, p)
            segundo = (a * b) % p
            if segundo:
                break
        resultado.append({"direccion": completa, "segundo_orden": segundo})
    return resultado


def p_certificado_unico(circuito, w, orden):
    p = circuito["p"]
    k = len(orden)
    publico_fijo = publico(circuito, w)
    generadores = p_construir_generadores(circuito, publico_fijo, orden)
    if not generadores:
        return None
    G = p_buchberger(generadores, p)
    if not G or not p_es_groebner(G, p) or not p_es_reducida(G, p):
        return None
    solucion = p_solucion_maximal(G, k, p)
    if solucion is None:
        return None
    if solucion != [w[i] % p for i in orden]:
        return None
    return {
        "nivel": "unico_algebraico",
        "metodo": "groebner_lex",
        "alcance": "todo_F_p_k_sin_enumerar",
        "dimension_tangente": dimension_tangente(circuito, w)[1],
        "dimension_algebraica": 1,
        "soluciones_fp": 1,
        "variables_privadas": k,
        "base_groebner": p_serializar_base(G),
        "solucion_unica": solucion,
        "certificado": {
            "base_es_groebner": True,
            "base_reducida": True,
            "ideal_maximal": True,
        },
    }


def p_certificado_aritmetico(circuito, w, orden):
    p = circuito["p"]
    k = len(orden)
    publico_fijo = publico(circuito, w)
    generadores = p_construir_generadores(circuito, publico_fijo, orden)
    if not generadores:
        return None
    G = p_buchberger(generadores, p)
    if not G or not p_es_groebner(G, p) or not p_es_reducida(G, p):
        return None
    dimension = p_dimension_cociente(G, k, p)
    if dimension is None or dimension < 2:
        return None
    eliminante = p_eliminante(G, k - 1)
    if eliminante is None:
        return None
    h = p_gcd_con_xp_x(eliminante, p)
    raices = p_raices_fp(eliminante, p)
    if len(raices) != 1:
        return None
    solucion = p_resolver_eliminando(generadores, k, p, False)
    if solucion is None:
        return None
    if solucion != [w[i] % p for i in orden]:
        return None
    return {
        "nivel": "unico_aritmetico_fp",
        "metodo": "eliminacion_triangular",
        "alcance": "todo_F_p_k_sin_enumerar",
        "dimension_tangente": dimension_tangente(circuito, w)[1],
        "dimension_algebraica": dimension,
        "soluciones_fp": 1,
        "variables_privadas": k,
        "variable_eliminada": orden[-1],
        "base_groebner": p_serializar_base(G),
        "eliminante": eliminante,
        "gcd_con_xp_x": h,
        "raiz_fp": raices[0],
        "solucion_fp": solucion,
        "certificado": {
            "base_es_groebner": True,
            "base_reducida": True,
            "eliminante_unico_en_fp": True,
        },
    }


def p_certificado_ideal_nulo(circuito, w):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    n = circuito["n_vars"]
    k = n - n_pub
    if k == 0:
        return None
    publico_fijo = publico(circuito, w)
    generadores = p_construir_generadores(
        circuito, publico_fijo, list(range(n_pub, n)))
    if any(generadores):
        return None
    testigo = list(w)
    testigo[n_pub] = (testigo[n_pub] + 1) % p
    if not es_valido(circuito, testigo):
        return None
    if publico(circuito, testigo) != publico_fijo:
        return None
    _, dimension = dimension_tangente(circuito, w)
    return {
        "nivel": "colision",
        "metodo": "ideal_nulo",
        "alcance": "privadas_libres",
        "dimension_tangente": dimension,
        "variables_privadas": k,
        "testigo_base": list(w),
        "testigo_colision": testigo,
        "variables_libres": list(range(n_pub, n)),
        "soluciones": None,
    }


def p_certificado_colision_curva(circuito, w, orden, corte_pos, corte_valor,
                                 objetivo_pos):
    p = circuito["p"]
    k = len(orden)
    publico_fijo = publico(circuito, w)
    generadores = p_construir_generadores(circuito, publico_fijo, orden)
    if not generadores:
        return None
    corte = p_restar(p_variable(corte_pos, k),
                     p_constante(corte_valor, k, p), p)
    aumentados = generadores + [corte]
    G = p_buchberger(aumentados, p)
    if not G:
        return None
    eliminante = p_eliminante(G, objetivo_pos)
    if eliminante is None:
        return None
    raices = p_raices_fp(eliminante, p)
    if not raices:
        return None
    solucion = p_resolver_eliminando(aumentados, k, p, True)
    if solucion is None:
        return None
    testigo = list(w)
    for posicion, indice in enumerate(orden):
        testigo[indice] = solucion[posicion] % p
    if not es_valido(circuito, testigo):
        return None
    if publico(circuito, testigo) != publico_fijo:
        return None
    if testigo == list(w):
        return None
    _, dimension = dimension_tangente(circuito, w)
    return {
        "nivel": "colision",
        "metodo": "eliminacion_curva",
        "alcance": "variedad_positiva_cortada",
        "dimension_tangente": dimension,
        "variables_privadas": k,
        "base_groebner_corte": p_serializar_base(G),
        "corte": {"variable": orden[corte_pos], "posicion": corte_pos,
                  "valor": corte_valor % p},
        "variable_eliminada": orden[objetivo_pos],
        "polinomio_eliminante": eliminante,
        "raices_fp": raices,
        "solucion_corte": solucion,
        "testigo_base": list(w),
        "testigo_colision": testigo,
        "direcciones_tangentes_probadas": p_direcciones_tangentes(circuito, w),
    }


def p_certificar_caso(caso):
    circuito = caso["circuito"]
    testigo = circuito["witness"]
    metodo = caso["metodo"]
    if metodo == "unico_groebner":
        return p_certificado_unico(circuito, testigo, caso["orden"])
    if metodo == "unico_aritmetico":
        return p_certificado_aritmetico(circuito, testigo, caso["orden"])
    if metodo == "ideal_nulo":
        return p_certificado_ideal_nulo(circuito, testigo)
    if metodo == "colision_curva":
        return p_certificado_colision_curva(
            circuito, testigo, caso["orden"], caso["corte_pos"],
            caso["corte_valor"], caso["objetivo_pos"])
    raise ValueError("metodo algebraico desconocido")


NOMBRES_ALGEBRA = {
    "blindado_booleano_p1000003",
    "is_zero_blindado",
    "is_zero_vulnerable",
    "aritmetico_cubica",
    "conica_rotacion",
}


def verificar_algebra(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("algebra ausente")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("algebra: entrada no es objeto")
            continue
        nombre = entrada.get("nombre")
        vistos.append(nombre)
        etiqueta = "algebra %s" % nombre
        circuito = entrada.get("circuito")
        if not validar_circuito(circuito, etiqueta, fallos):
            continue
        if not es_valido(circuito, circuito["witness"]):
            fallos.append("%s: testigo base invalido" % etiqueta)
            continue
        parametros = entrada.get("parametros")
        if not isinstance(parametros, dict):
            fallos.append("%s: parametros invalidos" % etiqueta)
            continue
        caso = {"circuito": circuito, "metodo": entrada.get("metodo")}
        caso.update(parametros)
        try:
            esperado = p_certificar_caso(caso)
        except (ValueError, ZeroDivisionError):
            fallos.append("%s: certificado no recomputa" % etiqueta)
            continue
        if esperado is None:
            fallos.append("%s: no se pudo certificar" % etiqueta)
            continue
        if entrada.get("resultado") != esperado:
            fallos.append("%s: el resultado no recomputa" % etiqueta)
        if entrada.get("metodo") not in (
                "unico_groebner", "unico_aritmetico", "ideal_nulo",
                "colision_curva"):
            fallos.append("%s: metodo desconocido" % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("algebra: nombres repetidos")
    if set(vistos) != NOMBRES_ALGEBRA:
        fallos.append("algebra: faltan o sobran casos")


NOMBRES_NULLSTELLENSATZ = {
    "unsat_lineal_x0_x1",
    "unsat_booleano_b2_b",
    "unsat_gcd_x2_menos_1_x_menos_2",
    "falso_unsat_x2_menos_2",
    "unsat_circuito_publico",
    "presupuesto_control",
}


def n_dimension(generadores):
    for f in generadores:
        if f:
            return len(next(iter(f)))
    return 0


def n_deserializar_polinomio(datos, p):
    if not isinstance(datos, list):
        raise ValueError("polinomio invalido")
    f = {}
    for termino in datos:
        if (not isinstance(termino, list) or len(termino) != 2
                or not isinstance(termino[0], list)
                or not isinstance(termino[1], int)
                or isinstance(termino[1], bool)):
            raise ValueError("termino invalido")
        m = tuple(termino[0])
        if any(not isinstance(e, int) or isinstance(e, bool) or e < 0
               for e in m):
            raise ValueError("exponente invalido")
        if not 0 <= termino[1] < p:
            raise ValueError("coeficiente fuera de rango")
        f[m] = termino[1]
    return f


def n_deserializar_sistema(datos, p):
    if not isinstance(datos, list):
        raise ValueError("sistema invalido")
    return [n_deserializar_polinomio(f, p) for f in datos]


def n_verificar_identidad(generadores, cofactores, p):
    if len(generadores) != len(cofactores) or not generadores:
        raise ValueError("longitudes incompatibles")
    k = None
    for f in list(generadores) + list(cofactores):
        for m, c in f.items():
            if k is None:
                k = len(m)
            elif len(m) != k:
                raise ValueError("dimensiones incompatibles")
            if not 0 <= c < p:
                raise ValueError("coeficiente fuera de rango")
    if k is None:
        k = 0
    total = {}
    for f, h in zip(generadores, cofactores):
        total = p_sumar(total, p_multiplicar(f, h, p), p)
    return total == {(0,) * k: 1}


def n_es_uno(f, k):
    return f == {(0,) * k: 1}


def n_soluciones_fp(generadores, k, p, limite=10000):
    G = p_buchberger(generadores, p)
    if any(n_es_uno(g, k) for g in G):
        return []
    if k == 0:
        return [[]]
    eliminante = p_eliminante(G, k - 1)
    if eliminante is None:
        return None
    raices = p_raices_fp(eliminante, p)
    soluciones = []
    for raiz in raices:
        nuevos = p_sustituir(generadores, k - 1, raiz, p)
        resto = n_soluciones_fp(nuevos, k - 1, p, limite)
        if resto is None:
            return None
        for solucion in resto:
            soluciones.append(solucion + [raiz])
            if len(soluciones) > limite:
                return None
    return soluciones


def verificar_nullstellensatz(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("nullstellensatz ausente")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("nullstellensatz: entrada no es objeto")
            continue
        nombre = entrada.get("nombre")
        vistos.append(nombre)
        etiqueta = "nullstellensatz %s" % nombre
        p = entrada.get("p")
        if not isinstance(p, int) or isinstance(p, bool) or not es_primo(p):
            fallos.append("%s: p invalido" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(entrada.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % etiqueta)
            continue
        if "circuito" in entrada:
            circuito = entrada["circuito"]
            if not validar_circuito(circuito, etiqueta, fallos):
                continue
            orden = entrada.get("orden")
            if not isinstance(orden, list) or not orden:
                fallos.append("%s: orden invalido" % etiqueta)
                continue
            try:
                esperados = p_construir_generadores(
                    circuito, publico(circuito, circuito["witness"]), orden)
            except (ValueError, KeyError, IndexError):
                fallos.append("%s: circuito invalido" % etiqueta)
                continue
            if generadores != esperados:
                fallos.append("%s: generadores no derivan del circuito"
                              % etiqueta)
        max_pasos = entrada.get("max_pasos")
        if (not isinstance(max_pasos, int) or isinstance(max_pasos, bool)
                or max_pasos < 0):
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado invalido" % etiqueta)
            continue
        k = n_dimension(generadores)
        if resultado.get("dimension") != k:
            fallos.append("%s: dimension no coincide" % etiqueta)
        if resultado.get("max_pasos") != max_pasos:
            fallos.append("%s: max_pasos no coincide" % etiqueta)
        estado = resultado.get("estado")
        try:
            if estado == "insatisfacible_clausura":
                if resultado.get("identidad_verificada") is not True:
                    fallos.append("%s: identidad no declarada" % etiqueta)
                cofactores = n_deserializar_sistema(
                    resultado.get("cofactores"), p)
                if not n_verificar_identidad(generadores, cofactores, p):
                    fallos.append("%s: la identidad no verifica" % etiqueta)
                G = p_buchberger(generadores, p, max_pasos)
                if resultado.get("base_reducida") != p_serializar_base(G):
                    fallos.append("%s: base reducida no recomputa" % etiqueta)
                if not any(n_es_uno(g, k) for g in G):
                    fallos.append("%s: la base no contiene 1" % etiqueta)
                if resultado.get("dimension_cociente") != 0:
                    fallos.append("%s: dimension_cociente no es 0" % etiqueta)
                if resultado.get("soluciones_fp") != []:
                    fallos.append("%s: soluciones_fp no es vacia" % etiqueta)
            elif estado == "sin_solucion_fp_sin_certificado":
                if resultado.get("cofactores") is not None:
                    fallos.append("%s: no debe haber cofactores" % etiqueta)
                if resultado.get("identidad_verificada") is not None:
                    fallos.append("%s: identidad debe ser nula" % etiqueta)
                G = p_buchberger(generadores, p, max_pasos)
                if resultado.get("base_reducida") != p_serializar_base(G):
                    fallos.append("%s: base reducida no recomputa" % etiqueta)
                if any(n_es_uno(g, k) for g in G):
                    fallos.append("%s: la base no deberia contener 1"
                                  % etiqueta)
                dimension = p_dimension_cociente(G, k, p)
                if (dimension is None
                        or resultado.get("dimension_cociente") != dimension):
                    fallos.append("%s: dimension_cociente no recomputa"
                                  % etiqueta)
                if n_soluciones_fp(generadores, k, p) != []:
                    fallos.append("%s: hay solucion en F_p" % etiqueta)
                if resultado.get("soluciones_fp") != []:
                    fallos.append("%s: soluciones_fp no es vacia" % etiqueta)
            elif estado == "presupuesto_agotado":
                if resultado.get("cofactores") is not None:
                    fallos.append("%s: no debe haber cofactores" % etiqueta)
                if resultado.get("base_reducida") is not None:
                    fallos.append("%s: no debe haber base" % etiqueta)
                try:
                    p_buchberger(generadores, p, max_pasos)
                except ValueError:
                    pass
                else:
                    fallos.append("%s: el presupuesto no se agoto" % etiqueta)
            elif estado == "satisfacible":
                if resultado.get("cofactores") is not None:
                    fallos.append("%s: no debe haber cofactores" % etiqueta)
                if n_soluciones_fp(generadores, k, p) is None:
                    fallos.append("%s: no se pudo recomputar" % etiqueta)
            elif estado == "indeterminado":
                if resultado.get("cofactores") is not None:
                    fallos.append("%s: no debe haber cofactores" % etiqueta)
            else:
                fallos.append("%s: estado desconocido %r" % (etiqueta, estado))
        except (ValueError, ZeroDivisionError, IndexError):
            fallos.append("%s: no recomputa" % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("nullstellensatz: nombres repetidos")
    if set(vistos) != NOMBRES_NULLSTELLENSATZ:
        fallos.append("nullstellensatz: faltan o sobran casos")


def mv_deserializar(sistema):
    if not isinstance(sistema, list) or not sistema:
        raise ValueError("sistema invalido")
    F = []
    for f in sistema:
        if not isinstance(f, list):
            raise ValueError("polinomio invalido")
        g = {}
        for termino in f:
            if (not isinstance(termino, list) or len(termino) != 2
                    or not isinstance(termino[0], list)
                    or not all(type(e) is int and e >= 0
                               for e in termino[0])
                    or type(termino[1]) is not int):
                raise ValueError("termino invalido")
            g[tuple(termino[0])] = termino[1]
        F.append(g)
    return F


def mv_evaluar(f, valores, modulo):
    acc = 0
    for monomio, coef in f.items():
        termino = coef
        for valor, exponente in zip(valores, monomio):
            if exponente:
                termino *= pow(valor, exponente, modulo)
        acc = (acc + termino) % modulo
    return acc


def mv_derivada(f, j):
    g = {}
    for monomio, coef in f.items():
        exponente = monomio[j]
        if exponente:
            nuevo = list(monomio)
            nuevo[j] -= 1
            nuevo = tuple(nuevo)
            g[nuevo] = g.get(nuevo, 0) + coef * exponente
    return {m: c for m, c in g.items() if c}


def mv_jacobiano(F, valores, p):
    n = len(valores)
    return [[mv_evaluar(mv_derivada(f, j), valores, p) for j in range(n)]
            for f in F]


def mv_determinante(M, p):
    n = len(M)
    A = [[x % p for x in fila] for fila in M]
    det = 1
    for col in range(n):
        pivote = None
        for i in range(col, n):
            if A[i][col]:
                pivote = i
                break
        if pivote is None:
            return 0
        if pivote != col:
            A[col], A[pivote] = A[pivote], A[col]
            det = (-det) % p
        det = (det * A[col][col]) % p
        inverso = inv_mod(A[col][col], p)
        A[col] = [(x * inverso) % p for x in A[col]]
        for i in range(col + 1, n):
            if A[i][col]:
                factor = A[i][col]
                A[i] = [(x - factor * y) % p
                        for x, y in zip(A[i], A[col])]
    return det


def mv_levantar(F, p, e, base):
    n = len(base)
    w = [x % p for x in base]
    for r in range(1, e):
        modulo = p ** r
        siguiente = p ** (r + 1)
        Fw = [mv_evaluar(f, w, siguiente) for f in F]
        if any(valor % modulo for valor in Fw):
            raise ValueError("la base no es solucion modulo p**r")
        cocientes = [(Fw[i] // modulo) % p for i in range(n)]
        J = mv_jacobiano(F, w, p)
        solucion = resolver(J, [(-c) % p for c in cocientes], p)
        if solucion is None:
            raise ValueError("el jacobiano dejo de ser invertible")
        delta = solucion[0]
        w = [(w[i] + delta[i] * modulo) % siguiente for i in range(n)]
    return w


def verificar_hensel_multivariado(h, fallos):
    if not isinstance(h, dict):
        fallos.append("hensel_multivariado ausente")
        return
    p, e = h.get("p"), h.get("e")
    if type(p) is not int or not es_primo(p):
        fallos.append("hensel_multivariado: p invalido")
        return
    if type(e) is not int or e < 1 or e > 3:
        fallos.append("hensel_multivariado: e invalido")
        return
    modulo = p ** e
    if modulo > 2000000:
        fallos.append("hensel_multivariado: modulo demasiado grande")
        return
    unico = h.get("unico")
    if not isinstance(unico, dict):
        fallos.append("hensel_multivariado: falta unico")
    else:
        try:
            sistema = mv_deserializar(unico.get("sistema"))
        except ValueError:
            fallos.append("hensel_multivariado unico: sistema invalido")
        else:
            base = unico.get("base")
            if (not isinstance(base, list) or len(base) != len(sistema)
                    or not all(type(x) is int for x in base)):
                fallos.append("hensel_multivariado unico: base invalida")
            else:
                J = mv_jacobiano(sistema, base, p)
                det = mv_determinante(J, p)
                if unico.get("jacobiano_mod_p") != J:
                    fallos.append("hensel_multivariado unico: jacobiano no recomputa")
                if unico.get("det_mod_p") != det:
                    fallos.append("hensel_multivariado unico: det no recomputa")
                if det == 0:
                    fallos.append("hensel_multivariado unico: jacobiano singular")
                else:
                    if any(mv_evaluar(f, base, p) for f in sistema):
                        fallos.append("hensel_multivariado unico: base invalida")
                    try:
                        levantamiento = mv_levantar(sistema, p, e, base)
                    except ValueError:
                        fallos.append("hensel_multivariado unico: no levanta")
                    else:
                        if unico.get("levantamiento") != levantamiento:
                            fallos.append(
                                "hensel_multivariado unico: levantamiento no recomputa")
                        if any(mv_evaluar(f, levantamiento, modulo)
                               for f in sistema):
                            fallos.append(
                                "hensel_multivariado unico: levantamiento no anula")
                        if any(levantamiento[i] % p != base[i] % p
                               for i in range(len(base))):
                            fallos.append(
                                "hensel_multivariado unico: no es congruente")
                        if unico.get("verificado") is not True:
                            fallos.append(
                                "hensel_multivariado unico: no declarado")
    singular = h.get("singular")
    if not isinstance(singular, dict):
        fallos.append("hensel_multivariado: falta singular")
    else:
        try:
            sistema = mv_deserializar(singular.get("sistema"))
        except ValueError:
            fallos.append("hensel_multivariado singular: sistema invalido")
        else:
            base = singular.get("base")
            if (not isinstance(base, list) or len(base) != len(sistema)
                    or not all(type(x) is int for x in base)):
                fallos.append("hensel_multivariado singular: base invalida")
            else:
                J = mv_jacobiano(sistema, base, p)
                det = mv_determinante(J, p)
                if singular.get("jacobiano_mod_p") != J:
                    fallos.append(
                        "hensel_multivariado singular: jacobiano no recomputa")
                if singular.get("det_mod_p") != 0 or det != 0:
                    fallos.append(
                        "hensel_multivariado singular: det no es cero")
                if any(mv_evaluar(f, base, p) for f in sistema):
                    fallos.append("hensel_multivariado singular: base invalida")
                fantasmas = singular.get("testigos_fantasma")
                if not isinstance(fantasmas, dict):
                    fallos.append(
                        "hensel_multivariado singular: faltan testigos")
                else:
                    if (fantasmas.get("p") != p
                            or fantasmas.get("e") != e
                            or fantasmas.get("modulo") != modulo):
                        fallos.append(
                            "hensel_multivariado singular: parametros no coinciden")
                    testigos = fantasmas.get("testigos")
                    if (not isinstance(testigos, list)
                            or not all(isinstance(w, list) and len(w) == len(base)
                                       and all(type(x) is int for x in w)
                                       for w in testigos)):
                        fallos.append(
                            "hensel_multivariado singular: testigos invalidos")
                    else:
                        if fantasmas.get("cantidad") != len(testigos):
                            fallos.append(
                                "hensel_multivariado singular: cantidad no coincide")
                        if len(testigos) != p:
                            fallos.append(
                                "hensel_multivariado singular: no hay p testigos")
                        if len({tuple(w) for w in testigos}) != len(testigos):
                            fallos.append(
                                "hensel_multivariado singular: testigos repetidos")
                        if any(mv_evaluar(f, w, modulo) for w in testigos
                               for f in sistema):
                            fallos.append(
                                "hensel_multivariado singular: testigo no anula")
                        for w in testigos:
                            if any(w[i] % p != base[i] % p
                                   for i in range(len(base))):
                                fallos.append(
                                    "hensel_multivariado singular: testigo no congruente")
                                break
                        if (fantasmas.get("verificado") is not True):
                            fallos.append(
                                "hensel_multivariado singular: no declarado")
                        unica = fantasmas.get("solucion_unica_mod_p")
                        if p * p <= LIMITE_ENUMERACION:
                            soluciones = [
                                [x, y] for x in range(p) for y in range(p)
                                if all(mv_evaluar(f, [x, y], p) == 0
                                       for f in sistema)]
                            if unica != soluciones:
                                fallos.append(
                                    "hensel_multivariado singular: solucion mod p no recomputa")
                            if len(soluciones) != 1:
                                fallos.append(
                                    "hensel_multivariado singular: no es unica mod p")


def derivada(coefs):
    return [i * coefs[i] for i in range(1, len(coefs))]


def raices_mod(coefs, m):
    return [x for x in range(m) if evaluar_polinomio(coefs, x, m) == 0]


def verificar_hensel(h, fallos):
    if not isinstance(h, dict):
        fallos.append("hensel no es objeto")
        return
    p, k = h.get("p"), h.get("k")
    if type(p) is not int or type(k) is not int or p < 2 or k < 1:
        fallos.append("hensel: p/k invalidos")
        return
    modulo = p ** k
    if modulo > 1000000:
        fallos.append("hensel: modulo demasiado grande para el verificador")
        return
    unico = h.get("unico")
    if not isinstance(unico, dict):
        fallos.append("hensel: falta unico")
    else:
        coefs = unico.get("coefs")
        if (not isinstance(coefs, list) or len(coefs) < 2
                or not all(type(c) is int for c in coefs)):
            fallos.append("hensel unico: coeficientes invalidos")
        else:
            rp = unico.get("raiz_mod_p")
            rk = unico.get("raiz_mod_pk")
            if type(rp) is not int or type(rk) is not int:
                fallos.append("hensel unico: raices invalidas")
            else:
                if evaluar_polinomio(coefs, rp, p) != 0:
                    fallos.append("hensel unico: raiz_mod_p no anula")
                d = derivada(coefs)
                if evaluar_polinomio(d, rp, p) == 0:
                    fallos.append("hensel unico: derivada nula modulo p")
                if evaluar_polinomio(coefs, rk, modulo) != 0:
                    fallos.append("hensel unico: raiz_mod_pk no anula")
                if rk % p != rp % p:
                    fallos.append("hensel unico: la raiz no es congruente")
                congruentes = [x for x in raices_mod(coefs, modulo)
                               if x % p == rp % p]
                if len(congruentes) != 1:
                    fallos.append("hensel unico: hay %d levantamientos"
                                  % len(congruentes))
                if (unico.get("raices_congruentes") != 1
                        or unico.get("verificado") is not True):
                    fallos.append("hensel unico: certificado no declarado")
    multiple = h.get("multiple")
    if not isinstance(multiple, dict):
        fallos.append("hensel: falta multiple")
    else:
        coefs = multiple.get("coefs")
        if (not isinstance(coefs, list) or len(coefs) < 2
                or not all(type(c) is int for c in coefs)):
            fallos.append("hensel multiple: coeficientes invalidos")
        else:
            rp = multiple.get("raiz_mod_p")
            if type(rp) is not int or evaluar_polinomio(coefs, rp, p) != 0:
                fallos.append("hensel multiple: raiz_mod_p invalida")
            d = derivada(coefs)
            if type(rp) is int and evaluar_polinomio(d, rp, p) != 0:
                fallos.append("hensel multiple: la raiz no es multiple")
            total = len(raices_mod(coefs, modulo))
            if multiple.get("raices_mod_pk") != total:
                fallos.append("hensel multiple: el conteo no recomputa")
            if total < 2:
                fallos.append("hensel multiple: no hay multiplicidad")


NOMBRES_IMPLICACION = {
    "implicado_ideal_x2_yx",
    "implicado_radical_x2_yx",
    "no_implicado_x_menos_1",
    "presupuesto_implicacion",
}


def v_dimension(generadores):
    for f in generadores:
        if f:
            return len(next(iter(f)))
    return 0


def v_evaluar(f, punto, p):
    total = 0
    for monomio, coef in f.items():
        termino = coef % p
        for valor, exponente in zip(punto, monomio):
            if exponente:
                termino = (termino * pow(valor, exponente, p)) % p
        total = (total + termino) % p
    return total


def v_elevar(f):
    return {monomio + (0,): coef for monomio, coef in f.items()}


def v_suma_productos(generadores, cofactores, p):
    if len(generadores) != len(cofactores):
        raise ValueError("longitudes incompatibles")
    total = {}
    for f, h in zip(generadores, cofactores):
        total = p_sumar(total, p_multiplicar(f, h, p), p)
    return total


def verificar_implicacion(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("implicacion ausente")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("implicacion: entrada no es objeto")
            continue
        nombre = entrada.get("nombre")
        vistos.append(nombre)
        etiqueta = "implicacion %s" % nombre
        p = entrada.get("p")
        if type(p) is not int or not es_primo(p):
            fallos.append("%s: p invalido" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(entrada.get("generadores"), p)
            objetivo = n_deserializar_polinomio(entrada.get("objetivo"), p)
        except ValueError:
            fallos.append("%s: datos invalidos" % etiqueta)
            continue
        k = v_dimension(generadores + [objetivo])
        if any(len(m) != k for f in generadores + [objetivo] for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        max_pasos = entrada.get("max_pasos")
        if type(max_pasos) is not int or max_pasos < 0:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado invalido" % etiqueta)
            continue
        if resultado.get("dimension") != k:
            fallos.append("%s: dimension no coincide" % etiqueta)
        estado = resultado.get("estado")
        try:
            if estado in ("implicado_ideal", "implicado_radical"):
                cofactores = n_deserializar_sistema(
                    resultado.get("cofactores"), p)
                if len(cofactores) != len(generadores):
                    fallos.append("%s: cofactores incompletos" % etiqueta)
                    continue
                if resultado.get("identidad_verificada") is not True:
                    fallos.append("%s: identidad no declarada" % etiqueta)
                if estado == "implicado_ideal":
                    total = v_suma_productos(
                        generadores, cofactores, p)
                    if total != objetivo:
                        fallos.append(
                            "%s: la combinacion no da el objetivo" % etiqueta)
                    if resultado.get("tipo_certificado") != "ideal":
                        fallos.append("%s: tipo de certificado invalido"
                                      % etiqueta)
                    if resultado.get("testigo") is not None:
                        fallos.append("%s: no debe haber testigo" % etiqueta)
                else:
                    if resultado.get("tipo_certificado") != "rabinowitsch":
                        fallos.append("%s: tipo de certificado invalido"
                                      % etiqueta)
                    if resultado.get("dimension_extension") != k + 1:
                        fallos.append("%s: dimension de extension invalida"
                                      % etiqueta)
                    cofactor_rab = n_deserializar_polinomio(
                        resultado.get("cofactor_rabinowitsch"), p)
                    if len(cofactor_rab) and any(
                            len(m) != k + 1 for m in cofactor_rab):
                        fallos.append("%s: cofactor de Rabinowitsch invalido"
                                      % etiqueta)
                        continue
                    elevados = [v_elevar(f) for f in generadores]
                    g = v_elevar(objetivo)
                    t = p_variable(k, k + 1)
                    uno = p_constante(1, k + 1, p)
                    rabinowitsch = p_restar(
                        uno, p_multiplicar(t, g, p), p)
                    total = v_suma_productos(
                        elevados, cofactores, p)
                    total = p_sumar(total, p_multiplicar(
                        rabinowitsch, cofactor_rab, p), p)
                    if total != uno:
                        fallos.append(
                            "%s: el testigo de Rabinowitsch no da 1"
                            % etiqueta)
            elif estado == "no_implicado":
                testigo = resultado.get("testigo")
                if (not isinstance(testigo, list) or len(testigo) != k
                        or not all(type(x) is int and 0 <= x < p
                                   for x in testigo)):
                    fallos.append("%s: testigo invalido" % etiqueta)
                    continue
                if any(v_evaluar(f, testigo, p) for f in generadores):
                    fallos.append("%s: el testigo no anula el ideal"
                                  % etiqueta)
                valor = v_evaluar(objetivo, testigo, p)
                if valor == 0:
                    fallos.append("%s: el testigo no refuta el objetivo"
                                  % etiqueta)
                if resultado.get("valor_objetivo") != valor:
                    fallos.append("%s: valor_objetivo no recomputa"
                                  % etiqueta)
                if resultado.get("tipo_certificado") != "evaluacion":
                    fallos.append("%s: tipo de certificado invalido"
                                  % etiqueta)
                if resultado.get("cofactores") is not None:
                    fallos.append("%s: no debe haber cofactores" % etiqueta)
            elif estado == "presupuesto_agotado":
                if resultado.get("cofactores") is not None:
                    fallos.append("%s: no debe haber cofactores" % etiqueta)
                if resultado.get("base_reducida") is not None:
                    fallos.append("%s: no debe haber base" % etiqueta)
                if resultado.get("identidad_verificada") is not None:
                    fallos.append("%s: identidad debe ser nula" % etiqueta)
                try:
                    p_buchberger(generadores, p, max_pasos)
                except ValueError:
                    pass
                else:
                    fallos.append("%s: el presupuesto no se agoto" % etiqueta)
            else:
                fallos.append("%s: estado desconocido %r" % (etiqueta, estado))
        except (ValueError, ZeroDivisionError, IndexError, KeyError):
            fallos.append("%s: no recomputa" % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("implicacion: nombres repetidos")
    if set(vistos) != NOMBRES_IMPLICACION:
        fallos.append("implicacion: faltan o sobran casos")


NOMBRES_OBSTRUCCION = {
    "obstruccion_lineal_p2",
    "ramificacion_residuo",
    "ramificacion_no_residuo",
    "ramificacion_cero",
    "cuspide_p3",
}


def v_rango(A, p):
    return len(rref(A, p)[1])


def v_nucleo(A, p):
    if not A:
        return []
    R, pivotes = rref(A, p)
    n = len(A[0])
    libres = [j for j in range(n) if j not in pivotes]
    base = []
    for j in libres:
        v = [0] * n
        v[j] = 1
        for i, col in enumerate(pivotes):
            v[col] = (-R[i][j]) % p
        base.append(v)
    return base


def v_c_mod_p(F, base, p):
    valores = [mv_evaluar(f, base, p ** 3) for f in F]
    if any(valor % p for valor in valores):
        raise ValueError("la base no anula modulo p")
    return [(valor // p) % p for valor in valores]


def v_t_ramas(F, p, base, J, particular, nucleo):
    """Parametros ``t`` para los que existe levantamiento a ``p^3``."""
    r = len(nucleo)
    soluciones = []
    for t in itertools.product(range(p), repeat=r):
        u = [(particular[j]
              + sum(t[k] * nucleo[k][j] for k in range(r))) % p
             for j in range(len(particular))]
        w1 = [(base[j] + p * u[j]) % (p * p) for j in range(len(base))]
        valores = [mv_evaluar(f, w1, p ** 3) for f in F]
        if any(valor % (p * p) for valor in valores):
            continue
        d = [(valor // (p * p)) % p for valor in valores]
        if resolver(J, [(-x) % p for x in d], p) is not None:
            soluciones.append(tuple(t))
    return soluciones


def v_grado(coeficientes, p):
    coefs = [c % p for c in coeficientes]
    while coefs and coefs[-1] == 0:
        coefs.pop()
    return len(coefs) - 1


def v_evaluar_univariado(coeficientes, x, p):
    total = 0
    for coef in reversed(coeficientes):
        total = (total * x + coef) % p
    return total


def verificar_obstruccion(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("obstruccion_p_adica ausente")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("obstruccion: entrada no es objeto")
            continue
        nombre = entrada.get("nombre")
        vistos.append(nombre)
        etiqueta = "obstruccion %s" % nombre
        p = entrada.get("p")
        if type(p) is not int or not es_primo(p):
            fallos.append("%s: p invalido" % etiqueta)
            continue
        try:
            F = mv_deserializar(entrada.get("sistema"))
        except ValueError:
            fallos.append("%s: sistema invalido" % etiqueta)
            continue
        base = entrada.get("base")
        if (not isinstance(base, list) or not base
                or not all(type(x) is int for x in base)):
            fallos.append("%s: base invalida" % etiqueta)
            continue
        n = len(base)
        if any(len(m) != n for f in F for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        base = [x % p for x in base]
        if any(mv_evaluar(f, base, p) for f in F):
            fallos.append("%s: la base no anula modulo p" % etiqueta)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado invalido" % etiqueta)
            continue
        if resultado.get("p") != p or resultado.get("base") != base:
            fallos.append("%s: parametros no coinciden" % etiqueta)
        J = mv_jacobiano(F, base, p)
        if resultado.get("jacobiano_mod_p") != J:
            fallos.append("%s: jacobiano no recomputa" % etiqueta)
            continue
        rango = v_rango(J, p)
        if resultado.get("rango_jacobiano") != rango:
            fallos.append("%s: rango no recomputa" % etiqueta)
        if resultado.get("nulidad_jacobiano") != n - rango:
            fallos.append("%s: nulidad no recomputa" % etiqueta)
        try:
            c = v_c_mod_p(F, base, p)
        except ValueError:
            fallos.append("%s: no se pudo recomputar c" % etiqueta)
            continue
        nivel2 = resultado.get("nivel_p2")
        nivel3 = resultado.get("nivel_p3")
        if not isinstance(nivel2, dict):
            fallos.append("%s: falta nivel_p2" % etiqueta)
            continue
        if nivel2.get("c") != c:
            fallos.append("%s: c no recomputa" % etiqueta)
        estado2 = nivel2.get("estado")
        if estado2 == "obstruccion_lineal_p2":
            lam = nivel2.get("testigo_dual")
            if (not isinstance(lam, list) or len(lam) != len(F)
                    or not all(type(x) is int and 0 <= x < p for x in lam)):
                fallos.append("%s: testigo dual invalido" % etiqueta)
                continue
            producto_j = [
                sum(lam[i] * J[i][j] for i in range(len(J))) % p
                for j in range(n)]
            if any(producto_j):
                fallos.append("%s: el testigo dual no anula J" % etiqueta)
            if nivel2.get("producto_dual_jacobiano") != producto_j:
                fallos.append("%s: producto dual J no recomputa" % etiqueta)
            valor = sum(x * y for x, y in zip(lam, c)) % p
            if valor == 0:
                fallos.append("%s: el testigo dual no separa c" % etiqueta)
            if nivel2.get("producto_dual_c") != valor:
                fallos.append("%s: producto dual c no recomputa" % etiqueta)
            if nivel2.get("identidad_verificada") is not True:
                fallos.append("%s: obstruccion no declarada" % etiqueta)
            if resolver(J, [(-x) % p for x in c], p) is not None:
                fallos.append("%s: el sistema lineal era compatible"
                              % etiqueta)
            if nivel3 is not None:
                fallos.append("%s: no debe haber analisis en p^3" % etiqueta)
        elif estado2 == "compatible_p2":
            solucion = resolver(J, [(-x) % p for x in c], p)
            if solucion is None:
                fallos.append("%s: el sistema lineal no era compatible"
                              % etiqueta)
                continue
            particular = nivel2.get("levantamiento_particular")
            nucleo = nivel2.get("base_kernel")
            if (not isinstance(particular, list) or len(particular) != n
                    or not all(type(x) is int for x in particular)):
                fallos.append("%s: levantamiento particular invalido"
                              % etiqueta)
                continue
            particular = [x % p for x in particular]
            if any((sum(J[i][j] * particular[j] for j in range(n))
                    + c[i]) % p for i in range(len(J))):
                fallos.append("%s: el particular no resuelve J u = -c"
                              % etiqueta)
            if (not isinstance(nucleo, list)
                    or not all(isinstance(v, list) and len(v) == n
                               and all(type(x) is int for x in v)
                               for v in nucleo)):
                fallos.append("%s: base del nucleo invalida" % etiqueta)
                continue
            nucleo = [[x % p for x in v] for v in nucleo]
            if nivel2.get("dimension_kernel") != len(nucleo):
                fallos.append("%s: dimension del nucleo no coincide"
                              % etiqueta)
            if len(nucleo) != n - rango:
                fallos.append("%s: el nucleo no tiene la nulidad"
                              % etiqueta)
            if v_rango(nucleo, p) != len(nucleo):
                fallos.append("%s: la base del nucleo es dependiente"
                              % etiqueta)
            for v in nucleo:
                if any(sum(J[i][j] * v[j] for j in range(n)) % p
                       for i in range(len(J))):
                    fallos.append("%s: un vector del nucleo no anula J"
                                  % etiqueta)
                    break
            if nivel2.get("verificado") is not True:
                fallos.append("%s: compatibilidad no declarada" % etiqueta)
            if not isinstance(nivel3, dict):
                fallos.append("%s: falta nivel_p3" % etiqueta)
                continue
            estado3 = nivel3.get("estado")
            if estado3 == "presupuesto_agotado":
                if p ** len(nucleo) <= nivel3.get("max_ramas", 0):
                    fallos.append("%s: el presupuesto no se agoto"
                                  % etiqueta)
                continue
            if estado3 not in ("ramificacion", "sin_ramificacion"):
                fallos.append("%s: estado p^3 desconocido" % etiqueta)
                continue
            if len(nucleo) > 6 or p ** len(nucleo) > LIMITE_ENUMERACION:
                fallos.append("%s: ramificacion no verificable" % etiqueta)
                continue
            esperados = v_t_ramas(F, p, base, J, particular, nucleo)
            ramas = nivel3.get("ramas")
            if not isinstance(ramas, list):
                fallos.append("%s: ramas invalidas" % etiqueta)
                continue
            emitidos = []
            for rama in ramas:
                if not isinstance(rama, dict):
                    fallos.append("%s: rama no es objeto" % etiqueta)
                    break
                t = rama.get("parametros")
                u = rama.get("u")
                v = rama.get("v")
                w = rama.get("w")
                if (not isinstance(t, list) or len(t) != len(nucleo)
                        or not all(type(x) is int and 0 <= x < p for x in t)
                        or not isinstance(u, list) or len(u) != n
                        or not isinstance(v, list) or len(v) != n
                        or not isinstance(w, list) or len(w) != n
                        or not all(type(x) is int for x in u + v + w)):
                    fallos.append("%s: rama mal formada" % etiqueta)
                    break
                emitidos.append(tuple(t))
                u_esperado = [(particular[j]
                               + sum(t[k] * nucleo[k][j]
                                     for k in range(len(nucleo)))) % p
                              for j in range(n)]
                if u != u_esperado:
                    fallos.append("%s: u no deriva de los parametros"
                                  % etiqueta)
                w_esperado = [(base[j] + p * u[j] + p * p * v[j]) % (p ** 3)
                              for j in range(n)]
                if w != w_esperado:
                    fallos.append("%s: w no deriva de base/u/v" % etiqueta)
                if any(mv_evaluar(f, w, p ** 3) for f in F):
                    fallos.append("%s: la rama no anula en p^3" % etiqueta)
            if len(set(emitidos)) != len(emitidos):
                fallos.append("%s: ramas repetidas" % etiqueta)
            if sorted(emitidos) != sorted(esperados):
                fallos.append("%s: las ramas no recomputan" % etiqueta)
            if nivel3.get("cantidad_ramas") != len(ramas):
                fallos.append("%s: cantidad_ramas no coincide" % etiqueta)
            if nivel3.get("dimension_libre") != len(nucleo):
                fallos.append("%s: dimension_libre no coincide" % etiqueta)
            if nivel3.get("verificado") is not True:
                fallos.append("%s: ramificacion no declarada" % etiqueta)
            if estado3 == "ramificacion" and not ramas:
                fallos.append("%s: ramificacion sin ramas" % etiqueta)
            if estado3 == "sin_ramificacion" and ramas:
                fallos.append("%s: hay ramas sin ramificacion" % etiqueta)
            polinomio = nivel3.get("polinomio_proyectado")
            if polinomio is not None:
                coeficientes = polinomio.get("coeficientes")
                if (not isinstance(coeficientes, list) or not coeficientes
                        or not all(type(x) is int for x in coeficientes)):
                    fallos.append("%s: polinomio proyectado invalido"
                                  % etiqueta)
                else:
                    grado = v_grado(coeficientes, p)
                    if polinomio.get("grado") != grado:
                        fallos.append("%s: grado proyectado no coincide"
                                      % etiqueta)
                    raices = sorted(
                        t for t in range(p)
                        if v_evaluar_univariado(coeficientes, t, p) == 0)
                    if polinomio.get("raices") != raices:
                        fallos.append("%s: raices proyectadas no recomputan"
                                      % etiqueta)
                    proyectadas = sorted(
                        t[0] for t in set(esperados)) if nucleo else []
                    if raices != proyectadas:
                        fallos.append("%s: las raices no son las ramas"
                                      % etiqueta)
                    clasificacion = nivel3.get("clasificacion")
                    if grado == 2:
                        a, b, cc = (coeficientes[2], coeficientes[1],
                                    coeficientes[0])
                        discriminante = (b * b - 4 * a * cc) % p
                        if nivel3.get("discriminante_mod_p") != discriminante:
                            fallos.append(
                                "%s: discriminante no recomputa" % etiqueta)
                        if clasificacion != "cuadratica":
                            fallos.append("%s: clasificacion no es cuadratica"
                                          % etiqueta)
                    elif grado == 1:
                        if clasificacion != "lineal":
                            fallos.append("%s: clasificacion no es lineal"
                                          % etiqueta)
                    elif clasificacion != "trivial":
                        fallos.append("%s: clasificacion no es trivial"
                                      % etiqueta)
            else:
                clasificacion = nivel3.get("clasificacion")
                if len(nucleo) == 0 and clasificacion != "trivial":
                    fallos.append("%s: clasificacion trivial esperada"
                                  % etiqueta)
                if len(nucleo) >= 2 and clasificacion != "enumeracion":
                    fallos.append("%s: clasificacion por enumeracion esperada"
                                  % etiqueta)
        else:
            fallos.append("%s: estado de nivel_p2 desconocido %r"
                          % (etiqueta, estado2))
    if len(set(vistos)) != len(vistos):
        fallos.append("obstruccion: nombres repetidos")
    if set(vistos) != NOMBRES_OBSTRUCCION:
        fallos.append("obstruccion: faltan o sobran casos")


NOMBRES_CIRCUITOS_BINARIOS = {
    "num2bits3_vulnerable_bn254",
    "num2bits3_blindado_bn254",
}
R1CS_MAGIC = b"r1cs"
R1CS_PRIMO_BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617


def rb_u32(datos, pos):
    if pos + 4 > len(datos):
        raise ValueError("r1cs truncado")
    return int.from_bytes(datos[pos:pos + 4], "little")


def rb_u64(datos, pos):
    if pos + 8 > len(datos):
        raise ValueError("r1cs truncado")
    return int.from_bytes(datos[pos:pos + 8], "little")


def rb_campo(datos, pos, n):
    if pos + n > len(datos):
        raise ValueError("r1cs truncado")
    return int.from_bytes(datos[pos:pos + n], "little")


def rb_parsear(datos):
    if not isinstance(datos, (bytes, bytearray)) or len(datos) < 12:
        raise ValueError("r1cs truncado")
    datos = bytes(datos)
    if datos[:4] != R1CS_MAGIC:
        raise ValueError("magic invalido")
    if rb_u32(datos, 4) != 1:
        raise ValueError("version invalida")
    n_sec = rb_u32(datos, 8)
    if not 1 <= n_sec <= 16:
        raise ValueError("secciones invalidas")
    pos = 12
    directorio = {}
    for _ in range(n_sec):
        tipo = rb_u32(datos, pos)
        pos += 4
        tam = rb_u64(datos, pos)
        pos += 8
        if tipo not in (1, 2, 3) or tipo in directorio:
            raise ValueError("seccion invalida")
        if tam > len(datos) - pos:
            raise ValueError("seccion excede el archivo")
        directorio[tipo] = (pos, tam)
        pos += tam
    if pos != len(datos) or 1 not in directorio or 2 not in directorio:
        raise ValueError("directorio invalido")
    ini, tam = directorio[1]
    cab = datos[ini:ini + tam]
    if len(cab) < 4:
        raise ValueError("cabecera truncada")
    n8 = rb_u32(cab, 0)
    if not 1 <= n8 <= 256 or len(cab) != 32 + n8:
        raise ValueError("field_size invalido")
    p = rb_campo(cab, 4, n8)
    if p < 2 or p % 2 == 0 or not es_primo(p):
        raise ValueError("primo invalido")
    if p >= 1 << (8 * n8) or p < 1 << (8 * (n8 - 1)):
        raise ValueError("primo incompatible con field_size")
    q = 4 + n8
    n_wires = rb_u32(cab, q)
    q += 4
    n_pub_out = rb_u32(cab, q)
    q += 4
    n_pub_in = rb_u32(cab, q)
    q += 4
    n_prv_in = rb_u32(cab, q)
    q += 4
    n_labels = rb_u64(cab, q)
    q += 8
    n_constraints = rb_u32(cab, q)
    q += 4
    if q != len(cab):
        raise ValueError("cabecera con bytes sobrantes")
    if n_wires < 1 or 1 + n_pub_out + n_pub_in + n_prv_in > n_wires:
        raise ValueError("descomposicion de cables invalida")
    if not 0 < n_labels <= n_wires:
        raise ValueError("nLabels invalido")
    ini, tam = directorio[2]
    sec = datos[ini:ini + tam]
    pos2 = 0
    restricciones = []
    for _ in range(n_constraints):
        restriccion = {}
        for campo in ("A", "B", "C"):
            if pos2 + 4 > len(sec):
                raise ValueError("restricciones truncadas")
            n_terminos = rb_u32(sec, pos2)
            pos2 += 4
            if n_terminos > n_wires:
                raise ValueError("demasiados terminos")
            terminos = []
            vistos = set()
            for _ in range(n_terminos):
                if pos2 + 4 + n8 > len(sec):
                    raise ValueError("restricciones truncadas")
                wire = rb_u32(sec, pos2)
                pos2 += 4
                coef = rb_campo(sec, pos2, n8)
                pos2 += n8
                if wire >= n_wires or wire in vistos or coef >= p:
                    raise ValueError("termino invalido")
                vistos.add(wire)
                if coef:
                    terminos.append((wire, coef))
            restriccion[campo] = terminos
        restricciones.append(restriccion)
    if pos2 != len(sec):
        raise ValueError("restricciones con bytes sobrantes")
    etiquetas = None
    if 3 in directorio:
        ini, tam = directorio[3]
        wl = datos[ini:ini + tam]
        if rb_u64(wl, 0) != n_wires or len(wl) != 8 + 8 * n_wires:
            raise ValueError("wire2label invalido")
        etiquetas = []
        for i in range(n_wires):
            etiqueta = rb_u64(wl, 8 + 8 * i)
            if etiqueta >= n_labels:
                raise ValueError("label_id fuera de rango")
            etiquetas.append(etiqueta)
    return {
        "field_size": n8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": n_pub_out,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_labels": n_labels,
        "n_constraints": n_constraints,
        "restricciones": restricciones,
        "wire2label": etiquetas,
    }


def rb_circuito(binario, witness):
    p = binario["p"]
    n = binario["n_wires"]
    n_pub = 1 + binario["n_pub_out"] + binario["n_pub_in"]
    restricciones = []
    for r in binario["restricciones"]:
        densa = {}
        for campo in ("A", "B", "C"):
            fila = [0] * n
            for wire, coef in r[campo]:
                fila[wire] = coef % p
            densa[campo] = fila
        restricciones.append(densa)
    if (not isinstance(witness, list) or len(witness) != n
            or not all(type(x) is int and 0 <= x < p for x in witness)
            or witness[0] % p != 1):
        raise ValueError("testigo invalido")
    return {
        "p": p,
        "n_vars": n,
        "n_pub": n_pub,
        "restricciones": restricciones,
        "witness": list(witness),
    }


def rb_parsear_sym(texto):
    if not isinstance(texto, str):
        raise ValueError(".sym invalido")
    simbolos = []
    etiquetas = set()
    cables = set()
    for linea in texto.splitlines():
        limpia = linea.strip()
        if not limpia or limpia.startswith("#"):
            continue
        partes = [parte.strip() for parte in limpia.split(",")]
        if len(partes) != 4 or not partes[3]:
            raise ValueError(".sym invalido")
        try:
            etiqueta = int(partes[0], 10)
            wire = int(partes[1], 10)
            componente = int(partes[2], 10)
        except ValueError:
            raise ValueError(".sym invalido")
        if etiqueta < 0 or wire < 0 or componente < 0:
            raise ValueError(".sym invalido")
        if etiqueta in etiquetas or wire in cables:
            raise ValueError(".sym repetido")
        etiquetas.add(etiqueta)
        cables.add(wire)
        simbolos.append({"id": etiqueta, "wire": wire,
                         "componente": componente, "nombre": partes[3]})
    simbolos.sort(key=lambda s: s["id"])
    return simbolos


def rb_generadores(circuito, publico_fijo, orden):
    p = circuito["p"]
    n_pub = circuito["n_pub"]
    k = len(orden)
    posicion = {indice: i for i, indice in enumerate(orden)}

    def lineal(coeficientes):
        constante = sum(
            coeficientes[j] * publico_fijo[j] for j in range(n_pub)) % p
        f = p_constante(constante, k, p)
        for indice in orden:
            coef = coeficientes[indice] % p
            if coef:
                f = p_sumar(
                    f, p_escala(p_variable(posicion[indice], k), coef, p), p)
        return f

    generadores = []
    for restriccion in circuito["restricciones"]:
        a = lineal(restriccion["A"])
        b = lineal(restriccion["B"])
        c = lineal(restriccion["C"])
        f = p_normalizar(p_restar(p_multiplicar(a, b, p), c, p), p)
        if f:
            generadores.append(f)
    return generadores


def rb_es_booleana(restriccion, indice, p):
    n = len(restriccion["A"])
    esperado_a = [0] * n
    esperado_a[indice] = 1
    esperado_b = [0] * n
    esperado_b[indice] = 1
    esperado_b[0] = p - 1
    return (restriccion["A"] == esperado_a
            and restriccion["B"] == esperado_b
            and all(x == 0 for x in restriccion["C"]))


def rb_resultado(generadores, objetivo, k, resultado, p, etiqueta, fallos):
    if not isinstance(resultado, dict):
        fallos.append("%s: resultado invalido" % etiqueta)
        return
    if resultado.get("dimension") != k:
        fallos.append("%s: dimension no coincide" % etiqueta)
    estado = resultado.get("estado")
    try:
        if estado in ("implicado_ideal", "implicado_radical"):
            cofactores = n_deserializar_sistema(
                resultado.get("cofactores"), p)
            if len(cofactores) != len(generadores):
                fallos.append("%s: cofactores incompletos" % etiqueta)
                return
            if resultado.get("identidad_verificada") is not True:
                fallos.append("%s: identidad no declarada" % etiqueta)
            if estado == "implicado_ideal":
                if resultado.get("tipo_certificado") != "ideal":
                    fallos.append("%s: tipo de certificado invalido"
                                  % etiqueta)
                total = v_suma_productos(generadores, cofactores, p)
                if total != objetivo:
                    fallos.append(
                        "%s: la combinacion no da el objetivo" % etiqueta)
            else:
                if resultado.get("tipo_certificado") != "rabinowitsch":
                    fallos.append("%s: tipo de certificado invalido"
                                  % etiqueta)
                if resultado.get("dimension_extension") != k + 1:
                    fallos.append("%s: dimension de extension invalida"
                                  % etiqueta)
                cofactor_rab = n_deserializar_polinomio(
                    resultado.get("cofactor_rabinowitsch"), p)
                elevados = [v_elevar(f) for f in generadores]
                g = v_elevar(objetivo)
                t = p_variable(k, k + 1)
                uno = p_constante(1, k + 1, p)
                rabinowitsch = p_restar(uno, p_multiplicar(t, g, p), p)
                total = v_suma_productos(elevados, cofactores, p)
                total = p_sumar(
                    total, p_multiplicar(rabinowitsch, cofactor_rab, p), p)
                if total != uno:
                    fallos.append(
                        "%s: el testigo de Rabinowitsch no da 1" % etiqueta)
        elif estado == "no_implicado":
            testigo = resultado.get("testigo")
            if (not isinstance(testigo, list) or len(testigo) != k
                    or not all(type(x) is int and 0 <= x < p
                               for x in testigo)):
                fallos.append("%s: testigo invalido" % etiqueta)
                return
            if any(v_evaluar(f, testigo, p) for f in generadores):
                fallos.append("%s: el testigo no anula el ideal" % etiqueta)
            valor = v_evaluar(objetivo, testigo, p)
            if valor == 0:
                fallos.append("%s: el testigo no refuta el objetivo"
                              % etiqueta)
            if resultado.get("valor_objetivo") != valor:
                fallos.append("%s: valor_objetivo no recomputa" % etiqueta)
            if resultado.get("tipo_certificado") != "evaluacion":
                fallos.append("%s: tipo de certificado invalido" % etiqueta)
        else:
            fallos.append("%s: estado no admitido %r" % (etiqueta, estado))
    except (ValueError, ZeroDivisionError, IndexError, KeyError):
        fallos.append("%s: no recomputa" % etiqueta)


def rb_potencias_puras(G, k):
    cotas = [None] * k
    for g in G:
        lm = p_termino_principal(g)[0]
        soporte = [i for i, e in enumerate(lm) if e]
        if len(soporte) == 1:
            i = soporte[0]
            if cotas[i] is None or lm[i] < cotas[i]:
                cotas[i] = lm[i]
    return cotas


def rb_base_estandar(G, k, limite=200000):
    cotas = rb_potencias_puras(G, k)
    if any(c is None for c in cotas):
        return None
    total = 1
    for c in cotas:
        total *= c
    if total > limite:
        raise ValueError("base estandar excedida")
    LMs = [p_termino_principal(g)[0] for g in G]
    base = []
    for exponentes in p_producto_rango(cotas):
        if not any(p_divisible(exponentes, lm) for lm in LMs):
            base.append(list(exponentes))
    return base


def rb_parsear_wtns(datos):
    if not isinstance(datos, (bytes, bytearray)) or len(datos) < 12:
        raise ValueError("wtns truncado")
    datos = bytes(datos)
    if datos[:4] != b"wtns":
        raise ValueError("magic wtns invalido")
    if rb_u32(datos, 4) != 2:
        raise ValueError("version wtns invalida")
    n_sec = rb_u32(datos, 8)
    if not 1 <= n_sec <= 16:
        raise ValueError("secciones wtns invalidas")
    pos = 12
    directorio = {}
    for _ in range(n_sec):
        tipo = rb_u32(datos, pos)
        pos += 4
        tam = rb_u64(datos, pos)
        pos += 8
        if tipo not in (1, 2) or tipo in directorio:
            raise ValueError("seccion wtns invalida")
        if tam > len(datos) - pos:
            raise ValueError("seccion wtns excede el archivo")
        directorio[tipo] = (pos, tam)
        pos += tam
    if pos != len(datos) or 1 not in directorio or 2 not in directorio:
        raise ValueError("directorio wtns invalido")
    ini, tam = directorio[1]
    cab = datos[ini:ini + tam]
    if len(cab) < 8:
        raise ValueError("cabecera wtns truncada")
    n8 = rb_u32(cab, 0)
    if not 1 <= n8 <= 256 or len(cab) != 4 + n8 + 4:
        raise ValueError("field_size wtns invalido")
    p = rb_campo(cab, 4, n8)
    if p < 2 or p % 2 == 0 or not es_primo(p):
        raise ValueError("primo wtns invalido")
    if p >= 1 << (8 * n8) or p < 1 << (8 * (n8 - 1)):
        raise ValueError("primo wtns incompatible con field_size")
    n_witness = rb_u32(cab, 4 + n8)
    if n_witness < 1:
        raise ValueError("nWitness wtns invalido")
    ini, tam = directorio[2]
    if tam != n8 * n_witness:
        raise ValueError("seccion de datos wtns con tamano invalido")
    cuerpo = datos[ini:ini + tam]
    testigo = []
    for i in range(n_witness):
        valor = rb_campo(cuerpo, i * n8, n8)
        if valor >= p:
            raise ValueError("valor wtns no reducido")
        testigo.append(valor)
    if testigo[0] % p != 1:
        raise ValueError("constante wtns distinta de 1")
    return {
        "field_size": n8,
        "p": p,
        "n_witness": n_witness,
        "witness": testigo,
        "sha256": hashlib.sha256(datos).hexdigest(),
    }


def rb_verificar_cociente(cociente, circuito, p, etiqueta, fallos):
    if not isinstance(cociente, dict):
        fallos.append("%s: cociente ausente" % etiqueta)
        return
    orden = cociente.get("orden")
    esperado = list(range(circuito["n_pub"], circuito["n_vars"]))
    if orden != esperado:
        fallos.append("%s: orden del cociente invalido" % etiqueta)
        return
    k = len(orden)
    chequeos = cociente.get("chequeos")
    if not isinstance(chequeos, list) or not chequeos:
        fallos.append("%s: chequeos de cociente ausentes" % etiqueta)
        return
    for chequeo in chequeos:
        if not isinstance(chequeo, dict):
            fallos.append("%s: chequeo de cociente invalido" % etiqueta)
            continue
        publico_fijo = chequeo.get("publico_fijo")
        if (not isinstance(publico_fijo, list)
                or len(publico_fijo) != circuito["n_pub"]
                or not all(type(x) is int and 0 <= x < p
                           for x in publico_fijo)):
            fallos.append("%s: publico_fijo del cociente invalido" % etiqueta)
            continue
        cert = chequeo.get("certificado")
        if not isinstance(cert, dict):
            fallos.append("%s: certificado de cociente invalido" % etiqueta)
            continue
        try:
            generadores = rb_generadores(circuito, publico_fijo, orden)
            if n_deserializar_sistema(
                    cert.get("generadores"), p) != generadores:
                fallos.append("%s: los generadores del cociente no recomputan"
                              % etiqueta)
                continue
            G = p_reducida(p_buchberger(generadores, p), p)
            if n_deserializar_sistema(
                    cert.get("base_reducida"), p) != G:
                fallos.append("%s: la base reducida del cociente no recomputa"
                              % etiqueta)
                continue
        except (ValueError, ZeroDivisionError, IndexError, KeyError):
            fallos.append("%s: el cociente no recomputa" % etiqueta)
            continue
        lms = [list(p_termino_principal(g)[0]) for g in G]
        if cert.get("monomios_principales") != lms:
            fallos.append("%s: monomios principales del cociente no coinciden"
                          % etiqueta)
            continue
        cotas = rb_potencias_puras(G, k)
        if cert.get("criterio_potencias_puras") != cotas:
            fallos.append("%s: criterio de finitud no coincide" % etiqueta)
            continue
        uno = any(g == {(0,) * k: 1} for g in G)
        base = rb_base_estandar(G, k) if not uno else []
        finito = bool(uno) or base is not None
        dimension = 0 if uno else (len(base) if base is not None else None)
        if cert.get("uno_en_ideal") != uno:
            fallos.append("%s: uno_en_ideal no coincide" % etiqueta)
        if cert.get("finito") != finito:
            fallos.append("%s: finitud del cociente no coincide" % etiqueta)
        if cert.get("dimension_positiva") != (not finito):
            fallos.append("%s: dimension_positiva no coincide" % etiqueta)
        if cert.get("dimension") != dimension:
            fallos.append("%s: dimension del cociente no coincide" % etiqueta)
        if cert.get("base_estandar") != base:
            fallos.append("%s: base estandar no coincide" % etiqueta)
        unico = bool(finito and dimension == 1)
        if cert.get("unico_algebraico_global") != unico:
            fallos.append("%s: unico_algebraico_global no coincide" % etiqueta)
        if unico:
            solucion = p_solucion_maximal(G, k, p)
            if cert.get("solucion_unica") != solucion:
                fallos.append("%s: solucion_unica no coincide" % etiqueta)


def rb_verificar_colision_modular(colision, circuito, p, etiqueta, fallos):
    if not isinstance(colision, dict):
        fallos.append("%s: colision modular ausente" % etiqueta)
        return
    salida = colision.get("salida_compartida")
    declaraciones = (colision.get("declaracion_a"),
                     colision.get("declaracion_b"))
    valores = []
    for sufijo, declaracion in zip(("a", "b"), declaraciones):
        if not isinstance(declaracion, dict):
            fallos.append("%s: declaracion %s invalida" % (etiqueta, sufijo))
            return
        testigo = declaracion.get("testigo")
        if (not isinstance(testigo, list)
                or len(testigo) != circuito["n_vars"]
                or not all(type(x) is int and 0 <= x < p for x in testigo)):
            fallos.append("%s: testigo de declaracion %s invalido"
                          % (etiqueta, sufijo))
            return
        if not es_valido(circuito, testigo):
            fallos.append("%s: declaracion %s no satisface" % (etiqueta, sufijo))
            return
        if publico(circuito, testigo) != declaracion.get("publico"):
            fallos.append("%s: publico de declaracion %s no coincide"
                          % (etiqueta, sufijo))
            return
        if declaracion.get("publico")[1] != salida:
            fallos.append("%s: la declaracion %s no comparte salida"
                          % (etiqueta, sufijo))
        valores.append(testigo)
    if publico(circuito, valores[0]) == publico(circuito, valores[1]):
        fallos.append("%s: la colision modular comparte vector publico"
                      % etiqueta)
    if valores[0] == valores[1]:
        fallos.append("%s: la colision modular no separa testigos" % etiqueta)


def verificar_circuitos_binarios(entradas, fallos, es_v6=False):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("circuitos_binarios ausente")
        return
    esperados = set(NOMBRES_CIRCUITOS_BINARIOS)
    if es_v6:
        esperados |= {"less_than3_vulnerable_bn254",
                      "less_than3_blindado_bn254"}
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("circuitos_binarios: entrada no es objeto")
            continue
        nombre = entrada.get("nombre")
        vistos.append(nombre)
        etiqueta = "circuitos_binarios %s" % nombre
        p = entrada.get("p")
        if type(p) is not int or not es_primo(p):
            fallos.append("%s: p invalido" % etiqueta)
            continue
        if (p != R1CS_PRIMO_BN254
                or entrada.get("field_size") != 32):
            fallos.append("%s: el primo no es el de BN254" % etiqueta)
            continue
        try:
            datos = bytes.fromhex(entrada.get("r1cs_hex"))
        except (TypeError, ValueError):
            fallos.append("%s: r1cs_hex invalido" % etiqueta)
            continue
        if hashlib.sha256(datos).hexdigest() != entrada.get("r1cs_sha256"):
            fallos.append("%s: el sha256 del .r1cs no recomputa" % etiqueta)
        try:
            binario = rb_parsear(datos)
        except ValueError:
            fallos.append("%s: el .r1cs no reparsea" % etiqueta)
            continue
        if binario["p"] != p:
            fallos.append("%s: el primo del .r1cs no coincide" % etiqueta)
        for clave in ("field_size", "n_wires", "n_pub_out", "n_pub_in",
                      "n_prv_in", "n_labels", "n_constraints"):
            if entrada.get(clave) != binario[clave]:
                fallos.append("%s: %s no coincide" % (etiqueta, clave))
        crudo = entrada.get("circuito")
        if not isinstance(crudo, dict):
            fallos.append("%s: circuito ausente" % etiqueta)
            continue
        try:
            circuito = rb_circuito(binario, crudo.get("witness"))
        except ValueError:
            fallos.append("%s: testigo o circuito invalido" % etiqueta)
            continue
        if crudo != circuito:
            fallos.append("%s: el circuito no recomputa desde bytes"
                          % etiqueta)
        if not es_valido(circuito, circuito["witness"]):
            fallos.append("%s: el testigo declarado no satisface" % etiqueta)
        try:
            simbolos = rb_parsear_sym(entrada.get("sym"))
        except ValueError:
            fallos.append("%s: .sym invalido" % etiqueta)
            continue
        if simbolos != entrada.get("simbolos"):
            fallos.append("%s: el .sym no recomputa" % etiqueta)
        if es_v6:
            try:
                datos_wtns = bytes.fromhex(entrada.get("wtns_hex"))
            except (TypeError, ValueError):
                fallos.append("%s: wtns_hex invalido" % etiqueta)
                datos_wtns = None
            if datos_wtns is not None:
                if (hashlib.sha256(datos_wtns).hexdigest()
                        != entrada.get("wtns_sha256")):
                    fallos.append(
                        "%s: el sha256 del .wtns no recomputa" % etiqueta)
                try:
                    wtns = rb_parsear_wtns(datos_wtns)
                except ValueError:
                    fallos.append("%s: el .wtns no reparsea" % etiqueta)
                else:
                    if (wtns["p"] != p
                            or wtns["field_size"] != binario["field_size"]):
                        fallos.append(
                            "%s: el .wtns no coincide con el .r1cs" % etiqueta)
                    if wtns["n_witness"] != circuito["n_vars"]:
                        fallos.append(
                            "%s: nWitness no coincide con nWires" % etiqueta)
                    if wtns["witness"] != circuito["witness"]:
                        fallos.append(
                            "%s: el .wtns no conserva el testigo" % etiqueta)
        auditoria = entrada.get("auditoria")
        if not isinstance(auditoria, dict):
            fallos.append("%s: auditoria ausente" % etiqueta)
            continue
        tipo = auditoria.get("tipo")
        if tipo == "colision_explicita":
            a = auditoria.get("testigo_a")
            b = auditoria.get("testigo_b")
            validos = True
            for sufijo, w in (("a", a), ("b", b)):
                if (not isinstance(w, list)
                        or len(w) != circuito["n_vars"]
                        or not all(type(x) is int and 0 <= x < p
                                   for x in w)):
                    fallos.append("%s: testigo_%s invalido"
                                  % (etiqueta, sufijo))
                    validos = False
                elif not es_valido(circuito, w):
                    fallos.append("%s: testigo_%s no satisface"
                                  % (etiqueta, sufijo))
                    validos = False
            if validos:
                if publico(circuito, a) != publico(circuito, b):
                    fallos.append("%s: la colision no comparte publico"
                                  % etiqueta)
                if a[circuito["n_pub"]:] == b[circuito["n_pub"]:]:
                    fallos.append("%s: la colision no separa privadas"
                                  % etiqueta)
        elif tipo == "unico_booleano_enumerado":
            booleanas = auditoria.get("variables_booleanas")
            indices = auditoria.get("restricciones_booleanas")
            esperadas = list(range(circuito["n_pub"], circuito["n_vars"]))
            if booleanas != esperadas:
                fallos.append("%s: variables booleanas invalidas" % etiqueta)
                continue
            if (not isinstance(indices, list)
                    or len(indices) != len(booleanas)):
                fallos.append("%s: restricciones booleanas invalidas"
                              % etiqueta)
                continue
            n_bits = len(booleanas)
            forma = True
            for i, indice in enumerate(booleanas):
                k = indices[i]
                if (type(k) is not int
                        or not 0 <= k < len(circuito["restricciones"])):
                    fallos.append("%s: indice booleano invalido" % etiqueta)
                    forma = False
                    continue
                if not rb_es_booleana(
                        circuito["restricciones"][k], indice, p):
                    fallos.append("%s: la restriccion no es b^2 - b"
                                  % etiqueta)
                    forma = False
            if not forma:
                continue
            if (auditoria.get("entrada_min") != 0
                    or auditoria.get("entrada_max") != (1 << n_bits) - 1):
                fallos.append("%s: rango de entradas invalido" % etiqueta)
            soluciones = auditoria.get("soluciones_por_entrada")
            if (not isinstance(soluciones, list)
                    or len(soluciones) != 1 << n_bits):
                fallos.append("%s: soluciones_por_entrada invalido"
                              % etiqueta)
                continue
            if (circuito["n_pub"] != 2
                    or circuito["n_vars"] - circuito["n_pub"] != n_bits):
                fallos.append("%s: el gadget no tiene la forma esperada"
                              % etiqueta)
                continue
            for valor in range(1 << n_bits):
                cuenta = 0
                for mascara in range(1 << n_bits):
                    bits = [(mascara >> i) & 1 for i in range(n_bits)]
                    w = [1, valor] + bits
                    if es_valido(circuito, w):
                        cuenta += 1
                if cuenta != 1 or soluciones[valor] != 1:
                    fallos.append(
                        "%s: la entrada %d no tiene un unico testigo"
                        % (etiqueta, valor))
            testigo = auditoria.get("testigo_canonico")
            if (not isinstance(testigo, list)
                    or len(testigo) != circuito["n_vars"]
                    or not es_valido(circuito, testigo)
                    or publico(circuito, testigo) != [1, 0]):
                fallos.append("%s: testigo_canonico invalido" % etiqueta)
        elif tipo == "unico_cociente":
            publico_fijo = auditoria.get("publico")
            testigo = auditoria.get("testigo")
            if (not isinstance(publico_fijo, list)
                    or len(publico_fijo) != circuito["n_pub"]
                    or not all(type(x) is int and 0 <= x < p
                               for x in publico_fijo)):
                fallos.append("%s: publico del cociente invalido" % etiqueta)
                continue
            if (not isinstance(testigo, list)
                    or len(testigo) != circuito["n_vars"]
                    or not es_valido(circuito, testigo)
                    or publico(circuito, testigo) != publico_fijo):
                fallos.append("%s: testigo del cociente invalido" % etiqueta)
                continue
            if auditoria.get("solucion_unica") != testigo[circuito["n_pub"]:]:
                fallos.append("%s: solucion_unica no coincide" % etiqueta)
        else:
            fallos.append("%s: tipo de auditoria desconocido" % etiqueta)
        implicacion = entrada.get("implicacion")
        if not isinstance(implicacion, dict):
            fallos.append("%s: implicacion ausente" % etiqueta)
            continue
        orden = implicacion.get("orden")
        if orden != list(range(circuito["n_pub"], circuito["n_vars"])):
            fallos.append("%s: orden invalido" % etiqueta)
            continue
        k = len(orden)
        publico_fijo = implicacion.get("publico_fijo")
        if publico_fijo != circuito["witness"][:circuito["n_pub"]]:
            fallos.append("%s: publico_fijo no coincide" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(
                implicacion.get("generadores"), p)
            objetivo = n_deserializar_polinomio(
                implicacion.get("objetivo"), p)
        except ValueError:
            fallos.append("%s: implicacion invalida" % etiqueta)
            continue
        if generadores != rb_generadores(
                circuito, publico_fijo, orden):
            fallos.append("%s: los generadores no recomputan" % etiqueta)
        if any(len(m) != k for f in generadores + [objetivo] for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        rb_resultado(generadores, objetivo, k,
                     implicacion.get("resultado"), p, etiqueta, fallos)
        if es_v6:
            rb_verificar_cociente(
                entrada.get("cociente"), circuito, p, etiqueta, fallos)
            if entrada.get("colision_modular") is not None:
                rb_verificar_colision_modular(
                    entrada.get("colision_modular"), circuito, p,
                    etiqueta, fallos)
    if len(set(vistos)) != len(vistos):
        fallos.append("circuitos_binarios: nombres repetidos")
    if set(vistos) != esperados:
        fallos.append("circuitos_binarios: faltan o sobran casos")


def s_monomios_estandar(G, k, limite=200000):
    LMs = [p_termino_principal(g)[0] for g in G if g]
    cotas = [None] * k
    for lm in LMs:
        soporte = [i for i, e in enumerate(lm) if e]
        if len(soporte) == 1:
            i = soporte[0]
            if cotas[i] is None or lm[i] < cotas[i]:
                cotas[i] = lm[i]
    if any(c is None for c in cotas):
        return None
    total = 1
    for c in cotas:
        total *= c
    if total > limite:
        return None
    base = []
    for exponentes in p_producto_rango(cotas):
        if not any(p_divisible(exponentes, lm) for lm in LMs):
            base.append(list(exponentes))
    return base


def s_matriz_multiplicar(A, B, p):
    d = len(A)
    C = [[0] * d for _ in range(d)]
    for i in range(d):
        for k in range(d):
            a = A[i][k] % p
            if not a:
                continue
            for j in range(d):
                C[i][j] = (C[i][j] + a * B[k][j]) % p
    return C


def s_matriz_horner(coeficientes, M, p):
    d = len(M)
    R = [[0] * d for _ in range(d)]
    for coef in reversed(coeficientes):
        R = s_matriz_multiplicar(R, M, p)
        for i in range(d):
            R[i][i] = (R[i][i] + coef) % p
    return R


def s_escalar(A, p):
    d = len(A)
    if not d:
        return 0
    c = A[0][0] % p
    for i in range(d):
        for j in range(d):
            if A[i][j] % p != (c if i == j else 0):
                return None
    return c


def s_rango(matriz, p):
    A = [list(fila) for fila in matriz]
    filas = len(A)
    if not filas:
        return 0
    columnas = len(A[0])
    fila = 0
    for columna in range(columnas):
        pivote = None
        for i in range(fila, filas):
            if A[i][columna] % p:
                pivote = i
                break
        if pivote is None:
            continue
        A[fila], A[pivote] = A[pivote], A[fila]
        inverso = inv_mod(A[fila][columna], p)
        A[fila] = [(x * inverso) % p for x in A[fila]]
        for i in range(filas):
            if i != fila and A[i][columna] % p:
                factor = A[i][columna]
                A[i] = [(a - factor * b) % p
                        for a, b in zip(A[i], A[fila])]
        fila += 1
        if fila == filas:
            break
    return fila


def s_aplanar(M, p):
    return [x % p for fila in M for x in fila]


def s_matriz_multiplicacion(base, G, j, k, p):
    d = len(base)
    posicion = {tuple(m): i for i, m in enumerate(base)}
    M = [[0] * d for _ in range(d)]
    xj = p_variable(j, k)
    for r, exponentes in enumerate(base):
        monomio = {tuple(exponentes): 1}
        _, resto = p_dividir(p_multiplicar(monomio, xj, p), G, p)
        for m, c in resto.items():
            clave = tuple(m)
            if clave not in posicion:
                raise ValueError("resto fuera de la base estandar")
            M[posicion[clave]][r] = c % p
    return M


def s_estado(d, escalar, gcd_grado):
    if d == 1:
        return "unico_algebraico_global"
    if escalar is not None:
        return "maleabilidad_benigna"
    if gcd_grado >= 2:
        return "ambiguedad_de_salida"
    if gcd_grado == 1:
        return "unico_en_fp_no_en_clausura"
    return "sin_punto_fp"


def verificar_stickelberger(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("stickelberger: faltan casos")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("stickelberger: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        etiqueta = "stickelberger/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3:
            fallos.append("%s: primo invalido" % etiqueta)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % etiqueta)
            continue
        k = resultado.get("k")
        if type(k) is not int or not 1 <= k <= 16:
            fallos.append("%s: k invalido" % etiqueta)
            continue
        max_pasos = resultado.get("max_pasos")
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
            declarada = n_deserializar_sistema(
                resultado.get("base_reducida"), p)
        except ValueError:
            fallos.append("%s: polinomios invalidos" % etiqueta)
            continue
        if any(len(m) != k for f in generadores + declarada for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        try:
            G = p_reducida(p_buchberger(generadores, p, max_pasos), p)
        except Exception:
            fallos.append("%s: la base no recomputa" % etiqueta)
            continue
        if ({(tuple(sorted(g.items()))) for g in G if g}
                != {(tuple(sorted(h.items()))) for h in declarada if h}):
            fallos.append("%s: la base reducida no coincide" % etiqueta)
        if not p_es_groebner(G, p):
            fallos.append("%s: la base no es de Groebner" % etiqueta)
        principales = [p_termino_principal(g)[0] for g in G if g]
        declarados_lm = [tuple(m) for m in
                         (resultado.get("monomios_principales") or [])]
        if sorted(principales) != sorted(declarados_lm):
            fallos.append("%s: monomios principales no coinciden" % etiqueta)
        unitario = any(g == {(0,) * k: 1} for g in G)

        # Dimension de Krull exacta por enumeracion de subconjuntos.
        soportes = [frozenset(i for i, e in enumerate(lm) if e)
                    for lm in principales]
        mejor = 0
        for mascara in range(1 << k):
            U = frozenset(i for i in range(k) if (mascara >> i) & 1)
            if not any(soporte.issubset(U) for soporte in soportes):
                mejor = max(mejor, len(U))
        krull = resultado.get("krull")
        if not isinstance(krull, dict):
            fallos.append("%s: krull ausente" % etiqueta)
            continue
        if krull.get("dimension") != mejor:
            fallos.append("%s: dimension de Krull no recomputa" % etiqueta)
        libres = krull.get("conjunto_maximal_libre")
        if not isinstance(libres, list) or len(libres) != mejor:
            fallos.append("%s: conjunto libre invalido" % etiqueta)
        else:
            U = frozenset(libres)
            if any(soporte.issubset(U) for soporte in soportes):
                fallos.append("%s: el conjunto libre no es libre" % etiqueta)
            for i in range(k):
                if i in U:
                    continue
                V = U | {i}
                if not any(soporte.issubset(V) for soporte in soportes):
                    fallos.append("%s: el conjunto libre no es maximal"
                                  % etiqueta)
                    break
        if unitario:
            if resultado.get("estado") != "ideal_unitario":
                fallos.append("%s: estado de ideal unitario invalido"
                              % etiqueta)
            if resultado.get("dimension") != 0:
                fallos.append("%s: dimension del ideal unitario invalida"
                              % etiqueta)
            continue

        base = s_monomios_estandar(G, k)
        if base is None:
            if resultado.get("estado") != "dimension_positiva":
                fallos.append("%s: no se marca dimension positiva"
                              % etiqueta)
            if resultado.get("dimension") is not None:
                fallos.append("%s: dimension falsa en positivo" % etiqueta)
            continue
        d = len(base)
        if resultado.get("dimension") != d:
            fallos.append("%s: dimension del cociente no coincide" % etiqueta)
        declarada_base = resultado.get("base_estandar")
        if (not isinstance(declarada_base, list)
                or [list(m) for m in declarada_base] != base):
            fallos.append("%s: base estandar no coincide" % etiqueta)
            continue
        matrices = resultado.get("matrices")
        if (not isinstance(matrices, list) or len(matrices) != k):
            fallos.append("%s: matrices ausentes" % etiqueta)
            continue
        reconstruidas = [s_matriz_multiplicacion(base, G, j, k, p)
                         for j in range(k)]
        if matrices != reconstruidas:
            fallos.append("%s: matrices de multiplicacion no coinciden"
                          % etiqueta)
            continue
        conmutan = True
        for i in range(k):
            for j in range(i + 1, k):
                if (s_matriz_multiplicar(matrices[i], matrices[j], p)
                        != s_matriz_multiplicar(matrices[j], matrices[i], p)):
                    conmutan = False
        if resultado.get("conmutan") is not conmutan:
            fallos.append("%s: conmutatividad mal declarada" % etiqueta)
        if not conmutan:
            fallos.append("%s: las matrices no conmutan" % etiqueta)
            continue
        minimos = resultado.get("minimos")
        if not isinstance(minimos, list) or len(minimos) != k:
            fallos.append("%s: polinomios minimos ausentes" % etiqueta)
            continue
        gcd_grados = []
        gcd_pol = None
        for j in range(k):
            minimo = minimos[j]
            if not isinstance(minimo, dict) or minimo.get("variable") != j:
                fallos.append("%s: minimo %d mal formado" % (etiqueta, j))
                continue
            coefs = minimo.get("coeficientes")
            if (not isinstance(coefs, list) or len(coefs) < 2
                    or not all(type(c) is int and 0 <= c < p for c in coefs)
                    or coefs[-1] != 1):
                fallos.append("%s: coeficientes del minimo %d invalidos"
                              % (etiqueta, j))
                continue
            grado = len(coefs) - 1
            if minimo.get("grado") != grado:
                fallos.append("%s: grado del minimo %d invalido"
                              % (etiqueta, j))
            if s_matriz_horner(coefs, matrices[j], p) != [
                    [0] * d for _ in range(d)]:
                fallos.append("%s: el minimo %d no anula la matriz"
                              % (etiqueta, j))
                continue
            potencias = []
            potencia = [[1 if a == b else 0 for b in range(d)]
                        for a in range(d)]
            for _ in range(grado):
                potencias.append(s_aplanar(potencia, p))
                potencia = s_matriz_multiplicar(potencia, matrices[j], p)
            if s_rango(potencias, p) != grado:
                fallos.append("%s: el minimo %d no es minimal"
                              % (etiqueta, j))
            g = p_gcd_con_xp_x(coefs, p)
            grado_gcd = len(g) - 1
            if minimo.get("gcd_grado") != grado_gcd:
                fallos.append("%s: gcd_grado del minimo %d no coincide"
                              % (etiqueta, j))
            raices = minimo.get("raices")
            if not isinstance(raices, list) or len(set(raices)) != len(raices):
                fallos.append("%s: raices del minimo %d invalidas"
                              % (etiqueta, j))
            elif len(raices) != grado_gcd:
                fallos.append("%s: numero de raices del minimo %d no coincide"
                              % (etiqueta, j))
            else:
                for raiz in raices:
                    if (type(raiz) is not int or not 0 <= raiz < p
                            or p_evaluar_univariado(g, raiz, p) != 0):
                        fallos.append("%s: raiz invalida en minimo %d"
                                      % (etiqueta, j))
                        break
            if minimo.get("anula") is not True:
                fallos.append("%s: minimo %d no declara anulacion"
                              % (etiqueta, j))
            gcd_grados.append(grado_gcd)
            if j == resultado.get("salida"):
                gcd_pol = g
        salida = resultado.get("salida")
        if type(salida) is not int or not 0 <= salida < k:
            fallos.append("%s: salida invalida" % etiqueta)
            continue
        escalar = s_escalar(matrices[salida], p)
        declarado = resultado.get("salida_escalar") or {}
        if declarado.get("es_escalar") is not (escalar is not None):
            fallos.append("%s: marca escalar no coincide" % etiqueta)
        if declarado.get("constante") != escalar:
            fallos.append("%s: constante escalar no coincide" % etiqueta)
        grado_salida = gcd_grados[salida]
        esperado = s_estado(d, escalar, grado_salida)
        if resultado.get("estado") != esperado:
            fallos.append("%s: estado %r no coincide con %r"
                          % (etiqueta, resultado.get("estado"), esperado))
        testigos = resultado.get("testigos")
        if testigos is not None:
            if not isinstance(testigos, list) or len(testigos) < 2:
                fallos.append("%s: testigos invalidos" % etiqueta)
            else:
                for testigo in testigos:
                    if (not isinstance(testigo, list) or len(testigo) != k
                            or not all(type(x) is int and 0 <= x < p
                                       for x in testigo)):
                        fallos.append("%s: testigo mal formado" % etiqueta)
                        break
                    if any(e_evaluar(f, testigo, p) for f in generadores):
                        fallos.append("%s: el testigo no anula el ideal"
                                      % etiqueta)
                        break
    if len(set(vistos)) != len(vistos):
        fallos.append("stickelberger: nombres repetidos")
    if set(vistos) != {"num2bits3_vulnerable_bn254",
                       "less_than3_vulnerable_bn254",
                       "maleabilidad_benigna_bn254",
                       "ambiguedad_salida_bn254"}:
        fallos.append("stickelberger: faltan o sobran casos")


def e_permutar(f, orden, p):
    return p_normalizar({tuple(m[indice] for indice in orden): c
                         for m, c in f.items()}, p)


def e_despermutar(f, orden, k, p):
    g = {}
    for m, c in f.items():
        original = [0] * k
        for posicion, indice in enumerate(orden):
            original[indice] = m[posicion]
        g[tuple(original)] = (g.get(tuple(original), 0) + c) % p
    return p_normalizar(g, p)


def e_solo_frontera(f, n_internas):
    return all(not any(m[i] for i in range(n_internas)) for m in f)


def e_evaluar(f, punto, p):
    total = 0
    for monomio, coeficiente in f.items():
        termino = coeficiente % p
        for valor, exponente in zip(punto, monomio):
            if exponente:
                termino = (termino * pow(valor, exponente, p)) % p
        total = (total + termino) % p
    return total


def e_especializar(generadores, k, asignaciones, p):
    libres = [i for i in range(k) if i not in asignaciones]
    posicion = {indice: c for c, indice in enumerate(libres)}
    salida = []
    for f in generadores:
        g = {}
        for monomio, coeficiente in f.items():
            factor = coeficiente % p
            exponentes = [0] * len(libres)
            for i, exponente in enumerate(monomio):
                if not exponente:
                    continue
                if i in asignaciones:
                    factor = (factor * pow(asignaciones[i], exponente, p)) % p
                else:
                    exponentes[posicion[i]] = exponente
            if factor:
                clave = tuple(exponentes)
                g[clave] = (g.get(clave, 0) + factor) % p
        salida.append(p_normalizar(g, p))
    return salida, libres


def e_solucion_completa(asignaciones, libres, solucion, k, p):
    if solucion is None or len(solucion) != len(libres):
        return None
    valores = [None] * k
    for indice, valor in asignaciones.items():
        valores[indice] = valor % p
    for posicion, indice in enumerate(libres):
        valores[indice] = solucion[posicion] % p
    if any(valor is None for valor in valores):
        return None
    return valores


def e_producto_lineal(variable_indice, cantidad, k, p):
    f = {(0,) * k: 1}
    monomio = tuple(1 if j == variable_indice else 0 for j in range(k))
    for i in range(cantidad):
        factor = {monomio: 1, (0,) * k: (p - i) % p}
        factor = {m: c for m, c in factor.items() if c}
        f = p_multiplicar(f, factor, p)
    return p_normalizar(f, p)


def e_misma_base(A, B, p):
    return ({tuple(sorted(p_monico(g, p).items())) for g in A if g}
            == {tuple(sorted(p_monico(h, p).items())) for h in B if h})


def e_verificar_pares(entrada, generadores, k, p, etiqueta, fallos):
    pares = entrada.get("por_pares")
    if not isinstance(pares, list) or not pares:
        fallos.append("%s: faltan pares" % etiqueta)
        return None
    max_pasos = entrada.get("max_pasos")
    if type(max_pasos) is not int:
        max_pasos = 200000
    resumen = {"pares": len(pares), "dimension_uno": 0,
               "dimension_positiva": 0, "dimension_cero": 0}
    for registro in pares:
        if not isinstance(registro, dict):
            fallos.append("%s: par invalido" % etiqueta)
            return None
        asignacion = registro.get("asignacion")
        if (not isinstance(asignacion, list)
                or not all(isinstance(par, list) and len(par) == 2
                           for par in asignacion)):
            fallos.append("%s: asignacion invalida" % etiqueta)
            return None
        fijos = {}
        for indice, valor in asignacion:
            if (type(indice) is not int or not 0 <= indice < k
                    or type(valor) is not int or not 0 <= valor < p):
                fallos.append("%s: asignacion fuera de rango" % etiqueta)
                return None
            fijos[indice] = valor
        especializados, libres = e_especializar(generadores, k, fijos, p)
        try:
            G = p_reducida(p_buchberger(
                especializados, p, max_pasos), p)
        except Exception:
            fallos.append("%s: el par no recomputa" % etiqueta)
            return None
        dimension = p_dimension_cociente(G, len(libres), p)
        positivo = dimension is None
        declarado = registro.get("dimension")
        if declarado != dimension:
            fallos.append("%s: dimension por par no coincide" % etiqueta)
        if registro.get("dimension_positiva") is not positivo:
            fallos.append("%s: dimension_positiva por par no coincide"
                          % etiqueta)
        unico = (dimension == 1)
        if registro.get("unico") is not unico:
            fallos.append("%s: unico por par no coincide" % etiqueta)
        if unico:
            solucion = p_solucion_maximal(G, len(libres), p)
            completa = e_solucion_completa(fijos, libres, solucion, k, p)
            if completa is None:
                fallos.append("%s: solucion por par invalida" % etiqueta)
            elif registro.get("solucion") != completa:
                fallos.append("%s: solucion por par no coincide" % etiqueta)
        else:
            if registro.get("solucion") is not None:
                fallos.append("%s: solucion en par no unico" % etiqueta)
        if dimension == 1:
            resumen["dimension_uno"] += 1
        elif positivo:
            resumen["dimension_positiva"] += 1
        elif dimension == 0:
            resumen["dimension_cero"] += 1
    if entrada.get("resumen_pares") != resumen:
        fallos.append("%s: resumen de pares no coincide" % etiqueta)
    return pares


def verificar_eliminacion(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("eliminacion: faltan casos")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("eliminacion: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        etiqueta = "eliminacion/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        k = entrada.get("k")
        if type(p) is not int or p < 3 or type(k) is not int or k < 2:
            fallos.append("%s: parametros invalidos" % etiqueta)
            continue
        internas = entrada.get("internas")
        frontera = entrada.get("frontera")
        if (not isinstance(internas, list) or not isinstance(frontera, list)
                or not internas or not frontera
                or set(internas) & set(frontera)
                or set(internas) | set(frontera) != set(range(k))):
            fallos.append("%s: bloques de variables invalidos" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(
                entrada.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % etiqueta)
            continue
        if any(len(m) != k for f in generadores for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        orden = list(internas) + list(frontera)
        permutados = [e_permutar(f, orden, p) for f in generadores]
        eliminacion = entrada.get("eliminacion")
        if eliminacion is not None:
            if not isinstance(eliminacion, dict):
                fallos.append("%s: eliminacion mal formada" % etiqueta)
                continue
            max_pasos = eliminacion.get("max_pasos")
            if type(max_pasos) is not int or max_pasos < 1:
                fallos.append("%s: max_pasos invalido" % etiqueta)
                continue
            if eliminacion.get("internas") != internas:
                fallos.append("%s: internas no coinciden" % etiqueta)
            if eliminacion.get("frontera") != frontera:
                fallos.append("%s: frontera no coinciden" % etiqueta)
            try:
                G = p_reducida(p_buchberger(
                    permutados, p, max_pasos), p)
            except Exception:
                fallos.append("%s: la eliminacion no recomputa" % etiqueta)
                continue
            if not p_es_groebner(G, p):
                fallos.append("%s: la base de bloque no es de Groebner"
                              % etiqueta)
            declarada = n_deserializar_sistema(
                eliminacion.get("base_reducida_bloque"), p)
            if not e_misma_base(G, declarada, p):
                fallos.append("%s: la base de bloque no coincide" % etiqueta)
            extraidos = [g for g in G
                         if g and e_solo_frontera(g, len(internas))]
            esperados = [e_despermutar(g, orden, k, p) for g in extraidos]
            try:
                declarados = n_deserializar_sistema(
                    eliminacion.get("eliminacion"), p)
                cofactores = [n_deserializar_sistema(c, p)
                              for c in (eliminacion.get("cofactores") or [])]
            except ValueError:
                fallos.append("%s: eliminadores invalidos" % etiqueta)
                continue
            if not e_misma_base(esperados, declarados, p):
                fallos.append("%s: los eliminadores no coinciden" % etiqueta)
                continue
            if len(cofactores) != len(declarados):
                fallos.append("%s: numero de cofactores invalido" % etiqueta)
                continue
            for g_ext, fila in zip(declarados, cofactores):
                if len(fila) != len(generadores):
                    fallos.append("%s: cofactores incompatibles" % etiqueta)
                    break
                total = {}
                for f, h in zip(generadores, fila):
                    total = p_sumar(total, p_multiplicar(f, h, p), p)
                if total != g_ext:
                    fallos.append("%s: la identidad de cofactores falla"
                                  % etiqueta)
                    break
            anuladores = entrada.get("anuladores_rango") or {}
            for clave, indice in (("a", 1), ("b", 2)):
                try:
                    f = n_deserializar_polinomio(anuladores.get(clave), p)
                except ValueError:
                    fallos.append("%s: anulador %s invalido"
                                  % (etiqueta, clave))
                    continue
                esperado = e_producto_lineal(indice, 8, k, p)
                if f != esperado:
                    fallos.append("%s: anulador %s no coincide"
                                  % (etiqueta, clave))
            desbordamiento = entrada.get("desbordamiento") or {}
            invalido = desbordamiento.get("publico_invalido")
            if (type(invalido) is not int or not 0 <= invalido < p):
                fallos.append("%s: publico desbordado invalido" % etiqueta)
            elif 0 <= invalido < 8:
                fallos.append("%s: el publico no desborda" % etiqueta)
            else:
                for clave, indice in (("evaluacion_a", 1),
                                      ("evaluacion_b", 2)):
                    punto = [0] * k
                    punto[indice] = invalido
                    valor = e_evaluar(
                        n_deserializar_polinomio(
                            anuladores.get("a" if indice == 1 else "b"), p),
                        punto, p)
                    if valor == 0:
                        fallos.append("%s: %s anula el rango"
                                      % (etiqueta, clave))
                    if desbordamiento.get(clave) != valor:
                        fallos.append("%s: %s no coincide"
                                      % (etiqueta, clave))
            ambiguedad = entrada.get("ambiguedad_salida")
            if ambiguedad is not None:
                if not isinstance(ambiguedad, dict):
                    fallos.append("%s: ambiguedad mal formada" % etiqueta)
                else:
                    testigos = ambiguedad.get("testigos")
                    if not isinstance(testigos, list) or len(testigos) != 2:
                        fallos.append("%s: testigos de ambiguedad invalidos"
                                      % etiqueta)
                    else:
                        valores = []
                        for testigo in testigos:
                            if (not isinstance(testigo, list)
                                    or len(testigo) != k + 1
                                    or not all(type(x) is int and 0 <= x < p
                                               for x in testigo)):
                                fallos.append("%s: testigo compuesto mal "
                                              "formado" % etiqueta)
                                valores = []
                                break
                            punto = testigo[1:]
                            if any(e_evaluar(f, punto, p)
                                   for f in generadores):
                                fallos.append("%s: testigo compuesto no "
                                              "satisface el ideal" % etiqueta)
                                valores = []
                                break
                            valores.append(punto[0])
                        if valores and len(set(valores)) < 2:
                            fallos.append("%s: la salida no es ambigua"
                                          % etiqueta)
                        if valores and ambiguedad.get("salidas") != valores:
                            fallos.append("%s: salidas ambiguas no coinciden"
                                          % etiqueta)
        pares = e_verificar_pares(
            entrada, generadores, k, p, etiqueta, fallos)
        if pares is None:
            continue
        unico = all(registro.get("unico") for registro in pares)
        if entrada.get("unico_algebraico_global") is not unico:
            fallos.append("%s: unico_algebraico_global no coincide"
                          % etiqueta)
        tabla = entrada.get("tabla_salida")
        if tabla is not None:
            if not isinstance(tabla, list) or len(tabla) != len(pares):
                fallos.append("%s: tabla de salida invalida" % etiqueta)
                continue
            correcta = True
            for fila, registro in zip(tabla, pares):
                if not isinstance(fila, list) or len(fila) != 3:
                    correcta = False
                    break
                a, b, salida = fila
                esperado = (1 if a < b else 0)
                if registro.get("solucion") is None:
                    correcta = False
                    break
                if (salida != esperado
                        or registro["solucion"][0] != esperado):
                    correcta = False
            if entrada.get("tabla_correcta") is not correcta:
                fallos.append("%s: tabla_correcta no coincide" % etiqueta)
            if not correcta:
                fallos.append("%s: la tabla out = (a<b) falla" % etiqueta)
        testigo = entrada.get("testigo_canonico")
        if testigo is not None:
            if (not isinstance(testigo, list) or len(testigo) != k + 1
                    or not all(type(x) is int and 0 <= x < p
                               for x in testigo)):
                fallos.append("%s: testigo canonico invalido" % etiqueta)
            elif any(e_evaluar(f, testigo[1:], p) for f in generadores):
                fallos.append("%s: testigo canonico no satisface el ideal"
                              % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("eliminacion: nombres repetidos")
    if set(vistos) != {"less_than3_compuesto_bn254",
                       "less_than3_compuesto_blindado_bn254"}:
        fallos.append("eliminacion: faltan o sobran casos")

def s_matriz_monomio(matrices, exponentes, p):
    d = len(matrices[0]) if matrices else 0
    R = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    for j, exponente in enumerate(exponentes):
        for _ in range(exponente):
            R = s_matriz_multiplicar(R, matrices[j], p)
    return R


def s_traza_matriz(M, p):
    return sum(M[i][i] for i in range(len(M))) % p


def j_u_multiplicar(a, b, p):
    if not a or not b:
        return []
    resultado = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            resultado[i + j] = (resultado[i + j] + x * y) % p
    return p_recortar(resultado, p)


def j_u_potencia(base, exponente, p):
    resultado = [1]
    for _ in range(exponente):
        resultado = j_u_multiplicar(resultado, base, p)
    return resultado


def j_estado(d, factorizacion, q0):
    if d == 1:
        return "unico_algebraico_global"
    raices = [f.get("raiz") for f in factorizacion]
    if len(raices) >= 2:
        return "ambiguedad_de_salida"
    if len(raices) == 1:
        if factorizacion[0].get("multiplicidad", 0) > 1:
            return "punto_unico_nilpotente"
        return "unico_en_fp"
    if len(q0) > 1:
        return "residual_sin_raiz_fp"
    return "sin_punto_fp"


def verificar_jacobson(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("jacobson: faltan casos")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("jacobson: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        etiqueta = "jacobson/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3:
            fallos.append("%s: primo invalido" % etiqueta)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % etiqueta)
            continue
        k = resultado.get("k")
        salida = resultado.get("salida")
        max_pasos = resultado.get("max_pasos")
        if type(k) is not int or not 1 <= k <= 16:
            fallos.append("%s: k invalido" % etiqueta)
            continue
        if type(salida) is not int or not 0 <= salida < k:
            fallos.append("%s: salida invalida" % etiqueta)
            continue
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
            declarada = n_deserializar_sistema(
                resultado.get("base_reducida"), p)
        except ValueError:
            fallos.append("%s: polinomios invalidos" % etiqueta)
            continue
        if any(len(m) != k for f in generadores + declarada for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        try:
            G = p_reducida(p_buchberger(generadores, p, max_pasos), p)
        except Exception:
            fallos.append("%s: la base no recomputa" % etiqueta)
            continue
        if not e_misma_base(G, declarada, p):
            fallos.append("%s: la base reducida no coincide" % etiqueta)
        if not p_es_groebner(G, p):
            fallos.append("%s: la base no es de Groebner" % etiqueta)
        principales = [p_termino_principal(g)[0] for g in G if g]
        declarados_lm = [tuple(m) for m in
                         (resultado.get("monomios_principales") or [])]
        if sorted(principales) != sorted(declarados_lm):
            fallos.append("%s: monomios principales no coinciden" % etiqueta)
        unitario = any(g == {(0,) * k: 1} for g in G)
        if unitario:
            if resultado.get("estado") != "ideal_unitario":
                fallos.append("%s: estado de ideal unitario invalido"
                              % etiqueta)
            continue
        base = s_monomios_estandar(G, k)
        if base is None:
            if resultado.get("estado") != "dimension_positiva":
                fallos.append("%s: no se marca dimension positiva"
                              % etiqueta)
            if resultado.get("dimension") is not None:
                fallos.append("%s: dimension falsa en positivo" % etiqueta)
            continue
        d = len(base)
        if resultado.get("dimension") != d:
            fallos.append("%s: dimension del cociente no coincide" % etiqueta)
        declarada_base = resultado.get("base_estandar")
        if (not isinstance(declarada_base, list)
                or [list(m) for m in declarada_base] != base):
            fallos.append("%s: base estandar no coincide" % etiqueta)
            continue
        matrices = resultado.get("matrices")
        if not isinstance(matrices, list) or len(matrices) != k:
            fallos.append("%s: matrices ausentes" % etiqueta)
            continue
        try:
            reconstruidas = [s_matriz_multiplicacion(base, G, j, k, p)
                             for j in range(k)]
        except ValueError:
            fallos.append("%s: las matrices no reconstruyen" % etiqueta)
            continue
        if matrices != reconstruidas:
            fallos.append("%s: matrices de multiplicacion no coinciden"
                          % etiqueta)
            continue
        Ms = [s_matriz_monomio(matrices, exponentes, p)
              for exponentes in base]
        T = [[s_traza_matriz(
            s_matriz_multiplicar(Ms[r], Ms[s], p), p)
            for s in range(d)] for r in range(d)]
        traza = resultado.get("traza_dickson")
        if not isinstance(traza, dict):
            fallos.append("%s: traza de Dickson ausente" % etiqueta)
            continue
        if traza.get("matriz") != T:
            fallos.append("%s: la traza de Dickson no coincide" % etiqueta)
            continue
        rango = s_rango(T, p)
        if traza.get("rango") != rango:
            fallos.append("%s: rango de la traza no coincide" % etiqueta)
        if traza.get("nulidad") != d - rango:
            fallos.append("%s: nulidad de la traza no coincide" % etiqueta)
        if traza.get("dimension_jacobson") != d - rango:
            fallos.append("%s: dimension del radical no coincide" % etiqueta)
        if traza.get("es_radical") is not (rango == d):
            fallos.append("%s: marca de radical no coincide" % etiqueta)
        clasificacion = "reducido" if rango == d else "radical_no_trivial"
        if traza.get("clasificacion") != clasificacion:
            fallos.append("%s: clasificacion del algebra no coincide"
                          % etiqueta)
        nucleo = traza.get("nucleo")
        if not isinstance(nucleo, list) or len(nucleo) != d - rango:
            fallos.append("%s: base del nucleo invalida" % etiqueta)
        else:
            if nucleo and s_rango(nucleo, p) != len(nucleo):
                fallos.append("%s: el nucleo declarado no es independiente"
                              % etiqueta)
            for vector in nucleo:
                if (not isinstance(vector, list) or len(vector) != d
                        or not all(type(x) is int and 0 <= x < p
                                   for x in vector)):
                    fallos.append("%s: vector del nucleo mal formado"
                                  % etiqueta)
                    break
                if any(sum(T[r][c] * vector[c] for c in range(d)) % p
                       for r in range(d)):
                    fallos.append("%s: vector fuera del nucleo" % etiqueta)
                    break
        radical = resultado.get("radical")
        if not isinstance(radical, dict):
            fallos.append("%s: certificado radical ausente" % etiqueta)
            continue
        if radical.get("dimension") != d - rango:
            fallos.append("%s: dimension del certificado radical no coincide"
                          % etiqueta)
        registros = radical.get("base")
        if not isinstance(registros, list) or len(registros) != d - rango:
            fallos.append("%s: certificado radical mal formado" % etiqueta)
        else:
            cota = 0
            ideal = True
            for registro in registros:
                if not isinstance(registro, dict):
                    fallos.append("%s: registro radical invalido" % etiqueta)
                    ideal = False
                    break
                vector = registro.get("vector")
                if (not isinstance(vector, list) or len(vector) != d
                        or not all(type(x) is int and 0 <= x < p
                                   for x in vector)):
                    fallos.append("%s: vector radical mal formado" % etiqueta)
                    ideal = False
                    break
                N = [[0] * d for _ in range(d)]
                for r, coef in enumerate(vector):
                    if not coef:
                        continue
                    for i in range(d):
                        for j in range(d):
                            N[i][j] = (N[i][j] + coef * Ms[r][i][j]) % p
                potencia = N
                indice = 1
                while any(any(x for x in fila) for fila in potencia):
                    potencia = s_matriz_multiplicar(potencia, N, p)
                    indice += 1
                    if indice > d + 1:
                        break
                nilpotente = not any(any(x for x in fila)
                                     for fila in potencia)
                if not nilpotente:
                    fallos.append("%s: el vector radical no es nilpotente"
                                  % etiqueta)
                    ideal = False
                if registro.get("indice_nilpotencia") != indice:
                    fallos.append("%s: indice de nilpotencia no coincide"
                                  % etiqueta)
                if registro.get("nilpotente") is not nilpotente:
                    fallos.append("%s: marca de nilpotencia no coincide"
                                  % etiqueta)
                for s in range(d):
                    producto = s_matriz_multiplicar(N, Ms[s], p)
                    columna = [producto[i][0] for i in range(d)]
                    if any(sum(T[r][c] * columna[c]
                               for c in range(d)) % p for r in range(d)):
                        ideal = False
                cota = max(cota, indice)
            if radical.get("ideal_verificado") is not ideal:
                fallos.append("%s: verificacion de ideal no coincide"
                              % etiqueta)
            if radical.get("cota_nilpotencia") != cota:
                fallos.append("%s: cota de nilpotencia no coincide"
                              % etiqueta)
            if radical.get("nilpotente") is not (ideal and bool(registros)):
                fallos.append("%s: marca nilpotente del radical no coincide"
                              % etiqueta)
        minimo = resultado.get("minimo_salida")
        if not isinstance(minimo, dict):
            fallos.append("%s: polinomio minimo ausente" % etiqueta)
            continue
        coeficientes = minimo.get("coeficientes")
        if (not isinstance(coeficientes, list) or len(coeficientes) < 2
                or not all(type(c) is int and 0 <= c < p
                           for c in coeficientes)
                or coeficientes[-1] != 1):
            fallos.append("%s: coeficientes del minimo invalidos" % etiqueta)
            continue
        grado = len(coeficientes) - 1
        if minimo.get("grado") != grado:
            fallos.append("%s: grado del minimo invalido" % etiqueta)
        if s_matriz_horner(coeficientes, matrices[salida], p) != [
                [0] * d for _ in range(d)]:
            fallos.append("%s: el minimo no anula la matriz" % etiqueta)
        potencias = []
        potencia = [[1 if a == b else 0 for b in range(d)]
                    for a in range(d)]
        for _ in range(grado):
            potencias.append(s_aplanar(potencia, p))
            potencia = s_matriz_multiplicar(
                potencia, matrices[salida], p)
        if s_rango(potencias, p) != grado:
            fallos.append("%s: el minimo no es minimal" % etiqueta)
        factorizacion = minimo.get("factorizacion")
        q0 = minimo.get("q0")
        if not isinstance(factorizacion, list):
            fallos.append("%s: factorizacion invalida" % etiqueta)
            continue
        if (not isinstance(q0, list)
                or not all(type(c) is int and 0 <= c < p for c in q0)):
            fallos.append("%s: factor residual invalido" % etiqueta)
            continue
        producto = list(q0)
        raices_vistas = set()
        for factor in factorizacion:
            if not isinstance(factor, dict):
                fallos.append("%s: factor invalido" % etiqueta)
                continue
            raiz = factor.get("raiz")
            multiplicidad = factor.get("multiplicidad")
            if (type(raiz) is not int or not 0 <= raiz < p
                    or type(multiplicidad) is not int or multiplicidad < 1):
                fallos.append("%s: factor mal formado" % etiqueta)
                continue
            if raiz in raices_vistas:
                fallos.append("%s: raices repetidas en la factorizacion"
                              % etiqueta)
            raices_vistas.add(raiz)
            if p_evaluar_univariado(coeficientes, raiz, p) != 0:
                fallos.append("%s: la raiz no anula el minimo" % etiqueta)
            lineal = [(p - raiz) % p, 1]
            producto = j_u_multiplicar(
                producto, j_u_potencia(lineal, multiplicidad, p), p)
        if p_recortar(producto, p) != p_recortar(coeficientes, p):
            fallos.append("%s: la factorizacion no reproduce el minimo"
                          % etiqueta)
        if minimo.get("factoriza") is not True:
            fallos.append("%s: la factorizacion no se declara completa"
                          % etiqueta)
        if resultado.get("estado") != j_estado(d, factorizacion, q0):
            fallos.append("%s: estado %r no coincide"
                          % (etiqueta, resultado.get("estado")))
        idempotentes = resultado.get("idempotentes")
        if not isinstance(idempotentes, dict):
            fallos.append("%s: idempotentes ausentes" % etiqueta)
            continue
        componentes = idempotentes.get("componentes")
        if not isinstance(componentes, list):
            fallos.append("%s: componentes invalidas" % etiqueta)
            continue
        matrices_idem = []
        rangos = []
        suma = [[0] * d for _ in range(d)]
        cuadrado_ok = True
        for componente in componentes:
            if not isinstance(componente, dict):
                fallos.append("%s: componente invalida" % etiqueta)
                cuadrado_ok = False
                break
            proyector = componente.get("proyector")
            if (not isinstance(proyector, list)
                    or not all(type(c) is int and 0 <= c < p
                               for c in proyector)):
                fallos.append("%s: proyector invalido" % etiqueta)
                cuadrado_ok = False
                break
            H = s_matriz_horner(proyector, matrices[salida], p)
            if componente.get("matriz") != H:
                fallos.append("%s: matriz idempotente no coincide" % etiqueta)
            if s_matriz_multiplicar(H, H, p) != H:
                cuadrado_ok = False
            rango_idem = s_rango(H, p)
            if componente.get("rango") != rango_idem:
                fallos.append("%s: rango idempotente no coincide" % etiqueta)
            if componente.get("traza") != s_traza_matriz(H, p):
                fallos.append("%s: traza idempotente no coincide" % etiqueta)
            matrices_idem.append(H)
            rangos.append(rango_idem)
            suma = [[(suma[i][j] + H[i][j]) % p for j in range(d)]
                    for i in range(d)]
        if not cuadrado_ok:
            fallos.append("%s: un proyector no es idempotente" % etiqueta)
        ortogonales = True
        for i in range(len(matrices_idem)):
            for j in range(i):
                if any(any(x for x in fila) for fila in
                       s_matriz_multiplicar(matrices_idem[i],
                                            matrices_idem[j], p)):
                    ortogonales = False
        identidad = [[1 if i == j else 0 for j in range(d)]
                     for i in range(d)]
        if ortogonales is not True:
            fallos.append("%s: los proyectores no son ortogonales" % etiqueta)
        if suma != identidad:
            fallos.append("%s: los proyectores no suman la identidad"
                          % etiqueta)
        if idempotentes.get("ortogonales") is not True:
            fallos.append("%s: marca de ortogonalidad no coincide" % etiqueta)
        if idempotentes.get("idempotentes") is not True:
            fallos.append("%s: marca de idempotencia no coincide" % etiqueta)
        if idempotentes.get("suma_identidad") is not True:
            fallos.append("%s: marca de suma identidad no coincide"
                          % etiqueta)
        if idempotentes.get("suma_rangos") != sum(rangos):
            fallos.append("%s: suma de rangos no coincide" % etiqueta)
        if sum(rangos) != d:
            fallos.append("%s: los rangos no cubren la dimension" % etiqueta)
        for i, componente in enumerate(componentes):
            factor = componente.get("factor")
            clase = componente.get("clase")
            if i < len(factorizacion):
                if not isinstance(factor, dict):
                    fallos.append("%s: factor de componente ausente"
                                  % etiqueta)
                    continue
                if factor.get("tipo") != "lineal":
                    fallos.append("%s: tipo de factor invalido" % etiqueta)
                if factor.get("raiz") != factorizacion[i].get("raiz"):
                    fallos.append("%s: raiz de componente no coincide"
                                  % etiqueta)
                if (factor.get("multiplicidad")
                        != factorizacion[i].get("multiplicidad")):
                    fallos.append("%s: multiplicidad no coincide" % etiqueta)
                if factorizacion[i].get("multiplicidad", 0) > 1:
                    esperada = "nilpotente"
                elif rangos[i] > 1:
                    esperada = "semisimple_multiple"
                else:
                    esperada = "simple"
                if clase != esperada:
                    fallos.append("%s: clase de componente no coincide"
                                  % etiqueta)
            else:
                if not isinstance(factor, dict) or factor.get("tipo") != "residual":
                    fallos.append("%s: factor residual ausente" % etiqueta)
                if clase != "residual":
                    fallos.append("%s: clase residual no coincide" % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("jacobson: nombres repetidos")
    if set(vistos) != {"raiz_doble_nilpotente_bn254",
                       "bifurcacion_semisimple_bn254"}:
        fallos.append("jacobson: faltan o sobran casos")


def e_eliminacion(generadores, k, internas, frontera, p, max_pasos):
    orden = list(internas) + list(frontera)
    bloque = [e_permutar(f, orden, p) for f in generadores]
    G = p_reducida(p_buchberger(bloque, p, max_pasos), p)
    extraidos = [e_despermutar(g, orden, k, p)
                 for g in G if g and e_solo_frontera(g, len(internas))]
    return G, extraidos


def e_reindexar_frontera(f, k, internas, p):
    conjunto = set(internas)
    externas = [i for i in range(k) if i not in conjunto]
    g = {}
    for monomio, coef in f.items():
        nuevo = tuple(monomio[i] for i in externas)
        g[nuevo] = (g.get(nuevo, 0) + coef) % p
    return p_normalizar(g, p)


def e_clave_polinomio(f):
    return tuple(sorted(f.items()))


def e_raiz_cuadrada(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def p_raices_grado_bajo(g, p):
    g = p_recortar(g, p)
    if len(g) <= 1:
        return []
    grado = len(g) - 1
    if grado == 1:
        return [(-g[0] * inv_mod(g[1], p)) % p]
    if grado == 2:
        a, b, c = g[2], g[1], g[0]
        discriminante = (b * b - 4 * a * c) % p
        raiz = e_raiz_cuadrada(discriminante, p)
        if raiz is None:
            return []
        inverso = inv_mod(2 * a, p)
        return sorted({((-b + raiz) * inverso) % p,
                       ((-b - raiz) * inverso) % p})
    raise ValueError("grado de raices demasiado alto")


def e_coeficientes_univariados(f, posicion):
    if not f:
        return []
    grado = max(m[posicion] for m in f)
    coeficientes = [0] * (grado + 1)
    for monomio, coef in f.items():
        if any(exponente for i, exponente in enumerate(monomio)
               if i != posicion):
            raise ValueError("el eliminador no es univariado")
        coeficientes[monomio[posicion]] = coef
    return coeficientes


def e_analizar_especializacion(generadores, k, asignaciones, salida, p,
                               max_pasos):
    especializados, libres = e_especializar(
        generadores, k, asignaciones, p)
    if salida in asignaciones:
        return {
            "asignacion": [[i, asignaciones[i] % p]
                           for i in sorted(asignaciones)],
            "libres": libres,
            "especializado": p_serializar_base(especializados),
            "dimension": 0,
            "dimension_positiva": False,
            "salidas": [asignaciones[salida] % p],
            "base_salida": [],
            "estado": "salida_fijada",
        }
    if salida not in libres:
        raise ValueError("salida fuera de la frontera")
    posicion = libres.index(salida)
    kk = len(libres)
    G = p_reducida(p_buchberger(especializados, p, max_pasos), p)
    unitario = any(g == {(0,) * kk: 1} for g in G)
    if unitario:
        dimension = 0
        positivo = False
    else:
        base = s_monomios_estandar(G, kk)
        positivo = base is None
        dimension = len(base) if base is not None else None
    if unitario:
        base_salida = []
    elif kk == 1:
        base_salida = list(G)
    else:
        internas = [i for i in range(kk) if i != posicion]
        _, base_salida = e_eliminacion(
            especializados, kk, internas, [posicion], p, max_pasos)
    salidas = None
    estado = "salida_libre"
    if unitario:
        salidas = []
        estado = "sin_punto"
    elif base_salida:
        polinomios = [e_coeficientes_univariados(f, posicion)
                      for f in base_salida]
        polinomios = [f for f in polinomios if f]
        gcd_total = []
        for polinomio in polinomios:
            if not gcd_total:
                gcd_total = polinomio
            else:
                gcd_total = p_gcd_univariado(gcd_total, polinomio, p)
        grado_gcd = len(gcd_total) - 1
        if grado_gcd <= 0:
            salidas = []
            estado = "sin_punto_fp"
        else:
            raiz_pol = p_gcd_con_xp_x(gcd_total, p)
            salidas = p_raices_grado_bajo(raiz_pol, p)
            if len(salidas) >= 2:
                estado = "ambiguedad_de_salida"
            elif positivo:
                estado = "maleabilidad_benigna"
            elif dimension == 1:
                estado = "unico_algebraico_global"
            elif not salidas:
                estado = "sin_punto_fp"
            else:
                estado = "unico_en_fp_no_en_clausura"
    return {
        "asignacion": [[i, asignaciones[i] % p]
                       for i in sorted(asignaciones)],
        "libres": libres,
        "especializado": p_serializar_base(especializados),
        "dimension": dimension,
        "dimension_positiva": positivo,
        "salidas": salidas,
        "base_salida": p_serializar_base(base_salida),
        "estado": estado,
    }


def verificar_equivalencia(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("equivalencia: faltan casos")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("equivalencia: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        etiqueta = "equivalencia/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3:
            fallos.append("%s: primo invalido" % etiqueta)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % etiqueta)
            continue
        max_pasos = resultado.get("max_pasos")
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        vars_ext = resultado.get("vars_ext")
        if (not isinstance(vars_ext, list) or not vars_ext
                or not all(type(i) is int for i in vars_ext)):
            fallos.append("%s: frontera invalida" % etiqueta)
            continue
        sistemas = []
        for campo in ("sistema_1", "sistema_2"):
            bloque = resultado.get(campo)
            if not isinstance(bloque, dict):
                fallos.append("%s: %s ausente" % (etiqueta, campo))
                sistemas.append(None)
                continue
            k = bloque.get("k")
            internas = bloque.get("internas")
            frontera = bloque.get("frontera")
            if (type(k) is not int or k < 2
                    or not isinstance(internas, list)
                    or not isinstance(frontera, list)
                    or not internas or not frontera
                    or set(internas) & set(frontera)
                    or set(internas) | set(frontera) != set(range(k))):
                fallos.append("%s: bloques de %s invalidos"
                              % (etiqueta, campo))
                sistemas.append(None)
                continue
            if frontera != vars_ext:
                fallos.append("%s: frontera de %s no coincide"
                              % (etiqueta, campo))
            try:
                generadores = n_deserializar_sistema(
                    bloque.get("generadores"), p)
            except ValueError:
                fallos.append("%s: generadores de %s invalidos"
                              % (etiqueta, campo))
                sistemas.append(None)
                continue
            if any(len(m) != k for f in generadores for m in f):
                fallos.append("%s: dimensiones de %s incompatibles"
                              % (etiqueta, campo))
                sistemas.append(None)
                continue
            try:
                G, extraidos = e_eliminacion(
                    generadores, k, internas, frontera, p, max_pasos)
            except Exception:
                fallos.append("%s: la eliminacion de %s no recomputa"
                              % (etiqueta, campo))
                sistemas.append(None)
                continue
            eliminacion = bloque.get("eliminacion")
            if not isinstance(eliminacion, dict):
                fallos.append("%s: eliminacion de %s ausente"
                              % (etiqueta, campo))
                sistemas.append(None)
                continue
            if eliminacion.get("k") != k:
                fallos.append("%s: k de eliminacion no coincide" % etiqueta)
            if eliminacion.get("internas") != internas:
                fallos.append("%s: internas de eliminacion no coinciden"
                              % etiqueta)
            if eliminacion.get("frontera") != frontera:
                fallos.append("%s: frontera de eliminacion no coincide"
                              % etiqueta)
            if eliminacion.get("orden_bloque") != list(internas) + list(frontera):
                fallos.append("%s: orden de bloque no coincide" % etiqueta)
            if eliminacion.get("max_pasos") != max_pasos:
                fallos.append("%s: max_pasos de eliminacion no coincide"
                              % etiqueta)
            if not p_es_groebner(G, p):
                fallos.append("%s: la base de bloque de %s no es de Groebner"
                              % (etiqueta, campo))
            try:
                declarada_bloque = n_deserializar_sistema(
                    eliminacion.get("base_reducida_bloque"), p)
                declarados_elim = n_deserializar_sistema(
                    eliminacion.get("eliminacion"), p)
                cofactores = [n_deserializar_sistema(c, p)
                              for c in (eliminacion.get("cofactores") or [])]
            except ValueError:
                fallos.append("%s: eliminacion de %s mal serializada"
                              % (etiqueta, campo))
                sistemas.append(None)
                continue
            if not e_misma_base(G, declarada_bloque, p):
                fallos.append("%s: la base de bloque de %s no coincide"
                              % (etiqueta, campo))
            principales = [p_termino_principal(g)[0] for g in G if g]
            declarados_lm = [tuple(m) for m in
                             (eliminacion.get("monomios_principales_bloque")
                              or [])]
            if sorted(principales) != sorted(declarados_lm):
                fallos.append("%s: monomios de %s no coinciden"
                              % (etiqueta, campo))
            if not e_misma_base(extraidos, declarados_elim, p):
                fallos.append("%s: eliminadores de %s no coinciden"
                              % (etiqueta, campo))
            if len(cofactores) != len(declarados_elim):
                fallos.append("%s: numero de cofactores de %s invalido"
                              % (etiqueta, campo))
            else:
                for g_ext, fila in zip(declarados_elim, cofactores):
                    if len(fila) != len(generadores):
                        fallos.append("%s: cofactores de %s incompatibles"
                                      % (etiqueta, campo))
                        break
                    total = {}
                    for f, h in zip(generadores, fila):
                        total = p_sumar(total, p_multiplicar(f, h, p), p)
                    if total != g_ext:
                        fallos.append("%s: identidad de cofactores de %s "
                                      "falla" % (etiqueta, campo))
                        break
            if eliminacion.get("identidad_verificada") is not True:
                fallos.append("%s: identidad de eliminacion no declarada"
                              % etiqueta)
            if eliminacion.get("teorema_eliminacion") is not True:
                fallos.append("%s: teorema de eliminacion no declarado"
                              % etiqueta)
            if eliminacion.get("variables_eliminadas") != len(internas):
                fallos.append("%s: variables eliminadas de %s no coinciden"
                              % (etiqueta, campo))
            base_front = [e_reindexar_frontera(f, k, internas, p)
                          for f in extraidos]
            try:
                declarada_front = n_deserializar_sistema(
                    bloque.get("base_frontera"), p)
            except ValueError:
                fallos.append("%s: base de frontera de %s invalida"
                              % (etiqueta, campo))
                sistemas.append(None)
                continue
            if any(len(m) != len(vars_ext)
                   for f in declarada_front for m in f):
                fallos.append("%s: dimension de frontera de %s invalida"
                              % (etiqueta, campo))
            if not e_misma_base(base_front, declarada_front, p):
                fallos.append("%s: base de frontera de %s no coincide"
                              % (etiqueta, campo))
            sistemas.append({
                "generadores": generadores,
                "k": k,
                "base_front": base_front,
                "declarada_front": declarada_front,
            })
        if any(sistema is None for sistema in sistemas):
            continue
        equivalencia = resultado.get("equivalencia")
        if not isinstance(equivalencia, dict):
            fallos.append("%s: equivalencia ausente" % etiqueta)
            continue
        pertenece_total = {}
        for campo, origen, destino in (
                ("inclusion_1_en_2", sistemas[0], sistemas[1]),
                ("inclusion_2_en_1", sistemas[1], sistemas[0])):
            registros = equivalencia.get(campo)
            if (not isinstance(registros, list)
                    or len(registros) != len(origen["declarada_front"])):
                fallos.append("%s: %s mal formada" % (etiqueta, campo))
                pertenece_total[campo] = False
                continue
            declarados = []
            completa = True
            for registro in registros:
                if not isinstance(registro, dict):
                    fallos.append("%s: registro de %s invalido"
                                  % (etiqueta, campo))
                    completa = False
                    continue
                try:
                    g = n_deserializar_polinomio(
                        registro.get("polinomio"), p)
                    cof_decl = n_deserializar_sistema(
                        registro.get("cofactores"), p)
                    resto_decl = n_deserializar_polinomio(
                        registro.get("resto"), p)
                except ValueError:
                    fallos.append("%s: registro de %s mal serializado"
                                  % (etiqueta, campo))
                    completa = False
                    continue
                if g in origen["base_front"]:
                    declarados.append(g)
                _, resto = p_dividir(g, destino["declarada_front"], p)
                if resto != resto_decl:
                    fallos.append("%s: resto de %s no coincide"
                                  % (etiqueta, campo))
                    completa = False
                pertenece = not resto
                if registro.get("pertenece") is not pertenece:
                    fallos.append("%s: marca de pertenencia de %s no coincide"
                                  % (etiqueta, campo))
                    completa = False
                if not pertenece:
                    completa = False
                if len(cof_decl) != len(destino["declarada_front"]):
                    fallos.append("%s: cofactores de %s incompatibles"
                                  % (etiqueta, campo))
                    completa = False
                else:
                    total = {}
                    for h, f in zip(cof_decl, destino["declarada_front"]):
                        total = p_sumar(total, p_multiplicar(h, f, p), p)
                    if total != g:
                        fallos.append("%s: cofactores de %s no reproducen"
                                      % (etiqueta, campo))
                        completa = False
            if (sorted(e_clave_polinomio(g) for g in declarados)
                    != sorted(e_clave_polinomio(g)
                              for g in origen["base_front"])):
                fallos.append("%s: %s no cubre la base de origen"
                              % (etiqueta, campo))
                completa = False
            pertenece_total[campo] = completa
        equivalentes = (pertenece_total.get("inclusion_1_en_2") is True
                        and pertenece_total.get("inclusion_2_en_1") is True)
        if equivalencia.get("equivalentes") is not equivalentes:
            fallos.append("%s: marca de equivalencia no coincide" % etiqueta)
        testigo = equivalencia.get("testigo_separador")
        if equivalentes:
            if testigo is not None:
                fallos.append("%s: testigo separador en sistema equivalente"
                              % etiqueta)
        else:
            if not isinstance(testigo, dict):
                fallos.append("%s: falta testigo separador" % etiqueta)
            else:
                origen = testigo.get("origen")
                if origen not in (1, 2):
                    fallos.append("%s: origen del testigo invalido" % etiqueta)
                else:
                    par = ((sistemas[0], sistemas[1]) if origen == 1
                           else (sistemas[1], sistemas[0]))
                    try:
                        g = n_deserializar_polinomio(
                            testigo.get("polinomio"), p)
                        resto_decl = n_deserializar_polinomio(
                            testigo.get("resto"), p)
                    except ValueError:
                        fallos.append("%s: testigo mal serializado"
                                      % etiqueta)
                        continue
                    _, resto = p_dividir(g, par[1]["declarada_front"], p)
                    if resto != resto_decl:
                        fallos.append("%s: resto del testigo no coincide"
                                      % etiqueta)
                    if not resto:
                        fallos.append("%s: el testigo no separa" % etiqueta)
                    if g not in par[0]["base_front"]:
                        fallos.append("%s: el testigo no esta en su origen"
                                      % etiqueta)
        especializaciones = resultado.get("especializaciones")
        if not isinstance(especializaciones, list):
            fallos.append("%s: especializaciones invalidas" % etiqueta)
            continue
        for solicitud in especializaciones:
            if not isinstance(solicitud, dict):
                fallos.append("%s: especializacion invalida" % etiqueta)
                continue
            variable = solicitud.get("variable")
            valor = solicitud.get("valor")
            salida = solicitud.get("salida")
            if (type(variable) is not int or type(valor) is not int
                    or type(salida) is not int):
                fallos.append("%s: especializacion mal formada" % etiqueta)
                continue
            try:
                esperado_1 = e_analizar_especializacion(
                    sistemas[0]["generadores"], sistemas[0]["k"],
                    {variable: valor}, salida, p, max_pasos)
                esperado_2 = e_analizar_especializacion(
                    sistemas[1]["generadores"], sistemas[1]["k"],
                    {variable: valor}, salida, p, max_pasos)
            except Exception:
                fallos.append("%s: la especializacion no recomputa"
                              % etiqueta)
                continue
            for campo, esperado in (("sistema_1", esperado_1),
                                    ("sistema_2", esperado_2)):
                declarado = solicitud.get(campo)
                if not isinstance(declarado, dict):
                    fallos.append("%s: especializacion de %s ausente"
                                  % (etiqueta, campo))
                    continue
                if declarado.get("asignacion") != esperado["asignacion"]:
                    fallos.append("%s: asignacion de %s no coincide"
                                  % (etiqueta, campo))
                if declarado.get("libres") != esperado["libres"]:
                    fallos.append("%s: libres de %s no coinciden"
                                  % (etiqueta, campo))
                if declarado.get("especializado") != esperado["especializado"]:
                    fallos.append("%s: sistema especializado de %s no coincide"
                                  % (etiqueta, campo))
                if declarado.get("dimension") != esperado["dimension"]:
                    fallos.append("%s: dimension de %s no coincide"
                                  % (etiqueta, campo))
                if (declarado.get("dimension_positiva")
                        is not esperado["dimension_positiva"]):
                    fallos.append("%s: dimension positiva de %s no coincide"
                                  % (etiqueta, campo))
                if declarado.get("salidas") != esperado["salidas"]:
                    fallos.append("%s: salidas de %s no coinciden"
                                  % (etiqueta, campo))
                try:
                    base_decl = n_deserializar_sistema(
                        declarado.get("base_salida"), p)
                except ValueError:
                    fallos.append("%s: base de salida de %s invalida"
                                  % (etiqueta, campo))
                    continue
                if not e_misma_base(
                        base_decl,
                        [n_deserializar_polinomio(f, p)
                         for f in esperado["base_salida"]], p):
                    fallos.append("%s: base de salida de %s no coincide"
                                  % (etiqueta, campo))
                if declarado.get("estado") != esperado["estado"]:
                    fallos.append("%s: estado de %s no coincide"
                                  % (etiqueta, campo))
            difieren = (esperado_1["estado"] != esperado_2["estado"]
                        or esperado_1["salidas"] != esperado_2["salidas"])
            if solicitud.get("difieren") is not difieren:
                fallos.append("%s: marca de diferencia no coincide"
                              % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("equivalencia: nombres repetidos")
    if set(vistos) != {"mux1_aritmetico_vs_cuadratico_bn254",
                       "is_zero_esquema_bn254"}:
        fallos.append("equivalencia: faltan o sobran casos")


def p_misma_base_orden(A, B, p, orden):
    return ({tuple(sorted(p_monico_orden(g, p, orden).items()))
             for g in A if g}
            == {tuple(sorted(p_monico_orden(h, p, orden).items()))
                for h in B if h})


def p_comprimir_frontera(f, frontera):
    h = {}
    for m, c in f.items():
        h[tuple(m[i] for i in frontera)] = c
    return h


def p_gcd_frontera(base, frontera, salida, p):
    m = len(frontera)
    posicion = frontera.index(salida)
    polinomios = []
    for g in base:
        comprimido = {}
        for monomio, coeficiente in g.items():
            comprimido[tuple(monomio[i] for i in frontera)] = coeficiente
        coeficientes = p_univariada(comprimido, posicion, m)
        if coeficientes:
            polinomios.append(coeficientes)
    if not polinomios:
        return []
    gcd = polinomios[0]
    for otro in polinomios[1:]:
        gcd = p_gcd_univariado(gcd, otro, p)
    return p_recortar(gcd, p)


def p_numero_raices(g, p):
    """Numero de raices distintas en F_p sin enumerar el cuerpo."""
    g = p_recortar(g, p)
    if len(g) <= 1:
        return 0
    return len(p_gcd_con_xp_x(g, p)) - 1


def p_estado_comparacion(genericas, de_fibra):
    extra = sorted(set(de_fibra) - set(genericas))
    excluidos = sorted(set(genericas) - set(de_fibra))
    if extra and excluidos:
        estado = "fibra_anade_y_excluye_puntos"
    elif extra:
        estado = "fibra_anade_puntos"
    elif excluidos:
        estado = "fibra_excluye_punto_generico"
    elif list(genericas) == list(de_fibra):
        estado = "rama_generica_y_fibra_coinciden"
    else:
        estado = "sin_salidas"
    return {
        "salidas_generico": sorted(genericas),
        "salidas_fibra": sorted(de_fibra),
        "salidas_solo_en_fibra": extra,
        "salidas_solo_en_generico": excluidos,
        "estado": estado,
    }


def v9_verificar_rama(bloque, base_esperada, k, internas, frontera, salida,
                      p, max_pasos, etiqueta, fallos):
    if not isinstance(bloque, dict):
        fallos.append("%s: rama ausente" % etiqueta)
        return None
    declarada = bloque.get("base_frontera")
    try:
        base = n_deserializar_sistema(declarada, p)
    except ValueError:
        fallos.append("%s: base de frontera mal serializada" % etiqueta)
        return None
    if any(len(m) != k for f in base for m in f):
        fallos.append("%s: dimensiones de frontera incompatibles" % etiqueta)
        return None
    if not e_misma_base(base, base_esperada, p):
        fallos.append("%s: la base de frontera no recomputa" % etiqueta)
    comprimidos = []
    for g in base_esperada:
        h = {}
        for monomio, coeficiente in g.items():
            h[tuple(monomio[i] for i in frontera)] = coeficiente
        comprimidos.append(p_normalizar(h, p))
    try:
        G = p_reducida(p_buchberger(comprimidos, p, max_pasos), p)
    except Exception:
        fallos.append("%s: la dimension no recomputa" % etiqueta)
        return None
    dimension = p_dimension_krull(G, len(frontera), p)
    dimension_cociente = p_dimension_cociente(G, len(frontera), p)
    unitario = any(g == {(0,) * len(frontera): 1} for g in G)
    if bloque.get("krull") != dimension:
        fallos.append("%s: la dimension de Krull no coincide" % etiqueta)
    if bloque.get("dimension_cociente") != dimension_cociente:
        fallos.append("%s: la dimension del cociente no coincide" % etiqueta)
    if bloque.get("dimension_positiva") != (dimension_cociente is None):
        fallos.append("%s: la marca de dimension positiva no coincide"
                      % etiqueta)
    if bloque.get("ideal_unitario") != unitario:
        fallos.append("%s: la marca de ideal unitario no coincide" % etiqueta)
    gcd = p_gcd_frontera(base_esperada, frontera, salida, p)
    declaradas = bloque.get("salidas")
    validas = (isinstance(declaradas, list)
               and all(type(x) is int and 0 <= x < p for x in declaradas))
    if not validas:
        fallos.append("%s: salidas mal formadas" % etiqueta)
        return None
    if len(set(declaradas)) != len(declaradas):
        fallos.append("%s: salidas repetidas" % etiqueta)
    if len(gcd) > 1:
        for x in declaradas:
            if p_evaluar_univariado(gcd, x, p) != 0:
                fallos.append("%s: una salida no es raiz" % etiqueta)
                break
    elif declaradas:
        fallos.append("%s: se declaran salidas sin polinomio" % etiqueta)
    if p_numero_raices(gcd, p) != len(declaradas):
        fallos.append("%s: faltan o sobran raices" % etiqueta)
    return sorted(declaradas)


def verificar_saturacion(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("saturacion: faltan casos")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("saturacion: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        etiqueta = "saturacion/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3:
            fallos.append("%s: primo invalido" % etiqueta)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % etiqueta)
            continue
        saturacion = resultado.get("saturacion")
        if not isinstance(saturacion, dict):
            fallos.append("%s: bloque de saturacion ausente" % etiqueta)
            continue
        k = resultado.get("k")
        internas = resultado.get("internas")
        frontera = resultado.get("frontera")
        variable = resultado.get("variable_saturante")
        salida = resultado.get("salida")
        max_pasos = resultado.get("max_pasos")
        if type(k) is not int or k < 2:
            fallos.append("%s: k invalido" % etiqueta)
            continue
        if (not isinstance(internas, list) or not isinstance(frontera, list)
                or not internas or not frontera
                or set(internas) & set(frontera)
                or set(internas) | set(frontera) != set(range(k))):
            fallos.append("%s: descomposicion invalida" % etiqueta)
            continue
        if type(variable) is not int or not 0 <= variable < k:
            fallos.append("%s: variable saturante invalida" % etiqueta)
            continue
        if type(salida) is not int or not 0 <= salida < k:
            fallos.append("%s: salida invalida" % etiqueta)
            continue
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % etiqueta)
            continue
        if any(len(m) != k for f in generadores for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        f = p_variable(variable, k)
        aumentados = [{(0,) + m: c for m, c in g.items()}
                      for g in generadores if g]
        relacion = p_restar(p_constante(1, k + 1, p),
                            {(1,) + m: c for m, c in f.items()}, p)
        aumentados.append(relacion)
        try:
            G_bloque = p_reducida(p_buchberger(aumentados, p, max_pasos), p)
        except Exception:
            fallos.append("%s: la base aumentada no recomputa" % etiqueta)
            continue
        declarada_bloque = None
        try:
            declarada_bloque = n_deserializar_sistema(
                saturacion.get("base_bloque"), p)
        except ValueError:
            fallos.append("%s: base aumentada mal serializada" % etiqueta)
        if declarada_bloque is not None and not e_misma_base(
                declarada_bloque, G_bloque, p):
            fallos.append("%s: la base aumentada no coincide" % etiqueta)
        if not p_es_groebner(G_bloque, p):
            fallos.append("%s: la base aumentada no es de Groebner" % etiqueta)
        extraidos = []
        for g in G_bloque:
            sin_t = {}
            usa_t = False
            for monomio, coeficiente in g.items():
                if monomio[0]:
                    usa_t = True
                    break
                sin_t[monomio[1:]] = coeficiente
            if not usa_t:
                extraidos.append(p_normalizar(sin_t, p))
        G_saturada = p_reducida(extraidos, p) if extraidos else []
        try:
            declarada_saturada = n_deserializar_sistema(
                saturacion.get("base_saturada"), p)
        except ValueError:
            fallos.append("%s: base saturada mal serializada" % etiqueta)
            continue
        if not e_misma_base(declarada_saturada, G_saturada, p):
            fallos.append("%s: la base saturada no recomputa" % etiqueta)
        unitaria = any(g == {(0,) * k: 1} for g in G_saturada)
        if saturacion.get("ideal_unitario") != unitaria:
            fallos.append("%s: la marca de ideal unitario no coincide"
                          % etiqueta)
        principales_bloque = [list(p_termino_principal(g)[0])
                             for g in G_bloque if g]
        if (saturacion.get("monomios_principales_bloque")
                != principales_bloque):
            fallos.append("%s: monomios principales aumentados no coinciden"
                          % etiqueta)
        principales = [list(p_termino_principal(g)[0])
                       for g in G_saturada if g]
        if saturacion.get("monomios_principales") != principales:
            fallos.append("%s: monomios principales no coinciden" % etiqueta)
        try:
            G_I = p_reducida(p_buchberger(generadores, p, max_pasos), p)
        except Exception:
            fallos.append("%s: la base original no recomputa" % etiqueta)
            continue
        registros = saturacion.get("generadores_saturados")
        if not isinstance(registros, list):
            fallos.append("%s: generadores saturados ausentes" % etiqueta)
            continue
        polinomios = []
        exponente_global = 0
        for registro in registros:
            if not isinstance(registro, dict):
                fallos.append("%s: registro saturado invalido" % etiqueta)
                continue
            try:
                g = n_deserializar_polinomio(
                    registro.get("polinomio"), p)
                exponente = registro.get("exponente_minimo")
                cofactores = [n_deserializar_polinomio(h, p) for h in
                              (registro.get("cofactores") or [])]
            except ValueError:
                fallos.append("%s: registro saturado mal serializado"
                              % etiqueta)
                continue
            polinomios.append(p_normalizar(g, p))
            if type(exponente) is not int or exponente < 1:
                fallos.append("%s: exponente minimo invalido" % etiqueta)
                continue
            exponente_global = max(exponente_global, exponente)
            if len(cofactores) != len(generadores):
                fallos.append("%s: numero de cofactores invalido" % etiqueta)
                continue
            if registro.get("identidad_verificada") is not True:
                fallos.append("%s: identidad no marcada" % etiqueta)
            lhs = p_multiplicar(p_potencia(f, exponente, p, k), g, p)
            rhs = {}
            for factor, h in zip(generadores, cofactores):
                rhs = p_sumar(rhs, p_multiplicar(factor, h, p), p)
            if p_normalizar(lhs, p) != p_normalizar(rhs, p):
                fallos.append("%s: los cofactores no reproducen f^r g"
                              % etiqueta)
            for menor in range(1, exponente):
                objetivo = p_multiplicar(
                    p_potencia(f, menor, p, k), g, p)
                _, resto = p_dividir(objetivo, G_I, p)
                if not resto:
                    fallos.append("%s: el exponente no es minimo" % etiqueta)
                    break
        if not e_misma_base(polinomios, G_saturada, p):
            fallos.append("%s: los registros no cubren la base saturada"
                          % etiqueta)
        if len(polinomios) != len(G_saturada):
            fallos.append("%s: faltan o sobran registros saturados"
                          % etiqueta)
        if saturacion.get("exponente_global") != exponente_global:
            fallos.append("%s: el exponente global no coincide" % etiqueta)
        generico = resultado.get("generico")
        fibra = resultado.get("fibra")
        try:
            _, extraidos_generico = e_eliminacion(
                G_saturada, k, internas, frontera, p, max_pasos)
            _, extraidos_fibra = e_eliminacion(
                list(generadores) + [f], k, internas, frontera, p, max_pasos)
        except Exception:
            fallos.append("%s: la eliminacion no recomputa" % etiqueta)
            continue
        salidas_generico = v9_verificar_rama(
            generico, extraidos_generico, k, internas, frontera, salida,
            p, max_pasos, "%s/generico" % etiqueta, fallos)
        salidas_fibra = v9_verificar_rama(
            fibra, extraidos_fibra, k, internas, frontera, salida,
            p, max_pasos, "%s/fibra" % etiqueta, fallos)
        if salidas_generico is not None and salidas_fibra is not None:
            esperada = p_estado_comparacion(salidas_generico, salidas_fibra)
            if resultado.get("comparacion") != esperada:
                fallos.append("%s: la comparacion no recomputa" % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("saturacion: nombres repetidos")
    if set(vistos) != {"is_zero_vulnerable_saturacion_bn254",
                       "is_zero_blindado_saturacion_bn254"}:
        fallos.append("saturacion: faltan o sobran casos")


def p_factorial(n):
    total = 1
    for i in range(2, n + 1):
        total *= i
    return total


def p_fraccion(coeficiente):
    if (not isinstance(coeficiente, list) or len(coeficiente) != 2
            or type(coeficiente[0]) is not int
            or type(coeficiente[1]) is not int
            or coeficiente[1] == 0):
        raise ValueError("coeficiente racional invalido")
    return Fraction(coeficiente[0], coeficiente[1])


def p_evaluar_racional(coeficientes, x):
    acc = Fraction(0)
    for coeficiente in reversed(coeficientes):
        acc = acc * x + coeficiente
    return acc


def verificar_hilbert(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("hilbert: faltan casos")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("hilbert: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        etiqueta = "hilbert/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3:
            fallos.append("%s: primo invalido" % etiqueta)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % etiqueta)
            continue
        k = resultado.get("k")
        max_pasos = resultado.get("max_pasos")
        if type(k) is not int or not 1 <= k <= 64:
            fallos.append("%s: k invalido" % etiqueta)
            continue
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % etiqueta)
            continue
        if any(len(m) != k for f in generadores for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        try:
            G_lex = p_reducida(p_buchberger(generadores, p, max_pasos), p)
            G_grlex = p_buchberger_orden(
                generadores, p, max_pasos, "grlex")
        except Exception:
            fallos.append("%s: las bases no recomputan" % etiqueta)
            continue
        try:
            declarada_lex = n_deserializar_sistema(
                resultado.get("base_reducida_lex"), p)
            declarada_grlex = n_deserializar_sistema(
                resultado.get("base_reducida_grlex"), p)
        except ValueError:
            fallos.append("%s: bases mal serializadas" % etiqueta)
            continue
        if not p_misma_base_orden(G_lex, declarada_lex, p, "lex"):
            fallos.append("%s: la base lex no coincide" % etiqueta)
        if not p_misma_base_orden(G_grlex, declarada_grlex, p, "grlex"):
            fallos.append("%s: la base grlex no coincide" % etiqueta)
        if not p_es_groebner_orden(G_lex, p, "lex"):
            fallos.append("%s: la base lex no es de Groebner" % etiqueta)
        if not p_es_reducida_orden(G_lex, p, "lex"):
            fallos.append("%s: la base lex no es reducida" % etiqueta)
        if not p_es_groebner_orden(G_grlex, p, "grlex"):
            fallos.append("%s: la base grlex no es de Groebner" % etiqueta)
        if not p_es_reducida_orden(G_grlex, p, "grlex"):
            fallos.append("%s: la base grlex no es reducida" % etiqueta)
        principales_lex = [list(p_termino_principal_orden(g, "lex")[0])
                           for g in G_lex if g]
        principales_grlex = [list(p_termino_principal_orden(g, "grlex")[0])
                             for g in G_grlex if g]
        if resultado.get("monomios_principales_lex") != principales_lex:
            fallos.append("%s: monomios principales lex no coinciden"
                          % etiqueta)
        if (resultado.get("monomios_principales_grlex")
                != principales_grlex):
            fallos.append("%s: monomios principales grlex no coinciden"
                          % etiqueta)
        base_lex = p_base_estandar_orden(G_lex, k, "lex")
        base_grlex = p_base_estandar_orden(G_grlex, k, "grlex")
        cero_dim = base_lex is not None and base_grlex is not None
        if cero_dim and len(base_lex) != len(base_grlex):
            fallos.append("%s: las bases estandar no coinciden" % etiqueta)
        if resultado.get("cero_dim") != cero_dim:
            fallos.append("%s: la marca cero-dimensional no coincide"
                          % etiqueta)
        dimension_cociente = len(base_lex) if cero_dim else None
        if resultado.get("dimension_cociente") != dimension_cociente:
            fallos.append("%s: la dimension del cociente no coincide"
                          % etiqueta)
        if resultado.get("tamano_base_lex") != (
                len(base_lex) if base_lex is not None else None):
            fallos.append("%s: el tamano de la base lex no coincide"
                          % etiqueta)
        if resultado.get("tamano_base_grlex") != (
                len(base_grlex) if base_grlex is not None else None):
            fallos.append("%s: el tamano de la base grlex no coincide"
                          % etiqueta)
        if resultado.get("base_estandar_lex") != (
                [list(m) for m in base_lex] if base_lex is not None else None):
            fallos.append("%s: la base estandar lex no coincide" % etiqueta)
        if resultado.get("base_estandar_grlex") != (
                [list(m) for m in base_grlex]
                if base_grlex is not None else None):
            fallos.append("%s: la base estandar grlex no coincide" % etiqueta)
        dimension = p_dimension_krull(G_lex, k, p)
        if resultado.get("dimension_krull") != dimension:
            fallos.append("%s: la dimension de Krull no coincide" % etiqueta)
        unitario = any(g == {(0,) * k: 1} for g in G_lex)
        if resultado.get("ideal_unitario") != unitario:
            fallos.append("%s: la marca de ideal unitario no coincide"
                          % etiqueta)
        s_max = resultado.get("s_max")
        s_0 = resultado.get("s_0")
        if type(s_max) is not int or s_max < 0:
            fallos.append("%s: s_max invalido" % etiqueta)
            continue
        if type(s_0) is not int or s_0 < 0:
            fallos.append("%s: s_0 invalido" % etiqueta)
            continue
        valores, por_grado = p_funcion_hilbert(
            [tuple(m) for m in principales_grlex], k, s_max)
        if resultado.get("valores_hilbert") != valores:
            fallos.append("%s: la funcion de Hilbert no recomputa"
                          % etiqueta)
        if resultado.get("conteos_por_grado") != por_grado:
            fallos.append("%s: los conteos por grado no recomputan"
                          % etiqueta)
        try:
            polinomio = [p_fraccion(c) for c in
                         (resultado.get("hilbert_polynomial") or [])]
        except ValueError:
            fallos.append("%s: el polinomio de Hilbert es invalido"
                          % etiqueta)
            continue
        while len(polinomio) > 1 and polinomio[-1] == 0:
            polinomio.pop()
        grado = len(polinomio) - 1 if any(polinomio) else -1
        if resultado.get("grado_polinomio") != grado:
            fallos.append("%s: el grado del polinomio no coincide"
                          % etiqueta)
        if grado != dimension:
            fallos.append("%s: el grado no es la dimension de Krull"
                          % etiqueta)
        if resultado.get("coincide_dimension") != (grado == dimension):
            fallos.append("%s: la marca de dimension no coincide" % etiqueta)
        primero = None
        for s in range(s_max + 1):
            if all(p_evaluar_racional(polinomio, t) == valores[t]
                   for t in range(s, s_max + 1)):
                primero = s
                break
        if primero != s_0:
            fallos.append("%s: el indice de estabilizacion no coincide"
                          % etiqueta)
        cota = resultado.get("cota_estabilizacion")
        if type(cota) is not int or cota < 0:
            fallos.append("%s: cota de estabilizacion invalida" % etiqueta)
        elif s_0 > cota:
            fallos.append("%s: s_0 excede la cota" % etiqueta)
        else:
            if s_max - s_0 < dimension:
                fallos.append("%s: ventana de estabilidad insuficiente"
                              % etiqueta)
        if grado >= 0:
            lider = polinomio[grado]
            valor = lider * p_factorial(grado)
            if valor.denominator != 1:
                fallos.append("%s: la multiplicidad no es entera" % etiqueta)
            else:
                multiplicidad = valor.numerator
                if multiplicidad < 0:
                    fallos.append("%s: la multiplicidad es negativa"
                                  % etiqueta)
                if resultado.get("multiplicidad") != multiplicidad:
                    fallos.append("%s: la multiplicidad no coincide"
                                  % etiqueta)
                if cero_dim and multiplicidad != dimension_cociente:
                    fallos.append("%s: en dimension 0 la multiplicidad no "
                                  "es la dimension del cociente" % etiqueta)
        else:
            if resultado.get("multiplicidad") != 0:
                fallos.append("%s: la multiplicidad deberia ser cero"
                              % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("hilbert: nombres repetidos")
    if set(vistos) != {"num2bits3_blindado_bn254",
                       "raiz_doble_nilpotente_bn254",
                       "bifurcacion_semisimple_bn254",
                       "is_zero_blindado_bn254",
                       "num2bits3_vulnerable_bn254",
                       "mux1_aritmetico_bn254",
                       "mux1_aritmetico_sin_booleano_bn254"}:
        fallos.append("hilbert: faltan o sobran casos")


def p_incrustar_t(f):
    return {(0,) + m: c for m, c in f.items()}


def p_extraer_sin_t(f):
    g = {}
    for m, c in f.items():
        if m[0]:
            return None
        g[m[1:]] = c
    return g


def p_desde_univariada(coeficientes, var, k, p):
    f = {}
    for i, c in enumerate(coeficientes):
        c %= p
        if c:
            m = [0] * k
            m[var] = i
            f[tuple(m)] = c
    return f


def p_permutar(f, orden):
    return {tuple(m[j] for j in orden): c for m, c in f.items()}


def p_generador_univariado(generadores, k, objetivo, p, max_pasos):
    orden = [j for j in range(k) if j != objetivo] + [objetivo]
    G = p_buchberger([p_permutar(f, orden) for f in generadores if f],
                     p, max_pasos)
    polinomios = []
    for g in G:
        if all(not m[j] for m in g for j in range(k - 1)):
            coefs = p_univariada(g, k - 1, k)
            if coefs and len(coefs) > 1:
                polinomios.append(coefs)
    if not polinomios:
        return None
    resultado = polinomios[0]
    for pol in polinomios[1:]:
        resultado = p_gcd_univariado(resultado, pol, p)
    if len(resultado) <= 1:
        return None
    inverso = inv_mod(resultado[-1], p)
    return [(c * inverso) % p for c in resultado]


def p_parte_sin_cuadrados(coefs, p):
    coefs = p_recortar(coefs, p)
    if len(coefs) <= 1:
        return coefs
    derivada = [(i * coefs[i]) % p for i in range(1, len(coefs))]
    if not derivada:
        return coefs
    comun = p_gcd_univariado(coefs, derivada, p)
    if len(comun) <= 1:
        resultado = coefs
    else:
        resultado = p_dividir_univariado(coefs, comun, p)[0]
    if not resultado:
        return resultado
    inverso = inv_mod(resultado[-1], p)
    return [(c * inverso) % p for c in resultado]


def p_radical_base(generadores, k, p, max_pasos):
    extra = []
    for i in range(k):
        uni = p_generador_univariado(generadores, k, i, p, max_pasos)
        if uni is None:
            continue
        sc = p_parte_sin_cuadrados(uni, p)
        if len(sc) > 1:
            extra.append(p_desde_univariada(sc, i, k, p))
    return p_buchberger(list(generadores) + extra, p, max_pasos)


def p_interseccion(gen_I, gen_J, k, p, max_pasos):
    n = k + 1
    t = {(1,) + (0,) * k: 1}
    uno_menos_t = p_restar({(0,) * n: 1}, t, p)
    bloque = []
    for f in gen_I:
        if f:
            bloque.append(p_multiplicar(t, p_incrustar_t(f), p))
    for g in gen_J:
        if g:
            bloque.append(p_multiplicar(
                uno_menos_t, p_incrustar_t(g), p))
    G = p_buchberger(bloque, p, max_pasos)
    extraidos = []
    for g in G:
        sin_t = p_extraer_sin_t(g)
        if sin_t is None:
            continue
        extraidos.append(p_normalizar(sin_t, p))
    return p_reducida(extraidos, p) if extraidos else []


def p_saturar_base(generadores, f, k, p, max_pasos):
    n = k + 1
    aumentados = [p_incrustar_t(g) for g in generadores if g]
    relacion = p_restar(
        p_constante(1, n, p),
        p_multiplicar(p_variable(0, n), p_incrustar_t(f), p), p)
    aumentados.append(relacion)
    G = p_buchberger(aumentados, p, max_pasos)
    extraidos = []
    for g in G:
        sin_t = p_extraer_sin_t(g)
        if sin_t is None:
            continue
        extraidos.append(p_normalizar(sin_t, p))
    return p_reducida(extraidos, p) if extraidos else []


def v10_mismo_ideal(A, B, p, max_pasos):
    return p_misma_base_orden(
        p_buchberger(A, p, max_pasos),
        p_buchberger(B, p, max_pasos), p, "lex")


def v10_pertenece(f, generadores, indices, p, max_pasos):
    otros = [generadores[i] for i in indices]
    G = p_buchberger(otros, p, max_pasos) if otros else []
    return not p_dividir(f, G, p)[1]


def v10_podar(generadores, k, p, max_pasos):
    activos = list(range(len(generadores)))
    eliminados = []
    while True:
        elegido = None
        for indice in sorted(activos, reverse=True):
            otros = [i for i in activos if i != indice]
            if v10_pertenece(generadores[indice], generadores, otros,
                             p, max_pasos):
                elegido = indice
                break
        if elegido is None:
            break
        activos.remove(elegido)
        eliminados.append(elegido)
    return activos, eliminados


def v10_verificar_hilbert(resumen, generadores, k, p, max_pasos,
                          etiqueta, fallos):
    if not isinstance(resumen, dict):
        fallos.append("%s: resumen de Hilbert ausente" % etiqueta)
        return
    try:
        G_lex = p_buchberger(generadores, p, max_pasos)
        G_grlex = p_buchberger_orden(generadores, p, max_pasos, "grlex")
    except Exception:
        fallos.append("%s: las bases no recomputan" % etiqueta)
        return
    dimension = p_dimension_krull(G_lex, k, p)
    if resumen.get("dimension_krull") != dimension:
        fallos.append("%s: la dimension de Krull no coincide" % etiqueta)
    principales = [tuple(p_termino_principal_orden(g, "grlex")[0])
                   for g in G_grlex if g]
    s_max = resumen.get("s_max")
    s_0 = resumen.get("s_0")
    if (type(s_max) is not int or s_max < 0
            or type(s_0) is not int or s_0 < 0):
        fallos.append("%s: ventana de Hilbert invalida" % etiqueta)
        return
    valores, por_grado = p_funcion_hilbert(principales, k, s_max)
    if resumen.get("valores_hilbert") != valores:
        fallos.append("%s: la funcion de Hilbert no recomputa" % etiqueta)
    if resumen.get("conteos_por_grado") != por_grado:
        fallos.append("%s: los conteos por grado no recomputan" % etiqueta)
    base_lex = p_base_estandar_orden(G_lex, k, "lex")
    if base_lex is not None:
        if resumen.get("dimension_cociente") != len(base_lex):
            fallos.append("%s: la dimension del cociente no coincide"
                          % etiqueta)
        if dimension == 0 and resumen.get("multiplicidad") != len(base_lex):
            fallos.append("%s: en dimension 0 la multiplicidad no es la "
                          "dimension del cociente" % etiqueta)
    elif resumen.get("dimension_cociente") is not None:
        fallos.append("%s: la dimension del cociente deberia ser nula"
                      % etiqueta)
    try:
        polinomio = [p_fraccion(c) for c in
                     (resumen.get("hilbert_polynomial") or [])]
    except ValueError:
        fallos.append("%s: el polinomio de Hilbert es invalido" % etiqueta)
        return
    while len(polinomio) > 1 and polinomio[-1] == 0:
        polinomio.pop()
    grado = len(polinomio) - 1 if any(polinomio) else -1
    if resumen.get("grado_polinomio") != grado:
        fallos.append("%s: el grado del polinomio no coincide" % etiqueta)
    if grado != dimension:
        fallos.append("%s: el grado no es la dimension de Krull" % etiqueta)
    if any(p_evaluar_racional(polinomio, s) != valores[s]
           for s in range(s_0, s_max + 1)):
        fallos.append("%s: el polinomio no reproduce la funcion de Hilbert"
                      % etiqueta)
    if grado >= 0:
        lider = polinomio[grado]
        valor = lider * p_factorial(grado)
        if valor.denominator != 1:
            fallos.append("%s: la multiplicidad no es entera" % etiqueta)
        elif valor.numerator != resumen.get("multiplicidad"):
            fallos.append("%s: la multiplicidad no coincide" % etiqueta)


def v10_verificar_strong_nullstellensatz(fuerte, generadores, k, p,
                                         max_pasos, etiqueta, fallos):
    if not isinstance(fuerte, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    try:
        g = n_deserializar_polinomio(fuerte.get("objetivo"), p)
        cofactores = [n_deserializar_polinomio(h, p) for h in
                      (fuerte.get("cofactores") or [])]
        aumentada = n_deserializar_sistema(
            fuerte.get("base_aumentada"), p)
    except ValueError:
        fallos.append("%s: datos mal serializados" % etiqueta)
        return
    G_I = p_buchberger(generadores, p, max_pasos)
    en_ideal = not p_dividir(g, G_I, p)[1]
    if fuerte.get("en_ideal") != en_ideal:
        fallos.append("%s: la pertenencia al ideal no coincide" % etiqueta)
    n = k + 1
    bloque = [p_incrustar_t(f) for f in generadores if f]
    relacion = p_restar(
        p_constante(1, n, p),
        p_multiplicar(p_variable(0, n), p_incrustar_t(g), p), p)
    bloque.append(relacion)
    G_aug = p_buchberger(bloque, p, max_pasos)
    unitario = any(h == {(0,) * n: 1} for h in G_aug)
    if fuerte.get("ideal_aumentado_unitario") != unitario:
        fallos.append("%s: la marca unitaria no coincide" % etiqueta)
    if fuerte.get("en_radical") != unitario:
        fallos.append("%s: la pertenencia al radical no coincide" % etiqueta)
    if not p_misma_base_orden(aumentada, G_aug, p, "lex"):
        fallos.append("%s: la base aumentada no coincide" % etiqueta)
    exponente = fuerte.get("exponente_minimo")
    if unitario:
        if type(exponente) is not int or exponente < 1:
            fallos.append("%s: exponente minimo invalido" % etiqueta)
            return
        if len(cofactores) != len(generadores):
            fallos.append("%s: numero de cofactores invalido" % etiqueta)
            return
        lhs = p_potencia(g, exponente, p, k)
        rhs = {}
        for factor, h in zip(generadores, cofactores):
            rhs = p_sumar(rhs, p_multiplicar(factor, h, p), p)
        if p_normalizar(lhs, p) != p_normalizar(rhs, p):
            fallos.append("%s: los cofactores no reproducen g^r" % etiqueta)
        for menor in range(1, exponente):
            if not p_dividir(p_potencia(g, menor, p, k), G_I, p)[1]:
                fallos.append("%s: el exponente no es minimo" % etiqueta)
                break
        if fuerte.get("identidad_verificada") is not True:
            fallos.append("%s: identidad no marcada" % etiqueta)
        if fuerte.get("minimalidad_verificada") is not True:
            fallos.append("%s: minimalidad no marcada" % etiqueta)
    else:
        if exponente is not None or cofactores:
            fallos.append("%s: un objetivo fuera del radical no lleva "
                          "cofactores" % etiqueta)


def v10_verificar_interseccion(resultado, k, p, max_pasos, etiqueta, fallos):
    try:
        gen_I = n_deserializar_sistema(resultado.get("generadores_I"), p)
        gen_J = n_deserializar_sistema(resultado.get("generadores_J"), p)
        declarada = n_deserializar_sistema(resultado.get("base"), p)
    except ValueError:
        fallos.append("%s: ideal mal serializado" % etiqueta)
        return
    if any(len(m) != k for f in gen_I + gen_J for m in f):
        fallos.append("%s: dimensiones incompatibles" % etiqueta)
        return
    try:
        esperada = p_interseccion(gen_I, gen_J, k, p, max_pasos)
    except Exception:
        fallos.append("%s: la interseccion no recomputa" % etiqueta)
        return
    if not p_misma_base_orden(declarada, esperada, p, "lex"):
        fallos.append("%s: la base de la interseccion no coincide" % etiqueta)
    G_I = p_buchberger(gen_I, p, max_pasos)
    G_J = p_buchberger(gen_J, p, max_pasos)
    for h in declarada:
        if p_dividir(h, G_I, p)[1]:
            fallos.append("%s: un generador no vive en I" % etiqueta)
            break
    for h in declarada:
        if p_dividir(h, G_J, p)[1]:
            fallos.append("%s: un generador no vive en J" % etiqueta)
            break
    principales = [list(p_termino_principal(g)[0]) for g in esperada if g]
    if resultado.get("monomios_principales") != principales:
        fallos.append("%s: monomios principales no coinciden" % etiqueta)
    if resultado.get("teorema_eliminacion") is not True:
        fallos.append("%s: falta la marca de eliminacion" % etiqueta)


def v10_verificar_descomposicion(resultado, generadores, k, p, max_pasos,
                                 etiqueta, fallos):
    try:
        f = n_deserializar_polinomio(resultado.get("saturante"), p)
        base_saturada_decl = n_deserializar_sistema(
            resultado.get("base_saturada"), p)
    except ValueError:
        fallos.append("%s: saturacion mal serializada" % etiqueta)
        return
    try:
        base_saturada = p_saturar_base(generadores, f, k, p, max_pasos)
    except Exception:
        fallos.append("%s: la saturacion no recomputa" % etiqueta)
        return
    if not p_misma_base_orden(base_saturada_decl, base_saturada, p, "lex"):
        fallos.append("%s: la base saturada no coincide" % etiqueta)
    registros = resultado.get("pruebas")
    if not isinstance(registros, list) or not registros:
        fallos.append("%s: faltan pruebas de descomposicion" % etiqueta)
        return
    for prueba in registros:
        if not isinstance(prueba, dict):
            fallos.append("%s: prueba invalida" % etiqueta)
            continue
        exponente = prueba.get("exponente")
        if type(exponente) is not int or exponente < 1:
            fallos.append("%s: exponente invalido" % etiqueta)
            continue
        fibra = list(generadores) + [p_potencia(f, exponente, p, k)]
        try:
            inter = p_interseccion(base_saturada, fibra, k, p, max_pasos)
            declarada = n_deserializar_sistema(prueba.get("interseccion"), p)
        except Exception:
            fallos.append("%s: una prueba no recomputa" % etiqueta)
            continue
        if not p_misma_base_orden(declarada, inter, p, "lex"):
            fallos.append("%s: la interseccion de la prueba no coincide"
                          % etiqueta)
        igual = v10_mismo_ideal(inter, generadores, p, max_pasos)
        if prueba.get("igual_a_I") != igual:
            fallos.append("%s: la marca igual_a_I no coincide" % etiqueta)
    m = resultado.get("exponente_m")
    if type(m) is not int or m < 1:
        fallos.append("%s: exponente_m invalido" % etiqueta)
        return
    fibra = list(generadores) + [p_potencia(f, m, p, k)]
    try:
        inter = p_interseccion(base_saturada, fibra, k, p, max_pasos)
        declarada = n_deserializar_sistema(
            resultado.get("base_interseccion"), p)
    except Exception:
        fallos.append("%s: la interseccion elegida no recomputa" % etiqueta)
        return
    if not p_misma_base_orden(declarada, inter, p, "lex"):
        fallos.append("%s: la base de interseccion no coincide" % etiqueta)
    if resultado.get("igual_a_ideal") != v10_mismo_ideal(
            inter, generadores, p, max_pasos):
        fallos.append("%s: la marca igual_a_ideal no coincide" % etiqueta)
    G_I = p_buchberger(generadores, p, max_pasos)
    cofactores = resultado.get("cofactores_interseccion_en_I")
    if not isinstance(cofactores, list):
        fallos.append("%s: faltan cofactores de interseccion" % etiqueta)
    else:
        for registro in cofactores:
            if not isinstance(registro, dict):
                fallos.append("%s: cofactor invalido" % etiqueta)
                continue
            try:
                h = n_deserializar_polinomio(registro.get("polinomio"), p)
                lista = [n_deserializar_polinomio(c, p) for c in
                         (registro.get("cofactores") or [])]
            except ValueError:
                fallos.append("%s: cofactor mal serializado" % etiqueta)
                continue
            if len(lista) != len(generadores):
                fallos.append("%s: numero de cofactores invalido" % etiqueta)
                continue
            rhs = {}
            for factor, coef in zip(generadores, lista):
                rhs = p_sumar(rhs, p_multiplicar(factor, coef, p), p)
            if p_normalizar(rhs, p) != p_normalizar(h, p):
                fallos.append("%s: los cofactores no reproducen el "
                              "generador" % etiqueta)
            if p_dividir(h, G_I, p)[1]:
                fallos.append("%s: un generador de la interseccion no vive "
                              "en I" % etiqueta)
    if resultado.get("teorema_descomposicion") is not True:
        fallos.append("%s: falta la marca de descomposicion" % etiqueta)


def v10_verificar_caso_radical(resultado, generadores, k, p, max_pasos,
                               etiqueta, fallos):
    radical = resultado.get("radical")
    if not isinstance(radical, dict):
        fallos.append("%s: radical ausente" % etiqueta)
        return
    try:
        base_decl = n_deserializar_sistema(radical.get("base_radical"), p)
    except ValueError:
        fallos.append("%s: base radical mal serializada" % etiqueta)
        return
    try:
        base = p_radical_base(generadores, k, p, max_pasos)
        idempotente = p_radical_base(base, k, p, max_pasos)
    except Exception:
        fallos.append("%s: el radical no recomputa" % etiqueta)
        return
    if not p_misma_base_orden(base_decl, base, p, "lex"):
        fallos.append("%s: la base radical no coincide" % etiqueta)
    if not p_misma_base_orden(base_decl, idempotente, p, "lex"):
        fallos.append("%s: el radical no es idempotente" % etiqueta)
    if radical.get("radical_idempotente") is not True:
        fallos.append("%s: falta la marca de idempotencia" % etiqueta)
    G_I = p_buchberger(generadores, p, max_pasos)
    dimension = p_dimension_krull(G_I, k, p)
    if radical.get("dimension_krull") != dimension or dimension != 0:
        fallos.append("%s: la dimension del radical no es cero" % etiqueta)
    principales = [list(p_termino_principal(g)[0]) for g in base if g]
    if radical.get("monomios_principales") != principales:
        fallos.append("%s: monomios principales no coinciden" % etiqueta)
    registros = radical.get("eliminacion")
    if not isinstance(registros, list) or len(registros) != k:
        fallos.append("%s: registros de eliminacion invalidos" % etiqueta)
    else:
        for i, registro in enumerate(registros):
            if not isinstance(registro, dict) or registro.get("variable") != i:
                fallos.append("%s: registro de variable invalido" % etiqueta)
                continue
            uni = p_generador_univariado(generadores, k, i, p, max_pasos)
            if uni is None:
                if registro.get("polinomio_eliminacion") is not None:
                    fallos.append("%s: se esperaba una variable libre"
                                  % etiqueta)
                continue
            sc = p_parte_sin_cuadrados(uni, p)
            polinomio = p_desde_univariada(sc, i, k, p)
            try:
                declarado_elim = n_deserializar_polinomio(
                    registro.get("polinomio_eliminacion"), p)
                declarado_sc = n_deserializar_polinomio(
                    registro.get("parte_sin_cuadrados"), p)
                cofactores = [n_deserializar_polinomio(c, p) for c in
                              (registro.get("cofactores") or [])]
            except ValueError:
                fallos.append("%s: registro mal serializado" % etiqueta)
                continue
            if (p_normalizar(declarado_elim, p)
                    != p_normalizar(
                        p_desde_univariada(uni, i, k, p), p)):
                fallos.append("%s: el generador de eliminacion no coincide"
                              % etiqueta)
            if p_normalizar(declarado_sc, p) != p_normalizar(polinomio, p):
                fallos.append("%s: la parte sin cuadrados no coincide"
                              % etiqueta)
            exponente = registro.get("exponente_minimo")
            if type(exponente) is not int or exponente < 1:
                fallos.append("%s: exponente radical invalido" % etiqueta)
                continue
            if len(cofactores) != len(generadores):
                fallos.append("%s: numero de cofactores radical invalido"
                              % etiqueta)
                continue
            for marca in ("identidad_verificada",):
                if registro.get(marca) is not True:
                    fallos.append("%s: falta la marca %s" % (etiqueta, marca))
            lhs = p_potencia(polinomio, exponente, p, k)
            rhs = {}
            for factor, coef in zip(generadores, cofactores):
                rhs = p_sumar(rhs, p_multiplicar(factor, coef, p), p)
            if p_normalizar(lhs, p) != p_normalizar(rhs, p):
                fallos.append("%s: los cofactores no reproducen el "
                              "generador radical" % etiqueta)
            for menor in range(1, exponente):
                if not p_dividir(
                        p_potencia(polinomio, menor, p, k), G_I, p)[1]:
                    fallos.append("%s: el exponente radical no es minimo"
                                  % etiqueta)
                    break
    v10_verificar_hilbert(resultado.get("hilbert_original"), generadores,
                          k, p, max_pasos, "%s/hilbert_original" % etiqueta,
                          fallos)
    v10_verificar_hilbert(resultado.get("hilbert_radical"), base_decl,
                          k, p, max_pasos, "%s/hilbert_radical" % etiqueta,
                          fallos)
    original = resultado.get("hilbert_original") or {}
    rad = resultado.get("hilbert_radical") or {}
    if isinstance(original, dict) and isinstance(rad, dict):
        comparacion = {
            "dimension_original": original.get("dimension_krull"),
            "dimension_radical": rad.get("dimension_krull"),
            "dimension_igual": (original.get("dimension_krull")
                                == rad.get("dimension_krull")),
            "multiplicidad_original": original.get("multiplicidad"),
            "multiplicidad_radical": rad.get("multiplicidad"),
            "desigualdad_multiplicidad": (
                original.get("multiplicidad") is not None
                and rad.get("multiplicidad") is not None
                and original.get("multiplicidad")
                >= rad.get("multiplicidad")),
            "estrictamente_mayor": (
                original.get("multiplicidad") is not None
                and rad.get("multiplicidad") is not None
                and original.get("multiplicidad")
                > rad.get("multiplicidad")),
        }
        if resultado.get("comparacion") != comparacion:
            fallos.append("%s: la comparacion de multiplicidades no coincide"
                          % etiqueta)
    fuerte = resultado.get("strong_nullstellensatz")
    if fuerte is not None:
        v10_verificar_strong_nullstellensatz(
            fuerte, generadores, k, p, max_pasos,
            "%s/strong_nullstellensatz" % etiqueta, fallos)


def verificar_radical(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("radical: faltan casos")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("radical: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        tipo = entrada.get("tipo")
        etiqueta = "radical/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3:
            fallos.append("%s: primo invalido" % etiqueta)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % etiqueta)
            continue
        k = resultado.get("k")
        max_pasos = resultado.get("max_pasos")
        if type(k) is not int or not 1 <= k <= 64:
            fallos.append("%s: k invalido" % etiqueta)
            continue
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        if tipo == "interseccion":
            v10_verificar_interseccion(
                resultado, k, p, max_pasos, etiqueta, fallos)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % etiqueta)
            continue
        if any(len(m) != k for f in generadores for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        if tipo == "descomposicion":
            v10_verificar_descomposicion(
                resultado, generadores, k, p, max_pasos, etiqueta, fallos)
        elif tipo == "radical":
            v10_verificar_caso_radical(
                resultado, generadores, k, p, max_pasos, etiqueta, fallos)
        else:
            fallos.append("%s: tipo desconocido" % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("radical: nombres repetidos")
    if set(vistos) != {"interseccion_ideal_simple_bn254",
                       "is_zero_vulnerable_descomposicion_bn254",
                       "is_zero_blindado_descomposicion_bn254",
                       "raiz_doble_nilpotente_radical_bn254",
                       "bifurcacion_semisimple_radical_bn254",
                       "num2bits3_blindado_radical_bn254"}:
        fallos.append("radical: faltan o sobran casos")


def v10_invariantes(original, podado):
    return {
        "dimension_original": original.get("dimension_krull"),
        "dimension_podado": podado.get("dimension_krull"),
        "dimension_igual": (original.get("dimension_krull")
                            == podado.get("dimension_krull")),
        "multiplicidad_original": original.get("multiplicidad"),
        "multiplicidad_podado": podado.get("multiplicidad"),
        "multiplicidad_igual": (original.get("multiplicidad")
                                == podado.get("multiplicidad")),
        "grado_igual": (original.get("grado_polinomio")
                        == podado.get("grado_polinomio")),
        "hilbert_polynomial_igual": (original.get("hilbert_polynomial")
                                     == podado.get("hilbert_polynomial")),
        "valores_hilbert_iguales": (original.get("valores_hilbert")
                                    == podado.get("valores_hilbert")),
        "conteos_por_grado_iguales": (
            original.get("conteos_por_grado")
            == podado.get("conteos_por_grado")),
    }


def verificar_sizigias(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("sizigias: faltan casos")
        return
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("sizigias: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        etiqueta = "sizigias/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3:
            fallos.append("%s: primo invalido" % etiqueta)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % etiqueta)
            continue
        k = resultado.get("k")
        max_pasos = resultado.get("max_pasos")
        if type(k) is not int or not 1 <= k <= 64:
            fallos.append("%s: k invalido" % etiqueta)
            continue
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % etiqueta)
            continue
        if any(len(m) != k for f in generadores for m in f):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        sizigias = resultado.get("sizigias")
        poda = resultado.get("poda")
        if not isinstance(sizigias, dict):
            fallos.append("%s: bloque de sizigias ausente" % etiqueta)
            continue
        if not isinstance(poda, dict):
            fallos.append("%s: bloque de poda ausente" % etiqueta)
            continue
        try:
            G = p_buchberger(generadores, p, max_pasos)
            base_decl = n_deserializar_sistema(
                sizigias.get("base_reducida"), p)
        except ValueError:
            fallos.append("%s: base reducida mal serializada" % etiqueta)
            continue
        except Exception:
            fallos.append("%s: la base no recomputa" % etiqueta)
            continue
        if not p_misma_base_orden(base_decl, G, p, "lex"):
            fallos.append("%s: la base reducida no coincide" % etiqueta)
        principales = [list(p_termino_principal(g)[0]) for g in G if g]
        if sizigias.get("monomios_principales") != principales:
            fallos.append("%s: monomios principales no coinciden" % etiqueta)
        registros = sizigias.get("sizigias")
        if not isinstance(registros, list):
            fallos.append("%s: lista de sizigias invalida" % etiqueta)
            registros = []
        for registro in registros:
            if not isinstance(registro, dict):
                fallos.append("%s: sizigia invalida" % etiqueta)
                continue
            try:
                coeficientes = [n_deserializar_polinomio(c, p) for c in
                                (registro.get("coeficientes") or [])]
            except ValueError:
                fallos.append("%s: sizigia mal serializada" % etiqueta)
                continue
            if len(coeficientes) != len(generadores):
                fallos.append("%s: numero de coeficientes invalido"
                              % etiqueta)
                continue
            total = {}
            for factor, coef in zip(generadores, coeficientes):
                total = p_sumar(total, p_multiplicar(factor, coef, p), p)
            if total:
                fallos.append("%s: la sizigia no se anula" % etiqueta)
            if registro.get("verificada") is not True:
                fallos.append("%s: sizigia no marcada" % etiqueta)
            par = registro.get("par")
            if (not isinstance(par, list) or len(par) != 2
                    or type(par[0]) is not int or type(par[1]) is not int
                    or not 0 <= par[0] < len(G) or not 0 <= par[1] < len(G)):
                fallos.append("%s: par de sizigia invalido" % etiqueta)
        if sizigias.get("numero_sizigias") != len(registros):
            fallos.append("%s: el numero de sizigias no coincide" % etiqueta)
        if sizigias.get("modulo_sizigias_generado") is not True:
            fallos.append("%s: falta la marca de modulo de sizigias"
                          % etiqueta)
        try:
            podado_decl = n_deserializar_sistema(
                poda.get("sistema_podado"), p)
        except ValueError:
            fallos.append("%s: sistema podado mal serializado" % etiqueta)
            continue
        activos, eliminados = v10_podar(generadores, k, p, max_pasos)
        if poda.get("indices_activos") != activos:
            fallos.append("%s: los indices activos no coinciden" % etiqueta)
        indices = [r.get("indice") for r in (poda.get("eliminados") or [])
                   if isinstance(r, dict)]
        if indices != eliminados:
            fallos.append("%s: los indices eliminados no coinciden"
                          % etiqueta)
        if poda.get("m") != len(generadores):
            fallos.append("%s: m no coincide" % etiqueta)
        if poda.get("m_podado") != len(activos):
            fallos.append("%s: m_podado no coincide" % etiqueta)
        if len(podado_decl) != len(activos):
            fallos.append("%s: el sistema podado tiene otro tamano"
                          % etiqueta)
        podado_esperado = [p_normalizar(generadores[i], p) for i in activos]
        if [p_normalizar(g, p) for g in podado_decl] != podado_esperado:
            fallos.append("%s: el sistema podado no coincide" % etiqueta)
        for registro in poda.get("eliminados") or []:
            if not isinstance(registro, dict):
                fallos.append("%s: eliminado invalido" % etiqueta)
                continue
            indice = registro.get("indice")
            if type(indice) is not int or not 0 <= indice < len(generadores):
                fallos.append("%s: indice eliminado invalido" % etiqueta)
                continue
            try:
                h = n_deserializar_polinomio(registro.get("polinomio"), p)
                cofactores = [n_deserializar_polinomio(c, p) for c in
                              (registro.get("cofactores") or [])]
            except ValueError:
                fallos.append("%s: eliminado mal serializado" % etiqueta)
                continue
            if len(cofactores) != len(generadores):
                fallos.append("%s: numero de cofactores de poda invalido"
                              % etiqueta)
                continue
            rhs = {}
            for factor, coef in zip(generadores, cofactores):
                rhs = p_sumar(rhs, p_multiplicar(factor, coef, p), p)
            if p_normalizar(rhs, p) != p_normalizar(h, p):
                fallos.append("%s: los cofactores de poda no reproducen el "
                              "generador" % etiqueta)
            if p_normalizar(h, p) != p_normalizar(
                    generadores[indice], p):
                fallos.append("%s: el polinomio eliminado no coincide"
                              % etiqueta)
            if registro.get("identidad_verificada") is not True:
                fallos.append("%s: poda no marcada" % etiqueta)
        if not v10_mismo_ideal(generadores, podado_decl, p, max_pasos):
            fallos.append("%s: la poda altera el ideal" % etiqueta)
        if poda.get("ideal_igual") is not True:
            fallos.append("%s: falta la marca de ideal igual" % etiqueta)
        principales_podado = [list(p_termino_principal(g)[0])
                              for g in podado_decl if g]
        if poda.get("monomios_principales_podado") != principales_podado:
            fallos.append("%s: monomios principales podados no coinciden"
                          % etiqueta)
        v10_verificar_hilbert(resultado.get("hilbert_original"), generadores,
                              k, p, max_pasos,
                              "%s/hilbert_original" % etiqueta, fallos)
        v10_verificar_hilbert(resultado.get("hilbert_podado"), podado_decl,
                              k, p, max_pasos,
                              "%s/hilbert_podado" % etiqueta, fallos)
        original = resultado.get("hilbert_original") or {}
        podado = resultado.get("hilbert_podado") or {}
        if isinstance(original, dict) and isinstance(podado, dict):
            if resultado.get("invariantes") != v10_invariantes(
                    original, podado):
                fallos.append("%s: los invariantes no coinciden" % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("sizigias: nombres repetidos")
    if set(vistos) != {"num2bits3_redundante_bn254",
                       "mux1_redundante_bn254"}:
        fallos.append("sizigias: faltan o sobran casos")


def v11_evaluar(f, testigo, p):
    total = 0
    for monomio, coef in f.items():
        valor = coef % p
        for variable, exponente in enumerate(monomio):
            if exponente:
                valor = (valor * pow(testigo[variable] % p, exponente, p)) % p
        total = (total + valor) % p
    return total


def v11_iguales_univariados(a, b, p):
    return p_recortar(list(a), p) == p_recortar(list(b), p)


def v11_verificar_sizigia(registro, componentes, p, etiqueta, fallos):
    if not isinstance(registro, dict):
        fallos.append("%s: sizigia invalida" % etiqueta)
        return
    try:
        coeficientes = [n_deserializar_polinomio(c, p) for c in
                        (registro.get("coeficientes") or [])]
    except ValueError:
        fallos.append("%s: sizigia mal serializada" % etiqueta)
        return
    if len(coeficientes) != len(componentes):
        fallos.append("%s: numero de coeficientes invalido" % etiqueta)
        return
    total = {}
    for coef, componente in zip(coeficientes, componentes):
        total = p_sumar(total, p_multiplicar(coef, componente, p), p)
    if total:
        fallos.append("%s: la sizigia no se anula" % etiqueta)
    if registro.get("producto_nulo") is not True:
        fallos.append("%s: falta la marca de producto nulo" % etiqueta)


def v11_verificar_primaria(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("primaria: faltan casos")
        return
    esperados = {"raiz_doble_nilpotente_bn254",
                 "bifurcacion_semisimple_bn254"}
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("primaria: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        etiqueta = "primaria/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3:
            fallos.append("%s: primo invalido" % etiqueta)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % etiqueta)
            continue
        k = resultado.get("k")
        max_pasos = resultado.get("max_pasos")
        salida = resultado.get("variable_salida")
        if type(k) is not int or not 1 <= k <= 64:
            fallos.append("%s: k invalido" % etiqueta)
            continue
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        if (type(salida) is not int or not 0 <= salida < k
                or salida != entrada.get("salida")):
            fallos.append("%s: variable de salida invalida" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % etiqueta)
            continue
        if (not generadores
                or any(len(m) != k for f in generadores for m in f)):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        try:
            minimo = p_generador_univariado(
                generadores, k, salida, p, max_pasos)
        except Exception:
            fallos.append("%s: el minimo no recomputa" % etiqueta)
            continue
        minimo_decl = resultado.get("minimo_salida")
        if not isinstance(minimo_decl, dict):
            fallos.append("%s: minimo de salida ausente" % etiqueta)
            continue
        coeficientes = minimo_decl.get("coeficientes")
        if (not isinstance(coeficientes, list)
                or not all(type(c) is int for c in coeficientes)):
            fallos.append("%s: coeficientes del minimo invalidos" % etiqueta)
            continue
        if not v11_iguales_univariados(coeficientes, minimo, p):
            fallos.append("%s: el minimo de salida no recomputa" % etiqueta)
        if minimo_decl.get("grado") != len(p_recortar(minimo, p)) - 1:
            fallos.append("%s: el grado del minimo no coincide" % etiqueta)
        factorizacion = minimo_decl.get("factorizacion")
        if not isinstance(factorizacion, list) or not factorizacion:
            fallos.append("%s: factorizacion ausente" % etiqueta)
            continue
        producto = [1]
        for factor in factorizacion:
            if not isinstance(factor, dict):
                fallos.append("%s: factor invalido" % etiqueta)
                producto = None
                break
            raiz = factor.get("raiz")
            multiplicidad = factor.get("multiplicidad")
            polinomio = factor.get("polinomio")
            if (type(raiz) is not int or not 0 <= raiz < p
                    or type(multiplicidad) is not int or multiplicidad < 1):
                fallos.append("%s: factor fuera de rango" % etiqueta)
                producto = None
                break
            if (not isinstance(polinomio, list)
                    or not all(type(c) is int for c in polinomio)):
                fallos.append("%s: factor mal serializado" % etiqueta)
                producto = None
                break
            esperado = [1]
            for _ in range(multiplicidad):
                esperado = p_multiplicar_univariado(
                    esperado, [(p - raiz) % p, 1], p)
            if not v11_iguales_univariados(polinomio, esperado, p):
                fallos.append("%s: el factor no es (x - raiz)^k" % etiqueta)
            producto = p_multiplicar_univariado(producto, polinomio, p)
        if producto is None:
            continue
        q0 = minimo_decl.get("q0")
        if (not isinstance(q0, list)
                or not all(type(c) is int for c in q0)):
            fallos.append("%s: q0 invalido" % etiqueta)
            continue
        if not v11_iguales_univariados(
                p_multiplicar_univariado(producto, q0, p), minimo, p):
            fallos.append("%s: los factores no reproducen el minimo"
                          % etiqueta)
        componentes = resultado.get("componentes")
        if not isinstance(componentes, list) or not componentes:
            fallos.append("%s: componentes ausentes" % etiqueta)
            continue
        if len(componentes) != len(factorizacion):
            fallos.append("%s: numero de componentes invalido" % etiqueta)
            continue
        gen_componentes = []
        multiplicidades = []
        multiplicidades_rad = []
        for indice, componente in enumerate(componentes):
            sub = "%s/componente_%d" % (etiqueta, indice)
            if not isinstance(componente, dict):
                fallos.append("%s: componente invalida" % sub)
                continue
            factor = factorizacion[indice]
            if (componente.get("indice") != indice
                    or componente.get("raiz") != factor.get("raiz")
                    or componente.get("multiplicidad")
                    != factor.get("multiplicidad")):
                fallos.append("%s: la componente no corresponde al factor"
                              % sub)
            try:
                gen_q = n_deserializar_sistema(
                    componente.get("generadores"), p)
            except ValueError:
                fallos.append("%s: generadores invalidos" % sub)
                continue
            potencia = p_desde_univariada(
                factor.get("polinomio"), salida, k, p)
            esperado_q = [p_normalizar(g, p) for g in generadores]
            esperado_q.append(p_normalizar(potencia, p))
            if [p_normalizar(g, p) for g in gen_q] != esperado_q:
                fallos.append("%s: Q_i no es I + <P_i^k>" % sub)
            if any(len(m) != k for f in gen_q for m in f):
                fallos.append("%s: dimensiones incompatibles" % sub)
                continue
            try:
                G_q = p_buchberger(gen_q, p, max_pasos)
            except Exception:
                fallos.append("%s: la base no recomputa" % sub)
                continue
            try:
                base_decl = n_deserializar_sistema(
                    componente.get("base_reducida"), p)
            except ValueError:
                fallos.append("%s: base mal serializada" % sub)
                continue
            if not p_misma_base_orden(base_decl, G_q, p, "lex"):
                fallos.append("%s: la base reducida no coincide" % sub)
            principales = [list(p_termino_principal(g)[0])
                           for g in G_q if g]
            if componente.get("monomios_principales") != principales:
                fallos.append("%s: monomios principales no coinciden" % sub)
            v10_verificar_hilbert(componente.get("hilbert"), gen_q, k, p,
                                  max_pasos, "%s/hilbert" % sub, fallos)
            radical = componente.get("radical")
            if not isinstance(radical, dict):
                fallos.append("%s: radical ausente" % sub)
            else:
                try:
                    base_rad = p_radical_base(gen_q, k, p, max_pasos)
                    base_rad_decl = n_deserializar_sistema(
                        radical.get("base_radical"), p)
                except ValueError:
                    fallos.append("%s: radical mal serializado" % sub)
                except Exception:
                    fallos.append("%s: el radical no recomputa" % sub)
                else:
                    if not p_misma_base_orden(
                            base_rad_decl, base_rad, p, "lex"):
                        fallos.append("%s: la base radical no coincide"
                                      % sub)
                    G_rad = p_buchberger(base_rad, p, max_pasos)
                    principales_rad = [list(p_termino_principal(g)[0])
                                       for g in G_rad if g]
                    if radical.get("monomios_principales") != principales_rad:
                        fallos.append("%s: monomios radicales no coinciden"
                                      % sub)
                    if radical.get("radical_idempotente") is not True:
                        fallos.append("%s: falta la idempotencia radical"
                                      % sub)
                    else:
                        try:
                            base_rad2 = p_radical_base(
                                base_rad_decl, k, p, max_pasos)
                        except Exception:
                            base_rad2 = None
                        if (base_rad2 is not None
                                and not v10_mismo_ideal(
                                    base_rad_decl, base_rad2, p, max_pasos)):
                            fallos.append("%s: el radical no es idempotente"
                                          % sub)
                    v10_verificar_hilbert(
                        componente.get("hilbert_radical"), base_rad_decl,
                        k, p, max_pasos, "%s/hilbert_radical" % sub,
                        fallos)
            hilbert = componente.get("hilbert") or {}
            hilbert_rad = componente.get("hilbert_radical") or {}
            if (isinstance(hilbert, dict)
                    and componente.get("multiplicidad")
                    != hilbert.get("multiplicidad")):
                fallos.append("%s: la multiplicidad no coincide" % sub)
            if (isinstance(hilbert_rad, dict)
                    and componente.get("multiplicidad_radical")
                    != hilbert_rad.get("multiplicidad")):
                fallos.append("%s: la multiplicidad radical no coincide"
                              % sub)
            multiplicidades.append(componente.get("multiplicidad"))
            multiplicidades_rad.append(
                componente.get("multiplicidad_radical"))
            gen_componentes.append(gen_q)
        interseccion = resultado.get("interseccion")
        if not isinstance(interseccion, dict):
            fallos.append("%s: interseccion ausente" % etiqueta)
        elif gen_componentes:
            try:
                base_inter = list(gen_componentes[0])
                for siguiente in gen_componentes[1:]:
                    base_inter = p_interseccion(
                        base_inter, siguiente, k, p, max_pasos)
                base_inter_decl = n_deserializar_sistema(
                    interseccion.get("base"), p)
            except ValueError:
                fallos.append("%s: interseccion mal serializada" % etiqueta)
            except Exception:
                fallos.append("%s: la interseccion no recomputa" % etiqueta)
            else:
                if not p_misma_base_orden(
                        base_inter_decl, base_inter, p, "lex"):
                    fallos.append("%s: la base de interseccion no coincide"
                                  % etiqueta)
                if interseccion.get("base_igual_a_I") is not True:
                    fallos.append("%s: falta la marca base_igual_a_I"
                                  % etiqueta)
                if interseccion.get("doble_inclusion") is not True:
                    fallos.append("%s: falta la doble inclusion" % etiqueta)
                if not v10_mismo_ideal(
                        base_inter, generadores, p, max_pasos):
                    fallos.append("%s: la interseccion no reconstruye I"
                                  % etiqueta)
                G_I = p_buchberger(generadores, p, max_pasos)
                registros = interseccion.get(
                    "cofactores_interseccion_en_I")
                if not isinstance(registros, list):
                    fallos.append("%s: faltan cofactores de interseccion"
                                  % etiqueta)
                else:
                    for registro in registros:
                        if not isinstance(registro, dict):
                            fallos.append("%s: cofactor invalido" % etiqueta)
                            continue
                        try:
                            h = n_deserializar_polinomio(
                                registro.get("polinomio"), p)
                            lista = [n_deserializar_polinomio(c, p) for c
                                     in (registro.get("cofactores") or [])]
                        except ValueError:
                            fallos.append("%s: cofactor mal serializado"
                                          % etiqueta)
                            continue
                        if len(lista) != len(generadores):
                            fallos.append("%s: numero de cofactores invalido"
                                          % etiqueta)
                            continue
                        rhs = {}
                        for factor, coef in zip(generadores, lista):
                            rhs = p_sumar(
                                rhs, p_multiplicar(factor, coef, p), p)
                        if p_normalizar(rhs, p) != p_normalizar(h, p):
                            fallos.append("%s: los cofactores no reproducen h"
                                          % etiqueta)
                        if p_dividir(h, G_I, p)[1]:
                            fallos.append("%s: h no vive en I" % etiqueta)
                        if registro.get("identidad_verificada") is not True:
                            fallos.append("%s: cofactor no marcado"
                                          % etiqueta)
        hilbert_global = resultado.get("hilbert_global")
        v10_verificar_hilbert(hilbert_global, generadores, k, p, max_pasos,
                              "%s/hilbert_global" % etiqueta, fallos)
        global_dict = hilbert_global if isinstance(hilbert_global, dict) else {}
        aditividad = resultado.get("aditividad")
        if not isinstance(aditividad, dict):
            fallos.append("%s: aditividad ausente" % etiqueta)
        else:
            if (aditividad.get("multiplicidades_componentes")
                    != multiplicidades):
                fallos.append("%s: multiplicidades declaradas no coinciden"
                              % etiqueta)
            if (aditividad.get("multiplicidades_radicales")
                    != multiplicidades_rad):
                fallos.append("%s: multiplicidades radicales no coinciden"
                              % etiqueta)
            if aditividad.get("suma_multiplicidades") != sum(multiplicidades):
                fallos.append("%s: la suma declarada no coincide" % etiqueta)
            if (aditividad.get("multiplicidad_global")
                    != global_dict.get("multiplicidad")):
                fallos.append("%s: la multiplicidad global no coincide"
                              % etiqueta)
            if (aditividad.get("suma_multiplicidades_radicales")
                    != sum(multiplicidades_rad)):
                fallos.append("%s: la suma radical no coincide" % etiqueta)
            if aditividad.get("numero_componentes") != len(componentes):
                fallos.append("%s: el numero de componentes no coincide"
                              % etiqueta)
            if aditividad.get("suma_igual_global") is not True:
                fallos.append("%s: falta la aditividad global" % etiqueta)
            if sum(multiplicidades) != global_dict.get("multiplicidad"):
                fallos.append("%s: e(R/I) no es la suma de e(R/Q_i)"
                              % etiqueta)
            if sum(multiplicidades_rad) != len(componentes):
                fallos.append("%s: las componentes radicales no suman 1 cada "
                              "una" % etiqueta)
        if entrada.get("multiplicidad_esperada") != global_dict.get(
                "multiplicidad"):
            fallos.append("%s: la multiplicidad esperada no coincide"
                          % etiqueta)
        if entrada.get("componentes_esperadas") != len(componentes):
            fallos.append("%s: el numero de componentes esperado no coincide"
                          % etiqueta)
        if (entrada.get("suma_componentes_esperada")
                != multiplicidades):
            fallos.append("%s: la suma esperada no coincide" % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("primaria: nombres repetidos")
    if set(vistos) != esperados:
        fallos.append("primaria: faltan o sobran casos")


def v11_verificar_resolucion(entradas, fallos):
    if not isinstance(entradas, list) or not entradas:
        fallos.append("resolucion: faltan casos")
        return
    esperados = {"num2bits3_redundante_bn254",
                 "mux1_redundante_bn254"}
    vistos = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("resolucion: entrada invalida")
            continue
        nombre = entrada.get("nombre")
        etiqueta = "resolucion/%s" % (nombre,)
        vistos.append(nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3:
            fallos.append("%s: primo invalido" % etiqueta)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % etiqueta)
            continue
        k = resultado.get("k")
        max_pasos = resultado.get("max_pasos")
        if type(k) is not int or not 1 <= k <= 64:
            fallos.append("%s: k invalido" % etiqueta)
            continue
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % etiqueta)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % etiqueta)
            continue
        if (not generadores
                or any(len(m) != k for f in generadores for m in f)):
            fallos.append("%s: dimensiones incompatibles" % etiqueta)
            continue
        primero = resultado.get("primero")
        if not isinstance(primero, dict):
            fallos.append("%s: bloque primero ausente" % etiqueta)
            continue
        try:
            G = p_buchberger(generadores, p, max_pasos)
            base_decl = n_deserializar_sistema(
                primero.get("base_reducida"), p)
        except ValueError:
            fallos.append("%s: base reducida mal serializada" % etiqueta)
            continue
        except Exception:
            fallos.append("%s: la base no recomputa" % etiqueta)
            continue
        if not p_misma_base_orden(base_decl, G, p, "lex"):
            fallos.append("%s: la base reducida no coincide" % etiqueta)
        principales = [list(p_termino_principal(g)[0]) for g in G if g]
        if primero.get("monomios_principales") != principales:
            fallos.append("%s: monomios principales no coinciden" % etiqueta)
        sizigias = primero.get("sizigias")
        if not isinstance(sizigias, list):
            fallos.append("%s: lista de primeras sizigias invalida" % etiqueta)
            continue
        if primero.get("numero_sizigias") != len(sizigias):
            fallos.append("%s: numero de sizigias no coincide" % etiqueta)
        if primero.get("modulo_sizigias_generado") is not True:
            fallos.append("%s: falta la marca de modulo generado" % etiqueta)
        for registro in sizigias:
            if not isinstance(registro, dict):
                fallos.append("%s: sizigia invalida" % etiqueta)
                continue
            try:
                coeficientes = [n_deserializar_polinomio(c, p) for c in
                                (registro.get("coeficientes") or [])]
            except ValueError:
                fallos.append("%s: sizigia mal serializada" % etiqueta)
                continue
            if len(coeficientes) != len(generadores):
                fallos.append("%s: numero de coeficientes invalido"
                              % etiqueta)
                continue
            total = {}
            for factor, coef in zip(generadores, coeficientes):
                total = p_sumar(total, p_multiplicar(factor, coef, p), p)
            if total:
                fallos.append("%s: la sizigia no se anula" % etiqueta)
            if registro.get("verificada") is not True:
                fallos.append("%s: sizigia no marcada" % etiqueta)
        bloques = resultado.get("bloques")
        if not isinstance(bloques, list):
            fallos.append("%s: bloques invalidos" % etiqueta)
            continue
        total_bruto = 0
        total_reducido = 0
        for indice_bloque, bloque in enumerate(bloques):
            sub = "%s/bloque_%d" % (etiqueta, indice_bloque)
            if not isinstance(bloque, dict):
                fallos.append("%s: bloque invalido" % sub)
                continue
            indice = bloque.get("indice_primera")
            if (type(indice) is not int or not 0 <= indice < len(sizigias)):
                fallos.append("%s: indice de primera sizigia invalido" % sub)
                continue
            try:
                coef_primera = [n_deserializar_polinomio(c, p) for c in
                                (sizigias[indice].get("coeficientes") or [])]
                componentes = n_deserializar_sistema(
                    bloque.get("componentes"), p)
            except (ValueError, AttributeError):
                fallos.append("%s: componentes mal serializadas" % sub)
                continue
            posiciones = bloque.get("posiciones")
            no_nulas = [i for i, c in enumerate(coef_primera) if c]
            if posiciones != no_nulas:
                fallos.append("%s: las posiciones no coinciden" % sub)
            if len(componentes) != len(posiciones):
                fallos.append("%s: numero de componentes invalido" % sub)
            else:
                for posicion, componente in zip(posiciones, componentes):
                    if p_normalizar(coef_primera[posicion], p) != p_normalizar(
                            componente, p):
                        fallos.append("%s: una componente no coincide" % sub)
            if bloque.get("m_componentes") != len(componentes):
                fallos.append("%s: m_componentes no coincide" % sub)
            bruto = bloque.get("bruto")
            if not isinstance(bruto, list):
                fallos.append("%s: bruto invalido" % sub)
                bruto = []
            for registro in bruto:
                v11_verificar_sizigia(registro, componentes, p, sub, fallos)
            if bloque.get("numero_bruto") != len(bruto):
                fallos.append("%s: numero_bruto no coincide" % sub)
            total_bruto += len(bruto)
            try:
                activos, eliminados = v10_podar(
                    componentes, k, p, max_pasos)
            except Exception:
                activos, eliminados = None, None
                fallos.append("%s: la poda no recomputa" % sub)
            poda = bloque.get("poda")
            if isinstance(poda, dict) and activos is not None:
                if poda.get("indices_activos") != activos:
                    fallos.append("%s: indices activos no coinciden" % sub)
                if poda.get("m") != len(componentes):
                    fallos.append("%s: m no coincide" % sub)
                if poda.get("m_reducido") != len(activos):
                    fallos.append("%s: m_reducido no coincide" % sub)
                if poda.get("ideal_igual") is not True:
                    fallos.append("%s: falta la marca de ideal igual" % sub)
            if activos is not None and bloque.get("m_reducido") != len(activos):
                fallos.append("%s: m_reducido declarado no coincide" % sub)
            activos_pol = ([componentes[i] for i in activos]
                           if activos is not None else componentes)
            reducido = bloque.get("reducido")
            if not isinstance(reducido, list):
                fallos.append("%s: reducido invalido" % sub)
                reducido = []
            for registro in reducido:
                v11_verificar_sizigia(
                    registro, activos_pol, p, sub, fallos)
            if bloque.get("numero_reducido") != len(reducido):
                fallos.append("%s: numero_reducido no coincide" % sub)
            total_reducido += len(reducido)
            if bloque.get("segundo_orden_nulo") is not True:
                fallos.append("%s: falta la anulacion de segundo orden" % sub)
        if resultado.get("numero_bloques") != len(bloques):
            fallos.append("%s: numero de bloques no coincide" % etiqueta)
        if resultado.get("total_bruto") != total_bruto:
            fallos.append("%s: total_bruto no coincide" % etiqueta)
        if resultado.get("total_reducido") != total_reducido:
            fallos.append("%s: total_reducido no coincide" % etiqueta)
        if resultado.get("numero_primero") != len(sizigias):
            fallos.append("%s: numero_primero no coincide" % etiqueta)
        if resultado.get("reduccion_no_aumenta") is not True:
            fallos.append("%s: falta la marca de reduccion" % etiqueta)
        if resultado.get("segundo_orden_nulo") is not True:
            fallos.append("%s: falta la anulacion global" % etiqueta)
        if resultado.get("complejo_truncado") is not True:
            fallos.append("%s: falta la marca de complejo truncado" % etiqueta)
        if resultado.get("tipo") != "resolucion_truncada":
            fallos.append("%s: tipo invalido" % etiqueta)
        if total_reducido > total_bruto:
            fallos.append("%s: |S_red| > |S_bruto|" % etiqueta)
        if entrada.get("primero_esperado") != len(sizigias):
            fallos.append("%s: primeras sizigias esperadas no coinciden"
                          % etiqueta)
        if entrada.get("bruto_esperado") != total_bruto:
            fallos.append("%s: total bruto esperado no coincide" % etiqueta)
        if entrada.get("reducido_esperado") != total_reducido:
            fallos.append("%s: total reducido esperado no coincide"
                          % etiqueta)
    if len(set(vistos)) != len(vistos):
        fallos.append("resolucion: nombres repetidos")
    if set(vistos) != esperados:
        fallos.append("resolucion: faltan o sobran casos")


def v11_combinacion_r1cs(terminos, n_wires, p):
    f = {}
    for wire, coef in terminos:
        monomio = [0] * n_wires
        monomio[wire] = 1
        clave = tuple(monomio)
        f[clave] = (f.get(clave, 0) + coef) % p
    return {m: c for m, c in f.items() if c}


def v11_restriccion_r1cs(restriccion, n_wires, p):
    A = v11_combinacion_r1cs(restriccion.get("A") or [], n_wires, p)
    B = v11_combinacion_r1cs(restriccion.get("B") or [], n_wires, p)
    C = v11_combinacion_r1cs(restriccion.get("C") or [], n_wires, p)
    return p_restar(p_multiplicar(A, B, p), C, p)


def v11_verificar_poda_binaria(resultado, fallos):
    etiqueta = "poda_binaria"
    if not isinstance(resultado, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    p = resultado.get("p")
    n_wires = resultado.get("n_wires")
    if type(p) is not int or p < 3:
        fallos.append("%s: primo invalido" % etiqueta)
        return
    if type(n_wires) is not int or not 1 <= n_wires <= 4096:
        fallos.append("%s: numero de cables invalido" % etiqueta)
        return
    try:
        datos = bytes.fromhex(resultado.get("r1cs_podado_hex"))
    except (TypeError, ValueError):
        fallos.append("%s: r1cs_podado_hex invalido" % etiqueta)
        return
    if hashlib.sha256(datos).hexdigest() != resultado.get(
            "r1cs_podado_sha256"):
        fallos.append("%s: el sha256 podado no recomputa" % etiqueta)
    try:
        binario = rb_parsear(datos)
    except ValueError:
        fallos.append("%s: el .r1cs podado no reparsea" % etiqueta)
        return
    if binario["p"] != p or binario["n_wires"] != n_wires:
        fallos.append("%s: el .r1cs podado no coincide con la cabecera"
                      % etiqueta)
    if binario["n_constraints"] != resultado.get("m_despues"):
        fallos.append("%s: el recuento de restricciones no coincide"
                      % etiqueta)
    parseado = resultado.get("r1cs_podado_parseado")
    if not isinstance(parseado, dict):
        fallos.append("%s: resumen del .r1cs podado ausente" % etiqueta)
    else:
        if (parseado.get("n_wires") != binario["n_wires"]
                or parseado.get("n_constraints") != binario["n_constraints"]):
            fallos.append("%s: el resumen del .r1cs no coincide" % etiqueta)
        if parseado.get("sha256") != hashlib.sha256(datos).hexdigest():
            fallos.append("%s: el sha256 del resumen no coincide" % etiqueta)
        if parseado.get("wire2label") != binario["wire2label"]:
            fallos.append("%s: wire2label no coincide" % etiqueta)
    try:
        sistema_original = n_deserializar_sistema(
            resultado.get("sistema_original"), p)
        sistema_podado = n_deserializar_sistema(
            resultado.get("sistema_podado"), p)
        base_original = n_deserializar_sistema(
            resultado.get("base_original"), p)
        base_podada = n_deserializar_sistema(
            resultado.get("base_podada"), p)
    except ValueError:
        fallos.append("%s: sistema o base mal serializados" % etiqueta)
        return
    if (len(sistema_original) < 2 or len(sistema_podado) < 2
            or any(len(m) != n_wires for f in
                   sistema_original + sistema_podado for m in f)):
        fallos.append("%s: sistemas incompatibles" % etiqueta)
        return
    constante = {tuple([1] + [0] * (n_wires - 1)): 1,
                 (0,) * n_wires: (p - 1) % p}
    constante = {m: c for m, c in constante.items() if c}
    if (p_normalizar(sistema_original[0], p)
            != p_normalizar(constante, p)
            or p_normalizar(sistema_podado[0], p)
            != p_normalizar(constante, p)):
        fallos.append("%s: falta la ecuacion del cable constante" % etiqueta)
    generadores = sistema_original[1:]
    podados = sistema_podado[1:]
    if len(generadores) != resultado.get("m_antes"):
        fallos.append("%s: m_antes no coincide" % etiqueta)
    if len(podados) != resultado.get("m_despues"):
        fallos.append("%s: m_despues no coincide" % etiqueta)
    esperado_podado = [v11_restriccion_r1cs(r, n_wires, p)
                       for r in binario["restricciones"]]
    if [p_normalizar(g, p) for g in podados] != [
            p_normalizar(g, p) for g in esperado_podado]:
        fallos.append("%s: el sistema podado no coincide con el .r1cs"
                      % etiqueta)
    try:
        G_original = p_buchberger(sistema_original, p, 20000)
        G_podado = p_buchberger(sistema_podado, p, 20000)
    except Exception:
        fallos.append("%s: las bases no recomputan" % etiqueta)
        G_original = G_podado = None
    if G_original is not None:
        if not p_misma_base_orden(base_original, G_original, p, "lex"):
            fallos.append("%s: la base original no coincide" % etiqueta)
        if not p_misma_base_orden(base_podada, G_podado, p, "lex"):
            fallos.append("%s: la base podada no coincide" % etiqueta)
        if not v10_mismo_ideal(
                sistema_original, sistema_podado, p, 20000):
            fallos.append("%s: la poda altera el ideal" % etiqueta)
    if resultado.get("ideal_igual") is not True:
        fallos.append("%s: falta la marca de ideal igual" % etiqueta)
    eliminados_decl = resultado.get("eliminados")
    indices = ([r.get("indice") for r in eliminados_decl]
               if isinstance(eliminados_decl, list) else None)
    if indices is None:
        fallos.append("%s: eliminados invalidos" % etiqueta)
    else:
        activos = [i for i in range(len(generadores)) if i not in set(indices)]
        if resultado.get("indices_activos") != activos:
            fallos.append("%s: los indices activos no coinciden" % etiqueta)
        try:
            activos_calc, eliminados_calc = v10_podar(
                generadores, n_wires, p, 20000)
        except Exception:
            activos_calc = eliminados_calc = None
        if activos_calc is not None:
            if resultado.get("indices_activos") != activos_calc:
                fallos.append("%s: los indices activos no recomputan"
                              % etiqueta)
            if indices != eliminados_calc:
                fallos.append("%s: los indices eliminados no recomputan"
                              % etiqueta)
        for registro in eliminados_decl:
            if not isinstance(registro, dict):
                fallos.append("%s: eliminado invalido" % etiqueta)
                continue
            indice = registro.get("indice")
            if (type(indice) is not int or not 0 <= indice < len(generadores)):
                fallos.append("%s: indice eliminado invalido" % etiqueta)
                continue
            try:
                h = n_deserializar_polinomio(registro.get("polinomio"), p)
                cofactores = [n_deserializar_polinomio(c, p) for c in
                              (registro.get("cofactores") or [])]
            except ValueError:
                fallos.append("%s: eliminado mal serializado" % etiqueta)
                continue
            if len(cofactores) != len(generadores):
                fallos.append("%s: numero de cofactores invalido" % etiqueta)
                continue
            rhs = {}
            for factor, coef in zip(generadores, cofactores):
                rhs = p_sumar(rhs, p_multiplicar(factor, coef, p), p)
            if p_normalizar(rhs, p) != p_normalizar(h, p):
                fallos.append("%s: los cofactores no reproducen el generador"
                              % etiqueta)
            if p_normalizar(h, p) != p_normalizar(
                    generadores[indice], p):
                fallos.append("%s: el generador eliminado no coincide"
                              % etiqueta)
            if registro.get("identidad_verificada") is not True:
                fallos.append("%s: eliminado no marcado" % etiqueta)
    v10_verificar_hilbert(resultado.get("hilbert_original"),
                          sistema_original, n_wires, p, 20000,
                          "%s/hilbert_original" % etiqueta, fallos)
    v10_verificar_hilbert(resultado.get("hilbert_podado"), sistema_podado,
                          n_wires, p, 20000,
                          "%s/hilbert_podado" % etiqueta, fallos)
    original = resultado.get("hilbert_original") or {}
    podado = resultado.get("hilbert_podado") or {}
    if (isinstance(original, dict) and isinstance(podado, dict)
            and (original.get("hilbert_polynomial")
                 != podado.get("hilbert_polynomial")
                 or original.get("multiplicidad")
                 != podado.get("multiplicidad")
                 or original.get("dimension_krull")
                 != podado.get("dimension_krull"))):
        fallos.append("%s: los invariantes de Hilbert difieren" % etiqueta)
    if resultado.get("hilbert_igual") is not True:
        fallos.append("%s: falta la marca de Hilbert igual" % etiqueta)
    if resultado.get("multiplicidad") != original.get("multiplicidad"):
        fallos.append("%s: la multiplicidad declarada no coincide" % etiqueta)
    if resultado.get("multiplicidad_igual") is not True:
        fallos.append("%s: falta la marca de multiplicidad igual" % etiqueta)
    testigo = resultado.get("testigo")
    if (not isinstance(testigo, list) or len(testigo) != n_wires
            or not all(type(x) is int and 0 <= x < p for x in testigo)):
        fallos.append("%s: testigo invalido" % etiqueta)
    else:
        if testigo[0] % p != 1:
            fallos.append("%s: el cable constante no vale 1" % etiqueta)
        ok_original = all(v11_evaluar(g, testigo, p) == 0
                          for g in sistema_original)
        ok_podado = all(v11_evaluar(g, testigo, p) == 0
                        for g in sistema_podado)
        if resultado.get("testigo_original_valido") != ok_original:
            fallos.append("%s: la marca del testigo original no coincide"
                          % etiqueta)
        if resultado.get("testigo_podado_valido") != ok_podado:
            fallos.append("%s: la marca del testigo podado no coincide"
                          % etiqueta)
        if not ok_original or not ok_podado:
            fallos.append("%s: el testigo no satisface ambos sistemas"
                          % etiqueta)
    equivalencia = resultado.get("equivalencia_frontera")
    if not isinstance(equivalencia, dict):
        fallos.append("%s: equivalencia de frontera ausente" % etiqueta)
    else:
        internas = equivalencia.get("internas")
        frontera = equivalencia.get("frontera")
        if (not isinstance(internas, list) or not isinstance(frontera, list)
                or not internas or not frontera
                or set(internas) & set(frontera)
                or set(internas) | set(frontera) != set(range(n_wires))):
            fallos.append("%s: bloques de frontera invalidos" % etiqueta)
        else:
            try:
                _, extraidos_1 = e_eliminacion(
                    sistema_original, n_wires, internas, frontera, p, 20000)
                base_1 = [e_reindexar_frontera(g, n_wires, internas, p)
                          for g in extraidos_1]
                base_1_decl = [n_deserializar_polinomio(f, p) for f in
                               (equivalencia.get("base_frontera_1") or [])]
                base_2_decl = [n_deserializar_polinomio(f, p) for f in
                               (equivalencia.get("base_frontera_2") or [])]
            except ValueError:
                fallos.append("%s: frontera mal serializada" % etiqueta)
            except Exception:
                fallos.append("%s: la frontera no recomputa" % etiqueta)
            else:
                if not p_misma_base_orden(base_1_decl, base_1, p, "lex"):
                    fallos.append("%s: la base de frontera 1 no coincide"
                                  % etiqueta)
                if not p_misma_base_orden(
                        base_1_decl, base_2_decl, p, "lex"):
                    fallos.append("%s: las fronteras no son equivalentes"
                                  % etiqueta)
                if equivalencia.get("equivalentes") is not True:
                    fallos.append("%s: falta la marca de equivalencia"
                                  % etiqueta)
    if resultado.get("frontera_equivalente") is not True:
        fallos.append("%s: falta la equivalencia declarada" % etiqueta)
    if resultado.get("verificado") is not True:
        fallos.append("%s: falta la marca final de verificacion" % etiqueta)


def verificar(recibo):
    fallos = []
    if not isinstance(recibo, dict):
        return ["el recibo no es un objeto JSON"]
    fallos.extend(problemas_tipos(recibo))
    esquema = recibo.get("esquema")
    version = recibo.get("version")
    admitidos = (("auditoria-circuitos-fp/recibo-v1", "0.1.0"),
                 ("auditoria-circuitos-fp/recibo-v2", "0.2.0"),
                 ("auditoria-circuitos-fp/recibo-v3", "0.3.0"),
                 ("auditoria-circuitos-fp/recibo-v4", "0.4.0"),
                 ("auditoria-circuitos-fp/recibo-v5", "0.5.0"),
                 ("auditoria-circuitos-fp/recibo-v6", "0.6.0"),
                 ("auditoria-circuitos-fp/recibo-v7", "0.7.0"),
                 ("auditoria-circuitos-fp/recibo-v8", "0.8.0"),
                 ("auditoria-circuitos-fp/recibo-v9", "0.9.0"),
                 ("auditoria-circuitos-fp/recibo-v10", "1.0.0"),
                 ("auditoria-circuitos-fp/recibo-v11", "1.1.0"),
                 ("auditoria-circuitos-fp/recibo-v12", "1.2.0"),
                 ("auditoria-circuitos-fp/recibo-v13", "1.3.0"),
                 ("auditoria-circuitos-fp/recibo-v14", "1.4.0"),
                 ("auditoria-circuitos-fp/recibo-v15", "1.5.0"),
                 ("auditoria-circuitos-fp/recibo-v16", "1.6.0"),
                 ("auditoria-circuitos-fp/recibo-v17", "1.7.0"),
                 ("auditoria-circuitos-fp/recibo-v18", "1.8.0"),
                 ("auditoria-circuitos-fp/recibo-v19", "1.9.0"),
                 ("auditoria-circuitos-fp/recibo-v20", "2.0.0"),
                 ("auditoria-circuitos-fp/recibo-v21", "2.1.0"),
                 ("auditoria-circuitos-fp/recibo-v22", "2.2.0"),
                 ("auditoria-circuitos-fp/recibo-v23", "2.3.0"),
                 ("auditoria-circuitos-fp/recibo-v24", "2.4.0"),
                  ("auditoria-circuitos-fp/recibo-v25", "2.5.0"),
                  ("auditoria-circuitos-fp/recibo-v26", "2.6.0"),
                  ("auditoria-circuitos-fp/recibo-v27", "2.7.0"),
                  ("auditoria-circuitos-fp/recibo-v28", "2.8.0"),
                  ("auditoria-circuitos-fp/recibo-v29", "2.9.0"),
                  ("auditoria-circuitos-fp/recibo-v210", "2.10.0"),
                  ("auditoria-circuitos-fp/recibo-v211", "2.11.0"),
                  ("auditoria-circuitos-fp/recibo-v212", "2.12.0"),
                  ("auditoria-circuitos-fp/recibo-v213", "2.13.0"),
                  ("auditoria-circuitos-fp/recibo-v214", "2.14.0"),
                  ("auditoria-circuitos-fp/recibo-v215", "2.15.0"))
    if (esquema, version) not in admitidos:
        fallos.append("esquema o version desconocidos")
    declarado = recibo.get("sha256")
    if not es_hex64(declarado):
        fallos.append("sha256 ausente o no es 64 hex")
    elif declarado != sha256_canonico(recibo):
        fallos.append("sha256 no recomputa (mutacion de bytes)")
    casos = recibo.get("casos")
    if not isinstance(casos, list) or not casos:
        fallos.append("faltan casos")
    else:
        nombres = []
        for caso in casos:
            verificar_caso(caso, fallos)
            if isinstance(caso, dict):
                nombres.append(caso.get("nombre"))
        if len(set(nombres)) != len(nombres):
            fallos.append("nombres de caso repetidos")
    verificar_hensel(recibo.get("hensel"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v2",
                   "auditoria-circuitos-fp/recibo-v3",
                   "auditoria-circuitos-fp/recibo-v4",
                   "auditoria-circuitos-fp/recibo-v5",
                   "auditoria-circuitos-fp/recibo-v6",
                   "auditoria-circuitos-fp/recibo-v7",
                   "auditoria-circuitos-fp/recibo-v8",
                   "auditoria-circuitos-fp/recibo-v9",
                   "auditoria-circuitos-fp/recibo-v10",
                   "auditoria-circuitos-fp/recibo-v11",
                   "auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        verificar_algebra(recibo.get("algebra"), fallos)
        verificar_hensel_multivariado(recibo.get("hensel_multivariado"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v3",
                   "auditoria-circuitos-fp/recibo-v4",
                   "auditoria-circuitos-fp/recibo-v5",
                   "auditoria-circuitos-fp/recibo-v6",
                   "auditoria-circuitos-fp/recibo-v7",
                   "auditoria-circuitos-fp/recibo-v8",
                   "auditoria-circuitos-fp/recibo-v9",
                   "auditoria-circuitos-fp/recibo-v10",
                   "auditoria-circuitos-fp/recibo-v11",
                   "auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        verificar_nullstellensatz(recibo.get("nullstellensatz"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v4",
                   "auditoria-circuitos-fp/recibo-v5",
                   "auditoria-circuitos-fp/recibo-v6",
                   "auditoria-circuitos-fp/recibo-v7",
                   "auditoria-circuitos-fp/recibo-v8",
                   "auditoria-circuitos-fp/recibo-v9",
                   "auditoria-circuitos-fp/recibo-v10",
                   "auditoria-circuitos-fp/recibo-v11",
                   "auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        verificar_implicacion(recibo.get("implicacion"), fallos)
        verificar_obstruccion(recibo.get("obstruccion_p_adica"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v5",
                   "auditoria-circuitos-fp/recibo-v6",
                   "auditoria-circuitos-fp/recibo-v7",
                   "auditoria-circuitos-fp/recibo-v8",
                   "auditoria-circuitos-fp/recibo-v9",
                   "auditoria-circuitos-fp/recibo-v10",
                   "auditoria-circuitos-fp/recibo-v11",
                   "auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        verificar_circuitos_binarios(
            recibo.get("circuitos_binarios"), fallos,
            es_v6=(esquema in ("auditoria-circuitos-fp/recibo-v6",
                               "auditoria-circuitos-fp/recibo-v7",
                               "auditoria-circuitos-fp/recibo-v8",
                               "auditoria-circuitos-fp/recibo-v9",
                               "auditoria-circuitos-fp/recibo-v10",
                               "auditoria-circuitos-fp/recibo-v11",
                               "auditoria-circuitos-fp/recibo-v12",
                               "auditoria-circuitos-fp/recibo-v13",
                               "auditoria-circuitos-fp/recibo-v14",
                               "auditoria-circuitos-fp/recibo-v15",
                               "auditoria-circuitos-fp/recibo-v16",
                               "auditoria-circuitos-fp/recibo-v17",
                               "auditoria-circuitos-fp/recibo-v18",
                               "auditoria-circuitos-fp/recibo-v19",
                               "auditoria-circuitos-fp/recibo-v20",
                               "auditoria-circuitos-fp/recibo-v21",
                               "auditoria-circuitos-fp/recibo-v22",
                               "auditoria-circuitos-fp/recibo-v23",
                               "auditoria-circuitos-fp/recibo-v24",
                               "auditoria-circuitos-fp/recibo-v25",
                               "auditoria-circuitos-fp/recibo-v26",
                               "auditoria-circuitos-fp/recibo-v27",
                               "auditoria-circuitos-fp/recibo-v28",
                               "auditoria-circuitos-fp/recibo-v29",
                               "auditoria-circuitos-fp/recibo-v210",
                               "auditoria-circuitos-fp/recibo-v211",
                              "auditoria-circuitos-fp/recibo-v212",
                              "auditoria-circuitos-fp/recibo-v213",
                              "auditoria-circuitos-fp/recibo-v214",
                              "auditoria-circuitos-fp/recibo-v215")))

    if esquema in ("auditoria-circuitos-fp/recibo-v7",
                   "auditoria-circuitos-fp/recibo-v8",
                   "auditoria-circuitos-fp/recibo-v9",
                   "auditoria-circuitos-fp/recibo-v10",
                   "auditoria-circuitos-fp/recibo-v11",
                   "auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        verificar_stickelberger(recibo.get("stickelberger"), fallos)
        verificar_eliminacion(recibo.get("eliminacion"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v8",
                   "auditoria-circuitos-fp/recibo-v9",
                   "auditoria-circuitos-fp/recibo-v10",
                   "auditoria-circuitos-fp/recibo-v11",
                   "auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        verificar_jacobson(recibo.get("jacobson"), fallos)
        verificar_equivalencia(recibo.get("equivalencia"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v9",
                   "auditoria-circuitos-fp/recibo-v10",
                   "auditoria-circuitos-fp/recibo-v11",
                   "auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        verificar_saturacion(recibo.get("saturacion"), fallos)
        verificar_hilbert(recibo.get("hilbert"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v10",
                   "auditoria-circuitos-fp/recibo-v11",
                   "auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        verificar_radical(recibo.get("radical"), fallos)
        verificar_sizigias(recibo.get("sizigias"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v11",
                   "auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v11_verificar_primaria(recibo.get("primaria"), fallos)
        v11_verificar_resolucion(recibo.get("resolucion"), fallos)
        v11_verificar_poda_binaria(recibo.get("poda_binaria"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v12",
                   "auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v12_verificar_koszul(recibo.get("koszul"), fallos)
        v12_verificar_fibra_noether(recibo.get("fibra_noether"), fallos)
        v12_verificar_auditoria_binaria(recibo.get("auditoria_binaria"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v13",
                   "auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v13_verificar_discriminante(recibo.get("discriminante"), fallos)
        v13_verificar_blindaje_r1cs(recibo.get("blindaje_r1cs"), fallos)
        v13_verificar_composicion_r1cs(recibo.get("composicion_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v14",
                   "auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v14_verificar_jacobiana(recibo.get("jacobiana"), fallos)
        v14_verificar_cadena_r1cs(recibo.get("cadena_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v15",
                   "auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v15_verificar_cono_tangente(recibo.get("cono_tangente"), fallos)
        v15_verificar_dag_r1cs(recibo.get("dag_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v16",
                   "auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v16_verificar_energia_red(recibo.get("energia_red"), fallos)
        v16_verificar_energia_r1cs(recibo.get("energia_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v17",
                   "auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v17_verificar_thomson_malla(recibo.get("thomson_malla"), fallos)
        v17_verificar_flujo_malla(recibo.get("flujo_malla"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v18",
                   "auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v18_verificar_kron_kennelly(recibo.get("kron_kennelly"), fallos)
        v18_verificar_estrella_triangulo(
            recibo.get("estrella_triangulo"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v19",
                   "auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v19_verificar_simanzik_whitney(
            recibo.get("simanzik_whitney"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v20",
                   "auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v20_verificar_tutte_y_flujos(
            recibo.get("tutte_y_flujos_fp"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v21",
                   "auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v21_verificar_tutte_coloracion(
            recibo.get("tutte_coloracion"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v22",
                   "auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v22_verificar_tutte_fiabilidad(
            recibo.get("tutte_fiabilidad"), fallos)
        v22_verificar_tutte_conectividad(
            recibo.get("tutte_conectividad"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v23",
                   "auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v23_verificar_tutte_flujos_sin_ceros(
            recibo.get("tutte_flujos_sin_ceros"), fallos)
        v23_verificar_tutte_flujo_sin_ceros_r1cs(
            recibo.get("tutte_flujo_sin_ceros_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v24",
                   "auditoria-circuitos-fp/recibo-v25",
                   "auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v24_verificar_tutte_potts_fk(
            recibo.get("tutte_potts_fk"), fallos)
        v24_verificar_tutte_dag_aciclico_r1cs(
            recibo.get("tutte_dag_aciclico_r1cs"), fallos)
    if esquema == "auditoria-circuitos-fp/recibo-v25":
        v25_verificar_tutte_beta_bipolar(
            recibo.get("tutte_beta_bipolar"), fallos)
        v25_verificar_tutte_bipolar_r1cs(
            recibo.get("tutte_bipolar_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v26",
                   "auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v25_verificar_tutte_beta_bipolar(
            recibo.get("tutte_beta_bipolar"), fallos)
        v25_verificar_tutte_bipolar_r1cs(
            recibo.get("tutte_bipolar_r1cs"), fallos)
        v26_verificar_tutte_greene_zaslavsky(
            recibo.get("tutte_greene_zaslavsky"), fallos)
        v26_verificar_tutte_calibre_maleabilidad_r1cs(
            recibo.get("tutte_calibre_maleabilidad_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v27",
                   "auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v27_verificar_tutte_flujo_nowhere_zero(
            recibo.get("tutte_flujo_nowhere_zero"), fallos)
        v27_verificar_tutte_flujo_v4_r1cs(
            recibo.get("tutte_flujo_v4_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v28",
                   "auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v28_verificar_tutte_ciclos_cortes_f2(
            recibo.get("tutte_ciclos_cortes_f2"), fallos)
        v28_verificar_tutte_ciclos_f2_r1cs(
            recibo.get("tutte_ciclos_f2_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v29",
                   "auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v29_verificar_tutte_biciclos_f2(
            recibo.get("tutte_biciclos_f2"), fallos)
        v29_verificar_tutte_biciclos_f2_r1cs(
            recibo.get("tutte_biciclos_f2_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v210",
                   "auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v210_verificar_tutte_orientaciones_aciclicas(
            recibo.get("tutte_orientaciones_aciclicas"), fallos)
        v210_verificar_tutte_aciclico_k4_r1cs(
            recibo.get("tutte_aciclico_k4_r1cs"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v211",
                   "auditoria-circuitos-fp/recibo-v212",
                   "auditoria-circuitos-fp/recibo-v213",
                   "auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v211_verificar_tutte_jacobiano_grafica(
            recibo.get("tutte_jacobiano_grafica"), fallos)
        v211_verificar_laplaciano_k4_r1cs(
            recibo.get("laplaciano_k4_r1cs"), fallos)
        v211_verificar_tutte_platonicos(
            recibo.get("tutte_platonicos"), fallos)
        v212_verificar_torsion_calibre(
            recibo.get("torsion_calibre"), fallos)
        v212_verificar_torsion_dual(
            recibo.get("torsion_dual"), fallos)
        v212_verificar_exponente_simetria(
            recibo.get("exponente_simetria"), fallos)
        v212_verificar_torsion_obstruccion(
            recibo.get("torsion_obstruccion"), fallos)
        v213_verificar_dualidad_planar(
            recibo.get("dualidad_planar"), fallos)
        v213_verificar_torsion_desconexa(
            recibo.get("torsion_desconexa"), fallos)
    if esquema in ("auditoria-circuitos-fp/recibo-v214",
                   "auditoria-circuitos-fp/recibo-v215"):
        v214_verificar_r1cs_smith(recibo.get("r1cs_smith"), fallos)
        v214_verificar_sandpile_dhar(recibo.get("sandpile_dhar"), fallos)
        v214_verificar_auditoria_externa(
            recibo.get("auditoria_externa"), fallos)
        v214_verificar_estado_progresivo(
            recibo.get("estado_progresivo"), fallos)
    if esquema == "auditoria-circuitos-fp/recibo-v215":
        v215_verificar_hipercubo_sandpile(
            recibo.get("hipercubo_sandpile"), fallos)
    return fallos


# ---------------------------------------------------------------------------
# v12: H_ZK_23 (homologia de Koszul y fibra de Noether) y H_ZK_24.
# ---------------------------------------------------------------------------

def v12_vector_normalizado(vector, p):
    return tuple(p_normalizar(f, p) for f in vector)


def v12_vector_cero(vector):
    return all(not f for f in vector)


def v12_vector_termino(vector):
    mejor = None
    for indice, f in enumerate(vector):
        if not f:
            continue
        monomio, coeficiente = p_termino_principal(f)
        clave = (monomio, indice)
        if mejor is None or clave > mejor[0]:
            mejor = (clave, indice, monomio, coeficiente)
    if mejor is None:
        return None
    return mejor[1], mejor[2], mejor[3]


def v12_vector_escalar(vector, monomio, coeficiente, p):
    salida = []
    for f in vector:
        g = {}
        for exponentes, coef in f.items():
            nuevo = tuple(a + b for a, b in zip(exponentes, monomio))
            g[nuevo] = (g.get(nuevo, 0) + coef * coeficiente) % p
        salida.append({m: c for m, c in g.items() if c})
    return tuple(salida)


def v12_vector_restar(a, b, p):
    return tuple(p_restar(x, y, p) for x, y in zip(a, b))


def v12_vector_dividir(vector, base, p, max_pasos=200000):
    vector = v12_vector_normalizado(vector, p)
    resto = tuple({} for _ in vector)
    pasos = 0
    while True:
        principal = v12_vector_termino(vector)
        if principal is None:
            break
        indice, monomio, coeficiente = principal
        reducido = False
        for generador in base:
            cabecera = v12_vector_termino(generador)
            if cabecera is None:
                continue
            j, monomio_g, coeficiente_g = cabecera
            if j != indice or not p_divisible(monomio, monomio_g):
                continue
            factor = p_cociente_monomios(monomio, monomio_g)
            multiplicador = (coeficiente * inv_mod(coeficiente_g, p)) % p
            vector = v12_vector_restar(
                vector,
                v12_vector_escalar(generador, factor, multiplicador, p), p)
            reducido = True
            pasos += 1
            break
        if not reducido:
            f = dict(vector[indice])
            del f[monomio]
            vector = tuple(f if k == indice else vector[k]
                           for k in range(len(vector)))
            r = dict(resto[indice])
            r[monomio] = (r.get(monomio, 0) + coeficiente) % p
            if not r[monomio]:
                del r[monomio]
            resto = tuple(r if k == indice else resto[k]
                          for k in range(len(resto)))
            pasos += 1
        if pasos > max_pasos:
            raise ValueError("division de modulos agotada")
    return resto


def v12_vector_s_polinomio(a, b, p):
    cabecera_a = v12_vector_termino(a)
    cabecera_b = v12_vector_termino(b)
    if cabecera_a is None or cabecera_b is None:
        return None
    i, monomio_a, coeficiente_a = cabecera_a
    j, monomio_b, coeficiente_b = cabecera_b
    if i != j:
        return None
    lcm = tuple(max(x, y) for x, y in zip(monomio_a, monomio_b))
    factor_a = p_cociente_monomios(lcm, monomio_a)
    factor_b = p_cociente_monomios(lcm, monomio_b)
    primero = v12_vector_escalar(
        a, factor_a, inv_mod(coeficiente_a, p), p)
    segundo = v12_vector_escalar(
        b, factor_b, inv_mod(coeficiente_b, p), p)
    return v12_vector_restar(primero, segundo, p)


def v12_vector_buchberger(generadores, p, max_pasos=20000):
    base = [g for g in generadores if not v12_vector_cero(g)]
    pares = [(i, j) for j in range(len(base)) for i in range(j)]
    pasos = 0
    while pares:
        i, j = pares.pop(0)
        s = v12_vector_s_polinomio(base[i], base[j], p)
        if s is None:
            continue
        resto = v12_vector_dividir(s, base, p)
        if not v12_vector_cero(resto):
            base.append(resto)
            nuevo = len(base) - 1
            pares.extend((k, nuevo) for k in range(nuevo))
        pasos += 1
        if pasos > max_pasos:
            raise ValueError("base de Groebner de modulos agotada")
    return base


def v12_koszul_vectores(generadores, p):
    c = len(generadores)
    salida = []
    for i in range(c):
        for j in range(i + 1, c):
            vector = [{} for _ in range(c)]
            vector[i] = dict(generadores[j])
            vector[j] = p_escala(generadores[i], (p - 1) % p, p)
            salida.append(v12_vector_normalizado(vector, p))
    return salida


def v12_combinacion(coeficientes, generadores, p):
    total = {}
    for coef, factor in zip(coeficientes, generadores):
        for exponentes, valor in factor.items():
            for exponentes_s, valor_s in coef.items():
                nuevo = tuple(a + b for a, b in
                              zip(exponentes, exponentes_s))
                total[nuevo] = (total.get(nuevo, 0) + valor * valor_s) % p
    return {m: c for m, c in total.items() if c}


def v12_rango_vectores(vectores, p):
    columnas = {}
    filas = []
    for vector in vectores:
        fila = []
        for indice, f in enumerate(vector):
            for monomio, coef in sorted(f.items()):
                clave = (indice, monomio)
                if clave not in columnas:
                    columnas[clave] = len(columnas)
                fila.append((columnas[clave], coef % p))
        filas.append(fila)
    if not filas or not columnas:
        return 0
    matriz = [[0] * len(columnas) for _ in filas]
    for i, fila in enumerate(filas):
        for columna, coef in fila:
            matriz[i][columna] = coef
    return rango(matriz, p)


def v12_raices_cuadradas(g, p):
    g = p_recortar(g, p)
    grado = len(g) - 1
    if grado <= 0:
        return []
    if grado == 1:
        return [(-g[0] * inv_mod(g[1], p)) % p]
    if grado == 2:
        a, b, c = g[2], g[1], g[0]
        discriminante = (b * b - 4 * a * c) % p
        raiz = e_raiz_cuadrada(discriminante, p)
        if raiz is None:
            return []
        inverso = inv_mod(2 * a, p)
        return sorted({((-b + raiz) * inverso) % p,
                       ((-b - raiz) * inverso) % p})
    for a in range(0, 512):
        t = p_potencia_modular_univariada(
            [(-a) % p, 1], (p - 1) // 2, g, p)
        t = p_recortar(t, p)
        if not t:
            t = [0]
        t[0] = (t[0] - 1) % p
        t = p_recortar(t, p)
        d = p_gcd_univariado(g, t, p)
        grado_d = len(d) - 1
        if 0 < grado_d < grado:
            cociente, _ = p_dividir_univariado(g, d, p)
            return sorted(set(v12_raices_cuadradas(d, p)
                              + v12_raices_cuadradas(cociente, p)))
    raise ValueError("no se pudieron separar las raices")


def v12_raices_fp(g, p):
    g = p_recortar(g, p)
    if len(g) <= 1:
        return []
    return v12_raices_cuadradas(p_recortar(p_gcd_con_xp_x(g, p), p), p)


def v12_verificar_koszul(entradas, fallos):
    etiqueta = "koszul"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    hay_ic = False
    hay_no_ic = False
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % sub)
            continue
        if resultado.get("p") != p:
            fallos.append("%s: el primo no coincide" % sub)
        k = resultado.get("k")
        max_pasos = resultado.get("max_pasos")
        if type(k) is not int or k < 1:
            fallos.append("%s: k invalido" % sub)
            continue
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % sub)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % sub)
            continue
        if not generadores or any(not f for f in generadores):
            fallos.append("%s: generadores vacios" % sub)
            continue
        generadores = [p_normalizar(f, p) for f in generadores]
        c = len(generadores)
        if resultado.get("num_generadores") != c:
            fallos.append("%s: numero de generadores no coincide" % sub)
        try:
            kappa = v12_koszul_vectores(generadores, p)
            declarados = [
                [n_deserializar_polinomio(f, p) for f in vector]
                for vector in (resultado.get("generadores_koszul") or [])]
        except (TypeError, ValueError):
            fallos.append("%s: sizigias de Koszul invalidas" % sub)
            continue
        if resultado.get("num_koszul") != len(kappa):
            fallos.append("%s: numero de sizigias de Koszul erroneo" % sub)
        if len(declarados) != len(kappa):
            fallos.append("%s: faltan sizigias de Koszul" % sub)
        else:
            for vector_decl, vector_re in zip(declarados, kappa):
                if (v12_vector_normalizado(tuple(vector_decl), p)
                        != vector_re):
                    fallos.append(
                        "%s: una sizigia de Koszul no recomputa" % sub)
                    break
        for vector in kappa:
            if v12_combinacion(vector, generadores, p):
                fallos.append("%s: una sizigia de Koszul no se anula" % sub)
                break
        try:
            base = v12_vector_buchberger(kappa, p, max_pasos)
        except ValueError:
            fallos.append("%s: la base del submodulo no termina" % sub)
            continue
        if resultado.get("identidades_verificadas") is not True:
            fallos.append("%s: falta la marca de identidades" % sub)
        try:
            base_decl = [
                [n_deserializar_polinomio(f, p) for f in vector]
                for vector in (resultado.get("base_modulo_koszul") or [])]
        except (TypeError, ValueError):
            fallos.append("%s: base del submodulo invalida" % sub)
            continue
        if len(base_decl) != len(base):
            fallos.append("%s: la base del submodulo no coincide" % sub)
        else:
            for vector_decl, vector_re in zip(base_decl, base):
                if (v12_vector_normalizado(tuple(vector_decl), p)
                        != v12_vector_normalizado(vector_re, p)):
                    fallos.append(
                        "%s: un elemento de la base no coincide" % sub)
                    break
        sizigias = resultado.get("sizigias")
        if not isinstance(sizigias, list) or not sizigias:
            fallos.append("%s: faltan sizigias" % sub)
            continue
        formas_no_nulas = []
        indices_no_koszul = []
        for indice, registro in enumerate(sizigias):
            try:
                coeficientes = tuple(
                    n_deserializar_polinomio(f, p)
                    for f in registro.get("coeficientes"))
                forma_decl = tuple(
                    n_deserializar_polinomio(f, p)
                    for f in registro.get("normal_forma"))
            except (AttributeError, TypeError, ValueError):
                fallos.append("%s: sizigia mal serializada" % sub)
                break
            if len(coeficientes) != c:
                fallos.append("%s: coeficientes con longitud erronea" % sub)
                break
            if v12_combinacion(coeficientes, generadores, p):
                fallos.append("%s: una sizigia no se anula" % sub)
                break
            forma = v12_vector_dividir(coeficientes, base, p)
            if (v12_vector_normalizado(forma_decl, p)
                    != v12_vector_normalizado(forma, p)):
                fallos.append("%s: la forma normal no recomputa" % sub)
                break
            no_nula = not v12_vector_cero(forma)
            if registro.get("normal_forma_no_nula") != no_nula:
                fallos.append("%s: la marca de forma normal no coincide" % sub)
                break
            if registro.get("identidad_sizigia") is not True:
                fallos.append("%s: falta la marca de sizigia" % sub)
                break
            if no_nula:
                formas_no_nulas.append(forma)
                indices_no_koszul.append(indice)
        dim_h1 = v12_rango_vectores(formas_no_nulas, p)
        if resultado.get("dim_h1_koszul") != dim_h1:
            fallos.append("%s: dim H_1 no coincide" % sub)
        if resultado.get("indices_no_koszul") != indices_no_koszul:
            fallos.append("%s: indices no Koszul no coinciden" % sub)
        if resultado.get("num_no_koszul") != len(indices_no_koszul):
            fallos.append("%s: numero no Koszul no coincide" % sub)
        try:
            G = p_buchberger(generadores, p, max_pasos)
        except ValueError:
            fallos.append("%s: la base lex no termina" % sub)
            continue
        dimension = p_dimension_krull(G, k, p)
        if resultado.get("dimension_krull") != dimension:
            fallos.append("%s: la dimension de Krull no coincide" % sub)
        unitario = any(g == {(0,) * k: 1} for g in G)
        codimension = (k - dimension) if dimension >= 0 else None
        interseccion = bool(not unitario and dim_h1 == 0
                            and codimension is not None and c == codimension)
        if resultado.get("codimension") != codimension:
            fallos.append("%s: la codimension no coincide" % sub)
        if resultado.get("es_interseccion_completa") != interseccion:
            fallos.append("%s: el criterio de interseccion completa no "
                          "coincide" % sub)
        hay_ic = hay_ic or interseccion
        hay_no_ic = hay_no_ic or (not interseccion)
        testigo = resultado.get("testigo_no_koszul")
        if testigo is not None:
            if not isinstance(testigo, dict):
                fallos.append("%s: testigo no Koszul invalido" % sub)
            else:
                indice = testigo.get("indice")
                if indice not in indices_no_koszul:
                    fallos.append("%s: el testigo no es no Koszul" % sub)
                try:
                    coefs_t = tuple(
                        n_deserializar_polinomio(f, p)
                        for f in testigo.get("coeficientes"))
                    forma_t = tuple(
                        n_deserializar_polinomio(f, p)
                        for f in testigo.get("normal_forma"))
                except (TypeError, ValueError):
                    fallos.append("%s: testigo mal serializado" % sub)
                else:
                    if v12_combinacion(coefs_t, generadores, p):
                        fallos.append("%s: el testigo no es sizigia" % sub)
                    if v12_vector_cero(
                            v12_vector_dividir(coefs_t, base, p)):
                        fallos.append(
                            "%s: el testigo pertenece a K_2" % sub)
                    if (v12_vector_normalizado(forma_t, p)
                            != v12_vector_dividir(coefs_t, base, p)):
                        fallos.append(
                            "%s: la forma del testigo no recomputa" % sub)
                    if testigo.get("no_pertenece_a_k2") is not True:
                        fallos.append("%s: falta la marca no K_2" % sub)
        elif indices_no_koszul:
            fallos.append("%s: falta el testigo no Koszul" % sub)
        if resultado.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if not (hay_ic and hay_no_ic):
        fallos.append("koszul: faltan los dos lados del criterio")


def v12_verificar_fibra_noether(entradas, fallos):
    etiqueta = "fibra_noether"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    hay_plano = False
    hay_no_plano = False
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        p = entrada.get("p")
        resultado = entrada.get("resultado")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % sub)
            continue
        if resultado.get("p") != p:
            fallos.append("%s: el primo no coincide" % sub)
        k = resultado.get("k")
        max_pasos = resultado.get("max_pasos")
        if type(k) is not int or k < 1:
            fallos.append("%s: k invalido" % sub)
            continue
        if type(max_pasos) is not int or max_pasos < 1:
            fallos.append("%s: max_pasos invalido" % sub)
            continue
        try:
            generadores = n_deserializar_sistema(
                resultado.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % sub)
            continue
        if not generadores or any(not f for f in generadores):
            fallos.append("%s: generadores vacios" % sub)
            continue
        generadores = [p_normalizar(f, p) for f in generadores]
        libres = resultado.get("conjunto_libre")
        valores = resultado.get("valores")
        if (not isinstance(libres, list) or not libres
                or not all(type(x) is int and 0 <= x < k for x in libres)
                or len(set(libres)) != len(libres)):
            fallos.append("%s: conjunto libre invalido" % sub)
            continue
        if len(libres) != len(valores or []):
            fallos.append("%s: valores de especializacion invalidos" % sub)
            continue
        if not all(type(v) is int and 0 <= v < p for v in valores):
            fallos.append("%s: valor fuera de F_p" % sub)
            continue
        try:
            G = p_buchberger(generadores, p, max_pasos)
        except ValueError:
            fallos.append("%s: la base lex no termina" % sub)
            continue
        dimension = p_dimension_krull(G, k, p)
        if resultado.get("dimension_krull") != dimension:
            fallos.append("%s: la dimension de Krull no coincide" % sub)
        if len(libres) != dimension:
            fallos.append("%s: el conjunto libre no tiene tamano d" % sub)
        restantes = [i for i in range(k) if i not in set(libres)]
        orden = restantes + list(libres)
        try:
            permutados = [p_permutar(f, orden) for f in generadores if f]
            Gp = p_buchberger(permutados, p, max_pasos)
        except ValueError:
            fallos.append("%s: la base permutada no termina" % sub)
            continue
        n_restantes = len(restantes)
        eliminacion = []
        monicas = set()
        for g in Gp:
            if not g:
                continue
            if all(all(m[pos] == 0 for pos in range(n_restantes))
                   for m in g):
                eliminacion.append(g)
                continue
            monomio, _ = p_termino_principal(g)
            for pos in range(n_restantes):
                if monomio[pos] > 0 and all(
                        monomio[otro] == 0 for otro in range(k)
                        if otro != pos):
                    monicas.add(restantes[pos])
        independiente = not eliminacion
        finitud = len(monicas) == n_restantes
        if resultado.get("algebraicamente_independiente") != independiente:
            fallos.append("%s: la independencia algebraica no coincide"
                          % sub)
        if resultado.get("finitud_monica") != finitud:
            fallos.append("%s: la finitud monica no coincide" % sub)
        if resultado.get("variables_con_relacion_monica") != sorted(monicas):
            fallos.append("%s: las relaciones monicas no coinciden" % sub)
        try:
            elim_decl = n_deserializar_sistema(
                resultado.get("generadores_eliminacion"), p)
        except ValueError:
            fallos.append("%s: eliminacion mal serializada" % sub)
            continue
        if len(elim_decl) != len(eliminacion):
            fallos.append("%s: la eliminacion no coincide" % sub)
        sistema = list(generadores)
        actuales = list(range(k))
        for indice in sorted(libres, reverse=True):
            posicion = actuales.index(indice)
            valor = valores[libres.index(indice)]
            sistema = p_sustituir(sistema, posicion, valor, p)
            actuales.pop(posicion)
        if actuales != restantes:
            fallos.append("%s: la renumeracion de la fibra no coincide" % sub)
        fibra = [f for f in sistema if f]
        try:
            fibra_decl = n_deserializar_sistema(
                resultado.get("generadores_fibra"), p)
        except ValueError:
            fallos.append("%s: fibra mal serializada" % sub)
            continue
        if ([p_normalizar(f, p) for f in fibra_decl]
                != [p_normalizar(f, p) for f in fibra]):
            fallos.append("%s: los generadores de la fibra no coinciden"
                          % sub)
        v10_verificar_hilbert(resultado.get("hilbert_global"), generadores,
                              k, p, max_pasos, sub + "/global", fallos)
        v10_verificar_hilbert(resultado.get("hilbert_fibra"), fibra,
                              len(restantes), p, max_pasos, sub + "/fibra",
                              fallos)
        alpha = resultado.get("hilbert_global")
        beta = resultado.get("hilbert_fibra")
        if isinstance(alpha, dict) and isinstance(beta, dict):
            if resultado.get("multiplicidad_global") != alpha.get(
                    "multiplicidad"):
                fallos.append("%s: la multiplicidad global no coincide" % sub)
            if resultado.get("multiplicidad_fibra") != beta.get(
                    "multiplicidad"):
                fallos.append("%s: la multiplicidad de fibra no coincide"
                              % sub)
            if resultado.get("dimension_fibra") != beta.get(
                    "dimension_krull"):
                fallos.append("%s: la dimension de fibra no coincide" % sub)
            plano = bool(independiente and beta.get("dimension_krull") == 0
                         and beta.get("multiplicidad")
                         == alpha.get("multiplicidad"))
            if resultado.get("multiplicidad_igual") != (
                    beta.get("dimension_krull") == 0
                    and beta.get("multiplicidad")
                    == alpha.get("multiplicidad")):
                fallos.append("%s: la igualdad de multiplicidades no "
                              "coincide" % sub)
            if resultado.get("plano") != plano:
                fallos.append("%s: la planitud no coincide" % sub)
            hay_plano = hay_plano or plano
            hay_no_plano = hay_no_plano or (not plano)
        if resultado.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if not (hay_plano and hay_no_plano):
        fallos.append("fibra_noether: faltan los dos lados de la planitud")


def v12_derivada(f, variable, p):
    g = {}
    for monomio, coef in f.items():
        exponente = monomio[variable]
        if not exponente:
            continue
        nuevo = list(monomio)
        nuevo[variable] -= 1
        clave = tuple(nuevo)
        g[clave] = (g.get(clave, 0) + coef * exponente) % p
    return {m: c for m, c in g.items() if c}


def v12_verificar_auditoria_binaria(entradas, fallos):
    etiqueta = "auditoria_binaria"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    clasificaciones = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % sub)
            continue
        p = resultado.get("p")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        try:
            r1cs = bytes.fromhex(entrada.get("r1cs_hex"))
            wtns_datos = bytes.fromhex(entrada.get("wtns_hex"))
        except (TypeError, ValueError):
            fallos.append("%s: hexadecimal invalido" % sub)
            continue
        if hashlib.sha256(r1cs).hexdigest() != resultado.get(
                "r1cs_sha256"):
            fallos.append("%s: el sha256 del .r1cs no recomputa" % sub)
        if hashlib.sha256(wtns_datos).hexdigest() != resultado.get(
                "wtns_sha256"):
            fallos.append("%s: el sha256 del .wtns no recomputa" % sub)
        sym = entrada.get("sym")
        if isinstance(sym, str):
            if hashlib.sha256(sym.encode("utf-8")).hexdigest() != resultado.get(
                    "sym_sha256"):
                fallos.append("%s: el sha256 del .sym no recomputa" % sub)
            try:
                simbolos = rb_parsear_sym(sym)
            except ValueError:
                fallos.append("%s: el .sym no reparsea" % sub)
                simbolos = None
            if simbolos is not None and simbolos != resultado.get("simbolos"):
                fallos.append("%s: los simbolos no coinciden" % sub)
        try:
            binario = rb_parsear(r1cs)
            wtns = rb_parsear_wtns(wtns_datos)
        except ValueError:
            fallos.append("%s: los artefactos no reparsean" % sub)
            continue
        if binario["p"] != p or wtns["p"] != p:
            fallos.append("%s: el primo no coincide" % sub)
            continue
        n_wires = binario["n_wires"]
        field_size = binario["field_size"]
        if resultado.get("n_wires") != n_wires:
            fallos.append("%s: n_wires no coincide" % sub)
        if resultado.get("n_constraints") != binario["n_constraints"]:
            fallos.append("%s: n_constraints no coincide" % sub)
        if resultado.get("field_size") != field_size:
            fallos.append("%s: field_size no coincide" % sub)
        if wtns["field_size"] != field_size:
            fallos.append("%s: field_size del .wtns no coincide" % sub)
        if wtns["n_witness"] != n_wires:
            fallos.append("%s: el .wtns no cubre todos los cables" % sub)
        testigo = wtns["witness"]
        if resultado.get("witness_original") != testigo:
            fallos.append("%s: el testigo original no coincide" % sub)
        if resultado.get("testigo_valido") is not True:
            fallos.append("%s: falta la validez del testigo" % sub)
        salida = resultado.get("var_salida")
        publicas = resultado.get("variables_publicas")
        if type(salida) is not int or not 0 <= salida < n_wires:
            fallos.append("%s: cable de salida invalido" % sub)
            continue
        if (not isinstance(publicas, list)
                or not all(type(x) is int and 0 <= x < n_wires
                           for x in publicas)):
            fallos.append("%s: variables publicas invalidas" % sub)
            continue
        if salida in publicas or 0 in publicas:
            fallos.append("%s: la salida no puede ser publica" % sub)
        sistema = []
        for restriccion in binario["restricciones"]:
            sistema.append(
                v11_restriccion_r1cs(restriccion, n_wires, p))
        sistema.append(p_restar(
            p_variable(0, n_wires), p_constante(1, n_wires, p), p))
        if any(v11_evaluar(f, testigo, p) != 0 for f in sistema):
            fallos.append("%s: el testigo original no satisface el .r1cs"
                          % sub)
        asignaciones = {0: 1}
        for cable in publicas:
            asignaciones[cable] = testigo[cable]
        residual = list(sistema)
        actuales = list(range(n_wires))
        for indice in sorted(asignaciones, reverse=True):
            posicion = actuales.index(indice)
            residual = p_sustituir(
                residual, posicion, asignaciones[indice], p)
            actuales.pop(posicion)
        residual = [f for f in residual if f]
        if actuales != resultado.get("restantes"):
            fallos.append("%s: los cables residuales no coinciden" % sub)
            continue
        k2 = len(actuales)
        try:
            residual_decl = n_deserializar_sistema(
                resultado.get("generadores_residuales"), p)
        except ValueError:
            fallos.append("%s: generadores residuales invalidos" % sub)
            continue
        if ([p_normalizar(f, p) for f in residual_decl]
                != [p_normalizar(f, p) for f in residual]):
            fallos.append("%s: los generadores residuales no coinciden"
                          % sub)
        if resultado.get("asignaciones_publicas") != [
                [i, asignaciones[i]] for i in sorted(asignaciones)]:
            fallos.append("%s: las asignaciones publicas no coinciden" % sub)
        pos_salida = actuales.index(salida)
        try:
            generador = p_generador_univariado(
                residual, k2, pos_salida, p, 20000)
        except ValueError:
            fallos.append("%s: el eliminador de salida no termina" % sub)
            continue
        if generador is None:
            valores = None
            num_valores = p
        else:
            try:
                valores = v12_raices_fp(generador, p)
            except ValueError:
                fallos.append("%s: no se pueden contar las raices" % sub)
                continue
            num_valores = len(valores)
        if resultado.get("m_out_univariado") != (generador or []):
            fallos.append("%s: el eliminador m_out no coincide" % sub)
        m_out_decl = resultado.get("m_out")
        if generador is None:
            m_out_re = {}
        else:
            m_out_re = p_desde_univariada(generador, pos_salida, k2, p)
        try:
            m_out_decl = n_deserializar_polinomio(m_out_decl, p)
        except (TypeError, ValueError):
            fallos.append("%s: m_out mal serializado" % sub)
            continue
        if p_normalizar(m_out_decl, p) != p_normalizar(m_out_re, p):
            fallos.append("%s: m_out no recomputa" % sub)
        if resultado.get("num_valores_salida") != num_valores:
            fallos.append("%s: el numero de salidas no coincide" % sub)
        if resultado.get("valores_salida") != valores:
            fallos.append("%s: los valores de salida no coinciden" % sub)
        ambiguedad = (valores is None) or len(valores) > 1
        if resultado.get("ambiguedad_de_salida") != ambiguedad:
            fallos.append("%s: la ambiguedad no coincide" % sub)
        clasificacion = ("vulnerable_forjable" if ambiguedad
                         else "seguro_unico")
        if resultado.get("clasificacion") != clasificacion:
            fallos.append("%s: la clasificacion no coincide" % sub)
        if resultado.get("seguro") != (not ambiguedad):
            fallos.append("%s: la marca de seguridad no coincide" % sub)
        clasificaciones.add(clasificacion)
        if resultado.get("hilbert") is None:
            if residual:
                fallos.append("%s: falta el certificado de Hilbert" % sub)
            if resultado.get("dimension_krull") != k2:
                fallos.append("%s: la dimension de Krull no coincide" % sub)
            if resultado.get("multiplicidad") is not None:
                fallos.append("%s: la multiplicidad deberia ser nula" % sub)
        else:
            v10_verificar_hilbert(
                resultado.get("hilbert"), residual, k2, p, 20000,
                sub + "/hilbert", fallos)
            if resultado.get("dimension_krull") != resultado["hilbert"].get(
                    "dimension_krull"):
                fallos.append("%s: la dimension de Krull no coincide" % sub)
            if resultado.get("multiplicidad") != resultado["hilbert"].get(
                    "multiplicidad"):
                fallos.append("%s: la multiplicidad no coincide" % sub)
        jacobiano = resultado.get("jacobiano")
        if not isinstance(jacobiano, dict):
            fallos.append("%s: jacobiano ausente" % sub)
        else:
            if jacobiano.get("columnas") != actuales:
                fallos.append("%s: las columnas del jacobiano no coinciden"
                              % sub)
            punto = [testigo[i] for i in actuales]
            if jacobiano.get("punto") != punto:
                fallos.append("%s: el punto del jacobiano no coincide" % sub)
            filas = []
            for f in residual:
                fila = []
                for variable in range(k2):
                    fila.append(v11_evaluar(
                        v12_derivada(f, variable, p), punto, p))
                filas.append(fila)
            if jacobiano.get("filas") != filas:
                fallos.append("%s: el jacobiano no recomputa" % sub)
            if jacobiano.get("rango") != (rango(filas, p) if filas else 0):
                fallos.append("%s: el rango jacobiano no coincide" % sub)
        nombre_salida = None
        if simbolos is not None:
            for simbolo in simbolos:
                if (simbolo["wire"] == salida
                        and simbolo["componente"] == 0):
                    nombre_salida = simbolo["nombre"]
                    break
        if resultado.get("nombre_salida") != nombre_salida:
            fallos.append("%s: el nombre de la salida no coincide" % sub)
        if ambiguedad:
            if not isinstance(resultado.get("wtns_forjado_hex"), str):
                fallos.append("%s: falta el .wtns forjado" % sub)
            else:
                try:
                    forjado_datos = bytes.fromhex(
                        resultado["wtns_forjado_hex"])
                    forjado = rb_parsear_wtns(forjado_datos)
                except (TypeError, ValueError):
                    fallos.append("%s: el .wtns forjado no reparsea" % sub)
                    continue
                if hashlib.sha256(forjado_datos).hexdigest() != resultado.get(
                        "wtns_forjado_sha256"):
                    fallos.append("%s: el sha256 forjado no recomputa" % sub)
                if forjado["p"] != p:
                    fallos.append("%s: el primo forjado no coincide" % sub)
                wf = forjado["witness"]
                if len(wf) != n_wires:
                    fallos.append("%s: el testigo forjado no cubre los cables"
                                  % sub)
                    continue
                if wf != resultado.get("testigo_forjado"):
                    fallos.append("%s: el testigo forjado no coincide" % sub)
                if wf[0] != 1:
                    fallos.append("%s: el testigo forjado no fija el cable 0"
                                  % sub)
                for cable in publicas:
                    if wf[cable] != testigo[cable]:
                        fallos.append(
                            "%s: el testigo forjado cambia una entrada publica"
                            % sub)
                        break
                if wf[salida] == testigo[salida]:
                    fallos.append("%s: el testigo forjado no cambia la salida"
                                  % sub)
                if any(v11_evaluar(f, wf, p) != 0 for f in sistema):
                    fallos.append("%s: el testigo forjado no satisface el "
                                  ".r1cs" % sub)
                if wf[salida] not in valores:
                    fallos.append("%s: la salida forjada no es una raiz" % sub)
                if resultado.get("forjado_reparsea") is not True:
                    fallos.append("%s: falta la marca de reparseo" % sub)
                if resultado.get("forjado_satisface_r1cs") is not True:
                    fallos.append("%s: falta la marca de satisfaccion" % sub)
                if resultado.get("num_testigos_forjados") != 1:
                    fallos.append("%s: el recuento forjado no coincide" % sub)
        else:
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un circuito seguro declara testigo forjado"
                              % sub)
            if resultado.get("wtns_forjado_hex") is not None:
                fallos.append("%s: un circuito seguro declara .wtns forjado"
                              % sub)
            if resultado.get("num_testigos_forjados") != 0:
                fallos.append("%s: el recuento forjado deberia ser nulo" % sub)
        if resultado.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if clasificaciones != {"vulnerable_forjable", "seguro_unico"}:
        fallos.append("auditoria_binaria: faltan los dos lados de la "
                      "clasificacion")

# ---------------------------------------------------------------------------
# v13: H_ZK_25 (lugar discriminante de Noether) y H_ZK_26 (blindaje y
# composicion binaria sobre BN254).
# ---------------------------------------------------------------------------

def v13_grado_total(f):
    return max((sum(m) for m in f), default=0)


def v13_constante(f):
    return len(f) == 1 and (0,) * len(next(iter(f))) in f


def v13_coeficiente_lider(g, n_internas, p):
    grupos = {}
    for monomio, coeficiente in g.items():
        grupos.setdefault(tuple(monomio[:n_internas]), {})[monomio] = \
            coeficiente
    lider = max(grupos)
    coeficiente = {}
    for monomio, coef in grupos[lider].items():
        proyectado = (0,) * n_internas + tuple(monomio[n_internas:])
        coeficiente[proyectado] = (
            coeficiente.get(proyectado, 0) + coef) % p
    return lider, {m: c for m, c in coeficiente.items() if c}


def v13_restriccion_libres(f, U, p):
    libres = set(U)
    g = {}
    for monomio, coeficiente in f.items():
        if any(monomio[i] for i in range(len(monomio)) if i not in libres):
            raise ValueError("dependencia fuera de U")
        clave = tuple(monomio[i] for i in U)
        g[clave] = (g.get(clave, 0) + coeficiente) % p
    return {m: c for m, c in g.items() if c}


def v13_cuadrado_libre(discriminante, U, p, max_pasos):
    if not discriminante or v13_constante(discriminante):
        return True
    polinomio = v13_restriccion_libres(discriminante, U, p)
    if not polinomio:
        return True
    for posicion in range(len(U)):
        derivada = {}
        for monomio, coeficiente in polinomio.items():
            exponente = monomio[posicion]
            if not exponente:
                continue
            nuevo = list(monomio)
            nuevo[posicion] -= 1
            clave = tuple(nuevo)
            derivada[clave] = (derivada.get(clave, 0)
                               + coeficiente * exponente) % p
        derivada = {m: c for m, c in derivada.items() if c}
        if not derivada:
            continue
        base = p_buchberger([polinomio, derivada], p, max_pasos)
        if not any(g == {(0,) * len(U): 1} for g in base):
            return False
    return True


def v13_recomputar_discriminante(generadores, U, k, p, max_pasos=20000):
    """Recomputa ``Delta_Noether(U)`` de forma autocontenida."""
    base_lex = p_buchberger(generadores, p, max_pasos)
    dimension = p_dimension_krull(base_lex, k, p)
    if dimension < 1:
        raise ValueError("la dimension de Krull es %d (< 1)" % dimension)
    if len(U) != dimension:
        raise ValueError(
            "dimension_insuficiente: |U| = %d y dim(I) = %d"
            % (len(U), dimension))
    W = [i for i in range(k) if i not in set(U)]
    orden = W + U
    bloque = [e_permutar(f, orden, p) for f in generadores if f]
    base = p_buchberger(bloque, p, max_pasos)
    n_internas = len(W)
    for g in base:
        if g and all(not any(m[i] for i in range(n_internas)) for m in g):
            raise ValueError(
                "no_independiente: I interseccion F_p[U] contiene un "
                "polinomio no nulo de grado %d" % v13_grado_total(g))
    purezas = [False] * n_internas
    coeficientes = []
    vistos = set()
    for g in base:
        if not g:
            continue
        lider, coeficiente = v13_coeficiente_lider(g, n_internas, p)
        soporte = [i for i, exponente in enumerate(lider) if exponente]
        if len(soporte) == 1:
            purezas[soporte[0]] = True
        if not v13_constante(coeficiente):
            monico = p_monico(coeficiente, p)
            clave = tuple(sorted(monico.items()))
            if clave not in vistos:
                vistos.add(clave)
                coeficientes.append(monico)
    if not all(purezas):
        raise ValueError("finitud_generica: la fibra generica no es cero "
                         "dimensional")
    discriminante = {(0,) * k: 1}
    depermutados = []
    for coeficiente in coeficientes:
        original = e_despermutar(coeficiente, orden, k, p)
        depermutados.append(original)
        discriminante = p_multiplicar(discriminante, original, p)
    discriminante = p_normalizar(discriminante, p)
    libres = set(U)
    for f in depermutados + [discriminante]:
        for monomio in f:
            if any(monomio[i] for i in range(k) if i not in libres):
                raise ValueError("el discriminante depende de W")
    return {
        "dimension_krull": dimension,
        "variables_internas": W,
        "orden_bloque": orden,
        "base_reducida_bloque": p_serializar_base(base),
        "monomios_principales_bloque": [
            list(p_termino_principal(g)[0]) for g in base if g],
        "coeficientes_lideres": [p_serializar_polinomio(f)
                                 for f in depermutados],
        "num_factores": len(depermutados),
        "discriminante": p_serializar_polinomio(discriminante),
        "grado_discriminante": v13_grado_total(discriminante),
        "cuadrado_libre": v13_cuadrado_libre(
            discriminante, U, p, max_pasos),
    }


def v13_verificar_fibra(fibra, generadores, k, U, discriminante, p,
                        max_pasos, sub, fallos, singular):
    if not isinstance(fibra, dict):
        fallos.append("%s: fibra no es objeto" % sub)
        return
    valores = fibra.get("valores")
    if (not isinstance(valores, list) or len(valores) != len(U)
            or not all(type(v) is int and 0 <= v < p for v in valores)):
        fallos.append("%s: valores de la fibra invalidos" % sub)
        return
    asignaciones = {U[i]: valores[i] for i in range(len(U))}
    residual, libres = e_especializar(generadores, k, asignaciones, p)
    residual = [f for f in residual if f]
    # Evaluacion directa sobre el polinomio de discriminante declarado.
    valor = 0
    for monomio, coeficiente in discriminante.items():
        termino = coeficiente % p
        for indice, exponente in enumerate(monomio):
            if exponente:
                termino = (termino * pow(asignaciones[indice], exponente, p)) \
                    % p
        valor = (valor + termino) % p
    if fibra.get("discriminante_valor") != valor:
        fallos.append("%s: la evaluacion del discriminante no coincide" % sub)
    if (valor == 0) != singular:
        fallos.append("%s: el punto no esta en el lugar esperado" % sub)
    if fibra.get("punto_singular") != (valor == 0):
        fallos.append("%s: la marca de punto singular no coincide" % sub)
    if fibra.get("clase") != ("singular" if valor == 0 else "generica"):
        fallos.append("%s: la clase del punto no coincide" % sub)
    if not residual:
        if fibra.get("hilbert") is not None:
            fallos.append("%s: una fibra vacia no tiene certificado Hilbert"
                          % sub)
        if fibra.get("dimension_krull") != len(libres):
            fallos.append("%s: la dimension de la fibra vacia no coincide"
                          % sub)
        if fibra.get("multiplicidad") is not None:
            fallos.append("%s: la multiplicidad de la fibra vacia no es nula"
                          % sub)
        if fibra.get("ideal_unitario") is not False:
            fallos.append("%s: la fibra vacia no es unitaria" % sub)
        if fibra.get("tipo_fibra") != "vacia_unitaria":
            fallos.append("%s: el tipo de fibra vacia no coincide" % sub)
        return
    hilbert = fibra.get("hilbert")
    v10_verificar_hilbert(hilbert, residual, len(libres), p, max_pasos,
                          sub + "/hilbert", fallos)
    if isinstance(hilbert, dict):
        if fibra.get("dimension_krull") != hilbert.get("dimension_krull"):
            fallos.append("%s: la dimension de la fibra no coincide" % sub)
        if fibra.get("multiplicidad") != hilbert.get("multiplicidad"):
            fallos.append("%s: la multiplicidad de la fibra no coincide" % sub)
        if fibra.get("ideal_unitario") != hilbert.get("ideal_unitario"):
            fallos.append("%s: el ideal unitario no coincide" % sub)
        if fibra.get("dimension_cociente") != hilbert.get(
                "dimension_cociente"):
            fallos.append("%s: la dimension del cociente no coincide" % sub)
        dimension = hilbert.get("dimension_krull")
        unitario = hilbert.get("ideal_unitario")
    else:
        fallos.append("%s: falta el certificado Hilbert de la fibra" % sub)
        dimension = fibra.get("dimension_krull")
        unitario = fibra.get("ideal_unitario")
    if unitario or dimension < 0:
        tipo = "vacia_unitaria"
    elif dimension == 0:
        tipo = "dim0_plana" if valor else "dim0_singular"
    else:
        tipo = "dim_positiva_singular"
    if fibra.get("tipo_fibra") != tipo:
        fallos.append("%s: el tipo de fibra no coincide" % sub)
    if fibra.get("verificado") is not True:
        fallos.append("%s: falta la marca de verificacion" % sub)


def v13_verificar_discriminante(entradas, fallos):
    etiqueta = "discriminante"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        p = entrada.get("p")
        k = entrada.get("k")
        U = entrada.get("variables_libres")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        if type(k) is not int or k < 1:
            fallos.append("%s: k invalido" % sub)
            continue
        if (not isinstance(U, list) or not U
                or not all(type(i) is int and 0 <= i < k for i in U)
                or len(set(U)) != len(U)):
            fallos.append("%s: variables libres invalidas" % sub)
            continue
        try:
            generadores = n_deserializar_sistema(
                entrada.get("generadores"), p)
        except ValueError:
            fallos.append("%s: generadores invalidos" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: resultado ausente" % sub)
            continue
        try:
            referencia = v13_recomputar_discriminante(
                generadores, U, k, p, 20000)
        except ValueError as error:
            fallos.append("%s: el discriminante no recomputa: %s"
                          % (sub, error))
            continue
        for campo in ("dimension_krull", "variables_internas", "orden_bloque",
                      "num_factores", "grado_discriminante",
                      "cuadrado_libre"):
            if resultado.get(campo) != referencia[campo]:
                fallos.append("%s: %s no coincide" % (sub, campo))
        if resultado.get("discriminante") != referencia["discriminante"]:
            fallos.append("%s: el discriminante no coincide" % sub)
        if (sorted(resultado.get("coeficientes_lideres") or [],
                   key=repr)
                != sorted(referencia["coeficientes_lideres"], key=repr)):
            fallos.append("%s: los coeficientes lideres no coinciden" % sub)
        if (sorted(resultado.get("monomios_principales_bloque") or [],
                   key=repr)
                != sorted(referencia["monomios_principales_bloque"],
                          key=repr)):
            fallos.append("%s: los monomios principales no coinciden" % sub)
        if resultado.get("algebraicamente_independiente") is not True:
            fallos.append("%s: falta la independencia algebraica" % sub)
        if resultado.get("genericamente_finita") is not True:
            fallos.append("%s: falta la finitud generica" % sub)
        try:
            discriminante = n_deserializar_polinomio(
                resultado.get("discriminante"), p)
        except ValueError:
            fallos.append("%s: el discriminante no reparsea" % sub)
            continue
        genericas = entrada.get("fibras_genericas")
        singulares = entrada.get("fibras_singulares")
        if not isinstance(genericas, list) or not isinstance(singulares, list):
            fallos.append("%s: faltan las fibras auditadas" % sub)
            continue
        for indice, fibra in enumerate(genericas):
            v13_verificar_fibra(
                fibra, generadores, k, U, discriminante, p, 20000,
                "%s/generica_%d" % (sub, indice), fallos, False)
        for indice, fibra in enumerate(singulares):
            v13_verificar_fibra(
                fibra, generadores, k, U, discriminante, p, 20000,
                "%s/singular_%d" % (sub, indice), fallos, True)
        rechazos = entrada.get("rechazos")
        if not isinstance(rechazos, list):
            fallos.append("%s: faltan los rechazos" % sub)
            continue
        for rechazo in rechazos:
            if not isinstance(rechazo, dict):
                fallos.append("%s: rechazo no es objeto" % sub)
                continue
            try:
                v13_recomputar_discriminante(
                    generadores, rechazo.get("variables_libres"), k, p, 20000)
            except ValueError as error:
                motivo = rechazo.get("motivo")
                if not isinstance(motivo, str) or not str(error).startswith(
                        motivo.split(":")[0]):
                    fallos.append("%s: el motivo del rechazo no coincide"
                                  % sub)
            else:
                fallos.append("%s: no se rechazo el conjunto libre %r"
                              % (sub, rechazo.get("variables_libres")))
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)


def v13_auditar_salida(binario, testigo, salida, publicas, p,
                       max_pasos=20000):
    """Recomputa los valores de salida de un circuito parseado."""
    n_wires = binario["n_wires"]
    sistema = [v11_restriccion_r1cs(r, n_wires, p)
               for r in binario["restricciones"]]
    sistema.append(p_restar(p_variable(0, n_wires),
                            p_constante(1, n_wires, p), p))
    asignaciones = {0: 1}
    for cable in publicas:
        asignaciones[cable] = testigo[cable]
    residual = list(sistema)
    actuales = list(range(n_wires))
    for indice in sorted(asignaciones, reverse=True):
        posicion = actuales.index(indice)
        residual = p_sustituir(residual, posicion, asignaciones[indice], p)
        actuales.pop(posicion)
    residual = [f for f in residual if f]
    if salida not in actuales:
        return None, None
    posicion = actuales.index(salida)
    generador = p_generador_univariado(
        residual, len(actuales), posicion, p, max_pasos)
    if generador is None:
        return None, None
    return v12_raices_fp(generador, p), residual


def v13_verificar_blindaje_r1cs(entradas, fallos):
    etiqueta = "blindaje_r1cs"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        resultado = entrada.get("resultado")
        original = entrada.get("modulo_original")
        if not isinstance(resultado, dict) or not isinstance(original, dict):
            fallos.append("%s: faltan el resultado o el modulo original" % sub)
            continue
        p = resultado.get("p")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(original.get("r1cs_hex")))
            wtns = rb_parsear_wtns(bytes.fromhex(original.get("wtns_hex")))
            blindado = rb_parsear(bytes.fromhex(resultado.get("r1cs_hex")))
            wtns_blindado = rb_parsear_wtns(
                bytes.fromhex(resultado.get("wtns_hex")))
            simbolos = rb_parsear_sym(resultado.get("sym"))
        except (TypeError, ValueError):
            fallos.append("%s: los artefactos no reparsean" % sub)
            continue
        if binario["p"] != p or blindado["p"] != p:
            fallos.append("%s: el primo no coincide" % sub)
            continue
        testigo = wtns["witness"]
        testigo_blindado = wtns_blindado["witness"]
        if original.get("testigo") != testigo:
            fallos.append("%s: el testigo original no coincide" % sub)
        if resultado.get("testigo_original") != testigo:
            fallos.append("%s: el testigo original declarado no coincide" % sub)
        if resultado.get("testigo_blindado") != testigo_blindado:
            fallos.append("%s: el testigo blindado no coincide" % sub)
        entrada_wire = resultado.get("cable_entrada")
        salida_wire = resultado.get("cable_salida")
        inv_wire = resultado.get("cable_inv")
        n_original = binario["n_wires"]
        if (type(entrada_wire) is not int or type(salida_wire) is not int
                or type(inv_wire) is not int
                or not 0 <= entrada_wire < n_original
                or not 0 <= salida_wire < n_original
                or inv_wire != n_original
                or blindado["n_wires"] != n_original + 1
                or blindado["n_constraints"]
                != binario["n_constraints"] + 1):
            fallos.append("%s: la forma del circuito blindado no coincide"
                          % sub)
            continue
        sistema = [v11_restriccion_r1cs(r, blindado["n_wires"], p)
                   for r in blindado["restricciones"]]
        sistema.append(p_restar(p_variable(0, blindado["n_wires"]),
                                p_constante(1, blindado["n_wires"], p), p))
        if any(v11_evaluar(f, testigo_blindado, p) != 0 for f in sistema):
            fallos.append("%s: el testigo blindado no satisface el .r1cs"
                          % sub)
        esperado = resultado.get("inv")
        if type(esperado) is not int or testigo_blindado[inv_wire] != esperado:
            fallos.append("%s: el cable inv no coincide" % sub)
        if ((testigo[entrada_wire] * esperado + testigo[salida_wire] - 1)
                % p) != 0:
            fallos.append("%s: el escudo in*inv + out = 1 no se cumple" % sub)
        if not any(s["nombre"] == "inv" and s["wire"] == inv_wire
                   for s in simbolos):
            fallos.append("%s: el .sym no nombra el cable inv" % sub)
        valores, _ = v13_auditar_salida(
            blindado, testigo_blindado, salida_wire, [entrada_wire], p)
        if valores != [1] and valores != [0]:
            fallos.append("%s: la salida blindada no es unica" % sub)
        if resultado.get("valores_salida") != valores:
            fallos.append("%s: los valores de salida no coinciden" % sub)
        if resultado.get("num_valores_salida") != 1:
            fallos.append("%s: el numero de salidas no es uno" % sub)
        if resultado.get("clasificacion") != "seguro_unico":
            fallos.append("%s: la clasificacion no es segura" % sub)
        if resultado.get("num_testigos_forjados") != 0:
            fallos.append("%s: el recuento de forjas deberia ser nulo" % sub)
        esperado_valor = [1] if testigo[entrada_wire] == 0 else [0]
        if valores != esperado_valor:
            fallos.append("%s: la salida no corresponde a la entrada" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)


def v13_fusionar(n1, n2, frontera):
    padre = {}

    def encontrar(nodo):
        padre.setdefault(nodo, nodo)
        raiz = nodo
        while padre[raiz] != raiz:
            raiz = padre[raiz]
        while padre[nodo] != raiz:
            siguiente = padre[nodo]
            padre[nodo] = raiz
            nodo = siguiente
        return raiz

    def unir(a, b):
        ra, rb = encontrar(a), encontrar(b)
        if ra == rb:
            return False
        if ra > rb:
            ra, rb = rb, ra
        padre[rb] = ra
        return True

    for i in range(n1):
        encontrar((1, i))
    for j in range(n2):
        encontrar((2, j))
    unir((1, 0), (2, 0))
    for par in frontera:
        w1, w2 = par
        if w1 == 0 or w2 == 0 or not unir((1, w1), (2, w2)):
            raise ValueError("frontera invalida")
    componentes = {}
    for nodo in list(padre):
        componentes.setdefault(encontrar(nodo), []).append(nodo)
    raiz_constante = encontrar((1, 0))
    orden = [raiz_constante] + sorted(
        (raiz for raiz in componentes if raiz != raiz_constante),
        key=lambda raiz: min(componentes[raiz]))
    indice = {}
    for posicion, raiz in enumerate(orden):
        for nodo in componentes[raiz]:
            indice[nodo] = posicion
    return indice, len(orden)


def v13_componer_testigo(m1, m2, indice, n_fusionado, p):
    valores = {}
    for modulo, datos in ((1, m1), (2, m2)):
        for cable, valor in enumerate(datos["testigo"]):
            destino = indice[(modulo, cable)]
            if destino in valores and valores[destino] != valor:
                raise ValueError(
                    "frontera inconsistente en el cable %d: %d != %d"
                    % (destino, valores[destino], valor))
            valores[destino] = valor
    if set(valores) != set(range(n_fusionado)):
        raise ValueError("la fusion deja cables sin testigo")
    return [valores[i] for i in range(n_fusionado)]


def v13_verificar_composicion_r1cs(entradas, fallos):
    etiqueta = "composicion_r1cs"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        resultado = entrada.get("resultado")
        m1 = entrada.get("modulo_1")
        m2 = entrada.get("modulo_2")
        if (not isinstance(resultado, dict) or not isinstance(m1, dict)
                or not isinstance(m2, dict)):
            fallos.append("%s: faltan modulos o resultado" % sub)
            continue
        p = resultado.get("p")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        try:
            b1 = rb_parsear(bytes.fromhex(m1.get("r1cs_hex")))
            w1 = rb_parsear_wtns(bytes.fromhex(m1.get("wtns_hex")))
            b2 = rb_parsear(bytes.fromhex(m2.get("r1cs_hex")))
            w2 = rb_parsear_wtns(bytes.fromhex(m2.get("wtns_hex")))
            compuesto = rb_parsear(bytes.fromhex(resultado.get("r1cs_hex")))
            wtns = rb_parsear_wtns(bytes.fromhex(resultado.get("wtns_hex")))
            simbolos = rb_parsear_sym(resultado.get("sym"))
        except (TypeError, ValueError):
            fallos.append("%s: los artefactos no reparsean" % sub)
            continue
        if b1["p"] != p or b2["p"] != p or compuesto["p"] != p:
            fallos.append("%s: el primo no coincide" % sub)
            continue
        frontera = resultado.get("frontera")
        if (not isinstance(frontera, list)
                or any(not isinstance(par, list) or len(par) != 2
                       for par in frontera)):
            fallos.append("%s: la frontera declarada es invalida" % sub)
            continue
        if entrada.get("frontera") != frontera:
            fallos.append("%s: la frontera del caso no coincide" % sub)
        try:
            indice, n_fusionado = v13_fusionar(
                b1["n_wires"], b2["n_wires"], frontera)
            testigo_fusionado = v13_componer_testigo(
                {"testigo": w1["witness"]}, {"testigo": w2["witness"]},
                indice, n_fusionado, p)
        except (ValueError, KeyError) as error:
            fallos.append("%s: la fusion no recomputa: %s" % (sub, error))
            continue
        if compuesto["n_wires"] != n_fusionado:
            fallos.append("%s: n_wires no coincide con la fusion" % sub)
        if wtns["n_witness"] != n_fusionado:
            fallos.append("%s: el .wtns compuesto no cubre los cables" % sub)
        if resultado.get("n_wires_fusionado") != n_fusionado:
            fallos.append("%s: n_wires_fusionado no coincide" % sub)
        if resultado.get("n_wires") != compuesto["n_wires"]:
            fallos.append("%s: n_wires no coincide con el .r1cs" % sub)
        if compuesto["n_pub_out"] != 1:
            fallos.append("%s: la composicion no tiene una salida publica" % sub)
        publicas = resultado.get("publicas")
        if (not isinstance(publicas, list)
                or not all(type(x) is int and 2 <= x < compuesto["n_wires"]
                           for x in publicas)
                or len(set(publicas)) != len(publicas)):
            fallos.append("%s: las variables publicas son invalidas" % sub)
            continue
        if len(publicas) != compuesto["n_pub_in"]:
            fallos.append("%s: n_pub_in no coincide" % sub)
        testigo = wtns["witness"]
        if resultado.get("testigo") != testigo:
            fallos.append("%s: el testigo compuesto no coincide" % sub)
        sistema = [v11_restriccion_r1cs(r, compuesto["n_wires"], p)
                   for r in compuesto["restricciones"]]
        sistema.append(p_restar(p_variable(0, compuesto["n_wires"]),
                                p_constante(1, compuesto["n_wires"], p), p))
        if any(v11_evaluar(f, testigo, p) != 0 for f in sistema):
            fallos.append("%s: el testigo compuesto no satisface el .r1cs"
                          % sub)
        salida = resultado.get("cable_salida")
        if salida != 1:
            fallos.append("%s: la salida no esta en el cable 1" % sub)
        valores, _ = v13_auditar_salida(
            compuesto, testigo, 1, publicas, p)
        if valores is None or isinstance(valores, tuple):
            fallos.append("%s: la salida no se puede eliminar" % sub)
        else:
            if resultado.get("valores_salida") != valores:
                fallos.append("%s: los valores de salida no coinciden" % sub)
            if resultado.get("num_valores_salida") != len(valores):
                fallos.append("%s: el numero de salidas no coincide" % sub)
            ambiguedad = len(valores) > 1
            clasificacion = ("vulnerable_forjable" if ambiguedad
                             else "seguro_unico")
            if resultado.get("clasificacion") != clasificacion:
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("num_testigos_forjados") != (
                    1 if ambiguedad else 0):
                fallos.append("%s: el recuento de forjas no coincide" % sub)
        if resultado.get("n_pub_in") != len(publicas):
            fallos.append("%s: n_pub_in declarado no coincide" % sub)
        if resultado.get("n_prv_in") != (
                compuesto["n_wires"] - 1 - 1 - len(publicas)):
            fallos.append("%s: n_prv_in declarado no coincide" % sub)
        if not any(s["nombre"] == "one" and s["wire"] == 0
                   for s in simbolos):
            fallos.append("%s: el .sym no nombra el cable constante" % sub)
        if resultado.get("clasificacion") == "vulnerable_forjable":
            if not isinstance(resultado.get("testigo_forjado"), list):
                fallos.append("%s: falta el testigo forjado" % sub)
            else:
                try:
                    forjado = rb_parsear_wtns(
                        bytes.fromhex(resultado.get("wtns_forjado_hex")))
                except (TypeError, ValueError):
                    fallos.append("%s: el .wtns forjado no reparsea" % sub)
                else:
                    wf = forjado["witness"]
                    if len(wf) != compuesto["n_wires"]:
                        fallos.append("%s: el testigo forjado no cubre los "
                                      "cables" % sub)
                    elif any(v11_evaluar(f, wf, p) != 0 for f in sistema):
                        fallos.append("%s: el testigo forjado no satisface el "
                                      ".r1cs" % sub)
                    elif any(wf[c] != testigo[c] for c in publicas):
                        fallos.append("%s: el testigo forjado cambia una "
                                      "entrada publica" % sub)
                    elif wf[1] == testigo[1]:
                        fallos.append("%s: el testigo forjado no cambia la "
                                      "salida" % sub)
        else:
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un compuesto seguro declara forja" % sub)
            if resultado.get("num_testigos_forjados") != 0:
                fallos.append("%s: el recuento de forjas deberia ser nulo"
                              % sub)
        rechazo = entrada.get("rechazo_frontera")
        if rechazo is not None:
            if not isinstance(rechazo, dict):
                fallos.append("%s: rechazo de frontera invalido" % sub)
            else:
                incompatible = rechazo.get("modulo_incompatible")
                try:
                    bi = rb_parsear(bytes.fromhex(
                        incompatible.get("r1cs_hex")))
                    wi = rb_parsear_wtns(bytes.fromhex(
                        incompatible.get("wtns_hex")))
                    indice_i, n_i = v13_fusionar(
                        bi["n_wires"], b2["n_wires"], frontera)
                    v13_componer_testigo(
                        {"testigo": wi["witness"]},
                        {"testigo": w2["witness"]}, indice_i, n_i, p)
                except (AttributeError, TypeError, ValueError):
                    pass
                else:
                    fallos.append("%s: la frontera inconsistente no se rechaza"
                                  % sub)
                if not isinstance(rechazo.get("motivo"), str):
                    fallos.append("%s: falta el motivo del rechazo" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)


# ---------------------------------------------------------------------------
# v14: H_ZK_27 (jacobiano formal y suavidad de Zariski) y H_ZK_28
# (composicion de cadenas de k >= 2 modulos R1CS).
# ---------------------------------------------------------------------------

def v14_deserializar(datos):
    if not isinstance(datos, list):
        raise ValueError("polinomio invalido")
    f = {}
    for termino in datos:
        if (not isinstance(termino, list) or len(termino) != 2
                or not isinstance(termino[0], list)
                or type(termino[1]) is not int
                or isinstance(termino[1], bool)):
            raise ValueError("termino invalido")
        monomio = tuple(termino[0])
        if any(type(e) is not int or isinstance(e, bool) or e < 0
               for e in monomio):
            raise ValueError("monomio invalido")
        f[monomio] = (f.get(monomio, 0) + termino[1])
    return {m: c for m, c in f.items() if c}


def v14_derivada(f, variable, p):
    derivada = {}
    for monomio, coeficiente in f.items():
        exponente = monomio[variable]
        if not exponente:
            continue
        nuevo = list(monomio)
        nuevo[variable] = exponente - 1
        clave = tuple(nuevo)
        derivada[clave] = (
            derivada.get(clave, 0) + coeficiente * exponente) % p
    return {m: c for m, c in derivada.items() if c}


def v14_evaluar(f, punto, p):
    total = 0
    for monomio, coeficiente in f.items():
        termino = coeficiente % p
        for valor, exponente in zip(punto, monomio):
            if exponente:
                termino = (termino * pow(valor % p, exponente, p)) % p
        total = (total + termino) % p
    return total


def v14_determinante(matriz, k, p):
    n = len(matriz)
    if n == 0:
        return {}
    cero = (0,) * k
    total = {}
    for permutacion in itertools.permutations(range(n)):
        inversiones = 0
        for i in range(n):
            for j in range(i + 1, n):
                if permutacion[i] > permutacion[j]:
                    inversiones += 1
        signo = 1 if inversiones % 2 == 0 else (p - 1) % p
        termino = {cero: 1}
        for i in range(n):
            termino = p_multiplicar(termino, matriz[i][permutacion[i]], p)
            if not termino:
                break
        if termino:
            total = p_sumar(total, p_escala(termino, signo, p), p)
    return p_normalizar(total, p)


def v14_menores(jacobiana, r, k, p):
    filas = len(jacobiana)
    columnas = len(jacobiana[0]) if filas else 0
    if r <= 0 or r > filas or r > columnas:
        return []
    vistos = set()
    menores = []
    for sf in itertools.combinations(range(filas), r):
        for sc in itertools.combinations(range(columnas), r):
            submatriz = [[jacobiana[i][j] for j in sc] for i in sf]
            determinante = v14_determinante(submatriz, k, p)
            if not determinante:
                continue
            clave = tuple(sorted(determinante.items()))
            if clave in vistos:
                continue
            vistos.add(clave)
            menores.append(determinante)
    return menores


def v14_verificar_jacobiana(entradas, fallos):
    etiqueta = "jacobiana"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        p = entrada.get("p")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        if resultado.get("p") != p:
            fallos.append("%s: el primo del resultado no coincide" % sub)
        k = resultado.get("k")
        if type(k) is not int or not 1 <= k <= 16:
            fallos.append("%s: k invalido" % sub)
            continue
        try:
            generadores = [v14_deserializar(f)
                           for f in resultado.get("generadores")]
        except (TypeError, ValueError):
            fallos.append("%s: los generadores no reparsean" % sub)
            continue
        for f in generadores:
            if f and any(len(m) != k for m in f):
                fallos.append("%s: aridad de generador invalida" % sub)
                break
        jacobiana = [[v14_derivada(f, j, p) for j in range(k)]
                     for f in generadores]
        recomputada = [[p_serializar_polinomio(f) for f in fila]
                       for fila in jacobiana]
        if resultado.get("jacobiana") != recomputada:
            fallos.append("%s: el jacobiano formal no recomputa" % sub)
        G = p_buchberger([f for f in generadores if f], p)
        dimension = p_dimension_krull(G, k, p)
        if resultado.get("dimension_krull") != dimension:
            fallos.append("%s: la dimension de Krull no recomputa" % sub)
        codimension = k - dimension if dimension >= 0 else None
        if resultado.get("codimension") != codimension:
            fallos.append("%s: la codimension no coincide" % sub)
        auditorias = resultado.get("auditorias")
        if not isinstance(auditorias, list):
            fallos.append("%s: faltan auditorias" % sub)
            continue
        num_lisos = 0
        num_singulares = 0
        for auditoria in auditorias:
            if not isinstance(auditoria, dict):
                fallos.append("%s: auditoria invalida" % sub)
                continue
            punto = auditoria.get("punto")
            if (not isinstance(punto, list) or len(punto) != k
                    or any(type(x) is not int for x in punto)):
                fallos.append("%s: punto invalido" % sub)
                continue
            en_variedad = all(v14_evaluar(f, punto, p) == 0
                              for f in generadores)
            valorada = [[v14_evaluar(entrada_pol, punto, p)
                         for entrada_pol in fila] for fila in jacobiana]
            if auditoria.get("jacobiano_evaluado") != valorada:
                fallos.append("%s: el jacobiano evaluado no coincide" % sub)
            rango_val = rango(valorada, p)
            dimension_tangente = k - rango_val
            if auditoria.get("en_variedad") != en_variedad:
                fallos.append("%s: la pertenencia no coincide" % sub)
            if auditoria.get("rango") != rango_val:
                fallos.append("%s: el rango no recomputa" % sub)
            if auditoria.get("dimension_tangente") != dimension_tangente:
                fallos.append("%s: la dimension tangente no recomputa" % sub)
            if auditoria.get("dimension_krull") != dimension:
                fallos.append("%s: la dimension de Krull del testigo no coincide"
                              % sub)
            if en_variedad and dimension >= 0 and dimension_tangente < dimension:
                fallos.append("%s: la cota dim T >= d falla" % sub)
                clasificacion = "inconsistente"
            elif not en_variedad:
                clasificacion = "fuera_de_variedad"
            elif dimension < 0:
                clasificacion = "inconsistente"
            elif dimension_tangente == dimension:
                clasificacion = "liso"
            elif dimension_tangente > dimension:
                clasificacion = "singular"
            else:
                clasificacion = "inconsistente"
            if auditoria.get("clasificacion") != clasificacion:
                fallos.append("%s: la clasificacion no recomputa" % sub)
            if (en_variedad and dimension >= 0
                    and auditoria.get("cota_tangente") is not True):
                fallos.append("%s: falta la cota tangente" % sub)
            if clasificacion == "liso":
                num_lisos += 1
            elif clasificacion == "singular":
                num_singulares += 1
        if resultado.get("num_testigos") != len(auditorias):
            fallos.append("%s: num_testigos no coincide" % sub)
        if resultado.get("num_lisos") != num_lisos:
            fallos.append("%s: num_lisos no recomputa" % sub)
        if resultado.get("num_singulares") != num_singulares:
            fallos.append("%s: num_singulares no recomputa" % sub)
        if dimension < 0 or codimension == 0:
            menores = []
        else:
            menores = v14_menores(jacobiana, codimension, k, p)
        if resultado.get("num_menores") != len(menores):
            fallos.append("%s: num_menores no recomputa" % sub)
        if resultado.get("menores") != [p_serializar_polinomio(f)
                                        for f in menores]:
            fallos.append("%s: los menores no recomputan" % sub)
        generadores_sing = [p_normalizar(f, p)
                            for f in list(generadores) + list(menores)]
        if resultado.get("sing_generadores") != [p_serializar_polinomio(f)
                                                 for f in generadores_sing]:
            fallos.append("%s: los generadores de Sing(I) no coinciden" % sub)
        if dimension >= 0 and codimension > 0:
            Gs = p_buchberger([f for f in generadores_sing if f], p)
            dim_sing = p_dimension_krull(Gs, k, p)
            unitario = dim_sing < 0
            if resultado.get("sing_ideal_unitario") != unitario:
                fallos.append("%s: Sing(I) unitario no recomputa" % sub)
            if resultado.get("sing_locus_vacio") != unitario:
                fallos.append("%s: Sing(I) vacio no recomputa" % sub)
            sing = resultado.get("sing")
            if isinstance(sing, dict):
                if sing.get("dimension") != dim_sing:
                    fallos.append("%s: la dimension de Sing(I) no recomputa"
                                  % sub)
                if sing.get("ideal_unitario") != unitario:
                    fallos.append("%s: la marca unitaria de Sing(I) no coincide"
                                  % sub)
            else:
                fallos.append("%s: falta el certificado de Sing(I)" % sub)
        elif dimension < 0:
            if resultado.get("sing_ideal_unitario") is not True:
                fallos.append("%s: el ideal nulo deberia tener Sing unitario"
                              % sub)
            if resultado.get("sing_locus_vacio") is not True:
                fallos.append("%s: el ideal nulo deberia tener locus vacio"
                              % sub)
        if resultado.get("sing_verificado") is not True:
            fallos.append("%s: falta la marca de Sing(I)" % sub)
        if resultado.get("verificado") is not True:
            fallos.append("%s: falta la marca del resultado" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)


def v14_fusionar_cadena(n_por_modulo, enlaces):
    k = len(n_por_modulo)
    padre = {}

    def encontrar(nodo):
        padre.setdefault(nodo, nodo)
        raiz = nodo
        while padre[raiz] != raiz:
            raiz = padre[raiz]
        while padre[nodo] != raiz:
            siguiente = padre[nodo]
            padre[nodo] = raiz
            nodo = siguiente
        return raiz

    def unir(a, b):
        ra, rb = encontrar(a), encontrar(b)
        if ra == rb:
            return False
        if ra > rb:
            ra, rb = rb, ra
        padre[rb] = ra
        return True

    for modulo in range(1, k + 1):
        for cable in range(n_por_modulo[modulo - 1]):
            encontrar((modulo, cable))
        unir((modulo, 0), (1, 0))
    for enlace in enlaces:
        if not isinstance(enlace, (list, tuple)) or len(enlace) != 2:
            raise ValueError("enlace invalido")
        origen = (int(enlace[0][0]), int(enlace[0][1]))
        destino = (int(enlace[1][0]), int(enlace[1][1]))
        if origen[1] == 0 or destino[1] == 0 or origen == destino:
            raise ValueError("frontera invalida")
        if not unir(origen, destino):
            raise ValueError("frontera redundante")
    componentes = {}
    for nodo in list(padre):
        componentes.setdefault(encontrar(nodo), []).append(nodo)
    raiz_constante = encontrar((1, 0))
    orden = [raiz_constante] + sorted(
        (raiz for raiz in componentes if raiz != raiz_constante),
        key=lambda raiz: min(componentes[raiz]))
    indice = {}
    for posicion, raiz in enumerate(orden):
        for nodo in componentes[raiz]:
            indice[nodo] = posicion
    return indice, len(orden)


def v14_componer_testigo_cadena(testigos, indice, n_fusionado):
    valores = {}
    for modulo, testigo in enumerate(testigos, start=1):
        for cable, valor in enumerate(testigo):
            destino = indice[(modulo, cable)]
            if destino in valores and valores[destino] != valor:
                raise ValueError(
                    "frontera inconsistente en el cable %d: %d != %d"
                    % (destino, valores[destino], valor))
            valores[destino] = valor
    if set(valores) != set(range(n_fusionado)):
        raise ValueError("la fusion deja cables sin testigo")
    return [valores[i] for i in range(n_fusionado)]


def v14_resolver_enlace(lado, simbolos_por_modulo):
    if isinstance(lado, (list, tuple)) and len(lado) == 2:
        modulo, cable = lado
        if type(modulo) is not int or modulo < 1:
            raise ValueError("modulo invalido")
        if isinstance(cable, str):
            candidatos = sorted({s["wire"]
                                 for s in simbolos_por_modulo[modulo - 1]
                                 if s["nombre"] == cable})
            if len(candidatos) != 1:
                raise ValueError("cable ambiguo")
            cable = candidatos[0]
        if type(cable) is not int:
            raise ValueError("cable invalido")
        return (modulo, cable)
    raise ValueError("enlace invalido")


def v14_norm_terminos(terminos, mapping, p):
    acumulado = {}
    for cable, coeficiente in terminos:
        destino = mapping(cable)
        acumulado[destino] = (acumulado.get(destino, 0) + coeficiente) % p
    return sorted((cable, coeficiente)
                  for cable, coeficiente in acumulado.items() if coeficiente)


def v14_verificar_cadena_r1cs(entradas, fallos):
    etiqueta = "cadena_r1cs"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        modulos = entrada.get("modulos")
        if not isinstance(modulos, list) or len(modulos) < 2:
            fallos.append("%s: faltan modulos" % sub)
            continue
        p = entrada.get("p")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        if entrada.get("n_modulos") != len(modulos):
            fallos.append("%s: n_modulos no coincide" % sub)
        binarios = []
        testigos = []
        simbolos_por_modulo = []
        try:
            for modulo in modulos:
                binarios.append(rb_parsear(bytes.fromhex(modulo["r1cs_hex"])))
                wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
                testigos.append(wtns["witness"])
                simbolos_por_modulo.append(
                    rb_parsear_sym(modulo.get("sym")))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: los modulos no reparsean" % sub)
            continue
        if any(b["p"] != p for b in binarios):
            fallos.append("%s: el primo de un modulo no coincide" % sub)
            continue
        n_por_modulo = [b["n_wires"] for b in binarios]
        try:
            enlaces = [[v14_resolver_enlace(enlace[0], simbolos_por_modulo),
                        v14_resolver_enlace(enlace[1], simbolos_por_modulo)]
                       for enlace in entrada.get("enlaces")]
        except (TypeError, ValueError, IndexError):
            fallos.append("%s: los enlaces no resuelven" % sub)
            continue
        if any(extremo[0] < 1 or extremo[0] > len(modulos)
               for enlace in enlaces for extremo in enlace):
            fallos.append("%s: un enlace apunta fuera de los modulos" % sub)
            continue
        try:
            indice, n_fusionado = v14_fusionar_cadena(n_por_modulo, enlaces)
            testigo_fusionado = v14_componer_testigo_cadena(
                testigos, indice, n_fusionado)
        except (ValueError, KeyError) as error:
            rechazo = entrada.get("rechazo")
            if rechazo is None:
                fallos.append("%s: la fusion no recomputa: %s" % (sub, error))
            elif not isinstance(rechazo, dict):
                fallos.append("%s: rechazo invalido" % sub)
            elif not isinstance(rechazo.get("motivo"), str):
                fallos.append("%s: falta el motivo del rechazo" % sub)
            elif entrada.get("verificado") is not True:
                fallos.append("%s: falta la marca final" % sub)
            continue
        if entrada.get("rechazo") is not None:
            fallos.append("%s: la frontera inconsistente no se rechaza" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            salida_indice = indice[v14_resolver_enlace(
                entrada.get("salida"), simbolos_por_modulo)]
            publicas_indice = sorted({indice[v14_resolver_enlace(
                valor, simbolos_por_modulo)]
                for valor in entrada.get("publicas") or []})
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: la salida o las publicas no resuelven" % sub)
            continue
        orden = [0, salida_indice] + publicas_indice + [
            i for i in range(n_fusionado)
            if i not in set([0, salida_indice] + publicas_indice)]
        posicion = {viejo: nuevo for nuevo, viejo in enumerate(orden)}
        if resultado.get("orden_canonico") != orden:
            fallos.append("%s: el orden canonico no recomputa" % sub)
        if resultado.get("cable_salida_fusionado") != salida_indice:
            fallos.append("%s: la salida fusionada no coincide" % sub)
        if resultado.get("cable_salida") != 1:
            fallos.append("%s: la salida no esta en el cable 1" % sub)
        if resultado.get("publicas_fusionadas") != publicas_indice:
            fallos.append("%s: las publicas fusionadas no coinciden" % sub)
        if resultado.get("n_wires_fusionado") != n_fusionado:
            fallos.append("%s: n_wires_fusionado no coincide" % sub)
        if resultado.get("n_wires") != n_fusionado:
            fallos.append("%s: n_wires no coincide" % sub)
        if resultado.get("n_pub_out") != 1:
            fallos.append("%s: no hay una salida publica" % sub)
        publicas_canon = list(range(2, 2 + len(publicas_indice)))
        if resultado.get("publicas") != publicas_canon:
            fallos.append("%s: las publicas canonicas no coinciden" % sub)
        try:
            compuesto = rb_parsear(bytes.fromhex(resultado.get("r1cs_hex")))
            wtns = rb_parsear_wtns(bytes.fromhex(resultado.get("wtns_hex")))
        except (TypeError, ValueError):
            fallos.append("%s: el compuesto no reparsea" % sub)
            continue
        if compuesto["n_wires"] != n_fusionado:
            fallos.append("%s: n_wires del .r1cs no coincide" % sub)
        if compuesto["n_pub_in"] != len(publicas_indice):
            fallos.append("%s: n_pub_in del .r1cs no coincide" % sub)
        if wtns["n_witness"] != n_fusionado:
            fallos.append("%s: el .wtns no cubre los cables" % sub)
        testigo_canon = [testigo_fusionado[viejo] for viejo in orden]
        if resultado.get("testigo") != testigo_canon:
            fallos.append("%s: el testigo canonico no recomputa" % sub)
        if wtns["witness"] != testigo_canon:
            fallos.append("%s: el .wtns no coincide" % sub)
        # Reconstruir las restricciones fusionadas y compararlas.
        if len(enlaces) != len(resultado.get("frontera") or []):
            fallos.append("%s: la frontera declarada no coincide" % sub)
        final = {}
        for modulo in range(1, len(modulos) + 1):
            for cable in range(n_por_modulo[modulo - 1]):
                final[(modulo, cable)] = posicion[indice[(modulo, cable)]]
        reconstruidas = []
        for modulo, binario in enumerate(binarios, start=1):
            for restriccion in binario["restricciones"]:
                reconstruidas.append(tuple(
                    v14_norm_terminos(
                        restriccion.get(campo) or [],
                        lambda cable, modulo=modulo: final[(modulo, cable)], p)
                    for campo in ("A", "B", "C")))
        declaradas = [tuple(
            v14_norm_terminos(restriccion.get(campo) or [],
                              lambda cable: cable, p)
            for campo in ("A", "B", "C"))
            for restriccion in compuesto["restricciones"]]
        if reconstruidas != declaradas:
            fallos.append("%s: las restricciones fusionadas no recomputan" % sub)
        sistema = [v11_restriccion_r1cs(r, compuesto["n_wires"], p)
                   for r in compuesto["restricciones"]]
        sistema.append(p_restar(p_variable(0, compuesto["n_wires"]),
                                p_constante(1, compuesto["n_wires"], p), p))
        if any(v11_evaluar(f, testigo_canon, p) != 0 for f in sistema):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
        valores, _ = v13_auditar_salida(
            compuesto, testigo_canon, 1, publicas_canon, p)
        if valores is None or isinstance(valores, tuple):
            fallos.append("%s: la salida no se puede eliminar" % sub)
        else:
            if resultado.get("valores_salida") != valores:
                fallos.append("%s: los valores de salida no coinciden" % sub)
            if resultado.get("num_valores_salida") != len(valores):
                fallos.append("%s: el numero de salidas no coincide" % sub)
            ambiguedad = len(valores) > 1
            clasificacion = ("vulnerable_forjable" if ambiguedad
                             else "seguro_unico")
            if resultado.get("clasificacion") != clasificacion:
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("num_testigos_forjados") != (1 if ambiguedad else 0):
                fallos.append("%s: el recuento de forjas no coincide" % sub)
        if resultado.get("clasificacion") == "vulnerable_forjable":
            if not isinstance(resultado.get("testigo_forjado"), list):
                fallos.append("%s: falta el testigo forjado" % sub)
            else:
                try:
                    forjado = rb_parsear_wtns(
                        bytes.fromhex(resultado.get("wtns_forjado_hex")))
                except (TypeError, ValueError):
                    fallos.append("%s: el .wtns forjado no reparsea" % sub)
                else:
                    wf = forjado["witness"]
                    if len(wf) != n_fusionado:
                        fallos.append("%s: el testigo forjado no cubre los "
                                      "cables" % sub)
                    elif any(v11_evaluar(f, wf, p) != 0 for f in sistema):
                        fallos.append("%s: el testigo forjado no satisface el "
                                      ".r1cs" % sub)
                    elif any(wf[c] != testigo_canon[c] for c in publicas_canon):
                        fallos.append("%s: el testigo forjado cambia una "
                                      "entrada publica" % sub)
                    elif wf[1] == testigo_canon[1]:
                        fallos.append("%s: el testigo forjado no cambia la "
                                      "salida" % sub)
        else:
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un caso seguro declara forja" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)


# ---------------------------------------------------------------------------
# v15: H_ZK_29 (cono tangente, multiplicidad de Samuel y ramificacion) y
# H_ZK_30 (DAG R1CS con abanico y corte minimo de blindaje).
# ---------------------------------------------------------------------------

NOMBRES_CONO_TANGENTE = {
    "num2bits3_podado_cono_bn254",
    "raiz_doble_cono_bn254",
    "cruce_nodal_cono_bn254",
    "is_zero_blindado_cono_bn254",
}
NOMBRES_DAG_R1CS = {
    "dag_diamante_cero_vulnerable_bn254",
    "dag_diamante_siete_seguro_bn254",
}


def v15_comb(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    valor = 1
    for i in range(1, k + 1):
        valor = valor * (n - k + i) // i
    return valor


def v15_trasladar(f, punto, p):
    """``f(x + h)`` por binomio exacto sobre ``F_p``."""
    n = len(punto)
    resultado = {}
    for monomio, coeficiente in f.items():
        terminos = {(0,) * n: coeficiente % p}
        for variable, exponente in enumerate(monomio):
            if not exponente:
                continue
            valor = punto[variable] % p
            nuevo = {}
            for grado in range(exponente + 1):
                factor = (v15_comb(exponente, grado)
                          * pow(valor, exponente - grado, p)) % p
                if not factor:
                    continue
                for mono, coef in terminos.items():
                    desplazado = list(mono)
                    desplazado[variable] += grado
                    clave = tuple(desplazado)
                    nuevo[clave] = (nuevo.get(clave, 0)
                                    + coef * factor) % p
            terminos = nuevo
            if not terminos:
                break
        for mono, coef in terminos.items():
            resultado[mono] = (resultado.get(mono, 0) + coef) % p
    return {m: c for m, c in resultado.items() if c}


def v15_componente_inicial(f):
    if not f:
        return {}
    grado = min(sum(monomio) for monomio in f)
    return {m: c for m, c in f.items() if sum(m) == grado}


def v15_base_nucleo(valorada, k, p):
    if not valorada:
        return [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    solucion = resolver(valorada, [0] * len(valorada), p)
    if solucion is None:
        raise ValueError("el nucleo de una matriz homogenea no es vacio")
    return solucion[1]


def v15_nucleo_proyeccion(base_nucleo, indices, p):
    """Nucleo de la proyeccion de ``ker J`` a las coordenadas base."""
    columnas = len(base_nucleo)
    if not columnas:
        return 0, [], 0
    if not indices:
        return columnas, [list(vector) for vector in base_nucleo], 0
    matriz = [[vector[indice] % p for vector in base_nucleo]
              for indice in indices]
    rango_proyeccion = rango(matriz, p)
    solucion = resolver(matriz, [0] * len(matriz), p)
    if solucion is None:
        raise ValueError("el nucleo de la proyeccion no es vacio")
    base_vertical = []
    for combinacion in solucion[1]:
        vector = [0] * len(base_nucleo[0])
        for escalar, generador in zip(combinacion, base_nucleo):
            for j in range(len(vector)):
                vector[j] = (vector[j] + escalar * generador[j]) % p
        base_vertical.append(vector)
    return columnas - rango_proyeccion, base_vertical, rango_proyeccion


def v15_multiplicidad_hilbert(principales, k, dimension):
    """``e = dim! * lc(HP)`` por diferencias finitas en la cola estable."""
    if dimension < 0 or not principales:
        return 0
    cota = max(sum(lm) for lm in principales)
    s_max = cota + 2 * (dimension + 1) + 4
    valores, _ = p_funcion_hilbert(principales, k, s_max)
    diferencias = valores[-(dimension + 1):]
    for _ in range(dimension):
        diferencias = [diferencias[i + 1] - diferencias[i]
                       for i in range(len(diferencias) - 1)]
    return diferencias[0] if diferencias else 0


def v15_verificar_cono_tangente(entradas, fallos):
    etiqueta = "cono_tangente"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        p = entrada.get("p")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        if resultado.get("p") != p:
            fallos.append("%s: el primo del resultado no coincide" % sub)
        k = resultado.get("k")
        if type(k) is not int or not 1 <= k <= 16:
            fallos.append("%s: k invalido" % sub)
            continue
        if resultado.get("variables") != list(range(k)):
            fallos.append("%s: las variables no son 0..k-1" % sub)
        vars_base = resultado.get("vars_base")
        if (not isinstance(vars_base, list)
                or any(type(i) is not int or not 0 <= i < k
                       for i in vars_base)
                or len(set(vars_base)) != len(vars_base)):
            fallos.append("%s: vars_base invalido" % sub)
            continue
        try:
            generadores = [v14_deserializar(f)
                           for f in resultado.get("generadores")]
        except (TypeError, ValueError):
            fallos.append("%s: los generadores no reparsean" % sub)
            continue
        if any(f and any(len(m) != k for m in f) for f in generadores):
            fallos.append("%s: aridad de generador invalida" % sub)
            continue
        try:
            G_ideal = p_buchberger([f for f in generadores if f], p)
            dimension = p_dimension_krull(G_ideal, k, p)
        except ValueError:
            fallos.append("%s: la base del ideal no recomputa" % sub)
            continue
        if resultado.get("dimension_krull") != dimension:
            fallos.append("%s: la dimension de Krull no recomputa" % sub)
        codimension = k - dimension if dimension >= 0 else None
        if resultado.get("codimension") != codimension:
            fallos.append("%s: la codimension no coincide" % sub)
        jacobiana = [[v14_derivada(f, j, p) for j in range(k)]
                     for f in generadores]
        auditorias = resultado.get("auditorias")
        if not isinstance(auditorias, list):
            fallos.append("%s: faltan auditorias" % sub)
            continue
        num_lisos = 0
        num_engrosamientos = 0
        num_singulares = 0
        num_ramificados = 0
        num_etale = 0
        for auditoria in auditorias:
            if not isinstance(auditoria, dict):
                fallos.append("%s: auditoria invalida" % sub)
                continue
            punto = auditoria.get("punto")
            if (not isinstance(punto, list) or len(punto) != k
                    or any(type(x) is not int for x in punto)):
                fallos.append("%s: punto invalido" % sub)
                continue
            punto = [x % p for x in punto]
            try:
                valorada = [[v14_evaluar(entrada_pol, punto, p)
                             for entrada_pol in fila] for fila in jacobiana]
                rango_val = rango(valorada, p)
                base_nucleo = v15_base_nucleo(valorada, k, p)
                trasladados = [v15_trasladar(f, punto, p)
                               for f in generadores]
                componentes = [v15_componente_inicial(f)
                               for f in trasladados]
                componentes = [f for f in componentes if f]
                G_lex_cono = p_buchberger(componentes, p)
                G_grlex_cono = p_buchberger_orden(
                    componentes, p, 20000, "grlex")
                dimension_cono = p_dimension_krull(G_lex_cono, k, p)
                principales = [
                    tuple(p_termino_principal_orden(g, "grlex")[0])
                    for g in G_grlex_cono if g]
                multiplicidad = v15_multiplicidad_hilbert(
                    principales, k, dimension_cono)
            except (ValueError, ZeroDivisionError):
                fallos.append("%s: el cono no recomputa" % sub)
                continue
            en_variedad = all(v14_evaluar(f, punto, p) == 0
                              for f in generadores)
            if auditoria.get("en_variedad") != en_variedad:
                fallos.append("%s: la pertenencia no coincide" % sub)
            if auditoria.get("jacobiano_evaluado") != valorada:
                fallos.append("%s: el jacobiano evaluado no coincide" % sub)
            if auditoria.get("rango_jacobiano") != rango_val:
                fallos.append("%s: el rango no recomputa" % sub)
            dimension_tangente = k - rango_val
            if auditoria.get("dimension_tangente") != dimension_tangente:
                fallos.append("%s: la dimension tangente no recomputa" % sub)
            if auditoria.get("base_nucleo") != base_nucleo:
                fallos.append("%s: la base del nucleo no coincide" % sub)
            if auditoria.get("generadores_trasladados") != (
                    [p_serializar_polinomio(f) for f in trasladados]):
                fallos.append("%s: los generadores trasladados no coinciden"
                              % sub)
            if auditoria.get("componentes_iniciales") != (
                    [p_serializar_polinomio(f) for f in componentes]):
                fallos.append("%s: los componentes iniciales no coinciden"
                              % sub)
            if auditoria.get("dimension_cono") != dimension_cono:
                fallos.append("%s: la dimension del cono no recomputa" % sub)
            if auditoria.get("multiplicidad_cono") != multiplicidad:
                fallos.append("%s: la multiplicidad no recomputa" % sub)
            unitario = any(g == {(0,) * k: 1} for g in G_lex_cono)
            base_lex = p_base_estandar_orden(G_lex_cono, k, "lex")
            base_grlex = p_base_estandar_orden(G_grlex_cono, k, "grlex")
            cero_dim = base_lex is not None and base_grlex is not None
            dimension_cociente = (len(base_lex) if cero_dim else None)
            cono = auditoria.get("cono")
            if not isinstance(cono, dict):
                fallos.append("%s: falta el certificado del cono" % sub)
            else:
                if cono.get("dimension_krull") != dimension_cono:
                    fallos.append("%s: la dimension del certificado no "
                                  "coincide" % sub)
                if cono.get("dimension_cociente") != dimension_cociente:
                    fallos.append("%s: la dimension del cociente no coincide"
                                  % sub)
                if cono.get("multiplicidad") != multiplicidad:
                    fallos.append("%s: la multiplicidad del certificado no "
                                  "coincide" % sub)
                if cono.get("ideal_unitario") != unitario:
                    fallos.append("%s: la marca unitaria no coincide" % sub)
                if cono.get("base_reducida_grlex") != (
                        [p_serializar_polinomio(g) for g in G_grlex_cono]):
                    fallos.append("%s: la base del cono no coincide" % sub)
            num_ramas = multiplicidad
            ramas_certificado = False
            ramas_metodo = "multiplicidad_cono"
            if dimension_cono == 0 and componentes:
                try:
                    base_radical = p_radical_base(
                        componentes, k, p, 20000)
                    grado = p_dimension_cociente(base_radical, k, p)
                    if grado is not None and grado > 0:
                        num_ramas = grado
                        ramas_certificado = True
                        ramas_metodo = "grado_radical_cono_dim0"
                except (ValueError, ZeroDivisionError):
                    pass
            if auditoria.get("num_ramas") != num_ramas:
                fallos.append("%s: el numero de ramas no recomputa" % sub)
            if auditoria.get("num_ramas_certificado") != ramas_certificado:
                fallos.append("%s: la marca de ramas no coincide" % sub)
            if auditoria.get("ramas_metodo") != ramas_metodo:
                fallos.append("%s: el metodo de ramas no coincide" % sub)
            dimension_nucleo, base_vertical, rango_diferencial = (
                v15_nucleo_proyeccion(base_nucleo, vars_base, p))
            if auditoria.get("rango_diferencial") != rango_diferencial:
                fallos.append("%s: el rango diferencial no recomputa" % sub)
            if auditoria.get("dimension_nucleo_diferencial") != dimension_nucleo:
                fallos.append("%s: el nucleo diferencial no recomputa" % sub)
            if auditoria.get("base_nucleo_diferencial") != base_vertical:
                fallos.append("%s: la base vertical no coincide" % sub)
            etale = (dimension_tangente == len(vars_base)
                     and dimension_nucleo == 0)
            ramificado_vertical = dimension_nucleo > 0
            if auditoria.get("etale") != etale:
                fallos.append("%s: la marca etale no coincide" % sub)
            if auditoria.get("ramificado_vertical") != ramificado_vertical:
                fallos.append("%s: la ramificacion vertical no coincide"
                              % sub)
            if not en_variedad:
                clasificacion = "fuera_de_variedad"
            elif dimension < 0:
                clasificacion = "inconsistente"
            elif dimension_cono > dimension:
                clasificacion = ("singular_ramas" if num_ramas > 1
                                 else "singular")
            elif dimension_cono == dimension:
                if multiplicidad == 1:
                    clasificacion = "liso_reducido"
                elif dimension == 0:
                    clasificacion = "engrosamiento_nilpotente"
                elif num_ramas > 1:
                    clasificacion = "singular_ramas"
                else:
                    clasificacion = "engrosamiento_nilpotente"
            else:
                clasificacion = "inconsistente"
            if auditoria.get("clasificacion") != clasificacion:
                fallos.append("%s: la clasificacion no recomputa" % sub)
            if clasificacion == "liso_reducido":
                num_lisos += 1
            elif clasificacion == "engrosamiento_nilpotente":
                num_engrosamientos += 1
            elif clasificacion in ("singular", "singular_ramas"):
                num_singulares += 1
            if ramificado_vertical:
                num_ramificados += 1
            if etale:
                num_etale += 1
        if resultado.get("num_testigos") != len(auditorias):
            fallos.append("%s: num_testigos no coincide" % sub)
        if resultado.get("num_lisos_reducidos") != num_lisos:
            fallos.append("%s: num_lisos_reducidos no recomputa" % sub)
        if resultado.get("num_engrosamientos_nilpotentes") != num_engrosamientos:
            fallos.append("%s: num_engrosamientos no recomputa" % sub)
        if resultado.get("num_singulares") != num_singulares:
            fallos.append("%s: num_singulares no recomputa" % sub)
        if resultado.get("num_ramificados_verticales") != num_ramificados:
            fallos.append("%s: num_ramificados no recomputa" % sub)
        if resultado.get("num_etale") != num_etale:
            fallos.append("%s: num_etale no recomputa" % sub)
        if resultado.get("verificado") is not True:
            fallos.append("%s: falta la marca del resultado" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if nombres != NOMBRES_CONO_TANGENTE:
        fallos.append("cono_tangente: faltan o sobran casos")


def v15_orden_topologico(k, pares):
    adyacencia = {modulo: set() for modulo in range(1, k + 1)}
    grado_entrada = {modulo: 0 for modulo in range(1, k + 1)}
    for origen, destino in pares:
        if origen[0] == destino[0]:
            raise ValueError("un enlace conecta un modulo consigo mismo")
        if destino[0] not in adyacencia[origen[0]]:
            adyacencia[origen[0]].add(destino[0])
            grado_entrada[destino[0]] += 1
    disponibles = [modulo for modulo in range(1, k + 1)
                   if grado_entrada[modulo] == 0]
    orden = []
    while disponibles:
        modulo = disponibles.pop(0)
        orden.append(modulo)
        for vecino in sorted(adyacencia[modulo]):
            grado_entrada[vecino] -= 1
            if grado_entrada[vecino] == 0:
                disponibles.append(vecino)
        disponibles.sort()
    if len(orden) != k:
        raise ValueError("el grafo de modulos contiene un ciclo")
    return orden


def v15_fusionar_dag(n_por_modulo, enlaces, k, simbolos_por_modulo):
    padre = {}

    def encontrar(nodo):
        padre.setdefault(nodo, nodo)
        raiz = nodo
        while padre[raiz] != raiz:
            raiz = padre[raiz]
        while padre[nodo] != raiz:
            siguiente = padre[nodo]
            padre[nodo] = raiz
            nodo = siguiente
        return raiz

    def unir(a, b):
        ra, rb = encontrar(a), encontrar(b)
        if ra == rb:
            return False
        if ra > rb:
            ra, rb = rb, ra
        padre[rb] = ra
        return True

    for modulo in range(1, k + 1):
        for cable in range(n_por_modulo[modulo - 1]):
            encontrar((modulo, cable))
        unir((modulo, 0), (1, 0))
    pares = []
    destinos = set()
    for arista in enlaces:
        if not isinstance(arista, (list, tuple)) or len(arista) != 2:
            raise ValueError("cada arista debe tener dos extremos")
        origen = v14_resolver_enlace(arista[0], simbolos_por_modulo)
        destino = v14_resolver_enlace(arista[1], simbolos_por_modulo)
        for extremo in (origen, destino):
            modulo, cable = extremo
            if not 1 <= modulo <= k or not 0 <= cable < n_por_modulo[modulo - 1]:
                raise ValueError("extremo fuera de rango")
        if origen[1] == 0 or destino[1] == 0:
            raise ValueError("el cable constante no entra en la frontera")
        if origen == destino:
            raise ValueError("un enlace une un cable consigo mismo")
        if origen[0] == destino[0]:
            raise ValueError("un enlace conecta un modulo consigo mismo")
        if destino in destinos:
            raise ValueError("un cable destino aparece en mas de un enlace")
        destinos.add(destino)
        if not unir(origen, destino):
            raise ValueError("frontera redundante")
        pares.append((origen, destino))
    orden_topologico = v15_orden_topologico(k, pares)
    componentes = {}
    for nodo in list(padre):
        componentes.setdefault(encontrar(nodo), []).append(nodo)
    raiz_constante = encontrar((1, 0))
    orden_raices = [raiz_constante] + sorted(
        (raiz for raiz in componentes if raiz != raiz_constante),
        key=lambda raiz: min(componentes[raiz]))
    indice = {}
    for posicion, raiz in enumerate(orden_raices):
        for nodo in componentes[raiz]:
            indice[nodo] = posicion
    return indice, len(orden_raices), pares, orden_topologico


def v15_resolver_referencia(valor, indice, simbolos_por_modulo,
                            n_por_modulo, k, n_fusionado, que):
    if isinstance(valor, (list, tuple)) and len(valor) == 2:
        modulo, cable = v14_resolver_enlace(valor, simbolos_por_modulo)
        if not 1 <= modulo <= k or not 0 <= cable < n_por_modulo[modulo - 1]:
            raise ValueError("%s fuera de rango" % que)
        return indice[(modulo, cable)]
    if isinstance(valor, str) and ":" in valor:
        prefijo, resto = valor.split(":", 1)
        modulo = int(prefijo, 10)
        texto = resto.strip()
        cable = int(texto, 10) if texto.lstrip("-").isdigit() else texto
        return v15_resolver_referencia(
            [modulo, cable], indice, simbolos_por_modulo, n_por_modulo, k,
            n_fusionado, que)
    if isinstance(valor, str):
        candidatos = set()
        for modulo in range(1, k + 1):
            for simbolo in (simbolos_por_modulo[modulo - 1] or []):
                if simbolo["nombre"] == valor:
                    candidatos.add(indice[(modulo, simbolo["wire"])])
        if len(candidatos) != 1:
            raise ValueError("%s %r es ambiguo o inexistente" % (que, valor))
        return candidatos.pop()
    if type(valor) is int:
        if not 0 <= valor < n_fusionado:
            raise ValueError("%s fuera de rango" % que)
        return valor
    raise ValueError("%s invalido" % que)


def v15_componer_dag(binarios, testigos, simbolos_por_modulo, enlaces,
                     salida, publicas, mascaras=()):
    k = len(binarios)
    p = binarios[0]["p"]
    if any(b["p"] != p for b in binarios):
        raise ValueError("los modulos tienen primos distintos")
    n_por_modulo = [b["n_wires"] for b in binarios]
    indice, n_fusionado, pares, orden_topologico = v15_fusionar_dag(
        n_por_modulo, enlaces, k, simbolos_por_modulo)
    restricciones = []
    for modulo, binario in enumerate(binarios, start=1):
        for restriccion in binario["restricciones"]:
            restricciones.append({
                campo: v14_norm_terminos(
                    restriccion.get(campo) or [],
                    lambda cable, modulo=modulo: indice[(modulo, cable)], p)
                for campo in ("A", "B", "C")})
    for modulo, cable, valor in mascaras:
        if not 1 <= modulo <= k or not 0 <= cable < n_por_modulo[modulo - 1]:
            raise ValueError("mascara fuera de rango")
        destino = indice[(modulo, cable)]
        restricciones.append({
            "A": [(destino, 1)],
            "B": [(0, 1)],
            "C": [(0, valor % p)],
        })
    valores = {}
    for modulo, testigo in enumerate(testigos, start=1):
        for cable, valor in enumerate(testigo):
            destino = indice[(modulo, cable)]
            if destino in valores and valores[destino] != valor:
                raise ValueError("los testigos no coinciden en el cable %d"
                                 % destino)
            valores[destino] = valor
    if set(valores) != set(range(n_fusionado)):
        raise ValueError("la fusion deja cables sin testigo")
    testigo = [valores[i] for i in range(n_fusionado)]
    if testigo[0] % p != 1:
        raise ValueError("el cable constante no vale 1")
    salida_indice = v15_resolver_referencia(
        salida, indice, simbolos_por_modulo, n_por_modulo, k, n_fusionado,
        "la salida")
    if salida_indice == 0:
        raise ValueError("la salida no puede ser el cable constante")
    publicas_indice = []
    for valor in publicas or []:
        cable = v15_resolver_referencia(
            valor, indice, simbolos_por_modulo, n_por_modulo, k,
            n_fusionado, "una variable publica")
        if cable in (0, salida_indice):
            raise ValueError("la salida y el cable constante no son publicas")
        if cable not in publicas_indice:
            publicas_indice.append(cable)
    publicas_indice.sort()
    orden = [0, salida_indice] + publicas_indice + [
        i for i in range(n_fusionado)
        if i not in set([0, salida_indice] + publicas_indice)]
    posicion = {viejo: nuevo for nuevo, viejo in enumerate(orden)}
    restricciones_canon = [{
        campo: v14_norm_terminos(
            restriccion[campo], lambda cable: posicion[cable], p)
        for campo in ("A", "B", "C")}
        for restriccion in restricciones]
    testigo_canon = [testigo[viejo] for viejo in orden]
    n_pub_in = len(publicas_indice)
    n_prv_in = n_fusionado - 1 - 1 - n_pub_in
    if n_prv_in < 0:
        raise ValueError("la descomposicion de cables es invalida")
    compuesta = {
        "p": p,
        "n_wires": n_fusionado,
        "n_pub_out": 1,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_constraints": len(restricciones_canon),
        "restricciones": restricciones_canon,
    }
    grados_entrada = {modulo: 0 for modulo in range(1, k + 1)}
    grados_salida = {modulo: 0 for modulo in range(1, k + 1)}
    fuentes = {}
    for origen, destino in pares:
        grados_entrada[destino[0]] += 1
        grados_salida[origen[0]] += 1
        fuentes[origen] = fuentes.get(origen, 0) + 1
    return {
        "p": p,
        "n_modulos": k,
        "n_aristas": len(pares),
        "n_wires_modulos": n_por_modulo,
        "n_wires_fusionado": n_fusionado,
        "n_wires": n_fusionado,
        "n_pub_out": 1,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_constraints": len(restricciones_canon),
        "n_mascaras": len(mascaras),
        "frontera": [[list(origen), list(destino)]
                     for origen, destino in pares],
        "aristas_frontera": [[list(origen), list(destino)]
                             for origen, destino in pares],
        "orden_topologico": orden_topologico,
        "grados_entrada": [grados_entrada[modulo]
                           for modulo in range(1, k + 1)],
        "grados_salida": [grados_salida[modulo]
                          for modulo in range(1, k + 1)],
        "fuentes_con_abanico": sorted(
            [list(origen) for origen, cuenta in fuentes.items()
             if cuenta > 1]),
        "mapa_fusion": [[modulo, cable, indice[(modulo, cable)]]
                        for modulo in range(1, k + 1)
                        for cable in range(n_por_modulo[modulo - 1])],
        "orden_canonico": orden,
        "cable_salida_fusionado": salida_indice,
        "cable_salida": 1,
        "publicas_fusionadas": publicas_indice,
        "publicas": list(range(2, 2 + n_pub_in)),
        "testigo": testigo_canon,
        "compuesta": compuesta,
    }


def v15_clasificar_dag(compuesta, testigo, p):
    valores, _ = v13_auditar_salida(
        compuesta, testigo, 1, compuesta["publicas"] if "publicas" in
        compuesta else list(range(2, 2 + compuesta["n_pub_in"])), p)
    if valores is None:
        return None, None
    return valores, ("vulnerable_forjable" if len(valores) > 1
                     else "seguro_unico")


def v15_verificar_dag_r1cs(entradas, fallos):
    etiqueta = "dag_r1cs"
    if not isinstance(entradas, list) or not entradas:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        modulos = entrada.get("modulos")
        if not isinstance(modulos, list) or len(modulos) < 2:
            fallos.append("%s: faltan modulos" % sub)
            continue
        p = entrada.get("p")
        if type(p) is not int or p < 3 or not es_primo(p):
            fallos.append("%s: primo invalido" % sub)
            continue
        if entrada.get("n_modulos") != len(modulos):
            fallos.append("%s: n_modulos no coincide" % sub)
        binarios = []
        testigos = []
        simbolos_por_modulo = []
        try:
            for modulo in modulos:
                binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
                binarios.append(binario)
                testigos.append(rb_parsear_wtns(
                    bytes.fromhex(modulo["wtns_hex"]))["witness"])
                simbolos_por_modulo.append(
                    rb_parsear_sym(modulo.get("sym")))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: los modulos no reparsean" % sub)
            continue
        if any(b["p"] != p for b in binarios):
            fallos.append("%s: el primo de un modulo no coincide" % sub)
            continue
        try:
            compuesto = v15_componer_dag(
                binarios, testigos, simbolos_por_modulo,
                entrada.get("enlaces"), entrada.get("salida"),
                entrada.get("publicas"))
        except (TypeError, ValueError, KeyError, IndexError) as error:
            fallos.append("%s: la composicion no recompone: %s" % (sub, error))
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        for campo in ("n_modulos", "n_aristas", "n_wires_modulos",
                      "n_wires_fusionado", "n_wires", "n_pub_out",
                      "n_pub_in", "n_prv_in", "n_constraints", "n_mascaras",
                      "frontera", "aristas_frontera", "orden_topologico",
                      "grados_entrada", "grados_salida",
                      "fuentes_con_abanico", "mapa_fusion", "orden_canonico",
                      "cable_salida_fusionado", "cable_salida",
                      "publicas_fusionadas", "publicas", "testigo"):
            if resultado.get(campo) != compuesto[campo]:
                fallos.append("%s: %s no recomputa" % (sub, campo))
        try:
            declarado = rb_parsear(bytes.fromhex(resultado.get("r1cs_hex")))
            wtns = rb_parsear_wtns(bytes.fromhex(resultado.get("wtns_hex")))
        except (TypeError, ValueError):
            fallos.append("%s: el compuesto no reparsea" % sub)
            continue
        if declarado["n_wires"] != compuesto["n_wires"]:
            fallos.append("%s: n_wires del .r1cs no coincide" % sub)
        if declarado["n_pub_in"] != compuesto["n_pub_in"]:
            fallos.append("%s: n_pub_in del .r1cs no coincide" % sub)
        if declarado["n_constraints"] != compuesto["n_constraints"]:
            fallos.append("%s: n_constraints del .r1cs no coincide" % sub)
        reconstruidas = [{
            campo: v14_norm_terminos(restriccion.get(campo) or [],
                                      lambda cable: cable, p)
            for campo in ("A", "B", "C")}
            for restriccion in declarado["restricciones"]]
        if reconstruidas != compuesto["compuesta"]["restricciones"]:
            fallos.append("%s: las restricciones fusionadas no recomputan"
                          % sub)
        if wtns["witness"] != compuesto["testigo"]:
            fallos.append("%s: el .wtns no coincide" % sub)
        sistema = [v11_restriccion_r1cs(r, declarado["n_wires"], p)
                   for r in declarado["restricciones"]]
        sistema.append(p_restar(p_variable(0, declarado["n_wires"]),
                                p_constante(1, declarado["n_wires"], p), p))
        if any(v11_evaluar(f, compuesto["testigo"], p) != 0 for f in sistema):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
        valores, clasificacion = v15_clasificar_dag(
            compuesto["compuesta"], compuesto["testigo"], p)
        if valores is None:
            fallos.append("%s: la salida no se puede eliminar" % sub)
        else:
            if resultado.get("valores_salida") != valores:
                fallos.append("%s: los valores de salida no coinciden" % sub)
            if resultado.get("num_valores_salida") != len(valores):
                fallos.append("%s: el numero de salidas no coincide" % sub)
            if resultado.get("clasificacion") != clasificacion:
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("num_testigos_forjados") != (
                    1 if clasificacion == "vulnerable_forjable" else 0):
                fallos.append("%s: el recuento de forjas no coincide" % sub)
        if resultado.get("clasificacion") == "vulnerable_forjable":
            if not isinstance(resultado.get("testigo_forjado"), list):
                fallos.append("%s: falta el testigo forjado" % sub)
            else:
                try:
                    forjado = rb_parsear_wtns(
                        bytes.fromhex(resultado.get("wtns_forjado_hex")))
                except (TypeError, ValueError):
                    fallos.append("%s: el .wtns forjado no reparsea" % sub)
                else:
                    wf = forjado["witness"]
                    if len(wf) != compuesto["n_wires"]:
                        fallos.append("%s: el testigo forjado no cubre los "
                                      "cables" % sub)
                    elif any(v11_evaluar(f, wf, p) != 0 for f in sistema):
                        fallos.append("%s: el testigo forjado no satisface el "
                                      ".r1cs" % sub)
                    elif any(wf[c] != compuesto["testigo"][c]
                             for c in compuesto["publicas"]):
                        fallos.append("%s: el testigo forjado cambia una "
                                      "entrada publica" % sub)
                    elif wf[1] == compuesto["testigo"][1]:
                        fallos.append("%s: el testigo forjado no cambia la "
                                      "salida" % sub)
        else:
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un caso seguro declara forja" % sub)
        # Diagnostico: culpables locales y corte minimo.
        diagnostico = entrada.get("diagnostico")
        if not isinstance(diagnostico, dict):
            fallos.append("%s: falta el diagnostico" % sub)
            continue
        culpables = []
        locales = []
        for indice_modulo, binario in enumerate(binarios, start=1):
            publicas_local = list(range(2, 2 + binario["n_pub_in"]))
            valores_local, _ = v13_auditar_salida(
                binario, testigos[indice_modulo - 1], 1, publicas_local, p)
            es_culpable = (valores_local is not None
                           and len(valores_local) > 1)
            if es_culpable:
                culpables.append(indice_modulo)
            locales.append({
                "modulo": indice_modulo,
                "valores_salida": valores_local,
                "clasificacion": ("vulnerable_forjable" if es_culpable
                                  else "seguro_unico"),
                "num_valores_salida": (None if valores_local is None
                                       else len(valores_local)),
                "num_testigos_forjados": 1 if es_culpable else 0,
            })
        if diagnostico.get("culpables") != culpables:
            fallos.append("%s: los culpables no recomputan" % sub)
        if diagnostico.get("num_culpables") != len(culpables):
            fallos.append("%s: el numero de culpables no coincide" % sub)
        declaradas = diagnostico.get("auditorias_locales")
        if not isinstance(declaradas, list) or len(declaradas) != len(locales):
            fallos.append("%s: las auditorias locales no coinciden" % sub)
        else:
            for declarada, local in zip(declaradas, locales):
                if not isinstance(declarada, dict):
                    fallos.append("%s: auditoria local invalida" % sub)
                    continue
                for campo in ("modulo", "valores_salida", "clasificacion",
                              "num_valores_salida",
                              "num_testigos_forjados"):
                    if declarada.get(campo) != local[campo]:
                        fallos.append("%s: la auditoria local %s no coincide"
                                      % (sub, campo))
        if diagnostico.get("clasificacion_sin_corte") != clasificacion:
            fallos.append("%s: la clasificacion sin corte no coincide" % sub)
        if diagnostico.get("valores_salida_sin_corte") != valores:
            fallos.append("%s: los valores sin corte no coinciden" % sub)
        probados = 0
        corte = None
        enmascarado = None
        if clasificacion == "seguro_unico":
            corte = []
            enmascarado = compuesto
        else:
            for tamano in range(1, len(culpables) + 1):
                encontrado = False
                for subconjunto in itertools.combinations(culpables, tamano):
                    mascaras = [(modulo, 1, testigos[modulo - 1][1])
                                for modulo in subconjunto]
                    try:
                        candidato = v15_componer_dag(
                            binarios, testigos, simbolos_por_modulo,
                            entrada.get("enlaces"), entrada.get("salida"),
                            entrada.get("publicas"), mascaras)
                    except (TypeError, ValueError, KeyError, IndexError):
                        continue
                    candidato_valores, candidato_clasificacion = (
                        v15_clasificar_dag(
                            candidato["compuesta"], candidato["testigo"], p))
                    probados += 1
                    if candidato_clasificacion == "seguro_unico":
                        corte = list(subconjunto)
                        enmascarado = candidato
                        encontrado = True
                        break
                if encontrado:
                    break
        if corte is None:
            enmascarados = list(culpables)
            estado = "sin_corte"
        else:
            enmascarados = [modulo for modulo in culpables
                            if modulo not in set(corte)]
            estado = "sellado" if corte else "seguro_sin_corte"
        if diagnostico.get("corte_minimo") != corte:
            fallos.append("%s: el corte minimo no recomputa" % sub)
        if diagnostico.get("corte_minimo_tamano") != (
                None if corte is None else len(corte)):
            fallos.append("%s: el tamano del corte no coincide" % sub)
        if diagnostico.get("enmascarados") != enmascarados:
            fallos.append("%s: los enmascarados no recomputan" % sub)
        if diagnostico.get("num_subconjuntos_probados") != probados:
            fallos.append("%s: el recuento de subconjuntos no coincide" % sub)
        if diagnostico.get("estado") != estado:
            fallos.append("%s: el estado no recomputa" % sub)
        if enmascarado is None:
            if diagnostico.get("clasificacion_enmascarada") is not None:
                fallos.append("%s: clasificacion enmascarada inesperada"
                              % sub)
            if diagnostico.get("valores_salida_enmascarada") is not None:
                fallos.append("%s: valores enmascarados inesperados" % sub)
            if diagnostico.get("resultado_enmascarado") is not None:
                fallos.append("%s: resultado enmascarado inesperado" % sub)
        else:
            valores_enf, _ = v15_clasificar_dag(
                enmascarado["compuesta"], enmascarado["testigo"], p)
            if diagnostico.get("clasificacion_enmascarada") != (
                    "seguro_unico"):
                fallos.append("%s: la clasificacion enmascarada no coincide"
                              % sub)
            if diagnostico.get("valores_salida_enmascarada") != valores_enf:
                fallos.append("%s: los valores enmascarados no coinciden"
                              % sub)
            resumen = diagnostico.get("resultado_enmascarado")
            if not isinstance(resumen, dict):
                fallos.append("%s: falta el resumen enmascarado" % sub)
            else:
                for campo, valor in (
                        ("n_wires", enmascarado["n_wires"]),
                        ("n_constraints", enmascarado["n_constraints"]),
                        ("n_mascaras", enmascarado["n_mascaras"]),
                        ("clasificacion", "seguro_unico"),
                        ("valores_salida", valores_enf)):
                    if resumen.get(campo) != valor:
                        fallos.append("%s: el resumen enmascarado %s no "
                                      "coincide" % (sub, campo))
        if diagnostico.get("verificado") is not True:
            fallos.append("%s: falta la marca del diagnostico" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if nombres != NOMBRES_DAG_R1CS:
        fallos.append("dag_r1cs: faltan o sobran casos")


def v16_rango_mod(filas, columnas, p):
    """Rango exacto de una matriz sobre ``F_p`` por eliminacion modular."""
    matriz = [[valor % p for valor in fila] for fila in filas]
    rango = 0
    for columna in range(columnas):
        pivote = None
        for fila in range(rango, len(matriz)):
            if matriz[fila][columna] % p:
                pivote = fila
                break
        if pivote is None:
            continue
        matriz[rango], matriz[pivote] = matriz[pivote], matriz[rango]
        inverso = inv_mod(matriz[rango][columna], p)
        matriz[rango] = [(valor * inverso) % p for valor in matriz[rango]]
        for fila in range(len(matriz)):
            if fila == rango:
                continue
            factor = matriz[fila][columna] % p
            if factor:
                matriz[fila] = [
                    (matriz[fila][j] - factor * matriz[rango][j]) % p
                    for j in range(columnas)]
        rango += 1
        if rango == len(matriz):
            break
    return rango


def v16_evaluar(f, punto, p):
    total = 0
    for monomio, coeficiente in f.items():
        termino = coeficiente % p
        for exponente, valor in zip(monomio, punto):
            if exponente:
                termino = (termino * pow(valor % p, exponente, p)) % p
        total = (total + termino) % p
    return total


def v16_verificar_energia_red(resultado, fallos):
    etiqueta = "energia_red"
    if not isinstance(resultado, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    p = resultado.get("p")
    if type(p) is not int or p < 3 or not es_primo(p):
        fallos.append("%s: primo invalido" % etiqueta)
        return
    red = resultado.get("red")
    if not isinstance(red, dict):
        fallos.append("%s: falta la red" % etiqueta)
        return
    R = red.get("resistencias")
    J = red.get("inyecciones")
    if (not isinstance(R, list) or len(R) != 3
            or not all(type(x) is int and 0 < x < p for x in R)):
        fallos.append("%s: resistencias invalidas" % etiqueta)
        return
    if (not isinstance(J, list) or len(J) != 3
            or not all(type(x) is int and 0 <= x < p for x in J)):
        fallos.append("%s: inyecciones invalidas" % etiqueta)
        return
    if sum(J) % p != 0:
        fallos.append("%s: las inyecciones no suman cero" % etiqueta)
    if red.get("nudos") != 3 or red.get("aristas") != 3:
        fallos.append("%s: topologia incorrecta" % etiqueta)
    if red.get("variables") != ["V_0", "V_1", "V_2", "I_0", "I_1", "I_2",
                                "P"]:
        fallos.append("%s: variables incorrectas" % etiqueta)

    # Las ecuaciones lineales (Ohm, KCL y gauge) deben tener rango 6 en las
    # seis incognitas (V, I): la red sellada tiene solucion unica.
    filas = [
        [1, -1, 0, -R[0], 0, 0],
        [0, 1, -1, 0, -R[1], 0],
        [-1, 0, 1, 0, 0, -R[2]],
        [0, 0, 0, 1, 0, -1],
        [0, 0, 0, -1, 1, 0],
        [0, 0, 0, 0, -1, 1],
        [1, 1, 1, 0, 0, 0],
    ]
    if v16_rango_mod(filas, 6, p) != 6:
        fallos.append("%s: la red sellada no es unica" % etiqueta)

    conservacion = resultado.get("conservacion")
    if not isinstance(conservacion, dict):
        fallos.append("%s: falta la conservacion" % etiqueta)
        return
    sellado = conservacion.get("sellado")
    sin_disipacion = conservacion.get("sin_disipacion")
    if not isinstance(sellado, dict) or not isinstance(sin_disipacion, dict):
        fallos.append("%s: faltan las ramas de conservacion" % etiqueta)
        return
    if sellado.get("dimension_krull") != 0:
        fallos.append("%s: la red sellada no es cero-dimensional"
                      % etiqueta)
    if sellado.get("cero_dim") is not True:
        fallos.append("%s: la red sellada no es cero-dimensional"
                      % etiqueta)
    if sellado.get("multiplicidad") != 1:
        fallos.append("%s: la red sellada no tiene multiplicidad 1"
                      % etiqueta)
    if sellado.get("tellegen_identico") is not True:
        fallos.append("%s: Tellegen no es identico en la red sellada"
                      % etiqueta)
    if sellado.get("conservacion_forzada") is not True:
        fallos.append("%s: la red sellada no fuerza la conservacion"
                      % etiqueta)

    testigo = sellado.get("testigo_fisico")
    if (not isinstance(testigo, list) or len(testigo) != 7
            or not all(type(x) is int and 0 <= x < p for x in testigo)):
        fallos.append("%s: testigo fisico invalido" % etiqueta)
        return
    V = testigo[0:3]
    I = testigo[3:6]
    P = testigo[6]
    if sellado.get("tensiones") != V or sellado.get("corrientes") != I:
        fallos.append("%s: tensiones o corrientes no coinciden" % etiqueta)
    if sellado.get("potencia_disipada") != P:
        fallos.append("%s: la potencia declarada no coincide" % etiqueta)
    # Ohm, KCL, gauge y Joule.
    for arista, (u, v) in enumerate([(0, 1), (1, 2), (2, 0)]):
        if (V[u] - V[v] - R[arista] * I[arista]) % p != 0:
            fallos.append("%s: Ohm no se satisface" % etiqueta)
    if (I[0] - I[2]) % p != J[0] % p:
        fallos.append("%s: KCL del nudo 0 no se satisface" % etiqueta)
    if (I[1] - I[0]) % p != J[1] % p:
        fallos.append("%s: KCL del nudo 1 no se satisface" % etiqueta)
    if (I[2] - I[1]) % p != J[2] % p:
        fallos.append("%s: KCL del nudo 2 no se satisface" % etiqueta)
    if sum(V) % p != 0:
        fallos.append("%s: el gauge no se satisface" % etiqueta)
    disipada = sum(R[i] * I[i] * I[i] for i in range(3)) % p
    if P != disipada:
        fallos.append("%s: Joule no se satisface" % etiqueta)
    inyectada = sum(V[i] * J[i] for i in range(3)) % p
    if inyectada != disipada:
        fallos.append("%s: la identidad de Tellegen no se satisface"
                      % etiqueta)
    if sellado.get("energia_determinada") is not True:
        fallos.append("%s: la energia sellada no esta determinada"
                      % etiqueta)

    if sin_disipacion.get("dimension_krull") != 1:
        fallos.append("%s: la red sin disipacion no tiene dimension 1"
                      % etiqueta)
    if sin_disipacion.get("energia_determinada") is not False:
        fallos.append("%s: la red sin disipacion declara energia unica"
                      % etiqueta)
    if sin_disipacion.get("tellegen_identico") is not True:
        fallos.append("%s: Tellegen no es identico sin disipacion"
                      % etiqueta)
    fantasma = sin_disipacion.get("energia_fantasma")
    testigo_fantasma = sin_disipacion.get("testigo_fantasma")
    if type(fantasma) is not int or fantasma % p == 0:
        fallos.append("%s: la energia fantasma es nula" % etiqueta)
        return
    if (not isinstance(testigo_fantasma, list)
            or len(testigo_fantasma) != 7):
        fallos.append("%s: testigo fantasma invalido" % etiqueta)
        return
    if testigo_fantasma[0:6] != testigo[0:6]:
        fallos.append("%s: el fantasma cambia el estado fisico" % etiqueta)
    if (testigo_fantasma[6] - P) % p != fantasma % p:
        fallos.append("%s: la energia fantasma no coincide" % etiqueta)
    if sin_disipacion.get("numero_testigos_fantasma") != 1:
        fallos.append("%s: recuento de fantasmas incorrecto" % etiqueta)

    trifasico = resultado.get("trifasico")
    if not isinstance(trifasico, dict):
        fallos.append("%s: falta el certificado trifasico" % etiqueta)
        return
    omega = trifasico.get("omega")
    if type(omega) is not int:
        fallos.append("%s: omega invalido" % etiqueta)
        return
    if pow(omega, 3, p) != 1 or omega % p == 1:
        fallos.append("%s: omega no es raiz cubica primitiva" % etiqueta)
    if (omega * omega + omega + 1) % p != 0:
        fallos.append("%s: no se anula 1+omega+omega^2" % etiqueta)
    corrientes = trifasico.get("corrientes_fase")
    if (not isinstance(corrientes, list) or len(corrientes) != 3
            or any(type(x) is not int for x in corrientes)):
        fallos.append("%s: corrientes de fase invalidas" % etiqueta)
        return
    if corrientes[1] % p != omega * corrientes[0] % p:
        fallos.append("%s: la fase b no rota la fase a" % etiqueta)
    if corrientes[2] % p != omega * omega * corrientes[0] % p:
        fallos.append("%s: la fase c no rota la fase a" % etiqueta)
    if sum(corrientes) % p != 0:
        fallos.append("%s: las corrientes no suman cero" % etiqueta)
    if sum(x * x for x in corrientes) % p != 0:
        fallos.append("%s: los cuadrados no suman cero" % etiqueta)
    if trifasico.get("simetria_z3") is not True:
        fallos.append("%s: la simetria Z/3Z no se certifica" % etiqueta)
    if trifasico.get("identidad_cubica") is not True:
        fallos.append("%s: la identidad cubica no se certifica" % etiqueta)

    colapso = resultado.get("colapso")
    if not isinstance(colapso, list) or len(colapso) != 2:
        fallos.append("%s: faltan los casos de colapso" % etiqueta)
        return
    vistos = set()
    for caso in colapso:
        if not isinstance(caso, dict):
            fallos.append("%s: caso de colapso invalido" % etiqueta)
            continue
        nombre = caso.get("nombre")
        if not isinstance(nombre, str) or nombre in vistos:
            fallos.append("%s: nombre de colapso invalido" % etiqueta)
            continue
        vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        R_c = caso.get("R")
        v_src = caso.get("v_src")
        P_c = caso.get("P")
        if (type(R_c) is not int or type(v_src) is not int
                or type(P_c) is not int):
            fallos.append("%s: parametros invalidos" % sub)
            continue
        if caso.get("discriminante") != (v_src * v_src - 4 * R_c * P_c) % p:
            fallos.append("%s: el discriminante no recomputa" % sub)
        raices = caso.get("raices")
        if not isinstance(raices, list) or not raices:
            fallos.append("%s: faltan raices" % sub)
            continue
        for raiz in raices:
            if not isinstance(raiz, dict):
                fallos.append("%s: raiz invalida" % sub)
                continue
            V_c = raiz.get("raiz")
            if type(V_c) is not int:
                fallos.append("%s: raiz no entera" % sub)
                continue
            if (V_c * V_c - v_src * V_c + R_c * P_c) % p != 0:
                fallos.append("%s: la raiz no anula la fibra" % sub)
            if raiz.get("multiplicidad_samuel") not in (1, 2):
                fallos.append("%s: multiplicidad invalida" % sub)
            familia = raiz.get("familia")
            fibra = raiz.get("fibra")
            if not isinstance(familia, dict) or not isinstance(fibra, dict):
                fallos.append("%s: falta la clasificacion diferencial"
                              % sub)
                continue
            if familia.get("etale") != (familia.get(
                    "dimension_nucleo_diferencial") == 0):
                fallos.append("%s: etale no coincide con el nucleo"
                              % sub)
            if familia.get("ramificado_vertical") != (familia.get(
                    "dimension_nucleo_diferencial") > 0):
                fallos.append("%s: ramificacion vertical incoherente"
                              % sub)
        if caso.get("regimen") == "colapso_critico":
            if caso.get("discriminante") != 0:
                fallos.append("%s: el colapso critico no tiene "
                              "discriminante nulo" % sub)
            if len(raices) != 1:
                fallos.append("%s: el colapso critico no tiene raiz doble"
                              % sub)
            else:
                raiz = raices[0]
                if raiz.get("multiplicidad_samuel") != 2:
                    fallos.append("%s: la multiplicidad no es 2" % sub)
                if raiz.get("ramificado_vertical") is not True:
                    fallos.append("%s: el colapso no es vertical" % sub)
                familia = raiz.get("familia") or {}
                if familia.get("dimension_nucleo_diferencial") != 1:
                    fallos.append("%s: el nucleo no es 1" % sub)
                if (2 * raiz.get("raiz", 0) - v_src) % p != 0:
                    fallos.append("%s: la raiz doble no es v_src/2" % sub)
        elif caso.get("regimen") == "normal":
            if caso.get("discriminante") == 0:
                fallos.append("%s: el regimen normal tiene discriminante "
                              "nulo" % sub)
            if len(raices) != 2:
                fallos.append("%s: el regimen normal no tiene dos raices"
                              % sub)
            else:
                suma = sum(raiz.get("raiz", 0) for raiz in raices) % p
                producto = 1
                for raiz in raices:
                    producto = (producto * raiz.get("raiz", 0)) % p
                if suma != v_src % p or producto != R_c * P_c % p:
                    fallos.append("%s: las raices no son las de la fibra"
                                  % sub)
                for raiz in raices:
                    if raiz.get("multiplicidad_samuel") != 1:
                        fallos.append("%s: una raiz simple no tiene "
                                      "multiplicidad 1" % sub)
                    if raiz.get("etale") is not True:
                        fallos.append("%s: una raiz simple no es etale"
                                      % sub)
        else:
            fallos.append("%s: regimen desconocido" % sub)
    if resultado.get("verificado") is not True:
        fallos.append("%s: falta la marca final" % etiqueta)


def v16_verificar_energia_r1cs(entradas, fallos):
    etiqueta = "energia_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        testigo = wtns["witness"]
        if binario["n_wires"] != 8:
            fallos.append("%s: el modulo no tiene 8 cables" % sub)
            continue
        cables = {}
        for simbolo in simbolos:
            cables[simbolo["nombre"]] = simbolo["wire"]
        requeridos = ("one", "P_load", "V_src", "V", "I", "I_sq",
                      "P_loss", "P_true")
        if any(nombre_cable not in cables for nombre_cable in requeridos):
            fallos.append("%s: faltan cables con nombre" % sub)
            continue
        sistema = [v11_restriccion_r1cs(r, binario["n_wires"], p)
                   for r in binario["restricciones"]]
        sistema.append(p_restar(p_variable(0, binario["n_wires"]),
                                p_constante(1, binario["n_wires"], p), p))
        if any(v11_evaluar(f, testigo, p) != 0 for f in sistema):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        c = {clave: testigo[cables[clave]] % p for clave in requeridos}
        residuos = {
            "joule": (c["P_loss"] - c["I"] * c["I"]) % p,
            "entrega": (c["P_true"] - c["V"] * c["I"]) % p,
            "medida": (c["I_sq"] - c["I"] * c["I"]) % p,
            "balance": (c["V_src"] * c["I"]
                        - (c["P_load"] + c["P_loss"])) % p,
        }
        if resultado.get("cables") != cables:
            fallos.append("%s: el mapa de cables no coincide" % sub)
        for clave, valor in residuos.items():
            declarado = (resultado.get("residuos") or {}).get(clave)
            if declarado != valor:
                fallos.append("%s: el residuo %s no coincide"
                              % (sub, clave))
        energia_original = all(valor == 0 for valor in residuos.values())
        if resultado.get("energia_original_valida") != energia_original:
            fallos.append("%s: la validez fisica no coincide" % sub)
        if resultado.get("witness_original") != testigo:
            fallos.append("%s: el testigo original no coincide" % sub)
        if resultado.get("n_wires") != binario["n_wires"]:
            fallos.append("%s: n_wires no coincide" % sub)
        if resultado.get("n_constraints") != binario["n_constraints"]:
            fallos.append("%s: n_constraints no coincide" % sub)

        sistema_sin_uno = [v11_restriccion_r1cs(r, binario["n_wires"], p)
                           for r in binario["restricciones"]]
        asignaciones = {0: 1}
        for cable_nombre in ("V_src", "V", "I"):
            asignaciones[cables[cable_nombre]] = c[cable_nombre]
        residual = list(sistema)
        actuales = list(range(binario["n_wires"]))
        for indice in sorted(asignaciones, reverse=True):
            posicion = actuales.index(indice)
            residual = p_sustituir(residual, posicion,
                                   asignaciones[indice], p)
            actuales.pop(posicion)
        residual = [f for f in residual if f]
        salida = cables["P_load"]
        valores = None
        if salida in actuales:
            posicion = actuales.index(salida)
            generador = p_generador_univariado(
                residual, len(actuales), posicion, p, 20000)
            if generador is not None:
                valores = v12_raices_fp(generador, p)
        if valores is None:
            fallos.append("%s: la potencia de carga no se elimina" % sub)
            continue
        if resultado.get("valores_salida") != valores:
            fallos.append("%s: los valores de salida no coinciden" % sub)
        if resultado.get("num_valores_salida") != len(valores):
            fallos.append("%s: el numero de salidas no coincide" % sub)
        if resultado.get("ambiguedad_de_salida") != (len(valores) > 1):
            fallos.append("%s: la ambiguedad no coincide" % sub)
        clasificacion = ("vulnerable_forjable" if len(valores) > 1
                         else "seguro_unico")
        if resultado.get("clasificacion") != clasificacion:
            fallos.append("%s: la clasificacion no coincide" % sub)
        if resultado.get("conservacion_energetica") != (
                clasificacion == "seguro_unico" and energia_original):
            fallos.append("%s: la conservacion declarada no coincide" % sub)
        if resultado.get("rc") != (2 if len(valores) > 1 else 0):
            fallos.append("%s: el RC declarado no coincide" % sub)
        if blindada:
            if clasificacion != "seguro_unico":
                fallos.append("%s: el modelo sellado no es unico" % sub)
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un modelo sellado declara forja" % sub)
            if resultado.get("energia_fantasma") is not False:
                fallos.append("%s: un modelo sellado declara fantasma"
                              % sub)
        else:
            if clasificacion != "vulnerable_forjable":
                fallos.append("%s: el modelo vulnerable no es forjable"
                              % sub)
            if resultado.get("num_testigos_forjados") != 1:
                fallos.append("%s: el recuento de forjas no coincide"
                              % sub)
            forjado = resultado.get("testigo_forjado")
            if not isinstance(forjado, list):
                fallos.append("%s: falta el testigo forjado" % sub)
                continue
            try:
                wf = rb_parsear_wtns(
                    bytes.fromhex(resultado.get("wtns_forjado_hex")))
            except (TypeError, ValueError):
                fallos.append("%s: el .wtns forjado no reparsea" % sub)
                continue
            if wf["witness"] != forjado:
                fallos.append("%s: el .wtns forjado no coincide" % sub)
            if len(forjado) != binario["n_wires"]:
                fallos.append("%s: el testigo forjado no cubre los cables"
                              % sub)
                continue
            if any(v11_evaluar(f, forjado, p) != 0
                   for f in sistema):
                fallos.append("%s: el testigo forjado no satisface el "
                              ".r1cs" % sub)
            publicas = [cables["V_src"], cables["V"], cables["I"]]
            if any(forjado[cable] != testigo[cable]
                   for cable in publicas):
                fallos.append("%s: el testigo forjado cambia una entrada "
                              "publica" % sub)
            if forjado[salida] == testigo[salida]:
                fallos.append("%s: el testigo forjado no cambia la salida"
                              % sub)
            cf = {clave: forjado[cables[clave]] % p for clave in requeridos}
            balance = (cf["V_src"] * cf["I"]
                       - (cf["P_load"] + cf["P_loss"])) % p
            if resultado.get("balance_fantasma") != balance:
                fallos.append("%s: el balance fantasma no coincide" % sub)
            if balance == 0:
                fallos.append("%s: el balance fantasma es nulo" % sub)
            if resultado.get("energia_fantasma") is not True:
                fallos.append("%s: no se declara energia fantasma" % sub)
        if resultado.get("forjado_satisface_r1cs") != (
                clasificacion == "vulnerable_forjable"):
            fallos.append("%s: la marca de forja no coincide" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if nombres != {"microred_energia_sellada_bn254",
                   "microred_energia_vulnerable_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


V17_ARISTAS_MALLA = ((0, 1), (1, 2), (2, 3), (3, 0), (0, 2))
V17_CICLOS_MALLA = ((0, 1, 2, 3), (4, 2, 3))
V17_RESISTENCIAS_MALLA = (1, 2, 3, 4, 5)
V17_INYECCIONES_MALLA = (6, -2, -1, -3)
V17_SILLA_NODO = {
    "silla_nodo_regular_bn254": (5, 1, 0, 4, 0, (1, 16)),
    "silla_nodo_reactivo_regular_bn254": (
        5, 3, 4, 1, 2,
        (14520659455743933151036798462006464613531189538466739841988689041051470434786,
         7367583416095342071209607283250810475017174861949294501709515145524338060834)),
    "silla_nodo_critico_bn254": (6, 1, 0, 9, 0, (9,)),
    "silla_nodo_reactivo_critico_bn254": (6, 1, 0, 8, 6, (10,)),
}


def v17_incidencia_malla():
    incidencia = [[0] * 5 for _ in range(4)]
    for arista, (u, v) in enumerate(V17_ARISTAS_MALLA):
        incidencia[u][arista] = 1
        incidencia[v][arista] = -1
    return incidencia


def v17_verificar_thomson_malla(resultado, fallos):
    etiqueta = "thomson_malla"
    if not isinstance(resultado, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    p = resultado.get("p")
    if type(p) is not int or p < 3 or not es_primo(p):
        fallos.append("%s: primo invalido" % etiqueta)
        return
    if p != R1CS_PRIMO_BN254:
        fallos.append("%s: el primo no es el de BN254" % etiqueta)
    malla = resultado.get("malla")
    if not isinstance(malla, dict):
        fallos.append("%s: falta la malla" % etiqueta)
        return
    if malla.get("nudos") != 4 or malla.get("aristas") != 5:
        fallos.append("%s: topologia incorrecta" % etiqueta)
    if malla.get("aristas_lista") != [list(a) for a in V17_ARISTAS_MALLA]:
        fallos.append("%s: aristas incorrectas" % etiqueta)
    if malla.get("ciclos") != [list(c) for c in V17_CICLOS_MALLA]:
        fallos.append("%s: ciclos incorrectos" % etiqueta)
    if malla.get("resistencias") != list(V17_RESISTENCIAS_MALLA):
        fallos.append("%s: resistencias incorrectas" % etiqueta)
    if malla.get("inyecciones") != [j % p for j in V17_INYECCIONES_MALLA]:
        fallos.append("%s: inyecciones incorrectas" % etiqueta)
    if malla.get("variables") != ["I_0", "I_1", "I_2", "I_3", "I_4", "P"]:
        fallos.append("%s: variables incorrectas" % etiqueta)
    incidencia = v17_incidencia_malla()
    if malla.get("incidencia") != incidencia:
        fallos.append("%s: la incidencia no recomputa" % etiqueta)
    if sum(malla.get("inyecciones") or []) % p != 0:
        fallos.append("%s: las inyecciones no suman cero" % etiqueta)

    thomson = resultado.get("thomson")
    if not isinstance(thomson, dict):
        fallos.append("%s: falta Thomson" % etiqueta)
        return
    corrientes = thomson.get("corrientes")
    tensiones = thomson.get("tensiones")
    if (not isinstance(corrientes, list) or len(corrientes) != 5
            or not all(type(x) is int and 0 <= x < p for x in corrientes)):
        fallos.append("%s: corrientes invalidas" % etiqueta)
        return
    if (not isinstance(tensiones, list) or len(tensiones) != 4
            or not all(type(x) is int and 0 <= x < p for x in tensiones)):
        fallos.append("%s: tensiones invalidas" % etiqueta)
        return
    J = [j % p for j in V17_INYECCIONES_MALLA]
    R = list(V17_RESISTENCIAS_MALLA)
    for nudo in range(4):
        residuo = sum(incidencia[nudo][e] * corrientes[e]
                      for e in range(5)) % p
        if residuo != J[nudo]:
            fallos.append("%s: KCL del nudo %d no se satisface"
                          % (etiqueta, nudo))
    for arista, (u, v) in enumerate(V17_ARISTAS_MALLA):
        if (tensiones[u] - tensiones[v]
                - R[arista] * corrientes[arista]) % p != 0:
            fallos.append("%s: Ohm no se satisface en la arista %d"
                          % (etiqueta, arista))
    potencia = sum(R[e] * corrientes[e] * corrientes[e]
                   for e in range(5)) % p
    if thomson.get("potencia_minima") != potencia:
        fallos.append("%s: la potencia minima no recomputa" % etiqueta)
    if thomson.get("testigo_optimo") != corrientes + [potencia]:
        fallos.append("%s: el testigo optimo no coincide" % etiqueta)
    Bt = [[incidencia[nudo][arista] for nudo in range(4)]
          for arista in range(5)]
    aumentada = [Bt[arista] + [2 * R[arista] * corrientes[arista]]
                 for arista in range(5)]
    rango_base = v16_rango_mod(Bt, 4, p)
    rango_aumentado = v16_rango_mod(aumentada, 5, p)
    if thomson.get("rango_incidencia") != rango_base:
        fallos.append("%s: el rango de incidencia no coincide" % etiqueta)
    if thomson.get("rango_incidencia_aumentada") != rango_aumentado:
        fallos.append("%s: el rango aumentado no coincide" % etiqueta)
    if rango_base != rango_aumentado:
        fallos.append("%s: el gradiente no vive en el espacio fila"
                      % etiqueta)
    if thomson.get("kkt_estacionario") is not True:
        fallos.append("%s: el optimo no es estacionario" % etiqueta)
    if thomson.get("thomson_kvl_identico") is not True:
        fallos.append("%s: Thomson no coincide con KVL" % etiqueta)
    if thomson.get("residuos_ciclo") != [[], []]:
        fallos.append("%s: los residuos de ciclo no se anulan" % etiqueta)

    conservacion = resultado.get("conservacion")
    if not isinstance(conservacion, dict):
        fallos.append("%s: falta la conservacion" % etiqueta)
        return
    sellado = conservacion.get("sellado")
    sin_kvl = conservacion.get("sin_kvl")
    if not isinstance(sellado, dict) or not isinstance(sin_kvl, dict):
        fallos.append("%s: faltan las ramas de conservacion" % etiqueta)
        return
    if sellado.get("dimension_krull") != 0:
        fallos.append("%s: la malla sellada no es cero-dimensional"
                      % etiqueta)
    if sellado.get("cero_dim") is not True:
        fallos.append("%s: la malla sellada no es cero-dimensional"
                      % etiqueta)
    if sellado.get("multiplicidad") != 1:
        fallos.append("%s: la malla sellada no tiene multiplicidad 1"
                      % etiqueta)
    if sellado.get("tellegen_kvl") is not True:
        fallos.append("%s: Tellegen no es identico en la malla sellada"
                      % etiqueta)
    if sellado.get("corrientes") != corrientes:
        fallos.append("%s: las corrientes selladas no coinciden" % etiqueta)
    if sellado.get("potencia_minima") != potencia:
        fallos.append("%s: la potencia sellada no coincide" % etiqueta)
    if sellado.get("numero_corrientes_circulantes") != 0:
        fallos.append("%s: la malla sellada admite circulantes" % etiqueta)

    if sin_kvl.get("dimension_krull") != 2:
        fallos.append("%s: la malla sin KVL no tiene dimension 2" % etiqueta)
    if sin_kvl.get("dimension_circulante") != sin_kvl.get("dimension_krull"):
        fallos.append("%s: la dimension circulante no coincide" % etiqueta)
    if sin_kvl.get("cero_dim") is not False:
        fallos.append("%s: la malla sin KVL se declara cero-dimensional"
                      % etiqueta)
    if sin_kvl.get("multiplicidad") != 2:
        fallos.append("%s: la malla sin KVL no tiene multiplicidad 2"
                      % etiqueta)
    if sin_kvl.get("testigo_fisico") != corrientes + [potencia]:
        fallos.append("%s: el testigo fisico no coincide" % etiqueta)
    ciclos = sin_kvl.get("corrientes_circulantes")
    if (not isinstance(ciclos, list) or len(ciclos) != 2
            or sin_kvl.get("numero_corrientes_circulantes") != 2):
        fallos.append("%s: faltan las corrientes circulantes" % etiqueta)
        return
    for posicion, ciclo in enumerate(ciclos):
        if not isinstance(ciclo, dict):
            fallos.append("%s: corriente circulante invalida" % etiqueta)
            continue
        esperado = list(V17_CICLOS_MALLA[posicion])
        if ciclo.get("ciclo") != esperado:
            fallos.append("%s: ciclo circulante incorrecto" % etiqueta)
            continue
        delta = ciclo.get("delta")
        if (not isinstance(delta, list) or len(delta) != 5
                or not all(type(x) is int and 0 <= x < p for x in delta)):
            fallos.append("%s: delta invalido" % etiqueta)
            continue
        if any(sum(incidencia[nudo][e] * delta[e] for e in range(5)) % p
               for nudo in range(4)):
            fallos.append("%s: delta no respeta KCL" % etiqueta)
        if not any(valor % p for valor in delta):
            fallos.append("%s: delta es nulo" % etiqueta)
        nuevas = [(corrientes[e] + delta[e]) % p for e in range(5)]
        potencia_fantasma = sum(R[e] * nuevas[e] * nuevas[e]
                                for e in range(5)) % p
        if ciclo.get("testigo_fantasma") != nuevas + [potencia_fantasma]:
            fallos.append("%s: el testigo fantasma no recomputa" % etiqueta)
        if ciclo.get("potencia_fantasma") != potencia_fantasma:
            fallos.append("%s: la potencia fantasma no recomputa" % etiqueta)
        derivada = (2 * sum(R[e] * corrientes[e] * delta[e]
                            for e in range(5))) % p
        if ciclo.get("derivada_primera") != derivada:
            fallos.append("%s: la derivada primera no recomputa" % etiqueta)
        if derivada != 0:
            fallos.append("%s: el optimo no anula la derivada primera"
                          % etiqueta)
        derivada_fantasma = (2 * sum(R[e] * nuevas[e] * delta[e]
                                     for e in range(5))) % p
        if ciclo.get("derivada_en_fantasma") != derivada_fantasma:
            fallos.append("%s: la derivada fantasma no recomputa" % etiqueta)
        extra = sum(R[e] * delta[e] * delta[e] for e in range(5)) % p
        if ciclo.get("disipacion_extra") != extra:
            fallos.append("%s: la disipacion extra no recomputa" % etiqueta)
        if extra == 0:
            fallos.append("%s: la disipacion extra es nula" % etiqueta)

    silla = resultado.get("silla_nodo")
    if not isinstance(silla, list):
        fallos.append("%s: falta la silla-nodo" % etiqueta)
        return
    vistos = set()
    for caso in silla:
        if not isinstance(caso, dict):
            fallos.append("%s: caso de silla-nodo invalido" % etiqueta)
            continue
        nombre = caso.get("nombre")
        if nombre not in V17_SILLA_NODO or nombre in vistos:
            fallos.append("%s: nombre de silla-nodo invalido" % etiqueta)
            continue
        vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        v_src, R_c, X_c, P_c, Q_c, raices_esperadas = V17_SILLA_NODO[nombre]
        for campo, valor in (("v_src", v_src), ("R", R_c), ("X", X_c),
                             ("P", P_c), ("Q", Q_c)):
            if caso.get(campo) != valor % p:
                fallos.append("%s: el parametro %s no coincide"
                              % (sub, campo))
        b = (v_src * v_src - 2 * (R_c * P_c + X_c * Q_c)) % p
        c = ((R_c * R_c + X_c * X_c) * (P_c * P_c + Q_c * Q_c)) % p
        discriminante = (b * b - 4 * c) % p
        if caso.get("b") != b or caso.get("c") != c:
            fallos.append("%s: los coeficientes de la fibra no coinciden"
                          % sub)
        if caso.get("discriminante") != discriminante:
            fallos.append("%s: el discriminante no recomputa" % sub)
        regimen = "regular" if discriminante else "silla_nodo"
        if caso.get("regimen") != regimen:
            fallos.append("%s: el regimen no coincide" % sub)
        raices = caso.get("raices")
        if (not isinstance(raices, list)
                or len(raices) != len(raices_esperadas)):
            fallos.append("%s: el numero de raices no coincide" % sub)
            continue
        for posicion, raiz in enumerate(raices):
            if not isinstance(raiz, dict):
                fallos.append("%s: raiz invalida" % sub)
                continue
            V_r = raiz.get("raiz")
            if type(V_r) is not int or V_r % p != raices_esperadas[posicion]:
                fallos.append("%s: la raiz no coincide" % sub)
                continue
            if (V_r * V_r - b * V_r + c) % p != 0:
                fallos.append("%s: la raiz no anula la fibra" % sub)
            familia = raiz.get("familia")
            fibra = raiz.get("fibra")
            if not isinstance(familia, dict) or not isinstance(fibra, dict):
                fallos.append("%s: falta la clasificacion de la raiz" % sub)
                continue
            if familia.get("etale") != (familia.get(
                    "dimension_nucleo_diferencial") == 0):
                fallos.append("%s: etale no coincide con el nucleo" % sub)
            if familia.get("ramificado_vertical") != (familia.get(
                    "dimension_nucleo_diferencial") > 0):
                fallos.append("%s: ramificacion vertical incoherente" % sub)
            if fibra.get("multiplicidad_samuel") != raiz.get(
                    "multiplicidad_samuel"):
                fallos.append("%s: la multiplicidad de la fibra no coincide"
                              % sub)
            if regimen == "regular":
                if (raiz.get("multiplicidad_samuel") != 1
                        or raiz.get("etale") is not True
                        or raiz.get("ramificado_vertical") is not False):
                    fallos.append("%s: una raiz regular no es simple" % sub)
                if fibra.get("num_ramas") != 1:
                    fallos.append("%s: una raiz regular no tiene una rama"
                                  % sub)
            else:
                if (raiz.get("multiplicidad_samuel") != 2
                        or raiz.get("etale") is not False
                        or raiz.get("ramificado_vertical") is not True):
                    fallos.append("%s: la silla-nodo no es doble" % sub)
                if familia.get("dimension_nucleo_diferencial") != 1:
                    fallos.append("%s: el nucleo de la silla-nodo no es 1"
                                  % sub)
                if (2 * V_r - b) % p != 0:
                    fallos.append("%s: la raiz doble no es b/2" % sub)
    if vistos != set(V17_SILLA_NODO):
        fallos.append("%s: faltan o sobran casos de silla-nodo" % etiqueta)
    if resultado.get("verificado") is not True:
        fallos.append("%s: falta la marca final" % etiqueta)


def v17_forma_ciclo(cables, ciclo, n_wires, p):
    forma = {}
    for arista in ciclo:
        forma = p_sumar(
            forma,
            p_escala(p_variable(cables["I_%d" % arista], n_wires),
                     V17_RESISTENCIAS_MALLA[arista], p), p)
    return forma


def v17_verificar_flujo_malla(entradas, fallos):
    etiqueta = "flujo_malla"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        if blindada != (nombre == "malla_thomson_sellada_bn254"):
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        n_wires = binario["n_wires"]
        if n_wires != 12:
            fallos.append("%s: el modulo no tiene 12 cables" % sub)
            continue
        testigo = wtns["witness"]
        if len(testigo) != n_wires:
            fallos.append("%s: el testigo no cubre los cables" % sub)
            continue
        cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
        esperados = (["one", "P"] + ["I_%d" % e for e in range(5)]
                     + ["S_%d" % e for e in range(5)])
        if sorted(cables) != sorted(esperados):
            fallos.append("%s: faltan cables con nombre" % sub)
            continue
        if resultado.get("cables") != cables:
            fallos.append("%s: el mapa de cables no coincide" % sub)
        if resultado.get("nombres") != esperados:
            fallos.append("%s: los nombres declarados no coinciden" % sub)
        if resultado.get("n_wires") != n_wires:
            fallos.append("%s: n_wires no coincide" % sub)
        if resultado.get("n_constraints") != binario["n_constraints"]:
            fallos.append("%s: n_constraints no coincide" % sub)

        sistema = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
        sistema.append(p_restar(p_variable(0, n_wires),
                                p_constante(1, n_wires, p), p))
        if any(v11_evaluar(f, testigo, p) != 0 for f in sistema):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        I = [testigo[cables["I_%d" % e]] % p for e in range(5)]
        S = [testigo[cables["S_%d" % e]] % p for e in range(5)]
        P = testigo[cables["P"]] % p
        incidencia = v17_incidencia_malla()
        J = [j % p for j in V17_INYECCIONES_MALLA]
        kcl = [sum(incidencia[nudo][e] * I[e] for e in range(5)) % p
               - J[nudo] for nudo in range(4)]
        kcl = [valor % p for valor in kcl]
        joule = (P - sum(V17_RESISTENCIAS_MALLA[e] * S[e]
                         for e in range(5))) % p
        kvl = [sum(V17_RESISTENCIAS_MALLA[e] * I[e]
                   for e in ciclo) % p for ciclo in V17_CICLOS_MALLA]
        cuadrados = all(S[e] == I[e] * I[e] % p for e in range(5))
        potencia_fisica = sum(V17_RESISTENCIAS_MALLA[e] * I[e] * I[e]
                              for e in range(5)) % p
        residuos = resultado.get("residuos")
        if not isinstance(residuos, dict):
            fallos.append("%s: faltan los residuos" % sub)
            continue
        if residuos.get("kcl") != kcl:
            fallos.append("%s: los residuos de KCL no coinciden" % sub)
        if residuos.get("joule") != joule:
            fallos.append("%s: el residuo de Joule no coincide" % sub)
        if residuos.get("kvl") != kvl:
            fallos.append("%s: los residuos de KVL no coinciden" % sub)
        if residuos.get("potencia") != P:
            fallos.append("%s: la potencia declarada no coincide" % sub)
        if residuos.get("potencia_fisica") != potencia_fisica:
            fallos.append("%s: la potencia fisica no coincide" % sub)
        if residuos.get("cuadrados_validos") != cuadrados:
            fallos.append("%s: la validez de los cuadrados no coincide"
                          % sub)
        if resultado.get("corrientes_originales") != I:
            fallos.append("%s: las corrientes originales no coinciden" % sub)
        if resultado.get("potencia_original") != P:
            fallos.append("%s: la potencia original no coincide" % sub)
        valido = all(valor == 0 for valor in kcl) and joule == 0 and cuadrados
        if resultado.get("flujo_original_valido") != valido:
            fallos.append("%s: la validez fisica no coincide" % sub)

        generadores = [f for f in sistema if f]
        G = p_buchberger(generadores, p, 20000)
        selladas = []
        formas = resultado.get("formas_ciclo")
        if not isinstance(formas, list) or len(formas) != 2:
            fallos.append("%s: faltan las formas de ciclo" % sub)
            continue
        for posicion, ciclo in enumerate(V17_CICLOS_MALLA):
            forma = v17_forma_ciclo(cables, ciclo, n_wires, p)
            resto = p_dividir(forma, G, p)[1]
            selladas.append(not resto)
            registro = formas[posicion]
            if not isinstance(registro, dict):
                fallos.append("%s: forma de ciclo invalida" % sub)
                continue
            if registro.get("ciclo") != list(ciclo):
                fallos.append("%s: el ciclo declarado no coincide" % sub)
            if registro.get("kvl_sellada") != (not resto):
                fallos.append("%s: la KVL declarada no coincide" % sub)
            if not resto:
                if registro.get("forma_normal") != []:
                    fallos.append("%s: la forma normal no se anula" % sub)
            elif not registro.get("forma_normal"):
                fallos.append("%s: la forma normal no es positiva" % sub)
        kvl_sellada = all(selladas)
        if resultado.get("kvl_sellada") != kvl_sellada:
            fallos.append("%s: el sellado de KVL no coincide" % sub)
        dimension = p_dimension_krull(G, n_wires, p)
        if resultado.get("dimension_krull") != dimension:
            fallos.append("%s: la dimension de Krull no coincide" % sub)
        multiplicidad = 1 if kvl_sellada else 4
        if resultado.get("multiplicidad") != multiplicidad:
            fallos.append("%s: la multiplicidad no coincide" % sub)
        if binario["n_constraints"] != (12 if kvl_sellada else 10):
            fallos.append("%s: el numero de restricciones no coincide" % sub)

        clasificacion = ("seguro_unico" if kvl_sellada
                         else "vulnerable_forjable")
        if resultado.get("clasificacion") != clasificacion:
            fallos.append("%s: la clasificacion no coincide" % sub)
        if resultado.get("rc") != (0 if kvl_sellada else 2):
            fallos.append("%s: el RC declarado no coincide" % sub)
        if resultado.get("ambiguedad_de_salida") != (not kvl_sellada):
            fallos.append("%s: la ambiguedad no coincide" % sub)
        if kvl_sellada:
            if resultado.get("valores_salida") != [P]:
                fallos.append("%s: los valores de salida no coinciden" % sub)
            if resultado.get("num_valores_salida") != 1:
                fallos.append("%s: el numero de salidas no coincide" % sub)
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un modelo sellado declara forja" % sub)
            if resultado.get("num_testigos_forjados") != 0:
                fallos.append("%s: el recuento de forjas no es cero" % sub)
            if resultado.get("hay_corriente_circulante") is not False:
                fallos.append("%s: un modelo sellado declara circulante"
                              % sub)
        else:
            if resultado.get("valores_salida") is not None:
                fallos.append("%s: un modelo forjable declara salida unica"
                              % sub)
            if resultado.get("num_valores_salida") != p:
                fallos.append("%s: el numero de salidas no coincide" % sub)
            if resultado.get("num_testigos_forjados") != 1:
                fallos.append("%s: el recuento de forjas no coincide" % sub)
            if resultado.get("hay_corriente_circulante") is not True:
                fallos.append("%s: no se declara corriente circulante" % sub)
            forjado = resultado.get("testigo_forjado")
            if not isinstance(forjado, list) or len(forjado) != n_wires:
                fallos.append("%s: falta el testigo forjado" % sub)
                continue
            try:
                wf = rb_parsear_wtns(
                    bytes.fromhex(resultado.get("wtns_forjado_hex")))
            except (TypeError, ValueError):
                fallos.append("%s: el .wtns forjado no reparsea" % sub)
                continue
            if wf["witness"] != forjado:
                fallos.append("%s: el .wtns forjado no coincide" % sub)
            if any(v11_evaluar(f, forjado, p) != 0 for f in sistema):
                fallos.append("%s: el testigo forjado no satisface el "
                              ".r1cs" % sub)
            if resultado.get("forjado_satisface_r1cs") is not True:
                fallos.append("%s: la marca de forja no coincide" % sub)
            if resultado.get("forjado_reparsea") is not True:
                fallos.append("%s: la marca de reparseo no coincide" % sub)
            If = [forjado[cables["I_%d" % e]] % p for e in range(5)]
            Sf = [forjado[cables["S_%d" % e]] % p for e in range(5)]
            Pf = forjado[cables["P"]] % p
            delta = [(If[e] - I[e]) % p for e in range(5)]
            if resultado.get("corriente_forjada") != If:
                fallos.append("%s: las corrientes forjadas no coinciden"
                              % sub)
            if resultado.get("potencia_forjada") != Pf:
                fallos.append("%s: la potencia forjada no coincide" % sub)
            circulante = resultado.get("corriente_circulante")
            if not isinstance(circulante, dict):
                fallos.append("%s: falta el certificado circulante" % sub)
                continue
            if circulante.get("delta") != delta:
                fallos.append("%s: el delta circulante no coincide" % sub)
            if circulante.get("no_nulo") is not True or not any(delta):
                fallos.append("%s: el delta circulante es nulo" % sub)
            if circulante.get("kcl") != [0, 0, 0, 0]:
                fallos.append("%s: el delta no respeta KCL" % sub)
            extra = (Pf - P) % p
            if resultado.get("disipacion_extra") != extra:
                fallos.append("%s: la disipacion extra no coincide" % sub)
            esperado_extra = sum(V17_RESISTENCIAS_MALLA[e] * delta[e] * delta[e]
                                 for e in range(5)) % p
            if extra != esperado_extra:
                fallos.append("%s: la disipacion extra no es cuadratica"
                              % sub)
            if extra == 0:
                fallos.append("%s: la disipacion extra es nula" % sub)
            if not all(Sf[e] == If[e] * If[e] % p for e in range(5)):
                fallos.append("%s: los cuadrados forjados no coinciden"
                              % sub)
            if Pf != sum(V17_RESISTENCIAS_MALLA[e] * Sf[e]
                         for e in range(5)) % p:
                fallos.append("%s: la potencia forjada no cierra Joule"
                              % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if nombres != {"malla_thomson_sellada_bn254",
                   "malla_thomson_sin_kvl_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


V18_NOMBRES_ESTRELLA = (
    "estrella_triangulo_sellada_bn254",
    "estrella_triangulo_suma_forjable_bn254",
)
V18_VARIABLES_KENNELLY = (
    "R_ab", "R_bc", "R_ca", "R_a", "R_b", "R_c",
)
V18_TERMINOS_KENNELLY = (
    (0, 0, 1, 0, 1, 0),
    (0, 1, 0, 1, 0, 0),
    (1, 0, 0, 0, 0, 1),
)
V18_CABLES_ESTRELLA = (
    "one", "P", "g_ab", "g_bc", "g_ca",
    "D_ab", "D_bc", "D_ca", "inv_ab",
)
V18_COEFICIENTES_POTENCIA = (121, 100, 441)


def v18_entero(valor, p):
    """Inmersion exacta de una fraccion en ``F_p``."""
    valor = Fraction(valor)
    return (valor.numerator % p
            * pow(valor.denominator % p, p - 2, p)) % p


def v18_fraccion(datos, etiqueta, fallos):
    if (not isinstance(datos, list) or len(datos) != 2
            or any(type(x) is not int or isinstance(x, bool) for x in datos)
            or datos[1] == 0):
        fallos.append("%s: fraccion invalida" % etiqueta)
        return None
    return Fraction(datos[0], datos[1])


def v18_matriz_fracciones(datos, etiqueta, fallos):
    if not isinstance(datos, list) or len(datos) != 3:
        fallos.append("%s: matriz invalida" % etiqueta)
        return None
    matriz = []
    for fila in datos:
        if not isinstance(fila, list) or len(fila) != 3:
            fallos.append("%s: matriz invalida" % etiqueta)
            return None
        valores = [v18_fraccion(x, etiqueta, fallos) for x in fila]
        if any(valor is None for valor in valores):
            return None
        matriz.append(valores)
    return matriz


def v18_polinomio_producto(i, j, n):
    monomio = [0] * n
    monomio[i] += 1
    monomio[j] += 1
    return {tuple(monomio): 1}


def v18_generadores_kennelly(p):
    n = 6
    T = p_sumar(
        p_sumar(v18_polinomio_producto(3, 4, n),
                v18_polinomio_producto(4, 5, n), p),
        v18_polinomio_producto(5, 3, n), p)
    crudos = [
        p_restar(v18_polinomio_producto(5, 0, n), T, p),
        p_restar(v18_polinomio_producto(3, 1, n), T, p),
        p_restar(v18_polinomio_producto(4, 2, n), T, p),
    ]
    return [p_normalizar(f, p) for f in crudos]


def v18_matrizes_laplaciano(p):
    n = 6

    def lineal(i, j):
        return p_normalizar(
            p_sumar(p_variable(i, n), p_variable(j, n), p), p)

    def negativo(i):
        return p_escala(p_variable(i, n), -1, p)

    M = [[lineal(4, 5), negativo(5), negativo(4)],
         [negativo(5), lineal(3, 5), negativo(3)],
         [negativo(4), negativo(3), lineal(3, 4)]]
    N00 = p_sumar(v18_polinomio_producto(1, 2, n),
                  v18_polinomio_producto(1, 0, n), p)
    N01 = p_escala(v18_polinomio_producto(1, 2, n), -1, p)
    N02 = p_escala(v18_polinomio_producto(0, 1, n), -1, p)
    N11 = p_sumar(v18_polinomio_producto(2, 1, n),
                  v18_polinomio_producto(2, 0, n), p)
    N12 = p_escala(v18_polinomio_producto(0, 2, n), -1, p)
    N22 = p_sumar(v18_polinomio_producto(0, 1, n),
                  v18_polinomio_producto(0, 2, n), p)
    N = [[p_normalizar(N00, p), p_normalizar(N01, p),
          p_normalizar(N02, p)],
         [p_normalizar(N01, p), p_normalizar(N11, p),
          p_normalizar(N12, p)],
         [p_normalizar(N02, p), p_normalizar(N12, p),
          p_normalizar(N22, p)]]
    return M, N


def v18_verificar_kron_kennelly(resultado, fallos):
    etiqueta = "kron_kennelly"
    if not isinstance(resultado, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    p = resultado.get("p")
    if type(p) is not int or p < 3 or not es_primo(p):
        fallos.append("%s: primo invalido" % etiqueta)
        return
    if p != R1CS_PRIMO_BN254:
        fallos.append("%s: el primo no es el de BN254" % etiqueta)
    if resultado.get("variables") != list(V18_VARIABLES_KENNELLY):
        fallos.append("%s: variables incorrectas" % etiqueta)
    kennelly = resultado.get("kennelly")
    if not isinstance(kennelly, dict):
        fallos.append("%s: falta el ideal de Kennelly" % etiqueta)
        return
    try:
        declarados = [n_deserializar_polinomio(f, p)
                      for f in kennelly["generadores"]]
        base_declarada = [n_deserializar_polinomio(f, p)
                          for f in kennelly["base_groebner"]]
    except (KeyError, TypeError, ValueError):
        fallos.append("%s: los polinomios no reparsean" % etiqueta)
        return
    generadores = v18_generadores_kennelly(p)
    if declarados != generadores:
        fallos.append("%s: los generadores no recomputan" % etiqueta)
    base = p_buchberger(generadores, p, 20000)
    if base_declarada != base:
        fallos.append("%s: la base de Groebner no recomputa" % etiqueta)
    if kennelly.get("es_groebner") != p_es_groebner(base, p):
        fallos.append("%s: la marca de Groebner no coincide" % etiqueta)
    if kennelly.get("tamano_base") != len(base):
        fallos.append("%s: el tamano de la base no coincide" % etiqueta)
    principales = [p_termino_principal(g)[0] for g in base]
    if kennelly.get("terminos_principales") != [list(m)
                                                for m in principales]:
        fallos.append("%s: los terminos principales no coinciden"
                      % etiqueta)
    if tuple(tuple(m) for m in principales) != V18_TERMINOS_KENNELLY:
        fallos.append("%s: la base no tiene los terminos esperados"
                      % etiqueta)
    coprimos = True
    for i in range(len(principales)):
        for j in range(i + 1, len(principales)):
            if not p_coprimos(principales[i], principales[j]):
                coprimos = False
    if kennelly.get("pares_coprimos") != coprimos:
        fallos.append("%s: la coprimalidad no coincide" % etiqueta)

    laplacianos = resultado.get("laplacianos")
    if not isinstance(laplacianos, dict):
        fallos.append("%s: faltan los laplacianos" % etiqueta)
        return
    M, N = v18_matrizes_laplaciano(p)
    T = p_sumar(
        p_sumar(v18_polinomio_producto(3, 4, 6),
                v18_polinomio_producto(4, 5, 6), p),
        v18_polinomio_producto(5, 3, 6), p)
    D = v18_polinomio_producto(0, 1, 6)
    D = p_multiplicar(D, p_variable(2, 6), p)
    entradas = laplacianos.get("entradas")
    if not isinstance(entradas, list) or len(entradas) != 9:
        fallos.append("%s: faltan las nueve entradas" % etiqueta)
        return
    posicion = 0
    todas = True
    for i in range(3):
        for j in range(3):
            residuo = p_normalizar(
                p_restar(p_multiplicar(T, N[i][j], p),
                         p_multiplicar(D, M[i][j], p), p), p)
            resto = p_dividir(residuo, base, p)[1]
            registro = entradas[posicion]
            posicion += 1
            if not isinstance(registro, dict):
                fallos.append("%s: entrada de laplaciano invalida"
                              % etiqueta)
                continue
            if (registro.get("i"), registro.get("j")) != (i, j):
                fallos.append("%s: indices de laplaciano incorrectos"
                              % etiqueta)
            if registro.get("residuo") != p_serializar_polinomio(resto):
                fallos.append("%s: el residuo %d,%d no coincide"
                              % (etiqueta, i, j))
            if registro.get("anula") != (not resto):
                fallos.append("%s: la anulacion %d,%d no coincide"
                              % (etiqueta, i, j))
            if resto:
                todas = False
    if laplacianos.get("todas_anulan") != todas:
        fallos.append("%s: la marca global no coincide" % etiqueta)
    V = (21, 10, 0)
    Q_D = {}
    Q_Y = {}
    for i in range(3):
        for j in range(3):
            factor = V[i] * V[j]
            if factor:
                Q_D = p_sumar(Q_D, p_escala(
                    N[i][j], v18_entero(factor, p), p), p)
                Q_Y = p_sumar(Q_Y, p_escala(
                    M[i][j], v18_entero(factor, p), p), p)
    potencia = p_normalizar(
        p_restar(p_multiplicar(T, Q_D, p),
                 p_multiplicar(D, Q_Y, p), p), p)
    resto_potencia = p_dividir(potencia, base, p)[1]
    if laplacianos.get("residuo_potencia") != p_serializar_polinomio(
            resto_potencia):
        fallos.append("%s: el residuo de potencia no coincide" % etiqueta)
    if laplacianos.get("potencia_anula") != (not resto_potencia):
        fallos.append("%s: la potencia no se anula como se declara"
                      % etiqueta)

    canonico = resultado.get("canonico")
    if not isinstance(canonico, dict):
        fallos.append("%s: falta la instancia canonica" % etiqueta)
        return
    triangulo = [v18_fraccion(x, etiqueta, fallos)
                 for x in canonico.get("triangulo", [])]
    estrella = [v18_fraccion(x, etiqueta, fallos)
                for x in canonico.get("estrella", [])]
    if any(x is None for x in triangulo + estrella) or len(triangulo) != 3 \
            or len(estrella) != 3:
        fallos.append("%s: la instancia canonica no reparsea" % etiqueta)
        return
    if tuple(triangulo) != (Fraction(3), Fraction(6), Fraction(9)):
        fallos.append("%s: el triangulo canonico no coincide" % etiqueta)
    if tuple(estrella) != (Fraction(3, 2), Fraction(1), Fraction(3)):
        fallos.append("%s: la estrella canonica no coincide" % etiqueta)
    S = canonico.get("S")
    if S != sum(triangulo):
        fallos.append("%s: la suma S no coincide" % etiqueta)
    T_canonico = (estrella[0] * estrella[1] + estrella[1] * estrella[2]
                  + estrella[2] * estrella[0])
    if canonico.get("T") != T_canonico:
        fallos.append("%s: T no coincide" % etiqueta)
    D_canonico = triangulo[0] * triangulo[1] * triangulo[2]
    if D_canonico == 0:
        fallos.append("%s: el triangulo es degenerado" % etiqueta)
        return
    M_val = [[estrella[1] + estrella[2], -estrella[2], -estrella[1]],
             [-estrella[2], estrella[0] + estrella[2], -estrella[0]],
             [-estrella[1], -estrella[0], estrella[0] + estrella[1]]]
    N_val = [[triangulo[1] * (triangulo[2] + triangulo[0]),
              -triangulo[1] * triangulo[2],
              -triangulo[0] * triangulo[1]],
             [-triangulo[1] * triangulo[2],
              triangulo[2] * (triangulo[0] + triangulo[1]),
              -triangulo[0] * triangulo[2]],
             [-triangulo[0] * triangulo[1],
              -triangulo[0] * triangulo[2],
              triangulo[0] * (triangulo[1] + triangulo[2])]]
    L_Y = [[M_val[i][j] / T_canonico for j in range(3)] for i in range(3)]
    L_D = [[N_val[i][j] / D_canonico for j in range(3)] for i in range(3)]
    declarado_Y = v18_matriz_fracciones(
        canonico.get("laplaciano_estrella"), etiqueta, fallos)
    declarado_D = v18_matriz_fracciones(
        canonico.get("laplaciano_triangulo"), etiqueta, fallos)
    if declarado_Y != L_Y:
        fallos.append("%s: el laplaciano de la estrella no recomputa"
                      % etiqueta)
    if declarado_D != L_D:
        fallos.append("%s: el laplaciano del triangulo no recomputa"
                      % etiqueta)
    if canonico.get("laplacianos_iguales") != (L_Y == L_D):
        fallos.append("%s: la igualdad de laplacianos no coincide"
                      % etiqueta)
    corrientes = [v18_fraccion(x, etiqueta, fallos)
                  for x in canonico.get("corrientes", [])]
    tensiones = [v18_fraccion(x, etiqueta, fallos)
                 for x in canonico.get("tensiones", [])]
    potencia_declarada = v18_fraccion(
        canonico.get("potencia"), etiqueta, fallos)
    if (any(x is None for x in corrientes + tensiones)
            or len(corrientes) != 3 or len(tensiones) != 3
            or potencia_declarada is None):
        fallos.append("%s: corrientes o tensiones invalidas" % etiqueta)
        return
    for i in range(3):
        if sum(L_Y[i][j] * tensiones[j] for j in range(3)) != corrientes[i]:
            fallos.append("%s: la corriente %d no cierra" % (etiqueta, i))
    potencia = sum(tensiones[i] * corrientes[i] for i in range(3))
    if potencia != potencia_declarada:
        fallos.append("%s: la potencia no coincide con Tellegen" % etiqueta)
    if tuple(corrientes) != (Fraction(6), Fraction(-2), Fraction(-4)):
        fallos.append("%s: las corrientes canonicas no coinciden" % etiqueta)
    if tuple(tensiones) != (Fraction(21), Fraction(10), Fraction(0)):
        fallos.append("%s: las tensiones canonicas no coinciden" % etiqueta)
    if potencia != 106:
        fallos.append("%s: la potencia canonica no es 106" % etiqueta)

    condensacion = resultado.get("condensacion")
    if not isinstance(condensacion, dict):
        fallos.append("%s: falta la condensacion" % etiqueta)
        return
    n = 6
    fijaciones = [
        p_normalizar(p_restar(
            p_variable(3, n), p_constante(v18_entero(Fraction(3, 2), p),
                                          n, p), p), p),
        p_normalizar(p_restar(
            p_variable(4, n), p_constante(1, n, p), p), p),
        p_normalizar(p_restar(
            p_variable(5, n), p_constante(3, n, p), p), p),
    ]
    suma_triangulo = p_normalizar(p_restar(
        p_sumar(p_sumar(p_variable(0, n), p_variable(1, n), p),
                p_variable(2, n), p), p_constante(18, n, p), p), p)
    ideal_sellado = generadores + fijaciones
    ideal_vulnerable = fijaciones + [suma_triangulo]
    for nombre, ideal, dim_esperada, mult_esperada in (
            ("sellado", ideal_sellado, 0, 1),
            ("vulnerable", ideal_vulnerable, 2, 1)):
        registro = condensacion.get(nombre)
        if not isinstance(registro, dict):
            fallos.append("%s: falta la rama %s" % (etiqueta, nombre))
            continue
        G = p_buchberger([g for g in ideal if g], p, 20000)
        dim = p_dimension_krull(G, n, p)
        G_grlex = p_buchberger_orden([g for g in ideal if g], p, 20000,
                                     "grlex")
        principales = [tuple(p_termino_principal_orden(g, "grlex")[0])
                       for g in G_grlex if g]
        mult = v15_multiplicidad_hilbert(principales, n, dim)
        if registro.get("dimension_krull") != dim:
            fallos.append("%s: la dimension %s no recomputa"
                          % (etiqueta, nombre))
        if registro.get("multiplicidad") != mult:
            fallos.append("%s: la multiplicidad %s no recomputa"
                          % (etiqueta, nombre))
        if registro.get("cero_dim") != (dim == 0):
            fallos.append("%s: cero_dim de %s no coincide"
                          % (etiqueta, nombre))
        if (dim, mult) != (dim_esperada, mult_esperada):
            fallos.append("%s: la rama %s no tiene la forma esperada"
                          % (etiqueta, nombre))
    forja = condensacion.get("forja")
    if not isinstance(forja, dict):
        fallos.append("%s: falta la forja" % etiqueta)
        return
    fisico = [v18_fraccion(x, etiqueta, fallos)
              for x in forja.get("triangulo_fisico", [])]
    forjado = [v18_fraccion(x, etiqueta, fallos)
               for x in forja.get("triangulo_forjado", [])]
    estrella_forjada = [v18_fraccion(x, etiqueta, fallos)
                        for x in forja.get("estrella_forjada", [])]
    if (any(x is None for x in fisico + forjado + estrella_forjada)
            or len(fisico) != 3 or len(forjado) != 3
            or len(estrella_forjada) != 3):
        fallos.append("%s: la forja no reparsea" % etiqueta)
        return
    if tuple(fisico) != tuple(triangulo):
        fallos.append("%s: el triangulo fisico no coincide" % etiqueta)
    if tuple(forjado) != (Fraction(6), Fraction(6), Fraction(6)):
        fallos.append("%s: el triangulo forjado no coincide" % etiqueta)
    if sum(forjado) != sum(fisico):
        fallos.append("%s: la forja no conserva la suma" % etiqueta)
    T_fisica = (estrella[0] * estrella[1] + estrella[1] * estrella[2]
                + estrella[2] * estrella[0])
    T_forjada = (estrella_forjada[0] * estrella_forjada[1]
                 + estrella_forjada[1] * estrella_forjada[2]
                 + estrella_forjada[2] * estrella_forjada[0])
    if forja.get("T_fisica") != T_fisica:
        fallos.append("%s: T fisica no coincide" % etiqueta)
    if forja.get("T_forjada") != T_forjada:
        fallos.append("%s: T forjada no coincide" % etiqueta)
    if T_fisica == T_forjada:
        fallos.append("%s: la forja no cambia T" % etiqueta)
    if forja.get("suma_comun") != S:
        fallos.append("%s: la suma comun no coincide" % etiqueta)
    identidad_fisica = S * estrella[0] - fisico[0] * fisico[2]
    identidad_forjada = S * estrella[0] - forjado[0] * forjado[2]
    if forja.get("identidad_canonica") != [identidad_fisica.numerator,
                                            identidad_fisica.denominator]:
        fallos.append("%s: la identidad fisica no coincide" % etiqueta)
    if forja.get("identidad_forjada") != [identidad_forjada.numerator,
                                          identidad_forjada.denominator]:
        fallos.append("%s: la identidad forjada no coincide" % etiqueta)
    if identidad_fisica != 0 or identidad_forjada == 0:
        fallos.append("%s: la identidad no distingue la forja" % etiqueta)
    punto_fisico = [v18_entero(x, p) for x in fisico + estrella]
    punto_forjado = [v18_entero(x, p) for x in forjado + estrella]
    if not all(v14_evaluar(f, punto_fisico, p) == 0
               for f in ideal_sellado):
        fallos.append("%s: el fisico no anula el modelo sellado" % etiqueta)
    if not all(v14_evaluar(f, punto_fisico, p) == 0
               for f in ideal_vulnerable):
        fallos.append("%s: el fisico no anula el modelo vulnerable"
                      % etiqueta)
    if not all(v14_evaluar(f, punto_forjado, p) == 0
               for f in ideal_vulnerable):
        fallos.append("%s: la forja no anula el modelo vulnerable"
                      % etiqueta)
    if forja.get("forja_satisface_suma") is not True:
        fallos.append("%s: la forja no declara la suma" % etiqueta)
    if forja.get("forja_violenta_kennelly") is not True:
        fallos.append("%s: la forja no viola Kennelly" % etiqueta)
    if all(v14_evaluar(f, punto_forjado, p) == 0 for f in ideal_sellado):
        fallos.append("%s: la forja anula el modelo sellado" % etiqueta)

    sdelta = resultado.get("sdelta")
    if not isinstance(sdelta, list) or len(sdelta) != 3:
        fallos.append("%s: faltan los casos S_Delta" % etiqueta)
        return
    n = 5
    generadores_sdelta = [
        p_normalizar(p_restar(
            p_multiplicar(p_variable(3, n), p_variable(4, n), p),
            p_multiplicar(p_variable(0, n), p_variable(2, n), p), p), p),
        p_normalizar(p_restar(
            p_variable(3, n),
            p_sumar(p_sumar(p_variable(0, n), p_variable(1, n), p),
                    p_variable(2, n), p), p), p),
    ]
    base_sdelta = p_buchberger(generadores_sdelta, p, 20000)
    dimension_sdelta = p_dimension_krull(base_sdelta, n, p)
    jacobiana = [[v14_derivada(f, j, p) for j in range(n)]
                 for f in generadores_sdelta]
    nombres_sdelta = {"sdelta_regular_bn254": "regular",
                      "sdelta_origen_bn254": "singular_ramas",
                      "sdelta_polo_bn254": "ideal_unitario"}
    vistos = set()
    for registro in sdelta:
        if not isinstance(registro, dict):
            fallos.append("%s: caso S_Delta invalido" % etiqueta)
            continue
        nombre = registro.get("nombre")
        if nombre not in nombres_sdelta or nombre in vistos:
            fallos.append("%s: nombre S_Delta invalido" % etiqueta)
            continue
        vistos.add(nombre)
        regimen = nombres_sdelta[nombre]
        sub = "%s/%s" % (etiqueta, nombre)
        punto = registro.get("punto")
        if (not isinstance(punto, list) or len(punto) != n
                or any(type(x) is not int or isinstance(x, bool)
                       for x in punto)):
            fallos.append("%s: punto invalido" % sub)
            continue
        punto = [x % p for x in punto]
        if punto != registro.get("punto"):
            fallos.append("%s: el punto no esta reducido" % sub)
        if registro.get("regimen") != regimen:
            fallos.append("%s: el regimen no coincide" % sub)
        en_variedad = all(v14_evaluar(f, punto, p) == 0
                          for f in generadores_sdelta)
        valorada = [[v14_evaluar(entrada, punto, p) for entrada in fila]
                    for fila in jacobiana]
        rango_jacobiano = rango(valorada, p)
        dimension_tangente = n - rango_jacobiano
        base_nucleo = v15_base_nucleo(valorada, n, p)
        dimension_nucleo, _, _ = v15_nucleo_proyeccion(
            base_nucleo, [0, 1, 2], p)
        etale = (dimension_tangente == 3 and dimension_nucleo == 0)
        ramificado = dimension_nucleo > 0
        if registro.get("dimension_tangente") != dimension_tangente:
            fallos.append("%s: la dimension tangente no recomputa" % sub)
        if registro.get("dimension_nucleo_diferencial") != dimension_nucleo:
            fallos.append("%s: el nucleo diferencial no recomputa" % sub)
        if registro.get("etale") != etale:
            fallos.append("%s: la marca etale no coincide" % sub)
        if registro.get("rama_vertical") != ramificado:
            fallos.append("%s: la rama vertical no coincide" % sub)
        if regimen == "ideal_unitario":
            if en_variedad:
                fallos.append("%s: el polo pertenece a la variedad" % sub)
            aumentado = list(generadores_sdelta)
            for i in range(n):
                aumentado.append(p_normalizar(p_restar(
                    p_variable(i, n), p_constante(punto[i], n, p), p), p))
            G_aumentado = p_buchberger(aumentado, p, 20000)
            dimension_aumentada = p_dimension_krull(G_aumentado, n, p)
            if dimension_aumentada != -1:
                fallos.append("%s: el ideal aumentado no es unitario" % sub)
            if registro.get("dimension_krull") != dimension_aumentada:
                fallos.append("%s: la dimension del polo no recomputa" % sub)
            if registro.get("ideal_unitario") is not True:
                fallos.append("%s: falta la marca de ideal unitario" % sub)
            if registro.get("clasificacion") != "fuera_de_variedad":
                fallos.append("%s: el polo no es fuera_de_variedad" % sub)
            if registro.get("multiplicidad_cono") != 0:
                fallos.append("%s: la multiplicidad del polo no es 0" % sub)
            if registro.get("dimension_cono") != -1:
                fallos.append("%s: la dimension del cono del polo no es -1"
                              % sub)
            if etale or not ramificado:
                fallos.append("%s: la fibra del polo no es vacia" % sub)
            continue
        if not en_variedad:
            fallos.append("%s: el punto no pertenece a la variedad" % sub)
        if registro.get("dimension_krull") != dimension_sdelta:
            fallos.append("%s: la dimension de la variedad no recomputa"
                          % sub)
        if registro.get("ideal_unitario") != (dimension_sdelta < 0):
            fallos.append("%s: la marca de ideal unitario no coincide"
                          % sub)
        trasladados = [v15_trasladar(f, punto, p)
                       for f in generadores_sdelta]
        componentes = [v15_componente_inicial(f) for f in trasladados]
        componentes = [f for f in componentes if f]
        G_cono = p_buchberger(componentes, p, 20000)
        dimension_cono = p_dimension_krull(G_cono, n, p)
        G_cono_grlex = p_buchberger_orden(componentes, p, 20000, "grlex")
        principales = [tuple(p_termino_principal_orden(g, "grlex")[0])
                       for g in G_cono_grlex if g]
        multiplicidad_cono = v15_multiplicidad_hilbert(
            principales, n, dimension_cono)
        if registro.get("dimension_cono") != dimension_cono:
            fallos.append("%s: la dimension del cono no recomputa" % sub)
        if registro.get("multiplicidad_cono") != multiplicidad_cono:
            fallos.append("%s: la multiplicidad del cono no recomputa"
                          % sub)
        if regimen == "regular":
            if (not etale or multiplicidad_cono != 1
                    or registro.get("clasificacion") != "liso_reducido"):
                fallos.append("%s: el punto regular no es liso" % sub)
        else:
            if (etale or not ramificado or dimension_nucleo != 1
                    or multiplicidad_cono != 2
                    or registro.get("clasificacion") != "singular_ramas"):
                fallos.append("%s: el origen no ramifica como se declara"
                              % sub)
    if vistos != set(nombres_sdelta):
        fallos.append("%s: faltan o sobran casos S_Delta" % etiqueta)
    if resultado.get("verificado") is not True:
        fallos.append("%s: falta la marca final" % etiqueta)


def v18_residuos_estrella(cables, testigo, p):
    gab = testigo[cables["g_ab"]] % p
    gbc = testigo[cables["g_bc"]] % p
    gca = testigo[cables["g_ca"]] % p
    dab = testigo[cables["D_ab"]] % p
    dbc = testigo[cables["D_bc"]] % p
    dca = testigo[cables["D_ca"]] % p
    inverso = testigo[cables["inv_ab"]] % p
    potencia = testigo[cables["P"]] % p
    uno = testigo[cables["one"]] % p
    ga = v18_entero(Fraction(2, 3), p)
    gb = v18_entero(Fraction(1), p)
    gc = v18_entero(Fraction(1, 3), p)
    suma_d = (dab + dbc + dca) % p
    esperada = (V18_COEFICIENTES_POTENCIA[0] * gab
                + V18_COEFICIENTES_POTENCIA[1] * gbc
                + V18_COEFICIENTES_POTENCIA[2] * gca) % p
    return {
        "producto_ab": (dab - gab * gbc) % p,
        "producto_bc": (dbc - gbc * gca) % p,
        "producto_ca": (dca - gca * gab) % p,
        "inverso": (gab * inverso - uno) % p,
        "potencia": (potencia - esperada) % p,
        "kennelly_a": (ga * gbc - suma_d) % p,
        "kennelly_b": (gb * gca - suma_d) % p,
        "kennelly_c": (gc * gab - suma_d) % p,
        "conductancias": [gab, gbc, gca],
        "productos": [dab, dbc, dca],
        "inverso_valor": inverso,
        "potencia_valor": potencia,
        "suma_productos": suma_d,
        "productos_validos": (dab == gab * gbc % p
                              and dbc == gbc * gca % p
                              and dca == gca * gab % p),
        "inverso_valido": gab * inverso % p == uno,
        "kennelly_sellada": (ga * gbc % p == suma_d
                             and gb * gca % p == suma_d
                             and gc * gab % p == suma_d),
    }


def v18_verificar_estrella_triangulo(entradas, fallos):
    etiqueta = "estrella_triangulo"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        if blindada != (nombre == V18_NOMBRES_ESTRELLA[0]):
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        n_wires = binario["n_wires"]
        if n_wires != 9:
            fallos.append("%s: el modulo no tiene 9 cables" % sub)
            continue
        testigo = wtns["witness"]
        if len(testigo) != n_wires:
            fallos.append("%s: el testigo no cubre los cables" % sub)
            continue
        cables = {simbolo["nombre"]: simbolo["wire"]
                  for simbolo in simbolos}
        if sorted(cables) != sorted(V18_CABLES_ESTRELLA):
            fallos.append("%s: faltan cables con nombre" % sub)
            continue
        if resultado.get("cables") != cables:
            fallos.append("%s: el mapa de cables no coincide" % sub)
        if resultado.get("nombres") != list(V18_CABLES_ESTRELLA):
            fallos.append("%s: los nombres declarados no coinciden" % sub)
        if resultado.get("n_wires") != n_wires:
            fallos.append("%s: n_wires no coincide" % sub)
        if resultado.get("n_constraints") != binario["n_constraints"]:
            fallos.append("%s: n_constraints no coincide" % sub)
        if resultado.get("witness_original") != testigo:
            fallos.append("%s: el testigo declarado no coincide" % sub)

        sistema = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
        sistema.append(p_restar(p_variable(0, n_wires),
                                p_constante(1, n_wires, p), p))
        if any(v11_evaluar(f, testigo, p) != 0 for f in sistema):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        residuos = v18_residuos_estrella(cables, testigo, p)
        declarados = resultado.get("residuos")
        if not isinstance(declarados, dict):
            fallos.append("%s: faltan los residuos" % sub)
            continue
        for clave in ("producto_ab", "producto_bc", "producto_ca",
                      "inverso", "potencia", "kennelly_a", "kennelly_b",
                      "kennelly_c", "inverso_valor", "potencia_valor",
                      "suma_productos", "productos_validos",
                      "inverso_valido", "kennelly_sellada"):
            if declarados.get(clave) != residuos[clave]:
                fallos.append("%s: el residuo %s no coincide"
                              % (sub, clave))
        if resultado.get("conductancias_originales") != residuos[
                "conductancias"]:
            fallos.append("%s: las conductancias no coinciden" % sub)
        if resultado.get("productos_originales") != residuos["productos"]:
            fallos.append("%s: los productos no coinciden" % sub)
        if resultado.get("potencia_original") != residuos["potencia_valor"]:
            fallos.append("%s: la potencia original no coincide" % sub)
        valido = bool(residuos["productos_validos"]
                      and residuos["inverso_valido"]
                      and residuos["potencia"] == 0)
        if resultado.get("original_valido") != valido:
            fallos.append("%s: la validez fisica no coincide" % sub)

        ga = v18_entero(Fraction(2, 3), p)
        gb = v18_entero(Fraction(1), p)
        gc = v18_entero(Fraction(1, 3), p)
        formas = []
        for cable_g, constante in ((cables["g_bc"], ga),
                                   (cables["g_ca"], gb),
                                   (cables["g_ab"], gc)):
            forma = p_escala(p_variable(cable_g, n_wires), constante, p)
            forma = p_restar(
                forma, p_variable(cables["D_ab"], n_wires), p)
            forma = p_restar(
                forma, p_variable(cables["D_bc"], n_wires), p)
            forma = p_restar(
                forma, p_variable(cables["D_ca"], n_wires), p)
            formas.append(p_normalizar(forma, p))
        G = p_buchberger([f for f in sistema if f], p, 20000)
        selladas = []
        registros = resultado.get("formas_kennelly")
        if not isinstance(registros, list) or len(registros) != 3:
            fallos.append("%s: faltan las formas de Kennelly" % sub)
            continue
        for indice, forma in enumerate(formas):
            resto = p_dividir(forma, G, p)[1]
            selladas.append(not resto)
            registro = registros[indice]
            if not isinstance(registro, dict):
                fallos.append("%s: forma de Kennelly invalida" % sub)
                continue
            if registro.get("indice") != indice:
                fallos.append("%s: el indice de Kennelly no coincide"
                              % sub)
            if registro.get("kennelly_sellada") != (not resto):
                fallos.append("%s: la Kennelly declarada no coincide"
                              % sub)
            if registro.get("forma_normal") != p_serializar_polinomio(
                    resto):
                fallos.append("%s: la forma normal no coincide" % sub)
        kennelly_sellada = all(selladas)
        if resultado.get("kennelly_sellada") != kennelly_sellada:
            fallos.append("%s: el sellado global no coincide" % sub)
        dimension = p_dimension_krull(G, n_wires, p)
        G_grlex = p_buchberger_orden([f for f in sistema if f], p, 20000,
                                     "grlex")
        principales = [tuple(p_termino_principal_orden(g, "grlex")[0])
                       for g in G_grlex if g]
        multiplicidad = v15_multiplicidad_hilbert(
            principales, n_wires, dimension)
        if resultado.get("dimension_krull") != dimension:
            fallos.append("%s: la dimension de Krull no coincide" % sub)
        if resultado.get("multiplicidad") != multiplicidad:
            fallos.append("%s: la multiplicidad no coincide" % sub)
        clasificacion = ("seguro_unico" if kennelly_sellada
                         else "vulnerable_forjable")
        if resultado.get("clasificacion") != clasificacion:
            fallos.append("%s: la clasificacion no coincide" % sub)
        if resultado.get("rc") != (0 if kennelly_sellada else 2):
            fallos.append("%s: el RC declarado no coincide" % sub)
        if resultado.get("ambiguedad_de_salida") != (not kennelly_sellada):
            fallos.append("%s: la ambiguedad no coincide" % sub)
        if binario["n_constraints"] != (8 if kennelly_sellada else 5):
            fallos.append("%s: el numero de restricciones no coincide"
                          % sub)
        if kennelly_sellada:
            if resultado.get("valores_salida") != [
                    residuos["potencia_valor"]]:
                fallos.append("%s: los valores de salida no coinciden"
                              % sub)
            if resultado.get("num_valores_salida") != 1:
                fallos.append("%s: el numero de salidas no coincide"
                              % sub)
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un modelo sellado declara forja" % sub)
            if resultado.get("num_testigos_forjados") != 0:
                fallos.append("%s: el recuento de forjas no es cero" % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: un modelo sellado declara forja" % sub)
            if resultado.get("forjado_satisface_r1cs") is not False:
                fallos.append("%s: un modelo sellado declara forja valida"
                              % sub)
        else:
            if resultado.get("valores_salida") is not None:
                fallos.append("%s: un modelo forjable declara salida unica"
                              % sub)
            if resultado.get("num_valores_salida") != p:
                fallos.append("%s: el numero de salidas no coincide"
                              % sub)
            if resultado.get("num_testigos_forjados") != 1:
                fallos.append("%s: el recuento de forjas no coincide"
                              % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: no se declara la forja" % sub)
            forjado = resultado.get("testigo_forjado")
            if not isinstance(forjado, list) or len(forjado) != n_wires:
                fallos.append("%s: falta el testigo forjado" % sub)
                continue
            try:
                wf = rb_parsear_wtns(
                    bytes.fromhex(resultado.get("wtns_forjado_hex")))
            except (TypeError, ValueError):
                fallos.append("%s: el .wtns forjado no reparsea" % sub)
                continue
            if wf["witness"] != forjado:
                fallos.append("%s: el .wtns forjado no coincide" % sub)
            if any(v11_evaluar(f, forjado, p) != 0 for f in sistema):
                fallos.append("%s: el testigo forjado no satisface el "
                              ".r1cs" % sub)
            if resultado.get("forjado_satisface_r1cs") is not True:
                fallos.append("%s: la marca de forja no coincide" % sub)
            if resultado.get("forjado_reparsea") is not True:
                fallos.append("%s: la marca de reparseo no coincide" % sub)
            residuos_forjados = v18_residuos_estrella(
                cables, forjado, p)
            declarados_forjados = resultado.get("residuos_forjados")
            if not isinstance(declarados_forjados, dict):
                fallos.append("%s: faltan los residuos forjados" % sub)
                continue
            for clave in ("producto_ab", "producto_bc", "producto_ca",
                          "inverso", "potencia", "kennelly_a",
                          "kennelly_b", "kennelly_c", "inverso_valor",
                          "potencia_valor", "suma_productos",
                          "productos_validos", "inverso_valido",
                          "kennelly_sellada"):
                if declarados_forjados.get(clave) != residuos_forjados[
                        clave]:
                    fallos.append("%s: el residuo forjado %s no coincide"
                                  % (sub, clave))
            potencia_f = residuos_forjados["potencia_valor"]
            if resultado.get("potencia_forjada") != potencia_f:
                fallos.append("%s: la potencia forjada no coincide" % sub)
            diferencia = (potencia_f - residuos["potencia_valor"]) % p
            if resultado.get("diferencia_potencia") != diferencia:
                fallos.append("%s: la diferencia de potencia no coincide"
                              % sub)
            if potencia_f != 331:
                fallos.append("%s: la potencia forjada no es 331" % sub)
            if diferencia != 225:
                fallos.append("%s: la diferencia no es 225" % sub)
            if not any(residuos_forjados[clave]
                       for clave in ("kennelly_a", "kennelly_b",
                                     "kennelly_c")):
                fallos.append("%s: la forja satisface Kennelly" % sub)
            if residuos_forjados["kennelly_sellada"]:
                fallos.append("%s: la forja anula la suma de Kennelly"
                              % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if nombres != set(V18_NOMBRES_ESTRELLA):
        fallos.append("%s: faltan o sobran casos" % etiqueta)


# ---------------------------------------------------------------------------
# v19: H_ZK_37 (Symanzik-Kirchhoff, Whitney y Schur) y H_ZK_38 (R1CS K4).
# ---------------------------------------------------------------------------

V19_ARISTAS_K4 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
V19_ROTACION_K4 = ((1, 2, 3), (0, 3, 2), (0, 1, 3), (0, 2, 1))
V19_ARISTAS_PRISMA = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 4),
                      (2, 5), (3, 4), (3, 5), (4, 5))
V19_ROTACION_PRISMA = ((1, 3, 2), (2, 4, 0), (0, 5, 1),
                       (0, 4, 5), (5, 3, 1), (3, 4, 2))
V19_BORDE_K4 = (0, 1)
V19_INTERIOR_K4 = (2, 3)
V19_PESOS_K4 = (1, 1, 1, 1, 1, 1)
V19_PESOS_K4_GENERALES = (1, 2, 3, 4, 5, 6)
V19_PESOS_PRISMA = (1, 2, 3, 4, 5, 6, 7, 8, 9)
V19_NOMBRES_SCHUR = (
    "one", "det", "V0", "V1", "V2", "V3",
    "g01", "g02", "g03", "g12", "g13", "g23",
    "I01", "I02", "I03", "I12", "I13", "I23", "sq23", "invd",
)
V19_ARISTAS_SCHUR = (
    ("g01", "I01", "V0", "V1"),
    ("g02", "I02", "V0", "V2"),
    ("g03", "I03", "V0", "V3"),
    ("g12", "I12", "V1", "V2"),
    ("g13", "I13", "V1", "V3"),
    ("g23", "I23", "V2", "V3"),
)


def v19_fraccion_lista(valor):
    valor = Fraction(valor)
    return [valor.numerator, valor.denominator]


def v19_matriz_fracciones(matriz):
    return [[v19_fraccion_lista(x) for x in fila] for fila in matriz]


def v19_arboles(nodos, aristas):
    resultado = []
    for subconjunto in itertools.combinations(range(len(aristas)),
                                              nodos - 1):
        padre = list(range(nodos))

        def raiz(x):
            while padre[x] != x:
                padre[x] = padre[padre[x]]
                x = padre[x]
            return x

        valido = True
        for indice in subconjunto:
            u, v = aristas[indice]
            ru, rv = raiz(u), raiz(v)
            if ru == rv:
                valido = False
                break
            padre[ru] = rv
        if valido and len({raiz(i) for i in range(nodos)}) == 1:
            resultado.append(list(subconjunto))
    return resultado


def v19_evaluar_arboles(aristas, arboles, pesos, p=None):
    total = Fraction(0) if p is None else 0
    for subconjunto in arboles:
        producto = Fraction(1) if p is None else 1
        for indice in subconjunto:
            if p is None:
                producto *= Fraction(pesos[indice])
            else:
                producto = producto * (pesos[indice] % p) % p
        if p is None:
            total += producto
        else:
            total = (total + producto) % p
    return total


def v19_laplaciano(nodos, aristas, pesos, p=None):
    L = ([[Fraction(0) for _ in range(nodos)] for _ in range(nodos)]
         if p is None else
         [[0 for _ in range(nodos)] for _ in range(nodos)])
    for (u, v), peso in zip(aristas, pesos):
        if p is None:
            peso = Fraction(peso)
            L[u][u] += peso
            L[v][v] += peso
            L[u][v] -= peso
            L[v][u] -= peso
        else:
            peso = peso % p
            L[u][u] = (L[u][u] + peso) % p
            L[v][v] = (L[v][v] + peso) % p
            L[u][v] = (L[u][v] - peso) % p
            L[v][u] = (L[v][u] - peso) % p
    return L


def v19_determinante(matriz, p=None):
    if p is None:
        A = [[Fraction(x) for x in fila] for fila in matriz]
        determinante = Fraction(1)
    else:
        A = [[x % p for x in fila] for fila in matriz]
        determinante = 1
    n = len(A)
    for columna in range(n):
        pivote = None
        for fila in range(columna, n):
            if A[fila][columna] != 0:
                pivote = fila
                break
        if pivote is None:
            return Fraction(0) if p is None else 0
        if pivote != columna:
            A[columna], A[pivote] = A[pivote], A[columna]
            determinante = -determinante if p is None else (-determinante) % p
        valor = A[columna][columna]
        determinante = determinante * valor if p is None else determinante * valor % p
        for fila in range(columna + 1, n):
            if p is None:
                factor = A[fila][columna] / valor
                if factor:
                    for k in range(columna, n):
                        A[fila][k] -= factor * A[columna][k]
            else:
                factor = A[fila][columna] % p * pow(valor, p - 2, p) % p
                if factor:
                    for k in range(columna, n):
                        A[fila][k] = (A[fila][k] - factor * A[columna][k]) % p
    return determinante


def v19_inversa_fracciones(matriz):
    n = len(matriz)
    A = [[Fraction(x) for x in fila]
         + [Fraction(1 if i == j else 0) for j in range(n)]
         for i, fila in enumerate(matriz)]
    for columna in range(n):
        pivote = None
        for fila in range(columna, n):
            if A[fila][columna] != 0:
                pivote = fila
                break
        if pivote is None:
            raise ZeroDivisionError("matriz singular en la teoria v19")
        A[columna], A[pivote] = A[pivote], A[columna]
        valor = A[columna][columna]
        A[columna] = [x / valor for x in A[columna]]
        for fila in range(n):
            if fila == columna:
                continue
            factor = A[fila][columna]
            if factor:
                A[fila] = [a - factor * b
                           for a, b in zip(A[fila], A[columna])]
    return [fila[n:] for fila in A]


def v19_producto(A, B):
    filas = len(A)
    columnas = len(B[0]) if B else 0
    interno = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(interno))
             for j in range(columnas)] for i in range(filas)]


def v19_restar_matrices(A, B):
    return [[a - b for a, b in zip(fila_a, fila_b)]
            for fila_a, fila_b in zip(A, B)]


def v19_grados(nodos, aristas):
    grados = [0] * nodos
    for u, v in aristas:
        grados[u] += 1
        grados[v] += 1
    return grados


def v19_es_simple(nodos, aristas):
    vistos = set()
    for u, v in aristas:
        if u == v:
            return False
        clave = (min(u, v), max(u, v))
        if clave in vistos:
            return False
        vistos.add(clave)
    return True


def v19_tiene_triangulo(aristas):
    adyacencia = {}
    for u, v in aristas:
        adyacencia.setdefault(u, set()).add(v)
        adyacencia.setdefault(v, set()).add(u)
    for u in adyacencia:
        vecinos = sorted(adyacencia[u])
        for i, a in enumerate(vecinos):
            for b in vecinos[i + 1:]:
                if b in adyacencia.get(a, set()):
                    return True
    return False


def v19_sigma(nodos, aristas, rotacion):
    dardo = {}
    for indice, (u, v) in enumerate(aristas):
        dardo[(u, v)] = 2 * indice
        dardo[(v, u)] = 2 * indice + 1
    sigma = [None] * (2 * len(aristas))
    for vertice in range(nodos):
        dardos = [dardo[(vertice, vecino)]
                  for vecino in rotacion[vertice]]
        for k, d in enumerate(dardos):
            sigma[d] = dardos[(k + 1) % len(dardos)]
    return sigma


def v19_descriptor(nombre, nodos, aristas, rotacion):
    return {
        "nombre": nombre,
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "rotacion": [list(fila) for fila in rotacion],
        "sigma": v19_sigma(nodos, aristas, rotacion),
    }


def v19_dual(descriptor):
    aristas = [tuple(a) for a in descriptor["aristas"]]
    sigma = list(descriptor["sigma"])
    alpha = [d ^ 1 for d in range(len(sigma))]
    phi = [sigma[alpha[d]] for d in range(len(sigma))]
    visitado = [False] * len(sigma)
    ciclos = []
    for d in range(len(sigma)):
        if visitado[d]:
            continue
        ciclo = []
        actual = d
        while not visitado[actual]:
            visitado[actual] = True
            ciclo.append(actual)
            actual = phi[actual]
        ciclos.append(ciclo)
    orden = sorted(range(len(ciclos)), key=lambda i: min(ciclos[i]))
    caras = [ciclos[viejo] for viejo in orden]
    cara_de = [0] * len(sigma)
    for indice, ciclo in enumerate(caras):
        for d in ciclo:
            cara_de[d] = indice
    dual_aristas = [[cara_de[2 * e], cara_de[2 * e + 1]]
                    for e in range(len(aristas))]
    dual_rotacion = [[cara_de[alpha[d]] for d in ciclo]
                     for ciclo in caras]
    return {
        "nombre": descriptor["nombre"] + "*",
        "nodos": len(caras),
        "aristas": dual_aristas,
        "rotacion": dual_rotacion,
        "sigma": phi,
    }


def v19_factorizacion(pesos, p):
    L = v19_laplaciano(4, V19_ARISTAS_K4, pesos)
    B = list(V19_BORDE_K4)
    I = list(V19_INTERIOR_K4)
    L_BB = [[L[i][j] for j in B] for i in B]
    L_BI = [[L[i][j] for j in I] for i in B]
    L_II = [[L[i][j] for j in I] for i in I]
    L_IB = [[L[i][j] for j in B] for i in I]
    det_ll = v19_determinante(L_II)
    S = v19_restar_matrices(
        L_BB, v19_producto(v19_producto(
            L_BI, v19_inversa_fracciones(L_II)), L_IB))
    g_efectiva = S[0][0]
    arboles = v19_arboles(4, V19_ARISTAS_K4)
    T = v19_evaluar_arboles(V19_ARISTAS_K4, arboles, pesos)

    L_mod = v19_laplaciano(4, V19_ARISTAS_K4, pesos, p)
    L_II_mod = [[L_mod[i][j] for j in I] for i in I]
    det_mod = v19_determinante(L_II_mod, p)
    g_mod = (g_efectiva.numerator % p) * pow(
        g_efectiva.denominator % p, p - 2, p) % p
    T_mod = v19_evaluar_arboles(V19_ARISTAS_K4, arboles, pesos, p)
    return {
        "laplaciano": v19_matriz_fracciones(L),
        "L_II": v19_matriz_fracciones(L_II),
        "det_L_II": v19_fraccion_lista(det_ll),
        "schur": v19_matriz_fracciones(S),
        "g_efectiva": v19_fraccion_lista(g_efectiva),
        "T_G": v19_fraccion_lista(T),
        "T_G_reducido": v19_fraccion_lista(g_efectiva),
        "identidad": det_ll * g_efectiva == T,
        "numero_arboles": len(arboles),
        "arboles": arboles,
        "modulo_p": {
            "p": p,
            "det_L_II": det_mod,
            "g_efectiva": g_mod,
            "T_G": T_mod,
            "producto": det_mod * g_mod % p,
            "identidad": det_mod * g_mod % p == T_mod,
        },
    }


def v19_dualidad(nombre, nodos, aristas, rotacion, pesos, p):
    G = v19_descriptor(nombre, nodos, aristas, rotacion)
    G_estrella = v19_dual(G)
    aristas_dual = [tuple(a) for a in G_estrella["aristas"]]
    pesos_inversos = [Fraction(1) / Fraction(w) for w in pesos]
    T_G = v19_evaluar_arboles(aristas, v19_arboles(nodos, aristas), pesos)
    T_dual = v19_evaluar_arboles(
        aristas_dual, v19_arboles(G_estrella["nodos"], aristas_dual),
        pesos_inversos)
    producto = Fraction(1)
    for w in pesos:
        producto *= Fraction(1) / Fraction(w)
    identidad = T_dual == producto * T_G

    T_G_mod = v19_evaluar_arboles(
        aristas, v19_arboles(nodos, aristas), pesos, p)
    inversos_mod = [pow(Fraction(w).numerator % p, p - 2, p)
                    if Fraction(w).denominator % p == 1
                    else (Fraction(w).numerator % p)
                    * pow(Fraction(w).denominator % p, p - 2, p) % p
                    for w in pesos]
    T_dual_mod = v19_evaluar_arboles(
        aristas_dual, v19_arboles(G_estrella["nodos"], aristas_dual),
        inversos_mod, p)
    producto_mod = 1
    for inverso in inversos_mod:
        producto_mod = producto_mod * inverso % p
    identidad_mod = T_dual_mod == producto_mod * T_G_mod % p

    return {
        "G": G,
        "G_estrella": G_estrella,
        "pesos": [v19_fraccion_lista(w) for w in pesos],
        "inversos": [v19_fraccion_lista(Fraction(1) / Fraction(w))
                     for w in pesos],
        "T_G": v19_fraccion_lista(T_G),
        "T_dual": v19_fraccion_lista(T_dual),
        "producto_inversos": v19_fraccion_lista(producto),
        "identidad": identidad,
        "identidad_mod_p": identidad_mod,
        "T_G_mod_p": T_G_mod,
        "T_dual_mod_p": T_dual_mod,
        "producto_inversos_mod_p": producto_mod,
        "dual_simple": v19_es_simple(G_estrella["nodos"], aristas_dual),
        "dual_nodos": G_estrella["nodos"],
        "dual_aristas": len(aristas_dual),
        "dual_grados": sorted(v19_grados(G_estrella["nodos"],
                                         aristas_dual)),
        "dual_tiene_triangulo": v19_tiene_triangulo(aristas_dual),
    }


def v19_criterio_regular(pesos, p):
    L = v19_laplaciano(4, V19_ARISTAS_K4, pesos, p)
    r = rango(L, p)
    dimension = 4 - r - 1
    tau = v19_evaluar_arboles(
        V19_ARISTAS_K4, v19_arboles(4, V19_ARISTAS_K4), pesos, p)
    return {
        "p": p,
        "rango_laplaciano": r,
        "dimension_interseccion": dimension,
        "tau_mod_p": tau,
        "regular": tau % p != 0,
        "criterio": (dimension == 0) == (tau % p != 0),
    }


def v19_nucleo_schur(matriz, p):
    a, b = matriz[0][0] % p, matriz[0][1] % p
    c, d = matriz[1][0] % p, matriz[1][1] % p
    if a or b:
        candidato = [b, (-a) % p]
    elif c or d:
        candidato = [d, (-c) % p]
    else:
        candidato = [1, 0]
    if all(sum(matriz[i][j] * candidato[j] for j in range(2)) % p == 0
           for i in range(2)):
        if candidato[0] % p:
            escala = pow(candidato[0] % p, p - 2, p)
            return [candidato[0] * escala % p, candidato[1] * escala % p]
        if candidato[1] % p:
            escala = pow(candidato[1] % p, p - 2, p)
            return [candidato[0] * escala % p, candidato[1] * escala % p]
        return candidato
    return None


def v19_resonancia_schur(p, pesos):
    L = v19_laplaciano(4, V19_ARISTAS_K4, pesos, p)
    B = list(V19_BORDE_K4)
    I = list(V19_INTERIOR_K4)
    L_BI = [[L[i][j] for j in I] for i in B]
    L_II = [[L[i][j] for j in I] for i in I]
    determinante = v19_determinante(L_II, p)
    r = rango(L_II, p)
    nulidad = 2 - r
    invertible = determinante % p != 0
    lambda_inv = pow(determinante, p - 2, p) if invertible else None
    certificado = bool(invertible
                       and determinante * lambda_inv % p == 1)
    fantasma = None
    imagen = None
    if not invertible:
        for candidato in ([1, 0], [0, 1], [1, 1]):
            if all(sum(L_II[i][j] * candidato[j] for j in range(2)) % p == 0
                   for i in range(2)):
                fantasma = list(candidato)
                break
        if fantasma is not None:
            imagen = [sum(L_BI[i][j] * fantasma[j] for j in range(2)) % p
                      for i in range(2)]
    return {
        "p": p,
        "L_II_mod_p": L_II,
        "det_mod_p": determinante,
        "rango": r,
        "nulidad": nulidad,
        "invertible": invertible,
        "lambda_inv": lambda_inv,
        "certificado_bezout": certificado,
        "dimension_fibra": 0 if invertible else nulidad,
        "multiplicidad": 1 if invertible else None,
        "etale": invertible,
        "testigo_fantasma": fantasma,
        "imagen_puertos": imagen,
        "fantasma_invisible": (imagen is not None
                               and all(x == 0 for x in imagen)),
    }


def v19_teoria_esperada(p):
    factorizacion = v19_factorizacion(V19_PESOS_K4, p)
    factorizacion_general = v19_factorizacion(V19_PESOS_K4_GENERALES, p)
    K4 = v19_descriptor("K4", 4, V19_ARISTAS_K4, V19_ROTACION_K4)
    dualidad_k4 = v19_dualidad(
        "K4", 4, V19_ARISTAS_K4, V19_ROTACION_K4,
        V19_PESOS_K4_GENERALES, p)
    dualidad_prisma = v19_dualidad(
        "Y3", 6, V19_ARISTAS_PRISMA, V19_ROTACION_PRISMA,
        V19_PESOS_PRISMA, p)
    doble_dual = v19_dual(v19_dual(v19_descriptor(
        "Y3", 6, V19_ARISTAS_PRISMA, V19_ROTACION_PRISMA)))
    doble_dual_info = {
        "nodos": doble_dual["nodos"],
        "aristas": len(doble_dual["aristas"]),
        "grados": sorted(v19_grados(
            doble_dual["nodos"],
            [tuple(a) for a in doble_dual["aristas"]])),
        "tiene_triangulo": v19_tiene_triangulo(
            [tuple(a) for a in doble_dual["aristas"]]),
        "simple": v19_es_simple(
            doble_dual["nodos"],
            [tuple(a) for a in doble_dual["aristas"]]),
        "es_prisma": (doble_dual["nodos"] == 6
                      and len(doble_dual["aristas"]) == 9
                      and sorted(v19_grados(
                          doble_dual["nodos"],
                          [tuple(a) for a in doble_dual["aristas"]]))
                      == [3, 3, 3, 3, 3, 3]
                      and v19_tiene_triangulo(
                          [tuple(a) for a in doble_dual["aristas"]])),
    }
    return {
        "metodo": "simanzik_kirchhoff_whitney_schur",
        "p": p,
        "grafo_k4": K4,
        "arboles_k4": {
            "numero": factorizacion["numero_arboles"],
            "lista": factorizacion["arboles"],
            "tau": [16, 1],
        },
        "factorizacion": factorizacion,
        "factorizacion_general": factorizacion_general,
        "dualidad_k4": dualidad_k4,
        "dualidad_prisma": dualidad_prisma,
        "doble_dual_prisma": doble_dual_info,
        "regularidad": {
            "bn254": v19_criterio_regular(V19_PESOS_K4, p),
            "p_dos": v19_criterio_regular(V19_PESOS_K4, 2),
        },
        "schur": {
            "bn254": v19_resonancia_schur(p, V19_PESOS_K4),
            "p_dos": v19_resonancia_schur(2, V19_PESOS_K4),
        },
        "verificado": True,
    }


def v19_verificar_teoria(teoria, fallos):
    etiqueta = "simanzik_whitney/teoria"
    if not isinstance(teoria, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    p = teoria.get("p")
    if type(p) is not int or p != R1CS_PRIMO_BN254:
        fallos.append("%s: el primo no es el de BN254" % etiqueta)
        return
    esperado = v19_teoria_esperada(p)
    if set(teoria) != set(esperado):
        fallos.append("%s: faltan o sobran claves" % etiqueta)
    for clave in sorted(esperado):
        if teoria.get(clave) != esperado[clave]:
            fallos.append("%s: %s no recomputa" % (etiqueta, clave))
    factorizacion = teoria.get("factorizacion")
    if isinstance(factorizacion, dict):
        if factorizacion.get("T_G") != [16, 1]:
            fallos.append("%s: T(K4) distinto de 16" % etiqueta)
        if factorizacion.get("det_L_II") != [8, 1]:
            fallos.append("%s: det(L_II) distinto de 8" % etiqueta)
        if factorizacion.get("g_efectiva") != [2, 1]:
            fallos.append("%s: g_efectiva distinta de 2" % etiqueta)
    schur = teoria.get("schur")
    if isinstance(schur, dict):
        bn254 = schur.get("bn254")
        p_dos = schur.get("p_dos")
        if not isinstance(bn254, dict) or not isinstance(p_dos, dict):
            fallos.append("%s: falta la resonancia de Schur" % etiqueta)
        else:
            if bn254.get("det_mod_p") != 8:
                fallos.append("%s: det de Schur en BN254 distinto de 8"
                              % etiqueta)
            if bn254.get("certificado_bezout") is not True:
                fallos.append("%s: falta el certificado de Bezout"
                              % etiqueta)
            if p_dos.get("nulidad") != 1:
                fallos.append("%s: p = 2 no tiene nulidad 1" % etiqueta)
            if p_dos.get("testigo_fantasma") != [1, 1]:
                fallos.append("%s: el fantasma de p = 2 no es (1, 1)"
                              % etiqueta)
            if p_dos.get("fantasma_invisible") is not True:
                fallos.append("%s: el fantasma de p = 2 no es invisible"
                              % etiqueta)


def v19_testigo_fisico(p):
    mitad = pow(2, p - 2, p)
    return [1, 8, 0, 1, mitad, mitad,
            1, 1, 1, 1, 1, 1,
            p - 1, p - mitad, p - mitad, mitad, mitad, 0,
            1, pow(8, p - 2, p)]


def v19_testigo_resonante(p, t):
    return [1, 0, 0, 1, (1 + t) % p, t % p,
            1, p - 1, 1, 1, p - 1, 1,
            p - 1, (1 + t) % p, (-t) % p, (-t) % p, (t - 1) % p, 1,
            1, 1]


def v19_residuos_schur(cables, testigo, p):
    c = {nombre: testigo[cables[nombre]] % p
         for nombre in V19_NOMBRES_SCHUR}
    ohm = {}
    for gn, inn, un, vn in V19_ARISTAS_SCHUR:
        ohm["ohm_" + inn[1:]] = (c[inn] - c[gn] * (c[un] - c[vn])) % p
    fila_2 = (c["g02"] + c["g12"] + c["g23"]) % p
    fila_3 = (c["g03"] + c["g13"] + c["g23"]) % p
    producto = fila_2 * fila_3 % p
    det_wire = c["det"]
    sq23_wire = c["sq23"]
    kcl_2 = (c["I02"] + c["I12"] - c["I23"]) % p
    kcl_3 = (c["I03"] + c["I13"] + c["I23"]) % p
    residuo_det = (producto - det_wire - sq23_wire) % p
    residuo_sq = (c["g23"] * c["g23"] - sq23_wire) % p
    residuo_bezout = (det_wire * c["invd"] - c["one"]) % p
    L_II = [[fila_2, (-c["g23"]) % p], [(-c["g23"]) % p, fila_3]]
    r = rango(L_II, p)
    nulidad = 2 - r
    nucleo = v19_nucleo_schur(L_II, p) if nulidad else None
    L_BI = [[(-c["g02"]) % p, (-c["g03"]) % p],
            [(-c["g12"]) % p, (-c["g13"]) % p]]
    imagen = None
    if nucleo is not None:
        imagen = [sum(L_BI[i][j] * nucleo[j] for j in range(2)) % p
                  for i in range(2)]
    potencia = 0
    for gn, inn, un, vn in V19_ARISTAS_SCHUR:
        delta = (c[un] - c[vn]) % p
        potencia = (potencia + c[gn] * delta * delta) % p
    det_inverso = pow(det_wire, p - 2, p) if det_wire % p else None
    return {
        "ohm": ohm,
        "kcl_nodo_2": kcl_2,
        "kcl_nodo_3": kcl_3,
        "determinante": residuo_det,
        "cuadrado": residuo_sq,
        "bezout": residuo_bezout,
        "det_testigo": det_wire,
        "det_calculado": (producto - c["g23"] * c["g23"]) % p,
        "sq23_testigo": sq23_wire,
        "sq23_calculado": c["g23"] * c["g23"] % p,
        "L_II": L_II,
        "rango_L_II": r,
        "nulidad_L_II": nulidad,
        "nucleo_L_II": nucleo,
        "imagen_puertos": imagen,
        "fantasma_invisible": (imagen is not None
                               and all(x == 0 for x in imagen)),
        "det_inverso": det_inverso,
        "potencia_disipada": potencia,
        "conductancias": [c["g01"], c["g02"], c["g03"],
                          c["g12"], c["g13"], c["g23"]],
        "corrientes": [c["I01"], c["I02"], c["I03"],
                       c["I12"], c["I13"], c["I23"]],
        "tensiones": [c["V0"], c["V1"], c["V2"], c["V3"]],
        "ohm_valido": all(v == 0 for v in ohm.values()),
        "kcl_valida": kcl_2 == 0 and kcl_3 == 0,
        "det_valido": residuo_det == 0,
        "cuadrado_valido": residuo_sq == 0,
        "bezout_valido": residuo_bezout == 0,
    }


def v19_normalizar_restriccion(restriccion, p):
    return tuple(
        tuple(sorted((wire, coef % p)
                     for wire, coef in (restriccion.get(campo) or [])
                     if coef % p))
        for campo in ("A", "B", "C"))


def v19_restricciones_esperadas(p, blindada):
    G = {nombre: indice for indice, nombre in enumerate(V19_NOMBRES_SCHUR)}
    restricciones = []
    for gn, inn, un, vn in V19_ARISTAS_SCHUR:
        restricciones.append({
            "A": [[G[gn], 1]],
            "B": [[G[un], 1], [G[vn], -1]],
            "C": [[G[inn], 1]],
        })
    restricciones.append({
        "A": [[G["I02"], 1], [G["I12"], 1], [G["I23"], -1]],
        "B": [[0, 1]], "C": [],
    })
    restricciones.append({
        "A": [[G["I03"], 1], [G["I13"], 1], [G["I23"], 1]],
        "B": [[0, 1]], "C": [],
    })
    restricciones.append({
        "A": [[G["g02"], 1], [G["g12"], 1], [G["g23"], 1]],
        "B": [[G["g03"], 1], [G["g13"], 1], [G["g23"], 1]],
        "C": [[G["det"], 1], [G["sq23"], 1]],
    })
    restricciones.append({
        "A": [[G["g23"], 1]], "B": [[G["g23"], 1]],
        "C": [[G["sq23"], 1]],
    })
    restricciones.append({
        "A": [[G["V0"], 1]], "B": [[0, 1]], "C": [],
    })
    restricciones.append({
        "A": [[G["one"], -1], [G["V1"], 1]], "B": [[0, 1]], "C": [],
    })
    if blindada:
        restricciones.append({
            "A": [[G["det"], 1]], "B": [[G["invd"], 1]],
            "C": [[G["one"], 1]],
        })
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v19_monico(polinomio, p):
    if not polinomio:
        return ()
    clave = max(polinomio)
    escala = pow(polinomio[clave] % p, p - 2, p)
    return tuple(sorted((monomio, coef % p * escala % p)
                        for monomio, coef in polinomio.items()
                        if coef % p))


def v19_en_span(objetivo, generadores, p):
    monomios = sorted({monomio for f in generadores + [objetivo]
                       for monomio in f})
    indice = {monomio: i for i, monomio in enumerate(monomios)}

    def vector(f):
        fila = [0] * len(monomios)
        for monomio, coef in f.items():
            fila[indice[monomio]] = coef % p
        return fila

    filas = [vector(f) for f in generadores if f]
    objetivo_fila = vector(objetivo)
    r = rango(filas, p) if filas else 0
    aumentada = (rango(filas + [objetivo_fila], p) if filas
                 else (0 if not any(objetivo_fila) else 1))
    return r == aumentada


def v19_wtns_bytes(field_size, p, testigo):
    cabecera = (field_size.to_bytes(4, "little")
                + p.to_bytes(field_size, "little")
                + len(testigo).to_bytes(4, "little"))
    cuerpo = b"".join(valor.to_bytes(field_size, "little")
                      for valor in testigo)
    partes = [b"wtns", (2).to_bytes(4, "little"),
              (2).to_bytes(4, "little")]
    for tipo, datos in ((1, cabecera), (2, cuerpo)):
        partes.append(tipo.to_bytes(4, "little"))
        partes.append(len(datos).to_bytes(8, "little"))
        partes.append(datos)
    return b"".join(partes)


def v19_auditar_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v19_residuos_schur(cables, testigo, p)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    bezout = v11_restriccion_r1cs(
        {"A": [[cables["det"], 1]], "B": [[cables["invd"], 1]],
         "C": [[cables["one"], 1]]}, n_wires, p)
    monico = v19_monico(bezout, p)
    en_generadores = monico in [v19_monico(g, p)
                                for g in generadores if g]
    en_span = v19_en_span(bezout, generadores, p)
    sellado = bool(en_generadores or en_span)
    det = residuos["det_testigo"]
    certificado = bool(
        sellado and det % p and det * residuos["det_inverso"] % p == 1
        and residuos["bezout"] == 0)

    fantasma = None
    alterno = None
    res_fantasma = None
    res_alterno = None
    wtns_hex = None
    wtns_sha = None
    reparsea = False
    satisface = False
    alterno_satisface = False
    frontera = False
    internos = False
    if not sellado:
        fantasma = v19_testigo_resonante(p, 1)
        alterno = v19_testigo_resonante(p, 0)
        sistema = generadores + [
            p_restar(p_variable(0, n_wires),
                     p_constante(1, n_wires, p), p)]
        satisface = all(v11_evaluar(f, fantasma, p) == 0
                        for f in sistema)
        alterno_satisface = all(v11_evaluar(f, alterno, p) == 0
                                for f in sistema)
        bytes_wtns = v19_wtns_bytes(binario["field_size"], p, fantasma)
        wtns_hex = bytes_wtns.hex()
        wtns_sha = hashlib.sha256(bytes_wtns).hexdigest()
        reparsea = (rb_parsear_wtns(bytes_wtns)["witness"] == fantasma)
        res_fantasma = v19_residuos_schur(cables, fantasma, p)
        res_alterno = v19_residuos_schur(cables, alterno, p)
        frontera = all(fantasma[cables[nombre]] == alterno[cables[nombre]]
                       for nombre in ("V0", "V1", "I01", "det"))
        internos = any(fantasma[cables[nombre]]
                       != alterno[cables[nombre]]
                       for nombre in ("V2", "V3", "I02", "I03",
                                      "I12", "I13"))

    return {
        "metodo": "auditoria_simanzik_whitney_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V19_NOMBRES_SCHUR),
        "cables": cables,
        "witness_original": testigo,
        "residuos": {
            "ohm": residuos["ohm"],
            "kcl_nodo_2": residuos["kcl_nodo_2"],
            "kcl_nodo_3": residuos["kcl_nodo_3"],
            "determinante": residuos["determinante"],
            "cuadrado": residuos["cuadrado"],
            "bezout": residuos["bezout"],
            "ohm_valido": residuos["ohm_valido"],
            "kcl_valida": residuos["kcl_valida"],
            "det_valido": residuos["det_valido"],
            "cuadrado_valido": residuos["cuadrado_valido"],
        },
        "conductancias_originales": residuos["conductancias"],
        "corrientes_originales": residuos["corrientes"],
        "tensiones_originales": residuos["tensiones"],
        "det_original": det,
        "det_calculado": residuos["det_calculado"],
        "sq23_original": residuos["sq23_testigo"],
        "L_II_original": residuos["L_II"],
        "rango_L_II": residuos["rango_L_II"],
        "nulidad_L_II": residuos["nulidad_L_II"],
        "nucleo_L_II": residuos["nucleo_L_II"],
        "imagen_puertos_kernel": residuos["imagen_puertos"],
        "potencia_disipada": residuos["potencia_disipada"],
        "bezout_en_generadores": en_generadores,
        "bezout_en_span": en_span,
        "bezout_sellado": sellado,
        "certificado_bezout": certificado,
        "det_inverso": residuos["det_inverso"],
        "dimension_fibra_schur": 0 if sellado else 1,
        "multiplicidad_schur": 1 if sellado else None,
        "testigo_resonante": fantasma,
        "testigo_resonante_alterno": alterno,
        "residuos_resonante": (None if res_fantasma is None else {
            "det_testigo": res_fantasma["det_testigo"],
            "sq23_testigo": res_fantasma["sq23_testigo"],
            "rango_L_II": res_fantasma["rango_L_II"],
            "nulidad_L_II": res_fantasma["nulidad_L_II"],
            "nucleo_L_II": res_fantasma["nucleo_L_II"],
            "imagen_puertos": res_fantasma["imagen_puertos"],
            "potencia_disipada": res_fantasma["potencia_disipada"],
        }),
        "wtns_resonante_hex": wtns_hex,
        "wtns_resonante_sha256": wtns_sha,
        "resonante_reparsea": reparsea,
        "resonante_satisface_r1cs": satisface,
        "alterno_satisface_r1cs": alterno_satisface,
        "frontera_invariante": frontera,
        "internos_distintos": internos,
        "hay_resonancia": bool(not sellado and satisface),
        "num_testigos_resonantes": 0 if fantasma is None else 2,
        "clasificacion": ("schur_no_singular" if sellado
                          else "vulnerable_resonancia_schur"),
        "rc": 0 if sellado else 2,
        "verificado": True,
    }


def v19_verificar_r1cs(entradas, fallos):
    etiqueta = "simanzik_whitney/r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("simanzik_whitney_sellada_bn254" if blindada
                           else "simanzik_whitney_resonante_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != 20:
            fallos.append("%s: el modulo no tiene 20 cables" % sub)
            continue
        if (binario["n_pub_out"], binario["n_pub_in"],
                binario["n_prv_in"]) != (1, 0, 18):
            fallos.append("%s: la descomposicion de cables no coincide"
                          % sub)
        esperados = [{"id": i, "wire": i, "componente": 0,
                      "nombre": V19_NOMBRES_SCHUR[i]}
                     for i in range(20)]
        if simbolos != esperados:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        if binario["n_constraints"] != (13 if blindada else 12):
            fallos.append("%s: numero de restricciones invalido" % sub)
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v19_restricciones_esperadas(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        if len(testigo) != 20 or testigo != v19_testigo_fisico(p):
            fallos.append("%s: el testigo fisico no recomputa" % sub)
            continue
        sistema = [v11_restriccion_r1cs(r, 20, p)
                   for r in binario["restricciones"]]
        sistema.append(p_restar(p_variable(0, 20),
                                p_constante(1, 20, p), p))
        if any(v11_evaluar(f, testigo, p) != 0 for f in sistema):
            fallos.append("%s: el testigo fisico no satisface el .r1cs"
                          % sub)
            continue
        esperado = v19_auditar_esperado(binario, simbolos, wtns, blindada)
        if resultado != esperado:
            fallos.append("%s: el resultado no recomputa" % sub)
            continue
        if resultado.get("rc") != (0 if blindada else 2):
            fallos.append("%s: el RC declarado no coincide" % sub)
        if resultado.get("det_original") != 8:
            fallos.append("%s: el determinante fisico no es 8" % sub)
        if resultado.get("nulidad_L_II") != 0:
            fallos.append("%s: el testigo fisico no es no singular" % sub)
        if resultado.get("potencia_disipada") != 2:
            fallos.append("%s: la potencia fisica no es 2" % sub)
        if blindada:
            if resultado.get("clasificacion") != "schur_no_singular":
                fallos.append("%s: la clasificacion sellada no coincide"
                              % sub)
            if resultado.get("certificado_bezout") is not True:
                fallos.append("%s: falta el certificado de Bezout" % sub)
            if resultado.get("bezout_sellado") is not True:
                fallos.append("%s: el modelo sellado no contiene Bezout"
                              % sub)
            if resultado.get("testigo_resonante") is not None:
                fallos.append("%s: un modelo sellado declara resonancia"
                              % sub)
            if resultado.get("num_testigos_resonantes") != 0:
                fallos.append("%s: el recuento resonante no es cero" % sub)
        else:
            if resultado.get("clasificacion") != (
                    "vulnerable_resonancia_schur"):
                fallos.append("%s: la clasificacion resonante no coincide"
                              % sub)
            if resultado.get("bezout_sellado") is not False:
                fallos.append("%s: el modelo vulnerable contiene Bezout"
                              % sub)
            if resultado.get("hay_resonancia") is not True:
                fallos.append("%s: no se declara resonancia" % sub)
            if resultado.get("num_testigos_resonantes") != 2:
                fallos.append("%s: el recuento resonante no es dos" % sub)
            residuos = resultado.get("residuos_resonante")
            if not isinstance(residuos, dict):
                fallos.append("%s: falta el testigo resonante" % sub)
            else:
                if residuos.get("det_testigo") != 0:
                    fallos.append("%s: el testigo resonante no tiene det 0"
                                  % sub)
                if residuos.get("nulidad_L_II") != 1:
                    fallos.append("%s: la resonancia no tiene nulidad 1"
                                  % sub)
                if residuos.get("nucleo_L_II") != [1, 1]:
                    fallos.append("%s: el nucleo de Schur no es (1, 1)"
                                  % sub)
                if residuos.get("imagen_puertos") != [0, 0]:
                    fallos.append("%s: el fantasma no es invisible" % sub)
                if residuos.get("potencia_disipada") != 0:
                    fallos.append("%s: el fantasma disipa potencia" % sub)
            if resultado.get("frontera_invariante") is not True:
                fallos.append("%s: la frontera no es invariante" % sub)
            if resultado.get("internos_distintos") is not True:
                fallos.append("%s: el estado interno no es maleable" % sub)
            if resultado.get("resonante_satisface_r1cs") is not True:
                fallos.append("%s: el testigo resonante no satisface"
                              % sub)
            if resultado.get("alterno_satisface_r1cs") is not True:
                fallos.append("%s: el testigo alterno no satisface" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if nombres != {"simanzik_whitney_sellada_bn254",
                   "simanzik_whitney_resonante_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


def v19_verificar_simanzik_whitney(bloque, fallos):
    etiqueta = "simanzik_whitney"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    if set(bloque) != {"teoria", "r1cs"}:
        fallos.append("%s: faltan o sobran secciones" % etiqueta)
    v19_verificar_teoria(bloque.get("teoria"), fallos)
    v19_verificar_r1cs(bloque.get("r1cs"), fallos)


# ---------------------------------------------------------------------------
# v20: H_ZK_39 (Tutte bivariado, dualidad de Whitney y flujos F_p) y
#      H_ZK_40 (R1CS de flujos nulos en ningun lugar sobre K4).
# ---------------------------------------------------------------------------

V20_ARISTAS_K4 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
V20_ROTACION_K4 = ((1, 2, 3), (0, 3, 2), (0, 1, 3), (0, 2, 1))
V20_ARISTAS_C3 = ((0, 1), (0, 2), (1, 2))
V20_ROTACION_C3 = ((1, 2), (2, 0), (0, 1))
V20_ARISTAS_B3 = ((0, 1), (0, 1), (0, 1))
V20_ARISTAS_K13 = ((0, 1), (0, 2), (0, 3))
V20_ROTACION_K13 = ((1, 2, 3), (0,), (0,), (0,))
V20_ARISTAS_L3 = ((0, 0), (0, 0), (0, 0))
V20_ARISTAS_C4 = ((0, 1), (1, 2), (2, 3), (3, 0))
V20_ROTACION_C4 = ((1, 3), (2, 0), (3, 1), (0, 2))
V20_ARISTAS_W = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3))
V20_ROTACION_W = ((1, 2), (2, 3, 0), (0, 3, 1), (1, 2))
V20_ARISTAS_PATA = ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5),
                    (2, 3))
V20_GRAFOS = {
    "K4": (4, V20_ARISTAS_K4, V20_ROTACION_K4),
    "C3": (3, V20_ARISTAS_C3, V20_ROTACION_C3),
    "B3": (2, V20_ARISTAS_B3, None),
    "K13": (4, V20_ARISTAS_K13, V20_ROTACION_K13),
    "L3": (1, V20_ARISTAS_L3, None),
    "C4": (4, V20_ARISTAS_C4, V20_ROTACION_C4),
    "W": (4, V20_ARISTAS_W, V20_ROTACION_W),
    "Pata": (6, V20_ARISTAS_PATA, None),
}
V20_PARES_DUALES = ("K4", "C3", "K13", "C4", "W")
V20_PRIMO_FLUJOS = 5
V20_NOMBRES_FLUJOS = (
    "one", "f01", "f02", "f03", "f12", "f13", "f23",
    "nu01", "nu02", "nu03", "nu12", "nu13", "nu23",
)
V20_ARISTAS_FLUJOS = (
    (0, 1, "f01"), (0, 2, "f02"), (0, 3, "f03"),
    (1, 2, "f12"), (1, 3, "f13"), (2, 3, "f23"),
)
V20_NODOS_FLUJOS = 4

V20_MEMO_TUTTE = {}


def v20_raices(nodos, aristas):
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


def v20_componentes(nodos, aristas):
    return len(set(v20_raices(nodos, aristas)))


def v20_es_puente(nodos, aristas, indice):
    u, v = aristas[indice]
    if u == v:
        return False
    antes = v20_componentes(nodos, aristas)
    despues = v20_componentes(
        nodos, [arista for k, arista in enumerate(aristas) if k != indice])
    return despues == antes + 1


def v20_contratar(nodos, aristas, indice):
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


def v20_clave_componente(vertices, aristas):
    vertices = sorted(vertices)
    conjunto = set(vertices)
    propias = [(u, v) for (u, v) in aristas
               if u in conjunto and v in conjunto]
    mejor = None
    for perm in itertools.permutations(vertices):
        mapa = {viejo: nuevo for nuevo, viejo in enumerate(perm)}
        etiquetadas = sorted(
            (min(mapa[u], mapa[v]), max(mapa[u], mapa[v]))
            for u, v in propias)
        clave = tuple(etiquetadas)
        if mejor is None or clave < mejor:
            mejor = clave
    return mejor


def v20_clave_canonica(nodos, aristas):
    raices = v20_raices(nodos, aristas)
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
        componentes.append(v20_clave_componente(vertices, propias))
    componentes.sort()
    return tuple(componentes)


def v20_sumar(a, b):
    resultado = dict(a)
    for monomio, coeficiente in b.items():
        resultado[monomio] = resultado.get(monomio, 0) + coeficiente
        if not resultado[monomio]:
            del resultado[monomio]
    return resultado


def v20_desplazar(polinomio, x=0, y=0):
    return {(i + x, j + y): coeficiente
            for (i, j), coeficiente in polinomio.items()
            if coeficiente}


def v20_evaluar(polinomio, x, y):
    total = Fraction(0)
    for (i, j), coeficiente in polinomio.items():
        total += (Fraction(coeficiente) * Fraction(x) ** i
                  * Fraction(y) ** j)
    return total


def v20_serializar(polinomio):
    return [[i, j, coeficiente]
            for (i, j), coeficiente in sorted(polinomio.items())
            if coeficiente]


def v20_intercambiar(polinomio):
    return {(j, i): coeficiente
            for (i, j), coeficiente in polinomio.items()}


def v20_tutte(nodos, aristas):
    aristas = list(aristas)
    clave = v20_clave_canonica(nodos, aristas)
    if clave in V20_MEMO_TUTTE:
        return dict(V20_MEMO_TUTTE[clave])
    if not aristas:
        resultado = {(0, 0): 1}
    else:
        u, v = aristas[0]
        if u == v:
            resultado = v20_desplazar(
                v20_tutte(nodos, aristas[1:]), y=1)
        elif v20_es_puente(nodos, aristas, 0):
            nodos_c, aristas_c = v20_contratar(nodos, aristas, 0)
            resultado = v20_desplazar(
                v20_tutte(nodos_c, aristas_c), x=1)
        else:
            borrada = v20_tutte(nodos, aristas[1:])
            nodos_c, aristas_c = v20_contratar(nodos, aristas, 0)
            resultado = v20_sumar(borrada, v20_tutte(nodos_c, aristas_c))
    V20_MEMO_TUTTE[clave] = dict(resultado)
    return resultado


def v20_subconjuntos(aristas):
    for mascara in range(1 << len(aristas)):
        yield [aristas[k] for k in range(len(aristas)) if mascara >> k & 1]


def v20_aciclico(nodos, aristas):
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


def v20_conexo(nodos, aristas):
    if nodos == 0:
        return True
    return len(set(v20_raices(nodos, aristas))) == 1


def v20_contar_arboles(nodos, aristas):
    return sum(1 for sub in v20_subconjuntos(aristas)
               if len(sub) == nodos - 1 and v20_conexo(nodos, sub))


def v20_contar_bosques(nodos, aristas):
    return sum(1 for sub in v20_subconjuntos(aristas)
               if v20_aciclico(nodos, sub))


def v20_contar_conexos(nodos, aristas):
    return sum(1 for sub in v20_subconjuntos(aristas)
               if v20_conexo(nodos, sub))


def v20_dir_aciclico(nodos, dirigidas):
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


def v20_fuertemente_conexo(nodos, dirigidas):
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


def v20_contar_orientaciones_aciclicas(nodos, aristas):
    total = 0
    for bits in itertools.product((0, 1), repeat=len(aristas)):
        dirigidas = [(u, v) if bit else (v, u)
                     for (u, v), bit in zip(aristas, bits)]
        if v20_dir_aciclico(nodos, dirigidas):
            total += 1
    return total


def v20_contar_totalmente_ciclicas(nodos, aristas):
    total = 0
    for bits in itertools.product((0, 1), repeat=len(aristas)):
        dirigidas = [(u, v) if bit else (v, u)
                     for (u, v), bit in zip(aristas, bits)]
        if v20_fuertemente_conexo(nodos, dirigidas):
            total += 1
    return total


def v20_kcl(nodos, aristas, flujo, p):
    residuos = [0] * nodos
    for (u, v), valor in zip(aristas, flujo):
        residuos[u] = (residuos[u] + valor) % p
        residuos[v] = (residuos[v] - valor) % p
    return residuos


def v20_contar_flujos(nodos, aristas, p):
    total = 0
    for flujo in itertools.product(range(p), repeat=len(aristas)):
        if any(valor == 0 for valor in flujo):
            continue
        if all(residuo == 0
               for residuo in v20_kcl(nodos, aristas, flujo, p)):
            total += 1
    return total


def v20_flujos_de_tutte(polinomio, nodos, aristas, p):
    signo = (-1) ** (len(aristas) - nodos + v20_componentes(nodos, aristas))
    return signo * int(v20_evaluar(polinomio, 0, 1 - p))


def v20_puentes(nodos, aristas):
    return [indice for indice in range(len(aristas))
            if v20_es_puente(nodos, aristas, indice)]


def v20_dardos(aristas):
    dardo = {}
    for indice, (u, v) in enumerate(aristas):
        if u == v:
            raise ValueError("el sistema de rotacion no admite lazos")
        dardo[(u, v)] = 2 * indice
        dardo[(v, u)] = 2 * indice + 1
    return dardo, [d ^ 1 for d in range(2 * len(aristas))]


def v20_sigma(nodos, aristas, rotacion):
    dardo, _ = v20_dardos(aristas)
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
        for k, d in enumerate(dardos_vertice):
            sigma[d] = dardos_vertice[(k + 1) % len(dardos_vertice)]
    if any(s is None for s in sigma):
        raise ValueError("rotacion incompleta")
    return sigma


def v20_caras(sigma, alpha):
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


def v20_dual(nodos, aristas, rotacion):
    sigma = v20_sigma(nodos, aristas, rotacion)
    _, alpha = v20_dardos(aristas)
    caras, cara_de, phi = v20_caras(sigma, alpha)
    dual_aristas = [(cara_de[2 * e], cara_de[2 * e + 1])
                    for e in range(len(aristas))]
    dual_rotacion = [[cara_de[alpha[d]] for d in ciclo]
                     for ciclo in caras]
    return {"nodos": len(caras), "aristas": dual_aristas,
            "rotacion": dual_rotacion, "sigma": phi}


def v20_grados(nodos, aristas):
    grados = [0] * nodos
    for u, v in aristas:
        if u == v:
            grados[u] += 2
        else:
            grados[u] += 1
            grados[v] += 1
    return grados


def v20_informe_grafo(nodos, aristas, p, con_orientaciones=True):
    polinomio = v20_tutte(nodos, aristas)
    flujos = v20_contar_flujos(nodos, aristas, p)
    flujos_tutte = v20_flujos_de_tutte(polinomio, nodos, aristas, p)
    informe = {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": v20_componentes(nodos, aristas),
        "puentes": v20_puentes(nodos, aristas),
        "polinomio": v20_serializar(polinomio),
        "T_1_1": int(v20_evaluar(polinomio, 1, 1)),
        "T_2_1": int(v20_evaluar(polinomio, 2, 1)),
        "T_1_2": int(v20_evaluar(polinomio, 1, 2)),
        "T_2_0": int(v20_evaluar(polinomio, 2, 0)),
        "T_0_2": int(v20_evaluar(polinomio, 0, 2)),
        "flujos_F_p": flujos,
        "tutte_flujos_F_p": flujos_tutte,
        "identidad_flujos": flujos == flujos_tutte,
    }
    if con_orientaciones:
        informe["arboles"] = v20_contar_arboles(nodos, aristas)
        informe["bosques"] = v20_contar_bosques(nodos, aristas)
        informe["conexos"] = v20_contar_conexos(nodos, aristas)
        informe["orientaciones_aciclicas"] = (
            v20_contar_orientaciones_aciclicas(nodos, aristas))
        informe["orientaciones_totalmente_ciclicas"] = (
            v20_contar_totalmente_ciclicas(nodos, aristas))
        informe["identidad_arboles"] = informe["arboles"] == informe["T_1_1"]
        informe["identidad_bosques"] = informe["bosques"] == informe["T_2_1"]
        informe["identidad_conexos"] = informe["conexos"] == informe["T_1_2"]
        informe["identidad_aciclicas"] = (
            informe["orientaciones_aciclicas"] == informe["T_2_0"])
        informe["identidad_totalmente_ciclicas"] = (
            informe["orientaciones_totalmente_ciclicas"]
            == informe["T_0_2"])
    return informe


def v20_informe_dual(nombre, p):
    nodos, aristas, rotacion = V20_GRAFOS[nombre]
    dual = v20_dual(nodos, aristas, rotacion)
    polinomio = v20_tutte(nodos, aristas)
    polinomio_dual = v20_tutte(dual["nodos"], dual["aristas"])
    return {
        "G": nombre,
        "dual_nodos": dual["nodos"],
        "dual_aristas": [list(arista) for arista in dual["aristas"]],
        "dual_grados": sorted(v20_grados(dual["nodos"], dual["aristas"])),
        "polinomio_dual": v20_serializar(polinomio_dual),
        "intercambio": v20_serializar(v20_intercambiar(polinomio)),
        "identidad": polinomio_dual == v20_intercambiar(polinomio),
        "dual_simple": (len(set((min(u, v), max(u, v))
                               for u, v in dual["aristas"]))
                        == len(dual["aristas"])
                        and all(u != v for u, v in dual["aristas"])),
    }


def v20_teoria_esperada():
    p = V20_PRIMO_FLUJOS
    V20_MEMO_TUTTE.clear()
    grafos = {}
    for nombre in ("K4", "C3", "B3", "K13", "L3", "C4", "W", "Pata"):
        nodos, aristas, _ = V20_GRAFOS[nombre]
        grafos[nombre] = v20_informe_grafo(
            nodos, aristas, p, con_orientaciones=nombre != "L3")
    dualidad = {nombre: v20_informe_dual(nombre, p)
                for nombre in V20_PARES_DUALES}
    return {
        "metodo": "tutte_polinomio_dualidad_flujos",
        "p": p,
        "grafos": grafos,
        "dualidad": dualidad,
        "verificado": True,
    }


def v20_verificar_teoria(teoria, fallos):
    etiqueta = "tutte_y_flujos_fp/teoria"
    if not isinstance(teoria, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    p = teoria.get("p")
    if type(p) is not int or p != V20_PRIMO_FLUJOS:
        fallos.append("%s: el primo de flujos no es 5" % etiqueta)
        return
    esperado = v20_teoria_esperada()
    if teoria != esperado:
        for clave in sorted(set(esperado) | set(teoria)):
            if teoria.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
    grafos = teoria.get("grafos")
    if isinstance(grafos, dict):
        k4 = grafos.get("K4")
        if isinstance(k4, dict):
            if k4.get("polinomio") != [[0, 1, 2], [0, 2, 3], [0, 3, 1],
                                       [1, 0, 2], [1, 1, 4], [2, 0, 3],
                                       [3, 0, 1]]:
                fallos.append("%s: el polinomio de K4 no coincide"
                              % etiqueta)
            if k4.get("T_1_1") != 16 or k4.get("arboles") != 16:
                fallos.append("%s: K4 no tiene 16 arboles" % etiqueta)
            if k4.get("T_2_1") != 38 or k4.get("T_1_2") != 38:
                fallos.append("%s: las evaluaciones (2,1) y (1,2) no son 38"
                              % etiqueta)
            if (k4.get("T_2_0") != 24 or k4.get("T_0_2") != 24
                    or k4.get("flujos_F_p") != 24):
                fallos.append("%s: K4 no tiene 24 orientaciones/flujos"
                              % etiqueta)
        pata = grafos.get("Pata")
        if isinstance(pata, dict):
            if not pata.get("puentes"):
                fallos.append("%s: la pata no declara su puente" % etiqueta)
            if pata.get("flujos_F_p") != 0:
                fallos.append("%s: la pata no anula los flujos" % etiqueta)
    dualidad = teoria.get("dualidad")
    if isinstance(dualidad, dict):
        for nombre in V20_PARES_DUALES:
            informe = dualidad.get(nombre)
            if not isinstance(informe, dict):
                fallos.append("%s: falta el dual de %s"
                              % (etiqueta, nombre))
            elif informe.get("identidad") is not True:
                fallos.append("%s: la dualidad de Whitney falla para %s"
                              % (etiqueta, nombre))


def v20_flujo_a_testigo(p, flujos):
    valores = [valor % p for valor in flujos]
    inversos = [pow(valor, p - 2, p) if valor % p else 1
                for valor in valores]
    return [1] + valores + inversos


def v20_testigo_valido(p):
    return v20_flujo_a_testigo(p, [3, -1, -2, 4, -1, 3])


def v20_testigo_forjado(p):
    return v20_flujo_a_testigo(p, [3, -1, -2, 1, 2, 0])


def v20_terminos_kcl():
    filas = []
    for vertice in range(V20_NODOS_FLUJOS):
        fila = []
        for origen, destino, nombre in V20_ARISTAS_FLUJOS:
            if vertice == origen:
                fila.append((V20_NOMBRES_FLUJOS.index(nombre), 1))
            elif vertice == destino:
                fila.append((V20_NOMBRES_FLUJOS.index(nombre), -1))
        filas.append(fila)
    return filas


def v20_restricciones_esperadas(p, blindada):
    G = {nombre: indice for indice, nombre in enumerate(V20_NOMBRES_FLUJOS)}
    restricciones = []
    for fila in v20_terminos_kcl():
        coeficientes = {}
        for cable, valor in fila:
            coeficientes[cable] = (coeficientes.get(cable, 0) + valor) % p
        restricciones.append({
            "A": [[cable, valor]
                  for cable, valor in sorted(coeficientes.items())
                  if valor % p],
            "B": [[0, 1]], "C": [],
        })
    if blindada:
        for _, _, nombre in V20_ARISTAS_FLUJOS:
            restricciones.append({
                "A": [[G[nombre], 1]],
                "B": [[G["nu" + nombre[1:]], 1]],
                "C": [[G["one"], 1]],
            })
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v20_residuos_flujos(cables, testigo, p):
    c = {nombre: testigo[cables[nombre]] % p
         for nombre in V20_NOMBRES_FLUJOS}
    kcl = {}
    for vertice in range(V20_NODOS_FLUJOS):
        residuo = 0
        for origen, destino, nombre in V20_ARISTAS_FLUJOS:
            if vertice == origen:
                residuo += c[nombre]
            elif vertice == destino:
                residuo -= c[nombre]
        kcl["nodo_%d" % vertice] = residuo % p
    bezout = {}
    for _, _, nombre in V20_ARISTAS_FLUJOS:
        bezout[nombre] = (
            c[nombre] * c["nu" + nombre[1:]] - c["one"]) % p
    flujos = [c[nombre] for _, _, nombre in V20_ARISTAS_FLUJOS]
    inversos = [c["nu" + nombre[1:]] for _, _, nombre in V20_ARISTAS_FLUJOS]
    return {
        "kcl": kcl,
        "bezout": bezout,
        "flujos": flujos,
        "inversos": inversos,
        "kcl_valida": all(valor == 0 for valor in kcl.values()),
        "bezout_valido": all(valor == 0 for valor in bezout.values()),
        "flujo_sin_ceros": all(valor % p for valor in flujos),
        "num_ceros": sum(1 for valor in flujos if valor % p == 0),
    }


def v20_rango_incidencia(p):
    nodos = V20_NODOS_FLUJOS
    columnas = len(V20_ARISTAS_FLUJOS)
    matriz = [[0] * columnas for _ in range(nodos)]
    for columna, (origen, destino, _) in enumerate(V20_ARISTAS_FLUJOS):
        matriz[origen][columna] = 1
        matriz[destino][columna] = -1
    return rango(matriz, p)


def v20_polonomio_bezout(nombre, n_wires, p):
    G = {clave: indice for indice, clave in enumerate(V20_NOMBRES_FLUJOS)}
    return v11_restriccion_r1cs(
        {"A": [[G[nombre], 1]],
         "B": [[G["nu" + nombre[1:]], 1]],
         "C": [[G["one"], 1]]}, n_wires, p)


def v20_wtns_bytes(field_size, p, testigo):
    cabecera = (field_size.to_bytes(4, "little")
                + p.to_bytes(field_size, "little")
                + len(testigo).to_bytes(4, "little"))
    cuerpo = b"".join(valor.to_bytes(field_size, "little")
                      for valor in testigo)
    partes = [b"wtns", (2).to_bytes(4, "little"),
              (2).to_bytes(4, "little")]
    for tipo, datos in ((1, cabecera), (2, cuerpo)):
        partes.append(tipo.to_bytes(4, "little"))
        partes.append(len(datos).to_bytes(8, "little"))
        partes.append(datos)
    return b"".join(partes)


def v20_satisfaccion(binario, testigo):
    p = binario["p"]
    n_wires = binario["n_wires"]
    for restriccion in binario["restricciones"]:
        f = v11_restriccion_r1cs(restriccion, n_wires, p)
        if v11_evaluar(f, testigo, p) != 0:
            return False
    return True


def v20_auditar_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v20_residuos_flujos(cables, testigo, p)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    sellos = {}
    for _, _, nombre in V20_ARISTAS_FLUJOS:
        bezout = v20_polonomio_bezout(nombre, n_wires, p)
        en_generadores = v19_monico(bezout, p) in monicos
        en_span = v19_en_span(bezout, generadores, p)
        sellos[nombre] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellado": bool(en_generadores or en_span),
        }
    bezout_sellado = all(sello["sellado"] for sello in sellos.values())

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if bezout_sellado:
        certificado = bool(
            residuos["flujo_sin_ceros"] and residuos["bezout_valido"])
    else:
        certificado = False
        testigo_forjado = v20_testigo_forjado(p)
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        wtns_forjado = v20_wtns_bytes(
            binario["field_size"], p, testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = rb_parsear_wtns(wtns_forjado)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = v20_residuos_flujos(
            cables, testigo_forjado, p)

    return {
        "metodo": "auditoria_tutte_flujos_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V20_NOMBRES_FLUJOS),
        "cables": cables,
        "aristas": [[origen, destino, nombre]
                    for origen, destino, nombre in V20_ARISTAS_FLUJOS],
        "rango_incidencia": v20_rango_incidencia(p),
        "dimension_ciclos": (len(V20_ARISTAS_FLUJOS)
                             - v20_rango_incidencia(p)),
        "witness_original": testigo,
        "flujos_originales": residuos["flujos"],
        "inversos_originales": residuos["inversos"],
        "residuos": {
            "kcl": residuos["kcl"],
            "bezout": residuos["bezout"],
            "kcl_valida": residuos["kcl_valida"],
            "bezout_valido": residuos["bezout_valido"],
        },
        "flujo_sin_ceros": residuos["flujo_sin_ceros"],
        "num_ceros": residuos["num_ceros"],
        "sellos_bezout": sellos,
        "bezout_sellado": bezout_sellado,
        "certificado_bezout": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "kcl": residuos_forjado["kcl"],
            "bezout": residuos_forjado["bezout"],
            "flujos": residuos_forjado["flujos"],
            "kcl_valida": residuos_forjado["kcl_valida"],
            "num_ceros": residuos_forjado["num_ceros"],
            "flujo_sin_ceros": residuos_forjado["flujo_sin_ceros"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not bezout_sellado and forjado_satisface),
        "num_aristas_muertas": (0 if residuos_forjado is None
                                else residuos_forjado["num_ceros"]),
        "clasificacion": ("flujo_valido_sin_ceros" if bezout_sellado
                          else "vulnerable_flujo_con_ceros"),
        "rc": 0 if bezout_sellado else 2,
        "verificado": True,
    }


def v20_verificar_r1cs(entradas, fallos):
    etiqueta = "tutte_y_flujos_fp/r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_flujos_sellada_bn254" if blindada
                           else "tutte_flujos_forjable_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != 13:
            fallos.append("%s: el modulo no tiene 13 cables" % sub)
            continue
        if (binario["n_pub_out"], binario["n_pub_in"],
                binario["n_prv_in"]) != (1, 0, 11):
            fallos.append("%s: la descomposicion de cables no coincide"
                          % sub)
        esperados = [{"id": i, "wire": i, "componente": 0,
                      "nombre": V20_NOMBRES_FLUJOS[i]}
                     for i in range(13)]
        if simbolos != esperados:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        if binario["n_constraints"] != (10 if blindada else 4):
            fallos.append("%s: numero de restricciones invalido" % sub)
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v20_restricciones_esperadas(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        if len(testigo) != 13 or testigo != v20_testigo_valido(p):
            fallos.append("%s: el testigo valido no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo valido no satisface el .r1cs"
                          % sub)
            continue
        esperado = v20_auditar_esperado(binario, simbolos, wtns, blindada)
        if resultado != esperado:
            fallos.append("%s: el resultado no recomputa" % sub)
            continue
        if resultado.get("rc") != (0 if blindada else 2):
            fallos.append("%s: el RC declarado no coincide" % sub)
        if resultado.get("rango_incidencia") != 3:
            fallos.append("%s: la incidencia no tiene rango 3" % sub)
        if resultado.get("dimension_ciclos") != 3:
            fallos.append("%s: el espacio de ciclos no tiene dimension 3"
                          % sub)
        if resultado.get("flujo_sin_ceros") is not True:
            fallos.append("%s: el flujo original tiene un cero" % sub)
        if resultado.get("num_ceros") != 0:
            fallos.append("%s: el flujo original no es nulo en ningun lugar"
                          % sub)
        if blindada:
            if resultado.get("clasificacion") != "flujo_valido_sin_ceros":
                fallos.append("%s: la clasificacion sellada no coincide"
                              % sub)
            if resultado.get("bezout_sellado") is not True:
                fallos.append("%s: el modelo sellado no contiene Bezout"
                              % sub)
            if resultado.get("certificado_bezout") is not True:
                fallos.append("%s: falta el certificado de Bezout" % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo sellado admite una forja"
                              % sub)
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un modelo sellado sintetiza una forja"
                              % sub)
            if resultado.get("num_aristas_muertas") != 0:
                fallos.append("%s: el modelo sellado declara aristas "
                              "muertas" % sub)
        else:
            if resultado.get("clasificacion") != (
                    "vulnerable_flujo_con_ceros"):
                fallos.append("%s: la clasificacion forjable no coincide"
                              % sub)
            if resultado.get("bezout_sellado") is not False:
                fallos.append("%s: el modelo forjable contiene Bezout"
                              % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: no se declara la forja" % sub)
            if resultado.get("forjado_satisface_r1cs") is not True:
                fallos.append("%s: el flujo forjado no satisface" % sub)
            if resultado.get("forjado_reparsea") is not True:
                fallos.append("%s: el .wtns forjado no reparsea" % sub)
            if resultado.get("num_aristas_muertas") != 1:
                fallos.append("%s: la forja no mata una sola arista" % sub)
            residuos = resultado.get("residuos_forjado")
            if not isinstance(residuos, dict):
                fallos.append("%s: falta el testigo forjado" % sub)
            else:
                if residuos.get("flujos") != [
                        3, p - 1, p - 2, 1, 2, 0]:
                    fallos.append("%s: el flujo forjado no es "
                                  "(3,-1,-2,1,2,0)" % sub)
                if residuos.get("num_ceros") != 1:
                    fallos.append("%s: el flujo forjado no tiene un cero"
                                  % sub)
                if residuos.get("kcl_valida") is not True:
                    fallos.append("%s: el flujo forjado no conserva las KCL"
                                  % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if nombres != {"tutte_flujos_sellada_bn254",
                   "tutte_flujos_forjable_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


def v20_verificar_tutte_y_flujos(bloque, fallos):
    etiqueta = "tutte_y_flujos_fp"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    if set(bloque) != {"teoria", "r1cs"}:
        fallos.append("%s: faltan o sobran secciones" % etiqueta)
    v20_verificar_teoria(bloque.get("teoria"), fallos)
    v20_verificar_r1cs(bloque.get("r1cs"), fallos)

# ---------------------------------------------------------------------------
# v21: H_ZK_41 (cromatico planar) y H_ZK_42 (coloracion propia en R1CS).
# ---------------------------------------------------------------------------

V21_NOMBRES_COLORACION = ["one", "c0", "c1", "c2", "c3",
                          "d01", "d02", "d03", "d12", "d13", "d23"]
V21_NOMBRES_FORJABLE = ["one", "c0", "c1", "c2", "c3"]
V21_ARISTAS_COLORACION = [(0, 1, "d01"), (0, 2, "d02"), (0, 3, "d03"),
                          (1, 2, "d12"), (1, 3, "d13"), (2, 3, "d23")]
V21_PRIMO_COLORACION = 5


def v21_binomio(n, k):
    if k < 0 or k > n:
        return 0
    resultado = 1
    for j in range(k):
        resultado = resultado * (n - j) // (j + 1)
    return resultado


def v21_cromatico(nodos, aristas):
    polinomio = v20_tutte(nodos, aristas)
    componentes = v20_componentes(nodos, aristas)
    signo = (-1) ** (nodos - componentes)
    resultado = {}
    for (i, j), coeficiente in polinomio.items():
        if j:
            continue
        for k in range(i + 1):
            exponente = componentes + k
            termino = signo * coeficiente * v21_binomio(i, k) * (-1) ** k
            resultado[exponente] = resultado.get(exponente, 0) + termino
    return {e: v for e, v in resultado.items() if v}


def v21_flujos_polinomio(nodos, aristas):
    polinomio = v20_tutte(nodos, aristas)
    componentes = v20_componentes(nodos, aristas)
    signo = (-1) ** (len(aristas) - nodos + componentes)
    resultado = {}
    for (i, j), coeficiente in polinomio.items():
        if i:
            continue
        for k in range(j + 1):
            termino = signo * coeficiente * v21_binomio(j, k) * (-1) ** k
            resultado[k] = resultado.get(k, 0) + termino
    return {e: v for e, v in resultado.items() if v}


def v21_serializar_univariado(polinomio):
    return [[exponente, coeficiente]
            for exponente, coeficiente in sorted(polinomio.items())
            if coeficiente]


def v21_evaluar_univariado(polinomio, q):
    total = 0
    for exponente, coeficiente in polinomio.items():
        total += coeficiente * q ** exponente
    return total


def v21_contar_coloraciones(nodos, aristas, q):
    total = 0
    for colores in itertools.product(range(q), repeat=nodos):
        if all(colores[u] != colores[v] for u, v in aristas):
            total += 1
    return total


def v21_numero_cromatico(polinomio):
    for q in range(1, len(polinomio) + 2):
        if v21_evaluar_univariado(polinomio, q) > 0:
            return q
    return None


def v21_numero_cromatico_bruto(nodos, aristas):
    for q in range(1, nodos + 2):
        if v21_contar_coloraciones(nodos, aristas, q) > 0:
            return q
    return None


def v21_informe_cromatico(nombre):
    nodos, aristas, _ = V20_GRAFOS[nombre]
    cromatico = v21_cromatico(nodos, aristas)
    evaluaciones = {str(q): v21_evaluar_univariado(cromatico, q)
                    for q in range(1, V21_PRIMO_COLORACION + 1)}
    brutos = {str(q): v21_contar_coloraciones(nodos, aristas, q)
              for q in range(1, V21_PRIMO_COLORACION + 1)}
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": v20_componentes(nodos, aristas),
        "cromatico": v21_serializar_univariado(cromatico),
        "evaluaciones": evaluaciones,
        "conteos_brutos": brutos,
        "identidad_conteo": all(evaluaciones[q] == brutos[q]
                                for q in evaluaciones),
        "numero_cromatico": v21_numero_cromatico(cromatico),
        "numero_cromatico_bruto": v21_numero_cromatico_bruto(
            nodos, aristas),
    }


def v21_informe_dualidad_cromatica(nombre):
    nodos, aristas, rotacion = V20_GRAFOS[nombre]
    dual = v20_dual(nodos, aristas, rotacion)
    cromatico = v21_cromatico(nodos, aristas)
    flujos_dual = v21_flujos_polinomio(dual["nodos"], dual["aristas"])
    q_por_flujos = {e + 1: c for e, c in flujos_dual.items() if c}
    evaluaciones = {}
    for q in range(2, V21_PRIMO_COLORACION + 1):
        evaluaciones[str(q)] = {
            "P_G": v21_evaluar_univariado(cromatico, q),
            "q_F_dual": v21_evaluar_univariado(q_por_flujos, q),
        }
    return {
        "G": nombre,
        "dual_nodos": dual["nodos"],
        "dual_aristas": [list(arista) for arista in dual["aristas"]],
        "dual_grados": sorted(v20_grados(dual["nodos"], dual["aristas"])),
        "cromatico": v21_serializar_univariado(cromatico),
        "flujos_dual": v21_serializar_univariado(flujos_dual),
        "q_por_flujos_dual": v21_serializar_univariado(q_por_flujos),
        "identidad": cromatico == q_por_flujos,
        "evaluaciones": evaluaciones,
    }


def v21_teoria_esperada():
    V20_MEMO_TUTTE.clear()
    grafos = {}
    for nombre in ("K4", "C3", "B3", "K13", "C4", "W", "Pata"):
        grafos[nombre] = v21_informe_cromatico(nombre)
    dualidad = {nombre: v21_informe_dualidad_cromatica(nombre)
                for nombre in V20_PARES_DUALES}
    return {
        "metodo": "tutte_coloracion_dualidad_planar",
        "p": V21_PRIMO_COLORACION,
        "grafos": grafos,
        "dualidad": dualidad,
        "verificado": True,
    }


def v21_verificar_teoria(teoria, fallos):
    etiqueta = "tutte_coloracion/teoria"
    if not isinstance(teoria, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v21_teoria_esperada()
    if teoria != esperado:
        for clave in sorted(set(esperado) | set(teoria)):
            if teoria.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
    grafos = teoria.get("grafos")
    if isinstance(grafos, dict):
        if set(grafos) != {"K4", "C3", "B3", "K13", "C4", "W", "Pata"}:
            fallos.append("%s: faltan o sobran grafos" % etiqueta)
        k4 = grafos.get("K4")
        if isinstance(k4, dict):
            if k4.get("cromatico") != [[1, -6], [2, 11], [3, -6], [4, 1]]:
                fallos.append("%s: P_K4 no es q(q-1)(q-2)(q-3)" % etiqueta)
            if k4.get("evaluaciones", {}).get("5") != 120:
                fallos.append("%s: P_K4(5) no es 120" % etiqueta)
            if k4.get("numero_cromatico") != 4:
                fallos.append("%s: chi(K4) no es 4" % etiqueta)
            if k4.get("numero_cromatico_bruto") != 4:
                fallos.append("%s: la fuerza bruta no da chi(K4) = 4"
                              % etiqueta)
        for nombre, informe in grafos.items():
            if not isinstance(informe, dict):
                fallos.append("%s/%s: informe invalido" % (etiqueta, nombre))
            elif informe.get("identidad_conteo") is not True:
                fallos.append("%s/%s: el cromatico no coincide con el "
                              "conteo bruto" % (etiqueta, nombre))
    dualidad = teoria.get("dualidad")
    if isinstance(dualidad, dict):
        if set(dualidad) != set(V20_PARES_DUALES):
            fallos.append("%s: faltan o sobran pares duales" % etiqueta)
        for nombre, informe in dualidad.items():
            if not isinstance(informe, dict):
                fallos.append("%s/%s: informe invalido" % (etiqueta, nombre))
                continue
            if informe.get("identidad") is not True:
                fallos.append("%s/%s: la dualidad no se certifica"
                              % (etiqueta, nombre))
            for q, valores in informe.get("evaluaciones", {}).items():
                if valores.get("P_G") != valores.get("q_F_dual"):
                    fallos.append("%s/%s: la dualidad falla en q = %s"
                                  % (etiqueta, nombre, q))


def v21_cable_coloracion(nombre):
    return V21_NOMBRES_COLORACION.index(nombre)


def v21_testigo_coloracion(p):
    colores = [0, 1, 2, 3]
    deltas = [pow((colores[u] - colores[v]) % p, p - 2, p)
              for u, v, _ in V21_ARISTAS_COLORACION]
    return [1] + colores + deltas


def v21_restricciones_esperadas(p, blindada):
    if blindada:
        restricciones = []
        for u, v, delta in V21_ARISTAS_COLORACION:
            restricciones.append({
                "A": [[v21_cable_coloracion("c%d" % u), 1],
                      [v21_cable_coloracion("c%d" % v), -1]],
                "B": [[v21_cable_coloracion(delta), 1]],
                "C": [[v21_cable_coloracion("one"), 1]],
            })
    else:
        restricciones = [{
            "A": [[v21_cable_coloracion("one"), 1]],
            "B": [[v21_cable_coloracion("one"), 1]],
            "C": [[v21_cable_coloracion("one"), 1]],
        }]
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v21_residuos_coloracion(cables, testigo, p, con_deltas):
    colores = {vertice: testigo[cables["c%d" % vertice]] % p
               for vertice in range(4)}
    deltas = ({delta: testigo[cables[delta]] % p
               for _, _, delta in V21_ARISTAS_COLORACION}
              if con_deltas else {})
    diferencias = {}
    bezout = {}
    for u, v, delta in V21_ARISTAS_COLORACION:
        diferencia = (colores[u] - colores[v]) % p
        diferencias[delta] = diferencia
        if con_deltas:
            bezout[delta] = (diferencia * deltas[delta] - 1) % p
    monocromaticas = sum(1 for valor in diferencias.values() if valor == 0)
    return {
        "colores": [colores[vertice] for vertice in range(4)],
        "deltas": ([deltas[delta] for _, _, delta in V21_ARISTAS_COLORACION]
                   if con_deltas else None),
        "diferencias": diferencias,
        "bezout": bezout,
        "bezout_valido": (all(valor == 0 for valor in bezout.values())
                          if con_deltas else False),
        "aristas_monocromaticas": monocromaticas,
        "coloracion_propia": monocromaticas == 0,
        "num_colores_distintos": len(set(colores.values())),
    }


def v21_polinomio_bezout_coloracion(delta, n_wires, p):
    u, v, _ = next(arista for arista in V21_ARISTAS_COLORACION
                   if arista[2] == delta)
    return v11_restriccion_r1cs(
        {"A": [[v21_cable_coloracion("c%d" % u), 1],
                [v21_cable_coloracion("c%d" % v), -1]],
         "B": [[v21_cable_coloracion(delta), 1]],
         "C": [[v21_cable_coloracion("one"), 1]]}, n_wires, p)


def v21_coloraciones_propias(p, k=4):
    total = 1
    for j in range(k):
        total *= p - j
    return total


def v21_auditar_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    nombres = (list(V21_NOMBRES_COLORACION) if blindada
               else list(V21_NOMBRES_FORJABLE))
    con_deltas = blindada
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v21_residuos_coloracion(cables, testigo, p, con_deltas)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    sellos = {}
    for _, _, delta in V21_ARISTAS_COLORACION:
        if con_deltas:
            bezout = v21_polinomio_bezout_coloracion(delta, n_wires, p)
            en_generadores = v19_monico(bezout, p) in monicos
            en_span = v19_en_span(bezout, generadores, p)
        else:
            en_generadores = False
            en_span = False
        sellos[delta] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellado": bool(en_generadores or en_span),
        }
    bezout_sellado = all(sello["sellado"] for sello in sellos.values())

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if bezout_sellado:
        certificado = bool(
            residuos["coloracion_propia"] and residuos["bezout_valido"])
    else:
        certificado = False
        testigo_forjado = ([1, 1, 1, 1, 1] + [1] * 6)[:len(nombres)]
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        wtns_forjado = v20_wtns_bytes(
            binario["field_size"], p, testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = rb_parsear_wtns(wtns_forjado)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = v21_residuos_coloracion(
            cables, testigo_forjado, p, con_deltas)

    return {
        "metodo": "auditoria_tutte_coloracion_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": nombres,
        "cables": cables,
        "aristas": [[u, v, delta]
                    for u, v, delta in V21_ARISTAS_COLORACION],
        "coloraciones_propias": {
            "p": p,
            "total": v21_coloraciones_propias(p),
            "q_5": 120,
        },
        "witness_original": testigo,
        "colores_originales": residuos["colores"],
        "deltas_originales": residuos["deltas"],
        "residuos": {
            "diferencias": residuos["diferencias"],
            "bezout": residuos["bezout"],
            "bezout_valido": residuos["bezout_valido"],
        },
        "coloracion_propia": residuos["coloracion_propia"],
        "aristas_monocromaticas": residuos["aristas_monocromaticas"],
        "num_colores_distintos": residuos["num_colores_distintos"],
        "sellos_bezout": sellos,
        "bezout_sellado": bezout_sellado,
        "certificado_bezout": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "colores": residuos_forjado["colores"],
            "diferencias": residuos_forjado["diferencias"],
            "bezout": residuos_forjado["bezout"],
            "aristas_monocromaticas": residuos_forjado[
                "aristas_monocromaticas"],
            "coloracion_propia": residuos_forjado["coloracion_propia"],
            "num_colores_distintos": residuos_forjado[
                "num_colores_distintos"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not bezout_sellado and forjado_satisface),
        "num_aristas_muertas": (0 if residuos_forjado is None
                                else residuos_forjado[
                                    "aristas_monocromaticas"]),
        "clasificacion": ("coloracion_propia_valida" if bezout_sellado
                          else "vulnerable_coloracion_monocromatica"),
        "rc": 0 if bezout_sellado else 2,
        "verificado": True,
    }


def v21_verificar_r1cs(entradas, fallos):
    etiqueta = "tutte_coloracion/r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_coloracion_sellada_bn254" if blindada
                           else "tutte_coloracion_forjable_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        esperados_cables = (V21_NOMBRES_COLORACION if blindada
                            else V21_NOMBRES_FORJABLE)
        if binario["n_wires"] != len(esperados_cables):
            fallos.append("%s: el numero de cables no coincide" % sub)
        if binario["n_constraints"] != (6 if blindada else 1):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados = [{"id": i, "wire": i, "componente": 0,
                      "nombre": nombre_cable}
                     for i, nombre_cable in enumerate(esperados_cables)]
        if simbolos != esperados:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v21_restricciones_esperadas(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        if len(testigo) != len(esperados_cables):
            fallos.append("%s: el testigo no tiene el numero de cables"
                          % sub)
            continue
        if blindada:
            if testigo != v21_testigo_coloracion(p):
                fallos.append("%s: el testigo valido no recomputa" % sub)
                continue
        elif testigo != [1, 0, 1, 2, 3]:
            fallos.append("%s: el testigo forjable no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v21_auditar_esperado(binario, simbolos, wtns, blindada)
        if resultado != esperado:
            fallos.append("%s: el resultado no recomputa" % sub)
            continue
        if resultado.get("coloraciones_propias", {}).get("q_5") != 120:
            fallos.append("%s: P_K4(5) no es 120" % sub)
        if blindada:
            if resultado.get("clasificacion") != "coloracion_propia_valida":
                fallos.append("%s: la clasificacion sellada no coincide"
                              % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC sellado no es 0" % sub)
            if resultado.get("coloracion_propia") is not True:
                fallos.append("%s: la coloracion sellada no es propia" % sub)
            if resultado.get("aristas_monocromaticas") != 0:
                fallos.append("%s: la coloracion sellada colapsa aristas"
                              % sub)
            if resultado.get("num_colores_distintos") != 4:
                fallos.append("%s: la coloracion sellada no usa 4 colores"
                              % sub)
            if resultado.get("certificado_bezout") is not True:
                fallos.append("%s: falta el certificado de coloracion" % sub)
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: el modelo sellado sintetizo una forja"
                              % sub)
        else:
            if resultado.get("clasificacion") != \
                    "vulnerable_coloracion_monocromatica":
                fallos.append("%s: la clasificacion forjable no coincide"
                              % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC forjable no es 2" % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: no se declara la forja" % sub)
            if resultado.get("forjado_satisface_r1cs") is not True:
                fallos.append("%s: la forja no satisface el .r1cs" % sub)
            if resultado.get("forjado_reparsea") is not True:
                fallos.append("%s: el .wtns forjado no reparsea" % sub)
            if resultado.get("num_aristas_muertas") != 6:
                fallos.append("%s: la forja no colapsa las seis aristas"
                              % sub)
            residuos = resultado.get("residuos_forjado")
            if not isinstance(residuos, dict):
                fallos.append("%s: falta el testigo forjado" % sub)
            else:
                if residuos.get("colores") != [1, 1, 1, 1]:
                    fallos.append("%s: la forja no es monocromatica" % sub)
                if residuos.get("aristas_monocromaticas") != 6:
                    fallos.append("%s: la forja no colorea mal K4" % sub)
                if residuos.get("num_colores_distintos") != 1:
                    fallos.append("%s: la forja usa mas de un color" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if nombres_vistos != {"tutte_coloracion_sellada_bn254",
                          "tutte_coloracion_forjable_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


def v21_verificar_tutte_coloracion(bloque, fallos):
    etiqueta = "tutte_coloracion"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    if set(bloque) != {"teoria", "r1cs"}:
        fallos.append("%s: faltan o sobran secciones" % etiqueta)
    v21_verificar_teoria(bloque.get("teoria"), fallos)
    v21_verificar_r1cs(bloque.get("r1cs"), fallos)


# ---------------------------------------------------------------------------
# v22: H_ZK_44 (fiabilidad de todas las terminales) y H_ZK_45 (conectividad
# de K4 sobre R1CS). Reimplementacion independiente desde el recibo.
# ---------------------------------------------------------------------------

V22_PUNTOS_FIABILIDAD = (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4))
V22_GRAFOS_FIABILIDAD = ("K4", "C3", "C4", "K13", "W", "Pata")


def v22_serializar_fraccion(valor):
    valor = Fraction(valor)
    return [valor.numerator, valor.denominator]


def v22_fiabilidad(nodos, aristas):
    total_aristas = len(aristas)
    resultado = {}
    for subconjunto in v20_subconjuntos(aristas):
        if not v20_conexo(nodos, subconjunto):
            continue
        libres = total_aristas - len(subconjunto)
        for j in range(libres + 1):
            coeficiente = v21_binomio(libres, j) * (-1) ** j
            exponente = len(subconjunto) + j
            resultado[exponente] = resultado.get(exponente, 0) + coeficiente
    return {e: c for e, c in resultado.items() if c}


def v22_fiabilidad_desde_tutte(polinomio, nodos, aristas):
    total_aristas = len(aristas)
    por_j = {}
    for (_, j), coeficiente in polinomio.items():
        por_j[j] = por_j.get(j, 0) + coeficiente
    resultado = {}
    for j, coeficiente in por_j.items():
        libres = total_aristas - nodos + 1 - j
        for k in range(libres + 1):
            exponente = nodos - 1 + k
            termino = coeficiente * v21_binomio(libres, k) * (-1) ** k
            resultado[exponente] = resultado.get(exponente, 0) + termino
    return {e: c for e, c in resultado.items() if c}


def v22_evaluar_univariado(polinomio, q):
    total = Fraction(0)
    for exponente, coeficiente in polinomio.items():
        total += Fraction(coeficiente) * Fraction(q) ** exponente
    return total


def v22_informe_fiabilidad(nombre):
    nodos, aristas, _ = V20_GRAFOS[nombre]
    polinomio = v22_fiabilidad(nodos, aristas)
    desde_tutte = v22_fiabilidad_desde_tutte(
        v20_tutte(nodos, aristas), nodos, aristas)
    evaluaciones = {}
    for punto in V22_PUNTOS_FIABILIDAD:
        clave = "%d/%d" % (punto.numerator, punto.denominator)
        evaluaciones[clave] = v22_serializar_fraccion(
            v22_evaluar_univariado(polinomio, punto))
    medio = V22_PUNTOS_FIABILIDAD[1]
    t_1_2 = int(v20_evaluar(v20_tutte(nodos, aristas), 1, 2))
    dos_e = 1 << len(aristas)
    valor_medio = v22_evaluar_univariado(polinomio, medio)
    valores = [v22_evaluar_univariado(polinomio, punto)
               for punto in V22_PUNTOS_FIABILIDAD]
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": v20_componentes(nodos, aristas),
        "fiabilidad": v21_serializar_univariado(polinomio),
        "evaluaciones": evaluaciones,
        "R_0": v22_serializar_fraccion(
            v22_evaluar_univariado(polinomio, 0)),
        "R_1": v22_serializar_fraccion(
            v22_evaluar_univariado(polinomio, 1)),
        "identidad_tutte": polinomio == desde_tutte,
        "identidad_medio": {
            "T_1_2": t_1_2,
            "dos_E": dos_e,
            "valor": v22_serializar_fraccion(valor_medio),
            "identidad": valor_medio == Fraction(t_1_2, dos_e),
        },
        "monotono": bool(0 < valores[0] < valores[1] < valores[2] < 1),
    }


def v22_teoria_fiabilidad_esperada():
    V20_MEMO_TUTTE.clear()
    grafos = {nombre: v22_informe_fiabilidad(nombre)
              for nombre in V22_GRAFOS_FIABILIDAD}
    return {
        "metodo": "tutte_fiabilidad_terminales",
        "variable": "p",
        "puntos": ["%d/%d" % (punto.numerator, punto.denominator)
                   for punto in V22_PUNTOS_FIABILIDAD],
        "grafos": grafos,
        "verificado": True,
    }


def v22_verificar_tutte_fiabilidad(bloque, fallos):
    etiqueta = "tutte_fiabilidad"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    if set(bloque) != {"metodo", "variable", "puntos", "grafos", "verificado"}:
        fallos.append("%s: faltan o sobran campos" % etiqueta)
    esperado = v22_teoria_fiabilidad_esperada()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
    grafos = bloque.get("grafos")
    if isinstance(grafos, dict):
        if set(grafos) != set(V22_GRAFOS_FIABILIDAD):
            fallos.append("%s: faltan o sobran grafos" % etiqueta)
        k4 = grafos.get("K4")
        if isinstance(k4, dict):
            if k4.get("fiabilidad") != [[3, 16], [4, -33], [5, 24], [6, -6]]:
                fallos.append("%s: R_K4 no es 16p^3-33p^4+24p^5-6p^6"
                              % etiqueta)
            if k4.get("evaluaciones", {}).get("1/2") != [19, 32]:
                fallos.append("%s: R_K4(1/2) no es 19/32" % etiqueta)
            if k4.get("identidad_medio", {}).get("T_1_2") != 38:
                fallos.append("%s: K4 no tiene 38 subgrafos conexos"
                              % etiqueta)
            if k4.get("identidad_medio", {}).get("dos_E") != 64:
                fallos.append("%s: K4 no tiene 2^6 subgrafos" % etiqueta)
        for nombre, informe in grafos.items():
            if not isinstance(informe, dict):
                fallos.append("%s/%s: informe invalido" % (etiqueta, nombre))
                continue
            if informe.get("identidad_tutte") is not True:
                fallos.append("%s/%s: la fiabilidad no coincide con Tutte"
                              % (etiqueta, nombre))
            if informe.get("identidad_medio", {}).get("identidad") is not True:
                fallos.append("%s/%s: R(1/2) no coincide con T(1,2)/2^E"
                              % (etiqueta, nombre))
            if informe.get("R_0") != [0, 1]:
                fallos.append("%s/%s: R(0) no es 0" % (etiqueta, nombre))
            if informe.get("R_1") != [1, 1]:
                fallos.append("%s/%s: R(1) no es 1" % (etiqueta, nombre))
            if informe.get("monotono") is not True:
                fallos.append("%s/%s: la fiabilidad no es monotona"
                              % (etiqueta, nombre))


V22_NOMBRES_CONECTIVIDAD = [
    "one",
    "s01", "s02", "s03", "s12", "s13", "s23",
    "f01", "f02", "f03", "f12", "f13", "f23",
]
V22_ARISTAS_CONECTIVIDAD = [
    (0, 1, "s01", "f01"), (0, 2, "s02", "f02"), (0, 3, "s03", "f03"),
    (1, 2, "s12", "f12"), (1, 3, "s13", "f13"), (2, 3, "s23", "f23"),
]
V22_NODOS_CONECTIVIDAD = 4
V22_SUMINISTRO_CONECTIVIDAD = [3, -1, -1, -1]


def v22_cable_conectividad(nombre):
    return V22_NOMBRES_CONECTIVIDAD.index(nombre)


def v22_terminos_balance_conectividad():
    filas = []
    for vertice in range(V22_NODOS_CONECTIVIDAD):
        fila = [(v22_cable_conectividad("one"),
                 -V22_SUMINISTRO_CONECTIVIDAD[vertice])]
        for origen, destino, _, flujo in V22_ARISTAS_CONECTIVIDAD:
            if vertice == origen:
                fila.append((v22_cable_conectividad(flujo), 1))
            elif vertice == destino:
                fila.append((v22_cable_conectividad(flujo), -1))
        filas.append(fila)
    return filas


def v22_restriccion_lineal(terminos, n_wires, p):
    coeficientes = {}
    for cable, valor in terminos:
        coeficientes[cable] = (coeficientes.get(cable, 0) + valor) % p
    return {
        "A": [[cable, valor] for cable, valor in sorted(coeficientes.items())
              if valor % p],
        "B": [[0, 1]],
        "C": [],
    }


def v22_restricciones_esperadas(p, blindada):
    restricciones = []
    for _, _, seleccion, _ in V22_ARISTAS_CONECTIVIDAD:
        restricciones.append({
            "A": [[v22_cable_conectividad(seleccion), 1]],
            "B": [[v22_cable_conectividad(seleccion), 1],
                  [v22_cable_conectividad("one"), -1]],
            "C": [],
        })
    for fila in v22_terminos_balance_conectividad():
        restricciones.append(v22_restriccion_lineal(fila, 13, p))
    if blindada:
        for _, _, seleccion, flujo in V22_ARISTAS_CONECTIVIDAD:
            restricciones.append({
                "A": [[v22_cable_conectividad("one"), 1],
                      [v22_cable_conectividad(seleccion), -1]],
                "B": [[v22_cable_conectividad(flujo), 1]],
                "C": [],
            })
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v22_testigo_valido():
    seleccion = [1, 1, 1, 0, 0, 0]
    return [1] + seleccion + seleccion


def v22_testigo_forjado():
    return [1] + [0] * 6 + [1, 1, 1, 0, 0, 0]


def v22_componentes_conectividad(nodos, aristas):
    padre = list(range(nodos))

    def raiz(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    for u, v in aristas:
        ru, rv = raiz(u), raiz(v)
        if ru != rv:
            padre[ru] = rv
    return len({raiz(i) for i in range(nodos)})


def v22_residuos_conectividad(cables, testigo, p):
    seleccion = {}
    flujos = {}
    for _, _, nombre_s, nombre_f in V22_ARISTAS_CONECTIVIDAD:
        seleccion[nombre_s] = testigo[cables[nombre_s]] % p
        flujos[nombre_f] = testigo[cables[nombre_f]] % p
    booleana = all(valor in (0, 1) for valor in seleccion.values())
    elegidas = [(u, v) for u, v, nombre_s, _ in V22_ARISTAS_CONECTIVIDAD
                if seleccion[nombre_s] == 1]
    componentes = v22_componentes_conectividad(
        V22_NODOS_CONECTIVIDAD, elegidas)
    balance = []
    for vertice in range(V22_NODOS_CONECTIVIDAD):
        neto = 0
        for origen, destino, _, nombre_f in V22_ARISTAS_CONECTIVIDAD:
            if vertice == origen:
                neto += flujos[nombre_f]
            elif vertice == destino:
                neto -= flujos[nombre_f]
        balance.append((neto - V22_SUMINISTRO_CONECTIVIDAD[vertice]) % p)
    soporte = [nombre_f for _, _, _, nombre_f in V22_ARISTAS_CONECTIVIDAD
               if flujos[nombre_f] != 0]
    fantasma = [nombre_f for _, _, nombre_s, nombre_f
                in V22_ARISTAS_CONECTIVIDAD
                if flujos[nombre_f] != 0 and seleccion[nombre_s] != 1]
    return {
        "seleccion": [seleccion[nombre_s] for _, _, nombre_s, _
                      in V22_ARISTAS_CONECTIVIDAD],
        "flujos": [flujos[nombre_f] for _, _, _, nombre_f
                   in V22_ARISTAS_CONECTIVIDAD],
        "booleana": booleana,
        "balance": balance,
        "balance_valido": all(valor == 0 for valor in balance),
        "aristas_elegidas": [list(arista) for arista in elegidas],
        "componentes": componentes,
        "conectado": componentes == 1,
        "soporte_flujo": soporte,
        "aristas_fantasma": fantasma,
        "soporte_elegido": not fantasma,
    }


def v22_polinomio_activacion(seleccion, flujo, n_wires, p):
    return v11_restriccion_r1cs(
        {"A": [[v22_cable_conectividad("one"), 1],
                [v22_cable_conectividad(seleccion), -1]],
         "B": [[v22_cable_conectividad(flujo), 1]],
         "C": []}, n_wires, p)


def v22_auditar_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v22_residuos_conectividad(cables, testigo, p)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    sellos = {}
    for _, _, seleccion, flujo in V22_ARISTAS_CONECTIVIDAD:
        objetivo = v22_polinomio_activacion(seleccion, flujo, n_wires, p)
        en_generadores = v19_monico(objetivo, p) in monicos
        en_span = v19_en_span(objetivo, generadores, p)
        sellos[flujo] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellado": bool(en_generadores or en_span),
        }
    activacion_sellada = all(sello["sellado"] for sello in sellos.values())
    certificado = bool(
        activacion_sellada
        and residuos["booleana"]
        and residuos["balance_valido"]
        and residuos["soporte_elegido"]
        and residuos["conectado"])

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if not activacion_sellada:
        testigo_forjado = v22_testigo_forjado()
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        wtns_forjado = v20_wtns_bytes(
            binario["field_size"], p, testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = rb_parsear_wtns(wtns_forjado)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = v22_residuos_conectividad(
            cables, testigo_forjado, p)

    return {
        "metodo": "auditoria_tutte_conectividad_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V22_NOMBRES_CONECTIVIDAD),
        "cables": cables,
        "aristas": [[u, v, seleccion, flujo]
                    for u, v, seleccion, flujo in V22_ARISTAS_CONECTIVIDAD],
        "nodos": V22_NODOS_CONECTIVIDAD,
        "suministro": list(V22_SUMINISTRO_CONECTIVIDAD),
        "witness_original": testigo,
        "seleccion_original": residuos["seleccion"],
        "flujos_originales": residuos["flujos"],
        "booleana": residuos["booleana"],
        "balance": residuos["balance"],
        "balance_valido": residuos["balance_valido"],
        "aristas_elegidas": residuos["aristas_elegidas"],
        "componentes": residuos["componentes"],
        "conectado": residuos["conectado"],
        "soporte_flujo": residuos["soporte_flujo"],
        "aristas_fantasma": residuos["aristas_fantasma"],
        "soporte_elegido": residuos["soporte_elegido"],
        "sellos_activacion": sellos,
        "activacion_sellada": activacion_sellada,
        "certificado_conectividad": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "seleccion": residuos_forjado["seleccion"],
            "flujos": residuos_forjado["flujos"],
            "componentes": residuos_forjado["componentes"],
            "conectado": residuos_forjado["conectado"],
            "aristas_elegidas": residuos_forjado["aristas_elegidas"],
            "soporte_flujo": residuos_forjado["soporte_flujo"],
            "aristas_fantasma": residuos_forjado["aristas_fantasma"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not activacion_sellada and forjado_satisface),
        "num_aristas_fantasma": (0 if residuos_forjado is None
                                 else len(residuos_forjado[
                                     "aristas_fantasma"])),
        "clasificacion": ("conectividad_certificada" if activacion_sellada
                          else "vulnerable_conectividad_forjada"),
        "rc": 0 if activacion_sellada else 2,
        "verificado": True,
    }


def v22_verificar_tutte_conectividad(entradas, fallos):
    etiqueta = "tutte_conectividad"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_conectividad_sellada_bn254" if blindada
                           else "tutte_conectividad_forjable_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != 13:
            fallos.append("%s: el modulo no tiene 13 cables" % sub)
            continue
        if binario["n_constraints"] != (16 if blindada else 10):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": nombre_cable}
                            for i, nombre_cable
                            in enumerate(V22_NOMBRES_CONECTIVIDAD)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v22_restricciones_esperadas(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        if testigo != v22_testigo_valido():
            fallos.append("%s: el testigo valido no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v22_auditar_esperado(binario, simbolos, wtns, blindada)
        if resultado != esperado:
            fallos.append("%s: el resultado no recomputa" % sub)
            continue
        if resultado.get("seleccion_original") != [1, 1, 1, 0, 0, 0]:
            fallos.append("%s: la seleccion original no es la estrella"
                          % sub)
        if resultado.get("componentes") != 1:
            fallos.append("%s: la seleccion original no es conexa" % sub)
        if resultado.get("conectado") is not True:
            fallos.append("%s: no se certifica la conectividad" % sub)
        if resultado.get("booleana") is not True:
            fallos.append("%s: la seleccion no es booleana" % sub)
        if resultado.get("balance_valido") is not True:
            fallos.append("%s: el flujo no conserva el balance" % sub)
        if resultado.get("soporte_elegido") is not True:
            fallos.append("%s: el flujo usa aristas no elegidas" % sub)
        if blindada:
            if resultado.get("clasificacion") != "conectividad_certificada":
                fallos.append("%s: la clasificacion sellada no coincide"
                              % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC sellado no es 0" % sub)
            if resultado.get("activacion_sellada") is not True:
                fallos.append("%s: el modelo sellado no contiene la "
                              "activacion" % sub)
            if resultado.get("certificado_conectividad") is not True:
                fallos.append("%s: falta el certificado de conectividad"
                              % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo sellado admite una forja" % sub)
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un modelo sellado sintetiza una forja"
                              % sub)
        else:
            if resultado.get("clasificacion") != \
                    "vulnerable_conectividad_forjada":
                fallos.append("%s: la clasificacion forjable no coincide"
                              % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC forjable no es 2" % sub)
            if resultado.get("activacion_sellada") is not False:
                fallos.append("%s: el modelo forjable contiene los sellos"
                              % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: no se declara la forja" % sub)
            if resultado.get("forjado_satisface_r1cs") is not True:
                fallos.append("%s: la forja no satisface el .r1cs" % sub)
            if resultado.get("forjado_reparsea") is not True:
                fallos.append("%s: el .wtns forjado no reparsea" % sub)
            if resultado.get("num_aristas_fantasma") != 3:
                fallos.append("%s: la forja no usa tres aristas fantasma"
                              % sub)
            residuos = resultado.get("residuos_forjado")
            if not isinstance(residuos, dict):
                fallos.append("%s: falta el testigo forjado" % sub)
            else:
                if any(residuos.get("seleccion", [1])):
                    fallos.append("%s: la forja elige alguna arista" % sub)
                if residuos.get("componentes") != 4:
                    fallos.append("%s: la forja no desconecta K4" % sub)
                if residuos.get("conectado") is not False:
                    fallos.append("%s: la forja se declara conexa" % sub)
        if entrada.get("verificado") is not True:
            fallos.append("%s: falta la marca final" % sub)
    if nombres_vistos != {"tutte_conectividad_sellada_bn254",
                          "tutte_conectividad_forjable_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)



def main(argv):
    if len(argv) > 2:
        print("RC 1: uso: verificar_circuito_autonomo.py [ruta_recibo]")
        return 1
    if len(argv) == 2:
        ruta = argv[1]
    else:
        ruta = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "RECIBO_CIRCUITO_FP.json")
    try:
        with open(ruta, "r", encoding="utf-8") as f:
            recibo = json.load(f)
    except (OSError, ValueError):
        print("RC 1: no se pudo leer el recibo")
        return 1
    fallos = verificar(recibo)
    if fallos:
        print("RC 1: recibo invalido")
        for fallo in fallos:
            print("  - %s" % fallo)
        return 1
    print("RC 0: recibo valido (%d bytes, sha256 %s)"
          % (len(json_canonico(recibo).encode("utf-8")), recibo["sha256"][:16]))
    return 0


# ---------------------------------------------------------------------------
# v23: H_ZK_47 (polinomio de flujos sin ceros sobre Z_k) y H_ZK_48 (flujo
# mod 4 de K4 sobre R1CS). Reimplementacion independiente desde el recibo.
# ---------------------------------------------------------------------------

V23_VALORES_FLUJOS = (2, 3, 4, 5)
V23_GRAFOS_FLUJOS = ("K4", "C3", "C4", "K13", "W", "Pata")


def v23_contar_flujos(nodos, aristas, k):
    total = 0
    for flujo in itertools.product(range(1, k), repeat=len(aristas)):
        residuos = [0] * nodos
        for (u, v), valor in zip(aristas, flujo):
            residuos[u] = (residuos[u] + valor) % k
            residuos[v] = (residuos[v] - valor) % k
        if all(not residuo for residuo in residuos):
            total += 1
    return total


def v23_flujos_polinomio(nodos, aristas):
    polinomio = v20_tutte(nodos, aristas)
    signo = (-1) ** (len(aristas) - nodos + v20_componentes(nodos, aristas))
    resultado = {}
    for (i, j), coeficiente in polinomio.items():
        if i:
            continue
        for k in range(j + 1):
            termino = (signo * coeficiente * v21_binomio(j, k)
                       * (-1) ** k)
            resultado[k] = resultado.get(k, 0) + termino
    return {e: c for e, c in resultado.items() if c}


def v23_informe_flujos(nombre):
    nodos, aristas, _ = V20_GRAFOS[nombre]
    polinomio = v23_flujos_polinomio(nodos, aristas)
    tuttes = v20_tutte(nodos, aristas)
    signo = (-1) ** (len(aristas) - nodos + v20_componentes(nodos, aristas))
    brutos = {}
    desde_tutte = {}
    evaluaciones = {}
    for k in V23_VALORES_FLUJOS:
        clave = str(k)
        brutos[clave] = v23_contar_flujos(nodos, aristas, k)
        desde_tutte[clave] = signo * int(v20_evaluar(tuttes, 0, 1 - k))
        evaluaciones[clave] = v21_evaluar_univariado(polinomio, k)
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": v20_componentes(nodos, aristas),
        "flujos": v21_serializar_univariado(polinomio),
        "evaluaciones": brutos,
        "evaluaciones_polinomio": evaluaciones,
        "evaluaciones_tutte": desde_tutte,
        "identidad_bruta": brutos == evaluaciones,
        "identidad_tutte": brutos == desde_tutte,
    }


def v23_dualidad_k4_esperada():
    nodos, aristas, _ = V20_GRAFOS["K4"]
    cromatico = v21_cromatico(nodos, aristas)
    flujos = v23_flujos_polinomio(nodos, aristas)
    producto = {exponente + 1: coeficiente
                for exponente, coeficiente in flujos.items()}
    evaluaciones = {}
    for k in V23_VALORES_FLUJOS:
        evaluaciones[str(k)] = {
            "P_K4": v21_evaluar_univariado(cromatico, k),
            "k_F_K4": k * v21_evaluar_univariado(flujos, k),
        }
    return {
        "P_K4": v21_serializar_univariado(cromatico),
        "k_F_K4": v21_serializar_univariado(producto),
        "evaluaciones": evaluaciones,
        "identidad": cromatico == producto,
    }


def v23_teoria_flujos_esperada():
    return {
        "metodo": "tutte_flujos_sin_ceros",
        "variable": "k",
        "valores": list(V23_VALORES_FLUJOS),
        "grafos": {nombre: v23_informe_flujos(nombre)
                   for nombre in V23_GRAFOS_FLUJOS},
        "dualidad_k4": v23_dualidad_k4_esperada(),
        "verificado": True,
    }


V23_FORMAS_FLUJOS = {
    "K4": [[0, -6], [1, 11], [2, -6], [3, 1]],
    "C3": [[0, -1], [1, 1]],
    "C4": [[0, -1], [1, 1]],
    "K13": [],
    "W": [[0, 2], [1, -3], [2, 1]],
    "Pata": [],
}
V23_EVALUACIONES_FLUJOS = {
    "K4": [0, 0, 6, 24],
    "C3": [1, 2, 3, 4],
    "C4": [1, 2, 3, 4],
    "K13": [0, 0, 0, 0],
    "W": [0, 2, 6, 12],
    "Pata": [0, 0, 0, 0],
}


def v23_verificar_tutte_flujos_sin_ceros(bloque, fallos):
    etiqueta = "tutte_flujos_sin_ceros"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    if set(bloque) != {"metodo", "variable", "valores", "grafos",
                       "dualidad_k4", "verificado"}:
        fallos.append("%s: faltan o sobran campos" % etiqueta)
    esperado = v23_teoria_flujos_esperada()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
    grafos = bloque.get("grafos")
    if isinstance(grafos, dict):
        if set(grafos) != set(V23_GRAFOS_FLUJOS):
            fallos.append("%s: faltan o sobran grafos" % etiqueta)
        for nombre, forma in V23_FORMAS_FLUJOS.items():
            informe = grafos.get(nombre)
            if not isinstance(informe, dict):
                fallos.append("%s/%s: informe invalido" % (etiqueta, nombre))
                continue
            if informe.get("flujos") != forma:
                fallos.append("%s/%s: el polinomio no coincide con la "
                              "forma cerrada" % (etiqueta, nombre))
            valores = [informe.get("evaluaciones", {}).get(str(k))
                       for k in V23_VALORES_FLUJOS]
            if valores != V23_EVALUACIONES_FLUJOS[nombre]:
                fallos.append("%s/%s: las evaluaciones no coinciden"
                              % (etiqueta, nombre))
            if informe.get("identidad_bruta") is not True:
                fallos.append("%s/%s: el conteo bruto no coincide con el "
                              "polinomio" % (etiqueta, nombre))
            if informe.get("identidad_tutte") is not True:
                fallos.append("%s/%s: el conteo bruto no coincide con Tutte"
                              % (etiqueta, nombre))
    dualidad = bloque.get("dualidad_k4")
    if isinstance(dualidad, dict):
        if dualidad.get("P_K4") != [[1, -6], [2, 11], [3, -6], [4, 1]]:
            fallos.append("%s: P_K4 no es k(k-1)(k-2)(k-3)" % etiqueta)
        if dualidad.get("k_F_K4") != dualidad.get("P_K4"):
            fallos.append("%s: k*F_K4 no coincide con P_K4" % etiqueta)
        if dualidad.get("identidad") is not True:
            fallos.append("%s: falla la dualidad P_K4 = k*F_K4" % etiqueta)


V23_NOMBRES_FLUJO = (
    ["one"]
    + ["f%d%d" % (indice, bit)
       for indice in range(6) for bit in (0, 1)]
    + ["qp%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
    + ["qm%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
)
V23_ARISTAS_FLUJO = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]
V23_NODOS_FLUJO = 4


def v23_cable_flujo(nombre):
    return V23_NOMBRES_FLUJO.index(nombre)


def v23_terminos_kcl_flujo():
    filas = []
    for vertice in range(V23_NODOS_FLUJO):
        fila = []
        for origen, destino, indice in V23_ARISTAS_FLUJO:
            if vertice == origen:
                signo = 1
            elif vertice == destino:
                signo = -1
            else:
                continue
            fila.append((v23_cable_flujo("f%d0" % indice), signo))
            fila.append((v23_cable_flujo("f%d1" % indice), 2 * signo))
        fila.append((v23_cable_flujo("qp%d0" % vertice), -4))
        fila.append((v23_cable_flujo("qp%d1" % vertice), -8))
        fila.append((v23_cable_flujo("qm%d0" % vertice), 4))
        fila.append((v23_cable_flujo("qm%d1" % vertice), 8))
        filas.append(fila)
    return filas


def v23_restricciones_flujo_esperadas(p, blindada):
    n_wires = len(V23_NOMBRES_FLUJO)
    restricciones = []
    for nombre in V23_NOMBRES_FLUJO[1:]:
        cable = v23_cable_flujo(nombre)
        restricciones.append({
            "A": [[cable, 1]],
            "B": [[cable, 1],
                  [v23_cable_flujo("one"), -1]],
            "C": [],
        })
    for fila in v23_terminos_kcl_flujo():
        restricciones.append(v22_restriccion_lineal(fila, n_wires, p))
    if blindada:
        for _, _, indice in V23_ARISTAS_FLUJO:
            restricciones.append({
                "A": [[v23_cable_flujo("one"), 1],
                      [v23_cable_flujo("f%d0" % indice), -1]],
                "B": [[v23_cable_flujo("one"), 1],
                      [v23_cable_flujo("f%d1" % indice), -1]],
                "C": [],
            })
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v23_testigo_valido():
    flujos = (1, 2, 1, 3, 2, 1)
    bits = []
    for valor in flujos:
        bits.extend((valor % 2, valor // 2))
    cocientes = (1, 1, -1, -1)
    positivos = []
    negativos = []
    for valor in cocientes:
        magnitud = abs(valor)
        positivos.extend((magnitud % 2, magnitud // 2) if valor > 0
                         else (0, 0))
        negativos.extend((magnitud % 2, magnitud // 2) if valor < 0
                         else (0, 0))
    return [1] + bits + positivos + negativos


def v23_testigo_forjado():
    return [1] + [0] * (len(V23_NOMBRES_FLUJO) - 1)


def v23_residuos_flujo(cables, testigo, p):
    bits = [testigo[cables[nombre]] % p
            for nombre in V23_NOMBRES_FLUJO
            if nombre.startswith(("f", "q"))]
    flujos = [((testigo[cables["f%d0" % indice]]
                + 2 * testigo[cables["f%d1" % indice]]) % p)
              for indice in range(6)]
    booleanos = all(valor in (0, 1) for valor in bits)
    kcl = []
    for vertice in range(V23_NODOS_FLUJO):
        neto = 0
        for origen, destino, indice in V23_ARISTAS_FLUJO:
            if vertice == origen:
                neto += flujos[indice]
            elif vertice == destino:
                neto -= flujos[indice]
        kcl.append({"neto": neto, "mod4": neto % 4})
    aristas_cero = ["e%d" % indice for indice, valor in enumerate(flujos)
                    if valor == 0]
    return {
        "bits": bits,
        "flujos": flujos,
        "booleanos": booleanos,
        "kcl": kcl,
        "kcl_mod4_valido": all(entrada["mod4"] == 0 for entrada in kcl),
        "flujos_sin_ceros": not aristas_cero,
        "aristas_cero": aristas_cero,
    }


def v23_polinomio_sello_flujo(indice, n_wires, p):
    return v11_restriccion_r1cs(
        {"A": [[v23_cable_flujo("one"), 1],
               [v23_cable_flujo("f%d0" % indice), -1]],
         "B": [[v23_cable_flujo("one"), 1],
               [v23_cable_flujo("f%d1" % indice), -1]],
         "C": []}, n_wires, p)


def v23_auditar_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v23_residuos_flujo(cables, testigo, p)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    sellos = {}
    for _, _, indice in V23_ARISTAS_FLUJO:
        objetivo = v23_polinomio_sello_flujo(indice, n_wires, p)
        en_generadores = v19_monico(objetivo, p) in monicos
        en_span = v19_en_span(objetivo, generadores, p)
        sellos["e%d" % indice] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellado": bool(en_generadores or en_span),
        }
    sellos_presentes = all(sello["sellado"] for sello in sellos.values())
    certificado = bool(
        sellos_presentes
        and residuos["booleanos"]
        and residuos["kcl_mod4_valido"]
        and residuos["flujos_sin_ceros"])

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if not sellos_presentes:
        testigo_forjado = v23_testigo_forjado()
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        wtns_forjado = v20_wtns_bytes(
            binario["field_size"], p, testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = rb_parsear_wtns(wtns_forjado)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = v23_residuos_flujo(
            cables, testigo_forjado, p)
    return {
        "metodo": "auditoria_tutte_flujo_sin_ceros_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V23_NOMBRES_FLUJO),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in V23_ARISTAS_FLUJO],
        "nodos": V23_NODOS_FLUJO,
        "witness_original": testigo,
        "bits_originales": residuos["bits"],
        "flujos_originales": residuos["flujos"],
        "booleanos": residuos["booleanos"],
        "kcl": residuos["kcl"],
        "kcl_mod4_valido": residuos["kcl_mod4_valido"],
        "flujos_sin_ceros": residuos["flujos_sin_ceros"],
        "aristas_cero": residuos["aristas_cero"],
        "sellos_no_cero": sellos,
        "sellos_presentes": sellos_presentes,
        "certificado_flujo_sin_ceros": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "flujos": residuos_forjado["flujos"],
            "booleanos": residuos_forjado["booleanos"],
            "kcl": residuos_forjado["kcl"],
            "kcl_mod4_valido": residuos_forjado["kcl_mod4_valido"],
            "flujos_sin_ceros": residuos_forjado["flujos_sin_ceros"],
            "aristas_cero": residuos_forjado["aristas_cero"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not sellos_presentes and forjado_satisface),
        "num_flujos_cero": (0 if residuos_forjado is None
                            else len(residuos_forjado["aristas_cero"])),
        "clasificacion": ("flujo_mod4_sin_ceros_certificado"
                          if sellos_presentes
                          else "vulnerable_flujo_mod4_con_ceros"),
        "rc": 0 if sellos_presentes else 2,
        "verificado": True,
    }


def v23_verificar_tutte_flujo_sin_ceros_r1cs(entradas, fallos):
    etiqueta = "tutte_flujo_sin_ceros_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_flujo_sin_ceros_sellada_bn254"
                           if blindada
                           else "tutte_flujo_sin_ceros_forjable_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != len(V23_NOMBRES_FLUJO):
            fallos.append("%s: el modulo no tiene 29 cables" % sub)
            continue
        if binario["n_constraints"] != (38 if blindada else 32):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": nombre_cable}
                            for i, nombre_cable
                            in enumerate(V23_NOMBRES_FLUJO)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v23_restricciones_flujo_esperadas(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        if testigo != v23_testigo_valido():
            fallos.append("%s: el testigo valido no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v23_auditar_esperado(binario, simbolos, wtns, blindada)
        if resultado != esperado:
            fallos.append("%s: el resultado no recomputa" % sub)
            continue
        if resultado.get("flujos_originales") != [1, 2, 1, 3, 2, 1]:
            fallos.append("%s: el flujo original no es (1,2,1,3,2,1)"
                          % sub)
        if resultado.get("booleanos") is not True:
            fallos.append("%s: los bits del flujo no son booleanos" % sub)
        if resultado.get("kcl_mod4_valido") is not True:
            fallos.append("%s: el flujo no cierra la KCL mod 4" % sub)
        if resultado.get("flujos_sin_ceros") is not True:
            fallos.append("%s: el flujo original tiene algun cero" % sub)
        if blindada:
            if resultado.get("clasificacion") != \
                    "flujo_mod4_sin_ceros_certificado":
                fallos.append("%s: la clasificacion sellada no coincide"
                              % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC sellado no es 0" % sub)
            if resultado.get("sellos_presentes") is not True:
                fallos.append("%s: faltan los seis sellos de no cero"
                              % sub)
            if resultado.get("certificado_flujo_sin_ceros") is not True:
                fallos.append("%s: falta el certificado de flujo" % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo sellado admite una forja"
                              % sub)
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un modelo sellado sintetiza una forja"
                              % sub)
        else:
            if resultado.get("clasificacion") != \
                    "vulnerable_flujo_mod4_con_ceros":
                fallos.append("%s: la clasificacion forjable no coincide"
                              % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC forjable no es 2" % sub)
            if resultado.get("sellos_presentes") is not False:
                fallos.append("%s: el modelo sin sellos contiene sellos"
                              % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: falta la forja del flujo nulo" % sub)
            if resultado.get("forjado_satisface_r1cs") is not True:
                fallos.append("%s: el flujo nulo no satisface el .r1cs"
                              % sub)
            if resultado.get("forjado_reparsea") is not True:
                fallos.append("%s: el .wtns forjado no reparsea" % sub)
            if resultado.get("num_flujos_cero") != 6:
                fallos.append("%s: la forja no anula los seis flujos"
                              % sub)
            residuos = resultado.get("residuos_forjado")
            if not isinstance(residuos, dict):
                fallos.append("%s: falta el testigo forjado" % sub)
            else:
                if residuos.get("flujos") != [0, 0, 0, 0, 0, 0]:
                    fallos.append("%s: la forja no usa el flujo nulo" % sub)
                if residuos.get("kcl_mod4_valido") is not True:
                    fallos.append("%s: la forja no cierra la KCL mod 4"
                                  % sub)
                if residuos.get("flujos_sin_ceros") is not False:
                    fallos.append("%s: la forja se declara sin ceros" % sub)
    if nombres_vistos != {"tutte_flujo_sin_ceros_sellada_bn254",
                          "tutte_flujo_sin_ceros_forjable_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


# ---------------------------------------------------------------------------
# v24: H_ZK_50 (particion de Potts / Fortuin-Kasteleyn) y H_ZK_51
# (orientaciones aciclicas de K4 sobre R1CS). Reimplementacion independiente
# desde el recibo; solo biblioteca estandar.
# ---------------------------------------------------------------------------

V24_VALORES_POTTS = ((1, 1), (2, 1), (2, 2), (2, -1), (3, -1), (4, -1))
V24_GRAFOS_POTTS = ("K4", "C3", "C4", "K13", "W", "Pata")

V24_FORMAS_POTTS = {
    "K4": [[1, 3, 16], [1, 4, 15], [1, 5, 6], [1, 6, 1],
           [2, 2, 15], [2, 3, 4], [3, 1, 6], [4, 0, 1]],
    "C3": [[1, 2, 3], [1, 3, 1], [2, 1, 3], [3, 0, 1]],
    "C4": [[1, 3, 4], [1, 4, 1], [2, 2, 6], [3, 1, 4], [4, 0, 1]],
    "K13": [[1, 3, 1], [2, 2, 3], [3, 1, 3], [4, 0, 1]],
    "W": [[1, 3, 8], [1, 4, 5], [1, 5, 1], [2, 2, 10], [2, 3, 2],
          [3, 1, 5], [4, 0, 1]],
    "Pata": [[1, 5, 9], [1, 6, 6], [1, 7, 1], [2, 4, 27], [2, 5, 12],
             [2, 6, 1], [3, 3, 33], [3, 4, 8], [4, 2, 21], [4, 3, 2],
             [5, 1, 7], [6, 0, 1]],
}

V24_EVALUACIONES_POTTS = {
    "K4": [64, 216, 1728, 0, 0, 24],
    "C3": [8, 28, 72, 0, 6, 24],
    "C4": [16, 82, 272, 2, 18, 84],
    "K13": [8, 54, 128, 2, 24, 108],
    "W": [32, 132, 672, 0, 6, 48],
    "Pata": [128, 1176, 10368, 0, 24, 432],
}


def v24_potts_bruto(nodos, aristas):
    resultado = {}
    for subconjunto in v20_subconjuntos(aristas):
        clave = (v20_componentes(nodos, subconjunto), len(subconjunto))
        resultado[clave] = resultado.get(clave, 0) + 1
    return {clave: valor for clave, valor in resultado.items() if valor}


def v24_potts_desde_tutte(polinomio, nodos, aristas):
    componentes = v20_componentes(nodos, aristas)
    desplazamiento = nodos - componentes
    resultado = {}
    for (i, j), coeficiente in polinomio.items():
        for a in range(i + 1):
            for b in range(j + 1):
                clave = (componentes + a, desplazamiento - a + b)
                termino = (coeficiente * v21_binomio(i, a)
                           * v21_binomio(j, b))
                resultado[clave] = resultado.get(clave, 0) + termino
    return {clave: valor for clave, valor in resultado.items() if valor}


def v24_potts_coeficiente_conexo(nodos, aristas):
    polinomio = v24_potts_bruto(nodos, aristas)
    return {j: coeficiente for (i, j), coeficiente in polinomio.items()
            if i == 1}


def v24_informe_potts(nombre):
    nodos, aristas, _ = V20_GRAFOS[nombre]
    tuttes = v20_tutte(nodos, aristas)
    bruto = v24_potts_bruto(nodos, aristas)
    desde_tutte = v24_potts_desde_tutte(tuttes, nodos, aristas)
    evaluaciones = {}
    evaluaciones_tutte = {}
    for q, v in V24_VALORES_POTTS:
        clave = "%d,%d" % (q, v)
        evaluaciones[clave] = int(v20_evaluar(bruto, q, v))
        evaluaciones_tutte[clave] = int(v20_evaluar(desde_tutte, q, v))
    cromatico = v21_cromatico(nodos, aristas)
    cromaticas = {str(k): v21_evaluar_univariado(cromatico, k)
                  for k in (2, 3, 4)}
    conexos = v24_potts_coeficiente_conexo(nodos, aristas)
    total_conexos = sum(conexos.values())
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": v20_componentes(nodos, aristas),
        "potts": v20_serializar(bruto),
        "evaluaciones": evaluaciones,
        "evaluaciones_tutte": evaluaciones_tutte,
        "identidad_bruta": bruto == desde_tutte,
        "identidad_tutte": evaluaciones == evaluaciones_tutte,
        "ising": {"2,1": evaluaciones["2,1"],
                  "2,2": evaluaciones["2,2"]},
        "cromatico": v21_serializar_univariado(cromatico),
        "evaluaciones_cromaticas": cromaticas,
        "identidad_cromatica": all(
            evaluaciones["%d,-1" % k] == cromaticas[str(k)]
            for k in (2, 3, 4)),
        "conexos_por_aristas": v21_serializar_univariado(conexos),
        "total_conexos": total_conexos,
        "fiabilidad_medio": v22_serializar_fraccion(
            Fraction(total_conexos, 1 << len(aristas))),
    }


def v24_teoria_potts_esperada():
    return {
        "metodo": "tutte_potts_fk",
        "valores": [[q, v] for q, v in V24_VALORES_POTTS],
        "grafos": {nombre: v24_informe_potts(nombre)
                   for nombre in V24_GRAFOS_POTTS},
        "verificado": True,
    }


def v24_verificar_tutte_potts_fk(bloque, fallos):
    etiqueta = "tutte_potts_fk"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    if set(bloque) != {"metodo", "valores", "grafos", "verificado"}:
        fallos.append("%s: faltan o sobran campos" % etiqueta)
    esperado = v24_teoria_potts_esperada()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
    grafos = bloque.get("grafos")
    if not isinstance(grafos, dict):
        fallos.append("%s: faltan los grafos" % etiqueta)
        return
    if set(grafos) != set(V24_GRAFOS_POTTS):
        fallos.append("%s: faltan o sobran grafos" % etiqueta)
    for nombre, forma in V24_FORMAS_POTTS.items():
        informe = grafos.get(nombre)
        if not isinstance(informe, dict):
            fallos.append("%s/%s: informe invalido" % (etiqueta, nombre))
            continue
        if informe.get("potts") != forma:
            fallos.append("%s/%s: el polinomio no coincide con la forma "
                          "cerrada" % (etiqueta, nombre))
        valores = [informe.get("evaluaciones", {}).get("%d,%d" % par)
                   for par in V24_VALORES_POTTS]
        if valores != V24_EVALUACIONES_POTTS[nombre]:
            fallos.append("%s/%s: las evaluaciones no coinciden"
                          % (etiqueta, nombre))
        if informe.get("identidad_bruta") is not True:
            fallos.append("%s/%s: la suma de subconjuntos no coincide con "
                          "Tutte" % (etiqueta, nombre))
        if informe.get("identidad_tutte") is not True:
            fallos.append("%s/%s: las evaluaciones no coinciden con Tutte"
                          % (etiqueta, nombre))
        if informe.get("identidad_cromatica") is not True:
            fallos.append("%s/%s: Z(k,-1) no coincide con P(k)"
                          % (etiqueta, nombre))
        nodos, aristas, _ = V20_GRAFOS[nombre]
        if informe.get("evaluaciones", {}).get("1,1") != 1 << len(aristas):
            fallos.append("%s/%s: Z(1,1) no vale 2^{|E|}"
                          % (etiqueta, nombre))
    k4 = grafos.get("K4", {})
    if k4.get("conexos_por_aristas") != [[3, 16], [4, 15], [5, 6], [6, 1]]:
        fallos.append("%s: los conexos de K4 no son 16v^3+15v^4+6v^5+v^6"
                      % etiqueta)
    if k4.get("total_conexos") != 38:
        fallos.append("%s: K4 no tiene 38 subgrafos conexos" % etiqueta)
    if k4.get("fiabilidad_medio") != [19, 32]:
        fallos.append("%s: R_K4(1/2) no vale 19/32" % etiqueta)
    if k4.get("ising") != {"2,1": 216, "2,2": 1728}:
        fallos.append("%s: el Ising de K4 no coincide" % etiqueta)


V24_NOMBRES_DAG = (
    ["one"]
    + ["o%d" % indice for indice in range(6)]
    + ["u%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
    + ["d%d%d" % (indice, bit)
       for indice in range(6) for bit in (0, 1)]
)
V24_ARISTAS_DAG = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]
V24_NODOS_DAG = 4


def v24_cable_dag(nombre):
    return V24_NOMBRES_DAG.index(nombre)


def v24_booleana_dag(nombre):
    cable = v24_cable_dag(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1],
              [v24_cable_dag("one"), -1]],
        "C": [],
    }


def v24_monotonia_dag(origen, destino, indice):
    return {
        "A": [[v24_cable_dag("o%d" % indice), 2],
              [v24_cable_dag("one"), -1]],
        "B": [[v24_cable_dag("u%d0" % destino), 1],
              [v24_cable_dag("u%d1" % destino), 2],
              [v24_cable_dag("u%d0" % origen), -1],
              [v24_cable_dag("u%d1" % origen), -2]],
        "C": [[v24_cable_dag("one"), 1],
              [v24_cable_dag("d%d0" % indice), 1],
              [v24_cable_dag("d%d1" % indice), 2]],
    }


def v24_restricciones_dag_esperadas(p, blindada):
    restricciones = []
    for nombre in V24_NOMBRES_DAG[1:]:
        if nombre.startswith("d"):
            continue
        restricciones.append(v24_booleana_dag(nombre))
    for origen, destino, indice in V24_ARISTAS_DAG:
        restricciones.append(v24_monotonia_dag(origen, destino, indice))
    if blindada:
        for indice in range(6):
            for bit in (0, 1):
                restricciones.append(
                    v24_booleana_dag("d%d%d" % (indice, bit)))
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v24_es_aciclica(nodos, aristas, orientaciones):
    adyacencia = [[] for _ in range(nodos)]
    for (origen, destino, indice), sentido in zip(aristas, orientaciones):
        if sentido:
            adyacencia[origen].append(destino)
        else:
            adyacencia[destino].append(origen)
    color = [0] * nodos

    def visitar(vertice):
        color[vertice] = 1
        for vecino in adyacencia[vertice]:
            if color[vecino] == 1:
                return False
            if color[vecino] == 0 and not visitar(vecino):
                return False
        color[vertice] = 2
        return True

    return all(color[vertice] or visitar(vertice)
               for vertice in range(nodos))


def v24_contar_orientaciones_aciclicas(nodos, aristas):
    total = 0
    for mascara in range(1 << len(aristas)):
        orientaciones = [bool((mascara >> indice) & 1)
                         for indice in range(len(aristas))]
        if v24_es_aciclica(nodos, aristas, orientaciones):
            total += 1
    return total


def v24_tutte_dos_cero():
    return int(v20_evaluar(v20_tutte(4, V20_ARISTAS_K4), 2, 0))


def v24_testigo_dag_valido():
    potenciales = []
    for valor in (0, 1, 2, 3):
        potenciales.extend((valor % 2, valor // 2))
    holguras = []
    for valor in (0, 1, 2, 0, 1, 0):
        holguras.extend((valor % 2, valor // 2))
    return [1] + [1] * 6 + potenciales + holguras


def v24_testigo_dag_forjado(p):
    orientaciones = [1, 0, 1, 1, 1, 1]
    potenciales = [0] * 8
    holguras = []
    for _ in range(6):
        holguras.extend((p - 1, 0))
    return [1] + orientaciones + potenciales + holguras


def v24_residuos_dag(cables, testigo, p):
    orientaciones = [testigo[cables["o%d" % indice]] % p
                     for indice in range(6)]
    potenciales = [(testigo[cables["u%d0" % vertice]]
                    + 2 * testigo[cables["u%d1" % vertice]]) % p
                   for vertice in range(4)]
    holguras = [(testigo[cables["d%d0" % indice]]
                 + 2 * testigo[cables["d%d1" % indice]]) % p
                for indice in range(6)]
    residuos = []
    for (origen, destino, indice), sentido in zip(
            V24_ARISTAS_DAG, orientaciones):
        residuos.append(((2 * sentido - 1)
                         * (potenciales[destino] - potenciales[origen])
                         - 1) % p)
    bits = [testigo[v24_cable_dag(nombre)] % p
            for nombre in V24_NOMBRES_DAG]
    booleanos_o_u = all(valor in (0, 1) for valor in bits[:15])
    booleanos_d = all(valor in (0, 1) for valor in bits[15:])
    negativas = sum(1 for valor in holguras if valor > p // 2)
    return {
        "orientaciones": orientaciones,
        "potenciales": potenciales,
        "holguras": holguras,
        "residuos": residuos,
        "booleanos_o_u": booleanos_o_u,
        "booleanos_d": booleanos_d,
        "monotonia_valida": holguras == residuos,
        "orientacion_aciclica": v24_es_aciclica(
            V24_NODOS_DAG, V24_ARISTAS_DAG, orientaciones),
        "holguras_negativas": negativas,
    }


def v24_polinomio_sello_dag(indice, bit, n_wires, p):
    return v11_restriccion_r1cs(
        v24_booleana_dag("d%d%d" % (indice, bit)), n_wires, p)


def v24_auditar_dag_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v24_residuos_dag(cables, testigo, p)
    acliclicas = v24_contar_orientaciones_aciclicas(
        V24_NODOS_DAG, V24_ARISTAS_DAG)
    tutte = v24_tutte_dos_cero()
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    sellos = {}
    for indice in range(6):
        bits = {}
        for bit in (0, 1):
            objetivo = v24_polinomio_sello_dag(indice, bit, n_wires, p)
            en_generadores = v19_monico(objetivo, p) in monicos
            en_span = v19_en_span(objetivo, generadores, p)
            bits["d%d%d" % (indice, bit)] = {
                "en_generadores": en_generadores,
                "en_span": en_span,
                "sellado": bool(en_generadores or en_span),
            }
        sellos["e%d" % indice] = {
            "sellado": all(sello["sellado"] for sello in bits.values()),
            "bits": bits,
        }
    sellos_presentes = all(sello["sellado"] for sello in sellos.values())
    certificado = bool(
        sellos_presentes
        and residuos["booleanos_o_u"]
        and residuos["booleanos_d"]
        and residuos["monotonia_valida"]
        and residuos["orientacion_aciclica"]
        and acliclicas == tutte)

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if not sellos_presentes:
        testigo_forjado = v24_testigo_dag_forjado(p)
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        wtns_forjado = v20_wtns_bytes(
            binario["field_size"], p, testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = rb_parsear_wtns(wtns_forjado)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = v24_residuos_dag(cables, testigo_forjado, p)
    return {
        "metodo": "auditoria_tutte_dag_aciclico_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V24_NOMBRES_DAG),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in V24_ARISTAS_DAG],
        "nodos": V24_NODOS_DAG,
        "witness_original": testigo,
        "orientaciones_originales": residuos["orientaciones"],
        "potenciales_originales": residuos["potenciales"],
        "holguras_originales": residuos["holguras"],
        "booleanos_o_u": residuos["booleanos_o_u"],
        "booleanos_d": residuos["booleanos_d"],
        "monotonia_valida": residuos["monotonia_valida"],
        "orientacion_aciclica": residuos["orientacion_aciclica"],
        "orientaciones_aciclicas": acliclicas,
        "tutte_k4_2_0": tutte,
        "orientaciones_iguales_tutte": acliclicas == tutte,
        "sellos_holgura": sellos,
        "sellos_presentes": sellos_presentes,
        "certificado_dag_aciclico": certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "orientaciones": residuos_forjado["orientaciones"],
            "potenciales": residuos_forjado["potenciales"],
            "holguras": residuos_forjado["holguras"],
            "monotonia_valida": residuos_forjado["monotonia_valida"],
            "orientacion_aciclica":
                residuos_forjado["orientacion_aciclica"],
            "holguras_negativas": residuos_forjado["holguras_negativas"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not sellos_presentes and forjado_satisface),
        "num_holguras_negativas": (
            0 if residuos_forjado is None
            else residuos_forjado["holguras_negativas"]),
        "clasificacion": ("dag_aciclico_certificado" if sellos_presentes
                          else "vulnerable_dag_con_ciclo"),
        "rc": 0 if sellos_presentes else 2,
        "verificado": True,
    }


def v24_verificar_tutte_dag_aciclico_r1cs(entradas, fallos):
    etiqueta = "tutte_dag_aciclico_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_dag_aciclico_sellada_bn254"
                           if blindada
                           else "tutte_dag_aciclico_forjable_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != len(V24_NOMBRES_DAG):
            fallos.append("%s: el modulo no tiene 27 cables" % sub)
            continue
        if binario["n_constraints"] != (32 if blindada else 20):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": nombre_cable}
                            for i, nombre_cable in enumerate(V24_NOMBRES_DAG)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v24_restricciones_dag_esperadas(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        if testigo != v24_testigo_dag_valido():
            fallos.append("%s: el testigo valido no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v24_auditar_dag_esperado(
            binario, simbolos, wtns, blindada)
        if resultado != esperado:
            fallos.append("%s: el resultado no recomputa" % sub)
            continue
        if resultado.get("orientaciones_originales") != [1] * 6:
            fallos.append("%s: la orientacion original no es total" % sub)
        if resultado.get("potenciales_originales") != [0, 1, 2, 3]:
            fallos.append("%s: los potenciales no son (0,1,2,3)" % sub)
        if resultado.get("holguras_originales") != [0, 1, 2, 0, 1, 0]:
            fallos.append("%s: las holguras no son (0,1,2,0,1,0)" % sub)
        if resultado.get("orientaciones_aciclicas") != 24:
            fallos.append("%s: K4 no tiene 24 orientaciones aciclicas"
                          % sub)
        if resultado.get("tutte_k4_2_0") != 24:
            fallos.append("%s: T_K4(2,0) no vale 24" % sub)
        if resultado.get("orientaciones_iguales_tutte") is not True:
            fallos.append("%s: el conteo no coincide con T_K4(2,0)" % sub)
        if resultado.get("booleanos_o_u") is not True:
            fallos.append("%s: los bits de orientacion no son booleanos"
                          % sub)
        if resultado.get("monotonia_valida") is not True:
            fallos.append("%s: la monotonia original no se cumple" % sub)
        if resultado.get("orientacion_aciclica") is not True:
            fallos.append("%s: la orientacion original tiene un ciclo" % sub)
        if blindada:
            if resultado.get("clasificacion") != "dag_aciclico_certificado":
                fallos.append("%s: la clasificacion sellada no coincide"
                              % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC sellado no es 0" % sub)
            if resultado.get("sellos_presentes") is not True:
                fallos.append("%s: faltan los doce sellos booleanos" % sub)
            if resultado.get("certificado_dag_aciclico") is not True:
                fallos.append("%s: falta el certificado de aciclicidad" % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo sellado admite una forja" % sub)
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un modelo sellado sintetiza una forja"
                              % sub)
        else:
            if resultado.get("clasificacion") != "vulnerable_dag_con_ciclo":
                fallos.append("%s: la clasificacion forjable no coincide"
                              % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC forjable no es 2" % sub)
            if resultado.get("sellos_presentes") is not False:
                fallos.append("%s: el modelo sin sellos contiene sellos"
                              % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: falta la forja del ciclo" % sub)
            if resultado.get("forjado_satisface_r1cs") is not True:
                fallos.append("%s: el ciclo no satisface el .r1cs" % sub)
            if resultado.get("forjado_reparsea") is not True:
                fallos.append("%s: el .wtns forjado no reparsea" % sub)
            if resultado.get("num_holguras_negativas") != 6:
                fallos.append("%s: la forja no usa seis holguras negativas"
                              % sub)
            residuos = resultado.get("residuos_forjado")
            if not isinstance(residuos, dict):
                fallos.append("%s: falta el testigo forjado" % sub)
            else:
                if residuos.get("orientaciones") != [1, 0, 1, 1, 1, 1]:
                    fallos.append("%s: la forja no usa el ciclo 0 -> 1 -> 2"
                                  % sub)
                if residuos.get("potenciales") != [0, 0, 0, 0]:
                    fallos.append("%s: la forja no anula los potenciales"
                                  % sub)
                if residuos.get("orientacion_aciclica") is not False:
                    fallos.append("%s: la forja se declara aciclica" % sub)
    if nombres_vistos != {"tutte_dag_aciclico_sellada_bn254",
                          "tutte_dag_aciclico_forjable_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


# ---------------------------------------------------------------------------
# v25: H_ZK_53 (beta de Crapo y orientaciones bipolares) y H_ZK_54
# (circuito R1CS bipolar de K4).
# ---------------------------------------------------------------------------

V25_GRAFOS_BETA = ("K4", "C3", "C4", "K13", "W", "Pata")
V25_BETA = {"K4": 2, "C3": 1, "C4": 1, "K13": 0, "W": 1, "Pata": 0}
V25_T10 = {"K4": 6, "C3": 2, "C4": 3, "K13": 1, "W": 4, "Pata": 4}
V25_T20 = {"K4": 24, "C3": 6, "C4": 14, "K13": 8, "W": 18, "Pata": 72}


def v25_pares_ordenados(nodos):
    return [(s, t) for s in range(nodos) for t in range(nodos) if s != t]


V25_BIPOLARES = {
    "K4": {par: 2 for par in v25_pares_ordenados(4)},
    "C3": {par: 1 for par in v25_pares_ordenados(3)},
    "C4": {par: 1 for par in v25_pares_ordenados(4)},
    "K13": {},
    "W": {par: (2 if set(par) == {0, 3} else 1)
          for par in v25_pares_ordenados(4)},
    "Pata": {(s, t): 1 for s, t in ((0, 4), (0, 5), (1, 4), (1, 5),
                                    (4, 0), (5, 0), (4, 1), (5, 1))},
}


def v25_informe_beta(nombre):
    nodos, aristas, _ = V20_GRAFOS[nombre]
    aristas = [tuple(arista) for arista in aristas]
    tuttes = v20_tutte(nodos, aristas)
    beta = tuttes.get((1, 0), 0)
    beta_dual = tuttes.get((0, 1), 0)
    tutte_uno_cero = int(v20_evaluar(tuttes, 1, 0))
    tutte_dos_cero = int(v20_evaluar(tuttes, 2, 0))
    fuentes = {vertice: 0 for vertice in range(nodos)}
    sumideros = {vertice: 0 for vertice in range(nodos)}
    bipolares = {}
    for bits in itertools.product((0, 1), repeat=len(aristas)):
        dirigidas = [(u, v) if bit else (v, u)
                     for (u, v), bit in zip(aristas, bits)]
        if not v20_dir_aciclico(nodos, dirigidas):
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
    puentes = v20_puentes(nodos, aristas)
    por_fuente = {vertice: 0 for vertice in range(nodos)}
    for (fuente, _), cantidad in bipolares.items():
        por_fuente[fuente] += cantidad
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": v20_componentes(nodos, aristas),
        "puentes": [{"indice": indice, "arista": list(aristas[indice])}
                    for indice in puentes],
        "tutte": v20_serializar(tuttes),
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


def v25_teoria_beta_esperada():
    return {
        "metodo": "tutte_beta_bipolar",
        "grafos": {nombre: v25_informe_beta(nombre)
                   for nombre in V25_GRAFOS_BETA},
        "verificado": True,
    }


def v25_verificar_tutte_beta_bipolar(bloque, fallos):
    etiqueta = "tutte_beta_bipolar"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    if set(bloque) != {"metodo", "grafos", "verificado"}:
        fallos.append("%s: faltan o sobran campos" % etiqueta)
    try:
        esperado = v25_teoria_beta_esperada()
    except Exception as error:  # noqa: BLE001
        fallos.append("%s: no recomputa (%s)" % (etiqueta, error))
        return
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
    grafos = bloque.get("grafos")
    if not isinstance(grafos, dict):
        fallos.append("%s: faltan los grafos" % etiqueta)
        return
    if set(grafos) != set(V25_GRAFOS_BETA):
        fallos.append("%s: faltan o sobran grafos" % etiqueta)
    for nombre in V25_GRAFOS_BETA:
        informe = grafos.get(nombre)
        if not isinstance(informe, dict):
            fallos.append("%s/%s: informe invalido" % (etiqueta, nombre))
            continue
        if informe.get("beta") != V25_BETA[nombre]:
            fallos.append("%s/%s: beta no vale %d"
                          % (etiqueta, nombre, V25_BETA[nombre]))
        if informe.get("beta_iguales") is not True:
            fallos.append("%s/%s: beta no coincide en x e y"
                          % (etiqueta, nombre))
        if informe.get("tutte_1_0") != V25_T10[nombre]:
            fallos.append("%s/%s: T(1,0) no vale %d"
                          % (etiqueta, nombre, V25_T10[nombre]))
        if informe.get("tutte_2_0") != V25_T20[nombre]:
            fallos.append("%s/%s: T(2,0) no vale %d"
                          % (etiqueta, nombre, V25_T20[nombre]))
        if informe.get("fuentes_iguales_tutte") is not True:
            fallos.append("%s/%s: las fuentes no valen T(1,0)"
                          % (etiqueta, nombre))
        if informe.get("sumideros_iguales_tutte") is not True:
            fallos.append("%s/%s: los sumideros no valen T(1,0)"
                          % (etiqueta, nombre))
        obtenidos = {(s, t): c
                     for s, t, c in informe.get("bipolares", [])}
        if obtenidos != V25_BIPOLARES[nombre]:
            fallos.append("%s/%s: las bipolares no coinciden"
                          % (etiqueta, nombre))
        if informe.get("total_bipolares") != sum(
                V25_BIPOLARES[nombre].values()):
            fallos.append("%s/%s: el total bipolar no coincide"
                          % (etiqueta, nombre))
        if informe.get("beta_nulo_con_puente") is not True:
            fallos.append("%s/%s: beta no se anula con el puente"
                          % (etiqueta, nombre))
    k4 = grafos.get("K4", {})
    if k4.get("total_bipolares") != 24:
        fallos.append("%s: K4 no tiene 24 bipolares" % etiqueta)
    if k4.get("fuentes_unicas") != {"0": 6, "1": 6, "2": 6, "3": 6}:
        fallos.append("%s: K4 no tiene seis fuentes unicas por vertice"
                      % etiqueta)


V25_NOMBRES_BIPOLAR = (
    ["one"]
    + ["o%d" % indice for indice in range(6)]
    + ["u%d%d" % (vertice, bit)
       for vertice in range(4) for bit in (0, 1)]
    + ["d%d%d" % (indice, bit)
       for indice in range(6) for bit in (0, 1)]
    + ["c1s", "c1t", "c2s", "c2t"]
)
V25_ARISTAS_BIPOLAR = [
    (0, 1, 0), (0, 2, 1), (0, 3, 2),
    (1, 2, 3), (1, 3, 4), (2, 3, 5),
]
V25_NODOS_BIPOLAR = 4
V25_BETA_K4 = 2
V25_BIPOLARES_0_3 = 2
V25_COMPUERTAS = (
    ("c1s", ("o0", -1), ("o3", 1), ("o4", 1)),
    ("c1t", ("o0", 1), ("o3", -1), ("o4", -1)),
    ("c2s", ("o1", -1), ("o3", -1), ("o5", 1)),
    ("c2t", ("o1", 1), ("o3", 1), ("o5", -1)),
)


def v25_cable_bipolar(nombre):
    return V25_NOMBRES_BIPOLAR.index(nombre)


def v25_literal_bipolar(nombre, signo):
    combinacion = [[v25_cable_bipolar(nombre), signo]]
    if signo < 0:
        combinacion.append([v25_cable_bipolar("one"), 1])
    return combinacion


def v25_booleana_bipolar(nombre):
    cable = v25_cable_bipolar(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1],
              [v25_cable_bipolar("one"), -1]],
        "C": [],
    }


def v25_monotonia_bipolar(origen, destino, indice):
    return {
        "A": [[v25_cable_bipolar("o%d" % indice), 2],
              [v25_cable_bipolar("one"), -1]],
        "B": [[v25_cable_bipolar("u%d0" % destino), 1],
              [v25_cable_bipolar("u%d1" % destino), 2],
              [v25_cable_bipolar("u%d0" % origen), -1],
              [v25_cable_bipolar("u%d1" % origen), -2]],
        "C": [[v25_cable_bipolar("one"), 1],
              [v25_cable_bipolar("d%d0" % indice), 1],
              [v25_cable_bipolar("d%d1" % indice), 2]],
    }


def v25_ancla_bipolar(vertice, bit, valor):
    cable = v25_cable_bipolar("u%d%d" % (vertice, bit))
    return {
        "A": [[cable, 1]],
        "B": [[v25_cable_bipolar("one"), 1]],
        "C": ([[v25_cable_bipolar("one"), 1]] if valor else []),
    }


def v25_compuerta_bipolar(auxiliar, literal1, literal2, literal3):
    return [
        {"A": v25_literal_bipolar(*literal1),
         "B": v25_literal_bipolar(*literal2),
         "C": [[v25_cable_bipolar(auxiliar), 1]]},
        {"A": [[v25_cable_bipolar(auxiliar), 1]],
         "B": v25_literal_bipolar(*literal3),
         "C": []},
    ]


def v25_restricciones_bipolar_esperadas(p, blindada):
    restricciones = []
    for nombre in V25_NOMBRES_BIPOLAR[1:]:
        if nombre.startswith("c"):
            continue
        restricciones.append(v25_booleana_bipolar(nombre))
    for origen, destino, indice in V25_ARISTAS_BIPOLAR:
        restricciones.append(
            v25_monotonia_bipolar(origen, destino, indice))
    restricciones.append(v25_ancla_bipolar(0, 0, 0))
    restricciones.append(v25_ancla_bipolar(0, 1, 0))
    if blindada:
        for compuerta in V25_COMPUERTAS:
            restricciones.extend(v25_compuerta_bipolar(*compuerta))
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v25_bits_bipolar(valor):
    return [valor % 2, valor // 2]


def v25_testigo_bipolar_valido():
    potenciales = []
    for valor in (0, 1, 2, 3):
        potenciales.extend(v25_bits_bipolar(valor))
    holguras = []
    for valor in (0, 1, 2, 0, 1, 0):
        holguras.extend(v25_bits_bipolar(valor))
    return [1] + [1] * 6 + potenciales + holguras + [0, 0, 0, 1]


def v25_testigo_bipolar_muerto():
    potenciales = []
    for valor in (0, 1, 3, 2):
        potenciales.extend(v25_bits_bipolar(valor))
    holguras = []
    for valor in (0, 2, 1, 1, 0, 0):
        holguras.extend(v25_bits_bipolar(valor))
    return ([1] + [1, 1, 1, 1, 1, 0] + potenciales + holguras
            + [0, 0, 0, 0])


def v25_testigo_bipolar_holgura(p):
    holguras = []
    for _ in range(6):
        holguras.extend((p - 1, 0))
    return [1] + [0, 0, 0, 0, 1, 0] + [0] * 8 + holguras + [0, 0, 0, 0]


def v25_es_aciclica_bipolar(orientaciones):
    adyacencia = [[] for _ in range(V25_NODOS_BIPOLAR)]
    for (origen, destino, _), sentido in zip(
            V25_ARISTAS_BIPOLAR, orientaciones):
        if sentido:
            adyacencia[origen].append(destino)
        else:
            adyacencia[destino].append(origen)
    color = [0] * V25_NODOS_BIPOLAR

    def visitar(vertice):
        color[vertice] = 1
        for vecino in adyacencia[vertice]:
            if color[vecino] == 1:
                return False
            if color[vecino] == 0 and not visitar(vecino):
                return False
        color[vertice] = 2
        return True

    return all(color[vertice] or visitar(vertice)
               for vertice in range(V25_NODOS_BIPOLAR))


def v25_fuentes_sumideros(orientaciones):
    entrada = [0] * V25_NODOS_BIPOLAR
    salida = [0] * V25_NODOS_BIPOLAR
    for (origen, destino, _), sentido in zip(
            V25_ARISTAS_BIPOLAR, orientaciones):
        if sentido:
            salida[origen] += 1
            entrada[destino] += 1
        else:
            salida[destino] += 1
            entrada[origen] += 1
    fuentes = [v for v in range(V25_NODOS_BIPOLAR) if entrada[v] == 0]
    sumideros = [v for v in range(V25_NODOS_BIPOLAR) if salida[v] == 0]
    return fuentes, sumideros


def v25_compuertas_satisfechas(orientaciones):
    o = [1 if sentido else 0 for sentido in orientaciones]
    return (
        (1 - o[0]) * o[3] * o[4]
        + o[0] * (1 - o[3]) * (1 - o[4])
        + (1 - o[1]) * (1 - o[3]) * o[5]
        + o[1] * o[3] * (1 - o[5])
    ) == 0


def v25_contar_bipolares_y_compuertas():
    total = 0
    con_compuertas = 0
    for mascara in range(1 << len(V25_ARISTAS_BIPOLAR)):
        orientaciones = [bool((mascara >> indice) & 1)
                         for indice in range(len(V25_ARISTAS_BIPOLAR))]
        if not v25_es_aciclica_bipolar(orientaciones):
            continue
        fuentes, sumideros = v25_fuentes_sumideros(orientaciones)
        if fuentes != [0] or sumideros != [3]:
            continue
        total += 1
        if v25_compuertas_satisfechas(orientaciones):
            con_compuertas += 1
    return total, con_compuertas


def v25_residuos_bipolar(cables, testigo, p):
    orientaciones = [testigo[cables["o%d" % indice]] % p
                     for indice in range(6)]
    potenciales = [(testigo[cables["u%d0" % vertice]]
                    + 2 * testigo[cables["u%d1" % vertice]]) % p
                   for vertice in range(4)]
    holguras = [(testigo[cables["d%d0" % indice]]
                 + 2 * testigo[cables["d%d1" % indice]]) % p
                for indice in range(6)]
    residuos = []
    for (origen, destino, _), sentido in zip(
            V25_ARISTAS_BIPOLAR, orientaciones):
        residuos.append(((2 * sentido - 1)
                         * (potenciales[destino] - potenciales[origen])
                         - 1) % p)
    bits_o_u = [testigo[cables["o%d" % indice]] % p for indice in range(6)]
    bits_o_u += [testigo[cables["u%d%d" % (vertice, bit)]] % p
                 for vertice in range(4) for bit in (0, 1)]
    bits_d = [testigo[cables["d%d%d" % (indice, bit)]] % p
              for indice in range(6) for bit in (0, 1)]
    fuentes, sumideros = v25_fuentes_sumideros(orientaciones)
    return {
        "orientaciones": orientaciones,
        "potenciales": potenciales,
        "holguras": holguras,
        "residuos": residuos,
        "booleanos_o_u": all(valor in (0, 1) for valor in bits_o_u),
        "booleanos_d": all(valor in (0, 1) for valor in bits_d),
        "monotonia_valida": holguras == residuos,
        "holguras_en_rango": all(valor < p // 2 for valor in holguras),
        "orientacion_aciclica": v25_es_aciclica_bipolar(orientaciones),
        "fuentes": fuentes,
        "sumideros": sumideros,
        "bipolar_0_3": fuentes == [0] and sumideros == [3],
        "holguras_negativas": sum(1 for valor in holguras
                                  if valor > p // 2),
    }


def v25_auditar_bipolar_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v25_residuos_bipolar(cables, testigo, p)
    bipolares, bipolares_gate = v25_contar_bipolares_y_compuertas()
    beta = v20_tutte(4, V20_ARISTAS_K4).get((1, 0), 0)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]

    def pertenece(objetivo):
        return bool(v19_monico(objetivo, p) in monicos
                    or v19_en_span(objetivo, generadores, p))

    sellos = {}
    for indice in range(6):
        bits = {}
        for bit in (0, 1):
            objetivo = v11_restriccion_r1cs(
                v25_booleana_bipolar("d%d%d" % (indice, bit)),
                n_wires, p)
            bits["d%d%d" % (indice, bit)] = {
                "sellado": pertenece(objetivo),
            }
        sellos["e%d" % indice] = {
            "sellado": all(sello["sellado"] for sello in bits.values()),
            "bits": bits,
        }
    sellos_presentes = all(sello["sellado"] for sello in sellos.values())

    anclas = {}
    for bit in (0, 1):
        objetivo = v11_restriccion_r1cs(
            v25_ancla_bipolar(0, bit, 0), n_wires, p)
        anclas["u0%d" % bit] = pertenece(objetivo)
    anclas_presentes = all(anclas.values())

    compuertas = {}
    for compuerta in V25_COMPUERTAS:
        filas = v25_compuerta_bipolar(*compuerta)
        detectadas = [pertenece(v11_restriccion_r1cs(fila, n_wires, p))
                      for fila in filas]
        compuertas[compuerta[0]] = {
            "producto": detectadas[0],
            "anulacion": detectadas[1],
            "presente": all(detectadas),
        }
    compuertas_presentes = all(
        compuerta["presente"] for compuerta in compuertas.values())

    certificado = bool(
        sellos_presentes and anclas_presentes and compuertas_presentes
        and residuos["booleanos_o_u"] and residuos["booleanos_d"]
        and residuos["monotonia_valida"] and residuos["holguras_en_rango"]
        and residuos["orientacion_aciclica"] and residuos["bipolar_0_3"]
        and bipolares == beta == V25_BIPOLARES_0_3
        and bipolares_gate == bipolares)

    familia_falla = "ninguna"
    if not certificado:
        if not sellos_presentes:
            familia_falla = "holgura_negativa"
        elif not anclas_presentes:
            familia_falla = "ancla_ausente"
        elif not compuertas_presentes:
            familia_falla = "sumidero_muerto"
        else:
            familia_falla = "testigo_no_bipolar"

    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if not certificado:
        if familia_falla == "holgura_negativa":
            testigo_forjado = v25_testigo_bipolar_holgura(p)
        else:
            testigo_forjado = v25_testigo_bipolar_muerto()
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        wtns_forjado = v20_wtns_bytes(
            binario["field_size"], p, testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = rb_parsear_wtns(wtns_forjado)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = v25_residuos_bipolar(
            cables, testigo_forjado, p)

    if certificado:
        clasificacion = "bipolar_certificado"
    elif familia_falla == "holgura_negativa":
        clasificacion = "vulnerable_bipolar_holgura_sin_sellar"
    elif familia_falla == "ancla_ausente":
        clasificacion = "vulnerable_bipolar_sin_ancla"
    elif familia_falla == "sumidero_muerto":
        clasificacion = "vulnerable_bipolar_sin_bloqueo"
    else:
        clasificacion = "vulnerable_bipolar_testigo_invalido"

    return {
        "metodo": "auditoria_tutte_bipolar_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V25_NOMBRES_BIPOLAR),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in V25_ARISTAS_BIPOLAR],
        "nodos": V25_NODOS_BIPOLAR,
        "witness_original": testigo,
        "orientaciones_originales": residuos["orientaciones"],
        "potenciales_originales": residuos["potenciales"],
        "holguras_originales": residuos["holguras"],
        "booleanos_o_u": residuos["booleanos_o_u"],
        "booleanos_d": residuos["booleanos_d"],
        "monotonia_valida": residuos["monotonia_valida"],
        "holguras_en_rango": residuos["holguras_en_rango"],
        "orientacion_aciclica": residuos["orientacion_aciclica"],
        "fuentes": residuos["fuentes"],
        "sumideros": residuos["sumideros"],
        "bipolar_0_3": residuos["bipolar_0_3"],
        "orientaciones_bipolares_0_3": bipolares,
        "beta_k4": beta,
        "bipolares_iguales_beta": bipolares == beta,
        "bipolares_con_compuertas": bipolares_gate,
        "compuertas_no_excluyen_bipolares": bipolares_gate == bipolares,
        "sellos_holgura": sellos,
        "sellos_d_presentes": sellos_presentes,
        "anclas_u0": anclas,
        "anclas_presentes": anclas_presentes,
        "compuertas": compuertas,
        "compuertas_presentes": compuertas_presentes,
        "certificado_bipolar": certificado,
        "familia_falla": familia_falla,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "orientaciones": residuos_forjado["orientaciones"],
            "potenciales": residuos_forjado["potenciales"],
            "holguras": residuos_forjado["holguras"],
            "monotonia_valida": residuos_forjado["monotonia_valida"],
            "orientacion_aciclica":
                residuos_forjado["orientacion_aciclica"],
            "fuentes": residuos_forjado["fuentes"],
            "sumideros": residuos_forjado["sumideros"],
            "bipolar_0_3": residuos_forjado["bipolar_0_3"],
            "holguras_negativas": residuos_forjado["holguras_negativas"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not certificado and forjado_satisface),
        "num_holguras_negativas": (
            0 if residuos_forjado is None
            else residuos_forjado["holguras_negativas"]),
        "clasificacion": clasificacion,
        "rc": 0 if certificado else 2,
        "verificado": True,
    }


def v25_verificar_tutte_bipolar_r1cs(entradas, fallos):
    etiqueta = "tutte_bipolar_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_bipolar_sellada_bn254"
                           if blindada
                           else "tutte_bipolar_forjable_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != len(V25_NOMBRES_BIPOLAR):
            fallos.append("%s: el modulo no tiene 31 cables" % sub)
            continue
        if binario["n_constraints"] != (42 if blindada else 34):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": nombre_cable}
                            for i, nombre_cable in
                            enumerate(V25_NOMBRES_BIPOLAR)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v25_restricciones_bipolar_esperadas(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        esperado_testigo = (v25_testigo_bipolar_valido() if blindada
                            else v25_testigo_bipolar_muerto())
        if testigo != esperado_testigo:
            fallos.append("%s: el testigo canonico no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v25_auditar_bipolar_esperado(
            binario, simbolos, wtns, blindada)
        if resultado != esperado:
            for clave in sorted(set(esperado) | set(resultado)):
                if resultado.get(clave) != esperado.get(clave):
                    fallos.append("%s: %s no recomputa" % (sub, clave))
            continue
        if resultado.get("orientaciones_bipolares_0_3") != V25_BETA_K4:
            fallos.append("%s: K4 no tiene 2 bipolares (0,3)" % sub)
        if resultado.get("beta_k4") != V25_BETA_K4:
            fallos.append("%s: beta(K4) no vale 2" % sub)
        if resultado.get("bipolares_iguales_beta") is not True:
            fallos.append("%s: el conteo no coincide con beta" % sub)
        if resultado.get("compuertas_no_excluyen_bipolares") is not True:
            fallos.append("%s: las compuertas excluyen una bipolar" % sub)
        if blindada:
            if resultado.get("clasificacion") != "bipolar_certificado":
                fallos.append("%s: la clasificacion sellada no coincide"
                              % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC sellado no es 0" % sub)
            if resultado.get("sellos_d_presentes") is not True:
                fallos.append("%s: faltan los doce sellos de holgura" % sub)
            if resultado.get("anclas_presentes") is not True:
                fallos.append("%s: falta el ancla u_0 = 0" % sub)
            if resultado.get("compuertas_presentes") is not True:
                fallos.append("%s: faltan las compuertas de no-bloqueo" % sub)
            if resultado.get("certificado_bipolar") is not True:
                fallos.append("%s: falta el certificado bipolar" % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo sellado admite una forja" % sub)
            if resultado.get("testigo_forjado") is not None:
                fallos.append("%s: un modelo sellado sintetiza una forja"
                              % sub)
        else:
            if resultado.get("clasificacion") != (
                    "vulnerable_bipolar_sin_bloqueo"):
                fallos.append("%s: la clasificacion forjable no coincide"
                              % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC forjable no es 2" % sub)
            if resultado.get("familia_falla") != "sumidero_muerto":
                fallos.append("%s: la familia de falla no es sumidero_muerto"
                              % sub)
            if resultado.get("compuertas_presentes") is not False:
                fallos.append("%s: el modelo sub-restringido contiene "
                              "compuertas" % sub)
            if resultado.get("bipolar_0_3") is not False:
                fallos.append("%s: el sumidero muerto se declara bipolar"
                              % sub)
            if resultado.get("fuentes") != [0]:
                fallos.append("%s: la forja no deja la fuente 0" % sub)
            if resultado.get("sumideros") != [2]:
                fallos.append("%s: la forja no deja el sumidero 2" % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: falta la forja del sumidero muerto" % sub)
            if resultado.get("forjado_satisface_r1cs") is not True:
                fallos.append("%s: el sumidero muerto no satisface el .r1cs"
                              % sub)
            if resultado.get("forjado_reparsea") is not True:
                fallos.append("%s: el .wtns forjado no reparsea" % sub)
            residuos = resultado.get("residuos_forjado")
            if not isinstance(residuos, dict):
                fallos.append("%s: falta el testigo forjado" % sub)
            else:
                if residuos.get("orientaciones") != [1, 1, 1, 1, 1, 0]:
                    fallos.append("%s: la forja no usa el sumidero muerto"
                                  % sub)
                if residuos.get("potenciales") != [0, 1, 3, 2]:
                    fallos.append("%s: la forja no usa u = (0,1,3,2)"
                                  % sub)
    if nombres_vistos != {"tutte_bipolar_sellada_bn254",
                          "tutte_bipolar_forjable_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)



# ---------------------------------------------------------------------------
# v26: H_ZK_56 (beta de Crapo como derivada del polinomio cromatico,
# contraccion-delecion, dualidad plana, cota y 2-conexion) y H_ZK_57
# (fijacion de calibre y maleabilidad de testigos Z2 sobre K4). Se recompone
# todo desde el recibo con biblioteca estandar y aritmetica entera exacta.
# ---------------------------------------------------------------------------

V26_GRAFOS_GREENE = ("K4", "C3", "C4", "K13", "W", "Pata")
V26_DUAL_PATA = {
    "nodos": 3,
    "aristas": [(1, 0), (1, 0), (1, 0),
                (2, 0), (2, 0), (2, 0),
                (0, 0)],
}
V26_DUAL_NODOS = {"K4": 4, "C3": 2, "C4": 2, "K13": 1, "W": 3,
                  "Pata": 3}
V26_BETA = {"K4": 2, "C3": 1, "C4": 1, "K13": 0, "W": 1, "Pata": 0}
V26_T20 = {"K4": 24, "C3": 6, "C4": 14, "K13": 8, "W": 18, "Pata": 72}
V26_ARISTAS_ORDINARIAS = {"K4": 6, "C3": 3, "C4": 4, "K13": 0, "W": 5,
                          "Pata": 6}


def v26_binomial(n, k):
    if k < 0 or k > n:
        return 0
    resultado = 1
    for j in range(k):
        resultado = resultado * (n - j) // (j + 1)
    return resultado


def v26_vertices_activos(aristas):
    return sorted({vertice for arista in aristas for vertice in arista})


def v26_compactar(nodos, aristas):
    activos = v26_vertices_activos(aristas)
    mapa = {viejo: nuevo for nuevo, viejo in enumerate(activos)}
    return len(activos), [(mapa[u], mapa[v]) for u, v in aristas]


def v26_serializar_univariado(polinomio):
    return [[exponente, coeficiente]
            for exponente, coeficiente in sorted(polinomio.items())
            if coeficiente]


def v26_cromatico(nodos, aristas):
    polinomio = v20_tutte(nodos, aristas)
    componentes = v20_componentes(nodos, aristas)
    signo = -1 if (nodos - componentes) % 2 else 1
    resultado = {}
    for (i, j), coeficiente in polinomio.items():
        if j:
            continue
        for k in range(i + 1):
            exponente = componentes + k
            termino = (signo * coeficiente * v26_binomial(i, k)
                       * (-1 if k % 2 else 1))
            resultado[exponente] = resultado.get(exponente, 0) + termino
    return {e: v for e, v in resultado.items() if v}


def v26_cromatico_reducido(nodos, aristas):
    return {exponente - 1: coeficiente
            for exponente, coeficiente in v26_cromatico(nodos, aristas).items()
            if exponente >= 1 and coeficiente}


def v26_derivada_en_uno(nodos, aristas):
    reducido = v26_cromatico_reducido(nodos, aristas)
    return sum(exponente * coeficiente
               for exponente, coeficiente in reducido.items())


def v26_signo_vertices(efectivos):
    return -1 if efectivos % 2 else 1


def v26_beta_derivada(nodos, aristas):
    aristas = list(aristas)
    if not aristas:
        return 0
    efectivos, compactas = v26_compactar(nodos, aristas)
    return (v26_signo_vertices(efectivos)
            * v26_derivada_en_uno(efectivos, compactas))


def v26_aristas_ordinarias(nodos, aristas):
    return [indice for indice in range(len(aristas))
            if aristas[indice][0] != aristas[indice][1]
            and not v20_es_puente(nodos, aristas, indice)]


def v26_es_dos_conexo(nodos, aristas):
    efectivos, compactas = v26_compactar(nodos, aristas)
    if efectivos < 3 or v20_componentes(efectivos, compactas) != 1:
        return False
    for vertice in range(efectivos):
        restantes = [(u, v) for u, v in compactas
                     if u != vertice and v != vertice]
        raices = v20_raices(efectivos, restantes)
        grupos = {raices[otro] for otro in range(efectivos)
                  if otro != vertice}
        if len(grupos) != 1:
            return False
    return True


def v26_informe_greene(nombre):
    nodos, aristas, rotacion = V20_GRAFOS[nombre]
    aristas = [tuple(arista) for arista in aristas]
    efectivos, _ = v26_compactar(nodos, aristas)
    cromatico = v26_cromatico(nodos, aristas)
    derivada = v26_derivada_en_uno(nodos, aristas)
    signo = v26_signo_vertices(efectivos)
    beta = signo * derivada
    tutte = v20_tutte(nodos, aristas)
    beta_tutte = tutte.get((1, 0), 0)
    beta_tutte_dual = tutte.get((0, 1), 0)
    ordinarias = v26_aristas_ordinarias(nodos, aristas)
    contraccion_delecion = []
    for indice in ordinarias:
        borrada = [arista for k, arista in enumerate(aristas)
                   if k != indice]
        nodos_contraidos, aristas_contraidas = v20_contratar(
            nodos, aristas, indice)
        beta_delecion = v26_beta_derivada(nodos, borrada)
        beta_contraccion = v26_beta_derivada(
            nodos_contraidos, aristas_contraidas)
        contraccion_delecion.append({
            "indice": indice,
            "arista": list(aristas[indice]),
            "beta_delecion": beta_delecion,
            "beta_contraccion": beta_contraccion,
            "suma": beta_delecion + beta_contraccion,
            "identidad": beta_delecion + beta_contraccion == beta,
        })
    if nombre in V20_PARES_DUALES:
        dual = v20_dual(nodos, aristas, rotacion)
        dual_nodos = dual["nodos"]
        dual_aristas = list(dual["aristas"])
        dual_origen = "rotacion"
    else:
        dual_nodos = V26_DUAL_PATA["nodos"]
        dual_aristas = list(V26_DUAL_PATA["aristas"])
        dual_origen = "explicito"
    beta_dual = v26_beta_derivada(dual_nodos, dual_aristas)
    tutte_2_0 = int(v20_evaluar(tutte, 2, 0))
    biconectado = v26_es_dos_conexo(nodos, aristas)
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": v20_componentes(nodos, aristas),
        "cromatico": v26_serializar_univariado(cromatico),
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


def v26_teoria_greene_esperada():
    return {
        "metodo": "tutte_greene_zaslavsky",
        "grafos": {nombre: v26_informe_greene(nombre)
                   for nombre in V26_GRAFOS_GREENE},
        "verificado": True,
    }


def v26_verificar_tutte_greene_zaslavsky(bloque, fallos):
    etiqueta = "tutte_greene_zaslavsky"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    if set(bloque) != {"metodo", "grafos", "verificado"}:
        fallos.append("%s: faltan o sobran campos" % etiqueta)
    try:
        esperado = v26_teoria_greene_esperada()
    except Exception as error:  # noqa: BLE001
        fallos.append("%s: no recomputa (%s)" % (etiqueta, error))
        return
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    grafos = bloque["grafos"]
    for nombre in V26_GRAFOS_GREENE:
        informe = grafos[nombre]
        if informe.get("beta_derivada") != V26_BETA[nombre]:
            fallos.append("%s/%s: beta derivada no vale %d"
                          % (etiqueta, nombre, V26_BETA[nombre]))
        if informe.get("beta_derivada") != (
                informe.get("signo") * informe.get("derivada_reducida", 0)):
            fallos.append("%s/%s: el signo no cuadra" % (etiqueta, nombre))
        if informe.get("beta_coincide") is not True:
            fallos.append("%s/%s: beta no coincide con el coeficiente"
                          % (etiqueta, nombre))
        if len(informe.get("aristas_ordinarias", [])) != \
                V26_ARISTAS_ORDINARIAS[nombre]:
            fallos.append("%s/%s: numero de aristas ordinarias invalido"
                          % (etiqueta, nombre))
        if informe.get("contraccion_delecion_valida") is not True:
            fallos.append("%s/%s: la contraccion-delecion falla"
                          % (etiqueta, nombre))
        if informe.get("dual_nodos") != V26_DUAL_NODOS[nombre]:
            fallos.append("%s/%s: numero de caras del dual invalido"
                          % (etiqueta, nombre))
        if len(informe.get("dual_aristas", [])) != len(
                informe.get("aristas", [])):
            fallos.append("%s/%s: el dual no conserva las aristas"
                          % (etiqueta, nombre))
        if informe.get("dualidad_valida") is not True:
            fallos.append("%s/%s: la dualidad plana no conserva beta"
                          % (etiqueta, nombre))
        if informe.get("tutte_2_0") != V26_T20[nombre]:
            fallos.append("%s/%s: T(2,0) no vale %d"
                          % (etiqueta, nombre, V26_T20[nombre]))
        if informe.get("cota_valida") is not True:
            fallos.append("%s/%s: la cota no domina a |V| beta"
                          % (etiqueta, nombre))
        if informe.get("equivalencia_dos_conexo") is not True:
            fallos.append("%s/%s: beta no equivale a la 2-conexion"
                          % (etiqueta, nombre))
    if grafos["K4"]["dos_conexo"] is not True:
        fallos.append("%s: K4 deberia ser 2-conexo" % etiqueta)
    if grafos["K13"]["dos_conexo"] is not False:
        fallos.append("%s: K13 no deberia ser 2-conexo" % etiqueta)
    if grafos["Pata"]["dos_conexo"] is not False:
        fallos.append("%s: la pata no deberia ser 2-conexa" % etiqueta)
    if grafos["Pata"]["dual_origen"] != "explicito":
        fallos.append("%s: el dual de la pata debe ser explicito" % etiqueta)
    if grafos["K4"]["dual_origen"] != "rotacion":
        fallos.append("%s: el dual de K4 debe venir de la rotacion"
                      % etiqueta)


V26_NOMBRES_CALIBRE = tuple(V25_NOMBRES_BIPOLAR) + ("delta0", "delta1")


def v26_cable_calibre(nombre):
    return V26_NOMBRES_CALIBRE.index(nombre)


def v26_booleana_calibre(nombre):
    cable = v26_cable_calibre(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1],
              [v26_cable_calibre("one"), -1]],
        "C": [],
    }


def v26_fila_calibre():
    return {
        "A": [[v26_cable_calibre("u20"), 1],
              [v26_cable_calibre("u21"), 2],
              [v26_cable_calibre("u10"), -1],
              [v26_cable_calibre("u11"), -2]],
        "B": [[v26_cable_calibre("one"), 1]],
        "C": [[v26_cable_calibre("one"), 1],
              [v26_cable_calibre("delta0"), 1],
              [v26_cable_calibre("delta1"), 2]],
    }


def v26_restricciones_calibre_esperadas(p, blindada):
    restricciones = v25_restricciones_bipolar_esperadas(p, True)
    if blindada:
        for fila in (v26_booleana_calibre("delta0"),
                     v26_booleana_calibre("delta1"),
                     v26_fila_calibre()):
            restricciones.append(v19_normalizar_restriccion(fila, p))
    return restricciones


def v26_testigo_calibre(blindada):
    orientaciones = ([1] * 6 if blindada else [1, 1, 1, 0, 1, 1])
    valores = (0, 1, 2, 3) if blindada else (0, 2, 1, 3)
    potenciales = []
    for valor in valores:
        potenciales.extend((valor % 2, valor // 2))
    holguras = []
    for valor in ((0, 1, 2, 0, 1, 0) if blindada
                  else (1, 0, 2, 0, 0, 1)):
        holguras.extend((valor % 2, valor // 2))
    compuertas = [0, 0, 0, 1] if blindada else [0, 1, 0, 0]
    return ([1] + orientaciones + potenciales + holguras
            + compuertas + [0, 0])


def v26_modelos_calibre(con_calibre):
    modelos = []
    for orientaciones in itertools.product((0, 1), repeat=6):
        if not v25_compuertas_satisfechas(orientaciones):
            continue
        for potenciales in itertools.product(range(4), repeat=4):
            if potenciales[0] != 0:
                continue
            residuos = []
            valido = True
            for (origen, destino, _), sentido in zip(
                    V25_ARISTAS_BIPOLAR, orientaciones):
                residuo = ((2 * sentido - 1)
                           * (potenciales[destino] - potenciales[origen])
                           - 1)
                if residuo not in (0, 1, 2, 3):
                    valido = False
                    break
                residuos.append(residuo)
            if not valido:
                continue
            if con_calibre:
                delta = potenciales[2] - potenciales[1] - 1
                if delta not in (0, 1, 2, 3):
                    continue
            else:
                delta = 0
            modelos.append({
                "orientaciones": list(orientaciones),
                "potenciales": list(potenciales),
                "holguras": residuos,
                "delta": delta,
            })
    return modelos


def v26_residuos_calibre(cables, testigo, p):
    orientaciones = [testigo[cables["o%d" % indice]] % p
                     for indice in range(6)]
    potenciales = [(testigo[cables["u%d0" % vertice]]
                    + 2 * testigo[cables["u%d1" % vertice]]) % p
                   for vertice in range(4)]
    holguras = [(testigo[cables["d%d0" % indice]]
                 + 2 * testigo[cables["d%d1" % indice]]) % p
                for indice in range(6)]
    deltas = [testigo[cables["delta0"]] % p,
              testigo[cables["delta1"]] % p]
    residuos = []
    for (origen, destino, indice), sentido in zip(
            V25_ARISTAS_BIPOLAR, orientaciones):
        residuos.append(((2 * sentido - 1)
                         * (potenciales[destino] - potenciales[origen])
                         - 1) % p)
    bits = [testigo[cables["o%d" % indice]] % p for indice in range(6)]
    bits += [testigo[cables["u%d%d" % (vertice, bit)]] % p
             for vertice in range(4) for bit in (0, 1)]
    bits_d = [testigo[cables["d%d%d" % (indice, bit)]] % p
              for indice in range(6) for bit in (0, 1)]
    fuentes, sumideros = v25_fuentes_sumideros(orientaciones)
    calibre = (potenciales[2] - potenciales[1] - 1
               - deltas[0] - 2 * deltas[1]) % p
    return {
        "orientaciones": orientaciones,
        "potenciales": potenciales,
        "holguras": holguras,
        "deltas": deltas,
        "booleanos_o_u": all(valor in (0, 1) for valor in bits),
        "booleanos_d": all(valor in (0, 1) for valor in bits_d),
        "booleanos_delta": all(valor in (0, 1) for valor in deltas),
        "monotonia_valida": holguras == residuos,
        "holguras_en_rango": all(valor < p // 2 for valor in holguras),
        "orientacion_aciclica": v25_es_aciclica_bipolar(orientaciones),
        "fuentes": fuentes,
        "sumideros": sumideros,
        "bipolar_0_3": fuentes == [0] and sumideros == [3],
        "calibre_residuo": calibre,
        "calibre_valido": calibre == 0,
    }


def v26_auditar_calibre_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v26_residuos_calibre(cables, testigo, p)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    filas_calibre = {
        "booleana_delta0": v26_booleana_calibre("delta0"),
        "booleana_delta1": v26_booleana_calibre("delta1"),
        "lineal_u2_menos_u1": v26_fila_calibre(),
    }
    calibre = {}
    for nombre, fila in filas_calibre.items():
        objetivo = v11_restriccion_r1cs(fila, n_wires, p)
        calibre[nombre] = bool(
            v19_monico(objetivo, p) in monicos
            or v19_en_span(objetivo, generadores, p))
    calibre_presente = all(calibre.values())
    modelos_rigidos = v26_modelos_calibre(True)
    modelos_maleables = v26_modelos_calibre(False)
    modelos = modelos_rigidos if calibre_presente else modelos_maleables
    testigo_canonico = bool(
        residuos["orientaciones"] == [1] * 6
        and residuos["potenciales"] == [0, 1, 2, 3]
        and residuos["deltas"] == [0, 0])
    certificado = bool(
        calibre_presente
        and residuos["booleanos_o_u"] and residuos["booleanos_d"]
        and residuos["booleanos_delta"]
        and residuos["monotonia_valida"]
        and residuos["holguras_en_rango"]
        and residuos["orientacion_aciclica"] and residuos["bipolar_0_3"]
        and residuos["calibre_valido"] and testigo_canonico
        and len(modelos) == 1)
    familia_falla = "ninguna"
    if not certificado:
        familia_falla = ("calibre_maleable" if not calibre_presente
                         else "testigo_no_canonico")
    if certificado:
        clasificacion = "calibre_certificado"
    elif familia_falla == "calibre_maleable":
        clasificacion = "vulnerable_calibre_maleable"
    else:
        clasificacion = "vulnerable_calibre_testigo_no_canonico"
    testigos_modelos = [
        {
            "orientaciones": modelo["orientaciones"],
            "potenciales": modelo["potenciales"],
            "holguras": modelo["holguras"],
            "delta": modelo["delta"],
        }
        for modelo in modelos
    ]
    return {
        "metodo": "auditoria_tutte_calibre_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V26_NOMBRES_CALIBRE),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in V25_ARISTAS_BIPOLAR],
        "nodos": V25_NODOS_BIPOLAR,
        "witness_original": testigo,
        "orientaciones_originales": residuos["orientaciones"],
        "potenciales_originales": residuos["potenciales"],
        "holguras_originales": residuos["holguras"],
        "deltas_originales": residuos["deltas"],
        "booleanos_o_u": residuos["booleanos_o_u"],
        "booleanos_d": residuos["booleanos_d"],
        "booleanos_delta": residuos["booleanos_delta"],
        "monotonia_valida": residuos["monotonia_valida"],
        "holguras_en_rango": residuos["holguras_en_rango"],
        "orientacion_aciclica": residuos["orientacion_aciclica"],
        "fuentes": residuos["fuentes"],
        "sumideros": residuos["sumideros"],
        "bipolar_0_3": residuos["bipolar_0_3"],
        "calibre": calibre,
        "calibre_presente": calibre_presente,
        "calibre_residuo": residuos["calibre_residuo"],
        "calibre_valido": residuos["calibre_valido"],
        "modelos_rigidos": [m["orientaciones"] for m in modelos_rigidos],
        "modelos_maleables": [m["orientaciones"] for m in modelos_maleables],
        "n_modelos": len(modelos),
        "n_modelos_esperados": (1 if calibre_presente else 2),
        "testigos_modelos": testigos_modelos,
        "testigo_canonico": testigo_canonico,
        "certificado_calibre": certificado,
        "familia_falla": familia_falla,
        "clasificacion": clasificacion,
        "rc": 0 if certificado else 2,
        "verificado": True,
    }


def v26_verificar_tutte_calibre_maleabilidad_r1cs(entradas, fallos):
    etiqueta = "tutte_calibre_maleabilidad_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_calibre_sellada_bn254" if blindada
                           else "tutte_calibre_maleable_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != len(V26_NOMBRES_CALIBRE):
            fallos.append("%s: el modulo no tiene 33 cables" % sub)
            continue
        if binario["n_constraints"] != (45 if blindada else 42):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": nombre_cable}
                            for i, nombre_cable in
                            enumerate(V26_NOMBRES_CALIBRE)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v26_restricciones_calibre_esperadas(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        if testigo != v26_testigo_calibre(blindada):
            fallos.append("%s: el testigo canonico no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v26_auditar_calibre_esperado(
            binario, simbolos, wtns, blindada)
        if resultado != esperado:
            for clave in sorted(set(esperado) | set(resultado)):
                if resultado.get(clave) != esperado.get(clave):
                    fallos.append("%s: %s no recomputa" % (sub, clave))
            continue
        if resultado.get("n_wires") != 33:
            fallos.append("%s: el circuito no tiene 33 cables" % sub)
        if resultado.get("n_modelos_esperados") != (1 if blindada else 2):
            fallos.append("%s: el numero de modelos esperado no coincide"
                          % sub)
        if resultado.get("booleanos_delta") is not True:
            fallos.append("%s: los bits de delta no son booleanos" % sub)
        if resultado.get("bipolar_0_3") is not True:
            fallos.append("%s: el testigo no es bipolar (0,3)" % sub)
        if blindada:
            if resultado.get("calibre") != {
                    "booleana_delta0": True,
                    "booleana_delta1": True,
                    "lineal_u2_menos_u1": True}:
                fallos.append("%s: la fijacion de calibre no esta en el "
                              "ideal" % sub)
            if resultado.get("calibre_presente") is not True:
                fallos.append("%s: falta la fijacion de calibre" % sub)
            if resultado.get("calibre_valido") is not True:
                fallos.append("%s: el calibre no se anula" % sub)
            if resultado.get("certificado_calibre") is not True:
                fallos.append("%s: falta el certificado de calibre" % sub)
            if resultado.get("n_modelos") != 1:
                fallos.append("%s: el modelo rigido admite %r modelos"
                              % (sub, resultado.get("n_modelos")))
            if resultado.get("testigo_canonico") is not True:
                fallos.append("%s: el testigo sellado no es canonico" % sub)
            if resultado.get("clasificacion") != "calibre_certificado":
                fallos.append("%s: la clasificacion sellada no coincide"
                              % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC sellado no es 0" % sub)
            if resultado.get("familia_falla") != "ninguna":
                fallos.append("%s: el modelo sellado declara una falla"
                              % sub)
        else:
            if resultado.get("calibre_presente") is not False:
                fallos.append("%s: el modelo maleable contiene calibre"
                              % sub)
            if resultado.get("calibre_valido") is not False:
                fallos.append("%s: el calibre maleable se declara valido"
                              % sub)
            if resultado.get("certificado_calibre") is not False:
                fallos.append("%s: el maleable se declara certificado"
                              % sub)
            if resultado.get("n_modelos") != 2:
                fallos.append("%s: el modelo maleable no admite 2 modelos"
                              % sub)
            if resultado.get("testigo_canonico") is not False:
                fallos.append("%s: el testigo maleable se declara canonico"
                              % sub)
            if resultado.get("orientaciones_originales") != [
                    1, 1, 1, 0, 1, 1]:
                fallos.append("%s: el testigo maleable no usa o'"
                              % sub)
            if resultado.get("potenciales_originales") != [0, 2, 1, 3]:
                fallos.append("%s: el testigo maleable no usa u'" % sub)
            if resultado.get("clasificacion") != (
                    "vulnerable_calibre_maleable"):
                fallos.append("%s: la clasificacion maleable no coincide"
                              % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC maleable no es 2" % sub)
            if resultado.get("familia_falla") != "calibre_maleable":
                fallos.append("%s: la familia de falla no coincide" % sub)
            if sorted(resultado.get("modelos_maleables", [])) != [
                    [1, 1, 1, 0, 1, 1], [1, 1, 1, 1, 1, 1]]:
                fallos.append("%s: los modelos maleables no coinciden"
                              % sub)
    if nombres_vistos != {"tutte_calibre_sellada_bn254",
                          "tutte_calibre_maleable_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


# ---------------------------------------------------------------------------
# v27: H_ZK_59 (flujo nulo en ningun lugar y dualidad cromatica) y H_ZK_60
# (flujo sobre V4 en R1CS binario), con H_ZK_61 (jacobiana exacta sobre F_p).
# ---------------------------------------------------------------------------

V27_VALORES_FLUJO = (2, 3, 4, 5)
V27_GRAFOS_FLUJO = ("K4", "C3", "C4", "K13", "W", "Pata")
V27_FORMAS_FLUJO = {
    "K4": [[0, -6], [1, 11], [2, -6], [3, 1]],
    "C3": [[0, -1], [1, 1]],
    "C4": [[0, -1], [1, 1]],
    "K13": [],
    "W": [[0, 2], [1, -3], [2, 1]],
    "Pata": [],
}
V27_EVALUACIONES_FLUJO = {
    "K4": [0, 0, 6, 24],
    "C3": [1, 2, 3, 4],
    "C4": [1, 2, 3, 4],
    "K13": [0, 0, 0, 0],
    "W": [0, 2, 6, 12],
    "Pata": [0, 0, 0, 0],
}
V27_BETA_FLUJO = {"K4": 2, "C3": 1, "C4": 1, "K13": 0, "W": 1,
                  "Pata": 0}


def v27_polinomio_flujo(nodos, aristas):
    """``F_G(lambda) = (-1)^{|E|-|V|+c} T_G(0, 1-lambda)`` exacto."""
    polinomio = v20_tutte(nodos, aristas)
    componentes = v20_componentes(nodos, aristas)
    signo = -1 if (len(aristas) - nodos + componentes) % 2 else 1
    resultado = {}
    for (i, j), coeficiente in polinomio.items():
        if i:
            continue
        for k in range(j + 1):
            termino = (signo * coeficiente * v26_binomial(j, k)
                       * (-1 if k % 2 else 1))
            resultado[k] = resultado.get(k, 0) + termino
    return {e: v for e, v in resultado.items() if v}


def v27_evaluar_univariado(polinomio, q):
    return sum(coeficiente * q ** exponente
               for exponente, coeficiente in polinomio.items())


def v27_contar_flujos(nodos, aristas, q):
    total = 0
    for flujo in itertools.product(range(1, q), repeat=len(aristas)):
        if all(residuo == 0
               for residuo in v20_kcl(nodos, aristas, flujo, q)):
            total += 1
    return total


def v27_dual_flujo(nombre):
    nodos, aristas, rotacion = V20_GRAFOS[nombre]
    aristas = [tuple(arista) for arista in aristas]
    if nombre in V20_PARES_DUALES:
        dual = v20_dual(nodos, aristas, rotacion)
        return dual["nodos"], list(dual["aristas"]), "rotacion"
    return (V26_DUAL_PATA["nodos"], list(V26_DUAL_PATA["aristas"]),
            "explicito")


def v27_informe_flujo(nombre):
    nodos, aristas, _ = V20_GRAFOS[nombre]
    aristas = [tuple(arista) for arista in aristas]
    polinomio = v27_polinomio_flujo(nodos, aristas)
    brutos = {}
    polinomios_k = {}
    for q in V27_VALORES_FLUJO:
        clave = str(q)
        brutos[clave] = v27_contar_flujos(nodos, aristas, q)
        polinomios_k[clave] = v27_evaluar_univariado(polinomio, q)
    identidad = all(brutos[clave] == polinomios_k[clave]
                    for clave in brutos)
    dual_nodos, dual_aristas, dual_origen = v27_dual_flujo(nombre)
    dual_cromatico = v26_cromatico(dual_nodos, dual_aristas)
    dual_reducido = v26_cromatico_reducido(dual_nodos, dual_aristas)
    derivada = sum(exponente * coeficiente
                   for exponente, coeficiente in polinomio.items())
    signo = -1 if (len(aristas) - nodos) % 2 else 1
    beta = signo * derivada
    puentes = [indice for indice in range(len(aristas))
               if v20_es_puente(nodos, aristas, indice)]
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": v20_componentes(nodos, aristas),
        "puentes": [{"indice": indice, "arista": list(aristas[indice])}
                    for indice in puentes],
        "flujos": v26_serializar_univariado(polinomio),
        "evaluaciones": brutos,
        "evaluaciones_polinomio": polinomios_k,
        "identidad_bruta": identidad,
        "dual_origen": dual_origen,
        "dual_nodos": dual_nodos,
        "dual_aristas": [list(arista) for arista in dual_aristas],
        "dual_cromatico": v26_serializar_univariado(dual_cromatico),
        "dual_cromatico_reducido":
            v26_serializar_univariado(dual_reducido),
        "dualidad_valida": polinomio == dual_reducido,
        "derivada_en_uno": derivada,
        "signo_derivada": signo,
        "beta_derivada": beta,
        "beta_coincide": beta == V27_BETA_FLUJO[nombre],
        "sin_puentes": not puentes,
    }


def v27_teoria_flujo_esperada():
    return {
        "metodo": "tutte_flujo_nowhere_zero",
        "variable": "lambda",
        "valores": list(V27_VALORES_FLUJO),
        "grafos": {nombre: v27_informe_flujo(nombre)
                   for nombre in V27_GRAFOS_FLUJO},
        "verificado": True,
    }


def v27_verificar_tutte_flujo_nowhere_zero(bloque, fallos):
    etiqueta = "tutte_flujo_nowhere_zero"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    if set(bloque) != {"metodo", "variable", "valores", "grafos",
                       "verificado"}:
        fallos.append("%s: faltan o sobran campos" % etiqueta)
    try:
        esperado = v27_teoria_flujo_esperada()
    except Exception as error:  # noqa: BLE001
        fallos.append("%s: no recomputa (%s)" % (etiqueta, error))
        return
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    grafos = bloque["grafos"]
    for nombre, forma in V27_FORMAS_FLUJO.items():
        informe = grafos[nombre]
        if informe.get("flujos") != forma:
            fallos.append("%s/%s: el polinomio no coincide con la forma "
                          "cerrada" % (etiqueta, nombre))
        valores = [informe.get("evaluaciones", {}).get(str(q))
                   for q in V27_VALORES_FLUJO]
        if valores != V27_EVALUACIONES_FLUJO[nombre]:
            fallos.append("%s/%s: las evaluaciones no coinciden"
                          % (etiqueta, nombre))
        if informe.get("identidad_bruta") is not True:
            fallos.append("%s/%s: el conteo bruto no coincide con el "
                          "polinomio" % (etiqueta, nombre))
        if informe.get("dualidad_valida") is not True:
            fallos.append("%s/%s: F_G no coincide con P_{G*}/lambda"
                          % (etiqueta, nombre))
        if informe.get("beta_derivada") != V27_BETA_FLUJO[nombre]:
            fallos.append("%s/%s: la derivada no recupera beta"
                          % (etiqueta, nombre))
        if (informe.get("beta_derivada") == 0) != bool(
                informe.get("puentes")):
            fallos.append("%s/%s: beta no se anula con los puentes"
                          % (etiqueta, nombre))


V27_NOMBRES_FLUJO_V4 = (
    ["one"]
    + ["x%d" % indice for indice in range(6)]
    + ["y%d" % indice for indice in range(6)]
    + ["cx%d" % vertice for vertice in range(4)]
    + ["cy%d" % vertice for vertice in range(4)]
)
V27_ARISTAS_FLUJO_V4 = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]
V27_NODOS_FLUJO_V4 = 4
V27_ELEMENTOS_V4 = ((0, 0), (1, 0), (0, 1), (1, 1))
V27_FLUJO_CANONICO = ((1, 0), (0, 1), (1, 1), (1, 1), (0, 1), (1, 0))
V27_FLUJO_CERO_PERMITIDO = ((1, 0), (0, 1), (1, 1), (0, 1), (1, 1), (0, 0))


def v27_cable_flujo_v4(nombre):
    return V27_NOMBRES_FLUJO_V4.index(nombre)


def v27_booleana_flujo_v4(nombre):
    cable = v27_cable_flujo_v4(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1], [v27_cable_flujo_v4("one"), -1]],
        "C": [],
    }


def v27_terminos_paridad_flujo_v4():
    filas = []
    for vertice in range(V27_NODOS_FLUJO_V4):
        for coordenada in ("x", "y"):
            fila = []
            for origen, destino, indice in V27_ARISTAS_FLUJO_V4:
                if vertice in (origen, destino):
                    fila.append((v27_cable_flujo_v4(
                        "%s%d" % (coordenada, indice)), 1))
            fila.append((v27_cable_flujo_v4(
                "c%s%d" % (coordenada, vertice)), -2))
            filas.append(fila)
    return filas


def v27_compuerta_no_cero_flujo_v4(indice):
    cable_x = v27_cable_flujo_v4("x%d" % indice)
    cable_y = v27_cable_flujo_v4("y%d" % indice)
    return {
        "A": [[cable_x, 1]],
        "B": [[cable_y, 1]],
        "C": [[cable_x, 1], [cable_y, 1],
              [v27_cable_flujo_v4("one"), -1]],
    }


def v27_restricciones_flujo_v4(p, blindada):
    n_wires = len(V27_NOMBRES_FLUJO_V4)
    restricciones = []
    for nombre in V27_NOMBRES_FLUJO_V4[1:]:
        restricciones.append(v27_booleana_flujo_v4(nombre))
    for fila in v27_terminos_paridad_flujo_v4():
        restricciones.append(v22_restriccion_lineal(fila, n_wires, p))
    for _, _, indice in V27_ARISTAS_FLUJO_V4:
        if not blindada and indice == 5:
            continue
        restricciones.append(v27_compuerta_no_cero_flujo_v4(indice))
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v27_acarreos_flujo_v4(flujos):
    acarreos_x = []
    acarreos_y = []
    for vertice in range(V27_NODOS_FLUJO_V4):
        for coordenada, destino in ((0, acarreos_x), (1, acarreos_y)):
            total = sum(
                flujos[indice][coordenada]
                for origen, final, indice in V27_ARISTAS_FLUJO_V4
                if vertice in (origen, final))
            if total % 2:
                return None
            acarreo = total // 2
            if acarreo not in (0, 1):
                return None
            destino.append(acarreo)
    return acarreos_x + acarreos_y


def v27_testigo_flujo_v4(flujos):
    acarreos = v27_acarreos_flujo_v4(flujos)
    if acarreos is None:
        return None
    return ([1] + [flujo[0] for flujo in flujos]
            + [flujo[1] for flujo in flujos] + list(acarreos))


def v27_residuos_flujo_v4(cables, testigo, p):
    bits = [testigo[cables[nombre]] % p
            for nombre in V27_NOMBRES_FLUJO_V4 if nombre != "one"]
    flujos = [(testigo[cables["x%d" % indice]] % p,
               testigo[cables["y%d" % indice]] % p)
              for indice in range(len(V27_ARISTAS_FLUJO_V4))]
    booleanos = all(valor in (0, 1) for valor in bits)
    paridad = []
    for vertice in range(V27_NODOS_FLUJO_V4):
        for coordenada in (0, 1):
            total = sum(flujos[indice][coordenada]
                        for origen, final, indice in V27_ARISTAS_FLUJO_V4
                        if vertice in (origen, final))
            paridad.append({
                "vertice": vertice,
                "coordenada": "xy"[coordenada],
                "total": total,
                "par": total % 2,
                "valido": total % 2 == 0 and total // 2 in (0, 1),
            })
    aristas_cero = ["e%d" % indice
                    for indice, flujo in enumerate(flujos)
                    if flujo == (0, 0)]
    return {
        "bits": bits,
        "flujos": [[flujo[0], flujo[1]] for flujo in flujos],
        "booleanos": booleanos,
        "paridad": paridad,
        "paridad_valida": all(entrada["valido"] for entrada in paridad),
        "flujos_sin_ceros": not aristas_cero,
        "aristas_cero": aristas_cero,
    }


def v27_modelos_flujo_v4(binario):
    modelos = []
    for combinacion in itertools.product(V27_ELEMENTOS_V4, repeat=6):
        testigo = v27_testigo_flujo_v4(combinacion)
        if testigo is None:
            continue
        if v20_satisfaccion(binario, testigo):
            modelos.append({
                "flujos": [[flujo[0], flujo[1]]
                           for flujo in combinacion],
                "testigo": testigo,
            })
    return modelos


def v27_serializar_wtns(p, field_size, testigo):
    def u32(valor):
        return valor.to_bytes(4, "little")

    def u64(valor):
        return valor.to_bytes(8, "little")

    cabecera = (u32(field_size) + p.to_bytes(field_size, "little")
                + u32(len(testigo)))
    cuerpo = b"".join(valor.to_bytes(field_size, "little")
                     for valor in testigo)
    return b"".join([
        b"wtns", u32(2), u32(2),
        u32(1), u64(len(cabecera)), cabecera,
        u32(2), u64(len(cuerpo)), cuerpo,
    ])


def v27_jacobiana_filas(binario, testigo):
    p = binario["p"]
    n_wires = binario["n_wires"]
    filas = []
    for restriccion in binario["restricciones"]:
        densa = []
        for campo in ("A", "B", "C"):
            fila = [0] * n_wires
            for cable, coeficiente in (restriccion.get(campo) or []):
                fila[cable] = (fila[cable] + coeficiente) % p
            densa.append(fila)
        valor_a = sum(a * w for a, w in zip(densa[0], testigo)) % p
        valor_b = sum(b * w for b, w in zip(densa[1], testigo)) % p
        filas.append([
            (densa[0][j] * valor_b + densa[1][j] * valor_a
             - densa[2][j]) % p
            for j in range(1, n_wires)])
    return filas


def v27_perfil_jacobiano(binario, testigo):
    n_wires = binario["n_wires"]
    rango = v16_rango_mod(v27_jacobiana_filas(binario, testigo),
                          n_wires - 1, binario["p"])
    return {
        "n_wires": n_wires,
        "n_constraints": binario["n_constraints"],
        "rango_jacobiano_fp": rango,
        "grados_libertad_locales": n_wires - 1 - rango,
    }


def v27_auditar_flujo_v4_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v27_residuos_flujo_v4(cables, testigo, p)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    compuertas = {}
    for _, _, indice in V27_ARISTAS_FLUJO_V4:
        objetivo = v11_restriccion_r1cs(
            v27_compuerta_no_cero_flujo_v4(indice), n_wires, p)
        en_generadores = v19_monico(objetivo, p) in monicos
        en_span = v19_en_span(objetivo, generadores, p)
        compuertas["e%d" % indice] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellada": bool(en_generadores or en_span),
        }
    compuertas_presentes = all(compuerta["sellada"]
                               for compuerta in compuertas.values())
    certificado = bool(
        compuertas_presentes
        and residuos["booleanos"]
        and residuos["paridad_valida"]
        and residuos["flujos_sin_ceros"])
    modelos = v27_modelos_flujo_v4(binario)
    esperados = 6 if compuertas_presentes else 12
    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if not compuertas_presentes:
        for modelo in modelos:
            if any(flujo == [0, 0] for flujo in modelo["flujos"]):
                testigo_forjado = modelo["testigo"]
                break
        if testigo_forjado is None:
            raise ValueError("la compuerta ausente no sintetiza un cero")
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        wtns_forjado = v27_serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = rb_parsear_wtns(wtns_forjado)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = v27_residuos_flujo_v4(
            cables, testigo_forjado, p)
    perfil = v27_perfil_jacobiano(binario, testigo)
    return {
        "metodo": "auditoria_tutte_flujo_v4_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V27_NOMBRES_FLUJO_V4),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in V27_ARISTAS_FLUJO_V4],
        "nodos": V27_NODOS_FLUJO_V4,
        "witness_original": testigo,
        "bits_originales": residuos["bits"],
        "flujos_originales": residuos["flujos"],
        "booleanos": residuos["booleanos"],
        "paridad": residuos["paridad"],
        "paridad_valida": residuos["paridad_valida"],
        "flujos_sin_ceros": residuos["flujos_sin_ceros"],
        "aristas_cero": residuos["aristas_cero"],
        "compuertas_no_cero": compuertas,
        "compuertas_presentes": compuertas_presentes,
        "certificado_flujo_v4": certificado,
        "modelos": modelos,
        "n_modelos": len(modelos),
        "n_modelos_esperados": esperados,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "flujos": residuos_forjado["flujos"],
            "booleanos": residuos_forjado["booleanos"],
            "paridad_valida": residuos_forjado["paridad_valida"],
            "flujos_sin_ceros": residuos_forjado["flujos_sin_ceros"],
            "aristas_cero": residuos_forjado["aristas_cero"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not compuertas_presentes and forjado_satisface),
        "num_flujos_cero": (0 if residuos_forjado is None
                            else len(residuos_forjado["aristas_cero"])),
        "rango_jacobiano_fp": perfil["rango_jacobiano_fp"],
        "grados_libertad_locales": perfil["grados_libertad_locales"],
        "clasificacion": ("flujo_v4_sin_ceros_certificado"
                          if compuertas_presentes
                          else "vulnerable_flujo_v4_cero_permitido"),
        "rc": 0 if compuertas_presentes else 2,
        "verificado": True,
    }


def v27_auditar_flujo_v4(binario, simbolos, wtns, blindada):
    return v27_auditar_flujo_v4_esperado(
        binario, simbolos, wtns, blindada)


def v27_verificar_tutte_flujo_v4_r1cs(entradas, fallos):
    etiqueta = "tutte_flujo_v4_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_flujo_v4_blindado_bn254" if blindada
                           else "tutte_flujo_v4_cero_permitido_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != len(V27_NOMBRES_FLUJO_V4):
            fallos.append("%s: el modulo no tiene 21 cables" % sub)
            continue
        if binario["n_constraints"] != (34 if blindada else 33):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": nombre_cable}
                            for i, nombre_cable in
                            enumerate(V27_NOMBRES_FLUJO_V4)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v27_restricciones_flujo_v4(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        esperado_testigo = v27_testigo_flujo_v4(
            V27_FLUJO_CANONICO if blindada else V27_FLUJO_CANONICO)
        if testigo != esperado_testigo:
            fallos.append("%s: el testigo canonico no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v27_auditar_flujo_v4_esperado(
            binario, simbolos, wtns, blindada)
        if resultado != esperado:
            for clave in sorted(set(esperado) | set(resultado)):
                if resultado.get(clave) != esperado.get(clave):
                    fallos.append("%s: %s no recomputa" % (sub, clave))
            continue
        if resultado.get("n_wires") != 21:
            fallos.append("%s: el circuito no tiene 21 cables" % sub)
        if resultado.get("n_modelos_esperados") != (6 if blindada else 12):
            fallos.append("%s: el numero de modelos esperado no coincide"
                          % sub)
        if resultado.get("booleanos") is not True:
            fallos.append("%s: los bits del flujo no son booleanos" % sub)
        if resultado.get("paridad_valida") is not True:
            fallos.append("%s: la paridad no se cierra" % sub)
        if resultado.get("flujos_sin_ceros") is not True:
            fallos.append("%s: el testigo original tiene un cero" % sub)
        if resultado.get("grados_libertad_locales") != (
                resultado.get("n_wires") - 1
                - resultado.get("rango_jacobiano_fp")):
            fallos.append("%s: los grados de libertad no cuadran" % sub)
        if blindada:
            if resultado.get("compuertas_presentes") is not True:
                fallos.append("%s: faltan compuertas no cero" % sub)
            if resultado.get("certificado_flujo_v4") is not True:
                fallos.append("%s: falta el certificado de flujo" % sub)
            if resultado.get("n_modelos") != 6:
                fallos.append("%s: el modelo blindado no admite 6 modelos"
                              % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo blindado admite forja" % sub)
            if resultado.get("clasificacion") != (
                    "flujo_v4_sin_ceros_certificado"):
                fallos.append("%s: la clasificacion blindada no coincide"
                              % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC blindado no es 0" % sub)
        else:
            if resultado.get("compuertas_presentes") is not False:
                fallos.append("%s: el modelo cero permitido contiene la "
                              "compuerta de e5" % sub)
            if resultado.get("certificado_flujo_v4") is not False:
                fallos.append("%s: el modelo cero permitido se certifica"
                              % sub)
            if resultado.get("n_modelos") != 12:
                fallos.append("%s: el modelo cero permitido no admite 12 "
                              "modelos" % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: falta la forja con e5 = 0" % sub)
            if resultado.get("num_flujos_cero") != 1:
                fallos.append("%s: la forja no anula exactamente una arista"
                              % sub)
            if resultado.get("clasificacion") != (
                    "vulnerable_flujo_v4_cero_permitido"):
                fallos.append("%s: la clasificacion cero permitido no "
                              "coincide" % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC cero permitido no es 2" % sub)
    if nombres_vistos != {"tutte_flujo_v4_blindado_bn254",
                          "tutte_flujo_v4_cero_permitido_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


# ---------------------------------------------------------------------------
# v28: H_ZK_62 (ciclos y cortes sobre F2 y criterio euleriano) y H_ZK_63
# (espacio de ciclos F2 de K4 en R1CS binario), con H_ZK_64 (tricotomia del
# regimen de grados de libertad).
# ---------------------------------------------------------------------------

V28_GRAFOS_CICLOS = ("K4", "C3", "C4", "K13", "W", "Pata")
V28_CICLOS_CANONICOS = {
    "K4": {"dim_cortes": 3, "dim_ciclos": 3, "euleriano": False},
    "C3": {"dim_cortes": 2, "dim_ciclos": 1, "euleriano": True},
    "C4": {"dim_cortes": 3, "dim_ciclos": 1, "euleriano": True},
    "K13": {"dim_cortes": 3, "dim_ciclos": 0, "euleriano": False},
    "W": {"dim_cortes": 3, "dim_ciclos": 2, "euleriano": False},
    "Pata": {"dim_cortes": 5, "dim_ciclos": 2, "euleriano": False},
}
V28_CARDINALIDADES = {
    "K4": (8, 8),
    "C3": (4, 2),
    "C4": (8, 2),
    "K13": (8, 1),
    "W": (8, 4),
    "Pata": (32, 4),
}
V28_RADICALES = {"K4": 2, "C3": 0, "C4": 1, "K13": 0, "W": 1,
                 "Pata": 0}
V28_NOMBRES_CICLOS = (
    ["one"]
    + ["z%d" % indice for indice in range(6)]
    + ["c%d" % vertice for vertice in range(4)]
)
V28_ARISTAS_CICLOS = [
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
]
V28_NODOS_CICLOS = 4
V28_BOOLEANAS_OMITIDAS = ("z5", "c2", "c3")
V28_CICLOS_CANONICO = (1, 1, 0, 1, 0, 0)
V28_CICLOS_FORJADO = (0, 0, 0, 0, 0, 2)


def v28_rango_f2(filas, columnas):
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


def v28_vector_f2(mascara, ancho):
    return [(mascara >> posicion) & 1 for posicion in range(ancho)]


def v28_en_kernel_f2(matriz, vector):
    for fila in matriz:
        if sum(a * b for a, b in zip(fila, vector)) % 2:
            return False
    return True


def v28_en_fila_f2(matriz, vector):
    columnas = len(vector)
    return (v28_rango_f2(matriz, columnas)
            == v28_rango_f2([list(fila) for fila in matriz]
                            + [list(vector)], columnas))


def v28_base_f2(vectores, columnas):
    base = []
    rango = 0
    for vector in vectores:
        nuevo = v28_rango_f2(base + [list(vector)], columnas)
        if nuevo > rango:
            base.append(list(vector))
            rango = nuevo
    return base


def v28_grados_f2(nodos, aristas):
    grados = [0] * nodos
    for u, v in aristas:
        if u == v:
            grados[u] += 2
        else:
            grados[u] += 1
            grados[v] += 1
    return grados


def v28_informe_ciclos(nombre):
    nodos, aristas_brutas, _ = V20_GRAFOS[nombre]
    aristas = [tuple(arista) for arista in aristas_brutas]
    componentes = v20_componentes(nodos, aristas)
    incidencia = []
    for vertice in range(nodos):
        fila = []
        for u, v in aristas:
            incidencias = ((1 if u == vertice else 0)
                           + (1 if v == vertice else 0))
            fila.append(incidencias % 2)
        incidencia.append(fila)
    columnas = len(aristas)
    rango = v28_rango_f2(incidencia, columnas)
    dim_cortes = rango
    dim_ciclos = columnas - rango
    cortes = []
    ciclos = []
    interseccion = []
    for mascara in range(1 << columnas):
        vector = v28_vector_f2(mascara, columnas)
        es_ciclo = v28_en_kernel_f2(incidencia, vector)
        es_corte = v28_en_fila_f2(incidencia, vector)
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
    tutte = v20_tutte(nodos, aristas)

    def evaluar(x, y):
        return sum(coeficiente * x ** i * y ** j
                   for (i, j), coeficiente in tutte.items())

    tutte_22 = evaluar(2, 2)
    tutte_21 = evaluar(2, 1)
    tutte_12 = evaluar(1, 2)
    grados = v28_grados_f2(nodos, aristas)
    todos_pares = all(grado % 2 == 0 for grado in grados)
    unos = [1] * columnas
    unos_en_ciclos = v28_en_kernel_f2(incidencia, unos)
    flujo_polinomio = v27_polinomio_flujo(nodos, aristas)
    flujo_2 = v27_evaluar_univariado(flujo_polinomio, 2)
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
        "base_cortes": v28_base_f2(cortes, columnas),
        "base_ciclos": v28_base_f2(ciclos, columnas),
        "ortogonal": ortogonal,
        "cardinalidad_interseccion": len(interseccion),
        "dim_interseccion": dim_interseccion,
        "cardinalidad_suma": len(suma),
        "descomposicion_directa": len(interseccion) == 1,
        "tutte_2_2": tutte_22,
        "tutte_2_1": tutte_21,
        "tutte_1_2": tutte_12,
        "producto_bosques_conexos": tutte_21 * tutte_12,
        "identidad_tutte_2_2": tutte_22 == (1 << columnas),
        "factorizacion_tutte_valida":
            tutte_21 * tutte_12 == (1 << columnas),
        "todos_grados_pares": todos_pares,
        "unos_en_ciclos": unos_en_ciclos,
        "flujo_2": flujo_2,
        "euleriano": flujo_2 == 1,
    }


def v28_teoria_ciclos_cortes():
    return {
        "metodo": "tutte_ciclos_cortes_f2",
        "campo": "F2",
        "grafos": {nombre: v28_informe_ciclos(nombre)
                   for nombre in V28_GRAFOS_CICLOS},
        "verificado": True,
    }


def v28_verificar_tutte_ciclos_cortes_f2(bloque, fallos):
    etiqueta = "tutte_ciclos_cortes_f2"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v28_teoria_ciclos_cortes()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    grafos = bloque["grafos"]
    if set(grafos) != set(V28_GRAFOS_CICLOS):
        fallos.append("%s: faltan o sobran grafos" % etiqueta)
        return
    for nombre in V28_GRAFOS_CICLOS:
        informe = grafos[nombre]
        canonico = V28_CICLOS_CANONICOS[nombre]
        sub = "%s/%s" % (etiqueta, nombre)
        if informe["dim_cortes"] != canonico["dim_cortes"]:
            fallos.append("%s: dimension de cortes" % sub)
        if informe["dim_ciclos"] != canonico["dim_ciclos"]:
            fallos.append("%s: dimension de ciclos" % sub)
        if informe["euleriano"] != canonico["euleriano"]:
            fallos.append("%s: criterio euleriano" % sub)
        if (informe["dim_cortes"] + informe["dim_ciclos"]
                != len(informe["aristas"])):
            fallos.append("%s: las dimensiones no suman |E|" % sub)
        if informe["cardinalidad_cortes"] != 1 << informe["dim_cortes"]:
            fallos.append("%s: cardinalidad de cortes" % sub)
        if informe["cardinalidad_ciclos"] != 1 << informe["dim_ciclos"]:
            fallos.append("%s: cardinalidad de ciclos" % sub)
        if not informe["ortogonal"]:
            fallos.append("%s: cortes y ciclos no son ortogonales" % sub)
        if (informe["cardinalidad_cortes"]
                * informe["cardinalidad_ciclos"]
                != informe["aristas_potencia_dos"]):
            fallos.append("%s: el producto no vale 2^|E|" % sub)
        if informe["cardinalidad_suma"] != (
                1 << (informe["dim_cortes"] + informe["dim_ciclos"]
                      - informe["dim_interseccion"])):
            fallos.append("%s: la suma no es exacta" % sub)
        if informe["tutte_2_2"] != informe["aristas_potencia_dos"]:
            fallos.append("%s: T_G(2,2) no vale 2^|E|" % sub)
        if informe["todos_grados_pares"] != informe["unos_en_ciclos"]:
            fallos.append("%s: el vector unos no coincide" % sub)
        if informe["unos_en_ciclos"] != informe["euleriano"]:
            fallos.append("%s: F_G(2) no coincide con Euler" % sub)
        if len(informe["base_cortes"]) != informe["dim_cortes"]:
            fallos.append("%s: base de cortes incorrecta" % sub)
        if len(informe["base_ciclos"]) != informe["dim_ciclos"]:
            fallos.append("%s: base de ciclos incorrecta" % sub)
        cardinales = V28_CARDINALIDADES[nombre]
        if (informe["cardinalidad_cortes"],
                informe["cardinalidad_ciclos"]) != cardinales:
            fallos.append("%s: cardinalidades canonicas" % sub)
        if informe["dim_interseccion"] != V28_RADICALES[nombre]:
            fallos.append("%s: dimension del radical" % sub)
    k4 = grafos["K4"]
    if k4["tutte_2_1"] != 38 or k4["tutte_1_2"] != 38:
        fallos.append("%s: los bosques/conexos de K4 no son 38 y 38"
                      % etiqueta)
    if k4["producto_bosques_conexos"] != 1444:
        fallos.append("%s: 38*38 no vale 1444" % etiqueta)
    if k4["factorizacion_tutte_valida"]:
        fallos.append("%s: K4 no puede factorizar 2^6" % etiqueta)
    if not grafos["K13"]["factorizacion_tutte_valida"]:
        fallos.append("%s: el arbol deberia factorizar 2^|E|" % etiqueta)
    for nombre in ("C3", "C4"):
        if grafos[nombre]["flujo_2"] != 1:
            fallos.append("%s/%s: F_G(2) deberia valer 1"
                          % (etiqueta, nombre))
    for nombre in ("K4", "K13", "W", "Pata"):
        if grafos[nombre]["flujo_2"] != 0:
            fallos.append("%s/%s: F_G(2) deberia valer 0"
                          % (etiqueta, nombre))
    for nombre in ("K4", "C4", "W"):
        if grafos[nombre]["descomposicion_directa"]:
            fallos.append("%s/%s: un ciclo tambien es corte"
                          % (etiqueta, nombre))


def v28_cable_ciclos(nombre):
    return V28_NOMBRES_CICLOS.index(nombre)


def v28_booleana_ciclos(nombre):
    cable = v28_cable_ciclos(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1], [v28_cable_ciclos("one"), -1]],
        "C": [],
    }


def v28_terminos_paridad_ciclos():
    filas = []
    for vertice in range(V28_NODOS_CICLOS):
        fila = []
        for origen, destino, indice in V28_ARISTAS_CICLOS:
            if vertice in (origen, destino):
                fila.append((v28_cable_ciclos("z%d" % indice), 1))
        fila.append((v28_cable_ciclos("c%d" % vertice), -2))
        filas.append(fila)
    return filas


def v28_restricciones_ciclos_f2(p, blindada):
    n_wires = len(V28_NOMBRES_CICLOS)
    restricciones = []
    for nombre in V28_NOMBRES_CICLOS[1:]:
        if not blindada and nombre in V28_BOOLEANAS_OMITIDAS:
            continue
        restricciones.append(v28_booleana_ciclos(nombre))
    for fila in v28_terminos_paridad_ciclos():
        restricciones.append(v22_restriccion_lineal(fila, n_wires, p))
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v28_acarreos_ciclos(indicadores):
    acarreos = []
    for vertice in range(V28_NODOS_CICLOS):
        total = sum(
            indicadores[indice]
            for origen, destino, indice in V28_ARISTAS_CICLOS
            if vertice in (origen, destino))
        if total % 2:
            return None
        acarreo = total // 2
        if acarreo not in (0, 1):
            return None
        acarreos.append(acarreo)
    return acarreos


def v28_testigo_ciclos(indicadores):
    acarreos = v28_acarreos_ciclos(indicadores)
    if acarreos is None:
        return None
    return [1] + list(indicadores) + list(acarreos)


def v28_residuos_ciclos(cables, testigo, p):
    indicadores = [testigo[cables["z%d" % indice]] % p
                   for indice in range(len(V28_ARISTAS_CICLOS))]
    acarreos = [testigo[cables["c%d" % vertice]] % p
                for vertice in range(V28_NODOS_CICLOS)]
    booleanos = all(valor in (0, 1)
                    for valor in indicadores + acarreos)
    paridad = []
    for vertice in range(V28_NODOS_CICLOS):
        total = sum(
            indicadores[indice]
            for origen, destino, indice in V28_ARISTAS_CICLOS
            if vertice in (origen, destino))
        paridad.append({
            "vertice": vertice,
            "total": total,
            "par": total % 2,
            "acarreo": acarreos[vertice],
            "valido": (total - 2 * acarreos[vertice]) % p == 0,
            "par_entera": total % 2 == 0,
        })
    return {
        "z": indicadores,
        "c": acarreos,
        "booleanos": booleanos,
        "paridad": paridad,
        "paridad_valida": all(entrada["valido"]
                              for entrada in paridad),
        "en_kernel_f2": all(entrada["par_entera"]
                            for entrada in paridad),
        "z_no_binarios": ["z%d" % indice
                          for indice, valor in enumerate(indicadores)
                          if valor not in (0, 1)],
    }


def v28_modelos_ciclos(binario):
    modelos = []
    for indicadores in itertools.product((0, 1),
                                         repeat=len(V28_ARISTAS_CICLOS)):
        testigo = v28_testigo_ciclos(indicadores)
        if testigo is None:
            continue
        if v20_satisfaccion(binario, testigo):
            modelos.append({
                "z": list(indicadores),
                "c": testigo[7:],
                "testigo": testigo,
            })
    return modelos


def v28_auditar_ciclos_f2_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v28_residuos_ciclos(cables, testigo, p)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    booleanas = {}
    for nombre in V28_NOMBRES_CICLOS[1:]:
        objetivo = v11_restriccion_r1cs(
            v28_booleana_ciclos(nombre), n_wires, p)
        en_generadores = v19_monico(objetivo, p) in monicos
        en_span = v19_en_span(objetivo, generadores, p)
        booleanas[nombre] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellada": bool(en_generadores or en_span),
        }
    completas = all(entrada["sellada"] for entrada in booleanas.values())
    certificado = bool(
        completas
        and residuos["booleanos"]
        and residuos["paridad_valida"]
        and residuos["en_kernel_f2"])
    modelos = v28_modelos_ciclos(binario)
    esperados = 8 if completas else None
    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if not completas:
        testigo_forjado = v28_testigo_ciclos(V28_CICLOS_FORJADO)
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        wtns_forjado = v27_serializar_wtns(
            p, binario["field_size"], testigo_forjado)
        wtns_forjado_hex = wtns_forjado.hex()
        wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
        reparseado = rb_parsear_wtns(wtns_forjado)
        forjado_reparsea = reparseado["witness"] == testigo_forjado
        residuos_forjado = v28_residuos_ciclos(
            cables, testigo_forjado, p)
    perfil = v27_perfil_jacobiano(binario, testigo)
    return {
        "metodo": "auditoria_tutte_ciclos_f2_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V28_NOMBRES_CICLOS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in V28_ARISTAS_CICLOS],
        "nodos": V28_NODOS_CICLOS,
        "witness_original": testigo,
        "z_originales": residuos["z"],
        "c_originales": residuos["c"],
        "booleanos": residuos["booleanos"],
        "paridad": residuos["paridad"],
        "paridad_valida": residuos["paridad_valida"],
        "en_kernel_f2": residuos["en_kernel_f2"],
        "z_no_binarios": residuos["z_no_binarios"],
        "booleanas": booleanas,
        "booleanas_completas": completas,
        "certificado_ciclos_f2": certificado,
        "modelos": modelos,
        "n_modelos": len(modelos) if completas else None,
        "n_modelos_binarios": len(modelos),
        "n_modelos_esperados": esperados,
        "continuo": not completas,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "z": residuos_forjado["z"],
            "c": residuos_forjado["c"],
            "booleanos": residuos_forjado["booleanos"],
            "paridad_valida": residuos_forjado["paridad_valida"],
            "en_kernel_f2": residuos_forjado["en_kernel_f2"],
            "z_no_binarios": residuos_forjado["z_no_binarios"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not completas and forjado_satisface),
        "rango_jacobiano_fp": perfil["rango_jacobiano_fp"],
        "grados_libertad_locales": perfil["grados_libertad_locales"],
        "clasificacion": ("ciclos_f2_certificado" if completas
                          else "vulnerable_ciclos_f2_continuo"),
        "rc": 0 if completas else 2,
        "verificado": True,
    }


def v28_verificar_tutte_ciclos_f2_r1cs(entradas, fallos):
    etiqueta = "tutte_ciclos_f2_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_ciclos_f2_blindado_bn254" if blindada
                           else "tutte_ciclos_f2_subrestringido_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != len(V28_NOMBRES_CICLOS):
            fallos.append("%s: el modulo no tiene 11 cables" % sub)
            continue
        if binario["n_constraints"] != (14 if blindada else 11):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": nombre_cable}
                            for i, nombre_cable
                            in enumerate(V28_NOMBRES_CICLOS)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canalizadas = [v19_normalizar_restriccion(r, p)
                       for r in binario["restricciones"]]
        if canalizadas != v28_restricciones_ciclos_f2(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        esperado_testigo = (
            v28_testigo_ciclos(V28_CICLOS_CANONICO) if blindada
            else v28_testigo_ciclos(V28_CICLOS_FORJADO))
        if testigo != esperado_testigo:
            fallos.append("%s: el testigo canonico no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v28_auditar_ciclos_f2_esperado(
            binario, simbolos, wtns, blindada)
        if resultado != esperado:
            for clave in sorted(set(esperado) | set(resultado)):
                if resultado.get(clave) != esperado.get(clave):
                    fallos.append("%s: %s no recomputa" % (sub, clave))
            continue
        if resultado.get("n_wires") != 11:
            fallos.append("%s: el circuito no tiene 11 cables" % sub)
        if resultado.get("booleanas_completas") != blindada:
            fallos.append("%s: las booleanas no coinciden con el "
                          "blindaje" % sub)
        if resultado.get("grados_libertad_locales") != (
                resultado.get("n_wires") - 1
                - resultado.get("rango_jacobiano_fp")):
            fallos.append("%s: los grados de libertad no cuadran" % sub)
        if blindada:
            if resultado.get("n_constraints") != 14:
                fallos.append("%s: faltan restricciones" % sub)
            if resultado.get("n_modelos") != 8:
                fallos.append("%s: no admite 8 modelos" % sub)
            if resultado.get("n_modelos_binarios") != 8:
                fallos.append("%s: no hay 8 modelos binarios" % sub)
            if resultado.get("n_modelos_esperados") != 8:
                fallos.append("%s: el numero esperado no es 8" % sub)
            if resultado.get("rango_jacobiano_fp") != 10:
                fallos.append("%s: el rango no es 10" % sub)
            if resultado.get("grados_libertad_locales") != 0:
                fallos.append("%s: el modelo blindado no es rigido" % sub)
            if resultado.get("certificado_ciclos_f2") is not True:
                fallos.append("%s: falta el certificado" % sub)
            if resultado.get("continuo") is not False:
                fallos.append("%s: el modelo blindado es continuo" % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo blindado admite forja" % sub)
            if resultado.get("clasificacion") != "ciclos_f2_certificado":
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC blindado no es 0" % sub)
        else:
            if resultado.get("n_constraints") != 11:
                fallos.append("%s: sobran restricciones" % sub)
            if resultado.get("rango_jacobiano_fp") != 9:
                fallos.append("%s: el rango no es 9" % sub)
            if resultado.get("grados_libertad_locales") != 1:
                fallos.append("%s: el grado de libertad no es 1" % sub)
            if resultado.get("certificado_ciclos_f2") is not False:
                fallos.append("%s: el modelo continuo se certifica" % sub)
            if resultado.get("continuo") is not True:
                fallos.append("%s: el modelo no se marca continuo" % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: falta el testigo continuo" % sub)
            if resultado.get("booleanos") is not False:
                fallos.append("%s: el testigo es binario" % sub)
            if resultado.get("z_no_binarios") != ["z5"]:
                fallos.append("%s: el no binario no es z5" % sub)
            if resultado.get("clasificacion") != (
                    "vulnerable_ciclos_f2_continuo"):
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC continuo no es 2" % sub)
    if nombres_vistos != {"tutte_ciclos_f2_blindado_bn254",
                          "tutte_ciclos_f2_subrestringido_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


# ---------------------------------------------------------------------------
# v29: H_ZK_65 (biciclos sobre F2 e identidad de Rosenstiehl--Read) y
# H_ZK_66 (espacio biciclico de K4 en R1CS binario), con H_ZK_67
# (redundancia de restricciones publicada en el kit).
# ---------------------------------------------------------------------------

V29_GRAFOS_BICICLOS = V28_GRAFOS_CICLOS
V29_BICICLOS_CANONICOS = {
    "K4": {"dim_biciclos": 2, "tutte_menos1": 4},
    "C3": {"dim_biciclos": 0, "tutte_menos1": -1},
    "C4": {"dim_biciclos": 1, "tutte_menos1": -2},
    "K13": {"dim_biciclos": 0, "tutte_menos1": -1},
    "W": {"dim_biciclos": 1, "tutte_menos1": 2},
    "Pata": {"dim_biciclos": 0, "tutte_menos1": -1},
}
V29_NOMBRES_BICICLOS = (
    ["one"]
    + ["z%d" % indice for indice in range(6)]
    + ["c%d" % vertice for vertice in range(4)]
    + ["q%d" % compuerta for compuerta in range(3)]
)
V29_ARISTAS_BICICLOS = list(V28_ARISTAS_CICLOS)
V29_NODOS_BICICLOS = 4
V29_CORTES_ESTELARES = ((0, 1, 2), (0, 3, 4))
V29_TRIANGULO_BICICLOS = (0, 1, 3)
V29_BOOLEANAS_OMITIDAS = ("q2",)
V29_CICLOS_MASCARAS = (0, 11, 21, 38, 56, 30, 45, 51)
V29_BICICLOS_MASCARAS = (0, 30, 45, 51)
V29_BICICLOS_CANONICO = (1, 1, 0, 0, 1, 1)
V29_BICICLOS_FORJADO = (1, 1, 0, 1, 0, 0)
V29_MODELOS_BLINDADO = 4


def v29_evaluar_menos1(nodos, aristas):
    polinomio = v20_tutte(nodos, aristas)
    total = 0
    for (i, j), coeficiente in polinomio.items():
        total += coeficiente * ((-1) ** (i + j))
    return total


def v29_informe_biciclos(nombre):
    nodos, aristas_brutas, _ = V20_GRAFOS[nombre]
    aristas = [tuple(arista) for arista in aristas_brutas]
    columnas = len(aristas)
    componentes = v20_componentes(nodos, aristas)
    incidencia = []
    for vertice in range(nodos):
        fila = []
        for u, v in aristas:
            incidencias = ((1 if u == vertice else 0)
                           + (1 if v == vertice else 0))
            fila.append(incidencias % 2)
        incidencia.append(fila)
    rango = v28_rango_f2(incidencia, columnas)
    dim_cortes = rango
    dim_ciclos = columnas - rango
    todos = [v28_vector_f2(mascara, columnas)
             for mascara in range(1 << columnas)]
    ciclos = [vector for vector in todos
              if v28_en_kernel_f2(incidencia, vector)]
    cortes = [vector for vector in todos
              if v28_en_fila_f2(incidencia, vector)]
    conjunto_ciclos = set(tuple(vector) for vector in ciclos)
    conjunto_cortes = set(tuple(vector) for vector in cortes)
    biciclos = [vector for vector in todos
                if tuple(vector) in conjunto_ciclos
                and tuple(vector) in conjunto_cortes]
    ortogonal = True
    for corte in cortes:
        for ciclo in ciclos:
            if sum(a * b for a, b in zip(corte, ciclo)) % 2:
                ortogonal = False
                break
        if not ortogonal:
            break
    complemento = [
        vector for vector in todos
        if all(sum(a * b for a, b in zip(vector, corte)) % 2 == 0
               for corte in cortes)]
    igualdad = (set(tuple(vector) for vector in complemento)
                == conjunto_ciclos)
    dim_biciclos = v28_rango_f2([list(vector) for vector in biciclos],
                                columnas)
    laplaciana = []
    for i in range(nodos):
        fila = []
        for j in range(nodos):
            fila.append(sum(incidencia[i][k] * incidencia[j][k]
                            for k in range(columnas)) % 2)
        laplaciana.append(fila)
    rango_laplaciana = v28_rango_f2(laplaciana, nodos)
    dim_kernel = nodos - rango_laplaciana
    tutte_menos1 = v29_evaluar_menos1(nodos, aristas)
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
        "base_cortes": v28_base_f2(cortes, columnas),
        "base_ciclos": v28_base_f2(ciclos, columnas),
        "ortogonal": ortogonal,
        "igualdad_ortogonal": igualdad,
        "cardinalidad_complemento_ortogonal": len(complemento),
        "dim_biciclos": dim_biciclos,
        "cardinalidad_biciclos": len(biciclos),
        "base_biciclos": v28_base_f2(biciclos, columnas),
        "aristas_potencia_dos": 1 << columnas,
        "tutte_menos1": tutte_menos1,
        "signo_aristas": signo_aristas,
        "identidad_rosenstiehl_read": identidad,
        "laplaciana_f2": laplaciana,
        "rango_laplaciana_f2": rango_laplaciana,
        "dim_kernel_bbt": dim_kernel,
        "c_mas_b": componentes + dim_biciclos,
        "identidad_laplaciana": dim_kernel == (
            componentes + dim_biciclos),
    }


def v29_teoria_biciclos():
    return {
        "metodo": "tutte_biciclos_f2",
        "campo": "F2",
        "grafos": {nombre: v29_informe_biciclos(nombre)
                   for nombre in V29_GRAFOS_BICICLOS},
        "verificado": True,
    }


def v29_verificar_tutte_biciclos_f2(bloque, fallos):
    etiqueta = "tutte_biciclos_f2"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v29_teoria_biciclos()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    grafos = bloque["grafos"]
    if set(grafos) != set(V29_GRAFOS_BICICLOS):
        fallos.append("%s: faltan o sobran grafos" % etiqueta)
        return
    for nombre in V29_GRAFOS_BICICLOS:
        informe = grafos[nombre]
        canonico = V29_BICICLOS_CANONICOS[nombre]
        sub = "%s/%s" % (etiqueta, nombre)
        if informe["dim_biciclos"] != canonico["dim_biciclos"]:
            fallos.append("%s: dimension biciclica" % sub)
        if informe["tutte_menos1"] != canonico["tutte_menos1"]:
            fallos.append("%s: T_G(-1,-1) no es canonica" % sub)
        if not informe["ortogonal"]:
            fallos.append("%s: cortes y ciclos no son ortogonales" % sub)
        if not informe["igualdad_ortogonal"]:
            fallos.append("%s: C(G) no es exactamente Z(G)^perp" % sub)
        if (informe["dim_cortes"] + informe["dim_ciclos"]
                != len(informe["aristas"])):
            fallos.append("%s: las dimensiones no suman |E|" % sub)
        if (informe["cardinalidad_biciclos"]
                != 1 << informe["dim_biciclos"]):
            fallos.append("%s: cardinalidad biciclica" % sub)
        if (informe["cardinalidad_ciclos"]
                != informe["cardinalidad_complemento_ortogonal"]):
            fallos.append("%s: C(G) y Z(G)^perp no coinciden" % sub)
        if not informe["identidad_rosenstiehl_read"]:
            fallos.append("%s: identidad de Rosenstiehl--Read" % sub)
        if not informe["identidad_laplaciana"]:
            fallos.append("%s: dim ker(BB^T) != c+b" % sub)
        if (informe["dim_kernel_bbt"]
                + informe["rango_laplaciana_f2"] != informe["nodos"]):
            fallos.append("%s: rango de la laplaciana" % sub)
        if len(informe["base_biciclos"]) != informe["dim_biciclos"]:
            fallos.append("%s: base biciclica incorrecta" % sub)
    if grafos["K4"]["cardinalidad_biciclos"] != 4:
        fallos.append("%s: K4 no tiene 4 biciclos" % etiqueta)
    if grafos["C3"]["tutte_menos1"] != -1:
        fallos.append("%s: T_C3(-1,-1) no vale -1" % etiqueta)
    if grafos["C4"]["tutte_menos1"] != -2:
        fallos.append("%s: T_C4(-1,-1) no vale -2" % etiqueta)
    if grafos["W"]["tutte_menos1"] != 2:
        fallos.append("%s: T_W(-1,-1) no vale 2" % etiqueta)
    if grafos["Pata"]["tutte_menos1"] != -1:
        fallos.append("%s: T_Pata(-1,-1) no vale -1" % etiqueta)
    for nombre in ("C3", "K13", "Pata"):
        if grafos[nombre]["dim_biciclos"] != 0:
            fallos.append("%s/%s: no deberia tener biciclos"
                          % (etiqueta, nombre))
    for nombre in ("K4", "C4", "W"):
        if grafos[nombre]["dim_biciclos"] == 0:
            fallos.append("%s/%s: deberia tener un biciclo"
                          % (etiqueta, nombre))


def v29_cable_biciclos(nombre):
    return V29_NOMBRES_BICICLOS.index(nombre)


def v29_booleana_biciclos(nombre):
    cable = v29_cable_biciclos(nombre)
    return {
        "A": [[cable, 1]],
        "B": [[cable, 1], [v29_cable_biciclos("one"), -1]],
        "C": [],
    }


def v29_terminos_paridad_biciclos():
    filas = []
    for vertice in range(V29_NODOS_BICICLOS):
        fila = []
        for origen, destino, indice in V29_ARISTAS_BICICLOS:
            if vertice in (origen, destino):
                fila.append((v29_cable_biciclos("z%d" % indice), 1))
        fila.append((v29_cable_biciclos("c%d" % vertice), -2))
        filas.append(fila)
    return filas


def v29_terminos_compuerta_biciclos(corte, compuerta):
    return ([(v29_cable_biciclos("z%d" % indice), 1)
             for indice in corte]
            + [(v29_cable_biciclos("q%d" % compuerta), -2)])


def v29_restricciones_biciclos_f2(p, blindada):
    n_wires = len(V29_NOMBRES_BICICLOS)
    restricciones = []
    for nombre in V29_NOMBRES_BICICLOS[1:]:
        if not blindada and nombre in V29_BOOLEANAS_OMITIDAS:
            continue
        restricciones.append(v29_booleana_biciclos(nombre))
    for fila in v29_terminos_paridad_biciclos():
        restricciones.append(v22_restriccion_lineal(fila, n_wires, p))
    for compuerta, corte in enumerate(V29_CORTES_ESTELARES):
        restricciones.append(v22_restriccion_lineal(
            v29_terminos_compuerta_biciclos(corte, compuerta),
            n_wires, p))
    if blindada:
        restricciones.append(v22_restriccion_lineal(
            v29_terminos_compuerta_biciclos(V29_TRIANGULO_BICICLOS, 2),
            n_wires, p))
    return [v19_normalizar_restriccion(r, p) for r in restricciones]


def v29_acarreos_biciclos(indicadores):
    acarreos = []
    for vertice in range(V29_NODOS_BICICLOS):
        total = sum(
            indicadores[indice]
            for origen, destino, indice in V29_ARISTAS_BICICLOS
            if vertice in (origen, destino))
        if total % 2:
            return None
        acarreo = total // 2
        if acarreo not in (0, 1):
            return None
        acarreos.append(acarreo)
    return acarreos


def v29_cargas_biciclos(indicadores, con_compuerta_t1=True):
    cargas = []
    for corte in V29_CORTES_ESTELARES:
        total = sum(indicadores[indice] for indice in corte)
        if total % 2:
            return None
        carga = total // 2
        if carga not in (0, 1):
            return None
        cargas.append(carga)
    if con_compuerta_t1:
        total = sum(indicadores[indice]
                    for indice in V29_TRIANGULO_BICICLOS)
        if total % 2:
            return None
        carga = total // 2
        if carga not in (0, 1):
            return None
        cargas.append(carga)
    else:
        cargas.append(0)
    return cargas


def v29_testigo_biciclos(indicadores, con_compuerta_t1=True):
    acarreos = v29_acarreos_biciclos(indicadores)
    if acarreos is None:
        return None
    cargas = v29_cargas_biciclos(indicadores, con_compuerta_t1)
    if cargas is None:
        return None
    return [1] + list(indicadores) + list(acarreos) + list(cargas)


def v29_residuos_biciclos(cables, testigo, p):
    indicadores = [testigo[cables["z%d" % indice]] % p
                   for indice in range(len(V29_ARISTAS_BICICLOS))]
    acarreos = [testigo[cables["c%d" % vertice]] % p
                for vertice in range(V29_NODOS_BICICLOS)]
    cargas = [testigo[cables["q%d" % compuerta]] % p
              for compuerta in range(3)]
    booleanos = all(valor in (0, 1)
                    for valor in indicadores + acarreos + cargas)
    paridad = []
    for vertice in range(V29_NODOS_BICICLOS):
        total = sum(
            indicadores[indice]
            for origen, destino, indice in V29_ARISTAS_BICICLOS
            if vertice in (origen, destino))
        paridad.append({
            "vertice": vertice,
            "total": total,
            "par": total % 2,
            "acarreo": acarreos[vertice],
            "valido": (total - 2 * acarreos[vertice]) % p == 0,
            "par_entera": total % 2 == 0,
        })
    compuertas = []
    cortes = list(V29_CORTES_ESTELARES) + [V29_TRIANGULO_BICICLOS]
    for compuerta, corte in enumerate(cortes):
        total = sum(indicadores[indice] for indice in corte)
        compuertas.append({
            "compuerta": compuerta,
            "corte": list(corte),
            "total": total,
            "par": total % 2,
            "q": cargas[compuerta],
            "valido": (total - 2 * cargas[compuerta]) % p == 0,
            "par_entera": total % 2 == 0,
        })
    mascara = sum(int(valor) << indice
                  for indice, valor in enumerate(indicadores))
    en_biciclos = mascara in V29_BICICLOS_MASCARAS
    return {
        "z": indicadores,
        "c": acarreos,
        "q": cargas,
        "mascara": mascara,
        "booleanos": booleanos,
        "paridad": paridad,
        "compuertas": compuertas,
        "paridad_valida": all(entrada["valido"] for entrada in paridad),
        "compuertas_validas": all(entrada["valido"]
                                  for entrada in compuertas),
        "en_kernel_f2": all(entrada["par_entera"]
                            for entrada in paridad),
        "en_biciclos": en_biciclos,
        "z_no_binarios": ["z%d" % indice
                          for indice, valor in enumerate(indicadores)
                          if valor not in (0, 1)],
    }


def v29_modelos_biciclos(binario, con_compuerta_t1):
    modelos = []
    for indicadores in itertools.product((0, 1),
                                         repeat=len(V29_ARISTAS_BICICLOS)):
        testigo = v29_testigo_biciclos(indicadores, con_compuerta_t1)
        if testigo is None:
            continue
        if v20_satisfaccion(binario, testigo):
            modelos.append({
                "z": list(indicadores),
                "c": testigo[7:11],
                "q": testigo[11:],
                "testigo": testigo,
            })
    return modelos


def v29_auditar_biciclos_f2_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v29_residuos_biciclos(cables, testigo, p)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    booleanas = {}
    for nombre in V29_NOMBRES_BICICLOS[1:]:
        objetivo = v11_restriccion_r1cs(
            v29_booleana_biciclos(nombre), n_wires, p)
        en_generadores = v19_monico(objetivo, p) in monicos
        en_span = v19_en_span(objetivo, generadores, p)
        booleanas[nombre] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellada": bool(en_generadores or en_span),
        }
    completas = all(entrada["sellada"] for entrada in booleanas.values())
    objetivo_t1 = v11_restriccion_r1cs(
        v22_restriccion_lineal(
            v29_terminos_compuerta_biciclos(V29_TRIANGULO_BICICLOS, 2),
            n_wires, p),
        n_wires, p)
    compuerta_t1 = bool(
        v19_monico(objetivo_t1, p) in monicos
        or v19_en_span(objetivo_t1, generadores, p))
    certificado = bool(
        completas
        and compuerta_t1
        and residuos["booleanos"]
        and residuos["paridad_valida"]
        and residuos["compuertas_validas"]
        and residuos["en_kernel_f2"]
        and residuos["en_biciclos"])
    modelos = v29_modelos_biciclos(binario, compuerta_t1)
    if certificado and len(modelos) != V29_MODELOS_BLINDADO:
        certificado = False
    esperados = V29_MODELOS_BLINDADO if compuerta_t1 else None
    exactos = (len(modelos) == V29_MODELOS_BLINDADO
               if compuerta_t1 else None)
    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if not certificado:
        testigo_forjado = (
            [1] + list(V29_BICICLOS_FORJADO)
            + list(v29_acarreos_biciclos(V29_BICICLOS_FORJADO))
            + [1, 1, 2])
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        if forjado_satisface:
            wtns_forjado = v27_serializar_wtns(
                p, binario["field_size"], testigo_forjado)
            wtns_forjado_hex = wtns_forjado.hex()
            wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
            reparseado = rb_parsear_wtns(wtns_forjado)
            forjado_reparsea = reparseado["witness"] == testigo_forjado
            residuos_forjado = v29_residuos_biciclos(
                cables, testigo_forjado, p)
    perfil = v27_perfil_jacobiano(binario, testigo)
    return {
        "metodo": "auditoria_tutte_biciclos_f2_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V29_NOMBRES_BICICLOS),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in V29_ARISTAS_BICICLOS],
        "nodos": V29_NODOS_BICICLOS,
        "witness_original": testigo,
        "z_originales": residuos["z"],
        "c_originales": residuos["c"],
        "q_originales": residuos["q"],
        "mascara_biciclo": residuos["mascara"],
        "booleanos": residuos["booleanos"],
        "paridad": residuos["paridad"],
        "paridad_valida": residuos["paridad_valida"],
        "compuertas": residuos["compuertas"],
        "compuertas_validas": residuos["compuertas_validas"],
        "compuerta_t1": compuerta_t1,
        "en_kernel_f2": residuos["en_kernel_f2"],
        "en_biciclos": residuos["en_biciclos"],
        "z_no_binarios": residuos["z_no_binarios"],
        "booleanas": booleanas,
        "booleanas_completas": completas,
        "certificado_biciclos_f2": certificado,
        "modelos": modelos,
        "n_modelos": len(modelos) if certificado else None,
        "n_modelos_binarios": len(modelos),
        "n_modelos_esperados": esperados,
        "modelos_exactos": exactos,
        "continuo": not certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "z": residuos_forjado["z"],
            "c": residuos_forjado["c"],
            "q": residuos_forjado["q"],
            "mascara": residuos_forjado["mascara"],
            "booleanos": residuos_forjado["booleanos"],
            "paridad_valida": residuos_forjado["paridad_valida"],
            "compuertas_validas": residuos_forjado["compuertas_validas"],
            "en_kernel_f2": residuos_forjado["en_kernel_f2"],
            "en_biciclos": residuos_forjado["en_biciclos"],
            "z_no_binarios": residuos_forjado["z_no_binarios"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not certificado and forjado_satisface),
        "rango_jacobiano_fp": perfil["rango_jacobiano_fp"],
        "grados_libertad_locales": perfil["grados_libertad_locales"],
        "clasificacion": ("biciclos_f2_certificado" if certificado
                          else "vulnerable_biciclos_f2_continuo"),
        "rc": 0 if certificado else 2,
        "verificado": True,
    }


def v29_verificar_tutte_biciclos_f2_r1cs(entradas, fallos):
    etiqueta = "tutte_biciclos_f2_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_biciclos_f2_blindado_bn254" if blindada
                           else "tutte_biciclos_f2_subrestringido_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != len(V29_NOMBRES_BICICLOS):
            fallos.append("%s: el modulo no tiene 14 cables" % sub)
            continue
        if binario["n_constraints"] != (20 if blindada else 18):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": nombre_cable}
                            for i, nombre_cable
                            in enumerate(V29_NOMBRES_BICICLOS)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canonicalizadas = [v19_normalizar_restriccion(r, p)
                           for r in binario["restricciones"]]
        if canonicalizadas != v29_restricciones_biciclos_f2(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        esperado_testigo = (
            v29_testigo_biciclos(V29_BICICLOS_CANONICO) if blindada
            else ([1] + list(V29_BICICLOS_FORJADO)
                  + list(v29_acarreos_biciclos(V29_BICICLOS_FORJADO))
                  + [1, 1, 2]))
        if testigo != esperado_testigo:
            fallos.append("%s: el testigo canonico no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v29_auditar_biciclos_f2_esperado(
            binario, simbolos, wtns, blindada)
        if resultado != esperado:
            for clave in sorted(set(esperado) | set(resultado)):
                if resultado.get(clave) != esperado.get(clave):
                    fallos.append("%s: %s no recomputa" % (sub, clave))
            continue
        if resultado.get("n_wires") != 14:
            fallos.append("%s: el circuito no tiene 14 cables" % sub)
        if resultado.get("grados_libertad_locales") != (
                resultado.get("n_wires") - 1
                - resultado.get("rango_jacobiano_fp")):
            fallos.append("%s: los grados de libertad no cuadran" % sub)
        if resultado.get("redundancia_restricciones") is not None:
            if resultado.get("redundancia_restricciones") != (
                    resultado.get("n_constraints")
                    - resultado.get("rango_jacobiano_fp")):
                fallos.append("%s: la redundancia no cuadra" % sub)
        if blindada:
            if resultado.get("n_constraints") != 20:
                fallos.append("%s: faltan restricciones" % sub)
            if resultado.get("n_modelos") != 4:
                fallos.append("%s: no admite 4 modelos" % sub)
            if resultado.get("n_modelos_binarios") != 4:
                fallos.append("%s: no hay 4 modelos binarios" % sub)
            if resultado.get("n_modelos_esperados") != 4:
                fallos.append("%s: el numero esperado no es 4" % sub)
            if resultado.get("rango_jacobiano_fp") != 13:
                fallos.append("%s: el rango no es 13" % sub)
            if resultado.get("grados_libertad_locales") != 0:
                fallos.append("%s: el modelo blindado no es rigido" % sub)
            if resultado.get("certificado_biciclos_f2") is not True:
                fallos.append("%s: falta el certificado" % sub)
            if resultado.get("compuerta_t1") is not True:
                fallos.append("%s: falta la compuerta T1" % sub)
            if resultado.get("en_biciclos") is not True:
                fallos.append("%s: el testigo no esta en B(K4)" % sub)
            if resultado.get("continuo") is not False:
                fallos.append("%s: el modelo blindado es continuo" % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo blindado admite forja" % sub)
            if resultado.get("clasificacion") != (
                    "biciclos_f2_certificado"):
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC blindado no es 0" % sub)
        else:
            if resultado.get("n_constraints") != 18:
                fallos.append("%s: sobran restricciones" % sub)
            if resultado.get("rango_jacobiano_fp") != 12:
                fallos.append("%s: el rango no es 12" % sub)
            if resultado.get("grados_libertad_locales") != 1:
                fallos.append("%s: el grado de libertad no es 1" % sub)
            if resultado.get("certificado_biciclos_f2") is not False:
                fallos.append("%s: el modelo continuo se certifica" % sub)
            if resultado.get("compuerta_t1") is not False:
                fallos.append("%s: el modelo continuo conserva T1" % sub)
            if resultado.get("continuo") is not True:
                fallos.append("%s: el modelo no se marca continuo" % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: falta el testigo continuo" % sub)
            if resultado.get("booleanos") is not False:
                fallos.append("%s: el testigo es binario" % sub)
            if resultado.get("en_biciclos") is not False:
                fallos.append("%s: el testigo forjado es un biciclo" % sub)
            if resultado.get("clasificacion") != (
                    "vulnerable_biciclos_f2_continuo"):
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC continuo no es 2" % sub)
    if nombres_vistos != {"tutte_biciclos_f2_blindado_bn254",
                          "tutte_biciclos_f2_subrestringido_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


# ---------------------------------------------------------------------------
# v210: H_ZK_68 (orientaciones aciclicas, totalmente ciclicas y dualidad de
# Stanley) y H_ZK_69 (orientaciones aciclicas de K4 en R1CS binario), con
# H_ZK_70 (familia de falla ``omision_aciclicidad_dirigida`` y kit de 16
# fixtures).
# ---------------------------------------------------------------------------

V210_GRAFOS_ORIENTACIONES = V28_GRAFOS_CICLOS
V210_ORIENTACIONES_CANONICAS = {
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
V210_NOMBRES_ACICLICO = (
    ["one"] + ["d%d" % indice for indice in range(6)]
)
V210_ARISTAS_ACICLICO = (
    (0, 1, 0),
    (0, 2, 1),
    (0, 3, 2),
    (1, 2, 3),
    (1, 3, 4),
    (2, 3, 5),
)
V210_NODOS_ACICLICO = 4
V210_COMPUERTAS_ACICLICAS = (
    (1, -1, 0, 1, 0, 0),
    (1, 0, -1, 0, 1, 0),
    (0, 1, -1, 0, 0, 1),
    (0, 0, 0, 1, -1, 1),
)
V210_TRIANGULOS_ACICLICOS = ((0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5))
V210_MODELOS_BLINDADO = 24
V210_MODELOS_SUBRESTRINGIDO = 28
V210_ACICLICO_CANONICO = (1, 1, 1, 1, 1, 1)
V210_ACICLICO_FORJADO = (1, 1, 1, 1, 0, 1)


def v210_informe_orientaciones(nombre):
    nodos, aristas_brutas, _ = V20_GRAFOS[nombre]
    aristas = [tuple(arista) for arista in aristas_brutas]
    componentes = v20_componentes(nodos, aristas)
    polinomio = v20_tutte(nodos, aristas)
    aciclicas_polinomio = int(v20_evaluar(polinomio, 2, 0))
    totalmente_polinomio = int(v20_evaluar(polinomio, 0, 2))
    aciclicas = v20_contar_orientaciones_aciclicas(nodos, aristas)
    totalmente = v20_contar_totalmente_ciclicas(nodos, aristas)
    totales = 1 << len(aristas)
    cromatico = v21_cromatico(nodos, aristas)
    cromatico_menos1 = sum(
        coeficiente * ((-1) ** exponente)
        for exponente, coeficiente in cromatico.items())
    signo_vertices = -1 if nodos % 2 else 1
    identidad_estanley = (
        aciclicas_polinomio == signo_vertices * cromatico_menos1)
    dual_nodos, dual_aristas, dual_origen = v27_dual_flujo(nombre)
    dual_aristas = [tuple(arista) for arista in dual_aristas]
    dual_polinomio = v20_tutte(dual_nodos, dual_aristas)
    dual_aciclicas_polinomio = int(v20_evaluar(dual_polinomio, 2, 0))
    dual_totalmente_polinomio = int(v20_evaluar(dual_polinomio, 0, 2))
    dual_aciclicas = v20_contar_orientaciones_aciclicas(
        dual_nodos, dual_aristas)
    dual_totalmente = v20_contar_totalmente_ciclicas(
        dual_nodos, dual_aristas)
    reciprocidad_1 = (aciclicas_polinomio == dual_totalmente_polinomio)
    reciprocidad_2 = (totalmente_polinomio == dual_aciclicas_polinomio)
    reciprocidad_enumerada_1 = (aciclicas == dual_totalmente)
    reciprocidad_enumerada_2 = (totalmente == dual_aciclicas)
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
        "dual_orientaciones_totales": 1 << len(dual_aristas),
        "dual_aciclicas_polinomio": dual_aciclicas_polinomio,
        "dual_aciclicas_enumeradas": dual_aciclicas,
        "dual_totalmente_ciclicas_polinomio": dual_totalmente_polinomio,
        "dual_totalmente_ciclicas_enumeradas": dual_totalmente,
        "reciprocidad_planar": bool(reciprocidad_1 and reciprocidad_2),
        "reciprocidad_enumerada": bool(
            reciprocidad_enumerada_1 and reciprocidad_enumerada_2),
    }


def v210_teoria_orientaciones():
    return {
        "metodo": "tutte_orientaciones_aciclicas",
        "campo": "int",
        "grafos": {nombre: v210_informe_orientaciones(nombre)
                   for nombre in V210_GRAFOS_ORIENTACIONES},
        "verificado": True,
    }


def v210_verificar_tutte_orientaciones_aciclicas(bloque, fallos):
    etiqueta = "tutte_orientaciones_aciclicas"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v210_teoria_orientaciones()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    grafos = bloque["grafos"]
    if set(grafos) != set(V210_GRAFOS_ORIENTACIONES):
        fallos.append("%s: faltan o sobran grafos" % etiqueta)
        return
    for nombre in V210_GRAFOS_ORIENTACIONES:
        informe = grafos[nombre]
        canonico = V210_ORIENTACIONES_CANONICAS[nombre]
        sub = "%s/%s" % (etiqueta, nombre)
        if informe["aciclicas_polinomio"] != canonico["aciclicas"]:
            fallos.append("%s: orientaciones aciclicas no canonicas" % sub)
        if (informe["totalmente_ciclicas_polinomio"]
                != canonico["totalmente_ciclicas"]):
            fallos.append(
                "%s: orientaciones totalmente ciclicas no canonicas" % sub)
        if (informe["dual_aciclicas_polinomio"]
                != canonico["dual_aciclicas"]):
            fallos.append("%s: aciclicas del dual no canonicas" % sub)
        if (informe["dual_totalmente_ciclicas_polinomio"]
                != canonico["dual_totalmente_ciclicas"]):
            fallos.append(
                "%s: totalmente ciclicas del dual no canonicas" % sub)
        if not informe["identidad_aciclicas"]:
            fallos.append("%s: T(2,0) no coincide con la enumeracion" % sub)
        if not informe["identidad_totalmente_ciclicas"]:
            fallos.append("%s: T(0,2) no coincide con la enumeracion" % sub)
        if not informe["identidad_estanley"]:
            fallos.append("%s: identidad de Stanley" % sub)
        if not informe["reciprocidad_planar"]:
            fallos.append("%s: reciprocidad planar" % sub)
        if not informe["reciprocidad_enumerada"]:
            fallos.append("%s: reciprocidad enumerada" % sub)
        if informe["orientaciones_totales"] != 1 << len(informe["aristas"]):
            fallos.append("%s: el espacio de orientaciones no es 2^|E|" % sub)
        if (informe["dual_orientaciones_totales"]
                != 1 << len(informe["dual_aristas"])):
            fallos.append("%s: el dual no cubre 2^|E*|" % sub)
    if grafos["K4"]["aciclicas_polinomio"] != 24:
        fallos.append("%s: K4 no tiene 24 aciclicas" % etiqueta)
    if grafos["K4"]["totalmente_ciclicas_polinomio"] != 24:
        fallos.append("%s: K4 no tiene 24 totalmente ciclicas" % etiqueta)
    if grafos["C3"]["aciclicas_polinomio"] != 6:
        fallos.append("%s: C3 no tiene 6 aciclicas" % etiqueta)
    if grafos["C3"]["totalmente_ciclicas_polinomio"] != 2:
        fallos.append("%s: C3 no tiene 2 totalmente ciclicas" % etiqueta)
    if grafos["C4"]["aciclicas_polinomio"] != 14:
        fallos.append("%s: C4 no tiene 14 aciclicas" % etiqueta)
    if grafos["K13"]["aciclicas_polinomio"] != 8:
        fallos.append("%s: K13 no tiene 8 aciclicas" % etiqueta)
    if grafos["K13"]["totalmente_ciclicas_polinomio"] != 0:
        fallos.append("%s: K13 no deberia tener totalmente ciclicas"
                      % etiqueta)
    if grafos["W"]["aciclicas_polinomio"] != 18:
        fallos.append("%s: W no tiene 18 aciclicas" % etiqueta)
    if grafos["W"]["totalmente_ciclicas_polinomio"] != 6:
        fallos.append("%s: W no tiene 6 totalmente ciclicas" % etiqueta)
    if grafos["Pata"]["aciclicas_polinomio"] != 72:
        fallos.append("%s: Pata no tiene 72 aciclicas" % etiqueta)
    if grafos["Pata"]["totalmente_ciclicas_polinomio"] != 0:
        fallos.append("%s: Pata no deberia tener totalmente ciclicas"
                      % etiqueta)


def v210_cable_aciclico(nombre):
    return V210_NOMBRES_ACICLICO.index(nombre)


def v210_terminos_compuerta_aciclico(coeficientes):
    return [(v210_cable_aciclico("d%d" % indice), coeficiente)
            for indice, coeficiente in enumerate(coeficientes)
            if coeficiente]


def v210_cuadratica_aciclico(terminos):
    return {
        "A": list(terminos),
        "B": list(terminos) + [(v210_cable_aciclico("one"), -1)],
        "C": [],
    }


def v210_booleana_aciclico(nombre):
    return v210_cuadratica_aciclico([(v210_cable_aciclico(nombre), 1)])


def v210_restricciones_aciclico(p, blindada):
    restricciones = [v210_booleana_aciclico("d%d" % indice)
                     for indice in range(6)]
    for compuerta, coeficientes in enumerate(V210_COMPUERTAS_ACICLICAS):
        if not blindada and compuerta == 3:
            continue
        restricciones.append(v210_cuadratica_aciclico(
            v210_terminos_compuerta_aciclico(coeficientes)))
    return [v19_normalizar_restriccion(restriccion, p)
            for restriccion in restricciones]


def v210_valores_compuertas_aciclico(indicadores):
    return [sum(coeficiente * valor
                for coeficiente, valor in zip(coeficientes, indicadores))
            for coeficientes in V210_COMPUERTAS_ACICLICAS]


def v210_orientacion_aciclica(indicadores):
    adyacencia = [[] for _ in range(V210_NODOS_ACICLICO)]
    for indice, (origen, destino, _) in enumerate(V210_ARISTAS_ACICLICO):
        if indicadores[indice]:
            adyacencia[origen].append(destino)
        else:
            adyacencia[destino].append(origen)
    color = [0] * V210_NODOS_ACICLICO

    def visita(vertice):
        color[vertice] = 1
        for siguiente in adyacencia[vertice]:
            if color[siguiente] == 1:
                return True
            if color[siguiente] == 0 and visita(siguiente):
                return True
        color[vertice] = 2
        return False

    for vertice in range(V210_NODOS_ACICLICO):
        if color[vertice] == 0 and visita(vertice):
            return False
    return True


def v210_orientacion_dirigida(indicadores):
    return [[origen, destino, indice, 1 if indicadores[indice] else 0]
            for origen, destino, indice in V210_ARISTAS_ACICLICO]


def v210_residuos_aciclico(cables, testigo, p):
    indicadores = [testigo[cables["d%d" % indice]] % p
                   for indice in range(6)]
    valores = v210_valores_compuertas_aciclico(indicadores)
    booleanos = all(valor in (0, 1) for valor in indicadores + valores)
    compuertas = []
    for compuerta, coeficientes in enumerate(V210_COMPUERTAS_ACICLICAS):
        valor = valores[compuerta]
        compuertas.append({
            "compuerta": compuerta,
            "triangulo": list(V210_TRIANGULOS_ACICLICOS[compuerta]),
            "coeficientes": list(coeficientes),
            "u": valor,
            "valido": (valor * (valor - 1)) % p == 0,
            "en_rango": valor in (0, 1),
        })
    return {
        "d": indicadores,
        "u": valores,
        "booleanos": booleanos,
        "compuertas": compuertas,
        "compuertas_validas": all(entrada["valido"]
                                  for entrada in compuertas),
        "aciclico": v210_orientacion_aciclica(indicadores),
        "orientacion": v210_orientacion_dirigida(indicadores),
        "d_no_binarios": ["d%d" % indice
                          for indice, valor in enumerate(indicadores)
                          if valor not in (0, 1)],
    }


def v210_modelos_aciclico(binario):
    modelos = []
    for indicadores in itertools.product((0, 1), repeat=6):
        testigo = [1] + list(indicadores)
        if v20_satisfaccion(binario, testigo):
            modelos.append({
                "d": list(indicadores),
                "u": v210_valores_compuertas_aciclico(indicadores),
                "testigo": testigo,
                "aciclico": v210_orientacion_aciclica(indicadores),
            })
    return modelos


def v210_auditar_aciclico_esperado(binario, simbolos, wtns, blindada):
    p = binario["p"]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    n_wires = binario["n_wires"]
    testigo = list(wtns["witness"])
    residuos = v210_residuos_aciclico(cables, testigo, p)
    generadores = [v11_restriccion_r1cs(r, n_wires, p)
                   for r in binario["restricciones"]]
    monicos = [v19_monico(g, p) for g in generadores if g]
    booleanas = {}
    for nombre in V210_NOMBRES_ACICLICO[1:]:
        cable = cables[nombre]
        objetivo = v11_restriccion_r1cs(
            v210_booleana_aciclico(nombre), n_wires, p)
        en_generadores = v19_monico(objetivo, p) in monicos
        en_span = v19_en_span(objetivo, generadores, p)
        booleanas[nombre] = {
            "en_generadores": en_generadores,
            "en_span": en_span,
            "sellada": bool(en_generadores or en_span),
        }
    completas = all(entrada["sellada"] for entrada in booleanas.values())
    objetivo_t3 = v11_restriccion_r1cs(
        v210_cuadratica_aciclico(v210_terminos_compuerta_aciclico(
            V210_COMPUERTAS_ACICLICAS[3])),
        n_wires, p)
    compuerta_t3 = bool(
        v19_monico(objetivo_t3, p) in monicos
        or v19_en_span(objetivo_t3, generadores, p))
    certificado = bool(
        completas
        and compuerta_t3
        and residuos["booleanos"]
        and residuos["compuertas_validas"]
        and residuos["aciclico"])
    modelos = v210_modelos_aciclico(binario)
    if certificado and len(modelos) != V210_MODELOS_BLINDADO:
        certificado = False
    esperados = V210_MODELOS_BLINDADO if compuerta_t3 else None
    exactos = (len(modelos) == V210_MODELOS_BLINDADO
               if compuerta_t3 else None)
    testigo_forjado = None
    residuos_forjado = None
    wtns_forjado_hex = None
    wtns_forjado_sha256 = None
    forjado_reparsea = False
    forjado_satisface = False
    if not certificado:
        testigo_forjado = [1] + list(V210_ACICLICO_FORJADO)
        forjado_satisface = v20_satisfaccion(binario, testigo_forjado)
        if forjado_satisface:
            wtns_forjado = v27_serializar_wtns(
                p, binario["field_size"], testigo_forjado)
            wtns_forjado_hex = wtns_forjado.hex()
            wtns_forjado_sha256 = hashlib.sha256(wtns_forjado).hexdigest()
            reparseado = rb_parsear_wtns(wtns_forjado)
            forjado_reparsea = reparseado["witness"] == testigo_forjado
            residuos_forjado = v210_residuos_aciclico(
                cables, testigo_forjado, p)
    perfil = v27_perfil_jacobiano(binario, testigo)
    return {
        "metodo": "auditoria_tutte_aciclico_k4_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V210_NOMBRES_ACICLICO),
        "cables": cables,
        "aristas": [[u, v, indice]
                    for u, v, indice in V210_ARISTAS_ACICLICO],
        "nodos": V210_NODOS_ACICLICO,
        "witness_original": testigo,
        "d_originales": residuos["d"],
        "u_originales": residuos["u"],
        "booleanos": residuos["booleanos"],
        "compuertas": residuos["compuertas"],
        "compuertas_validas": residuos["compuertas_validas"],
        "compuerta_t3": compuerta_t3,
        "aciclico": residuos["aciclico"],
        "orientacion": residuos["orientacion"],
        "d_no_binarios": residuos["d_no_binarios"],
        "booleanas": booleanas,
        "booleanas_completas": completas,
        "certificado_aciclico": certificado,
        "modelos": modelos,
        "n_modelos": len(modelos) if certificado else None,
        "n_modelos_binarios": len(modelos),
        "n_modelos_esperados": esperados,
        "modelos_exactos": exactos,
        "continuo": not certificado,
        "testigo_forjado": testigo_forjado,
        "residuos_forjado": (None if residuos_forjado is None else {
            "d": residuos_forjado["d"],
            "u": residuos_forjado["u"],
            "booleanos": residuos_forjado["booleanos"],
            "compuertas_validas": residuos_forjado["compuertas_validas"],
            "aciclico": residuos_forjado["aciclico"],
            "orientacion": residuos_forjado["orientacion"],
            "d_no_binarios": residuos_forjado["d_no_binarios"],
        }),
        "wtns_forjado_hex": wtns_forjado_hex,
        "wtns_forjado_sha256": wtns_forjado_sha256,
        "forjado_reparsea": forjado_reparsea,
        "forjado_satisface_r1cs": forjado_satisface,
        "hay_forja": bool(not certificado and forjado_satisface),
        "rango_jacobiano_fp": perfil["rango_jacobiano_fp"],
        "grados_libertad_locales": perfil["grados_libertad_locales"],
        "clasificacion": ("aciclico_k4_certificado" if certificado
                          else "vulnerable_aciclico_k4_con_ciclo"),
        "rc": 0 if certificado else 2,
        "verificado": True,
    }


def v210_verificar_tutte_aciclico_k4_r1cs(entradas, fallos):
    etiqueta = "tutte_aciclico_k4_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("tutte_aciclico_k4_blindado_bn254" if blindada
                           else "tutte_aciclico_k4_con_ciclo_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != len(V210_NOMBRES_ACICLICO):
            fallos.append("%s: el modulo no tiene 7 cables" % sub)
            continue
        if binario["n_constraints"] != (10 if blindada else 9):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": nombre_cable}
                            for i, nombre_cable
                            in enumerate(V210_NOMBRES_ACICLICO)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canonicalizadas = [v19_normalizar_restriccion(r, p)
                           for r in binario["restricciones"]]
        if canonicalizadas != v210_restricciones_aciclico(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        indicadores = (V210_ACICLICO_CANONICO if blindada
                       else V210_ACICLICO_FORJADO)
        esperado_testigo = [1] + list(indicadores)
        if testigo != esperado_testigo:
            fallos.append("%s: el testigo canonico no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v210_auditar_aciclico_esperado(
            binario, simbolos, wtns, blindada)
        if resultado != esperado:
            for clave in sorted(set(esperado) | set(resultado)):
                if resultado.get(clave) != esperado.get(clave):
                    fallos.append("%s: %s no recomputa" % (sub, clave))
            continue
        if resultado.get("n_wires") != 7:
            fallos.append("%s: el circuito no tiene 7 cables" % sub)
        if resultado.get("rango_jacobiano_fp") != 6:
            fallos.append("%s: el rango no es 6" % sub)
        if resultado.get("grados_libertad_locales") != 0:
            fallos.append("%s: los grados de libertad no son 0" % sub)
        if resultado.get("grados_libertad_locales") != (
                resultado.get("n_wires") - 1
                - resultado.get("rango_jacobiano_fp")):
            fallos.append("%s: los grados de libertad no cuadran" % sub)
        if resultado.get("booleanas_completas") is not True:
            fallos.append("%s: faltan booleanas" % sub)
        if blindada:
            if resultado.get("n_constraints") != 10:
                fallos.append("%s: faltan restricciones" % sub)
            if resultado.get("n_modelos") != 24:
                fallos.append("%s: no admite 24 modelos" % sub)
            if resultado.get("n_modelos_binarios") != 24:
                fallos.append("%s: no hay 24 modelos binarios" % sub)
            if resultado.get("n_modelos_esperados") != 24:
                fallos.append("%s: el numero esperado no es 24" % sub)
            if resultado.get("compuerta_t3") is not True:
                fallos.append("%s: falta la compuerta T3" % sub)
            if resultado.get("certificado_aciclico") is not True:
                fallos.append("%s: falta el certificado" % sub)
            if resultado.get("aciclico") is not True:
                fallos.append("%s: el testigo no es aciclico" % sub)
            if resultado.get("continuo") is not False:
                fallos.append("%s: el modelo blindado es continuo" % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo blindado admite forja" % sub)
            if resultado.get("clasificacion") != "aciclico_k4_certificado":
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC blindado no es 0" % sub)
        else:
            if resultado.get("n_constraints") != 9:
                fallos.append("%s: sobran restricciones" % sub)
            if resultado.get("n_modelos_binarios") != 28:
                fallos.append("%s: no admite 28 modelos" % sub)
            if resultado.get("n_modelos") is not None:
                fallos.append("%s: el modelo con ciclo publica modelos" % sub)
            if resultado.get("compuerta_t3") is not False:
                fallos.append("%s: el modelo con ciclo conserva T3" % sub)
            if resultado.get("certificado_aciclico") is not False:
                fallos.append("%s: el modelo con ciclo se certifica" % sub)
            if resultado.get("aciclico") is not False:
                fallos.append("%s: el testigo deberia tener un ciclo" % sub)
            if resultado.get("continuo") is not True:
                fallos.append("%s: el modelo no se marca continuo" % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: falta el testigo forjado" % sub)
            if resultado.get("clasificacion") != (
                    "vulnerable_aciclico_k4_con_ciclo"):
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC con ciclo no es 2" % sub)
    if nombres_vistos != {"tutte_aciclico_k4_blindado_bn254",
                          "tutte_aciclico_k4_con_ciclo_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


# ---------------------------------------------------------------------------
# v211: H_ZK_71 (jacobiano de la grafica), H_ZK_72 (laplaciano de K4 en R1CS)
# y H_ZK_73 (los cinco solidos platonicos y sus duales).
# ---------------------------------------------------------------------------

V211_GRAFOS_JACOBIANO = ("K4", "C3", "C4", "K13", "W", "Pata")

V211_PRIMOS = (2, 3, 5, 7)

V211_ARISTAS = {
    "K4": [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    "C3": [(0, 1), (0, 2), (1, 2)],
    "C4": [(0, 1), (1, 2), (2, 3), (3, 0)],
    "K13": [(0, 1), (0, 2), (0, 3)],
    "W": [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)],
    "Pata": [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (2, 3)],
}

V211_NODOS = {"K4": 4, "C3": 3, "C4": 4, "K13": 4, "W": 4, "Pata": 6}

V211_JACOBIANO_CANONICO = (
    ("K4", [1, 4, 4], 16, "Z/4 + Z/4"),
    ("C3", [1, 3], 3, "Z/3"),
    ("C4", [1, 1, 4], 4, "Z/4"),
    ("K13", [1, 1, 1], 1, "trivial"),
    ("W", [1, 1, 8], 8, "Z/8"),
    ("Pata", [1, 1, 1, 3, 3], 9, "Z/3 + Z/3"),
)

V211_PLATONICOS = (
    ("Tetraedro", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4),
    ("Cubo", 8, [(0, 1), (1, 2), (2, 3), (3, 0),
                  (4, 5), (5, 6), (6, 7), (7, 4),
                  (0, 4), (1, 5), (2, 6), (3, 7)], 6),
    ("Octaedro", 6, [(0, 2), (0, 3), (0, 4), (0, 5),
                      (1, 2), (1, 3), (1, 4), (1, 5),
                      (2, 4), (4, 3), (3, 5), (5, 2)], 8),
    ("Dodecaedro", 20, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
                        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
                        (5, 10), (5, 14), (6, 10), (6, 11),
                        (7, 11), (7, 12), (8, 12), (8, 13),
                        (9, 13), (9, 14),
                        (10, 15), (11, 16), (12, 17), (13, 18), (14, 19),
                        (15, 16), (16, 17), (17, 18), (18, 19),
                        (19, 15)], 12),
    ("Icosaedro", 12, [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
                       (1, 7), (1, 8), (1, 9), (1, 10), (1, 11),
                       (2, 3), (3, 4), (4, 5), (5, 6), (6, 2),
                       (7, 8), (8, 9), (9, 10), (10, 11), (11, 7),
                       (2, 7), (2, 8), (3, 8), (3, 9), (4, 9),
                       (4, 10), (5, 10), (5, 11), (6, 11), (6, 7)], 20),
)

V211_DUALES = (("Tetraedro", "Tetraedro"),
               ("Cubo", "Octaedro"),
               ("Dodecaedro", "Icosaedro"))

V211_ARBOLES_PLATONICOS = {
    "Tetraedro": 16, "Cubo": 384, "Octaedro": 384,
    "Dodecaedro": 5184000, "Icosaedro": 5184000,
}

V211_ORIENTACIONES_PLATONICAS = {
    "Tetraedro": (24, 24), "Cubo": (1862, 426), "Octaedro": (426, 1862),
}

V211_LIMITE_ENUMERACION = 12

V211_NOMBRES_LAPLACIANO = ("one", "x0", "x1", "x2", "x3")

V211_LAPLACIANO_K4 = ((3, -1, -1, -1), (-1, 3, -1, -1),
                      (-1, -1, 3, -1), (-1, -1, -1, 3))

V211_ARISTAS_K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

V211_INYECCION_BLINDADA = (3, -1, -1, -1)
V211_INYECCION_FORJADA = (1, -1, 0, 0)
V211_TESTIGO_BLINDADO = (0, -1, -1, -1)


def v211_laplaciano(nodos, aristas):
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


def v211_laplaciano_reducido(nodos, aristas):
    completo = v211_laplaciano(nodos, aristas)
    return [fila[:-1] for fila in completo[:-1]]


def v211_bareiss(matriz):
    """Determinante exacto por eliminacion fraccion-libre."""
    A = [list(map(int, fila)) for fila in matriz]
    n = len(A)
    if n == 0:
        return 1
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


def v211_smith(matriz):
    """Factores invariantes y matriz unimodular ``U`` de la SNF."""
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


def v211_preimagen_entera(matriz, vector):
    factores, U = v211_smith(matriz)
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


def v211_rango_mod(filas, p):
    A = [[valor % p for valor in fila] for fila in filas]
    cuantas = len(A)
    columnas = len(A[0]) if A else 0
    rango = 0
    for columna in range(columnas):
        pivote = None
        for i in range(rango, cuantas):
            if A[i][columna]:
                pivote = i
                break
        if pivote is None:
            continue
        A[rango], A[pivote] = A[pivote], A[rango]
        inverso = pow(A[rango][columna], p - 2, p)
        A[rango] = [(valor * inverso) % p for valor in A[rango]]
        for i in range(cuantas):
            if i != rango and A[i][columna]:
                factor = A[i][columna]
                A[i] = [(a - factor * b) % p
                        for a, b in zip(A[i], A[rango])]
        rango += 1
    return rango


def v211_estructura(factores):
    partes = ["Z/%d" % factor for factor in factores if factor > 1]
    return " + ".join(partes) if partes else "trivial"


def v211_factorizar(numero):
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


def v211_informe_jacobiano(nombre):
    nodos = V211_NODOS[nombre]
    aristas = [tuple(arista) for arista in V211_ARISTAS[nombre]]
    componentes = v20_componentes(nodos, aristas)
    laplaciano = v211_laplaciano(nodos, aristas)
    reducido = [fila[:-1] for fila in laplaciano[:-1]]
    factores = v211_smith(reducido)[0]
    orden = 1
    for factor in factores:
        orden *= factor
    kirchhoff = v211_bareiss(reducido)
    tutte = int(v20_evaluar(v20_tutte(nodos, aristas), 1, 1))
    enumerados = v20_contar_arboles(nodos, aristas)
    modulares = []
    for p in V211_PRIMOS:
        rango_p = v211_rango_mod(laplaciano, p)
        modulares.append({
            "p": p,
            "rango": rango_p,
            "grados_libertad": nodos - rango_p,
            "colapso": bool(nodos - rango_p > componentes),
        })
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": componentes,
        "laplaciano": [list(fila) for fila in laplaciano],
        "traza": sum(laplaciano[i][i] for i in range(nodos)),
        "factores_invariantes": factores,
        "orden_jacobiano": orden,
        "estructura": v211_estructura(factores),
        "arboles_kirchhoff": kirchhoff,
        "arboles_tutte": tutte,
        "arboles_enumerados": enumerados,
        "triple_identidad": bool(orden == kirchhoff == tutte == enumerados),
        "rango_racional": nodos - componentes,
        "grados_libertad_racionales": componentes,
        "modulares": modulares,
        "primos_criticos": sorted(v211_factorizar(orden)),
        "torsion_nula": bool(orden == 1),
        "colapso_modular": any(entrada["colapso"] for entrada in modulares),
    }


def v211_teoria_jacobiano():
    return {
        "metodo": "tutte_jacobiano_grafica",
        "campo": "int",
        "primos_modulares": list(V211_PRIMOS),
        "grafos": {nombre: v211_informe_jacobiano(nombre)
                   for nombre in V211_GRAFOS_JACOBIANO},
        "verificado": True,
    }


def v211_verificar_tutte_jacobiano_grafica(bloque, fallos):
    etiqueta = "tutte_jacobiano_grafica"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v211_teoria_jacobiano()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    grafos = bloque["grafos"]
    if set(grafos) != set(V211_GRAFOS_JACOBIANO):
        fallos.append("%s: faltan o sobran grafos" % etiqueta)
        return
    for nombre, factores, orden, estructura in V211_JACOBIANO_CANONICO:
        informe = grafos[nombre]
        sub = "%s/%s" % (etiqueta, nombre)
        if informe["factores_invariantes"] != factores:
            fallos.append("%s: factores no canonicos" % sub)
        if informe["orden_jacobiano"] != orden:
            fallos.append("%s: orden no canonico" % sub)
        if informe["estructura"] != estructura:
            fallos.append("%s: estructura no canonica" % sub)
        if not informe["triple_identidad"]:
            fallos.append("%s: SNF, Kirchhoff, Tutte y enumeracion no "
                          "coinciden" % sub)
        if informe["traza"] != 2 * len(informe["aristas"]):
            fallos.append("%s: la traza no vale 2|E|" % sub)
        if sum(sum(fila) for fila in informe["laplaciano"]) != 0:
            fallos.append("%s: el laplaciano no suma cero" % sub)
        for entrada in informe["modulares"]:
            if entrada["grados_libertad"] < (
                    informe["grados_libertad_racionales"]):
                fallos.append("%s: la nulidad modular no domina a c(G)"
                              % sub)
            if entrada["colapso"] != (entrada["grados_libertad"]
                                      > informe["grados_libertad_racionales"]):
                fallos.append("%s: la marca de colapso no coincide" % sub)
    if grafos["K4"]["modulares"][0]["grados_libertad"] != 3:
        fallos.append("%s: K4 no colapsa a nulidad 3 en p=2" % etiqueta)
    if grafos["K13"]["colapso_modular"]:
        fallos.append("%s: K13 no deberia colapsar" % etiqueta)
    if not grafos["K13"]["torsion_nula"]:
        fallos.append("%s: K13 deberia tener jacobiano trivial" % etiqueta)
    if grafos["C3"]["modulares"][1]["grados_libertad"] != 2:
        fallos.append("%s: C3 no colapsa a nulidad 2 en p=3" % etiqueta)
    if grafos["Pata"]["primos_criticos"] != [3]:
        fallos.append("%s: los primos criticos de Pata no son [3]"
                      % etiqueta)
    if v211_preimagen_entera(
            [list(fila) for fila in grafos["K4"]["laplaciano"]],
            [1, -1, 0, 0]):
        fallos.append("%s: e0 - e1 no puede tener preimagen entera"
                      % etiqueta)
    if not v211_preimagen_entera(
            [list(fila) for fila in grafos["K4"]["laplaciano"]],
            [3, -1, -1, -1]):
        fallos.append("%s: L e0 deberia tener preimagen entera" % etiqueta)


def v211_informe_platonico(nombre):
    nodos, aristas, caras = None, None, None
    for candidato, cuantos, lista, caras_candidatas in V211_PLATONICOS:
        if candidato == nombre:
            nodos = cuantos
            aristas = [tuple(arista) for arista in lista]
            caras = caras_candidatas
            break
    if nodos is None:
        raise ValueError("solido desconocido")
    reducido = v211_laplaciano_reducido(nodos, aristas)
    arboles = v211_bareiss(reducido)
    verificable = len(aristas) <= V211_LIMITE_ENUMERACION
    informe = {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "n_aristas": len(aristas),
        "caras": caras,
        "euler": nodos - len(aristas) + caras,
        "componentes": v20_componentes(nodos, aristas),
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
        polinomio = v20_tutte(nodos, aristas)
        aciclicas = v20_contar_orientaciones_aciclicas(nodos, aristas)
        totalmente = v20_contar_totalmente_ciclicas(nodos, aristas)
        cromatico = v21_cromatico(nodos, aristas)
        cromatico_menos1 = sum(coeficiente * ((-1) ** exponente)
                               for exponente, coeficiente
                               in cromatico.items())
        signo = -1 if nodos % 2 else 1
        aciclicas_polinomio = int(v20_evaluar(polinomio, 2, 0))
        totalmente_polinomio = int(v20_evaluar(polinomio, 0, 2))
        informe.update({
            "tutte_uno_uno": int(v20_evaluar(polinomio, 1, 1)),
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
            "polinomio": v20_serializar(polinomio),
        })
    return informe


def v211_teoria_platonicos():
    grafos = {}
    for nombre, _, _, _ in V211_PLATONICOS:
        grafos[nombre] = v211_informe_platonico(nombre)
    pares = []
    for izquierda, derecha in V211_DUALES:
        informe_izquierda = grafos[izquierda]
        informe_derecha = grafos[derecha]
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
            "arboles_iguales": bool(
                informe_izquierda["arboles_kirchhoff"]
                == informe_derecha["arboles_kirchhoff"]),
            "arboles": informe_izquierda["arboles_kirchhoff"],
            "reciprocidad": reciprocidad,
            "reciprocidad_enumerada": reciprocidad_enumerada,
        })
    return {
        "metodo": "tutte_platonicos",
        "campo": "int",
        "grafos": grafos,
        "pares_duales": pares,
        "verificado": True,
    }


def v211_verificar_tutte_platonicos(bloque, fallos):
    etiqueta = "tutte_platonicos"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v211_teoria_platonicos()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    grafos = bloque["grafos"]
    if set(grafos) != set(V211_ARBOLES_PLATONICOS):
        fallos.append("%s: faltan o sobran solidos" % etiqueta)
        return
    for nombre, arboles in V211_ARBOLES_PLATONICOS.items():
        informe = grafos[nombre]
        sub = "%s/%s" % (etiqueta, nombre)
        if informe["euler"] != 2:
            fallos.append("%s: la caracteristica de Euler no vale 2" % sub)
        if informe["arboles_kirchhoff"] != arboles:
            fallos.append("%s: el numero de arboles no es canonico" % sub)
        if informe["componentes"] != 1:
            fallos.append("%s: no es conexo" % sub)
        if nombre in V211_ORIENTACIONES_PLATONICAS:
            aciclicas, totalmente = V211_ORIENTACIONES_PLATONICAS[nombre]
            if informe["aciclicas_polinomio"] != aciclicas:
                fallos.append("%s: orientaciones aciclicas no canonicas"
                              % sub)
            if informe["totalmente_ciclicas_polinomio"] != totalmente:
                fallos.append("%s: orientaciones totalmente ciclicas no "
                              "canonicas" % sub)
            if not informe["identidad_estanley"]:
                fallos.append("%s: la identidad de Stanley falla" % sub)
            if not informe["identidad_aciclicas"]:
                fallos.append("%s: T(2,0) no coincide con la enumeracion"
                              % sub)
            if not informe["identidad_totalmente_ciclicas"]:
                fallos.append("%s: T(0,2) no coincide con la enumeracion"
                              % sub)
            if informe["tutte_uno_uno"] != arboles:
                fallos.append("%s: T(1,1) no coincide con Kirchhoff" % sub)
        elif informe["enumeracion_completa"]:
            fallos.append("%s: el solido grande deberia quedar fuera de la "
                          "enumeracion" % sub)
    if not grafos["Tetraedro"]["autodual"]:
        fallos.append("%s: el tetraedro deberia ser autodual" % etiqueta)
    if grafos["Cubo"]["autodual"]:
        fallos.append("%s: el cubo no deberia ser autodual" % etiqueta)
    for par in bloque["pares_duales"]:
        if not par["arboles_iguales"]:
            fallos.append("%s: la pareja %s/%s no comparte arboles"
                          % (etiqueta, par["izquierda"], par["derecha"]))
        if par["reciprocidad"] is not None and not par["reciprocidad"]:
            fallos.append("%s: la reciprocidad plana falla en %s/%s"
                          % (etiqueta, par["izquierda"], par["derecha"]))


# ---------------------------------------------------------------------------
# v212: H_ZK_74..H_ZK_77 (identidad calibre--torsion, dualidad plana,
# exponente del grupo critico y leyes de conservacion mod p).
# ---------------------------------------------------------------------------

V212_PRIMOS = (2, 3, 5, 7, 11, 13)
V212_MULTIPLOS = 6
V212_ROTACIONES = {"Tetraedro": 12, "Cubo": 24, "Octaedro": 24,
                   "Dodecaedro": 60, "Icosaedro": 60}
V212_ARISTAS_C9 = tuple((i, (i + 1) % 9) for i in range(9))
V212_GRAFOS = ("K4", "C3", "C4", "K13", "W", "Pata",
               "Tetraedro", "Cubo", "Octaedro", "Dodecaedro",
               "Icosaedro")


def v212_grafo(nombre):
    if nombre in V211_NODOS:
        return V211_NODOS[nombre], [tuple(arista)
                                    for arista in V211_ARISTAS[nombre]]
    for etiqueta, nodos, aristas, _ in V211_PLATONICOS:
        if etiqueta == nombre:
            return nodos, [tuple(arista) for arista in aristas]
    raise KeyError(nombre)


def v212_mcd(a, b):
    while b:
        a, b = b, a % b
    return a


def v212_valoracion(orden, p):
    valoracion = 0
    resto = orden
    while resto and resto % p == 0:
        resto //= p
        valoracion += 1
    return valoracion


def v212_exponente(factores):
    exponente = 1
    for factor in factores:
        if factor > 1:
            exponente = exponente * factor // v212_mcd(exponente, factor)
    return exponente


def v212_grupo_critico(nodos, aristas):
    reducido = v211_laplaciano_reducido(nodos, aristas)
    factores = v211_smith(reducido)[0]
    orden = 1
    for factor in factores:
        orden *= factor
    return {
        "nodos": nodos,
        "factores_invariantes": list(factores),
        "factores_no_triviales": [factor for factor in factores
                                  if factor > 1],
        "estructura": v211_estructura(factores),
        "orden": orden,
        "exponente": v212_exponente(factores),
    }


def v212_informe_unificado(nombre, nodos, aristas):
    completo = v211_laplaciano(nodos, aristas)
    reducido = [fila[:-1] for fila in completo[:-1]]
    factores = v211_smith(reducido)[0]
    orden = 1
    for factor in factores:
        orden *= factor
    componentes = v20_componentes(nodos, aristas)
    filas = []
    for p in V212_PRIMOS:
        grados = nodos - v211_rango_mod(completo, p)
        torsionados = sum(1 for factor in factores if factor % p == 0)
        valoracion = v212_valoracion(orden, p)
        filas.append({
            "p": p,
            "grados_libertad": grados,
            "calibre": componentes,
            "factores_torsionados": torsionados,
            "valoracion_orden": valoracion,
            "identidad": bool(grados == componentes + torsionados),
            "detecta_torsion": bool(grados > componentes),
            "divide_arboles": bool(orden % p == 0),
            "factor_igual_a_valoracion": bool(torsionados == valoracion),
        })
    return {
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "componentes": componentes,
        "laplaciano": [list(fila) for fila in completo],
        "factores_invariantes": list(factores),
        "estructura": v211_estructura(factores),
        "arboles": orden,
        "modulares": filas,
        "identidad_global": all(fila["identidad"] for fila in filas),
        "criterio_global": all(fila["detecta_torsion"]
                               == fila["divide_arboles"]
                               for fila in filas),
        "refinamiento_global": all(
            fila["factores_torsionados"] <= fila["valoracion_orden"]
            for fila in filas),
    }


def v212_teoria_torsion_calibre():
    grafos = {}
    for nombre in V212_GRAFOS:
        nodos, aristas = v212_grafo(nombre)
        grafos[nombre] = v212_informe_unificado(nombre, nodos, aristas)
    return {
        "metodo": "torsion_calibre_unificada",
        "campo": "int",
        "primos": list(V212_PRIMOS),
        "grafos": grafos,
        "verificado": True,
    }


def v212_verificar_torsion_calibre(bloque, fallos):
    etiqueta = "torsion_calibre"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v212_teoria_torsion_calibre()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    grafos = bloque["grafos"]
    if set(grafos) != set(V212_GRAFOS):
        fallos.append("%s: faltan o sobran graficas" % etiqueta)
        return
    anclas = {("K4", 2): 3, ("K4", 3): 1, ("C3", 3): 2,
              ("Pata", 3): 3, ("Cubo", 2): 4, ("Cubo", 3): 2,
              ("Dodecaedro", 2): 6, ("Dodecaedro", 3): 5,
              ("Dodecaedro", 5): 4, ("Icosaedro", 5): 4}
    for nombre, informe in grafos.items():
        sub = "%s/%s" % (etiqueta, nombre)
        if informe["componentes"] != 1:
            fallos.append("%s: la grafica no es conexa" % sub)
        if not informe["identidad_global"]:
            fallos.append("%s: la identidad calibre--torsion falla" % sub)
        if not informe["criterio_global"]:
            fallos.append("%s: el criterio de deteccion falla" % sub)
        if not informe["refinamiento_global"]:
            fallos.append("%s: el salto supera la valoracion p-adica" % sub)
        for fila in informe["modulares"]:
            if fila["grados_libertad"] < informe["componentes"]:
                fallos.append("%s: el nucleo baja del calibre en p=%d"
                              % (sub, fila["p"]))
    for (nombre, primo), grados in anclas.items():
        fila = next(entrada for entrada in grafos[nombre]["modulares"]
                    if entrada["p"] == primo)
        if fila["grados_libertad"] != grados:
            fallos.append("%s/%s: p=%d no da %d grados"
                          % (etiqueta, nombre, primo, grados))
    cubo_dos = next(entrada for entrada in grafos["Cubo"]["modulares"]
                    if entrada["p"] == 2)
    if cubo_dos["factor_igual_a_valoracion"]:
        fallos.append("%s: el cubo deberia separar factores de "
                      "valoracion" % etiqueta)


def v212_teoria_torsion_dual():
    cache = {}

    def informe(nombre):
        if nombre not in cache:
            nodos, aristas = v212_grafo(nombre)
            cache[nombre] = v212_grupo_critico(nodos, aristas)
        return cache[nombre]

    pares = []
    for izquierda, derecha in V211_DUALES:
        lado_izquierdo = informe(izquierda)
        lado_derecho = informe(derecha)
        pares.append({
            "izquierda": izquierda,
            "derecha": derecha,
            "autodual": bool(izquierda == derecha),
            "arboles_izquierda": lado_izquierdo["orden"],
            "arboles_derecha": lado_derecho["orden"],
            "orden_igual": bool(lado_izquierdo["orden"]
                                == lado_derecho["orden"]),
            "grupo_izquierda": lado_izquierdo["estructura"],
            "grupo_derecha": lado_derecho["estructura"],
            "grupo_igual": bool(lado_izquierdo["factores_no_triviales"]
                                == lado_derecho["factores_no_triviales"]),
            "exponente_izquierda": lado_izquierdo["exponente"],
            "exponente_derecha": lado_derecho["exponente"],
            "exponente_igual": bool(lado_izquierdo["exponente"]
                                    == lado_derecho["exponente"]),
        })
    nodos_pata, aristas_pata = v212_grafo("Pata")
    grupo_pata = v212_grupo_critico(nodos_pata, aristas_pata)
    grupo_c9 = v212_grupo_critico(9, [tuple(arista)
                                      for arista in V212_ARISTAS_C9])
    contraejemplo = {
        "izquierda": "Pata",
        "derecha": "C9",
        "grupo_pata": grupo_pata,
        "grupo_c9": grupo_c9,
        "orden_igual": bool(grupo_pata["orden"] == grupo_c9["orden"]),
        "grupo_igual": bool(grupo_pata["factores_no_triviales"]
                            == grupo_c9["factores_no_triviales"]),
    }
    return {
        "metodo": "torsion_dual_platonica",
        "campo": "int",
        "pares": pares,
        "contraejemplo": contraejemplo,
        "verificado": True,
    }


def v212_verificar_torsion_dual(bloque, fallos):
    etiqueta = "torsion_dual"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v212_teoria_torsion_dual()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    if len(bloque["pares"]) != len(V211_DUALES):
        fallos.append("%s: faltan pares duales" % etiqueta)
    for par in bloque["pares"]:
        sub = "%s/%s/%s" % (etiqueta, par["izquierda"], par["derecha"])
        if not par["orden_igual"]:
            fallos.append("%s: la dualidad de Whitney falla" % sub)
        if not par["grupo_igual"]:
            fallos.append("%s: el grupo critico no coincide" % sub)
        if not par["exponente_igual"]:
            fallos.append("%s: el exponente no coincide" % sub)
    contraejemplo = bloque["contraejemplo"]
    if not contraejemplo["orden_igual"]:
        fallos.append("%s: el contraejemplo deberia igualar arboles"
                      % etiqueta)
    if contraejemplo["grupo_igual"]:
        fallos.append("%s: el contraejemplo deberia separar grupos"
                      % etiqueta)
    if contraejemplo["grupo_c9"]["orden"] != 9:
        fallos.append("%s: el ciclo C9 deberia tener nueve arboles"
                      % etiqueta)
    if contraejemplo["grupo_pata"]["orden"] != 9:
        fallos.append("%s: la pata deberia tener nueve arboles" % etiqueta)


def v212_teoria_exponente_simetria():
    filas = []
    for nombre in ("Tetraedro", "Cubo", "Octaedro", "Dodecaedro",
                   "Icosaedro"):
        nodos, aristas = v212_grafo(nombre)
        grupo = v212_grupo_critico(nodos, aristas)
        rotaciones = V212_ROTACIONES[nombre]
        exponente = grupo["exponente"]
        filas.append({
            "solido": nombre,
            "estructura": grupo["estructura"],
            "orden": grupo["orden"],
            "exponente": exponente,
            "rotaciones": rotaciones,
            "cumple": bool(exponente == rotaciones),
            "cociente": (rotaciones // exponente
                         if rotaciones % exponente == 0 else None),
        })
    cumplen = sum(1 for fila in filas if fila["cumple"])
    return {
        "metodo": "exponente_simetria_platonica",
        "campo": "int",
        "solidos": filas,
        "cumplen": cumplen,
        "total": len(filas),
        "es_ley": bool(cumplen == len(filas)),
        "verificado": True,
    }


def v212_verificar_exponente_simetria(bloque, fallos):
    etiqueta = "exponente_simetria"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v212_teoria_exponente_simetria()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    solidos = {fila["solido"]: fila for fila in bloque["solidos"]}
    for nombre in ("Cubo", "Octaedro", "Dodecaedro", "Icosaedro"):
        if not solidos[nombre]["cumple"]:
            fallos.append("%s/%s: deberia cumplir la conjetura"
                          % (etiqueta, nombre))
    if solidos["Tetraedro"]["cumple"]:
        fallos.append("%s: el tetraedro deberia refutar la conjetura"
                      % etiqueta)
    if solidos["Tetraedro"]["exponente"] != 4:
        fallos.append("%s: el exponente del tetraedro deberia ser 4"
                      % etiqueta)
    if bloque["cumplen"] != 4 or bloque["total"] != 5:
        fallos.append("%s: el recuento deberia ser 4/5" % etiqueta)
    if bloque["es_ley"]:
        fallos.append("%s: la conjetura no es una ley" % etiqueta)


def v212_aplicar(matriz, vector):
    return [sum(coeficiente * valor
                for coeficiente, valor in zip(fila, vector))
            for fila in matriz]


def v212_resolver_unimodular(transformacion, columna):
    tamano = len(transformacion)
    aumentada = [[Fraction(transformacion[i][j]) for j in range(tamano)]
                 + [Fraction(columna[i])] for i in range(tamano)]
    for pivote in range(tamano):
        fila = next(indice for indice in range(pivote, tamano)
                    if aumentada[indice][pivote] != 0)
        aumentada[pivote], aumentada[fila] = (aumentada[fila],
                                              aumentada[pivote])
        escala = aumentada[pivote][pivote]
        aumentada[pivote] = [valor / escala for valor in aumentada[pivote]]
        for indice in range(tamano):
            if indice != pivote and aumentada[indice][pivote] != 0:
                factor = aumentada[indice][pivote]
                aumentada[indice] = [a - factor * b for a, b in
                                     zip(aumentada[indice],
                                         aumentada[pivote])]
    solucion = [aumentada[i][tamano] for i in range(tamano)]
    if any(valor.denominator != 1 for valor in solucion):
        raise ValueError("transformacion de Smith no unimodular")
    return [int(valor) for valor in solucion]


def v212_es_libre_de_cuadrados(factores):
    for factor in factores:
        for p in V212_PRIMOS:
            if factor > 1 and factor % (p * p) == 0:
                return False
    return True


def v212_leyes(nodos, aristas):
    reducido = v211_laplaciano_reducido(nodos, aristas)
    factores, transformacion = v211_smith(reducido)
    leyes = []
    for indice, factor in enumerate(factores):
        for p in V212_PRIMOS:
            if factor % p:
                continue
            fila = [valor % p for valor in transformacion[indice]]
            anula = all(sum(fila[k] * reducido[k][j]
                            for k in range(len(reducido))) % p == 0
                        for j in range(len(reducido)))
            leyes.append({
                "divisor": factor,
                "primo": p,
                "fila": fila,
                "anula": bool(anula),
            })
    return {
        "factores_invariantes": list(factores),
        "estructura": v211_estructura(factores),
        "transformacion": [list(fila) for fila in transformacion],
        "reducido": [list(fila) for fila in reducido],
        "leyes": leyes,
    }


def v212_informe_obstruccion(nombre, nodos, aristas):
    informe = v212_leyes(nodos, aristas)
    factores = informe["factores_invariantes"]
    transformacion = informe["transformacion"]
    leyes = informe["leyes"]
    dimension = len(informe["reducido"])

    def tiene_preimagen(objetivo):
        transformado = v212_aplicar(transformacion, objetivo)
        return all(transformado[i] % factor == 0
                   for i, factor in enumerate(factores))

    def cumple_leyes(objetivo):
        return all(sum(ley["fila"][k] * objetivo[k]
                       for k in range(dimension)) % ley["primo"] == 0
                   for ley in leyes)

    objetivos = []
    for indice in range(dimension):
        columna = v212_resolver_unimodular(
            transformacion,
            [1 if k == indice else 0 for k in range(dimension)])
        for multiplo in range(1, V212_MULTIPLOS + 1):
            objetivos.append([multiplo * valor for valor in columna])
    pares = [(tiene_preimagen(objetivo), cumple_leyes(objetivo))
             for objetivo in objetivos]
    return {
        "nodos": nodos,
        "factores_invariantes": factores,
        "estructura": informe["estructura"],
        "leyes": len(leyes),
        "leyes_validas": all(ley["anula"] for ley in leyes),
        "libre_cuadrados": bool(v212_es_libre_de_cuadrados(factores)),
        "objetivos": len(objetivos),
        "discrepancias": sum(1 for exacto, cumple in pares
                             if exacto != cumple),
        "exacto_implica_ley": all(cumple for exacto, cumple in pares
                                  if exacto),
        "ley_implica_exacto": all(exacto for exacto, cumple in pares
                                  if cumple),
        "cabecera": nombre,
    }


def v212_testigo_k4():
    nodos, aristas = v212_grafo("K4")
    informe = v212_leyes(nodos, aristas)
    factores = informe["factores_invariantes"]
    transformacion = informe["transformacion"]
    reducido = informe["reducido"]
    leyes = informe["leyes"]
    for indice in range(len(reducido)):
        columna = v212_resolver_unimodular(
            transformacion, [1 if k == indice else 0
                             for k in range(len(reducido))])
        for multiplo in range(1, V212_MULTIPLOS + 1):
            objetivo = [multiplo * valor for valor in columna]
            cumple = all(sum(ley["fila"][k] * objetivo[k]
                             for k in range(len(objetivo)))
                         % ley["primo"] == 0 for ley in leyes)
            if not cumple:
                continue
            if v211_preimagen_entera(reducido, objetivo):
                continue
            doble = [2 * valor for valor in objetivo]
            return {
                "grafo": "K4",
                "objetivo": objetivo,
                "imagen": v212_aplicar(transformacion, objetivo),
                "factores_invariantes": factores,
                "leyes": [{"primo": ley["primo"], "fila": ley["fila"]}
                          for ley in leyes],
                "leyes_satisfechas": True,
                "doble": doble,
                "imagen_doble": v212_aplicar(transformacion, doble),
                "doble_solubles": v211_preimagen_entera(reducido, doble),
            }
    raise ValueError("K4 sin testigo de obstruccion p^2")


def v212_teoria_obstruccion():
    grafos = {}
    for nombre in V212_GRAFOS:
        nodos, aristas = v212_grafo(nombre)
        grafos[nombre] = v212_informe_obstruccion(nombre, nodos, aristas)
    return {
        "metodo": "obstruccion_conservacion_modular",
        "campo": "int",
        "primos": list(V212_PRIMOS),
        "multiplos": V212_MULTIPLOS,
        "grafos": grafos,
        "leyes_total": sum(informe["leyes"] for informe in grafos.values()),
        "objetivos_total": sum(informe["objetivos"]
                               for informe in grafos.values()),
        "discrepancias_total": sum(informe["discrepancias"]
                                   for informe in grafos.values()),
        "libres_de_cuadrados": sum(1 for informe in grafos.values()
                                   if informe["libre_cuadrados"]),
        "testigo": v212_testigo_k4(),
        "verificado": True,
    }


def v212_verificar_torsion_obstruccion(bloque, fallos):
    etiqueta = "torsion_obstruccion"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v212_teoria_obstruccion()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    grafos = bloque["grafos"]
    for nombre, informe in grafos.items():
        sub = "%s/%s" % (etiqueta, nombre)
        if not informe["leyes_validas"]:
            fallos.append("%s: hay una ley que no anula L~" % sub)
        if not informe["exacto_implica_ley"]:
            fallos.append("%s: un objetivo alcanzable viola una ley" % sub)
        if informe["ley_implica_exacto"] != informe["libre_cuadrados"]:
            fallos.append("%s: el certificado no coincide con la libertad "
                          "de cuadrados" % sub)
        if informe["libre_cuadrados"] and informe["discrepancias"]:
            fallos.append("%s: el grupo libre de cuadrados separa "
                          "objetivos" % sub)
    if bloque["leyes_total"] != 41:
        fallos.append("%s: el corpus deberia sumar 41 leyes" % etiqueta)
    if bloque["objetivos_total"] != 384:
        fallos.append("%s: el corpus deberia sumar 384 objetivos" % etiqueta)
    if bloque["discrepancias_total"] != 23:
        fallos.append("%s: el corpus deberia sumar 23 discrepancias"
                      % etiqueta)
    if bloque["libres_de_cuadrados"] != 3:
        fallos.append("%s: solo tres grupos deberian ser libres de "
                      "cuadrados" % etiqueta)
    if grafos["K4"]["leyes"] != 2 or grafos["Cubo"]["leyes"] != 4:
        fallos.append("%s: el recuento de leyes no cuadra" % etiqueta)
    if grafos["Dodecaedro"]["leyes"] != 12:
        fallos.append("%s: el dodecaedro deberia tener doce leyes"
                      % etiqueta)
    testigo = bloque["testigo"]
    if testigo["leyes_satisfechas"] is not True:
        fallos.append("%s: el testigo deberia satisfacer las leyes"
                      % etiqueta)
    if not testigo["doble_solubles"]:
        fallos.append("%s: el doble del testigo deberia ser alcanzable"
                      % etiqueta)
    nodos, aristas = v212_grafo("K4")
    reducido = v211_laplaciano_reducido(nodos, aristas)
    if v211_preimagen_entera(reducido, testigo["objetivo"]):
        fallos.append("%s: el testigo no deberia tener preimagen entera"
                      % etiqueta)


# ---------------------------------------------------------------------------
# v213: H_ZK_78 (dualidad planar de Cori--Rossin y componentes desconexas).
# ---------------------------------------------------------------------------

V213_PRISMAS = (3, 4, 5)
V213_UNIONES = (
    ("K4+C6", ((4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))),
               (6, tuple((i, (i + 1) % 6) for i in range(6))))),
    ("Cubo+K3", ((8, ((0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6),
                      (6, 7), (7, 4), (0, 4), (1, 5), (2, 6), (3, 7))),
                 (3, ((0, 1), (1, 2), (2, 0))))),
    ("Pata+C4", ((6, ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5),
                      (2, 3))),
                 (4, ((0, 1), (1, 2), (2, 3), (3, 0))))),
)


def v213_prisma(lados):
    nodos = 2 * lados
    aristas = [(i, (i + 1) % lados) for i in range(lados)]
    aristas += [(lados + i, lados + (i + 1) % lados) for i in range(lados)]
    aristas += [(i, lados + i) for i in range(lados)]
    rotacion = {}
    for i in range(lados):
        rotacion[i] = [(i + 1) % lados, lados + i, (i - 1) % lados]
        rotacion[lados + i] = [lados + (i - 1) % lados, i,
                               lados + (i + 1) % lados]
    return nodos, aristas, rotacion


def v213_caras(nodos, aristas, rotacion):
    vecinos = {u: [] for u in range(nodos)}
    for u, v in aristas:
        vecinos[u].append(v)
        vecinos[v].append(u)
    posicion = {}
    for u in range(nodos):
        orden = rotacion[u]
        if sorted(orden) != sorted(vecinos[u]):
            raise ValueError("rotacion inconsistente en el vertice %d" % u)
        for indice, vecino in enumerate(orden):
            posicion[(u, vecino)] = indice
    visitadas = set()
    caras = []
    for u in range(nodos):
        for v in vecinos[u]:
            if (u, v) in visitadas:
                continue
            cara = []
            a, b = u, v
            while (a, b) not in visitadas:
                visitadas.add((a, b))
                cara.append(a)
                orden = rotacion[b]
                a, b = b, orden[(posicion[(b, a)] + 1) % len(orden)]
            caras.append(cara)
    return caras


def v213_dual_planar(nodos, aristas, rotacion):
    caras = v213_caras(nodos, aristas, rotacion)
    lado = {}
    for indice, cara in enumerate(caras):
        for a, b in zip(cara, cara[1:] + cara[:1]):
            lado[(a, b)] = indice
    duales = set()
    for u, v in aristas:
        izquierda, derecha = lado[(u, v)], lado[(v, u)]
        if izquierda != derecha:
            duales.add((min(izquierda, derecha), max(izquierda, derecha)))
    return len(caras), sorted(duales), caras


def v213_resumen(nodos, aristas):
    reducido = v211_laplaciano_reducido(nodos, aristas)
    factores = v211_smith(reducido)[0]
    orden = 1
    for factor in factores:
        orden *= factor
    return {
        "factores_invariantes": list(factores),
        "factores_no_triviales": [factor for factor in factores
                                  if factor > 1],
        "estructura": v211_estructura(factores),
        "orden": orden,
        "exponente": v212_exponente(factores),
    }


def v213_par_planar(nombre, nodos, aristas, rotacion):
    caras = v213_caras(nodos, aristas, rotacion)
    dual_nodos, dual_aristas, _ = v213_dual_planar(nodos, aristas, rotacion)
    primal = v213_resumen(nodos, aristas)
    dual = v213_resumen(dual_nodos, dual_aristas)
    return {
        "nombre": nombre,
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "caras": len(caras),
        "euler": nodos - len(aristas) + len(caras),
        "dual_nodos": dual_nodos,
        "dual_aristas": [list(arista) for arista in dual_aristas],
        "grupo": primal["factores_invariantes"],
        "grupo_dual": dual["factores_invariantes"],
        "estructura": primal["estructura"],
        "estructura_dual": dual["estructura"],
        "grupo_igual": bool(primal["factores_no_triviales"]
                            == dual["factores_no_triviales"]),
        "orden": primal["orden"],
        "orden_dual": dual["orden"],
        "orden_igual": bool(primal["orden"] == dual["orden"]),
        "exponente": primal["exponente"],
        "exponente_dual": dual["exponente"],
        "exponente_igual": bool(primal["exponente"]
                                 == dual["exponente"]),
    }


def v213_teoria_dualidad_planar():
    pares = []
    for lados in V213_PRISMAS:
        nodos, aristas, rotacion = v213_prisma(lados)
        pares.append(v213_par_planar("Prisma%d" % lados, nodos, aristas,
                                     rotacion))
    for par in pares:
        grados = {}
        for u, v in par["dual_aristas"]:
            grados[u] = grados.get(u, 0) + 1
            grados[v] = grados.get(v, 0) + 1
        perfil = sorted(grados.values(), reverse=True)
        lados = len(par["aristas"]) // 3
        par["perfil_dual"] = perfil
        par["perfil_bipiramide"] = bool(
            perfil == sorted([lados] * 2 + [4] * lados,
                             reverse=True))
    control = next(par for par in pares if par["nombre"] == "Prisma4")
    for etiqueta, nodos, aristas, _ in V211_PLATONICOS:
        if etiqueta == "Octaedro":
            octaedro = v213_resumen(nodos, [tuple(arista)
                                            for arista in aristas])
            break
    return {
        "metodo": "cori_rossin_planar",
        "campo": "int",
        "pares": pares,
        "control": {
            "cubo_orden": control["orden"],
            "dual_igual_octaedro": bool(
                control["estructura_dual"] == octaedro["estructura"]),
            "octaedro_estructura": octaedro["estructura"],
        },
        "verificado": True,
    }


def v213_verificar_dualidad_planar(bloque, fallos):
    etiqueta = "dualidad_planar"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v213_teoria_dualidad_planar()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    pares = {par["nombre"]: par for par in bloque["pares"]}
    for nombre, par in pares.items():
        sub = "%s/%s" % (etiqueta, nombre)
        if par["euler"] != 2:
            fallos.append("%s: no es un embedding plano" % sub)
        if par["dual_nodos"] != par["caras"]:
            fallos.append("%s: falta un vertice dual por cara" % sub)
        if not par["perfil_bipiramide"]:
            fallos.append("%s: el dual no tiene perfil de bipiramide" % sub)
        if not par["orden_igual"]:
            fallos.append("%s: el dual no conserva los arboles" % sub)
        if not par["grupo_igual"]:
            fallos.append("%s: el dual no conserva el grupo critico" % sub)
        if not par["exponente_igual"]:
            fallos.append("%s: el dual no conserva el exponente" % sub)
    if pares["Prisma3"]["orden"] != 75:
        fallos.append("%s: el prisma triangular deberia tener 75 arboles"
                      % etiqueta)
    if pares["Prisma4"]["orden"] != 384:
        fallos.append("%s: el prisma de cuatro lados deberia ser el cubo"
                      % etiqueta)
    if pares["Prisma5"]["orden"] != 1805:
        fallos.append("%s: el prisma pentagonal deberia tener 1805 arboles"
                      % etiqueta)
    if not bloque["control"]["dual_igual_octaedro"]:
        fallos.append("%s: el dual trazado del cubo no es el octaedro"
                      % etiqueta)


def v213_union_componentes(componentes):
    nodos = 0
    aristas = []
    for cantidad, lista in componentes:
        aristas.extend((u + nodos, v + nodos) for u, v in lista)
        nodos += cantidad
    return nodos, aristas


def v213_teoria_torsion_desconexa():
    familias = []
    for nombre, componentes in V213_UNIONES:
        nodos, aristas = v213_union_componentes(componentes)
        completo = v211_laplaciano(nodos, aristas)
        partes = []
        for cantidad, lista in componentes:
            resumen = v213_resumen(cantidad, [tuple(arista)
                                              for arista in lista])
            partes.append({
                "nodos": cantidad,
                "estructura": resumen["estructura"],
                "arboles": resumen["orden"],
                "factores_invariantes": resumen["factores_invariantes"],
            })
        filas = []
        for p in V212_PRIMOS:
            grados = nodos - v211_rango_mod(completo, p)
            saltos = [sum(1 for factor in parte["factores_invariantes"]
                          if factor % p == 0) for parte in partes]
            filas.append({
                "p": p,
                "grados_libertad": grados,
                "calibre": len(partes),
                "saltos": saltos,
                "identidad": bool(grados == len(partes) + sum(saltos)),
            })
        familias.append({
            "nombre": nombre,
            "nodos": nodos,
            "aristas": [list(arista) for arista in aristas],
            "componentes": len(partes),
            "partes": partes,
            "modulares": filas,
            "identidad_global": all(fila["identidad"] for fila in filas),
        })
    return {
        "metodo": "torsion_componentes_desconexas",
        "campo": "int",
        "primos": list(V212_PRIMOS),
        "familias": familias,
        "verificado": True,
    }


def v213_verificar_torsion_desconexa(bloque, fallos):
    etiqueta = "torsion_desconexa"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v213_teoria_torsion_desconexa()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    familias = {familia["nombre"]: familia
                for familia in bloque["familias"]}
    for nombre, familia in familias.items():
        sub = "%s/%s" % (etiqueta, nombre)
        if familia["componentes"] != 2:
            fallos.append("%s: deberia tener dos componentes" % sub)
        if not familia["identidad_global"]:
            fallos.append("%s: la formula aditiva falla" % sub)
        if all(fila["grados_libertad"] == familia["componentes"]
               for fila in familia["modulares"]):
            fallos.append("%s: no aporta torsion en ningun primo" % sub)
    fila_dos = next(fila for fila in familias["Cubo+K3"]["modulares"]
                    if fila["p"] == 2)
    if fila_dos["saltos"] != [3, 0]:
        fallos.append("%s: los saltos del cubo y K3 en p=2 no son [3, 0]"
                      % etiqueta)
    if fila_dos["grados_libertad"] != 5:
        fallos.append("%s: el cubo con K3 deberia tener cinco grados en "
                      "p=2" % etiqueta)


def v211_restricciones_laplaciano(p, blindada):
    inyeccion = (V211_INYECCION_BLINDADA if blindada
                 else V211_INYECCION_FORJADA)
    restricciones = []
    for indice in range(4):
        terminos = [(1 + columna, coeficiente)
                    for columna, coeficiente
                    in enumerate(V211_LAPLACIANO_K4[indice]) if coeficiente]
        if inyeccion[indice]:
            terminos.append((0, -inyeccion[indice]))
        restricciones.append({"A": terminos, "B": [(0, 1)], "C": []})
    if blindada:
        restricciones.append({"A": [(1, 1)], "B": [(0, 1)], "C": []})
    return [v19_normalizar_restriccion(restriccion, p)
            for restriccion in restricciones]


def v211_testigo_laplaciano(p, blindada):
    if blindada:
        return [1] + [valor % p for valor in V211_TESTIGO_BLINDADO]
    inverso = pow(4, p - 2, p)
    return [1, inverso, (-inverso) % p, 0, 0]


def v211_representante_entero(valor, p):
    reducido = valor % p
    return reducido - p if reducido > p // 2 else reducido


def v211_detalle_laplaciano(binario, cables, p):
    n_wires = binario["n_wires"]
    inyeccion = [None, None, None, None]
    calibre = False
    filas = []
    for restriccion in binario["restricciones"]:
        ancla = 0
        for cable, coeficiente in restriccion["B"]:
            if cable == cables["one"]:
                ancla = (ancla + coeficiente) % p
        if ancla == 0:
            raise ValueError("fila laplaciana sin ancla constante")
        inverso = pow(ancla, p - 2, p)
        valores = [0] * n_wires
        for cable, coeficiente in restriccion["A"]:
            valores[cable] = (valores[cable] + coeficiente * inverso) % p
        for cable, coeficiente in restriccion["B"]:
            if cable != cables["one"] and (coeficiente * inverso) % p:
                raise ValueError("fila laplaciana con B no constante")
        for cable, coeficiente in restriccion["C"]:
            if coeficiente % p:
                raise ValueError("fila laplaciana con termino C")
        indice = None
        for candidato in range(4):
            if all(valores[cables["x%d" % columna]] % p
                   == V211_LAPLACIANO_K4[candidato][columna] % p
                   for columna in range(4)):
                indice = candidato
                break
        if indice is not None:
            if inyeccion[indice] is not None:
                raise ValueError("fila de vertice repetida")
            inyeccion[indice] = (-valores[cables["one"]]) % p
            filas.append({"tipo": "conservacion", "vertice": indice})
        elif (valores[cables["x0"]] % p == 1
              and all(valores[cables["x%d" % columna]] == 0
                      for columna in (1, 2, 3))
              and valores[cables["one"]] % p == 0):
            calibre = True
            filas.append({"tipo": "calibre", "vertice": 0})
        else:
            raise ValueError("fila ajena al laplaciano de K4")
    if any(valor is None for valor in inyeccion):
        raise ValueError("faltan filas de conservacion")
    return {
        "inyeccion": inyeccion,
        "inyeccion_entera": [v211_representante_entero(valor, p)
                             for valor in inyeccion],
        "calibre": calibre,
        "filas": filas,
    }


def v211_rango_jacobiano(binario, testigo):
    p = binario["p"]
    n_wires = binario["n_wires"]
    filas = []
    for restriccion in binario["restricciones"]:
        coef_a = [0] * n_wires
        coef_b = [0] * n_wires
        coef_c = [0] * n_wires
        for cable, coeficiente in restriccion["A"]:
            coef_a[cable] = (coef_a[cable] + coeficiente) % p
        for cable, coeficiente in restriccion["B"]:
            coef_b[cable] = (coef_b[cable] + coeficiente) % p
        for cable, coeficiente in restriccion["C"]:
            coef_c[cable] = (coef_c[cable] + coeficiente) % p
        valor_a = sum(coef_a[i] * testigo[i] for i in range(n_wires)) % p
        valor_b = sum(coef_b[i] * testigo[i] for i in range(n_wires)) % p
        filas.append([(valor_b * coef_a[j] + valor_a * coef_b[j]
                       - coef_c[j]) % p for j in range(1, n_wires)])
    return v211_rango_mod(filas, p)


def v211_auditar_laplaciano(binario, simbolos, wtns):
    p = binario["p"]
    testigo = list(wtns["witness"])
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    cables = {simbolo["nombre"]: simbolo["wire"] for simbolo in simbolos}
    if nombres != list(V211_NOMBRES_LAPLACIANO):
        raise ValueError("cables no canonicos")
    detalle = v211_detalle_laplaciano(binario, cables, p)
    potenciales = [testigo[cables["x%d" % columna]] % p
                   for columna in range(4)]
    residuos = []
    for fila in range(4):
        acumulado = sum(V211_LAPLACIANO_K4[fila][columna]
                        * potenciales[columna] for columna in range(4))
        residuos.append((acumulado - detalle["inyeccion"][fila]) % p)
    conservacion = all(valor == 0 for valor in residuos)
    calibre_valido = None
    if detalle["calibre"]:
        calibre_valido = potenciales[0] % p == 0
    factores = v211_smith(v211_laplaciano_reducido(4, V211_ARISTAS_K4))[0]
    orden = 1
    for factor in factores:
        orden *= factor
    preimagen = v211_preimagen_entera(
        [list(fila) for fila in V211_LAPLACIANO_K4],
        detalle["inyeccion_entera"])
    rango = v211_rango_jacobiano(binario, testigo)
    dof = binario["n_wires"] - 1 - rango
    certificado = bool(conservacion and detalle["calibre"] and calibre_valido
                       and preimagen and dof == 0)
    falso_positivo = bool(conservacion and not preimagen)
    return {
        "metodo": "auditoria_laplaciano_k4_r1cs",
        "p": p,
        "n_wires": binario["n_wires"],
        "n_constraints": binario["n_constraints"],
        "nombres": list(V211_NOMBRES_LAPLACIANO),
        "cables": cables,
        "nodos": 4,
        "laplaciano": [list(fila) for fila in V211_LAPLACIANO_K4],
        "witness_original": testigo,
        "inyeccion": detalle["inyeccion"],
        "inyeccion_entera": detalle["inyeccion_entera"],
        "filas": detalle["filas"],
        "calibre": detalle["calibre"],
        "calibre_valido": calibre_valido,
        "potenciales": potenciales,
        "residuos": residuos,
        "conservacion": conservacion,
        "flujo_total": sum(detalle["inyeccion"]) % p,
        "factores_invariantes": factores,
        "orden_jacobiano": orden,
        "torsion": "Z/4 + Z/4",
        "preimagen_entera": bool(preimagen),
        "falso_positivo_modular": falso_positivo,
        "rango_jacobiano_fp": rango,
        "grados_libertad_locales": dof,
        "n_modelos": 1 if certificado else None,
        "n_modelos_esperados": 1 if detalle["calibre"] else None,
        "continuo": bool(dof >= 1),
        "hay_forja": falso_positivo,
        "certificado_laplaciano": certificado,
        "clasificacion": ("laplaciano_k4_certificado" if certificado
                          else "vulnerable_falso_positivo_modular"),
        "rc": 0 if certificado else 2,
        "verificado": True,
    }


def v211_verificar_laplaciano_k4_r1cs(entradas, fallos):
    etiqueta = "laplaciano_k4_r1cs"
    if not isinstance(entradas, list) or len(entradas) != 2:
        fallos.append("%s: faltan casos" % etiqueta)
        return
    nombres_vistos = set()
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("%s: caso no es objeto" % etiqueta)
            continue
        nombre = entrada.get("nombre")
        if not isinstance(nombre, str) or nombre in nombres_vistos:
            fallos.append("%s: nombre invalido o repetido" % etiqueta)
            continue
        nombres_vistos.add(nombre)
        sub = "%s/%s" % (etiqueta, nombre)
        blindada = entrada.get("blindada")
        if not isinstance(blindada, bool):
            fallos.append("%s: blindada invalida" % sub)
            continue
        esperado_nombre = ("laplaciano_k4_blindado_bn254" if blindada
                           else "laplaciano_k4_sin_calibre_bn254")
        if nombre != esperado_nombre:
            fallos.append("%s: la etiqueta de blindaje no coincide" % sub)
        modulo = entrada.get("modulo")
        if not isinstance(modulo, dict):
            fallos.append("%s: falta el modulo" % sub)
            continue
        resultado = entrada.get("resultado")
        if not isinstance(resultado, dict):
            fallos.append("%s: falta el resultado" % sub)
            continue
        try:
            binario = rb_parsear(bytes.fromhex(modulo["r1cs_hex"]))
            simbolos = rb_parsear_sym(modulo.get("sym"))
            wtns = rb_parsear_wtns(bytes.fromhex(modulo["wtns_hex"]))
        except (KeyError, TypeError, ValueError):
            fallos.append("%s: el modulo no reparsea" % sub)
            continue
        p = binario["p"]
        if p != R1CS_PRIMO_BN254:
            fallos.append("%s: el primo no es el de BN254" % sub)
            continue
        if binario["n_wires"] != len(V211_NOMBRES_LAPLACIANO):
            fallos.append("%s: el modulo no tiene 5 cables" % sub)
            continue
        if binario["n_constraints"] != (5 if blindada else 4):
            fallos.append("%s: numero de restricciones invalido" % sub)
        esperados_cables = [{"id": i, "wire": i, "componente": 0,
                             "nombre": cable}
                            for i, cable in enumerate(V211_NOMBRES_LAPLACIANO)]
        if simbolos != esperados_cables:
            fallos.append("%s: el .sym no sigue el orden canonico" % sub)
            continue
        canonicalizadas = [v19_normalizar_restriccion(r, p)
                           for r in binario["restricciones"]]
        if canonicalizadas != v211_restricciones_laplaciano(p, blindada):
            fallos.append("%s: las restricciones no son canonicas" % sub)
            continue
        testigo = wtns["witness"]
        if testigo != v211_testigo_laplaciano(p, blindada):
            fallos.append("%s: el testigo canonico no recomputa" % sub)
            continue
        if not v20_satisfaccion(binario, testigo):
            fallos.append("%s: el testigo no satisface el .r1cs" % sub)
            continue
        esperado = v211_auditar_laplaciano(binario, simbolos, wtns)
        if resultado != esperado:
            for clave in sorted(set(esperado) | set(resultado)):
                if resultado.get(clave) != esperado.get(clave):
                    fallos.append("%s: %s no recomputa" % (sub, clave))
            continue
        if resultado.get("orden_jacobiano") != 16:
            fallos.append("%s: el jacobiano no tiene orden 16" % sub)
        if resultado.get("factores_invariantes") != [1, 4, 4]:
            fallos.append("%s: la SNF no es canonica" % sub)
        if resultado.get("torsion") != "Z/4 + Z/4":
            fallos.append("%s: la torsion no es canonica" % sub)
        if resultado.get("conservacion") is not True:
            fallos.append("%s: el testigo no conserva" % sub)
        if resultado.get("grados_libertad_locales") != (
                resultado.get("n_wires") - 1
                - resultado.get("rango_jacobiano_fp")):
            fallos.append("%s: los grados de libertad no cuadran" % sub)
        if blindada:
            if resultado.get("n_constraints") != 5:
                fallos.append("%s: faltan restricciones" % sub)
            if resultado.get("rango_jacobiano_fp") != 4:
                fallos.append("%s: el rango no es 4" % sub)
            if resultado.get("grados_libertad_locales") != 0:
                fallos.append("%s: los grados de libertad no son 0" % sub)
            if resultado.get("calibre") is not True:
                fallos.append("%s: falta el calibre" % sub)
            if resultado.get("calibre_valido") is not True:
                fallos.append("%s: el calibre no se satisface" % sub)
            if resultado.get("preimagen_entera") is not True:
                fallos.append("%s: el flujo no es entero" % sub)
            if resultado.get("n_modelos") != 1:
                fallos.append("%s: no hay un unico modelo" % sub)
            if resultado.get("certificado_laplaciano") is not True:
                fallos.append("%s: falta el certificado" % sub)
            if resultado.get("hay_forja") is not False:
                fallos.append("%s: el modelo blindado admite forja" % sub)
            if resultado.get("clasificacion") != "laplaciano_k4_certificado":
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("rc") != 0:
                fallos.append("%s: el RC blindado no es 0" % sub)
        else:
            if resultado.get("n_constraints") != 4:
                fallos.append("%s: sobran restricciones" % sub)
            if resultado.get("rango_jacobiano_fp") != 3:
                fallos.append("%s: el rango no es 3" % sub)
            if resultado.get("grados_libertad_locales") != 1:
                fallos.append("%s: los grados de libertad no son 1" % sub)
            if resultado.get("calibre") is not False:
                fallos.append("%s: el modelo conserva el calibre" % sub)
            if resultado.get("preimagen_entera") is not False:
                fallos.append("%s: la inyeccion no deberia ser entera" % sub)
            if resultado.get("falso_positivo_modular") is not True:
                fallos.append("%s: falta el falso positivo modular" % sub)
            if resultado.get("n_modelos") is not None:
                fallos.append("%s: el modelo forjable publica modelos" % sub)
            if resultado.get("n_modelos_esperados") is not None:
                fallos.append("%s: el modelo forjable espera modelos" % sub)
            if resultado.get("certificado_laplaciano") is not False:
                fallos.append("%s: el modelo forjable se certifica" % sub)
            if resultado.get("hay_forja") is not True:
                fallos.append("%s: falta la forja modular" % sub)
            if resultado.get("clasificacion") != (
                    "vulnerable_falso_positivo_modular"):
                fallos.append("%s: la clasificacion no coincide" % sub)
            if resultado.get("rc") != 2:
                fallos.append("%s: el RC forjable no es 2" % sub)
    if nombres_vistos != {"laplaciano_k4_blindado_bn254",
                          "laplaciano_k4_sin_calibre_bn254"}:
        fallos.append("%s: faltan o sobran casos" % etiqueta)


# ---------------------------------------------------------------------------
# v214: H_ZK_81 (SNF rectangular del jacobiano) y H_ZK_82 (Dhar y Tutte).
# ---------------------------------------------------------------------------

V214_P = 101
V214_NOMBRES_SMITH = ("subrestringido_puro", "rigido_con_torsion_16",
                      "resonante_mod_3_y_5", "inconsistente_rango")
V214_DEFINICIONES = (
    ("subrestringido_puro",
     ((1, -1, 0, 0, 0),
      (0, 1, 0, -1, 0),
      (0, 0, 1, 0, -1)),
     (1, 1, 1, 1, 1)),
    ("rigido_con_torsion_16",
     ((-1, 3, -1, -1),
      (-1, -1, 3, -1),
      (-1, -1, -1, 3)),
     (1, 1, 1, 1)),
    ("resonante_mod_3_y_5",
     ((-3, 3, 0),
      (-5, 0, 5)),
     (1, 1, 1)),
    ("inconsistente_rango",
     ((1, -1, 0, 0),
      (0, 1, -1, 0),
      (0, 0, 0, 0)),
     (1, 1, 1, 1)),
)

V214_ARISTAS_TETRAEDRO = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
V214_ARISTAS_CUBO = ((0, 1), (1, 2), (2, 3), (3, 0),
                     (4, 5), (5, 6), (6, 7), (7, 4),
                     (0, 4), (1, 5), (2, 6), (3, 7))
V214_ARISTAS_OCTAEDRO = ((0, 2), (0, 3), (0, 4), (0, 5),
                         (1, 2), (1, 3), (1, 4), (1, 5),
                         (2, 4), (4, 3), (3, 5), (5, 2))
V214_ARISTAS_PRISMA3 = ((0, 1), (1, 2), (2, 0),
                        (3, 4), (4, 5), (5, 3),
                        (0, 3), (1, 4), (2, 5))
V214_ARISTAS_BIPIRAMIDE3 = ()


def v214_bipiramide3():
    aristas = []
    for i in range(5):
        for j in range(i + 1, 5):
            if (i, j) != (0, 4):
                aristas.append((i, j))
    return tuple(aristas)


V214_ARISTAS_BIPIRAMIDE3 = v214_bipiramide3()

V214_GRAFOS_DHAR = (
    ("Tetraedro", 4, V214_ARISTAS_TETRAEDRO),
    ("Cubo", 8, V214_ARISTAS_CUBO),
    ("Octaedro", 6, V214_ARISTAS_OCTAEDRO),
    ("Prisma3", 6, V214_ARISTAS_PRISMA3),
    ("Bipiramide3", 5, V214_ARISTAS_BIPIRAMIDE3),
)

V214_PARES_DHAR = (("Tetraedro", "Tetraedro"),
                   ("Cubo", "Octaedro"),
                   ("Prisma3", "Bipiramide3"))

V214_ARBOLES_DHAR = (16, 384, 384, 75)


def v214_centrado(valor, p):
    residuo = valor % p
    if residuo > p // 2:
        residuo -= p
    return residuo


def v214_circuito_lineal(p, matriz, testigo):
    return {
        "A": [[0] * len(testigo) for _ in matriz],
        "B": [[0] * len(testigo) for _ in matriz],
        "C": [[(-valor) % p for valor in fila] for fila in matriz],
        "w": list(testigo),
    }


def v214_jacobiano(circuito, p):
    testigo = circuito["w"]
    filas = []
    for fa, fb, fc in zip(circuito["A"], circuito["B"], circuito["C"]):
        a = sum(x * w for x, w in zip(fa, testigo)) % p
        b = sum(x * w for x, w in zip(fb, testigo)) % p
        filas.append([(b * xa + a * xb - xc) % p
                      for xa, xb, xc in zip(fa, fb, fc)])
    return filas


def v214_primos_resonantes(factores):
    primos = set()
    for factor in factores:
        for primo in v211_factorizar(factor):
            primos.add(primo)
    return sorted(primos)


def v214_multiplicar(izquierda, derecha):
    filas = len(izquierda)
    columnas = len(derecha[0]) if derecha else 0
    comun = len(derecha)
    return [[sum(izquierda[i][k] * derecha[k][j]
                 for k in range(comun))
             for j in range(columnas)]
            for i in range(filas)]


def v214_smith_completa(matriz):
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


def v214_diagonal(factores, filas, columnas):
    return [[factores[i] if i == j and i < len(factores) else 0
             for j in range(columnas)]
            for i in range(filas)]


def v214_informe_smith(nombre, matriz, testigo):
    p = V214_P
    circuito = v214_circuito_lineal(p, matriz, testigo)
    residuos = v214_jacobiano(circuito, p)
    esperado = [[valor % p for valor in fila] for fila in matriz]
    centrado = [[v214_centrado(valor, p) for valor in fila]
                for fila in residuos]
    filas = len(centrado)
    columnas = len(centrado[0]) if centrado else 0
    factores, fila_transformacion, columna_transformacion = (
        v214_smith_completa(centrado))
    diagonal_smith = v214_diagonal(factores, filas, columnas)
    reconstruccion = v214_multiplicar(
        v214_multiplicar(fila_transformacion, centrado),
        columna_transformacion)
    rango = len(factores)
    rango_mod_p = v211_rango_mod(residuos, p)
    resonancias = []
    for primo in v214_primos_resonantes(factores):
        rango_mod = v211_rango_mod(centrado, primo)
        resonancias.append({
            "primo": primo,
            "rango_mod": rango_mod,
            "dof_mod": columnas - rango_mod,
            "salto": rango - rango_mod,
        })
    indice = 1
    for factor in factores:
        indice *= factor
    objetivo = [0] * (filas - 1) + [1]
    valido = True
    for fila_c in circuito["C"]:
        if sum(x * w for x, w in zip(fila_c, testigo)) % p:
            valido = False
    return {
        "nombre": nombre,
        "p": p,
        "filas": filas,
        "columnas": columnas,
        "jacobiano_centrado": [list(fila) for fila in centrado],
        "factores_invariantes": list(factores),
        "diagonal_smith": diagonal_smith,
        "transformacion_filas": fila_transformacion,
        "transformacion_columnas": columna_transformacion,
        "reconstruccion_exacta": bool(reconstruccion == diagonal_smith),
        "rango_entero": rango,
        "rango_mod_p": rango_mod_p,
        "dof_continuos": columnas - rango,
        "dof_mod_p": columnas - rango_mod_p,
        "primos_resonantes": v214_primos_resonantes(factores),
        "resonancias": resonancias,
        "estructura": v211_estructura(factores),
        "indice_latticola": indice,
        "saturado": all(factor <= 1 for factor in factores),
        "imagen_completa": rango == filas,
        "objetivo": objetivo,
        "obstruccion_entera": not v211_preimagen_entera(centrado, objetivo),
        "testigo_valido": valido,
        "jacobiano_coincide": residuos == esperado,
    }


def v214_teoria_r1cs_smith():
    circuitos = [v214_informe_smith(nombre, matriz, testigo)
                 for nombre, matriz, testigo in V214_DEFINICIONES]
    leyes = {
        "cuatro_regimenes": bool(
            tuple(entrada["nombre"] for entrada in circuitos)
            == V214_NOMBRES_SMITH),
        "testigos_validos": all(entrada["testigo_valido"]
                                for entrada in circuitos),
        "jacobianos_coinciden": all(entrada["jacobiano_coincide"]
                                    for entrada in circuitos),
        "rango_mod_p_estable": all(
            entrada["rango_mod_p"] == entrada["rango_entero"]
            for entrada in circuitos),
        "smith_divisibilidad": all(
            factor and siguiente % factor == 0
            for entrada in circuitos
            for factor, siguiente in zip(entrada["factores_invariantes"],
                                         entrada["factores_invariantes"][1:])),
        "saturacion_exacta": all(
            entrada["saturado"] == (entrada["indice_latticola"] == 1)
            for entrada in circuitos),
        "resonancias_positivas": all(
            fila["salto"] > 0
            for entrada in circuitos for fila in entrada["resonancias"]),
    }
    return {
        "metodo": "smith_rectangular_jacobiano",
        "campo": "int",
        "p": V214_P,
        "circuitos": circuitos,
        "primos_resonantes_globales": sorted({
            primo for entrada in circuitos
            for primo in entrada["primos_resonantes"]}),
        "leyes": leyes,
        "verificado": True,
    }


def v214_verificar_r1cs_smith(bloque, fallos):
    etiqueta = "r1cs_smith"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v214_teoria_r1cs_smith()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    if not all(bloque["leyes"].values()):
        fallos.append("%s: alguna ley no se cumple" % etiqueta)
    por_nombre = {entrada["nombre"]: entrada
                  for entrada in bloque["circuitos"]}
    if tuple(por_nombre) != V214_NOMBRES_SMITH:
        fallos.append("%s: faltan o sobran regimenes" % etiqueta)
        return
    if not por_nombre["subrestringido_puro"]["saturado"]:
        fallos.append("%s: el subrestringido deberia ser saturado"
                      % etiqueta)
    if por_nombre["rigido_con_torsion_16"]["estructura"] != "Z/4 + Z/4":
        fallos.append("%s: el rigido no expone torsion 2^4" % etiqueta)
    if por_nombre["rigido_con_torsion_16"]["primos_resonantes"] != [2]:
        fallos.append("%s: los primos del rigido no son [2]" % etiqueta)
    if por_nombre["resonante_mod_3_y_5"]["primos_resonantes"] != [3, 5]:
        fallos.append("%s: el resonante no expone 3 y 5" % etiqueta)
    if por_nombre["resonante_mod_3_y_5"]["estructura"] != "Z/15":
        fallos.append("%s: el resonante no es Z/15" % etiqueta)
    if not por_nombre["inconsistente_rango"]["obstruccion_entera"]:
        fallos.append("%s: el inconsistente deberia obstruir" % etiqueta)
    if por_nombre["inconsistente_rango"]["imagen_completa"]:
        fallos.append("%s: el inconsistente no puede ser sobreyectivo"
                      % etiqueta)


def v214_grados(nodos, aristas):
    grados = [0] * nodos
    for u, v in aristas:
        if u == v:
            grados[u] += 2
        else:
            grados[u] += 1
            grados[v] += 1
    return grados


def v214_vecinos(nodos, aristas):
    vecinos = [set() for _ in range(nodos)]
    for u, v in aristas:
        vecinos[u].add(v)
        if u != v:
            vecinos[v].add(u)
    return vecinos


def v214_quemar(nodos, grados, vecinos, configuracion, sumidero=0):
    quemados = {sumidero}
    while True:
        nuevos = []
        for vertice in range(nodos):
            if vertice in quemados:
                continue
            if configuracion[vertice] >= (
                    grados[vertice] - len(vecinos[vertice] & quemados)):
                nuevos.append(vertice)
        if not nuevos:
            break
        quemados.update(nuevos)
    return len(quemados) == nodos


def v214_configuraciones_estables(grados, sumidero=0):
    libres = [v for v in range(len(grados)) if v != sumidero]
    rangos = [range(grados[v]) for v in libres]
    if not libres:
        yield []
        return
    indices = [0] * len(libres)
    while True:
        configuracion = [0] * len(grados)
        for posicion, vertice in enumerate(libres):
            configuracion[vertice] = rangos[posicion][indices[posicion]]
        yield configuracion
        posicion = len(libres) - 1
        while posicion >= 0:
            indices[posicion] += 1
            if indices[posicion] < grados[libres[posicion]]:
                break
            indices[posicion] = 0
            posicion -= 1
        if posicion < 0:
            return


def v214_grupo_dhar(nodos, aristas):
    reducido = v211_laplaciano_reducido(nodos, aristas)
    factores = v211_smith(reducido)[0]
    orden = 1
    for factor in factores:
        orden *= factor
    return {
        "factores_invariantes": list(factores),
        "estructura": v211_estructura(factores),
        "arboles": orden,
        "exponente": v212_exponente(factores),
    }


def v214_informe_dhar(nombre, nodos, aristas):
    grados = v214_grados(nodos, aristas)
    vecinos = v214_vecinos(nodos, aristas)
    recurrentes = 0
    estables = 0
    for configuracion in v214_configuraciones_estables(grados):
        estables += 1
        if v214_quemar(nodos, grados, vecinos, configuracion):
            recurrentes += 1
    grupo = v214_grupo_dhar(nodos, aristas)
    return {
        "nombre": nombre,
        "nodos": nodos,
        "aristas": [list(arista) for arista in aristas],
        "grados": grados,
        "configuraciones_estables": estables,
        "recurrentes": recurrentes,
        "arboles": grupo["arboles"],
        "factores_invariantes": grupo["factores_invariantes"],
        "estructura": grupo["estructura"],
        "exponente": grupo["exponente"],
        "coincide_arboles": bool(recurrentes == grupo["arboles"]),
    }


def v214_informe_par(grafo, dual, grafos):
    nodos, aristas = grafos[grafo]
    nodos_dual, aristas_dual = grafos[dual]
    t_grafo = int(v20_evaluar(v20_tutte(nodos, aristas), 1, 2))
    t_dual = int(v20_evaluar(v20_tutte(nodos_dual, aristas_dual), 2, 1))
    tau_grafo = int(v20_evaluar(v20_tutte(nodos, aristas), 1, 1))
    tau_dual = int(v20_evaluar(v20_tutte(nodos_dual, aristas_dual), 1, 1))
    return {
        "grafo": grafo,
        "dual": dual,
        "aristas_grafo": len(aristas),
        "aristas_dual": len(aristas_dual),
        "t_grafo_1_2": t_grafo,
        "t_dual_2_1": t_dual,
        "arboles_grafo": tau_grafo,
        "arboles_dual": tau_dual,
        "coincide": bool(t_grafo == t_dual),
    }


def v214_teoria_sandpile_dhar():
    grafos = {nombre: (nodos, aristas)
              for nombre, nodos, aristas in V214_GRAFOS_DHAR}
    informes = [v214_informe_dhar(nombre, nodos, aristas)
                for nombre, nodos, aristas in V214_GRAFOS_DHAR
                if nombre != "Bipiramide3"]
    pares = [v214_informe_par(grafo, dual, grafos)
             for grafo, dual in V214_PARES_DHAR]
    leyes = {
        "recurrentes_igual_arboles": all(
            informe["coincide_arboles"] for informe in informes),
        "dualidad_tutte": all(par["coincide"] for par in pares),
        "ordenes_duales": all(
            par["arboles_grafo"] == par["arboles_dual"] for par in pares),
        "ordenes_publicados": all(
            informe["arboles"] == esperado
            for informe, esperado in zip(informes, V214_ARBOLES_DHAR)),
    }
    return {
        "metodo": "dhar_quemado_recurrente",
        "campo": "int",
        "sumidero": 0,
        "grafos": informes,
        "dualidad_tutte": pares,
        "leyes": leyes,
        "verificado": True,
    }


def v214_verificar_sandpile_dhar(bloque, fallos):
    etiqueta = "sandpile_dhar"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v214_teoria_sandpile_dhar()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    if not all(bloque["leyes"].values()):
        fallos.append("%s: alguna ley no se cumple" % etiqueta)
    for informe in bloque["grafos"]:
        if informe["recurrentes"] != informe["arboles"]:
            fallos.append("%s/%s: Dhar no reproduce tau"
                          % (etiqueta, informe["nombre"]))
        orden = 1
        for factor in informe["factores_invariantes"]:
            orden *= factor
        if orden != informe["arboles"]:
            fallos.append("%s/%s: el producto de factores no es tau"
                          % (etiqueta, informe["nombre"]))
    for par in bloque["dualidad_tutte"]:
        if par["t_grafo_1_2"] != par["t_dual_2_1"]:
            fallos.append("%s/%s: reciprocidad de Tutte rota"
                          % (etiqueta, par["grafo"]))
        if par["arboles_grafo"] != par["arboles_dual"]:
            fallos.append("%s/%s: el orden dual no coincide"
                          % (etiqueta, par["grafo"]))


V214_P_EXTERNO = 101
V214_EJEMPLO_DIRECTO = {
    "nombre": "matriz_directa",
    "p": V214_P_EXTERNO,
    "jacobiano": [[3, 0], [0, 5]],
}
V214_EJEMPLO_R1CS = {
    "nombre": "r1cs_cuadratico",
    "p": V214_P_EXTERNO,
    "n_vars": 3,
    "n_pub": 1,
    "A": [[1, 0, 0], [1, 0, 0]],
    "B": [[0, 1, 0], [1, 0, 0]],
    "C": [[0, 0, 1], [1, 0, 0]],
    "testigo": [1, 2, 2],
}


def v214_producto(fila, vector, p):
    return sum(int(a) * int(b) for a, b in zip(fila, vector)) % p


def v214_linearizar(p, matriz_a, matriz_b, matriz_c, testigo):
    filas = len(matriz_a)
    columnas = len(testigo)
    jacobiano = []
    for i in range(filas):
        av = v214_producto(matriz_a[i], testigo, p)
        bv = v214_producto(matriz_b[i], testigo, p)
        jacobiano.append([
            (bv * int(matriz_a[i][j]) + av * int(matriz_b[i][j])
             - int(matriz_c[i][j])) % p
            for j in range(columnas)])
    return jacobiano


def v214_residuos_r1cs(p, matriz_a, matriz_b, matriz_c, testigo):
    residuos = []
    for i in range(len(matriz_a)):
        residuos.append((
            v214_producto(matriz_a[i], testigo, p)
            * v214_producto(matriz_b[i], testigo, p)
            - v214_producto(matriz_c[i], testigo, p)) % p)
    return residuos


def v214_resonancias_externas(centrado, factores, columnas):
    rango = len(factores)
    filas = []
    for primo in v214_primos_resonantes(factores):
        rango_mod = v211_rango_mod(centrado, primo)
        filas.append({
            "primo": primo,
            "rango_mod": rango_mod,
            "dof_mod": columnas - rango_mod,
            "salto": columnas - rango_mod - (columnas - rango),
        })
    return filas


def v214_clasificar(filas, columnas, rango, indice, obstruccion):
    if rango < filas and obstruccion:
        return "inconsistente_rango"
    if indice > 1:
        return "resonante_torsion"
    if columnas - rango > 0:
        return "subrestringido"
    return "rigido"


def v214_veredicto(p, matriz):
    filas = len(matriz)
    columnas = len(matriz[0])
    residuos = [[int(valor) % p for valor in fila] for fila in matriz]
    centrado = [[v214_centrado(valor, p) for valor in fila]
                for fila in residuos]
    factores, fila_transformacion, columna_transformacion = (
        v214_smith_completa(centrado))
    rango = len(factores)
    diagonal_smith = v214_diagonal(factores, filas, columnas)
    reconstruccion = v214_multiplicar(
        v214_multiplicar(fila_transformacion, centrado),
        columna_transformacion)
    indice = 1
    for factor in factores:
        indice *= factor
    rango_mod_p = v211_rango_mod(residuos, p)
    obstruccion = not v211_preimagen_entera(
        centrado, [0] * (filas - 1) + [1])
    return {
        "p": p,
        "filas": filas,
        "columnas": columnas,
        "jacobiano": [list(fila) for fila in residuos],
        "jacobiano_centrado": [list(fila) for fila in centrado],
        "factores_invariantes": list(factores),
        "diagonal_smith": diagonal_smith,
        "rango_entero": rango,
        "rango_mod_p": rango_mod_p,
        "dof_continuos": columnas - rango,
        "dof_mod_p": columnas - rango_mod_p,
        "indice_latticola": indice,
        "estructura": v211_estructura(factores),
        "reconstruccion_exacta": bool(reconstruccion == diagonal_smith),
        "saturado": all(factor <= 1 for factor in factores),
        "imagen_completa": rango == filas,
        "obstruccion_entera": obstruccion,
        "resonancias": v214_resonancias_externas(centrado, factores,
                                                columnas),
        "primos_resonantes": v214_primos_resonantes(factores),
        "clasificacion": v214_clasificar(filas, columnas, rango, indice,
                                         obstruccion),
        "verificado": True,
    }


def v214_auditar_documento(documento):
    p = documento.get("p", V214_P_EXTERNO)
    if "jacobiano" in documento:
        matriz = documento["jacobiano"]
        fuente = "matriz_directa"
        satisfechas = None
        testigo = None
    else:
        testigo = documento.get("testigo", documento.get("wtns"))
        matriz = v214_linearizar(p, documento["A"], documento["B"],
                                 documento["C"], testigo)
        residuos = v214_residuos_r1cs(p, documento["A"], documento["B"],
                                      documento["C"], testigo)
        fuente = "r1cs_linealizado"
        satisfechas = all(residuo == 0 for residuo in residuos)
    resultado = v214_veredicto(p, matriz)
    resultado["fuente"] = fuente
    resultado["restricciones_satisfechas"] = satisfechas
    resultado["testigo"] = testigo
    resultado["nombre"] = documento.get("nombre")
    resultado["sha256"] = sha256_canonico(resultado)
    return resultado


def v214_teoria_auditoria_externa():
    directo = v214_auditar_documento(V214_EJEMPLO_DIRECTO)
    cuadratico = v214_auditar_documento(V214_EJEMPLO_R1CS)
    esperado = [[2, 1, -1], [1, 0, 0]]
    linealizado = v214_linearizar(
        V214_EJEMPLO_R1CS["p"], V214_EJEMPLO_R1CS["A"],
        V214_EJEMPLO_R1CS["B"], V214_EJEMPLO_R1CS["C"],
        V214_EJEMPLO_R1CS["testigo"])
    leyes = {
        "directo_torsion": directo["clasificacion"] == "resonante_torsion",
        "directo_indice_15": directo["indice_latticola"] == 15,
        "directo_resonante_3_y_5": directo["primos_resonantes"] == [3, 5],
        "cuadratico_satisface": cuadratico[
            "restricciones_satisfechas"] is True,
        "cuadratico_linealizado": (
            [[v214_centrado(valor, V214_EJEMPLO_R1CS["p"])
              for valor in fila] for fila in linealizado]
            == cuadratico["jacobiano_centrado"]),
        "cuadratico_coincide_manual": (
            [[v214_centrado(valor, V214_EJEMPLO_R1CS["p"])
              for valor in fila] for fila in esperado]
            == cuadratico["jacobiano_centrado"]),
        "cuadratico_subrestringido": (
            cuadratico["clasificacion"] == "subrestringido"),
        "sellos_recomputan": (
            directo["sha256"] == sha256_canonico(directo)
            and cuadratico["sha256"] == sha256_canonico(cuadratico)),
    }
    return {
        "metodo": "auditoria_r1cs_externa",
        "campo": "int",
        "p": V214_P_EXTERNO,
        "ejemplos": [directo, cuadratico],
        "leyes": leyes,
        "verificado": True,
    }


def v214_verificar_auditoria_externa(bloque, fallos):
    etiqueta = "auditoria_externa"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v214_teoria_auditoria_externa()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    if not all(bloque["leyes"].values()):
        fallos.append("%s: alguna ley no se cumple" % etiqueta)
    for ejemplo in bloque["ejemplos"]:
        if ejemplo["sha256"] != sha256_canonico(ejemplo):
            fallos.append("%s/%s: sello roto"
                          % (etiqueta, ejemplo["nombre"]))
        if not ejemplo["reconstruccion_exacta"]:
            fallos.append("%s/%s: U J V no es diagonal"
                          % (etiqueta, ejemplo["nombre"]))
    directo, cuadratico = bloque["ejemplos"]
    if directo["clasificacion"] != "resonante_torsion":
        fallos.append("%s: el ejemplo directo deberia resonar" % etiqueta)
    if cuadratico["clasificacion"] != "subrestringido":
        fallos.append("%s: el ejemplo cuadratico deberia ser laxo"
                      % etiqueta)


V214_ESQUEMA_ESTADO = "auditoria-circuitos-fp/recibo-v215"
V214_CADENA_INICIAL = "0" * 64
V214_HITOS = (
    ("H_ZK_81", "Forma normal de Smith rectangular del jacobiano R1CS",
     "81", "r1cs_smith"),
    ("H_ZK_82", "Quemado de Dhar y dualidad de Tutte",
     "82", "sandpile_dhar"),
    ("H_ZK_83", "Auditor externo de R1CS con jacobiano entero",
     "83", "auditoria_externa"),
    ("H_ZK_84", "Estado progresivo compacto y guardia documental",
     "84", "estado_progresivo"),
    ("H_ZK_85", "Espectro 2-adico y exponente del hipercubo",
     "85", "hipercubo_sandpile"),
)


def v214_sha_estado(obj):
    base = {k: v for k, v in obj.items() if k != "hash"}
    return hashlib.sha256(
        json_canonico(base).encode("utf-8")).hexdigest()


def v214_cuerpo_estado(indice, hito, titulo, seccion, clave, previo):
    return {
        "indice": indice,
        "hito": hito,
        "titulo": titulo,
        "seccion": seccion,
        "clave_recibo": clave,
        "hash_previo": previo,
    }


def v214_teoria_estado_progresivo():
    previo = V214_CADENA_INICIAL
    entradas = []
    for indice, (hito, titulo, seccion, clave) in enumerate(V214_HITOS, 1):
        cuerpo = v214_cuerpo_estado(indice, hito, titulo, seccion, clave,
                                    previo)
        digest = v214_sha_estado(cuerpo)
        entradas.append(dict(cuerpo, hash=digest))
        previo = digest
    return {
        "version": "2.15.0",
        "esquema": V214_ESQUEMA_ESTADO,
        "cadena": "sha256",
        "total": len(entradas),
        "hitos": entradas,
        "raiz": previo,
        "verificado": True,
    }


def v214_verificar_estado_progresivo(bloque, fallos):
    etiqueta = "estado_progresivo"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v214_teoria_estado_progresivo()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    if bloque["version"] != "2.15.0":
        fallos.append("%s: version distinta" % etiqueta)
    if bloque["esquema"] != V214_ESQUEMA_ESTADO:
        fallos.append("%s: esquema distinto" % etiqueta)
    previo = V214_CADENA_INICIAL
    for indice, entrada in enumerate(bloque["hitos"], 1):
        if entrada["hash_previo"] != previo:
            fallos.append("%s: cadena rota en %d" % (etiqueta, indice))
        if entrada["hash"] != v214_sha_estado(
                {k: v for k, v in entrada.items() if k != "hash"}):
            fallos.append("%s: sellado roto en %d" % (etiqueta, indice))
        previo = entrada["hash"]
    if bloque["raiz"] != previo:
        fallos.append("%s: la raiz no cierra la cadena" % etiqueta)


# ---------------------------------------------------------------------------
# v2.15.0: H_ZK_85 (espectro 2-adico y exponente del hipercubo).
# ---------------------------------------------------------------------------

V215_BITS_LOCAL = 64
V215_PRIMOS_IMPARES = (3, 5, 7)
V215_D_MAX_EXPONENTE = 7
V215_D_MAX_ESPECTRO = 8
V215_D_MAX_CONTRASTE = 5
V215_D_PREDICCIONES = (9, 10, 11, 12)


def v215_valoracion(x, p):
    if x == 0:
        return 0
    if p == 2:
        return (x & -x).bit_length() - 1
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def v215_aristas_hipercubo(d):
    aristas = []
    for vertice in range(1 << d):
        for i in range(d):
            vecino = vertice | (1 << i)
            if vecino != vertice:
                aristas.append((vertice, vecino))
    return tuple(aristas)


def v215_matriz_y_base(d):
    n = 1 << d
    matriz = [[0] * n for _ in range(n)]
    for S in range(n):
        matriz[S][S] = 2 * bin(S).count("1")
        for i in range(d):
            if not (S >> i) & 1:
                matriz[S | (1 << i)][S] = 1
    return matriz


def v215_valoraciones_locales(matriz, p, bits=V215_BITS_LOCAL):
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
                v = v215_valoracion(x, p)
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


def v215_espectro_2_adico(d):
    cuentas = {}
    for valor in v215_valoraciones_locales(v215_matriz_y_base(d), 2):
        cuentas[valor] = cuentas.get(valor, 0) + 1
    return cuentas


def v215_primos_hasta(d):
    return [p for p in range(2, d + 1) if es_primo(p)]


def v215_ley_dos_adic(d):
    mejor = 0
    for x in range(1, d):
        candidato = x + v215_valoracion(x, 2)
        if candidato > mejor:
            mejor = candidato
    return max(mejor, d - 1 + v215_valoracion(d, 2))


def v215_factor_impar(d):
    producto = 1
    for p in v215_primos_hasta(d):
        if p == 2:
            continue
        potencia = p
        while potencia * p <= d:
            potencia *= p
        producto *= potencia
    return producto


def v215_exponente_predicho(d):
    return (1 << v215_ley_dos_adic(d)) * v215_factor_impar(d)


def v215_arboles_hipercubo(d):
    producto = 1 << (2 ** d - d - 1)
    for j in range(1, d + 1):
        producto *= j ** v215_binomial(d, j)
    return producto


def v215_binomial(n, k):
    if k < 0 or k > n:
        return 0
    resultado = 1
    for i in range(k):
        resultado = resultado * (n - i) // (i + 1)
    return resultado


def v215_exponente_medido(d):
    matriz = v215_matriz_y_base(d)
    exponente = 1
    for p in (2,) + V215_PRIMOS_IMPARES:
        valores = v215_valoraciones_locales(matriz, p)
        if not valores:
            continue
        exponente *= p ** max(valores)
    return exponente


def v215_informe_exponente(d):
    medido = v215_exponente_medido(d)
    predicho = v215_exponente_predicho(d)
    return {
        "d": d,
        "vertices": 1 << d,
        "exponente_medido": medido,
        "exponente_predicho": predicho,
        "v2_medido": v215_valoracion(medido, 2),
        "v2_predicho": v215_ley_dos_adic(d),
        "parte_impar_medida": medido >> v215_valoracion(medido, 2),
        "parte_impar_predicha": v215_factor_impar(d),
        "coincide": bool(medido == predicho),
    }


def v215_informe_espectro(d):
    espectro = v215_espectro_2_adico(d)
    maximo = max(espectro) if espectro else 0
    return {
        "d": d,
        "factores_ciclicos": (1 << d) - 1,
        "pares_no_triviales": sum(cuenta for valor, cuenta
                                  in espectro.items() if valor > 0),
        "espectro": [[valor, espectro[valor]] for valor in sorted(espectro)],
        "maximo_v2": maximo,
        "v2_formula": v215_ley_dos_adic(d),
        "coincide": bool(maximo == v215_ley_dos_adic(d)),
    }


def v215_informe_contraste(d):
    reducido = v211_laplaciano_reducido(1 << d, v215_aristas_hipercubo(d))
    factores = [int(factor) for factor in v211_smith(reducido)[0]]
    cuentas = {}
    for factor in factores:
        valor = v215_valoracion(factor, 2)
        cuentas[valor] = cuentas.get(valor, 0) + 1
    orden = 1
    for factor in factores:
        orden *= factor
    espectro_base = v215_espectro_2_adico(d)
    return {
        "d": d,
        "factores_invariantes": factores,
        "orden": orden,
        "orden_formula": v215_arboles_hipercubo(d),
        "exponente": v212_exponente(factores),
        "espectro_smith": [[valor, cuentas[valor]]
                           for valor in sorted(cuentas)],
        "espectro_base": [[valor, espectro_base[valor]]
                          for valor in sorted(espectro_base)],
        "coincide": bool(orden == v215_arboles_hipercubo(d)
                         and cuentas == espectro_base),
    }


def v215_prediccion(d):
    return {
        "d": d,
        "vertices": 1 << d,
        "v2": v215_ley_dos_adic(d),
        "parte_impar": v215_factor_impar(d),
        "exponente": v215_exponente_predicho(d),
        "medido": False,
    }


def v215_teoria_hipercubo_sandpile():
    exponentes = [v215_informe_exponente(d)
                  for d in range(2, V215_D_MAX_EXPONENTE + 1)]
    espectros = [v215_informe_espectro(d)
                 for d in range(2, V215_D_MAX_ESPECTRO + 1)]
    contrastes = [v215_informe_contraste(d)
                  for d in range(2, V215_D_MAX_CONTRASTE + 1)]
    predicciones = [v215_prediccion(d) for d in V215_D_PREDICCIONES]
    leyes = {
        "exponente_coincide": all(inf["coincide"] for inf in exponentes),
        "parte_impar_coincide": all(
            inf["parte_impar_medida"] == inf["parte_impar_predicha"]
            for inf in exponentes),
        "v2_coincide": all(inf["v2_medido"] == inf["v2_predicho"]
                           for inf in exponentes),
        "espectro_cuadra_formula": all(inf["coincide"] for inf in espectros),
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
    return {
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


def v215_verificar_hipercubo_sandpile(bloque, fallos):
    etiqueta = "hipercubo_sandpile"
    if not isinstance(bloque, dict):
        fallos.append("%s: bloque ausente" % etiqueta)
        return
    esperado = v215_teoria_hipercubo_sandpile()
    if bloque != esperado:
        for clave in sorted(set(esperado) | set(bloque)):
            if bloque.get(clave) != esperado.get(clave):
                fallos.append("%s: %s no recomputa" % (etiqueta, clave))
        return
    if not all(bloque["leyes"].values()):
        fallos.append("%s: alguna ley no se cumple" % etiqueta)
    for informe in bloque["exponentes"]:
        if informe["exponente_medido"] != informe["exponente_predicho"]:
            fallos.append("%s/d=%d: el exponente medido no sigue la ley"
                          % (etiqueta, informe["d"]))
    for informe in bloque["espectro_v2"]:
        cuentas = dict((par[0], par[1]) for par in informe["espectro"])
        if sum(cuentas.values()) != informe["factores_ciclicos"]:
            fallos.append("%s/d=%d: el espectro no cubre los factores"
                          % (etiqueta, informe["d"]))
        if informe["pares_no_triviales"] != 2 ** (informe["d"] - 1) - 1:
            fallos.append("%s/d=%d: los pares no valen 2^(d-1)-1"
                          % (etiqueta, informe["d"]))
    for contraste in bloque["contraste_smith"]:
        orden = 1
        for factor in contraste["factores_invariantes"]:
            orden *= factor
        if orden != contraste["orden"]:
            fallos.append("%s/d=%d: el producto de factores no es el orden"
                          % (etiqueta, contraste["d"]))
        if contraste["espectro_smith"] != contraste["espectro_base"]:
            fallos.append("%s/d=%d: la SNF entera no coincide con la base"
                          % (etiqueta, contraste["d"]))
    for prediccion in bloque["predicciones"]:
        if prediccion["exponente"] != (
                (1 << prediccion["v2"]) * prediccion["parte_impar"]):
            fallos.append("%s/d=%d: la prediccion no factoriza"
                          % (etiqueta, prediccion["d"]))


if __name__ == "__main__":
    sys.exit(main(sys.argv))
'''

if not TEXTO_VERIFICADOR_CIRCUITO.endswith("\n"):
    TEXTO_VERIFICADOR_CIRCUITO += "\n"
