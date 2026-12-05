"""Polinomios multivariados exactos sobre F_p y bases de Groebner.

Un monomio es una tupla de exponentes. El orden es lexicografico puro con la
primera coordenada como la mas significativa (``x0 > x1 > ...``). Un
polinomio es un diccionario ``{monomio: coeficiente}`` con coeficientes en
``[1, p-1]``; el cero es ``{}``. No se usa ``float`` en ningun punto.
"""

from .aritmetica import inv_mod


class PresupuestoAgotado(Exception):
    """Se agoto el numero deterministico de pasos de Buchberger."""


def clave_lex(monomio):
    """Clave del orden lexicografico puro (``x0 > x1 > ...``)."""
    return monomio


def clave_grlex(monomio):
    """Clave del orden graduado lexicografico ``grlex``.

    Compara primero el grado total y despues el orden lexicografico. Es un
    orden compatible con el grado, imprescindible para que los monomios
    estandar de grado acotado cuenten la funcion de Hilbert afin.
    """
    return (sum(monomio), monomio)


def _clave_orden(orden):
    if orden == "lex":
        return clave_lex
    if orden == "grlex":
        return clave_grlex
    raise ValueError("orden monomial desconocido: %r" % (orden,))


def normalizar(f, p):
    g = {}
    for monomio, coef in f.items():
        coef %= p
        if coef:
            g[monomio] = coef
    return g


def constante(c, n, p):
    c %= p
    if not c:
        return {}
    return {(0,) * n: c}


def variable(i, n):
    exponentes = [0] * n
    exponentes[i] = 1
    return {tuple(exponentes): 1}


def sumar(f, g, p):
    h = dict(f)
    for monomio, coef in g.items():
        h[monomio] = (h.get(monomio, 0) + coef) % p
        if not h[monomio]:
            del h[monomio]
    return h


def restar(f, g, p):
    h = dict(f)
    for monomio, coef in g.items():
        h[monomio] = (h.get(monomio, 0) - coef) % p
        if not h[monomio]:
            del h[monomio]
    return h


def escala(f, c, p):
    c %= p
    if not c:
        return {}
    return {m: (v * c) % p for m, v in f.items()}


def multiplicar(f, g, p):
    if not f or not g:
        return {}
    h = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            h[m] = (h.get(m, 0) + c1 * c2) % p
    return {m: c for m, c in h.items() if c}


def termino_principal(f, orden="lex"):
    if not f:
        raise ValueError("el polinomio cero no tiene termino principal")
    monomio = max(f, key=_clave_orden(orden))
    return monomio, f[monomio]


def monico(f, p, orden="lex"):
    if not f:
        return {}
    _, coef = termino_principal(f, orden)
    return escala(f, inv_mod(coef, p), p)


def divisible(a, b):
    return all(x >= y for x, y in zip(a, b))


def cociente_monomios(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dividir(f, divisores, p, orden="lex"):
    """Division multivariada. Devuelve ``(cocientes, resto)``."""
    f = normalizar(f, p)
    G = [normalizar(g, p) for g in divisores]
    G = [g for g in G if g]
    dimensiones = {len(m) for m in f}
    for g in G:
        dimensiones.update(len(m) for m in g)
    if len(dimensiones) > 1:
        raise ValueError("dimensiones incompatibles en la division")
    cocientes = [{} for _ in G]
    resto = {}
    while f:
        lm, lc = termino_principal(f, orden)
        encontrado = False
        for i, g in enumerate(G):
            gm, gc = termino_principal(g, orden)
            if divisible(lm, gm):
                exponente = cociente_monomios(lm, gm)
                coeficiente = (lc * inv_mod(gc, p)) % p
                termino = {exponente: coeficiente}
                cocientes[i] = sumar(cocientes[i], termino, p)
                f = restar(f, multiplicar(termino, g, p), p)
                encontrado = True
                break
        if not encontrado:
            resto[lm] = (resto.get(lm, 0) + lc) % p
            if not resto[lm]:
                del resto[lm]
            del f[lm]
    return cocientes, resto


def s_polinomio(f, g, p, orden="lex"):
    mf, cf = termino_principal(f, orden)
    mg, cg = termino_principal(g, orden)
    lcm = tuple(max(a, b) for a, b in zip(mf, mg))
    factor_f = {cociente_monomios(lcm, mf): inv_mod(cf, p)}
    factor_g = {cociente_monomios(lcm, mg): inv_mod(cg, p)}
    return restar(multiplicar(factor_f, f, p),
                  multiplicar(factor_g, g, p), p)


def _coprimos(a, b):
    return all(min(x, y) == 0 for x, y in zip(a, b))


def buchberger(generadores, p, max_pasos=20000, orden="lex"):
    """Base de Groebner reducida por el algoritmo de Buchberger."""
    G = [monico(g, p, orden) for g in generadores if g]
    # Elimina duplicados exactos manteniendo el orden de aparicion.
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
            raise PresupuestoAgotado(
                "Buchberger excedio %d pasos" % max_pasos)
        mi = termino_principal(G[i], orden)[0]
        mj = termino_principal(G[j], orden)[0]
        if _coprimos(mi, mj):
            continue
        s = s_polinomio(G[i], G[j], p, orden)
        _, resto = dividir(s, G, p, orden)
        if resto:
            resto = monico(resto, p, orden)
            G.append(resto)
            for k in range(len(G) - 1):
                pares.append((k, len(G) - 1))
    return reducida(G, p, orden)


def reducida(G, p, orden="lex"):
    """Minimiza y reduce una base hasta obtener la base reducida."""
    G = [monico(g, p, orden) for g in G if g]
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
        LMs = [termino_principal(g, orden)[0] for g in G]
        conservar = []
        for i, g in enumerate(G):
            redundante = False
            for j, h in enumerate(G):
                if i == j:
                    continue
                if divisible(LMs[i], LMs[j]):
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
            _, resto = dividir(g, otros, p, orden)
            resto = monico(resto, p, orden)
            if resto != g:
                cambio = True
            if resto:
                nuevos.append(resto)
        G = nuevos
        if not cambio:
            break
    return sorted(G, key=lambda g: _clave_orden(orden)(termino_principal(g, orden)[0]))


def _dimension_generadores(generadores):
    for f in generadores:
        if f:
            return len(next(iter(f)))
    return 0


def _fila_escala(fila, c, p):
    c %= p
    if not c:
        return [{} for _ in fila]
    return [escala(h, c, p) for h in fila]


def _fila_restar(a, b, p):
    return [restar(x, y, p) for x, y in zip(a, b)]


def _fila_multiplicar(fila, factor, p):
    return [multiplicar(h, factor, p) for h in fila]


def buchberger_con_filas(generadores, p, max_pasos=20000):
    """Buchberger que conserva la representacion de cada elemento.

    Devuelve ``(G, filas)`` con ``G[j] = sum_i filas[j][i] * f_i``. Los
    generadores nulos se conservan como indices vacios para que las filas
    mantengan correspondencia 1 a 1 con la lista de entrada. La reduccion de
    colas tambien arrastra las filas, de modo que el cofactor de un ``1`` que
    aparece al final sigue siendo exacto.
    """
    m = len(generadores)
    n = _dimension_generadores(generadores)
    entradas = []
    for i, f in enumerate(generadores):
        f = normalizar(f, p)
        if not f:
            continue
        lm, lc = termino_principal(f)
        inverso = inv_mod(lc, p)
        g = escala(f, inverso, p)
        fila = [{} for _ in range(m)]
        fila[i] = constante(inverso, n, p)
        entradas.append((g, fila))
    vistos = set()
    unicos = []
    for g, fila in entradas:
        clave = tuple(sorted(g.items()))
        if clave not in vistos:
            vistos.add(clave)
            unicos.append((g, fila))
    entradas = unicos
    pares = [(i, j) for j in range(len(entradas)) for i in range(j)]
    pasos = 0
    while pares:
        i, j = pares.pop(0)
        pasos += 1
        if pasos > max_pasos:
            raise PresupuestoAgotado(
                "Buchberger excedio %d pasos" % max_pasos)
        gi, fi = entradas[i]
        gj, fj = entradas[j]
        mi = termino_principal(gi)[0]
        mj = termino_principal(gj)[0]
        if _coprimos(mi, mj):
            continue
        s = s_polinomio(gi, gj, p)
        lcm = tuple(max(a, b) for a, b in zip(mi, mj))
        factor_i = {cociente_monomios(lcm, mi): inv_mod(
            termino_principal(gi)[1], p)}
        factor_j = {cociente_monomios(lcm, mj): inv_mod(
            termino_principal(gj)[1], p)}
        fila_s = _fila_restar(
            _fila_multiplicar(fi, factor_i, p),
            _fila_multiplicar(fj, factor_j, p), p)
        G = [g for g, _ in entradas]
        cocientes, resto = dividir(s, G, p)
        if resto:
            fila_resto = fila_s
            for k, cociente in enumerate(cocientes):
                if cociente:
                    fila_resto = _fila_restar(
                        fila_resto,
                        _fila_multiplicar(entradas[k][1], cociente, p), p)
            inverso = inv_mod(termino_principal(resto)[1], p)
            resto = escala(resto, inverso, p)
            fila_resto = _fila_escala(fila_resto, inverso, p)
            entradas.append((resto, fila_resto))
            for k in range(len(entradas) - 1):
                pares.append((k, len(entradas) - 1))
    return reducida_con_filas(entradas, p)


def reducida_con_filas(entradas, p):
    """Version de ``reducida`` que arrastra las filas de representacion."""
    monicas = []
    for g, fila in entradas:
        if not g:
            continue
        inverso = inv_mod(termino_principal(g)[1], p)
        monicas.append((escala(g, inverso, p),
                        _fila_escala(fila, inverso, p)))
    vistos = set()
    unicos = []
    for g, fila in monicas:
        clave = tuple(sorted(g.items()))
        if clave not in vistos:
            vistos.add(clave)
            unicos.append((g, fila))
    entradas = unicos
    while True:
        if not entradas:
            return [], []
        LMs = [termino_principal(g)[0] for g, _ in entradas]
        conservar = []
        for i, (g, fila) in enumerate(entradas):
            redundante = False
            for j in range(len(entradas)):
                if i == j:
                    continue
                if divisible(LMs[i], LMs[j]):
                    if LMs[i] != LMs[j] or j < i:
                        redundante = True
                        break
            if not redundante:
                conservar.append((g, fila))
        if len(conservar) != len(entradas):
            entradas = conservar
            continue
        nuevos = []
        cambio = False
        for i, (g, fila) in enumerate(entradas):
            otros = [h for k, (h, _) in enumerate(entradas) if k != i]
            otras_filas = [r for k, (_, r) in enumerate(entradas) if k != i]
            cocientes, resto = dividir(g, otros, p)
            fila_resto = fila
            for k, cociente in enumerate(cocientes):
                if cociente:
                    fila_resto = _fila_restar(
                        fila_resto,
                        _fila_multiplicar(otras_filas[k], cociente, p), p)
            if resto:
                inverso = inv_mod(termino_principal(resto)[1], p)
                resto = escala(resto, inverso, p)
                fila_resto = _fila_escala(fila_resto, inverso, p)
            if resto != g:
                cambio = True
            if resto:
                nuevos.append((resto, fila_resto))
        entradas = nuevos
        if not cambio:
            break
    entradas = sorted(entradas, key=lambda par: termino_principal(par[0]))
    return [g for g, _ in entradas], [fila for _, fila in entradas]


def es_groebner(G, p, orden="lex"):
    G = [g for g in G if g]
    for i in range(len(G)):
        for j in range(i):
            s = s_polinomio(G[i], G[j], p, orden)
            _, resto = dividir(s, G, p, orden)
            if resto:
                return False
    return True


def es_reducida(G, p, orden="lex"):
    G = [g for g in G if g]
    for g in G:
        if monico(g, p, orden) != g:
            return False
    for i, g in enumerate(G):
        for j, h in enumerate(G):
            if i == j:
                continue
            lm_h = termino_principal(h, orden)[0]
            for monomio in g:
                if divisible(monomio, lm_h):
                    return False
    return True


def solucion_maximal(G, k, p):
    """Si ``G = [x_i - a_i]`` devuelve ``[a_i]``; si no, ``None``."""
    if len(G) != k:
        return None
    solucion = [None] * k
    cero = (0,) * k
    for g in G:
        lm, lc = termino_principal(g)
        if lc != 1 or sum(lm) != 1:
            return None
        i = lm.index(1)
        if solucion[i] is not None:
            return None
        for monomio in g:
            if monomio != lm and monomio != cero:
                return None
        solucion[i] = (-g.get(cero, 0)) % p
    if any(x is None for x in solucion):
        return None
    return solucion


def _cota_exponentes(G, k):
    cotas = [None] * k
    for g in G:
        lm = termino_principal(g)[0]
        soporte = [i for i, e in enumerate(lm) if e]
        if len(soporte) == 1:
            i = soporte[0]
            if cotas[i] is None or lm[i] < cotas[i]:
                cotas[i] = lm[i]
    return cotas


def dimension_cociente(G, k, p, limite=200000):
    """Cuenta monomios estandar de F_p[x]/I para un ideal cero-dimensional."""
    if not G:
        return None
    cotas = _cota_exponentes(G, k)
    if any(c is None for c in cotas):
        return None
    total = 1
    for c in cotas:
        total *= c
    if total > limite:
        return None
    LMs = [termino_principal(g)[0] for g in G]
    dimension = 0
    for exponentes in _producto_rango(cotas):
        if not any(divisible(exponentes, lm) for lm in LMs):
            dimension += 1
    return dimension


def _producto_rango(cotas):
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


def univariada(f, var, n):
    """Convierte ``f`` en coeficientes ascendentes si solo usa ``var``."""
    coeficientes = {}
    for monomio, coef in f.items():
        for j, exponente in enumerate(monomio):
            if j != var and exponente:
                return None
        coeficientes[monomio[var]] = coef
    if not coeficientes:
        return []
    grado = max(coeficientes)
    return [coeficientes.get(i, 0) for i in range(grado + 1)]


def desde_univariada(coeficientes, var, n, p):
    f = {}
    for i, coef in enumerate(coeficientes):
        coef %= p
        if coef:
            monomio = [0] * n
            monomio[var] = i
            f[tuple(monomio)] = coef
    return f


def _recortar(coeficientes, p):
    coefs = [c % p for c in coeficientes]
    while coefs and coefs[-1] == 0:
        coefs.pop()
    return coefs


def grado_univariado(coeficientes):
    return len(_recortar(coeficientes, 2)) - 1


def evaluar_univariado(coeficientes, x, p):
    acc = 0
    for c in reversed(coeficientes):
        acc = (acc * x + c) % p
    return acc


def multiplicar_univariado(a, b, p):
    if not a or not b:
        return []
    resultado = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            resultado[i + j] = (resultado[i + j] + x * y) % p
    return _recortar(resultado, p)


def dividir_univariado(a, b, p):
    a = _recortar(a, p)
    b = _recortar(b, p)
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
    return _recortar(cociente, p), _recortar(resto, p)


def gcd_univariado(a, b, p):
    a = _recortar(a, p)
    b = _recortar(b, p)
    while b:
        _, resto = dividir_univariado(a, b, p)
        a, b = b, resto
    if not a:
        return []
    inverso = inv_mod(a[-1], p)
    return [(c * inverso) % p for c in a]


def potencia_modular_univariada(base, exponente, modulo, p):
    base = dividir_univariado(base, modulo, p)[1]
    resultado = [1]
    while exponente:
        if exponente & 1:
            resultado = dividir_univariado(
                multiplicar_univariado(resultado, base, p), modulo, p)[1]
        base = dividir_univariado(
            multiplicar_univariado(base, base, p), modulo, p)[1]
        exponente >>= 1
    return resultado


def gcd_con_xp_x(g, p):
    """``gcd(g, x^p - x)`` sobre F_p, sin construir x^p - x."""
    g = _recortar(g, p)
    if len(g) <= 1:
        return g
    xp = potencia_modular_univariada([0, 1], p, g, p)
    diferencia = xp[:]
    if len(diferencia) < 2:
        diferencia += [0] * (2 - len(diferencia))
    diferencia[0] = (diferencia[0] - 0) % p
    diferencia[1] = (diferencia[1] - 1) % p
    return gcd_univariado(g, diferencia, p)


def raiz_cuadrada_mod(a, p):
    """Raiz cuadrada modular determinista por Tonelli-Shanks."""
    a %= p
    if a == 0:
        return 0
    if p == 2:
        return a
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
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def _raices_que_division(g, p):
    """Extrae raices de un polinomio que ya divide a x^p - x."""
    g = _recortar(g, p)
    grado = len(g) - 1
    if grado <= 0:
        return []
    if grado == 1:
        return [(-g[0] * inv_mod(g[1], p)) % p]
    if grado == 2:
        a, b, c = g[2], g[1], g[0]
        discriminante = (b * b - 4 * a * c) % p
        raiz = raiz_cuadrada_mod(discriminante, p)
        if raiz is None:
            return []
        inverso = inv_mod(2 * a, p)
        r1 = ((-b + raiz) * inverso) % p
        r2 = ((-b - raiz) * inverso) % p
        return sorted({r1, r2})
    for a in range(p):
        menos_a = (-a) % p
        if evaluar_univariado(g, menos_a, p) == 0:
            cociente, resto = dividir_univariado(g, [a % p, 1], p)
            if not resto:
                return sorted(set(_raices_que_division(cociente, p) + [menos_a]))
        t = potencia_modular_univariada([a % p, 1], (p - 1) // 2, g, p)
        if len(t) < 1:
            t = [0]
        t[0] = (t[0] - 1) % p
        t = _recortar(t, p)
        d = gcd_univariado(g, t, p)
        grado_d = len(d) - 1
        if 0 < grado_d < grado:
            cociente, resto = dividir_univariado(g, d, p)
            if not resto:
                return sorted(set(_raices_que_division(d, p)
                                  + _raices_que_division(cociente, p)))
    return [x for x in range(p) if evaluar_univariado(g, x, p) == 0]


def raices_fp(g, p):
    """Raices distintas en F_p de un polinomio univariado."""
    g = _recortar(g, p)
    if len(g) <= 1:
        return []
    h = gcd_con_xp_x(g, p)
    return _raices_que_division(h, p)
