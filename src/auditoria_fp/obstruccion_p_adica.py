"""Obstrucciones y ramificaciones p-adicas en jacobiano singular (H_ZK_9).

El punto de partida es una solucion ``w0`` de un sistema ``F`` modulo ``p``
cuyo jacobiano ``J = dF(w0)`` es singular. Sobre esa base se estudian dos
niveles:

* ``Z/p^2 Z``: los levantamientos tienen la forma ``w = w0 + p u``. La
  expansion de Taylor da ``F(w) = F(w0) + p J u (mod p^2)``. Escribiendo
  ``c = F(w0) / p (mod p)``, el levantamiento existe si y solo si
  ``J u = -c`` es compatible. Si no lo es, se exhibe un testigo dual
  ``lambda`` con ``lambda^T J = 0`` y ``lambda^T c != 0``; entonces
  ``lambda^T (J u + c) = lambda^T c`` nunca se anula y no hay
  levantamiento (``obstruccion_lineal_p2``). Si es compatible, se devuelve
  una solucion particular y una base del nucleo de ``J``.

* ``Z/p^3 Z``: para cada levantamiento ``w1 = w0 + p u`` se busca
  ``w = w1 + p^2 v``. La condicion es lineal en ``v``:
  ``J v = -F(w1) / p^2 (mod p)``. El conjunto de parametros ``u`` que
  admiten ``v`` es la ramificacion proyectada. En el caso cuadratico
  canonico ``x^2 - p^2 a`` la condicion se reduce a ``u^2 = a``: hay dos
  ramas si ``a`` es residuo cuadratico no nulo, una si ``a = 0`` y ninguna
  si no es residuo.

Todas las operaciones son enteras. La enumeracion de parametros esta
acotada de forma determinista; si se supera el limite se emite
``presupuesto_agotado`` en lugar de un resultado inventado.
"""

from .aritmetica import es_primo
from .hensel_mv import evaluar_sistema, jacobiano_sistema
from .polinomios import (_recortar as recortar_univariado, gcd_univariado,
                         multiplicar_univariado, raices_fp)

LIMITE_RAMIFICACION = 20000


def _rref(A, p):
    """Forma escalonada reducida sobre ``F_p``; devuelve ``(R, pivotes)``."""
    R = [[x % p for x in fila] for fila in A]
    m = len(R)
    n = len(R[0]) if m else 0
    pivotes = []
    fila = 0
    for col in range(n):
        pivote = None
        for i in range(fila, m):
            if R[i][col]:
                pivote = i
                break
        if pivote is None:
            continue
        R[fila], R[pivote] = R[pivote], R[fila]
        inverso = _inverso(R[fila][col], p)
        R[fila] = [(x * inverso) % p for x in R[fila]]
        for i in range(m):
            if i != fila and R[i][col]:
                factor = R[i][col]
                R[i] = [(x - factor * y) % p
                        for x, y in zip(R[i], R[fila])]
        pivotes.append(col)
        fila += 1
        if fila == m:
            break
    return R, pivotes


def _inverso(a, p):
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


def _nucleo(A, p):
    """Base del nucleo de ``A`` sobre ``F_p``."""
    if not A:
        return []
    R, pivotes = _rref(A, p)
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


def resolver_rectangular(A, b, p):
    """Resuelve ``A x = b`` sobre ``F_p``.

    Devuelve ``(particular, base_nucleo)`` o ``None`` si es incompatible.
    """
    m = len(A)
    n = len(A[0]) if m else 0
    if len(b) != m:
        raise ValueError("dimensiones incompatibles")
    M = [[x % p for x in fila] + [b[i] % p] for i, fila in enumerate(A)]
    R, pivotes = _rref(M, p)
    if n in pivotes:
        return None
    x = [0] * n
    for i, col in enumerate(pivotes):
        x[col] = R[i][n]
    return x, _nucleo(A, p)


def _multiplo_de(valor, divisor):
    """Cociente exacto si ``valor`` es divisible por ``divisor``."""
    if valor % divisor:
        raise ValueError("el residuo no es divisible por p")
    return valor // divisor


def _c_mod_p(F, base, p):
    """Vector ``c = F(base) / p`` reducido modulo ``p``."""
    valores = evaluar_sistema(F, base, p * p)
    if any(valor % p for valor in valores):
        raise ValueError("la base no anula el sistema modulo p")
    return [(_multiplo_de(valor, p)) % p for valor in valores]


def _c_entero(F, base, p):
    """``F(base) / p`` como entero en ``[0, p^2)``.

    Se evalua modulo ``p^3`` para conservar el cociente modulo ``p^2``: el
    residuo es divisible por ``p`` porque la base anula el sistema modulo
    ``p``. El cociente se usa despues para el analisis en ``p^3``.
    """
    valores = evaluar_sistema(F, base, p ** 3)
    if any(valor % p for valor in valores):
        raise ValueError("la base no anula el sistema modulo p")
    return [_multiplo_de(valor, p) for valor in valores]


def _testigo_dual(J, c, p):
    """``lambda`` con ``lambda^T J = 0`` y ``lambda^T c != 0``, o ``None``."""
    m = len(J)
    if m == 0:
        return None
    transpuesta = [[J[i][j] for i in range(m)] for j in range(len(J[0]))]
    for lam in _nucleo(transpuesta, p):
        valor = sum(x * y for x, y in zip(lam, c)) % p
        if valor:
            return lam, valor
    return None


def _coeficientes_p2(f, base):
    """Coeficientes de ``p^2`` en ``f(base + p z)``, como polinomio en z."""
    n = len(base)
    q = {}
    for monomio, coef in f.items():
        for j in range(n):
            if monomio[j] >= 2:
                valor = coef * (monomio[j] * (monomio[j] - 1) // 2)
                for l in range(n):
                    exponente = monomio[l] - 2 if l == j else monomio[l]
                    valor *= base[l] ** exponente
                nueva = [0] * n
                nueva[j] = 2
                clave = tuple(nueva)
                q[clave] = q.get(clave, 0) + valor
            for k in range(j + 1, n):
                if monomio[j] and monomio[k]:
                    valor = coef * monomio[j] * monomio[k]
                    for l in range(n):
                        if l == j:
                            exponente = monomio[l] - 1
                        elif l == k:
                            exponente = monomio[l] - 1
                        else:
                            exponente = monomio[l]
                        valor *= base[l] ** exponente
                    nueva = [0] * n
                    nueva[j] = 1
                    nueva[k] = 1
                    clave = tuple(nueva)
                    q[clave] = q.get(clave, 0) + valor
    return {m: c for m, c in q.items() if c}


def _componer_univariada(q, particular, direccion, p):
    """Sustituye ``z_j = particular_j + direccion_j t`` en ``q``."""
    # Cada monomio de q se compone como producto de polinomios lineales.
    resultado = []
    for monomio, coef in q.items():
        factor = [coef % p]
        for j, exponente in enumerate(monomio):
            if exponente:
                lineal = [particular[j] % p, direccion[j] % p]
                for _ in range(exponente):
                    factor = multiplicar_univariado(factor, lineal, p)
        resultado = _sumar_univariada(resultado, factor, p)
    return recortar_univariado(resultado, p)


def _sumar_univariada(a, b, p):
    n = max(len(a), len(b))
    resultado = [0] * n
    for i in range(n):
        valor = 0
        if i < len(a):
            valor += a[i]
        if i < len(b):
            valor += b[i]
        resultado[i] = valor % p
    return resultado


def _e_componentes(c_entero, J, particular, direccion, p):
    """``((c + J u(t)) / p)_i`` como polinomios univariados en ``t``."""
    componentes = []
    for i in range(len(c_entero)):
        constante = c_entero[i] + sum(
            J[i][j] * particular[j] for j in range(len(particular)))
        if constante % p:
            raise ValueError("la condicion lineal no es divisible por p")
        coefs = [(_multiplo_de(constante, p)) % p]
        lineal = sum(J[i][j] * direccion[j]
                     for j in range(len(direccion)))
        escalado = _multiplo_de(lineal, p) % p
        coefs.append(escalado)
        componentes.append(recortar_univariado(coefs, p))
    return componentes


def _restriccion_proyectada(F, base, c_entero, J, particular, direccion, p):
    """Restriccion escalar cuadratica ``lambda^T (e + q)`` en ``t``."""
    m = len(F)
    e_componentes = _e_componentes(c_entero, J, particular, direccion, p)
    q_componentes = [
        _componer_univariada(_coeficientes_p2(F[i], base), particular,
                             direccion, p)
        for i in range(m)]
    restricciones = []
    for lam in _nucleo(
            [[J[i][j] for i in range(m)] for j in range(len(J[0]))], p):
        polinomio = []
        for i in range(m):
            if not lam[i]:
                continue
            combinado = _sumar_univariada(
                e_componentes[i], q_componentes[i], p)
            combinado = [(coef * lam[i]) % p for coef in combinado]
            polinomio = _sumar_univariada(polinomio, combinado, p)
        restricciones.append(recortar_univariado(polinomio, p))
    return restricciones


def _grado(polinomio, p):
    return len(recortar_univariado(polinomio, p)) - 1


def _ramas_lineales(F, p, base, J, c_entero, particular, direccion):
    """Candidatos ``t`` por la restriccion cuadratica proyectada."""
    restricciones = _restriccion_proyectada(
        F, base, c_entero, J, particular, direccion, p)
    no_nulas = [r for r in restricciones if recortar_univariado(r, p)]
    if not no_nulas:
        return list(range(p)), None
    if any(len(recortar_univariado(r, p)) == 1 for r in no_nulas):
        return [], None
    g = no_nulas[0]
    for r in no_nulas[1:]:
        g = gcd_univariado(g, r, p)
    g = recortar_univariado(g, p)
    if not g:
        return list(range(p)), None
    return raices_fp(g, p), g


def _ramas_por_enumeracion(p, particular, base_nucleo):
    """Todos los parametros libres ``t`` y su levantamiento ``u`` en ``p``."""
    candidatos = []
    for t in _producto(range(p), len(base_nucleo)):
        u = [(particular[j]
              + sum(t[k] * base_nucleo[k][j] for k in range(len(t)))) % p
             for j in range(len(particular))]
        candidatos.append((list(t), u))
    return candidatos


def _producto(valores, repeticiones):
    if repeticiones == 0:
        return [()]
    resultado = [()]
    for _ in range(repeticiones):
        resultado = [prefijo + (v,) for prefijo in resultado for v in valores]
    return resultado


def _verificar_rama(F, p, base, u, v):
    modulo = p ** 3
    w = [(base[j] + p * u[j] + p * p * v[j]) % modulo
         for j in range(len(base))]
    return w, all(valor == 0 for valor in evaluar_sistema(F, w, modulo))


def _construir_ramas(F, p, base, J, candidatos):
    modulo = p ** 3
    ramas = []
    for t, u in candidatos:
        w1 = [(base[j] + p * u[j]) % (p * p) for j in range(len(base))]
        valores = evaluar_sistema(F, w1, modulo)
        if any(valor % (p * p) for valor in valores):
            continue
        d = [(_multiplo_de(valor, p * p)) % p for valor in valores]
        solucion = resolver_rectangular(J, [(-x) % p for x in d], p)
        if solucion is None:
            continue
        v, _ = solucion
        w, valido = _verificar_rama(F, p, base, u, v)
        if not valido:
            raise ValueError("la rama emitida no anula el sistema")
        ramas.append({
            "parametros": list(t),
            "u": list(u),
            "v": list(v),
            "w": w,
        })
    return ramas


def certificado_obstruccion(F, p, base, max_ramas=LIMITE_RAMIFICACION):
    """Certifica obstruccion lineal en ``p^2`` o ramificacion en ``p^3``."""
    if not isinstance(p, int) or isinstance(p, bool) or not es_primo(p):
        raise ValueError("p debe ser primo")
    if not isinstance(F, list) or not F:
        raise ValueError("el sistema debe ser una lista no vacia")
    if not isinstance(base, list) or not base:
        raise ValueError("la base no puede ser vacia")
    if not all(type(x) is int for x in base):
        raise ValueError("la base debe contener enteros")
    if (not isinstance(max_ramas, int) or isinstance(max_ramas, bool)
            or max_ramas < 1):
        raise ValueError("max_ramas debe ser un entero positivo")
    n = len(base)
    for f in F:
        if not isinstance(f, dict):
            raise ValueError("polinomio invalido")
        for monomio, coef in f.items():
            if len(monomio) != n:
                raise ValueError("dimensiones incompatibles")
            if type(coef) is not int:
                raise ValueError("coeficiente no entero")
    base = [x % p for x in base]
    if any(valor % p for valor in evaluar_sistema(F, base, p)):
        raise ValueError("la base no anula el sistema modulo p")
    J = jacobiano_sistema(F, base, p)
    if not J or len(J[0]) != n:
        raise ValueError("jacobiano invalido")
    _, pivotes = _rref(J, p)
    resultado = {
        "p": p,
        "base": list(base),
        "jacobiano_mod_p": J,
        "rango_jacobiano": len(pivotes),
        "nulidad_jacobiano": n - len(pivotes),
    }

    c = _c_mod_p(F, base, p)
    c_entero = _c_entero(F, base, p)
    solucion = resolver_rectangular(J, [(-x) % p for x in c], p)
    if solucion is None:
        lam, valor = _testigo_dual(J, c, p)
        if lam is None:
            raise ValueError("la incompatibilidad no tiene testigo dual")
        resultado["nivel_p2"] = {
            "estado": "obstruccion_lineal_p2",
            "c": c,
            "testigo_dual": lam,
            "producto_dual_jacobiano": [
                sum(lam[i] * J[i][j] for i in range(len(J))) % p
                for j in range(n)],
            "producto_dual_c": valor,
            "identidad_verificada": True,
        }
        resultado["nivel_p3"] = None
        return resultado

    particular, base_nucleo = solucion
    resultado["nivel_p2"] = {
        "estado": "compatible_p2",
        "c": c,
        "levantamiento_particular": list(particular),
        "base_kernel": [list(v) for v in base_nucleo],
        "dimension_kernel": len(base_nucleo),
        "verificado": True,
    }

    r = len(base_nucleo)
    if r == 0:
        candidatos = [([], list(particular))]
        polinomio = None
    elif r == 1:
        valores_t, polinomio = _ramas_lineales(
            F, p, base, J, c_entero, particular, base_nucleo[0])
        candidatos = [
            ([t], [(particular[j] + t * base_nucleo[0][j]) % p
                   for j in range(n)]) for t in valores_t]
        if polinomio is not None:
            polinomio = recortar_univariado(polinomio, p)
    else:
        if p ** r > max_ramas:
            resultado["nivel_p3"] = {
                "estado": "presupuesto_agotado",
                "dimension_libre": r,
                "max_ramas": max_ramas,
                "verificado": False,
            }
            return resultado
        candidatos = _ramas_por_enumeracion(p, particular, base_nucleo)
        polinomio = None

    ramas = _construir_ramas(F, p, base, J, candidatos)

    estado = "ramificacion" if ramas else "sin_ramificacion"
    nivel = {
        "estado": estado,
        "ramas": ramas,
        "cantidad_ramas": len(ramas),
        "dimension_libre": r,
        "verificado": True,
    }
    if polinomio is not None:
        nivel["polinomio_proyectado"] = {
            "coeficientes": list(polinomio),
            "grado": _grado(polinomio, p),
            "raices": [t for t in range(p)
                       if _evaluar_univariada(polinomio, t, p) == 0],
        }
        if _grado(polinomio, p) == 2:
            a, b, c2 = polinomio[2], polinomio[1], polinomio[0]
            nivel["clasificacion"] = "cuadratica"
            nivel["discriminante_mod_p"] = (b * b - 4 * a * c2) % p
        elif _grado(polinomio, p) == 1:
            nivel["clasificacion"] = "lineal"
        else:
            nivel["clasificacion"] = "trivial"
    else:
        nivel["clasificacion"] = ("trivial" if r == 0 else "enumeracion")
    resultado["nivel_p3"] = nivel
    return resultado


def _evaluar_univariada(coeficientes, x, p):
    total = 0
    for coef in reversed(coeficientes):
        total = (total * x + coef) % p
    return total
