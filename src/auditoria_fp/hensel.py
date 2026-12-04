"""Hensel univariado exacto sobre Z/p^k Z.

Los coeficientes son enteros en orden ascendente. No se usa ``float``.
"""

from .aritmetica import inv_mod


def evaluar(coefs, x, m):
    """Evalua el polinomio modulo ``m`` por Horner, con enteros."""
    acc = 0
    for c in reversed(coefs):
        acc = (acc * x + c) % m
    return acc


def derivada(coefs):
    """Coeficientes enteros de la derivada formal."""
    return [i * coefs[i] for i in range(1, len(coefs))]


def raices_mod(coefs, m):
    """Enumera todas las raices modulo ``m``. Solo para ``m`` acotado."""
    return [x for x in range(m) if evaluar(coefs, x, m) == 0]


def levantar_unico(coefs, p, k, raiz):
    """Levanta una raiz simple de modulo ``p`` a modulo ``p**k``.

    Exige ``f(raiz) = 0 mod p`` y ``f'(raiz) != 0 mod p``. Devuelve la unica
    raiz congruente con ``raiz`` modulo ``p**k``.
    """
    if k < 1:
        raise ValueError("k debe ser positivo")
    if evaluar(coefs, raiz, p) != 0:
        raise ValueError("la raiz no anula el polinomio modulo p")
    d = derivada(coefs)
    d0 = evaluar(d, raiz, p)
    if d0 == 0:
        raise ValueError("derivada nula modulo p: levantamiento no unico")
    inverso = inv_mod(d0, p)
    r = raiz % p
    modulo = p
    for _ in range(1, k):
        modulo *= p
        correccion = (evaluar(coefs, r, modulo) * inverso) % modulo
        r = (r - correccion) % modulo
    return r


def certificado_unico(coefs, p, k, raiz):
    """Comprueba el levantamiento y cuenta raices congruentes modulo p**k."""
    r = levantar_unico(coefs, p, k, raiz)
    modulo = p ** k
    congruentes = [x for x in raices_mod(coefs, modulo) if x % p == raiz % p]
    return {
        "raiz_mod_p": raiz % p,
        "raiz_mod_pk": r,
        "modulo": modulo,
        "raices_congruentes": len(congruentes),
        "verificado": evaluar(coefs, r, modulo) == 0 and len(congruentes) == 1,
    }


def contar_raices(coefs, p, k):
    """Cuenta todas las raices modulo ``p**k`` (enumeracion acotada)."""
    return len(raices_mod(coefs, p ** k))
