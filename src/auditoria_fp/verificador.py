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
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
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


def verificar(recibo):
    fallos = []
    if not isinstance(recibo, dict):
        return ["el recibo no es un objeto JSON"]
    fallos.extend(problemas_tipos(recibo))
    if recibo.get("esquema") != "auditoria-circuitos-fp/recibo-v1":
        fallos.append("esquema desconocido")
    if recibo.get("version") != "0.1.0":
        fallos.append("version distinta de 0.1.0")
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
    return fallos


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


if __name__ == "__main__":
    sys.exit(main(sys.argv))
'''

if not TEXTO_VERIFICADOR_CIRCUITO.endswith("\n"):
    TEXTO_VERIFICADOR_CIRCUITO += "\n"
