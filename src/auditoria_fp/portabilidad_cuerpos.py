"""Portabilidad multi-cuerpo y plegado modular de constantes.

H_ZK_PORT_2 estudia que le pasa a un R1CS disenado para BN254 cuando se
recompila o proyecta sobre primos pequenos.  El rango del jacobiano puede
seguir siendo completo (``k_int = 0``) y, aun asi, la congruencia
``2^k = r (mod p)`` destruye la inyectividad de la descomposicion en bits y
produce dos testigos distintos con el mismo vector publico.

El motor es exacto: enteros de Python, cero ``float``, cero red, cero reloj.
Los cuerpos soportados son BN254, Goldilocks, Mersenne-31 y BabyBear.  El
recibo se puede recalcular byte a byte y se autoverifica sin confiar en la
firma declarada.
"""

import argparse
import hashlib
import json
import sys

from .aritmetica import es_primo
from .r1cs import (dimension_tangente, es_valido, publico, validar_circuito)

P_BN254 = (
    21888242871839275222246405745257275088548364400416034343698204186575808495617
)

CUERPOS = {
    "bn254": P_BN254,
    "goldilocks": (1 << 64) - (1 << 32) + 1,
    "mersenne31": (1 << 31) - 1,
    "babybear": (1 << 31) - (1 << 27) + 1,
}

CASOS = (
    ("lessthan64_goldilocks", "goldilocks", 64),
    ("lessthan32_mersenne31", "mersenne31", 32),
    ("lessthan32_babybear", "babybear", 32),
)

CONTROL = ("lessthan64_bn254_control", "bn254", 64)


def json_canonico(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)


def sha256_canonico(obj):
    return hashlib.sha256(json_canonico(obj).encode("utf-8")).hexdigest()


def sha256_texto(texto):
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def b_max(p):
    """Mayor ancho ``k`` con ``2^k <= p - 1`` (techo seguro de un valor)."""
    return (p - 1).bit_length() - 1


def bits_seguros(p):
    """Mayor ``k`` con ``2^k <= p``: la codificacion en ``k`` bits es inyectiva."""
    return p.bit_length() - 1


def n_max_menos_que(p):
    """Mayor ``n`` con ``2^(n+1) <= p`` para el gadget ``LessThan(n)``."""
    return bits_seguros(p) - 1


def es_inyectiva(nbits, p):
    """``{0,1}^nbits -> F_p`` es inyectiva si y solo si ``2^nbits <= p``."""
    return (1 << nbits) <= p


def bits_de_entero(x, n):
    if not (0 <= x < (1 << n)):
        raise ValueError("el entero no cabe en %d bits" % n)
    return [(x >> i) & 1 for i in range(n)]


def nombres_menos_que(n):
    return (["uno", "out", "a", "b", "t"]
            + ["c_%d" % i for i in range(n + 1)])


def testigo_desde_bits(n, p, a, b, out, bits):
    """Testigo completo para el gadget con ``bits`` de longitud ``n + 1``."""
    if len(bits) != n + 1:
        raise ValueError("se esperaban %d bits" % (n + 1))
    t = (a + (1 << n) - b) % p
    return [1, out % p, a % p, b % p, t] + [bit % p for bit in bits]


def circuito_menos_que(n, p, parcheado=True):
    """``LessThan(n)`` con ``Num2Bits(n+1)`` en formato R1CS denso.

    Cables: ``uno, out, a, b, t, c_0..c_n``.  Las tres primeras filas son
    lineales; con ``parcheado=True`` se anaden las ``n+1`` booleanidades
    ``c_i (c_i - 1) = 0``.  La constante del fuente es ``2^n`` y se reduce
    modulo ``p``, que es exactamente el punto de H_ZK_PORT_2.
    """
    if n < 1:
        raise ValueError("n debe ser positivo")
    if not es_primo(p):
        raise ValueError("p debe ser primo")
    nombres = nombres_menos_que(n)
    indice = {nombre: i for i, nombre in enumerate(nombres)}
    n_vars = len(nombres)
    restricciones = []

    def lineal(coeficientes):
        C = [0] * n_vars
        for nombre, valor in coeficientes.items():
            C[indice[nombre]] = (C[indice[nombre]] + int(valor)) % p
        restricciones.append({"A": [0] * n_vars, "B": [0] * n_vars, "C": C})

    # t = a + 2^n - b
    lineal({"t": 1, "a": -1, "b": 1, "uno": -(1 << n)})
    # t = sum_i c_i 2^i
    coeficientes = {"t": -1}
    for i in range(n + 1):
        coeficientes["c_%d" % i] = pow(2, i, p)
    lineal(coeficientes)
    # out = 1 - c_n
    lineal({"out": 1, "c_%d" % n: 1, "uno": -1})

    if parcheado:
        for i in range(n + 1):
            A = [0] * n_vars
            B = [0] * n_vars
            C = [0] * n_vars
            j = indice["c_%d" % i]
            A[j] = 1
            B[j] = 1
            C[j] = 1
            restricciones.append({"A": A, "B": B, "C": C})

    witness = testigo_desde_bits(n, p, 0, 0, 1, [0] * (n + 1))
    circuito = {"p": p, "n_vars": n_vars, "n_pub": 4,
                "restricciones": restricciones, "witness": witness}
    validar_circuito(circuito)
    return circuito


def filas_enteras_menos_que(n, parcheado=True):
    """Filas del fuente con coeficientes enteros, antes de reducir modulo p.

    Es la representacion que se proyecta: ``2^n`` y ``2^i`` son enteros, no
    residuos de BN254.  Asi el plegado ``c -> c mod p`` es el del compilador.
    """
    filas = []

    def lineal(coeficientes):
        filas.append({"A": {}, "B": {}, "C": dict(coeficientes)})

    lineal({"t": 1, "a": -1, "b": 1, "uno": -(1 << n)})
    coeficientes = {"t": -1}
    for i in range(n + 1):
        coeficientes["c_%d" % i] = 1 << i
    lineal(coeficientes)
    lineal({"out": 1, "c_%d" % n: 1, "uno": -1})
    if parcheado:
        for i in range(n + 1):
            nombre = "c_%d" % i
            filas.append({"A": {nombre: 1}, "B": {nombre: 1},
                          "C": {nombre: 1}})
    return filas


def cotas_menos_que(n, p):
    """Cotas enteras de cada cable para el analisis de acarreo.

    ``a`` y ``b`` viven en el dominio declarado de ``n`` bits; ``t`` se acota
    por el rango del fuente ``a + 2^n - b`` (``0..2^(n+1)-1``).  Los bits son
    booleanos y ``out`` tambien.
    """
    cotas = {0: (1, 1), 1: (0, 1),
             2: (0, (1 << n) - 1), 3: (0, (1 << n) - 1),
             4: (0, (1 << (n + 1)) - 1)}
    for i in range(n + 1):
        cotas[5 + i] = (0, 1)
    return cotas


def _rango_lineal(fila, cotas):
    bajo = alto = 0
    for j, coeficiente in fila.items():
        if not coeficiente:
            continue
        if j not in cotas:
            raise ValueError("falta cota para el cable %d" % j)
        minimo, maximo = cotas[j]
        if coeficiente > 0:
            bajo += coeficiente * minimo
            alto += coeficiente * maximo
        else:
            bajo += coeficiente * maximo
            alto += coeficiente * minimo
    return bajo, alto


def analizar_proyeccion(n, p_destino, parcheado=True):
    """Plegado exacto de coeficientes y cotas de acarreo hacia ``p_destino``.

    Detecta las filas con coeficientes de magnitud ``>= p_destino`` y aquellas
    cuyo rango entero sobre el dominio declarado es ``>= p_destino``; en ese
    caso dos valores enteros distintos colapsan al mismo residuo.
    """
    if not es_primo(p_destino):
        raise ValueError("p_destino debe ser primo")
    nombres = nombres_menos_que(n)
    indice = {nombre: i for i, nombre in enumerate(nombres)}
    cotas = cotas_menos_que(n, p_destino)
    detalle = []
    filas = []
    for k, fila in enumerate(filas_enteras_menos_que(n, parcheado)):
        for campo in ("A", "B", "C"):
            coeficientes = fila[campo]
            plegados = []
            por_indice = {}
            for nombre, coeficiente in sorted(coeficientes.items()):
                j = indice[nombre]
                por_indice[j] = coeficiente
                if abs(coeficiente) >= p_destino:
                    plegados.append({
                        "variable": nombre,
                        "original": str(coeficiente),
                        "plegado": str(coeficiente % p_destino),
                    })
            bajo, alto = _rango_lineal(por_indice, cotas)
            rango = alto - bajo
            filas.append({
                "restriccion": k,
                "campo": campo,
                "coeficientes": len(coeficientes),
                "plegados": plegados,
                "cota": [str(bajo), str(alto)],
                "rango": str(rango),
                "excede_p": rango >= p_destino,
                "vueltas_p": alto // p_destino - bajo // p_destino,
            })
            detalle.extend({"restriccion": k, "campo": campo, **p}
                           for p in plegados)
    # Cota directa de la constante: a + 2^n - b con a,b en [0, 2^n-1].
    minimo = (1 << n) - ((1 << n) - 1)
    maximo = (1 << n) + ((1 << n) - 1)
    rango_constante = maximo - minimo
    restricciones_plegadas = sorted({d["restriccion"] for d in detalle})
    filas_acarreo = sorted({f["restriccion"] for f in filas if f["excede_p"]})
    return {
        "p_destino": str(p_destino),
        "n": n,
        "constante_fuente": str(1 << n),
        "constante_plegada": str((1 << n) % p_destino),
        "constante_plegada_distinta": (1 << n) != ((1 << n) % p_destino),
        "cota_constante": {
            "minimo": str(minimo),
            "maximo": str(maximo),
            "rango": str(rango_constante),
            "excede_p": rango_constante >= p_destino,
        },
        "coeficientes_plegados": len(detalle),
        "restricciones_con_plegado": restricciones_plegadas,
        "filas_con_acarreo": filas_acarreo,
        "detalle_plegados": detalle,
        "filas": filas,
    }


def par_colision(n, p):
    """Dos testigos booleanos distintos con el mismo publico y ``out = 1``.

    Se elige ``a = p - 1``, ``b = 0``, de modo que el valor
    ``t = (a + 2^n - b) mod p`` tiene dos representaciones en ``n`` bits:
    ``t`` y ``t + p``.  Ambas dejan ``c_n = 0``, luego ``out = 1``, aunque
    ``a >= b``: el dictamen es falso y el rango no lo ve.
    """
    if not es_primo(p):
        raise ValueError("p debe ser primo")
    a = p - 1
    b = 0
    out = 1
    if a >= (1 << n):
        raise ValueError("a no cabe en el dominio de n bits")
    t = (a + (1 << n) - b) % p
    x2 = t + p
    if x2 >= (1 << n):
        raise ValueError("no existe un segundo representante de n bits")
    bits_a = bits_de_entero(t, n) + [0]
    bits_b = bits_de_entero(x2, n) + [0]
    w_a = testigo_desde_bits(n, p, a, b, out, bits_a)
    w_b = testigo_desde_bits(n, p, a, b, out, bits_b)
    return w_a, w_b, {
        "a": a,
        "b": b,
        "out": out,
        "t": t,
        "x_a": t,
        "x_b": x2,
        "falso": a >= b and out == 1,
    }


def _caso_colision(nombre, cuerpo, n):
    p = CUERPOS[cuerpo]
    circuito = circuito_menos_que(n, p, True)
    vulnerable = circuito_menos_que(n, p, False)
    w_a, w_b, meta = par_colision(n, p)
    valido_a = es_valido(circuito, w_a)
    valido_b = es_valido(circuito, w_b)
    publico_a = publico(circuito, w_a)
    publico_b = publico(circuito, w_b)
    rango_a, dof_a = dimension_tangente(circuito, w_a)
    rango_b, dof_b = dimension_tangente(circuito, w_b)
    rango_vul, dof_vul = dimension_tangente(vulnerable, w_a)
    caso = {
        "nombre": nombre,
        "cuerpo": cuerpo,
        "n": n,
        "primo": str(p),
        "bits_cuerpo": p.bit_length(),
        "b_max": b_max(p),
        "n_max_menos_que": n_max_menos_que(p),
        "constante_fuente": str(1 << n),
        "constante_plegada": str((1 << n) % p),
        "constante_plegada_distinta": (1 << n) != ((1 << n) % p),
        "bits_llenos_inyectivo": es_inyectiva(n + 1, p),
        "bits_bajos_inyectivo": es_inyectiva(n, p),
        "publico": {"a": str(meta["a"]), "b": str(meta["b"]),
                    "out": meta["out"]},
        "witness_a": w_a,
        "witness_b": w_b,
        "publico_a": publico_a,
        "publico_b": publico_b,
        "publicos_iguales": publico_a == publico_b,
        "testigos_distintos": w_a != w_b,
        "ambos_validos": valido_a and valido_b,
        "booleanos": {
            "a": all(x in (0, 1) for x in w_a[5:]),
            "b": all(x in (0, 1) for x in w_b[5:]),
        },
        "jacobiano": {
            "n_priv": circuito["n_vars"] - circuito["n_pub"],
            "rango_a": rango_a,
            "rango_b": rango_b,
            "dof_a": dof_a,
            "dof_b": dof_b,
        },
        "k_int": dof_a,
        "colision": (valido_a and valido_b and publico_a == publico_b
                     and w_a != w_b and dof_a == 0 and dof_b == 0),
        "falso": meta["falso"],
        "contraste_sin_booleanidad": {
            "rango": rango_vul,
            "dof": dof_vul,
            "ambos_validos": es_valido(vulnerable, w_a)
                             and es_valido(vulnerable, w_b),
        },
        "proyeccion": analizar_proyeccion(n, p, True),
    }
    caso["digest"] = sha256_canonico(
        {k: v for k, v in caso.items() if k != "digest"})
    return caso


def _caso_control(nombre, cuerpo, n):
    p = CUERPOS[cuerpo]
    circuito = circuito_menos_que(n, p, True)
    a = (1 << n) - 1
    b = 0
    out = 0
    t = a + (1 << n) - b
    bits = bits_de_entero(t, n + 1)
    w = testigo_desde_bits(n, p, a, b, out, bits)
    rango, dof = dimension_tangente(circuito, w)
    caso = {
        "nombre": nombre,
        "cuerpo": cuerpo,
        "n": n,
        "primo": str(p),
        "bits_cuerpo": p.bit_length(),
        "b_max": b_max(p),
        "n_max_menos_que": n_max_menos_que(p),
        "constante_fuente": str(1 << n),
        "constante_plegada": str((1 << n) % p),
        "constante_plegada_distinta": (1 << n) != ((1 << n) % p),
        "bits_llenos_inyectivo": es_inyectiva(n + 1, p),
        "bits_bajos_inyectivo": es_inyectiva(n, p),
        "publico": {"a": str(a), "b": str(b), "out": out},
        "witness": w,
        "publico_witness": publico(circuito, w),
        "valido": es_valido(circuito, w),
        "booleano": all(x in (0, 1) for x in w[5:]),
        "jacobiano": {
            "n_priv": circuito["n_vars"] - circuito["n_pub"],
            "rango": rango,
            "dof": dof,
        },
        "k_int": dof,
        "colision": False,
        "motivo": ("2^(n+1) <= p: las 2^(n+1) cadenas de bits dan residuos "
                   "distintos, luego el testigo es unico"),
        "proyeccion": analizar_proyeccion(n, p, True),
    }
    caso["digest"] = sha256_canonico(
        {k: v for k, v in caso.items() if k != "digest"})
    return caso


def construir_recibo():
    casos = [_caso_colision(nombre, cuerpo, n)
             for nombre, cuerpo, n in CASOS]
    control = _caso_control(*CONTROL)
    doc = {
        "esquema": "auditoria-fp/portabilidad-cuerpos-v1",
        "hipotesis": "H_ZK_PORT_2",
        "cuerpos": {
            nombre: {
                "p": str(p),
                "bits": p.bit_length(),
                "b_max": b_max(p),
                "n_max_menos_que": n_max_menos_que(p),
            }
            for nombre, p in CUERPOS.items()
        },
        "casos": casos,
        "control_bn254": control,
    }
    doc["digest_resultados"] = sha256_canonico(
        {"casos": casos, "control_bn254": control})
    doc["digest"] = sha256_canonico(
        {k: v for k, v in doc.items() if k != "digest"})
    return doc


def verificar_recibo(doc):
    """Recalcula el recibo sin confiar en sus contadores ni en su digest."""
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/portabilidad-cuerpos-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_PORT_2":
        fallos.append("hipotesis distinta")
    esperado = construir_recibo()
    if doc.get("digest") != sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}):
        fallos.append("el digest no recomputa")
    if doc.get("digest_resultados") != esperado["digest_resultados"]:
        fallos.append("digest_resultados no recomputa")
    casos = doc.get("casos")
    if not isinstance(casos, list) or len(casos) != len(CASOS):
        fallos.append("numero de casos distinto")
        casos = []
    for caso, (nombre, cuerpo, n) in zip(casos, CASOS):
        etiqueta = "caso %s" % nombre
        if caso.get("nombre") != nombre or caso.get("cuerpo") != cuerpo \
                or caso.get("n") != n:
            fallos.append("%s: identificacion distinta" % etiqueta)
            continue
        p = CUERPOS[cuerpo]
        circuito = circuito_menos_que(n, p, True)
        vulnerable = circuito_menos_que(n, p, False)
        w_a, w_b, meta = par_colision(n, p)
        if caso.get("witness_a") != w_a or caso.get("witness_b") != w_b:
            fallos.append("%s: los testigos no son el par canonico" % etiqueta)
        if not es_valido(circuito, caso.get("witness_a", [])):
            fallos.append("%s: witness_a no satisface" % etiqueta)
        if not es_valido(circuito, caso.get("witness_b", [])):
            fallos.append("%s: witness_b no satisface" % etiqueta)
        if caso.get("publico_a") != caso.get("publico_b"):
            fallos.append("%s: los publicos difieren" % etiqueta)
        if not caso.get("testigos_distintos"):
            fallos.append("%s: los testigos no son distintos" % etiqueta)
        if not caso.get("ambos_validos"):
            fallos.append("%s: no declara ambos validos" % etiqueta)
        if not caso.get("booleanos", {}).get("a") or \
                not caso.get("booleanos", {}).get("b"):
            fallos.append("%s: hay un bit no booleano" % etiqueta)
        rango_a, dof_a = dimension_tangente(circuito, w_a)
        rango_b, dof_b = dimension_tangente(circuito, w_b)
        if caso.get("jacobiano") != {
                "n_priv": circuito["n_vars"] - circuito["n_pub"],
                "rango_a": rango_a, "rango_b": rango_b,
                "dof_a": dof_a, "dof_b": dof_b}:
            fallos.append("%s: el jacobiano no recomputa" % etiqueta)
        if dof_a != 0 or dof_b != 0 or caso.get("k_int") != 0:
            fallos.append("%s: k_int no es cero" % etiqueta)
        if caso.get("falso") is not True or not meta["falso"]:
            fallos.append("%s: el dictamen no es falso" % etiqueta)
        rango_vul, dof_vul = dimension_tangente(vulnerable, w_a)
        if caso.get("contraste_sin_booleanidad") != {
                "rango": rango_vul, "dof": dof_vul,
                "ambos_validos": es_valido(vulnerable, w_a)
                                 and es_valido(vulnerable, w_b)}:
            fallos.append("%s: el contraste sin booleanidad no recomputa"
                          % etiqueta)
        if caso.get("proyeccion") != analizar_proyeccion(n, p, True):
            fallos.append("%s: la proyeccion no recomputa" % etiqueta)
        if caso.get("digest") != sha256_canonico(
                {k: v for k, v in caso.items() if k != "digest"}):
            fallos.append("%s: el digest del caso no recomputa" % etiqueta)
    control = doc.get("control_bn254")
    if not isinstance(control, dict):
        fallos.append("falta el control BN254")
    else:
        nombre, cuerpo, n = CONTROL
        etiqueta = "control %s" % nombre
        p = CUERPOS[cuerpo]
        circuito = circuito_menos_que(n, p, True)
        a = (1 << n) - 1
        t = a + (1 << n)
        bits = bits_de_entero(t, n + 1)
        w = testigo_desde_bits(n, p, a, 0, 0, bits)
        rango, dof = dimension_tangente(circuito, w)
        if control.get("nombre") != nombre or control.get("witness") != w:
            fallos.append("%s: el testigo no es el canonico" % etiqueta)
        if not es_valido(circuito, control.get("witness", [])):
            fallos.append("%s: el testigo no satisface" % etiqueta)
        if control.get("jacobiano") != {
                "n_priv": circuito["n_vars"] - circuito["n_pub"],
                "rango": rango, "dof": dof}:
            fallos.append("%s: el jacobiano no recomputa" % etiqueta)
        if dof != 0 or control.get("k_int") != 0:
            fallos.append("%s: k_int no es cero" % etiqueta)
        if control.get("colision") is not False:
            fallos.append("%s: declara una colision inexistente" % etiqueta)
        if control.get("bits_llenos_inyectivo") is not True:
            fallos.append("%s: la inyectividad no es cierta" % etiqueta)
        if control.get("proyeccion") != analizar_proyeccion(n, p, True):
            fallos.append("%s: la proyeccion no recomputa" % etiqueta)
        if control.get("digest") != sha256_canonico(
                {k: v for k, v in control.items() if k != "digest"}):
            fallos.append("%s: el digest del control no recomputa" % etiqueta)
    if doc.get("cuerpos") != esperado["cuerpos"]:
        fallos.append("la tabla de cuerpos no recomputa")
    return fallos


def _resumen(doc):
    lineas = ["portabilidad de cuerpos  H_ZK_PORT_2",
              "  digest %s" % doc["digest"]]
    for caso in doc["casos"]:
        lineas.append(
            "  %-28s p=%s n=%d  colision=%s  rango=%s  dof=%d  falso=%s"
            % (caso["nombre"], caso["cuerpo"], caso["n"],
               caso["colision"], caso["jacobiano"]["rango_a"],
               caso["jacobiano"]["dof_a"], caso["falso"]))
    control = doc["control_bn254"]
    lineas.append(
        "  %-28s p=%s n=%d  colision=%s  rango=%s  dof=%d  inyectiva=%s"
        % (control["nombre"], control["cuerpo"], control["n"],
           control["colision"], control["jacobiano"]["rango"],
           control["jacobiano"]["dof"], control["bits_llenos_inyectivo"]))
    lineas.append("  casos: %d  colisiones: %d"
                  % (len(doc["casos"]),
                     sum(1 for c in doc["casos"] if c["colision"])))
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="portabilidad_cuerpos")
    ap.add_argument("--escribir", default=None,
                    help="ruta donde escribir el recibo canonico")
    ap.add_argument("--verificar", default=None,
                    help="verifica un recibo existente")
    ap.add_argument("--formato", choices=("json", "texto"), default="texto")
    return ap


def main(argv=None):
    args = _parser().parse_args(argv)
    if args.verificar:
        with open(args.verificar, encoding="utf-8") as f:
            doc = json.load(f)
        fallos = verificar_recibo(doc)
        if fallos:
            for fallo in fallos:
                sys.stderr.write("FALLA %s\n" % fallo)
            return 1
        print("RC 0: el recibo de portabilidad recomputa")
        return 0
    doc = construir_recibo()
    fallos = verificar_recibo(doc)
    if fallos:
        for fallo in fallos:
            sys.stderr.write("FALLA %s\n" % fallo)
        return 1
    if args.escribir:
        with open(args.escribir, "w", encoding="utf-8") as f:
            f.write(json.dumps(doc, indent=1, sort_keys=True,
                               ensure_ascii=False) + "\n")
        print("escrito: %s" % args.escribir)
    if args.formato == "json":
        print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False))
    else:
        print(_resumen(doc))
    return 0


if __name__ == "__main__":
    sys.exit(main())
