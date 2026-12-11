"""H_ZK_EXT_5: pipeline unificado de portabilidad R1CS.

Cierra la linea ``EXT_1`` -> ``EXT_5`` integrando tres etapas deterministas
sobre binarios ``.r1cs``:

Parte A  dicotomia rango-1 vs rango-2 y espectro de Fermat.

  * Una cuadratica univariada ``f(x) = a x^2 + b x + c`` factoriza su
    diferencia:  ``f(x) - f(x') = (x - x') (a (x + x') + b)``.  En un cuerpo
    primo ningun factor puede anularse modulo ``p`` sin colision, de modo que
    ``x^2 + c`` es inyectivo en ``[0, M]`` mientras ``2M < p``.  En Goldilocks
    eso cubre toda la banda ``[2^32, 2^62]``: amplitud ``> p`` (falso positivo
    conservador) pero ``0`` colisiones reales.
  * ``u v - u' v' = p`` no factoriza algebraicamente; con
    ``2^32 - 1 = 3*5*17*257*65537`` (``tau = 32``) hay exactamente ``16``
    pares no ordenados en ``[0, 2^32]^2`` que comparten ``z = 2^32 - 1``.

Parte B  colision real con testigos aislados ``k_int = 0``.

  Acoplando ``z = u v`` con las descomposiciones binarias de 33 bits de ``u``
  y ``v`` (70 cables, 69 restricciones, 1 salida publica) los grados de
  libertad internos colapsan a ``dof = 0`` y ``k_int = 0``; los pares de
  Fermat sobreviven como testigos validos con identico publico.

Parte C  auditor unificado de 3 etapas.

  ``FUGA_SIN_COTA`` -> ``SEGURO_EXACTO`` -> ``FALSO_POSITIVO_CONSERVADOR`` /
  ``COLISION_REAL_CERTIFICADA``.

Aritmetica exacta ``int``/``Fraction``: cero ``float``, sin reloj ni red.
Los binarios temporales se escriben fuera de ``build/`` y se limpian en
``finally``.
"""

import argparse
import hashlib
import json
import os
import shutil
import sys

if __package__ in (None, ""):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from auditoria_fp import cierre_afin_r1cs as ext3
    from auditoria_fp import propagador_dominios_r1cs as prop
    from auditoria_fp import zonotopo_colision_r1cs as ext4
    from auditoria_fp.auditor_r1cs_externo import (CUERPOS, json_canonico,
                                                  sha256_canonico)
    from auditoria_fp.r1cs import dimension_tangente, es_valido, publico
    from auditoria_fp.r1cs_binario import (a_circuito_interno, parsear_r1cs,
                                          parsear_sym)
else:
    from . import cierre_afin_r1cs as ext3
    from . import propagador_dominios_r1cs as prop
    from . import zonotopo_colision_r1cs as ext4
    from .auditor_r1cs_externo import CUERPOS, json_canonico, sha256_canonico
    from .r1cs import dimension_tangente, es_valido, publico
    from .r1cs_binario import (a_circuito_interno, parsear_r1cs, parsear_sym)

P = ext4.P_GOLDILOCKS
N = ext4.N_DOMINIO

FUGA = ext3.FUGAB
SEGURO_EXACTO = "SEGURO_EXACTO"
FALSO_POSITIVO = ext4.FALSO_POSITIVO
COLISION_REAL = ext4.COLISION_REAL
INDETERMINADO = "INDETERMINADO_DIOFANTICO"

M_BANDA_INFERIOR = 1 << 32
M_BANDA_SUPERIOR = 1 << 62
MAX_DIVISOR = 1 << 20
NB = 33


def _sha_archivo(ruta):
    with open(ruta, "rb") as archivo:
        return hashlib.sha256(archivo.read()).hexdigest()


def _formas(modelo, expresiones):
    """Itera filas bilineales ya sustituidas por sus bases."""
    p = modelo["p"]
    for k, restriccion in enumerate(modelo["restricciones"]):
        forma_a = prop._forma(restriccion["A"], p)
        forma_b = prop._forma(restriccion["B"], p)
        forma_c = prop._forma(restriccion["C"], p)
        if prop._forma_lineal(forma_a, forma_b, forma_c) is not None:
            continue
        afin_a = ext3._sustituir(forma_a, expresiones)
        afin_b = ext3._sustituir(forma_b, expresiones)
        yield k, afin_a, afin_b


# ---------------------------------------------------------------------------
# Parte A: dicotomia algebraica y espectro de Fermat.
# ---------------------------------------------------------------------------

def _hay_par_suma(s, bajo, alto):
    """Existe ``x < x'`` en ``[bajo, alto]`` con ``x + x' = s``?"""
    lo = max(bajo, s - alto)
    hi = min(alto, s - bajo)
    return lo < hi


def certificar_cuadratica(a, b, c, bajo, alto, p):
    """Decide inyectividad mod ``p`` de ``a x^2 + b x + c`` en ``[bajo, alto]``."""
    distancia = alto - bajo
    if distancia == 0:
        return {"inyectivo": True, "colisiones": [], "motivo": "singleton"}
    if distancia >= p:
        return {"inyectivo": False, "colisiones": [],
                "motivo": "distancia >= p: x y x+p colisionan"}
    if a % p == 0:
        if b % p == 0:
            return {"inyectivo": False, "colisiones": [],
                    "motivo": "cuadratica constante: todas las entradas "
                              "colisionan"}
        return {"inyectivo": True, "colisiones": [],
                "motivo": "lineal no constante con distancia < p"}
    inverso = pow(a % p, p - 2, p)
    residuo = (-b * inverso) % p
    for s in (residuo, residuo - p, residuo + p):
        if 2 * bajo <= s <= 2 * alto and _hay_par_suma(s, bajo, alto):
            x = max(bajo, s - alto)
            x_prima = s - x
            return {"inyectivo": False, "colisiones": [[x, x_prima]],
                    "motivo": "factor lineal a(x+x')+b se anula mod p"}
    return {"inyectivo": True, "colisiones": [],
            "motivo": "ningun factor lineal se anula mod p"}


def _factorizar(n):
    factores = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factores[d] = factores.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factores[n] = factores.get(n, 0) + 1
    return factores


def _divisores(factores):
    divs = [1]
    for primo, potencia in sorted(factores.items()):
        nuevos = []
        actual = 1
        for _ in range(potencia + 1):
            for d in divs:
                nuevos.append(d * actual)
            actual *= primo
        divs = nuevos
    return sorted(set(divs))


def espectro_fermat(p, cota):
    """Pares ``(u', v')`` con ``u' v' = cota^2 - p`` en ``[0, cota]^2``."""
    objetivo = cota * cota - p
    factores = _factorizar(objetivo)
    divs = _divisores(factores)
    pares = [(d, objetivo // d) for d in divs if d <= objetivo // d]
    residuo = cota * cota % p
    verificados = []
    for a, b in pares:
        verificados.append({
            "par": [a, b],
            "producto": a * b,
            "en_dominio": a <= cota and b <= cota,
            "residuo": a * b % p,
            "residuo_igual": a * b % p == residuo,
            "distinto_del_maximo": (a, b) != (cota, cota),
        })
    return {
        "objetivo": objetivo,
        "factores_primos": [str(q) for q in sorted(factores)],
        "tau": len(divs),
        "n_pares": len(pares),
        "pares": [[a, b] for a, b in pares],
        "pares_verificados": verificados,
        "residuo_compartido": residuo,
        "todos_en_dominio": all(v["en_dominio"] for v in verificados),
        "todos_mismo_residuo": all(v["residuo_igual"] for v in verificados),
        "incluye_3_y_1431655765": [3, 1431655765] in [[a, b] for a, b in pares],
        "incluye_5_y_858993459": [5, 858993459] in [[a, b] for a, b in pares],
        "par_maximo": [cota, cota],
        "par_maximo_producto": cota * cota,
        "par_maximo_residuo": cota * cota % p,
        "par_maximo_mismo_residuo": cota * cota % p == residuo,
    }


# ---------------------------------------------------------------------------
# Parte B: colision con testigos aislados.
# ---------------------------------------------------------------------------

def modelo_producto_bits(p, n_bits=NB):
    """``z = u v`` con descomposicion binaria explicita de ``u`` y ``v``."""
    wz, wu, wv = 1, 2, 3
    bu = [4 + i for i in range(n_bits)]
    bv = [4 + n_bits + i for i in range(n_bits)]
    n_wires = 4 + 2 * n_bits
    restricciones = []
    for cable in bu + bv:
        restricciones.append({"A": [(cable, 1)], "B": [(cable, 1)],
                              "C": [(cable, 1)]})
    restricciones.append({"A": [(wu, 1)], "B": [(0, 1)],
                          "C": [(cable, 1 << i)
                                for i, cable in enumerate(bu)]})
    restricciones.append({"A": [(wv, 1)], "B": [(0, 1)],
                          "C": [(cable, 1 << i)
                                for i, cable in enumerate(bv)]})
    restricciones.append({"A": [(wu, 1)], "B": [(wv, 1)], "C": [(wz, 1)]})
    n_prv = 2 + 2 * n_bits
    binario = ext4._binario(p, n_wires, 1, 0, n_prv, restricciones)
    simbolos = ext4._simbolos(
        ["1", "main.z", "main.u", "main.v"]
        + ["main.bu_%d" % i for i in range(n_bits)]
        + ["main.bv_%d" % i for i in range(n_bits)])
    return binario, simbolos


def dominios_producto_bits(n_bits=NB):
    dominios = {"main.u": [0, (1 << n_bits) - 1],
                "main.v": [0, (1 << n_bits) - 1]}
    for i in range(n_bits):
        dominios["main.bu_%d" % i] = [0, 1]
        dominios["main.bv_%d" % i] = [0, 1]
    return dominios


def testigo_producto_bits(u, v, p, n_bits=NB):
    testigo = [0] * (4 + 2 * n_bits)
    testigo[0] = 1
    testigo[1] = (u * v) % p
    testigo[2] = u % p
    testigo[3] = v % p
    for i in range(n_bits):
        if (u >> i) & 1:
            testigo[4 + i] = 1
        if (v >> i) & 1:
            testigo[4 + n_bits + i] = 1
    return testigo


def _caso_parte_b():
    p = P
    n_bits = NB
    binario, simbolos = modelo_producto_bits(p, n_bits)
    dominios = dominios_producto_bits(n_bits)
    temporal, r1cs, sym, dom = ext4._escribir_temporal(
        binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos = ext4._cargar(r1cs, sym)
        circuito_ref = a_circuito_interno(
            modelo, testigo_producto_bits(0, 0, p, n_bits))

        espectro = espectro_fermat(p, N)
        pares = [(N, N)] + [(a, b) for a, b in espectro["pares"]]
        testigos = []
        rangos = set()
        dofs = set()
        for u, v in pares:
            testigo = testigo_producto_bits(u, v, p, n_bits)
            valido = es_valido(circuito_ref, testigo)
            pub = publico(circuito_ref, testigo)
            rango, dof = dimension_tangente(circuito_ref, testigo)
            rangos.add(rango)
            dofs.add(dof)
            testigos.append({"u": u, "v": v, "publico": pub,
                             "valido": valido, "rango": rango, "dof": dof})
        publicos = {tuple(t["publico"]) for t in testigos}
        return {
            "nombre": "colision_testigos_aislados",
            "tipo": COLISION_REAL,
            "descripcion": "z = u v con u,v descompuestos en 33 bits: 70 "
                           "cables, 69 restricciones, 1 salida publica; "
                           "dof=0 y k_int=0 con todos los pares de Fermat",
            "p_fuente": str(p),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "n_prv": modelo["n_prv_in"],
            "n_pub": 1 + modelo["n_pub_out"] + modelo["n_pub_in"],
            "n_pares_testigo": len(testigos),
            "rangos": sorted(rangos),
            "dofs": sorted(dofs),
            "rank_invariante": len(rangos) == 1,
            "dof_invariante": len(dofs) == 1,
            "k_int": sorted(dofs)[0] if len(dofs) == 1 else None,
            "publicos_unicos": [list(t) for t in sorted(publicos)],
            "mismo_publico": len(publicos) == 1,
            "todos_validos": all(t["valido"] for t in testigos),
            "testigos": testigos,
            "espectro": espectro,
        }
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


# ---------------------------------------------------------------------------
# Parte C: pipeline unificado de 3 etapas.
# ---------------------------------------------------------------------------

def certificar_producto_rango(la, ua, lb, ub, p):
    """Busca ``(u v) - (u' v') = k p`` con ``u,u' in [la,ua]``, ``v,v' in [lb,ub]``."""
    amplitud = ua * ub - la * lb
    if amplitud < p:
        return {"inyectivo": True, "colision_real": False,
                "amplitud": amplitud, "k": None,
                "motivo": "amplitud < p"}
    k_max = amplitud // p
    for k in range(1, k_max + 1):
        objetivo = ua * ub - k * p
        if objetivo < la * lb:
            break
        if objetivo == 0:
            if la == 0 and lb == 0:
                return {"inyectivo": False, "colision_real": True,
                        "amplitud": amplitud, "k": k,
                        "par_a": [ua, ub], "par_b": [0, 0],
                        "delta": ua * ub, "delta_es_kp": ua * ub == k * p}
            continue
        tope = min(ua, ext4.isqrt(objetivo), MAX_DIVISOR)
        for a in range(max(1, la), tope + 1):
            if objetivo % a == 0:
                b = objetivo // a
                if lb <= b <= ub:
                    delta = ua * ub - a * b
                    return {
                        "inyectivo": False, "colision_real": True,
                        "amplitud": amplitud, "k": k,
                        "par_a": [ua, ub], "par_b": [a, b],
                        "delta": delta, "delta_es_kp": delta == k * p,
                        "residuo_a": ua * ub % p, "residuo_b": a * b % p,
                    }
    return {"inyectivo": None, "colision_real": False,
            "amplitud": amplitud, "k": None,
            "motivo": "sin factorizacion en el dominio"}


def _detectar_cuadrado(afin_a, afin_b):
    if afin_a != afin_b:
        return None
    soporte = [base for base in afin_a if base != 0]
    if len(soporte) != 1:
        return None
    base = soporte[0]
    if afin_a.get(0, 0) != 0:
        return None
    return base, afin_a[base]


def _detectar_producto(afin_a, afin_b):
    sa = [base for base in afin_a if base != 0]
    sb = [base for base in afin_b if base != 0]
    if len(sa) != 1 or len(sb) != 1 or sa[0] == sb[0]:
        return None
    if afin_a.get(0, 0) != 0 or afin_b.get(0, 0) != 0:
        return None
    return sa[0], afin_a[sa[0]], sb[0], afin_b[sb[0]]


def decidir_diofantico(modelo, zon, p):
    expresiones = zon["expresiones"]
    intervalos = zon["intervalos"]
    decisiones = []
    for k, afin_a, afin_b in _formas(modelo, expresiones):
        soporte = {base for base in list(afin_a) + list(afin_b) if base != 0}
        if any(base not in intervalos for base in soporte):
            continue
        cuadrado = _detectar_cuadrado(afin_a, afin_b)
        if cuadrado is not None:
            base, coef = cuadrado
            bajo, alto = intervalos[base]
            cert = certificar_cuadratica(1, 0, 0, bajo, alto, p)
            cert["restriccion"] = k
            cert["forma"] = "cuadrado"
            cert["base"] = base
            cert["coef"] = str(coef)
            decisiones.append(cert)
            continue
        producto = _detectar_producto(afin_a, afin_b)
        if producto is not None:
            ba, ca, bb, cb = producto
            la, ua = intervalos[ba]
            lb, ub = intervalos[bb]
            cert = certificar_producto_rango(la, ua, lb, ub, p)
            cert["restriccion"] = k
            cert["forma"] = "producto"
            cert["bases"] = [ba, bb]
            cert["coefs"] = [str(ca), str(cb)]
            decisiones.append(cert)
            continue
        decisiones.append({"restriccion": k, "forma": "general",
                           "inyectivo": None, "colision_real": False})
    if any(d.get("colision_real") for d in decisiones):
        clase = COLISION_REAL
    elif decisiones and all(d.get("inyectivo") is True for d in decisiones):
        clase = FALSO_POSITIVO
    else:
        clase = INDETERMINADO
    return {"clase": clase, "decisiones": decisiones}


def auditar_portabilidad_r1cs_unificado(modelo, simbolos, dominios):
    """Ejecuta las tres etapas y devuelve el veredicto unico."""
    p = modelo["p"]
    clasificacion = ext3.clasificar_cables(modelo, simbolos, dominios)
    n_publicos = modelo["n_pub_out"] + modelo["n_pub_in"]
    cables_publicos = set(range(n_publicos + 1))
    no_acotados_privados = [
        c["nombre"] for c in clasificacion["clases"]
        if c["clase"] == ext3.NO_ACOTADO and c["wire"] not in cables_publicos]
    if no_acotados_privados:
        return {
            "veredicto": FUGA,
            "etapa": 1,
            "cables_no_acotados": no_acotados_privados,
            "clases": clasificacion["clases"],
        }
    zon = ext4.analizar_zonotopo(modelo, simbolos, dominios)
    p_quad = zon["p_quad_zonotopo"]
    if p_quad <= p:
        return {
            "veredicto": SEGURO_EXACTO,
            "etapa": 2,
            "p_quad_zonotopo": p_quad,
            "max_amplitud_zonotopo": zon["max_amplitud_zonotopo"],
            "p_lin_floor": zon["p_lin_floor"],
        }
    decision = decidir_diofantico(modelo, zon, p)
    return {
        "veredicto": decision["clase"],
        "etapa": 3,
        "p_quad_zonotopo": p_quad,
        "max_amplitud_zonotopo": zon["max_amplitud_zonotopo"],
        "p_lin_floor": zon["p_lin_floor"],
        "decisiones": decision["decisiones"],
    }


def _caso_pipeline(nombre, binario, simbolos, dominios, descripcion):
    temporal, r1cs, sym, dom = ext4._escribir_temporal(
        binario, simbolos, dominios)
    try:
        modelo, simbolos_leidos = ext4._cargar(r1cs, sym)
        resultado = auditar_portabilidad_r1cs_unificado(
            modelo, simbolos_leidos, dominios)
        return {
            "nombre": nombre,
            "descripcion": descripcion,
            "veredicto": resultado["veredicto"],
            "etapa": resultado["etapa"],
            "p_fuente": str(modelo["p"]),
            "r1cs_sha256": modelo["sha256"],
            "sym_sha256": _sha_archivo(sym),
            "dominios_sha256": _sha_archivo(dom),
            "n_wires": modelo["n_wires"],
            "n_constraints": modelo["n_constraints"],
            "resumen": resultado,
        }
    finally:
        shutil.rmtree(temporal, ignore_errors=True)


def _casos_parte_c():
    p = P
    casos = []

    binario_fuga, simbolos_fuga, cota = ext3.modelo_fuga(p, (1 << 31) - 1)
    casos.append(_caso_pipeline(
        "fuga_sin_cota", binario_fuga, simbolos_fuga,
        {"main.x": [0, cota]},
        "y = x + aux con aux libre y ausente de dominios"))

    binario_seg, simbolos_seg = ext4.circuito_producto(p)
    casos.append(_caso_pipeline(
        "seguro_exacto", binario_seg, simbolos_seg,
        {"main.u": [0, 1 << 31], "main.v": [0, 1 << 31]},
        "z = u v con u,v in [0,2^31]: amplitud 2^62 < p"))

    binario_fal, simbolos_fal = ext4.circuito_cuadrado(p, False)
    casos.append(_caso_pipeline(
        "falso_positivo", binario_fal, simbolos_fal,
        {"main.x": [0, N]},
        "z = x^2 con x in [0,2^32]: amplitud 2^64 > p pero inyectivo"))

    binario_col, simbolos_col = ext4.circuito_producto(p)
    casos.append(_caso_pipeline(
        "colision_real", binario_col, simbolos_col,
        {"main.u": [0, N], "main.v": [0, N]},
        "z = u v con u,v in [0,2^32]: colision real certificada"))
    return casos


def _caso_parte_a():
    p = P
    banda = []
    for m in (M_BANDA_INFERIOR, M_BANDA_SUPERIOR):
        cert = certificar_cuadratica(1, 0, 0, 0, m, p)
        p_quad = max(2, m * m + 1)
        banda.append({
            "M": m,
            "amplitud": m * m,
            "p_quad": p_quad,
            "p_quad_supera_p": p_quad > p,
            "inyectivo": cert["inyectivo"],
            "colisiones": cert["colisiones"],
            "motivo": cert["motivo"],
        })
    fermat = espectro_fermat(p, N)
    return {
        "nombre": "dicotomia_rango_y_fermat",
        "descripcion": "x^2+c es inyectivo en [0,M] mientras 2M<p; la banda "
                       "[2^32,2^62] es falso positivo conservador.  u v-p "
                       "no factoriza: 16 pares de Fermat comparten z",
        "p_fuente": str(p),
        "cota_inyectividad": (p - 1) // 2,
        "banda": banda,
        "todos_inyectivos": all(b["inyectivo"] for b in banda),
        "todos_sobre_p": all(b["p_quad_supera_p"] for b in banda),
        "fermat": fermat,
    }


def construir_recibo():
    parte_a = _caso_parte_a()
    parte_b = _caso_parte_b()
    parte_c = _casos_parte_c()
    conteo = {}
    for caso in parte_c:
        conteo[caso["veredicto"]] = conteo.get(caso["veredicto"], 0) + 1
    doc = {
        "esquema": "auditoria-fp/auditor-r1cs-ext5-v1",
        "hipotesis": "H_ZK_EXT_5",
        "ley_dicotomia": (
            "rango 1: f(x)-f(x')=(x-x')(a(x+x')+b) factoriza, inyectivo "
            "mientras 2M<p; rango 2: u v-u' v'=k p no factoriza y produce "
            "colisiones reales"),
        "ley_pipeline": (
            "FUGA_SIN_COTA -> SEGURO_EXACTO (p_quad<=p) -> "
            "FALSO_POSITIVO_CONSERVADOR / COLISION_REAL_CERTIFICADA"),
        "cuerpos": [{"nombre": nombre, "p": str(p)} for nombre, p in CUERPOS],
        "parte_a": parte_a,
        "parte_b": parte_b,
        "parte_c": {"casos": parte_c, "conteo": conteo,
                    "cuatro_clases": set(conteo) == {
                        FUGA, SEGURO_EXACTO, FALSO_POSITIVO, COLISION_REAL}},
    }
    doc["digest"] = sha256_canonico(
        {k: v for k, v in doc.items() if k != "digest"})
    return doc


def _verificar_parte_a(parte, fallos):
    if not parte.get("todos_inyectivos"):
        fallos.append("parte_a: alguna M no es inyectiva")
    if not parte.get("todos_sobre_p"):
        fallos.append("parte_a: alguna amplitud no supera p")
    for entrada in parte.get("banda", []):
        if entrada["inyectivo"] is not True:
            fallos.append("parte_a: M=%s no inyectiva" % entrada["M"])
        if entrada["colisiones"]:
            fallos.append("parte_a: M=%s con colisiones" % entrada["M"])
    fermat = parte.get("fermat", {})
    if fermat.get("tau") != 32:
        fallos.append("fermat: tau distinto de 32")
    if fermat.get("n_pares") != 16:
        fallos.append("fermat: no hay 16 pares")
    if not fermat.get("todos_en_dominio"):
        fallos.append("fermat: algun par sale del dominio")
    if not fermat.get("todos_mismo_residuo"):
        fallos.append("fermat: residuos distintos")
    if not fermat.get("incluye_3_y_1431655765"):
        fallos.append("fermat: falta (3,1431655765)")
    if not fermat.get("incluye_5_y_858993459"):
        fallos.append("fermat: falta (5,858993459)")
    if not fermat.get("par_maximo_mismo_residuo"):
        fallos.append("fermat: el par maximo no comparte residuo")


def _verificar_parte_b(parte, fallos):
    if parte.get("n_wires") != 70:
        fallos.append("parte_b: n_wires distinto de 70")
    if parte.get("n_constraints") != 69:
        fallos.append("parte_b: n_constraints distinto de 69")
    if parte.get("n_prv") != 68:
        fallos.append("parte_b: n_prv distinto de 68")
    if not parte.get("rank_invariante") or parte.get("rangos") != [68]:
        fallos.append("parte_b: rango no es 68/68 invariante")
    if not parte.get("dof_invariante") or parte.get("dofs") != [0]:
        fallos.append("parte_b: dof no es 0 invariante")
    if parte.get("k_int") != 0:
        fallos.append("parte_b: k_int distinto de 0")
    if not parte.get("mismo_publico"):
        fallos.append("parte_b: el publico no es unico")
    if not parte.get("todos_validos"):
        fallos.append("parte_b: hay testigos invalidos")
    if parte.get("n_pares_testigo") != 17:
        fallos.append("parte_b: se esperaban 17 testigos")
    for testigo in parte.get("testigos", []):
        if not testigo["valido"]:
            fallos.append("parte_b: testigo invalido %s" % (testigo["u"],))
        if testigo["rango"] != 68 or testigo["dof"] != 0:
            fallos.append("parte_b: rango/dof inesperado")


def _verificar_parte_c(parte, fallos):
    casos = parte.get("casos", [])
    veredictos = [c["veredicto"] for c in casos]
    esperado = {FUGA, SEGURO_EXACTO, FALSO_POSITIVO, COLISION_REAL}
    if set(veredictos) != esperado:
        fallos.append("parte_c: no cubre las cuatro clases")
    if not parte.get("cuatro_clases"):
        fallos.append("parte_c: el conteo no marca cuatro clases")
    for caso in casos:
        if caso["nombre"] == "fuga_sin_cota" and caso["veredicto"] != FUGA:
            fallos.append("parte_c: fuga mal clasificada")
        if caso["nombre"] == "seguro_exacto" and \
                caso["veredicto"] != SEGURO_EXACTO:
            fallos.append("parte_c: seguro mal clasificado")
        if caso["nombre"] == "falso_positivo" and \
                caso["veredicto"] != FALSO_POSITIVO:
            fallos.append("parte_c: falso positivo mal clasificado")
        if caso["nombre"] == "colision_real" and \
                caso["veredicto"] != COLISION_REAL:
            fallos.append("parte_c: colision mal clasificada")


def verificar_recibo(doc):
    fallos = []
    if not isinstance(doc, dict):
        return ["el recibo no es un objeto"]
    if doc.get("esquema") != "auditoria-fp/auditor-r1cs-ext5-v1":
        fallos.append("esquema distinto")
    if doc.get("hipotesis") != "H_ZK_EXT_5":
        fallos.append("hipotesis distinta")
    if doc.get("digest") != sha256_canonico(
            {k: v for k, v in doc.items() if k != "digest"}):
        fallos.append("el digest no recomputa")
    try:
        _verificar_parte_a(doc.get("parte_a", {}), fallos)
        _verificar_parte_b(doc.get("parte_b", {}), fallos)
        _verificar_parte_c(doc.get("parte_c", {}), fallos)
    except (KeyError, TypeError, ValueError) as error:
        fallos.append("recibo mal formado: %s" % error)
    esperado = construir_recibo()
    if json_canonico(doc) != json_canonico(esperado):
        fallos.append("el recibo no coincide con la reconstruccion "
                      "determinista")
    return fallos


def _resumen(doc):
    lineas = ["pipeline unificado de portabilidad R1CS  H_ZK_EXT_5",
              "  digest %s" % doc["digest"]]
    a = doc["parte_a"]
    lineas.append("  A dicotomia/fermat: M in {2^32,2^62} inyectivo=%s "
                  "tau=%d pares=%d"
                  % (a["todos_inyectivos"], a["fermat"]["tau"],
                     a["fermat"]["n_pares"]))
    b = doc["parte_b"]
    lineas.append("  B testigos aislados: %d cables/%d restr rank=%s dof=%s "
                  "k_int=%s testigos=%d publico=%s"
                  % (b["n_wires"], b["n_constraints"], b["rangos"],
                     b["dofs"], b["k_int"], b["n_pares_testigo"],
                     b["publicos_unicos"]))
    for caso in doc["parte_c"]["casos"]:
        lineas.append("  C %-16s -> %s (etapa %d, p_quad=%s)"
                      % (caso["nombre"], caso["veredicto"], caso["etapa"],
                         caso["resumen"].get("p_quad_zonotopo", "-")))
    lineas.append("  cuatro clases: %s" % doc["parte_c"]["cuatro_clases"])
    return "\n".join(lineas)


def _parser():
    ap = argparse.ArgumentParser(prog="pipeline_portabilidad_r1cs")
    ap.add_argument("--escribir", default=None)
    ap.add_argument("--verificar", default=None)
    ap.add_argument("--formato", choices=("json", "texto"), default="texto")
    return ap


def main(argv=None):
    args = _parser().parse_args(argv)
    if args.verificar:
        with open(args.verificar, encoding="utf-8") as archivo:
            doc = json.load(archivo)
        fallos = verificar_recibo(doc)
        if fallos:
            for fallo in fallos:
                sys.stderr.write("FALLA %s\n" % fallo)
            return 1
        print("RC 0: el recibo de H_ZK_EXT_5 recomputa")
        return 0
    doc = construir_recibo()
    fallos = verificar_recibo(doc)
    if fallos:
        for fallo in fallos:
            sys.stderr.write("FALLA %s\n" % fallo)
        return 1
    if args.escribir:
        with open(args.escribir, "w", encoding="utf-8") as archivo:
            archivo.write(json.dumps(doc, indent=1, sort_keys=True,
                                     ensure_ascii=False) + "\n")
        print("escrito: %s" % args.escribir)
    if args.formato == "json":
        print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False))
    else:
        print(_resumen(doc))
    return 0


if __name__ == "__main__":
    sys.exit(main())
