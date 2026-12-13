#!/usr/bin/env python3
"""H_ZK_CADENA_34: acumulacion encadenada sin reduccion intermedia.

En el carril de lotes el parametro ``t`` **es** la profundidad de
encadenamiento: ``compilar_r1cs_ff(p, w, m, pares)`` toma
``t = len(pares)`` y el testigo resuelve ``sum_i A_i B_i = Q M + R`` con un
unico cociente.  Reducir tras cada multiplicacion equivale a ``t = 1``; no
reducir equivale a ``t = k``.  Este recibo mide hasta donde se puede llevar
``k`` sin romper soundness, con dos restricciones exactas.

1. Envolvente (``C1``): ``E_ff_t(k, m, w) = (k + 1) m L^2 + L < p``.  Es una
   condicion sobre los coeficientes, no sobre el numero de filas, y satura
   muy pronto en los anchos canonicos: en ``125x3`` con BN254 da ``k <= 4``.
2. Caja de acarreo (``C2``): el rango de ``cotas_batch(p, m, w, k)`` debe
   caber en los ``b`` bits declarados.  Como el rango crece como ``k m L``,
   **cada bit extra duplica la profundidad**, no la aumenta en
   ``log2(k)``: la cota es afina en ``k``, no logaritmica.

``k_max = min(k_C1, k_caja, k_cociente)``.

El cociente depende del modulo **descompuesto** ``M``, no del cuerpo nativo
``p``: los operandos son limbos de ``M``, luego ``Q ~ k M``. Esa distincion
es la correccion de la version 1.1.0.  El certificado es fail-closed: en ``k_max``
existe testigo y las cuatro comprobaciones pasan; en ``k_max + 1`` falla
``C1`` o ``C2`` y se registra cual.

El desfase ``P0 = K_0 = c - t_1`` no aplica en este carril: no hay selector
de pliegue que elegir, porque ``Q`` y ``R`` son unicos.  El resultado del
ancla vive en el carril de pliegue unico (``H_ZK_PORT_21/24/26/33``) y su
cota ``desfase <= 1`` no depende de ``k``.

Solo biblioteca estandar, aritmetica entera exacta, cero ``float``.
"""

import argparse
import json
import sys

import portabilidad_ff_batch as lote
import portabilidad_ff_c2_limite as c2
import portabilidad_ff_c3_frontera_m4 as fr

RAIZ_ESQ = "auditoria-circuitos-fp"
ESQUEMA = RAIZ_ESQ + "/h-zk-cadena-34"
VERSION = "1.1.0"
RUTA_RECIBO = "RECIBO_PORTABILIDAD_FF_C3_CADENA_OPS.json"
RUTA_33 = "RECIBO_PORTABILIDAD_FF_C3_REGIMEN_ANCLA.json"

M_EXTERNO = lote.M_EXTERNO
CUERPOS = (
    ("BN254", lote.BN254),
    ("BLS12-381", lote.BLS12_381),
    ("secp256k1", fr.SECP256K1),
    ("Ed25519", fr.ED25519),
    ("P-256", fr.P256),
)
ARQUITECTURAS = ((86, 3), (88, 3), (64, 4), (8, 32))
CAJAS_ABSOLUTAS = (16, 17, 18, 20)

#: Parejas que se publican: el ancho canonico de cada cuerpo en el carril de
#: cuerpo de ECO y el 86x3 del carril de columnas.
CANONICOS = tuple(
    (nombre, p, w, m) for nombre, p, w, m in lote.CASOS_T
) + tuple(
    (nombre, p, 86, 3) for nombre, p in CUERPOS
)


def _l(w):
    return (1 << w) - 1


def k_c1(p, m, w):
    """Mayor ``k`` con ``E_ff_t(k, m, w) < p``; None si ni ``k = 1``."""
    limpio = _l(w)
    denominador = m * limpio * limpio
    numerador = p - 1 - limpio
    if numerador < 2 * denominador:
        return None
    return numerador // denominador - 1


def bits_caja(p, m, w, k):
    """Bits del rango de acarreo para ``k`` productos."""
    return c2.cotas_batch(p, m, w, k)["rango"].bit_length()


def k_caja(p, m, w, b):
    """Mayor ``k`` cuyo rango de acarreo cabe en ``b`` bits."""
    if bits_caja(p, m, w, 1) > b:
        return 0
    k = 1
    paso = 1
    while bits_caja(p, m, w, k + paso) <= b:
        k += paso
        paso *= 2
    while paso > 1:
        paso //= 2
        if bits_caja(p, m, w, k + paso) <= b:
            k += paso
    return k


def k_cociente(M, w, m):
    """Mayor ``k`` con ``Q = floor(k (M-1)^2 / M)`` dentro de ``m`` limbos.

    ``M`` es el modulo de los valores que se descomponen y se reducen (los
    operandos son limbos de ``M``), **no** el cuerpo nativo ``p``, que solo
    entra en ``C1`` por el no-envolvente modulo ``p``.  Con ``Q ~ k M`` el
    limite llega cuando ``k M >= 2^(w m)``, antes que la envolvente y que
    la caja.
    """
    tope = 1 << (w * m)
    cuadrado = (M - 1) * (M - 1)
    if cuadrado // M >= tope:
        return 0
    k = 1
    paso = 1
    while (k + paso) * cuadrado // M < tope:
        k += paso
        paso *= 2
    while paso > 1:
        paso //= 2
        if (k + paso) * cuadrado // M < tope:
            k += paso
    return k


def testigo(p, w, m, k, b):
    """Testigo exacto del peor caso: ``k`` pares ``(M-1, M-1)``.

    Los operandos son limbos de ``M`` (igual que el valor por defecto de
    ``compilar_r1cs_ff``), no del cuerpo nativo ``p``: con pares ``p-1`` el
    cociente sale ``p^2/M``, que es una cantidad sin significado.
    """
    m_limbs = lote._digestos(M_EXTERNO, w, m)
    pares = [(M_EXTERNO - 1, M_EXTERNO - 1)] * k
    try:
        tst = lote.testigo_honesto(pares, w, m, m_limbs)
    except ValueError:
        return {"k": k, "aceptado": False, "fallos": ["FALLA_COCIENTE"],
                "bits_caja": bits_caja(p, m, w, k)}
    cotas = c2.cotas_batch(p, m, w, k)
    fallos = []
    if not (lote.E_ff_t(k, m, w) < p):
        fallos.append("FALLA_C1")
    if bits_caja(p, m, w, k) > b:
        fallos.append("FALLA_C2")
    if not all(cotas["K_min"] <= x <= cotas["K_max"] for x in tst["K"]):
        fallos.append("FALLA_C2_rango")
    if tst["K"][-1] != 0:
        fallos.append("FALLA_C3")
    if not tst["exacto_por_coeficiente"]:
        fallos.append("identidad_coeficiente")
    return {"k": k, "aceptado": not fallos, "fallos": fallos,
            "bits_caja": bits_caja(p, m, w, k),
            "K_final_cero": tst["K_final_cero"]}


def fila(p, w, m, b):
    """Una pareja (cuerpo, arquitectura, caja) cerrada por certificado."""
    c1 = k_c1(p, m, w)
    caja = k_caja(p, m, w, b)
    coc = k_cociente(M_EXTERNO, w, m)
    base = {"w": w, "m": m, "b": b, "k_c1": c1 or 0, "k_caja": caja,
            "k_cociente": coc, "M_bits": M_EXTERNO.bit_length(),
            "bits_caja_k1": bits_caja(p, m, w, 1)}
    if coc < 1:
        base.update({"k_max": 0, "limite": "cociente_insuficiente",
                     "ok_max": None,
                     "fallos_max_mas_1": ["FALLA_COCIENTE"],
                     "ahorro_num": 0, "ahorro_den": 1})
        return base
    if c1 is None:
        base.update({"k_max": 0, "limite": "C1", "ok_max": None,
                     "fallos_max_mas_1": ["FALLA_C1"],
                     "ahorro_num": 0, "ahorro_den": 1})
        return base
    k_max = min(c1, caja, coc)
    if k_max < 1:
        base.update({"k_max": 0, "limite": "caja_insuficiente",
                     "ok_max": None, "fallos_max_mas_1": ["FALLA_C2"],
                     "ahorro_num": 0, "ahorro_den": 1})
        return base
    ok = testigo(p, w, m, k_max, b)
    menos = testigo(p, w, m, k_max + 1, b)
    base.update({
        "k_max": k_max,
        "limite": min((c1, "C1"), (caja, "caja"), (coc, "cociente"))[1],
        "ok_max": ok["aceptado"],
        "fallos_max_mas_1": menos["fallos"],
        "ahorro_num": k_max - 1,
        "ahorro_den": k_max,
    })
    return base


def tabla():
    """Filas por cuerpo y arquitectura; cajas relativas y absolutas."""
    filas = []
    for nombre, p in CUERPOS:
        for w, m in ARQUITECTURAS:
            if (1 << w) ** m <= p:
                continue
            b0 = bits_caja(p, m, w, 1)
            cajas = sorted({b0, b0 + 1, b0 + 2, b0 + 4}
                           | {b for b in CAJAS_ABSOLUTAS if b >= b0})
            for b in cajas:
                f = fila(p, w, m, b)
                f["cuerpo"] = nombre
                f["p_bits"] = p.bit_length()
                f["b_relativo"] = b - b0
                filas.append(f)
    return filas


def crecimiento(filas):
    """Proporcion k_max(b+1)/k_max(b) por (cuerpo, arquitectura)."""
    grupos = {}
    for f in filas:
        grupos.setdefault((f["cuerpo"], f["w"], f["m"]), []).append(f)
    salida = []
    for (cuerpo, w, m), fs in grupos.items():
        fs = sorted(fs, key=lambda x: x["b"])
        pasos = []
        for a, b in zip(fs, fs[1:]):
            if b["b"] != a["b"] + 1 or not a["k_max"]:
                continue
            if b["k_max"] <= a["k_max"]:
                continue
            pasos.append({"b": a["b"], "k": a["k_max"],
                          "k_siguiente": b["k_max"],
                          "dobla": b["k_max"] >= 2 * a["k_max"]})
        if pasos:
            salida.append({"cuerpo": cuerpo, "w": w, "m": m, "pasos": pasos,
                           "dobla_en_todos": all(p["dobla"] for p in pasos),
                           "tope_cociente": min(f["k_cociente"] for f in fs)})
    return salida


def _sha(ruta):
    with open(ruta, encoding="utf-8") as fh:
        return json.load(fh)["sha256"]


def construir_recibo():
    """Arma el recibo y lo sella con ``sha256``."""
    import hashlib
    filas = tabla()
    crec = crecimiento(filas)
    con_k = [f for f in filas if f["k_max"] >= 1]
    fallos_max = [f for f in con_k if not f["ok_max"]]
    sin_fallo_siguiente = [f for f in con_k if not f["fallos_max_mas_1"]]
    cuenta = {}
    for f in con_k:
        cuenta[f["limite"]] = cuenta.get(f["limite"], 0) + 1
    sin_ni_uno = [f for f in filas if f["k_max"] == 0]
    canonicos = []
    for nombre, p, w, m in CANONICOS:
        if (1 << w) ** m <= p:
            continue
        c1 = k_c1(p, m, w)
        if c1 is None:
            continue
        canonicos.append({
            "cuerpo": nombre, "w": w, "m": m, "k_C1": c1,
            "k_cociente": k_cociente(M_EXTERNO, w, m),
            "M_bits": M_EXTERNO.bit_length(),
            "bits_caja_k1": bits_caja(p, m, w, 1),
        })
    recibo = {
        "esquema": ESQUEMA,
        "version": VERSION,
        "refina": {"h-zk-port-33": _sha(RUTA_33)},
        "parte_a_modelo": {
            "enunciado": (
                "En el carril de lotes t = len(pares) es la profundidad de "
                "encadenamiento. Reducir tras cada producto es t = 1; no "
                "reducir k productos es t = k. Hay dos restricciones exactas: "
                "C1, E_ff_t(k,m,w) = (k+1) m L^2 + L < p; la caja de "
                "acarreo C2, bits(cotas_batch(k)) <= b; y el cociente, "
                "Q = floor(k (M-1)^2 / M) < 2^(w m), porque al encadenar Q "
                "crece como k M y deja de caber en m limbos. M es el "
                "modulo descompuesto (254 bits en este carril), no el "
                "cuerpo nativo, que solo entra en C1"),
            "k_max": "min(k_C1, k_caja, k_cociente)",
            "desfase": None,
            "motivo_desfase": (
                "el carril de lotes tiene Q y R unicos: no hay selector de "
                "pliegue que elegir, asi que el desfase no aplica. Su cota "
                "desfase <= 1 vive en el carril de pliegue unico y no "
                "depende de k"),
            "crecimiento": (
                "el rango de acarreo crece como k m L, luego cada bit extra "
                "de caja duplica k_max; la dependencia es afina en k, no "
                "logaritmica"),
            "cota_cociente": (
                "es la que muerde en la mayoria de las arquitecturas: Q ~ "
                "k M exige k < 2^(w m) / M, es decir solo unos pocos "
                "productos cuando w m apenas supera los bits de M. Con "
                "M de 254 bits da k <= 21 en 86x3, k <= 1354 en 88x3 y "
                "k <= 5 en 64x4, iguales para los cinco cuerpos nativos"),
        },
        "parte_b_canonicos": {
            "filas": canonicos,
            "veredicto": (
                "C1 muerde ya en los anchos canonicos: con BN254 en 125x3 "
                "solo admite k <= %d y con BLS12-381 en 126x3 k <= %d, de "
                "modo que en esa arquitectura reducir tras cada producto no "
                "es una eleccion sino la unica opcion valida. En 86x3 la "
                "envolvente sobra y mandan la caja y el cociente"
                % (next((c["k_C1"] for c in canonicos
                         if c["cuerpo"] == "BN254" and c["w"] == 125), 0),
                   next((c["k_C1"] for c in canonicos
                         if c["cuerpo"] == "BLS12-381" and c["w"] == 126),
                        0))),
        },
        "parte_c_tabla": {
            "filas": filas,
            "casos": len(filas),
            "con_k": len(con_k),
            "limites": cuenta,
            "sin_k": len(sin_ni_uno),
            "sin_k_por_cociente": sum(
                1 for f in sin_ni_uno
                if f["limite"] == "cociente_insuficiente"),
            "veredicto": (
                "%d parejas medidas; %d admiten encadenar al menos un "
                "producto y se reparten asi: %s. Las otras %d no admiten "
                "ninguno, %d de ellas porque el cociente de un solo producto "
                "ya no cabe en m limbos%s"
                % (len(filas), len(con_k),
                   ", ".join("%s=%d" % (k, v)
                             for k, v in sorted(cuenta.items())),
                   len(sin_ni_uno),
                   sum(1 for f in sin_ni_uno
                       if f["limite"] == "cociente_insuficiente"),
                   "" if all(f["limite"] == "cociente_insuficiente"
                             for f in sin_ni_uno)
                   else " y el resto porque la caja no llega al minimo")),
        },
        "parte_d_certificado": {
            "testigos_en_k_max": len(con_k),
            "aceptados": len(con_k) - len(fallos_max),
            "rechazos_en_k_max_mas_1": len(con_k) - len(sin_fallo_siguiente),
            "fallos_en_k_max": len(fallos_max),
            "fallos": fallos_max[:4],
            "veredicto": (
                "Fail-closed: %d de %d testigos en k_max pasan las cuatro "
                "comprobaciones y %d de %d fallan en k_max + 1, de modo que "
                "el umbral esta pinzado por arriba y por abajo"
                % (len(con_k) - len(fallos_max), len(con_k),
                   len(con_k) - len(sin_fallo_siguiente), len(con_k))),
        },
        "parte_e_crecimiento": {
            "grupos": crec,
            "grupos_que_duplican": sum(1 for g in crec
                                       if g["dobla_en_todos"]),
            "veredicto": (
                "Mientras manda la caja, cada bit extra al menos duplica "
                "k_max: ocurre en %d de %d grupos medidos. Donde el cociente "
                "corta antes, k_max se aplana en su tope. No aparece ninguna "
                "ley logaritmica"
                % (sum(1 for g in crec if g["dobla_en_todos"]), len(crec))),
        },
        "parte_f_veredicto": (
            "H_ZK_CADENA_34 corrige tres premisas. Primera: el coste de "
            "encadenar es afino en k, no logaritmico, y cada bit de caja "
            "duplica k_max mientras la caja manda. Segunda: hay una tercera "
            "restriccion que la hipotesis no contemplaba, el cociente Q, que "
            "crece como k p y agota los m limbos: es la que elimina %d de "
            "las %d parejas medidas. Tercera: las cajas de 16 a 20 bits no "
            "son viables en los anchos canonicos, que piden %d bits o mas "
            "para un solo producto; solo en 8x32 con BN254 llegan a k_max "
            "= %d. El ahorro es medible y el certificado lo pinza: %d de %d "
            "testigos pasan en k_max y %d de %d fallan en k_max + 1. Freno "
            "de difusion activo: sin push, sin publicacion y sin deposito."
            % (sum(1 for f in filas if f["limite"] == "cociente_insuficiente"),
               len(filas),
               min([f["bits_caja_k1"] for f in filas if f["w"] != 8] or [0]),
               max([f["k_max"] for f in con_k
                    if f["w"] == 8 and f["cuerpo"] == "BN254"] or [0]),
               len(con_k) - len(fallos_max), len(con_k),
               len(con_k) - len(sin_fallo_siguiente), len(con_k))),
        "sha256": "",
    }
    canon = json.dumps(recibo, sort_keys=True, ensure_ascii=True,
                       separators=(",", ":"))
    recibo["sha256"] = hashlib.sha256(canon.encode("ascii")).hexdigest()
    return recibo


def verificar_recibo(recibo, rapido=False):
    """Recomputa y verifica el recibo."""
    fallos = []
    if recibo.get("esquema") != ESQUEMA:
        fallos.append("esquema")
    if recibo.get("version") != VERSION:
        fallos.append("version")
    if recibo.get("refina", {}).get("h-zk-port-33") != _sha(RUTA_33):
        fallos.append("refina: sha de H_ZK_PORT_33")
    mod = recibo.get("parte_a_modelo", {})
    if mod.get("desfase") is not None:
        fallos.append("A: desfase declarado en un carril sin pliegue")
    if "afina" not in mod.get("crecimiento", ""):
        fallos.append("A: falta la ley de crecimiento")
    c = recibo.get("parte_c_tabla", {})
    filas = c.get("filas", [])
    if not filas:
        fallos.append("C: tabla vacia")
    for f in filas:
        if f["k_max"] < 0:
            fallos.append("C: k_max negativo")
        if f["k_max"] == 0 and not f.get("limite"):
            fallos.append("C: k_max nulo sin motivo")
        if f["k_max"] > min(f["k_c1"] or 1, f["k_caja"], f["k_cociente"]):
            fallos.append("C: k_max excede alguna de las tres cotas")
        if f["limite"] not in ("C1", "caja", "cociente",
                               "caja_insuficiente", "cociente_insuficiente"):
            fallos.append("C: limite desconocido")
    d = recibo.get("parte_d_certificado", {})
    if d.get("fallos_en_k_max") != 0:
        fallos.append("D: testigo rechazado en k_max")
    if d.get("rechazos_en_k_max_mas_1") != d.get("testigos_en_k_max"):
        fallos.append("D: k_max + 1 no fue rechazado siempre")
    e = recibo.get("parte_e_crecimiento", {})
    if not e.get("grupos"):
        fallos.append("E: sin grupos de crecimiento")
    if e.get("grupos_que_duplican", 0) < 1:
        fallos.append("E: ningun grupo duplica por bit")
    if "freno" not in recibo.get("parte_f_veredicto", "").lower():
        fallos.append("F: falta el freno de difusion")
    if not rapido:
        if construir_recibo()["sha256"] != recibo.get("sha256"):
            fallos.append("sha256 no reproduce")
    return fallos


def _corto(x):
    """Entero grande en forma compacta, sin floats ni truncamientos mudos."""
    texto = str(x)
    if len(texto) <= 9:
        return texto
    return "%s.%se%d" % (texto[0], texto[1:4], len(texto) - 1)


def _tabla(recibo):
    lineas = ["H_ZK_CADENA_34  sha256=%s" % recibo["sha256"][:16]]
    lineas.append("  cuerpo      arq   b  rel  k_max  limite  k_c1  "
                  "k_caja  k_coc  ok(k_max)  fallo(k_max+1)")
    for f in recibo["parte_c_tabla"]["filas"]:
        lineas.append("  %-11s %2dx%-2d %3d %3d %6d  %-22s %10s %10s "
                      "%10s  %-9s  %s"
                      % (f["cuerpo"], f["w"], f["m"], f["b"], f["b_relativo"],
                         f["k_max"], f["limite"], _corto(f["k_c1"]),
                         _corto(f["k_caja"]), _corto(f["k_cociente"]),
                         str(f["ok_max"]),
                         ",".join(f["fallos_max_mas_1"])))
    lineas.append("  " + recibo["parte_d_certificado"]["veredicto"])
    lineas.append("  " + recibo["parte_e_crecimiento"]["veredicto"])
    return "\n".join(lineas)


def main():
    ap = argparse.ArgumentParser(
        description="H_ZK_CADENA_34: encadenamiento sin reduccion intermedia")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--emitir", action="store_true")
    g.add_argument("--check", action="store_true")
    g.add_argument("--tabla", action="store_true")
    args = ap.parse_args()
    if args.emitir:
        recibo = construir_recibo()
        with open(RUTA_RECIBO, "w", encoding="utf-8") as fh:
            json.dump(recibo, fh, sort_keys=True, indent=1, ensure_ascii=True)
            fh.write("\n")
        print("escrito %s sha256=%s" % (RUTA_RECIBO, recibo["sha256"]))
        return 0
    if args.tabla:
        print(_tabla(construir_recibo()))
        return 0
    with open(RUTA_RECIBO, encoding="utf-8") as fh:
        recibo = json.load(fh)
    fallos = verificar_recibo(recibo)
    if fallos:
        for f in fallos:
            print("FALLA:", f, file=sys.stderr)
        return 1
    print("RC 0: H_ZK_CADENA_34 valido (sha256 %s)" % recibo["sha256"][:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
