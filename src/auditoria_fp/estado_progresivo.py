"""Estado progresivo compacto del ciclo ZK (H_ZK_84).

El estado no repite el recibo completo: guarda una cadena de veinte entradas,
una por hipotesis, cada una con su indice, su titulo, la seccion teorica que
la documenta, la clave del recibo que la materializa y el hash canonico de la
entrada anterior. La raiz de la cadena es el hash de la ultima entrada.

La construccion es puramente determinista: no hay marcas de tiempo, rutas
absolutas ni aleatoriedad. El archivo ``ESTADO_PROGRESIVO_ZK.json`` es la
version compacta que se escribe junto al recibo, y la guardia documental
comprueba que el estado en disco coincide con el recomputado y que
``README.md`` y ``TEORIA_CIRCUITOS_FP.md`` citan la version, el esquema y las
veinte leyes del ciclo.
"""

import hashlib
import json
import os

from . import __version__

#: Esquema que el estado declara; debe coincidir con el del recibo.
ESQUEMA_ESTADO = "auditoria-circuitos-fp/recibo-v220"

#: Nombre del archivo compacto que se escribe junto al recibo.
NOMBRE_ESTADO = "ESTADO_PROGRESIVO_ZK.json"

#: Cadena inicial: 64 ceros, sin depender de ningun hash externo.
CADENA_INICIAL = "0" * 64

#: ``(hito, titulo, seccion, clave_recibo)`` de las veinte hipotesis.
HITOS = (
    ("H_ZK_81", "Forma normal de Smith rectangular del jacobiano R1CS",
     "81", "r1cs_smith"),
    ("H_ZK_82", "Quemado de Dhar y dualidad de Tutte",
     "82", "sandpile_dhar"),
    ("H_ZK_83", "Auditor externo de R1CS con jacobiano entero",
     "83", "auditoria_externa"),
    ("H_ZK_84", "Estado progresivo compacto y guardia documental",
     "84", "estado_progresivo"),
    ("H_ZK_85", "Tres capas de sonoridad y grados de libertad",
     "85", "sonoridad_dof"),
    ("H_ZK_86", "Reticulo de interfaz y frontera c_i contra k",
     "86", "reticulo_interfaz"),
    ("H_ZK_87", "Dualidad planar y ley de unos",
     "87", "dualidad_unos"),
    ("H_ZK_88", "Espectro 2-adico y exponente del hipercubo",
     "88", "hipercubo_sandpile"),
    ("H_ZK_89", "Solucionador exacto del cono isotropo",
     "89", "cono_isotropo"),
    ("H_ZK_90", "Holonomia de ciclos de gadgets y torsion ciclica",
     "90", "holonomia_gadgets"),
    ("H_ZK_91", "Dualidad de matroides regulares no planares",
     "91", "matroide_dual"),
    ("H_ZK_92", "Interseccion de conicas y cono isotropo en k_p = 3",
     "92", "interseccion_conicas"),
    ("H_ZK_93", "Torsion global de redes de gadgets",
     "93", "red_gadgets"),
    ("H_ZK_94", "Obstruccion de paridad y autodualidad de matroides",
     "94", "autodualidad"),
    ("H_ZK_95", "Recuento proyectivo exacto del cono cuadratico",
     "95", "cono_cuadratico"),
    ("H_ZK_96", "Factorizacion de menores y frontera de Delta_ciclo",
     "96", "holonomia_red"),
    ("H_ZK_97", "Matroide ortogonal explicito y determinante apilada",
     "97", "matroide_ortogonal"),
    ("H_ZK_98", "Restriccion cristalografica phi(n) <= d",
     "98", "cristalografia"),
    ("H_ZK_99", "Gauss-Bonnet discreto y el 12 de los fullerenos",
     "99", "gauss_bonnet"),
    ("H_ZK_100", "Modulo de frecuencias Z[phi]^2 y escision por 5",
     "100", "aureo"),
    ("H_ZK_101", "Anchura afin y puente de Legendre",
     "101", "anchura_afin"),
    ("H_ZK_102", "Conicas afines y muro de genero",
     "102", "conicas_afines"),
    ("H_ZK_103", "Canarios de flujo de Tutte",
     "103", "flujo_tutte"),
)


def json_canonico(obj):
    return json.dumps(obj, indent=2, sort_keys=True,
                      ensure_ascii=False) + "\n"


def sha256_canonico(obj):
    base = {clave: valor for clave, valor in obj.items()
            if clave != "hash"}
    return hashlib.sha256(
        json_canonico(base).encode("utf-8")).hexdigest()


def _cuerpo(indice, hito, titulo, seccion, clave, previo):
    return {
        "indice": indice,
        "hito": hito,
        "titulo": titulo,
        "seccion": seccion,
        "clave_recibo": clave,
        "hash_previo": previo,
    }


def construir_estado_progresivo():
    """H_ZK_84: cadena compacta de las hipotesis del ciclo."""
    previo = CADENA_INICIAL
    entradas = []
    for indice, (hito, titulo, seccion, clave) in enumerate(HITOS, 1):
        cuerpo = _cuerpo(indice, hito, titulo, seccion, clave, previo)
        digest = sha256_canonico(cuerpo)
        entradas.append(dict(cuerpo, hash=digest))
        previo = digest
    estado = {
        "version": __version__,
        "esquema": ESQUEMA_ESTADO,
        "cadena": "sha256",
        "total": len(entradas),
        "hitos": entradas,
        "raiz": previo,
        "verificado": True,
    }
    _comprobar_estado(estado)
    return estado


def _comprobar_estado(estado):
    if estado.get("version") != __version__:
        raise AssertionError("el estado no cita la version vigente")
    if estado.get("esquema") != ESQUEMA_ESTADO:
        raise AssertionError("el estado no cita el esquema vigente")
    entradas = estado.get("hitos")
    if not isinstance(entradas, list) or len(entradas) != len(HITOS):
        raise AssertionError("el estado no tiene las entradas del ciclo")
    previo = CADENA_INICIAL
    for indice, (entrada, hito) in enumerate(zip(entradas, HITOS), 1):
        cuerpo = _cuerpo(indice, hito[0], hito[1], hito[2], hito[3], previo)
        if any(entrada.get(clave) != valor
               for clave, valor in cuerpo.items()):
            raise AssertionError("la entrada %d no es canonica" % indice)
        if entrada.get("hash") != sha256_canonico(cuerpo):
            raise AssertionError("la entrada %d no sella su cuerpo" % indice)
        previo = entrada["hash"]
    if estado.get("raiz") != previo:
        raise AssertionError("la raiz no es el ultimo eslabon")
    if estado.get("total") != len(HITOS):
        raise AssertionError("el total no coincide con las entradas")


def escribir_estado_progresivo(directorio="."):
    """Escribe ``ESTADO_PROGRESIVO_ZK.json`` de forma determinista."""
    estado = construir_estado_progresivo()
    ruta = os.path.join(directorio, NOMBRE_ESTADO)
    with open(ruta, "w", encoding="utf-8", newline="\n") as archivo:
        archivo.write(json_canonico(estado))
    return estado


def leer_estado_progresivo(directorio="."):
    ruta = os.path.join(directorio, NOMBRE_ESTADO)
    with open(ruta, "r", encoding="utf-8") as archivo:
        return json.load(archivo)


def verificar_guardia_documental(directorio="."):
    """H_ZK_84: contraste del estado compacto con los documentos.

    Comprueba tres cosas sin red ni marcas de tiempo:

    * ``ESTADO_PROGRESIVO_ZK.json`` coincide con el estado recomputado;
    * ``README.md`` y ``TEORIA_CIRCUITOS_FP.md`` citan la version y el
      esquema vigentes, y las veinte leyes del ciclo;
    * la teoria conserva una seccion por cada ley del ciclo.
    """
    problemas = []
    estado = construir_estado_progresivo()
    ruta_estado = os.path.join(directorio, NOMBRE_ESTADO)
    try:
        with open(ruta_estado, "r", encoding="utf-8") as archivo:
            en_disco = json.load(archivo)
    except OSError:
        problemas.append("falta %s" % NOMBRE_ESTADO)
    else:
        if en_disco != estado:
            problemas.append("%s no coincide con el estado" % NOMBRE_ESTADO)
    documentos = ("README.md", "TEORIA_CIRCUITOS_FP.md")
    for documento in documentos:
        ruta = os.path.join(directorio, documento)
        try:
            with open(ruta, "r", encoding="utf-8") as archivo:
                texto = archivo.read()
        except OSError:
            problemas.append("falta %s" % documento)
            continue
        if __version__ not in texto:
            problemas.append("%s no cita la version %s"
                             % (documento, __version__))
        if ESQUEMA_ESTADO not in texto:
            problemas.append("%s no cita el esquema %s"
                             % (documento, ESQUEMA_ESTADO))
        for hito in HITOS:
            if hito[0] not in texto:
                problemas.append("%s no menciona %s"
                                 % (documento, hito[0]))
    teoria = os.path.join(directorio, "TEORIA_CIRCUITOS_FP.md")
    try:
        with open(teoria, "r", encoding="utf-8") as archivo:
            texto_teoria = archivo.read()
    except OSError:
        texto_teoria = ""
    for hito in HITOS:
        if ("## %s." % hito[2]) not in texto_teoria:
            problemas.append("TEORIA_CIRCUITOS_FP.md sin la seccion %s"
                             % hito[2])
    return {
        "version": __version__,
        "esquema": ESQUEMA_ESTADO,
        "raiz": estado["raiz"],
        "documentos": list(documentos),
        "problemas": problemas,
        "verificado": not problemas,
    }
