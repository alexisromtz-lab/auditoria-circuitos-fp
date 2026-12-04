"""Construccion, sellado y verificacion del recibo deterministico."""

import hashlib
import json
import os

from . import __version__
from .casos import P, casos
from .colisiones import decidir
from .hensel import certificado_unico, contar_raices
from .verificador import TEXTO_VERIFICADOR_CIRCUITO

ESQUEMA = "auditoria-circuitos-fp/recibo-v1"
NOMBRE_RECIBO = "RECIBO_CIRCUITO_FP.json"
NOMBRE_VERIFICADOR = "verificar_circuito_autonomo.py"


def json_canonico(obj):
    return json.dumps(obj, indent=2, sort_keys=True,
                      ensure_ascii=False) + "\n"


def sha256_texto(texto):
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def sha256_canonico(obj):
    base = {k: v for k, v in obj.items() if k != "sha256"}
    return sha256_texto(json_canonico(base))


def sellar(recibo):
    base = {k: v for k, v in recibo.items() if k != "sha256"}
    base["sha256"] = sha256_canonico(base)
    return base


def _dominio_a_json(dominio):
    if dominio is None:
        return None
    return [[j, list(dominio[j])] for j in sorted(dominio)]


def _dominio_desde_json(dominio):
    if dominio is None:
        return None
    return {j: list(valores) for j, valores in dominio}


def _problemas_tipos(obj, ruta="recibo"):
    fallos = []
    if isinstance(obj, bool) or isinstance(obj, int) or isinstance(obj, str) or obj is None:
        return fallos
    if isinstance(obj, float):
        fallos.append("%s: hay un float" % ruta)
        return fallos
    if isinstance(obj, list):
        for i, valor in enumerate(obj):
            fallos.extend(_problemas_tipos(valor, "%s[%d]" % (ruta, i)))
        return fallos
    if isinstance(obj, dict):
        for clave, valor in obj.items():
            fallos.extend(_problemas_tipos(valor, "%s.%s" % (ruta, clave)))
        return fallos
    fallos.append("%s: tipo no admitido" % ruta)
    return fallos


def construir_hensel():
    """Dos controles: levantamiento unico y raiz multiple contada."""
    p, k, a, c = 101, 2, 7, 3
    # El termino constante se desplaza por p: la raiz 7 anula modulo p pero
    # no como entero, de modo que el levantamiento a p^2 no es trivial.
    coefs_unico = [-(a * a + c * a) + p, c, 1]
    unico = certificado_unico(coefs_unico, p, k, a)
    coefs_multiple = [a * a, -2 * a, 1]
    return {
        "p": p,
        "k": k,
        "unico": {
            "coefs": coefs_unico,
            "raiz_mod_p": a,
            "raiz_mod_pk": unico["raiz_mod_pk"],
            "raices_congruentes": unico["raices_congruentes"],
            "verificado": unico["verificado"],
        },
        "multiple": {
            "coefs": coefs_multiple,
            "raiz_mod_p": a,
            "raices_mod_pk": contar_raices(coefs_multiple, p, k),
        },
    }


def construir_recibo():
    entradas = []
    for caso in casos():
        resultado = decidir(caso["circuito"], caso["dominio"])
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "circuito": caso["circuito"],
            "dominio": _dominio_a_json(caso["dominio"]),
            "resultado": resultado,
        })
    recibo = {
        "esquema": ESQUEMA,
        "version": __version__,
        "p": P,
        "casos": entradas,
        "hensel": construir_hensel(),
    }
    return sellar(recibo)


def verificar_recibo(recibo):
    """Verificacion en proceso contra una recomputacion completa."""
    fallos = []
    if not isinstance(recibo, dict):
        return ["el recibo no es un objeto JSON"]
    fallos.extend(_problemas_tipos(recibo))
    if recibo.get("esquema") != ESQUEMA:
        fallos.append("esquema desconocido")
    if recibo.get("version") != __version__:
        fallos.append("version distinta de %s" % __version__)
    declarado = recibo.get("sha256")
    if not isinstance(declarado, str) or len(declarado) != 64:
        fallos.append("sha256 ausente o mal formado")
    elif declarado != sha256_canonico(recibo):
        fallos.append("sha256 no recomputa (mutacion de bytes)")
    esperados = {caso["nombre"]: caso for caso in casos()}
    vistos = []
    entradas = recibo.get("casos")
    if not isinstance(entradas, list):
        fallos.append("casos ausentes")
        entradas = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("caso no es objeto")
            continue
        nombre = entrada.get("nombre")
        vistos.append(nombre)
        esperado = esperados.get(nombre)
        if esperado is None:
            fallos.append("caso desconocido %r" % (nombre,))
            continue
        if entrada.get("circuito") != esperado["circuito"]:
            fallos.append("%s: el circuito no coincide con el canonico" % nombre)
            continue
        if entrada.get("dominio") != _dominio_a_json(esperado["dominio"]):
            fallos.append("%s: el dominio no coincide con el canonico" % nombre)
            continue
        decision = decidir(esperado["circuito"], esperado["dominio"])
        if entrada.get("resultado") != decision:
            fallos.append("%s: el resultado no recomputa" % nombre)
    if sorted(vistos) != sorted(esperados):
        fallos.append("faltan o sobran casos")
    if recibo.get("hensel") != construir_hensel():
        fallos.append("hensel no recomputa")
    return fallos


def escribir_artefactos(directorio="."):
    recibo = construir_recibo()
    ruta_recibo = os.path.join(directorio, NOMBRE_RECIBO)
    ruta_verificador = os.path.join(directorio, NOMBRE_VERIFICADOR)
    with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
        f.write(json_canonico(recibo))
    with open(ruta_verificador, "w", encoding="utf-8", newline="\n") as f:
        f.write(TEXTO_VERIFICADOR_CIRCUITO)
    return recibo


def leer_recibo(ruta):
    with open(ruta, "r", encoding="utf-8") as f:
        return json.load(f)
