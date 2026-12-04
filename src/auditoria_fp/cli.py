"""Interfaz de linea de comandos de auditoria_fp."""

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile

from .casos import casos
from .colisiones import decidir
from .recibo import (NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo,
                     escribir_artefactos, json_canonico, leer_recibo,
                     verificar_recibo)
from .verificador import TEXTO_VERIFICADOR_CIRCUITO


def _salida(mensaje):
    print(mensaje)


def _ejecutar_verificador(ruta_verificador, ruta_recibo):
    entorno = dict(os.environ)
    entorno["PYTHONDONTWRITEBYTECODE"] = "1"
    proceso = subprocess.run(
        [sys.executable, "-B", ruta_verificador, ruta_recibo],
        capture_output=True, text=True, env=entorno)
    return proceso.returncode, proceso.stdout + proceso.stderr


def generar(directorio):
    recibo = escribir_artefactos(directorio)
    _salida("generado: %s" % os.path.join(directorio, NOMBRE_RECIBO))
    _salida("generado: %s" % os.path.join(directorio, NOMBRE_VERIFICADOR))
    _salida("sha256: %s" % recibo["sha256"])
    return 0


def verificar(directorio):
    ruta_recibo = os.path.join(directorio, NOMBRE_RECIBO)
    ruta_verificador = os.path.join(directorio, NOMBRE_VERIFICADOR)
    if not os.path.isfile(ruta_recibo) or not os.path.isfile(ruta_verificador):
        _salida("RC 1: faltan artefactos en %s" % os.path.abspath(directorio))
        return 1
    try:
        recibo = leer_recibo(ruta_recibo)
    except (OSError, ValueError):
        _salida("RC 1: recibo ilegible")
        return 1
    fallos = verificar_recibo(recibo)
    rc, salida = _ejecutar_verificador(ruta_verificador, ruta_recibo)
    if fallos:
        _salida("RC 1: verificacion en proceso con %d fallo(s)" % len(fallos))
        for fallo in fallos:
            _salida("  - %s" % fallo)
    if rc != 0:
        _salida("RC 1: verificador autonomo con RC %d" % rc)
        for linea in salida.strip().splitlines():
            _salida("  %s" % linea)
    if fallos or rc != 0:
        return 1
    _salida("RC 0: recibo y verificador autonomo validos (sha256 %s)"
            % recibo["sha256"][:16])
    return 0


def _mutar_un_byte(texto):
    marca = '"sha256": "'
    posicion = texto.find(marca)
    if posicion < 0:
        return None
    inicio = posicion + len(marca)
    original = texto[inicio]
    sustituto = "0" if original != "0" else "1"
    return texto[:inicio] + sustituto + texto[inicio + 1:]


def mutacion(directorio):
    ruta_recibo = os.path.join(directorio, NOMBRE_RECIBO)
    ruta_verificador = os.path.join(directorio, NOMBRE_VERIFICADOR)
    if not os.path.isfile(ruta_recibo) or not os.path.isfile(ruta_verificador):
        _salida("RC 1: faltan artefactos; ejecute --generar primero")
        return 1
    with open(ruta_recibo, "r", encoding="utf-8") as f:
        texto = f.read()
    mutado = _mutar_un_byte(texto)
    if mutado is None:
        _salida("RC 1: no se encontro el campo sha256")
        return 1
    cambios = sum(1 for a, b in zip(texto, mutado) if a != b)
    if cambios != 1 or len(texto) != len(mutado):
        _salida("RC 1: la mutacion no fue de exactamente un byte")
        return 1
    with tempfile.TemporaryDirectory() as temporal:
        ruta_mutada = os.path.join(temporal, NOMBRE_RECIBO)
        ruta_copia = os.path.join(temporal, NOMBRE_VERIFICADOR)
        with open(ruta_mutada, "w", encoding="utf-8", newline="\n") as f:
            f.write(mutado)
        shutil.copyfile(ruta_verificador, ruta_copia)
        rc, salida = _ejecutar_verificador(ruta_copia, ruta_mutada)
        try:
            recibo_mutado = json.loads(mutado)
            fallos = verificar_recibo(recibo_mutado)
        except ValueError:
            fallos = ["JSON mutado ilegible"]
    if rc != 1:
        _salida("RC 1: el verificador autonomo no detecto la mutacion (RC %d)"
                % rc)
        return 1
    if not any("sha256" in fallo for fallo in fallos):
        _salida("RC 1: la verificacion en proceso no detecto el sha256")
        return 1
    _salida("RC 0: mutacion de 1 byte detectada por ambas vias")
    return 0


def self_test(directorio):
    fallos = []
    recibo = construir_recibo()
    problemas = verificar_recibo(recibo)
    if problemas:
        fallos.extend(problemas)
    if json_canonico(construir_recibo()) != json_canonico(recibo):
        fallos.append("la construccion del recibo no es determinista")
    por_nombre = {caso["nombre"]: caso for caso in casos()}
    decision = decidir(por_nombre["vulnerable_lineal"]["circuito"])
    if decision.get("nivel") != "colision":
        fallos.append("el caso vulnerable no exhibe colision")
    if not decision.get("testigo_colision"):
        fallos.append("la colision vulnerable no incluye testigo")
    blindado = por_nombre["blindado_booleano"]
    decision = decidir(blindado["circuito"], blindado["dominio"])
    if decision.get("nivel") != "unico_global":
        fallos.append("el caso blindado no certifica unicidad en su dominio")
    if decision.get("soluciones") != 1:
        fallos.append("el dominio blindado no tiene una sola solucion")
    hensel = recibo["hensel"]
    if hensel["unico"]["verificado"] is not True:
        fallos.append("el levantamiento unico de Hensel no verifica")
    if hensel["unico"]["raices_congruentes"] != 1:
        fallos.append("el levantamiento unico no es unico")
    if hensel["multiple"]["raices_mod_pk"] != hensel["p"]:
        fallos.append("la raiz multiple no tiene p levantamientos")
    with tempfile.TemporaryDirectory() as uno:
        with tempfile.TemporaryDirectory() as dos:
            recibo_uno = escribir_artefactos(uno)
            recibo_dos = escribir_artefactos(dos)
            texto_uno = json_canonico(recibo_uno)
            texto_dos = json_canonico(recibo_dos)
            if texto_uno != texto_dos:
                fallos.append("la doble emision del recibo difiere")
            with open(os.path.join(uno, NOMBRE_VERIFICADOR), "r",
                      encoding="utf-8") as f:
                verificar_uno = f.read()
            with open(os.path.join(dos, NOMBRE_VERIFICADOR), "r",
                      encoding="utf-8") as f:
                verificar_dos = f.read()
            if verificar_uno != verificar_dos:
                fallos.append("la doble emision del verificador difiere")
            if verificar_uno != TEXTO_VERIFICADOR_CIRCUITO:
                fallos.append("el verificador emitido no coincide con el texto")
            rc, salida = _ejecutar_verificador(
                os.path.join(uno, NOMBRE_VERIFICADOR),
                os.path.join(uno, NOMBRE_RECIBO))
            if rc != 0:
                fallos.append("el verificador autonomo fallo: %s"
                              % salida.strip())
            with open(os.path.join(uno, NOMBRE_RECIBO), "r",
                      encoding="utf-8") as f:
                texto = f.read()
            mutado = _mutar_un_byte(texto)
            if mutado is None:
                fallos.append("no se pudo mutar el recibo")
            else:
                ruta_mutada = os.path.join(uno, "mutado.json")
                with open(ruta_mutada, "w", encoding="utf-8",
                          newline="\n") as f:
                    f.write(mutado)
                rc_mutado, _ = _ejecutar_verificador(
                    os.path.join(uno, NOMBRE_VERIFICADOR), ruta_mutada)
                if rc_mutado != 1:
                    fallos.append("el verificador no rechazo la mutacion")
                if not any("sha256" in fallo
                           for fallo in verificar_recibo(json.loads(mutado))):
                    fallos.append("la mutacion no rompe el sha256")
    if fallos:
        _salida("RC 1: self-test con %d fallo(s)" % len(fallos))
        for fallo in fallos:
            _salida("  - %s" % fallo)
        return 1
    _salida("RC 0: self-test completo")
    _salida("  casos: %d" % len(recibo["casos"]))
    _salida("  sha256: %s" % recibo["sha256"])
    return 0


def main(argv):
    parser = argparse.ArgumentParser(
        prog="auditoria_fp.py",
        description="Auditoria exacta de circuitos R1CS sobre F_p.")
    grupo = parser.add_mutually_exclusive_group(required=True)
    grupo.add_argument("--generar", action="store_true",
                       help="emite el recibo y el verificador autonomo")
    grupo.add_argument("--json", action="store_true",
                       help="imprime el recibo canonico")
    grupo.add_argument("--verificar", action="store_true",
                       help="verifica los artefactos emitidos")
    grupo.add_argument("--mutacion", action="store_true",
                       help="comprueba que 1 byte mutado da RC 1")
    grupo.add_argument("--self-test", action="store_true",
                       help="ejecuta el control interno completo")
    parser.add_argument("--directorio", default=".",
                        help="directorio de los artefactos (por defecto .)")
    args = parser.parse_args(argv)
    if args.generar:
        return generar(args.directorio)
    if args.json:
        sys.stdout.write(json_canonico(construir_recibo()))
        return 0
    if args.verificar:
        return verificar(args.directorio)
    if args.mutacion:
        return mutacion(args.directorio)
    return self_test(args.directorio)
