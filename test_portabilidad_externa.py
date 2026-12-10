#!/usr/bin/env python3
"""Prueba de portabilidad S1a/S2 en un entorno limpio.

Copia el kit sellado a un directorio temporal fuera del repositorio,
ejecuta ``recibos.py --check`` y ``sellar_entrega.py --check`` con
``python3 -B``, compara los ``sha256`` bit a bit y borra el directorio
temporal al terminar.

Solo ``int``, sin ``float``, sin red y sin reloj.
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

RAIZ = os.path.dirname(os.path.abspath(__file__))
RUTA_ENTREGA = os.path.join(RAIZ, "ENTREGA_S1A.json")


def sha256_archivo(ruta):
    """sha256 de un archivo leido en bloques."""
    digest = hashlib.sha256()
    with open(ruta, "rb") as f:
        for bloque in iter(lambda: f.read(1 << 20), b""):
            digest.update(bloque)
    return digest.hexdigest()


def leer_manifiesto():
    """Lee el manifiesto de entrega y devuelve sus rutas relativas."""
    with open(RUTA_ENTREGA, "r", encoding="utf-8") as f:
        manifiesto = json.load(f)
    return [entrada["ruta"] for entrada in manifiesto["archivos"]]


def copiar_kit(destino):
    """Copia el manifiesto y todos los archivos que sella."""
    rutas = leer_manifiesto()
    for relativa in rutas + ["ENTREGA_S1A.json"]:
        origen = os.path.join(RAIZ, relativa)
        destino_ruta = os.path.join(destino, relativa)
        os.makedirs(os.path.dirname(destino_ruta), exist_ok=True)
        shutil.copyfile(origen, destino_ruta)
    return rutas + ["ENTREGA_S1A.json"]


def ejecutar(directorio, *argumentos):
    """Ejecuta un comando del kit con bytecode desactivado."""
    entorno = os.environ.copy()
    entorno["PYTHONDONTWRITEBYTECODE"] = "1"
    return subprocess.run(
        [sys.executable, "-B"] + list(argumentos),
        cwd=directorio,
        env=entorno,
        capture_output=True,
        text=True,
        check=False,
    )


def hashes(directorio, rutas):
    """Mapa ruta -> sha256 para un conjunto de archivos."""
    return {relativa: sha256_archivo(os.path.join(directorio, relativa))
            for relativa in rutas}


def main():
    temporal = tempfile.mkdtemp(prefix="s1a_portabilidad_")
    raiz_abs = os.path.abspath(RAIZ)
    temporal_abs = os.path.abspath(temporal)
    if os.path.commonpath([raiz_abs, temporal_abs]) == raiz_abs:
        print("RC 1: el temporal no esta fuera del repositorio")
        return 1

    print("temporal: %s (fuera del repositorio)" % temporal)
    fallos = []
    codigo = 0
    try:
        rutas = copiar_kit(temporal)
        origen = hashes(RAIZ, rutas)
        copia_antes = hashes(temporal, rutas)
        for relativa in rutas:
            if origen[relativa] != copia_antes[relativa]:
                fallos.append("%s: la copia no coincide con el original"
                              % relativa)

        comandos = (
            ("recibos.py --check", ("recibos.py", "--check")),
            ("sellar_entrega.py --check",
             ("sellar_entrega.py", "--check")),
            ("lessthan64_goldilocks.py --check",
             ("goldilocks_lessthan64/lessthan64_goldilocks.py", "--check")),
        )
        for nombre, argumentos in comandos:
            resultado = ejecutar(temporal, *argumentos)
            print("--- %s ---" % nombre)
            if resultado.stdout:
                print(resultado.stdout.strip())
            if resultado.returncode != 0:
                fallos.append("%s: RC %d" % (nombre, resultado.returncode))
                if resultado.stderr:
                    print(resultado.stderr.strip())

        copia_despues = hashes(temporal, rutas)
        for relativa in rutas:
            if copia_antes[relativa] != copia_despues[relativa]:
                fallos.append("%s: los comandos modificaron el archivo"
                              % relativa)

        for directorio, _, _ in os.walk(temporal):
            if os.path.basename(directorio) == "__pycache__":
                fallos.append("se creo __pycache__ en %s" % directorio)

        print("archivo                                        sha256")
        for relativa in rutas:
            print("%-46s %s" % (relativa, copia_antes[relativa][:16]))

        if fallos:
            print("RC 1: portabilidad S1a/S2 con %d fallo(s)" % len(fallos))
            for fallo in fallos:
                print("  - %s" % fallo)
            codigo = 1
        else:
            print("RC 0: portabilidad S1a/S2 verificada bit a bit")
    finally:
        shutil.rmtree(temporal, ignore_errors=True)

    if os.path.exists(temporal):
        print("RC 1: no se pudo borrar el temporal %s" % temporal)
        return 1
    print("temporal borrado: %s" % temporal)
    return codigo


if __name__ == "__main__":
    sys.exit(main())
