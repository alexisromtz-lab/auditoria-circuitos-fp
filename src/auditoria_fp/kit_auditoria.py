"""Emisor y verificador del kit portatil de auditoria B2B (H_ZK_49).

El kit es un directorio autocontenido y determinista:

* ``verificar_kit.py``: verificador autonomo sin dependencias del paquete;
* ``fixtures/``: los seis ficheros ``.r1cs``/``.sym``/``.wtns`` de los casos
  sellado (RC 0) y forjable (RC 2) de H_ZK_48;
* ``reporte.json``: clasificacion y digests de cada fixture;
* ``reporte.sarif``: SARIF v2.1.0 con un resultado por fixture;
* ``SHA256SUMS``: digests de todos los anteriores, anclados en el hash que
  embebe ``verificar_kit.py``.

Cualquier mutacion de un byte en un fixture, el reporte, el SARIF o el
``SHA256SUMS`` hace que el verificador devuelva ``RC 1``.
"""

import hashlib
import json
import os
import subprocess
import sys

from . import __version__
from .r1cs_binario import (auditar_tutte_flujo_sin_ceros_r1cs,
                           construir_tutte_flujo_sin_ceros_r1cs_bn254)

ESQUEMA_KIT = "auditoria-circuitos-fp/kit-v23"
NOMBRE_VERIFICADOR_KIT = "verificar_kit.py"
NOMBRE_REPORTE = "reporte.json"
NOMBRE_SARIF = "reporte.sarif"
NOMBRE_SUMAS = "SHA256SUMS"
DIRECTORIO_FIXTURES = "fixtures"

FIXTURES_KIT = (
    ("tutte_flujo_sin_ceros_sellada_bn254", True),
    ("tutte_flujo_sin_ceros_forjable_bn254", False),
)

_PLANTILLA_VERIFICADOR = '''#!/usr/bin/env python3
"""Verificador autonomo del kit de auditoria B2B (H_ZK_49).

No importa el paquete ``auditoria_fp``: comprueba la integridad de
``SHA256SUMS`` contra el ancla embebida, verifica cada fichero y valida la
estructura de ``reporte.json`` y ``reporte.sarif``. Devuelve RC 0 si el kit
esta intacto y RC 1 ante cualquier mutacion.
"""

import hashlib
import json
import os
import sys

ANCLA_SHA256SUMS = "@ANCLA@"
ESQUEMA_KIT = "@ESQUEMA@"
VERSION_KIT = "@VERSION@"
NOMBRE_SUMAS = "@SUMAS@"

FIXTURES_ESPERADAS = @FIXTURES@


def sha256_bytes(datos):
    return hashlib.sha256(datos).hexdigest()


def sha256_fichero(ruta):
    with open(ruta, "rb") as f:
        return sha256_bytes(f.read())


def leer_json(ruta):
    with open(ruta, "r", encoding="utf-8") as f:
        return json.load(f)


def verificar(directorio):
    fallos = []
    ruta_sumas = os.path.join(directorio, NOMBRE_SUMAS)
    if not os.path.isfile(ruta_sumas):
        return ["falta %s" % NOMBRE_SUMAS]
    with open(ruta_sumas, "r", encoding="utf-8") as f:
        texto = f.read()
    if sha256_bytes(texto.encode("utf-8")) != ANCLA_SHA256SUMS:
        fallos.append("%s no coincide con el ancla" % NOMBRE_SUMAS)
    entradas = {}
    for numero, linea in enumerate(texto.splitlines(), 1):
        if not linea.strip():
            continue
        partes = linea.split("  ")
        if len(partes) != 2 or len(partes[0]) != 64:
            fallos.append("%s: linea %d mal formada" % (NOMBRE_SUMAS, numero))
            continue
        entradas[partes[1]] = partes[0]
    for nombre in sorted(entradas):
        ruta = os.path.join(directorio, nombre)
        if not os.path.isfile(ruta):
            fallos.append("falta %s" % nombre)
            continue
        if sha256_fichero(ruta) != entradas[nombre]:
            fallos.append("%s no coincide con %s" % (nombre, NOMBRE_SUMAS))
    for nombre in FIXTURES_ESPERADAS:
        if nombre not in entradas:
            fallos.append("%s no cubre %s" % (NOMBRE_SUMAS, nombre))

    try:
        reporte = leer_json(os.path.join(directorio, "reporte.json"))
    except (OSError, ValueError) as error:
        fallos.append("reporte.json ilegible: %s" % error)
        reporte = None
    if isinstance(reporte, dict):
        if reporte.get("esquema") != ESQUEMA_KIT:
            fallos.append("reporte.json: esquema desconocido")
        if reporte.get("version") != VERSION_KIT:
            fallos.append("reporte.json: version distinta de %s" % VERSION_KIT)
        fixtures = reporte.get("fixtures")
        if not isinstance(fixtures, list) or len(fixtures) != 2:
            fallos.append("reporte.json: se esperaban dos fixtures")
        else:
            codigos = [entrada.get("rc") for entrada in fixtures
                       if isinstance(entrada, dict)]
            if codigos != [0, 2]:
                fallos.append("reporte.json: se esperaba RC [0, 2]")

    try:
        sarif = leer_json(os.path.join(directorio, "reporte.sarif"))
    except (OSError, ValueError) as error:
        fallos.append("reporte.sarif ilegible: %s" % error)
        sarif = None
    if isinstance(sarif, dict):
        if sarif.get("version") != "2.1.0":
            fallos.append("reporte.sarif: version distinta de 2.1.0")
        carreras = sarif.get("runs")
        if not isinstance(carreras, list) or len(carreras) != 1:
            fallos.append("reporte.sarif: se esperaba una unica run")
        else:
            resultados = carreras[0].get("results")
            if not isinstance(resultados, list) or len(resultados) != 2:
                fallos.append("reporte.sarif: se esperaban dos resultados")
    return fallos


def main(argv):
    directorio = (argv[1] if len(argv) > 1
                  else os.path.dirname(os.path.abspath(__file__)))
    try:
        fallos = verificar(directorio)
    except Exception as error:  # noqa: BLE001 - el verificador no debe caerse
        sys.stdout.write("RC 1: %s\\n" % error)
        return 1
    if fallos:
        for fallo in fallos:
            sys.stdout.write("FALLO: %s\\n" % fallo)
        sys.stdout.write("kit de auditoria: RC 1\\n")
        return 1
    sys.stdout.write("kit de auditoria: RC 0 (2 fixtures, SARIF 2.1.0)\\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
'''


def _sha256_bytes(datos):
    return hashlib.sha256(datos).hexdigest()


def _json_canonico(obj):
    return json.dumps(obj, indent=2, sort_keys=True,
                      ensure_ascii=False) + "\n"


def _nombre_fixture(indice, sufijo):
    return "%s/fixture_%d.%s" % (DIRECTORIO_FIXTURES, indice, sufijo)


def _construir_fixture(indice, nombre, blindada):
    modulo = construir_tutte_flujo_sin_ceros_r1cs_bn254(blindada)
    r1cs = bytes.fromhex(modulo["r1cs_hex"])
    sym = modulo["sym"].encode("utf-8")
    wtns = bytes.fromhex(modulo["wtns_hex"])
    resultado = auditar_tutte_flujo_sin_ceros_r1cs(r1cs, sym, wtns)
    archivos = {
        _nombre_fixture(indice, "r1cs"): r1cs,
        _nombre_fixture(indice, "sym"): sym,
        _nombre_fixture(indice, "wtns"): wtns,
    }
    esperado = 0 if blindada else 2
    if resultado["rc"] != esperado:
        raise AssertionError(
            "el fixture %s no da RC %d" % (nombre, esperado))
    return {
        "nombre": nombre,
        "blindada": bool(blindada),
        "archivos": archivos,
        "reporte": {
            "nombre": nombre,
            "blindada": bool(blindada),
            "archivos": {ruta: _sha256_bytes(datos)
                         for ruta, datos in sorted(archivos.items())},
            "n_wires": resultado["n_wires"],
            "n_constraints": resultado["n_constraints"],
            "flujos": resultado["flujos_originales"],
            "sellos_presentes": resultado["sellos_presentes"],
            "certificado_flujo_sin_ceros":
                resultado["certificado_flujo_sin_ceros"],
            "hay_forja": resultado["hay_forja"],
            "num_flujos_cero": resultado["num_flujos_cero"],
            "clasificacion": resultado["clasificacion"],
            "rc": resultado["rc"],
        },
    }


def _sarif(fixtures):
    resultados = []
    for indice, fixture in enumerate(fixtures):
        entrada = fixture["reporte"]
        nivel = "note" if entrada["rc"] == 0 else "error"
        resultados.append({
            "ruleId": entrada["clasificacion"],
            "level": nivel,
            "message": {
                "text": ("%s: %s (RC %d, %d aristas con flujo cero)"
                         % (entrada["nombre"], entrada["clasificacion"],
                            entrada["rc"], entrada["num_flujos_cero"])),
            },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {
                        "uri": _nombre_fixture(indice, "r1cs"),
                    },
                },
            }],
            "properties": {
                "rc": entrada["rc"],
                "n_wires": entrada["n_wires"],
                "n_constraints": entrada["n_constraints"],
            },
        })
    return {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "auditoria-circuitos-fp",
                    "version": __version__,
                    "informationUri":
                        "https://github.com/platino-labs/auditoria-circuitos-fp",
                },
            },
            "results": resultados,
        }],
    }


def _texto_verificador(ancla):
    fixtures = '("%s", "%s")' % (
        _nombre_fixture(0, "r1cs"), _nombre_fixture(1, "r1cs"))
    texto = _PLANTILLA_VERIFICADOR
    texto = texto.replace("@ANCLA@", ancla)
    texto = texto.replace("@ESQUEMA@", ESQUEMA_KIT)
    texto = texto.replace("@VERSION@", __version__)
    texto = texto.replace("@SUMAS@", NOMBRE_SUMAS)
    texto = texto.replace("@FIXTURES@", fixtures)
    return texto


def exportar_kit_auditoria(directorio):
    """Escribe el kit determinista en ``directorio`` y devuelve su resumen."""
    fixtures = [_construir_fixture(indice, nombre, blindada)
                for indice, (nombre, blindada) in enumerate(FIXTURES_KIT)]
    if os.path.isdir(directorio):
        for entrada in sorted(os.listdir(directorio)):
            ruta = os.path.join(directorio, entrada)
            if os.path.isfile(ruta):
                os.remove(ruta)
    os.makedirs(os.path.join(directorio, DIRECTORIO_FIXTURES), exist_ok=True)

    archivos = {}
    for fixture in fixtures:
        archivos.update(fixture["archivos"])
    archivos[NOMBRE_REPORTE] = _json_canonico({
        "esquema": ESQUEMA_KIT,
        "version": __version__,
        "fixtures": [fixture["reporte"] for fixture in fixtures],
    }).encode("utf-8")
    archivos[NOMBRE_SARIF] = _json_canonico(
        _sarif(fixtures)).encode("utf-8")

    for ruta, datos in sorted(archivos.items()):
        destino = os.path.join(directorio, ruta)
        os.makedirs(os.path.dirname(destino) or directorio, exist_ok=True)
        with open(destino, "wb") as f:
            f.write(datos)

    sumas = "".join(
        "%s  %s\n" % (_sha256_bytes(archivos[ruta]), ruta)
        for ruta in sorted(archivos))
    ancla = _sha256_bytes(sumas.encode("utf-8"))
    with open(os.path.join(directorio, NOMBRE_SUMAS), "w",
              encoding="utf-8", newline="\n") as f:
        f.write(sumas)
    with open(os.path.join(directorio, NOMBRE_VERIFICADOR_KIT), "w",
              encoding="utf-8", newline="\n") as f:
        f.write(_texto_verificador(ancla))

    return {
        "esquema": ESQUEMA_KIT,
        "version": __version__,
        "directorio": directorio,
        "ancla_sha256sums": ancla,
        "fixtures": [fixture["reporte"] for fixture in fixtures],
        "archivos": sorted(archivos),
    }


def verificar_kit_auditoria(directorio):
    """Ejecuta el verificador autonomo del kit y devuelve su codigo."""
    ruta = os.path.join(directorio, NOMBRE_VERIFICADOR_KIT)
    if not os.path.isfile(ruta):
        sys.stdout.write("RC 1: falta %s\n" % NOMBRE_VERIFICADOR_KIT)
        return 1
    entorno = dict(os.environ)
    entorno["PYTHONDONTWRITEBYTECODE"] = "1"
    proceso = subprocess.run(
        [sys.executable, "-B", ruta, directorio],
        capture_output=True, text=True, env=entorno)
    sys.stdout.write(proceso.stdout)
    sys.stderr.write(proceso.stderr)
    return proceso.returncode
