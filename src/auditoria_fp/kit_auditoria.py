"""Emisor, verificador y auditoria por lotes del kit B2B (H_ZK_49/H_ZK_52).

El kit es un directorio autocontenido y determinista:

* ``verificar_kit.py``: verificador autonomo sin dependencias del paquete;
* ``fixtures/``: los cincuenta y cuatro ficheros ``.r1cs``/``.sym``/``.wtns``
  de los casos sellado (RC 0) y forjable (RC 2) de H_ZK_48, H_ZK_51, H_ZK_54,
  H_ZK_57, H_ZK_60, H_ZK_66, H_ZK_69 y H_ZK_72;
* ``reporte.json``: clasificacion y digests de cada fixture;
* ``reporte.sarif``: SARIF v2.1.0 con un resultado por fixture;
* ``lote.json`` y ``lote.sarif``: resumen consolidado del lote H_ZK_52;
* ``SHA256SUMS``: digests de todos los anteriores, anclados en el hash que
  embebe ``verificar_kit.py``.

Cualquier mutacion de un byte en un fixture, el reporte, el SARIF, el lote o
el ``SHA256SUMS`` hace que el verificador devuelva ``RC 1``.
"""

import hashlib
import json
import os
import subprocess
import sys

from . import __version__
from .r1cs_binario import (NOMBRES_LAPLACIANO_K4_R1CS,
                           NOMBRES_TUTTE_ACICLICO_K4_R1CS,
                           NOMBRES_TUTTE_BICICLOS_F2_R1CS,
                           NOMBRES_TUTTE_BIPOLAR_R1CS,
                           NOMBRES_TUTTE_CALIBRE_R1CS,
                           NOMBRES_TUTTE_CICLOS_F2_R1CS,
                           NOMBRES_TUTTE_DAG_ACICLICO_R1CS,
                           NOMBRES_TUTTE_FLUJO_V4_R1CS,
                           auditar_laplaciano_k4_r1cs,
                           auditar_tutte_aciclico_k4_r1cs,
                           auditar_tutte_biciclos_f2_r1cs,
                           auditar_tutte_bipolar_r1cs,
                           auditar_tutte_calibre_r1cs,
                           auditar_tutte_ciclos_f2_r1cs,
                           auditar_tutte_dag_aciclico_r1cs,
                           auditar_tutte_flujo_sin_ceros_r1cs,
                           auditar_tutte_flujo_v4_r1cs,
                           construir_laplaciano_k4_r1cs_bn254,
                           construir_tutte_aciclico_k4_r1cs_bn254,
                           construir_tutte_biciclos_f2_r1cs_bn254,
                           construir_tutte_bipolar_r1cs_bn254,
                           construir_tutte_calibre_maleabilidad_r1cs_bn254,
                           construir_tutte_ciclos_f2_r1cs_bn254,
                           construir_tutte_dag_aciclico_r1cs_bn254,
                           construir_tutte_flujo_sin_ceros_r1cs_bn254,
                           construir_tutte_flujo_v4_r1cs_bn254,
                           parsear_r1cs, parsear_sym,
                           perfil_jacobiano_fp)

ESQUEMA_KIT = "auditoria-circuitos-fp/kit-v211"
ESQUEMA_LOTE = "auditoria-circuitos-fp/lote-v211"
NOMBRE_VERIFICADOR_KIT = "verificar_kit.py"
NOMBRE_REPORTE = "reporte.json"
NOMBRE_SARIF = "reporte.sarif"
NOMBRE_LOTE_JSON = "lote.json"
NOMBRE_LOTE_SARIF = "lote.sarif"
NOMBRE_SUMAS = "SHA256SUMS"
DIRECTORIO_FIXTURES = "fixtures"

FIXTURES_KIT = (
    ("tutte_flujo_sin_ceros_sellada_bn254", "flujo", True),
    ("tutte_flujo_sin_ceros_forjable_bn254", "flujo", False),
    ("tutte_dag_aciclico_sellada_bn254", "dag", True),
    ("tutte_dag_aciclico_forjable_bn254", "dag", False),
    ("tutte_bipolar_sellada_bn254", "bipolar", True),
    ("tutte_bipolar_forjable_bn254", "bipolar", False),
    ("tutte_calibre_sellada_bn254", "calibre", True),
    ("tutte_calibre_maleable_bn254", "calibre", False),
    ("tutte_flujo_v4_blindado_bn254", "flujo_v4", True),
    ("tutte_flujo_v4_cero_permitido_bn254", "flujo_v4", False),
    ("tutte_ciclos_f2_blindado_bn254", "ciclos_f2", True),
    ("tutte_ciclos_f2_subrestringido_bn254", "ciclos_f2", False),
    ("tutte_biciclos_f2_blindado_bn254", "biciclos_f2", True),
    ("tutte_biciclos_f2_subrestringido_bn254", "biciclos_f2", False),
    ("tutte_aciclico_k4_blindado_bn254", "aciclico_k4", True),
    ("tutte_aciclico_k4_con_ciclo_bn254", "aciclico_k4", False),
    ("laplaciano_k4_blindado_bn254", "laplaciano", True),
    ("laplaciano_k4_sin_calibre_bn254", "laplaciano", False),
)

REGIMENES_GRADOS_LIBERTAD = ("rigido_unico", "maleable_discreto",
                             "subrestringido_continuo")

FAMILIAS_KIT = tuple(familia for _, familia, _ in FIXTURES_KIT)
FAMILIAS_FALLA_KIT = tuple(
    "ninguna" if blindada else {
        "flujo": "flujo_cero",
        "dag": "ciclo_dirigido",
        "bipolar": "sumidero_muerto",
        "calibre": "maleabilidad_calibre_z2",
        "flujo_v4": "omision_nowhere_zero",
        "ciclos_f2": "grado_libertad_continuo_fp",
        "biciclos_f2": "omision_ortogonalidad_biciclo",
        "aciclico_k4": "omision_aciclicidad_dirigida",
        "laplaciano": "falso_positivo_modular",
    }[familia]
    for _, familia, blindada in FIXTURES_KIT)

_PLANTILLA_VERIFICADOR = '''#!/usr/bin/env python3
"""Verificador autonomo del kit de auditoria B2B (H_ZK_49/H_ZK_52).

No importa el paquete ``auditoria_fp``: comprueba la integridad de
``SHA256SUMS`` contra el ancla embebida, verifica cada fichero y valida la
estructura de ``reporte.json``, ``reporte.sarif``, ``lote.json`` y
``lote.sarif``. Devuelve RC 0 si el kit esta intacto y RC 1 ante cualquier
mutacion.
"""

import hashlib
import json
import os
import sys

ANCLA_SHA256SUMS = "@ANCLA@"
ESQUEMA_KIT = "@ESQUEMA@"
ESQUEMA_LOTE = "@ESQUEMA_LOTE@"
VERSION_KIT = "@VERSION@"
NOMBRE_SUMAS = "@SUMAS@"
NOMBRE_LOTE_JSON = "@LOTE_JSON@"
NOMBRE_LOTE_SARIF = "@LOTE_SARIF@"

FIXTURES_ESPERADAS = @FIXTURES@
NUM_FIXTURES = @NUM_FIXTURES@
CODIGOS_ESPERADOS = @CODIGOS@
FAMILIAS_ESPERADAS = @FAMILIAS@
FAMILIAS_FALLA_ESPERADAS = @FAMILIAS_FALLA@
PERFILES_ESPERADOS = @PERFILES@
JACOBIANOS_ESPERADOS = @JACOBIANOS@
REGIMENES_ESPERADOS = @REGIMENES@
REDUNDANCIAS_ESPERADAS = @REDUNDANCIAS@


def perfiles_de(fixtures):
    """Extrae ``(cables, restricciones, beta1)`` de cada fixture."""
    perfiles = []
    for entrada in fixtures:
        if not isinstance(entrada, dict):
            perfiles.append(None)
            continue
        perfil = entrada.get("perfil_estructural")
        if not isinstance(perfil, dict):
            perfiles.append(None)
            continue
        perfiles.append([perfil.get("cables"),
                         perfil.get("restricciones"),
                         perfil.get("beta1")])
    return perfiles


def jacobianos_de(fixtures):
    """Extrae ``(rango_jacobiano_fp, grados_libertad_locales)``."""
    jacobianos = []
    for entrada in fixtures:
        if not isinstance(entrada, dict):
            jacobianos.append(None)
            continue
        jacobianos.append([entrada.get("rango_jacobiano_fp"),
                           entrada.get("grados_libertad_locales")])
    return jacobianos


def redundancias_de(entradas):
    """Extrae ``m - rank`` de cada fixture."""
    redundancias = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            redundancias.append(None)
            continue
        redundancias.append(entrada.get("redundancia_restricciones"))
    return redundancias


def regimenes_de(entradas):
    """Extrae el regimen de grados de libertad de cada fixture."""
    regimenes = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            regimenes.append(None)
            continue
        regimenes.append(entrada.get("regimen_grados_libertad"))
    return regimenes


def regimen_coherente(entrada):
    """Tricotomia exacta: rigido unico, discreto multiple o continuo.

    ``dof >= 1`` implica una familia afin positiva de soluciones
    (continuo). Con ``dof == 0`` la fibra es localmente finita: es
    ``rigido_unico`` solo si hay exactamente un modelo y
    ``maleable_discreto`` si hay varios (o su multiplicidad no consta).
    """
    if not isinstance(entrada, dict):
        return False
    dof = entrada.get("grados_libertad_locales")
    regimen = entrada.get("regimen_grados_libertad")
    if not isinstance(dof, int) or dof < 0:
        return False
    if regimen not in REGIMENES_ESPERADOS:
        return False
    if dof >= 1:
        return regimen == "subrestringido_continuo"
    if regimen == "rigido_unico":
        return entrada.get("n_modelos") == 1
    if regimen == "maleable_discreto":
        return entrada.get("n_modelos") != 1
    return False


def jacobiano_coherente(entrada):
    """Identidad exacta ``(n_wires-1) - dof = m - redundancia = rank``."""
    if not isinstance(entrada, dict):
        return False
    rango = entrada.get("rango_jacobiano_fp")
    dof = entrada.get("grados_libertad_locales")
    cables = entrada.get("n_wires")
    restricciones = entrada.get("n_constraints")
    redundancia = entrada.get("redundancia_restricciones")
    if not (isinstance(rango, int) and isinstance(dof, int)
            and isinstance(cables, int) and isinstance(restricciones, int)
            and isinstance(redundancia, int)):
        return False
    return (rango >= 0 and dof >= 0 and redundancia >= 0
            and redundancia <= restricciones
            and dof == cables - 1 - rango
            and redundancia == restricciones - rango
            and cables - 1 - dof == restricciones - redundancia
            and restricciones - redundancia == rango)


def perfil_coherente(entrada):
    """El perfil debe concordar con ``n_wires`` y ``n_constraints``."""
    perfil = entrada.get("perfil_estructural")
    if not isinstance(perfil, dict):
        return False
    return (perfil.get("cables") == entrada.get("n_wires")
            and perfil.get("restricciones") == entrada.get("n_constraints")
            and isinstance(perfil.get("beta1"), int)
            and perfil.get("beta1") >= 0)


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
        if not isinstance(fixtures, list) or len(fixtures) != NUM_FIXTURES:
            fallos.append("reporte.json: se esperaban %d fixtures"
                          % NUM_FIXTURES)
        else:
            codigos = [entrada.get("rc") for entrada in fixtures
                       if isinstance(entrada, dict)]
            if codigos != CODIGOS_ESPERADOS:
                fallos.append("reporte.json: codigos inesperados")
            familias = [entrada.get("familia") for entrada in fixtures
                        if isinstance(entrada, dict)]
            if familias != list(FAMILIAS_ESPERADAS):
                fallos.append("reporte.json: familias inesperadas")
            familias_falla = [entrada.get("familia_falla")
                              for entrada in fixtures
                              if isinstance(entrada, dict)]
            if familias_falla != list(FAMILIAS_FALLA_ESPERADAS):
                fallos.append(
                    "reporte.json: familias de falla inesperadas")
            if (perfiles_de(fixtures)
                    != [list(perfil) for perfil in PERFILES_ESPERADOS]):
                fallos.append(
                    "reporte.json: perfiles estructurales inesperados")
            if (jacobianos_de(fixtures)
                    != [list(jacobiano)
                        for jacobiano in JACOBIANOS_ESPERADOS]):
                fallos.append(
                    "reporte.json: perfiles jacobianos inesperados")
            if (regimenes_de(fixtures) != list(REGIMENES_ESPERADOS)):
                fallos.append("reporte.json: regimenes inesperados")
            if (redundancias_de(fixtures)
                    != list(REDUNDANCIAS_ESPERADAS)):
                fallos.append(
                    "reporte.json: redundancias inesperadas")
            if not all(jacobiano_coherente(entrada) for entrada in fixtures
                       if isinstance(entrada, dict)):
                fallos.append(
                    "reporte.json: jacobiano incoherente con los contadores")
            if not all(perfil_coherente(entrada) for entrada in fixtures
                       if isinstance(entrada, dict)):
                fallos.append(
                    "reporte.json: perfil incoherente con los contadores")
            if not all(regimen_coherente(entrada) for entrada in fixtures
                       if isinstance(entrada, dict)):
                fallos.append(
                    "reporte.json: regimen incoherente con el jacobiano")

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
            if (not isinstance(resultados, list)
                    or len(resultados) != NUM_FIXTURES):
                fallos.append("reporte.sarif: se esperaban %d resultados"
                              % NUM_FIXTURES)
            elif (perfiles_de([resultado.get("properties")
                               for resultado in resultados
                               if isinstance(resultado, dict)])
                  != [list(perfil) for perfil in PERFILES_ESPERADOS]):
                fallos.append(
                    "reporte.sarif: perfiles estructurales inesperados")
            elif (jacobianos_de([resultado.get("properties")
                                 for resultado in resultados
                                 if isinstance(resultado, dict)])
                  != [list(jacobiano)
                      for jacobiano in JACOBIANOS_ESPERADOS]):
                fallos.append(
                    "reporte.sarif: perfiles jacobianos inesperados")
            elif (regimenes_de([resultado.get("properties")
                                for resultado in resultados
                                if isinstance(resultado, dict)])
                  != list(REGIMENES_ESPERADOS)):
                fallos.append("reporte.sarif: regimenes inesperados")
            elif (redundancias_de([resultado.get("properties")
                                   for resultado in resultados
                                   if isinstance(resultado, dict)])
                  != list(REDUNDANCIAS_ESPERADAS)):
                fallos.append(
                    "reporte.sarif: redundancias inesperadas")

    try:
        lote = leer_json(os.path.join(directorio, NOMBRE_LOTE_JSON))
    except (OSError, ValueError) as error:
        fallos.append("%s ilegible: %s" % (NOMBRE_LOTE_JSON, error))
        lote = None
    if isinstance(lote, dict):
        if lote.get("esquema") != ESQUEMA_LOTE:
            fallos.append("%s: esquema desconocido" % NOMBRE_LOTE_JSON)
        fixtures = lote.get("fixtures")
        if not isinstance(fixtures, list) or len(fixtures) != NUM_FIXTURES:
            fallos.append("%s: se esperaban %d fixtures"
                          % (NOMBRE_LOTE_JSON, NUM_FIXTURES))
        else:
            codigos = [entrada.get("rc") for entrada in fixtures
                       if isinstance(entrada, dict)]
            if codigos != CODIGOS_ESPERADOS:
                fallos.append("%s: codigos inesperados" % NOMBRE_LOTE_JSON)
            familias_falla = [entrada.get("familia_falla")
                              for entrada in fixtures
                              if isinstance(entrada, dict)]
            if familias_falla != list(FAMILIAS_FALLA_ESPERADAS):
                fallos.append(
                    "%s: familias de falla inesperadas"
                    % NOMBRE_LOTE_JSON)
            if (perfiles_de(fixtures)
                    != [list(perfil) for perfil in PERFILES_ESPERADOS]):
                fallos.append(
                    "%s: perfiles estructurales inesperados"
                    % NOMBRE_LOTE_JSON)
            if (jacobianos_de(fixtures)
                    != [list(jacobiano)
                        for jacobiano in JACOBIANOS_ESPERADOS]):
                fallos.append(
                    "%s: perfiles jacobianos inesperados"
                    % NOMBRE_LOTE_JSON)
            if (regimenes_de(fixtures) != list(REGIMENES_ESPERADOS)):
                fallos.append(
                    "%s: regimenes inesperados" % NOMBRE_LOTE_JSON)
            if (redundancias_de(fixtures)
                    != list(REDUNDANCIAS_ESPERADAS)):
                fallos.append(
                    "%s: redundancias inesperadas" % NOMBRE_LOTE_JSON)
            if not all(jacobiano_coherente(entrada) for entrada in fixtures
                       if isinstance(entrada, dict)):
                fallos.append(
                    "%s: jacobiano incoherente con los contadores"
                    % NOMBRE_LOTE_JSON)
            if not all(perfil_coherente(entrada) for entrada in fixtures
                       if isinstance(entrada, dict)):
                fallos.append(
                    "%s: perfil incoherente con los contadores"
                    % NOMBRE_LOTE_JSON)
            if not all(regimen_coherente(entrada) for entrada in fixtures
                       if isinstance(entrada, dict)):
                fallos.append(
                    "%s: regimen incoherente con el jacobiano"
                    % NOMBRE_LOTE_JSON)

    try:
        lote_sarif = leer_json(os.path.join(directorio, NOMBRE_LOTE_SARIF))
    except (OSError, ValueError) as error:
        fallos.append("%s ilegible: %s" % (NOMBRE_LOTE_SARIF, error))
        lote_sarif = None
    if isinstance(lote_sarif, dict):
        if lote_sarif.get("version") != "2.1.0":
            fallos.append("%s: version distinta de 2.1.0"
                          % NOMBRE_LOTE_SARIF)
        carreras = lote_sarif.get("runs")
        if not isinstance(carreras, list) or len(carreras) != 1:
            fallos.append("%s: se esperaba una unica run"
                          % NOMBRE_LOTE_SARIF)
        else:
            resultados = carreras[0].get("results")
            if (not isinstance(resultados, list)
                    or len(resultados) != NUM_FIXTURES):
                fallos.append("%s: se esperaban %d resultados"
                              % (NOMBRE_LOTE_SARIF, NUM_FIXTURES))
            elif (perfiles_de([resultado.get("properties")
                               for resultado in resultados
                               if isinstance(resultado, dict)])
                  != [list(perfil) for perfil in PERFILES_ESPERADOS]):
                fallos.append(
                    "%s: perfiles estructurales inesperados"
                    % NOMBRE_LOTE_SARIF)
            elif (jacobianos_de([resultado.get("properties")
                                 for resultado in resultados
                                 if isinstance(resultado, dict)])
                  != [list(jacobiano)
                      for jacobiano in JACOBIANOS_ESPERADOS]):
                fallos.append(
                    "%s: perfiles jacobianos inesperados"
                    % NOMBRE_LOTE_SARIF)
            elif (regimenes_de([resultado.get("properties")
                                for resultado in resultados
                                if isinstance(resultado, dict)])
                  != list(REGIMENES_ESPERADOS)):
                fallos.append("%s: regimenes inesperados"
                              % NOMBRE_LOTE_SARIF)
            elif (redundancias_de([resultado.get("properties")
                                   for resultado in resultados
                                   if isinstance(resultado, dict)])
                  != list(REDUNDANCIAS_ESPERADAS)):
                fallos.append("%s: redundancias inesperadas"
                              % NOMBRE_LOTE_SARIF)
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
    sys.stdout.write("kit de auditoria: RC 0 (%d fixtures, SARIF 2.1.0)\\n"
                     % NUM_FIXTURES)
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


def _perfil_estructural(r1cs_bytes):
    """H_ZK_58: perfil determinista ``(cables, restricciones, beta1)``.

    ``beta1`` es el primer numero de Betti del grafo bipartito cable-
    restriccion: un nodo por cable, un nodo por restriccion y una arista
    por cada cable con coeficiente no nulo en ``A``, ``B`` o ``C``. Se
    calcula con union-find y aritmetica entera exacta:
    ``beta1 = aristas - nodos + componentes``.
    """
    binario = parsear_r1cs(r1cs_bytes)
    n_wires = int(binario["n_wires"])
    restricciones = binario["restricciones"]
    padre = list(range(n_wires + len(restricciones)))

    def encontrar(nodo):
        while padre[nodo] != nodo:
            padre[nodo] = padre[padre[nodo]]
            nodo = padre[nodo]
        return nodo

    aristas = 0
    activos = set()
    for indice, restriccion in enumerate(restricciones):
        nodo_r = n_wires + indice
        cables = set()
        for lado in ("A", "B", "C"):
            for cable, _ in restriccion[lado]:
                cables.add(int(cable))
        if not cables:
            continue
        activos.add(nodo_r)
        for cable in sorted(cables):
            aristas += 1
            activos.add(cable)
            raiz_cable = encontrar(cable)
            raiz_fila = encontrar(nodo_r)
            if raiz_cable != raiz_fila:
                padre[raiz_fila] = raiz_cable
    componentes = len({encontrar(nodo) for nodo in activos})
    return {
        "cables": n_wires,
        "restricciones": len(restricciones),
        "beta1": aristas - len(activos) + componentes,
    }


def _familia_falla_de(familia, resultado):
    """Etiqueta determinista de la familia de falla de un fixture."""
    if resultado["rc"] == 0:
        return "ninguna"
    if familia == "flujo":
        return "flujo_cero"
    if familia == "dag":
        return "ciclo_dirigido"
    if familia == "bipolar":
        return resultado.get("familia_falla") or "sumidero_muerto"
    if familia == "calibre":
        return "maleabilidad_calibre_z2"
    if familia == "flujo_v4":
        return "omision_nowhere_zero"
    if familia == "ciclos_f2":
        return "grado_libertad_continuo_fp"
    if familia == "biciclos_f2":
        return "omision_ortogonalidad_biciclo"
    if familia == "aciclico_k4":
        return "omision_aciclicidad_dirigida"
    if familia == "laplaciano":
        return "falso_positivo_modular"
    return "desconocida"


def regimen_grados_libertad(dof, n_modelos):
    """Tricotomia exacta del regimen de la fibra sobre ``F_p``.

    ``dof >= 1`` abre una familia afin positiva (continuo). Con ``dof == 0``
    la fibra es localmente finita y solo es ``rigido_unico`` cuando consta
    exactamente un modelo; en otro caso es ``maleable_discreto``.
    """
    if not isinstance(dof, int) or dof < 0:
        return None
    if dof >= 1:
        return "subrestringido_continuo"
    if n_modelos == 1:
        return "rigido_unico"
    return "maleable_discreto"


def _construir_fixture(indice, nombre, familia, blindada):
    if familia == "dag":
        modulo = construir_tutte_dag_aciclico_r1cs_bn254(blindada)
    elif familia == "bipolar":
        modulo = construir_tutte_bipolar_r1cs_bn254(blindada)
    elif familia == "calibre":
        modulo = construir_tutte_calibre_maleabilidad_r1cs_bn254(blindada)
    elif familia == "flujo_v4":
        modulo = construir_tutte_flujo_v4_r1cs_bn254(blindada)
    elif familia == "ciclos_f2":
        modulo = construir_tutte_ciclos_f2_r1cs_bn254(blindada)
    elif familia == "biciclos_f2":
        modulo = construir_tutte_biciclos_f2_r1cs_bn254(blindada)
    elif familia == "aciclico_k4":
        modulo = construir_tutte_aciclico_k4_r1cs_bn254(blindada)
    elif familia == "laplaciano":
        modulo = construir_laplaciano_k4_r1cs_bn254(blindada)
    else:
        modulo = construir_tutte_flujo_sin_ceros_r1cs_bn254(blindada)
    r1cs = bytes.fromhex(modulo["r1cs_hex"])
    sym = modulo["sym"].encode("utf-8")
    wtns = bytes.fromhex(modulo["wtns_hex"])
    if familia == "dag":
        resultado = auditar_tutte_dag_aciclico_r1cs(r1cs, sym, wtns)
    elif familia == "bipolar":
        resultado = auditar_tutte_bipolar_r1cs(r1cs, sym, wtns)
    elif familia == "calibre":
        resultado = auditar_tutte_calibre_r1cs(r1cs, sym, wtns)
    elif familia == "flujo_v4":
        resultado = auditar_tutte_flujo_v4_r1cs(r1cs, sym, wtns)
    elif familia == "ciclos_f2":
        resultado = auditar_tutte_ciclos_f2_r1cs(r1cs, sym, wtns)
    elif familia == "biciclos_f2":
        resultado = auditar_tutte_biciclos_f2_r1cs(r1cs, sym, wtns)
    elif familia == "aciclico_k4":
        resultado = auditar_tutte_aciclico_k4_r1cs(r1cs, sym, wtns)
    elif familia == "laplaciano":
        resultado = auditar_laplaciano_k4_r1cs(r1cs, sym, wtns)
    else:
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
    jacobiano = perfil_jacobiano_fp(r1cs, wtns)
    reporte = {
        "nombre": nombre,
        "familia": familia,
        "blindada": bool(blindada),
        "archivos": {ruta: _sha256_bytes(datos)
                     for ruta, datos in sorted(archivos.items())},
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "perfil_estructural": _perfil_estructural(r1cs),
        "rango_jacobiano_fp": jacobiano["rango_jacobiano_fp"],
        "grados_libertad_locales": jacobiano["grados_libertad_locales"],
        "redundancia_restricciones": (
            resultado["n_constraints"] - jacobiano["rango_jacobiano_fp"]),
        "regimen_grados_libertad": regimen_grados_libertad(
            jacobiano["grados_libertad_locales"], resultado.get("n_modelos")),
        "clasificacion": resultado["clasificacion"],
        "familia_falla": _familia_falla_de(familia, resultado),
        "rc": resultado["rc"],
        "sellos_presentes": resultado.get(
            "sellos_presentes", resultado.get("sellos_d_presentes")),
        "hay_forja": resultado.get("hay_forja", False),
    }
    if familia == "dag":
        reporte.update({
            "orientaciones": resultado["orientaciones_originales"],
            "potenciales": resultado["potenciales_originales"],
            "holguras": resultado["holguras_originales"],
            "orientaciones_aciclicas":
                resultado["orientaciones_aciclicas"],
            "tutte_k4_2_0": resultado["tutte_k4_2_0"],
            "certificado_dag_aciclico":
                resultado["certificado_dag_aciclico"],
            "num_holguras_negativas":
                resultado["num_holguras_negativas"],
        })
    elif familia == "bipolar":
        reporte.update({
            "orientaciones": resultado["orientaciones_originales"],
            "potenciales": resultado["potenciales_originales"],
            "holguras": resultado["holguras_originales"],
            "fuentes": resultado["fuentes"],
            "sumideros": resultado["sumideros"],
            "bipolar_0_3": resultado["bipolar_0_3"],
            "orientaciones_bipolares_0_3":
                resultado["orientaciones_bipolares_0_3"],
            "beta_k4": resultado["beta_k4"],
            "certificado_bipolar": resultado["certificado_bipolar"],
            "sellos_d_presentes": resultado["sellos_d_presentes"],
            "anclas_presentes": resultado["anclas_presentes"],
            "compuertas_presentes": resultado["compuertas_presentes"],
        })
    elif familia == "calibre":
        reporte.update({
            "orientaciones": resultado["orientaciones_originales"],
            "potenciales": resultado["potenciales_originales"],
            "holguras": resultado["holguras_originales"],
            "deltas": resultado["deltas_originales"],
            "calibre": resultado["calibre"],
            "calibre_presente": resultado["calibre_presente"],
            "calibre_valido": resultado["calibre_valido"],
            "n_modelos": resultado["n_modelos"],
            "n_modelos_esperados": resultado["n_modelos_esperados"],
            "testigo_canonico": resultado["testigo_canonico"],
            "certificado_calibre": resultado["certificado_calibre"],
        })
    elif familia == "flujo_v4":
        reporte.update({
            "flujos": resultado["flujos_originales"],
            "compuertas_presentes": resultado["compuertas_presentes"],
            "certificado_flujo_v4": resultado["certificado_flujo_v4"],
            "n_modelos": resultado["n_modelos"],
            "n_modelos_esperados": resultado["n_modelos_esperados"],
            "num_flujos_cero": resultado["num_flujos_cero"],
        })
    elif familia == "ciclos_f2":
        reporte.update({
            "z": resultado["z_originales"],
            "c": resultado["c_originales"],
            "booleanas_completas": resultado["booleanas_completas"],
            "en_kernel_f2": resultado["en_kernel_f2"],
            "certificado_ciclos_f2": resultado["certificado_ciclos_f2"],
            "n_modelos": resultado["n_modelos"],
            "n_modelos_binarios": resultado["n_modelos_binarios"],
            "n_modelos_esperados": resultado["n_modelos_esperados"],
            "continuo": resultado["continuo"],
        })
    elif familia == "biciclos_f2":
        reporte.update({
            "z": resultado["z_originales"],
            "c": resultado["c_originales"],
            "q": resultado["q_originales"],
            "mascara_biciclo": resultado["mascara_biciclo"],
            "booleanas_completas": resultado["booleanas_completas"],
            "compuertas_validas": resultado["compuertas_validas"],
            "compuerta_t1": resultado["compuerta_t1"],
            "en_kernel_f2": resultado["en_kernel_f2"],
            "en_biciclos": resultado["en_biciclos"],
            "certificado_biciclos_f2":
                resultado["certificado_biciclos_f2"],
            "n_modelos": resultado["n_modelos"],
            "n_modelos_binarios": resultado["n_modelos_binarios"],
            "n_modelos_esperados": resultado["n_modelos_esperados"],
            "continuo": resultado["continuo"],
        })
    elif familia == "aciclico_k4":
        reporte.update({
            "d": resultado["d_originales"],
            "u": resultado["u_originales"],
            "compuertas": resultado["compuertas"],
            "compuerta_t3": resultado["compuerta_t3"],
            "aciclico": resultado["aciclico"],
            "certificado_aciclico": resultado["certificado_aciclico"],
            "n_modelos": resultado["n_modelos"],
            "n_modelos_binarios": resultado["n_modelos_binarios"],
            "n_modelos_esperados": resultado["n_modelos_esperados"],
            "continuo": resultado["continuo"],
        })
    elif familia == "laplaciano":
        reporte.update({
            "inyeccion": resultado["inyeccion"],
            "inyeccion_entera": resultado["inyeccion_entera"],
            "calibre": resultado["calibre"],
            "calibre_valido": resultado["calibre_valido"],
            "potenciales": resultado["potenciales"],
            "residuos": resultado["residuos"],
            "conservacion": resultado["conservacion"],
            "factorizacion_jacobiano":
                resultado["factores_invariantes"],
            "orden_jacobiano": resultado["orden_jacobiano"],
            "torsion": resultado["torsion"],
            "preimagen_entera": resultado["preimagen_entera"],
            "falso_positivo_modular":
                resultado["falso_positivo_modular"],
            "certificado_laplaciano":
                resultado["certificado_laplaciano"],
            "n_modelos": resultado["n_modelos"],
            "n_modelos_esperados": resultado["n_modelos_esperados"],
            "continuo": resultado["continuo"],
        })
    else:
        reporte.update({
            "flujos": resultado["flujos_originales"],
            "certificado_flujo_sin_ceros":
                resultado["certificado_flujo_sin_ceros"],
            "num_flujos_cero": resultado["num_flujos_cero"],
        })
    return {
        "nombre": nombre,
        "familia": familia,
        "blindada": bool(blindada),
        "archivos": archivos,
        "reporte": reporte,
    }


def _entrada_lote(reporte, ruta_r1cs):
    return {
        "nombre": reporte["nombre"],
        "ruta": ruta_r1cs,
        "familia": reporte["familia"],
        "n_wires": reporte["n_wires"],
        "n_constraints": reporte["n_constraints"],
        "perfil_estructural": reporte["perfil_estructural"],
        "rango_jacobiano_fp": reporte["rango_jacobiano_fp"],
        "grados_libertad_locales": reporte["grados_libertad_locales"],
        "redundancia_restricciones":
            reporte.get("redundancia_restricciones"),
        "regimen_grados_libertad": reporte["regimen_grados_libertad"],
        "n_modelos": reporte.get("n_modelos"),
        "clasificacion": reporte["clasificacion"],
        "familia_falla": reporte["familia_falla"],
        "rc": reporte["rc"],
        "r1cs_sha256": reporte["archivos"].get(ruta_r1cs),
    }


def _resumen_lote(entradas):
    codigos = [entrada["rc"] for entrada in entradas]
    invalidos = sum(1 for codigo in codigos if codigo == 1)
    vulnerables = sum(1 for codigo in codigos if codigo == 2)
    certificados = sum(1 for codigo in codigos if codigo == 0)
    if invalidos:
        codigo = 1
    elif vulnerables:
        codigo = 2
    else:
        codigo = 0
    return {
        "metodo": "auditoria_lote_r1cs",
        "esquema": ESQUEMA_LOTE,
        "version": __version__,
        "fixtures": entradas,
        "totales": {
            "total": len(entradas),
            "certificados": certificados,
            "vulnerables": vulnerables,
            "invalidos": invalidos,
        },
        "rc": codigo,
        "verificado": True,
    }


def _texto_lote_json(entradas):
    return _json_canonico(_resumen_lote(entradas))


def _texto_lote_sarif(entradas):
    resultados = []
    for entrada in entradas:
        nivel = "note" if entrada["rc"] == 0 else "error"
        resultados.append({
            "ruleId": entrada["clasificacion"],
            "level": nivel,
            "message": {
                "text": "%s: %s (RC %d)"
                        % (entrada["nombre"], entrada["clasificacion"],
                           entrada["rc"]),
            },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {
                        "uri": entrada["ruta"],
                    },
                },
            }],
            "properties": {
                "familia": entrada["familia"],
                "familia_falla": entrada.get("familia_falla"),
                "rc": entrada["rc"],
                "n_wires": entrada["n_wires"],
                "n_constraints": entrada["n_constraints"],
                "perfil_estructural": entrada.get("perfil_estructural"),
                "rango_jacobiano_fp": entrada.get("rango_jacobiano_fp"),
                "grados_libertad_locales":
                    entrada.get("grados_libertad_locales"),
                "redundancia_restricciones":
                    entrada.get("redundancia_restricciones"),
                "regimen_grados_libertad":
                    entrada.get("regimen_grados_libertad"),
                "n_modelos": entrada.get("n_modelos"),
            },
        })
    return _json_canonico({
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
    })


def _familia_de(sym_datos):
    texto = sym_datos
    if isinstance(texto, (bytes, bytearray)):
        texto = bytes(texto).decode("utf-8")
    simbolos = parsear_sym(texto)
    nombres = [simbolo["nombre"] for simbolo in simbolos]
    if nombres == list(NOMBRES_TUTTE_DAG_ACICLICO_R1CS):
        return "dag"
    if nombres == list(NOMBRES_TUTTE_BIPOLAR_R1CS):
        return "bipolar"
    if nombres == list(NOMBRES_TUTTE_CALIBRE_R1CS):
        return "calibre"
    if nombres == list(NOMBRES_TUTTE_FLUJO_V4_R1CS):
        return "flujo_v4"
    if nombres == list(NOMBRES_TUTTE_CICLOS_F2_R1CS):
        return "ciclos_f2"
    if nombres == list(NOMBRES_TUTTE_BICICLOS_F2_R1CS):
        return "biciclos_f2"
    if nombres == list(NOMBRES_TUTTE_ACICLICO_K4_R1CS):
        return "aciclico_k4"
    if nombres == list(NOMBRES_LAPLACIANO_K4_R1CS):
        return "laplaciano"
    return "flujo"


def _auditar_fichero(directorio, tallo):
    """Audita una tripleta ``.r1cs``/``.sym``/``.wtns`` y la clasifica."""
    ruta_r1cs = "%s.r1cs" % tallo
    rutas = {extension: os.path.join(directorio, "%s.%s" % (tallo, extension))
             for extension in ("r1cs", "sym", "wtns")}
    entrada = {
        "nombre": tallo,
        "ruta": ruta_r1cs,
        "familia": "desconocida",
        "n_wires": None,
        "n_constraints": None,
        "perfil_estructural": None,
        "clasificacion": "entrada_incompleta",
        "familia_falla": None,
        "rc": 1,
        "r1cs_sha256": None,
    }
    if not all(os.path.isfile(ruta) for ruta in rutas.values()):
        return entrada
    try:
        with open(rutas["r1cs"], "rb") as f:
            r1cs = f.read()
        with open(rutas["sym"], "rb") as f:
            sym = f.read()
        with open(rutas["wtns"], "rb") as f:
            wtns = f.read()
        familia = _familia_de(sym)
        if familia == "dag":
            resultado = auditar_tutte_dag_aciclico_r1cs(r1cs, sym, wtns)
        elif familia == "bipolar":
            resultado = auditar_tutte_bipolar_r1cs(r1cs, sym, wtns)
        elif familia == "calibre":
            resultado = auditar_tutte_calibre_r1cs(r1cs, sym, wtns)
        elif familia == "flujo_v4":
            resultado = auditar_tutte_flujo_v4_r1cs(r1cs, sym, wtns)
        elif familia == "ciclos_f2":
            resultado = auditar_tutte_ciclos_f2_r1cs(r1cs, sym, wtns)
        elif familia == "biciclos_f2":
            resultado = auditar_tutte_biciclos_f2_r1cs(r1cs, sym, wtns)
        elif familia == "aciclico_k4":
            resultado = auditar_tutte_aciclico_k4_r1cs(r1cs, sym, wtns)
        elif familia == "laplaciano":
            resultado = auditar_laplaciano_k4_r1cs(r1cs, sym, wtns)
        else:
            resultado = auditar_tutte_flujo_sin_ceros_r1cs(r1cs, sym, wtns)
    except Exception:  # noqa: BLE001 - una entrada rota no detiene el lote
        entrada["clasificacion"] = "entrada_invalida"
        entrada["familia_falla"] = None
        entrada["rc"] = 1
        return entrada
    jacobiano = perfil_jacobiano_fp(r1cs, wtns)
    entrada.update({
        "familia": familia,
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "perfil_estructural": _perfil_estructural(r1cs),
        "rango_jacobiano_fp": jacobiano["rango_jacobiano_fp"],
        "grados_libertad_locales": jacobiano["grados_libertad_locales"],
        "redundancia_restricciones": (
            resultado["n_constraints"] - jacobiano["rango_jacobiano_fp"]),
        "regimen_grados_libertad": regimen_grados_libertad(
            jacobiano["grados_libertad_locales"], resultado.get("n_modelos")),
        "clasificacion": resultado["clasificacion"],
        "familia_falla": _familia_falla_de(familia, resultado),
        "rc": resultado["rc"],
        "r1cs_sha256": _sha256_bytes(r1cs),
    })
    return entrada


def _clave_natural(tallo):
    """Orden numerico para ``fixture_0``..``fixture_11``.

    Los lotes del kit exportan dieciseis fixtures; el orden lexicografico
    colocaria ``fixture_10`` entre ``fixture_1`` y ``fixture_2``. La
    clave separa los tramos de digitos para conservar el orden del
    indice, que es el que publican ``reporte.json`` y ``SHA256SUMS``.
    """
    clave = []
    tramo = ""
    for caracter in tallo:
        if tramo and caracter.isdigit() != tramo[-1].isdigit():
            clave.append((0, int(tramo)) if tramo.isdigit()
                         else (1, tramo))
            tramo = ""
        tramo += caracter
    if tramo:
        clave.append((0, int(tramo)) if tramo.isdigit() else (1, tramo))
    return tuple(clave)


def _auditar_directorio(directorio):
    if not os.path.isdir(directorio):
        raise ValueError("el lote no es un directorio: %s"
                         % os.path.basename(directorio))
    tallos = set()
    for archivo in os.listdir(directorio):
        ruta = os.path.join(directorio, archivo)
        if not os.path.isfile(ruta):
            continue
        for extension in (".r1cs", ".sym", ".wtns"):
            if archivo.endswith(extension):
                tallos.add(archivo[:-len(extension)])
                break
    return [_auditar_fichero(directorio, tallo)
            for tallo in sorted(tallos, key=_clave_natural)]


def auditar_lote_r1cs(directorio, salida_dir=None):
    """H_ZK_52: audita un lote y escribe ``lote.json`` y ``lote.sarif``.

    Recorre deterministamente los tallos ``.r1cs``/``.sym``/``.wtns`` del
    directorio (pares o ternas), clasifica cada uno con RC 0/1/2 y emite un
    resumen consolidado y un SARIF v2.1.0. Devuelve el resumen como diccionario;
    ``rc`` global es 1 si hay entradas invalidas, 2 si hay vulnerables y 0 si
    todas certifican.
    """
    entradas = _auditar_directorio(directorio)
    salida = salida_dir if salida_dir is not None else directorio
    os.makedirs(salida, exist_ok=True)
    texto_json = _texto_lote_json(entradas)
    texto_sarif = _texto_lote_sarif(entradas)
    with open(os.path.join(salida, NOMBRE_LOTE_JSON), "w",
              encoding="utf-8", newline="\n") as f:
        f.write(texto_json)
    with open(os.path.join(salida, NOMBRE_LOTE_SARIF), "w",
              encoding="utf-8", newline="\n") as f:
        f.write(texto_sarif)
    resumen = _resumen_lote(entradas)
    resumen["archivo_json"] = NOMBRE_LOTE_JSON
    resumen["archivo_sarif"] = NOMBRE_LOTE_SARIF
    return resumen


def _sarif(fixtures):
    resultados = []
    for indice, fixture in enumerate(fixtures):
        entrada = fixture["reporte"]
        nivel = "note" if entrada["rc"] == 0 else "error"
        if entrada["familia"] == "dag":
            detalle = ("%d orientaciones aciclicas"
                       % entrada["orientaciones_aciclicas"])
        elif entrada["familia"] == "bipolar":
            detalle = ("%d bipolares (0,3), beta %d"
                       % (entrada["orientaciones_bipolares_0_3"],
                          entrada["beta_k4"]))
        elif entrada["familia"] == "calibre":
            detalle = ("%d modelo(s), calibre presente %s, testigo "
                       "canonico %s"
                       % (entrada["n_modelos"],
                          entrada["calibre_presente"],
                          entrada["testigo_canonico"]))
        elif entrada["familia"] == "flujo_v4":
            detalle = ("%d modelo(s), compuertas presentes %s, %d flujo(s) "
                       "cero"
                       % (entrada["n_modelos"],
                          entrada["compuertas_presentes"],
                          entrada["num_flujos_cero"]))
        elif entrada["familia"] == "ciclos_f2":
            detalle = ("%d modelo(s) binarios, continuo %s, en kernel %s"
                       % (entrada["n_modelos_binarios"],
                          entrada["continuo"],
                          entrada["en_kernel_f2"]))
        elif entrada["familia"] == "biciclos_f2":
            detalle = ("%d modelo(s) binarios, compuerta T1 %s, en B(K4) %s"
                       % (entrada["n_modelos_binarios"],
                          entrada["compuerta_t1"],
                          entrada["en_biciclos"]))
        elif entrada["familia"] == "aciclico_k4":
            detalle = ("%d modelo(s) binarios, aciclico %s, compuerta T3 %s"
                       % (entrada["n_modelos_binarios"],
                          entrada["aciclico"],
                          entrada["compuerta_t3"]))
        elif entrada["familia"] == "laplaciano":
            detalle = ("calibre %s, preimagen entera %s, torsion %s"
                       % (entrada["calibre"],
                          entrada["preimagen_entera"],
                          entrada["torsion"]))
        else:
            detalle = ("%d aristas con flujo cero"
                       % entrada["num_flujos_cero"])
        resultados.append({
            "ruleId": entrada["clasificacion"],
            "level": nivel,
            "message": {
                "text": ("%s: %s (RC %d, %s)"
                         % (entrada["nombre"], entrada["clasificacion"],
                            entrada["rc"], detalle)),
            },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {
                        "uri": _nombre_fixture(indice, "r1cs"),
                    },
                },
            }],
            "properties": {
                "familia": entrada["familia"],
                "familia_falla": entrada["familia_falla"],
                "rc": entrada["rc"],
                "n_wires": entrada["n_wires"],
                "n_constraints": entrada["n_constraints"],
                "perfil_estructural": entrada["perfil_estructural"],
                "rango_jacobiano_fp": entrada["rango_jacobiano_fp"],
                "grados_libertad_locales":
                    entrada["grados_libertad_locales"],
                "redundancia_restricciones":
                    entrada["redundancia_restricciones"],
                "regimen_grados_libertad":
                    entrada["regimen_grados_libertad"],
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


def _texto_verificador(ancla, fixtures):
    nombres_fixtures = "(%s)" % ", ".join(
        '"%s"' % _nombre_fixture(indice, "r1cs")
        for indice in range(len(FIXTURES_KIT)))
    codigos = [0 if blindada else 2 for _, _, blindada in FIXTURES_KIT]
    perfiles = [(fixture["reporte"]["perfil_estructural"]["cables"],
                 fixture["reporte"]["perfil_estructural"]["restricciones"],
                 fixture["reporte"]["perfil_estructural"]["beta1"])
                for fixture in fixtures]
    jacobianos = [(fixture["reporte"]["rango_jacobiano_fp"],
                   fixture["reporte"]["grados_libertad_locales"])
                  for fixture in fixtures]
    regimenes = [fixture["reporte"]["regimen_grados_libertad"]
                 for fixture in fixtures]
    redundancias = [fixture["reporte"]["redundancia_restricciones"]
                    for fixture in fixtures]
    texto = _PLANTILLA_VERIFICADOR
    texto = texto.replace("@ANCLA@", ancla)
    texto = texto.replace("@ESQUEMA_LOTE@", ESQUEMA_LOTE)
    texto = texto.replace("@ESQUEMA@", ESQUEMA_KIT)
    texto = texto.replace("@VERSION@", __version__)
    texto = texto.replace("@SUMAS@", NOMBRE_SUMAS)
    texto = texto.replace("@LOTE_JSON@", NOMBRE_LOTE_JSON)
    texto = texto.replace("@LOTE_SARIF@", NOMBRE_LOTE_SARIF)
    texto = texto.replace("@FIXTURES@", nombres_fixtures)
    texto = texto.replace("@NUM_FIXTURES@", str(len(FIXTURES_KIT)))
    texto = texto.replace("@CODIGOS@", repr(codigos))
    texto = texto.replace("@FAMILIAS@", repr(list(FAMILIAS_KIT)))
    texto = texto.replace(
        "@FAMILIAS_FALLA@", repr(list(FAMILIAS_FALLA_KIT)))
    texto = texto.replace("@PERFILES@", repr(perfiles))
    texto = texto.replace("@JACOBIANOS@", repr(jacobianos))
    texto = texto.replace("@REGIMENES@", repr(regimenes))
    texto = texto.replace("@REDUNDANCIAS@", repr(redundancias))
    return texto


def exportar_kit_auditoria(directorio):
    """Escribe el kit determinista en ``directorio`` y devuelve su resumen."""
    fixtures = [_construir_fixture(indice, nombre, familia, blindada)
                for indice, (nombre, familia, blindada)
                in enumerate(FIXTURES_KIT)]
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
    entradas_lote = [
        _entrada_lote(fixture["reporte"], _nombre_fixture(indice, "r1cs"))
        for indice, fixture in enumerate(fixtures)]
    archivos[NOMBRE_LOTE_JSON] = _texto_lote_json(
        entradas_lote).encode("utf-8")
    archivos[NOMBRE_LOTE_SARIF] = _texto_lote_sarif(
        entradas_lote).encode("utf-8")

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
        f.write(_texto_verificador(ancla, fixtures))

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
