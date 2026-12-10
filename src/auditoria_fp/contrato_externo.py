"""Contrato estricto para escanear un ``.r1cs`` externo con ``platino-scan``.

El gate sellado de ``zk-bench`` acepta ``--r1cs`` fuera de ``build/``, pero su
``--sym`` opcional se ignora en silencio cuando la ruta no existe y su
``--dominios`` no valida la estructura del JSON.  Esta capa comprueba ambas
cosas antes de invocar el binario sellado, copia el artefacto a un directorio
temporal fuera de ``build/`` y devuelve un documento con los SHA-256 de las
entradas y el dictamen del gate.

No escribe ni resella nada dentro de ``zk-bench``: solo lee y copia.  El hijo
se ejecuta con ``python3 -B`` para no dejar ``__pycache__``.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile

from .aritmetica import es_primo
from .r1cs_binario import parsear_sym

MAGIC = b"r1cs"
VERSION = 1
SECCION_CABECERA = 1
SECCION_RESTRICCIONES = 2
SECCION_WIRE2LABEL = 3
SECCIONES = (SECCION_CABECERA, SECCION_RESTRICCIONES, SECCION_WIRE2LABEL)
MAX_FIELD_SIZE = 64
NOMBRE_SENAL = re.compile(r"^[A-Za-z_][A-Za-z0-9_.\[\]]*$")


class ContratoInvalido(ValueError):
    pass


def sha256_bytes(datos):
    return hashlib.sha256(datos).hexdigest()


def sha256_archivo(ruta):
    with open(ruta, "rb") as f:
        return sha256_bytes(f.read())


def _u32(datos, pos):
    if pos + 4 > len(datos):
        raise ContratoInvalido("archivo truncado en el byte %d" % pos)
    return struct.unpack("<I", datos[pos:pos + 4])[0]


def _u64(datos, pos):
    if pos + 8 > len(datos):
        raise ContratoInvalido("archivo truncado en el byte %d" % pos)
    return struct.unpack("<Q", datos[pos:pos + 8])[0]


def leer_cabecera_r1cs(datos):
    """Lee la cabecera iden3 y valida lo que el wrapper necesita.

    No exige que ``wire2label`` coincida con ``n_wires``: el artefacto sellado
    de ``zk-bench`` declara 70 cables y trae 69 entradas en esa seccion.  Esa
    discrepancia se publica como aviso, no como rechazo, porque el gate
    sellado ya la acepta y aqui no se reescribe ningun sello.
    """
    if not isinstance(datos, (bytes, bytearray)):
        raise ContratoInvalido("se esperaban bytes")
    datos = bytes(datos)
    if len(datos) < 12:
        raise ContratoInvalido("archivo demasiado corto")
    if datos[:4] != MAGIC:
        raise ContratoInvalido("magic distinto de b'r1cs'")
    if _u32(datos, 4) != VERSION:
        raise ContratoInvalido("version no soportada")
    n_secciones = _u32(datos, 8)
    if not 1 <= n_secciones <= len(SECCIONES):
        raise ContratoInvalido("numero de secciones fuera de rango")
    pos = 12
    directorio = {}
    for _ in range(n_secciones):
        tipo = _u32(datos, pos)
        pos += 4
        tamano = _u64(datos, pos)
        pos += 8
        if tipo not in SECCIONES:
            raise ContratoInvalido("tipo de seccion desconocido: %d" % tipo)
        if tipo in directorio:
            raise ContratoInvalido("seccion %d repetida" % tipo)
        if tamano > len(datos) - pos:
            raise ContratoInvalido("la seccion %d excede el archivo" % tipo)
        directorio[tipo] = (pos, tamano)
        pos += tamano
    if pos != len(datos):
        raise ContratoInvalido("bytes sobrantes tras las secciones")
    if SECCION_CABECERA not in directorio:
        raise ContratoInvalido("falta la seccion de cabecera")
    if SECCION_RESTRICCIONES not in directorio:
        raise ContratoInvalido("falta la seccion de restricciones")

    inicio, tamano = directorio[SECCION_CABECERA]
    cabecera = datos[inicio:inicio + tamano]
    if len(cabecera) < 4:
        raise ContratoInvalido("cabecera truncada")
    n8 = _u32(cabecera, 0)
    if not 1 <= n8 <= MAX_FIELD_SIZE:
        raise ContratoInvalido("field_size fuera de rango")
    if len(cabecera) != 4 + n8 + 28:
        raise ContratoInvalido("cabecera con tamano inesperado")
    p = int.from_bytes(cabecera[4:4 + n8], "little")
    if p <= 1 or p % 2 == 0 or not es_primo(p):
        raise ContratoInvalido("el primo de la cabecera no es primo impar")
    q = 4 + n8
    n_wires = _u32(cabecera, q)
    n_pub_out = _u32(cabecera, q + 4)
    n_pub_in = _u32(cabecera, q + 8)
    n_prv_in = _u32(cabecera, q + 12)
    n_labels = _u64(cabecera, q + 16)
    n_constraints = _u32(cabecera, q + 24)
    if n_wires < 1:
        raise ContratoInvalido("nWires debe incluir el cable constante")
    if 1 + n_pub_out + n_pub_in + n_prv_in > n_wires:
        raise ContratoInvalido("la descomposicion de cables excede nWires")
    if n_labels > n_wires:
        raise ContratoInvalido("nLabels no puede superar nWires")

    wire2label_presente = SECCION_WIRE2LABEL in directorio
    wire2label_declarado = 0
    wire2label_entradas = 0
    if wire2label_presente:
        inicio, tamano = directorio[SECCION_WIRE2LABEL]
        seccion = datos[inicio:inicio + tamano]
        if len(seccion) < 8 or (len(seccion) - 8) % 8:
            raise ContratoInvalido("wire2label con tamano invalido")
        wire2label_declarado = _u64(seccion, 0)
        wire2label_entradas = (len(seccion) - 8) // 8
    coincide = (not wire2label_presente
                or (wire2label_declarado == n_wires
                    and wire2label_entradas == n_wires))

    return {
        "field_size": n8,
        "p": p,
        "n_wires": n_wires,
        "n_pub_out": n_pub_out,
        "n_pub_in": n_pub_in,
        "n_prv_in": n_prv_in,
        "n_labels": n_labels,
        "n_constraints": n_constraints,
        "wire2label_presente": wire2label_presente,
        "wire2label_declarado": wire2label_declarado,
        "wire2label_entradas": wire2label_entradas,
        "wire2label_coincide": coincide,
        "sha256": sha256_bytes(datos),
    }


def validar_sym(ruta, n_wires):
    if not os.path.isfile(ruta):
        raise ContratoInvalido("--sym no existe: %s" % ruta)
    try:
        with open(ruta, encoding="utf-8") as f:
            simbolos = parsear_sym(f.read())
    except (OSError, UnicodeDecodeError, ValueError) as e:
        raise ContratoInvalido("--sym invalido: %s" % e)
    nombres = []
    for simbolo in simbolos:
        if simbolo["wire"] >= n_wires:
            raise ContratoInvalido("--sym: cable %d fuera de nWires" %
                                   simbolo["wire"])
        nombres.append(simbolo["nombre"])
    if len(set(nombres)) != len(nombres):
        raise ContratoInvalido("--sym: nombre de senal repetido")
    return simbolos


def validar_dominios(doc, p, nombres_sym=None):
    """Valida el mapa ``senal -> None | [enteros crecientes en F_p]``."""
    if not isinstance(doc, dict):
        raise ContratoInvalido("--dominios debe ser un objeto JSON")
    valores = 0
    presentes = []
    ausentes = []
    for clave, dominio in doc.items():
        if not isinstance(clave, str) or not NOMBRE_SENAL.match(clave):
            raise ContratoInvalido("--dominios: nombre de senal invalido: %r"
                                   % (clave,))
        if dominio is None:
            continue
        if not isinstance(dominio, list):
            raise ContratoInvalido("--dominios: %s no es lista ni null" % clave)
        anterior = -1
        for valor in dominio:
            if isinstance(valor, bool) or not isinstance(valor, int):
                raise ContratoInvalido(
                    "--dominios: %s contiene un valor no entero" % clave)
            if valor < 0 or valor >= p:
                raise ContratoInvalido(
                    "--dominios: %s sale de F_p: %d" % (clave, valor))
            if valor <= anterior:
                raise ContratoInvalido(
                    "--dominios: %s no es estrictamente creciente" % clave)
            anterior = valor
            valores += 1
        if nombres_sym is not None:
            if clave in nombres_sym:
                presentes.append(clave)
            else:
                ausentes.append(clave)
    return {
        "claves": len(doc),
        "valores": valores,
        "claves_presentes_en_sym": sorted(presentes),
        "claves_ausentes_en_sym": sorted(ausentes),
    }


def resolver_zk_bench(ruta=None):
    candidatos = []
    if ruta:
        candidatos.append(ruta)
    if os.environ.get("ZK_BENCH_DIR"):
        candidatos.append(os.environ["ZK_BENCH_DIR"])
    candidatos.append(os.path.join(tempfile.gettempdir(), "zk-bench"))
    for candidato in candidatos:
        if candidato and os.path.isfile(
                os.path.join(candidato, "platino_scan.py")):
            return os.path.abspath(candidato)
    raise ContratoInvalido(
        "no se encontro platino_scan.py; pasa --zk-bench o ZK_BENCH_DIR")


def preparar_temporal(ruta_r1cs, ruta_sym=None):
    temporal = tempfile.mkdtemp(prefix="auditoria-fp-externo-")
    base = os.path.basename(ruta_r1cs)
    r1cs = os.path.join(temporal, base)
    shutil.copyfile(ruta_r1cs, r1cs)
    sym = None
    if ruta_sym:
        sym = os.path.join(temporal, os.path.basename(ruta_sym))
        shutil.copyfile(ruta_sym, sym)
    fuera_build = "build" not in os.path.normpath(temporal).split(os.sep)
    return temporal, r1cs, sym, fuera_build


def invocar_platino_scan(zk_bench, r1cs, testigo, sym=None, cuerpo=None,
                         dominios=None, especificacion=None):
    comando = [sys.executable, "-B",
               os.path.join(zk_bench, "platino_scan.py"),
               "--r1cs", r1cs, "--testigo", testigo, "--formato", "json"]
    if sym:
        comando.extend(["--sym", sym])
    if cuerpo:
        comando.extend(["--cuerpo", cuerpo])
    if dominios:
        comando.extend(["--dominios", dominios])
    if especificacion:
        comando.extend(["--especificacion", especificacion])
    proceso = subprocess.run(comando, cwd=zk_bench, check=False,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             text=True)
    if proceso.returncode in (0, 1):
        try:
            doc = json.loads(proceso.stdout)
        except ValueError:
            return None, proceso.returncode, (
                "platino_scan no devolvio JSON valido: %s"
                % proceso.stdout.strip()[:400])
        if not isinstance(doc, dict) or doc.get(
                "esquema") != "platino-scan/hallazgos-v1":
            return None, proceso.returncode, (
                "platino_scan devolvio un documento con esquema inesperado")
        return doc, proceso.returncode, None
    error = proceso.stderr.strip() or ("platino_scan RC %d"
                                       % proceso.returncode)
    return None, proceso.returncode, error


def construir(args):
    try:
        zk_bench = resolver_zk_bench(args.zk_bench)
    except ContratoInvalido as e:
        return None, 2, str(e)
    if not os.path.isfile(args.r1cs):
        return None, 2, "--r1cs no existe: %s" % args.r1cs
    try:
        with open(args.r1cs, "rb") as f:
            datos = f.read()
        cabecera = leer_cabecera_r1cs(datos)
    except (OSError, ContratoInvalido) as e:
        return None, 2, "r1cs: %s" % e

    simbolos = []
    nombres_sym = None
    sym_sha = None
    if args.sym:
        try:
            simbolos = validar_sym(args.sym, cabecera["n_wires"])
            sym_sha = sha256_archivo(args.sym)
            nombres_sym = {s["nombre"] for s in simbolos}
        except (OSError, ContratoInvalido) as e:
            return None, 2, str(e)
    elif args.especificacion:
        return None, 2, "--especificacion se declara por nombre y exige --sym"

    dominios = None
    dominios_sha = None
    validacion_dominios = None
    if args.dominios:
        try:
            with open(args.dominios, "rb") as f:
                datos_dominios = f.read()
            dominios = json.loads(datos_dominios.decode("utf-8"))
            validacion_dominios = validar_dominios(
                dominios, cabecera["p"], nombres_sym)
            dominios_sha = sha256_bytes(datos_dominios)
        except (OSError, UnicodeDecodeError, ValueError, ContratoInvalido) as e:
            return None, 2, "--dominios: %s" % e

    if not os.path.isfile(args.testigo):
        return None, 2, "--testigo no existe: %s" % args.testigo
    if args.especificacion:
        if not os.path.isfile(args.especificacion):
            return None, 2, "--especificacion no existe: %s" % args.especificacion
        try:
            with open(args.especificacion, encoding="utf-8") as f:
                if not isinstance(json.load(f), dict):
                    return None, 2, "--especificacion debe ser un objeto JSON"
        except (OSError, UnicodeDecodeError, ValueError) as e:
            return None, 2, "--especificacion invalida: %s" % e

    temporal, r1cs_tmp, sym_tmp, fuera_build = preparar_temporal(
        args.r1cs, args.sym)
    try:
        doc_gate, rc_gate, error = invocar_platino_scan(
            zk_bench, r1cs_tmp, args.testigo, sym_tmp, args.cuerpo,
            args.dominios, args.especificacion)
    finally:
        shutil.rmtree(temporal, ignore_errors=True)
    if doc_gate is None:
        return None, rc_gate, error

    r1cs_sha = sha256_bytes(datos)
    coincide = doc_gate.get("r1cs_sha256") == r1cs_sha
    if args.sym:
        coincide = coincide and doc_gate.get("sym_sha256") == sym_sha
    if args.dominios:
        coincide = coincide and doc_gate.get("dominios_sha256") == dominios_sha
    if not coincide:
        return None, 2, "el gate devolvio hashes que no coinciden con la entrada"

    validacion = {
        "r1cs": "ok",
        "sym": "ok" if args.sym else "ausente",
        "sym_senales": len(simbolos),
        "dominios": "ok" if args.dominios else "ausente",
        "dominios_claves": (validacion_dominios or {}).get("claves", 0),
        "dominios_valores": (validacion_dominios or {}).get("valores", 0),
        "dominios_claves_presentes_en_sym": (
            validacion_dominios or {}).get("claves_presentes_en_sym", []),
        "dominios_claves_ausentes_en_sym": (
            validacion_dominios or {}).get("claves_ausentes_en_sym", []),
        "especificacion": "ok" if args.especificacion else "ausente",
        "temporal_fuera_de_build": fuera_build,
        "sha256_coincide": coincide,
        "wire2label_declarado": cabecera["wire2label_declarado"],
        "wire2label_entradas": cabecera["wire2label_entradas"],
        "wire2label_coincide": cabecera["wire2label_coincide"],
    }
    doc = {
        "esquema": "auditoria-fp/contrato-externo-v1",
        "r1cs_sha256": r1cs_sha,
        "sym_sha256": sym_sha,
        "dominios_sha256": dominios_sha,
        "primo": str(cabecera["p"]),
        "cables": cabecera["n_wires"],
        "restricciones": cabecera["n_constraints"],
        "validacion": validacion,
        "platino_scan": doc_gate,
    }
    doc["digest"] = hashlib.sha256(
        json.dumps({k: v for k, v in doc.items() if k != "digest"},
                   sort_keys=True, separators=(",", ":"),
                   ensure_ascii=False).encode("utf-8")).hexdigest()
    return doc, rc_gate, None


def _imprimir(doc):
    gate = doc["platino_scan"]
    print("contrato externo  r1cs=%s  p=%s  cables=%d"
          % (doc["r1cs_sha256"][:16], doc["primo"], doc["cables"]))
    validacion = doc["validacion"]
    print("  sym=%s (%d senales)  dominios=%s (%d claves/%d valores)  "
          "temporal_fuera_build=%s"
          % (validacion["sym"], validacion["sym_senales"],
             validacion["dominios"], validacion["dominios_claves"],
             validacion["dominios_valores"],
             "si" if validacion["temporal_fuera_de_build"] else "no"))
    print("  platino-scan: veredicto=%s defectos=%d sin_dominio=%d"
          % (gate["veredicto"], gate["defectos"],
             gate["sin_especificacion_dominio"]))
    print("  digest %s" % doc["digest"])


def _parser():
    ap = argparse.ArgumentParser(prog="contrato_externo")
    ap.add_argument("--r1cs", required=True,
                    help="ruta a un .r1cs externo")
    ap.add_argument("--sym", default=None,
                    help="ruta al .sym; si se da, debe existir")
    ap.add_argument("--testigo", required=True,
                    help="ruta al .wtns o JSON del testigo")
    ap.add_argument("--dominios", default=None)
    ap.add_argument("--especificacion", default=None)
    ap.add_argument("--cuerpo", default=None)
    ap.add_argument("--zk-bench", default=None)
    ap.add_argument("--formato", choices=("json", "texto"), default="texto")
    return ap


def main(argv=None):
    args = _parser().parse_args(argv)
    doc, rc, error = construir(args)
    if doc is None:
        sys.stderr.write(error + "\n")
        return rc if rc else 2
    if args.formato == "json":
        print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False))
    else:
        _imprimir(doc)
    return rc


if __name__ == "__main__":
    sys.exit(main())
