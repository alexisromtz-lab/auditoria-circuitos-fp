#!/usr/bin/env python3
"""Orquestador local fail-closed para el staging de publicaciones.

Contrato
--------
* ``--dry-run`` (por defecto) no toca la red: valida el recibo ZK, los
  borradores canonicos, los payloads de Dev.to y Postiz, y emite un reporte
  JSON determinista.  Si el manifiesto local no existe, lo crea.
* ``--stage-drafts`` exige credenciales, sube el articulo a Dev.to
  exclusivamente como borrador (``published: false``) y encola el post en
  Postiz exclusivamente como borrador (``type: draft``).  Guarda los IDs
  devueltos en ``docs/publicaciones/REGISTRO_PUBLICACIONES.json``.

Nunca publica.  Nunca imprime secretos.  Solo biblioteca estandar; sin
``float``, sin reloj y sin dependencias externas.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent

ESQUEMA = "auditoria-circuitos-fp/publicaciones"
VERSION_REGISTRO = 1
ESTADOS = ("borrador_local", "staged_devto", "queued_postiz", "publicado")
UTM_MEDIUM = "social"
CAMPANA_POR_DEFECTO = "h-zk-eco-1"
TIMEOUT = 20

DEVTO_TITULO_MAX = 128
DEVTO_CUERPO_MIN = 400
DEVTO_CUERPO_MAX = 100000
POSTIZ_CONTENIDO_MAX = 3000

ALLOWLIST_ENTORNO = (
    "DEV_TO_API_KEY",
    "DEVTO_API_KEY",
    "DEVTO_API_URL",
    "POSTIZ_API_KEY",
    "POSTIZ_API_URL",
    "POSTIZ_ENDPOINT",
    "POSTIZ_BASE_URL",
    "POSTIZ_INTEGRATION_ID",
    "POSTIZ_LINKEDIN_INTEGRATION_ID",
    "POSTIZ_AUTH_SCHEME",
    "POSTIZ_DATE",
    "POSTIZ_SETTINGS_TYPE",
)

CLAVES_SECRETAS = ("DEV_TO_API_KEY", "DEVTO_API_KEY", "POSTIZ_API_KEY")

PLACEHOLDERS_CONOCIDOS = (
    "DEVTO_URL",
    "DOI_ZENODO_AUDITORIA_FP",
    "DOI_ZENODO",
    "REPO_URL",
)

_RE_PLACEHOLDER = re.compile(r"\[([A-Z][A-Z0-9_]{2,})\]")
_RE_MARCA = re.compile(
    r"(NO PUBLICAR|BORRADOR interno|Requiere OK explicit[oa]|"
    r"Requiere OK expl[ií]cito|No enviar ni programar|NO subir)",
    re.IGNORECASE,
)
_RE_H1 = re.compile(r"^#\s+(.+?)\s*$")
_RE_FECHA = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z$")


class FalloHTTP(Exception):
    """Fallo de transporte sin exponer cabeceras ni credenciales."""


def _sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def _sha256_texto(texto):
    return _sha256_bytes(texto.encode("utf-8"))


def _sha256_archivo(ruta):
    return _sha256_bytes(Path(ruta).read_bytes())


def _json_determinista(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2) + "\n"


def _escribir_json_atomico(ruta, obj):
    ruta = Path(ruta)
    ruta.parent.mkdir(parents=True, exist_ok=True)
    data = _json_determinista(obj).encode("utf-8")
    fd, tmp = tempfile.mkstemp(prefix=".tmp-", dir=str(ruta.parent))
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
        os.replace(tmp, ruta)
    except BaseException:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise


def _ruta_registro(raiz):
    return Path(raiz) / "docs" / "publicaciones" / "REGISTRO_PUBLICACIONES.json"


def _ruta_borradores(raiz):
    return Path(raiz) / "docs" / "publicaciones" / "borradores"


def canal_de(archivo):
    nombre = Path(archivo).name.upper()
    if "DEVTO" in nombre or "DEV_TO" in nombre:
        return "devto"
    if "LINKEDIN" in nombre or "POSTIZ" in nombre:
        return "linkedin"
    if "HACKER" in nombre or "HN" in nombre:
        return "hackernews"
    if "ZENODO" in nombre:
        return "zenodo"
    if "CORREO" in nombre:
        return "correos"
    return "otros"


def utm_source_de(canal):
    return {
        "devto": "devto",
        "linkedin": "linkedin",
        "hackernews": "hackernews",
        "zenodo": "zenodo",
        "correos": "email",
    }.get(canal, "otros")


def campana_de(archivo):
    return CAMPANA_POR_DEFECTO if archivo.startswith("h-zk-eco-1/") else "auditoria-circuitos-fp"


def leer_indice(ruta):
    """Extrae la tabla ``| archivo | rol | audiencia |`` del indice."""
    texto = Path(ruta).read_text(encoding="utf-8")
    piezas = []
    for linea in texto.splitlines():
        s = linea.strip()
        if not s.startswith("|"):
            continue
        celdas = [c.strip() for c in s.strip("|").split("|")]
        if len(celdas) < 3:
            continue
        archivo_match = re.search(r"`?([A-Za-z0-9_./-]+\.md)`?", celdas[0])
        if not archivo_match:
            continue
        archivo = archivo_match.group(1)
        piezas.append({
            "archivo": archivo,
            "rol": celdas[1],
            "audiencia": celdas[2],
        })
    return piezas


def leer_y_validar_indice(raiz):
    ruta = _ruta_borradores(raiz) / "INDICE_BORRADORES.md"
    if not ruta.is_file():
        return [], ["indice:ausente"]
    try:
        piezas = leer_indice(ruta)
    except OSError:
        return [], ["indice:ilegible"]
    if not piezas:
        return [], ["indice:vacio"]

    errores = []
    vistos = set()
    for pieza in piezas:
        archivo = pieza["archivo"]
        if archivo in vistos:
            errores.append("indice:duplicado:%s" % archivo)
        vistos.add(archivo)
        draft = _ruta_borradores(raiz) / archivo
        if not draft.is_file():
            errores.append("indice:falta_archivo:%s" % archivo)
        elif draft.stat().st_size == 0:
            errores.append("indice:archivo_vacio:%s" % archivo)

    canales = {canal_de(p["archivo"]) for p in piezas}
    if "devto" not in canales:
        errores.append("indice:sin_pieza_devto")
    if "linkedin" not in canales:
        errores.append("indice:sin_pieza_postiz")
    return piezas, errores


def _completar(valor, claves):
    base = dict(valor) if isinstance(valor, dict) else {}
    for clave in claves:
        base.setdefault(clave, None)
    return base


def _entrada_registro(pieza, raiz):
    archivo = pieza["archivo"]
    ruta = _ruta_borradores(raiz) / archivo
    canal = canal_de(archivo)
    return {
        "id": archivo,
        "archivo": archivo,
        "rol": pieza["rol"],
        "audiencia": pieza["audiencia"],
        "canal": canal,
        "estado": "borrador_local",
        "sha256": _sha256_archivo(ruta),
        "utm": {
            "utm_source": utm_source_de(canal),
            "utm_medium": UTM_MEDIUM,
            "utm_campaign": campana_de(archivo),
        },
        "urls": _completar(None, ("publica", "devto", "doi", "repo")),
        "ids": _completar(
            None,
            ("devto_article_id", "postiz_post_id", "postiz_integration_id"),
        ),
        "publicado": None,
    }


def construir_registro(piezas, raiz):
    entradas = [_entrada_registro(p, raiz) for p in sorted(piezas, key=lambda x: x["archivo"])]
    return {
        "schema": ESQUEMA,
        "version": VERSION_REGISTRO,
        "utm": {
            "utm_medium": UTM_MEDIUM,
            "utm_campaign": CAMPANA_POR_DEFECTO,
        },
        "urls": _completar(None, ("repo", "doi")),
        "piezas": entradas,
    }


def _validar_entrada(entrada):
    errores = []
    estado = entrada.get("estado")
    urls = entrada.get("urls") or {}
    ids = entrada.get("ids") or {}
    if estado not in ESTADOS:
        errores.append("estado_invalido:%s" % estado)
    if estado == "staged_devto":
        if not ids.get("devto_article_id"):
            errores.append("staged_devto_sin_id")
        if not (urls.get("devto") or urls.get("publica")):
            errores.append("staged_devto_sin_url")
    if estado == "queued_postiz" and not ids.get("postiz_post_id"):
        errores.append("queued_postiz_sin_id")
    if estado == "publicado":
        if not (urls.get("publica") or urls.get("devto") or urls.get("doi")):
            errores.append("publicado_sin_url_doi")
        if not entrada.get("publicado"):
            errores.append("publicado_sin_registro")
    return errores


def fusionar_registro(registro, piezas, raiz):
    errores = []
    avisos = []
    if not isinstance(registro, dict):
        return None, ["registro:estructura"], avisos
    if registro.get("schema") != ESQUEMA:
        errores.append("registro:schema")
    if registro.get("version") != VERSION_REGISTRO:
        errores.append("registro:version")

    existentes = {}
    for entrada in registro.get("piezas", []):
        if not isinstance(entrada, dict) or not entrada.get("id"):
            errores.append("registro:pieza_mal_formada")
            continue
        if entrada["id"] in existentes:
            errores.append("registro:duplicado:%s" % entrada["id"])
            continue
        existentes[entrada["id"]] = entrada

    catalogo = {p["archivo"]: p for p in piezas}
    for sobrante in sorted(set(existentes) - set(catalogo)):
        errores.append("registro:pieza_fuera_de_indice:%s" % sobrante)

    nuevas = []
    for archivo in sorted(catalogo):
        pieza = catalogo[archivo]
        actual = existentes.get(archivo) or {}
        estado = actual.get("estado", "borrador_local")
        sha_actual = _sha256_archivo(_ruta_borradores(raiz) / archivo)
        sha_guardado = actual.get("sha256")
        if estado != "borrador_local":
            if not sha_guardado:
                errores.append("registro:sha_ausente:%s" % archivo)
            elif sha_guardado != sha_actual:
                errores.append("registro:borrador_modificado_tras_stage:%s" % archivo)

        canal = canal_de(archivo)
        entrada = dict(actual)
        entrada.update({
            "id": archivo,
            "archivo": archivo,
            "rol": pieza["rol"],
            "audiencia": pieza["audiencia"],
            "canal": canal,
            "estado": estado,
            "sha256": sha_actual if estado == "borrador_local" else (sha_guardado or sha_actual),
            "utm": {
                "utm_source": utm_source_de(canal),
                "utm_medium": UTM_MEDIUM,
                "utm_campaign": campana_de(archivo),
            },
            "urls": _completar(actual.get("urls"), ("publica", "devto", "doi", "repo")),
            "ids": _completar(
                actual.get("ids"),
                ("devto_article_id", "postiz_post_id", "postiz_integration_id"),
            ),
            "publicado": actual.get("publicado"),
        })
        for fallo in _validar_entrada(entrada):
            errores.append("registro:%s:%s" % (archivo, fallo))
        nuevas.append(entrada)

    registro["schema"] = ESQUEMA
    registro["version"] = VERSION_REGISTRO
    registro.setdefault("utm", {})
    registro["utm"]["utm_medium"] = UTM_MEDIUM
    registro["utm"].setdefault("utm_campaign", CAMPANA_POR_DEFECTO)
    registro["urls"] = _completar(registro.get("urls"), ("repo", "doi"))
    registro["piezas"] = nuevas
    return registro, errores, avisos


def preparar_registro(raiz, piezas):
    ruta = _ruta_registro(raiz)
    if not ruta.is_file():
        return construir_registro(piezas, raiz), [], ["registro:inicializado"]
    try:
        registro = json.loads(ruta.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None, ["registro:ilegible"], []
    return fusionar_registro(registro, piezas, raiz)


def ejecutar_comando(comando, raiz, timeout=120):
    entorno = os.environ.copy()
    entorno["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        comando,
        cwd=str(raiz),
        env=entorno,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    return proc.returncode, proc.stdout, proc.stderr


CADENA_RECIBOS = (
    ("H_ZK_PORT_21", "portabilidad_ff_c3_frontera_m4.py"),
    ("H_ZK_PORT_24", "portabilidad_ff_c3_cota_afilada.py"),
    ("H_ZK_PORT_26", "portabilidad_ff_c3_certificado_om2.py"),
    ("H_ZK_PORT_33", "portabilidad_ff_c3_regimen_ancla.py"),
    ("H_ZK_CADENA_34", "portabilidad_ff_c3_cadena_ops.py"),
    ("H_ZK_ECO_1", "auditoria_ecosistema_ff.py"),
)


def verificar_cadena(raiz, runner=None, timeout=120):
    """Los recibos de la cadena de plegadura en RC 0.

    Se comprueban aparte del contrato porque un borrador puede citar un
    umbral que un recibo posterior dejo obsoleto: si algun eslabon no
    verifica, el staging se aborta sin tocar la red.
    """
    runner = runner or ejecutar_comando
    eslabones = []
    errores = []
    for nombre, modulo in CADENA_RECIBOS:
        comando = [sys.executable, "-B", str(Path(raiz) / modulo), "--check"]
        try:
            rc, _salida, _error = runner(comando, raiz)
        except Exception as exc:
            eslabones.append({"eslabon": nombre, "rc": None, "ok": False})
            errores.append("cadena:%s:excepcion:%s"
                           % (nombre, type(exc).__name__))
            continue
        eslabones.append({"eslabon": nombre, "rc": rc, "ok": rc == 0})
        if rc != 0:
            errores.append("cadena:%s:RC %s" % (nombre, rc))
    return {"eslabones": eslabones, "errores": errores}


def verificar_contrato(raiz, runner=None, timeout=120):
    """Ejecuta el recibo ZK y la higiene de borradores; ambos deben dar RC 0."""
    runner = runner or ejecutar_comando
    comandos = (
        (
            "auditar_config_zk --verificar",
            [
                sys.executable,
                "-B",
                str(Path(raiz) / "auditar_config_zk.py"),
                "--verificar",
                str(Path(raiz) / "RECIBO_AUDITORIA_CONFIG_ZK.json"),
            ],
        ),
        (
            "tests/test_borradores_canonicos.py",
            [
                sys.executable,
                "-B",
                str(Path(raiz) / "tests" / "test_borradores_canonicos.py"),
            ],
        ),
    )
    comprobaciones = []
    errores = []
    for nombre, comando in comandos:
        try:
            rc, _salida, _error = runner(comando, raiz)
        except Exception as exc:
            comprobaciones.append({"comprobacion": nombre, "rc": None, "ok": False})
            errores.append("contrato:%s:excepcion:%s" % (nombre, type(exc).__name__))
            continue
        comprobaciones.append({"comprobacion": nombre, "rc": rc, "ok": rc == 0})
        if rc != 0:
            errores.append("contrato:%s:RC %s" % (nombre, rc))
    return {"comprobaciones": comprobaciones, "errores": errores}


def _parsear_dotenv(texto):
    valores = {}
    for linea in texto.splitlines():
        s = linea.strip()
        if not s or s.startswith("#"):
            continue
        if s.startswith("export "):
            s = s[7:].strip()
        if "=" not in s:
            continue
        clave, valor = s.split("=", 1)
        clave = clave.strip()
        if clave not in ALLOWLIST_ENTORNO:
            continue
        valor = valor.strip()
        if len(valor) >= 2 and valor[0] == valor[-1] and valor[0] in "\"'":
            valor = valor[1:-1]
        elif " #" in valor:
            valor = valor.split(" #", 1)[0].strip()
        if valor:
            valores[clave] = valor
    return valores


def cargar_entorno(raiz, environ=None):
    """Carga solo variables de la allowlist.  No imprime ni persiste valores."""
    fuente = dict(os.environ if environ is None else environ)
    valores = {}
    origenes = {}
    for clave in ALLOWLIST_ENTORNO:
        valor = fuente.get(clave)
        if valor:
            valores[clave] = valor
            origenes[clave] = "entorno"

    raiz = Path(raiz)
    for ruta, nombre in (
        (raiz / ".env", ".env"),
        (raiz.parent / "primer" / ".env", "../primer/.env"),
    ):
        if not ruta.is_file():
            continue
        try:
            datos = _parsear_dotenv(ruta.read_text(encoding="utf-8", errors="replace"))
        except OSError:
            continue
        for clave, valor in datos.items():
            if clave not in valores:
                valores[clave] = valor
                origenes[clave] = nombre
    return valores, origenes


def valor_entorno(valores, *claves):
    for clave in claves:
        if valores.get(clave):
            return valores[clave]
    return None


def resumen_entorno(valores, origenes):
    def estado(*claves):
        for clave in claves:
            if valores.get(clave):
                return {
                    "presente": True,
                    "fuente": origenes.get(clave),
                    "variable": clave,
                }
        return {"presente": False, "fuente": None, "variable": claves[0]}

    return {
        "DEV_TO_API_KEY": estado("DEV_TO_API_KEY", "DEVTO_API_KEY"),
        "POSTIZ_API_KEY": estado("POSTIZ_API_KEY"),
        "POSTIZ_API_URL": estado("POSTIZ_API_URL", "POSTIZ_ENDPOINT", "POSTIZ_BASE_URL"),
        "POSTIZ_INTEGRATION_ID": estado(
            "POSTIZ_INTEGRATION_ID", "POSTIZ_LINKEDIN_INTEGRATION_ID"
        ),
    }


def redactar(texto, valores):
    secretos = sorted(
        {valores[k] for k in CLAVES_SECRETAS if valores.get(k)},
        key=len,
        reverse=True,
    )
    for secreto in secretos:
        texto = texto.replace(secreto, "***")
    return texto


def _url_devto(valores):
    base = valor_entorno(valores, "DEVTO_API_URL") or "https://dev.to/api"
    base = base.rstrip("/")
    return base if base.endswith("/articles") else base + "/articles"


def _url_postiz(valores):
    base = (
        valor_entorno(valores, "POSTIZ_API_URL", "POSTIZ_ENDPOINT", "POSTIZ_BASE_URL")
        or "https://api.postiz.com/public/v1"
    )
    base = base.rstrip("/")
    return base if base.endswith("/posts") else base + "/posts"


def _validar_url_endpoint(url):
    partes = urllib.parse.urlparse(url)
    if partes.scheme not in ("http", "https") or not partes.netloc:
        return "url_invalida"
    if partes.username or partes.password:
        return "url_con_credenciales"
    if partes.scheme != "https" and partes.hostname not in ("localhost", "127.0.0.1", "::1"):
        return "url_no_https"
    return None


def _url_segura(url):
    partes = urllib.parse.urlparse(url)
    return urllib.parse.urlunparse((partes.scheme, partes.netloc, partes.path, "", "", ""))


def _http_request(metodo, url, headers, payload=None, timeout=TIMEOUT):
    data = None
    cabeceras = dict(headers)
    if payload is not None:
        data = json.dumps(
            payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")
        ).encode("utf-8")
        cabeceras["Content-Type"] = "application/json"
    peticion = urllib.request.Request(url, data=data, headers=cabeceras, method=metodo)
    try:
        with urllib.request.urlopen(peticion, timeout=timeout) as respuesta:
            return respuesta.status, respuesta.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as exc:
        return exc.code, exc.read().decode("utf-8", errors="replace")
    except (urllib.error.URLError, OSError) as exc:
        motivo = getattr(exc, "reason", exc)
        raise FalloHTTP("fallo_de_red:%s" % type(motivo).__name__) from None


def _cabeceras_devto(api_key):
    return {
        "api-key": api_key,
        "Accept": "application/json",
        "User-Agent": "auditoria-circuitos-fp-orquestador/1",
    }


def _cabeceras_postiz(api_key, valores):
    esquema = (valores.get("POSTIZ_AUTH_SCHEME") or "").strip()
    autorizacion = ("%s %s" % (esquema, api_key)).strip() if esquema else api_key
    return {
        "Authorization": autorizacion,
        "Accept": "application/json",
        "User-Agent": "auditoria-circuitos-fp-orquestador/1",
    }


def _json_de(cuerpo):
    try:
        return json.loads(cuerpo)
    except (TypeError, ValueError):
        return None


def _inicio_contenido(lineas):
    i = 0
    while i < len(lineas) and not lineas[i].strip():
        i += 1
    while i < len(lineas) and lineas[i].strip().startswith("<!--"):
        while i < len(lineas) and "-->" not in lineas[i]:
            i += 1
        i += 1
        while i < len(lineas) and not lineas[i].strip():
            i += 1
    if i >= len(lineas):
        return i

    cabeza = "\n".join(lineas[i:i + 15]).lower()
    es_aviso = any(
        marca in cabeza
        for marca in ("no publicar", "borrador", "requiere ok", "estado:")
    )
    if not es_aviso:
        return i

    for j in range(i, min(len(lineas), i + 30)):
        if lineas[j].strip() == "---":
            return j + 1

    j = i
    while j < len(lineas):
        s = lineas[j].strip()
        if (not s or s.startswith(">") or s.startswith("<!--")
                or s.startswith("---") or "borrador" in s.lower()
                or "no publicar" in s.lower()):
            j += 1
            continue
        break
    return j


def sanitizar(texto):
    lineas = texto.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    inicio = _inicio_contenido(lineas)
    cuerpo = "\n".join(lineas[inicio:])
    cuerpo = re.sub(r"<!--.*?-->", "", cuerpo, flags=re.DOTALL)
    cuerpo = re.sub(r"(?m)^#+\s*BORRADOR[^\n]*\n?", "", cuerpo)
    cuerpo = re.sub(r"(?m)^>\s*Estado:[^\n]*\n?", "", cuerpo)
    return cuerpo.strip() + "\n"


def _es_aviso(texto):
    bajo = texto.lower()
    return "borrador" in bajo or "no publicar" in bajo


def extraer_articulo_devto(texto):
    cuerpo = sanitizar(texto)
    lineas = cuerpo.split("\n")
    titulo = None
    indice = None
    for i, linea in enumerate(lineas):
        match = _RE_H1.match(linea)
        if match and not _es_aviso(match.group(1)):
            titulo = match.group(1).strip()
            indice = i
            break
    if titulo is None:
        return None, cuerpo, ["payload:devto:sin_titulo"]
    resto = "\n".join(lineas[indice + 1:]).strip() + "\n"
    return titulo, resto, []


def _descripcion(markdown, maximo=255):
    texto = markdown
    texto = re.sub(r"```.*?```", " ", texto, flags=re.DOTALL)
    texto = re.sub(r"<!--.*?-->", " ", texto, flags=re.DOTALL)
    texto = re.sub(r"!\[[^\]]*\]\([^)]*\)", " ", texto)
    texto = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", texto)
    texto = re.sub(r"`([^`]+)`", r"\1", texto)
    texto = re.sub(r"\$[^$]*\$", " ", texto)
    texto = re.sub(r"[#>*_~|]+", " ", texto)
    texto = re.sub(r"\s+", " ", texto).strip()
    if len(texto) > maximo:
        corte = texto[:maximo - 3].rsplit(" ", 1)[0].rstrip(" ,.;:")
        texto = corte + "..."
    return texto


def marcas_internas(texto):
    return sorted({m.group(0) for m in _RE_MARCA.finditer(texto)})


def placeholders(texto):
    return sorted(set(_RE_PLACEHOLDER.findall(texto)))


def _url_pieza(registro, canal, clave):
    for pieza in registro.get("piezas", []):
        if pieza.get("canal") == canal:
            valor = (pieza.get("urls") or {}).get(clave)
            if valor:
                return valor
    return None


def reemplazos_registro(registro, pieza):
    superior = registro.get("urls") or {}
    locales = pieza.get("urls") or {}
    utm = pieza.get("utm") or {}
    doi = locales.get("doi") or superior.get("doi") or _url_pieza(registro, "zenodo", "doi")
    repo = locales.get("repo") or superior.get("repo") or _url_pieza(registro, "zenodo", "repo")
    devto = locales.get("devto") or superior.get("devto") or _url_pieza(registro, "devto", "devto")
    mapa = {
        "DEVTO_URL": devto,
        "DOI_ZENODO_AUDITORIA_FP": doi,
        "DOI_ZENODO": doi,
        "REPO_URL": repo,
    }
    return {
        clave: _url_con_utm(valor, utm)
        for clave, valor in mapa.items()
        if valor
    }


def _url_con_utm(url, utm):
    if not url:
        return url
    partes = urllib.parse.urlparse(url)
    if partes.scheme not in ("http", "https") or not partes.netloc:
        return url
    consulta = dict(urllib.parse.parse_qsl(partes.query, keep_blank_values=True))
    for clave in ("utm_source", "utm_medium", "utm_campaign"):
        valor = utm.get(clave)
        if valor and not consulta.get(clave):
            consulta[clave] = valor
    return urllib.parse.urlunparse(
        partes._replace(query=urllib.parse.urlencode(sorted(consulta.items())))
    )


def aplicar_reemplazos(texto, reemplazos):
    for clave, valor in reemplazos.items():
        texto = texto.replace("[%s]" % clave, valor)
    return texto


def _pendientes(texto):
    conocidos = [p for p in placeholders(texto) if p in PLACEHOLDERS_CONOCIDOS]
    desconocidos = [p for p in placeholders(texto) if p not in PLACEHOLDERS_CONOCIDOS]
    return conocidos, desconocidos


def _pieza_por_canal(registro, canal):
    for pieza in registro.get("piezas", []):
        if pieza.get("canal") == canal:
            return pieza
    return None


def construir_payload_devto(raiz, registro, pieza):
    ruta = _ruta_borradores(raiz) / pieza["archivo"]
    texto = ruta.read_text(encoding="utf-8")
    titulo, cuerpo, errores = extraer_articulo_devto(texto)
    reemplazos = reemplazos_registro(registro, pieza)
    cuerpo = aplicar_reemplazos(cuerpo, reemplazos)
    pendientes, desconocidos = _pendientes(cuerpo)

    payload = {"article": {
        "title": titulo,
        "body_markdown": cuerpo,
        "published": False,
        "tags": ["zk", "cryptography", "halo2", "circom"],
        "description": _descripcion(cuerpo),
    }}
    canonical = (pieza.get("urls") or {}).get("publica")
    if canonical:
        payload["article"]["canonical_url"] = canonical

    errores = list(errores)
    avisos = []
    if titulo is None:
        return None, errores, avisos, pendientes
    if payload["article"]["published"] is not False:
        errores.append("payload:devto:published_debe_ser_false")
    if not titulo.strip():
        errores.append("payload:devto:titulo_vacio")
    elif len(titulo) > DEVTO_TITULO_MAX:
        errores.append("payload:devto:titulo_%d>%d" % (len(titulo), DEVTO_TITULO_MAX))
    if len(cuerpo.strip()) < DEVTO_CUERPO_MIN:
        errores.append("payload:devto:cuerpo_corto")
    if len(cuerpo) > DEVTO_CUERPO_MAX:
        errores.append("payload:devto:cuerpo_%d>%d" % (len(cuerpo), DEVTO_CUERPO_MAX))
    marcas = marcas_internas(titulo + "\n" + cuerpo)
    if marcas:
        errores.append("payload:devto:marcas_internas:%s" % ",".join(marcas))
    tags = payload["article"].get("tags") or []
    if len(tags) > 4:
        errores.append("payload:devto:tags>4")
    for tag in tags:
        if not re.fullmatch(r"[a-z0-9]+", tag):
            errores.append("payload:devto:tag_invalido:%s" % tag)
    if len(payload["article"].get("description") or "") > 255:
        errores.append("payload:devto:description>255")
    if pendientes:
        avisos.append("payload:devto:placeholders_pendientes:%s" % ",".join(pendientes))
    if desconocidos:
        avisos.append("payload:devto:placeholders_desconocidos:%s" % ",".join(desconocidos))
    return payload, errores, avisos, pendientes


def construir_payload_postiz(raiz, registro, pieza, valores, modo):
    ruta = _ruta_borradores(raiz) / pieza["archivo"]
    texto = ruta.read_text(encoding="utf-8")
    contenido = sanitizar(texto)
    reemplazos = reemplazos_registro(registro, pieza)
    contenido = aplicar_reemplazos(contenido, reemplazos)
    pendientes, desconocidos = _pendientes(contenido)

    integracion = (
        valor_entorno(valores, "POSTIZ_INTEGRATION_ID", "POSTIZ_LINKEDIN_INTEGRATION_ID")
        or (pieza.get("ids") or {}).get("postiz_integration_id")
        or "PENDIENTE"
    )
    tipo_settings = valores.get("POSTIZ_SETTINGS_TYPE") or "linkedin"
    payload = {
        "type": "draft",
        "posts": [{
            "integration": {"id": integracion},
            "value": [{"content": contenido, "image": []}],
            "settings": {"__type": tipo_settings},
        }],
    }
    fecha = valores.get("POSTIZ_DATE") or pieza.get("programado_para")
    if fecha:
        payload["date"] = fecha

    errores = []
    avisos = []
    if payload.get("type") != "draft":
        errores.append("payload:postiz:type_debe_ser_draft")
    posts = payload.get("posts")
    if not isinstance(posts, list) or len(posts) != 1:
        errores.append("payload:postiz:posts")
        return None, errores, avisos, pendientes
    post = posts[0]
    if not (post.get("integration") or {}).get("id"):
        errores.append("payload:postiz:integracion_ausente")
    elif post["integration"]["id"] == "PENDIENTE":
        avisos.append("payload:postiz:integracion_pendiente")
    valores_post = post.get("value")
    if not isinstance(valores_post, list) or len(valores_post) != 1:
        errores.append("payload:postiz:value")
        return None, errores, avisos, pendientes
    contenido_final = valores_post[0].get("content") or ""
    if not contenido_final.strip():
        errores.append("payload:postiz:contenido_vacio")
    if len(contenido_final) > POSTIZ_CONTENIDO_MAX:
        errores.append(
            "payload:postiz:contenido_%d>%d"
            % (len(contenido_final), POSTIZ_CONTENIDO_MAX)
        )
    marcas = marcas_internas(contenido_final)
    if marcas:
        errores.append("payload:postiz:marcas_internas:%s" % ",".join(marcas))
    if not (post.get("settings") or {}).get("__type"):
        errores.append("payload:postiz:settings")
    fecha_payload = payload.get("date")
    if fecha_payload is not None and (
        not isinstance(fecha_payload, str) or not _RE_FECHA.match(fecha_payload)
    ):
        errores.append("payload:postiz:fecha_invalida")
    if pendientes:
        avisos.append("payload:postiz:placeholders_pendientes:%s" % ",".join(pendientes))
    if desconocidos:
        avisos.append("payload:postiz:placeholders_desconocidos:%s" % ",".join(desconocidos))
    return payload, errores, avisos, pendientes


def construir_payloads(raiz, registro, valores, modo):
    errores = []
    avisos = []
    salida = {}

    devto = _pieza_por_canal(registro, "devto")
    if devto is None:
        errores.append("payload:sin_pieza_devto")
    else:
        payload, errs, warns, pendientes = construir_payload_devto(raiz, registro, devto)
        errores.extend(errs)
        avisos.extend(warns)
        salida["devto"] = {
            "payload": payload,
            "valido": not errs,
            "published": payload["article"]["published"] if payload else None,
            "titulo": payload["article"]["title"] if payload else None,
            "caracteres_titulo": len(payload["article"]["title"]) if payload else 0,
            "caracteres_cuerpo": len(payload["article"]["body_markdown"]) if payload else 0,
            "payload_sha256": _sha256_texto(_json_determinista(payload)) if payload else None,
            "placeholders_pendientes": pendientes,
            "destino": _url_segura(_url_devto(valores)),
            "errores": errs,
            "avisos": warns,
        }

    postiz = _pieza_por_canal(registro, "linkedin")
    if postiz is None:
        errores.append("payload:sin_pieza_postiz")
    else:
        payload, errs, warns, pendientes = construir_payload_postiz(
            raiz, registro, postiz, valores, modo
        )
        errores.extend(errs)
        avisos.extend(warns)
        contenido = ""
        integracion = "PENDIENTE"
        if payload:
            contenido = payload["posts"][0]["value"][0]["content"]
            integracion = payload["posts"][0]["integration"]["id"]
        salida["postiz"] = {
            "payload": payload,
            "valido": not errs,
            "tipo": payload.get("type") if payload else None,
            "caracteres_contenido": len(contenido),
            "integracion_presente": integracion not in (None, "PENDIENTE"),
            "payload_sha256": _sha256_texto(_json_determinista(payload)) if payload else None,
            "placeholders_pendientes": pendientes,
            "destino": _url_segura(_url_postiz(valores)),
            "errores": errs,
            "avisos": warns,
        }
    return salida, errores, avisos


def _entorno_listo(entorno, registro):
    devto = (entorno.get("DEV_TO_API_KEY") or {}).get("presente")
    postiz = (entorno.get("POSTIZ_API_KEY") or {}).get("presente")
    integracion = (entorno.get("POSTIZ_INTEGRATION_ID") or {}).get("presente")
    if not integracion and registro:
        integracion = any(
            (p.get("ids") or {}).get("postiz_integration_id")
            for p in registro.get("piezas", [])
            if p.get("canal") == "linkedin"
        )
    return bool(devto and postiz and integracion)


def ejecutar_stage(raiz, registro, valores, payloads, http=None, timeout=TIMEOUT):
    http = http or _http_request
    errores = []
    avisos = []
    acciones = []
    escrito = False

    devto = _pieza_por_canal(registro, "devto")
    postiz = _pieza_por_canal(registro, "linkedin")
    if devto is None:
        errores.append("stage:sin_pieza_devto")
    if postiz is None:
        errores.append("stage:sin_pieza_postiz")

    devto_key = valor_entorno(valores, "DEV_TO_API_KEY", "DEVTO_API_KEY")
    postiz_key = valor_entorno(valores, "POSTIZ_API_KEY")
    integracion = (
        valor_entorno(valores, "POSTIZ_INTEGRATION_ID", "POSTIZ_LINKEDIN_INTEGRATION_ID")
        or ((postiz or {}).get("ids") or {}).get("postiz_integration_id")
    )
    if not devto_key:
        errores.append("entorno:DEV_TO_API_KEY_ausente")
    if not postiz_key:
        errores.append("entorno:POSTIZ_API_KEY_ausente")
    if not integracion:
        errores.append("entorno:POSTIZ_INTEGRATION_ID_ausente")

    url_devto = _url_devto(valores)
    url_postiz = _url_postiz(valores)
    for nombre, url in (("devto", url_devto), ("postiz", url_postiz)):
        fallo = _validar_url_endpoint(url)
        if fallo:
            errores.append("http:%s:%s" % (nombre, fallo))

    if errores:
        return registro, errores, avisos, acciones, escrito

    if ((devto.get("ids") or {}).get("devto_article_id")
            and devto.get("estado") in ("staged_devto", "publicado")):
        avisos.append("devto:ya_etiquetado")
    else:
        payload = (payloads.get("devto") or {}).get("payload")
        if not payload:
            errores.append("stage:payload_devto_ausente")
            return registro, errores, avisos, acciones, escrito
        try:
            status, cuerpo = http(
                "POST", url_devto, _cabeceras_devto(devto_key), payload, timeout
            )
        except (FalloHTTP, OSError) as exc:
            errores.append("devto:%s" % exc)
            return registro, errores, avisos, acciones, escrito
        if not 200 <= status < 300:
            errores.append("devto:http_%d" % status)
            return registro, errores, avisos, acciones, escrito
        datos = _json_de(cuerpo)
        if not isinstance(datos, dict):
            errores.append("devto:respuesta_no_json")
            return registro, errores, avisos, acciones, escrito
        article_id = datos.get("id")
        if article_id is None:
            errores.append("devto:respuesta_sin_id")
            return registro, errores, avisos, acciones, escrito
        devto.setdefault("ids", {})["devto_article_id"] = article_id
        devto.setdefault("urls", {})["devto"] = datos.get("url")
        devto["estado"] = "staged_devto"
        _escribir_json_atomico(_ruta_registro(raiz), registro)
        escrito = True
        acciones.append("devto:borrador_creado:%s" % article_id)

    payload_postiz, errs_postiz, warns_postiz, _ = construir_payload_postiz(
        raiz, registro, postiz, valores, "stage"
    )
    errores.extend(errs_postiz)
    avisos.extend(warns_postiz)
    if errores:
        return registro, errores, avisos, acciones, escrito

    if ((postiz.get("ids") or {}).get("postiz_post_id")
            and postiz.get("estado") in ("queued_postiz", "publicado")):
        avisos.append("postiz:ya_encolado")
    else:
        try:
            status, cuerpo = http(
                "POST", url_postiz, _cabeceras_postiz(postiz_key, valores),
                payload_postiz, timeout,
            )
        except (FalloHTTP, OSError) as exc:
            errores.append("postiz:%s" % exc)
            return registro, errores, avisos, acciones, escrito
        if not 200 <= status < 300:
            errores.append("postiz:http_%d" % status)
            return registro, errores, avisos, acciones, escrito
        datos = _json_de(cuerpo)
        if not isinstance(datos, dict):
            errores.append("postiz:respuesta_no_json")
            return registro, errores, avisos, acciones, escrito
        postiz_id = datos.get("id")
        if postiz_id is None:
            posts = datos.get("posts")
            if isinstance(posts, list) and posts and isinstance(posts[0], dict):
                postiz_id = posts[0].get("id")
        if postiz_id is None:
            errores.append("postiz:respuesta_sin_id")
            return registro, errores, avisos, acciones, escrito
        postiz.setdefault("ids", {})["postiz_post_id"] = postiz_id
        postiz.setdefault("ids", {})["postiz_integration_id"] = integracion
        postiz["estado"] = "queued_postiz"
        _escribir_json_atomico(_ruta_registro(raiz), registro)
        escrito = True
        acciones.append("postiz:borrador_encolado:%s" % postiz_id)

    return registro, errores, avisos, acciones, escrito


def _payloads_reporte(payloads):
    salida = {}
    for nombre, datos in payloads.items():
        salida[nombre] = {k: v for k, v in datos.items() if k != "payload"}
    return salida


def _piezas_reporte(registro):
    salida = []
    if not registro:
        return salida
    for pieza in sorted(registro.get("piezas", []), key=lambda x: x["id"]):
        urls = pieza.get("urls") or {}
        ids = pieza.get("ids") or {}
        salida.append({
            "id": pieza["id"],
            "canal": pieza.get("canal"),
            "estado": pieza.get("estado"),
            "sha256": pieza.get("sha256"),
            "devto_url": urls.get("devto"),
            "doi": urls.get("doi"),
            "postiz_post_id": ids.get("postiz_post_id"),
        })
    return salida


def orquestar(raiz=RAIZ, modo="dry-run", timeout=TIMEOUT, runner=None,
              http=None, environ=None):
    raiz = Path(raiz).resolve()
    errores = []
    avisos = []

    piezas, errs_indice = leer_y_validar_indice(raiz)
    errores.extend(errs_indice)

    contrato = {"comprobaciones": [], "errores": []}
    cadena = {"eslabones": [], "errores": []}
    if not errs_indice:
        contrato = verificar_contrato(raiz, runner=runner, timeout=timeout)
        errores.extend(contrato["errores"])
        cadena = verificar_cadena(raiz, runner=runner, timeout=timeout)
        errores.extend(cadena["errores"])

    registro = None
    if not errs_indice:
        registro, errs_registro, avisos_registro = preparar_registro(raiz, piezas)
        errores.extend(errs_registro)
        avisos.extend(avisos_registro)

    valores, origenes = cargar_entorno(raiz, environ=environ)
    entorno = resumen_entorno(valores, origenes)

    payloads = {}
    if registro is not None and not errores:
        payloads, errs_payloads, avisos_payloads = construir_payloads(
            raiz, registro, valores, modo
        )
        errores.extend(errs_payloads)
        avisos.extend(avisos_payloads)

    acciones = []
    escrito = False
    if modo == "dry-run" and registro is not None and not errores:
        ruta = _ruta_registro(raiz)
        if not ruta.is_file():
            _escribir_json_atomico(ruta, registro)
            escrito = True
            acciones.append("registro:creado")

    if modo == "stage":
        if errores:
            acciones.append("stage:abortado_sin_red")
        else:
            registro, errs_stage, avisos_stage, acciones_stage, escrito_stage = ejecutar_stage(
                raiz, registro, valores, payloads, http=http, timeout=timeout
            )
            errores.extend(errs_stage)
            avisos.extend(avisos_stage)
            acciones.extend(acciones_stage)
            escrito = escrito or escrito_stage

    payloads_ok = bool(payloads) and all(p.get("valido") for p in payloads.values())
    if errores:
        veredicto = "BLOQUEADO"
        rc = 2
    elif modo == "stage":
        veredicto = "STAGE_OK"
        rc = 0
    else:
        veredicto = "DRY_RUN_OK"
        rc = 0

    return {
        "schema": ESQUEMA + "/reporte",
        "modo": modo,
        "rc": rc,
        "veredicto": veredicto,
        "contrato": contrato,
        "cadena": cadena,
        "entorno": entorno,
        "listo_para_stage": bool(not errores and _entorno_listo(entorno, registro) and payloads_ok),
        "registro": {
            "ruta": "docs/publicaciones/REGISTRO_PUBLICACIONES.json",
            "escrito": escrito,
            "sha256": _sha256_texto(_json_determinista(registro)) if registro else None,
            "piezas": _piezas_reporte(registro),
        },
        "payloads": _payloads_reporte(payloads),
        "acciones": acciones,
        "errores": sorted(set(errores)),
        "avisos": sorted(set(avisos)),
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="valida sin red (modo por defecto)",
    )
    parser.add_argument(
        "--stage-drafts",
        action="store_true",
        help="crea borradores privados en Dev.to y Postiz",
    )
    parser.add_argument("--raiz", default=str(RAIZ))
    parser.add_argument("--timeout", type=int, default=TIMEOUT)
    args = parser.parse_args(argv)

    if args.dry_run and args.stage_drafts:
        print("RC 2: --dry-run y --stage-drafts son excluyentes")
        return 2

    modo = "stage" if args.stage_drafts else "dry-run"
    raiz = Path(args.raiz).resolve()
    valores, _origenes = cargar_entorno(raiz)
    try:
        reporte = orquestar(raiz, modo=modo, timeout=args.timeout)
    except Exception as exc:
        print(redactar(
            "RC 2: error interno: %s: %s" % (type(exc).__name__, exc), valores
        ))
        return 2

    salida = redactar(_json_determinista(reporte), valores)
    sys.stdout.write(salida)
    return 0 if reporte.get("rc") == 0 else 2


if __name__ == "__main__":
    sys.exit(main())
