#!/usr/bin/env python3
"""Tests offline del orquestador de publicaciones.

Sin red: Dev.to y Postiz se sustituyen por transportes falsos.  El contrato
real (recibo ZK + higiene de borradores) se ejecuta una vez como prueba de
integracion local.
"""

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
for _ruta in (str(RAIZ), str(RAIZ / "scripts")):
    if _ruta not in sys.path:
        sys.path.insert(0, _ruta)

import orquestar_publicaciones as op


DEVTO_TEXTO = """# BORRADOR — NO PUBLICAR

> Estado: borrador de prueba. No enviar ni programar.
> Reservar `[DOI_ZENODO_AUDITORIA_FP]`.

---

# Un titulo de prueba

""" + ("Texto exacto de prueba para el articulo. " * 30) + """

Archived: `[DOI_ZENODO_AUDITORIA_FP]`. Source: `[REPO_URL]`.
"""

POSTIZ_TEXTO = """# BORRADOR — NO PUBLICAR

> Estado: post de prueba. No programar.

---

Un post de prueba para LinkedIn con contenido suficiente.

Full: `[DEVTO_URL]` · Archived: `[DOI_ZENODO_AUDITORIA_FP]` · Source: `[REPO_URL]`

#ZKProofs #Halo2
"""

INDICE_TEXTO = """# Indice

| archivo | rol | audiencia |
|---|---|---|
| `h-zk-eco-1/BORRADOR_DEVTO_FF.md` | articulo | Dev.to |
| `h-zk-eco-1/BORRADOR_LINKEDIN_POSTIZ_FF.md` | post social | LinkedIn / Postiz |
"""

ENV_STAGE = {
    "DEV_TO_API_KEY": "dev-secreto-123",
    "POSTIZ_API_KEY": "postiz-secreto-456",
    "POSTIZ_INTEGRATION_ID": "int-1",
}


def _crear_fixture(base):
    raiz = Path(base) / "repo"
    borradores = raiz / "docs" / "publicaciones" / "borradores" / "h-zk-eco-1"
    borradores.mkdir(parents=True)
    (raiz / "docs" / "publicaciones" / "borradores" / "INDICE_BORRADORES.md").write_text(
        INDICE_TEXTO, encoding="utf-8"
    )
    (borradores / "BORRADOR_DEVTO_FF.md").write_text(DEVTO_TEXTO, encoding="utf-8")
    (borradores / "BORRADOR_LINKEDIN_POSTIZ_FF.md").write_text(
        POSTIZ_TEXTO, encoding="utf-8"
    )
    return raiz


def _runner_ok(comando, raiz):
    return 0, "RC 0", ""


class HTTPFalso:
    def __init__(self, status_devto=201, status_postiz=201):
        self.llamadas = []
        self.status_devto = status_devto
        self.status_postiz = status_postiz

    def __call__(self, metodo, url, headers, payload, timeout=20):
        self.llamadas.append({
            "metodo": metodo,
            "url": url,
            "headers": dict(headers),
            "payload": payload,
            "timeout": timeout,
        })
        if "/articles" in url:
            if self.status_devto != 201:
                return self.status_devto, "{}"
            return 201, json.dumps({
                "id": 123,
                "url": "https://dev.to/ejemplo/articulo",
            })
        if self.status_postiz != 201:
            return self.status_postiz, "{}"
        return 201, json.dumps({"id": "postiz-1", "posts": [{"id": "postiz-1"}]})


class TestIndice(unittest.TestCase):
    @unittest.skipUnless((RAIZ / "docs" / "publicaciones" / "borradores").is_dir(), "borradores archivados")
    def test_indice_real_nueve_piezas(self):
        piezas, errores = op.leer_y_validar_indice(RAIZ)
        self.assertEqual(errores, [])
        self.assertEqual(len(piezas), 9)
        canales = {op.canal_de(p["archivo"]) for p in piezas}
        self.assertEqual(
            canales,
            {"devto", "linkedin", "hackernews", "zenodo", "correos", "otros"},
        )


class TestContrato(unittest.TestCase):
    def test_orden_y_rc0(self):
        llamadas = []

        def runner(comando, raiz):
            llamadas.append(comando)
            return 0, "RC 0", ""

        contrato = op.verificar_contrato(RAIZ, runner=runner)
        self.assertEqual(contrato["errores"], [])
        self.assertEqual(len(llamadas), 2)
        self.assertIn("auditar_config_zk.py", llamadas[0][2])
        self.assertIn("--verificar", llamadas[0])
        self.assertIn("test_borradores_canonicos.py", llamadas[1][2])
        self.assertTrue(all(c["ok"] for c in contrato["comprobaciones"]))

    def test_fallo_sha_aborta(self):
        def runner(comando, raiz):
            if "auditar_config_zk.py" in comando[2]:
                return 1, "RC 1: sha256", ""
            return 0, "", ""

        contrato = op.verificar_contrato(RAIZ, runner=runner)
        self.assertEqual(
            contrato["errores"],
            ["contrato:auditar_config_zk --verificar:RC 1"],
        )
        self.assertFalse(contrato["comprobaciones"][0]["ok"])
        self.assertTrue(contrato["comprobaciones"][1]["ok"])

    def test_contrato_real_rc0(self):
        contrato = op.verificar_contrato(RAIZ)
        self.assertEqual(contrato["errores"], [])


class TestRegistro(unittest.TestCase):
    @unittest.skipUnless((RAIZ / "docs" / "publicaciones" / "borradores").is_dir(), "borradores archivados")
    def test_registro_por_defecto(self):
        piezas, _ = op.leer_y_validar_indice(RAIZ)
        registro = op.construir_registro(piezas, RAIZ)
        self.assertEqual(len(registro["piezas"]), 9)
        for pieza in registro["piezas"]:
            self.assertEqual(pieza["estado"], "borrador_local")
            self.assertEqual(pieza["utm"]["utm_medium"], "social")
            self.assertEqual(len(pieza["sha256"]), 64)


class TestPayloads(unittest.TestCase):
    def _registro(self, raiz):
        piezas, _ = op.leer_y_validar_indice(raiz)
        return op.construir_registro(piezas, raiz)

    def test_devto_privado_y_sin_marcas(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            registro = self._registro(raiz)
            pieza = op._pieza_por_canal(registro, "devto")
            payload, errores, avisos, pendientes = op.construir_payload_devto(
                raiz, registro, pieza
            )
            self.assertEqual(errores, [])
            self.assertIs(payload["article"]["published"], False)
            self.assertEqual(payload["article"]["title"], "Un titulo de prueba")
            self.assertNotIn("NO PUBLICAR", payload["article"]["body_markdown"])
            self.assertNotIn("BORRADOR", payload["article"]["body_markdown"])
            self.assertIn("DOI_ZENODO_AUDITORIA_FP", pendientes)
            self.assertLessEqual(len(payload["article"]["description"]), 255)
            self.assertGreaterEqual(
                len(payload["article"]["body_markdown"]), op.DEVTO_CUERPO_MIN
            )

    def test_postiz_draft_y_limite(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            registro = self._registro(raiz)
            pieza = op._pieza_por_canal(registro, "linkedin")
            payload, errores, avisos, pendientes = op.construir_payload_postiz(
                raiz, registro, pieza, {}, "dry-run"
            )
            self.assertEqual(errores, [])
            self.assertEqual(payload["type"], "draft")
            self.assertIn("payload:postiz:integracion_pendiente", avisos)
            self.assertEqual(payload["posts"][0]["settings"]["__type"], "linkedin")
            contenido = payload["posts"][0]["value"][0]["content"]
            self.assertLessEqual(len(contenido), op.POSTIZ_CONTENIDO_MAX)
            self.assertNotIn("NO PUBLICAR", contenido)
            self.assertIn("DEVTO_URL", pendientes)

    def test_placeholders_resueltos_desde_registro(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            registro = self._registro(raiz)
            registro["urls"]["doi"] = "10.5281/zenodo.123"
            registro["urls"]["repo"] = "https://github.com/ejemplo/repo"
            pieza = op._pieza_por_canal(registro, "linkedin")
            payload, errores, avisos, pendientes = op.construir_payload_postiz(
                raiz, registro, pieza, {"POSTIZ_INTEGRATION_ID": "int-1"}, "dry-run"
            )
            self.assertEqual(errores, [])
            contenido = payload["posts"][0]["value"][0]["content"]
            self.assertIn("10.5281/zenodo.123", contenido)
            self.assertIn("https://github.com/ejemplo/repo", contenido)
            self.assertNotIn("[DOI_ZENODO_AUDITORIA_FP]", contenido)
            self.assertEqual(pendientes, ["DEVTO_URL"])

    def test_descripcion_no_excede_255(self):
        texto = "palabra " * 200
        self.assertLessEqual(len(op._descripcion(texto)), 255)

    def test_utm_aplicado_a_enlaces(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            registro = self._registro(raiz)
            registro["urls"]["repo"] = "https://github.com/ejemplo/repo"
            devto = op._pieza_por_canal(registro, "devto")
            payload, errores, _avisos, _pendientes = op.construir_payload_devto(
                raiz, registro, devto
            )
            self.assertEqual(errores, [])
            cuerpo = payload["article"]["body_markdown"]
            self.assertIn("utm_source=devto", cuerpo)
            self.assertIn("utm_medium=social", cuerpo)
            self.assertIn("utm_campaign=h-zk-eco-1", cuerpo)

            devto["urls"]["devto"] = "https://dev.to/ejemplo/articulo"
            postiz = op._pieza_por_canal(registro, "linkedin")
            payload_post, errores_post, _a, _p = op.construir_payload_postiz(
                raiz, registro, postiz, {"POSTIZ_INTEGRATION_ID": "int-1"}, "dry-run"
            )
            self.assertEqual(errores_post, [])
            contenido = payload_post["posts"][0]["value"][0]["content"]
            self.assertIn("utm_source=linkedin", contenido)
            self.assertIn("utm_medium=social", contenido)
            self.assertIn("utm_campaign=h-zk-eco-1", contenido)


class TestDryRun(unittest.TestCase):
    def test_dry_run_rc0_y_registro(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            reporte = op.orquestar(raiz, "dry-run", runner=_runner_ok, environ={})
            self.assertEqual(reporte["rc"], 0, reporte["errores"])
            self.assertEqual(reporte["veredicto"], "DRY_RUN_OK")
            self.assertFalse(reporte["listo_para_stage"])
            self.assertEqual(len(reporte["registro"]["piezas"]), 2)
            self.assertTrue(op._ruta_registro(raiz).is_file())
            self.assertIs(reporte["payloads"]["devto"]["published"], False)
            self.assertEqual(reporte["payloads"]["postiz"]["tipo"], "draft")
            self.assertNotIn("payload", reporte["payloads"]["devto"])

            segundo = op.orquestar(raiz, "dry-run", runner=_runner_ok, environ={})
            self.assertEqual(reporte["payloads"], segundo["payloads"])
            self.assertEqual(
                reporte["registro"]["sha256"], segundo["registro"]["sha256"]
            )

    def test_dry_run_aborta_si_contrato_falla(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            reporte = op.orquestar(
                raiz, "dry-run", runner=lambda c, r: (1, "", ""), environ={}
            )
            self.assertEqual(reporte["rc"], 2)
            self.assertTrue(
                any(e.startswith("contrato:") for e in reporte["errores"])
            )
            self.assertFalse(op._ruta_registro(raiz).exists())

    @unittest.skipUnless((RAIZ / "docs" / "publicaciones" / "borradores").is_dir(), "borradores archivados")
    def test_dry_run_real_rc0(self):
        reporte = op.orquestar(RAIZ, "dry-run")
        self.assertEqual(reporte["rc"], 0, reporte["errores"])
        self.assertEqual(len(reporte["registro"]["piezas"]), 9)
        self.assertIs(reporte["payloads"]["devto"]["published"], False)
        self.assertEqual(reporte["payloads"]["postiz"]["tipo"], "draft")

    def test_dry_run_no_usa_red(self):
        class HTTPProhibido:
            def __call__(self, *args, **kwargs):
                raise AssertionError("dry-run no debe usar red")

        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            reporte = op.orquestar(
                raiz,
                "dry-run",
                runner=_runner_ok,
                http=HTTPProhibido(),
                environ=ENV_STAGE,
            )
            self.assertEqual(reporte["rc"], 0, reporte["errores"])
            self.assertTrue(reporte["listo_para_stage"])


class TestStage(unittest.TestCase):
    def test_stage_con_mocks_offline(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            http = HTTPFalso()
            reporte = op.orquestar(
                raiz, "stage", runner=_runner_ok, http=http, environ=ENV_STAGE
            )
            self.assertEqual(reporte["rc"], 0, reporte["errores"])
            self.assertEqual(reporte["veredicto"], "STAGE_OK")
            self.assertEqual(len(http.llamadas), 2)

            devto_call = http.llamadas[0]
            self.assertEqual(devto_call["metodo"], "POST")
            self.assertTrue(devto_call["url"].endswith("/articles"))
            self.assertEqual(devto_call["headers"]["api-key"], "dev-secreto-123")
            self.assertIs(devto_call["payload"]["article"]["published"], False)

            postiz_call = http.llamadas[1]
            self.assertTrue(postiz_call["url"].endswith("/posts"))
            self.assertEqual(postiz_call["payload"]["type"], "draft")
            self.assertEqual(
                postiz_call["payload"]["posts"][0]["integration"]["id"], "int-1"
            )
            contenido = postiz_call["payload"]["posts"][0]["value"][0]["content"]
            self.assertIn("https://dev.to/ejemplo/articulo", contenido)
            self.assertNotIn("[DEVTO_URL]", contenido)

            registro = json.loads(op._ruta_registro(raiz).read_text(encoding="utf-8"))
            estados = {p["canal"]: p for p in registro["piezas"]}
            self.assertEqual(estados["devto"]["estado"], "staged_devto")
            self.assertEqual(estados["linkedin"]["estado"], "queued_postiz")
            self.assertEqual(estados["devto"]["ids"]["devto_article_id"], 123)
            self.assertEqual(estados["linkedin"]["ids"]["postiz_post_id"], "postiz-1")

            texto = json.dumps(reporte, ensure_ascii=False)
            self.assertNotIn("dev-secreto-123", texto)
            self.assertNotIn("postiz-secreto-456", texto)

    def test_stage_sin_credenciales_no_toca_red(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            http = HTTPFalso()
            reporte = op.orquestar(
                raiz, "stage", runner=_runner_ok, http=http, environ={}
            )
            self.assertEqual(reporte["rc"], 2)
            self.assertEqual(http.llamadas, [])
            self.assertIn("entorno:DEV_TO_API_KEY_ausente", reporte["errores"])
            self.assertIn("entorno:POSTIZ_API_KEY_ausente", reporte["errores"])
            self.assertIn(
                "entorno:POSTIZ_INTEGRATION_ID_ausente", reporte["errores"]
            )

    def test_stage_http_error_no_escribe(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            http = HTTPFalso(status_devto=500)
            reporte = op.orquestar(
                raiz, "stage", runner=_runner_ok, http=http, environ=ENV_STAGE
            )
            self.assertEqual(reporte["rc"], 2)
            self.assertIn("devto:http_500", reporte["errores"])
            self.assertFalse(op._ruta_registro(raiz).exists())

    def test_stage_reintento_no_duplica(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            http = HTTPFalso()
            primero = op.orquestar(
                raiz, "stage", runner=_runner_ok, http=http, environ=ENV_STAGE
            )
            self.assertEqual(primero["rc"], 0, primero["errores"])
            self.assertEqual(len(http.llamadas), 2)

            segundo = op.orquestar(
                raiz, "stage", runner=_runner_ok, http=http, environ=ENV_STAGE
            )
            self.assertEqual(segundo["rc"], 0, segundo["errores"])
            self.assertEqual(len(http.llamadas), 2)
            self.assertIn("devto:ya_etiquetado", segundo["avisos"])
            self.assertIn("postiz:ya_encolado", segundo["avisos"])

    def test_stage_postiz_falla_persiste_devto(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            http = HTTPFalso(status_postiz=500)
            reporte = op.orquestar(
                raiz, "stage", runner=_runner_ok, http=http, environ=ENV_STAGE
            )
            self.assertEqual(reporte["rc"], 2)
            self.assertIn("postiz:http_500", reporte["errores"])

            registro = json.loads(op._ruta_registro(raiz).read_text(encoding="utf-8"))
            estados = {p["canal"]: p for p in registro["piezas"]}
            self.assertEqual(estados["devto"]["estado"], "staged_devto")
            self.assertEqual(estados["devto"]["ids"]["devto_article_id"], 123)
            self.assertEqual(estados["linkedin"]["estado"], "borrador_local")
            self.assertIsNone(estados["linkedin"]["ids"]["postiz_post_id"])

            http2 = HTTPFalso()
            reintento = op.orquestar(
                raiz, "stage", runner=_runner_ok, http=http2, environ=ENV_STAGE
            )
            self.assertEqual(reintento["rc"], 0, reintento["errores"])
            self.assertEqual(len(http2.llamadas), 1)
            self.assertIn("devto:ya_etiquetado", reintento["avisos"])
            piezas_rep = {p["canal"]: p for p in reintento["registro"]["piezas"]}
            self.assertEqual(piezas_rep["linkedin"]["estado"], "queued_postiz")

    def test_sha_modificado_tras_stage_bloquea(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = _crear_fixture(tmp)
            piezas, _ = op.leer_y_validar_indice(raiz)
            registro = op.construir_registro(piezas, raiz)
            for pieza in registro["piezas"]:
                if pieza["canal"] == "devto":
                    pieza["estado"] = "staged_devto"
                    pieza["ids"]["devto_article_id"] = 1
                    pieza["urls"]["devto"] = "https://dev.to/x"
                    pieza["sha256"] = "0" * 64
            op._escribir_json_atomico(op._ruta_registro(raiz), registro)

            reporte = op.orquestar(raiz, "dry-run", runner=_runner_ok, environ={})
            self.assertEqual(reporte["rc"], 2)
            self.assertTrue(
                any("borrador_modificado_tras_stage" in e for e in reporte["errores"])
            )


class TestEntorno(unittest.TestCase):
    def test_dotenv_local_solo_allowlist(self):
        with tempfile.TemporaryDirectory() as tmp:
            raiz = Path(tmp) / "repo"
            raiz.mkdir()
            (raiz / ".env").write_text(
                "DEV_TO_API_KEY=abc123\n"
                "POSTIZ_API_KEY=xyz789\n"
                "OTRA_CLAVE=no_leer\n",
                encoding="utf-8",
            )
            valores, origenes = op.cargar_entorno(raiz, environ={})
            self.assertEqual(valores["DEV_TO_API_KEY"], "abc123")
            self.assertEqual(origenes["DEV_TO_API_KEY"], ".env")
            self.assertNotIn("OTRA_CLAVE", valores)

    def test_redactar_solo_secretos(self):
        valores = {
            "DEV_TO_API_KEY": "super-secreto",
            "POSTIZ_API_KEY": "otro-secreto",
            "POSTIZ_SETTINGS_TYPE": "linkedin",
        }
        texto = op.redactar(
            "a super-secreto b otro-secreto c linkedin", valores
        )
        self.assertNotIn("super-secreto", texto)
        self.assertNotIn("otro-secreto", texto)
        self.assertIn("linkedin", texto)


class TestFlags(unittest.TestCase):
    def test_flags_excluyentes(self):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = op.main(["--dry-run", "--stage-drafts"])
        self.assertEqual(rc, 2)
        self.assertIn("excluyentes", buf.getvalue())


class TestZenodo(unittest.TestCase):
    def test_metadatos(self):
        ruta = RAIZ / ".zenodo.json"
        self.assertTrue(ruta.is_file())
        datos = json.loads(ruta.read_text(encoding="utf-8"))
        self.assertEqual(datos["upload_type"], "software")
        self.assertEqual(datos["access_right"], "open")
        self.assertEqual(datos["version"], "2.20.0")
        self.assertEqual(datos["creators"][0]["orcid"], "0009-0001-9116-075X")
        self.assertNotIn("doi", datos)
        self.assertTrue(datos["keywords"])


if __name__ == "__main__":
    unittest.main()
