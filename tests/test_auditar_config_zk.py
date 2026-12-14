#!/usr/bin/env python3
"""Tests de H_ZK_PORT_32 (auditor determinista de configuraciones ZK)."""

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

RAIZ = Path(__file__).resolve().parent.parent
if str(RAIZ) not in sys.path:
    sys.path.insert(0, str(RAIZ))

import auditar_config_zk as az
import portabilidad_ff_c3_costo_amortizado as ca
import portabilidad_ff_c3_pareto_limbs as pl


def _caller(caso_id):
    return next(c for c in az.CASOS if c["id"] == caso_id)


def _silencioso(fn, *args):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = fn(*args)
    return rc, buf.getvalue()


class TestAuditoria(unittest.TestCase):
    def test_halo2_88x3_no_recomienda_por_techo_de_caja(self):
        r = az.auditar_config(_caller("halo2_bn254_88x3"))
        self.assertTrue(r["confirmado"])
        self.assertTrue(r["restricciones"]["admisible"])
        self.assertEqual(r["metricas"]["delta_margen"], 15)
        self.assertEqual(r["metricas"]["k_ops_crit"], 87381)
        self.assertEqual(r["metricas"]["r_crit"], 208)
        self.assertEqual(r["metricas"]["filas_totales"], 33)
        self.assertEqual(r["metricas"]["k_cociente"], 1354)
        self.assertFalse(any(x["tipo"] == "frontera"
                             for x in r["recomendaciones"]))
        self.assertFalse(any(x["tipo"] == "cadena"
                             for x in r["recomendaciones"]))
        fr = {("%dx%d" % (q["w"], q["m"])): q
              for q in az._frontera("bn254", 254, r["p"])}
        self.assertEqual(fr["86x3"]["k_cociente"], 21)
        self.assertEqual(fr["88x3"]["k_cociente"], 1354)
        self.assertFalse(az.pl.domina(fr["86x3"], fr["88x3"]))
        self.assertFalse(az.pl.domina(fr["88x3"], fr["86x3"]))

    def test_secp256k1_86x3_sin_cambio(self):
        r = az.auditar_config(_caller("halo2_secp256k1_86x3"))
        self.assertTrue(r["restricciones"]["admisible"])
        self.assertEqual(r["metricas"]["delta_margen"], 17)
        self.assertEqual(r["metricas"]["k_ops_crit"], 349525)
        self.assertEqual(r["metricas"]["r_crit"], 417)
        self.assertFalse(any(x["tipo"] == "frontera"
                             for x in r["recomendaciones"]))

    def test_techo_de_caja_se_acota_por_el_cociente(self):
        r = az.auditar_config(_caller("halo2_secp256k1_86x3"))
        met = r["metricas"]
        self.assertEqual(met["k_ops_crit"], 349525)
        self.assertEqual(met["k_cociente"], 4)
        self.assertEqual(met["k_ops_crit_efectivo"], 5)
        self.assertEqual(met["acotado_por"], "cociente")
        self.assertTrue(any("techo de caja" in a
                            for a in r["advertencias"]))

    def test_sin_M_no_se_inventa_la_cota(self):
        pt = az.pl.punto("bn254", 254, 86, 3, 18)
        self.assertIsNone(pt["k_cociente"])
        self.assertEqual(pt["k_ops_crit_efectivo"], pt["k_ops_crit"])
        self.assertEqual(pt["acotado_por"], "signo")

    def test_circom_414_num2bits(self):
        r = az.auditar_config(_caller("circom_ecdsa_secp256k1"))
        rec = [x for x in r["recomendaciones"]
               if x["tipo"] == "circom_desacople"]
        self.assertEqual(len(rec), 1)
        self.assertEqual(rec[0]["ahorro_num2bits"], 414)
        self.assertEqual(r["circom"]["m_sys"], 246)
        ahorros = {c["m_carry"]: c["ahorro_num2bits"]
                   for c in r["circom"]["callers"]}
        self.assertEqual(ahorros, {246: 0, 245: 6, 243: 18, 168: 390})

    def test_414_cruza_con_port25(self):
        c = pl._circom()
        sis = {x["id"]: x["ahorro_total"] for x in c["sistema"]["casos"]}
        iso = {x["id"]: x["ahorro_total"] for x in c["aislados"]}
        total = sum(sis[k] - iso[k] for k in iso)
        self.assertEqual(total, 414)

    def test_127x2_inadmisible_c2primo(self):
        r = az.auditar_config(_caller("bn254_127x2_ilegal"))
        self.assertTrue(r["confirmado"])
        self.assertFalse(r["restricciones"]["admisible"])
        self.assertIn("C2_primo", r["restricciones"]["motivo"])
        self.assertGreaterEqual(r["metricas"]["S_max"], r["p"])
        rec = [x for x in r["recomendaciones"]
               if x["tipo"] == "admisibilidad"]
        self.assertEqual(rec[0]["a"], "88x3")

    def test_indeterminado_fail_closed(self):
        r = az.auditar_config({"id": "incompleto", "campo": "bn254"})
        self.assertFalse(r["confirmado"])
        self.assertEqual(r["estado"], "INDETERMINADO")
        self.assertIn("w", r["faltantes"])
        self.assertIn("m", r["faltantes"])
        self.assertIn("b", r["faltantes"])

    def test_tabla_filas_carry_y_limb(self):
        r = az.auditar_config(_caller("halo2_bn254_88x3"))
        m = r["metricas"]
        self.assertEqual(m["filas_totales"],
                         m["filas_carry"] + m["filas_limb"])
        self.assertEqual(m["delta_margen"],
                         m["range_bits"] - m["bits_signo"])


class TestArchivos(unittest.TestCase):
    def test_leer_circom(self):
        caso = az.leer_archivo(RAIZ / "ejemplos"
                               / "circom_ecdsa_secp256k1.circom")
        self.assertEqual(caso["fuente"], "circom")
        self.assertEqual(caso["campo"], "secp256k1")
        self.assertEqual((caso["w"], caso["m"], caso["b"]), (64, 4, 18))
        self.assertEqual(len(caso["circom"]), 4)
        r = az.auditar_config(caso)
        self.assertTrue(r["restricciones"]["admisible"])
        self.assertEqual(r["circom"]["ahorro_total_num2bits"], 414)

    def test_leer_halo2(self):
        caso = az.leer_archivo(RAIZ / "ejemplos" / "halo2_ecdsa_bn254.rs")
        self.assertEqual(caso["fuente"], "halo2")
        self.assertEqual(caso["campo"], "bn254")
        self.assertEqual((caso["w"], caso["m"], caso["b"]), (88, 3, 18))
        r = az.auditar_config(caso)
        self.assertTrue(r["restricciones"]["admisible"])
        self.assertFalse(any(x["tipo"] == "frontera"
                             for x in r["recomendaciones"]))

    def test_cli_archivos_rc0(self):
        rc, out = _silencioso(
            az.main, ["--archivo",
                      str(RAIZ / "ejemplos" / "circom_ecdsa_secp256k1.circom"),
                      "--archivo",
                      str(RAIZ / "ejemplos" / "halo2_ecdsa_bn254.rs")])
        self.assertEqual(rc, 0)
        self.assertIn("414 Num2Bits", out)
        self.assertIn("64x4 -> 88x3", out)

    def test_leer_gnark(self):
        caso = az.leer_archivo(RAIZ / "ejemplos"
                               / "gnark_emparams_bls12_381.go")
        self.assertEqual(caso["fuente"], "gnark")
        self.assertEqual(caso["campo"], "bls12_381")
        self.assertEqual((caso["w"], caso["m"], caso["b"]), (64, 6, 18))
        r = az.auditar_config(caso)
        self.assertTrue(r["confirmado"])

    def test_cli_gnark_plegadura_rc0(self):
        rc, out = _silencioso(
            az.main, ["--archivo",
                      str(RAIZ / "ejemplos" / "gnark_emparams_bls12_381.go"),
                      "--plegadura"])
        self.assertEqual(rc, 0)
        self.assertIn("plegadura: desfase=", out)

    def test_cli_sp1_spec_plegadura_rc0(self):
        rc, out = _silencioso(
            az.main, ["--spec",
                      str(RAIZ / "ejemplos" / "sp1_byte_limbs_8x32.json"),
                      "--plegadura"])
        self.assertEqual(rc, 0)
        self.assertIn("8x32", out)
        self.assertIn("plegadura: desfase=", out)

    def test_cli_indeterminado_rc2(self):
        with tempfile.TemporaryDirectory() as d:
            ruta = Path(d) / "sin_anotacion.rs"
            ruta.write_text("// nada\nfn main() {}\n", encoding="utf-8")
            rc, out = _silencioso(az.main, ["--archivo", str(ruta)])
            self.assertEqual(rc, 2)
            self.assertIn("INDETERMINADO", out)

    def test_cli_strict_inadmisible_rc2(self):
        with tempfile.TemporaryDirectory() as d:
            ruta = Path(d) / "ilegal.rs"
            ruta.write_text(
                "// @zk-audit fuente=halo2 campo=bn254 w=127 m=2 b=18 "
                "N=16 r=0\n", encoding="utf-8")
            rc_blando, _ = _silencioso(az.main, ["--archivo", str(ruta)])
            self.assertEqual(rc_blando, 0)
            rc_estricto, _ = _silencioso(
                az.main, ["--archivo", str(ruta), "--strict"])
            self.assertEqual(rc_estricto, 2)


class TestPlegadura(unittest.TestCase):
    def test_per_config_86x3(self):
        caso = {"id": "p", "fuente": "manual", "campo": "bn254",
                "w": 86, "m": 3, "b": 18, "N": 16, "r": 0}
        r = az.auditar_config(caso, incluir_plegadura=True)
        p = r["plegadura"]
        self.assertTrue(p["confirmado"])
        self.assertIn(p["desfase"], (0, 1))
        self.assertTrue(p["no_mejora"])
        self.assertTrue(p["forma_cerrada"])

    def test_c1_falla_indeterminado(self):
        caso = {"id": "q", "campo": "bn254", "w": 64, "m": 2, "b": 18}
        r = az.auditar_config(caso, incluir_plegadura=True)
        self.assertFalse(r["plegadura"]["confirmado"])
        self.assertIn("C1", r["plegadura"]["motivo"])

    def test_recibo_plegadura(self):
        rb = az.construir_recibo()
        ple = rb["parte_d_plegadura"]
        self.assertEqual(len(ple), 3)
        self.assertTrue(all(b["confirmado"] for b in ple))
        self.assertTrue(all(b["desfase"] in (0, 1) for b in ple))
        self.assertEqual(rb["resumen"]["plegadura_confirmados"], 3)
        self.assertTrue(rb["resumen"]["plegadura_desfase_ok"])

    def test_cli_plegadura_rc0(self):
        rc, out = _silencioso(
            az.main, ["--archivo",
                      str(RAIZ / "ejemplos" / "halo2_ecdsa_bn254.rs"),
                      "--plegadura"])
        self.assertEqual(rc, 0)
        self.assertIn("plegadura: desfase=", out)

    def test_cli_plegadura_indeterminado_rc2(self):
        with tempfile.TemporaryDirectory() as d:
            ruta = Path(d) / "nolimb.rs"
            ruta.write_text(
                "// @zk-audit fuente=halo2 campo=bn254 w=64 m=2 b=18 "
                "N=16 r=0\n", encoding="utf-8")
            rc, out = _silencioso(
                az.main, ["--archivo", str(ruta), "--plegadura"])
            self.assertEqual(rc, 2)
            self.assertIn("INDETERMINADO", out)


class TestInforme(unittest.TestCase):
    def test_invariante_signo(self):
        r = az.auditar_config(_caller("halo2_bn254_88x3"))
        met = r["metricas"]
        self.assertEqual(az._margen_sin_signo(met), met["delta_margen"] + 1)
        self.assertEqual(met["delta_margen"], 15)
        self.assertEqual(az._margen_sin_signo(met), 16)

    def test_informe_contiene(self):
        md = az.render_informe(az.construir_recibo())
        self.assertIn("Resumen ejecutivo", md)
        self.assertIn("margen con signo", md)
        self.assertIn("margen sin signo", md)
        self.assertIn("P0 = K_0 = c - t_1", md)
        self.assertIn("277/1781", md)
        self.assertIn("414 Num2Bits", md)
        self.assertIn("--verificar", md)

    def test_informe_determinista(self):
        r = az.construir_recibo()
        self.assertEqual(az.render_informe(r), az.render_informe(r))

    def test_cli_informe_rc0(self):
        if not az.RUTA_RECIBO.exists():
            self.skipTest("recibo no generado")
        rc, out = _silencioso(az.main, ["--informe-md"])
        self.assertEqual(rc, 0)
        self.assertIn("# Informe de auditoria ZK", out)
        self.assertIn("sha256", out)

    def test_cli_informe_tampered_rc1(self):
        rb = az.construir_recibo()
        rb["resumen"]["casos"] = 999
        with tempfile.TemporaryDirectory() as d:
            ruta = Path(d) / "alterado.json"
            ruta.write_text(json.dumps(rb), encoding="utf-8")
            rc, out = _silencioso(
                az.main, ["--informe-md", "--recibo", str(ruta)])
            self.assertEqual(rc, 1)
            self.assertIn("no verificado", out)


class TestPaquete(unittest.TestCase):
    def _paquete(self, d, entradas=()):
        recibo = az.construir_recibo()
        man, fallos = az.exportar_paquete(
            d, recibo, az.render_informe(recibo), entradas)
        self.assertEqual(fallos, [])
        return man, recibo

    def test_estructura_y_verificacion(self):
        with tempfile.TemporaryDirectory() as d:
            src = RAIZ / "ejemplos" / "gnark_emparams_bls12_381.go"
            man, recibo = self._paquete(d, [src])
            for nombre in (az.NOMBRE_RECIBO, az.NOMBRE_INFORME,
                           az.NOMBRE_MANIFIESTO):
                self.assertTrue((Path(d) / nombre).is_file(), nombre)
            self.assertEqual(man["schema"], az.ESQUEMA + "/paquete-b2b")
            self.assertEqual(man["version"], az.VERSION)
            self.assertEqual(man["recibo_sha256"], recibo["sha256"])
            self.assertEqual(man["veredictos"],
                             {k: recibo["resumen"][k]
                              for k in az.VEREDICTOS_KEYS})
            roles = {a["ruta"]: a["rol"] for a in man["archivos"]}
            self.assertEqual(roles[az.NOMBRE_RECIBO], "recibo")
            self.assertEqual(roles[az.NOMBRE_INFORME], "informe")
            self.assertEqual(
                roles["entradas/gnark_emparams_bls12_381.go"], "entrada")
            self.assertEqual(az.verificar_paquete(d), (recibo, []))

    def test_determinista_byte_a_byte(self):
        with tempfile.TemporaryDirectory() as a, \
                tempfile.TemporaryDirectory() as b:
            src = RAIZ / "ejemplos" / "sp1_byte_limbs_8x32.json"
            self._paquete(a, [src])
            self._paquete(b, [src])

            def snapshot(d):
                return {p.relative_to(d).as_posix(): p.read_bytes()
                        for p in Path(d).rglob("*") if p.is_file()}

            self.assertEqual(snapshot(a), snapshot(b))

    def test_tamper_informe(self):
        with tempfile.TemporaryDirectory() as d:
            self._paquete(d)
            p = Path(d) / az.NOMBRE_INFORME
            p.write_bytes(p.read_bytes() + b"X")
            _, fallos = az.verificar_paquete(d)
            self.assertIn("hash: " + az.NOMBRE_INFORME, fallos)
            self.assertIn("informe: no derivado del recibo", fallos)

    def test_tamper_recibo(self):
        with tempfile.TemporaryDirectory() as d:
            self._paquete(d)
            p = Path(d) / az.NOMBRE_RECIBO
            rb = json.loads(p.read_text(encoding="utf-8"))
            rb["resumen"]["casos"] = 999
            p.write_text(json.dumps(rb), encoding="utf-8")
            _, fallos = az.verificar_paquete(d)
            self.assertIn("hash: " + az.NOMBRE_RECIBO, fallos)
            self.assertIn("recibo: sha256", fallos)

    def test_cli_verificar_rc0_y_rc1(self):
        with tempfile.TemporaryDirectory() as d:
            self._paquete(d)
            rc, out = _silencioso(az.main, ["--verificar-paquete", d])
            self.assertEqual(rc, 0)
            self.assertIn("integro", out)
            (Path(d) / az.NOMBRE_MANIFIESTO).write_text(
                "{}\n", encoding="utf-8")
            rc, out = _silencioso(az.main, ["--verificar-paquete", d])
            self.assertEqual(rc, 1)

    def test_cli_destino_no_vacio_rc2(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "x.txt").write_text("x", encoding="utf-8")
            rc, out = _silencioso(az.main, ["--paquete-b2b", d])
            self.assertEqual(rc, 2)
            self.assertIn("no vacio", out)

    def test_cli_indeterminado_rc2(self):
        with tempfile.TemporaryDirectory() as d:
            ruta = Path(d) / "sin.rs"
            ruta.write_text("// nada\nfn main() {}\n", encoding="utf-8")
            rc, out = _silencioso(
                az.main, ["--archivo", str(ruta),
                          "--paquete-b2b", str(Path(d) / "p")])
            self.assertEqual(rc, 2)
            self.assertIn("INDETERMINADO", out)

    def test_cli_strict_inadmisible_rc2(self):
        with tempfile.TemporaryDirectory() as d:
            spec = Path(d) / "ilegal.json"
            spec.write_text(
                json.dumps({"casos": [_caller("bn254_127x2_ilegal")]}),
                encoding="utf-8")
            rc, out = _silencioso(
                az.main, ["--spec", str(spec), "--strict",
                          "--paquete-b2b", str(Path(d) / "p")])
            self.assertEqual(rc, 2)
            self.assertIn("inadmisible", out)


class TestAccionCI(unittest.TestCase):
    """Estructura de `action.yml` y flujo del gate en RC 0, RC 1 y RC 2."""

    def test_action_yml_estructura(self):
        ruta = RAIZ / "action.yml"
        self.assertTrue(ruta.is_file())
        texto = ruta.read_text(encoding="utf-8")
        self.assertIn("using: composite", texto)
        for clave in ("archivos:", "spec:", "paquete:", "strict:",
                      "python:", "directorio:"):
            self.assertIn(clave, texto)
        self.assertIn("auditar_config_zk.py", texto)
        self.assertIn("--verificar-paquete", texto)
        self.assertIn("--strict", texto)
        self.assertIn("sin entradas", texto)
        self.assertIn('exit "$rc"', texto)

    def test_workflow_ejemplo(self):
        ruta = RAIZ / ".github" / "workflows" / "zk-audit-gate.yml"
        self.assertTrue(ruta.is_file())
        texto = ruta.read_text(encoding="utf-8")
        self.assertIn("auditar_config_zk.py", texto)
        self.assertIn("--paquete-b2b", texto)
        self.assertIn("uses: ./", texto)
        self.assertIn("paquete: paquete-b2b", texto)
        self.assertIn('strict: "true"', texto)

    def _flujo(self, archivos=(), spec=None, paquete=None, strict=True):
        """Replica los argumentos que compone `action.yml`."""
        argv = []
        if spec:
            argv += ["--spec", str(spec)]
        for archivo in archivos:
            argv += ["--archivo", str(archivo)]
        if not argv and not paquete:
            return 2, ""
        if argv:
            if strict:
                argv.append("--strict")
            rc, out = _silencioso(az.main, argv)
            if rc != 0:
                return rc, out
        if paquete:
            return _silencioso(az.main, ["--verificar-paquete", str(paquete)])
        return rc, out

    def test_flujo_rc0(self):
        with tempfile.TemporaryDirectory() as d:
            paquete = Path(d) / "paquete-b2b"
            ejemplos = [RAIZ / "ejemplos" / "halo2_ecdsa_bn254.rs",
                        RAIZ / "ejemplos" / "circom_ecdsa_secp256k1.circom"]
            rc, out = _silencioso(
                az.main,
                ["--archivo", str(ejemplos[0]),
                 "--archivo", str(ejemplos[1]),
                 "--strict", "--paquete-b2b", str(paquete)])
            self.assertEqual(rc, 0, out)
            rc, out = self._flujo(ejemplos, paquete=paquete)
            self.assertEqual(rc, 0, out)
            self.assertIn("integro", out)

    def test_flujo_rc1_un_byte(self):
        with tempfile.TemporaryDirectory() as d:
            paquete = Path(d) / "paquete-b2b"
            recibo = az.construir_recibo()
            _, fallos = az.exportar_paquete(
                paquete, recibo, az.render_informe(recibo))
            self.assertEqual(fallos, [])
            informe = paquete / az.NOMBRE_INFORME
            data = bytearray(informe.read_bytes())
            self.assertEqual(data[0], ord("#"))
            data[0] = ord("%")
            informe.write_bytes(bytes(data))
            rc, out = self._flujo(paquete=paquete)
            self.assertEqual(rc, 1)
            self.assertIn("alterado", out)

    def test_flujo_rc2_fail_closed(self):
        with tempfile.TemporaryDirectory() as d:
            ruta = Path(d) / "sin_anotacion.rs"
            ruta.write_text("// nada\nfn main() {}\n", encoding="utf-8")
            rc, out = self._flujo([ruta])
            self.assertEqual(rc, 2)
            self.assertIn("INDETERMINADO", out)

    def test_flujo_rc2_strict_inadmisible(self):
        with tempfile.TemporaryDirectory() as d:
            ruta = Path(d) / "ilegal.rs"
            ruta.write_text(
                "// @zk-audit fuente=halo2 campo=bn254 w=127 m=2 b=18 "
                "N=16 r=0\n", encoding="utf-8")
            rc, out = self._flujo([ruta])
            self.assertEqual(rc, 2)
            self.assertIn("INADMISIBLE", out)

    def test_flujo_rc2_sin_entradas(self):
        rc, out = self._flujo()
        self.assertEqual(rc, 2)
        self.assertEqual(out, "")


class TestRecibo(unittest.TestCase):
    def test_resumen(self):
        r = az.construir_recibo()
        self.assertEqual(r["resumen"]["casos"], 4)
        self.assertEqual(r["resumen"]["confirmados"], 4)
        self.assertEqual(r["resumen"]["inadmisibles"], 1)

    def test_sha256(self):
        r = az.construir_recibo()
        self.assertEqual(r["sha256"], az.sha256_canonico(r))

    def test_recibo_disco(self):
        ruta = az.RUTA_RECIBO
        if not ruta.exists():
            self.skipTest("recibo no generado")
        r = json.loads(ruta.read_text(encoding="utf-8"))
        self.assertEqual(az.verificar_recibo(r), [])


def _testigo_cociente(p, w, m, k):
    """Testigo del carril CLI: Q(k) = floor(k(p-1)^2 / p) sobre p.

    No reutiliza ``cadena.testigo``: aquel fija ``M_EXTERNO = BN254``. Aqui
    ``M = p``, el primo del campo auditado, que es el modulo que se
    descompone. ``Q`` debe caber en ``w*m`` bits.
    """
    tope = 1 << (w * m)
    q = (k * (p - 1) * (p - 1)) // p
    return {"p": p, "k": k, "Q": q, "Q_bits": q.bit_length(),
            "tope_bits": w * m, "cabe": q < tope}


class TestCadena(unittest.TestCase):
    def test_cinco_productos_desbordan_un_bit(self):
        p = az.CAMPOS["secp256k1"][1]
        t4 = _testigo_cociente(p, 86, 3, 4)
        t5 = _testigo_cociente(p, 86, 3, 5)
        self.assertTrue(t4["cabe"])
        self.assertFalse(t5["cabe"])
        self.assertEqual(t5["Q_bits"], 259)
        self.assertEqual(t5["tope_bits"], 258)
        self.assertGreater(t5["Q"], 1 << 258)

    def test_k_mul_max_r_acota_por_k_cociente(self):
        p = az.CAMPOS["secp256k1"][1]
        pt = pl.punto("secp256k1", 256, 86, 3, 18, p)
        self.assertEqual(pt["k_cociente"], 4)
        self.assertEqual(ca.k_mul_max_r(pt, 0), 4)

    def test_kchain16_descarta_86x3_y_elige_88x3(self):
        r = az.recomendar_cadena("secp256k1", 16)
        self.assertEqual(r["ganador"], "88x3")
        self.assertEqual(r["config"]["filas_totales"], 33)
        self.assertEqual(r["config"]["k_cociente"], 256)
        self.assertNotIn("86x3", [c["config"] for c in r["candidatos"]])

    def test_kchain4_conserva_86x3_por_margen(self):
        r = az.recomendar_cadena("secp256k1", 4)
        pares = {c["config"]: c for c in r["candidatos"]}
        self.assertIn("86x3", pares)
        self.assertIn("88x3", pares)
        self.assertEqual(pares["86x3"]["margen_signo"]
                         - pares["88x3"]["margen_signo"], 2)
        self.assertEqual(r["ganador"], "86x3")
        p = az.CAMPOS["secp256k1"][1]
        fr = {("%dx%d" % (q["w"], q["m"])): q
              for q in az._frontera("secp256k1", 256, p)}
        self.assertIn("86x3", fr)
        self.assertEqual(fr["86x3"]["margen_signo"], 17)
        self.assertGreaterEqual(fr["86x3"]["k_cociente"], 4)

    def test_cinco_cuerpos_cumplen_regla_y_testigo(self):
        for campo in az.CAMPOS:
            for k_chain in (1, 2, 4, 8, 16):
                r = az.recomendar_cadena(campo, k_chain)
                self.assertIsNotNone(r["ganador"], (campo, k_chain))
                for c in r["candidatos"]:
                    self.assertGreaterEqual(c["k_cociente"], k_chain,
                                            (campo, k_chain, c["config"]))
                    t = _testigo_cociente(c["p"], c["w"], c["m"], k_chain)
                    self.assertTrue(t["cabe"],
                                    (campo, k_chain, c["config"]))

    def test_cli_recomienda_cadena_secp256k1(self):
        r = az.auditar_config(_caller("halo2_secp256k1_86x3"))
        rec = [x for x in r["recomendaciones"] if x["tipo"] == "cadena"]
        self.assertEqual(len(rec), 1)
        self.assertEqual(rec[0]["de"], "86x3")
        self.assertEqual(rec[0]["a"], "88x3")


if __name__ == "__main__":
    unittest.main()
