"""Tests exactos de H_ZK_PORT_2: portabilidad multi-cuerpo y contrato externo.

Solo ``int``/``Fraction`` implicito por enteros, cero ``float``, cero reloj,
cero red.  Los tests del contrato externo se saltan si ``zk-bench`` no esta
disponible; cuando esta, comprueban que sus sellos no cambian.
"""

import argparse
import contextlib
import hashlib
import io
import json
import os
import shutil
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))

from auditoria_fp import contrato_externo as ce  # noqa: E402
from auditoria_fp import portabilidad_cuerpos as pc  # noqa: E402
from auditoria_fp.r1cs_binario import parsear_sym  # noqa: E402


class TestPortabilidadCuerpos(unittest.TestCase):
    def test_umbrales_exactos(self):
        self.assertEqual(pc.b_max(pc.CUERPOS["goldilocks"]), 63)
        self.assertEqual(pc.b_max(pc.CUERPOS["mersenne31"]), 30)
        self.assertEqual(pc.b_max(pc.CUERPOS["babybear"]), 30)
        self.assertEqual(pc.b_max(pc.CUERPOS["bn254"]), 253)
        for nombre, p in pc.CUERPOS.items():
            self.assertEqual(pc.b_max(p), pc.bits_seguros(p), nombre)
            self.assertEqual(pc.n_max_menos_que(p), pc.bits_seguros(p) - 1,
                             nombre)

    def test_plegado_de_constantes(self):
        for caso in pc.construir_recibo()["casos"]:
            p = pc.CUERPOS[caso["cuerpo"]]
            self.assertTrue(caso["constante_plegada_distinta"])
            self.assertEqual(int(caso["constante_plegada"]),
                             pow(2, caso["n"], p))
            self.assertFalse(caso["bits_llenos_inyectivo"])
            self.assertFalse(caso["bits_bajos_inyectivo"])

    def test_tres_colisiones_booleanas(self):
        doc = pc.construir_recibo()
        self.assertEqual([c["nombre"] for c in doc["casos"]],
                         [nombre for nombre, _, _ in pc.CASOS])
        for caso in doc["casos"]:
            p = pc.CUERPOS[caso["cuerpo"]]
            c = pc.circuito_menos_que(caso["n"], p, True)
            self.assertTrue(pc.es_valido(c, caso["witness_a"]))
            self.assertTrue(pc.es_valido(c, caso["witness_b"]))
            self.assertTrue(caso["publicos_iguales"])
            self.assertTrue(caso["testigos_distintos"])
            self.assertTrue(caso["ambos_validos"])
            self.assertTrue(caso["booleanos"]["a"])
            self.assertTrue(caso["booleanos"]["b"])
            self.assertTrue(caso["colision"])
            self.assertTrue(caso["falso"])
            self.assertEqual(caso["k_int"], 0)
            self.assertEqual(caso["jacobiano"]["dof_a"], 0)
            self.assertEqual(caso["jacobiano"]["dof_b"], 0)
            self.assertEqual(caso["jacobiano"]["rango_a"],
                             caso["jacobiano"]["n_priv"])
            self.assertEqual(caso["contraste_sin_booleanidad"]["rango"], 3)
            self.assertEqual(caso["contraste_sin_booleanidad"]["dof"],
                             caso["n"] - 1)
            self.assertTrue(
                caso["contraste_sin_booleanidad"]["ambos_validos"])

    def test_control_bn254_no_colisiona(self):
        control = pc.construir_recibo()["control_bn254"]
        p = pc.CUERPOS["bn254"]
        c = pc.circuito_menos_que(control["n"], p, True)
        self.assertTrue(pc.es_valido(c, control["witness"]))
        self.assertTrue(control["bits_llenos_inyectivo"])
        self.assertTrue(control["bits_bajos_inyectivo"])
        self.assertFalse(control["colision"])
        self.assertEqual(control["k_int"], 0)
        self.assertEqual(control["jacobiano"]["dof"], 0)
        self.assertEqual(control["jacobiano"]["rango"],
                         1 + control["n"] + 1)
        self.assertEqual(control["publico"]["out"], 0)

    def test_proyeccion_detecta_plegado_y_acarreo(self):
        doc = pc.construir_recibo()
        for caso in doc["casos"]:
            proyeccion = caso["proyeccion"]
            self.assertIn(0, proyeccion["restricciones_con_plegado"])
            self.assertIn(1, proyeccion["restricciones_con_plegado"])
            self.assertIn(0, proyeccion["filas_con_acarreo"])
            self.assertIn(1, proyeccion["filas_con_acarreo"])
            self.assertTrue(proyeccion["cota_constante"]["excede_p"])
            self.assertGreater(proyeccion["coeficientes_plegados"], 0)
        control = doc["control_bn254"]["proyeccion"]
        self.assertEqual(control["restricciones_con_plegado"], [])
        self.assertEqual(control["filas_con_acarreo"], [])
        self.assertFalse(control["cota_constante"]["excede_p"])

    def test_recibo_determinista_y_autoverificado(self):
        primero = pc.construir_recibo()
        segundo = pc.construir_recibo()
        self.assertEqual(pc.json_canonico(primero), pc.json_canonico(segundo))
        self.assertEqual(primero["digest"], segundo["digest"])
        self.assertEqual(pc.verificar_recibo(primero), [])

    def test_mutaciones_detectadas(self):
        doc = json.loads(json.dumps(pc.construir_recibo()))
        doc["casos"][0]["witness_a"][5] ^= 1
        self.assertTrue(pc.verificar_recibo(doc))
        doc = json.loads(json.dumps(pc.construir_recibo()))
        doc["casos"][1]["jacobiano"]["dof_a"] = 1
        self.assertTrue(pc.verificar_recibo(doc))
        doc = json.loads(json.dumps(pc.construir_recibo()))
        doc["control_bn254"]["colision"] = True
        self.assertTrue(pc.verificar_recibo(doc))

    def test_recibo_en_disco(self):
        ruta = os.path.join(RAIZ, "RECIBO_PORTABILIDAD_HZK2.json")
        self.assertTrue(os.path.isfile(ruta))
        with open(ruta, encoding="utf-8") as f:
            doc = json.load(f)
        self.assertEqual(pc.verificar_recibo(doc), [])
        self.assertEqual(pc.json_canonico(doc),
                         pc.json_canonico(pc.construir_recibo()))

    def test_cli_escribir_y_verificar(self):
        with tempfile.TemporaryDirectory() as temporal:
            ruta = os.path.join(temporal, "recibo.json")
            salida = io.StringIO()
            with contextlib.redirect_stdout(salida):
                self.assertEqual(pc.main(["--escribir", ruta]), 0)
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(pc.main(["--verificar", ruta]), 0)
            with open(ruta, encoding="utf-8") as f:
                doc = json.load(f)
            doc["casos"][0]["witness_b"][0] = 0
            with open(ruta, "w", encoding="utf-8") as f:
                json.dump(doc, f)
            with contextlib.redirect_stdout(io.StringIO()), \
                    contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(pc.main(["--verificar", ruta]), 1)


def _zk_bench_disponible():
    try:
        return ce.resolver_zk_bench(None)
    except ce.ContratoInvalido:
        return None


class TestContratoExterno(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.zk = _zk_bench_disponible()
        if cls.zk is None:
            raise unittest.SkipTest("zk-bench no disponible")
        cls.sellos = {
            nombre: ce.sha256_archivo(os.path.join(cls.zk, nombre))
            for nombre in ("RECIBOS_ZK.json", "ENTREGA.json")
        }
        cls.dominios = os.path.join(cls.zk, "dominios.json")
        cls.especificacion = os.path.join(cls.zk, "especificacion.json")
        base = os.path.join(cls.zk, "build", "bn128",
                            "lessthan64_parcheado")
        cls.temporal = tempfile.mkdtemp(prefix="hzk2-test-")
        cls.addClassCleanup(shutil.rmtree, cls.temporal, True)
        cls.r1cs = os.path.join(cls.temporal, "lessthan64_parcheado.r1cs")
        cls.sym = os.path.join(cls.temporal, "lessthan64_parcheado.sym")
        shutil.copyfile(base + ".r1cs", cls.r1cs)
        shutil.copyfile(base + ".sym", cls.sym)
        cls.testigo = cls._testigo_bn128(cls.r1cs, cls.sym)

    @classmethod
    def _testigo_bn128(cls, ruta_r1cs, ruta_sym):
        with open(ruta_r1cs, "rb") as f:
            cabecera = ce.leer_cabecera_r1cs(f.read())
        with open(ruta_sym, encoding="utf-8") as f:
            simbolos = parsear_sym(f.read())
        nombres = {s["nombre"]: s["wire"] for s in simbolos}
        n = 64
        a, b = 200, 5
        t = a + (1 << n) - b
        bits = [(t >> i) & 1 for i in range(n + 1)]
        testigo = [0] * cabecera["n_wires"]
        testigo[0] = 1
        testigo[nombres["main.out"]] = 1 - bits[n]
        testigo[nombres["main.in[0]"]] = a
        testigo[nombres["main.in[1]"]] = b
        testigo[nombres["main.n2b.in"]] = t
        for i, bit in enumerate(bits):
            testigo[nombres["main.n2b.out[%d]" % i]] = bit
        ruta = os.path.join(cls.temporal, "testigo.json")
        with open(ruta, "w", encoding="utf-8") as f:
            json.dump(testigo, f)
        return ruta

    def _args(self, **cambios):
        valores = {
            "r1cs": self.r1cs,
            "sym": self.sym,
            "testigo": self.testigo,
            "dominios": self.dominios,
            "especificacion": self.especificacion,
            "cuerpo": "bn128",
            "zk_bench": self.zk,
            "formato": "json",
        }
        valores.update(cambios)
        return argparse.Namespace(**valores)

    def test_escaneo_externo_limpio(self):
        doc, rc, error = ce.construir(self._args())
        self.assertIsNone(error)
        self.assertEqual(rc, 0)
        gate = doc["platino_scan"]
        self.assertEqual(gate["esquema"], "platino-scan/hallazgos-v1")
        self.assertEqual(gate["defectos"], 0)
        self.assertEqual(gate["veredicto"], "limpio")
        self.assertTrue(doc["validacion"]["sha256_coincide"])
        self.assertTrue(doc["validacion"]["temporal_fuera_de_build"])
        self.assertEqual(doc["validacion"]["dominios"], "ok")
        self.assertGreater(doc["validacion"]["dominios_valores"], 0)
        self.assertFalse(doc["validacion"]["wire2label_coincide"])
        self.assertEqual(doc["validacion"]["wire2label_declarado"], 0)
        self.assertEqual(doc["validacion"]["wire2label_entradas"], 69)
        sin_digest = {k: v for k, v in doc.items() if k != "digest"}
        esperado = hashlib.sha256(
            json.dumps(sin_digest, sort_keys=True, separators=(",", ":"),
                       ensure_ascii=False).encode("utf-8")).hexdigest()
        self.assertEqual(doc["digest"], esperado)

    def test_sym_inexistente_falla(self):
        doc, rc, error = ce.construir(
            self._args(sym=os.path.join(self.temporal, "no-existe.sym")))
        self.assertIsNone(doc)
        self.assertEqual(rc, 2)
        self.assertIn("sym", error.lower())

    def test_especificacion_sin_sym_falla(self):
        doc, rc, error = ce.construir(self._args(sym=None))
        self.assertIsNone(doc)
        self.assertEqual(rc, 2)
        self.assertIn("sym", error.lower())

    def test_dominios_malformados_fallan(self):
        with open(self.r1cs, "rb") as f:
            p = ce.leer_cabecera_r1cs(f.read())["p"]
        casos = [
            [],
            {"main.x": "0"},
            {"main.x": [0, True]},
            {"main.x": [0, -1]},
            {"main.x": [0, p]},
            {"main.x": [1, 0]},
            {"main.x": [0.5]},
            {"nombre invalido": [0]},
        ]
        for i, contenido in enumerate(casos):
            ruta = os.path.join(self.temporal, "dominios-malo-%d.json" % i)
            with open(ruta, "w", encoding="utf-8") as f:
                json.dump(contenido, f)
            self.addCleanup(lambda r=ruta: os.path.exists(r) and os.unlink(r))
            doc, rc, error = ce.construir(self._args(dominios=ruta))
            self.assertIsNone(doc, "caso %d" % i)
            self.assertEqual(rc, 2, "caso %d" % i)
            self.assertIn("dominios", error.lower(), "caso %d" % i)

    def test_dominios_bueno_se_valida(self):
        doc, rc, _ = ce.construir(self._args())
        self.assertEqual(rc, 0)
        with open(self.dominios, encoding="utf-8") as f:
            esperado = json.load(f)
        self.assertEqual(doc["validacion"]["dominios_claves"], len(esperado))
        self.assertEqual(doc["dominios_sha256"],
                         ce.sha256_archivo(self.dominios))

    def test_escaneo_determinista(self):
        primero, rc_uno, _ = ce.construir(self._args())
        segundo, rc_dos, _ = ce.construir(self._args())
        self.assertEqual((rc_uno, rc_dos), (0, 0))
        self.assertEqual(
            json.dumps(primero, sort_keys=True, separators=(",", ":")),
            json.dumps(segundo, sort_keys=True, separators=(",", ":")))

    def test_zz_sellos_intactos(self):
        for nombre, hash_previo in self.sellos.items():
            self.assertEqual(ce.sha256_archivo(os.path.join(self.zk, nombre)),
                             hash_previo, nombre)


if __name__ == "__main__":
    unittest.main()
