"""Pruebas de H_ZK_25 (lugar discriminante de Noether) y H_ZK_26.

Cubren el discriminante de Noether ``Delta(U)`` de un ideal de dimension
``>= 1``, la dicotomia entre puntos genericos (fibra plana de multiplicidad
constante) y singulares (rotura exacta de planitud), el blindaje
constructivo de ``IsZero`` con el cable ``inv`` y la composicion de dos
modulos ``.r1cs`` por una frontera, incluidas sus rutas de linea de comandos
y la verificacion independiente del recibo ``recibo-v217``.
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _cache_recibo import recibo_cacheado  # noqa: E402

from auditoria_fp.casos import P_BN254, discriminante_bn254, hilbert_bn254
from auditoria_fp.circuitos_binarios import (  # noqa: E402
    NOMBRES_BLINDAJE_R1CS, NOMBRES_COMPOSICION_R1CS, NOMBRES_DISCRIMINANTE,
    _ideal_denso, _modulo_is_zero_binario, construir_blindaje_r1cs,
    construir_composicion_r1cs, construir_discriminante)
from auditoria_fp.discriminante import (  # noqa: E402
    DiscriminanteInvalido, auditar_fibra_noether, evaluar_discriminante,
    lugar_discriminante_noether)
from auditoria_fp.nullstellensatz import (  # noqa: E402
    serializar_polinomio)
from auditoria_fp.r1cs_binario import (  # noqa: E402
    FronteraInconsistente, FormatoR1CSInvalido, FormatoWtnsInvalido,
    blindar_is_zero_r1cs, componer_y_auditar_r1cs, parsear_r1cs,
    parsear_wtns, serializar_r1cs, serializar_sym, serializar_wtns)
from auditoria_fp.recibo import (  # noqa: E402
    NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo, json_canonico,
    sellar, verificar_recibo)
from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO  # noqa: E402

P = P_BN254


def _ejecutar(ruta_verificador, ruta_recibo):
    proceso = subprocess.run(
        [sys.executable, "-B", ruta_verificador, ruta_recibo],
        capture_output=True, text=True)
    return proceso.returncode, proceso.stdout + proceso.stderr


def _ejecutar_cli(argumentos, directorio):
    proceso = subprocess.run(
        [sys.executable, "-B", os.path.join(RAIZ, "auditoria_fp.py")]
        + argumentos,
        capture_output=True, text=True, cwd=directorio)
    return proceso.returncode, proceso.stdout + proceso.stderr


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(v) for v in obj.values())
    if isinstance(obj, list):
        return all(_sin_float(v) for v in obj)
    return True


def _caso_discriminante(nombre):
    for caso in discriminante_bn254():
        if caso["nombre"] == nombre:
            return caso
    raise KeyError(nombre)


def _generadores_discriminante(caso):
    """Reconstruye los generadores densos de un caso de H_ZK_25."""
    if "origen" in caso:
        for origen in hilbert_bn254():
            if origen["nombre"] == caso["origen"]:
                k = origen["k"]
                datos = origen["generadores"]
                break
        else:
            raise KeyError(caso["origen"])
    else:
        k = caso["k"]
        datos = caso["generadores"]
    return [_ideal_denso(k, terminos, P) for terminos in datos], k


def _escribir_modulo(directorio, prefijo, modulo):
    rutas = {}
    for extension, contenido in (
            ("r1cs", bytes.fromhex(modulo["r1cs_hex"])),
            ("sym", modulo["sym"].encode("utf-8")),
            ("wtns", bytes.fromhex(modulo["wtns_hex"]))):
        ruta = os.path.join(directorio, "%s.%s" % (prefijo, extension))
        with open(ruta, "wb") as f:
            f.write(contenido)
        rutas[extension] = ruta
    return rutas


class TestDiscriminanteV13(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e for e in construir_discriminante()}

    def test_todos_los_casos_presentes(self):
        self.assertEqual(set(self.entradas), NOMBRES_DISCRIMINANTE)

    def test_dimensiones_y_discriminantes(self):
        for nombre, entrada in self.entradas.items():
            caso = _caso_discriminante(nombre)
            resultado = entrada["resultado"]
            self.assertEqual(resultado["dimension_krull"],
                             caso["dimension_esperada"], nombre)
            self.assertEqual(resultado["discriminante"],
                             caso["discriminante_esperado"], nombre)
            self.assertEqual(resultado["grado_discriminante"],
                             caso["grado_esperado"], nombre)
            self.assertEqual(resultado["num_factores"],
                             caso["num_factores_esperados"], nombre)
            self.assertTrue(resultado["cuadrado_libre"], nombre)
            self.assertTrue(resultado["algebraicamente_independiente"], nombre)
            self.assertTrue(resultado["genericamente_finita"], nombre)

    def test_orden_de_bloque_es_W_mas_U(self):
        for entrada in self.entradas.values():
            resultado = entrada["resultado"]
            U = set(entrada["variables_libres"])
            k = entrada["k"]
            W = [i for i in range(k) if i not in U]
            self.assertEqual(resultado["variables_internas"], W)
            self.assertEqual(resultado["orden_bloque"], W + list(U))

    def test_fibras_genericas_planas(self):
        for nombre, entrada in self.entradas.items():
            for fibra in entrada["fibras_genericas"]:
                self.assertNotEqual(fibra["discriminante_valor"], 0, nombre)
                self.assertFalse(fibra["punto_singular"], nombre)
                self.assertEqual(fibra["clase"], "generica", nombre)
                self.assertEqual(fibra["tipo_fibra"], "dim0_plana", nombre)
                self.assertEqual(fibra["dimension_krull"], 0, nombre)
                self.assertIsNotNone(fibra["multiplicidad"], nombre)
                self.assertTrue(fibra["verificado"], nombre)

    def test_multiplicidad_generica_constante(self):
        for nombre, entrada in self.entradas.items():
            multiplicidades = {f["multiplicidad"]
                               for f in entrada["fibras_genericas"]}
            self.assertEqual(len(multiplicidades), 1, nombre)

    def test_fibras_singulares_rompen_planitud(self):
        for nombre, entrada in self.entradas.items():
            caso = _caso_discriminante(nombre)
            generica = {f["multiplicidad"] for f in entrada["fibras_genericas"]}
            for fibra in entrada["fibras_singulares"]:
                self.assertEqual(fibra["discriminante_valor"], 0, nombre)
                self.assertTrue(fibra["punto_singular"], nombre)
                self.assertEqual(fibra["clase"], "singular", nombre)
                self.assertTrue(fibra["verificado"], nombre)
                rotura = (fibra["dimension_krull"] > 0
                          or fibra["ideal_unitario"]
                          or fibra["multiplicidad"] not in generica)
                self.assertTrue(rotura, nombre)

    def test_caso_sin_puntos_singulares_es_frontera(self):
        # num2bits3 y mux1_aritmetico tienen Delta constante: no hay lugar
        # singular sobre F_p y se publica como frontera, no como tabla falsa.
        for nombre in ("num2bits3_vulnerable_discriminante_bn254",
                       "mux1_aritmetico_discriminante_bn254"):
            entrada = self.entradas[nombre]
            self.assertEqual(entrada["fibras_singulares"], [], nombre)
            self.assertEqual(entrada["resultado"]["grado_discriminante"], 0,
                             nombre)
            self.assertTrue(entrada["resultado"]["cuadrado_libre"], nombre)

    def test_rechazos_de_conjuntos_libres(self):
        for nombre, entrada in self.entradas.items():
            caso = _caso_discriminante(nombre)
            self.assertEqual(len(entrada["rechazos"]),
                             len(caso["rechazos"]), nombre)
            for rechazo in entrada["rechazos"]:
                self.assertIsInstance(rechazo["motivo"], str, nombre)
                self.assertTrue(rechazo["motivo"], nombre)

    def test_evaluar_discriminante_coincide(self):
        for entrada in self.entradas.values():
            resultado = entrada["resultado"]
            discriminante = {
                tuple(m): c for m, c in resultado["discriminante"]}
            for fibra in (entrada["fibras_genericas"]
                          + entrada["fibras_singulares"]):
                valor = evaluar_discriminante(
                    discriminante, entrada["variables_libres"],
                    fibra["valores"], P)
                self.assertEqual(valor, fibra["discriminante_valor"])

    def test_rechazo_dimension_insuficiente(self):
        caso = _caso_discriminante(
            "ramificacion_nilpotente_discriminante_bn254")
        generadores, k = _generadores_discriminante(caso)
        with self.assertRaises(DiscriminanteInvalido):
            lugar_discriminante_noether(generadores, [], P)

    def test_rechazo_finitud_generica(self):
        caso = _caso_discriminante(
            "ramificacion_nilpotente_discriminante_bn254")
        generadores, k = _generadores_discriminante(caso)
        with self.assertRaises(DiscriminanteInvalido):
            lugar_discriminante_noether(generadores, [0], P)

    def test_rechazo_p_no_primo(self):
        caso = _caso_discriminante(
            "ramificacion_nilpotente_discriminante_bn254")
        generadores, k = _generadores_discriminante(caso)
        with self.assertRaises(DiscriminanteInvalido):
            lugar_discriminante_noether(generadores, [1], 12)

    def test_discriminante_serializa_y_reparsea(self):
        from auditoria_fp.nullstellensatz import deserializar_polinomio

        for entrada in self.entradas.values():
            serializado = entrada["resultado"]["discriminante"]
            polinomio = deserializar_polinomio(serializado, P)
            self.assertEqual(serializar_polinomio(polinomio), serializado)


class TestBlindajeV13(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e for e in construir_blindaje_r1cs()}

    def test_casos_presentes(self):
        self.assertEqual(set(self.entradas), NOMBRES_BLINDAJE_R1CS)

    def test_blindaje_certifica_salida_unica(self):
        for nombre, entrada in self.entradas.items():
            resultado = entrada["resultado"]
            self.assertEqual(resultado["clasificacion"], "seguro_unico",
                             nombre)
            self.assertEqual(resultado["num_testigos_forjados"], 0, nombre)
            self.assertEqual(resultado["num_valores_salida"], 1, nombre)
            self.assertTrue(resultado["verificado"], nombre)

    def test_cable_inv_y_escudo(self):
        for nombre, entrada in self.entradas.items():
            resultado = entrada["resultado"]
            testigo = resultado["testigo_blindado"]
            inv = resultado["cable_inv"]
            self.assertEqual(inv, resultado["n_wires_original"], nombre)
            self.assertEqual(testigo[inv], resultado["inv"], nombre)
            self.assertEqual(
                (testigo[resultado["cable_entrada"]] * testigo[inv]
                 + testigo[resultado["cable_salida"]] - 1) % P, 0, nombre)

    def test_valor_in_cero_implica_inv_cero(self):
        entrada = self.entradas["is_zero_blindado_r1cs_in_0_bn254"]
        self.assertEqual(entrada["entrada"], 0)
        self.assertEqual(entrada["resultado"]["inv"], 0)
        self.assertEqual(entrada["resultado"]["valores_salida"], [1])

    def test_valor_in_no_cero_implica_inv_inverso(self):
        entrada = self.entradas["is_zero_blindado_r1cs_in_7_bn254"]
        self.assertEqual(entrada["entrada"], 7)
        testigo = entrada["resultado"]["testigo_blindado"]
        self.assertEqual((testigo[2] * testigo[3]) % P, 1)
        self.assertEqual(entrada["resultado"]["valores_salida"], [0])

    def test_r1cs_blindado_reparsea(self):
        for entrada in self.entradas.values():
            resultado = entrada["resultado"]
            binario = parsear_r1cs(bytes.fromhex(resultado["r1cs_hex"]))
            self.assertEqual(binario["n_wires"],
                             resultado["n_wires_original"] + 1)
            self.assertEqual(binario["n_constraints"],
                             resultado["n_constraints_original"] + 1)
            wtns = parsear_wtns(bytes.fromhex(resultado["wtns_hex"]))
            self.assertEqual(len(wtns["witness"]), binario["n_wires"])

    def test_rechaza_in_cero_out_cero(self):
        modulo = _modulo_is_zero_binario(False, 0, valor_out=0)
        with self.assertRaises(FormatoWtnsInvalido):
            blindar_is_zero_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"),
                bytes.fromhex(modulo["wtns_hex"]))

    def test_rechaza_testigo_ajeno(self):
        modulo = _modulo_is_zero_binario(False, 0)
        testigo = list(modulo["testigo"])
        testigo[1] = (testigo[1] + 1) % P
        wtns = serializar_wtns(P, 32, testigo)
        with self.assertRaises((FormatoWtnsInvalido, FormatoR1CSInvalido)):
            blindar_is_zero_r1cs(
                bytes.fromhex(modulo["r1cs_hex"]),
                modulo["sym"].encode("utf-8"), wtns)


class TestComposicionV13(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.entradas = {e["nombre"]: e for e in construir_composicion_r1cs()}

    def test_casos_presentes(self):
        self.assertEqual(set(self.entradas), NOMBRES_COMPOSICION_R1CS)

    def test_cadena_vulnerable_es_forjable(self):
        entrada = self.entradas["cadena_is_zero_vulnerable_bn254"]
        resultado = entrada["resultado"]
        self.assertEqual(resultado["clasificacion"], "vulnerable_forjable")
        self.assertEqual(resultado["num_valores_salida"], 2)
        self.assertEqual(resultado["num_testigos_forjados"], 1)
        forjado = resultado["testigo_forjado"]
        self.assertIsNotNone(forjado)
        self.assertNotEqual(forjado[1], resultado["testigo"][1])

    def test_cadena_blindada_es_segura(self):
        entrada = self.entradas["cadena_is_zero_blindada_bn254"]
        resultado = entrada["resultado"]
        self.assertEqual(resultado["clasificacion"], "seguro_unico")
        self.assertEqual(resultado["num_valores_salida"], 1)
        self.assertEqual(resultado["num_testigos_forjados"], 0)
        self.assertIsNone(resultado["testigo_forjado"])
        self.assertEqual(resultado["valores_salida"], [0])

    def test_salida_en_cable_uno_y_publicas(self):
        for entrada in self.entradas.values():
            resultado = entrada["resultado"]
            self.assertEqual(resultado["cable_salida"], 1)
            self.assertEqual(resultado["n_pub_out"], 1)
            self.assertEqual(resultado["n_pub_in"], len(resultado["publicas"]))
            self.assertEqual(resultado["publicas"], [2])

    def test_r1cs_compuesto_reparsea(self):
        for entrada in self.entradas.values():
            resultado = entrada["resultado"]
            binario = parsear_r1cs(bytes.fromhex(resultado["r1cs_hex"]))
            self.assertEqual(binario["n_wires"], resultado["n_wires"])
            wtns = parsear_wtns(bytes.fromhex(resultado["wtns_hex"]))
            self.assertEqual(len(wtns["witness"]), resultado["n_wires"])

    def test_rechaza_frontera_inconsistente(self):
        entrada = self.entradas["cadena_is_zero_vulnerable_bn254"]
        modulo_1 = _modulo_is_zero_binario(False, 0, valor_out=0)
        modulo_2 = _modulo_is_zero_binario(False, 1)
        with self.assertRaises(FronteraInconsistente):
            componer_y_auditar_r1cs(
                {"r1cs": bytes.fromhex(modulo_1["r1cs_hex"]),
                 "sym": modulo_1["sym"],
                 "wtns": bytes.fromhex(modulo_1["wtns_hex"])},
                {"r1cs": bytes.fromhex(modulo_2["r1cs_hex"]),
                 "sym": modulo_2["sym"],
                 "wtns": bytes.fromhex(modulo_2["wtns_hex"])},
                [(1, 2)], (2, 1), [(1, 2)])

    def test_rechaza_frontera_con_cable_constante(self):
        modulo_1 = _modulo_is_zero_binario(False, 0)
        modulo_2 = _modulo_is_zero_binario(False, 1)
        with self.assertRaises(ValueError):
            componer_y_auditar_r1cs(
                {"r1cs": bytes.fromhex(modulo_1["r1cs_hex"]),
                 "sym": modulo_1["sym"],
                 "wtns": bytes.fromhex(modulo_1["wtns_hex"])},
                {"r1cs": bytes.fromhex(modulo_2["r1cs_hex"]),
                 "sym": modulo_2["sym"],
                 "wtns": bytes.fromhex(modulo_2["wtns_hex"])},
                [(0, 1)], (2, 1), [(1, 2)])


class TestCLIBlindarV13(unittest.TestCase):
    def _escribir(self, directorio, valor_in=0, valor_out=None):
        modulo = _modulo_is_zero_binario(False, valor_in, valor_out)
        return _escribir_modulo(directorio, "mod", modulo)

    def test_blindaje_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal)
            rc, salida = _ejecutar_cli(
                ["--blindar-is-zero", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--salida-r1cs", "shield",
                 "--json"], temporal)
            self.assertEqual(rc, 0, salida)
            resumen = json.loads(salida)
            self.assertEqual(resumen["clasificacion"], "seguro_unico")
            self.assertEqual(resumen["num_testigos_forjados"], 0)
            for extension in ("r1cs", "sym", "wtns"):
                self.assertTrue(os.path.exists(
                    os.path.join(temporal, "shield.%s" % extension)))

    def test_blindaje_in_7_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, valor_in=7)
            rc, salida = _ejecutar_cli(
                ["--blindar-is-zero", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"], "--json"], temporal)
            self.assertEqual(rc, 0, salida)
            resumen = json.loads(salida)
            self.assertEqual(resumen["valores_salida"], [0])

    def test_blindaje_mutacion_un_byte_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal)
            with open(rutas["r1cs"], "rb") as f:
                datos = f.read()
            mutado = bytes([datos[0] ^ 1]) + datos[1:]
            self.assertEqual(
                sum(a != b for a, b in zip(datos, mutado)), 1)
            with open(rutas["r1cs"], "wb") as f:
                f.write(mutado)
            rc, salida = _ejecutar_cli(
                ["--blindar-is-zero", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)

    def test_blindaje_rechaza_wtns_inexistente(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal)
            rc, salida = _ejecutar_cli(
                ["--blindar-is-zero", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", os.path.join(temporal, "nada.wtns")], temporal)
            self.assertEqual(rc, 1, salida)

    def test_blindaje_rechaza_in_cero_out_cero(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas = self._escribir(temporal, valor_in=0, valor_out=0)
            rc, salida = _ejecutar_cli(
                ["--blindar-is-zero", rutas["r1cs"], "--sym", rutas["sym"],
                 "--wtns", rutas["wtns"]], temporal)
            self.assertEqual(rc, 1, salida)


class TestCLIComponerV13(unittest.TestCase):
    def _escribir_par(self, directorio, blindado=False, primer_out=None):
        modulo_1 = _modulo_is_zero_binario(blindado, 0, primer_out)
        modulo_2 = _modulo_is_zero_binario(blindado, 1)
        return (_escribir_modulo(directorio, "a", modulo_1),
                _escribir_modulo(directorio, "b", modulo_2))

    def _argumentos(self, rutas_1, rutas_2):
        return ["--componer-r1cs", rutas_1["r1cs"],
                "--sym", rutas_1["sym"], "--wtns", rutas_1["wtns"],
                "--r1cs-2", rutas_2["r1cs"], "--sym-2", rutas_2["sym"],
                "--wtns-2", rutas_2["wtns"], "--frontera", "1:2",
                "--salida", "2:1", "--publicas", "1:2"]

    def test_cadena_blindada_rc0(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas_1, rutas_2 = self._escribir_par(temporal, blindado=True)
            rc, salida = _ejecutar_cli(
                self._argumentos(rutas_1, rutas_2)
                + ["--salida-r1cs", "comp", "--json"], temporal)
            self.assertEqual(rc, 0, salida)
            resumen = json.loads(salida)
            self.assertEqual(resumen["clasificacion"], "seguro_unico")
            for extension in ("r1cs", "sym", "wtns"):
                self.assertTrue(os.path.exists(
                    os.path.join(temporal, "comp.%s" % extension)))

    def test_cadena_vulnerable_rc2(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas_1, rutas_2 = self._escribir_par(temporal)
            rc, salida = _ejecutar_cli(
                self._argumentos(rutas_1, rutas_2) + ["--json"], temporal)
            self.assertEqual(rc, 2, salida)
            resumen = json.loads(salida)
            self.assertEqual(resumen["clasificacion"], "vulnerable_forjable")
            self.assertEqual(resumen["num_testigos_forjados"], 1)

    def test_frontera_inconsistente_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas_1, rutas_2 = self._escribir_par(temporal, primer_out=0)
            rc, salida = _ejecutar_cli(
                self._argumentos(rutas_1, rutas_2), temporal)
            self.assertEqual(rc, 1, salida)

    def test_mutacion_un_byte_rc1(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas_1, rutas_2 = self._escribir_par(temporal, blindado=True)
            with open(rutas_2["wtns"], "rb") as f:
                datos = f.read()
            mutado = bytes([datos[0] ^ 1]) + datos[1:]
            self.assertEqual(
                sum(a != b for a, b in zip(datos, mutado)), 1)
            with open(rutas_2["wtns"], "wb") as f:
                f.write(mutado)
            rc, salida = _ejecutar_cli(
                self._argumentos(rutas_1, rutas_2), temporal)
            self.assertEqual(rc, 1, salida)

    def test_rechaza_ruta_inexistente(self):
        with tempfile.TemporaryDirectory() as temporal:
            rutas_1, rutas_2 = self._escribir_par(temporal)
            rutas_2["r1cs"] = os.path.join(temporal, "nada.r1cs")
            rc, salida = _ejecutar_cli(
                self._argumentos(rutas_1, rutas_2), temporal)
            self.assertEqual(rc, 1, salida)


class TestReciboV13(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_esquema_y_version(self):
        self.assertEqual(self.recibo["version"], "2.20.0")
        self.assertEqual(self.recibo["esquema"],
                         "auditoria-circuitos-fp/recibo-v220")

    def test_recibo_verifica(self):
        self.assertEqual(verificar_recibo(self.recibo), [])

    def test_secciones_nuevas_presentes(self):
        for seccion in ("discriminante", "blindaje_r1cs",
                        "composicion_r1cs"):
            self.assertIn(seccion, self.recibo)
        self.assertEqual({e["nombre"] for e in self.recibo["discriminante"]},
                         NOMBRES_DISCRIMINANTE)
        self.assertEqual({e["nombre"] for e in self.recibo["blindaje_r1cs"]},
                         NOMBRES_BLINDAJE_R1CS)
        self.assertEqual(
            {e["nombre"] for e in self.recibo["composicion_r1cs"]},
            NOMBRES_COMPOSICION_R1CS)

    def test_secciones_coinciden_con_construccion(self):
        for seccion, constructor in (
                ("discriminante", construir_discriminante),
                ("blindaje_r1cs", construir_blindaje_r1cs),
                ("composicion_r1cs", construir_composicion_r1cs)):
            declarado = {e["nombre"]: e["resultado"]
                         for e in self.recibo[seccion]}
            referencia = {e["nombre"]: e["resultado"]
                          for e in constructor()}
            self.assertEqual(declarado, referencia, seccion)

    def test_conserva_las_secciones_anteriores(self):
        for seccion in ("casos", "algebra", "nullstellensatz", "hensel",
                        "hensel_multivariado", "implicacion",
                        "obstruccion_p_adica", "circuitos_binarios",
                        "stickelberger", "eliminacion", "jacobson",
                        "equivalencia", "saturacion", "hilbert", "radical",
                        "sizigias", "primaria", "resolucion", "poda_binaria",
                        "koszul", "fibra_noether", "auditoria_binaria"):
            self.assertIn(seccion, self.recibo)

    def test_sin_float(self):
        self.assertTrue(_sin_float(self.recibo))

    def test_construccion_determinista(self):
        self.assertEqual(json_canonico(self.recibo),
                         json_canonico(recibo_cacheado()))

    def test_mutacion_discriminante_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["discriminante"]
                       if e["nombre"]
                       == "ramificacion_nilpotente_discriminante_bn254")
        entrada["resultado"]["discriminante"] = [[[0, 0], 1]]
        recibo = sellar(recibo)
        self.assertTrue(any("discriminante" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_fibra_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["discriminante"]
                       if e["fibras_singulares"])
        entrada["fibras_singulares"][0]["discriminante_valor"] = 1
        recibo = sellar(recibo)
        self.assertTrue(any("discriminante" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_blindaje_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["blindaje_r1cs"]
                       if e["nombre"] == "is_zero_blindado_r1cs_in_0_bn254")
        entrada["resultado"]["clasificacion"] = "vulnerable_forjable"
        recibo = sellar(recibo)
        self.assertTrue(any("blindaje_r1cs" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_mutacion_composicion_se_detecta(self):
        recibo = json.loads(json.dumps(self.recibo))
        entrada = next(e for e in recibo["composicion_r1cs"]
                       if e["nombre"] == "cadena_is_zero_vulnerable_bn254")
        entrada["resultado"]["clasificacion"] = "seguro_unico"
        recibo = sellar(recibo)
        self.assertTrue(any("composicion_r1cs" in fallo
                            for fallo in verificar_recibo(recibo)))

    def test_verificador_autonomo_acepta(self):
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(self.recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            rc, salida = _ejecutar(ruta_verificador, ruta_recibo)
            self.assertEqual(rc, 0, salida)
            self.assertIn("RC 0", salida)

    def test_verificador_autonomo_rechaza_mutacion(self):
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            texto = json_canonico(self.recibo)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(texto)
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            marca = '"sha256": "'
            posicion = texto.find(marca) + len(marca)
            sustituto = "0" if texto[posicion] != "0" else "1"
            mutado = texto[:posicion] + sustituto + texto[posicion + 1:]
            self.assertEqual(
                sum(a != b for a, b in zip(texto, mutado)), 1)
            ruta_mutada = os.path.join(temporal, "mutado.json")
            with open(ruta_mutada, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(mutado)
            rc, salida = _ejecutar(ruta_verificador, ruta_mutada)
            self.assertEqual(rc, 1, salida)
            self.assertIn("sha256", salida)

    def _verificar_como(self, recibo):
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, NOMBRE_RECIBO)
            with open(ruta_recibo, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(json_canonico(recibo))
            ruta_verificador = os.path.join(temporal, NOMBRE_VERIFICADOR)
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            return _ejecutar(ruta_verificador, ruta_recibo)

    def test_recibo_v12_compatible(self):
        actual = self.recibo
        v12 = dict(actual)
        for seccion in ("discriminante", "blindaje_r1cs",
                        "composicion_r1cs"):
            del v12[seccion]
        v12["esquema"] = "auditoria-circuitos-fp/recibo-v12"
        v12["version"] = "1.2.0"
        v12 = sellar(v12)
        self.assertNotIn("discriminante", v12)
        rc, salida = self._verificar_como(v12)
        self.assertEqual(rc, 0, salida)

    def test_recibo_v11_compatible(self):
        actual = self.recibo
        v11 = dict(actual)
        for seccion in ("discriminante", "blindaje_r1cs", "composicion_r1cs",
                        "koszul", "fibra_noether", "auditoria_binaria"):
            del v11[seccion]
        v11["esquema"] = "auditoria-circuitos-fp/recibo-v11"
        v11["version"] = "1.1.0"
        v11 = sellar(v11)
        rc, salida = self._verificar_como(v11)
        self.assertEqual(rc, 0, salida)

    def test_recibo_v10_compatible(self):
        actual = self.recibo
        v10 = {
            "esquema": "auditoria-circuitos-fp/recibo-v10",
            "version": "1.0.0",
            "p": actual["p"],
            "casos": actual["casos"],
            "algebra": actual["algebra"],
            "nullstellensatz": actual["nullstellensatz"],
            "hensel": actual["hensel"],
            "hensel_multivariado": actual["hensel_multivariado"],
            "implicacion": actual["implicacion"],
            "obstruccion_p_adica": actual["obstruccion_p_adica"],
            "circuitos_binarios": actual["circuitos_binarios"],
            "stickelberger": actual["stickelberger"],
            "eliminacion": actual["eliminacion"],
            "jacobson": actual["jacobson"],
            "equivalencia": actual["equivalencia"],
            "saturacion": actual["saturacion"],
            "hilbert": actual["hilbert"],
            "radical": actual["radical"],
            "sizigias": actual["sizigias"],
        }
        v10 = sellar(v10)
        self.assertNotIn("primaria", v10)
        rc, salida = self._verificar_como(v10)
        self.assertEqual(rc, 0, salida)


if __name__ == "__main__":
    unittest.main()
