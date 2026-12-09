"""Pruebas de H_ZK_81 a H_ZK_84 (ciclo v2.14.0).

Cubren la forma normal de Smith rectangular del jacobiano R1CS con las dos
transformaciones unimodulares, el quemado de Dhar contrastado con ``tau`` y
la reciprocidad de Tutte, el auditor externo de documentos JSON y el estado
progresivo compacto con su guardia documental universal.

Todas las comprobaciones son exactas: enteros, ``fractions.Fraction`` cuando
hace falta y cero ``float``. El verificador autónomo se ejecuta aquí mismo
para exigir que recompute cada bloque sin importar el paquete.
"""

import copy
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "src"))
sys.path.insert(0, os.path.join(RAIZ, "tests"))

from auditoria_fp.auditoria_externa import (  # noqa: E402
    auditar_documento, auditar_externo)
from auditoria_fp.estado_progresivo import (  # noqa: E402
    HITOS, NOMBRE_ESTADO, construir_estado_progresivo,
    verificar_guardia_documental)
from auditoria_fp.r1cs_smith import (  # noqa: E402
    NOMBRES_SMITH, auditar_r1cs_smith)
from auditoria_fp.sandpile_dhar import (  # noqa: E402
    PARES_DHAR, auditar_sandpile_dhar)

from _cache_recibo import recibo_cacheado  # noqa: E402


def _sin_float(obj):
    if isinstance(obj, float):
        return False
    if isinstance(obj, dict):
        return all(_sin_float(clave) and _sin_float(valor)
                   for clave, valor in obj.items())
    if isinstance(obj, (list, tuple)):
        return all(_sin_float(valor) for valor in obj)
    return True


def _texto(nombre):
    with open(os.path.join(RAIZ, nombre), "r", encoding="utf-8") as archivo:
        return archivo.read()


def _latex_lista(valores):
    return "\\(" + ",".join(str(valor) for valor in valores) + "\\)"


def _latex_grupo(estructura):
    if estructura == "trivial":
        return "trivial"
    partes = [parte.strip() for parte in estructura.split(" + ")]
    return "\\(" + "+".join("\\mathbb " + parte for parte in partes) + "\\)"


class TestSmithRectangular(unittest.TestCase):
    """H_ZK_81: ``U J V = diag(d)`` con ``U`` y ``V`` unimodulares."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_r1cs_smith()
        cls.por_nombre = {entrada["nombre"]: entrada
                          for entrada in cls.informe["circuitos"]}

    def test_cuatro_regimenes(self):
        self.assertEqual(self.informe["metodo"],
                         "smith_rectangular_jacobiano")
        self.assertEqual(tuple(self.por_nombre), NOMBRES_SMITH)

    def test_factores_publicados(self):
        esperado = {
            "subrestringido_puro": ([1, 1, 1], 3, 5, 2, []),
            "rigido_con_torsion_16": ([1, 4, 4], 3, 4, 1, [2]),
            "resonante_mod_3_y_5": ([1, 15], 2, 3, 1, [3, 5]),
            "inconsistente_rango": ([1, 1], 3, 4, 2, []),
        }
        for nombre, (factores, filas, columnas, dof, primos) in esperado.items():
            entrada = self.por_nombre[nombre]
            self.assertEqual(entrada["factores_invariantes"], factores,
                             nombre)
            self.assertEqual(entrada["filas"], filas, nombre)
            self.assertEqual(entrada["columnas"], columnas, nombre)
            self.assertEqual(entrada["dof_continuos"], dof, nombre)
            self.assertEqual(entrada["primos_resonantes"], primos, nombre)

    def test_reconstruccion_exacta(self):
        from auditoria_fp.r1cs_smith import _diagonal, _multiplicar
        for entrada in self.informe["circuitos"]:
            self.assertTrue(entrada["reconstruccion_exacta"],
                            entrada["nombre"])
            self.assertTrue(entrada["jacobiano_coincide"],
                            entrada["nombre"])
            self.assertTrue(entrada["testigo_valido"], entrada["nombre"])
            self.assertEqual(len(entrada["transformacion_filas"]),
                             entrada["filas"])
            self.assertEqual(len(entrada["transformacion_columnas"]),
                             entrada["columnas"])
            producto = _multiplicar(
                _multiplicar(entrada["transformacion_filas"],
                             entrada["jacobiano_centrado"]),
                entrada["transformacion_columnas"])
            self.assertEqual(producto, entrada["diagonal_smith"],
                             entrada["nombre"])
            self.assertEqual(
                entrada["diagonal_smith"],
                _diagonal(entrada["factores_invariantes"], entrada["filas"],
                          entrada["columnas"]),
                entrada["nombre"])

    def test_el_campo_no_ve_la_torsion(self):
        for entrada in self.informe["circuitos"]:
            self.assertEqual(entrada["rango_mod_p"],
                             entrada["rango_entero"],
                             entrada["nombre"])
            for fila in entrada["resonancias"]:
                self.assertGreater(fila["salto"], 0, entrada["nombre"])

    def test_primos_globales(self):
        self.assertEqual(self.informe["primos_resonantes_globales"],
                         [2, 3, 5])
        self.assertTrue(all(self.informe["leyes"].values()))

    def test_la_guarda_rechaza_una_diagonal_rota(self):
        from auditoria_fp.r1cs_smith import _comprobar_r1cs_smith
        mutado = copy.deepcopy(self.informe)
        mutado["circuitos"][1]["reconstruccion_exacta"] = False
        with self.assertRaises(AssertionError):
            _comprobar_r1cs_smith(mutado)


class TestDharTutte(unittest.TestCase):
    """H_ZK_82: quemado completo y dualidad de Tutte."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_sandpile_dhar()
        cls.grafos = {entrada["nombre"]: entrada
                      for entrada in cls.informe["grafos"]}
        cls.pares = {(par["grafo"], par["dual"]): par
                     for par in cls.informe["dualidad_tutte"]}

    def test_recurrentes_igual_arboles(self):
        esperado = {
            "Tetraedro": (27, 16, "Z/4 + Z/4"),
            "Cubo": (2187, 384, "Z/2 + Z/8 + Z/24"),
            "Octaedro": (1024, 384, "Z/2 + Z/8 + Z/24"),
            "Prisma3": (243, 75, "Z/5 + Z/15"),
        }
        for nombre, (estables, arboles, estructura) in esperado.items():
            grafo = self.grafos[nombre]
            self.assertEqual(grafo["configuraciones_estables"], estables,
                             nombre)
            self.assertEqual(grafo["recurrentes"], arboles, nombre)
            self.assertEqual(grafo["arboles"], arboles, nombre)
            self.assertEqual(grafo["estructura"], estructura, nombre)

    def test_bipiramide_solo_como_dual(self):
        self.assertNotIn("Bipiramide3", self.grafos)
        self.assertIn(("Prisma3", "Bipiramide3"), self.pares)

    def test_reciprocidad_de_tutte(self):
        esperado = {
            ("Tetraedro", "Tetraedro"): (38, 16),
            ("Cubo", "Octaedro"): (1083, 384),
            ("Prisma3", "Bipiramide3"): (198, 75),
        }
        self.assertEqual(set(self.pares), set(esperado))
        for clave, (valor, arboles) in esperado.items():
            par = self.pares[clave]
            self.assertEqual(par["t_grafo_1_2"], valor, clave)
            self.assertEqual(par["t_dual_2_1"], valor, clave)
            self.assertEqual(par["arboles_grafo"], arboles, clave)
            self.assertEqual(par["arboles_dual"], arboles, clave)
            self.assertTrue(par["coincide"], clave)

    def test_pares_declarados(self):
        self.assertEqual(tuple(PARES_DHAR),
                         tuple(self.pares))
        self.assertTrue(all(self.informe["leyes"].values()))


class TestAuditorExterno(unittest.TestCase):
    """H_ZK_83: jacobiano directo y R1CS linealizado."""

    @classmethod
    def setUpClass(cls):
        cls.informe = auditar_externo()

    def test_dos_ejemplos(self):
        directo, cuadratico = self.informe["ejemplos"]
        self.assertEqual(directo["fuente"], "matriz_directa")
        self.assertEqual(directo["factores_invariantes"], [1, 15])
        self.assertEqual(directo["clasificacion"], "resonante_torsion")
        self.assertEqual(directo["indice_latticola"], 15)
        self.assertEqual(directo["primos_resonantes"], [3, 5])
        self.assertEqual(cuadratico["fuente"], "r1cs_linealizado")
        self.assertEqual(cuadratico["factores_invariantes"], [1, 1])
        self.assertEqual(cuadratico["clasificacion"], "subrestringido")
        self.assertTrue(cuadratico["restricciones_satisfechas"])

    def test_sellos_recomputan(self):
        from auditoria_fp.auditoria_externa import sha256_canonico
        for ejemplo in self.informe["ejemplos"]:
            self.assertEqual(ejemplo["sha256"], sha256_canonico(ejemplo))

    def test_documento_minimo(self):
        resultado = auditar_documento({"p": 101,
                                       "J": [[3, -1], [-1, 3]]})
        self.assertEqual(resultado["factores_invariantes"], [1, 8])
        self.assertEqual(resultado["primos_resonantes"], [2])
        self.assertEqual(resultado["clasificacion"], "resonante_torsion")

    def test_documento_invalido(self):
        with self.assertRaises(ValueError):
            auditar_documento({"A": [[1]], "B": [[1]], "C": [[1]]})
        with self.assertRaises(ValueError):
            auditar_documento({"p": 101, "J": [[1, 2], [3]]})

    def test_cli_rc(self):
        from auditoria_fp.cli import main
        with tempfile.TemporaryDirectory() as temporal:
            ruta = os.path.join(temporal, "documento.json")
            with open(ruta, "w", encoding="utf-8", newline="\n") as archivo:
                json.dump({"nombre": "directo", "p": 101,
                           "J": [[3, 0], [0, 5]]}, archivo)
            salida = io.StringIO()
            with redirect_stdout(salida):
                codigo = main(["--auditar-r1cs-externo", ruta])
            self.assertEqual(codigo, 0)
            self.assertIn("veredicto: resonante_torsion", salida.getvalue())
            salida = io.StringIO()
            with redirect_stdout(salida):
                codigo = main(["--auditar-r1cs-externo", ruta, "--json"])
            self.assertEqual(codigo, 0)
            reporte = json.loads(salida.getvalue())
            self.assertEqual(reporte["primos_resonantes"], [3, 5])
            with open(ruta, "w", encoding="utf-8") as archivo:
                archivo.write("{no es json")
            salida = io.StringIO()
            with redirect_stdout(salida):
                codigo = main(["--auditar-r1cs-externo", ruta])
            self.assertEqual(codigo, 1)


class TestEstadoProgresivo(unittest.TestCase):
    """H_ZK_84: cadena de cuatro hitos y guardia documental universal."""

    @classmethod
    def setUpClass(cls):
        cls.estado = construir_estado_progresivo()

    def test_cadena_de_cuatro(self):
        self.assertEqual(self.estado["total"], len(HITOS))
        self.assertEqual(self.estado["total"], 4)
        self.assertEqual([entrada["hito"] for entrada in self.estado["hitos"]],
                         [hito[0] for hito in HITOS])
        self.assertEqual(self.estado["esquema"],
                         "auditoria-circuitos-fp/recibo-v214")

    def test_encadenado(self):
        from auditoria_fp.estado_progresivo import (CADENA_INICIAL,
                                                    sha256_canonico)
        previo = CADENA_INICIAL
        for indice, entrada in enumerate(self.estado["hitos"], 1):
            self.assertEqual(entrada["indice"], indice)
            self.assertEqual(entrada["hash_previo"], previo)
            cuerpo = {clave: valor for clave, valor in entrada.items()
                      if clave != "hash"}
            self.assertEqual(entrada["hash"], sha256_canonico(cuerpo))
            previo = entrada["hash"]
        self.assertEqual(self.estado["raiz"], previo)

    def test_estado_en_disco(self):
        with open(os.path.join(RAIZ, NOMBRE_ESTADO), "r",
                  encoding="utf-8") as archivo:
            en_disco = json.load(archivo)
        self.assertEqual(en_disco, self.estado)

    def test_la_guarda_rechaza_un_eslabon_reordenado(self):
        from auditoria_fp.estado_progresivo import _comprobar_estado
        mutado = copy.deepcopy(self.estado)
        mutado["hitos"][1], mutado["hitos"][2] = (mutado["hitos"][2],
                                                 mutado["hitos"][1])
        with self.assertRaises(AssertionError):
            _comprobar_estado(mutado)

    def test_guardia_documental_verifica(self):
        guardia = verificar_guardia_documental(RAIZ)
        self.assertTrue(guardia["verificado"], guardia["problemas"])
        self.assertEqual(guardia["problemas"], [])

    def test_guardia_documental_detecta_version_vieja(self):
        with tempfile.TemporaryDirectory() as temporal:
            for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md"):
                with open(os.path.join(RAIZ, nombre), "r",
                          encoding="utf-8") as archivo:
                    texto = archivo.read().replace("2.14.0", "2.13.0")
                with open(os.path.join(temporal, nombre), "w",
                          encoding="utf-8") as archivo:
                    archivo.write(texto)
            shutil.copyfile(os.path.join(RAIZ, NOMBRE_ESTADO),
                            os.path.join(temporal, NOMBRE_ESTADO))
            guardia = verificar_guardia_documental(temporal)
            self.assertFalse(guardia["verificado"])
            self.assertTrue(any("no cita la version" in problema
                                for problema in guardia["problemas"]))

    def test_guardia_documental_detecta_indice_alterado(self):
        with tempfile.TemporaryDirectory() as temporal:
            for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md"):
                shutil.copyfile(os.path.join(RAIZ, nombre),
                                os.path.join(temporal, nombre))
            mutado = copy.deepcopy(self.estado)
            mutado["hitos"][0]["hash_previo"] = "0" * 63 + "1"
            with open(os.path.join(temporal, NOMBRE_ESTADO), "w",
                      encoding="utf-8", newline="\n") as archivo:
                archivo.write(json.dumps(mutado, indent=2, sort_keys=True)
                              + "\n")
            guardia = verificar_guardia_documental(temporal)
            self.assertFalse(guardia["verificado"])
            self.assertTrue(any(NOMBRE_ESTADO in problema
                                for problema in guardia["problemas"]))


class TestCorteV214(unittest.TestCase):
    """El ritual de corte: versión, recibo, autónomo y CLI."""

    @classmethod
    def setUpClass(cls):
        cls.recibo = recibo_cacheado()

    def test_version_y_esquema(self):
        import auditoria_fp
        from auditoria_fp.recibo import ESQUEMA
        self.assertEqual(auditoria_fp.__version__, "2.14.0")
        self.assertEqual(ESQUEMA, "auditoria-circuitos-fp/recibo-v214")
        self.assertEqual(self.recibo["version"], "2.14.0")
        self.assertEqual(self.recibo["esquema"], ESQUEMA)

    def test_recibo_lleva_los_cuatro_bloques(self):
        from auditoria_fp.recibo import (construir_auditoria_externa,
                                         construir_estado_progresivo,
                                         construir_r1cs_smith,
                                         construir_sandpile_dhar)
        constructores = {
            "r1cs_smith": construir_r1cs_smith,
            "sandpile_dhar": construir_sandpile_dhar,
            "auditoria_externa": construir_auditoria_externa,
            "estado_progresivo": construir_estado_progresivo,
        }
        for seccion, constructor in constructores.items():
            self.assertIn(seccion, self.recibo)
            self.assertEqual(self.recibo[seccion], constructor(), seccion)
        self.assertTrue(_sin_float(self.recibo))

    def test_verificador_autonomo_rechaza_un_recibo_resellado(self):
        import subprocess
        from auditoria_fp.recibo import json_canonico, sellar
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        mutado = copy.deepcopy(self.recibo)
        mutado["auditoria_externa"]["ejemplos"][0][
            "factores_invariantes"] = [1, 1]
        mutado = sellar(mutado)
        with tempfile.TemporaryDirectory() as temporal:
            ruta_recibo = os.path.join(temporal, "recibo.json")
            ruta_verificador = os.path.join(temporal, "verificador.py")
            with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
                f.write(json_canonico(mutado))
            with open(ruta_verificador, "w", encoding="utf-8",
                      newline="\n") as f:
                f.write(TEXTO_VERIFICADOR_CIRCUITO)
            entorno = dict(os.environ)
            entorno["PYTHONDONTWRITEBYTECODE"] = "1"
            proceso = subprocess.run(
                [sys.executable, "-B", ruta_verificador, ruta_recibo],
                capture_output=True, text=True, env=entorno)
        self.assertEqual(proceso.returncode, 1)
        self.assertIn("auditoria_externa", proceso.stdout + proceso.stderr)

    def test_verificador_autonomo_recomputa(self):
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             espacio)
        for seccion, funcion in (
                ("r1cs_smith", "v214_verificar_r1cs_smith"),
                ("sandpile_dhar", "v214_verificar_sandpile_dhar"),
                ("auditoria_externa", "v214_verificar_auditoria_externa"),
                ("estado_progresivo", "v214_verificar_estado_progresivo")):
            fallos = []
            espacio[funcion](self.recibo[seccion], fallos)
            self.assertEqual(fallos, [], seccion)

    def test_verificador_autonomo_detecta_una_diagonal_falsa(self):
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             espacio)
        mutado = copy.deepcopy(self.recibo["r1cs_smith"])
        mutado["circuitos"][0]["factores_invariantes"] = [1, 1]
        fallos = []
        espacio["v214_verificar_r1cs_smith"](mutado, fallos)
        self.assertIn("r1cs_smith: circuitos no recomputa", fallos)

    def test_verificador_autonomo_detecta_un_quemado_falso(self):
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             espacio)
        mutado = copy.deepcopy(self.recibo["sandpile_dhar"])
        mutado["grafos"][0]["recurrentes"] += 1
        fallos = []
        espacio["v214_verificar_sandpile_dhar"](mutado, fallos)
        self.assertIn("sandpile_dhar: grafos no recomputa", fallos)

    def test_verificador_autonomo_detecta_un_veredicto_falso(self):
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             espacio)
        mutado = copy.deepcopy(self.recibo["auditoria_externa"])
        mutado["ejemplos"][0]["clasificacion"] = "rigido"
        fallos = []
        espacio["v214_verificar_auditoria_externa"](mutado, fallos)
        self.assertIn("auditoria_externa: ejemplos no recomputa", fallos)

    def test_verificador_autonomo_detecta_una_cadena_rota(self):
        from auditoria_fp.verificador import TEXTO_VERIFICADOR_CIRCUITO
        espacio = {}
        exec(compile(TEXTO_VERIFICADOR_CIRCUITO, "<verificador>", "exec"),
             espacio)
        mutado = copy.deepcopy(self.recibo["estado_progresivo"])
        mutado["raiz"] = "0" * 64
        fallos = []
        espacio["v214_verificar_estado_progresivo"](mutado, fallos)
        self.assertIn("estado_progresivo: raiz no recomputa", fallos)


class TestGuardiaDocumentalV214(unittest.TestCase):
    """Las tablas nuevas aparecen celda por celda en los dos documentos."""

    @classmethod
    def setUpClass(cls):
        cls.smith = auditar_r1cs_smith()
        cls.dhar = auditar_sandpile_dhar()
        cls.externo = auditar_externo()
        cls.textos = {nombre: _texto(nombre)
                      for nombre in ("README.md", "TEORIA_CIRCUITOS_FP.md")}

    def test_secciones_presentes(self):
        teoria = self.textos["TEORIA_CIRCUITOS_FP.md"]
        for titulo in ("## 81. Forma normal de Smith rectangular del "
                       "jacobiano R1CS (H_ZK_81)",
                       "## 82. Quemado de Dhar y dualidad de Tutte (H_ZK_82)",
                       "## 83. Auditor externo de R1CS con jacobiano entero "
                       "(H_ZK_83)",
                       "## 84. Estado progresivo compacto y guardia "
                       "documental (H_ZK_84)"):
            self.assertIn(titulo, teoria)
        self.assertIn("## Smith rectangular, Dhar y estado progresivo "
                      "`v2.14.0`: H_ZK_81–H_ZK_84",
                      self.textos["README.md"])

    def test_tabla_smith(self):
        filas = []
        for entrada in self.smith["circuitos"]:
            filas.append("| `%s` | %d×%d | %s | %d | %d | %s | %s |" % (
                entrada["nombre"], entrada["filas"], entrada["columnas"],
                _latex_lista(entrada["factores_invariantes"]),
                entrada["rango_entero"], entrada["dof_continuos"],
                _latex_grupo(entrada["estructura"]),
                "sí" if entrada["obstruccion_entera"] else "no"))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_tabla_dhar(self):
        etiquetas = {"Prisma3": "Prisma 3"}
        filas = []
        for entrada in self.dhar["grafos"]:
            filas.append("| %s | %d | %d | %d | %d | %d | %s |" % (
                etiquetas.get(entrada["nombre"], entrada["nombre"]),
                entrada["nodos"], len(entrada["aristas"]),
                entrada["configuraciones_estables"], entrada["recurrentes"],
                entrada["arboles"], _latex_grupo(entrada["estructura"])))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_tabla_tutte(self):
        etiquetas = {"Prisma3": "Prisma 3", "Bipiramide3": "Bipirámide 3"}
        filas = []
        for par in self.dhar["dualidad_tutte"]:
            filas.append("| %s / %s | %d | %d | %d | %d |" % (
                etiquetas.get(par["grafo"], par["grafo"]),
                etiquetas.get(par["dual"], par["dual"]),
                par["t_grafo_1_2"], par["t_dual_2_1"],
                par["arboles_grafo"], par["arboles_dual"]))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_tabla_externa(self):
        fuentes = {"matriz_directa": "matriz", "r1cs_linealizado": "R1CS"}
        filas = []
        for ejemplo in self.externo["ejemplos"]:
            filas.append(
                "| `%s` | %s | %d×%d | %s | `%s` | %d | %s |"
                % (ejemplo["nombre"], fuentes[ejemplo["fuente"]],
                   ejemplo["filas"], ejemplo["columnas"],
                   _latex_lista(ejemplo["factores_invariantes"]),
                   ejemplo["clasificacion"], ejemplo["indice_latticola"],
                   _latex_lista(ejemplo["primos_resonantes"])
                   if ejemplo["primos_resonantes"] else "—"))
        for nombre, texto in self.textos.items():
            for fila in filas:
                self.assertIn(fila, texto, "%s: %s" % (nombre, fila))

    def test_estado_citado_en_los_documentos(self):
        from auditoria_fp import __version__
        from auditoria_fp.estado_progresivo import ESQUEMA_ESTADO
        for nombre, texto in self.textos.items():
            self.assertIn(__version__, texto, nombre)
            self.assertIn(ESQUEMA_ESTADO, texto, nombre)
            for hito, _titulo, _seccion, _clave in HITOS:
                self.assertIn(hito, texto, "%s: %s" % (nombre, hito))
        guardia = verificar_guardia_documental(RAIZ)
        self.assertEqual(guardia["problemas"], [])


if __name__ == "__main__":
    unittest.main()
