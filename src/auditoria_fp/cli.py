"""Interfaz de linea de comandos de auditoria_fp."""

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile

from .casos import casos
from .circuitos_binarios import (NOMBRES_ELIMINACION, NOMBRES_EQUIVALENCIA,
                                 NOMBRES_FIBRA_NOETHER, NOMBRES_HILBERT,
                                 NOMBRES_JACOBSON, NOMBRES_KOSZUL,
                                 NOMBRES_PODA_BINARIA, NOMBRES_PRIMARIA,
                                 NOMBRES_RADICAL, NOMBRES_RESOLUCION,
                                 NOMBRES_SATURACION, NOMBRES_SIZIGIAS,
                                 NOMBRES_STICKELBERGER,
                                 casos_binarios,
                                 construir_circuitos_binarios,
                                 construir_poda_binaria,
                                 construir_primaria,
                                 construir_resolucion,
                                 gadget_asignacion_lineal,
                                 gadget_is_zero,
                                 leer_witness, resumen_inspeccion)
from .colisiones import decidir
from .torsion_platonicos import (auditar_dualidad_planar,
                                 auditar_exponente_simetria,
                                 auditar_obstruccion, auditar_torsion_calibre,
                                 auditar_torsion_desconexa,
                                 auditar_torsion_dual)
from .recibo import (NOMBRE_RECIBO, NOMBRE_VERIFICADOR, construir_recibo,
                     escribir_artefactos, json_canonico, leer_recibo,
                     sellar, verificar_recibo)
from .estado_progresivo import verificar_guardia_documental
from .r1cs import es_valido
from .auditoria_externa import (auditar_documento
                               as _auditar_r1cs_externo)
from .r1cs_binario import (FormatoR1CSInvalido, FormatoWtnsInvalido,
                           parsear_r1cs, parsear_wtns, podar_r1cs_binario,
                           serializar_r1cs, serializar_sym, serializar_wtns)
from .verificador import TEXTO_VERIFICADOR_CIRCUITO


def _salida(mensaje):
    print(mensaje)


def _ejecutar_verificador(ruta_verificador, ruta_recibo):
    entorno = dict(os.environ)
    entorno["PYTHONDONTWRITEBYTECODE"] = "1"
    proceso = subprocess.run(
        [sys.executable, "-B", ruta_verificador, ruta_recibo],
        capture_output=True, text=True, env=entorno)
    return proceso.returncode, proceso.stdout + proceso.stderr


def generar(directorio):
    recibo = escribir_artefactos(directorio)
    _salida("generado: %s" % os.path.join(directorio, NOMBRE_RECIBO))
    _salida("generado: %s" % os.path.join(directorio, NOMBRE_VERIFICADOR))
    _salida("sha256: %s" % recibo["sha256"])
    return 0


def verificar(directorio):
    ruta_recibo = os.path.join(directorio, NOMBRE_RECIBO)
    ruta_verificador = os.path.join(directorio, NOMBRE_VERIFICADOR)
    if not os.path.isfile(ruta_recibo) or not os.path.isfile(ruta_verificador):
        _salida("RC 1: faltan artefactos en %s" % os.path.abspath(directorio))
        return 1
    try:
        recibo = leer_recibo(ruta_recibo)
    except (OSError, ValueError):
        _salida("RC 1: recibo ilegible")
        return 1
    fallos = verificar_recibo(recibo)
    rc, salida = _ejecutar_verificador(ruta_verificador, ruta_recibo)
    if fallos:
        _salida("RC 1: verificacion en proceso con %d fallo(s)" % len(fallos))
        for fallo in fallos:
            _salida("  - %s" % fallo)
    if rc != 0:
        _salida("RC 1: verificador autonomo con RC %d" % rc)
        for linea in salida.strip().splitlines():
            _salida("  %s" % linea)
    if fallos or rc != 0:
        return 1
    _salida("RC 0: recibo y verificador autonomo validos (sha256 %s)"
            % recibo["sha256"][:16])
    return 0


def _mutar_un_byte(texto):
    marca = '"sha256": "'
    posicion = texto.find(marca)
    if posicion < 0:
        return None
    inicio = posicion + len(marca)
    original = texto[inicio]
    sustituto = "0" if original != "0" else "1"
    return texto[:inicio] + sustituto + texto[inicio + 1:]


def mutacion(directorio):
    ruta_recibo = os.path.join(directorio, NOMBRE_RECIBO)
    ruta_verificador = os.path.join(directorio, NOMBRE_VERIFICADOR)
    if not os.path.isfile(ruta_recibo) or not os.path.isfile(ruta_verificador):
        _salida("RC 1: faltan artefactos; ejecute --generar primero")
        return 1
    with open(ruta_recibo, "r", encoding="utf-8") as f:
        texto = f.read()
    mutado = _mutar_un_byte(texto)
    if mutado is None:
        _salida("RC 1: no se encontro el campo sha256")
        return 1
    cambios = sum(1 for a, b in zip(texto, mutado) if a != b)
    if cambios != 1 or len(texto) != len(mutado):
        _salida("RC 1: la mutacion no fue de exactamente un byte")
        return 1
    with tempfile.TemporaryDirectory() as temporal:
        ruta_mutada = os.path.join(temporal, NOMBRE_RECIBO)
        ruta_copia = os.path.join(temporal, NOMBRE_VERIFICADOR)
        with open(ruta_mutada, "w", encoding="utf-8", newline="\n") as f:
            f.write(mutado)
        shutil.copyfile(ruta_verificador, ruta_copia)
        rc, salida = _ejecutar_verificador(ruta_copia, ruta_mutada)
        try:
            recibo_mutado = json.loads(mutado)
            fallos = verificar_recibo(recibo_mutado)
        except ValueError:
            fallos = ["JSON mutado ilegible"]
    if rc != 1:
        _salida("RC 1: el verificador autonomo no detecto la mutacion (RC %d)"
                % rc)
        return 1
    if not any("sha256" in fallo for fallo in fallos):
        _salida("RC 1: la verificacion en proceso no detecto el sha256")
        return 1
    _salida("RC 0: mutacion de 1 byte detectada por ambas vias")
    return 0


def exportar_fixtures(directorio):
    os.makedirs(directorio, exist_ok=True)
    for entrada in construir_circuitos_binarios():
        nombre = entrada["nombre"]
        ruta_r1cs = os.path.join(directorio, nombre + ".r1cs")
        ruta_sym = os.path.join(directorio, nombre + ".sym")
        ruta_wtns = os.path.join(directorio, nombre + ".wtns")
        with open(ruta_r1cs, "wb") as f:
            f.write(bytes.fromhex(entrada["r1cs_hex"]))
        with open(ruta_sym, "w", encoding="utf-8", newline="\n") as f:
            f.write(entrada["sym"])
        with open(ruta_wtns, "wb") as f:
            f.write(bytes.fromhex(entrada["wtns_hex"]))
        _salida("generado: %s" % ruta_r1cs)
        _salida("generado: %s" % ruta_sym)
        _salida("generado: %s" % ruta_wtns)
    return 0


def inspeccionar(ruta_r1cs, ruta_sym=None, texto_witness=None,
                 como_json=False, ruta_wtns=None):
    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
    except OSError:
        _salida("RC 1: no se pudo leer %s" % ruta_r1cs)
        return 1
    try:
        texto_sym = None
        if ruta_sym is not None:
            with open(ruta_sym, "r", encoding="utf-8") as f:
                texto_sym = f.read()
        wtns_datos = None
        if ruta_wtns is not None:
            with open(ruta_wtns, "rb") as f:
                wtns_datos = f.read()
        witness = leer_witness(texto_witness)
        resumen = resumen_inspeccion(datos, texto_sym, witness, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        if resumen["witness"] is not None and not resumen["witness"]["valido"]:
            return 1
        return 0
    _salida("formato: %s (version %d)" % (resumen["formato"],
                                          resumen["version"]))
    _salida("  p: %d" % resumen["p"])
    _salida("  field_size: %d bytes" % resumen["field_size"])
    _salida("  cables: %d (publicos: %d, privados: %d, intermedios: %d)"
            % (resumen["n_wires"],
               1 + resumen["n_pub_out"] + resumen["n_pub_in"],
               resumen["n_prv_in"], resumen["n_intermedios"]))
    _salida("  labels: %d" % resumen["n_labels"])
    _salida("  restricciones: %d" % resumen["n_constraints"])
    _salida("  sha256: %s" % resumen["r1cs_sha256"])
    if resumen["simbolos"] is not None:
        _salida("  senales: %d" % len(resumen["simbolos"]))
        for simbolo in resumen["simbolos"]:
            _salida("    %d -> cable %d: %s"
                    % (simbolo["id"], simbolo["wire"], simbolo["nombre"]))
    if resumen["wtns"] is not None:
        _salida("  wtns: %s (%d valores, sha256 %s)"
                % (resumen["wtns"]["formato"],
                   resumen["wtns"]["n_witness"],
                   resumen["wtns"]["sha256"]))
    if resumen["witness"] is not None:
        _salida("  witness valido: %s" % resumen["witness"]["valido"])
        _salida("  rango jacobiano: %d" % resumen["rango_jacobiano"])
        _salida("  dimension tangente: %d"
                % resumen["dimension_tangente"])
    else:
        _salida("  witness: no provisto (sin rango tangente)")
    if resumen["witness"] is not None and not resumen["witness"]["valido"]:
        _salida("RC 1: el testigo no satisface el circuito")
        return 1
    return 0


def podar_r1cs(ruta_r1cs, ruta_sym=None, ruta_wtns=None, ruta_salida=None,
               como_json=False):
    """H_ZK_22: poda un ``.r1cs`` conservando testigo e ideal."""
    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        sym_datos = None
        if ruta_sym is not None:
            with open(ruta_sym, "rb") as f:
                sym_datos = f.read()
        wtns_datos = None
        if ruta_wtns is not None:
            with open(ruta_wtns, "rb") as f:
                wtns_datos = f.read()
        resultado = podar_r1cs_binario(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    if ruta_salida is not None:
        try:
            with open(ruta_salida, "wb") as f:
                f.write(resultado["r1cs_podado_bytes"])
        except OSError as error:
            _salida("RC 1: no se pudo escribir %s: %s"
                    % (ruta_salida, error))
            return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "m_antes": resultado["m_antes"],
        "m_despues": resultado["m_despues"],
        "indices_activos": resultado["indices_activos"],
        "eliminados": resultado["eliminados"],
        "ideal_igual": resultado["ideal_igual"],
        "hilbert_igual": resultado["hilbert_igual"],
        "multiplicidad": resultado["multiplicidad"],
        "multiplicidad_igual": resultado["multiplicidad_igual"],
        "testigo_original_valido": resultado["testigo_original_valido"],
        "testigo_podado_valido": resultado["testigo_podado_valido"],
        "frontera_equivalente": resultado["frontera_equivalente"],
        "r1cs_original_sha256": resultado["r1cs_original_sha256"],
        "r1cs_podado_sha256": resultado["r1cs_podado_sha256"],
        "r1cs_podado_parseado": resultado["r1cs_podado_parseado"],
        "verificado": resultado["verificado"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return 0
    _salida("poda: %d -> %d restricciones" % (resultado["m_antes"],
                                              resultado["m_despues"]))
    _salida("  eliminados: %s"
            % [registro["indice"] for registro in resultado["eliminados"]])
    _salida("  ideal igual: %s" % resultado["ideal_igual"])
    _salida("  Hilbert igual: %s (e = %d)"
            % (resultado["hilbert_igual"], resultado["multiplicidad"]))
    if wtns_datos is not None:
        _salida("  testigo original/podado: %s/%s"
                % (resultado["testigo_original_valido"],
                   resultado["testigo_podado_valido"]))
    _salida("  frontera equivalente: %s"
            % resultado["frontera_equivalente"])
    _salida("  sha256 podado: %s" % resultado["r1cs_podado_sha256"])
    if ruta_salida is not None:
        _salida("generado: %s" % ruta_salida)
    return 0


def auditar_r1cs(ruta_r1cs, ruta_sym, ruta_wtns, salida, publicas=None,
                 ruta_forjado=None, como_json=False):
    """H_ZK_24: audita ambiguedad de salida y forja un testigo si aplica."""
    from .r1cs_binario import auditar_r1cs_binario

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        sym_datos = None
        if ruta_sym is not None:
            with open(ruta_sym, "rb") as f:
                sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        if isinstance(salida, str) and salida.isdigit():
            salida = int(salida)
        if publicas is not None:
            publicas = [int(v) if v.strip().isdigit() else v.strip()
                        for v in publicas.split(",") if v.strip()]
        resultado = auditar_r1cs_binario(
            datos, sym_datos, wtns_datos, salida, publicas)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    if resultado["clasificacion"] == "vulnerable_forjable":
        if ruta_forjado is not None:
            try:
                with open(ruta_forjado, "wb") as f:
                    f.write(bytes.fromhex(resultado["wtns_forjado_hex"]))
            except OSError as error:
                _salida("RC 1: no se pudo escribir %s: %s"
                        % (ruta_forjado, error))
                return 1
        codigo = 2
    else:
        codigo = 0
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "var_salida": resultado["var_salida"],
        "nombre_salida": resultado["nombre_salida"],
        "variables_publicas": resultado["variables_publicas"],
        "asignaciones_publicas": resultado["asignaciones_publicas"],
        "restantes": resultado["restantes"],
        "m_out_univariado": resultado["m_out_univariado"],
        "valores_salida": resultado["valores_salida"],
        "num_valores_salida": resultado["num_valores_salida"],
        "ambiguedad_de_salida": resultado["ambiguedad_de_salida"],
        "dimension_krull": resultado["dimension_krull"],
        "multiplicidad": resultado["multiplicidad"],
        "jacobiano_rango": resultado["jacobiano"]["rango"],
        "clasificacion": resultado["clasificacion"],
        "seguro": resultado["seguro"],
        "testigo_original_valido": resultado["testigo_valido"],
        "testigo_forjado": resultado["testigo_forjado"],
        "num_testigos_forjados": resultado["num_testigos_forjados"],
        "forjado_reparsea": resultado["forjado_reparsea"],
        "forjado_satisface_r1cs": resultado["forjado_satisface_r1cs"],
        "wtns_forjado_sha256": resultado["wtns_forjado_sha256"],
        "r1cs_sha256": resultado["r1cs_sha256"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return codigo
    _salida("auditoria binaria: %s" % resultado["clasificacion"])
    _salida("  salida %s (%s); publicas %s"
            % (resultado["var_salida"],
               resultado["nombre_salida"] or "sin nombre",
               resultado["variables_publicas"]))
    _salida("  m_out grado %d; valores %s"
            % (len(resultado["m_out_univariado"]) - 1,
               resultado["valores_salida"]
               if resultado["valores_salida"] is not None
               else "infinitos"))
    _salida("  dim Krull %d; multiplicidad %s; rango Jacobiano %d"
            % (resultado["dimension_krull"], resultado["multiplicidad"],
               resultado["jacobiano"]["rango"]))
    if resultado["clasificacion"] == "vulnerable_forjable":
        _salida("  forja: %s" % resultado["testigo_forjado"])
        _salida("  .wtns forjado: %s"
                % resultado["wtns_forjado_sha256"])
        if ruta_forjado is not None:
            _salida("generado: %s" % ruta_forjado)
    return codigo


def auditar_energia_r1cs(ruta_r1cs, ruta_sym, ruta_wtns, como_json=False):
    """H_ZK_32: audita la conservacion de energia de una micro-red R1CS."""
    from .r1cs_binario import auditar_energia_r1cs as _auditar

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de energia exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "residuos": resultado["residuos"],
        "energia_original_valida": resultado["energia_original_valida"],
        "valores_salida": resultado["valores_salida"],
        "num_valores_salida": resultado["num_valores_salida"],
        "num_testigos_forjados": resultado["num_testigos_forjados"],
        "forjado_satisface_r1cs": resultado["forjado_satisface_r1cs"],
        "testigo_forjado": resultado["testigo_forjado"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "balance_fantasma": resultado["balance_fantasma"],
        "energia_fantasma": resultado["energia_fantasma"],
        "clasificacion": resultado["clasificacion"],
        "conservacion_energetica": resultado["conservacion_energetica"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria de energia: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  residuos: joule %d, entrega %d, medida %d, balance %d"
            % (resultado["residuos"]["joule"],
               resultado["residuos"]["entrega"],
               resultado["residuos"]["medida"],
               resultado["residuos"]["balance"]))
    _salida("  energia original valida: %s"
            % resultado["energia_original_valida"])
    _salida("  valores de P_load: %s"
            % (resultado["valores_salida"]
               if resultado["valores_salida"] is not None
               else "infinitos"))
    if resultado["clasificacion"] == "vulnerable_forjable":
        _salida("  forja: %s" % resultado["testigo_forjado"])
        _salida("  balance fantasma: %s" % resultado["balance_fantasma"])
        _salida("  .wtns forjado: %s" % resultado["wtns_forjado_hex"])
    return resultado["rc"]


def auditar_flujo_malla_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                             como_json=False):
    """H_ZK_34: audita el flujo de malla Thomson de un R1CS binario."""
    from .r1cs_binario import auditar_flujo_malla_r1cs as _auditar

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de malla exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "residuos": resultado["residuos"],
        "corrientes_originales": resultado["corrientes_originales"],
        "potencia_original": resultado["potencia_original"],
        "flujo_original_valido": resultado["flujo_original_valido"],
        "kvl_sellada": resultado["kvl_sellada"],
        "formas_ciclo": resultado["formas_ciclo"],
        "dimension_krull": resultado["dimension_krull"],
        "multiplicidad": resultado["multiplicidad"],
        "testigo_forjado": resultado["testigo_forjado"],
        "corriente_forjada": resultado["corriente_forjada"],
        "potencia_forjada": resultado["potencia_forjada"],
        "disipacion_extra": resultado["disipacion_extra"],
        "corriente_circulante": resultado["corriente_circulante"],
        "hay_corriente_circulante": resultado["hay_corriente_circulante"],
        "forjado_satisface_r1cs": resultado["forjado_satisface_r1cs"],
        "num_testigos_forjados": resultado["num_testigos_forjados"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria de flujo de malla: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  KCL: %s; Joule: %d; KVL: %s"
            % (resultado["residuos"]["kcl"], resultado["residuos"]["joule"],
               resultado["residuos"]["kvl"]))
    _salida("  corrientes originales: %s; P = %d"
            % (resultado["corrientes_originales"],
               resultado["potencia_original"]))
    _salida("  KVL sellada por el ideal: %s; dim Krull %d; mult %s"
            % (resultado["kvl_sellada"], resultado["dimension_krull"],
               resultado["multiplicidad"]))
    if resultado["hay_corriente_circulante"]:
        _salida("  ciclo fantasma: %s"
                % resultado["corriente_circulante"]["delta"])
        _salida("  corrientes forjadas: %s; P = %d (+%d)"
                % (resultado["corriente_forjada"],
                   resultado["potencia_forjada"],
                   resultado["disipacion_extra"]))
        _salida("  .wtns forjado: %s" % resultado["wtns_forjado_hex"])
    return resultado["rc"]

def auditar_estrella_triangulo_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                                    como_json=False):
    """H_ZK_36: audita la condensacion delta-estrella de un R1CS binario."""
    from .r1cs_binario import (auditar_estrella_triangulo_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria delta-estrella exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "residuos": resultado["residuos"],
        "conductancias_originales": resultado["conductancias_originales"],
        "productos_originales": resultado["productos_originales"],
        "potencia_original": resultado["potencia_original"],
        "original_valido": resultado["original_valido"],
        "kennelly_sellada": resultado["kennelly_sellada"],
        "dimension_krull": resultado["dimension_krull"],
        "multiplicidad": resultado["multiplicidad"],
        "testigo_forjado": resultado["testigo_forjado"],
        "potencia_forjada": resultado["potencia_forjada"],
        "diferencia_potencia": resultado["diferencia_potencia"],
        "hay_forja": resultado["hay_forja"],
        "forjado_satisface_r1cs": resultado["forjado_satisface_r1cs"],
        "num_testigos_forjados": resultado["num_testigos_forjados"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria delta-estrella: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  conductancias: %s; productos: %s; P = %d"
            % (resultado["conductancias_originales"],
               resultado["productos_originales"],
               resultado["potencia_original"]))
    _salida("  Kennelly sellada por el ideal: %s; dim Krull %d; mult %s"
            % (resultado["kennelly_sellada"], resultado["dimension_krull"],
               resultado["multiplicidad"]))
    if resultado["hay_forja"]:
        _salida("  triangulo forjado: %s"
                % resultado["testigo_forjado"][2:5])
        _salida("  potencia forjada: %d (+%d)"
                % (resultado["potencia_forjada"],
                   resultado["diferencia_potencia"]))
        _salida("  .wtns forjado: %s" % resultado["wtns_forjado_hex"])
    return resultado["rc"]


def auditar_simanzik_whitney_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                                  como_json=False):
    """H_ZK_38: audita la red K4 de Schur de un R1CS binario."""
    from .r1cs_binario import (auditar_simanzik_whitney_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de Schur exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "residuos": resultado["residuos"],
        "conductancias_originales": resultado["conductancias_originales"],
        "det_original": resultado["det_original"],
        "L_II_original": resultado["L_II_original"],
        "rango_L_II": resultado["rango_L_II"],
        "nulidad_L_II": resultado["nulidad_L_II"],
        "potencia_disipada": resultado["potencia_disipada"],
        "bezout_en_generadores": resultado["bezout_en_generadores"],
        "bezout_en_span": resultado["bezout_en_span"],
        "bezout_sellado": resultado["bezout_sellado"],
        "certificado_bezout": resultado["certificado_bezout"],
        "dimension_fibra_schur": resultado["dimension_fibra_schur"],
        "multiplicidad_schur": resultado["multiplicidad_schur"],
        "testigo_resonante": resultado["testigo_resonante"],
        "residuos_resonante": resultado["residuos_resonante"],
        "hay_resonancia": resultado["hay_resonancia"],
        "resonante_satisface_r1cs": resultado["resonante_satisface_r1cs"],
        "frontera_invariante": resultado["frontera_invariante"],
        "internos_distintos": resultado["internos_distintos"],
        "num_testigos_resonantes": resultado["num_testigos_resonantes"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Simanzik-Kirchhoff/Whitney: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  conductancias: %s; det(L_II) = %d; rango %d; nulidad %d"
            % (resultado["conductancias_originales"],
               resultado["det_original"], resultado["rango_L_II"],
               resultado["nulidad_L_II"]))
    _salida("  Bezout en el ideal: %s; certificado: %s; potencia %d"
            % (resultado["bezout_sellado"],
               resultado["certificado_bezout"],
               resultado["potencia_disipada"]))
    if resultado["hay_resonancia"]:
        residuos = resultado["residuos_resonante"]
        _salida("  resonancia: det = %d, nucleo %s, imagen en puertos %s"
                % (residuos["det_testigo"], residuos["nucleo_L_II"],
                   residuos["imagen_puertos"]))
        _salida("  frontera invariante: %s; estado interno maleable: %s"
                % (resultado["frontera_invariante"],
                   resultado["internos_distintos"]))
        _salida("  .wtns resonante: %s"
                % resultado["wtns_resonante_hex"])
    return resultado["rc"]


def auditar_tutte_flujos_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                              como_json=False):
    """H_ZK_40: audita flujos sin ceros de un R1CS binario."""
    from .r1cs_binario import auditar_tutte_flujos_r1cs as _auditar

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de flujos exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "aristas": resultado["aristas"],
        "rango_incidencia": resultado["rango_incidencia"],
        "dimension_ciclos": resultado["dimension_ciclos"],
        "flujos_originales": resultado["flujos_originales"],
        "inversos_originales": resultado["inversos_originales"],
        "residuos": resultado["residuos"],
        "flujo_sin_ceros": resultado["flujo_sin_ceros"],
        "num_ceros": resultado["num_ceros"],
        "sellos_bezout": resultado["sellos_bezout"],
        "bezout_sellado": resultado["bezout_sellado"],
        "certificado_bezout": resultado["certificado_bezout"],
        "testigo_forjado": resultado["testigo_forjado"],
        "residuos_forjado": resultado["residuos_forjado"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "hay_forja": resultado["hay_forja"],
        "num_aristas_muertas": resultado["num_aristas_muertas"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/flujos F_p: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  flujos: %s; ceros %d; rango incidencia %d; ciclos %d"
            % (resultado["flujos_originales"], resultado["num_ceros"],
               resultado["rango_incidencia"],
               resultado["dimension_ciclos"]))
    _salida("  Bezout por arista: %s; certificado: %s"
            % (resultado["bezout_sellado"],
               resultado["certificado_bezout"]))
    if resultado["hay_forja"]:
        residuos = resultado["residuos_forjado"]
        _salida("  flujo forjado: %s; KCL %s; ceros %d"
                % (residuos["flujos"], residuos["kcl_valida"],
                   residuos["num_ceros"]))
        _salida("  .wtns forjado: %s" % resultado["wtns_forjado_hex"])
    return resultado["rc"]


def auditar_tutte_coloracion_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                                  como_json=False):
    """H_ZK_42: audita la coloracion propia de un R1CS binario."""
    from .r1cs_binario import auditar_tutte_coloracion_r1cs as _auditar

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de coloracion exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "aristas": resultado["aristas"],
        "coloraciones_propias": resultado["coloraciones_propias"],
        "colores_originales": resultado["colores_originales"],
        "deltas_originales": resultado["deltas_originales"],
        "residuos": resultado["residuos"],
        "coloracion_propia": resultado["coloracion_propia"],
        "aristas_monocromaticas": resultado["aristas_monocromaticas"],
        "num_colores_distintos": resultado["num_colores_distintos"],
        "sellos_bezout": resultado["sellos_bezout"],
        "bezout_sellado": resultado["bezout_sellado"],
        "certificado_bezout": resultado["certificado_bezout"],
        "testigo_forjado": resultado["testigo_forjado"],
        "residuos_forjado": resultado["residuos_forjado"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "hay_forja": resultado["hay_forja"],
        "num_aristas_muertas": resultado["num_aristas_muertas"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/coloracion: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  colores: %s; monocromaticas %d; colores distintos %d"
            % (resultado["colores_originales"],
               resultado["aristas_monocromaticas"],
               resultado["num_colores_distintos"]))
    _salida("  Bezout por arista: %s; certificado: %s"
            % (resultado["bezout_sellado"],
               resultado["certificado_bezout"]))
    if resultado["hay_forja"]:
        residuos = resultado["residuos_forjado"]
        _salida("  coloracion forjada: %s; monocromaticas %d; colores "
                "distintos %d"
                % (residuos["colores"],
                   residuos["aristas_monocromaticas"],
                   residuos["num_colores_distintos"]))
        _salida("  .wtns forjado: %s" % resultado["wtns_forjado_hex"])
    return resultado["rc"]


def auditar_tutte_conectividad_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                                    como_json=False):
    """H_ZK_45: audita la conectividad de un R1CS binario sobre K4."""
    from .r1cs_binario import auditar_tutte_conectividad_r1cs as _auditar

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de conectividad exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "aristas": resultado["aristas"],
        "nodos": resultado["nodos"],
        "suministro": resultado["suministro"],
        "seleccion_original": resultado["seleccion_original"],
        "flujos_originales": resultado["flujos_originales"],
        "balance": resultado["balance"],
        "aristas_elegidas": resultado["aristas_elegidas"],
        "componentes": resultado["componentes"],
        "conectado": resultado["conectado"],
        "soporte_flujo": resultado["soporte_flujo"],
        "aristas_fantasma": resultado["aristas_fantasma"],
        "sellos_activacion": resultado["sellos_activacion"],
        "activacion_sellada": resultado["activacion_sellada"],
        "certificado_conectividad": resultado["certificado_conectividad"],
        "testigo_forjado": resultado["testigo_forjado"],
        "residuos_forjado": resultado["residuos_forjado"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "hay_forja": resultado["hay_forja"],
        "num_aristas_fantasma": resultado["num_aristas_fantasma"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/conectividad: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  seleccion: %s; flujos %s; componentes %d"
            % (resultado["seleccion_original"], resultado["flujos_originales"],
               resultado["componentes"]))
    _salida("  activacion por arista: %s; certificado: %s"
            % (resultado["activacion_sellada"],
               resultado["certificado_conectividad"]))
    if resultado["hay_forja"]:
        residuos = resultado["residuos_forjado"]
        _salida("  conectividad forjada: seleccion %s; flujos %s; "
                "componentes %d; fantasma %d"
                % (residuos["seleccion"], residuos["flujos"],
                   residuos["componentes"],
                   len(residuos["aristas_fantasma"])))
        _salida("  .wtns forjado: %s" % resultado["wtns_forjado_hex"])
    return resultado["rc"]


def auditar_tutte_flujo_sin_ceros_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                                       como_json=False):
    """H_ZK_48: audita el flujo mod 4 sin ceros de un R1CS binario."""
    from .r1cs_binario import (
        auditar_tutte_flujo_sin_ceros_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de flujo exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "aristas": resultado["aristas"],
        "nodos": resultado["nodos"],
        "flujos_originales": resultado["flujos_originales"],
        "booleanos": resultado["booleanos"],
        "kcl": resultado["kcl"],
        "kcl_mod4_valido": resultado["kcl_mod4_valido"],
        "flujos_sin_ceros": resultado["flujos_sin_ceros"],
        "aristas_cero": resultado["aristas_cero"],
        "sellos_no_cero": resultado["sellos_no_cero"],
        "sellos_presentes": resultado["sellos_presentes"],
        "certificado_flujo_sin_ceros":
            resultado["certificado_flujo_sin_ceros"],
        "testigo_forjado": resultado["testigo_forjado"],
        "residuos_forjado": resultado["residuos_forjado"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "wtns_forjado_sha256": resultado["wtns_forjado_sha256"],
        "hay_forja": resultado["hay_forja"],
        "num_flujos_cero": resultado["num_flujos_cero"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/flujo sin ceros: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  flujos: %s; booleanos %s; KCL mod 4: %s"
            % (resultado["flujos_originales"], resultado["booleanos"],
               resultado["kcl_mod4_valido"]))
    _salida("  sellos de no cero: %s; certificado: %s"
            % (resultado["sellos_presentes"],
               resultado["certificado_flujo_sin_ceros"]))
    if resultado["hay_forja"]:
        residuos = resultado["residuos_forjado"]
        _salida("  flujo forjado: %s; aristas cero %d"
                % (residuos["flujos"], len(residuos["aristas_cero"])))
        _salida("  .wtns forjado: %s" % resultado["wtns_forjado_hex"])
    return resultado["rc"]


def auditar_tutte_dag_aciclico_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                                    como_json=False):
    """H_ZK_51: audita las orientaciones aciclicas de un R1CS binario."""
    from .r1cs_binario import (
        auditar_tutte_dag_aciclico_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de orientaciones exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "aristas": resultado["aristas"],
        "nodos": resultado["nodos"],
        "orientaciones_originales": resultado["orientaciones_originales"],
        "potenciales_originales": resultado["potenciales_originales"],
        "holguras_originales": resultado["holguras_originales"],
        "booleanos_o_u": resultado["booleanos_o_u"],
        "booleanos_d": resultado["booleanos_d"],
        "monotonia_valida": resultado["monotonia_valida"],
        "orientacion_aciclica": resultado["orientacion_aciclica"],
        "orientaciones_aciclicas": resultado["orientaciones_aciclicas"],
        "tutte_k4_2_0": resultado["tutte_k4_2_0"],
        "orientaciones_iguales_tutte":
            resultado["orientaciones_iguales_tutte"],
        "sellos_holgura": resultado["sellos_holgura"],
        "sellos_presentes": resultado["sellos_presentes"],
        "certificado_dag_aciclico": resultado["certificado_dag_aciclico"],
        "testigo_forjado": resultado["testigo_forjado"],
        "residuos_forjado": resultado["residuos_forjado"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "wtns_forjado_sha256": resultado["wtns_forjado_sha256"],
        "hay_forja": resultado["hay_forja"],
        "num_holguras_negativas": resultado["num_holguras_negativas"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/DAG aciclico: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  orientacion: %s; potenciales: %s; holguras: %s"
            % (resultado["orientaciones_originales"],
               resultado["potenciales_originales"],
               resultado["holguras_originales"]))
    _salida("  aciclica: %s; orientaciones: %d = T_K4(2,0): %d"
            % (resultado["orientacion_aciclica"],
               resultado["orientaciones_aciclicas"],
               resultado["tutte_k4_2_0"]))
    _salida("  sellos booleanos: %s; certificado: %s"
            % (resultado["sellos_presentes"],
               resultado["certificado_dag_aciclico"]))
    if resultado["hay_forja"]:
        residuos = resultado["residuos_forjado"]
        _salida("  ciclo forjado: %s; holguras negativas %d"
                % (residuos["orientaciones"],
                   residuos["holguras_negativas"]))
        _salida("  .wtns forjado: %s" % resultado["wtns_forjado_hex"])
    return resultado["rc"]


def auditar_tutte_bipolar_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                               como_json=False):
    """H_ZK_54: audita las orientaciones bipolares de un R1CS binario."""
    from .r1cs_binario import (
        auditar_tutte_bipolar_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria bipolar exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "aristas": resultado["aristas"],
        "nodos": resultado["nodos"],
        "orientaciones_originales": resultado["orientaciones_originales"],
        "potenciales_originales": resultado["potenciales_originales"],
        "holguras_originales": resultado["holguras_originales"],
        "booleanos_o_u": resultado["booleanos_o_u"],
        "booleanos_d": resultado["booleanos_d"],
        "monotonia_valida": resultado["monotonia_valida"],
        "holguras_en_rango": resultado["holguras_en_rango"],
        "orientacion_aciclica": resultado["orientacion_aciclica"],
        "fuentes": resultado["fuentes"],
        "sumideros": resultado["sumideros"],
        "bipolar_0_3": resultado["bipolar_0_3"],
        "orientaciones_bipolares_0_3":
            resultado["orientaciones_bipolares_0_3"],
        "beta_k4": resultado["beta_k4"],
        "bipolares_iguales_beta": resultado["bipolares_iguales_beta"],
        "compuertas_no_excluyen_bipolares":
            resultado["compuertas_no_excluyen_bipolares"],
        "sellos_holgura": resultado["sellos_holgura"],
        "sellos_d_presentes": resultado["sellos_d_presentes"],
        "anclas_u0": resultado["anclas_u0"],
        "anclas_presentes": resultado["anclas_presentes"],
        "compuertas": resultado["compuertas"],
        "compuertas_presentes": resultado["compuertas_presentes"],
        "certificado_bipolar": resultado["certificado_bipolar"],
        "familia_falla": resultado["familia_falla"],
        "testigo_forjado": resultado["testigo_forjado"],
        "residuos_forjado": resultado["residuos_forjado"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "wtns_forjado_sha256": resultado["wtns_forjado_sha256"],
        "hay_forja": resultado["hay_forja"],
        "num_holguras_negativas": resultado["num_holguras_negativas"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/bipolar: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  orientacion: %s; potenciales: %s; holguras: %s"
            % (resultado["orientaciones_originales"],
               resultado["potenciales_originales"],
               resultado["holguras_originales"]))
    _salida("  fuentes: %s; sumideros: %s; bipolar (0,3): %s"
            % (resultado["fuentes"], resultado["sumideros"],
               resultado["bipolar_0_3"]))
    _salida("  bipolares (0,3): %d = beta(K4): %d"
            % (resultado["orientaciones_bipolares_0_3"],
               resultado["beta_k4"]))
    _salida("  sellos d: %s; anclas: %s; compuertas: %s"
            % (resultado["sellos_d_presentes"],
               resultado["anclas_presentes"],
               resultado["compuertas_presentes"]))
    if resultado["hay_forja"]:
        residuos = resultado["residuos_forjado"]
        _salida("  forja: %s con u = %s; fuente %s, sumidero %s"
                % (residuos["orientaciones"], residuos["potenciales"],
                   residuos["fuentes"], residuos["sumideros"]))
        _salida("  .wtns forjado: %s" % resultado["wtns_forjado_hex"])
    return resultado["rc"]


def auditar_tutte_calibre_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                               como_json=False):
    """H_ZK_57: audita la fijacion de calibre de un R1CS binario."""
    from .r1cs_binario import (
        auditar_tutte_calibre_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de calibre exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "cables": resultado["cables"],
        "aristas": resultado["aristas"],
        "nodos": resultado["nodos"],
        "orientaciones_originales": resultado["orientaciones_originales"],
        "potenciales_originales": resultado["potenciales_originales"],
        "holguras_originales": resultado["holguras_originales"],
        "deltas_originales": resultado["deltas_originales"],
        "booleanos_o_u": resultado["booleanos_o_u"],
        "booleanos_d": resultado["booleanos_d"],
        "booleanos_delta": resultado["booleanos_delta"],
        "monotonia_valida": resultado["monotonia_valida"],
        "holguras_en_rango": resultado["holguras_en_rango"],
        "orientacion_aciclica": resultado["orientacion_aciclica"],
        "fuentes": resultado["fuentes"],
        "sumideros": resultado["sumideros"],
        "bipolar_0_3": resultado["bipolar_0_3"],
        "calibre": resultado["calibre"],
        "calibre_presente": resultado["calibre_presente"],
        "calibre_residuo": resultado["calibre_residuo"],
        "calibre_valido": resultado["calibre_valido"],
        "n_modelos": resultado["n_modelos"],
        "n_modelos_esperados": resultado["n_modelos_esperados"],
        "testigos_modelos": resultado["testigos_modelos"],
        "testigo_canonico": resultado["testigo_canonico"],
        "certificado_calibre": resultado["certificado_calibre"],
        "familia_falla": resultado["familia_falla"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/calibre: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  orientacion: %s; potenciales: %s; delta: %s"
            % (resultado["orientaciones_originales"],
               resultado["potenciales_originales"],
               resultado["deltas_originales"]))
    _salida("  calibre presente: %s; residuo: %d; valido: %s"
            % (resultado["calibre_presente"], resultado["calibre_residuo"],
               resultado["calibre_valido"]))
    _salida("  modelos: %d (esperados %d); testigo canonico: %s"
            % (resultado["n_modelos"], resultado["n_modelos_esperados"],
               resultado["testigo_canonico"]))
    return resultado["rc"]


def auditar_tutte_flujo_v4_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                                como_json=False):
    """H_ZK_60: audita el flujo sobre V4 de K4 en un R1CS binario."""
    from .r1cs_binario import (
        auditar_tutte_flujo_v4_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de flujo V4 exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "aristas": resultado["aristas"],
        "nodos": resultado["nodos"],
        "flujos_originales": resultado["flujos_originales"],
        "booleanos": resultado["booleanos"],
        "paridad_valida": resultado["paridad_valida"],
        "flujos_sin_ceros": resultado["flujos_sin_ceros"],
        "compuertas_presentes": resultado["compuertas_presentes"],
        "certificado_flujo_v4": resultado["certificado_flujo_v4"],
        "n_modelos": resultado["n_modelos"],
        "n_modelos_esperados": resultado["n_modelos_esperados"],
        "hay_forja": resultado["hay_forja"],
        "num_flujos_cero": resultado["num_flujos_cero"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "rango_jacobiano_fp": resultado["rango_jacobiano_fp"],
        "grados_libertad_locales": resultado["grados_libertad_locales"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/flujo V4: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  flujos: %s; sin ceros: %s; paridad: %s"
            % (resultado["flujos_originales"],
               resultado["flujos_sin_ceros"],
               resultado["paridad_valida"]))
    _salida("  compuertas no cero: %s; modelos: %d (esperados %d)"
            % (resultado["compuertas_presentes"], resultado["n_modelos"],
               resultado["n_modelos_esperados"]))
    _salida("  jacobiano F_p: rango %d; grados de libertad %d"
            % (resultado["rango_jacobiano_fp"],
               resultado["grados_libertad_locales"]))
    if resultado["hay_forja"]:
        _salida("  forja con %d arista(s) cero; .wtns forjado: %s"
                % (resultado["num_flujos_cero"],
                   resultado["wtns_forjado_hex"]))
    return resultado["rc"]


def auditar_tutte_ciclos_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                              como_json=False):
    """H_ZK_63: audita el espacio de ciclos F2 de K4 en un R1CS binario."""
    from .r1cs_binario import (
        auditar_tutte_ciclos_f2_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de ciclos F2 exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "aristas": resultado["aristas"],
        "nodos": resultado["nodos"],
        "z_originales": resultado["z_originales"],
        "c_originales": resultado["c_originales"],
        "booleanas": resultado["booleanas"],
        "booleanas_completas": resultado["booleanas_completas"],
        "paridad_valida": resultado["paridad_valida"],
        "en_kernel_f2": resultado["en_kernel_f2"],
        "z_no_binarios": resultado["z_no_binarios"],
        "certificado_ciclos_f2": resultado["certificado_ciclos_f2"],
        "n_modelos": resultado["n_modelos"],
        "n_modelos_binarios": resultado["n_modelos_binarios"],
        "n_modelos_esperados": resultado["n_modelos_esperados"],
        "continuo": resultado["continuo"],
        "hay_forja": resultado["hay_forja"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "rango_jacobiano_fp": resultado["rango_jacobiano_fp"],
        "grados_libertad_locales": resultado["grados_libertad_locales"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/ciclos F2: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  z: %s; c: %s; booleanas completas: %s"
            % (resultado["z_originales"], resultado["c_originales"],
               resultado["booleanas_completas"]))
    _salida("  paridad: %s; en kernel F2: %s; z no binarios: %s"
            % (resultado["paridad_valida"], resultado["en_kernel_f2"],
               resultado["z_no_binarios"]))
    _salida("  modelos binarios: %d; continuo: %s"
            % (resultado["n_modelos_binarios"], resultado["continuo"]))
    _salida("  jacobiano F_p: rango %d; grados de libertad %d"
            % (resultado["rango_jacobiano_fp"],
               resultado["grados_libertad_locales"]))
    if resultado["hay_forja"]:
        _salida("  forja continua admitida; z no binario: %s"
                % (resultado["z_no_binarios"],))
    return resultado["rc"]


def auditar_tutte_biciclos_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                               como_json=False):
    """H_ZK_66: audita el espacio biciclico de K4 en un R1CS binario."""
    from .r1cs_binario import (
        auditar_tutte_biciclos_f2_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria de biciclos F2 exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "aristas": resultado["aristas"],
        "nodos": resultado["nodos"],
        "z_originales": resultado["z_originales"],
        "c_originales": resultado["c_originales"],
        "q_originales": resultado["q_originales"],
        "mascara_biciclo": resultado["mascara_biciclo"],
        "booleanas": resultado["booleanas"],
        "booleanas_completas": resultado["booleanas_completas"],
        "paridad_valida": resultado["paridad_valida"],
        "compuertas_validas": resultado["compuertas_validas"],
        "compuerta_t1": resultado["compuerta_t1"],
        "en_kernel_f2": resultado["en_kernel_f2"],
        "en_biciclos": resultado["en_biciclos"],
        "z_no_binarios": resultado["z_no_binarios"],
        "certificado_biciclos_f2": resultado["certificado_biciclos_f2"],
        "n_modelos": resultado["n_modelos"],
        "n_modelos_binarios": resultado["n_modelos_binarios"],
        "n_modelos_esperados": resultado["n_modelos_esperados"],
        "continuo": resultado["continuo"],
        "hay_forja": resultado["hay_forja"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "rango_jacobiano_fp": resultado["rango_jacobiano_fp"],
        "grados_libertad_locales": resultado["grados_libertad_locales"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/biciclos F2: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  z: %s; c: %s; q: %s; booleanas completas: %s"
            % (resultado["z_originales"], resultado["c_originales"],
               resultado["q_originales"],
               resultado["booleanas_completas"]))
    _salida("  paridad: %s; compuerta T1: %s; en B(K4): %s"
            % (resultado["paridad_valida"], resultado["compuerta_t1"],
               resultado["en_biciclos"]))
    _salida("  modelos binarios: %d; continuo: %s"
            % (resultado["n_modelos_binarios"], resultado["continuo"]))
    _salida("  jacobiano F_p: rango %d; grados de libertad %d"
            % (resultado["rango_jacobiano_fp"],
               resultado["grados_libertad_locales"]))
    if resultado["hay_forja"]:
        _salida("  forja continua admitida; z no binario: %s"
                % (resultado["z_no_binarios"],))
    return resultado["rc"]


def auditar_tutte_aciclico_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                                como_json=False):
    """H_ZK_69: audita las orientaciones aciclicas de K4 en un R1CS."""
    from .r1cs_binario import (
        auditar_tutte_aciclico_k4_r1cs as _auditar)

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError(
                "la auditoria de orientaciones aciclicas exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "aristas": resultado["aristas"],
        "nodos": resultado["nodos"],
        "d_originales": resultado["d_originales"],
        "u_originales": resultado["u_originales"],
        "booleanas": resultado["booleanas"],
        "booleanas_completas": resultado["booleanas_completas"],
        "compuertas": resultado["compuertas"],
        "compuertas_validas": resultado["compuertas_validas"],
        "compuerta_t3": resultado["compuerta_t3"],
        "aciclico": resultado["aciclico"],
        "orientacion": resultado["orientacion"],
        "d_no_binarios": resultado["d_no_binarios"],
        "certificado_aciclico": resultado["certificado_aciclico"],
        "n_modelos": resultado["n_modelos"],
        "n_modelos_binarios": resultado["n_modelos_binarios"],
        "n_modelos_esperados": resultado["n_modelos_esperados"],
        "continuo": resultado["continuo"],
        "hay_forja": resultado["hay_forja"],
        "wtns_forjado_hex": resultado["wtns_forjado_hex"],
        "rango_jacobiano_fp": resultado["rango_jacobiano_fp"],
        "grados_libertad_locales": resultado["grados_libertad_locales"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/orientaciones aciclicas: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  d: %s; u: %s; booleanas completas: %s"
            % (resultado["d_originales"], resultado["u_originales"],
               resultado["booleanas_completas"]))
    _salida("  compuertas: %s; aciclica: %s"
            % (resultado["compuertas_validas"], resultado["aciclico"]))
    _salida("  modelos binarios: %d; continuo: %s"
            % (resultado["n_modelos_binarios"], resultado["continuo"]))
    _salida("  jacobiano F_p: rango %d; grados de libertad %d"
            % (resultado["rango_jacobiano_fp"],
               resultado["grados_libertad_locales"]))
    if resultado["hay_forja"]:
        _salida("  forja admitida con el ciclo forjado")
    return resultado["rc"]


def auditar_laplaciano_r1cs(ruta_r1cs, ruta_sym, ruta_wtns,
                            como_json=False):
    """H_ZK_72: audita el laplaciano de K4 en un R1CS."""
    from .r1cs_binario import auditar_laplaciano_k4_r1cs as _auditar

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        if ruta_sym is None:
            raise ValueError("la auditoria del laplaciano exige --sym")
        with open(ruta_sym, "rb") as f:
            sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = _auditar(datos, sym_datos, wtns_datos)
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_constraints": resultado["n_constraints"],
        "laplaciano": resultado["laplaciano"],
        "nodos": resultado["nodos"],
        "inyeccion": resultado["inyeccion"],
        "inyeccion_entera": resultado["inyeccion_entera"],
        "filas": resultado["filas"],
        "calibre": resultado["calibre"],
        "calibre_valido": resultado["calibre_valido"],
        "potenciales": resultado["potenciales"],
        "residuos": resultado["residuos"],
        "conservacion": resultado["conservacion"],
        "flujo_total": resultado["flujo_total"],
        "factores_invariantes": resultado["factores_invariantes"],
        "orden_jacobiano": resultado["orden_jacobiano"],
        "torsion": resultado["torsion"],
        "preimagen_entera": resultado["preimagen_entera"],
        "falso_positivo_modular": resultado["falso_positivo_modular"],
        "rango_jacobiano_fp": resultado["rango_jacobiano_fp"],
        "grados_libertad_locales": resultado["grados_libertad_locales"],
        "n_modelos": resultado["n_modelos"],
        "n_modelos_esperados": resultado["n_modelos_esperados"],
        "continuo": resultado["continuo"],
        "hay_forja": resultado["hay_forja"],
        "certificado_laplaciano": resultado["certificado_laplaciano"],
        "clasificacion": resultado["clasificacion"],
        "rc": resultado["rc"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return resultado["rc"]
    _salida("auditoria Tutte/laplaciano de K4: %s (RC %d)"
            % (resultado["clasificacion"], resultado["rc"]))
    _salida("  calibre: %s (%s); inyeccion: %s"
            % (resultado["calibre"], resultado["calibre_valido"],
               resultado["inyeccion_entera"]))
    _salida("  conservacion: %s; residuos: %s"
            % (resultado["conservacion"], resultado["residuos"]))
    _salida("  jacobiano: SNF %s (orden %d, %s); preimagen entera: %s"
            % (resultado["factores_invariantes"],
               resultado["orden_jacobiano"], resultado["torsion"],
               resultado["preimagen_entera"]))
    _salida("  jacobiano F_p: rango %d; grados de libertad %d"
            % (resultado["rango_jacobiano_fp"],
               resultado["grados_libertad_locales"]))
    if resultado["falso_positivo_modular"]:
        _salida("  falso positivo modular: el testigo existe en F_p y no "
                "en Z")
    return resultado["rc"]


def auditar_lote_r1cs(directorio, salida_dir=None, como_json=False):
    """H_ZK_52: audita un lote de tripletas .r1cs/.sym/.wtns."""
    from .kit_auditoria import auditar_lote_r1cs as _auditar_lote

    if directorio is None:
        _salida("RC 1: --auditar-lote-r1cs requiere --dir")
        return 1
    try:
        resumen = _auditar_lote(directorio, salida_dir)
    except (OSError, ValueError, AssertionError) as error:
        _salida("RC 1: %s" % error)
        return 1
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
    else:
        _salida("lote de auditoria: %d fixtures; codigos %s"
                % (len(resumen["fixtures"]),
                   [entrada["rc"] for entrada in resumen["fixtures"]]))
        for entrada in resumen["fixtures"]:
            _salida("  %s: %s (RC %d)"
                    % (entrada["ruta"], entrada["clasificacion"],
                       entrada["rc"]))
        _salida("  resumen: %s; SARIF: %s"
                % (resumen["archivo_json"], resumen["archivo_sarif"]))
    return resumen["rc"]


def exportar_kit_auditoria(directorio):
    """H_ZK_49: escribe un kit B2B autocontenido y determinista."""
    from .kit_auditoria import exportar_kit_auditoria as _exportar

    if directorio is None:
        _salida("RC 1: --exportar-kit-auditoria requiere --salida-dir")
        return 1
    try:
        resumen = _exportar(directorio)
    except (OSError, ValueError, AssertionError) as error:
        _salida("RC 1: %s" % error)
        return 1
    _salida("kit de auditoria: %s (%d fixtures)"
            % (resumen["esquema"], len(resumen["fixtures"])))
    _salida("  ancla SHA256SUMS: %s" % resumen["ancla_sha256sums"])
    _salida("  ficheros: %d" % len(resumen["archivos"]))
    return 0


def verificar_kit_auditoria(directorio):
    """H_ZK_49: ejecuta el verificador autonomo del kit exportado."""
    from .kit_auditoria import verificar_kit_auditoria as _verificar

    if directorio is None:
        _salida("RC 1: --verificar-kit-auditoria requiere --dir")
        return 1
    try:
        return _verificar(directorio)
    except (OSError, ValueError) as error:
        _salida("RC 1: %s" % error)
        return 1


def _parsear_referencia(texto):
    """Convierte ``mod:cable`` en ``(mod, cable)`` o devuelve el texto."""
    if isinstance(texto, str) and ":" in texto:
        prefijo, resto = texto.split(":", 1)
        if prefijo.strip().isdigit():
            cable = resto.strip()
            if cable.lstrip("-").isdigit():
                cable = int(cable, 10)
            return (int(prefijo, 10), cable)
    if isinstance(texto, str) and texto.strip().lstrip("-").isdigit():
        return int(texto.strip(), 10)
    return texto


def _parsear_lista_referencias(texto):
    return [_parsear_referencia(parte)
            for parte in texto.split(",") if parte.strip()]


def _parsear_frontera(texto):
    pares = []
    for parte in texto.split(","):
        parte = parte.strip()
        if not parte:
            continue
        if ":" not in parte:
            raise ValueError("cada par de frontera usa el formato cable1:cable2")
        izquierda, derecha = parte.split(":", 1)
        izquierda, derecha = izquierda.strip(), derecha.strip()
        pares.append((
            int(izquierda) if izquierda.lstrip("-").isdigit() else izquierda,
            int(derecha) if derecha.lstrip("-").isdigit() else derecha))
    return pares


def _parsear_extremo_cadena(texto):
    """Convierte ``modulo:cable`` en ``(modulo, cable)``."""
    if ":" not in texto:
        raise ValueError("cada extremo usa el formato modulo:cable")
    modulo, cable = texto.split(":", 1)
    modulo = modulo.strip()
    cable = cable.strip()
    if not modulo.lstrip("-").isdigit():
        raise ValueError("el modulo debe ser un entero")
    cable = int(cable) if cable.lstrip("-").isdigit() else cable
    return (int(modulo, 10), cable)


def _parsear_frontera_cadena(texto):
    """Convierte ``m1:c1=m2:c2,...`` en pares de extremos."""
    pares = []
    for parte in texto.split(","):
        parte = parte.strip()
        if not parte:
            continue
        if "=" not in parte:
            raise ValueError("cada enlace usa el formato m1:c1=m2:c2")
        izquierda, derecha = parte.split("=", 1)
        pares.append((_parsear_extremo_cadena(izquierda),
                      _parsear_extremo_cadena(derecha)))
    return pares


def _escribir_artefactos_binarios(base, r1cs_hex, sym, wtns_hex):
    rutas = []
    for extension, datos in ((".r1cs", bytes.fromhex(r1cs_hex)),
                             (".sym", sym.encode("utf-8")),
                             (".wtns", bytes.fromhex(wtns_hex))):
        ruta = base + extension
        with open(ruta, "wb") as f:
            f.write(datos)
        rutas.append(ruta)
    return rutas


def blindar_is_zero(ruta_r1cs, ruta_sym, ruta_wtns, ruta_base=None,
                    salida="out", entrada="in", como_json=False):
    """H_ZK_26a: blinda un IsZero vulnerable y certifica salida unica."""
    from .r1cs_binario import blindar_is_zero_r1cs

    try:
        with open(ruta_r1cs, "rb") as f:
            datos = f.read()
        sym_datos = None
        if ruta_sym is not None:
            with open(ruta_sym, "rb") as f:
                sym_datos = f.read()
        with open(ruta_wtns, "rb") as f:
            wtns_datos = f.read()
        resultado = blindar_is_zero_r1cs(
            datos, sym_datos, wtns_datos, entrada, salida)
        rutas = []
        if ruta_base is not None:
            rutas = _escribir_artefactos_binarios(
                ruta_base, resultado["r1cs_hex"], resultado["sym"],
                resultado["wtns_hex"])
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido) as error:
        _salida("RC 1: %s" % error)
        return 1
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "cable_entrada": resultado["cable_entrada"],
        "cable_salida": resultado["cable_salida"],
        "cable_inv": resultado["cable_inv"],
        "n_wires": resultado["n_wires_blindado"],
        "n_constraints": resultado["n_constraints_blindado"],
        "inv": resultado["inv"],
        "testigo_blindado": resultado["testigo_blindado"],
        "clasificacion": resultado["clasificacion"],
        "valores_salida": resultado["valores_salida"],
        "num_valores_salida": resultado["num_valores_salida"],
        "num_testigos_forjados": resultado["num_testigos_forjados"],
        "r1cs_hex": resultado["r1cs_hex"],
        "sym": resultado["sym"],
        "wtns_hex": resultado["wtns_hex"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return 0
    _salida("blindaje IsZero: %s" % resultado["clasificacion"])
    _salida("  cables: in=%d out=%d inv=%d; inv=%d"
            % (resultado["cable_entrada"], resultado["cable_salida"],
               resultado["cable_inv"], resultado["inv"]))
    _salida("  salida unica: %s; forjas: %d"
            % (resultado["valores_salida"],
               resultado["num_testigos_forjados"]))
    for ruta in rutas:
        _salida("generado: %s" % ruta)
    return 0


def componer_r1cs(ruta_1, ruta_2, ruta_sym_1, ruta_wtns_1, ruta_sym_2,
                  ruta_wtns_2, frontera, salida, publicas=None,
                  ruta_base=None, como_json=False):
    """H_ZK_26b: compone dos modulos R1CS y audita la salida."""
    from .r1cs_binario import (FronteraInconsistente,
                               componer_y_auditar_r1cs)

    try:
        with open(ruta_1, "rb") as f:
            r1cs_1 = f.read()
        with open(ruta_2, "rb") as f:
            r1cs_2 = f.read()
        with open(ruta_wtns_1, "rb") as f:
            wtns_1 = f.read()
        with open(ruta_wtns_2, "rb") as f:
            wtns_2 = f.read()
        sym_1 = None
        if ruta_sym_1 is not None:
            with open(ruta_sym_1, "rb") as f:
                sym_1 = f.read()
        sym_2 = None
        if ruta_sym_2 is not None:
            with open(ruta_sym_2, "rb") as f:
                sym_2 = f.read()
        pares = _parsear_frontera(frontera)
        referencia_salida = _parsear_referencia(salida)
        referencias_publicas = (None if publicas is None
                                else _parsear_lista_referencias(publicas))
        resultado = componer_y_auditar_r1cs(
            {"r1cs": r1cs_1, "sym": sym_1, "wtns": wtns_1},
            {"r1cs": r1cs_2, "sym": sym_2, "wtns": wtns_2},
            pares, referencia_salida, referencias_publicas)
        rutas = []
        if ruta_base is not None:
            rutas = _escribir_artefactos_binarios(
                ruta_base, resultado["r1cs_hex"], resultado["sym"],
                resultado["wtns_hex"])
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido, FronteraInconsistente) as error:
        _salida("RC 1: %s" % error)
        return 1
    if resultado["clasificacion"] == "vulnerable_forjable":
        codigo = 2
    else:
        codigo = 0
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_wires": resultado["n_wires"],
        "n_pub_out": resultado["n_pub_out"],
        "n_pub_in": resultado["n_pub_in"],
        "n_prv_in": resultado["n_prv_in"],
        "n_constraints": resultado["n_constraints"],
        "frontera": resultado["frontera"],
        "publicas": resultado["publicas"],
        "clasificacion": resultado["clasificacion"],
        "valores_salida": resultado["valores_salida"],
        "num_valores_salida": resultado["num_valores_salida"],
        "num_testigos_forjados": resultado["num_testigos_forjados"],
        "r1cs_hex": resultado["r1cs_hex"],
        "sym": resultado["sym"],
        "wtns_hex": resultado["wtns_hex"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return codigo
    _salida("composicion R1CS: %s" % resultado["clasificacion"])
    _salida("  cables %d (out 1, publicas %d, privadas %d); frontera %s"
            % (resultado["n_wires"], resultado["n_pub_in"],
               resultado["n_prv_in"], resultado["frontera"]))
    _salida("  valores de salida: %s; forjas: %d"
            % (resultado["valores_salida"],
               resultado["num_testigos_forjados"]))
    for ruta in rutas:
        _salida("generado: %s" % ruta)
    return codigo


def componer_cadena_r1cs(rutas_r1cs, rutas_sym, rutas_wtns, frontera, salida,
                         publicas=None, ruta_base=None, como_json=False):
    """H_ZK_28: compone k >= 2 modulos y audita la cadena completa."""
    from .r1cs_binario import (FronteraInconsistente, FormatoR1CSInvalido,
                               FormatoWtnsInvalido,
                               componer_cadena_r1cs as _componer)

    try:
        rutas_r1cs = [p.strip() for p in rutas_r1cs.split(",") if p.strip()]
        rutas_wtns = [p.strip() for p in rutas_wtns.split(",") if p.strip()]
        if len(rutas_r1cs) < 2:
            raise ValueError("hacen falta al menos dos modulos .r1cs")
        if len(rutas_wtns) != len(rutas_r1cs):
            raise ValueError("el numero de .wtns no coincide con los .r1cs")
        if rutas_sym:
            rutas_sym = [p.strip() for p in rutas_sym.split(",") if p.strip()]
        else:
            rutas_sym = [None] * len(rutas_r1cs)
        if len(rutas_sym) != len(rutas_r1cs):
            raise ValueError("el numero de .sym no coincide con los .r1cs")
        modulos = []
        for ruta_r1cs, ruta_sym, ruta_wtns in zip(rutas_r1cs, rutas_sym,
                                                  rutas_wtns):
            with open(ruta_r1cs, "rb") as f:
                r1cs = f.read()
            with open(ruta_wtns, "rb") as f:
                wtns = f.read()
            sym = None
            if ruta_sym is not None:
                with open(ruta_sym, "rb") as f:
                    sym = f.read()
            modulos.append({"r1cs": r1cs, "sym": sym, "wtns": wtns})
        pares = _parsear_frontera_cadena(frontera)
        referencia_salida = _parsear_referencia(salida)
        referencias_publicas = (None if publicas is None
                                else _parsear_lista_referencias(publicas))
        resultado = _componer(modulos, pares, referencia_salida,
                              referencias_publicas)
        rutas = []
        if ruta_base is not None:
            rutas = _escribir_artefactos_binarios(
                ruta_base, resultado["r1cs_hex"], resultado["sym"],
                resultado["wtns_hex"])
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido, FronteraInconsistente) as error:
        _salida("RC 1: %s" % error)
        return 1
    codigo = 2 if resultado["clasificacion"] == "vulnerable_forjable" else 0
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_modulos": resultado["n_modulos"],
        "n_wires": resultado["n_wires"],
        "n_pub_out": resultado["n_pub_out"],
        "n_pub_in": resultado["n_pub_in"],
        "n_prv_in": resultado["n_prv_in"],
        "n_constraints": resultado["n_constraints"],
        "frontera": resultado["frontera"],
        "publicas": resultado["publicas"],
        "clasificacion": resultado["clasificacion"],
        "valores_salida": resultado["valores_salida"],
        "num_valores_salida": resultado["num_valores_salida"],
        "num_testigos_forjados": resultado["num_testigos_forjados"],
        "r1cs_hex": resultado["r1cs_hex"],
        "sym": resultado["sym"],
        "wtns_hex": resultado["wtns_hex"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return codigo
    _salida("cadena R1CS: %s" % resultado["clasificacion"])
    _salida("  modulos %d; cables %d (out 1, publicas %d, privadas %d)"
            % (resultado["n_modulos"], resultado["n_wires"],
               resultado["n_pub_in"], resultado["n_prv_in"]))
    _salida("  valores de salida: %s; forjas: %d"
            % (resultado["valores_salida"],
               resultado["num_testigos_forjados"]))
    for ruta in rutas:
        _salida("generado: %s" % ruta)
    return codigo


def componer_dag_r1cs(rutas_r1cs, rutas_sym, rutas_wtns, frontera, salida,
                      publicas=None, ruta_base=None, como_json=False):
    """H_ZK_30: compone un DAG R1CS y calcula el corte minimo de blindaje."""
    from .r1cs_binario import (FronteraInconsistente, FormatoR1CSInvalido,
                               FormatoWtnsInvalido, _componer_dag_r1cs,
                               diagnosticar_culpables_dag as _diagnosticar,
                               parsear_wtns)

    try:
        rutas_r1cs = [p.strip() for p in rutas_r1cs.split(",") if p.strip()]
        rutas_wtns = [p.strip() for p in rutas_wtns.split(",") if p.strip()]
        if len(rutas_r1cs) < 2:
            raise ValueError("hacen falta al menos dos modulos .r1cs")
        if len(rutas_wtns) != len(rutas_r1cs):
            raise ValueError("el numero de .wtns no coincide con los .r1cs")
        if rutas_sym:
            rutas_sym = [p.strip() for p in rutas_sym.split(",") if p.strip()]
        else:
            rutas_sym = [None] * len(rutas_r1cs)
        if len(rutas_sym) != len(rutas_r1cs):
            raise ValueError("el numero de .sym no coincide con los .r1cs")
        modulos = []
        testigos = []
        for ruta_r1cs, ruta_sym, ruta_wtns in zip(rutas_r1cs, rutas_sym,
                                                  rutas_wtns):
            with open(ruta_r1cs, "rb") as f:
                r1cs = f.read()
            with open(ruta_wtns, "rb") as f:
                wtns = f.read()
            sym = None
            if ruta_sym is not None:
                with open(ruta_sym, "rb") as f:
                    sym = f.read()
            modulos.append({"r1cs": r1cs, "sym": sym, "wtns": wtns})
            testigos.append(parsear_wtns(wtns)["witness"])
        pares = [] if not frontera else _parsear_frontera_cadena(frontera)
        referencia_salida = _parsear_referencia(salida)
        referencias_publicas = (None if publicas is None
                                else _parsear_lista_referencias(publicas))
        diagnostico = _diagnosticar(
            modulos, pares, referencia_salida, referencias_publicas)
        corte = diagnostico["corte_minimo"]
        mascaras = ([(modulo, 1, testigos[modulo - 1][1])
                     for modulo in corte] if corte else [])
        resultado = _componer_dag_r1cs(
            modulos, pares, referencia_salida, referencias_publicas,
            mascaras=mascaras)
        rutas = []
        if ruta_base is not None:
            rutas = _escribir_artefactos_binarios(
                ruta_base, resultado["r1cs_hex"], resultado["sym"],
                resultado["wtns_hex"])
    except (OSError, ValueError, FormatoR1CSInvalido,
            FormatoWtnsInvalido, FronteraInconsistente) as error:
        _salida("RC 1: %s" % error)
        return 1
    codigo = 2 if resultado["clasificacion"] == "vulnerable_forjable" else 0
    resumen = {
        "metodo": resultado["metodo"],
        "p": resultado["p"],
        "n_modulos": resultado["n_modulos"],
        "n_aristas": resultado["n_aristas"],
        "n_wires": resultado["n_wires"],
        "n_pub_out": resultado["n_pub_out"],
        "n_pub_in": resultado["n_pub_in"],
        "n_prv_in": resultado["n_prv_in"],
        "n_constraints": resultado["n_constraints"],
        "n_mascaras": resultado["n_mascaras"],
        "orden_topologico": resultado["orden_topologico"],
        "frontera": resultado["frontera"],
        "publicas": resultado["publicas"],
        "clasificacion": resultado["clasificacion"],
        "valores_salida": resultado["valores_salida"],
        "num_valores_salida": resultado["num_valores_salida"],
        "num_testigos_forjados": resultado["num_testigos_forjados"],
        "auditorias_locales": diagnostico["auditorias_locales"],
        "culpables": diagnostico["culpables"],
        "corte_minimo": diagnostico["corte_minimo"],
        "corte_minimo_tamano": diagnostico["corte_minimo_tamano"],
        "enmascarados": diagnostico["enmascarados"],
        "estado": diagnostico["estado"],
        "clasificacion_sin_corte": diagnostico["clasificacion_sin_corte"],
        "r1cs_hex": resultado["r1cs_hex"],
        "sym": resultado["sym"],
        "wtns_hex": resultado["wtns_hex"],
    }
    if como_json:
        sys.stdout.write(json.dumps(resumen, indent=2, sort_keys=True,
                                    ensure_ascii=False) + "\n")
        return codigo
    _salida("DAG R1CS: %s (estado %s)"
            % (resultado["clasificacion"], diagnostico["estado"]))
    _salida("  modulos %d; aristas %d; cables %d (out 1, publicas %d, "
            "privadas %d); mascaras %d"
            % (resultado["n_modulos"], resultado["n_aristas"],
               resultado["n_wires"], resultado["n_pub_in"],
               resultado["n_prv_in"], resultado["n_mascaras"]))
    _salida("  culpables: %s; corte minimo: %s; enmascarados: %s"
            % (diagnostico["culpables"], diagnostico["corte_minimo"],
               diagnostico["enmascarados"]))
    _salida("  valores de salida: %s; forjas: %d"
            % (resultado["valores_salida"],
               resultado["num_testigos_forjados"]))
    for ruta in rutas:
        _salida("generado: %s" % ruta)
    return codigo


def self_test(directorio):
    fallos = []
    recibo = construir_recibo()
    problemas = verificar_recibo(recibo)
    if problemas:
        fallos.extend(problemas)
    guardia = verificar_guardia_documental(directorio)
    if guardia.get("verificado") is not True:
        for problema in guardia.get("problemas", []):
            fallos.append("guardia documental: %s" % problema)
    if json_canonico(construir_recibo()) != json_canonico(recibo):
        fallos.append("la construccion del recibo no es determinista")
    por_nombre = {caso["nombre"]: caso for caso in casos()}
    decision = decidir(por_nombre["vulnerable_lineal"]["circuito"])
    if decision.get("nivel") != "colision":
        fallos.append("el caso vulnerable no exhibe colision")
    if not decision.get("testigo_colision"):
        fallos.append("la colision vulnerable no incluye testigo")
    blindado = por_nombre["blindado_booleano"]
    decision = decidir(blindado["circuito"], blindado["dominio"])
    if decision.get("nivel") != "unico_global":
        fallos.append("el caso blindado no certifica unicidad en su dominio")
    if decision.get("soluciones") != 1:
        fallos.append("el dominio blindado no tiene una sola solucion")
    hensel = recibo["hensel"]
    if hensel["unico"]["verificado"] is not True:
        fallos.append("el levantamiento unico de Hensel no verifica")
    if hensel["unico"]["raices_congruentes"] != 1:
        fallos.append("el levantamiento unico no es unico")
    if hensel["multiple"]["raices_mod_pk"] != hensel["p"]:
        fallos.append("la raiz multiple no tiene p levantamientos")
    binarios = {entrada["nombre"]: entrada
                for entrada in recibo["circuitos_binarios"]}
    if set(binarios) != set(caso["nombre"] for caso in casos_binarios()):
        fallos.append("faltan o sobran circuitos binarios")
    else:
        vulnerable = binarios["num2bits3_vulnerable_bn254"]
        auditoria = vulnerable["auditoria"]
        if auditoria["tipo"] != "colision_explicita":
            fallos.append("el circuito binario vulnerable no exhibe colision")
        else:
            for clave in ("testigo_a", "testigo_b"):
                if not es_valido(vulnerable["circuito"],
                                 auditoria[clave]):
                    fallos.append("el testigo %s no satisface el .r1cs"
                                  % clave)
            if (auditoria["testigo_a"][vulnerable["circuito"]["n_pub"]:]
                    == auditoria["testigo_b"][vulnerable["circuito"]["n_pub"]:]):
                fallos.append("la colision binaria no separa las privadas")
        if vulnerable["implicacion"]["resultado"]["estado"] != "no_implicado":
            fallos.append("H_ZK_8 no refuta el invariante en el vulnerable")
        blindado = binarios["num2bits3_blindado_bn254"]
        if blindado["auditoria"]["tipo"] != "unico_booleano_enumerado":
            fallos.append("el circuito binario blindado no certifica unicidad")
        elif any(solucion != 1 for solucion
                 in blindado["auditoria"]["soluciones_por_entrada"]):
            fallos.append("el blindado binario admite mas de un testigo")
        if blindado["implicacion"]["resultado"]["estado"] != "implicado_ideal":
            fallos.append("H_ZK_8 no certifica el invariante en el blindado")
        from .r1cs_binario import parsear_r1cs
        for entrada in binarios.values():
            reparseado = parsear_r1cs(bytes.fromhex(entrada["r1cs_hex"]))
            if reparseado["sha256"] != entrada["r1cs_sha256"]:
                fallos.append("el .r1cs de %s no reparsea" % entrada["nombre"])
            wtns = parsear_wtns(bytes.fromhex(entrada["wtns_hex"]))
            if wtns["witness"] != entrada["circuito"]["witness"]:
                fallos.append("el .wtns de %s no conserva el testigo"
                              % entrada["nombre"])
            if wtns["n_witness"] != entrada["n_wires"]:
                fallos.append("el .wtns de %s tiene un numero de cables "
                              "incompatible" % entrada["nombre"])
            chequeos = entrada["cociente"]["chequeos"]
            if not chequeos:
                fallos.append("el cociente de %s no tiene chequeos"
                              % entrada["nombre"])
        blindado = binarios["num2bits3_blindado_bn254"]
        if any(chequeo["certificado"]["dimension"] != 1
               for chequeo in blindado["cociente"]["chequeos"]
               if chequeo["publico_fijo"][1] < 8):
            fallos.append("H_ZK_11 no certifica dim = 1 para el blindado")
        if binarios["num2bits3_vulnerable_bn254"]["cociente"][
                "chequeos"][0]["certificado"]["dimension_positiva"] is not True:
            fallos.append("H_ZK_11 no marca dimension positiva en el vulnerable")
        colision = binarios["less_than3_vulnerable_bn254"]["colision_modular"]
        for declaracion in ("declaracion_a", "declaracion_b"):
            if colision[declaracion]["publico"][1] != 1:
                fallos.append("H_ZK_12 no comparte la salida out = 1")
        if (colision["declaracion_a"]["publico"]
                == colision["declaracion_b"]["publico"]):
            fallos.append("H_ZK_12 no separa las declaraciones")
        blindado_lt = binarios["less_than3_blindado_bn254"]
        if blindado_lt["cociente"]["chequeos"][0][
                "certificado"]["dimension"] != 1:
            fallos.append("H_ZK_11 no certifica dim = 1 en LessThan")
    stickelberger = {entrada["nombre"]: entrada["resultado"]
                     for entrada in recibo["stickelberger"]}
    if set(stickelberger) != NOMBRES_STICKELBERGER:
        fallos.append("faltan o sobran casos de Stickelberger")
    else:
        for nombre in ("num2bits3_vulnerable_bn254",
                       "less_than3_vulnerable_bn254"):
            if stickelberger[nombre]["krull"]["dimension"] != 2:
                fallos.append("H_ZK_13 no certifica Krull 2 en %s" % nombre)
        benigno = stickelberger["maleabilidad_benigna_bn254"]
        if benigno["estado"] != "maleabilidad_benigna":
            fallos.append("H_ZK_13 no clasifica la maleabilidad benigna")
        if benigno["salida_escalar"]["constante"] != 0:
            fallos.append("H_ZK_13 no fija la salida constante")
        ambiguo = stickelberger["ambiguedad_salida_bn254"]
        if ambiguo["estado"] != "ambiguedad_de_salida":
            fallos.append("H_ZK_13 no detecta la ambiguedad de salida")
        if ambiguo["minimos"][ambiguo["salida"]]["raices"] != list(range(8)):
            fallos.append("H_ZK_13 no enumera las raices de salida")
    eliminacion = {entrada["nombre"]: entrada
                   for entrada in recibo["eliminacion"]}
    if set(eliminacion) != NOMBRES_ELIMINACION:
        fallos.append("faltan o sobran casos de eliminacion")
    else:
        vulnerable_comp = eliminacion["less_than3_compuesto_bn254"]
        if len(vulnerable_comp["eliminacion"]["eliminacion"]) != 2:
            fallos.append("H_ZK_14 no extrae los dos anuladores")
        if not vulnerable_comp["desbordamiento"]["refutado"]:
            fallos.append("H_ZK_14 no refuta el publico desbordado")
        if not vulnerable_comp["ambiguedad_salida"]["salida_ambigua"]:
            fallos.append("H_ZK_14 no exhibe ambiguedad de salida")
        blindado_comp = eliminacion["less_than3_compuesto_blindado_bn254"]
        if not blindado_comp["unico_algebraico_global"]:
            fallos.append("H_ZK_14 no certifica la composicion blindada")
        if not blindado_comp["tabla_correcta"]:
            fallos.append("H_ZK_14 no certifica out = (a < b)")
    jacobson = {entrada["nombre"]: entrada["resultado"]
                for entrada in recibo["jacobson"]}
    if set(jacobson) != NOMBRES_JACOBSON:
        fallos.append("faltan o sobran casos de Jacobson")
    else:
        doble = jacobson["raiz_doble_nilpotente_bn254"]
        if (doble["traza_dickson"]["rango"] != 1
                or doble["traza_dickson"]["dimension_jacobson"] != 1):
            fallos.append("H_ZK_15 no certifica dim Jac = 1 en la raiz doble")
        if doble["estado"] != "punto_unico_nilpotente":
            fallos.append("H_ZK_15 no separa la raiz doble nilpotente")
        if not doble["idempotentes"]["idempotentes"]:
            fallos.append("H_ZK_15 no verifica los idempotentes")
        if not doble["idempotentes"]["suma_identidad"]:
            fallos.append("H_ZK_15 no verifica la suma de idempotentes")
        semisimple = jacobson["bifurcacion_semisimple_bn254"]
        if not semisimple["traza_dickson"]["es_radical"]:
            fallos.append("H_ZK_15 no marca el algebra semisimple como reducida")
        if semisimple["estado"] != "ambiguedad_de_salida":
            fallos.append("H_ZK_15 no detecta la bifurcacion semisimple")
        if len(semisimple["idempotentes"]["componentes"]) != 2:
            fallos.append("H_ZK_15 no separa las dos componentes")
    equivalencia = {entrada["nombre"]: entrada["resultado"]
                    for entrada in recibo["equivalencia"]}
    if set(equivalencia) != NOMBRES_EQUIVALENCIA:
        fallos.append("faltan o sobran casos de equivalencia")
    else:
        mux = equivalencia["mux1_aritmetico_vs_cuadratico_bn254"]
        if not mux["equivalencia"]["equivalentes"]:
            fallos.append("H_ZK_16 no certifica el Mux equivalente")
        is_zero = equivalencia["is_zero_esquema_bn254"]
        if not is_zero["equivalencia"]["equivalentes"]:
            fallos.append("H_ZK_16 no certifica la misma clausura de IsZero")
        if not is_zero["especializaciones"]:
            fallos.append("H_ZK_16 no especializa IsZero")
        else:
            especializacion = is_zero["especializaciones"][0]
            if not especializacion["difieren"]:
                fallos.append("H_ZK_16 no separa los esquemas de IsZero")
            if (especializacion["sistema_1"]["estado"]
                    != "ambiguedad_de_salida"):
                fallos.append("H_ZK_16 no detecta la ambiguedad vulnerable")
            if (especializacion["sistema_2"]["estado"]
                    != "maleabilidad_benigna"):
                fallos.append("H_ZK_16 no detecta la maleabilidad blindada")
    saturacion = {entrada["nombre"]: entrada["resultado"]
                  for entrada in recibo["saturacion"]}
    if set(saturacion) != NOMBRES_SATURACION:
        fallos.append("faltan o sobran casos de saturacion")
    else:
        vulnerable_sat = saturacion["is_zero_vulnerable_saturacion_bn254"]
        if vulnerable_sat["comparacion"]["salidas_generico"] != [0]:
            fallos.append("H_ZK_17 no aisla la rama generica vulnerable")
        if vulnerable_sat["comparacion"]["salidas_fibra"] != [0, 1]:
            fallos.append("H_ZK_17 no expone la ambiguedad en la fibra")
        if (vulnerable_sat["comparacion"]["estado"]
                != "fibra_anade_puntos"):
            fallos.append("H_ZK_17 no clasifica la fibra vulnerable")
        blindado_sat = saturacion["is_zero_blindado_saturacion_bn254"]
        if blindado_sat["comparacion"]["salidas_generico"] != [0]:
            fallos.append("H_ZK_17 no aisla la rama generica blindada")
        if blindado_sat["comparacion"]["salidas_fibra"] != [1]:
            fallos.append("H_ZK_17 no fija out = 1 en la fibra blindada")
        if (blindado_sat["comparacion"]["estado"]
                != "fibra_anade_y_excluye_puntos"):
            fallos.append("H_ZK_17 no separa los esquemas saturados")
        for resultado in saturacion.values():
            if resultado["saturacion"]["exponente_global"] < 1:
                fallos.append("H_ZK_17 no exhibe exponente de saturacion")
            for registro in resultado["saturacion"]["generadores_saturados"]:
                if not registro["identidad_verificada"]:
                    fallos.append("H_ZK_17 no certifica los cofactores")
    hilbert = {entrada["nombre"]: entrada["resultado"]
               for entrada in recibo["hilbert"]}
    if set(hilbert) != NOMBRES_HILBERT:
        fallos.append("faltan o sobran casos de Hilbert")
    else:
        if hilbert["num2bits3_blindado_bn254"]["multiplicidad"] != 1:
            fallos.append("H_ZK_18 no certifica multiplicidad 1")
        if hilbert["raiz_doble_nilpotente_bn254"]["multiplicidad"] != 2:
            fallos.append("H_ZK_18 no certifica multiplicidad 2 en la raiz")
        if hilbert["bifurcacion_semisimple_bn254"]["multiplicidad"] != 2:
            fallos.append("H_ZK_18 no certifica multiplicidad 2 en la "
                          "bifurcacion")
        for nombre, grado in (
                ("is_zero_blindado_bn254", 1),
                ("num2bits3_vulnerable_bn254", 2),
                ("mux1_aritmetico_bn254", 2),
                ("mux1_aritmetico_sin_booleano_bn254", 3)):
            if hilbert[nombre]["grado_polinomio"] != grado:
                fallos.append("H_ZK_18 no mide el grado %d en %s"
                              % (grado, nombre))
        for nombre, resultado in hilbert.items():
            if (resultado["tamano_base_lex"]
                    != resultado["tamano_base_grlex"]):
                fallos.append("H_ZK_18 no iguala las bases en %s" % nombre)
            if resultado["grado_polinomio"] != resultado["dimension_krull"]:
                fallos.append("H_ZK_18 no iguala grado y dimension en %s"
                              % nombre)
    radical = {entrada["nombre"]: entrada["resultado"]
               for entrada in recibo["radical"]}
    if set(radical) != NOMBRES_RADICAL:
        fallos.append("faltan o sobran casos de radical")
    else:
        interseccion = radical["interseccion_ideal_simple_bn254"]
        if interseccion["base"] != [[[[1, 1], 1]]]:
            fallos.append("H_ZK_19 no calcula <x0> interseccion <x1>")
        for nombre in ("is_zero_vulnerable_descomposicion_bn254",
                       "is_zero_blindado_descomposicion_bn254"):
            caso = radical[nombre]
            if caso["exponente_m"] != 1 or not caso["igual_a_ideal"]:
                fallos.append("H_ZK_19 no descompone %s" % nombre)
            if not all(prueba["igual_a_I"] for prueba in caso["pruebas"]):
                fallos.append("H_ZK_19 no verifica las pruebas de %s"
                              % nombre)
        raiz = radical["raiz_doble_nilpotente_radical_bn254"]
        if (raiz["comparacion"]["multiplicidad_original"] != 2
                or raiz["comparacion"]["multiplicidad_radical"] != 1):
            fallos.append("H_ZK_19 no hace caer la multiplicidad de 2 a 1")
        if not raiz["comparacion"]["estrictamente_mayor"]:
            fallos.append("H_ZK_19 no marca la desigualdad estricta")
        fuerte = raiz["strong_nullstellensatz"]
        if (fuerte is None or not fuerte["en_radical"]
                or fuerte["en_ideal"] or fuerte["exponente_minimo"] != 2):
            fallos.append("H_ZK_19 no certifica el Nullstellensatz fuerte")
        elif (not fuerte["identidad_verificada"]
                or not fuerte["minimalidad_verificada"]):
            fallos.append("H_ZK_19 no verifica los cofactores fuertes")
        bifurcacion = radical["bifurcacion_semisimple_radical_bn254"]
        if (bifurcacion["comparacion"]["multiplicidad_original"] != 2
                or bifurcacion["comparacion"]["multiplicidad_radical"] != 2):
            fallos.append("H_ZK_19 no conserva la multiplicidad en la "
                          "bifurcacion")
        blindado = radical["num2bits3_blindado_radical_bn254"]
        if (blindado["comparacion"]["multiplicidad_original"] != 1
                or blindado["comparacion"]["multiplicidad_radical"] != 1):
            fallos.append("H_ZK_19 no conserva la multiplicidad en Num2Bits")
        for nombre, resultado in radical.items():
            if (resultado.get("tipo") == "radical"
                    and not resultado["radical"]["radical_idempotente"]):
                fallos.append("H_ZK_19 radical no idempotente en %s"
                              % nombre)
    sizigias = {entrada["nombre"]: entrada["resultado"]
                for entrada in recibo["sizigias"]}
    if set(sizigias) != NOMBRES_SIZIGIAS:
        fallos.append("faltan o sobran casos de sizigias")
    else:
        for nombre, esperado in (("num2bits3_redundante_bn254", 4),
                                 ("mux1_redundante_bn254", 4)):
            caso = sizigias[nombre]
            if caso["sizigias"]["numero_sizigias"] < 1:
                fallos.append("H_ZK_20 no exhibe sizigias en %s" % nombre)
            if caso["poda"]["m_podado"] != esperado:
                fallos.append("H_ZK_20 no poda %s a %d generadores"
                              % (nombre, esperado))
            if [registro["indice"]
                    for registro in caso["poda"]["eliminados"]] != [4]:
                fallos.append("H_ZK_20 no elimina el generador redundante "
                              "en %s" % nombre)
            if not caso["poda"]["ideal_igual"]:
                fallos.append("H_ZK_20 no conserva el ideal en %s" % nombre)
            for clave in ("dimension_igual", "multiplicidad_igual",
                          "grado_igual", "hilbert_polynomial_igual",
                          "valores_hilbert_iguales",
                          "conteos_por_grado_iguales"):
                if not caso["invariantes"][clave]:
                    fallos.append("H_ZK_20 altera %s en %s"
                                  % (clave, nombre))
            for registro in caso["sizigias"]["sizigias"]:
                if not registro["verificada"]:
                    fallos.append("H_ZK_20 sizigia no verificada en %s"
                                  % nombre)
        mux = sizigias["mux1_redundante_bn254"]
        if mux["invariantes"]["multiplicidad_podado"] != 2:
            fallos.append("H_ZK_20 no conserva e = 2 en Mux1")
    primaria = {entrada["nombre"]: entrada
                for entrada in recibo["primaria"]}
    if set(primaria) != NOMBRES_PRIMARIA:
        fallos.append("faltan o sobran casos de primaria")
    else:
        semisimple = primaria["bifurcacion_semisimple_bn254"]
        if semisimple["resultado"]["aditividad"][
                "multiplicidades_componentes"] != [1, 1]:
            fallos.append("H_ZK_21 no reparte 2 = 1 + 1 en la bifurcacion")
        if semisimple["resultado"]["aditividad"][
                "numero_componentes"] != 2:
            fallos.append("H_ZK_21 no separa las dos ramas")
        doble = primaria["raiz_doble_nilpotente_bn254"]
        if doble["resultado"]["aditividad"][
                "multiplicidades_componentes"] != [2]:
            fallos.append("H_ZK_21 no concentra 2 = 2 en una componente")
        for entrada in primaria.values():
            resultado = entrada["resultado"]
            if not resultado["aditividad"]["suma_igual_global"]:
                fallos.append("H_ZK_21 no verifica la aditividad en %s"
                              % entrada["nombre"])
            if not resultado["interseccion"]["doble_inclusion"]:
                fallos.append("H_ZK_21 no certifica la interseccion en %s"
                              % entrada["nombre"])
            if resultado["interseccion"]["base_igual_a_I"] is not True:
                fallos.append("H_ZK_21 no reconstruye I en %s"
                              % entrada["nombre"])
            for componente in resultado["componentes"]:
                if not componente["radical"]["radical_idempotente"]:
                    fallos.append("H_ZK_21 radical no idempotente en %s"
                                  % entrada["nombre"])
    resolucion = {entrada["nombre"]: entrada
                  for entrada in recibo["resolucion"]}
    if set(resolucion) != NOMBRES_RESOLUCION:
        fallos.append("faltan o sobran casos de resolucion")
    else:
        for nombre, primero, bruto, reducido in (
                ("num2bits3_redundante_bn254", 3, 4, 4),
                ("mux1_redundante_bn254", 13, 37, 36)):
            caso = resolucion[nombre]["resultado"]
            if caso["numero_primero"] != primero:
                fallos.append("H_ZK_21 no mide %d primeras sizigias en %s"
                              % (primero, nombre))
            if caso["total_bruto"] != bruto:
                fallos.append("H_ZK_21 no mide %d relaciones brutas en %s"
                              % (bruto, nombre))
            if caso["total_reducido"] != reducido:
                fallos.append("H_ZK_21 no reduce a %d en %s"
                              % (reducido, nombre))
            if not caso["segundo_orden_nulo"]:
                fallos.append("H_ZK_21 no anula d1 . d2 en %s" % nombre)
        if (resolucion["mux1_redundante_bn254"]["resultado"]["total_reducido"]
                > resolucion["mux1_redundante_bn254"]["resultado"][
                    "total_bruto"]):
            fallos.append("H_ZK_21 no verifica |S_red| <= |S_bruto|")
    poda_binaria = recibo["poda_binaria"]
    if poda_binaria["nombre"] not in NOMBRES_PODA_BINARIA:
        fallos.append("el caso de poda binaria no es canonico")
    else:
        if (poda_binaria["m_antes"], poda_binaria["m_despues"]) != (5, 4):
            fallos.append("H_ZK_22 no poda 5 -> 4 restricciones")
        if not poda_binaria["ideal_igual"]:
            fallos.append("H_ZK_22 no conserva el ideal binario")
        if not poda_binaria["hilbert_igual"]:
            fallos.append("H_ZK_22 no conserva el polinomio de Hilbert")
        if poda_binaria["multiplicidad"] != 1:
            fallos.append("H_ZK_22 no certifica e = 1")
        if not poda_binaria["testigo_original_valido"]:
            fallos.append("H_ZK_22 el testigo no satisface el original")
        if not poda_binaria["testigo_podado_valido"]:
            fallos.append("H_ZK_22 el testigo no satisface el podado")
        if not poda_binaria["frontera_equivalente"]:
            fallos.append("H_ZK_22 no certifica la equivalencia de frontera")
        reparseado = parsear_r1cs(bytes.fromhex(poda_binaria["r1cs_podado_hex"]))
        if reparseado["sha256"] != poda_binaria["r1cs_podado_sha256"]:
            fallos.append("H_ZK_22 el .r1cs podado no reparsea")
        if reparseado["n_constraints"] != 4:
            fallos.append("H_ZK_22 el .r1cs podado no tiene 4 restricciones")
    koszul = {entrada["nombre"]: entrada["resultado"]
              for entrada in recibo["koszul"]}
    if set(koszul) != NOMBRES_KOSZUL:
        fallos.append("faltan o sobran casos de Koszul")
    else:
        podado = koszul["num2bits3_podado_bn254"]
        if podado["dim_h1_koszul"] != 0:
            fallos.append("H_ZK_23 no anula H_1 en num2bits3 podado")
        if not podado["es_interseccion_completa"]:
            fallos.append("H_ZK_23 no certifica interseccion completa")
        if podado["codimension"] != 4:
            fallos.append("H_ZK_23 no mide codimension 4")
        if podado["testigo_no_koszul"] is not None:
            fallos.append("H_ZK_23 inventa un testigo no Koszul")
        no_koszul = koszul["no_koszul_bn254"]
        if no_koszul["dim_h1_koszul"] != 1:
            fallos.append("H_ZK_23 no mide dim H_1 = 1 en no Koszul")
        if no_koszul["es_interseccion_completa"]:
            fallos.append("H_ZK_23 no refuta la interseccion completa")
        testigo = no_koszul["testigo_no_koszul"]
        if not isinstance(testigo, dict):
            fallos.append("H_ZK_23 no exhibe el testigo no Koszul")
        elif not testigo.get("no_pertenece_a_k2"):
            fallos.append("H_ZK_23 el testigo pertenece a K_2")
        if no_koszul["num_koszul"] != 1:
            fallos.append("H_ZK_23 no mide una sizigia de Koszul")
        if no_koszul["identidades_verificadas"] is not True:
            fallos.append("H_ZK_23 no verifica las identidades de Koszul")
    fibra = {entrada["nombre"]: entrada["resultado"]
             for entrada in recibo["fibra_noether"]}
    if set(fibra) != NOMBRES_FIBRA_NOETHER:
        fallos.append("faltan o sobran casos de fibra de Noether")
    else:
        for nombre in ("num2bits3_vulnerable_fibra_bn254",
                       "mux1_aritmetico_fibra_bn254"):
            caso = fibra[nombre]
            if not caso["plano"]:
                fallos.append("H_ZK_23 no certifica la planitud en %s"
                              % nombre)
            if caso["multiplicidad_global"] != caso["multiplicidad_fibra"]:
                fallos.append("H_ZK_23 no iguala multiplicidades en %s"
                              % nombre)
        for nombre in ("is_zero_blindado_fibra_bn254",
                       "mux1_aritmetico_sin_booleano_fibra_bn254",
                       "mux1_aritmetico_conjunto_maximal_fibra_bn254"):
            caso = fibra[nombre]
            if caso["plano"]:
                fallos.append("H_ZK_23 marca plano un caso no plano %s"
                              % nombre)
            if caso["multiplicidad_fibra"] == caso["multiplicidad_global"]:
                fallos.append("H_ZK_23 iguala multiplicidades en %s"
                              % nombre)
        for nombre, caso in fibra.items():
            if caso["dimension_fibra"] != 0:
                fallos.append("H_ZK_23 la fibra no es finita en %s" % nombre)
            if not caso["algebraicamente_independiente"]:
                fallos.append("H_ZK_23 no certifica independencia en %s"
                              % nombre)
            if caso["finitud_monica"] != caso["plano"]:
                fallos.append("H_ZK_23 la finitud monica no coincide en %s"
                              % nombre)
    auditoria = {entrada["nombre"]: entrada["resultado"]
                 for entrada in recibo["auditoria_binaria"]}
    if set(auditoria) != {"is_zero_vulnerable_bn254",
                          "is_zero_blindado_binario_bn254"}:
        fallos.append("faltan o sobran casos de auditoria binaria")
    else:
        vulnerable = auditoria["is_zero_vulnerable_bn254"]
        if vulnerable["clasificacion"] != "vulnerable_forjable":
            fallos.append("H_ZK_24 no marca el IsZero vulnerable")
        if vulnerable["valores_salida"] != [0, 1]:
            fallos.append("H_ZK_24 no enumera las dos salidas")
        if vulnerable["testigo_forjado"] is None:
            fallos.append("H_ZK_24 no sintetiza el testigo forjado")
        elif vulnerable["testigo_forjado"][1] != 0:
            fallos.append("H_ZK_24 la salida forjada no es cero")
        if not vulnerable["forjado_reparsea"]:
            fallos.append("H_ZK_24 el .wtns forjado no reparsea")
        if not vulnerable["forjado_satisface_r1cs"]:
            fallos.append("H_ZK_24 el testigo forjado no satisface el .r1cs")
        if vulnerable["num_testigos_forjados"] != 1:
            fallos.append("H_ZK_24 no cuenta un unico testigo forjado")
        if vulnerable["dimension_krull"] != 0:
            fallos.append("H_ZK_24 no mide dim Krull 0 en el vulnerable")
        if vulnerable["multiplicidad"] != 2:
            fallos.append("H_ZK_24 no mide e = 2 en el vulnerable")
        if vulnerable["jacobiano"]["rango"] != 1:
            fallos.append("H_ZK_24 no mide rango Jacobiano 1")
        blindado = auditoria["is_zero_blindado_binario_bn254"]
        if blindado["clasificacion"] != "seguro_unico":
            fallos.append("H_ZK_24 no marca el IsZero blindado")
        if blindado["valores_salida"] != [1]:
            fallos.append("H_ZK_24 no certifica salida unica en el blindado")
        if blindado["testigo_forjado"] is not None:
            fallos.append("H_ZK_24 forja un testigo en el blindado")
        if blindado["num_testigos_forjados"] != 0:
            fallos.append("H_ZK_24 cuenta testigos forjados en el blindado")
        if blindado["dimension_krull"] != 1:
            fallos.append("H_ZK_24 no mide dim Krull 1 en el blindado")
        if blindado["multiplicidad"] != 1:
            fallos.append("H_ZK_24 no mide e = 1 en el blindado")
    with tempfile.TemporaryDirectory() as uno:
        with tempfile.TemporaryDirectory() as dos:
            recibo_uno = escribir_artefactos(uno)
            recibo_dos = escribir_artefactos(dos)
            texto_uno = json_canonico(recibo_uno)
            texto_dos = json_canonico(recibo_dos)
            if texto_uno != texto_dos:
                fallos.append("la doble emision del recibo difiere")
            with open(os.path.join(uno, NOMBRE_VERIFICADOR), "r",
                      encoding="utf-8") as f:
                verificar_uno = f.read()
            with open(os.path.join(dos, NOMBRE_VERIFICADOR), "r",
                      encoding="utf-8") as f:
                verificar_dos = f.read()
            if verificar_uno != verificar_dos:
                fallos.append("la doble emision del verificador difiere")
            if verificar_uno != TEXTO_VERIFICADOR_CIRCUITO:
                fallos.append("el verificador emitido no coincide con el texto")
            rc, salida = _ejecutar_verificador(
                os.path.join(uno, NOMBRE_VERIFICADOR),
                os.path.join(uno, NOMBRE_RECIBO))
            if rc != 0:
                fallos.append("el verificador autonomo fallo: %s"
                              % salida.strip())
            with open(os.path.join(uno, NOMBRE_RECIBO), "r",
                      encoding="utf-8") as f:
                texto = f.read()
            mutado = _mutar_un_byte(texto)
            if mutado is None:
                fallos.append("no se pudo mutar el recibo")
            else:
                ruta_mutada = os.path.join(uno, "mutado.json")
                with open(ruta_mutada, "w", encoding="utf-8",
                          newline="\n") as f:
                    f.write(mutado)
                rc_mutado, _ = _ejecutar_verificador(
                    os.path.join(uno, NOMBRE_VERIFICADOR), ruta_mutada)
                if rc_mutado != 1:
                    fallos.append("el verificador no rechazo la mutacion")
                if not any("sha256" in fallo
                           for fallo in verificar_recibo(json.loads(mutado))):
                    fallos.append("la mutacion no rompe el sha256")
            for campo in ("r1cs_hex", "wtns_hex"):
                copia = json.loads(texto_uno)
                original = copia["circuitos_binarios"][0][campo]
                indice = len(original) // 2
                sustituto = "0" if original[indice] != "0" else "1"
                copia["circuitos_binarios"][0][campo] = (
                    original[:indice] + sustituto + original[indice + 1:])
                copia = sellar(copia)
                if not any("circuitos_binarios" in fallo
                           for fallo in verificar_recibo(copia)):
                    fallos.append("la mutacion de %s no se detecta" % campo)
                ruta_copia = os.path.join(uno, "mutado_%s.json" % campo)
                with open(ruta_copia, "w", encoding="utf-8",
                          newline="\n") as f:
                    f.write(json_canonico(copia))
                rc_copia, _ = _ejecutar_verificador(
                    os.path.join(uno, NOMBRE_VERIFICADOR), ruta_copia)
                if rc_copia != 1:
                    fallos.append(
                        "el verificador no rechazo la mutacion de %s" % campo)
            binario, simbolos, testigo = gadget_asignacion_lineal()
            ruta_orig = os.path.join(uno, "orig.r1cs")
            ruta_sym = os.path.join(uno, "orig.sym")
            ruta_wtns = os.path.join(uno, "orig.wtns")
            ruta_podado = os.path.join(uno, "podado.r1cs")
            with open(ruta_orig, "wb") as f:
                f.write(serializar_r1cs(binario))
            with open(ruta_sym, "w", encoding="utf-8", newline="\n") as f:
                f.write(serializar_sym(simbolos))
            with open(ruta_wtns, "wb") as f:
                f.write(serializar_wtns(
                    binario["p"], binario["field_size"], testigo))
            rc_poda = podar_r1cs(ruta_orig, ruta_sym, ruta_wtns, ruta_podado)
            if rc_poda != 0:
                fallos.append("H_ZK_22 la CLI no poda el fixture canonico")
            else:
                with open(ruta_podado, "rb") as f:
                    bytes_podado = f.read()
                if parsear_r1cs(bytes_podado)["n_constraints"] != 4:
                    fallos.append("H_ZK_22 la CLI no escribe 4 restricciones")
            with open(ruta_wtns, "rb") as f:
                wtns_original = f.read()
            wtns_corrupto = bytearray(wtns_original)
            wtns_corrupto[-1] ^= 1
            ruta_wtns_malo = os.path.join(uno, "malo.wtns")
            with open(ruta_wtns_malo, "wb") as f:
                f.write(bytes(wtns_corrupto))
            if podar_r1cs(ruta_orig, ruta_sym, ruta_wtns_malo) != 1:
                fallos.append("H_ZK_22 la CLI no rechaza un .wtns corrupto")
            r1cs_corrupto = bytearray(serializar_r1cs(binario))
            r1cs_corrupto[0] ^= 1
            ruta_r1cs_malo = os.path.join(uno, "malo.r1cs")
            with open(ruta_r1cs_malo, "wb") as f:
                f.write(bytes(r1cs_corrupto))
            if podar_r1cs(ruta_r1cs_malo, ruta_sym, ruta_wtns) != 1:
                fallos.append("H_ZK_22 la CLI no rechaza un .r1cs corrupto")
            for blindado, nombre, esperado in (
                    (False, "vuln", 2), (True, "blind", 0)):
                binario_iz, simbolos_iz, testigo_iz = gadget_is_zero(blindado)
                ruta_iz = os.path.join(uno, "%s.r1cs" % nombre)
                ruta_sym_iz = os.path.join(uno, "%s.sym" % nombre)
                ruta_wtns_iz = os.path.join(uno, "%s.wtns" % nombre)
                ruta_forjado = os.path.join(uno, "%s.forjado.wtns" % nombre)
                with open(ruta_iz, "wb") as f:
                    f.write(serializar_r1cs(binario_iz))
                with open(ruta_sym_iz, "w", encoding="utf-8",
                          newline="\n") as f:
                    f.write(serializar_sym(simbolos_iz))
                with open(ruta_wtns_iz, "wb") as f:
                    f.write(serializar_wtns(
                        binario_iz["p"], binario_iz["field_size"],
                        testigo_iz))
                rc_iz = auditar_r1cs(
                    ruta_iz, ruta_sym_iz, ruta_wtns_iz, "out", "in",
                    ruta_forjado)
                if rc_iz != esperado:
                    fallos.append("H_ZK_24 la CLI dio RC %d en %s"
                                  % (rc_iz, nombre))
                if blindado:
                    if os.path.exists(ruta_forjado):
                        fallos.append("H_ZK_24 la CLI forjo el blindado")
                else:
                    if not os.path.isfile(ruta_forjado):
                        fallos.append("H_ZK_24 la CLI no escribio el forjado")
                    else:
                        with open(ruta_forjado, "rb") as f:
                            datos_forjado = f.read()
                        forjado = parsear_wtns(datos_forjado)
                        if forjado["witness"][1] != 0:
                            fallos.append("H_ZK_24 la forja no cambia "
                                          "la salida")
            with open(ruta_iz, "rb") as f:
                r1cs_bytes = bytearray(f.read())
            r1cs_bytes[0] ^= 1
            with open(ruta_iz, "wb") as f:
                f.write(bytes(r1cs_bytes))
            if auditar_r1cs(ruta_iz, ruta_sym_iz, ruta_wtns_iz,
                            "out", "in") != 1:
                fallos.append("H_ZK_24 la CLI no rechaza un .r1cs mutado")
            with open(ruta_iz, "wb") as f:
                f.write(serializar_r1cs(binario_iz))
            with open(ruta_wtns_iz, "rb") as f:
                wtns_bytes = bytearray(f.read())
            wtns_bytes[0] ^= 1
            with open(ruta_wtns_iz, "wb") as f:
                f.write(bytes(wtns_bytes))
            if auditar_r1cs(ruta_iz, ruta_sym_iz, ruta_wtns_iz,
                            "out", "in") != 1:
                fallos.append("H_ZK_24 la CLI no rechaza un .wtns mutado")
    if fallos:
        _salida("RC 1: self-test con %d fallo(s)" % len(fallos))
        for fallo in fallos:
            _salida("  - %s" % fallo)
        return 1
    _salida("RC 0: self-test completo")
    _salida("  casos: %d" % len(recibo["casos"]))
    _salida("  sha256: %s" % recibo["sha256"])
    return 0


def auditar_torsion(nombre, como_json):
    """H_ZK_74..H_ZK_77 sobre una grafica o sobre el corpus completo.

    Con ``nombre == "*"`` recorre las once graficas canonicas y resume los
    cuatro bloques del recibo; en otro caso detalla una sola grafica.
    """
    try:
        calibre = auditar_torsion_calibre()
        dual = auditar_torsion_dual()
        exponente = auditar_exponente_simetria()
        obstruccion = auditar_obstruccion()
        planar = auditar_dualidad_planar()
        desconexa = auditar_torsion_desconexa()
    except AssertionError as fallo:
        print("FALLA: %s" % fallo)
        return 1
    grafos = calibre["grafos"]
    if nombre != "*" and nombre not in grafos:
        print("grafica desconocida %r; disponibles: %s"
              % (nombre, ", ".join(sorted(grafos))))
        return 1
    if como_json:
        bloque = {
            "metodo": "torsion_auditoria",
            "campo": "int",
            "calibre": calibre,
            "dual": dual,
            "exponente": exponente,
            "obstruccion": obstruccion,
            "planar": planar,
            "desconexa": desconexa,
        }
        print(json.dumps(bloque, ensure_ascii=False, sort_keys=True))
        return 0
    seleccion = sorted(grafos) if nombre == "*" else [nombre]
    for etiqueta in seleccion:
        grupo = grafos[etiqueta]
        leyes = obstruccion["grafos"][etiqueta]
        print("%s: %s, tau=%d, leyes=%d, objetivos=%d, "
              "discrepancias=%d"
              % (etiqueta, grupo["estructura"], grupo["arboles"],
                 leyes["leyes"], leyes["objetivos"],
                 leyes["discrepancias"]))
        for fila in grupo["modulares"]:
            print("  p=%d: grados=%d calibre=%d torsion=%d v_p(tau)=%d %s"
                  % (fila["p"], fila["grados_libertad"], fila["calibre"],
                     fila["factores_torsionados"],
                     fila["valoracion_orden"],
                     "torsion" if fila["detecta_torsion"] else "libre"))
    if nombre == "*":
        print("leyes totales=%d, objetivos=%d, discrepancias=%d, "
              "libres de cuadrados=%d"
              % (obstruccion["leyes_total"],
                 obstruccion["objetivos_total"],
                 obstruccion["discrepancias_total"],
                 obstruccion["libres_de_cuadrados"]))
        print("exponente frente a rotaciones: %d/%d"
              % (exponente["cumplen"], exponente["total"]))
        for par in dual["pares"]:
            print("dual %s/%s: tau=%d, grupo %s vs %s, igual=%s"
                  % (par["izquierda"], par["derecha"],
                     par["arboles_izquierda"], par["grupo_izquierda"],
                     par["grupo_derecha"], par["grupo_igual"]))
        for par in planar["pares"]:
            print("planar %s: V=%d E=%d F=%d, tau=%d, contra dual %s, "
                  "igual=%s"
                  % (par["nombre"], par["nodos"],
                     len(par["aristas"]), par["caras"], par["orden"],
                     par["estructura_dual"], par["grupo_igual"]))
        for familia in desconexa["familias"]:
            salto = next(fila for fila in familia["modulares"]
                         if fila["p"] == 2)
            print("desconexa %s: c=%d, grados p=2: %d = %d + %s"
                  % (familia["nombre"], familia["componentes"],
                     salto["grados_libertad"], salto["calibre"],
                     "+".join(str(valor) for valor in salto["saltos"])))
    return 0


def auditar_r1cs_externo(ruta, como_json):
    """H_ZK_83: audita un jacobiano externo en JSON con la SNF rectangular.

    El documento puede traer directamente la matriz entera ``J`` o la forma
    R1CS ``p, A, B, C, w``; en ese caso se evalua el jacobiano y se centra
    cada residuo en ``(-p/2, p/2]`` antes de factorizar.
    """
    try:
        with open(ruta, encoding="utf-8") as mango:
            datos = json.load(mango)
    except OSError as fallo:
        print("FALLA: no se puede leer %s: %s" % (ruta, fallo))
        return 1
    except ValueError as fallo:
        print("FALLA: JSON invalido en %s: %s" % (ruta, fallo))
        return 1
    try:
        reporte = _auditar_r1cs_externo(datos)
    except (ValueError, AssertionError, KeyError) as fallo:
        print("FALLA: %s" % fallo)
        return 1
    if como_json:
        print(json_canonico(reporte).rstrip("\n"))
        return 0
    print("veredicto: %s" % reporte["clasificacion"])
    print("dimension: %d x %d, rango=%d"
          % (reporte["filas"], reporte["columnas"],
             reporte["rango_entero"]))
    print("dof_continuos: %d" % reporte["dof_continuos"])
    print("factores invariantes: %s"
          % ", ".join(str(f) for f in reporte["factores_invariantes"]))
    print("primos resonantes: %s"
          % (", ".join(str(p) for p in reporte["primos_resonantes"])
             or "ninguno"))
    print("obstruccion entera: %s" % reporte["obstruccion_entera"])
    print("sha256: %s" % reporte["sha256"])
    return 0


def main(argv):
    parser = argparse.ArgumentParser(
        prog="auditoria_fp.py",
        description="Auditoria exacta de circuitos R1CS sobre F_p.")
    grupo = parser.add_mutually_exclusive_group()
    grupo.add_argument("--generar", action="store_true",
                       help="emite el recibo y el verificador autonomo")
    grupo.add_argument("--verificar", action="store_true",
                       help="verifica los artefactos emitidos")
    grupo.add_argument("--mutacion", action="store_true",
                       help="comprueba que 1 byte mutado da RC 1")
    grupo.add_argument("--self-test", action="store_true",
                       help="ejecuta el control interno completo")
    grupo.add_argument("--inspeccionar", metavar="R1CS",
                       help="lee un .r1cs iden3 v1 y resume su estructura")
    grupo.add_argument("--exportar-fixtures", action="store_true",
                       help="escribe los fixtures .r1cs y .sym de ejemplo")
    grupo.add_argument("--podar-r1cs", metavar="R1CS",
                       help="poda un .r1cs redundante conservando testigo e "
                            "ideal (H_ZK_22)")
    grupo.add_argument("--auditar-r1cs", metavar="R1CS",
                       help="audita ambiguedad de salida de un .r1cs y forja "
                            "un testigo si es vulnerable (H_ZK_24)")
    grupo.add_argument("--blindar-is-zero", metavar="R1CS",
                       help="blinda un IsZero anadiendo el cable inv y "
                            "certifica salida unica (H_ZK_26)")
    grupo.add_argument("--componer-r1cs", metavar="R1CS",
                       help="compone dos modulos .r1cs por una frontera y "
                            "audita la salida (H_ZK_26)")
    grupo.add_argument("--componer-cadena-r1cs", metavar="LISTA",
                       help="compone k >= 2 modulos .r1cs (lista separada "
                            "por comas) y audita la cadena (H_ZK_28)")
    grupo.add_argument("--auditar-energia-r1cs", metavar="R1CS",
                       help="audita la conservacion de energia de una "
                            "micro-red .r1cs (requiere --sym y --wtns)")
    grupo.add_argument("--auditar-flujo-malla-r1cs", metavar="R1CS",
                       help="audita el flujo de malla Thomson de un .r1cs y "
                            "detecta corrientes circulantes (H_ZK_34)")
    grupo.add_argument("--auditar-estrella-triangulo-r1cs", metavar="R1CS",
                       help="audita la condensacion delta-estrella de un "
                            ".r1cs y detecta triangulos forjados (H_ZK_36)")
    grupo.add_argument("--auditar-simanzik-whitney-r1cs", metavar="R1CS",
                       help="audita la red K4 de Schur de un .r1cs y detecta "
                            "resonancia fantasma (H_ZK_38)")
    grupo.add_argument("--auditar-tutte-flujos-r1cs", metavar="R1CS",
                       help="audita los flujos sin ceros de un .r1cs sobre "
                            "K4 (H_ZK_40)")
    grupo.add_argument("--auditar-tutte-coloracion-r1cs", metavar="R1CS",
                       help="audita la coloracion propia de un .r1cs sobre "
                            "K4 (H_ZK_42)")
    grupo.add_argument("--auditar-tutte-conectividad-r1cs", metavar="R1CS",
                       help="audita la conectividad de un .r1cs sobre K4 y "
                            "detecta flujo fantasma (H_ZK_45)")
    grupo.add_argument("--auditar-tutte-flujo-sin-ceros-r1cs",
                       metavar="R1CS",
                       help="audita el flujo mod 4 sin ceros de un .r1cs "
                            "sobre K4 y detecta el flujo nulo (H_ZK_48)")
    grupo.add_argument("--auditar-tutte-dag-aciclico-r1cs",
                       metavar="R1CS",
                       help="audita las orientaciones aciclicas de un .r1cs "
                            "sobre K4 y detecta un ciclo forjado (H_ZK_51)")
    grupo.add_argument("--auditar-tutte-bipolar-r1cs", metavar="R1CS",
                       help="audita las orientaciones bipolares de un .r1cs "
                            "sobre K4 y detecta el sumidero muerto "
                            "(H_ZK_54)")
    grupo.add_argument("--auditar-tutte-calibre-r1cs", metavar="R1CS",
                       help="audita la fijacion de calibre de un .r1cs sobre "
                            "K4 y detecta el testigo maleable (H_ZK_57)")
    grupo.add_argument("--auditar-tutte-flujo-v4-r1cs", metavar="R1CS",
                       help="audita el flujo sobre V4 de un .r1cs de K4 y "
                            "detecta la arista nula (H_ZK_60)")
    grupo.add_argument("--auditar-tutte-ciclos-r1cs", metavar="R1CS",
                       help="audita el espacio de ciclos F2 de un .r1cs de "
                            "K4 y detecta el grado de libertad continuo "
                            "(H_ZK_63)")
    grupo.add_argument("--auditar-tutte-biciclos-r1cs", metavar="R1CS",
                       help="audita el espacio biciclico B(K4) de un .r1cs "
                            "de K4 y detecta la omision del filtro "
                            "triangular (H_ZK_66)")
    grupo.add_argument("--auditar-tutte-aciclico-r1cs", metavar="R1CS",
                       help="audita las orientaciones aciclicas de K4 de un "
                            ".r1cs y detecta la compuerta de triangulo "
                            "omitida (H_ZK_69)")
    grupo.add_argument("--auditar-laplaciano-r1cs", metavar="R1CS",
                       help="audita el laplaciano de K4 de un .r1cs y detecta "
                            "el falso positivo modular por torsion entera "
                            "invisible (H_ZK_72)")
    grupo.add_argument("--auditar-torsion", metavar="GRAFICA", nargs="?",
                       const="*",
                       help="audita el grupo critico y las leyes mod p de "
                            "una grafica; sin valor recorre el corpus "
                            "(H_ZK_74..H_ZK_77)")
    grupo.add_argument("--auditar-r1cs-externo", metavar="JSON",
                       help="audita la SNF rectangular del jacobiano de un "
                            "documento JSON con J o p,A,B,C,w (H_ZK_83)")
    grupo.add_argument("--auditar-lote-r1cs", metavar="CARPETA",
                       help="audita un lote de tripletas .r1cs/.sym/.wtns y "
                            "emite JSON y SARIF (H_ZK_52)")
    grupo.add_argument("--componer-dag-r1cs", metavar="LISTA",
                       help="compone un DAG de modulos .r1cs con abanico y "
                            "calcula el corte minimo de blindaje (H_ZK_30)")
    parser.add_argument("--salida", metavar="WIRE",
                       help="cable de salida para --auditar-r1cs (indice o "
                            "nombre del .sym) o para --componer-r1cs "
                            "(referencia m:cable)")
    parser.add_argument("--entrada", metavar="WIRE",
                       help="cable de entrada para --blindar-is-zero "
                            "(indice o nombre del .sym)")
    parser.add_argument("--r1cs-2", metavar="R1CS",
                       help=".r1cs del segundo modulo para --componer-r1cs")
    parser.add_argument("--sym-2", metavar="SYM",
                       help=".sym del segundo modulo para --componer-r1cs")
    parser.add_argument("--wtns-2", metavar="WTNS",
                       help=".wtns del segundo modulo para --componer-r1cs")
    parser.add_argument("--wtns-cadena", metavar="LISTA",
                       help=".wtns por modulo (separados por comas) para "
                            "--componer-cadena-r1cs")
    parser.add_argument("--sym-cadena", metavar="LISTA",
                       help=".sym por modulo (separados por comas) para "
                            "--componer-cadena-r1cs")
    parser.add_argument("--wtns-dag", metavar="LISTA",
                       help=".wtns por modulo (separados por comas) para "
                            "--componer-dag-r1cs")
    parser.add_argument("--sym-dag", metavar="LISTA",
                       help=".sym por modulo (separados por comas) para "
                            "--componer-dag-r1cs")
    parser.add_argument("--frontera", metavar="PARES",
                       help="frontera m:cable,m:cable (o "
                            "m1:c1=m2:c2,...) para --componer-r1cs, "
                            "--componer-cadena-r1cs y --componer-dag-r1cs")
    parser.add_argument("--publicas", metavar="LISTA",
                       help="variables publicas separadas por comas para "
                            "--auditar-r1cs")
    parser.add_argument("--forjar-wtns", metavar="OUT",
                       help="ruta donde escribir el .wtns forjado")
    parser.add_argument("--sym", metavar="SYM",
                        help="mapa de senales .sym para --inspeccionar o "
                             "--auditar-r1cs")
    parser.add_argument("--witness", metavar="LISTA",
                        help="testigo separado por comas para --inspeccionar")
    parser.add_argument("--wtns", metavar="WTNS",
                        help="testigo iden3 .wtns v2 para --inspeccionar")
    parser.add_argument("--json", action="store_true",
                        help="salida JSON (recibo canonico o inspeccion)")
    parser.add_argument("--salida-r1cs", metavar="OUT",
                        help="ruta del .r1cs podado de salida")
    parser.add_argument("--directorio", default=".",
                        help="directorio de los artefactos (por defecto .)")
    parser.add_argument("--exportar-kit-auditoria", action="store_true",
                        help="exporta un kit B2B autocontenido y "
                             "determinista en --salida-dir (H_ZK_49)")
    parser.add_argument("--verificar-kit-auditoria", action="store_true",
                        help="verifica el kit B2B exportado en --dir "
                             "(H_ZK_49)")
    parser.add_argument("--salida-dir", metavar="DIR",
                        help="directorio de salida del kit de auditoria")
    parser.add_argument("--dir", metavar="DIR",
                        help="directorio del kit de auditoria a verificar")
    args = parser.parse_args(argv)
    acciones = (args.generar or args.verificar or args.mutacion
                or args.self_test or args.inspeccionar is not None
                or args.exportar_fixtures or args.podar_r1cs is not None
                or args.auditar_r1cs is not None
                or args.blindar_is_zero is not None
                or args.componer_r1cs is not None
                or args.componer_cadena_r1cs is not None
                or args.componer_dag_r1cs is not None
                or args.auditar_energia_r1cs is not None
                or args.auditar_flujo_malla_r1cs is not None
                or args.auditar_estrella_triangulo_r1cs is not None
                or args.auditar_simanzik_whitney_r1cs is not None
                or args.auditar_tutte_flujos_r1cs is not None
                or args.auditar_tutte_coloracion_r1cs is not None
                or args.auditar_tutte_conectividad_r1cs is not None
                or args.auditar_tutte_flujo_sin_ceros_r1cs is not None
                or args.auditar_tutte_dag_aciclico_r1cs is not None
                or args.auditar_tutte_bipolar_r1cs is not None
                or args.auditar_tutte_calibre_r1cs is not None
                or args.auditar_tutte_flujo_v4_r1cs is not None
                or args.auditar_tutte_ciclos_r1cs is not None
                or args.auditar_tutte_biciclos_r1cs is not None
                or args.auditar_tutte_aciclico_r1cs is not None
                or args.auditar_laplaciano_r1cs is not None
                or args.auditar_torsion is not None
                or args.auditar_r1cs_externo is not None
                or args.auditar_lote_r1cs is not None
                or args.exportar_kit_auditoria
                or args.verificar_kit_auditoria
                or args.json)
    if not acciones:
        parser.error("se requiere una accion")
    if args.generar:
        return generar(args.directorio)
    if args.verificar:
        return verificar(args.directorio)
    if args.mutacion:
        return mutacion(args.directorio)
    if args.inspeccionar is not None:
        return inspeccionar(args.inspeccionar, args.sym, args.witness,
                            args.json, args.wtns)
    if args.podar_r1cs is not None:
        return podar_r1cs(args.podar_r1cs, args.sym, args.wtns,
                          args.salida_r1cs, args.json)
    if args.auditar_r1cs is not None:
        if args.salida is None or args.wtns is None:
            parser.error("--auditar-r1cs requiere --wtns y --salida")
        return auditar_r1cs(args.auditar_r1cs, args.sym, args.wtns,
                            args.salida, args.publicas, args.forjar_wtns,
                            args.json)
    if args.blindar_is_zero is not None:
        if args.wtns is None:
            parser.error("--blindar-is-zero requiere --wtns")
        return blindar_is_zero(
            args.blindar_is_zero, args.sym, args.wtns,
            args.salida_r1cs,
            "out" if args.salida is None else args.salida,
            "in" if args.entrada is None else args.entrada,
            args.json)
    if args.componer_r1cs is not None:
        if (args.r1cs_2 is None or args.wtns is None or args.wtns_2 is None
                or args.frontera is None or args.salida is None):
            parser.error("--componer-r1cs requiere --r1cs-2, --wtns, "
                         "--wtns-2, --frontera y --salida")
        return componer_r1cs(
            args.componer_r1cs, args.r1cs_2, args.sym, args.wtns,
            args.sym_2, args.wtns_2, args.frontera, args.salida,
            args.publicas, args.salida_r1cs, args.json)
    if args.componer_cadena_r1cs is not None:
        if (args.wtns_cadena is None or args.frontera is None
                or args.salida is None):
            parser.error("--componer-cadena-r1cs requiere --wtns-cadena, "
                         "--frontera y --salida")
        return componer_cadena_r1cs(
            args.componer_cadena_r1cs, args.sym_cadena, args.wtns_cadena,
            args.frontera, args.salida, args.publicas,
            args.salida_r1cs, args.json)
    if args.componer_dag_r1cs is not None:
        if args.wtns_dag is None or args.salida is None:
            parser.error("--componer-dag-r1cs requiere --wtns-dag y "
                         "--salida")
        return componer_dag_r1cs(
            args.componer_dag_r1cs, args.sym_dag, args.wtns_dag,
            args.frontera, args.salida, args.publicas,
            args.salida_r1cs, args.json)
    if args.auditar_energia_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error("--auditar-energia-r1cs requiere --sym y --wtns")
        return auditar_energia_r1cs(
            args.auditar_energia_r1cs, args.sym, args.wtns, args.json)
    if args.auditar_flujo_malla_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-flujo-malla-r1cs requiere --sym y --wtns")
        return auditar_flujo_malla_r1cs(
            args.auditar_flujo_malla_r1cs, args.sym, args.wtns, args.json)
    if args.auditar_estrella_triangulo_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-estrella-triangulo-r1cs requiere --sym y --wtns")
        return auditar_estrella_triangulo_r1cs(
            args.auditar_estrella_triangulo_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_simanzik_whitney_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-simanzik-whitney-r1cs requiere --sym y --wtns")
        return auditar_simanzik_whitney_r1cs(
            args.auditar_simanzik_whitney_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_flujos_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-flujos-r1cs requiere --sym y --wtns")
        return auditar_tutte_flujos_r1cs(
            args.auditar_tutte_flujos_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_coloracion_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-coloracion-r1cs requiere --sym y --wtns")
        return auditar_tutte_coloracion_r1cs(
            args.auditar_tutte_coloracion_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_conectividad_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-conectividad-r1cs requiere --sym y --wtns")
        return auditar_tutte_conectividad_r1cs(
            args.auditar_tutte_conectividad_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_flujo_sin_ceros_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-flujo-sin-ceros-r1cs requiere --sym y "
                "--wtns")
        return auditar_tutte_flujo_sin_ceros_r1cs(
            args.auditar_tutte_flujo_sin_ceros_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_dag_aciclico_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-dag-aciclico-r1cs requiere --sym y "
                "--wtns")
        return auditar_tutte_dag_aciclico_r1cs(
            args.auditar_tutte_dag_aciclico_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_bipolar_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-bipolar-r1cs requiere --sym y --wtns")
        return auditar_tutte_bipolar_r1cs(
            args.auditar_tutte_bipolar_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_calibre_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-calibre-r1cs requiere --sym y --wtns")
        return auditar_tutte_calibre_r1cs(
            args.auditar_tutte_calibre_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_flujo_v4_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-flujo-v4-r1cs requiere --sym y --wtns")
        return auditar_tutte_flujo_v4_r1cs(
            args.auditar_tutte_flujo_v4_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_ciclos_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-ciclos-r1cs requiere --sym y --wtns")
        return auditar_tutte_ciclos_r1cs(
            args.auditar_tutte_ciclos_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_biciclos_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-biciclos-r1cs requiere --sym y --wtns")
        return auditar_tutte_biciclos_r1cs(
            args.auditar_tutte_biciclos_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_tutte_aciclico_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-tutte-aciclico-r1cs requiere --sym y --wtns")
        return auditar_tutte_aciclico_r1cs(
            args.auditar_tutte_aciclico_r1cs, args.sym, args.wtns,
            args.json)
    if args.auditar_laplaciano_r1cs is not None:
        if args.sym is None or args.wtns is None:
            parser.error(
                "--auditar-laplaciano-r1cs requiere --sym y --wtns")
        return auditar_laplaciano_r1cs(
            args.auditar_laplaciano_r1cs, args.sym, args.wtns, args.json)
    if args.auditar_torsion is not None:
        return auditar_torsion(args.auditar_torsion, args.json)
    if args.auditar_r1cs_externo is not None:
        return auditar_r1cs_externo(args.auditar_r1cs_externo, args.json)
    if args.auditar_lote_r1cs is not None:
        return auditar_lote_r1cs(
            args.auditar_lote_r1cs, args.salida_dir, args.json)
    if args.exportar_kit_auditoria:
        return exportar_kit_auditoria(args.salida_dir)
    if args.verificar_kit_auditoria:
        return verificar_kit_auditoria(args.dir)
    if args.exportar_fixtures:
        return exportar_fixtures(args.directorio)
    if args.json:
        sys.stdout.write(json_canonico(construir_recibo()))
        return 0
    return self_test(args.directorio)
