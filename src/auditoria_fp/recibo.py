"""Construccion, sellado y verificacion del recibo deterministico."""

import hashlib
import json
import os

from . import __version__
from .algebra import certificar_caso
from .casos import (P, casos, casos_algebraicos, casos_implicacion,
                    casos_obstruccion, casos_unsat)
from .circuitos_binarios import (construir_auditoria_binaria,
                                 construir_blindaje_r1cs,
                                 construir_cadena_r1cs,
                                 construir_circuitos_binarios,
                                 construir_composicion_r1cs,
                                 construir_cono_tangente,
                                 construir_dag_r1cs,
                                 construir_discriminante,
                                 construir_jacobiana,
                                 construir_eliminacion,
                                 construir_energia_r1cs,
                                 construir_energia_red,
                                 construir_equivalencia,
                                 construir_fibra_noether,
                                 construir_hilbert, construir_jacobson,
                                 construir_koszul,
                                 construir_poda_binaria,
                                 construir_primaria,
                                 construir_radical,
                                 construir_resolucion,
                                 construir_saturacion,
                                 construir_sizigias,
                                 construir_stickelberger,
                                 construir_thomson_malla,
                                 construir_flujo_malla_r1cs,
                                 construir_condensacion_estrella_triangulo,
                                 construir_condensacion_simanzik_whitney,
                                 construir_tutte_coloracion,
                                 construir_tutte_conectividad,
                                 construir_tutte_dag_aciclico,
                                 construir_tutte_bipolar,
                                 construir_tutte_calibre,
                                 construir_tutte_flujo_sin_ceros,
                                 construir_tutte_flujo_v4,
                                 construir_tutte_biciclos_f2,
                                 construir_laplaciano_k4_r1cs,
                                 construir_tutte_aciclico_k4_r1cs
                                 as _construir_tutte_aciclico_k4_r1cs,
                                 construir_tutte_ciclos_f2,
                                 construir_tutte_flujos)
from .colisiones import decidir
from .hensel import certificado_unico, contar_raices
from .hensel_mv import (certificado_hensel_mv, testigos_fantasma_cuspide)
from .implicacion import certificado_membresia
from .nullstellensatz import (MAX_PASOS_GROEBNER,
                              certificado_unitario, generadores_privados,
                              serializar_polinomio, serializar_sistema)
from .obstruccion_p_adica import certificado_obstruccion
from .polinomios import normalizar as normalizar_polinomio
from .kron_kennelly import auditar_kennelly_kron
from .auditoria_externa import auditar_externo
from .estado_progresivo import (construir_estado_progresivo
                                as _construir_estado_progresivo,
                                escribir_estado_progresivo)
from .r1cs_smith import auditar_r1cs_smith
from .hipercubo_sandpile import auditar_hipercubo_sandpile
from .sonoridad_dof import (auditar_dualidad_unos, auditar_reticulo_interfaz,
                            auditar_sonoridad_dof)
from .cono_isotropo import auditar_cono_isotropo
from .holonomia_gadgets import auditar_holonomia_gadgets
from .matroide_dual import auditar_matroide_dual
from .interseccion_conicas import auditar_interseccion_conicas
from .red_gadgets import auditar_red_gadgets
from .autodualidad import auditar_autodualidad
from .cono_cuadratico import auditar_cono_cuadratico
from .holonomia_red import auditar_holonomia_red
from .matroide_ortogonal import auditar_matroide_ortogonal
from .cristalografia import auditar_cristalografia
from .gauss_bonnet import auditar_gauss_bonnet
from .aureo import auditar_aureo
from .anchura_afin import auditar_anchura_afin
from .conicas_afines import auditar_conicas_afines
from .flujo_tutte import auditar_flujo_tutte
from .sandpile_dhar import auditar_sandpile_dhar
from .torsion_platonicos import (auditar_dualidad_planar,
                                 auditar_exponente_simetria,
                                 auditar_obstruccion,
                                 auditar_torsion_calibre,
                                 auditar_torsion_desconexa,
                                 auditar_torsion_dual)
from .simanzik_whitney import auditar_simanzik_whitney
from .tutte import (auditar_tutte_beta_bipolar,
                    auditar_tutte_biciclos_f2,
                    auditar_tutte_jacobiano_grafica,
                    auditar_tutte_orientaciones_aciclicas,
                    auditar_tutte_platonicos,
                    auditar_tutte_ciclos_cortes_f2,
                    auditar_tutte_coloracion,
                    auditar_tutte_fiabilidad,
                    auditar_tutte_flujo_nowhere_zero,
                    auditar_tutte_flujos,
                    auditar_tutte_flujos_sin_ceros,
                    auditar_tutte_greene_zaslavsky,
                    auditar_tutte_potts_fk)
from .verificador import TEXTO_VERIFICADOR_CIRCUITO

ESQUEMA = "auditoria-circuitos-fp/recibo-v220"
NOMBRE_RECIBO = "RECIBO_CIRCUITO_FP.json"
NOMBRE_VERIFICADOR = "verificar_circuito_autonomo.py"


def json_canonico(obj):
    return json.dumps(obj, indent=2, sort_keys=True,
                      ensure_ascii=False) + "\n"


def sha256_texto(texto):
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def sha256_canonico(obj):
    base = {k: v for k, v in obj.items() if k != "sha256"}
    return sha256_texto(json_canonico(base))


def sellar(recibo):
    base = {k: v for k, v in recibo.items() if k != "sha256"}
    base["sha256"] = sha256_canonico(base)
    return base


def _dominio_a_json(dominio):
    if dominio is None:
        return None
    return [[j, list(dominio[j])] for j in sorted(dominio)]


def _dominio_desde_json(dominio):
    if dominio is None:
        return None
    return {j: list(valores) for j, valores in dominio}


def _problemas_tipos(obj, ruta="recibo"):
    fallos = []
    if isinstance(obj, bool) or isinstance(obj, int) or isinstance(obj, str) or obj is None:
        return fallos
    if isinstance(obj, float):
        fallos.append("%s: hay un float" % ruta)
        return fallos
    if isinstance(obj, list):
        for i, valor in enumerate(obj):
            fallos.extend(_problemas_tipos(valor, "%s[%d]" % (ruta, i)))
        return fallos
    if isinstance(obj, dict):
        for clave, valor in obj.items():
            fallos.extend(_problemas_tipos(valor, "%s.%s" % (ruta, clave)))
        return fallos
    fallos.append("%s: tipo no admitido" % ruta)
    return fallos


def construir_hensel():
    """Dos controles: levantamiento unico y raiz multiple contada."""
    p, k, a, c = 101, 2, 7, 3
    # El termino constante se desplaza por p: la raiz 7 anula modulo p pero
    # no como entero, de modo que el levantamiento a p^2 no es trivial.
    coefs_unico = [-(a * a + c * a) + p, c, 1]
    unico = certificado_unico(coefs_unico, p, k, a)
    coefs_multiple = [a * a, -2 * a, 1]
    return {
        "p": p,
        "k": k,
        "unico": {
            "coefs": coefs_unico,
            "raiz_mod_p": a,
            "raiz_mod_pk": unico["raiz_mod_pk"],
            "raices_congruentes": unico["raices_congruentes"],
            "verificado": unico["verificado"],
        },
        "multiple": {
            "coefs": coefs_multiple,
            "raiz_mod_p": a,
            "raices_mod_pk": contar_raices(coefs_multiple, p, k),
        },
    }


def _serializar_sistema(F):
    """Convierte un sistema de polinomios enteros a JSON determinista."""
    return [[[list(monomio), coef] for monomio, coef in sorted(f.items())]
            for f in F]


def _parametros_algebraicos(caso):
    parametros = {}
    for clave in ("orden", "corte_pos", "corte_valor", "objetivo_pos"):
        if clave in caso:
            parametros[clave] = caso[clave]
    return parametros


def construir_algebra():
    """Certificados de ``v0.2.0``: Groebner, eliminacion y curvas."""
    entradas = []
    for caso in casos_algebraicos():
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "metodo": caso["metodo"],
            "parametros": _parametros_algebraicos(caso),
            "circuito": caso["circuito"],
            "resultado": certificar_caso(caso),
        })
    return entradas


def construir_hensel_multivariado():
    """Hensel multivariado: jacobiano invertible y jacobiano singular."""
    p, e = 101, 2
    # x^2 + 3x + 31 = 0, y = x. La raiz x = 7 mod p se levanta a
    # x = 9602 mod p^2; el jacobiano tiene determinante 17 != 0.
    sistema_unico = [{(2, 0): 1, (1, 0): 3, (0, 0): 31},
                     {(0, 1): 1, (1, 0): -1}]
    base_unico = [7, 7]
    unico = certificado_hensel_mv(sistema_unico, p, e, base_unico)
    # x^2 = 0, y = x. Unica solucion modulo p, pero p testigos modulo p^2.
    sistema_singular = [{(2, 0): 1},
                        {(0, 1): 1, (1, 0): -1}]
    base_singular = [0, 0]
    singular = certificado_hensel_mv(sistema_singular, p, e, base_singular)
    fantasmas = testigos_fantasma_cuspide(p, e)
    return {
        "p": p,
        "e": e,
        "unico": {
            "sistema": _serializar_sistema(sistema_unico),
            "base": base_unico,
            "jacobiano_mod_p": unico["jacobiano_mod_p"],
            "det_mod_p": unico["det_mod_p"],
            "levantamiento": unico["levantamiento"],
            "verificado": unico["verificado"],
        },
        "singular": {
            "sistema": _serializar_sistema(sistema_singular),
            "base": base_singular,
            "jacobiano_mod_p": singular["jacobiano_mod_p"],
            "det_mod_p": singular["det_mod_p"],
            "testigos_fantasma": fantasmas,
        },
    }


def construir_nullstellensatz():
    """Certificados de ``1 in I`` y controles negativos de ``v0.3.0``."""
    entradas = []
    for caso in casos_unsat():
        if "circuito" in caso:
            generadores = generadores_privados(caso["circuito"],
                                               caso["orden"])
        else:
            generadores = caso["generadores"]
        max_pasos = caso.get("max_pasos", MAX_PASOS_GROEBNER)
        resultado = certificado_unitario(generadores, caso["p"], max_pasos)
        entrada = {
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": caso["p"],
            "generadores": serializar_sistema(generadores),
            "max_pasos": max_pasos,
            "resultado": resultado,
        }
        if "circuito" in caso:
            entrada["circuito"] = caso["circuito"]
            entrada["orden"] = caso["orden"]
        entradas.append(entrada)
    return entradas


def construir_implicacion():
    """Certificados de ``v0.4.0``: ideal, radical y contraejemplo."""
    entradas = []
    for caso in casos_implicacion():
        generadores = [normalizar_polinomio(f, caso["p"])
                       for f in caso["generadores"]]
        objetivo = normalizar_polinomio(caso["objetivo"], caso["p"])
        max_pasos = caso.get("max_pasos", MAX_PASOS_GROEBNER)
        resultado = certificado_membresia(
            generadores, objetivo, caso["p"], max_pasos)
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": caso["p"],
            "generadores": serializar_sistema(generadores),
            "objetivo": serializar_polinomio(objetivo),
            "max_pasos": max_pasos,
            "resultado": resultado,
        })
    return entradas


def construir_obstruccion_p_adica():
    """Certificados de ``v0.4.0``: obstruccion y ramificacion p-adica."""
    entradas = []
    for caso in casos_obstruccion():
        resultado = certificado_obstruccion(
            caso["sistema"], caso["p"], caso["base"])
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "p": caso["p"],
            "sistema": _serializar_sistema(caso["sistema"]),
            "base": list(caso["base"]),
            "resultado": resultado,
        })
    return entradas


def construir_kron_kennelly():
    """H_ZK_35: Kennelly, Kron y condensacion sobre el primo de BN254."""
    return auditar_kennelly_kron()


def construir_simanzik_whitney():
    """H_ZK_37 y H_ZK_38: teoria de Schur y auditoria R1CS de K4."""
    return {
        "teoria": auditar_simanzik_whitney(),
        "r1cs": construir_condensacion_simanzik_whitney(),
    }


def construir_tutte_y_flujos_fp():
    """H_ZK_39 y H_ZK_40: Tutte bivariado y flujos nulos en ningun lugar."""
    return {
        "teoria": auditar_tutte_flujos(),
        "r1cs": construir_tutte_flujos(),
    }


def construir_tutte_y_coloracion():
    """H_ZK_41 y H_ZK_42: cromatico planar y coloracion propia en R1CS."""
    return {
        "teoria": auditar_tutte_coloracion(),
        "r1cs": construir_tutte_coloracion(),
    }


def construir_tutte_fiabilidad():
    """H_ZK_44: polinomio de fiabilidad de todas las terminales."""
    return auditar_tutte_fiabilidad()


def construir_tutte_flujos_sin_ceros():
    """H_ZK_47: polinomio de flujos sin ceros sobre ``Z_k``."""
    return auditar_tutte_flujos_sin_ceros()


def construir_tutte_flujo_sin_ceros_r1cs():
    """H_ZK_48: flujo sin ceros mod 4 de K4 en R1CS binario."""
    return construir_tutte_flujo_sin_ceros()


def construir_tutte_potts_fk():
    """H_ZK_50: particion de Potts / Fortuin-Kasteleyn sobre Z."""
    return auditar_tutte_potts_fk()


def construir_tutte_dag_aciclico_r1cs():
    """H_ZK_51: orientaciones aciclicas de K4 en R1CS binario."""
    return construir_tutte_dag_aciclico()


def construir_tutte_bipolar_r1cs():
    """H_ZK_54: orientaciones bipolares de K4 en R1CS binario."""
    return construir_tutte_bipolar()


def construir_tutte_beta_bipolar():
    """H_ZK_53: invariante beta de Crapo y orientaciones bipolares."""
    return auditar_tutte_beta_bipolar()


def construir_tutte_greene_zaslavsky():
    """H_ZK_56: beta de Crapo por la derivada del cromatico."""
    return auditar_tutte_greene_zaslavsky()


def construir_tutte_calibre_r1cs():
    """H_ZK_57: fijacion de calibre y maleabilidad de K4 en R1CS."""
    return construir_tutte_calibre()


def construir_tutte_flujo_nowhere_zero():
    """H_ZK_59: polinomio de flujos nulos en ningun lugar ``F_G``."""
    return auditar_tutte_flujo_nowhere_zero()


def construir_tutte_flujo_v4_r1cs():
    """H_ZK_60: flujo sin ceros sobre ``V4`` de K4 en R1CS binario."""
    return construir_tutte_flujo_v4()


def construir_tutte_ciclos_cortes_f2():
    """H_ZK_62: ciclos y cortes binarios de los seis grafos canonicos."""
    return auditar_tutte_ciclos_cortes_f2()


def construir_tutte_ciclos_f2_r1cs():
    """H_ZK_63: espacio de ciclos F2 de K4 en R1CS binario."""
    return construir_tutte_ciclos_f2()


def construir_tutte_biciclos_f2_teoria():
    """H_ZK_65: espacio biciclico B(G) = C(G) interseccion Z(G)."""
    return auditar_tutte_biciclos_f2()


def construir_tutte_biciclos_f2_r1cs():
    """H_ZK_66: espacio biciclico de K4 en R1CS binario."""
    return construir_tutte_biciclos_f2()


def construir_tutte_orientaciones_aciclicas():
    """H_ZK_68: orientaciones aciclicas, totalmente ciclicas y dualidad."""
    return auditar_tutte_orientaciones_aciclicas()


def construir_tutte_aciclico_k4_r1cs():
    """H_ZK_69: orientaciones aciclicas de K4 en R1CS binario."""
    return _construir_tutte_aciclico_k4_r1cs()


def construir_tutte_jacobiano_grafica():
    """H_ZK_71: jacobiano de la grafica, SNF y colapso modular."""
    return auditar_tutte_jacobiano_grafica()


def construir_laplaciano_k4_r1cs_seccion():
    """H_ZK_72: laplaciano de K4 en R1CS y torsion invisible."""
    return construir_laplaciano_k4_r1cs()


def construir_tutte_platonicos():
    """H_ZK_73: los cinco solidos platonicos y sus duales."""
    return auditar_tutte_platonicos()


def construir_torsion_calibre():
    """H_ZK_74: la identidad calibre--torsion en once graficas."""
    return auditar_torsion_calibre()


def construir_torsion_dual():
    """H_ZK_75: el grupo critico completo de los pares duales."""
    return auditar_torsion_dual()


def construir_exponente_simetria():
    """H_ZK_76: exponente del grupo critico frente a las rotaciones."""
    return auditar_exponente_simetria()


def construir_torsion_obstruccion():
    """H_ZK_77: leyes de conservacion mod p y preimagen entera."""
    return auditar_obstruccion()


def construir_dualidad_planar():
    """H_ZK_78: Cori--Rossin en prismas y bipiramides."""
    return auditar_dualidad_planar()


def construir_torsion_desconexa():
    """H_ZK_78: la formula aditiva con varias componentes."""
    return auditar_torsion_desconexa()


def construir_r1cs_smith():
    """H_ZK_81: forma normal de Smith rectangular del jacobiano."""
    return auditar_r1cs_smith()


def construir_sandpile_dhar():
    """H_ZK_82: quemado de Dhar y dualidad de Tutte."""
    return auditar_sandpile_dhar()


def construir_auditoria_externa():
    """H_ZK_83: auditor externo de R1CS y de su jacobiano entero."""
    return auditar_externo()


def construir_estado_progresivo():
    """H_ZK_84: cadena compacta de las hipotesis del ciclo."""
    return _construir_estado_progresivo()


def construir_sonoridad_dof():
    """H_ZK_85: tres capas de sonoridad y grados de libertad."""
    return auditar_sonoridad_dof()


def construir_reticulo_interfaz():
    """H_ZK_86: reticulo de interfaz y frontera c_i contra k."""
    return auditar_reticulo_interfaz()


def construir_dualidad_unos():
    """H_ZK_87: dualidad planar y ley de unos."""
    return auditar_dualidad_unos()


def construir_hipercubo_sandpile():
    """H_ZK_88: espectro 2-adico y exponente del hipercubo."""
    return auditar_hipercubo_sandpile()


def construir_cono_isotropo():
    """H_ZK_89: solucionador exacto del cono isotropo."""
    return auditar_cono_isotropo()


def construir_holonomia_gadgets():
    """H_ZK_90: holonomia de ciclos de gadgets y torsion ciclica."""
    return auditar_holonomia_gadgets()


def construir_matroide_dual():
    """H_ZK_91: dualidad de matroides regulares no planares."""
    return auditar_matroide_dual()


def construir_interseccion_conicas():
    """H_ZK_92: cono isotropo con k_p = 3 por subespacios y resultante."""
    return auditar_interseccion_conicas()


def construir_red_gadgets():
    """H_ZK_93: torsion global frente a holonomias de ciclos de gadgets."""
    return auditar_red_gadgets()


def construir_autodualidad():
    """H_ZK_94: obstruccion de paridad y autodualidad de matroides."""
    return auditar_autodualidad()


def construir_cono_cuadratico():
    """H_ZK_95: recuento proyectivo exacto del cono cuadratico."""
    return auditar_cono_cuadratico()


def construir_holonomia_red():
    """H_ZK_96: factorizacion de menores y frontera de Delta_ciclo."""
    return auditar_holonomia_red()


def construir_matroide_ortogonal():
    """H_ZK_97: matroide ortogonal explicito y determinante apilada."""
    return auditar_matroide_ortogonal()


def construir_cristalografia():
    """H_ZK_98: restriccion cristalografica phi(n) <= d."""
    return auditar_cristalografia()


def construir_gauss_bonnet():
    """H_ZK_99: Gauss-Bonnet discreto y el 12 de los fullerenos."""
    return auditar_gauss_bonnet()


def construir_aureo():
    """H_ZK_100: modulo de frecuencias Z[phi]^2 y escision por 5."""
    return auditar_aureo()


def construir_anchura_afin():
    """H_ZK_101: anchura afin, exponente de Ax-Katz y puente de Legendre."""
    return auditar_anchura_afin()


def construir_conicas_afines():
    """H_ZK_102: tabla de conicas afines, unicidad y muro de genero."""
    return auditar_conicas_afines()


def construir_flujo_tutte():
    """H_ZK_103: canarios de flujo, puentes y rango de la incidencia."""
    return auditar_flujo_tutte()


def construir_recibo():
    entradas = []
    for caso in casos():
        resultado = decidir(caso["circuito"], caso["dominio"])
        entradas.append({
            "nombre": caso["nombre"],
            "descripcion": caso["descripcion"],
            "circuito": caso["circuito"],
            "dominio": _dominio_a_json(caso["dominio"]),
            "resultado": resultado,
        })
    recibo = {
        "esquema": ESQUEMA,
        "version": __version__,
        "p": P,
        "casos": entradas,
        "algebra": construir_algebra(),
        "nullstellensatz": construir_nullstellensatz(),
        "hensel": construir_hensel(),
        "hensel_multivariado": construir_hensel_multivariado(),
        "implicacion": construir_implicacion(),
        "obstruccion_p_adica": construir_obstruccion_p_adica(),
        "circuitos_binarios": construir_circuitos_binarios(),
        "stickelberger": construir_stickelberger(),
        "eliminacion": construir_eliminacion(),
        "jacobson": construir_jacobson(),
        "equivalencia": construir_equivalencia(),
        "saturacion": construir_saturacion(),
        "hilbert": construir_hilbert(),
        "radical": construir_radical(),
        "sizigias": construir_sizigias(),
        "primaria": construir_primaria(),
        "resolucion": construir_resolucion(),
        "poda_binaria": construir_poda_binaria(),
        "koszul": construir_koszul(),
        "fibra_noether": construir_fibra_noether(),
        "auditoria_binaria": construir_auditoria_binaria(),
        "discriminante": construir_discriminante(),
        "blindaje_r1cs": construir_blindaje_r1cs(),
        "composicion_r1cs": construir_composicion_r1cs(),
        "jacobiana": construir_jacobiana(),
        "cadena_r1cs": construir_cadena_r1cs(),
        "cono_tangente": construir_cono_tangente(),
        "dag_r1cs": construir_dag_r1cs(),
        "energia_red": construir_energia_red(),
        "energia_r1cs": construir_energia_r1cs(),
        "thomson_malla": construir_thomson_malla(),
        "flujo_malla": construir_flujo_malla_r1cs(),
        "kron_kennelly": construir_kron_kennelly(),
        "estrella_triangulo": construir_condensacion_estrella_triangulo(),
        "simanzik_whitney": construir_simanzik_whitney(),
        "tutte_y_flujos_fp": construir_tutte_y_flujos_fp(),
        "tutte_coloracion": construir_tutte_y_coloracion(),
        "tutte_fiabilidad": construir_tutte_fiabilidad(),
        "tutte_conectividad": construir_tutte_conectividad(),
        "tutte_flujos_sin_ceros": construir_tutte_flujos_sin_ceros(),
        "tutte_flujo_sin_ceros_r1cs":
            construir_tutte_flujo_sin_ceros_r1cs(),
        "tutte_potts_fk": construir_tutte_potts_fk(),
        "tutte_dag_aciclico_r1cs": construir_tutte_dag_aciclico_r1cs(),
        "tutte_bipolar_r1cs": construir_tutte_bipolar_r1cs(),
        "tutte_beta_bipolar": construir_tutte_beta_bipolar(),
        "tutte_greene_zaslavsky": construir_tutte_greene_zaslavsky(),
        "tutte_calibre_maleabilidad_r1cs": construir_tutte_calibre_r1cs(),
        "tutte_flujo_nowhere_zero": construir_tutte_flujo_nowhere_zero(),
        "tutte_flujo_v4_r1cs": construir_tutte_flujo_v4_r1cs(),
        "tutte_ciclos_cortes_f2": construir_tutte_ciclos_cortes_f2(),
        "tutte_ciclos_f2_r1cs": construir_tutte_ciclos_f2_r1cs(),
        "tutte_biciclos_f2": construir_tutte_biciclos_f2_teoria(),
        "tutte_biciclos_f2_r1cs": construir_tutte_biciclos_f2_r1cs(),
        "tutte_orientaciones_aciclicas":
            construir_tutte_orientaciones_aciclicas(),
        "tutte_aciclico_k4_r1cs": construir_tutte_aciclico_k4_r1cs(),
        "tutte_jacobiano_grafica": construir_tutte_jacobiano_grafica(),
        "laplaciano_k4_r1cs": construir_laplaciano_k4_r1cs_seccion(),
        "tutte_platonicos": construir_tutte_platonicos(),
        "torsion_calibre": construir_torsion_calibre(),
        "torsion_dual": construir_torsion_dual(),
        "exponente_simetria": construir_exponente_simetria(),
        "torsion_obstruccion": construir_torsion_obstruccion(),
        "dualidad_planar": construir_dualidad_planar(),
        "torsion_desconexa": construir_torsion_desconexa(),
        "r1cs_smith": construir_r1cs_smith(),
        "sandpile_dhar": construir_sandpile_dhar(),
        "auditoria_externa": construir_auditoria_externa(),
        "estado_progresivo": construir_estado_progresivo(),
        "sonoridad_dof": construir_sonoridad_dof(),
        "reticulo_interfaz": construir_reticulo_interfaz(),
        "dualidad_unos": construir_dualidad_unos(),
        "hipercubo_sandpile": construir_hipercubo_sandpile(),
        "cono_isotropo": construir_cono_isotropo(),
        "holonomia_gadgets": construir_holonomia_gadgets(),
        "matroide_dual": construir_matroide_dual(),
        "interseccion_conicas": construir_interseccion_conicas(),
        "red_gadgets": construir_red_gadgets(),
        "autodualidad": construir_autodualidad(),
        "cono_cuadratico": construir_cono_cuadratico(),
        "holonomia_red": construir_holonomia_red(),
        "matroide_ortogonal": construir_matroide_ortogonal(),
        "cristalografia": construir_cristalografia(),
        "gauss_bonnet": construir_gauss_bonnet(),
        "aureo": construir_aureo(),
        "anchura_afin": construir_anchura_afin(),
        "conicas_afines": construir_conicas_afines(),
        "flujo_tutte": construir_flujo_tutte(),
    }
    return sellar(recibo)


def verificar_recibo(recibo):
    """Verificacion en proceso contra una recomputacion completa."""
    fallos = []
    if not isinstance(recibo, dict):
        return ["el recibo no es un objeto JSON"]
    fallos.extend(_problemas_tipos(recibo))
    if recibo.get("esquema") != ESQUEMA:
        fallos.append("esquema desconocido")
    if recibo.get("version") != __version__:
        fallos.append("version distinta de %s" % __version__)
    declarado = recibo.get("sha256")
    if not isinstance(declarado, str) or len(declarado) != 64:
        fallos.append("sha256 ausente o mal formado")
    elif declarado != sha256_canonico(recibo):
        fallos.append("sha256 no recomputa (mutacion de bytes)")
    esperados = {caso["nombre"]: caso for caso in casos()}
    vistos = []
    entradas = recibo.get("casos")
    if not isinstance(entradas, list):
        fallos.append("casos ausentes")
        entradas = []
    for entrada in entradas:
        if not isinstance(entrada, dict):
            fallos.append("caso no es objeto")
            continue
        nombre = entrada.get("nombre")
        vistos.append(nombre)
        esperado = esperados.get(nombre)
        if esperado is None:
            fallos.append("caso desconocido %r" % (nombre,))
            continue
        if entrada.get("circuito") != esperado["circuito"]:
            fallos.append("%s: el circuito no coincide con el canonico" % nombre)
            continue
        if entrada.get("dominio") != _dominio_a_json(esperado["dominio"]):
            fallos.append("%s: el dominio no coincide con el canonico" % nombre)
            continue
        decision = decidir(esperado["circuito"], esperado["dominio"])
        if entrada.get("resultado") != decision:
            fallos.append("%s: el resultado no recomputa" % nombre)
    if sorted(vistos) != sorted(esperados):
        fallos.append("faltan o sobran casos")
    if recibo.get("algebra") != construir_algebra():
        fallos.append("algebra no recomputa")
    if recibo.get("nullstellensatz") != construir_nullstellensatz():
        fallos.append("nullstellensatz no recomputa")
    if recibo.get("hensel") != construir_hensel():
        fallos.append("hensel no recomputa")
    if recibo.get("hensel_multivariado") != construir_hensel_multivariado():
        fallos.append("hensel_multivariado no recomputa")
    if recibo.get("implicacion") != construir_implicacion():
        fallos.append("implicacion no recomputa")
    if recibo.get("obstruccion_p_adica") != construir_obstruccion_p_adica():
        fallos.append("obstruccion_p_adica no recomputa")
    if recibo.get("circuitos_binarios") != construir_circuitos_binarios():
        fallos.append("circuitos_binarios no recomputa")
    if recibo.get("stickelberger") != construir_stickelberger():
        fallos.append("stickelberger no recomputa")
    if recibo.get("eliminacion") != construir_eliminacion():
        fallos.append("eliminacion no recomputa")
    if recibo.get("jacobson") != construir_jacobson():
        fallos.append("jacobson no recomputa")
    if recibo.get("equivalencia") != construir_equivalencia():
        fallos.append("equivalencia no recomputa")
    if recibo.get("saturacion") != construir_saturacion():
        fallos.append("saturacion no recomputa")
    if recibo.get("hilbert") != construir_hilbert():
        fallos.append("hilbert no recomputa")
    if recibo.get("radical") != construir_radical():
        fallos.append("radical no recomputa")
    if recibo.get("sizigias") != construir_sizigias():
        fallos.append("sizigias no recomputa")
    if recibo.get("primaria") != construir_primaria():
        fallos.append("primaria no recomputa")
    if recibo.get("resolucion") != construir_resolucion():
        fallos.append("resolucion no recomputa")
    if recibo.get("poda_binaria") != construir_poda_binaria():
        fallos.append("poda_binaria no recomputa")
    if recibo.get("koszul") != construir_koszul():
        fallos.append("koszul no recomputa")
    if recibo.get("fibra_noether") != construir_fibra_noether():
        fallos.append("fibra_noether no recomputa")
    if recibo.get("auditoria_binaria") != construir_auditoria_binaria():
        fallos.append("auditoria_binaria no recomputa")
    if recibo.get("discriminante") != construir_discriminante():
        fallos.append("discriminante no recomputa")
    if recibo.get("blindaje_r1cs") != construir_blindaje_r1cs():
        fallos.append("blindaje_r1cs no recomputa")
    if recibo.get("composicion_r1cs") != construir_composicion_r1cs():
        fallos.append("composicion_r1cs no recomputa")
    if recibo.get("jacobiana") != construir_jacobiana():
        fallos.append("jacobiana no recomputa")
    if recibo.get("cadena_r1cs") != construir_cadena_r1cs():
        fallos.append("cadena_r1cs no recomputa")
    if recibo.get("cono_tangente") != construir_cono_tangente():
        fallos.append("cono_tangente no recomputa")
    if recibo.get("dag_r1cs") != construir_dag_r1cs():
        fallos.append("dag_r1cs no recomputa")
    if recibo.get("energia_red") != construir_energia_red():
        fallos.append("energia_red no recomputa")
    if recibo.get("energia_r1cs") != construir_energia_r1cs():
        fallos.append("energia_r1cs no recomputa")
    if recibo.get("thomson_malla") != construir_thomson_malla():
        fallos.append("thomson_malla no recomputa")
    if recibo.get("flujo_malla") != construir_flujo_malla_r1cs():
        fallos.append("flujo_malla no recomputa")
    if recibo.get("kron_kennelly") != construir_kron_kennelly():
        fallos.append("kron_kennelly no recomputa")
    if (recibo.get("estrella_triangulo")
            != construir_condensacion_estrella_triangulo()):
        fallos.append("estrella_triangulo no recomputa")
    if recibo.get("simanzik_whitney") != construir_simanzik_whitney():
        fallos.append("simanzik_whitney no recomputa")
    if recibo.get("tutte_y_flujos_fp") != construir_tutte_y_flujos_fp():
        fallos.append("tutte_y_flujos_fp no recomputa")
    if recibo.get("tutte_coloracion") != construir_tutte_y_coloracion():
        fallos.append("tutte_coloracion no recomputa")
    if recibo.get("tutte_fiabilidad") != construir_tutte_fiabilidad():
        fallos.append("tutte_fiabilidad no recomputa")
    if recibo.get("tutte_conectividad") != construir_tutte_conectividad():
        fallos.append("tutte_conectividad no recomputa")
    if (recibo.get("tutte_flujos_sin_ceros")
            != construir_tutte_flujos_sin_ceros()):
        fallos.append("tutte_flujos_sin_ceros no recomputa")
    if (recibo.get("tutte_flujo_sin_ceros_r1cs")
            != construir_tutte_flujo_sin_ceros_r1cs()):
        fallos.append("tutte_flujo_sin_ceros_r1cs no recomputa")
    if recibo.get("tutte_potts_fk") != construir_tutte_potts_fk():
        fallos.append("tutte_potts_fk no recomputa")
    if (recibo.get("tutte_dag_aciclico_r1cs")
            != construir_tutte_dag_aciclico_r1cs()):
        fallos.append("tutte_dag_aciclico_r1cs no recomputa")
    if (recibo.get("tutte_bipolar_r1cs")
            != construir_tutte_bipolar_r1cs()):
        fallos.append("tutte_bipolar_r1cs no recomputa")
    if (recibo.get("tutte_beta_bipolar")
            != construir_tutte_beta_bipolar()):
        fallos.append("tutte_beta_bipolar no recomputa")
    if (recibo.get("tutte_greene_zaslavsky")
            != construir_tutte_greene_zaslavsky()):
        fallos.append("tutte_greene_zaslavsky no recomputa")
    if (recibo.get("tutte_calibre_maleabilidad_r1cs")
            != construir_tutte_calibre_r1cs()):
        fallos.append("tutte_calibre_maleabilidad_r1cs no recomputa")
    if (recibo.get("tutte_flujo_nowhere_zero")
            != construir_tutte_flujo_nowhere_zero()):
        fallos.append("tutte_flujo_nowhere_zero no recomputa")
    if (recibo.get("tutte_flujo_v4_r1cs")
            != construir_tutte_flujo_v4_r1cs()):
        fallos.append("tutte_flujo_v4_r1cs no recomputa")
    if (recibo.get("tutte_ciclos_cortes_f2")
            != construir_tutte_ciclos_cortes_f2()):
        fallos.append("tutte_ciclos_cortes_f2 no recomputa")
    if (recibo.get("tutte_ciclos_f2_r1cs")
            != construir_tutte_ciclos_f2_r1cs()):
        fallos.append("tutte_ciclos_f2_r1cs no recomputa")
    if (recibo.get("tutte_biciclos_f2")
            != construir_tutte_biciclos_f2_teoria()):
        fallos.append("tutte_biciclos_f2 no recomputa")
    if (recibo.get("tutte_biciclos_f2_r1cs")
            != construir_tutte_biciclos_f2_r1cs()):
        fallos.append("tutte_biciclos_f2_r1cs no recomputa")
    if (recibo.get("tutte_orientaciones_aciclicas")
            != construir_tutte_orientaciones_aciclicas()):
        fallos.append("tutte_orientaciones_aciclicas no recomputa")
    if (recibo.get("tutte_aciclico_k4_r1cs")
            != construir_tutte_aciclico_k4_r1cs()):
        fallos.append("tutte_aciclico_k4_r1cs no recomputa")
    if (recibo.get("tutte_jacobiano_grafica")
            != construir_tutte_jacobiano_grafica()):
        fallos.append("tutte_jacobiano_grafica no recomputa")
    if (recibo.get("laplaciano_k4_r1cs")
            != construir_laplaciano_k4_r1cs_seccion()):
        fallos.append("laplaciano_k4_r1cs no recomputa")
    if (recibo.get("tutte_platonicos") != construir_tutte_platonicos()):
        fallos.append("tutte_platonicos no recomputa")
    if (recibo.get("torsion_calibre") != construir_torsion_calibre()):
        fallos.append("torsion_calibre no recomputa")
    if recibo.get("torsion_dual") != construir_torsion_dual():
        fallos.append("torsion_dual no recomputa")
    if recibo.get("exponente_simetria") != construir_exponente_simetria():
        fallos.append("exponente_simetria no recomputa")
    if (recibo.get("torsion_obstruccion")
            != construir_torsion_obstruccion()):
        fallos.append("torsion_obstruccion no recomputa")
    if recibo.get("dualidad_planar") != construir_dualidad_planar():
        fallos.append("dualidad_planar no recomputa")
    if recibo.get("torsion_desconexa") != construir_torsion_desconexa():
        fallos.append("torsion_desconexa no recomputa")
    if recibo.get("r1cs_smith") != construir_r1cs_smith():
        fallos.append("r1cs_smith no recomputa")
    if recibo.get("sandpile_dhar") != construir_sandpile_dhar():
        fallos.append("sandpile_dhar no recomputa")
    if (recibo.get("auditoria_externa")
            != construir_auditoria_externa()):
        fallos.append("auditoria_externa no recomputa")
    if (recibo.get("estado_progresivo")
            != construir_estado_progresivo()):
        fallos.append("estado_progresivo no recomputa")
    if (recibo.get("sonoridad_dof")
            != construir_sonoridad_dof()):
        fallos.append("sonoridad_dof no recomputa")
    if (recibo.get("reticulo_interfaz")
            != construir_reticulo_interfaz()):
        fallos.append("reticulo_interfaz no recomputa")
    if (recibo.get("dualidad_unos")
            != construir_dualidad_unos()):
        fallos.append("dualidad_unos no recomputa")
    if (recibo.get("hipercubo_sandpile")
            != construir_hipercubo_sandpile()):
        fallos.append("hipercubo_sandpile no recomputa")
    if (recibo.get("cono_isotropo")
            != construir_cono_isotropo()):
        fallos.append("cono_isotropo no recomputa")
    if (recibo.get("holonomia_gadgets")
            != construir_holonomia_gadgets()):
        fallos.append("holonomia_gadgets no recomputa")
    if (recibo.get("matroide_dual")
            != construir_matroide_dual()):
        fallos.append("matroide_dual no recomputa")
    if (recibo.get("interseccion_conicas")
            != construir_interseccion_conicas()):
        fallos.append("interseccion_conicas no recomputa")
    if (recibo.get("red_gadgets")
            != construir_red_gadgets()):
        fallos.append("red_gadgets no recomputa")
    if (recibo.get("autodualidad")
            != construir_autodualidad()):
        fallos.append("autodualidad no recomputa")
    if (recibo.get("cono_cuadratico")
            != construir_cono_cuadratico()):
        fallos.append("cono_cuadratico no recomputa")
    if (recibo.get("holonomia_red")
            != construir_holonomia_red()):
        fallos.append("holonomia_red no recomputa")
    if (recibo.get("matroide_ortogonal")
            != construir_matroide_ortogonal()):
        fallos.append("matroide_ortogonal no recomputa")
    if (recibo.get("cristalografia")
            != construir_cristalografia()):
        fallos.append("cristalografia no recomputa")
    if (recibo.get("gauss_bonnet")
            != construir_gauss_bonnet()):
        fallos.append("gauss_bonnet no recomputa")
    if (recibo.get("aureo")
            != construir_aureo()):
        fallos.append("aureo no recomputa")
    if (recibo.get("anchura_afin")
            != construir_anchura_afin()):
        fallos.append("anchura_afin no recomputa")
    if (recibo.get("conicas_afines")
            != construir_conicas_afines()):
        fallos.append("conicas_afines no recomputa")
    if (recibo.get("flujo_tutte")
            != construir_flujo_tutte()):
        fallos.append("flujo_tutte no recomputa")
    return fallos


def escribir_artefactos(directorio="."):
    recibo = construir_recibo()
    ruta_recibo = os.path.join(directorio, NOMBRE_RECIBO)
    ruta_verificador = os.path.join(directorio, NOMBRE_VERIFICADOR)
    with open(ruta_recibo, "w", encoding="utf-8", newline="\n") as f:
        f.write(json_canonico(recibo))
    with open(ruta_verificador, "w", encoding="utf-8", newline="\n") as f:
        f.write(TEXTO_VERIFICADOR_CIRCUITO)
    escribir_estado_progresivo(directorio)
    return recibo


def leer_recibo(ruta):
    with open(ruta, "r", encoding="utf-8") as f:
        return json.load(f)
