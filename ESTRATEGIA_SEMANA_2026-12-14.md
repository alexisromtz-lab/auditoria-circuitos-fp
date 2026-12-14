<!-- Documento interno de trabajo. No se publica ni se envia. -->

# Estrategia de la semana (14 al 18 de diciembre de 2026)

Este documento ordena los cuatro repositorios en un solo plan: que sale, en
que orden, con que prueba y que se queda local.

## 1. La regla de la semana

Tres fechas fijas:

| dia | que pasa | criterio para seguir |
|---|---|---|
| lunes 14 | lanzamiento en Hacker News de `FormalizacionMonotile v1.1.0` | el tag existe y el recibo de axiomas esta publicado |
| martes 15 | `git push` de los cortes locales | HTTP `200` en cada enlace que aparece en el texto |
| miercoles 16 | primeros correos a CIMAT, IIMAS y CINVESTAV | las cinco secciones de `CHECKLIST_ENVIO.md` en verde |

Nada se envia antes del miercoles. Nada se publica sin su recibo. Una cifra
sin comando reproducible no entra en ningun texto.

## 2. Los cuatro repositorios y su papel

| repositorio | que prueba | papel en el plan |
|---|---|---|
| `formalizacion-monotile` | `25 966` teoremas con nombre en `128` modulos; nucleo constructivo de `33` modulos sin `Classical.choice` | es la pieza del lunes: es la que se entiende sin contexto |
| `auditoria-circuitos-fp` | circuito FP completo y portable; recibo de `2 869 290` bytes | es la pieza de ingenieria: paga el correo B2B |
| `puente-unificado-obstruccion` | `45` versiones, `181` leyes `H_UNI_*`; rigidez, reticulos, densidad | es la pieza de matematica: paga el correo academico |
| `exact-lattice-quantiles` | margen de fase exacto en aritmetica racional | es la pieza de metodo: cero flotantes, cero dependencias |

Las cuatro comparten una sola disciplina, y esa es la historia:

> Cada afirmacion trae su recibo. El recibo se recalcula con un comando. Si el
> comando no da el mismo `sha256`, la cifra no se usa.

## 3. Puertas verificadas el domingo 13

Salidas literales de este equipo:

| puerta | comando | resultado |
|---|---|---|
| 1 | `python3 -B verificar_circuito_autonomo.py` (`auditoria-circuitos-fp`) | RC `0`; recibo valido de `2 869 290` bytes, `sha256 e5a96997804d9708`; `1 min 10 s` |
| 2 | `python3 -B auditar_reticulo_pqc.py` (`puente-unificado-obstruccion`) | RC `0`; `sha256 1f0dd33d…0e9063`; ML-KEM grado `2` (NTT incompleta), ML-DSA y Falcon grado `1` (NTT completa); `0,3 s` |
| 3 | `python3 -B verificar_unificacion_autonomo.py` (`puente-unificado-obstruccion`) | pendiente: cierra con `v0.45.0` y `H_UNI_181` |
| 4 | `python3 scripts/auditar_axiomas.py` (`formalizacion-monotile`) | RC `0`; `128` modulos, `25 966` teoremas, `0` fuera de techo, `0` sin resolver; `31 296` constantes en `127` modulos; nucleo `33` modulos, `604` teoremas, `1 267` constantes, `0` con `Classical.choice`; sella `a56e15b` |

Detalle en `docs/publicaciones/borradores/universidades/CHECKLIST_ENVIO.md`.

## 4. Conexiones que ya existen (y que nadie ha contado juntas)

1. **El mismo objeto por dos lados: rigidez y densidad.** La lente de
   rigidez mide `Ω = G M Gᵀ`, sus estratos y su soporte (`H_UNI_108`–`H_UNI_124`).
   La lente nueva mide reticulos: densidad exacta (`H_UNI_179`), particion
   `L2` (`H_UNI_180`) y el certificado positivo de Leech con `196 560`
   vectores minimos (`H_UNI_181`). Las dos hablan de Gram. Es el camino
   natural para una nota conjunta: un solo `Ω`, dos invariantes.
2. **Codigo de Golay y retículo de Leech en la misma construccion.**
   `H_UNI_181` obtiene `C = D + E` de dimension `12`, peso minimo `16`, y
   construye `Gamma = L^3 + (1/2)C` entero, par, de covolumen `1`. Esto abre
   la puerta a codigos: lo que hoy es un teorema de reticulos es tambien un
   enunciado de codigos, que es el lenguaje de la criptografia post-cuantica.
3. **Aritmetica exacta como criterio comun.** `exact-lattice-quantiles`
   devuelve `Fraction`; el puente no usa flotantes; la formalizacion no usa
   `Classical.choice` en su nucleo. Tres repositorios, una misma decision de
   diseno. Juntos son un argumento, no tres.
4. **Anillo y traza: el puente entre NTT y Galois.** El auditor PQC mide el
   grado de la NTT en ML-KEM, ML-DSA y Falcon. El puente ya tiene la lente de
   Galois (`H_UNI_*` de descenso y accion sobre celdas). Hoy son dos
   esfuerzos; el puente es la herramienta exacta que le falta al auditor.

Lo que **no** es conexion, y conviene no decir: `exact-lattice-quantiles` no
trata reticulos de empaquetamiento. "Lattice" ahi es muestreo multi-tasa. No
unir los dos textos.

## 5. Oportunidades, por coste y redito

| oportunidad | coste | riesgo | redito |
|---|---|---|---|
| cerrar `v0.45.0` del puente y sellar el recibo | bajo (tests mecanicos) | bajo: `lake` no esta en el PATH, no se reconstruye Lean | alto: el correo academico cita una version vigente |
| crear los remotos de `puente-unificado-obstruccion` y `FormalizacionMonotile` | bajo | medio: un repo publico sin README claro resta | alto: sin esto no hay enlace en el correo |
| hacer publico `auditoria-circuitos-fp` | bajo | medio: expone el historial local | alto: es el unico repo que prueba la ingenieria |
| nota conjunta rigidez + densidad | medio | medio: hay que elegir un solo `Ω` | alto: es material nuevo, no repeticion |
| puente Galois para el auditor PQC | alto | alto: toca el auditor ya sellado | medio: solo interesa a un publico estrecho |
| tag `v0.89.0` de `exact-lattice-quantiles` | bajo | bajo: hay trabajo local sin confirmar | medio: redondea el paquete |

Orden recomendado: cerrar `v0.45.0`, resolver remotos, escribir los correos,
y dejar la nota conjunta para enero. El puente Galois no entra esta semana.

## 6. Lo que no se hace esta semana

- No se abre un quinto frente. Cuatro repositorios ya son bastantes.
- No se publica `puente-unificado-obstruccion` `v0.45.0` sin que el
  verificador autonomo lo selle.
- No se cita `v0.89.0` de `exact-lattice-quantiles` hasta que el tag exista.
- No se envian correos el lunes ni el martes, aunque el lanzamiento vaya bien.

## 7. Calendario

**Lunes 14.** Publicar en Hacker News. Solo el texto y el enlace de Zenodo.
Responder comentarios tecnicos con el comando, nunca con la cifra sola.

**Martes 15.** `git push` de los cortes. Crear los dos remotos que faltan.
Comprobar los cuatro enlaces con `curl` y anotar el codigo. Si un enlace da
`404`, no se manda el correo que lo cita.

**Miercoles 16.** Tanda de 3 a 5 correos, uno por institucion y por persona.
Anotar `fecha_envio` el mismo dia. Nada de recordatorios antes del lunes 21.

**Jueves 17 y viernes 18.** Segunda tanda, solo si la primera tiene respuesta.
El resto del tiempo: nota conjunta rigidez + densidad.

## 8. Como se mide la semana

Tres numeros, y ninguno mas:

1. comprobaciones del verificador autonomo en RC `0`;
2. enlaces del correo con HTTP `200`;
3. correos enviados con `fecha_envio` anotada.

Si los tres suben, la semana sirvio. Si uno baja, se corrige antes de seguir.

## 9. Hipotesis de avance (despues del miercoles)

Tres hipotesis, de la mas barata a la mas cara. Cada una trae el comando que
la confirma o la rompe. Ninguna se enuncia como resultado hasta pasar el
comando.

**H1. El coste de bajar `w` es exactamente `2^m` por bit.**
`k_cociente` cae `86673 -> 10834 -> 1354 -> 169 -> 21` al bajar `w` de `90` a
`86` con `b = 18`, `m = 3`: cada bit de `w` divide el cociente por `2^3 = 8`, y
`88x3 -> 86x3` paga `2` bits, o sea `64`. La formula `Q(k) = floor(k (M-1)^2 /
M)` lo explica, porque el numerador crece como `2^(w m)`.
Comando: `python3 -B portabilidad_ff_c3_pareto_limbs.py` y leer
`parte_b_frontera_por_b`.
Uso: es la frase que convierte "el trade es 64x menos encadenamiento" en una
regla que se puede citar con `m` y `b`, no con un numero suelto.
Estado: los numeros ya estan en el recibo; falta el enunciado y un test que lo
fije para los tres campos.

**H2. Un solo techo, dos lados.**
Para toda fila del recibo, `k_efec = min(k_max, k_cociente) + 1` con
`k_max = k_ops_crit - 1`, y `k_max` es el mayor testigo aceptado: `42 de 42`
pasan en `k_max` y `42 de 42` fallan en `k_max + 1`.
Comando: `python3 -B -m pytest tests/test_portabilidad_ff_c3_pareto_limbs.py
	ests/test_portabilidad_ff_c3_cadena_ops.py -q`.
Uso: si se cumple en las 5 curvas y los 3 valores de `b`, la cota deja de ser
una tabla y pasa a ser un teorema corto de cotas enteras.
Estado: **cerrada con dos formas exactas** (`PORT_25 v1.2.0`).
`k_cociente` es el mayor `k` con `k (M-2) + k // M < 2^(w m)`, porque
`(M-1)^2 = M (M-2) + 1`. `k_mul_max` es
`(2^(range_bits-1) - 2) // (m (2^w - 1)) - 1`, porque
`K_max = m (k+1) (2^w - 1) + 1` y `bits_signo = bit_length(2 K_max + 1)`.
Las dos formas reproducen las funciones de busqueda en `3 522 de 3 522`
puntos (`n_fallos_cociente = n_fallos_mul = 0`), y la regla "manda cociente
si `k_cociente < k_mul_max`, empate a signo" acierta `3 522 de 3 522`.
La version logaritmica `w (m+1) < bits_p + range_bits - 1 - bit_length(m)`
se queda en `3 516 de 3 522`: el termino `k // M` no es despreciable al
citar. Forma entera o nada.
Fuera de muestra: el barrido se ajusto con `b` de `16` a `18`. Con `b` de `19`
a `21`, no usados, las dos formas vuelven a dar `3 522 de 3 522` y cero fallos,
y el cociente sigue mandando solo en `m` de `2` a `4` (`3`, `50`, `41` puntos,
`94` en total). Lo fija `test_frontera_generaliza_fuera_de_muestra`.

**H3. Los numeros de los borradores se generan, no se escriben.**
Hoy el mismo error de una unidad aparecio en cuatro sitios escritos a mano
(`INDICE_BORRADORES.md`, `ONE_PAGER_B2B_ZK.md`, `BORRADOR_DEVTO_FF.md` y
`PLANTILLAS_CORREO.md`). La hipotesis: todo numero citado en un borrador sale
del JSON del recibo, y un test prohibe las formulas viejas.
Comando propuesto: un test que lea los `.md` de `docs/publicaciones/` y falle
si encuentra `min(k_ops_crit, k_cociente)` o una cifra que no este en el
recibo.
Coste: una hora. Es lo unico de esta lista que se puede hacer antes del
miercoles sin gastar la semana.

**H4. El filtro de factibilidad no filtra nada.**
En el barrido del recibo, `puntos_factibles == puntos_evaluados == 3 522`.
Medido hoy al recorrer `barrido()`: `bits_signo - w` solo toma `3`, `4` y `5`
(3, 1 599 y 1 920 puntos), y `check_bits = round_up(w + 5, b) >= w + 5 >=
bits_signo`, con `EPSILON = 3`. Es decir `factible` es verdadero siempre sobre
el grid medido, para `b` de 4 a 32 y `m` de 2 a 6: no hay control negativo.
Comando: recorrer `barrido()` e imprimir `Counter(bits_signo - w)` y los
puntos con `factible` falso.
Uso: o se demuestra `bits_signo <= w + 5` para todo `m` y el campo se borra
como filtro, o se declara que la factibilidad la impone el cociente, no el
signo. Hoy el recibo dice "3 522 factibles" sin haber descartado ninguno, y
esa columna invita a leer que hubo un descarte.
Estado: medido y fijado por test (`PORT_25 v1.2.0`).
`resumen.puntos_factibles = puntos_evaluados = 3 522`,
`acotado_por = {signo: 3 427, cociente: 95}`; los 95 estan en
`m in {2, 3, 4}` con limbos anchos. El test
`test_factibilidad_y_regimen_fijos` fija esas tres cifras y falla si el
filtro empieza a descartar algo.

**H5. `predicciones_ok = 3` no es una nota, es un contador roto.**
Las seis predicciones booleanas son: tres dominancias que se enunciaron para
ser refutadas (`127x2` vs `64x4`, `86x3` vs `88x3` en los dos sentidos) y tres
que se esperaban ciertas. `predicciones_ok` cuenta las verdaderas, asi que
marca `3/6` cuando en realidad no fallo ninguna. Es el mismo tipo de error que
la formula de una unidad: una cifra que parece un veredicto.
Hecho: `PREDICCIONES_DECLARADAS` (tres, con valor esperado) y
`HALLAZGOS_DOMINANCIA` (tres, medidas). El recibo publica
`parte_e2_contador_predicciones` con `declaradas: 3`, `cumplidas: 3`,
`fallidas: []` y las dominancias aparte, con su valor real (`false` las
tres). No se publica ningun cociente. Test:
`test_contador_separa_hallazgos`.

**H6. Correccion de H2: el techo que muerde es la caja, no el cociente.**
`acotado_por` vale `signo` en `3 427` de `3 522` puntos y `cociente` en `95`. Entonces "un solo techo" es falso como frase
general: en 97 por ciento del grid manda `k_max` y el cociente solo recorta
en los limbos anchos con campos pequenos.
Comando: contar `acotado_por` sobre `barrido()`.
Uso: la frase correcta es "el cociente recorta en 95 de 3 522 configuraciones;
fuera de ahi manda la caja de signo". Ya escrito en
`INDICE_BORRADORES.md`; los otros borradores citan `86x3` con `min(...)`,
que no afirma techo unico.

**Descartado.** `H_UNI_PQC_LEECH` (unir ML-KEM con `Lambda24` por via BDD):
ML-KEM no decodifica por BDD y `delta_c^2 = 1` no entra en la cota de DFR.
Seria analogia, no teorema. La via honesta de DFR es probabilidad exacta con
`Fraction` y DP entero sobre CBD (`eta = 2`): 2 o 3 dias, en enero.
