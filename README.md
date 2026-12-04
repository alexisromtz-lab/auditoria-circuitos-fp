# auditoria-circuitos-fp

Auditoría exacta y reproducible de grados de libertad, colisiones de testigos,
unicidad algebraica, insatisfacibilidad por Nullstellensatz efectivo,
pertenencia a ideales y radicales, y obstrucciones y ramificaciones p-ádicas
en circuitos aritméticos R1CS sobre \(\mathbb F_p\), con un anexo de
levantamiento de Hensel univariado y multivariado sobre
\(\mathbb Z/p^k\mathbb Z\).

Versión `0.4.0`. Solo biblioteca estándar de Python, aritmética entera
exacta, cero `float`, cero red y cero reloj en los artefactos.

## Qué decide y qué no

El repositorio separa deliberadamente los niveles de evidencia. No los mezcla.

| Nivel | Qué es | Cómo se certifica |
|---|---|---|
| Dimensión tangente | Nulidad del jacobiano en el testigo | Álgebra lineal modular exacta |
| Colisión | Dos testigos distintos, válidos y con el mismo vector público | Exhibición de ambos testigos |
| Unicidad algebraica | La base de Gröbner reducida es \( [x_1-a_1,\dots,x_k-a_k] \) | Buchberger `lex` reproducible |
| Unicidad aritmética en \(\mathbb F_p\) | El eliminante tiene una sola raíz en \(\mathbb F_p \), aunque su grado algebraico sea mayor | \( \gcd(g(x),x^p-x) \) y extracción exacta de raíces |
| Unicidad en un dominio | Una sola solución en un dominio declarado | Enumeración exhaustiva y acotada |
| Insatisfacibilidad en la clausura | \(1\in I\) | Cofactores \(h_i\) con \(\sum_i h_i f_i=1\) |

Un jacobiano de rango completo **no** se interpreta como unicidad global. Una
dirección nula **no** se interpreta automáticamente como colisión. La unicidad
algebraica no se deduce del rango jacobiano: se certifica con una base de
Gröbner reducida. Cuando el método no decide, el resultado es `no_decidido`.

## Casos canónicos

Con \(p=101\), variables \([1, x, b_0, b_1]\), `n_pub = 2` y la variable
constante fijada a 1:

| Caso | Restricciones | Resultado | Evidencia |
|---|---|---|---|
| `vulnerable_lineal` | \(x=b_0+2b_1\) | `colision` | \(x=1\) admite \([1,1,1,0]\) y \([1,1,100,1]\) |
| `blindado_booleano` | \(x=b_0+2b_1\), \(b_0^2=b_0\), \(b_1^2=b_1\) | `unico_global` | Enumeración de \(\{0,1\}^2\): 1 solución |
| `cuadratico_producto` | \(x=b_0b_1\) | `colision` | Enumeración de \(\mathbb F_{101}^2\): 100 soluciones |

En el caso vulnerable la dimensión tangente es 1. En el blindado es 0, pero
la unicidad se certifica por el dominio booleano, no por el rango. En el
cuadrático la dimensión tangente es 1 y, sin embargo, el dominio completo
contiene 100 aperturas distintas para \(x=1\); el jacobiano no las decide.

## Casos algebraicos `v0.2.0`

El recibo añade cinco certificados que no enumeran \(\mathbb F_p^k\):

| Caso | Método | Resultado |
|---|---|---|
| `blindado_booleano_p1000003` | `groebner_lex` | `unico_algebraico` |
| `is_zero_blindado` | `groebner_lex` | `unico_algebraico` |
| `is_zero_vulnerable` | `ideal_nulo` | `colision` |
| `aritmetico_cubica` | `eliminacion_triangular` | `unico_aritmetico_fp` |
| `conica_rotacion` | `eliminacion_curva` | `colision` |

Los dos primeros certifican que la base reducida es exactamente
\([x_i-a_i]\); por tanto el ideal es maximal y la solución es única en todo
\(\mathbb F_p^k\), sin enumerar. Se valida con \(p=1000003\) que el método no
depende de que \(p\) sea pequeño.

`aritmetico_cubica` distingue unicidad sobre \(\overline{\mathbb F_p}\) de
unicidad sobre \(\mathbb F_p\). El eliminante
\(x^3-3x^2-2x+6\) tiene tres raíces algebraicas, pero
\(\gcd(g(x),x^p-x)=x-3\): una sola raíz en \(\mathbb F_{101}\). La solución se
reconstruye por sustitución triangular.

`conica_rotacion` estudia \(u^2+v^2\equiv1\pmod{101}\) con \(w^*=(1,0)\).
La dirección tangente \((0,1)\) cumple \(Q(d,d)=d_v^2\not\equiv0\), así que la
recta tangente no está contenida en la variedad. La colisión se obtiene
cortando por \(u=0\): queda \(v^2-1\), con raíces \(\{1,100\}\), y el testigo
exhibido es \((1,0,1,0,1)\).

## Insatisfacibilidad `v0.3.0`: H_ZK_7

Sea \(I=\langle f_1,\dots,f_m\rangle\subseteq\mathbb F_p[x_1,\dots,x_k]\).
El teorema de los ceros de Hilbert da

\[
V(I)=\varnothing\ \text{en }\overline{\mathbb F_p}^{\,k}
\iff 1\in I
\iff \exists\,h_1,\dots,h_m:\ \sum_{i=1}^m h_i f_i=1.
\]

El recibo `v3` lleva los generadores \(f_i\), los cofactores \(h_i\) y la
identidad. El auditor autónomo comprueba la identidad **directamente** por
multiplicación y suma de polinomios; no necesita confiar en una nueva
ejecución de Buchberger. La construcción interna sí usa una variante de
Buchberger que arrastra una fila de representación por cada elemento de la
base, incluyendo la reducción de colas y los generadores nulos.

| Caso | Sistema | Estado |
|---|---|---|
| `unsat_lineal_x0_x1` | \(x=0,\ x-1=0\) | `insatisfacible_clausura` |
| `unsat_booleano_b2_b` | \(b^2-b=0,\ b-2=0\) | `insatisfacible_clausura` |
| `unsat_gcd_x2_menos_1_x_menos_2` | \(x^2-1=0,\ x-2=0\) | `insatisfacible_clausura` |
| `falso_unsat_x2_menos_2` | \(x^2-2=0\) sobre \(\mathbb F_{101}\) | `sin_solucion_fp_sin_certificado` |
| `unsat_circuito_publico` | R1CS con \(x=0\) y \(x-1=0\) para el mismo público | `insatisfacible_clausura` |
| `presupuesto_control` | \(x^2-1,\ x^2-2\) con `max_pasos=0` | `presupuesto_agotado` |

El cuarto caso es la frontera honesta: \(x^2-2\) no tiene raíz en
\(\mathbb F_{101}\), pero sí en \(\mathbb F_{101^2}\); por tanto su ideal no
es \((1)\) y **no existe** certificado de Nullstellensatz. El estado
`sin_solucion_fp_sin_certificado` lo declara explícitamente en lugar de emitir
un falso positivo. Si Buchberger agota `MAX_PASOS_GROEBNER`, el estado es
`presupuesto_agotado` y no se publica una base parcial.

En el verificador autónomo se exige `len(generadores) == len(cofactores) > 0`,
dimensión uniforme \(k\), coeficientes reducidos en \([0,p-1]\) y
\(\sum_i h_i f_i\equiv1\pmod p\). Un cofactor alterado se detecta aunque el
recibo se reselle con un `sha256` nuevo.

## Pertenencia a ideal y radical `v0.4.0`: H_ZK_8

Dado \(I=\langle f_1,\dots,f_m\rangle\subseteq\mathbb F_p[x_1,\dots,x_k]\) y
un objetivo \(g\), el recibo `v4` distingue la evidencia disponible:

| Estado | Certificado publicado |
|---|---|
| `implicado_ideal` | cofactores \(h_i\) con \(g=\sum_i h_i f_i\) |
| `implicado_radical` | cofactores y testigo de Rabinowitsch en \(\mathbb F_p[x,t]\): \(1=\sum_i h_i f_i+h_t(1-tg)\) |
| `no_implicado` | punto \(w\) con \(f_i(w)=0\) y \(g(w)\neq0\) |
| `presupuesto_agotado` | Buchberger no cerró dentro del límite |
| `no_decidido` | no hay certificado ni contraejemplo acotado |

La pertenencia al radical se decide por el truco de Rabinowitsch: \(g\) está
en \(\sqrt I\) si y solo si \(1\in I+(1-tg)\). No se infiere del grado ni de
la dimensión de la variedad. El caso canónico es \(I=(x^2,y-x)\): \(x^2\)
está en \(I\), \(x\) está en \(\sqrt I\setminus I\), y \(x-1\) se refuta con el
punto \((0,0)\). El verificador autónomo multiplica y suma los polinomios
directamente, sin volver a ejecutar Buchberger.

## Obstrucción y ramificación p-ádica `v0.4.0`: H_ZK_9

Sea \(w^*\) una solución de \(F\equiv0\pmod p\) con jacobiano \(J=\mathrm dF(w^*)\)
singular. Todo levantamiento a \(\mathbb Z/p^2\mathbb Z\) tiene la forma
\(w=w^*+pu\). Escribiendo \(c=F(w^*)/p\pmod p\), la ecuación de Taylor da
\(Ju\equiv-c\pmod p\).

* Si el sistema lineal es incompatible, existe un testigo dual \(\lambda\) con
  \(\lambda^{\mathsf T}J=0\) y \(\lambda^{\mathsf T}c\neq0\). Entonces
  \(\lambda^{\mathsf T}(Ju+c)=\lambda^{\mathsf T}c\neq0\) para todo \(u\): el
  estado es `obstruccion_lineal_p2`.
* Si es compatible, se publican una solución particular y una base del núcleo.

Para el nivel \(\mathbb Z/p^3\mathbb Z\) se escribe \(w=w^*+pu+p^2v\). La
condición en \(v\) vuelve a ser lineal:
\(Jv\equiv-F(w^*+pu)/p^2\pmod p\). Los parámetros \(u\) que admiten \(v\)
forman la ramificación proyectada. En el caso cuadrático canónico
\(x^2-p^2a\) la restricción es \(t^2\equiv a\pmod p\):

| Caso | \(a\) | Ramas en \(p^3\) |
|---|---|---|
| `ramificacion_residuo` | \(1\) | dos, \(t=\pm1\) |
| `ramificacion_no_residuo` | \(2\) | ninguna |
| `ramificacion_cero` | \(0\) | una, \(t=0\) |

El recibo incluye el polinomio proyectado, su discriminante módulo \(p\) y
cada rama \(w\) verificada por evaluación exacta módulo \(p^3\). La
enumeración de parámetros libres está acotada de forma determinista; si
\(p^r\) supera `LIMITE_RAMIFICACION`, el estado es `presupuesto_agotado`.

## Uso

```sh
python3 -B auditoria_fp.py --generar
python3 -B auditoria_fp.py --verificar
python3 -B auditoria_fp.py --mutacion
python3 -B auditoria_fp.py --self-test
python3 -B auditoria_fp.py --json
```

`--generar` escribe dos artefactos deterministas:

* `RECIBO_CIRCUITO_FP.json`: recibo canónico con `sha256` autorreferente,
  esquema `auditoria-circuitos-fp/recibo-v4`.
* `verificar_circuito_autonomo.py`: verificador independiente que no importa
  el paquete `auditoria_fp`.

El verificador autónomo se puede ejecutar solo:

```sh
python3 -B verificar_circuito_autonomo.py
python3 -B verificar_circuito_autonomo.py otra_ruta/RECIBO_CIRCUITO_FP.json
```

Devuelve `RC 0` si el recibo recomputa y todas las evidencias se sostienen.
Un cambio de un solo byte en el recibo produce `RC 1`. El verificador acepta
el esquema `v1` (`0.1.0`) para retrocompatibilidad, el esquema `v2`
(`0.2.0`) con las secciones `algebra` y `hensel_multivariado`, el esquema
`v3` (`0.3.0`) con la sección adicional `nullstellensatz`, y el esquema
`v4` (`0.4.0`) con `implicacion` y `obstruccion_p_adica`.

## Hensel univariado

El recibo conserva dos controles sobre \(\mathbb Z/p^2\mathbb Z\) con
\(p=101\):

* \(f(x)=x^2+3x+31\), raíz \(7\) módulo \(p\), derivada \(17\not\equiv0\):
  el levantamiento es único y vale \(9602\) módulo \(p^2\).
* \(g(x)=(x-7)^2\), raíz doble: \((x-7)^2\equiv0\pmod{p^2}\) tiene
  exactamente \(p=101\) soluciones, \(x=7+101t\).

El verificador cuenta las raíces por enumeración y comprueba la congruencia,
la anulación y la no nulidad de la derivada. No confía en el conteo
declarado.

## Hensel multivariado

Para \(F:\mathbb Z_p^k\to\mathbb Z_p^k\) con \(F(w^*)\equiv0\pmod p\):

* Si \(\det J(w^*)\not\equiv0\pmod p\), existe un único levantamiento
  \(w\equiv w^*\pmod p\) con \(F(w)\equiv0\pmod{p^e}\). El recibo usa
  \(F_1=x^2+3x+31\), \(F_2=y-x\), base \((7,7)\), \(\det J=17\), y obtiene
  \((9602,9602)\) módulo \(p^2\).
* Si \(\det J\equiv0\pmod p\), el levantamiento puede no existir o no ser
  único. El sistema \(x^2=0\), \(y-x=0\) tiene una sola solución \((0,0)\) en
  \(\mathbb F_{101}^2\), pero \(p=101\) testigos \((101t,101t)\) módulo
  \(p^2\). El verificador enumera esos testigos y comprueba que anulan el
  sistema sin confundirlos con soluciones distintas módulo \(p\).

## Límites honestos

* La decisión por enumeración sigue siendo exacta solo para dominios finitos
  declarados cuyo producto de cardinalidades no excede `LIMITE_ENUMERACION`
  (200000).
* La unicidad algebraica certificada es global sobre \(\mathbb F_p^k\) solo
  cuando la base reducida es \([x_i-a_i]\). Otras variedades cero-dimensionales
  se reportan como `no_decidido`, aunque tengan una única solución en
  \(\mathbb F_p\).
* `unico_aritmetico_fp` certifica unicidad en \(\mathbb F_p\), no en
  \(\overline{\mathbb F_p}\). El grado algebraico puede ser mayor que uno.
* La colisión curva exhibida es una colisión concreta; no se certifica que no
  existan otras componentes.
* Buchberger tiene un presupuesto determinista de `MAX_PASOS_GROEBNER`
  (20000). Si se agota, el certificado se rechaza con `no_decidido` o
  `presupuesto_agotado`; no se emite una base parcial como si fuera completa.
* \(1\in I\) certifica insatisfacibilidad sobre \(\overline{\mathbb F_p}\) y,
  por tanto, sobre \(\mathbb F_p\). El recíproco es falso: un sistema sin
  raíces en \(\mathbb F_p\) puede tenerlas en una extensión y no admitir
  cofactores. `x^2-2` sobre \(\mathbb F_{101}\) es el control negativo.
* El certificado de Nullstellensatz es correcto pero puede ser grande: el
  recibo no impone una cota de grado a los cofactores en familias generales.
* La pertenencia a un ideal o a su radical se certifica cuando Buchberger
  cierra. Si no hay certificado y la búsqueda acotada de contraejemplo no
  encuentra un punto, el estado honesto es `no_decidido`; no se convierte en
  una negación.
* Un contraejemplo \(g(w)\neq0\) con \(f_i(w)=0\) refuta la pertenencia al
  radical, no solo al ideal. Por eso `no_implicado` es más fuerte que exhibir
  un generador que no divide a \(g\).
* La ramificación p-ádica se enumera solo para \(p^r\le\) `LIMITE_RAMIFICACION`
  (20000). Para espacios libres mayores se declara `presupuesto_agotado`.
* La obstrucción lineal en \(p^2\) es exacta para el sistema lineal dado; no
  decide por sí sola la existencia de soluciones en \(\mathbb Z_p\) ni en
  extensiones.
* No es un solver de sistemas polinomiales general ni una prueba de
  *soundness* de un zk-SNARK.
* La unicidad por enumeración es relativa al dominio declarado. Enumerar
  \(\{0,1\}^n\) no dice nada sobre \(\mathbb F_p^n\).
* No hay formalización en Lean 4 en esta versión.

## Estructura

```
auditoria_fp.py                     punto de entrada
src/auditoria_fp/aritmetica.py      F_p exacto: rref, rango, resolver, inverso
src/auditoria_fp/r1cs.py            evaluación, testigo y jacobiano
src/auditoria_fp/colisiones.py      decisión acotada y búsqueda de colisiones
src/auditoria_fp/hensel.py          levantamiento univariado
src/auditoria_fp/polinomios.py      Gröbner lex, división, gcd y raíces
src/auditoria_fp/algebra.py         certificados algebraicos y colisión curva
src/auditoria_fp/nullstellensatz.py  cofactores 1 = sum h_i f_i y estados
src/auditoria_fp/implicacion.py     ideal, radical y contraejemplo (H_ZK_8)
src/auditoria_fp/hensel_mv.py       Hensel multivariado y testigos fantasma
src/auditoria_fp/obstruccion_p_adica.py  obstruccion p^2 y ramificacion p^3
src/auditoria_fp/casos.py           circuitos canonicos, algebraicos y UNSAT
src/auditoria_fp/recibo.py          sellado y verificación en proceso
src/auditoria_fp/verificador.py     texto del verificador autónomo
src/auditoria_fp/cli.py             interfaz de línea de comandos
tests/                              suite unittest
TEORIA_CIRCUITOS_FP.md              desarrollo matemático y fronteras
```

## Puerta de cierre

```sh
python3 -B -m unittest discover -s tests
python3 -B auditoria_fp.py --self-test
python3 -B auditoria_fp.py --generar
python3 -B auditoria_fp.py --verificar
python3 -B auditoria_fp.py --generar --directorio /tmp/segunda
cmp RECIBO_CIRCUITO_FP.json /tmp/segunda/RECIBO_CIRCUITO_FP.json
cmp verificar_circuito_autonomo.py /tmp/segunda/verificar_circuito_autonomo.py
python3 -B auditoria_fp.py --mutacion
```

Todo debe dar `RC 0`. La orden `--mutacion` debe dar `RC 0` y, dentro de ella,
el verificador autónomo debe devolver `RC 1` sobre el recibo mutado. No deben
quedar `__pycache__` ni `*.pyc`.

## Perímetro

Este repositorio es independiente. No modifica ni importa
`sintesis-corpus-b2b`, `custodia-toolkit`, `protocol-core`,
`formalizacion-monotile`, `investigacion-espectral-fibracion`,
`exact-lattice-quantiles`, `platino-labs` ni `plan-ingresos-30d`.
