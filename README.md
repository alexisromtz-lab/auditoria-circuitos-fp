# auditoria-circuitos-fp

Auditoría exacta y reproducible de grados de libertad, colisiones de testigos,
unicidad algebraica, insatisfacibilidad por Nullstellensatz efectivo,
pertenencia a ideales y radicales, y obstrucciones y ramificaciones p-ádicas
en circuitos aritméticos R1CS sobre \(\mathbb F_p\), con un anexo de
levantamiento de Hensel univariado y multivariado sobre
\(\mathbb Z/p^k\mathbb Z\).

Versión `2.20.0`. Solo biblioteca estándar de Python, aritmética entera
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

## Puente binario iden3 `.r1cs` `v0.5.0`: H_ZK_10

El recibo `v5` incorpora el puente real entre el formato binario de la
industria y el motor algebraico. Se implementa el `.r1cs` v1 de iden3
(`r1cs\x01`) con cabecera `field_size`, primo, `nWires`, `nPubOut`, `nPubIn`,
`nPrvIn`, `nLabels` y `mConstraints`, combinaciones lineales dispersas
`A`, `B`, `C` y el mapa `wire2label`. El parser es estricto y rechaza magic
o versión incorrectos, truncamientos, secciones incoherentes, `field_size`
incompatible con el primo, coeficientes no reducidos, cables fuera de rango,
términos repetidos y bytes sobrantes. El serializador es determinista y
reconstruye los mismos bytes. El `.sym` se parsea y serializa como
`labelId,wireId,componentId,nombre`.

El `witness` del recibo es el testigo canónico (cable constante a 1) que
satisface el `.r1cs`. El verificador autónomo **reparsea los bytes** con un
parser independiente y reconstruye el circuito denso, los generadores del
ideal y el `.sym`; no confía en las estructuras declaradas.

Los dos casos usan el primo real de BN254
\(p=21888242871839275222246405745257275088548364400416034343698204186575808495617\)
y un gadget `Num2Bits(3)`:

| Caso | Restricciones | Resultado | Evidencia |
|---|---|---|---|
| `num2bits3_vulnerable_bn254` | \(in=\sum_i2^ib_i\) | `colision` | \(in=0\): bits \((0,0,0)\) y \((p-2,1,0)\) |
| `num2bits3_blindado_bn254` | \(in=\sum_i2^ib_i\), \(b_i(b_i-1)=0\) | `unico_booleano_enumerado` | \(2^3\) entradas × \(2^3\) asignaciones: 1 testigo por entrada |

La colisión del vulnerable se exhibe con dos testigos completos y se conecta
a `H_ZK_8`: el objetivo \(b_0^2-b_0\) no está implicado por el ideal de las
restricciones privadas y el contraejemplo es la propia colisión. En el
blindado, cada restricción se comprueba sintácticamente como \(b(b-1)=0\) y
la unicidad se enumera exhaustivamente sobre \(\{0,1\}^3\); el cofactor del
invariante se verifica por multiplicación directa, sin repetir Buchberger.
La cota es deliberadamente pequeña y se declara: la enumeración booleana no
dice nada sobre \(\mathbb F_p^3\).

El CLI expone el parser:

```sh
python3 -B auditoria_fp.py --exportar-fixtures --directorio fixtures
python3 -B auditoria_fp.py --inspeccionar fixtures/num2bits3_blindado_bn254.r1cs \
    --sym fixtures/num2bits3_blindado_bn254.sym --witness 1,0,0,0,0
python3 -B auditoria_fp.py --inspeccionar circuito.r1cs --json
```

`--inspeccionar` valida el archivo, resume cables, restricciones y `.sym` y,
si se aporta `--witness` o `--wtns`, calcula validez, rango jacobiano y
dimensión tangente. Devuelve `RC 1` si el testigo no satisface el sistema o si
el `.wtns` es incompatible con el `.r1cs` (por ejemplo, tras corromper un
byte de un fixture). No exige Circom ni snarkjs.

## Dimensión del cociente `v0.6.0`: H_ZK_11

La versión `0.6.0` amplía la unicidad enumerada del caso blindado con una
certificación algebraica global sobre \(\mathbb F_p^k\). Para un ideal
\(I=\langle G\rangle\) con base de Gröbner \(G\), el algoritmo comprueba que
cada variable tiene una potencia pura en el ideal inicial
\((\mathrm{LM}(G))\). Si existen cotas \(d_j\) con \(x_j^{d_j}\in
(\mathrm{LM}(G))\), entonces el cociente \(A=\mathbb F_p[x]/I\) es de
dimensión finita y la base estándar es el conjunto de monomios
\(\prod_jx_j^{e_j}\) con \(0\le e_j<d_j\), contando solo los que no son
divisibles por ningún \(\mathrm{LM}(G)\).

El certificado `cociente` publica esas cotas, la base estándar explícita y
`dimension = |base_estandar|`. Cuando `dimension = 1`, el cociente es un
cuerpo y el ideal es maximal: existe un único punto algebraico global en
\(\overline{\mathbb F_p}^k\), y por tanto un único testigo en
\(\mathbb F_p^k\) para el vector público fijado. El campo
`unico_algebraico_global` se activa solo en ese caso. Si falta alguna
potencia pura, el estado es `dimension_positiva` (variedad de dimensión
positiva o no acotada), que se distingue del simple agotamiento de
presupuesto.

Aplicado a los gadgets de BN254:

| Caso | Público | Cociente | Resultado |
|---|---|---|---|
| `num2bits3_blindado_bn254` | \(in=0,\dots,7\) | \(d=(2,2,2)\), \(\dim=1\) | único testigo global |
| `num2bits3_blindado_bn254` | \(in=8\) y \(in=p-1\) | \(1\in I\), \(\dim=0\) | insatisfacible (`uno_en_ideal`) |
| `num2bits3_vulnerable_bn254` | cualquiera | sin cotas puras | `dimension_positiva` |
| `less_than3_blindado_bn254` | \(out=1,a=0,b=1\) | \(\dim=1\), solución \((1,1,1,0)\) | único testigo booleano global |
| `less_than3_blindado_bn254` | \(out=0,a=8,b=0\) | \(1\in I\), \(\dim=0\) | insatisfacible |

El verificador autónomo recalcula el ideal inicial, la base estándar y el
recuento; además, cuando \(\dim=1\), sustituye la solución candidata en los
generadores. No acepta el número de dimensión declarado sin recomputarlo.

## Testigo iden3 `.wtns` y desbordamiento modular `v0.6.0`: H_ZK_12

El recibo `v6` añade el formato binario `.wtns` v2 de iden3
(`wtns\x02\x00\x00\x00`), el mismo que produce snarkjs. Consta de una sección
de cabecera `field_size` + primo + `nWitness` y una sección de datos con los
valores del testigo en little-endian. El parser rechaza magic o versión
incorrectos, truncamientos, secciones desconocidas o repetidas, `field_size`
incompatible con el primo, valores \(\ge p\), `nWitness` nulo y bytes
sobrantes. El serializador es determinista y exige `witness[0]=1`.

La inspección cruza el `.wtns` con el `.r1cs`: exige que `nWitness` coincida
con `nWires`, que el primo sea el mismo y que el testigo satisfaga
\((Aw)\circ(Bw)=Cw\pmod p\). El CLI incorpora `--wtns`:

```sh
python3 -B auditoria_fp.py --exportar-fixtures --directorio fixtures
python3 -B auditoria_fp.py --inspeccionar fixtures/less_than3_blindado_bn254.r1cs \
    --sym fixtures/less_than3_blindado_bn254.sym \
    --wtns fixtures/less_than3_blindado_bn254.wtns
```

El segundo resultado de `H_ZK_12` es una auditoría del comparador
`LessThan(3)` sobre BN254. El gadget impone
\(a+2^3-b=\sum_{i=0}^{3}2^ib_i\) y ata la salida con \(out+b_3=1\); la
variante vulnerable no restringe los bits a \(\{0,1\}\). Entonces \(out=1\)
no distingue la declaración honesta \((a,b)=(0,1)\), con bits \((1,1,1,0)\),
de la declaración forjada \((a,b)=(p-8,0)\), con bits \((0,0,0,0)\): ambas
satisfacen las dos ecuaciones módulo \(p\). El recibo exhibe los dos testigos
completos, verifica la ecuación por evaluación y comprueba que los vectores
públicos son distintos. En el comparador blindado, las restricciones
\(b_i(b_i-1)=0\) hacen que el cociente con \(out=1\) tenga dimensión uno, de
modo que el desbordamiento modular queda descartado algebraicamente; con
\(out=0,a=8,b=0\) el ideal es unitario porque
\(a+8-b=16>15\) excede la suma máxima de cuatro bits.

La mutación de un byte en `r1cs_hex` o `wtns_hex` se detecta por `sha256` y
por reparseo, aunque el recibo se reselle. La prueba `--mutacion` cubre ambos
campos.

## Operadores de multiplicación `v0.7.0`: H_ZK_13

La versión `0.7.0` abandona la enumeración del dominio para ideales
cero-dimensionales y trabaja dentro del álgebra \(A=\mathbb F_p[x]/I\). Si
\(B=(e_1,\dots,e_d)\) es la base estándar, cada variable define una matriz
exacta \(M_{x_j}\) por

\[
x_j\,e_r=\sum_i (M_{x_j})_{i,r}\,e_i \pmod I .
\]

El certificado comprueba que las matrices conmutan, que el polinomio mínimo
monico \(m_{x_j}(\lambda)\) anula \(M_{x_j}\), que su grado es minimal, y que
\(\gcd(m_{x_j},\lambda^p-\lambda)\) separa las raíces en \(\mathbb F_p\)
(grado y raíces explícitas). La variable de salida se clasifica sin enumerar
\(\mathbb F_p^k\):

| Condición sobre la salida | Estado |
|---|---|
| \(\dim A=1\) | `unico_algebraico_global` |
| \(M_{out}=cI_d\) con \(d>1\) | `maleabilidad_benigna`: varias aperturas internas, una sola salida |
| \(\deg\gcd(m_{out},\lambda^p-\lambda)\ge2\) | `ambiguedad_de_salida`: la salida toma al menos dos valores |
| grado del gcd igual a 1 | `unico_en_fp_no_en_clausura` |
| grado del gcd igual a 0 | `sin_punto_fp` |

Los casos canónicos sobre BN254 son `maleabilidad_benigna_bn254`
(\(out=0\), tres bits booleanos libres, \(\dim=8\), salida escalar) y
`ambiguedad_salida_bn254` (\(out=b_0+2b_1+4b_2\), \(\dim=8\), mínimo de
grado 8 con raíces \(0,\dots,7\), dos testigos con salidas distintas).

Si el ideal no es cero-dimensional, la dimensión de Krull se calcula de forma
exacta como

\[
\dim\mathbb F_p[x]/I=\max\{|U|:\mathrm{LM}(G)\cap\mathbb F_p[U]=\varnothing\},
\]

y el recibo publica un conjunto libre maximal explícito \(U\). Para los
ideales privados de `Num2Bits(3)` y `LessThan(3)` con el público fijado, el
resultado certificado es `dim_krull = 2` con \(U=[1,2]\).

## Eliminación y reparación composicional `v0.7.0`: H_ZK_14

El teorema de eliminación se aplica con un orden de bloques
`internas > frontera`: se reordenan las coordenadas, se calcula una base de
Gröbner y se extraen los polinomios que solo usan la frontera. Para cada
\(g_{ext}=G\cap\mathbb F_p[X_{ext}]\) el certificado incluye cofactores
explícitos y comprueba

\[
g_{ext}=\sum_i h_i f_i \pmod p .
\]

Dos composiciones sobre BN254 separan los fallos:

* `less_than3_compuesto_bn254` blinda las entradas \(a,b\) con `Num2Bits(3)`
  pero conserva el comparador vulnerable. La eliminación de los bits produce
  exactamente los anuladores
  \(\prod_{i=0}^{7}(a-i)\) y \(\prod_{i=0}^{7}(b-j)\). El público
  \(a=p-8\) ya no satisface el anulador, así que el desbordamiento modular
  queda refutado; sin embargo, la salida sigue siendo ambigua: los testigos
  \(d=(1,1,1,0)\) y \(d=(p-1,0,0,1)\) dan \(out=1\) y \(out=0\) con el mismo
  \((a,b)=(0,1)\). Los 64 pares de la frontera tienen dimensión positiva.
* `less_than3_compuesto_blindado_bn254` blinda además el comparador con bits
  booleanos. La eliminación simbólica completa no es tratable, así que la
  unicidad se certifica con 64 especializaciones exactas: para cada
  \((a,b)\in\{0,\dots,7\}^2\) el cociente tiene dimensión 1 y la única
  salida cumple \(out=1\iff a<b\). El campo `unico_algebraico_global` solo se
  reclama en esta variante.

El verificador autónomo recalcula la base de bloques, la extracción y los
cofactores, y repite las 64 especializaciones. Ningún resultado se acepta por
la firma declarada.

## Radical de Jacobson y traza de Dickson `v0.8.0`: H_ZK_15

Sobre el álgebra \(A=\mathbb F_p[x]/I\) de dimensión \(d\), la traza de
Dickson

\[
T_{rs}=\operatorname{Tr}(M_{e_r}M_{e_s})
\]

codifica la forma bilineal asociativa \((x,y)\mapsto\operatorname{Tr}(M_{xy})\).
Como \(\mathbb F_p\) es perfecto, su radical es el radical de Jacobson:

\[
\dim\operatorname{Jac}(A)=d-\operatorname{rango}(T).
\]

El certificado publica \(T\), su rango, una base del núcleo con índice de
nilpotencia e idealidad bilateral, y los proyectores \(E_i=P_i(M_{out})\)
construidos por Bézout/CRT a partir de
\(m_{out}=q_0\prod_i(\lambda-\alpha_i)^{k_i}\). Comprueba
\(E_i^2=E_i\), \(E_iE_j=0\) y \(\sum_iE_i=I_d\), con
\(\dim A_i=\operatorname{rango}(E_i)\).

| Caso BN254 | Álgebra | Rango \(T\) | \(\dim\operatorname{Jac}\) | Estado |
|---|---|---|---|---|
| `raiz_doble_nilpotente_bn254` | \(\langle(x-1)^2\rangle\), \(d=2\) | 1 | 1 | `punto_unico_nilpotente` |
| `bifurcacion_semisimple_bn254` | \(out=x\), \(x^2-x=0\), \(d=2\) | 2 | 0 | `ambiguedad_de_salida` |

En el primer caso el único idempotente es \(I_2\) y su componente es
nilpotente de índice 2. En el segundo, \(E_0=1-M\) y \(E_1=M\) tienen rango
1, son ortogonales y separan las salidas \(0\) y \(1\).

## Equivalencia bilateral de frontera `v0.8.0`: H_ZK_16

Dos sistemas con la misma frontera \(X_{ext}\) se comparan por sus ideales
de eliminación \(I_{ext,i}=I_i\cap\mathbb F_p[X_{ext}]\). El certificado
calcula bases reducidas \(B_i\) y verifica la doble inclusión con cofactores
explícitos; si una falla, publica un testigo separador
\(g\in B_i\setminus I_{ext,j}\) con resto no nulo.

La igualdad de clausura no es igualdad de esquemas: el certificado puede
especializar una variable de la frontera y comparar dimensión, salidas y
estado de ambos cocientes.

* `mux1_aritmetico_vs_cuadratico_bn254`: dos codificaciones de
  \(out=a+s(b-a)\) con \(s^2=s\) eliminan al mismo ideal
  \(\langle s^2-s,\ out-a-sb+sa\rangle\); `equivalentes = True`.
* `is_zero_esquema_bn254`: vulnerable y blindado comparten
  \(\langle in\cdot out,\ out^2-out\rangle\). Al fijar \(in=0\), el
  vulnerable deja \(out\in\{0,1\}\) (`ambiguedad_de_salida`) y el blindado
  fuerza \(out=1\) con `maleabilidad_benigna` en `inv`; por eso
  `difieren = True` aunque `equivalentes = True`.

## Saturación exacta con cofactores `v0.9.0`: H_ZK_17

Para un ideal \(I=\langle f_1,\dots,f_m\rangle\subseteq
\mathbb F_p[x_1,\dots,x_k]\) y \(f\in\mathbb F_p[x]\), la saturación

\[
I:f^\infty=\{g\in\mathbb F_p[x]: f^r g\in I\text{ para algún }r\ge0\}
\]

se calcula con la variable de Rabinowitsch \(t\):

\[
I:f^\infty=(I+\langle1-tf\rangle)\cap\mathbb F_p[x].
\]

El certificado construye la base de Gröbner reducida del ideal aumentado
respecto del orden de bloques \(t>x_1>\dots>x_k\) (lex con \(t\) en la
coordenada más significativa), extrae los elementos sin \(t\), y para cada
\(g\) de la base saturada busca el exponente mínimo \(r\ge1\) y exhibe
cofactores explícitos \(h_i\) con

\[
f^r g=\sum_i h_i f_i \pmod p.
\]

El verificador autónomo multiplica y suma los cofactores, sin confiar en la
base declarada, y comprueba la minimalidad dividiendo \(f^{r-1}g\) por la
base del ideal original.

Sobre BN254 se comparan la rama genérica \(I:in^\infty\) (`in != 0`) y la
fibra \(I+\langle in\rangle\) (`in = 0`):

| Caso | Rama genérica | Fibra `in = 0` | Estado |
|---|---|---|---|
| `is_zero_vulnerable_saturacion_bn254` | \(\langle out\rangle\), \(\dim=1\) | \(\langle in,\ out^2-out\rangle\), \(\dim=0\), \(out\in\{0,1\}\) | `fibra_anade_puntos` |
| `is_zero_blindado_saturacion_bn254` | \(\langle out\rangle\), \(\dim=1\) | \(\langle in,\ out-1,\ w-1\rangle\), \(\dim=0\), \(out=1\) | `fibra_anade_y_excluye_puntos` |

El esquema blindado no solo añade el punto \(out=1\): también excluye el
punto genérico \(out=0\), por eso el estado es
`fibra_anade_y_excluye_puntos`.

## Función y polinomio de Hilbert afines `v0.9.0`: H_ZK_18

Con la filtración por grado total \(R_{\le s}\), la función de Hilbert afín
es

\[
HF_{R/I}(s)=\dim_{\mathbb F_p}\bigl(R_{\le s}/(I\cap R_{\le s})\bigr).
\]

Si \(G\) es la base de Gröbner reducida respecto de `grlex` (grado total y
desempate lexicográfico), entonces

\[
HF_{R/I}(s)=\#\{m:\deg m\le s,\ m\notin\langle LM(G)\rangle\}.
\]

La función se estabiliza en un polinomio \(HP_{R/I}(s)\in\mathbb Q[s]\) de
grado \(\dim(R/I)\). El certificado interpola por diferencias finitas con
`Fraction`, localiza el índice \(s_0\) comprobando \(HP(s)=HF(s)\) para
\(s_0\le s\le s_{\max}\), y calcula la multiplicidad de Hilbert–Samuel

\[
e(R/I)=(\dim R/I)!\cdot\operatorname{lc}(HP)\in\mathbb Z_{\ge1}.
\]

En dimensión \(0\) esto coincide con \(\dim_{\mathbb F_p}R/I\). La base
`grlex` y la base `lex` tienen el mismo número de monomios estándar.

| Caso BN254 | \(\dim\) | \(HP(s)\) | \(e\) | \(s_0\) |
|---|---|---|---|---|
| `num2bits3_blindado_bn254` | 0 | \(1\) | 1 | 0 |
| `raiz_doble_nilpotente_bn254` | 0 | \(2\) | 2 | 1 |
| `bifurcacion_semisimple_bn254` | 0 | \(2\) | 2 | 1 |
| `is_zero_blindado_bn254` | 1 | \(3s+1\) | 3 | 0 |
| `num2bits3_vulnerable_bn254` | 2 | \(\tfrac12s^2+\tfrac32s+1\) | 1 | 0 |
| `mux1_aritmetico_bn254` | 2 | \(s^2+3s+2\) | 2 | 1 |
| `mux1_aritmetico_sin_booleano_bn254` | 3 | \(\tfrac12s^3+2s^2+\tfrac52s+1\) | 3 | 0 |

## Intersección, descomposición y Nullstellensatz fuerte `v1.0.0`: H_ZK_19

Para dos ideales \(I=\langle f_1,\dots,f_r\rangle\) y
\(J=\langle g_1,\dots,g_s\rangle\) en \(R=\mathbb F_p[x_1,\dots,x_k]\), la
intersección se calcula por eliminación de bloques con una variable nueva
\(t\):

\[
I\cap J=(t\,I+(1-t)\,J)\cap\mathbb F_p[x_1,\dots,x_k].
\]

El certificado construye la base de Gröbner reducida del ideal aumentado en
\(R[t]\) con el orden de bloques \(t>x_1>\dots>x_k\), conserva los elementos
sin \(t\), y vuelve a reducir ya en \(R\). Cada generador de la base
declarada se divide por las bases de \(I\) y de \(J\) para comprobar que vive
en ambos.

La descomposición de un ideal respecto de \(f\) se certifica con

\[
I=(I:f^\infty)\cap(I+\langle f^m\rangle),
\]

donde la saturación se obtiene por Rabinowitsch y la fibra se intersecta por
el mismo método de bloques. El certificado busca el menor exponente
\(m\ge1\) de una lista declarada y exhibe, para cada generador de la
intersección, cofactores explícitos en \(I\).

El Nullstellensatz fuerte decide \(g\in\sqrt I\) con el criterio de
Rabinowitsch

\[
g\in\sqrt I\iff 1\in I+\langle1-tg\rangle,
\]

y, cuando la respuesta es afirmativa, busca el menor \(r\ge1\) con
\(g^r\in I\) y exhibe cofactores \(h_i\) tales que

\[
g^r=\sum_i h_i f_i\pmod p.
\]

En dimensión \(0\), el radical \(\sqrt I\) se construye eliminando cada
variable a un generador univariado, tomando su parte sin cuadrados y
recomputando la base de Gröbner. El certificado comprueba
\(I\subseteq\sqrt I\subseteq\sqrt{\sqrt I}\), la idempotencia y la
desigualdad de multiplicidades \(e(R/I)\ge e(R/\sqrt I)\).

| Caso BN254 | \(\dim\) | \(e(R/I)\) | \(e(R/\sqrt I)\) | Lectura |
|---|---|---|---|---|
| `raiz_doble_nilpotente_radical_bn254` | 0 | 2 | 1 | \(\sqrt{\langle(x-1)^2\rangle}=\langle x-1\rangle\); \(x-1\notin I\), \(r=2\) |
| `bifurcacion_semisimple_radical_bn254` | 0 | 2 | 2 | el ideal ya es radical; \(e\) se conserva |
| `num2bits3_blindado_radical_bn254` | 0 | 1 | 1 | ideal radical; \(e\) se conserva |

La intersección canónica es \(\langle x_0\rangle\cap\langle x_1\rangle
=\langle x_0x_1\rangle\) en \(\mathbb F_p[x_0,x_1]\). En las dos
descomposiciones de IsZero, el menor exponente medido es \(m=1\) y las
pruebas para \(m=1,2,3\) reproducen exactamente \(I\).

## Sizigias y poda certificada de restricciones `v1.0.0`: H_ZK_20

Para \(F=(f_1,\dots,f_m)\in R^m\), una sizigia es una tupla
\(S=(s_1,\dots,s_m)\in R^m\) con

\[
\sum_{i=1}^m s_i f_i=0.
\]

El certificado calcula la base de Gröbner reducida \(G\) junto con su matriz
de transformación \(G_j=\sum_i a_{ji}f_i\). Para cada par de S-polinomios
\(S(G_i,G_j)\) se divide por \(G\), se transportan los cocientes por la
matriz de transformación y se obtiene una sizigia de \(F\). Cada sizigia se
verifica multiplicando y sumando directamente los generadores, sin confiar
en la base declarada.

Una restricción \(f_k\) es redundante si \(f_k\in\langle f_i:i\ne k\rangle\).
El certificado busca cofactores \(h_i\) con

\[
f_k=\sum_{i\ne k} h_i f_i\pmod p,
\]

y poda de mayor a menor índice, recomputando la pertenencia tras cada
eliminación hasta obtener un sistema irredundante. La poda se certifica
preservando el ideal \(I\), la dimensión de Krull, la función y el polinomio
de Hilbert, los conteos por grado y la multiplicidad \(e(R/I)\).

| Caso BN254 | \(m\) | \(m_{\text{podado}}\) | Sizigias | \(\dim\) | \(e\) |
|---|---|---|---|---|---|
| `num2bits3_redundante_bn254` | 5 | 4 | 3 | 0 | 1 |
| `mux1_redundante_bn254` | 5 | 4 | 13 | 2 | 2 |

En ambos casos el generador añadido es \(f_0+f_1\), el índice eliminado es
el \(4\), y el sistema podado conserva exactamente el mismo ideal y los
mismos invariantes de Hilbert. En Mux1 la multiplicidad preservada es
\(e=2\), no \(1\): la poda no simplifica el cociente, solo elimina una
restricción redundante.

## Descomposición primaria por la salida `v1.1.0`: H_ZK_21

Sea \(I\subset R=\mathbb F_p[x_1,\dots,x_k]\) cero-dimensional y \(x_s\)
una variable de salida. El ideal \(I\cap\mathbb F_p[x_s]\) es principal y su
generador mónico \(m_s(x_s)\) es el polinomio mínimo de la clase de \(x_s\) en
\(R/I\). El certificado lo obtiene por eliminación y lo factoriza sobre
\(\mathbb F_p\). Bajo la hipótesis de separación de la salida
(\(m_s=\prod_i P_i^{k_i}\), sin factor residual \(q_0\neq1\)) construye las
componentes

\[
Q_i=I+\left\langle P_i(x_s)^{k_i}\right\rangle,
\qquad i=1,\dots,t,
\]

recalcula cada radical \(\sqrt{Q_i}\) y las multiplicidades
\(e(R/Q_i)=r_i!\,\operatorname{lc}(HP_{R/Q_i})\) y
\(e(R/\sqrt{Q_i})\), y certifica la reconstrucción \(I=Q_1\cap\cdots\cap Q_t\)
por doble inclusión con cofactores explícitos. La aditividad de
Hilbert–Samuel \(e(R/I)=\sum_i e(R/Q_i)\) se mide.

| Caso BN254 | \(m_s\) | \(t\) | \(e(Q_i)\) | \(e(R/I)\) | Aditividad |
|---|---|---|---|---|---|
| `bifurcacion_semisimple_bn254` | \(x_s(x_s-1)\) | 2 | \(1,1\) | 2 | \(2=1+1\) |
| `raiz_doble_nilpotente_bn254` | \((x_s-1)^2\) | 1 | \(2\) | 2 | \(2=2\) |

En la bifurcación las dos componentes son reducidas y aportan \(e=1\); en
la raíz doble hay una sola componente no reducida con \(e=2\) y radical de
multiplicidad \(1\). La aditividad distingue ambos fenómenos sin enumerar
puntos.

La misma sección entrega la **resolución truncada**. Para cada primera
sizigia \(s_1=(s_{1,i})\) se toma el ideal \(J=\langle s_{1,i}:s_{1,i}\neq0\rangle\)
y se calculan las relaciones \(\sum_i b_i s_{1,i}=0\) en versión bruta y en
versión reducida por `podar_sistema`. Se verifica componente a componente
\(\partial_1\circ\partial_2=0\) y se mide \(|S_{\text{red}}|\le|S_{\text{bruto}}|\).

| Caso BN254 | \(S_1\) | \(S_2\) bruto | \(S_2\) reducido | \(\partial_1\circ\partial_2\) |
|---|---|---|---|---|
| `num2bits3_redundante_bn254` | 3 | 4 | 4 | \(0\) |
| `mux1_redundante_bn254` | 13 | 37 | 36 | \(0\) |

Son las sizigias de las primeras sizigias; no se afirma que sean una base
mínima del módulo homológico completo de segundo orden.

## Poda algebraica end-to-end de `.r1cs` `v1.1.0`: H_ZK_22

Cada restricción iden3 \((A_k,B_k,C_k)\) se interpreta como
\(F_k(w)=(A_k\cdot w)(B_k\cdot w)-C_k\cdot w\in\mathbb F_p[w]\). El
certificado lee el `.r1cs` v1 con el parser estricto de `H_ZK_10`, añade
\(w_0-1\), aplica `podar_sistema` de `H_ZK_20`, reemite el `.r1cs` podado
byte a byte y lo reparsea. El `.sym` solo conserva el mapa `wire2label`.

El resultado certifica a la vez estructura (primo, `field_size`, cables,
`wire2label`, recuento de restricciones, `sha256` del archivo emitido),
igualdad de bases de Gröbner reducidas del ideal original y podado,
invariantes de Hilbert \(HP_{R/I}(s)\), \(\dim\) y \(e(R/I)\), satisfacción
del `.wtns` v2 original en ambos sistemas y equivalencia bilateral de
frontera `H_ZK_16`.

| Magnitud | Antes | Después |
|---|---|---|
| Restricciones | 5 | 4 |
| Ideal con \(w_0-1\) | \(I\) | \(I\) |
| \(HP_{R/I}(s)\) | mismo | mismo |
| \(e(R/I)\) | 1 | 1 |
| Testigo válido | sí | sí |

El fixture `asignacion_lineal_redundante_bn254` tiene \(w_1+w_2-5=0\)
combinación de \(w_1-2=0\) y \(w_2-3=0\) y testigo \([1,2,3,4,6]\). La
interfaz es:

```sh
python3 -B auditoria_fp.py --podar-r1cs circuito.r1cs --sym circuito.sym \
    --wtns circuito.wtns --salida-r1cs podado.r1cs --json
```

Devuelve `RC 1` ante un `.wtns` inválido, un binario corrupto o truncado.
La poda conserva el ideal y el punto, pero no minimiza cables ni el coste
del testigo, y no demuestra que el `.r1cs` provenga de un programa Circom
correcto.

## Homología de Koszul y fibra de Noether `v1.2.0`: H_ZK_23

Para \(F=(f_1,\dots,f_c)\) en \(R=\mathbb F_p[x_1,\dots,x_k]\) el complejo
de Koszul es

\[
K_2=R^{\binom{c}{2}}\xrightarrow{d_2}K_1=R^c\xrightarrow{d_1}R,
\qquad d_1(e_i)=f_i,\quad d_2(e_{ij})=f_je_i-f_ie_j .
\]

Las imágenes \(\kappa_{ij}=f_je_i-f_ie_j\) son las sizigias triviales y

\[
H_1(K_\bullet(F))=\operatorname{Syz}_1(F)/K_2(F).
\]

La sucesión es regular —y \(I=\langle F\rangle\) es intersección completa
cuando \(c=\operatorname{codim}I\)— si y solo si \(H_1=0\). El certificado
reduce una base de Gröbner del módulo de sizigias módulo el submódulo
generado por las \(\kappa_{ij}\), publica \(\dim H_1\) y, cuando no se anula,
exhibe un testigo explícito \(s\in\operatorname{Syz}_1\setminus K_2\).

| Caso BN254 | \(k\) | \(c\) | \(\binom{c}{2}\) | \(\dim H_1\) | \(\dim R/I\) | \(\operatorname{codim}\) | Int. completa |
|---|---|---|---|---|---|---|---|
| `num2bits3_podado_bn254` | 4 | 4 | 6 | 0 | 0 | 4 | sí |
| `no_koszul_bn254` | 3 | 2 | 1 | 1 | 2 | 1 | no |

En el segundo caso \((xy,xz)\) admite la sizigia no Koszul \(s=(z,-y)\),
pues \(z\cdot xy-y\cdot xz=0\) y \(s\notin R\,(xz,-xy)\).

La segunda mitad elige \(d=\dim R/I\) variables algebraicamente
independientes módulo \(I\), fija \(u_0\in\mathbb F_p^d\) y especializa

\[
I_{u_0}=\{f(u_0,x_{\bar U}):f\in I\}.
\]

Certifica \(\dim I_{u_0}=0\) y mide \(e(R/I)\) y \(e(R_{u_0}/I_{u_0})\).
La coincidencia de multiplicidades define la planitud medida:

| Caso de fibra | \(U\) | \(u_0\) | \(e(R/I)\) | \(e(R_{u_0}/I_{u_0})\) | Plana |
|---|---|---|---|---|---|
| `num2bits3_vulnerable_fibra_bn254` | \(\{0,1\}\) | \((2,2)\) | 1 | 1 | sí |
| `mux1_aritmetico_fibra_bn254` | \(\{2,3\}\) | \((2,2)\) | 2 | 2 | sí |
| `is_zero_blindado_fibra_bn254` | \(\{2\}\) | \((2)\) | 3 | 2 | no |
| `mux1_aritmetico_sin_booleano_fibra_bn254` | \(\{2,4,5\}\) | \((2,2,2)\) | 3 | 1 | no |
| `mux1_aritmetico_conjunto_maximal_fibra_bn254` | \(\{2,4\}\) | \((2,2)\) | 2 | 1 | no |

Las familias planas conservan la multiplicidad; las fronteras no planas la
pierden o no son finitas. En todas \(\dim I_{u_0}=0\) y \(U\) es
algebraicamente independiente.

## Auditoría binaria de ambigüedad de salida `v1.2.0`: H_ZK_24

El auditor recibe `.r1cs` v1, `.sym` y `.wtns` v2, valida el testigo
original, fija el cable constante y las entradas públicas, y calcula el ideal
residual en los cables privados. Sobre él obtiene la dimensión de Krull, la
multiplicidad, el rango jacobiano y el eliminador
\(m_{\mathrm{out}}=I\cap\mathbb F_p[\text{out}]\), cuyas raíces son los
valores de salida compatibles.

Si la salida es única, el resultado es `seguro_unico`. Si admite al menos dos
valores, el resultado es `vulnerable_forjable`: se sintetiza un segundo
testigo \(w'\) con las mismas públicas y otra salida, se serializa su
`.wtns` v2, se reparsea y se comprueba
\((Aw')\circ(Bw')=Cw'\pmod p\).

| Fixture | Cables | Restricciones | \(m_{\mathrm{out}}\) | Valores | \(\dim\) | \(e\) | Clasificación |
|---|---|---|---|---|---|---|---|
| `is_zero_vulnerable_bn254` | 3 | 2 | \(s(s-1)\) | \(\{0,1\}\) | 0 | 2 | `vulnerable_forjable` |
| `is_zero_blindado_binario_bn254` | 4 | 3 | \(s-1\) | \(\{1\}\) | 1 | 1 | `seguro_unico` |

El gadget vulnerable impone \(w_{\mathrm{out}}^2-w_{\mathrm{out}}=0\) y
\(w_{\mathrm{in}}w_{\mathrm{out}}=0\); con \(w_{\mathrm{in}}=0\) la salida
\(0\) y \(1\) son válidas. La forja es \([1,1,0]\) con `.wtns` de `sha256`
`9a69d8e6865e05b43f394cf998acd133ff9805423b7d6fa6bc4e768ca7a6cb54`.
El blindado añade \(w_{\mathrm{in}}w_{\mathrm{inv}}+w_{\mathrm{out}}-1=0\),
que fuerza \(w_{\mathrm{out}}=1\), y no emite forja.

```sh
python3 -B auditoria_fp.py --auditar-r1cs circuito.r1cs --sym circuito.sym \
    --wtns circuito.wtns --salida out --publicas in \
    [--forjar-wtns forjado.wtns] [--json]
```

Devuelve `RC 0` para `seguro_unico`, `RC 2` para `vulnerable_forjable` y
`RC 1` si un artefacto es inválido o mutado. La forja es una demostración
controlada sobre fixtures propios, no un ataque a circuitos de terceros.

## Lugar discriminante de Noether `v1.3.0`: H_ZK_25

Sea \(I\subseteq\mathbb F_p[x_0,\dots,x_{k-1}]\) con \(\dim I=d\ge1\) y sea
\(U\) un conjunto de \(d\) variables algebraicamente independientes módulo
\(I\). Con \(W=\{x_i\}\setminus U\) se calcula la base de Gröbner reducida
\(G\) respecto del orden de bloques \(W>U\). Cada \(g\in G\) se lee como
polinomio en \(W\) con coeficientes en \(\mathbb F_p[U]\); el producto de
los coeficientes líderes monicos no constantes distintos es el
discriminante de Noether

\[
\Delta_{\mathrm{Noether}}(U)=\prod_{c\in C}\operatorname{monic}(c)\in\mathbb F_p[U].
\]

Sobre un punto \(u_0\) con \(\Delta(u_0)\neq0\) la fibra \(I_{u_0}\) es cero
dimensional, plana y de multiplicidad constante \(e_{\mathrm{gen}}\). Sobre
un punto con \(\Delta(u_0)=0\) la planitud se rompe de forma exacta: la
fibra tiene dimensión positiva, o \(I_{u_0}=\langle1\rangle\), o salta la
multiplicidad.

| Fixture | \(\dim\) | \(U\) | \(\Delta\) | \(\deg\) | Puntos singulares |
|---|---|---|---|---|---|
| `is_zero_blindado_discriminante_bn254` | 1 | [0] | \(u\) | 1 | \(u=0\Rightarrow\dim1\) |
| `num2bits3_vulnerable_discriminante_bn254` | 2 | [0,1] | \(1\) | 0 | ninguno (frontera) |
| `mux1_aritmetico_discriminante_bn254` | 2 | [2,3] | \(1\) | 0 | ninguno (frontera) |
| `mux1_sin_booleano_discriminante_bn254` | 3 | [2,4,5] | \(u_5\) | 1 | \(u_5=0\Rightarrow\dim1\) |
| `ramificacion_nilpotente_discriminante_bn254` | 1 | [1] | \(u_1\) | 1 | \(u_1=0\Rightarrow e:1\to2\) |

Los dos primeros fixtures tienen \(\Delta\) constante: no existe lugar
singular sobre \(\mathbb F_p\) y se publica como **frontera**, no como tabla
falsa. En `mux1_aritmetico` el conjunto libre se rechaza con
`dimension_insuficiente` o `no_independiente`, lo que también se certifica.
Todo el cálculo es `int`/`Fraction`/`pow` modular exacto, sin enumerar
\(\mathbb F_p^k\).

## Blindaje y composición binaria `v1.3.0`: H_ZK_26

El blindaje constructivo toma el `IsZero` vulnerable (ver H_ZK_24), añade un
cable auxiliar \(\mathrm{inv}\) con la restricción
\(w_{\mathrm{in}}w_{\mathrm{inv}}+w_{\mathrm{out}}-1=0\) y levanta el
testigo con \(w_{\mathrm{inv}}=0\) si \(w_{\mathrm{in}}=0\) (y entonces
\(w_{\mathrm{out}}=1\)), o \(w_{\mathrm{inv}}=(1-w_{\mathrm{out}})/w_{\mathrm{in}}\)
en otro caso. El circuito blindado se reparsea, se comprueba que el testigo
satisface las tres restricciones y se audita: la salida queda única.

| Caso | Cables | Restricciones | \(w_{\mathrm{inv}}\) | Salida | Forjas |
|---|---|---|---|---|---|
| `...in_0_bn254` | 4 | 3 | 0 | \(\{1\}\) | 0 |
| `...in_7_bn254` | 4 | 3 | \(7^{-1}\) | \(\{0\}\) | 0 |

La composición \(\texttt{componer\_y\_auditar\_r1cs}\) fusiona dos módulos
`.r1cs` v1 + `.sym` + `.wtns` v2 por una frontera de cables identificados
(union-find con el cable constante compartido), comprueba que los testigos
coinciden en la frontera (`RC 1` si no), coloca la salida en el cable 1 y las
públicas a continuación, emite los tres artefactos y audita la salida.

| Cadena | Cables | Restricciones | Salida | Forjas | Clasificación |
|---|---|---|---|---|---|
| `is_zero_vulnerable` | 4 | 4 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| `is_zero_blindada` | 6 | 6 | \(\{0\}\) | 0 | `seguro_unico` |

```sh
python3 -B auditoria_fp.py --blindar-is-zero circuito.r1cs --sym circuito.sym \
    --wtns circuito.wtns [--entrada in] [--salida out] \
    [--salida-r1cs prefijo] [--json]

python3 -B auditoria_fp.py --componer-r1cs a.r1cs --sym a.sym --wtns a.wtns \
    --r1cs-2 b.r1cs --sym-2 b.sym --wtns-2 b.wtns --frontera "1:2" \
    --salida "2:1" --publicas "1:2" [--salida-r1cs prefijo] [--json]
```

`--blindar-is-zero` devuelve `RC 0` si certifica salida única y `RC 1` si un
artefacto es inválido o mutado. `--componer-r1cs` devuelve `RC 0` para
`seguro_unico`, `RC 2` para `vulnerable_forjable` y `RC 1` si la frontera es
inconsistente o un artefacto es inválido.

## Jacobiano formal y suavidad de Zariski `v1.4.0`: H_ZK_27

Para \(I=\langle f_1,\dots,f_m\rangle\subseteq\mathbb F_p[x_0,\dots,x_{n-1}]\)
de dimensión \(d\) y un punto racional \(x\in\mathbb F_p^n\), el espacio
tangente de Zariski es \(T_xV(I)=\ker J_F(x)\) con
\(J_F=(\partial f_i/\partial x_j)\), de modo que
\(\dim T_x=n-\operatorname{rango}J_F(x)\). En la variedad se certifica
\(\dim T_x\ge d\), con igualdad exactamente en los puntos lisos. El lugar
singular se construye como
\(\operatorname{Sing}(I)=I+I_{n-d}(J_F)\), el ideal generado por los menores
de tamaño \(n-d\) del jacobiano, y se decide con una base de Gröbner: si es
el ideal unitario la variedad es lisa en todos sus puntos racionales
medidos; si no, sus generadores describen el lugar singular exacto.

| Fixture | \(n\) | \(d\) | \(\operatorname{codim}\) | Testigos | \(\dim T_x\) | \(\operatorname{Sing}(I)\) |
|---|---|---|---|---|---|---|
| `num2bits3_podado_suavidad_bn254` | 4 | 0 | 4 | 8 | 0 | \(\langle1\rangle\) |
| `is_zero_blindado_suavidad_bn254` | 4 | 1 | 3 | 2 | 1 | \(\langle1\rangle\) |
| `raiz_doble_nilpotente_suavidad_bn254` | 1 | 0 | 1 | 1 | 1 | \(\langle x-1\rangle\) |

El caso `raiz_doble_nilpotente` es la frontera honesta: \(I=\langle(x-1)^2\rangle\)
tiene dimensión \(0\) pero el jacobiano se anula en \(x=1\), luego
\(\dim T_x=1>0\) y el punto es singular. En `is_zero_blindado` se publica una
**corrección**: el punto \((w_{\mathrm{in}},w_{\mathrm{out}},w_{\mathrm{inv}},w)
=(0,1,0,1)\) es liso, con rango \(3\) y \(\dim T_x=1=d\). El discriminante
de Noether \(\Delta(w_{\mathrm{in}})=w_{\mathrm{in}}\) detecta no-planitud de
la fibra \(w_{\mathrm{in}}=0\), no una singularidad de la variedad.

```sh
python3 -B auditoria_fp.py --json   # sección jacobiana del recibo
```

## Composición de cadenas R1CS `v1.4.0`: H_ZK_28

`componer_cadena_r1cs` generaliza la composición binaria a \(k\ge2\) módulos.
Cada interfaz \((m_i{:}\mathrm{out}=m_{i+1}{:}\mathrm{in})\) se fusiona con
un union-find que comparte el cable constante; si dos `.wtns` discrepan en un
cable identificado se lanza `FronteraInconsistente` y la cadena se rechaza
con `RC 1`. La salida de la cadena se coloca en el cable \(1\), las públicas
a continuación, y el compuesto se audita con el eliminador de salida.

| Cadena de 3 `IsZero` | Cables | Restricciones | Salida | Forjas | Clasificación |
|---|---|---|---|---|---|
| todos vulnerables | 5 | 6 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| todos blindados | 8 | 9 | \(\{1\}\) | 0 | `seguro_unico` |
| primer eslabón vulnerable | 7 | 8 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| eslabón central vulnerable | 7 | 8 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| último eslabón vulnerable | 7 | 8 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| frontera inconsistente | — | — | — | — | rechazo `RC 1` |

Basta un eslabón vulnerable para que la cadena completa sea
`vulnerable_forjable`, incluso si los otros dos están blindados; en ese caso
se emite un `.wtns` forjado completo que satisface el `.r1cs` compuesto y
conserva las entradas públicas. Solo reemplazar los tres eslabones por la
salida de `blindar_is_zero_r1cs` sella la cadena (`seguro_unico`, 0 forjas).

```sh
python3 -B auditoria_fp.py --componer-cadena-r1cs a.r1cs,b.r1cs,c.r1cs \
    --sym-cadena a.sym,b.sym,c.sym --wtns-cadena a.wtns,b.wtns,c.wtns \
    --frontera "1:out=2:in,2:out=3:in" --salida "3:out" \
    --publicas "1:in" [--salida-r1cs prefijo] [--json]
```

Devuelve `RC 0` para `seguro_unico`, `RC 2` para `vulnerable_forjable` y
`RC 1` si la frontera es inconsistente, faltan módulos o un artefacto es
inválido. Los cables pueden darse por índice o por nombre del `.sym`.

## Cono tangente y ramificación diferencial `v1.5.0`: H_ZK_29

Para \(I=\langle f_1,\dots,f_m\rangle\subseteq\mathbb F_p[x_0,\dots,x_{n-1}]\)
y un punto racional \(x\in\mathbb F_p^n\), se traslada cada generador
exactamente, \(f_i(x+h)\), y se toma su componente homogénea de menor grado.
El ideal \(\operatorname{in}_x I=\langle \operatorname{in}_x f_1,\dots\rangle\)
es el **cono tangente**; su dimensión y su grado en dimensión \(0\) son la
multiplicidad de Samuel \(\mu_x(I)\). Si el cono es cero-dimensional se
cuenta el número de ramas como el grado de su radical, certificado con
`radical_ideal`; en dimensión positiva se publica la multiplicidad y se
marca `num_ramas_certificado = False`.

La proyección diferencial a una base `vars_base` se calcula como
\(d\pi_x=\ker J_F(x)\to \mathbb F_p^{\text{base}}\). La proyección es
`etale` cuando \(\dim\ker J_F(x)=\dim\ker d\pi_x\) y
\(\dim T_x=\#\text{vars\_base}\); es `ramificado_vertical` cuando
\(\ker d\pi_x\neq0\). Cada testigo se clasifica además como
`fuera_de_variedad`, `inconsistente`, `singular_ramas`, `singular`,
`liso_reducido` o `engrosamiento_nilpotente`.

| Fixture | \(\dim\) | \(\mu\) | Ramas | Clasificación | \(\ker d\pi\) |
|---|---|---|---|---|---|
| `num2bits3_podado_cono_bn254` | 0 | 1 | 1 | `liso_reducido` (8 puntos) | 0 (etale) |
| `raiz_doble_cono_bn254` | 0 | 2 | 1 | `engrosamiento_nilpotente` | 1 |
| `cruce_nodal_cono_bn254` | 1 | 2 | 2 | `singular_ramas` | 1 |
| `is_zero_blindado_cono_bn254` | 1 | 1 | 1 | `liso_reducido` / `singular` | 0 / 1 |

```sh
python3 -B auditoria_fp.py --json   # sección cono_tangente del recibo
```

## DAG R1CS con abanico y corte mínimo `v1.5.0`: H_ZK_30

`componer_dag_r1cs` fusiona un DAG arbitrario de módulos `.r1cs` con
union-find sobre pares \((\text{módulo},\text{cable})\). Se permiten fuentes
repetidas (abanico), pero se rechazan destinos repetidos, autoreferencias,
enlaces redundantes, cables constantes en la frontera y ciclos en el grafo de
módulos. El resultado publica `orden_topologico`, `aristas`,
`fuentes_con_abanico` y `grados_salida`; el compuesto se audita con el
eliminador de salida `v13`.

`diagnosticar_culpables_dag` audita cada módulo localmente y marca como
`culpables` los que son `vulnerable_forjable`. Después enumera subconjuntos
por cardinalidad y orden lexicográfico; el primero que vuelve `seguro_unico`
al DAG completo es el `corte_minimo`. El blindaje se aplica añadiendo
`out = witness_out` al módulo. Los culpables que no hace falta enmascarar se
publican en `enmascarados`.

| DAG diamante | Salida | Forjas | Culpables | Corte | Estado |
|---|---|---|---|---|---|
| `dag_diamante_cero_vulnerable_bn254` | \(\{0,1\}\) | 1 | \(\{2\}\) | \(\{2\}\) | `sellado` |
| `dag_diamante_siete_seguro_bn254` | \(\{0\}\) | 0 | \(\{3\}\) | \(\varnothing\) | `seguro_sin_corte` |

En el primer diamante el `IsZero` central es vulnerable y su máscara sella el
DAG. En el segundo el módulo «distinto de siete» es localmente vulnerable,
pero la entrada pública \(7\) hace que la salida sea única sin máscara: el
culpable queda `enmascarado` por la restricción pública, no por un corte.

```sh
python3 -B auditoria_fp.py --componer-dag-r1cs a.r1cs,b.r1cs,c.r1cs,d.r1cs \
    --sym-dag a.sym,b.sym,c.sym,d.sym --wtns-dag a.wtns,b.wtns,c.wtns,d.wtns \
    --frontera "1:out=2:in,1:out=3:in,2:out=4:in,3:out=4:in" \
    --salida "4:out" --publicas "1:in" [--salida-r1cs prefijo] [--json]
```

Devuelve `RC 0` cuando el DAG enmascarado es `seguro_unico`, `RC 2` si sigue
siendo `vulnerable_forjable` y `RC 1` si la frontera, el DAG o un artefacto
es inválido.

## Energía, simetría trifásica y colapso de tensión `v1.6.0`: H_ZK_31

La red de tres nudos en anillo `1-2-3` tiene resistencias \(R_e\),
corrientes \(I_e\), tensiones \(V_v\) e inyecciones \(J_v\). El modelo
físico impone Ohm (\(V_u-V_v-R_eI_e=0\)), las ecuaciones de nudo
(\(I_{\text{sal}}-I_{\text{ent}}=J_v\)), la fijación de gauge
\(V_1+V_2+V_3=0\) y la identidad de Joule \(P=\sum_e R_eI_e^2\). Sobre esas
ecuaciones se cumple la identidad de Tellegen–Joule
\(\sum_v V_vJ_v=\sum_e R_eI_e^2\); el certificado calcula su forma normal
exacta respecto de una base de Gröbner y exige residuo nulo.

| Rama | Ecuación de Joule | \(\dim\) de Krull | \(\mu\) | Potencia | Energía fantasma |
|---|---|---|---|---|---|
| `red_energia_tellegen_sellada_bn254` | incluida | 0 | 1 | única | no |
| `red_energia_sin_disipacion_bn254` | omitida | 1 | — | libre | sí (\(\Delta P=1\)) |

Sin la ecuación de Joule, \(P\) queda libre: el estado físico sellado
\((V,I,P)\) y el testigo fantasma \((V,I,P+1)\) satisfacen todas las demás
ecuaciones, pero el segundo viola \(P=\sum R_eI_e^2\). La solución sellada
sobre \(\mathbb F_p\) es \(V=(1,-\tfrac13,-\tfrac23)\),
\(I=(\tfrac43,\tfrac13,-\tfrac53)\) y \(P=\tfrac{14}{3}\), con
\(R=(1,1,1)\), \(J=(3,-1,-2)\).

La simetría \(Z/3Z\) se certifica con una raíz cúbica primitiva \(\omega\)
(\(\omega^3=1\), \(1+\omega+\omega^2=0\)): las corrientes
\((a,\omega a,\omega^2a)\) suman cero, sus cuadrados suman cero, la rotación
ordena las fases y tiene orden tres.

El colapso de tensión se modela con la fibra
\(V^2-V_{\text{src}}V+RP\) en \(\mathbb F_p[V_{\text{src}},P,V]\). El
discriminante \(V_{\text{src}}^2-4RP\) separa dos regímenes:

| Fixture | \(V_{\text{src}}\) | \(P\) | Discriminante | Raíces | \(\mu\) | Proyección |
|---|---|---|---|---|---|---|
| `colapso_tension_normal_bn254` | 5 | 6 | 1 | 2, 3 | 1 | `etale` |
| `colapso_tension_critico_bn254` | 4 | 4 | 0 | 2 (doble) | 2 | `ramificado_vertical` |

En el régimen crítico la familia tiene \(\dim\ker d\pi=1\): la tensión de
colapso no se puede despejar localmente de \((V_{\text{src}},P)\) y la fibra
engrosa con multiplicidad de Samuel 2.

## Micro-red de energía en R1CS `v1.6.0`: H_ZK_32

`construir_microred_r1cs_bn254(blindada)` serializa ocho cables
`one, P_load, V_src, V, I, I_sq, P_loss, P_true` y el testigo físico
\([1,6,5,2,3,9,9,6]\), que satisface \(I^2=I_{\text{sq}}\),
\(I_{\text{sq}}=P_{\text{loss}}\), \(VI=P_{\text{true}}\) y
\(V_{\text{src}}-V-I=0\). El modelo sellado añade \(P_{\text{load}}=P_{\text{true}}\)
y \(V_{\text{src}}I=P_{\text{load}}+P_{\text{loss}}\); el vulnerable solo
impone \(P_{\text{load}}(P_{\text{load}}-P_{\text{true}})=0\).

| Variante | Restricciones | Salidas \(P_{\text{load}}\) | Clasificación | RC |
|---|---|---|---|---|
| `microred_energia_sellada_bn254` | 6 | \(\{6\}\) | `seguro_unico` | 0 |
| `microred_energia_vulnerable_bn254` | 5 | \(\{0,6\}\) | `vulnerable_forjable` | 2 |

La forja \(P_{\text{load}}=0\) satisface el 100 % de las restricciones y
conserva las entradas públicas, pero deja el balance de fuente
\(V_{\text{src}}I-(P_{\text{load}}+P_{\text{loss}})=6\neq0\): energía
fantasma. El auditor resuelve los cables por nombre en el `.sym`, evalúa los
residuos exactos de Joule, entrega, medida y balance, y publica el `.wtns`
forjado con su `sha256`.

```sh
python3 -B auditoria_fp.py --auditar-energia-r1cs micro.r1cs \
    --sym micro.sym --wtns micro.wtns [--json]
```

Devuelve `RC 0` para una micro-red conservativa y única, `RC 2` para una
micro-red con energía fantasma forjable y `RC 1` si un artefacto es inválido.

## Mallas de Thomson, corrientes circulantes y silla-nodo `v1.7.0`: H_ZK_33

La malla de cuatro nudos `0–3` y cinco aristas
\((0,1),(1,2),(2,3),(3,0),(0,2)\) tiene matriz de incidencia \(B\), con
resistencia \(R_e\), corriente \(I_e\), tensión nodal \(V_v\) e inyección
\(J_v\). El flujo físico impone Ohm (\(V_u-V_v-R_eI_e=0\)), las ecuaciones
de nudo (\(BI=J\)) y la identidad de Joule \(P=\sum_eR_eI_e^2\). El
principio variacional de Thomson dice que el reparto de corrientes que
satisface KCL y disipa el mínimo de Joule es exactamente el que cumple KVL:
el gradiente \(2RI\) vive en el espacio fila de \(B\), y el multiplicador
\(\mu\) satisface \(B^{\mathsf T}\mu=2RI\), que es KVL.

| Rama | Ecuación de ciclo | \(\dim\) de Krull | \(\mu\) | Circulantes | Potencia |
|---|---|---|---|---|---|
| `malla_thomson_sellada_bn254` | incluida | 0 | 1 | 0 | 35, única |
| `malla_thomson_sin_kvl_bn254` | omitida | 2 | 2 | 2 | 35 + 10 o 35 + 12 |

Con \(R=(1,2,3,4,5)\) y \(J=(6,-2,-1,-3)\), la solución sellada es
\(I=(3,1,1,-2,1)\), \(V=(0,-3,-5,-8)\) y \(P=35\). La forma normal de cada
ecuación de ciclo respecto de la base de Gröbner sellada es nula. Sin las
dos ecuaciones de ciclo, el ideal admite dos familias de corrientes
circulantes \(\delta\) con \(B\delta=0\), \(\delta\neq0\):

| Ciclo | \(\delta\) | \(P_{\text{fantasma}}\) | \(\Delta P\) |
|---|---|---|---|
| \((0,1,2,3)\) | \((1,1,1,1,0)\) | 45 | 10 |
| \((4,2,3)\) | \((0,0,1,1,1)\) | 47 | 12 |

La primera derivada \(2I^{\mathsf T}R\delta\) se anula en el óptimo, pero la
segunda variación \(2\delta^{\mathsf T}R\delta\) es positiva: los dos
testigos satisfacen KCL y Joule con la misma topología y difieren solo en la
disipación.

La curva de carga reactiva \(V_{\text{src}}V=V^2+RP+XQ\) se escribe
\(V^2-bV+c=0\) con \(b=V_{\text{src}}^2-2(RP+XQ)\) y
\(c=(R^2+X^2)(P^2+Q^2)\); su discriminante es \(\Delta=b^2-4c\).

| Fixture | \(V_{\text{src}}\) | \(R\) | \(X\) | \(P\) | \(Q\) | \(\Delta\) | Raíces | \(\mu\) | Proyección |
|---|---|---|---|---|---|---|---|---|---|
| `silla_nodo_regular_bn254` | 5 | 1 | 0 | 4 | 0 | 225 | 1, 16 | 1, 1 | `etale` |
| `silla_nodo_reactivo_regular_bn254` | 5 | 3 | 4 | 1 | 2 | \(-491\) | dos simples | 1, 1 | `etale` |
| `silla_nodo_critico_bn254` | 6 | 1 | 0 | 9 | 0 | 0 | 9 (doble) | 2 | `ramificado_vertical` |
| `silla_nodo_reactivo_critico_bn254` | 6 | 1 | 0 | 8 | 6 | 0 | 10 (doble) | 2 | `ramificado_vertical` |

En el régimen crítico la raíz doble es \(b/2\), la fibra engrosa con
multiplicidad de Samuel 2 y \(\dim\ker d\pi=1\): la tensión no se despeja
localmente de \((P,Q)\).

## Flujo de malla Thomson en R1CS `v1.7.0`: H_ZK_34

`construir_malla_thomson_r1cs_bn254(blindada)` serializa doce cables
`one, P, I_0..I_4, S_0..S_4` y el testigo físico
\([1,35,3,1,1,-2,1,9,1,1,4,1]\), que satisface las cinco ecuaciones de
cuadrado \(S_e=I_e^2\), las cuatro de nudo \(BI=J\) y la de Joule
\(P=\sum_eR_eS_e\). La variante blindada añade las dos ecuaciones de ciclo
\(\sum_{e\in c}R_eI_e=0\) que sellan KVL; la vulnerable las omite y deja
\(P\) libre.

| Variante | Restricciones | Salidas \(P\) | \(\dim\) de Krull | \(\mu\) | Clasificación | RC |
|---|---|---|---|---|---|---|
| `malla_thomson_sellada_bn254` | 12 | \(\{35\}\) | 0 | 1 | `seguro_unico` | 0 |
| `malla_thomson_sin_kvl_bn254` | 10 | libres (\(p\) valores) | 2 | 4 | `vulnerable_forjable` | 2 |

La forja \(\delta=(1,1,1,1,0)\) produce el testigo
\([1,45,4,2,2,-1,1,16,4,4,1,1]\), que satisface el 100 % de las
restricciones, respeta KCL y los cuadrados, y cambia la potencia de 35 a 45
con una disipación extra de 10. La multiplicidad 4 del modelo vulnerable
proviene de las variables auxiliares \(S_e\) acopladas por los cuadrados,
frente a la multiplicidad 2 de la malla sin auxiliares. El auditor reduce
cada forma de ciclo módulo la base de Gröbner, decide si KVL está sellada,
publica el `.wtns` forjado con su `sha256` y exige que el testigo original
satisfaga todos los residuos.

```sh
python3 -B auditoria_fp.py --auditar-flujo-malla-r1cs malla.r1cs \
    --sym malla.sym --wtns malla.wtns [--json]
```

Devuelve `RC 0` para una malla sellada con flujo único, `RC 2` para una
malla con corriente circulante forjable y `RC 1` si un artefacto es inválido.

## Kennelly, Kron y condensación Δ–Y `v1.8.0`: H_ZK_35

Un triángulo de resistencias \(R_{ab},R_{bc},R_{ca}\) es equivalente, para
toda tensión aplicada a sus tres nudos, a una estrella
\(R_a,R_b,R_c\) cuando se cumple la transformación de Kennelly. Con
\(S=R_{ab}+R_{bc}+R_{ca}\) y \(T=R_aR_b+R_bR_c+R_cR_a\), el ideal

\[
I_K=\langle R_cR_{ab}-T,\ R_aR_{bc}-T,\ R_bR_{ca}-T\rangle
\subseteq\mathbb F_p[R_{ab},R_{bc},R_{ca},R_a,R_b,R_c]
\]

tiene una base de Gröbner `lex` de tres elementos con términos principales
\(R_{ca}R_b\), \(R_{bc}R_a\) y \(R_{ab}R_c\), coprimos por pares. Por el
criterio de los pares coprimos, la base es de Gröbner sin calcular
\(S\)-polinomios, y el auditor la recomputa con Buchberger para no confiar en
la marca.

La reducción de Kron de la estrella da \(L_Y=M/T\) y la del triángulo
\(L_\Delta=N/D\) con \(D=R_{ab}R_{bc}R_{ca}\). Los nueve residuos simbólicos
\(TN_{ij}-DM_{ij}\) y el residuo de potencia
\(T(V^{\mathsf T}NV)-D(V^{\mathsf T}MV)\) se reducen a cero módulo \(I_K\);
no se comprueba la identidad en un punto, sino sobre todo el ideal.

| Instancia | Triángulo | \(S\) | Estrella | \(T\) | \(V\) | \(P\) |
|---|---|---|---|---|---|---|
| canónica | (3, 6, 9) | 18 | (3/2, 1, 3) | 9 | (21, 10, 0) | 106 |
| forjada | (6, 6, 6) | 18 | (2, 2, 2) | 12 | (20, 4, 0) | 112 |

El laplaciano canónico es
\(L=\begin{pmatrix}4/9&-1/3&-1/9\\-1/3&1/2&-1/6\\-1/9&-1/6&5/18\end{pmatrix}\),
con corrientes \(J=(6,-2,-4)\) y potencia \(P=106\). La forja conserva
\(S=18\) y las corrientes, pero cambia \(T\) de 9 a 12 y la potencia de 106 a
112; la identidad \(SR_a-R_{ab}R_{ca}\) vale \(0\) en el físico y \(-9\) en la
forja.

| Modelo | Ecuaciones | \(\dim\) de Krull | \(\mu\) | Lectura |
|---|---|---|---|---|
| sellado | Kennelly + estrella fija | 0 | 1 | triángulo único |
| vulnerable | estrella fija + \(S=18\) | 2 | 1 | dos grados de libertad |

La variedad \(S_\Delta\) de la familia \(\Delta\)–\(Y\) añade
\(J=\langle SR_a-R_{ab}R_{ca},\ S-(R_{ab}+R_{bc}+R_{ca})\rangle\) en cinco
variables. En el punto regular \((3,6,9,18,3/2)\) la proyección a
\((R_{ab},R_{bc},R_{ca})\) es `etale`: \(\ker d\pi=0\), cono de multiplicidad
1 y clasificación `liso_reducido`. En el origen \(\ker d\pi=1\), la
multiplicidad del cono es 2 y la clasificación es `singular_ramas`. El polo
\(S=0\) con \((R_{ab},R_{bc},R_{ca})=(2,3,-5)\) no pertenece a la variedad: el
ideal aumentado por las ecuaciones del punto es unitario, \(\dim=-1\), y se
clasifica `fuera_de_variedad`.

## Condensación Δ–Y en R1CS `v1.8.0`: H_ZK_36

`construir_estrella_triangulo_r1cs_bn254(blindada)` serializa nueve cables
`one, P, g_ab, g_bc, g_ca, D_ab, D_bc, D_ca, inv_ab`. Las restricciones
comunes fijan los tres productos \(D_{ij}=g_{ij}g_{jk}\), el inverso
\(g_{ab}\cdot inv_{ab}=1\) y la potencia lineal
\(P=121g_{ab}+100g_{bc}+441g_{ca}\). Las tensiones de la estrella son
\((21,10,0)\) y las conductancias físicas \((1/3,1/6,1/9)\), con
\(P=106\). La variante blindada añade las tres ecuaciones de Kennelly
\(g_a g_{bc}=D_{ab}+D_{bc}+D_{ca}\), \(g_b g_{ca}=\sum D\) y
\(g_c g_{ab}=\sum D\).

| Variante | Restricciones | \(\dim\) de Krull | \(\mu\) | Clasificación | RC |
|---|---|---|---|---|---|
| `estrella_triangulo_sellada_bn254` | 8 | 0 | 1 | `seguro_unico` | 0 |
| `estrella_triangulo_suma_forjable_bn254` | 5 | 3 | 7 | `vulnerable_forjable` | 2 |

Sin Kennelly, el triángulo \((1/2,1/2,1/2)\) satisface el 100 % de las
restricciones, conserva las entradas públicas y eleva la potencia de 106 a
331, con diferencia 225. El auditor resuelve los cables por nombre en el
`.sym`, verifica el testigo original, reduce cada forma de Kennelly módulo la
base de Gröbner, mide dimensión y multiplicidad, sintetiza el `.wtns` forjado
y comprueba que también satisface el `.r1cs`.

```sh
python3 -B auditoria_fp.py --auditar-estrella-triangulo-r1cs red.r1cs \
    --sym red.sym --wtns red.wtns [--json]
```

Devuelve `RC 0` para una condensación sellada con potencia única, `RC 2` para
una condensación que admite triángulos forjados y `RC 1` si un artefacto es
inválido.

## Symanzik–Kirchhoff y dualidad de Whitney `v1.9.0`: H_ZK_37

El teorema del árbol matricial factoriza el determinante del laplaciano
ponderado \(L=D-A\) de un grafo conexo en el determinante interior y el
complemento de Schur. Con \(B=\{0,1\}\) e \(I=\{2,3\}\) en el tetraedro
\(K_4\), todos los pesos iguales a 1 dan

\[
L_{II}=\begin{pmatrix}3&-1\\-1&3\end{pmatrix},\qquad
\det L_{II}=8,\qquad g_{\text{eff}}=2,\qquad
8\cdot2=16=\tau(K_4),
\]

donde \(\tau(K_4)=16\) es el número de árboles abarcadores. Con pesos
\((1,2,3,4,5,6)\) resultan \(\tau=556\), \(\det L_{II}=132\) y
\(g_{\text{eff}}=139/33\), y \(132\cdot139/33=556\). Ambas identidades se
recomputan sobre \(\mathbb Q\) y módulo \(p\), incluido el primo de BN254.

La dualidad plana de Whitney asocia a cada grafo plano \(G\) un dual
\(G^*\): cada cara es un nudo y cada arista \(e\) cruza su dual \(e^*\). Con
\(r_e=g_e^{-1}\),

\[
\tau(G^*)(r)=\Big(\prod_{e\in E}r_e\Big)\tau(G)(g).
\]

\(K_4\) es autodual (4 nudos, 6 aristas, grado 3). El prisma triangular
\(Y_3\) (6 nudos, 9 aristas) tiene por dual a \(K_5\) menos una arista
(5 nudos, grados \(3,3,4,4,4\)), que no es autodual; el dual del dual
recupera el prisma. La construcción usa sistemas de rotación y las
permutaciones de dardos \(\sigma\), \(\alpha\) y \(\varphi\), no una
incrustación geométrica.

El criterio de regularidad es
\(\dim(\ker B\cap\operatorname{im}B^{\mathsf T})=n-\operatorname{rango}(L)-1\),
que se anula exactamente cuando \(\tau(G)\not\equiv0\pmod p\). Como
\(\tau(K_4)=16\), en \(p=2\) la dimensión es 2 y la fibra resuena; en el
primo de BN254 es 0 y el modelo es regular. La resonancia de Schur mide lo
mismo en el complemento interior: en BN254 \(\det L_{II}=8\) es invertible y
el certificado de Bézout \(\det L_{II}\cdot\lambda\equiv1\) existe (fibra
de dimensión 0, \(\mu=1\), etale); en \(p=2\), \(\det L_{II}=0\), el rango
baja a 1, la nulidad es 1 y el núcleo \((1,1)\) se proyecta a la imagen de
puertos \((0,0)\).

## Red K4 de Schur en R1CS `v1.9.0`: H_ZK_38

`construir_simanzik_whitney_r1cs_bn254(sellada)` usa veinte cables
`one, det, V0..V3, g01..g23, I01..I23, sq23, invd`. Las seis aristas se
orientan con \(u<v\) y cumplen la ley de Ohm \(g_e(V_u-V_w)=I_e\), más las
KCL interiores \(I_{02}+I_{12}-I_{23}=0\) e \(I_{03}+I_{13}+I_{23}=0\). El
determinante se escribe sin inversos,
\((g_{02}+g_{12}+g_{23})(g_{03}+g_{13}+g_{23})=\texttt{det}+g_{23}^2\), con
\(g_{23}^2=\texttt{sq23}\), y se fijan \(V_0=0\), \(V_1=1\). La variante
sellada añade la forma de Bézout \(\texttt{det}\cdot\texttt{invd}=1\).

El testigo físico es \(g=(1,1,1,1,1,1)\),
\(V=(0,1,1/2,1/2)\), \(I=(-1,-1/2,-1/2,1/2,1/2,0)\), con
\(\texttt{det}=8\), \(\texttt{sq23}=1\), \(\texttt{invd}=8^{-1}\) y potencia
disipada 2.

| Variante | Restricciones | \(\det L_{II}\) | Nulidad | \(\dim\) de fibra | Clasificación | RC |
|---|---|---|---|---|---|---|
| `simanzik_whitney_sellada_bn254` | 13 | 8 | 0 | 0, \(\mu=1\) | `schur_no_singular` | 0 |
| `simanzik_whitney_resonante_bn254` | 12 | 0 | 1 | 1 | `vulnerable_resonancia_schur` | 2 |

Sin Bézout, la elección \(g=(1,-1,1,1,-1,1)\) y la familia \(V_2=1+t\),
\(V_3=t\) tiene \(\det=0\) para todo \(t\). Dos miembros, \(t=1\) y \(t=0\),
satisfacen el 100 % de las restricciones y comparten la frontera
\((V_0,V_1,I_{01},\texttt{det})\), pero difieren en los cables internos
\(V_2,V_3,I_{02},I_{03},I_{12},I_{13}\). El núcleo \((1,1)\) de \(L_{II}\)
tiene imagen \((0,0)\) en los puertos y disipa potencia 0: la vulnerabilidad
es maleabilidad del testigo, no un cambio de potencia en la frontera. El
auditor resuelve los cables por nombre, verifica Ohm, KCL, determinante y
cuadrado, decide si Bézout pertenece al ideal R1CS por coincidencia
polinómica normalizada o envolvente lineal exacta (comprobación suficiente,
no una base de Gröbner de veinte variables) y, si falta, sintetiza los dos
testigos resonantes, serializa el `.wtns` fantasma y lo reparsea.

```sh
python3 -B auditoria_fp.py --auditar-simanzik-whitney-r1cs red.r1cs \
    --sym red.sym --wtns red.wtns [--json]
```

Devuelve `RC 0` para una red de Schur no singular, `RC 2` para una red con
resonancia fantasma y `RC 1` si un artefacto es inválido.

## Polinomio de Tutte y flujos `v2.0.0`: H_ZK_39

El polinomio bivariado de Tutte se calcula con la recurrencia exacta de
contracción–delección y memoización canónica del multigrafo: una arista
regular aporta \(T_{G\setminus e}+T_{G/e}\), un puente \(x\,T_{G/e}\) y un
lazo \(y\,T_{G\setminus e}\). En el tetraedro

\[
T_{K_4}(x,y)=x^3+3x^2+2x+4xy+2y+3y^2+y^3 .
\]

Las evaluaciones estructurales se contrastan con conteos brutos
independientes sobre subconjuntos y orientaciones:

| Grafo | \(T_G\) | \(T(1,1)\) | \(T(2,1)\) | \(T(1,2)\) | \(T(2,0)\) | \(T(0,2)\) | \(F_G(5)\) |
|---|---|---|---|---|---|---|---|
| \(K_4\) | \(x^3+3x^2+2x+4xy+2y+3y^2+y^3\) | 16 | 38 | 38 | 24 | 24 | 24 |
| \(C_3\) | \(x^2+x+y\) | 3 | 7 | 4 | 6 | 2 | 4 |
| \(B_3\) | \(y^2+y+x\) | 3 | 4 | 7 | 2 | 6 | 12 |
| \(K_{1,3}\) | \(x^3\) | 1 | 8 | 1 | 8 | 0 | 0 |
| \(L_3\) | \(y^3\) | 1 | 1 | 8 | 0 | 8 | 64 |

Los duales se construyen con sistemas de rotación \(\sigma\), \(\alpha\) y
\(\varphi=\sigma\circ\alpha\), sin incrustación geométrica, y se certifica
\(T_{G^*}(x,y)=T_G(y,x)\) para \(K_4\) (autodual), \(C_3\sim B_3\),
\(K_{1,3}\sim L_3\), \(C_4\) y el puente de Wheatstone. El polinomio de
flujos nulos en ningún lugar sobre \(\mathbb F_p\) es
\(F_G(p)=(-1)^{|E|-|V|+c}T_G(0,1-p)\) y se contrasta con la enumeración
completa de flujos en \((\mathbb F_5^\times)^E\) que cierran KCL. La pata
anula \(F_G(p)\) porque ningún ciclo atraviesa su puente.

## Flujos en R1CS `v2.0.0`: H_ZK_40

`construir_tutte_flujos_r1cs_bn254(blindada)` usa trece cables
`one, f01..f23, nu01..nu23`, con \(\nu_e=f_e^{-1}\). Las seis aristas se
orientan con \(u<v\). La variante sellada impone las cuatro KCL y, por cada
arista, el sello de Bézout \(f_e\nu_e=\texttt{one}\): 10 restricciones en
total. El testigo válido es \(f=(3,-1,-2,4,-1,3)\) con
\(\nu_e=f_e^{-1}\), sin ceros, y clasifica `flujo_valido_sin_ceros` con
`RC 0`.

Sin los sellos solo quedan las cuatro KCL. Entonces
\(f=(3,-1,-2,1,2,0)\) mata la arista \(f_{23}\) y sigue cerrando todas las
KCL. El auditor sintetiza ese testigo, comprueba que satisface el `.r1cs`
con cero fallos, serializa su `.wtns` y lo reparsea. La variante forjable
tiene 4 restricciones, clasifica `vulnerable_flujo_con_ceros` y devuelve
`RC 2`. La incidencia de \(K_4\) tiene rango 3, así que el espacio de ciclos
tiene dimensión 3.

| Variante | Restricciones | Bézout | Ceros | Forja | Clasificación | RC |
|---|---|---|---|---|---|---|
| `tutte_flujos_sellada_bn254` | 10 | sí | 0 | no | `flujo_valido_sin_ceros` | 0 |
| `tutte_flujos_forjable_bn254` | 4 | no | 0 | sí | `vulnerable_flujo_con_ceros` | 2 |

```sh
python3 -B auditoria_fp.py --auditar-tutte-flujos-r1cs flujos.r1cs \
    --sym flujos.sym --wtns flujos.wtns [--json]
```

Devuelve `RC 0` para un flujo sin ceros con Bézout sellado, `RC 2` para un
flujo con arista muerta y `RC 1` si un artefacto es inválido.

## Polinomio cromático y dualidad planar `v2.1.0`: H_ZK_41

El polinomio cromático se obtiene del de Tutte por la especialización
exacta

\[
P_G(q)=(-1)^{|V|-c}\,q^c\,T_G(1-q,0)\in\mathbb Z[q],
\]

que solo conserva los monomios \((i,0)\) y expande \((1-q)^i\) con
coeficientes binomiales enteros. Cada evaluación \(P_G(q)\) se contrasta
con el conteo bruto de coloraciones propias en \(\{0,\dots,q-1\}^V\), y el
número cromático \(\chi(G)\) se calcula por dos vías: el menor \(q\ge1\)
con \(P_G(q)>0\) y la fuerza bruta.

| Grafo | \(P_G(q)\) | \(P(2)\) | \(P(3)\) | \(P(4)\) | \(P(5)\) | \(\chi(G)\) |
|---|---|---|---|---|---|---|
| \(K_4\) | \(q^4-6q^3+11q^2-6q\) | 0 | 0 | 24 | 120 | 4 |
| \(C_3\) | \(q^3-3q^2+2q\) | 0 | 6 | 24 | 60 | 3 |
| \(B_3\) | \(q^2-q\) | 2 | 6 | 12 | 20 | 2 |
| \(K_{1,3}\) | \(q^4-3q^3+3q^2-q\) | 2 | 24 | 108 | 320 | 2 |
| \(C_4\) | \(q^4-4q^3+6q^2-3q\) | 2 | 18 | 84 | 260 | 2 |
| \(W\) | \(q^4-5q^3+8q^2-4q\) | 0 | 6 | 48 | 180 | 3 |
| \(P\) | \(q^6-7q^5+19q^4-25q^3+16q^2-4q\) | 0 | 24 | 432 | 2880 | 3 |

La dualidad planar de Tutte transporta coloraciones propias a flujos del
dual:

\[
P_G(q)=q\cdot F_{G^*}(q).
\]

Se certifica coeficiente a coeficiente sobre los pares construidos con
sistemas de rotación:

| Grafo | \(P_G(q)\) | \(q\cdot F_{G^*}(q)\) | Identidad |
|---|---|---|---|
| \(K_4\) | \(q^4-6q^3+11q^2-6q\) | \(q^4-6q^3+11q^2-6q\) | sí |
| \(C_3\) | \(q^3-3q^2+2q\) | \(q^3-3q^2+2q\) | sí |
| \(K_{1,3}\) | \(q^4-3q^3+3q^2-q\) | \(q^4-3q^3+3q^2-q\) | sí |
| \(C_4\) | \(q^4-4q^3+6q^2-3q\) | \(q^4-4q^3+6q^2-3q\) | sí |
| \(W\) | \(q^4-5q^3+8q^2-4q\) | \(q^4-5q^3+8q^2-4q\) | sí |

En particular \(P_{K_4}(5)=120=5\cdot F_{K_4}(5)=5\cdot24\).

## Coloración propia en R1CS `v2.1.0`: H_ZK_42

`construir_tutte_coloracion_r1cs_bn254(blindada)` usa once cables
`one, c0..c3, d01..d23` sobre \(K_4\) en \(\mathbb F_p\) de BN254. La
variante sellada impone las seis restricciones cuadráticas de Bézout
\((c_u-c_v)\cdot d_{uv}=\texttt{one}\), una por arista: 6 restricciones. La
coloración \((0,1,2,3)\) con \(d_{uv}=(c_u-c_v)^{-1}\) es propia y clasifica
`coloracion_propia_valida` con `RC 0`. En \(q=5\) hay \(P_{K_4}(5)=120\)
coloraciones propias; sobre el cuerpo del circuito el conteo exacto es
\(p(p-1)(p-2)(p-3)\).

La variante sub-restringida omite los inversos y conserva una única
restricción trivial de dominio. Entonces el testigo monocromático
\((1,1,1,1)\) satisface el `.r1cs` con cero fallos y colapsa las seis
aristas. El auditor sintetiza ese testigo, lo serializa y lo reparsea: la
variante forjable clasifica `vulnerable_coloracion_monocromatica` y
devuelve `RC 2`.

| Variante | Cables | Restricciones | Bézout | Monocromáticas | Forja | Clasificación | RC |
|---|---|---|---|---|---|---|---|
| `tutte_coloracion_sellada_bn254` | 11 | 6 | sí | 0 | no | `coloracion_propia_valida` | 0 |
| `tutte_coloracion_forjable_bn254` | 5 | 1 | no | 0 | sí | `vulnerable_coloracion_monocromatica` | 2 |

```sh
python3 -B auditoria_fp.py --auditar-tutte-coloracion-r1cs color.r1cs \
    --sym color.sym --wtns color.wtns [--json]
```

Devuelve `RC 0` para una coloración propia con Bézout sellado, `RC 2` para
una coloración monocromática forjada y `RC 1` si un artefacto es inválido.

## Fiabilidad de todas las terminales `v2.2.0`: H_ZK_44

La probabilidad de que un grafo conexo con aristas independientes de
probabilidad \(p\) quede completamente conexo es el polinomio de fiabilidad
de todas las terminales

\[
R_G(p)=\sum_{\substack{A\subseteq E\\ A\ \text{conexo}}}p^{|A|}(1-p)^{|E|-|A|}
      =p^{|V|-1}\sum_j t_j\,(1-p)^{|E|-|V|+1-j},
\]

donde \(t_j=\sum_i T_G[i,j]\) son las columnas del polinomio de Tutte. El
auditor calcula \(R_G\) por dos vías independientes —fuerza bruta sobre los
\(2^{|E|}\) subconjuntos y la identidad de Tutte— y exige que coincidan.
Además comprueba \(R_G(1/2)=T_G(1,2)/2^{|E|}\), \(R_G(0)=0\), \(R_G(1)=1\)
y monotonía estricta en \(p=1/4,1/2,3/4\).

| Grafo | \(R_G(p)\) | \(R(1/4)\) | \(R(1/2)\) | \(R(3/4)\) | Monótona |
|---|---|---|---|---|---|
| \(K_4\) | \(16p^3-33p^4+24p^5-6p^6\) | 293/2048 | 19/32 | 1917/2048 | sí |
| \(C_3\) | \(3p^2-2p^3\) | 5/32 | 1/2 | 27/32 | sí |
| \(C_4\) | \(4p^3-3p^4\) | 13/256 | 5/16 | 189/256 | sí |
| \(K_{1,3}\) | \(p^3\) | 1/64 | 1/8 | 27/64 | sí |
| \(W\) | \(8p^3-11p^4+4p^5\) | 11/128 | 7/16 | 27/32 | sí |
| \(P\) | \(9p^5-12p^6+4p^7\) | 25/4096 | 1/8 | 2187/4096 | sí |

En \(K_4\), \(T_{K_4}(1,2)=38\) subgrafos conexos sobre \(2^6=64\), de modo
que \(R_{K_4}(1/2)=19/32\): a probabilidad \(1/2\) por arista, algo más de la
mitad de los estados deja las cuatro terminales comunicadas.

## Conectividad de todas las terminales en R1CS `v2.2.0`: H_ZK_45

El módulo de conectividad usa trece cables
`one, s01..s23, f01..f23` sobre \(K_4\). Las variables \(s_e\) seleccionan
aristas y los flujos \(f_e\) certifican que la selección une las cuatro
terminales. El modelo sellado impone:

* seis restricciones booleanas \(s_e(s_e-1)=0\);
* cuatro balances \(\sum_{e\ni v}\pm f_e=\text{suministro}_v\), con
  \((+3,-1,-1,-1)\): el vértice \(0\) inyecta tres unidades y cada otro
  extrae una;
* seis sellos de activación \((1-s_e)f_e=0\), que prohíben el flujo fantasma
  por aristas no elegidas.

El testigo de la estrella \(s=f=(1,1,1,0,0,0)\) satisface las 16
restricciones y certifica `conectividad_certificada` con `RC 0`. Sin los
sellos de activación quedan 10 restricciones: el subgrafo vacío \(s=0\) con
el flujo fantasma \(f=(1,1,1,0,0,0)\) satisface el `.r1cs` y deja cuatro
componentes, de modo que la variante forjable clasifica
`vulnerable_conectividad_forjada` con `RC 2`.

| Variante | Cables | Restricciones | Activación | Componentes | Forja | Clasificación | RC |
|---|---|---|---|---|---|---|---|
| `tutte_conectividad_sellada_bn254` | 13 | 16 | sí | 1 | no | `conectividad_certificada` | 0 |
| `tutte_conectividad_forjable_bn254` | 13 | 10 | no | 1 | sí | `vulnerable_conectividad_forjada` | 2 |

La columna de componentes mide el testigo original, que sigue siendo la
estrella; el testigo forjado \(s=0\) deja cuatro componentes y el recibo
guarda sus residuos en `residuos_forjado`.

```sh
python3 -B auditoria_fp.py --auditar-tutte-conectividad-r1cs con.r1cs \
    --sym con.sym --wtns con.wtns [--json]
```

Devuelve `RC 0` para una conectividad con activación sellada, `RC 2` para un
subgrafo vacío con flujo fantasma y `RC 1` si un artefacto es inválido.

## Flujos sin ceros `v2.3.0`: H_ZK_47

El polinomio de flujos sin ceros cuenta las orientaciones de \(G\) que no
anulan ninguna arista y que conservan el flujo en cada vértice. Por la
dualidad de Whitney se obtiene de \(T_G\):

\[
F_G(k)=\sum_{A\subseteq E}(-1)^{|E|-|V|+1}T_G(0,1-k)
      =(-1)^{|E|-|V|+1}T_G(0,1-k).
\]

El auditor cuenta a mano los flujos en \((\mathbb Z_k\setminus\{0\})^{|E|}\)
que satisfacen \(Bf\equiv0\pmod k\) para \(k\in\{2,3,4,5\}\) y exige que
coincidan con la evaluación de Tutte y con el polinomio serializado. En
\(K_4\), \(F_{K_4}(k)=(k-1)(k-2)(k-3)\) se anula en \(k=2,3\) y vale \(6\) y
\(24\) en \(k=4,5\); la dualidad cromática da \(P_{K_4}(k)=k\,F_{K_4}(k)\).

| Grafo | \(F_G(k)\) | \(F(2)\) | \(F(3)\) | \(F(4)\) | \(F(5)\) |
|---|---|---|---|---|---|
| \(K_4\) | \(k^3-6k^2+11k-6\) | 0 | 0 | 6 | 24 |
| \(C_3\) | \(k-1\) | 1 | 2 | 3 | 4 |
| \(C_4\) | \(k-1\) | 1 | 2 | 3 | 4 |
| \(K_{1,3}\) | \(0\) | 0 | 0 | 0 | 0 |
| \(W\) | \(k^2-3k+2\) | 0 | 2 | 6 | 12 |
| \(P\) | \(0\) | 0 | 0 | 0 | 0 |

## Flujo sin ceros en R1CS `v2.3.0`: H_ZK_48

El módulo de flujo mod 4 usa veintinueve cables
`one, f00..f51, qp00..qp31, qm00..qm31` sobre \(K_4\). Cada flujo se
descompone en dos bits \(f_e=f_{e,0}+2f_{e,1}\), y los ocho bits \(q_{v,\pm}\)
representan el cociente entero de cada balance. El modelo sellado impone:

* veintiocho restricciones booleanas \(b(b-1)=0\) sobre todos los bits;
* cuatro balances \(Bf=4(q_{v,+}-q_{v,-})\), es decir, KCL módulo \(4\);
* seis sellos de no cero \((1-f_{e,0})(1-f_{e,1})=0\) por arista.

El testigo \(f=(1,2,1,3,2,1)\) con \(q=(1,1,-1,-1)\) satisface las 38
restricciones, cierra las cuatro KCL módulo 4 y certifica
`flujo_mod4_sin_ceros_certificado` con `RC 0`. Sin los seis sellos quedan 32
restricciones: el flujo nulo \(f=0\) satisface el `.r1cs` con seis ceros y
clasifica `vulnerable_flujo_mod4_con_ceros` con `RC 2`.

| Variante | Cables | Restricciones | Sellos | Flujo | Clasificación | RC |
|---|---|---|---|---|---|---|
| `tutte_flujo_sin_ceros_sellada_bn254` | 29 | 38 | sí | (1, 2, 1, 3, 2, 1) | `flujo_mod4_sin_ceros_certificado` | 0 |
| `tutte_flujo_sin_ceros_forjable_bn254` | 29 | 32 | no | (1, 2, 1, 3, 2, 1) | `vulnerable_flujo_mod4_con_ceros` | 2 |

```sh
python3 -B auditoria_fp.py --auditar-tutte-flujo-sin-ceros-r1cs flujo.r1cs \
    --sym flujo.sym --wtns flujo.wtns [--json]
```

Devuelve `RC 0` para un flujo sin ceros sellado, `RC 2` para el flujo nulo
forjado y `RC 1` si un artefacto es inválido.

## Kit portátil de auditoría `v2.3.0`: H_ZK_49

`--exportar-kit-auditoria --salida-dir DIR` escribe un directorio
autocontenido y determinista con `verificar_kit.py`, los dieciocho ficheros
`.r1cs`/`.sym`/`.wtns` de las seis fixtures de H_ZK_48, H_ZK_51 y H_ZK_54
(sellada y forjable de cada familia), `reporte.json`, `reporte.sarif` v2.1.0,
`lote.json`, `lote.sarif` y `SHA256SUMS`. El verificador autónomo no importa
`auditoria_fp`: ancla `SHA256SUMS` contra el hash embebido, comprueba cada
fichero y valida la estructura del reporte, del SARIF y del lote.

```sh
python3 -B auditoria_fp.py --exportar-kit-auditoria --salida-dir kit
python3 -B auditoria_fp.py --verificar-kit-auditoria --dir kit
```

Dos exportaciones seguidas son idénticas (`diff -r` vacío) y cualquier
mutación de un byte en una fixture, el reporte, el SARIF o `SHA256SUMS`
devuelve `RC 1`; esto incluye `lote.json` y `lote.sarif`.

## Partición de Potts y Fortuin–Kasteleyn `v2.4.0`: H_ZK_50

La partición de Potts/Fortuin–Kasteleyn pesa cada subconjunto de aristas por
el número de componentes que deja y por su tamaño. Su identidad con el
polinomio de Tutte es

\[
Z_G(q,v)=\sum_{A\subseteq E}q^{c(A)}v^{|A|}
      =q^{c(G)}v^{|V|-c(G)}T_G(1+q/v,1+v).
\]

El auditor calcula \(Z_G\) por dos vías independientes: enumera los
\(2^{|E|}\) subconjuntos y suma \(q^{c(A)}v^{|A|}\), y sustituye
polinómicamente en Tutte; exige cero discrepancias y certifica en
\(K_4,C_3,C_4,K_{1,3},W,P\):

* \(Z_G(1,1)=2^{|E|}\) (64, 8, 16, 8, 32 y 128);
* \(Z_G(k,-1)=P_G(k)\) para \(k\in\{2,3,4\}\), con \(P_G\) el polinomio
  cromático;
* las evaluaciones de Ising \(Z_G(2,1)\) y \(Z_G(2,2)\).

| Grafo | \(Z_G(q,v)\) | \(Z(1,1)\) | \(Z(2,-1)\) | \(Z(3,-1)\) | \(Z(4,-1)\) | \(Z(2,1)\) | \(Z(2,2)\) |
|---|---|---|---|---|---|---|---|
| \(K_4\) | \(16qv^3 + 15qv^4 + 6qv^5 + qv^6 + 15q^2v^2 + 4q^2v^3 + 6q^3v + q^4\) | 64 | 0 | 0 | 24 | 216 | 1728 |
| \(C_3\) | \(3qv^2 + qv^3 + 3q^2v + q^3\) | 8 | 0 | 6 | 24 | 28 | 72 |
| \(C_4\) | \(4qv^3 + qv^4 + 6q^2v^2 + 4q^3v + q^4\) | 16 | 2 | 18 | 84 | 82 | 272 |
| \(K_{1,3}\) | \(qv^3 + 3q^2v^2 + 3q^3v + q^4\) | 8 | 2 | 24 | 108 | 54 | 128 |
| \(W\) | \(8qv^3 + 5qv^4 + qv^5 + 10q^2v^2 + 2q^2v^3 + 5q^3v + q^4\) | 32 | 0 | 6 | 48 | 132 | 672 |
| \(P\) | \(9qv^5 + 6qv^6 + qv^7 + 27q^2v^4 + 12q^2v^5 + q^2v^6 + 33q^3v^3 + 8q^3v^4 + 21q^4v^2 + 2q^4v^3 + 7q^5v + q^6\) | 128 | 0 | 24 | 432 | 1176 | 10368 |

El coeficiente de \(q^1\) enumera los subgrafos conexos por aristas: en
\(K_4\) vale \(16v^3+15v^4+6v^5+v^6\), es decir, 38 subgrafos conexos, y
la fiabilidad de todas las terminales en el punto medio es
\(R_{K_4}(1/2)=19/32\). El auditor recomputa además
\(T_{K_4}(2,0)=24\), el número de orientaciones acíclicas que usa H_ZK_51.

## Orientaciones acíclicas de \(K_4\) en R1CS `v2.4.0`: H_ZK_51

El módulo usa veintisiete cables `one, o0..o5, u00..u31, d00..d51`. Cada
arista ordenada \((v,w)\) lleva un bit de orientación \(o_e\), y cada
vértice un potencial \(u_v=u_{v,0}+2u_{v,1}\in\{0,1,2,3\}\). El modelo
sellado impone:

* catorce restricciones booleanas sobre \(o_e\) y \(u_{v,b}\);
* seis monotonías
  \((2o_e-1)(u_{w_e}-u_{v_e})-1=d_{e,0}+2d_{e,1}\);
* doce sellos booleanos \(d_{e,b}(d_{e,b}-1)=0\) sobre las holguras.

El testigo \(o=(1,1,1,1,1,1)\), \(u=(0,1,2,3)\) y holguras
\((0,1,2,0,1,0)\) satisface las 32 restricciones y certifica
`dag_aciclico_certificado` con `RC 0`. Sin los doce sellos quedan 20
restricciones: el ciclo \(0\to1\to2\to0\), con
\(o=(1,0,1,1,1,1)\), \(u=(0,0,0,0)\) y las seis holguras
\(d_{e,0}=p-1,d_{e,1}=0\), satisface el `.r1cs` y clasifica
`vulnerable_dag_con_ciclo` con `RC 2`. El auditor cuenta las orientaciones
acíclicas por fuerza bruta (24) y las contrasta con \(T_{K_4}(2,0)=24\).

| Variante | Cables | Restricciones | Sellos | Orientación | Potenciales | Acíclicas | Clasificación | RC |
|---|---|---|---|---|---|---|---|---|
| `tutte_dag_aciclico_sellada_bn254` | 27 | 32 | sí | (1, 1, 1, 1, 1, 1) | (0, 1, 2, 3) | 24 | `dag_aciclico_certificado` | 0 |
| `tutte_dag_aciclico_forjable_bn254` | 27 | 20 | no | (1, 1, 1, 1, 1, 1) | (0, 1, 2, 3) | 24 | `vulnerable_dag_con_ciclo` | 2 |

```sh
python3 -B auditoria_fp.py --auditar-tutte-dag-aciclico-r1cs dag.r1cs \
    --sym dag.sym --wtns dag.wtns [--json]
```

Devuelve `RC 0` para un DAG certificado, `RC 2` para el ciclo forjado y
`RC 1` si un artefacto es inválido.

## Auditoría por lotes `v2.4.0`: H_ZK_52

`--auditar-lote-r1cs CARPETA` recorre deterministamente los tallos
`.r1cs`/`.sym`/`.wtns` de un directorio, detecta la familia por los nombres
del `.sym`, clasifica cada caso con `RC 0` (certificado), `RC 1` (entrada
inválida o incompleta) o `RC 2` (vulnerable) y escribe `lote.json` y
`lote.sarif` v2.1.0 con rutas relativas. El código global es `0` si todo
certifica, `2` si hay algún vulnerable y ningún inválido, y `1` en caso
contrario.

```sh
python3 -B auditoria_fp.py --auditar-lote-r1cs fixtures --salida-dir informe
```

El kit de H_ZK_49 incluye ya `lote.json` y `lote.sarif` generados sobre sus
seis fixtures (flujo, DAG y bipolar, sellada y forjable de cada familia), de
modo que el verificador autónomo comprueba también el resumen consolidado.
Cada entrada etiqueta además su `familia_falla`: `ninguna` para un
certificado, `flujo_cero`, `ciclo_dirigido`, `sumidero_muerto`,
`holgura_negativa`, `ancla_ausente` o `testigo_no_bipolar` para un
vulnerable.

## Invariante β de Crapo y orientaciones bipolares `v2.5.0`: H_ZK_53

Una orientación de \(G\) es bipolar con fuente \(s\) y sumidero \(t\) si es
acíclica, tiene una única fuente \(s\) y un único sumidero \(t\). El teorema
de Greene–Zaslavsky identifica su número, con los extremos fijos, con el
coeficiente de Crapo

\[
\beta(G)=[x^1y^0]\,T_G(x,y)=[x^0y^1]\,T_G(x,y).
\]

El auditor enumera las \(2^{|E|}\) orientaciones de cada grafo canónico,
filtra las acíclicas con fuente y sumidero únicos y agrega el conteo por
pareja ordenada. Contrasta las orientaciones con fuente única por vértice con
\(T(1,0)\), el coeficiente \([x^0y^1]T\) con \(\beta(G)\) y comprueba que
\(\beta(G)=0\) si y solo si \(G\) tiene un puente.

| Grafo | \(\beta(G)\) | \(T(1,0)\) | \(T(2,0)\) | Bipolares | Puentes |
|---|---|---|---|---|---|
| \(K_4\) | 2 | 6 | 24 | 24 | 0 |
| \(C_3\) | 1 | 2 | 6 | 6 | 0 |
| \(C_4\) | 1 | 3 | 14 | 12 | 0 |
| \(K_{1,3}\) | 0 | 1 | 8 | 0 | 3 |
| \(W\) | 1 | 4 | 18 | 14 | 0 |
| \(P\) | 0 | 4 | 72 | 8 | 1 |

En \(K_4\), \(C_3\) y \(C_4\) toda pareja ordenada admite exactamente
\(\beta(G)\) orientaciones bipolares: 2, 1 y 1 respectivamente. En el puente
de Wheatstone las parejas
adyacentes admiten una y la pareja no adyacente \((0,3)\) admite dos; en la
pata solo las parejas que cruzan el puente,
\((0,4),(0,5),(1,4),(1,5)\) y sus reversos, admiten una. En la estrella
\(K_{1,3}\) no hay ninguna: sus tres aristas son puentes. Cada uno de los
cuatro vértices de \(K_4\) es fuente única de seis orientaciones, igual que
\(T(1,0)\).

## Circuito bipolar de \(K_4\) en R1CS `v2.5.0`: H_ZK_54

El módulo usa treinta y un cables `one, o0..o5, u00..u31, d00..d51,
c1s, c1t, c2s, c2t`. Las catorce booleanas sobre \(o_e\) y \(u_{v,b}\), las
seis monotonías y los doce sellos sobre \(d_{e,b}\) son los mismos que en
H_ZK_51; la diferencia es el ancla \(u_0=0\) y cuatro compuertas de
no-bloqueo que impiden que \(v_1\) y \(v_2\) sean fuente o sumidero:

\[
(1-o_0)o_3o_4=0,\quad o_0(1-o_3)(1-o_4)=0,\quad
(1-o_1)(1-o_3)o_5=0,\quad o_1o_3(1-o_5)=0.
\]

Cada compuerta se codifica con un auxiliar de producto \(t=ab\) y una fila
\(tc=0\), de modo que el modelo sellado suma ocho restricciones y pasa de 34
a 42. El testigo \(o=(1,1,1,1,1,1)\), \(u=(0,1,2,3)\) con holguras
\((0,1,2,0,1,0)\) certifica `bipolar_certificado` con `RC 0`; las compuertas
no excluyen ninguna de las dos orientaciones bipolares \((0,3)\) que predice
\(\beta(K_4)=2\).

La variante sub-restringida omite las compuertas y conserva los treinta y
cuatro cables y restricciones restantes. El sumidero muerto
\(o=(1,1,1,1,1,0)\), \(u=(0,1,3,2)\) con holguras \((0,2,1,1,0,0)\) satisface
el `.r1cs`, deja la fuente \(0\) y el sumidero \(2\), se serializa y se
reparsea, y clasifica `vulnerable_bipolar_sin_bloqueo` con `RC 2`.

| Variante | Cables | Restricciones | Sellos \(d\) | Ancla \(u_0=0\) | Compuertas | Orientación | Potenciales | Fuente→Sumidero | Clasificación | RC |
|---|---|---|---|---|---|---|---|---|---|---|
| `tutte_bipolar_sellada_bn254` | 31 | 42 | sí | sí | sí | (1, 1, 1, 1, 1, 1) | (0, 1, 2, 3) | 0→3 | `bipolar_certificado` | 0 |
| `tutte_bipolar_forjable_bn254` | 31 | 34 | sí | sí | no | (1, 1, 1, 1, 1, 0) | (0, 1, 3, 2) | 0→2 | `vulnerable_bipolar_sin_bloqueo` | 2 |

```sh
python3 -B auditoria_fp.py --auditar-tutte-bipolar-r1cs bipolar.r1cs \
    --sym bipolar.sym --wtns bipolar.wtns [--json]
```

Devuelve `RC 0` para el modelo bipolar certificado, `RC 2` para el sumidero
muerto y `RC 1` si un artefacto es inválido.

## Derivada cromática del invariante β `v2.6.0`: H_ZK_56

El recibo anterior certifica \(\beta(G)\) como coeficiente de Tutte; aquí se
recomputa por una vía independiente. Si \(P_G(\lambda)\) es el polinomio
cromático, la identidad de Greene–Zaslavsky puede escribirse como

\[
\beta(G)=(-1)^{|V|-2}\,\frac{\mathrm d}{\mathrm d\lambda}
\left(\frac{P_G(\lambda)}{\lambda}\right)_{\lambda=1}.
\]

El auditor calcula \(P_G\) por contracción–deleción exacta sobre
\(\mathbb Z\), reduce \(P_G/\lambda\), deriva término a término y multiplica
por el signo \((-1)^{|V|-2}\). Después contrasta el resultado con el
coeficiente de Tutte, enumera las aristas ordinarias para certificar
\(\beta(G)=\beta(G\setminus e)+\beta(G/e)\), construye el dual plano y exige
\(\beta(G)=\beta(G^*)\), comprueba la cota \(T_G(2,0)\ge|V|\beta(G)\) y
decide la 2-conexión por puentes.

| Grafo | \(\beta(G)\) | Derivada cromática \(P_G'/\lambda\) en 1 | Signo \((-1)^{|V|-2}\) | Aristas ordinarias | Caras del dual | \(\beta(G^*)\) | \(T_G(2,0)\) | Cota \(|V|\beta(G)\) | 2-conexo |
|---|---|---|---|---|---|---|---|---|---|
| \(K_4\) | 2 | 2 | 1 | 6 | 4 | 2 | 24 | 8 | sí |
| \(C_3\) | 1 | -1 | -1 | 3 | 2 | 1 | 6 | 3 | sí |
| \(C_4\) | 1 | 1 | 1 | 4 | 2 | 1 | 14 | 4 | sí |
| \(K_{1,3}\) | 0 | 0 | 1 | 0 | 1 | 0 | 8 | 0 | no |
| \(W\) | 1 | 1 | 1 | 5 | 3 | 1 | 18 | 4 | sí |
| \(P\) | 0 | 0 | 1 | 6 | 3 | 0 | 72 | 0 | no |

Los polinomios cromáticos que alimentan la derivada son:

| Grafo | Coeficientes de \(P_G(\lambda)\) |
|---|---|
| \(K_4\) | \(-6, 11, -6, 1\) |
| \(C_3\) | \(2, -3, 1\) |
| \(C_4\) | \(-3, 6, -4, 1\) |
| \(K_{1,3}\) | \(-1, 3, -3, 1\) |
| \(W\) | \(-4, 8, -5, 1\) |
| \(P\) | \(-4, 16, -25, 19, -7, 1\) |

El coeficiente principal es siempre \(1\) y los exponentes recorren
\(1,\dots,|V|\). En \(C_3\) la derivada reducida vale \(-1\) y el signo
\((-1)^{1}\) la convierte en \(\beta=1\); en \(K_{1,3}\) la derivada se anula,
de modo que \(\beta=0\) coincide con la presencia de puentes. La dualidad
plana usa las rotaciones de \(K_4\), \(C_3\), \(C_4\), \(K_{1,3}\) y \(W\), y
un dual explícito para \(P\); en los seis casos \(\beta(G^*)=\beta(G)\).

## Fijación de calibre y maleabilidad Z₂ `v2.6.0`: H_ZK_57

El circuito bipolar de \(K_4\) admite dos orientaciones \((0,3)\), que es
exactamente \(\beta(K_4)=2\). Para fijar una sola se añaden dos bits de
calibre \(\delta_0,\delta_1\) y la fila lineal

\[
u_2-u_1=1+\delta_0+2\delta_1
\]

junto con las dos filas booleanas de \(\delta\). El modelo sellado conserva
los treinta y un cables del circuito bipolar, añade \(\delta_0,\delta_1\)
hasta treinta y tres y pasa de cuarenta y dos a cuarenta y cinco
restricciones. Solo sobrevive la orientación canónica
\(o=(1,1,1,1,1,1)\), \(u=(0,1,2,3)\).

La variante maleable omite las tres filas de calibre y conserva treinta y
tres cables y cuarenta y dos restricciones: el testigo permutado
\(o'=(1,1,1,0,1,1)\), \(u'=(0,2,1,3)\) con holguras \((1,0,2,0,0,1)\)
también satisface el `.r1cs`. El auditor enumera los modelos bipolares
compatibles y compara su número con el esperado.

| Caso | Cables | Restricciones | Modelos | Calibre R1CS presente | RC | Clasificación |
|---|---|---|---|---|---|---|
| `tutte_calibre_sellada_bn254` | 33 | 45 | 1 | sí | 0 | `calibre_certificado` |
| `tutte_calibre_maleable_bn254` | 33 | 42 | 2 | no | 2 | `vulnerable_calibre_maleable` |

```sh
python3 -B auditoria_fp.py --auditar-tutte-calibre-r1cs calibre.r1cs \
    --sym calibre.sym --wtns calibre.wtns [--json]
```

Devuelve `RC 0` con un único modelo, `RC 2` cuando el testigo permutado
sobrevive y `RC 1` si el `.r1cs`, el `.sym` o el `.wtns` son inválidos.

## Perfil estructural del kit B2B `v2.6.0`: H_ZK_58

El kit portátil incorpora ahora una familia `calibre` con sus dos fixtures y
publica en `reporte.json`, `reporte.sarif`, `lote.json` y `lote.sarif` un
perfil estructural determinista por fixture: número de cables, número de
restricciones y el primer número de Betti \(\beta_1\) del grafo bipartito
cable–restricción, calculado como \(|E|-|V|+c\) sobre sus componentes.

| Fixture | Familia | Cables | Restricciones | Perfil estructural β₁ | Familia de falla | RC |
|---|---|---|---|---|---|---|
| `tutte_flujo_sin_ceros_sellada_bn254` | flujo | 29 | 38 | 52 | `ninguna` | 0 |
| `tutte_flujo_sin_ceros_forjable_bn254` | flujo | 29 | 32 | 40 | `flujo_cero` | 2 |
| `tutte_dag_aciclico_sellada_bn254` | dag | 27 | 32 | 42 | `ninguna` | 0 |
| `tutte_dag_aciclico_forjable_bn254` | dag | 27 | 20 | 30 | `ciclo_dirigido` | 2 |
| `tutte_bipolar_sellada_bn254` | bipolar | 31 | 42 | 57 | `ninguna` | 0 |
| `tutte_bipolar_forjable_bn254` | bipolar | 31 | 34 | 44 | `sumidero_muerto` | 2 |
| `tutte_calibre_sellada_bn254` | calibre | 33 | 45 | 63 | `ninguna` | 0 |
| `tutte_calibre_maleable_bn254` | calibre | 33 | 42 | 57 | `maleabilidad_calibre_z2` | 2 |
| `tutte_flujo_v4_blindado_bn254` | flujo_v4 | 21 | 34 | 44 | `ninguna` | 0 |
| `tutte_flujo_v4_cero_permitido_bn254` | flujo_v4 | 21 | 33 | 42 | `omision_nowhere_zero` | 2 |

La exportación es doblemente determinista: dos exportaciones consecutivas
producen árboles idénticos (`diff -r` sin salida). El verificador autónomo
del kit comprueba `SHA256SUMS`, el ancla embebida y, celda por celda, que
cada `perfil_estructural` coincide con el que se recalcula desde el `.r1cs`.
Un cambio de un solo byte en cualquier fixture o en el perfil devuelve
`RC 1`.

## Flujo nulo en ningún lugar y dualidad cromática `v2.7.0`: H_ZK_59

El polinomio de flujos sin ceros de un grafo \(G\) es

\[
F_G(\lambda)=(-1)^{|E|-|V|+c(G)}\,T_G(0,1-\lambda),
\]

donde \(T_G\) es el polinomio de Tutte. Para \(k\) entero, \(F_G(k)\)
cuenta los flujos de Kirchhoff \(Bf=0\) con \(f_e\in\mathbb Z_k\setminus\{0\}\).
El auditor evalúa el polinomio y, por separado, enumera
\((\mathbb Z_k\setminus\{0\})^{|E|}\) para \(k=2,3,4,5\); exige cero
discrepancias y certifica la dualidad plana \(F_G(\lambda)=P_{G^*}(\lambda)/\lambda\)
coeficiente a coeficiente, con el dual explícito de la pata.

| Grafo | Coeficientes de \(F_G\) | \(F_G(2)\) | \(F_G(3)\) | \(F_G(4)\) | \(F_G(5)\) | \(\beta(G)\) | Puentes |
|---|---|---|---|---|---|---|---|
| \(K_4\) | -6, 11, -6, 1 | 0 | 0 | 6 | 24 | 2 | 0 |
| \(C_3\) | -1, 1 | 1 | 2 | 3 | 4 | 1 | 0 |
| \(C_4\) | -1, 1 | 1 | 2 | 3 | 4 | 1 | 0 |
| \(K_{1,3}\) | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| \(W\) | 2, -3, 1 | 0 | 2 | 6 | 12 | 1 | 0 |
| \(P\) | 0 | 0 | 0 | 0 | 0 | 0 | 1 |

La derivada en \(\lambda=1\) recupera el invariante de Crapo para grafos
conexos sin puentes con \(|E|\ge2\):

\[
\beta(G)=(-1)^{|E|-|V|}\,F'_G(1).
\]

El exponente no incluye \(c(G)\), de modo que la identidad solo se aplica
tras comprobar que el grafo es conexo y sin puentes. Los coeficientes cero
de \(K_{1,3}\) y de la pata reflejan que todo flujo de un grafo con puentes
anula alguna arista.

| Grafo | Caras del dual | Coeficientes de \(P_{G*}/\lambda\) | Coeficientes de \(F_G\) | Dualidad |
|---|---|---|---|---|
| \(K_4\) | 4 | -6, 11, -6, 1 | -6, 11, -6, 1 | sí |
| \(C_3\) | 2 | -1, 1 | -1, 1 | sí |
| \(C_4\) | 2 | -1, 1 | -1, 1 | sí |
| \(K_{1,3}\) | 1 | 0 | 0 | sí |
| \(W\) | 3 | 2, -3, 1 | 2, -3, 1 | sí |
| \(P\) | 3 | 0 | 0 | sí |

## Flujo sobre \(V_4\) en R1CS binario `v2.7.0`: H_ZK_60

El grupo de Klein \(V_4=\mathbb Z_2\times\mathbb Z_2\) se codifica con dos
bits de flujo \((x_e,y_e)\) por arista de \(K_4\) y dos bits de acarreo de
paridad \((c_{v,x},c_{v,y})\) por vértice. Sobre \(\mathbb F_p\) de BN254
se imponen doce restricciones booleanas para los bits de flujo, ocho para
los acarreos, ocho igualdades lineales de conservación

\[
\sum_{e\ni v}x_e-2c_{v,x}=0,\qquad
\sum_{e\ni v}y_e-2c_{v,y}=0,
\]

y, en la variante blindada, seis compuertas de no cero

\[
x_e\,y_e=x_e+y_e-1
\]

que excluyen el par \((0,0)\). El modelo sellado tiene \(21\) cables,
\(34\) restricciones y exactamente \(6=F_{K_4}(4)\) modelos. La variante
sin la compuerta de \(e_5=(2,3)\) conserva \(33\) restricciones y admite
\(12\) modelos: los seis anteriores más otros seis con \(e_5=(0,0)\). El
conteo \(12\) se obtiene por enumeración exhaustiva de \(V_4^6\); no se
fuerza el valor \(9\) de la especificación inicial.

| Caso | Cables | Restricciones | Modelos | Compuertas no cero | Rango jacobiano | Grados de libertad | RC | Clasificación |
|---|---|---|---|---|---|---|---|---|
| `tutte_flujo_v4_blindado_bn254` | 21 | 34 | 6 | sí | 20 | 0 | 0 | `flujo_v4_sin_ceros_certificado` |
| `tutte_flujo_v4_cero_permitido_bn254` | 21 | 33 | 12 | no | 20 | 0 | 2 | `vulnerable_flujo_v4_cero_permitido` |

```sh
python3 -B auditoria_fp.py --auditar-tutte-flujo-v4-r1cs flujo_v4.r1cs \
    --sym flujo_v4.sym --wtns flujo_v4.wtns [--json]
```

Devuelve `RC 0` con las seis compuertas, `RC 2` cuando el flujo con
\(e_5=(0,0)\) satisface las restricciones restantes y `RC 1` si un
artefacto es inválido.

## Rango jacobiano exacto y grados de libertad locales `v2.7.0`: H_ZK_61

En el testigo \(w\) de un R1CS \((A,B,C)\), la fila \(i\) de la jacobiana
sobre \(\mathbb F_p\) es

\[
J_i(w)=A_{i,\cdot}(Bw)_i+B_{i,\cdot}(Aw)_i-C_{i,\cdot}.
\]

El auditor forma la matriz densa, excluye el cable constante `one` y
calcula su rango por eliminación modular exacta. Los grados de libertad
locales se publican como

\[
\mathrm{dof}(w)=(n_{\text{wires}}-1)-\operatorname{rank}_{\mathbb F_p}J(w).
\]

Un `dof` positivo indica una dirección tangente abierta de testigos; un
`dof` nulo con varios modelos aislados, como el flujo \(V_4\) con la
compuerta omitida, es multiplicidad discreta y no una familia continua.

| Fixture | Cables | Rango jacobiano F_p | Grados de libertad | Familia de falla |
|---|---|---|---|---|
| `tutte_flujo_sin_ceros_sellada_bn254` | 29 | 28 | 0 | `ninguna` |
| `tutte_flujo_sin_ceros_forjable_bn254` | 29 | 28 | 0 | `flujo_cero` |
| `tutte_dag_aciclico_sellada_bn254` | 27 | 26 | 0 | `ninguna` |
| `tutte_dag_aciclico_forjable_bn254` | 27 | 20 | 6 | `ciclo_dirigido` |
| `tutte_bipolar_sellada_bn254` | 31 | 30 | 0 | `ninguna` |
| `tutte_bipolar_forjable_bn254` | 31 | 26 | 4 | `sumidero_muerto` |
| `tutte_calibre_sellada_bn254` | 33 | 32 | 0 | `ninguna` |
| `tutte_calibre_maleable_bn254` | 33 | 30 | 2 | `maleabilidad_calibre_z2` |
| `tutte_flujo_v4_blindado_bn254` | 21 | 20 | 0 | `ninguna` |
| `tutte_flujo_v4_cero_permitido_bn254` | 21 | 20 | 0 | `omision_nowhere_zero` |

El kit B2B pasa a diez fixtures, cinco certificados y cinco vulnerables,
con las mismas ocho familias anteriores más `flujo_v4` y
`omision_nowhere_zero`. Los campos `rango_jacobiano_fp` y
`grados_libertad_locales` aparecen en `reporte.json`, `reporte.sarif`,
`lote.json` y `lote.sarif`, y el verificador del kit los contrasta con el
`.r1cs` y el `.wtns` exportados.

## Ciclos y cortes sobre \(\mathbb F_2\) `v2.8.0`: H_ZK_62

La matriz de incidencia \(B\) de un grafo se lee sobre \(\mathbb F_2\). El
espacio de cortes es la fila de \(B\) y el espacio de ciclos es su núcleo:

\[
\dim C=\operatorname{rank}_{\mathbb F_2}B=|V|-c(G),\qquad
\dim Z=|E|-\operatorname{rank}_{\mathbb F_2}B.
\]

Cortes y ciclos son ortogonales, pero no complementarios: su intersección
es el radical de \(B\) y puede ser no trivial. La identidad que sí se
sostiene en todos los grafos es

\[
|C|\cdot|Z|=2^{|E|},
\]

porque las dos cardinalidades son \(2^{\dim C}\) y \(2^{\dim Z}\). Además
\(T_G(2,2)=2^{|E|}\): la evaluación de Tutte en \((2,2)\) cuenta todos los
subconjuntos de aristas. En cambio \(T_G(2,1)\) cuenta bosques abarcadores
y no cortes; la factorización \(T_G(2,1)\,T_G(1,2)=2^{|E|}\) solo es
válida para árboles. La evaluación \(F_G(2)=T_G(0,1-2)\) cuenta los
subgrafos eulerianos y coincide con el criterio de que todos los grados
sean pares: vale \(1\) en \(C_3\) y \(C_4\), y \(0\) en el resto.

| Grafo | \(\dim C\) | \(\dim Z\) | Cortes | Ciclos | Intersección | Suma | \(T_G(2,2)\) | \(T_G(2,1)\) | \(T_G(1,2)\) | \(F_G(2)\) | Euleriano |
|---|---|---|---|---|---|---|---|---|---|---|---|
| \(K_4\) | 3 | 3 | 8 | 8 | 4 | 16 | 64 | 38 | 38 | 0 | no |
| \(C_3\) | 2 | 1 | 4 | 2 | 1 | 8 | 8 | 7 | 4 | 1 | sí |
| \(C_4\) | 3 | 1 | 8 | 2 | 2 | 8 | 16 | 15 | 5 | 1 | sí |
| \(K_{1,3}\) | 3 | 0 | 8 | 1 | 1 | 8 | 8 | 8 | 1 | 0 | no |
| \(W\) | 3 | 2 | 8 | 4 | 2 | 16 | 32 | 24 | 14 | 0 | no |
| \(P\) | 5 | 2 | 32 | 4 | 1 | 128 | 128 | 98 | 16 | 0 | no |

En \(K_4\), \(C_4\) y \(W\) hay vectores no nulos que son a la vez corte y
ciclo; por eso la suma no es directa y \(|C\cup Z|<|C|\cdot|Z|\). El
auditor recalcula la incidencia, el rango, bases explícitas, la
ortogonalidad, la intersección, la suma y las tres evaluaciones de Tutte
para los seis grafos.

## Espacio de ciclos \(\mathbb F_2\) de \(K_4\) en R1CS `v2.8.0`: H_ZK_63

El circuito usa \(11\) cables: `one`, seis indicadores \(z_e\) de arista y
cuatro acarreos \(c_v\). Cada vértice impone la conservación de paridad

\[
\sum_{e\ni v}z_e-2c_v=0.
\]

La variante blindada añade la booleanidad de los diez cables \(z_e,c_v\):
\(4\) restricciones lineales y \(10\) cuadráticas, \(14\) en total, con
exactamente \(8=2^{\beta_1(K_4)}\) modelos, que son los subgrafos
eulerianos. La jacobiana tiene rango \(10\) y el régimen es rígido
(`dof 0`).

La variante sub-restringida omite las booleanas de `z5`, `c2` y `c3` y
queda con \(11\) restricciones. Además de los \(8\) modelos binarios
admiten la familia continua \(z=(0,0,0,0,0,2t)\), \(c=(0,0,t,t)\): el
rango cae a \(9\), hay un grado de libertad y el `.wtns` forjado reparsea
y satisface el R1CS, de modo que el auditor devuelve `RC 2`.

| Caso | Cables | Restricciones | Modelos | Booleanas completas | Rango jacobiano | Grados de libertad | Forja | RC | Clasificación |
|---|---|---|---|---|---|---|---|---|---|
| `tutte_ciclos_f2_blindado_bn254` | 11 | 14 | 8 | sí | 10 | 0 | no | 0 | `ciclos_f2_certificado` |
| `tutte_ciclos_f2_subrestringido_bn254` | 11 | 11 | 8 | no | 9 | 1 | sí | 2 | `vulnerable_ciclos_f2_continuo` |

```sh
python3 -B auditoria_fp.py --auditar-tutte-ciclos-r1cs ciclos.r1cs \
    --sym ciclos.sym --wtns ciclos.wtns [--json]
```

## Tricotomía del régimen de grados de libertad `v2.8.0`: H_ZK_64

El kit clasifica cada fixture por su régimen local:

* `subrestringido_continuo` si `grados_libertad_locales >= 1`;
* `rigido_unico` si `dof == 0` y `n_modelos == 1`;
* `maleable_discreto` en el resto, es decir, `dof == 0` con varios
  modelos aislados.

Solo el calibre sellado es `rigido_unico`. El flujo \(V_4\) y los ciclos
\(\mathbb F_2\) blindados son `maleable_discreto`: tienen `dof 0` pero
varios modelos. Los casos forjables con dirección tangente son
`subrestringido_continuo`. El kit pasa a doce fixtures, seis certificados
y seis vulnerables, con la familia nueva `ciclos_f2` y la falla
`grado_libertad_continuo_fp`.

| Fixture | Familia | Familia de falla | Régimen | Rango | Grados de libertad | RC |
|---|---|---|---|---|---|---|
| `tutte_flujo_sin_ceros_sellada_bn254` | `flujo` | `ninguna` | `maleable_discreto` | 28 | 0 | 0 |
| `tutte_flujo_sin_ceros_forjable_bn254` | `flujo` | `flujo_cero` | `maleable_discreto` | 28 | 0 | 2 |
| `tutte_dag_aciclico_sellada_bn254` | `dag` | `ninguna` | `maleable_discreto` | 26 | 0 | 0 |
| `tutte_dag_aciclico_forjable_bn254` | `dag` | `ciclo_dirigido` | `subrestringido_continuo` | 20 | 6 | 2 |
| `tutte_bipolar_sellada_bn254` | `bipolar` | `ninguna` | `maleable_discreto` | 30 | 0 | 0 |
| `tutte_bipolar_forjable_bn254` | `bipolar` | `sumidero_muerto` | `subrestringido_continuo` | 26 | 4 | 2 |
| `tutte_calibre_sellada_bn254` | `calibre` | `ninguna` | `rigido_unico` | 32 | 0 | 0 |
| `tutte_calibre_maleable_bn254` | `calibre` | `maleabilidad_calibre_z2` | `subrestringido_continuo` | 30 | 2 | 2 |
| `tutte_flujo_v4_blindado_bn254` | `flujo_v4` | `ninguna` | `maleable_discreto` | 20 | 0 | 0 |
| `tutte_flujo_v4_cero_permitido_bn254` | `flujo_v4` | `omision_nowhere_zero` | `maleable_discreto` | 20 | 0 | 2 |
| `tutte_ciclos_f2_blindado_bn254` | `ciclos_f2` | `ninguna` | `maleable_discreto` | 10 | 0 | 0 |
| `tutte_ciclos_f2_subrestringido_bn254` | `ciclos_f2` | `grado_libertad_continuo_fp` | `subrestringido_continuo` | 9 | 1 | 2 |
| `tutte_biciclos_f2_blindado_bn254` | `biciclos_f2` | `ninguna` | `maleable_discreto` | 13 | 0 | 0 |
| `tutte_biciclos_f2_subrestringido_bn254` | `biciclos_f2` | `omision_ortogonalidad_biciclo` | `subrestringido_continuo` | 12 | 1 | 2 |
| `tutte_aciclico_k4_blindado_bn254` | `aciclico_k4` | `ninguna` | `maleable_discreto` | 6 | 0 | 0 |
| `tutte_aciclico_k4_con_ciclo_bn254` | `aciclico_k4` | `omision_aciclicidad_dirigida` | `maleable_discreto` | 6 | 0 | 2 |
| `laplaciano_k4_blindado_bn254` | `laplaciano` | `ninguna` | `rigido_unico` | 4 | 0 | 0 |
| `laplaciano_k4_sin_calibre_bn254` | `laplaciano` | `falso_positivo_modular` | `subrestringido_continuo` | 3 | 1 | 2 |

## Biciclos sobre \(\mathbb F_2\) `v2.9.0`: H_ZK_65

Sobre \(\mathbb F_2\) la incidencia \(B\) define el espacio de cortes
\(C(G)\) como su fila y el espacio de ciclos \(Z(G)\) como su núcleo.
La ortogonalidad es exacta y sin resto:

\[
C(G)=Z(G)^{\perp}.
\]

El espacio bicíclico es la intersección
\(B(G)=C(G)\cap Z(G)\), de dimensión \(b(G)\). Los biciclos no nulos
aparecen cuando un corte es a la vez un ciclo, y entonces la suma
\(C+Z\) no es directa. La evaluación de Tutte en \((-1,-1)\) los cuenta
con signo:

\[
T_G(-1,-1)=(-1)^{|E|}(-2)^{b(G)}.
\]

La misma dimensión gobierna el núcleo de la matriz laplaciana leída
sobre \(\mathbb F_2\): \(\dim\ker(BB^{\top})=c(G)+b(G)\), donde \(c(G)\)
es el número de componentes conexas. El auditor recalcula la incidencia,
la ortogonalidad \(C=Z^{\perp}\), el espacio bicíclico, \(b(G)\), la
identidad de Rosenstiehl–Read y la dimensión laplaciana en los seis
grafos canónicos.

| Grafo | \(b(G)\) | \(\lvert B(G)\rvert\) | \(T_G(-1,-1)\) | \(\dim\ker(BB^\top)\) | \(c+b\) | Identidad |
|---|---|---|---|---|---|---|
| \(K_4\) | 2 | 4 | 4 | 3 | 3 | sí |
| \(C_3\) | 0 | 1 | -1 | 1 | 1 | sí |
| \(C_4\) | 1 | 2 | -2 | 2 | 2 | sí |
| \(K_{1,3}\) | 0 | 1 | -1 | 1 | 1 | sí |
| \(W\) | 1 | 2 | 2 | 2 | 2 | sí |
| \(P\) | 0 | 1 | -1 | 1 | 1 | sí |

En \(K_4\), \(C_4\) y \(W\) hay biciclos no nulos; en \(C_3\),
\(K_{1,3}\) y la pata el espacio bicíclico es trivial y la evaluación
de Tutte se reduce al signo \((-1)^{|E|}\).

## Espacio bicíclico de \(K_4\) en R1CS `v2.9.0`: H_ZK_66

El circuito usa \(14\) cables: `one`, seis indicadores \(z_e\) de arista,
cuatro acarreos \(c_v\) y tres holguras \(q_j\). Las restricciones de
vértice imponen la conservación de paridad
\(\sum_{e\ni v}z_e-2c_v=0\); las dos compuertas estelares fijan los
cortes \(T_1\) y la compuerta triangular impone la paridad del triángulo
\(T_1=\{e_0,e_1,e_3\}\). La variante blindada añade la booleanidad de
los diez cables \(z_e,c_v\) y de las tres holguras: \(20\)
restricciones en total, exactamente \(4=2^{b(K_4)}\) modelos, que son los
biciclos \(\{\emptyset,D_1,D_2,D_3\}\). La jacobiana tiene rango \(13\),
el régimen es `maleable_discreto` (`dof 0`) y la redundancia es \(7\).

La variante sub-restringida omite la booleanidad de `q2` y queda con
\(18\) restricciones. Además de los \(8\) modelos binarios admite la
familia continua y el testigo forjado \(z=(1,1,0,1,0,0)\),
\(c=(1,1,1,0)\), \(q=(1,1,2)\), que satisface el R1CS: el rango cae a
\(12\), hay un grado de libertad, la compuerta \(T_1\) falla y el
auditor devuelve `RC 2`.

| Circuito | Cables | Restricciones | Modelos | Booleanas completas | Compuerta T1 | Rango jacobiano | Grados de libertad | Redundancia | Forja | RC | Clasificación |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `tutte_biciclos_f2_blindado_bn254` | 14 | 20 | 4 | sí | sí | 13 | 0 | 7 | no | 0 | `biciclos_f2_certificado` |
| `tutte_biciclos_f2_subrestringido_bn254` | 14 | 18 | 8 | no | no | 12 | 1 | 6 | sí | 2 | `vulnerable_biciclos_f2_continuo` |

```sh
python3 -B auditoria_fp.py --auditar-tutte-biciclos-r1cs biciclos.r1cs \
    --sym biciclos.sym --wtns biciclos.wtns [--json]
```

## Redundancia de restricciones `v2.9.0`: H_ZK_67

Para un sistema R1CS con \(m\) restricciones y jacobiana \(J\) de rango
\(r\) sobre \(\mathbb F_p\), la redundancia es

\[
\text{redundancia}=m-r.
\]

Cada restricción dependiente aporta una fila que no aumenta el rango.
La identidad que el kit verifica fixture a fixture es

\[
(n_{\text{cables}}-1)-\text{dof}=m-\text{redundancia}=r.
\]

El campo `redundancia_restricciones` se publica en `reporte.json`,
`reporte.sarif`, `lote.json` y `lote.sarif`. El kit pasa a dieciocho
fixtures, nueve certificados y nueve vulnerables, con las familias
`biciclos_f2`, `aciclico_k4` y `laplaciano`, las fallas
`omision_ortogonalidad_biciclo`, `omision_aciclicidad_dirigida` y
`falso_positivo_modular`, y los casos `aciclico_k4_*` y `laplaciano_k4_*`.

| Fixture | Familia | Restricciones | Rango | Redundancia \(m-r\) | Identidad | RC |
|---|---|---|---|---|---|---|
| `tutte_flujo_sin_ceros_sellada_bn254` | `flujo` | 38 | 28 | 10 | sí | 0 |
| `tutte_flujo_sin_ceros_forjable_bn254` | `flujo` | 32 | 28 | 4 | sí | 2 |
| `tutte_dag_aciclico_sellada_bn254` | `dag` | 32 | 26 | 6 | sí | 0 |
| `tutte_dag_aciclico_forjable_bn254` | `dag` | 20 | 20 | 0 | sí | 2 |
| `tutte_bipolar_sellada_bn254` | `bipolar` | 42 | 30 | 12 | sí | 0 |
| `tutte_bipolar_forjable_bn254` | `bipolar` | 34 | 26 | 8 | sí | 2 |
| `tutte_calibre_sellada_bn254` | `calibre` | 45 | 32 | 13 | sí | 0 |
| `tutte_calibre_maleable_bn254` | `calibre` | 42 | 30 | 12 | sí | 2 |
| `tutte_flujo_v4_blindado_bn254` | `flujo_v4` | 34 | 20 | 14 | sí | 0 |
| `tutte_flujo_v4_cero_permitido_bn254` | `flujo_v4` | 33 | 20 | 13 | sí | 2 |
| `tutte_ciclos_f2_blindado_bn254` | `ciclos_f2` | 14 | 10 | 4 | sí | 0 |
| `tutte_ciclos_f2_subrestringido_bn254` | `ciclos_f2` | 11 | 9 | 2 | sí | 2 |
| `tutte_biciclos_f2_blindado_bn254` | `biciclos_f2` | 20 | 13 | 7 | sí | 0 |
| `tutte_biciclos_f2_subrestringido_bn254` | `biciclos_f2` | 18 | 12 | 6 | sí | 2 |
| `tutte_aciclico_k4_blindado_bn254` | `aciclico_k4` | 10 | 6 | 4 | sí | 0 |
| `tutte_aciclico_k4_con_ciclo_bn254` | `aciclico_k4` | 9 | 6 | 3 | sí | 2 |
| `laplaciano_k4_blindado_bn254` | `laplaciano` | 5 | 4 | 1 | sí | 0 |
| `laplaciano_k4_sin_calibre_bn254` | `laplaciano` | 4 | 3 | 1 | sí | 2 |

## Orientaciones acíclicas y dualidad de Stanley `v2.10.0`: H_ZK_68

Una orientación de \(G\) es acíclica si no contiene ciclos dirigidos, y
totalmente cíclica si cada arista pertenece a algún ciclo dirigido. El
polinomio de Tutte las cuenta en las dos evaluaciones extremas:

\[
T_G(2,0)=\#\{\text{orientaciones acíclicas}\},\qquad
T_G(0,2)=\#\{\text{orientaciones totalmente cíclicas}\}.
\]

El auditor contrasta las dos vías —la evaluación del polinomio y la
enumeración explícita de las \(2^{|E|}\) orientaciones— en los seis grafos
canónicos. La identidad de Stanley enlaza las orientaciones acíclicas con
el polinomio cromático:

\[
T_G(2,0)=(-1)^{|V|}P_G(-1).
\]

Para un grafo plano con dual \(G^*\), la reciprocidad de Tutte da

\[
T_G(2,0)=T_{G^*}(0,2),\qquad T_G(0,2)=T_{G^*}(2,0),
\]

que el auditor comprueba también sobre las orientaciones enumeradas.

| Grafo | Acíclicas \(T_G(2,0)\) | Totalmente cíclicas \(T_G(0,2)\) | Dual acíclicas | Dual totalmente cíclicas | Stanley | Reciprocidad |
|---|---|---|---|---|---|---|
| \(K_4\) | 24 | 24 | 24 | 24 | sí | sí |
| \(C_3\) | 6 | 2 | 2 | 6 | sí | sí |
| \(C_4\) | 14 | 2 | 2 | 14 | sí | sí |
| \(K_{1,3}\) | 8 | 0 | 0 | 8 | sí | sí |
| \(W\) | 18 | 6 | 6 | 18 | sí | sí |
| \(P\) | 72 | 0 | 0 | 72 | sí | sí |

En \(K_4\) las dos evaluaciones valen \(24\): las orientaciones acíclicas
y las totalmente cíclicas se dualizan sin pérdida. En la pata y en
\(K_{1,3}\) no hay orientaciones totalmente cíclicas porque ninguna arista
puede pertenecer a un ciclo; en \(C_3\) y \(C_4\) solo las dos
orientaciones cíclicas puras lo son.

## Orientaciones acíclicas de \(K_4\) en R1CS `v2.10.0`: H_ZK_69

El circuito usa \(7\) cables: `one` y seis indicadores \(d_e\) de arista.
Las seis restricciones booleanas \(d_e(d_e-1)=0\) fijan los bits, y cada
una de las cuatro compuertas \(u_j(u_j-1)=0\) impone que el triángulo
correspondiente tenga suma par. Los cuatro triángulos son
\(\{e_0,e_1,e_3\}\), \(\{e_0,e_2,e_4\}\), \(\{e_1,e_2,e_5\}\) y
\(\{e_3,e_4,e_5\}\). La variante blindada tiene \(10\) restricciones y
exactamente \(24\) modelos, que son las orientaciones acíclicas de
\(K_4\). La jacobiana tiene rango \(6\), el régimen es `maleable_discreto`
(`dof 0`) y la redundancia es \(4\).

La variante con ciclo omite la compuerta del cuarto triángulo y queda con
\(9\) restricciones y \(28\) modelos binarios: los \(24\) acíclicos más
cuatro orientaciones con el ciclo \(0\to1\to2\to3\to0\). El testigo forjado
\(d=(1,1,1,1,0,1)\) satisface el R1CS, pero no es acíclico. El rango sigue
siendo \(6\), el `dof` es \(0\), la redundancia cae a \(3\) y el auditor
devuelve `RC 2` con la clasificación `vulnerable_aciclico_k4_con_ciclo`.

| Caso | Cables | Restricciones | Modelos | Booleanas completas | Compuerta T3 | Rango jacobiano | Grados de libertad | Redundancia | Forja | RC | Clasificación |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `tutte_aciclico_k4_blindado_bn254` | 7 | 10 | 24 | sí | sí | 6 | 0 | 4 | no | 0 | `aciclico_k4_certificado` |
| `tutte_aciclico_k4_con_ciclo_bn254` | 7 | 9 | 28 | sí | no | 6 | 0 | 3 | sí | 2 | `vulnerable_aciclico_k4_con_ciclo` |

```sh
python3 -B auditoria_fp.py --auditar-tutte-aciclico-r1cs aciclico.r1cs \
    --sym aciclico.sym --wtns aciclico.wtns [--json]
```

La guardia documental de `v2.10.0` contrasta estas dos tablas y la de
redundancia con el recibo y con el kit exportado, celda por celda.

## Jacobiano de la gráfica y torsión invisible `v2.11.0`: H_ZK_71

El laplaciano \(L=D-A\) de una gráfica conexa tiene núcleo de dimensión
\(\dim\ker L=c(G)\), un grado de libertad de calibre. Al suprimir una fila
y una columna, el laplaciano reducido \(\tilde L\) es de rango completo y
define el **jacobiano** (grupo crítico o de sandpile)

\[
K(G)=\mathbb Z^{n-1}\big/\tilde L\,\mathbb Z^{n-1}.
\]

Su orden es el número de árboles abarcadores (Kirchhoff) y la evaluación
extrema del polinomio de Tutte:

\[
|K(G)|=\tau(G)=T_G(1,1).
\]

El auditor calcula la **forma normal de Smith** de \(\tilde L\) con
operaciones enteras de fila y columna, el determinante de \(\tilde L\) por
el algoritmo fraccion-libre de Bareiss y \(T_G(1,1)\) por
contracción–deleción; las cuatro vías (SNF, Bareiss, Tutte y enumeración
de subconjuntos) coinciden en los \(6/6\) grafos.

| Grafo | \(n\) | \(m\) | SNF | \(K(G)\) | \(\tau(G)\) | Nulidad \(p{=}2\) | Nulidad \(p{=}3\) | Nulidad \(p{=}5\) | Colapso |
|---|---|---|---|---|---|---|---|---|---|
| \(K_4\) | 4 | 6 | \([1,4,4]\) | \(\mathbb Z/4+\mathbb Z/4\) | 16 | 3 | 1 | 1 | sí |
| \(C_3\) | 3 | 3 | \([1,3]\) | \(\mathbb Z/3\) | 3 | 1 | 2 | 1 | sí |
| \(C_4\) | 4 | 4 | \([1,1,4]\) | \(\mathbb Z/4\) | 4 | 2 | 1 | 1 | sí |
| \(K_{1,3}\) | 4 | 3 | \([1,1,1]\) | trivial | 1 | 1 | 1 | 1 | no |
| \(W\) | 4 | 5 | \([1,1,8]\) | \(\mathbb Z/8\) | 8 | 2 | 1 | 1 | sí |
| \(P\) | 6 | 7 | \([1,1,1,3,3]\) | \(\mathbb Z/3+\mathbb Z/3\) | 9 | 1 | 3 | 1 | sí |

La torsión es invisible sobre un cuerpo: en \(\mathbb F_p\) el conúcleo de
\(L\) es un espacio vectorial y \(K(G)\) se anula. Además el propio
laplaciano degenera cuando \(p\) divide los grados, y entonces
\(\dim\ker L=n-\operatorname{rango}_p(L)\) salta por encima de \(c(G)\):
\(K_4\) en \(p=2\) pasa de nulidad \(1\) a \(3\), \(C_3\) en \(p=3\) a
\(2\) y la pata en \(p=3\) a \(3\). Ese **colapso modular** es la razón
estructural de que un certificado sobre \(\mathbb F_p\) no pruebe la
existencia de un flujo entero.

## Laplaciano de \(K_4\) en R1CS `v2.11.0`: H_ZK_72

El circuito usa \(5\) cables: `one` y los cuatro potenciales \(x_0,\dots,x_3\).
Cada vértice impone la conservación \((Lx)_i=b_i\) como el producto
\(((Lx)_i-b_i)\cdot1=0\), y la variante blindada añade el calibre
\(x_0=0\). Sobre \(\mathbb F_p\) el núcleo del laplaciano es la recta de
las constantes, así que sin calibre la fibra es una familia afín de
`dof 1`; el calibre la corta y deja un solo modelo con `dof 0`.

| Caso | Cables | Restricciones | Inyección \(b\) | Calibre | Rango jacobiano | Grados de libertad | Preimagen entera | Modelos | Forja | RC | Clasificación |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `laplaciano_k4_blindado_bn254` | 5 | 5 | \(Le_0=(3,-1,-1,-1)\) | sí | 4 | 0 | sí | 1 | no | 0 | `laplaciano_k4_certificado` |
| `laplaciano_k4_sin_calibre_bn254` | 5 | 4 | \(e_0-e_1=(1,-1,0,0)\) | no | 3 | 1 | no | — | sí | 2 | `vulnerable_falso_positivo_modular` |

La imagen entera \(L\mathbb Z^4\) es un subretículo de índice
\[
[\Lambda_0:L\mathbb Z^4]=|K(K_4)|=16
\]
dentro del hiperplano \(\sum b_i=0\), con \(K(K_4)=\mathbb Z/4+\mathbb Z/4\).
La inyección \(b=e_0-e_1\) está en la imagen modular y fuera de la entera:
el testigo \(x=(1/4,-1/4,0,0)\) satisface las cuatro filas y no existe
ningún flujo entero detrás. Es un **falso positivo modular**, y ningún
cuerpo puede detectarlo porque la torsión no sobrevive a
\(\mathbb Z\to\mathbb F_p\). El fixture blindado inyecta
\(b=Le_0\), que sí es entero, con flujo \((0,-1,-1,-1)\) y certificado
`RC 0`.

```sh
python3 -B auditoria_fp.py --auditar-laplaciano-r1cs laplaciano.r1cs \
    --sym laplaciano.sym --wtns laplaciano.wtns [--json]
```

## Geometría sagrada: los cinco sólidos platónicos `v2.11.0`: H_ZK_73

Los cinco sólidos platónicos son las gráficas \(3\)-conexas planas con
caras regulares idénticas, y su combinatoria cumple \(V-E+F=2\). Sus
duales son el propio tetraedro (autodual), el cubo con el octaedro y el
dodecaedro con el icosaedro. La dualidad plana de Whitney da
\(T_G(1,1)=T_{G^*}(1,1)\), de modo que cada pareja dual comparte su número
de árboles abarcadores; para los tres sólidos con \(|E|\le12\) el auditor
enumera además las \(2^{|E|}\) orientaciones y contrasta
\(T_G(2,0)=T_{G^*}(0,2)\).

| Sólido | \(V\) | \(E\) | \(F\) | Euler | \(\tau(G)\) | \(T_G(2,0)\) | \(T_G(0,2)\) | Dual | Reciprocidad |
|---|---|---|---|---|---|---|---|---|---|
| Tetraedro | 4 | 6 | 4 | 2 | 16 | 24 | 24 | Tetraedro | sí |
| Cubo | 8 | 12 | 6 | 2 | 384 | 1862 | 426 | Octaedro | sí |
| Octaedro | 6 | 12 | 8 | 2 | 384 | 426 | 1862 | Cubo | sí |
| Dodecaedro | 20 | 30 | 12 | 2 | 5184000 | — | — | Icosaedro | — |
| Icosaedro | 12 | 30 | 20 | 2 | 5184000 | — | — | Dodecaedro | — |

El tetraedro es autodual y su polinomio de Tutte es simétrico en
\(x\leftrightarrow y\): \(T_{K_4}(x,y)=T_{K_4}(y,x)\), y su número de
orientaciones acíclicas es \(24=4!\), el orden de su grupo de simetrías.
El cubo y el octaedro intercambian \(1862\) y \(426\) al dualizar, y el
dodecaedro y el icosaedro comparten \(5\,184\,000\) árboles abarcadores.
Para los dos sólidos de \(30\) aristas el auditor usa el teorema de la
matriz-árbol de Kirchhoff en aritmética entera (Bareiss) y la igualdad
entre duales como segunda vía: la enumeración de \(2^{30}\) orientaciones
queda fuera de presupuesto y así se publica.

La guardia documental de `v2.11.0` contrasta estas tres tablas y la de
redundancia con el recibo y con el kit exportado, celda por celda.

## Unificación calibre–torsión `v2.12.0`: H_ZK_74

Los grados de libertad modulares del laplaciano (`H_ZK_64`) y la torsión del
grupo crítico (`H_ZK_71`) son la misma cuenta. Para \(G\) conexa, con \(\tilde L\)
el laplaciano reducido y \(\tilde L\sim_{\mathbb Z}\mathrm{diag}(d_i)\), una
matriz unimodular sobre \(\mathbb Z\) sigue siendo invertible sobre \(\mathbb F_p\),
así que \(\operatorname{rango}_p\tilde L=(n-1)-k_p\) con
\(k_p=\#\{i:p\mid d_i\}\), y como la fila que falta es menos la suma de las
demás,

\[
\dim_{\mathbb F_p}\ker L=c(G)+k_p .
\]

De ahí el criterio \(\dim_{\mathbb F_p}\ker L>c(G)\iff p\mid\tau(G)\): el
`subrestringido_continuo` no depende del primo elegido, sino de que el primo
divida el número de árboles. Y como \(v_p(\tau)=\sum_i v_p(d_i)\), se cumple
\(k_p\le v_p(\tau)\), con igualdad solo si ningún factor p-torsionado aporta
dos potencias: el salto cuenta factores cíclicos, no el exponente p-ádico.

| Gráfico | \(n\) | \(\tau(G)\) | \(K(G)\) | \(p{=}2\) | \(p{=}3\) | \(p{=}5\) | \(p{=}7\) | Calibre | Criterio |
|---|---|---|---|---|---|---|---|---|---|
| \(K_4\) | 4 | 16 | \(\mathbb Z/4+\mathbb Z/4\) | 3 | 1 | 1 | 1 | 1 | sí |
| \(C_3\) | 3 | 3 | \(\mathbb Z/3\) | 1 | 2 | 1 | 1 | 1 | sí |
| \(C_4\) | 4 | 4 | \(\mathbb Z/4\) | 2 | 1 | 1 | 1 | 1 | sí |
| \(K_{1,3}\) | 4 | 1 | trivial | 1 | 1 | 1 | 1 | 1 | sí |
| \(W\) | 4 | 8 | \(\mathbb Z/8\) | 2 | 1 | 1 | 1 | 1 | sí |
| Pata | 6 | 9 | \(\mathbb Z/3+\mathbb Z/3\) | 1 | 3 | 1 | 1 | 1 | sí |
| Tetraedro | 4 | 16 | \(\mathbb Z/4+\mathbb Z/4\) | 3 | 1 | 1 | 1 | 1 | sí |
| Cubo | 8 | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 4 | 2 | 1 | 1 | 1 | sí |
| Octaedro | 6 | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 4 | 2 | 1 | 1 | 1 | sí |
| Dodecaedro | 20 | 5184000 | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 6 | 5 | 4 | 1 | 1 | sí |
| Icosaedro | 12 | 5184000 | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 6 | 5 | 4 | 1 | 1 | sí |

| Gráfico | \(p\) | \(k_p\) | \(v_p(\tau)\) | ¿Iguales? |
|---|---|---|---|---|
| \(K_4\) | 2 | 2 | 4 | no |
| \(C_3\) | 3 | 1 | 1 | sí |
| \(C_4\) | 2 | 1 | 2 | no |
| \(W\) | 2 | 1 | 3 | no |
| Pata | 3 | 2 | 2 | sí |
| Tetraedro | 2 | 2 | 4 | no |
| Cubo | 2 | 3 | 7 | no |
| Cubo | 3 | 1 | 1 | sí |
| Octaedro | 2 | 3 | 7 | no |
| Octaedro | 3 | 1 | 1 | sí |
| Dodecaedro | 2 | 5 | 9 | no |
| Dodecaedro | 3 | 4 | 4 | sí |
| Dodecaedro | 5 | 3 | 3 | sí |
| Icosaedro | 2 | 5 | 9 | no |
| Icosaedro | 3 | 4 | 4 | sí |
| Icosaedro | 5 | 3 | 3 | sí |

El tetraedro repite la fila de \(K_4\) porque su gráfica *es* \(K_4\): el
jacobiano no distingue el sólido de su 1-esqueleto, y se publica así.

## Torsión de los duales platónicos `v2.12.0`: H_ZK_75

Whitney da \(T_G(x,y)=T_{G^*}(y,x)\) y por tanto \(T_G(1,1)=T_{G^*}(1,1)\): los
duales comparten el **orden** del grupo crítico. El auditor calcula la SNF de
los dos lados y descarta los factores triviales, que difieren solo porque los
grafos no tienen el mismo número de vértices.

| Par | \(\tau\) | \(K(G)\) | \(K(G^*)\) | Exponente | ¿Iguales? |
|---|---|---|---|---|---|
| Tetraedro / Tetraedro | 16 | \(\mathbb Z/4+\mathbb Z/4\) | \(\mathbb Z/4+\mathbb Z/4\) | 4 | sí (autodual) |
| Cubo / Octaedro | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 24 | sí |
| Dodecaedro / Icosaedro | 5184000 | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 60 | sí |

El contenido real está en los dos pares propios. Y el orden no determina el
grupo: la pata y el ciclo \(C_9\) tienen ambos \(\tau=9\) y grupos
\(\mathbb Z/3+\mathbb Z/3\) y \(\mathbb Z/9\), no isomorfos. El auditor no
confunde «mismo número de árboles» con «mismo retículo de sandpile».

## Exponente del jacobiano y rotaciones `v2.12.0`: H_ZK_76

El exponente del grupo crítico es el mínimo común múltiplo de sus factores no
triviales. En los sólidos platónicos toma los valores \(4\), \(24\) y \(60\), y los
dos últimos son los órdenes de las rotaciones propias: \(24\) para el cubo y el
octaedro, \(60=|A_5|\) para el dodecaedro y el icosaedro.

| Sólido | \(K(G)\) | Exponente | Rotaciones | ¿Iguales? |
|---|---|---|---|---|
| Tetraedro | \(\mathbb Z/4+\mathbb Z/4\) | 4 | 12 | no |
| Cubo | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 24 | 24 | sí |
| Octaedro | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 24 | 24 | sí |
| Dodecaedro | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 60 | 60 | sí |
| Icosaedro | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 60 | 60 | sí |

La conjetura se cumple en \(4/5\) sólidos y se refuta en el tetraedro, con
cociente \(12/4=3\). Se publica como coincidencia medida en cuatro casos y
fallo declarado en el quinto, no como ley.

## Leyes de conservación mod p `v2.12.0`: H_ZK_77

Si \(U\tilde L V=\mathrm{diag}(d_1,\dots,d_{n-1})\) es la forma normal de
Smith del laplaciano reducido, cada fila \(i\) con \(p\mid d_i\) anula
\(\tilde L\) módulo \(p\): es una ley de conservación que todo objetivo
alcanzable \(b=\tilde Lx\) satisface. Son \(\sum_p k_p\) leyes —el mismo
contador de `H_ZK_74`— y el núcleo modular de `H_ZK_64`: el calibre y la
obstrucción son el mismo objeto, leído sobre la configuración o sobre el
objetivo. Las leyes deciden la existencia de preimagen entera exactamente
cuando el grupo crítico es libre de cuadrados; con \(p^2\mid d_i\) no ven la
mitad de un generador de orden \(p^2\).

| Gráfico | \(K(G)\) | Leyes | Objetivos | Discrepancias | ¿Decide? |
|---|---|---|---|---|---|
| \(K_4\) | \(\mathbb Z/4+\mathbb Z/4\) | 2 | 18 | 4 | no |
| \(C_3\) | \(\mathbb Z/3\) | 1 | 12 | 0 | sí |
| \(C_4\) | \(\mathbb Z/4\) | 1 | 18 | 2 | no |
| \(K_{1,3}\) | trivial | 0 | 18 | 0 | sí |
| \(W\) | \(\mathbb Z/8\) | 1 | 18 | 3 | no |
| Pata | \(\mathbb Z/3+\mathbb Z/3\) | 2 | 30 | 0 | sí |
| Tetraedro | \(\mathbb Z/4+\mathbb Z/4\) | 2 | 18 | 4 | no |
| Cubo | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 4 | 42 | 4 | no |
| Octaedro | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 4 | 30 | 4 | no |
| Dodecaedro | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 12 | 114 | 1 | no |
| Icosaedro | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 12 | 66 | 1 | no |

El corpus recorre los objetivos \(c\,e_i\) en coordenadas de Smith con
\(1\le c\le6\): \(384\) objetivos, \(41\) leyes y \(23\) discrepancias. Las tres
gráficas libres de cuadrados (\(C_3\), \(K_{1,3}\), la pata) coinciden en
todas; las ocho con torsión \(p^2\) fallan siempre, y el testigo mínimo está
en \(K_4\):

| Objetivo | Imagen \(Ub\) | ¿\(4\mid\,\)? | \(\varphi_1\cdot b\bmod2\) | \(\varphi_2\cdot b\bmod2\) | ¿Preimagen? |
|---|---|---|---|---|---|
| (0, 2, -2) | (0, 2, 0) | no | 0 | 0 | no |
| (0, 4, -4) | (0, 4, 0) | sí | 0 | 0 | sí |

\(b=(0,2,-2)\) y su doble satisfacen las dos leyes, pero solo el doble tiene
preimagen: \(b\) vive en la saturación p-ádica del retículo y no en él. El
certificado modular no distingue \(\tilde L\mathbb Z^{n-1}\) de su
saturación, y el cociente es la torsión \(p^2\) que `H_ZK_74` ya separaba
con \(k_p\) frente a \(v_p(\tau)\). Se publica la ceguera, no una decisión
de satisfacibilidad.

El corte `v2.12.0` engancha el bloque como capa `opt-in`: el recibo incorpora
cuatro secciones (`torsion_calibre`, `torsion_dual`, `exponente_simetria` y
`torsion_obstruccion`), el verificador autónomo las recomputa desde cero con
su propia forma normal de Smith —sin importar el paquete— y la CLI las expone
con `--auditar-torsion [GRÁFICA] [--json]`:

```sh
python3 -B auditoria_fp.py --auditar-torsion K4
python3 -B auditoria_fp.py --auditar-torsion --json
```

El kit B2B sigue con sus `18` fixtures `kit-v211`: estas secciones son teoría
de gráficas sin artefacto `.r1cs`, de modo que no añaden fixtures ni cambian
el esquema del kit.

## Dualidad planar de Cori–Rossin `v2.13.0`: H_ZK_78

Para toda gráfica planar conexa \(G\) y su dual planar \(G^*\), Cori–Rossin da
\(\mathcal K(G)\cong\mathcal K(G^*)\): el grupo crítico completo, no solo su
orden. La versión débil es Whitney, \(T_G(1,1)=T_{G^*}(1,1)\); la fuerte añade
la descomposición en factores invariantes. `H_ZK_75` la midió en los tres
pares platónicos. Aquí el dual no se declara: se **traza** desde un sistema
de rotación, se exige \(V-E+F=2\) —lo que certifica que la rotación es un
embedding plano— y se construye el dual con un vértice por cara.

| Grafo | \(V\) | \(E\) | \(F\) | \(\tau\) | \(K(G)\) | \(G^*\) | \(K(G^*)\) |
|---|---|---|---|---|---|---|---|
| Prisma 3 | 6 | 9 | 5 | 75 | \(\mathbb Z/5+\mathbb Z/15\) | Bipirámide 3 | \(\mathbb Z/5+\mathbb Z/15\) |
| Prisma 4 (cubo) | 8 | 12 | 6 | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | Octaedro | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) |
| Prisma 5 | 10 | 15 | 7 | 1805 | \(\mathbb Z/19+\mathbb Z/95\) | Bipirámide 5 | \(\mathbb Z/19+\mathbb Z/95\) |

El prisma de cuatro lados *es* el cubo, así que el trazador se valida contra
un resultado ya medido: su dual reproduce el grupo del octaedro de la tabla
anterior sin que el auditor sepa que está mirando un sólido platónico. El
dual de un prisma es una bipirámide —dos vértices de grado \(n\) y \(n\) de
grado \(4\)— y ese perfil también se verifica.

Fuera de la planaridad no hay \(G^*\) gráfica: el dual de matroides deja de ser
gráfico y el grupo crítico no existe como laplaciano. Allí solo sobrevive
\(\tau(G)=\tau(G^*)\), y el contraejemplo pata/\(C_9\) de `H_ZK_75` muestra que el
orden no determina el grupo. La dualidad completa es un fenómeno de la
planaridad, no del recuento de árboles.

La fórmula de `H_ZK_74` también es aditiva: para \(G=\bigsqcup_r G_r\),

\[
\dim_{\mathbb F_p}\ker L(G)=c(G)+\sum_{r=1}^{c(G)}k_p(G_r).
\]

No es una hipótesis nueva —el laplaciano es de bloque—, y se publica como
corolario medido:

| Unión | \(c\) | \(p=2\) | \(p=3\) | \(p=5\) | Saltos en \(p=2\) |
|---|---|---|---|---|---|
| `K4+C6` | 2 | 5 | 3 | 2 | 2+1 |
| `Cubo+K3` | 2 | 5 | 4 | 2 | 3+0 |
| `Pata+C4` | 2 | 3 | 4 | 2 | 0+1 |

El primo \(5\) es el control negativo: ninguna de las tres uniones tiene
\(5\)-torsión y el núcleo se queda en \(c=2\).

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

## Smith rectangular, Dhar y estado progresivo `v2.14.0`: H_ZK_81–H_ZK_84

Cuatro cierres sobre aritmética entera exacta, sin muestreo ni azar.

**H_ZK_81** calcula la forma normal de Smith **rectangular** del jacobiano de
un R1CS lineal. A diferencia de la versión cuadrada, registra las dos
transformaciones unimodulares \(U\) y \(V\), reconstruye \(UJV\) y exige que
sea exactamente la diagonal \(d_1\mid\cdots\mid d_r\). Cuatro regímenes
cubren matriz laxa, torsión, resonancia modular e inconsistencia de rango:

| Régimen | \(m\times n\) | Factores | \(r\) | `dof` | \(K\) | Obstrucción |
|---|---|---|---|---|---|---|
| `subrestringido_puro` | 3×5 | \(1,1,1\) | 3 | 2 | trivial | no |
| `rigido_con_torsion_16` | 3×4 | \(1,4,4\) | 3 | 1 | \(\mathbb Z/4+\mathbb Z/4\) | sí |
| `resonante_mod_3_y_5` | 2×3 | \(1,15\) | 2 | 1 | \(\mathbb Z/15\) | sí |
| `inconsistente_rango` | 3×4 | \(1,1\) | 2 | 2 | trivial | sí |

El rango módulo \(p\) coincide con el rango entero: el campo no ve la
torsión. Los primos resonantes globales son \(2,3,5\).

**H_ZK_82** quema todas las configuraciones estables de Dhar —sin muestreo—
y contrasta las recurrentes con \(\tau(G)\) calculado por el laplaciano
reducido; mide además \(T_{G^*}(2,1)=T_G(1,2)\) con el polinomio de Tutte
exacto.

| Grafo | \(V\) | \(E\) | Estables | Recurrentes | \(\tau\) | \(K(G)\) |
|---|---|---|---|---|---|---|
| Tetraedro | 4 | 6 | 27 | 16 | 16 | \(\mathbb Z/4+\mathbb Z/4\) |
| Cubo | 8 | 12 | 2187 | 384 | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) |
| Octaedro | 6 | 12 | 1024 | 384 | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) |
| Prisma 3 | 6 | 9 | 243 | 75 | 75 | \(\mathbb Z/5+\mathbb Z/15\) |

| Par | \(T_G(1,2)\) | \(T_{G^*}(2,1)\) | \(\tau(G)\) | \(\tau(G^*)\) |
|---|---|---|---|---|
| Tetraedro / Tetraedro | 38 | 38 | 16 | 16 |
| Cubo / Octaedro | 1083 | 1083 | 384 | 384 |
| Prisma 3 / Bipirámide 3 | 198 | 198 | 75 | 75 |

**H_ZK_83** expone el auditor externo con
`--auditar-r1cs-externo JSON`:

```sh
python3 -B auditoria_fp.py --auditar-r1cs-externo documento.json
python3 -B auditoria_fp.py --auditar-r1cs-externo documento.json --json
```

| Ejemplo | Fuente | \(m\times n\) | Factores | Veredicto | \(\tau\) | Primos |
|---|---|---|---|---|---|---|
| `matriz_directa` | matriz | 2×2 | \(1,15\) | `resonante_torsion` | 15 | \(3,5\) |
| `r1cs_cuadratico` | R1CS | 2×3 | \(1,1\) | `subrestringido` | 1 | — |

Acepta `{"p": ..., "J": [[...]]}` o la forma `p, A, B, C, w`, linealiza el
R1CS en el testigo cuando hace falta y devuelve `clasificacion`,
`dof_continuos`, `factores_invariantes`, `primos_resonantes` y
`sha256`. Un documento ilegible o una matriz incompatible da `RC 1`.

**H_ZK_84** publica `ESTADO_PROGRESIVO_ZK.json`, una cadena de veintitrés
entradas con `sha256` encadenado y sin marcas de tiempo, y una guardia
documental universal que exige la versión `2.20.0`, el esquema
`auditoria-circuitos-fp/recibo-v220` y las veintitrés leyes `H_ZK_81`–`H_ZK_103`
en `README.md` y `TEORIA_CIRCUITOS_FP.md`.

El verificador autónomo recomputa los cuatro bloques con sus propios
códigos —SNF rectangular, quemado de Dhar, linealización externa y cadena de
estado— sin importar el paquete.

## Tres capas de sonoridad y grados de libertad `v2.16.0`: H_ZK_85

**H_ZK_85** separa la sonoridad en tres capas. El jacobiano solo fija la capa
lineal: los grados de libertad continuos \(\mathrm{dof}_{\mathbb Z}=
n-\operatorname{rango}(J)\) y la torsión \(k_p\), el número de factores
invariantes divisibles por el primo \(p\). La capa cuadrática es el
levantamiento: \(v\) levanta si \(w+tv\) satisface el circuito para todo
\(t=1,\dots,p-1\). Con \(f(w)=0\) y \(Jv\equiv0\bmod p\) se cumple
\(f_i(w+tv)=t^2q_i(v)\), \(q_i(v)=(A_i\cdot v)(B_i\cdot v)\), así que la capa
cuadrática se decide enumerando \(t\).

El testigo mínimo usa \(p=5\), \(n=m=2\), \(w=(1,0)\) y
\(J=\begin{pmatrix}2&1\\1&-2\end{pmatrix}\): SNF \((1,5)\),
\(\mathrm{dof}_{\mathbb Z}=0\), \(k_p=1\) y dirección de torsión
\(v=(1,-2)\). Dos realizaciones con el mismo \(J\) difieren: \(R_1\) aporta
\(4\) testigos y \(R_2\) ninguno. Un segundo testigo con \(k_p=2\) exhibe el
falso negativo de revisar solo los ejes: \(q(e_0)\neq0\), \(q(e_1)\neq0\),
pero \(q(e_0+e_1)=0\) y \(e_0+e_1\) levanta. El recibo barre los \(p^2-1\)
pares de coeficientes y publica una sola raya.

## Rétículo de interfaz y frontera \(c_i\) contra \(k\) `v2.16.0`: H_ZK_86

**H_ZK_86** pega dos bloques R1CS que comparten \(k\) variables públicas y
tienen \(p_i\) privadas. La torsión del sistema pegado coincide con la del
apilado de sus proyecciones al cociente por las privadas,
\(\pi(X)=U_{[p_i:]}X_{\text{púb}}\). La frontera es exacta: con
\(c_i=m_i-p_i\), si \(k=1\) o algún \(c_i\ge k\) el retículo es libre; solo
hay torsión si \(k\ge2\) y ambos \(c_i<k\). Dieciocho configuraciones
\((k,p,m)\), \(24\) muestras deterministas cada una y un generador
congruencial lineal propio dan \(432\) pares, cero discrepancias y cero
violaciones de la frontera.

## Dualidad planar y ley de unos `v2.16.0`: H_ZK_87

**H_ZK_87** cierra la dualidad planar: para cada par \((G,G^*)\) la parte de
torsión del laplaciano reducido coincide **factor a factor**. Cubo
\([1,1,1,1,2,8,24]\) y Octaedro \([1,1,2,8,24]\) comparten \([2,8,24]\);
Prisma3 \([1,1,1,5,15]\) y Bipirámide3 \([1,1,5,15]\) comparten \([5,15]\).
Si \(u\) cuenta los factores iguales a \(1\) y \(k\) los no triviales, la
identidad de Euler da \(u(G)+u(G^*)=E-2k\).

## Espectro 2-ádico y exponente del hipercubo `v2.16.0`: H_ZK_88

**H_ZK_88** cierra la estructura del grupo crítico del hipercubo \(Q_d\) con
aritmética entera y sin muestreo. La hipótesis se publicó en `v2.15.0` como
`H_ZK_85`; al abrirse las tres leyes nuevas delante, se renumera aquí como
`H_ZK_88` sin cambiar su contenido ni su veredicto. Escribe el laplaciano en la base
\(y_S=\prod_{i\in S}(1-\sigma_i)\): allí es triangular superior, con
\(T[S][S]=2|S|\) y \(T[S\cup\{i\}][S]=1\), y su forma normal de Smith publica
los \(2^d-1\) factores de \(K(Q_d)\). En vez de la SNF entera, el bloque
calcula la SNF **local** en \(\mathbb Z_{(p)}\) módulo \(p^{64}\), donde
todos los cocientes son unidades y la aritmética no sale de `int`.

Cuatro leyes se comprueban:

* el tamaño \(\tau(Q_d)=2^{2^d-d-1}\prod_{j=1}^{d}j^{\binom{d}{j}}\);
* la parte impar: \(v_p(\exp K(Q_d))=\lfloor\log_p d\rfloor\) para primo
  impar, la parte impar de \(\operatorname{lcm}(1,\dots,d)\);
* la parte 2-ádica
  \(v_2(\exp K(Q_d))=\max\{\max_{x<d}(x+v_2(x)),\,d-1+v_2(d)\}\);
* el recuento: \(2^d-1\) factores, de ellos \(2^{d-1}-1\) pares.

| \(d\) | Vértices | Factores | Pares | \(v_2(\exp)\) | Parte impar | Exponente | Origen |
|---|---|---|---|---|---|---|---|
| 2 | 4 | 3 | 1 | 2 | 1 | 4 | medido |
| 3 | 8 | 7 | 3 | 3 | 3 | 24 | medido |
| 4 | 16 | 15 | 7 | 5 | 3 | 96 | medido |
| 5 | 32 | 31 | 15 | 6 | 15 | 960 | medido |
| 6 | 64 | 63 | 31 | 6 | 15 | 960 | medido |
| 7 | 128 | 127 | 63 | 7 | 105 | 13440 | medido |
| 8 | 256 | 255 | 127 | 10 | 105 | 107520 | medido |
| 9 | 512 | 511 | 255 | 11 | 315 | 645120 | predicción |
| 10 | 1024 | 1023 | 511 | 11 | 315 | 645120 | predicción |
| 11 | 2048 | 2047 | 1023 | 11 | 3465 | 7096320 | predicción |
| 12 | 4096 | 4095 | 2047 | 13 | 3465 | 28385280 | predicción |

La extrapolación empírica que mantenía \(v_2\) constante y arrastraba la parte
impar \(315\) hasta \(d=11,12\) queda refutada: la parte impar es
\(3465=3^2\cdot5\cdot7\cdot11\), \(v_2=11\) en \(d=11\) y \(v_2=13\) en
\(d=12\). La fórmula del anillo de grupo (Gao–Marx-Kuo–McDonald–Yuen, *Comm.
Algebra* 2024, Thm 1.4) coincide con todos los espectros medidos, incluido
\(d=11\); las filas \(d=9\) a \(d=12\) se publican como predicción
`medido: false` para que el verificador no repita una SNF de
\(2048\times2048\). El verificador autónomo reimplementa la SNF local, la
matriz en la base \(y_S\), el espectro y las leyes sin importar el paquete.

## Cono isótropo exacto `v2.17.0`: H_ZK_89

**H_ZK_89** sustituye la enumeración de la recta proyectiva
\(\mathbb P^1(\mathbb F_p)\) por álgebra de polinomios. En una carta afín
\(v(t)=v_2+t\,v_1\), cada forma \(q_i\) se vuelve un polinomio
\(Q_i(t)\) de grado \(\le2\), y la dirección levanta si y solo si
\(g=\gcd_i Q_i\) se anula en \(t\). El bloque distingue \(g\) nulo (todo
el plano levanta), \(\deg g=0\) (nada afín), \(\deg g=1\) (una raíz) y
\(\deg g=2\) (dos raíces, por Tonelli–Shanks). Con \(p=2^{127}-1\) y dos
restricciones que comparten \(t-1\), publica una sola raya sin recorrer el
campo; en \(p=5\) coincide exactamente con la enumeración. Chevalley–Warning
se formula sobre formas no nulas e independientes: es suficiente
(\(2m_{\text{act}}<k_p\)) pero no necesaria.

## Holonomía de gadgets y torsión cíclica `v2.17.0`: H_ZK_90

**H_ZK_90** pega \(N\) bloques primitivos \(\alpha_t x_t+\beta_t
x_{t+1}=0\) en ciclo. El determinante tiene forma cerrada para todo \(N\),
\(\det M=\prod\alpha_t-(-1)^N\prod\beta_t\), y mide el monodromio. La
lectura ingenua \(\operatorname{SNF}=[1^{N-1},|\det|]\) es un teorema solo
para \(N=3\): el barrido exhaustivo de los \(4096\) sextetos primitivos lo
confirma. Para \(N\ge4\) falla: con \(\alpha=(-1,-3,-1,-3)\),
\(\beta=(3,1,-3,1)\) el determinante es \(18\) pero la SNF exacta es
\([1,1,3,6]\). El bloque separa ambos regímenes y publica el contraejemplo.

## Dualidad de matroides no planares `v2.17.0`: H_ZK_91

**H_ZK_91** extiende la dualidad planar a grafos no planares construyendo la
representación entera dual: si \(A\) es la incidencia reducida, las últimas
\(E-\operatorname{rango}(A)\) columnas de la transformación unimodular
izquierda de la SNF dan una base \(B\) de \(\ker(A)\), y \(BB^T\) es la
forma de Gram del matroide dual. La no planaridad se certifica por la cota de
Euler: \(K_5\) (\(10>9\)) y \(K_{3,3}\) (\(9>8\)). En ambos la torsión
coincide factor a factor con la del primal
(\([5,5,5]\) y \([3,3,9]\)), se cumple la ley de unos
\(u_1+u_2=E-2k\) y la involución \(M^{**}=M\). Un muestreo determinista de
\(160\) grafos no encuentra fallos.

## Intersección de cónicas y cono isótropo en \(k_p=3\) `v2.18.0`: H_ZK_92

**H_ZK_92** sube la capa cuadrática de `H_ZK_89` a tres dimensiones. Con
\(k_p=3\) las direcciones son el plano proyectivo \(\mathbb P^2(\mathbb F_p)\),
\(p^2+p+1=10303\) rayas para \(p=101\), así que la enumeración se sustituye
por un solucionador sobre subespacios: cada par \((A_i,B_i)\) es la unión de
las rectas \(A_i\cdot v=0\) y \(B_i\cdot v=0\), y el árbol «anular \(A_i\) o
anular \(B_i\)» se poda con reducción de Gauss exacta sobre \(\mathbb F_p\).
El testigo de tres pares sobre \(\mathbb F_{101}\) no tiene dirección común:
los dos primeros se cortan en cuatro rayas y el tercero las anula; quitar
cualquiera de los tres devuelve solución. La resultante de Sylvester,
reconstruida por interpolación módulo \(p\), tiene grado \(3\), y
\(\gcd(R,t^p-t)\) certifica sus tres raíces racionales sin factorizar; el
cuarto punto es el del infinito. Una diagonalización ternaria
\(T^{\mathsf T}MT\) y Tonelli–Shanks para \(\sqrt{-1}\) completan la capa
geométrica. Sobre \(\mathbb F_5\) y \(\mathbb F_7\) el solucionador coincide
con la enumeración exhaustiva de las \(31\) y \(57\) rayas.

## Torsión global de redes de gadgets `v2.18.0`: H_ZK_93

**H_ZK_93** refuta la conjetura natural al apilar gadgets: la torsión global
no es el producto —ni el mcd— de las holonomías de los ciclos fundamentales
de un árbol de expansión. La ley correcta es el teorema de los menores: la
torsión es el mcd \(\Delta_{\mathrm{red}}\) de los menores maximales
\(V\times V\) de la incidencia, que exige mirar todas las elecciones de
\(V\) aristas. Dos falsadores independientes: en la red
`CE_FUNDAMENTALES` la torsión es \(2\) pero el árbol por omisión da
holonomías \(4,4\), con mcd \(4\), y otro árbol da \(4,2\), con mcd \(2\);
el par \(\Theta(6)\) / \(\Theta(6,5)\) mantiene los menores \(6,12\) intactos
al añadir una rama coprima \(5\) pero colapsa la SNF de \([1,6]\) a \([1,1]\), así
que la torsión pasa de \(6\) a \(1\) frente al producto \(360\). El árbol no
es un invariante de la red; el mcd de menores sí.

## Obstrucción de paridad y autodualidad `v2.18.0`: H_ZK_94

**H_ZK_94** aísla cuándo un matroide regular puede ser isomorfo a su dual.
La identidad \(r+r^*=|E|\) impone la obstrucción necesaria \(|E|=2r\):
\(K_{3,3}\) cae por paridad (\(|E|=9\)) y \(K_{2,3}\) por rango
(\(4\neq2\)). La obstrucción no es suficiente: \(K_5\) tiene \(|E|=10\) pero
su polinomio de Tutte no es simétrico (\(291\) frente a \(728\)), y lo mismo
ocurre con \(K_{3,3}\) (\(328\) frente a \(205\)), de modo que la dualidad
\(T_{M^*}(x,y)=T_M(y,x)\) descarta ambos. El grupo crítico, en cambio, es
isomorfo \(K(M)\cong K(M^*)\) incluso en los no autoduales: es invariante del
par, no un criterio. La parte positiva certifica \(K_4\) y la rueda \(W_4\)
con permutaciones explícitas de aristas, comprobando la igualdad de rangos en
todos los subconjuntos.

## Recuento proyectivo exacto del cono cuadrático `v2.18.0`: H_ZK_95

**H_ZK_95** da el paso de decidir a **contar** direcciones del cono
cuadrático sin enumerar el campo. Cada \(q_i(v)=(A_i\cdot v)(B_i\cdot v)\)
es la unión de dos rectas, \(\ker A_i\cup\ker B_i\), de modo que el conjunto
de ceros es una unión finita de subespacios proyectivos
\(\bigcup_{\sigma}\bigcap_i\ker\ell_i^{\sigma_i}\). Cada intersección se
calcula por rango exacto sobre \(\mathbb F_p\) y el cardinal de la unión sale
por inclusión–exclusión, contando un subespacio de dimensión \(d\) con
\([d]_p=(p^d-1)/(p-1)\), \([0]_p=0\). El coste es \(O(2^D)\), independiente
de \(p\): para el primo de Mersenne \(2^{127}-1\) una recta más un punto
aislado suman \(p+2=2^{127}+1\), y el mismo caso en \(p=5\) da \(7\). Las
leyes exactas cubren \(m=1\) independiente (\(2p+1\)), proporcional
(\(p+1\)) y forma nula (\(p^2+p+1\)); tres planos concretos sobre
\(\mathbb F_7\) no dejan ninguna raya. Un barrido determinista de \(540\)
casos coincide con la fuerza bruta en los \(540\), con cero fallos.

## Factorización de menores y frontera de \(\Delta_{\mathrm{ciclo}}\) `v2.18.0`: H_ZK_96

**H_ZK_96** explica por qué falla el atajo de las holonomías de árbol. Fijado
un árbol \(T\) y una cuerda \(c\), el menor \(V\times V\) de
\(T\cup\{c\}\) factoriza como
\(|\det M[T\cup\{c\}]|=|\text{peso colgante}(T,c)|\cdot|\text{defecto}(T,c)|\);
la \(\Delta_{\mathrm{ciclo}}\) ingenua ignora el peso colgante y puede ser un
divisor propio de la torsión. En el régimen unicyclico \(E=V\) no hay aristas
colgantes y la identidad sí vale. El contraejemplo mínimo está en el
`figura8` con \(\alpha=(-1,3,-1,1,2,3)\), \(\beta=(-1,3,3,2,-1,3)\):
torsión \(12\), SNF \([1,1,1,1,12]\), pero \(\Delta_{\mathrm{ciclo}}=6\)
para **los nueve** árboles de expansión, así que el fallo ni siquiera depende
del árbol. Un barrido de \(480\) redes da \(104\) coincidencias y \(376\)
fallos, \(301\) de ellos dependientes del árbol.

## Matroide ortogonal explícito y determinante apilada `v2.18.0`: H_ZK_97

**H_ZK_97** construye un \(A^*\) explícito y verificable a mano, la matriz
de ciclos fundamentales \(B\): se elige un árbol por búsqueda en anchura y
cada cuerda cierra su camino en el árbol. Con \(A\) la incidencia reducida,
el bloque certifica \(AB^{\mathsf T}=0\), que \(B\) es totalmente
unimodular (todos sus menores en \(\{-1,0,1\}\), comprobados con presupuesto
por rango) y la ley determinantal
\(|\det[A;B]|=\tau(G)\). Los cuatro no planares dan
\(\tau(K_5)=125\), \(\tau(K_6)=1296\), \(\tau(K_{3,3})=81\) y
\(\tau(K_{3,4})=432\), con controles planares como \(K_4\to16\),
\(W_4\to45\) y \(Q_3\to384\). Las formas de Gram \(AA^{\mathsf T}\) y
\(BB^{\mathsf T}\) comparten la torsión y cumplen la ley de unos
\(u_A+u_B=E-2k\). Un muestreo determinista de \(120\) grafos cierra con cero
fallos.

## Restricción cristalográfica y el 5 en \(\mathbb Z[\varphi]\) `v2.19.0`: H_ZK_98

**H_ZK_98** certifica la cota de Euler para grupos finitos de simetría:
si \(M\in\mathrm{GL}(d,\mathbb Z)\) tiene orden finito \(n\), entonces
\(\Phi_n\mid\chi_M\) y, por tanto, \(\phi(n)\le d\). La tabla construye
la matriz compañera de cada \(\Phi_n\) y comprueba el orden exacto por
potencias enteras: \(d=1\) admite \(\{1,2\}\); \(d=2,3\), los órdenes
cristalográficos \(\{1,2,3,4,6\}\); \(d=4,5\), \(\{1,2,3,4,5,6,8,10,12\}\);
\(d=6,7\), \(\{1,2,3,4,5,6,7,8,9,10,12,14,18\}\); y \(d=8\) añade
\(15,16,20,24,30\). El falsador es \(\Phi_5=x^4+x^3+x^2+x+1\): grado
\(4\), de modo que el orden \(5\) no cabe en \(d=2\) ni en \(d=3\), y sí
en \(d=4\). Un contraste de \(625\) matrices de \(\mathrm{GL}(2,\mathbb Z)\)
solo produce órdenes \(1,2,3,4,6\). El puente áureo
\(2\cos(72^\circ)=\varphi-1\) sitúa la aritmética del orden \(5\) en
\(\mathbb Z[\varphi]\).

## Gauss–Bonnet discreto y el 12 de los fullerenos `v2.19.0`: H_ZK_99

**H_ZK_99** escribe Gauss–Bonnet como una identidad entera:
\(\sum_v(6-\deg v)=6\chi\) en una superficie cerrada triangulada, y
\(\sum_f(6-|f|)=6\chi\) en el dual. Tetraedro, octaedro, icosaedro y
dodecaedro dan \(12\); el toro de Császár, con todos los grados iguales a
\(6\), da \(0\). En un fullereno tricúbico las caras hexagonales no
contribuyen, así que \(F_5=6\chi\): \(12\) en el dodecaedro y en el
\(C_{60}\), y \(0\) en el toro de \(8\) vértices. El \(600\)-cell tiene
\(f\)-vector \((120,720,1200,600)\), \(\chi(S^3)=0\) y enlace
icosaédrico; su \(2\)-esqueleto da \(\sum_v(6-\deg v)=-720\neq6\chi\),
la frontera que aportan las \(600\) celdas. La homología del toro de
Császár se reduce por Smith: \(b_0=1\), \(b_1=2\), \(b_2=1\), sin torsión.

## Módulo de frecuencias \(\mathbb Z[\varphi]^2\) y escisión por 5 `v2.19.0`: H_ZK_100

**H_ZK_100** certifica que \(\mathbb Z[\varphi]^2\cong\mathbb Z^4\) tiene
rango \(4\), no \(2\), y por tanto no es un retículo periódico. La matriz
de Fibonacci \(F=\begin{pmatrix}1&1\\1&0\end{pmatrix}\) tiene
\(\det F=-1\); \(N=F^2\) tiene \(\det N=1\), polinomio característico
\(x^2-3x+1\) y autovalores exactos \(\varphi^2=(1,1)\),
\(\varphi^{-2}=(2,-1)\) en \(\mathbb Z[\varphi]\). Como
\(\det(N-I)=-1\), \(N\) no tiene punto fijo entero. La identidad de
Cassini se verifica hasta \(n=20\). Para los \(23\) primos
\(3\le p\le97\), la exponenciación modular exacta da
\(N^{p-1}=I\) si \(p\equiv\pm1\ (5)\) y \(N^{p+1}=I\) si
\(p\equiv\pm2\ (5)\), con los órdenes observados (\(p=11\to5\),
\(p=19\to9\), \(p=3,7,13,17\) divisores de \(p+1\)).

## Anchura afín y puente de Legendre `v2.20.0`: H_ZK_101

**H_ZK_101** sustituye la cuenta clásica de Chevalley–Warning
\(2m_2+m_1-n_{\mathrm{priv}}\) por la anchura afinada
\(\delta=2m_2+\operatorname{rango}(M_{\mathrm{lin}})-n_{\mathrm{priv}}\),
que descuenta las filas lineales redundantes. Si \(\delta<0\), Ax–Katz da
\(p^{\lceil-\delta/2\rceil}\mid N\). El censo de \(5^6=15\,625\)
circuitos sobre \(\mathbb F_5\) con \(m=2\) restricciones, \(n_{\mathrm{priv}}=3\)
da \(96\) casos con \(\delta=0\), \(2\,185\) con \(\delta<0\), \(3\,465\)
con \(\delta_{\mathrm{rango}}<0\), \(1\,812\) exponentes exactos, \(24\)
testigos únicos —con mínimo \(\delta_{\mathrm{rango}}=1\)— y \(0\)
violaciones. Un circuito de colapso con dos lineales dependientes tiene
\(\delta=0\) clásico y \(\delta_{\mathrm{rango}}=-1\) afinado: \(45\)
testigos en \(p=5\) y \(91\) en \(p=7\). El puente de Legendre certifica
las cuatro equivalencias de \(x^2=5y^2\) con \((5/p)\), \(\varphi\) y
\(N^{(p+1)/2}=-I\) en los \(23\) primos \(3\le p\le97\); la versión
fuerte descarta divisores propios de \(p+1\). En los primos ZK, BN254,
BLS12-381, Mersenne-31 y KoalaBear son únicos; Goldilocks y BabyBear no.

## Cónicas afines y muro de género `v2.20.0`: H_ZK_102

**H_ZK_102** clasifica las cónicas afines por los rangos de \(Q_2\) y de
la matriz ampliada \(M_3\) y por el símbolo de Legendre de
\(\Delta=b^2-4ac\). En el caso liso vale
\(\#Z=p-(\Delta/p)\); el cono anisótropo es la única fila con un punto.
El censo exhaustivo cubre \(5^6=15\,625\) cónicas en \(p=5\) y
\(7^6=117\,649\) en \(p=7\), con \(0\) discrepancias; en \(p=7\) hay
\(6\,174\) conos. La rebanada \(a=1\) de \(p=7\) recorre \(7^5=16\,807\)
polinomios, también sin discrepancias. La unicidad coincide con el
criterio en \(1\,000\) casos de \(p=5\) y \(1\,029\) de la rebanada, con
\(0\) fallos. Dos cónicas lisas, no proporcionales y no tangentes pueden
tener un solo punto común: el testigo \(x^2+x+y=0\),
\(x^2+y^2+2=0\) en \((3,3)\) para \(p=5\), y \(x^2+y^2+1=0\) en
\((3,2)\) para \(p=7\), exhiben la estructura de Galois \(1+3\). El muro
real está en las cúbicas: \((p-1)^2>4p\) garantiza al menos dos puntos
afines para \(p\ge7\); en \(p=5\) el muro está vacío y
\(y^2=x^3+2x\) tiene un único punto.

## Canarios de flujo de Tutte `v2.20.0`: H_ZK_103

**H_ZK_103** certifica la identidad
\(N_G(p)=(-1)^{|E|-|V|+c}T_G(0,1-p)\) para los flujos nulos en ningún
lugar. La inclusión–exclusión por el complemento,
\(N_G(p)=\sum_{S\subseteq E}(-1)^{|S|}p^{|E\setminus S|-\operatorname{rango}(B_{E\setminus S})}\),
se contrasta con la enumeración bruta en los ocho grafos
\(B_3,C_3,C_4,K_{1,3},K_4,L_3,\text{Pata},W\) y los primos \(5,7,11,13\).
La versión ingenua que usa \(|S|-\operatorname{rango}(B_S)\) discrepa
exactamente en \(16\) casos —\(B_3,C_3,L_3,W\) en los cuatro primos—;
por ejemplo \(B_3/5\): \(-12\) frente a \(12\). El puente anula el flujo:
\(K_{1,3}\) y la Pata dan \(0\) en todos los primos, y en el censo
\(N_G(p)>0\) equivale a no tener puentes. La ley
\(\operatorname{rango}(B_F)=|V|-c(F)\) se comprueba en los \(272\)
subconjuntos de aristas por primo, con \(0\) fallos. Los recuentos de
referencia en \(p=5\) son \(K_4=24\), \(K_{1,3}=\text{Pata}=0\),
\(B_3=12\), \(L_3=64\), \(W=12\), \(C_3=C_4=4\).

## Frontera de modelado: \(\mathbb F_p\) frente a lift entero y `Quot`

Este repositorio no afirma dos cosas que el vocabulario de «dos espectros»
podría sugerir. Primera: sobre un cuerpo finito \(\mathbb F_p\) la torsión
entera no se observa. En \(\mathbb F_p\) la matriz de incidencia o el
jacobiano definen un espacio vectorial y su conúcleo es libre; solo
sobreviven el rango, la nulidad \(n-r\) y la redundancia \(m-r\). Los
divisores elementales y los primos resonantes pertenecen al **lift entero**
\(\mathbb Z\) (`H_ZK_71`, `H_ZK_81`); un cálculo en \(\mathbb F_p\) no los
decide.

Segunda: el eje `Quot` no está definido por el circuito. Para calcular un
complejo de Stanley–Reisner hay que declarar explícitamente un hipergrafo
cuyas aristas sean las **no-caras mínimas** (los subconjuntos mínimos
infeasibles o conflictos del modelo). Sin esa declaración, la lectura
homológica es una analogía de modelado, no un teorema del `.r1cs`. La
dualidad de Alexander identifica la cobertura por transversales con el
complejo dual y conserva los primos de torsión con el corrimiento de grado
de la UCT: cobertura y conflicto no son dos auditorías independientes.

El contrato tipado mínimo es `(modo, Sub, Quot)`, con `modo` en `"Fp"` o
`"Z"`. En `Quot`, el perfil de torsión se documenta como salto de rango:
`torsion_profile[p][i] = beta_i(F_p) - beta_i(Q)`, que cuenta los sumandos
`p`-primarios en `H_i` y `H_{i-1}` por la UCT y **no** distingue `Z/p` de
`Z/p^k`; el exponente exige la SNF entera por grado. `H_DOS_COMPLEJOS`
nombra esta frontera; `H_PROYECCION_TIPADA` permanece estacionada hasta
disponer de una tabla 0/1 real.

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
  esquema `auditoria-circuitos-fp/recibo-v220`.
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
`v3` (`0.3.0`) con la sección adicional `nullstellensatz`, el esquema
`v4` (`0.4.0`) con `implicacion` y `obstruccion_p_adica`, y el esquema
`v5` (`0.5.0`) con `circuitos_binarios` y su parser `.r1cs`/`.sym` propio, y
el esquema `v6` (`0.6.0`) que añade el cociente algebraico `H_ZK_11`, el
`.wtns` v2 y la colisión modular del comparador `H_ZK_12`, el esquema `v7`
(`0.7.0`) con los operadores de multiplicación `H_ZK_13` y la eliminación
composicional `H_ZK_14`, y el esquema `v8` (`0.8.0`) con el radical de
Jacobson por traza de Dickson `H_ZK_15` y la equivalencia bilateral de
frontera `H_ZK_16`, el esquema `v9` (`0.9.0`) con la saturación exacta y
sus cofactores `H_ZK_17` y la función, polinomio y multiplicidad de
Hilbert–Samuel afines `H_ZK_18`, y el esquema `v10` (`1.0.0`) con la
intersección/decomposición y el Nullstellensatz fuerte `H_ZK_19` y las
sizigias y la poda certificada de restricciones `H_ZK_20`, y el esquema
`v11` (`1.1.0`) con la descomposición primaria por la salida y la resolución
truncada `H_ZK_21` y la poda algebraica end-to-end de `.r1cs` `H_ZK_22`, y el
esquema `v12` (`1.2.0`) con la homología de Koszul y la fibra de Noether
`H_ZK_23` y la auditoría binaria de ambigüedad de salida `H_ZK_24`, y el
esquema `v13` (`1.3.0`) con el lugar discriminante de Noether `H_ZK_25` y el
blindaje constructivo de `IsZero` y la composición de dos módulos `H_ZK_26`,
y el esquema `v14` (`1.4.0`) con el jacobiano formal y el criterio de
suavidad de Zariski `H_ZK_27` y la composición de cadenas de `k >= 2`
módulos `H_ZK_28`, y el esquema `v15` (`1.5.0`) con el cono tangente, la
multiplicidad de Samuel y la ramificación diferencial `H_ZK_29` y el DAG
R1CS con abanico, culpables locales y corte mínimo de blindaje `H_ZK_30`, y
el esquema `v16` (`1.6.0`) con la conservación de energía Tellegen–Joule, la
simetría trifásica y el colapso de tensión `H_ZK_31` y la micro-red de
energía en R1CS binario `H_ZK_32`, y el esquema `v17` (`1.7.0`) con el
principio variacional de Thomson, las corrientes circulantes y la
bifurcación silla-nodo `H_ZK_33` y el flujo de malla Thomson en R1CS binario
`H_ZK_34`, y el esquema `v18` (`1.8.0`) con la transformación de Kennelly, la
reducción de Kron y la regularidad `S_Delta` `H_ZK_35` y la condensación
Δ–Y en R1CS binario `H_ZK_36`, y el esquema `v19` (`1.9.0`) con la
factorización de Symanzik–Kirchhoff, la dualidad plana de Whitney y la
resonancia de Schur `H_ZK_37` y la red K4 de Schur en R1CS binario
`H_ZK_38`, y el esquema `v20` (`2.0.0`) con el polinomio bivariado de
Tutte, la dualidad de Whitney por sistemas de rotación y los flujos nulos
en ningún lugar sobre \(\mathbb F_p\) `H_ZK_39` y la auditoría binaria de
esos flujos en R1CS `H_ZK_40`, y el esquema `v21` (`2.1.0`) con el polinomio
cromático, la dualidad planar coloración–flujo \(P_G(q)=q\,F_{G^*}(q)\)
`H_ZK_41` y la coloración propia en R1CS `H_ZK_42`, y el esquema `v22`
(`2.2.0`) con la fiabilidad de todas las terminales \(R_G(p)\) `H_ZK_44` y
la conectividad de todas las terminales en R1CS `H_ZK_45`, y el esquema
`v23` (`2.3.0`) con los flujos sin ceros \(F_G(k)\) `H_ZK_47`, el flujo mod 4
en R1CS `H_ZK_48` y el kit portátil de auditoría `H_ZK_49`, y el esquema `v24`
(`2.4.0`) con la partición de Potts/Fortuin–Kasteleyn \(Z_G(q,v)\) `H_ZK_50`,
las orientaciones acíclicas de \(K_4\) en R1CS `H_ZK_51` y la auditoría por
lotes `H_ZK_52`, y el esquema `v25` (`2.5.0`) con el invariante \(\beta\) de
Crapo y las orientaciones bipolares `H_ZK_53`, el circuito bipolar de \(K_4\)
en R1CS `H_ZK_54` y las familias de falla del kit y del lote `H_ZK_55`, y el
esquema `v26` (`2.6.0`) con la derivada cromática del invariante \(\beta\)
`H_ZK_56`, la fijación de calibre \(Z_2\) `H_ZK_57` y el perfil estructural
del kit `H_ZK_58`, y el esquema `v27` (`2.7.0`) con el polinomio de flujos
nulos en ningún lugar y su dualidad cromática `H_ZK_59`, el flujo sobre
\(V_4\) en R1CS binario `H_ZK_60` y el rango jacobiano exacto con los grados
de libertad locales `H_ZK_61`.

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
* El parser `.r1cs` valida la estructura del formato, no la semántica del
  programa Circom que lo generó. Un archivo bien formado puede codificar un
  circuito incorrecto.
* La colisión y la unicidad se certifican sobre el modelo binario parseado y
  su primo; no son una prueba de *soundness* del protocolo zk-SNARK completo.
* La dimensión del cociente se certifica desde \(\mathrm{LM}(G)\) y una base
  estándar explícita. La cota `LIMITE_BASE_ESTANDAR = 200000` acota el coste;
  si se supera, el estado es `presupuesto_agotado`, no una dimensión fingida.
  `dimension_positiva` significa que falta una potencia pura y el cociente no
  es finito; no se confunde con no haber terminado.
* La unicidad `unico_algebraico_global` con \(\dim=1\) es sobre
  \(\overline{\mathbb F_p}^k\). Es más fuerte que enumerar \(\{0,1\}^n\), pero
  presupone que la base de Gröbner publicada es completa y que el modelo
  R1CS captura el circuito.
* El parser `.wtns` valida estructura y compatibilidad con el `.r1cs`, no la
  procedencia del archivo. Un `.wtns` bien formado puede ser de otro circuito
  si coincide el número de cables y el primo; la comprobación
  \((Aw)\circ(Bw)=Cw\) es la que detecta ese caso.
* La colisión modular del comparador es una instancia explícita de
  desbordamiento; no se afirma que todo `LessThan` vulnerable tenga
  exactamente ese par de testigos.
* La saturación `H_ZK_17` certifica \(I:f^\infty\) con exponente mínimo y
  cofactores buscados hasta `LIMITE_EXPONENTE_SATURACION` (64). Si no aparece
  un exponente dentro de esa cota, el caso se rechaza con
  `presupuesto_agotado`; no se publica una saturación parcial.
* El exponente mínimo y los cofactores son relativos a los generadores
  declarados de \(I\); otra base del mismo ideal puede requerir otros
  cofactores.
* La multiplicidad de Hilbert–Samuel `H_ZK_18` se calcula a partir de la base
  `grlex` y de la ventana de estabilización medida. La cota
  `LIMITE_MONOMIOS_HILBERT` (400000) y `LIMITE_GRADO_HILBERT` (64) acotan el
  coste; al superarlas el estado es `presupuesto_agotado`.
* `e(R/I)` coincide con \(\dim_{\mathbb F_p}R/I\) solo en dimensión \(0\); en
  dimensión positiva mide el crecimiento asintótico y no el número de puntos.
* La intersección `H_ZK_19` usa eliminación de bloques y presupuesto
  determinista de Buchberger; si el ideal aumentado no cierra dentro de
  `MAX_PASOS_GROEBNER`, el caso se rechaza, no se publica una base parcial.
* La descomposición certifica el menor exponente dentro de la lista declarada
  \((1,2,3)\); no demuestra que no exista otro exponente fuera de esa lista.
* El radical exacto `H_ZK_19` se limita a dimensión \(0\) y a primos
  \(p\ge3\). En dimensión positiva el certificado se rechaza explícitamente.
* El Nullstellensatz fuerte busca el exponente \(r\) hasta
  `LIMITE_EXPONENTE_RADICAL` (64). Si no aparece, el estado es
  `presupuesto_agotado`; no se concluye \(g\notin\sqrt I\).
* Las sizigias `H_ZK_20` son las generadas por los S-polinomios de la base
  reducida declarada. El certificado verifica que cada una se anula, pero no
  afirma que ese conjunto sea una base mínima de todo el módulo de sizigias.
* La poda `H_ZK_20` elimina generadores redundantes de mayor a menor índice y
  conserva el ideal; no garantiza que el sistema podado sea mínimo en otro
  sentido ni reduce el grado de las restricciones restantes.
* La invariancia de la poda se mide con la ventana de Hilbert declarada. Si la
  ventana no estabiliza dentro de las cotas, el estado es
  `presupuesto_agotado`.
* La descomposición primaria `H_ZK_21` exige que el polinomio mínimo de la
  salida se descomponga por completo en \(\mathbb F_p\) (\(q_0=1\)) y que la
  salida separe las componentes; si no, el caso se rechaza en lugar de
  publicar una descomposición parcial. El grado del mínimo se limita a 8 y
  cada radical a dimensión \(0\). La intersección se certifica por
  cofactores, pero no se afirma que las \(Q_i\) sean irredundantes ni que la
  descomposición sea única.
* Las segundas sizigias `H_ZK_21` son las de cada primera sizigia por
  separado. El complejo truncado no se presenta como resolución libre mínima
  ni como cálculo de \(\operatorname{Tor}\).
* La poda binaria `H_ZK_22` conserva el ideal y los invariantes con
  \(w_0-1\), pero no minimiza cables ni el coste del testigo, y no valida el
  `.sym` contra un programa Circom fuente; la igualdad de ideales depende de
  que Buchberger cierre dentro de `MAX_PASOS_GROEBNER`.
* La homología de Koszul `H_ZK_23` se refiere a la sucesión de generadores
  declarada; \(H_1=0\) con \(c=\operatorname{codim}I\) certifica intersección
  completa para esa sucesión, no para otra base del mismo ideal. Si
  Buchberger agota `MAX_PASOS_GROEBNER`, no se publica una dimensión parcial.
* La fibra de Noether `H_ZK_23` se especializa en un \(u_0\) concreto. La
  independencia algebraica de \(U\) no implica planitud global: la igualdad
  \(e(R/I_{u_0})=e(R/I)\) se mide en ese punto y las fronteras no planas se
  publican como tales, sin extrapolar la coincidencia.
* La auditoría binaria `H_ZK_24` decide ambigüedad relativa a las variables
  públicas y a la salida declaradas. La forja es una demostración controlada
  sobre los fixtures `IsZero` del corpus: no es un ataque a un circuito de
  terceros ni una prueba de *soundness* del R1CS o del zk-SNARK. El
  eliminador y su base dependen de que Buchberger cierre dentro del
  presupuesto; si no, el caso se rechaza en vez de clasificarse.
* El discriminante de Noether `H_ZK_25` se calcula respecto de un conjunto
  libre \(U\) concreto y de la base de bloques \(W>U\). Si otro \(U\) admite
  otro lugar, se recertifica; el \(\Delta\) publicado no es invariante del
  ideal. Cuando \(\Delta\) es constante (por ejemplo `num2bits3` y
  `mux1_aritmetico`) no hay lugar singular sobre \(\mathbb F_p\) y se declara
  frontera. La finitud genérica se exige por potencias puras presentes en la
  base; si faltan, el conjunto se rechaza con
  `finitud_generica`.
* El blindaje `H_ZK_26` supone que el circuito ya contiene las restricciones
  \(w_{\mathrm{out}}^2=w_{\mathrm{out}}\) y \(w_{\mathrm{in}}w_{\mathrm{out}}=0\);
  si no, se rechaza. El levantamiento \(w_{\mathrm{in}}=0\) solo es válido
  cuando el testigo original tiene \(w_{\mathrm{out}}=1\); el caso
  \((0,0)\) se rechaza con `FormatoWtnsInvalido`.
* La composición `H_ZK_26` identifica cables de dos módulos concretos. La
  frontera debe ser consistente (mismo valor en ambos testigos); si no, se
  rechaza con `RC 1`. La clasificación del compuesto es relativa a la salida
  en el cable 1 y a las públicas declaradas, y hereda el presupuesto de
  Buchberger del auditor binario.
* El cono tangente `H_ZK_29` se calcula en el punto racional medido y con la
  base de generadores declarada; otro punto exige recalcular la traslación.
  La multiplicidad de Samuel es el grado del cono solo en dimensión \(0\); en
  dimensión positiva se publica como crecimiento asintótico. El número de
  ramas se certifica como grado del radical únicamente cuando el cono es
  cero-dimensional; en otro caso se marca `num_ramas_certificado = False` y
  no se presenta como recuento exacto. La lectura `etale` se refiere a la
  proyección declarada en `vars_base`, no a una propiedad global del morfismo.
* El DAG `H_ZK_30` fusiona cables por nombre o índice dentro de cada módulo y
  exige que cada cable de destino tenga una sola fuente; el abanico solo se
  admite en las fuentes. No se reordenan módulos para romper un ciclo: un
  ciclo se rechaza. Los `culpables` son vulnerabilidades locales del módulo
  aislado; el `corte_minimo` se busca sobre esos culpables con la semántica
  `out = witness_out`, así que puede no ser mínimo para otra familia de
  blindajes. Un culpable puede quedar `enmascarado` porque las públicas ya
  fijan la salida, no porque se haya parcheado el módulo.
* La malla de Thomson `H_ZK_33` es lineal y de cuatro nudos y cinco aristas;
  los circulantes se exhiben para los dos ciclos declarados y la equivalencia
  Thomson–KVL se certifica por rangos en \(\mathbb F_p\), no sobre los reales.
  La bifurcación silla-nodo se mide en los cuatro puntos \((P,Q)\)
  declarados; no se recorre la curva entera ni se decide la estabilidad
  dinámica del punto de operación.
* El flujo de malla `H_ZK_34` certifica la forja con el testigo que encuentra
  el auditor dentro del presupuesto de Buchberger sobre los cables
  declarados; no prueba *soundness* del circuito. La multiplicidad de Samuel
  4 depende de las cinco variables auxiliares \(S_e\); sin ellas la malla sin
  KVL tiene multiplicidad 2. El `.wtns` forjado se valida por forma,
  reparseo y satisfacción, no por procedencia Circom.
* La transformación de Kennelly `H_ZK_35` se certifica en \(\mathbb F_p\) y
  sobre el ideal simbólico, no sobre los reales; el recibo no afirma que una
  red física sea positiva definida. La forja conserva \(S\) y las corrientes
  y cambia \(T\); la identidad \(SR_a-R_{ab}R_{ca}\) la separa, pero no se
  prueba que toda forja de esa familia la viole. La regularidad `S_Delta` se
  decide en los tres puntos declarados y la lectura `etale` se refiere a la
  proyección a \((R_{ab},R_{bc},R_{ca})\), no a una propiedad global.
* La condensación Δ–Y `H_ZK_36` certifica la forja \((1/2,1/2,1/2)\) con
  potencia 331 y diferencia 225 dentro del presupuesto de Buchberger; no
  prueba *soundness* del circuito. La multiplicidad 7 del modelo vulnerable
  depende de los tres productos y del inverso auxiliares; la sellada tiene
  multiplicidad 1. El `.wtns` forjado se valida por reparseo y satisfacción,
  no por procedencia Circom.
* La factorización de Symanzik–Kirchhoff y la dualidad de Whitney `H_ZK_37`
  se deciden sobre \(\mathbb Q\) y \(\mathbb F_p\) para grafos pequeños
  (\(K_4\), prisma triangular y \(K_5\) menos una arista). La dualidad se
  certifica con los sistemas de rotación declarados; no se decide la
  planaridad de una presentación arbitraria ni se cubren grafos no planos.
  La resonancia se lee como dimensión del núcleo; no se interpreta como
  ataque criptográfico al SNARK que envuelva la red.
* El polinomio cromático `H_ZK_41` se obtiene por especialización del de
  Tutte y se contrasta por fuerza bruta en \(q\le5\) sobre los siete grafos
  canónicos; el número cromático se calcula por dos vías en ese mismo rango.
  La dualidad \(P_G(q)=q\,F_{G^*}(q)\) se verifica coeficiente a coeficiente
  solo en los cinco pares planos con sistema de rotación declarado; no se
  decide la planaridad de una presentación arbitraria ni se cubren grafos no
  planos, y la pata con puente queda fuera de la dualidad. El puente de
  Wheatstone se certifica como autodual con el embedding declarado; no se
  decide si otro embedding da un dual distinto.
* La coloración propia en R1CS `H_ZK_42` decide la pertenencia de
  \((c_u-c_v)d_{uv}-1\) por coincidencia polinómica normalizada o envolvente
  lineal exacta, no con una base de Gröbner de once variables. La
  codificación fuerza \(c_u\ne c_v\) en el cuerpo del circuito; sobre
  \(\mathbb F_p\) de BN254 el conteo de coloraciones es exacto por la forma
  cerrada \(p(p-1)(p-2)(p-3)\), no por enumeración. El `.wtns` forjado se
  valida por forma, reparseo y satisfacción, no por procedencia Circom, y no
  se prueba *soundness* del circuito.
* La red K4 de Schur `H_ZK_38` decide la pertenencia de Bézout por
  coincidencia polinómica normalizada o envolvente lineal exacta, no con una
  base de Gröbner de veinte variables; es una comprobación suficiente y
  conservadora. La vulnerabilidad exhibida es maleabilidad del testigo
  interno invisible en los puertos, no un cambio de potencia en la frontera,
  y no se prueba *soundness* del circuito. El `.wtns` fantasma se valida por
  reparseo y satisfacción, no por procedencia Circom.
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
src/auditoria_fp/r1cs_binario.py    parser/serializador iden3 .r1cs v1, .sym y .wtns v2
src/auditoria_fp/cociente.py        dimensión del cociente y base estándar (H_ZK_11)
src/auditoria_fp/stickelberger.py   matrices de multiplicación y Krull (H_ZK_13)
src/auditoria_fp/eliminacion.py     eliminación por bloques y cofactores (H_ZK_14)
src/auditoria_fp/jacobson.py        traza de Dickson, radical e idempotentes (H_ZK_15)
src/auditoria_fp/equivalencia.py    equivalencia bilateral de frontera (H_ZK_16)
src/auditoria_fp/saturacion.py      saturación de Rabinowitsch y cofactores (H_ZK_17)
src/auditoria_fp/hilbert.py         Hilbert afín, polinomio y multiplicidad (H_ZK_18)
src/auditoria_fp/radical.py         intersección, descomposición y Nullstellensatz fuerte (H_ZK_19)
src/auditoria_fp/sizigias.py        sizigias y poda certificada de restricciones (H_ZK_20)
src/auditoria_fp/primaria.py        descomposición primaria por la salida (H_ZK_21)
src/auditoria_fp/koszul.py          homología de Koszul y fibra de Noether (H_ZK_23)
src/auditoria_fp/discriminante.py   lugar discriminante de Noether y fibras planas (H_ZK_25)
src/auditoria_fp/jacobiana.py       jacobiano formal, dimension tangente y Sing(I) (H_ZK_27)
src/auditoria_fp/energia_red.py     Tellegen-Joule, trifasico y colapso de tension (H_ZK_31)
src/auditoria_fp/thomson_malla.py   Thomson, circulantes y silla-nodo de carga (H_ZK_33)
src/auditoria_fp/kron_kennelly.py   Kennelly, Kron, condensacion y S_Delta (H_ZK_35)
src/auditoria_fp/simanzik_whitney.py  Symanzik-Kirchhoff, dualidad y Schur (H_ZK_37)
src/auditoria_fp/tutte.py           Tutte, Whitney, flujos F_p y cromatico (H_ZK_39, H_ZK_41)
src/auditoria_fp/r1cs_binario.py    parser/serializador .r1cs, cadenas y DAG (H_ZK_28, H_ZK_30)
src/auditoria_fp/circuitos_binarios.py  gadgets BN254, colision y unicidad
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
python3 -B auditoria_fp.py --exportar-fixtures --directorio fixtures
python3 -B auditoria_fp.py --inspeccionar fixtures/less_than3_blindado_bn254.r1cs \
    --sym fixtures/less_than3_blindado_bn254.sym \
    --wtns fixtures/less_than3_blindado_bn254.wtns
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
