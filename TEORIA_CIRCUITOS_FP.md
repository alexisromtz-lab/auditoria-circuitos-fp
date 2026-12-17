# Teoría de circuitos R1CS sobre \(\mathbb F_p\)

Este documento fija las definiciones, las proposiciones que el código
certifica y las fronteras que el código no cruza. La versión es `2.20.0`.

## 1. Circuito y testigo

Sea \(p\) primo y \(w\in\mathbb F_p^n\). La variable \(w_0\) es la constante
fijada a \(1\); las primeras `n_pub` variables son públicas y el resto,
privadas. Un circuito es una familia finita de restricciones

\[
F_k(w)=(A_k\cdot w)(B_k\cdot w)-C_k\cdot w=0,
\qquad A_k,B_k,C_k\in\mathbb F_p^n.
\]

Un testigo válido es un \(w\) que anula todas las \(F_k\). Dos testigos son
una **colisión** si ambos son válidos, tienen el mismo vector público y
difieren en alguna variable privada.

## 2. Dimensión tangente

El jacobiano de \(F_k\) es

\[
J_k(w)=(B_k\cdot w)\,A_k+(A_k\cdot w)\,B_k-C_k .
\]

Sea \(J^{\mathrm{priv}}(w)\) la submatriz de columnas privadas, de tamaño
\(m\times n_{\mathrm{priv}}\). Su rango \(r\) se calcula con eliminación de
Gauss exacta sobre \(\mathbb F_p\). La **dimensión tangente** es

\[
d_{\tan}=n_{\mathrm{priv}}-r.
\]

Es un dato local en \(w\). No es, por sí solo, una decisión sobre el número
global de soluciones.

## 3. Desarrollo de segundo orden

Para \(v\in\mathbb F_p^n\) y \(t\in\mathbb F_p\),

\[
F_k(w+tv)=F_k(w)
+t\bigl[(B_k\cdot w)(A_k\cdot v)+(A_k\cdot w)(B_k\cdot v)-C_k\cdot v\bigr]
+t^2 (A_k\cdot v)(B_k\cdot v).
\]

Si \(F(w)=0\), \(J^{\mathrm{priv}}(w)v^{\mathrm{priv}}=0\) y
\((A_k\cdot v)(B_k\cdot v)=0\) para toda \(k\), entonces
\(F(w+tv)=0\) para todo \(t\). Si además \(v\) tiene coordenadas públicas
nulas, \(w+v\) es una colisión.

**Recíproco falso.** Si \(Jv=0\) pero existe \(k\) con
\((A_k\cdot v)(B_k\cdot v)\neq0\), entonces
\(F_k(w+tv)=t^2 c\) y la recta solo corta la variedad en \(t=0\). Sobre un
cuerpo no hay nilpotentes que absorban ese término de segundo orden.

Ejemplo: \(F(b_0,b_1)=b_0b_1-1\) en \(w=(1,1)\). El jacobiano es
\((1,1)\), la dirección nula es \(v=(1,-1)\), pero el segundo orden es
\((1)(-1)=-1\neq0\). La recta \((1+t,1-t)\) no está contenida en la
variedad. Sin embargo, la variedad sí tiene otras soluciones, como
\((2,51)\) con \(2\cdot51=102\equiv1\pmod{101}\). Una dirección nula es
condición suficiente para una recta de soluciones, no condición necesaria
para que exista una colisión global.

## 4. Decisión exacta en el caso lineal

Si en cada restricción a lo sumo uno de \(A_k,B_k\) tiene soporte en
variables privadas, entonces \(F_k\) es afín en las privadas. Fijado el
vector público, el sistema es \(Mx=b\). Sea \(s\) el rango de \(M\) y
\(n_{\mathrm{priv}}\) el número de incógnitas.

* Si el sistema es incompatible: no hay testigo.
* Si es compatible y \(s=n_{\mathrm{priv}}\): solución única sobre
  \(\mathbb F_p\) para ese vector público.
* Si es compatible y \(s<n_{\mathrm{priv}}\): hay una variedad afín de
  dimensión \(n_{\mathrm{priv}}-s>0\); se exhibe una segunda solución.

Esta decisión es global sobre \(\mathbb F_p\) para el vector público fijado.
La condición estructural es suficiente, no necesaria: una representación
cuadrática podría comportarse como lineal en un público concreto y el código
la enviaría a la rama tangente.

## 5. Decisión exacta por dominio finito

Si se declara \(D=\prod_j D_j\subseteq\mathbb F_p^{n_{\mathrm{priv}}}\)
para todas las privadas y \(\prod_j|D_j|\le 200000\), se enumeran todas las
combinaciones. El recuento de soluciones válidas con el público fijado es un
certificado:

* 0 soluciones: `sin_solucion`.
* 1 solución: `unico_global` **relativo a \(D\)**.
* 2 o más: `colision`, con dos testigos exhibidos.

Si \(D_j=\mathbb F_p\) para toda \(j\), el certificado es global sobre
\(\mathbb F_p\), pero el coste es \(p^{n_{\mathrm{priv}}}\). Enumerar
\(\{0,1\}^k\) no dice nada sobre el resto de \(\mathbb F_p\).

## 6. Unicidad algebraica por bases de Gröbner

Fijado el vector público, las restricciones privadas generan un ideal
\(I\subseteq\mathbb F_p[x_1,\dots,x_k]\). Se calcula su base de Gröbner
reducida \(G\) para el orden lexicográfico con \(x_1>\cdots>x_k\), mediante
el algoritmo de Buchberger con presupuesto determinista de 20000 pasos.

Si

\[
G=[x_1-a_1,\dots,x_k-a_k],
\]

entonces \(I=(x_1-a_1,\dots,x_k-a_k)\) es maximal y su variedad es
exactamente \(\{(a_1,\dots,a_k)\}\). Esto certifica unicidad en todo
\(\mathbb F_p^k\) **sin enumerar** \(\mathbb F_p^k\). El código comprueba tres
cosas antes de aceptar el certificado:

1. que \(G\) es una base de Gröbner (todos los \(S\)-polinomios reducen a
   cero);
2. que \(G\) es reducida (mónicos y sin monomios divisibles por el término
   principal de otro elemento);
3. que la solución extraída coincide con las coordenadas privadas del testigo
   base.

El rango jacobiano no interviene en esta decisión. Un jacobiano singular no
impide que el ideal sea maximal, y un jacobiano de rango completo no garantiza
que lo sea.

## 7. Unicidad aritmética en \(\mathbb F_p\)

Una base reducida puede no ser \([x_i-a_i]\) y, aun así, tener una única
solución en \(\mathbb F_p\). Sea \(g(x)\) el eliminante univariado de \(I\)
respecto de la última variable. El número de raíces distintas en
\(\mathbb F_p\) de \(g\) es el grado de

\[
h(x)=\gcd\bigl(g(x),\,x^p-x\bigr).
\]

El código calcula \(h\) sin construir \(x^p-x\), mediante exponenciación
modular \(x^p\bmod g\). Si \(h\) es lineal, hay exactamente una raíz
\(a\in\mathbb F_p\); se sustituye \(x_k=a\), se recalcula el ideal y se
resuelve triangularmente hacia atrás. El certificado se llama
`unico_aritmetico_fp` y afirma unicidad en \(\mathbb F_p\), **no** en
\(\overline{\mathbb F_p}\).

Ejemplo: \(g(x)=x^3-3x^2-2x+6\) sobre \(\mathbb F_{101}\) tiene tres raíces
algebraicas, pero

\[
\gcd\bigl(g(x),x^{101}-x\bigr)=x-3,
\]

así que solo \(x=3\) está en \(\mathbb F_{101}\). La solución completa es
\((27,9,3)\) en el orden de eliminación.

## 8. Colisiones en variedades de dimensión positiva

Cuando la dimensión tangente es positiva, la variedad no es un punto aislado.
Una dirección nula \(d\) solo produce una recta de soluciones si el segundo
orden se anula para todas las restricciones. Si no, la recta tangente es
insuficiente, pero puede haber colisiones en otra componente.

El certificado `eliminacion_curva` corta la variedad con una ecuación lineal
\(x_c=\lambda\), calcula la base de Gröbner del ideal aumentado y extrae las
raíces del eliminante. Cada raíz produce un testigo candidato que se valida
contra el circuito original; si es distinto del testigo base y conserva el
vector público, se exhibe como colisión.

Ejemplo: la cónica

\[
u^2+v^2\equiv1\pmod{101}
\]

con \(w^*=(1,0)\). La dirección tangente es \(d=(0,1)\), y el segundo orden
es

\[
Q(d,d)=d_v^2=1\not\equiv0.
\]

La recta tangente no está contenida en la cónica. Al cortar por \(u=0\)
queda \(v^2-1=(v-1)(v+1)\), con raíces \(\{1,100\}\). El testigo
\((u,v)=(1,0)\) y el testigo \((u,v)=(1,100)\) son válidos, tienen el mismo
vector público y difieren en la variable privada \(v\): hay colisión.

## 9. Búsqueda incompleta de colisiones cuadráticas

Sin dominio acotado, para \(d_{\tan}>0\) se calcula una base del núcleo de
\(J^{\mathrm{priv}}(w)\). Se prueban los vectores de la base y sus sumas
por pares. Si alguno cumple la condición de segundo orden de la sección 3,
se exhibe una colisión. Si ninguno la cumple, el resultado es
`no_decidido`: no se afirma unicidad ni inexistencia.

## 10. Hensel univariado

Sea \(f\in\mathbb Z[x]\), \(p\) primo y \(k\ge1\). Si
\(f(a)\equiv0\pmod p\) y \(f'(a)\not\equiv0\pmod p\), existe una única
\(b\pmod{p^k}\) con \(b\equiv a\pmod p\) y \(f(b)\equiv0\pmod{p^k}\).

La inducción usa

\[
f(a+tp^j)\equiv f(a)+tp^j f'(a)\pmod{p^{j+1}},
\]

donde \(f(a)\) es múltiplo de \(p^j\). Como \(f'(a)\) es invertible módulo
\(p\), existe un único \(t\pmod p\) que anula la congruencia en cada paso.

Si \(f'(a)\equiv0\pmod p\), el levantamiento puede no existir o no ser
único. Ejemplo canónico:

\[
f(x)=(x-a)^2,\qquad f(a+tp)=t^2p^2\equiv0\pmod{p^2}
\]

para todo \(t\in\{0,\dots,p-1\}\). Hay exactamente \(p\) raíces módulo
\(p^2\). En general, \((x-a)^2\equiv0\pmod{p^k}\) tiene
\(p^{\lfloor k/2\rfloor}\) soluciones.

Este es el punto donde el anillo \(\mathbb Z/p^k\mathbb Z\) se separa de un
cuerpo: allí sí hay nilpotentes, y una raíz doble no se comporta como una
raíz simple.

## 11. Hensel multivariado

Sea \(F=(F_1,\dots,F_k):\mathbb Z^k\to\mathbb Z^k\) y
\(F(w^*)\equiv0\pmod p\). El jacobiano es
\(J(w^*)_{ij}=\partial F_i/\partial x_j(w^*)\).

Si \(\det J(w^*)\not\equiv0\pmod p\), el teorema de Hensel multivariado
garantiza un único \(w\pmod{p^e}\) con \(w\equiv w^*\pmod p\) y
\(F(w)\equiv0\pmod{p^e}\). El código levanta dígito a dígito: en el paso
\(r\), escribe \(w=w_r+p^r u\), evalúa \(F(w_r)\) módulo \(p^{r+1}\) y
resuelve

\[
J(w_r)\,u\equiv -\frac{F(w_r)}{p^r}\pmod p ,
\]

donde \(J(w_r)\) es invertible módulo \(p\). El recibo verifica el resultado
evaluando el sistema completo módulo \(p^e\).

Si \(\det J(w^*)\equiv0\pmod p\), el levantamiento puede no existir o no ser
único. Ejemplo:

\[
F_1=x^2,\qquad F_2=y-x.
\]

En \(\mathbb F_{101}^2\) la única solución es \((0,0)\). Sin embargo, módulo
\(p^2=10201\), todo

\[
(x,y)=(101t,101t),\qquad t=0,\dots,100,
\]

anula el sistema: \(x^2=101^2t^2\equiv0\) e \(y-x=0\). Hay \(p=101\)
**testigos fantasma** que colapsan a la misma solución módulo \(p\), pero son
distintos módulo \(p^2\). El recibo los enumera y comprueba la anulación; no
los confunde con soluciones distintas módulo \(p\).

## 12. Insatisfacibilidad por Nullstellensatz efectivo

Sea \(I=\langle f_1,\dots,f_m\rangle\subseteq\mathbb F_p[x_1,\dots,x_k]\) el
ideal de las restricciones privadas con el vector público fijado. El teorema
de los ceros de Hilbert, en su forma débil y efectiva sobre un campo, da

\[
V(I)=\varnothing\ \text{en }\overline{\mathbb F_p}^{\,k}
\iff 1\in I
\iff \exists\,h_1,\dots,h_m\in\mathbb F_p[x]:
\sum_{i=1}^m h_i f_i=1.
\]

El recibo `v3` publica los \(f_i\), los cofactores \(h_i\) y el estado. La
comprobación del auditor es una sola identidad polinomial:

\[
\sum_{i=1}^m h_i f_i \equiv 1 \pmod p,
\]

que se evalúa multiplicando y sumando coeficientes. El auditor **no vuelve a
ejecutar Buchberger** para aceptar el certificado. La construcción interna usa
`buchberger_con_filas`, una variante que asocia a cada elemento \(g_j\) de la
base una fila \(r_j\) con

\[
g_j=\sum_{i=1}^m r_{j,i}\,f_i .
\]

Los generadores nulos conservan su índice (la fila inicial es la identidad de
tamaño \(m\)), de modo que la correspondencia con la lista de entrada es
exacta. La reducción de colas también resta múltiplos de fila, así que el
cofactor de \(1\) que aparece al final sigue representando la identidad y no
solo una combinación módulo la base.

Los estados son mutuamente excluyentes:

| Estado | Significado |
|---|---|
| `insatisfacible_clausura` | \(1\in I\) y la identidad se verifica |
| `sin_solucion_fp_sin_certificado` | no hay raíz en \(\mathbb F_p\), pero \(1\notin I\) |
| `presupuesto_agotado` | Buchberger no cerró dentro del límite |
| `satisfacible` | se exhibe al menos una solución en \(\mathbb F_p\) |
| `indeterminado` | el ideal no es cero-dimensional o no se pudo triangular |

La frontera es asimétrica. \(1\in I\) implica que no hay solución ni en
\(\mathbb F_p\) ni en ninguna extensión. El recíproco es falso:
\(x^2-2\) sobre \(\mathbb F_{101}\) no tiene raíz en \(\mathbb F_{101}\), pero
sí en \(\mathbb F_{101^2}\); su ideal no es \((1)\) y no admite cofactores.
Ese caso se declara `sin_solucion_fp_sin_certificado`, no
`insatisfacible_clausura`. Si se agota el presupuesto determinista, el estado
es `presupuesto_agotado` y no se publica una base parcial como definitiva.

## 13. Pertenencia a ideal y radical (H_ZK_8)

Sea \(I=\langle f_1,\dots,f_m\rangle\subseteq\mathbb F_p[x_1,\dots,x_k]\) y
\(g\in\mathbb F_p[x]\). Se quieren certificar las dos relaciones

\[
g\in I
\qquad\text{y}\qquad
g\in\sqrt I
=\{\,h:\ h^r\in I\text{ para algún }r\ge1\,\}.
\]

La pertenencia al ideal se reduce a una identidad polinomial: \(g\in I\) si y
solo si existen \(h_1,\dots,h_m\) con

\[
g=\sum_{i=1}^m h_i f_i .
\]

La construcción divide \(g\) por una base de Gröbner \(G\) de \(I\) con filas
de representación. Si el resto es cero, los cofactores respecto de los
generadores originales se obtienen componiendo las filas. El auditor no
necesita repetir Buchberger: multiplica y suma.

Para el radical se usa el truco de Rabinowitsch en el anillo extendido
\(\mathbb F_p[x,t]\):

\[
g\in\sqrt I
\iff
1\in I\cdot\mathbb F_p[x,t]+(1-tg).
\]

Por tanto un certificado es una lista \(h_i\) y un polinomio \(h_t\) con

\[
1=\sum_{i=1}^m h_i f_i+h_t\,(1-tg).
\]

La identidad se comprueba en \(\mathbb F_p[x,t]\), con \(t\) como variable
adicional. Esto decide el radical sin calcular potencias de \(g\) ni factores
irreducibles.

Si \(g\notin\sqrt I\), la refutación es un punto \(w\in\mathbb F_p^k\) con

\[
f_i(w)=0\ \text{para todo }i,
\qquad g(w)\neq0.
\]

Ese punto anula el ideal y separa \(g\); por tanto ningún certificado de
pertenencia al radical puede existir. Los estados del recibo son:

| Estado | Evidencia |
|---|---|
| `implicado_ideal` | \(g=\sum_i h_i f_i\) |
| `implicado_radical` | \(1=\sum_i h_i f_i+h_t(1-tg)\) |
| `no_implicado` | punto \(w\) con \(f_i(w)=0\), \(g(w)\neq0\) |
| `presupuesto_agotado` | Buchberger no cerró dentro del límite |
| `no_decidido` | sin certificado y sin contraejemplo acotado |

La asimetría es deliberada. Un contraejemplo en \(\mathbb F_p\) refuta la
pertenencia al radical sobre todo \(\overline{\mathbb F_p}\), porque el punto
ya está en la variedad y \(g\) no se anula allí. En cambio, la ausencia de un
contraejemplo en \(\mathbb F_p\) no prueba pertenencia: puede haber puntos en
una extensión. Por eso, si no se cierra ninguna de las dos vías, el estado es
`no_decidido` y no una negación.

El caso canónico es \(I=(x^2,y-x)\) sobre \(\mathbb F_{101}\). El objetivo
\(x^2\) está en \(I\); \(x\) está en \(\sqrt I\setminus I\), con testigo de
Rabinowitsch; \(x-1\) no está en \(\sqrt I\), y el punto \((0,0)\) lo refuta.

## 14. Obstrucción y ramificación p-ádica (H_ZK_9)

Sea \(F=(F_1,\dots,F_m)\) un sistema polinomial entero y \(w^*\in\mathbb Z^n\)
una solución módulo \(p\). Supongamos que el jacobiano

\[
J=\mathrm dF(w^*)\pmod p
\]

es singular. Todo levantamiento a \(\mathbb Z/p^2\mathbb Z\) tiene la forma
\(w=w^*+pu\) con \(u\in\mathbb F_p^n\). La expansión de Taylor módulo \(p^2\)
es

\[
F(w^*+pu)\equiv F(w^*)+p\,Ju\pmod{p^2}.
\]

Escribiendo \(c=F(w^*)/p\pmod p\), que está bien definido porque
\(F(w^*)\equiv0\pmod p\), el levantamiento existe si y solo si

\[
Ju\equiv-c\pmod p.
\]

Si este sistema lineal es incompatible, existe un testigo dual \(\lambda\)
en el núcleo por la izquierda de \(J\):

\[
\lambda^{\mathsf T}J=0,
\qquad
\lambda^{\mathsf T}c\neq0.
\]

Entonces, para todo \(u\),

\[
\lambda^{\mathsf T}(Ju+c)=\lambda^{\mathsf T}c\neq0,
\]

de modo que ningún \(u\) satisface la congruencia. El estado es
`obstruccion_lineal_p2` y el recibo publica \(\lambda\), \(J\), \(c\),
\(\lambda^{\mathsf T}J\) y \(\lambda^{\mathsf T}c\). Si el sistema es
compatible, se publica una solución particular \(u_0\) y una base del núcleo
de \(J\); todos los levantamientos a \(p^2\) son \(u_0+(\ker J)\).

Para el nivel \(\mathbb Z/p^3\mathbb Z\) se escribe \(w=w^*+pu+p^2v\). La
condición vuelve a ser lineal en \(v\):

\[
Jv\equiv-\frac{F(w^*+pu)}{p^2}\pmod p,
\]

donde el cociente está bien definido porque \(u\) ya garantiza la anulación
módulo \(p^2\). El conjunto de parámetros \(u\) para los que existe \(v\) es la
**ramificación proyectada**. Si \(u=u_0+Bt\) con \(t\in\mathbb F_p^r\), la
condición es un sistema de ecuaciones cuadráticas en \(t\); cada solución
aporta una rama \(w=w^*+pu+p^2v\), verificada por evaluación exacta módulo
\(p^3\).

El caso canónico univariado es

\[
F(x)=x^2-p^2a.
\]

Con \(w^*=0\), \(J=0\) y \(c=0\): el nivel \(p^2\) es siempre compatible y todo
\(u=t\) es admisible. La condición en \(p^3\) es

\[
t^2\equiv a\pmod p.
\]

Por tanto la ramificación proyectada es exactamente la ecuación cuadrática
canónica:

| \(a\) | \(t^2=a\) en \(\mathbb F_p\) | Ramas en \(p^3\) |
|---|---|---|
| residuo no nulo | dos raíces \(t=\pm\sqrt a\) | dos |
| \(0\) | una raíz \(t=0\) | una |
| no residuo | ninguna | ninguna |

El recibo publica los coeficientes del polinomio proyectado, su grado, sus
raíces en \(\mathbb F_p\), el discriminante módulo \(p\) y cada rama
\((t,u,v,w)\). El auditor recomputa \(w\), comprueba \(F(w)\equiv0\pmod{p^3}\)
y enumera de forma independiente los parámetros \(t\) admisibles. No acepta
el recuento declarado.

La enumeración de \(t\in\mathbb F_p^r\) es exacta pero acotada: si
\(p^r>20000\), el estado es `presupuesto_agotado`. Cuando \(r=1\) se evita la
enumeración completa calculando el máximo común divisor de las restricciones
proyectadas; para \(r\ge2\) se enumera dentro del límite.

## 15. Puente binario iden3 `.r1cs` (H_ZK_10)

El modelo algebraico anterior se codificaba en estructuras JSON. La versión
`0.5.0` añade el formato binario real de iden3, el mismo que consumen
Circom y snarkjs, y lo conecta de extremo a extremo con el auditor.

### 15.1 Formato

Un archivo `.r1cs` v1 consta de:

* magic `r1cs`, versión `1` y número de secciones, todos en little-endian;
* un directorio de secciones `(tipo uint32, tamaño uint64)`;
* sección `1` (cabecera): `field_size`, primo en `field_size` bytes,
  `nWires`, `nPubOut`, `nPubIn`, `nPrvIn`, `nLabels` y `nConstraints`;
* sección `2` (restricciones): para cada una, tres combinaciones lineales
  dispersas `A`, `B`, `C`, cada una con `(wire uint32, coeficiente
  field_size bytes)`;
* sección `3` (`wire2label`): `nWires` identificadores de etiqueta.

La ecuación de cada fila es \((\sum_j A_{ij}w_j)(\sum_j B_{ij}w_j)=
\sum_j C_{ij}w_j\). El cable `0` es la constante `1`; los cables públicos
son la constante, las salidas públicas y las entradas públicas, de modo que
`n_pub = 1 + nPubOut + nPubIn`.

El `.sym` es texto con líneas `labelId,wireId,componentId,nombre`. El parser
exige cuatro campos, identificadores decimales no negativos, ausencia de
etiquetas o cables repetidos y nombres no vacíos.

### 15.2 Strictness

El parser rechaza magic o versión incorrectos, archivos truncados, números de
sección fuera de rango, tipos de sección desconocidos o repetidos, secciones
que exceden el archivo, bytes sobrantes, `field_size` fuera de `[1,256]`,
primos no primos o incompatibles con `field_size`, `nWires` sin cable
constante, descomposiciones de cables incoherentes, `label_id` fuera de
rango, cables fuera de rango, coeficientes `>= p` y términos repetidos. El
serializador produce bytes deterministas: ordena los términos por cable,
reduce los coeficientes y emite siempre las tres secciones.

La primalidad usa Miller-Rabin determinista con las primeras doce bases
primas. Para enteros menores que \(3.3\cdot10^{24}\) es un criterio exacto;
por encima es un test determinista de primo probable, suficiente para BN254
pero no una demostración general de primalidad.

### 15.3 Gadget `Num2Bits(3)` sobre BN254

Sea \(p\) el primo real de BN254. El circuito tiene cables
\((1, in, b_0, b_1, b_2)\), con \(in\) público y los bits privados:

\[
in-\sum_{i=0}^{2}2^ib_i=0.
\]

En el caso vulnerable no hay más restricciones. Para \(in=0\) los testigos
\((0,0,0)\) y \((p-2,1,0)\) satisfacen la ecuación y comparten el vector
público: hay colisión. El recibo publica ambos testigos completos.

En el caso blindado se añade \(b_i(b_i-1)=0\) para cada \(i\). El verificador
comprueba sintácticamente que cada restricción booleana es exactamente
\(b_i^2-b_i\), y enumera las \(2^3\) asignaciones de bits para cada una de
las \(2^3\) entradas públicas posibles. Encuentra exactamente un testigo por
entrada. Esta es una unicidad relativa al dominio booleano, no a
\(\mathbb F_p^3\).

### 15.4 Conexión con H_ZK_8

Para el caso vulnerable, el ideal de las restricciones privadas con
\(in=0\) contiene \(b_0+2b_1+4b_2\), pero no el invariante de seguridad
\(b_0^2-b_0\). El recibo aporta como contraejemplo el testigo
\((p-2,1,0)\), que anula el generador y da
\((p-2)^2-(p-2)\equiv6\not\equiv0\pmod p\). Así `H_ZK_8` devuelve
`no_implicado` con certificado de evaluación, sin enumerar \(\mathbb F_p\)
ni ejecutar Buchberger adicional.

Para el caso blindado, el ideal contiene \(b_0^2-b_0\) y los cofactores se
verifican por multiplicación directa. El estado es `implicado_ideal`.

### 15.5 Recibo

Cada entrada de `circuitos_binarios` guarda `r1cs_hex`, `r1cs_sha256`, el
texto `.sym`, el circuito denso con su testigo, la auditoría de colisión o
unicidad y el certificado de implicación. El verificador autónomo lleva un
parser independiente, reparsea los bytes, recompone el circuito y los
generadores, y comprueba el `sha256`. Una mutación de un byte en `r1cs_hex`
se detecta por hash; un testigo alterado se detecta por evaluación, aunque
el recibo se reselle.

## 16. Dimensión del cociente (H_ZK_11)

La versión `0.6.0` certifica unicidad algebraica global sin enumerar el dominio
finito. Sea \(I=\langle G\rangle\subseteq\mathbb F_p[x_1,\dots,x_k]\) y sea
\(\mathrm{LM}(G)\) el ideal monomial generado por los monomios principales de
una base de Gröbner reducida \(G\).

### 16.1 Criterio de finitud

El álgebra cociente \(A=\mathbb F_p[x]/I\) es un \(\mathbb F_p\)-espacio
vectorial de dimensión finita si y solo si para cada \(j\) existe \(d_j\ge1\)
con \(x_j^{d_j}\in\mathrm{LM}(G)\). Como \(\mathrm{LM}(G)\) está generado por
los propios \(\mathrm{LM}(g)\), esto ocurre si y solo si alguna potencia pura
\(x_j^{a}\) es uno de esos monomios principales. El algoritmo lee esos
exponentes directamente de \(G\) y no enumera \(\mathbb F_p^k\).

Si el criterio falla para alguna variable, el estado es
`dimension_positiva`: la variedad tiene dimensión positiva o el ideal no es
cero-dimensional. Esto se distingue de `presupuesto_agotado`, que solo indica
que el cálculo excedió una cota.

### 16.2 Base estándar y dimensión

Con cotas \(a_j\) mínimas, la base estándar es

\[
\mathcal B=\left\{x_1^{e_1}\cdots x_k^{e_k}:\ 0\le e_j<a_j,\
x^e\notin\mathrm{LM}(G)\right\}.
\]

Por el teorema de la base de Hilbert, las clases de \(\mathcal B\) forman una
\(\mathbb F_p\)-base de \(A\); por tanto

\[
\dim_{\mathbb F_p} A=|\mathcal B|.
\]

El certificado publica las cotas, los monomios principales, la base explícita
y el recuento. Si el producto \(\prod_j a_j\) excede
`LIMITE_BASE_ESTANDAR = 200000`, se lanza `PresupuestoAgotado`; no se emite
una dimensión inventada.

### 16.3 Dimensión uno y unicidad global

Si \(|\mathcal B|=1\), entonces \(A\cong\mathbb F_p\) como álgebra, el ideal
\(I\) es maximal y su variedad en \(\overline{\mathbb F_p}\) es un único
punto. Ese punto es necesariamente racional porque \(A\) es un cociente de
\(\mathbb F_p[x]\) de grado uno: el certificado calcula la solución
\(a\in\mathbb F_p^k\) y activa `unico_algebraico_global`. Esto es más fuerte
que enumerar \(\{0,1\}^n\), porque cubre todo \(\mathbb F_p^k\).

Si \(|\mathcal B|=0\), entonces \(1\in I\) y el sistema es insatisfacible
sobre \(\overline{\mathbb F_p}\) y sobre \(\mathbb F_p\). El certificado marca
`uno_en_ideal`.

### 16.4 Aplicación a los gadgets BN254

Para `num2bits3_blindado_bn254` las restricciones booleanas aportan
\(b_i^2\in\mathrm{LM}(G)\) y la ecuación de entrada, con \(in\) fijo, aporta
\(b_0\) (su coeficiente \(1\) es invertible). Las cotas son \((2,2,2)\), la
base estándar es \(\{1\}\) y \(\dim=1\) para \(in=0,\dots,7\). Para \(in=8\) y
\(in=p-1\) el sistema booleano no tiene solución: la reducción produce
\(1\in I\), \(\dim=0\). El caso vulnerable solo tiene la ecuación lineal; las
variables \(b_1,b_2\) no tienen potencia pura en \(\mathrm{LM}(G)\), luego
`dimension_positiva`.

Para `less_than3_blindado_bn254`, con \(out=1,a=0,b=1\), las cotas booleanas
más la ecuación lineal dan \(\dim=1\) y solución única \((b_0,b_1,b_2,b_3)=
(1,1,1,0)\). Con \(out=0,a=8,b=0\), la ecuación exige
\(\sum 2^ib_i=16\), imposible con cuatro bits, y el ideal es unitario.

## 17. Testigo `.wtns` y comparador (H_ZK_12)

### 17.1 Formato `.wtns` v2

Un archivo `.wtns` v2 empieza por `wtns` y la versión `02 00 00 00`, seguida
de un directorio de secciones `(tipo uint32, tamaño uint64)`:

* sección `1`: `field_size` (uint32), primo en `field_size` bytes
  little-endian, `nWitness` (uint32);
* sección `2`: `nWitness` valores del testigo, cada uno en `field_size` bytes
  little-endian.

El parser exige exactamente dos secciones, sin bytes sobrantes ni
truncamientos, `field_size` coherente con el primo, primo primo, valores en
\([0,p)\), `nWitness\ge1\) y \(w_0=1\). El serializador es determinista y
rechaza testigos vacíos, no enteros, booleanos, valores \(\ge p\) o constante
distinta de uno.

La validación contra un `.r1cs` exige el mismo primo, `nWitness == nWires` y
\((Aw)\circ(Bw)=Cw\pmod p\) para todas las filas. El CLI `--inspeccionar`
acepta `--r1cs`, `--sym` y `--wtns`; con `--wtns` reparsea ambos binarios y
comprueba la satisfacción.

### 17.2 Comparador `LessThan(3)` y desbordamiento modular

El gadget tiene cables \((1,out,a,b,b_0,\dots,b_3)\), con \(out,a,b\)
públicos y cuatro bits privados. Las restricciones son

\[
a+2^3-b=\sum_{i=0}^{3}2^ib_i,\qquad out+b_3=1.
\]

En la variante vulnerable no se impone \(b_i\in\{0,1\}\). La declaración
honesta \((out,a,b)=(1,0,1)\) tiene bits \((1,1,1,0)\). La declaración
forjada \((out,a,b)=(1,p-8,0)\) tiene bits \((0,0,0,0)\): ambas satisfacen
las dos ecuaciones módulo \(p\). El recibo exhibe los dos testigos completos,
verifica la satisfacción por evaluación y comprueba que los vectores públicos
difieren. Es una colisión por desbordamiento modular: el término \(a+8-b\)
se reduce a cero módulo \(p\) y los bits se eligen en consecuencia.

En la variante blindada, las restricciones \(b_i(b_i-1)=0\) fuerzan bits
booleanos. Con \(out=1\) el cociente tiene dimensión uno y el testigo es
único; con \(out=0,a=8,b=0\) la ecuación pide \(16\), fuera del rango
\(0,\dots,15\), y \(1\in I\).

## 18. Operadores de multiplicación y dimensión de Krull (H_ZK_13)

La versión `0.7.0` sustituye, para ideales cero-dimensionales, la búsqueda de
soluciones por el álgebra del cociente \(A=\mathbb F_p[x]/I\). Sea
\(B=(e_1,\dots,e_d)\) la base estándar de \(A\). Para cada variable \(x_j\)
se define la matriz \(M_{x_j}\in\mathbb F_p^{d\times d}\) por

\[
x_j\,e_r=\sum_{i=1}^{d}(M_{x_j})_{i,r}\,e_i\pmod I .
\]

La matriz se obtiene reduciendo \(x_j e_r\) por la base de Gröbner; no se
enumeran puntos. El certificado comprueba:

* \(M_{x_i}M_{x_j}=M_{x_j}M_{x_i}\) para todo \(i,j\);
* el polinomio mínimo monico \(m_{x_j}(\lambda)\) calculado por el método de
  Krylov (rango creciente de \(I,M,\dots,M^{d-1}\)), con
  \(m_{x_j}(M_{x_j})=0\);
* el grado minimal, comprobando que las potencias anteriores son linealmente
  independientes;
* \(g_j=\gcd(m_{x_j},\lambda^p-\lambda)\), cuyo grado es el número de raíces
  distintas de \(m_{x_j}\) en \(\mathbb F_p\), y las raíces explícitas,
  obtenidas separando factores por gcd con \((x+a)^{(p-1)/2}-1\) y resolviendo
  los grados 1 y 2; nunca se enumera \(\mathbb F_p\).

La variable de salida se clasifica sin enumerar el dominio:

| Condición | Estado |
|---|---|
| \(d=1\) | `unico_algebraico_global` |
| \(M_{out}=cI_d\), \(d>1\) | `maleabilidad_benigna` |
| \(\deg g_{out}\ge2\) | `ambiguedad_de_salida` |
| \(\deg g_{out}=1\) | `unico_en_fp_no_en_clausura` |
| \(\deg g_{out}=0\) | `sin_punto_fp` |

La maleabilidad benigna significa que hay varias aperturas internas pero una
sola salida sobre todo \(\mathbb F_p^k\); la ambigüedad de salida exige al
menos dos valores distintos y el recibo exhibe testigos que los realizan.

### 18.1 Dimensión de Krull exacta

Si el criterio de potencias puras falla, no se declara «no decidido»: se
calcula la dimensión de Krull

\[
\dim\mathbb F_p[x]/I=\max\{|U|:\mathrm{LM}(G)\cap\mathbb F_p[U]=\varnothing\},
\]

enumerando subconjuntos \(U\) de variables por tamaño creciente. El
certificado publica un conjunto libre maximal \(U\), comprueba que ningún
monomio principal vive solo en \(U\) y que añadir cualquier variable fuera de
\(U\) rompe la libertad. Para \(k\le20\) la enumeración es exacta y acotada.

### 18.2 Casos BN254

* `maleabilidad_benigna_bn254`: \(out=0\) y tres bits booleanos libres.
  \(\dim A=8\), \(M_{out}=0\), mínimo \(m_{out}=\lambda\), estado
  `maleabilidad_benigna`; los dos testigos comparten la salida y difieren en
  los bits.
* `ambiguedad_salida_bn254`: \(out=b_0+2b_1+4b_2\) con bits booleanos.
  \(\dim A=8\), \(m_{out}=\prod_{i=0}^{7}(\lambda-i)\), gcd de grado 8 con
  raíces \(0,\dots,7\), estado `ambiguedad_de_salida`; los testigos dan
  salidas distintas.
* Los ideales privados de `Num2Bits(3)` y `LessThan(3)` con el público fijado
  tienen `dim_krull = 2` y conjunto libre maximal \([1,2]\).

## 19. Eliminación y reparación composicional (H_ZK_14)

Para un ideal \(I\subseteq\mathbb F_p[x_0,\dots,x_{k-1}]\) y una partición
\(X=X_{int}\sqcup X_{ext}\) se usa el orden de bloques
`internas > frontera`, que en `polinomios.py` se realiza reordenando las
coordenadas. Si \(G\) es la base de Gröbner reducida en ese orden, el teorema
de eliminación garantiza que

\[
G_{ext}=G\cap\mathbb F_p[X_{ext}]
\]

es una base de Gröbner de \(I\cap\mathbb F_p[X_{ext}]\). Para cada
\(g\in G_{ext}\) el certificado incluye los cofactores \(h_i\) respecto de
los generadores originales y comprueba, con aritmética entera,

\[
g=\sum_i h_i f_i\pmod p .
\]

También se certifica la unicidad por pares: fijada la frontera en un valor
\((a,b)\), se especializa el ideal, se calcula la dimensión exacta del cociente
de las variables libres y, si es 1, se reconstruye la solución completa.

### 19.1 Comparador vulnerable con entradas blindadas

`less_than3_compuesto_bn254` compone dos `Num2Bits(3)` sobre las entradas con
el comparador `LessThan(3)` vulnerable. Las variables internas son los bits y
la frontera es \((out,a,b)\). La eliminación simbólica termina y devuelve
exactamente dos polinomios,

\[
\prod_{i=0}^{7}(a-i),\qquad \prod_{j=0}^{7}(b-j),
\]

que refutan el desbordamiento público \(a=p-8\) (o \(b=p-8\)) porque el
anulador no se anula allí. Sin embargo, la frontera no impone ninguna relación
sobre \(out\): los 64 pares \((a,b)\in\{0,\dots,7\}^2\) tienen dimensión
positiva. Para \((a,b)=(0,1)\) los testigos
\(d=(1,1,1,0)\) y \(d=(p-1,0,0,1)\) satisfacen el circuito con \(out=1\) y
\(out=0\). Por tanto el blindaje de las entradas elimina el desbordamiento
modular pero no la maleabilidad de la salida; `unico_algebraico_global` es
`False`.

### 19.2 Comparador blindado

`less_than3_compuesto_blindado_bn254` añade las restricciones booleanas al
comparador. La eliminación simbólica de las diez variables internas no es
tratable, así que la unicidad se certifica con 64 especializaciones exactas:
para cada \((a,b)\) el cociente de las variables libres tiene dimensión 1 y la
solución reconstruida cumple \(out=1\iff a<b\). Es un certificado por pares,
no una base de eliminación global; el recibo lo declara con
`metodo_frontera = certificado_exacto_por_pares`.

## 20. Radical de Jacobson y traza de Dickson (H_ZK_15)

Para un ideal cero-dimensional \(I\subseteq\mathbb F_p[x_1,\dots,x_k]\) con
base estándar \(B=(e_1,\dots,e_d)\) del álgebra \(A=\mathbb F_p[x]/I\), la
forma bilineal asociativa

\[
\langle x,y\rangle=\operatorname{Tr}(M_{xy})
\]

se representa por la matriz de Dickson
\(T_{rs}=\operatorname{Tr}(M_{e_r}M_{e_s})\). Como \(\mathbb F_p\) es
perfecto, el radical de Jacobson coincide con el núcleo de esta forma:

\[
\operatorname{Jac}(A)=\{x\in A:\operatorname{Tr}(M_{xy})=0\ \forall y\},
\qquad
\dim\operatorname{Jac}(A)=d-\operatorname{rango}(T).
\]

En particular \(A\) es reducida si y solo si \(\operatorname{rango}(T)=d\).
El certificado publica \(T\), su rango, una base explícita del núcleo, el
índice de nilpotencia de cada vector y la comprobación de que el núcleo es un
ideal bilateral (multiplicar por cualquier \(M_{e_s}\) lo deja dentro).

La multiplicidad nilpotente se separa de la bifurcación semisimple mediante
el polinomio mínimo de la salida. Si

\[
m_{out}(\lambda)=q_0(\lambda)\prod_i(\lambda-\alpha_i)^{k_i},
\]

se construyen por Bézout y teorema chino del resto los proyectores
\(E_i=P_i(M_{out})\). El certificado verifica

\[
E_i^2=E_i,\qquad E_iE_j=0\ (i\neq j),\qquad \sum_iE_i=I_d,
\]

con \(\dim A_i=\operatorname{rango}(E_i)\). Una raíz con \(k_i>1\) da una
componente nilpotente; una raíz con \(k_i=1\) y \(\operatorname{rango}(E_i)>1\)
da varios puntos racionales que comparten la salida.

### 20.1 Casos BN254

* `raiz_doble_nilpotente_bn254`: \(I=\langle(x-1)^2\rangle\), \(d=2\),
  \(T=\begin{pmatrix}2&2\\2&2\end{pmatrix}\), \(\operatorname{rango}(T)=1\),
  \(\dim\operatorname{Jac}=1\), estado `punto_unico_nilpotente`. El único
  idempotente es \(I_2\) y su componente es nilpotente de índice 2.
* `bifurcacion_semisimple_bn254`: \(out=x\) con \(x^2-x=0\), \(d=2\),
  \(\operatorname{rango}(T)=2\), \(\operatorname{Jac}=0\), estado
  `ambiguedad_de_salida`. Los dos idempotentes \(E_0=1-M\) y \(E_1=M\)
  tienen rango 1, son ortogonales y separan las salidas \(0\) y \(1\).

## 21. Equivalencia bilateral de frontera (H_ZK_16)

Dos sistemas \(S_1,S_2\) con la misma frontera \(X_{ext}\) y variables
internas propias \(X_{int,1},X_{int,2}\) se comparan por sus ideales de
eliminación

\[
I_{ext,i}=I_i\cap\mathbb F_p[X_{ext}].
\]

El certificado calcula bases reducidas \(B_i\) de \(I_{ext,i}\) y comprueba
la doble inclusión \(B_1\subseteq I_{ext,2}\) y \(B_2\subseteq I_{ext,1}\)
exhibiendo, para cada polinomio, cofactores explícitos respecto de la base
contraria. Si ambas inclusiones se sostienen, los sistemas tienen la misma
clausura de Zariski en la frontera; si falla una, el certificado publica un
**testigo separador** \(g\in B_i\setminus I_{ext,j}\) con su resto no nulo.

La equivalencia de clausura no implica equivalencia de esquemas. Por eso el
certificado puede especializar una variable de la frontera y comparar los
dos cocientes especializados: dimensión, salidas en \(\mathbb F_p\) y estado.
Así se distingue una misma variedad con fibras distintas.

### 21.1 Casos BN254

* `mux1_aritmetico_vs_cuadratico_bn254`: las dos codificaciones de
  \(out=a+s(b-a)\) con \(s^2=s\) eliminan al mismo ideal
  \(\langle s^2-s,\ out-a-sb+sa\rangle\); `equivalentes = True` y no hay
  testigo separador.
* `is_zero_esquema_bn254`: vulnerable y blindado comparten la clausura
  \(\langle in\cdot out,\ out^2-out\rangle\), pero al fijar \(in=0\) el
  vulnerable deja \(out\in\{0,1\}\) (`ambiguedad_de_salida`) mientras que el
  blindado fuerza \(out=1\) con `maleabilidad_benigna` en `inv`. El recibo
  declara `difieren = True` pese a `equivalentes = True`.

## 22. Saturación exacta con cofactores (H_ZK_17)

Sea \(I=\langle f_1,\dots,f_m\rangle\subseteq R=\mathbb F_p[x_1,\dots,x_k]\)
y \(f\in R\). La saturación de \(I\) por \(f\) es

\[
I:f^\infty=\{g\in R:\ f^r g\in I\text{ para algún }r\ge0\}.
\]

La construcción de Rabinowitsch introduce una variable nueva \(t\) y el
ideal aumentado

\[
\widetilde I=I+\langle 1-tf\rangle\subseteq R[t].
\]

Entonces \(I:f^\infty=\widetilde I\cap R\). El certificado calcula la base
de Gröbner reducida de \(\widetilde I\) respecto del orden de bloques
\(t>x_1>\dots>x_k\) —lexicográfico puro con \(t\) en la coordenada más
significativa— y aplica el teorema de eliminación: los elementos de la base
que no contienen \(t\), al quitarles esa coordenada, generan
\(I:f^\infty\).

Para cada \(g\) de la base saturada reducida se busca el **exponente mínimo**

\[
r_g=\min\{r\ge1:\ f^r g\in I\}
\]

y se exhiben cofactores explícitos \(h_1,\dots,h_m\in R\) con

\[
f^{r_g}g=\sum_i h_i f_i\pmod p.
\]

La pertenencia se certifica dividiendo \(f^{r_g}g\) por una base de Gröbner
del ideal original con filas de representación; los cofactores se reconstruyen
componiendo los cocientes con esas filas. El auditor autónomo multiplica y
suma los cofactores publicados y comprueba la identidad sin confiar en la
base declarada; para la minimalidad divide \(f^{r-1}g\) por la base del ideal
original y exige resto no nulo.

La cota `LIMITE_EXPONENTE_SATURACION = 64` acota la búsqueda. Si no aparece
un exponente dentro de la cota, el caso se rechaza; no se emite una
saturación parcial.

### 22.1 Casos BN254

Ambos casos comparten variables \(k=4\) con
\([in,out,inv,w]\), internas \(\{2,3\}\), frontera \(\{0,1\}\), variable
saturante \(in\) y salida \(out\). La rama **genérica** es
\(I:in^\infty\) (equivale a fijar \(in\neq0\)); la **fibra** es
\(I+\langle in\rangle\) (equivale a \(in=0\)).

* `is_zero_vulnerable_saturacion_bn254`:
  \(I=\langle in\cdot out,\ out^2-out,\ w-out\rangle\). La rama genérica se
  reduce a \(\langle out\rangle\), de dimensión de Krull 1. La fibra se
  reduce a \(\langle in,\ out^2-out\rangle\), de dimensión 0 y cociente de
  dimensión 2: \(out\in\{0,1\}\). Estado: `fibra_anade_puntos`; el punto
  \(out=1\) solo aparece en la fibra.
* `is_zero_blindado_saturacion_bn254`:
  \(I=\langle in\cdot out,\ in\cdot inv+out-1,\ w-out\rangle\). La rama
  genérica también se reduce a \(\langle out\rangle\), dimensión 1. La fibra
  se reduce a \(\langle in,\ out-1,\ w-1\rangle\), que fija \(out=1\) y deja
  \(inv\) libre antes de eliminar las internas; tras eliminar \(\{2,3\}\) el
  cociente de frontera tiene dimensión 1. Estado:
  `fibra_anade_y_excluye_puntos`: la fibra añade \(out=1\) y excluye el punto
  genérico \(out=0\).

La diferencia entre ambos estados es la firma algebraica de la vulnerabilidad:
la saturación del esquema vulnerable no fija la salida en la fibra, mientras
que la del blindado la fija y además elimina la rama genérica.

## 23. Función, polinomio y multiplicidad de Hilbert afines (H_ZK_18)

Sea \(R=\mathbb F_p[x_1,\dots,x_k]\) con la filtración por grado total
\(R_{\le s}=\{f:\deg f\le s\}\). La **función de Hilbert afín** de
\(R/I\) es

\[
HF_{R/I}(s)=\dim_{\mathbb F_p}\!\left(
R_{\le s}/(I\cap R_{\le s})\right).
\]

Si \(G\) es una base de Gröbner reducida respecto de un orden que refina el
grado total —se usa `grlex`: primero grado total, después lexicográfico—,
los monomios estándar de grado \(\le s\) forman una base del cociente
filtrado; por tanto

\[
HF_{R/I}(s)=\#\{m\text{ monomio}:\ \deg m\le s,\ m\notin
\langle LM(G)\rangle\}.
\]

La función coincide eventualmente con un polinomio
\(HP_{R/I}(s)\in\mathbb Q[s]\) de grado \(r=\dim(R/I)\). El certificado
interpola \(HP\) por diferencias finitas con coeficientes `Fraction` sobre
una ventana estable, localiza el índice de estabilización

\[
s_0=\min\{s:\ HP(t)=HF(t)\text{ para todo }t\ge s\}
\]

dentro de la cota teórica (el grado máximo de los monomios principales de la
base `grlex`) y comprueba \(HP(s)=HF(s)\) para todo \(s_0\le s\le s_{\max}\).

La **multiplicidad de Hilbert–Samuel** es

\[
e(R/I)=r!\cdot\operatorname{lc}(HP_{R/I})\in\mathbb Z_{\ge1}.
\]

En dimensión 0, \(HP(s)=\dim_{\mathbb F_p}R/I\) es constante y
\(e(R/I)=\dim_{\mathbb F_p}R/I\). El certificado también construye la base
`lex` y comprueba que ambas bases tienen el mismo número de monomios
estándar, \(d\); en dimensión 0 esto certifica
\(|B_{grlex}|=|B_{lex}|=d\).

### 23.1 Casos BN254

| Caso | \(k\) | \(\dim\) | \(HP(s)\) | \(e\) | \(s_0\) |
|---|---|---|---|---|---|
| `num2bits3_blindado_bn254` | 3 | 0 | \(1\) | 1 | 0 |
| `raiz_doble_nilpotente_bn254` | 1 | 0 | \(2\) | 2 | 1 |
| `bifurcacion_semisimple_bn254` | 2 | 0 | \(2\) | 2 | 1 |
| `is_zero_blindado_bn254` | 4 | 1 | \(3s+1\) | 3 | 0 |
| `num2bits3_vulnerable_bn254` | 3 | 2 | \(\tfrac12s^2+\tfrac32s+1\) | 1 | 0 |
| `mux1_aritmetico_bn254` | 6 | 2 | \(s^2+3s+2\) | 2 | 1 |
| `mux1_aritmetico_sin_booleano_bn254` | 6 | 3 | \(\tfrac12s^3+2s^2+\tfrac52s+1\) | 3 | 0 |

En los tres casos cero-dimensionales la multiplicidad coincide con la
dimensión del cociente: 1, 2 y 2. En los casos positivos el grado de \(HP\)
igual a la dimensión de Krull certifica que la filtración por grado total
detecta correctamente la dimensión; la multiplicidad mide el crecimiento
asintótico del cociente, no el número de puntos racionales.

## 24. Intersección, descomposición y Nullstellensatz fuerte (H_ZK_19)

### 24.1 Intersección por eliminación de bloques

Sean \(I=\langle f_1,\dots,f_r\rangle\) y
\(J=\langle g_1,\dots,g_s\rangle\) ideales de
\(R=\mathbb F_p[x_1,\dots,x_k]\). Se introduce una variable \(t\) y se
considera el ideal de \(R[t]\)

\[
L=t\,I+(1-t)\,J
=\langle t f_i,\ (1-t) g_j\rangle_{i,j}.
\]

Como \(L\) está generado por polinomios lineales en \(t\), se tiene la
identidad de eliminación

\[
L\cap R=I\cap J.
\]

El certificado calcula la base de Gröbner reducida de \(L\) con el orden de
bloques \(t>x_1>\dots>x_k\), conserva los generadores que no contienen
\(t\), los normaliza en \(R\) y vuelve a reducir. Después comprueba que cada
generador de la base declarada se reduce a cero módulo las bases de \(I\) y
de \(J\); por tanto vive en ambos ideales.

### 24.2 Descomposición por saturación y fibra

Para \(f\in R\), la saturación \(I:f^\infty\) se calcula por Rabinowitsch
como en la sección 22. La descomposición exacta que se certifica es

\[
I=(I:f^\infty)\cap(I+\langle f^m\rangle),\qquad m\ge1.
\]

El certificado busca el menor \(m\) de la lista declarada \((1,2,3)\) para
el que la intersección reproduce \(I\), y para cada generador \(h\) de esa
intersección exhibe cofactores \(c_i\in R\) con

\[
h=\sum_i c_i f_i\pmod p.
\]

La cota \(m\le3\) es una elección de presupuesto, no una afirmación de que
no exista un exponente mayor.

### 24.3 Nullstellensatz fuerte y exponente mínimo

Para \(g\in R\), el criterio de Rabinowitsch en \(R[t]\) es

\[
g\in\sqrt I\iff 1\in I+\langle1-tg\rangle.
\]

El certificado construye la base de Gröbner del ideal aumentado. Si \(1\)
aparece en la base, busca el menor \(r\ge1\) con \(g^r\in I\) dividiendo
\(g^r\) por la base reducida de \(I\), y transporta los cocientes por la
matriz de transformación de Buchberger para obtener \(h_i\) con

\[
g^r=\sum_i h_i f_i\pmod p.
\]

La minimalidad se comprueba dividiendo \(g^{r-1}\) por \(I\): si \(g^{r-1}\)
no pertenece a \(I\), el exponente \(r\) es mínimo. La búsqueda se acota por
`LIMITE_EXPONENTE_RADICAL = 64`.

### 24.4 Radical exacto en dimensión cero

Si \(\dim(R/I)=0\), para cada variable \(x_j\) se permuta el orden para
dejarla al final y se elimina el resto de variables; la base de Gröbner
contiene un generador univariado \(p_j(x_j)\). Se toma su parte sin
cuadrados

\[
p_j^{\mathrm{sf}}=\frac{p_j}{\gcd(p_j,p_j')},
\]

y se añaden todos los \(p_j^{\mathrm{sf}}\) al sistema. La base de Gröbner
recomputada es \(\sqrt I\). El certificado comprueba la idempotencia
\(\sqrt{\sqrt I}=\sqrt I\) comparando bases reducidas, y la desigualdad

\[
e(R/I)\ge e(R/\sqrt I),
\]

que es estricta cuando \(I\) tiene componentes nilpotentes y se conserva
cuando \(I\) ya es radical.

### 24.5 Casos BN254

La intersección canónica es
\(\langle x_0\rangle\cap\langle x_1\rangle=\langle x_0x_1\rangle\) en
\(\mathbb F_p[x_0,x_1]\). Las dos descomposiciones de IsZero tienen
\(m=1\), y las pruebas para \(m=1,2,3\) reproducen \(I\).

| Caso | \(k\) | \(\dim\) | \(e(R/I)\) | \(e(R/\sqrt I)\) | Lectura |
|---|---|---|---|---|---|
| `raiz_doble_nilpotente_radical_bn254` | 1 | 0 | 2 | 1 | \(\sqrt{\langle(x-1)^2\rangle}=\langle x-1\rangle\); \(x-1\notin I\), \(r=2\) |
| `bifurcacion_semisimple_radical_bn254` | 2 | 0 | 2 | 2 | ideal radical; \(e\) se conserva |
| `num2bits3_blindado_radical_bn254` | 3 | 0 | 1 | 1 | ideal radical; \(e\) se conserva |

En la raíz doble, \(g=x-1\) satisface \(g\notin I\), \(g\in\sqrt I\) y
\(g^2=(x-1)^2\in I\), con exponente mínimo \(r=2\). En la bifurcación y en
Num2Bits(3) el radical no cambia la multiplicidad.

## 25. Sizigias y poda certificada de restricciones (H_ZK_20)

### 25.1 Módulo de sizigias

Para \(F=(f_1,\dots,f_m)\in R^m\), el módulo de sizigias es

\[
\operatorname{Syz}(F)=\left\{(s_1,\dots,s_m)\in R^m:
\sum_{i=1}^m s_i f_i=0\right\}.
\]

El certificado calcula la base de Gröbner reducida \(G=(G_1,\dots,G_\ell)\)
junto con la matriz de transformación

\[
G_j=\sum_{i=1}^m a_{ji}f_i.
\]

Para cada par \(i<j\) se forma el S-polinomio

\[
S(G_i,G_j)=\frac{\operatorname{lcm}(LM_i,LM_j)}{LT_i}G_i
-\frac{\operatorname{lcm}(LM_i,LM_j)}{LT_j}G_j,
\]

se divide por \(G\) y se obtienen cocientes \(q_k\) con

\[
S(G_i,G_j)=\sum_k q_kG_k.
\]

Sustituyendo \(G_k=\sum_t a_{kt}f_t\) y despejando los dos términos
originales se obtiene una tupla \(S\in R^m\) con \(\sum_i s_i f_i=0\).
Cada sizigia se verifica multiplicando y sumando directamente los
generadores, sin confiar en \(G\) ni en la matriz declarada.

### 25.2 Detección de redundancia y poda

Un generador \(f_k\) es redundante si pertenece al ideal de los demás:

\[
f_k\in\left\langle f_i:\ i\ne k\right\rangle.
\]

El certificado busca cofactores \(h_i\) con

\[
f_k=\sum_{i\ne k}h_i f_i\pmod p.
\]

La poda recorre los índices activos de mayor a menor, elimina el primero
que resulte redundante, y recomputa la pertenencia con el sistema ya
podado. El resultado es un sistema irredundante \(F_{\text{podado}}\) que
genera el mismo ideal \(I\).

### 25.3 Invariantes certificados

La poda no solo conserva \(I\): también conserva la dimensión de Krull, la
función de Hilbert \(HF_{R/I}(s)\), el polinomio \(HP_{R/I}(s)\), sus
conteos por grado y la multiplicidad \(e(R/I)\). El certificado recalcula
la base reducida del sistema podado y compara todos esos objetos con los
del sistema original. La igualdad de ideales se comprueba por doble
inclusión de bases reducidas.

### 25.4 Casos BN254

En ambos casos se añade el generador redundante \(f_0+f_1\) en el índice
\(4\). La poda lo elimina y conserva el ideal y todos los invariantes.

| Caso | \(m\) | \(m_{\text{podado}}\) | Sizigias | \(\dim\) | \(e\) |
|---|---|---|---|---|---|
| `num2bits3_redundante_bn254` | 5 | 4 | 3 | 0 | 1 |
| `mux1_redundante_bn254` | 5 | 4 | 13 | 2 | 2 |

En Mux1 la multiplicidad preservada es \(e=2\): la poda elimina una
restricción redundante, pero no simplifica el cociente ni reduce la
multiplicidad.

## 26. Descomposición primaria por la salida y resolución truncada (H_ZK_21)

### 26.1 Polinomio mínimo de la variable de salida

Sea \(I\subset R=\mathbb F_p[x_1,\dots,x_k]\) un ideal cero-dimensional y
\(x_s\) una variable de salida. La intersección \(I\cap\mathbb F_p[x_s]\) es
un ideal principal; su generador mónico \(m_s(x_s)\) es el polinomio mínimo
de la clase de \(x_s\) en \(R/I\). El certificado lo obtiene por eliminación
univariada dentro de una base de Gröbner y lo factoriza sobre
\(\mathbb F_p\):

\[
m_s(x_s)=q_0(x_s)\prod_{i=1}^{t}P_i(x_s)^{k_i},
\qquad P_i \text{ irreducible y mónico}.
\]

La descomposición primaria propuesta solo se emite cuando \(q_0=1\), es
decir, cuando \(m_s\) se descompone por completo en factores lineales
\(P_i(x_s)=x_s-a_i\). Es la **hipótesis de separación de la salida**: la
variable \(x_s\) distingue las componentes primarias y cada factor aísla una
de ellas.

### 26.2 Componentes, radicales y multiplicidades

Bajo esa hipótesis se construyen las componentes

\[
Q_i=I+\left\langle P_i(x_s)^{k_i}\right\rangle,
\qquad i=1,\dots,t.
\]

Para cada \(Q_i\) el certificado recalcula una base de Gröbner reducida, su
radical exacto \(\sqrt{Q_i}\) por eliminación univariada e idempotencia, y
las multiplicidades de Hilbert–Samuel

\[
e(R/Q_i)=r_i!\,\operatorname{lc}\!\left(HP_{R/Q_i}\right),
\qquad
e\!\left(R/\sqrt{Q_i}\right).
\]

La reconstrucción \(I=Q_1\cap\cdots\cap Q_t\) se certifica por doble
inclusión. La inclusión \(I\subseteq Q_i\) es inmediata porque \(Q_i\)
contiene todos los generadores de \(I\). Para la otra, cada generador de la
intersección \(h\) se escribe con cofactores explícitos

\[
h=\sum_{j=1}^{m}c_j f_j,
\]

que se verifican multiplicando y sumando. Así la igualdad no depende de que
el algoritmo de intersección sea correcto: se comprueba sobre la base
reducida.

La **aditividad de Hilbert–Samuel** se mide, no se postula:

\[
e(R/I)=\sum_{i=1}^{t}e(R/Q_i).
\]

También se comprueba que cada componente radical aporta \(e=1\), de modo que
la suma de multiplicidades radicales coincide con el número de componentes.

### 26.3 Resolución truncada y segundas sizigias

Para \(F=(f_1,\dots,f_m)\) se calcula primero
\(S_1=\operatorname{Syz}(F)\) como en `H_ZK_20`. Para cada primera sizigia
\(s_1=(s_{1,1},\dots,s_{1,m})\) se considera el ideal \(J=\langle s_{1,i}:
s_{1,i}\neq0\rangle\) generado por sus componentes no nulas. Las segundas
sizigias del bloque son las relaciones

\[
S_2(s_1)=\left\{(b_i):\ \sum_i b_i s_{1,i}=0\right\}.
\]

El certificado construye dos versiones: la **bruta**, con todas las
componentes no nulas, y la **reducida**, que poda primero \(J\) con
`podar_sistema` y recalcula las relaciones sobre los generadores activos.
En ambos casos se verifica componente a componente

\[
\partial_1\circ\partial_2=0
\quad\Longleftrightarrow\quad
\sum_j s_{2,j}s_{1,j}\equiv0,
\]

y se mide \(|S_{\text{red}}|\le|S_{\text{bruto}}|\). El complejo truncado
\(S_1\to R^m\to R\) queda certificado hasta segundo orden. No se afirma que
\(S_2\) sea una base mínima de todo el módulo homológico de segundo orden:
el objeto certificado son las sizigias de las primeras sizigias.

### 26.4 Casos BN254 medidos

| Caso | \(m_s\) | \(t\) | \(e(Q_i)\) | \(e(R/I)\) | Aditividad |
|---|---|---|---|---|---|
| `bifurcacion_semisimple_bn254` | \(x_s(x_s-1)\) | 2 | \(1,1\) | 2 | \(2=1+1\) |
| `raiz_doble_nilpotente_bn254` | \((x_s-1)^2\) | 1 | \(2\) | 2 | \(2=2\) |

En la bifurcación semisimple las dos componentes son reducidas y cada una
aporta \(e=1\). En la raíz doble hay una sola componente no reducida: el
radical tiene multiplicidad \(1\), pero \(Q\) conserva \(e=2\). La
aditividad distingue ambos fenómenos sin enumerar puntos.

| Caso | \(S_1\) | \(S_2\) bruto | \(S_2\) reducido | \(\partial_1\circ\partial_2\) |
|---|---|---|---|---|
| `num2bits3_redundante_bn254` | 3 | 4 | 4 | \(0\) |
| `mux1_redundante_bn254` | 13 | 37 | 36 | \(0\) |

En Mux1 la poda de componentes elimina una relación de segundo orden; en
Num2Bits(3) no hay nada que eliminar, pero la anulación se verifica igual.

## 27. Poda algebraica end-to-end de un `.r1cs` binario (H_ZK_22)

### 27.1 De la restricción R1CS al polinomio

Cada restricción iden3 \((A_k,B_k,C_k)\) se interpreta sobre
\(\mathbb F_p[w_0,\dots,w_{n-1}]\) como

\[
F_k(w)=(A_k\cdot w)(B_k\cdot w)-C_k\cdot w\in\mathbb F_p[w].
\]

El certificado lee el `.r1cs` v1 con el parser estricto de `H_ZK_10`, añade
la ecuación del cable constante \(w_0-1\) y aplica `podar_sistema` de
`H_ZK_20` al sistema \((F_k)\). La poda elige índices activos y elimina los
generadores redundantes exhibiendo cofactores

\[
F_k=\sum_{i\in\text{activos}}h_iF_i.
\]

El `.r1cs` podado se vuelve a serializar byte a byte y se reparsea. El
`.sym` se usa solo para conservar el mapa de etiquetas `wire2label`; la
poda es algebraica, no textual.

### 27.2 Certificación end-to-end

El resultado certifica simultáneamente:

1. **Estructura binaria.** El `.r1cs` podado tiene el mismo primo,
   `field_size`, número de cables y `wire2label`; el recuento de
   restricciones baja de \(m\) a \(m_{\text{podado}}\). El `sha256` del
   archivo emitido se recalcula sobre los bytes.
2. **Ideal.** Las bases de Gröbner reducidas del sistema original y del
   podado, con \(w_0-1\), coinciden; la igualdad se comprueba por doble
   inclusión.
3. **Hilbert–Samuel.** Ambos sistemas tienen el mismo
   \(HP_{R/I}(s)\), la misma dimensión de Krull y la misma multiplicidad
   \(e(R/I)\).
4. **Testigo.** El `.wtns` v2 original satisface el sistema original y el
   podado. Un testigo que satisface uno pero no el otro se rechaza.
5. **Frontera.** La equivalencia bilateral de `H_ZK_16` sobre la frontera
   declarada (por defecto, el cable constante es la única variable interna)
   sigue siendo cierta tras la poda.

La interfaz `--podar-r1cs` emite el `.r1cs` podado con `--salida-r1cs`,
resume el certificado con `--json` y devuelve `RC 1` ante un `.wtns`
inválido, un binario corrupto o un truncamiento.

### 27.3 Caso BN254 medido

El fixture `asignacion_lineal_redundante_bn254` tiene 5 cables y 5
restricciones. La restricción \(w_1+w_2-5=0\) es combinación de \(w_1-2=0\)
y \(w_2-3=0\). El testigo \([1,2,3,4,6]\) satisface el sistema original y el
podado.

| Magnitud | Antes | Después |
|---|---|---|
| Restricciones | 5 | 4 |
| Ideal con \(w_0-1\) | \(I\) | \(I\) |
| \(HP_{R/I}(s)\) | mismo | mismo |
| \(e(R/I)\) | 1 | 1 |
| Testigo válido | sí | sí |
| Frontera equivalente | — | sí |

El `.r1cs` podado se reemite y reparsea; su `sha256` es
`e31a6a18eeb0a7123c129cc7df239f86ba756789ad73486f37ad5c89a0722141`.
La poda conserva el ideal y el punto, pero no afirma que el circuito podado
sea mínimo en número de cables ni que preserve el coste de testigo.

## 28. Homología de Koszul y fibra de Noether (H_ZK_23)

### 28.1 Complejo de Koszul y anulación de \(H_1\)

Sea \(F=(f_1,\dots,f_c)\) una sucesión en
\(R=\mathbb F_p[x_1,\dots,x_k]\). El complejo de Koszul \(K_\bullet(F)\) es

\[
K_2=R^{\binom{c}{2}}\xrightarrow{d_2}K_1=R^c\xrightarrow{d_1}R,
\qquad d_1(e_i)=f_i,\quad
d_2(e_{ij})=f_j e_i-f_i e_j .
\]

La imagen de \(d_2\) está generada por las **sizigias triviales de Koszul**

\[
\kappa_{ij}=f_j e_i-f_i e_j,
\qquad i<j,
\]

que satisfacen \(\sum_k\kappa_{ij,k}f_k\equiv0\) por construcción. Con
\(K_2(F)=\operatorname{im}d_2\), la homología de primer grado es

\[
H_1(K_\bullet(F))
=\ker d_1/\operatorname{im}d_2
=\operatorname{Syz}_1(F)/K_2(F).
\]

La sucesión \(F\) es regular si y solo si \(H_1(K_\bullet(F))=0\). Para el
ideal \(I=\langle F\rangle\), la igualdad \(c=\operatorname{codim}I\) junto
con \(H_1=0\) certifica que \(I\) es **intersección completa** con la
sucesión dada. El certificado no compara ideales generados por otras bases:
reduce una base de Gröbner del módulo \(\operatorname{Syz}_1(F)\) módulo el
submódulo generado por las \(\binom{c}{2}\) sizigias de Koszul, mediante
división exacta de módulos, y publica el número de generadores residuales

\[
\dim H_1(K_\bullet(F))=|S_1|-\operatorname{rango}_{K_2}(S_1).
\]

Cuando el residuo es no nulo se exhibe un testigo explícito
\(s\in\operatorname{Syz}_1(F)\setminus K_2(F)\), con sus coeficientes y su
forma normal no nula.

### 28.2 Especialización de una fibra de Noether

Sea \(d=\dim R/I\). Un conjunto \(U=\{x_{u_1},\dots,x_{u_d}\}\) es
**algebraicamente independiente módulo \(I\)** si
\(I\cap\mathbb F_p[U]=0\). El certificado lo comprueba por eliminación: la
base de Gröbner permutada no contiene ningún elemento que dependa solo de
las variables restantes. Fijado \(u_0\in\mathbb F_p^d\), la fibra es

\[
I_{u_0}=\{f(u_0,x_{\bar U}):f\in I\}\subset
\mathbb F_p[x_j:j\notin U].
\]

El certificado verifica \(\dim I_{u_0}=0\) y mide las multiplicidades de
Hilbert–Samuel global y de la fibra,

\[
e(R/I),\qquad e(R_{u_0}/I_{u_0}).
\]

Si la proyección es plana en \(u_0\), ambas coinciden; la coincidencia es
una propiedad medida, no una consecuencia de la independencia algebraica.
Se define `plano = independiente and e_fibra == e_global`. La finitud de la
proyección se certifica por relaciones mónicas de cada variable restante.

### 28.3 Casos BN254 medidos

| Caso | \(k\) | \(c\) | \(\binom{c}{2}\) | \(\dim H_1\) | \(\dim R/I\) | \(\operatorname{codim}\) | Int. completa | Testigo |
|---|---|---|---|---|---|---|---|---|
| `num2bits3_podado_bn254` | 4 | 4 | 6 | 0 | 0 | 4 | sí | no |
| `no_koszul_bn254` | 3 | 2 | 1 | 1 | 2 | 1 | no | sí, índice 0 |

En `num2bits3_podado_bn254` las cuatro restricciones
\(b_i^2-b_i\), \(i=0,1,2\), y \(4b_2+2b_1+b_0-1\) forman una sucesión
regular: las seis sizigias de Koszul agotan \(\operatorname{Syz}_1\) y
\(H_1=0\). En `no_koszul_bn254` la sucesión \((xy,xz)\) tiene una sola
sizigia de Koszul \(\kappa=(xz,-xy)\) y una sizigia no Koszul
\(s=(z,-y)\), pues

\[
z\cdot(xy)-y\cdot(xz)=0,
\qquad s\notin R\,(xz,-xy).
\]

Por eso \(\dim H_1=1\) y el ideal no es intersección completa con esa
sucesión: \(\operatorname{codim}\langle xy,xz\rangle=1\neq c=2\).

| Caso de fibra | \(U\) | \(u_0\) | \(e(R/I)\) | \(e(R_{u_0}/I_{u_0})\) | Plana |
|---|---|---|---|---|---|
| `num2bits3_vulnerable_fibra_bn254` | \(\{0,1\}\) | \((2,2)\) | 1 | 1 | sí |
| `mux1_aritmetico_fibra_bn254` | \(\{2,3\}\) | \((2,2)\) | 2 | 2 | sí |
| `is_zero_blindado_fibra_bn254` | \(\{2\}\) | \((2)\) | 3 | 2 | no |
| `mux1_aritmetico_sin_booleano_fibra_bn254` | \(\{2,4,5\}\) | \((2,2,2)\) | 3 | 1 | no |
| `mux1_aritmetico_conjunto_maximal_fibra_bn254` | \(\{2,4\}\) | \((2,2)\) | 2 | 1 | no |

En las dos familias planas la fibra conserva la multiplicidad global. En las
tres fronteras no planas la proyección no es finita o la multiplicidad cae;
el certificado lo publica como `plano=False` y no extrapola la coincidencia.
En todos los casos \(\dim I_{u_0}=0\) y la independencia algebraica de \(U\)
se verifica.

## 29. Auditoría binaria de ambigüedad de salida (H_ZK_24)

### 29.1 Del artefacto al ideal residual

El auditor recibe los tres artefactos iden3: `.r1cs` v1, `.sym` y `.wtns`
v2. Reparsea el `.r1cs` y el `.sym` con el parser estricto de `H_ZK_10`,
valida el `.wtns` contra el circuito (primo, número de cables, \(w_0=1\) y
\((Aw)\circ(Bw)=Cw\)) y rechaza con `RC 1` cualquier artefacto inválido,
mutado o incoherente. Fija el cable constante \(w_0=1\) y las variables
públicas declaradas con los valores del testigo original. Las restricciones
restantes,

\[
F_k(w)=(A_k\cdot w)(B_k\cdot w)-C_k\cdot w,
\]

generan un ideal residual \(I\) en los cables privados. Sobre él se calcula:

* \(\dim_{\mathrm{Krull}}I\) y la multiplicidad de Hilbert–Samuel \(e\);
* el eliminador \(m_{\mathrm{out}}=I\cap\mathbb F_p[\text{out}]\), que es
  principal, y sus raíces en \(\mathbb F_p\), esto es, los valores de salida
  compatibles con las entradas públicas fijadas;
* el jacobiano de \(I\) evaluado en el testigo original y su rango.

Si la salida tiene un único valor admisible el resultado es `seguro_unico`.
Si admite al menos dos, el resultado es `vulnerable_forjable` y se sintetiza
un segundo testigo \(w'\) con las mismas entradas públicas y una salida
distinta. El `.wtns` v2 de \(w'\) se serializa byte a byte, se vuelve a
parsear y se comprueba contra el mismo `.r1cs`:

\[
(Aw')\circ(Bw')=Cw'\pmod p.
\]

La forja es una demostración controlada sobre fixtures propios; no es un
ataque a un `.r1cs` de terceros ni una prueba de *soundness*.

### 29.2 Fixtures y resultados medidos

El gadget `IsZero` vulnerable usa tres cables \((w_0,w_{\mathrm{out}},
w_{\mathrm{in}})\) y dos restricciones

\[
w_{\mathrm{out}}^2-w_{\mathrm{out}}=0,
\qquad w_{\mathrm{in}}\,w_{\mathrm{out}}=0,
\]

con público \(w_{\mathrm{in}}\). Con \(w_{\mathrm{in}}=0\) la salida admite
\(w_{\mathrm{out}}\in\{0,1\}\): el testigo original es \([1,0,0]\) y la forja
es \([1,1,0]\). El `IsZero` blindado añade un cable inverso
\(w_{\mathrm{inv}}\) y la restricción \(w_{\mathrm{in}}w_{\mathrm{inv}}+
w_{\mathrm{out}}-1=0\), que fuerza \(w_{\mathrm{out}}=1\) cuando
\(w_{\mathrm{in}}=0\).

| Fixture | Cables | Restricciones | \(m_{\mathrm{out}}\) | Valores | \(\dim\) | \(e\) | Rango Jac. | Clasificación |
|---|---|---|---|---|---|---|---|---|
| `is_zero_vulnerable_bn254` | 3 | 2 | \(s(s-1)\) | \(\{0,1\}\) | 0 | 2 | 1 | `vulnerable_forjable` |
| `is_zero_blindado_binario_bn254` | 4 | 3 | \(s-1\) | \(\{1\}\) | 1 | 1 | 1 | `seguro_unico` |

En el fixture vulnerable el `.wtns` forjado tiene `sha256`
`9a69d8e6865e05b43f394cf998acd133ff9805423b7d6fa6bc4e768ca7a6cb54`,
reparsea con 3 cables y satisface ambas restricciones. En el blindado no se
emite forja: `num_testigos_forjados=0`.

La interfaz es:

```sh
python3 -B auditoria_fp.py --auditar-r1cs circuito.r1cs --sym circuito.sym \
    --wtns circuito.wtns --salida out --publicas in \
    [--forjar-wtns forjado.wtns] [--json]
```

Devuelve `RC 0` para `seguro_unico`, `RC 2` para `vulnerable_forjable` y
`RC 1` si un artefacto es inválido. `--forjar-wtns` solo escribe archivo en
el caso vulnerable. La salida y las públicas pueden darse por índice de
cable o por nombre del `.sym`.

## 30. Lugar discriminante de Noether (H_ZK_25)

### 30.1 Definición y cálculo

Sea \(I\subseteq\mathbb F_p[x_0,\dots,x_{k-1}]\) un ideal con
\(\dim I=d\ge1\) y sea \(U\subset\{x_0,\dots,x_{k-1}\}\) con
\(|U|=d\) algebraicamente independiente módulo \(I\). Escribimos
\(W=\{x_i\}\setminus U\) y ordenamos físicamente las coordenadas como
\(W>U\). Se calcula la base de Gröbner reducida \(G\) respecto del orden de
bloques, implementado como la permutación \(W+U\) con orden `lex` puro y
despermutación posterior. Cada \(g\in G\) se escribe como polinomio en las
variables internas \(W\),

\[
g=\sum_{\alpha\in\mathbb N^{|W|}}c_{\alpha}(U)\,x^{\alpha},
\qquad c_\alpha\in\mathbb F_p[U],
\]

y sea \(c_{\alpha^*}\) el coeficiente líder para el monomio maximal
\(\alpha^*\) en el orden inducido. El **lugar discriminante de Noether** es

\[
\Delta_{\mathrm{Noether}}(U)
=\prod_{c\in C}\operatorname{monic}(c)\in\mathbb F_p[U],
\]

donde \(C\) es el conjunto de coeficientes líderes no constantes distintos
de la base, ya despermutados a las coordenadas originales. El producto se
publica como polinomio denso en \(\mathbb F_p[U]\) y se comprueba que no
depende de ninguna variable de \(W\).

Se rechaza el cálculo con `DiscriminanteInvalido` si \(p\) no es primo, si
\(|U|\ne d\), si \(I\cap\mathbb F_p[U]\ne0\) (independencia fallida), o si
alguna variable interna no tiene potencia pura en \(\mathrm{LM}(G)\)
(finitud genérica fallida). El estado `no_independiente` publica el grado
del polinomio no nulo hallado en \(\mathbb F_p[U]\).

### 30.2 Dicotomía genérico/singular

Sobre un punto \(u_0\in\mathbb F_p^d\) con \(\Delta(u_0)\ne0\), la fibra
\(I_{u_0}\) es cero dimensional, plana y de multiplicidad constante
\(e_{\mathrm{gen}}\), igual a la del ideal total para la proyección. Sobre
un punto con \(\Delta(u_0)=0\), la planitud se rompe de forma exacta: se
mide \(\dim I_{u_0}>0\), o \(I_{u_0}=\langle1\rangle\), o un salto en la
multiplicidad de Hilbert–Samuel. El certificado registra cada fibra con
\(\Delta(u_0)\), su dimensión, multiplicidad e ideal unitario, y clasifica
el punto como `generica` o `singular`, y la fibra como `dim0_plana`,
`dim0_singular`, `dim_positiva_singular` o `vacia_unitaria`.

### 30.3 Fixtures y resultados medidos

| Fixture | \(\dim\) | \(U\) | \(\Delta\) | \(\deg\) | Genérica \(e\) | Singular |
|---|---|---|---|---|---|---|
| `is_zero_blindado_discriminante_bn254` | 1 | [0] | \(u_0\) | 1 | 1 | \(\dim1\) |
| `num2bits3_vulnerable_discriminante_bn254` | 2 | [0,1] | \(1\) | 0 | 1 | frontera |
| `mux1_aritmetico_discriminante_bn254` | 2 | [2,3] | \(1\) | 0 | 2 | frontera |
| `mux1_sin_booleano_discriminante_bn254` | 3 | [2,4,5] | \(u_5\) | 1 | 1 | \(\dim1\) |
| `ramificacion_nilpotente_discriminante_bn254` | 1 | [1] | \(u_1\) | 1 | 1 | \(e:1\to2\) |

Los fixtures con \(\Delta\) constante no tienen lugar singular sobre
\(\mathbb F_p\): se declara **frontera**, no una tabla singular ficticia. En
`mux1_aritmetico` se rechazan además \(U=[2,3,0]\) con
`dimension_insuficiente` y \(U=[2,3,4]\) con `no_independiente`, certificando
que la elección de \(U\) es estricta. El discriminante es cuadrado libre en
todos los casos medidos (`gcd(Δ, ∂Δ/∂u)=1` para cada \(u\in U\)).

## 31. Blindaje constructivo y composición binaria (H_ZK_26)

### 31.1 Blindaje de `IsZero`

El gadget `IsZero` vulnerable (H_ZK_24) impone
\(w_{\mathrm{out}}^2-w_{\mathrm{out}}=0\) y
\(w_{\mathrm{in}}w_{\mathrm{out}}=0\). Se detectan ambas restricciones por
igualdad polinómica y se añade un cable auxiliar \(\mathrm{inv}\) con la
restricción

\[
w_{\mathrm{in}}\,w_{\mathrm{inv}}+w_{\mathrm{out}}-1=0.
\]

El `.r1cs` v1 se reemite con un cable y una restricción más; el `.sym` añade
la etiqueta `inv`. Dado un `.wtns` v2 válido del circuito original, se
levanta el testigo con

\[
w_{\mathrm{inv}}=
\begin{cases}
0, & w_{\mathrm{in}}=0\ (\text{y entonces }w_{\mathrm{out}}=1),\\
(1-w_{\mathrm{out}})\,w_{\mathrm{in}}^{-1}, & w_{\mathrm{in}}\ne0.
\end{cases}
\]

Si \(w_{\mathrm{in}}=0\) pero \(w_{\mathrm{out}}\ne1\), se lanza
`FormatoWtnsInvalido`: no se inventa un testigo. El resultado se reparsea,
se comprueba que el testigo levantado satisface las tres restricciones y se
audita con el auditor binario: la salida queda única y no hay forjas.

| Caso | Cables | Restricciones | \(w_{\mathrm{inv}}\) | Salida | Forjas |
|---|---|---|---|---|---|
| `is_zero_blindado_r1cs_in_0_bn254` | 4 | 3 | 0 | \(\{1\}\) | 0 |
| `is_zero_blindado_r1cs_in_7_bn254` | 4 | 3 | \(7^{-1}\) | \(\{0\}\) | 0 |

### 31.2 Composición de dos módulos

La rutina `componer_y_auditar_r1cs` recibe dos módulos, cada uno con
`.r1cs` v1, `.sym` y `.wtns` v2 sobre el mismo primo y `field_size`, y una
frontera de pares \((c_1,c_2)\) que identifican el cable \(c_1\) del primer
módulo con el \(c_2\) del segundo. Un union-find comparte el cable constante
\(0\); los cables identificados deben tener el mismo valor en ambos
testigos (si no, `FronteraInconsistente`, `RC 1`). Se reemiten `.r1cs`,
`.sym` y `.wtns` con la salida en el cable \(1\) y las públicas a
continuación (convención iden3), y se audita la salida del compuesto.

| Cadena | Cables | Restricciones | Públicas | Salida | Forjas | Clasificación |
|---|---|---|---|---|---|---|
| `cadena_is_zero_vulnerable_bn254` | 4 | 4 | 1 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| `cadena_is_zero_blindada_bn254` | 6 | 6 | 1 | \(\{0\}\) | 0 | `seguro_unico` |

La cadena vulnerable encadena \(\mathrm{out}_1\to\mathrm{in}_2\) y conserva
la ambigüedad: se emite un `.wtns` forjado que cambia la salida y conserva
las públicas. La cadena blindada hereda el escudo en ambos módulos y fija la
salida en \(0\). La frontera inconsistente se rechaza con `RC 1`.

La interfaz es:

```sh
python3 -B auditoria_fp.py --blindar-is-zero circuito.r1cs --sym circuito.sym \
    --wtns circuito.wtns [--entrada in] [--salida out] \
    [--salida-r1cs prefijo] [--json]

python3 -B auditoria_fp.py --componer-r1cs a.r1cs --sym a.sym --wtns a.wtns \
    --r1cs-2 b.r1cs --sym-2 b.sym --wtns-2 b.wtns --frontera "1:2" \
    --salida "2:1" --publicas "1:2" [--salida-r1cs prefijo] [--json]
```

`--blindar-is-zero` devuelve `RC 0` al certificar salida única y `RC 1` si
un artefacto es inválido o mutado. `--componer-r1cs` devuelve `RC 0` para
`seguro_unico`, `RC 2` para `vulnerable_forjable` y `RC 1` si la frontera es
inconsistente o un artefacto es inválido.

## 32. Jacobiano formal y suavidad de Zariski (H_ZK_27)

### 32.1 Espacio tangente y criterio jacobiano

Sea \(I=\langle f_1,\dots,f_m\rangle\subseteq\mathbb F_p[x_0,\dots,x_{n-1}]\)
con \(\dim I=d\) y sea \(V(I)\) su conjunto de ceros sobre
\(\overline{\mathbb F_p}\). Para un punto racional \(x\in\mathbb F_p^n\) el
**espacio tangente de Zariski** es

\[
T_xV(I)=\ker J_F(x),\qquad
J_F=\left(\frac{\partial f_i}{\partial x_j}\right)_{i,j},
\]

de modo que \(\dim T_x=n-\operatorname{rango}J_F(x)\). El criterio
jacobiano garantiza, para \(x\in V(I)\),

\[
\dim T_xV(I)\ \ge\ \dim_xV(I)\ \ge\ \dim V(I)=d,
\]

con igualdad en \(x\) si y solo si \(x\) es un punto liso. La implementación
calcula las derivadas formales \(\partial f_i/\partial x_j\) como polinomios
exactos, las evalúa en \(x\), obtiene el rango por eliminación modular y una
base exacta del núcleo, y compara \(\dim T_x\) con \(d=\dim R/I\) certificado
por `certificado_krull`. Todo es `int` y `pow` modular; no hay `float`.

### 32.2 Lugar singular por menores

El **lugar singular** de \(V(I)\) es

\[
\operatorname{Sing}(I)=I+I_{n-d}(J_F),
\]

donde \(I_{n-d}(J_F)\) es el ideal generado por los menores de tamaño
\(n-d\) de la matriz jacobiana (los determinantes de todas las submatrices
\((n-d)\times(n-d)\)). Si \(d=n\), \(\operatorname{Sing}(I)=I\) y el lugar es
vacío cuando \(I=\langle1\rangle\). Se construyen los menores como
polinomios exactos, se eliminan duplicados y se calcula una base de Gröbner
de \(I+I_{n-d}(J_F)\). Si el resultado es el ideal unitario, la variedad es
lisa en todos sus puntos; si no, los generadores de la base describen el
lugar singular exacto.

### 32.3 Fixtures y resultados medidos

| Fixture | \(n\) | \(d\) | \(\operatorname{codim}\) | Testigos | \(\dim T_x\) | \(\operatorname{Sing}(I)\) |
|---|---|---|---|---|---|---|
| `num2bits3_podado_suavidad_bn254` | 4 | 0 | 4 | 8 | 0 | \(\langle1\rangle\) |
| `is_zero_blindado_suavidad_bn254` | 4 | 1 | 3 | 2 | 1 | \(\langle1\rangle\) |
| `raiz_doble_nilpotente_suavidad_bn254` | 1 | 0 | 1 | 1 | 1 | \(\langle x-1\rangle\) |

En `num2bits3_podado` los ocho puntos booleanos son lisos con jacobiano
\(4\times4\) invertible y \(\operatorname{Sing}(I)=\langle1\rangle\). En
`is_zero_blindado` los dos puntos racionales medidos, \((7,0,7^{-1},0)\) y
\((0,1,0,1)\), tienen rango \(3\) y \(\dim T_x=1=d\), luego son lisos y
\(\operatorname{Sing}(I)=\langle1\rangle\). En `raiz_doble_nilpotente`,
\(I=\langle(x-1)^2\rangle\) tiene dimensión \(0\) pero el jacobiano se anula
en \(x=1\): \(\dim T_x=1>0\) y \(\operatorname{Sing}(I)=\langle x-1\rangle\).

### 32.4 Corrección publicada

La hipótesis original declaraba que \((w_{\mathrm{in}},w_{\mathrm{out}},
w_{\mathrm{inv}},w)=(0,1,0,1)\) era un punto singular de `is_zero_blindado`.
Es **falso** sobre \(\mathbb F_p\): el jacobiano de
\(\langle w_{\mathrm{in}}w_{\mathrm{out}},\,
w_{\mathrm{in}}w_{\mathrm{inv}}+w_{\mathrm{out}}-1,\,
w-w_{\mathrm{out}}\rangle\) tiene rango \(3\) en ese punto y
\(\dim T_x=4-3=1=\dim R/I\), luego es liso. El discriminante de Noether
\(\Delta(w_{\mathrm{in}})=w_{\mathrm{in}}\) mide la no-planitud de la fibra
\(w_{\mathrm{in}}=0\), no una singularidad de la variedad. El recibo publica
esta corrección en el campo `correccion` del caso correspondiente.

## 33. Composición de cadenas R1CS (H_ZK_28)

### 33.1 Composición de \(k\ge2\) módulos

`componer_cadena_r1cs` recibe \(k\ge2\) módulos, cada uno con `.r1cs` v1,
`.sym` y `.wtns` v2 sobre el mismo primo y `field_size`, y una lista de
enlaces de frontera. Cada enlace es un par de extremos
\((m_i{:}c_i)=(m_j{:}c_j)\) con \(m\in\{1,\dots,k\}\) y \(c\) un índice de
cable o un nombre del `.sym` de ese módulo. Un union-find identifica los
cables enlazados y comparte el cable constante \(0\) de todos los módulos.
Cada cable no constante puede aparecer en como máximo un enlace.

Los testigos se fusionan cable a cable. Si dos módulos discrepan en un cable
identificado se lanza `FronteraInconsistente` y la composición se rechaza con
`RC 1`; no se inventa un testigo. La salida declarada se coloca en el cable
\(1\) del compuesto, las variables públicas a continuación y el resto como
privadas (convención iden3). El `.r1cs`, `.sym` y `.wtns` compuestos se
reparsean, se comprueba que el testigo fusionado satisface todas las
restricciones y se audita la salida con el eliminador exacto.

### 33.2 Propagación del blindaje

Las cadenas medidas son homogéneas: tres gadgets `IsZero`, cada uno
vulnerable o sustituido por la salida de `blindar_is_zero_r1cs`, enlazados
por \(\mathrm{out}_i\to\mathrm{in}_{i+1}\), con salida
\(\mathrm{out}_3\) y pública \(\mathrm{in}_1\).

| Cadena de 3 `IsZero` | Cables | Restricciones | Salida | Forjas | Clasificación |
|---|---|---|---|---|---|
| todos vulnerables | 5 | 6 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| todos blindados | 8 | 9 | \(\{1\}\) | 0 | `seguro_unico` |
| primer eslabón vulnerable | 7 | 8 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| eslabón central vulnerable | 7 | 8 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| último eslabón vulnerable | 7 | 8 | \(\{0,1\}\) | 1 | `vulnerable_forjable` |
| frontera inconsistente | — | — | — | — | rechazo `RC 1` |

Un solo eslabón vulnerable hace forjable la cadena completa, aunque los otros
dos estén blindados: la ambigüedad de un `out` se propaga como entrada del
siguiente módulo y atraviesa los escudos. En el caso vulnerable se emite un
`.wtns` forjado completo que reparsea, satisface el `.r1cs` compuesto, cambia
la salida y conserva las entradas públicas. Reemplazar los tres eslabones por
la salida de `blindar_is_zero_r1cs` sella la cadena (`seguro_unico`, 0
forjas). La frontera inconsistente se rechaza sin emitir artefactos.

La interfaz es:

```sh
python3 -B auditoria_fp.py --componer-cadena-r1cs a.r1cs,b.r1cs,c.r1cs \
    --sym-cadena a.sym,b.sym,c.sym --wtns-cadena a.wtns,b.wtns,c.wtns \
    --frontera "1:out=2:in,2:out=3:in" --salida "3:out" \
    --publicas "1:in" [--salida-r1cs prefijo] [--json]
```

Devuelve `RC 0` para `seguro_unico`, `RC 2` para `vulnerable_forjable` y
`RC 1` si la frontera es inconsistente, faltan módulos o un artefacto es
inválido.

## 34. Cono tangente, multiplicidad de Samuel y ramificación diferencial (H_ZK_29)

### 34.1 Traslación exacta y componente inicial

Sea \(I=\langle f_1,\dots,f_m\rangle\subseteq\mathbb F_p[x_0,\dots,x_{n-1}]\)
y \(x\in\mathbb F_p^n\) un punto racional. Se traslada cada generador
exactamente,

\[
f_i(x+h)=\sum_{\alpha} c_{i,\alpha}(x)\,h^{\alpha},
\]

donde la suma se calcula sobre \(\mathbb F_p\) con el desarrollo binomial
completo (sin truncar y sin `float`). Si \(f_i(x)\neq0\), el punto está
`fuera_de_variedad`. Si \(f_i(x)=0\) para todo \(i\), se toma la componente
homogénea de menor grado \(\operatorname{in}_x f_i\) y se define el **cono
tangente**

\[
\operatorname{in}_x I=\langle \operatorname{in}_x f_1,\dots,
\operatorname{in}_x f_m\rangle .
\]

El cono es un ideal homogéneo; su dimensión de Krull y su función de Hilbert
se calculan con las rutinas exactas `auditar_hilbert` y `p_dimension_krull`.
En dimensión \(0\) el grado del cono es la **multiplicidad de Samuel**
\(\mu_x(I)=e(R/\operatorname{in}_x I)\), que coincide con
\(\dim_{\mathbb F_p}R/\operatorname{in}_x I\). En dimensión positiva se
publica la multiplicidad como grado de Hilbert–Samuel y no como número de
puntos, porque el cono es entonces una variedad positiva.

### 34.2 Ramas y clasificación

Si el cono es cero-dimensional, el número de ramas se certifica como el
grado del radical:

\[
\#\text{ramas}=\dim_{\mathbb F_p}R/\sqrt{\operatorname{in}_x I},
\]

recalculado con `radical_ideal` y `auditar_hilbert`; el campo
`num_ramas_certificado` queda en `True`. En dimensión positiva no se cuenta
un grado de radical cero-dimensional; se publica la multiplicidad del cono y
`num_ramas_certificado = False`, sin presentar el valor como recuento de
ramas.

Cada testigo se clasifica en uno de estos estados:

* `fuera_de_variedad`: algún \(f_i(x)\neq0\);
* `inconsistente`: el testigo no satisface el sistema declarado;
* `singular_ramas`: \(\dim T_x>\dim I\) y el cono positivo tiene más de una
  rama;
* `singular`: \(\dim T_x>\dim I\) sin descomposición de ramas certificada;
* `liso_reducido`: \(\dim T_x=\dim I\) y el cono es reducido de grado \(1\);
* `engrosamiento_nilpotente`: \(\dim T_x>\dim I\) con cono de una sola rama
  y multiplicidad mayor que uno.

### 34.3 Proyección diferencial

Sea \(\pi:\mathbb A^n\to\mathbb A^{|B|}\) la proyección a las coordenadas
\(B\subseteq\{x_0,\dots,x_{n-1}\}\). El diferencial en \(x\) es

\[
d\pi_x:\ker J_F(x)\longrightarrow \mathbb F_p^{B},\qquad
h\longmapsto (h_b)_{b\in B}.
\]

Se publican `rango_diferencial`, `dimension_nucleo_diferencial` y una base
`base_nucleo_diferencial`. La proyección es `etale` cuando
\(\dim\ker J_F(x)=\dim\ker d\pi_x\) y
\(\dim T_x=|B|\); es `ramificado_vertical` cuando
\(\ker d\pi_x\neq0\). Con \(B=\varnothing\) la proyección es al punto
\(\operatorname{Spec}\mathbb F_p\) y cualquier dirección tangente es vertical,
de modo que `etale` es falso salvo que \(\dim T_x=0\).

### 34.4 Fixtures y resultados medidos

| Fixture | \(\dim\) | \(\mu\) | Ramas | Clasificación | Rango / núcleo | Etale |
|---|---|---|---|---|---|---|
| `num2bits3_podado_cono_bn254` | 0 | 1 | 1 | `liso_reducido` (8 puntos) | — | sí |
| `raiz_doble_cono_bn254` | 0 | 2 | 1 | `engrosamiento_nilpotente` | 0 / 1 | no |
| `cruce_nodal_cono_bn254` | 1 | 2 | 2 | `singular_ramas` | 1 / 1 | no |
| `is_zero_blindado_cono_bn254` | 1 | 1 | — | `liso_reducido` / `singular` | 1/0 y 0/1 | \(T,F\) |

En `raiz_doble_cono_bn254`, \(I=\langle(x-1)^2\rangle\) tiene cono
\(\langle h^2\rangle\): dimensión \(0\), multiplicidad \(2\), una sola rama
y jacobiano nulo, luego `engrosamiento_nilpotente`. En
`cruce_nodal_cono_bn254`, \(I=\langle xy\rangle\) tiene cono
\(\langle h_xh_y\rangle\): dimensión \(1\), multiplicidad \(2\), dos ramas
\(h_x=0\) y \(h_y=0\), y proyección a \(x\) con núcleo vertical
\(\langle\partial_y\rangle\). En `is_zero_blindado_cono_bn254` el primer
testigo admite proyección etale y el segundo no, lo que muestra que la
propiedad es local al punto.

## 35. DAG R1CS con abanico y corte mínimo de blindaje (H_ZK_30)

### 35.1 Composición de un DAG

Un DAG de módulos R1CS es una tupla \((M_1,\dots,M_r,E,s,P)\), donde
\(E\subseteq (\text{módulo},\text{cable})^2\) son las fronteras dirigidas.
Se usa un union-find sobre pares \((\text{módulo},\text{cable})\) que fusiona
cada origen con su destino. Se permiten **fuentes repetidas** (un cable que
alimenta varios módulos), pero se rechazan:

* dos enlaces con el mismo destino, porque un cable no puede tener dos
  fuentes;
* enlaces de un módulo consigo mismo;
* enlaces redundantes que repiten un par ya fusionado;
* el cable constante \(w_0=1\) en la frontera;
* ciclos en el grafo de módulos, que se detectan con un orden topológico.

El compuesto coloca la salida declarada en el cable \(1\), las variables
públicas a continuación y el resto de cables según el orden topológico. El
testigo se fusiona cable a cable; si dos módulos dan valores distintos al
mismo cable, se lanza `FronteraInconsistente` y la composición se rechaza con
`RC 1`. Se publican `orden_topologico`, `aristas`, `n_wires`,
`fuentes_con_abanico` y `grados_salida`.

### 35.2 Culpables locales y corte mínimo

`diagnosticar_culpables_dag` audita cada módulo de forma aislada, con su
salida en el cable \(1\) y sus públicas en \(2,\dots\), y marca en
`culpables` los módulos con clasificación local `vulnerable_forjable`. No
propaga una vulnerabilidad global: un módulo puede ser localmente vulnerable
y no ser explotable en el DAG completo.

Sobre el conjunto de culpables se enumeran los subconjuntos por cardinalidad
creciente y, dentro de cada cardinalidad, en orden lexicográfico. Para cada
subconjunto se aplica el blindaje

\[
w_{\mathrm{out}}=w_{\mathrm{testigo}}
\]

al módulo correspondiente y se vuelve a auditar el DAG completo. El primer
subconjunto que produce `seguro_unico` es el `corte_minimo`. Los culpables
que no pertenecen al corte se publican en `enmascarados`. Los estados son:

* `sellado`: hay corte no vacío y el DAG enmascarado es `seguro_unico`;
* `seguro_sin_corte`: el DAG ya es `seguro_unico` sin máscaras, aunque haya
  culpables locales;
* `vulnerable_forjable`: ningún subconjunto probado sella el DAG.

### 35.3 Fixtures y resultados medidos

| DAG diamante | Salida | Forjas | Culpables | Corte | Enmascarados | Estado |
|---|---|---|---|---|---|---|
| `dag_diamante_cero_vulnerable_bn254` | \(\{0,1\}\) | 1 | \(\{2\}\) | \(\{2\}\) | \(\varnothing\) | `sellado` |
| `dag_diamante_siete_seguro_bn254` | \(\{0\}\) | 0 | \(\{3\}\) | \(\varnothing\) | \(\{3\}\) | `seguro_sin_corte` |

En el primer diamante, `1:out` alimenta a la vez al `IsZero` central y al
módulo «distinto de siete»; el `IsZero` central es localmente vulnerable y su
máscara sella el DAG, que pasa de una forja a cero. En el segundo, el módulo
«distinto de siete» sigue siendo localmente vulnerable, pero la entrada
pública \(7\) fuerza la salida única: no se necesita máscara y el culpable
queda `enmascarado` por la restricción pública.

```sh
python3 -B auditoria_fp.py --componer-dag-r1cs a.r1cs,b.r1cs,c.r1cs,d.r1cs \
    --sym-dag a.sym,b.sym,c.sym,d.sym --wtns-dag a.wtns,b.wtns,c.wtns,d.wtns \
    --frontera "1:out=2:in,1:out=3:in,2:out=4:in,3:out=4:in" \
    --salida "4:out" --publicas "1:in" [--salida-r1cs prefijo] [--json]
```

Devuelve `RC 0` cuando el DAG enmascarado es `seguro_unico`, `RC 2` si sigue
siendo `vulnerable_forjable` y `RC 1` si la frontera, el DAG o un artefacto
es inválido.

## 36. Energía, simetría trifásica y colapso de tensión (H_ZK_31)

### 36.1 Red de tres nudos e identidad de Tellegen–Joule

La red en anillo \(1-2-3\) tiene tres aristas con resistencias \(R_e\neq0\),
corrientes \(I_e\), tensiones nodales \(V_v\) e inyecciones \(J_v\) que
satisfacen \(\sum_v J_v=0\). El ideal de red está generado por

\[
  V_u-V_v-R_eI_e=0,\qquad
  I_{\text{sal}}-I_{\text{ent}}=J_v,\qquad
  V_1+V_2+V_3=0 .
\]

La potencia disipada se acopla con \(P-\sum_e R_eI_e^2=0\). Sobre el ideal
sellado se cumple la identidad de Tellegen–Joule

\[
  \sum_v V_vJ_v-\sum_e R_eI_e^2=0 .
\]

El certificado reduce esa expresión respecto de una base de Gröbner y exige
residuo nulo: `tellegen_identico = True`. La misma identidad se anula
también en el ideal sin la ecuación de Joule, porque no depende de \(P\).

### 36.2 Dicotomía de conservación y energía fantasma

| Rama | Joule | \(\dim\) de Krull | \(\mu\) | Potencia | Fantasma |
|---|---|---|---|---|---|
| `red_energia_tellegen_sellada_bn254` | sí | 0 | 1 | única | no |
| `red_energia_sin_disipacion_bn254` | no | 1 | — | libre | sí |

Al omitir Joule, \(P\) no aparece en ninguna ecuación: la variedad tiene
dimensión de Krull 1. El estado físico sellado \((V,I,P)\) y el testigo
fantasma \((V,I,P+\Delta P)\) con \(\Delta P\neq0\) satisfacen todas las
ecuaciones restantes; el fantasma viola exactamente
\(P-\sum R_eI_e^2=\Delta P\). Con \(R=(1,1,1)\) y \(J=(3,-1,-2)\), la
solución sellada sobre \(\mathbb F_p\) es

\[
  V=\left(1,-\tfrac13,-\tfrac23\right),\quad
  I=\left(\tfrac43,\tfrac13,-\tfrac53\right),\quad
  P=\tfrac{14}{3}.
\]

### 36.3 Simetría \(Z/3Z\)

Sea \(\omega\) una raíz cúbica primitiva de la unidad en \(\mathbb F_p\)
(\(p\equiv1\pmod3\)): \(\omega^3=1\), \(\omega\neq1\) y
\(1+\omega+\omega^2=0\). Las corrientes equilibradas
\((a,\omega a,\omega^2a)\) cumplen

\[
  I_a+I_b+I_c=0,\qquad I_a^2+I_b^2+I_c^2=0,
\]

la rotación \(I_v\mapsto\omega I_v\) ordena cíclicamente las fases y tiene
orden tres. Las potencias por fase \(R_eI_e^2\) se rotan por \(\omega^2\),
\(\omega\) y suman cero. El certificado `simetria_z3` exige todas estas
identidades exactas.

### 36.4 Colapso de tensión

La fibra de colapso es

\[
  I_{\text{colapso}}=\langle V^2-V_{\text{src}}V+RP\rangle
  \subseteq\mathbb F_p[V_{\text{src}},P,V].
\]

Su discriminante es \(\Delta=V_{\text{src}}^2-4RP\). Si \(\Delta\neq0\), la
fibra tiene dos raíces simples, la proyección a \((V_{\text{src}},P)\) es
`etale` y \(\dim\ker d\pi=0\). Si \(\Delta=0\), la raíz es doble, la
multiplicidad de Samuel de la fibra es \(2\), \(\dim\ker d\pi=1\) y la
proyección es `ramificado_vertical`: la tensión de colapso no se despeja
localmente.

| Fixture | \(V_{\text{src}}\) | \(P\) | \(\Delta\) | Raíces | \(\mu\) | \(\ker d\pi\) |
|---|---|---|---|---|---|---|
| `colapso_tension_normal_bn254` | 5 | 6 | 1 | 2, 3 | 1 | 0 |
| `colapso_tension_critico_bn254` | 4 | 4 | 0 | 2 (doble) | 2 | 1 |

## 37. Micro-red de energía en R1CS binario (H_ZK_32)

`construir_microred_r1cs_bn254(blindada)` emite ocho cables
`one, P_load, V_src, V, I, I_sq, P_loss, P_true` y el testigo
\([1,6,5,2,3,9,9,6]\). Las restricciones comunes son

\[
  I\cdot I=I_{\text{sq}},\quad I_{\text{sq}}=P_{\text{loss}},\quad
  V\cdot I=P_{\text{true}},\quad (V_{\text{src}}-V-I)\cdot1=0 .
\]

La variante blindada añade \(P_{\text{load}}=P_{\text{true}}\) y
\(V_{\text{src}}I=P_{\text{load}}+P_{\text{loss}}\), de modo que la potencia
de carga es única. La variante vulnerable sustituye esas dos ecuaciones por
\(P_{\text{load}}(P_{\text{load}}-P_{\text{true}})=0\), que admite la forja
\(P_{\text{load}}=0\). La forja satisface el 100 % de las restricciones y
conserva \(V_{\text{src}},V,I\), pero deja

\[
  V_{\text{src}}I-(P_{\text{load}}+P_{\text{loss}})
  =15-9=6\neq0,
\]

esto es, energía fantasma. El auditor resuelve los cables por nombre en el
`.sym`, comprueba los residuos `joule`, `entrega`, `medida` y `balance`, y
reutiliza el eliminador de salida \(H_ZK_24\) para decidir si
\(P_{\text{load}}\) es único o forjable.

| Variante | Restricciones | \(P_{\text{load}}\) | Clasificación | RC |
|---|---|---|---|---|
| `microred_energia_sellada_bn254` | 6 | \(\{6\}\) | `seguro_unico` | 0 |
| `microred_energia_vulnerable_bn254` | 5 | \(\{0,6\}\) | `vulnerable_forjable` | 2 |

```sh
python3 -B auditoria_fp.py --auditar-energia-r1cs micro.r1cs \
    --sym micro.sym --wtns micro.wtns [--json]
```

## 38. Mallas de Thomson, corrientes circulantes y silla-nodo (H_ZK_33)

### 38.1 Malla, incidencia y mínima disipación

La malla tiene cuatro nudos \(0..3\) y cinco aristas
\(e=(0,1),(1,2),(2,3),(3,0),(0,2)\). Con la matriz de incidencia
\(B\in\mathbb F_p^{4\times5}\), resistencias \(R_e\neq0\), corrientes
\(I_e\), tensiones nodales \(V_v\) e inyecciones \(J_v\) con
\(\sum_vJ_v=0\), el ideal físico está generado por

\[
  V_u-V_v-R_eI_e=0,\qquad BI=J,\qquad
  P-\sum_eR_eI_e^2=0 .
\]

El principio de Thomson afirma que, entre todas las corrientes que
satisfacen \(BI=J\), la que minimiza la disipación
\(P(I)=\sum_eR_eI_e^2\) es la que además satisface KVL. En el certificado
esto se comprueba por KKT: el gradiente \(2RI\) pertenece al espacio fila de
\(B^{\mathsf T}\), de modo que el rango de \(B^{\mathsf T}\) coincide con el
de \([B^{\mathsf T}\mid 2RI]\). Un multiplicador \(\mu\) con
\(B^{\mathsf T}\mu=2RI\) no es otra cosa que el vector de tensiones
nodales, y la ecuación resultante es exactamente la ley de Kirchhoff de
tensiones: por eso el óptimo de Joule y KVL son el mismo objeto.

### 38.2 Conservación sellada y corrientes circulantes

Con \(R=(1,2,3,4,5)\) y \(J=(6,-2,-1,-3)\), la solución física es
\(I=(3,1,1,-2,1)\), \(V=(0,-3,-5,-8)\) y \(P=35\).

| Rama | Ecuación de ciclo | \(\dim\) de Krull | \(\mu\) | Circulantes |
|---|---|---|---|---|
| `malla_thomson_sellada_bn254` | incluida | 0 | 1 | 0 |
| `malla_thomson_sin_kvl_bn254` | omitida | 2 | 2 | 2 |

La malla sellada tiene forma normal nula para las dos ecuaciones de ciclo
\((0,1,2,3)\) y \((4,2,3)\) respecto de su base de Gröbner. Sin ellas, el
ideal contiene las dos familias de corrientes circulantes
\(\delta\in\ker B\):

| Ciclo | \(\delta\) | \(P_{\text{fantasma}}\) | \(\Delta P\) |
|---|---|---|---|
| \((0,1,2,3)\) | \((1,1,1,1,0)\) | 45 | 10 |
| \((4,2,3)\) | \((0,0,1,1,1)\) | 47 | 12 |

Cada \(\delta\) satisface \(B\delta=0\), es no nulo, anula la derivada
primera \(2I^{\mathsf T}R\delta\) en el óptimo y aumenta la potencia en
\(2I^{\mathsf T}R\delta+\delta^{\mathsf T}R\delta
=\delta^{\mathsf T}R\delta\). Los dos testigos
\((I,P)\) y \((I+\delta,P+\delta^{\mathsf T}R\delta)\) satisfacen KCL y
Joule, pero el segundo disipa más: la omisión de KVL equivale a admitir
circulaciones internas que no cambian los nudos pero sí la potencia.

### 38.3 Bifurcación silla-nodo de la curva de carga

La carga reactiva \(P+\mathrm iQ\) a tensión \(V\) sobre una impedancia
\(R+\mathrm iX\) satisface \(V_{\text{src}}V=V^2+RP+XQ\). Reordenada,

\[
  V^2-bV+c=0,\qquad
  b=V_{\text{src}}^2-2(RP+XQ),\qquad
  c=(R^2+X^2)(P^2+Q^2),
\]

con discriminante \(\Delta=b^2-4c\).

| Fixture | \(V_{\text{src}}\) | \(R\) | \(X\) | \(P\) | \(Q\) | \(\Delta\) | Raíces | \(\mu\) | Proyección |
|---|---|---|---|---|---|---|---|---|---|
| `silla_nodo_regular_bn254` | 5 | 1 | 0 | 4 | 0 | 225 | 1, 16 | 1, 1 | `etale` |
| `silla_nodo_reactivo_regular_bn254` | 5 | 3 | 4 | 1 | 2 | \(-491\) | dos simples | 1, 1 | `etale` |
| `silla_nodo_critico_bn254` | 6 | 1 | 0 | 9 | 0 | 0 | 9 (doble) | 2 | `ramificado_vertical` |
| `silla_nodo_reactivo_critico_bn254` | 6 | 1 | 0 | 8 | 6 | 0 | 10 (doble) | 2 | `ramificado_vertical` |

Si \(\Delta\neq0\), las dos raíces son simples, \(\dim\ker d\pi=0\) y la
proyección a \((P,Q)\) es `etale`. Si \(\Delta=0\), la raíz doble es
\(b/2\), la multiplicidad de Samuel de la fibra es 2,
\(\dim\ker d\pi=1\) y la proyección es `ramificado_vertical`: cerca del
punto crítico la tensión no se despeja localmente y la fibra engrosa. La
curva deja de ser localmente una gráfica y aparece la silla-nodo.

## 39. Flujo de malla Thomson en R1CS binario (H_ZK_34)

`construir_malla_thomson_r1cs_bn254(blindada)` emite doce cables
`one, P, I_0..I_4, S_0..S_4` y el testigo
\([1,35,3,1,1,-2,1,9,1,1,4,1]\). Las restricciones comunes son

\[
  I_e\cdot I_e=S_e\ (5),\qquad BI=J\ (4),\qquad
  P-\sum_eR_eS_e=0\ (1).
\]

La variante blindada añade las dos ecuaciones de ciclo
\(\sum_{e\in c}R_eI_e=0\), que sellan KVL y fijan la potencia. La variante
vulnerable las omite y deja \(P\) libre.

| Variante | Restricciones | \(P\) | \(\dim\) de Krull | \(\mu\) | Clasificación | RC |
|---|---|---|---|---|---|---|
| `malla_thomson_sellada_bn254` | 12 | \(\{35\}\) | 0 | 1 | `seguro_unico` | 0 |
| `malla_thomson_sin_kvl_bn254` | 10 | \(p\) valores | 2 | 4 | `vulnerable_forjable` | 2 |

La corriente circulante \(\delta=(1,1,1,1,0)\) produce el testigo forjado
\([1,45,4,2,2,-1,1,16,4,4,1,1]\), que satisface el 100 % de las
restricciones, conserva KCL y los cuadrados, y sube la potencia de 35 a 45
con disipación extra 10. El auditor resuelve los cables por nombre en el
`.sym`, verifica que el testigo satisface el `.r1cs`, reduce cada forma de
ciclo módulo la base de Gröbner para decidir si KVL está sellada, mide la
dimensión de Krull del cociente y la multiplicidad de Samuel, y publica el
`.wtns` forjado con su `sha256` y su reparseo. La multiplicidad 4 del modelo
vulnerable, frente a la 2 de la malla sin auxiliares, es la que imponen las
cinco variables \(S_e\) acopladas por \(S_e=I_e^2\).

```sh
python3 -B auditoria_fp.py --auditar-flujo-malla-r1cs malla.r1cs \
    --sym malla.sym --wtns malla.wtns [--json]
```

Devuelve `RC 0` para una malla sellada con flujo único, `RC 2` para una
malla con corriente circulante forjable y `RC 1` si un artefacto es inválido.

## 40. Kennelly, reducción de Kron y regularidad \(S_\Delta\) (H_ZK_35)

Sea \(p\) primo y consideremos seis variables
\(R_{ab},R_{bc},R_{ca},R_a,R_b,R_c\in\mathbb F_p\). Escribimos

\[
S=R_{ab}+R_{bc}+R_{ca},\qquad
T=R_aR_b+R_bR_c+R_cR_a.
\]

La transformación de Kennelly afirma que el triángulo
\((R_{ab},R_{bc},R_{ca})\) y la estrella \((R_a,R_b,R_c)\) presentan la
misma respuesta en los tres nudos terminales. Algebraicamente, el lugar de
equivalencia es el ideal

\[
I_K=\langle R_cR_{ab}-T,\ R_aR_{bc}-T,\ R_bR_{ca}-T\rangle.
\]

**Proposición 40.1.** \(I_K\) tiene la base de Gröbner `lex`

\[
G_K=\{R_{ca}R_b-T,\ R_{bc}R_a-T,\ R_{ab}R_c-T\}
\]

con términos principales \(R_{ca}R_b\), \(R_{bc}R_a\), \(R_{ab}R_c\),
coprimos por pares.

*Demostración.* Los tres generadores declarados son los del ideal. Sus
términos principales son productos de una variable de triángulo y una de
estrella, y dos de ellos nunca comparten una variable: \(R_{ca}R_b\) y
\(R_{bc}R_a\) son coprimos, y lo mismo ocurre con los otros dos pares. Por el
criterio de Buchberger, todos los \(S\)-polinomios reducen a cero y la lista
es una base de Gröbner. \(\square\)

El auditor no acepta la proposición por la marca: recomputa `buchberger`,
compara la base elemento a elemento, comprueba los términos principales y
recalcula la coprimalidad. La ventaja es que el certificado es barato
(\(\approx0{,}005\) s) y no depende de un barrido pesado.

La reducción de Kron elimina los nudos internos. Para la estrella, el
laplaciano simbólico \(M\) dividido por \(T\) da \(L_Y=M/T\); para el
triángulo, \(L_\Delta=N/D\) con \(D=R_{ab}R_{bc}R_{ca}\). Las entradas son

\[
M=\begin{pmatrix}R_b+R_c&-R_c&-R_b\\
-R_c&R_a+R_c&-R_a\\-R_b&-R_a&R_a+R_b\end{pmatrix},
\]

\[
N=\begin{pmatrix}R_{bc}(R_{ca}+R_{ab})&-R_{bc}R_{ca}&-R_{ab}R_{bc}\\
-R_{bc}R_{ca}&R_{ca}(R_{ab}+R_{bc})&-R_{ab}R_{ca}\\
-R_{ab}R_{bc}&-R_{ab}R_{ca}&R_{ab}(R_{bc}+R_{ca})\end{pmatrix}.
\]

**Proposición 40.2.** Para todo par \(i,j\),
\(TN_{ij}-DM_{ij}\in I_K\). Si \(V=(V_1,V_2,V_3)\) es un vector de
tensiones externas, entonces

\[
T\,(V^{\mathsf T}NV)-D\,(V^{\mathsf T}MV)\in I_K.
\]

*Demostración.* Basta reducir cada una de las nueve diferencias y la forma
cuadrática por la base \(G_K\); los restos son todos nulos. La segunda
identidad es la combinación lineal de las nueve primeras con coeficientes
\(V_iV_j\). \(\square\)

Así, la invariancia de la disipación no se comprueba en un punto: se
comprueba sobre el ideal entero. La instancia canónica es el triángulo
\((3,6,9)\), \(S=18\), con estrella \((3/2,1,3)\), \(T=9\). El laplaciano
común es

\[
L=\begin{pmatrix}4/9&-1/3&-1/9\\
-1/3&1/2&-1/6\\-1/9&-1/6&5/18\end{pmatrix}.
\]

Con corrientes inyectadas \(J=(6,-2,-4)\), los potenciales son
\(V=(21,10,0)\) y la potencia \(P=V^{\mathsf T}J=106\).

La condensación puede presentarse de dos maneras. Si se dan la estrella y
las tres ecuaciones de Kennelly, el ideal tiene dimensión de Krull 0 y
multiplicidad 1: el triángulo queda determinado. Si solo se da la estrella y
la suma \(S=18\), el ideal tiene dimensión 2 y multiplicidad 1: quedan dos
grados de libertad. La forja

\[
(R_{ab},R_{bc},R_{ca})=(6,6,6),\qquad (R_a,R_b,R_c)=(2,2,2)
\]

conserva \(S=18\) y las corrientes, pero tiene \(T=12\) y potencia
\(P=112\). La identidad \(SR_a-R_{ab}R_{ca}\) vale \(0\) en el físico y
\(-9\) en la forja, de modo que separa ambas ramas sin evaluar la potencia.

La regularidad de la familia se estudia en la variedad
\(S_\Delta\subset\mathbb A^5\) con coordenadas
\((R_{ab},R_{bc},R_{ca},S,R_a)\):

\[
J_{S_\Delta}=\langle SR_a-R_{ab}R_{ca},\ S-(R_{ab}+R_{bc}+R_{ca})\rangle.
\]

La proyección \(\pi\colon S_\Delta\to\mathbb A^3\) olvida \(S\) y \(R_a\).

| Punto | \(\ker d\pi\) | Cono tangente | Clasificación |
|---|---|---|---|
| \((3,6,9,18,3/2)\) | 0 | \(\dim 3\), \(\mu=1\) | `liso_reducido`, `etale` |
| \((0,0,0,0,0)\) | 1 | \(\dim 3\), \(\mu=2\) | `singular_ramas`, ramificado |
| \((2,3,-5,0,0)\) | 1 | \(\dim-1\), \(\mu=0\) | `fuera_de_variedad` |

En el punto regular \(d\pi\) es inyectiva sobre el tangente y la fibra es
lisa de multiplicidad 1. En el origen aparece una dirección tangente
vertical: la multiplicidad del cono es 2 y la proyección no es etale. El
polo \(S=0\), \((R_{ab},R_{bc},R_{ca})=(2,3,-5)\) no satisface la variedad;
el ideal aumentado con las ecuaciones del punto es unitario y su dimensión
se registra como \(-1\).

## 41. Condensación Δ–Y en R1CS binario (H_ZK_36)

El módulo binario usa nueve cables

\[
\texttt{one},\ \texttt{P},\ g_{ab},g_{bc},g_{ca},
D_{ab},D_{bc},D_{ca},\texttt{inv}_{ab}.
\]

Las restricciones comunes son los tres productos, el inverso y la potencia:

\[
D_{ab}=g_{ab}g_{bc},\quad D_{bc}=g_{bc}g_{ca},\quad D_{ca}=g_{ca}g_{ab},
\]

\[
g_{ab}\,\texttt{inv}_{ab}=\texttt{one},\qquad
P=121g_{ab}+100g_{bc}+441g_{ca}.
\]

Los coeficientes \(121=11^2\), \(100=10^2\), \(441=21^2\) son los
cuadrados de las tensiones \((21,10,0)\). El testigo físico es
\((1,106,1/3,1/6,1/9,1/18,1/54,1/27,3)\) en \(\mathbb F_p\). La estrella
equivalente tiene conductancias \(g_a=2/3\), \(g_b=1\), \(g_c=1/3\).

La variante blindada añade las tres relaciones de Kennelly
\(g_ag_{bc}=D_{ab}+D_{bc}+D_{ca}\), \(g_bg_{ca}=\sum D\) y
\(g_cg_{ab}=\sum D\), que fijan la equivalencia y sellan \(P\). La variante
vulnerable solo conserva los productos, el inverso y la potencia.

| Variante | Restricciones | \(\dim\) de Krull | \(\mu\) | Clasificación | RC |
|---|---|---|---|---|---|
| `estrella_triangulo_sellada_bn254` | 8 | 0 | 1 | `seguro_unico` | 0 |
| `estrella_triangulo_suma_forjable_bn254` | 5 | 3 | 7 | `vulnerable_forjable` | 2 |

La forja \((1/2,1/2,1/2)\) tiene \(D=1/4\), \(inv_{ab}=2\) y
\(P=331\). Satisface las cinco restricciones y todas las entradas públicas,
pero viola las tres formas de Kennelly y difiere del físico en
\(331-106=225\). El auditor resuelve los cables por nombre en el `.sym`,
verifica los residuos exactos, reduce cada forma de Kennelly módulo la base
de Gröbner del ideal R1CS, decide el sellado por pertenencia al ideal, mide
dimensión y multiplicidad, sintetiza el `.wtns` forjado y lo reparsea para
comprobar que también satisface el `.r1cs`.

La clasificación no depende de la potencia exhibida: depende de si las tres
formas de Kennelly pertenecen al ideal. Un modelo puede producir \(P=106\)
con el testigo físico y, aun así, ser vulnerable si admite otra rama con
\(P=331\). Por eso el recibo publica el testigo forjado y su `sha256`, no
solo la diferencia de potencia.

```sh
python3 -B auditoria_fp.py --auditar-estrella-triangulo-r1cs red.r1cs \
    --sym red.sym --wtns red.wtns [--json]
```

Devuelve `RC 0` para una condensación sellada, `RC 2` para una condensación
forjable y `RC 1` si un artefacto es inválido.

## 42. Symanzik–Kirchhoff, dualidad de Whitney y resonancia de Schur (H_ZK_37)

Sea \(G=(V,E)\) un grafo conexo con pesos \(g_e\in\mathbb F_p\). El
laplaciano ponderado \(L=D-A\) tiene un núcleo de dimensión 1 y el
teorema del árbol matricial (Kirchhoff) afirma que todo menor principal de
tamaño \(n-1\) vale

\[
\tau(G)=\sum_{T\in\mathcal T(G)}\prod_{e\in T}g_e .
\]

Symanzik–Kirchhoff factoriza ese determinante separando los nudos internos
\(I\) de los de borde \(B\). Si \(L_{II}\) es invertible,

\[
\det L_{II}\cdot g_{\text{eff}}=\tau(G),\qquad
g_{\text{eff}}=L_{BB}-L_{BI}L_{II}^{-1}L_{IB}.
\]

En el tetraedro \(K_4\) con todos los pesos iguales a 1 hay 16 árboles
abarcadores, \(\tau=16\), la partición \(B=\{0,1\}\), \(I=\{2,3\}\) da

\[
L_{II}=\begin{pmatrix}3&-1\\-1&3\end{pmatrix},\qquad
\det L_{II}=8,\qquad g_{\text{eff}}=2,
\]

y la identidad \(8\cdot2=16\) se cumple sobre \(\mathbb Q\). Con pesos
\((1,2,3,4,5,6)\) se obtiene \(\tau=556\), \(\det L_{II}=132\) y
\(g_{\text{eff}}=139/33\), de nuevo \(132\cdot139/33=556\). Ambas
identidades se recomputan módulo \(p\), incluido el primo de BN254.

La dualidad plana de Whitney relaciona un grafo plano con su dual
\(G^*\): cada cara es un nudo y cada arista \(e\) cruza su dual \(e^*\).
Con \(r_e=g_e^{-1}\),

\[
\tau(G^*)(r)=\Big(\prod_{e\in E}r_e\Big)\tau(G)(g).
\]

\(K_4\) es autodual: su dual tiene 4 nudos, 6 aristas y grado 3 en todos
ellos. El prisma triangular \(Y_3\) (6 nudos, 9 aristas) tiene por dual a
\(K_5\) menos una arista (5 nudos, 9 aristas, grados \(3,3,4,4,4\)), que no
es autodual. El dual del dual vuelve a ser un grafo cúbico con triángulos:
el prisma. La construcción usa sistemas de rotación y permutaciones de
dardos \(\sigma\), \(\alpha\) y \(\varphi=\sigma\circ\alpha\), no una
incrustación geométrica.

El criterio de regularidad es

\[
\dim\big(\ker B\cap\operatorname{im}B^{\mathsf T}\big)
=n-\operatorname{rango}(L)-1,
\]

que se anula exactamente cuando \(\tau(G)\not\equiv0\pmod p\). Como
\(\tau(K_4)=16\), en \(p=2\) la dimensión es 2 y la fibra resuena; en el
primo de BN254 la dimensión es 0 y el modelo es regular.

La resonancia de Schur mide el mismo fenómeno en el complemento interior.
En BN254, \(\det L_{II}=8\) es invertible y el certificado de Bézout
\(\det L_{II}\cdot\lambda\equiv1\pmod p\) existe: la fibra interior tiene
dimensión 0, multiplicidad 1 y es etale. En \(p=2\), \(\det L_{II}=0\), el
rango baja a 1, la nulidad es 1 y el núcleo \((1,1)\) se proyecta a la
imagen de puertos \((0,0)\): la corriente fantasma no cambia las tensiones
ni las corrientes de borde, pero el estado interno deja de ser único.

## 43. Red K4 de Schur en R1CS binario (H_ZK_38)

El módulo binario usa veinte cables

\[
\texttt{one},\texttt{det},V_0,\dots,V_3,
g_{01},\dots,g_{23},I_{01},\dots,I_{23},\texttt{sq23},\texttt{invd}.
\]

Las seis aristas se orientan con \(u<v\) y satisfacen la ley de Ohm

\[
g_e(V_u-V_w)=I_e .
\]

Las dos KCL interiores son \(I_{02}+I_{12}-I_{23}=0\) e
\(I_{03}+I_{13}+I_{23}=0\). El determinante se escribe sin inversos:

\[
(g_{02}+g_{12}+g_{23})(g_{03}+g_{13}+g_{23})
=\texttt{det}+g_{23}^2,\qquad g_{23}^2=\texttt{sq23},
\]

y se fijan \(V_0=0\), \(V_1=1\). La variante sellada añade la forma de
Bézout \(\texttt{det}\cdot\texttt{invd}=\texttt{one}\), que impide que
\(\det L_{II}\) se anule. El testigo físico es

\[
g=(1,1,1,1,1,1),\quad V=(0,1,1/2,1/2),\quad
I=(-1,-1/2,-1/2,1/2,1/2,0),
\]

con \(\texttt{det}=8\), \(\texttt{sq23}=1\), \(\texttt{invd}=8^{-1}\) y
potencia disipada 2.

Sin Bézout, la elección \(g=(1,-1,1,1,-1,1)\) y la familia
\(V_2=1+t\), \(V_3=t\) tiene \(\det=0\) para todo \(t\). Dos miembros
distintos, \(t=1\) y \(t=0\), satisfacen el 100 % de las restricciones y
comparten la frontera \((V_0,V_1,I_{01},\texttt{det})\), pero difieren en
los cables internos \(V_2,V_3,I_{02},I_{03},I_{12},I_{13}\). El núcleo
\((1,1)\) de \(L_{II}\) tiene imagen \((0,0)\) en los puertos y disipa
potencia 0: la vulnerabilidad es maleabilidad del testigo, no un cambio de
potencia en la frontera.

| Variante | Restricciones | \(\det L_{II}\) | Nulidad | \(\dim\) de fibra | Clasificación | RC |
|---|---|---|---|---|---|---|
| `simanzik_whitney_sellada_bn254` | 13 | 8 | 0 | 0, \(\mu=1\) | `schur_no_singular` | 0 |
| `simanzik_whitney_resonante_bn254` | 12 | 0 | 1 | 1 | `vulnerable_resonancia_schur` | 2 |

El auditor resuelve los cables por nombre en el `.sym`, verifica Ohm, KCL,
el determinante y el cuadrado, y decide si la forma de Bézout pertenece al
ideal R1CS mediante coincidencia polinómica normalizada o envolvente lineal
exacta. Es una comprobación suficiente, no una base de Gröbner de veinte
variables. Si Bézout está sellado, el complemento de Schur no resuena y se
devuelve `RC 0`. Si falta, sintetiza los dos testigos resonantes, comprueba
que satisfacen el `.r1cs`, serializa el `.wtns` fantasma, lo reparsea y
publica su `sha256` con `RC 2`.

```sh
python3 -B auditoria_fp.py --auditar-simanzik-whitney-r1cs red.r1cs \
    --sym red.sym --wtns red.wtns [--json]
```

Devuelve `RC 0` para una red de Schur no singular, `RC 2` para una red con
resonancia fantasma y `RC 1` si un artefacto es inválido.

## 44. Polinomio de Tutte, dualidad de Whitney y flujos sobre \(\mathbb F_p\) (H_ZK_39)

El polinomio bivariado de Tutte de un grafo \(G=(V,E)\) con \(c(G)\)
componentes conexas es

\[
T_G(x,y)=\sum_{A\subseteq E}(x-1)^{c(A)-c(G)}
(y-1)^{|A|-|V|+c(A)} .
\]

Se calcula con la recurrencia exacta de contracción–delección: para una
arista regular \(e\), \(T_G=T_{G\setminus e}+T_{G/e}\); para un puente,
\(T_G=x\,T_{G/e}\); para un lazo, \(T_G=y\,T_{G\setminus e}\). La
implementación usa solo `int` y memoiza la forma canónica del multigrafo
(componentes conexas y mínimo sobre las reetiquetaciones de cada una), de
modo que dos grafos isomorfos comparten entrada sin confundir grafos
distintos. En \(K_4\),

\[
T_{K_4}(x,y)=x^3+3x^2+2x+4xy+2y+3y^2+y^3,
\]

es decir `{(3,0):1,(2,0):3,(1,0):2,(1,1):4,(0,1):2,(0,2):3,(0,3):1}`.
Las evaluaciones estructurales certificadas son

\[
\begin{aligned}
T_G(1,1)&=\#\{\text{árboles abarcadores}\},\\
T_G(2,1)&=\#\{\text{bosques abarcadores}\},\\
T_G(1,2)&=\#\{\text{subgrafos conexos abarcadores}\},\\
T_G(2,0)&=\#\{\text{orientaciones acíclicas}\},\\
T_G(0,2)&=\#\{\text{orientaciones totalmente cíclicas}\}.
\end{aligned}
\]

Para \(K_4\) valen \(16,38,38,24,24\), y cada valor se contrasta con un
conteo bruto independiente sobre subconjuntos u orientaciones. El triángulo
\(C_3\) tiene \(T=x^2+x+y\), la banana \(B_3\) de tres aristas paralelas
\(T=y^2+y+x\), la estrella \(K_{1,3}\) \(T=x^3\) y el vértice con tres
lazos \(L_3\) \(T=y^3\).

La dualidad plana de Whitney se construye con sistemas de rotación:
\(\sigma\) permuta los dardos alrededor de cada vértice, \(\alpha\) los
invierte y \(\varphi=\sigma\circ\alpha\) recorre las caras. El dual tiene
una arista por cada arista de \(G\), y se certifica

\[
T_{G^*}(x,y)=T_G(y,x).
\]

Se comprueban \(K_4\sim K_4^*\) (autodual, 4 caras y grado 3),
\(C_3\sim B_3\), \(K_{1,3}\sim L_3\), \(C_4\sim\) banana de cuatro
aristas y el puente de Wheatstone frente a su dual de tres caras. La
dualidad no usa incrustaciones geométricas: solo la permutación de caras.

El polinomio de flujos nulos en ningún lugar sobre \(\mathbb F_p\) es

\[
F_G(p)=(-1)^{|E|-|V|+c(G)}\,T_G(0,1-p),
\]

y se contrasta con el conteo bruto de flujos \(f\in(\mathbb F_p^\times)^E\)
que satisfacen KCL en todos los vértices. En \(K_4\) y \(p=5\) hay 24
flujos sin ceros; en \(C_3\) hay 4. La pata (dos triángulos unidos por un
puente) anula \(F_G(p)\) en todo \(p\), porque ningún ciclo atraviesa el
puente y todo flujo lo mata.

| Grafo | \(T_G\) | \(T(1,1)\) | \(T(2,1)\) | \(T(1,2)\) | \(T(2,0)\) | \(T(0,2)\) | \(F_G(5)\) |
|---|---|---|---|---|---|---|---|
| \(K_4\) | \(x^3+3x^2+2x+4xy+2y+3y^2+y^3\) | 16 | 38 | 38 | 24 | 24 | 24 |
| \(C_3\) | \(x^2+x+y\) | 3 | 7 | 4 | 6 | 2 | 4 |
| \(B_3\) | \(y^2+y+x\) | 3 | 4 | 7 | 2 | 6 | 12 |
| \(K_{1,3}\) | \(x^3\) | 1 | 8 | 1 | 8 | 0 | 0 |
| \(L_3\) | \(y^3\) | 1 | 1 | 8 | 0 | 8 | 64 |

## 45. Flujos nulos en ningún lugar en R1CS binario (H_ZK_40)

El módulo binario de flujos usa trece cables,

\[
\texttt{one},f_{01},f_{02},f_{03},f_{12},f_{13},f_{23},
\nu_{01},\nu_{02},\nu_{03},\nu_{12},\nu_{13},\nu_{23},
\]

donde \(\nu_e\) es el inverso de Bézout de \(f_e\). Las seis aristas se
orientan con \(u<v\). Las cuatro KCL son

\[
\begin{aligned}
f_{01}+f_{02}+f_{03}&=0,\\
-f_{01}+f_{12}+f_{13}&=0,\\
-f_{02}-f_{12}+f_{23}&=0,\\
-f_{03}-f_{13}-f_{23}&=0,
\end{aligned}
\]

y la variante sellada añade, por cada arista,
\(f_e\cdot\nu_e=\texttt{one}\). El testigo válido es

\[
f=(3,-1,-2,4,-1,3),\qquad \nu_e=f_e^{-1},
\]

que no tiene ceros, cierra las cuatro KCL y satisface los seis sellos: el
modelo sellado tiene 10 restricciones, clasifica
`flujo_valido_sin_ceros` y devuelve `RC 0`.

Sin los sellos de Bézout el circuito solo impone KCL. Entonces el flujo

\[
f=(3,-1,-2,1,2,0)
\]

mata la arista \(f_{23}\) y sigue cerrando las cuatro KCL exactamente. El
auditor sintetiza ese testigo, comprueba que satisface el `.r1cs` con cero
fallos, serializa su `.wtns` y lo reparsea. El modelo vulnerable tiene 4
restricciones, clasifica `vulnerable_flujo_con_ceros` y devuelve `RC 2`.
La matriz de incidencia de \(K_4\) tiene rango 3 sobre \(\mathbb F_p\), de
modo que el espacio de ciclos tiene dimensión \(6-3=3\): hay tres ciclos
independientes y el flujo válido circula por ellos sin tocar ningún cero.

| Variante | Restricciones | Bézout | Ceros | Forja | Clasificación | RC |
|---|---|---|---|---|---|---|
| `tutte_flujos_sellada_bn254` | 10 | sí | 0 | no | `flujo_valido_sin_ceros` | 0 |
| `tutte_flujos_forjable_bn254` | 4 | no | 0 | sí | `vulnerable_flujo_con_ceros` | 2 |

El auditor resuelve los cables por nombre en el `.sym`, reconstruye las
cuatro KCL desde \(f_e\) y decide, arista por arista, si el ideal R1CS
contiene \(f_e\nu_e-1\) por coincidencia polinómica normalizada o
envolvente lineal exacta. Es una comprobación suficiente, no una base de
Gröbner de trece variables. Un puente forzaría el mismo desenlace que una
arista muerta: ningún ciclo lo atraviesa y todo flujo lo anula.

```sh
python3 -B auditoria_fp.py --auditar-tutte-flujos-r1cs flujos.r1cs \
    --sym flujos.sym --wtns flujos.wtns [--json]
```

Devuelve `RC 0` para un flujo sin ceros con Bézout sellado, `RC 2` para un
flujo con arista muerta y `RC 1` si un artefacto es inválido.

## 46. Polinomio cromático y dualidad planar coloración–flujo (H_ZK_41)

El polinomio cromático de \(G=(V,E)\) con \(c(G)\) componentes conexas se
obtiene del de Tutte por la especialización exacta

\[
P_G(q)=(-1)^{|V|-c(G)}\,q^{c(G)}\,T_G(1-q,0)\in\mathbb Z[q].
\]

Solo sobreviven los monomios \((i,0)\) de \(T_G\), porque \(0^j=0\) para
\(j>0\), y la expansión \((1-q)^i=\sum_k\binom ik(-q)^k\) es exacta sobre
`int`. Cada evaluación \(P_G(q)\) se contrasta con el conteo bruto de
coloraciones propias \(f:V\to\{0,\dots,q-1\}\) con \(f(u)\ne f(v)\) por
arista, y el número cromático se calcula por dos vías independientes: el
menor \(q\ge1\) con \(P_G(q)>0\) y la fuerza bruta.

| Grafo | \(P_G(q)\) | \(P(2)\) | \(P(3)\) | \(P(4)\) | \(P(5)\) | \(\chi(G)\) |
|---|---|---|---|---|---|---|
| \(K_4\) | \(q^4-6q^3+11q^2-6q\) | 0 | 0 | 24 | 120 | 4 |
| \(C_3\) | \(q^3-3q^2+2q\) | 0 | 6 | 24 | 60 | 3 |
| \(B_3\) | \(q^2-q\) | 2 | 6 | 12 | 20 | 2 |
| \(K_{1,3}\) | \(q^4-3q^3+3q^2-q\) | 2 | 24 | 108 | 320 | 2 |
| \(C_4\) | \(q^4-4q^3+6q^2-3q\) | 2 | 18 | 84 | 260 | 2 |
| \(W\) | \(q^4-5q^3+8q^2-4q\) | 0 | 6 | 48 | 180 | 3 |
| \(P\) | \(q^6-7q^5+19q^4-25q^3+16q^2-4q\) | 0 | 24 | 432 | 2880 | 3 |

La dualidad planar de Tutte transporta coloraciones propias del grafo a
flujos del dual. Con \(F_G(q)=(-1)^{|E|-|V|+c}T_G(0,1-q)\) se certifica
coeficiente a coeficiente

\[
P_G(q)=q\cdot F_{G^*}(q),
\]

sobre los pares de duales planos construidos por sistemas de rotación:

| Grafo | \(P_G(q)\) | \(q\cdot F_{G^*}(q)\) | Identidad |
|---|---|---|---|
| \(K_4\) | \(q^4-6q^3+11q^2-6q\) | \(q^4-6q^3+11q^2-6q\) | sí |
| \(C_3\) | \(q^3-3q^2+2q\) | \(q^3-3q^2+2q\) | sí |
| \(K_{1,3}\) | \(q^4-3q^3+3q^2-q\) | \(q^4-3q^3+3q^2-q\) | sí |
| \(C_4\) | \(q^4-4q^3+6q^2-3q\) | \(q^4-4q^3+6q^2-3q\) | sí |
| \(W\) | \(q^4-5q^3+8q^2-4q\) | \(q^4-5q^3+8q^2-4q\) | sí |

En \(K_4\), con \(F_{K_4}(q)=(q-1)(q-2)(q-3)\), la identidad da
\(P_{K_4}(5)=120=5\cdot F_{K_4}(5)=5\cdot24\). En \(C_3\) la identidad es
\(q(q-1)(q-2)=q\cdot F_{B_3}(q)\), con \(B_3=C_3^*\) la banana de tres
aristas paralelas; en \(K_{1,3}\) es \(q(q-1)^3=q\cdot F_{L_3}(q)\). La
pata con puente tiene \(\chi=3\) y \(P_P(5)=2880\), aunque su polinomio de
flujos sea idénticamente nulo: la dualidad planar solo se aplica a pares de
un mismo embedding, y la pata no participa en ella.

## 47. Coloración propia en R1CS binario (H_ZK_42)

El módulo binario de coloración usa once cables,

\[
\texttt{one},c_0,c_1,c_2,c_3,d_{01},d_{02},d_{03},d_{12},d_{13},d_{23},
\]

sobre \(K_4\) en \(\mathbb F_p\) con \(p\) el primo de BN254. La variante
sellada impone, por cada arista \((u,v)\), la restricción cuadrática de
Bézout

\[
(c_u-c_v)\cdot d_{uv}=\texttt{one}.
\]

La coloración \((0,1,2,3)\) con \(d_{uv}=(c_u-c_v)^{-1}\) satisface las seis
restricciones, certifica que ninguna arista es monocromática y clasifica
`coloracion_propia_valida` con `RC 0`. Es una codificación de la
desigualdad \(c_u\ne c_v\) sin comparaciones: la existencia del inverso
forzado por Bézout equivale a \(c_u-c_v\ne0\). En \(q=5\) coloraciones hay
\(P_{K_4}(5)=120\); sobre el cuerpo del circuito el conteo exacto es
\(p(p-1)(p-2)(p-3)\), porque \(K_4\) exige cuatro colores distintos.

La variante sub-restringida omite los testigos inversos y conserva solo una
restricción trivial de dominio, \(\texttt{one}\cdot\texttt{one}=\texttt{one}\).
Entonces el testigo monocromático \((1,1,1,1)\) satisface el `.r1cs` con
cero fallos y colapsa las seis aristas. El auditor sintetiza ese testigo,
lo serializa como `.wtns`, lo reparsea y comprueba los residuos: la
variante forjable clasifica `vulnerable_coloracion_monocromatica` y
devuelve `RC 2`.

| Variante | Cables | Restricciones | Bézout | Monocromáticas | Forja | Clasificación | RC |
|---|---|---|---|---|---|---|---|
| `tutte_coloracion_sellada_bn254` | 11 | 6 | sí | 0 | no | `coloracion_propia_valida` | 0 |
| `tutte_coloracion_forjable_bn254` | 5 | 1 | no | 0 | sí | `vulnerable_coloracion_monocromatica` | 2 |

El auditor resuelve los cables por nombre en el `.sym` (11 o 5 según el
modelo), reconstruye las diferencias de color por arista y decide, arista
por arista, si el ideal R1CS contiene \((c_u-c_v)d_{uv}-1\) por coincidencia
polinómica normalizada o envolvente lineal exacta. Igual que en H_ZK_40, es
una comprobación suficiente y no una base de Gröbner de once variables.

```sh
python3 -B auditoria_fp.py --auditar-tutte-coloracion-r1cs color.r1cs \
    --sym color.sym --wtns color.wtns [--json]
```

Devuelve `RC 0` para una coloración propia con Bézout sellado, `RC 2` para
una coloración monocromática forjada y `RC 1` si un artefacto es inválido.

## 48. Fiabilidad de todas las terminales (H_ZK_44)

Para un grafo conexo \(G=(V,E)\) con \(|V|=n\), \(|E|=m\), la fiabilidad de
todas las terminales es la probabilidad de que, fallando cada arista de
forma independiente con probabilidad \(1-p\), el grafo aleatorio que queda
siga siendo conexo:

\[
R_G(p)=\sum_{\substack{A\subseteq E\\ A\ \text{conexo}}}
        p^{|A|}(1-p)^{m-|A|}.
\]

Es una especialización exacta del polinomio de Tutte. Escribiendo
\(t_j=\sum_i T_G[i,j]\) (la suma de la columna \(j\)), y usando
\(T_G(x,y)=\sum_{i,j}T_G[i,j]x^iy^j\), se tiene

\[
R_G(p)=p^{\,n-1}(1-p)^{\,m-n+1}\,T_G\!\left(1,\frac1{1-p}\right)
      =p^{\,n-1}\sum_j t_j\,(1-p)^{\,m-n+1-j}.
\]

La segunda forma evita dividir por \(1-p\): solo expande potencias de
\((1-p)\) con coeficientes binomiales enteros. El auditor calcula \(R_G\)
por dos vías independientes —enumeración de los \(2^m\) subconjuntos y la
identidad de Tutte— y exige igualdad polinómica exacta; después comprueba
\(R_G(0)=0\), \(R_G(1)=1\), monotonía estricta y la identidad de punto medio
\(R_G(1/2)=T_G(1,2)/2^m\).

| Grafo | \(R_G(p)\) | \(R(1/4)\) | \(R(1/2)\) | \(R(3/4)\) | Monótona |
|---|---|---|---|---|---|
| \(K_4\) | \(16p^3-33p^4+24p^5-6p^6\) | 293/2048 | 19/32 | 1917/2048 | sí |
| \(C_3\) | \(3p^2-2p^3\) | 5/32 | 1/2 | 27/32 | sí |
| \(C_4\) | \(4p^3-3p^4\) | 13/256 | 5/16 | 189/256 | sí |
| \(K_{1,3}\) | \(p^3\) | 1/64 | 1/8 | 27/64 | sí |
| \(W\) | \(8p^3-11p^4+4p^5\) | 11/128 | 7/16 | 27/32 | sí |
| \(P\) | \(9p^5-12p^6+4p^7\) | 25/4096 | 1/8 | 2187/4096 | sí |

En \(K_4\), \(T_{K_4}(1,2)=38\): hay 38 subgrafos conexos entre los
\(2^6=64\) posibles, así que \(R_{K_4}(1/2)=38/64=19/32\). El mismo número
\(38\) es la evaluación de Tutte y también la suma de los coeficientes
columna; la igualdad \(R_G(1/2)=T_G(1,2)/2^m\) es la lectura probabilística
de que, a \(p=1/2\), cada subconjunto de aristas es equiprobable.

Los coeficientes de \(R_G\) son no negativos en la base
\(p^{|A|}(1-p)^{m-|A|}\) por construcción, aunque al desarrollarlos en
potencias de \(p\) aparezcan signos alternos. Esta es la razón de no
comparar coeficientes en la base monomial sino evaluar en puntos exactos
\(1/4,1/2,3/4\) y comprobar la forma cerrada. La fiabilidad es, en el
matroide gráfico de \(G\), la función generatriz de los conjuntos
generadores (subgrafos conexos) ponderados por tamaño.

## 49. Conectividad de todas las terminales en R1CS binario (H_ZK_45)

El certificado de conectividad de \(K_4\) usa trece cables,

\[
\texttt{one},s_{01},s_{02},s_{03},s_{12},s_{13},s_{23},
f_{01},f_{02},f_{03},f_{12},f_{13},f_{23},
\]

donde \(s_e\) selecciona la arista \(e\) y \(f_e\) es un flujo orientado.
Sea \(B\) la matriz de incidencia de \(K_4\) con orientación \(u<v\). El
modelo sellado impone

\[
s_e(s_e-1)=0,\qquad Bf=\begin{pmatrix}3\\-1\\-1\\-1\end{pmatrix},
\qquad (1-s_e)f_e=0.
\]

La clave es el vector de suministro \(b=(3,-1,-1,-1)\). Su propiedad
separante es que **ningún subconjunto propio de vértices suma cero**:

* si el subconjunto contiene al vértice \(0\), la suma es \(3-k\) con
  \(k\in\{0,1,2,3\}\), que solo se anula en \(k=3\);
* si no lo contiene, la suma es \(-k<0\).

Por tanto, si \(Bf=b\) con \(f\) soportado en un conjunto de aristas \(A\),
cada componente conexa de \((V,A)\) debe tener suma de suministro cero; la
única posibilidad es que haya una sola componente. Recíprocamente, si
\((V,A)\) es conexo, la matriz de incidencia restringida tiene rango
\(n-1\), el sistema \(Bf=b\) es compatible y, por total unimodularidad de
la incidencia, admite solución entera; reducida módulo \(p\) da el testigo
en \(\mathbb F_p\). Así

\[
\exists f:\ \operatorname{soporte}(f)\subseteq A,\ Bf=b
\quad\Longleftrightarrow\quad (V,A)\ \text{conexo}.
\]

Los sellos \((1-s_e)f_e=0\) añaden \(\operatorname{soporte}(f)\subseteq
\operatorname{soporte}(s)\): si \(s_e=0\) entonces \(f_e=0\). Con \(s_e\)
booleana, el circuito certifica exactamente que el subgrafo elegido por
\(s\) es conexo. Es la contrapartida «testigo» de cada monomio de
\(R_G(p)\): un subconjunto conexo \(A\) aporta \(p^{|A|}(1-p)^{m-|A|}\) y
el circuito exhibe un flujo que lo atestigua.

Sin los sellos de activación quedan diez restricciones: solo \(s\)
booleana y \(Bf=b\). Entonces el flujo puede usar aristas no elegidas
(flujo fantasma). El testigo \(s=0\), \(f=(1,1,1,0,0,0)\) satisface el
`.r1cs` y deja cuatro componentes; el auditor lo sintetiza, lo serializa
como `.wtns`, lo reparsea y clasifica `vulnerable_conectividad_forjada`
con `RC 2`. En el modelo sellado, el mismo testigo es rechazado porque
\(f_{01}=1\) con \(s_{01}=0\) viola \((1-s_{01})f_{01}=0\).

| Variante | Cables | Restricciones | Activación | Componentes | Forja | Clasificación | RC |
|---|---|---|---|---|---|---|---|
| `tutte_conectividad_sellada_bn254` | 13 | 16 | sí | 1 | no | `conectividad_certificada` | 0 |
| `tutte_conectividad_forjable_bn254` | 13 | 10 | no | 1 | sí | `vulnerable_conectividad_forjada` | 2 |

El testigo de la estrella \(s=f=(1,1,1,0,0,0)\) inyecta tres unidades en el
vértice \(0\) y extrae una en cada hoja; las tres aristas elegidas forman
un árbol generador. La dimensión del espacio de ciclos de \(K_4\) es
\(m-n+1=3\): los cuatro balances tienen rango \(n-1=3\), así que de las seis
variables de flujo quedan \(6-3=3\) grados de libertad de circulación, los
mismos que la holgura entre aristas y árbol generador.

```sh
python3 -B auditoria_fp.py --auditar-tutte-conectividad-r1cs con.r1cs \
    --sym con.sym --wtns con.wtns [--json]
```

Devuelve `RC 0` para una conectividad con activación sellada, `RC 2` para un
subgrafo vacío con flujo fantasma y `RC 1` si un artefacto es inválido.

## 50. Flujos sin ceros sobre \(\mathbb Z_k\) (H_ZK_47)

Un flujo sin ceros de \(G\) sobre \(\mathbb Z_k\) es una orientación
\(f\in(\mathbb Z_k\setminus\{0\})^{|E|}\) con \(Bf\equiv0\pmod k\). El
polinomio de flujos sin ceros \(F_G(k)\) los cuenta en función de \(k\). Se
obtiene de la especialización de Tutte

\[
F_G(k)=\sum_{A\subseteq E}(-1)^{|E|-|V|+1}T_G(0,1-k)
      =(-1)^{|E|-|V|+1}T_G(0,1-k),
\]

porque \(T_G(0,y)\) solo recibe los monomios con exponente \(x=0\). El auditor
recomputa \(F_G(k)\) por dos vías independientes para \(k\in\{2,3,4,5\}\):
enumeración bruta de \((\mathbb Z_k\setminus\{0\})^{|E|}\) con la condición
\(Bf\equiv0\pmod k\), y evaluación de la forma cerrada extraída de \(T_G\).
Exige que ambas coincidan y que el polinomio serializado case con la tabla.

| Grafo | \(F_G(k)\) | \(F(2)\) | \(F(3)\) | \(F(4)\) | \(F(5)\) |
|---|---|---|---|---|---|
| \(K_4\) | \(k^3-6k^2+11k-6\) | 0 | 0 | 6 | 24 |
| \(C_3\) | \(k-1\) | 1 | 2 | 3 | 4 |
| \(C_4\) | \(k-1\) | 1 | 2 | 3 | 4 |
| \(K_{1,3}\) | \(0\) | 0 | 0 | 0 | 0 |
| \(W\) | \(k^2-3k+2\) | 0 | 2 | 6 | 12 |
| \(P\) | \(0\) | 0 | 0 | 0 | 0 |

En \(K_4\), el ciclo de longitud cuatro garantiza que \(k\ge4\) para tener
flujos sin ceros; \(F_{K_4}(k)=(k-1)(k-2)(k-3)\). La dualidad planar
coloración–flujo del capítulo 46 da \(P_{K_4}(k)=k\,F_{K_4}(k)\), que el
auditor comprueba coeficiente a coeficiente y por evaluación en los cuatro
valores de \(k\).

## 51. Flujo mod 4 sin ceros en R1CS binario (H_ZK_48)

El módulo usa veintinueve cables sobre \(K_4\): `one`, doce bits
\(f_{e,b}\) (\(e=0,\dots,5\), \(b=0,1\)) y dieciséis bits de cociente
\(q_{v,\pm}\) para los cuatro vértices. Cada flujo se recompone como
\(f_e=f_{e,0}+2f_{e,1}\) y los cocientes codifican el balance entero
módulo \(4\):

\[
f_{e,b}(f_{e,b}-1)=0,\qquad
(Bf)_v=4\,(q_{v,+}-q_{v,-}),\qquad
(1-f_{e,0})(1-f_{e,1})=0.
\]

Los sellos de no cero son cuadráticos: salvo que \(f_{e,0}=f_{e,1}=1\),
alguno de los dos factores se anula. El auditor decide arista por arista si
el ideal R1CS contiene \((1-f_{e,0})(1-f_{e,1})\), comparando el polinomio
objetivo con los generadores y con su span de Schur.

El testigo

\[
f=(1,2,1,3,2,1),\qquad q=(1,1,-1,-1)
\]

cierra las cuatro KCL módulo \(4\) y no anula ninguna arista; satisface las
\(29+4+6-1=38\) restricciones y certifica `flujo_mod4_sin_ceros_certificado`
con `RC 0`. Sin los seis sellos quedan 32 restricciones; el flujo nulo
\(f=0\), \(q=0\) las satisface y clasifica `vulnerable_flujo_mod4_con_ceros`
con `RC 2`. La variante forjable se serializa además como `.wtns`, se
reparsea y se comprueba que anula las seis aristas.

| Variante | Cables | Restricciones | Sellos | Flujo | Clasificación | RC |
|---|---|---|---|---|---|---|
| `tutte_flujo_sin_ceros_sellada_bn254` | 29 | 38 | sí | (1, 2, 1, 3, 2, 1) | `flujo_mod4_sin_ceros_certificado` | 0 |
| `tutte_flujo_sin_ceros_forjable_bn254` | 29 | 32 | no | (1, 2, 1, 3, 2, 1) | `vulnerable_flujo_mod4_con_ceros` | 2 |

```sh
python3 -B auditoria_fp.py --auditar-tutte-flujo-sin-ceros-r1cs flujo.r1cs \
    --sym flujo.sym --wtns flujo.wtns [--json]
```

## 52. Kit portátil de auditoría B2B (H_ZK_49)

El emisor `--exportar-kit-auditoria --salida-dir DIR` produce un directorio
autocontenido y determinista: `verificar_kit.py`, los dieciocho ficheros
`.r1cs`/`.sym`/`.wtns` de las seis fixtures de H_ZK_48, H_ZK_51 y H_ZK_54,
`reporte.json`, `reporte.sarif` v2.1.0, `lote.json`, `lote.sarif` y
`SHA256SUMS`. El
verificador autónomo embebe el SHA-256 del fichero de sumas como ancla y no
importa el paquete `auditoria_fp`: recalcula cada digest, valida las seis
fixtures (tres con `RC 0` y tres con `RC 2`), el esquema y la versión del
reporte, la forma del SARIF, la familia de falla de cada fixture y el resumen
consolidado del lote.

Dos exportaciones seguidas coinciden byte a byte (`diff -r` vacío). Cualquier
mutación de un byte en una fixture, el reporte, el SARIF, el lote o
`SHA256SUMS` hace que el verificador devuelva `RC 1`, tanto por el digest como
por el ancla.

```sh
python3 -B auditoria_fp.py --exportar-kit-auditoria --salida-dir kit
python3 -B auditoria_fp.py --verificar-kit-auditoria --dir kit
```

## 53. Partición de Potts y Fortuin–Kasteleyn (H_ZK_50)

La partición de Potts/Fortuin–Kasteleyn suma sobre los subconjuntos de
aristas el peso \(q^{c(A)}v^{|A|}\), donde \(c(A)\) es el número de
componentes del subgrafo \((V,A)\). La identidad con Tutte

\[
Z_G(q,v)=\sum_{A\subseteq E}q^{c(A)}v^{|A|}
      =q^{c(G)}v^{|V|-c(G)}T_G(1+q/v,1+v)
\]

se obtiene expandiendo \(T_G(x,y)\) en la base \(x=1+q/v\), \(y=1+v\). El
auditor recomputa \(Z_G\) por dos vías independientes —enumeración de los
\(2^{|E|}\) subconjuntos y sustitución polinómica desde \(T_G\)— y exige cero
discrepancias en los seis grafos canónicos. Como controles adicionales
comprueba \(Z_G(1,1)=2^{|E|}\), que el peso de Potts evalúa el polinomio
cromático en \(Z_G(k,-1)=P_G(k)\) para \(k\in\{2,3,4\}\) y las
evaluaciones de Ising \(Z_G(2,1)\) y \(Z_G(2,2)\).

| Grafo | \(Z_G(q,v)\) | \(Z(1,1)\) | \(Z(2,-1)\) | \(Z(3,-1)\) | \(Z(4,-1)\) | \(Z(2,1)\) | \(Z(2,2)\) |
|---|---|---|---|---|---|---|---|
| \(K_4\) | \(16qv^3 + 15qv^4 + 6qv^5 + qv^6 + 15q^2v^2 + 4q^2v^3 + 6q^3v + q^4\) | 64 | 0 | 0 | 24 | 216 | 1728 |
| \(C_3\) | \(3qv^2 + qv^3 + 3q^2v + q^3\) | 8 | 0 | 6 | 24 | 28 | 72 |
| \(C_4\) | \(4qv^3 + qv^4 + 6q^2v^2 + 4q^3v + q^4\) | 16 | 2 | 18 | 84 | 82 | 272 |
| \(K_{1,3}\) | \(qv^3 + 3q^2v^2 + 3q^3v + q^4\) | 8 | 2 | 24 | 108 | 54 | 128 |
| \(W\) | \(8qv^3 + 5qv^4 + qv^5 + 10q^2v^2 + 2q^2v^3 + 5q^3v + q^4\) | 32 | 0 | 6 | 48 | 132 | 672 |
| \(P\) | \(9qv^5 + 6qv^6 + qv^7 + 27q^2v^4 + 12q^2v^5 + q^2v^6 + 33q^3v^3 + 8q^3v^4 + 21q^4v^2 + 2q^4v^3 + 7q^5v + q^6\) | 128 | 0 | 24 | 432 | 1176 | 10368 |

El coeficiente de \(q^1\) aísla los subgrafos conexos por aristas: en
\(K_4\) es \(16v^3+15v^4+6v^5+v^6\), con 38 subgrafos conexos, y la
fiabilidad de todas las terminales en el punto medio vale
\(R_{K_4}(1/2)=19/32\). El mismo auditor recomputa \(T_{K_4}(2,0)=24\), el
número de orientaciones acíclicas de \(K_4\).

## 54. Orientaciones acíclicas de \(K_4\) en R1CS binario (H_ZK_51)

El módulo usa veintisiete cables `one`, seis bits \(o_e\), ocho bits de
potencial \(u_{v,b}\) y doce bits de holgura \(d_{e,b}\). Cada arista ordenada
\((v,w)\) fija su sentido con \(o_e\) y compara los potenciales
\(u_v=u_{v,0}+2u_{v,1}\):

\[
o_e(o_e-1)=0,\qquad u_{v,b}(u_{v,b}-1)=0,\qquad
(2o_e-1)(u_w-u_v)-1=d_{e,0}+2d_{e,1},\qquad
d_{e,b}(d_{e,b}-1)=0.
\]

Los doce sellos booleanos sobre \(d_{e,b}\) son lo que prohíbe holguras
negativas: en \(\mathbb F_p\), \(d=-1\) se codifica como \(p-1\) y satisface
una única de las dos ecuaciones \(d(d-1)=0\), de modo que el ideal R1CS debe
contener las dos restricciones por arista para cerrar la forja. El auditor
decide la pertenencia de cada sello al ideal (generadores y span de Schur),
recompone orientaciones, potenciales y holguras, y cuenta por fuerza bruta
las orientaciones acíclicas contrastándolas con \(T_{K_4}(2,0)=24\).

El testigo \(o=(1,\dots,1)\), \(u=(0,1,2,3)\) y holguras \((0,1,2,0,1,0)\)
satisface 32 restricciones y certifica `dag_aciclico_certificado` con
`RC 0`. Sin los doce sellos quedan 20 restricciones: el ciclo
\(0	o1	o2	o0\), con \(o=(1,0,1,1,1,1)\), \(u=(0,0,0,0)\) y las seis
holguras \(d_{e,0}=p-1,d_{e,1}=0\), satisface el `.r1cs`, se serializa y se
reparsea, y clasifica `vulnerable_dag_con_ciclo` con `RC 2`.

| Variante | Cables | Restricciones | Sellos | Orientación | Potenciales | Acíclicas | Clasificación | RC |
|---|---|---|---|---|---|---|---|---|
| `tutte_dag_aciclico_sellada_bn254` | 27 | 32 | sí | (1, 1, 1, 1, 1, 1) | (0, 1, 2, 3) | 24 | `dag_aciclico_certificado` | 0 |
| `tutte_dag_aciclico_forjable_bn254` | 27 | 20 | no | (1, 1, 1, 1, 1, 1) | (0, 1, 2, 3) | 24 | `vulnerable_dag_con_ciclo` | 2 |

```sh
python3 -B auditoria_fp.py --auditar-tutte-dag-aciclico-r1cs dag.r1cs \
    --sym dag.sym --wtns dag.wtns [--json]
```

## 55. Auditoría por lotes (H_ZK_52)

`--auditar-lote-r1cs CARPETA` recorre deterministamente los tallos
`.r1cs`/`.sym`/`.wtns`, detecta la familia por los nombres del `.sym`,
clasifica cada caso con `RC 0`/`RC 1`/`RC 2` y emite `lote.json` y
`lote.sarif` v2.1.0 con rutas relativas y digests de cada `.r1cs`. El código
global es \(0\) si todos certifican, \(2\) si hay algún vulnerable y ningún
inválido, y \(1\) en caso contrario. Cada entrada etiqueta además su
`familia_falla`: `ninguna` para un certificado, `flujo_cero`,
`ciclo_dirigido`, `sumidero_muerto`, `holgura_negativa`, `ancla_ausente` o
`testigo_no_bipolar` para un vulnerable. El kit de H_ZK_49 incluye el lote de
sus seis fixtures (flujo, DAG y bipolar, sellada y forjable de cada familia)
para que el verificador autónomo lo valide.

## 56. Invariante β de Crapo y orientaciones bipolares (H_ZK_53)

Una orientación de \(G\) es bipolar con fuente \(s\) y sumidero \(t\) si es
acíclica y tiene una única fuente \(s\) y un único sumidero \(t\). El teorema
de Greene–Zaslavsky prueba que el número de orientaciones bipolares con esos
extremos fijos es el coeficiente de Crapo

\[
\beta(G)=[x^1y^0]\,T_G(x,y)=[x^0y^1]\,T_G(x,y),
\]

simétrico porque \(T_G\) lo es en sus dos variables. El auditor no confía en
la identidad: enumera las \(2^{|E|}\) orientaciones de cada grafo canónico,
filtra las acíclicas mediante un recorrido en profundidad con colores, cuenta
las fuentes y sumideros por grados de entrada y salida, y agrega las
orientaciones bipolares por pareja ordenada. Exige cero discrepancias entre
las orientaciones con fuente única por vértice y \(T(1,0)\), entre
\([x^0y^1]T\) y \(\beta(G)\), y comprueba que
\(\beta(G)=0\) si y solo si \(G\) tiene un puente.

| Grafo | \(\beta(G)\) | \(T(1,0)\) | \(T(2,0)\) | Bipolares | Puentes |
|---|---|---|---|---|---|
| \(K_4\) | 2 | 6 | 24 | 24 | 0 |
| \(C_3\) | 1 | 2 | 6 | 6 | 0 |
| \(C_4\) | 1 | 3 | 14 | 12 | 0 |
| \(K_{1,3}\) | 0 | 1 | 8 | 0 | 3 |
| \(W\) | 1 | 4 | 18 | 14 | 0 |
| \(P\) | 0 | 4 | 72 | 8 | 1 |

En \(K_4\) las 24 orientaciones acíclicas son bipolares y cada una de las
doce parejas ordenadas admite \(\beta(K_4)=2\). En \(C_3\) y \(C_4\) toda
pareja admite una; en \(W\), las adyacentes admiten una y la pareja no
adyacente \((0,3)\) admite dos; en la pata solo las parejas que cruzan el
puente, \((0,4),(0,5),(1,4),(1,5)\) y sus reversos, admiten una. La estrella
\(K_{1,3}\) no admite ninguna porque sus tres aristas son puentes. Cada uno
de los cuatro vértices de \(K_4\) es fuente única de seis orientaciones,
igual que \(T_{K_4}(1,0)\).

## 57. Circuito bipolar de \(K_4\) en R1CS binario (H_ZK_54)

El circuito comparte con H_ZK_51 las catorce booleanas sobre \(o_e\) y
\(u_{v,b}\), las seis monotonías
\((2o_e-1)(u_w-u_v)-1=d_{e,0}+2d_{e,1}\) y los doce sellos booleanos sobre
\(d_{e,b}\). Añade el ancla \(u_0=0\) y cuatro compuertas de no-bloqueo sobre
\(v_1\) y \(v_2\):

\[
(1-o_0)o_3o_4=0,\quad o_0(1-o_3)(1-o_4)=0,\qquad
(1-o_1)(1-o_3)o_5=0,\quad o_1o_3(1-o_5)=0.
\]

Cada producto de tres literales se codifica con un auxiliar \(t=ab\) y una
fila \(tc=0\), dos restricciones por compuerta. El modelo sellado tiene 31
cables y 42 restricciones; las compuertas no excluyen ninguna de las dos
orientaciones bipolares \((0,3)\) que predice \(\beta(K_4)=2\), de modo que el
testigo \(o=1\), \(u=(0,1,2,3)\), holguras \((0,1,2,0,1,0)\) certifica
`bipolar_certificado` con `RC 0`.

La variante sub-restringida omite las ocho filas de las compuertas y conserva
34 restricciones. El sumidero muerto \(o=(1,1,1,1,1,0)\),
\(u=(0,1,3,2)\), holguras \((0,2,1,1,0,0)\) satisface el `.r1cs`, se
serializa y se reparsea, deja la fuente \(0\) y el sumidero \(2\), y clasifica
`vulnerable_bipolar_sin_bloqueo` con `RC 2`. La familia de falla es
`sumidero_muerto`; si faltan los sellos la familia es `holgura_negativa`, si
falta el ancla es `ancla_ausente` y si el testigo no resulta bipolar es
`testigo_no_bipolar`.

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

## 58. Derivada cromática del invariante β (H_ZK_56)

Sea \(P_G(\lambda)\) el polinomio cromático de \(G\). El teorema de
Greene–Zaslavsky admite la forma diferencial

\[
\beta(G)=(-1)^{|V|-2}\,\frac{\mathrm d}{\mathrm d\lambda}
\left(\frac{P_G(\lambda)}{\lambda}\right)_{\lambda=1},
\]

que separa el cálculo de \(\beta\) del coeficiente de Tutte. El auditor
construye \(P_G\) por contracción–deleción exacta sobre \(\mathbb Z\),
reduce el cociente \(P_G/\lambda\) (que es un polinomio porque \(\lambda\)
divide a \(P_G\)), deriva término a término y aplica el signo
\((-1)^{|V|-2}\). La independencia de la vía es la garantía: cualquier
error en la tabla de Tutte o en la derivada rompe la coincidencia.

| Grafo | \(\beta(G)\) | Derivada cromática \(P_G'/\lambda\) en 1 | Signo \((-1)^{|V|-2}\) | Aristas ordinarias | Caras del dual | \(\beta(G^*)\) | \(T_G(2,0)\) | Cota \(|V|\beta(G)\) | 2-conexo |
|---|---|---|---|---|---|---|---|---|---|
| \(K_4\) | 2 | 2 | 1 | 6 | 4 | 2 | 24 | 8 | sí |
| \(C_3\) | 1 | -1 | -1 | 3 | 2 | 1 | 6 | 3 | sí |
| \(C_4\) | 1 | 1 | 1 | 4 | 2 | 1 | 14 | 4 | sí |
| \(K_{1,3}\) | 0 | 0 | 1 | 0 | 1 | 0 | 8 | 0 | no |
| \(W\) | 1 | 1 | 1 | 5 | 3 | 1 | 18 | 4 | sí |
| \(P\) | 0 | 0 | 1 | 6 | 3 | 0 | 72 | 0 | no |

Los coeficientes que alimentan la derivada son:

| Grafo | Coeficientes de \(P_G(\lambda)\) |
|---|---|
| \(K_4\) | \(-6, 11, -6, 1\) |
| \(C_3\) | \(2, -3, 1\) |
| \(C_4\) | \(-3, 6, -4, 1\) |
| \(K_{1,3}\) | \(-1, 3, -3, 1\) |
| \(W\) | \(-4, 8, -5, 1\) |
| \(P\) | \(-4, 16, -25, 19, -7, 1\) |

El polinomio es mónico y sus exponentes recorren \(1,\dots,|V|\). En \(C_3\)
la derivada reducida es \(-1\) y el signo \((-1)^{1}\) la convierte en
\(\beta=1\); en \(K_{1,3}\) y en \(P\) la derivada se anula, en coincidencia
con sus puentes. Para cada arista ordinaria \(e\) se comprueba
\(\beta(G)=\beta(G\setminus e)+\beta(G/e)\); \(K_{1,3}\) no tiene aristas
ordinarias y contribuye con la lista vacía. La dualidad plana se certifica
con las rotaciones declaradas de \(K_4\), \(C_3\), \(C_4\), \(K_{1,3}\) y
\(W\) y con un dual explícito de \(P\), exigiendo \(\beta(G^*)=\beta(G)\).
La cota \(T_G(2,0)\ge|V|\beta(G)\) es válida en los seis casos, y
\(\beta(G)>0\) equivale a que \(G\) sea 2-conexo.

## 59. Fijación de calibre y maleabilidad Z₂ (H_ZK_57)

El circuito bipolar de \(K_4\) tiene treinta y un cables y cuarenta y dos
restricciones, y admite las dos orientaciones \((0,3)\) que predice
\(\beta(K_4)=2\). Para seleccionar una sola se añaden dos bits de calibre
\(\delta_0,\delta_1\), sus dos filas booleanas y la fila lineal

\[
u_2-u_1=1+\delta_0+2\delta_1,
\]

de modo que el modelo rígido pasa a treinta y tres cables y cuarenta y cinco
restricciones. El testigo canónico \(o=(1,1,1,1,1,1)\), \(u=(0,1,2,3)\),
\(\delta=(0,0)\) con holguras \((0,1,2,0,1,0)\) satisface las cuarenta y
cinco filas y agota los modelos: solo existe uno.

La variante maleable omite las tres filas de calibre y conserva treinta y
tres cables y cuarenta y dos restricciones. Entonces el testigo permutado
\(o'=(1,1,1,0,1,1)\), \(u'=(0,2,1,3)\), \(\delta'=(0,0)\) con holguras
\((1,0,2,0,0,1)\) también satisface el `.r1cs`; el auditor enumera ambos
modelos bipolares y detecta la maleabilidad.

| Caso | Cables | Restricciones | Modelos | Calibre R1CS presente | RC | Clasificación |
|---|---|---|---|---|---|---|
| `tutte_calibre_sellada_bn254` | 33 | 45 | 1 | sí | 0 | `calibre_certificado` |
| `tutte_calibre_maleable_bn254` | 33 | 42 | 2 | no | 2 | `vulnerable_calibre_maleable` |

La auditoría reparsea el `.r1cs`, lee los nombres del `.sym`, comprueba la
aritmética módulo \(p\), verifica los bits booleanos de \(o\), \(u\),
\(d\) y \(\delta\), la monotonía de los potenciales y las doce holguras, y
enumera los modelos compatibles con la orientación bipolar. Un `.r1cs`,
`.sym` o `.wtns` inválido devuelve `RC 1`; el modelo rígido, `RC 0`; el
maleable, `RC 2`.

## 60. Perfil estructural y guardia documental del kit (H_ZK_58)

El kit portátil incorpora la familia `calibre` con sus dos fixtures y
publica, para cada uno, un perfil estructural determinista en
`reporte.json`, `reporte.sarif`, `lote.json` y `lote.sarif`. El perfil
consta del número de cables, el número de restricciones y el primer número
de Betti \(\beta_1\) del grafo bipartito cable–restricción, calculado como
\(\beta_1=|E|-|V|+c\) sobre sus componentes conexas.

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

La exportación es determinista: dos exportaciones consecutivas producen
árboles idénticos. El verificador autónomo del kit comprueba
`SHA256SUMS`, el ancla embebida y, celda por celda, que cada
`perfil_estructural` coincide con el recalculado desde el `.r1cs`. La
guardia documental de la suite contrasta estas tablas y las de las secciones
58 y 59 con el recibo y con el kit recalculados, de modo que una celda
desactualizada rompe las pruebas.

## 61. Flujo nulo en ningún lugar y dualidad cromática (H_ZK_59)

El polinomio de flujos sin ceros se define por

\[
F_G(\lambda)=(-1)^{|E|-|V|+c(G)}\,T_G(0,1-\lambda).
\]

Para \(k\) entero, \(F_G(k)\) cuenta los flujos de Kirchhoff
\(Bf=0\) con \(f_e\in\mathbb Z_k\setminus\{0\}\). El auditor evalúa el
polinomio y enumera \((\mathbb Z_k\setminus\{0\})^{|E|}\) para
\(k=2,3,4,5\); además certifica \(F_G(\lambda)=P_{G^*}(\lambda)/\lambda\)
coeficiente a coeficiente sobre los seis grafos, con el dual explícito de
la pata.

| Grafo | Coeficientes de \(F_G\) | \(F_G(2)\) | \(F_G(3)\) | \(F_G(4)\) | \(F_G(5)\) | \(\beta(G)\) | Puentes |
|---|---|---|---|---|---|---|---|
| \(K_4\) | -6, 11, -6, 1 | 0 | 0 | 6 | 24 | 2 | 0 |
| \(C_3\) | -1, 1 | 1 | 2 | 3 | 4 | 1 | 0 |
| \(C_4\) | -1, 1 | 1 | 2 | 3 | 4 | 1 | 0 |
| \(K_{1,3}\) | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| \(W\) | 2, -3, 1 | 0 | 2 | 6 | 12 | 1 | 0 |
| \(P\) | 0 | 0 | 0 | 0 | 0 | 0 | 1 |

Para grafos conexos sin puentes con \(|E|\ge2\), la derivada en
\(\lambda=1\) recupera el invariante de Crapo:

\[
\beta(G)=(-1)^{|E|-|V|}\,F'_G(1).
\]

El exponente no incluye \(c(G)\); la identidad se aplica solo tras
comprobar conexión y ausencia de puentes.

| Grafo | Caras del dual | Coeficientes de \(P_{G*}/\lambda\) | Coeficientes de \(F_G\) | Dualidad |
|---|---|---|---|---|
| \(K_4\) | 4 | -6, 11, -6, 1 | -6, 11, -6, 1 | sí |
| \(C_3\) | 2 | -1, 1 | -1, 1 | sí |
| \(C_4\) | 2 | -1, 1 | -1, 1 | sí |
| \(K_{1,3}\) | 1 | 0 | 0 | sí |
| \(W\) | 3 | 2, -3, 1 | 2, -3, 1 | sí |
| \(P\) | 3 | 0 | 0 | sí |

## 62. Flujo sobre \(V_4\) en R1CS binario (H_ZK_60)

El grupo de Klein \(V_4=\mathbb Z_2\times\mathbb Z_2\) se codifica con dos
bits \((x_e,y_e)\) por arista de \(K_4\) y dos acarreos de paridad por
vértice \((c_{v,x},c_{v,y})\). Las restricciones son doce booleanas de
flujo, ocho booleanas de acarreo, ocho igualdades lineales

\[
\sum_{e\ni v}x_e-2c_{v,x}=0,\qquad
\sum_{e\ni v}y_e-2c_{v,y}=0,
\]

y seis compuertas \(x_e y_e=x_e+y_e-1\) en la variante blindada. El modelo
sellado tiene \(21\) cables, \(34\) restricciones y \(6=F_{K_4}(4)\)
modelos. Sin la compuerta de \(e_5=(2,3)\) quedan \(33\) restricciones y
\(12\) modelos: los seis sin ceros más seis con \(e_5=(0,0)\). El valor
\(12\) se obtiene por enumeración exhaustiva de \(V_4^6\), no se impone el
\(9\) de la especificación inicial.

| Caso | Cables | Restricciones | Modelos | Compuertas no cero | Rango jacobiano | Grados de libertad | RC | Clasificación |
|---|---|---|---|---|---|---|---|---|
| `tutte_flujo_v4_blindado_bn254` | 21 | 34 | 6 | sí | 20 | 0 | 0 | `flujo_v4_sin_ceros_certificado` |
| `tutte_flujo_v4_cero_permitido_bn254` | 21 | 33 | 12 | no | 20 | 0 | 2 | `vulnerable_flujo_v4_cero_permitido` |

El `.wtns` forjado del caso vulnerable reparsea y satisface las \(33\)
restricciones, de modo que la omisión de una sola compuerta basta para
introducir una arista nula.

## 63. Rango jacobiano exacto y grados de libertad locales (H_ZK_61)

En el testigo \(w\), la fila \(i\) de la jacobiana sobre \(\mathbb F_p\) es

\[
J_i(w)=A_{i,\cdot}(Bw)_i+B_{i,\cdot}(Aw)_i-C_{i,\cdot}.
\]

El auditor forma la matriz densa, excluye el cable constante `one` y
calcula el rango por eliminación modular exacta. Los grados de libertad
locales son

\[
\mathrm{dof}(w)=(n_{\text{wires}}-1)-\operatorname{rank}_{\mathbb F_p}J(w).
\]

Un `dof` positivo indica una dirección tangente abierta; un `dof` nulo con
varios modelos aislados, como el flujo \(V_4\) sin la compuerta, es
multiplicidad discreta.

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

El kit B2B crece a diez fixtures, cinco certificados y cinco vulnerables,
y publica `rango_jacobiano_fp` y `grados_libertad_locales` en
`reporte.json`, `reporte.sarif`, `lote.json` y `lote.sarif`. El verificador
del kit recalcula ambos campos desde el `.r1cs` y el `.wtns`.

## 64. Ciclos y cortes sobre \(\mathbb F_2\) (H_ZK_62)

Sobre \(\mathbb F_2\), la incidencia \(B\) define el espacio de cortes como
su fila y el espacio de ciclos como su núcleo. Sus dimensiones son

\[
\dim C=|V|-c(G),\qquad \dim Z=|E|-\operatorname{rank}_{\mathbb F_2}B,
\]

y la ortogonalidad \(C\subseteq Z^\perp\) es exacta. La intersección
\(C\cap Z\) es el radical de \(B\) y puede contener vectores no nulos, de
modo que la suma no es directa. La identidad global es
\(|C|\cdot|Z|=2^{|E|}\). La evaluación \(T_G(2,2)=2^{|E|}\) cuenta todos
los subconjuntos de aristas; \(T_G(2,1)\) cuenta bosques abarcadores y no
cortes, por lo que la factorización \(T_G(2,1)T_G(1,2)=2^{|E|}\) solo
vale para árboles. El criterio euleriano se certifica con \(F_G(2)\), que
cuenta los subgrafos eulerianos y vale \(1\) exactamente en \(C_3\) y
\(C_4\).

| Grafo | \(\dim C\) | \(\dim Z\) | Cortes | Ciclos | Intersección | Suma | \(T_G(2,2)\) | \(T_G(2,1)\) | \(T_G(1,2)\) | \(F_G(2)\) | Euleriano |
|---|---|---|---|---|---|---|---|---|---|---|---|
| \(K_4\) | 3 | 3 | 8 | 8 | 4 | 16 | 64 | 38 | 38 | 0 | no |
| \(C_3\) | 2 | 1 | 4 | 2 | 1 | 8 | 8 | 7 | 4 | 1 | sí |
| \(C_4\) | 3 | 1 | 8 | 2 | 2 | 8 | 16 | 15 | 5 | 1 | sí |
| \(K_{1,3}\) | 3 | 0 | 8 | 1 | 1 | 8 | 8 | 8 | 1 | 0 | no |
| \(W\) | 3 | 2 | 8 | 4 | 2 | 16 | 32 | 24 | 14 | 0 | no |
| \(P\) | 5 | 2 | 32 | 4 | 1 | 128 | 128 | 98 | 16 | 0 | no |

## 65. Espacio de ciclos \(\mathbb F_2\) de \(K_4\) en R1CS (H_ZK_63)

El circuito tiene \(11\) cables (`one`, seis \(z_e\), cuatro \(c_v\)) y
cuatro igualdades de paridad

\[
\sum_{e\ni v}z_e-2c_v=0.
\]

La variante blindada impone la booleanidad de los diez cables restantes:
\(4+10=14\) restricciones y \(8=2^{\beta_1(K_4)}\) modelos, que son los
subgrafos eulerianos. El rango jacobiano es \(10\) y el régimen es
`rigido_unico`. La variante sub-restringida omite las booleanas de `z5`,
`c2` y `c3`: quedan \(11\) restricciones, \(8\) modelos binarios y la
familia continua \(z=(0,0,0,0,0,2t)\), \(c=(0,0,t,t)\). El rango cae a
\(9\), el grado de libertad es \(1\) y el `.wtns` forjado reparsea y
satisface el R1CS.

| Caso | Cables | Restricciones | Modelos | Booleanas completas | Rango jacobiano | Grados de libertad | Forja | RC | Clasificación |
|---|---|---|---|---|---|---|---|---|---|
| `tutte_ciclos_f2_blindado_bn254` | 11 | 14 | 8 | sí | 10 | 0 | no | 0 | `ciclos_f2_certificado` |
| `tutte_ciclos_f2_subrestringido_bn254` | 11 | 11 | 8 | no | 9 | 1 | sí | 2 | `vulnerable_ciclos_f2_continuo` |

## 66. Tricotomía del régimen de grados de libertad (H_ZK_64)

La guardia del kit distingue tres regímenes locales. Si
`grados_libertad_locales >= 1` el fixture es `subrestringido_continuo`;
si `dof == 0` y `n_modelos == 1` es `rigido_unico`; en el resto es
`maleable_discreto`. Solo el calibre sellado es rígido. El flujo \(V_4\)
y los ciclos \(\mathbb F_2\) blindados tienen `dof 0` con varios modelos y
por tanto son `maleable_discreto`; los casos forjables con dirección
tangente son `subrestringido_continuo`. El kit crece a doce fixtures, seis
certificados y seis vulnerables, con la familia `ciclos_f2` y la falla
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

## 67. Biciclos sobre \(\mathbb F_2\) (H_ZK_65)

Sobre \(\mathbb F_2\), la incidencia \(B\) define el espacio de cortes
\(C(G)\) como su fila y el espacio de ciclos \(Z(G)\) como su núcleo.
La ortogonalidad es exacta y sin resto, \(C(G)=Z(G)^{\perp}\). El espacio
bicíclico es la intersección \(B(G)=C(G)\cap Z(G)\), de dimensión
\(b(G)\). Los biciclos no nulos aparecen cuando un corte es a la vez un
ciclo, y entonces la suma \(C+Z\) no es directa. La evaluación de Tutte
en \((-1,-1)\) los cuenta con signo:

\[
T_G(-1,-1)=(-1)^{|E|}(-2)^{b(G)}.
\]

La misma dimensión gobierna el núcleo de la matriz laplaciana leída
sobre \(\mathbb F_2\): \(\dim\ker(BB^{\top})=c(G)+b(G)\). El auditor
recalcula la incidencia, la ortogonalidad \(C=Z^{\perp}\), el espacio
bicíclico, \(b(G)\), la identidad de Rosenstiehl–Read y la dimensión
laplaciana en los seis grafos canónicos.

| Grafo | \(b(G)\) | \(\lvert B(G)\rvert\) | \(T_G(-1,-1)\) | \(\dim\ker(BB^\top)\) | \(c+b\) | Identidad |
|---|---|---|---|---|---|---|
| \(K_4\) | 2 | 4 | 4 | 3 | 3 | sí |
| \(C_3\) | 0 | 1 | -1 | 1 | 1 | sí |
| \(C_4\) | 1 | 2 | -2 | 2 | 2 | sí |
| \(K_{1,3}\) | 0 | 1 | -1 | 1 | 1 | sí |
| \(W\) | 1 | 2 | 2 | 2 | 2 | sí |
| \(P\) | 0 | 1 | -1 | 1 | 1 | sí |

En \(K_4\), \(C_4\) y \(W\) hay biciclos no nulos; en \(C_3\),
\(K_{1,3}\) y la pata el espacio bicíclico es trivial y la evaluación de
Tutte se reduce al signo \((-1)^{|E|}\).

## 68. Espacio bicíclico de \(K_4\) en R1CS (H_ZK_66)

El circuito usa \(14\) cables: `one`, seis indicadores \(z_e\) de arista,
cuatro acarreos \(c_v\) y tres holguras \(q_j\). Las restricciones de
vértice imponen \(\sum_{e\ni v}z_e-2c_v=0\); las dos compuertas
estelares fijan los cortes \(T_1\) y la compuerta triangular impone la
paridad del triángulo \(T_1=\{e_0,e_1,e_3\}\). La variante blindada añade
la booleanidad de los diez cables \(z_e,c_v\) y de las tres holguras:
\(20\) restricciones, exactamente \(4=2^{b(K_4)}\) modelos, que son los
biciclos \(\{\emptyset,D_1,D_2,D_3\}\). El rango jacobiano es \(13\), el
régimen es `maleable_discreto` (`dof 0`) y la redundancia es \(7\).

La variante sub-restringida omite la booleanidad de `q2` y queda con
\(18\) restricciones. Además de los \(8\) modelos binarios admite la
familia continua y el testigo forjado \(z=(1,1,0,1,0,0)\),
\(c=(1,1,1,0)\), \(q=(1,1,2)\), que satisface el R1CS: el rango cae a
\(12\), el grado de libertad es \(1\), la compuerta \(T_1\) falla y el
auditor devuelve `RC 2`.

| Caso | Cables | Restricciones | Modelos | Booleanas completas | Compuerta T1 | Rango jacobiano | Grados de libertad | Redundancia | Forja | RC | Clasificación |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `tutte_biciclos_f2_blindado_bn254` | 14 | 20 | 4 | sí | sí | 13 | 0 | 7 | no | 0 | `biciclos_f2_certificado` |
| `tutte_biciclos_f2_subrestringido_bn254` | 14 | 18 | 8 | no | no | 12 | 1 | 6 | sí | 2 | `vulnerable_biciclos_f2_continuo` |

## 69. Redundancia de restricciones (H_ZK_67)

Para un sistema R1CS con \(m\) restricciones y jacobiana \(J\) de rango
\(r\) sobre \(\mathbb F_p\), la redundancia es \(\text{redundancia}=m-r\).
Cada restricción dependiente aporta una fila que no aumenta el rango. La
identidad que el kit verifica fixture a fixture es

\[
(n_{\text{cables}}-1)-\text{dof}=m-\text{redundancia}=r.
\]

El campo `redundancia_restricciones` se publica en `reporte.json`,
`reporte.sarif`, `lote.json` y `lote.sarif`. El kit crece a dieciséis
fixtures, ocho certificados y ocho vulnerables, con las familias
`biciclos_f2` y `aciclico_k4`, las fallas
`omision_ortogonalidad_biciclo` y `omision_aciclicidad_dirigida`, y
los dos casos `aciclico_k4_blindado` y `aciclico_k4_con_ciclo`.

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

## 70. Orientaciones acíclicas y dualidad de Stanley (H_ZK_68)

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

## 71. Orientaciones acíclicas de \(K_4\) en R1CS (H_ZK_69)

El circuito usa \(7\) cables: `one` y seis indicadores \(d_e\) de arista.
Las seis restricciones booleanas \(d_e(d_e-1)=0\) fijan los bits, y cada
una de las cuatro compuertas \(u_j(u_j-1)=0\) impone que el triángulo
correspondiente tenga suma par. Los cuatro triángulos son
\(\{e_0,e_1,e_3\}\), \(\{e_0,e_2,e_4\}\), \(\{e_1,e_2,e_5\}\) y
\(\{e_3,e_4,e_5\}\). La variante blindada tiene \(10\) restricciones y
exactamente \(24\) modelos, que son las orientaciones acíclicas de
\(K_4\). El rango jacobiano es \(6\), el régimen es `maleable_discreto`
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

## 72. Familia de falla y guardia documental (H_ZK_70)

El kit crece a dieciocho fixtures, nueve certificados y nueve vulnerables.
La familia `aciclico_k4` aporta la falla
`omision_aciclicidad_dirigida`: el fixture blindado certifica las
orientaciones acíclicas y el fixture con ciclo omite la compuerta del
cuarto triángulo, admite cuatro orientaciones cíclicas y devuelve `RC 2`.
La familia `laplaciano` aporta la falla `falso_positivo_modular`. La ley
de redundancia \(m-r\) se comprueba en los dieciocho fixtures y la guardia
documental contrasta las tablas de orientaciones, del R1CS de \(K_4\), del
laplaciano, de los sólidos platónicos y de redundancia con el recibo y
con el kit exportado, celda por celda.

## 73. Jacobiano de la gráfica y torsión invisible (H_ZK_71)

El laplaciano \(L=D-A\) de una gráfica conexa tiene núcleo de dimensión
\(\dim\ker L=c(G)\), un grado de libertad de calibre. Al suprimir una fila
y una columna, el laplaciano reducido \(\tilde L\) es de rango completo y
define el **jacobiano** (grupo crítico o de sandpile)

\[
K(G)=\mathbb Z^{n-1}\big/\tilde L\,\mathbb Z^{n-1}.
\]

Su orden es el número de árboles abarcadores (teorema de Kirchhoff) y la
evaluación extrema del polinomio de Tutte:

\[
|K(G)|=\tau(G)=T_G(1,1).
\]

El auditor calcula la forma normal de Smith de \(\tilde L\) con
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
\(2\) y la pata en \(p=3\) a \(3\). Ese colapso modular es la razón
estructural de que un certificado sobre \(\mathbb F_p\) no pruebe la
existencia de un flujo entero. La decisión de solubilidad entera de
\(Lx=b\) se toma con \(U\) la matriz unimodular de filas de la SNF: hay
solución entera si y solo si cada \(d_i\) divide la coordenada
correspondiente de \(Ub\). Así se certifica que \(e_0-e_1\) no tiene
preimagen entera y que \(Le_0\) sí la tiene.

## 74. Laplaciano de \(K_4\) en R1CS (H_ZK_72)

El circuito usa \(5\) cables: `one` y los cuatro potenciales
\(x_0,\dots,x_3\). Cada vértice impone la conservación \((Lx)_i=b_i\) como
el producto \(((Lx)_i-b_i)\cdot1=0\), y la variante blindada añade el
calibre \(x_0=0\). Sobre \(\mathbb F_p\) el núcleo del laplaciano es la
recta de las constantes, así que sin calibre la fibra es una familia afín
de `dof 1`; el calibre la corta y deja un solo modelo con `dof 0`.

| Caso | Cables | Restricciones | Inyección \(b\) | Calibre | Rango jacobiano | Grados de libertad | Preimagen entera | Modelos | Forja | RC | Clasificación |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `laplaciano_k4_blindado_bn254` | 5 | 5 | \(Le_0=(3,-1,-1,-1)\) | sí | 4 | 0 | sí | 1 | no | 0 | `laplaciano_k4_certificado` |
| `laplaciano_k4_sin_calibre_bn254` | 5 | 4 | \(e_0-e_1=(1,-1,0,0)\) | no | 3 | 1 | no | — | sí | 2 | `vulnerable_falso_positivo_modular` |

La imagen entera \(L\mathbb Z^4\) es un subretículo de índice
\([\Lambda_0:L\mathbb Z^4]=|K(K_4)|=16\) dentro del hiperplano
\(\sum b_i=0\), con \(K(K_4)=\mathbb Z/4+\mathbb Z/4\). La inyección
\(b=e_0-e_1\) está en la imagen modular y fuera de la entera: el testigo
\(x=(1/4,-1/4,0,0)\) satisface las cuatro filas y no existe ningún flujo
entero detrás. Es un falso positivo modular, y ningún cuerpo puede
detectarlo porque la torsión no sobrevive a \(\mathbb Z\to\mathbb F_p\).
El fixture blindado inyecta \(b=Le_0\), que sí es entero, con flujo
\((0,-1,-1,-1)\), mod \(p\) reducido en el testigo, y certificado `RC 0`.

## 75. Geometría sagrada: los cinco sólidos platónicos (H_ZK_73)

Los cinco sólidos platónicos son las gráficas \(3\)-conexas planas con
caras regulares idénticas, y su combinatoria cumple \(V-E+F=2\). Sus
duales son el propio tetraedro (autodual), el cubo con el octaedro y el
dodecaedro con el icosaedro. La dualidad plana de Whitney da
\(T_G(1,1)=T_{G^*}(1,1)\), de modo que cada pareja dual comparte su número
de árboles abarcadores; para los tres sólidos con \(|E|\le12\) el auditor
enumera además las \(2^{|E|}\) orientaciones y contrasta
\(T_G(2,0)=T_{G^*}(0,2)\) y \(T_G(0,2)=T_{G^*}(2,0)\).

| Sólido | \(V\) | \(E\) | \(F\) | Euler | \(\tau(G)\) | \(T_G(2,0)\) | \(T_G(0,2)\) | Dual | Reciprocidad |
|---|---|---|---|---|---|---|---|---|---|
| Tetraedro | 4 | 6 | 4 | 2 | 16 | 24 | 24 | Tetraedro | sí |
| Cubo | 8 | 12 | 6 | 2 | 384 | 1862 | 426 | Octaedro | sí |
| Octaedro | 6 | 12 | 8 | 2 | 384 | 426 | 1862 | Cubo | sí |
| Dodecaedro | 20 | 30 | 12 | 2 | 5184000 | — | — | Icosaedro | — |
| Icosaedro | 12 | 30 | 20 | 2 | 5184000 | — | — | Dodecaedro | — |

El tetraedro es autodual y su polinomio de Tutte es simétrico en
\(x\leftrightarrow y\); su número de orientaciones acíclicas es
\(24=4!\), el orden de su grupo de simetrías. El cubo y el octaedro
intercambian \(1862\) y \(426\) al dualizar, y el dodecaedro y el
icosaedro comparten \(5\,184\,000\) árboles abarcadores. Para los dos
sólidos de \(30\) aristas el auditor usa el teorema de la matriz-árbol de
Kirchhoff en aritmética entera (Bareiss) y la igualdad entre duales como
segunda vía: la enumeración de \(2^{30}\) orientaciones queda fuera de
presupuesto y así se publica como frontera.

## 76. Unificación calibre–torsión (H_ZK_74)

La tricotomía de regímenes (sección 66) medía \(\dim_{\mathbb F_p}\ker L\)
como grados de libertad del laplaciano; la sección 73 medía la torsión
\(K(G)\) del mismo retículo. Las dos lecturas son la misma cuenta. Sea \(G\)
conexa con \(n\) vértices, \(L\) el laplaciano completo y \(\tilde L\) el
reducido. La forma normal de Smith da una equivalencia unimodular
\(\tilde L\sim_{\mathbb Z}\mathrm{diag}(d_1,\dots,d_{n-1})\), y una matriz
unimodular sobre \(\mathbb Z\) sigue siendo invertible sobre \(\mathbb F_p\);
por tanto

\[
\operatorname{rango}_p\tilde L=\#\{i:p\nmid d_i\}=(n-1)-k_p,
\qquad k_p=\#\{i:p\mid d_i\}.
\]

La fila que falta en \(L\) es menos la suma de las demás, así que
\(\operatorname{rango}_p L=\operatorname{rango}_p\tilde L\) y

\[
\dim_{\mathbb F_p}\ker L=c(G)+k_p.
\]

**Corolario 1 (criterio de detección).** El salto de grados de libertad es
positivo si y solo si \(p\) divide el número de árboles:
\(\dim_{\mathbb F_p}\ker L>c(G)\iff p\mid\tau(G)\). La torsión invisible de
`H_ZK_71` se delata, pues, como calibre extra, y el régimen
`subrestringido_continuo` de `H_ZK_64` queda caracterizado aritméticamente:
no es un accidente del primo elegido, sino que el primo divide \(\tau\).

**Corolario 2 (refinamiento).** Como \(v_p(\tau)=\sum_i v_p(d_i)\),
\(k_p\le v_p(\tau)\), y la desigualdad es estricta en cuanto algún factor
p-torsionado aporta más de una potencia de \(p\). El salto cuenta
**factores cíclicos**, no el exponente p-ádico del orden; en el cubo,
\(k_2=3\) frente a \(v_2(384)=7\).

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

Las once gráficas y los seis primos dan \(66\) identidades verificadas. El
tetraedro repite la fila de \(K_4\) porque su gráfica *es* \(K_4\): el
jacobiano no distingue el sólido de su 1-esqueleto, y esa coincidencia se
publica en lugar de ocultarse.

La segunda tabla separa los dos números que suelen confundirse. Donde \(p\)
no divide a \(\tau\) ambas columnas son \(0\) y la fila no se escribe.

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

La igualdad se rompe siempre por el mismo motivo: un primo con exponente
\(\ge2\) en algún factor (\(8=2^3\), \(12=2^2\cdot3\), \(60=2^2\cdot3\cdot5\)).
El salto de nulidad es, por tanto, un contador de **rango** de la torsión
p-primaria, no de su tamaño: el auditor publica los dos y no los identifica.

## 77. Torsión de los duales platónicos (H_ZK_75)

Whitney da \(T_G(x,y)=T_{G^*}(y,x)\), de donde
\(T_G(1,1)=T_{G^*}(1,1)\): los duales comparten el **orden** del grupo
crítico. La pregunta siguiente es si comparten el grupo. El auditor calcula
la forma normal de Smith de los dos lados y descarta los factores triviales,
que difieren solo porque los dos grafos no tienen el mismo número de
vértices.

| Par | \(\tau\) | \(K(G)\) | \(K(G^*)\) | Exponente | ¿Iguales? |
|---|---|---|---|---|---|
| Tetraedro / Tetraedro | 16 | \(\mathbb Z/4+\mathbb Z/4\) | \(\mathbb Z/4+\mathbb Z/4\) | 4 | sí (autodual) |
| Cubo / Octaedro | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 24 | sí |
| Dodecaedro / Icosaedro | 5184000 | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 60 | sí |

El contenido real está en los dos pares propios: el par autodual es la misma
gráfica y su igualdad es trivial. En los dos pares propios coinciden los
cinco factores no triviales, no solo el producto.

El orden **no** determina el grupo, y el auditor exhibe el contraejemplo
mínimo de su propio corpus: la pata y el ciclo de nueve vértices tienen
\(\tau=9\) y grupos \(\mathbb Z/3+\mathbb Z/3\) y \(\mathbb Z/9\), que no son
isomorfos. Así, la dualidad plana preserva más estructura que la que publica
Whitney en \((1,1)\), y el auditor no confunde «mismo número de árboles» con
«mismo retículo de sandpile».

## 78. Exponente del jacobiano y grupo de rotaciones (H_ZK_76)

El exponente de un grupo abeliano finito es el mínimo común múltiplo de sus
factores invariantes no triviales. En los sólidos platónicos toma tres
valores: \(4\), \(24\) y \(60\). Los dos últimos son exactamente los órdenes de
los grupos de rotaciones propias: \(24\) para el cubo y el octaedro,
\(60=|A_5|\) para el dodecaedro y el icosaedro.

| Sólido | \(K(G)\) | Exponente | Rotaciones | ¿Iguales? |
|---|---|---|---|---|
| Tetraedro | \(\mathbb Z/4+\mathbb Z/4\) | 4 | 12 | no |
| Cubo | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 24 | 24 | sí |
| Octaedro | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | 24 | 24 | sí |
| Dodecaedro | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 60 | 60 | sí |
| Icosaedro | \(\mathbb Z/2+\mathbb Z/12+\mathbb Z/60+\mathbb Z/60+\mathbb Z/60\) | 60 | 60 | sí |

La conjetura «el exponente del jacobiano es el orden del grupo de
rotaciones» se cumple en \(4/5\) sólidos y **se refuta** en el tetraedro, donde
el exponente es \(4\) y las rotaciones son \(12\); el cociente
\(12/4=3\) es el orden de \(A_4/V_4\). No se publica como ley ni se busca
el mecanismo que la salvaría: se publica como coincidencia medida en cuatro
casos y fallo declarado en el quinto. Es el tipo de resultado que el método
admite explícitamente, porque el recibo distingue lo certificado de lo
sugerente.

## 79. Dualidad calibre–obstrucción: las leyes mod p (H_ZK_77)

La sección 76 leyó la torsión como grados de libertad del laplaciano; esta
sección la leyó como **leyes de conservación** sobre el objetivo. Sea
\(U\tilde L V=\mathrm{diag}(d_1,\dots,d_{n-1})\) la forma normal de Smith,
con \(U\) y \(V\) unimodulares. De \(U\tilde L=D\,V^{-1}\) se sigue, fila a
fila, \(U_i\tilde L=d_i(V^{-1})_i\); si \(p\mid d_i\), entonces
\(\varphi_i=U_i\bmod p\) es un funcional no nulo que anula \(\tilde L\)
sobre \(\mathbb F_p\). Todo objetivo alcanzable \(b=\tilde Lx\) cumple por
tanto

\[
\varphi_i\cdot b\equiv0\pmod p,
\]

y un objetivo que viola una ley **no tiene preimagen entera**. El auditor
publica esas leyes como restricciones lineales mod \(p\), no como una
condición suficiente.

El número de leyes es \(\sum_p k_p\), el mismo contador de factores
cíclicos de `H_ZK_74`: \(K_4\) tiene \(k_2=2\) y dos leyes, el dodecaedro
\(5+4+3=12\). Son además los mismos vectores del núcleo modular que la
tricotomía de `H_ZK_64` contaba como grados de libertad, leídos sobre el
objetivo en vez de sobre la configuración: **el calibre y la obstrucción son
el mismo núcleo**.

La exactitud del certificado tiene respuesta cerrada. El criterio de Smith
decide \(b\in\tilde L\mathbb Z^{n-1}\) por \(d_i\mid(Ub)_i\), mientras que
las leyes solo ven \((Ub)_i\bmod p\). Entonces:

* si todos los \(d_i\) son libres de cuadrados, \(d_i\mid m\) equivale a
  \(p\mid m\) para todo \(p\mid d_i\), y las leyes deciden exactamente;
* si \(p^2\mid d_i\), el objetivo \(b=p\,U^{-1}e_i\) satisface todas las
  leyes y no tiene preimagen, porque \((Ub)_i=p\) no es múltiplo de
  \(d_i\).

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

El corpus recorre, en coordenadas de Smith, los objetivos \(c\,e_i\) con
\(1\le c\le6\): \(384\) objetivos, \(41\) leyes y \(23\) discrepancias. Las
tres gráficas con grupo libre de cuadrados —\(C_3\), \(K_{1,3}\) y la
pata— coinciden en todas; las ocho restantes fallan, y fallan exactamente
por la potencia cuadrada. La columna de discrepancias mide, por tanto, la
ceguera del certificado, y su causa es la misma que separaba \(k_p\) de
\(v_p(\tau)\) en la sección 76: las \(v_p(\tau)-k_p\) potencias sobrantes que
ninguna ley ve.

El testigo mínimo está en \(K_4\), con \(d=(1,4,4)\) y leyes
\(\varphi_1=(1,1,0)\), \(\varphi_2=(0,1,1)\) sobre \(\mathbb F_2\):

| Objetivo | Imagen \(Ub\) | ¿\(4\mid\,\)? | \(\varphi_1\cdot b\bmod2\) | \(\varphi_2\cdot b\bmod2\) | ¿Preimagen? |
|---|---|---|---|---|---|
| (0, 2, -2) | (0, 2, 0) | no | 0 | 0 | no |
| (0, 4, -4) | (0, 4, 0) | sí | 0 | 0 | sí |

El objetivo \(b=(0,2,-2)\) y su doble \(2b\) satisfacen las dos leyes, pero
solo el doble tiene preimagen: \(b\) está en la **saturación** p-ádica del
retículo y no en el retículo. Esa es la interpretación exacta de la frontera
de `H_ZK_74`: el certificado modular no distingue \(\tilde L\mathbb Z^{n-1}\)
de su saturación en \(p\), y el cociente entre ambas es la torsión \(p^2\) de
\(K(G)\). Ninguna ley mod \(p\) puede, por construcción, detectar la mitad de
un generador de orden \(p^2\).

## 80. Dualidad planar de Cori–Rossin y componentes desconexas (H_ZK_78)

Para toda gráfica planar conexa \(G\) y su dual planar \(G^*\), el teorema
de Cori–Rossin da \(\mathcal K(G)\cong\mathcal K(G^*)\): no solo el mismo
orden \(\tau\), la misma descomposición en factores invariantes. La versión
débil es la dualidad de Whitney \(T_G(1,1)=T_{G^*}(1,1)\); la fuerte incluye
la estructura completa. La sección 77 la midió en los tres pares platónicos;
aquí se mide fuera de ellos con el dual **trazado**, no declarado: el auditor
recibe un sistema de rotación, recorre los dardos
\((u,v)\mapsto(v,\sigma_v(u))\), exige \(V-E+F=2\) —lo que certifica que la
rotación es un embedding plano— y construye el dual con un vértice por cara y
una arista por arista primal.

| Grafo | \(V\) | \(E\) | \(F\) | \(\tau\) | \(K(G)\) | \(G^*\) | \(K(G^*)\) |
|---|---|---|---|---|---|---|---|
| Prisma 3 | 6 | 9 | 5 | 75 | \(\mathbb Z/5+\mathbb Z/15\) | Bipirámide 3 | \(\mathbb Z/5+\mathbb Z/15\) |
| Prisma 4 (cubo) | 8 | 12 | 6 | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) | Octaedro | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) |
| Prisma 5 | 10 | 15 | 7 | 1805 | \(\mathbb Z/19+\mathbb Z/95\) | Bipirámide 5 | \(\mathbb Z/19+\mathbb Z/95\) |

El prisma de cuatro lados es el cubo: el control interno comprueba que el
dual trazado reproduce el grupo del octaedro que la sección 77 ya había
medido por otra vía, de modo que el trazador se valida contra un resultado
independiente. El dual de un prisma es una bipirámide —dos vértices de grado
\(n\) y \(n\) de grado \(4\)—, y el auditor verifica ese perfil además de la
igualdad de órdenes, grupos y exponentes.

Fuera de la planaridad no hay \(G^*\) gráfica: el dual de matroides deja de
ser gráfico y el grupo crítico no existe como laplaciano. La dualidad de
Whitney sobrevive como igualdad de \(\tau\), y el contraejemplo pata/\(C_9\) de
la sección 77 muestra que el orden no determina el grupo. La comparación
«mismo \(\tau\), distinto grupo» es, por tanto, la única que tiene sentido
fuera de lo planar: el isomorfismo completo es un fenómeno de la dualidad
plana, no una consecuencia del recuento de árboles.

La fórmula de la sección 76 es además aditiva en componentes. Para
\(G=\bigsqcup_r G_r\) el laplaciano es de bloque, \(\operatorname{rango}_p\)
suma y cada componente aporta su calibre:

\[
\dim_{\mathbb F_p}\ker L(G)=c(G)+\sum_{r=1}^{c(G)}k_p(G_r).
\]

No es una hipótesis nueva: es el mismo cálculo aplicado bloque a bloque, y se
publica como corolario medido.

| Unión | \(c\) | \(p=2\) | \(p=3\) | \(p=5\) | Saltos en \(p=2\) |
|---|---|---|---|---|---|
| `K4+C6` | 2 | 5 | 3 | 2 | 2+1 |
| `Cubo+K3` | 2 | 5 | 4 | 2 | 3+0 |
| `Pata+C4` | 2 | 3 | 4 | 2 | 0+1 |

El caso \(p=5\) es el control negativo: ningún grupo de estas uniones tiene
\(5\)-torsión y el núcleo queda exactamente en \(c=2\). El corolario también
advierte qué **no** aporta la fórmula: no detecta componentes con torsión
invisible, solo suma los saltos que cada bloque ya declaraba.

## 81. Forma normal de Smith rectangular del jacobiano R1CS (H_ZK_81)

El jacobiano de un R1CS lineal es una matriz entera de tamaño \(m\times n\)
que no tiene por qué ser cuadrada. La forma normal de Smith admite la
versión rectangular: existen \(U\in\mathrm{GL}_m(\mathbb Z)\) y
\(V\in\mathrm{GL}_n(\mathbb Z)\) con

\[
U J V = \operatorname{diag}(d_1,\dots,d_r,0,\dots,0),
\qquad d_i\mid d_{i+1},
\]

donde \(r\) es el rango entero. El auditor no acepta los factores
declarados: registra \(U\) y \(V\), reconstruye \(UJV\) y exige que sea
exactamente la diagonal. Un R1CS con \(A=B=0\) y \(C=-J\) sobre
\(\mathbb F_{101}\) se usa como fuente del jacobiano, de modo que el álgebra
del retículo queda separada de la evaluación del circuito.

| Régimen | \(m\times n\) | Factores | \(r\) | `dof` | \(K\) | Obstrucción |
|---|---|---|---|---|---|---|
| `subrestringido_puro` | 3×5 | \(1,1,1\) | 3 | 2 | trivial | no |
| `rigido_con_torsion_16` | 3×4 | \(1,4,4\) | 3 | 1 | \(\mathbb Z/4+\mathbb Z/4\) | sí |
| `resonante_mod_3_y_5` | 2×3 | \(1,15\) | 2 | 1 | \(\mathbb Z/15\) | sí |
| `inconsistente_rango` | 3×4 | \(1,1\) | 2 | 2 | trivial | sí |

El rango módulo \(p\) coincide con el rango entero en los cuatro casos: el
campo de evaluación no ve la torsión. La resonancia se mide en los primos
\(2,3,5\) que dividen a algún factor: al reducir módulo \(q\) el rango baja y
aparecen grados de libertad que el entero no tiene. El diagnóstico publica
`dof_continuos`, `primos_resonantes` y `obstruccion_entera` por separado,
sin fundirlos en un único veredicto.

## 82. Quemado de Dhar y dualidad de Tutte (H_ZK_82)

Con un sumidero \(s\) fijo, una configuración estable cumple
\(0\le c(v)\le \deg(v)-1\). El quemado de Dhar enciende \(s\) y quema un
vértice \(v\) cuando sus fichas más los vecinos ya quemados alcanzan
\(\deg(v)\). La configuración es recurrente si el fuego cubre todos los
vértices. El auditor enumera las \(\prod_{v\ne s}\deg(v)\) configuraciones
—sin muestreo— y contrasta el recuento con \(\tau(G)\), calculado de forma
independiente como el producto de los factores del laplaciano reducido.

| Grafo | \(V\) | \(E\) | Estables | Recurrentes | \(\tau\) | \(K(G)\) |
|---|---|---|---|---|---|---|
| Tetraedro | 4 | 6 | 27 | 16 | 16 | \(\mathbb Z/4+\mathbb Z/4\) |
| Cubo | 8 | 12 | 2187 | 384 | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) |
| Octaedro | 6 | 12 | 1024 | 384 | 384 | \(\mathbb Z/2+\mathbb Z/8+\mathbb Z/24\) |
| Prisma 3 | 6 | 9 | 243 | 75 | 75 | \(\mathbb Z/5+\mathbb Z/15\) |

La bipirámide triangular no se quema: interviene como dual planar del prisma
3. La reciprocidad de Tutte \(T_{G^*}(2,1)=T_G(1,2)\) se evalúa con el
polinomio bivariado exacto en tres pares.

| Par | \(T_G(1,2)\) | \(T_{G^*}(2,1)\) | \(\tau(G)\) | \(\tau(G^*)\) |
|---|---|---|---|---|
| Tetraedro / Tetraedro | 38 | 38 | 16 | 16 |
| Cubo / Octaedro | 1083 | 1083 | 384 | 384 |
| Prisma 3 / Bipirámide 3 | 198 | 198 | 75 | 75 |

La igualdad \(T_G(1,1)=\tau(G)\) cierra el círculo: el recuento de Dhar y la
evaluación del polinomio certifican el mismo entero por dos vías
independientes.

## 83. Auditor externo de R1CS con jacobiano entero (H_ZK_83)

`--auditar-r1cs-externo JSON` acepta un documento con la matriz directa
`{"p": ..., "J": [[...]]}` o con la forma completa `p, A, B, C, w`
(`n_pub` opcional, `testigo` como alias de `w`). En el segundo caso
linealiza cada restricción en el testigo,
\((B_i\cdot w)A_i+(A_i\cdot w)B_i-C_i\), centra los residuos en
\((-p/2,p/2]\) y aplica la misma SNF rectangular. El informe incluye
`clasificacion`, `dof_continuos`, `factores_invariantes`,
`primos_resonantes` y un `sha256` canónico.

| Ejemplo | Fuente | \(m\times n\) | Factores | Veredicto | \(\tau\) | Primos |
|---|---|---|---|---|---|---|
| `matriz_directa` | matriz | 2×2 | \(1,15\) | `resonante_torsion` | 15 | \(3,5\) |
| `r1cs_cuadratico` | R1CS | 2×3 | \(1,1\) | `subrestringido` | 1 | — |

El ejemplo cuadrático satisface sus restricciones y su jacobiano coincide
con la linealización manual; el directo exhibe la misma torsión
\(\mathbb Z/15\) que el régimen resonante de la sección 81. La CLI devuelve
`RC 0` con el veredicto y `RC 1` ante un JSON ilegible o una matriz
incompatible.

## 84. Estado progresivo compacto y guardia documental (H_ZK_84)

`ESTADO_PROGRESIVO_ZK.json` no repite el recibo: guarda una cadena de
ocho entradas, una por hipótesis, con índice, título, sección teórica,
clave del recibo y el `sha256` canónico de la entrada anterior. La raíz es
el sello de la última entrada, de modo que alterar o reordenar un eslabón
rompe la cadena. No hay marcas de tiempo, rutas absolutas ni aleatoriedad.

La guardia documental es universal: no depende del contenido de los bloques.
Exige que `README.md` y `TEORIA_CIRCUITOS_FP.md` citen la versión y el esquema
vigentes y todas las leyes del ciclo, y que la teoría conserve una sección por
ley. Si el índice en disco no coincide con el recomputado o falta una cita, la
guardia falla. El índice se reconstruye desde el recibo ya escrito, así que no
introduce una segunda fuente de verdad.

## 85. Tres capas de sonoridad y grados de libertad (H_ZK_85)

El jacobiano de un R1CS decide solo la capa **lineal** de la sonoridad. La
restricción es cuadrática,
\(f_i(w)=(A_i\cdot w)(B_i\cdot w)-C_i\cdot w\), y dos circuitos con el mismo
jacobiano pueden comportarse de forma opuesta al levantarlo. `H_ZK_85`
separa tres capas medibles con enteros exactos:

* **Grados de libertad continuos**, \(\mathrm{dof}_{\mathbb Z}=n-
  \operatorname{rango}(J)\): la dimensión del núcleo entero de \(J\).
* **Torsión**, los factores invariantes \(d_i>1\) y, para el primo \(p\) del
  circuito, \(k_p=\#\{i:p\mid d_i\}\). Una dirección \(v\) del núcleo modular
  \((Jv\equiv0\bmod p)\) es una dirección de torsión emergente.
* **Levantamiento**, \(v\) levanta si \(w+tv\) satisface el circuito para
  todo \(t=1,\dots,p-1\).

La clave es la identidad exacta. Si \(f(w)=0\) y \(Jv\equiv0\bmod p\),
entonces
\[
f_i(w+tv)=t^2\,q_i(v),\qquad q_i(v)=(A_i\cdot v)(B_i\cdot v),
\]
de modo que \(v\) levanta si y solo si \(q(v)=0\). La capa cuadrática no es
una búsqueda genérica: se decide enumerando \(t\).

**Testigo mínimo.** Con \(p=5\), \(n=m=2\), \(w=(1,0)\) y
\(J=\begin{pmatrix}2&1\\1&-2\end{pmatrix}\), la SNF es
\(\operatorname{diag}(1,5)\): \(\mathrm{dof}_{\mathbb Z}=0\), \(k_p=1\) y la
dirección de torsión es \(v=(1,-2)\) con \(Jv\equiv0\). Dos realizaciones
con el **mismo** \(J\) y el mismo `dof` difieren en la capa cuadrática:
\(R_1\) aporta \(p-1=4\) testigos de levantamiento y \(R_2\) ninguno. El
jacobiano y la SNF no distinguen \(R_1\) de \(R_2\); \(q(v)\) sí.

**Falso negativo de mirar solo los ejes.** Con dos bloques de torsión
\(k_p=2\), ningún eje \(e_0\) ni \(e_1\) levanta (\(q(e_0)=q(e_1)\neq0\)), pero
la combinación \(e_0+e_1\) levanta y \(e_0-e_1\) no. El conjunto de
direcciones que levantan es una **unión de subespacios**, no una lista de
ejes: revisar solo \(q(v_i)\) sobre una base produce un falso negativo. El
recibo barre los \(p^2-1\) pares de coeficientes y publica una sola raya.

## 86. Rétículo de interfaz y frontera \(c_i\) contra \(k\) (H_ZK_86)

Al pegar dos bloques R1CS que comparten \(k\) variables públicas y tienen
\(p_i\) privadas, la torsión del sistema pegado \(M\) coincide con la del
apilado de sus proyecciones al cociente por las privadas:
\[
\operatorname{Tors}(M)=\operatorname{Tors}\bigl(\pi(A)\oplus\pi(B)\bigr),
\qquad \pi(X)=U_{[p_i:]}\,X_{\text{púb}},
\]
donde \(U\) es la transformación de filas de la SNF de la parte privada. La
proyección correcta toma las filas \(p_i,\dots,m-1\) de \(U\), no las
últimas \(m-p_i\): confundir ambas da un resultado espurio cuando
\(p_i\neq m/2\).

La frontera es exacta. Con \(c_i=m_i-p_i\), si \(k=1\) o algún \(c_i\ge k\)
el retículo es **libre**; solo puede haber torsión si \(k\ge2\) y ambos
\(c_i<k\). El bloque recorre \(18\) configuraciones \((k,p,m)\) con un
generador congruencial lineal propio y \(24\) muestras cada una: \(432\)
pares, cero discrepancias y cero violaciones de la frontera. La torsión no
es un artefacto del pegado: es la obstrucción que sobrevive al cociente.

## 87. Dualidad planar y ley de unos (H_ZK_87)

Para cada par planar \((G,G^*)\) el laplaciano reducido tiene la **misma
parte de torsión factor a factor**:
\[
\operatorname{Tors}K(G)=\operatorname{Tors}K(G^*).
\]
No es solo igualdad de orden ni de exponente: los factores cíclicos no
triviales coinciden uno a uno. En los tres pares del corpus:
Tetraedro \([1,4,4]\); Cubo \([1,1,1,1,2,8,24]\) frente a Octaedro
\([1,1,2,8,24]\), torsión \([2,8,24]\); Prisma3 \([1,1,1,5,15]\) frente a
Bipirámide3 \([1,1,5,15]\), torsión \([5,15]\).

Si \(u(G)\) cuenta los factores iguales a \(1\) y \(k\) los no triviales, la
identidad de Euler (\(b=b^*=k\)) da la **ley de unos**
\[
u(G)+u(G^*)=E-2k,
\]
donde \(E\) es el número de aristas. Es un corolario, no una hipótesis
independiente: se cumple con \(E=6,12,9\) y \(k=2,3,2\).

## 88. Espectro 2-ádico y exponente del hipercubo (H_ZK_88)

El hipercubo \(Q_d\) tiene \(2^d\) vértices y \(d\,2^{d-1}\) aristas. Su
grupo crítico es
\(K(Q_d)=\mathbb Z^{2^d-1}/\operatorname{im}L'\), el cociente por el
laplaciano reducido. El bloque mide su estructura con aritmética entera, sin
muestreo y sin azar.

**La base que abarata el cálculo.** En la base
\(y_S=\prod_{i\in S}(1-\sigma_i)\), \(S\subseteq\{1,\dots,d\}\), el
laplaciano es triangular superior:

\[
T[S][S]=2|S|,\qquad T[S\cup\{i\}][S]=1\quad(i\notin S).
\]

La matriz es singular de rango \(2^d-1\) y su forma normal de Smith publica
exactamente los \(2^d-1\) factores de \(K(Q_d)\). No hace falta la SNF entera:
para cada primo \(p\) basta la SNF **local** en \(\mathbb Z_{(p)}\), donde el
pivote de valoración mínima es una unidad salvo el factor \(p^v\), los
cocientes se invierten módulo \(p^{64}\) y la aritmética no sale de `int`. Así
el bloque mide \(d\le8\) en segundos, mientras que la SNF entera sobre una
matriz de \(256\times256\) ya es prohibitiva más allá de \(d=5\).

**Las cuatro leyes.**

1. *Tamaño.*
   \(\tau(Q_d)=|K(Q_d)|=2^{2^d-d-1}\prod_{j=1}^{d}j^{\binom{d}{j}}\).
2. *Parte impar.* Para primo impar \(p\),
   \(v_p(\exp K(Q_d))=\lfloor\log_p d\rfloor\); la parte impar del exponente
   es la parte impar de \(\operatorname{lcm}(1,\dots,d)\).
3. *Parte 2-ádica* (Gao–Marx-Kuo–McDonald–Yuen, *Comm. Algebra* 2024,
   Thm 1.4):
   \[
   v_2(\exp K(Q_d))=
   \max\Bigl\{\max_{x<d}\bigl(x+v_2(x)\bigr),\;d-1+v_2(d)\Bigr\}.
   \]
4. *Recuento.* \(K(Q_d)\) tiene \(2^d-1\) factores cíclicos; exactamente
   \(2^{d-1}-1\) son pares y los \(2^{d-1}\) restantes son triviales
   (\(v_2=0\)).

**La ley que se midió y la extrapolación que se refutó.** Una extrapolación
de los valores pequeños de \(v_2\) mantenía el exponente 2-ádico constante en
los tramos donde la fórmula solo crece al cambiar de potencia de dos, y
arrastraba la parte impar \(315\) hasta \(d=11,12\). Ambas cosas son falsas:
la parte impar de \(d=11,12\) es \(3465=3^2\cdot5\cdot7\cdot11\), la de
\(\operatorname{lcm}(1,\dots,11)\), y la fórmula del anillo de grupo da
\(v_2=11\) en \(d=11\) y \(v_2=13\) en \(d=12\). La fórmula no es un ajuste:
es un teorema y coincide con todos los espectros medidos, incluido \(d=11\).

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

El recibo mide el exponente completo hasta \(d=7\), el espectro 2-ádico
hasta \(d=8\) y contrasta con la SNF entera del laplaciano reducido hasta
\(d=5\). Las filas \(d=9\) a \(d=12\) se publican como predicción marcada
`medido: false`: la fórmula se evalúa en tiempo despreciable y el verificador
no necesita repetir una SNF de \(2048\times2048\). Fuera del recibo, \(d=9\),
\(d=10\) y \(d=11\) también se midieron y coinciden con la fórmula; en
\(d=11\) el espectro tiene \(2047\) factores y \(64\) de ellos alcanzan
\(v_2=11\).

**Una frontera.** La igualdad \(\exp K(G)=|\operatorname{Rot}(G)|\) que se
mide en los cuatro platónicos no símplice de la sección 78 no se extrapola:
el hipercubo es una familia nueva y su exponente lo fija la ley del anillo de
grupo, no el grupo de rotaciones.

## 89. Solucionador exacto del cono isótropo (H_ZK_89)

La capa cuadrática de `H_ZK_85` decide el levantamiento de una dirección
\(v\) del núcleo modular con la forma
\(q_i(v)=(A_i\cdot v)(B_i\cdot v)\). Cuando el núcleo de \(J\) módulo \(p\)
tiene dimensión \(k_p=2\), las direcciones son la recta proyectiva
\(\mathbb P^1(\mathbb F_p)\), con \(p+1\) rayas: enumerarlas es imposible
para un primo grande. `H_ZK_89` sustituye la enumeración por álgebra de
polinomios sobre \(\mathbb F_p\).

**La reducción al mcd.** Se elige una base \(v_1,v_2\) del plano de torsión.
La carta afín \(v(t)=v_2+t\,v_1\) recorre todas las rayas salvo la del
infinito \(v_1\), y en ella cada forma se vuelve un polinomio de grado
\(\le2\):
\[
Q_i(t)=q_i(v_2+t\,v_1)
      =(a_{i0}+t\,a_{i1})(b_{i0}+t\,b_{i1}),
\]
donde \(a_{i0}=A_i\cdot v_2\), \(a_{i1}=A_i\cdot v_1\) y análogamente
\(b_{i0},b_{i1}\). Entonces
\[
v(t)\ \text{levanta}\iff Q_i(t)=0\ \ \forall i
\iff g(t):=\gcd_i Q_i(t)=0.
\]
El punto del infinito levanta si \(q(v_1)=0\). El solucionador distingue
cuatro comportamientos sin recorrer el campo:

* \(g\) nulo (todas las \(Q_i\) son idénticamente nulas): levanta **todo** el
  plano, \(p+1\) rayas;
* \(\deg g=0\) con \(g\neq0\): no levanta ninguna raya afín; el infinito se
  decide aparte;
* \(\deg g=1\): una raíz afín;
* \(\deg g=2\): dos raíces, calculadas con la fórmula general y una raíz
  cuadrada modular por **Tonelli–Shanks**, que funciona también con primos
  grandes.

La estructura producto \(q_i=\ell_i m_i\) garantiza que el mcd se parte en
factores lineales, pero el procedimiento no lo supone: acepta cualquier
\(g\) de grado \(\le2\). El bloque publica cuatro testigos.

| Testigo | \(p\) | \(\gcd_i Q_i\) | \(\deg\) | Raíces afines | Infinito | Rayas que levantan |
|---|---|---|---|---|---|---|
| primo grande | \(2^{127}-1\) | \(t-1\) | 1 | \(1\) | no | \(1\) |
| sin levantamiento | \(5\) | \(1\) | 0 | — | no | \(0\) de \(6\) |
| plano isótropo | \(5\) | \(0\) | \(-1\) | todo | sí | \(6\) de \(6\) |
| cuadrática | \(5\) | \(t^2+2t+2\) | 2 | \(1,2\) | no | \(2\) de \(6\) |

En el primo grande \(A=((1,-1),(1,-1))\), \(B=((1,2),(1,3))\) y la
identidad como base: las dos restricciones comparten el factor \(t-1\), de
modo que \(g=t-1\) y la única raya que levanta es \(t=1\). El contraste con
la enumeración se hace en \(p=5\): \(6=p+1\) rayas, \(0\) y \(2\)
levantamientos, exactamente los que predice el mcd.

**Chevalley–Warning: suficiente, no necesaria.** Si hay \(m_{\text{act}}\)
formas **no nulas e independientes** en \(k_p\) variables y
\(2\,m_{\text{act}}<k_p\), Chevalley–Warning garantiza un cero común no
trivial. La condición no es necesaria: con una sola forma
\(q(x,y)=xy\) en \(k_p=2\) variables, \(2\cdot1<2\) es falso y sin embargo
\((0,1)\) es un cero. El bloque publica los dos lados: con \(k_p=3\) una
forma no nula da la dirección \((0,0,1)\); con \(k_p=2\) la misma forma
anisótropa en apariencia también tiene cero. Además, la condición solo
cuenta formas no nulas: las idénticamente nulas no consumen presupuesto.

## 90. Holonomía de ciclos de gadgets y torsión cíclica (H_ZK_90)

Un *gadget* de torsión puede realizarse con una variable privada \(x_t\) y
dos restricciones que imponen la relación entera primitiva
\(\alpha_t x_t+\beta_t x_{t+1}=0\). Al pegar \(N\) bloques en ciclo se
obtiene la matriz de incidencia ponderada de \(C_N\):
\[
M[t][t]=\alpha_t,\qquad M[t][t+1]=\beta_t
\quad(\text{índices módulo }N).
\]
En el desarrollo del determinante por permutaciones, una permutación solo
sobrevive si en cada fila elige la diagonal o el avance; como el avance
recorre todo el ciclo, las únicas dos permutaciones con soporte son «todas
quedan» y «todas avanzan». De ahí la forma cerrada, válida para todo \(N\):
\[
\det M=\prod_{t}\alpha_t-(-1)^N\prod_{t}\beta_t.
\]

El determinante mide el **monodromio**: el sistema homogéneo tiene solución
no nula exactamente cuando \(\prod\alpha=(-1)^N\prod\beta\). Con
\(\alpha=(1,1,1)\) y \(\beta=(1,1,1)\) el determinante es \(2\) y la SNF es
\([1,1,2]\); con \(\beta=(-1,-1,-1)\) el determinante es \(0\), la SNF baja
a \([1,1]\) y el ciclo se cierra con holonomía trivial.

**La tentación y su límite.** Es tentador leer el determinante como la SNF
completa, \(\operatorname{diag}(1,\dots,1,|\det|)\). Eso vale para \(N=3\),
no para \(N\ge4\). Con \(N=3\) y cada bloque primitivo
(\(\gcd(\alpha_t,\beta_t)=1\)), los menores \(1\times1\) ya dan
\(\Delta_1=1\); para \(\Delta_2\) basta el palomar: si un primo dividiera los
tres productos consecutivos \(\alpha_t\alpha_{t+1}\) y también los tres
\(\beta_t\beta_{t+1}\), tendría que marcar al menos dos índices en el
conjunto de las \(\alpha\) y dos en el de las \(\beta\), imposible con solo
tres índices. Luego \(\Delta_1=\Delta_2=1\) y
\[
\operatorname{SNF}(M)=[1,1,|\det|]\quad(\det\neq0),
\qquad [1,1]\quad(\det=0).
\]
El barrido exhaustivo de los \(4096\) sextetos primitivos sobre
\(\{-2,-1,0,1,2\}\) confirma los \(4096\) casos canónicos, sin excepciones.

**El contraejemplo de \(N=4\).** Para \(N=4\) el palomar deja de morder.
Con
\[
\alpha=(-1,-3,-1,-3),\qquad \beta=(3,1,-3,1),
\]
la fórmula da \(\det M=18\), pero la SNF exacta es
\[
\operatorname{SNF}(M)=[1,1,3,6],\qquad 3\cdot6=18.
\]
El determinante sigue siendo correcto; lo que falla es la lectura
\([1,1,1,18]\). La torsión fina vive en \(\Delta_3=3\), no en el último
factor. Un muestreo determinista de \(240\) ciclos primitivos de \(N=4\)
encuentra \(233\) canónicos y \(7\) no canónicos; el primero es
\(\alpha=(2,3,2,3)\), \(\beta=(-3,-2,-3,-2)\), con \(\det=0\) y
\(\operatorname{SNF}=[1,1,6]\), donde la lectura ingenua predeciría
\([1,1,1]\).

**Conclusión y frontera.** El determinante \(\prod\alpha-(-1)^N\prod\beta\)
es universal; la SNF cíclica \([1^{N-1},|\det|]\) solo es un teorema para
\(N=3\). Para \(N\ge4\) la torsión del ciclo es más fina que su determinante
y hay que calcularla. El bloque publica el teorema \(N=3\), el contraejemplo
exacto \(N=4\) y el barrido que separa ambos regímenes.

## 91. Dualidad de matroides regulares no planares (H_ZK_91)

La dualidad planar de `H_ZK_87` usa que el dual de Whitney de un grafo plano
vuelve a ser un grafo. Si \(G\) no es planar, \(M^*(G)\) ya no es gráfico,
pero sigue siendo un **matroide regular** y admite una representación
entera. `H_ZK_91` construye esa representación y mide su torsión.

**La representación dual sin planaridad.** Sea \(A\) la matriz de incidencia
reducida de \(G\), de tamaño \((n-1)\times E\). Se calcula la SNF
\(UAV=D\) y se toman las últimas \(E-\operatorname{rango}(A)\) columnas de
\(V\): son una base entera \(B\) de \(\ker(A)\), y sus filas son el espacio
de ciclos. Por construcción \(AB^T=0\), de modo que \(B\) representa el
matroide dual. La torsión se lee en las formas de Gram:

* \(AA^T\) es el laplaciano reducido; su SNF da el grupo crítico de \(G\),
  y el producto de sus factores no nulos es \(\tau(G)\);
* \(BB^T\) es la forma de Gram del retículo dual; su SNF da el grupo crítico
  de \(M^*(G)\).

**Los dos casos no planares.** La no planaridad no se postula: se certifica
con la cota de Euler. Un grafo simple planar con \(n\ge3\) cumple
\(E\le3n-6\); si además es bipartito, \(E\le2n-4\). Para \(K_5\),
\(10>3\cdot5-6=9\); para \(K_{3,3}\), \(9>2\cdot6-4=8\). Ambos violan su
cota y quedan certificados como no planares por un teorema, no por una
búsqueda.

| Grafo | \(E\) | SNF de \(AA^T\) | SNF de \(BB^T\) | Torsión común | \(\tau\) |
|---|---|---|---|---|---|
| \(K_5\) | 10 | \([1,5,5,5]\) | \([1,1,1,5,5,5]\) | \([5,5,5]\) | 125 |
| \(K_{3,3}\) | 9 | \([1,1,3,3,9]\) | \([1,3,3,9]\) | \([3,3,9]\) | 81 |
| \(K_4\) | 6 | \([1,4,4]\) | \([1,4,4]\) | \([4,4]\) | 16 |
| \(K_6\) | 15 | \([1,6,6,6,6]\) | \([1,1,1,1,1,1,6,6,6,6]\) | \([6,6,6,6]\) | 1296 |
| \(K_{3,4}\) | 12 | \([1,1,1,3,12,12]\) | \([1,1,1,3,12,12]\) | \([3,12,12]\) | 432 |
| \(Q_3\) | 12 | \([1,1,1,1,2,8,24]\) | \([1,1,2,8,24]\) | \([2,8,24]\) | 384 |

La torsión coincide **factor a factor** en los dos lados, también fuera del
caso planar. En \(K_5\) el dual no es un grafo, pero su grupo crítico sigue
siendo \(\mathbb Z/5\oplus\mathbb Z/5\oplus\mathbb Z/5\); en \(K_{3,3}\),
\(\mathbb Z/3\oplus\mathbb Z/3\oplus\mathbb Z/9\).

**La ley de unos y la involución.** Si \(u_1,u_2\) cuentan los factores
unitarios de las dos SNF y \(k\) los no triviales de cada una (iguales por
dualidad), entonces
\[
u_1+u_2=E-2k.
\]
La identidad se cumple en todo el corpus: \(K_5\) da \(1+3=10-2\cdot3\),
\(K_{3,3}\) da \(2+1=9-2\cdot3\). Además, tomar el núcleo de \(B\) devuelve
una representación de \(M(G)\): la involución \(M^{**}=M\) se comprueba
sobre la torsión. El bloque recorre once grafos, incluidos los cuatro no
planares \(K_5,K_6,K_{3,3},K_{3,4}\), y \(160\) grafos conexos aleatorios
generados por un congruencial lineal; en todos se verifica la igualdad de
torsión, la igualdad de determinantes, la ley de unos y la involución, con
cero fallos.

## 92. Intersección de cónicas y cono isótropo en \(k_p=3\) (H_ZK_92)

La capa cuadrática de `H_ZK_85` se resolvió en `H_ZK_89` para dimensión
\(k_p=2\): las direcciones del plano de torsión son la recta proyectiva
\(\mathbb P^1(\mathbb F_p)\), con \(p+1\) rayas, y el levantamiento se decide
con un mcd de polinomios de grado \(\le2\). Con \(k_p=3\) las direcciones son
el **plano proyectivo** \(\mathbb P^2(\mathbb F_p)\), con
\(p^2+p+1\) rayas: \(10303\) para \(p=101\). Enumerarlas deja de ser una
opción y hace falta un solucionador algebraico.

**La lectura geométrica.** Cada par \((A_i,B_i)\) define la cónica
degenerada
\[
q_i(v)=(A_i\cdot v)(B_i\cdot v),
\]
que es la unión de las dos rectas proyectivas \(A_i\cdot v=0\) y
\(B_i\cdot v=0\). Levantar una dirección \(v\) es pedir
\(q_i(v)=0\) para todo \(i\), es decir, intersecar esas uniones de rectas.
El solucionador recorre el árbol de decisiones «anular \(A_i\) o anular
\(B_i\)» y poda con álgebra lineal exacta sobre \(\mathbb F_p\): cada rama
añade una ecuación lineal y el subespacio restante se recalcula por
reducción de Gauss. Como solo hay tres variables, dos ecuaciones
independientes ya dejan una recta y la comprobación final es directa. Los
subespacios se deduplican por su base normalizada, de modo que ramas
distintas que llegan al mismo subespacio se visitan una sola vez.

**El testigo de tres pares.** Sobre \(\mathbb F_{101}\) el bloque publica tres
pares sin ninguna dirección común. Los dos primeros se cortan en exactamente
cuatro rayas,
\[
(1,0,1),\quad (1,1,51),\quad (1,6,56),\quad (1,68,85),
\]
y el tercer par anula las cuatro: los valores \(42,22,30,63\) son todos no
nulos. Quitar cualquiera de los tres pares devuelve solución
—\((46,41,1)\), \((19,61,1)\) y \((92,47,1)\)—, así que la obstrucción es
genuinamente tridimensional y no un fallo de dos pares. En particular, los
tres cortes coordenados del testigo tampoco levantan: la obstrucción no se
localiza en un plano coordenado.

**La resultante de Sylvester.** Para los dos primeros pares se elimina \(z\)
por interpolación módulo \(p\): se evalúa el sistema en \(t=0,\dots,4\) y se
reconstruye el polinomio \(R(t)\) de grado \(\le4\) cuyas raíces en
\(\mathbb F_p\) son las intersecciones finitas. En el testigo
\[
R(t)=84t^3+79t^2+60t+80
\]
tiene grado \(3\) y raíces \(1,17,52\). En vez de factorizar se calcula
\(\gcd(R,t^p-t)\), que aquí vuelve a dar grado \(3\): las tres raíces son
racionales y el cuarto punto, \((1,0,1)\), es el punto del infinito. La
resultante certifica así que no hay intersecciones ocultas en una extensión
de \(\mathbb F_p\).

**Diagonalización ternaria y Tonelli–Shanks.** La cónica del primer par se
diagonaliza por congruencia \(T^{\mathsf T}MT\) con una transformación
unimodular triangular: la matriz
\[
M=\begin{pmatrix}4&46&2\\46&2&3\\2&3&93\end{pmatrix}
\]
baja a \(\operatorname{diag}(4,79,0)\). El rango es \(2\), la coordenada
diagonal nula entrega el vector isótropo \((0,0,1)\) y su imagen
\((88,45,1)\) anula la forma. La forma no degenerada
\(x^2+y^2-z^2\) sobre \(\mathbb F_{101}\) se resuelve con Tonelli–Shanks:
como \(10^2+1=101\), la raíz de \(-1\) es \(91\), y \((91,1,0)\) es una
dirección isótropa verificada.

**El contraste con la enumeración.** Sobre \(\mathbb F_5\) y
\(\mathbb F_7\), donde \(\mathbb P^2\) tiene \(31\) y \(57\) rayas, el
bloque enumera el plano entero y lo compara con el solucionador: dos casos
sin dirección común (\(0\) rayas en ambos primos) y dos con dirección común
(\(2\) rayas en \(\mathbb F_5\), \(1\) en \(\mathbb F_7\)) coinciden
exactamente. El primo grande queda reservado para el álgebra, que nunca
recorre \(\mathbb F_{101}^3\).

## 93. Torsión global de redes de gadgets (H_ZK_93)

`H_ZK_90` midió la torsión de un único gadget como el orden del grupo
finito que define su matriz de ciclo. Al apilar gadgets en una red aparecen
ciclos que no viven en un solo gadget, y la pregunta natural es si la
torsión global se obtiene multiplicando —o tomando el mcd de— las
holonomías de los ciclos fundamentales de un árbol de expansión. La
respuesta es **no**, y este bloque documenta el fallo con dos mecanismos
independientes al tiempo que aísla la igualdad que sí es cierta.

**La ley correcta.** Sea \(M\) la matriz de incidencia \(E\times V\) de la
red, con una fila por arista \((u,v,a,b)\) que suma \(a\) en \(u\) y \(b\)
en \(v\). Si la red es conexa, \(M\) tiene rango columna completo \(V\). La
torsión global es el producto de los invariantes de Smith mayores que
\(1\), y el **teorema de los menores** dice que ese producto coincide con el
mcd de los **menores maximales**, los determinantes \(V\times V\) de todas
las elecciones de \(V\) aristas. Llamando \(\Delta_{\mathrm{red}}\) a ese
mcd, la ley
\[
\Delta_{\mathrm{red}}=\text{orden de torsión}
\]
es exacta y se comprueba en todas las redes del bloque.

**Primer falsador: el árbol importa.** En la red `CE_FUNDAMENTALES` la
torsión es \(2\), pero el árbol de expansión por omisión produce holonomías
\(4\) y \(4\), cuyo mcd es \(4\). El mcd fundamental **divide** a
\(\Delta_{\mathrm{red}}\) pero puede ser estrictamente mayor, y para otra
elección de árbol —las aristas \(0,1,4\)— baja a \(4,2\), con mcd \(2\). Es
decir, ni siquiera es un invariante de la red: depende del árbol.

**Segundo falsador: una rama coprima colapsa la torsión.** El par
\(\Theta(6)\) / \(\Theta(6,5)\) da el mismo efecto con un argumento
aritmético limpio. El primero tiene menores maximales \(6\) y \(12\), SNF
\([1,6]\) y torsión \(6\). Añadir una rama de holonomía \(5\), coprima con
\(6\), deja los menores \(6\) y \(12\) **intactos** —los nuevos menores son
\(1,5,6,7,12\), que siguen teniendo mcd \(1\)— pero la forma de Smith
colapsa a \([1,1]\): la torsión pasa a ser \(1\). Multiplicar las
holonomías (\(6\cdot12\cdot5=360\)) o quedarse con la primera (\(6\))
predice cualquier cosa menos \(1\).

**Conclusión operativa.** La torsión global no es un producto de holonomías
locales: es el mcd de los menores maximales, y ese mcd solo puede calcularse
mirando todas las elecciones de \(V\) aristas, no un árbol. El bloque
publica la ley, los dos falsadores, el árbol alterno que recupera
\(\Delta_{\mathrm{red}}\) y el contraste de las dos formas de Smith.

## 94. Obstrucción de paridad y autodualidad de matroides (H_ZK_94)

El matroide dual \(M^*\) de un matroide regular se obtiene de su
representación: si \(A\) representa a \(M\) sobre un cuerpo, el núcleo entero
\(B\) de \(A\) representa a \(M^*\) y su grupo crítico \(K(M^*)\) es el
cociente definido por \(BB^{\mathsf T}\). `H_ZK_91` comparó ya los dos
matroides de varios grafos; este bloque aísla **cuándo un matroide regular
puede ser isomorfo a su dual**.

**La obstrucción de paridad.** Para cualquier matroide,
\(r(M)+r(M^*)=|E|\). Si \(M\) es autodual entonces \(r(M)=r(M^*)\) y por
tanto
\[
|E|=2\,r(M):
\]
el número de elementos debe ser **par**. La obstrucción es necesaria pero no
suficiente. \(K_{3,3}\) tiene \(|E|=9\) impar y queda excluido; \(K_{2,3}\)
tiene \(|E|=6\) pero \(r=4\neq2=r^*\), así que tampoco puede serlo; \(K_5\)
tiene \(|E|=10\) par y sin embargo **no** es autodual.

**La dualidad de Tutte.** El polinomio de Tutte del dual intercambia las
variables,
\[
T_{M^*}(x,y)=T_M(y,x),
\]
y en particular \(T_{M^*}(2,1)=T_M(1,2)\). Para \(K_5\) eso da \(291\) frente
a \(728\), y para \(K_{3,3}\) \(328\) frente a \(205\): como un isomorfismo
forzaría \(T_M(x,y)=T_M(y,x)\), ambos quedan descartados. La misma prueba
descarta \(K_{2,3}\) (\(54\) frente a \(19\)), mientras que \(K_4\) y la rueda
\(W_4\) tienen Tutte simétrico (\(38\) y \(134\)) y sobreviven al filtro.

**El grupo crítico no decide.** \(K(M)\) y \(K(M^*)\) resultan isomorfos
como grupos finitos en **todos** los casos, incluidos los no autoduales: por
ejemplo \(K_5\) da \(\mathbb Z/5\oplus\mathbb Z/5\oplus\mathbb Z/5\) en los
dos lados. Es un invariante del par, no una prueba de autodualidad; usarlo
como criterio daría falsos positivos.

**La parte positiva.** La autodualidad se certifica con permutaciones
explícitas de las aristas: \(K_4\) con \((0,1,3,2,4,5)\) y la rueda \(W_4\)
con \((4,5,6,7,3,0,1,2)\). De cada permutación se comprueba que induce un
isomorfismo \(M\to M^*\) verificando la igualdad de rangos en **todos** los
subconjuntos de aristas, no solo en los de tamaño fijo. El bloque cruza así
cinco grafos —\(K_4,K_5,K_{3,3},W_4,K_{2,3}\)— con las tres leyes: suma de
rangos, dualidad de Tutte y grupo crítico.

## 95. Recuento proyectivo exacto del cono cuadrático (H_ZK_95)

`H_ZK_92` decidió la **existencia** de una dirección común en
\(\mathbb P^2(\mathbb F_p)\) por un árbol de decisiones con resultante. Este
bloque da el paso siguiente: contar **cuántas** direcciones levantan, sin
enumerar el campo y sin depender del tamaño de \(p\).

**Descomposición en subespacios.** Cada \(q_i\) factoriza,
\(q_i(v)=(A_i\cdot v)(B_i\cdot v)\), de modo que su conjunto de ceros es
\(Z(q_i)=\ker A_i\cup\ker B_i\). Por tanto
\[
Z=\bigcup_{\sigma\in\{A,B\}^m}\ \bigcap_{i=1}^{m}\ker\,\ell_i^{\sigma_i},
\]
una unión finita de subespacios proyectivos. Cada intersección se calcula por
rango exacto sobre \(\mathbb F_p\), y el cardinal de la unión sale por
**inclusión–exclusión**, contando los puntos de un subespacio de dimensión
\(d\) con
\[
[d]_p=\frac{p^d-1}{p-1},\qquad [0]_p=0.
\]
El coste es \(O(2^D)\) con \(D\le 2^m\) subespacios distintos, independiente de
\(p\). El bloque publica además el anidamiento de las componentes y la
coincidencia con la enumeración directa cuando el campo es pequeño.

**Las leyes exactas.** Con \(m=1\):

* si \(A\) y \(B\) son linealmente independientes, \(Z\) es la unión de dos
  rectas distintas que se cortan en un punto, \(|Z|=2p+1\);
* si \(A\) y \(B\) son proporcionales, las dos rectas coinciden,
  \(|Z|=p+1\);
* si la forma es idénticamente nula, \(Z=\mathbb P^2\),
  \(|Z|=p^2+p+1\);
* si todas las formas son nulas, \(Z=\mathbb P^2\);

y con \(m=3\) hay configuraciones de tres planos sin ninguna raya común
(\(|Z|=0\)). Para el primo de Mersenne \(p=2^{127}-1\), una recta más un punto
aislado suman \(p+2=2^{127}+1\), un entero que se escribe sin enumerar
\(\mathbb F_p\); en \(p=5\) el mismo caso da \(7\). El ejemplo sin punto sobre
\(\mathbb F_7\) da \(0\), una forma independiente da \(2p+1=11\), una forma
proporcional da \(p+1=6\), el plano totalmente nulo da \(p^2+p+1=31\) y tres
planos concretos dan \(0\).

**Barrido y Chevalley–Warning.** Un barrido determinista de \(540\) casos
(\(3\) primos \(\times\) \(3\) tamaños \(\times\) \(60\) muestras) coincide con
la fuerza bruta en los \(540\), con cero fallos; un control de \(120\) casos con
\(m=1\) siempre encuentra raya. La condición de Chevalley–Warning
\(2m<k_p\) es **suficiente** para formas no nulas e independientes, pero no
necesaria: el bloque publica los dos lados de esa frontera.

## 96. Factorización de menores y frontera de \(\Delta_{\text{ciclo}}\) (H_ZK_96)

`H_ZK_93` estableció que la torsión global de una red de gadgets es el mcd de
los menores maximales, y refutó las holonomías fundamentales con
contraejemplos. Este bloque afina el diagnóstico: explica **por qué** falla el
atajo de árbol y aísla el régimen en el que sí funciona.

**La factorización del menor.** Fijado un árbol de expansión \(T\) y una
cuerda \(c\notin T\), el ciclo fundamental \(T\cup\{c\}\) define un menor
\(V\times V\). Su determinante factoriza exactamente:
\[
\bigl|\det M[T\cup\{c\}]\bigr|
=\bigl|\text{peso colgante}(T,c)\bigr|\cdot
 \bigl|\text{defecto del ciclo}(T,c)\bigr|,
\]
donde el peso colgante es el producto de los pesos de las aristas del árbol que
cuelgan del ciclo. La \(\Delta_{\text{ciclo}}\) ingenua ignora ese factor, de modo
que puede ser un divisor propio de la torsión. La identidad se comprueba en
todos los pares \((T,c)\) del corpus, exacta salvo signo.

**El régimen unicyclico.** Si \(E=V\) no hay aristas colgantes y la identidad
se reduce a \(\Delta_{\text{ciclo}}=\tau(G)\). El corpus lo confirma: el
`figura8` con \(\tau=2\), el \(\theta\) con \(\tau=18\), \(K_4\) con \(\tau=1\),
\(C_3\) con \(\tau=13\), \(C_4\) con \(\tau=35\) y \(C_5\) con \(\tau=2311\)
tienen \(\Delta_{\text{ciclo}}\) igual a la torsión.

**El contraejemplo mínimo y su independencia del árbol.** En el `figura8`, con
\[
\alpha=(-1,3,-1,1,2,3),\qquad \beta=(-1,3,3,2,-1,3),
\]
la SNF es \([1,1,1,1,12]\), la torsión es \(12\) y los menores maximales no
nulos son \(3\) de \(6\), con mcd \(12\). Sin embargo \(\Delta_{\text{ciclo}}=6\)
para **los nueve** árboles de expansión: el valor \(6\) es independiente del
árbol y aun así distinto de la torsión. Esto es más fuerte que el fallo de
`H_ZK_93`, donde el mcd fundamental dependía del árbol.

**El barrido.** Un barrido determinista de \(480\) redes encuentra \(104\)
coincidencias y \(376\) fallos; \(301\) de los fallos son dependientes del
árbol. El primer fallo publicado es el `figura8` con \(\tau=6\) y
\(\Delta_{\text{ciclo}}=3\). La conclusión es que \(\Delta_{\text{ciclo}}\) no es
ni el invariante correcto ni una cantidad bien definida sin fijar el árbol; la
torsión de Smith y el mcd de todos los menores maximales sí lo son.

**Corrección de rango: \(\tau=D_r\).** El barrido anterior mide la
\(\Delta_{\text{ciclo}}\) ingenua; uno complementario de \(720\) redes
deterministas sobre las seis redes canónicas fija el régimen correcto. La
torsión es el mcd de los menores maximales de tamaño \(r\), con \(r=V\) en las
redes no planas y \(r=V-1\) en las \(40\) planas (de esas, \(19\) son el
\(C_3\), \(10\) el \(C_4\), \(10\) el \(C_5\) y \(1\) el \(\theta\)). Se obtiene
\(\tau=D_r\) en \(720/720\), la equivalencia «rango \(M=V-1\) \(\iff\) toda
holonomía dirigida de ciclo vale \(1\)» en \(720/720\), y la regla colgante
\(\tau=\operatorname{mcd}\{|w_{\text{colgante}}|\cdot|\text{defecto}|\}\) en
\(680/680\) de las no planas. El \(C_3\) plano, con \(D_V=0\), \(D_r=1\) y
\(\tau=1\), muestra que el tamaño del menor no puede fijarse en \(V\) sin
separar el caso plano.

**Lo que no se sigue.** \(\tau=D_r\) es el teorema de Smith aplicado a la
matriz de gadgets, no un hallazgo empírico: el \(720/720\) es una comprobación
de consistencia. Y el factor colgante entra por `mcd`, nunca por producto: la
identidad multiplicativa \(\tau=\tau_{\text{núcleo}}\prod_{e}w_e\) es falsa. El
camino \(0-1-2\) con \(\alpha=(1,2)\) y \(\beta=(1,1)\) tiene
\(M=\begin{pmatrix}1&1&0\\0&1&2\end{pmatrix}\), \(\Delta_2=\operatorname{mcd}(1,2,2)=1\)
y producto de pesos de hoja \(2\). El detalle, junto con el experimento de
colisiones que muestra el límite del camino simbólico de `decidir`, está en
`docs/publicaciones/2026-12-09_fronteras_exactas.md`.

## 97. Matroide ortogonal explícito y determinante apilada (H_ZK_97)

`H_ZK_91` certificó la dualidad de matroides regulares no planares con una base
entera del núcleo obtenida de la forma normal de Smith. Esa base es correcta
pero opaca: depende de la SNF y no expone la estructura combinatoria del dual.
Este bloque construye un \(A^*\) **explícito**, la matriz de ciclos
fundamentales, y publica una ley determinantal más fuerte.

**Construcción de \(B\).** Se elige un árbol de expansión \(T\) de \(G\)
(determinista, por búsqueda en anchura con vecinos ordenados). Por cada cuerda
\(c\notin T\) se recorre el camino en \(T\) de un extremo al otro y se cierra
con la cuerda; la fila resultante tiene \(+1\) o \(-1\) en las aristas del
camino según su orientación y \(-1\) en la cuerda. Con \(A\) la incidencia
reducida \((V-1)\times E\) y \(B\) la matriz de ciclos
\((E-V+1)\times E\), el bloque certifica sin suponer planaridad:

* \(AB^T=0\): las filas de \(B\) son el espacio de ciclos;
* \(B\) es **totalmente unimodular**: todos sus menores son \(-1,0\) o \(1\),
  comprobados de forma exhaustiva con un presupuesto por rango;
* la **determinante apilada**:
  \[
  \bigl|\det[A;B]\bigr|=\tau(G),
  \]
  el número de árboles de expansión;
* el contenido real: \(\operatorname{snf}(AA^T)\) y \(\operatorname{snf}(BB^T)\)
  **comparten la parte no trivial**, es decir, los grupos críticos de \(G\) y
  de su dual coinciden factor a factor. La contabilidad de factores unitarios
  \(u_A+u_B=E-2k\) no es una ley independiente: por rango–nulidad
  \(u_A+u_B=E\), de modo que el término \(-2k\) es exactamente la afirmación de
  que ambos lados tienen los mismos \(k\) factores no triviales. Se publica
  como comprobación, no como hallazgo aparte.

**El corpus.** Se reutilizan los once grafos de `H_ZK_91`. Los cuatro no
planares quedan certificados por la cota de Euler y sus determinantes apilados
son
\[
\tau(K_5)=125,\quad \tau(K_6)=1296,\quad
\tau(K_{3,3})=81,\quad \tau(K_{3,4})=432,
\]
y los controles planares dan \(\tau(K_4)=16\), \(\tau(C_3)=3\), \(\tau(C_4)=4\),
\(\tau(C_5)=5\), \(\tau(W_4)=45\), \(\tau(Q_3)=384\) y \(\tau(\theta)=12\).
La matriz \(B\) resulta totalmente unimodular en todos: los recuentos de
menores revisados van de \(3\) en \(C_3\) a \(59475\) en \(K_6\), donde la
comprobación es completa hasta rango \(3\). Los grupos críticos coinciden
factor a factor en los dos lados y la ley de unos se cumple en todo el corpus.
Un muestreo determinista de \(120\) grafos conexos cierra con cero fallos.

## 98. Restricción cristalográfica y el 5 en \(\mathbb Z[\varphi]\) (H_ZK_98)

Un grupo finito de simetrías de \(\mathbb Z^d\) es, por definición, un
subgrupo finito de \(\mathrm{GL}(d,\mathbb Z)\). Este bloque certifica su
aritmética sin apelar a la clasificación geométrica: si \(M\in
\mathrm{GL}(d,\mathbb Z)\) tiene orden finito \(n\), su polinomio
característico \(\chi_M\) es mónico, entero y anula a \(M\), luego
\(\Phi_n\mid\chi_M\). Como \(\deg\Phi_n=\phi(n)\) y
\(\deg\chi_M=d\), se obtiene la **cota de Euler**

\[
\phi(n)\le d .
\]

La finitud no es una hipótesis decorativa: una matriz de \(\mathrm{GL}(d,
\mathbb Z)\) de orden finito es diagonalizable sobre \(\mathbb C\) y todas
sus raíces son raíces de la unidad. La cota es, por tanto, necesaria y
suficiente para descartar órdenes.

**La tabla.** Para cada \(d=1,\dots,8\) se enumeran los \(n\le 30\) con
\(\phi(n)\le d\) y se construye la matriz compañera de \(\Phi_n\), que es
entera y tiene orden exacto \(n\) (comprobado elevando potencias hasta la
identidad, sin ambigüedad de tolerancia). El resultado es

\[
\begin{aligned}
d=1 &: \{1,2\},\\
d=2,3 &: \{1,2,3,4,6\},\\
d=4,5 &: \{1,2,3,4,5,6,8,10,12\},\\
d=6,7 &: \{1,2,3,4,5,6,7,8,9,10,12,14,18\},\\
d=8 &: \{1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,24,30\}.
\end{aligned}
\]

El plano Euclidiano admite exactamente los órdenes cristalográficos
\(\{1,2,3,4,6\}\); el espacio admite los mismos, porque \(\phi(5)=4>3\).
En \(d=5\) no aparece ningún orden nuevo: \(\phi(n)=5\) no tiene solución,
de modo que la tabla de \(d=5\) coincide con la de \(d=4\).

**El falsador.** El orden \(5\) es el contraejemplo mínimo a la intuición
“lo que cabe en el plano cabe en dimensión pequeña”. \(\Phi_5=x^4+x^3+
x^2+x+1\) tiene grado \(4\): no cabe en \(d=2\) ni en \(d=3\), y sí en
\(d=4\), donde la compañera de \(\Phi_5\) es una rotación racional de orden
\(5\). El bloque publica las tres comprobaciones por separado
(`cabe_en_dos`, `cabe_en_tres`, `cabe_en_cuatro`) y la matriz explícita.

**Contraste.** Un generador congruencial determinista produce \(625\)
matrices de \(\mathrm{GL}(2,\mathbb Z)\); las que resultan de orden finito
tienen órdenes \(1,2,3,4,6\), con recuentos \(1,21,4,10,4\). Ninguna de
orden \(5,8,10,12\): la cota no es una casualidad de la construcción
recíproca.

**El puente áureo.** El ángulo de \(72^\circ\) satisface
\(2\cos(72^\circ)=\varphi-1\) con \(\varphi=(1+\sqrt5)/2\), y
\(2\cos(36^\circ)=\varphi\). En \(\mathbb Z[\varphi]\), con
\(\varphi^2=\varphi+1\), se cumple

\[
(2\cos72^\circ)^2=2-\varphi=\varphi^{-2},\qquad
N(\varphi-1)=-1,
\]

y \(x^2+x-1\) anula a \(\varphi-1\). El orden \(5\) no vive en
\(\mathbb Z^2\), pero su aritmética vive en \(\mathbb Z[\varphi]\), que es
el retículo que el bloque siguiente explota. La sección no afirma que
\(\mathbb Z[\varphi]\) sea \(\mathbb Z^2\): es rango \(2\) como
\(\mathbb Z\)-módulo y contiene la rotación de orden \(5\) solo tras
complejificar.

## 99. Gauss–Bonnet discreto y el 12 de los fullerenos (H_ZK_99)

Para una superficie cerrada triangulada, la curvatura discreta en el
vértice \(v\) es \(6-\deg v\). Sumando y usando \(2E=3F\),

\[
\sum_{v}\bigl(6-\deg v\bigr)=6V-2E=6(V-E+F)=6\chi .
\]

El tetraedro, el octaedro y el icosaedro dan \(12\); el toro de Császár
—\(7\) vértices, \(21\) aristas, \(14\) triángulos, todos de grado \(6\)—
da \(0\). La misma identidad, escrita en el dual, es

\[
\sum_{f}\bigl(6-|f|\bigr)=6\chi ,
\]

porque \(6F-2E=6\chi\). El dodecaedro, con \(12\) caras pentagonales,
aporta \(12\).

**Fullerenos.** Un fullereno es tricúbico y solo tiene caras de tamaño
\(5\) o \(6\); las hexagonales no contribuyen y cada pentágono aporta
\(1\). Por tanto

\[
F_5=6\chi .
\]

En la esfera \(F_5=12\): el dodecaedro (\(20\) vértices, \(30\) aristas,
\(12\) caras) y el \(C_{60}\) (\(60,90,32\)) dan \(12\) pentágonos y
\(0\) o \(20\) hexágonos. En el toro, \(\chi=0\), y el fullereno de \(8\)
vértices con cuatro hexágonos da \(F_5=0\). La ley no depende de la
triangulación concreta, solo de la topología.

**El 600-cell.** El politopo regular de \(4\) dimensiones tiene
\(f\)-vector \((120,720,1200,600)\), luego \(\chi(S^3)=120-720+1200-600=0\).
El enlace de cada vértice es un icosaedro: \(12\) vértices, \(30\)
aristas y \(20\) caras, \(\chi=2\). La fórmula primal exige una superficie
cerrada; en el \(2\)-esqueleto, sin embargo,
\(\sum_v(6-\deg v)=6\cdot120-2\cdot720=-720\), mientras que
\(6\chi=6(120-720+1200)=3600\). El desacuerdo es exactamente la frontera
que aportan las \(600\) celdas: no se puede cerrar la contabilidad en el
\(2\)-esqueleto.

**Homología del toro.** Las matrices de borde del toro de Császár se
reducen por forma normal de Smith. \(\partial_1\) tiene rango \(6\) y
\(\partial_2\) rango \(13\), ambos con factores invariantes todos \(1\):
no hay torsión. Entonces

\[
b_0=1,\qquad b_1=21-6-13=2,\qquad b_2=1,
\]

que es la homología de \(T^2\). La curvatura nula y la ausencia de torsión
son dos caras del mismo cómputo entero.

## 100. Módulo de frecuencias \(\mathbb Z[\varphi]^2\) y escisión por \(5\) (H_ZK_100)

El anillo \(\mathbb Z[\varphi]\) es \(\mathbb Z^2\) como módulo, con base
\(\{1,\varphi\}\). El módulo de frecuencias de un par de osciladores es
\(\mathbb Z[\varphi]^2\cong\mathbb Z^4\): rango \(4\), no \(2\). La
distinción importa: una periodicidad de la señal exigiría un retículo de
rango \(2\), y aquí el rango es \(4\). El bloque lo certifica por la forma
normal de Smith de la matriz de multiplicación, que da factores
\((1,1,1,1)\) y rango \(4\).

La matriz de Fibonacci

\[
F=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad \det F=-1,
\]

y su cuadrado

\[
N=F^2=\begin{pmatrix}2&1\\1&1\end{pmatrix},\qquad \det N=1,
\]

tienen polinomio característico \(x^2-3x+1\). Sus autovalores son
\(\varphi^2=1+\varphi\) y \(\varphi^{-2}=2-\varphi\), ambos en
\(\mathbb Z[\varphi]\); los vectores propios se publican con coordenadas
enteras y se comprueba la imagen exacta, sin diagonalizar sobre
\(\mathbb R\):

\[
N(1,\varphi)=\varphi^2(1,\varphi),\qquad
N(2,-\varphi)=\varphi^{-2}(2,-\varphi).
\]

Además

\[
\det(N-I)=\det\begin{pmatrix}1&1\\1&0\end{pmatrix}=-1,
\]

de modo que \(N-I\) es invertible y \(N\) no tiene punto fijo entero: la
sucesión de Fibonacci no es periódica módulo nada. La identidad de
Cassini \(F_{n+1}F_{n-1}-F_n^2=(-1)^n\) se verifica para \(n=0,\dots,20\).

**Escisión por \(5\).** El discriminante de \(x^2-x-1\) es \(5\). Para un
primo \(p\neq5\), el símbolo de Legendre \((5/p)\) decide si
\(\varphi\in\mathbb F_p\) o si \(\varphi\) vive en \(\mathbb F_{p^2}\):

\[
\Bigl(\frac5p\Bigr)=1 \iff p\equiv\pm1\pmod 5,\qquad
\Bigl(\frac5p\Bigr)=-1 \iff p\equiv\pm2\pmod 5 .
\]

Elevando \(N\) con exponenciación modular exacta se comprueba en los \(23\)
primos \(3\le p\le97\):

\[
N^{p-1}=I \text{ si } p\equiv\pm1\ (5),\qquad
N^{p+1}=I \text{ si } p\equiv\pm2\ (5).
\]

Los órdenes observados son los esperados: \(p=11\) da orden \(5\)
(\(5\mid10\)); \(p=19\) da orden \(9\); \(p=3,7,13,17\) dan órdenes que
dividen \(p+1\). No se usa el símbolo de Legendre como caja negra: cada
fila publica el residuo, el signo y la potencia que se anula en la
identidad.

La consecuencia es doble. Por un lado, \(\mathbb Z[\varphi]^2\) no es
periódico como retículo, y el bloque lo certifica con el rango. Por otro,
módulo \(p\) la dinámica de \(N\) se parte en dos regímenes exactos según
la clase de \(p\) módulo \(5\), que es la misma escisión que gobierna la
existencia de raíces de \(x^2-x-1\) en \(\mathbb F_p\).

## 101. Anchura afín y puente de Legendre (H_ZK_101)

**Anchura afinada.** Chevalley–Warning clásico cuenta \(m_2\) ecuaciones
cuadráticas y \(m_1\) lineales frente a \(n_{\mathrm{priv}}\) incógnitas
privadas: si \(2m_2+m_1<n_{\mathrm{priv}}\), el número \(N\) de testigos
privados es divisible por \(p\). La cuenta no ve que las filas lineales
pueden ser redundantes. Sea \(M_{\mathrm{lin}}\) el bloque lineal residual
—tras eliminar las variables públicas y las filas constantes— y sea
\(r=\operatorname{rango}(M_{\mathrm{lin}})\) su rango exacto sobre
\(\mathbb F_p\). La **anchura afinada** es

\[
\delta = 2m_2 + r - n_{\mathrm{priv}} .
\]

Si \(\delta<0\), Ax–Katz sobre el sistema reducido da

\[
p^{\lceil-\delta/2\rceil} \mid N ,
\]

que es estrictamente más fuerte que \(p\mid N\): \(\delta=-3\) ya exige
\(p^2\). El censo exhaustivo sobre \(\mathbb F_5\) con \(m=2\),
\(n_{\mathrm{priv}}=3\) y una biblioteca de cinco filas recorre
\(5^6=15\,625\) circuitos. Hay \(96\) con \(\delta=0\), \(2\,185\) con
\(\delta<0\), \(3\,465\) con \(\delta_{\mathrm{rango}}<0\), y en \(1\,812\)
de estos el exponente garantizado es exacto —no se puede subir en uno—.
Solo \(24\) circuitos tienen un único testigo, y el mínimo
\(\delta_{\mathrm{rango}}\) entre ellos es \(1\): la unicidad queda fuera
del alcance de la anchura negativa. Las violaciones de
\(p^{\lceil-\delta/2\rceil}\mid N\) son \(0\).

El carácter estricto se exhibe con un circuito de una cuadrática y dos
lineales dependientes con \(n_{\mathrm{priv}}=4\): la cuenta clásica da
\(\delta=0\), mientras que el rango lineal es \(1\) y la afinada da
\(\delta_{\mathrm{rango}}=-1\). El circuito ya certifica \(p\mid N\) y
tiene \(45=5\cdot9\) testigos en \(p=5\) y \(91=7\cdot13\) en \(p=7\).

Los \(24\) circuitos con un único testigo no son un residuo anónimo: los
\(24\) son, salvo orden, el mismo gadget de inversión
\(x_ix_j=x_k\), \(x_k(1+x_1+x_2+x_3)=1\). La clasificación exhaustiva
—\(24/24\) dentro de la familia y \(0\) fuera— y el contraste del censo
sobre \(p=3,7,11\) están en
`docs/publicaciones/2026-12-10_unicidad_frontera_r1cs.md`, que no
modifica este certificado.

**Puente de Legendre.** La forma norma del retículo áureo es
\(x^2-5y^2\). Contar sus soluciones afines en \(\mathbb F_p\) equivale a
decidir si \(5\) es un residuo cuadrático:

\[
\Bigl(\frac5p\Bigr)=-1
\iff x^2=5y^2 \text{ tiene } 1 \text{ solución}
\iff \varphi\notin\mathbb F_p
\iff N^{(p+1)/2}=-I ,
\]

y simétricamente

\[
\Bigl(\frac5p\Bigr)=1
\iff x^2=5y^2 \text{ tiene } 2p-1 \text{ soluciones}
\iff \varphi\in\mathbb F_p
\iff N^{p-1}=I ,
\]

con \(N=F^2\) la matriz de frecuencias. La versión fuerte
\(N^{(p+1)/2}=-I\) no es un adorno: descarta los divisores propios de
\(p+1\), que era el hueco de la versión débil \(N^{p+1}=I\). Las cuatro
equivalencias se comprueban en los \(23\) primos \(3\le p\le97\); por
ejemplo \(p=11\) da \(21=2\cdot11-1\) soluciones y \(p=19\) da \(37\).

La regla se transporta a los primos de producción ZK. BN254, BLS12-381,
Mersenne-31 y KoalaBear tienen \((5/p)=-1\), de modo que \(\varphi\) no
vive en \(\mathbb F_p\) y \(x^2=5y^2\) solo se anula en el origen.
Goldilocks y BabyBear tienen \((5/p)=1\) y no son únicos. La tabla publica
\(p\bmod 4\), \(p\bmod 5\), ambos símbolos y el recuento de soluciones,
sin usar el símbolo como caja negra.

## 102. Cónicas afines y muro de género (H_ZK_102)

Una cónica afín

\[
f(x,y)=ax^2+bxy+cy^2+dx+ey+f
\]

se clasifica por el rango de su parte cuadrática \(Q_2\), el rango de la
matriz simétrica ampliada \(M_3\) de la forma homogeneizada y el carácter
cuadrático del discriminante \(\Delta=b^2-4ac\). Para \(Q_2\) no
degenerada y \(\det M_3\neq0\) la cónica es lisa y

\[
\#Z(\mathbb F_p^2)=p-\Bigl(\frac{\Delta}{p}\Bigr):
\]

\(p-1\) puntos si es escindida y \(p+1\) si no lo es. Las filas
degeneradas dan \(p^2\), \(0\), \(p\), \(2p\), \(0\), \(2p-1\) o \(1\)
según la tabla del módulo. En particular, una sola cónica tiene **un único** punto racional
exactamente en la fila del cono anisótropo:

\[
\#Z=1 \iff \operatorname{rango}Q_2=2,\quad
\det M_3=0,\quad \Bigl(\frac{\Delta}{p}\Bigr)=-1 .
\]

El censo exhaustivo recorre las \(5^6=15\,625\) cónicas afines sobre
\(\mathbb F_5\) y las \(7^6=117\,649\) sobre \(\mathbb F_7\), sin una sola
discrepancia entre la tabla y la enumeración. En \(p=7\) hay \(6\,174\)
conos. La rebanada \(a=1\) en \(p=7\) cubre \(7^5=16\,807\) polinomios y
también cierra con \(0\) discrepancias. La unicidad se comprueba por
enumeración y por criterio: \(1\,000\) casos en \(p=5\) —exactamente el
recuento de conos— y \(1\,029\) en la rebanada \(a=1\) de \(p=7\), con
\(0\) fallos.

**Dos cónicas y el muro que no existe.** Para dos cónicas lisas con
partes cuadráticas no proporcionales, tener un solo punto racional común
no exige tangencia ni degeneración. Los testigos lo certifican:

* \(p=5\): \(x^2+x+y=0\) y \(x^2+y^2+2=0\), con punto \((3,3)\);
* \(p=7\): \(x^2+x+y=0\) y \(x^2+y^2+1=0\), con punto \((3,2)\).

Ambos pares son lisos, no proporcionales, no tangentes y sin punto común
en el infinito. Por Bézout la intersección proyectiva tiene a lo sumo
\(4\) puntos; el certificado exhibe la estructura \(1+3\): un punto
racional y tres conjugados bajo un \(S_3\) de Galois. La unicidad es un
fenómeno de Galois, no un muro de género.

El muro de Hasse real aparece en las **cúbicas** lisas, de género \(1\).
Para todo primo \(p\ge7\),

\[
(p-1)^2>4p \implies p-2\sqrt p>1 \implies \#Z_{\mathrm{afin}}\ge2 ,
\]

y la comprobación es entera, sin raíces. En \(p=5\) el muro está vacío:
la cúbica \(y^2=x^3+2x\), con \((a,b)=(2,0)\), tiene un único punto afín.
En \(p=7\) el mínimo sobre las cúbicas lisas es \(2\). La desigualdad se
verifica además en \(p=11\) y \(p=13\).

## 103. Canarios de flujo de Tutte (H_ZK_103)

Un **flujo nulo en ningún lugar** sobre \(\mathbb F_p\) es una asignación
\(f:E\to\mathbb F_p\setminus\{0\}\) que satisface la ley de Kirchhoff en
cada vértice. El polinomio de flujos de Tutte los cuenta:

\[
N_G(p)=\#\{\text{flujos sin ceros}\}
=(-1)^{|E|-|V|+c}\,T_G(0,1-p).
\]

El bloque añade tres certificados. Primero, la **inclusión–exclusión por
el complemento**. Forzar a cero un conjunto \(S\) de aristas deja un flujo
sin ceros en \(E\setminus S\) si y solo si el flujo restante es una
circulación sobre \(E\setminus S\). El número de circulaciones de un
subgrafo con aristas \(F\) es \(p^{\dim}\), con

\[
\dim=|F|-\operatorname{rango}(B_F)=|F|-(|V|-c(F)),
\]

donde \(B_F\) es la matriz de incidencia orientada restringida a \(F\).
Por tanto

\[
N_G(p)=\sum_{S\subseteq E}(-1)^{|S|}\,
p^{\,|E\setminus S|-\operatorname{rango}(B_{E\setminus S})}.
\]

El error típico es usar \(|S|-\operatorname{rango}(B_S)\); el bloque
exhibe exactamente \(16\) discrepancias de esa versión ingenua, en los
grafos \(B_3,C_3,L_3,W\) y los cuatro primos \(5,7,11,13\). Por ejemplo,
\(B_3\) en \(p=5\) da \(-12\) con la versión ingenua y \(12\) con la
correcta; \(K_4\) coincide en todos los casos.

Segundo, el **puente como canario**. Si \(G\) tiene un puente, todo flujo
lo mata: el corte de una sola arista obliga \(f_e=0\), luego \(N_G(p)=0\)
para todo \(p\). En el censo, \(K_{1,3}\) —aristas \(0,1,2\)— y la Pata
—dos triángulos unidos por la arista \(6\)— tienen puente y dan \(0\); el
resto de los ocho grafos no tiene puente y da un recuento positivo.
Recíprocamente, en el censo finito \(N_G(p)>0\) equivale a no tener
puentes.

Tercero, la **dimensión del subgrafo**: para todo \(F\subseteq E\),

\[
\operatorname{rango}(B_F)=|V|-c(F),
\]

comprobado con eliminación exacta sobre \(\mathbb F_p\) en los \(272\)
subconjuntos de aristas por primo (sumando los ocho grafos), con \(0\)
fallos. Esto enlaza el canario de flujo con el rango de la incidencia y
con la regla \(\dim=|E\setminus S|-\operatorname{rango}(B_{E\setminus S})\)
que usan los gadgets.

Los recuentos de referencia en \(p=5\) son \(K_4=24\), \(K_{1,3}=0\),
Pata \(=0\), \(B_3=12\), \(L_3=64\), \(W=12\) y \(C_3=C_4=4\), los mismos
de `H_ZK_39`. La identidad de Tutte, el recuento bruto por enumeración y
la inclusión–exclusión coinciden en los \(8\times4=32\) pares grafo–primo.

## 104. Recibo y verificación

El recibo se serializa en JSON canónico:

```python
json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
```

El campo `sha256` se calcula sobre el objeto sin ese campo y se inserta
después. No hay marcas de tiempo ni aleatoriedad. El verificador autónomo
recomputa el hash y vuelve a comprobar, sin importar el paquete:

* que cada testigo base satisface su circuito;
* la dimensión tangente;
* la decisión lineal, rehaciendo el sistema;
* la enumeración del dominio y el recuento;
* que las colisiones exhibidas son válidas y conservan el público;
* los dos certificados de Hensel univariado;
* la base de Gröbner, la unicidad algebraica y las colisiones curvas;
* el levantamiento de Hensel multivariado y los testigos fantasma;
* los certificados de Nullstellensatz: igual longitud positiva de generadores
  y cofactores, dimensión uniforme, coeficientes reducidos y la identidad
  \(\sum_i h_i f_i\equiv1\);
* los certificados de ideal y radical: recomputa \(\sum_i h_i f_i=g\), o la
  identidad de Rabinowitsch en \(\mathbb F_p[x,t]\), o evalúa el contraejemplo
  \(w\);
* los certificados p-ádicos: recalcula \(J\), \(c\), el testigo dual
  \(\lambda^{\mathsf T}J=0\), \(\lambda^{\mathsf T}c\neq0\), y para cada rama
  \(w=w^*+pu+p^2v\) comprueba \(F(w)\equiv0\pmod{p^3}\) y enumera por su
  cuenta los parámetros admisibles;
* los circuitos binarios: reparsea `.r1cs`, `.sym` y `.wtns`, reconstruye el
  circuito denso, recomputa los generadores, verifica la colisión o enumera el
  dominio booleano, y comprueba la identidad de implicación;
* el certificado de cociente: recalcula \(\mathrm{LM}(G)\), el criterio de
  potencias puras, la base estándar y el recuento; cuando \(\dim=1\)
  sustituye la solución única en los generadores, y cuando \(1\in I\) lo
  verifica por reducción;
* la colisión modular del comparador: evalúa ambos testigos sobre el circuito
  y comprueba que comparten `out` pero no el vector público;
* los operadores `H_ZK_13`: recomputa la base estándar, cada matriz
  \(M_{x_j}\) por reducción de \(x_j e_r\), la conmutatividad, el polinomio
  mínimo por rango de potencias, su anulación, el gcd con \(\lambda^p-\lambda\)
  y las raíces; recalcula la dimensión de Krull y comprueba que el conjunto
  libre es maximal;
* la eliminación `H_ZK_14`: reordena por bloques, recomputa la base de
  Gröbner, extrae \(G_{ext}\), verifica cada identidad de cofactores, evalúa
  los anuladores de rango en el público desbordado y repite las 64
  especializaciones con su dimensión y solución;
* el radical de Jacobson `H_ZK_15`: recomputa la base estándar y cada matriz
  \(M_{x_j}\), recalcula \(T_{rs}=\operatorname{Tr}(M_{e_r}M_{e_s})\), su
  rango, el núcleo, el índice de nilpotencia, el polinomio mínimo de la
  salida con su factorización y los proyectores \(E_i\), comprobando
  \(E_i^2=E_i\), ortogonalidad y \(\sum_iE_i=I_d\);
* la equivalencia `H_ZK_16`: recalcula las bases de eliminación de ambos
  sistemas, verifica la doble inclusión con cofactores, exige un testigo
  separador cuando falla, y repite cada especialización comparando dimensión,
  salidas y estado;
* la saturación `H_ZK_17`: reconstruye el ideal aumentado con \(t\), recalcula
  la base de Gröbner del bloque, extrae los elementos sin \(t\), recomputa la
  base saturada reducida, multiplica y suma los cofactores publicados para
  verificar \(f^{r_g}g=\sum_i h_i f_i\), divide \(f^{r-1}g\) por el ideal
  original para comprobar la minimalidad, y rehace la comparación entre la
  rama genérica y la fibra;
* la función de Hilbert `H_ZK_18`: recalcula las bases `lex` y `grlex`, sus
  monomios principales, las bases estándar, los valores \(HF(s)\), el
  polinomio interpolado por diferencias finitas, el índice \(s_0\), el grado y
  la multiplicidad entera \(e=r!\operatorname{lc}(HP)\); en dimensión 0 exige
  \(e=\dim R/I\);
* la intersección `H_ZK_19`: reconstruye el ideal aumentado
  \(tI+(1-t)J\), recalcula la base de bloques, extrae los elementos sin \(t\),
  reduce en \(R\), comprueba la pertenencia a \(I\) y a \(J\), y en las
  descomposiciones rehace la saturación, la fibra y la intersección para cada
  exponente, verificando los cofactores;
* el Nullstellensatz fuerte `H_ZK_19`: reconstruye
  \(I+\langle1-tg\rangle\), decide si \(1\) está en el ideal aumentado,
  recalcula el exponente mínimo, multiplica y suma los cofactores para
  verificar \(g^r\), y comprueba la minimalidad dividiendo \(g^{r-1}\) por
  \(I\); recalcula la base radical por eliminación univariada, su
  idempotencia, las multiplicidades y la desigualdad \(e(R/I)\ge
  e(R/\sqrt I)\);
* las sizigias `H_ZK_20`: recalcula la base reducida y sus monomios
  principales, verifica cada sizigia declarada multiplicando y sumando los
  generadores, comprueba el número de sizigias, y rehace la poda de mayor a
  menor índice con sus cofactores; por último comprueba la igualdad de ideales
  y de los invariantes de Hilbert originales y podados;
* la descomposición primaria `H_ZK_21`: recalcula el mínimo de la salida y su
  factorización, verifica que cada \(Q_i=I+\langle P_i^{k_i}\rangle\)
  reproduce sus generadores y su base reducida, rehace el radical y los
  invariantes de Hilbert de cada componente, y comprueba la intersección por
  cofactores junto con la aditividad \(e(R/I)=\sum_i e(R/Q_i)\);
* la resolución truncada `H_ZK_21`: recalcula las primeras sizigias y
  comprueba cada relación de segundo orden multiplicando y sumando las
  componentes, tanto en el bloque bruto como en el reducido, y rehace la
  poda de componentes;
* la poda binaria `H_ZK_22`: reparsea el `.r1cs` podado desde sus bytes,
  verifica el `sha256`, el recuento de restricciones y el `wire2label`,
  recomputa las bases y los invariantes de Hilbert, evalúa el testigo en
  ambos sistemas y rehace la equivalencia de frontera;
* la homología de Koszul `H_ZK_23`: recalcula cada
  \(\kappa_{ij}=f_j e_i-f_i e_j\), comprueba
  \(\sum_k\kappa_{ij,k}f_k\equiv0\), rehace el módulo de sizigias y su
  reducción por \(K_2\), y verifica que el testigo no Koszul declarado se
  anula y no pertenece a \(K_2\);
* la fibra de Noether `H_ZK_23`: recalcula la independencia de \(U\) por
  eliminación, especializa \(u_0\), comprueba \(\dim I_{u_0}=0\), rehace las
  multiplicidades global y de fibra y la decisión de planitud;
* la auditoría binaria `H_ZK_24`: reparsea `.r1cs`, `.sym` y `.wtns` desde
  los bytes declarados, verifica sus `sha256`, valida el testigo original,
  recalcula el eliminador \(m_{\mathrm{out}}\), sus raíces, la dimensión y la
  multiplicidad, y reparsea el `.wtns` forjado comprobando
  \((Aw')\circ(Bw')=Cw'\) y la conservación de las entradas públicas;
* el lugar discriminante `H_ZK_25`: reconstruye los generadores densos,
  recalcula la dimensión de Krull, rehace la base de bloques \(W>U\),
  extrae los coeficientes líderes y su producto \(\Delta(U)\), comprueba
  grado, número de factores y que es cuadrado libre, y evalúa cada fibra
  genérica y singular comparando \(\Delta(u_0)\), dimensión, multiplicidad e
  ideal unitario; rehace también los rechazos de conjuntos libres inválidos;
* el blindaje `H_ZK_26`: reparsea el `.r1cs` y `.wtns` originales y los
  blindados, comprueba que el cable `inv` es el siguiente libre, verifica
  que el testigo blindado satisface las tres restricciones y el escudo
  \(w_{\mathrm{in}}w_{\mathrm{inv}}+w_{\mathrm{out}}-1=0\), y recalcula la
  unicidad de la salida;
* la composición `H_ZK_26`: reparsea los dos módulos y el compuesto, rehace
  el union-find de la frontera, reconstruye el testigo fusionado y comprueba
  que los valores de frontera coinciden, recalcula la salida, la
  clasificación y, en su caso, recomputa y valida el `.wtns` forjado.
* el jacobiano `H_ZK_27`: reparsea los generadores densos, recalcula cada
  derivada formal \(\partial f_i/\partial x_j\), evalúa el jacobiano en cada
  testigo, rehace el rango y \(\dim T_x=n-\operatorname{rango}\), verifica
  la cota \(\dim T_x\ge d\), recomputa los menores \((n-d)\times(n-d)\),
  rehace \(I+I_{n-d}(J_F)\) y decide si es el ideal unitario; en particular
  reproduce la corrección del punto \((0,1,0,1)\) como liso.
* la cadena `H_ZK_28`: reparsea los \(k\ge2\) módulos y el compuesto, rehace
  el union-find de todas las fronteras, fusiona los testigos cable a cable,
  rechaza las discrepancias, recalcula el orden canónico (salida en \(1\),
  públicas después), reconstruye las restricciones fusionadas, verifica que
  el testigo satisface el `.r1cs`, recalcula la salida y, en el caso
  vulnerable, reparsea y valida el `.wtns` forjado completo.
* el cono tangente `H_ZK_29`: rehace la traslación exacta de cada generador,
  extrae la componente inicial, recalcula la dimensión y la multiplicidad de
  Samuel con la función de Hilbert, certifica el número de ramas como grado
  del radical solo cuando el cono es cero-dimensional, y rehace la proyección
  \(d\pi_x\) con su rango, núcleo y base, comprobando `etale` y
  `ramificado_vertical` en cada testigo.
* el DAG `H_ZK_30`: reparsea los módulos y el compuesto, repite el union-find
  de la frontera, reconstruye el orden topológico y las restricciones
  fusionadas, audita cada módulo localmente, recalcula los `culpables`,
  enumera los subconjuntos en el mismo orden y reaplica las máscaras
  \(w_{\mathrm{out}}=w_{\mathrm{testigo}}\) para verificar el
  `corte_minimo`, los `enmascarados` y el estado final.
* la red de energía `H_ZK_31`: recalcula el rango de Ohm–KCL–gauge, verifica
  el testigo físico y el fantasma, reduce Tellegen sobre la red, rehace las
  identidades de \(\omega\) y de las corrientes trifásicas, y comprueba el
  discriminante, las raíces, la multiplicidad y la ramificación de cada
  colapso.
* la micro-red `H_ZK_32`: reparsea `.r1cs`, `.sym` y `.wtns`, verifica que el
  testigo satisface todas las restricciones y los cuatro residuos físicos,
  elimina \(P_{\text{load}}\), reparsea el `.wtns` forjado, comprueba que
  satisface el circuito y que cambia la salida sin tocar las entradas
  públicas, y exige balance fantasma no nulo.
* la malla de Thomson `H_ZK_33`: reconstruye la incidencia, verifica KCL,
  Ohm y Joule, recalcula los rangos de \(B^{\mathsf T}\) y
  \([B^{\mathsf T}\mid2RI]\) para certificar KKT, reduce las dos formas de
  ciclo y comprueba que los dos fantasma respetan KCL, anulan la derivada
  primera y aumentan la potencia; además rehace los coeficientes
  \(b,c,\Delta\), las raíces y la multiplicidad y ramificación de cada
  silla-nodo.
* el flujo de malla `H_ZK_34`: reparsea `.r1cs`, `.sym` y `.wtns`, resuelve
  los doce cables, verifica cuadrados, KCL, Joule y KVL, reduce cada forma
  de ciclo módulo la base de Gröbner, mide la dimensión de Krull y la
  multiplicidad, reparsea el `.wtns` forjado, comprueba que satisface el
  circuito y que \(\delta\) respeta KCL, y exige disipación extra
  \(\delta^{\mathsf T}R\delta>0\).
* el certificado de Kennelly `H_ZK_35`: reconstruye el ideal
  \(I_K\), recalcula la base de Gröbner y sus términos principales, comprueba
  la coprimalidad, reduce las nueve entradas de \(TN-DM\) y la forma de
  potencia, verifica los laplacianos canónicos y la potencia 106,
  reconstruye las ramas sellada y vulnerable con su dimensión y
  multiplicidad, comprueba la forja \(106\to112\), las identidades \(0\) y
  \(-9\), y rehace los tres casos \(S_\Delta\): rango jacobiano, núcleo de la
  proyección, cono tangente, ideal unitario y clasificación.
* la condensación Δ–Y `H_ZK_36`: reparsea `.r1cs`, `.sym` y `.wtns`,
  verifica el testigo físico y los residuos de productos, inverso, potencia
  y Kennelly, reduce las tres formas de Kennelly módulo la base de Gröbner,
  decide el sellado, mide dimensión y multiplicidad, reparsea el `.wtns`
  forjado, comprueba que satisface el `.r1cs`, exige la potencia 331 y la
  diferencia 225, y verifica que la forja viola al menos una forma de
  Kennelly.
* la teoría de Simanzik–Kirchhoff `H_ZK_37`: enumera los 16 árboles de
  \(K_4\), recalcula \(\det L_{II}\), el complemento de Schur y las
  identidades \(8\cdot2=16\) y \(132\cdot139/33=556\) sobre \(\mathbb Q\)
  y en \(\mathbb F_p\), reconstruye los sistemas de rotación y las caras de
  \(K_4\), del prisma y de su doble dual, comprueba la dualidad de Whitney
  con inversos y el criterio de regularidad en BN254 y en \(p=2\), y rehace
  la resonancia de Schur con su núcleo y su imagen de puertos.
* la red K4 de Schur `H_ZK_38`: reparsea `.r1cs`, `.sym` y `.wtns`,
  comprueba el testigo físico, Ohm, KCL, determinante, cuadrado y potencia,
  decide la pertenencia de Bézout, recalcula rango, nulidad, núcleo e
  imagen, reconstruye los dos testigos resonantes, reparsea el `.wtns`
  fantasma y exige que compartan la frontera y difieran en el interior.
* el polinomio de Tutte `H_ZK_39`: recalcula \(T_G\) por
  contracción–delección con memoización canónica, comprueba el polinomio de
  \(K_4\), las cinco evaluaciones estructurales contra conteos brutos de
  árboles, bosques, subgrafos conexos y orientaciones acíclicas o
  totalmente cíclicas, reconstruye los duales por sistemas de rotación,
  verifica \(T_{G^*}(x,y)=T_G(y,x)\) en los cinco pares y enumera todos los
  flujos de \((\mathbb F_5^\times)^E\) comparándolos con
  \((-1)^{|E|-|V|+c}T_G(0,1-p)\).
* los flujos en R1CS `H_ZK_40`: reparsea `.r1cs`, `.sym` y `.wtns`,
  rehace las cuatro KCL y los seis sellos de Bézout, decide la pertenencia
  de cada \(f_e\nu_e-1\) al ideal, recalcula el rango de incidencia y la
  dimensión de ciclos, y si falta Bézout sintetiza el flujo forjado
  \((3,-1,-2,1,2,0)\), comprueba que satisface el `.r1cs`, serializa su
  `.wtns` y lo reparsea.
* el polinomio cromático `H_ZK_41`: recalcula
  \(P_G(q)=(-1)^{|V|-c}q^cT_G(1-q,0)\) desde la recurrencia de Tutte,
  contrasta cada evaluación con el conteo bruto de coloraciones propias,
  calcula \(\chi(G)\) por dos vías, reconstruye los duales por sistemas de
  rotación y verifica coeficiente a coeficiente
  \(P_G(q)=q\,F_{G^*}(q)\) en los cinco pares planos.
* la coloración propia en R1CS `H_ZK_42`: reparsea `.r1cs`, `.sym` y
  `.wtns`, rehace las seis diferencias de color y los seis sellos de
  Bézout, decide la pertenencia de cada \((c_u-c_v)d_{uv}-1\) al ideal, y
  si falta Bézout sintetiza el testigo monocromático \((1,1,1,1)\),
  comprueba que satisface el `.r1cs`, serializa su `.wtns` y lo reparsea.
* la fiabilidad de todas las terminales `H_ZK_44`: recalcula \(R_G(p)\) por
  fuerza bruta sobre los \(2^{|E|}\) subconjuntos conexos y por la identidad
  \(R_G(p)=p^{|V|-1}\sum_jt_j(1-p)^{|E|-|V|+1-j}\) desde las columnas de
  Tutte, exige igualdad polinómica, comprueba \(R_G(0)=0\), \(R_G(1)=1\),
  la monotonía en \(1/4,1/2,3/4\) y la identidad de punto medio
  \(R_G(1/2)=T_G(1,2)/2^{|E|}\).
* la conectividad en R1CS `H_ZK_45`: reparsea `.r1cs`, `.sym` y `.wtns`,
  rehace los seis sellos booleanos, los cuatro balances con suministro
  \((3,-1,-1,-1)\) y los seis sellos de activación \((1-s_e)f_e=0\), decide
  la pertenencia de cada activación al ideal, y si falta sintetiza el
  subgrafo vacío \(s=0\) con flujo fantasma \((1,1,1,0,0,0)\), comprueba
  que satisface el `.r1cs`, serializa su `.wtns`, lo reparsea y mide las
  cuatro componentes.
* los flujos sin ceros `H_ZK_47`: cuenta por fuerza bruta los flujos de
  \((\mathbb Z_k\setminus\{0\})^{|E|}\) con \(Bf\equiv0\pmod k\) para
  \(k\in\{2,3,4,5\}\) y los compara con \((-1)^{|E|-|V|+1}T_G(0,1-k)\) y con
  el polinomio serializado; comprueba \(F_{K_4}=(k-1)(k-2)(k-3)\), las
  formas \(C_3,C_4,W,K_{1,3},P\) y la dualidad \(P_{K_4}=k\,F_{K_4}\).
* el flujo mod 4 en R1CS `H_ZK_48`: reparsea `.r1cs`, `.sym` y `.wtns`,
  recompone \(f_e=f_{e,0}+2f_{e,1}\), rehace los 28 sellos booleanos y las
  cuatro KCL \(Bf=4(q_{v,+}-q_{v,-})\), decide la pertenencia de los seis
  sellos \((1-f_{e,0})(1-f_{e,1})\) al ideal, y si faltan sintetiza el flujo
  nulo \(f=0\), comprueba que satisface el `.r1cs`, serializa su `.wtns` y lo
  reparsea con seis ceros.
* la partición de Potts `H_ZK_50`: enumera los \(2^{|E|}\) subconjuntos de
  cada grafo, suma \(q^{c(A)}v^{|A|}\), la contrasta con la sustitución
  polinómica en \(T_G\) y comprueba \(Z_G(1,1)=2^{|E|}\),
  \(Z_G(k,-1)=P_G(k)\), las evaluaciones de Ising, los subgrafos conexos de
  \(K_4\) y \(R_{K_4}(1/2)=19/32\).
* las orientaciones acíclicas `H_ZK_51`: reparsea `.r1cs`, `.sym` y `.wtns`,
  rehace las catorce booleanas, las seis monotonías y los doce sellos
  \(d_{e,b}(d_{e,b}-1)=0\), decide su pertenencia al ideal, recomputa
  orientaciones, potenciales y holguras, cuenta las 24 orientaciones
  acíclicas y las contrasta con \(T_{K_4}(2,0)=24\); si faltan los sellos
  sintetiza el ciclo \(0\to1\to2\to0\) con seis holguras \(p-1\),
  comprueba que satisface el `.r1cs`, serializa su `.wtns` y lo reparsea.
* la auditoría por lotes `H_ZK_52`: recorre deterministamente los tallos
  `.r1cs`/`.sym`/`.wtns`, detecta la familia por el `.sym`, clasifica cada
  caso con `RC 0`/`RC 1`/`RC 2` y valida el resumen consolidado y el SARIF
  v2.1.0 que emite el kit.
* el invariante de Crapo `H_ZK_53`: recomputa \(T_G\) para los seis grafos
  canónicos, contrasta \([x^1y^0]T=[x^0y^1]T=\beta(G)\) con las tablas,
  enumera las \(2^{|E|}\) orientaciones acíclicas con fuente y sumidero
  únicos, agrega el conteo por pareja ordenada, comprueba
  \(\text{fuentes}(v)=\text{sumideros}(v)=T(1,0)\) en cada vértice, registra
  la comparación entre el total de bipolares y \(T(2,0)\) (que solo coincide
  en \(K_4\) y \(C_3\)) y certifica \(\beta=0\) si y solo si hay puente.
* el circuito bipolar `H_ZK_54`: reparsea `.r1cs`, `.sym` y `.wtns`, rehace
  las catorce booleanas, las seis monotonías, los doce sellos y el ancla
  \(u_0=0\), decide la pertenencia de las cuatro compuertas al ideal,
  contrasta el número de orientaciones bipolares \((0,3)\) con
  \(\beta(K_4)=2\), y si faltan las compuertas sintetiza el sumidero muerto
  \(o=(1,1,1,1,1,0)\), \(u=(0,1,3,2)\), comprueba que satisface el `.r1cs`,
  serializa su `.wtns`, lo reparsea y etiqueta `sumidero_muerto`.

El verificador acepta el esquema `v1` (`0.1.0`), el esquema `v2` (`0.2.0`),
el esquema `v3` (`0.3.0`), el esquema `v4` (`0.4.0`), el esquema `v5`
(`0.5.0`), el esquema `v6` (`0.6.0`), el esquema `v7` (`0.7.0`), el esquema
`v8` (`0.8.0`), el esquema `v9` (`0.9.0`), el esquema `v10` (`1.0.0`), el
esquema `v11` (`1.1.0`), el esquema `v12` (`1.2.0`), el esquema `v13`
(`1.3.0`), el esquema `v14` (`1.4.0`), el esquema `v15` (`1.5.0`), el
esquema `v16` (`1.6.0`), el esquema `v17` (`1.7.0`), el esquema `v18`
(`1.8.0`), el esquema `v19` (`1.9.0`), el esquema `v20` (`2.0.0`), el
esquema `v21` (`2.1.0`), el esquema `v22` (`2.2.0`), el esquema `v23`
(`2.3.0`), el esquema `v24` (`2.4.0`) y el esquema `v25` (`2.5.0`); el
patrón continúa sin excepción hasta el esquema `v214` (`2.14.0`), que exige
todas las secciones de los esquemas anteriores más las suyas:
`r1cs_smith`, `sandpile_dhar`, `auditoria_externa` y `estado_progresivo`; el
esquema `v213` (`2.13.0`) exigía `torsion_calibre`, `torsion_dual`,
`exponente_simetria`, `torsion_obstruccion`, `dualidad_planar` y
`torsion_desconexa`. El esquema `v2` exige las secciones `algebra` y
`hensel_multivariado`; en `v3`, además,
`nullstellensatz`; en `v4`, además, `implicacion` y `obstruccion_p_adica`; en
`v5`, además, `circuitos_binarios`; en `v6`, además, el certificado `cociente`
y el `.wtns` dentro de cada entrada binaria; en `v7`, además, las secciones
`stickelberger` y `eliminacion`; en `v8`, además, `jacobson` y
`equivalencia`; en `v9`, además, `saturacion` y `hilbert`; en `v10`, además,
`radical` y `sizigias`; en `v11`, además, `primaria`, `resolucion` y
`poda_binaria`; en `v12`, además, `koszul`, `fibra_noether` y
`auditoria_binaria`; en `v13`, además, `discriminante`, `blindaje_r1cs` y
`composicion_r1cs`; en `v14`, además, `jacobiana` y `cadena_r1cs`; en `v15`,
además, `cono_tangente` y `dag_r1cs`; en `v16`, además, `energia_red` y
`energia_r1cs`; en `v17`, además, `thomson_malla` y `flujo_malla`; en
`v18`, además, `kron_kennelly` y `estrella_triangulo`; en `v19`, además,
`simanzik_whitney`; en `v20`, además, `tutte_y_flujos_fp`; en `v21`,
además, `tutte_coloracion`; en `v22`, además, `tutte_fiabilidad` y
`tutte_conectividad`; en `v23`, además, `tutte_flujos_sin_ceros` y
`tutte_flujo_sin_ceros_r1cs`; en `v24`, además, `tutte_potts_fk` y
`tutte_dag_aciclico_r1cs`; en `v25`, además, `tutte_beta_bipolar` y
`tutte_bipolar_r1cs`.
En `v2.12.0` (esquema `recibo-v212`) se añaden, como capa `opt-in`, las
cuatro secciones de la torsión: `torsion_calibre` (sección 76),
`torsion_dual` (77), `exponente_simetria` (78) y `torsion_obstruccion` (79).
El verificador autónomo las **recomputa** con su propia forma normal de Smith
—`v211_smith` devuelve factores y matriz unimodular— y su propio rango
modular, sin importar el paquete; no se limita a comprobar los números
declarados. La CLI las expone con `--auditar-torsion [GRÁFICA] [--json]`, que
recorre el corpus o detalla una gráfica. El kit B2B no cambia: `18` fixtures
`kit-v211`, porque este bloque no produce artefacto `.r1cs`.

En `v2.14.0` (esquema `recibo-v214`) se añaden cuatro secciones:
`r1cs_smith` (sección 81), `sandpile_dhar` (82), `auditoria_externa` (83) y
`estado_progresivo` (84). El verificador autónomo no importa el paquete:
reimplementa la SNF rectangular con sus dos transformaciones unimodulares,
rehace el quemado de Dhar y la reciprocidad de Tutte, repite la
linealización externa y sella la cadena de estado con su propio `sha256`.
La CLI expone el auditor externo con `--auditar-r1cs-externo JSON` y la
guardia documental con `--self-test`.

En `v2.16.0` (esquema `auditoria-circuitos-fp/recibo-v216`) se añaden tres
secciones nuevas y se traslada una: `sonoridad_dof` (85), `reticulo_interfaz`
(86), `dualidad_unos` (87) e `hipercubo_sandpile` (88). El bloque del
hipercubo se publicó en `v2.15.0` como `H_ZK_85`; al entrar las tres leyes
nuevas delante, se renumera como `H_ZK_88` sin cambiar su contenido, de modo
que el recibo `recibo-v215` conserva su historia y el `recibo-v216` cita las
cuatro secciones. El verificador autónomo reimplementa la SNF
rectangular y la proyección al cociente, decide la capa cuadrática por la
identidad \(f(w+tv)=t^2q(v)\), repite el pegado de interfaz con el mismo
generador congruencial, separa unos y torsión en los duales planares y
reimplementa la SNF local 2-ádica en `Z_(2)`, reconstruye la matriz
triangular en la base `y_S`, rehace el espectro, el exponente y el orden, y
contrasta cada fila con la fórmula del anillo de grupo. No importa el paquete
ni usa coma flotante.

En `v2.17.0` (esquema `auditoria-circuitos-fp/recibo-v217`) se añaden tres
secciones: `cono_isotropo` (89), `holonomia_gadgets` (90) y
`matroide_dual` (91). El verificador autónomo reimplementa la aritmética de
polinomios sobre \(\mathbb F_p\), el mcd de las restricciones, la raíz
cuadrada modular por Tonelli–Shanks, la forma normal de Smith cíclica con
el determinante de permutaciones y la representación dual por el núcleo de
la incidencia, sin importar el paquete.

En `v2.18.0` (esquema `auditoria-circuitos-fp/recibo-v218`) se añaden seis
secciones: `interseccion_conicas` (92), `red_gadgets` (93),
`autodualidad` (94), `cono_cuadratico` (95), `holonomia_red` (96) y
`matroide_ortogonal` (97). El verificador autónomo reimplementa el solucionador
por subespacios del plano proyectivo y la resultante de Sylvester con la
reducción módulo \(t^p-t\), el mcd de menores maximales junto con las
holonomías de árbol, la dualidad de Tutte con los rangos en todos los
subconjuntos de aristas, el recuento proyectivo por inclusión–exclusión con
\([d]_p\), la factorización de menores y la determinante apilada con los
ciclos fundamentales, sin importar el paquete.

En `v2.19.0` (esquema `auditoria-circuitos-fp/recibo-v219`) se añaden tres
secciones: `cristalografia` (98), `gauss_bonnet` (99) y `aureo` (100). El
verificador autónomo reimplementa el polinomio ciclotómico por división
exacta de \(x^n-1\), la cota \(\phi(n)\le d\) con matrices compañeras y
potencias enteras, la curvatura discreta y la homología por forma normal de
Smith, y la aritmética exacta en \(\mathbb Z[\varphi]\) con la
exponenciación modular de \(N=F^2\), sin importar el paquete.

En `v2.20.0` (esquema `auditoria-circuitos-fp/recibo-v220`) se añaden tres
secciones: `anchura_afin` (101), `conicas_afines` (102) y `flujo_tutte`
(103). El verificador autónomo reimplementa el rango lineal del bloque
residual y el censo de anchura con su exponente de Ax–Katz, la tabla de
cónicas afines por rangos y símbolo de Legendre junto con los censos y el
criterio de unicidad, y la inclusión–exclusión de flujos por el
complemento con la dimensión \(\operatorname{rango}(B_F)=|V|-c(F)\), sin
importar el paquete. Las tres reimplementaciones se contrastan por
igualdad estructural con los módulos del paquete.

Un cambio de un byte en el recibo invalida el hash y produce `RC 1`. Un
cofactor, una rama, un testigo `.wtns` o una dimensión alterados se detectan
aunque el recibo se reselle con un `sha256` nuevo, porque las identidades,
las congruencias y la reparseación se comprueban directamente.

## 105. Hipótesis revisadas

* **H_ZK_1 (refutada).** “Rango jacobiano completo implica unicidad global.”
  Falso: \(x^2-1\) sobre \(\mathbb F_{101}\) tiene dos raíces y derivada
  \(2x\neq0\) en ambas. El rango completo solo descarta una familia local;
  no descarta otras componentes.
* **H_ZK_2 (refutada).** “Una dirección nula implica colisión.” Falso por el
  término de segundo orden; véase la sección 3.
* **H_ZK_3 (ajustada).** “Enumerar un dominio finito certifica unicidad.”
  Cierto solo respecto del dominio enumerado. Para afirmar unicidad sobre
  \(\mathbb F_p\) sin enumerar hace falta un certificado algebraico, como los
  de las secciones 6 y 7.
* **H_ZK_4 (certificada).** “Una base de Gröbner reducida \([x_i-a_i]\)
  certifica unicidad global sin enumerar.” Cierto: el ideal es maximal y su
  variedad es un punto. Se valida con \(p=1000003\).
* **H_ZK_5 (refutada en su forma tangente, certificada como colisión).**
  “La dirección tangente de la cónica \(u^2+v^2=1\) en \((1,0)\) produce una
  recta de soluciones.” Falso: \(Q(d,d)=d_v^2\not\equiv0\). La colisión
  existe, pero en otra componente: el corte \(u=0\) da \(v=\pm1\).
* **H_ZK_6 (ajustada).** “\(\det J(w^*)\not\equiv0\) es necesario para un
  levantamiento único.” No: es suficiente para unicidad módulo \(p^e\), pero
  cuando el determinante se anula puede haber varias soluciones módulo
  \(p^2\), como los \(101\) testigos \((101t,101t)\) de \(x^2=0,\ y-x=0\).
* **H_ZK_7 (certificada con frontera).** “La insatisfacibilidad de un sistema
  R1CS puede certificarse sin re-ejecutar Buchberger.” Cierto cuando
  \(1\in I\): basta exhibir \(h_i\) con \(\sum_i h_i f_i=1\). El recíproco
  no vale; un sistema sin raíces en \(\mathbb F_p\) pero con raíces en una
  extensión no tiene certificado de Nullstellensatz, como \(x^2-2\) sobre
  \(\mathbb F_{101}\).
* **H_ZK_8 (certificada con frontera).** “La pertenencia al ideal y al radical
  puede certificarse con identidades verificables por multiplicación.” Cierto
  para el ideal con \(g=\sum_i h_i f_i\), y para el radical con
  \(1=\sum_i h_i f_i+h_t(1-tg)\) en \(\mathbb F_p[x,t]\). Un punto \(w\) con
  \(f_i(w)=0\) y \(g(w)\neq0\) refuta ambas pertenencias. La frontera es
  `no_decidido`: sin identidad ni contraejemplo en \(\mathbb F_p\), no se
  afirma la negación, porque podría haber un punto en una extensión.
* **H_ZK_9 (certificada con frontera).** “Un jacobiano singular produce una
  obstrucción lineal en \(p^2\) o una ramificación cuadrática en \(p^3\).”
  Cierto en el sentido preciso de la sección 14: la compatibilidad de
  \(Ju=-c\) decide la existencia de levantamiento a \(p^2\), con testigo dual
  cuando falla, y la condición \(Jv=-\frac{F(w^*+pu)}{p^2}\) decide la
  ramificación a \(p^3\). El caso \(x^2-p^2a\) se reduce a \(t^2=a\). La
  enumeración de \(t\) está acotada; fuera del límite el estado es
  `presupuesto_agotado`.
* **H_ZK_10 (certificada con frontera).** “Un `.r1cs` binario de iden3 puede
  auditarse de extremo a extremo sin confiar en Circom.” Cierto para la
  estructura del formato, la satisfacción del testigo, la colisión exhibida y
  la unicidad enumerada sobre \(\{0,1\}^n\). La frontera es doble: el parser
  valida la forma, no la semántica del programa fuente; y la unicidad
  booleana enumerada no se extiende a \(\mathbb F_p^n\). Las colisiones sobre
  BN254 se exhiben, no se buscan por enumeración.
* **H_ZK_11 (certificada con frontera).** “La dimensión de
  \(\mathbb F_p[x]/I\) certifica unicidad global sin enumerar.” Cierto: el
  criterio de potencias puras decide si el cociente es finito, la base
  estándar da su dimensión exacta y \(\dim=1\) implica que el ideal es
  maximal con un único punto racional. La frontera es el coste de la base
  estándar (`LIMITE_BASE_ESTANDAR`) y la necesidad de que \(G\) sea una base
  de Gröbner completa; `dimension_positiva` no es una dimensión contada, sino
  el fallo del criterio de finitud.
* **H_ZK_12 (certificada con frontera).** “Un testigo `.wtns` v2 puede
  auditarse contra el `.r1cs` sin confiar en snarkjs, y `LessThan` sin
  restricciones booleanas admite una colisión por desbordamiento modular.”
  Cierto: el parser estricto más \(w_0=1\), `nWitness == nWires`,
  \((Aw)\circ(Bw)=Cw\pmod p\) valida el testigo; el par
  \((out,a,b)=(1,0,1)\) y \((1,p-8,0)\) exhibe la colisión. La frontera es que
  la comprobación es estructural y de satisfacción, no una prueba de
  *soundness* del protocolo; y la colisión es una instancia concreta, no una
  caracterización de todos los desbordamientos posibles.
* **H_ZK_13 (certificada con frontera).** “Los operadores de multiplicación
  clasifican la salida de un ideal cero-dimensional sin enumerar
  \(\mathbb F_p^k\).” Cierto: las matrices \(M_{x_j}\), su conmutatividad, el
  polinomio mínimo y el gcd con \(\lambda^p-\lambda\) determinan si la salida
  es constante, única o ambigua, y la dimensión de Krull exacta cubre el caso
  positivo-dimensional. La frontera es el tamaño de la base estándar y el
  grado máximo 8 para extraer raíces; por encima, el certificado se detiene
  con presupuesto agotado en lugar de inventar raíces.
* **H_ZK_14 (certificada con frontera).** “La eliminación por bloques
  certifica qué parte del fallo sobrevive al blindaje de las entradas.”
  Cierto para las dos composiciones: la variante vulnerable elimina los bits
  y deja los anuladores de rango junto con la ambigüedad de `out`; la
  blindada fija `out = (a < b)` en los 64 pares. La frontera es que la
  variante blindada se certifica por especializaciones exactas, no por una
  base de eliminación global, y que 64 pares cubren solo tres bits.
* **H_ZK_15 (certificada con frontera).** “La traza de Dickson detecta el
  radical de Jacobson sin enumerar \(\mathbb F_p^k\).” Cierto sobre cuerpos
  perfectos: \(\dim\operatorname{Jac}(A)=d-\operatorname{rango}(T)\), y el
  certificado separa la raíz doble nilpotente de la bifurcación semisimple
  con proyectores ortogonales. La frontera es la dimensión del álgebra
  (acotada a 16) y la extracción de raíces del mínimo (grado máximo 8); por
  encima, el certificado se detiene en lugar de inventar una descomposición.
* **H_ZK_16 (certificada con frontera).** “La equivalencia de frontera se
  decide por doble inclusión de ideales de eliminación.” Cierto para los
  pares tratados: ambas inclusiones se acompañan de cofactores y un fallo
  produce un testigo separador. La frontera es que la igualdad de clausura
  no es igualdad de esquemas; por eso `is_zero` se distingue por
  especialización, no por la sola base de frontera.
* **H_ZK_17 (certificada con frontera).** “La saturación \(I:f^\infty\)
  puede certificarse con exponente mínimo y cofactores explícitos.” Cierto
  por Rabinowitsch: la base aumentada con \(1-tf\) se elimina y cada
  generador saturado lleva \(f^{r}h=\sum_i c_i f_i\). La frontera es el
  presupuesto `LIMITE_EXPONENTE_SATURACION = 64`; fuera de él no se publica
  una saturación parcial.
* **H_ZK_18 (certificada con frontera).** “La función y la multiplicidad de
  Hilbert–Samuel se leen de la base `grlex`.” Cierto cuando la ventana de
  estabilización se localiza dentro de las cotas; \(e=r!\operatorname{lc}(HP)\)
  es entero y coincide con \(\dim R/I\) en dimensión 0. La frontera son
  `LIMITE_MONOMIOS_HILBERT` y `LIMITE_GRADO_HILBERT`: al superarlas el estado
  es `presupuesto_agotado`.
* **H_ZK_19 (certificada con frontera).** “La intersección, la descomposición
  y la pertenencia al radical se certifican por eliminación de bloques y
  Rabinowitsch.” Cierto para los casos tratados: la intersección se extrae
  del bloque \(tI+(1-t)J\), la descomposición reproduce \(I\) para \(m=1\),
  y \(x-1\in\sqrt{\langle(x-1)^2\rangle}\setminus I\) con \(r=2\). La frontera
  es la dimensión 0 para el radical exacto y la lista finita de exponentes
  para la descomposición.
* **H_ZK_20 (certificada con frontera).** “Las sizigias de los S-polinomios
  detectan restricciones redundantes y la poda conserva los invariantes.”
  Cierto para Num2Bits(3) y Mux1: se exhiben 3 y 13 sizigias, se elimina el
  generador añadido y se conservan \(I\), \(\dim\), \(HP\) y \(e\). La
  frontera es que el conjunto exhibido no se afirma como base mínima de todo
  el módulo de sizigias, y que la poda solo garantiza irredundancia respecto
  de la pertenencia a ideales.
* **H_ZK_21 (certificada con frontera).** “La descomposición primaria por la
  variable de salida y la resolución truncada pueden certificarse sin
  enumerar \(\mathbb F_p^k\).” Cierto bajo la hipótesis de separación de la
  salida (\(m_s\) se descompone por completo y \(q_0=1\)): las componentes
  \(Q_i=I+\langle P_i^{k_i}\rangle\) reconstruyen \(I\) por doble inclusión
  con cofactores, cada radical es idempotente y la aditividad
  \(e(R/I)=\sum_i e(R/Q_i)\) se mide. En los casos BN254 se obtiene
  \(2=1+1\) para la bifurcación y \(2=2\) para la raíz doble. Las segundas
  sizigias anulan a las primeras componente a componente y la poda no
  aumenta su número. La frontera es que el mínimo de la salida debe partirse
  en \(\mathbb F_p\) (grado máximo 8) y que \(S_2\) son las sizigias de las
  primeras sizigias, no una base mínima del módulo homológico completo.
* **H_ZK_22 (certificada con frontera).** “La poda algebraica de un `.r1cs`
  binario conserva el ideal, el testigo y los invariantes de Hilbert.” Cierto
  para el fixture lineal: se elimina la quinta restricción, el `.r1cs`
  reemitido reparsea con 4 restricciones, ambas bases coinciden, \(HP\) y
  \(e=1\) se conservan, el `.wtns` satisface ambos sistemas y la frontera es
  equivalente. La frontera es que la poda no minimiza cables, no reduce el
  coste del testigo y no demuestra que el `.r1cs` provenga de un programa
  Circom correcto; el parser valida forma y satisfacción, no *soundness*.
* **H_ZK_23 (certificada con frontera).** “La anulación de
  \(H_1(K_\bullet(F))\) certifica que \(F\) es una sucesión regular y que
  el ideal es intersección completa; la fibra de Noether conserva la
  multiplicidad cuando la proyección es plana.” Cierto para los casos
  medidos: `num2bits3_podado_bn254` tiene \(\dim H_1=0\), \(c=\operatorname{codim}=4\)
  e `es_interseccion_completa=True`; `no_koszul_bn254` tiene
  \(\dim H_1=1\) y exhibe \(s=(z,-y)\notin K_2\). En las fibras planas
  \(e_{\text{fibra}}=e_{\text{global}}\) (\(1=1\) y \(2=2\)); en las tres
  fronteras no planas la multiplicidad cae o falta la finitud. La frontera
  es que el criterio se refiere a la sucesión declarada, no a otra base del
  mismo ideal, y que la planitud se mide en \(u_0\), no se decide para toda
  la proyección.
* **H_ZK_24 (certificada con frontera).** “La ambigüedad de salida de un
  `.r1cs` binario puede decidirse algebraicamente y, si existe, sintetizar
  un `.wtns` válido con otra salida.” Cierto para los dos fixtures `IsZero`:
  el vulnerable admite \(w_{\mathrm{out}}\in\{0,1\}\) y se emite un
  `.wtns` forjado que reparsea y satisface el mismo `.r1cs`; el blindado
  tiene \(m_{\mathrm{out}}=s-1\), un único valor y cero forjas. La frontera
  es que la forja es una demostración controlada sobre fixtures propios, que
  la decisión depende de que el eliminador y su base de Gröbner cierren
  dentro del presupuesto, y que nada de esto prueba *soundness* del circuito
  fuente ni de un zk-SNARK.
* **H_ZK_25 (certificada con frontera).** “El lugar discriminante de Noether
  separa los puntos de fibra plana de los puntos donde la planitud se rompe.”
  Cierto para los casos medidos: con \(\Delta(u_0)\ne0\) la fibra es cero
  dimensional y de multiplicidad constante (\(e=1\) o \(e=2\) según el
  fixture); con \(\Delta(u_0)=0\) se observa \(\dim I_{u_0}>0\)
  (`is_zero_blindado`, `mux1_sin_booleano`) o un salto \(e:1\to2\)
  (`ramificacion_nilpotente`). La frontera es que \(\Delta\) depende del
  conjunto libre \(U\) y del orden de bloques \(W>U\) elegidos; no es un
  invariante del ideal. Cuando \(\Delta\) es constante no hay lugar singular
  sobre \(\mathbb F_p\) y se declara frontera en lugar de fabricar una tabla.
* **H_ZK_26 (certificada con frontera).** “Un `IsZero` vulnerable se puede
  blindar constructivamente añadiendo un cable inverso, y dos módulos se
  pueden componer conservando o destruyendo la unicidad según su blindaje.”
  Cierto para los fixtures: el blindaje con \(w_{\mathrm{in}}=0\) y
  \(w_{\mathrm{in}}=7\) certifica `seguro_unico` con 0 forjas, y la cadena de
  dos `IsZero` vulnerables sigue siendo `vulnerable_forjable` mientras la de
  dos blindados es `seguro_unico`. La frontera es que el blindaje exige las
  restricciones \(w_{\mathrm{out}}^2=w_{\mathrm{out}}\) y
  \(w_{\mathrm{in}}w_{\mathrm{out}}=0\) ya presentes; el caso
  \((w_{\mathrm{in}},w_{\mathrm{out}})=(0,0)\) se rechaza. La composición es
  relativa a una frontera y a una salida declaradas, y hereda el presupuesto
  de Buchberger del auditor binario.
* **H_ZK_27 (certificada con corrección y frontera).** “El jacobiano formal
  decide la suavidad de Zariski de \(V(I)\), construye
  \(\operatorname{Sing}(I)=I+I_{n-d}(J_F)\) y distingue la no-planitud de la
  singularidad.” Cierto para los tres fixtures: `num2bits3_podado` tiene
  \(d=0\), 8 puntos lisos y \(\operatorname{Sing}=\langle1\rangle\);
  `is_zero_blindado` tiene \(d=1\), dos puntos lisos con \(\dim T_x=1\) y
  \(\operatorname{Sing}=\langle1\rangle\); `raiz_doble_nilpotente` tiene
  \(d=0\) pero \(\dim T_x=1\) en \(x=1\) y
  \(\operatorname{Sing}=\langle x-1\rangle\). La corrección es que el punto
  \((0,1,0,1)\) de `is_zero_blindado` es **liso**, no singular: el
  discriminante de Noether \(w_{\mathrm{in}}\) detecta la fibra no plana
  \(w_{\mathrm{in}}=0\), no el lugar singular. La frontera es que la
  igualdad \(\dim T_x=d\) se mide en puntos racionales de \(\mathbb F_p\), no
  en \(\overline{\mathbb F_p}\), y que los menores se calculan para la
  presentación declarada del ideal.
* **H_ZK_28 (certificada con frontera).** “Una cadena de \(k\ge2\) módulos
  R1CS propaga el blindaje: basta un eslabón vulnerable para hacer forjable
  toda la cadena, y solo blindar todos los eslabones la sella.” Cierto para
  las seis cadenas de tres `IsZero`: todos vulnerables da
  `vulnerable_forjable` con salida \(\{0,1\}\), 5 cables y una forja; todos
  blindados da `seguro_unico` con salida \(\{1\}\), 8 cables y cero forjas;
  cada cadena con un único eslabón vulnerable (primero, central o último)
  vuelve a ser `vulnerable_forjable` con 7 cables y una forja completa; la
  frontera inconsistente se rechaza con `RC 1`. La frontera es que las
  cadenas son homogéneas y lineales, que la forja es una demostración
  controlada sobre fixtures propios, y que la composición no prueba
  *soundness* del circuito fuente ni de un zk-SNARK.
* **H_ZK_29 (certificada con frontera).** “El cono tangente exacto da la
  multiplicidad de Samuel y distingue el engrosamiento nilpotente de la
  singularidad con varias ramas, y el diferencial decide si la proyección es
  etale o verticalmente ramificada.” Cierto en los cuatro fixtures: el
  `IsZero` podado tiene cono trivial (\(\mu=1\), 1 rama, etale); la raíz
  doble tiene \(\mu=2\), 1 rama y jacobiano nulo
  (`engrosamiento_nilpotente`); el cruce nodal tiene \(\mu=2\), 2 ramas y
  núcleo vertical de dimensión 1; el `IsZero` blindado separa un punto etale
  de uno no etale. La frontera es que el cono se calcula en puntos racionales
  y para la base de generadores declarada; la multiplicidad es grado de
  Hilbert–Samuel en dimensión positiva; y el recuento de ramas solo se
  certifica como grado del radical en dimensión 0.
* **H_ZK_30 (certificada con frontera).** “Un DAG R1CS con abanico puede
  componerse de forma determinista, diagnosticarse por módulo y sellarse con
  un corte mínimo de máscaras.” Cierto en los dos diamantes: el vulnerable
  tiene culpables \(\{2\}\), corte \(\{2\}\) y estado `sellado`; el seguro
  tiene culpable local \(\{3\}\) pero corte vacío, culpable `enmascarado` y
  estado `seguro_sin_corte`. La frontera es que los culpables son
  vulnerabilidades locales del módulo aislado, que el corte se busca con la
  semántica \(w_{\mathrm{out}}=w_{\mathrm{testigo}}\), que el abanico solo se
  admite en las fuentes y que un ciclo o un destino repetido se rechazan en
  lugar de repararse.
* **H_ZK_31 (certificada con frontera).** “La conservación de energía de una
  red se certifica con Tellegen–Joule; omitir la disipación produce energía
  fantasma y el colapso de tensión se detecta por la multiplicidad de la
  fibra.” Cierto en la red de tres nudos: la rama sellada es
  cero-dimensional de multiplicidad 1 y Tellegen reduce a cero; la rama sin
  Joule tiene dimensión 1 y admite \((V,I,P+1)\). El colapso normal es
  etale y el crítico tiene \(\mu=2\) y núcleo vertical 1. La frontera es que
  la red es lineal y de tres nudos, la simetría trifásica se certifica con
  una raíz cúbica en \(\mathbb F_p\) (no sobre los reales) y la identidad de
  Tellegen se comprueba en la base declarada.
* **H_ZK_32 (certificada con frontera).** “Una micro-red R1CS que omite la
  ecuación de fuente permite forjar la potencia de carga sin violar las
  restricciones.” Cierto: la variante vulnerable admite \(P_{\text{load}}=0\)
  con el 100 % de las restricciones satisfechas y balance fantasma 6; la
  variante blindada es `seguro_unico`. La frontera es que la forja se busca
  con el eliminador de salida y el testigo físico declarado, no se prueba
  *soundness* del circuito ni del SNARK que lo envuelva.
* **H_ZK_33 (certificada con frontera).** “Minimizar la disipación de Joule
  bajo KCL equivale a imponer KVL; omitir KVL abre corrientes circulantes y
  la curva de carga reactiva bifurca en silla-nodo.” Cierto en la malla de
  cuatro nudos: el rango de \(B^{\mathsf T}\) y el aumentado coinciden, la
  malla sellada es cero-dimensional de multiplicidad 1 y sin KVL aparecen
  dos circulantes que suben la potencia a 45 y 47. La curva regular tiene
  dos raíces simples y la crítica una raíz doble con \(\mu=2\) y núcleo
  vertical 1. La frontera es que la malla es lineal y de cinco aristas, los
  circulantes se exhiben para dos ciclos concretos y la bifurcación se mide
  en los cuatro puntos declarados, no en toda la curva.
* **H_ZK_34 (certificada con frontera).** “Un flujo de malla R1CS que omite
  las ecuaciones de ciclo permite forjar la potencia con una corriente
  circulante que respeta KCL y los cuadrados.” Cierto: la variante
  vulnerable admite \(\delta=(1,1,1,1,0)\) con el 100 % de las
  restricciones satisfechas, potencia 45 y disipación extra 10; la blindada
  es `seguro_unico` con salida 35. La frontera es que el testigo forjado es
  el que encuentra el auditor con los cables declarados y el presupuesto de
  Buchberger, no se prueba *soundness* del circuito y la multiplicidad 4
  depende de las variables auxiliares \(S_e\).
* **H_ZK_35 (certificada con frontera).** “La equivalencia Δ–Y de Kennelly
  reduce el triángulo a la estrella con la misma disipación; sellar Kennelly
  fija el triángulo y omitirlo deja dos grados de libertad.” Cierto: la base
  de Gröbner de \(I_K\) tiene tres términos principales coprimos, las nueve
  entradas \(TN-DM\) y la forma de potencia se anulan sobre el ideal, el
  modelo sellado es cero-dimensional de multiplicidad 1 y el vulnerable
  tiene dimensión 2. La forja \((6,6,6)\) conserva \(S=18\) y las corrientes,
  cambia \(T\) de 9 a 12, la potencia de 106 a 112 y la identidad
  \(SR_a-R_{ab}R_{ca}\) de \(0\) a \(-9\). La frontera es que todo se decide
  en \(\mathbb F_p\), no sobre los reales; no se prueba que toda forja de la
  familia viole la identidad y la regularidad \(S_\Delta\) se mide en los
  tres puntos declarados.
* **H_ZK_36 (certificada con frontera).** “Una condensación Δ–Y R1CS que
  fija la suma de productos pero omite Kennelly permite forjar la potencia.”
  Cierto: el modelo vulnerable admite
  \((g_{ab},g_{bc},g_{ca})=(1/2,1/2,1/2)\) con el 100 % de las restricciones
  satisfechas, potencia 331 y diferencia 225; el sellado es `seguro_unico`
  con salida 106. La frontera es que el testigo forjado es el que encuentra
  el auditor con los cables declarados y el presupuesto de Buchberger, no se
  prueba *soundness* del circuito y la multiplicidad 7 depende de los tres
  productos y del inverso auxiliares.

* **H_ZK_37 (certificada con frontera).** “La factorización de
  Symanzik–Kirchhoff separa el determinante interior del complemento de
  Schur, y la dualidad plana de Whitney intercambia pesos por inversos; la
  resonancia aparece exactamente cuando \(\tau\equiv0\pmod p\).” Cierto:
  \(K_4\) tiene 16 árboles, \(\det L_{II}=8\), \(g_{\text{eff}}=2\) y
  \(8\cdot2=16\); con pesos \((1,\dots,6)\), \(132\cdot139/33=556\); \(K_4\)
  es autodual, el dual del prisma es \(K_5\) menos una arista y el doble dual
  recupera el prisma; \(\tau=16\) hace resonar \(p=2\) con dimensión 2 y el
  primo de BN254 es regular con dimensión 0. La frontera es que todo se
  decide sobre \(\mathbb Q\) y \(\mathbb F_p\), los grafos son pequeños y la
  dualidad se certifica con sistemas de rotación declarados, no para
  cualquier presentación plana.
* **H_ZK_38 (certificada con frontera).** “Una red K4 de Schur sin Bézout
  sobre \(L_{II}\) permite una familia de corrientes fantasma invisibles en
  los puertos.” Cierto: la variante vulnerable admite \(t=1\) y \(t=0\) con
  el 100 % de las restricciones satisfechas, \(\det=0\), núcleo \((1,1)\),
  imagen de puertos \((0,0)\) y potencia 0, mientras la frontera
  \((V_0,V_1,I_{01},\texttt{det})\) permanece fija. La variante sellada es
  `schur_no_singular` con \(\det=8\), nulidad 0, multiplicidad 1 y
  certificado de Bézout. La frontera es que la pertenencia de Bézout se
  decide por coincidencia normalizada o envolvente lineal, no con una base
  de Gröbner de veinte variables, y no se prueba *soundness* del SNARK que
  envuelva el circuito.

## 106. Fronteras

No se resuelve el problema general de contar soluciones de un sistema
polinomial sobre \(\mathbb F_p\). No se prueba *soundness* de un zk-SNARK.
No se formaliza en Lean 4. No se usan `float`, reloj ni red; la fiabilidad
\(R_G(p)\) se calcula como polinomio exacto sobre \(\mathbb Q\), no por
muestreo ni simulación.
Cuando el método no decide, el recibo lo dice con `no_decidido` y explica
qué evidencia falta.

En particular, la obstrucción lineal en \(p^2\) no equivale a
insolubilidad sobre \(\mathbb Z_p\): solo descarta los levantamientos de
primer orden desde \(w^*\). La ramificación en \(p^3\) se enumera para
\(p^r\le20000\); por encima de ese límite no se publica un recuento
inventado. La pertenencia al radical certificada por Rabinowitsch puede
requerir polinomios grandes, y el recibo no impone una cota de grado en
familias generales.

La dimensión del cociente se certifica a partir de una base de Gröbner
completa. Si el cálculo de Buchberger agota `MAX_PASOS_GROEBNER`, no hay
dimensión que publicar: el estado es `presupuesto_agotado`. Si la base es
completa pero falta una potencia pura, el estado es `dimension_positiva`; no
es una dimensión contada ni una negación de unicidad, sino el fallo del
criterio de finitud. La cota de la base estándar es 200000 monomios.

El `.wtns` se valida estructuralmente y contra el `.r1cs`: primo, número de
cables, constante \(w_0=1\) y satisfacción \((Aw)\circ(Bw)=Cw\). Un archivo
bien formado de otro circuito con el mismo número de cables y primo pasaría
el parser pero fallaría la satisfacción. Nada de esto demuestra que el
`.r1cs` provenga de un programa Circom correcto. La colisión del comparador
es una instancia explícita de desbordamiento modular, no una clasificación
completa de todos los testigos maliciosos.

La dimensión de Krull se enumera para \(k\le20\) variables y la extracción de
raíces se limita a grado 8; ambos límites son cotas de presupuesto, no
afirmaciones matemáticas. La eliminación por bloques depende de que
Buchberger termine dentro de `max_pasos = 200000`; si no, el estado es
`presupuesto_agotado`. En la composición blindada no se publica una base de
eliminación global: la unicidad es un certificado por pares sobre
\(\{0,\dots,7\}^2\), y no se extrapola a enteros mayores ni a otros
comparadores.

El certificado de Jacobson se limita a álgebras de dimensión \(d\le16\) y a
factores del polinomio mínimo de grado \(\le8\); la traza de Dickson decide
el radical sobre \(\mathbb F_p\), pero la construcción explícita de
idempotentes no se extiende a anillos no reducidos de dimensión arbitraria.
La equivalencia de frontera se limita a 14 variables y a las bases de
eliminación que Buchberger pueda calcular: la doble inclusión certifica
igualdad de clausura de Zariski, no igualdad de esquemas ni de coste de
testigo. Las especializaciones que separan `is_zero` son evidencia adicional,
no una clasificación de todos los esquemas de un gadget.

La intersección `H_ZK_19` depende de que la base del ideal de bloques cierre
dentro del presupuesto. La descomposición certifica el menor exponente de la
lista declarada \((1,2,3)\), no la ausencia de exponentes mayores. El radical
exacto se limita a dimensión 0 y a \(p\ge3\); fuera de ese caso se rechaza en
lugar de publicar una base parcial. El Nullstellensatz fuerte busca \(r\) hasta
`LIMITE_EXPONENTE_RADICAL = 64`: agotar la cota no demuestra \(g\notin\sqrt I\).

Las sizigias `H_ZK_20` se generan a partir de los S-polinomios de la base
reducida; el certificado verifica que cada tupla se anula, pero no afirma que
sea una base mínima de todo el módulo. La poda elimina generadores redundantes
de mayor a menor índice y conserva el ideal y los invariantes de Hilbert, pero
no minimiza el grado de las restricciones restantes ni el coste del testigo.
La invariancia se mide sobre la ventana de Hilbert declarada; si la ventana no
estabiliza dentro de las cotas, el estado es `presupuesto_agotado`.

La descomposición primaria `H_ZK_21` depende de que el polinomio mínimo de la
salida se descomponga por completo en \(\mathbb F_p\) (\(q_0=1\)) y de que la
salida separe las componentes; si no, el certificado se rechaza en lugar de
publicar una descomposición parcial. El grado del mínimo se limita a 8 y el
radical de cada componente a dimensión 0. La intersección se certifica por
cofactores, pero no se afirma que las \(Q_i\) sean irredundantes entre sí ni
que la descomposición sea única. Las segundas sizigias son las de cada primera
sizigia por separado: el complejo truncado no se presenta como resolución
libre mínima ni como cálculo de \(\operatorname{Tor}\).

La poda binaria `H_ZK_22` conserva el ideal y los invariantes, pero puede
dejar restricciones de grado alto y no reduce el número de cables ni el coste
del testigo. La igualdad de ideales se certifica con \(w_0-1\) y depende de que
Buchberger cierre dentro de `max_pasos`; si no, no se emite el `.r1cs` podado.
El `.sym` solo aporta etiquetas: no se valida contra un programa fuente. Un
`.wtns` estructuralmente válido de otro circuito con el mismo número de cables
y primo falla la satisfacción, pero nada prueba que el `.r1cs` sea la
traducción fiel de un circuito Circom.

La homología de Koszul `H_ZK_23` se refiere a la sucesión de generadores
declarada. \(H_1=0\) y \(c=\operatorname{codim}I\) certifican intersección
completa para esa sucesión; no identifican si otra base del mismo ideal es
regular ni descomponen \(I\) en componentes primarias. La reducción módulo
\(K_2\) usa bases de Gröbner de módulos y división exacta: si Buchberger
agota `MAX_PASOS_GROEBNER`, no se publica una dimensión parcial. La fibra de
Noether se especializa en un \(u_0\) concreto; la independencia algebraica de
\(U\) no implica planitud global, y la coincidencia de multiplicidades se
mide en ese punto. Los casos no planos se publican como tales, sin
extrapolar la conservación de \(e\).

La auditoría binaria `H_ZK_24` decide ambigüedad **relativa a las variables
públicas fijadas** por el `.wtns` de entrada y a la variable de salida
declarada. El eliminador \(m_{\mathrm{out}}\) se calcula con la base de
Gröbner del ideal residual; si el presupuesto se agota, el caso se rechaza en
lugar de publicar una clasificación. La forja es una demostración controlada
sobre los fixtures `IsZero` del propio corpus: exhibe un segundo testigo
válido, pero no constituye un ataque a un circuito de terceros, no cuantifica
la dificultad de encontrarlo en general y no prueba *soundness* del sistema
R1CS ni del zk-SNARK que lo use. La validación del `.wtns` solo comprueba
forma, coherencia con el `.r1cs` y satisfacción; no valida la procedencia
Circom del artefacto.

El lugar discriminante `H_ZK_25` se calcula respecto de un conjunto libre
\(U\) concreto y de la base de bloques \(W>U\). Otro \(U\) independiente y
maximal puede producir otro \(\Delta\); el polinomio publicado no es
invariante del ideal y no se presenta como el discriminante canónico de la
proyección. La independencia algebraica y la finitud genérica se deciden por
las potencias puras de la base; si faltan, el conjunto se rechaza. Cuando
\(\Delta\) es constante no existe lugar singular sobre \(\mathbb F_p\) y se
declara frontera. La clasificación de una fibra se mide en el punto
\(u_0\) concreto y no se extrapola a todo el lugar.

El blindaje `H_ZK_26` supone que el circuito de entrada ya contiene las
restricciones \(w_{\mathrm{out}}^2=w_{\mathrm{out}}\) y
\(w_{\mathrm{in}}w_{\mathrm{out}}=0\); si no, se rechaza. El levantamiento
con \(w_{\mathrm{in}}=0\) solo es válido cuando \(w_{\mathrm{out}}=1\). La
composición identifica cables de dos módulos concretos mediante union-find,
exige que los testigos coincidan en la frontera y coloca la salida en el
cable 1. Su clasificación es relativa a esa salida y a las públicas
declaradas; hereda el presupuesto de Buchberger del auditor binario y no es
una prueba de *soundness* del R1CS ni de un zk-SNARK.

El cono tangente `H_ZK_29` se calcula en el punto racional medido y con los
generadores declarados; otro punto exige recalcular la traslación. La
multiplicidad de Samuel es el grado del cono solo en dimensión 0; en
dimensión positiva se publica como crecimiento asintótico y no como número
de puntos. El recuento de ramas se certifica como grado del radical
únicamente cuando el cono es cero-dimensional; en otro caso se marca
`num_ramas_certificado = False` y no se presenta como exacto. La lectura
`etale` o `ramificado_vertical` es relativa a la proyección declarada en
`vars_base`, no una propiedad global del morfismo ni una equivalencia de
esquemas.

El DAG `H_ZK_30` fusiona cables por nombre o índice dentro de cada módulo y
exige una sola fuente por cable de destino; el abanico solo se admite en las
fuentes. Un destino repetido, una autoreferencia, un cable constante en la
frontera o un ciclo de módulos se rechazan; no se reordena el DAG para
repararlos. Los `culpables` son vulnerabilidades locales del módulo aislado
y no una propagación de la explotabilidad global. El `corte_minimo` se busca
sobre esos culpables con la semántica \(w_{\mathrm{out}}=w_{\mathrm{testigo}}\),
así que puede no ser mínimo para otra familia de blindajes. Un culpable
puede quedar `enmascarado` porque las variables públicas ya fijan la salida,
no porque el módulo se haya parcheado.

El polinomio de Tutte `H_ZK_39` se calcula por contracción–delección exacta
con memoización canónica sobre multigrafos pequeños; no hay algoritmo
polinómico ni evaluación para grafos grandes. Los duales se certifican solo
para los cinco pares con sistema de rotación declarado, de modo que la
dualidad de Whitney no decide la planaridad de una presentación arbitraria.
Las evaluaciones estructurales y el polinomio de flujos se contrastan por
fuerza bruta hasta \(K_4\) y \(p=5\); no se extrapolan a primos grandes.

Los flujos en R1CS `H_ZK_40` usan trece cables y seis aristas. La
pertenencia de Bézout se decide por coincidencia normalizada o envolvente
lineal exacta, una comprobación suficiente y conservadora, no una base de
Gröbner de trece variables. La forja exhibida mata una arista y conserva
las cuatro KCL, pero no se prueba *soundness* del circuito ni se cubren
topologías con puentes, donde todo flujo sería nulo. El `.wtns` forjado se
valida por reparseo y satisfacción, no por procedencia Circom.

La identidad `H_ZK_74` se publica para gráficas **conexas** con el calibre
contado como \(c(G)\). Con \(c>1\) la reducción correcta es por componente
—cada una aporta su propia torsión— y el auditor rechaza en lugar de
extrapolar la fórmula. Los primos medidos son seis (hasta \(13\)); la
identidad es válida para todo primo, pero el recibo solo publica lo que
calcula, así que no se afirma nada sobre primos mayores sin nueva medición.
El corolario \(k_p\le v_p(\tau)\) es una desigualdad de números enteros, no
una afirmación sobre la estructura del grupo p-primario completo: no se
distingue \(\mathbb Z/4+\mathbb Z/4\) de \(\mathbb Z/2+\mathbb Z/8\), ambos con
\(k_2=2\) y \(v_2(4\cdot4)=4\).

La igualdad de grupos críticos entre duales `H_ZK_75` se mide en dos pares
propios y un par autodual trivial. No se certifica para presentaciones planas
arbitrarias: la dualidad de Whitney garantiza el orden de \((1,1)\), y la
coincidencia del retículo completo se publica como hallazgo de esta clase, no
como teorema sobre todos los pares planos. El contraejemplo pata/\(C_9\) solo
muestra que el orden no determina el grupo; no clasifica todas las gráficas
con \(\tau=9\).

El exponente frente a las rotaciones `H_ZK_76` es una coincidencia medida en
\(4/5\) sólidos, refutada en el tetraedro. No hay demostración ni mecanismo
propuesto, y el cociente \(3\) se publica como dato, no como explicación. Los
órdenes de rotación son constantes declaradas \((12,24,24,60,60)\), no se
recalculan desde los generadores del grupo de simetría.

La dualidad calibre–obstrucción `H_ZK_77` se mide en las once gráficas
conexas del corpus y seis primos. Que toda ley sea necesaria para un objetivo
alcanzable es inmediato; la equivalencia con el criterio de Smith solo se
publica cuando todos los factores invariantes son libres de cuadrados. En
los otros ocho casos el auditor informa la discrepancia en lugar de venderla
como decisión. La familia de objetivos es la declarada —coordenadas de Smith
\(c\,e_i\) con \(1\le c\le6\)—, no todo \(\mathbb Z^{n-1}\): la ceguera está
demostrada para \(p^2\mid d_i\) con el testigo \(b=p\,U^{-1}e_i\), pero el
recuento de discrepancias es el de esa familia y no un teorema de densidad.
No se decide satisfacibilidad de un R1CS real con este certificado ni se
afirma que las leyes agoten las obstrucciones no lineales del circuito.

Dos fronteras medidas sobre el código de `v2.19.0`–`v2.20.0`. La primera es de método:
`decidir` certifica colisiones por direcciones de segundo orden nulo, de modo
que cubre familias afines; una familia cuadrática genuina como \(x^2=y^2\) en
\(p=11\), con \(21\) soluciones, se queda en `no_decidido`. No hay falso
positivo —el auditor nunca emite `colision` sin testigo construido—, pero la
completitud simbólica no está demostrada: la separación efectiva la da la
enumeración acotada, exponencial en el número de variables. La segunda es de
lectura: la torsión que se certifica aquí es \(H_1\), la de la forma normal de
Smith de la matriz de frontera o de gadgets. Un espacio puede tener \(H_1=0\) y
\(\pi_1\neq1\); la esfera de homología de Poincaré, con \(\pi_1=2I\) y
\(H_1=0\), es el ejemplo canónico. Ninguna salida del repositorio autoriza por
tanto a decir «libre de torsión topológica»: autoriza a decir «\(H_1\) sin
torsión». La extensión a \(\pi_1\) exigiría una presentación del 2-esqueleto y
un certificado de no abelianización, que aquí no existe. Ambos resultados
negativos, con su reproducción exacta, están en
`docs/publicaciones/2026-12-09_fronteras_exactas.md`.

## 107. Frontera de modelado: \(\mathbb F_p\), lift entero y `Quot` (H_DOS_COMPLEJOS)

Esta sección fija una frontera de vocabulario, no un resultado nuevo.

### 107.1 Cuerpo finito frente a retículo entero

Sea \(A\) una matriz de incidencia 0/1 o firmada. Sobre \(\mathbb F_p\),
\(A\) define una aplicación lineal entre espacios vectoriales y su
conúcleo \(\operatorname{coker}(A\bmod p)\) es libre: no hay torsión que
leer. Solo se publican el rango \(r\), la nulidad \(n-r\) y la redundancia
\(m-r\). Los factores invariantes \(d_1\mid\cdots\mid d_r\), su parte de
torsión y los primos resonantes \(p\mid d_i\) pertenecen al **lift entero**
`Z` (`H_ZK_71`, `H_ZK_81`). Afirmar «torsión en \(\mathbb F_p\)» es un
error de categoría; un cálculo modular no decide la existencia de una
preimagen entera.

### 107.2 El eje `Quot` es una decisión de modelado

El eje `Quot` de un hipergrafo \(H=(V,E)\) es la homología del complejo de
Stanley–Reisner \(\Delta(H)\) cuyas no-caras mínimas son exactamente las
aristas de \(E\). Un circuito R1CS o una traza no traen ese hipergrafo de
serie: hay que declarar qué subconjuntos son conflictos mínimos. Sin esa
declaración explícita, la homología es una analogía de modelado, no un
teorema sobre el circuito.

El dual de Alexander \(\Delta^*=\{\sigma\subseteq V: V\setminus\sigma\notin\Delta\}\)
tiene como caras los complementos de transversales (hitting sets); sus
no-caras mínimas son los transversales mínimos. La dualidad combinatoria
\(\widetilde H_i(\Delta;\mathbb Z)\cong\widetilde H^{\,n-i-3}(\Delta^*;\mathbb Z)\)
conserva los primos de torsión, con el corrimiento de grado que impone la
UCT. Por tanto cobertura por transversales y conflicto por independientes
son dos lecturas del mismo complejo, no dos invariantes independientes.

### 107.3 Contrato tipado y perfil de torsión

El dato mínimo es `(modo, Sub, Quot)` con `modo ∈ {"Fp", "Z"}`. En `Quot`
se define
\[
 \mathrm{torsion\_profile}[p][i]
 = \beta_i(\Delta;\mathbb F_p)-\beta_i(\Delta;\mathbb Q).
\]
Por la UCT,
\(\beta_i(\mathbb F_p)-\beta_i(\mathbb Q)=t_i(p)+t_{i-1}(p)\), donde
\(t_i(p)\) es el número de sumandos cíclicos \(p\)-primarios de
\(H_i(\Delta;\mathbb Z)\): el salto detecta presencia y número de sumandos
por grado adyacente, pero **no** distingue \(\mathbb Z/p\) de
\(\mathbb Z/p^k\). El exponente exige la SNF entera de la frontera firmada
por grado. Esta frontera se llama `H_DOS_COMPLEJOS`; el falsador con una
tabla 0/1 real (`H_PROYECCION_TIPADA`) queda estacionado hasta que exista
tal traza. Los testigos mínimos ya contrastados son Fano
(\(\Delta_{\mathrm{lat}}=\{2,3\}\), \(\Delta_{\mathrm{hom}}=\varnothing\)),
\(\mathbb{R}P^2\) (\(\Delta_{\mathrm{lat}}=\{3\}\),
\(\Delta_{\mathrm{hom}}=\{2\}\)) y el par de ledger `pool_bilateral` /
`doble_entrada` (torsión \(\mathbb Z/2\) frente a obstrucción libre).
