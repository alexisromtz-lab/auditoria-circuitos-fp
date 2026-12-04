# Teoría de circuitos R1CS sobre \(\mathbb F_p\)

Este documento fija las definiciones, las proposiciones que el código
certifica y las fronteras que el código no cruza. La versión es `0.4.0`.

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

## 16. Recibo y verificación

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
* los circuitos binarios: reparsea `.r1cs` y `.sym`, reconstruye el circuito
  denso, recomputa los generadores, verifica la colisión o enumera el dominio
  booleano, y comprueba la identidad de implicación.

El verificador acepta el esquema `v1` (`0.1.0`), el esquema `v2` (`0.2.0`),
el esquema `v3` (`0.3.0`), el esquema `v4` (`0.4.0`) y el esquema `v5`
(`0.5.0`). En `v2` exige las secciones `algebra` y `hensel_multivariado`; en
`v3`, además, `nullstellensatz`; en `v4`, además, `implicacion` y
`obstruccion_p_adica`; en `v5`, además, `circuitos_binarios`.
Un cambio de un byte en el recibo invalida el hash y produce `RC 1`. Un
cofactor o una rama alterados se detectan aunque el recibo se reselle con un
`sha256` nuevo, porque las identidades y las congruencias se comprueban
directamente.

## 17. Hipótesis revisadas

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

## 18. Fronteras

No se resuelve el problema general de contar soluciones de un sistema
polinomial sobre \(\mathbb F_p\). No se prueba *soundness* de un zk-SNARK.
No se formaliza en Lean 4. No se usan probabilidades, `float`, reloj ni red.
Cuando el método no decide, el recibo lo dice con `no_decidido` y explica
qué evidencia falta.

En particular, la obstrucción lineal en \(p^2\) no equivale a
insolubilidad sobre \(\mathbb Z_p\): solo descarta los levantamientos de
primer orden desde \(w^*\). La ramificación en \(p^3\) se enumera para
\(p^r\le20000\); por encima de ese límite no se publica un recuento
inventado. La pertenencia al radical certificada por Rabinowitsch puede
requerir polinomios grandes, y el recibo no impone una cota de grado en
familias generales.
