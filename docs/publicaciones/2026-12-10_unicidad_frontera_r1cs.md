# La unicidad en la frontera de Chevalley–Warning es un gadget de inversión

### Nota de investigación sobre `v2.20.0` (`H_ZK_101`, `H_ZK_102`)

**Uniqueness at the Chevalley–Warning boundary** — the 24 singleton circuits
of the census are R1CS inversion gadgets, and the phenomenon disappears for
\(p\ge7\).

Esta nota no añade hitos ni cambia ningún certificado. Registra una
clasificación exacta de los \(24\) circuitos con un único testigo que
aparecen en el censo de `H_ZK_101`, la reduce a una identidad de dos formas
lineales y la contrasta con los mismos \(5^6\) circuitos sobre otros primos.
Todo usa solo `int` y `fractions.Fraction`; no hay `float`, ni red, ni reloj.

---

## 1. El dato

`H_ZK_101` recorre \(5^6=15\,625\) circuitos con \(m=2\) restricciones,
\(n_{\mathrm{priv}}=3\) y una biblioteca de cinco filas sobre
\(\mathbb F_5\). El censo certifica \(24\) circuitos con exactamente un
testigo privado y

\[
\min \delta_{\mathrm{rango}} = 1
\]

entre ellos: la unicidad nunca cae en la zona \(\delta_{\mathrm{rango}}<0\),
como exige Chevalley–Warning. Lo que el certificado no dice es *qué son*
esos \(24\) circuitos. Al inspeccionarlos, todos tienen la misma firma:

\[
m_2=2,\qquad m_1=0,\qquad \operatorname{rango}(M_{\mathrm{lin}})=0,
\qquad \delta=\delta_{\mathrm{rango}}=1 .
\]

Ninguno tiene una ecuación lineal. Los dos constraints son genuinamente
cuadráticos.

## 2. La clasificación

Los \(24\) circuitos son, salvo permutación de variables, orden de los dos
constraints y orientación de cada factor, el sistema

\[
x_i x_j = x_k,\qquad x_k\,(1+x_1+x_2+x_3)=1 .
\]

Es decir: la multiplicación \(x_ix_j=x_k\) seguida de la inversa
\(x_k\cdot s=1\) con \(s=1+x_1+x_2+x_3\). La comprobación es exhaustiva
sobre los \(24\): los \(24\) caen en la familia

\[
\bigl\{x_ix_j-x_k,\; x_k(1+x_1+x_2+x_3)-1\bigr\}
\]

con \(\{i,j,k\}=\{1,2,3\}\), en las dos orientaciones de la inversa
—\(x_k\cdot s\) y \(s\cdot x_k\)— y en los dos órdenes de los constraints.
No hay ningún otro patrón.

## 3. Por qué \(p=5\)

Eliminando \(x_k=x_ix_j\) en el gadget canónico,

\[
x_ix_j\,(1+x_i)(1+x_j)=1 .
\]

Con \(u=1+x_i\), \(v=1+x_j\),

\[
u(u-1)\,v(v-1)=1 .
\]

El número de soluciones es el número de pares del conjunto de valores
\(V_p=\{t(t-1):t\in\mathbb F_p\}\) cuyo producto es \(1\). La tabla exacta
es:

| \(p\) | \(V_p\) | soluciones del gadget |
|---|---|---|
| \(3\) | \(\{0,2\}\) | \(1\) |
| \(5\) | \(\{0,1,2\}\) | \(1\) |
| \(7\) | \(\{0,2,5,6\}\) | \(4\) |
| \(11\) | \(\{0,1,2,6,8,9\}\) | \(12\) |
| \(13\) | \(\{0,2,3,4,6,7,12\}\) | \(12\) |
| \(17\) | \(\{0,2,3,4,5,6,8,12,13\}\) | \(12\) |
| \(19\) | \(\{0,1,2,4,6,11,12,14,15,18\}\) | \(12\) |
| \(23\) | \(\{0,2,3,6,7,10,12,17,18,19,20,21\}\) | \(20\) |

En \(p=5\), \(V_5=\{0,1,2\}\) y el único producto \(1\) es \(1\cdot1\);
de ahí la unicidad. En \(p=3\) también hay un único producto,
\(2\cdot2=4=1\), pero por una razón distinta: \(1\notin V_3\). En \(p=7\)
y \(p=11\) el gadget ya tiene \(4\) y \(12\) soluciones.

## 4. El contraste con el censo

El mismo censo de \(5^6\) circuitos, con la misma biblioteca de cinco filas
y las mismas variables privadas, da:

| \(p\) | circuitos con un único testigo |
|---|---|
| \(3\) | \(144\) |
| \(5\) | \(24\) |
| \(7\) | \(0\) |
| \(11\) | \(0\) |
| \(13\) | \(0\) |

En \(p=3\) los \(144\) incluyen los \(24\) del patrón canónico y \(120\)
más con otras factorizaciones: por ejemplo
\(x_1x_2=x_3\), \(x_1(1+x_1+x_2+x_3)=1\), que reduce a
\(x_1(1+x_1)(1+x_2)=1\), no a \(u(u-1)v(v-1)=1\). La unicidad en la
frontera no es un fenómeno estable en \(p\).

## 5. Conexión con `H_ZK_102` y la conjetura

`H_ZK_102` certifica que una cónica afín tiene un único punto racional
exactamente en el cono anisótropo \(x^2-r y^2=0\) con \((r/p)=-1\). Es el
análogo geométrico de grado \(2\): una forma norma cuyo único cero es el
origen. El gadget de inversión es el análogo R1CS: un sistema de dos
cuadráticas cuyo único testigo es \(x_k=1/s\).

La conexión tentadora —y falsa— es atribuir la unicidad al primo áureo
\(5\) y a \((5/p)\). El mecanismo medido no es el símbolo de Legendre:
\(p=3\) también tiene un único testigo con un valor set distinto, y
\(p=5\) funciona porque \(1\in V_5\) con un único par, no porque
\(\varphi\notin\mathbb F_5\). La conjetura correcta es más modesta:

> **Conjetura (unicidad en \(\delta=1\)).** Un circuito de dos cuadráticas
> en tres variables privadas, sin parte lineal, tiene un único testigo
> exactamente cuando la eliminación de la variable producto lo reduce a
> \(L_1L_2=1\) con \(L_1,L_2\) formas lineales y el producto de sus
> conjuntos de valores tiene un único par inverso.

Es falsable en tres direcciones:

1. **Más primos.** El censo \(5^6\) en \(p=13\) da \(0\) únicos, como
   predice la tabla (el gadget canónico ya tiene \(12\) soluciones); si en
   otro primo apareciera alguno, la reducción a \(u(u-1)v(v-1)=1\) no
   agotaría las factorizaciones.
2. **\(n_{\mathrm{priv}}=4\).** La frontera \(\delta=1\) con cuatro
   variables debería admitir gadgets de dos inversiones encadenadas; el
   recuento de únicos debería factorizar sobre dos conjuntos de valores.
3. **Una lineal.** Si se añade una ecuación lineal independiente
   (\(m_1=1\)), la unicidad deja de ser un accidente aritmético: un
   sistema lineal de rango \(3\) ya tiene un único testigo para todo
   \(p\). La conjetura solo habla de \(m_1=0\).

## 6. Lo que no se decide

No se afirma que todo circuito con un único testigo sea un gadget de
inversión: la clasificación es exhaustiva para \(5^6\) circuitos con
\(m=2\) restricciones, \(n_{\mathrm{priv}}=3\), biblioteca de cinco filas y
coeficientes en \(\{0,1\}\). Fuera de ese dominio la conjetura queda
`no_decidido`. Tampoco se usa el censo de \(p=3\) para reabrir
`H_ZK_101`: el certificado sigue siendo el de \(p=5\), y los recuentos de
\(p=3,7,11,13\) son medidas de esta nota, no leyes del recibo.

La única conexión que se publica como segura es negativa: la unicidad de
`H_ZK_101` **no** se explica por el símbolo de Legendre \((5/p)\). El
primo \(5\) aparece por el conjunto de valores de \(t(t-1)\), no por la
escisión de \(\mathbb Z[\varphi]\).
