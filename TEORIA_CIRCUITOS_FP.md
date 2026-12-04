# Teoría de circuitos R1CS sobre \(\mathbb F_p\)

Este documento fija las definiciones, las proposiciones que el código
certifica y las fronteras que el código no cruza. La versión es `0.1.0`.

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
\((1)(-1)=-1\neq0\). La recta \( (1+t,1-t)\) no está contenida en la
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

## 6. Búsqueda incompleta de colisiones cuadráticas

Sin dominio acotado, para \(d_{\tan}>0\) se calcula una base del núcleo de
\(J^{\mathrm{priv}}(w)\). Se prueban los vectores de la base y sus sumas
por pares. Si alguno cumple la condición de segundo orden de la sección 3,
se exhibe una colisión. Si ninguno la cumple, el resultado es
`no_decidido`: no se afirma unicidad ni inexistencia.

## 7. Hensel univariado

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

## 8. Recibo y verificación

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
* los dos certificados de Hensel.

Un cambio de un byte en el recibo invalida el hash y produce `RC 1`.

## 9. Hipótesis revisadas

* **H_ZK_1 (refutada).** “Rango jacobiano completo implica unicidad global.”
  Falso: \(x^2-1\) sobre \(\mathbb F_{101}\) tiene dos raíces y derivada
  \(2x\neq0\) en ambas. El rango completo solo descarta una familia local;
  no descarta otras componentes.
* **H_ZK_2 (refutada).** “Una dirección nula implica colisión.” Falso por el
  término de segundo orden; véase la sección 3.
* **H_ZK_3 (ajustada).** “Enumerar un dominio finito certifica unicidad.”
  Cierto solo respecto del dominio enumerado. Para afirmar unicidad sobre
  \(\mathbb F_p\) hay que enumerar todo \(\mathbb F_p^{n_{\mathrm{priv}}}\),
  lo que solo es viable en tamaño acotado.

## 10. Fronteras

No se resuelve el problema general de contar soluciones de un sistema
polinomial sobre \(\mathbb F_p\). No se prueba *soundness* de un zk-SNARK.
No se formaliza en Lean 4. No se usan probabilidades, `float`, reloj ni red.
Cuando el método no decide, el recibo lo dice con `no_decidido` y explica
qué evidencia falta.
