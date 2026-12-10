# Dos fronteras exactas: una factorización que no existe y una forja que no se ve

### Nota de investigación sobre `v2.19.0` (`H_ZK_96`, `H_ZK_98`–`H_ZK_100`)

**Two exact boundaries** — a pendant factorization that does not exist and a
forgery the tangent space cannot see.

Esta nota no añade hitos ni cambia ningún certificado: registra dos
resultados negativos obtenidos con aritmética entera exacta sobre el código
de `v2.19.0`, y la frontera que ambos imponen. Se escriben porque evitan dos
afirmaciones falsas: una ley de factorización que es tentadora y no se
cumple, y una lectura del certificado de torsión que confunde \(H_1\) con
\(\pi_1\).

Todo lo que sigue usa solo `int` y `fractions.Fraction`; no hay `float`, ni
red, ni reloj.

---

## 1. La factorización que no existe

`H_ZK_96` certifica la ley

\[
\tau \;=\; \operatorname{mcd}\bigl\{\,|w_{\text{colgante}}|\cdot|\delta|\,\bigr\}
\]

sobre los menores maximales adaptados a cada árbol de expansión y su cuerda:
`torsion = D_r = mcd de los menores r x r`, con `r = V` (red no plana) y
`r = V - 1` (red plana). El barrido de 720 redes da `720/720` en
\(\tau = D_r\) y `680/680` en el factor colgante (las 40 redes planas son
exactamente el régimen \(r = V - 1\)).

La tentación es multiplicar en vez de tomar `mcd`:

\[
\tau \;\overset{?}{=}\; \tau_{\text{núcleo}}\cdot\prod_{e\ \text{colgante}} w_e .
\]

**Es falsa.** El contraejemplo mínimo tiene tres vértices y dos aristas.
Sea el camino \(0 - 1 - 2\) con pesos
\(\alpha = (1, 2)\), \(\beta = (1, 1)\); la matriz de gadgets \(E\times V\)
es

\[
M=\begin{pmatrix}1&1&0\\0&1&2\end{pmatrix}.
\]

Los tres menores \(2\times 2\) valen \(1, 2, 2\), luego
\(\Delta_2 = \operatorname{mcd}(1,2,2) = 1\) y la forma normal de Smith es
\((1,1)\), es decir \(\tau = 1\). El producto de los pesos de las hojas es
\(1\cdot 2 = 2\). Por tanto

\[
\tau = 1 \;\neq\; 2 = \prod_{\text{hojas}} w_e .
\]

No hace falta ningún grafo exótico: el árbol más pequeño que no es una
arista ya refuta la identidad. El mismo fallo aparece en 235 de 500 grafos
aleatorios con colgantes (semilla fija, pesos en \(\{\pm1,\pm2,\pm3\}\)): la
ley multiplicativa no es una cuestión de casos raros.

### Por qué falla, exactamente

La eliminación de una hoja parece un argumento de bloques: si la columna
del vértice hoja tiene una sola entrada \(a\), uno espera
\(\operatorname{coker} M \cong \operatorname{coker} M'' \oplus
\mathbb{Z}/a\). Eso exige que la fila de la arista colgante sea un
**sumando directo**, es decir que no tenga otras entradas no nulas. En
\(M\) la fila de la primera arista es \((1,1,0)\): la entrada \(1\) de la
columna del padre impide desacoplar. El bloque triangular solo existe
cuando el peso colgante divide a la entrada del padre, y eso no se cumple
en general.

Lo único cierto, para **cualquier** matriz entera de rango \(r\), es el
teorema de Smith:

\[
\Delta_r \;=\; d_1 d_2 \cdots d_r \;=\; \tau .
\]

Es decir, la ley `torsion_igual_D_r` del barrido no podía fallar: es un
teorema, no un hallazgo empírico. Lo valioso de `H_ZK_96` es la otra mitad,
la que sí es falsable: que el `mcd` de los menores **adaptados al árbol**
(cofactor \(=\) peso colgante \(\times\) defecto) coincida con \(\Delta_V\)
en las 680 redes de rango completo. Esa parte se sostiene; su
multiplicación, no.

---

## 2. La forja que el jacobiano no ve

El camino rápido de `decidir` emite `colision` solo cuando encuentra una
dirección nula de **segundo orden nulo**: una dirección \(d\) con
\(J\,d = 0\) y \((A d)(B d) = 0\) en cada restricción. Eso certifica
familias afines \(w + t d\). Las familias cuadráticas genuinas quedan
fuera, aunque existan colisiones evidentes.

Tríada mínima, con \(u = y^2\) como variable auxiliar
(\(u\) evita el producto de dos incógnitas, que R1CS no admite):

| familia | circuito | \(p=11\) | \(p=13\) | BN254 |
|---|---|---|---|---|
| cono anisótropo | \(x^2 = 5y^2\) | `colision`, 21 | `unico_global`, 1 | `no_decidido` |
| cono isótropo | \(x^2 = -y^2\) | `unico_global`, 1 | `colision`, 25 | (no aplica) |
| punto grueso | \((x-3)^2 = 0\) | `unico_global`, 1 | `unico_global`, 1 | `no_decidido` |
| bifurcación real | \(x^2 = y^2\) | `colision`, 21 | `colision`, 25 | `no_decidido` |

Los recuentos son exactos y coinciden con la teoría sin enumerar el campo:

- \(x^2 = k y^2\) con \(k \neq 0\) tiene \(1\) solución si \(k\) no es
  residuo cuadrático y \(2p-1\) si lo es (dos rectas que comparten el
  origen). Para \(p=11\): \((5/11)=1\) y \((-1/11)=-1\); para \(p=13\):
  \((5/13)=-1\) y \((-1/13)=1\).
- \((x-x_0)^2 = 0\) tiene una sola solución en todo cuerpo, con
  multiplicidad \(2\) y nulidad jacobiana \(1\): es un punto grueso, no una
  forja.

### Lo que el experimento sí demuestra

1. **No hay falso positivo.** En las cuatro filas y en los dos primos
   pequeños el auditor nunca emite `colision` sin exhibir un segundo testigo.
   La degradación es honesta: `no_decidido`.
2. **El camino simbólico es incompleto, no incorrecto.** Devolvió
   `no_decidido` incluso en \(x^2 = y^2\) con \(p=11\), donde hay \(21\)
   soluciones y la colisión es trivial. Un certificado de sonoridad que
   solo cubre familias afines deja fuera el caso cuadrático genérico.
3. **La enumeración acotada sí separa.** Con dominio completo y
   \(p^3 \le 200000\) la decisión es exacta: anisótropo \(\to\)
   `unico_global`; escindido \(\to\) `colision`; punto grueso \(\to\)
   `unico_global`. Es un certificado, pero exponencial.

### Sobre el primo de BN254

La corrección es importante y se verifica por el criterio de Euler, sin
enumerar \(2^{254}\): para
\(p_{\text{BN254}} = 21888242871839275222246405745257275088548364400416034343698204186575808495617\)
se tiene \(p \equiv 1 \pmod 4\) y \(p \equiv 2 \pmod 5\), luego
\((-1/p) = 1\) y \((5/p) = -1\). En BN254 el cono anisótropo es
\(x^2 = 5y^2\); usar \(x^2 + y^2 = 0\) daría dos rectas racionales y una
colisión real.

### Consecuencia de diseño para `--mapa-determinacion`

Si el mapa de determinación debe ser un certificado y no un linter, el
camino simbólico tiene que cubrir el caso cuadrático: parametrizar la
familia (o certificar unicidad por una ecuación de norma / resultante), en
lugar de limitarse a direcciones de segundo orden nulo. La enumeración
exacta queda como respaldo para primos pequeños, nunca como método
principal.

---

## 3. Frontera declarada: \(H_1\) no es \(\pi_1\)

El certificado de torsión del corpus es **homológico**: forma normal de
Smith sobre la matriz de frontera o de gadgets, es decir
\(\tau = |H_1|_{\text{torsión}}\). Un espacio puede tener \(H_1 = 0\) y
\(\pi_1 \neq 1\): el ejemplo canónico es la esfera de homología de Poincaré,
con \(\pi_1 = 2I\) (grupo binario icosaédrico, perfecto, de orden 120) y
\(H_1 = 0\).

Por tanto ninguna salida de este repositorio autoriza a decir «libre de
torsión topológica» sin más: autoriza a decir «\(H_1\) sin torsión». La
extensión a \(\pi_1\) exigiría una presentación del 2-esqueleto y un
certificado de no abelianización, que hoy no existe aquí. Queda anotado
como límite, no como resultado.

---

## Reproducción

Todo se comprueba con el paquete instalado en `src/`, sin dependencias:

```python
import sys
sys.path.insert(0, "src")
from auditoria_fp.holonomia_red import _informe_rango

# contraejemplo: tau = 1, producto de pesos de hoja = 2
info = _informe_rango("camino3", 3, [(1, 0), (2, 1)], (1, 2), (1, 1))
print(info["snf"], info["torsion"], info["D_r"]["mcd"])   # [1, 1] 1 1

# tríada: el cono necesita u = y^2 como variable auxiliar
from auditoria_fp.colisiones import decidir

def cono(p, k):
    return {"p": p, "n_vars": 4, "n_pub": 1, "witness": [1, 0, 0, 0],
            "restricciones": [
                {"A": [0, 0, 1, 0], "B": [0, 0, 1, 0], "C": [0, 0, 0, 1]},
                {"A": [0, 1, 0, 0], "B": [0, 1, 0, 0], "C": [0, 0, 0, k % p]}]}

dominio = {1: list(range(11)), 2: list(range(11)), 3: list(range(11))}
print(decidir(cono(11, 10))["nivel"])            # no_decidido
print(decidir(cono(11, 10), dominio)["nivel"])   # unico_global
print(decidir(cono(11, 1), dominio)["nivel"])    # colision
```

El código de la nota es el de `v2.19.0`; no se modificó ningún módulo para
escribirla.
