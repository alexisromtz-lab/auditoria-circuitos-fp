# S1a: colisión modular de `LessThan(64)` en Goldilocks

## El gadget

`LessThan(64)` compara `a < b` descomponiendo la diferencia

\[
a + 2^{64} - b = \sum_{i=0}^{64} 2^i b_i
\]

en 65 bits booleanos. La salida se ata con `out + b_64 = 1`.

En Goldilocks,

\[
p = 2^{64} - 2^{32} + 1 = 18446744069414584321 = \texttt{0xffffffff00000001},
\]

la constante se pliega:

\[
2^{64} \equiv 2^{32} - 1 \pmod p.
\]

La ecuación que impone el circuito es, por tanto,

\[
a + (2^{32} - 1) - b \equiv \sum_{i=0}^{64} 2^i b_i \pmod p.
\]

## La colisión

Público:

\[
a = 0,\qquad b = 2^{32} - 1 = 4294967295,\qquad out = 1.
\]

Dos testigos privados distintos:

| Testigo | Bits | Suma entera | Suma mod `p` | `bit_64` |
|---|---|---:|---:|---:|
| `w` | todos 0 | 0 | 0 | 0 |
| `w'` | 1 en posiciones `0` y `32..63` | `p` | 0 | 0 |

`w'` es exactamente la descomposición binaria de `p` en 65 bits. Como
`p < 2^{64}`, su bit 64 es 0. Ambos testigos:

- cumplen las 65 restricciones booleanas,
- cumplen la ecuación de campo (`0 ≡ p ≡ 0 (mod p)`),
- cumplen `out + b_64 = 1`,
- comparten el mismo vector público `(a, b, out) = (0, 2^32 - 1, 1)`.

El modelo tiene `k_int = 0`: no impone el levantamiento entero
`Σ 2^i b_i = a + 2^64 - b` sobre `Z`, solo la ecuación de campo. Por eso
la descomposición no canónica de `0` como `p` es aceptada.

## Por qué falla la soundness

`Num2Bits(65)` es único solo si

\[
2^{65} \le p.
\]

Goldilocks cumple `p < 2^{65}`, así que hay dos enteros de 65 bits
distintos, `0` y `p`, con el mismo residuo. Un campo de 64 bits no puede
alojar una descomposición de 65 bits sin una restricción adicional.

## Arreglos posibles

1. Añadir la restricción de levantamiento entero (un `k_int >= 1`) o un
   carry explícito que fuerza la suma canónica.
2. Comparar con `n <= 63` bits en Goldilocks.
3. Mover el gadget a un campo con `p > 2^{65}` (BN254, BLS12-381).
4. Rango-acotar las entradas y usar una comparación que no dependa de una
   descomposición de 65 bits.

## Reproducción

```sh
python3 -B goldilocks_lessthan64/lessthan64_goldilocks.py --check
python3 -B recibos.py --check
python3 -B sellar_entrega.py --check
```

El recibo `RECIBOS_S1A.json` contiene el circuito, el par de testigos y
el `sha256` canónico. `ENTREGA_S1A.json` fija los hashes de los archivos.

## Alcance

Esto es un modelo R1CS mínimo y autocontenido del gadget. No afirma que
un circuito de producción concreto sea explotable: la pregunta es si el
gadget usa 65 bits sobre Goldilocks y si impone o no el levantamiento
entero. La respuesta se lee en el propio circuito, con `k_int`.

Sin `float`, sin red y sin reloj.
