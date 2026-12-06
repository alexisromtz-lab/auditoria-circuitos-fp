# Cuando la topología no se ve en el testigo

### Resonancia de Schur y condensación Δ–Y sobre R1CS binario (`v1.9.0`, `H_ZK_35`–`H_ZK_38`)

**When topology hides from the witness** — Schur resonance and Δ–Y condensation over binary R1CS.

---

## TL;DR

Dos circuitos aritméticos pueden aceptar **exactamente el mismo `.wtns` público** y, sin embargo, representar redes físicas distintas. En `v1.9.0` se certifican dos familias de vulnerabilidad con aritmética 100 % exacta (solo `int`, `Fraction` y `F_p`; cero `float`, cero red, cero reloj):

1. **Condensación Δ–Y sin las ecuaciones de Kennelly.** El triángulo sellado disipa `P = 106`; el triángulo forjado `(1/2, 1/2, 1/2)` satisface el 100 % del R1CS y disipa `P = 331` (ΔP = 225).
2. **Resonancia modular de Schur.** Si `det(L_II) ≡ 0 (mod p)`, el complemento de Schur deja de ser invertible. Las corrientes fantasma del núcleo `(1,1)` no cambian las tensiones ni las corrientes de frontera, pero destruyen la unicidad del estado interno. El sello correcto es un **certificado cuadrático de Bézout** `det · invd = 1`.

La auditoría es reproducible con un verificador autónomo: `RC 0` para el circuito sellado, `RC 1` ante un solo byte mutado (incluso resellando el hash) y `RC 2` para la variante vulnerable.

---

## Resumen en español

### 1. El problema: el testigo no determina la red

Sea un R1CS binario sobre `F_p` con cables `w`. Cada restricción es una ecuación cuadrática `(A·w)(B·w) = C·w`. Un testigo satisface el circuito cuando anula todas las restricciones. El punto ciego clásico es confundir **satisfacibilidad del testigo** con **unicidad del modelo físico**:

- un testigo puede cumplir todas las ecuaciones y, aun así, corresponder a una red topológicamente distinta;
- dos redes no isomorfas pueden compartir la misma frontera pública;
- el estado interno puede tener un grado de libertad no observable (corrientes que circulan sin cambiar nada medible).

`v1.9.0` mide ese grado de libertad de forma exacta y lo separa en dos mecanismos independientes.

### 2. `H_ZK_35`–`H_ZK_36`: condensación Δ–Y y el salto `106 → 331`

La identidad de Kennelly–Kron afirma que una estrella de tres conductancias `(g_a, g_b, g_c)` es equivalente, en su frontera, al triángulo cuyas conductancias son

```
g_ab = g_a g_b / (g_a + g_b + g_c)
g_bc = g_b g_c / (g_a + g_b + g_c)
g_ca = g_c g_a / (g_a + g_b + g_c)
```

La estrella canónica `(2/3, 1, 1/3)` produce el triángulo `(1/3, 1/6, 1/9)`, con potencia disipada `P = 106`. Si el circuito **omite** las tres ecuaciones de Kennelly y solo conserva la suma común `S = 18`, el triángulo `(1/2, 1/2, 1/2)` satisface el mismo sistema con la misma frontera y disipa `P = 331`.

| Variante | Restricciones | `P` | dim Krull | multiplicidad | Veredicto |
|---|---:|---:|---:|---:|---|
| Sellada (Kennelly completa) | 8 | 106 | 0 | 1 | `RC 0`, `seguro_unico` |
| Sin Kennelly (solo suma) | 5 | 331 | 3 | 7 | `RC 2`, `vulnerable_forjable` |

El auditor no confía en el comentario del circuito: resuelve los cables por nombre en el `.sym`, verifica el testigo original, reduce cada forma de Kennelly módulo una base de Gröbner exacta, mide dimensión y multiplicidad, sintetiza el `.wtns` forjado y comprueba que **también** satisface el `.r1cs` al 100 %.

### 3. `H_ZK_37`–`H_ZK_38`: resonancia de Schur

El teorema del árbol matricial factoriza el determinante del laplaciano ponderado `L = D - A` de un grafo conexo como

```
det(L) = det(L_II) · g_eff
```

donde `L_II` es el bloque interior y `g_eff` la conductancia efectiva entre los puertos. En el tetraedro `K4` con puertos `B = {0,1}` e interior `I = {2,3}`:

```
L_II = [ g02+g12+g23      -g23      ]
       [     -g23      g03+g13+g23  ]

det(L_II) = (g02+g12+g23)(g03+g13+g23) - g23²
```

Si el circuito **no** impone `det(L_II) ≠ 0`, existe una familia de testigos con `det = 0`. La variante resonante usa `V2 = 1 + t`, `V3 = t` y conductancias `g = (1, -1, 1, 1, -1, 1)`:

- `det = 0`, rango de `L_II` = 2, nulidad = 1;
- núcleo `(1, 1)`: las corrientes fantasma no alteran la frontera `(V0, V1, I01, det)`;
- dos testigos resonantes distintos, ambos con **0 fallos R1CS**;
- el estado interno `(V2, V3, I02, I03, I12, I13)` sí difiere.

El sello correcto es un certificado cuadrático de Bézout: un cable `invd` con la restricción `det · invd = 1`. Entonces `det` es invertible para **todo** testigo, el complemento de Schur es no singular, la fibra interior es etale (`nulidad 0`, multiplicidad 1) y el auditor devuelve `RC 0`.

| Variante | Restricciones | `det` | rango `L_II` | nulidad | fibra | Veredicto |
|---|---:|---:|---:|---:|---|---|
| Sellada (Bézout) | 13 | 8 | 2 | 0 | dim 0, mult 1 | `RC 0`, `schur_no_singular` |
| Sin Bézout | 12 | 0 | 2 | 1 | dim 1 | `RC 2`, `vulnerable_resonancia_schur` |

### 4. Por qué importa

- **ZKP / zk-SNARKs:** un circuito que no fija la topología admite testigos alternativos con la misma declaración pública. La malleabilidad no es del proof system, es del **modelo**.
- **Auditoría de hardware y redes:** la potencia disipada o el estado interno pueden cambiar sin que la frontera observable lo delate.
- **Ingeniería inversa de circuitos:** `P = 106` vs `P = 331` es una firma medible de que faltan las ecuaciones de Kennelly.

### 5. Reproducción exacta

```sh
# 1. Generar el recibo y el verificador autónomo
python3 -B auditoria_fp.py --generar

# 2. Auditoría Δ–Y (H_ZK_36)
python3 -B auditoria_fp.py --auditar-estrella-triangulo-r1cs red.r1cs \
    --sym red.sym --wtns red.wtns

# 3. Auditoría de Schur (H_ZK_38)
python3 -B auditoria_fp.py --auditar-simanzik-whitney-r1cs red.r1cs \
    --sym red.sym --wtns red.wtns

# 4. Verificación independiente y mutación
python3 -B auditoria_fp.py --verificar
python3 -B auditoria_fp.py --mutacion
python3 -B verificar_circuito_autonomo.py

# 5. Suite completa
python3 -B -m unittest discover -s tests
```

Códigos de salida: `0` = íntegro y sellado; `1` = artefacto inválido o mutado; `2` = vulnerabilidad demostrada (resonancia o forja).

### 6. Digests reales de `v1.9.0`

| Artefacto | SHA-256 |
|---|---|
| commit `main` | `20a8f9c45f17b69ee9ca186f2985d9a17b9079cb` |
| `RECIBO_CIRCUITO_FP.json` | `5ce6985f75b24c5be5d82f71543c02a75dfca603bb55485284b1ccc884d2424d` |
| `verificar_circuito_autonomo.py` | `d4a78e23a45fb933206066e3c73b84c605ca75ce74a3998010d68f085c515fdb` |
| hash interno del recibo | `eff26b1c570ca2189b12ea63c10191cc47bd581eee20674d0937b96bebdf5f5a` |
| tamaño del recibo | 2 072 360 bytes |
| suite | 991 pruebas, `OK` |

El recibo es determinista: dos emisiones consecutivas producen bytes idénticos. El campo `sha256` excluye su propio valor, por eso el hash del archivo y el hash interno difieren.

---

## English summary

### The blind spot: a witness does not determine the network

A binary R1CS over `F_p` constrains wires `w` by quadratic equations `(A·w)(B·w) = C·w`. Satisfying every equation is not the same as pinning down the physical model. Two non-isomorphic networks can share the same public boundary, and internal degrees of freedom can survive as unobservable circulating currents.

`v1.9.0` isolates two independent failure modes with exact arithmetic.

### `H_ZK_35`–`H_ZK_36`: Δ–Y condensation, `106 → 331`

The Kennelly–Kron identity maps a three-leg star `(g_a, g_b, g_c)` to a triangle with

```
g_ab = g_a g_b / (g_a + g_b + g_c),   etc.
```

The canonical star `(2/3, 1, 1/3)` gives the triangle `(1/3, 1/6, 1/9)` and dissipates `P = 106`. Drop the three Kennelly equations and keep only the common sum `S = 18`: the triangle `(1/2, 1/2, 1/2)` satisfies the whole R1CS with the same public boundary and dissipates `P = 331`.

| Variant | Constraints | `P` | Krull dim | Multiplicity | Verdict |
|---|---:|---:|---:|---:|---|
| Sealed (full Kennelly) | 8 | 106 | 0 | 1 | `RC 0`, `seguro_unico` |
| No Kennelly (sum only) | 5 | 331 | 3 | 7 | `RC 2`, `vulnerable_forjable` |

The auditor resolves wires by name in `.sym`, verifies the original witness, reduces each Kennelly form modulo an exact Gröbner basis, measures dimension and multiplicity, synthesizes the forged `.wtns`, and checks that it too satisfies 100 % of the `.r1cs`.

### `H_ZK_37`–`H_ZK_38`: Schur resonance

For a connected weighted graph with Laplacian `L = D - A` and ports `B`, the matrix-tree theorem gives

```
det(L) = det(L_II) · g_eff
```

On `K4` with `B = {0,1}`, `I = {2,3}`:

```
det(L_II) = (g02+g12+g23)(g03+g13+g23) - g23²
```

Without a constraint forcing `det(L_II) ≠ 0`, the family `V2 = 1 + t`, `V3 = t`, `g = (1, -1, 1, 1, -1, 1)` has `det = 0`, kernel `(1,1)`, and **two distinct witnesses with 0 R1CS failures**. Ghost currents leave the boundary `(V0, V1, I01, det)` invariant while the internal state changes.

The correct seal is a quadratic Bézout certificate: an `invd` wire with `det · invd = 1`. Then `det` is invertible for every witness, the Schur complement is non-singular, the inner fiber is étale (`nullity 0`, multiplicity 1), and the audit returns `RC 0`.

| Variant | Constraints | `det` | rank `L_II` | nullity | Fiber | Verdict |
|---|---:|---:|---:|---:|---|---|
| Sealed (Bézout) | 13 | 8 | 2 | 0 | dim 0, mult 1 | `RC 0`, `schur_no_singular` |
| No Bézout | 12 | 0 | 2 | 1 | dim 1 | `RC 2`, `vulnerable_resonancia_schur` |

### Why it matters

- **ZK / zk-SNARKs:** a circuit that does not pin the topology admits alternative witnesses for the same public statement. The malleability lives in the model, not in the proof system.
- **Hardware and network auditing:** dissipated power or internal state can change without any observable boundary change.
- **Circuit reverse engineering:** `P = 106` vs `P = 331` is a measurable signature of missing Kennelly equations.

### Exact reproduction

```sh
python3 -B auditoria_fp.py --generar
python3 -B auditoria_fp.py --auditar-estrella-triangulo-r1cs red.r1cs \
    --sym red.sym --wtns red.wtns
python3 -B auditoria_fp.py --auditar-simanzik-whitney-r1cs red.r1cs \
    --sym red.sym --wtns red.wtns
python3 -B auditoria_fp.py --verificar
python3 -B auditoria_fp.py --mutacion
python3 -B verificar_circuito_autonomo.py
python3 -B -m unittest discover -s tests
```

Exit codes: `0` intact and sealed; `1` invalid or mutated artifact; `2` demonstrated vulnerability (resonance or forgery).

### Digests

| Artifact | SHA-256 |
|---|---|
| `main` commit | `20a8f9c45f17b69ee9ca186f2985d9a17b9079cb` |
| `RECIBO_CIRCUITO_FP.json` | `5ce6985f75b24c5be5d82f71543c02a75dfca603bb55485284b1ccc884d2424d` |
| `verificar_circuito_autonomo.py` | `d4a78e23a45fb933206066e3c73b84c605ca75ce74a3998010d68f085c515fdb` |
| internal receipt hash | `eff26b1c570ca2189b12ea63c10191cc47bd581eee20674d0937b96bebdf5f5a` |
| receipt size | 2,072,360 bytes |
| test suite | 991 tests, `OK` |

The receipt is deterministic: consecutive emissions are byte-identical. The `sha256` field excludes itself, which is why the file hash and the internal hash differ.

---

## Publication notes / Notas de publicación

- **Repository:** `auditoria-circuitos-fp` (exact arithmetic, Python stdlib only).
- **Series:** `H_ZK_35`–`H_ZK_38`, release `v1.9.0`.
- **Next milestone:** `v2.0.0` (`H_ZK_39`–`H_ZK_40`): bivariate Tutte polynomial `T_G(x,y)`, Whitney duality, structural evaluations, and a binary R1CS audit of nowhere-zero `F_p` flows.
- **Channels (planned):** Dev.to article, LinkedIn post via Postiz, Hacker News submission (handle `platino_labs`). Credentials are managed locally outside this repository and are never committed.
- **Licence / attribution:** cite the repository and the commit `20a8f9c45f17b69ee9ca186f2985d9a17b9079cb`. The receipt is the canonical artifact.

---

*Todo el contenido anterior se generó y verificó dentro de `auditoria-circuitos-fp` con aritmética exacta. Ningún `float`, ninguna llamada de red y ninguna marca de tiempo intervienen en los certificados.*
