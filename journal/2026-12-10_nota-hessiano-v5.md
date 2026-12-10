# Acto externo · nota del hessiano V5: el corte es mod 8 y el 2 no está en el retículo

- Árbol: `protocol-core` (repositorio vecino, no versionado aquí).
- Base: `e8820fa`; cierre: `aa9b10f` (no publicado).
- `h16` antes (árbol versionado de `e8820fa`): `307212443383480a`.
- `h16` después (árbol versionado de `aa9b10f`): `3060024d7989570d`.
- Manifiesto: 188 → 190 entradas (entran `probe_h18.py` y `probe_h19.py`).

`protocol-core` prohíbe bitácora en el árbol (`SPEC.md` §6.1), así que el acto se
registra aquí. La entrada no toca el `h16` de este repositorio: `journal/` está
excluido del manifiesto por definición (v219), y el `h16` de arriba es el del
árbol de `protocol-core` calculado con la receta de siempre —`sha256` del
manifiesto ordenado `sha256  ruta` de `git ls-tree -r --name-only`, sin
`journal/` ni `*.pyc`, recortado a 16 hex—, no el de `auditoria-circuitos-fp`.

## Definición

La V4 cerró H15 con el censo, que llega a `|T| = 5`, y escribió dos cosas que el
censo no podía sostener: «Arf `= 1` para todo `|T| ≥ 3`» y «Gauss siempre real
negativa». La V5 corrige el corte y separa el ambiente del retículo.

**H18 — el refinamiento depende de `|T| mod 8`.** Con
`G_n = Σ_{x∈1^⊥} i^{wt(x)} = 2^{n/2}cos(nπ/4)`:

- `n mod 8 ∈ {3,4,5}` → `Arf = 1` (Gauss negativo);
- `n mod 8 ∈ {0,1,7}` → `Arf = 0` (Gauss positivo);
- `n mod 8 ∈ {2,6}` → `G_n = 0`, `q(1) = 1`, ningún refinamiento baja a
  `1^⊥/⟨1⟩`.

`|T| = 6` es el primer par después de 2 sin cociente; `|T| = 8` es hiperbólico y
sus 30 subespacios singulares maximales tienen un solo perfil de lift,
`1 + 14x⁴ + x⁸`: el mismo `[8,4,4]` doblemente par autodual, `E₈` por
Construction A. La geometría aparece y es rígida; no codifica el grafo.

**H19 — el 2-primario no es un invariante del retículo.** `c_ab/e =
b_Λ([b_{a,I}],[b_{b,I}])` es la forma discriminante de `Λ = (Z^I, L_II)` y el
orden de `[b_a]` divide a `e` (4 070/4 070 y 7 365/7 365). Pero:

- `Smith(L_II)` sola no fija `v₂(q)` (3 de 264 clases en el censo, 7 de 524 con
  `--muestra 400`), y `(Smith, v₂(V))` tampoco (2 de 546 con la muestra);
- `(Smith, v₂(V), multiconjunto α)` sí (0 falsadores en 338 y 710 claves), pero
  `α_a = min_t v₂(u_a[t])` no sale del retículo (39 de 302 y 66 de 584 clases se
  parten al añadirlo);
- `δ_ab` tampoco sale de los datos discriminantes (174 de 2 035 y 398 de 4 493
  pares-clave);
- `L_II` tiene diagonal par sólo en 223/766 y 348/1 216, así que el refinamiento
  cuadrático de `coker(L_II)` no está definido globalmente.

El invariante 2-primario tiene dos factores independientes: uno discriminantal
(`c_ab/e`) y otro interseccional (`δ_ab`, la colisión de clases mod 2). `δ_ab = 1`
no implica `α_a = α_b` (1 618 pares lo desmienten).

## Medición

- `P-H18a`: tabla mod 8 para `|T| = 2..14`, con `G_n` y `signo = (−1)^Arf`.
- `P-H18b`: `|T| = 6`, 400 casos, `q(1) = 1` en 400/400 y `C = 1^⊥` en
  395/400 (las cinco caídas son el defecto de H16 con `2 | e`).
- `P-H18c`: `|T| = 8`, 240 casos, Arf 0 y Gauss `+8` en 240/240, `C = 1^⊥` en
  237/240.
- `P-H18d`: 30 subespacios singulares maximales, un único perfil
  `1 + 14x⁴ + x⁸`, 30/30 autoduales.
- `P-H19a..f`: censo 766 casos y muestra de `n = 6` (1 216 con `--muestra 400`),
  con los recuentos de arriba.

## Verificación

```text
python3 -B examples/nota-hessiano/probe_h18.py               -> RC 0
python3 -B examples/nota-hessiano/probe_h19.py               -> RC 0
python3 -B examples/nota-hessiano/probe_h19.py --muestra 400 -> RC 0
python3 -B examples/nota-hessiano/valoracion_simetrizacion.py --todo -> RC 0
```

Aritmética `int`/`Fraction`, sin red ni `float`. No se ejecutó la suite de
`composicion.py` porque ese archivo y su test están sucios por trabajo ajeno y
la V5 no los toca.

## Qué cambia en el árbol

- `examples/nota-hessiano/probe_h18.py` (263 líneas): sonda autónoma del
  ambiente (`P-H18a..d`), sin grafos salvo los dos muestreos de `|T| = 6,8`.
- `examples/nota-hessiano/probe_h19.py` (262 líneas): sonda del retículo y de la
  posición de `T` (`P-H19a..f`).
- `NOTA-HESSIANO.md`: nueva §1decies; corregida la tabla de §1nonies al corte
  mod 8; actualizadas las filas H15, H18 y H19, la tabla `P-H…`, §5, §5bis,
  §5ter, §6 y §7; corregida la descripción de `nivel_2` en §4.

No se tocó `COMPOSICION.md`, ni `src/protocol/composicion.py`, ni
`tests/test_composicion.py`, ni `examples/ensayo_anillo55.py` (ajenos al acto),
ni los digests de los anillos 5–54: el cableado 50d–50o sigue **documentado** en
la §4 de la nota y sin aplicar.
