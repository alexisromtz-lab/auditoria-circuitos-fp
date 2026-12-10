# Acto externo · nota del hessiano V4: H15 refutada por el corte de paridad

- Árbol: `protocol-core` (repositorio vecino, no versionado aquí).
- Base: `9253a8c`; V4 intermedia `f8b3a13`; cierre `4c3f3e7` (enmienda de
  `88fd38c`, no publicado).
- `h16` antes (árbol versionado de `f8b3a13`): `3947c158a40fc09a`.
- `h16` después (árbol versionado de `4c3f3e7`): `90021c384007050f`.
- Manifiesto: 187 → 188 entradas (entra `examples/nota-hessiano/probe_h15.py`).

`protocol-core` prohíbe bitácora en el árbol (`SPEC.md` §6.1), así que el acto
se registra aquí. La entrada no toca el `h16` de este repositorio: `journal/`
está excluido del manifiesto por definición (v219), y el `h16` de abajo es el
del árbol de `protocol-core` calculado con la receta de siempre —`sha256` del
manifiesto ordenado `sha256  ruta` de `git ls-tree -r --name-only`, sin
`journal/` ni `*.pyc`, recortado a 16 hex—, no el de `auditoria-circuitos-fp`.

## Definición

`H15` afirmaba que el invariante de Arf del código de clases mod 2 separa algo
del exponente `q` de la simetrización. La V4 mide el espacio correcto:

- `C = span(c_a) ⊆ 1^⊥ = {x ∈ F₂^T : wt(x) ≡ 0 (mod 2)}`, con
  `⟨x,y⟩ = xᵀy` y `q(x) = wt(x)/2 mod 2`; el ambiente **sólo depende de `|T|`**.
- `rad(1^⊥) = ⟨1⟩` si `|T|` es par y `0` si es impar. El refinamiento baja al
  cociente sólo cuando `q(1) = |T|/2 ≡ 0 (mod 2)`, es decir `|T| ≡ 0 (mod 4)`:
  vale en `|T| = 4`, falla en `|T| = 2` (el siguiente fallo sería `|T| = 6`).
- `|T| = 2`: `1^⊥ = ⟨1⟩`, cociente trivial, `Q(1) = 1` y la suma sobre `1^⊥`
  es `1 + i² = 0`, no una Gauss negativa.

## Medición (766 casos, 4 070 aristas, 3 619 vivas)

| `|T|` | casos | espacio | Arf | Gauss |
|---|---|---|---|---|
| 2 | 346 | `1^⊥ = ⟨1⟩`, cociente dim 0 | 0 | 0 |
| 3 | 250 | dim 2, no degenerado | 1 | −2 |
| 4 | 135 | dim 3, `rad = ⟨1⟩`, `q(1) = 0`; cociente dim 2 | 1 | −2 |
| 5 | 35 | dim 4, no degenerado | 1 | −4 |

- `P-H15a`: `C` cae en `1^⊥` en 766/766 (0 violaciones).
- `P-H15b`: radical `<1>`/`0` según la paridad en 766/766.
- `P-H15e`: de los 420 casos con `|T| ≥ 3`, 148 tienen `v₂(q) = 0`, 193
  `v₂(q) ≥ 1` y 79 son planos (`H ≡ 0`); los tres grupos comparten `Arf = 1`,
  separación 0. El Arf es función de `|T|` sola, no del grafo, de los pesos
  ni de `q`.
- `P-H15f`: `dim C = |T| − 1` exacto en 763; 3 defectos (4 en total) con
  Arf propio `0, 0, 1` y el mismo `q = 2`; los tres con `2 | e`.

Los vecinos de H16/H17 quedan medidos en la misma corrida: `dim C = |T| − 1`
en 763/766 (374/374 con `e` impar), y `|E_vivas| > 2^(|T|−1)` implica colisión
de clases en 353 casos (354 con `2 | q`; 5 sin colisión y `q` impar).

## Verificación

```text
python3 -B examples/nota-hessiano/probe_h15.py              -> RC 0
python3 -B examples/nota-hessiano/probe_h15.py --muestra 400 -> RC 0
python3 -B examples/nota-hessiano/valoracion_simetrizacion.py --todo -> RC 0
python3 -B -m pytest tests/test_composicion.py -q            -> 543 passed
```

`--muestra 400`: 1 216 casos (`|T|` 461/366/294/95), Arf 1 en 755/755,
`v₂(q)` 280/357/118, H16 1 207 exactos y 9 defectos, H17 581 colisiones.
Aritmética `int`/`Fraction`, sin red ni `float`.

## Qué cambia en el árbol

- `examples/nota-hessiano/probe_h15.py` (361 líneas): sonda autónoma que
  reutiliza `integralidad_hessiana.py` por ruta y emite `P-H15a…f`.
- `examples/nota-hessiano/valoracion_simetrizacion.py`: el bloque H15 ya no
  manda los `|T|` pares a «degenerado»; mide `1^⊥`, el cociente por `⟨1⟩` y el
  Arf propio de `C`.
- `NOTA-HESSIANO.md` §1nonies: ambiente `1^⊥`, corte mód 4, tabla por `|T|` y
  la tesis «el Arf no codifica el caso». Corregidas dos frases obsoletas:
  `Arf = 1` **no** es la forma hiperbólica (esa es `Arf = 0`), y la suma de
  Gauss no es «siempre real negativa» (en `|T| = 2` vale 0).

No se tocó `COMPOSICION.md`, ni `src/protocol/composicion.py`, ni los digests
de los anillos 5–54: el cableado 50d–50o sigue **documentado** en la §4 de la
nota y sin aplicar, como estaba previsto para el turno siguiente.
