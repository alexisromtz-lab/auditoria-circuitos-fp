# Outbound: 5 firmas de auditoría

## Qué es

Un modelo R1CS mínimo de `LessThan(64)` sobre Goldilocks
(`p = 2^64 - 2^32 + 1`) con dos testigos distintos para el mismo vector
público y `k_int = 0`. La constante `2^64` se pliega a `2^32 - 1` y la
descomposición de 65 bits deja de ser única: `0` y `p` son dos sumas
válidas con el mismo residuo y el mismo `bit_64`.

No es un exploit de un sistema de prueba completo. Es un artefacto de
gadget, reproducible y con hashes de custodia.

## Reproducción en un minuto

```sh
python3 -B goldilocks_lessthan64/lessthan64_goldilocks.py --check
python3 -B recibos.py --check
python3 -B sellar_entrega.py --check
```

Los tres comandos no escriben archivos y terminan en `RC 0`. Para la
prueba de entorno limpio:

```sh
python3 -B test_portabilidad_externa.py
```

## Custodia S1a

Hashes `sha256` abreviados a 16 hex. El manifiesto `ENTREGA_S1A.json`
guarda los 64 hex y el `sha256` canónico del conjunto.

| Archivo | sha256 (16) |
|---|---|
| `goldilocks_lessthan64/lessthan64_goldilocks.py` | `c98c5094940bbc26` |
| `goldilocks_lessthan64/RECIBOS_S1A.json` | `1db4be342bed012d` |
| `goldilocks_lessthan64/NOTA_S1A_GOLDILOCKS.md` | se fija en `ENTREGA_S1A.json` |
| `recibos.py` | `a931ad8b970ef46f` |
| `sellar_entrega.py` | `4bb0afc72251b2df` |
| `test_portabilidad_externa.py` | se fija en `ENTREGA_S1A.json` |
| `OUTBOUND_AUDITORES.md` | se fija en `ENTREGA_S1A.json` |

Hashes completos del núcleo técnico:

```text
c98c5094940bbc261c38356995eca18fd7aa3ab63feb340d74da785cc4c32dc3  goldilocks_lessthan64/lessthan64_goldilocks.py
1db4be342bed012d06198dc6478f7bf1615fc18c96e17b8aef42c3b0096fc55c  goldilocks_lessthan64/RECIBOS_S1A.json
a931ad8b970ef46fd13e66dec77e354657c6f521f2fbf32f59426cbaaf9f00b9  recibos.py
4bb0afc72251b2dfe7c6bf8e9a96dcd2cd25366bdf57778be4339411a7383fa0  sellar_entrega.py
```

## Custodia del repo base

Estos artefactos ya existían y no se han modificado:

| Archivo | sha256 (16) |
|---|---|
| `RECIBO_CIRCUITO_FP.json` | `71ec3884bf4da403` |
| `verificar_circuito_autonomo.py` | `ff6a3e894f5d3b3d` |
| `ESTADO_PROGRESIVO_ZK.json` | `394e22a97e5989d9` |

## Las 5 firmas

| Firma | Encaje | Gancho técnico |
|---|---|---|
| Trail of Bits | ZK, circom, criptografía aplicada | `LessThan(64)` con 65 bits sobre un campo de 64 bits |
| Zellic | ZK, circom, gnark, circuitos en producción | plegado `2^64 = 2^32 - 1` y `k_int = 0` |
| OtterSec | ZK y circuitos en cadenas | segundo testigo para el mismo público |
| Least Authority | auditoría de protocolos y criptografía | condición `2^(n+1) <= p` y su violación |
| OpenZeppelin | circuitos y contratos | reproducibilidad con hashes y `RC 0` |

No incluyo correos ni enlaces de contacto: se toman de la web oficial de
cada firma para no inventar datos.

## Mensaje corto

> Hola. Tengo un caso mínimo de `LessThan(64)` en Goldilocks con dos
> testigos distintos para el mismo público y `k_int = 0`. Son 67
> restricciones R1CS y tres comandos de reproducción en un minuto, con
> hashes de custodia. ¿Qué plantilla o circuito escanearías tú primero?

## Pregunta de descubrimiento H7

**¿Qué plantilla o circuito escanearías tú primero?**

## Límites

- Es un artefacto de gadget, no una auditoría de un sistema completo.
- No se afirma que un circuito de producción concreto sea explotable.
- La relevancia depende de que el circuito use 65 bits sobre Goldilocks y
  no imponga el levantamiento entero.
