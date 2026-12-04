# auditoria-circuitos-fp

Auditoría exacta y reproducible de grados de libertad, colisiones de testigos
y obstrucciones nilpotentes en circuitos aritméticos R1CS sobre
\(\mathbb F_p\), con un anexo de levantamiento de Hensel sobre
\(\mathbb Z/p^k\mathbb Z\).

Versión `0.1.0`. Solo biblioteca estándar de Python, aritmética entera
exacta, cero `float`, cero red y cero reloj en los artefactos.

## Qué decide y qué no

El repositorio separa deliberadamente tres niveles de evidencia. No los
mezcla.

| Nivel | Qué es | Cómo se certifica |
|---|---|---|
| Dimensión tangente | Nulidad del jacobiano en el testigo | Álgebra lineal modular exacta |
| Colisión | Dos testigos distintos, válidos y con el mismo vector público | Exhibición de ambos testigos |
| Unicidad global | Una sola solución en un dominio declarado | Enumeración exhaustiva y acotada |

Un jacobiano de rango completo **no** se interpreta como unicidad global. Una
dirección nula **no** se interpreta automáticamente como colisión. Para
declarar unicidad global se exige un certificado de enumeración; si no existe,
el resultado es `no_decidido`.

## Casos canónicos

Con \(p=101\), variables \([1, x, b_0, b_1]\), `n_pub = 2` y la variable
constante fijada a 1:

| Caso | Restricciones | Resultado | Evidencia |
|---|---|---|---|
| `vulnerable_lineal` | \(x=b_0+2b_1\) | `colision` | \(x=1\) admite \([1,1,1,0]\) y \([1,1,100,1]\) |
| `blindado_booleano` | \(x=b_0+2b_1\), \(b_0^2=b_0\), \(b_1^2=b_1\) | `unico_global` | Enumeración de \(\{0,1\}^2\): 1 solución |
| `cuadratico_producto` | \(x=b_0b_1\) | `colision` | Enumeración de \(\mathbb F_{101}^2\): 100 soluciones |

En el caso vulnerable la dimensión tangente es 1. En el blindado es 0, pero
la unicidad se certifica por el dominio booleano, no por el rango. En el
cuadrático la dimensión tangente es 1 y, sin embargo, el dominio completo
contiene 100 aperturas distintas para \(x=1\); el jacobiano no las decide.

## Uso

```sh
python3 -B auditoria_fp.py --generar
python3 -B auditoria_fp.py --verificar
python3 -B auditoria_fp.py --mutacion
python3 -B auditoria_fp.py --self-test
python3 -B auditoria_fp.py --json
```

`--generar` escribe dos artefactos deterministas:

* `RECIBO_CIRCUITO_FP.json`: recibo canónico con `sha256` autorreferente.
* `verificar_circuito_autonomo.py`: verificador independiente que no importa
  el paquete `auditoria_fp`.

El verificador autónomo se puede ejecutar solo:

```sh
python3 -B verificar_circuito_autonomo.py
python3 -B verificar_circuito_autonomo.py otra_ruta/RECIBO_CIRCUITO_FP.json
```

Devuelve `RC 0` si el recibo recomputa y todas las evidencias se sostienen.
Un cambio de un solo byte en el recibo produce `RC 1`.

## Hensel

El recibo incluye dos controles sobre \(\mathbb Z/p^2\mathbb Z\) con
\(p=101\):

* \(f(x)=x^2+3x+31\), raíz \(7\) módulo \(p\), derivada \(17\not\equiv0\):
  el levantamiento es único y vale \(9602\) módulo \(p^2\).
* \(g(x)=(x-7)^2\), raíz doble: \((x-7)^2\equiv0\pmod{p^2}\) tiene
  exactamente \(p=101\) soluciones, \(x=7+101t\).

El verificador cuenta las raíces por enumeración y comprueba la congruencia,
la anulación y la no nulidad de la derivada. No confía en el conteo
declarado.

## Límites honestos

* La decisión es exacta para circuitos lineales en las variables privadas y
  para dominios finitos declarados cuyo producto de cardinalidades no excede
  `LIMITE_ENUMERACION` (200000).
* Para cuadráticos generales sin dominio acotado solo se reporta dimensión
  tangente y, si se encuentra, una colisión exhibida; en otro caso
  `no_decidido`.
* La enumeración es exponencial en el número de variables privadas. No es un
  solver de sistemas polinomiales ni una prueba de *soundness* de un
  zk-SNARK.
* La unicidad certificada es relativa al dominio declarado. Enumerar
  \(\{0,1\}^n\) no dice nada sobre \(\mathbb F_p^n\).
* No hay formalización en Lean 4 en esta versión.

## Estructura

```
auditoria_fp.py                     punto de entrada
src/auditoria_fp/aritmetica.py      F_p exacto: rref, rango, resolver
src/auditoria_fp/r1cs.py            evaluación, testigo y jacobiano
src/auditoria_fp/colisiones.py      decisión acotada y búsqueda de colisiones
src/auditoria_fp/hensel.py          levantamiento univariado
src/auditoria_fp/casos.py           circuitos canónicos
src/auditoria_fp/recibo.py          sellado y verificación en proceso
src/auditoria_fp/verificador.py     texto del verificador autónomo
src/auditoria_fp/cli.py             interfaz de línea de comandos
tests/                              suite unittest
TEORIA_CIRCUITOS_FP.md              desarrollo matemático y fronteras
```

## Puerta de cierre

```sh
python3 -B -m unittest discover -s tests
python3 -B auditoria_fp.py --self-test
python3 -B auditoria_fp.py --generar
python3 -B auditoria_fp.py --generar --directorio /tmp/segunda
cmp RECIBO_CIRCUITO_FP.json /tmp/segunda/RECIBO_CIRCUITO_FP.json
cmp verificar_circuito_autonomo.py /tmp/segunda/verificar_circuito_autonomo.py
python3 -B auditoria_fp.py --mutacion
```

Todo debe dar `RC 0`. La orden `--mutacion` debe dar `RC 0` y, dentro de ella,
el verificador autónomo debe devolver `RC 1` sobre el recibo mutado. No deben
quedar `__pycache__` ni `*.pyc`.

## Perímetro

Este repositorio es independiente. No modifica ni importa
`sintesis-corpus-b2b`, `custodia-toolkit`, `protocol-core`,
`formalizacion-monotile`, `investigacion-espectral-fibracion`,
`exact-lattice-quantiles`, `platino-labs` ni `plan-ingresos-30d`.
