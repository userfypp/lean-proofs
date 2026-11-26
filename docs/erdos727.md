# Erdős #727, caso k = 2

¿Hay infinitos `n` con `((n+2)!)² ∣ (2n)!`?

Estado a 26-11-2026: abierto según la base de datos de Tao. Hay una prueba candidata,
hecha con ChatGPT y sin revisar, en
[Rexyysilent/erdos-727-k2-candidate](https://github.com/Rexyysilent/erdos-727-k2-candidate)
(septiembre de 2026). Afirma que al menos un 25,9 % de los `t` hacen bueno a
`n = 6t² + 11t + 3`. La revisé paso a paso y no encontré errores, pero eso no
sustituye a una revisión experta. No existe ninguna formalización del argumento (la de
formal-conjectures solo tiene el enunciado, con `sorry`).

## Reducción

`((n+2)!)² = ((n+1)(n+2))²·(n!)²`, así que la condición equivale a
`((n+1)(n+2))² ∣ C(2n, n)`. Por Kummer, `v_p(C(2n, n))` es el número de acarreos al
sumar `n + n` en base `p`. Si `p` divide a `n+1` (o a `n+2` con `p ≥ 5`), el primer
acarreo es automático y hace falta un segundo. Si `p² > 2n` solo cabe un acarreo, luego
todo primo de `(n+1)(n+2)` cumple `p² ≤ 2n`.

## El argumento candidato

Con `n = F(t) = 6t² + 11t + 3` se tiene `n+1 = (2t+1)(3t+4)` y `n+2 = (t+1)(6t+5)`.
Si un primo grande `p` divide a uno de los cuatro factores con cofactor `a` pequeño,
`{n/p²}` es casi constante: cerca de 1/2, 2/3 o 1 para `2t+1`, `3t+4` y `t+1` (hay
segundo acarreo) y cerca de 1/6 para `6t+5` (no lo hay). El resto es análisis:

1. Primos fijos: casi todo `t` da muchos acarreos (lema 1, Hensel y conteo de cifras).
2. Primos pequeños que crecen con `X`: contribución despreciable (lema 2).
3. Primos medianos: las cifras `{n/p^j}` se equidistribuyen (lema 3, sumas de Weyl con el
   test de la segunda derivada de van der Corput). Probabilidad de fallo `2^(1−J)`.
4. Primos grandes de `6t+5`: se cuentan con Mertens; cuestan `½·log 3`.

Por cota de unión, fallan como mucho `½·log 3 + 4·Σ_{J≥4} 2^(1−J)·log((J+1)/J) ≈ 0,741`.

## Datos

Programa en C (`scripts/search727.c`) validado contra OEIS A389396.

| x | n ≤ x buenos | proporción |
|---:|---:|---:|
| 10³ | 3 | 0,30 % |
| 10⁴ | 55 | 0,55 % |
| 10⁵ | 913 | 0,91 % |
| 10⁶ | 11 205 | 1,12 % |
| 10⁷ | 126 468 | 1,26 % |
| 10⁸ | 1 364 676 | 1,36 % |

Proporción de `t` buenos en la familia (`scripts/family727.c`):

| t | proporción |
|---|---:|
| [0, 10³) | 0,120 |
| [10³, 2·10³) | 0,159 |
| [10⁴, 2·10⁴) | 0,188 |
| [10⁵, 2·10⁵) | 0,217 |
| [10⁶, 10⁶ + 10⁵) | 0,231 |
| [10⁷, 10⁷ + 10⁵) | 0,247 |
| [10⁸, 10⁸ + 2·10⁴) | 0,254 |

Sube despacio hacia 0,259, como cabe esperar de una cota asintótica con errores
logarítmicos.

## Formalización

Lo que se usa y si existe en Lean:

| Herramienta | Dónde |
|---|---|
| Kummer (`Nat.factorization_choose`) | Mathlib |
| Hensel en `ℤ_p` | Mathlib (`NumberTheory/Padics/Hensel`) |
| Mertens, `Σ 1/p = log log x + M + o(1)` | PrimeNumberTheoremAnd, sin `sorry` |
| Van der Corput, segunda derivada | no existía; aquí, versión con pérdida de √log |
| Weyl / Erdős–Turán para equidistribución | no existía; aquí, la cota superior en cajas |

Las piezas que faltan entran como hipótesis con nombre (`MertensSecond`,
`DensityClaim`), no como `sorry`, para que quede claro qué depende de qué.

```
proofs/erdos727/
  statement.lean          Good, Statement, reducción a C(2n, n), casos 208 y 458
  kummer.lean             acarreos, p² ≤ 2n, criterio libre de cuadrados
  family.lean             F(t) y los cuatro factores
  rho.lean                la constante ρ y ρ > 0
  density.lean            DensityClaim → Statement
  analytic/
    mertens.lean          MertensSecond → ecuación (26) de la nota
    vanDerCorput.lean     e(x) y cota trivial
    weylSum.lean          suma geométrica, diferenciación de Weyl, cota cuadrática
    boxCount.lean         mayorante trigonométrico y conteo en cajas
    primeSums.lean        π(x) = o(x) y sumas de T/p sobre rangos de primos
  digits.lean             lema 3: equidistribución de las cifras, ecuación (22)
  fixedPrimes.lean        lema 1: primos fijos
  smallPrimes.lean        lema 2: primos pequeños que crecen con T
  largePrimes.lean        sección 8: primos por encima de √T
  bands.lean              secciones 5 y 9: cuadrados y bandas J ≥ 4
  main.lean               sección 10: ensamblaje (en curso)
```

Pendiente, por orden:

1. Ensamblaje (sección 10, `main.lean`, con `sorry` y aún fuera de `proofs.lean`):
   `MertensSecond → DensityClaim`, por cota de unión con el orden de límites de la
   nota (P, luego δ, luego las bandas y η).
2. Traer `MertensSecond` desde PrimeNumberTheoremAnd (fija otra revisión de Mathlib).

Compilar y buscar ejemplos:

```bash
lake build
```

```bash
cc -O2 -o search727 scripts/search727.c && ./search727 1000000
```

```bash
cc -O2 -o family727 scripts/family727.c && ./family727 100000 200000
```
