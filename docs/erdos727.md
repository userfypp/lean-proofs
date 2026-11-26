# Problema de Erdős #727, caso k = 2: informe

> ¿Hay infinitos `n` con `((n+2)!)² ∣ (2n)!`?

**Resumen (27-11-2026)**

- **Estado oficial: abierto.** Así figura en la base de datos comunitaria de Tao
  (24-11-2026). Erdős, Graham, Ruzsa y Straus (1975) lo dejaron abierto incluso para
  k = 2.
- **Hay una prueba candidata publicada (sept. 2026),** desarrollada con ChatGPT y
  **sin revisión independiente**:
  [Rexyysilent/erdos-727-k2-candidate](https://github.com/Rexyysilent/erdos-727-k2-candidate).
  Afirma que, para la familia `n = 6t² + 11t + 3`, al menos un 25,9 % de los `t`
  funcionan. Eso daría infinitos `n` y respondería **sí** a la pregunta.
- **Mi revisión:** comprobé cada paso y **no encontré errores**. Los datos
  numéricos encajan con la cota (§4). Aun así, mi revisión no sustituye a la de un
  especialista.
- **En Lean (sin `sorry`, solo los 3 axiomas estándar):** formalicé la
  reducción, una condición necesaria, el criterio exacto y el **núcleo algebraico**
  de la prueba candidata. La parte analítica (sumas exponenciales, teorema de
  Mertens) **no está formalizada**.

Conclusión honesta: **no puedo afirmar que el problema esté resuelto.** Lo más
probable es que sí lo esté, mediante el argumento candidato, pero faltan una
revisión experta y la formalización de su parte analítica.

---

## 1. Reformulación (formalizado)

`((n+2)!)² = ((n+1)(n+2))² · (n!)²`, así que la condición equivale a

$$((n+1)(n+2))^2 \mid \binom{2n}{n}.$$

Por el teorema de Kummer, la valoración `v_p(C(2n, n))` es el **número de acarreos**
al sumar `n + n` en base `p`. Por tanto, `n` es bueno si y solo si, para todo primo
`p`, hay al menos `2·v_p((n+1)(n+2))` acarreos.

- Si `p ∣ n+1` (o `p ∣ n+2` con `p ≥ 5`), la última cifra de `n` en base `p` es
  `p−1` (o `p−2`), así que **el primer acarreo es gratis**. El problema es
  encontrar **un segundo acarreo** en alguna posición superior.
- Si `p > √(2n)`, `n` tiene como mucho dos cifras en base `p`, así que solo cabe un
  acarreo. Por eso **todo primo de `(n+1)(n+2)` debe cumplir `p² ≤ 2n`**, y en
  particular `n+1` y `n+2` son compuestos.

| Lean (`proofs/erdos/erdos727.lean`) | Enunciado |
|---|---|
| `good_iff` | `Good n ↔ ((n+1)(n+2))² ∣ C(2n, n)` |
| `prime_sq_le` | `Good n → p primo → p ∣ (n+1)(n+2) → p² ≤ 2n` |
| `not_prime_succ`, `not_prime_add_two` | `n+1` y `n+2` nunca son primos |
| `two_le_factorization_choose` | dos acarreos ⇒ `p² ∣ C(2n, n)` |
| `good_iff_factorization` | criterio exacto con valoraciones `p`-ádicas |
| `good_of_squarefree` | criterio suficiente si `(n+1)(n+2)` es libre de cuadrados |
| `good_208`, `good_458` | casos verificados por el núcleo |

## 2. La idea de la prueba candidata

Tomando `n = F(t) = 6t² + 11t + 3`, los dos números se factorizan en cuatro factores lineales:

$$n+1 = (2t+1)(3t+4), \qquad n+2 = (t+1)(6t+5).$$

Sea `p` un primo grande que divide a uno de los factores, con cofactor `a` pequeño.
Al dividir `n` entre `p²`, la parte fraccionaria es casi constante y depende solo del factor:

| Factor | `{n/p²}` aproximado | ¿Segundo acarreo? | Lean (`erdos727Family.lean`) |
|---|---|---|---|
| `2t+1` | `1/2 + 5a/(2p)` | **sí**, si `5a < p` | `sq_dvd_of_dvd_two_mul_add_one` |
| `3t+4` | `2/3 − …` | **sí**, si `10a < p` | `sq_dvd_of_dvd_three_mul_add_four` |
| `t+1` | `1 − a/p − …` | **sí**, si `2a < p` | `sq_dvd_of_dvd_add_one` |
| `6t+5` | `1/6 + …` | **nunca** en la posición 2 | `no_carry_two_of_dvd_six_mul_add_five` |

Así, de los cuatro factores, tres "se curan solos" frente a primos grandes. La
prueba usa análisis para acotar el resto:

1. **Primos fijos (2, 3, 5, …):** casi todo `t` da muchos acarreos (Lema 1).
2. **Primos pequeños crecientes:** contribución despreciable (Lema 2).
3. **Primos medianos:** las cifras `{n/p^j}` se equidistribuyen (sumas exponenciales
   con el test de la segunda derivada de van der Corput, Lema 3). La probabilidad
   de fallo es `2^(1−J)`.
4. **Primos grandes de `6t+5`:** se cuentan todos (teorema de Mertens),
   con un coste total de `½·log 3 ≈ 0,549`.

Sumando todo: fallan como mucho un `1 − ρ ≈ 74,1 %` de los `t`, así que funcionan
al menos un `ρ ≈ 25,9 %`.

## 3. Mi revisión, paso a paso

Comprobé a mano cada fórmula de la nota; las identidades de los cuatro factores están además demostradas en Lean:

- **Factorizaciones (7)** y **fórmula (8)** para los cuatro desplazamientos
  `c ∈ {0, 1, −2, 3}`: correctas. En Lean están demostradas las tres que importan
  y la del obstáculo.
- **Tabla `{a²/6}`** (1/6, 0, 1/2, 2/3): correcta. Se debe a que `a` cae en una
  clase fija módulo 6, y `p ≡ ±1 (mod 6)`.
- **Lema 1:** `F` permuta `ℤ/2^L` y `ℤ/3^L`, porque `F'(t) = 12t + 11` es una unidad.
  La identidad `24F + 49 = (12t+11)²` controla las fibras para `p ≥ 5`. Correcto.
- **Lema 2:** `F'` es una unidad en las raíces (vale `5, −5, −1, 1`). Con el
  levantamiento de Hensel, la cota `((p+1)/2)^(L−1)` de cifras sin acarreo y la suma (15) es correcto.
- **Lema 3:** la fase es cuadrática en `b` con segunda derivada
  `12·Σ hⱼ p^(2−j) ≍ p^(2−j₀)`. El test de van der Corput da (21), que es `o(1)` en el
  rango (17). Correcto, y uniforme en `p` porque las cotas solo dependen de `h`.
- **§8:** los signos en (25) son correctos. Los rangos `(X^(1/2), X^(2/3))` y
  `(X^(2/3), 2X]` suman `½·log 3`. Correcto.
- **§9–10:** suma por bandas `J ≥ 4`, bandas de borde despreciables y orden de
  los límites (`X → ∞`, luego `η → 0`, `δ → 0`, `P → ∞`). No vi problemas.

Matices, sin ser errores: la cota es una cota de unión (la densidad real será
mayor), y la nota llama "Balakran" a quien OEIS llama "Balakram".

## 4. Datos numéricos (nuevos)

Búsqueda exhaustiva con un programa en C validado contra OEIS
[A389396](https://oeis.org/A389396), que solo llegaba hasta 148 003:

| `x` | `n ≤ x` buenos | proporción |
|---:|---:|---:|
| 10³ | 3 | 0,30 % |
| 10⁴ | 55 | 0,55 % |
| 10⁵ | 913 | 0,91 % |
| 10⁶ | 11 205 | 1,12 % |
| 10⁷ | 126 468 | 1,26 % |
| 10⁸ | 1 364 676 | 1,36 % |

La proporción **crece**. Esto es coherente con una densidad positiva incluso sin
restringirse a la familia.

Proporción de `t` buenos en la familia `n = 6t² + 11t + 3`:

| Rango de `t` | Proporción |
|---|---:|
| [0, 10³) | 0,120 |
| [10³, 2·10³) | 0,159 |
| [10⁴, 2·10⁴) | 0,188 |
| [10⁵, 2·10⁵) | 0,217 |
| [10⁶, 10⁶ + 10⁵) | 0,231 |
| [10⁷, 10⁷ + 10⁵) | 0,247 |
| [10⁸, 10⁸ + 2·10⁴) | 0,254 |

La proporción sube despacio hacia la cota afirmada `ρ ≈ 0,259`, que es una cota
inferior asintótica. Es lo que cabe esperar con convergencias logarítmicas.

## 5. Qué falta para cerrarlo del todo

1. **Revisión experta** del argumento candidato, sobre todo del Lema 3 y la suma
   por primos. La nota lo pide en un
   [issue abierto](https://github.com/Rexyysilent/erdos-727-k2-candidate/issues/1).
2. **Formalizar la parte analítica en Lean.** Requiere el test de la segunda derivada
   de van der Corput, el criterio de Weyl o la desigualdad de Erdős–Turán, el teorema
   de Mertens para `Σ 1/p` y el levantamiento de Hensel para polinomios. Mathlib no
   tiene la mayoría de estas herramientas listas: es un proyecto de semanas, no de
   una noche.
3. **El caso general `k ≥ 3`** sigue abierto. La idea no se extiende directamente,
   porque harían falta familias donde `n+1, …, n+k` se factoricen todos en factores lineales.

## Reproducir

```bash
lake build proofs.erdos.erdos727 proofs.erdos.erdos727Family
```

Programas de búsqueda (en C, en `scripts/`):

```bash
cc -O2 -o search727 scripts/search727.c && ./search727 1000000
cc -O2 -o family727 scripts/family727.c && ./family727 100000 200000
```
