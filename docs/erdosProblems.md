# Problemas de Erdős abiertos y comprensibles

Selección de problemas de Erdős **abiertos** cuyo enunciado se entiende con
matemáticas de bachillerato. Todos tienen ya su enunciado escrito en Lean, así que
se pueden atacar directamente con IA + Lean.

- **Estado:** `open` en la [base de datos comunitaria de Tao](https://github.com/teorth/erdosproblems)
  a 24-11-2026. Se han excluido los que tienen una prueba formal sin revisar
  (`open (Lean)`) o una nota de resolución reciente. Desde octubre de 2026,
  erdosproblems.com ya no muestra el estado de los problemas.
- **Cómo se eligieron:** de los 563 abiertos, se quedaron los de temas
  elementales con un enunciado Lean corto (96 candidatos), y de ellos se eligieron
  a mano los 21 más comprensibles.
- **Ejemplos:** los calculé yo con un programa. Son comprobaciones, no
  demostraciones.
- **Enlaces:** `E` es la ficha en erdosproblems.com y `L` el enunciado en Lean
  dentro de [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

Notación: `φ(n)` es la cantidad de números `≤ n` coprimos con `n`; `τ(n)` el número
de divisores de `n`; `σ(n)` la suma de los divisores de `n`; `C(n,k)` el número
combinatorio.

---

## Factoriales y números combinatorios

**#376: `C(2n, n)` coprimo con 105.**
¿Hay infinitos `n` tales que `C(2n, n)` no es divisible ni por 3, ni por 5, ni por 7?
*Ejemplos:* por debajo de 10⁷ solo hay 12: 1, 10, 756, 757, 3160, … , 20 007.
Equivale a que `n` tenga solo cifras 0–1 en base 3, 0–2 en base 5 y 0–3 en base 7.
[E](https://www.erdosproblems.com/376) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/376.lean)

**#727: cuadrados de factoriales.**
Fijado `k ≥ 2`, ¿hay infinitos `n` con `((n+k)!)²` dividiendo a `(2n)!`?
*Lo que se sabe:* para `k = 1` está probado (Balakram). Para `k = 2`, el primer
ejemplo es `n = 208`, y hay una prueba candidata de 2026 sin revisar. Ver el
[informe](erdos727.md).
[E](https://www.erdosproblems.com/727) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/727.lean)

**#396: productos que dividen a `C(2n, n)`.**
¿Para todo `k` existe `n` con `n(n−1)(n−2)⋯(n−k)` dividiendo a `C(2n, n)`?
[E](https://www.erdosproblems.com/396) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/396.lean)

**#389: bloques consecutivos.**
¿Para todo `n ≥ 1` existe `k` con `n(n+1)⋯(n+k−1)` dividiendo a `(n+k)(n+k+1)⋯(n+2k−1)`?
[E](https://www.erdosproblems.com/389) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/389.lean)

**#1072: Wilson al límite.**
Para un primo `p`, sea `f(p)` el menor `n` con `n! + 1` divisible por `p`. Por el
teorema de Wilson, `f(p) ≤ p − 1`. ¿Hay infinitos primos con `f(p) = p − 1`?
*Ejemplos:* 3, 5, 13, 17, 31, 37, 41… Por debajo de 800 hay 53.
[E](https://www.erdosproblems.com/1072) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1072.lean)

## Primos

**#1059: primos lejos de los factoriales.**
¿Hay infinitos primos `p` tales que `p − k!` es compuesto para todo `k` con `k! < p`?
*Ejemplos:* 101, 211, 367, 409, 419, 461…
[E](https://www.erdosproblems.com/1059) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1059.lean)

**#1065: primos `2ᵏ·q + 1`.**
¿Hay infinitos primos de la forma `p = 2ᵏ·q + 1`, con `q` primo y `k ≥ 0`?
Es el problema B46 del libro de Guy *Unsolved Problems in Number Theory*.
[E](https://www.erdosproblems.com/1065) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1065.lean)

**#203: Sierpiński con 2 y 3.**
¿Existe un `m` coprimo con 6 tal que `2ᵏ·3ˡ·m + 1` no es primo para ningún `k, l ≥ 0`?
[E](https://www.erdosproblems.com/203) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/203.lean)

**#855: ¿hay menos primos en un intervalo que al principio?**
Si `π(x)` cuenta los primos `≤ x`, ¿se cumple `π(x + y) ≤ π(x) + π(y)` para todos
los `x, y` suficientemente grandes?
*Ojo:* está relacionado con la segunda conjetura de Hardy–Littlewood, que
contradice a otra conjetura muy aceptada (la de las k-tuplas de primos). Por eso
muchos sospechan que la respuesta es no.
[E](https://www.erdosproblems.com/855) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/855.lean)

## Divisores y la función φ

**#1003: `φ(n) = φ(n + 1)`.**
¿Hay infinitas parejas de números consecutivos con el mismo `φ`?
*Ejemplos:* `n` = 1, 3, 15, 104, 164, 194, 255, 495… Por ejemplo, `φ(15) = φ(16) = 8`.
*Lo que se sabe:* son raras. Erdős, Pomerance y Sárközy (1987) acotaron cuántas hay.
[E](https://www.erdosproblems.com/1003) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1003.lean)

**#828: `φ(n)` divide a `n + a`.**
¿Para todo entero `a` hay infinitos `n` con `φ(n)` dividiendo a `n + a`?
[E](https://www.erdosproblems.com/828) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/828.lean)

**#913: exponentes distintos.**
¿Hay infinitos `n` tales que, al factorizar `n(n + 1)`, todos los exponentes son distintos?
*Ejemplos:* 3, 4, 7, 8, 16, 24, 27, 31… Por ejemplo, `7 · 8 = 2³ · 7¹`.
[E](https://www.erdosproblems.com/913) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/913.lean)

## Iteraciones (estilo Collatz)

**#414: `n ↦ n + τ(n)`.**
Si se repite `n ↦ n + τ(n)` partiendo de dos números cualesquiera, ¿las dos
sucesiones acaban coincidiendo?
*Ejemplo:* desde 1 se obtiene 1, 2, 4, 7, 9, …, y desde 3 se obtiene 3, 5, 7, 9, …: se juntan en el 7.
[E](https://www.erdosproblems.com/414) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/414.lean)

**#412: `n ↦ σ(n)`.**
La misma pregunta repitiendo la suma de divisores: para `m, n ≥ 2`, ¿existen
`i, j` con `σᵢ(m) = σⱼ(n)`?
[E](https://www.erdosproblems.com/412) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/412.lean)

## Cifras y potencias

**#406: potencias de 2 en base 3.**
¿Hay solo una cantidad finita de potencias de 2 que en base 3 se escriben solo con 0 y 1?
*Ejemplos:* solo 1, 4 = `11₃` y 256 = `100111₃` hasta 2⁴⁰⁰.
[E](https://www.erdosproblems.com/406) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/406.lean)

**#936: `2ⁿ + 1` potente.**
Un número es *potente* si cada primo que lo divide lo divide al cuadrado. ¿Hay
solo una cantidad finita de `n` con `2ⁿ + 1` potente?
*Ejemplos:* hasta `n = 63` solo `n = 3` (`9 = 3²`).
[E](https://www.erdosproblems.com/936) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/936.lean)

## Series: ¿irracionales?

**#68, #249 y #251.** ¿Son irracionales estas sumas?

- `1/(2!−1) + 1/(3!−1) + 1/(4!−1) + ⋯` (#68)
- `φ(1)/2 + φ(2)/4 + φ(3)/8 + ⋯` (#249)
- `2/2 + 3/4 + 5/8 + 7/16 + ⋯`, con los primos en los numeradores (#251)

[E68](https://www.erdosproblems.com/68) · [E249](https://www.erdosproblems.com/249) · [E251](https://www.erdosproblems.com/251)

## Geometría

**#212: Erdős–Ulam.**
¿Existe un conjunto de puntos **denso** en el plano tal que todas las distancias
entre sus puntos sean números racionales?
*Lo que se sabe:* si la conjetura de Bombieri–Lang es cierta, la respuesta es no
(Tao, Shaffaf).
[E](https://www.erdosproblems.com/212) · [L](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/212.lean)

---

## Cuál elegir para empezar

- **Para explorar con el ordenador:** #376, #1072, #1003 y #913. Generan ejemplos
  y sucesiones de la OEIS, y se pueden formular conjeturas más finas. Ningún
  cálculo finito prueba "hay infinitos", pero sí puede sugerir el camino.
- **Para probar casos particulares en Lean:** #727 con `k = 2` (¿infinitos
  `n` además del 208?), #389 y #396 para `k` pequeños, y #414 desde puntos de
  partida concretos.
- **Los más difíciles de la lista:** #855 y #212, que están ligados a conjeturas
  profundas, y las series irracionales.
