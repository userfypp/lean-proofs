# Mapa de problemas abiertos de enunciado elemental

Problemas sin resolver cuyo enunciado se entiende con matemáticas de
bachillerato. Que se entiendan no quiere decir que sean fáciles: muchos llevan siglos abiertos.

- Fecha del estado: 26 de noviembre de 2026. Cada dato se contrastó con la
  fuente enlazada. Si una cifra no se pudo confirmar, no aparece, o aparece
  marcada *(sin confirmar)*.
- "Anunciado": preprint o anuncio sin revisión por pares.
- "Verificado hasta N" significa que se ha comprobado por ordenador para todos los casos
  hasta `N`. Eso no es una demostración.


## 1. Números primos

| Estado | Problema | Enunciado | Lo que se sabe | Fuente |
|---|---|---|---|---|
| abierto | Goldbach (fuerte) | Todo par `> 2` es suma de dos primos. | Verificado hasta 4·10¹⁸ (Oliveira e Silva et al., 2014). La versión débil (todo impar `> 5` es suma de tres primos) la probó Helfgott en 2013. | [Math. Comp.](https://www.ams.org/journals/mcom/2014-83-288/S0025-5718-2013-02787-1) · [Wikipedia](https://en.wikipedia.org/wiki/Goldbach%27s_weak_conjecture) |
| abierto | Primos gemelos | Hay infinitos primos `p` con `p + 2` también primo. | Hay infinitos pares de primos a distancia `≤ 246` (Polymath, 2014). En 2026 aparecieron preprints que bajan esa cota: 240 (Stadlmann), 212 (Axiom Math) y 186 (OpenAI) (anunciado). El objetivo es 2. | [Science News, sep 2026](https://www.sciencenews.org/article/human-math-record-twin-primes-openai) |
| abierto | Polignac | Para cada par `k` hay infinitos primos consecutivos que distan `k`. | Generaliza los gemelos (`k = 2`). Sin ningún caso probado. | [Wikipedia](https://en.wikipedia.org/wiki/Polignac%27s_conjecture) |
| abierto | Legendre | Entre `n²` y `(n+1)²` siempre hay un primo. | Verificado hasta `n² ≈ 2·10¹⁹`. | [Wikipedia](https://en.wikipedia.org/wiki/Legendre%27s_conjecture) |
| abierto | Andrica | `√pₙ₊₁ − √pₙ < 1` para primos consecutivos. | Implicaría Legendre. Comprobada numéricamente hasta cotas muy altas *(sin confirmar la cifra)*. | [Wikipedia](https://en.wikipedia.org/wiki/Andrica%27s_conjecture) |
| abierto | Oppermann | Hay un primo entre `n² − n` y `n²`, y otro entre `n²` y `n² + n`. | Más fuerte que Legendre. | [Wikipedia](https://en.wikipedia.org/wiki/Oppermann%27s_conjecture) |
| abierto | Landau: `n² + 1` | Hay infinitos primos de la forma `n² + 1`. | Hay infinitos `n² + 1` con como mucho 2 factores primos (Iwaniec, 1978). El mayor factor primo de `n² + 1` supera `n^1,312` (Grimmelt–Merikoski, 2025). | [Wikipedia](https://en.wikipedia.org/wiki/Landau%27s_problems) |
| abierto | Primos de Mersenne | ¿Hay infinitos primos `2ᵖ − 1`? | Se conocen 52. El mayor es `2¹³⁶²⁷⁹⁸⁴¹ − 1`, con 41 024 320 cifras (GIMPS, octubre de 2024). | [mersenne.org](https://www.mersenne.org/primes/) |
| abierto | Primos de Fermat | ¿Hay algún primo `2^(2ⁿ) + 1` más allá de 65 537? | Solo se conocen F₀…F₄. De F₅ a F₃₂ son compuestos, y F₃₃ es el menor caso sin decidir. | [Wikipedia](https://en.wikipedia.org/wiki/Fermat_number) |
| abierto | Sophie Germain | Hay infinitos primos `p` con `2p + 1` también primo. | Abierto. | [Wikipedia](https://en.wikipedia.org/wiki/Safe_and_Sophie_Germain_primes) |
| abierto | Primos de Fibonacci | ¿Hay infinitos números de Fibonacci primos? | Abierto. | [Wikipedia](https://en.wikipedia.org/wiki/Fibonacci_prime) |
| abierto | Wieferich | ¿Hay infinitos primos `p` con `p²` dividiendo a `2^(p−1) − 1`? | Solo se conocen 1093 y 3511. No hay más por debajo de 6,7·10¹⁵. | [Wikipedia](https://en.wikipedia.org/wiki/Wieferich_prime) |
| abierto | Wall–Sun–Sun | ¿Existe algún primo `p` con `p²` dividiendo a `F(p − (p/5))`? | No se conoce ninguno. Si existe, es mayor que 2⁶⁴ (PrimeGrid, 2022). | [Wikipedia](https://en.wikipedia.org/wiki/Wall%E2%80%93Sun%E2%80%93Sun_prime) |
| abierto | Gilbreath | Se escriben los primos, luego las diferencias absolutas entre vecinos, luego las diferencias de esas, y así sucesivamente: cada fila empieza por 1. | Verificado para primos `< 1,5·10¹⁵` (2026). | [Wikipedia](https://en.wikipedia.org/wiki/Gilbreath%27s_conjecture) |
| anunciado | Hipótesis de Riemann | Los ceros no triviales de la función ζ tienen parte real ½. Dicho de forma equivalente: el número de primos `≤ x` se aleja de `∫ dt/ln t` como mucho en un orden de `√x · ln x`. | Prueba anunciada el 20-11-2026 por L. Alpöge (Anthropic), hecha con Claude como prueba formal en Lean de unos 17 millones de líneas, que incluye la GRH para funciones L de Dirichlet. Varios expertos han compilado y verificado el código Lean (Rubinstein, Sutherland y otros): solo usa los 3 axiomas estándar. Pendiente: la exposición humana (265 páginas, en curso) aún no demuestra la desigualdad clave, y no hay revisión por pares. | [Página de Rubinstein](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) · [Scientific American](https://www.scientificamerican.com/article/anthropic-mathematician-claims-to-prove-riemann-hypothesis-most-famous-problem-in-all-of-math/) |

## 2. Divisores y números con nombre propio

| Estado | Problema | Enunciado | Lo que se sabe | Fuente |
|---|---|---|---|---|
| abierto | Perfectos impares | ¿Existe un impar igual a la suma de sus divisores propios? | Si existe, es `> 10¹⁵⁰⁰`, tiene al menos 101 factores primos (contados con multiplicidad) y su mayor factor primo es `> 10⁸`. | [Ochem–Rao 2012](https://www.ams.org/mcom/2012-81-279/S0025-5718-2012-02563-4/) |
| abierto | Infinitos perfectos | ¿Hay infinitos números perfectos? | Equivale a que haya infinitos primos de Mersenne, si no existen perfectos impares. | [Wikipedia](https://en.wikipedia.org/wiki/Perfect_number) |
| abierto | Cuasiperfectos | ¿Existe `n` cuya suma de divisores sea `2n + 1`? | Si existe, es un cuadrado impar `> 10³⁵` con al menos 7 factores primos distintos. | [Wikipedia](https://en.wikipedia.org/wiki/Quasiperfect_number) |
| abierto | Números raros impares | ¿Existe un impar abundante que no sea suma de ninguno de sus divisores? | Si existe, es `> 10²¹`. | [Wikipedia](https://en.wikipedia.org/wiki/Weird_number) |
| abierto | Números amigos | ¿Hay infinitos pares de números amigos? ¿Existe algún par con uno par y el otro impar? | Se conocen más de mil millones de pares, ninguno de paridad mixta. | [Wikipedia](https://en.wikipedia.org/wiki/Amicable_numbers) |
| abierto | Totiente de Lehmer | ¿Existe un compuesto `n` con `φ(n)` dividiendo a `n − 1`? | Si existe, es impar, libre de cuadrados, de Carmichael y con al menos 14 factores primos. | [Wikipedia](https://en.wikipedia.org/wiki/Lehmer%27s_totient_problem) |
| abierto | Carmichael (función φ) | Para cada `n`, ¿hay otro `m ≠ n` con `φ(m) = φ(n)`? | Cualquier contraejemplo sería enorme. | [Wikipedia](https://en.wikipedia.org/wiki/Carmichael%27s_totient_function_conjecture) |
| abierto | Giuga | Un `n` es primo si y solo si `1^(n−1) + ⋯ + (n−1)^(n−1) ≡ −1 (mod n)`. | Un contraejemplo impar tendría al menos 14 factores primos. | [Wikipedia](https://en.wikipedia.org/wiki/Giuga_number) |
| abierto | Sierpiński | ¿Es 78 557 el menor `k` impar con `k·2ⁿ + 1` compuesto para todo `n`? | Quedan 5 candidatos menores por descartar: 21 181, 22 699, 24 737, 55 459 y 67 607. | [Wikipedia](https://en.wikipedia.org/wiki/Sierpi%C5%84ski_number) |
| abierto | Riesel | Lo mismo con `k·2ⁿ − 1` y 509 203. | Quedan 41 candidatos (2024). | [Wikipedia](https://en.wikipedia.org/wiki/Riesel_number) |

## 3. Ecuaciones con números enteros

| Estado | Problema | Enunciado | Lo que se sabe | Fuente |
|---|---|---|---|---|
| abierto | Suma de tres cubos | ¿Todo `k` que no sea `≡ ±4 (mod 9)` es `x³ + y³ + z³` con enteros? | 33 y 42 se resolvieron en 2019. Por debajo de 1000 faltan 114, 390, 627, 633, 732, 921 y 975. | [Wikipedia](https://en.wikipedia.org/wiki/Sums_of_three_cubes) |
| abierto | Erdős–Straus | Para todo `n ≥ 2`, `4/n = 1/x + 1/y + 1/z` con enteros positivos. | Verificado hasta 10¹⁷. | [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Straus_conjecture) |
| abierto | Brocard | ¿`n! + 1 = m²` tiene más soluciones que `n = 4, 5, 7`? | No hay más hasta `n ≤ 10¹⁵` *(sin confirmar la cota)*. | [Wikipedia](https://en.wikipedia.org/wiki/Brocard%27s_problem) |
| abierto | Beal | Si `Aˣ + Bʸ = Cᶻ` con `x, y, z > 2`, entonces `A`, `B` y `C` tienen un factor común. | Generaliza el último teorema de Fermat. Tiene un premio de 1 millón de dólares. | [Wikipedia](https://en.wikipedia.org/wiki/Beal_conjecture) |
| abierto | Conjetura abc | Si `a + b = c` son coprimos, `c` rara vez supera al producto de los primos que dividen a `abc`. | La prueba de Mochizuki (IUT) no tiene consenso. En 2026 hubo intentos de formalizarla en Lean, sin éxito por ahora. | [nLab](https://ncatlab.org/nlab/show/inter-universal+Teichm%C3%BCller+theory) |
| abierto | Euler (sumas de potencias) | ¿Hacen falta al menos `k` potencias `k`-ésimas para sumar otra potencia `k`-ésima? | Falsa para `k = 4` (Elkies, 1986) y `k = 5` (`27⁵ + 84⁵ + 110⁵ + 133⁵ = 144⁵`). Para `k ≥ 6` no se conoce contraejemplo. | [Wikipedia](https://en.wikipedia.org/wiki/Euler%27s_sum_of_powers_conjecture) |
| abierto | Cuboide perfecto | ¿Existe un ortoedro con aristas, diagonales de las caras y diagonal espacial enteras? | Si existe, su arista impar es `> 2,5·10¹³`. | [Wikipedia](https://en.wikipedia.org/wiki/Euler_brick) |
| abierto | Cuadrado mágico de cuadrados | ¿Existe un cuadrado mágico 3×3 con nueve cuadrados perfectos distintos? | No se conoce ninguno. | [Wikipedia](https://en.wikipedia.org/wiki/Magic_square_of_squares) |

## 4. Sucesiones e iteraciones

| Estado | Problema | Enunciado | Lo que se sabe | Fuente |
|---|---|---|---|---|
| abierto | Collatz (3n + 1) | Si `n` es par se divide entre 2; si es impar, se pasa a `3n + 1`. ¿Se llega siempre a 1? | Verificado para todo `n < 2⁷¹` (Barina, 2025). Tao (2019) probó que *casi todas* las órbitas bajan casi hasta 1. | [Barina 2025](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture) |
| abierto | 196 (Lychrel) | Si se suma 196 con su número al revés y se repite, ¿se llega a un palíndromo? | No tras más de mil millones de iteraciones. | [Wikipedia](https://en.wikipedia.org/wiki/Lychrel_number) |
| abierto | Sucesión alícuota de 276 | Se reemplaza `n` por la suma de sus divisores propios. ¿Termina, entra en un ciclo o crece sin límite? | 276 es el menor número cuyo destino se desconoce. | [Zimmermann](https://members.loria.fr/PZimmermann/records/aliquot.html) |

## 5. Constantes y números reales

| Estado | Problema | Enunciado | Lo que se sabe | Fuente |
|---|---|---|---|---|
| abierto | γ de Euler | ¿Es irracional `γ = lím (1 + ½ + ⋯ + 1/n − ln n) ≈ 0,5772`? | Si fuera una fracción, su denominador tendría más de 244 663 cifras. | [Wikipedia](https://en.wikipedia.org/wiki/Euler%E2%80%93Mascheroni_constant) |
| abierto | e + π, e·π | ¿Son irracionales? | Se sabe que al menos uno de los dos es trascendente. | [Wikipedia](https://en.wikipedia.org/wiki/Transcendental_number) |
| abierto | ζ(5) | ¿Es irracional `1 + 1/2⁵ + 1/3⁵ + ⋯`? | Al menos uno de ζ(5), ζ(7), ζ(9) y ζ(11) es irracional (Zudilin, 2001). ζ(3) sí lo es (Apéry, 1978). | [Zudilin](https://arxiv.org/abs/math/0206176) |
| abierto | Constante de Catalan | ¿Es irracional `1 − 1/3² + 1/5² − ⋯`? | Abierto. | [Wikipedia](https://en.wikipedia.org/wiki/Catalan%27s_constant) |
| abierto | Normalidad de π, e, √2 | ¿Aparecen todas las cifras, y todos los bloques de cifras, con la misma frecuencia? | No se ha probado para ninguna constante "natural". | [Wikipedia](https://en.wikipedia.org/wiki/Normal_number) |

## 6. Geometría

| Estado | Problema | Enunciado | Lo que se sabe | Fuente |
|---|---|---|---|---|
| abierto | Cuadrado inscrito (Toeplitz) | ¿Toda curva cerrada sin cruces tiene cuatro puntos que forman un cuadrado? | Probado para curvas suaves, convexas, analíticas y algunas lipschitzianas (Greene–Lobb, 2024). El caso general sigue abierto. | [Wikipedia](https://en.wikipedia.org/wiki/Inscribed_square_problem) |
| abierto | Hadwiger–Nelson | ¿Cuántos colores hacen falta para pintar el plano sin que dos puntos a distancia 1 tengan el mismo color? | Entre 5 y 7. El 5 se probó en 2018 (de Grey). | [Wikipedia](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem) |
| anunciado | Sofá móvil | ¿Cuál es el sofá de mayor área que gira en un pasillo en L de ancho 1? | Baek (2024) afirma que el óptimo es el de Gerver (área ≈ 2,2195). Es un preprint de 119 páginas, sin publicar. | [arXiv 2411.19826](https://arxiv.org/abs/2411.19826) |
| abierto | Final feliz (Erdős–Szekeres) | ¿Bastan `2ⁿ⁻² + 1` puntos en posición general para encontrar `n` que formen un polígono convexo? | Probado para `n ≤ 6` (hacen falta 17 puntos para el hexágono). | [Wikipedia](https://en.wikipedia.org/wiki/Happy_ending_problem) |
| abierto | No tres en línea | ¿Se pueden poner `2n` puntos en una cuadrícula `n×n` sin tres alineados, para todo `n`? | Hay soluciones conocidas para `n ≤ 78` salvo 75 y 77. Se cree que falla para `n` grande. | [MathWorld](https://mathworld.wolfram.com/No-Three-in-a-LineProblem.html) |
| abierto | Triángulo de Heilbronn | Con `n` puntos en un cuadrado unidad, ¿cuánto puede valer como máximo el área del menor triángulo que forman? | La cota superior asintótica es `n^(−8/7−1/2000)` (2023). | [arXiv 2305.18253](https://arxiv.org/abs/2305.18253) |
| abierto | Triángulos de Kobon | ¿Cuántos triángulos que no se solapan se pueden formar, como máximo, con `k` rectas? | Se conocen los valores para algunos `k`. En general está abierto. | [MathWorld](https://mathworld.wolfram.com/KobonTriangle.html) |
| abierto | Cubierta universal de Lebesgue | ¿Cuál es el área mínima de una forma que cubra cualquier figura de diámetro 1? | El área está entre 0,832 y 0,8441. | [Wikipedia](https://en.wikipedia.org/wiki/Lebesgue%27s_universal_covering_problem) |
| abierto | Gusano de Moser | ¿Cuál es el área mínima que cubre cualquier curva de longitud 1? | Abierto. Se conocen cotas. | [Wikipedia](https://en.wikipedia.org/wiki/Moser%27s_worm_problem) |
| abierto | Heesch | ¿Qué valores puede tomar el número de Heesch de una forma (cuántas capas de copias suyas pueden rodearla)? | El mayor valor finito conocido en el plano es 6. | [MathWorld](https://mathworld.wolfram.com/HeeschNumber.html) |
| abierto | Número de besos | ¿Cuántas esferas iguales pueden tocar a una central? | Solo se conoce en las dimensiones 1, 2, 3, 4, 8 y 24. AlphaEvolve (IA, 2025) mejoró la cota en dimensión 11 (593). | [Wikipedia](https://en.wikipedia.org/wiki/Kissing_number) |
| abierto | Empaquetar cuadrados | ¿Cuál es el menor cuadrado que contiene `n` cuadrados unidad? | Solo hay pocos `n` resueltos. Para 11 hay un anuncio de 2026 *(sin confirmar)*. | [Erich Friedman / Trump](https://www.trump.de/square-packing) |
| abierto | Thomson / Tammes | ¿Cómo se colocan `n` puntos en una esfera para minimizar su energía (Thomson) o maximizar la distancia mínima entre ellos (Tammes)? | Solo están resueltos para pocos `n` (Tammes: `n ≤ 14` y `n = 24`). | [Wikipedia](https://en.wikipedia.org/wiki/Tammes_problem) |
| abierto | Kakeya (dimensión ≥ 4) | Un conjunto que contiene un segmento en cada dirección, ¿tiene dimensión completa? | Resuelto en dimensión 3 (Wang–Zahl, 2025). Abierto en dimensión 4 o más. | [Quanta](https://www.quantamagazine.org/once-in-a-century-proof-settles-maths-kakeya-conjecture-20250314/) |
| abierto | Distancias distintas | ¿Cuántas distancias distintas determinan, como mínimo, `n` puntos del plano? | Guth–Katz (2010) probaron `≳ n/log n`. La cifra exacta de Erdős sigue abierta. | [arXiv 1011.4105](https://arxiv.org/abs/1011.4105) |

## 7. Combinatoria y grafos

| Estado | Problema | Enunciado | Lo que se sabe | Fuente |
|---|---|---|---|---|
| abierto | Corredor solitario | `k` corredores con velocidades distintas recorren una pista circular. ¿Cada uno queda en algún momento a distancia `≥ 1/k` de todos los demás? | Probado hasta 10 corredores (2025, con ayuda de ordenador). | [arXiv 2509.14111](https://arxiv.org/abs/2509.14111) · [arXiv 2511.22427](https://arxiv.org/abs/2511.22427) |
| abierto | Frankl (cerrados por unión) | En una familia finita de conjuntos cerrada por uniones, ¿algún elemento está en al menos la mitad de ellos? | Probado con el 38 % en lugar del 50 % (Gilmer y otros, 2022-23). | [arXiv 2212.12500](https://arxiv.org/abs/2212.12500) |
| abierto | Ramsey R(5,5) | ¿Cuántas personas hacen falta para garantizar 5 que se conozcan todas entre sí o 5 que no se conozca ninguna? | Entre 43 y 46 (2024). | [arXiv 2409.15709](https://arxiv.org/abs/2409.15709) |
| abierto | Número de Schur S(6) | ¿Hasta qué `n` se pueden colorear `1…n` con 6 colores sin `a + b = c` monocromático? | S(5) = 160 (2017, con SAT). S(6) ≥ 536. | [Wikipedia](https://en.wikipedia.org/wiki/Schur%27s_theorem) |
| abierto | Girasol (Erdős–Rado) | ¿Toda familia grande de conjuntos de tamaño `k` contiene 3 cuya intersección dos a dos sea siempre la misma? ¿Basta con un tamaño `Cᵏ`? | Probado con `≈ (log k)ᵏ` (2021). | [Annals 2021](https://annals.math.princeton.edu/2021/194-3/p05) |
| abierto | Árbol gracioso | ¿Todo árbol admite numerar sus vértices con `0…n` de modo que las diferencias en las aristas sean todas distintas? | Verificado hasta 35 vértices. | [MathWorld](https://mathworld.wolfram.com/GracefulTreeConjecture.html) |
| abierto | Reconstrucción | ¿Queda determinado un grafo por la colección de los grafos que resultan de quitarle un vértice? | Verificado hasta 11 vértices. | [Wikipedia](https://en.wikipedia.org/wiki/Reconstruction_conjecture) |
| abierto | Hadwiger (grafos) | Si un grafo no contiene `Kₜ` como menor, ¿se puede colorear con `t − 1` colores? | La versión lineal (con `Ct` colores) la probaron Norin–Steiner con GPT-6 Astra en octubre de 2026 (anunciado). La original sigue abierta. | [arXiv 2610.05291](https://arxiv.org/abs/2610.05291) |
| abierto | Erdős–Gyárfás | ¿Todo grafo con grado mínimo ≥ 3 tiene un ciclo de longitud potencia de 2? | Probado solo en casos especiales. | [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s_conjecture) |
| abierto | Černý | ¿Todo autómata sincronizable de `n` estados tiene una palabra de sincronización de longitud `≤ (n−1)²`? | La mejor cota conocida es `≈ 0,165·n³`. | [Wikipedia](https://en.wikipedia.org/wiki/Synchronizing_word) |
| abierto | Segunda vecindad (Seymour) | ¿Todo grafo dirigido sin ciclos de longitud 2 tiene un vértice con al menos tantos vecinos a distancia 2 como a distancia 1? | Probado solo en casos especiales. | [Wikipedia](https://en.wikipedia.org/wiki/Second_neighborhood_problem) |
| abierto | 1/3–2/3 | En todo orden parcial que no sea total, ¿hay dos elementos `x`, `y` con probabilidad entre 1/3 y 2/3 de que `x` quede antes que `y` en una ordenación total al azar? | Probado con 0,276 en lugar de 1/3. | [Wikipedia](https://en.wikipedia.org/wiki/1/3%E2%80%932/3_conjecture) |
| abierto | Base de Rota | Dadas `n` bases de un espacio de dimensión `n`, ¿se pueden reordenar en `n` bases que tomen un vector de cada una? | Probada la versión asintótica (2025). | [arXiv 2508.05601](https://arxiv.org/abs/2508.05601) |
| abierto | Grafo 99 de Conway | ¿Existe un grafo de 99 vértices donde cada arista está en un único triángulo y cada par no adyacente tiene exactamente 2 vecinos comunes? | Hay un premio de 1000 dólares sin cobrar. | [Wikipedia](https://en.wikipedia.org/wiki/Conway%27s_99-graph_problem) |
| abierto | Matrices de Hadamard | ¿Existe una matriz `±1` con filas ortogonales para todo orden múltiplo de 4? | En 2026 se construyeron los 12 órdenes `< 2000` que faltaban, incluido el famoso 668. Quedan 85 órdenes `< 10 000` sin matriz conocida. | [arXiv 2610.27175](https://arxiv.org/abs/2610.27175) |

## 8. Computación

| Estado | Problema | Enunciado | Lo que se sabe | Fuente |
|---|---|---|---|---|
| abierto | Busy Beaver BB(6) | ¿Cuántos pasos puede dar, como máximo, una máquina de Turing de 6 estados que acaba parándose? | BB(5) = 47 176 870, probado en Coq en 2024. BB(6) está abierto. Algunas máquinas que faltan por decidir ("cryptids", como *Antihydra*) equivalen a problemas tipo Collatz. | [bbchallenge](https://wiki.bbchallenge.org/wiki/BB%286%29) |
| abierto | Reglas de Golomb | ¿Cuál es la regla más corta con `n` marcas cuyas distancias sean todas distintas? | Probado hasta 28 marcas (distributed.net, 2022). La de 29 está en búsqueda. | [distributed.net](https://www.distributed.net/OGR) |
| abierto | Número de Dedekind D(10) | ¿Cuántas funciones booleanas monótonas de 10 variables hay? | D(9) se calculó en 2023 (42 cifras). | [arXiv 2304.03039](https://arxiv.org/abs/2304.03039) |
| abierto | P vs NP | Si una solución se comprueba rápido, ¿también se encuentra rápido? | Abierto. Es uno de los problemas del milenio (premio de 1 M$). | [Clay](https://www.claymath.org/millennium/p-vs-np/) |


## 9. Resueltos o refutados recientemente (ya no son abiertos)

Muchas listas antiguas todavía los dan como abiertos.

| Problema | Qué pasó | Fuente |
|---|---|---|
| Kakeya en dimensión 3 | Probada (Wang–Zahl, 2025). | [Quanta](https://www.quantamagazine.org/once-in-a-century-proof-settles-maths-kakeya-conjecture-20250314/) |
| Distancias unitarias de Erdős (`n^(1+o(1))`) | Refutada por un modelo de OpenAI (mayo de 2026). La versión verificada la publicaron Alon, Gowers y otros. | [arXiv 2605.20695](https://arxiv.org/abs/2605.20695) |
| Doble cubrimiento por ciclos | Prueba anunciada por OpenAI (julio de 2026) (anunciado), con una exposición de Oum. | [arXiv 2607.16356](https://arxiv.org/abs/2607.16356) |
| Conjetura de Chvátal (1972) | Prueba de Chang, H. Liu y M. Liu (septiembre de 2026) (anunciado). | [arXiv 2609.19123](https://arxiv.org/abs/2609.19123) |
| Hadamard de orden 668 | Construida (2026). | [arXiv 2610.27175](https://arxiv.org/abs/2610.27175) |
| Conjetura bunkbed | Refutada (2024, con un grafo de 7222 vértices). | [arXiv 2410.02545](https://arxiv.org/abs/2410.02545) |
| BB(5) | Calculado y verificado en Coq (2024). | [bbchallenge](https://bbchallenge.org) |
| Corredor solitario con 8, 9 y 10 corredores | Probado (2025). | ver § 7 |
| Decenas de problemas de Erdős | Resueltos con IA entre 2025 y 2026 (GPT-5.x, Aristotle, Aletheia…). Algunos resultaron estar ya resueltos en la literatura. | [Wiki de Tao](https://github.com/teorth/erdosproblems/wiki/AI-contributions-to-Erd%C5%91s-problems) |

## 10. Dónde seguir y cómo participar

- [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  (Google DeepMind): enunciados de conjeturas abiertas ya escritos en Lean 4 con
  Mathlib. Es el punto de partida natural para atacar alguna con IA + Lean.
- [erdosproblems.com](https://www.erdosproblems.com): más de 1200 problemas de
  Erdős. En agosto de 2026 había unos 650 abiertos. Muchos tienen enunciados muy
  elementales.
- Computación distribuida, donde un ordenador personal aporta de verdad:
  [GIMPS](https://www.mersenne.org) (Mersenne), [PrimeGrid](https://www.primegrid.com)
  (Sierpiński, Riesel…), [bbchallenge](https://bbchallenge.org) (BB(6)) y
  [distributed.net](https://www.distributed.net) (Golomb).
