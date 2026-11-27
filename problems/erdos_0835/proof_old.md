# Erdős #835: los casos k = 10 y k = 12

## Enunciado

Para k ≥ 1, decimos que k cumple la **propiedad P(k)** si existe una coloración

c : {k-subconjuntos de [2k]} → {1, …, k+1}

tal que, para todo (k+1)-subconjunto A ⊆ [2k], los k-subconjuntos de A reciben los k+1 colores. Erdős pregunta si P(k) se cumple para algún k > 2. Equivale a que el número cromático del grafo de Johnson J(2k, k) sea k+1.

**Estado previo.** Se sabía que P(k) falla para 3 ≤ k ≤ 9, para todo k impar y, por Ma y Tang, para todo k con k+1 compuesto. Los casos abiertos son, por tanto, k ≥ 10 con k+1 primo: k = 10, 12, 16, 18, 22, …

**Resultado.** P(10) y P(12) son falsas. La prueba es corta y se reduce a dos teoremas de no existencia de sistemas de Steiner.

## Definiciones

Un **sistema de Steiner** S(t, K, v) es una familia 𝓑 de K-subconjuntos (bloques) de un conjunto de v puntos tal que cada t-subconjunto está contenido en exactamente un bloque.

## 1. Cada clase de color es un sistema de Steiner

**Lema 1.** Supongamos P(k) con coloración c. Si S ≠ T son k-subconjuntos con |S ∪ T| = k + 1, entonces c(S) ≠ c(T).

*Prueba.* A = S ∪ T tiene k+1 elementos y exactamente k+1 subconjuntos de tamaño k. Por P(k), esos k+1 subconjuntos toman los k+1 colores, así que c es inyectiva sobre ellos. Como S y T están entre ellos y son distintos, c(S) ≠ c(T). ∎

**Proposición 2.** Supongamos P(k) con k ≥ 1. Para cada color i, la clase 𝓒_i = {S : c(S) = i} es un sistema de Steiner S(k−1, k, 2k).

*Prueba.* Sea U un (k−1)-subconjunto de [2k]. Los k-subconjuntos que contienen a U son U ∪ {y} con y ∉ U; hay 2k − (k−1) = k+1. Para y ≠ y′, la unión de U ∪ {y} y U ∪ {y′} es U ∪ {y, y′}, que tiene k+1 elementos. Por el lema 1, los k+1 conjuntos U ∪ {y} tienen colores distintos dos a dos. Son k+1 colores distintos entre k+1 posibles, así que aparecen todos, y cada uno exactamente una vez. En particular, exactamente un k-conjunto de color i contiene a U. ∎

*Observación.* El recíproco también vale: si los k-subconjuntos de [2k] se parten en k+1 sistemas S(k−1, k, 2k) (un *large set*), la partición da una coloración con P(k). Por tanto, P(k) equivale a la existencia de un large set de S(k−1, k, 2k).

## 2. Diseños derivados

**Lema 3.** Si existe S(t+1, K+1, v+1), existe S(t, K, v).

*Prueba.* Fijamos un punto x. Los bloques que contienen a x, sin x, forman una familia de K-subconjuntos de los v puntos restantes. Un t-subconjunto T de esos puntos está en un bloque derivado B ∖ {x} exactamente cuando T ∪ {x} ⊆ B. Como T ∪ {x} está en exactamente un bloque, T está en exactamente un bloque derivado. ∎

**Corolario 4.** Si P(k) y 0 ≤ t ≤ k − 1, existe un sistema de Steiner S(t, t+1, k+1+t).

*Prueba.* Por la proposición 2 existe S(k−1, k, 2k). Aplicamos el lema 3 k−1−t veces y llegamos a S(t, t+1, 2k − (k−1−t)) = S(t, t+1, k+1+t). ∎

## 3. Los casos k = 10 y k = 12

Con t = 4, el corolario 4 da: **si P(k), existe S(4, 5, k+5).**

- k = 10 necesitaría S(4, 5, 15). No existe ningún S(4, 5, 15): es un resultado clásico que aparece en las tablas estándar de sistemas de Steiner. Lo estamos verificando de forma independiente con una búsqueda exhaustiva (`scripts/erdos835/steiner.c`, sección «Cálculo»).
- k = 12 necesitaría S(4, 5, 17). No existe ningún S(4, 5, 17), por el teorema de Östergård y Pottonen (*There exists no Steiner system S(4,5,17)*, J. Combin. Theory Ser. A 115 (2008)).

**Teorema.** P(10) y P(12) son falsas; es decir, χ(J(20,10)) ≥ 12 y χ(J(24,12)) ≥ 14.

## Observaciones

- **Divisibilidad.** Las condiciones de divisibilidad de S(k−1, k, 2k) son λ_j = C(k+j, j)/(k+1) ∈ ℤ para 1 ≤ j ≤ k. Se cumplen si y solo si k+1 es primo. Esto recupera, con otro argumento, el caso compuesto de Ma y Tang.
- **k = 4.** Al derivar dos veces más el large set se obtiene un large set de STS(7), que no existe. Es otra prueba de que P(4) falla.
- **Siguientes casos.** Para k = 16 haría falta S(4, 5, 21). Para k = 18 existen S(4, 5, 23) y S(5, 6, 24), así que el método necesitaría S(6, 7, 25). La existencia de estos sistemas es desconocida, y el método no decide esos casos.

## Cálculo

`scripts/erdos835/steiner.c` busca S(t, t+1, v) como problema de recubrimiento exacto con *dancing links*. Para S(4, 5, 15) usa estas normalizaciones, todas sin pérdida de generalidad:

- {0,1,2,3,4} es un bloque.
- Los otros bloques que contienen {0,1,2} emparejan los diez puntos restantes, así que son {0,1,2,5,6}, {0,1,2,7,8}, …, {0,1,2,13,14}.
- El bloque que contiene {0,1,3,5} es {0,1,3,5,7}.

Uso: `./steiner 15 4 0,1,2,3,4 0,1,2,5,6 0,1,2,7,8 0,1,2,9,10 0,1,2,11,12 0,1,2,13,14 0,1,3,5,7`. Para repartir el trabajo entre procesos se usan las variables `NP`, `ID` y `SPLIT`.

Comprobaciones: con las mismas normalizaciones, el programa encuentra S(4,5,11), S(3,4,8) y S(2,3,7). Su versión contadora da los 6 STS(7) y los 6 SQS(8) que contienen un bloque fijo, como corresponde.

## Formalización

`proofs/erdos835/` demuestra en Lean 4, sin `sorry` ni axiomas nuevos:

- la proposición 2 y el corolario 4 (`steiner_of_property`);
- `not_property_10 : ¬ SteinerExists 4 5 15 → ¬ Property 10`;
- `not_property_12 : ¬ SteinerExists 4 5 17 → ¬ Property 12`.

`Property` es una copia literal de la definición de formal-conjectures. Las dos no existencias se dejan como hipótesis explícitas, no como axiomas, porque son resultados de cálculo exhaustivo.
