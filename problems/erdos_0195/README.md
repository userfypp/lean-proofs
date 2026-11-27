# Erdős #195: notas de trabajo

**Enunciado.** ¿Cuál es el mayor k tal que toda permutación de ℤ contiene una progresión aritmética monótona de k términos? Se sabe que 3 ≤ k ≤ 4. Para ver que k = 3 bastaría construir una permutación de ℤ sin progresiones monótonas de 4 términos.

**Estado: descartado, sin resultado.**

## Observación clave

Si en el orden aparecen a, b y luego x, con a, b, x en progresión (x = 2b − a), entonces e = 2x − b tiene que estar colocado **antes** que x; si no, a, b, x, e sería monótona. Por tanto, colocar un valor exige haber colocado otro antes, y esa exigencia se encadena.

## Experimentos (`scripts/erdos195/`)

| Script | Idea | Resultado |
|---|---|---|
| `gen.py` + `ap4.c` | Bloques diádicos ±[2^k, 2^{k+1}) ordenados por paridad recursiva (4 variantes) | Las 4 tienen 4-PA monótonas en las primeras 4–8 posiciones |
| `greedy.c` | Voraz: coloca el menor \|x\| que respete la regla anterior | Nunca coloca −5, 6, 7, …: cadenas de exigencias infinitas |
| `dep.py` | Voraz que resuelve primero las exigencias (profundidad 5–40) | Falla en x = 5; las exigencias crecen exponencialmente (hasta ~10⁴) |

`ap4.c` lee `n` y luego `n` enteros y cuenta las 4-PA monótonas (crecientes y decrecientes).

## Conclusión

Las construcciones ingenuas fallan por la cadena de exigencias. Una construcción real necesitaría una estructura global que nunca deje "cabezas" de 3-PA monótonas con continuación pendiente; no la encontré.
