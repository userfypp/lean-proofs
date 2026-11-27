# Erdős #647: notas de trabajo

**Enunciado.** ¿Hay algún n > 24 con max_{m<n}(m + τ(m)) ≤ n + 2?

**Estado: búsqueda sin ejemplos.**

- `scripts/erdos647/s647.c` (criba segmentada de τ) recorre n ≤ 10⁹: solo aparecen n = 2, 3, 4, 5, 6, 8, 10, 12, 24.
- Casi soluciones (max − n ≤ 6): la última es n = 1078. Desaparecen pronto, así que la respuesta es casi seguro "no".
- Una prueba de "no" necesitaría, para cada n, un m cercano con τ(m) ≥ n − m + 3. Las congruencias no bastan: con n ≡ 0 (mod M) y la conjetura de Dickson, los n − j pueden tener solo τ = 2τ(j) ≤ j + 2 para j acotado. Hace falta controlar los cofactores grandes, lo que no sé hacer.
