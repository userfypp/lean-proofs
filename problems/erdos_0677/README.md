# Erdős #677: notas de trabajo

**Enunciado.** Sea M(n,k) = mcm(n+1,…,n+k). ¿Es M(m,k) ≠ M(n,k) para todo m ≥ n+k?

**Estado: búsqueda sin colisiones.**

- `scripts/erdos677/s677.c` compara las firmas de potencias de primos (con hash de 64 bits): no hay colisiones con m ≥ n + k para 2 ≤ k ≤ 12 y n, m < 2·10⁶.
- Observación: la ventana de m no puede contener ningún primo mayor que n+k. Por tanto, sus k elementos deben ser (n+k)-lisos, lo que lleva a problemas de tipo Størmer.
