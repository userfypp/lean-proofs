# Erdős #203: notas de trabajo (descartado por ahora)

Pregunta: ¿existe $m$ con $(m,6)=1$ tal que $2^k3^\ell m+1$ no es primo para ningún $k,\ell\ge0$?

## Enfoque probado: recubrimiento por congruencias en 2D

Para un primo $p\ge5$, sea $G_p=\langle 2,3\rangle\subseteq(\mathbb Z/p)^\times$ y $d_p=|G_p|$.

- $p$ divide a $2^k3^\ell m+1$ exactamente cuando $(k,\ell)$ está en una clase lateral de un
  retículo $L_p\subset\mathbb Z^2$ de índice $d_p$.
- Esa condición equivale a una forma lineal: $\alpha_p k+\beta_p\ell\equiv c_p\pmod{d_p}$.

Para cada $M$, sumamos $\sum 1/d_p$ sobre los primos $p<10^7$ en los que los órdenes de 2 y de 3
dividen a $M$:

| $M$ | 2520 | 5040 | 55440 | 720720 | 12252240 |
|---|---|---|---|---|---|
| $\sum 1/d_p$ | 0.917 | 1.021 | 1.163 | 1.249 | 1.316 |

En 1D (números de Sierpiński), una densidad poco mayor que 1 basta porque los módulos se
anidan. En 2D, en cambio, las clases de primos distintos se cortan casi siempre: las formas
lineales no son compatibles módulo los mcd. Por ejemplo:

- $p=5$: $k+3\ell \bmod 4$.
- $p=13$: $k+4\ell \bmod 12$.

Así, la cobertura real se parece a $1-\prod(1-1/d_p)\approx0.7$, lejos de 1. Las factorizaciones
algebraicas ($m=x^3$, o $m=x^4$ con $4y^4+1$) solo añaden en torno a $0.2$ de densidad. Además,
obligan a usar residuos de potencias módulo $p$, lo que resta libertad.

**Conclusión:** sin una idea nueva, el recubrimiento no llega. Se descarta.
