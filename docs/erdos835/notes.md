# Erdős #835: notas de trabajo

**Enunciado.** ¿Existe k > 2 tal que los k-subconjuntos de {1,…,2k} admiten una coloración con k+1 colores en la que todo (k+1)-subconjunto ve los k+1 colores? Equivale a χ(J(2k,k)) = k+1.

**Estado: resultado parcial. P(10) y P(12) son falsas; ver [proof.md](proof.md).** Las notas siguientes son del primer intento.

## Reducción (propia)

1. Dos k-subconjuntos con k−1 elementos en común caben en un mismo (k+1)-subconjunto, así que deben tener colores distintos. Cada clase de color es entonces un código con intersecciones ≤ k−2, de tamaño ≤ C(2k,k−1)/k = C(2k,k)/(k+1).
2. Con k+1 colores, cada clase alcanza esa cota y es un sistema de Steiner S(k−1,k,2k). Por tanto, una coloración así es lo mismo que un *large set* de S(k−1,k,2k).
3. Los cocientes λ_j = C(k+j,j)/(k+1) son enteros para todo j si y solo si k+1 es primo. Para k+1 compuesto no hay coloración, lo que coincide con el resultado de Ma–Tang.
4. Los números de intersección de bloques de S(k−1,k,2k) salen no negativos para todo k+1 primo ≤ 59 (n_0 = 1: el complemento de un bloque es un bloque). No dan obstrucción.
5. Al derivar, un large set de S(k−1,k,2k) da large sets de S(t,t+1,k+1+t) para todo t. Con t = 2 sale el caso k = 4 (no hay large set de STS(7)); los demás quedan abiertos.

**Conclusión.** El caso abierto (k+1 primo ≥ 11) equivale a la existencia de large sets de S(k−1,k,2k), lo que está fuera del alcance de la teoría de diseños actual. Mis pasos 1–3 reproducen lo ya conocido.
