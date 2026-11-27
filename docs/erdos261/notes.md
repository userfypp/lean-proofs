# Erdős #261 (iii): notas de trabajo (enfoque propio, sin demostración todavía)

Pregunta abierta: ¿existe un racional $x$ con al menos $2^{\aleph_0}$ representaciones
$x=\sum_k a_k/2^{a_k}$ con $a_k$ enteros positivos distintos (sucesión infinita)?

No se ha leído el foro de erdosproblems ni propuestas de otros. La familia
$n_m=2^{m+1}-m-2$, con $f(n_m)=\sum_{n_m<k\le n_m+m}f(k)$ y $f(k)=k2^{-k}$, la dedujimos aquí
por nuestra cuenta. Después vimos que es la de Borwein–Loring (1990), citada en
formal-conjectures.

## 1. Reducción a una dinámica entera

Sea $A$ una representación de $y$ y sea $r_k=y-\sum_{a\in A,\,a<k}f(a)$. Definimos
$z_k=2^k r_k-(k+1)$ (desviación respecto de "la mitad de la cola"). Entonces:

- $z_{k+1}=2z_k-k\,s_k$, con $s_k=+1$ si $k\in A$ y $s_k=-1$ si no.
- Toda representación cumple $|z_k|\le k+1$ para todo $k$. Recíprocamente, cada sucesión con
  esa cota define una representación.
- Si $|z_k|\ge 2$, la elección está forzada: $s_k=\operatorname{sign} z_k$. Solo hay
  bifurcación cuando $|z_k|\le 1$.
- $z=\pm(k+1)$ son estados absorbentes (cola completa o representación finita), y no se
  entra en ellos desde fuera sin elegirlo.
- Si $y$ es diádico, los $z_k$ son enteros a partir de cierto punto.

El conjunto de representaciones es un cerrado de $\{0,1\}^{\mathbb N}$. Por tanto es numerable
o tiene cardinal $2^{\aleph_0}$.

## 2. El caso $y=1$

Para $y=1$ se tiene $z_1=0$ ("centro"). Desde un centro, las dos elecciones dan órbitas simétricas
($z\leftrightarrow -z$). Esas dos órbitas no se separan de nuevo hasta volver juntas al centro,
porque las bifurcaciones en $|z|=1$ solo dan una rama no trivial. Por eso las representaciones
infinitas no triviales de $1$ son exactamente $2^{Z}$, donde $Z$ es el número de ceros de la
órbita canónica $\Omega$:

$$z_1=0,\qquad z_{k+1}=\begin{cases}-k & z_k=0\\ 2z_k-k & z_k>0\\ 2z_k+k & z_k<0.\end{cases}$$

**Equivalencia (demostrable):** $1$ tiene $2^{\aleph_0}$ representaciones si y solo si
$\Omega$ tiene infinitos ceros. Además, cada cero en el tiempo $v$ da una ventana
"equilibrada" $[u,v)$: $\sum_{k\in[u,v)}\pm f(k)=0$.

Ceros de $\Omega$ calculados hasta $k=8\cdot10^9$ (programa `scripts/erdos261/omega.c`):
1, 3, 79, 235, 431, 1503, 2943, 6059, 6619, 18911, 54223, 302467995, 1772665631,
2148845167, 5145362667.

En consecuencia, $1$ tiene al menos $2^{15}$ representaciones infinitas distintas.

Observaciones:

- Las órbitas que salen del centro en cualquier $u\le300$ confluyen en $\Omega$ antes de su
  siguiente cero.
- Los tiempos de retorno tienen cola pesada, compatible con una probabilidad de retorno
  $\approx 1/(2k)$ por paso. Ese heurístico predice infinitos ceros.
- Lo que falta es demostrarlo. Es un problema de tipo "objetivo que encoge" para una órbita
  determinista concreta, y ahora mismo no hay vía de prueba.

## 3. Otros intentos descartados

- **Gadgets de Borwein–Loring solos.** Exigen $z_{n_m}=0$ exacto, lo que equivale a ventanas
  equilibradas. Para un racional fijo, el heurístico da solo finitos aciertos.
- **Conjuntos periódicos.** Todo par $(B,C)$ con sumas iguales necesita un tramo de
  $\approx\log_2 n$ enteros consecutivos cerca de su mínimo. Por eso no cabe en un conjunto
  periódico.

## 4. Erdős #686 (cuadrados), búsqueda

Se buscó $\prod_{i\le k}(m+i)=N\prod_{i\le k}(n+i)$ con $m\ge n+k$:

- Para $N=4,25,49$: ninguna solución con $4\le k\le120$ y $n\le2\cdot10^7$.
- Para $N=4,9,25$: ninguna otra con $2\le k\le60$ y $n\le3\cdot10^6$. Solo apareció la ya
  conocida $9$ ($k=3$, $n=11$, $m=25$).
- Para $k=4$, la identidad $(x+1)(x+2)(x+3)(x+4)=(x^2+5x+5)^2-1$ reduce el caso a
  $X^2-NY^2=1-N$. Para $N=t^2$ solo deja finitas soluciones pequeñas; para $N=4$, ninguna.
