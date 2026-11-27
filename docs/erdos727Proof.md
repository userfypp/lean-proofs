# Erdős #727 para k = 2: demostración

Este documento cuenta en lenguaje matemático la demostración que Lean ha comprobado en
`proofs/erdos727/`. Sigue el argumento de la nota de Rexyysilent
([erdos-727-k2-candidate](https://github.com/Rexyysilent/erdos-727-k2-candidate)), con
los cambios que exigió la formalización. Cada resultado indica entre corchetes el
teorema de Lean que lo demuestra. Si el texto y el código difieren, manda el código: es
lo que ha comprobado el núcleo de Lean.

## 0. Enunciado y notación

Teorema. Hay infinitos números naturales $n$ tales que $((n+2)!)^2$ divide a $(2n)!$.
[`statement`; `erdos_727_k_2` es el mismo enunciado copiado de formal-conjectures]

Notación.

- $p$ denota siempre un número primo; $v_p(m)$ es el exponente de $p$ en $m$.
- $\{x\} = x - \lfloor x\rfloor$ es la parte fraccionaria y $e(x) = e^{2\pi i x}$.
- $\#A$ es el cardinal de un conjunto finito; $[T, 2T]$ son los enteros entre $T$ y $2T$.
- $\log$ es el logaritmo natural.
- Para $n$ fijado, $C = \binom{2n}{n}$ y $D = (n+1)(n+2)$.
- Decimos que $n$ es bueno si $((n+2)!)^2 \mid (2n)!$.

Estrategia. Se toma la familia $n = F(t) = 6t^2 + 11t + 3$ y se demuestra que, para
todo $\varepsilon > 0$ y todo $T$ suficientemente grande, al menos $(\rho - \varepsilon)T$
de los $t \in [T, 2T]$ hacen bueno a $F(t)$, donde

$$\rho = 1 - \tfrac12 \log 3 - 4\sum_{J\ge 4} 2^{1-J}\log\frac{J+1}{J} > 0.$$

Como $F$ es estrictamente creciente, eso da infinitos $n$ buenos.

## 1. Reducción a $\binom{2n}{n}$ y acarreos

Lema 1.1. $n$ es bueno si y solo si $D^2 \mid C$. [`good_iff`]

Demostración. $(2n)! = C\,(n!)^2$ y $((n+2)!)^2 = D^2 (n!)^2$. Se cancela $(n!)^2 > 0$. ∎

Lema 1.2 (Kummer). Para todo primo $p$,
$v_p(C) = \#\{i \ge 1 : p^i \le 2\,(n \bmod p^i)\}$.
[`Nat.factorization_choose` de Mathlib]

Diremos que hay acarreo en la posición $i$ cuando $p^i \le 2\,(n \bmod p^i)$. Es lo mismo
que $\{n/p^i\} \ge 1/2$ [`two_mul_mod_lt_iff`], porque $\{n/q\} = (n \bmod q)/q$. Toda
posición con acarreo cumple $p^i \le 2n$.

Lema 1.3. $n$ es bueno si y solo si $2v_p(D) \le v_p(C)$ para todo primo $p$.
[`good_iff_factorization`]

Es la factorización única aplicada al Lema 1.1.

Lema 1.4 (primer acarreo). Si $p \mid n+1$, o si $p \mid n+2$ con $p \ge 4$, hay acarreo
en la posición 1. [`carry_one_of_dvd_succ`, `carry_one_of_dvd_add_two`]

Demostración. $n \bmod p$ vale $p-1$ o $p-2$, y $2(p-1) \ge p$, $2(p-2) \ge p$. ∎

Lema 1.5 (dos acarreos). Si hay acarreo en las posiciones $1 \le i < j$ y $p^j \le 2n$,
entonces $p^2 \mid C$. [`two_le_factorization_choose`]

Es el Lema 1.2: el conjunto de posiciones con acarreo tiene al menos dos elementos.

Corolario 1.6. Si $n$ es bueno y $p \mid D$, entonces $p^2 \le 2n$; en particular
$n+1$ y $n+2$ no son primos. [`prime_sq_le`, `not_prime_succ`, `not_prime_add_two`]

No se usa en la demostración principal.

## 2. La familia $F(t) = 6t^2 + 11t + 3$

Lema 2.1. Para todo $t$:

1. $F(t) + 1 = (2t+1)(3t+4)$ y $F(t) + 2 = (t+1)(6t+5)$. [`family_succ`, `family_add_two`]
2. $24F(t) + 49 = (12t+11)^2$.
3. $F(t) - F(t') = (t - t')(6t + 6t' + 11)$.
4. $12t + 11 = 6(2t+1) + 5 = 4(3t+4) - 5 = 12(t+1) - 1 = 2(6t+5) + 1$.

Se comprueba desarrollando. Así $D(t) = (2t+1)(3t+4)(t+1)(6t+5)$; llamamos a estos los
cuatro factores.

Lema 2.2. Un primo $p \ge 7$ divide como mucho a uno de los cuatro factores. Si divide a
uno, entonces $p \nmid 12t + 11$.

Demostración. Las combinaciones $2(t+1) - (2t+1) = 1$, $3(t+1) - (3t+4) = -1$,
$6(t+1) - (6t+5) = 1$, $3(2t+1) - 2(3t+4) = -5$, $3(2t+1) - (6t+5) = -2$ y
$2(3t+4) - (6t+5) = 3$ muestran que un primo que divide a dos factores divide a 1, 2, 3
o 5. La segunda parte sale de 2.1(4): $12t+11 \equiv \pm 1, \pm 5 \pmod p$. ∎

Proposición 2.3 (factores con cofactor pequeño). Sea $p \ge 7$ primo y $n = F(t)$.

- (a) Si $2t + 1 = ap$ con $5a < p$, entonces $p^2 \mid C$.
  [`sq_dvd_of_dvd_two_mul_add_one`]
- (b) Si $t + 1 = ap$ con $2a < p$, entonces $p^2 \mid C$. [`sq_dvd_of_dvd_add_one`]
- (c) Si $3t + 4 = ap$ con $10a < p$, entonces $p^2 \mid C$.
  [`sq_dvd_of_dvd_three_mul_add_four`]
- (d) Si $6t + 5 = ap$ con $a < p$, no hay acarreo en la posición 2:
  $2(n \bmod p^2) < p^2$. [`no_carry_two_of_dvd_six_mul_add_five`]

Demostración. En cada caso se escribe $n = Kp^2 + R$ con $K, R$ enteros. Si
$0 \le R < p^2$, entonces $n \bmod p^2 = R$; si además $p^2 \le 2R$, hay acarreo en la
posición 2 [`carry_two_of_decomp`].

- (a) $a$ es impar; sea $a = 2b+1$. De $2t = ap - 1$ sale $2n = 3a^2p^2 + 5ap - 2$. Como
  $3a^2 = 2(6b^2 + 6b + 1) + 1$, se tiene $K = 6b^2 + 6b + 1$ y
  $R = (p^2 + 5ap - 2)/2$, que es entero porque $p$ y $a$ son impares. $5a < p$ da
  $R < p^2$, y $5ap \ge 2$ da $2R \ge p^2$: hay acarreo en la posición 2. Hay acarreo en
  la 1 porque $p \mid n+1$ (Lema 1.4), y $p^2 \le 2n$. Se concluye por el Lema 1.5.
- (b) De $t = ap - 1$ sale $n = 6a^2p^2 - ap - 2$, así que $K = 6a^2 - 1$ y
  $R = p^2 - ap - 2$. $2a < p$ y $p \ge 7$ dan $0 \le R < p^2$ y
  $2R - p^2 = p^2 - 2ap - 4 \ge p - 4 > 0$. El primer acarreo viene de $p \mid n+2$.
- (c) De $3t = ap - 4$ sale $3n = 2a^2p^2 - 5ap - 3$. Como
  $ap = 3t + 4 \equiv 1 \pmod 3$, se tiene $3 \nmid a$ y $2a^2 = 3K + 2$ con $K$ entero.
  Entonces $R = (2p^2 - 5ap - 3)/3$. $10a < p$ da $0 \le R < p^2$ y
  $2R - p^2 = (p^2 - 10ap - 6)/3 \ge (p - 6)/3 > 0$. El primer acarreo viene de $p \mid n+1$.
- (d) De $6t = ap - 5$ sale $6n = a^2p^2 + ap - 12$. Como $p \equiv \pm 1 \pmod 6$ y
  $ap \equiv 5 \pmod 6$, $a$ es primo con 6 y $a^2 = 6K + 1$. Entonces
  $R = (p^2 + ap - 12)/6$, con $0 \le R$ porque $p \ge 7$, y $2R < p^2$ porque
  $ap < p^2 < 2p^2 + 12$. ∎

## 3. Herramientas analíticas

### 3.1 Sumas exponenciales

Lema 3.1 (suma geométrica). Si $0 < |\theta| \le 1/2$, entonces para todos $N, M$
$$\Big|\sum_{b=N}^{N+M-1} e(\theta b)\Big| \le \frac{1}{2|\theta|}.$$
[`norm_sum_e_linear_le`]

Demostración. La suma vale $e(\theta N)\,(e(\theta M) - 1)/(e(\theta) - 1)$; el
numerador tiene módulo $\le 2$. Además $|e(\theta) - 1| = 2|\sin \pi\theta|$, y por la
desigualdad de Jordan ($\sin x \ge 2x/\pi$ en $[0, \pi/2]$) se cumple
$|\sin \pi\theta| \ge 2|\theta|$. La cota es $2/(4|\theta|)$. ∎

Lema 3.2 (diferenciación de Weyl). Si $|u_b| = 1$ para todo $b$,
$$\Big|\sum_{b=N}^{N+M-1} u_b\Big|^2 \le M + 2\sum_{h=1}^{M-1}\Big|\sum_{b=N}^{N+M-1-h} u_{b+h}\overline{u_b}\Big|.$$
[`norm_sq_sum_le`]

Demostración. $|S|^2 = \sum_{b,b'} u_b \overline{u_{b'}}$. La diagonal aporta $M$, y los
pares con $b - b' = \pm h$ aportan $T_h + \overline{T_h}$, donde $T_h$ es la suma
interior. Así $|S|^2 = M + 2\,\mathrm{Re}\sum_h T_h$. ∎

Proposición 3.3 (sumas de Weyl cuadráticas). Sean $\alpha \ne 0$, $\beta$ reales y
$\lambda = 2|\alpha| \le 1/4$. Entonces
$$\Big|\sum_{b=N}^{N+L-1} e(\alpha b^2 + \beta b)\Big| \le 6\Big(L\sqrt{\lambda(1 + \log(1/\lambda))} + \sqrt{(1 + \log(1/\lambda))/\lambda}\Big).$$
[`norm_sum_e_quadratic_le`]

Es el test de la segunda derivada de van der Corput con una pérdida de
$\sqrt{\log(1/\lambda)}$, que en este argumento no importa.

Demostración. Primero, bloques cortos [`norm_sq_sum_e_quadratic_le_of_short`]. Sea
$S_M$ la suma sobre $M$ enteros consecutivos, con $1 \le M \le 1/(2\lambda)$ (el caso
$M = 0$ es trivial). Con $u_b = e(\alpha b^2 + \beta b)$ se tiene
$u_{b+h}\overline{u_b} = e(\alpha h^2 + \beta h)\,e(2\alpha h b)$. El ángulo
$\theta = 2\alpha h$ cumple $0 < |\theta| = \lambda h \le \lambda(M-1) < 1/2$. Por 3.1 y
3.2,
$$|S_M|^2 \le M + \sum_{h=1}^{M-1}\frac{1}{\lambda h} \le M + \frac{1 + \log M}{\lambda},$$
usando $\sum_{h \le m} 1/h \le 1 + \log m$. Como $M \le 1/(2\lambda)$, se tiene
$\log M \le \log(1/\lambda)$ y
$|S_M|^2 \le \tfrac{1}{2\lambda} + \tfrac{1 + \log(1/\lambda)}{\lambda} \le \tfrac{2(1 + \log(1/\lambda))}{\lambda}$.

Después se parte el intervalo en bloques de longitud $H = \lfloor 1/(2\lambda)\rfloor$
más un resto de longitud menor que $H$. Como $\lambda \le 1/4$, se tiene $H \ge 2$ y
$H \ge 1/(4\lambda)$, así que hay como mucho $L/H + 1 \le 4\lambda L + 1$ bloques. Todos,
el resto incluido, tienen longitud $\le H \le 1/(2\lambda)$, así que cumplen la cota
anterior.
Por la desigualdad triangular,
$$|S| \le (4\lambda L + 1)\sqrt{2}\sqrt{(1 + \log(1/\lambda))/\lambda}.$$
Al desarrollar, $4\sqrt2 < 6$ y $\sqrt 2 < 6$. ∎

### 3.2 De sumas exponenciales a conteo

Lema 3.4 (mayorante trigonométrico). Para todo $\varepsilon > 0$ hay un polinomio
trigonométrico $g(y) = \sum_{|k| \le K} c_k e(ky)$ que cumple:

- $g$ es real y $g \ge 0$;
- $g(y) \ge 1$ si $\{y\} < 1/2$;
- $c_0 \le 1/2 + \varepsilon$.

[`exists_trig_majorant`]

Demostración. Se toma $\varphi$ continua, 1-periódica, con $0 \le \varphi \le 1$,
$\varphi = 1$ en $[0, 1/2]$ y $\int_0^1 \varphi \le 1/2 + \varepsilon/2$. Por
Stone–Weierstrass en el círculo [`span_fourier_closure_eq_top` de Mathlib] hay un
polinomio trigonométrico $P$ con $|P - \varphi| \le \eta$ en todo punto. Se define
$g = \mathrm{Re}\,P + \eta$, que es un polinomio trigonométrico real con
$c_k = (a_k + \overline{a_{-k}})/2$. Entonces $g \ge \varphi$, así que $g \ge 0$ y
$g \ge 1$ donde $\{y\} < 1/2$. Además
$c_0 = \int_0^1 g \le \int_0^1 \varphi + 2\eta \le 1/2 + \varepsilon$ si
$\eta \le \varepsilon/4$. (En Lean, $\varphi$ se construye con $\sin 2\pi y$; el
argumento es el mismo.) ∎

Proposición 3.5 (criterio de Weyl cuantitativo, cota superior). Sean $d \ge 0$ y
$\varepsilon > 0$. Existen un conjunto finito $\mathcal K \subset \mathbb Z^d$ sin el 0 y
un $\delta > 0$ con esta propiedad. Si $B$ es un conjunto finito, $x : B \to \mathbb R^d$,
y para todo $k \in \mathcal K$ se cumple
$\big|\sum_{b\in B} e(k\cdot x_b)\big| \le \delta\,\#B$, entonces
$$\#\{b \in B : \{x_{b,j}\} < 1/2 \text{ para todo } j\} \le (2^{-d} + \varepsilon)\,\#B.$$
[`card_box_le`]

Demostración. Sea $g$ el del Lema 3.4 con un $\varepsilon_1$ por fijar, y sea
$G(y) = \prod_j g(y_j)$. Se cumple $G \ge 0$ y $G \ge 1$ en la caja. Además
$G(y) = \sum_{k \in [-K, K]^d} c_k\, e(k \cdot y)$ con $c_k = \prod_j c_{k_j}$, y
$0 \le c_0 = \int g$. Así
$$\#\text{caja} \le \sum_b G(x_b) \le c_0^d\,\#B + \Big(\sum_{k \ne 0}|c_k|\Big)\delta\,\#B.$$
Basta tomar $(1/2 + \varepsilon_1)^d \le 2^{-d} + \varepsilon/2$,
$\delta = \varepsilon / (2(1 + \sum|c_k|))$ y $\mathcal K = [-K, K]^d \setminus \{0\}$. ∎

### 3.3 Sumas sobre primos

Sea $S(x) = \sum_{p \le x} 1/p$ [`primeRecipSum`] y sea
$\theta(x) = \sum_{p \le x}\log p$. El teorema del número primo, en la forma
$\theta(x) \sim x$, está en Mathlib [`Chebyshev.tendsto_theta_div_atTop`], igual que
$\pi(x) \sim x/\log x$ [`Nat.isEquivalent_primeCounting`].

Proposición 3.6 (ecuación (26) de la nota). Si $0 < \alpha < \beta$, entonces
$S(X^\beta) - S(X^\alpha) \to \log(\beta/\alpha)$ cuando $X \to \infty$.
[`tendsto_primeRecipSum_rpow'`]

Demostración. Por sumación de Abel con pesos $\log p$ y $f(t) = 1/(t \log t)$, para
$2 \le y < z$:
$$\sum_{y < p \le z}\frac1p = \frac{\theta(z)}{z\log z} - \frac{\theta(y)}{y\log y} + \int_y^z \theta(t)\frac{1 + \log t}{(t\log t)^2}\,dt.$$
Los dos primeros términos tienden a 0. Sea $\varepsilon > 0$. Para $t$ grande,
$|\theta(t) - t| \le \varepsilon t$, así que la integral vale
$(1 + O(\varepsilon))\,I$ con
$$I = \int_y^z \frac{1 + \log t}{t\log^2 t}\,dt = \log\frac{\log z}{\log y} + \frac{1}{\log y} - \frac{1}{\log z}.$$
Con $y = X^\alpha$ y $z = X^\beta$, $I \to \log(\beta/\alpha)$. Como $\varepsilon$ es
arbitrario, se concluye. ∎

En lo que sigue no se usa el teorema de Mertens con su constante; basta 3.6.

Corolario 3.7. Para $T$ natural tendiendo a infinito:

1. $\pi(x) = o(x)$. [`tendsto_primeCounting_div`]
2. Si $0 < \alpha < \beta \le 1$:
   $\sum_{T^\alpha < p \le T^\beta}(\lfloor T/p\rfloor + 1) \le (\log(\beta/\alpha) + \varepsilon)T$
   para $T$ grande. [`sum_primes_Ioc_rpow_le`]
3. Si $C \ge 1$: $\sum_{T < p \le CT}(\lfloor T/p\rfloor + 1) \le \varepsilon T$ para $T$
   grande. [`sum_primes_Ioc_linear_le`]
4. $\sum_{P < p \le z}\lfloor T/p^2\rfloor \le T/P$. [`sum_inv_sq_primes_le`]
5. Existe $C$ con $S(y^2) - S(y) \le C$ para todo $y \ge 2$. [`sum_inv_primes_Ioc_sq_le`]

Demostración.

1. Sale de $\pi(x) \sim x/\log x$.
2. La suma es $\le T(S(T^\beta) - S(T^\alpha)) + \pi(T)$. Se aplican 3.6 y el punto 1.
3. Para $\gamma > 0$ y $T$ grande, $CT \le T^{1+\gamma}$, así que
   $S(CT) - S(T) \le S(T^{1+\gamma}) - S(T) \to \log(1 + \gamma) \le \gamma$. El término
   $\pi(CT)$ es $o(T)$.
4. $\sum_{n > P} 1/n^2 \le \sum_{n > P}\big(\tfrac{1}{n-1} - \tfrac1n\big) = 1/P$.
5. Por 3.6 con $\alpha = 1$, $\beta = 2$, la diferencia tiende a $\log 2$. Para los $y$
   acotados, se acota por $S(y_0^2)$. ∎

## 4. Lema 3: las cifras de $F(t)$ en base $p$ se equidistribuyen

Se fijan un primo $p$ y una clase $t_0$, y se recorre $t = t_0 + ps$. Entonces

$$F(t_0 + ps) = 6p^2s^2 + (12t_0 + 11)\,p\,s + F(t_0).$$

Por tanto, para $j \ge 0$,

$$\frac{F(t_0 + ps)}{p^{j+2}} = \frac{6}{p^{j}}s^2 + \frac{12t_0 + 11}{p^{j+1}}s + \frac{F(t_0)}{p^{j+2}}.$$

Estas son las fracciones que miden el acarreo en la posición $j+2$.
[`phaseDecomp`]

Proposición 4.1 (sumas exponenciales). Sean $d \ge 1$, $h = (h_0, \dots, h_{d-1}) \in \mathbb Z^d$
no nulo, y $\varepsilon, \delta_0, \eta > 0$. Existe $X_0$ con esta propiedad. Sean
$X \ge X_0$ y $p$ un primo con

- $X^{\delta_0} \le p \le X^{1/2 - \eta}$;
- $p^{d+1} \le X^{2-\eta}$;
- $p \nmid 12t_0 + 11$.

Entonces, para todo intervalo de enteros $I$ de longitud $L \ge X/(7p)$,

$$\Big|\sum_{s \in I} e\Big(\sum_{j<d} h_j \frac{F(t_0+ps)}{p^{j+2}}\Big)\Big| \le \varepsilon L.$$

[`norm_sum_e_digitPhase_le`]

Demostración. Sea $H = \sum_j |h_j| \ge 1$. Por la fórmula anterior, la fase es $A' s^2 + B s + \text{cte}$ más
el término $6h_0 s^2$. Ese término es entero y no cambia $e(\cdot)$. Aquí

$$A' = \sum_{1 \le j < d} h_j\frac{6}{p^j}, \qquad B = (12t_0+11)\sum_{j<d}\frac{h_j}{p^{j+1}}$$

[`digitA`, `digitB`, `normSumDigitPhaseEq`]. Se elige $X_0$ tal que, para $X \ge X_0$ y
$\Lambda = 1 + d\log X$, se cumplan

1. $48H \le X^{\delta_0}$;
2. $1728\,H\Lambda \le \varepsilon^2 X^{\delta_0}$;
3. $7056\,\Lambda \le \varepsilon^2 X^{\eta}$;
4. $7 \le 2\varepsilon X^{2\eta}$.

Es posible porque $\log X = o(X^a)$ para todo $a > 0$ [`eventuallyOneAddLogLe`].

Caso 1: $h_j = 0$ para todo $1 \le j < d$. Entonces $h_0 \ne 0$, $A' = 0$ y
$B = h_0(12t_0+11)/p$. El primo $p$ no divide a $h_0$, porque $0 < |h_0| \le H < p$, ni
a $12t_0 + 11$. Así $B = a/p$ con $p \nmid a$, y $\|a/p\| \ge 1/p$ (distancia al entero
más próximo). Por el Lema 3.1, aplicado al representante de $a/p$ en $(-1/2, 1/2]$, la
suma tiene módulo $\le p/2$ [`linBound`]. Además $p^2 \le X^{1-2\eta}$ y la condición 4
dan $7p^2 \le 2\varepsilon X$, es decir, $p/2 \le \varepsilon X/(7p) \le \varepsilon L$.

Caso 2: hay un $j$ con $1 \le j < d$ y $h_j \ne 0$. Sea $j_1$ el menor. Entonces
[`coeffBounds`]

$$\frac{6}{p^{j_1}} \le 2|A'| \le \frac{12H}{p}.$$

Para la cota inferior, los términos con $j > j_1$ suman como mucho
$6H/p^{j_1+1} \le \tfrac{1}{8}\cdot 6/p^{j_1}$, porque $48H \le p$. Así
$|A'| \ge \tfrac78 \cdot 6/p^{j_1} \ge 3/p^{j_1}$. En particular
$\lambda := 2|A'| \le 12H/p \le 1/4$. Se aplica la Proposición 3.3. Como
$1/\lambda \le p^{j_1}/6 \le X^d$, se tiene $1 + \log(1/\lambda) \le \Lambda$, y
[`quadBound`]:

- $6L\sqrt{\lambda\Lambda} \le 6L\sqrt{12H\Lambda/p} \le \varepsilon L/2$, por la
  condición 2 y $p \ge X^{\delta_0}$;
- $6\sqrt{\Lambda/\lambda} \le 6\sqrt{\Lambda p^{j_1}} \le \varepsilon X/(14p) \le \varepsilon L/2$.
  Esto equivale a $7056\,\Lambda\,p^{j_1+2} \le \varepsilon^2 X^2$. Se cumple porque
  $p^{j_1+2} \le p^{d+1} \le X^{2-\eta}$ (pues $j_1 + 1 \le d$) y por la condición 3. ∎

Teorema 4.2 (ecuación (22) de la nota). Sean $d \ge 0$ y $\varepsilon, \delta_0, \eta > 0$.
Existe $X_0$ tal que, con las mismas hipótesis sobre $X$, $p$, $t_0$ e $I$,

$$\#\{s \in I : \text{no hay acarreo en } F(t_0+ps) \text{ en las posiciones } 2, \dots, d+1\} \le (2^{-d} + \varepsilon)L.$$

[`card_no_carry_le`]

Demostración. No hay acarreo en la posición $j+2$ si y solo si
$\{F(t_0+ps)/p^{j+2}\} < 1/2$ [`two_mul_mod_lt_iff`]. Se aplica la Proposición 3.5 con
$x_{s,j} = F(t_0+ps)/p^{j+2}$. Da un conjunto finito $\mathcal K$ y un $\delta$. Para cada
$k \in \mathcal K$, $k \cdot x_s$ es la fase de 4.1 con $h = k \ne 0$, así que la suma es
$\le \delta L$ para $X \ge X_0(k)$. Se toma $X_0 = \max_{k\in\mathcal K} X_0(k)$, que es
finito. ∎

## 5. Lema 1: primos fijos

Para $p$ y $L$ se define $\mathrm{carr}_p(m, L) = \#\{1 \le i \le L : p^i \le 2(m \bmod p^i)\}$
[`carries`]. Solo depende de $m \bmod p^L$ [`carries_mod`]. Por Kummer, si $p^L \le 2n$,
entonces $\mathrm{carr}_p(n, L) \le v_p(C)$ [`carries_le_factorization`].

Lema 5.1 (pocos acarreos son raros). Para todo $K$,
$\#\{r < p^L : \mathrm{carr}_p(r, L) < K\} \le (L+1)^K p^K\,\lfloor (p+1)/2\rfloor^L$.
Por tanto, dividido por $p^L$, tiende a 0 cuando $L \to \infty$.
[`card_few_carries_le`, `tendsto_card_few_carries`]

Demostración. Se escribe $r$ con cifras $a_0, \dots, a_{L-1}$ y $u = r \bmod p^{i-1}$.
Hay acarreo en la posición $i$ si y solo si $2u + 2a_{i-1}p^{i-1} \ge p^i$. Si no hay
acarreo, $2a_{i-1} < p$, así que $a_{i-1}$ toma como mucho $\lfloor (p+1)/2\rfloor$
valores. Si se fija el conjunto $S$ de posiciones con acarreo, con $|S| = k < K$, hay como
mucho $p^k\lfloor (p+1)/2\rfloor^{L-k}$ valores de $r$. Hay como mucho $(L+1)^K$
conjuntos $S$ con $|S| < K$.

El cociente es $\le (L+1)^K p^K\,c^L$ con $c = \lfloor(p+1)/2\rfloor/p \le 3/4$. Esto
tiende a 0 porque una exponencial decreciente vence a un polinomio. ∎

Lema 5.2 (fibras de $F$ módulo $p^L$). Si $2H \le L$, para todo $z$,
$\#\{r < p^L : p^H \nmid 12r + 11,\ F(r) \equiv z \pmod{p^L}\} \le 2p^H$.
[`card_fiber_F_le`]

Demostración. Para $p = 2, 3$, $F$ es inyectiva módulo $p^L$ en $[0, p^L)$
[`fiber_F_small`]. En efecto, $F(t) - F(t') = (t - t')(6t + 6t' + 11)$, y el segundo
factor es impar y $\equiv 2 \pmod 3$.

Para $p \ge 5$, $p$ es primo con 24 y $24F(r) + 49 = (12r+11)^2$. Entonces
$F(r) \equiv F(r') \pmod{p^L}$ implica $y^2 \equiv y'^2 \pmod{p^L}$, con $y = 12r+11$ e
$y' = 12r'+11$. Sea $v = v_p(y) < H$. De $p^L \mid (y-y')(y+y')$ se deduce
$y \equiv \pm y' \pmod{p^{L-v}}$ [`sq_modEq_cases`]. En efecto, como
$(y - y') + (y + y') = 2y$ y $p$ es impar, el menor de $v_p(y-y')$ y $v_p(y+y')$ es
$\le v$; como su suma es $\ge L$, el mayor es $\ge L - v$.

Se fija un $r$ de la fibra. Como 12 es invertible módulo $p$, todo $r'$ de la fibra
cae en una de dos clases módulo $p^{L-v}$ [`modEq_of_affine`], y cada clase tiene
$p^v \le p^H$ elementos en $[0, p^L)$. ∎

Lema 5.3. Para todo $h$, el número de $t \in [T, 2T]$ con $v_p(D(t)) > 4h$ es como mucho
$4\big((T+1)/p^{h+1} + 1\big)$. [`card_valuation_large_le`]

Demostración. $v_p(D)$ es la suma de las $v_p$ de los cuatro factores $at + b$, así que
alguno tiene $v_p \ge h+1$. Para cada factor, si $p \mid a$ entonces $p \nmid b$ (se
comprueba en los cuatro), y $p^{h+1} \mid at+b$ es imposible. Si $p \nmid a$, la
condición fija $t$ módulo $p^{h+1}$, y hay como mucho $T/p^{h+1} + 1$ valores en
$[T, 2T]$ [`card_dvd_linear_le`]. ∎

Teorema 5.4 (Lema 1 de la nota). Para todo primo $p$ y todo $\varepsilon > 0$, para $T$
grande,
$\#\{t \in [T,2T] : v_p(C) < 2v_p(D)\} \le \varepsilon T$, con $n = F(t)$.
[`fixed_prime_bad_density`]

Demostración. Se eligen, en este orden:

- $h$ con $p^{h+1} > 32/\varepsilon$;
- $H$ con $p^H > 8/\varepsilon$;
- $L \ge 2H$ con $\#S_0 < \tfrac{\varepsilon}{16p^H}p^L$, donde
  $S_0 = \{z < p^L : \mathrm{carr}_p(z, L) < 8h\}$ (Lema 5.1).

Sea $T \ge p^L$ y sea $t$ malo. Si $v_p(D) > 4h$, $t$ entra en el Lema 5.3. Si no,
$v_p(C) < 2v_p(D) \le 8h$. Como $p^L \le T \le 2F(t)$, se tiene
$\mathrm{carr}_p(F(t), L) \le v_p(C) < 8h$, así que $z = F(t) \bmod p^L \in S_0$.

Sea $r = t \bmod p^L$; entonces $F(r) \equiv F(t) \equiv z$. O bien $p^H \mid 12r+11$
(conjunto $R_1$, con $\#R_1 \le p^{L-H}$ [`card_R1_le`]: para $p = 2, 3$ es vacío porque
$12r + 11$ es primo con $p$; para $p \ge 5$, 12 es invertible y la condición fija $r$
módulo $p^H$), o bien $r$ está en la fibra
de 5.2 sobre algún $z \in S_0$ (conjunto $R_2$, con $\#R_2 \le \#S_0\cdot 2p^H$
[`card_R2_le`]) [`bad_subset`].

Cada residuo módulo $p^L$ tiene como mucho $T/p^L + 1$ representantes en $[T, 2T]$
[`card_Icc_filter_mod_le`]. Con $C_{\mathrm{res}} = p^{L-H} + 2p^H\#S_0 \le \tfrac\varepsilon4 p^L$:

$$\#\text{malos} \le 4\Big(\frac{T+1}{p^{h+1}} + 1\Big) + C_{\mathrm{res}}\Big(\frac{T}{p^L} + 1\Big) \le \frac\varepsilon8(T+1) + 4 + \frac\varepsilon4 T + C_{\mathrm{res}},$$

que es $\le \varepsilon T$ para $T$ grande. ∎

## 6. Lema 2: primos pequeños que crecen

Lema 6.1 (Hensel). Si $t \equiv t' \pmod p$, $p \nmid 12t + 11$ y
$F(t) \equiv F(t') \pmod{p^L}$, entonces $t \equiv t' \pmod{p^L}$. [`F_mod_injective`]

Demostración. $F(t) - F(t') = (t - t')(6t + 6t' + 11)$, y
$6t + 6t' + 11 \equiv 12t + 11 \not\equiv 0 \pmod p$. ∎

Lema 6.2. Para $p \ge 2$, $L \ge 1$ y $a$ fijo,
$\#\{r < p^L : r \equiv a \pmod p,\ \text{sin acarreo en } 2, \dots, L\} \le \lfloor(p+1)/2\rfloor^{L-1}$.
[`card_no_carry_class_le`]

Es el mismo recuento de cifras que en 5.1: la cifra 0 está fijada y cada una de las
$L-1$ siguientes tiene como mucho $\lfloor(p+1)/2\rfloor$ opciones.

Lema 6.3. Sean $p \ge 7$ primo, $M \ge 0$ y $p^{M+1} \le T$. El número de
$t \in [T, 2T]$ con $p \mid D(t)$ y $v_p(C) < 2$ es como mucho
$12(T+1)(4/7)^M/p$. [`card_bad_prime_real`]

Demostración. Sea $L = M + 1$. Si $p \mid D$, hay acarreo en la posición 1 (Lema 1.4).
Como $p^L \le T \le 2F(t)$, un acarreo en otra posición $2 \le i \le L$ daría
$v_p(C) \ge 2$ (Lema 1.5). Así que no hay acarreo en las posiciones $2, \dots, L$.

$t \bmod p$ está en el conjunto de raíces de $D$ módulo $p$, que tiene como mucho 4
elementos, y para cada uno $p \nmid 12a + 11$ [`card_rootSet_le`,
`not_dvd_of_mem_rootSet`]. Fijado $a$, $F(t) \bmod p^L$ está en el conjunto del
Lema 6.2. Por 6.1, cada valor de $F(t) \bmod p^L$ determina $t \bmod p^L$ dentro de la
clase $a$. Cada residuo tiene como mucho $T/p^L + 2$ representantes. Así
[`card_class_le`, `card_bad_prime_le`]

$$\#\le 4\Big\lfloor\frac{p+1}2\Big\rfloor^{M}\Big(\frac{T}{p^{M+1}} + 2\Big).$$

Para $p \ge 7$, $\lfloor(p+1)/2\rfloor \le \tfrac47 p$. Por tanto
$\lfloor\tfrac{p+1}{2}\rfloor^M \le (4/7)^M p^M \le (4/7)^M T/p$, y el total es
$\le 12(T+1)(4/7)^M/p$. ∎

Teorema 6.4 (Lema 2 de la nota). Para todo $\varepsilon > 0$ hay $\delta > 0$ tal que, para
$T$ grande, el número de $t \in [T, 2T]$ con algún primo $7 \le p \le T^\delta$,
$p \mid D(t)$ y $v_p(C) < 2$ es como mucho $\varepsilon T$. [`small_primes_bad`]

Demostración. Sea $C'$ la constante del Corolario 3.7(5), y sea $Q \ge 1$ con
$q = (4/7)^Q < \min(1/2,\ \varepsilon/(84(C'+1)))$. Se toma $\delta = 1/Q$.

Sea $w_k = T^{1/(Q2^k)}$, de modo que $w_k = w_{k+1}^2$. Se toma $K$ con $w_K < 2$. Todo
primo $7 \le p \le w_0$ cae en un bloque $w_{k+1} < p \le w_k$ con $k < K$
[`exists_block`].

Sea $L = \lfloor\log_p T\rfloor = M + 1$. Entonces $p^{M+1} \le T < p^{L+1}$ y
$p \le T^{1/(Q2^k)}$ dan $L \ge (k+1)Q$ [`exponent_block`]. Por 6.3,
$(4/7)^M \le \tfrac74 q^{k+1}$, y el primo $p$ aporta $\le 21(T+1)q^{k+1}/p$. En cada
bloque con $w_{k+1} \ge 2$, $\sum 1/p \le C'$ por 3.7(5); si $w_{k+1} < 2$, el bloque no
tiene primos $p \ge 7$ porque $w_k = w_{k+1}^2 < 4$ [`block_sum_le`], y $\sum_k q^{k+1} \le 2q$. Total:
$21(T+1)C'\cdot 2q \le 84C'qT \le \varepsilon T$, para $T \ge 1$. ∎

## 7. Primos grandes (§8 de la nota)

Proposición 7.1. Sea $\eta > 0$. Para $T$ grande, si $t \in [T, 2T]$ y un primo
$p > T^{1/2+\eta}$ divide a $2t+1$, $3t+4$ o $t+1$, entonces $p^2 \mid C$.
[`large_primes_good_shift`]

Demostración. Se toma $T$ con $T^{2\eta} \ge 100$, así que $p^2 > 100T$. Los cofactores
cumplen $a \le (4T+1)/p$, $(6T+4)/p$ y $(2T+1)/p$, respectivamente. Las condiciones
$5a < p$, $10a < p$ y $2a < p$ de la Proposición 2.3 se siguen de
$p^2 > 5(4T+1)$, $10(6T+4)$ y $2(2T+1)$, que se cumplen. ∎

Así, entre los primos $p > T^{1/2+\eta}$, solo $6t + 5$ puede fallar. Para estos
primos, el cofactor $a = (6t+5)/p$ cumple $a < p$, así que no hay acarreo en la
posición 2 (2.3(d)). Si $p^3 \le T^2$, para que $p$ falle tampoco puede haber acarreo en
la posición 3 [`noCarryThree`].

Proposición 7.2 (ecuación (24)). Sean $\varepsilon, \eta > 0$. Para $T$ grande, si
$\sqrt T \le p \le T^{2/3-\eta}$ es primo e $I$ es un intervalo de longitud
$L \ge T/(2p)$, entonces
$\#\{s \in I : \text{sin acarreo en la posición 3 de } F(t_0 + ps)\} \le (1/2 + \varepsilon)L$.
[`card_no_carry_three_le`]

Demostración. Como en 4.2 con $d = 1$, basta acotar
$\sum_s e(hF(t_0+ps)/p^3)$ para cada $h \ne 0$ fijo. La fase es
$\tfrac{6h}{p}s^2 + \tfrac{h(12t_0+11)}{p^2}s + \text{cte}$ [`phaseThreeEq`]. Con
$\lambda = 12|h|/p \le 1/4$ y $1 + \log(1/\lambda) \ll \log T$, la Proposición 3.3 da
$O\big(L\sqrt{\log T/p} + \sqrt{p\log T}\big)$. Esto es $o(L)$, porque $p \ge \sqrt T$
y $p^{3/2}\sqrt{\log T} = o(T)$ cuando $p \le T^{2/3-\eta}$ [`normSumThreeLe`]. Aquí no
hace falta $p \nmid 12t_0+11$. ∎

Teorema 7.3 (ecuaciones (27) y (28)). Sean $\varepsilon > 0$ y $\eta > 0$, con $\eta < 1/12$ en
(a) y $\eta < 2/3$ en (b). Para $T$ grande:

- (a) el número de $t \in [T,2T]$ con un primo
  $T^{1/2+\eta} < p \le T^{2/3-\eta}$, $p \mid 6t+5$ y $v_p(C) < 2$ es como mucho
  $\big(\tfrac12\log\tfrac{2/3-\eta}{1/2+\eta} + \varepsilon\big)T$
  [`card_bad_middle_le`];
- (b) el número de $t \in [T,2T]$ con un primo $p > T^{2/3-\eta}$ que divide a $6t+5$ es
  como mucho $\big(\log\tfrac{1}{2/3-\eta} + \varepsilon\big)T$ [`card_bad_top_le`].

Demostración.

(a) Fijado $p$, $p \mid 6t + 5$ fija $t \equiv t_0 \pmod p$. Los $t$ de $[T, 2T]$ en esa
clase están entre los $t_0 + ps$ con $s$ en un intervalo de $\lfloor T/p\rfloor + 1$ enteros
consecutivos, y $\lfloor T/p\rfloor + 1 \ge T/(2p)$.
Por 7.2 hay como mucho $(1/2 + \varepsilon_1)(\lfloor T/p\rfloor + 1)$ malos
[`cardBadPrime`]. Se suma sobre $p$ con el Corolario 3.7(2).

(b) $p \le 6t + 5 \le 13T$. Se cuentan todos los $t$ de la clase, como mucho
$\lfloor T/p\rfloor + 1$ cada uno, y se suma con 3.7(2) en $(T^{2/3-\eta}, T]$ y 3.7(3)
en $(T, 13T]$. ∎

## 8. Bandas $J \ge 4$ y cuadrados (§9 y §5 de la nota)

Teorema 8.1 (bandas). Sean $J \ge 4$, $\varepsilon, \eta > 0$ con
$2/(J+1) + \eta < 2/J - \eta$. Para $T$ grande, el número de $t \in [T,2T]$ con un primo
$p \ge 7$, $T^{2/(J+1)+\eta} < p \le T^{2/J-\eta}$, $p \mid D(t)$ y $v_p(C) < 2$ es como
mucho

$$\Big(4\cdot 2^{1-J}\log\frac{2/J - \eta}{2/(J+1) + \eta} + \varepsilon\Big)T.$$

[`card_bad_band_le`]

Demostración. Sea $d = J - 1$. El primo $p$ divide a uno de los cuatro factores $at+b$
[`exists_form_of_dvd`]. Eso fija $t \equiv t_0 \pmod p$, con $p \nmid 12t_0+11$
(Lema 2.2) [`mod_eq_of_dvd_form`, `not_dvd_twelve`].

Como $p^{J} \le T^{2 - J\eta} \le T^2 \le 2F(t)$, hay acarreo en la posición 1, y no
puede haberlo en las posiciones $2, \dots, J$ [`no_carry_of_lt`]. Se aplica el
Teorema 4.2 con $X = T$, $\delta_0 = 2/(J+1)$, el mismo $\eta$, y
$p \le T^{2/J-\eta} \le T^{1/2-\eta}$. Da como mucho
$(2^{1-J} + \varepsilon_1)(\lfloor T/p\rfloor + 1)$ valores por factor
[`cardBadFormLe`]. Se suma sobre los cuatro factores [`card_le_four_sum`] y sobre $p$
con 3.7(2), tomando $\varepsilon_1$ pequeño. ∎

Proposición 8.2 (bordes). Si $0 < a < b \le 1$, para $T$ grande, el número de
$t \in [T,2T]$ con un primo $p \ge 7$, $T^a < p \le T^b$, $p \mid D(t)$ es como mucho
$(4\log(b/a) + \varepsilon)T$. [`card_divisible_range_le`]

Es el mismo recuento sin usar acarreos.

Proposición 8.3 (§5, cuadrados). Si $P \ge 7$, para $T$ grande, el número de
$t \in [T,2T]$ con un primo $p > P$ y $p^2 \mid D(t)$ es como mucho $(4/P + \varepsilon)T$.
[`card_sq_dvd_le`]

Demostración. Como $p \ge 7$ divide a un solo factor, $p^2$ divide a ese factor
[`sq_dvd_form`]. Así $p^2 \le 13T$, y hay como mucho $T/p^2 + 1$ valores de $t$ por
factor. Suma: $4\big(\sum_{p>P} T/p^2 + \pi(\sqrt{13T})\big) \le 4T/P + o(T)$, por 3.7(4)
y 3.7(1). ∎

## 9. Ensamblaje (§10 de la nota)

Lema 9.1. $\rho > 0$. [`rho_pos`]

Demostración. Con $j = J - 4$, el término de la serie es
$(1/2)^{j+3}\log\frac{j+5}{j+4} \le (1/2)^{j+3}\cdot\frac14$, así que la serie suma
$\le 1/16$ [`tsum_rhoTerm_le`]. Además $\log 3 < 3/2$ porque
$e^{3/2} = (e^{1/2})^3 > (3/2)^3 > 3$ [`log_three_lt`]. Así
$\rho > 1 - 3/4 - 4/16 = 0$. ∎

Teorema 9.2. Para todo $\varepsilon > 0$, para $T$ grande, al menos $(\rho - \varepsilon)T$
de los $t \in [T, 2T]$ hacen bueno a $F(t)$. [`densityClaim`]

Demostración. Sea $\varepsilon_0 = \varepsilon/100$. Se eligen, en este orden:

1. $\delta$ del Teorema 6.4 con $\varepsilon_0$;
2. $P = \max(7, \lceil 4/\varepsilon_0\rceil)$, así que $4/P \le \varepsilon_0$;
3. $n = \lceil 4/\delta\rceil$, así que $2/(n+5) \le \delta/2$; se pone $m = n + 4$ (la
   última banda es $J = m$) y $\varepsilon_1 = \varepsilon_0/(n+1)$;
4. $\eta = \min\big(\delta/2,\ \tfrac{1}{2m(m+1)},\ \tfrac{\varepsilon_0}{8m^2},\ \tfrac{\varepsilon_0}{3}\big)$.

Con estas elecciones, $2/(J+1) + \eta < 2/J - \eta$ para $4 \le J \le m$,
$2/(n+5) + \eta \le \delta$ y $\eta < 1/12$.

Cobertura [`badSubset`]. Sea $t$ malo. Por el Lema 1.3 hay un primo $p$ con
$v_p(C) < 2v_p(D)$, y por tanto $p \mid D$. Se distinguen casos:

- $p \le P$: está en el conjunto del Teorema 5.4 para ese $p$.
- $p > P$ y $p^2 \mid D$: Proposición 8.3.
- $p > P$ y $v_p(D) = 1$, así que $v_p(C) < 2$ y $p \ge 7$. Sea $x = \log_T p$.
  - $x \le \delta$: Teorema 6.4.
  - $\delta < x \le 1/2 + \eta$: como $\delta \ge 2/(m+1) + \eta$, $x$ cae en una banda
    $(2/(J+1)+\eta,\ 2/J-\eta]$ o en un borde $(2/J - \eta,\ 2/J + \eta]$ con
    $4 \le J \le m$ [`coverExp`]. Se aplica 8.1 u 8.2.
  - $x > 1/2 + \eta$: por 7.1, $p$ no divide a $2t+1$, $3t+4$ ni $t+1$ (daría
    $v_p(C) \ge 2$), así que $p \mid 6t+5$. Se aplica 7.3(a) si
    $p \le T^{2/3-\eta}$ y 7.3(b) si no.

Cuenta [`badDensityLe`]. Para $T$ grande, el número de malos es como mucho $T$ por la
suma de:

- primos fijos: $\pi(P)\cdot\varepsilon_0/(P+1) \le \varepsilon_0$;
- cuadrados: $4/P + \varepsilon_0 \le 2\varepsilon_0$;
- primos pequeños: $\varepsilon_0$;
- bandas: $\sum_{J=4}^m\big(4\cdot 2^{1-J}\log\frac{2/J-\eta}{2/(J+1)+\eta} + \varepsilon_1\big) \le 4\sum_{J\ge4}2^{1-J}\log\frac{J+1}{J} + \varepsilon_0$.
  Se usa que $\frac{2/J-\eta}{2/(J+1)+\eta} \le \frac{J+1}{J}$ y que los términos son
  $\ge 0$ [`bandTermLe`];
- bordes: $\sum_{J=4}^m\big(4\log\frac{2/J+\eta}{2/J-\eta} + \varepsilon_1\big) \le (n+1)\cdot 8\eta m + \varepsilon_0 \le 2\varepsilon_0$.
  Se usa $\log\frac{2/J+\eta}{2/J-\eta} \le 2\eta m$ cuando $\eta \le 1/m$
  [`borderTermLe`];
- primos grandes: $\tfrac12\log\frac{2/3-\eta}{1/2+\eta} + \log\frac{1}{2/3-\eta} + 2\varepsilon_0 \le \tfrac12\log\tfrac43 + \log\tfrac32 + 2\eta + 2\varepsilon_0$.
  Por la identidad $\tfrac12\log\tfrac43 + \log\tfrac32 = \tfrac12\log 3$, esto es
  $\le \tfrac12\log 3 + 3\varepsilon_0$ [`midLe`, `topLe`, `logThreeHalf`].

Total: $\le 1 - \rho + 10\varepsilon_0 \le 1 - \rho + \varepsilon/2$. Como $[T, 2T]$ tiene
$T + 1$ enteros, hay al menos $T + 1 - (1 - \rho + \varepsilon/2)T \ge (\rho - \varepsilon)T$
buenos. ∎

Teorema 9.3 (enunciado). Hay infinitos $n$ buenos. [`statement_of_densityClaim`,
`statement`]

Demostración. Se aplica 9.2 con $\varepsilon = \rho/2$. Para todo $a$, tomando
$S = \max(a, 1) + T$ con $T$ grande, hay al menos $\rho S/2 > 0$ valores buenos
$t \in [S, 2S]$. Así hay infinitos $t$ con $F(t)$ bueno. Como $F$ es estrictamente
creciente, los $F(t)$ son infinitos números distintos [`statement_of_family`]. ∎

## 10. Diferencias con la nota

- Se trabaja con $t \in [T, 2T]$ en vez de $m = 6t + 5 \in [X, 2X]$; los rangos se
  reescriben con $T$.
- La cota de Weyl (3.3) pierde un factor $\sqrt{\log(1/\lambda)}$ respecto del test de
  van der Corput que cita la nota. Basta porque todos los usos tienen margen de una
  potencia de $X$.
- El Lema 3 solo usa $p \nmid 12t_0 + 11$, no que $p$ divida a un factor concreto.
- La ecuación (26) se deduce del teorema del número primo de Mathlib por sumación de
  Abel (3.6). No hace falta el segundo teorema de Mertens con su constante.
- En el Lema 2 los bloques son diádicos en el exponente
  ($T^{\delta/2^{k+1}} < p \le T^{\delta/2^k}$), y la constante de cada bloque viene de
  3.7(5).
- El orden de elección de parámetros es $\delta$, $P$, $J_{\max} = n + 4$, $\eta$. En
  Lean $\delta$ no depende de $P$, así que el orden de la nota ($P$ antes que $\delta$)
  también vale.
