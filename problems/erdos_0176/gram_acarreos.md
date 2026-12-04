# Discrepancia en progresiones de longitud fija: una cota de Gram y rangos de acarreos

Sea $N(k,\ell)$ el menor $N$ tal que toda coloración de $[N]$ por signos tiene una progresión de longitud $k$ cuya suma tiene módulo al menos $\ell$. [Enunciado de Erdős #176](https://www.erdosproblems.com/176)

**Resultado.** Para todo \(0<c<1\) fijo se obtiene \(N(k,c\sqrt{k})=O_c(k^2)\), y en el extremo \(N(k,\sqrt{k})=O(k^3)\). La prueba usa una matriz de Gram que incorpora las dos fronteras del intervalo. La cuestión \(N(k,ck)\le C(c)^k\) con \(0<c<1\) fijo sigue sin decidirse por este argumento. En esa escala se obtiene un resultado parcial para las progresiones con rango de acarreos pequeño, y una obstrucción explícita al intento de reducir todas las progresiones a ese caso. No se reclama prioridad.

## 1. Cota finita para el segundo momento

Sea \(f:[N]\to\{-1,1\}\), con \(N\ge k\ge2\), \(h=k-1\), \(R=N+1\). Para cada progresión interior, con \(a,d\ge1\) y \(a+hd\le N\), definimos
\[
S(a,d)=\sum_{u=0}^{h}f(a+ud),\quad W(a,d)=a(R-a-hd),\quad T=\sum_{a,d} W(a,d).
\]
Con \(H=\sum_{x=1}^N x(R-x)=\binom{N+2}{3}\) se cumple
\[
\max_{a,d}|S(a,d)|^2\ \ge\ k-\binom{k}{2}\frac{H}{T}. \tag{1}
\]

**Prueba.** Fijemos \(0\le i<j\le h\). Escribamos \(r=j-i\), \(A=i/r\), \(B=(h-j)/r\). A cada entero \(x\in[N]\) le corresponde el rectángulo
\[
E_x=[Ax,(A+1)x]\times[B(R-x),(B+1)(R-x)].
\]
Tomamos una copia separada del plano para cada clase módulo \(r\). Para \(x<y\) de la misma clase, \(d=(y-x)/r\ge1\) es entero y \(a=x-id\). Las dos longitudes de intersección son
\[
\big((A+1)x-Ay\big)_+=(a)_+,\qquad
\big((B+1)(R-y)-B(R-x)\big)_+=(R-a-hd)_+ .
\]
Por integridad, el producto es positivo exactamente cuando \(a\ge1\) y \(a+hd\le N\). En ese caso es \(W(a,d)\). Para el par fijo de índices la correspondencia entre esos pares \(x<y\) y las progresiones interiores es biyectiva. La entrada diagonal es el área \(x(R-x)\).

Sumar las integrales \(\int_{\mathbb R^2}(\sum_{x\equiv b\bmod r} f(x)\mathbf1_{E_x})^2\) sobre las clases \(b\) da exactamente
\[
0\le H+2\sum_{a,d}W(a,d) f(a+id) f(a+jd).
\]
Al sumar en \(i<j\), las correlaciones constituyen la parte no diagonal de \(\sum W S^2\). Como \(f(x)^2=1\), la parte diagonal vale \(kT\). Se obtiene \(\sum W S^2\ge kT-\binom{k}{2}H\). Los pesos son positivos y \(T>0\), lo que prueba (1).

**Constante explícita.** Sea \(F(n)=\binom{n+2}{3}\) para \(n\ge1\), y \(F(n)=0\) para \(n\le0\). Para cada diferencia \(d\), sumar el peso sobre los inicios da \(F(N-hd)\). Tenemos \(H=F(N)\) y \(T=\sum_{d\ge1}F(N-hd)\). Al agrupar \(N,N-1,\ldots,1\) en bloques de \(h\) enteros, la monotonía da
\[
h(T+H)\ge \sum_{n=1}^{N}F(n)=\binom{N+3}{4}.
\]
De aquí \(T/H\ge (N+3)/(4h)-1\). Si \(N+3>4h\), la desigualdad (1) implica
\[
\max_{a,d}|S(a,d)|^2 \ \ge\ k-\frac{2kh^2}{N+3-4h}. \tag{2}
\]

**Conversión al umbral.** Para \(\ell>0\) sea \(s\) el mayor entero no negativo, de la paridad de \(k\), estrictamente menor que \(\ell\) y a lo sumo \(k\). Si no existe, cualquier \(k\)-progresión ya alcanza \(\ell\). Si existe y \(s^2<k\), una elección suficiente es
\[
N(k,\ell)\ \le\ 4(k-1)+\left\lceil\frac{2k(k-1)^2}{k-s^2}\right\rceil. \tag{3}
\]
Para ese \(N\) el denominador de la pérdida en (2) es estrictamente mayor que \(2kh^2/(k-s^2)\), así que alguna suma tiene cuadrado \(>s^2\). En particular, para \(\ell=c\sqrt{k}\) el margen \(k-s^2\ge(1-c^2)k\) da la cota cuadrática. Para \(\ell=\sqrt{k}\), la integridad da \(k-s^2\ge1\) y la cota cúbica. Para \(\ell=2\) y \(k\) primo impar, (3) da \(N(k,2)\le 4(k-1)+2k(k-1)\). Junto con la cota inferior \(k(k-1)+2\) descrita en el manuscrito de Álex esto fija el orden cuadrático en los primos impares. No se ha obtenido la constante óptima. [Manuscrito de Álex](https://github.com/userfypp/loose-ends/blob/10a3ea774b868a7d8d2f484c2974f36fc2c87548/problems/erdos_0176/paper.tex)

**Control del borde.** El término negativo de (1), normalizado por \(H\), es \(\binom{k}{2}\), mientras que la masa \(T/H\) crece al menos como \(N/(4h)-1\). Esto evita estimar fragmentos. Para \(k\) par, repetir el bloque de \(k/2\) signos positivos seguido de \(k/2\) negativos da suma cero en todas las ventanas de longitud \(k\) y diferencia \(1\), pero un fragmento puede sumar \(k/2\). Eso descarta deducir el control de fragmentos de la sola hipótesis para una diferencia. La demostración de (1) sustituye la localización anterior, sin necesitar una estimación \(O(k^4)\) para la energía de su corte brusco.

## 2. Umbral lineal. Una extensión del conteo de firmas

Usamos el grupo \(G=\mathbb Z/q^D\mathbb Z\) del manuscrito de OpenAI, \(D=\lceil k^{1/10}\rceil\), \(\log q=O(k^{9/10}\log k)\), \(q^D\ge k^{k/100000}\), y su unidad \(\lambda\) módulo \(q^D\). Se usan tres hechos concretos. El lema 3.2 acota el número \(T_{\rm glob}\) de palabras de etiquetas por \(\log T_{\rm glob}=O(k^{3/10}\log k)\). Por el teorema 5.5, cada progresión o bien tiene al menos \(\gamma k\) posiciones de cada bit exterior, \(\gamma=1/100\), o bien sus representantes centrados forman una trayectoria afín. El lema 6.1 limita a cuatro la multiplicidad de cada clave. Una clave consta de la caja de las coordenadas \(y\) y la banda \(\lfloor q^2\|\tilde y\|^2\rfloor\). La palabra de etiquetas fija las cajas y los bits exteriores. [Manuscrito de OpenAI, §§2, 3, 5 y 6](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026/paper.pdf)

Para una progresión cíclica no constante \(n_j=n_0+jd\), \(0\le j<k\), tomemos \(u=\tilde y(n_0)\), \(v=\tilde y(d)\), representantes en \([-1/2,1/2)^D\). Escribimos
\[
\tilde y(n_j)=u+jv-m_j,\qquad (m_j)_i=\lfloor u_i+jv_i+1/2\rfloor,\qquad
t=\dim_{\mathbb R}\operatorname{span}\{m_0,\ldots,m_{k-1}\}.
\]
Si \(T_{\le t}\) es el número de firmas literales (palabras de bits exteriores y claves) para rango a lo sumo \(t\), entonces
\[
\log\max(1,T_{\le t})\le \log T_{\rm glob}
  +O\bigl(D\log k+(1+t)\log(kDq)\bigr). \tag{4}
\]

En cada coordenada las comparaciones \(u_i+jv_i=z-1/2\) usan \(O(k^2)\) rectas, pues \(z=O(k)\). Las caras, incluidos bordes y vértices, dan \(O(k^4)\) palabras escalares y \(\exp(O(D\log k))\) palabras vectoriales. Fijada una de ellas, elijamos una base de su espacio de rango \(t'\le t\). En
\[
\|u+jv-m_j\|^2=\|u\|^2+2j\langle u,v\rangle+j^2\|v\|^2-2\langle u,m_j\rangle-2j\langle v,m_j\rangle+\|m_j\|^2
\]
solo quedan \(3+2t'\) parámetros escalares desconocidos: los tres coeficientes del primer polinomio y los productos de \(u,v\) con los vectores de la base. La banda de cada índice se determina por comparaciones afines en esos parámetros; hay \(O(k(Dq^2+1))\) hiperplanos en total. El número de caras de un arreglo de \(L\) hiperplanos en dimensión \(b\) es a lo sumo \(\sum_{s=0}^b 2^s\binom Ls\le(1+2L)^b\) para \(b\ge1\); esto incluye las igualdades del piso. Multiplicar por el número de palabras de etiquetas y de acarreos da (4).

Por ejemplo, para \(t\le\lfloor k^{1/10}/(\log k)^2\rfloor\) el lado derecho de (4) es \(o(k)\). Fijemos \(0<p\le1/2\) independiente de \(k\) y usemos un único bit Bernoulli\((p)\) de volteo por clave. Por cada firma elegimos la primera aparición de cada clave. Hay al menos \(k/4\) representantes y sus bits finales son independientes; cada color final tiene probabilidad al menos \(p\) en cada posición elegida. Para un color, la media es al menos \(pk/4\) y Chernoff acota la probabilidad de menos de \(pk/8\) por \(\exp(-pk/32)\). La unión sobre ambos colores y las \(\exp(o(k))\) firmas cuesta \(o(1)\). Por tanto una sola coloración conserva una fracción fija de ambos colores finales en **todas las progresiones de rango bajo**, incluidas todas las afines para \(k\) grande. En efecto, si \(\tilde y(n_j)=A+jB\), los \(m_j\) están en el espacio generado por \(u-A,v-B\). La conclusión para esta subfamilia no proporciona una cota inferior para \(N(k,ck)\) en todo el intervalo.

## 3. Por qué el rango grande no desaparece al seleccionar índices

Para cada \(1\le i\le D\), fijemos \(\tau_i=\lfloor ik/(D+1)\rfloor\), distintos si \(k\) es grande. Queremos coordenadas iniciales \(u_i^*=1/2-(\tau_i-1/2)/k\) y paso \(v_i^*=1/k\). Sus acarreos ideales son \(1_{j\ge\tau_i}\); todos los valores \(u_i^*+jv_i^*\) distan al menos \(1/(2k)\) de los semienteros.

Estas palabras ocurren en el propio \(G\). Dado un vector de objetivos \(z_i\) módulo uno, elijamos el dígito de posición \(i-1\) de \(\lambda n\bmod q^D\) como \(\lfloor q\{z_i\}\rfloor\). Los dígitos inferiores contribuyen menos de \(1/q\) en la coordenada \(\lambda n/q^i\bmod1\). El vector realizado aproxima el objetivo con error inferior a \(1/q\) por coordenada, y \(n\) existe por invertibilidad de \(\lambda\). Hagámoslo por separado para \(n_0\) y \(d\). El paso obtenido es no nulo. Los objetivos centrados se mantienen alejados de su corte, por lo que sus errores en representantes reales también son menores de \(1/q\). La perturbación acumulada para \(j<k\) es menor que \(k/q<1/(2k)\) para \(k\) grande. Los acarreos son exactamente los prescritos.

Hay \(D+1\) vectores sucesivos: el cero y los \(D\) prefijos de unos seguidos de ceros. Los \(D\) no nulos son linealmente independientes y cada vector aparece a lo sumo \(\lceil k/(D+1)\rceil\) veces. Sobre cualquier subconjunto \(J\) el rango es al menos \(|J|/\lceil k/(D+1)\rceil-1\). Si \(|J|\ge\eta k\) con \(\eta>0\) fijo, esto es \(\Omega_\eta(D)\). En el grupo completo queda así descartado cubrir cada progresión tomando una fracción fija de sus posiciones con el rango pequeño de (4). La construcción demuestra una obstrucción al conteo por rango; no demuestra que el equilibrio de esos índices se pierda después de los volteos.

## 4. Enunciado pendiente y primer paso

Para refutar la pregunta estricta basta construir, para algún \(\eta>0\) fijo, coloraciones de intervalos con \(\log N/k\to\infty\) y al menos \(\eta k\) términos de cada color en toda progresión de longitud \(k\). Entonces cualquier \(c\in(1-2\eta,1)\) sería un contraejemplo. Para una respuesta afirmativa haría falta imponer \(|S|\ge ck\) en algún lugar de \([C(c)^k]\) para cada \(c\in(0,1)\); (2) solo alcanza la escala de \(\sqrt k\).

**Primer paso para la construcción.** En las progresiones restantes de rango alto, el teorema 5.5 ya da al menos \(\gamma k\) posiciones de cada bit exterior. Para cada bit, elegir \(\lceil\gamma k/4\rceil\) claves distintas testigo, una posición por clave. Investigar si se pueden elegir de modo que el número de **conjuntos no ordenados de testigos** distintos sea a lo sumo \(\exp(Ak)\) con \(A\) absoluto, en un intervalo aún superexponencial. Esta cota es una condición suficiente concreta. Con \(m=\lceil\gamma k/4\rceil\), perder más de la mitad de los testigos cuesta a lo sumo \(2^m p^{m/2}\) por conjunto. Elegir \(p>0\) fijo suficientemente pequeño en términos de \(A,\gamma\) permite la unión para esos conjuntos junto con (4). Se podría empezar por las palabras de etiquetas de muchas cajas distintas, usando la restricción afín dentro de cada caja del lema 5.1. Esta selección de testigos y la cota \(\exp(Ak)\) están sin demostrar. La unión directa sobre \(N^2\) progresiones con \(p\) constante no alcanza la escala pedida.

## Comprobación finita

Desde este directorio, ejecutar `python3 scripts/erdos176_gram_acarreos.py`. El programa comprueba la identidad de intersección, el segundo momento y un ejemplo de acarreos con aritmética exacta.
