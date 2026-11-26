# Demostraciones matemáticas con IA + Lean

Repositorio de aprendizaje: qué es demostrar teoremas con IA y Lean, una valoración
honesta del enfoque, y demostraciones reales verificadas por Lean 4 (sin Mathlib).

```bash
# Requisitos: elan (gestor de versiones de Lean).  macOS: brew install elan-init
lake build        # verifica TODAS las demostraciones; si compila, son correctas
```

| Fichero | Qué demuestra | Técnica |
|---|---|---|
| [P01_Basicos](LeanIaDemostraciones/P01_Basicos.lean) | Fórmula de Gauss; suma de impares = n² | Inducción |
| [P02_InfinitosPrimos](LeanIaDemostraciones/P02_InfinitosPrimos.lean) | **Teorema de Euclides**: hay infinitos primos (desde cero) | Inducción fuerte, contradicción |
| [P03_RaizDeDos](LeanIaDemostraciones/P03_RaizDeDos.lean) | **√2 es irracional** | Descenso infinito |
| [P04_Collatz](LeanIaDemostraciones/P04_Collatz.lean) | Collatz comprobado para n ≤ 1000; caso general **abierto** (`sorry`) | Cálculo ≠ prueba |
| [ejemplos/TeoremaFalso](ejemplos/TeoremaFalso.lean) | Un enunciado falso que Lean **rechaza** | Control negativo |

---

## 1. La idea en una frase

Una IA (un LLM) es muy buena **proponiendo** pasos de una demostración, pero se equivoca
y "alucina". Lean es un **verificador** que no se equivoca: comprueba cada paso contra
unas reglas lógicas mínimas. Juntos: la IA genera, Lean filtra. Lo que sale de Lean
es correcto *aunque la IA no sea fiable*.

## 2. ¿Qué es Lean?

Lean 4 es a la vez un lenguaje de programación y un **asistente de demostración**.
Escribes un enunciado como un tipo y la demostración como un programa de ese tipo
(correspondencia de Curry–Howard). Un núcleo pequeño (el *kernel*) comprueba todo.

```lean
theorem gauss (n : Nat) : 2 * suma n = n * (n + 1) := by
  induction n with
  | zero => rfl                -- caso base
  | succ n ih =>               -- paso inductivo, con hipótesis `ih`
    simp only [suma]           -- despliega la definición
    grind                      -- cierra la aritmética
```

- **Enunciado**: lo que está tras los dos puntos. Es la parte que *tú* debes revisar.
- **Tácticas** (`induction`, `simp`, `omega`, `grind`…): órdenes que transforman el objetivo.
- **`sorry`**: "lo pruebo luego". Lean lo marca con un aviso y `#print axioms` lo delata.
- **Mathlib**: la biblioteca comunitaria (más de 200.000 teoremas: álgebra, análisis,
  topología…). Aquí no la usamos para que el proyecto compile en segundos; para
  matemáticas serias es imprescindible.

## 3. Cómo lo he hecho (el bucle IA + Lean)

1. **Formalizar el enunciado.** Traducir "hay infinitos primos" a
   `∀ n, ∃ p, n < p ∧ Primo p`. Es el paso más delicado: un enunciado mal escrito
   puede ser trivial o falso, y Lean probará fielmente *lo que pone*, no lo que querías.
2. **Plan informal.** Escribir la idea matemática (Euclides: `n! + 1`) y partirla
   en lemas: `fact_pos`, `dvd_fact`, `existe_divisor_primo`.
3. **Escribir tácticas** para cada lema.
4. **Compilar y leer los errores.** Lean responde con el objetivo exacto que falta.
   La IA lee ese mensaje y corrige. Se repite hasta que compila.
5. **Auditar.** `#print axioms` muestra de qué depende la prueba (solo los tres
   axiomas estándar: `propext`, `Classical.choice`, `Quot.sound`; nada de `sorry`).

En este repositorio, las cuatro pruebas compilaron a la primera (son teoremas
clásicos y cortos). Para ver cómo es un fallo, `ejemplos/TeoremaFalso.lean` intenta
probar `2 · suma n = n · n`, que es falso. Lean lo rechaza y enseña por qué:

```text
error: `grind` failed
ih : 2 * suma n = n * n
h : ¬2 * n + 2 * suma n + 2 = (n + 1) * (n + 1)
⊢ False
```

Ese mensaje es el "feedback" que alimenta a la IA en sistemas reales.
Puedes comprobarlo con `lake env lean ejemplos/TeoremaFalso.lean`.

## 4. Valoración

**Lo que aporta (mucho):**
- **Fiabilidad total del resultado**: si Lean acepta la prueba, es correcta (salvo
  error del kernel o del enunciado). Elimina el principal problema de los LLM en
  matemáticas: las pruebas que suenan bien y son falsas.
- **Recompensa verificable**: como Lean dice sí/no sin ambigüedad, se puede entrenar
  a los modelos con aprendizaje por refuerzo. Esto explica el salto reciente
  (AlphaProof en la IMO 2024; varios sistemas con nivel de oro en la IMO 2025,
  alguno con pruebas formales en Lean; DeepSeek-Prover, Kimina-Prover, Goedel-Prover…).
- **Escala y colaboración**: proyectos como el *Equational Theories Project* de
  Terence Tao o la formalización del último teorema de Fermat (Kevin Buzzard)
  reparten miles de lemas entre humanos e IA sin tener que fiarse de nadie.
- **Revisión de matemáticas difíciles**: la IA está empezando a resolver o
  formalizar problemas abiertos "de cola larga" (p. ej. algunos problemas de Erdős),
  con Lean como garantía.

**Límites (reales):**
- **El enunciado sigue siendo humano.** Lean garantiza la prueba, no que el enunciado
  formal diga lo que querías. Es el punto donde más fallan los sistemas
  (“autoformalización”).
- **Formalizar cuesta.** Lo que en papel es "es obvio", en Lean pueden ser decenas de
  líneas. Mathlib ayuda mucho, pero hay áreas poco cubiertas.
- **No hay magia con conjeturas abiertas.** La IA es fuerte en problemas tipo
  olimpiada y lemas técnicos; las grandes conjeturas (Collatz, Riemann, Goldbach)
  requieren ideas nuevas que hoy ningún sistema produce. `P04_Collatz` lo ilustra:
  comprobar mil casos no es probar el caso general.
- **Versiones.** Lean y Mathlib cambian rápido; pruebas de hace un año pueden
  necesitar ajustes (aquí: Lean 4.36.0, fijado en `lean-toolchain`).

**Veredicto:** es probablemente la combinación más prometedora de IA y matemáticas,
precisamente porque no exige confiar en la IA. Para aprender, es excelente: Lean es
un profesor infinitamente paciente que nunca acepta un paso flojo.

## 5. Para seguir

- *Natural Number Game* (juego web para aprender tácticas): https://adam.math.hhu.de
- *Theorem Proving in Lean 4*: https://lean-lang.org/theorem_proving_in_lean4/
- *Mathematics in Lean* (con Mathlib): https://leanprover-community.github.io/mathematics_in_lean/
- Comunidad: https://leanprover.zulipchat.com
- Siguiente paso sugerido: añadir Mathlib (`lake exe cache get`, ~5 GB) y repetir
  Euclides usando `Nat.exists_infinite_primes` para comparar.
