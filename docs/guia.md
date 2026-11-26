# Guía: demostraciones matemáticas con IA + Lean

## 1. La idea en una frase

Una IA (un LLM) es muy buena **proponiendo** pasos de una demostración, pero se
equivoca y "alucina". Lean es un **verificador** que no se equivoca: comprueba cada
paso contra unas reglas lógicas mínimas. Juntos: la IA genera, Lean filtra. Lo que
Lean acepta es correcto *aunque la IA no sea fiable*.

## 2. ¿Qué es Lean?

Lean 4 es a la vez un lenguaje de programación y un **asistente de demostración**.
El enunciado es un tipo y la demostración es un programa de ese tipo
(correspondencia de Curry–Howard). Un núcleo pequeño (el *kernel*) lo comprueba todo.

```lean
theorem gauss (n : Nat) : 2 * suma n = n * (n + 1) := by
  induction n with
  | zero => rfl                -- caso base
  | succ n ih =>               -- paso inductivo, con hipótesis `ih`
    simp only [suma]           -- despliega la definición
    grind                      -- cierra la aritmética
```

| Concepto | Qué es |
|---|---|
| **Enunciado** | Lo que va tras los dos puntos. Es lo que *tú* debes revisar. |
| **Tácticas** | `induction`, `simp`, `omega`, `grind`, `ring`, `nlinarith`… transforman el objetivo. |
| **`sorry`** | "Lo pruebo luego". Lean avisa y `#print axioms` lo delata. |
| **Mathlib** | Biblioteca comunitaria con más de 200 000 teoremas (álgebra, análisis, topología…). |

## 3. El bucle IA + Lean

1. **Formalizar el enunciado.** "Hay infinitos primos" → `∀ n, ∃ p, n < p ∧ Primo p`.
   Es el paso más delicado: Lean prueba fielmente *lo que pone*, no lo que querías.
2. **Plan informal.** La idea matemática (Euclides: `n! + 1`) partida en lemas:
   `fact_pos`, `dvd_fact`, `existe_divisor_primo`.
3. **Tácticas** para cada lema.
4. **Compilar y leer errores.** Lean devuelve el objetivo exacto que falta; la IA
   lo lee y corrige. Se repite hasta que compila.
5. **Auditar.** `#print axioms` muestra de qué depende la prueba (aquí solo
   `propext`, `Classical.choice` y `Quot.sound`: los estándar, sin `sorry`).

Ejemplo de error real (`Ejemplos/TeoremaFalso.lean`, que intenta probar algo falso):

```text
error: `grind` failed
ih : 2 * suma n = n * n
h : ¬2 * n + 2 * suma n + 2 = (n + 1) * (n + 1)
⊢ False
```

Ese mensaje es el *feedback* con el que se alimenta a la IA en los sistemas reales.

## 4. Valoración

**Lo que aporta:**
- **Fiabilidad total del resultado.** Si Lean acepta la prueba, es correcta (salvo
  error del kernel o del enunciado). Elimina el gran problema de los LLM en
  matemáticas: pruebas que suenan bien y son falsas.
- **Recompensa verificable.** Lean dice sí/no sin ambigüedad, así que se puede
  entrenar a los modelos por refuerzo. Explica el salto reciente (AlphaProof en la
  IMO 2024; varios sistemas con nivel de oro en la IMO 2025, alguno con pruebas
  formales en Lean; DeepSeek-Prover, Kimina-Prover, Goedel-Prover…).
- **Colaboración a escala.** El *Equational Theories Project* de Terence Tao o la
  formalización del último teorema de Fermat (Kevin Buzzard) reparten miles de
  lemas entre humanos e IA sin tener que fiarse de nadie.
- **Problemas abiertos de "cola larga".** La IA empieza a resolver o formalizar
  algunos (p. ej. ciertos problemas de Erdős), con Lean como garantía.

**Límites:**
- **El enunciado sigue siendo humano.** Lean garantiza la prueba, no que el
  enunciado formal diga lo que querías (*autoformalización*).
- **Formalizar cuesta.** Lo "obvio" en papel pueden ser decenas de líneas.
  Compara `Basico/Euclides.lean` (≈60 líneas) con `ConMathlib/Primos.lean` (1 línea).
- **Sin magia con grandes conjeturas.** La IA es fuerte en olimpiadas y lemas
  técnicos; Collatz, Riemann o Goldbach requieren ideas nuevas.
  `Conjeturas/Collatz.lean` lo ilustra: comprobar mil casos no es probar.
- **Versiones.** Lean y Mathlib cambian rápido (aquí: Lean 4.36.0 y Mathlib
  `v4.36.0`, fijados en `lean-toolchain` y `lakefile.toml`).

**Veredicto:** es probablemente la combinación más prometedora de IA y matemáticas,
precisamente porque no exige confiar en la IA. Para aprender es excelente: Lean es
un profesor infinitamente paciente que nunca acepta un paso flojo.

## 5. Para seguir

- [Natural Number Game](https://adam.math.hhu.de) — juego web para aprender tácticas.
- [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/)
- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) — con Mathlib.
- [Zulip de Lean](https://leanprover.zulipchat.com) — la comunidad.
- Buscadores de lemas: `exact?` dentro de Lean, [Loogle](https://loogle.lean-lang.org).
