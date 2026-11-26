# lean-proofs

[![Lean](https://github.com/userfypp/lean-proofs/actions/workflows/lean.yml/badge.svg)](https://github.com/userfypp/lean-proofs/actions/workflows/lean.yml)

Demostraciones matemáticas verificadas por **Lean 4**, como introducción a la
demostración asistida por IA. Si `lake build` termina sin errores, el núcleo de
Lean ha comprobado cada teorema.

- 📖 [Guía: qué es, cómo funciona y valoración](docs/guide.md)
- 🗺️ [Mapa de problemas abiertos de enunciado elemental](docs/openProblems.md)
- 🎯 [Problemas de Erdős abiertos y comprensibles](docs/erdosProblems.md)
- 🔬 [Informe sobre el problema de Erdős #727](docs/erdos727.md)

## Contenido

| Teorema | Fichero |
|---|---|
| Fórmula de Gauss · suma de impares = n² | [basic/sums](proofs/basic/sums.lean) |
| **Infinitos primos** (Euclides, desde cero) | [basic/euclid](proofs/basic/euclid.lean) |
| **√2 es irracional** | [basic/sqrtTwo](proofs/basic/sqrtTwo.lean) |
| Collatz: verificado hasta 1000, caso general abierto | [conjectures/collatz](proofs/conjectures/collatz.lean) |
| Euclides y √2 en Mathlib · puente `Primo ↔ Nat.Prime` | [mathlib/primes](proofs/mathlib/primes.lean) |
| **Teorema de Nicómaco** (∑ i³ = (∑ i)²) | [mathlib/sums](proofs/mathlib/sums.lean) |
| Media aritmética ≥ geométrica · `x + 1/x ≥ 2` | [mathlib/inequalities](proofs/mathlib/inequalities.lean) |
| **Erdős #727 (k=2)**: reducción, criterio exacto y núcleo de una prueba candidata | [erdos/erdos727](proofs/erdos/erdos727.lean) · [erdos727Family](proofs/erdos/erdos727Family.lean) |

`basic/` y `conjectures/` solo usan el núcleo de Lean; `mathlib/` y `erdos/` usan Mathlib.

## Uso

Instala [elan](https://github.com/leanprover/elan) (en macOS: `brew install elan-init`) y:

```bash
lake exe cache get   # Mathlib precompilada (~5 GB, solo la primera vez)
lake build           # verifica todas las demostraciones
```

Para añadir una demostración, crea `proofs/<tema>/<nombre>.lean` siguiendo el
formato de los existentes e impórtala en `proofs.lean`.
