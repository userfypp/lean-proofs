# lean-proofs

Demostraciones en Lean 4 con Mathlib de problemas de Erdős.

| Problema | Estado | Documentación |
|---|---|---|
| #727, k = 2 | Formalizado por completo (sin `sorry`) | [resumen](docs/erdos727/overview.md), [demostración en español](docs/erdos727/proof.md), [artículo en inglés](docs/erdos727/paper/erdos727.pdf) |
| #261 (iii) | Reducción propia a una sucesión entera; sin demostración | [notas de trabajo](docs/erdos261/notes.md) |
| #203 | Recubrimiento 2D estudiado; descartado | [notas de trabajo](docs/erdos203/notes.md) |
| #686 (cuadrados) | Búsqueda sin soluciones para 4, 25, 49 | [notas de #261, §4](docs/erdos261/notes.md) |
| #195 | Búsqueda de permutación sin 4-PA monótonas; descartado | [notas de trabajo](docs/erdos195/notes.md) |

## Estructura

```
proofs/<problema>/      formalización en Lean (un módulo por paso)
docs/<problema>/        resumen, demostración en lenguaje natural, notas y artículo (paper/)
docs/surveys/           listas y mapas de problemas abiertos
scripts/<problema>/     búsquedas y comprobaciones numéricas (C, Python)
scripts/axioms.lean     comprobación de axiomas que ejecuta el CI
```

## Compilar

Hace falta [elan](https://github.com/leanprover/elan) (`brew install elan-init`):

```bash
lake exe cache get   # Mathlib precompilada, solo la primera vez
lake build
```

El artículo se compila con `tectonic docs/erdos727/paper/erdos727.tex`.

## Mapas de problemas

- [Problemas de Erdős abiertos](docs/surveys/erdosProblems.md)
- [Problemas abiertos de enunciado elemental](docs/surveys/openProblems.md)
