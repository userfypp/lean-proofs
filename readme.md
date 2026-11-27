# lean-proofs

Demostraciones en Lean 4 con Mathlib de problemas de Erdős.

| Problema | Estado | Documentación |
|---|---|---|
| #727, k = 2 | Formalizado por completo (sin `sorry`) | [resumen](docs/erdos727/overview.md), [demostración en español](docs/erdos727/proof.md), [artículo en inglés](docs/erdos727/paper/erdos727.pdf) |
| #261 (iii) | Reducción propia a una sucesión entera; sin demostración | [notas de trabajo](docs/erdos261/notes.md) |
| #203 | Recubrimiento 2D estudiado; descartado | [notas de trabajo](docs/erdos203/notes.md) |
| #686 (cuadrados) | Búsqueda sin soluciones para 4, 25, 49 | [notas de #261, §4](docs/erdos261/notes.md) |
| #195 | Búsqueda de permutación sin 4-PA monótonas; descartado | [notas de trabajo](docs/erdos195/notes.md) |
| #835 | **Resultado parcial: k = 10 y k = 12 imposibles.** La reducción a Steiner está formalizada; dos no existencias clásicas quedan como hipótesis | [demostración](docs/erdos835/proof.md), [notas](docs/erdos835/notes.md) |
| #647 | Búsqueda hasta 10⁹ sin ejemplos | [notas de trabajo](docs/erdos647/notes.md) |
| #488 | Búsqueda sin contraejemplo; el extremo es A = {a} | [notas de trabajo](docs/erdos488/notes.md) |
| #677 | Búsqueda sin colisiones (k ≤ 12, n < 2·10⁶) | [notas de trabajo](docs/erdos677/notes.md) |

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
