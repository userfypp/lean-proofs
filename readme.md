# lean-proofs

Demostraciones en Lean 4 con Mathlib. Ahora mismo el trabajo es el problema de
Erdős #727 para k = 2: ver [docs/erdos727.md](docs/erdos727.md) y la
demostración escrita en [docs/erdos727Proof.md](docs/erdos727Proof.md).

```
proofs/erdos727/     formalización (estructura en docs/erdos727.md)
scripts/             búsquedas numéricas en C y comprobación de axiomas
docs/                notas y listas de problemas
```

Para compilar hace falta [elan](https://github.com/leanprover/elan) (`brew install elan-init`):

```bash
lake exe cache get   # Mathlib precompilada, solo la primera vez
lake build
```

Otras notas: [problemas de Erdős abiertos](docs/erdosProblems.md) y
[problemas abiertos de enunciado elemental](docs/openProblems.md).
