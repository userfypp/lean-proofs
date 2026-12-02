# loose-ends

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24733864.svg)](https://doi.org/10.5281/zenodo.24733864)

Results on open problems, with Lean 4 proofs checked against Mathlib, write-ups, and the computations behind them.

| Problem | Status | Result |
|---|---|---|
| [Rivera's kth-roots conjecture](problems/rivera_kth_roots) | proved | True: T_k(c) = 0 forces c(c-1) \| k, for every k; found independently by A. Curtis ([paper](problems/rivera_kth_roots/paper.pdf)) |
| [TxGraffiti Conjecture 3](problems/txgraffiti_0003) | proved | False in every degree divisible by 3 |
| [Erdős #727](problems/erdos_0727) | partial | The cases k = 2 and k = 3 ([paper](problems/erdos_0727/paper.pdf)) |
| [Erdős #835](problems/erdos_0835) | partial | k = 10 and k = 12 are impossible ([paper](problems/erdos_0835/paper.pdf)) |

**proved**: the problem is settled and the proof is checked in Lean. **partial**: a checked result that does not settle the whole problem.

Each problem folder has a README with the statement, the result, what was known before, and what each file contains.

This work was done with the assistance of Claude (Anthropic). Lean checks every theorem that CI lists in [`.github/axioms.lean`](.github/axioms.lean), and each of them depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Independent review of the statements and write-ups is welcome: open an issue.

## Build

You need [elan](https://github.com/leanprover/elan).

```bash
lake exe cache get   # prebuilt Mathlib, once
lake build
lake env lean .github/axioms.lean
```

Papers build with `pdflatex paper.tex`. Scripts are single files: `cc -O2 -o search search.c` or `python3 search.py`.

## License

[Apache-2.0](LICENSE), the license of Mathlib and of formal-conjectures, whose statements some files copy verbatim.
