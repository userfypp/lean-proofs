# lean-proofs

Work on open problems: Lean 4 proofs checked with Mathlib, write-ups, and the computer searches behind them.

The list of problems and where each one stands is in [problems/README.md](problems/README.md).

## Layout

```
problems/
  README.md         every problem with its status and result
  erdos_0727/
    README.md       the problem, the result, and what each file is
    paper.tex       write-up, with paper.pdf built from it
    lean/           formal proof
    scripts/        searches and numerical checks
.github/
  workflows/ci.yml  builds all Lean files and checks their axioms
  axioms.lean       the theorems whose axioms CI checks
```

A problem folder always has a `README.md`. It has `paper.tex`, `lean/` or `scripts/` only when there is something to put there.

## Names

- Files and folders are lowercase `snake_case`. The only exceptions are names fixed by a tool: `README.md`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`.
- A problem folder is `<source>_<number>` with the number padded to four digits, like `erdos_0727`. A problem without a number uses a short name, like `lonely_runner`.
- A Lean module path is its file path (`problems.erdos_0727.lean.main`). Its namespace is the folder name in UpperCamelCase without the padding (`Erdos727`).

## Build

You need [elan](https://github.com/leanprover/elan).

```bash
lake exe cache get
```

```bash
lake build
```

```bash
lake env lean .github/axioms.lean
```

The first command downloads a prebuilt Mathlib, and you only need it once. A paper builds with `tectonic paper.tex`. Each script is a single file: `cc -O2 -o search search.c` or `python3 search.py`.
