# Palomar submissions

Each folder is one entry for the [Palomar registry](https://palomar-registry.org) of Lean-verified results.

| Folder | Theorems |
|---|---|
| `rivera_kth_roots` | `RiveraKthRoots.rivera_conjecture`, `RiveraKthRoots.valuation` |
| `erdos_0727` | `Erdos727.erdos_727_k_2`, `Erdos727.K3.erdos_727_k_3` |
| `dow_recurrence_index` | `DOW.conjecture61`, `DOW.ncard_leximinOfIndex_two` |

| File | Contents |
|---|---|
| `Challenge.lean` | the definitions and statements, importing only Mathlib |
| `Solution.lean` | imports the proofs from `problems/` |
| `comparator.json` | the declarations that must match |
| `formalization.yaml` | authors, sources, role of AI, scope |

To submit, give the [form](https://submit.palomar-registry.org) the repository, a full commit SHA, `palomar/<folder>/comparator.json` as the Comparator configuration and `palomar/<folder>/formalization.yaml` as the metadata path. Leave the project path empty.

Check a folder locally with `lake comparator --config palomar/<folder>/comparator.json`. It needs `bwrap`, and `nanoda_bin` unless `enable_nanoda` is set to `false` in a local copy of the configuration.
