# AGENTS.md

Instructions for AI agents (and humans) working on this repository. Read this file in full before
changing anything. When a rule here conflicts with a direct request from the maintainer, the
request wins; when it conflicts with your own habits, this file wins.

## What this repository is

`loose-ends` collects proofs, counterexamples and partial results on open problems, checked in
Lean 4 with Mathlib whenever possible. Any rigorous proof is welcome, with or without Lean. Every result is public, citable (Zenodo DOI in
`CITATION.cff`) and may be submitted to the [Palomar registry](https://palomar-registry.org).
Treat everything as a publication: a wrong claim here is worse than no claim.

Maintainer: Álex Lidón Murcia. Licence: Apache-2.0 (the licence of Mathlib and formal-conjectures).

## Layout

```
problems/<slug>/          one folder per problem
  README.md               statement, status, result, proof sketch, prior work, file tables
  paper.tex / paper.pdf   amsart write-up; the PDF is committed next to the source
  lean/                   formal proof; one topic per file, main.lean holds the main theorems
  scripts/                single-file searches and checks (C or Python)
palomar/<slug>/           Palomar entries: Challenge.lean, Solution.lean, comparator.json,
                          formalization.yaml (see palomar/README.md)
.github/axioms.lean       #print axioms for every main theorem; CI parses its output
.github/workflows/ci.yml  builds changed Lean files and dependents, then checks axioms
lakefile.toml             libraries `problems` (globs problems.+) and `palomar` (palomar.+)
lean-toolchain            leanprover/lean4:v4.36.0; Mathlib pinned to rev v4.36.0
```

Slugs: `erdos_NNNN` (four digits, erdosproblems.com number), otherwise `<source>_<id>` or a short
descriptive snake_case name (`rivera_kth_roots`, `txgraffiti_0003`, `dow_recurrence_index`).
Lean module names follow the path: `problems.<slug>.lean.<file>`.

## Build and check

```bash
lake exe cache get                   # prebuilt Mathlib, once per checkout
lake build                           # every proof in problems/ and palomar/
lake build problems.<slug>.lean.main # one problem only, much faster
lake env lean .github/axioms.lean    # axioms of every main theorem
```

Lean and elan are not always preinstalled in agent containers. If `lake` is missing, install
elan (`curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none`),
then run `lake exe cache get`. Never build Mathlib from source; if the cache is unreachable, say
so instead of claiming the proof compiles.

CI (`.github/workflows/ci.yml`) skips Lean when a push touches no `.lean`, `lakefile.toml`,
`lake-manifest.json`, `lean-toolchain` or the workflow. Otherwise it builds and requires that
every `#print axioms` line in `.github/axioms.lean` reports exactly
`[propext, Classical.choice, Quot.sound]`. A weekly run rebuilds from scratch.

## Lean rules (hard)

1. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `@[extern]` in
   `problems/`. The only `sorry`s allowed in the repository are the statements in
   `palomar/*/Challenge.lean`, which is how Palomar challenges are written.
2. Computer-checked finite facts use `decide +kernel` (kernel reduction), never `native_decide`.
   If a computation is too heavy for the kernel, restructure it (smaller certificates, a
   verified checker, a better algorithm); do not weaken the trust base.
3. Facts from the literature that are not in Mathlib and cannot be formalised now (e.g.
   nonexistence of S(4,5,15) from an exhaustive search) enter as explicit hypotheses of the
   theorem (`(h : ¬ SteinerExists 4 5 15) → ...`), never as axioms. Say so in the README.
4. Statements from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
   are copied verbatim, with a link to the file, in a separate file (`formal_conjectures.lean`
   or `main.lean`). If you need a different form, prove an equivalence with the verbatim one.
5. Every new main theorem gets a `#print axioms` line in `.github/axioms.lean` and an import of
   its module there.
6. Files use the module system as in existing files: `module`, `public import ...`, a `/-! -/`
   docstring explaining the file, `@[expose] public section`, a namespace per problem
   (`Erdos727`, `Erdos835`, `DOW`, `RiveraKthRoots`, `Txgraffiti3`).
7. Raise `maxHeartbeats` / `maxRecDepth` only locally (`set_option ... in`) and only when needed.
8. Do not edit Mathlib, `lake-manifest.json` or the toolchain unless the task is a toolchain
   bump; a bump must rebuild everything and keep the axioms check green.

## Status and honesty

README status icons (top-level table) mean exactly this:

| Icon | Meaning |
|:-:|---|
| ✅ | the statement is proved and the proof is checked in Lean |
| 📝 | proved on paper with computer checks, not yet in Lean |
| ❌ | disproved, counterexample checked in Lean |
| 🧩 | a checked partial result that does not settle the whole problem |
| 🚧 | work in progress: a proof sketch or unfinished write-up, recorded in its current state |

- Never upgrade a status without the corresponding artefact. "Checked in Lean" means `lake build`
  succeeded and the axioms check passed in this session or in CI, not "should compile".
- A problem counts as open only after a prior-work search (below). If a result turns out to be
  known or claimed earlier, say so prominently in the README; an independent proof (on paper or
  in Lean) may still be kept.
- Unfinished work is not deleted: record it as 🚧 with what is done and what is missing.
- Credit independent and earlier work explicitly, with dates (see the Erdős #835 and Rivera
  READMEs for the expected tone).
- Distinguish proved, conditional, heuristic and numerical claims everywhere. Numerical evidence
  never appears in a theorem statement.
- Report failures. A dead end that is documented saves the next agent days.

## Prior-work search (before investing in a problem)

Check, in this order, and record what you found in the problem README:

1. [erdosproblems.com](https://www.erdosproblems.com) page and its comments/forum thread
   (for Erdős problems), and the formal-conjectures file and its git history (status tags
   `research open/solved`, recent PRs and issues often announce solutions).
2. arXiv full-text search for the problem name/number and key objects, last 2 years first.
3. GitHub code search for the problem number (2026 saw many AI-assisted attempts published as
   repositories; e.g. `erdos 727`, `kourovka 20.52`).
4. OEIS for any integer sequence involved.
5. The Palomar registry for existing Lean proofs.
6. Zenodo, preprints.org and GitHub repository search for the source paper's arXiv number and
   title words. Many AI-assisted solutions of recent arXiv conjectures appear there weeks before
   anything reaches arXiv; arXiv search alone misses them.

## Choosing problems

- Prefer problems with a concrete, checkable target (a statement in formal-conjectures, an
  explicit conjecture in a paper) and a plausible method. State the method's expected
  obstruction before starting.
- Avoid problems announced in the last few days unless the maintainer asks for them.
- Many Erdős and Green problems are being attacked intensively by AI-assisted groups; check the
  last weeks of activity before starting, and expect races.
- See the triage log at the end for problems already assessed and why they were set aside.

## README of a problem

Follow the existing ones: title; source with link and date; statement (LaTeX in `$...$`);
**Status:** line in bold; result; proof sketch in numbered steps; `## Lean` with the main
theorem signatures and a file table; `## Scripts` with a table (script, what it checks,
result); `## Prior and independent work`. Add the problem to the top-level README table
(icon, link, one-line result, links to 📄 🔷 🧪 that exist).

## Papers

`paper.tex` uses `amsart`, author "Álex Lidón Murcia", and cites the Lean theorem names with
`\lean{...}`. Build with `pdflatex paper.tex` (twice for references) and commit `paper.pdf`
next to the source. Do not commit `.aux`, `.log`, `.out`.

## Scripts

Single files, runnable as `cc -O2 -o name name.c` or `python3 name.py`, with a header comment
saying what is checked, the parameters and the expected output. Compiled binaries (files without
an extension under `problems/`) are git-ignored; never commit them. Each search should also be
run once on a deliberately wrong variant to show it can fail, as in `rivera_kth_roots/scripts`.

## Palomar entries

See `palomar/README.md`. `Challenge.lean` imports only Mathlib and states the theorems with
`sorry`; `Solution.lean` imports the proofs from `problems/`. In `comparator.json` keep
`definition_names` empty unless a hole is intended: a name there is compared by type only (see
PR #13). `formalization.yaml` follows the schema linked in its first line; describe the role of
AI honestly. Check locally with `lake comparator --config palomar/<slug>/comparator.json`.

## Git

- Work on the branch you are given; never push to `main` directly; open a pull request only when
  the maintainer asks.
- One logical change per commit; imperative, specific subject lines in English
  (e.g. "Erdős #835: rule out k = 12").
- Do not commit secrets, build outputs, `.lake/`, or scratch files.
- Do not put links to agent sessions in commit messages or pull request descriptions.

## Language and style

Repository text is in English. Write plainly: short sentences, exact statements, no hype. Use
the conventions already present (Unicode in prose, LaTeX in math, `snake_case` file names).

## Triage log

Problems assessed and set aside, with the reason. Update this when you assess a new problem.

| Problem | Assessed | Verdict |
|---|---|---|
| Erdős #727, k ≥ 4 | 2026-12 | Quadratic families stop at k = 3 (four squares are never in AP; the PTE search found no non-symmetric 4-chains). The quartic family n = 8t⁴ − 18t² + 6 (k = 4) has factors 2t² ± t − 2 whose cofactor primes p ∈ (T log T, T^{3/2}) need equidistribution of roots of quadratics modulo primes in short ranges beyond Duke–Friedlander–Iwaniec/Tóth. Not feasible with current tools. |
| Erdős #396 (all k) | 2026-12 | Same obstruction as #727. |
| Erdős #617 | 2026-12 | r = 5 settled by Xia–Szeider by SAT (arXiv 2610.24484); general case far off. |
| Erdős #686 | 2026-12 | Only square N remain (N = 4, 25 open); others are excluding ratio 4 case by case. Crowded. |
| Erdős #203 | 2026-12 | Lattice-covering approach: Σ 1/h_p over primes with h_p ∣ L stays ≈ 0.90 for L ≤ 2000, so no covering of that shape. Several groups report failures. |
| Erdős #700(b) | 2026-12 | Many n with f(n) > √n numerically (21,974 up to 10⁶) but no provable infinite family found (n = mq², primorials fail or lose margin). Minor sub-question. |
| Erdős #1059 | 2026-12 | Heuristic expected number of solutions ≈ 1.78: sieve methods cannot decide it. |
| Kourovka 20.51 | 2026-12 | C₁₉ ⋊ C₃ has 9 classes and k(G × C_r) = r·k(G), so the question reduces to prime t ≥ 5. Frobenius and metabelian constructions give t = m + (N − 1)/m and need N = m(t − m) + 1 to be a suitable prime power: a Goldbach-type condition. Needs a genuinely new construction. |
| Kourovka 20.52 | 2026-12 | Odd multiples reduce to powers of two; arielbenavi/kourovka-20-52 covers m < 16384 and two infinite families; m = 2¹⁴ open there. Same norm-condition obstruction. A negative answer was claimed on GitHub (MortisQAQ, 2026-11-28, Python/GAP, unverified). |
| Shankar, arXiv 2607.23117, Conj. 4.1 (Catalan many extremal even-intersecting path families) | 2026-12 | Kept as 🚧 in `problems/shankar_eventown_paths`: a complete proof sketch, not yet written up. Claimed earlier by D. Bhattacharjee (Zenodo 23281334, 10 Oct 2026; 24091548) with the same classification of equality cases, and by FDmd233/catalan-lattice-path-classification (unconfirmed). Missing: paper.tex and, optionally, Lean. |
| BEFRS tree–odd-cycle Ramsey f(m) | 2026-12 | Lin–You (arXiv 2609.00944) proved f(m) = ⌈(2m−1)/3⌉ for large m; the only non-explicit input is the Hladký–Piguet dense LKS theorem. Small m needs an explicit Loebl-type lemma; low chance. |
| Berndt et al. sign sum S(k) > 0 (arXiv 2501.03234) | 2026-12 | Crowded: Fraser (GitHub) has S(p) ~ ½ p log p conditionally and positivity to 6·10⁶; Yu (Zenodo) has congruences. Positivity for all primes needs new input. |
| Rotgé–Tenenbaum box uniqueness (arXiv 2602.02349) | 2026-12 | No ties found in dimensions 3–9 up to volume 4·10⁵; no plausible method. |
| Subtraction games, Conj. 52 (arXiv 2609.05358) | 2026-12 | Sufficiency easy; necessity is of Ward type and looks hard. |
| Erdős #176, N(k,2) ≤ k² | 2026-12 | Worked on: `problems/erdos_0176` proves N(k,c√k) = O(k²) for fixed c < 1 by a Gram-matrix argument, so p²−p+2 ≤ N(p,2) ≤ 2p²+2p−4 (previously O(k³)). The method stops at ℓ ≈ √k; the linear threshold N(k,ck) ≤ C^k needs other tools (see `gram_carry_rank.md`, Sections 2–5). The constant (conjecturally N(k,2) ≤ k²) is open. Z. Hunter is listed as working on it. |
| Balister–Győri–Schelp (arXiv 2607.08630) | 2026-12 | Proof claimed in arXiv 2611.32557 (24 Nov 2026). |
| Gaiser S₃(k;2) (arXiv 2608.08789) | 2026-12 | Formula refuted for k = 3..11 (Zenodo 22012336); corrected formula claimed (Zenodo 24050500). Crowded. |
| Jordan totient collisions J_k(n) = J_k(n+1), k ≥ 3 (Zenodo 21808191) | 2026-12 | A size argument forces n odd and n ≈ k·2^k within relative width (2/3)^k, but an exact arithmetic step is missing. Not pursued. |
