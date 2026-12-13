# Total domination and annihilation

**Private candidate. Not submitted, registered or peer-reviewed.** [Mathematical manuscript](REPORT.md) · [Verification and exact limits](VERIFICATION.md) · [Independent automated audit](verification/review-final.md).

For a finite connected simple graph with at least two vertices, the total domination number is at most the annihilation number plus one. If there is a four-cycle, whether induced or not, the additive one is unnecessary. This includes graphs with leaves. The exact catalogue target is [Written on the Wall II 298](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=174).

## What is proved

In namespace WrittenOnTheWallII.GraphConjecture298:

| Declaration | Scope |
|---|---|
| conjecture298 | Exact original formulation for order greater than two, including all six pairwise inequalities of four vertices, the four cycle edges, and no forbidden chords. |
| total_domination_annihilation | Plus-one bound for every nontrivial connected graph; order two included. |
| weighted_domination | Six times total domination is at most three times the order plus twice the number of leaves plus the number of degree-two vertices. |
| mixed_transversal | On a finite ground set, six times the least transversal size is at most twice the number of variables plus two per pair and one per larger constraint. Repetitions allowed. |

Challenge.lean is the independent statement-only surface. It imports only Mathlib and has four intentional proof placeholders. Its five graph definitions are fully specified. Solution.lean imports Cutoff, not Challenge; no proof placeholder is on its import path. The definitions in TotalDomain.lean match the Challenge definitions exactly.

* Mixed transversal: CoverBasics → CoverPairs → MixedCover.
* Degree weights: TotalDomain → GraphTools → Supports → Weighted, using MixedCover.
* Two-set argument: GraphTools → Frontiers → Boundary.
* Minimum-sum degree set: Frontiers → LowCut; Weighted, Boundary and LowCut → Cutoff → Solution.
* Axioms.lean prints four statement signatures and sixteen axiom checks.

## Reproduce

Lean 4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. Use Python 3.11+ and the Lean distribution's bundled checkers. From a clean checkout, the first command downloads dependencies and caches. It can be skipped with the exact packages already installed.

```sh
lake exe cache get
lake build Solution Challenge Axioms
lake env lean Axioms.lean
lake env python3 scripts/replay.py --fresh
```

The first step obtains dependencies and requires network access. With preinstalled dependencies one can supply their compiled library directories on LEAN_PATH (no existing project objects needed), use the pinned Lean bin directory on PATH, and run the last Python command directly. It recompiles in a fresh temporary directory with warnings fatal for the proof path. It then replays the entire imported Solution environment and exports exactly the declarations chosen by the pinned Lake comparator, running Lean's default kernel, con-ron and NanoDa directly. These individual checks are not the full Comparator. To ask for the **sandboxed export-mode** Comparator as well, add `--comparator`; its actual exit code is returned. No sandbox is disabled. Export bytes can vary with a different build; compare hashes within a given run.

For an ordinary Palomar-style **source-mode** check on a Linux host which supports bubblewrap, use the [official template check](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh) after inspecting the current template, or generate the same temporary local configuration using

```sh
tmp=$(mktemp)
python3 - "$tmp" "$(lean --print-prefix)" <<'PY'
import json,sys
cfg=json.load(open('comparator.json'))
cfg.pop('enable_nanoda',None)
cfg['external_kernels']={k:[sys.argv[2]+'/bin/'+b] for k,b in [('nanoda','nanoda_bin'),('con-ron','con-ron')]}
json.dump(cfg,open(sys.argv[1],'w'))
PY
lake comparator --config "$tmp"
```

The temporary external kernel paths **do not** belong in the submitted comparator.json. No public intake, registration or submission is part of these tests.

## Source audit

Run **python3 scripts/align.py** to compare the two project surfaces. To compare with the exact [upstream revision](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef), append a directory path containing these four unmodified files flattened to their basenames:

* FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean
* FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean
* FormalConjecturesForMathlib/Combinatorics/SimpleGraph/AnnihilationNumber.lean
* FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean

The script checks the four SHA-256s, five full definition bodies and the exact namespace, binders, local scope and proposition, omitting only the research-catalogue attribute. It performs a simple source screen, not an independent proof check. To check metadata, run **python3 scripts/metadata.py DIRECTORY** with PyYAML and jsonschema installed and with the v0.4.schema.json, msc.json and arxiv-codes.json reference files in DIRECTORY.

## Attribution and consent

The graph definitions and original proposition are from the Apache-2.0 Formal Conjectures sources above, copyright 2025–2026 The Formal Conjectures Authors. Prior mathematical work is credited in REPORT.md. The owner scoped the research. GPT-6.3 Astra performed the mathematical derivation, implementation, documentation and local checks; additional agents reviewed them. Draft authorship/maintenance fields do not confer permission to submit. The source snapshot carries the [Apache-2.0 licence](LICENSE); cited works retain their own licences. The original mathematical proof is independent of external domination or transversal theorems. A bounded prior-art search is not proof of historical priority.
