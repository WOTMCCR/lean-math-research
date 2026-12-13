# Sharp order of growth for 2-domination in triangle-distinct graphs

**Private candidate, not submitted.** Read [REPORT.md](REPORT.md) for the mathematical proof and references. A formalized result on all sufficiently large orders, not a solution of all of Written on the Wall II 384b.

For every $n\ge1621$, the maximum 2-domination number among connected simple graphs whose vertices have pairwise distinct triangle counts lies between $625^{-1/3}n^{2/3}$ and $5n^{2/3}$. The bounds use an injective triangle-spectrum charge in a known sampling-and-repair argument and an explicit all-orders family of graphs. For general graphs, writing $t$ for the number of distinct triangle counts and $g$ for 2-domination, the exact integer inequalities include $(g+t-n)_+^3\le125t^2$ and $8g+5t\le8n+63$.

### Declaration map

[Challenge.lean](Challenge.lean) imports Mathlib only, defines the parameters and states the five claims. The five deliberate placeholders there are not dependencies of the proofs. [Solution.lean](Solution.lean) assembles their completed counterparts, all in the namespace **TriangleDistinctExtremal**:

| Declaration | Coverage |
|---|---|
| triangle_distinct_upper | $g^3\le125 n^2$ when the triangle counts are pairwise distinct |
| triangle_distinct_lower | Connected triangle-distinct witness with $n^2\le625g^3$ for each $n\ge1621$ |
| defect_cube | Cubic bound for arbitrary finite simple graphs |
| linear_bound | Explicit linear inequality for arbitrary finite simple graphs |
| large_spectrum | Catalogue floor bound for $t\ge60$ or even $t\ge56$ |

Upper argument: TriangleDomain → RandomSelection → TriangleBound → Cubic. Construction: PairCount → Layout → ClusterGraph → Progressions → OrderedCounts → Distinct → TwoDom → Padded. Padded imports both branches. Axioms prints the dependencies of 17 results. No definition holes are allowed by comparator.json.

### Reproduce in a clean checkout

Use the pinned Lean 4.35.0-rc2 release and Mathlib commit in lake-manifest.json. Linux, Python 3.11+ and the bundled checkers are needed for the extended offline tests. After inspecting the project as usual, from this directory:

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

Run `python3 scripts/align.py` to compare Challenge with the proof development independently of the exported terms. For a source-byte audit, additionally supply a directory containing the following three unmodified files from [Formal Conjectures 8d74a57](https://github.com/google-deepmind/formal-conjectures/tree/8d74a57aadafa82413b97f04af34c2b363427eef), flattened to their basenames:

* FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean
* FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean
* FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean

The script verifies the SHA-256 of each, matches the three definition bodies, and checks the source floor inequality and image expression. It distinguishes the added spectrum condition from the original problem. This syntactic check complements, but cannot replace, independent semantic review.

### Local evidence and limitations

The independent agent checked the proof core at commit 8f00aaf6ce2131f56802f77692e92fa6df5de2dc, recompiled with pinned dependencies, replayed the full imported environment of Padded, checked concrete graphs using independent adjacency counts, and compared the definitions with the source. This is **not** human peer review. Independent priority screening found no exact antecedent but was bounded.

The five claims compiled; the 17 printed proof dependencies use only propext, Classical.choice and Quot.sound. A fresh kernel replay of Solution and separate checks on one Solution export by Lean, con-ron and NanoDa passed. Official export-mode Lake Comparator reached the kernel phase after statement comparison and axiom checking. Host restrictions prevented bubblewrap from starting those kernels; the command as a whole exited 1. Source-mode resolution also hit a host sandbox error. **No full end-to-end Comparator pass, public preflight or Palomar acceptance is claimed.** See the private run's evidence folder for receipts. Re-run the standard source-mode check before proposing any action.

### Attribution and licence

The three graph definitions in Challenge and TriangleDomain are adapted from the Apache-2.0 sources above, copyright 2025–2026 The Formal Conjectures Authors. Other mathematical context and the previous sampling technique are credited in REPORT.md. The autonomous agent performed the mathematical derivation, code, text and local tests; the human scoped the research. See formalization.yaml for the disclosure. Apache-2.0, see [LICENSE](LICENSE).
