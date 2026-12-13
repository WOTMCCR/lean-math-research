# Verification record

**Private research only.** This package has exact Lean proofs, two fresh transitive Lean kernel replays, separate three-kernel checks of the same export, and an independent automated mathematical/source review. **The protected end-to-end Comparator did not pass in this environment.** No registry or upstream submission was made.

## Scope and reproducibility

* Audited proof revision: 5429c35aaf979274ea46c44289400d0011852efd, project TwoGap. Added documentation and receipts do not change Lean source, build configuration, dependency lock or comparator.json. Check [the audited hashes](verification/independent/source-sha256.txt) against files here.
* Lean 4.35.0-rc2 at 11acb17ec6b07a8f9e9173e6845197929540936b, Linux x86-64. Mathlib at 065356127b1dc0016f66b7283ce0ce2c4055aa55. [Separate Lake build](verification/twogap-lake-build.log) verifies the nine dependency source heads, then builds Challenge, Solution and Axioms with empty project outputs and a local dependency cache. It exited 0 on 13 December 2026 at 13:00:46 UTC.
* [Source alignment](verification/twogap-align.log) checks that all five declarations have byte-identical statement text. The Challenge alone has five theorem placeholders. The four exact invariant definitions and one decision instance match the pinned upstream bodies on both sides. No placeholder, native decision oracle, unsafe declaration, custom axiom or Challenge import was found on the proof side.
* [Primary strict rebuild and replay](verification/twogap-replay-full.log): 17 modules, warnings fatal except in Challenge; 25 actual axiom lists, all subsets of propext, Classical.choice and Quot.sound. The five endpoints use just these three. Whole-import replay by leanchecker --fresh Solution exited 0 at 13:09:01 UTC. Fresh kernel replay is not the same as rebuilding Mathlib sources.
* [Independent automated report](verification/independent/review-final.md), SHA-256 292952404501e142214b228f58b732ccd68aee995be8ec531a2624153bedff86. The reviewer independently [matched the statements and axiom sets](verification/independent/semantics.log), [tested the reverse-order invariant and square family](verification/independent/ledger-and-chain.log), and [rebuilt the 17 modules and replayed the whole import closure](verification/independent/rebuild.log) with exit 0 at 13:09:56 UTC. All 32 entries in the original independent manifest (SHA-256 0bf8aa137efe7d0bed63528b8c8626f02edf6d8e78f0c93a7726f674aa251982) were verified before packaging. Only a portable subset of these files is bundled; [its checksums](verification/independent/SHA256SUMS) are taken without modifying the files. The two large exports are reproducible, not bundled.

## Comparator and direct checks

Independent and primary exports agree exactly.

| Export | Bytes | SHA-256 |
|---|---:|---|
| Challenge.ndjson | 24,867,501 | a12b3eb6f424527a51ffe6b659f0647c29fe5279ac340a5eaadc1c17868f387c |
| Solution.ndjson | 39,219,984 | 41496cd19543e4ecd5df63591fce53dcc3a8e4ca6be8ec84c3381685aa21f046 |

1. [Static checks](verification/twogap-static.log) passed for the exported target types and permitted proof dependencies, using Lake.Check.compareAt and Lake.Check.checkAxioms in the pinned Linux library. The [independent static check](verification/independent/static-comparator-core.log) also passed.
2. Five [negative controls](verification/twogap-controls.log) separately changed the upper denominator, witness order, 2-domination predicate, annihilation predicate, or whitelist for classical choice. All five were rejected for the intended reason.
3. **Direct kernels:** Lean default, con-ron in verified mode with one job (7,844 declarations accepted), and NanoDa all exited 0 on the same solution export by 13:10:31 UTC. See [commands and results](verification/twogap-replay-full.log). The independent direct receipts are [Lean](verification/independent/direct-lean-export.log), [con-ron](verification/independent/direct-con-ron.log), and [NanoDa](verification/independent/direct-nanoda.log).
4. **Protected path blocked:** the [source-mode attempt](verification/twogap-source-comparator.log) stopped at dependency resolution when bubblewrap could not create /root on a read-only filesystem. The [export-mode attempt](verification/twogap-replay-full.log) exited 1 at 13:10:36 UTC; bubblewrap was denied a NETLINK_ROUTE socket before isolated checkers could run. The [independent command](verification/independent/official-export-comparator.log) encountered the same restriction. The command's rejection text refers to failed isolated launches. No sandbox was weakened. A compatible protected host and the owner's authorization are still needed before any public submission.

## Supplementary evidence

The primary [small graph screen](verification/twogap-graphs.log) covered 11,988,768 connected graphs of orders 8 through 10. A separate automated reviewer tested [orders 2–7](verification/independent/ledger-and-chain.log), [orders 8–10](verification/independent/small-graphs.log) and [all relevant caps at orders 8–10](verification/independent/all-caps.log); see the independent report for exact scopes. These are diagnostics, not dependencies of Lean or evidence of novelty. One tested stronger simplification, a local balance conjecture, has explicit failures; it is not used. [Draft metadata](verification/twogap-metadata.log) was checked against v0.4.schema.json (SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce), arxiv-codes.json (3b339cf140a914c50bab39b1c44df2437ce3984bd09bb2150fcb0edd60eda776) and msc.json (b4de69f1f562da01e0f4580cecc0ab36098f5297bb7cdd669c8ec3b0d3606060). The [registry index screen](verification/twogap-palomar.log), revision 2642, and [literature notes](SOURCES.md) are bounded checks, not proof of novelty.

See [offline commands and module map](README.md).
