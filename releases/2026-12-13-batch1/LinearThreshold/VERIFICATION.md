# Verification record

**Private research only.** This package has exact Lean proofs, two fresh transitive Lean kernel replays, separate three-kernel checks of the same export, and an independent automated mathematical/source review. **The protected end-to-end Comparator did not pass in this environment.** No registry or upstream submission was made.

## Scope and reproducibility

* Audited proof revision: 3bc6f9c05b6fe4f52838be254cc23ab8e9c0a183, project LinearThreshold. Added documentation and receipts do not change Lean source, build configuration, checker scripts, dependency lock or comparator.json. Check [the audited hashes](verification/independent/source-sha256.txt) against files here.
* Lean 4.35.0-rc2 at 11acb17ec6b07a8f9e9173e6845197929540936b, Linux x86-64. Mathlib at 065356127b1dc0016f66b7283ce0ce2c4055aa55. [Separate Lake build](verification/threshold-lake-build.log) verifies the nine dependency source heads, then builds Challenge, Solution and Axioms with empty project outputs and a local dependency cache. It exited 0 on 13 December 2026 at 12:20:08 UTC.
* [Source alignment](verification/threshold-alignment.log) checks that all three declarations have byte-identical statement text. The Challenge alone has three theorem placeholders. There are no project-specific definitions in the statements. No placeholder, native decision oracle, unsafe declaration, custom axiom or Challenge import was found on the proof side.
* [Primary strict rebuild and replay](verification/threshold-replay-full.log): 19 modules, warnings fatal except in Challenge; 25 actual axiom lists, all subsets of propext, Classical.choice and Quot.sound. The three endpoints use just these three. Whole-import replay by leanchecker --fresh Solution exited 0 at 12:29:51 UTC. Fresh kernel replay is not the same as rebuilding Mathlib sources.
* [Independent automated report](verification/independent/review-final.md), SHA-256 a5cca247d6f3144bd0519e8981240753f44e8abf75a146e79d7b5057ed839602. The reviewer independently [matched the statements and axiom sets](verification/independent/semantics.log), [recreated the integer certificates](verification/independent/certificate-audit.log), and [rebuilt the 19 modules and replayed the whole import closure](verification/independent/rebuild.log) with exit 0 at 12:30:27 UTC. All 22 entries in the original independent manifest (SHA-256 f05b56ae6a3c101c2dced3cd2d287d561cf5dd133ef3689aef8e057ef702a6c7) were verified before packaging. Only a portable subset of these files is bundled; [its checksums](verification/independent/SHA256SUMS) are taken without modifying the files. The two large exports are reproducible, not bundled.

## Comparator and direct checks

Independent and primary exports agree exactly.

| Export | Bytes | SHA-256 |
|---|---:|---|
| Challenge.ndjson | 15,375,006 | 0063dce572fa3925595b1523d46e133f34b28922ea2c6de24477db361ff563d9 |
| Solution.ndjson | 35,949,862 | 18bdefbe0aa31e4e5d45ba6220a6bb73bd2c5f869244a944710460fbb786a406 |

1. [Static checks](verification/threshold-static.log) passed for the exported target types and permitted proof dependencies, using Lake.Check.compareAt and Lake.Check.checkAxioms in the pinned Linux library. The [independent static check](verification/independent/static-comparator-core.log) also passed.
2. Four [negative controls](verification/threshold-controls.log) separately changed the 33-uniform numerical bound, relaxed the pairwise intersection requirement, changed the range start from 33 to 32, or disallowed classical choice. All four were rejected for the intended reason.
3. **Direct kernels:** Lean default, con-ron in verified mode with one job (7,078 declarations accepted), and NanoDa all exited 0 on the same solution export by 12:30:49 UTC. See [commands and results](verification/threshold-replay-full.log). The independent direct receipts are [Lean](verification/independent/direct-lean-export.log), [con-ron](verification/independent/direct-con-ron.log), and [NanoDa](verification/independent/direct-nanoda.log).
4. **Protected path blocked:** the [source-mode attempt](verification/threshold-source-comparator.log) stopped at dependency resolution when bubblewrap could not create /root on a read-only filesystem. The [export-mode attempt](verification/threshold-replay-full.log) exited 1 at 12:30:52 UTC; bubblewrap was denied a NETLINK_ROUTE socket before isolated checkers could run. The [independent command](verification/independent/official-export-comparator.log) encountered the same restriction. The command's rejection text refers to failed isolated launches. No sandbox was weakened. A compatible protected host and the owner's authorization are still needed before any public submission.

An earlier internal build had a resource failure in con-ron, not a successful check. The current proof splits large closed arithmetic expressions and uses explicit rewrites, without changing the theorem statements. See [revision comparison](verification/independent/revision-alignment.log). All pass statuses above concern only the revised exact proof.

## Supplementary evidence

The [arithmetic script](scripts/parameters.py) and its [output](verification/threshold-parameters.log) are independent of Lean. [Draft metadata](verification/threshold-metadata.log) was checked against v0.4.schema.json (SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce), arxiv-codes.json (3b339cf140a914c50bab39b1c44df2437ce3984bd09bb2150fcb0edd60eda776) and msc.json (b4de69f1f562da01e0f4580cecc0ab36098f5297bb7cdd669c8ec3b0d3606060). The [registry index screen](verification/threshold-registry.log), revision 2638, and [literature notes](SOURCES.md) are bounded checks, not proof of novelty.

See [offline commands and module map](README.md).
