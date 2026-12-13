# Verification record

This package has exact Lean proofs, two fresh transitive Lean kernel replays, separate three-kernel checks of the same export, and an independent automated mathematical/source review. **The protected end-to-end Comparator did not pass in this environment.** No registry or upstream submission was made.

## Scope and reproducibility

* Audited proof revision: 42ffd5d3b53c687552125dd7e76dad63c440a3c0, project RefineGap. Added documentation and receipts do not change Lean source, build configuration, dependency lock or comparator.json. Check [the audited hashes](verification/independent/source-sha256.txt) against files here.
* Lean 4.35.0-rc2 at 11acb17ec6b07a8f9e9173e6845197929540936b, Linux x86-64. Mathlib at 065356127b1dc0016f66b7283ce0ce2c4055aa55. [Separate Lake build](verification/refinegap-lake-build.log) verifies the nine dependency source heads, then builds Challenge, Solution and Axioms with empty project outputs and a local dependency cache. It exited 0 on 13 December 2026 at 16:37:31 UTC.
* [Source alignment](verification/refinegap-align.log) checks that all six declarations have byte-identical statement text. The Challenge alone has six theorem placeholders. The four exact invariant definitions and one decision instance match the pinned upstream bodies on both sides. No placeholder, native decision oracle, unsafe declaration, custom axiom or Challenge import was found on the proof side.
* [Primary strict rebuild and replay](verification/refinegap-direct.log): 25 modules, warnings fatal except in Challenge; 94 actual axiom checks, all subsets of propext, Classical.choice and Quot.sound. The six endpoints use just these three. [Whole-import replay](verification/refinegap-fresh.log) by leanchecker --fresh Solution exited 0 at 16:57:11 UTC. Fresh kernel replay is not the same as rebuilding Mathlib sources.
* [Independent automated report](verification/independent/review-final.md), SHA-256 69ff10ab3867f495f1d29d5b5ce5431cb86cc66fdbf670f5d5392adf83c16819. The reviewer independently [matched the statements and axiom sets](verification/independent/semantics.log), [tested the optima and cell recursions](verification/independent/refine-audit.log), and [rebuilt the 25 modules and replayed the whole import closure](verification/independent/rebuild.log) with exit 0 at 17:09:45 UTC. All 31 entries in the original independent manifest (SHA-256 b799a29c55cb42fddfaa2b6c7449733c3174b129a312b9287d515ba8b6fbade2) were verified before packaging. Only a portable subset of these files is bundled; [its checksums](verification/independent/SHA256SUMS) are taken without modifying the files. The two large exports are reproducible, not bundled.

## Comparator and direct checks

Independent and primary exports agree byte-for-byte. The H modules reuse the formerly repaired incidence gadget. This release adds a different balanced encoding and an exact state-multiset theorem; no definition exceptions are configured. The independent checker also [examined 6,776 constants](verification/independent/closure-diff.log) in the shared statement closure.

| Export | Bytes | SHA-256 |
|---|---:|---|
| Challenge.ndjson | 28,231,887 | c508487ec5e76558d45e154f2f7d644cf8bc75f610536d0ece366558adbe1fdd |
| Solution.ndjson | 40,556,923 | f6bd3ebeecbe47988b407c1ddaa3d3a0d003371a88fb54f3361118a33cf530c3 |

1. [Static checks](verification/refinegap-static.log) passed for the exported target types and permitted proof dependencies, using Lake.Check.compareAt and Lake.Check.checkAxioms in the pinned Linux library. The [independent static check](verification/independent/static-comparator-core.log) also passed.
2. Seven [negative controls](verification/refinegap-controls.log) separately changed the threshold, interval endpoint, exchanged pair rule, round index in the message recursion, 2-domination predicate, annihilation predicate, or whitelist for classical choice. All seven were rejected for the intended reason.
3. **Direct kernels:** Lean default, con-ron in verified mode with one job (8,093 declarations accepted), and NanoDa all exited 0 on the same solution export. See [commands and results](verification/refinegap-direct.log). The independent direct receipts are [Lean](verification/independent/direct-lean-export.log), [con-ron](verification/independent/direct-con-ron.log), and [NanoDa](verification/independent/direct-nanoda.log).
4. **Protected path blocked:** the [source-mode attempt](verification/refinegap-source-comparator.log) stopped at dependency resolution when bubblewrap could not create /root on a read-only filesystem. The [export-mode attempt](verification/refinegap-direct.log) exited 1; bubblewrap was denied a NETLINK_ROUTE socket before isolated checkers could run. The [independent command](verification/independent/official-export-comparator.log) encountered the same restriction. The command's rejection text refers to failed isolated launches. No sandbox was weakened. A compatible protected host and the owner's authorization are still needed before any public submission.

## Supplementary evidence

* [Encoder checks](verification/refinegap-transform.log) cover 74 unpadded inputs at one threshold per order from two to four, all 40 padded inputs at orders one through three including all admissible thresholds, and interval families for t=0,1,2,3,8,16,32. These are graph-generation checks, not the universal proof.
* The independent [finite diagnostic](verification/independent/refine-audit.log) computes 32 clique-encoding output optima and 16 interval output optima using a separate solver. It also checks 160 joint refinement rounds, 126 other finite-state updates, 136 tree count comparisons and eight same-order padded profiles. Run `python3 verification/independent/refine-audit.py` with the bundled helper. None of these tests enters Lean.
* [Draft metadata](verification/refinegap-metadata.log) was checked against v0.4.schema.json (SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce), arxiv-codes.json (3b339cf140a914c50bab39b1c44df2437ce3984bd09bb2150fcb0edd60eda776) and msc.json (b4de69f1f562da01e0f4580cecc0ab36098f5297bb7cdd669c8ec3b0d3606060). The [registry index screen](verification/refinegap-palomar.log), revision 2642, and [literature notes](SOURCES.md) are bounded checks, not proof of novelty.

See [offline commands and module map](README.md).
