# Verification receipt · 13 December 2026 UTC

**Local mathematical checks passed. The protected end-to-end Comparator did not pass on this host. Nothing was submitted, pushed, emailed, registered or opened as a PR.** Neither the Lean checks nor the accompanying searches establish priority or peer acceptance.

## Exact inputs and rebuilds

* The proof core is private commit 0cb3cd6cfe9046870ade3739f89ffe1d4af69702. Later documentation and receipts do not change any of its 50 Lean files, comparator.json, Lake file, toolchain or dependency manifest.
* Lean 4.35.0-rc2 (11acb17ec6b07a8f9e9173e6845197929540936b), Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. The [Lake build](verification/sharp-lake-build.log) used an empty project output and a separate pinned package cache. All nine dependency heads were checked. Build successful (1,349 jobs including reused dependencies); explicit axiom audit exited zero by 09:23:02.
* [Alignment](verification/sharp-alignment.log): five Formal Conjectures definition bodies compared to three pinned upstream files, identical local predicates in both worlds and five identical theorem headers. Only Challenge.lean contains the five intentional theorem holes. The proof does not import it. No definition hole was used.
* [Fresh rebuild and kernel log](verification/sharp-replay-full.log): all 50 modules in another initially empty project-object directory, warnings fatal outside Challenge; all 33 axiom sets exactly propext, Classical.choice and Quot.sound. The full transitive leanchecker --fresh Solution exited 0 at 09:30:59. The same log gives the export and kernel commands below.
* [Independent agent review](verification/review-final.md), SHA-256 568234967df61a4f6eb84533fac6e3bdd4223d19533d6a83a07ce9890b00c85c, with [semantics](verification/semantics.log), [publication-source evidence](verification/publication-source.log) and [rebuild log](verification/independent-rebuild.log), SHA-256 bc777c428189e2dd4e8a689e8db46b6aef16aa6b645c33bd4369ea3d6cf68041. A separate reviewer rebuilt the exact 50 sources, checked the same 33 axiom sets and completed a second whole-Solution fresh kernel replay from 09:24:08 to 09:32:25. The two clean replays reuse locked library artifacts; they are not wholesale rebuilds of Mathlib from scratch.

## Checker boundaries

The earlier and full-rebuild exports were compared byte for byte and agree.

| Export | Bytes | SHA-256 |
|---|---:|---|
| Challenge.ndjson | 24,655,534 | b3261971b9efb64e0ead4e02b0899691f9d295e3b740565603d2d46c6fadae80 |
| Solution.ndjson | 58,226,121 | cc1affdc92a75ec7d8bad5ce9197280038bf1f658f412bf70404c68fe04ad374 |

1. **Static checks passed.** The [pinned Lake library](verification/sharp-comparator-core.log) ran Lake.Check.compareAt (theorems and transitive constants) and Lake.Check.checkAxioms (dependency whitelist) on those exports. The utility uses libLake_shared.so without changing any checker. It is not an isolated end-to-end run.
2. **Negative controls passed.** The [three deliberate corruptions](verification/sharp-controls.log) changed the minimum order in the classification, changed the path-length residue only inside PureOneTheta, and removed Classical.choice from the permission list. All three were rejected for the expected reasons.
3. **Three direct kernels passed.** The default Lean checker, con-ron (8,996 declarations in verified mode) and NanoDa each exited zero on the same Solution.ndjson by 09:32:53. See the final portion of the full log.
4. **Protected command blocked.** Standard export-mode Lake Comparator attempted to launch all three checkers. Bubblewrap could not create a NETLINK_ROUTE socket. The wrapper printed rejection messages after failed launches and exited 1 at 09:33:00; this is neither a protected pass nor a proof rejected by running kernels. [Source mode](verification/sharp-source-comparator.log) had failed at dependency resolution on the read-only filesystem. No protection was disabled. A supported isolated workflow remains necessary on a compatible host before any authorized submission.

## Auxiliary checks, not substitutes for the proof

* [Independent finite audit](verification/adversarial-finite-audit.log) and [script](verification/adversarial-finite-audit.py): 302,263 connected fixtures, 16,699 quasi-trees, 165 arm triples and targeted edge/attachment perturbations. See [input hashes](verification/graph6-inputs.sha256).
* [Structural recognizer](checks/recognize.cpp) versus exact numerical optimization: [13,882,499 connected inputs](verification/sharp-recognizer.log), all labeled cases of orders 2–7 and McKay's representatives of orders 8–10, with 800 positive inputs, not 800 distinct isomorphism types. See [tests](CHECKS.md). The C++ implementation and runtime analysis are not Lean-verified.
* [Metadata](verification/sharp-metadata.log): v0.4 JSON schema and subject taxonomies, licence, five claims, package name, revision and modules passed. Reference files and SHA-256s: v0.4.schema.json 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce; arxiv-codes.json 3b339cf140a914c50bab39b1c44df2437ce3984bd09bb2150fcb0edd60eda776; msc.json b4de69f1f562da01e0f4580cecc0ab36098f5297bb7cdd669c8ec3b0d3606060. [Palomar screen, revision 2625](verification/sharp-registry.log) and [literature review](SOURCES.md) are scope-limited, not novelty certificates.

Generated exports, binaries and caches are omitted. See the [reproduction commands](README.md).
