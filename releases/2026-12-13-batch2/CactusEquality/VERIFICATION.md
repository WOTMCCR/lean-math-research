# Verification receipt · 13 December 2026 UTC

**Local mathematical checks passed. The protected end-to-end Comparator did not pass on this host. No public push, preflight, registration, email or PR occurred.** A kernel verdict concerns the written formal statements; it does not establish historical novelty or acceptance by a research community.

## Exact mathematical sources

* Private proofreading pin: 4e0400fafc9688740d1c1f19909f6cf11426d41e. All submitted-looking metadata remains a draft. The later documentation and receipts do not change any of the 37 Lean files, the comparator configuration, the toolchain or the dependency pins.
* Lean 4.35.0-rc2, release commit 11acb17ec6b07a8f9e9173e6845197929540936b; Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. All nine package heads were individually checked in the [standalone Lake build](verification/cactus-lake-build.log).
* [Alignment](verification/cactus-align.log): five pinned graph definitions checked against three whole-file hashes, all local predicate source fragments checked, and five theorem headers identical in Challenge and Solution. Only Challenge has the five intentional theorem holes. There is no definition hole.
* [Initial agent review of the frozen mathematical core](verification/review-final.md), [semantic receipt](verification/semantics.log), [independent rebuild and fresh kernel replay](verification/independent-rebuild.log). The independent report notes some later files were not part of its initial snapshot. This private package has its own licence, checked metadata and separate verification below.

## Rebuild, proof and independent replay

1. A fresh project output tree with the exact isolated dependencies passed the Lake build (1,336 jobs counting reused dependencies). The axiom inspection was explicitly rerun. No project module artifact was supplied beforehand.
2. [Complete direct rebuild and replay log](verification/cactus-replay-full.log): all 37 modules were compiled in another initially empty project object directory; warnings were fatal except for Challenge. All 23 printed axiom sets were exactly propext, Classical.choice and Quot.sound. The full transitive kernel replay of Solution completed with exit zero at 08:57:51 UTC. The same log contains exact input hashes and subsequent checker commands.
3. An independent automated reviewer rebuilt all 37 modules, repeated all 23 axiom audits, evaluated the hypotheses and local certificate, and completed a full fresh transitive kernel replay from 08:49:59 to 08:59:36 UTC. [Finite diagnostic](verification/finite-structure-audit.log): 28,135 fixtures, including 6,734 cacti and 3,372 eligible block-graph cases. The [reproducible diagnostic script](verification/finite-structure-audit.py) is separate from the proofs.
4. [Schema and taxonomy](verification/cactus-metadata.log): v0.4 JSON schema, arXiv and MSC categories, licence, five claims, package name, manifest, permitted axioms and module list passed. [Literature ledger](SOURCES.md) and [registry screen](verification/cactus-registry.log) are scope-limited.

## Comparator and direct kernels

Identical exports from the empty-directory proof build and the independent static run were compared byte for byte:

| Export | Bytes | SHA-256 |
|---|---:|---|
| Challenge.ndjson | 25,112,944 | c720e46335dd3bcd791363861a8c588d0c14809fb7497c9696ab9ce0f03f45fe |
| Solution.ndjson | 52,806,108 | 72babb3be5eb9aa7a9df10c6f22277ec21cccde63b30c50aab8cf31653db9b2d |

* **Static comparison passed.** [Separate official-library check](verification/cactus-comparator-core.log): Lake.Check.compareAt and Lake.Check.checkAxioms each succeeded on these exports. The script loads the pinned toolchain's libLake_shared.so, not any edited checker. It uses the same theorem, primitive and axiom lists as Lake's verifyCompare routine. No named definition holes are allowed. This is direct library verification, not a protected build.
* **Negative controls passed.** [Controls](verification/cactus-controls.log): altering the minimum cactus order, changing only the transitive LeafCode definition at the selected-degree threshold, and dropping Classical.choice from the whitelist each caused the official Comparator to reject the modified input for the intended reason.
* **Three direct kernels passed.** The built-in checker, con-ron (9,075 declarations, verified mode) and NanoDa with hard failure on unpermitted axioms each exited zero on the same Solution export by 08:59:32 UTC. See the final portion of the complete replay log.
* **Protected command blocked.** The standard export-mode command then attempted isolated launches of all three checkers. Bubblewrap could not create a NETLINK_ROUTE socket. Its wrapper printed “kernel rejected” for each failed launch and exited 1 at 08:59:38. This is a host isolation failure; it is neither a protected success nor evidence of the proof object being rejected by a running kernel. The separate [source-mode run](verification/cactus-source-comparator.log) failed earlier at a read-only filesystem while resolving dependencies. No isolation setting was changed. Before any submission run the supported reusable workflow on a compatible host, with authorization.

Generated exports, toolchains and compiled artifacts are deliberately omitted. [Reproduction instructions](README.md) are in this directory. The comparison utility is a post-proof diagnostic and is not a Lean dependency.
