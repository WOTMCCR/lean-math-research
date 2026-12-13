# Verification receipt · 13 December 2026 UTC

**The formal proofs passed the local checks documented here. The protected end-to-end Comparator did not pass on this host. Nothing was submitted, pushed, emailed, registered or opened as a PR.** These checks do not establish priority, human authorship or external acceptance.

## Inputs and rebuilds

* The private mathematical core is 67e1bf690f9709bbcd928f5be4d0e8b76f55da8d. The 67 Lean files, scripts, toolchain, Lake definition, lockfile and comparator.json have [not changed](verification/spectrum-consistency.log). The independent alternative proof is retained as plain text outside this module set.
* Lean 4.35.0-rc2 (11acb17ec6b07a8f9e9173e6845197929540936b), Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. The [Lake build](verification/spectrum-lake-build.log) started with empty project output and a separate pinned dependency cache. All nine dependency heads agreed. Build successful (1,366 jobs including reused dependencies); explicit axiom audit exited zero by 10:12:11 UTC.
* [Alignment](verification/spectrum-alignment.log): the five mathematical definitions from Formal Conjectures agree with three pinned upstream files. Four numerical predicates or functions and five theorem headers agree between Challenge and the proof. The five intended statement holes appear only in Challenge, not in definitions or proof sources. Solution does not import Challenge.
* [First fresh build](verification/spectrum-replay-full.log): warnings fatal outside Challenge; all 67 modules rebuilt, 52 explicit axiom sets exactly propext, Classical.choice and Quot.sound. Transitive leanchecker --fresh Solution exit 0 at 10:21:57 UTC.
* [Independent automated review](verification/review-final.md), SHA-256 b2826bf1b2223b9378f357e372a738a8ab6b8928f55ab346ac452b5cac915aca, comparing [semantics](verification/semantics.log) and recording a second strict empty-project [rebuild](verification/independent-rebuild.log), the same 52 [axiom sets](verification/axiom-records.log) and a complete second fresh kernel replay from 10:14:37 to 10:22:37 UTC. Neither run is a wholesale rebuild of Mathlib from source. All 20 entries of the independent manifest were verified before packaging. The original rebuild log SHA-256 is 53b40c8f1c9617efe53b3b31bee01339134fb6b5958870e7250a43e45499e4f7; the packaged log removes only the absolute directory prefix from the note filename on line 75 (packaged SHA-256 b9f98bc85bb5be2e7ab2ab26da8ff31764ea95e3995792d1cd0d5f1b554df8fe). The original manifest and raw log stay in the private parent research repository.

## Comparator boundaries

The first exports and the clean rebuild were compared byte by byte and agreed.

| Export | Bytes | SHA-256 |
|---|---:|---|
| Challenge.ndjson | 24,881,030 | 2d4ce53b7b9b7fc80c3e46bb8daeec6ea2548650abfa385716830c4ee8c5f3e3 |
| Solution.ndjson | 71,483,836 | 3aaf850454d5c76b371e278504c86d96359e007f000bcb5c94bcffb0268716d7 |

1. [Static comparison](verification/spectrum-comparator-core.log): Lake.Check.compareAt and Lake.Check.checkAxioms from the pinned Linux library exited zero on these exports. This checks the named theorem targets, referenced statement definitions and permitted dependencies. It does not constitute the protected command.
2. [Negative controls](verification/spectrum-controls.log): changing a minimum order, changing a transitive degree condition while preserving theorem text, or denying classical choice each produced the expected rejection.
3. **Direct kernel checks passed:** Lean default, con-ron (10,151 declarations in verified mode) and NanoDa each exited zero on the identical solution export by 10:24:04 UTC. Commands and results are at the end of [the replay record](verification/spectrum-replay-full.log).
4. **Protected checks blocked:** [source mode](verification/spectrum-source-comparator.log) failed resolving dependencies because bubblewrap could not create /root on the read-only filesystem. The unmodified protected export-mode workflow attempted to launch the three kernels; bubblewrap could not create a NETLINK_ROUTE socket, and the command returned 1 at 10:24:10 UTC. Its rejection messages describe failed isolated launches, not a proof rejected by executing kernels. No sandbox protections were weakened. The protected workflow still needs a compatible host before any authorized submission.

## Supplementary checks

* [Original diagnostics](CHECKS.md) and the independently implemented [small](verification/small-audit.log), [order-ten](verification/graph10-audit.log) and [large](verification/large-audit.log) diagnostics confirm the stated scope. The independent reviewer tested 11,989,762 connected graphs of orders 3–10 up to isomorphism and 210 optimized maximum-size witnesses spanning every order 11–71. Inputs and sampling conventions are in the [report](verification/review-final.md); large catalogues are not included. An independently compiled [short proof of UHD 299](verification/Alternate299.lean.txt) also has [only the three standard axioms](verification/alternate-299.log). None of these supplements is imported by the main solution.
* [Metadata](verification/spectrum-metadata.log): v0.4 JSON schema and subject taxonomies, licence, five claims, package name, revision and modules passed. Reference files and SHA-256s: v0.4.schema.json 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce; arxiv-codes.json 3b339cf140a914c50bab39b1c44df2437ce3984bd09bb2150fcb0edd60eda776; msc.json b4de69f1f562da01e0f4580cecc0ab36098f5297bb7cdd669c8ec3b0d3606060. [Palomar screen, revision 2629](verification/spectrum-registry.log) and [literature review](SOURCES.md) are scope-limited, not novelty certificates.

Generated exports, binaries, dependency caches and large data files are omitted. See [reproduction commands](README.md).
