# Verification receipt · 2026-12-13 UTC

**What passed.** The four theorems were compiled and replayed in Lean 4.35.0-rc2. A separate automated reviewer also rebuilt and replayed the proof. The statement correspondence, permitted axioms, standalone external checks and metadata have direct local evidence below. **What did not pass.** The host blocked the sandboxed kernel launches, so the official end-to-end Comparator command exited 1. No remote check, public submission, registration or priority certification took place.

## Frozen mathematical sources

* Initial direct-proof revision: 0f4af490654ccdb6f78274dbc2ecfda37b74d4d3 in the private research history.
* Final proof revision: 21ec96a41ecd2cacf792d39d49f05d2133cb9499. The only Lean difference removed an unused simplifier argument in CoverPairs, line 55. No statement, target list or dependency changed. The reviewer compared the public compiled modules byte for byte.
* Lean release commit: 11acb17ec6b07a8f9e9173e6845197929540936b. Nine dependency revisions are locked in lake-manifest.json. The exact source hashes used in the final proof build appear at the start of [the full replay log](verification/298-replay-full.log).
* [Source audit](verification/298-align.log): the namespace, hypotheses, full conclusion and source definitions agree with the four hash-checked upstream files. There is no assumed solution from the upstream corpus.

## Separate checks, not a single status flag

1. [Lake build](verification/298-lake-build.log): standalone tree in an isolated temporary directory, with independently copied dependencies at the nine exact revisions. No prebuilt objects from this project. The command **lake --no-cache build Challenge Solution Axioms** succeeded (1,313 jobs, including reused dependencies), followed by an explicit rerun of Axioms. The only expected placeholders belong to Challenge.
2. [Clean build, axiom audits, kernel replay and checker commands](verification/298-replay-full.log): rebuilt all 14 modules into an empty output directory, warnings fatal on the proof path. All 16 axiom prints list exactly propext, Classical.choice and Quot.sound. **leanchecker -v --fresh Solution** replayed the full imported environment and exited zero at 08:06:06 UTC.
3. The same Solution export was checked directly by Lean's default kernel, con-ron (7,626 declarations, verified mode) and NanoDa with hard failure for unpermitted axioms. All three exited zero. These direct runs check the proof object; they do not replace the protected workflow.
4. **Lake Comparator, export mode:** the standard command advanced through statement comparison and the axiom check to kernel launch. Host isolation then rejected bubblewrap's NETLINK_ROUTE request before the protected kernels ran. Status 1 is not recorded as success. [Two negative controls](verification/298-controls.log) rejected a deliberately altered challenge statement and a deliberately insufficient permission list before kernel launch. No altered challenge is included here.
5. **Lake Comparator, source mode:** the separate [source-mode attempt](verification/298-source-comparator.log) was stopped by the host's read-only root in the dependency-resolution sandbox. No sandbox protection was removed. Before any submission, run the normal protected preflight on a supported host.
6. [Metadata](verification/298-metadata.log): schema v0.4, official classification tables, declaration set, permitted axioms, licence and root dependency checks. The metadata remains a private draft; refresh author approval and prior-art screening before any publication.

## Hashes of regenerated exports

| Export | Bytes | SHA-256 |
|---|---:|---|
| Challenge.ndjson | 24,596,298 | 09162cb7161ff5aeefa83c5354a0d9554ca2f6ce04812a55c20396b519da6487 |
| Solution.ndjson | 37,088,092 | 587469e355213d3f9387f4ef41409671d998b83a22cf12523e601d78fc410b35 |

The export files are reproducible and omitted from this source package. The local replay script generates them in a new directory; raw bytes can differ with other builds.

## Independent review

[Final automated review](verification/review-final.md), [semantic comparison](verification/semantics.log), [dependency overlay](verification/dependency-overlay.log), [project replay](verification/project-replay.log), [full transitive replay](verification/strict-options-replay.log), [bounded registry search](verification/palomar-search.log). Independent review applies to the identified proof core, not later package formatting or official preflight. The absolute local checker path in the bundled independent log has been replaced with a portable path variable; the original receipt SHA-256 is 6f640f07464cc59493676d80fc9c5f41fd122fce9b96a7c8c1acf1cfb31b4e3e. It records exit zero at 08:06:18 UTC. This is not human peer review.

The earlier reviewer correctly noted that the audited core then lacked standalone metadata. This draft includes the checked formalization.yaml and the Apache-2.0 LICENSE at its own project root, without any unrelated repository modules.
