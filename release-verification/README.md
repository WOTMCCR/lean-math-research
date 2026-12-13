# 公布版复核说明 / Public verification addendum

The research results are unchanged. This revision supplements the original seven proof bundles rather than silently altering them. The initial recording and its ZIP are kept byte-for-byte. In those historical files, statements such as “not submitted” or “kept privately” describe the original recording, not this public release.

## What was checked

| Result | Proof anchor | Additional check |
| --- | --- | --- |
| Euler brick E | [ConjectureE and Sharp](../snapshot/sources/EulerBrick-Conjecture-E-Lean436), Lean 4.36.0 | Verified all 252 Git blob identities for the pinned Matveev source and archived its actual [statement](matveev/Statement.lean). The original project checked the universal result; the new [source audit](matveev/source-audit.log) checks dependency identity. A separate [arithmetic audit](matveev/euler-certificate-audit.log) rechecks all 665 fixed-base certificates (916 residue classes) and the pinned equation/statement correspondence; neither is a new Euler kernel replay. |
| WOW II #392f | [Exact negation](../snapshot/sources/WOWII-392f-31-Lean433/Graph392.lean), Lean 4.33.1 | Independently reconstructed the graph, rechecked all 512 local subsets and both witnesses. See the [executable check](graph/check_examples.py). The pinned #392f proof and [#392e wrapper](graph/Adjacent392e.lean) were compiled and replayed in a fresh Lean environment in this revision ([log](graph/replay.log)). |
| WOW II #402 | [Exact global maximum](../snapshot/sources/WOWII-402-Global-Lean433/Absolute402.lean), Lean 4.33.1 | Independently enumerated the 11-vertex example and rebuilt 32 modules, then replayed the exact extremal proof from an empty Lean environment ([log](graph/402-replay.log)). The reported universal extremal range is n ≥ 29. The 47-vertex comparison is 10 for the cited earlier construction versus the proved optimum 17, not a prior upper bound. |
| Eisenstein #13 | [Upstream bridge](../snapshot/sources/Eisenstein-Order-Lean433/Original.lean), Lean 4.33.1 | The claim is infinite order with respect to the stated origins on the two-face curve, not existence of a perfect A₃ box. |
| Polynomial #15 | [Answers](../snapshot/sources/TwoRoot-Fresh-Lean433/Answers.lean), Lean 4.33.1 | Regenerated the once-generated [TwoRoot.lean](polynomial/TwoRoot.lean) twice from the exact yachi commit and verified equality with the previously replayed source digest. It is now readable without running a generator. The six modules were also rebuilt and replayed for this release ([log](polynomial/replay.log)). The original archive records the full-import fresh replay of the same pinned proof. |
| Integer perfect cuboids | [Full readback](cuboid/FinalClaims.lean), Lean 4.33.1 | Added the original independent [43-module transitive replay record](cuboid/readback.log) and verified byte identity against its saved manifest. These are necessary conditions, not existence or nonexistence. |
| WOW II #418b / #434d / #434e | [Formal proof packages](../snapshot/sources/WOWII-434de-418b-Lean4331), Lean 4.33.1 | Prior arguments are credited; no new priority is claimed for the underlying statements. |

For #392f, in a minimum-degree-one graph every leaf is in X, so A is a subset of X. In this particular construction both sets are exactly the two leaves. Thus the same graph also disproves #392e as an immediate corollary. The [exact #392e statement comparison](graph/adjacent-statement.log) and fresh replay are included; this is not a new priority claim or a separate discovery. The [WOW II comments](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json) record Yuval Dobzinski's 28 November 2026 #392e submission. The [register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) marks it pending and gives no graph URL. The present release cannot establish whether that graph also refutes #392f. No priority claim is made for either problem.

Root acceptance checks:

    python3 snapshot/check.py
    python3 release-verification/graph/check_examples.py
    (cd release-verification && shasum -a 256 -c SHA256SUMS)

A negative control rejected a one-byte modification to the original #392f ZIP ([result](negative-test.log)). The finite checker is not a substitute for the kernel. For a full theorem replay use the pinned toolchain and commands in the [reproduction index](../snapshot/INDEX.md). The archived mathematical proofs are the same bytes that were compiled and replayed; this addendum does not depend on new hypotheses or new proofs.
