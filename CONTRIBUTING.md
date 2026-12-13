# Contribute a Lean 4 result

Bring **one checkable mathematical improvement** per pull request. We welcome human, AI-assisted and autonomous work with clear attribution. A useful partial theorem is enough. No invitation, format migration or registry account is required.

**Worth submitting:** a proof, counterexample, sharper bound, verified algorithm, nontrivial formalization of known work, or correction that changes the mathematical conclusion. A correction to existing text or a broken replay can instead be a small focused diff. Avoid bare links, routine exercises, renamed duplicates and search output without a checkable argument.

## 1. Find the gap

Start with [three concrete leads](contributions/README.md) or your own public problem. No clone needed to [browse by citation](catalog/README.md) or [read the JSON catalog](catalog/proofs.json). In a trusted checkout, Python 3.10+ needs no extra packages:

```sh
python3 tools/proof.py find Henning Yeo
python3 tools/proof.py find 10.1016/j.dam.2021.07.004 --json
python3 tools/proof.py find "sharp graphs"
python3 tools/proof.py find arXiv:1904.12141 Problem 5.2 --json
python3 tools/proof.py find Bujtás Jakovac 5.2
```

Search by author, DOI, arXiv ID, topic, problem number or theorem. `problem` matches a problem source, `topic` the local research, and `related` background only. For example, the DOI above is a **prior bound**, not the local proof for every k ≥ 33. A match does not decide duplication. Follow `path` to compare hypotheses and conclusions. Some archival `theorems` abbreviate namespaces.

**Question numbers belong to a paper.** The first 5.2 above is about ordinary 2-domination: four recognition obstructions, not a classification. The second asks about total domination on block graphs. Use `Yue 5.3` for the cactus criterion or `Yue 5.3 general` for the separate sentence after it. A bare `5.2` can list both papers. Use the citation alone for wider context.

For indexed questions inspect `match.question`, optional `match.clause`, `match.relationship` and `match.note`. A `criterion` is scoped to the stated class; an `obstruction` is not a classification. An `extension` is not a second answer. A `corollary` can prove a separate statement: `WOW II #299` points directly to `SharpSpectrum.wowii299`. These labels describe the mathematical relationship, not external acceptance.

Check [open PRs](https://github.com/WOTMCCR/lean-math-research/pulls), the original source, literature and [Palomar](https://palomar-registry.org/) separately. Cite the nearest result and what changes. A search miss is not evidence of priority.

## 2. Prepare one directory

```sh
python3 tools/proof.py new my-result
```

Or use `python3 tools/proof.py new my-result --project /path/to/project` to prefill `lean-toolchain` and the **first** `comparator.json` theorem if present. Select the actual target; nothing is copied, built or published. Replace `my-result` with a unique lowercase ID. Fill the two files under `contributions/my-result/`:

* [proof.json](examples/wowii-298/proof.json): problem ID and public HTTPS source, concise title, fully qualified theorem, proof location, exact toolchain and observed axioms. Set `kind` to `proof`, `counterexample`, `extension`, `partial`, `formalization` or `correction`. Credit named contributors and sources, describe AI/model and human roles (or no AI), and specify the applicable licenses. Preserve notices. Only include material you may publish.
* [README.md](examples/wowii-298/README.md): keep the three headings. Give the statement and alignment to the source, the key proof steps and comparison with prior work, then reproducible commands, dependency pins, actual results and limitations. Distinguish a changed hypothesis or special case from the full problem.

**Choose one proof location:**

| If you have… | Include… |
| --- | --- |
| A proof to keep here | `proof` = `Solution.lean`. Add that file, matching `lean-toolchain`, and any top-level Lean modules. Include `lakefile.toml` and `lake-manifest.json` with full Git revisions if using Lake. Put `#print axioms Your.Theorem` in `Solution.lean` or `Axioms.lean`. |
| An existing public project | `proof` = `https://github.com/OWNER/REPO/blob/FULL_COMMIT_SHA/path/Solution.lean` using the actual filename. Link the precise replay evidence and explain why it belongs here. No code copy needed. Keep the original project and credit intact. |

Both routes allow a `LICENSE` file. Keep entries flat and text-only (512 KiB per file, 2 MiB total); use a pinned project for larger trees or custom builds. No caches, scripts, private logs or secrets. A bare URL without the mathematics and evidence is not a contribution.

## 3. Replay before proposing

For **your own reviewed project**, start clean. For example, for a Lake project with the two named targets and a toolchain providing `leanchecker`:

```sh
lake build Solution Axioms
lake env lean Axioms.lean
lake env leanchecker -v --fresh Solution
```

Adapt the targets and state any prerequisites. Record `#print axioms Your.Theorem` and paste its actual output in the note, keeping the same axiom order in `proof.json`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed; use `[]` if none. No placeholders, custom axioms, native decision oracles or trust bypasses in proof dependencies. An optional `Challenge.lean` may have statement stubs; never import it into the proof. Report missing or failed fresh replays, independent reviews and Comparator checks as such.

```sh
python3 tools/proof.py check
```

This **offline format check** reads data only. It checks file types, metadata, axiom receipt consistency, exact repeats within the contribution list and obvious placeholder tokens (even in comments). It cannot prove theorems, verify URLs, inspect all imports or certify originality. The [worked example](examples/wowii-298) is a reference, not a new submission.

## 4. Send for review

With authorization, open one PR against [WOTMCCR/lean-math-research](https://github.com/WOTMCCR/lean-math-research/pulls) changing just your directory. No shared index edit. For example: `WOW II #392f: certify a smaller counterexample`. If a related PR exists, coordinate there rather than duplicating it.

Reviewers should compare source definitions and quantifiers, inspect licensing and prior work, then independently replay the exact revision. Lean, Lake and build scripts can execute code: inspect first and isolate untrusted builds from credentials and private files. Cite the contributor, original project, theorem and exact commit. Inclusion does not imply peer review, priority or [Palomar submission](https://palomar-registry.org/how-to-submit).

## Maintaining the index

Contributors change only their entry. After review, maintainers run `python3 tools/proof.py catalog`, then `python3 tools/proof.py catalog --check` and `python3 -B tools/test_proof.py`. Both rendered files come from the same records as `find`. They describe the checkout used to build them, not the status of any external registration.

The initial archives use the existing snapshot and Comparator metadata with [curated source notes](tools/legacy-sources.json). For later batches use `releases/<batch>/proof-release.json` (schema 1) containing `projects`. Each record supplies `project` (folder), `claim`, `scope` and `source_url`. Optional `source_title`, `source_ids`, `source_authors`, `aliases` and `related` enrich search. IDs, authors and aliases are string arrays. Each related citation has a title, HTTPS URL (`url`) and optional `ids` and `authors`. Keep related work separate from the original question. Do not hand-edit generated catalogs.

For numbered questions in fixed releases, [question annotations](tools/questions.json) bind a batch and project to one source ID or an additional citation. Use separate question numbers and label the scope. Annotations are optional for a new batch; never rewrite a release to change discovery metadata.
