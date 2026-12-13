"""Offline contribution index, scaffold and format check. Never run a submitted project."""
import argparse
import hashlib
import json
import re
import sys
import unicodedata
from pathlib import Path
from urllib.parse import quote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
KINDS = ("proof", "counterexample", "extension", "partial", "formalization", "correction")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DRAFT = dict(problem="", source="", kind="", title="", theorem="", proof="Solution.lean",
             toolchain="", axioms=None, credit="", ai="", license="")
SECTIONS = {
    "Statement and scope": "State the proposition and hypotheses. Map them to Lean. What remains open?",
    "Proof and prior work": "Give the key argument, closest dated references and the precise difference.",
    "Replay and evidence": "Give exact commands, pins, actual axiom output and any failed or missing checks.",
}
PIN = re.compile(r"https://github\.com/[\w.-]+/[\w.-]+/blob/[a-f0-9]{40}/(?:[\w.-]+/)*[\w.-]+\.lean")
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_']*\.lean")
LIMIT = 512 * 1024


def require(ok, message):
    if not ok:
        raise ValueError(message)


def text(path):
    require(not path.is_symlink() and path.is_file(), "missing or non-regular file")
    require(path.stat().st_size <= LIMIT, "file exceeds 512 KiB")
    data = path.read_text(encoding="utf-8")
    require(data.strip() and "\0" not in data, "empty file or binary data")
    return data


def distinct(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def read_json(data):
    obj = json.loads(data, object_pairs_hook=distinct)
    require(isinstance(obj, dict), "expected a JSON object")
    return obj


def check_id(slug):
    require(re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug) and len(slug) <= 64,
            "use a short lowercase ID, e.g. wowii-392f-lower-bound")


def new(root, slug, project=None):
    check_id(slug)
    base = root / "contributions"
    require(base.is_dir() and not base.is_symlink(), "missing or unsafe contributions directory")
    folder = base / slug
    require(not folder.exists() and not folder.is_symlink(), f"{slug} already exists")
    draft = DRAFT.copy()
    if project:
        draft["toolchain"] = text(project / "lean-toolchain").strip()
        meta = project / "comparator.json"
        if meta.exists():
            names = read_json(text(meta)).get("theorem_names")
            require(isinstance(names, list) and names and isinstance(names[0], str),
                    "expected comparator.json theorem_names; omit --project to start blank")
            draft["theorem"] = names[0]
    folder.mkdir()
    (folder / "proof.json").write_text(json.dumps(draft, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    note = "".join(f"## {title}\n\nTODO: {hint}\n\n" for title, hint in SECTIONS.items())
    (folder / "README.md").write_text(note.rstrip() + "\n", encoding="utf-8")
    print(f"Created contributions/{slug}/. Check the target, fill both files, then add source or pin it.")
    print("No project files copied. Run: python3 tools/proof.py check")


def validate_record(record, note):
    require(record.keys() == DRAFT.keys(), "proof.json keys must match examples/wowii-298/proof.json")
    for field in DRAFT:
        if field == "axioms":
            continue
        value = record[field]
        require(isinstance(value, str) and value.strip() and len(value) <= 2048 and value.isprintable()
                and value == value.strip() and value.casefold() not in {"todo", "tbd", "..."},
                f"fill {field} with a single line of text")
    source = urlsplit(record["source"])
    require(source.scheme == "https" and source.hostname and not source.username
            and "@" not in source.netloc and not re.search(r"\s", record["source"]),
            "source must be a public HTTPS problem URL")
    require(record["kind"] in KINDS, "kind must be one of: " + ", ".join(KINDS))
    require(re.fullmatch(r"leanprover/lean4:v4\.\d+\.\d+(?:-rc\d+)?", record["toolchain"]),
            "pin toolchain, e.g. leanprover/lean4:v4.35.0-rc2")
    axioms = record["axioms"]
    require(isinstance(axioms, list) and all(isinstance(a, str) and a in AXIOMS for a in axioms)
            and len(set(axioms)) == len(axioms), "list the actual permitted axioms, e.g. [] for none")
    require("TODO:" not in note, "replace the README prompts")
    for title in SECTIONS:
        m = re.search(rf"^## {title}[ \t]*\n(.*?)(?=^## |\Z)", note, re.M | re.S)
        require(m and m[1].strip(), f"fill README section: {title}")
    target = re.escape(record["theorem"])
    require(re.search(r"#print axioms " + target + r"(?=[`\s]|$)", note),
            "include #print axioms <theorem> in README")
    output = ("depends on axioms: [" + ", ".join(axioms) + "]"
              if axioms else "does not depend on any axioms")
    require(f"'{record['theorem']}' {output}" in " ".join(note.split()),
            "include Lean's actual axiom output in README and match its order in proof.json")


def check_folder(folder):
    require(folder.is_dir() and not folder.is_symlink(), "expected a real directory")
    files = {}
    size = 0
    for path in sorted(folder.iterdir()):
        require(path.name in {"proof.json", "README.md", "LICENSE", "lean-toolchain",
                              "lakefile.toml", "lake-manifest.json"} or MODULE.fullmatch(path.name),
                "unexpected file; see CONTRIBUTING.md or use a pinned project")
        files[path.name] = text(path)
        size += path.stat().st_size
        require(size <= 2 * 1024**2, "entry exceeds 2 MiB; use a pinned project")
    require({"proof.json", "README.md"} <= files.keys(), "need proof.json and README.md")
    record = read_json(files["proof.json"])
    validate_record(record, files["README.md"])
    proof = record["proof"]
    if proof != "Solution.lean":
        require(PIN.fullmatch(proof) and not {".", ".."} & set(proof.split("/")),
                "proof must be Solution.lean or a GitHub blob URL pinned to a 40-digit commit")
        require(files.keys() <= {"proof.json", "README.md", "LICENSE"},
                "do not mix a pinned proof with local code")
        return record, proof
    require(proof in files, "add Solution.lean or set proof to a fixed GitHub source URL")
    require(files.get("lean-toolchain", "").strip() == record["toolchain"], "lean-toolchain missing or inconsistent")
    if "lakefile.toml" in files or "lake-manifest.json" in files:
        require("lakefile.toml" in files and "lake-manifest.json" in files, "include both Lake TOML and lockfile")
        packages = read_json(files["lake-manifest.json"]).get("packages")
        require(isinstance(packages, list) and all(
            isinstance(p, dict) and p.get("type") == "git" and isinstance(p.get("rev"), str)
            and re.fullmatch("[a-f0-9]{40}", p["rev"]) for p in packages),
            "lock all Lake dependencies at full Git revisions")
    audit = files[proof] + "\n" + files.get("Axioms.lean", "")
    require(re.search(r"^#print axioms " + re.escape(record["theorem"]) + r"\s*$", audit, re.M),
            "add #print axioms <theorem> to Solution.lean or Axioms.lean")
    for name, code in files.items():
        if name.endswith(".lean") and name != "Challenge.lean":
            require(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide)\b|\bimport\s+Challenge\b", code, re.M),
                    f"check placeholders, trust shortcuts or Challenge imports in {name}")
    return record, hashlib.sha256(files[proof].encode()).hexdigest()


def entries(root):
    base = root / "contributions"
    require(base.is_dir() and not base.is_symlink(), "missing or unsafe contributions directory")
    seen = {}
    for folder in sorted(base.iterdir()):
        if folder.name == "README.md":
            text(folder)
            continue
        check_id(folder.name)
        try:
            record, identity = check_folder(folder)
            require(not identity.lower().startswith("https://github.com/wotmccr/lean-math-research/blob/"),
                    "already in this repository; contribute a new result or a focused correction")
            key = identity, record["theorem"]
            require(key not in seen, f"same proof and target as {seen.get(key)}")
            seen[key] = folder.name
        except (ValueError, OSError, RecursionError) as error:
            raise ValueError(f"{folder.name}: {error}") from None
        yield {"path": f"contributions/{folder.name}", **record}


def release_notes(folder):
    ledger = folder / "proof-release.json"
    if not ledger.is_file():
        return {}
    manifest = read_json(text(ledger))
    require(manifest.get("schema") == 1 and isinstance(manifest.get("projects"), list),
            f"{folder.name}: expected proof-release.json schema 1")
    notes = {}
    for item in manifest["projects"]:
        name = item["project"]
        require(Path(name).name == name and name not in {"", ".", ".."} and name not in notes
                and (folder / name / "comparator.json").is_file(), "missing or duplicate release project")
        source = dict(role="problem", title=item.get("source_title") or name, url=item["source_url"],
                      authors=item.get("source_authors", []), ids=item.get("source_ids", []))
        related = [dict(ref, role="related") for ref in item.get("related", [])]
        notes[name] = dict(claim=item["claim"], scope=item["scope"], aliases=item.get("aliases", []),
                           sources=[source, *related])
    return notes


def base_catalog(root):
    legacy = read_json(text(root / "tools/legacy-sources.json"))
    for p in json.loads(text(root / "snapshot/PACKAGES.json")):
        name = p["name"].removesuffix(".zip")
        path = "snapshot/sources/" + name
        yield dict(path=path, problem=p["short"], title=text(root / path / "README.md").splitlines()[0].lstrip("# "),
                   theorems=p["main"].split(" / "), toolchain="leanprover/lean4:v" + p["v"], **legacy[name])
    for batch in sorted((root / "releases").iterdir()):
        if not batch.is_dir():
            continue
        notes = release_notes(batch)
        for meta in sorted(batch.glob("*/comparator.json")):
            project = meta.parent
            info = notes.get(project.name)
            if info is None and batch.name == "2026-12-13-batch1":
                info = legacy.get(project.name)
            require(info is not None, f"add {project.name} to {batch.name}/proof-release.json")
            yield dict(path=project.relative_to(root).as_posix(), problem=project.name,
                       title=text(project / "README.md").splitlines()[0].lstrip("# "),
                       theorems=read_json(text(meta))["theorem_names"],
                       toolchain=text(project / "lean-toolchain").strip(), **info)
    for row in entries(root):
        row["theorems"] = [row.pop("theorem")]
        source = dict(role="problem", title=row["problem"], url=row["source"])
        yield dict(row, claim=row["title"], scope=f"{row['kind']}: see the contributor's statement and scope.",
                   aliases=[], sources=[source])


def catalog(root):
    # Bind annotations to one package AND citation, without editing the archived release records.
    rows = {r["path"]: r for r in base_catalog(root)}
    for batch, groups in read_json(text(root / "tools/questions.json")).items():
        for group in groups:
            binding = group["source"]
            extra = {k: v for k, v in group.items() if k not in ("source", "projects")}
            for project in group["projects"]:
                row = rows.get(f"releases/{batch}/{project}")
                require(row is not None, f"unknown question project: {batch}/{project}")
                if isinstance(binding, dict):
                    row["sources"].append(dict(binding, role="problem"))
                key = binding["ids"][0] if isinstance(binding, dict) else binding
                refs = [ref for ref in row["sources"]
                        if ref["role"] == "problem" and key in ref.get("ids", [])]
                require(len(refs) == 1 and not refs[0].keys() & extra.keys(),
                        f"{project}: expected a unique unannotated source for {key}")
                seen = set()
                for part in extra.get("questions", [extra]):
                    pair = part.get("question"), part.get("clause")
                    require(pair not in seen and part.get("note") and part.get("relationship") in
                            {"criterion", "exact", "obstruction", "extension", "corollary"},
                            f"{project}: duplicate or incomplete question")
                    seen.add(pair)
                    require("theorem" not in part or part["theorem"] in row["theorems"],
                            f"{project}: unknown question theorem")
                ref = refs[0]
                ref.update(extra)
                ref["ids"] = [v for v in ref["ids"] if not v.startswith(("Problem ", "Problems "))]
    yield from rows.values()


def terms(*values):
    phrase = unicodedata.normalize("NFKD", " ".join(values).casefold())
    phrase = "".join(c for c in phrase if not unicodedata.combining(c))
    phrase = re.sub(r"https?://(?:(?:dx\.)?doi\.org/|arxiv\.org/(?:pdf|abs|html)/)|\b(?:doi|arxiv):", "", phrase)
    phrase = re.sub(r"\bwow\s*ii(?:\b|(?=\d))", "wowii ", phrase)
    phrase = re.sub(r"\b(hypergraph|graph)s\b", r"\1", phrase)
    phrase = re.sub(r"(\d{4}\.\d{4,5})(v\d+)\b", r"\1 \2", phrase)
    words = set(re.findall(r"[^\W_]+", phrase)) - {"of", "the", "and", "in", "for", "on"}
    # Keep whole identifiers as well: a different DOI with the same words is not a match.
    words.update(re.findall(r"\b\d{4}\.\d{4,5}\b", phrase))
    words.update(x.rstrip(".,;") for x in re.findall(r"\b10\.\d{4,9}/[\w./-]+", phrase))
    return words


def citation_terms(ref):
    return terms(ref["title"], ref["url"], *ref.get("ids", []), *ref.get("authors", []))


def numbered(rows, query):
    # Match a decimal question as a unit, never as separate digits or across papers.
    # An unknown reference returns [], not a fallback to a bag-of-words match.
    number = re.search(r"(?<![\w./])\d{1,3}\.\d{1,3}(?!\w|\.\w|/)", query)
    if not number or re.search(r"\b(?:theorem|lemma)\s*$", query[:number.start()], re.I):
        return None
    rest = query[:number.start()] + " " + query[number.end():]
    rest = re.sub(r"\b(\d{4}\.\d{4,5})(?:v\d+)?(?:\.pdf)?(?:#(?:page=|s)\d+)?\b", r"\1", rest, flags=re.I)
    words = terms(rest) - {"doi", "arxiv", "problem", "problems", "question", "questions", "et", "al", "clause"}
    general = {"general", "following", "after"}
    clause = "general" if words & general else None
    words -= general | {"sentence"}
    if "cacti" in words:
        words = words - {"cacti"} | {"cactus"}
    scope = words & {"cactus", "block"}
    matches = []
    for row in rows:
        for ref in row["sources"]:
            for part in ref.get("questions", []):
                if part["question"] != number[0] or part.get("clause") != clause:
                    continue
                citation = citation_terms(ref)
                if words - scope - {"graph"} <= citation and scope <= terms(part["note"]):
                    source = {k: v for k, v in ref.items() if k != "questions"}
                    matches.append(dict(row, match={**source, **part}))
    return matches


def search(root, query):
    rows = list(catalog(root))
    if not query.strip():
        return rows
    exact = numbered(rows, query)
    if exact is not None:
        return exact
    wanted = terms(query)
    if not wanted:
        return []
    hits = {"problem": [], "topic": [], "related": []}
    for row in rows:
        topic = terms(row["path"], row["title"], row["problem"], row["claim"], *row["aliases"],
                      *row["theorems"], row["toolchain"])
        candidates = {}
        if wanted <= topic:
            candidates["topic"] = {"role": "topic"}
        for source in row["sources"]:
            citation = citation_terms(source)
            # Never assemble a purported paper match across two different references.
            if wanted <= citation:
                candidates.setdefault(source["role"], source)
            elif wanted <= citation | topic:
                role = "related" if source["role"] == "related" else "topic"
                candidates.setdefault(role, {"role": role, "title": source["title"], "url": source["url"]})
        for role in hits:
            if role in candidates:
                hits[role].append(dict(row, match=candidates[role]))
                break
    return [row for group in hits.values() for row in group]


def relationships(ref):
    for part in ref.get("questions", [ref]):
        if "relationship" not in part:
            continue
        label = part.get("question", "")
        if part.get("clause") == "general":
            label = f"General question after {label}"
        if label:
            label += " · "
        target = f" → {part['theorem']}" if part.get("theorem") else ""
        yield f"{label}{part['relationship']}: {part['note']}{target}"


def markdown(value):
    return re.sub(r"([\\`*_\[\]<>|])", r"\\\1", " ".join(value.split()))


def render(rows):
    lines = ["# Lean proof catalog", "",
             "[Machine-readable records](proofs.json) · [Contribute](../CONTRIBUTING.md) · "
             "[Research leads](../contributions/README.md)", "",
             "Search this page by author, problem, DOI or theorem. **Problem** identifies a source question; "
             "**related** identifies background, not a duplicate. Check the exact statement and limits. "
             "Neither a match nor a miss establishes novelty.", "",
             "Run `python3 tools/proof.py find` with an author or paper ID and question number. "
             "`Yue 5.2` is about ordinary 2-domination, `Bujtás Jakovac 5.2` about total domination. `Yue 5.3` means "
             "cacti; use `Yue 5.3 general` for the following sentence. **Obstruction** does not "
             "mean classification. **Extension** is not another answer to the cited question.", "",
             "Links to results are relative to this checkout. A staged copy is not a public release or external registration.",
             "", "<!-- Generated by python3 tools/proof.py catalog. Do not edit by hand. -->"]
    for row in rows:
        path = quote(row["path"])
        lines += ["", f"## [{markdown(row['problem'])}](../{path}/)", "", markdown(row["claim"]), "",
                  "**Scope:** " + markdown(row["scope"]), ""]
        for ref in row["sources"]:
            for field in (ref.get("authors", []), ref.get("ids", []), row["aliases"]):
                require(isinstance(field, list) and all(isinstance(v, str) and v.strip() for v in field),
                        "authors, ids and aliases must be string arrays")
            require(all(isinstance(ref.get(k), str) and ref[k].strip() for k in ("title", "url")),
                    "each reference needs a title and URL")
            url = urlsplit(ref["url"])
            require(url.scheme == "https" and url.hostname and "@" not in url.netloc,
                    "expected public HTTPS reference")
            link = quote(ref["url"], safe=":/?#=&%+,-._~")
            detail = [*ref.get("authors", []), *ref.get("ids", [])]
            if url.hostname == "doi.org" and url.path.lstrip("/") not in detail:
                detail.append(url.path.lstrip("/"))
            suffix = " · " + markdown(" · ".join(detail)) if detail else ""
            lines.append(f"- **{ref['role'].capitalize()}:** [{markdown(ref['title'])}]({link}){suffix}")
            lines.extend(f"  - {markdown(label)}" for label in relationships(ref))
        lines += ["", "**Lean:** " + markdown(" · ".join(row["theorems"]))]
        if row["aliases"]:
            lines += ["", "**Keywords:** " + markdown(" · ".join(row["aliases"]))]
        if row.get("lead"):
            lines += ["", f"[Research lead](../{row['lead']})"]
    return "\n".join(lines) + "\n"


def generate(root, check=False):
    rows = list(catalog(root))
    data = dict(schema=1, notice="Checkout index only. Matches do not establish novelty, duplication or registration.",
                records=rows)
    outputs = {"README.md": render(rows),
               "proofs.json": json.dumps(data, ensure_ascii=False, indent=2) + "\n"}
    folder = root / "catalog"
    require(not folder.is_symlink(), "unsafe catalog directory")
    for name, data in outputs.items():
        file = folder / name
        require(not file.is_symlink(), "unsafe catalog output")
        if check:
            require(file.is_file() and file.read_bytes() == data.encode(),
                    f"catalog/{name} stale; run python3 tools/proof.py catalog")
        else:
            folder.mkdir(exist_ok=True)
            file.write_bytes(data.encode())
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    start = commands.add_parser("new", help="draft an entry without copying or running code")
    start.add_argument("id")
    start.add_argument("--project", type=Path, help="read lean-toolchain and first Comparator target")
    find = commands.add_parser("find", help="search archive, release and contribution metadata")
    find.add_argument("query", nargs="*")
    find.add_argument("--json", action="store_true")
    export = commands.add_parser("catalog", help="refresh the GitHub and JSON catalogs")
    export.add_argument("--check", action="store_true", help="fail if either generated file is stale")
    check = commands.add_parser("check", help="check structure only, not proof validity")
    check.add_argument("--incoming", type=Path, default=ROOT, help="candidate checkout (only contributions/ is read)")
    args = parser.parse_args()
    if args.command == "new":
        new(ROOT, args.id, args.project)
    elif args.command == "catalog":
        count = generate(ROOT, args.check)
        print(f"Catalog {'checked' if args.check else 'generated'}: {count} records")
    elif args.command == "find":
        results = search(ROOT, " ".join(args.query))
        if args.json:
            print(json.dumps(results, indent=2, ensure_ascii=False))
        elif not results:
            print("No local metadata match. This does not establish novelty.")
        else:
            for r in results:
                match = r.get("match")
                tag = f"[{match['role']}] " if match else ""
                print(f"{tag}{r['problem']}: {r['claim']}\n  Scope: {r['scope']}")
                if match and "url" in match:
                    for label in relationships(match):
                        print(f"  {label}")
                    print(f"  Matched: {match['title']} · {match['url']}")
                print(f"  {' / '.join(r['theorems'])}\n  {r['path']}/")
                if r.get("lead"):
                    print(f"  Research lead: {r['lead']}")
            if args.query:
                print("Search relevance only. Compare statements before inferring duplication.")
    else:
        check_folder(ROOT / "examples/wowii-298")
        count = sum(1 for _ in entries(args.incoming))
        print(f"Format OK: {count} contribution(s) plus reference example. No Lean, link, originality or statement checks.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as error:
        sys.exit(f"proof: {error}")
