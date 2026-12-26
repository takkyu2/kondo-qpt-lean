#!/usr/bin/env python3
"""Static source, metadata, graph, and SHA-256 manifest audit for kondo-qpt-lean."""

import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)

AX = ["propext", "Classical.choice", "Quot.sound"]
PERSON = dict(name="Kou Misaki", github="takkyu2", orcid="0009-0002-7439-7066")

PINNED = {
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "1b5b25eb0c04df14fa086430111ff421bfa7cdc0d3fc6ce930187fccc9762535",
    "lake-manifest.json": "8e5f922695bd53cf1e1caba35c8f6bc3afa0506046926354d0e56fec93dac6e2",
    "comparator.json": "b3aee68d3939ec9a4adc7ad739d449c502e261d4f3c465f27ed8c8d7c34b67ab",
    "Challenge.lean": "e1ef5df4d9baa52bbfcea6f893f9d3405ecc9a335f52ddb7ca16723e0932da4c",
    "Solution.lean": "55fe6c223a565790af9f6d42164315bf38b39eac794708c27f6654404a1bf387",
}

SUPPORT = list(map(Path, (
    ".github/workflows/palomar-preflight.yml",
    "CITATION.cff",
    "LICENSE",
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "formalization.yaml",
    "comparator.json",
    "scripts/check.py",
    "scripts/check.sh",
    "scripts/compare.sh",
    "scripts/deps.py",
    "scripts/honey_grid.py",
)))

CHECKS = [
    Path("Axioms.lean"),
    Path("scripts/Interface.lean"),
]

BAN = re.compile(
    r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
    r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|"
    r"partial\s+def|set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b"
)
COMPILED = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def strip_comments(text):
    out = []
    i = 0
    n = len(text)
    in_str = False
    while i < n:
        if in_str:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if text[i] == '"':
                in_str = False
            i += 1
            continue
        if text[i] == '"':
            in_str = True
            out.append(text[i])
            i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(" ")
            continue
        if text.startswith("--", i):
            end = text.find("\n", i)
            i = n if end == -1 else end
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def manifest(files):
    return "".join(
        f"{digest(p.read_bytes())}  {p.as_posix()}\n"
        for p in sorted(files, key=lambda p: p.as_posix())
    )


def load(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"Duplicate JSON key in {path}")
        return obj
    return json.loads(read(path), object_pairs_hook=unique)


def metadata():
    cfg = load("comparator.json")
    require(
        set(cfg) == {"challenge_module", "solution_module", "theorem_names", "definition_names", "permitted_axioms"}
        and cfg["challenge_module"] == "Challenge"
        and cfg["solution_module"] == "Solution"
        and cfg["permitted_axioms"] == AX
        and len(cfg["theorem_names"]) == 114
        and len(cfg["definition_names"]) == 173,
        "Unexpected comparator.json configuration",
    )
    targets = cfg["theorem_names"]
    meta = load("formalization.yaml")
    project = meta["project"]
    require(
        meta["version"] == "v0.4"
        and project["license"] == "Apache-2.0"
        and project["authors"] == [PERSON]
        and project["responsible_maintainers"] == [PERSON["name"]]
        and 0 < len(project["name"]) <= 300
        and 0 < len(project["description"]) <= 10000,
        "Unexpected project metadata",
    )
    digits = PERSON["orcid"].replace("-", "")
    v = 0
    for ch in digits[:-1]:
        v = 2 * (v + int(ch)) % 11
    require((v + int(digits[-1])) % 11 == 1, "Invalid ORCID check digit")
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    proof, *references = meta["sources"]
    require(
        proof["title"] == project["name"]
        and proof["authors"] == [PERSON]
        and proof["type"] == "original-proof"
        and proof["relationship"] == "other"
        and proof.get("note"),
        "Unexpected proof provenance",
    )
    require(
        len(references) >= 4
        and all(
            ref["relationship"] == "background"
            and ref["type"] == "paper"
            and ref["title"]
            and ref["location"]
            and ref["authors"]
            and all(isinstance(a, str) and a.strip() for a in ref["authors"])
            for ref in references
        ),
        "Unexpected background references",
    )
    methods = meta["automation"]["methods"]
    require(
        meta["classification"] == dict(
            arxiv=["math-ph", "cond-mat.str-el"],
            msc2020=["82B10", "82B20"],
        )
        and len(methods) == 1
        and methods[0].get("method") == "agent"
        and methods[0].get("framework") == "OpenAI Codex"
        and methods[0].get("tool_setup")
        and methods[0].get("prompting_notes")
        and meta["review"]["status"] == "self-assessed"
        and meta["fidelity"]["divergences"],
        "Unexpected classification, automation, or review metadata",
    )
    related = meta["related_formalizations"]
    require(
        isinstance(related, list)
        and len(related) >= 1
        and all(
            isinstance(item, dict)
            and isinstance(item.get("id"), str)
            and item["id"].startswith("https://")
            and isinstance(item.get("relationship"), str)
            and item["relationship"].strip()
            for item in related
        ),
        "Unexpected related_formalizations metadata",
    )
    status = meta["status"]
    require(
        meta["alignment"] == {"targets": targets}
        and status["sorry_count"] == status["sorry_in_definitions"] == 0
        and status["axioms"] == AX
        and len(status["main_results"]) == len(targets)
        and [r["declaration"] for r in status["main_results"]] == targets
        and all(
            Path(r["file"]).is_file()
            and r["sorry_count"] == 0
            and r["axioms"] == AX
            and r["comparator_config"] == "comparator.json"
            and r["literature_dependencies"] == []
            for r in status["main_results"]
        ),
        "Result metadata does not match comparator.json",
    )
    cff = read("CITATION.cff")
    require(
        f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
        and 'affiliation: "Sakana AI"' in cff
        and 'repository-code: "https://github.com/takkyu2/kondo-qpt-lean"' in cff
        and "license: Apache-2.0" in cff
        and f'https://orcid.org/{PERSON["orcid"]}' in cff,
        "Citation metadata mismatch",
    )
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    for name, expected in PINNED.items():
        require(digest(Path(name).read_bytes()) == expected, f"Unexpected digest for {name}")
    return targets


def release_files():
    for folder, dirs, names in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git", "__pycache__"))
        for d in dirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(names):
            if name in (".git", ".DS_Store"):
                continue
            p = Path(folder, name)
            require(
                p.is_file() and not p.is_symlink() and p.suffix not in COMPILED,
                f"Unexpected file type at {p}",
            )
            require(
                not p.read_bytes().startswith(b"version https://git-lfs.github.com/spec/v1"),
                f"LFS pointer at {p}",
            )
            yield p


def check_graph(graph):
    parents = {}
    while len(parents) < len(graph):
        ready = [m for m, prev in graph.items() if m not in parents and prev <= parents.keys()]
        require(ready, "Import cycle or missing module in Solution graph")
        for m in ready:
            parents[m] = graph[m].union(*(parents[x] for x in graph[m]))
    require(parents["Solution"] == graph.keys() - {"Solution"}, "Unreachable proof module")


def audit():
    targets = metadata()
    release = set(release_files())
    total = sum(p.stat().st_size for p in release)
    lean = {p for p in release if p.suffix == ".lean"}
    require(total <= 500 * 2**20 and set(SUPPORT) <= release, "Check release files and size cap")
    extra = release - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), f"Unexpected files outside docs: {extra}")
    require(
        all(Path(n).stat().st_size <= 2**20 for n in ["lakefile.toml", "comparator.json", "LICENSE"])
        and Path("formalization.yaml").stat().st_size <= 256 * 1024,
        "Configuration or license file exceeds Palomar size cap",
    )
    require(not Path("lakefile.lean").exists(), "Expected only lakefile.toml")
    challenge = Path("Challenge.lean")
    proof = {Path("Solution.lean"), *Path("Kondo").glob("*.lean")}
    require(lean == proof | {challenge, *CHECKS} and len(proof) == 1786, "Unexpected Lean inventory")
    ch_text = read(challenge)
    require(
        len(ch_text.splitlines()) <= 1000 and challenge.stat().st_size <= 100 * 1024,
        "Challenge.lean exceeds hard Palomar size cap",
    )
    short_names = [t.split(".")[-1] for t in targets]
    ch_clean = strip_comments(ch_text)
    sorry_blocks = [
        m.group(1)
        for m in re.finditer(r"^theorem (\w+)[^\n]*(?:\n(?!theorem ).*)*", ch_clean, re.M)
        if re.search(r":= by sorry$", m.group(0), re.M)
    ]
    require(
        sorry_blocks == short_names and len(re.findall(r"\bsorry\b", ch_clean)) == len(targets),
        "Challenge theorem placeholder mismatch",
    )
    ax_names = set(re.findall(r"^#print axioms (\S+)$", read(CHECKS[0]), re.M))
    require(all(t in ax_names for t in targets), "Axioms.lean does not cover all 114 targets")
    graph = {}
    for p in sorted(lean):
        code = read(p)
        require(code.startswith("module\n") and len(code.splitlines()) <= 10000, f"Header or lines: {p}")
        if p == Path("scripts/Interface.lean"):
            continue
        scan = re.sub(r":= by sorry$", ":= by", ch_clean, flags=re.M) if p == challenge else strip_comments(code)
        if p == Path("Axioms.lean"):
            scan = re.sub(r"^#print axioms [^\n]+$", "", scan, flags=re.M)
        hit = BAN.search(scan)
        require(not hit, f"Prohibited token in {p}: {hit and hit[0]}")
        if p in CHECKS:
            continue
        imports = re.findall(r"^(?:public )?import (.+)$", code, re.M)
        if p == challenge:
            require(imports == ["Mathlib"], "Challenge.lean must import only Mathlib")
            continue
        require(
            imports and all(re.fullmatch(r"Mathlib|Kondo\.\w+", n) for n in imports),
            f"Unapproved import in {p}: {imports}",
        )
        mod = ".".join(p.with_suffix("").parts)
        graph[mod] = {n for n in imports if n != "Mathlib"}
    check_graph(graph)
    print(
        f"Package: {len(release)} files, {total} bytes. Lean: {len(lean)} files, "
        f"maximum {max(len(read(p).splitlines()) for p in lean)} lines."
    )
    print(
        f"Challenge: {len(ch_text.splitlines())} lines, {challenge.stat().st_size} bytes. "
        f"{len(targets)} statement slots, none in proof files."
    )
    print(f"Solution: {len(graph)} modules, all reachable from Solution.")
    rows = manifest(lean | set(SUPPORT))
    print(f"Lean SHA256   {digest(manifest(lean).encode())}")
    print(f"Inputs SHA256 {digest(rows.encode())}", flush=True)
    return graph, rows


if __name__ == "__main__":
    if sys.argv[1:] == ["--write-manifest"]:
        _, rows = audit()
        Path("docs/verification/sources.sha256").write_text(rows, encoding="utf-8")
        print("Wrote docs/verification/sources.sha256.")
        raise SystemExit(0)
    if sys.argv[1:] == ["--manifest"]:
        _, rows = audit()
        require(
            rows.encode("utf-8") == Path("docs/verification/sources.sha256").read_bytes(),
            "Verification inputs differ from docs/verification/sources.sha256",
        )
        print("Manifest matches docs/verification/sources.sha256.")
        raise SystemExit(0)
    require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest | --write-manifest]")
    audit()
