#!/usr/bin/env python3
"""Adds source locations to site/data/claims.json, writes site/data/meta.json and
writes site/data/bundle.js for the website.

Run after `lake exe report`, which writes claims.json from the Lean ledger.

bundle.js sets `window.ZTL = {claims, findings, meta, lean}` so the pages load
their data with a plain script tag (no server needed, works from file://).
`lean` maps each curated finding to a few verbatim lines of its Lean statement.
"""
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPO = "https://github.com/promptitative/zero-to-lean"

CHAPTERS = {
    0: "Preface: Zero to One",
    1: "The Challenge of the Future",
    2: "Party Like It's 1999",
    3: "All Happy Companies Are Different",
    4: "The Ideology of Competition",
    5: "Last Mover Advantage",
    6: "You Are Not a Lottery Ticket",
    7: "Follow the Money",
    8: "Secrets",
    9: "Foundations",
    10: "The Mechanics of Mafia",
    11: "If You Build It, Will They Come?",
    12: "Man and Machine",
    13: "Seeing Green",
    14: "The Founder's Paradox",
    15: "Conclusion: Stagnation or Singularity?",
    16: "Cross-chapter checks",
}

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
RECORD_START = re.compile(r'^\s*\{ id := "')


def top_level_args(expr: str) -> list[str]:
    """Split a Lean application's arguments at top-level spaces."""
    pairs = {"(": ")", "⟨": "⟩", "[": "]", "{": "}"}
    closers = set(pairs.values())
    args, depth, cur = [], 0, ""
    for ch in expr:
        if ch in pairs:
            depth += 1
        elif ch in closers:
            depth -= 1
        if ch.isspace() and depth == 0:
            if cur:
                args.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        args.append(cur)
    return args


def def_block(lines: list[str], name: str) -> list[str]:
    pat = re.compile(r"^(?:noncomputable )?(?:def|abbrev) " + re.escape(name) + r"\b")
    for k, line in enumerate(lines):
        if pat.match(line):
            block = [line]
            for nxt in lines[k + 1:k + 4]:
                if not nxt.strip() or not nxt[0].isspace():
                    break
                block.append(nxt)
            return block
    return []


def theorem_signature(lines: list[str], name: str) -> list[str]:
    pat = re.compile(r"^(?:theorem|lemma) " + re.escape(name) + r"\b")
    for k, line in enumerate(lines):
        if pat.match(line):
            sig = []
            for nxt in lines[k:k + 4]:
                if " :=" in nxt or nxt.rstrip().endswith(":="):
                    head = nxt.split(" :=")[0].rstrip()
                    if head.strip():
                        sig.append(head)
                    return sig
                sig.append(nxt.rstrip())
            return sig
    return []


def lean_snippet(claim: dict) -> list[str]:
    """A few verbatim lines: the claim as read, and the theorems about it."""
    lines = (ROOT / claim["file"]).read_text().split("\n")
    start = claim["line"] - 1
    record = [lines[start]]
    for nxt in lines[start + 1:start + 40]:
        if RECORD_START.match(nxt):
            break
        record.append(nxt)
    text = "\n".join(record)
    prop = re.search(r"prop := (.*?),\s*\n\s*verdict :=", text, re.S)
    verdict = re.search(r"verdict := \.repaired (.*?),\s*\n\s*(?:flaw|note|minor) :=", text, re.S)
    if not prop or not verdict:
        return []
    prop_expr = " ".join(prop.group(1).split())
    args = top_level_args(" ".join(verdict.group(1).split()))
    out: list[str] = []
    names = [prop_expr.split()[0]] if IDENT.fullmatch(prop_expr.split()[0]) else IDENT.findall(prop_expr)
    for name in names:
        block = def_block(lines, name)
        if block and len(out) + len(block) <= 5:
            out += block
    theorems = []
    for arg in args[1:3]:
        head = arg.lstrip("(").split()[0] if arg.lstrip("(") else ""
        if IDENT.fullmatch(head):
            theorems += theorem_signature(lines, head)
    if out and theorems:
        return out + [""] + theorems
    # No named definition or theorem: show the ledger lines themselves.
    snippet = []
    for line in record:
        if line.strip().startswith(("prop :=", "verdict :=")) or (
                snippet and line.startswith(" " * 6) and not re.match(r"\s*\w+ :=", line)):
            snippet.append(line)
        elif snippet and re.match(r"\s*\w+ :=", line):
            break
    indent = min(len(l) - len(l.lstrip()) for l in snippet) if snippet else 0
    return [l[indent:].rstrip().rstrip(",") if i == len(snippet) - 1 else l[indent:].rstrip()
            for i, l in enumerate(snippet)]


def main() -> None:
    claims_path = ROOT / "site/data/claims.json"
    claims = json.loads(claims_path.read_text())
    files = sorted((ROOT / "ZeroToLean").glob("*.lean")) + [ROOT / "ZeroToLean.lean"]
    where = {}
    lines_total = 0
    theorems = 0
    for f in files:
        text = f.read_text().split("\n")
        lines_total += len(text)
        theorems += sum(1 for l in text if l.startswith(("theorem ", "lemma ")))
        for n, line in enumerate(text, 1):
            m = re.search(r'id := "([^"]+)"', line)
            if m:
                where[m.group(1)] = (str(f.relative_to(ROOT)), n)
    missing = [c["id"] for c in claims if c["id"] not in where]
    if missing:
        raise SystemExit(f"no source line for: {missing}")
    for c in claims:
        c["file"], c["line"] = where[c["id"]]
    claims_path.write_text(json.dumps(claims, ensure_ascii=False, indent=0) + "\n")
    flawed = [c for c in claims if c["flaw"]]
    meta = {
        "repo": REPO,
        "claims": len(claims),
        "theorems": theorems,
        "lines": lines_total,
        "flaws": len(flawed),
        "minor": sum(1 for c in flawed if c["minor"]),
        "major": sum(1 for c in flawed if not c["minor"]),
        "verdicts": {v: sum(1 for c in claims if c["verdict"] == v)
                     for v in ["proved", "witnessed", "computed", "repaired", "refuted", "premise"]},
        "chapters": CHAPTERS,
        "lean": "4.36.0",
    }
    (ROOT / "site/data/meta.json").write_text(json.dumps(meta, indent=2) + "\n")

    findings = json.loads((ROOT / "site/data/findings.json").read_text())
    by_id = {c["id"]: c for c in claims}
    unknown = [f["id"] for f in findings if f["id"] not in by_id]
    if unknown:
        raise SystemExit(f"findings not in the ledger: {unknown}")
    lean = {}
    for f in findings:
        try:
            snippet = lean_snippet(by_id[f["id"]])
        except (OSError, ValueError, IndexError):
            snippet = []
        if snippet:
            lean[f["id"]] = "\n".join(snippet)
    bundle = {"claims": claims, "findings": findings, "meta": meta, "lean": lean}
    (ROOT / "site/data/bundle.js").write_text(
        "// Generated by tools/site_data.py from claims.json, findings.json and meta.json.\n"
        "window.ZTL = " + json.dumps(bundle, ensure_ascii=False, separators=(",", ":")) + ";\n")
    print(json.dumps({k: meta[k] for k in ["claims", "theorems", "lines", "flaws", "major", "minor"]}
                     | {"lean_snippets": len(lean)}))


if __name__ == "__main__":
    main()
