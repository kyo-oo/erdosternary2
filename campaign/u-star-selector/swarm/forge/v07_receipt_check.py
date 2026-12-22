#!/usr/bin/env python3
"""V07 — Operation 128, Wave V receipt checker, batch 1.

Checks the 5 forge files (GSTUSTARSpine, GSTClassKernelDispatch, GSTSixExclusions,
GSTParityStaircase, GSTDropLaw):
  1. existence
  2. structural parse: balanced parens/brackets/braces/quotes (comments & string
     literals stripped first — Lean block comments nest, /-- docstrings too)
  3. theorem/def counts (regex on line starts of stripped code)
  4. `sorry` count and PLACEMENT: sorry is legal ONLY in proof bodies (after
     `:= by`), never in a statement (before `:= by`) and never in a def body.
  5. contract check: "STATEMENTS ONLY" — every theorem proof body is a bare
     `sorry` placeholder; no def body contains sorry.
  6. namespace/end balance.

Output: per-file report + JSON blob for the receipts table.
"""

import json
import re
import sys
from pathlib import Path

FORGE = Path("/home/z/my-project/swarm/forge")
FILES = [
    "GSTUSTARSpine.lean",
    "GSTClassKernelDispatch.lean",
    "GSTSixExclusions.lean",
    "GSTParityStaircase.lean",
    "GSTDropLaw.lean",
]

SORRY_RE = re.compile(r"\bsorry\b")


def strip_comments_strings(text: str) -> str:
    """Remove Lean comments (/- -/, nesting; -- line) and string literals.
    Newlines are preserved so line anchors survive."""
    out = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("/-", i):  # block comment (docstrings /-! //-- nest too)
            depth, i = 1, i + 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if text.startswith("--", i):  # line comment
            while i < n and text[i] != "\n":
                i += 1
            continue  # the \n itself is emitted next round
        if text[i] == '"':  # string literal with \" escapes
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1  # closing quote
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def bracket_report(code: str):
    """Count + stack-interleave check on the stripped code."""
    pairs = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⟦": "⟧"}
    closers = {v: k for k, v in pairs.items()}
    issues, stack = [], []
    for ch in code:
        if ch in pairs:
            stack.append(ch)
        elif ch in closers:
            if not stack or stack[-1] != closers[ch]:
                issues.append(f"interleave mismatch: '{ch}' at depth {len(stack)}")
                if stack:
                    stack.pop()
            else:
                stack.pop()
    if stack:
        issues.append(f"unclosed: {''.join(stack)[:20]}")
    q = code.count('"')
    if q % 2:
        issues.append(f"unbalanced string quotes ({q} odd)")
    counts = {p + c: (code.count(p), code.count(c)) for p, c in pairs.items()}
    for p, c in pairs.items():
        if code.count(p) != code.count(c):
            issues.append(f"'{p}' {code.count(p)} vs '{c}' {code.count(c)}")
    return issues, counts, q


def line_of(text: str, idx: int) -> int:
    return text.count("\n", 0, idx) + 1


def check_file(name: str) -> dict:
    path = FORGE / name
    res = {
        "file": name,
        "exists": path.exists(),
    }
    if not path.exists():
        res["structural_status"] = "FAIL (missing)"
        return res

    raw = path.read_text(encoding="utf-8")
    code = strip_comments_strings(raw)
    lines = raw.count("\n") + (0 if raw.endswith("\n") or not raw else 1)
    res["lines"] = raw.count("\n") + (1 if raw and not raw.endswith("\n") else 0)

    # ---- theorem / def counts (declarations are at line starts in these files)
    thm = [(m.start(), m.group(2)) for m in
           re.finditer(r"^(theorem)\s+([A-Za-z_][A-Za-z0-9_'!?]*)", code, re.M)]
    dfn = [(m.start(), m.group(2)) for m in
           re.finditer(r"^(def)\s+([A-Za-z_][A-Za-z0-9_'!?]*)", code, re.M)]
    res["theorems"] = len(thm)
    res["defs"] = len(dfn)
    # sanity: any non-line-start keyword occurrences (nested decls)?
    res["nested_decl_keywords"] = (
        len(re.findall(r"\btheorem\b", code)) - len(thm)
        + len(re.findall(r"\bdef\b", code)) - len(dfn)
    )

    # ---- sorry placement: split into declaration blocks
    decls = sorted(thm + dfn, key=lambda t: t[0])
    stmt_sorries, def_sorries, proof_sorries = [], [], 0
    bare_sorry_proofs, non_sorry_proofs = 0, []
    decl_ends = [s for s, _ in decls] + [len(code)]
    for (start, dname), end in zip(decls, decl_ends[1:]):
        block = code[start:end]
        is_thm = (start, dname) in thm
        pm = re.search(r":=\s*by\b", block) if is_thm else re.search(r":=", block)
        if is_thm and not pm:
            non_sorry_proofs.append(f"{dname} (line {line_of(raw, start)}): no ':= by'")
            continue
        if is_thm:
            stmt, body = block[: pm.start()], block[pm.end():]
        elif pm:
            stmt, body = block[: pm.start()], block[pm.end():]
        else:
            # pattern-match def (`def f : T` + indented `| arm => v` lines):
            # no ':=' — the whole block is body, signature is the first line.
            sig_end = block.find("\n")
            stmt, body = block[: sig_end if sig_end != -1 else len(block)], \
                block[sig_end + 1:] if sig_end != -1 else ""
        ln = line_of(raw, start)
        if SORRY_RE.search(stmt):
            stmt_sorries.append(f"{dname} (line {ln})")
        body_sorries = len(SORRY_RE.findall(body))
        if is_thm:
            proof_sorries += body_sorries
            if body_sorries and SORRY_RE.search(re.sub(r"\bsorry\b", "", body)) is None:
                bare_sorry_proofs += 1
            else:
                non_sorry_proofs.append(f"{dname} (line {ln})")
        elif body_sorries:
            def_sorries.append(f"{dname} (line {ln})")

    res["sorries_total_raw"] = len(SORRY_RE.findall(raw))
    res["sorries_in_code"] = len(SORRY_RE.findall(code))
    res["sorries_in_proofs"] = proof_sorries
    res["sorries_in_statements"] = stmt_sorries
    res["sorries_in_def_bodies"] = def_sorries
    res["bare_sorry_proofs"] = bare_sorry_proofs
    res["theorems_with_real_content"] = non_sorry_proofs

    # ---- brackets / quotes
    issues, counts, nq = bracket_report(code)
    res["bracket_counts"] = counts
    res["string_quotes"] = nq
    res["balance_issues"] = issues

    # ---- namespace balance
    ns = re.findall(r"^namespace\s+([A-Za-z_][\w.]*)", code, re.M)
    en = re.findall(r"^end\s+([A-Za-z_][\w.]*)", code, re.M)
    res["namespace_ok"] = ns == en and len(ns) == 1
    res["namespace"] = ns

    ok = (
        not issues
        and not stmt_sorries
        and not def_sorries
        and res["nested_decl_keywords"] == 0
        and res["namespace_ok"]
        and not non_sorry_proofs
        and proof_sorries == res["theorems"]          # statements-only contract
        and bare_sorry_proofs == res["theorems"]      # every proof is a bare sorry
    )
    res["structural_status"] = "PASS" if ok else "FAIL"
    return res


def main():
    results = [check_file(f) for f in FILES]
    for r in results:
        print("=" * 78)
        print(f"FILE: {r['file']}  exists={r['exists']}")
        if not r["exists"]:
            continue
        print(f"  lines={r['lines']}  theorems={r['theorems']}  defs={r['defs']}  "
              f"sorries={r['sorries_in_proofs']} (proof) / {len(r['sorries_in_statements'])} (stmt) / "
              f"{len(r['sorries_in_def_bodies'])} (def-body)")
        print(f"  brackets: {r['bracket_counts']}  string-quotes={r['string_quotes']}  "
              f"namespace={r['namespace']} ns_ok={r['namespace_ok']}")
        if r["balance_issues"]:
            print(f"  BALANCE ISSUES: {r['balance_issues']}")
        if r["sorries_in_statements"]:
            print(f"  SORRY IN STATEMENTS: {r['sorries_in_statements']}")
        if r["sorries_in_def_bodies"]:
            print(f"  SORRY IN DEF BODIES: {r['sorries_in_def_bodies']}")
        if r["theorems_with_real_content"]:
            print(f"  NON-BARE-SORRY PROOFS: {r['theorems_with_real_content']}")
        if r["nested_decl_keywords"]:
            print(f"  NESTED DECL KEYWORDS: {r['nested_decl_keywords']}")
        print(f"  STATEMENTS-ONLY CONTRACT: bare-sorry proofs "
              f"{r['bare_sorry_proofs']}/{r['theorems']}")
        print(f"  STRUCTURAL STATUS: {r['structural_status']}")
    print("=" * 78)
    tot_thm = sum(r.get("theorems", 0) for r in results)
    tot_def = sum(r.get("defs", 0) for r in results)
    tot_sorry = sum(r.get("sorries_in_proofs", 0) for r in results)
    fails = [r["file"] for r in results if r["structural_status"] != "PASS"]
    print(f"TOTALS: theorems={tot_thm} defs={tot_def} sorry-proofs={tot_sorry} "
          f"failures={fails if fails else 'NONE'}")
    with open(FORGE / "v07_receipt_check.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=1, ensure_ascii=False)
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
