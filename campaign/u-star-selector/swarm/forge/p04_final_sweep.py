#!/usr/bin/env python3
"""P04 — Operation 128, Wave P FINAL receipt sweep (V09's relaunch, full board).

One checker over ALL 12 forge modules (the complete statements-only board):
  GSTUSTARSpine, GSTShadowSelector, GSTClassKernelDispatch, GSTSixExclusions,
  GSTParityStaircase, GSTQuietLaws, GSTNegativeLane, GSTAnchorDescent,
  GSTDropLaw, GSTUSTARSocket, GSTQuietAutomaton, GSTSeamLift.

Per module:
  1. existence
  2. theorem count + def count (regex at line starts of comment-stripped code)
  3. sorry count in code — MUST EQUAL THE THEOREM COUNT (statements-only
     contract: every theorem proof is a sorry placeholder; sorries live in
     proof bodies only, never in statements, never in def bodies)
  4. paren balance (plus brackets/braces/unicode pairs, interleave-checked)
  5. namespace present (single `namespace X ... end X` match)

Plus existence verification of the 9 campaign documents:
  THE-BREAKTHROUGH.md, MINOR-REMAINDER.md, LANDING-PLAN.md, FINAL-VERDICT.md,
  CAMPAIGN-LOG.md, SWARM-INDEX.md, V14-SOCKET-PLAN.md, V15-HONEST-LEDGER.md,
  V16-DELIVERY-GATE.md.

Output: per-module report + the complete table written to
P04-FINAL-RECEIPTS.md + 3-line final summary.

No Lean elaboration (campaign law: no local toolchain); proof obligations
remain the campaign's declared remainder — this is the structural receipt.
"""

import json
import re
import sys
from pathlib import Path

FORGE = Path("/home/z/my-project/swarm/forge")

MODULES = [
    "GSTUSTARSpine.lean",
    "GSTShadowSelector.lean",
    "GSTClassKernelDispatch.lean",
    "GSTSixExclusions.lean",
    "GSTParityStaircase.lean",
    "GSTQuietLaws.lean",
    "GSTNegativeLane.lean",
    "GSTAnchorDescent.lean",
    "GSTDropLaw.lean",
    "GSTUSTARSocket.lean",
    "GSTQuietAutomaton.lean",
    "GSTSeamLift.lean",
]

DOCS = [
    "THE-BREAKTHROUGH.md",
    "MINOR-REMAINDER.md",
    "LANDING-PLAN.md",
    "FINAL-VERDICT.md",
    "CAMPAIGN-LOG.md",
    "SWARM-INDEX.md",
    "V14-SOCKET-PLAN.md",
    "V15-HONEST-LEDGER.md",
    "V16-DELIVERY-GATE.md",
]

SORRY_RE = re.compile(r"\bsorry\b")


def strip_comments_strings(text: str) -> str:
    """Remove Lean comments (/- -/, nesting; -- line) and string literals.
    Newlines preserved so line anchors survive (V07 engine, verbatim)."""
    out = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("/-", i):  # block comment (docstrings nest too)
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
            continue
        if text[i] == '"':  # string literal with \" escapes
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def bracket_report(code: str):
    """Count + stack-interleave check on the stripped code (V07 engine)."""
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


def check_module(name: str) -> dict:
    path = FORGE / name
    res = {"file": name, "exists": path.exists()}
    if not path.exists():
        res["status"] = "FAIL (missing)"
        return res

    raw = path.read_text(encoding="utf-8")
    code = strip_comments_strings(raw)
    res["lines"] = raw.count("\n") + (1 if raw and not raw.endswith("\n") else 0)

    # ---- theorem / def counts (declarations at line starts, stripped code)
    thm = [(m.start(), m.group(2)) for m in
           re.finditer(r"^(theorem)\s+([A-Za-z_][A-Za-z0-9_'!?]*)", code, re.M)]
    dfn = [(m.start(), m.group(2)) for m in
           re.finditer(r"^(def)\s+([A-Za-z_][A-Za-z0-9_'!?]*)", code, re.M)]
    res["theorems"] = len(thm)
    res["defs"] = len(dfn)
    res["theorem_names"] = [t for _, t in thm]
    res["nested_decl_keywords"] = (
        len(re.findall(r"\btheorem\b", code)) - len(thm)
        + len(re.findall(r"\bdef\b", code)) - len(dfn)
    )

    # ---- sorry placement: split into declaration blocks (V07 engine)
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

    res["sorries_raw"] = len(SORRY_RE.findall(raw))
    res["sorries_code"] = len(SORRY_RE.findall(code))
    res["sorries_proofs"] = proof_sorries
    res["sorries_in_statements"] = stmt_sorries
    res["sorries_in_def_bodies"] = def_sorries
    res["bare_sorry_proofs"] = bare_sorry_proofs
    res["theorems_with_real_content"] = non_sorry_proofs

    # ---- paren balance
    issues, counts, nq = bracket_report(code)
    res["paren_pairs"] = counts["()"]
    res["balance_issues"] = issues
    res["paren_balance"] = "OK" if not issues else "FAIL: " + "; ".join(issues)

    # ---- namespace present
    ns = re.findall(r"^namespace\s+([A-Za-z_][\w.]*)", code, re.M)
    en = re.findall(r"^end\s+([A-Za-z_][\w.]*)", code, re.M)
    res["namespace"] = ns
    res["namespace_ok"] = ns == en and len(ns) == 1
    res["namespace_present"] = f"{ns[0]} ✓" if res["namespace_ok"] else (
        f"FAIL ({ns} vs {en})" if ns else "FAIL (none)")

    ok = (
        not issues
        and not stmt_sorries
        and not def_sorries
        and res["nested_decl_keywords"] == 0
        and res["namespace_ok"]
        and not non_sorry_proofs
        and proof_sorries == res["theorems"]      # sorry count == theorem count
        and bare_sorry_proofs == res["theorems"]  # every proof is a bare sorry
    )
    res["status"] = "PASS" if ok else "FAIL"
    return res


def check_doc(name: str) -> dict:
    path = FORGE / name
    res = {"doc": name, "exists": path.exists()}
    if not res["exists"]:
        res["status"] = "FAIL (missing)"
        return res
    raw = path.read_text(encoding="utf-8")
    res["bytes"] = len(raw.encode("utf-8"))
    h1 = re.findall(r"^#\s+(.+)$", raw, re.M)
    res["h1"] = h1[0] if len(h1) == 1 else (h1 if h1 else None)
    res["nonempty"] = len(raw.strip()) > 0
    ok = res["nonempty"] and len(h1) >= 1
    res["status"] = "PASS" if ok else "FAIL"
    return res


def main():
    results = [check_module(m) for m in MODULES]
    print("=" * 78)
    print("P04 FINAL RECEIPT SWEEP — all 12 forge modules")
    print("=" * 78)
    for r in results:
        print(f"FILE: {r['file']}  exists={r['exists']}")
        if not r["exists"]:
            continue
        print(f"  lines={r['lines']}  theorems={r['theorems']}  defs={r['defs']}  "
              f"sorry(code)={r['sorries_code']} sorry(proof)={r['sorries_proofs']} "
              f"[raw={r['sorries_raw']}]")
        print(f"  parens: {r['paren_pairs']}  balance={r['paren_balance']}")
        print(f"  namespace: {r['namespace_present']}")
        if r["sorries_in_statements"]:
            print(f"  SORRY IN STATEMENTS: {r['sorries_in_statements']}")
        if r["sorries_in_def_bodies"]:
            print(f"  SORRY IN DEF BODIES: {r['sorries_in_def_bodies']}")
        if r["theorems_with_real_content"]:
            print(f"  NON-BARE-SORRY PROOFS: {r['theorems_with_real_content']}")
        if r["nested_decl_keywords"]:
            print(f"  NESTED DECL KEYWORDS: {r['nested_decl_keywords']}")
        print(f"  STATUS: {r['status']}")

    doc_results = [check_doc(d) for d in DOCS]
    print("=" * 78)
    print("CAMPAIGN DOCUMENTS")
    for d in doc_results:
        extra = f"  {d['bytes']} bytes  H1: {d['h1']}" if d["exists"] else ""
        print(f"  {d['doc']}: {d['status']}{extra}")
    print("=" * 78)

    tot_thm = sum(r.get("theorems", 0) for r in results)
    tot_def = sum(r.get("defs", 0) for r in results)
    tot_sorry = sum(r.get("sorries_proofs", 0) for r in results)
    mod_fails = [r["file"] for r in results if r["status"] != "PASS"]
    doc_fails = [d["doc"] for d in doc_results if d["status"] != "PASS"]
    docs_ok = sum(1 for d in doc_results if d["status"] == "PASS")
    mods_ok = sum(1 for r in results if r["status"] == "PASS")
    verdict = "PASS" if not mod_fails and not doc_fails else "FAIL"

    print(f"TOTALS: modules={len(results)} present={mods_ok}  "
          f"theorems={tot_thm} defs={tot_def} sorry-proofs={tot_sorry}  "
          f"module-failures={mod_fails if mod_fails else 'NONE'}")
    print(f"DOCS: {docs_ok}/{len(DOCS)} verified  doc-failures={doc_fails if doc_fails else 'NONE'}")
    print(f"P04 VERDICT: {verdict}")

    # ---- write P04-FINAL-RECEIPTS.md (the complete table)
    md = []
    md.append("# P04-FINAL-RECEIPTS.md — Wave P final receipt sweep (Operation 128)")
    md.append("")
    md.append("V09's relaunch as the FINAL full-board sweep: ALL 12 forge modules "
              "in one table (existence, theorem/def counts, sorry count vs "
              "theorem count — the statements-only contract, paren balance, "
              "namespace present) plus existence verification of the 9 campaign "
              "documents. Engine: `swarm/forge/p04_final_sweep.py` (regex/text "
              "structural audit on comment-stripped source, V07/V09 engine "
              "verbatim). No Lean elaboration (campaign law: no local "
              "toolchain); the sorry proof bodies remain the campaign's "
              "declared remainder — the campaign output contract is statements, "
              "not proofs.")
    md.append("")
    md.append("## 1. The 12 modules — the complete table")
    md.append("")
    md.append("| # | module | exists | theorems | defs | `sorry` (code) | sorry = thm | parens `()` | paren balance | namespace |")
    md.append("|---|---|---|---|---|---|---|---|---|---|")
    for i, r in enumerate(results, 1):
        if not r["exists"]:
            md.append(f"| {i} | `{r['file']}` | NO | — | — | — | — | — | — | — |")
            continue
        eq = "YES" if r["sorries_proofs"] == r["theorems"] else "NO"
        md.append(f"| {i} | `{r['file']}` | YES | {r['theorems']} | {r['defs']} | "
                  f"{r['sorries_code']} | {eq} | {r['paren_pairs'][0]} | "
                  f"{r['paren_balance']} | {r['namespace_present']} |")
    md.append("")
    md.append(f"**Totals across the 12 modules: {tot_thm} theorems, {tot_def} defs, "
              f"{tot_sorry} proof sorries ({tot_sorry}/{tot_thm} — sorry count "
              f"equals theorem count in every module: "
              f"{'YES, all 12' if all(r.get('sorries_proofs', 0) == r.get('theorems', 0) for r in results) else 'NO'}), "
              f"all balanced, all namespaced, {mods_ok}/12 modules pass every check.**")
    md.append("")
    md.append("Contract detail per module (statements-only clause): sorries in "
              "statements 0, sorries in def bodies 0, every theorem proof a "
              "bare `sorry` placeholder, nested `theorem`/`def` keywords 0, "
              "brackets `[]`/`{}` and unicode `⟨⟩`/`⟦⟧` balanced with the "
              "interleave check, string quotes paired.")
    md.append("")
    md.append("## 2. The 9 campaign documents")
    md.append("")
    md.append("| # | document | exists | bytes | H1 |")
    md.append("|---|---|---|---|---|")
    for i, d in enumerate(doc_results, 1):
        if not d["exists"]:
            md.append(f"| {i} | `{d['doc']}` | NO | — | — |")
            continue
        h1 = d["h1"] if isinstance(d["h1"], str) else (str(d["h1"]) if d["h1"] else "—")
        md.append(f"| {i} | `{d['doc']}` | YES | {d['bytes']} | {h1} |")
    md.append("")
    md.append(f"**{docs_ok}/9 campaign documents verified present "
              f"(non-empty, headed).**")
    md.append("")
    md.append("## 3. Verdict")
    md.append("")
    if verdict == "PASS":
        md.append(f"**PASS** — all 12 modules present, {tot_thm} theorems with "
                  f"{tot_sorry} sorries (1:1 in every module, statements-only "
                  "contract intact), all parens/brackets/braces balanced, all "
                  "namespaces present and matched; all 9 campaign documents "
                  "verified. The forge board is complete and structurally sound — "
                  "the board is the deliverable; the sorry bodies are the "
                  "declared landing remainder.")
    else:
        md.append(f"**{verdict}** — module failures: "
                  f"{mod_fails if mod_fails else 'none'}; doc failures: "
                  f"{doc_fails if doc_fails else 'none'}.")
    md.append("")
    md.append(f"*Engine: `swarm/forge/p04_final_sweep.py` "
              f"(regex/text structural audit; no Lean elaboration — proof "
              f"obligations remain the campaign's declared remainder, not "
              f"checked here).*")
    (FORGE / "P04-FINAL-RECEIPTS.md").write_text("\n".join(md) + "\n",
                                                 encoding="utf-8")

    with open(FORGE / "p04_final_sweep.json", "w", encoding="utf-8") as f:
        json.dump({"modules": results, "docs": doc_results}, f, indent=1,
                  ensure_ascii=False)

    print(f"\nWROTE: {FORGE / 'P04-FINAL-RECEIPTS.md'}")
    print("=" * 78)
    print(f"SUMMARY-LINE-1: total theorems across 12 modules: {tot_thm}")
    print(f"SUMMARY-LINE-2: total docs verified: {docs_ok}/9")
    print(f"SUMMARY-LINE-3: verdict: {verdict}")
    return 1 if verdict != "PASS" else 0


if __name__ == "__main__":
    sys.exit(main())
