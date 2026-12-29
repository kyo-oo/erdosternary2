#!/usr/bin/env python3
"""M4 inventory of ker07-snapshot Lean files. Run: python3 -I inventory.py <clone> <outdir>"""
import sys, os, re, hashlib, json, collections

clone = sys.argv[1]
out = sys.argv[2]
root = os.path.join(clone, "ker07-snapshot")

TOK = re.compile(r"\b(def|theorem|lemma|axiom|sorry|native_decide)\b")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|noncomputable\s+section)\s+)*(theorem|lemma|def|axiom|abbrev|structure|inductive|instance)\s+([^\s:(\[{]+)")
NAME = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s:(\[{]+)")
DEFNAME = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|axiom)\s+([^\s:(\[{]+)")

rows = []
for dp, dn, fn in os.walk(root):
    for f in sorted(fn):
        if not f.endswith(".lean"):
            continue
        p = os.path.join(dp, f)
        rel = os.path.relpath(p, clone)
        with open(p, "rb") as fh:
            b = fh.read()
        md5 = hashlib.md5(b).hexdigest()
        txt = b.decode("utf-8", errors="replace")
        lines = txt.split("\n")
        if lines and lines[-1] == "":
            nlines = len(lines) - 1
        else:
            nlines = len(lines)
        toks = collections.Counter(TOK.findall(txt))
        decls = collections.Counter()
        theorems = []
        defs = []
        for ln in lines:
            m = DECL.match(ln)
            if m:
                decls[m.group(1)] += 1
            m = NAME.match(ln)
            if m:
                theorems.append(m.group(1))
            m = DEFNAME.match(ln)
            if m:
                defs.append(m.group(1))
        rows.append({
            "path": rel, "lines": nlines, "bytes": len(b), "md5": md5,
            "def": toks["def"], "theorem": toks["theorem"], "lemma": toks["lemma"],
            "axiom": toks["axiom"], "sorry": toks["sorry"], "native_decide": toks["native_decide"],
            "decl_theorem": decls["theorem"], "decl_lemma": decls["lemma"], "decl_def": decls["def"],
            "decl_axiom": decls["axiom"],
            "theorem_names": theorems, "def_names": defs,
        })

# groups by md5
bymd5 = collections.defaultdict(list)
for r in rows:
    bymd5[r["md5"]].append(r["path"])
# groups by theorem-name set (frozenset)
byset = collections.defaultdict(list)
for r in rows:
    byset[frozenset(r["theorem_names"])].append(r["path"])

# name -> files
name2files = collections.defaultdict(set)
for r in rows:
    for n in r["theorem_names"]:
        name2files[n].add(r["path"])

# priority order
def prio(r):
    p = r["path"]
    b = os.path.basename(p)
    d = os.path.dirname(p)
    if p == "ker07-snapshot/Solution.lean": return (0, 0, p)
    if p == "ker07-snapshot/Challenge.lean": return (0, 1, p)
    if p == "ker07-snapshot/ErdosTernary2.lean": return (0, 2, p)
    if p == "ker07-snapshot/GSTTactic.lean": return (0, 3, p)
    if d == "ker07-snapshot/workbench": return (1, -len(r["theorem_names"]), p)
    return (2, -len(r["theorem_names"]), p)

ordered = sorted(rows, key=prio)
seen = set()
distinct = []
dup_of = {}
seen_md5 = {}
for r in ordered:
    if r["md5"] in seen_md5:
        dup_of[r["path"]] = ("byte-identical", seen_md5[r["md5"]])
        continue
    new = set(r["theorem_names"]) - seen
    if not new and r["theorem_names"]:
        dup_of[r["path"]] = ("theorem-set-contained", None)
    else:
        distinct.append((r["path"], sorted(new)))
    seen |= set(r["theorem_names"])
    seen_md5[r["md5"]] = r["path"]

summary = {
    "n_files": len(rows),
    "total_lines": sum(r["lines"] for r in rows),
    "md5_groups": len(bymd5),
    "md5_groups_multi": sum(1 for k, v in bymd5.items() if len(v) > 1),
    "tset_groups": len(byset),
    "tset_groups_multi": sum(1 for k, v in byset.items() if len(v) > 1),
    "distinct_count": len(distinct),
    "distinct_paths": [d[0] for d in distinct],
    "dup_of": dup_of,
    "totals": {k: sum(r[k] for r in rows) for k in ["def", "theorem", "lemma", "axiom", "sorry", "native_decide", "decl_theorem", "decl_lemma", "decl_def", "decl_axiom"]},
    "distinct_totals": {k: sum(next(r for r in rows if r["path"] == d[0])[k] for d in distinct) for k in ["def", "theorem", "lemma", "axiom", "sorry", "native_decide", "lines"]},
    "all_theorem_names": len(name2files),
}
with open(os.path.join(out, "inventory.json"), "w") as fh:
    json.dump({"rows": rows, "summary": summary, "bymd5": {k: v for k, v in bymd5.items()},
               "byset": {"|".join(sorted(k)): v for k, v in byset.items()},
               "name2files": {k: sorted(v) for k, v in name2files.items()}}, fh, indent=1)

with open(os.path.join(out, "inventory.tsv"), "w") as fh:
    fh.write("path\tlines\tbytes\tmd5\tdef\ttheorem\tlemma\taxiom\tsorry\tnative_decide\tdtheorem\tdlemma\tndef\tu_names\n")
    for r in ordered:
        u = sum(1 for n in r["theorem_names"] if len(name2files[n]) == 1)
        fh.write("\t".join(str(x) for x in [r["path"], r["lines"], r["bytes"], r["md5"], r["def"], r["theorem"], r["lemma"], r["axiom"], r["sorry"], r["native_decide"], r["decl_theorem"], r["decl_lemma"], r["decl_def"], u]) + "\n")

with open(os.path.join(out, "distinct.txt"), "w") as fh:
    for p, new in distinct:
        fh.write(f"{p}\tnew_names={len(new)}\n")
        for n in new:
            fh.write(f"\t{n}\n")

with open(os.path.join(out, "duplicates.txt"), "w") as fh:
    for k, v in dup_of.items():
        fh.write(f"{k}\t{v[0]}\t{v[1]}\n")

with open(os.path.join(out, "md5groups.txt"), "w") as fh:
    for k, v in sorted(bymd5.items(), key=lambda kv: -len(kv[1])):
        fh.write(f"{k}\t{len(v)}\n")
        for p in v:
            fh.write(f"\t{p}\n")

for k, v in summary.items():
    if k in ("dup_of",):
        print(k, len(v), collections.Counter(x[0] for x in v.values()))
    elif isinstance(v, dict):
        print(k, v)
    elif isinstance(v, list):
        print(k, len(v))
    else:
        print(k, v)
