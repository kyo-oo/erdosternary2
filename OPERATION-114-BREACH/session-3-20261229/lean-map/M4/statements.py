#!/usr/bin/env python3
"""Statement-level comparison: for each (file, theorem) hash the normalized statement text.
Run: python3 -I statements.py <clone> <outdir>"""
import sys, os, re, json, hashlib, collections

clone, out = sys.argv[1], sys.argv[2]
root = os.path.join(clone, "ker07-snapshot")
NAME = re.compile(r"^(\s*)(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s:(\[{]+)")
DEF = re.compile(r"^(\s*)(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|axiom)\s+([^\s:(\[{]+)")

def strip_comments(txt):
    # remove block comments and line comments (naive but deterministic)
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    txt = re.sub(r"--[^\n]*", "", txt)
    return txt

files = {}
for dp, dn, fn in os.walk(root):
    for f in sorted(fn):
        if f.endswith(".lean"):
            p = os.path.join(dp, f)
            files[os.path.relpath(p, clone)] = open(p, "rb").read().decode("utf-8", "replace")

stmts = {}  # path -> {name: statement}
kinds = {}
for path, raw in files.items():
    txt = strip_comments(raw)
    lines = txt.split("\n")
    res = {}
    for i, ln in enumerate(lines):
        m = NAME.match(ln)
        if m:
            kind, name = "thm", m.group(2)
        else:
            m = DEF.match(ln)
            if m:
                kind, name = "def", m.group(2)
            else:
                continue
        # collect until ':=' at the end of the collected text (first occurrence)
        buf = ln.strip()
        j = i
        while ":=" not in buf and j + 1 < len(lines) and j - i < 400:
            j += 1
            buf += " " + lines[j].strip()
        st = buf.split(":=", 1)[0]
        st = re.sub(r"\s+", " ", st).strip()
        res[(kind, name)] = st
    stmts[path] = res

# per-name distinct statements
name_stmts = collections.defaultdict(lambda: collections.defaultdict(list))
for path, res in stmts.items():
    for k, st in res.items():
        name_stmts[k][hashlib.md5(st.encode()).hexdigest()[:10]].append((path, st))

variants = {k: v for k, v in name_stmts.items() if len(v) > 1}
json.dump({"n_names": len(name_stmts), "n_variant_names": len(variants),
           "variants": {f"{k[0]}:{k[1]}": {h: {"n": len(v), "files": [x[0] for x in v][:6], "stmts": sorted(set(x[1] for x in v))} for h, v in vd.items()} for k, vd in variants.items()}},
          open(os.path.join(out, "statement_variants.json"), "w"), indent=1)

# representative per theorem-set group: choose first; then count per-file #statements differing from representative's statement for the same name
groups = collections.defaultdict(list)
for path, res in stmts.items():
    thms = frozenset(n for (k, n) in res if k == "thm")
    groups[thms].append(path)
report = []
for thms, paths in groups.items():
    rep = sorted(paths)[0]
    repres = stmts[rep]
    for p in sorted(paths):
        diff = [n for (k, n), st in stmts[p].items() if (k, n) in repres and repres[(k, n)] != st]
        missing = [n for (k, n) in repres if (k, n) not in stmts[p]]
        extra = [n for (k, n) in stmts[p] if (k, n) not in repres]
        if p != rep or True:
            report.append((len(paths), rep, p, len(diff), len(missing), len(extra)))
with open(os.path.join(out, "group_diffs.tsv"), "w") as fh:
    fh.write("group_size\trepresentative\tpath\tn_stmt_diff_vs_rep\tn_missing_vs_rep\tn_extra_vs_rep\n")
    for r in report:
        fh.write("\t".join(str(x) for x in r) + "\n")
print("names", len(name_stmts), "variant names", len(variants))
print("groups", len(groups), "files", len(files))
print("files with any stmt diff vs representative:", sum(1 for r in report if r[3] or r[4]))
print("files with extra names vs representative:", sum(1 for r in report if r[5]))
