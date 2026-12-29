#!/usr/bin/env python3
"""Compare theorem names inside ker07-snapshot with those outside it (root of the branch).
Run: python3 -I root_compare.py <clone> <outdir>"""
import sys, os, re, json, collections, hashlib

clone, out = sys.argv[1], sys.argv[2]
NAME = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s:(\[{]+)")
DEF = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|axiom)\s+([^\s:(\[{]+)")

def names(path):
    txt = open(path, "rb").read().decode("utf-8", "replace")
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    txt = re.sub(r"--[^\n]*", "", txt)
    th, df = [], []
    for ln in txt.split("\n"):
        m = NAME.match(ln)
        if m: th.append(m.group(1)); continue
        m = DEF.match(ln)
        if m: df.append(m.group(1))
    return th, df

snap, root = {}, {}
for dp, dn, fn in os.walk(clone):
    if "/.git" in dp or "/.lake" in dp: continue
    for f in sorted(fn):
        if not f.endswith(".lean"): continue
        p = os.path.join(dp, f)
        rel = os.path.relpath(p, clone)
        if rel.startswith("ker07-snapshot/"):
            snap[rel] = names(p)
        else:
            root[rel] = names(p)

snap_th = set(n for v in snap.values() for n in v[0])
root_th = set(n for v in root.values() for n in v[0])
snap_df = set(n for v in snap.values() for n in v[1])
root_df = set(n for v in root.values() for n in v[1])
only = sorted(snap_th - root_th)
both = snap_th & root_th
# where do snapshot-only names live (file -> count) and how many copies
loc = collections.defaultdict(list)
for p, (th, df) in snap.items():
    for n in set(th) & set(only):
        loc[n].append(p)
# statement comparison for shared names: do statements differ between snapshot and root?
def stmts(path):
    txt = open(path, "rb").read().decode("utf-8", "replace")
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S); txt = re.sub(r"--[^\n]*", "", txt)
    lines = txt.split("\n"); res = {}
    for i, ln in enumerate(lines):
        m = NAME.match(ln)
        if not m: continue
        buf = ln.strip(); j = i
        while ":=" not in buf and j + 1 < len(lines) and j - i < 400:
            j += 1; buf += " " + lines[j].strip()
        res.setdefault(m.group(1), set()).add(re.sub(r"\s+", " ", buf.split(":=", 1)[0]).strip())
    return res
diff_shared = []
for p in snap:
    if not os.path.basename(p) in ("ErdosTernary2.lean", "Solution.lean", "GSTTactic.lean", "Challenge.lean"): continue
    s1 = stmts(os.path.join(clone, p))
    rp = os.path.join(clone, os.path.basename(p))
    if not os.path.exists(rp): continue
    s2 = stmts(rp)
    for n in set(s1) & set(s2):
        if s1[n] != s2[n]:
            diff_shared.append((p, n, sorted(s1[n]), sorted(s2[n])))

# same-basename files: snapshot vs root
same = []
for p in snap:
    b = os.path.basename(p); rp = os.path.join(clone, b)
    if os.path.exists(rp):
        s1, s2 = set(snap[p][0]), set(root[b][0])
        same.append((p, b, len(s1), len(s2), len(s1 - s2), len(s2 - s1), s1 == s2))
json.dump({"snap_theorems": len(snap_th), "root_theorems": len(root_th), "both": len(both),
           "only_snapshot": only, "only_root_count": len(root_th - snap_th),
           "only_snapshot_locations": {k: v for k, v in loc.items()},
           "shared_stmt_diffs": diff_shared, "same_basename": same,
           "snap_defs": len(snap_df), "root_defs": len(root_df), "only_snap_defs": sorted(snap_df - root_df)},
          open(os.path.join(out, "root_compare.json"), "w"), indent=1)
with open(os.path.join(out, "only_snapshot.txt"), "w") as fh:
    for n in only:
        fh.write(f"{n}\t{len(loc[n])}\t{loc[n][0]}\n")
print("snapshot theorems", len(snap_th), "root theorems", len(root_th), "shared", len(both))
print("only in snapshot", len(only), "only in root", len(root_th - snap_th))
print("snapshot defs", len(snap_df), "root defs", len(root_df), "only-snap defs", len(snap_df - root_df))
print("shared-name statement diffs (root 4 files):", len(diff_shared))
print("same-basename pairs:", len(same), "identical theorem sets:", sum(1 for s in same if s[6]))
