#!/usr/bin/env python3
"""Full catalogue of snapshot declarations with exact statement text and locations.
Run: python3 -I catalogue.py <clone> <outdir>"""
import sys, os, re, json, collections

clone, out = sys.argv[1], sys.argv[2]
root = os.path.join(clone, "ker07-snapshot")
NAME = re.compile(r"^(\s*)(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s:(\[{]+)")
DECL = re.compile(r"^(\s*)(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(def|abbrev|axiom|structure|inductive)\s+([^\s:(\[{]+)")

cat = collections.OrderedDict()
for dp, dn, fn in os.walk(root):
    for f in sorted(fn):
        if not f.endswith(".lean"): continue
        p = os.path.join(dp, f); rel = os.path.relpath(p, clone)
        raw = open(p, "rb").read().decode("utf-8", "replace")
        # keep line numbers: blank out comments in place
        def blank(m): return re.sub(r"[^\n]", " ", m.group(0))
        txt = re.sub(r"/-.*?-/", blank, raw, flags=re.S)
        txt = re.sub(r"--[^\n]*", "", txt)
        lines = txt.split("\n")
        for i, ln in enumerate(lines):
            m = NAME.match(ln); kind = "theorem"
            if not m:
                m = DECL.match(ln)
                if not m: continue
                kind = m.group(2)
            name = m.group(3) if kind != "theorem" else m.group(2)
            buf = ln.strip(); j = i
            while not re.search(r":=|:=\s*$", buf) and j + 1 < len(lines) and j - i < 400:
                j += 1; buf += " " + lines[j].strip()
            st = re.sub(r"\s+", " ", buf.split(":=", 1)[0]).strip()
            e = cat.setdefault((kind, name), {"kind": kind, "name": name, "stmt": st, "files": []})
            e["files"].append((rel, i + 1))

with open(os.path.join(out, "catalogue.tsv"), "w") as fh:
    fh.write("kind\tname\tn_files\tfirst_file\tline\tstatement\n")
    for (kind, name), e in cat.items():
        fh.write("\t".join([kind, name, str(len(e["files"])), e["files"][0][0], str(e["files"][0][1]), e["stmt"]]) + "\n")

# power-of-4 theorems: statements mentioning 4^ or 4 ^ or pow 4 or four_pow
p4 = [(k, e) for k, e in cat.items() if k[0] == "theorem" and re.search(r"4\s*\^|4 \*|four_pow|fourPow|\b64\b|\b256\b", e["stmt"])]
with open(os.path.join(out, "powers_of_four.tsv"), "w") as fh:
    fh.write("name\tfirst_file\tstatement\n")
    for k, e in p4:
        fh.write(f"{e['name']}\t{e['files'][0][0]}\t{e['stmt']}\n")
# axioms / sorry / native_decide / set_option with locations
flags = []
for dp, dn, fn in os.walk(root):
    for f in sorted(fn):
        if not f.endswith(".lean"): continue
        p = os.path.join(dp, f); rel = os.path.relpath(p, clone)
        raw = open(p, "rb").read().decode("utf-8", "replace")
        txt = re.sub(r"/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m.group(0)), raw, flags=re.S)
        txt = re.sub(r"--[^\n]*", "", txt)
        for i, ln in enumerate(txt.split("\n")):
            for lab, rx in [("AXIOM", r"^\s*axiom\s+"), ("SORRY", r"\bsorry\b"), ("NATIVE_DECIDE", r"\bnative_decide\b"),
                            ("ADMIT", r"\badmit\b"), ("SET_OPTION", r"^\s*set_option\s+(maxRecDepth|maxHeartbeats)"),
                            ("IMPORT_MATHLIB", r"^import\s+Mathlib")]:
                if re.search(rx, ln):
                    flags.append((lab, rel, i + 1, ln.strip()[:140]))
with open(os.path.join(out, "flags.tsv"), "w") as fh:
    fh.write("flag\tfile\tline\ttext\n")
    for r in flags: fh.write("\t".join(str(x) for x in r) + "\n")
c = collections.Counter(f[0] for f in flags)
print("catalogue entries", len(cat), {k: v for k, v in collections.Counter(k[0] for k in cat).items()})
print("power-of-4-flavoured theorems", len(p4))
print("flags", dict(c))
print("files with set_option:", len(set(f[1] for f in flags if f[0] == "SET_OPTION")), "| files importing Mathlib:", len(set(f[1] for f in flags if f[0] == "IMPORT_MATHLIB")))
for r in flags:
    if r[0] in ("AXIOM", "SORRY", "NATIVE_DECIDE", "ADMIT"): print(r[0], r[1].replace("ker07-snapshot/", ""), r[2], r[3][:90])
