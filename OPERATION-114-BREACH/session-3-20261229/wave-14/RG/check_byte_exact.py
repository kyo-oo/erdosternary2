# RG (wave 14): BYTE-EXACT check of HarnessPG.lean against the real sources (stronger than the
# whitespace-normalized check_statements.py): every `axiom` stand-in (read back as `theorem`) and every
# verbatim definition copy must be a contiguous, byte-for-byte substring of the real source, and the
# `-- <source> L<n>` line number recorded above each block must point at that very line.
# Usage: python3 -I check_byte_exact.py
import re, sys, subprocess, os
H = open("HarnessPG.lean").read()
CL = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone"
G = CL + "/OPERATION-114-BREACH/session-3-20261229/gst-new"
def git(p): return subprocess.run(["git", "-C", CL, "show", "HEAD:" + p], capture_output=True, text=True, check=True).stdout
srcs = {"ErdosTernary2.lean": git("ErdosTernary2.lean"), "GSTGraphV2OmegaWaveLaw.lean": git("GSTGraphV2OmegaWaveLaw.lean")}
for f in ["S1NavigationParadox.lean", "S2MirrorLaw.lean", "PBDivisionBTransformationLaw.lean"]:
    srcs[f] = open(os.path.join(G, f)).read()
lines = H.split("\n")
bad = 0; nax = 0; ncopy = 0; nline = 0; lastfile = None
OPAQUE = {"omegaCutWord"}   # Mathlib Finset definition: opaque constant in the harness, never unfolded
i = 0
while i < len(lines):
    l = lines[i]
    m = re.match(r"^-- (?:ErdosTernary2\.lean |GSTGraphV2OmegaWaveLaw\.lean |S1NavigationParadox\.lean |S2MirrorLaw\.lean |PBDivisionBTransformationLaw\.lean )?L(\d+)$", l)
    srcfile = None
    if l.startswith("-- ErdosTernary2.lean L"): srcfile = "ErdosTernary2.lean"
    elif l.startswith("-- S1NavigationParadox.lean L"): srcfile = "S1NavigationParadox.lean"
    elif l.startswith("-- S2MirrorLaw.lean L"): srcfile = "S2MirrorLaw.lean"
    elif l.startswith("-- PBDivisionBTransformationLaw.lean L"): srcfile = "PBDivisionBTransformationLaw.lean"
    ln = int(m.group(1)) if m else None
    j = i + 1
    while j < len(lines) and (lines[j].startswith("-- ") or lines[j].strip() == ""):
        # a `-- <source> L<n>` comment line documents the source of the block that follows it
        cm = re.match(r"^-- (\S+\.lean) L(\d+)$", lines[j])
        cf = re.match(r"^-- (\S+\.lean)$", lines[j])
        if cf: lastfile = cf.group(1)
        cm2 = re.match(r"^-- L(\d+)$", lines[j])
        if cm2 and lastfile: cm = type("M", (), {"group": lambda self, k: lastfile if k == 1 else cm2.group(1)})()
        if cm:
            srcfile = cm.group(1); ln = int(cm.group(2))
        j += 1
    if j < len(lines) and re.match(r"^(axiom|def|structure|inductive) ", lines[j]):
        # the block: from its first line to the last line before the next blank line / comment / namespace line
        k = j
        blk = [lines[j]]
        while True:
            nxt = lines[k + 1] if k + 1 < len(lines) else ""
            if nxt.strip() == "" or nxt.startswith("-- ") or nxt.startswith("namespace ") or nxt.startswith("end "): break
            blk.append(nxt); k += 1
        text = "\n".join(blk)
        name = blk[0].split()[1]
        if blk[0].startswith("def Function.Involutive"):
            print("MATHLIB Function.Involutive"); i = k + 1; continue
        if blk[0].startswith("axiom ") and name in OPAQUE:
            print("OPAQUE", name); i = k + 1; continue
        if blk[0].startswith("axiom "):
            want = "theorem " + text[len("axiom "):]
            nax += 1; kind = "axiom "
        else:
            want = text; ncopy += 1; kind = "copy  "
        where = [f for f, s in srcs.items() if want in s]
        ok = bool(where)
        if srcfile is not None and where:
            okline = srcfile in where and srcs[srcfile].split("\n")[ln - 1] == want.split("\n")[0]
            nline += 1
        else:
            okline = None
        bad += 0 if (ok and okline in (True, None)) else 1
        print(("OK  " if ok else "BAD ") + ("L-ok " if okline else ("L-BAD " if okline is False else "      ")) + kind + name + ("  <- " + ",".join(where) if ok else ""))
        i = k + 1; continue
    i += 1
print("bad", bad, "axioms", nax, "copies", ncopy, "line-numbers-checked", nline)
sys.exit(1 if bad else 0)
