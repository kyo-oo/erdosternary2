# PG: verify that every axiom stand-in and every definition copy of HarnessPG.lean is a verbatim
# (whitespace-normalized) copy of a statement in the repository sources.  Usage: python3 -I check_statements.py
import re, sys, subprocess, os
H = open("HarnessPG.lean").read()
CL = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone"
G = CL + "/OPERATION-114-BREACH/session-3-20261229/gst-new"
def git(p): return subprocess.run(["git", "-C", CL, "show", "HEAD:" + p], capture_output=True, text=True).stdout
srcs = [git("ErdosTernary2.lean"), git("GSTGraphV2OmegaWaveLaw.lean")]
for f in ["S1NavigationParadox.lean", "S2MirrorLaw.lean", "PBDivisionBTransformationLaw.lean"]:
    srcs.append(open(os.path.join(G, f)).read())
norm = lambda s: re.sub(r"\s+", " ", s).strip()
allsrc = norm(" ".join(srcs))
bad = 0
blocks = re.findall(r"^axiom (\S+.*?)(?=\n\n|\Z)", H, flags=re.S | re.M)
EXCEPTION = {"omegaCutWord"}   # Mathlib Finset definition: opaque constant in the harness, never unfolded
for body in blocks:
    st = norm(re.sub(r"^axiom\s+", "", body.strip()))
    if st.split()[0] in EXCEPTION:
        print("OPAQUE", st.split()[0]); continue
    ok = st in allsrc
    bad += 0 if ok else 1
    print(("OK  " if ok else "BAD ") + st.split()[0])
dblocks = re.findall(r"^(?:def|structure|inductive) \S+.*?(?=\n\n|\Z)", H, flags=re.S | re.M)
for d in dblocks:
    if d.startswith("def Function.Involutive"):
        print("MATHLIB Function.Involutive"); continue
    ok = norm(d) in allsrc
    bad += 0 if ok else 1
    print(("OK  " if ok else "BAD ") + "copy " + d.split()[1])
print("bad", bad, "axioms", len(blocks), "copies", len(dblocks))
sys.exit(1 if bad else 0)
