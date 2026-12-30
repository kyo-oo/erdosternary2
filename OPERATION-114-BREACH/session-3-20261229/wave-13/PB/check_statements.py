# PB: verify that every axiom statement of HarnessPB.lean is a verbatim (whitespace-normalized) copy
# of a statement in the repository sources.
import re,sys
H=open(sys.argv[1]).read()
G=sys.argv[2]  # gst-new dir
M=sys.argv[3]  # monolith
srcs=[open(M).read()]
import os
for f in ["S1NavigationParadox.lean","S2MirrorLaw.lean","S4OdometerCutLaw.lean"]:
    srcs.append(open(os.path.join(G,f)).read())
srcs.append(open(os.path.join(os.path.dirname(M),"GSTBladeWave.lean")).read())
srcs.append(open(os.path.join(os.path.dirname(M),"GSTCanonicalSevenAxisBridge.lean")).read())
norm=lambda s: re.sub(r"\s+"," ",s).strip()
allsrc=norm(" ".join(srcs))
# split harness into axiom blocks: from 'axiom NAME' to next blank line
blocks=re.findall(r"^axiom (\S+)(.*?)(?=\n\n|\Z)",H,flags=re.S|re.M)
bad=0
for name,body in blocks:
    st=norm(name+body)
    ok = st in allsrc
    if not ok: bad+=1
    print(("OK  " if ok else "BAD ")+name)
# definitions: def NAME ... lines up to blank line
dblocks=re.findall(r"^(def \S+.*?)(?=\n\n|\Z)",H,flags=re.S|re.M)
for d in dblocks:
    st=norm(d)
    ok = st in allsrc
    if not ok: bad+=1
    print(("OK  " if ok else "BAD ")+"def "+d.split()[1])
print("bad",bad,"axioms",len(blocks),"defs",len(dblocks))
