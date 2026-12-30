#!/usr/bin/env python3 -I
"""M8 work table: the 91 distinct snapshot files (M4 distinct.txt) with lines, theorem counts,
snapshot-only counts and M4 read status. Output: work.tsv"""
import os, sys, collections
M4 = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/lean-map/M4"
CLONE = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone"
OUT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/lean-map/M8/work.tsv"

READ_BASENAMES = {
 "Solution.lean","ErdosTernary2.lean","GSTTactic.lean","Challenge.lean",
 "SolOmegaAK.lean","SolOmegaSurgery.lean","SolOmegaOccurrence.lean","SolOriginDescent.lean",
 "InformationDescentScratch.lean","HandwrittenOmegaOperatorScratch.lean","HandwrittenBigNOmegaScratch.lean",
 "HandwrittenKernelV2Scratch.lean","PrefixOneOriginPhaseRecursionScratch.lean","GSTGraphV2Scratch.lean",
 "PurePowerResidueGraphScratch.lean","HandwrittenKernelCanonicalLevelOneScratch.lean",
 "HandwrittenUSpaceChargeScratch.lean","HandwrittenX6UPotentialChordScratch.lean","GSTEventWordValueScratch.lean",
 "GSTPhaseCrossingCarrierScratch.lean","GSTPhaseCrossingTransferScratch.lean","GSTPhaseCrossingScratch.lean",
 "RightChordTwoDigitPayload.lean","GlobalPrefixOneFluxSurgeryScratch.lean","PhaseCrossingSurgeryRED.lean",
 "CanonicalPhaseCrossingRed.lean",
}
# files with the same basename in two branches: which copy M4 read
READ_OVERRIDE = {
 "PrefixOneTwoDigitChordScratch.lean": "14_sol_modern",
}

files = []
with open(os.path.join(M4, "distinct.txt")) as f:
    cur = None
    for line in f:
        line = line.rstrip("\n")
        if line.startswith("ker07-snapshot/"):
            path, tag = line.split("\t")
            cur = {"path": path, "new_names": int(tag.split("=")[1]), "names": []}
            files.append(cur)
        elif line.startswith("\t") and cur is not None:
            cur["names"].append(line.strip())

only = collections.Counter()
only_names = collections.defaultdict(list)
with open(os.path.join(M4, "only_snapshot.txt")) as f:
    for line in f:
        p = line.rstrip("\n").split("\t")
        if len(p) >= 3:
            only[p[2]] += 1
            only_names[p[2]].append(p[0])

thm = collections.Counter(); dfn = collections.Counter()
with open(os.path.join(M4, "catalogue.tsv")) as f:
    next(f)
    for line in f:
        p = line.rstrip("\n").split("\t")
        if len(p) >= 4:
            (thm if p[0] == "theorem" else dfn)[p[3]] += 1

rows = []
for d in files:
    path = d["path"]
    full = os.path.join(CLONE, path)
    n = 0
    with open(full, "rb") as f:
        n = sum(1 for _ in f)
    base = os.path.basename(path)
    br = path.split("/")[2] if path.count("/") >= 2 else ""
    read = base in READ_BASENAMES
    if base in READ_OVERRIDE:
        read = READ_OVERRIDE[base] in path
    rows.append((path, n, d["new_names"], thm[path], dfn[path], only[path], "READ" if read else "UNREAD"))

rows.sort(key=lambda r: (-r[5], -r[2]))
with open(OUT, "w") as f:
    for r in rows:
        f.write("\t".join(str(x) for x in r) + "\n")
unread = [r for r in rows if r[6] == "UNREAD"]
print("distinct files", len(rows), "read", sum(1 for r in rows if r[6]=="READ"), "unread", len(unread))
print("unread lines", sum(r[1] for r in unread), "unread theorems", sum(r[3] for r in unread), "unread defs", sum(r[4] for r in unread))
print("unread snapshot-only names", sum(r[5] for r in unread))
for r in unread[:20]:
    print(r[1], r[2], r[3], r[5], r[0].replace("ker07-snapshot/branches/", "")[:95])
