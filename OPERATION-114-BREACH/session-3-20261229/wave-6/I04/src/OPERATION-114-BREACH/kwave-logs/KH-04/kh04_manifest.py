#!/usr/bin/env python3
"""KH-04 persistence manifest: verify every artifact this seat wrote exists,
is non-empty, and contains its charter-mandated anchor lines. Receipts to
kh04_manifest.log (this dir). Run: /home/z/.venv/bin/python3 kh04_manifest.py"""
import hashlib, os, sys

BASE = "/home/z"
ARTIFACTS = [
    # (path, [required substrings])
    (f"{BASE}/TODO", ["ABSORB-TERMINATE", "collision-enumeration: CLOSED", "RANK 1"]),
    (f"{BASE}/my-project/TODO", ["K-WAVE FINAL TODO LEDGER", "ABSORB-TERMINATE", "HARVEST"]),
    (f"{BASE}/my-project/operation-114/K-WAVE-FINAL-STATE.md",
     ["ABSORB-TERMINATE", "SEAT MAP", "THE COLLAPSE", "RESUME KIT", "certificate.lean"]),
    (f"{BASE}/erdos-clone/OPERATION-114-BREACH/SHARED-BRIEF.md",
     ["K-WAVE OUTCOME", "ABSORB-TERMINATE", "EXCLUSION RULES", "CORRECTIONS APPLIED", "certificate.lean"]),
    (f"{BASE}/breach-reports/INDEX.md",
     ["NAVIGABLE CORPUS", "KH-04.md", "KD-08.md", "KG-12.md", "WORK-DIR-ONLY SEATS"]),
    (f"{BASE}/breach-reports/KH-04.md", ["THE THEOREM", "STATUS", "REMAINING OBSTACLE"]),
]
ok = True
for path, anchors in ARTIFACTS:
    try:
        with open(path, "r", encoding="utf-8") as f:
            txt = f.read()
    except OSError as e:
        print(f"FAIL missing: {path} ({e})"); ok = False; continue
    size = len(txt.encode())
    sha = hashlib.sha256(txt.encode()).hexdigest()[:16]
    missing = [a for a in anchors if a not in txt]
    status = "PASS" if not missing else f"FAIL missing anchors {missing}"
    if missing: ok = False
    print(f"{status}: {path} ({size} bytes, sha16 {sha})")
# corpus ground truth: report count + work dir count
import glob
reports = sorted(os.path.basename(p) for p in glob.glob(f"{BASE}/breach-reports/K*.md"))
print(f"K-wave report files at root: {len([r for r in reports if r != 'K-WAVE-BRIEF.md' and r != 'INDEX.md'])}")
workdirs = sorted(os.path.basename(d.rstrip("/")) for d in glob.glob(f"{BASE}/breach-reports/K-work/*/"))
empty = [d for d in workdirs if not os.listdir(f"{BASE}/breach-reports/K-work/{d}")]
print(f"K-work seat dirs: {len(workdirs)}; empty: {len(empty)} -> {empty}")
print("MANIFEST VERDICT:", "ALL ARTIFACTS PRESENT + ANCHORED" if ok else "DEFECTS FOUND")
sys.exit(0 if ok else 1)
