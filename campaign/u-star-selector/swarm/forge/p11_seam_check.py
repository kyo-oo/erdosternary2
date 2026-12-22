#!/usr/bin/env python3
"""P11 — SEAM RECEIPT CHECK (Wave P quick seat; A12's compact close-out).

1. Read the residual table `gstResidualTable` out of swarm/forge/GSTSeamLift.lean
   (I02's table in F14's repaired 31-entry form) and count its entries (F14: 31).
2. Verify the Law-6 offset law  off(σ,k) = floor(4*(c_σ mod 3^k)/3^k)  on 20
   sample entries (even stride across the table, all four sheet classes
   covered), exact big-int, with the ET2 `c` recurrence pins
   (c₁ = 7, c₂ = 9709, c₃ = (4^27−1)/81, c_s ≡ 178 (mod 243) for s ≥ 4).
Run: python3 p11_seam_check.py
"""
import re
from pathlib import Path

P3 = [3**i for i in range(64)]

# ET2 `c` recurrence (verbatim f14_table_audit.py): c 0 = c 1 = 7, step.
def c(j):
    tab = [7, 7]
    while len(tab) <= j:
        v = tab[-1]
        tab.append(v + P3[len(tab)] * v * v + P3[2 * (len(tab) - 1) + 1] * v**3)
    return tab[j]

LEAN = Path(__file__).with_name("GSTSeamLift.lean").read_text()

# ---- 1. THE TABLE (parse + count) ---------------------------------------
m = re.search(r"def gstResidualTable : List \(GSTSheetClass × Nat × Nat × Nat\) :="
              r"\s*\[(.*?)\]", LEAN, re.S)
assert m, "gstResidualTable not found in GSTSeamLift.lean"
body = m.group(1)
rows = re.findall(r"\(\.(one|two|three|stable),\s*(\d+),\s*(\d+),\s*(\d+)\)", body)
table = [(sig, int(k), int(r), int(off)) for sig, k, r, off in rows]
n = len(table)
assert len(re.findall(r"\(\.", body)) == n, "regex missed some tuples"
assert n == len({(s, k, r) for s, k, r, _ in table}), "(σ,k,r) not distinct"
print(f"TABLE: gstResidualTable parsed from GSTSeamLift.lean: {n} entries (F14 says 31)")

# ---- constants sanity (the F14/I02 pins, re-derived exactly) -------------
assert c(1) == 7 and c(2) == 9709 and c(3) == (4**27 - 1) // 81
assert all(c(s) % 243 == 178 for s in range(4, 13)), "stable pin c_s % 243 = 178"
# stable class: c_s % 3^k is s-independent for the only stable ks (k <= 4)
assert all(c(s) % 3**k == c(5) % 3**k for s in range(4, 13) for k in range(1, 5))

REP = {"one": 1, "two": 2, "three": 3, "stable": 5}  # gstClassRep (.stable -> 5)
def off_law(sig, k):  # off(σ,k) = ⌊4·(c_σ mod 3^k)/3^k⌋
    return (4 * (c(REP[sig]) % 3**k)) // 3**k

# ---- 2. OFFSET LAW ON 20 SAMPLE ENTRIES ----------------------------------
idx = sorted({round(i * (n - 1) / 19) for i in range(20)})  # even stride
assert len(idx) == 20 and len(set(idx)) == 20
sample = [table[i] for i in idx]
classes = {e[0] for e in sample}
assert classes == {"one", "two", "three", "stable"}, "sample must cover all classes"
ok = 0
for sig, k, r, off in sample:
    got = off_law(sig, k)
    hit = got == off
    ok += hit
    print(f"  ({sig:6s},k={k},r={r}): table off={off}  "
          f"⌊4(c_{sig} mod 3^{k})/3^{k}⌋={got}  {'OK' if hit else 'MISMATCH'}")
print(f"OFFSET LAW: {ok}/20 sample entries match "
      f"(classes covered: {sorted(classes)})")

# ---- extras (cheap, same big-int path) -----------------------------------
all31 = all(off_law(s, k) == o for s, k, r, o in table)              # all 31, not just 20
one_k4 = all(off_law("one", k) == 0 for k in range(4, 13))           # .one k ≥ 4 class
n_margin = sum(1 for _, _, _, o in table if o == 0)                  # off = 0 margins
cell31 = ("three", 2, 2, 3) in [(s, k, r, o) for s, k, r, o in table]  # the repaired cell
print(f"EXTRAS: all-31 law {all31}; .one k≥4 class off=0 (k=4..12) {one_k4}; "
      f"off=0 margins {n_margin}/7; 31st cell (.three,2,2,3) present {cell31}")

verdict = (n == 31 and ok == 20 and all31 and one_k4 and n_margin == 7 and cell31)
print("VERDICT:", "PASS — 31-entry table + Law-6 offset law verified" if verdict else "FAIL")
