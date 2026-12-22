# P07 — Reduction Receipt (Wave P quick seat; A03's compact close-out, Operation 128)

**Scope:** re-verify the I29 all-order identity 4^m = 4^c·exp₃(3^(k+1)·j·u\*) in its **window form** — rows k+1..2k+1 of 4^m = digits 0..k of j·4^c·u\*, carry-free — on 300 random m ∈ [5, 50000] under the covered anchor (c=4 if v₃(m−4)≥5, else c=1 if v₃(m−1)≥1, else c=0; k = v₃(m−c); j = (m−c)/3^k, 3∤j). **Checker:** `swarm/forge/p07_reduction_recheck.py` (pure Python exact big-int; u\* pinned two-method; all values recomputed, none trusted).

## Results

| Check | Result |
|---|---|
| u\* to 60 digits via lteCoeff stabilization (u_L = (4^(3^L)−1)/3^(L+1) → u\* = log 4/3) | stabilized (levels 59/62/64 agree mod 3^60); head 121022…, unit ≡ 1 mod 3; **agrees with the independent log-series method mod 3^60** |
| P07 anchor rule ≡ I29 deepest-paid-point anchor (i29_verify.py) | asserted equal for **all 49,996** m ∈ [5, 50000] |
| **(W) window form, 300 random m (seed 128, distinct)** | **300/300 exact full-window matches**; row-level **617/617**; head rows 0..k = 4^c: 300/300; no-carry reconstruction 4^m ≡ 4^c + 3^(k+1)·(j·4^c·u\*) mod 3^(2k+2): 300/300 |
| (A) full all-order congruence 4^m = 4^c·exp₃(3^(k+1)·j·u\*) mod 3^26, same 300 m | **300/300** |
| (X) exhaustive c=4 anchor branch, m = 4 + 243t ≤ 50000 (k ∈ [5,9]) | **205/205** — the random sample drew c=4 **0** times (expected ≈1.2), so the branch is closed by exhaustive sweep, not by the sample |

Sample strata: c-histogram {0: 206, 1: 94, 4: 0}; k-histogram {0:108, 1:122, 2:39, 3:16, 4:9, 5:4, 6:1, 7:1} (max window row 2k+1 = 15 ≪ 60 digits of u\*). Carry-free is structural, asserted per case: 4^c < 3^(k+1) (c=4 ⇒ k≥5, c=1 ⇒ k≥1, c=0 always).

## Verdict

**PASS** — the I29 reduction identity holds in its window form on all 300 random m ∈ [5, 50000], zero mismatches at every layer (window rows, head rows, carry-free reconstruction, full exp₃ congruence), and on the exhaustive c=4 branch. u\* is 60-digit-stable by two independent methods. Arithmetic re-verification only — no new mathematics claimed.
