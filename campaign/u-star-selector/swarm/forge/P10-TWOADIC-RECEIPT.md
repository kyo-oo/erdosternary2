# P10 — TWO-ADIC RECEIPT (Wave P quick seat: A15's compact close-out)

**Task.** 2-adic extinction quick evidence for clean words w = Σ_{i<20} d_i·3^i, d_i ∈ {0,1} (2^20 words; values ≤ S = Σ_{i<20} 3^i = 1,743,392,200 < 2^31): (1) extinction curve #{w : 2^k | w}, k = 1..30; (2) the only clean powers of 4 ≤ 3^20 are {1, 4, 256}; (3) F₂-rank of the 20×k matrix with row i = bin(3^i mod 2^k), i = 0..19, k = 1..30.
**Engine.** `forge/p10_twoadic_check.py` → `forge/p10_output.txt` — exact scan of all 2^20 words (no sampling) + XOR-ghost scan; 3 independent controls, all green.

## §1 — Extinction curve: floor at k = 18

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| N | 524288 | 262656 | 131312 | 65656 | 32827 | 16413 | 8204 | 4083 | 2037 | 1028 | 498 | 235 | 116 | 52 | 25 |

| k | 16 | 17 | 18 | 19 | … | 30 |
|---|--:|--:|--:|--:|---|--:|
| N | 12 | 3 | **1** | 1 | … | 1 |

- Halving regime N ≈ 2^(20−k) while 2^k ≪ S (k = 10: 1028 vs 1024); **N = 1 (only the all-zero word) from k = 18 on** → extinction of nonzero clean words at **k = 18**, v_max = **17** — three steps earlier than the naive 2^(20−k) floor (k ≈ 21): the {3^i} lattice resists deep clean divisibility.
- Exactly two last survivors (v2 = 17): 1554644992 = 2^17·11861 = 11000100100011000011₃ and 1723727872 = 2^17·13151 = 11110010111110010001₃.
- Controls: k=1 = 2^19 analytic (all 3^i odd); k=2 = 262656 = Σ a_r², a = (256,272,256,240), by independent binomial count of e ≡ o (mod 4); k ≥ 26 re-derived by direct clean-multiple enumeration — 3/3 match.

## §2 — Clean powers of 4 ≤ 3^20: {1, 4, 256} ✓

All 4^j with j = 0..15 checked (4^16 = 2^32 > 3^20); clean exactly at j = 0, 1, 4: **1 = 1₃, 4 = 11₃, 256 = 100111₃.** No others.

## §3 — F₂-rank table and law

r(k) for k = 1..30: 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, **19**, 20, 20, 20, 20, 20, 20, 20, 20, 20.

**Law: r(1) = 1, r(2) = 2, r(k) = k−1 for 3 ≤ k ≤ 20, a one-step stall r(21) = 19, saturation r = L = 20 for k ≥ 22.**
- Codim-1 for k ≥ 3: 3^i ≡ 1 or 3 (mod 8) ⇒ the 2^2-bit column of bin(3^i mod 2^k) is identically 0.
- The k = 21 stall is a unique F₂-ghost: ⊕_{i∈S*} 3^i = 94371840 = 2^21·45 with S* = {0,1,2,3,4,6,7,8,12,13,14,15,16,17} (14 rows) — a relation mod 2^21 that dies mod 2^22. Full XOR scan over all 2^20 subsets: #relations at depth ≥ k = 2^(21−k)−1 for k ≤ 20, exactly 1 at k = 21, 0 for k ≥ 22; no nonempty subset XORs to 0.

## VERDICT

Extinction at **k = 18** (v_max = 17; two named survivors); clean powers of 4 ≤ 3^20 are exactly **{1, 4, 256}**; rank law **k−1 up to k = 20, one ghost stall at k = 21, saturation at L = 20**. A15's 2-adic close-out picture **confirmed on all three counts: GREEN.**
