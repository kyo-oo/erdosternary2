# P08-SCAN-RECEIPT.md — Wave P quick seat: the scan law re-verified (A04's compact close-out)

Engine: `swarm/forge/p08_scan_reverify.py` — fresh exhaustive survivor-tree walk, levels 0..17
(262,143 internal parents; children generated through level 18 so the level-17 parents get
their 2-children check). I14's stored tree (`swarm/I14-data.json`, second algorithm) used only as
an independent cross-check, never for the checks. u\* = log(4)/3 mod 3^60 by the λ-series,
cross-checked against I14's stored digits60 and the LTE stabilization u_k = (4^(3^k)−1)/3^(k+1) ≡
u\* (mod 3^(k+1)) (k = 0..25 modular, k ≤ 5 exact big-int).

## 1. THE SCAN LAW (I17 `tree_kill_is_ustar_scan` = `GSTDropLaw.ustar_scan`) — PASS
Every tree node r at level L with dominant anchor (c,k), k ≥ deg(c), k ≤ L ≤ 2k, j = (r−c)/3^k:
**digit_(L+1)(4^r) = digit_(L−k)(4^c·j·u\*)  —  2985/2985 window nodes, levels 0..17,
0 mismatches.** I17's receipt reproduced exactly on the overlap: L ≤ 12 → 504 (I17: 504 on
the stored tree), L = 13..16 → 1716 (I17: 1716 fresh); level 17 adds 765 new window
nodes — all clean. The kill rule t\* = (2−d) mod 3 (d = the parent's pending digit
digit_(L+1)(4^r)) is the Cantor scan of 4^c·j·u\*. Window-skip ledger (honest): {'paid': 51, 'k<deg': 25, 'outside_window': 0}.

## 2. THE KILL LINKAGE (the child form) — PASS
For every window parent (L,r) and ALL THREE children r_t = r + t·3^L (j_t = j + t·3^(L−k)):
**digit_(L+1)(4^(r_t)) = digit_(L−k)(4^c·j_t·u\*)  —  8955/8955 child checks,
0 mismatches.** The murdered child t\* = (2−d) mod 3 is exactly the child whose u\*-stream digit
is 2, and every surviving child's digit at the new row IS the corresponding digit of its
u\*-stream (the scan decides the kill, child by child, through 17 levels of the walk).

## 3. THE 2-CHILDREN LAW (`GSTDropLaw.survivor_two_children`, I14 LAW 1) — PASS
**262,143/262,143 internal parents, levels 0..17: exactly one child dies
(t\* = (2−d) mod 3, its own residue 4^child mod 3^22 dirty at row L+1) and exactly two survive
(clean) — 0 violations** (no 0-/1-/3-child anomaly: (d, d+1, d+2) mod 3 hits 2 exactly
once). Level populations = 2^L verified through level 18 (2^18 = 262,144).

## 4. INTEGRITY
Fresh walk == I14 stored survivor sets + d-histograms (levels 0..17) and per-node (r, d, t\*)
records (levels 0..12) — ALL EXACT; 300/300 sampled nodes: tracked residue == direct
pow(4,r,3^22), rows 1..L clean, pending digit direct == tracked; 150/150 sampled parents:
2-children law confirmed by direct exponentiation with no tracked state.

**VERDICT: PASS** — the scan law holds at every window node of the survivor tree levels 0..17,
the kill rule IS the Cantor scan of 4^c·j·u\* in both forms, and the tree is a perfect binary
automaton (262,143 parents, 0 2-children violations). I17's 2220/2220
(levels 0..16) reproduced to the digit and extended by level 17 (2,985 window nodes).
