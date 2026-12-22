# I14 — THE PURE DATA ASSAULT: the survivor tree of shadows to depth 18
Frame: pure computation on `/home/z/.venv/bin/python3`. Raw data: `swarm/I14-data.json` (5.1 MB:
survivor lists L=0..18, per-node children L≤12, drop levels 0..3000, ρ-tables, δ-table, receipts).
Scripts: `swarm/i14_compute.py`, `swarm/i14_relaxed.py`. Every headline number re-verified by a
second independent algorithm (brute-force window scan; chunked full base-3 expansion of 4^m).

## THE STRUCTURAL LAW (discovered, certified to depth 18)

**LAW 1 — ONE CHILD DIES. ALWAYS THE SAME ONE.** Every node r at level L has exactly 2 surviving
children — never 0, 1, or 3 (0 violations in 262,143 internal nodes; levels have exactly 2^L
survivors). The murdered child is t\* = (2 − d) mod 3 where d := digit_{L+1}(4^r) is the parent's
OWN pending digit: d=0 → children {r, r+3^L}; d=1 → {r, r+2·3^L}; d=2 → {r+3^L, r+2·3^L} (the
straight continuation itself dies, yet the node still spawns 2). Proof = 3 lines of algebra:
4^(t·3^L) ≡ 1 + t·3^(L+1) (mod 3^(L+2)) and 4^r ≡ 1 (mod 3), so digit_{L+1}(4^(r+t·3^L)) = (d+t) mod 3 —
exactly one t makes it 2. This re-proves `shadow_count_exact` structurally and makes refutation #1
(fixed-width windows) mechanically immortal: the tree is a perfect binary tree, self-sustaining at every depth.

**LAW 2 — CLOSED-FORM DROP LEVEL.** Let k = v₃(m−c) for c ∈ {0,1,4}, j = (m−c)/3^k (3∤j),
u\* := log(4)/3 (the stabilized unit: u_L = (4^(3^L)−1)/3^(L+1) satisfies u_L ≡ u\* (mod 3^(L+1)) for
all L ≤ 50 — Law 6 verified in strengthened form), V_c := 4^c·u\*, and ρ(c,j) := first i with
digit_i(j·V_c) = 2. Then whenever k ≥ deg(c) = {0:0, 1:1, 4:5} (i.e. 4^c < 3^(k+1)) and ρ(c,j) ≤ k:
**drop(m) = k + 1 + ρ(c,j)** — because rows k+1+i of 4^m = digit_i(j·V_c) carry-free.
Certified: **2437/2437 = 100% exact, 0 mismatches** over all m ∈ 5..3000 admitting a valid c
(559/2996 fall in the carry/quadratic regime; without the validity conditions the formula matches
only 1480/2996 — the conditions are load-bearing). Family check k=5..12, j∈{1,2,4,5,7,8,10,11,13,14}:
232/232 exact. Quadratic regime (ρ > k, deep-clean first-order tail): m = 7·3^k has drop = 2k+2
for k = 5..10 (the C(j,2)·3^(2k+2) term fires); k=4 (m=567) drops at 21.

**LAW 3 — STABILIZED SPINE.** For L ≥ 5: rows L+1+i of 4^(c+3^L) = digit_i(V_c) for all i ≤ L−1
(**285/285 digit matches**): ALL perturbation children c+3^L carry ONE fixed 3-adic tail V_c =
4^c·log(4)/3, L-independent. Hence drop(3^L) = L+2, drop(1+3^L) = L+4, drop(4+3^L) = L+3
(ρ(c,1) = {1,3,2}; verified L = 4..12 directly).

**LAW 4 — I10 ANSWER (the u_L-perturbation).** Child r+3^L survives ⟺ d ≠ 1; child r+2·3^L
survives ⟺ d ≠ 0. Digit delta: (4^(r+3^L) − 4^r)/3^(L+1) ≡ (4^r mod 3^6)·u\* (mod 3^6) for L ≥ 6 —
**262,080 + 262,080 checks, 0 violations**. The perturbation ADDS the digit string of w·u\* at
offset L+1, where w = parent's low window mod 729 — only 64 possibilities (clean windows) →
**the stabilized perturbation table D1: w ↦ digits(w·u\* mod 729), 64 entries, the seed's finite
transducer core** (in JSON; D1[1] = 121022…, D1[4] = 101221…, D1[256] = 102110…).

## TABLES

**Drop level of m (first dirty row of 4^m), m ∈ 5..3000** (full exhaustive scan — every ternary
digit of 4^m checked: **no shadow in 5..3000**; paid 0,1,4 = −1 only):
```
drop:  1    2    3    4   5   6   7   8   9  10  11  12  13  14  15  16  21
#m : 999  666  444  296 195 132  90  50  43  34  18  14   7   2   4   1   1
```
Geometric ratio 2/3 through row ~7 (the first-order-tail digit lottery), then straggler tail.

**Excess e(m) = drop − (k(m)+1), k(m) = max_c v₃(m−0/1/4); winner c census (2437 valid): c=0: 1712, c=1: 713, c=4: 12:**
```
e:   0    1    2    3   4   5   6   7   8   9  10  11  13  14  16
#m: 2160  278  185  126  85  49  42  24  21  10   8   4   2   1   1     (sup e = 16 at m=567=3^4·7)
max drop by k(m): k=0:1  1:16  2:14  3:15  4:21  5:12  6:11  7:11   (NOT monotone in k —
worst drops come from SMALL k with deep-clean j·V_c: m=1668 (k=1, e=14), m=567 (k=4, e=16))
```

**Branching statistics (levels 0..17; counts of parent pending digit d; dead-t census = mirror):**
```
L= 0: 1 node  d={0:1}          L=10: 1024   d={0:344, 1:337, 2:343}
L= 2: 4       d={0:3, 2:1}     L=14: 16384  d={0:5506,1:5433,2:5445}
L= 4: 16      d={0:7,1:6,2:3}  L=17: 131072 d={0:43701,1:43659,2:43712}  → equidistribution
```
Child counts: {2 children: all 262,143 nodes}. No 0-/1-/3-child anomalies exist (they are
IMPOSSIBLE by LAW 1 — (d, d+1, d+2) mod 3 hits 2 exactly once).

**Near paid points 0, 1, 4 (children at each level; node c always has d=0 except one spot):**
```
node 0 (all L): d=0 → {0, 3^L}                          — pure spine, no anomaly
node 1 (all L≥1): d=0 → {1, 1+3^L}                      — pure spine
node 4: L=2,3: d=0 → {4, 13}, {4, 31}; L=4: d=1 → {4, 166}  (85 = 4+3^4 DIES — the unique
        paid-point anomaly); L≥5: d=0 → {4, 4+3^L}       — stabilized spine thereafter
spine nodes 3^a (level a+1): d=2 → straight child dies (drop(3^a) = a+2), children {3^a+3^(a+1), 3^a+2·3^(a+1)}
```

**ρ(c,j) = first dirty digit of j·4^c·u\* (j ≢ 0 mod 3) — the war's difficulty meter (sup over j ≤ J):**
```
J:      10^2   10^3   10^4   10^5   10^6      (random-model prediction ~ log_{3/2} J)
c=0:      16     19     27     27     29      (records: 27 at j=5215, 29 at j=822643)
c=1:       7     12     18     24     33      (33 at j=682309)
c=4:       9     22     22     28     30      (30 at j=301630)
```
ρ is UNBOUNDED and grows like log_{3/2}(J) — a finite ρ-table can never finish the war.

## ANSWER TO THE BRIEF'S QUESTION (drop level vs v₃(m−0/1/4))
drop(m) = v₃(m−c\*) + 1 + ρ(c\*, j) where c\* ∈ {0,1,4} and ρ = Cantor-dirt of the first-order
tail j·4^{c\*}·u\*. So YES — drop is v₃ + 1 + (first-dirty-digit of one fixed 3-adic multiple) — but
NOT v₃ + O(1): the correction is unbounded, ~log_{3/2}(m/3^k). At m ≤ 3000: drop ≤ 21 always.

## WHAT THE DATA MAKES OF THE SEED (T\*)
The stabilized transducer EXISTS and is tiny: LAW 1's kill-rule + the 64-entry D1 table (both
certified) — the tree is a perfect binary automaton governed by ONE 3-adic number
u\* = log(4)/3 = [1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0,0,1,2,0,…]_{3}.
The eventual-zero-tail rejection compresses to: **no positive integer n (3∤n) has n·u\*
Cantor-clean** — i.e. no integer multiple of log(4)/3 lies in the ternary Cantor set (all three
V_c are u\*-multiples). This is precisely the MahlerSharp shape with the "all-depth same-core
premise" now identified concretely as multiples-of-u\*-avoidance — the per-m rejection is
closed-form (LAW 2, minor), the universal ∀j is NOT a finite table (ρ unbounded). The seed's
fallback (classification of E = {x ∈ Z₃ : exp₃(x log 4) clean}) inherits the same core.

## NEW LEAN STATEMENTS (statements only)
1. `theorem child_digit_shift (L r t) : digit3 (4^(r + t*3^L)) (L+1) = (digit3 (4^r) (L+1) + t) % 3` (core: 4^(t*3^L) ≡ 1+t*3^(L+1) [MOD 3^(L+2)]; 4^r ≡ 1 [MOD 3]).
2. `theorem survivor_two_children (L r) (h : ∀ p < L+1, digit3 (4^r) p ≠ 2) : ∀ t, (survives (r+t*3^L) (L+1) ↔ t ≠ (2 - digit3 (4^r) (L+1)) % 3)` — + corollary `|survivorClasses (L+1)| = 2^(L+1)` (shadow_count_exact re-proof).
3. `theorem u_star_stabilizes (L) : (4^(3^L) - 1)/3^(L+1) ≡ log₃ 4 / 3 [MOD 3^(L+1)]` (u_L ≡ u\*).
4. `theorem drop_formula (c k j m) (hc : c ∈ {0,1,4}) (hk : 4^c < 3^(k+1)) (hj : j % 3 ≠ 0) (hρ : ρ c j ≤ k) (hm : m = c + 3^k * j) : firstDirtyRow (4^m) = k + 1 + ρ c j` where `ρ c j = firstDirtyRow (j * 4^c * uStar)`.
5. `theorem perturb_delta (L r) (hL : 6 ≤ L) : (4^(r+3^L) - 4^r)/3^(L+1) ≡ (4^r % 3^6) * (log₃ 4 / 3) [MOD 3^6]` — the 64-entry D1 table.
6. `theorem spine_tail (c L i) (hc : c ∈ {0,1,4}) (hL : 5 ≤ L) (hi : i ≤ L-1) : digit3 (4^(c+3^L)) (L+1+i) = digit3 (4^c * (log₃ 4 / 3)) i`.

## REFUTATION SELF-AUDIT
Not #1/#4: no window/table claims — LAW 2 is per-m closed form, and the data EXPLAINS why fixed
widths die (perfect binary tree). Not #2: no copied-roof cut assumed. Not #3: no signed/centered
exponent tricks (u\* enters via 4^(3^L) exactly). Not #5: no survivor-family infinitude claimed —
the ρ-growth table is the honest obstruction. Not #6/#7: no conclusion smuggled; the residual
(multiples of u\* vs Cantor set) is named, not assumed. All computations two-method verified.
