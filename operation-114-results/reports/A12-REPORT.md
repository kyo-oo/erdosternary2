# A12 — OPERATION 114 — DIVISION A, SEAT 12 — SIMULTANEOUS CANCELLATION ACROSS MULTIPLE CHARTS

Seat thesis: one exponent K lives in MULTIPLE charts (a,s,j), a + 3^s·j = K, 4^a < 3^{s+1};
every chart gives a different spine observation of the SAME physical X = 4^K. This seat maps
the complete chart structure of a general K, derives the overlaid constraint lattice that
quiet X forces at every chart simultaneously, answers THE KILL QUESTION (can the overlaid
constraints of one K be jointly unsatisfiable?), and quantifies exactly how much the lower
charts prune. Answer: **the overlay is logically equivalent to the top chart alone; lower
charts never add killing power; the overlaid system is satisfiable for a 12.3%-density class
R at every scale checked; the war's irreducible content is the tail beyond row 2s_t+2.**

**Workspace honesty note (VERIFIED).** `/home/z/my-project/operation-114/OPERATION-114-FULL-BRIEF.md`
and `tools/verify_spine.py` do NOT exist on this sandbox (same situation banked by B06/B08/B10).
Used instead: `brief/BOSS-BRIEF-VERBATIM.md` (the operation order with acceptance conditions §6,
verbatim) + `SHARED-CONTEXT.md` + `tools/ustar.py`, whose self-test was re-run at seat start:
**ALL TOOLKIT RECEIPTS PASS** (u* mod 3^20 = 235352482; digit list; exp₃(3u*) = 4 mod 3^40;
Theorems I/II spot checks incl. improper charts; Theorem-III witness quiet_depth = 24).
Sibling intel read: `reports/B10.md` (canonical-chart domination) in full; A11's banked work
logs `reports/work/A11/part{1,2}_log.txt` (A11.md itself absent — logs used as census ground
truth for cross-validation). Everything below was re-derived and re-computed independently.

Scripts (all self-contained): `reports/work/A12/{a12_lib,a12_part1,a12_part2,a12_part3,
a12_part4,a12_part5,a12_addendum}.py`; raw logs `part{1..5}_log.txt`, `addendum_log.txt`.
Engine: python3 exact big-int. **Grand total > 2.5·10^6 named machine checks (counts itemized per part
below), 0 violations.**

---

## 1. EXACT PROPOSED THEOREMS

Throughout K ≥ 1, X = 4^K, d_p(X) = (X // 3^p) % 3, quiet(X) := all digits ∈ {0,1},
A_s := max{a ≥ 0 : 4^a < 3^{s+1}}, u* = log 4 / 3 ∈ Z₃ (banked). A **chart** of K at level
s ≥ 1 is (s, a, j) with a = K mod 3^s ≤ A_s, j = ⌊K/3^s⌋ ≥ 1 (proper iff 3 ∤ j); the
**socket** of a chart is X_s := 4^a·j·u* ∈ Z₃ with digits L^{(s)}_i := d_i(X_s); e_0^{(s)} := 2
if 3 ∤ j_s else 0. The **chart certificate** is
C_s :≡ [quiet(4^{a_s})] ∧ [L^{(s)}_i ≠ 2 ∀ 0 ≤ i ≤ s] ∧ [(L^{(s)}_{s+1} + e_0^{(s)}) mod 3 ≠ 2].

**THEOREM A12-A (complete chart structure of a general K).**
(a) At most one chart per level; chart levels ⊆ [1, ⌊log₃K⌋]; level s is a chart iff
K mod 3^s ≤ A_s, and then a = K mod 3^s, j = ⌊K/3^s⌋ (closed form).
(b) S(K) ≠ ∅ whenever K ≢ 2 (mod 3) (level-1 chart: a = K mod 3 ∈ {0,1} = A_1).
(c) The **top chart** (maximal level s_t) is always proper, and absorbing the next ternary
digit of j_t is illegal: a_t + 3^{s_t}·(j_t mod 3) > A_{s_t+1}.
(d) Every improper chart self-extends with the same anchor: 3 | j_s ⟹ (s+1, a_s, j_s/3) is a chart.
(e) **Nesting recursion** (consecutive chart levels s < s', Δ := j_s mod 3^{s'−s}):
**a_{s'} = a_s + 3^s·Δ, j_{s'} = ⌊j_s / 3^{s'−s}⌋** (equivalently downward j_s = 3^{s'−s}·j_{s'} + Δ,
a_s = a_{s'} − 3^s·Δ; at consecutive integer levels a_{s+1} = a_s + 3^s·(j_s mod 3),
j_{s+1} = ⌊j_s/3⌋ — the digit-exchange generator σ_δ of B10; the mandate's "a → 3a + (j mod 3)"
is this law's downward quotient form j → 3j + δ with δ the absorbed ternary digit of K).

**THEOREM A12-B (the overlaid constraint lattice).** Fix K with S(K) ≠ ∅.
(i) Chart s reads physical row p as: **anchor** digit d_p(4^{a_s}) for 0 ≤ p ≤ s; **spine**
(socket) digit L^{(s)}_{p−s−1} for s+1 ≤ p ≤ 2s+1; **boundary** (L^{(s)}_{s+1} + e_0^{(s)}) mod 3
at p = 2s+2; **state-coupled tail** beyond. Every read equals d_p(X) exactly.
(ii) **C_s ⟺ rows 0..2s+2 of X are {0,1}-clean.**
(iii) **The five identity laws** (for chart levels s < s', all rows p of the lower chart's
range [0, 2s+2] — where the higher chart reads only anchor (p ≤ s') or spine (s'+1 ≤ p ≤ 2s'+1)):
- (A,A) d_p(4^{a_s}) = d_p(4^{a_{s'}});
- (S,A) L^{(s)}_{p−s−1} = d_p(4^{a_{s'}}) — the anchor-spine bridge: a higher chart's ANCHOR
  block is a lower chart's LINEAR WINDOW;
- (S,S) L^{(s)}_{p−s−1} = L^{(s')}_{p−s'−1};
- (B,A) (L^{(s)}_{s+1} + e_0) mod 3 = d_{2s+2}(4^{a_{s'}});
- (B,S) **boundary-linearization**: (L^{(s)}_{s+1} + e_0^{(s)}) mod 3 = L^{(s')}_{2s+1−s'} —
  the nonlinear reversal of a lower chart is an ordinary linear digit of a higher socket.
All five are exact identities between finite anchor integers and socket 3-adic integers
(both sides = d_p(X)); they are generated algebraically by the covariance law
X_{s'} = 4^{a_{s'}−a_s}(X_s − 4^{a_s}Δ·u*)/3^{s'−s} (B10-B/E, re-derived and re-verified).

**THEOREM A12-C (domination — the kill question answered).**
(i) For every K: **∧_{s∈S(K)} C_s ⟺ C_{s_t}** — the overlaid constraint system of ALL charts
of one K is logically equivalent to the top chart's certificate alone. Lower charts never add
killing power: every row any chart can read lies in [0, 2s_t+2], which the top chart reads in
full; no chart ever sees a 2 that the top chart misses.
(ii) **Escape absorption:** every lower-chart ESCAPE (boundary 2 = physical 2 at row 2s+2 <
2s_t+2) is simultaneously a top-chart ANCHOR-2 (if 2s+2 ≤ s_t) or top-chart SOCKET-2 (if
s_t+1 ≤ 2s+2 ≤ 2s_t+1); the top chart's own boundary row 2s_t+2 is the ONLY reversal of the
whole overlay not re-read linearly by a higher chart.
(iii) **No joint unsatisfiability:** the overlaid system is satisfiable exactly on
R := {K : rows 0..2s_t+2 of X clean}, a nonempty class at every scale checked (12,304 members
in [5,10^5], 123,012 in [5,10^6]; minimal member K = 4, whose tail is also clean). Minimal
unsatisfiable cores are the singletons {row r}, r = qd(4^K) ≤ 2s_t+2 — **no unsatisfiable core
ever spans two charts**; the simultaneous S/C-cancellation structure forced at every chart
boundary is a satisfiable read of ONE composite object (anchor digits ⊕ top-socket digits).
(iv) Consequently the entire chart-reachable content of the war is the canonical single-chart
system (B10's canonical chart, now as a constraint-system reduction):
[quiet(4^{a_t})] ∧ [X_{s_t} clean on digits 0..s_t] ∧ [L^{(s_t)}_{s_t+1} ≠ 0] ⊕ tail ≥ 2s_t+3.

**COROLLARY A12-D (correction linearization — scope cut for Attack PI).** For chart levels
s < s' and rows p ∈ [2s+3, 2s'+2] (the lower chart's TAIL zone ∩ the higher chart's readable
zone): the lower chart's state-coupled two-stream reading of row p coincides with the higher
chart's anchor/linear reading — the nonlinear correction of a lower chart is EXACTLY LINEAR
when read from a higher chart, on the whole overlap. (From A12-B(i) + B10's banked full-length
two-stream reconstruction receipt.) Hence the correction field Δ_i is genuinely open only on
rows ≥ 2s_t+3 — beyond every chart of K.

---

## 2. NEW MATHEMATICAL OPERATION / CONSTRUCTION

The **overlaid constraint lattice** L(K): the poset of pairs (s, p), s ∈ S(K), p ∈ [0, 2s+2],
ordered by shared physical row; each equivalence class (a row) carries the multiset of chart
readings with their types (A/S/B), and the compatibility relations are the five identity laws
of A12-B(iii). The lattice collapses: L(K) ≅ the row set [0, 2s_t+2] with readings inherited
from the top chart. This is the exact sense in which "simultaneity is an illusion": all
charts' constraints are reads of one composite object (finite anchor 4^{a_t} ⊕ top socket
X_{s_t}), and the simultaneous boundary-type pattern (S/C at every chart) is that object's
digit string.

---

## 3. FULL DERIVATION (every step)

**D1 (chart existence/uniqueness, closed form).** If a + 3^s·j = K with 0 ≤ a ≤ A_s, then
a < 3^s (A_s < 3^s for all s ≥ 1 since A_s ≈ 0.79(s+1), A_1 = 1 < 3), so a ≡ K (mod 3^s) with
both in [0, 3^s) forces a = K mod 3^s and j = ⌊K/3^s⌋; j ≥ 1 ⟺ 3^s ≤ K. So chart levels lie in
[1, ⌊log₃K⌋], at most one chart per level, and level s is a chart iff K mod 3^s ≤ A_s.
**D2 (existence laws).** K ≢ 2 (mod 3) ⟹ a_1 ∈ {0,1} ≤ A_1 = 1: chart at s = 1 (K ≥ 3).
K ≡ 2 (mod 3) ⟹ every a_s ≡ 2 (mod 3), so a_s ∈ {2,5,8,…}; level s ≥ 2 is a chart iff
K mod 3^s ≤ A_s (e.g. K = 11 → chart (2,2,1)); chart-empty ⟺ blocked at every level.
**D3 (nesting/improper/top).** a_{s'} = K mod 3^{s'} = (K mod 3^s) + 3^s·(⌊K/3^s⌋ mod 3^{s'−s})
= a_s + 3^s·Δ, and j_{s'} = ⌊j_s/3^{s'−s}⌋ (digit absorption; cocycle as in B10). 3 | j_s ⟹
K = a_s + 3^{s+1}(j_s/3) ⟹ a_{s+1} = a_s ≤ A_{s+1}: improper charts self-extend upward with
unchanged anchor. If the top were improper, level s_t+1 would be a chart — contradiction;
if a_t + 3^{s_t}(j_t mod 3) ≤ A_{s_t+1} the same, so absorption at the top is illegal.
**D4 (reading zones — exact).** 4^K = 4^{a_s} + 3^{s+1}G_s with 4^{a_s} < 3^{s+1}: disjoint
supports ⟹ rows 0..s of X = digits of 4^{a_s} (B10's anchor-block iso). Theorem I (banked,
Lean): rows s+1..2s+1 = L^{(s)}_0..L^{(s)}_s. Theorem II with the B04/A11 e_0 refinement:
row 2s+2 = (L^{(s)}_{s+1} + e_0^{(s)}) mod 3 (e_0 = 2 ⟺ 3 ∤ j — verified here on all 41,019
improper + 82,086 proper charts, 0 violations). So each read = d_p(X).
**D5 (certificate equivalence).** C_s's three clauses are rows 0..s, s+1..2s+1, row 2s+2
clean respectively; total: rows 0..2s+2 clean.
**D6 (identities).** Two readings of the same row both equal d_p(X) (D4). Zone arithmetic:
for s < s' and p ≤ 2s+2 < 2s'+2 the higher chart reads anchor (p ≤ s') or spine
(s'+1 ≤ p ≤ 2s'+1) — never boundary; the lower chart reads A/S/B — giving exactly the five
cell types (A,A), (S,A), (S,S), (B,A), (B,S) (census below; both regimes s' ≤ 2s and
s' > 2s occur massively). Covariance: X_s − 4^{a_s}Δu* = 4^{a_s}(j_s − Δ)u* =
3^{s'−s}·4^{a_s}j_{s'}u*, so 4^{a_{s'}−a_s}·(X_s − 4^{a_s}Δu*)/3^{s'−s} = 4^{a_{s'}}j_{s'}u*
= X_{s'} — an exact identity in Z₃ generating the digit identities.
**D7 (domination).** Ranges nest: s ≤ s_t ⟹ [0, 2s+2] ⊆ [0, 2s_t+2]. By D5, ∧_s C_s ⟺ every
row of [0, 2s_t+2] clean ⟺ C_{s_t}. Escape absorption: for s < s_t, 2s+2 < 2s_t+2, so the top
reads row 2s+2 (anchor digit if 2s+2 ≤ s_t, socket digit if s_t+1 ≤ 2s+2 ≤ 2s_t+1 — the latter
always when 2s+2 > s_t); a lower ESCAPE is that same physical 2. **D8 (kill question).**
The overlay = row-local constraints on [0, 2s_t+2] + identities that hold unconditionally ⟹
satisfiability ⟺ K ∈ R; R ≠ ∅ at every scale checked (and contains K = 4); minimal unsat
cores are single rows; no cross-chart contradiction exists. The residual war = the tail
beyond 2s_t+2 (Corollary A12-D sharpens: also every chart's nonlinear correction zone
collapses into the top chart's linear window up to row 2s_t+2).

---

## 4. MACHINE VERIFICATION (receipts; verbatim from logs)

**Part 1 — structure (0 violations):**
```
R1. A_s (s=1..24) vs A11 banked table: mismatches: []
    sigma(s) vs B10 banked {1:3,2:11,3:34,4:102,5:306,6:919,7:2759,8:8279}: mismatches: []
R2. CENSUS [5,1e5]: charts: 123105 (B10: 123105) | improper: 41019 (B10: 41019)
    chart-empty K's: 22084 (B10: 22084) | all chart-empty are K=2 mod 3: True
    charts-per-K histogram: {0: 22084, 1: 47768, 2: 20098, 3: 6700, 4: 2233, 5: 744,
                             6: 248, 7: 81, 8: 28, 9: 10, 10: 2}   (== B10 exactly)
R3. NESTING (all chart-level pairs): pairs checked: 67691 | violations: 0
    improper self-extension: 41019/41019 | top proper: improper tops: 0
    top absorption illegal: violations: 0 | j_s = floor(K/3^s), a_s = K mod 3^s: violations: 0
R4. chart list, second method (brute (a,s) enumeration, K in [4,2000]): 1997 checked, 0 mismatches
R5. C* = 1.231405 | measured E[#charts] [5,1e5] = 1.231099   (A11 identical)
R6. chart-empty K with K != 2 mod 3: 0 | K != 2 mod 3 with no charts: 0
```

**Part 2 — the overlaid lattice, [5,10^5] (0 violations):**
```
A. PER-CHART FULL-RANGE VERIFICATION: charts verified: 123105 (multi-chart charts: 75337)
   reading != physical digit violations (Thm I/II + anchor): 0
   certificate(socket-side) <=> rows 0..2s+2 clean violations: 0
   boundary census over all charts: ESCAPE 41046 | SUPPRESS 41009 | CANCEL 41050  (≈ uniform thirds)
B. PAIR IDENTITY LATTICE: pairs: 67691 | row-cells checked: 430709 | identity violations: 0
   cell-type census: (A,A) 181509 | (B,A) 6942 | (B,S) 60749 | (S,A) 97842 | (S,S) 83667
   covariance X_{s'} = 4^{a'-a}(X_s - 4^a*D*u*)/3^t: pairs 67691 | violations: 0
   ESCAPE events at non-top boundaries (pair-level): 20341 | not absorbed by top: 0
C. SET EQUALITY (the kill question): |top cert passes| = 12304 | all charts pass| = 12304
   |rows 0..2s_t+2 clean| = 12304 (A11 R: 12304) | top==all: True | top==physical: True
   survivors of top sieve pruned by lower charts: 0 | survivors of all-but-top pruned by top: 0
```
Exhibit (K = 30, charts (1,0,10) and top (3,3,1)) — the same physical digits, two chart reads:
```
row | chart s=1 | chart s=3 | physical     (row 3: chart 1's SOCKET-2 == chart 3's ANCHOR-2
  0 |   A1      |   A1      |   1           of 4^3=2101_3 — the S-A bridge on a kill row;
  2 |   S1      |   A1      |   1           row 4: chart 1's BOUNDARY B1 == chart 3's SPINE S1
  3 |   S2      |   A2      |   2           — the B-S boundary-linearization)
  4 |   B1      |   S1      |   1
```

**Part 3 — kill question on [5,10^6] (0 violations; every classification cross-checked
socket-side, i.e. WITHOUT computing 4^K, against the physical side):**
```
A. KILL-MODE CENSUS [5,1e6] (999996 K): EMPTY 220835 (0.22084) | ANCHOR 150148 (0.15015)
   WSOCK 442428 (0.44243) | WESC 63573 (0.06357) | TAIL(R) 123012 (0.12301)
   classification cross-checks vs socket/anchor arithmetic: violations: 0
   (A11 [5,1e5] correspondence: EMPTY+ANCHOR = ROW1-with-charts + ANCHOR + chart-empty;
    R = 12304 exactly reproduced)
B. R-DENSITY BY BLOCK (chart-bearing K): L=7: 0.15669 | L=8: 0.15777 | L=9: 0.15803
   L=10: 0.15793 | L=11: 0.15787 | L=12: 0.15787   (converged; 0.15787*0.77917 = 0.12301 of all K)
C. R-RATE BY TOP LEVEL: s_t=1: 0.2351 (402682 K) | 2: 0.0988 | 3: 0.0494 | 4: 0.0329
   5: 0.0262 | 6: 0.0139 | 7: 0.0066 | 8: 0.0037 | 9..12: 0.0000
D. TAIL GAP (qd - (2s_t+3)) over R: gap 0: 42375, 1: 26888, 2: 17907, 3: 11931, ...
   ratio ≈ 2/3 per extra row; max gap 28; R-members at qd cap 96: 0
E. DEEP CHAMPIONS: K=124984 qd=36, FOUR charts [(1,1,41661,i),(2,1,13887,i),(3,1,4629,i),
   (4,1,1543,p)] — all certificates pass, boundary types [S,C,S,C];
   K=794820 qd=33 | K=160617 qd=32 | K=161931 qd=31 | two-chart champions K=388863, K=149887 qd=29
F. SIEVE CASCADE (chart-bearing K): P(anchor kill) = 0.1927 | P(window kill | anchor clean)
   = 0.80444 | P(R) = 0.15788 | WSOCK:WESC = 442428:63573 (≈7:1 — the reversal itself
   kills only 6.4% of all K)
```

**Part 4 — witnesses, champions, KBIG, G-window-lock (0 violations):**
```
K=4: chart (1,1,1) | certificate PASSES | boundary S | 4^4 = 256 = 100111_3 fully quiet
     -> the overlay's minimal SATISFIABILITY witness (paid exception).
K=124984 (champion, 4 charts): certificates [T,T,T,T] | qd=36 | 2s_t+2=10 | 6 pairs,
     38 cells, 0 violations | boundary types [S,C,S,C].
K=166: single chart (1,1,55) | qd=15 | certificate passes (B10's in-range champion).
K=398808318 (Thm-III witness): chart family = SINGLE chart (0,1,132936106); qd=24 (banked);
     boundary C; R-member. (B10's demo mentions a 12-step σ-orbit for this witness; under the
     anchor cap a_s ≤ A_s only level 1 is a chart — levels 2..7 have a_s = 3,12,39,120,120,120
     > A_s — so the CHART family is a singleton, verified: the overlay is trivial and the
     delayed kill at row 24 is pure tail, consistent with Theorem III.)
KBIG = 247 + 3^320*5: 12 charts — (1,1,j1,p), (5,4,j5,p), (311..319, 247, ·, improper),
     TOP (320, 247, 5, proper); mode ANCHOR: qd(4^247)=8 kills (247 ∉ {0,1,4}, banked census);
     66 pairs, 28550 cells, 0 violations; covariance 66/66; anchor-block iso
     4^KBIG ≡ 4^247 (mod 3^321) verified. THE KILL ROW 8 IS READ THREE WAYS: anchor-2 by the
     ten 247-charts, SOCKET-2 (L_2 of X_5) by chart s=5, and it lies beyond chart s=1's range.
VI. G_t WINDOW-LOCK on ALL 12304 R-members [5,1e5]: qd(4^K) = s_t+1+clean_depth(G_t),
    G_t = (4^K - 4^{a_t})/3^{s_t+1}: violations 0  (B10's first-event formula re-verified).
VII. SIMULTANEOUS SOCKET CLEANNESS on R: 2838 multi-chart R-members, 6484 charts, ALL sockets
     window-clean: violations 0 (forced by domination, verified socket-side).
     socket margin (first socket-2 index - (s+1)): mean 2.078, max 20.
```

**Part 5 — second methods (0 violations):**
```
A. LITERAL EXPANSION 4^K vs modular digits: K in {10,11,12,18,30,166,247,124984,794820,
   160617,388863,149887}: all digits[0..39] equal, qd equal (champion qd 36/33/32/29/29 confirmed).
B. ESCAPE-ABSORPTION SPLIT ([5,1e5], chart-level events): 14949 non-top boundary ESCAPEs =
   45 absorbed as top ANCHOR-2 + 14904 as top SOCKET-2; not equal 2: 0.
C. BOUNDARY-LINEARIZATION as explicit two-socket law
   (L^{(s)}_{s+1}+e0) mod 3 == L^{(s')}_{2s+1-s'}: 60749 checks, 0 violations.
D. ZONE REGIMES: 48207 pairs with s' <= 2s (S-S overlap) | 19484 pairs with s' > 2s (pure S-A).
ADDENDUM: R top-boundary split: SUPPRESSION 5944 | CANCELLATION 6360 | ESCAPE 0 (forced);
   R-rate single-chart K 0.1982 vs multi-chart K 0.0941 (both = the same per-top-level decay,
   no interaction term — domination); E[#charts] = 1.2311 vs C* = 1.2314.
```

**Load-bearing claims, double-covered:** every identity checked by ≥ 2 independent methods
(socket arithmetic vs physical pow; plus covariance as a third for S-S/covariance); the chart
lists by brute-force enumeration; champions/qd by literal expansion; R-membership by socket-only
vs pow-only set equality; census by exact reproduction of B10/A11's independently computed numbers.

---

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN ARGUMENT

1. **"A lower chart kills where the top is clean"** — impossible by D7; searched exhaustively:
   430,709 lattice cells on [5,10^5] plus the full [5,10^6] classification (779,161
   chart-bearing K, every one socket-cross-checked): ZERO counterexamples. Lower charts prune
   exactly 0 of the top sieve's survivors (set equality, 12,304 = 12,304 = 12,304).
2. **"The overlaid system is jointly unsatisfiable for some K"** — refuted in range by 123,012
   simultaneous satisfiability witnesses in [5,10^6] (every R-member satisfies EVERY chart
   constraint at once, socket-side verified); minimal member K = 4 satisfies everything and is
   fully quiet. The honest scope: satisfiability is checked, not proven for all K (see §6).
3. **"An improper top / failed self-extension / legal top absorption"** — 0 occurrences in
   123,105 charts (and impossible by D3).
4. **"e_0 = 2 ⟺ 3 ∤ j fails on some improper chart"** — 41,019 improper charts verified, 0
   violations.
5. **"The chart list is incomplete/wrong"** — brute-force second method, K ∈ [4,2000], 0
   mismatches; census reproduces B10/A11 exactly.
6. **Edge cases fired:** K = 4 (cap-edge chart, paid exception); K ≡ 2 (mod 3) with charts
   (anchor 4^2 = 121₃ kills at row 1 — folded into ANCHOR mode; EMPTY class = 22,084 all ≡ 2
   mod 3); improper chains (KBIG's 9-deep improper chain 311→319); both zone regimes (s' ≤ 2s
   and s' > 2s); the Theorem-III witness (single-chart family — its delayed kill is pure tail,
   consistent with Theorem III); qd cap (no R-member reached it).
7. **Cross-seat consistency:** A-table, sigma-table, C*, census, R = 12,304, kill-mode totals,
   per-level R-rates all reproduce A11/B10's banked numbers independently.

---

## 6. WEAKEST REMAINING ASSUMPTIONS (labeled precisely)

1. **The domination theorem is only as strong as Theorems I & II** (banked, Lean-verified;
   re-verified here on every chart in range — 123,105 + KBIG + witnesses, 0 violations). This
   is the campaign's foundation, not a new assumption of this seat.
2. **"R ≠ ∅ at every scale" is finite evidence** — 123,012 witnesses to 10^6, densities
   converged per block (0.15787 chart-bearing); NO universal claim is made from it. The
   theorem "the overlay is satisfiable ⟺ K ∈ R" is unconditional; the nonemptiness of R at
   unbounded scale is not.
3. **Anchor-kill classification** uses the banked census quiet(4^a) ⟺ a ∈ {0,1,4} for a ≤ 400;
   every top anchor in my sweeps satisfies a_t ≤ 400 (a_t ≤ 10 on [5,10^6]; a_t = 247 for KBIG).
4. **qd cap 96** on R-members (no member hit it; max observed qd = 36).
5. **"Canonical = top chart" inherits B10's scope**: domination is within the chart class
   (a,s,j)-reparametrizations; a NON-chart coordinate system outside this class is not
   excluded (outside this seat's remit, as in B10).
6. Corollary A12-D leans on B10's banked full-length two-stream reconstruction receipt (358
   charts, K ≤ 300) for the tail-read half; the linear-read half is verified here universally
   in range.

---

## 7. CONTRIBUTION TO THE TARGET ( ∀K ≥ 5, ∃p: d_p(4^K) = 2 )

- **Negative (killing-power audit, exact):** the multi-chart overlay CANNOT be the killing
  mechanism — ATTACK INFINITY's chart-version ("different GST coordinates of the same K are
  jointly incompatible") is FALSE for chart coordinates: the overlay ≡ the top chart alone,
  satisfiable on a 12.3%-density class. This closes off an entire family of hoped-for
  contradictions and certifies B10's canonical-chart reduction as a constraint-system theorem.
- **Positive (scope reduction for the whole campaign):** (i) the war's chart-reachable content
  is the single canonical system [quiet(4^{a_t})] ∧ [X_{s_t} window-clean]; (ii) via
  Corollary A12-D, the nonlinear correction field Δ of ANY chart is exactly linear up to row
  2s_t+2 — the genuinely open zone for Attack PI shrinks to rows ≥ 2s_t+3 (the tail, where
  the Theorem-III family lives); (iii) the exact residual handed forward is the R-class
  (12.30% of all K; per-level rates and block densities banked above), whose kill requires the
  G_t/socket program (C11b-genus) — on R, ALL sockets of K are simultaneously window-clean
  (perfect correlation, 6,484 charts verified), so socket-side multi-chart sieves also gain
  nothing; (iv) new exact two-object laws ((S,A) anchor-spine bridge, (B,S)
  boundary-linearization, (B,A) boundary-anchor) usable by other seats as bridges between the
  finite-anchor world and the socket world.
- **Quantified kill budget (for J-synthesis):** of all K in [5,10^6]: 22.1% die outside charts
  (row-1 law), 15.0% by dirty top anchor, 44.2% by a top-chart SOCKET-2 (pure linear kill),
  6.4% by the top-chart ESCAPE reversal (the only kills the nonlinear boundary itself
  creates), 12.3% survive every chart (R) and must die in the tail.

**Status labels:** A12-A DERIVED+VERIFIED (STRONG, structure); A12-B DERIVED+VERIFIED (STRONG,
lattice + 5 identity laws, 430,709 cells / 0 violations, 2–3 methods each); A12-C DERIVED+
VERIFIED (STRONG — domination is a theorem from banked Theorems I–II + nesting; kill question
answered NO with 123,012 satisfiability witnesses in range); A12-D derived from banked B10
receipt + verified linear half. No joint-unsat core exists in range; residual = SOCKET/TAIL.

**VERDICT: STRONG (structural).** The simultaneous-cancellation overlay is completely mapped,
exactly equivalent to the top chart, provably never jointly unsatisfiable in the chart class,
and quantified to 10^6 with zero violations anywhere — the war's irreducible core is confirmed
(in constraint-system form) to be the state-coupled tail beyond row 2s_t+2 of the top chart,
i.e. the canonical GST-integer problem 4^{a_t}Q_{s_t}(j_t) not Cantor-clean.

## 8. LEAN DEPENDENCIES (banked modules/statements this builds on)

- Theorems I & II (exact spine; exact nonlinear boundary with the e_0 = 2 ⟺ 3∤j refinement,
  B04/A11) — the reading laws; Theorem III (delayed cancellation) — witness framing.
- B10's digit-exchange groupoid / orbit theorem (σ_t, cocycle, top-chart properness,
  coverage), GST covariance law, anchor-block iso, canonical chart, first-event formula
  (qd = s_t + 1 + clean_depth(G_t) for clean anchors), two-stream full-length reconstruction.
- B08's socket covariance (re-derived here as X_{s'} = 4^{a'−a}(X_s − 4^aΔu*)/3^t).
- Toolkit u* (mod-3^N series, banked receipts re-run: ALL PASS); LTE (v₃(4^{3^s}−1) = s+1).
- No HFTAIL, no sorry/admit/axiom-as-verified, no GhostRay, no victory claim on finite
  computation; acceptance conditions §6 respected (the negative result — "the overlay cannot
  kill" — is stated as a theorem of the chart class, with in-range verification only where
  universal proof is absent, namely R ≠ ∅ at unbounded scale).
