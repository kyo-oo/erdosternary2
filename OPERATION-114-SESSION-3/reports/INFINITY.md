# INFINITY — Exact intersection analysis of the derivable constraint families for Quiet(4^K)

Seat INFINITY, operation-114, wave 3. Working directory: `operation-114/wave-3/INFINITY/`.
All code is in that directory; every number quoted below was produced by it (python3 -I).

Target: for every integer K >= 5 the ternary expansion of 4^K contains a digit 2.
Notation: d_p(x) = (x // 3^p) % 3; Quiet(x) :<=> d_p(x) != 2 for all p; alpha = log_3(4);
n(K) = floor(K alpha), so 4^K has n(K)+1 digits and 3^{n(K)} <= 4^K < 3^{n(K)+1};
x_K := 4^K / 3^{n(K)} = 3^{frac(K alpha)} in [1,3).
first2(K) := min{p : d_p(4^K) = 2} (= n(K)+1 if Quiet(4^K)); D_top(K) := max{m <= n(K)+1 : top m digits quiet} (= n(K)+1 if Quiet).
"Counterexample" = integer K >= 5 with Quiet(4^K). Labels: PROVED / VERIFIED / EVIDENCE / CONJECTURED.

---

## 1. Exact proposed theorems (all hypotheses named)

**Theorem A (low-end family; 3-adic structure).** [PROVED, using the free-choice theorem as established background]
For P >= 1 let A_P(K) :<=> d_p(4^K) in {0,1} for all p < P ("low P digits quiet").
(A1) A_P(K) depends only on K mod 3^{P-1}; the set R_P of surviving residue classes has |R_P| = 2^{P-1}; hence
    {K in Z_{>=0} : A_P(K)} has natural density exactly (2/3)^{P-1}.
(A2) A_2(K) <=> K not= 2 (mod 3). (The "K = 2 mod 3 is impossible" constraint is A_2.)
(A3) R_inf := {x in Z_3 : all 3-adic digits of exp(x log 4) lie in {0,1}} (log 4 = 3u* in 3Z_3) is a nonempty
    compact perfect subset of Z_3 homeomorphic to {0,1}^N; it contains 0, 1, 4; it meets each of the 2^{P-1}
    classes r + 3^{P-1} Z_3 (r in R_P) and exactly two of the three classes mod 3^P above each.
(A4) For K in Z_{>=0}:  K in R_inf  <=>  Quiet(4^K).  Hence  (intersection over all P of A_P) = {0,1,4} + counterexamples.

**Theorem B (top-digit family; archimedean structure).** [PROVED except the orbit question, which is OPEN]
For m >= 1 let T_m(K) :<=> the top m ternary digits of 4^K lie in {0,1}, i.e. floor(x_K 3^{m-1}) is quiet.
(B1) T_m(K) <=> frac(K alpha) in B_m, where B_m is the finite union of half-open intervals
    [log_3(N/3^{m-1}), log_3((N+1)/3^{m-1})) over quiet N in [3^{m-1}, 2 3^{m-1}) (2^{m-1} intervals). B_m is Jordan measurable,
    B_1 > B_2 > ..., and its Lebesgue measure delta_m = (1/ln 3) sum_N ln((N+1)/N) satisfies
    ((2/3)^{m-1} (1 - 3^{1-m}/2))/ln 3  <=  delta_m  <=  (2/3)^{m-1}/ln 3.
    delta_1 = log_3 2 = 0.630930, delta_2 = 0.464974, delta_5 = 0.146425, delta_10 = 0.019332, delta_15 = 0.002546, delta_20 = 0.000335.
(B2) alpha = log_3 4 is transcendental (Gelfond-Schneider), hence {frac(K alpha)} is equidistributed (Weyl), hence
    {K : T_m(K)} has natural density exactly delta_m, for every fixed m.
(B3) C := intersection over m of B_m = {f in [0,1) : 3^f has no ternary digit 2} = log_3(1 + K), where
    K = {sum eps_i 3^{-i} : eps_i in {0,1}} is the {0,1}-digit Cantor set. C is compact, perfect, of Lebesgue measure 0,
    with Hausdorff dimension log 2 / log 3.
(B4) For K in Z_{>=0}:  [T_m(K) for all m]  <=>  frac(K alpha) in C  <=>  Quiet(4^K).
    So the set of integers satisfying ALL top-digit constraints is exactly {0,1,4} + counterexamples. The orbit {K alpha}
    does meet C (at K = 0, 1, 4: x_0 = 1 = 1_3, x_1 = 4/3 = 1.1_3, x_4 = 256/81 = 1.00111_3). Whether it meets C at any
    K >= 5 is OPEN and is *the same problem*. Equidistribution decides nothing about C because lambda(C) = 0.

**Theorem C (finite subfamilies are jointly compatible, with positive density).** [PROVED]
For all P, m >= 1 the set {K in Z_{>=0} : A_P(K) and T_m(K)} has natural density (2/3)^{P-1} * delta_m > 0; in
particular it is infinite, and remains infinite after deleting K in {0,..,4}. Consequently NO finite collection of
low-end and top-digit conditions derivable from Quiet(4^K) is contradictory for integers K >= 5: every finite
subfamily of {A_P}_P + {T_m}_m holds for a set of integers K >= 5 of positive density.

**Theorem D (the proposed intersection theorem, restricted to derivable constraints, IS the target).** [PROVED]
Let A = {A_P : P >= 1} + {T_m : m >= 1}. Then  (intersection of all members of A) = {K in Z_{>=0} : Quiet(4^K)}.
The same equality holds for the low family alone and for the top family alone. Therefore
    "intersection over lambda in A of A_lambda(K) = empty for K >= 5"   <=>   target.
The attack, as specified, is a reformulation and not a reduction, unless a constraint that is not a digit-position
condition is added (see Section 5: every constraint derivable from "N = 4^K is quiet" beyond the digit positions is vacuous).

**Theorem E (coupling statement and its equivalence).** [PROVED]
For every integer K >= 0:  Quiet(4^K) <=> first2(K) = n(K)+1 <=> D_top(K) = n(K)+1 <=> first2(K) + D_top(K) > n(K)
(when not quiet, first2 + D_top <= n(K)).
Hence the target <=>  "for all K >= 5: first2(K) + D_top(K) <= n(K)" (the two ends never meet)
<=> "R_inf contains no natural number other than 0, 1, 4"
<=> "no K >= 5 has frac(K alpha) in C". Each is the problem of controlling ~1.262 K digits; known theory controls
O(log K) of them (Theorem B2 needs delta_m >> 1/N, i.e. m << log_{3/2} N for exponents K <= N; Theorem A removes only
one third of the surviving classes per column and never empties the set).

**Corollary (no finite coupling exists).** [PROVED, from Theorem C] There is no pair (P, m) with
A_P(K) => not T_m(K) for all integers K >= 5, and no finite implication of that shape with several constraints.

---

## 2. Full derivations / proofs

**Lemma 0 (period).** For P >= 1, 4^{3^{P-1}} = 1 (mod 3^P) and the order of 4 mod 3^P is exactly 3^{P-1}.
Proof: v_3(4^t - 1) = v_3(4-1) + v_3(t) = 1 + v_3(t) (LTE, valid for t odd: 4 = 1+3 with 3 | 4-1). With t = 3^{P-1}
we get v_3 = P; with t = 3^{P-2} we get P-1; the order divides 3^{P-1} and is a power of 3 (it divides 3^{P-1} = phi(3^P)/2,
hence is a power of 3), so it equals 3^{P-1}. Hence 4^{K + 3^{P-1}} = 4^K (mod 3^P): the low P digits depend on K mod 3^{P-1}. ∎

**Theorem A.** (A1) By Lemma 0, A_P(K) <=> K mod 3^{P-1} in R_P; density = |R_P| / 3^{P-1}. |R_P| = 2^{P-1} is the row count
of the free-choice theorem (background); independently re-verified here for P = 1..17 (Section 3).
(A2) 4^K mod 9 in {1,4,7} according as K = 0,1,2 (mod 3); quiet 2-digit residues are {0,1,3,4}; so A_2 <=> K not= 2 (mod 3). ∎
(A3) exp and log are mutually inverse homeomorphisms between 3Z_3 and 1+3Z_3 (v_3(3) = 1 > 1/(p-1) = 1/2), so
4^x := exp(x log 4) is a continuous group homomorphism Z_3 -> 1+3Z_3 with 4^x = 4^x for integers x. The free-choice
theorem says: for each r in R_P exactly two of r, r+3^{P-1}, r+2 3^{P-1} lie in R_{P+1} (checked here at P = 12 for all
2048 classes, Section 3, and the count |R_P| = 2^{P-1} for P = 1..17, Section 3). Hence the inverse-limit tree of survivors is the full
binary tree, the branch map {0,1}^N -> R_inf is a continuous bijection from a compact space onto a Hausdorff space, i.e. a
homeomorphism, and R_inf is compact perfect. 0,1,4 in R_inf because 1, 4 = 11_3, 256 = 100111_3 are quiet. ∎
(A4) For integer K, exp(K log 4) = 4^K in Z_3 has all digits in {0,1} iff 4^K is quiet (4^K has only finitely many
nonzero digits). ∎

**Theorem B.** (B1) For x in [1,3) and m >= 1, "top m digits of x are quiet" means floor(x 3^{m-1}) in
Q_m := {N in [3^{m-1}, 2 3^{m-1}) : N quiet}; this is the interval [N/3^{m-1}, (N+1)/3^{m-1}) for such N.
x = 3^f, f in [0,1): the f-interval is [log_3(N/3^{m-1}), log_3((N+1)/3^{m-1})). Measure: sum log_3((N+1)/N).
Bounds: ln(1+1/N) in [1/N - 1/(2N^2), 1/N] and N >= 3^{m-1}, with 2^{m-1} terms. ∎
T_m(K) <=> frac(K alpha) in B_m: x_K 3^{m-1} = 4^K 3^{m-1-n(K)}; if m-1 <= n(K) its floor is the number formed by the
top m digits of 4^K; if m-1 > n(K) it is 4^K 3^{m-1-n(K)}, quiet iff 4^K is quiet, and likewise on the B_m side. ∎
(B2) If alpha were algebraic irrational then 3^alpha = 4 would be transcendental (Gelfond-Schneider), contradiction;
alpha is not rational (3^p = 4^q has no solution), so alpha is transcendental. Weyl's equidistribution theorem and
Jordan measurability of B_m give density lambda(B_m) = delta_m. ∎
(B3) B_m decreases with m; lambda(B_m) <= (2/3)^{m-1}/ln 3 -> 0, so lambda(C) = 0; C is compact as a closed subset of
[0, log_3 2] (or by continuity of f -> 3^f); it is perfect (change a far digit of 3^f). C = log_3(1+K): the numbers in
[1,2) with all digits in {0,1} are exactly 1 + sum eps_i 3^{-i}. log_3 is bi-Lipschitz on [1,2] (derivative 1/(x ln 3) in
[1/(2 ln 3), 1/ln 3]) and K satisfies the open-set condition, so dim_H C = dim_H K = log 2/log 3. ∎
(B4) T_{n(K)+1}(K) says floor(x_K 3^{n(K)}) = 4^K is quiet. Conversely quietness gives every T_m. ∎
Claim "the orbit question is open and equivalent to the target": by (B4), K satisfies all top constraints iff Quiet(4^K). ∎

**Theorem C.** Fix P, m; q = 3^{P-1}. By Lemma 0 and Theorem A,
  #{K <= N : A_P(K), T_m(K)} = sum_{r in R_P} #{j >= 0 : r + jq <= N, frac((r+jq) alpha) in B_m}.
For each r the sequence j -> frac(j (q alpha) + r alpha) is equidistributed mod 1 (Weyl; q alpha is irrational because alpha is
transcendental). Since B_m is Jordan measurable, #{j <= J : ... in B_m} = J delta_m + o(J). Summing the |R_P| = 2^{P-1}
terms: the count is N (2^{P-1}/q) delta_m + o(N) = N (2/3)^{P-1} delta_m + o(N). Positive density => infinite; deleting
K in {0,..,4} changes finitely many elements. General finite subfamilies reduce to this because A_P and T_m are nested. ∎

**Theorem D.** By Theorem A4 the intersection of the low family is Quiet; by Theorem B4 so is the top family's. ∎

**Theorem E.** The digits of 4^K are d_0..d_n, n = n(K). If some digit is 2: the lowest such is at p = first2, the highest at
n - D_top, and first2 <= n - D_top, i.e. first2 + D_top <= n. If no digit is 2: first2 = D_top = n+1. So Quiet <=> first2 + D_top > n.
The second equivalence is Theorem A4 restricted to integers; the third is Theorem B4. The quantitative statement about what
known theory controls is the content of (B2) (equidistribution gives information on B_m for exponents K <= N only when
N delta_m is of order >= 1, i.e. m <~ log_{3/2} N + O(1)) and of (A1) (A_P has density (2/3)^{P-1} > 0 for every P). ∎

**Corollary.** If A_P => not T_m held for all integers K >= 5, then {K : A_P, T_m} would be finite, contradicting Theorem C. ∎

**Vacuity of non-positional constraints (Section 5 support).** Suppose Quiet(4^K), K >= 2, and let N = sum_{i<=n} eps_i 3^i = 4^K with
eps in {0,1}. Any constraint derived from "N = 4^K" other than a digit-position constraint, e.g. N = 0 (mod 2^{2K}), the digit sum
sum eps_i = 0 (mod 2), sum eps_i (-1)^i = 0 (mod 4), is satisfied by the true digits and so cannot be incompatible with the
families A, T; moreover, with the size constraint 3^n <= N < 2 3^n the only multiple of 2^{2K} in that range is 4^K itself
(N/2^{2K} lies in (1/3, 2)), so such constraints carry no information beyond the identity N = 4^K. ∎

---

## 3. Machine verification (code, exact counts, ranges)

Scripts (all in `operation-114/wave-3/INFINITY/`), decisions by exact integer arithmetic; mpmath (>= 220 bits) only for alpha, ln 3
and the interval endpoints.

| item | code | range | result |
|---|---|---|---|
| |R_P| = 2^{P-1} | `inf_low.py survivors 17` (survivors17.txt) | P = 1..17 (3^16 = 43 046 721 classes at P = 17) | equal for every P |
| two surviving lifts per class | inline (this session) | P = 12, all 2048 classes | exactly 2 surviving lifts for all 2048 classes |
| first2(K) | `inf_low.py low 2000000 32 low.bin` | K = 0..2 000 000, cap 32 | counts per depth (table below) |
| D_top(K), cap 20 | `inf_top_fast.py top 2000000 top.bin` | K = 0..2 000 000 | integer fixed-point kernel (2^160), 220-bit constants |
| kernel correctness | `inf_top_fast.py check 5000` | K = 1..5000 | 0 mismatches vs exact big-integer top digits; 15 flagged K (all <= 15, where x_K 3^19 is an exact integer) resolved exactly |
| coupling analysis | `inf_couple.py low.bin top.bin` | K = 0..2 000 000 | tables below |

VERIFIED: Quiet(4^K) holds for K in {0,1,4} and for no other K <= 2 000 000.
(Direct exact check for K <= 28; for 29 <= K <= 2e6 the exact maximum of first2(K) over K not in {0,1,4} is 36 < 37 <= n(K)+1.)

VERIFIED counts, K <= 2e6, #{first2 >= P} vs N (2/3)^{P-1}: P=10: 52037 / 52024.6; P=15: 6864 / 6851.0; P=20: 892 / 902.2;
P=25: 131 / 118.8; P=30: 21 / 15.6; P=32: 11 / 7.0 (K in {0,1,4} included in these).

VERIFIED counts, K <= 2e6, #{D_top >= m} vs (N+1) delta_m: m=1: 1261854 / 1261860.1; m=2: 929950 / 929947.5; m=5: 292824 / 292849.4;
m=10: 38661 / 38663.1; m=15: 5221 / 5091.5; m=20: 713 / 670.5 (sd about 26 for a binomial at m=20).

VERIFIED joint counts (Theorem C check), #{K <= 2e6 : first2 >= P and D_top >= m} vs N (2/3)^{P-1} delta_m:
(5,5): 57835 / 57846.8; (10,5): 7627 / 7617.7; (10,10): 1023 / 1005.7; (12,5): 3405 / 3385.6; (15,5): 1022 / 1003.2;
(15,10): 144 / 132.4; (20,5): 134 / 132.1; (20,10): 19 / 17.4; (25,5): 20 / 17.4.  All within noise of the product density.

## 4. Empirical coupling search (Task 4) and counterexample search against my own claims

Strata by first2(K) >= P (K in {0,1,4} excluded — they are the trivial quiet powers, quiet at every column of both ends).
For each stratum: observed #{D_top >= m} / expected n_P delta_m, for m = 1, 5, 10, 15, 20:

 P     n_P  |  m=1              |  m=5              |  m=10             |  m=15             |  m=20
 2  1333331  | 841232/841238=1.00 | 195214/195233=1.00 | 25834/25775=1.00  | 3493/3394=1.03    | 454/447=1.02
 6   263376  | 166171/166172=1.00 | 38560/38565=1.00   | 5076/5092=1.00    | 671/671=1.00      | 81/88=0.92
10    52034  | 32820/32830=1.00   | 7624/7619=1.00     | 1020/1006=1.01    | 119/133=0.90      | 16/17=0.92
14    10288  | 6497/6491=1.00     | 1524/1506=1.01     | 212/199=1.07      | 29/26=1.11        | 4/3.4=1.16
18     1943  | 1244/1226=1.01     | 292/285=1.03       | 38/38=1.01        | 6/4.9=1.21        | 0/0.7=0.00
22      392  | 257/247=1.04       | 57/57=0.99         | 7/7.6=0.92        | 1/1.0=1.00        | 0/0.1=0.00
26       81  | 56/51=1.10         | 12/12=1.01         | 0/1.6=0.00        | 0/0.2=0.00        | 0/0.0=0.00
30       18  | 12/11=1.06         | 1/2.6=0.38         | 0/0.3=0.00        | 0/0.0=0.00        | 0/0.0=0.00
31       11  | 9/6.9=1.30         | 0/1.6=0.00         | 0/0.2=0.00        | 0/0.0=0.00        | 0/0.0=0.00
32        8  | 6/5.0=1.19         | 0/1.2=0.00         | 0/0.2=0.00        | 0/0.0=0.00        | 0/0.0=0.00

Chi-square of the full D_top distribution (bins with expectation >= 5): P=5 (n=395061): 25.9; P=10 (n=52034): 8.9; P=15 (n=6861): 6.8; P=20 (n=889): 9.1.
Pearson correlation r(first2, D_top) over K = 0..2e6 excluding {0,1,4}: 0.00006 (standard deviation under independence 0.0007).

The deepest low-end survivors (first2 >= 31, K not in {0,1,4}), with their top-20 quiet depth:

 K        first2   D_top |  K        first2   D_top |  K        first2   D_top
 124984      36      2   |  160617      32      3   |  161931      31      3
 794820      33      3   | 1195030      34      0   | 1318626      32      0
1635141      31      2   | 1787373      32      1   | 1825605      31      4
1836714      32      4   | 1920279      32      3   |

Distribution of D_top in this stratum of 11: D=0: 2, D=1: 1, D=2: 2, D=3: 5, D=4: 2, D>=5: 0; mean 2.27.
Expected under independence (n (delta_m - delta_{m+1})): D=0: 4.06, D=1: 1.83, D=2: 1.56, D=3: 1.15, D=4: 0.79, D>=5: 1.61; mean 2.08.
Chi-square of this cell: 17.9 (5 degrees of freedom, p about 0.003), driven by five values at D_top = 3; this is one of about
sixty cells examined after the fact, and the larger strata (P = 5, 10, 15, 20) show no deviation (chi-square 25.9, 8.9, 6.8, 9.1),
so it is recorded as noise-level, and in any case it is a deficit (0 of 11 with D_top >= 5 against 1.6 expected), i.e. the
opposite of the coupling the attack would need. No K <= 2e6 outside {0,1,4} has first2 >= 31 and D_top >= 5.
Random K (all K <= 2e6) have the same distribution (the m-table in Section 3). EVIDENCE: no coupling of any detectable size.

Largest simultaneous two-ended control among K <= 2e6, K not in {0,1,4}: first2 + D_top = 42 at K = 234982 (24 low + 18 top),
against n(K)+1 = 296515 digits: the known-quiet ends cover 1.4e-4 of the number. Next: (38, K=149887), (37, K=978885), (36, K=1894536).

Counterexample search against my own claims: (i) no K <= 2e6 violates the density predictions beyond noise (worst cell:
D_top >= 20: 713 vs 670.5, 1.6 sd); (ii) no K >= 5 is quiet up to 2e6 (VERIFIED above); (iii) Theorem C predicts about
1.5 integers K <= 2e6 with first2 >= 20 and D_top >= 15; observed 3 — consistent.

## 5. Weakest remaining assumption / precise obstruction

Every condition derivable from Quiet(4^K) by the known mathematics is a digit-position condition: a low-end condition
(a condition on K mod 3^{P-1}, decided exactly by the 3-adic exponential) or a top condition (a condition on frac(K alpha) at
resolution 3^{-m}, decided exactly given alpha to precision 3^{-m} K). Theorem C: all finite collections of these are compatible
with positive density. Theorem D: the infinite collections are the target. Theorem E/Corollary: no finite-depth coupling
between the two ends exists. To finish, one needs a statement that genuinely uses the resolution m, P ~ n(K) ~ 1.262 K,
where the only available method is computing the digits of 4^K itself. The weakest statement that would complete the attack is
exactly (Coupling): for all integers K >= 5, first2(K) + D_top(K) <= n(K); equivalently R_inf intersect Z_{>=0} = {0,1,4};
equivalently {K >= 5 : frac(K alpha) in C} is empty. Each is equivalent to the target (PROVED), so the attack is not a
reduction. A genuinely new constraint would have to be a necessary condition for Quiet(4^K) that is not implied by the
families A_P, T_m at any depths; by the vacuity paragraph of Section 2, constraints of the form "N = 4^K" (2-adic valuations,
digit-sum congruences, size) are all satisfied by the true digits and add nothing. CONJECTURED (heuristic only): the standard
counting heuristic sum_K (2/3)^{1.262 K} < infinity suggests finitely many quiet powers; it is not a proof and is not used.

## 6. Verdict

DEAD as a reduction (PROVED: Theorems C, D, E — every finite subfamily of the derivable constraints holds on a positive-density
set of integers K >= 5, and the intersection of all of them is literally the set of quiet powers). The target itself remains OPEN;
the exact missing statement is the coupling (Coupling) of Theorem E, which is equivalent to the target.
