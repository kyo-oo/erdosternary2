# A-SOCK — How far do the higher-order sockets reach? (Operation 114, wave 2)

Seat A-SOCK. All arithmetic is exact (Python big integers, `python3 -I`); floats appear only when printing ratios.
Code and data: `/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/A-SOCK/`
(core.py, verify.py, census.py, analyze.py, density.py, construct.py, ustar_bug.py; outputs verify_*.txt, census_*.npz,
census_1e7.log, census_1e8.log, analysis_1e7.txt, analysis_1e8.txt, density_*.txt, construct_120.txt, ustar_bug.txt).

Labels: PROVED = complete proof written below; VERIFIED = exact machine check with stated counts and range;
EVIDENCE = finite data supporting a heuristic; CONJECTURED = believed, not proved. No finite census is a proof.

---------------------------------------------------------------------------------------------------------------

## 0. Notation and hypotheses (used throughout)

* Z_3 = 3-adic integers, v_3 = 3-adic valuation, d_p(x) := (x mod 3^(p+1) − x mod 3^p)/3^p ∈ {0,1,2} (for x ∈ Z_{>=0} this is (x // 3^p) % 3).
  y ∈ Z_3 is *quiet below N* if d_p(y) ∈ {0,1} for all p < N. first2(y) := least p with d_p(y) = 2 (:= ∞ if none).
* log(1+x) = Σ_{k>=1} (−1)^(k+1) x^k/k and exp(x) = Σ_{k>=0} x^k/k! converge on 3Z_3. log 4 := log(1+3), u* := (log 4)/3 ∈ Z_3^×, u* ≡ 1 (mod 3).
  Digits of u* (LSB first): 1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0,0,1,2,0 (VERIFIED two independent ways, Sec. 3.5).
* Decomposition of K: s >= 1, n := s+1 >= 2, a >= 0 with 4^a < 3^n, j >= 1, K = a + 3^s j. It is *admissible* if moreover 3 !| j and a = K mod 3^s
  (then j = (K−a)/3^s, and digit_s(K) = j mod 3 != 0). A(s) := max{a : 4^a < 3^(s+1)}; A(1..15) = 1,2,3,3,4,5,6,7,7,8,9,10,11,11,12.
  For fixed (K, s) there is at most one admissible a (C-AMP Theorem T). s_max(K) := largest admissible s, or 0 if K has none (set ND; all of ND is
  K ≡ 2 mod 3, VERIFIED 22,083,355/99,999,995 in [5,10^8), and those K satisfy 4^K ≡ 7 mod 9).
* W := 3^n j u*, c := 4^a j u*, u_k := k!/3^v_3(k!) (prime to 3), v_k := (k−1)n − v_3(k!), T_k := 3^{v_k} c^k (u_k 4^{(k−1)a})^{−1} ∈ 3^{v_k} Z_3^×-coset.
* Order-r prediction (r >= 1): P_r := 4^a Σ_{k=0}^{r} W^k/k! ∈ Z_3. "Position" = position p in 4^K; "row i" = position n+i.

---------------------------------------------------------------------------------------------------------------

## 1. Exact proposed theorems

**Lemma A (3-adic exp/log).** (A1) v_3(k!) = (k − s_3(k))/2 <= (k−1)/2 (s_3 = ternary digit sum). (A2) exp converges on 3Z_3 and
v_3(x^k/k!) >= (k+1)/2 for x ∈ 3Z_3. (A3) exp(x+y) = exp(x)exp(y), exp(log(1+x)) = 1+x on 3Z_3; hence 4^m = exp(m log 4) for every m ∈ Z.  [PROVED, 2.1]

**Theorem 1 (structure).** For every decomposition (admissible or not): 4^K = 4^a + 3^n H with H = Σ_{k>=1} T_k ∈ Z_3 and
v_k >= (k−1)(n − 1/2) → ∞. Hence d_p(4^K) = d_p(4^a) for p < n and d_{n+i}(4^K) = d_i(H) for all i >= 0.  [PROVED, 2.2]

**Theorem VR (validity range, sharp form).** For r >= 1 let m_r := min_{k>r} v_k (the minimum is attained since v_k → ∞). Then
 (a) 4^K ≡ P_r (mod 3^(n+m_r));
 (b) d_p(4^K) = d_p(P_r) for every position p < n + m_r (including the low block p < n, where P_r ≡ 4^a);
 (c) m_r = v_{r+1} = r n − v_3((r+1)!) whenever r <= Λ_n/n, Λ_n := (3^(n+1)−1)(n − 1/2) (n = 2: r <= 19; n = 3: r <= 66; n = 4: r <= 211).
     In the task's phrasing: rows i < r(s+1) − v_3((r+1)!) are exact, i.e. positions 0 .. (r+1)(s+1) − v_3((r+1)!) − 1
     (r = 1: 0..2s+1; r = 2: 0..3s+1; r = 3: 0..4s+2; r = 4: 0..5s+3);
 (d) for larger r the validity can shrink: for n = 2, v_26 = 40 but v_27 = 39, so m_25 = 39 and the order-25 prediction for s = 1 is valid only
     below position 41 (not 42). n + m_r is always correct.  [PROVED, 2.3; VERIFIED Sec. 3.1]

**Theorem SH (sharpness law).** With E_r := {k > r : v_k = m_r} and δ_k := (j^k u_k^{−1}) mod 3 ∈ {1,2}:
 d_{n+m_r}(4^K) = d_{n+m_r}(P_r) + Σ_{k∈E_r} δ_k (mod 3).
So the prediction is wrong at position n+m_r whenever |E_r| = 1 — in particular whenever m_r = v_{r+1} and v_3(r+2) ≠ n. The only exception for
r <= 10 is (r, s) = (7, 1): v_8 = v_9 = 12, E_7 = {8, 9}, δ_8 = 1, δ_9 = j mod 3, and the two entering terms cancel exactly when j ≡ 2 (mod 3).
[PROVED, 2.4; VERIFIED Sec. 3.1]

**Definitions.** Kill_r := {K : some admissible decomposition of K has P_r with a digit 2 at a position < n + m_r}; Kill_{≤R} := ∪_{r<=R} Kill_r;
r(K) := least r with K ∈ Kill_r (∞ if K has no decomposition). By VR, K ∈ Kill_r iff some admissible s has first2(4^K) < N_r(s), where
N_r(s) := (s+1) + m_r(s). N_r(s) is increasing in s but not in r (N_8(1) = N_7(1) = 14; N_17(1) = N_16(1) = 28; N_26(1) = 41 < N_25(1) = 42), so the
cumulative sets are the right objects.

**Theorem DENS (every order has a natural density).** For every R >= 1 the set Kill_{≤R} has a natural density δ_R; δ_1 <= δ_2 <= …;
∪_R Kill_{≤R} = {K : K has an admissible decomposition and 4^K has a digit 2}; and
 Kill_{≤R}^c ∩ {K has a decomposition} =: silent_R = {K : s_max(K) >= 1 and first2(4^K) >= N_R^*(s_max(K))}, N_R^*(s) := max_{r<=R} N_r(s).
[PROVED, 2.5]

**Theorem QL (quiet-count law).** For every N >= 1, #{K mod 3^(N−1) : 4^K is quiet below N} = 2^(N−1); so {K : first2(4^K) >= N} has density
exactly (2/3)^(N−1).  [PROVED, 2.6; VERIFIED for N = 2..12]

**Corollary Q0.** dens({K : 4^K is quiet}) = 0, and for every R: dens(silent_R) <= (2/3)^(N_R(1)−1), hence δ_R >= 1 − dens(ND) − (2/3)^(N_R(1)−1).  [PROVED, 2.6]

**Proposition PER-S (one socket, exactly).** Let Q(s) := #{a ∈ [0,A(s)] : 4^a quiet} (= 2 for s <= 4 and 3 for 5 <= s <= 14, since 4^a is quiet
exactly for a ∈ {0, 1, 4} with a <= 12). For all r, s >= 1:
 dens({K : s admissible for K and first2(4^K) >= N_r(s)}) = Q(s) · 3^(−(s+1)) · (2/3)^(N_r(s) − s − 2).  [PROVED, 2.7; VERIFIED Sec. 3.3]

**Theorem FC (free choice, a = 0, n = 2).** For every P >= 1 there are exactly 2^P residues j mod 3^(P+1) with j ≡ 1 (mod 3) such that 4^(3j) is quiet
below position P+3; they are j ≡ c_P (u*)^{−1} (mod 3^(P+1)), c_P = 1 + Σ_{1<=i<=P} L_i 3^i, over all "quiet paths" (two admissible choices of L_i per row).
[PROVED, 2.8; VERIFIED for P = 20..120, Sec. 3.4]

**Lemma ONE.** If K ≡ 12 or 21 (mod 27), K < 3^(P+2) and K mod 3^15 > P+1 (P >= 14), then the only admissible decomposition of K is s = 1.
[PROVED, 2.9; VERIFIED on 60,000 random K, 0 violations]

**Theorem UNB (the orders are unbounded).** (a) For every P with 30 <= P <= 4·10^4 there is K < 3^(P+2) with s_max(K) = 1 and first2(4^K) > P+2; for this
K, r(K) >= P/2. Hence sup_K r(K) = ∞: there is no constant R with r(K) <= R for all K, and max_{K<=X} r(K) >= (log_3 X − 2)/2 for X = 3^(P+2),
30 <= P <= 4·10^4 (X up to 3^40002), so the maximum is unbounded and grows at least like (1/2) log_3 X.
(b) For every R, dens(silent_R) > 0: a positive fraction of all exponents is silent at every fixed order.  [PROVED, 2.10]

---------------------------------------------------------------------------------------------------------------

## 2. Derivations and proofs

### 2.1 Lemma A
(A1) Legendre: v_3(k!) = Σ_{i>=1} floor(k/3^i) = (k − s_3(k))/2, and s_3(k) >= 1. (A2) v_3(x^k/k!) >= k v_3(x) − (k−1)/2 >= (k+1)/2 → ∞.
(A3) The identities Σ_{i+j=m} x^i y^j/(i! j!) = (x+y)^m/m!, exp(log(1+X)) = 1 + X and exp(X+Y) = exp(X)exp(Y) hold formally over Q. Substituting
arguments in 3Z_3 is legitimate: a monomial x^{m_1}···x^{m_k}/(m_1!···m_k! k!) of exp(log(1+x)) has valuation >= Σ m_i − Σ(m_i−1)/2 − (k−1)/2 =
(Σ m_i + k)/2 → ∞ with the total degree (A01 §2.1, C-AMP §2.1 give the details; the exp·exp case is the same with (i+1)/2 + (j+1)/2). Hence
exp(log 4) = 4 and m ↦ exp(m log 4) is a homomorphism Z → 1 + 3Z_3 taking 1 to 4, so exp(m log 4) = 4^m for all m ∈ Z. Finally
u* = (log 4)/3 = 1 − 3/2 + 3 − … ≡ 1 (mod 3) because all terms after the first have v_3 >= 2. ∎

### 2.2 Theorem 1
4^K = 4^a·4^(3^s j) = 4^a exp(3^s j·log 4) = 4^a exp(W), W = 3^n j u*. The k-th term of 4^a exp(W) is
4^a W^k/k! = 4^a 3^{kn} (j u*)^k / k! = 3^{kn − v_3(k!)}·4^a (j u*)^k u_k^{−1} = 3^n·3^{(k−1)n − v_3(k!)}·c^k (u_k 4^{(k−1)a})^{−1} = 3^n T_k,
where 4^a (j u*)^k = (4^a j u*)^k/4^{(k−1)a} = c^k/4^{(k−1)a}. So 4^K = 4^a + 3^n H, H = Σ_{k>=1} T_k, and v_k = (k−1)n − (k − s_3(k))/2 >= (k−1)(n−1/2) → ∞
(n >= 2), so H ∈ Z_3. For i >= 0, 4^K ≡ 4^a + 3^n (H mod 3^{i+1}) (mod 3^{n+i+1}); the right side is an integer in [0, 3^{n+i+1}), so it IS 4^K mod 3^{n+i+1};
4^a < 3^n occupies positions < n and 3^n(H mod 3^{i+1}) occupies positions n..n+i, with no overlap. ∎

### 2.3 Theorem VR
(a) 4^K − P_r = 3^n Σ_{k>r} T_k. Every T_k with k > r lies in 3^{v_k}Z_3 ⊂ 3^{m_r}Z_3, and 3^{m_r}Z_3 is closed in Z_3, so the tail lies in 3^{m_r}Z_3 and
4^K − P_r ∈ 3^{n+m_r}Z_3. (This is the carry statement: the truncated tail is a single 3-adic integer divisible by 3^{n+m_r}.)
(b) The digits of x below position M depend only on x mod 3^M; adding an element of 3^M Z_3 changes no digit below M (carries move only upwards).
P_r ≡ 4^a (mod 3^n), so the low block is exact as well. (c) v_{k+1} − v_k = n − v_3(k+1) >= 0 whenever k+1 <= 3^{n+1} − 1 (then v_3(k+1) <= n): v is
non-decreasing on [1, 3^{n+1} − 1]. For k >= 3^{n+1}, v_k >= (k−1)(n − 1/2) >= Λ_n. So if r+1 <= 3^{n+1} − 1 and v_{r+1} <= Λ_n, every k > r has
v_k >= v_{r+1} and m_r = v_{r+1}; since v_{r+1} <= r n, r <= Λ_n/n suffices (for n = 2, 3, 4 this gives 19.5, 66.7, 211.8).
(d) n = 2: v_26 = 25·2 − v_3(26!) = 50 − 10 = 40, v_27 = 26·2 − v_3(27!) = 52 − 13 = 39; so m_25 = 39 < v_26 and position 41 (row 39) is already
affected by T_27. ∎  (Rows: position = n + row; m_r = v_{r+1} = r n − v_3((r+1)!) gives rows < r(s+1) − v_3((r+1)!), positions < (r+1)(s+1) − v_3((r+1)!).)

### 2.4 Theorem SH
4^K − P_r = 3^n Σ_{k>r} T_k = 3^{n+m_r}[ Σ_{k∈E_r} ε_k + 3η ], η ∈ Z_3, ε_k := c^k (u_k 4^{(k−1)a})^{−1}: the terms with v_k >= m_r + 1 contribute a multiple of 3
after division by 3^{m_r}, and the series converges. Adding 3^M λ to x changes digit M by λ (mod 3) and nothing below M. Hence
d_{n+m_r}(4^K) = d_{n+m_r}(P_r) + Σ_{k∈E_r} (ε_k mod 3). Now ε_k ≡ c^k u_k^{−1} (mod 3) (4^{(k−1)a} ≡ 1) and c ≡ j·4^a·u* ≡ j (mod 3), so δ_k = j^k u_k^{−1} mod 3,
which lies in {1,2}. If E_r = {r+1} the digit always changes. E_r ⊇ {r+1, r+2} iff v_{r+2} = v_{r+1} iff v_3(r+2) = n; the only such case with r <= 10 is
(r, n) = (7, 2), where u_8 = 8!/9 = 4480 ≡ u_9 = 9!/81 = 4480 ≡ 1 (mod 3), so δ_8 = 1 and δ_9 = j (mod 3): cancellation iff j ≡ 2 (mod 3). ∎

### 2.5 Theorem DENS
By VR, K ∈ Kill_r ⟺ some admissible s satisfies first2(4^K) < N_r(s). Admissibility of s depends on K mod 3^{s+1} only (a_s and digit_s), and
first2(4^K) < N depends on 4^K mod 3^N, hence on K mod 3^{N−1} only (K ↦ 4^K mod 3^N has period 3^{N−1}: v_3(4^{3^e} − 1) = e + 1 by LTE). So the indicator
ι_s := 1[s admissible ∧ first2 < N_r(s)] is periodic with period dividing 3^{N_r(s)−1}; Kill_{r,S} := ∪_{s<=S} {ι_s = 1} is periodic with period dividing
3^{N_r(S)−1} (N_r increasing in s: m_r(s) = min_{k>r}[(k−1)(s+1) − v_3(k!)] increases with s) and has a density δ_{r,S} = average over a period.
Kill_{≤R} = ∪_S ∪_{r<=R} Kill_{r,S}. The set {some s > S admissible} has density at most τ(S) := Σ_{s>S} 2(A(s)+1)/3^{s+1} (for each s, admissibility
prescribes a_s ∈ [0,A(s)] and digit_s ∈ {1,2}: 2(A(s)+1) classes mod 3^{s+1}), and τ(S) → 0. Hence for every S,
δ_{≤R,S} <= liminf <= limsup <= δ_{≤R,S} + τ(S) (δ_{≤R,S} := density of ∪_{s<=S, r<=R} Kill_{r,S}), and the density δ_R of Kill_{≤R} exists; the sets
Kill_{≤R} are nested, so δ_R is non-decreasing.
∪_R Kill_{≤R} = Decomp ∧ Has2: "⊂" by VR(b) (a 2 inside the validity range is a genuine digit of 4^K). "⊃": if 4^K has a 2 at position p and s is admissible,
then N_r(s) → ∞ as r → ∞ (m_r(s) >= min_{k>r}(k−1)(n − 1/2) → ∞), so some r has N_r(s) > p and K ∈ Kill_r.
Finally K ∈ Kill_{≤R} ⟺ first2(4^K) < max_{s admissible, r<=R} N_r(s) = max_{r<=R} N_r(s_max(K)) = N_R^*(s_max(K)) (the maximum over s is at s = s_max since
N_r increases in s). Taking complements inside {s_max >= 1}: silent_R = {s_max >= 1, first2 >= N_R^*(s_max)}. ∎
(For R ∈ {1,2,3,4,5,6,10} and all s <= 15 I verified N_R(s) = N_R^*(s), i.e. N_r(s) is non-decreasing in r up to these R — VERIFIED.)

### 2.6 Theorem QL and Corollary Q0
K ↦ 4^K mod 3^N is a homomorphism of Z/3^{N−1} (written additively: K ↦ exp(3K u*)·... or directly 4^{K+K'} = 4^K 4^{K'}) into the group
U_N := {y mod 3^N : y ≡ 1 mod 3} of order 3^{N−1}; 4 generates U_N because ord(4) mod 3^N = 3^{N−1} (v_3(4^{3^e} − 1) = e+1 by LTE: v_3(4^{3^{N−2}} − 1) = N−1 < N and
v_3(4^{3^{N−1}} − 1) = N). So the map is a bijection Z/3^{N−1} → U_N. The quiet elements of U_N (below N) are the numbers 1 + Σ_{1<=p<N} ε_p 3^p with ε_p ∈ {0,1}:
exactly 2^{N−1}. Hence #{K mod 3^{N−1} : 4^K quiet below N} = 2^{N−1} and the density of {first2 >= N} is 2^{N−1}/3^{N−1}. ∎
Corollary Q0: {4^K quiet} ⊂ {first2 >= N} for every N; let N → ∞. And silent_R ⊂ {first2 >= N_R(1)} (s_max >= 1, N_R increasing in s), density (2/3)^{N_R(1)−1}. ∎

### 2.7 Proposition PER-S
Fix s, r, N := N_r(s). {s admissible} is the disjoint union over a ∈ [0,A(s)], d ∈ {1,2} of the classes {a_s = a, digit_s = d} mod 3^{s+1}, each of
density 3^{−(s+1)}. Within a class, K = a + 3^s j with j ≡ d (mod 3), and j mod 3^{N−n} is equidistributed as K ranges over the class (the class mod
3^{s+N−n} is the union of 3^{N−n−1} classes of j mod 3^{N−n} with j ≡ d mod 3). Not killed via s ⟺ 4^K quiet below N ⟺ 4^a quiet (positions < n) ∧ rows
0..N−n−1 of H quiet. Write H = c + 3^n Q(c), Q := Σ_{k>=2} 3^{v_k − n} c^k (u_k 4^{(k−1)a})^{−1} ∈ Z_3[c] (v_k − n >= 0). Row 0 of H is L_0 = c mod 3 =
d·4^a·u* ≡ d (mod 3): quiet forces d = 1. Rows 1..n−1 are the digits L_1..L_{n−1} of c: two quiet choices each. For rows i >= n the digit is
(L_i + κ_i) mod 3 with κ_i = (Q_{i−n} + carry into row i) mod 3, a function of L_0..L_{i−1} (Q_{i−n} depends on c mod 3^{i−n+1}; the carry depends on rows < i),
so exactly two of the three values of L_i are quiet. As c = 4^a j u* ranges over the units ≡ 1 mod 3 mod 3^{N−n} (a bijection of {j mod 3^{N−n} : j ≡ 1 mod 3}),
exactly 2^{n−1}·2^{N−2n} = 2^{N−n−1} give a quiet prediction: fraction (2/3)^{N−n−1} = (2/3)^{N−s−2}. Summing over the Q(s) quiet values of a gives the formula. ∎

### 2.8 Theorem FC
a = 0, n = 2: 4^{3j} = exp(9 j u*) = 1 + 9 H(c), c = j u*, H(c) = Σ_{k>=1} 3^{2(k−1) − v_3(k!)} c^k u_k^{−1} = c + 9 Q(c), Q ∈ Z_3[c].
Positions: 0 → 1, 1 → 0, 2+i → row i of H. Row 0 = L_0 = c mod 3 = j mod 3: quiet forces L_0 = 1. If δ ∈ 3^i Z_3 then Q(c+δ) ≡ Q(c) (mod 3^i) (polynomial),
so 9Q(c+δ) ≡ 9Q(c) (mod 3^{i+2}) and H(c + δ) ≡ H(c) + δ (mod 3^{i+1}). Taking δ = L_i 3^i: the digit at row i is (L_i + κ_i) mod 3 with κ_i determined by
L_0..L_{i−1}; exactly two values of L_i ∈ {0,1,2} avoid the digit 2. By induction there are exactly 2^P paths (L_1..L_P) with rows 0..P quiet. For a path put
c_P := 1 + Σ_{i<=P} L_i 3^i, j := c_P (u*)^{−1} mod 3^{P+1} (≡ 1 mod 3). Distinct paths give distinct j, and for K = 3j the number c = j u* ≡ c_P (mod 3^{P+1})
agrees with the path on rows 0..P, so 4^{3j} is quiet below position P+3. ∎

### 2.9 Lemma ONE
K ≡ 12 or 21 (mod 27). s = 1: a_1 = 0 <= A(1) = 1, digit_1 = 1 ≠ 0: admissible. s = 2: a_2 = K mod 9 = 3 > A(2) = 2. 3 <= s <= 14: a_s ≡ 12 or 21 (mod 27), so
a_s >= 12 > A(s) (A(14) = 11). s >= 15: admissibility needs a_s = K mod 3^s <= A(s) <= s and 3^s <= K < 3^{P+2}, hence s <= P+1; but K mod 3^s >= K mod 3^15 > P+1.
(A(s) <= s for s >= 2.) ∎

### 2.10 Theorem UNB
(a) Fix P with 30 <= P <= 4·10^4. Among the quiet paths of Theorem FC (2^P of them) consider those whose prefix has L_1 ∈ {0,1} (at least one of the two
quiet values of L_1 lies in {0,1}) and quiet rows 0..12: at least 2^11 prefixes (L_0..L_12), L_13 unrestricted, so at least 3·2^11 = 6144 residues c mod 3^14.
For such a prefix c ≡ 1 or 4 (mod 9); u* ≡ 1 + 2·3 (mod 9), so (u*)^{−1} ≡ 1 + 3 (mod 9) and j = c (u*)^{−1} ≡ 4 or 7 (mod 9), i.e. K = 3j ≡ 12 or 21 (mod 27).
Call a prefix *bad* if K mod 3^15 <= P+1, i.e. j mod 3^14 = (K mod 3^15)/3 ∈ {4+9m} ∪ {7+9m} with 3(4+9m) <= P+1: at most 2((P+1)/27 + 1) residues of j mod 3^14,
hence of c mod 3^14 (c = j u* is a bijection mod 3^14). For P <= 4·10^4 this is < 6144, so a good prefix exists, and the paths with a good prefix number at
least (6144 − 2((P+1)/27 + 1))·2^{P−13} >= 3000·2^{P−13}. A path gives K = 3j with j := c_P (u*)^{−1} mod 3^{P+1}; K < 3^{Q+1} means j < 3^Q, i.e.
c_P ≡ m·u* (mod 3^{P+1}) for some m < 3^Q — at most 3^Q paths (one c_P per m). With Q := P/2 this is 3^{P/2} < 3000·2^{P−13} for P >= 30 (at P = 30:
3^15 = 1.4·10^7 < 3000·2^17 = 3.9·10^8, and the ratio 2^P/3^{P/2} = (2/√3)^P grows). So there is a path with a good prefix and K_0 := 3j >= 3^{P/2+1}.
For this K_0: by FC, 4^{K_0} is quiet below P+3 (first2 > P+2); K_0 < 3^{P+2}, K_0 ≡ 12 or 21 (mod 27), and the prefix is good, i.e. K_0 mod 3^15 > P+1, so
Lemma ONE gives s_max(K_0) = 1. For r with 2(r+1) <= P+2, N_r(1) = 2 + m_r(1) <= 2 + v_{r+1} <= 2(r+1) <= P+2 < first2(4^{K_0}), so the order-r prediction via
s = 1 is 2-free on its validity range and K_0 ∉ Kill_r. Hence r(K_0) >= P/2. (K_0 < 3^{P+2} gives the bound max_{K<=X} r(K) >= (log_3 X − 2)/2 at X = 3^{P+2}.)
(b) Fix R, choose P >= max(30, N_R^*(1) − 2) and let K_0 be as in (a); put C := {K' : K' ≡ K_0 (mod 3^{P+2})}, of density 3^{−(P+2)}. For K' ∈ C:
4^{K'} ≡ 4^{K_0} (mod 3^{P+2}) (because K' ≡ K_0 mod 3^{P+1}), so first2(4^{K'}) >= P+2 >= N_R^*(1). Admissible s for K': s = 1 yes; s = 2, ..., 14 no (same residues
as K_0: a_2 = 3 > A(2); a_s ≡ 12 or 21 mod 27 > A(s) for 3 <= s <= 14). For s >= 15 admissibility needs K' mod 3^s <= A(s) <= s, while
K' mod 3^s >= K' mod 3^{P+2} = K_0 (for s >= P+2, which is implied by s >= 15 and K_0 >= 3^{P/2+1} > P+1... indeed s >= K_0 > P+2), so s >= s_0 := min{s : A(s) >= K_0},
and s_0 >= K_0 >= 3^{P/2+1}. For such s, K' mod 3^s ∈ [K_0, A(s)] and ≡ K_0 (mod 3^{P+2}) — at most (A(s) − K_0)/3^{P+2} + 1 values — with 2 choices of digit_s,
out of 3^{s+1−(P+2)} residues of C mod 3^{s+1}. So the relative density in C of {s admissible} is at most 2((A(s)−K_0)/3^{P+2} + 1)/3^{s−P−1}; for
s_0 <= s < 3^{P+2} this is <= 4/3^{s−P−1}, and for s >= 3^{P+2} it is <= 4s/3^{s} (using A(s) <= s and s + 3^{P+2} <= 2s). Hence
Σ_{s>=s_0} rel.dens(s) <= 6·3^{−(s_0−P−1)} + 4·Σ_{s>=27} s/3^s <= 6·3^{−(3^{P/2+1}−P−1)} + 2.2·10^{−11} < 10^{−10}   (Σ_{s>=27} s/3^s = 5.4·10^{−12}).
So a subset of C of relative density >= 1 − 10^{−11} has s_max = 1 and first2 >= N_R^*(1) = N_R^*(s_max): it lies in silent_R. Therefore
dens(silent_R) >= 3^{−(P+2)}(1 − 10^{−10}) > 0. ∎ (For every fixed R this is a positive, though tiny, number; the exact brackets of Sec. 3.3 give the true sizes
for R <= 10.)

### 2.11 Exact brackets for δ_R (density.py)
By Theorem DENS, dens(silent_R) = Σ_{S>=1} dens(E_S), E_S := {s_max = S, first2 >= N := N_R^*(S)}. For fixed S put N := N_R(S) (N_R^*(S) = N_R(S) for the R used).
Condition on L := K mod 3^{N−1}: first2 >= N ⟺ L ∈ Q_N := {L : 4^L quiet below N} (|Q_N| = 2^{N−1}, Theorem QL). Admissibility of s <= N−2 depends on L only;
s_low(L) := max{s <= N−2 : s admissible for L}. For s >= N−1 admissibility requires K mod 3^s <= A(s) <= s < 3^{N−1}·(…) — since K mod 3^s = L + 3^{N−1}h
with h >= 0, it needs h = 0 (digits N−1..s−1 of K zero), digit_s ≠ 0 and L <= A(s): the first nonzero digit of K at a position t >= N−1 must satisfy
L <= A(t). This event has density β(L,N) = Σ_{t>=t_0} 2·3^{−(t−N+2)} = 3^{−(t_0−N+1)} in the high digits, t_0 := min{t >= N−1 : A(t) >= L}
(for L >= 60, A(t) >= L needs t > L >= 60 and β <= 3^{−40} is treated as 0; for L < 60 t_0 is computed exactly). Hence
 dens(E_S) = 3^{−(N−1)} Σ_{L∈Q_N} [s_low(L) = S]·(1 − β(L,N)),
and Σ_{S>S*} dens(E_S) <= dens(first2 >= N_R(S*+1)) = (2/3)^{N_R(S*+1)−1}. With Q_22 (2^21 elements, each checked against the oracle) and Fractions this gives
the brackets of Sec. 3.3 (dens(ND) ∈ [0.2208291, 0.2208367] from the residues mod 3^13 with no admissible s <= 12, minus the tail τ(12)).

---------------------------------------------------------------------------------------------------------------

## 3. Machine verification (code path, exact counts, ranges)

### 3.1 verify.py — Theorems VR and SH against the oracle (digits of pow(4, K, 3^LIM))
* K = 5..200,000, r = 1..10, every admissible decomposition (164,181 decompositions): (i) exactness below N^{exact}_r(s) = n + m_r(s):
  1,641,810 (decomposition, r) checks, 25,992,324 digit comparisons, **0 failures**; (ii) the sharpness law of Theorem SH: 0 failures in 1,641,810 checks
  (prediction wrong at position n+m_r in 1,597,366 cases, right in 44,444 — all (r,s) = (7,1) with j ≡ 2 mod 3); (iii) r(K) from the predictions equals
  r(K) from the oracle via N^{exact}: 0 mismatches over 199,996 exponents. (verify_200000_10.txt)
* K = 5..2000, r = 1..30: 49,050 checks, 1,888,424 digit comparisons, 0 failures; the 886 checks with N^{exact} ≠ n + v_{r+1} (s = 1, r ∈ {25, 26})
  are exact and satisfy the sharpness law with E_25 = {27}. (verify_2000_30.txt)
* Census cross-check: r(K) from direct predictions vs. the oracle route for every K <= 30,000 — 0 mismatches (census_1e7.log).

### 3.2 Census to 10^8 (census.py, analyze.py; data census_*.npz)
r(K) := min over admissible s of min{r : N^{exact}_r(s) > first2(4^K)} (exact by VR); first2 from a 64-digit oracle window (max observed 42; an overflow
would have been flagged). 99,999,995 exponents, ~11 μs each.
* **No counterexample in [5, 10^8]**: every K with a decomposition is killed at some order; the 22,083,355 K without one are all ≡ 2 mod 3. A finite check.
* Coverage = fraction of all K ∈ [5,10^8) with r(K) <= R: R = 1: **0.592575**; 2: **0.667312**; 3: **0.733201**; 4: **0.759501**; 5: 0.766376; 6: **0.773573**;
  7: 0.776706; 8: 0.776724; 9: 0.778086; 10: **0.778688**; 12: 0.779025; 15: 0.779148; 20: 0.779165; 30: 0.779166 = 1 − dens(ND).
* Distribution of r(K): 1: 59,257,524 (76.05 % of decomposable K); 2: 7,473,635 (9.59 %); 3: 6,588,984 (8.46 %); 4: 2,629,983 (3.38 %); 5: 687,509 (0.88 %);
  6: 719,643 (0.92 %); 7: 313,366 (0.40 %); 8: 1,744; 9: 136,198; 10: 60,184; 11: 16,112; 12: 17,605; 13: 7,897; 14: 2,084; 15: 2,343; 16: 1,014; 18: 445;
  19: 215; 20: 59; 21: 54; 22: 25; 23: 7; 24: 7; 25: 2; 27: 1. (No r = 17 or 26: N_17(1) = N_16(1) = 28 and N_26(1) = 41 < N_25(1) = 42, so these orders add
  nothing for s = 1 and are skipped there.)
* Max r(K) = 27 at K = 9,267,817 (decomposition (1, 1, 3,089,272), first2 = 42; unique). Next: 25 at K = 24,640,761 and 30,362,314 (first2 = 40);
  24 at K = 60,772,476 and 8 others; r >= 20: 155 exponents; r >= 15: 4,172; r >= 10: 108,054. Every record holder has s_max = 1 (one decomposition)
  and r ≈ first2/1.5.
* By decade (fraction of all K < X killed at order <= R; running max of r(K)):

| X | ND | R=1 | R=2 | R=3 | R=4 | R=6 | R=10 | any | max r | at K | first2 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 10^2 | 0.2316 | 0.5789 | 0.6421 | 0.7053 | 0.7158 | 0.7579 | 0.7684 | 0.7684 | 7 | 93 | 13 |
| 10^3 | 0.2221 | 0.5910 | 0.6673 | 0.7276 | 0.7538 | 0.7729 | 0.7779 | 0.7779 | 9 | 166 | 15 |
| 10^4 | 0.2210 | 0.5924 | 0.6668 | 0.7327 | 0.7591 | 0.7730 | 0.7786 | 0.7790 | 12 | 5755 | 19 |
| 10^5 | 0.2209 | 0.5925 | 0.6673 | 0.7331 | 0.7595 | 0.7735 | 0.7787 | 0.7792 | 16 | 12729 | 27 |
| 10^6 | 0.2208 | 0.5926 | 0.6673 | 0.7332 | 0.7595 | 0.7736 | 0.7787 | 0.7792 | 21 | 794820 | 33 |
| 10^7 | 0.2208 | 0.5926 | 0.6673 | 0.7332 | 0.7595 | 0.7736 | 0.7787 | 0.7792 | 27 | 9267817 | 42 |
| 10^8 | 0.2208 | 0.5926 | 0.6673 | 0.7332 | 0.7595 | 0.7736 | 0.7787 | 0.7792 | 27 | 9267817 | 42 |

  Silent fraction with decomposition (1 − ND − coverage) at R = 1, 2, 3, 4, 6, 10 (X = 10^8): 0.1866, 0.1119, 0.0460, 0.0197, 0.0056, 0.0005;
  stable to 10^(−4) from X = 10^5 on.

### 3.3 density.py — exact densities (Fractions; Q_22 = 2,097,152 elements, each verified against the oracle)

| R | dens(silent_R), exact bracket | δ_R = dens(Kill_{≤R}), exact bracket | census 10^8 |
|---|---|---|---|
| 1 | [0.186591, 0.186680] | [0.592483, 0.592580] | 0.592575 |
| 2 | [0.111853, 0.111986] | [0.667177, 0.667318] | 0.667312 |
| 3 | [0.045958, 0.046092] | [0.733072, 0.733213] | 0.733201 |
| 4 | [0.019659, 0.019748] | [0.759415, 0.759512] | 0.759501 |
| 5 | [0.012789, 0.012807] | [0.766357, 0.766382] | 0.766376 |
| 6 | [0.005588, 0.005628] | [0.773535, 0.773583] | 0.773573 |
| 10 | [0.000476, 0.000487] | [0.778676, 0.778695] | 0.778688 |

dens(ND) ∈ [0.2208291, 0.2208367] (census 0.220834). Every census value lies inside its exact bracket. Proposition PER-S by brute force over all K < 3^13
(s = 1..4, r = 1..3): 12/12 cells agree with the formula to <= 8·10^(−7) (cut-off at 3^13 for the largest periods).

### 3.4 construct.py — explicit large orders (FC + Lemma ONE), oracle-verified

| P | K = 3j (only decomposition s = 1) | oracle first2 | r(K) by direct predictions | lower orders 2-free |
|---|---|---|---|---|
| 20 | 4,727,249,679 | 23 | 14 | yes |
| 40 | 66,811,514,805,140,553,390 | 49 | 31 | yes |
| 60 | 220,421,009,153,509,236,220,306,837,044 | 71 | 46 | yes |
| 80 | 685,189,981,282,783,603,677,740,283,937,761,460,704 | 85 | 55 | yes |
| 100 | 3,747,610,274,468,627,642,217,086,601,214,475,837,005,267,129,101 | 104 | 67 | yes |
| 120 | 12,015,640,337,612,764,288,092,806,998,813,399,091,434,794,860,499,060,147,045 | 123 | 79 | yes |

All six are ≡ 12 (mod 81), decomp(K) = [(1, 0, K/3)], and r(K) ≈ first2/1.5. r(K) = 79 exceeds the census maximum 27.

### 3.5 ustar_bug.py — the pinned u* implementation
scripts/audit_intelligence.py::ustar_mod(N) differs from the exhaustive series at N ∈ {7, 16, 24, 25, 34, 43, 51, 52, 61, 70, 77, 78, 79, 88, 97, 105, 106,
115, 124, 132, 133, 142, 151, 158, 159, 160, 169, 178, 186, 187, 196} (N <= 199): it stops at the first k with k − v_3(k) >= N+1, but k − v_3(k) is not
monotone in k (8 → 8, 9 → 7), so for those N it drops non-vanishing terms of the log series. Example N = 7: pinned digits 1,2,1,0,2,2,**2**; correct
1,2,1,0,2,2,**0** (the robust series satisfies exp(3u*) ≡ 4 mod 3^40 and agrees with the pinned one at N = 12, 24, 60). Everything here uses the robust series.

---------------------------------------------------------------------------------------------------------------

## 4. Counterexample search against my own claims (every failure)

4.1 *Implementation failures of mine, all caught by built-in checks.* (i) census.py started from 4^(k0) instead of 4^(k0−1): the direct-vs-oracle
cross-check flagged every K; fixed. (ii) The first sharpness check read the digit at position N_r of P_r computed mod 3^{N_r} (always 0): a meaningless
check; fixed with an extra digit. (iii) The first Q_N recursion in density.py kept one digit too few of 4^L and drifted (8182/8192 mismatches against the
oracle); fixed with one pow per state. (iv) The ND bracket had its inequality reversed ({no admissible s <= 12} is a superset of ND): noticed because
the census fell 2·10^(−6) outside the bracket; corrected (Sec. 3.3). (v) The first version of density.py mis-normalised the lift count; corrected.

4.2 *"P_r is always wrong at position n + v_{r+1}"* — FALSE as stated. Counterexample (machine): (r, s) = (7, 1), j ≡ 2 (mod 3), where v_8 = v_9 = 12 and
δ_8 + δ_9 ≡ 0 (mod 3): 44,444 cases among K <= 2·10^5. Corrected as Theorem SH (sum over the entering set E_r).

4.3 *"v_k >= v_{r+1} for all k > r"* — FALSE. Counterexample: n = 2, r = 25: v_26 = 40, v_27 = 39 (verified: N^{exact}_25(1) = 41, not 42). The always-valid
statement is n + m_r with m_r = min_{k>r} v_k; Theorem VR(c) gives the clean sufficient condition r <= Λ_n/n. A related slip: I first wrote
N_8(1) = 14 < N_7(1) = 16; in fact v_3(8!) = 2 and N_8(1) = N_7(1) = 14 (flat). N_r(s) is not monotone in r (N_26(1) = 41 < N_25(1) = 42); the
cumulative sets Kill_{≤R} are nested by definition.

4.4 *"K ≡ 3 (mod 9) ⟹ only s = 1 is admissible"* — FALSE (I confused digit_{s−1}(j) with a function of j mod 3^(s−1)): for K = 3j with j ≡ 10 or 19 (mod 27),
s = 3 is admissible. Replaced by Lemma ONE (K ≡ 12 or 21 mod 27, K mod 3^15 > P+1), verified on 60,000 random K (0 violations) and on the six constructed K.

4.5 *"dens(silent_R) > 0 for every R" — first proof incomplete* (it ignored lifts with large admissible s). The complete argument is in 2.10(b): admissible
s >= 15 forces s >= K_0 for lifts of K_0, which has vanishing density. The statement stands as PROVED.

4.6 *Requirement "r(K) <= R for a constant R"* — FALSE by Theorem UNB and by Sec. 3.4 (r = 79). "first2(4^K) inside the validity range of order R for some
decomposition, for all K" is the same statement: FALSE for every constant R.

4.7 *Pinned code.* ustar_mod is wrong at N ∈ {7, 16, 24, 25, …} (Sec. 3.5). The values N = 12 and 24 used by A01/C-AMP are unaffected; my u* agrees with
theirs there.

4.8 *Not counterexamples*: K = 1 and K = 4 (4^4 = 100111_3 is quiet; K = 4 has the admissible decomposition (1,1,1), so r(4) = ∞ genuinely) lie outside
the census range [5, 10^8].

---------------------------------------------------------------------------------------------------------------

## 5. What a proof via this hierarchy would require; the precise obstruction

**Exact requirement.** By VR and DENS, for K with a decomposition: K is killed at some order ⟺ 4^K has a digit 2. So "the hierarchy proves the
conjecture" ⟺ "for every K >= 5 with a decomposition, r(K) < ∞" — the conjecture itself (together with C-AMP's Theorem E: every K ≢ 2 mod 3 has a
decomposition, and K ≡ 2 mod 3 has 4^K ≡ 7 mod 9). A proof at bounded order would need: ∃ R such that first2(4^K) < N_R^*(s_max(K)) for all K >= 5 with a
decomposition. By Theorem UNB this is FALSE for every R. A proof at order R(K) is no reduction: the order-r prediction contains c^k for k <= r (r modular
powers of j u*) and coincides with 4^K on its range, so for large r it is the oracle in disguise.

**Empirical status.** Bounded order: FALSE (PROVED; r = 79 exhibited, r >= P/2 for all 30 <= P <= 4·10^4). Growth of the maximum: 7, 9, 12, 16, 21, 27, 27 for
X = 10^2..10^8; every record holder has s_max = 1 and r ≈ first2/1.5. PROVED lower bound max_{K<=X} r(K) >= (log_3 X − 2)/2. EVIDENCE that the true growth is
c·log X (not log log X, not bounded): the first-two records 13, 15, 19, 27, 33, 42 grow by 5–6 per decade, consistent with A01's heuristic "smallest K with
first2 > Q ≈ (3/2)^Q" ((3/2)^42 = 2.2·10^7 against K = 9.3·10^6; log_{1.5}(10^8) = 45.4 and indeed no K <= 10^8 has first2 > 42), which with r ≈ first2/1.5
gives max r(K) ≈ 1.65 ln X ≈ 3.8 per decade. No upper bound of the form max_{K<=X} r(K) <= C log X is provable by any means I know: it would follow from
first2(4^K) <= C' log K for all K, a strong quantitative form of the conjecture.

**Densities (task 4).** Every cumulative socket has a natural density (PROVED). Exact brackets (PROVED by exact computation): δ_1 ∈ [0.5925, 0.5926],
δ_2 ∈ [0.6672, 0.6673], δ_3 ∈ [0.7331, 0.7332], δ_4 ∈ [0.7594, 0.7595], δ_6 ∈ [0.7735, 0.7736], δ_10 ∈ [0.7787, 0.7787]; δ_R ↑ 1 − dens(ND) = 0.77916
(because ∪_R Kill_{≤R} = Decomp ∧ Has2 and the quiet set has density 0, Corollary Q0). The silent fraction is positive for every R (PROVED, UNB(b)); it is
>= 4.8·10^(−4) at R = 10 and decays geometrically, roughly like (2/3)^{1.5 R} (EVIDENCE). Nothing blocks the existence proof — the densities exist and
are computable; what is not provable by these means is that the silent fraction reaches zero, which is the conjecture.

**The obstruction.** The free-choice theorem (FC; A01's Theorem 9 in general) shows that the row-by-row digit constraints imposed by quietness are never
contradictory: for (n, a) = (2, 0) there are exactly 2^P quiet paths of length P — a nonempty compact Cantor set in Z_3 with two branches per row and
3-adic measure zero. The conjecture, restricted to K = 3j (j ≡ 1 mod 3), says: no integer j has j u* on such a path. That is a statement about the
arithmetic of the single 3-adic number u* (equivalently of the integers 4^K); digit combinatorics of the truncated exponential cannot decide it, and any
proof must input a global property of u*·N — for instance "D(n) < ∞ for all n" (C-AMP's (β)), a Mahler-type open problem. The hierarchy is therefore a
family of sufficient conditions of increasing strength, each of density < 0.7792, exhausting a set of density 0.7792: it certifies the conjecture on
99.9 % of all exponents at order 10 (and on all K <= 10^8), but no finite stage can finish, and at infinite order it is equivalent to the conjecture.

**Products.** (1) Theorems VR, SH: exact and sharp validity range of every truncated-exponential prediction. (2) Theorems QL, Q0, PER-S, DENS and the exact
brackets: the coverage of every order is a computable density. (3) Theorem UNB: the bounded-order programme is impossible (PROVED). (4) Census data for
K <= 10^8 with r(K), first2, s_max per exponent. (5) A bug in the pinned u* implementation.

---------------------------------------------------------------------------------------------------------------

## 6. Verdict

**PARTIAL.** Validity range of every order PROVED in sharp form (positions < n + min_{k>r} v_k; = (r+1)(s+1) − v_3((r+1)!) for r <= Λ_n/n; wrong at the
first non-valid position except for explicit cancellations) and VERIFIED on 28 million digit comparisons; every order's killed set has a natural density
(PROVED) with exact brackets δ_1 ≈ 0.5925, δ_2 ≈ 0.6673, δ_3 ≈ 0.7331, δ_4 ≈ 0.7595, δ_6 ≈ 0.7736, δ_10 ≈ 0.7787, increasing to 0.77917 = 1 − dens(ND);
the maximum order is unbounded (PROVED: r(K) >= P/2 for constructed K < 3^(P+2), 30 <= P <= 4·10^4; r = 79 exhibited), so no bounded-order proof of the conjecture exists;
at unbounded order the hierarchy is equivalent to the conjecture, and the obstruction is "u*·N misses the quiet Cantor set", a Mahler-type statement
about one 3-adic number.
