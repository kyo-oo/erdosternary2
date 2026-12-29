# C-AMP — Exact coverage of the linear socket and audit of Attack OMEGA

Seat C-AMP, Operation 114, wave 1. Scripts and data: `operation-114/wave-1/C-AMP/`
(core.py, census_D.py, socket.py, density.py, omega.py; outputs census_D_*.txt, socket_*.txt, density_S7.log).
Everything below was recomputed from scratch with an independent implementation of u* (cross-checked against
`scripts/audit_intelligence.py::ustar_mod`: digits 1,2,1,0,2,2,0,1,0,2,1,2,... identical, and exp_3(3u*) = 4 mod 3^60).

Labels: PROVED = complete proof written here; VERIFIED = exact machine check with the range stated;
EVIDENCE = finite data supporting a heuristic; CONJECTURED = believed, not proved. Finite computation is never a proof.

-----------------------------------------------------------------------------------------------------------------------
## 0. Notation

* d_i(x) = (x // 3^i) % 3 for x in Z_3 (LSB indexed). E = {x in Z_3 : d_i(x) in {0,1} for all i} (3-adic Cantor set).
  E_t = {residues mod 3^t with all t digits in {0,1}}, |E_t| = 2^t.
* u* := log(4)/3 in Z_3, log(1+3) = sum_{k>=1} (-1)^(k+1) 3^k / k. u* is a unit, u* = 1 mod 3.
* D(n) := min{ i : d_i(n u*) = 2 } for n >= 1, D(n) = infinity if n u* in E.
* alpha = log_3 4 (real). A(s) := max{a >= 0 : 4^a < 3^(s+1)} = floor((s+1) log_4 3)  (A(1..15) = 1,2,3,3,4,5,6,7,7,8,9,10,11,11,12).
* Decomposition of K: K = a + 3^s j with a >= 0, j >= 1, 3 !| j, s >= 1, 4^a < 3^(s+1); c := 4^a j u*, L_i := d_i(c).
* Quiet(x) (integer x): all ternary digits in {0,1}. first2(K) := least p with d_p(4^K) = 2.
* Admissible decomposition of K: a decomposition as above (see Theorem T for the exact list).

-----------------------------------------------------------------------------------------------------------------------
## 1. Exact proposed theorems (all hypotheses named)

**Lemma 0 (3-adic log/exp).** (a) log(1+x) = sum (-1)^(k+1) x^k/k converges on 3Z_3; v_3(log 4) = 1, so u* = log(4)/3 in Z_3^x,
u* = 1 mod 3. (b) exp(x) = sum x^n/n! converges on 3Z_3, with v_3(x^n/n!) >= (n+1)/2 for v_3(x) >= 1.
(c) exp(log(1+x)) = 1 + x on 3Z_3; hence 4^m = exp(m log 4) for every m in Z.  [PROVED, Sec. 2.1]

**Lemma 1 (valuations).** v_3(n!) = (n - s_3(n))/2 <= (n-1)/2 (s_3 = ternary digit sum).  [PROVED]

**Theorem I (pinned spine, reproved; hypothesis 3 !| j NOT needed).** a >= 0, j >= 1, s >= 1, 4^a < 3^(s+1), K = a + 3^s j,
c = 4^a j u*, w = 4^a (j u*)^2 / 2. Then
   4^K = 4^a + 3^(s+1) c + 3^(2s+2) w   (mod 3^(3s+2)).
Consequently d_i(4^K) = d_i(4^a) for 0 <= i <= s, and d_(s+1+i)(4^K) = L_i for 0 <= i <= s.  [PROVED, Sec. 2.2]

**Theorem Q (quadratic edge).** Same hypotheses, v := v_3(j). Then
   d_(2(s+v)+2)(4^K) = ( L_(s+2v+1) + 2 ) mod 3,
and for 0 <= i <= s-1 the digits d_(2s+2+i)(4^K) (when v = 0) are the digits d_i( floor(c/3^(s+1)) + w ).
In particular for 3 !| j: L_(s+1) = 0 gives a 2 at position 2s+2 ("trap door"), L_(s+1) = 2 gives a 1 there (the linear
hit is cancelled). The formula at position 2s+2 with (L_(s+1)+2) is FALSE when 3 | j (0/1500, Sec. 4).  [PROVED, Sec. 2.3]

**Theorem S (socket, task 1a).** Let a >= 0, j >= 1, d := D(4^a j) < infinity. Then for every s >= max(d,1) with 4^a < 3^(s+1):
   d_(s+1+d)( 4^(a + 3^s j) ) = 2, so 4^(a+3^s j) is not quiet. If moreover 4^a is quiet, this is the FIRST digit 2.
[PROVED] Corollary (task 1c): the socket kills the fixed K iff some admissible decomposition has s >= D(4^a j).

**Theorem S' (converse inside the linear window, task 1b).** Same hypotheses, D(4^a j) > s (or = infinity). Then 4^K has no
digit 2 in positions s+1 .. 2s+1. Together with Theorem I: 4^K is quiet in positions 0..2s+1 iff 4^a is quiet (positions 0..s)
and L_0..L_s in {0,1}. Nothing is claimed about position 2s+2, which is governed by Theorem Q.  [PROVED]

**Theorem T (eventual threshold and uniqueness, task 1c).** Fix K >= 1. The admissible decompositions are exactly
   (s, a_s, j_s),  s >= 1,  digit_s(K) != 0,  a_s := K mod 3^s <= A(s),  j_s = (K - a_s)/3^s.
For a given (K, s) the value of a is unique (a = K mod 3^s); necessarily 3^s <= K, i.e. s <= floor(log_3 K); and
K is socket-killed iff min over admissible s of (D(4^(a_s) j_s) - s) <= 0, i.e. margin(K) >= 0.  [PROVED, Sec. 2.4]

**Theorem E (which K have a decomposition).** Every K >= 3 with K != 2 mod 3 has an admissible decomposition; so does every
K = 2 mod 9 (K != 2). The set ND of K with NO decomposition lies in {K = 2 mod 3} and has density
   2/9 - 3^-6 - 3^-10 - 3^-17 - 3^-21 - ... = 0.2208336...   [PROVED (characterisation); density value VERIFIED to 1e-6 on residues mod 3^15]

**Theorem D (shift identity, task 2).** D(3n) = D(n) + 1 for all n >= 1 (infinity+1 = infinity); hence D(3^e n) = D(n) + e.
This needs only "multiply by 3 = shift digits"; v_3(u*) = 0 is needed for the next theorem.  [PROVED]

**Theorem C (exact count law, task 2).** For every t >= 1: #{ n in Z/3^t : n u* has no digit 2 below position t } = 2^t, because
n -> n u* is a bijection of Z/3^t. Hence #{1 <= n <= Y : D(n) >= t} = Y (2/3)^t + O(2^t) and the set {D = i} has natural
density exactly 2^i / 3^(i+1).  [PROVED; the identity # = 2^t - 1 (n from 1) VERIFIED for t <= 15]

**Theorem K (coverage density of the socket).** SK := {K : some admissible s has D(4^(a_s) j_s) <= s} has a natural density
delta, and  0.570591 <= delta <= 0.572458.  [PROVED (existence + bracket, Sec. 2.5; numbers VERIFIED]

**Theorem M (task 4i: necessary condition for a counterexample).** If Quiet(4^K) with K >= 5 then K = 0 or 1 mod 3, K has an
admissible decomposition, and D(4^a j) > s for every admissible decomposition (margin(K) < 0). More precisely, for each
admissible s: 4^K = 4^a + 3^(s+1) Z_s with Z_s = 4^a sum_{n>=1} 3^((n-1)(s+1)) (j u*)^n / n!  in Z_3, and
   Quiet(4^K)  <=>  Quiet(4^a)  and  Quiet(Z_s).   [PROVED, Sec. 2.6]

**Theorem OMEGA-1 (reduction of Attack OMEGA).** Assume some K >= 5 has Quiet(4^K) and assume the OMEGA lemma
   (Omega)  Quiet(4^K) => exists a >= 0, j >= 1 with Quiet(4^(a + 3^s j)) for every B for some s >= B.
Then there is n >= 1 with n u* in E, i.e. D(n) = infinity.  [PROVED, Sec. 2.7]
**Theorem OMEGA-2 (Route A: the only rigorous refutation of (Omega) for a given (a,j)).** If D(4^a j) < infinity then
Quiet(4^(a+3^s j)) fails for every s >= D(4^a j); i.e. { s : Quiet(4^(a+3^s j)) } is finite (bounded by D(4^a j)).
Hence if D(n) < infinity for all n >= 1, the conclusion of (Omega) fails for EVERY (a,j), so (Omega) is false.  [PROVED]

**Theorem TD (top digits).** For K >= 0 let n = floor(K alpha) + 1 (number of digits of 4^K). Then the digits of 4^K read from
the top are exactly the ternary digits of the real number 3^{ {K alpha} } in [1,3). Hence
   Quiet(4^K)  <=>  {K alpha} in T := { x in [0,1) : all ternary digits of 3^x are in {0,1} },
with T a compact nowhere-dense null set contained in [0, log_3(3/2)].  [PROVED; equivalence VERIFIED 43/43]

-----------------------------------------------------------------------------------------------------------------------
## 2. Proofs

### 2.1 Lemma 0
(a) The k-th term has valuation k - v_3(k) >= k - k/3 -> infinity (for k >= 1, v_3(k) <= log_3 k <= k/3). The k = 1 term is 3,
the k = 3 term is -27/3 = -9, and all other terms have valuation >= 2, so v_3(log 4) = 1 and u* = log 4 / 3 in Z_3^x with
u* = 1 mod 3 (the k = 1 term contributes 1, all others are 0 mod 3).
(b) v_3(x^n/n!) >= n v_3(x) - v_3(n!) >= n - (n-1)/2 = (n+1)/2 -> infinity (Lemma 1).
(c) exp(log(1+x)) = 1 + x is an identity of formal power series with rational coefficients. A degree-m monomial of the
composite series is a sum of terms  (+/-) x^m / (k_1 ... k_n n!)  with k_1 + ... + k_n = m; its valuation is at least
m - sum_i v_3(k_i) - v_3(n!) >= m - m/3 - (m-1)/2 = m/6 + 1/2 -> infinity. So for each N the truncation at high enough degree
agrees modulo 3^N, both series converge, and the identity holds in Z_3 at x = 3. Finally exp(x + y) = exp(x) exp(y) on 3Z_3
(same truncation argument on the binomial identity), so m -> exp(m log 4) is a homomorphism Z -> 1 + 3Z_3 taking 1 to 4;
hence exp(m log 4) = 4^m for all m in Z (including negative m).  ∎

Lemma 1: v_3(n!) = sum_{i>=1} floor(n/3^i) = (n - s_3(n))/2 (Legendre), and s_3(n) >= 1.  ∎

### 2.2 Theorem I
4^K = 4^a * 4^(3^s j) = 4^a exp(3^s j log 4) = 4^a exp(3^(s+1) j u*) = 4^a sum_{n>=0} 3^(n(s+1)) (j u*)^n / n!.
The n-th term (n >= 1) has valuation n(s+1) - v_3(n!) >= n(s+1) - (n-1)/2, which is s+1 for n = 1, 2s+2 for n = 2, and for
n >= 3 at least 3(s+1) - 1 = 3s+2 because (n-3)s + (n-3)/2 >= 0. Modulo 3^(3s+2) only n = 0, 1, 2 survive, giving the
congruence with c = 4^a j u* and w = 4^a (j u*)^2/2. Since 4^a < 3^(s+1), the three summands occupy positions [0,s],
[s+1, inf), [2s+2, inf) without overlap and there are no carries: modulo 3^(2s+2) we have 4^K = 4^a + 3^(s+1) c, so the
digits at positions s+1..2s+1 are the digits 0..s of c.  ∎  (Note: no use of 3 !| j was made.)

### 2.3 Theorem Q
Write j = 3^v j0 with 3 !| j0. Then 3^s j log 4 = 3^(s+v+1) j0 u*, and the same computation with (s+v, j0) in place of (s, j)
gives 4^K = 4^a + 3^(s+v+1) c0 + 3^(2(s+v+1)) w0 (mod 3^(3(s+v+1)-1)), c0 = 4^a j0 u*, w0 = 4^a (j0 u*)^2 / 2. Now w0 = 2 mod 3
because 4^a = 1, u* = 1, j0^2 = 1 mod 3, and 1/2 = 2 mod 3. So the digit at position 2(s+v)+2 is (digit of c0 at position
s+v+1) + 2 mod 3, i.e. (L_(s+2v+1) + 2) mod 3 since c = 3^v c0 has digits L_i = d_(i-v)(c0). The digits at positions
2(s+v)+2 + i, 0 <= i <= s+v-1, are the digits i of floor(c0 / 3^(s+v+1)) + w0 (the higher terms start at position 3(s+v+1)).
For v = 0 this is the statement with c0 = c, w0 = w.  ∎

### 2.4 Theorem T
Fix K and s. In a decomposition a = K mod 3^s, so a = a_s + 3^s t with a_s = K mod 3^s and t >= 0. If t >= 1 then
a >= 3^s >= 3s > (s+1) log_4 3 (because 3^s >= 3s for s >= 1 and 3s > 0.793(s+1)), so 4^a >= 4^(3^s) > 3^(s+1), contradicting
admissibility. Hence a = a_s is unique, and it is admissible iff 4^(a_s) < 3^(s+1) iff a_s <= A(s). Also j = (K - a_s)/3^s >= 1
iff 3^s <= K, and 3 !| j iff digit_s(K) = j mod 3 != 0. So admissible s are exactly those with digit_s(K) != 0 and a_s <= A(s);
in particular s <= floor(log_3 K) (from 3^s <= K). By Theorem S, K is killed via s iff D(4^(a_s) j_s) <= s.  ∎

### 2.4b Theorem E
Let K >= 3, K = 0 or 1 mod 3. There is a least s >= 1 with K mod 3^(s+1) not in {0,1} (otherwise K in {0,1}). For this s,
a_s = K mod 3^s lies in {0,1} (by minimality when s >= 2, by hypothesis when s = 1), so a_s <= 1 <= A(s); digit_s(K) != 0
because K mod 3^(s+1) = a_s + 3^s digit_s(K) >= 3^s; and K >= 3^s so j_s >= 1. Hence (s, a_s, j_s) is admissible.
If K = 2 mod 9, K != 2, let s = max{ s' : K = 2 mod 3^(s') } (finite since K != 2, and s >= 2); then a_s = 2 <= A(s)
(A(s) >= A(2) = 2 for s >= 2), digit_s(K) != 0 and j_s >= 1, so (s, 2, j_s) is admissible. Consequently ND is contained in
{K = 2 mod 3}; for K = 2 mod 3 admissibility of some s needs a_s in {2, 5, 8, 11, ...} with a_s <= A(s), i.e. K = a mod 3^s
for such an (a, s). Removing these classes (a = 2 at s = 2; a = 5 at s = 6; a = 8 at s = 10; a = 14 at s = 17; a = 17 at s = 21; ...)
from {K = 2 mod 3} gives density 1/3 - 1/9 - 3^-6 - 3^-10 - 3^-17 - 3^-21 - ... = 0.2208336..., matching the direct count on
residues mod 3^15 (0.220834) and the census (2208336/9999996).  ∎ (existence part PROVED; density value VERIFIED numerically)

### 2.5 Theorem K
For s >= 1 let iota_s(K) be the indicator of "s admissible for K and D(4^(a_s(K)) j_s(K)) <= s". Admissibility depends on
K mod 3^(s+1) only (digit_s and a_s), and D(4^a j) <= s iff 4^a j u* mod 3^(s+1) is not in E_(s+1), which depends on j mod 3^(s+1)
only, i.e. on K mod 3^(2s+1). So iota_s is periodic with period 3^(2s+1), and so is K -> 1[exists s <= S with iota_s = 1]; its
density delta_S is the average over one period. The sequence (delta_S) is non-decreasing. For the upper bound, the density of
{s admissible} is 2(A(s)+1) / 3^(s+1) (choose digit_s in {1,2} and a_s in {0..A(s)}), so the density of {some s > S admissible}
is at most sum_(s>S) 2(A(s)+1)/3^(s+1) -> 0. Hence delta := lim delta_S exists, delta_S <= delta <= delta_S + tail(S).
Numbers (density.py, S = 7, period 3^15 = 14348907): delta_7 = 8187362/14348907 = 0.570591, tail bound used in the script is
the slightly looser sum_(s>7) (A(s)+1)/3^s = 0.001867.  ∎  (delta_6 = 0.569112, tail 0.005068.)

### 2.6 Theorem M
By LTE, v_3(4^(3^s j) - 1) = v_3(4^(3^s) - 1) = 1 + v_3(3^s j) = s + 1, so Z_s := (4^K - 4^a)/3^(s+1) is a 3-adic integer (in fact
a non-negative integer); expanding the exponential, Z_s = 4^a sum_(n>=1) 3^((n-1)(s+1)) (j u*)^n / n!. Since 4^a < 3^(s+1),
the ternary expansion of 4^K is the concatenation of that of 4^a (positions 0..s) and that of Z_s (positions s+1..),
so Quiet(4^K) iff Quiet(4^a) and Quiet(Z_s). Quiet(Z_s) implies d_i(Z_s) in {0,1} for i <= s, i.e. L_i in {0,1} for i <= s,
i.e. D(4^a j) > s. If Quiet(4^K), K >= 5, then by the campaign's Theorem 1 (4^(3m+2) = 7 mod 9) K is not 2 mod 3, so by
Theorem E it has an admissible decomposition; Theorem T gives margin(K) < 0.  ∎

### 2.7 Theorems OMEGA-1 / OMEGA-2
OMEGA-2 is Theorem S. For OMEGA-1: let (a, j) be as in the conclusion of (Omega) and let S be the infinite set of s with
Quiet(4^(a+3^s j)). For large s we have 4^a < 3^(s+1), and Theorem S says: if D(4^a j) = d < infinity then 4^(a+3^s j) is not
quiet for all s >= d. Since S is infinite this forces D(4^a j) = infinity, i.e. 4^a j u* in E.  ∎

### 2.8 Theorem TD
4^K = 3^(K alpha) = 3^(floor(K alpha)) * 3^( {K alpha} ), so 4^K / 3^(n-1) = 3^( {K alpha} ) in [1,3). Writing 4^K = sum d_i 3^i,
this quotient is d_(n-1) + d_(n-2)/3 + ... + d_0/3^(n-1), a number with a terminating ternary expansion whose digits are the
digits of 4^K from the top. So 4^K is quiet iff all digits of 3^({K alpha}) are in {0,1}. T = log_3(1 + C) where C is the
set of sum eps_i 3^(-i) with eps in {0,1}^N, a compact null nowhere-dense set; x -> 3^x - 1 is a smooth bijection of T onto C
with non-vanishing derivative on [0, log_3(3/2)], so T is compact, null, nowhere dense, and T is contained in
[0, log_3(3/2)] because 3^x - 1 <= 1/2 for x in T.  ∎

-----------------------------------------------------------------------------------------------------------------------
## 3. Machine verification (code path, exact counts, ranges)

All arithmetic is exact integer arithmetic (Python big ints) except the Archimedean checks in omega.py (mpmath, 700-900 bits).
`python3 -I` was used throughout; the scripts add their own directory to sys.path.

**core.py** (independent implementation of u* via the log series; exp via the series with the correct stopping rule — see Sec. 4).
* u* mod 3^24 digits: 1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0,0,1,2,0 (matches the pinned 1,2,1,0,2,2,0,1,0,2,1,2).
* exp_3(3 u*) = 4 mod 3^60: True.
* Theorem I digits + quadratic edge, random (s in 1..8, a <= A(s), 3 !| j <= 3^6): 2000/2000.

**census_D.py — census of D(n), n = 1..10^8** (10^7: 2.7 s; 10^8: 10 s; low 13 digits via int64 vectorisation, big-int fallback).
* Every D(n) found is < 130 (no n with n u* in E detected; i.e. D(n) < infinity for all n <= 10^8). Max D = 48 at n = 94385925.
* Distribution (10^8): D=0: 33333333 (expected N/3), D=1: 22222223, D=2: 14814815, D=3: 9876543, D=4: 6584363, ... D=30: 17,
  D=40: 1, D=42: 3, D=45,46,47,48: 1 each; all within counting noise of N * 2^i / 3^(i+1) (full table in census_D_100000000.txt).
* Exact count law #{1<=n<3^t : D(n) >= t} = 2^t - 1: t = 1..15 all OK (t = 15 = 32767 also by an independent direct recount).
* Champions (records of D, n <= 10^8): 1->1, 3->2, 4->3, 7->14, 21->15, 63->16, 189->17, 567->18, 679->19, 2037->20, 4111->22,
  5215->27, 15645->28, 46935->29, 140805->30, 422415->31, 1267245->32, 2729236->33, 3495775->45, 10487325->46, 31461975->47, 94385925->48.
* Campaign claims re-derived: D(7)=14, D(679)=19, D(3495775)=45, D(94385925)=48, D(4545937830)=58, D(68728276381)=61,
  D(490246152316)=71 — ALL SEVEN CONFIRMED.
* D(3n) = D(n) + 1: 0 violations for n = 1..10^6 (and it is proved in Theorem D).

**socket.py — socket coverage, K = 5..10^7** (10^6: 9 s; 10^7: 100 s). Counts for K = 5..10^7 (9999996 values):
* socket-killed (margin >= 0): 5713595 = 57.14 %.  No admissible decomposition: 2208336 = 22.08 % (ALL are K = 2 mod 3, hence
  dead mod 9 by Theorem 1).  Prediction check "first2(K) = socket prediction": 0 failures in 9999996.
* Margin distribution (margin: count): -33:1, -32:2, -31:4, -30:4, -29:10, -28:8, -27:13, -26:23, -25:54, -24:77, -23:93,
  -22:147, -21:227, -20:364, -19:465, -18:689, -17:1104, -16:1605, -15:2475, -14:3608, -13:5377, -12:8105, -11:12214,
  -10:18352, -9:27495, -8:41302, -7:61953, -6:92932, -5:139407, -4:209107, -3:313622, -2:430825, -1:706401, 0:759777,
  1:2729980, 2:1326113, 3:569409, 4:195683, 5:80885, 6:32148, 7:12426, 8:4672, 9:1580, 10:589, 11:217, 12:76, 13:28, 14:12;
  no decomposition: 2208336.  (The K = 5..10^6 run gives the same picture: 57.14 % / 22.08 %.)
* Largest margins: 14 at K = 9565938..9565947 (K = 2*3^14 + r, 0 <= r <= 9: a = 2+r <= A(14) = 11, j = 2, D(4^a * 2) = 0);
  13 at K = 3188646..3188657 (2*3^13 + r) and 4782969 = 3^14 (decomposition (14,0,1), D(1) = 1, margin 13);
  margin 12: 76 values.  Most negative: -33 at K = 6470455 (single decomposition (1,1,2156818),
  D(8627272) = 34), -32 at 2046928 and 8187708, -31 at 1017040, 4068156, 6140782, 8890708.
* Non-killed K WITH a decomposition: 2078065 (20.78 %). Where their first digit 2 sits (s = largest admissible s):
  - INSIDE 4^a (first2 < 2s+2, i.e. 4^a itself has a 2): 212147 (10.2 %) — killed by the 4^a block, not by the socket.
  - TRAP DOOR (first2 = 2s+2 exactly, L_(s+1) = 0 so the quadratic term alone produces the 2): 635701 (30.5 %).
  - CANCELLED (D(c) = s+1: the linear hit L_(s+1) = 2 is turned into a 1 by the quadratic term; first2 >= 2s+3): 635677 (30.5 %).
  - QUADRATIC ZONE (2s+2 < first2 <= 3s+1, killed by c's higher digits plus w): 55818 (2.7 %).
  - BEYOND QUADRATIC (first2 > 3s+1): 538722 (25.9 %).
  So the quadratic correction "explains the kill" directly for 30.5 % and *destroys* a linear kill for another 30.5 %;
  offset first2 - (2s+2) (non-killed K with decomposition): 0: 635701, 1: 423774, 2: 268823, 3: 179203, 4: 119434, 5: 79680,
  10: 10476, 15: 1368, 20: 180, 25: 17, 30..38: 7 values (max positive offset 38); negative offsets -5..-21 (odd, total
  212147) are the INSIDE-4^a class.
* Records of first2 for K <= 10^7: 1 (K=5), 2 (6), 4 (9), 7 (10), 10 (12), 11 (36), 13 (93), 15 (166), 21 (567), 27 (12729),
  28 (79570), 36 (124984), 42 (4538457; decomposition (3,0,168091), D(168091) = 7, margin -4).

**density.py — Theorem K numbers.** S = 6: delta_6 = 907348/1594323 = 0.569112 (tail 0.005068); S = 7: delta_7 = 0.570591
(tail 0.001867). ND density on residues mod 3^15: 0.220834 (series 0.220834). Empirical 10^7 value 0.5714 lies inside.

**omega.py — Attack OMEGA checks.**
* (B) D(4^a j) < infinity for all a <= 12, j <= 200; max 19 at (a,j) = (10,109).
* (A) Route A: digit 2 at position s+1+D(4^a j): 62/62 cases (pairs (0,1),(0,7),(1,1),(2,3),(4,5),(6,679),(12,97), s in [D,15]);
  and it is the first 2 whenever 4^a is quiet: 41/41.
* (C) Leading ternary digit of 4^(3^s j), s <= 400: frequency of digit 2 = 0.359 (j=1), 0.344 (2), 0.352 (5), 0.357 (7), 0.409 (11)
  against the equidistribution value 1 - log_3 2 = 0.369; min_s {3^s j alpha} = 0.0017, 0.0035, 0.0016, 0.0040, 0.0012 (order 1/400,
  i.e. no attraction to the quiet interval [0, log_3 2)). EVIDENCE that {3^s j alpha} behaves like a random sequence.
* (D) Top 60 ternary digits of 4^(a+3^s j) contain a 2: 11699/11700 for a <= 12, j <= 30, s <= 30. The single exception is
  (a,j,s) = (1,1,1), i.e. K = 4, 4^4 = 100111_3, which IS quiet: a positive control showing the method detects real quietness.
* (E) Quiet(4^K) <=> {K alpha} in T, checked digit by digit against 4^K for K = 0..39, 12729, 79570, 124984: 43/43.

-----------------------------------------------------------------------------------------------------------------------
## 4. Counterexample search against my own claims (including failures)

1. **Theorem Q fails for 3 | j as first stated.** With j = 3 j', the formula "digit at 2s+2 equals (L_(s+1)+2) mod 3" fails
   0/1500; the linear part of Theorem I still holds 1500/1500. The corrected statement d_(2(s+v)+2) = (L_(s+2v+1)+2) mod 3
   with v = v_3(j) holds 1500/1500 (with 3 !| j0). So the pinned Theorem I is fine for every j, but the quadratic edge
   formula pinned in the brief is only for 3 !| j. My first "corrected" guess tested 988/1500 because I let j0 be a multiple
   of 3 (wrong v); fixed.
2. **exp implementation bug (mine).** My first exp_3 stopped at the first vanishing term; but n - v_3(n!) is not monotone in n
   (v_3(9!) jumps by 2), so terms can revive (term 9 mod 3^6 = 243 != 0 after term 8 = 0). Fixed by summing to n = 2N+1 using
   v_3(n!) <= (n-1)/2. Cross-checked against exact rational arithmetic (exp(log 4) = 4 mod 3^12).
3. **admissible_decompositions bug (mine).** First version evaluated 4^a for a = K mod 3^s before checking a is small, i.e.
   4^(10^5)-sized numbers (47 mus per K). Fixed with A(s); cross-checked against a correct brute force (0 mismatches,
   16415 decompositions, K <= 20000). My first brute force itself was wrong (iterated a over multiples of 3^s) — 9664 false
   mismatches, corrected.
4. **Census bookkeeping.** The count-law line initially reported "MISMATCH": the census starts at n = 1 so the expected count is
   2^t - 1 (n = 0 has D = infinity); with that correction t = 1..15 agree exactly. The chunked accumulation in census_D.py is
   wrong for t = 15 (9915 vs 32767) because 3^15 straddles two chunks; an independent direct recount gives 32767 = 2^15 - 1.
5. **(D) "failure"** discussed above is K = 4 (genuinely quiet), not an error.
6. **Uniqueness of a (Theorem T)**: 20000 random (K <= 10^12, s <= 25) — no alternative a can satisfy 4^a < 3^(s+1); every
   enumerated decomposition satisfies all defining conditions.  **Theorem E**: for 3 <= K <= 3*10^5, no K = 0,1 mod 3 lacks a
   decomposition, and every K without one is 2 mod 3 (0 violations); over K = 5..10^7 all 2208336 decomposition-free K are 2 mod 3.
7. No counterexample found to: Theorem I (any j), Theorems S, S', D, C, TD; the socket prediction is exact on all K <= 10^7.

-----------------------------------------------------------------------------------------------------------------------
## 5. Attack OMEGA: analysis (task 4)

**(i) is Theorem M (PROVED).** Under Quiet(4^K), K >= 5, every admissible decomposition has D(4^a j) > s.

**(ii) What the top digits would require.** By Theorem TD, for K_s = a + 3^s j,
   Quiet(4^(K_s))  <=>  { a alpha + {3^s j alpha} } in T.
To refute (Omega) for a given (a, j) one must show Quiet(4^(a+3^s j)) for only finitely many s. The Archimedean route needs

   U(a,j):   { a alpha + {3^s j alpha} } not in T   for all but finitely many s,

and a sufficient (stronger, more explicit) condition is

   S(a,j):   { a alpha + {3^s j alpha} } in [log_3 2, 1)   for all s >= B(a,j)      (leading digit 2 eventually).

Status of these statements:
* S(0,j) is FALSE for every j >= 1 (PROVED, trivial): {3^s j alpha} has leading ternary digit 2 iff digit s of {j alpha} is 2,
  so S(0,j) would make {j alpha} eventually all 2's, hence rational — but alpha is irrational (4^p = 3^q has no solution).
* S(a,j) for a >= 1 is a condition on the orbit of {j alpha} under x -> 3x mod 1: the tails {3^s j alpha} must eventually stay
  in a fixed interval of length 1 - log_3 2 = 0.369 > 1/3. Such orbits exist (an uncountable, null, dimension-<1 set of
  starting points), so S(a,j) is not refutable in general; for the specific number j alpha it is not known — and it is expected
  to be FALSE (a random orbit visits [log_3 2,1) with frequency 0.369, never eventually).
* U(a,j) is weaker than S but still a statement about ONE specific irrational orbit avoiding ONE specific null closed set
  eventually. What is known: (Koksma 1935) for almost every beta the sequence {3^s beta} is equidistributed — a metric theorem
  that says nothing about a given beta; (Pisot 1938) ||lambda 3^s|| -> 0 forces lambda rational — far too weak; for no explicit
  irrational beta (sqrt 2, log 2, pi, ...) is it known whether {3^s beta} (or {2^s beta}) is dense, or whether it meets a
  prescribed interval only finitely often. Mahler's Z-number problem ({xi (3/2)^n} < 1/2 for all n) is the same type and is open
  since 1968. So U(a,j) is OPEN for every (a,j) to which Route A does not apply. Even the simplest instance (a,j) = (0,1) says
  "4^(3^s) is not quiet for all large s", a special case of the target itself.
* Evidence that U(a,j) is true (omega.py (C),(D)): frequencies 0.34-0.41 vs 0.369; no attraction to T in 5 x 400 samples;
  11699/11700 top-60-digit checks pass (the exception is the genuine K = 4).

**(iii) What can be said non-vacuously.**
* PROVED (OMEGA-2 / Route A): for every (a,j) with D(4^a j) < infinity the conclusion of (Omega) fails outright. Hence an
  (Omega)-witness (a,j), if any, must satisfy 4^a j u* in E. Combined with OMEGA-1: (Omega) together with a counterexample
  to the target implies "exists n >= 1 with n u* in E" — a Mahler-type statement about the 3-adic Cantor set (expected false:
  E is null and u* N is countable, so a "random" u* would satisfy D(n) < infinity for all n). Nothing non-vacuous can be said
  about that statement either; E does contain non-zero rationals (e.g. -1/2 = ...1111_3 and -1/4 = ...1010_3 are in E), so E is
  not "rationally sparse" in any obvious way.
* (Omega) itself: there is NO known mechanism that would make Quiet(4^K) imply Quiet(4^(a + 3^s j)) for large s. The socket
  machinery is one-directional (it produces 2's, never quietness), and all known transfer lemmas of the campaign (Bridge B /
  GT doubling, L1-POWER, L0r-POWER) are DESCENTS (quiet 4^K => quiet 4^(K') with K' < K), conditional on run structure.
  An ascent K -> a + 3^s j with s -> infinity would have to control ~0.63 * 3^s j digits using information about 4^K, which
  contains none of them (Theorem M: Quiet(4^K) only constrains the first s+1 digits of Z_s, i.e. of 4^a j u*).
* Therefore: (Omega) is an unproved, heuristically implausible lemma whose refutation for a given (a,j) is open except
  through Route A, and whose proof has no candidate mechanism. As a route to the target, Attack OMEGA is DEAD. The only
  rigorous product is the necessary condition margin(K) < 0 (Theorem M) and the reduction to "u* N intersects E".

-----------------------------------------------------------------------------------------------------------------------
## 6. Exact coverage of the linear socket (summary of task 3)

* The socket is a FINITE test per K (at most floor(log_3 K) decompositions, one a per s). It kills exactly the K with
  margin >= 0: 57.14 % of K in [5, 10^7]; the set has a natural density in [0.5706, 0.5725] (PROVED bracket), so the socket
  alone can never prove the target — it is silent on a set of density about 0.43.
* Of the silent K, 22.08 % (density 0.2208, all K = 2 mod 3) have no decomposition at all and die mod 9; 10.2 % of the
  remainder die inside their own 4^a block; 30.5 % die exactly at the quadratic edge 2s+2 (trap door); 30.5 % had a linear
  hit at L_(s+1) cancelled by the quadratic term and die later; 2.7 % die in the quadratic zone; 25.9 % die beyond position
  3s+1 where cubic and higher terms of the exponential are needed. The kill position grows at least like 2s+2 ~ 2 log_3 K
  for socket-silent K, which is the mechanism behind the first2 records (42 at K = 4538457).
* Exponents where the socket comes closest to failing: margin -1 (D(4^a j) = s+1): 706401 values in [5,10^7] (7.1 %);
  most negative margins -33 (K = 6470455), -32, -31 listed in Sec. 3. Strongest kills: margin 14 (K = 9565938..9565947).

-----------------------------------------------------------------------------------------------------------------------
## 7. Weakest remaining assumption / precise obstruction

1. For the target via this route: "for every (a,j), Quiet(4^(a+3^s j)) only finitely often". By Route A this reduces to
   **(beta) for every n >= 1, n u* not in E** (D(n) < infinity), which is open (Mahler-type; verified for n <= 10^8 and for
   4^a j with a <= 12, j <= 200 only). But even (beta) only refutes (Omega); it does not prove the target, because (Omega)
   is an unproved implication with no candidate mechanism.
2. For the socket as a tool: it is silent on a positive-density set (about 0.208 of all K have decompositions and are not
   killed). On those K the first 2 sits at position >= 2s+2, and for about a quarter of them beyond 3s+1, i.e. outside the
   range of the two-term expansion; no (a,j)-dependent quantity controls those digits the way D(4^a j) controls the linear
   window.
3. Metric heuristics (Koksma; the count law of Theorem C) predict both (beta) and U(a,j) true, but no technique is known for
   a specific irrational / specific 3-adic number.

-----------------------------------------------------------------------------------------------------------------------
## 8. Verdict

PARTIAL — socket statements (a),(b),(c) PROVED; D-census VERIFIED to 10^8 with all seven campaign D-values confirmed and the
exact count law PROVED; socket coverage measured to 10^7 (57.14 % killed, 0 prediction failures, density PROVED in
[0.5706, 0.5725]); Attack OMEGA DEAD as a route: (i) PROVED, (ii) the needed orbit statement is open in every case not
already covered by the proved Route A, (iii) the only non-vacuous output is the reduction "(Omega) + counterexample => some
n u* lies in E".
