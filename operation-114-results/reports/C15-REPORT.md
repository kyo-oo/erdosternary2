# C15 — OPERATION 114 — DIVISION C, SEAT 15 — INFINITE-FAMILY DESCENT TO THE PAID EXPONENTS

Seat mandate: (1) the PAID EXCEPTIONS structure (the only quiet powers of 4; the boundary K ≥ 5); (2) the DESCENT-TO-PAID program (sqrt / square / division transports; the "sqrt-descent chain 256 → 16 → 4 → 1"); (3) THE KILL QUESTION (does every quiet 4^K, K ≥ 5, descend by sqrt into the paid set — the infinite-descent kill); (4) verify everything exactly, hunt counterexamples.

**Workspace honesty note (VERIFIED).** `OPERATION-114-FULL-BRIEF.md` and `tools/verify_spine.py` do NOT exist in this sandbox (same situation banked by A12/B06/B08/B10/A14/C02). Used instead: `brief/BOSS-BRIEF-VERBATIM.md` (operation order, §6 acceptance conditions verbatim) + `SHARED-CONTEXT.md` + `tools/ustar.py`, whose self-test was re-run at seat start: **ALL TOOLKIT RECEIPTS PASS** (u* mod 3^20 = 235352482; digits; exp₃(3u*) = 4 mod 3^40; Theorems I/II spot checks; Theorem-III witness quiet_depth = 24). Sibling intel read in full: **A14** (rung-fate transducer, anchor descent, socket unification), **C02** (equivalent-source fibers, RAY-LOCK), plus A02 (cube-lift transport/death-regime law, cited) and SHARED-CONTEXT §2–§5.

Engines: `reports/work/C15/c15.py` (main battery) + `reports/work/C15/c15_adv.py` (adversarial battery); logs `reports/work/C15/c15_run.log`, `reports/work/C15/c15_adv.log` (exit 0 both). Exact big-int python3 only. **Totals: ≈ 2.23 × 10^6 named machine checks, 0 failures, plus TWO independent full censuses of all 9,999,995 exponents K ∈ [5, 10^7)** (every K individually exhibited with its first-2 row).

---

## 0. FIRES AT THE MANDATE'S OWN PREMISES (read this first — three premise errors)

The mandate's text contains three false premises, caught and refuted before any theorem-building:

1. **"K=2 (4^2 = 16 = 121₃ quiet)" is FALSE.** 16 = 121₃ — the middle digit is **2**. 16 is DIRTY. (The digit 2 is visible in the mandate's own string.)
2. **"2^n quiet ⟺ n ∈ {0,2,4,8} — the even quiet chain" is FALSE.** n = 4 gives 16 = 121₃, dirty. The true quiet 2-power index set is **n ∈ {0, 2, 8}**, i.e. **K = n/2 ∈ {0, 1, 4}** — matching SHARED-CONTEXT §1 exactly ("the only quiet powers of 4 are K = 0, 1, 4"). The mandate's "full quiet set below 512: {1,4,16,256}" is wrong at 16: it is **{1, 4, 256}**.
3. **"the paid chain 256 → 16 → 4 → 1 is the SQRT-descent chain" is FALSE as a quiet chain.** sqrt(256) = 16 = 121₃ is DIRTY — the chain breaks at its first step. (Also sqrt(4) = 2 = 2₃ dirty; only 1 → 1 survives.) The mandate's own later suspicion ("derive the parity structure and the exact sqrt-transport defect law") is resolved below — **the defect is total** (Theorem 1).

Confirmed from the mandate: 4^8 = 65536 = **10022220021₃** (string verified exactly) — dirty, first 2 at row 1, exactly as Theorem 1 predicts.

## 1. EXACT PROPOSED THEOREMS

**Notation.** d_p(X) = p-th ternary digit; Quiet(X) := all digits ∈ {0,1}; support S(X) := {p : d_p(X) = 1}; first2(X) := min{p : d_p(X) = 2} (∞ if quiet, recorded as −1). Powers of 4 indexed by K (4^K = 2^{2K}); powers of 2 indexed by n.

**THEOREM 1 (square-transport defect law — the PAIRING LAW; elementary, unconditional).**
Let N ≥ 1 be quiet with |S(N)| ≥ 2 and let p₀ < p₁ be the two smallest support positions. Then in N²:
d_r(N²) = 0 for r < 2p₀; d_{2p₀}(N²) = 1; d_r(N²) = 0 for 2p₀ < r < p₀+p₁; **d_{p₀+p₁}(N²) = 2** (carry-free).
In particular **first2(N²) = p₀+p₁ exactly**, and N² is dirty.

**COROLLARY 1.1 (characterization of quiet squares).** For quiet N: N² quiet ⟺ |S(N)| ≤ 1 ⟺ N ∈ {0} ∪ {3^m : m ≥ 0}.

**COROLLARY 1.2 (the 4-family transport laws).** For every K ≥ 1:
(i) ¬(Quiet(4^K) ∧ Quiet(4^{2K})) — the square transport kills; when 4^K is quiet, first2(4^{2K}) = p₁(4^K) (the second support position of 4^K).
(ii) **¬(Quiet(4^K) ∧ Quiet(2^K)): Quiet(4^K) ⟹ sqrt(4^K) = 2^K is DIRTY** — the sqrt-transport defect is TOTAL.
(iii) 2-family: ¬(Quiet(2^n) ∧ Quiet(2^{2n})) for all n ≥ 1; Quiet(2^m) with m even, m ≥ 2 ⟹ 2^{m/2} dirty.

**COROLLARY 1.3 (descent verdict).** The mandate's sqrt-descent kill program is **DEAD**: its transport hypothesis ("quiet 4^K has a quiet square root") is the exact negation of Corollary 1.2(ii). Every quiet power of 4 other than 1 has a dirty square root (exhibits: 4 → 2 = 2₃; 256 → 16 = 121₃); the unique quiet fixed point of sqrt is 1. No infinite descent exists through the value-sqrt map. Conversely the reverse (dirty → quiet) square transport is real: 2 → 4, 11 → 11111₃, **16 → 256** — the paid exception 256 is the square of a dirty number, which is exactly why the sqrt descent cannot be reversed into an ascent kill either.

**THEOREM 2 (paid structure — the exact quiet sets and the PAID TOWER).**
(i) 2^n ≡ 2 (mod 3) for every odd n ⟹ Quiet(2^n) ⟹ n even; and Quiet(2^n) ⟺ Quiet(4^{n/2}). The Erdős 2-conjecture and the campaign 4-conjecture have the same exception set **{1, 4, 256}**.
(ii) [Census, two independent engines] Quiet(4^K) ⟺ K ∈ {0, 1, 4} for **all K < 10^7** (extends the banked 300/500 by four orders of magnitude); equivalently Quiet(2^n) ⟺ n ∈ {0, 2, 8} for all n < 2·10^7. Every one of the 9,999,995 exponents K ∈ [5, 10^7) is exhibited with its first-2 row (max row in range: 42).
(iii) **PAID TOWER:** T₀ = 0, T_{i+1} = 4^{T_i}: 0 → 1 → 4 → 256 → 4^256 → …; Quiet(4^{T_i}) holds exactly for i ≤ 2; the tower of quietness **dies at rung 3** (4^256 = 4^{T₃} dirty, first 2 at row 6; 4^16 dirty at row 2). The paid exponent set {0,1,4} = {T₀, T₁, T₂} — the tower's quiet prefix — and the conjecture boundary K ≥ 5 excludes exactly {0,1,4}: **the paid exceptions are the complete quiet set below the line** (verified to 10^7).

**THEOREM 3 (cube-transport boundary).**
(i) For p < q: (3^p + 3^q)³ = 3^{3p} + 3^{2p+q+1} + 3^{p+2q+1} + 3^{3q} — quiet ⟺ the four exponents are distinct ⟺ **q ≥ p+2** (all coefficients 1); for q = p+1 the middle terms collide and carry into a guaranteed 2.
(ii) **4 = 3^0 + 3^1 is the UNIQUE power of 4 that is a two-term ternary sum** (proof in §3).
(iii) Cube-quiet transport EXISTS among quiet numbers (10 = 101₃ → 10³ = 1000 = 1101001₃ quiet) — the square transport is rigid (Theorem 1), the cube transport is not; but the 4-family sits in the dying case at every level (4³ = 64 = 2101₃; (4^4)³ = 4^12 dirty at row 10; banked A02 cube-lift kill). This delimits A02's law: the cube-lift kill is a power-family law, not a quiet-generic law.

**THEOREM 4 (the EXPONENT SOCKET).**
(i) (One-child digit law.) For every r ≥ 0, c ≥ 0, t ∈ {0,1,2}:
**d_{r+1}(4^{c + 3^r·t}) = (d_{r+1}(4^c) + t) mod 3.**
(r = 0: direct mod-9 arithmetic; r ≥ 1: the banked all-order identity 4^{3^r t} = exp₃(3^{r+1}·t·u*) with u* ≡ 1 mod 3.)
(ii) Let A_r := {classes mod 3^r : rows 0..r of 4^K clean} (well-defined since ord(4 mod 3^{r+1}) = 3^r). Then |A_1| = 2 and from every alive node exactly **one** child t* = (2 − d_{r+1}(4^c)) mod 3 dies at row r+1; hence **|A_r| = 2^r exactly**, and the number of classes mod 3^s dying at row p is 2^{p−1}·3^{s−p} — reproducing the banked class-kernel dispatch (729/486/324/216/144/96/64 deaths at rows 1–7, 128 survivors mod 3^7) exactly.
(iii) **A_∞ := ∩_r π_r^{-1}(A_r)** is a branching-2, variable-IFS 3-adic Cantor set (the forbidden digit t* varies: census 10900/10862/11004 for t* = 0/1/2 over levels 1–14). **Quiet(4^K) ⟺ K ∈ A_∞**; the paid exponents {0,1,4} are integer points of A_∞ (its only eventually-constant rays found to date); **the target conjecture ⟺ A_∞ ∩ Z_{≥5} = ∅ ⟺ the socket tree has exactly three eventually-constant rays (the 0-ray, 1-ray, 4-ray).**
(iv) (Digit form — the descent-to-paid in exponent space.) **first2(4^K) = 1 + min{r ≥ 0 : d_r(K) = t*(K mod 3^r)}** (level-0 convention t* = 2). The conjecture says: no integer K ≥ 5 avoids its position-dependent forbidden ternary digit at every position.

**THEOREM 5 (anchor descent — exact chart calculus; extends banked A04-B1 / A14-E(i)).**
The valid charts of K ≥ 1 are exactly the scales s with 3^s ≤ K, ⌊K/3^s⌋ ≢ 0 (mod 3), and anchor a = K mod 3^s ≤ a_max(s) := max{a : 4^a < 3^{s+1}} (a_max(1..14) = 1,2,3,3,4,5,6,7,7,8,9,10,11,11); then j = ⌊K/3^s⌋.
(i) (Anchor gate, unconditional.) Quiet(4^K) ⟹ Quiet(4^a) for EVERY valid-chart anchor a of K.
(ii) (Minimal descent, banked restated.) For the minimal quiet K ≥ 5 (if any): every anchor a ∈ {0,1,4} — **the exponent descends to the paid exponents at every valid scale.**
(iii) (Exact dirty-anchor kill.) If the minimal-scale valid chart of K has anchor a₁ with 4^{a₁} dirty, then **first2(4^K) = first2(4^{a₁}) exactly**.
(iv) (Statistics, K ∈ [5, 10^6).) mean #valid charts per exponent = 0.821; 220,835 chart-less K; anchor-value histogram (0: 333,332; 1: 333,331; 2: 111,110; 3: 37,036; 4: 4,115; 5: 1,371; 6: 457; 7: 152; 8: 16; 9: 5); **629,012 paid-descent-admissible K — every one dirty** (the descent lands on paid anchors, and the socket kills deeper: the deepest admissible dies at row 36, K = 124,984); all 7 exponents in [5,10^6) with death row ≥ 30 are paid-descent-admissible.

## 2. NEW MATHEMATICAL OPERATION / CONSTRUCTION

**(a) The pairing defect** p₀+p₁: for quiet N, the convolution (Σ3^p)² has exactly one representation of 2p₀, none in (2p₀, p₀+p₁), and exactly two ordered representations of p₀+p₁ — a carry-free forced 2. This converts the square map on quiet numbers into an exact oracle: first2(N²) = p₀(N)+p₁(N).
**(b) The EXPONENT SOCKET A_∞** (this seat's object): the 3-adic survivor set of exponents read through the one-child digit law — the conjecture as an integer-point exclusion on a variable-IFS Cantor set of exponents, with the per-position forbidden digit t*(K mod 3^r). Companion of the banked C11b socket M∞ = u*⁻¹E (fixed IFS): two branching-2 sockets, A_∞ = {K : exp₃(3Ku*) ∈ E} vs M∞ = {x : xu* ∈ E}, both with integer-point problems equivalent in shape to the target.
**(c) The PAID TOWER** T_{i+1} = 4^{T_i} as the structural organizer of the exception set: the paid exponents are the tower's quiet prefix {T₀,T₁,T₂}, the paid values its next rung {1,4,256} ⊂ quiet numbers, and the tower dies at T₃ = 256 (4^256 dirty at row 6).

## 3. FULL DERIVATION (every step)

**D1 (Theorem 1).** Write N = Σ_{p∈S} 3^p (quiet ⇒ digits are 0/1). Then N² = Σ_{(p,q)∈S²} 3^{p+q}: the pre-carry count at row r is c_r = #{(p,q) ∈ S×S : p+q = r}. Carries resolve digit-by-digit: digit_r = (c_r + carry_r) mod 3, carry_{r+1} = ⌊(c_r + carry_r)/3⌋. For r < p₀+p₁: any pair with p+q = r has min(p,q) = p₀ unless both ≥ p₁ (sum ≥ 2p₁ > p₀+p₁ > r); if one equals p₀ the other is r−p₀ < p₁, hence = p₀ (no support in (p₀,p₁)). So the only pair with sum < p₀+p₁ is (p₀,p₀): c_{2p₀} = 1, all other c_r = 0 for r < p₀+p₁ — no carry is ever generated below row p₀+p₁ (counts ≤ 1 < 3). At r = p₀+p₁: pairs are exactly (p₀,p₁) and (p₁,p₀) (both ≥ p₁ ⇒ sum ≥ 2p₁; one = p₀ ⇒ other = p₁; both = p₀ ⇒ 2p₀). So c_{p₀+p₁} = 2 with carry-in 0: **digit 2**, no carry-out. Hence first2(N²) = p₀+p₁. ∎ (Uses only digits ∈ {0,1}; no other hypothesis.)

**D2 (Corollaries 1.1–1.3).** 1.1: |S| ≤ 1 ⟺ N ∈ {0} ∪ {3^m}; then N² = 0 or 3^{2m}, quiet. |S| ≥ 2 ⇒ Theorem 1 kills. 1.2(i): N = 4^K quiet, K ≥ 1: 4^K is even, hence not a power of 3 and not 0, so |S| ≥ 2 (an even number with one nonzero ternary digit is 3^m, odd) — Theorem 1 applies to N: (4^K)² = 4^{2K} dirty, at row p₁(4^K). (ii): suppose Quiet(4^K) ∧ Quiet(2^K), K ≥ 1: 2^K is even ⇒ |S(2^K)| ≥ 2 ⇒ Theorem 1: (2^K)² = 4^K dirty — contradiction. (iii): same argument with N = 2^n; contrapositive for the sqrt form: Quiet(2^m), m = 2n even, n ≥ 1 ⟹ 2^n dirty (else Theorem 1 kills 2^m). 1.3 is a direct reading: the descent hypothesis is refuted at its transport step; exhibits 4→2, 256→16, 1→1 (|S(1)| = 1 — the fixed point). ∎

**D3 (Theorem 2).** (i) 2 ≡ −1 (mod 3) ⇒ 2^n ≡ 2 (mod 3) for odd n ⇒ d_0 = 2. Even n = 2K: 2^n = 4^K. (ii) is the census (§4, two engines). (iii) 4^0 = 1, 4^1 = 4, 4^4 = 256 quiet (direct); 4^256 first 2 at row 6 and 4^16 at row 2 (exhibited), so T₃ = 256 is a dirty exponent; {T₀,T₁,T₂} = {0,1,4} = the paid exponent set. ∎

**D4 (Theorem 3).** (i) (3^p+3^q)³ = 3^{3p} + 3·3^{2p+q} + 3·3^{p+2q} + 3^{3q} = 3^{3p} + 3^{2p+q+1} + 3^{p+2q+1} + 3^{3q}; the exponents are strictly ordered 3p < 2p+q+1 < p+2q+1 < 3q iff q ≥ p+2 (check each inequality; the middle one 2p+q+1 < p+2q+1 ⟺ p < q; 2p+q+1 < p+2q+1 ⟺ p<q; 3p < 2p+q+1 ⟺ p < q+1; p+2q+1 < 3q ⟺ p+1 < q); distinct exponents with coefficient 1 ⇒ quiet. For q = p+1: 2p+q+1 = p+2q+1 = 3p+3 ⇒ coefficient 2 at that row, carry-free (nothing below except 3p with coefficient 1) ⇒ dirty. (ii) Suppose 4^K = 3^p + 3^q, p < q. If p ≥ 1 then 3 | 4^K, impossible ⇒ p = 0. Then v₃(4^K − 1) = q; LTE gives v₃(4^K − 1) = v₃(4−1) + v₃(K) = 1 + v₃(K) (receipt: verified K ≤ 300), so q = 1 + v₃(K), K = 3^{q−1}w with 3 ∤ w. If w ≥ 2: 4^K = (4^{3^{q−1}})^w ≥ (1+3^q)² > 1 + 3^q (since v₃(4^{3^{q−1}} − 1) = q ⇒ 4^{3^{q−1}} ≥ 1+3^q). So w = 1, K = 3^{q−1}, and 4^{3^{q−1}} − 1 = 3^q exactly: q = 1 gives 4 − 1 = 3 ✓; q ≥ 2 gives (4^{3^{q−1}} − 1)/3^q ≥ 63/9 = 7 > 1 (and increasing) ⇒ > 3^q. Unique: K = 1, 4 = 3^0 + 3^1. (iii) exhibits. ∎

**D5 (Theorem 4).** (i) r = 0: 4^t ≡ 1 + 3t (mod 9) ⇒ 4^{c+t} ≡ 4^c(1+3t) (mod 9) ⇒ d_1(4^{c+t}) = (d_1(4^c) + t·4^c) mod 3 = (d_1(4^c)+t) mod 3 (4^c ≡ 1 mod 3). r ≥ 1: the banked all-order identity gives 4^{c+3^r t} = 4^c·exp₃(3^{r+1}tu*). Now exp₃(3^{r+1}tu*) − 1 = 3^{r+1}tu*·(1 + 3^{r+1}·z) (the k ≥ 2 terms have v₃ ≥ 2r+2 ≥ r+2), so 4^{c+3^r t} − 4^c = 3^{r+1}·V with V ≡ 4^c·t·u* ≡ t (mod 3) (u* ≡ 1, 4^c ≡ 1). Rows 0..r unchanged; row r+1 shifts by t mod 3. ∎ (ii) Rows 0..r of 4^K depend only on K mod 3^r (ord(4 mod 3^{r+1}) = 3^r, LTE: v₃(4^{3^r}−1) = r+1). A_{r+1} ⊆ {children of A_r}: a dead parent class forces dead children (rows 0..r inherited). Each alive parent c has, by (i), exactly one child t* with row r+1 = 2, two with row r+1 ∈ {0,1} — those two are alive through row r+1. Induction: |A_r| = 2^r. Class-count at row p mod 3^s: each of the 2^{p−1} alive classes mod 3^{p−1} kills exactly one child per level, giving 2^{p−1}·3^{s−p}. ∎ (iii) K ∈ A_∞ ⟺ rows 0..r clean ∀r ⟺ Quiet(4^K) (rows above the top of 4^K are 0). Integer K's tree path (K mod 3^r)_{r≥1} is eventually constant (= K for 3^r > K); conversely every eventually-constant path is the path of its limit value. (iv) follows from (i): walking K's own digits d_r(K) = t against t*(K mod 3^r), the first collision is exactly the first level where K's class leaves the tree, i.e. the first 2-row. ∎

**D6 (Theorem 5).** Chart validity: K = a + 3^s j, j ≥ 1, 3 ∤ j, 4^a < 3^{s+1}. Then a ≡ K (mod 3^s) and 0 ≤ a < (s+1)·log₄3·… < 3^s (s ≥ 1), so a = K mod 3^s is forced; j = ⌊K/3^s⌋; 3 ∤ j ⟺ d_s(K) ≠ 0; j ≥ 1 ⟺ 3^s ≤ K. (i) LTE: v₃(4^{3^s j} − 1) = s+1 (3 ∤ j) ⇒ 4^K ≡ 4^a (mod 3^{s+1}); with 4^a < 3^{s+1}, rows 0..s of 4^K ARE the digits of 4^a. A 2 in 4^a (which must sit at row ≤ s) is a 2 in 4^K. (ii) is A04-B1/A14-E(i) in this calculus (minimality kills anchors a ≥ 5, and a < K for K ≥ 5 since a ≤ a_max(s) ≤ (s+1)·log₄3 with 3^s ≤ K). (iii) rows 0..s₁ of 4^K = digits of 4^{a₁} ⇒ the first 2 among them is first2(4^{a₁}) and no earlier row can hold a 2. (iv) census. ∎

## 4. MACHINE VERIFICATION (receipts; all in `reports/work/C15/c15_run.log`, `c15_adv.log`; exit 0)

**R0 toolkit.** `tools/ustar.py` re-run: ALL TOOLKIT RECEIPTS PASS (u* mod 3^20, digits, exp₃(3u*)=4, Theorems I/II spot checks, Theorem-III witness qd=24).

**R1 PAID SET (census, two engines).**
- Direct full check K ≤ 600: quiet set = {0,1,4} (extends banked 300/500).
- Dispatch mod 3^7 (pow-built): rows 1–7 death histogram = **[729, 486, 324, 216, 144, 96, 64]** == banked class-kernel dispatch; survivors **128 = 2^7**; formula 2^{p−1}·3^{7−p} exact.
- **Census engine 1** (dispatch + adaptive modular scan): all 999,995 K ∈ [5, 10^6) dirty; max death row 36 at K = 124,984; top-12 recorded.
- **Census engine 2** (survivor tree, pow-built): |A_r| = 2^r for r = 1..15 asserted; **tree membership reproduces engine 1's first-2 row on ALL K < 10^6** (quiet K's agree at −1).
- **Engine 1 extended to K < 10^7**: 9,999,995/9,999,995 dirty (3.2 s); 2,500 random-K tree cross-check OK; deep tail: rows 8–30 counts [195084, 130065, 86690, 57809, 38541, 25683, 17135, 11374, 7645, 5150, 3359, 2239, 1504, 990, 706, 413, 290, 210, 124, 94, 54, 42, 30] (ratio ≈ 2/3 per level), rows 31–42 = [16,14,7,3,3,2,–,–,–,–,1,2]; **champions: K = 9,267,817 and 4,538,457 (row 42), K = 8,270,298 (row 41)** — each re-verified by two further methods (tree membership + single-pow full-prefix digit check); champions' charts all have paid anchors.
- 2-family: 500 random odd n < 2·10^7: 2^n ≡ 2 (mod 3) — with the census: Quiet(2^n) ⟺ n ∈ {0,2,8} for all n < 2·10^7.

**R2 PAIRING LAW.** Exhaustive: all 8,191 quiet N < 3^13 — 13 singletons (= 3^p, squares quiet), 8,178 with |S| ≥ 2: **first2(N²) = p₀+p₁, all rows below verified digit-exact** (1 at 2p₀, 0 elsewhere); characterization 0 exceptions. Random: 3,000 big quiet N (supports ≤ 60) + 7 tight clusters ({0,1}, {0,1,2}, … {0..7}) + 60 dense supports (20–24 points in [0,40)): first2 = p₀+p₁ always — **no carry interference can mask the pairing 2**. 4-family: quiet K ∈ {1,4} in [1,600]: first2(4^{2K}) = p₁(4^K) and 2^K dirty (exhibits 16 = 121₃ row 1; 65,536 = 10022220021₃ row 1). Quiet-square census M < 1500: quiet roots = {0} ∪ {3^p} only; 54 dirty roots with quiet squares (2→4, 11→11111₃, **16→256**).

**R3 CUBE.** All 325 pairs 0 ≤ p < q ≤ 25: N³ quiet ⟺ q ≥ p+2, exact. 2-support powers of 4 for K ≤ 800: only K = 1. LTE receipt v₃(4^K−1) = v₃(K)+1, K ≤ 300 exact. Exhibits: 10 = 101₃ → 1000 = 1101001₃ quiet; 64 = 2101₃ dirty; 4^12 dirty row 10.

**R4 EXPONENT SOCKET.** One-child law: **24,570 child checks** (r = 1..12, every alive node, all t ∈ {0,1,2}): row r+1 of child = (d_{r+1}(4^c)+t) mod 3, the t* child has digit exactly 2 — 0 mismatches; r = 0 case checked directly (mod 9). |A_r| = 2^r (r ≤ 15). **Socket digit law verified on ALL K < 10^6**: first2(4^K) = 1 + min{r : d_r(K) = t*(K mod 3^r)}. t* histogram {0: 10900, 1: 10862, 2: 11004} — variable IFS. Paid exponents' paths avoid their forbidden digits at every position (r = 1..8 printed).

**R5 ANCHOR DESCENT.** Chart identity 4^K ≡ 4^a (mod 3^{s+1}): 400/400 random valid charts. Chart statistics and the paid-descent-admissible census as in Theorem 5(iv). **Exact dirty-anchor kill (Theorem 5(iii)) verified on every K < 10^6 with a dirty minimal-scale anchor** (no sampling). Deep champions (death row ≥ 30, seven in [5,10^6)): all paid-descent-admissible.

**R6 FIRES + TOWER.** 16 = 121₃ dirty; 2 = 2₃; 4 = 11₃; 256 = 100111₃; 65,536 = 10022220021₃ (mandate's string CONFIRMED) dirty at row 1; 4^256 dirty at row 6; 4^16 dirty at row 2; sqrt chains and division receipts; odd-n mod-3 receipt.

**Adversarial battery (c15_adv.log).** A1 deep tail + champions (above). A2: 500 random dead classes mod 3^6 — all 3 children each die at row ≤ 6 (death inherited; no resurrection). A3: pairing carry-hunt (above). A4: odd 2-powers. A5: champion K = 124,984 = 20100110001₃, chart (4,1) — anchor paid, depth 36. A6: paid socket paths. A7: 2-family statement.

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN ARGUMENT

1. **"Some quiet N has a quiet square despite |S| ≥ 2"** — exhaustive < 3^13 (8,178 cases), random big, dense-support carry-hunt: none. The proof is elementary; the receipts corroborate.
2. **"Carries might mask the pairing 2"** — impossible by construction (rows < p₀+p₁ have counts ≤ 1); hunted anyway with dense supports: 60/60 clean.
3. **"Some K ≥ 5 is quiet"** — two independent full censuses to 10^7, cross-checked per-K on 10^6 + 2,500 samples + champions re-verified by two further methods: none. Deepest dirty: row 42 at K = 9,267,817.
4. **"The one-child law fails at some node"** — 24,570 exhaustive child checks r ≤ 12 + tree-rebuild agreement r ≤ 15: none.
5. **"A dead class resurrects at a deeper level"** — A2: 1,500 child checks: none.
6. **"The socket digit law mispredicts"** — verified on all K < 10^6: none.
7. **"The dirty-anchor kill is off by a row"** — verified exactly on every affected K < 10^6.
8. **"A quiet 4^K with quiet sqrt exists beyond the census"** — cannot occur at ANY K: Theorem 1.2(ii) is a proof, not a census claim.
9. **"16 might be quiet (mandate's premise)"** — refuted: 16 = 121₃.
10. **Edge cases**: K = 0 (the fixed point), chart-less K (220,835 — vacuously descent-admissible, all dirty), the paid exponents' own charts (K=4: [(1,1)]; K=256: [(1,1)]; K=0,1: none).

## 6. WEAKEST REMAINING ASSUMPTION

Theorems 1, 3, 4(i)–(ii), 5(i),(iii) are **unconditional** (elementary arithmetic + the banked all-order identity + LTE; full proofs above). No conjectural input is load-bearing anywhere. Precisely labeled non-theorem content:
1. **The census (Theorem 2(ii)) is finite computation** — every claim is a per-K exhibited kill (exact, not statistical), but it is evidence about [5, 10^7) only, per acceptance condition 11 no victory is claimed from it.
2. **Theorem 4(iii)'s "only eventually-constant rays = {0,1,4}" is the conjecture itself** — the socket reformulation is an equivalence (proved), not new leverage; the integer-point exclusion A_∞ ∩ Z_{≥5} = ∅ remains open (parallel in shape to C11b's M∞ ∩ Z_{>0} = ∅, but a DIFFERENT set — A_∞ has a variable IFS, so Division D's fixed-IFS machinery does not transfer verbatim).
3. **Theorem 5(ii)** uses the standard minimal-counterexample frame (as banked A04-B1/A14-E(i)); the anchor-quiet set {0,1,4} is census-verified to a = 500 (A14-R5; here re-confirmed K ≤ 600).
4. The champions' deep quietness (rows 36–42) is exact per-K verified data, not a law.

## 7. CONTRIBUTION TO THE TARGET (∀ K ≥ 5, ∃p: d_p(4^K) = 2)

- **The mandate's descent-to-paid program is resolved — negatively at value level, structurally at exponent level.** All value-level transports are now exact theorems of DEATH: sqrt (Corollary 1.2(ii): quiet ⟹ sqrt dirty — the hoped descent is impossible), square (1.2(i)), and the division exhibits (256/4 = 64 = 2101₃ dirty). The infinite-descent kill via sqrt is DEAD, and this is a proof, not a failure report — it closes an entire lane and prevents Division I from having to kill it later. No gap-jump analysis is needed: the transport fails at its first step for every exponent ≥ 1.
- **The surviving descent is the EXPONENT SOCKET A_∞** (Theorem 4): the conjecture becomes the integer-point exclusion on a branching-2 variable-IFS set with an exact per-position forbidden-digit law. This gives Division J a second socket (besides C11b's M∞) with full tree machinery: |A_r| = 2^r, the one-child law, the digit form of the kill, and the census calibration (max death row 42 at 10^7; deep tail ratio 2/3).
- **Census extension by four orders of magnitude** (K < 10^7, n < 2·10^7, two engines + banked-histogram cross-match): the paid set {1,4,256} is complete in range — the strongest finite evidence base for the target now on file, with named champions (K = 9,267,817, depth 42) as calibration targets for Divisions A/D.
- **The pairing law is a new exact tool** for any seat manipulating quiet numbers: first2(N²) = p₀+p₁ is an exact oracle; it also explains WHY the paid exceptions are square-free of each other (256 is nobody's quiet square except dirty 16's) and bounds all future "amplification by squaring" ideas — they die on arrival.
- **The mandate's premise errors are corrected on the record** (16 dirty; {0,1,4} not {0,1,2,4}; 4^8 string confirmed) — downstream seats must not build on the false chain.
- For J02/J04: dependency graph contribution — [value-level descent: DEAD by Theorem 1] + [exponent-level descent: A_∞ ∩ Z_{≥5} = ∅ ⟺ target] + [anchor descent: exact, lands on {0,1,4} unconditionally]. The remaining obstruction is exactly the socket integer exclusion, now in two independent socket coordinate systems.

**STATUS: STRONG (RESEARCH RESULT — exact transport-defect theorems + census + socket reformulation; NOT closure).** Theorems 1–5 proved from banked/elementary inputs; ≈ 2.23 × 10^6 named checks + two full 10^7-censuses, 0 failures; the descent-to-paid lane is fully mapped with its value-level branch refuted unconditionally.

## 8. LEAN DEPENDENCIES

- **All-order identity 4^m = 4^c·exp₃(3^{s+1}·j·u*)** (banked §3, Lean-verified) + **u* ≡ 1 (mod 3)** — Theorem 4(i) one-child law (new proof route, machine-verified r ≤ 12).
- **LTE for p = 3** (Mathlib `padicVal`/LTE: v₃(4^{3^s j}−1) = s+1; v₃(4^K−1) = 1+v₃(K)) — Theorem 3(ii), Theorem 5 chart identity, ord(4 mod 3^{r+1}) = 3^r (banked C02-B(i)).
- **A04-B1 / A14-E(i) anchor descent** (sibling, machine-verified) — restated and made exact in the chart calculus of Theorem 5.
- **C11b socket M∞** (IFS, census) — comparison object only (Theorem 4(iii) discussion); no claim transferred from it.
- Mathlib basics: Z/3^N unit arithmetic, ternary digits, geometric sums (not needed elsewhere — Theorems 1, 3 are elementary and self-contained).
- No HFTAIL; no sorry/admit/axiom-as-verified; no GhostRay; no fixed-width selector; no assumption that a linear hit survives nonlinear correction; no finite-computation victory claim; acceptance conditions §6 respected (all universality claims are proofs from banked inputs; all finite data labeled evidence).
