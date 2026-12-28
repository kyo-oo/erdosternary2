# derive_B4b — `tower_reflection` and `window_word`: complete derivations + numerics

Campaign: astra/u-star-selector, swarm `GSTMahlerSixExclusions.lean` (§2 The reflection law, §3 The window laws).
Receipts: `reflect_check.py` (exact big-int, σ = 0..6), `windowword_check.py` (modular, σ = 1..30 × six m),
plus independent PARI spot-checks (second weapon). All scripts in this directory; outputs quoted below.

## VERDICTS (one line each)

* **TARGET 1 `tower_reflection` — TRUE EXACTLY AS STATED, for every σ ∈ ℕ.**
  The I26 sketch is *correct* for σ ≥ 1; σ = 0 is the one-line case k = 2. The prompt's binomial-route
  worry ("3^(σ+1)·c_σ² term not divisible by 3^(2σ+1)") is resolved by an **exact cancellation**: the
  j = 2 binomial term of the double-depth expansion contributes 2·3^(σ+1)·((3^σ−1)/2)·c_σ² =
  3^(σ+1)·(3^σ−1)·c_σ², which completes the cube-law's 3^(σ+1)·c_σ² to 3^(σ+1)·3^σ·c_σ² = 3^(2σ+1)·c_σ² ≡ 0.
* **TARGET 2 `window_word` — TRUE for the six m ∈ {±1, ±5, ±7} (every σ; σ = 0 trivial), and for every
  odd m with |m| < 3^(σ+1). The skeleton's unrestricted statement (arbitrary m : ℤ) is FALSE**:
  `ThinSolution 0 0` holds vacuously and gives 8·windowSecond − (0²−4) = 4 ≢ 0 (mod 3) at σ = 1.
  Repair: add `hm : m ∈ {1, −1, 5, −5, 7, −7}` (or `Odd m ∧ |m| < 3^(σ+1)`). A general-m law with an
  explicit floor correction `j` is given in §2.6 — for the six m, j = 1 exactly.
* Both targets share one engine, **Lemma A (δ-shape)**, proven from `lte_cube_law`/`c_succ_eq` +
  `wave_word_freeze` only. **No LTE valuation of 4^K − 1 is needed anywhere**: the binomial expansion
  *is* the divisibility.

---

## §0. Objects and repo anchors

* `c n = (4^(3^n) − 1)/3^(n+1)` (`GSTTowerFire.c`); exact decomposition
  `four_pow_three_pow_eq : 4^(3^n) = 1 + 3^(n+1) * c n`.
* Cube law (`c_succ_eq` in GSTTowerFire.lean; identical shape `lte_cube_law` on `lteCoeff` in
  GSTHypothesisKill.lean §6, `rfl`):
  **c(s+1) = c s + 3^(s+1)·(c s)² + 3^(2s+1)·(c s)³.**
* Freeze (`wave_word_freeze`): **v ≤ w ⟹ c w ≡ c v (mod 3^(v+1))**.
* δ_s := c(s+1) − c(s) = 3^(s+1)·(c s)² + 3^(2s+1)·(c s)³ (exact).
* `ThinSolution m u : ∀ k ≥ 1, (3:ℤ)^k ∣ 2u·c(k−1) − m`.
* `windowFirst σ K := (4^K − 1)/3^(σ+1)` (exact division — integrality by the binomial read W1),
  `windowSecond σ K := windowFirst σ K / 3^(σ+1)` (ℕ floor). K = 3^σ·u.
* Six m: {±1, ±5, ±7} — odd, ≢ 0 mod 3, |m| ≤ 7.

---

## §1. TARGET 1 — `tower_reflection`

**Theorem (tower_reflection, σ : ℕ).** ∃ k : ℕ, **2·c(2σ) + c(σ+1) = 3·c(σ) + 3^(2σ+1)·k**.
(Equivalently 2·c(2σ) + c(σ+1) − 3·c(σ) ≡ 0 mod 3^(2σ+1). Note k ≥ 0 since c is increasing.)

### 1.1 Lemma A (δ-shape) — the shared engine

**Lemma A.** For all σ ≤ s (in fact all s ≥ σ−1, but we use σ ≤ s < 2σ):
  **δ_s ≡ 3^(s+1)·(c σ)² (mod 3^(2σ+1)).**

*Proof.* δ_s = 3^(s+1)·(c s)² + 3^(2s+1)·(c s)³ (cube law).
* Second summand: 3^(2s+1)·(c s)³ ≡ 0 (mod 3^(2σ+1)) because 2s+1 ≥ 2σ+1 (s ≥ σ). *(V1)*
* First summand: freeze (v = σ, w = s) gives c s ≡ c σ (mod 3^(σ+1)); hence
  (c s)² − (c σ)² = (c s − c σ)(c s + c σ) ≡ 0 (mod 3^(σ+1)); *(V2)* therefore
  3^(s+1)·((c s)² − (c σ)²) ≡ 0 (mod 3^(s+σ+2)), and s+σ+2 ≥ 2σ+1 ⟺ s ≥ σ−1. *(V3)* ∎

### 1.2 Main proof (δ-ladder telescoping — the I26 sketch, made rigorous; σ ≥ 1)

Telescoping identity (exact, induction on the ladder):
  2·c(2σ) + c(σ+1) − 3·c(σ) = 2·(c(2σ) − c(σ)) + (c(σ+1) − c(σ))
  = 2·Σ_{s=σ}^{2σ−1} δ_s + δ_σ = **3·δ_σ + 2·Σ_{s=σ+1}^{2σ−1} δ_s**.

Apply Lemma A to each summand (all indices satisfy σ ≤ s ≤ 2σ−1):
  3·δ_σ + 2·Σ_{s=σ+1}^{2σ−1} δ_s ≡ 3·3^(σ+1)·c_σ² + 2·c_σ²·Σ_{s=σ+1}^{2σ−1} 3^(s+1)  (mod 3^(2σ+1)).

Geometric sum (σ ≥ 1, so the range σ+2 ≤ t ≤ 2σ is legitimate; for σ = 1 it is empty and the formula
still returns 0): Σ_{t=σ+2}^{2σ} 3^t = (3^(2σ+1) − 3^(σ+2))/2, hence
  2·Σ_{s=σ+1}^{2σ−1} 3^(s+1) = 3^(2σ+1) − 3^(σ+2).

So the total is ≡ c_σ²·(3^(σ+2) + 3^(2σ+1) − 3^(σ+2)) = **c_σ²·3^(2σ+1) ≡ 0 (mod 3^(2σ+1))**. ∎ (σ ≥ 1)

**σ = 0:** 2·c(0) + c(1) = 2·1 + 7 = 9 = 3·c(0) + 3^1·2 ⟹ **k = 2**. (The sketch's middle equality
"3^(σ+2) + 2Σ = 3^(2σ+1)" fails at σ = 0 — the geometric formula range is empty in the wrong way — but
the theorem still holds; Lean needs this one case split.)

### 1.3 Resolution of the prompt's binomial-route worry (why the identity does NOT fail)

Direct route: 4^(3^(2σ)) = (4^(3^σ))^(3^σ) = (1 + 3^(σ+1)·c_σ)^(3^σ) = 1 + 3^(2σ+1)·c(2σ), i.e.
  3^(2σ+1)·c(2σ) = Σ_{j≥1} C(3^σ, j)·3^(j(σ+1))·c_σ^j.

Binomial-term valuations (using **v₃(C(3^σ, j)) = σ − v₃(j)** for 1 ≤ j ≤ 3^σ — Kummer/carries; the
Lean route avoids this lemma, it is only needed for the cross-check):

| j | C(3^σ,j) valuation | total v₃(C·3^(j(σ+1))) | after ÷3^(2σ+1) |
|---|---|---|---|
| 1 | σ | 2σ+1 | 0 (this *is* the c_σ term) |
| 2 | σ (C = 3^σ(3^σ−1)/2) | 3σ+2 | σ+1 |
| 3 | σ−1 (C = 3^σ(3^σ−1)(3^σ−2)/6) | 4σ+2 | 2σ+1 |
| ≥4 | ≥ σ − v₃(j) | ≥ σ − v₃(j) + j(σ+1) ≥ 3σ+3−σ = 2σ+3 (v₃(j) ≤ log₃ 3^σ = σ) | ≥ 2σ+2 |

Hence **(R1)**: c(2σ) ≡ c_σ + 3^(σ+1)·((3^σ−1)/2)·c_σ² (mod 3^(2σ+1)), all j ≥ 3 terms being ≡ 0.
Cube law at σ: **(R2)**: c(σ+1) ≡ c_σ + 3^(σ+1)·c_σ² (mod 3^(2σ+1)) (its 3^(2σ+1)·c_σ³ term ≡ 0).

Now combine — and here is the step the worry missed. 2·(R1) + (R2) gives
  2·c(2σ) + c(σ+1) ≡ 3·c_σ + 3^(σ+1)·c_σ²·(2·(3^σ−1)/2 + 1) (mod 3^(2σ+1))
  = 3·c_σ + 3^(σ+1)·c_σ²·(3^σ − 1 + 1) = **3·c_σ + 3^(2σ+1)·c_σ² ≡ 3·c_σ (mod 3^(2σ+1)**). ∎

The prompt's objection stopped at "the 3^(σ+1)·c_σ² piece of c(σ+1)'s cube law has v₃ = σ+1 < 2σ+1" —
true in isolation, but 2·c(2σ) carries the j = 2 piece 2·3^(σ+1)·((3^σ−1)/2)·c_σ² = 3^(σ+1)(3^σ−1)·c_σ²
(v₃ = σ+1 also *in isolation*), and the two *sum* to 3^(σ+1)·3^σ·c_σ² = 3^(2σ+1)·c_σ². Exact receipt
(σ = 2, c_σ = 9709): 3^(σ+1)c_σ² = 2545146387, 2·3^(σ+1)((3^σ−1)/2)c_σ² = 20361171096, sum =
22906317483 = 243·94264681 = 3^(2σ+1)·c_σ². **There is no failure; the cancellation is exact.**

### 1.4 Numerics (reflect_check.py, exact integers; σ = 0..6)

```
[T0] cube-law tower == closed form (4^(3^n)-1)/3^(n+1), n = 0..12 : PASS
     c_0..c_4 = [1, 7, 9709, 222399981598543, 24057640120673299065081231814259802792690247621]
[T1] sigma=0: k = 2   [k mod 3 = 2]
[T1] sigma=1: k = 1078   [k mod 3 = 1]
[T1] sigma=2: k = 198005..362406 (45 digits)   [k mod 3 = 1]
[T1] sigma=3: k = 333477..326710 (433 digits)  [k mod 3 = 1]
[T1] sigma=4: k = 673675..585702 (3942 digits) [k mod 3 = 1]
[T1] sigma=5: k = 699504..266038 (35541 digits) [k mod 3 = 1]
[T1] sigma=6: k = 181856..457446 (319948 digits)[k mod 3 = 1]
[T2] Lemma A: delta_s == 3^(s+1)*c_s^2 [MOD 3^(2s+1)] for s<=t<2s, s = 0..6 : PASS
[T3] G1, G2, I26 chain 3^(s+2)+2*G2 = 3^(2s+1); 3*delta+2*sum == c^2*3^(2s+1) == 0 : PASS
[T4] binomial R1: c(2s) == c_s + 3^(s+1)*((3^s-1)/2)*c_s^2 [MOD 3^(2s+1)], s = 0..6 : PASS
[T5] 4^(3^(2s)) == (1 + 3^(s+1)*c_s)^(3^s), exact, s = 0..6 : PASS
[T6] D = (c(2s)-c_s)/3^(s+1) == c_s^2*(3^s-1)/2 [MOD 3^s], s = 0..6 : PASS
```

(T0 is the two-method receipt: the tower is built independently by the cube law and by the closed
form and the two agree through depth 12.) PARI (second weapon, its own closed-form tower):
residues `(2c(2σ)+c(σ+1)−3c(σ)) mod 3^(2σ+1)` = 0 for σ = 0,1,2,3. **tower_reflection is a theorem.**

---

## §2. TARGET 2 — `window_word`

### 2.1 What is true and what is false

* **FALSE as literally stated** (`(m : ℤ)` unrestricted): m = 0, u = 0 is a `ThinSolution`
  (all locks read 3^k ∣ 0), and at σ = 1: windowFirst 1 0 = (4^0−1)/9 = 0, windowSecond = 0,
  8·0 − (0−4) = 4, 3 ∤ 4. **Machine receipt [C1] in windowword_check.py.**
* **TRUE for every odd m with |m| < 3^(σ+1)** (hence for the six m at every σ ≥ 1; σ = 0 is trivial
  since 3^0 = 1). This is the version proved below.
* **General law** (any m with a `ThinSolution`, no parity/size): §2.6 — the word acquires an explicit
  floor correction 4·(1−j), with j ∈ ℤ determined by m mod 2·3^(σ+1). Even m in 0 < m < 3^(σ+1)
  would read m² (j = 0), even negative m reads m²−8 (j = 2); the six m have j = 1.

### 2.2 Step W1 — binomial second-order read (exact, all m)

K := 3^σ·u. By `four_pow_three_pow_eq` and `Nat.pow_mul`, 4^K = (4^(3^σ))^u = (1 + 3^(σ+1)·c_σ)^u.
Finite binomial theorem (u : ℕ):

  4^K − 1 = u·3^(σ+1)·c_σ + C(u,2)·3^(2σ+2)·c_σ² + 3^(3σ+3)·B₀,
  B₀ := Σ_{j=3}^{u} C(u,j)·3^((j−3)(σ+1))·c_σ^j ∈ ℕ.

Every term j ≥ 1 is divisible by 3^(σ+1) (j(σ+1) ≥ σ+1), so the division defining windowFirst is
*exact* — **this is the integrality of windowFirst; no LTE needed** — and

  **windowFirst = u·c_σ + 3^(σ+1)·C(u,2)·c_σ² + 3^(2σ+2)·B₀.**

Multiply by 2 and insert the lock at level k = σ+1 (ThinSolution): ∃ e ∈ ℤ, **2u·c_σ − m = 3^(σ+1)·e**
(so u·c_σ = (m + 3^(σ+1)e)/2):

  **2·windowFirst = m + 3^(σ+1)·F,  where F := e + u(u−1)·c_σ² + 2·3^(σ+1)·B₀ ∈ ℤ.**  (W1)

(Used 2·C(u,2) = u(u−1).) Note W1 immediately gives the skeleton's `first_order_window`
(2·windowFirst ≡ m mod 3^(σ+1)) **with no restriction on m** — that theorem is fine as stated.

### 2.3 Step W2 — the exact floor: 2·windowSecond + 1 = F

Assume σ ≥ 1 (so 3^(σ+1) ≥ 9 > 7 ≥ |m|) and m odd. Division algorithm:
windowFirst = 3^(σ+1)·windowSecond + r, 0 ≤ r < 3^(σ+1). Reduce W1 mod 3^(σ+1):

  **2r ≡ m (mod 3^(σ+1)), 0 ≤ r < 3^(σ+1).**

Since 2 is invertible mod 3^(σ+1), r is the *unique* solution in range. Because m is odd and
|m| < 3^(σ+1), the integer **r₀ := (m + 3^(σ+1))/2** is well defined (odd + odd = even), satisfies
0 < r₀ < 3^(σ+1) (as −3^(σ+1) < m < 3^(σ+1)) and 2r₀ = m + 3^(σ+1) ≡ m. Hence r = r₀, and

  2·windowFirst = 2·3^(σ+1)·windowSecond + m + 3^(σ+1) = m + 3^(σ+1)·(2·windowSecond + 1).

Comparing with W1 and cancelling 3^(σ+1) (> 0):

  **F = 2·windowSecond + 1 (exactly), i.e. 8·windowSecond − (m²−4) = 4F − m².**  (W2)

(No parity of F or e is needed on this route — the division-algorithm comparison does everything.
For the record e is odd: 3^(σ+1)·e = 2u·c_σ − m is odd ⟹ e odd; but the proof does not use it.)

### 2.4 Step W3 — PIN∞: e ≡ u·c_σ² (mod 3^σ)

**Lemma (PIN∞).** Under ThinSolution m u and σ ≥ 1: with e = (2u·c_σ − m)/3^(σ+1),
  **e ≡ u·(c_σ)² (mod 3^σ)** — the deep lock at k = 2σ+1 pins all σ low trits of e at once.

*Proof.*
(a) Freeze (wave_word_freeze, v = σ, w = 2σ): c(2σ) ≡ c_σ (mod 3^(σ+1)); so
  D := (c(2σ) − c_σ)/3^(σ+1) ∈ ℤ.
(b) Telescoping: c(2σ) − c_σ = Σ_{s=σ}^{2σ−1} δ_s.
(c) Lemma A (§1.1) for each s ∈ [σ, 2σ): δ_s ≡ 3^(s+1)·c_σ² (mod 3^(2σ+1)).
  Summing, with the geometric sum **G1** (valid for all σ ≥ 0; for σ = 0 both sides are 0):
  Σ_{s=σ}^{2σ−1} 3^(s+1) = Σ_{t=σ+1}^{2σ} 3^t = (3^(2σ+1) − 3^(σ+1))/2:
  c(2σ) − c_σ ≡ c_σ²·(3^(2σ+1) − 3^(σ+1))/2 (mod 3^(2σ+1)).
(d) Congruence division *(V4)* (3^(σ+1)·X ≡ 3^(σ+1)·Y mod 3^(2σ+1) ⟺ X ≡ Y mod 3^σ):
  **D ≡ c_σ²·(3^σ − 1)/2 (mod 3^σ)**  (integrality: 3^σ − 1 is even).
(e) Lock at level k = 2σ+1: 0 ≡ 2u·c(2σ) − m = (2u·c_σ − m) + 2u·3^(σ+1)D = 3^(σ+1)·(e + 2uD)
  (mod 3^(2σ+1)) ⟹ 3^σ ∣ e + 2uD.
(f) Hence e ≡ −2uD ≡ −u·c_σ²·(3^σ − 1) = u·c_σ²·(1 − 3^σ) ≡ **u·c_σ² (mod 3^σ)**. ∎

Remark (tightness): the 3-adic limit picture (L = lim c_s = log 4/3, u = 3m/(2 log 4)) gives
e − u·c_σ² = −(m·log4/6)·(2/3)·3^(σ+1)·(1+O(3^(σ+1))) — v₃ exactly σ. So PIN∞ is tight; it is *not*
improvable to mod 3^(σ+1), which is exactly why the window word stops at mod 3^σ.

### 2.5 Step W4 — assembly

  F = e + u(u−1)·c_σ² + 2·3^(σ+1)·B₀  ≡ u·c_σ² + u(u−1)·c_σ² = u²·c_σ²  (mod 3^σ)   [PIN∞; 3^(σ+1) ≡ 0]

  4·u²·c_σ² = (2u·c_σ)² = (m + 3^(σ+1)·e)² = m² + 3^(σ+1)·(2me + 3^(σ+1)·e²) ≡ m² (mod 3^(σ+1)),

since v₃(3^(σ+1)(2me + 3^(σ+1)e²)) ≥ σ+1. *(V5)* In particular 4F ≡ m² (mod 3^σ), and by W2:

  **8·windowSecond − (m²−4) = 4F − m² ≡ 0 (mod 3^σ). ∎**

σ = 0: 3^0 = 1 divides everything. Combined with §2.2–2.5 this proves `window_word` for every odd m
with |m| < 3^(σ+1) — in particular for the six m at every σ.

Words: 8·win ≡ m²−4 (mod 3^σ) ⟺ win ≡ (m²−4)/8: m = ±1 ⟹ **−3/8**, m = ±5 ⟹ **21/8**,
m = ±7 ⟹ **45/8** (all have v₃ = 1, consistent with `window_edge` needing the edge digit machinery).
Note the word depends on m only through m² — the mirror pairs (m, −m) share the word (visible in the
numerics: u₀(m) + u₀(−m) = 3^(2σ+2), the mirror_streams law, e.g. 443+286 = 28+701 = 185+544 = 729 = 3^6).

### 2.6 The general-m law (floor correction j) — statement + proof

Let m ∈ ℤ, u ∈ ℕ, ThinSolution m u, σ ≥ 1. Let r = windowFirst % 3^(σ+1) ∈ [0, 3^(σ+1)) (unique with
2r ≡ m mod 3^(σ+1)) and **j := (2r − m)/3^(σ+1) ∈ ℤ** (integer because 2r ≡ m). Then *exactly*

  **windowSecond = (F − j)/2 and 8·windowSecond = 4F − 4j**, hence
  **8·windowSecond ≡ m² − 4 + 4·(1 − j) (mod 3^(σ+1)·[mod 3^σ from 4F])**, i.e. mod 3^σ:
  8·windowSecond ≡ m² − 4 + 4(1−j).

*Proof.* 2·windowFirst = 2·3^(σ+1)·windowSecond + 2r = m + j·3^(σ+1) + 2·3^(σ+1)·windowSecond
= m + 3^(σ+1)(2·windowSecond + j); comparing with W1: F = 2·windowSecond + j. (Parity: F − j is even
because windowSecond ∈ ℕ.) 4F ≡ m² (mod 3^σ) by §2.5, which used only the locks at k = σ+1, 2σ+1 and
no parity/size of m. ∎

Case table (|m| < 2·3^(σ+1)): m odd ⟹ j = 1 (word m²−4); m even ≥ 0 ⟹ j = 0 (word m²); m even < 0 ⟹
j = 2 (word m²−8); m = 0, u = 0 ⟹ j = 0 (word 0 = m² — consistent with the counterexample, and
showing the skeleton's fixed m²−4 is what fails). The six m: j = 1 identically.

### 2.7 Suggested Lean decomposition (statement repairs marked)

```lean
-- shared engine (both targets)
theorem delta_shape (σ s : ℕ) (h : σ ≤ s) :
    (c (s+1) - c s) % 3^(2*σ+1) = (3^(s+1) * (c σ)^2) % 3^(2*σ+1)
-- c_succ_eq + wave_word_freeze; two summands, then Nat.add_mul_mod_self-style assembly.

theorem tower_reflection (σ : ℕ) :
    ∃ k : ℕ, 2*(c (2*σ)) + c (σ+1) = 3*(c σ) + 3^(2*σ+1)*k
-- σ = 0: k = 2 by c_zero/c_succ_eq (decide-level).  σ ≥ 1: §1.2
-- (3δ_σ + 2Σ_{σ<s<2σ} δ_s ≡ c_σ²·3^(2σ+1) ≡ 0 [MOD 3^(2σ+1)]).

-- window pieces (all m; F carries the whole second-order read; division-free shapes)
theorem window_first_read (m : ℤ) (u : ℕ) (h : ThinSolution m u) (σ : ℕ) :
    ∃ e F B : ℤ, 2*(u:ℤ)*(c σ) - m = 3^(σ+1) * e
      ∧ 2*((windowFirst σ (3^σ*u) : ℤ)) - m = 3^(σ+1) * F
      ∧ F = e + (u:ℤ)*((u:ℤ)-1)*(c σ)^2 + 2*3^(σ+1)*B
-- one_add_pow_two_term (GSTTowerFire) is the entire core: with x = 3^(σ+1)*c_σ,
-- (1+x)^u = 1 + u*x + x^2*R gives windowFirst = u*c_σ + 3^(σ+1)*c_σ^2*R and
-- F = e + 2*c_σ^2*R  (R = C(u,2) + 3^(σ+1)*c_σ*B).

theorem first_order_window (m : ℤ) (u : ℕ) (h : ThinSolution m u) (σ : ℕ) :
    (3:ℤ)^(σ+1) ∣ 2*((windowFirst σ (3^σ*u) : ℤ)) - m      -- fine as stated (all m)

theorem pin_inf (m : ℤ) (u : ℕ) (h : ThinSolution m u) (σ : ℕ) :
    ∃ e : ℤ, 2*(u:ℤ)*(c σ) - m = 3^(σ+1) * e
      ∧ 3^σ ∣ e - (u:ℤ)*(c σ)^2
-- locks k = σ+1 and k = 2σ+1 + delta_shape + G1 + freeze + congruence division.

-- REPAIRED window_word (the skeleton's unrestricted version is FALSE; m = 0, u = 0):
theorem window_word (m : ℤ) (u : ℕ) (h : ThinSolution m u) (σ : ℕ)
    (hm : m ∈ ({1, -1, 5, -5, 7, -7} : Set ℤ)) :      -- or: Odd m ∧ |m| < 3^(σ+1)
    (3:ℤ)^σ ∣ 8*((windowSecond σ (3^σ*u) : ℤ)) - (m*m - 4)
-- σ = 0: one-liner (3^0 = 1).  σ ≥ 1: |m| ≤ 7 < 9 ≤ 3^(σ+1) + §2.2–2.5.
```

Lean notes. (i) The floor step §2.3 in Lean: `Nat.div_add_mod` gives windowFirst = 3^(σ+1)·windowSecond + r;
uniqueness of the solution of 2x ≡ m in [0, 3^(σ+1)) + the explicit witness (m+3^(σ+1))/2 avoids any
floor lemma. (ii) The geometric sums G1/G2 are `Nat.sum_range` inductions. (iii) The congruence
division *(V4)* is `Nat.mul_right_cancel`-style on zmod — or avoid entirely by keeping 3^(σ+1)·D
un-divided through step (e), which is the Lean-cheapest shape. (iv) B₀ is the tail of the finite
binomial sum; `one_add_pow_two_term` (GSTTowerFire) is the j ≤ 2 core of W1 — the same lemma the
skeleton cites.

### 2.8 Numerics (windowword_check.py; σ = 1..30 × six m; 180/180)

Method. The tower is computed mod 3^64 by the cube law (cross-checked against the exact integer tower
on depths 0..12). u₀ = the Hensel lift of the locks 2u·c(k−1) ≡ m (mod 3^k), k = 1..2σ+2, lifted
level-by-level AND solved at the top level (the two agree — freeze receipt); all locks are then
verified directly. The window is read from 4^K mod 3^(3σ+2) (two independent modpows: `pow` and a
hand-rolled square-and-multiply). The word depends only on the pin class u mod 3^(2σ+2) — verified:
u₀ and u₀ + 3^(2σ+2) give the same windowSecond mod 3^σ [control C2], while u₀+1 (locks broken)
fails the word in 5/5 spot checks [control C3].

```
[W1-W4, WORD] all six m, sigma = 1..30: 180/180 PASS
  (locks, lift, first-order window, floor j=1, PIN-inf, F-identity, word, word value)
Sample:  sigma=1 : win ≡ 0 (mod 3) for all six m        (words have v3 = 1)
  sigma=2 : m=±1 → 3,  m=±5 → 6,  m=±7 → 0   (mod 9)
  sigma=3 : m=±1 → 3,  m=±5 → 6,  m=±7 → 9   (mod 27)
  sigma=5 : m=±1 → 30, m=±5 → 33, m=±7 → 36  (mod 243)
     (= −3/8, 21/8, 45/8 mod 243: 8⁻¹ ≡ 152, −3·152 ≡ 30, 21·152 ≡ 33, 45·152 ≡ 36) ✓
  stable through sigma = 30.
[C1] ThinSolution 0 0 holds; sigma=1: 8*win - (0-4) = 4; 3 | 4 is False  → skeleton version FALSE
[C2] same pin class (u0 + 3^(2σ+2)): word preserved : PASS
[C3] u0+1 (locks broken): word fails 5/5 spot checks : PASS
```

PARI (second weapon, fully independent tower + window arithmetic), σ = 5:
`win mod 243 = 30/30/33/33/36/36` for m = 1,−1,5,−5,7,−7 — match = True ×6.

**Cross-receipts against the skeleton's own data.** The lifted cores reproduce the campaign's pinned
streams: m = +5: u ≡ 28 (mod 3^6) — the skeleton's σ = 0 receipt "u ≡ 28 [MOD 3^7]" ✓; m = −7:
u ≡ 544 (mod 3^6) — the skeleton's "u ≡ 544 [MOD 3^6]" ✓, and 3u ≡ 1632 — the skeleton's σ = 1
receipt "3u ≡ 1632" ✓. Mirror sums u₀(m) + u₀(−m) = 3^(2σ+2) ✓ (mirror_streams shape).

---

## §3. Valuation ledger (every v₃ used, one place)

| # | Fact | Where used |
|---|---|---|
| V1 | v₃(3^(2s+1)·(c s)³) = 2s+1 ≥ 2σ+1 for s ≥ σ | Lemma A |
| V2 | c_s ≡ c_σ (mod 3^(σ+1)) (freeze, s ≥ σ) ⟹ v₃(c_s² − c_σ²) ≥ σ+1 | Lemma A |
| V3 | v₃(3^(s+1)(c_s² − c_σ²)) ≥ s+σ+2 ≥ 2σ+1 ⟺ s ≥ σ−1 | Lemma A |
| V4 | 3^(σ+1)·X ≡ 3^(σ+1)·Y (mod 3^(2σ+1)) ⟺ X ≡ Y (mod 3^σ) | PIN∞(d), reflection ÷ |
| V5 | v₃((m + 3^(σ+1)e)² − m²) = v₃(3^(σ+1)(2me + 3^(σ+1)e²)) ≥ σ+1 | W4 |
| V6 | 2 invertible mod 3^(σ+1); m odd, \|m\| < 3^(σ+1) ⟹ r = (m+3^(σ+1))/2, j = 1 | W2, §2.6 |
| V7 | (binomial cross-route only) v₃(C(3^σ,j)) = σ − v₃(j), 1 ≤ j ≤ 3^σ; j ≥ 4 ⟹ total ≥ 2σ+3 | §1.3 |
| — | 4^K − 1 divisible by 3^(σ+1): by the binomial expansion itself (W1) — LTE never invoked | W1 |

## §4. Bottom line for the Lean file

1. `tower_reflection` — prove as stated (σ = 0: k = 2; σ ≥ 1: δ-ladder of §1.2). The docstring's
   sketch is correct for σ ≥ 1.
2. `first_order_window` — fine as stated (all m): 2·windowFirst = m + 3^(σ+1)·F.
3. `window_word` — **add an m-hypothesis** (`m ∈ {±1, ±5, ±7}`, or `Odd m ∧ |m| < 3^(σ+1)`);
   the unrestricted statement is false (m = 0, u = 0, σ = 1). Proof chain W1 → W2 → W3(PIN∞) → W4
   as in §2.2–2.5; the shared `delta_shape` lemma serves both targets.
4. Numerics: σ = 0..6 exact for the reflection (k = 2, 1078, …); 180/180 for the word (σ = 1..30 ×
   six m), words −3/8, 21/8, 45/8 confirmed; PARI agrees.
