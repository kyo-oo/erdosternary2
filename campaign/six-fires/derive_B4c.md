# derive_B4c — THE EDGE LAWS (A)/(B) for the riders m = −1, m = −7: complete derivations + numerics

Campaign: astra/u-star-selector, swarm `GSTMahlerSixExclusions.lean` (§4 The edge laws — the last piece of the
six exclusions). Receipts: `edge_check.py` (+ `edge_check.out`, 345 lines, ALL CHECKS PASSED) — riders σ = 0..40
with lift-independence, controls m ∈ {+1,+5,−5,+7} σ = 0..40, third-order law 320/320, exact σ ∈ {0,1,2}
receipts. Machinery W1–W4 taken from `derive_B4b.md`; window gluing `window_read` from `derive_B4a.md`.

## VERDICTS (one line each)

* **(A) TRUE.** ThinSolution (−1) u ⟹ ∀ σ ≥ 0: digit3 (windowSecond σ (3^σ·u)) (σ+σ%2) = **2**; it is the
  *first* 2 of the window, so 4^(3^σ·u) fires its first 2 at row **3σ+2+σ%2** (head4Row, all σ ≥ 0).
* **(B) TRUE.** ThinSolution (−7) u ⟹ ∀ σ ≥ 3: digit3 (windowSecond σ (3^σ·u)) (σ+σ%2) = **2**, again the
  first 2 of the window (head1Row(σ) = 3σ+2+σ%2 for σ ≥ 3). For σ ∈ {0,1,2} the window fires at **rows 4, 5,
  10** — all three skeleton receipts re-verified **EXACT** (418 / 1954 / 118369, u ≡ 544, 3u ≡ 1632,
  9u ≡ 90189): **no repair needed**.
* **Engine — THIRD-ORDER WINDOW LAW (TW).** For every odd m ≢ 0 (mod 3) with |m| < 3^(σ+1), σ ≥ 1:
  **8·windowSecond ≡ m² − 4 + G(m)·3^σ (mod 3^(σ+2))**, where **G(m) = 4 ⟺ m ≡ 5 (mod 6), G(m) = 5 ⟺
  m ≡ 1 (mod 6)** — G depends on m *alone* (locks k ≤ 2 + Lucas). Riders m ∈ {−1,−7} have G = 4 (as does
  m = +5); the other three six-m have G = 5. Verified 320/320: six m × σ = 1..40, plus odd |m| ≤ 31 × σ = 4..8.
* **Why the edge digit is 2.** G = 4 ⟹ windowSecond ≡ w + 2·3^σ + 3^(σ+1) (mod 3^(σ+2)), w = (m²−4)/8 the
  W4 word. The bump 3^σ/2 = 2·3^σ+3^(σ+1) lands on w's 2-free trits: w₋₁ = Σ_{j odd}3^j,
  w₋₇ = 9 + Σ_{j≥3 odd}3^j — both have digits ∈ {0,1} only. Two-trit read at (σ, σ+1):
  E := d_σ(w) + 3·d_{σ+1}(w) + 5 mod 9 = **8 = (2,2)₃ [σ even], 6 = (0,2)₃ [σ odd]** — the 2 sits exactly at
  the edge position σ+σ%2 in both parities.
* **Why m = −7 needs σ ≥ 3.** w₋₇ deviates from w₋₁ at positions 1, 2 (d_1 = 0, d_2 = 1 vs 1, 0): at σ = 1
  the bump's 2·3^σ creates a *premature* 2 at position σ = 1 (row 5 fires before the edge row 6); at σ = 2 a
  *carry cascade* (E = d_2+3d_3+5 = 1+3+5 = 9 ≡ 0: W2 ≡ 0 mod 81) erases the edge digit (row 10 fires).
  For σ ≥ 3 the two words agree position-wise (d_j = [j odd]) and (B) follows from (A)'s computation verbatim.
* **Controls (recorded, not needed for the riders).** The four non-riders never reach the window edge — they
  die in the *r-part* of windowFirst, r = (m+3^(σ+1))/2: first 2 of 4^(3^σ·u) at row **σ+1** for
  m ∈ {+1, −5, +7} (digit_0(r) = 2), at row **σ+2** for m = +5 (digit_1(r) = 2; σ ≥ 1; row 7 at σ = 0).
  m = +1's *edge* digit is **1 at every σ** (never 2); m = +5's edge digit *is* 2 for σ ≥ 1 (it shares G = 4)
  but fires earlier. Cleanest split: digit at row σ+1 of 4^K = u·c_σ mod 3 = u mod 3 = **2m ≡ −m (mod 3)** —
  the riders are exactly the six-m with m ≡ 2 (mod 3) and 2-free r = Σ_{j≤σ}3^j + (m+1)/2 with
  (m+1)/2 ∈ {0, −3}.

---

## §0. Objects, notation, what is consumed

* Tower `c`, cube law `c_succ_eq`, freeze `wave_word_freeze` (v ≤ w ⟹ c w ≡ c v (mod 3^(v+1))),
  δ_s = c(s+1) − c(s) = 3^(s+1)·c_s² + 3^(2s+1)·c_s³, c_s ≡ 1 (mod 3), c_s ≡ 7 (mod 9) (s ≥ 1).
* `ThinSolution m u : ∀ k ≥ 1, 3^k ∣ 2u·c(k−1) − m`. Write **e := (2u·c_σ − m)/3^(σ+1) ∈ ℤ**
  (lock k = σ+1; e odd).
* `windowFirst σ K = (4^K−1)/3^(σ+1)` (exact), `windowSecond σ K = windowFirst/3^(σ+1)` (floor), K = 3^σ·u.
* From B4b: **(W1)** 2·windowFirst = m + 3^(σ+1)·F with F = e + u(u−1)·c_σ² + 2·3^(σ+1)·B₀,
  B₀ = Σ_{j≥3} C(u,j)·3^((j−3)(σ+1))·c_σ^j ∈ ℕ; **(W2)** for odd |m| < 3^(σ+1): F = 2·windowSecond + 1
  exactly (so **8·windowSecond = 4F − 4**); **(W3/PIN∞)** e ≡ u·c_σ² (mod 3^σ); **(W4)**
  8·windowSecond ≡ m²−4 (mod 3^σ).
* From B4a: **window gluing** digit3 (4^K) (2σ+2+j) = digit3 (windowSecond σ K) j, all j ≥ 0 (3^σ ∣ K);
  **window_read_first** digit3 (4^K) (σ+1+i) = digit3 (windowFirst σ K) i, all i ≥ 0.
* Words: w = (m²−4)/8: w₋₁ = w₊₁ = −3/8, w₊₅ = w₋₅ = 21/8, w₊₇ = w₋₇ = 45/8.
* Row functions: **head4Row(σ)** = first row p with digit3(4^(3^σ·u)) p = 2 for m = −1;
  **head1Row(σ)** for m = −7.

---

## §1. The third-order window law (TW)

### 1.1 Lemma 2 (PIN2 — the extended pin; locks σ+1 and 2σ+3 only)

**Lemma (PIN2).** ThinSolution m u, σ ≥ 1, e = (2u·c_σ − m)/3^(σ+1). Then

  **e ≡ u·c_σ² − 2·3^σ·u·c_σ³   (mod 3^(σ+2)).**

*Proof.* (a) Freeze (v = σ, w = 2σ+2): D′ := (c(2σ+2) − c_σ)/3^(σ+1) ∈ ℤ.
(b) Telescope the cube law: c(2σ+2) − c_σ = Σ_{s=σ}^{2σ+1} δ_s, so exactly
  D′ = Σ_{s=σ}^{2σ+1} [3^(s−σ)·c_s² + 3^(2s−σ)·c_s³].
(c) Reduce mod 3^(σ+2). Cubic sum: 2s−σ ≥ σ+2 ⟺ s ≥ σ+1, so only s = σ survives: **3^σ·c_σ³**.
  Quadratic sum: freeze gives v₃(c_s² − c_σ²) ≥ σ+1, so 3^(s−σ)(c_s² − c_σ²) ≡ 0 (mod 3^(σ+2)) for all
  s ≥ σ+1 (s−σ ≥ 1); at s = σ the correction is 0 identically. Hence, with the geometric sum
  **G1′** Σ_{t=0}^{σ+1} 3^t = (3^(σ+2)−1)/2:
  **D′ ≡ c_σ²·(3^(σ+2)−1)/2 + 3^σ·c_σ³ (mod 3^(σ+2))** — an *integer* statement (3^(σ+2)−1 even).
(d) Lock at k = 2σ+3: 0 ≡ 2u·c(2σ+2) − m = (2u·c_σ − m) + 2u·3^(σ+1)·D′ = 3^(σ+1)·(e + 2uD′)
  (mod 3^(2σ+3)) ⟹ (congruence division, V4-shape) 3^(σ+2) ∣ e + 2uD′.
(e) e ≡ −2uD′ ≡ −u·c_σ²·(3^(σ+2)−1) − 2·3^σ·u·c_σ³ ≡ **u·c_σ² − 2·3^σ·u·c_σ³** (mod 3^(σ+2)). ∎

Machine receipt: §B of edge_check.out, "Lemma 2: D = u·c_s² − 2·3^s·u·c_s³ (mod 3^(s+2)) [lock 2s+3]" —
PASS σ = 1..40, both riders. (PIN∞ of B4b is the mod-3^σ shadow of this; PIN2 is tight at exactly σ+2 —
numerically v₃(e − u·c_σ² + 2·3^σ·u·c_σ³) = σ+2 in spot checks.)

### 1.2 Lemma 3 (assembly — TW, general m form)

**Lemma (TW-general).** ThinSolution m u, m odd, |m| < 3^(σ+1), σ ≥ 1. Then

  **8·windowSecond ≡ m² − 4 − 8u·3^σ + (2mu + 2·C(u,3))·3^(σ+1)   (mod 3^(σ+2))**

(the first u-term read mod 9, the second mod 3).

*Proof.* (a) Substitute PIN2 into W1's F: the u·c_σ² of e cancels the −u·c_σ² inside u(u−1)c_σ²:
  **F ≡ u²·c_σ² − 2·3^σ·u·c_σ³ + 2·3^(σ+1)·B₀ (mod 3^(σ+2))**.
(b) 4u²c_σ² = (2u·c_σ)² = (m + 3^(σ+1)e)² = m² + 3^(σ+1)·(2me + 3^(σ+1)e²), and 2σ+2 ≥ σ+2, so
  4u²c_σ² ≡ m² + 2me·3^(σ+1) (mod 3^(σ+2)).
(c) c_σ ≡ 7 (mod 9) (σ ≥ 1) and 7³ = 343 ≡ 1 (mod 9) ⟹ **c_σ³ ≡ 1 (mod 9)**: the cubic term is
  3^σ·(−2u mod 9); after the ×4 below, −8u·3^σ.
(d) B₀ ≡ C(u,3)·c_σ³ ≡ C(u,3) (mod 3) (j ≥ 4 terms carry 3^(σ+1) ≥ 3; c_σ ≡ 1 (mod 3)); after ×4:
  3^(σ+1)·(8·C(u,3) mod 3) = 3^(σ+1)·2·C(u,3)·(mod 3).
(e) e ≡ u·c_σ² ≡ u (mod 3) (PIN2, c_σ ≡ 1 (mod 3), σ ≥ 1) ⟹ 2me·3^(σ+1) ≡ 2mu·3^(σ+1) (mod 3^(σ+2)).
(f) Multiply (a) by 4, insert (b)–(e), subtract 4 (W2: 8·windowSecond = 4F − 4, exact for odd
  |m| < 3^(σ+1)). ∎

Machine receipt: §B "Lemma 3" + "Lemma 1" (the intermediate 2·W2 = e−1+u(u−1)c²+3^(σ+1)·2C(u,3) form):
PASS σ = 1..40, both riders.

### 1.3 Lemma 4 (G-specialization — m alone)

**Lemma (G).** ThinSolution m u, m odd, 3 ∤ m. Then in TW-general the σ-coefficient reduces to a function of
m alone: with ū := u mod 9 and u₁ := digit_1(ū),

  **G(m) := −8ū + 3·(2m·u + 2·C(u,3)) ≡ −16m + 3 + 6·digit_1(2m mod 9)   (mod 9),**

  and **G(m) = 4 ⟺ m ≡ 2 (mod 3) ⟺ m ≡ 5 (mod 6); G(m) = 5 ⟺ m ≡ 1 (mod 6).**

*Proof.* Locks at k = 1, 2 (all ThinSolutions): 2u ≡ m (mod 3) and 14u ≡ m (mod 9); since 5·2 ≡ 1 (mod 9),
  **u ≡ 2m (mod 9)** (in particular u ≡ 2m ≡ −m (mod 3), ū = 2m mod 9).
  Lucas (or the period-9 induction C(u+9,3) ≡ C(u,3) (mod 3), verified t=0..8): **C(u,3) ≡ u₁ = digit_1(u)
  (mod 3)** — determined by u mod 9. And 2mu ≡ 2m·(−m) = −2m² ≡ −2 ≡ 1 (mod 3) (m ≢ 0 mod 3).
  Hence G(m) ≡ −8·(2m) + 3·(1 + 2·digit_1(2m mod 9)) = −16m + 3 + 6u₁ (mod 9). Six-residue table:

| m mod 9 | 2m mod 9 | u₁ = digit_1 | G = −16m+3+6u₁ mod 9 | m mod 3 |
|---|---|---|---|---|
| 1 | 2 | 0 | −13 ≡ **5** | 1 |
| 2 | 4 | 1 | −23 ≡ **4** | 2 |
| 4 | 8 | 2 | −49 ≡ **5** | 1 |
| 5 | 1 | 0 | −77 ≡ **4** | 2 |
| 7 | 5 | 1 | −103 ≡ **5** | 1 |
| 8 | 7 | 2 | −113 ≡ **4** | 2 |

Read off: G = 4 ⟺ m ≡ 2 (mod 3); with m odd: G = 4 ⟺ m ≡ 5 (mod 6), G = 5 ⟺ m ≡ 1 (mod 6). For the six m:
**G(−1) = G(−7) = G(5) = 4; G(1) = G(−5) = G(7) = 5.** ∎

Machine receipt [E1]: 8·W2 ≡ m²−4+G·3^σ (mod 3^(σ+2)) — 240 checks (six m, σ = 1..40) + 80 checks (odd
|m| ≤ 31, σ = 4..8), **failures = 0**. The G-criterion m ≡ 5 (mod 6) holds beyond the six.

### 1.4 TW and the edge-bump form

**Theorem (TW).** ThinSolution m u, m odd, |m| < 3^(σ+1), σ ≥ 1:
**8·windowSecond ≡ m² − 4 + G(m)·3^σ (mod 3^(σ+2))**, G as in Lemma 4.

**Corollary (bump form).** For G(m) = 4 (riders m = −1, −7; also m = +5): since
8·(2·3^σ + 3^(σ+1)) = 40·3^σ ≡ 4·3^σ (mod 3^(σ+2)) (40 ≡ 4 mod 9) and 8 is invertible mod 3^(σ+2):

  **windowSecond ≡ w_m + 2·3^σ + 3^(σ+1)   (mod 3^(σ+2)),   w_m := (m²−4)/8.**

For G(m) = 5 (m = +1, −5, +7): 8·(3^σ + 3^(σ+1)) = 32·3^σ ≡ 5·3^σ (mod 9)·3^σ ⟹
windowSecond ≡ w_m + 3^σ + 3^(σ+1) (mod 3^(σ+2)) — the *same* word with a *weaker* bump: a 1 at the edge
parity instead of a 2.

---

## §2. The edge digits — proofs of (A) and (B)

### 2.1 The two word-trit lemmas (explicit integer witnesses)

**w₋₁ (m = −1).** −3/8 = Σ_{j ≥ 1, odd} 3^j (3-adically: 3/(1−9)). Witness mod 3^(σ+2):
  **W₁(σ) := 3·(9^N − 1)/8 = Σ_{j odd ≤ 2N−1} 3^j, N := ⌊σ/2⌋ + 1** (integer: 9 ≡ 1 (mod 8));
  then −3/8 − W₁ = −3^(2N+1)/8 with v₃ = 2N+1 = 2⌊σ/2⌋+3 ≥ σ+2. Digits: d_j(W₁) = [j odd] for j ≤ 2N−1
  (≥ σ+1), else 0. **All trits ∈ {0,1}.**

**w₋₇ (m = −7).** 45/8 = 9 + Σ_{j ≥ 3, odd} 3^j (9 − 27/8 = 45/8). Witness mod 3^(σ+2):
  **W₇(σ) := 9 + 3·(9^M − 9)/8 = 9 + Σ_{3 ≤ j odd ≤ 2M−1} 3^j, M := ⌊σ/2⌋ + 1**; deviation again
  −3^(2M+1)/8, v₃ ≥ σ+2. Digits: d_2 = 1, d_j = [j odd] for 3 ≤ j ≤ 2M−1, else 0. **All trits ∈ {0,1}.**

(For the record, w₊₅ = 21/8 = 3·(2 + Σ_{j≥2 even}3^j) has trits d_1 = **2**, d_j = [j odd] (j ≥ 3), d_0 = 0 —
a 2 *inside the word itself*, and w₊₇ = w₋₇ shares the word with w₋₇.)

### 2.2 The two-trit read at (σ, σ+1) — E-packaging

In the bump form the additions 2·3^σ (position σ) and 3^(σ+1) (position σ+1) sit on the word's trits; carries
move upward only; positions < σ are untouched (word digits, 2-free for ±1, ±7). Define

  **E := d_σ(w) + 3·d_{σ+1}(w) + 5   (mod 9)**  (5 = 2 + 1·3 is the bump's two-trit value).

Then the digit *pair* of windowSecond at (σ, σ+1) is the base-3 pair of E, except E = 9 ≡ 0 which means
(0, 0) with a carry into σ+2:

| | d_σ(w) | d_{σ+1}(w) | E | digit_σ(W2) | digit_{σ+1}(W2) |
|---|---|---|---|---|---|
| m = −1, σ even | 0 | 1 | 8 = (2,2)₃ | **2** | 2 |
| m = −1, σ odd | 1 | 0 | 6 = (0,2)₃ | 0 (carry 1) | **2** |
| m = −7, σ ≥ 3 odd | 1 | 0 | 6 | 0 (carry 1) | **2** |
| m = −7, σ ≥ 4 even | 0 | 1 | 8 | **2** | 2 |
| m = −7, σ = 1 | 0 | 1 | 8 | **2 (premature!)** | 2 |
| m = −7, σ = 2 | 1 | 1 | 9 ≡ 0 | 0 (carry) | 0 (carry cascade) |

(Riders: d_σ(w) = [σ odd] — for m = −1 at every σ; for m = −7 at every σ ≥ 3, since the only even-position 1
of w₋₇ is at position 2. E ∈ {8, 6} in the law range, E = 9 exactly at the m = −7, σ = 2 cascade.)

### 2.3 Theorem (A) — m = −1, all σ ≥ 0

**Statement.** ThinSolution (−1) u. Then for every σ ≥ 0:
digit3 (windowSecond σ (3^σ·u)) (σ + σ%2) = 2. Moreover all digits of windowSecond at positions < σ+σ%2 are
≠ 2, so the first 2 of 4^(3^σ·u) sits at row 2σ+2+σ+σ%2 = **3σ+2+σ%2**.

*Proof.* σ ≥ 1: TW + Lemma 4 give G(−1) = 4, i.e. windowSecond ≡ W₁(σ) + 2·3^σ + 3^(σ+1) (mod 3^(σ+2)).
Read the table: σ even ⟹ digit_σ = 0+2 = 2 (no carry: 2 < 3) and edge = σ; σ odd ⟹ digit_σ = 1+2 = 3 → 0
with carry 1, digit_{σ+1} = 0+1+1 = 2 and edge = σ+1. Positions < σ carry the word's digits ([j odd] ∈
{0,1}), and for σ odd digit_σ = 0 — nothing below the edge is 2. (First-2 assembly completed in §2.5.)
σ = 0: direct. windowFirst 0 u = u + 3·C(u,2) + 9·B₀′ (binomial on (1+3)^u), so
windowSecond 0 u = (u−1)/3 + C(u,2) + 3·B₀′ after the floor (u ≡ 1 (mod 3) by the k = 1 lock
u ≡ 2m ≡ 1). The k = 2 lock pins **u ≡ 7 (mod 9)** (u ≡ 2·(−1)): (u−1)/3 ≡ 2 (mod 3) and
C(u,2) = (7+9t)(6+9t)/2 ≡ 0 (mod 3) (write C(u,2) = 3·(7+9t)(2+3t)/2; the cofactor is even and ≡ 1
(mod 3)). Hence **digit_0(windowSecond 0 u) = 2** — edge position σ+σ%2 = 0. ∎

Machine: §A m = −1, σ = 0..40: edge = 2 and first2win = σ+σ%2 and headRow = 3σ+2+σ%2, every σ,
lift-invariant (t ∈ {0, 1, 5}); σ = 0 receipt 4^u ≡ 22 (mod 27) [trits (1,1,2)].

### 2.4 Theorem (B) — m = −7, σ ≥ 3 (+ the σ ∈ {0,1,2} analysis)

**Statement.** ThinSolution (−7) u. Then for every σ ≥ 3:
digit3 (windowSecond σ (3^σ·u)) (σ + σ%2) = 2, and it is the first 2 of the window (head1Row(σ) =
3σ+2+σ%2). For σ ∈ {0, 1, 2} the first 2 of 4^(3^σ·u) sits at rows **4, 5, 10** respectively.

*Proof.* σ ≥ 3: TW + Lemma 4 give G(−7) = 4, bump form with witness W₇(σ). For σ ≥ 3 the trits of w₋₇ at
positions ≥ 3 agree with w₋₁ (d_j = [j odd]; the position-2 deviation is below σ). The §2.2 table then gives
the same two cases as (A): σ even (≥ 4): digit_σ = 2, edge = σ; σ odd (≥ 3): digit_σ = 1+2 → 0 carry,
digit_{σ+1} = 2, edge = σ+1. Positions < σ: word digits (0/1); digit_σ = 0 for σ odd. ∎ (first-2: §2.5)

**σ = 1 (why row 5, not the edge row 6).** TW applies (3² = 9 > 7): windowSecond ≡ w₋₇ + 2·3 + 9
(mod 27), and w₋₇ ≡ 36 (mod 81) (36 = (0,0,1,1)₃), so windowSecond ≡ 36 + 6 + 9 = 51 ≡ **24 (mod 27)** =
(0,2,2)₃. The bump's 2·3^σ lands on d_1(w₋₇) = **0** (w₋₁ has 1 there): digit_1 = 0 + 2 = **2** — a window 2
at position 1, *below* the edge position 2 (whose digit is d_2+1 = 1+1 = 2 as well, no carry). First 2 at
position 1 ⟹ row 2σ+2+1 = **5**. (Row 6 also carries a 2 — harmless, the head is the *first* 2.)
Receipt: 4^(3u) ≡ 1954 (mod 3^7), trits (1,0,1,0,0,2,2) — rows 4,5,6 = 0,2,2 exactly as TW predicts
(windowSecond ≡ 24 (mod 27): digits (0,2,2)).

**σ = 2 (why row 10 — the carry cascade).** E = d_2(w₋₇) + 3·d_3(w₋₇) + 5 = 1 + 3 + 5 = 9 ≡ 0 (mod 9):
both digits vanish — digit_2 = 1+2 = 3 → 0 carry 1, digit_3 = 1+1+1 = 3 → 0 carry 1 — and
**windowSecond ≡ 0 (mod 81)** (36 + 18 + 27 = 81). The cascade pushes the first 2 to position 4 (verified
directly: digit_4 = 2; 4th-order TW would be needed to *derive* it), i.e. row 2σ+2+4 = **10**.
Receipt: 4^(9u) ≡ 118369 (mod 3^12), trits (1,0,0,1,0,1,0,0,0,0,2,0) — rows ≤ 9 clean, row 10 = 2.

**σ = 0 (no TW — |m| = 7 > 3 = 3^(σ+1); the floor step W2 fails).** Direct: windowFirst 0 u = u + 3C(u,2) +
9B₀′ with u ≡ 4 (mod 9) (k = 2 lock u ≡ 2m ≡ 4; k = 3 refines u ≡ 4 (mod 27)): digit_1(windowFirst) = 1
and digit_2(windowFirst) = 0 — rows 2, 3 clean; digit_3(windowFirst) = **2** (u ≡ 58 (mod 81): windowFirst ≡
139 (mod 243), 139 = (1,1,0,2,1)₃) ⟹ row **4**. Equivalently windowSecond 0 u ≡ 1 (mod 3) (digit_0 = 1:
W2 = 1 + 3t + C(u,2) + 3B₀′ with C(u,2) ≡ 0 (mod 3), t ≡ 0 (mod 3)). Receipt: 4^u ≡ 418 (mod 3^6),
trits (1,1,1,0,2,1). ∎

### 2.5 First-2 assembly (head rows) — the three row bands of 4^(3^σ·u)

For m ∈ {−1, −7}, σ ≥ 1 (σ = 0 by the receipts):

* **Rows 0..σ**: 4^K = 1 + 3^(σ+1)·windowFirst (B4a STEP 1) ⟹ digits (1, 0, …, 0) — 2-free.
* **Rows σ+1..2σ+1** (window_read_first): digits 0..σ of windowFirst = digits 0..σ of
  **r := (m + 3^(σ+1))/2 ∈ [0, 3^(σ+1))** (the W2-step: windowFirst ≡ r (mod 3^(σ+1))).
  m = −1: r = (3^(σ+1)−1)/2 = Σ_{j ≤ σ} 3^j — all trits 1. m = −7: r = Σ_{j ≤ σ} 3^j − 3 — trits 1 except
  position 1 = 0. **Both 2-free.**
* **Rows 2σ+2 + j** (window gluing): digits j of windowSecond: j < σ: word digits (2-free);
  j = σ: 2 (σ even) or 0 (σ odd); j = σ+1: 2. First 2 at j* = σ+σ%2 ⟹ **row 3σ+2+σ%2**.

Corollary (the row functions, σ = 0..40 machine-verified):
**head4Row(σ) = 3σ+2+σ%2 = 2, 6, 8, 12, 14, 18, 20, 24, … (m = −1, all σ ≥ 0);**
**head1Row(σ) = 4, 5, 10 (σ = 0, 1, 2), then 3σ+2+σ%2 = 12, 14, 18, 20, … (m = −7, σ ≥ 3).**

---

## §3. The exact σ ∈ {0,1,2} receipts (recomputed; skeleton values EXACT)

Method (§C of edge_check.py): minimal lock level k = row − σ (u ≡ ρ (mod 3^k) suffices for 4^K mod
3^(row+1) since ord(4) mod 3^(row+1) = 3^row and K = 3^σ·u); buffer one level deeper; cross-check against the
deep lift u₂₀ = pinned(m, 20); verify rows < row clean.

| σ | row | k | u (mod 3^k) | 4^(3^σ·u) | trits 0..row | rows<row clean |
|---|---|---|---|---|---|---|
| 0 | 4 | 4 | 58 | **418 (mod 3^6)** | (1,1,1,0,**2**,1) | ✓ |
| 1 | 5 | 4 | 58 | **1954 (mod 3^7)** | (1,0,1,0,0,**2**,2) | ✓ |
| 2 | 10 | 8 | 3460 | **118369 (mod 3^12)** | (1,0,0,1,0,1,0,0,0,0,**2**,0) | ✓ |

* The skeleton's pinned residues are **exact**, not merely congruent: u ≡ **544** (mod 3^6) at σ = 0
  (pinned(−7, 6) = 544; the receipt itself needs only u mod 3^5 = 58 since 544 = 58 + 2·243 and
  ord(4) mod 3^6 = 3^5); 3u ≡ **1632** (mod 3^7) at σ = 1 (= 3·544; needs only 3u mod 3^6 = 174);
  9u ≡ **90189** (mod 3^12) at σ = 2 (u ≡ 10021 (mod 3^10), 9·10021 = 90189). **No repair needed** —
  the earlier suspicion (u = 58 "should replace 544") was an artifact of too-shallow pinning.
* m = −1 receipts (optional — the general law already covers σ = 1, 2): σ = 0: u ≡ 7 (mod 9),
  4^u ≡ 22 (mod 27) = (1,1,**2**)₃, head4Row(0) = 2 (lock level 2: 2u·c(1) = 14u ≡ −1 (mod 9) ⟹ u ≡ 7);
  σ = 1: 4^(3u) ≡ 1495 (mod 3^8), row 6; σ = 2: 4^(9u) ≡ 55027 (mod 3^10), row 8.
* Full trit tables σ = 0..5 (§D of edge_check.out), e.g. m = −7 σ = 5: 4^(243u) ≡ 3118758958 (mod 3^21),
  trits (1,0,0,0,0,0,1,0,1,1,1,1,0,0,1,1,0,0,**2**,**2**,0) — first 2 at row 18 = 3·5+2+1. ✓

---

## §4. Controls m ∈ {+1, +5, −5, +7} (recorded; the non-rider kills are even earlier)

TW holds for all six (E1: 240/240), but with G = 5 for m ∈ {+1, −5, +7} — bump 3^σ+3^(σ+1), which puts
**1** (not 2) at the edge position — and G = 4 for m = +5 (edge digit is 2 for σ ≥ 1, same as the riders!).
The decisive difference is **upstream**, in the r-part r = (m+3^(σ+1))/2 = Σ_{j≤σ}3^j + q, q := (m+1)/2:

| m | q | r's first 2 | first-2 row of 4^(3^σ·u) (σ ≥ 1) | edge digit at σ+σ%2 |
|---|---|---|---|---|
| +1 | +1 | d_0(r) = 2 | **σ+1** (σ = 0: 1) | always **1** |
| −5 | −2 | d_0(r) = 2 (borrow) | **σ+1** (σ = 0: 1) | 2 only at σ = 1 |
| +7 | +4 | d_0(r) = 2 | **σ+1** (σ = 0: 1) | 2 at σ ≤ 2, then 1 |
| +5 | +3 | d_1(r) = 2 | **σ+2** (σ = 0: 7) | **2** (σ ≥ 1; G = 4) |
| −1 | 0 | none (all 1s) | **3σ+2+σ%2** | **2** (rider) |
| −7 | −3 | none (d_1 = 0) | **3σ+2+σ%2** (σ ≥ 3); 4, 5, 10 | **2** (σ ≥ 3; rider) |

Simplest Lean split (one congruence): digit at row σ+1 of 4^K = digit_0(windowFirst) = u·c_σ ≡ u ≡ 2m
(mod 3), i.e. **= −m mod 3**: the four m ≡ 1 (mod 3) die at row σ+1 with digit 2; the riders
m ≡ 2 (mod 3) survive (digit 1) and are killed at the window edge. Among the six with m ≡ 2 (mod 3)
(i.e. m ≡ 5 (mod 6): {−1, −7, +5}), m = +5 alone has a 2 in its r-part (q = 3) — the riders are exactly
{−1, −7}. (Recorded: m = +5's window word 21/8 additionally has a 2 at position 1, so its window would
fire at row 2σ+3 if the r-part were clean.)

---

## §5. Numerics (edge_check.py → edge_check.out; ALL CHECKS PASSED)

* **§0 tower/pins**: cube-law tower mod 3^120 (anchor 1, 7, 9709; stabilization ✓); Hensel refinement
  m ∈ {−1,−7} verified k = 2..91. pinned(−1) = 1, 7, 16, 43, 43, 286, 1744, 6118, 12679, 52045, …;
  pinned(−7) = 1, 4, 4, 58, 58, 544, 1273, 3460, 10021, 10021, 10021, …
* **§A riders σ = 0..40** (u pinned to level 2σ+8 — 4^K mod 3^(3σ+8) and windowSecond mod 3^(σ+5)
  faithful; lift-independence t ∈ {0,1,5}): m = −1: edge digit = 2, first-2 row = 3σ+2+σ%2 at every σ ∈
  0..40; m = −7: same for every σ ≥ 3; σ ∈ {0,1,2}: heads 4, 5, 10; edge digits 1, 2, 0 (σ = 1: edge digit
  is 2 but row 5 fires first; σ = 2: the 81-cascade). W2 digit pattern at (σ, σ+1): (2,2) [σ even] /
  (0,2) [σ odd] — U := W2/3^σ ≡ 8 (σ even) / 6 (σ odd) (mod 9) — stable through σ = 40; digit_{σ+2} has
  **no** third-order law (4th order; takes values 0/1/2 in the data, e.g. [2,2,2] at σ = 8, [0,2,0] at σ = 7).
* **§B derivation audit** σ = 1..40 both riders: Lemma 1 (W1+floor+j=1 read), Lemma 2 (PIN2), Lemma 3
  (TW-general), rider law 8·W2 = m²−4+4·3^σ (mod 3^(σ+2)), U ∈ {8, 6} — all PASS; word trit tables
  −3/8 = (0,1,0,1,…), 45/8 = (0,0,1,1,0,1,…) and the E-table exactly as in §2.2 (m = −7: E = 5, 8, 0, 6,
  8, 6, 8, … for σ = 0..: the E = 5 at σ = 0 is outside TW — recorded from the word alone).
* **§C/§D receipts** — §3 above (418/1954/118369 + m = −1 receipts; full trit tables σ ≤ 5; row functions
  head4Row = 2, 6, 8, 12, 14, 18, …, head1Row = 4, 5, 10, 12, 14, 18, …).
* **§E controls**: E1 TW with G(m): **320/320** (six m σ = 1..40; odd |m| ≤ 31 at σ = 4..8 — the
  G = 4 ⟺ m ≡ 5 (mod 6) criterion holds beyond the six). E2: controls' head rows σ+1 (m = +1, −5, +7; all
  σ ≥ 0) and σ+2 (m = +5, σ ≥ 1; row 7 at σ = 0); TW per control PASS σ = 1..40.
* **§EXTRA**: tower_reflection σ = 0..40 ✓; 2·windowFirst ≡ m (mod 3^(σ+1)) both riders σ = 0..40 ✓.

---

## §6. Lean lemma chain (signatures; statement bank for GSTMahlerSixExclusions.lean §4)

```lean
-- Level 0 — lock reads at k = 1, 2 (all ThinSolution; c 0 = 1, c 1 = 7)
theorem thin_lock_u_mod3 (m : ℤ) (u : ℕ) (h : ThinSolution m u) : (u:ℤ) ≡ 2*m [MOD 3]
theorem thin_lock_u_mod9 (m : ℤ) (u : ℕ) (h : ThinSolution m u) : (u:ℤ) ≡ 2*m [MOD 9]
-- Level 1 — PIN2 (locks σ+1, 2σ+3; freeze; G1' = Σ_{t≤σ+1} 3^t = (3^(σ+2)−1)/2; congruence division)
theorem pin_two (m : ℤ) (u : ℕ) (h : ThinSolution m u) (σ : ℕ) :
    ∃ e : ℤ, 2*(u:ℤ)*(c σ) - m = 3^(σ+1)*e
      ∧ 3^(σ+2) ∣ e - ((u:ℤ)*(c σ)^2 - 2*3^σ*(u:ℤ)*(c σ)^3)
-- Level 2 — TW-general (W1 W2 of B4b + pin_two + c_σ³ ≡ 1 [MOD 9] + e ≡ u [MOD 3] + B₀ ≡ C(u,3) [MOD 3])
theorem window_third (m : ℤ) (u : ℕ) (h : ThinSolution m u) (σ : ℕ)
    (hm : Odd m) (hmb : |m| < 3^(σ+1)) (hσ : 1 ≤ σ) :
    3^(σ+2) ∣ 8*((windowSecond σ (3^σ*u) : ℤ)) - (m*m - 4) + 3^σ*(8*(u:ℤ))
      - 3^(σ+1)*(2*m*(u:ℤ) + 2*((u.choose 3 : ℤ)))
-- Level 3 — G-specialization (thin_lock_u_mod9 + Lucas C(u,3) ≡ digit_1 u [MOD 3] + 2mu ≡ 1 [MOD 3])
theorem window_third_G (m : ℤ) (u : ℕ) (h : ThinSolution m u) (σ : ℕ)
    (hm : Odd m) (hmb : |m| < 3^(σ+1)) (hσ : 1 ≤ σ) :
    3^(σ+2) ∣ 8*((windowSecond σ (3^σ*u) : ℤ)) - (m*m - 4)
      - ((if m % 6 = 5 then 4 else 5) * 3^σ)          -- G = 4 ⟺ m ≡ 5 (mod 6)
-- Level 4 — bump form with explicit word witnesses (8 invertible mod 3^(σ+2); 40 ≡ 4 [MOD 9])
--   W₁ σ := 3*(9^(σ/2+1)-1)/8  (trits: [j odd], j ≤ σ+1);  W₇ σ := 9 + 3*(9^(σ/2+1)-9)/8
theorem window_edge_shape_head4 (u : ℕ) (h : ThinSolution (-1) u) (σ : ℕ) (hσ : 1 ≤ σ) :
    3^(σ+2) ∣ (windowSecond σ (3^σ*u) : ℤ) - (3*(9^(σ/2+1)-1)/8 : ℤ) - 2*3^σ - 3^(σ+1)
theorem window_edge_shape_head1 (u : ℕ) (h : ThinSolution (-7) u) (σ : ℕ) (hσ : 1 ≤ σ) :
    3^(σ+2) ∣ (windowSecond σ (3^σ*u) : ℤ) - (9 + 3*(9^(σ/2+1)-9)/8 : ℤ) - 2*3^σ - 3^(σ+1)
-- Level 5 — THE EDGE LAWS (A), (B): digit read of the bump form; E = d_σ(w)+3d_{σ+1}(w)+5 ∈ {8,6}
theorem window_edge_head4 (u : ℕ) (h : ThinSolution (-1) u) (σ : ℕ) :
    digit3 (windowSecond σ (3^σ*u)) (σ + σ % 2) = 2                    -- ALL σ ≥ 0 (σ=0 direct)
theorem window_edge_head1 (u : ℕ) (h : ThinSolution (-7) u) (σ : ℕ) (hσ : 3 ≤ σ) :
    digit3 (windowSecond σ (3^σ*u)) (σ + σ % 2) = 2                    -- σ ≥ 3
-- Level 6 — firing rows (window_read of B4a + 2-freeness of the three row bands, §2.5)
theorem head4_row_fires  (u : ℕ) (h : ThinSolution (-1) u) (σ : ℕ) :
    digit3 (4^(3^σ*u)) (3*σ + 2 + σ % 2) = 2
theorem head4_row_first (u : ℕ) (h : ThinSolution (-1) u) (σ : ℕ) (p : ℕ) (hp : p < 3*σ + 2 + σ % 2) :
    digit3 (4^(3^σ*u)) p ≠ 2
theorem head1_row_fires  (u : ℕ) (h : ThinSolution (-7) u) (σ : ℕ) (hσ : 3 ≤ σ) :
    digit3 (4^(3^σ*u)) (3*σ + 2 + σ % 2) = 2
theorem head1_row_first (u : ℕ) (h : ThinSolution (-7) u) (σ : ℕ) (hσ : 3 ≤ σ) (p : ℕ)
    (hp : p < 3*σ + 2 + σ % 2) : digit3 (4^(3^σ*u)) p ≠ 2
-- Level 7 — σ ∈ {0,1,2} receipts for m = −7 (finite computations; decide/norm_num-level)
example : (4^(3^0*(58:ℕ))) % 3^6 = 418 ∧ 3^4 ∣ 2*(58:ℕ)*(c 3) + 7      -- row 4
example : (4^(3^1*(58:ℕ))) % 3^7 = 1954 ∧ 3^5 ∣ 2*(58:ℕ)*(c 4) + 7    -- row 5
example : (4^(3^2*(3460:ℕ))) % 3^11 = 118369 ∧ 3^8 ∣ 2*(3460:ℕ)*(c 7) + 7  -- row 10
```

Lean notes. (i) PIN2 is the *only* new depth: everything else is B4b's W1–W2 plus bookkeeping. The
congruence division in PIN2(d) is `Int.mul_left_cancel`-style on 3^(σ+1); keep D′ un-divided until that
step (Lean-cheapest). (ii) Lemma 4's Lucas step can be replaced by the period-9 induction
C(u+9,3) − C(u,3) = (9u²+63u+168+27·(…))/2 ≡ 0 (mod 3) plus `decide` on u mod 9 — or cite Mathlib's Lucas
if present. (iii) The E-packaging (§2.2) is a single `Nat.div_mod` on the witness
(d_σ(w)+3·d_{σ+1}(w)+5): digit_σ(W2) = E % 3, digit_{σ+1}(W2) = E/3 % 3 — no carry lemma needed beyond
E < 9 ⟹ two clean trits (E = 9 case appears only at m = −7, σ = 2, outside the (B) range). (iv) The
witness division by 8 is exact in ℕ (9 ≡ 1 (mod 8)); all statements above are division-free after the
witnesses are defined. (v) σ = 0 of (A): the one-liner of §2.3 (u ≡ 7 (mod 9) ⟹ digit_0 = 2);
windowSecond 0 u = (u−1)/3 + C(u,2) + 3·B₀′ needs only the k = 2 lock.

## §7. Valuation/dependency ledger

| # | Fact | Where |
|---|---|---|
| V8 | v₃(3^(s−σ)(c_s²−c_σ²)) ≥ σ+2 for s ≥ σ+1 (freeze) | PIN2(c) |
| V9 | 2s−σ ≥ σ+2 ⟺ s ≥ σ+1 (cubic sum cutoff) | PIN2(c) |
| V10 | v₃((m+3^(σ+1)e)² − m² − 2me·3^(σ+1)) ≥ 2σ+2 ≥ σ+2 | TW(b) |
| V11 | c_σ ≡ 7 (mod 9) ⟹ c_σ³ ≡ 343 ≡ 1 (mod 9) | TW(c) |
| V12 | e ≡ u·c_σ² ≡ u (mod 3) (PIN2) | TW(e) |
| V13 | B₀ ≡ C(u,3)·c_σ³ ≡ C(u,3) (mod 3) | TW(d) |
| V14 | 8·(2·3^σ+3^(σ+1)) = 40·3^σ ≡ 4·3^σ (mod 3^(σ+2)); 8·(3^σ+3^(σ+1)) ≡ 5·3^σ | bump form |
| V15 | ord(4) mod 3^p = 3^(p−1) (receipt faithfulness: u pinned to level p−1−σ) | §3 numerics |
| V16 | witnesses: −3/8 − W₁(σ) = −3^(2⌊σ/2⌋+3)/8, v₃ ≥ σ+2; same for W₇ | §2.1 |

Dependencies: PIN2 = freeze + cube law + lock 2σ+3 (no LTE, no reflection law). TW = W1+W2 (B4b) + PIN2.
(A)/(B) = TW + Lemma 4 + witness trits. The six exclusions: riders via (A)/(B) + window_read (B4a);
non-riders via the row-(σ+1) congruence digit = m mod 3 (§4) — one line each.

## §8. Bottom line for the Lean file

1. Prove (A) and (B) via the chain PIN2 → TW → window_third_G → window_edge_shape → window_edge_head4/1
   (§6 Levels 1–5). The critical new lemma is **PIN2** (locks σ+1 and 2σ+3 only); everything else is
   B4b machinery + trit bookkeeping. σ = 0 of (A) is a direct one-liner (k = 2 lock).
2. head4Row(σ) = 3σ+2+σ%2 (m = −1, all σ ≥ 0); head1Row(σ) = 4, 5, 10 (σ = 0, 1, 2) then 3σ+2+σ%2
   (m = −7, σ ≥ 3) — **no repair of the skeleton's row functions is needed**; all three σ ≤ 2 receipts
   (418/1954/118369 and the pinned residues 544/1632/90189) are exact as stated.
3. The non-rider four die at rows σ+1 (m = +1, −5, +7) resp. σ+2 (m = +5, σ ≥ 1; row 7 at σ = 0) —
   provable by the single congruence digit_{σ+1}(4^K) = m mod 3 plus the r-trit read (§4) if the
   exclusions want uniform treatment; recorded numerically σ = 0..40.
4. TW is *tight* at order 3: digits (σ, σ+1) are pinned ((2,2)/(0,2) for G = 4), digit σ+2 is not
   (4th-order; numerically 0/1/2 irregularly). U := windowSecond/3^σ ≡ 8 (σ even) / 6 (σ odd) (mod 9)
   for the riders — the corrected form of the earlier "U ≡ 5" misprint.
