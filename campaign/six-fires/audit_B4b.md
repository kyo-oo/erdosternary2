# audit_B4b — the DOUBTER's adversarial audit of W3 (PIN∞) and W4 in `derive_B4b.md`

Read-only target: `/home/z/my-project/tool-results/derive_B4b.md` §2.4 (W3/PIN∞), §2.5 (W4), with §2.2–2.3 (W1/W2)
and §2.7 (Lean decomposition) in scope; `derive_B1.md`, `derive_B4a.md`, `derive_B2_B3.md` read for context.
Verification engine: `/home/z/.venv/bin/python`, **all code written from scratch** (independent of the file's own
`windowword_check.py` / `reflect_check.py`): `/home/z/my-project/tool-results/audit_W3W4_blast.py`, run log below.

---

## VERDICT

* **W3 (PIN∞) — SOUND.** Re-derived independently from the lock at k = 2σ+1 with full valuation bookkeeping
  (§1 below); every valuation claim in the file's chain (a)–(f) checks out. Numerics: **150/150 PASS**
  (σ = 1..25 × six m, Hensel cores mod 3^(2σ+3), every lock k ≤ 2σ+3 re-verified as an exact divisibility),
  **78/78 exact big-integer e** (σ = 1..13, closed-form c_σ, integers up to ~10⁶ digits), **150/150 tightness**
  (v₃(e − u·c_σ²) = σ exactly — the file's "not improvable to mod 3^(σ+1)" remark is correct), intermediates
  D ≡ c_σ²(3^σ−1)/2 and e + 2uD ≡ 0 (mod 3^σ): 150/150. **Zero mismatches.**
* **W4 (assembly) — SOUND.** F ≡ u²c_σ² (mod 3^σ) via PIN∞ + 3^(σ+1) ≡ 0; 4u²c_σ² = (m + 3^(σ+1)e)² ≡ m²
  (mod 3^(σ+1)) by direct expansion — **no** valuation of 2u·c_σ + m and no 3-freeness of u is needed (the file's
  V5 route is the robust one; the alternate lock-squaring route also works but only for m ≢ 0 mod 3).
  8·win − (m²−4) = 4F − m² ✓. Numerics: F ≡ e + u(u−1)c_σ² and 4F ≡ m² (mod 3^σ) 150/150; word 150/150;
  word value −3/8, 21/8, 45/8 150/150; exact full-window chain (W1 shape with B₀ ∈ ℕ, F = 2·win+1
  = e + u(u−1)c_σ² + 2·3^(σ+1)B₀ **exactly**, σ = 1..3 × six m) 18/18.
* **`window_word` (repaired statement) — SOUND**, and the m-restriction is genuinely load-bearing
  (C1: m = 0, u = 0 breaks the unrestricted skeleton — re-verified; even m and out-of-range odd m break the
  fixed m²−4 word — verified in §3). The σ = 0 case for m = ±5, ±7 is handled **correctly** in the file by the
  triviality of mod 3^0 = 1 — see §4: at σ = 0, m = −7 the W2 hypothesis |m| < 3^(σ+1) **fails** and the true
  floor correction is **j = 3**, not 1; the file's §2.5 dispatches σ = 0 by "3^0 = 1 divides everything" — the
  only correct move; the Lean comment ("σ = 0: one-liner (3^0 = 1)") already does this.
* **Lean §2.7 decomposition — no circularity, no silent strengthening** (§5), but it needs
  elaboration-level repairs: `(3:ℤ)^` coercions in the ℤ-divisibilities and `↑` on `(c σ)^2`; `pin_inf` may keep
  its ∀σ (σ = 0 is trivially true — genuinely stronger than the file's σ ≥ 1 lemma and still provable);
  `window_word` keeps the σ = 0 split. `B : ℤ` (vs the derivation's B₀ ∈ ℕ) is a weakening — fine.
* **Two remark-level errors found in `derive_B4b.md` (neither touches W3/W4/`window_word`) — repairs in §6:**
  1. §2.5 words remark "(all have v₃ = 1)" is **false for m = ±7**: (m²−4)/8 = 45/8 and v₃(45) = **2**
     (45 = 9·5). The file's own σ = 2 data ("m=±7 → 0 (mod 9)") already shows v₃ ≥ 2. For m = ±1, ±5 it is 1. 
  2. §2.6 case table row "m odd ⟹ j = 1" under the stated hypothesis |m| < 2·3^(σ+1) is **false in both outer
     bands**: odd m ∈ [3^(σ+1), 2·3^(σ+1)) gives **j = −1**; odd m ∈ (−2·3^(σ+1), −3^(σ+1)] gives **j = +3**
     (machine-checked: σ = 2, m ∈ {29, 31, 53} → j = −1; m ∈ {−29, −31, −53} → j = +3). Correct hypothesis for
     the j = 1 row: **|m| < 3^(σ+1)** (exactly what W2 proves; the six m satisfy it for every σ ≥ 1).
* **One slip in the audit prompt's own re-derivation (not in the file):** δ_s/3^(σ+1) = 3^(s−σ)·c_s² +
  **3^(2s−σ)**·c_s³, not 3^(s+σ)·c_s³ (the exponent is 2s+1 − (σ+1) = 2s−σ). Harmless: 2s−σ ≥ σ ⟺ s ≥ σ,
  so the cube terms still vanish mod 3^σ; machine-checked as an exact identity (audit [T6]).
  (Also caught during development: my own first j-prediction for m = ±9 at σ = 0 was wrong — actual j = ∓/+3,
  since 2r−m ∈ [−9,−5] there. The DOUBTER doubts itself first.)

---

## §1. Independent re-derivation of W3 (full valuation bookkeeping)

Objects: `c(s+1) = c s + δ_s`, `δ_s = 3^(s+1)·(c s)² + 3^(2s+1)·(c s)³` (cube law; verified from the closed
form 4^(3^(s+1)) = (1+3^(s+1)c_s)³ by exact expansion, and two-method exact through depth 13 — audit [T1]).
`ThinSolution m u`: ∀k ≥ 1, 3^k ∣ 2u·c(k−1) − m. Locks used: k = σ+1 (defines e) and k = 2σ+1 (the deep pin).

**Chain.** 2u·c(2σ) − m = (2u·c_σ − m) + 2u·Σ_{s=σ}^{2σ−1} δ_s = 3^(σ+1)·e + 2u·3^(σ+1)·D = 3^(σ+1)(e + 2uD),
where D := Σ_{s=σ}^{2σ−1} δ_s/3^(σ+1) ∈ ℤ (each δ_s has v₃ ≥ s+1 ≥ σ+1). The lock at k = 2σ+1 forces
3^(2σ+1) ∣ 3^(σ+1)(e + 2uD), and cancelling 3^(σ+1) (V4) gives **e ≡ −2uD (mod 3^σ)**. Then:

* **D mod 3^σ.** δ_s/3^(σ+1) = 3^(s−σ)·c_s² + 3^(2s−σ)·c_s³.
  * Cube terms: v₃ = 2s−σ + 3v₃(c_s) ≥ 2s−σ ≥ σ for s ≥ σ ⟹ ≡ 0 (mod 3^σ). ✓ (audit [T6], exact.)
  * Square terms: replace c_s² by c_σ². c_s² − c_σ² = (c_s − c_σ)(c_s + c_σ) with **v₃(c_s − c_σ) ≥ σ+1**
    (freeze: c_s ≡ c_σ mod 3^(σ+1) for s ≥ σ) and v₃(c_s + c_σ) ≥ 0 — hence
    **v₃(c_s² − c_σ²) ≥ σ+1 unconditionally**, and 3^(s−σ)·(c_s² − c_σ²) has v₃ ≥ s+1 ≥ σ+1 > σ for
    s ≥ σ−1. ✓ (This is prompt-item (b) — see the robustness note below.)
  * So D ≡ c_σ²·Σ_{t=0}^{σ−1} 3^t = **c_σ²·(3^σ−1)/2 (mod 3^σ)**, the division by 2 being in ℤ since 3^σ is
    odd (3^σ−1 even; prompt-item (c) ✓; audit [M3]/[E2] use the integer (3^σ−1)/2, no modular inverse).
* **Conclude.** e ≡ −2uD ≡ −u·c_σ²·(3^σ−1) = u·c_σ²·(1−3^σ) ≡ **u·c_σ² (mod 3^σ)**. ✓

This matches the file's §2.4 (a)–(f) exactly (its route divides the Lemma-A congruence
c(2σ) − c_σ ≡ c_σ²(3^(2σ+1) − 3^(σ+1))/2 (mod 3^(2σ+1)) by 3^(σ+1) via V4 — same computation, packaged).
Prompt-item (a), the s = σ term: δ_σ/3^(σ+1) = c_σ² + 3^σ·c_σ³ — the cube part vanishes mod 3^σ and the square
part contributes c_σ²·3^0 = c_σ², the t = 0 term of the geometric sum. ✓ No term is dropped or double-counted;
the σ-term count (Σ_{t=σ+1}^{2σ} has exactly σ terms) is right, and G1 degenerates correctly at σ = 0 (0 = 0).

**Robustness note on (b).** The sharp statement v₃(c_s + c_σ) = 0 (i.e. c_s ≡ c_σ ≡ 1 mod 3, `lteCoeff_mod3_one`)
is **not needed anywhere in W3's chain** — only v₃ ≥ σ+1 for the square difference is used, and that follows from
the freeze alone because v₃(xy) = v₃(x) + v₃(y) and v₃(c_s + c_σ) ≥ 0. The mod-3-one fact only upgrades ≥ to =
(it underwrites the *tightness* remark, not the lemma). Consequently W3 does **not** depend on any identification
of `GSTTowerFire.c` with `GSTCanonicalTailLTE.lteCoeff`: `delta_shape`/Lemma A and PIN∞ are freeze-only.
(Numerically c_s ≡ 1 mod 3 for s ≤ 53 anyway — audit [T2]/[T7].)

**Every file valuation claim re-checked:** V1 (2s+1 ≥ 2σ+1 ⟺ s ≥ σ ✓), V2 (≥ σ+1 ✓, see above — even without
mod-3-one), V3 (s+σ+2 ≥ 2σ+1 ⟺ s ≥ σ−1 ✓; used only for s ≥ σ ✓), V4 (3^(σ+1)X ≡ 3^(σ+1)Y mod 3^(2σ+1)
⟺ X ≡ Y mod 3^σ ✓ — cancellation in ℤ), V5 (see §3 — direct expansion, trivially ≥ σ+1), V6 (2 invertible
mod 3^(σ+1); m odd, |m| < 3^(σ+1) ⟹ r = (m+3^(σ+1))/2, j = 1 ✓ — boundaries probed in §4). G1/G2 are honest
geometric sums; the σ = 0 degenerate case is 0 = 0.

---

## §2. Numeric blast — 150 cases + exact integers + probes (all output from `audit_W3W4_blast.py`)

Method (independent of the file's scripts): exact cube-law tower cross-checked against the closed form
(4^(3^n)−1)/3^(n+1) through depth 13 ([T1]); modular cube-law tower mod 3^53 cross-checked against it ([T7]);
u₀ = level-by-level Hensel lift of 2u·c(k−1) ≡ m (mod 3^k) to k = 2σ+3 (each level's refinement checked — a
per-level freeze receipt), **every** lock k ≤ 2σ+3 then verified as an exact integer divisibility; e computed
from 2u·c_σ − m mod 3^(2σ+3) (which determines e mod 3^(σ+2) exactly); window read from 4^K mod 3^(3σ+3) by
two independent modpows. Full-integer e is infeasible above σ ≈ 13 (c_σ would carry ~5·10¹¹ digits at σ = 25),
so the exact-integer run covers σ = 1..13 — integers up to ~10⁶ digits — and the residue run covers all of
σ = 1..25; the two agree on their overlap.

```
PASS [T1] exact cube-law tower == closed form, n = 0..13
PASS [T2] c_s ≡ 1 (mod 3) for all s ≤ 13
PASS [T3] freeze c_w ≡ c_v (mod 3^(v+1)), 0 ≤ v ≤ w ≤ 13 — exact
PASS [T4] Lemma A (delta_shape): δ_s ≡ 3^(s+1)·c_σ² (mod 3^(2σ+1)), σ ≤ 6 — exact
PASS [T5] tower_reflection residue ≡ 0 (mod 3^(2σ+1)), σ = 0..6 — exact
PASS [T6] δ_s/3^(σ+1) = 3^(s−σ)c_s² + 3^(2s−σ)c_s³ exact (cube exponent is 2s−σ, NOT s+σ)
PASS [T7] modular tower (mod 3^53) == exact tower, n = 0..13
PASS [M1] W3 PIN∞: e ≡ u·c_σ² (mod 3^σ) — 150/150 (σ = 1..25 × six m)
PASS [M2] PIN∞ tightness e ≢ u·c_σ² (mod 3^(σ+1)) — 150/150 (v₃(e−uc²) = σ exactly)
PASS [M3] W3 intermediates: D ≡ c_σ²(3^σ−1)/2 and e+2uD ≡ 0 (mod 3^σ) — 150/150
PASS [M4] locks (all k ≤ 2σ+3), W1, W2 (j=1), W4, WORD, word value — 150/150
PASS [M5] word tightness v₃(8·win−(m²−4)) = σ exactly — 150/150
PASS [M6] derive_B4b §2.8 sample word values reproduced exactly (σ = 1,2,3,5)
PASS [E1] EXACT integer e = (2u·c_σ−m)/3^(σ+1) (closed-form c_σ): PIN∞ 78/78 (σ = 1..13 × six m), all tight, e odd
PASS [E2] EXACT D = (c(2σ)−c_σ)/3^(σ+1) ≡ c_σ²(3^σ−1)/2 (mod 3^σ), σ = 1..6
PASS [E3] EXACT full window (big-int 4^K), σ = 1..3 × six m: W1 shape (B₀ ∈ ℕ),
         F = 2·win+1 = e+u(u−1)c_σ²+2·3^(σ+1)B₀ EXACTLY, WORD + tightness
```

Sample table (u₀ = Hensel core mod 3^(2σ+3); e := (2u·c_σ−m)/3^(σ+1); win := windowSecond mod 3^σ):

```
σ= 1 m=  1: u₀=   200  e≡ 2  u·c²≡ 2 (mod 3)    PIN∞ ✓  win≡ 0 (mod 3)
σ= 1 m= -1: u₀=    43  e≡ 1  u·c²≡ 1 (mod 3)    PIN∞ ✓  win≡ 0 (mod 3)
σ= 1 m=  5: u₀=    28  e≡ 1  u·c²≡ 1 (mod 3)    PIN∞ ✓  win≡ 0 (mod 3)
σ= 1 m= -5: u₀=   215  e≡ 2  u·c²≡ 2 (mod 3)    PIN∞ ✓  win≡ 0 (mod 3)
σ= 1 m=  7: u₀=   185  e≡ 2  u·c²≡ 2 (mod 3)    PIN∞ ✓  win≡ 0 (mod 3)
σ= 1 m= -7: u₀=    58  e≡ 1  u·c²≡ 1 (mod 3)    PIN∞ ✓  win≡ 0 (mod 3)
σ= 2 m=  1: u₀=   443  e≡ 8  u·c²≡ 8 (mod 9)    PIN∞ ✓  win≡ 3 (mod 9)
σ= 2 m= -1: u₀=  1744  e≡ 1  u·c²≡ 1 (mod 9)    PIN∞ ✓  win≡ 3 (mod 9)     (1744 ≡ 286 mod 729)
σ= 2 m=  5: u₀=    28  e≡ 4  u·c²≡ 4 (mod 9)    PIN∞ ✓  win≡ 6 (mod 9)
σ= 2 m= -5: u₀=  2159  e≡ 5  u·c²≡ 5 (mod 9)    PIN∞ ✓  win≡ 6 (mod 9)
σ= 2 m=  7: u₀=   914  e≡ 2  u·c²≡ 2 (mod 9)    PIN∞ ✓  win≡ 0 (mod 9)
σ= 2 m= -7: u₀=  1273  e≡ 7  u·c²≡ 7 (mod 9)    PIN∞ ✓  win≡ 0 (mod 9)
σ= 3 m=  7: u₀=  9662  e≡ 2  u·c²≡ 2 (mod 27)   PIN∞ ✓  win≡ 9 (mod 27)
σ= 5 m=  1: u₀=656543  e≡ 89  u·c²≡ 89 (mod 243) PIN∞ ✓ win≡ 30 (mod 243)
σ= 5 m= -5: u₀=1500254 e≡ 41  u·c²≡ 41 (mod 243) PIN∞ ✓ win≡ 33 (mod 243)
σ= 5 m=  7: u₀=1407155 e≡ 137 u·c²≡ 137 (mod 243) PIN∞ ✓ win≡ 36 (mod 243)
   ... (all 150 rows PASS; full table in the script's stdout)
```

Probes (all passed; predictions in parentheses where adversarial):

* **[P1] σ = 0 j-table** (W2 hypothesis boundary): m = ±1 → j = 1; m = −3 → j = 1; m = +3, +5, +7, +9 →
  j = −1; m = −5, −7, −9 → j = **+3**. So j = 1 ⟺ |m| < 3^(σ+1) (plus the r₀ = 0 edge m = −3^(σ+1)).
  **m = −7 at σ = 0: j = 3** — W2's hypothesis fails exactly as §4 below discusses; the word mod 3^0 = 1 is
  vacuous. W1+W2 identity F = 2·win + j re-verified exactly at σ = 0 for all ten m.
* **[P2/C1]** ThinSolution 0 0: 8·win − (0²−4) = 4, 3 ∤ 4 — the unrestricted skeleton statement is FALSE
  (file's counterexample confirmed).
* **[P3] general-m law at σ = 2 (mod 9)**, u = lock-consistent Hensel cores (incl. non-unit u for m ≡ 0 mod 3):
  even m = 2, 4 → j = 0, word(m²−4) **fails**; m = −2, −4 → j = 2, **fails**; odd |m| < 27 (m = ±3, ±9, ±11,
  ±13, ±23, ±25) → j = 1, word **passes** (PIN∞ and the word hold for non-unit u too — the derivation never
  assumes m ≢ 0 mod 3); odd |m| > 27 (m = 29, 31 → j = −1; m = −29, −31 → j = +3) → **fails**. The general
  identity 8·win ≡ m²−4+4(1−j) (mod 3^σ) holds in **all** 20 cases. **⟹ the §2.6 case-table odd row is wrong
  in the outer bands** (see VERDICT item 2).
* **[P4] |m| = 3^(σ+1) boundary at σ = 1**: m = −9 → j = 1 (r = 0 edge), word **passes**; m = +9 → j = −1,
  word **fails**. (The file's W2 proves the strict case |m| < 3^(σ+1); the m = −3^(σ+1) edge happens to still
  work but is not claimed — the strict "0 < r₀" in §2.3 is honest.)
* **[P5] pin-class invariance** (σ ∈ {3,5,10}): u₀, u₀+3^(2σ+2), and u₀+7·3^(2σ+1) (locks intact only up to
  2σ+1 — the exact depth W3/W4 consume) all satisfy the word; PIN∞ re-verified directly for the shifted u.
* **[P6] broken locks**: u₀+1 fails the k = 1 lock and the word fails 5/5 spot checks.
* **[P7] mirror law** u₀(m)+u₀(−m) = 3^(2σ+2) (and = 3^(2σ+3) at the deeper lift), σ ∈ {1,2,3,5,10,20} ✓.
* **[P8] file's cross-receipts**: u₀(5) = 28, u₀(−7) = 544 (mod 3^6), 3·544 = 1632 ✓.

---

## §3. W4 audit (step by step)

1. **W1** (binomial, all m, exact): 4^K = (1 + 3^(σ+1)c_σ)^u with K = 3^σ·u gives
   windowFirst = u·c_σ + 3^(σ+1)·C(u,2)·c_σ² + 3^(2σ+2)·B₀, B₀ ∈ ℕ; multiplying by 2 and inserting the lock
   2u·c_σ − m = 3^(σ+1)e gives **2·windowFirst = m + 3^(σ+1)·F** with F = e + u(u−1)c_σ² + 2·3^(σ+1)B₀.
   Verified exactly (big-int 4^K, σ = 1..3 × six m) including B₀ ∈ ℕ and the *exact* F-identity [E3];
   verified modularly (mod 3^(2σ+2)) for all 150 cases [M4]. Integrality of windowFirst's division is the
   binomial itself — no LTE invoked. ✓
2. **W2** (floor): division algorithm + uniqueness of 2x ≡ m in [0, 3^(σ+1)) + the witness r₀ = (m+3^(σ+1))/2
   (odd + odd = even; 0 < r₀ < 3^(σ+1) ⟺ |m| < 3^(σ+1)) ⟹ r = r₀ and **F = 2·windowSecond + 1 exactly**
   (j = 1). Verified exactly for σ = 1..3 and modularly for all 150 cases (2r − m = 3^(σ+1) exactly).
   Then 8·windowSecond − (m²−4) = 4F − m² ✓ (algebra: 4(2w+1) = 8w+4). No parity of e/F used — the file is
   right that the division-algorithm comparison does everything (e is in fact odd — [E1] confirms 78/78 — but
   the proof never needs it). ✓
3. **W3→F**: F = e + u(u−1)c_σ² + 2·3^(σ+1)B₀ ≡ u·c_σ² + u(u−1)c_σ² = u²·c_σ² (mod 3^σ) — uses PIN∞ and
   3^(σ+1) ≡ 0 (mod 3^σ). ✓ 150/150.
4. **4u²c_σ² ≡ m² (mod 3^(σ+1))**: (2u·c_σ)² = (m + 3^(σ+1)e)² = m² + 3^(σ+1)·(2me + 3^(σ+1)e²) — v₃ ≥ σ+1
   with **no** hypothesis on m or u. (The audit prompt's alternative — squaring the k = 2σ+1 lock — also
   yields v₃ = σ+1 but requires v₃(2u·c_σ + m) = 0, i.e. m ≢ 0 mod 3; the file's V5 route is strictly more
   robust and is the one to formalize.) Hence 4F ≡ 4u²c_σ² ≡ m² (mod 3^σ) ✓ 150/150 — and **not** mod
   3^(σ+1) (v₃(4F−m²) = σ exactly, 150/150 [M5]): the word genuinely stops at 3^σ, consistent with W3's
   tightness. ✓

---

## §4. W2's floor step at σ = 0 and m = −7 (the case the audit brief flagged)

* **The hypothesis genuinely fails there:** at σ = 0, 3^(σ+1) = 3 and |−7| = 7 > 3. The true floor data
  (u = any core with lock k = 1, e.g. u ≡ 1 mod 3): r = windowFirst % 3 = 1 and 2r − m = 9 = 3·**3**, so the
  floor correction is **j = 3**, not 1 — i.e. F = 2·windowSecond + 3. W2's r₀ = (m+3)/2 = −2 ∉ [0, 3): the
  step is inapplicable, exactly as the file's hypothesis ("σ ≥ 1, so 3^(σ+1) ≥ 9 > 7 ≥ |m|") anticipates.
* **How the file handles it — correctly.** §2.5: "σ = 0: 3^0 = 1 divides everything" — the window_word
  divisibility at σ = 0 is vacuous for **every** m, so the six-m theorem at σ = 0 needs no W2 at all. The
  "TRUE for every odd m with |m| < 3^(σ+1)" version is also fine: at σ = 0 that hypothesis admits only
  m = ±1, for which W2 works (|±1| < 3) — and mod 1 is trivial anyway. The Lean comment
  "σ = 0: one-liner (3^0 = 1). σ ≥ 1: |m| ≤ 7 < 9 ≤ 3^(σ+1)" is the correct case split.
* **Consequence for Lean:** the six-m `window_word` **must** keep the σ = 0 dispatch (or state σ ≥ 1 and
  handle σ = 0 at the call site); the `Odd m ∧ |m| < 3^(σ+1)` repair variant needs **no** case split, since
  the hypothesis then directly feeds W2 at every σ (at σ = 0 it forces m = ±1). Both are sound; see §5/§6.
* Boundary color (not claimed by the file, verified in [P4]): at |m| = 3^(σ+1), m = −3^(σ+1) still has j = 1
  (the r₀ = 0 edge), m = +3^(σ+1) has j = −1 — the hypothesis is exactly tight on the positive side.

---

## §5. Lean decomposition (§2.7) — circularity / silent-strengthening audit

**Dependency graph (no cycles):** `delta_shape` ← cube law (`c_succ_eq`/`lte_cube_law`) + freeze
(`wave_word_freeze`) only. `pin_inf` ← locks k = σ+1, 2σ+1 + `delta_shape` + G1 + V4. `window_first_read` ←
`one_add_pow_two_term` + lock k = σ+1. `window_word` ← `window_first_read` + W2 floor + `pin_inf` + W4 algebra.
Nothing downstream is cited upstream; the shared engine serves both targets as claimed. **No circularity.**

**Silent strengthening — none found; three deliberate, sound variations to be aware of:**

1. `pin_inf` is stated for **all** σ : ℕ while the file's lemma says σ ≥ 1. This is *stronger* but true: at
   σ = 0 the second conjunct is mod 1 (trivial) and the first is the k = 1 lock. The §2.4 chain even goes
   through uniformly at σ = 0 (empty sum, D = 0, G1 = 0). No repair needed — but the Lean proof must not
   silently *use* σ ≥ 1 facts (e.g. non-emptiness of the s-range).
2. `window_first_read`'s `B : ℤ` is *weaker* than the derivation's B₀ ∈ ℕ (which witnesses it) — fine.
3. `first_order_window` all-m (matches W1 exactly, as the file says).

**Elaboration repairs needed (cosmetic, but the block won't compile as written):**

* In `pin_inf` and `window_first_read`, the ℤ-side factors must be `(3:ℤ)^(σ+1)` / `(3:ℤ)^σ` — as written
  (`3^(σ+1) * e`, `3^σ ∣ e − …`) the ℕ literal meets a ℤ argument and fails elaboration. The file is
  inconsistent about this: `first_order_window`/`window_word` already use `(3:ℤ)^…` correctly.
* `(u:ℤ)*(c σ)^2` mixes ℤ and ℕ — needs an explicit `↑((c σ)^2)` (Lean 4's binop coercion may or may not
  fire depending on elaboration order; make it explicit).
* `window_word`: keep the σ = 0 one-liner + σ ≥ 1 chain as commented; `hm` (six-element set) yields Odd m and
  |m| ≤ 7 < 9 ≤ 3^(σ+1) by `decide`-level case analysis. The `e`s of `window_first_read` and `pin_inf` are
  pinned by the same defining equation 2u·c_σ − m = 3^(σ+1)·e (unique since 3^(σ+1) ≠ 0) — identify them by
  that equation; no circularity.
* W3 in Lean: prefer the file's own "Lean-cheapest shape" (keep 3^(σ+1)·D undivided through step (e), i.e.
  avoid V4) — sound and simpler; V4 is available (`Nat.mul_right_cancel`-style) if needed.

---

## §6. Exact repairs to `derive_B4b.md` (remark-level; W3/W4 statements untouched)

1. **§2.5, words remark:** "(all have v₃ = 1, consistent with `window_edge` …)" →
   "(v₃ = 1 for m = ±1, ±5; v₃ = 2 for m = ±7 since 45 = 9·5 — visible in the σ = 2 data 'm=±7 → 0 (mod 9)')".
   The word **values** −3/8, 21/8, 45/8 are correct; only the v₃ parenthetical is wrong.
2. **§2.6, case table:** the odd row "m odd ⟹ j = 1" under |m| < 2·3^(σ+1) → restrict to **|m| < 3^(σ+1)**
   (or add: odd m ∈ [3^(σ+1), 2·3^(σ+1)) ⟹ j = −1, word m²+4; odd m ∈ (−2·3^(σ+1), −3^(σ+1)] ⟹ j = 3,
   word m²−12). Machine-checked at σ = 2: m ∈ {29, 31, 53} → j = −1; m ∈ {−29, −31, −53} → j = 3. The
   general law itself (F = 2·windowSecond + j, 8·windowSecond ≡ m²−4+4(1−j) mod 3^σ) is **correct** and was
   re-verified in 20/20 probe cases. The six m ("j = 1 identically") are unaffected: |m| ≤ 7 < 9 ≤ 3^(σ+1) for
   every σ ≥ 1.
3. **§2.7 Lean block:** apply the coercion repairs of §5 (nothing mathematical).
4. **No change to W1–W4 or to the window_word statement.** The theorems are exactly as strong as proven; in
   particular W3/W4 correctly stop at mod 3^σ (tightness 150/150) and W2's hypothesis is exactly what's used.

---

## §7. Bottom line for the Lean file

`window_word` (with the m-restriction and the σ = 0 dispatch) and its engine `pin_inf` are **ready to
formalize**: the proof chain W1 → W2 → W3(PIN∞) → W4 is sound, tight, and lock-sensitive; the shared
`delta_shape` needs only the cube law and the freeze (not even c ≡ 1 mod 3); the numerics stand at
150/150 (σ = 1..25 × six m, all links independently re-verified, plus 78 exact big-integer e, 18 exact
full-window chains, and ~60 adversarial boundary probes with zero unexplained mismatches). The only defects
found in the target file are the two remark-level items of §6 — fix them so the docstring color doesn't
propagate wrong v₃/j claims into comments of the Lean payload.
