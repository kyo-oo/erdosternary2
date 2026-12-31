-- Operation 114, seat SZ2 (wave 19, session 3): THE QUIET PASS HAS SEVERAL FACES — THEY ARE ONE (in two layers).
-- Boss's order (seat SZ2): collect the faces of the quiet pass proved this wave as fields of ONE typed object and
-- prove that they coincide, building the bridges between the definitions of the four law files.
-- Repository mathematics only: ErdosTernary2.lean (gstDigit / gstDigitS / gstWideDigitS / gstCarryS, the Ω event
-- type GSTOmegaEvent, the physical row event pbRowEvent), and the kernel lane's law files PFDivisionFCarryGeometryLaw
-- (the ×4 cell laws and the quiet band), S5WorldtraceTailLaw (the Worldtrace tail), MY49QuietTilingLaw (the tiles
-- `0` / `21*0`, the tiling law and the doubling chart, the scaled LTE identity with the geometric sum), MY34BackwardQuietLaw
-- (Paid bridge B, the factor `11`, the backward remainder = carry4, the Π map), MY22MicroBridgeLaw (×4 as two ×2
-- events, the classifier of the physical row event), MY10WorldProjectionLaw (the sheet-zero rows).
-- Every theorem is preceded by a `-- LABEL:` line: RESTATEMENT of a repository theorem, or NEW (what it combines).
-- Tactics: exact, apply, intro, rw, refine, obtain/rcases, induction, simp only (core lemmas), omega, decide on closed
-- numerals only.  No sorry / admit / axiom / native_decide / set_option.  No Mathlib lemma is used.
-- Composition proofs checked at 0 errors on core Lean 4.33.0-rc2 through the byte-exact harness
-- operation-114/wave-19/SZ2/ (verbatim definitions + the ingredient statements as stand-ins; check_byte_exact: bad 0).
-- The target of OPERATION 114 (every `4^K`, `K >= 5`, has a ternary digit 2) is NOT proved by this file.
import ErdosTernary2
import PFDivisionFCarryGeometryLaw
import S5WorldtraceTailLaw
import PBDivisionBTransformationLaw
import MY22MicroBridgeLaw
import MY34BackwardQuietLaw
import MY49QuietTilingLaw
import MY10WorldProjectionLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## 0. The faces as predicates on a word `R` below the row `n`

A word is a number `R < 3 ^ n`; rows `0..n-1` are its digits.  The sheet of `R` is `4 * R` (the ×4 pass).
The faces of the wave use three different predicates, and the exact statement of which face carries which
predicate is the content of §1–§3: (i) the SHEET is quiet (`4 * R` has no digit two below `n`), (ii) the WORD is
quiet (`R` has no digit two below `n`), (iii) both. -/

/-- Rows `0..n-1` of `x` carry no digit two (the truncated form of the repository's `Quiet`). -/
def sz2QuietBelow (x n : Nat) : Prop := ∀ p, p < n → digit3 x p ≠ 2

/-- The Boolean form of `sz2QuietBelow`, for counting. -/
def sz2Quiet (x : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (digit3 x n != 2) && sz2Quiet x n

/-- F3 (run face, on the word): the digit word of `R` (least significant digit first) has no factor `11` in rows
`0..n-1` — the truncated form of MY34's `op114_my34_no11`. -/
def sz2No11 (R n : Nat) : Prop := ∀ p, 1 ≤ p → p < n → ¬ (digit3 R p = 1 ∧ digit3 R (p - 1) = 1)

/-- F4 (carry sheet): the ×4 carry of `R` stays in the band `{0, 1}` at every row `0..n`. -/
def sz2Band (R n : Nat) : Prop := ∀ p, p ≤ n → carry4 R p ≤ 1

/-- F4' (carry sheet): the carry entering row `p+1` is the digit of row `p` (PF's "carry is the previous digit"). -/
def sz2CarryIsPrev (R n : Nat) : Prop := ∀ p, p < n → carry4 R (p + 1) = digit3 R p

/-- F5 (cell sheet): every physical ×4 cell of `R` below row `n` is NEITHER (no CREATE, no DESTROY, no SURVIVE). -/
def sz2CellsNeither (R n : Nat) : Prop := ∀ p, p < n → pbRowEvent R p = GSTOmegaEvent.neither

/-- F6 (backward remainder, MY34): the backward remainder of the sheet is a band carry. -/
def sz2Backward (R n : Nat) : Prop := ∀ p, p ≤ n → ((4 * R) / 3 ^ p) % 4 ≤ 1

/-- **THE QUIET PASS** (one-sided): the word `R < 3 ^ n` passes quietly when its sheet `4 * R` is quiet on rows
`0..n-1`.  The two-sided pass (word AND sheet quiet) is `QuietPass n R ∧ sz2QuietBelow R n`. -/
structure QuietPass (n : Nat) (R : Nat) : Prop where
  /-- the word has at most `n` rows -/
  lt : R < 3 ^ n
  /-- F1: the sheet `4 * R` has no digit two below row `n` -/
  sheet : ∀ p, p < n → digit3 (4 * R) p ≠ 2

/-! ## 1. Counting primitives (core recursion; no Mathlib) -/

/-- The number of indices below `N` on which the Boolean test `f` holds. -/
def sz2Count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N + 1 => sz2Count f N + (bif f N then 1 else 0)

/-- LABEL: NEW (definitional).  The Boolean and the propositional form of truncated quietness coincide. -/
-- LABEL: NEW (definitional)
theorem sz2_quiet_iff (x n : Nat) : sz2Quiet x n = true ↔ sz2QuietBelow x n := by
  induction n with
  | zero =>
      constructor
      · intro _ p hp; exact absurd hp (Nat.not_lt_zero p)
      · intro _; rfl
  | succ n ih =>
      rw [sz2Quiet, Bool.and_eq_true, bne_iff_ne, ih]
      constructor
      · rintro ⟨h1, h2⟩ p hp
        by_cases hpn : p < n
        · exact h2 p hpn
        · have hpe : p = n := by omega
          subst hpe
          exact h1
      · intro h
        exact ⟨h n (Nat.lt_succ_self n), fun p hp => h p (Nat.lt_succ_of_lt hp)⟩

/-- LABEL: NEW (definitional).  The count of a shifted range: indices `a..a+b-1` counted through `f ∘ (a + ·)`. -/
-- LABEL: NEW (definitional)
theorem sz2_count_add (f : Nat → Bool) : ∀ a b, sz2Count f (a + b) = sz2Count f a + sz2Count (fun r => f (a + r)) b := by
  intro a b
  induction b generalizing a with
  | zero => simp [sz2Count]
  | succ b ih =>
      have h1 : a + (b + 1) = (a + b) + 1 := by omega
      have h2 : (fun r => f (a + r)) b = f (a + b) := rfl
      have h3 : sz2Count (fun r => f (a + r)) (b + 1) =
          sz2Count (fun r => f (a + r)) b + (bif f (a + b) then 1 else 0) := by
        show sz2Count (fun r => f (a + r)) b + (bif (fun r => f (a + r)) b then 1 else 0) = _
        rw [h2]
      rw [h1, sz2Count, h3, ih a]
      omega

/-- LABEL: NEW (definitional).  Two tests that agree below `N` count the same below `N`. -/
-- LABEL: NEW (definitional)
theorem sz2_count_congr (f g : Nat → Bool) : ∀ N, (∀ m, m < N → f m = g m) → sz2Count f N = sz2Count g N := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ N ih =>
      intro h
      rw [sz2Count, sz2Count, ih (fun m hm => h m (Nat.lt_succ_of_lt hm)), h N (Nat.lt_succ_self N)]

/-- LABEL: NEW (definitional).  One step of the count. -/
-- LABEL: NEW (definitional)
theorem sz2_count_succ (f : Nat → Bool) (N : Nat) :
    sz2Count f (N + 1) = sz2Count f N + (bif f N then 1 else 0) := rfl

/-- LABEL: NEW (the odometer count: exactly two of three lifts survive).  For a test `P` and a digit function `g`
with values in `{0, 1, 2}`: counting, below any bound `k`, the indices that pass `P` and whose lifted digit
`(g + t) % 3` is not two, summed over the three lifts `t = 0, 1, 2`, gives twice the count of `P` — each index has
exactly two surviving lifts, whatever its digit. -/
-- LABEL: NEW (the odometer count: exactly two of three lifts survive)
theorem sz2_count_exchange (P : Nat → Bool) (g : Nat → Nat) (hg : ∀ r, g r < 3) :
    ∀ k, sz2Count (fun r => P r && ((g r + 0) % 3 != 2)) k + sz2Count (fun r => P r && ((g r + 1) % 3 != 2)) k
      + sz2Count (fun r => P r && ((g r + 2) % 3 != 2)) k = 2 * sz2Count P k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [sz2_count_succ (fun r => P r && ((g r + 0) % 3 != 2)), sz2_count_succ (fun r => P r && ((g r + 1) % 3 != 2)),
        sz2_count_succ (fun r => P r && ((g r + 2) % 3 != 2)), sz2_count_succ P]
      have hgk : g k = 0 ∨ g k = 1 ∨ g k = 2 := by
        have hlt := hg k
        omega
      have hkey : (bif P k && ((g k + 0) % 3 != 2) then 1 else 0) +
          (bif P k && ((g k + 1) % 3 != 2) then 1 else 0) +
          (bif P k && ((g k + 2) % 3 != 2) then 1 else 0) =
          2 * (bif P k then 1 else 0) := by
        cases hP : P k with
        | true =>
            rcases hgk with h0 | h1 | h2
            · rw [h0]; decide
            · rw [h1]; decide
            · rw [h2]; decide
        | false => simp
      omega

/-! ## 2. The one-sided faces: the sheet is quiet -/

/-- LABEL: NEW (definitional, core division lemmas).  Adding `c` at row `p` shifts the digit of row `p` by `c`. -/
-- LABEL: NEW (definitional, core division lemmas)
theorem sz2_digit_add_pow (x c p : Nat) : digit3 (x + c * 3 ^ p) p = (digit3 x p + c) % 3 := by
  unfold digit3
  have hp : 0 < 3 ^ p := Nat.pow_pos (by decide)
  have h1 : (x + c * 3 ^ p) / 3 ^ p = x / 3 ^ p + c := Nat.add_mul_div_right _ _ hp
  rw [h1]
  omega

/-- LABEL: RESTATEMENT of my49_quiet_tiling_law (L416) at `R := 2 * R`: the sheet `4 * R` is the double of the
doubled word.  **F1 ↔ F2.**  Rows `0..n-1` of `4 * R` are quiet iff rows `0..n-1` of the doubled word `2 * R`
tile by `0` and `21*0` (the last tile possibly open).  The tile word of the ×4 pass is the word of `2 * R`, not
of `R`: `R = 2` gives the quiet sheet `4 * 2 = 11_3` while the sheet of the tiled word `R = 1` is `4 = 11_3`
and the word `1` does not tile. -/
-- LABEL: RESTATEMENT of my49_quiet_tiling_law (L416) at R := 2 * R
theorem op114_sz2_pass_tiling (R n : Nat) :
    (∀ p, p < n → digit3 (4 * R) p ≠ 2) ↔ TiledOpen (2 * R) 0 n := by
  have h := my49_quiet_tiling_law (2 * R) n
  have h4 : 2 * (2 * R) = 4 * R := by omega
  rw [h4] at h
  exact h

/-- LABEL: NEW (decide on the classifier).  The four events of the classifier on a cell `(d, e)`. -/
-- LABEL: NEW (decide on the classifier)
theorem op114_sz2_classify_iff (d e : Nat) :
    (my22Classify d e = GSTOmegaEvent.neither ↔ (d ≠ 2 ∧ e ≠ 2)) ∧
    (my22Classify d e = GSTOmegaEvent.create ↔ (d ≠ 2 ∧ e = 2)) ∧
    (my22Classify d e = GSTOmegaEvent.destroy ↔ (d = 2 ∧ e ≠ 2)) ∧
    (my22Classify d e = GSTOmegaEvent.survive ↔ (d = 2 ∧ e = 2)) := by
  unfold my22Classify
  by_cases hd : d = 2 <;> by_cases he : e = 2 <;> simp [hd, he]

/-- LABEL: RESTATEMENT of my22_event4_eq_classify (L219) (definitional: `gstWideDigitS` is `digit3`).  The physical
×4 event of row `p` of `R` is the classifier on the digits of `R` and `4 * R` at row `p`. -/
-- LABEL: RESTATEMENT of my22_event4_eq_classify (L219)
theorem op114_sz2_row_event (R p : Nat) : pbRowEvent R p = my22Classify (digit3 R p) (digit3 (4 * R) p) :=
  my22_event4_eq_classify R p

/-- LABEL: NEW (my22_event4_eq_classify + the classifier table).  **F1 ↔ F5 (one-sided form).**  The sheet is quiet
below `n` iff no cell below `n` is CREATE or SURVIVE, i.e. every cell below `n` is NEITHER or DESTROY.  (A SURVIVE
is a digit two of the word that stays a digit two of the sheet; a quiet sheet has neither.) -/
-- LABEL: NEW (my22_event4_eq_classify + the classifier table)
theorem op114_sz2_pass_cells (R n : Nat) :
    (∀ p, p < n → digit3 (4 * R) p ≠ 2) ↔
      ∀ p, p < n → pbRowEvent R p ≠ GSTOmegaEvent.create ∧ pbRowEvent R p ≠ GSTOmegaEvent.survive := by
  have hcl (p : Nat) := op114_sz2_classify_iff (digit3 R p) (digit3 (4 * R) p)
  constructor
  · intro h p hp
    have he := h p hp
    rw [op114_sz2_row_event]
    constructor
    · intro hc
      exact he ((hcl p).2.1.mp hc).2
    · intro hs
      exact he ((hcl p).2.2.2.mp hs).2
  · intro h p hp h2
    have he := h p hp
    rw [op114_sz2_row_event] at he
    by_cases hd : digit3 R p = 2
    · exact he.2 ((hcl p).2.2.2.mpr ⟨hd, h2⟩)
    · exact he.1 ((hcl p).2.1.mpr ⟨hd, h2⟩)

/-- LABEL: RESTATEMENT of my49_power_tiling_iff (L523).  On the powers: for `K ≥ 1`, rows `0..n-1` of `4^K` are
quiet iff rows `0..n-1` of `4^K / 2` tile by `0` and `21*0`; and `4^K / 2 = 2 * 4^(K-1)`, so this is the tile
face of the word `4^(K-1)`. -/
-- LABEL: RESTATEMENT of my49_power_tiling_iff (L523)
theorem op114_sz2_power_tiling (K n : Nat) (hK : 1 ≤ K) (hK1 : 2 * 4 ^ (K - 1) = 4 ^ K / 2) :
    (∀ p, p < n → digit3 (4 ^ K) p ≠ 2) ↔ TiledOpen (2 * 4 ^ (K - 1)) 0 n := by
  rw [hK1]
  exact my49_power_tiling_iff K n hK

/-! ## 3. The word faces: the word is quiet (PF's quiet band, MY34's backward remainder) -/

/-- LABEL: RESTATEMENT of op114_pf_quiet_band (L223) + op114_pf_quiet_carry_is_previous_digit (L245) +
op114_pf_cell_vertical (L63), truncated at row `n`.  **THE WORD FACE.**  For any `R`: rows `0..n-1` of `R` carry no
digit two iff the ×4 carry of `R` stays in the band `{0, 1}` at every row `0..n` (the exit carry included).
This is a face of the WORD, not of the pass: `R = 4 = 11_3` has the band and its sheet `16 = 121_3` is loud. -/
-- LABEL: RESTATEMENT of op114_pf_quiet_band (L223) + op114_pf_quiet_carry_is_previous_digit (L245) + op114_pf_cell_vertical (L63)
theorem op114_sz2_quiet_band_iff (R n : Nat) : sz2QuietBelow R n ↔ sz2Band R n := by
  constructor
  · intro hQ p hp
    by_cases hn : n = 0
    · subst hn
      have hp0 : p = 0 := by omega
      subst hp0
      rw [op114_pf_carry4_zero]
      decide
    · have hP : ∀ q, q ≤ n - 1 → digit3 R q ≠ 2 := fun q hq => hQ q (by omega)
      by_cases hpn : p ≤ n - 1
      · exact (op114_pf_quiet_band R (n - 1) hP p hpn).1
      · have hpe : p = n := by omega
        rw [hpe]
        have hb := (op114_pf_quiet_band R (n - 1) hP (n - 1) (Nat.le_refl (n - 1))).1
        have hV := op114_pf_cell_vertical R (n - 1)
        have hn1 : n - 1 + 1 = n := by omega
        rw [hn1] at hV
        have hlt := op114_pf_digit3_lt_three R (n - 1)
        have hq := hQ (n - 1) (by omega)
        omega
  · intro hB p hp h2
    have hV := op114_pf_cell_vertical R p
    have hb := hB (p + 1) (by omega)
    omega

/-- LABEL: RESTATEMENT of op114_my34_remainder_eq_carry4 (L794).  **F6.**  The word is quiet below `n` iff the
backward remainder of the sheet `((4 * R) / 3 ^ p) % 4` is a band carry at every row `0..n` — the backward
remainder IS the forward carry. -/
-- LABEL: RESTATEMENT of op114_my34_remainder_eq_carry4 (L794)
theorem op114_sz2_quiet_backward_iff (R n : Nat) : sz2QuietBelow R n ↔ sz2Backward R n := by
  constructor
  · intro h p hp
    have hrc := op114_my34_remainder_eq_carry4 R p
    rw [hrc]
    exact (op114_sz2_quiet_band_iff R n).mp h p hp
  · intro h
    rw [op114_sz2_quiet_band_iff R n]
    intro p hp
    have hrc := op114_my34_remainder_eq_carry4 R p
    rw [← hrc]
    exact h p hp

/-- LABEL: RESTATEMENT of op114_pf_quiet_next_eq_digit (L115).  **F4'.**  On a quiet word the carry entering
row `p + 1` is the digit of row `p`; conversely the band together with this law makes the word quiet. -/
-- LABEL: RESTATEMENT of op114_pf_quiet_next_eq_digit (L115)
theorem op114_sz2_quiet_carry_is_prev_iff (R n : Nat) :
    sz2QuietBelow R n ↔ (sz2Band R n ∧ sz2CarryIsPrev R n) := by
  constructor
  · intro hQ
    have hb := (op114_sz2_quiet_band_iff R n).mp hQ
    refine ⟨hb, fun p hp => op114_pf_quiet_next_eq_digit R p (hQ p hp) (hb p (by omega))⟩
  · intro ⟨hB, hP⟩ p hp h2
    have h := hP p hp
    have hb := hB (p + 1) (by omega)
    omega

/-! ## 4. The two-sided faces: the word and its sheet are quiet -/

/-- LABEL: RESTATEMENT of op114_my34_digits_four_mul_quiet_all (L227) + op114_my34_quiet_of_digits (L178) +
op114_my34_digits_ge (L96), truncated at row `n`.  **F3.**  On a quiet word `R < 3 ^ n`: the sheet `4 * R` is quiet
below `n` iff the digit word of `R` has no factor `11` below row `n`.  (The factor `11` is read on the WORD `R`;
the tiles `0` and `11` are read on the SHEET `4 * R`, §5.) -/
-- LABEL: RESTATEMENT of op114_my34_digits_four_mul_quiet_all (L227) + op114_my34_quiet_of_digits (L178) + op114_my34_digits_ge (L96)
theorem op114_sz2_two_sided_no11 (R n : Nat) (hlt : R < 3 ^ n) (hR : sz2QuietBelow R n) :
    sz2QuietBelow (4 * R) n ↔ sz2No11 R n := by
  have hgst : ∀ q, q < n → gstDigit R q ≠ 2 := by
    intro q hq
    rw [← op114_my34_digit3_eq_gstDigit]
    exact hR q hq
  have hQR : op114_my34_quiet R := op114_my34_quiet_of_digits R n hlt hgst
  have hd := op114_my34_digits_four_mul_quiet_all R hQR
  have hconv (p : Nat) (hp : p < n) : digit3 (4 * R) p ≠ 2 ↔ gstDigit (4 * R) p ≠ 2 := by
    rw [op114_my34_digit3_eq_gstDigit]
  constructor
  · intro hS p hp1 hp hpair
    have hsum := hd.2 p hp1
    have hpair' : gstDigit R p = 1 ∧ gstDigit R (p - 1) = 1 := by
      rw [← op114_my34_digit3_eq_gstDigit R p, ← op114_my34_digit3_eq_gstDigit R (p - 1)]
      exact hpair
    have h2' : gstDigit (4 * R) p = 2 := by rw [hsum, hpair'.1, hpair'.2]
    rw [← op114_my34_digit3_eq_gstDigit (4 * R) p] at h2'
    exact hS p hp h2'
  · intro hN p hp h2
    by_cases hp0 : p = 0
    · subst hp0
      have h0 := hd.1
      rw [op114_my34_digit3_eq_gstDigit (4 * R) 0] at h2
      have hz := hgst 0 (by omega)
      omega
    · have hp1 : 1 ≤ p := by omega
      have hsum := hd.2 p hp1
      rw [op114_my34_digit3_eq_gstDigit (4 * R) p] at h2
      have hdp := hgst p hp
      have hdm := hgst (p - 1) (by omega)
      have hlt3 := op114_my34_digit_lt p R
      have hlt3m := op114_my34_digit_lt (p - 1) R
      by_cases hpair : gstDigit R p = 1 ∧ gstDigit R (p - 1) = 1
      · have h' : digit3 R p = 1 ∧ digit3 R (p - 1) = 1 := by
          rw [op114_my34_digit3_eq_gstDigit R p, op114_my34_digit3_eq_gstDigit R (p - 1)]
          exact hpair
        exact absurd h' (hN p hp1 hp)
      · omega

/-- LABEL: RESTATEMENT of my22_event4_eq_classify (L219) through the classifier table.  **F5 (two-sided form).**
Every physical ×4 cell of `R` below row `n` is NEITHER iff the word and its sheet are both quiet below `n`.  So on
the two-sided pass no cell is CREATE, DESTROY or SURVIVE. -/
-- LABEL: RESTATEMENT of my22_event4_eq_classify (L219) through the classifier table
theorem op114_sz2_two_sided_cells (R n : Nat) :
    sz2CellsNeither R n ↔ (sz2QuietBelow R n ∧ sz2QuietBelow (4 * R) n) := by
  have hcl (p : Nat) := (op114_sz2_classify_iff (digit3 R p) (digit3 (4 * R) p)).1
  constructor
  · intro h
    have he (p : Nat) (hp : p < n) : my22Classify (digit3 R p) (digit3 (4 * R) p) = GSTOmegaEvent.neither := by
      rw [← op114_sz2_row_event]
      exact h p hp
    exact ⟨fun p hp => (hcl p).mp (he p hp) |>.1, fun p hp => (hcl p).mp (he p hp) |>.2⟩
  · intro ⟨hR, hS⟩ p hp
    rw [op114_sz2_row_event]
    exact (hcl p).mpr ⟨hR p hp, hS p hp⟩

/-- LABEL: RESTATEMENT of op114_my34_even_runs_iff_quiet_four_mul (L723).  **F3 (run form).**  For every length
`N` covering the sheet: the length-`N` digit word of the sheet `4 * R` has even runs iff the sheet and the word
are both quiet (everywhere) — the two-sided pass without truncation. -/
-- LABEL: RESTATEMENT of op114_my34_even_runs_iff_quiet_four_mul (L723)
theorem op114_sz2_even_runs_iff (R N : Nat) (hN : 4 * R < 3 ^ N) :
    EvenRuns (op114_my34_word (4 * R) N) ↔ (op114_my34_quiet (4 * R) ∧ op114_my34_quiet R) := by
  rw [op114_my34_even_runs_iff_quiet_four_mul N (4 * R) hN]
  constructor
  · rintro ⟨h4, Y, hY, hYe⟩
    have hRY : R = Y := Nat.mul_left_cancel (by decide : 0 < 4) hYe
    rw [← hRY] at hY
    exact ⟨h4, hY⟩
  · intro h
    exact ⟨h.1, R, h.2, rfl⟩

/-- LABEL: NEW (the truncation bridge: op114_my34_quiet_of_digits + op114_my34_digits_ge + the factor-`11` law).
For `R < 3 ^ n`: word and sheet quiet below `n` iff both are quiet everywhere — the two-sided pass does not
depend on the length. -/
-- LABEL: NEW (the truncation bridge: op114_my34_quiet_of_digits + op114_my34_digits_ge + the factor-11 law)
theorem op114_sz2_two_sided_full (R n : Nat) (hlt : R < 3 ^ n) :
    (sz2QuietBelow R n ∧ sz2QuietBelow (4 * R) n) ↔ (op114_my34_quiet R ∧ op114_my34_quiet (4 * R)) := by
  constructor
  · intro ⟨hR, hS⟩
    have hgst : ∀ q, q < n → gstDigit R q ≠ 2 := by
      intro q hq
      rw [← op114_my34_digit3_eq_gstDigit]
      exact hR q hq
    have hQR : op114_my34_quiet R := op114_my34_quiet_of_digits R n hlt hgst
    refine ⟨hQR, ?_⟩
    have hno11 : op114_my34_no11 R := by
      intro p hp hpair
      by_cases hpn : p < n
      · have h := (op114_sz2_two_sided_no11 R n hlt hR).mp hS p hp hpn
        have h' : digit3 R p = 1 ∧ digit3 R (p - 1) = 1 := by
          rw [op114_my34_digit3_eq_gstDigit R p, op114_my34_digit3_eq_gstDigit R (p - 1)]
          exact hpair
        exact h h'
      · have hz := op114_my34_digits_ge n R hlt p (by omega)
        rw [hz] at hpair
        omega
    exact (op114_my34_quiet_four_mul_iff R hQR).mpr hno11
  · intro ⟨hR, hS⟩
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [op114_my34_digit3_eq_gstDigit]; exact hR p
    · rw [op114_my34_digit3_eq_gstDigit]; exact hS p

/-! ## 5. THE COINCIDENCE THEOREM -/

/-- **THE FACES OF THE QUIET PASS COINCIDE — IN TWO LAYERS.**  For a word `R < 3 ^ n`:
- the ONE-SIDED faces (the sheet `4 * R` is quiet below `n`): `QuietPass n R`, the tiling of the doubled word
  `2 * R` by `0` and `21*0` (MY49), and "no CREATE and no SURVIVE below `n`" (MY22);
- the WORD faces (the word `R` is quiet below `n`): PF's band `carry4 ≤ 1` on rows `0..n`, the law
  "carry = previous digit", and MY34's backward remainder `((4 * R) / 3 ^ p) % 4 ≤ 1`;
- the TWO-SIDED faces (word and sheet quiet below `n`): no factor `11` in the word, every cell NEITHER,
  band ∧ quiet sheet, backward remainder ∧ quiet sheet, and (at every covering length) even runs in the
  sheet's digit word (bridge B).
Every line is an iff; the first line says that the two-sided pass is the one-sided pass on a quiet word. -/
-- LABEL: NEW (the synthesis: MY49 tiling law + MY22 composition + PF band + MY34 bridges B, 11, remainder)
theorem op114_sz2_faces_coincide (n : Nat) (R : Nat) (hlt : R < 3 ^ n) :
    (QuietPass n R ↔ sz2QuietBelow (4 * R) n) ∧
    (QuietPass n R ↔ TiledOpen (2 * R) 0 n) ∧
    (QuietPass n R ↔ ∀ p, p < n → pbRowEvent R p ≠ GSTOmegaEvent.create ∧ pbRowEvent R p ≠ GSTOmegaEvent.survive) ∧
    (sz2QuietBelow R n ↔ sz2Band R n) ∧
    (sz2QuietBelow R n ↔ sz2Backward R n) ∧
    (sz2QuietBelow R n ↔ (sz2Band R n ∧ sz2CarryIsPrev R n)) ∧
    ((QuietPass n R ∧ sz2QuietBelow R n) ↔ (sz2QuietBelow R n ∧ sz2No11 R n)) ∧
    ((QuietPass n R ∧ sz2QuietBelow R n) ↔ sz2CellsNeither R n) ∧
    ((QuietPass n R ∧ sz2QuietBelow R n) ↔ (sz2Band R n ∧ sz2QuietBelow (4 * R) n)) ∧
    ((QuietPass n R ∧ sz2QuietBelow R n) ↔ (sz2Backward R n ∧ sz2QuietBelow (4 * R) n)) ∧
    ((QuietPass n R ∧ sz2QuietBelow R n) ↔ (op114_my34_quiet R ∧ op114_my34_quiet (4 * R))) ∧
    (∀ N, 4 * R < 3 ^ N → (EvenRuns (op114_my34_word (4 * R) N) ↔ (QuietPass n R ∧ sz2QuietBelow R n))) := by
  have hpass : QuietPass n R ↔ sz2QuietBelow (4 * R) n :=
    ⟨fun h => h.sheet, fun h => ⟨hlt, h⟩⟩
  have hQ : sz2QuietBelow R n ↔ sz2Band R n := op114_sz2_quiet_band_iff R n
  have hB : sz2QuietBelow R n ↔ sz2Backward R n := op114_sz2_quiet_backward_iff R n
  have hP : sz2QuietBelow R n ↔ (sz2Band R n ∧ sz2CarryIsPrev R n) := op114_sz2_quiet_carry_is_prev_iff R n
  have hfull : (sz2QuietBelow R n ∧ sz2QuietBelow (4 * R) n) ↔
      (op114_my34_quiet R ∧ op114_my34_quiet (4 * R)) := op114_sz2_two_sided_full R n hlt
  refine ⟨hpass, hpass.trans (op114_sz2_pass_tiling R n), hpass.trans (op114_sz2_pass_cells R n), hQ, hB, hP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hR : sz2QuietBelow R n
    · rw [hpass]
      have h := op114_sz2_two_sided_no11 R n hlt hR
      exact ⟨fun ⟨hS, _⟩ => ⟨hR, h.mp hS⟩, fun ⟨hR', hN⟩ => ⟨h.mpr hN, hR'⟩⟩
    · constructor
      · rintro ⟨hS, hR'⟩; exact absurd hR' hR
      · rintro ⟨hR', _⟩; exact absurd hR' hR
  · rw [op114_sz2_two_sided_cells]
    constructor
    · rintro ⟨hS, hR⟩; exact ⟨hR, hS.sheet⟩
    · rintro ⟨hR, hS⟩; exact ⟨⟨hlt, hS⟩, hR⟩
  · constructor
    · rintro ⟨hS, hR⟩; exact ⟨hQ.mp hR, hS.sheet⟩
    · rintro ⟨hBd, hS⟩; exact ⟨⟨hlt, hS⟩, hQ.mpr hBd⟩
  · constructor
    · rintro ⟨hS, hR⟩; exact ⟨hB.mp hR, hS.sheet⟩
    · rintro ⟨hBw, hS⟩; exact ⟨⟨hlt, hS⟩, hB.mpr hBw⟩
  · rw [hpass]
    exact ⟨fun ⟨hS, hR⟩ => hfull.mp ⟨hR, hS⟩, fun h => ⟨(hfull.mpr h).2, (hfull.mpr h).1⟩⟩
  · intro N hN
    rw [hpass]
    constructor
    · intro h
      have hq := (op114_sz2_even_runs_iff R N hN).mp h
      obtain ⟨hR', hS'⟩ := hfull.mpr ⟨hq.2, hq.1⟩
      exact ⟨hS', hR'⟩
    · rintro ⟨hS, hR⟩
      have hq := hfull.mp ⟨hR, hS⟩
      exact (op114_sz2_even_runs_iff R N hN).mpr ⟨hq.2, hq.1⟩

/-! ## 6. THE COUNTING COROLLARY: the quiet tree of the pass -/

/-- LABEL: NEW (sz2_digit_add_pow + my49_digit3_congr).  **THE LIFT LAW.**  For a word `R` and a lift `t`: the sheet
of `R + t * 3 ^ n` agrees with the sheet of `R` on rows `0..n-1`, and its row `n` is the row `n` of the sheet of
`R` advanced by exactly `t` (the odometer law of the quiet tree, on the pass words). -/
-- LABEL: NEW (sz2_digit_add_pow + my49_digit3_congr)
theorem op114_sz2_lift_digits (R t n : Nat) :
    (∀ q, q < n → digit3 (4 * (R + t * 3 ^ n)) q = digit3 (4 * R) q) ∧
      digit3 (4 * (R + t * 3 ^ n)) n = (digit3 (4 * R) n + t) % 3 := by
  have hp : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have hexp : 4 * (R + t * 3 ^ n) = 4 * R + 4 * t * 3 ^ n := by
    have ha : 4 * t * 3 ^ n = 4 * (t * 3 ^ n) := Nat.mul_assoc 4 t (3 ^ n)
    omega
  have hcongr : (4 * (R + t * 3 ^ n)) % 3 ^ n = (4 * R) % 3 ^ n := by
    rw [hexp, Nat.add_mul_mod_self_right]
  refine ⟨fun q hq => my49_digit3_congr _ _ n q hcongr hq, ?_⟩
  have h1 : (4 * R + 4 * t * 3 ^ n) / 3 ^ n = 4 * R / 3 ^ n + 4 * t := Nat.add_mul_div_right _ _ hp
  show (4 * (R + t * 3 ^ n)) / 3 ^ n % 3 = ((4 * R) / 3 ^ n % 3 + t) % 3
  rw [hexp, h1]
  omega

/-- LABEL: NEW (the lift law on the pass object).  For `R < 3 ^ n` and `t < 3`: the lift `R + t * 3 ^ n` passes
quietly at length `n + 1` iff `R` passes quietly at length `n` and `t` is not the one forbidden lift
`(digit3 (4 * R) n + t) % 3 = 2`. -/
-- LABEL: NEW (the lift law on the pass object)
theorem op114_sz2_lift_iff (R t n : Nat) (hlt : R < 3 ^ n) (ht : t < 3) :
    QuietPass (n + 1) (R + t * 3 ^ n) ↔ (QuietPass n R ∧ (digit3 (4 * R) n + t) % 3 ≠ 2) := by
  have hl := op114_sz2_lift_digits R t n
  have hle : t * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right (3 ^ n) (show t ≤ 2 by omega)
  have hlt' : R + t * 3 ^ n < 3 ^ (n + 1) := by
    rw [Nat.pow_succ]
    omega
  constructor
  · intro h
    refine ⟨⟨hlt, fun q hq => ?_⟩, ?_⟩
    · rw [← hl.1 q hq]
      exact h.sheet q (Nat.lt_succ_of_lt hq)
    · rw [← hl.2]
      exact h.sheet n (Nat.lt_succ_self n)
  · rintro ⟨⟨_, hS⟩, ht2⟩
    refine ⟨hlt', fun q hq => ?_⟩
    by_cases hqn : q < n
    · rw [hl.1 q hqn]
      exact hS q hqn
    · have hqe : q = n := by omega
      subst hqe
      rw [hl.2]
      exact ht2

/-- LABEL: NEW (decide on the three digits).  Exactly two of the three lifts survive, whatever the row-`n`
digit of the sheet: for `d < 3` the set `{t < 3 : (d + t) % 3 ≠ 2}` has exactly two elements `a < b`. -/
-- LABEL: NEW (decide on the three digits)
theorem sz2_two_lifts (d : Nat) (hd : d < 3) :
    ∃ a b, a < b ∧ b < 3 ∧ ∀ t, t < 3 → ((d + t) % 3 ≠ 2 ↔ t = a ∨ t = b) := by
    have hd3 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd3 with h0 | h1 | h2
    · refine ⟨0, 1, by decide, by decide, fun t ht => ?_⟩
      rw [h0]; omega
    · refine ⟨0, 2, by decide, by decide, fun t ht => ?_⟩
      rw [h1]; omega
    · refine ⟨1, 2, by decide, by decide, fun t ht => ?_⟩
      rw [h2]; omega

/-- LABEL: NEW (definitional).  Two Booleans with the same truth are equal. -/
-- LABEL: NEW (definitional)
theorem sz2_bool_eq_of_iff {a b : Bool} (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- LABEL: NEW (definitional).  A range of three blocks counted block by block. -/
-- LABEL: NEW (definitional)
theorem sz2_count_three_blocks (f : Nat → Bool) (k : Nat) :
    sz2Count f (k + (k + k)) =
      sz2Count (fun r => f (r + 0 * k)) k + sz2Count (fun r => f (r + 1 * k)) k +
        sz2Count (fun r => f (r + 2 * k)) k := by
  rw [sz2_count_add f k (k + k)]
  have h2 : sz2Count (fun r => f (k + r)) (k + k) =
      sz2Count (fun r => f (k + r)) k + sz2Count (fun r => f (k + (k + r))) k := sz2_count_add _ k k
  rw [h2]
  have hc0 : sz2Count f k = sz2Count (fun r => f (r + 0 * k)) k := by
    apply sz2_count_congr
    intro m _
    have h : m + 0 * k = m := by omega
    rw [h]
  have hc1 : sz2Count (fun r => f (k + r)) k = sz2Count (fun r => f (r + 1 * k)) k := by
    apply sz2_count_congr
    intro m _
    have h : k + m = m + 1 * k := by omega
    rw [h]
  have hc2 : sz2Count (fun r => f (k + (k + r))) k = sz2Count (fun r => f (r + 2 * k)) k := by
    apply sz2_count_congr
    intro m _
    have h : k + (k + m) = m + 2 * k := by omega
    rw [h]
  rw [hc0, hc1, hc2]
  omega

/-- LABEL: NEW (definitional).  The pass object and its Boolean test. -/
-- LABEL: NEW (definitional)
theorem sz2_quiet_pass_iff (R n : Nat) (hlt : R < 3 ^ n) : sz2Quiet (4 * R) n = true ↔ QuietPass n R :=
  ⟨fun h => ⟨hlt, (sz2_quiet_iff (4 * R) n).mp h⟩, fun h => (sz2_quiet_iff (4 * R) n).mpr h.sheet⟩

/-- LABEL: NEW (the lift law + the odometer count).  **THE QUIET TREE OF THE PASS.**  The number of words
`R < 3 ^ n` on the quiet pass is exactly `2 ^ n`: at every level exactly two of the three lifts of a surviving
word survive, whatever the digit of its sheet at the new row. -/
-- LABEL: NEW (the lift law + the odometer count)
theorem op114_sz2_count_pass : ∀ n, sz2Count (fun R => sz2Quiet (4 * R) n) (3 ^ n) = 2 ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hg : ∀ r, digit3 (4 * r) n < 3 := fun r => op114_pf_digit3_lt_three (4 * r) n
      have hex := sz2_count_exchange (fun r => sz2Quiet (4 * r) n) (fun r => digit3 (4 * r) n) hg (3 ^ n)
      have hb (t : Nat) (ht : t < 3) :
          sz2Count (fun r => sz2Quiet (4 * (r + t * 3 ^ n)) (n + 1)) (3 ^ n) =
            sz2Count (fun r => sz2Quiet (4 * r) n && ((digit3 (4 * r) n + t) % 3 != 2)) (3 ^ n) := by
        apply sz2_count_congr
        intro m hm
        apply sz2_bool_eq_of_iff
        have hle : t * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right (3 ^ n) (show t ≤ 2 by omega)
        have hX : m + t * 3 ^ n < 3 ^ (n + 1) := by
          rw [Nat.pow_succ]
          omega
        have hpass : sz2QuietBelow (4 * (m + t * 3 ^ n)) (n + 1) ↔ QuietPass (n + 1) (m + t * 3 ^ n) :=
          ⟨fun h => ⟨hX, h⟩, fun h => h.sheet⟩
        rw [sz2_quiet_iff (4 * (m + t * 3 ^ n)) (n + 1), hpass, op114_sz2_lift_iff m t n hm ht,
          Bool.and_eq_true, bne_iff_ne, sz2_quiet_iff (4 * m) n]
        exact ⟨fun ⟨h, h2⟩ => ⟨h.sheet, h2⟩, fun ⟨h, h2⟩ => ⟨⟨hm, h⟩, h2⟩⟩
      have hsplit : 3 ^ (n + 1) = 3 ^ n + (3 ^ n + 3 ^ n) := by
        rw [Nat.pow_succ]
        omega
      rw [hsplit, sz2_count_three_blocks, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hex, ih,
        Nat.pow_succ]
      omega

/-- LABEL: NEW (the pass object read off the count).  The counting corollary on the typed object. -/
-- LABEL: NEW (the pass object read off the count)
theorem op114_sz2_count_quiet_pass (n : Nat) :
    sz2Count (fun R => decide (R < 3 ^ n) && sz2Quiet (4 * R) n) (3 ^ n) = 2 ^ n := by
  rw [← op114_sz2_count_pass n]
  apply sz2_count_congr
  intro m hm
  rw [decide_eq_true hm, Bool.true_and]

/-! ## 7. THE CHART: the pass is a bijection onto the quiet words -/

/-- LABEL: NEW (sz2_digit_add_pow-free form of MY49's doubling chart at ×4).  The sheet chart: the image of a pass
word under `R ↦ 4 * R` is the quiet word `(4 * R) % 3 ^ n`. -/
-- LABEL: NEW (my49_digit3_congr)
theorem op114_sz2_chart_image (n R : Nat) (hR : QuietPass n R) :
    (4 * R) % 3 ^ n < 3 ^ n ∧ sz2QuietBelow ((4 * R) % 3 ^ n) n := by
  have hpos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  refine ⟨Nat.mod_lt _ hpos, fun q hq => ?_⟩
  have hcongr : ((4 * R) % 3 ^ n) % 3 ^ n = (4 * R) % 3 ^ n := Nat.mod_mod (4 * R) (3 ^ n)
  rw [my49_digit3_congr ((4 * R) % 3 ^ n) (4 * R) n q hcongr hq]
  exact hR.sheet q hq

/-- LABEL: NEW (the inverse of two, twice: my49_congr_mul_left + my49_reduce2 + my49_two_mul_inv).  Four cancels
below `3 ^ n`. -/
-- LABEL: NEW (the inverse of two, twice: my49_congr_mul_left + my49_reduce2 + my49_two_mul_inv)
theorem op114_sz2_cancel_four (n R R' : Nat) (h : (4 * R) % 3 ^ n = (4 * R') % 3 ^ n) : R % 3 ^ n = R' % 3 ^ n := by
  have hinv := my49_two_mul_inv n
  have hshape (x : Nat) : (3 ^ n + 1) / 2 * (4 * x) = 2 * (2 * x) * ((3 ^ n + 1) / 2) := by
    calc (3 ^ n + 1) / 2 * (4 * x) = 4 * x * ((3 ^ n + 1) / 2) := Nat.mul_comm _ _
      _ = 4 * (x * ((3 ^ n + 1) / 2)) := Nat.mul_assoc 4 x _
      _ = 2 * (2 * (x * ((3 ^ n + 1) / 2))) := by omega
      _ = 2 * ((2 * x) * ((3 ^ n + 1) / 2)) := by rw [Nat.mul_assoc 2 x ((3 ^ n + 1) / 2)]
      _ = 2 * (2 * x) * ((3 ^ n + 1) / 2) := (Nat.mul_assoc 2 (2 * x) ((3 ^ n + 1) / 2)).symm
  have e1 := my49_congr_mul_left (3 ^ n) ((3 ^ n + 1) / 2) (4 * R) (4 * R') h
  rw [hshape R, hshape R', my49_reduce2 (3 ^ n) (2 * R) hinv, my49_reduce2 (3 ^ n) (2 * R') hinv] at e1
  have e2 := my49_congr_mul_left (3 ^ n) ((3 ^ n + 1) / 2) (2 * R) (2 * R') e1
  have hshape2 (x : Nat) : (3 ^ n + 1) / 2 * (2 * x) = 2 * x * ((3 ^ n + 1) / 2) := Nat.mul_comm _ _
  rw [hshape2 R, hshape2 R', my49_reduce2 (3 ^ n) R hinv, my49_reduce2 (3 ^ n) R' hinv] at e2
  exact e2

/-- LABEL: RESTATEMENT of my49_doubling_surjective (L488), twice.  Every quiet word of length `n` is the sheet of
exactly one pass word of length `n`: the chart `R ↦ 4 * R` is a bijection from the pass words of length `n`
onto the quiet words of length `n`. -/
-- LABEL: RESTATEMENT of my49_doubling_surjective (L488), twice
theorem op114_sz2_chart (n : Nat) (Y : Nat) (hY : Y < 3 ^ n) (hQ : sz2QuietBelow Y n) :
    ∃ R, QuietPass n R ∧ (4 * R) % 3 ^ n = Y := by
  obtain ⟨Z, hZ, hZ2⟩ := my49_doubling_surjective n Y
  obtain ⟨R, hR, hR2⟩ := my49_doubling_surjective n Z
  have hYmod : Y % 3 ^ n = Y := Nat.mod_eq_of_lt hY
  have hZmod : Z % 3 ^ n = Z := Nat.mod_eq_of_lt hZ
  rw [hYmod] at hZ2
  have h4 : (4 * R) % 3 ^ n = Y := by
    have he : (2 * (2 * R)) % 3 ^ n = (2 * Z) % 3 ^ n := my49_congr_mul_left (3 ^ n) 2 (2 * R) Z hR2
    have h4' : 4 * R = 2 * (2 * R) := by omega
    rw [h4', he, hZ2]
  refine ⟨R, ⟨hR, fun q hq => ?_⟩, h4⟩
  have hcongr : (4 * R) % 3 ^ n = Y % 3 ^ n := by rw [h4, hYmod]
  rw [my49_digit3_congr (4 * R) Y n q hcongr hq]
  exact hQ q hq

/-- LABEL: NEW (op114_sz2_cancel_four).  The chart is injective on the pass words. -/
-- LABEL: NEW (op114_sz2_cancel_four)
theorem op114_sz2_chart_injective (n R R' : Nat) (hR : QuietPass n R) (hR' : QuietPass n R') (h : (4 * R) % 3 ^ n = (4 * R') % 3 ^ n) :
    R = R' := by
  have hc := op114_sz2_cancel_four n R R' h
  rw [Nat.mod_eq_of_lt hR.lt, Nat.mod_eq_of_lt hR'.lt] at hc
  exact hc

/-- LABEL: NEW (the chart in the form "quiet words of length `n + 1` that are `≡ 0 mod 4`").  The quiet words of
length `n + 1` divisible by four are exactly the sheets `4 * R` of the pass words `R` at length `n + 1` whose
sheet has at most `n + 1` rows — a bijection, since `R` is recovered as the quarter. -/
-- LABEL: NEW (the chart in the form "quiet words of length n + 1 that are = 0 mod 4")
theorem op114_sz2_chart_mod_four (n : Nat) :
    (∀ Y, Y < 3 ^ (n + 1) → sz2QuietBelow Y (n + 1) → Y % 4 = 0 → ∃ R, QuietPass (n + 1) R ∧ 4 * R = Y) ∧
    (∀ R, QuietPass (n + 1) R → 4 * R < 3 ^ (n + 1) → sz2QuietBelow (4 * R) (n + 1) ∧ (4 * R) % 4 = 0) := by
  constructor
  · intro Y hY hQ hY4
    obtain ⟨R, hRY⟩ : ∃ R, 4 * R = Y := ⟨Y / 4, by omega⟩
    have hRlt : R < 3 ^ (n + 1) := by
      rw [← hRY] at hY
      omega
    refine ⟨R, ⟨hRlt, fun q hq => ?_⟩, hRY⟩
    have hs : sz2QuietBelow (4 * R) (n + 1) ↔ sz2QuietBelow Y (n + 1) := by rw [hRY]
    have hq' : sz2QuietBelow (4 * R) (n + 1) := hs.mpr hQ
    exact hq' q hq
  · intro R hR h4
    refine ⟨?_, ?_⟩
    · exact hR.sheet
    · omega

/-! ## 8. THE POWERS ON THE PASS -/

/-- LABEL: NEW (definitional, Nat.pow_succ).  `4 ^ K = 4 * 4 ^ (K - 1)` for `K ≥ 1`: a power is the sheet of
its predecessor power. -/
-- LABEL: NEW (definitional, Nat.pow_succ)
theorem op114_sz2_power_split (K : Nat) (hK : 1 ≤ K) : 4 * 4 ^ (K - 1) = 4 ^ K := by
  obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  subst hm
  rw [Nat.succ_sub_one, Nat.pow_succ]
  omega

/-- LABEL: NEW (op114_sz2_power_split + the pass object).  **A QUIET POWER IS THE SHEET OF ITS PREDECESSOR.**
For `K ≥ 1` and every length `n` covering the predecessor: the word `4 ^ (K - 1)` is on the quiet pass at length
`n` iff rows `0..n-1` of `4 ^ K` are quiet. -/
-- LABEL: NEW (op114_sz2_power_split + the pass object)
theorem op114_sz2_power_pass (K n : Nat) (hK : 1 ≤ K) (hlt : 4 ^ (K - 1) < 3 ^ n) :
    QuietPass n (4 ^ (K - 1)) ↔ (∀ p, p < n → digit3 (4 ^ K) p ≠ 2) := by
  rw [← op114_sz2_power_split K hK]
  exact ⟨fun h => h.sheet, fun h => ⟨hlt, h⟩⟩

/-- LABEL: NEW (the untruncated cell face; my22_event4_eq_classify + the classifier table).  Every physical ×4
cell of `R` is NEITHER iff the word and its sheet are both quiet everywhere. -/
-- LABEL: NEW (the untruncated cell face; my22_event4_eq_classify + the classifier table)
theorem op114_sz2_cells_all (R : Nat) :
    (∀ p, pbRowEvent R p = GSTOmegaEvent.neither) ↔ (op114_my34_quiet R ∧ op114_my34_quiet (4 * R)) := by
  have hcl (p : Nat) := (op114_sz2_classify_iff (digit3 R p) (digit3 (4 * R) p)).1
  constructor
  · intro h
    have he (p : Nat) : my22Classify (digit3 R p) (digit3 (4 * R) p) = GSTOmegaEvent.neither := by
      rw [← op114_sz2_row_event]
      exact h p
    exact ⟨fun q => by
        rw [← op114_my34_digit3_eq_gstDigit R q]
        exact ((hcl q).mp (he q)).1,
      fun q => by
        rw [← op114_my34_digit3_eq_gstDigit (4 * R) q]
        exact ((hcl q).mp (he q)).2⟩
  · intro ⟨hR, hS⟩ p
    rw [op114_sz2_row_event]
    exact (hcl p).mpr ⟨by rw [op114_my34_digit3_eq_gstDigit]; exact hR p, by rw [op114_my34_digit3_eq_gstDigit]; exact hS p⟩

/-- LABEL: RESTATEMENT of op114_my34_carry4_quiet_band (L204) + op114_pf_cell_vertical (L63).  The untruncated
band face: the word is quiet everywhere iff its ×4 carry never leaves `{0, 1}`. -/
-- LABEL: RESTATEMENT of op114_my34_carry4_quiet_band (L204) + op114_pf_cell_vertical (L63)
theorem op114_sz2_band_all (R : Nat) : op114_my34_quiet R ↔ (∀ p, carry4 R p ≤ 1) := by
  constructor
  · intro hR p
    have hP : ∀ q, q ≤ p → digit3 R q ≠ 2 := by
      intro q _
      rw [op114_my34_digit3_eq_gstDigit]
      exact hR q
    exact (op114_pf_quiet_band R p hP p (Nat.le_refl p)).1
  · intro hB q hq2
    have hV := op114_pf_cell_vertical R q
    have hb := hB (q + 1)
    have hlt := op114_pf_digit3_lt_three R q
    rw [← op114_my34_digit3_eq_gstDigit R q] at hq2
    omega

/-- LABEL: RESTATEMENT of op114_my34_remainder_eq_carry4 (L794).  The untruncated backward-remainder face. -/
-- LABEL: RESTATEMENT of op114_my34_remainder_eq_carry4 (L794)
theorem op114_sz2_backward_all (R : Nat) :
    op114_my34_quiet R ↔ (∀ p, ((4 * R) / 3 ^ p) % 4 ≤ 1) := by
  rw [op114_sz2_band_all R]
  constructor
  · intro h p
    have hrc := op114_my34_remainder_eq_carry4 R p
    rw [hrc]
    exact h p
  · intro h p
    have hrc := op114_my34_remainder_eq_carry4 R p
    rw [← hrc]
    exact h p

/-- **WHAT THE UNIFIED FACE SAYS ABOUT A QUIET POWER.**  Let `K ≥ 1` and let `4 ^ K` be quiet.  Then `4 ^ K` is
the sheet of the word `R = 4 ^ (K - 1)`, which is on the quiet pass at every covering length; and the following
are equivalent: the predecessor power is quiet; the digit word of `4 ^ K` has even runs (at every covering
length — bridge B); every ×4 cell of the predecessor is NEITHER; the ×4 carry of the predecessor stays in the
band; the backward remainder of `4 ^ K` is a band carry.  If the predecessor is quiet, its word has no factor
`11`.  (For `K = 4` the predecessor `64 = 2101_3` is not quiet and the word `100111_3` of `4 ^ 4` has odd
runs: both branches occur among the powers.) -/
-- LABEL: NEW (op114_sz2_even_runs_iff + op114_sz2_cells_all + op114_sz2_band_all + op114_my34_quiet_four_mul_iff,
--   all at R := 4 ^ (K - 1) through op114_sz2_power_split)
-- LABEL: NEW (op114_sz2_even_runs_iff + op114_sz2_cells_all + op114_sz2_band_all + op114_my34_quiet_four_mul_iff)
theorem op114_sz2_quiet_power_faces (K : Nat) (hK : 1 ≤ K) (hQ : op114_my34_quiet (4 ^ K)) :
    (op114_my34_quiet (4 ^ (K - 1)) ↔ ∀ N, 4 ^ K < 3 ^ N → EvenRuns (op114_my34_word (4 ^ K) N)) ∧
    (op114_my34_quiet (4 ^ (K - 1)) ↔ ∀ p, pbRowEvent (4 ^ (K - 1)) p = GSTOmegaEvent.neither) ∧
    (op114_my34_quiet (4 ^ (K - 1)) ↔ ∀ p, carry4 (4 ^ (K - 1)) p ≤ 1) ∧
    (op114_my34_quiet (4 ^ (K - 1)) ↔ ∀ p, ((4 ^ K) / 3 ^ p) % 4 ≤ 1) ∧
    (op114_my34_quiet (4 ^ (K - 1)) → op114_my34_no11 (4 ^ (K - 1))) := by
  have hsplit := op114_sz2_power_split K hK
  have hQ4 : op114_my34_quiet (4 * 4 ^ (K - 1)) := by rw [hsplit]; exact hQ
  have hR : op114_my34_quiet (4 ^ (K - 1)) ↔ op114_my34_no11 (4 ^ (K - 1)) ∧ op114_my34_quiet (4 ^ (K - 1)) :=
    ⟨fun h => ⟨(op114_my34_quiet_four_mul_iff _ h).mp hQ4, h⟩, fun ⟨_, h⟩ => h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hsplit]
    constructor
    · intro h N hN
      exact (op114_sz2_even_runs_iff (4 ^ (K - 1)) N hN).mpr ⟨hQ4, h⟩
    · intro h
      have hN := op114_my34_lt_three_pow_succ (4 * 4 ^ (K - 1))
      exact ((op114_sz2_even_runs_iff (4 ^ (K - 1)) (4 * 4 ^ (K - 1) + 1) hN).mp (h _ hN)).2
  · have hA : op114_my34_quiet (4 ^ (K - 1)) ↔
        (op114_my34_quiet (4 ^ (K - 1)) ∧ op114_my34_quiet (4 * 4 ^ (K - 1))) :=
      ⟨fun h => ⟨h, hQ4⟩, fun ⟨h, _⟩ => h⟩
    exact hA.trans (op114_sz2_cells_all (4 ^ (K - 1))).symm
  · exact op114_sz2_band_all (4 ^ (K - 1))
  · rw [← hsplit]
    exact op114_sz2_backward_all (4 ^ (K - 1))
  · exact fun h => (hR.mp h).1

/-! ## 9. The Worldtrace tail: the correct recurrence and the closed form -/

/-- LABEL: NEW (op114_s5_wtTail_eq at `m` and `m + 1`, cancelling 63).  **THE TAIL RECURRENCE.**  The Worldtrace
tail `H_m = (64 ^ m - 1) / 63` is the base-64 repunit: `H_(m+1) = 64 * H_m + 1` — NOT `64 * H_m + 28`.  The
Π map `Y_(m+1) = 64 * Y_m + 28` of HH:42 is the same recurrence for `Y_m = 28 * H_m` (§10). -/
-- LABEL: NEW (op114_s5_wtTail_eq at m and m + 1, cancelling 63)
theorem op114_sz2_tail_rec (m : Nat) : op114_s5_wtTail (m + 1) = 64 * op114_s5_wtTail m + 1 := by
  have h0 := op114_s5_wtTail_eq (m + 1)
  have h1 := op114_s5_wtTail_eq m
  have hpow : 64 ^ (m + 1) = 64 * 64 ^ m := by rw [Nat.pow_succ]; omega
  rw [hpow, h1] at h0
  have h2 : 63 * op114_s5_wtTail (m + 1) = 63 * (64 * op114_s5_wtTail m + 1) := by omega
  exact Nat.mul_left_cancel (show 0 < 63 by decide) h2

/-- LABEL: NEW (op114_s5_wtTail_eq + my49_geom, cancelling 63).  **THE CLOSED FORM.**  `H_m` is the geometric sum
`gp 64 m = Σ_{i < m} 64 ^ i` (MY49's `gp`), i.e. the base-64 repunit. -/
-- LABEL: NEW (op114_s5_wtTail_eq + my49_geom, cancelling 63)
theorem op114_sz2_tail_closed_form (m : Nat) : op114_s5_wtTail m = gp 64 m := by
  cases m with
  | zero => rfl
  | succ m =>
      have h1 := op114_s5_wtTail_eq (m + 1)
      have h2 := my49_geom 64 (by decide) m
      have h63 : 64 - 1 = 63 := rfl
      rw [h63] at h2
      have h3 : 63 * op114_s5_wtTail (m + 1) = 63 * gp 64 (m + 1) := by omega
      exact Nat.mul_left_cancel (show 0 < 63 by decide) h3

/-- LABEL: RESTATEMENT of op114_my34_pi_map (L1022), re-derived from the tail recurrence.  The Π map of HH:42
holds for `Y_m = 28 * H_m`: `Y_(m+1) = 64 * Y_m + 28`. -/
-- LABEL: RESTATEMENT of op114_my34_pi_map (L1022), re-derived from the tail recurrence
theorem op114_sz2_Y_rec (m : Nat) : op114_my34_Y (m + 1) = 64 * op114_my34_Y m + 28 := by
  have h := op114_sz2_tail_rec m
  unfold op114_my34_Y
  rw [h]
  omega

/-- LABEL: RESTATEMENT of op114_my34_genuine_eq_power (L1004).  `9 * Y_m + 4 = 4 * 64 ^ m`, i.e.
`28 * H_m = 4 * (64 ^ m - 1) / 9`. -/
-- LABEL: RESTATEMENT of op114_my34_genuine_eq_power (L1004)
theorem op114_sz2_Y_quarter (m : Nat) : 9 * op114_my34_Y m + 4 = 4 * 64 ^ m := op114_my34_genuine_eq_power m

/-! ## 10. The sheet-zero piece -/

/-- LABEL: RESTATEMENT of op114_my10_sheet_zero_quiet_iff (L446).  **THE SHEET-ZERO PIECE, EXACTLY.**  The
sheet-zero piece — every `4 ^ (3m + 1)` with `m ≥ 2` has a digit two — is equivalent to: every `28 * H_m` with
`m ≥ 2` has a digit two.  This is a restatement, not a separation. -/
-- LABEL: RESTATEMENT of op114_my10_sheet_zero_quiet_iff (L446)
theorem op114_sz2_sheet_zero_piece :
    (∀ m, 2 ≤ m → ∃ q, digit3 (4 ^ (1 + 3 * m)) q = 2) ↔ (∀ m, 2 ≤ m → ∃ q, digit3 (op114_my34_Y m) q = 2) := by
  constructor
  · intro h m hm
    by_cases hq : ∃ q, digit3 (op114_my34_Y m) q = 2
    · exact hq
    · exfalso
      obtain ⟨q, hq2⟩ := h m hm
      have hY : ∀ q, digit3 (28 * op114_s5_wtTail m) q ≠ 2 := fun q hq' => absurd ⟨q, hq'⟩ hq
      have hquiet : ∀ q, digit3 (4 ^ (1 + 3 * m)) q ≠ 2 := (op114_my10_sheet_zero_quiet_iff m).mpr hY
      exact hquiet q hq2
  · intro h m hm
    by_cases hq : ∃ q, digit3 (4 ^ (1 + 3 * m)) q = 2
    · exact hq
    · exfalso
      obtain ⟨q, hq2⟩ := h m hm
      have hquiet : ∀ q, digit3 (4 ^ (1 + 3 * m)) q ≠ 2 := fun q hq' => absurd ⟨q, hq'⟩ hq
      have hY : ∀ q, digit3 (28 * op114_s5_wtTail m) q ≠ 2 := (op114_my10_sheet_zero_quiet_iff m).mp hquiet
      exact hY q hq2

/-! ## 11. The sheet-zero family `Y_m = 28 * H_m`: the odometer law and the survivor count -/

/-- LABEL: NEW (definitional, core multiplication lemmas).  The arithmetic bridge between `63 * (28 * H)` and the
scaled LTE identity: `28 * 9 = 63 * 4`. -/
-- LABEL: NEW (definitional, core multiplication lemmas)
theorem sz2_arith (a x : Nat) : 28 * (9 * a * x) = 63 * (a * (4 * x)) := by
  have hax : a * (4 * x) = 4 * (a * x) := by
    calc a * (4 * x) = a * 4 * x := (Nat.mul_assoc a 4 x).symm
      _ = 4 * a * x := by rw [Nat.mul_comm a 4]
      _ = 4 * (a * x) := Nat.mul_assoc 4 a x
  calc 28 * (9 * a * x) = 28 * (9 * (a * x)) := by rw [Nat.mul_assoc 9 a x]
    _ = 28 * 9 * (a * x) := (Nat.mul_assoc 28 9 (a * x)).symm
    _ = 63 * 4 * (a * x) := by rfl
    _ = 63 * (4 * (a * x)) := Nat.mul_assoc 63 4 (a * x)
    _ = 63 * (a * (4 * x)) := by rw [hax]

/-- LABEL: RESTATEMENT of my49_geom_apply (L900) at `j = r + 1` (definitional: `64 = 4 ^ 3`).  The scaled LTE
identity for the base `64`: for `t ≥ 1`,
`64 ^ (t * 3 ^ r) - 1 = 3 ^ (r + 2) * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)`. -/
-- LABEL: RESTATEMENT of my49_geom_apply (L900) at j := r + 1
theorem op114_sz2_geom_apply (r t : Nat) (ht : 1 ≤ t) :
    64 ^ (t * 3 ^ r) = 1 + 3 ^ (r + 2) * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t) := by
  have h := my49_geom_apply (r + 1) t ht
  have h2 : 3 * (t * 3 ^ r) = 3 ^ (r + 1) * t := by
    calc 3 * (t * 3 ^ r) = 3 * (3 ^ r * t) := by rw [Nat.mul_comm t (3 ^ r)]
      _ = 3 * 3 ^ r * t := (Nat.mul_assoc 3 (3 ^ r) t).symm
      _ = 3 ^ r * 3 * t := by rw [Nat.mul_comm 3 (3 ^ r)]
      _ = 3 ^ (r + 1) * t := by rw [Nat.pow_succ]
  have hpow : 64 ^ (t * 3 ^ r) = 4 ^ (3 ^ (r + 1) * t) := by
    have h1 : 64 ^ (t * 3 ^ r) = (4 ^ 3) ^ (t * 3 ^ r) := rfl
    rw [h1, (Nat.pow_mul 4 3 (t * 3 ^ r)).symm, h2]
  have hr : r + 1 + 1 = r + 2 := by omega
  rw [hr] at h
  have hge : 1 ≤ 4 ^ (3 ^ (r + 1) * t) := Nat.one_le_pow _ _ (by decide)
  rw [hpow]
  omega

/-- LABEL: NEW (op114_s5_wtTail_eq + op114_sz2_geom_apply + sz2_arith, cancelling 63).  **The lift of the family
is a power of three times a unit.**  For `t ≥ 1`: `Y_(t * 3 ^ r) = 3 ^ r * c_t` with
`c_t = 4 * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)`. -/
-- LABEL: NEW (op114_s5_wtTail_eq + op114_sz2_geom_apply + sz2_arith, cancelling 63)
theorem op114_sz2_Y_pow_three (r t : Nat) (ht : 1 ≤ t) :
    op114_my34_Y (t * 3 ^ r) = 3 ^ r * (4 * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)) := by
  have h1 := op114_s5_wtTail_eq (t * 3 ^ r)
  have h2 := op114_sz2_geom_apply r t ht
  have hp : 3 ^ (r + 2) = 9 * 3 ^ r := by
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  rw [hp] at h2
  have h5 : 63 * op114_s5_wtTail (t * 3 ^ r) =
      9 * 3 ^ r * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t) := by omega
  have key := sz2_arith (3 ^ r) (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)
  have h6 : 63 * (28 * op114_s5_wtTail (t * 3 ^ r)) =
      63 * (3 ^ r * (4 * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t))) := by
    calc 63 * (28 * op114_s5_wtTail (t * 3 ^ r)) = 28 * (63 * op114_s5_wtTail (t * 3 ^ r)) := by omega
      _ = 28 * (9 * 3 ^ r * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)) := by rw [h5]
      _ = 63 * (3 ^ r * (4 * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t))) := key
  exact Nat.mul_left_cancel (show 0 < 63 by decide) h6

/-- LABEL: RESTATEMENT of op114_my34_pi_map (L1022), by induction on `a`.  The family is a geometric progression:
`Y_(a + b) = 64 ^ a * Y_b + Y_a`. -/
-- LABEL: RESTATEMENT of op114_my34_pi_map (L1022), by induction on a
theorem op114_sz2_Y_add : ∀ a b, op114_my34_Y (a + b) = 64 ^ a * op114_my34_Y b + op114_my34_Y a := by
  intro a
  induction a with
  | zero =>
      intro b
      have h0 : op114_my34_Y 0 = 0 := rfl
      rw [Nat.pow_zero, Nat.zero_add, h0, Nat.one_mul, Nat.add_zero]
  | succ a ih =>
      intro b
      have h1 := op114_my34_pi_map (a + b)
      have h2 := op114_my34_pi_map a
      have ihb := ih b
      have hpow : 64 ^ (a + 1) = 64 * 64 ^ a := by
        rw [Nat.pow_succ]
        omega
      have hcomm : a + 1 + b = a + b + 1 := by omega
      have hassoc : 64 * (64 ^ a * op114_my34_Y b) = 64 * 64 ^ a * op114_my34_Y b :=
        (Nat.mul_assoc 64 (64 ^ a) (op114_my34_Y b)).symm
      rw [hpow, hcomm, h1, ihb, h2]
      omega

/-- LABEL: NEW (my49_A_mod + my49_lteq_identity + my49_gp_mod).  The unit of the lift is `t` modulo three:
`c_t ≡ t [MOD 3]`. -/
-- LABEL: NEW (my49_A_mod + my49_lteq_identity + my49_gp_mod)
theorem op114_sz2_coeff_mod (r t : Nat) : (4 * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)) % 3 = t % 3 := by
  have hA : 4 ^ (3 ^ (r + 1)) % 3 = 1 := by
    rw [(my49_lteq_identity (r + 1)).1]
    exact my49_A_mod (r + 1)
  have hlt : lteq (r + 1) % 3 = 1 := (my49_lteq_identity (r + 1)).2
  have hgp := my49_gp_mod (4 ^ (3 ^ (r + 1))) t hA
  calc (4 * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)) % 3
      = (4 % 3 * ((lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t) % 3)) % 3 := Nat.mul_mod _ _ _
    _ = (4 % 3 * ((lteq (r + 1) % 3) * (gp (4 ^ (3 ^ (r + 1))) t % 3) % 3)) % 3 :=
      by rw [Nat.mul_mod (lteq (r + 1)) (gp (4 ^ (3 ^ (r + 1))) t) 3]
    _ = t % 3 := by rw [hlt, hgp]; omega

/-- **THE ODOMETER LAW OF THE SHEET-ZERO FAMILY.**  For all `r`, `t`, `m`:
`Y_(m + t * 3 ^ r) ≡ Y_m + t * 3 ^ r [MOD 3 ^ (r + 1)]`.  Lifting the index by `t * 3 ^ r` leaves rows `0..r-1`
unchanged and advances row `r` by exactly `t`.  This is the odometer law of the quiet tree, read on the
indices `m` of the sheet-zero powers `4 ^ (3m + 1)`. -/
-- LABEL: NEW (op114_sz2_Y_pow_three + op114_sz2_Y_add + op114_sz2_coeff_mod)
theorem op114_sz2_odometer (r t m : Nat) :
    op114_my34_Y (m + t * 3 ^ r) % 3 ^ (r + 1) = (op114_my34_Y m + t * 3 ^ r) % 3 ^ (r + 1) := by
  by_cases ht : 1 ≤ t
  · have hY := op114_sz2_Y_pow_three r t ht
    have hadd := op114_sz2_Y_add m (t * 3 ^ r)
    rw [hY] at hadd
    generalize hc : (4 * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)) = c at hadd
    have hA : (64 ^ m * c) % 3 = t % 3 := by
      rw [← hc]
      calc (64 ^ m * (4 * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t))) % 3 =
          (64 ^ m % 3 * ((4 * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)) % 3)) % 3 := Nat.mul_mod _ _ _
        _ = t % 3 := by
            rw [op114_sz2_coeff_mod r t, Nat.pow_mod]
            have h1 : (64 % 3) ^ m = 1 := by
              rw [show (64 : Nat) % 3 = 1 from rfl, Nat.one_pow]
            rw [h1]
            omega
    have hcomm : 64 ^ m * (3 ^ r * c) = 3 ^ r * (64 ^ m * c) := by
      calc 64 ^ m * (3 ^ r * c) = 64 ^ m * (c * 3 ^ r) := by rw [Nat.mul_comm (3 ^ r) c]
        _ = (64 ^ m * c) * 3 ^ r := (Nat.mul_assoc (64 ^ m) c (3 ^ r)).symm
        _ = 3 ^ r * (64 ^ m * c) := Nat.mul_comm _ _
    have hkey : (64 ^ m * (3 ^ r * c)) % 3 ^ (r + 1) = (t * 3 ^ r) % 3 ^ (r + 1) := by
      have hp : 3 ^ (r + 1) = 3 ^ r * 3 := Nat.pow_succ 3 r
      rw [hp, hcomm, Nat.mul_mod_mul_left, hA, Nat.mul_comm t (3 ^ r), Nat.mul_mod_mul_left]
    calc op114_my34_Y (m + t * 3 ^ r) % 3 ^ (r + 1) =
        (64 ^ m * (3 ^ r * c) + op114_my34_Y m) % 3 ^ (r + 1) := by rw [hadd]
      _ = ((64 ^ m * (3 ^ r * c)) % 3 ^ (r + 1) + op114_my34_Y m % 3 ^ (r + 1)) % 3 ^ (r + 1) :=
        Nat.add_mod _ _ _
      _ = ((t * 3 ^ r) % 3 ^ (r + 1) + op114_my34_Y m % 3 ^ (r + 1)) % 3 ^ (r + 1) := by rw [hkey]
      _ = (op114_my34_Y m + t * 3 ^ r) % 3 ^ (r + 1) := by
          rw [Nat.add_comm (op114_my34_Y m) (t * 3 ^ r), ← Nat.add_mod]
  · have h0 : t = 0 := by omega
    rw [h0, Nat.zero_mul]
    simp only [Nat.add_zero]

/-- LABEL: NEW (definitional, my49_digit3_congr).  Adding `c` at row `r` leaves rows `0..r-1` unchanged. -/
-- LABEL: NEW (definitional, my49_digit3_congr)
theorem sz2_digit_add_pow_lt (x c r q : Nat) (hq : q < r) : digit3 (x + c * 3 ^ r) q = digit3 x q := by
  have hcongr : (x + c * 3 ^ r) % 3 ^ r = x % 3 ^ r := Nat.add_mul_mod_self_right _ _ _
  exact my49_digit3_congr _ _ r q hcongr hq

/-- LABEL: NEW (op114_sz2_odometer + my49_digit3_congr + sz2_digit_add_pow + sz2_digit_add_pow_lt).  The odometer
law on the digits: for every `t`, the lift `Y_(m + t * 3 ^ r)` agrees with `Y_m` on rows `0..r-1` and its row `r`
is the row `r` of `Y_m` advanced by `t`. -/
-- LABEL: NEW (op114_sz2_odometer + my49_digit3_congr + sz2_digit_add_pow + sz2_digit_add_pow_lt)
theorem op114_sz2_lift_digits_family (r t m : Nat) :
    (∀ q, q < r → digit3 (op114_my34_Y (m + t * 3 ^ r)) q = digit3 (op114_my34_Y m) q) ∧
      digit3 (op114_my34_Y (m + t * 3 ^ r)) r = (digit3 (op114_my34_Y m) r + t) % 3 := by
  have h := op114_sz2_odometer r t m
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [my49_digit3_congr (op114_my34_Y (m + t * 3 ^ r)) (op114_my34_Y m + t * 3 ^ r) (r + 1) q h (by omega)]
    exact sz2_digit_add_pow_lt (op114_my34_Y m) t r q hq
  · rw [my49_digit3_congr (op114_my34_Y (m + t * 3 ^ r)) (op114_my34_Y m + t * 3 ^ r) (r + 1) r h (by omega)]
    exact sz2_digit_add_pow (op114_my34_Y m) t r

/-- LABEL: NEW (definitional).  Two numbers with the same digits below `r` have the same Boolean quietness. -/
-- LABEL: NEW (definitional)
theorem sz2_quiet_congr (x y : Nat) : ∀ r, (∀ q, q < r → digit3 x q = digit3 y q) → sz2Quiet x r = sz2Quiet y r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
      intro h
      rw [sz2Quiet, sz2Quiet, ih (fun q hq => h q (Nat.lt_succ_of_lt hq)), h r (Nat.lt_succ_self r)]

/-- **THE GEOMETRIC-DISTRIBUTION LAW (exact form).**  The number of indices `m < 3 ^ r` whose sheet-zero word
`Y_m = 28 * H_m` is quiet on rows `0..r-1` (whose first digit-two row is `≥ r`) is exactly `2 ^ r`: these are
the survivor classes of the quiet tree modulo `3 ^ r`.  Density `(2 / 3) ^ r`: each surviving class has exactly
two surviving lifts among its three lifts modulo `3 ^ (r + 1)`. -/
-- LABEL: NEW (op114_sz2_lift_digits_family + the odometer count sz2_count_exchange)
theorem op114_sz2_survivor_count : ∀ r, sz2Count (fun m => sz2Quiet (op114_my34_Y m) r) (3 ^ r) = 2 ^ r := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
      have hg : ∀ m, digit3 (op114_my34_Y m) r < 3 := fun m => op114_pf_digit3_lt_three (op114_my34_Y m) r
      have hex := sz2_count_exchange (fun m => sz2Quiet (op114_my34_Y m) r) (fun m => digit3 (op114_my34_Y m) r) hg (3 ^ r)
      have hb (t : Nat) : sz2Count (fun m => sz2Quiet (op114_my34_Y (m + t * 3 ^ r)) (r + 1)) (3 ^ r) =
          sz2Count (fun m => sz2Quiet (op114_my34_Y m) r && ((digit3 (op114_my34_Y m) r + t) % 3 != 2)) (3 ^ r) := by
        apply sz2_count_congr
        intro m _
        apply sz2_bool_eq_of_iff
        have hd := op114_sz2_lift_digits_family r t m
        rw [sz2Quiet, hd.2]
        simp only [Bool.and_eq_true, bne_iff_ne, sz2_quiet_iff]
        constructor
        · rintro ⟨hC, hB⟩
          exact ⟨fun q hq => by
            rw [← hd.1 q hq]
            exact hB q hq, hC⟩
        · rintro ⟨hA, hC⟩
          exact ⟨hC, fun q hq => by
            rw [hd.1 q hq]
            exact hA q hq⟩
      have hsplit : 3 ^ (r + 1) = 3 ^ r + (3 ^ r + 3 ^ r) := by
        rw [Nat.pow_succ]
        omega
      rw [hsplit, sz2_count_three_blocks, hb 0, hb 1, hb 2, hex, ih, Nat.pow_succ]
      omega

/-- LABEL: NEW (definitional).  A periodic test counted over whole periods. -/
-- LABEL: NEW (definitional)
theorem sz2_count_mul (f : Nat → Bool) (k : Nat) (hper : ∀ m t, f (m + t * k) = f m) :
    ∀ a, sz2Count f (a * k) = a * sz2Count f k := by
  intro a
  induction a with
  | zero =>
      rw [Nat.zero_mul, Nat.zero_mul]
      rfl
  | succ a ih =>
      have h1 : (a + 1) * k = a * k + k := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1, sz2_count_add f (a * k) k, ih]
      have h2 : sz2Count (fun r => f (a * k + r)) k = sz2Count f k := by
        apply sz2_count_congr
        intro m _
        have hcomm : a * k + m = m + a * k := by omega
        rw [hcomm, hper m a]
      rw [h2, Nat.add_mul, Nat.one_mul]

/-- LABEL: NEW (op114_sz2_odometer + sz2_count_mul + op114_sz2_survivor_count).  **The law for every bound.**
For every `M` and `r`: the number of `m < M` with `Y_m` quiet below row `r` is
`(M / 3 ^ r) * 2 ^ r + #{m < M % 3 ^ r : ...}` — the count is periodic with period `3 ^ r` and density `2 ^ r / 3 ^ r`. -/
-- LABEL: NEW (op114_sz2_odometer + sz2_count_mul + op114_sz2_survivor_count)
theorem op114_sz2_survivor_periodic (M r : Nat) :
    sz2Count (fun m => sz2Quiet (op114_my34_Y m) r) M =
      (M / 3 ^ r) * 2 ^ r + sz2Count (fun m => sz2Quiet (op114_my34_Y m) r) (M % 3 ^ r) := by
  have hper : ∀ m t, sz2Quiet (op114_my34_Y (m + t * 3 ^ r)) r = sz2Quiet (op114_my34_Y m) r := by
    intro m t
    exact sz2_quiet_congr _ _ r (op114_sz2_lift_digits_family r t m).1
  have hmul := sz2_count_mul (fun m => sz2Quiet (op114_my34_Y m) r) (3 ^ r) hper (M / 3 ^ r)
  have hdm := Nat.div_add_mod M (3 ^ r)
  have hcomm : 3 ^ r * (M / 3 ^ r) = (M / 3 ^ r) * 3 ^ r := Nat.mul_comm _ _
  have hsplit := sz2_count_add (fun m => sz2Quiet (op114_my34_Y m) r) (3 ^ r * (M / 3 ^ r)) (M % 3 ^ r)
  have hrest : sz2Count (fun m => sz2Quiet (op114_my34_Y m) r) (3 ^ r * (M / 3 ^ r) + M % 3 ^ r) =
      sz2Count (fun m => sz2Quiet (op114_my34_Y m) r) M := by rw [hdm]
  rw [← hrest, hsplit, hcomm, hmul, op114_sz2_survivor_count r]
  have hlast : sz2Count (fun r' => sz2Quiet (op114_my34_Y r') r) (M % 3 ^ r) =
      sz2Count (fun r' => sz2Quiet (op114_my34_Y ((M / 3 ^ r) * 3 ^ r + r')) r) (M % 3 ^ r) := by
    apply sz2_count_congr
    intro m _
    have hcomm2 : (M / 3 ^ r) * 3 ^ r + m = m + (M / 3 ^ r) * 3 ^ r := by omega
    rw [hcomm2, hper m (M / 3 ^ r)]
  rw [← hlast]

/-! ## 12. Reading the law on the sheet-zero powers -/

/-- LABEL: RESTATEMENT of op114_my10_sheet_zero_rows (L424).  The Boolean form of the sheet-zero rows: the word
`4 ^ (1 + 3m)` is quiet below row `r + 2` iff `Y_m` is quiet below row `r`. -/
-- LABEL: RESTATEMENT of op114_my10_sheet_zero_rows (L424)
theorem op114_sz2_sheet_zero_quiet (m : Nat) : ∀ r,
    sz2Quiet (4 ^ (1 + 3 * m)) (r + 2) = sz2Quiet (op114_my34_Y m) r := by
  have hrows := op114_my10_sheet_zero_rows m
  intro r
  apply sz2_bool_eq_of_iff
  rw [sz2_quiet_iff, sz2_quiet_iff]
  constructor
  · intro h q hq
    have hq' : digit3 (4 ^ (1 + 3 * m)) (q + 2) ≠ 2 := h (q + 2) (by omega)
    rw [hrows.2.2 q] at hq'
    exact hq'
  · intro h p hp
    by_cases hp2 : p < 2
    · have hpc : p = 0 ∨ p = 1 := by omega
      rcases hpc with rfl | rfl
      · rw [hrows.1]; decide
      · rw [hrows.2.1]; decide
    · obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      subst hq
      rw [hrows.2.2 q]
      exact h q (by omega)

/-- **THE QUIET TREE ON THE SHEET-ZERO CHART.**  The number of indices `m < 3 ^ r` for which the power
`4 ^ (3m + 1)` is quiet below column `r + 2` is exactly `2 ^ r` — the survivor classes modulo `3 ^ r` of the
quiet tree, restricted to the exponents `K ≡ 1 [MOD 3]`. -/
-- LABEL: NEW (op114_sz2_sheet_zero_quiet + op114_sz2_survivor_count)
theorem op114_sz2_survivor_power : ∀ r,
    sz2Count (fun m => sz2Quiet (4 ^ (1 + 3 * m)) (r + 2)) (3 ^ r) = 2 ^ r := by
  intro r
  rw [← op114_sz2_survivor_count r]
  apply sz2_count_congr
  intro m _
  exact op114_sz2_sheet_zero_quiet m r

#print axioms sz2_quiet_iff
#print axioms sz2_count_add
#print axioms sz2_count_congr
#print axioms sz2_count_succ
#print axioms sz2_count_exchange
#print axioms sz2_digit_add_pow
#print axioms op114_sz2_pass_tiling
#print axioms op114_sz2_classify_iff
#print axioms op114_sz2_row_event
#print axioms op114_sz2_pass_cells
#print axioms op114_sz2_power_tiling
#print axioms op114_sz2_quiet_band_iff
#print axioms op114_sz2_quiet_backward_iff
#print axioms op114_sz2_quiet_carry_is_prev_iff
#print axioms op114_sz2_two_sided_no11
#print axioms op114_sz2_two_sided_cells
#print axioms op114_sz2_even_runs_iff
#print axioms op114_sz2_two_sided_full
#print axioms op114_sz2_faces_coincide
#print axioms op114_sz2_lift_digits
#print axioms op114_sz2_lift_iff
#print axioms sz2_two_lifts
#print axioms sz2_bool_eq_of_iff
#print axioms sz2_count_three_blocks
#print axioms sz2_quiet_pass_iff
#print axioms op114_sz2_count_pass
#print axioms op114_sz2_count_quiet_pass
#print axioms op114_sz2_chart_image
#print axioms op114_sz2_cancel_four
#print axioms op114_sz2_chart
#print axioms op114_sz2_chart_injective
#print axioms op114_sz2_chart_mod_four
#print axioms op114_sz2_power_split
#print axioms op114_sz2_power_pass
#print axioms op114_sz2_cells_all
#print axioms op114_sz2_band_all
#print axioms op114_sz2_backward_all
#print axioms op114_sz2_quiet_power_faces
#print axioms op114_sz2_tail_rec
#print axioms op114_sz2_tail_closed_form
#print axioms op114_sz2_Y_rec
#print axioms op114_sz2_Y_quarter
#print axioms op114_sz2_sheet_zero_piece
#print axioms sz2_arith
#print axioms op114_sz2_geom_apply
#print axioms op114_sz2_Y_pow_three
#print axioms op114_sz2_Y_add
#print axioms op114_sz2_coeff_mod
#print axioms op114_sz2_odometer
#print axioms sz2_digit_add_pow_lt
#print axioms op114_sz2_lift_digits_family
#print axioms sz2_quiet_congr
#print axioms op114_sz2_survivor_count
#print axioms sz2_count_mul
#print axioms op114_sz2_survivor_periodic
#print axioms op114_sz2_sheet_zero_quiet
#print axioms op114_sz2_survivor_power
