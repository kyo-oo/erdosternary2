-- Operation 114, seat QW1 (wave 16, GST-only law builder): THE INVERSE CHART.
--
-- Repository mathematics only: ErdosTernary2.lean (the monolith) and the kernel-checked seat modules
-- S1NavigationParadox, S4OdometerCutLaw, PDDivisionDDecimationLaw (S3ResidueNavigationLaw and
-- PADivisionAForcingLaw are imported by name as instructed; no theorem of S3 or PA is used below).
-- Ingredient line numbers are listed in operation-114/reports/QW1.md and in the doc comments.
--
-- Object.  `gstNavigationConstant s b = 4^(3^s * b) / 3^(s+1)` (L5102) is the Navigation state of the origin `b`
-- at level `s`; its row `j` is `gstDigitS (gstNavigationConstant s b) j` (L8993).  The chart is `b ↦ rows of the
-- state`.  This file proves, with the repository's own laws, that the chart is INVERTIBLE:
--   * (1) INJECTIVITY: for every level `s`, the rows `0..s` of the state of `b` determine the exponent class
--     `b mod 3^(s+1)`; the explicit recovery function `op114_qw1_recover` reads the trits of `b` off the rows
--     level by level through the decimation lift rule of PD (= the exponent-trit odometer as the Navigation cut
--     law, S4 L138): at cut `k`, row `k` = `(memory + trit) % 3`, so `trit = (row + 3 - memory) % 3`.
--   * (2) LEFT-INVERSE LAW: recovering the class from the rows and rebuilding the state returns the same rows.
--   * (3) PARADOX-PAST INVERSE: for any map `Q` with the canonical origin energy (L8861), any `t ≥ 1` and any
--     depth `K`, the origin prefix `n mod 3^K` is read off the rows of the Past packet `gstParadoxPast t (Q t n) K`
--     (L8279) by the same recovery function (S1 L23: the Past is `3^(t+1)` times the K-residue of the state of the
--     prefix).
--   * (4) QUIET STATES: the survivor classes of level `s` (PD: no digit 2 up to row `s`) are in bijection with
--     the trit words recognised by the lift rule of PD (`op114_pd_decimation_levels`, PD L355).
--
-- Tactics: core Lean only (exact, rw, refine, obtain, induction, by_cases, omega, decide on closed numerals).
-- No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import S1NavigationParadox
import S3ResidueNavigationLaw
import S4OdometerCutLaw
import PDDivisionDDecimationLaw
import PADivisionAForcingLaw

/-! ## 0. Arithmetic of the exponent class (core `Nat` lemmas) -/

/-- **CLASS SPLIT.**  The class `b mod 3^(k+1)` is the class `b mod 3^k` plus the lifted trit
`(b / 3^k) % 3` times `3^k`. -/
theorem op114_qw1_class_split (b k : Nat) :
    b % 3 ^ (k + 1) = b % 3 ^ k + 3 ^ k * ((b / 3 ^ k) % 3) := by
  have h3 : 3 * ((b / 3 ^ k) / 3) = b / 3 ^ k - (b / 3 ^ k) % 3 := by
    have h := Nat.div_add_mod (b / 3 ^ k) 3
    omega
  have hp : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
  have hle : 3 ^ k * ((b / 3 ^ k) % 3) ≤ 3 ^ k * (b / 3 ^ k) :=
    Nat.mul_le_mul_left _ (Nat.mod_le _ _)
  have h1 := Nat.div_add_mod b (3 ^ k)
  have hm : b % 3 ^ k < 3 ^ k := Nat.mod_lt _ (op114_pd_pow3_pos k)
  have hb : b % 3 ^ k + 3 ^ k * ((b / 3 ^ k) % 3) + 3 ^ (k + 1) * ((b / 3 ^ k) / 3) = b := by
    rw [hp, Nat.mul_assoc (3 ^ k) 3 ((b / 3 ^ k) / 3), h3, Nat.mul_sub]
    omega
  have hlt : b % 3 ^ k + 3 ^ k * ((b / 3 ^ k) % 3) < 3 ^ (k + 1) := by
    rw [hp, Nat.mul_comm (3 ^ k) 3]
    have hle2 : 3 ^ k * ((b / 3 ^ k) % 3) ≤ 3 ^ k * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  calc b % 3 ^ (k + 1)
      = (b % 3 ^ k + 3 ^ k * ((b / 3 ^ k) % 3) + 3 ^ (k + 1) * ((b / 3 ^ k) / 3)) % 3 ^ (k + 1) :=
        (congrArg (fun c => c % 3 ^ (k + 1)) hb).symm
    _ = b % 3 ^ k + 3 ^ k * ((b / 3 ^ k) % 3) := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- The trit of level `j` of `b` is read off the residue `b mod 3^(j+1)`. -/
theorem op114_qw1_trit_of_residue (b j : Nat) : (b / 3 ^ j) % 3 = b % 3 ^ (j + 1) / 3 ^ j := by
  have hm : b % 3 ^ j < 3 ^ j := Nat.mod_lt _ (op114_pd_pow3_pos j)
  rw [op114_qw1_class_split b j, Nat.add_mul_div_left _ _ (op114_pd_pow3_pos j), Nat.div_eq_of_lt hm,
    Nat.zero_add]

/-- **TRITS ARE CLASS DATA.**  The trit `(b / 3^j) % 3` of level `j ≤ s` depends on `b` only through
`b mod 3^(s+1)`. -/
theorem op114_qw1_trit_class (b s j : Nat) (hj : j ≤ s) :
    (b % 3 ^ (s + 1) / 3 ^ j) % 3 = (b / 3 ^ j) % 3 := by
  rw [op114_qw1_trit_of_residue, op114_qw1_trit_of_residue b j,
    Nat.mod_mod_of_dvd b (Nat.pow_dvd_pow 3 (show j + 1 ≤ s + 1 by omega))]

/-- A row below `K` ignores everything above `3^K`. -/
theorem op114_qw1_digit_mod (x K j : Nat) (hj : j < K) : gstDigitS (x % 3 ^ K) j = gstDigitS x j := by
  have hb : x % 3 ^ K + 3 ^ K * (x / 3 ^ K) = x := by
    have h := Nat.div_add_mod x (3 ^ K)
    omega
  calc gstDigitS (x % 3 ^ K) j
      = gstDigitS (x % 3 ^ K + 3 ^ K * (x / 3 ^ K)) j :=
        (op114_pd_digit_add_pow (x % 3 ^ K) (x / 3 ^ K) K j hj).symm
    _ = gstDigitS x j := by rw [hb]

/-- **ROWS ARE CLASS DATA** (PD L152, the prefix law, in class form): for `j < K` the row `j` of the
state of `b` at any level is the row `j` of the state of the prefix `b mod 3^K`. -/
theorem op114_qw1_rows_class (t b j K : Nat) (hj : j < K) :
    gstDigitS (gstNavigationConstant t (b % 3 ^ K)) j = gstDigitS (gstNavigationConstant t b) j := by
  have hb : b % 3 ^ K + 3 ^ K * (b / 3 ^ K) = b := by
    have h := Nat.div_add_mod b (3 ^ K)
    omega
  calc gstDigitS (gstNavigationConstant t (b % 3 ^ K)) j
      = gstDigitS (gstNavigationConstant t (b % 3 ^ K + 3 ^ K * (b / 3 ^ K))) j :=
        (op114_pd_rows_stable t _ K _ j hj).symm
    _ = gstDigitS (gstNavigationConstant t b) j := by rw [hb]

/-! ## 1. The recovery function and the trit-read law -/

/-- **THE TRIT-READ LAW** (the decimation lift rule of PD, read backwards).  At any level `t` and any
cut `k`: row `k` of the state of `b` is `(D + τ) % 3`, where `D` is row `k` of the state of the
prefix `b mod 3^k` (the memory trit) and `τ` is the lifted trit `(b / 3^k) % 3`; hence the trit is
recovered as `(row + 3 - memory) % 3`.  Ingredient: the exponent-trit odometer as the Navigation cut
law (S4 L138; L12432 + L371 + L435 + Main.lean L86-88). -/
theorem op114_qw1_trit_read (t b k : Nat) :
    (gstDigitS (gstNavigationConstant t b) k + 3 - gstDigitS (gstNavigationConstant t (b % 3 ^ k)) k) % 3
      = (b / 3 ^ k) % 3 := by
  have hb : b % 3 ^ k + 3 ^ k * (b / 3 ^ k) = b := by
    have h := Nat.div_add_mod b (3 ^ k)
    omega
  have hcut : gstDigitS (gstNavigationConstant t b) k
      = (gstDigitS (gstNavigationConstant t (b % 3 ^ k)) k + (b / 3 ^ k) % 3) % 3 := by
    calc gstDigitS (gstNavigationConstant t b) k
        = gstDigitS (gstNavigationConstant t (b % 3 ^ k + 3 ^ k * (b / 3 ^ k))) k := by rw [hb]
      _ = (gstDigitS (gstNavigationConstant t (b % 3 ^ k)) k + (b / 3 ^ k) % 3) % 3 :=
        op114_s4_navigation_cut_law_via_odometerS t (b % 3 ^ k) k (b / 3 ^ k)
  have hD : gstDigitS (gstNavigationConstant t (b % 3 ^ k)) k < 3 := op114_pd_digit_lt _ _
  omega

/-- **THE RECOVERY FUNCTION.**  Read the trits of an exponent class off the cut digits `d` of a state
at level `t`, level by level.  `op114_qw1_recover t d k` is the class below `3^k` recovered from the
digits `d 0, …, d (k-1)`: the class recovered below `k` plus `3^k` times the trit read at cut `k`,
`(d k + 3 - memory) % 3`, where the memory trit is row `k` of the state of the class recovered so far. -/
def op114_qw1_recover (t : Nat) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    op114_qw1_recover t d k + 3 ^ k *
      ((d k + 3 - gstDigitS (gstNavigationConstant t (op114_qw1_recover t d k)) k) % 3)

/-- The recovery reads only the digits `0..k-1`. -/
theorem op114_qw1_recover_agree (t : Nat) (d d' : Nat → Nat) (k : Nat) (h : ∀ j, j < k → d j = d' j) :
    op114_qw1_recover t d k = op114_qw1_recover t d' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [op114_qw1_recover, op114_qw1_recover, ih (fun j hj => h j (by omega)), h k (by omega)]

/-- **THE CHART IS INVERTIBLE (master lemma).**  For every level `t`, every `k` and every `b`: reading
the trits off the rows `0..k-1` of the state `gstNavigationConstant t b` returns the class `b mod 3^k`. -/
theorem op114_qw1_recover_digits (t b k : Nat) :
    op114_qw1_recover t (fun j => gstDigitS (gstNavigationConstant t b) j) k = b % 3 ^ k := by
  induction k with
  | zero => rw [op114_qw1_recover, Nat.pow_zero]; exact (Nat.mod_one b).symm
  | succ k ih =>
    rw [op114_qw1_recover, ih, op114_qw1_class_split b k]
    refine congrArg (fun c => b % 3 ^ k + 3 ^ k * c) ?_
    exact op114_qw1_trit_read t b k

/-! ## 2. The inverse chart -/

/-- **(1) INJECTIVITY.**  For every level `s`: if the rows `0..s` of the Navigation states of `b` and
`b'` at level `s` coincide, then `b` and `b'` are the same exponent class modulo `3^(s+1)`. -/
theorem op114_qw1_injective (s b b' : Nat)
    (h : ∀ j, j ≤ s → gstDigitS (gstNavigationConstant s b) j = gstDigitS (gstNavigationConstant s b') j) :
    b % 3 ^ (s + 1) = b' % 3 ^ (s + 1) := by
  have hag : op114_qw1_recover s (fun j => gstDigitS (gstNavigationConstant s b) j) (s + 1)
      = op114_qw1_recover s (fun j => gstDigitS (gstNavigationConstant s b') j) (s + 1) :=
    op114_qw1_recover_agree s _ _ (s + 1) (fun j hj => h j (by omega))
  rw [op114_qw1_recover_digits s b (s + 1), op114_qw1_recover_digits s b' (s + 1)] at hag
  exact hag

/-- **(1) RECOVERY MAP.**  The exponent class of a Navigation state at level `s` is the class read off
its rows `0..s` by the recovery function at level `s`. -/
theorem op114_qw1_recovery (s b : Nat) :
    op114_qw1_recover s (fun j => gstDigitS (gstNavigationConstant s b) j) (s + 1) = b % 3 ^ (s + 1) :=
  op114_qw1_recover_digits s b (s + 1)

/-- **(1) THE MEMORY TRIT IS A LEVEL-k ROW.**  At level `s`, the memory trit used by the recovery at cut
`k ≤ s` — row `k` of the level-`s` state of the recovered prefix — is row `k` of the level-`k` state of that
prefix (PD L339: rows `≤ v` of the state at level `s ≥ v` are the rows of the level-`v` state). -/
theorem op114_qw1_memory_stabilises (s a k : Nat) (hk : k ≤ s) :
    gstDigitS (gstNavigationConstant s a) k = gstDigitS (gstNavigationConstant k a) k :=
  op114_pd_rows_stabilise_digit k s a k hk (Nat.le_refl k)

/-- **(2') TRIT FORM OF THE RECOVERY.**  At any level `t` and cut `k`: the trit produced by the
recovery function from the rows of the state of `b` is the trit `(b / 3^k) % 3` of the exponent class. -/
theorem op114_qw1_recover_trit (t b k : Nat) :
    (gstDigitS (gstNavigationConstant t b) k + 3
        - gstDigitS (gstNavigationConstant t
            (op114_qw1_recover t (fun j => gstDigitS (gstNavigationConstant t b) j) k)) k) % 3
      = (b / 3 ^ k) % 3 := by
  rw [op114_qw1_recover_digits t b k]
  exact op114_qw1_trit_read t b k

/-- **(2) LEFT-INVERSE LAW.**  Recovering the class from the rows `0..s` of the state of `b` at level
`s` and rebuilding the state at level `s` returns the same rows `0..s`. -/
theorem op114_qw1_left_inverse (s b j : Nat) (hj : j ≤ s) :
    gstDigitS (gstNavigationConstant s
        (op114_qw1_recover s (fun i => gstDigitS (gstNavigationConstant s b) i) (s + 1))) j
      = gstDigitS (gstNavigationConstant s b) j := by
  rw [op114_qw1_recover_digits s b (s + 1)]
  exact op114_qw1_rows_class s b j (s + 1) (by omega)

/-! ## 3. The Paradox-Past inverse -/

/-- A map with the canonical origin energy (L8861) IS the Navigation state at every level `t ≥ 1`:
the defining equation of `gstNavigationConstant` (PD L56). -/
theorem op114_qw1_nav_eq_canonical (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q)
    (t x : Nat) (ht : 1 ≤ t) : gstNavigationConstant t x = Q t x :=
  op114_pd_nav_of_eq t x (Q t x) (hQ t x ht)

/-- **(3) THE PARADOX-PAST INVERSE.**  For any map `Q` with the canonical origin energy, any `t ≥ 1`
and any depth `K`: the origin prefix `n mod 3^K` is the class read off the rows `0..K-1` of the Past
packet `gstParadoxPast t (Q t n) K / 3^(t+1)` by the recovery function at level `t`.  This is the
explicit recovery map of the Past.  Ingredients: S1 L23 (the Past is `3^(t+1)` times the K-residue
of the state of the prefix), PD L56, PD L152. -/
theorem op114_qw1_paradox_past_inverse (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q)
    (t n K : Nat) (ht : 1 ≤ t) :
    op114_qw1_recover t (fun j => gstDigitS (gstParadoxPast t (Q t n) K / 3 ^ (t + 1)) j) K = n % 3 ^ K := by
  have hp : gstParadoxPast t (Q t n) K / 3 ^ (t + 1)
      = gstNavigationConstant t (n % 3 ^ K) % 3 ^ K := by
    rw [op114_s1_paradox_past_is_origin_prefixS Q hQ t n K ht,
      Nat.mul_div_cancel_left _ (op114_pd_pow3_pos (t + 1)),
      op114_qw1_nav_eq_canonical Q hQ t (n % 3 ^ K) ht]
  have hrow : ∀ j, j < K → gstDigitS (gstParadoxPast t (Q t n) K / 3 ^ (t + 1)) j
      = gstDigitS (gstNavigationConstant t n) j := by
    intro j hj
    rw [hp, op114_qw1_digit_mod _ K j hj]
    exact op114_qw1_rows_class t n j K hj
  rw [op114_qw1_recover_agree t _ _ K hrow]
  exact op114_qw1_recover_digits t n K

/-- **(3') THE PAST DETERMINES THE PREFIX.**  For any map `Q` with the canonical origin energy, any
`t ≥ 1` and any depth `K`: equal Past packets mean equal origin prefixes modulo `3^K`. -/
theorem op114_qw1_paradox_past_injective (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q)
    (t n n' K : Nat) (ht : 1 ≤ t)
    (h : gstParadoxPast t (Q t n) K = gstParadoxPast t (Q t n') K) : n % 3 ^ K = n' % 3 ^ K := by
  have h1 := op114_qw1_paradox_past_inverse Q hQ t n K ht
  have h2 := op114_qw1_paradox_past_inverse Q hQ t n' K ht
  rw [h] at h1
  exact h1.symm.trans h2

/-- Row `j` of the Past packet `gstParadoxPast t T K / 3^(t+1)` is row `t + 1 + j` of the Past itself
(the packet is the state with its `t+1` low digits removed; the pattern of S4 L20). -/
theorem op114_qw1_past_packet_digit (t T K j : Nat) :
    gstDigitS (gstParadoxPast t T K / 3 ^ (t + 1)) j = gstDigitS (gstParadoxPast t T K) (t + 1 + j) := by
  unfold gstDigitS gstParadoxPast
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- **(3) Navigation-state form.**  The prefix `n mod 3^K` is read off the rows of the Past packet of
the Navigation state `gstNavigationConstant t n` itself. -/
theorem op114_qw1_paradox_past_inverse_navigation (t n K : Nat) (ht : 1 ≤ t) :
    op114_qw1_recover t (fun j => gstDigitS (gstParadoxPast t (gstNavigationConstant t n) K / 3 ^ (t + 1)) j) K
      = n % 3 ^ K :=
  op114_qw1_paradox_past_inverse gstNavigationConstant gst_navigation_constant_origin_energyS t n K ht

/-- **(3) Past-digit form.**  The recovery map reads the digits `t+1, …, t+K` of the Past packet. -/
theorem op114_qw1_paradox_past_inverse_digits (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q)
    (t n K : Nat) (ht : 1 ≤ t) :
    op114_qw1_recover t (fun j => gstDigitS (gstParadoxPast t (Q t n) K) (t + 1 + j)) K = n % 3 ^ K := by
  have h : (fun j => gstDigitS (gstParadoxPast t (Q t n) K) (t + 1 + j))
      = (fun j => gstDigitS (gstParadoxPast t (Q t n) K / 3 ^ (t + 1)) j) :=
    funext (fun j => (op114_qw1_past_packet_digit t (Q t n) K j).symm)
  rw [h]
  exact op114_qw1_paradox_past_inverse Q hQ t n K ht

/-- **(3) POWER-DIGIT FORM.**  The trits of the origin prefix `n mod 3^K` are read off the digits
`t+1, …, t+K` of the perfect power `4^(3^t · (n mod 3^K))` — the digits that S1 L13 identifies with the
Past packet through `1 + gstParadoxPast t (Q t n) K = 4^(3^t · (n mod 3^K)) mod 3^(t+1+K)` — by the
recovery function at level `t`.  Ingredient: the digit bridge S4 L20. -/
theorem op114_qw1_power_digits_inverse (t n K : Nat) :
    op114_qw1_recover t (fun j => gstDigitS (4 ^ (3 ^ t * (n % 3 ^ K))) (t + j + 1)) K = n % 3 ^ K := by
  have h := op114_qw1_recover_digits t (n % 3 ^ K) K
  rw [Nat.mod_mod] at h
  rw [op114_qw1_recover_agree t _ _ K
    (fun j hj => (op114_s4_navigation_digit_is_power_digit t (n % 3 ^ K) j).symm)]
  exact h

/-! ## 4. Quiet states: the survivors and the words recognised by the lift rule -/

/-- The trit word of the exponent class `b`: trit `i` is `(b / 3^i) % 3`. -/
def op114_qw1_trits (b : Nat) : Nat → Nat := fun i => (b / 3 ^ i) % 3

/-- The class value of a word `w` below level `k`: `Σ_{j < k} (w j % 3) · 3^j`. -/
def op114_qw1_word_val (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => op114_qw1_word_val w k + 3 ^ k * (w k % 3)

/-- **THE WORDS RECOGNISED BY THE LIFT RULE** (PD's decimation law across levels, PD L355).  Below
level `k+1` a word is recognised iff it is recognised below level `k`, its trit `w k` is a trit, and
`w k` is not the forbidden trit `(2 + 2 · D_k) % 3`, where `D_k` is row `k` of the Navigation state at
level `k` of the word's own prefix `op114_qw1_word_val w k`. -/
def op114_qw1_recognised (w : Nat → Nat) : Nat → Prop
  | 0 => True
  | k + 1 =>
    op114_qw1_recognised w k ∧ w k < 3 ∧
      w k ≠ (2 + 2 * gstDigitS (gstNavigationConstant k (op114_qw1_word_val w k)) k) % 3

/-- Decidable (Boolean) form of the lift rule. -/
def op114_qw1_recognisedB (w : Nat → Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    op114_qw1_recognisedB w k && (decide (w k < 3) &&
      decide (w k ≠ (2 + 2 * gstDigitS (gstNavigationConstant k (op114_qw1_word_val w k)) k) % 3))

theorem op114_qw1_recognisedB_iff (w : Nat → Nat) (k : Nat) :
    op114_qw1_recognisedB w k = true ↔ op114_qw1_recognised w k := by
  induction k with
  | zero => constructor <;> intro _ <;> trivial
  | succ k ih =>
    rw [op114_qw1_recognisedB, op114_qw1_recognised, Bool.and_eq_true, Bool.and_eq_true, ih,
      decide_eq_true_eq, decide_eq_true_eq]

theorem op114_qw1_word_val_lt (w : Nat → Nat) (k : Nat) : op114_qw1_word_val w k < 3 ^ k := by
  induction k with
  | zero => rw [op114_qw1_word_val, Nat.pow_zero]; decide
  | succ k ih =>
    rw [op114_qw1_word_val, Nat.pow_succ]
    have hc : w k % 3 < 3 := Nat.mod_lt _ (by decide)
    have hc2 : 3 ^ k * (w k % 3) ≤ 3 ^ k * 2 := Nat.mul_le_mul_left _ (by omega)
    omega

theorem op114_qw1_word_val_agree (w w' : Nat → Nat) (k : Nat) (h : ∀ j, j < k → w j = w' j) :
    op114_qw1_word_val w k = op114_qw1_word_val w' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [op114_qw1_word_val, op114_qw1_word_val, ih (fun j hj => h j (by omega)), h k (by omega)]

/-- A recognised word is a trit word. -/
theorem op114_qw1_recognised_lt (w : Nat → Nat) (k : Nat) (h : op114_qw1_recognised w k) :
    ∀ j, j < k → w j < 3 := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    by_cases hjk : j < k
    · exact ih h.1 j hjk
    · have hj' : j = k := by omega
      rw [hj']
      exact h.2.1

theorem op114_qw1_recognised_agree (w w' : Nat → Nat) (k : Nat) (h : ∀ j, j < k → w j = w' j) :
    op114_qw1_recognised w k ↔ op114_qw1_recognised w' k := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    have hv : op114_qw1_word_val w k = op114_qw1_word_val w' k :=
      op114_qw1_word_val_agree w w' k (fun j hj => h j (by omega))
    have hrec := ih (fun j hj => h j (by omega))
    rw [op114_qw1_recognised, op114_qw1_recognised, hv]
    constructor
    · intro hr
      exact ⟨hrec.1 hr.1, by rw [← h k (by omega)]; exact hr.2.1, by rw [← h k (by omega)]; exact hr.2.2⟩
    · intro hr
      exact ⟨hrec.2 hr.1, by rw [h k (by omega)]; exact hr.2.1, by rw [h k (by omega)]; exact hr.2.2⟩

/-- **THE WORD OF A CLASS REBUILDS THE CLASS.**  The value of the trit word of `b` below level `k`
is the class `b mod 3^k`. -/
theorem op114_qw1_word_val_trits (b k : Nat) :
    op114_qw1_word_val (op114_qw1_trits b) k = b % 3 ^ k := by
  induction k with
  | zero => rw [op114_qw1_word_val, Nat.pow_zero]; exact (Nat.mod_one b).symm
  | succ k ih =>
    show op114_qw1_word_val (op114_qw1_trits b) k + 3 ^ k * ((b / 3 ^ k) % 3 % 3) = b % 3 ^ (k + 1)
    rw [ih, Nat.mod_mod, ← op114_qw1_class_split b k]

/-- **A WORD IS READ OFF ITS VALUE.**  For `k < n`, trit `k` of the value of `w` below level `n` is
the trit `w k`. -/
theorem op114_qw1_val_trits (w : Nat → Nat) (n k : Nat) (hk : k < n) :
    (op114_qw1_word_val w n / 3 ^ k) % 3 = w k % 3 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases h : k < n
    · have hqj : 3 ^ (n - k) = 3 * 3 ^ (n - k - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      rw [op114_qw1_word_val, show 3 ^ n = 3 ^ k * 3 ^ (n - k) by rw [← Nat.pow_add]; congr 1; omega, hqj,
        Nat.mul_assoc (3 ^ k) (3 * 3 ^ (n - k - 1)) (w n % 3),
        Nat.mul_assoc 3 (3 ^ (n - k - 1)) (w n % 3),
        Nat.add_mul_div_left _ _ (op114_pd_pow3_pos k), Nat.add_mul_mod_self_left]
      exact ih k h
    · have hk' : k = n := by omega
      subst hk'
      rw [op114_qw1_word_val, Nat.add_mul_div_left _ _ (op114_pd_pow3_pos k),
        Nat.div_eq_of_lt (op114_qw1_word_val_lt w k), Nat.zero_add, Nat.mod_mod]

/-- **(4) SURVIVORS ARE EXACTLY THE RECOGNISED WORDS.**  For every level `s` and every `b`: the
Navigation state of `b` at level `s` is free of digit 2 up to row `s` (PD) iff the trit word of `b`
is recognised by the lift rule below level `s+1`. -/
theorem op114_qw1_free_iff_recognised (s b : Nat) :
    op114_pd_free s b ↔ op114_qw1_recognised (op114_qw1_trits b) (s + 1) := by
  induction s generalizing b with
  | zero =>
    have hcut : gstDigitS (gstNavigationConstant 0 b) 0 = b % 3 := by
      have h := op114_s4_navigation_cut_law_via_odometerS 0 0 0 b
      rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h
      have h0 : gstDigitS (gstNavigationConstant 0 0) 0 = 0 := by decide
      rw [h0, Nat.zero_add, Nat.mod_mod] at h
      exact h
    have h0 : gstDigitS (gstNavigationConstant 0 0) 0 = 0 := by decide
    have hw : op114_qw1_trits b 0 = b % 3 := by
      show (b / 3 ^ 0) % 3 = b % 3
      rw [Nat.pow_zero, Nat.div_one]
    have hv : op114_qw1_word_val (op114_qw1_trits b) 0 = 0 := rfl
    have hf : (2 + 2 * 0) % 3 = 2 := by decide
    have hrec : op114_qw1_recognised (op114_qw1_trits b) (0 + 1) ↔ b % 3 ≠ 2 := by
      constructor
      · intro hr
        have h2 := hr.2.2
        rw [hw, hv, h0, hf] at h2
        exact h2
      · intro h
        rw [op114_qw1_recognised]
        refine ⟨trivial, ?_, ?_⟩
        show (b / 3 ^ 0) % 3 < 3
        rw [Nat.pow_zero, Nat.div_one]
        exact Nat.mod_lt b (show 0 < 3 by decide)
        rw [hw, hv, h0, hf]
        exact h
    unfold op114_pd_free
    rw [hrec]
    constructor
    · intro h hc
      exact h 0 (Nat.le_refl 0) (by rw [hcut]; exact hc)
    · intro h j hj
      have hj0 : j = 0 := by omega
      rw [hj0, hcut]
      exact h
  | succ s ih =>
    have hτ : (b / 3 ^ (s + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hcls : b % 3 ^ (s + 1 + 1) = b % 3 ^ (s + 1) + 3 ^ (s + 1) * ((b / 3 ^ (s + 1)) % 3) :=
      op114_qw1_class_split b (s + 1)
    have hfree : op114_pd_free (s + 1) b ↔ op114_pd_free s (b % 3 ^ (s + 1))
        ∧ (b / 3 ^ (s + 1)) % 3
          ≠ (2 + 2 * gstDigitS (gstNavigationConstant (s + 1) (b % 3 ^ (s + 1))) (s + 1)) % 3 := by
      rw [op114_pd_free_class (s + 1) b, hcls]
      show op114_pd_free (s + 1) (b % 3 ^ (s + 1) + 3 ^ (s + 1) * ((b / 3 ^ (s + 1)) % 3)) ↔
        op114_pd_free (s + 1 - 1) (b % 3 ^ (s + 1)) ∧
          (b / 3 ^ (s + 1)) % 3
            ≠ (2 + 2 * gstDigitS (gstNavigationConstant (s + 1) (b % 3 ^ (s + 1))) (s + 1)) % 3
      exact op114_pd_decimation_levels (s + 1) (b % 3 ^ (s + 1)) ((b / 3 ^ (s + 1)) % 3) (by omega) hτ
    have hval : op114_qw1_word_val (op114_qw1_trits b) (s + 1) = b % 3 ^ (s + 1) :=
      op114_qw1_word_val_trits b (s + 1)
    have hw : op114_qw1_trits b (s + 1) = (b / 3 ^ (s + 1)) % 3 := by
      show (b / 3 ^ (s + 1)) % 3 = (b / 3 ^ (s + 1)) % 3
      rfl
    have hrec : op114_qw1_recognised (op114_qw1_trits b) (s + 1 + 1) ↔
        op114_qw1_recognised (op114_qw1_trits b) (s + 1) ∧ (b / 3 ^ (s + 1)) % 3
          ≠ (2 + 2 * gstDigitS (gstNavigationConstant (s + 1) (b % 3 ^ (s + 1))) (s + 1)) % 3 := by
      constructor
      · intro hr
        have h2 := hr.2.2
        rw [hw, hval] at h2
        exact ⟨hr.1, h2⟩
      · intro hr
        have h2 : op114_qw1_trits b (s + 1)
            ≠ (2 + 2 * gstDigitS (gstNavigationConstant (s + 1)
                (op114_qw1_word_val (op114_qw1_trits b) (s + 1))) (s + 1)) % 3 := by
          rw [hw, hval]
          exact hr.2
        exact ⟨hr.1, hτ, h2⟩
    have hagree : ∀ j, j < s + 1 → op114_qw1_trits b j = op114_qw1_trits (b % 3 ^ (s + 1)) j := by
      intro j hj
      show (b / 3 ^ j) % 3 = (b % 3 ^ (s + 1) / 3 ^ j) % 3
      exact (op114_qw1_trit_class b s j (by omega)).symm
    rw [hfree, hrec, op114_qw1_recognised_agree _ _ (s + 1) hagree, ih (b % 3 ^ (s + 1))]

/-- **(4) RIGHT INVERSE.**  The class rebuilt from a recognised word is a survivor class of level
`s`, and its trit word is the word. -/
theorem op114_qw1_recognised_val (w : Nat → Nat) (s : Nat) (hw : op114_qw1_recognised w (s + 1)) :
    op114_pd_free s (op114_qw1_word_val w (s + 1)) ∧
      ∀ k, k ≤ s → op114_qw1_trits (op114_qw1_word_val w (s + 1)) k = w k := by
  have htrits : ∀ k, k ≤ s → op114_qw1_trits (op114_qw1_word_val w (s + 1)) k = w k := by
    intro k hk
    show (op114_qw1_word_val w (s + 1) / 3 ^ k) % 3 = w k
    rw [op114_qw1_val_trits w (s + 1) k (by omega), Nat.mod_eq_of_lt (op114_qw1_recognised_lt w (s + 1) hw k (by omega))]
  rw [op114_qw1_free_iff_recognised s (op114_qw1_word_val w (s + 1)),
    op114_qw1_recognised_agree _ w (s + 1) (fun j hj => htrits j (by omega))]
  exact ⟨hw, htrits⟩

/-- The survivor classes of level `s` whose trit word is `w`. -/
def op114_qw1_survivor_of (s c : Nat) (w : Nat → Nat) : Prop :=
  c < 3 ^ (s + 1) ∧ op114_pd_free s c ∧ ∀ k, k ≤ s → op114_qw1_trits c k = w k

/-- **(4) THE BIJECTION** (core `∃`-form of "exactly one": `ExistsUnique` is not in core Lean).  For
every level `s` and every word `w`: `w` is recognised by the lift rule below level `s+1` iff there is
exactly one survivor class `c < 3^(s+1)` of level `s` whose trit word is `w`.  Hence `c ↦ op114_qw1_trits c`
is a bijection from the survivor classes of level `s` onto the words recognised by the lift rule, with
inverse `w ↦ op114_qw1_word_val w (s+1)`. -/
theorem op114_qw1_survivor_bijection (s : Nat) (w : Nat → Nat) :
    op114_qw1_recognised w (s + 1) ↔
      ∃ c, op114_qw1_survivor_of s c w ∧ ∀ c', op114_qw1_survivor_of s c' w → c' = c := by
  constructor
  · intro hw
    obtain ⟨hfree, htrits⟩ := op114_qw1_recognised_val w s hw
    have hlt : op114_qw1_word_val w (s + 1) < 3 ^ (s + 1) := op114_qw1_word_val_lt w (s + 1)
    refine ⟨op114_qw1_word_val w (s + 1), ⟨hlt, hfree, htrits⟩, ?_⟩
    intro c hcc
    obtain ⟨hclt, _, hctrits⟩ := hcc
    have h1 : c % 3 ^ (s + 1) = op114_qw1_word_val (op114_qw1_trits c) (s + 1) :=
      (op114_qw1_word_val_trits c (s + 1)).symm
    have h2 : op114_qw1_word_val (op114_qw1_trits c) (s + 1) = op114_qw1_word_val w (s + 1) :=
      op114_qw1_word_val_agree _ _ (s + 1) (fun j hj => hctrits j (by omega))
    have hmod : c % 3 ^ (s + 1) = c := Nat.mod_eq_of_lt hclt
    omega
  · intro h
    obtain ⟨c, hcc, _⟩ := h
    obtain ⟨_, hfree, hctrits⟩ := hcc
    rw [← op114_qw1_recognised_agree (op114_qw1_trits c) w (s + 1) (fun j hj => hctrits j (by omega))]
    exact (op114_qw1_free_iff_recognised s c).mp hfree

/-- **(4) THE SURVIVOR ROW WORDS ARE DISTINCT.**  Two survivor classes of level `s` with the same
rows `0..s` coincide (the survivor classes are in bijection with their row words as well). -/
theorem op114_qw1_survivor_rows_injective (s c c' : Nat) (hc : c < 3 ^ (s + 1)) (hc' : c' < 3 ^ (s + 1))
    (h : ∀ j, j ≤ s → gstDigitS (gstNavigationConstant s c) j = gstDigitS (gstNavigationConstant s c') j) :
    c = c' := by
  have hmod := op114_qw1_injective s c c' h
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at hmod
  exact hmod

/-! ## 5. Kernel checks on closed numerals (the data of operation-114/wave-16/QW1/scripts/verify_qw1.py) -/

/-- RECOVERY, checked at levels 2 and 3: for every class `b < 27` the trits read off the rows `0..2` of the
state at level 2 rebuild `b`; for every class `b < 81` the trits read off the rows `0..3` at level 3 rebuild `b`. -/
theorem op114_qw1_recover_check_2 :
    (List.range 27).all (fun b =>
      decide (op114_qw1_recover 2 (fun j => gstDigitS (gstNavigationConstant 2 b) j) 3 = b)) = true := by
  decide

theorem op114_qw1_recover_check_3 :
    (List.range 81).all (fun b =>
      decide (op114_qw1_recover 3 (fun j => gstDigitS (gstNavigationConstant 3 b) j) 4 = b)) = true := by
  decide

/-- RECOGNISED WORDS, checked below levels 3 and 4: the classes whose trit word is recognised by the lift rule
are exactly the survivor classes mod 27 and mod 81 of PD (`op114_pd_classes_2`, `op114_pd_classes_3`). -/
theorem op114_qw1_recognised_check_2 :
    ((List.range 27).filter (fun b => op114_qw1_recognisedB (op114_qw1_trits b) 3))
      = [0, 4, 7, 9, 12, 16, 21, 22] := by
  decide

theorem op114_qw1_recognised_check_3 :
    ((List.range 81).filter (fun b => op114_qw1_recognisedB (op114_qw1_trits b) 4))
      = [0, 7, 12, 16, 21, 22, 27, 31, 36, 43, 48, 58, 61, 63, 66, 76] := by
  decide

/-- THE PAST INVERSE, checked on closed instances: for every origin `n < 60` the prefix `n mod 3^4` is read
off the rows of the Past packet of the Navigation state `gstNavigationConstant 2 n` at depth 4. -/
theorem op114_qw1_past_check :
    (List.range 60).all (fun n =>
      decide (op114_qw1_recover 2
        (fun j => gstDigitS (gstParadoxPast 2 (gstNavigationConstant 2 n) 4 / 3 ^ (2 + 1)) j) 4 = n % 3 ^ 4)) = true := by
  decide

#print axioms op114_qw1_recover_check_2
#print axioms op114_qw1_recover_check_3
#print axioms op114_qw1_recognised_check_2
#print axioms op114_qw1_recognised_check_3
#print axioms op114_qw1_past_check
#print axioms op114_qw1_class_split
#print axioms op114_qw1_trit_of_residue
#print axioms op114_qw1_trit_class
#print axioms op114_qw1_digit_mod
#print axioms op114_qw1_rows_class
#print axioms op114_qw1_trit_read
#print axioms op114_qw1_recover
#print axioms op114_qw1_recover_agree
#print axioms op114_qw1_recover_digits
#print axioms op114_qw1_injective
#print axioms op114_qw1_recovery
#print axioms op114_qw1_memory_stabilises
#print axioms op114_qw1_recover_trit
#print axioms op114_qw1_left_inverse
#print axioms op114_qw1_nav_eq_canonical
#print axioms op114_qw1_paradox_past_inverse
#print axioms op114_qw1_paradox_past_injective
#print axioms op114_qw1_past_packet_digit
#print axioms op114_qw1_paradox_past_inverse_navigation
#print axioms op114_qw1_paradox_past_inverse_digits
#print axioms op114_qw1_power_digits_inverse
#print axioms op114_qw1_trits
#print axioms op114_qw1_word_val
#print axioms op114_qw1_recognised
#print axioms op114_qw1_recognisedB
#print axioms op114_qw1_recognisedB_iff
#print axioms op114_qw1_word_val_lt
#print axioms op114_qw1_word_val_agree
#print axioms op114_qw1_recognised_lt
#print axioms op114_qw1_recognised_agree
#print axioms op114_qw1_word_val_trits
#print axioms op114_qw1_val_trits
#print axioms op114_qw1_free_iff_recognised
#print axioms op114_qw1_recognised_val
#print axioms op114_qw1_survivor_of
#print axioms op114_qw1_survivor_bijection
#print axioms op114_qw1_survivor_rows_injective
