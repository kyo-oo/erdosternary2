-- Operation 114, seat MY31 (wave 19): THE WHOLE-ROOF DESCENT, ITS MINIMALITY ARGUMENT AND ITS OBSTRUCTION
-- (Boss's moves 30, 31, 40 of BOSS-PALETTE §5; AS:13, AS:15-39, AS:48).
--   AS:13  "Suppose (m≥5) is the least eternal shadow outside the paid set (0,1,4). Seek one authenticated
--           whole-roof descent: a genuine (k) with (5≤k<m) whose true roof is quiet by a native GST comparison with
--           the original state. That contradicts minimality."
--   AS:17  Paid bridge A: a level (L), exponent (r = m mod 3^L) and certificate `5 ≤ r ∧ r < m ∧ 4^r < 3^(L+1)`.
--   AS:25  "the exact order of 4 modulo (3^{L+1}) is (3^L). Any nonexceptional smaller exponent whose whole roof fits
--           has (k<3^L) and must be the same (r)."
--   AS:48  "K_J = 858 + Σ_{j=7}^{J} 3^j (J≥7) has (s=1), (Q_1 mod 81 = 4). ... No proper copied-roof descent exists on
--           these genuine guarded states."
-- Objects (all the repository's own): `CantorianPower K` (GSTClimbInfiniteFamily L390: the eternal shadow / quiet
-- exponent), `digit3`, `gstDigit`, `gstDigitS`, `gstNavigationConstant`, the LTE block `4^(3^L) = 1 + 3^(L+1) * c L`
-- (`lte_identity`, ET L371), PD's prefix law, S4's bridges, QW1's inverse chart, PA's digit-two extraction.
-- THE COPIED WINDOW: the rows `0..L` of `4^m` depend only on `m mod 3^L` (PD × LTE, §1).  WHOLE-ROOF DESCENT: when
-- `4^r < 3^(L+1)` the copied window covers the ENTIRE roof of `4^r` (rows ≥ L+1 are zero), so quietness of `4^m`
-- transports to the actual `4^r` (§2) -- a smaller eternal shadow `r`, `5 ≤ r < m`.
-- Results (every theorem carries a `-- LABEL:` line):
--   §1 the copied window law (NEW: PD × ET `lte_identity`).
--   §2 DESCENT: a bridge-A cut on a quiet exponent is a whole-roof descent (NEW: PD × ET × S4 × PA); the least eternal
--      shadow has NO cut (minimality, every hypothesis named); the representative is forced (AS:25; NEW: window × QW1
--      inverse chart × S4); the three-way selector (move 30) is EQUIVALENT to the target (RESTATEMENT: no smuggling).
--   §3 the Ω-chart descent (PY × S4 × minimality): under residual Ω termination a least shadow with a chart and a
--      child witness is impossible; minimality alone does NOT pay the child witness (certificate: `4^3`).
--   §4 THE ADVERSARIAL FAMILY (move 40): `K_J` for all J ≥ 7 admits no bridge-A cut (NEW), and its first digit-2 row
--      is row 6 for every J (NEW: window law + one closed decide) -- the family refutes "guard ⟹ cut", not the target.
-- Repository mathematics only.  No sorry / admit / axiom / native_decide / set_option.  Tactics: core only.
import ErdosTernary2
import PDDivisionDDecimationLaw
import S4OdometerCutLaw
import PADivisionAForcingLaw
import QW1InverseChartLaw
import PYResidualFaceLaw
import MY9InfinityLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTClimbInfiniteFamily (CantorianPower)

/-! ## 1. The copied window: the rows `0..L` of `4^m` depend only on `m mod 3^L` -/

/-- **THE WINDOW BLOCK.**  Lifting the exponent by a multiple `3^L * t` of `3^L` adds a multiple of `3^(L+1)` to the
power (PD's lift rule × the LTE block `4^(3^L) = 1 + 3^(L+1) * c L`, ET L371).  LABEL: NEW (PD × ET). -/
theorem my31_pow_window (L r t : Nat) (hL : 1 ≤ L) :
    ∃ X, 4 ^ (r + 3 ^ L * t) = 4 ^ r + 3 ^ (L + 1) * X := by
  obtain ⟨y0, hy0⟩ := op114_pd_one_add_pow (3 ^ (L + 1) * c L) t
  obtain ⟨y, hy⟩ : ∃ y, 4 ^ (3 ^ L * t) = 1 + 3 ^ (L + 1) * y :=
    ⟨c L * y0, by
      rw [show 4 ^ (3 ^ L * t) = (4 ^ (3 ^ L)) ^ t from Nat.pow_mul 4 (3 ^ L) t, lte_identity L hL, hy0,
        ← Nat.mul_assoc]⟩
  refine ⟨4 ^ r * y, ?_⟩
  rw [Nat.pow_add, hy]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- **THE COPIED WINDOW (bridge A, steps 1-2; AS:20-21).**  Rows `0..L` of `4^(r + 3^L * t)` are the rows of the
actual `4^r`: the quiet window of the original is copied onto the child row by row.  LABEL: NEW (PD × ET). -/
theorem my31_window_rows (L r t j : Nat) (hL : 1 ≤ L) (hj : j ≤ L) :
    gstDigitS (4 ^ (r + 3 ^ L * t)) j = gstDigitS (4 ^ r) j := by
  obtain ⟨X, hX⟩ := my31_pow_window L r t hL
  rw [hX]
  exact op114_pd_digit_add_pow (4 ^ r) X (L + 1) j (by omega)

/-! ## 2. Whole-roof descent and the minimality argument (moves 30, 31) -/

/-- The WHOLE ROOF of `4^k` fits under level `L`: `4^k < 3^(L+1)`, i.e. every row `≥ L+1` of `4^k` is zero. -/
def my31RoofFits (k L : Nat) : Prop := 4 ^ k < 3 ^ (L + 1)

/-- **BRIDGE-A CUT** (AS:17-18): level `L`, exponent `r = m mod 3^L`, certificate `5 ≤ r ∧ r < m ∧ 4^r < 3^(L+1)`. -/
def my31Cut (m : Nat) : Prop :=
  ∃ L r, m % 3 ^ L = r ∧ 5 ≤ r ∧ r < m ∧ my31RoofFits r L

/-- **WHOLE-ROOF DESCENT** (AS:13): a genuine smaller world `k`, `5 ≤ k < m`, whose entire roof is quiet. -/
def my31Descent (m : Nat) : Prop := ∃ k, 5 ≤ k ∧ k < m ∧ CantorianPower k

/-- (iii) of the selector: a witnessed CREATE or SURVIVE at the original terminal time, read as a digit-two row
`≥ 1` of the actual `4^m` (PA's extraction form; §2 shows it is exactly `¬ CantorianPower m`). -/
def my31Terminal (m : Nat) : Prop := ∃ p, 1 ≤ p ∧ digit3 (4 ^ m) p = 2

/-- **THE LEAST ETERNAL SHADOW** (AS:13): the least `m ≥ 5` with `4^m` quiet. -/
def my31LeastShadow (m : Nat) : Prop :=
  5 ≤ m ∧ CantorianPower m ∧ ∀ k, 5 ≤ k → k < m → ¬ CantorianPower k

/-- A roof that fits above its own level: if `L + 1 ≤ r` then `4^r ≥ 3^(L+1)` (so the roof of `4^r` does NOT fit). -/
theorem my31_roof_ge (L r : Nat) (h : L + 1 ≤ r) : 3 ^ (L + 1) ≤ 4 ^ r :=
  Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1 < 3) h) (Nat.pow_le_pow_left (by decide : 3 ≤ 4) r)

/-- **THE DESCENT (bridge A complete: AS:20-23).**  If `4^m` is quiet and the bridge-A certificate holds at level
`L` for `r = m mod 3^L`, then the ACTUAL `4^r` is quiet: rows `≤ L` are copied from the original window (§1), rows
`> L` vanish under the roof `4^r < 3^(L+1)`.  LABEL: NEW (PD × ET × S4 × PA). -/
theorem my31_cut_descent (m L r : Nat) (hC : CantorianPower m) (hmod : m % 3 ^ L = r)
    (hfit : my31RoofFits r L) : CantorianPower r := by
  intro p hp
  rw [op114_s4_digit3_eq_gstDigitS]
  by_cases hpL : p ≤ L
  · by_cases hL : 1 ≤ L
    · have hm : m = r + 3 ^ L * (m / 3 ^ L) := by
        rw [← hmod]
        exact (Nat.mod_add_div m (3 ^ L)).symm
      have key := my31_window_rows L r (m / 3 ^ L) p hL hpL
      rw [← hm] at key
      rw [← key]
      exact op114_pa_cantorian_power_quiet m hC p
    · omega
  · have hlt : 4 ^ r < 3 ^ p :=
      Nat.lt_of_lt_of_le hfit (Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega))
    unfold gstDigitS
    rw [Nat.div_eq_of_lt hlt]
    omega

/-- A bridge-A cut on a quiet exponent IS a whole-roof descent.  LABEL: NEW (corollary of `my31_cut_descent`). -/
theorem my31_cut_gives_descent (m : Nat) (hC : CantorianPower m) (h : my31Cut m) : my31Descent m := by
  obtain ⟨L, r, hmod, h5, hlt, hfit⟩ := h
  exact ⟨r, h5, hlt, my31_cut_descent m L r hC hmod hfit⟩

/-- **MINIMALITY (AS:13, AS:24).**  The least eternal shadow admits NO bridge-A cut: for every level `L`, the
residue `r = m mod 3^L` is either an exception (`r < 5`), the original itself (`r = m`), or too tall for its level
(`4^r ≥ 3^(L+1)`).  Every hypothesis is in `my31LeastShadow`.  LABEL: NEW (descent × minimality). -/
theorem my31_least_shadow_no_cut (m : Nat) (h : my31LeastShadow m) : ¬ my31Cut m := by
  rintro ⟨L, r, hmod, h5, hlt, hfit⟩
  exact h.2.2 r h5 hlt (my31_cut_descent m L r h.2.1 hmod hfit)

/-- **THE REPRESENTATIVE IS FORCED (AS:25).**  If `k < 3^L` and the rows `1..L` of `4^k` agree with those of `4^m`,
then `k = m mod 3^L`: changing the representative gives no genuinely different smaller world at level `L`.
LABEL: NEW (copied window × QW1 inverse chart × S4). -/
theorem my31_representative_forced (L m k : Nat) (hk : k < 3 ^ L)
    (hrows : ∀ j, 1 ≤ j → j ≤ L → gstDigitS (4 ^ k) j = gstDigitS (4 ^ m) j) : k = m % 3 ^ L := by
  by_cases hL0 : L = 0
  · subst hL0
    rw [Nat.pow_zero] at hk ⊢
    omega
  · have hL1 : 1 ≤ L := by omega
    have hrm : m % 3 ^ L < 3 ^ L := Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 3))
    have hm : m = m % 3 ^ L + 3 ^ L * (m / 3 ^ L) := (Nat.mod_add_div m (3 ^ L)).symm
    have hrow : ∀ j, 1 ≤ j → j ≤ L → gstDigitS (4 ^ k) j = gstDigitS (4 ^ (m % 3 ^ L)) j := by
      intro j hj1 hjL
      rw [hrows j hj1 hjL]
      have key := my31_window_rows L (m % 3 ^ L) (m / 3 ^ L) j hL1 hjL
      rw [← hm] at key
      exact key
    have hnav : ∀ b j, gstDigitS (gstNavigationConstant 0 b) j = gstDigitS (4 ^ b) (j + 1) := by
      intro b j
      rw [op114_s4_navigation_digit_is_power_digit, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    have hag : op114_qw1_recover 0 (fun j => gstDigitS (gstNavigationConstant 0 k) j) L =
        op114_qw1_recover 0 (fun j => gstDigitS (gstNavigationConstant 0 (m % 3 ^ L)) j) L :=
      op114_qw1_recover_agree 0 _ _ L (fun j hj => by
        rw [hnav k j, hnav (m % 3 ^ L) j]
        exact hrow (j + 1) (by omega) (by omega))
    rw [op114_qw1_recover_digits 0 k L, op114_qw1_recover_digits 0 (m % 3 ^ L) L,
      Nat.mod_eq_of_lt hrm, Nat.mod_eq_of_lt hk] at hag
    exact hag

/-- (iii) read exactly: a witnessed terminal digit two is the negation of quietness (PA).  LABEL: RESTATEMENT of
`op114_pa_exists_digit_two_of_not_cantorian` in the selector's vocabulary. -/
theorem my31_terminal_iff_not_cantorian (m : Nat) : my31Terminal m ↔ ¬ CantorianPower m :=
  ⟨fun h hC => match h with | ⟨p, hp, hd⟩ => hC p hp hd, op114_pa_exists_digit_two_of_not_cantorian m⟩

/-- A least eternal shadow exists as soon as any eternal shadow `≥ 5` exists (natural-number minimality). -/
theorem my31_least_shadow_of_candidate :
    ∀ m, 5 ≤ m → CantorianPower m → ∃ m', my31LeastShadow m' := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro h5 hC
    by_cases hleast : ∃ k, 5 ≤ k ∧ k < m ∧ CantorianPower k
    · obtain ⟨k, hk5, hkm, hkC⟩ := hleast
      exact ih k hkm hk5 hkC
    · exact ⟨m, h5, hC, fun k hk5 hkm hkC => hleast ⟨k, hk5, hkm, hkC⟩⟩

/-- **THE SELECTOR (move 30) IS EXACTLY THE TARGET.**  On the least eternal shadow the three outputs are
(i) a bridge-A cut, (ii) a smaller quiet world, (iii) a witnessed terminal digit two.  Each one contradicts
minimality or quietness; so "the selector always returns one of the three" ⟺ no eternal shadow `≥ 5` exists.
The unproved branch of AS:35-39 is therefore the target itself, not a weaker statement.  LABEL: RESTATEMENT of the
target in selector form (NEW equivalence: descent × minimality × PA). -/
theorem my31_selector_iff_target :
    (∀ m, my31LeastShadow m → my31Cut m ∨ my31Descent m ∨ my31Terminal m) ↔
      ∀ m, 5 ≤ m → ¬ CantorianPower m := by
  constructor
  · intro hsel m h5 hC
    obtain ⟨m', hm'⟩ := my31_least_shadow_of_candidate m h5 hC
    rcases hsel m' hm' with hcut | hdesc | hterm
    · exact my31_least_shadow_no_cut m' hm' hcut
    · obtain ⟨k, hk5, hkm, hkC⟩ := hdesc
      exact hm'.2.2 k hk5 hkm hkC
    · exact (my31_terminal_iff_not_cantorian m').1 hterm hm'.2.1
  · intro htarget m hm
    exact absurd hm.2.1 (htarget m hm.1)

/-- The honest ledger of the least shadow: cut and descent are REFUTED, so the selector reduces to (iii) alone. -/
theorem my31_least_shadow_selector_reduces_to_terminal :
    (∀ m, 5 ≤ m → ¬ CantorianPower m) ↔ ∀ m, my31LeastShadow m → my31Terminal m := by
  constructor
  · intro htarget m hm
    exact (my31_terminal_iff_not_cantorian m).2 (htarget m hm.1)
  · intro hiii m h5 hC
    obtain ⟨m', hm'⟩ := my31_least_shadow_of_candidate m h5 hC
    exact (my31_terminal_iff_not_cantorian m').1 (hiii m' hm') hm'.2.1

/-! ## 3. The Ω-chart descent: what termination + minimality give, and what they do not -/

/-- **CHART DESCENT UNDER TERMINATION (PY × S4 × minimality).**  A least eternal shadow `m = 3^s (1 + 3^k u)` whose
origin is not closed and whose child `Nav (s+k) u` carries a witness is impossible under residual Ω termination:
PY forces a digit two into the parent Navigation Constant and S4 reads it off the actual `4^m`.
Hypotheses: `hT` (the repository's named open `GSTResidualOmegaTermination`), `hW` (child witness).
LABEL: NEW (PY × S4 × PA × MY9). -/
theorem my31_chart_descent_of_termination (m s k u : Nat) (hm : my31LeastShadow m)
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hu : 1 ≤ u) (hu3 : u % 3 ≠ 0)
    (hchart : m = 3 ^ s * (1 + 3 ^ k * u))
    (hT : GSTResidualOmegaTermination) (hW : GSTNavigationWitness (gstNavigationConstant (s + k) u)) : False := by
  have hnc : ¬ GSTOriginClosed s k (u % 3) := by
    intro hc
    have h := my9_not_cantorian_of_closed s k u hs hu hu3 hc
    rw [← hchart] at h
    exact h hm.2.1
  obtain ⟨i, hdig⟩ := op114_py_termination_forces_parent_two hT s k u hs hk hu hu3 hnc hW
  have hbridge := op114_s4_navigation_digit_is_power_digit s (1 + 3 ^ k * u) i
  rw [← hchart] at hbridge
  have hd2 : gstDigit (4 ^ m) (s + i + 1) = 2 := hbridge.symm.trans hdig
  exact op114_pa_cantorian_power_quiet m hm.2.1 (s + i + 1) hd2

/-- `4^3 = 64 = 2101_3` is not quiet: digit two at row 3. -/
theorem my31_three_not_cantorian : ¬ CantorianPower 3 :=
  fun h => h 3 (by decide) (show digit3 (4 ^ 3) 3 = 2 by decide)

/-- **CERTIFICATE: A DIGIT TWO IS NOT A WITNESS.**  `64` has a digit two (row 3) but NO Navigation witness (its
carry there is 1, not 0 or 3): `GSTNavigationWitness` is a Happy cell, strictly stronger than a digit two.
Hence minimality (which gives a non-quiet child) does NOT by itself pay the child-witness hypothesis `hW` of
`my31_chart_descent_of_termination`.  LABEL: NEW (ET witness/bad-trace equivalence × closed decide). -/
theorem my31_no_witness_sixty_four : ¬ GSTNavigationWitness 64 := by
  rw [gstNavigationWitness_iff_not_badTrace]
  intro h
  apply h
  intro j
  by_cases hj : j = 3
  · subst hj
    unfold GSTBadPair gstCarry gstDigit
    decide
  · by_cases hj4 : 4 ≤ j
    · have hlt : 64 < 3 ^ j :=
        Nat.lt_of_lt_of_le (by decide : 64 < 3 ^ 4)
          (Nat.pow_le_pow_of_le (by decide : 1 < 3) hj4)
      unfold GSTBadPair gstDigit
      rw [Nat.div_eq_of_lt hlt]
      intro hc
      exact (show ¬ (0 % 3 = 2) from by decide) hc.1
    · have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl | rfl
      · unfold GSTBadPair gstCarry gstDigit
        decide
      · unfold GSTBadPair gstCarry gstDigit
        decide
      · unfold GSTBadPair gstCarry gstDigit
        decide

/-! ## 4. The adversarial family (move 40): `K_J = 858 + Σ_{j=7}^{J} 3^j`, `J ≥ 7` -/

/-- The family: `my31Fam n = K_(7+n) = 858 + Σ_{j=7}^{7+n} 3^j`; `my31Fam 0 = 3045`. -/
def my31Fam : Nat → Nat
  | 0 => 3045
  | n + 1 => my31Fam n + 3 ^ (8 + n)

/-- The family stays below its last power: `K_(7+n) < 3^(8+n)`. -/
theorem my31_fam_lt (n : Nat) : my31Fam n < 3 ^ (8 + n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 3 ^ (8 + n) := Nat.pow_pos (by decide)
    have hexp : 8 + (n + 1) = 8 + n + 1 := by omega
    rw [my31Fam, hexp, Nat.pow_succ]
    omega

/-- The family dominates its last power: `3^(7+n) ≤ K_(7+n)`. -/
theorem my31_fam_ge (n : Nat) : 3 ^ (7 + n) ≤ my31Fam n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [my31Fam]
    exact Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1 < 3) (show 7 + (n + 1) ≤ 8 + n by omega))
      (Nat.le_add_left _ _)

/-- Below level 8 the residues of the family are those of `3045` (the added powers are multiples of `3^8`). -/
theorem my31_fam_mod_low (n L : Nat) (hL : L ≤ 8) : my31Fam n % 3 ^ L = 3045 % 3 ^ L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsplit : 3 ^ (8 + n) = 3 ^ L * 3 ^ (8 + n - L) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [my31Fam, hsplit, Nat.add_mul_mod_self_left]
    exact ih

/-- In the middle range `8 ≤ L ≤ 7 + n` the residue of the family at level `L` is at least `3^(L-1)`. -/
theorem my31_fam_mod_mid (n L : Nat) (h8 : 8 ≤ L) (hL : L ≤ 7 + n) : 3 ^ (L - 1) ≤ my31Fam n % 3 ^ L := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    by_cases hle : L ≤ 7 + n
    · have hsplit : 3 ^ (8 + n) = 3 ^ L * 3 ^ (8 + n - L) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [my31Fam, hsplit, Nat.add_mul_mod_self_left]
      exact ih L h8 hle
    · have hL8 : L = 8 + n := by omega
      subst hL8
      rw [my31Fam]
      have hs : my31Fam n + 3 ^ (8 + n) = my31Fam n + 3 ^ (8 + n) * 1 := by rw [Nat.mul_one]
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (my31_fam_lt n)]
      have hexp : 8 + n - 1 = 7 + n := by omega
      rw [hexp]
      exact my31_fam_ge n

/-- The level table of `3045` below level 8 (AS:48): residues `(0, 0, 3, 21, 48, 129, 129, 858)`. -/
theorem my31_res_low_table (M : Nat) (hM : M ≤ 7) :
    3045 % 3 ^ M < 5 ∨ M + 1 ≤ 3045 % 3 ^ M := by
  have h : M = 0 ∨ M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `9 + n ≤ 3^(7+n)`: the middle residues dominate their levels. -/
theorem my31_pow_ge (n : Nat) : 9 + n ≤ 3 ^ (7 + n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 3 ^ (7 + n) := Nat.pow_pos (by decide)
    have hexp : 7 + (n + 1) = 7 + n + 1 := by omega
    rw [hexp, Nat.pow_succ]
    omega

/-- **NO PROPER COPIED-ROOF DESCENT ON THE FAMILY (AS:48).**  For every `J ≥ 7` the exponent `K_J` admits no
bridge-A cut: below level 8 its residue is an exception (`< 5`) or taller than its level; between levels 8 and
`J` it is at least `3^(L-1) ≥ L+1`; above `J` the residue is the exponent itself.  LABEL: NEW (descent × S4/PD
window arithmetic). -/
theorem my31_fam_no_cut (n : Nat) : ¬ my31Cut (my31Fam n) := by
  rintro ⟨L, r, hmod, h5, hlt, hfit⟩
  rw [my31RoofFits] at hfit
  by_cases hL7 : L ≤ 7
  · rw [my31_fam_mod_low n L (by omega)] at hmod
    rcases my31_res_low_table L hL7 with h | h
    · omega
    · exact (Nat.not_le.2 hfit) (my31_roof_ge L r (by omega))
  · by_cases hLn : L ≤ 7 + n
    · have hmid := my31_fam_mod_mid n L (by omega) hLn
      rw [hmod] at hmid
      have hpow := my31_pow_ge (L - 8)
      have hexp : 7 + (L - 8) = L - 1 := by omega
      rw [hexp] at hpow
      exact (Nat.not_le.2 hfit) (my31_roof_ge L r (by omega))
    · have hmod' : my31Fam n % 3 ^ L = my31Fam n :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (my31_fam_lt n)
          (Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega)))
      rw [hmod'] at hmod
      omega

/-- The residue at level 6 is `129` for the whole family. -/
theorem my31_fam_mod_six (n : Nat) : my31Fam n % 3 ^ 6 = 129 :=
  (my31_fam_mod_low n 6 (by decide)).trans (by decide)

/-- **THE FAMILY IS NOT QUIET: FIRST DIGIT-TWO ROW 6, FOR EVERY `J ≥ 7`.**  `K_J ≡ 129 (mod 3^6)`, so rows `0..6`
of `4^(K_J)` are those of `4^129` (the copied window), and row 6 of `4^129` is 2.  LABEL: NEW (window law ×
S4 bridge × one closed decide; verified in python for J = 7..16, here proved for all J). -/
theorem my31_fam_first_two_row (n : Nat) : digit3 (4 ^ my31Fam n) 6 = 2 := by
  have h := Nat.mod_add_div (my31Fam n) (3 ^ 6)
  rw [my31_fam_mod_six] at h
  have key := my31_window_rows 6 129 (my31Fam n / 3 ^ 6) 6 (by decide) (Nat.le_refl 6)
  rw [← h.symm] at key
  rw [op114_s4_digit3_eq_gstDigitS, key]
  decide

/-- Rows `1..5` of `4^(K_J)` are not 2: row 6 IS the first digit-two row of the family. -/
theorem my31_fam_rows_below (n : Nat) : ∀ p, 1 ≤ p → p < 6 → digit3 (4 ^ my31Fam n) p ≠ 2 := by
  intro p hp hp6
  have h := Nat.mod_add_div (my31Fam n) (3 ^ 6)
  rw [my31_fam_mod_six] at h
  have hc : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · have key := my31_window_rows 6 129 (my31Fam n / 3 ^ 6) 1 (by decide) (by decide)
    rw [← h.symm] at key
    rw [op114_s4_digit3_eq_gstDigitS, key]
    decide
  · have key := my31_window_rows 6 129 (my31Fam n / 3 ^ 6) 2 (by decide) (by decide)
    rw [← h.symm] at key
    rw [op114_s4_digit3_eq_gstDigitS, key]
    decide
  · have key := my31_window_rows 6 129 (my31Fam n / 3 ^ 6) 3 (by decide) (by decide)
    rw [← h.symm] at key
    rw [op114_s4_digit3_eq_gstDigitS, key]
    decide
  · have key := my31_window_rows 6 129 (my31Fam n / 3 ^ 6) 4 (by decide) (by decide)
    rw [← h.symm] at key
    rw [op114_s4_digit3_eq_gstDigitS, key]
    decide
  · have key := my31_window_rows 6 129 (my31Fam n / 3 ^ 6) 5 (by decide) (by decide)
    rw [← h.symm] at key
    rw [op114_s4_digit3_eq_gstDigitS, key]
    decide

/-- **WHAT THE FAMILY REFUTES.**  No `K_J` is an eternal shadow: the family refutes "the exact guard forces a
copied-roof cut" (AS:48), i.e. any selector producing a cut WITHOUT whole-roof quietness; it does not touch the
target, which is consistent with it. -/
theorem my31_fam_not_cantorian (n : Nat) : ¬ CantorianPower (my31Fam n) :=
  fun h => h 6 (by decide) (my31_fam_first_two_row n)

/-- The family is an infinite set of distinct exponents with no bridge-A cut. -/
theorem my31_fam_strict (n : Nat) : my31Fam n < my31Fam (n + 1) := by
  rw [my31Fam]
  have hp : 0 < 3 ^ (8 + n) := Nat.pow_pos (by decide)
  omega

#print axioms my31_pow_window
#print axioms my31_window_rows
#print axioms my31_roof_ge
#print axioms my31_cut_descent
#print axioms my31_cut_gives_descent
#print axioms my31_least_shadow_no_cut
#print axioms my31_representative_forced
#print axioms my31_terminal_iff_not_cantorian
#print axioms my31_least_shadow_of_candidate
#print axioms my31_selector_iff_target
#print axioms my31_least_shadow_selector_reduces_to_terminal
#print axioms my31_chart_descent_of_termination
#print axioms my31_three_not_cantorian
#print axioms my31_no_witness_sixty_four
#print axioms my31_fam_lt
#print axioms my31_fam_ge
#print axioms my31_fam_mod_low
#print axioms my31_fam_mod_mid
#print axioms my31_res_low_table
#print axioms my31_pow_ge
#print axioms my31_fam_no_cut
#print axioms my31_fam_mod_six
#print axioms my31_fam_first_two_row
#print axioms my31_fam_rows_below
#print axioms my31_fam_not_cantorian
#print axioms my31_fam_strict
