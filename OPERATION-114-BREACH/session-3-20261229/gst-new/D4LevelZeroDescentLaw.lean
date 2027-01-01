-- Operation 114, seat D4 (wave 20, round 4): THE LEVEL-ZERO DESCENT — the sheet-zero piece under the orbit
-- machinery.  Repository mathematics only: ErdosTernary2.lean (Navigation constant L5102, witness L5108, carry/digit
-- L4766/L4769, decomposition L5220, output digit L4884, projection L6925, gate L6943/L6973, Ω∞ orbit L6870/L7013/L7035,
-- seeded bridge L7276, residual termination L7058, closed-origin witness L5988, unit-origin witness L5880, Nav mod 3
-- L11017), GSTClimbInfiniteFamily (CantorianPower L390), PADivisionAForcingLaw (digit bridge), SZ1ResidualFaceLaw
-- (master equivalence, R → C, R → child witnesses, sheet-zero trit-one form).  Every theorem composes repository
-- theorems; tactics: exact, intro, obtain, rcases, rw, omega, decide on closed numerals.
-- No sorry / admit / axiom / native_decide / set_option.
--   (T)  sz1Target                        every 4^K, K ≥ 5, owns a ternary digit two above row 0
--   (R)  GSTResidualOmegaTermination      the repository's residual Ω∞ termination law (L7058)
--   (S)  my9SheetZero                     the sheet-zero piece: no Cantorian exponent K ≥ 5 outside the multiples of 3
--   (C)  my9ChartedTarget                 the charted piece: no Cantorian exponent 3^s (1 + 3^k m), s, k, m ≥ 1, 3 ∤ m
-- MAIN RESULT: residual termination ALONE implies the target (d4_target_of_termination).  The charted piece is SZ1's
-- R → C; the sheet-zero piece is paid here (d4_sheet_zero_of_termination): a Navigation witness of a residual parent
-- `Nav s b` is a SURVIVE cell, whose digit two survives ×4 and sits at row ≥ s+1 of the sheet-zero power
-- `4^(1 + 3^s * b)`.  No level-zero descent is needed: REGEN₀,₁ is equivalent (under R) to a statement about the
-- repository's level-zero words `2 + 4 * Nav 1 (3u+1)`, which are not the parent orbit of any power.
import ErdosTernary2
import GSTClimbInfiniteFamily
import PADivisionAForcingLaw
import SZ1ResidualFaceLaw

open GSTClimbInfiniteFamily (CantorianPower cantorian_no_two)
open GSTCanonicalSevenAxisBridge (digit3)

/-! ## §0 Core arithmetic on the repository's digit -/

/-- Rows `≥ q` of `a + 3^q * X` (`a < 3^q`) are the rows of `X`.
LABEL: NEW (core arithmetic on the repository digit). -/
theorem d4_digit_shift (a q X j : Nat) (ha : a < 3^q) :
    gstDigit (a + 3^q * X) (q + j) = gstDigit X j := by
  unfold gstDigit
  have hpow : 3^(q + j) = 3^q * 3^j := Nat.pow_add 3 q j
  have hpos : 0 < 3^q := Nat.pow_pos (by decide : (3:Nat) > 0)
  have h1 : X % 3^j < 3^j := Nat.mod_lt X (Nat.pow_pos (by decide : (3:Nat) > 0))
  have h2 : 3^q * (X % 3^j) + 3^q ≤ 3^q * 3^j := by
    have h2' : 3^q * (X % 3^j + 1) ≤ 3^q * 3^j := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h2'
    omega
  have hlt : 3^q * (X % 3^j) + a < 3^(q+j) := by rw [hpow]; omega
  have hid : a + 3^q * X = 3^(q+j) * (X / 3^j) + (3^q * (X % 3^j) + a) := by
    have hX : X = 3^j * (X / 3^j) + X % 3^j := (Nat.div_add_mod X (3^j)).symm
    calc a + 3^q * X = a + 3^q * (3^j * (X / 3^j) + X % 3^j) := congrArg (fun t => a + 3^q * t) hX
      _ = a + (3^q * 3^j * (X / 3^j) + 3^q * (X % 3^j)) := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3^q * 3^j * (X / 3^j) + (3^q * (X % 3^j) + a) := by omega
      _ = 3^(q+j) * (X / 3^j) + (3^q * (X % 3^j) + a) := by rw [hpow]
  rw [hid, Nat.add_comm (3^(q+j) * (X / 3^j)) (3^q * (X % 3^j) + a),
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : (3:Nat) > 0)),
    Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- Row zero of `4 * R` is the output digit of the cell `(0, R % 3)`.
LABEL: NEW (core; the row-zero cell equation). -/
theorem d4_four_mul_digit_zero (R : Nat) : gstDigit (4 * R) 0 = 4 * (R % 3) % 3 := by
  unfold gstDigit
  rw [Nat.pow_zero, Nat.div_one]
  simp only [Nat.mul_mod, Nat.mod_mod]

/-- A digit two of `4^K` at any row kills `CantorianPower K`.
LABEL: RESTATEMENT of PA `op114_pa_digit_ne_two_of_no_two` × `cantorian_no_two`. -/
theorem d4_not_cantorian_of_digit (K p : Nat) (hd : gstDigit (4^K) p = 2) : ¬ CantorianPower K :=
  fun hC => op114_pa_digit_ne_two_of_no_two (4^K) p (cantorian_no_two K hC) hd

/-- THE SHEET-ZERO POWER OF A CHART: for `s ≥ 1` the exponent `1 + 3^s * b` has
`4^(1 + 3^s * b) = 4 + 3^(s+1) * (4 * Nav s b)`: rows `0..s` are `11 0…0`, rows `≥ s+1` are the rows of
`4 * Nav s b` (repository decomposition L5220).
LABEL: RESTATEMENT of L5220 `gst_navigation_decomposition` in sheet-zero form. -/
theorem d4_sheet_power (s b : Nat) (hs : 1 ≤ s) :
    4^(1 + 3^s * b) = 4 + 3^(s+1) * (4 * gstNavigationConstant s b) := by
  rw [Nat.pow_add, Nat.pow_one, gst_navigation_decomposition s b hs, Nat.mul_add, Nat.mul_one]
  congr 1
  calc 4 * (3^(s+1) * gstNavigationConstant s b) = (4 * 3^(s+1)) * gstNavigationConstant s b :=
          (Nat.mul_assoc 4 (3^(s+1)) (gstNavigationConstant s b)).symm
    _ = (3^(s+1) * 4) * gstNavigationConstant s b := by rw [Nat.mul_comm 4 (3^(s+1))]
    _ = 3^(s+1) * (4 * gstNavigationConstant s b) := Nat.mul_assoc _ _ _

/-- `4 < 3^q` for `q ≥ 2`.
LABEL: NEW (helper). -/
theorem d4_four_lt_pow (q : Nat) (hq : 2 ≤ q) : 4 < 3^q := by
  have h : (3^2 : Nat) ≤ 3^q := Nat.pow_le_pow_right (by decide : (3:Nat) > 0) (by omega)
  have h9 : (3^2 : Nat) = 9 := by decide
  omega

/-- A GST+/NULL vertex carries the `× 4` carry zero or three (definition of `gstSpaceAt`, L4778).
LABEL: RESTATEMENT of the definition L4778 `gstSpaceAt`. -/
theorem d4_carry_of_space (R p : Nat) (h : gstSpaceAt R p = GSTSpace.gstPlus ∨ gstSpaceAt R p = GSTSpace.null) :
    gstCarry R p = 0 ∨ gstCarry R p = 3 := by
  by_cases h0 : gstCarry R p = 0
  · exact Or.inl h0
  by_cases h3 : gstCarry R p = 3
  · exact Or.inr h3
  unfold gstSpaceAt at h
  rw [if_neg h0, if_neg h3] at h
  rcases h with h | h <;> exact GSTSpace.noConfusion h

/-- OUTPUT DIGIT.  A Happy-Gate digit two of `R` (a Navigation witness) stays a digit two after `× 4`
(repository L4884 `gstOutputDigit_forward_exact`, the cell equation L4938; row zero by `Nat.mul_mod`).
LABEL: RESTATEMENT of L4884 `gstOutputDigit_forward_exact` / L4938 `gst_pure_lift_or_forced_cascade` (witness form). -/
theorem d4_digit_two_of_witness (R : Nat) (h : GSTNavigationWitness R) :
    ∃ p, gstDigit (4 * R) p = 2 := by
  obtain ⟨p, hd, hspace⟩ := h
  have hc := d4_carry_of_space R p hspace
  refine ⟨p, ?_⟩
  cases p with
  | zero =>
    have h0 : R % 3 = 2 := by
      unfold gstDigit at hd
      rw [Nat.pow_zero, Nat.div_one] at hd
      exact hd
    rw [d4_four_mul_digit_zero, h0]
  | succ p =>
    unfold gstDigit
    rw [gstOutputDigit_forward_exact R (p+1) (by omega)]
    unfold gstOutputDigit
    rcases hc with h0 | h3
    · rw [hd, h0]
    · rw [hd, h3]

/-- Every positive `n` is `3^i * m` with `m ≥ 1`, `3 ∤ m` (strong induction on `n`).
LABEL: NEW (core; strong induction). -/
theorem d4_exists_origin : ∀ n : Nat, 1 ≤ n → ∃ i m, 1 ≤ m ∧ m % 3 ≠ 0 ∧ n = 3^i * m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h3 : n % 3 = 0
    · have hd : 3 ∣ n := Nat.dvd_of_mod_eq_zero h3
      obtain ⟨n', rfl⟩ := hd
      have hn' : 1 ≤ n' := by omega
      obtain ⟨i, m, hm, hm3, rfl⟩ := ih n' (by omega) hn'
      refine ⟨i + 1, m, hm, hm3, ?_⟩
      rw [Nat.pow_succ]
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    · exact ⟨0, n, hn, h3, by simp⟩

/-! ## §1 The repository's level-zero Ω∞ states (total at `s = 0`: L6870, L7013, L7035) -/

/-- The unit constant at level zero is `c 0 = 7` (the repository's convention; the true level-zero parent has prefix `1`, §2).
LABEL: NEW (trivial instance of L255). -/
theorem d4_c_zero : c 0 = 7 := by decide

/-- `3^k ≥ 81` for `k ≥ 4`.
LABEL: NEW (helper; as in QW4 L262). -/
theorem d4_pow_three_ge_eighty_one (k : Nat) (hk : 4 ≤ k) : (81 : Nat) ≤ 3^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : (81 : Nat) ≤ 81 * 3^j :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one 81).symm) (Nat.mul_le_mul_left 81 (Nat.one_le_pow j 3 (by decide)))
  have hp : 3^(4 + j) = (81 : Nat) * 3^j :=
    (Nat.pow_add 3 4 j).trans (congrArg (fun x => x * 3^j) (show (3^4 : Nat) = 81 from by decide))
  rw [hp]
  exact h

/-- The repository's seeded-affine bridge (L7276) has no hypothesis on `s`: at `s = 0` the level-zero Ω∞ orbit
`(0,k,m)` is the seeded bad trace with seed `(4 * (7 % 3^k)) / 3^k` on the word `7 / 3^k + 4 * Nav k m`
(`c 0 = 7`, `4^(3^0) = 4`).
LABEL: RESTATEMENT of L7276 `gst_omega_infiniteBadTrace_iff_seededAffine` at `s = 0` (the law has no hypothesis on `s`). -/
theorem d4_omega_zero_iff_seeded (k m : Nat) :
    GSTOmegaInfiniteBadTrace 0 k m ↔
      GSTSeededBadTraceS ((4 * (7 % 3^k)) / 3^k) (7 / 3^k + 4 * gstNavigationConstant k m) := by
  have h := gst_omega_infiniteBadTrace_iff_seededAffine 0 k m
  rw [d4_c_zero, Nat.pow_zero, Nat.pow_one, Nat.zero_add] at h
  exact h.trans Iff.rfl

/-- `k = 1`: seed one, offset two.
LABEL: RESTATEMENT (QW4 §3 pattern at `s = 0`). -/
theorem d4_omega_zero_one (m : Nat) :
    GSTOmegaInfiniteBadTrace 0 1 m ↔ GSTSeededBadTraceS 1 (2 + 4 * gstNavigationConstant 1 m) := by
  have h := d4_omega_zero_iff_seeded 1 m
  rw [Nat.pow_one] at h
  have e1 : (4 * (7 % 3 : Nat)) / 3 = 1 := by decide
  have e2 : (7 : Nat) / 3 = 2 := by decide
  rw [e1, e2] at h
  exact h

/-- `k = 2`: seed three, offset zero.
LABEL: RESTATEMENT (QW4 §3 pattern at `s = 0`). -/
theorem d4_omega_zero_two (m : Nat) :
    GSTOmegaInfiniteBadTrace 0 2 m ↔ GSTSeededBadTraceS 3 (4 * gstNavigationConstant 2 m) := by
  have h := d4_omega_zero_iff_seeded 2 m
  have h9 : (3^2 : Nat) = 9 := by decide
  rw [h9] at h
  have e1 : (4 * (7 % 9 : Nat)) / 9 = 3 := by decide
  have e2 : (7 : Nat) / 9 = 0 := by decide
  rw [e1, e2, Nat.zero_add] at h
  exact h

/-- `k = 3`: seed one, offset zero.
LABEL: RESTATEMENT (QW4 §3 pattern at `s = 0`). -/
theorem d4_omega_zero_three (m : Nat) :
    GSTOmegaInfiniteBadTrace 0 3 m ↔ GSTSeededBadTraceS 1 (4 * gstNavigationConstant 3 m) := by
  have h := d4_omega_zero_iff_seeded 3 m
  have h27 : (3^3 : Nat) = 27 := by decide
  rw [h27] at h
  have e1 : (4 * (7 % 27 : Nat)) / 27 = 1 := by decide
  have e2 : (7 : Nat) / 27 = 0 := by decide
  rw [e1, e2, Nat.zero_add] at h
  exact h

/-- `k ≥ 4`: seed zero, offset zero — the level-zero orbit is the seed-zero trace on `4 * Nav k m`
(the instance `s = 0` of QW4's L276).
LABEL: RESTATEMENT of QW4 L276's pattern at `s = 0`. -/
theorem d4_omega_zero_k_ge_four (k m : Nat) (hk : 4 ≤ k) :
    GSTOmegaInfiniteBadTrace 0 k m ↔ GSTSeededBadTraceS 0 (4 * gstNavigationConstant k m) := by
  have h := d4_omega_zero_iff_seeded k m
  have h81 := d4_pow_three_ge_eighty_one k hk
  have h7 : (7 : Nat) < 3^k := by omega
  have h28 : 4 * (7 : Nat) < 3^k := by omega
  rw [Nat.mod_eq_of_lt h7, Nat.div_eq_of_lt h7, Nat.div_eq_of_lt h28, Nat.zero_add] at h
  exact h

/-- The parent coordinates of the repository's level-zero state in closed form (L6870 at `s = 0`).
LABEL: RESTATEMENT of the definition L6870 at `s = 0`. -/
theorem d4_omega_zero_parent (k m j : Nat) :
    (gstOmega 0 k m j).parentDigit = gstDigit (7 / 3^k + 4 * gstNavigationConstant k m) j ∧
      (gstOmega 0 k m j).parentCarry =
        gstAffineMulCarry 4 ((4 * (7 % 3^k)) / 3^k) (7 / 3^k + 4 * gstNavigationConstant k m) j := by
  constructor <;> simp only [gstOmega, d4_c_zero, Nat.pow_zero, Nat.zero_add, Nat.pow_one]


/-! ## §2 The true level-zero parent `Nav 0 (1 + 3^k m)` and the `s = 0` projection -/

/-- **THE TRUE LEVEL-ZERO PARENT.** For `k ≥ 1`, `Nav 0 (1 + 3^k * m) = 1 + 3^k * (4 * Nav k m)`: rows `0..k-1`
are the prefix `10…0` and rows `≥ k` are the rows of `4 * Nav k m`.  The repository's `c 0 = 7` is not this
constant's prefix.
LABEL: NEW (the level-zero affine split; L5583 needs `1 ≤ s`). -/
theorem d4_nav_zero_split (k m : Nat) (hk : 1 ≤ k) :
    gstNavigationConstant 0 (1 + 3^k * m) = 1 + 3^k * (4 * gstNavigationConstant k m) := by
  show (4^(3^0 * (1 + 3^k * m)) / 3^(0+1)) = _
  rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one, Nat.pow_add, Nat.pow_one,
    gst_navigation_decomposition k m hk, Nat.mul_add, Nat.mul_one, Nat.pow_succ']
  have h1 : 3 * 3^k * gstNavigationConstant k m = 3 * (3^k * gstNavigationConstant k m) :=
    Nat.mul_assoc 3 (3^k) (gstNavigationConstant k m)
  have h2 : 3^k * (4 * gstNavigationConstant k m) = 4 * (3^k * gstNavigationConstant k m) :=
    Nat.mul_left_comm (3^k) 4 (gstNavigationConstant k m)
  have hid : 4 + 4 * (3 * 3^k * gstNavigationConstant k m) = 1 + 3 * (1 + 3^k * (4 * gstNavigationConstant k m)) := by
    rw [h1, h2]
    omega
  rw [hid, Nat.add_mul_div_left _ _ (by decide : (0:Nat) < 3)]
  have h0 : (1 : Nat) / 3 = 0 := by decide
  rw [h0, Nat.zero_add]

/-- `1 < 3^k` for `k ≥ 1`.
LABEL: NEW (helper). -/
theorem d4_one_lt_pow (k : Nat) (hk : 1 ≤ k) : 1 < 3^k := by
  have h : (3^1 : Nat) ≤ 3^k := Nat.pow_le_pow_right (by decide : (3:Nat) > 0) (by omega)
  have h3 : (3^1 : Nat) = 3 := by decide
  omega

/-- True digit projection at level zero: row `k + j` of the true parent is row `j` of `4 * Nav k m`.
LABEL: NEW (digit half of the `s = 0` projection law). -/
theorem d4_true_digit (k m j : Nat) (hk : 1 ≤ k) :
    gstDigit (gstNavigationConstant 0 (1 + 3^k * m)) (k + j) = gstDigit (4 * gstNavigationConstant k m) j := by
  rw [d4_nav_zero_split k m hk, d4_digit_shift 1 k _ j (d4_one_lt_pow k hk)]

/-- Mod shift: for `a + 3^q * (X % 3^j) < 3^(q+j)` the prefix `a` and the low rows of `X` determine the residue.
LABEL: NEW (core). -/
theorem d4_mod_shift (a q X j : Nat) (hlt : a + 3^q * (X % 3^j) < 3^(q+j)) :
    (a + 3^q * X) % 3^(q+j) = a + 3^q * (X % 3^j) := by
  have hpow : 3^(q + j) = 3^q * 3^j := Nat.pow_add 3 q j
  have hX : X = 3^j * (X / 3^j) + X % 3^j := (Nat.div_add_mod X (3^j)).symm
  have hmul : 3^q * (3^j * (X / 3^j) + X % 3^j) = 3^(q+j) * (X / 3^j) + 3^q * (X % 3^j) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← hpow]
  have harg : a + (3^(q+j) * (X / 3^j) + 3^q * (X % 3^j)) = (a + 3^q * (X % 3^j)) + 3^(q+j) * (X / 3^j) := by omega
  calc (a + 3^q * X) % 3^(q+j) = (a + 3^q * (3^j * (X / 3^j) + X % 3^j)) % 3^(q+j) :=
          congrArg (fun t => (a + 3^q * t) % 3^(q+j)) hX
    _ = ((a + 3^q * (X % 3^j)) + 3^(q+j) * (X / 3^j)) % 3^(q+j) := by rw [hmul, harg]
    _ = (a + 3^q * (X % 3^j)) % 3^(q+j) := by rw [Nat.add_mul_mod_self_left]
    _ = a + 3^q * (X % 3^j) := Nat.mod_eq_of_lt hlt

/-- Division split: with `4 * r = 3^j * Q + ρ` and `4 * a + 3^q * ρ < 3^(q+j)` the quotient of `4 * (a + 3^q * r)`
by `3^(q+j)` is `Q`.
LABEL: NEW (core). -/
theorem d4_div_split (a q j r Q ρ : Nat) (hr : 4 * r = 3^j * Q + ρ)
    (hlt : 4 * a + 3^q * ρ < 3^(q + j)) : 4 * (a + 3^q * r) / 3^(q + j) = Q := by
  have hpow : 3^(q + j) = 3^q * 3^j := Nat.pow_add 3 q j
  have hid : 4 * (a + 3^q * r) = 3^(q+j) * Q + (4 * a + 3^q * ρ) := by
    calc 4 * (a + 3^q * r) = 4 * a + 4 * (3^q * r) := by rw [Nat.mul_add]
      _ = 4 * a + 3^q * (4 * r) := by rw [Nat.mul_left_comm 4 (3^q) r]
      _ = 4 * a + 3^q * (3^j * Q + ρ) := by rw [hr]
      _ = 4 * a + (3^q * 3^j * Q + 3^q * ρ) := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3^(q+j) * Q + (4 * a + 3^q * ρ) := by rw [hpow]; omega
  rw [hid, Nat.add_comm (3^(q+j) * Q) (4 * a + 3^q * ρ),
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : (3:Nat) > 0)),
    Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- Carry shift (`q ≥ 2`): the `× 4` carry chain of `a + 3^q * X` on rows `≥ q` is the seed-zero chain on `X`
whenever `4 * a < 3^q`.
LABEL: NEW (core). -/
theorem d4_carry_shift (a q X j : Nat) (h4 : 4 * a < 3^q) (ha : a < 3^q) :
    gstCarry (a + 3^q * X) (q + j) = gstCarry X j := by
  unfold gstCarry
  have hpow : 3^(q + j) = 3^q * 3^j := Nat.pow_add 3 q j
  have hr : X % 3^j < 3^j := Nat.mod_lt X (Nat.pow_pos (by decide : (3:Nat) > 0))
  have hq : 3^q * (X % 3^j) + 3^q ≤ 3^q * 3^j := by
    have hq' : 3^q * (X % 3^j + 1) ≤ 3^q * 3^j := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hq'
    omega
  have hlt : a + 3^q * (X % 3^j) < 3^(q+j) := by rw [hpow]; omega
  rw [d4_mod_shift a q X j hlt]
  have hrho : 4 * (X % 3^j) % 3^j < 3^j := Nat.mod_lt _ (Nat.pow_pos (by decide : (3:Nat) > 0))
  have hq2 : 3^q * (4 * (X % 3^j) % 3^j) + 3^q ≤ 3^q * 3^j := by
    have hq2' : 3^q * (4 * (X % 3^j) % 3^j + 1) ≤ 3^q * 3^j := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hq2'
    omega
  have hlt2 : 4 * a + 3^q * (4 * (X % 3^j) % 3^j) < 3^(q+j) := by rw [hpow]; omega
  rw [d4_div_split a q j (X % 3^j) ((4 * (X % 3^j)) / 3^j) (4 * (X % 3^j) % 3^j)
    (Nat.div_add_mod (4 * (X % 3^j)) (3^j)).symm hlt2]

/-- True carry projection at level zero (`k ≥ 2`): the incoming `× 4` carry of the true parent at row `k` is
`floor(4 / 3^k) = 0`; the chain on rows `≥ k` is the seed-zero chain on `4 * Nav k m`.
LABEL: NEW (carry half of the `s = 0` projection law). -/
theorem d4_true_carry (k m j : Nat) (hk : 2 ≤ k) :
    gstCarry (gstNavigationConstant 0 (1 + 3^k * m)) (k + j) = gstCarry (4 * gstNavigationConstant k m) j := by
  have h9 : (9 : Nat) ≤ 3^k := by
    have h := Nat.pow_le_pow_right (by decide : (3:Nat) > 0) (show 2 ≤ k from hk)
    have h9' : (3^2 : Nat) = 9 := by decide
    omega
  rw [d4_nav_zero_split k m (by omega), d4_carry_shift 1 k _ j (by omega) (d4_one_lt_pow k (by omega))]

/-- **THE LEVEL-ZERO Ω∞ STATE IS THE TRUE PARENT ORBIT EXACTLY WHEN `k ≥ 4`.** For `k ≥ 4` the parent digit and
carry of `gstOmega 0 k m j` are row `k + j` of the true parent `Nav 0 (1 + 3^k m)` — the `s = 0`, `k ≥ 4`
instance of the projection law L6925 (which the repository states for `s ≥ 1` only).
LABEL: NEW (the `s = 0`, `k ≥ 4` instance of the projection law L6925). -/
theorem d4_omega_zero_is_parent (k m j : Nat) (hk : 4 ≤ k) :
    (gstOmega 0 k m j).parentDigit = gstDigit (gstNavigationConstant 0 (1 + 3^k * m)) (k + j) ∧
      (gstOmega 0 k m j).parentCarry = gstCarry (gstNavigationConstant 0 (1 + 3^k * m)) (k + j) := by
  obtain ⟨hd, hc⟩ := d4_omega_zero_parent k m j
  have h81 := d4_pow_three_ge_eighty_one k hk
  have h7 : (7 : Nat) < 3^k := by omega
  have h28 : 4 * (7 : Nat) < 3^k := by omega
  rw [Nat.div_eq_of_lt h7, Nat.zero_add] at hd
  rw [Nat.div_eq_of_lt h7, Nat.mod_eq_of_lt h7, Nat.div_eq_of_lt h28, Nat.zero_add] at hc
  rw [d4_true_digit k m j (by omega)]
  refine ⟨hd, ?_⟩
  rw [d4_true_carry k m j (by omega), hc]
  unfold gstAffineMulCarry gstCarry
  rw [Nat.zero_add]

/-- At `k = 2` the repository's seed is three while the true parent's incoming carry at row two is zero
(so `gstOmega 0 2 m` is not the parent orbit).
LABEL: NEW (necessity: the repository's `gstOmega 0 2 m` is not the parent orbit). -/
theorem d4_seed_mismatch_two (m : Nat) :
    (gstOmega 0 2 m 0).parentCarry = 3 ∧ gstCarry (gstNavigationConstant 0 (1 + 3^2 * m)) 2 = 0 := by
  obtain ⟨_, hc⟩ := d4_omega_zero_parent 2 m 0
  have h9 : (3^2 : Nat) = 9 := by decide
  rw [hc]
  constructor
  · unfold gstAffineMulCarry
    rw [h9]
    simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one]
  · rw [d4_nav_zero_split 2 m (by decide), h9]
    unfold gstCarry
    rw [h9, Nat.add_mul_mod_self_left] <;> decide

/-- At `k = 3` the repository's seed is one while the true parent's incoming carry at row three is zero.
LABEL: NEW (necessity: the repository's `gstOmega 0 3 m` is not the parent orbit). -/
theorem d4_seed_mismatch_three (m : Nat) :
    (gstOmega 0 3 m 0).parentCarry = 1 ∧ gstCarry (gstNavigationConstant 0 (1 + 3^3 * m)) 3 = 0 := by
  obtain ⟨_, hc⟩ := d4_omega_zero_parent 3 m 0
  have h27 : (3^3 : Nat) = 27 := by decide
  rw [hc]
  constructor
  · unfold gstAffineMulCarry
    rw [h27]
    simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one]
  · rw [d4_nav_zero_split 3 m (by decide), h27]
    unfold gstCarry
    rw [h27, Nat.add_mul_mod_self_left] <;> decide

/-- At `k = 1` the repository's word `2 + 4 * Nav 1 m` differs from the true word `4 * Nav 1 m` at row zero for
every `m` (the offsets differ by `2 ≢ 0 (mod 3)`).
LABEL: NEW (necessity: the repository's `gstOmega 0 1 m` is not the parent orbit). -/
theorem d4_word_mismatch_one (m : Nat) :
    (gstOmega 0 1 m 0).parentDigit ≠ gstDigit (gstNavigationConstant 0 (1 + 3^1 * m)) 1 := by
  obtain ⟨hd, _⟩ := d4_omega_zero_parent 1 m 0
  rw [hd, d4_true_digit 1 m 0 (by decide)]
  unfold gstDigit
  rw [Nat.pow_zero, Nat.div_one]
  have hmod := gst_navigation_constant_mod3_allS 1 m (by decide)
  have e2 : (7 : Nat) / 3 = 2 := by decide
  rw [show (3 : Nat) ^ 1 = 3 by decide, e2]
  intro h
  have hlt : m % 3 < 3 := Nat.mod_lt _ (by decide)
  have hmod' : gstNavigationConstant 1 m % 3 = m % 3 := hmod
  omega


/-! ## §3 PA₀: the level-zero analogues of the forcing law -/

/-- **PA₀, EXACT BRIDGE.** `4^(1 + 3m)` is Cantorian iff no row of `4 * Nav 1 m` is two (rows zero and one of the
power are `11`).
LABEL: NEW (PA₀, exact bridge). -/
theorem d4_pa_zero_bridge (m : Nat) :
    CantorianPower (1 + 3 * m) ↔ ∀ j, gstDigit (4 * gstNavigationConstant 1 m) j ≠ 2 := by
  have hs : 4 ^ (1 + 3 * m) = 4 + 3 ^ (1 + 1) * (4 * gstNavigationConstant 1 m) := by
    simpa only [Nat.pow_one] using d4_sheet_power 1 m (by decide)
  constructor
  · intro hC j
    have hd : gstDigit (4^(1 + 3 * m)) ((1 + 1) + j) ≠ 2 :=
      op114_pa_digit_ne_two_of_no_two _ _ (cantorian_no_two _ hC)
    rw [hs, d4_digit_shift 4 (1 + 1) _ j (d4_four_lt_pow _ (by decide))] at hd
    exact hd
  · intro h p hp hd
    have hd' : gstDigit (4^(1 + 3 * m)) p = 2 := hd
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · have hp1 : p = 1 := by omega
      subst hp1
      rw [hs] at hd'
      unfold gstDigit at hd'
      have h9 : (3^(1+1) : Nat) = 9 := by decide
      rw [h9, show (3 : Nat) ^ 1 = 3 by decide] at hd'
      have hr1 : (4 + 9 * (4 * gstNavigationConstant 1 m)) / 3 % 3 = 1 := by omega
      rw [hr1] at hd'
      exact absurd hd' (by decide)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp2
      rw [hs, d4_digit_shift 4 (1 + 1) _ j (d4_four_lt_pow _ (by decide))] at hd'
      exact h j hd'

/-- **PA₀ (complete-bad form).** A Cantorian sheet-zero exponent `1 + 3m` makes the level-one Navigation constant
`Nav 1 m` — the CHILD of the chart `(0,1,m)` — a complete bad trace.  The gate form of level zero lives on
`Nav 1 m`, not on the repository's `gstOmega 0 1 m` (whose word is `2 + 4 * Nav 1 m`).
LABEL: NEW (PA₀, complete-bad form). -/
theorem d4_pa_zero_complete_bad (m : Nat) (hC : CantorianPower (1 + 3 * m)) :
    GSTCompleteBadTrace (gstNavigationConstant 1 m) := by
  apply gst_complete_bad_of_no_navigation
  intro hw
  obtain ⟨p, hp⟩ := d4_digit_two_of_witness (gstNavigationConstant 1 m) hw
  exact (d4_pa_zero_bridge m).1 hC p hp

/-- **PA₀ (Ω∞ form, `k ≥ 4`).** A Cantorian exponent `1 + 3^k * m` (`k ≥ 4`) makes the level-zero Ω∞ orbit
`(0,k,m)` complete-bad — exactly the range where the repository's level-zero state is the true parent orbit.
LABEL: NEW (PA₀, Ω∞ form for `k ≥ 4`). -/
theorem d4_pa_zero_omega (k m : Nat) (hk : 4 ≤ k) (hC : CantorianPower (1 + 3^k * m)) :
    GSTOmegaInfiniteBadTrace 0 k m := by
  intro j
  have hq : ∀ p, 1 ≤ p → gstDigit (4^(1 + 3^k * m)) p ≠ 2 := fun p _ =>
    op114_pa_digit_ne_two_of_no_two _ p (cantorian_no_two _ hC)
  have hd : gstDigit (4 * gstNavigationConstant k m) j ≠ 2 := by
    have hj := hq (k + 1 + j) (by omega)
    rw [d4_sheet_power k m (by omega), d4_digit_shift 4 (k + 1) _ j (d4_four_lt_pow _ (by omega))] at hj
    exact hj
  obtain ⟨hdp, _⟩ := d4_omega_zero_is_parent k m j hk
  show GSTOmegaGatePolynomial (gstOmega 0 k m j) ≠ 0
  intro h0
  have hg := (gst_omega_gate_polynomial_zero_iff _).1 h0
  rw [hdp, d4_true_digit k m j (by omega)] at hg
  exact hd hg.1


/-! ## §4 The level-zero bridge: a parent witness kills the sheet-zero exponent -/

/-- **THE LEVEL-ZERO BRIDGE (witness form).** A Navigation witness of `Nav s b` (`s ≥ 1`, any `b`) is a digit two of
the sheet-zero exponent `1 + 3^s * b`: the Happy-Gate digit two survives `× 4` and sits at row `≥ s+1 ≥ 2` of
`4^(1 + 3^s * b)`.  Equivalently: `CantorianPower (1 + 3^s * b)` forbids the parent witness (PA₀ in parent form).
LABEL: NEW (THE LEVEL-ZERO BRIDGE, witness form). -/
theorem d4_not_cantorian_sheet_of_witness (s b : Nat) (hs : 1 ≤ s)
    (h : GSTNavigationWitness (gstNavigationConstant s b)) : ¬ CantorianPower (1 + 3^s * b) := by
  obtain ⟨p, hd⟩ := d4_digit_two_of_witness _ h
  apply d4_not_cantorian_of_digit (1 + 3^s * b) (s + 1 + p)
  rw [d4_sheet_power s b hs]
  have hr : s + 1 + p = (s + 1) + p := by omega
  rw [hr, d4_digit_shift 4 (s + 1) _ p (d4_four_lt_pow _ (by omega))]
  exact hd

/-- **PA₀ (parent form, the contrapositive reading).** A Navigation witness of any `Nav s b` (`s ≥ 1`) kills the
sheet-zero exponent `1 + 3^s * b` (L11017 keeps row zero of `Nav s (1 + 3^k m)` at `1`, so the witness row is
positive and the digit two survives `× 4`).
LABEL: NEW (PA₀, parent form). -/
theorem d4_pa_zero_parent (s k m : Nat) (hs : 1 ≤ s) (_hk : 1 ≤ k)
    (hC : CantorianPower (1 + 3^s * (1 + 3^k * m))) :
    ¬ GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) :=
  fun h => d4_not_cantorian_sheet_of_witness _ _ hs h hC


/-- **EVERY RESIDUAL PARENT IS WITNESSED UNDER (R)**: open origins through the termination law (which pays its own
child-witness hypothesis, SZ1), closed origins through the repository's closed-origin witness (L5988).
LABEL: NEW (composition: L7058 × L6973 × SZ1's R → child witnesses × L5988). -/
theorem d4_parent_witness_of_termination (hT : GSTResidualOmegaTermination) :
    ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
      GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) := by
  intro s k m hs hk hm hm3
  by_cases hclosed : GSTOriginClosed s k (m % 3)
  · exact gst_navigation_constant_origin_closed_witness s k m (m % 3) hs hm hm3 rfl hclosed
  · have hw : GSTNavigationWitness (gstNavigationConstant (s + k) m) :=
      sz1_termination_to_child_witness hT s k m hs hk hm hm3 hclosed
    have hbad := hT s k m hs hk hm hm3 hclosed hw
    have hex : ∃ j, GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := by
      apply Classical.byContradiction
      intro h
      exact hbad (fun j h0 => h ⟨j, h0⟩)
    exact gst_omega_gate_zero_closes_parent s k m hs hex

/-- **(R) PAYS THE TRIT-ONE SHEET-ZERO EXPONENTS**: under residual termination no exponent
`1 + 3^s * (1 + 3^k * m)` (`s, k, m ≥ 1`, `3 ∤ m`) is Cantorian.
LABEL: NEW (R pays the trit-one sheet-zero exponents). -/
theorem d4_trit_one_sheet_of_termination (hT : GSTResidualOmegaTermination) :
    ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
      ¬ CantorianPower (1 + 3^s * (1 + 3^k * m)) :=
  fun s k m hs hk hm hm3 =>
    d4_not_cantorian_sheet_of_witness _ _ hs (d4_parent_witness_of_termination hT s k m hs hk hm hm3)

/-- THE DEAD SHEET-ZERO SUBCLASS (unconditional): for `n ≡ 2 (mod 3)` row `i+2` of `4^(1 + 3^(i+1) * n)` is two
(row zero of `4 * Nav (i+1) n` is the output of the cell `(0, 2)`; L11017 `Nav t n % 3 = n % 3`).
LABEL: NEW (the dead sheet-zero subclass). -/
theorem d4_not_cantorian_sheet_two (i n : Nat) (hn : n % 3 = 2) :
    ¬ CantorianPower (1 + 3^(i+1) * n) := by
  apply d4_not_cantorian_of_digit (1 + 3^(i+1) * n) (i + 1 + 1 + 0)
  rw [d4_sheet_power (i+1) n (by omega)]
  have hr : i + 1 + 1 + 0 = (i + 1 + 1) + 0 := by omega
  rw [hr, d4_digit_shift 4 (i + 1 + 1) _ 0 (d4_four_lt_pow _ (by omega))]
  rw [d4_four_mul_digit_zero, gst_navigation_constant_mod3_allS (i+1) n (by omega), hn]

/-! ## §5 The master statement: residual termination alone implies the target -/

/-- **(R) PAYS THE SHEET-ZERO PIECE.** `my9SheetZero` is a theorem of residual termination: write `K = 1 + 3n`,
`n = 3^i * n_i` with `3 ∤ n_i`; `n_i ≡ 2` is dead (row `i+2`), `n_i = 1` is a unit origin (`s = i+1 ≥ 2`, L5880),
and `n_i = 1 + 3w`, `w ≥ 1`, is the trit-one sheet-zero exponent of the residual chart `(i+1, 1 + v_3(w), ·)`.
LABEL: NEW (R PAYS THE SHEET-ZERO PIECE). -/
theorem d4_sheet_zero_of_termination (hT : GSTResidualOmegaTermination) : my9SheetZero := by
  rw [sz1_sheet_zero_iff_trit_one_class]
  intro K hK h1 hC
  have hdiv : 3 * (K / 3) + K % 3 = K := Nat.div_add_mod K 3
  have hKeq : K = 1 + 3 * (K / 3) := by omega
  have hn2 : 2 ≤ K / 3 := by omega
  obtain ⟨i, n, hn1, hn3, heq⟩ := d4_exists_origin (K / 3) (by omega)
  have hexp : 3^(i+1) * n = 3 * (3^i * n) := by
    rw [Nat.pow_succ]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have hK2 : K = 1 + 3^(i+1) * n := by omega
  rw [hK2] at hC
  by_cases h2 : n % 3 = 2
  · exact d4_not_cantorian_sheet_two i n h2 hC
  · have h1' : n % 3 = 1 := by
      have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    have hnd : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
    by_cases hw : n / 3 = 0
    · have hn1' : n = 1 := by omega
      have hi : 1 ≤ i := by
        by_cases hi0 : i = 0
        · rw [hi0, hn1'] at hK2
          have h3 : (3^(0+1) * 1 : Nat) = 3 := by decide
          rw [h3] at hK2
          omega
        · omega
      rw [hn1'] at hC
      exact d4_not_cantorian_sheet_of_witness _ _ (by omega) (gst_navigation_constant_one_witness_all _ (by omega)) hC
    · obtain ⟨i', m, hm, hm3, heq'⟩ := d4_exists_origin (n / 3) (by omega)
      have hexp' : 3^(i'+1) * m = 3 * (3^i' * m) := by
        rw [Nat.pow_succ]
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      have hn_eq : n = 1 + 3^(i'+1) * m := by omega
      rw [hn_eq] at hC
      exact d4_trit_one_sheet_of_termination hT (i + 1) (i' + 1) m (by omega) (by omega) hm hm3 hC

/-- **MASTER THEOREM: residual termination alone implies the target.** The charted piece is SZ1's `R → C`; the
sheet-zero piece is `d4_sheet_zero_of_termination`.
LABEL: NEW (MASTER THEOREM). -/
theorem d4_target_of_termination (hT : GSTResidualOmegaTermination) : sz1Target :=
  op114_sz1_master.2 ⟨d4_sheet_zero_of_termination hT, sz1_charted_of_termination hT⟩

/-- The master equivalence (RESTATEMENT of SZ1's `op114_sz1_master`): the target splits into the sheet-zero and the
charted piece; both are theorems of residual termination.
LABEL: RESTATEMENT of SZ1 `op114_sz1_master`. -/
theorem d4_target_iff_sheet_zero_and_charged : sz1Target ↔ my9SheetZero ∧ my9ChartedTarget :=
  op114_sz1_master

/-- Under (R) the two pieces of the target are both paid; no level-zero descent is an ingredient.
LABEL: NEW (composition). -/
theorem d4_both_pieces_of_termination (hT : GSTResidualOmegaTermination) :
    my9SheetZero ∧ my9ChartedTarget :=
  ⟨d4_sheet_zero_of_termination hT, sz1_charted_of_termination hT⟩
/-! ## §6 REGEN₀,₁: the level-zero trit-one branch -/

/-- **NO LEVEL-ONE ORBIT IS BAD UNDER (R).** For `u ≥ 1` the parent `Nav 1 (1 + 3u)` is the parent of the residual
chart `(1, 1 + v_3(u), u / 3^v_3(u))`, so it is witnessed; by the projection law L6925 its Happy Gate is a zero of the
gate polynomial of the orbit `(1,1,u)`.
LABEL: NEW (R refutes the conclusion of REGEN₀,₁). -/
theorem d4_level_one_one_not_bad_of_termination (hT : GSTResidualOmegaTermination) (u : Nat) (hu : 1 ≤ u) :
    ¬ GSTOmegaInfiniteBadTrace 1 1 u := by
  obtain ⟨i, v, hv, hv3, heq⟩ := d4_exists_origin u hu
  have hw : GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 * u)) := by
    have h := d4_parent_witness_of_termination hT 1 (i + 1) v (by decide) (by omega) hv hv3
    have hexp : 3^(i+1) * v = 3 * (3^i * v) := by
      rw [Nat.pow_succ']
      exact Nat.mul_assoc 3 (3^i) v
    rw [hexp, ← heq] at h
    exact h
  obtain ⟨p, hd, hs⟩ := hw
  have hp1 : 1 ≤ p := by
    by_cases hp0 : p = 0
    · subst hp0
      have h0 := gst_navigation_constant_mod3_allS 1 (1 + 3 * u) (by decide)
      have hmod : (1 + 3 * u) % 3 = 1 := by omega
      rw [hmod] at h0
      unfold gstDigit at hd
      rw [Nat.pow_zero, Nat.div_one, h0] at hd
      exact absurd hd (by decide)
    · omega
  intro hbad
  apply hbad (p - 1)
  show GSTOmegaGatePolynomial (gstOmega 1 1 u (p - 1)) = 0
  apply (gst_omega_gate_polynomial_zero_iff _).2
  have hproj := gst_omega_parent_projection 1 1 u (p - 1) (by decide)
  rw [Nat.pow_one, show 1 + (p - 1) = p from by omega] at hproj
  rw [← hproj.1, ← hproj.2]
  exact ⟨hd, d4_carry_of_space _ _ hs⟩

/-- **UNDER (R), REGEN₀,₁ IS THE LEVEL-ZERO TRIT-ONE TERMINATION.** Since no orbit `(1,1,u)` is bad under (R), the
level-zero trit-one branch `ΩBad 0 1 (3u+1) → ΩBad 1 1 u` is equivalent to `∀ u ≥ 1, ¬ ΩBad 0 1 (3u+1)` — a statement
about the repository's level-zero words `2 + 4 * Nav 1 (3u+1)`, which are not the parent orbits of any power
(QW4's bridge L155 needs `1 ≤ s` and has no `s = 0` instance).
LABEL: NEW (REGEN₀,₁ under R). -/
theorem d4_regen_zero_one_iff_of_termination (hT : GSTResidualOmegaTermination) :
    (∀ u, 1 ≤ u → GSTOmegaInfiniteBadTrace 0 1 (3 * u + 1) → GSTOmegaInfiniteBadTrace 1 1 u) ↔
      (∀ u, 1 ≤ u → ¬ GSTOmegaInfiniteBadTrace 0 1 (3 * u + 1)) :=
  ⟨fun h u hu hbad => d4_level_one_one_not_bad_of_termination hT u hu (h u hu hbad),
   fun h u hu hbad => absurd hbad (h u hu)⟩

/-- REGEN₀,₁'s premise fails at `u = 1`: the level-zero orbit `(0,1,4)` has a Happy Gate at row one (kernel decide).
LABEL: NEW (kernel decide). -/
theorem d4_not_bad_zero_one_four : ¬ GSTOmegaInfiniteBadTrace 0 1 4 := by
  intro h
  have h1 := h 1
  have hp : (gstOmega 0 1 4 1).parentDigit = 2 ∧ (gstOmega 0 1 4 1).parentCarry = 0 := by
    obtain ⟨hd, hc⟩ := d4_omega_zero_parent 1 4 1
    rw [hd, hc]
    simp only [gstAffineMulCarry, Nat.pow_one]
    decide
  apply h1
  show GSTOmegaGatePolynomial (gstOmega 0 1 4 1) = 0
  unfold GSTOmegaGatePolynomial
  rw [hp.1, hp.2]
  decide

/-- REGEN₀,₁'s premise fails at `u = 2`: the level-zero orbit `(0,1,7)` has a Happy Gate at row four.
LABEL: NEW (kernel decide). -/
theorem d4_not_bad_zero_one_seven : ¬ GSTOmegaInfiniteBadTrace 0 1 7 := by
  intro h
  have h4 := h 4
  have hp : (gstOmega 0 1 7 4).parentDigit = 2 ∧ (gstOmega 0 1 7 4).parentCarry = 3 := by
    obtain ⟨hd, hc⟩ := d4_omega_zero_parent 1 7 4
    rw [hd, hc]
    simp only [gstAffineMulCarry, Nat.pow_one]
    decide
  apply h4
  show GSTOmegaGatePolynomial (gstOmega 0 1 7 4) = 0
  unfold GSTOmegaGatePolynomial
  rw [hp.1, hp.2]
  decide

/-- The level-zero orbit `(0,1,2)` — the exponent `K = 7` — IS complete-bad on the repository's level-zero word
`2 + 4 * Nav 1 2 = 1822 = 2111111₃` (its only digit-two row, six, carries one), although `4^7` is loud: the
repository's level-zero state is not a quietness certificate.
LABEL: NEW (kernel decide). -/
theorem d4_bad_zero_one_two : GSTOmegaInfiniteBadTrace 0 1 2 ∧ ¬ CantorianPower 7 := by
  have hX : 7 / 3^1 + 4 * gstNavigationConstant 1 2 = 1822 := by decide
  refine ⟨?_, d4_not_cantorian_of_digit 7 2 (by decide)⟩
  intro j
  show GSTOmegaGatePolynomial (gstOmega 0 1 2 j) ≠ 0
  obtain ⟨hd, hc⟩ := d4_omega_zero_parent 1 2 j
  by_cases hj : j ≤ 8
  · have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · unfold GSTOmegaGatePolynomial
        rw [hd, hc]
        simp only [gstAffineMulCarry, Nat.pow_one]
        decide
  · have hj9 : 9 ≤ j := by omega
    have hz : gstDigit (7 / 3^1 + 4 * gstNavigationConstant 1 2) j = 0 := by
      rw [hX]
      unfold gstDigit
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1822 < 3^9)
        (Nat.pow_le_pow_right (by decide : (3:Nat) > 0) hj9)), Nat.zero_mod]
    intro h0
    have hg := (gst_omega_gate_polynomial_zero_iff _).1 h0
    rw [hd, hz] at hg
    exact absurd hg.1 (by decide)

#print axioms d4_digit_shift
#print axioms d4_four_mul_digit_zero
#print axioms d4_not_cantorian_of_digit
#print axioms d4_sheet_power
#print axioms d4_carry_of_space
#print axioms d4_digit_two_of_witness
#print axioms d4_exists_origin
#print axioms d4_c_zero
#print axioms d4_pow_three_ge_eighty_one
#print axioms d4_omega_zero_iff_seeded
#print axioms d4_omega_zero_one
#print axioms d4_omega_zero_two
#print axioms d4_omega_zero_three
#print axioms d4_omega_zero_k_ge_four
#print axioms d4_omega_zero_parent
#print axioms d4_nav_zero_split
#print axioms d4_one_lt_pow
#print axioms d4_true_digit
#print axioms d4_mod_shift
#print axioms d4_div_split
#print axioms d4_carry_shift
#print axioms d4_true_carry
#print axioms d4_omega_zero_is_parent
#print axioms d4_seed_mismatch_two
#print axioms d4_seed_mismatch_three
#print axioms d4_word_mismatch_one
#print axioms d4_pa_zero_bridge
#print axioms d4_pa_zero_complete_bad
#print axioms d4_pa_zero_omega
#print axioms d4_four_lt_pow
#print axioms d4_not_cantorian_sheet_of_witness
#print axioms d4_pa_zero_parent
#print axioms d4_parent_witness_of_termination
#print axioms d4_trit_one_sheet_of_termination
#print axioms d4_not_cantorian_sheet_two
#print axioms d4_sheet_zero_of_termination
#print axioms d4_target_of_termination
#print axioms d4_target_iff_sheet_zero_and_charged
#print axioms d4_both_pieces_of_termination
#print axioms d4_level_one_one_not_bad_of_termination
#print axioms d4_regen_zero_one_iff_of_termination
#print axioms d4_not_bad_zero_one_four
#print axioms d4_not_bad_zero_one_seven
#print axioms d4_bad_zero_one_two
