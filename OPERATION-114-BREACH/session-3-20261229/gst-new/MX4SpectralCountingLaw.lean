-- Operation 114, seat MX4 (alien builder: Boss's unexecuted move 4 -- THE SPECTRAL LAW rho ~ 2.48 < 3 AS A COUNTING LAW):
-- THE DODGING-CLASS COUNTING LAW, ITS COMPARISON LAWS, ITS GROWTH BOUNDS AND THE EXCEPTION SET.
-- Repository mathematics only: ErdosTernary2.lean (the monolith: the GST graph L4766-L5110), the direct-residue
-- file (the exponent trie: pow4_scaled_mod_next L64), the Third Wave (its gate prefixBand / thirdWaveRow /
-- thirdWave L59-L67), the Ω-wave law's gate rows through S7OmegaObservedDigitLaw (the LTE cut row), S3's forced
-- rows, and the kernel-checked seat modules S4OdometerCutLaw (the exponent-trit odometer), PCDivisionCAmplificationLaw
-- (the quiet classes of the power) and PDDivisionDDecimationLaw (the Navigation-state survivor classes).
--
-- Object.  Boss's spectral law (modules/0035 L397-425): the graph-directed bad space has matrix
--   M = [1 1 0 0; 1 1 0 1; 1 0 1 1; 0 1 1 0]   (rows = carry 0,1,2,3; the digit-2 branches of carry 0 and 3 are
--   the Happy Gate and are absent), characteristic polynomial (lambda - 1)(lambda^3 - 2 lambda^2 - 2 lambda + 2),
--   Perron root rho ~ 2.48119 < 3, so "GST bad infinity is a strict thin invariant subspace of the full ternary
--   space".  The Third Wave header (GSTFourPowerThirdWave.lean L41-44) reads it on the exponent trie: "the set of
--   exponent classes dodging every gate grows geometrically at rate ~ 2.48 per level against 3 per level of the
--   trie, and the measured exception set is exactly {0, 1, 2, 3, 4, 7}".
--   This file turns that into exact laws on the repository's own predicates.  A class `a` mod `3^(s+1)` DODGES
--   level `s` when no row `1..s+1` of `4^a` is a Third-Wave gate (a digit-two whose prefix lies in the outer
--   quarter bands = a Happy Gate = a digit-two vertex with carry 0 or 3 = GSTNavigationWitness).
--   * THE GATE IS THE HAPPY GATE (§0): thirdWaveRow K p <-> digit 2 and carry in {0,3}; thirdWave K <->
--     GSTNavigationWitness (4^K).  The rows of `4^a` are periodic in the exponent (the trie).
--   * THE DODGING CLASSES (§1-§2): the class list of every level, its membership and nodup-ness; the exact counts
--     at levels 0..6 by kernel evaluation of the repository's decidable gate (3, 7, 18, 44, 110, 272, 676).
--   * THE LIFT LAW (§3): which classes are lost at each level and why: the three lifts `a + 3^(s+1) t` of a
--     dodging class differ only in row `s+2`, whose digit is the odometer `(d + t) % 3` (S4); exactly one lift
--     carries the digit 2 there, and it is a gate exactly when the carry entering row `s+2` is 0 or 3.  So a class
--     in carry state 0 or 3 keeps TWO lifts, a class in state 1 or 2 keeps THREE.
--   * THE COUNTING LAW (§4): the state-resolved count vector n(s) (dodging classes of level s by the carry entering
--     the next row) obeys n(s+1) = M^T n(s) with n(0) = (1,1,0,1); hence the number of dodging classes is
--     sum_j (M^(s+1))_{1j}.  Two times the level-s count <= the level-(s+1) count <= three times it.
--   * THE SPECTRAL BOUNDS (§5): the weight certificate w = (10,15,15,12) gives 2 w(M) <= 5 w, hence
--     10 * 2^s * |classes s| <= 37 * 5^s: the dodging classes grow at most like (5/2)^s -- strictly below the 3 of
--     the trie (Boss's rho < 3), and NOT at most like 2^s (the ratio exceeds 2 at every level 0..6: §2).
--   * THE COMPARISON LAWS (§6): PC's quiet classes are dodging classes and number 2^(s+1) (the same count as PD's
--     Navigation-state survivors), so 2^(s+1) < |dodging classes s| <= 3^(s+1); the gap is the set of classes
--     whose digit two sits at carry 1 or 2.
--   * THE GATE ROWS (§7) and THE EXCEPTION SET (§8): S7's cut-row gate and S3's forced rows read as kills and as
--     dodging digit-twos on the power's own rows; each of 0, 1, 2, 3, 4, 7 is an exception (no gate at any row),
--     no exponent 8..500 is, and the universal statement is exactly the direct-existence law (not proved here).
--
-- Tactics: core Lean only (exact, refine, intro, rcases/obtain, by_cases, rw, simp only with core lemmas, omega,
-- decide on closed numerals and on the repository's decidable gate).  No sorry / admit / axiom / native_decide /
-- set_option.
import ErdosTernary2
import GSTFourPowerDirectResidue
import GSTFourPowerThirdWave
import S4OdometerCutLaw
import PCDivisionCAmplificationLaw
import PDDivisionDDecimationLaw
import S3ResidueNavigationLaw
import S7OmegaObservedDigitLaw

/-! ## 0. The repository's gate is the Happy Gate -/

/-- The monolith's two copies of the digit agree. -/
theorem mx4_digitS_eq (R p : Nat) : gstDigitS R p = gstDigit R p := rfl

/-- The direct-residue copy of the digit (the one the Third Wave unfolds) is the GST digit. -/
theorem mx4_digit3_eq (R p : Nat) : GSTFourPowerDirectResidue.digit3 R p = gstDigit R p := rfl

/-- The seven-axis copy of the x4 carry is the GST carry. -/
theorem mx4_carry4_eq (R p : Nat) : GSTCanonicalSevenAxisBridge.carry4 R p = gstCarry R p := rfl

theorem mx4_pow3_pos (p : Nat) : 0 < 3 ^ p := Nat.pow_pos (by decide : 0 < 3)

/-- **THE BAND IS THE CARRY SET {0, 3}.**  The outer quarter bands of the prefix are the NULL and GST+ spaces:
`prefixBand K p` holds exactly when the carry entering row `p` of `4^K` is `0` or `3`. -/
theorem mx4_band_iff (K p : Nat) (hp : 1 ≤ p) :
    GSTFourPowerThirdWave.prefixBand K p ↔ (gstCarry (4 ^ K) p = 0 ∨ gstCarry (4 ^ K) p = 3) := by
  have hpos : 0 < 3 ^ p := mx4_pow3_pos p
  have h4 := gstCarry_lt_four (4 ^ K) p hp
  have hq : gstCarry (4 ^ K) p = 4 * (4 ^ K % 3 ^ p) / 3 ^ p := rfl
  constructor
  · intro h
    rcases h with h | h
    · refine Or.inl ?_
      rw [hq, Nat.div_eq_zero_iff]
      exact Or.inr h
    · refine Or.inr ?_
      have h3 : 3 ≤ gstCarry (4 ^ K) p := by
        rw [hq]
        exact (Nat.le_div_iff_mul_le hpos).2 h
      rw [hq] at h4
      omega
  · intro h
    rcases h with h | h
    · refine Or.inl ?_
      rw [hq, Nat.div_eq_zero_iff] at h
      rcases h with e | e
      · exact absurd e (Nat.pos_iff_ne_zero.1 hpos)
      · exact e
    · refine Or.inr ?_
      have h3 : 3 ≤ gstCarry (4 ^ K) p := by rw [h]; exact Nat.le_refl 3
      rw [hq] at h3
      exact (Nat.le_div_iff_mul_le hpos).1 h3

/-- **THE THIRD-WAVE GATE IS THE HAPPY GATE.**  `thirdWaveRow K p` is a digit-two vertex of `4^K` whose carry is
`0` (NULL) or `3` (GST+): exactly the Happy Gate of modules/0035 L151-157. -/
theorem mx4_gate_iff (K p : Nat) (hp : 1 ≤ p) :
    GSTFourPowerThirdWave.thirdWaveRow K p ↔
      gstDigit (4 ^ K) p = 2 ∧ (gstCarry (4 ^ K) p = 0 ∨ gstCarry (4 ^ K) p = 3) := by
  unfold GSTFourPowerThirdWave.thirdWaveRow
  rw [mx4_digit3_eq]
  exact ⟨fun h => ⟨h.1, (mx4_band_iff K p hp).1 h.2⟩, fun h => ⟨h.1, (mx4_band_iff K p hp).2 h.2⟩⟩

theorem mx4_row_zero (K : Nat) : gstDigit (4 ^ K) 0 = 1 := by
  unfold gstDigit
  rw [Nat.pow_zero, Nat.div_one, GSTFourPowerDirectResidue.pow4_mod3_one]

/-- **THE THIRD WAVE IS THE NAVIGATION WITNESS OF THE POWER.**  `thirdWave K` (some row gate at a row `>= 1`)
holds exactly when `4^K` has a Happy Gate at some row: row 0 carries the digit 1 and is never a gate. -/
theorem mx4_witness_iff_thirdWave (K : Nat) :
    GSTNavigationWitness (4 ^ K) ↔ GSTFourPowerThirdWave.thirdWave K := by
  constructor
  · intro h
    obtain ⟨p, hd, hs⟩ := h
    have hp : 1 ≤ p := by
      rcases Nat.lt_or_ge p 1 with h0 | h0
      · have hp0 : p = 0 := by omega
        have h1 : gstDigit (4 ^ K) 0 = 1 := mx4_row_zero K
        rw [hp0] at hd
        rw [h1] at hd
        exact absurd hd (by decide)
      · exact h0
    refine ⟨p, hp, hd, (mx4_band_iff K p hp).2 ?_⟩
    unfold gstSpaceAt at hs
    rcases hs with e | e
    · by_cases h0 : gstCarry (4 ^ K) p = 0
      · rw [if_pos h0] at e; exact absurd e (by decide)
      · rw [if_neg h0] at e
        by_cases h3 : gstCarry (4 ^ K) p = 3
        · rw [if_pos h3] at e; exact Or.inr h3
        · rw [if_neg h3] at e; exact absurd e (by decide)
    · by_cases h0 : gstCarry (4 ^ K) p = 0
      · exact Or.inl h0
      · rw [if_neg h0] at e
        by_cases h3 : gstCarry (4 ^ K) p = 3
        · rw [if_pos h3] at e; exact absurd e (by decide)
        · rw [if_neg h3] at e; exact absurd e (by decide)
  · intro h
    obtain ⟨p, hp, hg⟩ := h
    obtain ⟨hd, hc⟩ := (mx4_gate_iff K p hp).1 hg
    refine ⟨p, hd, ?_⟩
    rcases hc with e | e
    · exact Or.inr (by unfold gstSpaceAt; rw [if_pos e])
    · exact Or.inl (by unfold gstSpaceAt; rw [if_neg (by rw [e]; exact (by decide : (3 : Nat) ≠ 0)), if_pos e])

/-! ## 1. The trie: rows and carries of `4^K` below a cut depend on the exponent class only -/

/-- A residue modulo `3^q` determines the residue modulo `3^p` for `p <= q`. -/
theorem mx4_mod_mod (x p q : Nat) (hp : p ≤ q) : x % 3 ^ q % 3 ^ p = x % 3 ^ p := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    have : p = 0 := by omega
    subst this
    rw [Nat.pow_zero]
    exact (Nat.mod_one _).trans (Nat.mod_one _).symm
  · exact Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 3 (by omega : p ≤ q))

/-- **THE TRIE (repository: `pow4_scaled_mod_next`).**  The residue of `4^(m + 3^q * t)` below the cut `q` is the
residue of `4^m`: `4^(3^q * u)` is `1` modulo `3^(q+1)`. -/
theorem mx4_pow_res_periodic (q m t : Nat) : 4 ^ (m + 3 ^ q * t) % 3 ^ q = 4 ^ m % 3 ^ q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    rw [Nat.pow_zero]
    exact (Nat.mod_one _).trans (Nat.mod_one _).symm
  · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have h1 : 3 ^ (q + 1) * t = 3 ^ q * (3 * t) := by
      rw [Nat.pow_succ]
      exact Nat.mul_assoc (3 ^ q) 3 t
    rw [Nat.pow_add, Nat.mul_mod, h1, GSTFourPowerDirectResidue.pow4_scaled_mod_next q (3 * t), Nat.mul_one,
      Nat.mod_mod]

/-- **CARRY PERIODICITY.**  A carry at a row `p <= q` of `4^(m + 3^q * t)` is the carry of `4^m`. -/
theorem mx4_carry_periodic (q m t p : Nat) (hp : p ≤ q) :
    gstCarry (4 ^ (m + 3 ^ q * t)) p = gstCarry (4 ^ m) p := by
  unfold gstCarry
  have h1 := mx4_mod_mod (4 ^ (m + 3 ^ q * t)) p q hp
  rw [mx4_pow_res_periodic] at h1
  have h2 := mx4_mod_mod (4 ^ m) p q hp
  rw [h2] at h1
  rw [← h1]

/-- **DIGIT PERIODICITY** (repository: PC `op114_pc_digit_periodicS`). -/
theorem mx4_digit_periodic (q m t p : Nat) (hp : p ≤ q) :
    gstDigit (4 ^ (m + 3 ^ q * t)) p = gstDigit (4 ^ m) p := by
  rw [← mx4_digitS_eq, op114_pc_digit_periodicS q m t p hp, mx4_digitS_eq]

/-- The row-0 band is void (every prefix lies in the low band modulo `3^0`). -/
theorem mx4_band_zero (K : Nat) : GSTFourPowerThirdWave.prefixBand K 0 := by
  unfold GSTFourPowerThirdWave.prefixBand
  rw [Nat.pow_zero, Nat.mod_one]
  exact Or.inl (by decide)

/-- **A GATE ROW IS A CLASS PROPERTY.**  Row `p <= q` of the gate predicate is unchanged by lifting the exponent
by a multiple of `3^q`. -/
theorem mx4_gate_periodic (q m t p : Nat) (hp : p ≤ q) :
    GSTFourPowerThirdWave.thirdWaveRow (m + 3 ^ q * t) p ↔ GSTFourPowerThirdWave.thirdWaveRow m p := by
  by_cases h1 : 1 ≤ p
  · rw [mx4_gate_iff (m + 3 ^ q * t) p h1, mx4_gate_iff m p h1, mx4_digit_periodic q m t p hp,
      mx4_carry_periodic q m t p hp]
  · have hp0 : p = 0 := by omega
    subst hp0
    constructor <;> intro h
    · rw [mx4_digit3_eq] at h
      exact ⟨by rw [mx4_digit3_eq, ← mx4_digit_periodic q m t 0 hp]; exact h.1, mx4_band_zero _⟩
    · rw [mx4_digit3_eq] at h
      exact ⟨by rw [mx4_digit3_eq, mx4_digit_periodic q m t 0 hp]; exact h.1, mx4_band_zero _⟩
/-! ## 2. The dodging classes of each level -/

/-- **THE DODGE PREDICATE OF LEVEL s**: the exponent class `a` modulo `3^(s+1)` carries no gate at rows
`1..s+1` (rows that depend on the class only, `mx4_gate_periodic`). -/
def mx4Dodge (s a : Nat) : Prop := ∀ p, 1 ≤ p → p ≤ s + 1 → ¬ GSTFourPowerThirdWave.thirdWaveRow a p

/-- The gate of row `p` as a Boolean on the GST coordinates (decidable on the repository's definitions). -/
def mx4GateB (K p : Nat) : Bool :=
  decide (gstDigit (4 ^ K) p = 2) && (decide (gstCarry (4 ^ K) p = 0) || decide (gstCarry (4 ^ K) p = 3))

theorem mx4GateB_iff (K p : Nat) (hp : 1 ≤ p) :
    mx4GateB K p = true ↔ GSTFourPowerThirdWave.thirdWaveRow K p := by
  unfold mx4GateB
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact (mx4_gate_iff K p hp).symm

/-- No gate at rows `1..q`. -/
def mx4DodgeUpTo : Nat → Nat → Bool
  | _, 0 => true
  | K, p + 1 => mx4DodgeUpTo K p && !mx4GateB K (p + 1)

theorem mx4DodgeUpTo_iff (K q : Nat) :
    mx4DodgeUpTo K q = true ↔ ∀ p, 1 ≤ p → p ≤ q → ¬ GSTFourPowerThirdWave.thirdWaveRow K p := by
  induction q with
  | zero =>
    constructor
    · intro _ p h1 h2
      exact absurd h2 (by omega)
    · intro _
      rfl
  | succ q ih =>
    show ((mx4DodgeUpTo K q && !(mx4GateB K (q + 1))) = true) ↔ _
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro h p h1 h2
      by_cases hpq : p ≤ q
      · exact (ih.1 h.1) p h1 hpq
      · have hp1 : p = q + 1 := by omega
        subst hp1
        intro g
        rw [(mx4GateB_iff K (q + 1) h1).2 g] at h
        exact absurd h.2 (by decide)
    · intro h
      refine ⟨ih.2 (fun p h1 h2 => h p h1 (by omega)), ?_⟩
      cases hb : mx4GateB K (q + 1) with
      | false => rfl
      | true => exact absurd ((mx4GateB_iff K (q + 1) (by omega)).1 hb) (h (q + 1) (by omega) (Nat.le_refl _))

theorem mx4Dodge_iff (s a : Nat) : mx4Dodge s a ↔ mx4DodgeUpTo a (s + 1) = true :=
  (mx4DodgeUpTo_iff a (s + 1)).symm

/-- **SURVIVAL IS A CLASS PROPERTY**: the dodge predicate of level `s` depends on the class mod `3^(s+1)` only. -/
theorem mx4Dodge_class (s a t : Nat) : mx4Dodge s (a + 3 ^ (s + 1) * t) ↔ mx4Dodge s a := by
  constructor <;> intro h p h1 h2 g
  · exact h p h1 h2 ((mx4_gate_periodic (s + 1) a t p (by omega)).2 g)
  · exact h p h1 h2 ((mx4_gate_periodic (s + 1) a t p (by omega)).1 g)

/-! ### 2.1 Kernel-evaluable form of the gate (the residue of `4^K` below the cut) -/

/-- Modular powering by squaring with structural recursion on the fuel: `mx4PowModF m b fuel k` is `b ^ k % m`
whenever `k <= fuel`.  (The kernel's unfolding of `4 ^ K` exceeds the default recursion depth for `K` above a
few hundred; the class counts are evaluated through this equivalent form.) -/
def mx4PowModF (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | _ + 1, _, 0 => 1 % m
  | fuel + 1, b, k + 1 => (if k % 2 = 0 then b % m else 1) * mx4PowModF m fuel (b * b % m) ((k + 1) / 2) % m

theorem mx4PowModF_eq (m : Nat) : ∀ (fuel b k : Nat), k ≤ fuel → mx4PowModF m fuel b k = b ^ k % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b k hk
    have : k = 0 := by omega
    subst this
    rfl
  | succ fuel ih =>
    intro b k hk
    match k with
    | 0 => rfl
    | k + 1 =>
      show (if k % 2 = 0 then b % m else 1) * mx4PowModF m fuel (b * b % m) ((k + 1) / 2) % m = b ^ (k + 1) % m
      rw [ih (b * b % m) ((k + 1) / 2) (by omega)]
      have hdm := Nat.div_add_mod k 2
      have hsq : b ^ 2 = b * b := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      by_cases he : k % 2 = 0
      · rw [if_pos he]
        have hk : k = 2 * (k / 2) := by omega
        have ht : (k + 1) / 2 = k / 2 := by
          rw [hk]
          exact @Nat.add_mul_div_left 1 (k / 2) 2 (by decide)
        have hk2 : k + 1 = 2 * (k / 2) + 1 := by omega
        rw [ht, ← Nat.pow_mod, ← Nat.mul_mod, hk2, Nat.pow_succ, Nat.pow_mul, hsq, Nat.mul_comm b ((b * b) ^ (k / 2))]
        rfl
      · rw [if_neg he]
        have hk : k = 2 * (k / 2) + 1 := by omega
        have ht : (k + 1) / 2 = k / 2 + 1 := by
          rw [hk]
          exact @Nat.add_mul_div_left 0 (k / 2 + 1) 2 (by decide)
        have hk2 : k + 1 = 2 * (k / 2 + 1) := by omega
        rw [ht, Nat.one_mul, Nat.mod_mod, ← Nat.pow_mod, hk2, Nat.pow_mul, hsq]
        rfl

/-- The residue of `4^K` below the cut `3^q`. -/
def mx4Res (K q : Nat) : Nat := mx4PowModF (3 ^ q) (K + 1) 4 K

theorem mx4Res_eq (K q : Nat) : mx4Res K q = 4 ^ K % 3 ^ q :=
  mx4PowModF_eq (3 ^ q) (K + 1) 4 K (Nat.le_succ K)

/-- The gate of row `p` read on the residue `r = 4^K % 3^(p+1)`. -/
def mx4GateResB (r p : Nat) : Bool :=
  decide (r / 3 ^ p % 3 = 2) &&
    (decide (4 * (r % 3 ^ p) / 3 ^ p = 0) || decide (4 * (r % 3 ^ p) / 3 ^ p = 3))

theorem mx4GateResB_eq (K p : Nat) : mx4GateResB (4 ^ K % 3 ^ (p + 1)) p = mx4GateB K p := by
  unfold mx4GateResB mx4GateB
  have h1 : 4 ^ K % 3 ^ (p + 1) / 3 ^ p % 3 = gstDigit (4 ^ K) p :=
    (op114_pd_digit_mod (4 ^ K) p p (Nat.le_refl p)).symm
  have h2 : 4 * (4 ^ K % 3 ^ (p + 1) % 3 ^ p) / 3 ^ p = gstCarry (4 ^ K) p := by
    unfold gstCarry
    rw [Nat.mod_mod_of_dvd (4 ^ K) (Nat.pow_dvd_pow 3 (Nat.le_succ p))]
  rw [h1, h2]

/-- No gate at rows `1..q`, read on a residue below the cut `q + 1`. -/
def mx4DodgeResUpTo (r : Nat) : Nat → Bool
  | 0 => true
  | p + 1 => mx4DodgeResUpTo r p && !mx4GateResB (r % 3 ^ (p + 2)) (p + 1)

theorem mx4DodgeResUpTo_eq (K : Nat) : ∀ (q r : Nat), r % 3 ^ (q + 1) = 4 ^ K % 3 ^ (q + 1) →
    mx4DodgeResUpTo r q = mx4DodgeUpTo K q := by
  intro q
  induction q with
  | zero => intro r _; rfl
  | succ q ih =>
    intro r hr
    have hq : r % 3 ^ (q + 1) = 4 ^ K % 3 ^ (q + 1) := by
      rw [← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 (by omega : q + 1 ≤ q + 1 + 1)), hr,
        Nat.mod_mod_of_dvd (4 ^ K) (Nat.pow_dvd_pow 3 (by omega : q + 1 ≤ q + 1 + 1))]
    show (mx4DodgeResUpTo r q && !(mx4GateResB (r % 3 ^ (q + 1 + 1)) (q + 1)))
      = (mx4DodgeUpTo K q && !(mx4GateB K (q + 1)))
    rw [ih r hq]
    show (_ && !(mx4GateResB (r % 3 ^ (q + 1 + 1)) (q + 1))) = (mx4DodgeUpTo K q && !(mx4GateB K (q + 1)))
    rw [hr, mx4GateResB_eq K (q + 1)]

/-- The class Boolean of level `s`: `a` dodges level `s`. -/
def mx4ClassB (s a : Nat) : Bool := mx4DodgeResUpTo (mx4Res a (s + 2)) (s + 1)

theorem mx4ClassB_eq (s a : Nat) : mx4ClassB s a = mx4DodgeUpTo a (s + 1) :=
  mx4DodgeResUpTo_eq a (s + 1) (mx4Res a (s + 2)) (by rw [mx4Res_eq, Nat.mod_mod])

/-! ### 2.2 The class lists and their counts -/

/-- **THE DODGING CLASSES OF LEVEL s**: the list of the classes `a < 3^(s+1)` that dodge level `s`. -/
def mx4Classes (s : Nat) : List Nat := (List.range (3 ^ (s + 1))).filter (mx4ClassB s)

theorem mx4Classes_mem (s a : Nat) : a ∈ mx4Classes s ↔ a < 3 ^ (s + 1) ∧ mx4Dodge s a := by
  unfold mx4Classes mx4Dodge
  rw [List.mem_filter, List.mem_range, mx4ClassB_eq, mx4DodgeUpTo_iff]

theorem mx4Classes_nodup (s : Nat) : (mx4Classes s).Nodup :=
  op114_pc_nodup_filterS _ _ List.nodup_range

/-- **THE COUNTS, BY KERNEL EVALUATION OF THE REPOSITORY'S GATE** (levels 0..4: the class lists themselves). -/
theorem mx4_classes_0 : (mx4Classes 0).length = 3 := by decide
theorem mx4_classes_1 : (mx4Classes 1).length = 7 := by decide
theorem mx4_classes_2 : (mx4Classes 2).length = 18 := by decide
theorem mx4_classes_3 : (mx4Classes 3).length = 44 := by decide
theorem mx4_classes_4 : (mx4Classes 4).length = 110 := by decide

theorem mx4_classes_0_list : mx4Classes 0 = [0, 1, 2] := by decide
theorem mx4_classes_1_list : mx4Classes 1 = [0, 1, 2, 3, 4, 7, 8] := by decide
theorem mx4_classes_2_list : mx4Classes 2 = [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 26] := by
  decide

/-- Number of `a` in `[lo, lo + len)` with `p a` (recursion on `len`: the kernel evaluates it in blocks). -/
def mx4CountFrom (p : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | lo, len + 1 => (if p lo then 1 else 0) + mx4CountFrom p (lo + 1) len

theorem mx4CountFrom_add (p : Nat → Bool) : ∀ (len b lo : Nat),
    mx4CountFrom p lo (len + b) = mx4CountFrom p lo len + mx4CountFrom p (lo + len) b := by
  intro len
  induction len with
  | zero =>
    intro b lo
    rw [Nat.add_zero, Nat.zero_add]
    rfl
  | succ len ih =>
    intro b lo
    show (if p lo then 1 else 0) + mx4CountFrom p (lo + 1) (len + b) =
      (if p lo then 1 else 0) + mx4CountFrom p (lo + 1) len + mx4CountFrom p (lo + 1 + len) b
    rw [ih b (lo + 1), Nat.add_assoc]

theorem mx4CountFrom_filter (p : Nat → Bool) : ∀ n : Nat, ((List.range n).filter p).length = mx4CountFrom p 0 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : ((List.range (n + 1)).filter p).length
        = ((List.range n).filter p).length + (if p n then 1 else 0) := by
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons]
      cases hb : p n with
      | true => rfl
      | false => rfl
    rw [h1, ih, mx4CountFrom_add p n 1 0]
    have h2 : mx4CountFrom p (0 + n) 1 = if p n then 1 else 0 := by
      rw [Nat.zero_add]
      show (if p n = true then 1 else 0) + 0 = _
      exact Nat.add_zero _
    rw [h2]

/-- **BLOCK COUNT.**  When `3^(s+1) = q * m` the level-`s` count is the sum of `q` block counts of length `m`. -/
theorem mx4_count_split (s q m : Nat) (h : 3 ^ (s + 1) = q * m) :
    (mx4Classes s).length = ((List.range q).map (fun t => mx4CountFrom (mx4ClassB s) (t * m) m)).sum := by
  unfold mx4Classes
  rw [mx4CountFrom_filter, h]
  clear h
  induction q with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ q ih =>
    have e : (q + 1) * m = q * m + m := by rw [Nat.add_mul, Nat.one_mul]
    show mx4CountFrom (mx4ClassB s) 0 ((q + 1) * m) = _
    rw [e, mx4CountFrom_add (mx4ClassB s) (q * m) m 0, List.range_succ, List.map_append, List.sum_append, ih]
    have h1 : mx4CountFrom (mx4ClassB s) (0 + q * m) m = mx4CountFrom (mx4ClassB s) (q * m) m := by rw [Nat.zero_add]
    rw [h1]
    rfl

/-- **THE COUNTS, BY KERNEL EVALUATION OF THE REPOSITORY'S GATE** (levels 5..7: block counts of 243 classes). -/
theorem mx4_classes_5 : (mx4Classes 5).length = 272 := by
  rw [mx4_count_split 5 3 243 (by decide)]
  decide

theorem mx4_classes_6 : (mx4Classes 6).length = 676 := by
  rw [mx4_count_split 6 9 243 (by decide)]
  decide

theorem mx4_classes_7 : (mx4Classes 7).length = 1676 := by
  rw [mx4_count_split 7 27 243 (by decide)]
  decide

