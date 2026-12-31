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
--     at levels 0..7 by kernel evaluation of the repository's decidable gate (3, 7, 18, 44, 110, 272, 676, 1676).
--   * THE LIFT LAW (§3): which classes are lost at each level and why: the three lifts `a + 3^(s+1) t` of a
--     dodging class differ only in row `s+2`, whose digit is the odometer `(d + t) % 3` (S4); exactly one lift
--     carries the digit 2 there, and it is a gate exactly when the carry entering row `s+2` is 0 or 3.  So a class
--     in carry state 0 or 3 keeps TWO lifts, a class in state 1 or 2 keeps THREE.
--   * THE COUNTING LAW (§4): the state-resolved count vector n(s) (dodging classes of level s by the carry entering
--     the next row) obeys n(s+1) = M^T n(s) with n(0) = (1,1,0,1); hence the number of dodging classes is
--     sum_j (M^(s+1))_{1j}.  Two times the level-s count <= the level-(s+1) count <= three times it.
--   * THE SPECTRAL BOUNDS (§5): the weight certificate w = (10,15,15,12) gives 2 w(M) <= 5 w, hence
--     10 * 2^s * |classes s| <= 37 * 5^s: the dodging classes grow at most like (5/2)^s -- strictly below the 3 of
--     the trie (Boss's rho < 3), and NOT at most like 2^s (the ratio exceeds 2 at every level 0..7: §2).
--   * THE COMPARISON LAWS (§6): PC's quiet classes are dodging classes and number 2^(s+1) (the same count as PD's
--     Navigation-state survivors), so 2^(s+1) < |dodging classes s| <= 3^(s+1); the gap is the set of classes
--     whose digit two sits at carry 1 or 2.
--   * THE GATE ROWS (§7) and THE EXCEPTION SET (§8): S7's cut-row gate and S3's forced rows read as kills and as
--     dodging digit-twos on the power's own rows; each of 0, 1, 2, 3, 4, 7 is an exception (no gate at any row),
--     no exponent 8..255 is, and the universal statement is exactly the direct-existence law (not proved here).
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
      have h3 : 3 ≤ gstCarry (4 ^ K) p := by rw [h]; try exact Nat.le_refl 3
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
theorem mx4_pow_res_periodic (q m t : Nat) : 4 ^ (m + 3 ^ q * t) % 3 ^ (q + 1) = 4 ^ m % 3 ^ (q + 1) := by
  rw [Nat.pow_add, Nat.mul_mod, GSTFourPowerDirectResidue.pow4_scaled_mod_next q t, Nat.mul_one,
    Nat.mod_mod]

/-- **CARRY PERIODICITY.**  A carry at a row `p <= q + 1` of `4^(m + 3^q * t)` is the carry of `4^m`. -/
theorem mx4_carry_periodic (q m t p : Nat) (hp : p ≤ q + 1) :
    gstCarry (4 ^ (m + 3 ^ q * t)) p = gstCarry (4 ^ m) p := by
  unfold gstCarry
  have h := mx4_mod_mod (4 ^ (m + 3 ^ q * t)) p (q + 1) hp
  rw [mx4_pow_res_periodic] at h
  have h2 := mx4_mod_mod (4 ^ m) p (q + 1) hp
  rw [h2] at h
  rw [← h]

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
      mx4_carry_periodic q m t p (by omega)]
  · have hp0 : p = 0 := by omega
    subst hp0
    unfold GSTFourPowerThirdWave.thirdWaveRow
    simp only [mx4_digit3_eq]
    constructor <;> intro h
    · exact ⟨by rw [← mx4_digit_periodic q m t 0 hp]; exact h.1, mx4_band_zero _⟩
    · exact ⟨by rw [mx4_digit_periodic q m t 0 hp]; exact h.1, mx4_band_zero _⟩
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
        obtain ⟨u, hu⟩ : ∃ u, k = 2 * u := ⟨k / 2, by omega⟩
        have ht : (k + 1) / 2 = u := by
          rw [hu, Nat.add_comm (2 * u) 1, @Nat.add_mul_div_left 1 u 2 (by decide)]
          have h12 : (1 : Nat) / 2 = 0 := by decide
          rw [h12, Nat.zero_add]
        have hk2 : k + 1 = 2 * u + 1 := by omega
        rw [ht, ← Nat.pow_mod, ← Nat.mul_mod, hk2, Nat.pow_succ, Nat.pow_mul, hsq, Nat.mul_comm b ((b * b) ^ u)]
      · rw [if_neg he]
        obtain ⟨u, hu⟩ : ∃ u, k = 2 * u + 1 := ⟨k / 2, by omega⟩
        have ht : (k + 1) / 2 = u + 1 := by
          have e : 2 * u + 1 + 1 = 0 + 2 * (u + 1) := by omega
          rw [hu, e, @Nat.add_mul_div_left 0 (u + 1) 2 (by decide), Nat.zero_div, Nat.zero_add]
        have hk2 : k + 1 = 2 * (u + 1) := by omega
        rw [ht, Nat.one_mul, Nat.mod_mod, ← Nat.pow_mod, hk2, Nat.pow_mul, hsq]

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
    exact (Nat.zero_add _).symm
  | succ len ih =>
    intro b lo
    have e : lo + (len + 1) = lo + 1 + len := by rw [← Nat.add_assoc, Nat.add_right_comm]
    rw [Nat.add_right_comm len 1 b]
    show (if p lo then 1 else 0) + mx4CountFrom p (lo + 1) (len + b)
      = (if p lo then 1 else 0) + mx4CountFrom p (lo + 1) len + mx4CountFrom p (lo + (len + 1)) b
    rw [ih b (lo + 1), ← Nat.add_assoc, e]

theorem mx4CountFrom_zero (p : Nat → Bool) : ∀ (len lo : Nat), (∀ a, lo ≤ a → a < lo + len → p a = false) →
    mx4CountFrom p lo len = 0 := by
  intro len
  induction len with
  | zero => intro lo _; rfl
  | succ len ih =>
    intro lo h
    show (if p lo then 1 else 0) + mx4CountFrom p (lo + 1) len = 0
    rw [ih (lo + 1) (fun a h1 h2 => h a (by omega) (by omega)), h lo (Nat.le_refl lo) (by omega)]
    rfl

theorem mx4CountFrom_filter (p : Nat → Bool) : ∀ (n lo : Nat),
    ((List.range n).filter (fun i => p (lo + i))).length = mx4CountFrom p lo n := by
  intro n
  induction n with
  | zero => intro lo; rfl
  | succ n ih =>
    intro lo
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons]
    cases hb : p (lo + n) with
    | true =>
      rw [ih lo]
      show mx4CountFrom p lo n + 1 = mx4CountFrom p lo (n + 1)
      rw [mx4CountFrom_add p n 1 lo]
      have h2 : mx4CountFrom p (lo + n) 1 = 1 := by
        show (if p (lo + n) then 1 else 0) + 0 = 1
        rw [hb]
        rfl
      rw [h2]
    | false =>
      rw [ih lo]
      show mx4CountFrom p lo n + 0 = mx4CountFrom p lo (n + 1)
      rw [mx4CountFrom_add p n 1 lo]
      have h2 : mx4CountFrom p (lo + n) 1 = 0 := by
        show (if p (lo + n) then 1 else 0) + 0 = 0
        rw [hb]
        rfl
      rw [h2, Nat.add_zero]

/-- **THE BALANCED COUNTER.**  `mx4CountBal p k lo` counts the `a` in `[lo, lo + 16 * 2^k)` with `p a`, by halving
(the kernel's recursion depth is then logarithmic in the length). -/
def mx4CountBal (p : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => mx4CountFrom p lo 16
  | k + 1, lo => mx4CountBal p k lo + mx4CountBal p k (lo + 16 * 2 ^ k)

theorem mx4CountBal_eq (p : Nat → Bool) : ∀ (k lo : Nat), mx4CountBal p k lo = mx4CountFrom p lo (16 * 2 ^ k) := by
  intro k
  induction k with
  | zero => intro lo; rfl
  | succ k ih =>
    intro lo
    have hpow : 16 * 2 ^ (k + 1) = 16 * 2 ^ k + 16 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    show mx4CountBal p k lo + mx4CountBal p k (lo + 16 * 2 ^ k) = mx4CountFrom p lo (16 * 2 ^ (k + 1))
    rw [ih lo, ih (lo + 16 * 2 ^ k), hpow, mx4CountFrom_add p (16 * 2 ^ k) (16 * 2 ^ k) lo]

/-- **BLOCK COUNT.**  When `3^(s+1) <= 16 * 2^k` the level-`s` count is the balanced count of the class Boolean
over `[0, 16 * 2^k)` (the classes are the indices below `3^(s+1)`). -/
theorem mx4_count_split (s k : Nat) (h : 3 ^ (s + 1) ≤ 16 * 2 ^ k) :
    (mx4Classes s).length = mx4CountBal (fun a => decide (a < 3 ^ (s + 1)) && mx4ClassB s a) k 0 := by
  have h1 : (mx4Classes s).length
      = mx4CountFrom (fun a => decide (a < 3 ^ (s + 1)) && mx4ClassB s a) 0 (3 ^ (s + 1)) := by
    unfold mx4Classes
    rw [← mx4CountFrom_filter (fun a => decide (a < 3 ^ (s + 1)) && mx4ClassB s a) (3 ^ (s + 1)) 0]
    refine congrArg List.length (List.filter_congr ?_)
    intro a ha
    have hlt : a < 3 ^ (s + 1) := (List.mem_range).1 ha
    rw [Nat.zero_add, decide_eq_true hlt, Bool.true_and]
  rw [h1, mx4CountBal_eq (fun a => decide (a < 3 ^ (s + 1)) && mx4ClassB s a) k 0]
  rw [show 16 * 2 ^ k = 3 ^ (s + 1) + (16 * 2 ^ k - 3 ^ (s + 1)) from by omega]
  rw [mx4CountFrom_add (fun a => decide (a < 3 ^ (s + 1)) && mx4ClassB s a) (3 ^ (s + 1)) (16 * 2 ^ k - 3 ^ (s + 1)) 0]
  have hz : mx4CountFrom (fun a => decide (a < 3 ^ (s + 1)) && mx4ClassB s a) (0 + 3 ^ (s + 1))
      (16 * 2 ^ k - 3 ^ (s + 1)) = 0 := by
    apply mx4CountFrom_zero
    intro a h1 h2
    rw [decide_eq_false (Nat.not_lt.2 (by omega : 3 ^ (s + 1) ≤ a)), Bool.false_and]
  rw [hz]
  exact (Nat.add_zero _).symm

/-- **THE COUNTS, BY KERNEL EVALUATION OF THE REPOSITORY'S GATE** (levels 4..7: the balanced counter; the exact
ratios 7/3, 18/7, 44/18, 110/44, 272/110, 676/272, 1676/676 exceed 2 at every level). -/
theorem mx4_classes_4 : (mx4Classes 4).length = 110 := by
  rw [mx4_count_split 4 5 (by decide)]
  decide

theorem mx4_classes_5 : (mx4Classes 5).length = 272 := by
  rw [mx4_count_split 5 6 (by decide)]
  decide

theorem mx4_classes_6 : (mx4Classes 6).length = 676 := by
  rw [mx4_count_split 6 8 (by decide)]
  decide

theorem mx4_classes_7 : (mx4Classes 7).length = 1676 := by
  rw [mx4_count_split 7 9 (by decide)]
  decide

/-- **"AT MOST TWO PER LEVEL" IS FALSE** (levels 0..7): every one-step ratio of the exact counts exceeds `2`. -/
theorem mx4_ratio_gt_two_0 : 2 * (mx4Classes 0).length < (mx4Classes 1).length := by decide
theorem mx4_ratio_gt_two_1 : 2 * (mx4Classes 1).length < (mx4Classes 2).length := by decide
theorem mx4_ratio_gt_two_2 : 2 * (mx4Classes 2).length < (mx4Classes 3).length := by decide
theorem mx4_ratio_gt_two_3 : 2 * (mx4Classes 3).length < (mx4Classes 4).length := by rw [mx4_classes_3, mx4_classes_4]; decide
theorem mx4_ratio_gt_two_4 : 2 * (mx4Classes 4).length < (mx4Classes 5).length := by rw [mx4_classes_4, mx4_classes_5]; decide
theorem mx4_ratio_gt_two_5 : 2 * (mx4Classes 5).length < (mx4Classes 6).length := by rw [mx4_classes_5, mx4_classes_6]; decide
theorem mx4_ratio_gt_two_6 : 2 * (mx4Classes 6).length < (mx4Classes 7).length := by rw [mx4_classes_6, mx4_classes_7]; decide

/-! ## 3. The lift law: which classes are lost at each level and why -/

/-- The state of a class at level `s`: the carry entering row `s+2`, the first row the level does not fix. -/
def mx4State (s a : Nat) : Nat := gstCarry (4 ^ a) (s + 2)

/-- The first free digit: row `s+2` of `4^a`. -/
def mx4NextDigit (s a : Nat) : Nat := gstDigit (4 ^ a) (s + 2)

theorem mx4State_lt_four (s a : Nat) : mx4State s a < 4 := gstCarry_lt_four _ _ (by omega)

theorem mx4NextDigit_lt_three (s a : Nat) : mx4NextDigit s a < 3 := gstDigit_lt_three _ _

/-- **THE ODOMETER AT THE FIRST FREE ROW** (repository: S4 `op114_s4_odometer_law`, the exponent-trit odometer). -/
theorem mx4_lift_digit (s a t : Nat) (ht : t < 3) :
    gstDigit (4 ^ (a + 3 ^ (s + 1) * t)) (s + 2) = (mx4NextDigit s a + t) % 3 := by
  rw [Nat.mul_comm (3 ^ (s + 1)) t]
  show gstDigitS (4 ^ (a + t * 3 ^ (s + 1))) (s + 1 + 1) = _
  exact op114_s4_odometer_law (s + 1) a t ht

/-- The lift keeps the carry entering row `s+2` (trie periodicity). -/
theorem mx4_lift_carry (s a t : Nat) :
    gstCarry (4 ^ (a + 3 ^ (s + 1) * t)) (s + 2) = mx4State s a :=
  mx4_carry_periodic (s + 1) a t (s + 2) (Nat.le_refl _)

/-- **THE LIFT'S NEW STATE** (repository: the carry recurrence `gstCarry_forward_exact`, the GST edge). -/
theorem mx4_lift_state (s a t : Nat) (ht : t < 3) :
    mx4State (s + 1) (a + 3 ^ (s + 1) * t) = gstStepCarry (mx4State s a) ((mx4NextDigit s a + t) % 3) := by
  unfold mx4State
  show gstCarry (4 ^ (a + 3 ^ (s + 1) * t)) (s + 2 + 1) = _
  rw [gstCarry_forward_exact _ (s + 2) (by omega), mx4_lift_carry s a t, mx4_lift_digit s a t ht]
  rfl

/-- **THE LIFT LAW.**  The lifts of level `s` differ from `a` only in row `s+2`: `a + 3^(s+1) t` dodges level
`s+1` iff `a` dodges level `s` and the lift carries no gate at row `s+2`. -/
theorem mx4_lift_iff (s a t : Nat) :
    mx4Dodge (s + 1) (a + 3 ^ (s + 1) * t) ↔
      mx4Dodge s a ∧ ¬ GSTFourPowerThirdWave.thirdWaveRow (a + 3 ^ (s + 1) * t) (s + 2) := by
  constructor
  · intro h
    exact ⟨fun p h1 h2 g => h p h1 (by omega) ((mx4_gate_periodic (s + 1) a t p (by omega)).2 g),
      h (s + 2) (by omega) (by omega)⟩
  · intro h p h1 h2
    by_cases hp : p ≤ s + 1
    · exact fun g => h.1 p h1 hp ((mx4_gate_periodic (s + 1) a t p (by omega)).1 g)
    · have hp2 : p = s + 2 := by omega
      subst hp2
      exact h.2

/-- **WHICH LIFTS ARE LOST.**  The lift's row `s+2` is a gate exactly when its digit `(d + t) % 3` is `2` and the
class sits in carry state `0` or `3` — the repository's bad pair `GSTBadPair` (L4996). -/
theorem mx4_lift_gate_iff (s a t : Nat) (ht : t < 3) :
    ¬ GSTFourPowerThirdWave.thirdWaveRow (a + 3 ^ (s + 1) * t) (s + 2) ↔
      GSTBadPair (mx4State s a) ((mx4NextDigit s a + t) % 3) := by
  rw [mx4_gate_iff _ (s + 2) (by omega), mx4_lift_carry s a t, mx4_lift_digit s a t ht]
  exact Iff.rfl

/-- The repository's bad pair as a Boolean (`GSTBadPair` is a definition; its decidability is made explicit). -/
def mx4BadB (C e : Nat) : Bool := !(decide (e = 2) && (decide (C = 0) || decide (C = 3)))

theorem mx4BadB_iff (C e : Nat) : mx4BadB C e = true ↔ GSTBadPair C e := by
  by_cases h2 : e = 2 <;> by_cases h0 : C = 0 <;> by_cases h3 : C = 3 <;>
    simp [mx4BadB, GSTBadPair, h2, h0, h3]

theorem mx4GateB_lift (s a t : Nat) (ht : t < 3) :
    mx4GateB (a + 3 ^ (s + 1) * t) (s + 2) = !mx4BadB (mx4State s a) ((mx4NextDigit s a + t) % 3) := by
  cases hb : mx4GateB (a + 3 ^ (s + 1) * t) (s + 2) with
  | true =>
    have hg := (mx4GateB_iff _ (s + 2) (by omega)).1 hb
    have hnb : ¬ GSTBadPair (mx4State s a) ((mx4NextDigit s a + t) % 3) := fun bp => (mx4_lift_gate_iff s a t ht).mpr bp hg
    have e : mx4BadB (mx4State s a) ((mx4NextDigit s a + t) % 3) = false :=
      Bool.eq_false_iff.2 (fun tr => hnb ((mx4BadB_iff _ _).1 tr))
    rw [e]
    rfl
  | false =>
    have hg : ¬ GSTFourPowerThirdWave.thirdWaveRow (a + 3 ^ (s + 1) * t) (s + 2) := fun g => by
      rw [(mx4GateB_iff _ (s + 2) (by omega)).2 g] at hb
      exact Bool.noConfusion hb
    have e : mx4BadB (mx4State s a) ((mx4NextDigit s a + t) % 3) = true :=
      (mx4BadB_iff _ _).2 ((mx4_lift_gate_iff s a t ht).mp hg)
    rw [e]
    rfl

/-- The dodging lifts of the class `a` from level `s` to level `s+1`. -/
def mx4Lifts (s a : Nat) : List Nat :=
  ((List.range 3).filter (fun t => mx4ClassB (s + 1) (a + 3 ^ (s + 1) * t))).map (fun t => a + 3 ^ (s + 1) * t)

theorem mx4ClassB_lift (s a t : Nat) (ha : mx4Dodge s a) (ht : t < 3) :
    mx4ClassB (s + 1) (a + 3 ^ (s + 1) * t) = mx4BadB (mx4State s a) ((mx4NextDigit s a + t) % 3) := by
  rw [mx4ClassB_eq (s + 1) (a + 3 ^ (s + 1) * t)]
  show (mx4DodgeUpTo (a + 3 ^ (s + 1) * t) (s + 1) && !(mx4GateB (a + 3 ^ (s + 1) * t) (s + 2))) = _
  have h1 : mx4DodgeUpTo (a + 3 ^ (s + 1) * t) (s + 1) = true :=
    (mx4Dodge_iff s (a + 3 ^ (s + 1) * t)).1 ((mx4Dodge_class s a t).2 ha)
  rw [h1, Bool.true_and, mx4GateB_lift s a t ht, Bool.not_not]

theorem mx4Lifts_eq (s a : Nat) (ha : mx4Dodge s a) :
    mx4Lifts s a = ((List.range 3).filter (fun t => mx4BadB (mx4State s a) ((mx4NextDigit s a + t) % 3))).map
      (fun t => a + 3 ^ (s + 1) * t) := by
  unfold mx4Lifts
  refine congrArg _ (List.filter_congr (fun t ht => mx4ClassB_lift s a t ha ((List.mem_range).1 ht)))

/-- **TWO OR THREE LIFTS.**  A dodging class in carry state `0` or `3` keeps exactly two of its three lifts; in
state `1` or `2` it keeps all three. -/
theorem mx4Lifts_length (s a : Nat) (ha : mx4Dodge s a) :
    (mx4Lifts s a).length = if mx4State s a = 0 ∨ mx4State s a = 3 then 2 else 3 := by
  rw [mx4Lifts_eq s a ha, List.length_map]
  obtain ⟨C, hC⟩ : ∃ C, mx4State s a = C := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, mx4NextDigit s a = d := ⟨_, rfl⟩
  have hc : C < 4 := by rw [← hC]; exact mx4State_lt_four s a
  have hd3 : d < 3 := by rw [← hd]; exact mx4NextDigit_lt_three s a
  rw [hC, hd]
  clear hC hd
  have hc4 : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hd3' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd3' with h | h | h <;> subst h <;> rcases hc4 with h | h | h | h <;> subst h <;> decide

theorem mx4Lifts_nodup (s a : Nat) : (mx4Lifts s a).Nodup := by
  unfold mx4Lifts
  refine op114_pc_nodup_map_of_injS _ _ (op114_pc_nodup_filterS _ _ List.nodup_range) ?_
  intro t ht u hu h
  exact Nat.eq_of_mul_eq_mul_left (mx4_pow3_pos _) (Nat.add_left_cancel h)

theorem mx4Lifts_mem (s a x : Nat) :
    x ∈ mx4Lifts s a ↔ ∃ t, t < 3 ∧ x = a + 3 ^ (s + 1) * t ∧ mx4Dodge (s + 1) x := by
  unfold mx4Lifts
  constructor
  · intro h
    obtain ⟨t, ht, hx⟩ := (List.mem_map).1 h
    have hb : mx4DodgeUpTo (a + 3 ^ (s + 1) * t) (s + 2) = true := by
      rw [← mx4ClassB_eq]
      exact ((List.mem_filter).1 ht).2
    refine ⟨t, (List.mem_range).1 (List.mem_filter.1 ht).1, hx.symm, ?_⟩
    rw [← hx]
    exact (mx4Dodge_iff _ _).2 hb
  · intro ⟨t, ht, hx, hd⟩
    refine (List.mem_map).2 ⟨t, (List.mem_filter).2 ⟨(List.mem_range).2 ht, ?_⟩, ?_⟩
    · show mx4ClassB (s + 1) (a + 3 ^ (s + 1) * t) = true
      rw [mx4ClassB_eq, ← hx]
      exact (mx4Dodge_iff _ _).1 hd
    · exact hx.symm

theorem mx4_lift_inj (s a b t u : Nat) (ha : a < 3 ^ (s + 1)) (hb : b < 3 ^ (s + 1)) (ht : t < 3) (hu : u < 3)
    (h : a + 3 ^ (s + 1) * t = b + 3 ^ (s + 1) * u) : a = b ∧ t = u := by
  have hm : a % 3 ^ (s + 1) = b % 3 ^ (s + 1) := by
    rw [← Nat.add_mul_mod_self_left a (3 ^ (s + 1)) t, ← Nat.add_mul_mod_self_left b (3 ^ (s + 1)) u, h]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
  subst hm
  have h2 : 3 ^ (s + 1) * t = 3 ^ (s + 1) * u := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (mx4_pow3_pos _) h2⟩

theorem mx4_pow3_succ (s : Nat) : 3 ^ (s + 2) = 3 * 3 ^ (s + 1) := by
  rw [Nat.mul_comm]
  exact Nat.pow_succ 3 (s + 1)

/-! ## 4. The counting law -/

/-- The lifts of all dodging classes of level `s`. -/
def mx4Up (s : Nat) : List Nat := (mx4Classes s).flatMap (mx4Lifts s)

theorem mx4Up_mem (s x : Nat) : x ∈ mx4Up s ↔ x < 3 ^ (s + 2) ∧ mx4Dodge (s + 1) x := by
  constructor
  · intro h
    obtain ⟨a, ha, hx⟩ := (List.mem_flatMap).1 h
    obtain ⟨t, ht, hxt, hd⟩ := (mx4Lifts_mem s a x).1 hx
    have ham := ((mx4Classes_mem s a).1 ha).1
    refine ⟨?_, hd⟩
    rw [mx4_pow3_succ, hxt]
    calc a + 3 ^ (s + 1) * t < 3 ^ (s + 1) + 3 ^ (s + 1) * t := by omega
      _ ≤ 3 ^ (s + 1) + 3 ^ (s + 1) * 2 := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : t ≤ 2)) _
      _ = 3 * 3 ^ (s + 1) := by omega
  · intro ⟨hx, hd⟩
    rw [mx4_pow3_succ] at hx
    refine (List.mem_flatMap).2 ⟨x % 3 ^ (s + 1), ?_, ?_⟩
    · refine (mx4Classes_mem s _).2 ⟨Nat.mod_lt _ (mx4_pow3_pos _), ?_⟩
      have key : ∀ (a t : Nat), mx4Dodge (s + 1) (a + 3 ^ (s + 1) * t) →
          ∀ p, 1 ≤ p → p ≤ s + 1 → ¬ GSTFourPowerThirdWave.thirdWaveRow a p := by
        intro a t hd p h1 h2 g
        exact hd p h1 (by omega) ((mx4_gate_periodic (s + 1) a t p (by omega)).2 g)
      have hd' : mx4Dodge (s + 1) (x % 3 ^ (s + 1) + 3 ^ (s + 1) * (x / 3 ^ (s + 1))) := by
        rw [show x % 3 ^ (s + 1) + 3 ^ (s + 1) * (x / 3 ^ (s + 1)) = x from by
          rw [Nat.add_comm]; exact Nat.div_add_mod x (3 ^ (s + 1))]
        exact hd
      exact key _ _ hd'
    · refine (mx4Lifts_mem s _ x).2 ⟨x / 3 ^ (s + 1), ?_, ?_, hd⟩
      · exact (Nat.div_lt_iff_lt_mul (mx4_pow3_pos _)).2 hx
      · rw [Nat.add_comm]
        exact (Nat.div_add_mod x (3 ^ (s + 1))).symm

theorem mx4Up_nodup (s : Nat) : (mx4Up s).Nodup := by
  refine op114_pc_nodup_flatMapS (mx4Lifts s) (mx4Classes s) (mx4Classes_nodup s) (fun a _ => mx4Lifts_nodup s a) ?_
  intro a ha b hb hab x hx y hy hxy
  obtain ⟨t, ht, hxt, _⟩ := (mx4Lifts_mem s a x).1 hx
  obtain ⟨u, hu, hyu, _⟩ := (mx4Lifts_mem s b y).1 hy
  obtain ⟨e1, _⟩ := mx4_lift_inj s a b t u ((mx4Classes_mem s a).1 ha).1 ((mx4Classes_mem s b).1 hb).1 ht hu
    (by rw [← hxt, ← hyu]; exact hxy)
  exact hab e1

theorem mx4Up_length (s : Nat) : (mx4Up s).length = (mx4Classes (s + 1)).length :=
  op114_pc_length_eq_of_memS _ _ (mx4Up_nodup s) (mx4Classes_nodup (s + 1)) (fun x => by
    rw [mx4Up_mem s x, mx4Classes_mem (s + 1) x])

/-- **THE ONE-STEP COUNT.**  The level-`s+1` classes are the lifts of the level-`s` classes. -/
theorem mx4_count_step (s : Nat) :
    (mx4Classes (s + 1)).length = ((mx4Classes s).map (fun a => (mx4Lifts s a).length)).sum := by
  rw [← mx4Up_length s, mx4Up, List.length_flatMap]

theorem mx4_sum_le_sum (f g : Nat → Nat) : ∀ (l : List Nat), (∀ a ∈ l, f a ≤ g a) →
    (l.map f).sum ≤ (l.map g).sum := by
  intro l
  induction l with
  | nil => intro _; exact Nat.le_refl 0
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- **THE COUNT AT LEAST DOUBLES AND AT MOST TRIPLES.** -/
theorem mx4_count_bounds (s : Nat) :
    2 * (mx4Classes s).length ≤ (mx4Classes (s + 1)).length ∧
      (mx4Classes (s + 1)).length ≤ 3 * (mx4Classes s).length := by
  rw [mx4_count_step s]
  constructor
  · calc 2 * (mx4Classes s).length = ((mx4Classes s).map (fun _ => 2)).sum := by
          rw [Nat.mul_comm]
          exact (op114_pc_sum_map_constS _ 2 _ (fun _ _ => rfl)).symm
      _ ≤ _ := mx4_sum_le_sum _ _ _ (fun a ha => by
          rw [mx4Lifts_length s a ((mx4Classes_mem s a).1 ha).2]; split <;> omega)
  · calc _ ≤ ((mx4Classes s).map (fun _ => 3)).sum := mx4_sum_le_sum _ _ _ (fun a ha => by
          rw [mx4Lifts_length s a ((mx4Classes_mem s a).1 ha).2]; split <;> omega)
      _ = 3 * (mx4Classes s).length := by
          rw [op114_pc_sum_map_constS _ 3 _ (fun _ _ => rfl), Nat.mul_comm]

/-! ### 4.1 The state-resolved counting law -/

/-- The GST edge count of the bad space: the digits `e < 3` that keep the bad pair at carry `C` and move to
carry `C'` (the entry `M[C][C']` of the matrix of modules/0035 L397-401). -/
def mx4M (C C' : Nat) : Nat :=
  ((List.range 3).filter (fun e => mx4BadB C e && decide (gstStepCarry C e = C'))).length

/-- **THE MATRIX OF THE BAD SPACE** (modules/0035 L397-401): rows `C = 0,1,2,3`. -/
theorem mx4M_table :
    (mx4M 0 0 = 1 ∧ mx4M 0 1 = 1 ∧ mx4M 0 2 = 0 ∧ mx4M 0 3 = 0) ∧
    (mx4M 1 0 = 1 ∧ mx4M 1 1 = 1 ∧ mx4M 1 2 = 0 ∧ mx4M 1 3 = 1) ∧
    (mx4M 2 0 = 1 ∧ mx4M 2 1 = 0 ∧ mx4M 2 2 = 1 ∧ mx4M 2 3 = 1) ∧
    (mx4M 3 0 = 0 ∧ mx4M 3 1 = 1 ∧ mx4M 3 2 = 1 ∧ mx4M 3 3 = 0) := by decide

/-- **THE LIFTS BY NEW STATE.**  A dodging class in state `C` sends exactly `M[C][C']` of its lifts into
state `C'`. -/
theorem mx4_filter_map_filter_length (l : List Nat) (f : Nat → Nat) (p q : Nat → Bool) :
    (((l.filter q).map f).filter p).length = (l.filter (fun t => q t && p (f t))).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hq : q a <;> cases hp : p (f a) <;> simp [hq, hp, ih]

/-- **THE LIFTS BY NEW STATE.**  A dodging class in state `C` sends exactly `M[C][C']` of its lifts into
state `C'`. -/
theorem mx4_lifts_state_length (s a C' : Nat) (ha : mx4Dodge s a) (hC' : C' < 4) :
    ((mx4Lifts s a).filter (fun x => decide (mx4State (s + 1) x = C'))).length = mx4M (mx4State s a) C' := by
  unfold mx4Lifts mx4M
  rw [mx4_filter_map_filter_length]
  rw [List.filter_congr (q := fun t => mx4BadB (mx4State s a) ((mx4NextDigit s a + t) % 3) &&
      decide (gstStepCarry (mx4State s a) ((mx4NextDigit s a + t) % 3) = C')) (fun t ht => by
    show (mx4ClassB (s + 1) (a + 3 ^ (s + 1) * t) && decide (mx4State (s + 1) (a + 3 ^ (s + 1) * t) = C')) =
      (mx4BadB (mx4State s a) ((mx4NextDigit s a + t) % 3) &&
      decide (gstStepCarry (mx4State s a) ((mx4NextDigit s a + t) % 3) = C'))
    rw [mx4ClassB_lift s a t ha ((List.mem_range).1 ht), mx4_lift_state s a t ((List.mem_range).1 ht)])]
  obtain ⟨C, hC⟩ : ∃ C, mx4State s a = C := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, mx4NextDigit s a = d := ⟨_, rfl⟩
  have hc : C < 4 := by rw [← hC]; exact mx4State_lt_four s a
  have hd3 : d < 3 := by rw [← hd]; exact mx4NextDigit_lt_three s a
  rw [hC, hd]
  clear hC hd
  have hc4 : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hd3' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have hC'4 : C' = 0 ∨ C' = 1 ∨ C' = 2 ∨ C' = 3 := by omega
  rcases hd3' with h | h | h <;> subst h <;> rcases hc4 with h | h | h | h <;> subst h <;>
    rcases hC'4 with h | h | h | h <;> subst h <;> decide

theorem mx4_flatMap_filter_length (f : Nat → List Nat) (p : Nat → Bool) (l : List Nat) :
    ((l.flatMap f).filter p).length = (l.map (fun a => ((f a).filter p).length)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]

/-- The dodging classes of level `s` in carry state `C`. -/
def mx4StateClasses (s C : Nat) : List Nat := (mx4Classes s).filter (fun a => decide (mx4State s a = C))

theorem mx4StateClasses_nodup (s C : Nat) : (mx4StateClasses s C).Nodup :=
  op114_pc_nodup_filterS _ _ (mx4Classes_nodup s)

/-- **THE COUNTING LAW, PER CLASS.**  The level-`s+1` classes in state `C'` are the lifts of the level-`s`
classes, `M[state][C']` of each. -/
theorem mx4_states_rec (s C' : Nat) (hC' : C' < 4) :
    (mx4StateClasses (s + 1) C').length = ((mx4Classes s).map (fun a => mx4M (mx4State s a) C')).sum := by
  have hmem : ∀ x, x ∈ mx4StateClasses (s + 1) C' ↔
      x ∈ ((mx4Classes s).flatMap (mx4Lifts s)).filter (fun x => decide (mx4State (s + 1) x = C')) := by
    intro x
    unfold mx4StateClasses
    rw [List.mem_filter, List.mem_filter]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨(mx4Up_mem s x).2 ((mx4Classes_mem (s + 1) x).1 h1), h2⟩
    · intro ⟨h1, h2⟩
      exact ⟨(mx4Classes_mem (s + 1) x).2 ((mx4Up_mem s x).1 h1), h2⟩
  have hlen := op114_pc_length_eq_of_memS (mx4StateClasses (s + 1) C') _
    (mx4StateClasses_nodup (s + 1) C') (op114_pc_nodup_filterS _ _ (mx4Up_nodup s)) hmem
  rw [hlen]
  show (List.filter (fun x => decide (mx4State (s + 1) x = C')) ((mx4Classes s).flatMap (mx4Lifts s))).length = _
  rw [mx4_flatMap_filter_length]
  exact congrArg List.sum (List.map_congr_left (fun a ha => mx4_lifts_state_length s a C' ((mx4Classes_mem s a).1 ha).2 hC'))

/-- **GROUPING.**  A sum over a list of terms depending on a four-valued label is the sum of the terms per label
count. -/
theorem mx4_group (m : Nat → Nat) : ∀ (l : List Nat) (g : Nat → Nat), (∀ a ∈ l, g a < 4) →
    (l.map (fun a => m (g a))).sum =
      m 0 * (l.filter (fun a => decide (g a = 0))).length +
      (m 1 * (l.filter (fun a => decide (g a = 1))).length +
      (m 2 * (l.filter (fun a => decide (g a = 2))).length + m 3 * (l.filter (fun a => decide (g a = 3))).length)) := by
  intro l
  induction l with
  | nil => intro g _; rfl
  | cons a l ih =>
    intro g hg
    obtain ⟨c, hc⟩ : ∃ c, g a = c := ⟨_, rfl⟩
    have hcl : c < 4 := by rw [← hc]; exact hg a List.mem_cons_self
    have hgl : ∀ b ∈ l, g b < 4 := fun b hb => hg b (List.mem_cons_of_mem a hb)
    rw [List.map_cons, List.sum_cons, ih g hgl]
    have h4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases h4 with h | h | h | h
    all_goals
      subst h
      rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons, hc]
    · rw [if_pos (by decide : decide (0 = 0) = true), if_neg (by decide : ¬ decide (0 = 1) = true),
        if_neg (by decide : ¬ decide (0 = 2) = true), if_neg (by decide : ¬ decide (0 = 3) = true),
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · rw [if_neg (by decide : ¬ decide (1 = 0) = true), if_pos (by decide : decide (1 = 1) = true),
        if_neg (by decide : ¬ decide (1 = 2) = true), if_neg (by decide : ¬ decide (1 = 3) = true),
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · rw [if_neg (by decide : ¬ decide (2 = 0) = true), if_neg (by decide : ¬ decide (2 = 1) = true),
        if_pos (by decide : decide (2 = 2) = true), if_neg (by decide : ¬ decide (2 = 3) = true),
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · rw [if_neg (by decide : ¬ decide (3 = 0) = true), if_neg (by decide : ¬ decide (3 = 1) = true),
        if_neg (by decide : ¬ decide (3 = 2) = true), if_pos (by decide : decide (3 = 3) = true),
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- **THE COUNTING LAW (closed form).**  With `n(s)(C)` the number of dodging classes of level `s` in state `C`,
`n(s+1)(C') = sum_C M[C][C'] * n(s)(C)`: the transpose of the matrix of the bad space. -/
theorem mx4_states_rec_closed (s C' : Nat) (hC' : C' < 4) :
    (mx4StateClasses (s + 1) C').length =
      mx4M 0 C' * (mx4StateClasses s 0).length + (mx4M 1 C' * (mx4StateClasses s 1).length +
      (mx4M 2 C' * (mx4StateClasses s 2).length + mx4M 3 C' * (mx4StateClasses s 3).length)) := by
  rw [mx4_states_rec s C' hC']
  unfold mx4StateClasses
  exact mx4_group (fun C => mx4M C C') (mx4Classes s) (mx4State s) (fun a _ => mx4State_lt_four s a)

/-- **PARTITION.**  The dodging classes split into the four carry states. -/
theorem mx4_count_partition (s : Nat) :
    (mx4Classes s).length = (mx4StateClasses s 0).length + (mx4StateClasses s 1).length +
      ((mx4StateClasses s 2).length + (mx4StateClasses s 3).length) := by
  have h := mx4_group (fun _ => 1) (mx4Classes s) (mx4State s) (fun a _ => mx4State_lt_four s a)
  rw [op114_pc_sum_map_constS _ 1 _ (fun _ _ => rfl), Nat.mul_one] at h
  simp only [Nat.one_mul] at h
  unfold mx4StateClasses
  omega

/-- **THE BASE VECTOR.**  The three classes of level `0` sit in states `0`, `1`, `3`. -/
theorem mx4_states_0 :
    (mx4StateClasses 0 0).length = 1 ∧ (mx4StateClasses 0 1).length = 1 ∧ (mx4StateClasses 0 2).length = 0 ∧
      (mx4StateClasses 0 3).length = 1 := by decide

/-- **THE COUNTS GROW AT LEAST LIKE `3 * 2^s`.** -/
theorem mx4_count_lower (s : Nat) : 3 * 2 ^ s ≤ (mx4Classes s).length := by
  induction s with
  | zero => rw [mx4_classes_0]; exact Nat.le_refl 3
  | succ s ih =>
    have h := (mx4_count_bounds s).1
    rw [Nat.pow_succ]
    calc 3 * (2 ^ s * 2) = 2 * (3 * 2 ^ s) := by omega
      _ ≤ 2 * (mx4Classes s).length := Nat.mul_le_mul_left _ ih
      _ ≤ _ := h

/-! ## 5. The spectral bounds -/

/-- The weight certificate: the right Perron vector of the bad-space matrix, scaled to integers. -/
def mx4W : Nat → Nat
  | 0 => 10
  | 1 => 15
  | 2 => 15
  | _ => 12

/-- **THE WEIGHT CERTIFICATE.**  `2 * (M w)(C) <= 5 * w(C)` in each carry state: the lifts of a class in state
`C` carry at most `5/2` times its weight. -/
theorem mx4_weight_cert (C : Nat) (hC : C < 4) :
    2 * (mx4M C 0 * mx4W 0 + (mx4M C 1 * mx4W 1 + (mx4M C 2 * mx4W 2 + mx4M C 3 * mx4W 3))) ≤ 5 * mx4W C := by
  have hc : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  rcases hc with h | h | h | h <;> subst h <;> decide

/-- The weighted count of level `s`. -/
def mx4Wc (s : Nat) : Nat :=
  mx4W 0 * (mx4StateClasses s 0).length + (mx4W 1 * (mx4StateClasses s 1).length +
    (mx4W 2 * (mx4StateClasses s 2).length + mx4W 3 * (mx4StateClasses s 3).length))

theorem mx4_Wc_base : mx4Wc 0 = 37 := by decide

theorem mx4_M_vals :
    mx4M 0 0 = 1 ∧ mx4M 0 1 = 1 ∧ mx4M 0 2 = 0 ∧ mx4M 0 3 = 0 ∧
    mx4M 1 0 = 1 ∧ mx4M 1 1 = 1 ∧ mx4M 1 2 = 0 ∧ mx4M 1 3 = 1 ∧
    mx4M 2 0 = 1 ∧ mx4M 2 1 = 0 ∧ mx4M 2 2 = 1 ∧ mx4M 2 3 = 1 ∧
    mx4M 3 0 = 0 ∧ mx4M 3 1 = 1 ∧ mx4M 3 2 = 1 ∧ mx4M 3 3 = 0 := by decide

/-- **THE WEIGHTED STEP.**  `2 * W(s+1) <= 5 * W(s)`. -/
theorem mx4_Wc_step (s : Nat) : 2 * mx4Wc (s + 1) ≤ 5 * mx4Wc s := by
  unfold mx4Wc
  rw [mx4_states_rec_closed s 0 (by decide), mx4_states_rec_closed s 1 (by decide),
    mx4_states_rec_closed s 2 (by decide), mx4_states_rec_closed s 3 (by decide)]
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := mx4_M_vals
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  simp only [mx4W]
  omega

/-- **THE THIN-SPACE LAW (weights).**  `2^s * W(s) <= 37 * 5^s`. -/
theorem mx4_thin_weight (s : Nat) : 2 ^ s * mx4Wc s ≤ 37 * 5 ^ s := by
  induction s with
  | zero => simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, mx4_Wc_base]; exact Nat.le_refl 37
  | succ s ih =>
    have h1 := mx4_Wc_step s
    rw [Nat.pow_succ, Nat.pow_succ]
    calc 2 ^ s * 2 * mx4Wc (s + 1) = 2 ^ s * (2 * mx4Wc (s + 1)) := Nat.mul_assoc (2 ^ s) 2 _
      _ ≤ 2 ^ s * (5 * mx4Wc s) := Nat.mul_le_mul_left _ h1
      _ = 5 * (2 ^ s * mx4Wc s) := Nat.mul_left_comm (2 ^ s) 5 _
      _ ≤ 5 * (37 * 5 ^ s) := Nat.mul_le_mul_left _ ih
      _ = 37 * (5 ^ s * 5) := by omega

/-- **THE THIN-SPACE LAW (counts).**  The dodging classes of level `s` are at most `37 * 5^s / (10 * 2^s)`: they
grow at most like `(5/2)^s`, strictly below the `3^s` of the trie (Boss's `rho < 3`). -/
theorem mx4_thin_count (s : Nat) : 10 * 2 ^ s * (mx4Classes s).length ≤ 37 * 5 ^ s := by
  have hle : 10 * (mx4Classes s).length ≤ mx4Wc s := by
    rw [mx4_count_partition s]
    unfold mx4Wc
    simp only [mx4W]
    omega
  calc 10 * 2 ^ s * (mx4Classes s).length = 2 ^ s * (10 * (mx4Classes s).length) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_left_comm 10 (2 ^ s) _
    _ ≤ 2 ^ s * mx4Wc s := Nat.mul_le_mul_left _ hle
    _ ≤ 37 * 5 ^ s := mx4_thin_weight s

/-! ## 6. The comparison laws -/

theorem mx4_filter_length_le (p q : Nat → Bool) : ∀ (l : List Nat), (∀ a ∈ l, p a = true → q a = true) →
    (l.filter p).length ≤ (l.filter q).length := by
  intro l
  induction l with
  | nil => intro _; exact Nat.le_refl 0
  | cons a l ih =>
    intro h
    simp only [List.filter_cons]
    cases hp : p a with
    | false =>
      rw [if_neg (by decide)]
      cases hq : q a with
      | false => rw [if_neg (by decide)]; exact ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      | true =>
        rw [if_pos (by decide)]
        exact Nat.le_succ_of_le (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))
    | true =>
      have hq : q a = true := h a List.mem_cons_self hp
      rw [if_pos (by decide), if_pos (by rw [hq])]
      simp only [List.length_cons]
      exact Nat.add_le_add_right (ih (fun b hb => h b (List.mem_cons_of_mem a hb))) 1

/-- PC's quiet classes of level `s`: the classes whose power has no digit 2 in rows `0..s+1`. -/
def mx4QuietClasses (s : Nat) : List Nat :=
  (List.range (3 ^ (s + 1))).filter (fun a => op114_pc_quietB (s + 2) a)

/-- **THE QUIET CLASSES NUMBER `2^(s+1)`** (PC's amplification count at every level). -/
theorem mx4_quiet_length (s : Nat) : (mx4QuietClasses s).length = 2 ^ (s + 1) := by
  have h := op114_pc_amplification_countS 0 0 (op114_pc_quiet_rows_zeroS 1) (s + 1)
  have e : (List.range (3 ^ (s + 1))).filter (fun β => op114_pc_quietB (0 + (s + 1) + 1) (0 + 3 ^ 0 * β))
      = mx4QuietClasses s := by
    unfold mx4QuietClasses
    refine List.filter_congr (fun a _ => ?_)
    rw [show 0 + (s + 1) + 1 = s + 2 from by omega]
    rw [show 0 + 3 ^ 0 * a = a from by rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]]
  rw [← e]
  exact h

/-- **QUIET CLASSES DODGE**: no digit 2 means no gate. -/
theorem mx4_quiet_dodge (s a : Nat) (h : op114_pc_survivingS (s + 1) a) : mx4Dodge s a := by
  intro p h1 h2 g
  have hd : gstDigitS (4 ^ a) p ≠ 2 := h p (by omega)
  exact hd ((mx4_gate_iff a p h1).1 g).1

theorem mx4_quiet_le_dodge (s : Nat) : (mx4QuietClasses s).length ≤ (mx4Classes s).length := by
  unfold mx4QuietClasses mx4Classes
  refine mx4_filter_length_le _ _ _ (fun a _ hb => ?_)
  rw [mx4ClassB_eq]
  exact (mx4Dodge_iff s a).1 (mx4_quiet_dodge s a ((op114_pc_quietB_iffS (s + 2) a).1 hb))

/-- **THE COMPARISON LAW.**  The dodging classes strictly outnumber the quiet classes, whose count `2^(s+1)` is
the count of PD's Navigation-state survivor classes; they never outnumber the `3^(s+1)` classes of the trie. -/
theorem mx4_quiet_lt_dodge (s : Nat) : 2 ^ (s + 1) < (mx4Classes s).length := by
  rw [Nat.pow_succ]
  have h := mx4_count_lower s
  have hp : 0 < 2 ^ s := Nat.pow_pos (by decide : 0 < 2)
  omega

theorem mx4_dodge_le_all (s : Nat) : (mx4Classes s).length ≤ 3 ^ (s + 1) := by
  unfold mx4Classes
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; try exact Nat.le_refl _)

/-- **"DODGING CLASSES <= SURVIVOR CLASSES" IS FALSE** at every level. -/
theorem mx4_not_dodge_le_pd (s : Nat) : ¬ (mx4Classes s).length ≤ (op114_pd_surv s).length := by
  rw [op114_pd_surv_length]
  exact Nat.not_le.2 (mx4_quiet_lt_dodge s)

theorem mx4_quiet_eq_pd_count (s : Nat) : (mx4QuietClasses s).length = (op114_pd_surv s).length := by
  rw [mx4_quiet_length, op114_pd_surv_length]

/-- **THE GAP.**  A dodging class that is not quiet carries a digit 2 in rows `1..s+1` at carry `1` or `2`
(the ALT- carries): the digit two that is not a gate. -/
theorem mx4_dodge_quiet_iff (s a : Nat) :
    (mx4Dodge s a ∧ ¬ op114_pc_survivingS (s + 1) a) ↔
      (mx4Dodge s a ∧ ∃ p, 1 ≤ p ∧ p ≤ s + 1 ∧ gstDigit (4 ^ a) p = 2 ∧
        (gstCarry (4 ^ a) p = 1 ∨ gstCarry (4 ^ a) p = 2)) := by
  constructor
  · intro ⟨hd, hq⟩
    have hex : ∃ p, p ≤ s + 1 ∧ gstDigit (4 ^ a) p = 2 := by
      refine Classical.byContradiction (fun hc => hq ?_)
      intro p hp
      exact fun hdp => hc ⟨p, by omega, hdp⟩
    obtain ⟨p, hp, hdp⟩ := hex
    have hp1 : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h
        rw [mx4_row_zero] at hdp
        exact absurd hdp (by decide)
      · exact h
    have hg := hd p hp1 hp
    have hc := gstCarry_lt_four (4 ^ a) p hp1
    rw [mx4_gate_iff a p hp1] at hg
    exact ⟨hd, p, hp1, hp, hdp, by omega⟩
  · intro ⟨hd, p, hp1, hp, hdp, hc⟩
    refine ⟨hd, fun hq => ?_⟩
    have hne : gstDigitS (4 ^ a) p ≠ 2 := hq p (by omega)
    exact hne hdp

/-- The classes killed by a gate row of level `s`. -/
def mx4Killed (s : Nat) : List Nat := (List.range (3 ^ (s + 1))).filter (fun a => !(mx4ClassB s a))

theorem mx4_filter_not_length (p : Nat → Bool) : ∀ (l : List Nat), (l.filter p).length + (l.filter (fun a => !(p a))).length = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp : p a with
    | false =>
      rw [if_neg (by decide), if_pos (by decide)]
      simp only [List.length_cons]
      omega
    | true =>
      rw [if_pos (by decide), if_neg (by decide)]
      simp only [List.length_cons]
      omega

/-- **KILLED + DODGING = THE TRIE.** -/
theorem mx4_killed_count (s : Nat) : (mx4Killed s).length + (mx4Classes s).length = 3 ^ (s + 1) := by
  unfold mx4Killed mx4Classes
  have h := mx4_filter_not_length (mx4ClassB s) (List.range (3 ^ (s + 1)))
  rw [List.length_range] at h
  omega

/-- Every killed class has a gate row within the level. -/
theorem mx4_killed_gate (s a : Nat) (ha : a ∈ mx4Killed s) :
    ∃ p, 1 ≤ p ∧ p ≤ s + 1 ∧ GSTFourPowerThirdWave.thirdWaveRow a p := by
  have hb : mx4ClassB s a = false := by
    have := ((List.mem_filter).1 ha).2
    simp only [Bool.not_eq_true'] at this
    exact this
  refine Classical.byContradiction (fun hc => ?_)
  rw [mx4ClassB_eq, (mx4DodgeUpTo_iff a (s + 1)).2 (fun p h1 h2 g => hc ⟨p, h1, h2, g⟩)] at hb
  exact Bool.noConfusion hb

/-! ## 7. The gate rows of S7 and S3 on the power's own rows -/

theorem mx4_digit3b_eq (R p : Nat) : GSTCanonicalSevenAxisBridge.digit3 R p = gstDigit R p := rfl

/-- **S7'S CUT-ROW GATE.**  For `q >= 1` the exponent `3^q * c` with `c % 3 = 2` carries a gate at row `q + 1`
(the LTE cut row of the tail energy; S7 `op114_s7_gate_row_happy`). -/
theorem mx4_s7_gate (q c : Nat) (hq : 1 ≤ q) (hc : c % 3 = 2) :
    GSTFourPowerThirdWave.thirdWaveRow (3 ^ q * c) (q + 1) := by
  have h := op114_s7_gate_row_happy q 0 c 0 (by omega) (by rw [Nat.pow_zero, Nat.div_one]; exact hc)
  obtain ⟨hd, hcc⟩ := h
  rw [op114_s7_gate_row_eq_succ q 0 0] at hd hcc
  have e : 3 ^ (q + 0 + 0) * (c / 3 ^ 0) = 3 ^ q * c := by simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
  rw [e] at hd hcc
  rw [mx4_digit3b_eq] at hd
  rw [mx4_carry4_eq] at hcc
  exact (mx4_gate_iff _ (q + 1) (by omega)).2 ⟨hd, hcc⟩

/-- **S7 KILLS THE CLASS `2 * 3^q` (mod `3^(q+1)`) AT LEVEL `q`.** -/
theorem mx4_s7_kill (q K : Nat) (hq : 1 ≤ q) (hK : K % 3 ^ (q + 1) = 2 * 3 ^ q) : ¬ mx4Dodge q K := by
  intro h
  have hd : K = 2 * 3 ^ q + 3 ^ (q + 1) * (K / 3 ^ (q + 1)) := by
    have := Nat.div_add_mod K (3 ^ (q + 1))
    omega
  rw [hd] at h
  have hg : GSTFourPowerThirdWave.thirdWaveRow (2 * 3 ^ q) (q + 1) := by
    have := mx4_s7_gate q 2 hq (by decide)
    rw [Nat.mul_comm (3 ^ q) 2] at this
    exact this
  exact h (q + 1) (by omega) (by omega) ((mx4_gate_periodic (q + 1) (2 * 3 ^ q) (K / 3 ^ (q + 1)) (q + 1) (Nat.le_refl _)).2 hg)

/-- The residue form of the gate Boolean and of the dodge Boolean (kernel-evaluable). -/
theorem mx4GateB_res (K p : Nat) : mx4GateB K p = mx4GateResB (mx4Res K (p + 1)) p := by
  rw [mx4Res_eq]
  exact (mx4GateResB_eq K p).symm

theorem mx4DodgeUpTo_res (K q : Nat) : mx4DodgeUpTo K q = mx4DodgeResUpTo (mx4Res K (q + 1)) q :=
  (mx4DodgeResUpTo_eq K q (mx4Res K (q + 1)) (by rw [mx4Res_eq, Nat.mod_mod])).symm

/-- Rows `<= 6` of `4^(9 b)` depend on `b` modulo `81` only. -/
theorem mx4_nine_b (b : Nat) : 9 * b = 9 * (b % 81) + 3 ^ 6 * (b / 81) := by
  calc 9 * b = 9 * (81 * (b / 81) + b % 81) := by rw [Nat.div_add_mod b 81]
    _ = 9 * (81 * (b / 81)) + 9 * (b % 81) := by rw [Nat.mul_add]
    _ = 9 * (b % 81) + 3 ^ 6 * (b / 81) := by
        rw [← Nat.mul_assoc, show 9 * 81 = 3 ^ 6 from by decide, Nat.add_comm]

/-- Rows `<= 6` of `4^(9 b)` depend on `b` modulo `81` only. -/
theorem mx4_s3_periodic (b p : Nat) (hp : p ≤ 6) :
    GSTFourPowerThirdWave.thirdWaveRow (9 * b) p ↔ GSTFourPowerThirdWave.thirdWaveRow (9 * (b % 81)) p := by
  rw [mx4_nine_b b]
  exact mx4_gate_periodic 6 (9 * (b % 81)) (b / 81) p hp

/-- **S3'S FORCED ROWS, COMPUTED ON THE POWER** (over the 81 residues that fix rows `<= 6` of `4^(9 b)`):
the classes `b ≡ 13, 18 (mod 27)` have their first gate at row 5; the classes `b ≡ 3, 25 (mod 27)` carry a
digit 2 at row 5 with carry 1 (no gate). -/
theorem mx4_s3_table :
    (((List.range 81).filter (fun r => decide (r % 27 = 13))).all
        (fun r => mx4GateResB (mx4Res (9 * r) 6) 5 && mx4DodgeResUpTo (mx4Res (9 * r) 5) 4)) = true ∧
    (((List.range 81).filter (fun r => decide (r % 27 = 18))).all
        (fun r => mx4GateResB (mx4Res (9 * r) 6) 5 && mx4DodgeResUpTo (mx4Res (9 * r) 5) 4)) = true ∧
    (((List.range 81).filter (fun r => decide (r % 27 = 3))).all
        (fun r => decide (mx4Res (9 * r) 6 / 3 ^ 5 % 3 = 2) && decide (4 * (mx4Res (9 * r) 6 % 3 ^ 5) / 3 ^ 5 = 1))) = true ∧
    (((List.range 81).filter (fun r => decide (r % 27 = 25))).all
        (fun r => decide (mx4Res (9 * r) 6 / 3 ^ 5 % 3 = 2) && decide (4 * (mx4Res (9 * r) 6 % 3 ^ 5) / 3 ^ 5 = 1))) = true := by
  decide

theorem mx4_digit_res (K p : Nat) : gstDigit (4 ^ K) p = mx4Res K (p + 1) / 3 ^ p % 3 := by
  rw [mx4Res_eq]
  exact op114_pd_digit_mod (4 ^ K) p p (Nat.le_refl p)

theorem mx4_carry_res (K p : Nat) : gstCarry (4 ^ K) p = 4 * (mx4Res K (p + 1) % 3 ^ p) / 3 ^ p := by
  unfold gstCarry
  rw [show 4 ^ K % 3 ^ p = 4 ^ K % 3 ^ (p + 1) % 3 ^ p from
    (Nat.mod_mod_of_dvd (4 ^ K) (Nat.pow_dvd_pow 3 (Nat.le_succ p))).symm, mx4Res_eq]

theorem mx4_res_periodic (K q t : Nat) : mx4Res (K + 3 ^ q * t) (q + 1) = mx4Res K (q + 1) := by
  rw [mx4Res_eq, mx4Res_eq]
  exact mx4_pow_res_periodic q K t

theorem mx4_res_nine (b : Nat) : mx4Res (9 * b) 6 = mx4Res (9 * (b % 81)) 6 := by
  rw [mx4_nine_b b, show 3 ^ 6 * (b / 81) = 3 ^ 5 * (3 * (b / 81)) from by
    rw [Nat.pow_succ]; exact Nat.mul_assoc (3 ^ 5) 3 (b / 81), mx4_res_periodic]

/-- **S3'S FORCED ROWS ON THE POWER.**  For every `b ≡ 13` or `18 (mod 27)` the exponent `9 b` has its first
gate at row 5 (the row S3 forces a digit 2 into, at carry 0). -/
theorem mx4_s3_kill (b : Nat) (hb : b % 27 = 13 ∨ b % 27 = 18) :
    GSTFourPowerThirdWave.thirdWaveRow (9 * b) 5 ∧
      ∀ p, 1 ≤ p → p ≤ 4 → ¬ GSTFourPowerThirdWave.thirdWaveRow (9 * b) p := by
  have e : b % 81 % 27 = b % 27 := Nat.mod_mod_of_dvd b (by decide : 27 ∣ 81)
  have hall : (mx4GateResB (mx4Res (9 * (b % 81)) 6) 5 && mx4DodgeResUpTo (mx4Res (9 * (b % 81)) 5) 4) = true := by
    rcases hb with h | h
    · have hm : b % 81 ∈ (List.range 81).filter (fun r => decide (r % 27 = 13)) :=
        (List.mem_filter).2 ⟨(List.mem_range).2 (Nat.mod_lt _ (by decide)), decide_eq_true (by rw [e, h])⟩
      exact (List.all_eq_true.1 mx4_s3_table.1) _ hm
    · have hm : b % 81 ∈ (List.range 81).filter (fun r => decide (r % 27 = 18)) :=
        (List.mem_filter).2 ⟨(List.mem_range).2 (Nat.mod_lt _ (by decide)), decide_eq_true (by rw [e, h])⟩
      exact (List.all_eq_true.1 mx4_s3_table.2.1) _ hm
  simp only [Bool.and_eq_true] at hall
  refine ⟨?_, ?_⟩
  · rw [mx4_s3_periodic b 5 (by decide), ← mx4GateB_iff _ 5 (by decide), mx4GateB_res]
    exact hall.1
  · intro p hp1 hp2
    rw [mx4_s3_periodic b p (by omega)]
    intro g
    rw [← mx4DodgeUpTo_res (9 * (b % 81)) 4] at hall
    exact ((mx4DodgeUpTo_iff (9 * (b % 81)) 4).1 hall.2) p hp1 hp2 g

/-- **S3'S DODGING DIGIT TWO.**  For every `b ≡ 3` or `25 (mod 27)` the exponent `9 b` carries a digit 2 at row 5
with carry 1: the forced row is not a gate. -/
theorem mx4_s3_dodging_two (b : Nat) (hb : b % 27 = 3 ∨ b % 27 = 25) :
    gstDigit (4 ^ (9 * b)) 5 = 2 ∧ gstCarry (4 ^ (9 * b)) 5 = 1 := by
  have e : b % 81 % 27 = b % 27 := Nat.mod_mod_of_dvd b (by decide : 27 ∣ 81)
  have hall : (decide (mx4Res (9 * (b % 81)) 6 / 3 ^ 5 % 3 = 2) &&
      decide (4 * (mx4Res (9 * (b % 81)) 6 % 3 ^ 5) / 3 ^ 5 = 1)) = true := by
    rcases hb with h | h
    · have hm : b % 81 ∈ (List.range 81).filter (fun r => decide (r % 27 = 3)) :=
        (List.mem_filter).2 ⟨(List.mem_range).2 (Nat.mod_lt _ (by decide)), decide_eq_true (by rw [e, h])⟩
      exact (List.all_eq_true.1 mx4_s3_table.2.2.1) _ hm
    · have hm : b % 81 ∈ (List.range 81).filter (fun r => decide (r % 27 = 25)) :=
        (List.mem_filter).2 ⟨(List.mem_range).2 (Nat.mod_lt _ (by decide)), decide_eq_true (by rw [e, h])⟩
      exact (List.all_eq_true.1 mx4_s3_table.2.2.2) _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  rw [mx4_digit_res, mx4_carry_res, mx4_res_nine]
  exact hall

/-! ## 8. The exception set -/

theorem mx4_pow_lt (K : Nat) : 4 ^ K < 3 ^ (2 * K + 1) := by
  induction K with
  | zero => rw [Nat.pow_zero]; exact (by decide : (1 : Nat) < 3)
  | succ K ih =>
    have h1 : 4 ^ (K + 1) = 4 ^ K * 4 := Nat.pow_succ 4 K
    have h2 : 3 ^ (2 * (K + 1) + 1) = 3 ^ (2 * K + 1) * 3 ^ 2 := by
      rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 from by omega, Nat.pow_add]
    rw [h1, h2]
    calc 4 ^ K * 4 < 3 ^ (2 * K + 1) * 4 := (Nat.mul_lt_mul_right (show 0 < 4 by decide)).2 ih
      _ ≤ 3 ^ (2 * K + 1) * 3 ^ 2 := Nat.mul_le_mul_left _ (by decide)

/-- Beyond the number: rows `> 2K` of `4^K` carry the digit 0. -/
theorem mx4_digit_zero_high (K p : Nat) (hp : 2 * K < p) : gstDigit (4 ^ K) p = 0 := by
  have hlt : 4 ^ K < 3 ^ p := Nat.lt_of_lt_of_le (mx4_pow_lt K)
    (Nat.pow_le_pow_right (show 0 < 3 from by decide) (by omega))
  unfold gstDigit
  rw [Nat.div_eq_zero_iff.2 (Or.inr hlt), Nat.zero_mod]

/-- **A GATE LIES BELOW THE NUMBER.** -/
theorem mx4_thirdWave_iff (K : Nat) :
    GSTFourPowerThirdWave.thirdWave K ↔ mx4DodgeUpTo K (2 * K + 1) = false := by
  constructor
  · intro ⟨p, hp, hg⟩
    have hle : p ≤ 2 * K + 1 := by
      rcases Nat.lt_or_ge (2 * K + 1) p with h | h
      · have hz := mx4_digit_zero_high K p (by omega)
        rw [(mx4_gate_iff K p hp).1 hg |>.1] at hz
        exact absurd hz (by decide)
      · exact h
    cases hb : mx4DodgeUpTo K (2 * K + 1) with
    | false => rfl
    | true => exact absurd hg ((mx4DodgeUpTo_iff K (2 * K + 1)).1 hb p hp hle)
  · intro h
    refine Classical.byContradiction (fun hc => ?_)
    have hall := (mx4DodgeUpTo_iff K (2 * K + 1)).2 (fun p h1 h2 g => hc ⟨p, h1, g⟩)
    rw [hall] at h
    exact Bool.noConfusion h

/-- The exception Boolean (kernel-evaluable form). -/
def mx4ExceptionB (K : Nat) : Bool := mx4DodgeResUpTo (mx4Res K (2 * K + 2)) (2 * K + 1)

theorem mx4ExceptionB_eq (K : Nat) : mx4ExceptionB K = mx4DodgeUpTo K (2 * K + 1) := by
  unfold mx4ExceptionB
  exact mx4DodgeResUpTo_eq K (2 * K + 1) (mx4Res K (2 * K + 2)) (by rw [mx4Res_eq, Nat.mod_mod])

/-- **EACH OF `0, 1, 2, 3, 4, 7` IS AN EXCEPTION**: no gate at any row of its power. -/
theorem mx4_exceptions : ∀ K : Nat, K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 7 →
    ¬ GSTFourPowerThirdWave.thirdWave K := by
  intro K h
  rcases h with h | h | h | h | h | h <;> subst h <;>
    rw [mx4_thirdWave_iff, ← mx4ExceptionB_eq] <;> decide

theorem mx4CountFrom_zero_iff (p : Nat → Bool) : ∀ (len lo : Nat), mx4CountFrom p lo len = 0 →
    ∀ a, lo ≤ a → a < lo + len → p a = false := by
  intro len
  induction len with
  | zero => intro lo _ a h1 h2; exact absurd h2 (by omega)
  | succ len ih =>
    intro lo h a h1 h2
    have hsplit : mx4CountFrom p lo (len + 1) = (if p lo then 1 else 0) + mx4CountFrom p (lo + 1) len := rfl
    rw [hsplit] at h
    have hlo : p lo = false := by
      cases hb : p lo with
      | false => rfl
      | true => rw [hb] at h; simp at h
    have hrest : mx4CountFrom p (lo + 1) len = 0 := by
      rw [hlo] at h
      simpa using h
    by_cases ha : a = lo
    · subst ha; exact hlo
    · exact ih (lo + 1) hrest a (by omega) (by omega)

/-- The gate Boolean of row `p` in kernel-evaluable form. -/
def mx4GateAtB (K p : Nat) : Bool := mx4GateResB (mx4Res K (p + 1)) p

theorem mx4GateAtB_eq (K p : Nat) : mx4GateAtB K p = mx4GateB K p := (mx4GateB_res K p).symm

/-- **THE GATE COUNT OF ROWS `[lo, lo + 16 * 2^k)`.** -/
def mx4GateCount (K : Nat) : Nat → Nat → Nat
  | 0, lo => mx4CountFrom (mx4GateAtB K) lo 16
  | k + 1, lo => mx4GateCount K k lo + mx4GateCount K k (lo + 16 * 2 ^ k)

theorem mx4GateCount_eq (K : Nat) : ∀ (k lo : Nat), mx4GateCount K k lo = mx4CountFrom (mx4GateAtB K) lo (16 * 2 ^ k) := by
  intro k
  induction k with
  | zero => intro lo; rfl
  | succ k ih =>
    intro lo
    have hpow : 16 * 2 ^ (k + 1) = 16 * 2 ^ k + 16 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    show mx4GateCount K k lo + mx4GateCount K k (lo + 16 * 2 ^ k) = _
    rw [ih lo, ih (lo + 16 * 2 ^ k), hpow, mx4CountFrom_add (mx4GateAtB K) (16 * 2 ^ k) (16 * 2 ^ k) lo]

/-- **NO EXCEPTION AMONG THE EXPONENTS `0..255` EXCEPT THOSE NAMED** (kernel evaluation of two balanced
counters): every `K` in `[8, 256)` has a gate in rows `0..63` (row 0 never gates: `mx4_gate_row_zero`). -/
theorem mx4_exception_count :
    mx4CountBal (fun K => decide (8 ≤ K) && decide (mx4GateCount K 2 0 = 0)) 4 0 = 0 := by decide

theorem mx4_gate_row_zero (K : Nat) : mx4GateB K 0 = false := by
  unfold mx4GateB
  rw [mx4_row_zero]
  rfl

/-- **NO EXCEPTION AMONG THE EXPONENTS `8..255`**: each has a gate in rows `1..63`. -/
theorem mx4_no_exception_row (K : Nat) (h1 : 8 ≤ K) (h2 : K < 256) :
    ∃ p, 1 ≤ p ∧ p < 64 ∧ GSTFourPowerThirdWave.thirdWaveRow K p := by
  have h0 : mx4CountFrom (fun K => decide (8 ≤ K) && decide (mx4GateCount K 2 0 = 0)) 0 (16 * 2 ^ 4) = 0 := by
    rw [← mx4CountBal_eq]
    exact mx4_exception_count
  have hall := (mx4CountFrom_zero_iff _ _ 0 h0) K (Nat.zero_le _) (by rw [Nat.zero_add, show 16 * 2 ^ 4 = 256 from by decide]; exact h2)
  rw [decide_eq_true h1, Bool.true_and] at hall
  have hne : mx4GateCount K 2 0 ≠ 0 := fun h => Bool.noConfusion (hall.symm.trans (decide_eq_true h))
  have hg : mx4CountFrom (mx4GateAtB K) 0 (16 * 2 ^ 2) ≠ 0 := by rw [← mx4GateCount_eq]; exact hne
  refine Classical.byContradiction (fun hc => ?_)
  have hzero : mx4CountFrom (mx4GateAtB K) 0 (16 * 2 ^ 2) = 0 := by
    apply mx4CountFrom_zero
    intro a _ _
    rw [mx4GateAtB_eq]
    apply Bool.eq_false_iff.2
    intro hb
    have hp : 1 ≤ a := by
      cases a with
      | zero => rw [mx4_gate_row_zero] at hb; exact absurd hb (by decide)
      | succ a => exact Nat.succ_le_succ (Nat.zero_le _)
    exact hc ⟨a, hp, (by omega : a < 16 * 2 ^ 2), (mx4GateB_iff K a hp).1 hb⟩
  exact hg hzero

theorem mx4_no_exception (K : Nat) (h1 : 8 ≤ K) (h2 : K < 256) : GSTFourPowerThirdWave.thirdWave K := by
  obtain ⟨p, hp1, _, hg⟩ := mx4_no_exception_row K h1 h2
  exact ⟨p, hp1, hg⟩

/-- The exception exponents lie in the dodging classes of every level. -/
theorem mx4_exception_classes (K s : Nat) (hK : ¬ GSTFourPowerThirdWave.thirdWave K) : mx4Dodge s K :=
  fun p h1 h2 g => hK ⟨p, h1, g⟩

/-- **THE EXCEPTION-SET STATEMENT IS THE DIRECT-EXISTENCE LAW.**  "The exponents without a gate are exactly
`0, 1, 2, 3, 4, 7`" iff every `K >= 5`, `K ≠ 7`, has a gate (GSTFourPowerThirdWave.lean L196). -/
theorem mx4_exception_set_iff_direct :
    (∀ K : Nat, ¬ GSTFourPowerThirdWave.thirdWave K → K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 7) ↔
      GSTFourPowerDirectExistence.FourPowerDirectExistence := by
  rw [GSTFourPowerThirdWave.fourPowerDirectExistence_iff_thirdWave]
  constructor
  · intro h K h5 h7
    refine Classical.byContradiction (fun hc => ?_)
    rcases h K hc with e | e | e | e | e | e <;> subst e <;> first
      | exact absurd h5 (by omega)
      | exact h7 rfl
  · intro h K hc
    rcases Nat.lt_or_ge K 5 with h5 | h5
    · omega
    · by_cases h7 : K = 7
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))
      · exact absurd (h K h5 h7) hc

#print axioms mx4_digitS_eq
#print axioms mx4_digit3_eq
#print axioms mx4_carry4_eq
#print axioms mx4_pow3_pos
#print axioms mx4_band_iff
#print axioms mx4_gate_iff
#print axioms mx4_row_zero
#print axioms mx4_witness_iff_thirdWave
#print axioms mx4_mod_mod
#print axioms mx4_pow_res_periodic
#print axioms mx4_carry_periodic
#print axioms mx4_digit_periodic
#print axioms mx4_band_zero
#print axioms mx4_gate_periodic
#print axioms mx4Dodge
#print axioms mx4GateB
#print axioms mx4GateB_iff
#print axioms mx4DodgeUpTo
#print axioms mx4DodgeUpTo_iff
#print axioms mx4Dodge_iff
#print axioms mx4Dodge_class
#print axioms mx4PowModF
#print axioms mx4PowModF_eq
#print axioms mx4Res
#print axioms mx4Res_eq
#print axioms mx4GateResB
#print axioms mx4GateResB_eq
#print axioms mx4DodgeResUpTo
#print axioms mx4DodgeResUpTo_eq
#print axioms mx4ClassB
#print axioms mx4ClassB_eq
#print axioms mx4Classes_mem
#print axioms mx4Classes_nodup
#print axioms mx4_classes_0
#print axioms mx4_classes_1
#print axioms mx4_classes_2
#print axioms mx4_classes_3
#print axioms mx4_classes_0_list
#print axioms mx4_classes_1_list
#print axioms mx4_classes_2_list
#print axioms mx4CountFrom
#print axioms mx4CountFrom_add
#print axioms mx4CountFrom_zero
#print axioms mx4CountFrom_filter
#print axioms mx4CountBal
#print axioms mx4CountBal_eq
#print axioms mx4_count_split
#print axioms mx4_classes_4
#print axioms mx4_classes_5
#print axioms mx4_classes_6
#print axioms mx4_classes_7
#print axioms mx4_ratio_gt_two_0
#print axioms mx4_ratio_gt_two_1
#print axioms mx4_ratio_gt_two_2
#print axioms mx4_ratio_gt_two_3
#print axioms mx4_ratio_gt_two_4
#print axioms mx4_ratio_gt_two_5
#print axioms mx4_ratio_gt_two_6
#print axioms mx4State
#print axioms mx4NextDigit
#print axioms mx4State_lt_four
#print axioms mx4NextDigit_lt_three
#print axioms mx4_lift_digit
#print axioms mx4_lift_carry
#print axioms mx4_lift_state
#print axioms mx4_lift_iff
#print axioms mx4_lift_gate_iff
#print axioms mx4BadB
#print axioms mx4BadB_iff
#print axioms mx4GateB_lift
#print axioms mx4Lifts
#print axioms mx4ClassB_lift
#print axioms mx4Lifts_eq
#print axioms mx4Lifts_length
#print axioms mx4Lifts_nodup
#print axioms mx4Lifts_mem
#print axioms mx4_lift_inj
#print axioms mx4_pow3_succ
#print axioms mx4Up
#print axioms mx4Up_mem
#print axioms mx4Up_nodup
#print axioms mx4Up_length
#print axioms mx4_count_step
#print axioms mx4_sum_le_sum
#print axioms mx4_count_bounds
#print axioms mx4M
#print axioms mx4M_table
#print axioms mx4_filter_map_filter_length
#print axioms mx4_lifts_state_length
#print axioms mx4_flatMap_filter_length
#print axioms mx4StateClasses
#print axioms mx4StateClasses_nodup
#print axioms mx4_states_rec
#print axioms mx4_group
#print axioms mx4_states_rec_closed
#print axioms mx4_count_partition
#print axioms mx4_states_0
#print axioms mx4_count_lower
#print axioms mx4W
#print axioms mx4_weight_cert
#print axioms mx4Wc
#print axioms mx4_Wc_base
#print axioms mx4_M_vals
#print axioms mx4_Wc_step
#print axioms mx4_thin_weight
#print axioms mx4_thin_count
#print axioms mx4_filter_length_le
#print axioms mx4QuietClasses
#print axioms mx4_quiet_length
#print axioms mx4_quiet_dodge
#print axioms mx4_quiet_le_dodge
#print axioms mx4_quiet_lt_dodge
#print axioms mx4_dodge_le_all
#print axioms mx4_not_dodge_le_pd
#print axioms mx4_quiet_eq_pd_count
#print axioms mx4_dodge_quiet_iff
#print axioms mx4Killed
#print axioms mx4_filter_not_length
#print axioms mx4_killed_count
#print axioms mx4_killed_gate
#print axioms mx4_digit3b_eq
#print axioms mx4_s7_gate
#print axioms mx4_s7_kill
#print axioms mx4GateB_res
#print axioms mx4DodgeUpTo_res
#print axioms mx4_nine_b
#print axioms mx4_s3_periodic
#print axioms mx4_s3_table
#print axioms mx4_digit_res
#print axioms mx4_carry_res
#print axioms mx4_res_periodic
#print axioms mx4_res_nine
#print axioms mx4_s3_kill
#print axioms mx4_s3_dodging_two
#print axioms mx4_pow_lt
#print axioms mx4_digit_zero_high
#print axioms mx4_thirdWave_iff
#print axioms mx4ExceptionB
#print axioms mx4ExceptionB_eq
#print axioms mx4_gate_row_zero
#print axioms mx4_gate_row_zero
#print axioms mx4_no_exception_row
#print axioms mx4_no_exception
#print axioms mx4_exceptions
#print axioms mx4CountFrom_zero_iff
#print axioms mx4GateAtB
#print axioms mx4GateAtB_eq
#print axioms mx4_exception_count
#print axioms mx4GateCount
#print axioms mx4_no_exception
#print axioms mx4_exception_classes
#print axioms mx4_exception_set_iff_direct
