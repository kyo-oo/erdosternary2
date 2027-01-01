/-
rA19b_towerhalf.lean — SELECTOR ROUND r19b — THE TOWER HALF OF THE GATE IN ITS EXACT FORM, THE
CORRECTED TOWER PRIMITIVE, THE DEPTH LAW AND THE STATUS OF THE NO-DUST STATEMENT (Operation 114,
session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1a_roof`, `r1b_runs`, `r1d_statement`,
`r4a_kill`, `r4d_element`, `r5b_order`, `r7b_modpow`, `r8c_omegatail`, `rA11a_ustar`,
`rA15a_tower`, `rA17b_rowlattice`, `rA17d_dust`, all of them earlier lane modules).  No
placeholders, no new axioms, no kernel-bypass tactics, no `exponentiation.threshold` option.  Kernel
evaluation (`decide`) only on closed constants: the dust of the cores 7 (levels 14, 15) and 5215
(levels 27, 28) through the modular mirror `R17D.dustAtB` / `R17D.dustTestB`, and a few modular
digits `R7B.digitMod` of the sheet powers of the cores 22 and 5215 (the kernel never forms a power
`4 ^ K` with K above the default threshold).

Digit convention of the lane: `d p x = x / 3 ^ p % 3`.  The monolith's `omegaCutWord` is
`R8C.omegaCutWord`, its level dust is `R17D.DustAt` / `R17D.dustTest`, and its survivor dust is
`R15A.omega_diagonal_survivor_dust`.

THE PICTURE (exact arithmetic first, `../scripts/r19b_check.py`).
  * Stability of the cascade unit (`R11A.e_congr_mod`): for `s ≥ j` the trit `j` of `e s * core` is
    the trit `j` of `e j * core`.  With the observer law `R15A.omega_observed_digit` this is the
    dictionary of `R17D.dust_level_iff_digit`: for `2 ≤ j ≤ s` the digit `s + 1 + j` of the sheet-`s`
    power `4 ^ (3 ^ s * core)` is 2 exactly when the level-`(j + 1)` dust test of the core fails.
  * So the window dodge of the verbatim tower primitive (the levels `3 .. s + 1` of the sheet's
    tower word) IS the level-`(s + 1)` dust of the core (`window_dodge_iff_dustAt`), and for a
    family core it says that the sheet power is quiet in its digits `0 .. 2 s + 1`
    (`dustAt_iff_sheet_quiet_window`).
  * The digits `2 s + 2, 2 s + 3, …` of a sheet power are trits `s + 1, s + 2, …` of the sheet's cut
    word `omegaCutWord s core`, and these are NOT read by any dust test: a core in the dust through
    level 27 (the core 5215) has all of its sheets firing, at or beyond their sheet rows
    (`receipt_5215`); the core 7 is in the dust through level 14 and its sheet-1 power fires at its
    sheet row (`refuted_dust_gives_quiet_sheet`).  Therefore "the sheet power fires iff the core is
    outside the dust" does not hold at finite levels, and the exact tower half is not a dust
    statement.

CONTENTS.
  Part 0 — the tower family (`core ≡ 4 or 7 (mod 9)`, `s ≥ 1`): its sheet powers are quiet in the
    digits `0 .. s + 2` (`family_sheet_quiet_window`), and `12 ≤ 3 ^ s * core`.
  Part 1 — the stability of the sheet word (`sheet_word_stable`, `sheet_digit_stable`) and the
    dictionary at the window (`sheet_digit_iff_diagonal_test`, `window_dodge_iff_dustAt`,
    `dustAt_iff_sheet_quiet_window`, `dust_iff_every_sheet`, `dust_iff_all_sheets_quiet`).
  Part 2 — THE EXACT TOWER HALF `TowerHalf` (every tower-family exponent owns a digit 2):
    `tower_half_of_gate`, `gate_of_row_and_tower_half`, `gate_iff_row_and_tower_half`.
  Part 3 — THE CORRECTED TOWER PRIMITIVE `TowerPrimitiveExact` (window dodge ⟹ a fire at depth
    `≥ s + 1`, the sheet row included): `tower_primitive_exact_iff : TowerPrimitiveExact ↔
    TowerHalf`, `tower_primitive_exact_iff_dust`.
  Part 4 — the verbatim primitive: `tower_primitive_exact_of_verbatim`,
    `gate_of_verbatim_and_row`, and the receipt `receipt_sheet_row_22` (at `(s, core) = (1, 22)`
    the window dodge holds and the first fire is at the sheet row, the depth `s + 1` that the
    verbatim bound `s + 2` excludes).  `TowerHalf → tailF_tower_primitive` stays open.
  Part 5 — the no-dust statement `NoTowerDust` and the no-dodging-core form `NoDodgingCore`
    (`no_dodging_core_iff`), the least diagonal level (`dustTest_iff_no_diagonal_fire`,
    `sheet_digit_iff_diagonal_fire`, `least_diagonal_level`), what the no-dust statement buys
    (`no_dust_tower_dies`), and the
    receipts `dust_seven_fourteen`, `family_dust_immortal`, `receipt_5215` that separate it from
    the tower half at finite levels.  `Gate → NoTowerDust` and `NoTowerDust → TowerHalf` are open.
  Part 6 — THE DEPTH LAW (`depth_law`, `first_fire_at_least_level`).
  Part 7 — kernel receipts: `tower_half_below_2187`, the refuted level forms
    (`refuted_no_dust_twelve`, `refuted_family_dust_empty_three`).
-/

import spine
import quiet_tree
import r1a_roof
import r1b_runs
import r1d_statement
import r4a_kill
import r4d_element
import r5b_order
import r7b_modpow
import r8c_omegatail
import rA11a_ustar
import rA15a_tower
import rA17b_rowlattice
import rA17d_dust

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
set_option autoImplicit false

namespace R19B

open R8C

/-! ### Part 0 — the tower family and its quiet window -/

/-- A tower-family core (congruent to 4 or 7 modulo 9) is one modulo three. -/
theorem family_mod_three (core : Nat) (h : core % 9 = 4 ∨ core % 9 = 7) : core % 3 = 1 := by
  rcases h with h4 | h7 <;> omega

/-- The cut word of a sheet `s ≥ 1` is `7 * core` modulo 9 (`R8C.cut_word_mod9`), so for a family
core its digit 1 is 0 or 1, never 2. -/
theorem family_cut_digit_one (s core : Nat) (hs : 1 ≤ s)
    (h : core % 9 = 4 ∨ core % 9 = 7) : d 1 (omegaCutWord s core) ≠ 2 := by
  apply (R17D.window_ne_two_iff (omegaCutWord s core) 1).mpr
  rw [show (3 : Nat) ^ (1 + 1) = 9 from by decide, show (3 : Nat) ^ 1 = 3 from by decide,
    R8C.cut_word_mod9 s core hs, Nat.mul_mod]
  rcases h with h4 | h7
  · rw [h4]; decide
  · rw [h7]; decide

/-- Position `s + 2` of the sheet-`s` power of a family core is not 2. -/
theorem family_sheet_quiet_two (s core : Nat) (hs : 1 ≤ s)
    (h : core % 9 = 4 ∨ core % 9 = 7) : d (s + 2) (4 ^ (3 ^ s * core)) ≠ 2 := by
  have hd : d (s + 2) (4 ^ (3 ^ s * core)) = d 1 (omegaCutWord s core) := by
    rw [show s + 2 = s + 1 + 1 from by omega]
    exact R8C.cut_digits s core 1
  rw [hd]
  exact family_cut_digit_one s core hs h

/-- The digits `0 .. s + 1` of the sheet-`s` power of a core one modulo three are not 2 (the
lane's `R17D.towerSurv_iff_sheet_digits` at level one). -/
theorem sheet_quiet_low (s core : Nat) (hc1 : core % 3 = 1) :
    ∀ p : Nat, p ≤ s + 1 → d p (4 ^ (3 ^ s * core)) ≠ 2 := by
  have hsurv : R17D.TowerSurv 1 core := by
    refine ⟨hc1, ?_⟩
    intro k hk2 hk1
    exact absurd hk2 (by omega)
  exact ((R17D.towerSurv_iff_sheet_digits s 1 core (by omega)).mp hsurv).2

/-- THE FAMILY'S QUIET WINDOW.  For a sheet `s ≥ 1` and a family core the digits `0 .. s + 2` of
the sheet power `4 ^ (3 ^ s * core)` are not 2. -/
theorem family_sheet_quiet_window (s core : Nat) (hs : 1 ≤ s)
    (h : core % 9 = 4 ∨ core % 9 = 7) :
    ∀ p : Nat, p ≤ s + 2 → d p (4 ^ (3 ^ s * core)) ≠ 2 := by
  intro p hp
  rcases Nat.lt_or_ge p (s + 2) with hlt | hge
  · exact sheet_quiet_low s core (family_mod_three core h) p (by omega)
  · have hp2 : p = s + 2 := by omega
    subst hp2
    exact family_sheet_quiet_two s core hs h

/-- A tower-family exponent of a sheet `s ≥ 1` is at least 12. -/
theorem family_exponent_ge (s core : Nat) (hs : 1 ≤ s) (h : core % 9 = 4 ∨ core % 9 = 7) :
    12 ≤ 3 ^ s * core := by
  have h3s : 3 ≤ 3 ^ s := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [Nat.pow_succ]
    have hpos := three_pow_pos t
    omega
  have hc : 4 ≤ core := by
    rcases h with h4 | h7 <;> omega
  calc 12 = 3 * 4 := by decide
    _ ≤ 3 ^ s * core := Nat.mul_le_mul h3s hc

/-! ### Part 1 — the dictionary at the window -/

/-- **THE STABILITY OF THE SHEET WORD.**  For `j ≤ s` the window of `j + 1` columns of the sheet
word `e s * core` is the window of the sheet word `e j * core` (the cascade unit `e` is stable,
`R11A.e_congr_mod`): the sheet-`s` digit at depth `j` is the sheet-`j` digit at depth `j`. -/
theorem sheet_word_stable (s j core : Nat) (hj : j ≤ s) :
    (e s * core) % 3 ^ (j + 1) = (e j * core) % 3 ^ (j + 1) := by
  rw [Nat.mul_comm (e s) core, ← R11A.mul_mod_right_cancel core (e s) (3 ^ (j + 1)),
    R11A.e_congr_mod j s hj, R11A.mul_mod_right_cancel core (e j) (3 ^ (j + 1)),
    Nat.mul_comm (e j) core]

/-- The stability in digit form: for `j ≤ s` the trit `j` of `e s * core` is the trit `j` of
`e j * core`. -/
theorem sheet_digit_stable (s j core : Nat) (hj : j ≤ s) :
    d j (e s * core) = d j (e j * core) :=
  digit_eq_of_mod (k := j + 1) (p := j) (Nat.le_refl _) (sheet_word_stable s j core hj)

/-- **THE SHEET DIGIT IS THE DIAGONAL TEST.**  For `2 ≤ j ≤ s` the digit `s + 1 + j` of the
sheet-`s` power `4 ^ (3 ^ s * core)` is not 2 exactly when the level-`(j + 1)` dust test of the
core passes (the lane's dictionary `R17D.dust_level_iff_digit`). -/
theorem sheet_digit_iff_diagonal_test (s j core : Nat) (_hj2 : 2 ≤ j) (hjs : j ≤ s) :
    d (s + 1 + j) (4 ^ (3 ^ s * core)) ≠ 2 ↔ R17D.dustTest (j + 1) core := by
  rw [show s + 1 + j = s + (j + 1) from by omega]
  exact (R17D.dust_level_iff_digit s (j + 1) core (by omega) (by omega)).symm

/-- THE WINDOW DODGE IS THE LEVEL DUST.  The dodge hypothesis of the tower primitive at the sheet
`s` — the levels `3 .. s + 1` of the sheet's tower word `omegaCutWord s 1 * core` — holds exactly
when the core carries the level-`(s + 1)` dust. -/
theorem window_dodge_iff_dustAt (s core : Nat) :
    (∀ k : Nat, 3 ≤ k → k ≤ s + 1 → (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)) ↔
      R17D.DustAt (s + 1) core := by
  constructor
  · intro h k hk3 hks
    rw [← R15A.omega_tower_word_mod_chain core k s (by omega)]
    exact h k hk3 hks
  · intro h k hk3 hks
    rw [R15A.omega_tower_word_mod_chain core k s (by omega)]
    exact h k hk3 hks

/-- THE DICTIONARY AT THE WINDOW.  For a sheet `s ≥ 1` and a family core: the core carries the
level-`(s + 1)` dust exactly when the sheet power `4 ^ (3 ^ s * core)` is quiet in its digits
`0 .. 2 s + 1`. -/
theorem dustAt_iff_sheet_quiet_window (s core : Nat) (hs : 1 ≤ s)
    (h : core % 9 = 4 ∨ core % 9 = 7) :
    R17D.DustAt (s + 1) core ↔
      ∀ p : Nat, p ≤ 2 * s + 1 → d p (4 ^ (3 ^ s * core)) ≠ 2 := by
  constructor
  · intro hd p hp
    rcases Nat.lt_or_ge p (s + 3) with hlt | hge
    · exact family_sheet_quiet_window s core hs h p (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, p = s + k := ⟨p - s, by omega⟩
      exact (R17D.dust_level_iff_digit s k core (by omega) (by omega)).mp
        (hd k (by omega) (by omega))
  · intro hq k hk3 hks
    exact (R17D.dust_level_iff_digit s k core (by omega) (by omega)).mpr (hq (s + k) (by omega))

/-- THE DUST READ ON EVERY SHEET.  A core is in the survivor dust exactly when it carries the
level-`(s + 1)` dust at every sheet `s`. -/
theorem dust_iff_every_sheet (core : Nat) :
    R15A.omega_diagonal_survivor_dust core ↔ ∀ s : Nat, R17D.DustAt (s + 1) core := by
  constructor
  · intro h s k hk3 _
    exact h k hk3
  · intro h k hk3
    exact h (k - 1) k hk3 (by omega)

/-- THE DUST IN DIGITS.  For a family core: the core is in the survivor dust exactly when every
sheet power `4 ^ (3 ^ s * core)` with `s ≥ 1` is quiet in its digits `0 .. 2 s + 1`. -/
theorem dust_iff_all_sheets_quiet (core : Nat) (h : core % 9 = 4 ∨ core % 9 = 7) :
    R15A.omega_diagonal_survivor_dust core ↔
      ∀ s : Nat, 1 ≤ s → ∀ p : Nat, p ≤ 2 * s + 1 → d p (4 ^ (3 ^ s * core)) ≠ 2 := by
  rw [dust_iff_every_sheet]
  constructor
  · intro hds s hs
    exact (dustAt_iff_sheet_quiet_window s core hs h).mp (hds s)
  · intro hds s
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · intro k hk3 hk1
      exact absurd hk3 (by omega)
    · exact (dustAt_iff_sheet_quiet_window s core hs h).mpr (hds s hs)

/-! ### Part 2 — the exact tower half -/

/-- **THE EXACT TOWER HALF OF THE GATE.**  Every exponent `3 ^ s * core` of a sheet `s ≥ 1` with a
three-free core congruent to 4 or 7 modulo 9 owns a ternary digit 2. -/
def TowerHalf : Prop :=
  ∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) →
    ∃ p : Nat, d p (4 ^ (3 ^ s * core)) = 2

/-- THE TOWER HALF IS A CONSEQUENCE OF THE GATE: a tower-family exponent is at least 12. -/
theorem tower_half_of_gate (hG : R1D.Gate) : TowerHalf := by
  intro s core hs _ hcore
  exact R1D.exists_digit_of_not_quiet (4 ^ (3 ^ s * core))
    (hG _ (Nat.le_trans (by decide) (family_exponent_ge s core hs hcore)))

/-- THE GATE FROM THE ROW HALF AND THE TOWER HALF.  If every hard exponent `c ≥ 5` whose class
survives level 5 owns a digit 2 beyond column 5, and every tower-family exponent owns a digit 2,
then no exponent `K ≥ 5` has a quiet power.  (The proof is the lane's `R17B.exact_row_tower` with
its tower input replaced by the exact tower half: a quiet power `K = 3 ^ s * core` has the sheet
class of its core; at sheet zero the core is hard and its class survives level 5, so `RowExact 5`
kills it; at a sheet `s ≥ 1` the core is 4 or 7 modulo 9 and the tower half kills it.) -/
theorem gate_of_row_and_tower_half (hRow : R17B.RowExact 5) (hTower : TowerHalf) : R1D.Gate := by
  intro K hK hq
  obtain ⟨hm, hc3⟩ := v3_spec K (by omega)
  have hcore : ¬ 3 ∣ K / 3 ^ v3 K := fun hd => hc3 (Nat.dvd_iff_mod_eq_zero.mp hd)
  have hq' : ∀ p, d p (4 ^ (3 ^ v3 K * (K / 3 ^ v3 K))) ≠ 2 := by
    intro p
    rw [← hm]
    exact hq p
  obtain ⟨hres, _hB1, _hB2, _hC, _hE, _hD⟩ :=
    R8C.tail_clauses_of_quiet (v3 K) (K / 3 ^ v3 K) hcore hq'
  rcases Nat.eq_zero_or_pos (v3 K) with hs0 | hs1
  · simp only [hs0, Nat.pow_zero, Nat.one_mul, Nat.div_one] at hres
    have hhard : R17B.hard K := by
      rcases hres with h4 | ⟨_, h1⟩ | ⟨h1s, _⟩
      · exact Or.inr h4
      · exact Or.inl h1
      · exact absurd h1s (by omega)
    have hhard' : R17B.hard (K % 3 ^ 5) := by
      have hm9 : K % 3 ^ 5 % 9 = K % 9 := R17B.hard_mod 5 K (by decide)
      unfold R17B.hard at hhard ⊢
      omega
    have hmem : K % 3 ^ 5 ∈ R17B.rowSurv 5 := by
      refine (R17B.mem_rowSurv 5 (by decide) (K % 3 ^ 5) (Nat.mod_lt _ (three_pow_pos 5))).mpr
        ⟨hhard', ?_⟩
      intro q hq6
      rw [← R4A.digits_below_mod' 5 K q (by omega)]
      exact hq q
    obtain ⟨j, _, hj⟩ := hRow K hK hhard hmem
    exact hq j hj
  · have hc47 : (K / 3 ^ v3 K) % 9 = 4 ∨ (K / 3 ^ v3 K) % 9 = 7 := by
      rcases hres with h4 | ⟨hs0', _⟩ | ⟨_, h7⟩
      · exact Or.inl h4
      · exact absurd hs0' (by omega)
      · exact Or.inr h7
    obtain ⟨p, hp⟩ := hTower (v3 K) (K / 3 ^ v3 K) hs1 hcore hc47
    have hK' : 4 ^ K = 4 ^ (3 ^ v3 K * (K / 3 ^ v3 K)) := congrArg (fun k : Nat => 4 ^ k) hm
    refine hq p ?_
    rw [hK']
    exact hp

/-- **THE EXACT DECOMPOSITION OF THE GATE.**  The gate holds exactly when the row half
`R17B.RowExact 5` and the tower half `TowerHalf` hold. -/
theorem gate_iff_row_and_tower_half : R1D.Gate ↔ R17B.RowExact 5 ∧ TowerHalf :=
  ⟨fun hG => ⟨R17B.rowExact_of_gate hG 5 (by decide), tower_half_of_gate hG⟩,
   fun h => gate_of_row_and_tower_half h.1 h.2⟩

/-! ### Part 3 — the corrected tower primitive -/

/-- A digit 2 is a window in the top third (the converse of `R17D.window_ne_two_iff`). -/
theorem window_ge_of_digit_two (x n : Nat) (h : d n x = 2) : 2 * 3 ^ n ≤ x % 3 ^ (n + 1) := by
  by_cases hw : x % 3 ^ (n + 1) < 2 * 3 ^ n
  · exact absurd h ((R17D.window_ne_two_iff x n).mpr hw)
  · omega

/-- **THE CORRECTED TOWER PRIMITIVE.**  For a sheet `s ≥ 1` and a family core: if the sheet's
window dodges (the levels `3 .. s + 1` of the tower word stay below the top third), then the
sheet's cut word fires its top third at some depth `i ≥ s + 1` — the sheet row `2 s + 2`
(depth `s + 1`) included.  The verbatim primitive `R15A.tailF_tower_primitive` demands `s + 2 ≤ i`;
that bound is not reached when the first fire is at the sheet row (`receipt_sheet_row_22`). -/
def TowerPrimitiveExact : Prop :=
  ∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) →
    (∀ k : Nat, 3 ≤ k → k ≤ s + 1 →
      (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)) →
      ∃ i : Nat, s + 1 ≤ i ∧
        2 * 3 ^ i ≤ (omegaCutWord s core) % 3 ^ (i + 1)

/-- The corrected primitive follows from the tower half: under the window dodge the sheet power
is quiet through position `2 s + 1`, so its digit 2 lies at a position `s + 1 + i` with `i ≥ s + 1`. -/
theorem tower_primitive_exact_of_half (h : TowerHalf) : TowerPrimitiveExact := by
  intro s core hs hfree hfam hdodge
  have hquiet := (dustAt_iff_sheet_quiet_window s core hs hfam).mp
    ((window_dodge_iff_dustAt s core).mp hdodge)
  obtain ⟨p, hp⟩ := h s core hs hfree hfam
  have hp2 : 2 * s + 2 ≤ p := by
    rcases Nat.lt_or_ge p (2 * s + 2) with hlt | hge
    · exact absurd hp (hquiet p (by omega))
    · exact hge
  refine ⟨p - (s + 1), by omega, ?_⟩
  have hd : d (s + 1 + (p - (s + 1))) (4 ^ (3 ^ s * core))
      = d (p - (s + 1)) (omegaCutWord s core) := R8C.cut_digits s core (p - (s + 1))
  rw [show s + 1 + (p - (s + 1)) = p from by omega] at hd
  rw [hd] at hp
  exact window_ge_of_digit_two _ _ hp

/-- The tower half follows from the corrected primitive: if the window dodges, the primitive
fires the sheet; if not, some level `k ≤ s + 1` of the diagonal is in the top third and the blade
kills the sheet at depth `k - 1`. -/
theorem tower_half_of_primitive_exact (h : TowerPrimitiveExact) : TowerHalf := by
  intro s core hs hfree hfam
  by_cases hdodge : ∀ k : Nat, 3 ≤ k → k ≤ s + 1 →
      (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)
  · obtain ⟨i, _, hfire⟩ := h s core hs hfree hfam hdodge
    exact ⟨s + 1 + i, R15A.tower_observation_digit_two s core i hfire⟩
  · have hex : ∃ k : Nat, 3 ≤ k ∧ k ≤ s + 1 ∧
        ¬ (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1) := by
      apply Classical.byContradiction
      intro hc
      apply hdodge
      intro k hk3 hks
      by_cases hlt : (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)
      · exact hlt
      · exact absurd ⟨k, hk3, hks, hlt⟩ hc
    obtain ⟨k, hk3, hks, hno⟩ := hex
    rw [R15A.omega_tower_word_mod_chain core k s (by omega)] at hno
    have hfire : 2 * 3 ^ (k - 1) ≤ (omegaCutWord (k - 1) 1 * core) % 3 ^ k := by omega
    exact ⟨s + k, R15A.omega_tower_kill_of_diagonal_two core k s (by omega) (by omega)
      (R15A.omega_diagonal_two_universal k core (by omega) hfire)⟩

/-- **THE CORRECTED PRIMITIVE IS THE TOWER HALF.**  `TowerPrimitiveExact` and `TowerHalf` are
interchangeable. -/
theorem tower_primitive_exact_iff : TowerPrimitiveExact ↔ TowerHalf :=
  ⟨tower_half_of_primitive_exact, tower_primitive_exact_of_half⟩

/-- The corrected primitive with its hypothesis in dust form. -/
theorem tower_primitive_exact_iff_dust :
    TowerPrimitiveExact ↔
      ∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) →
        R17D.DustAt (s + 1) core →
          ∃ i : Nat, s + 1 ≤ i ∧ 2 * 3 ^ i ≤ (omegaCutWord s core) % 3 ^ (i + 1) := by
  constructor
  · intro h s core hs hfree hfam hd
    exact h s core hs hfree hfam ((window_dodge_iff_dustAt s core).mpr hd)
  · intro h s core hs hfree hfam hd
    exact h s core hs hfree hfam ((window_dodge_iff_dustAt s core).mp hd)

/-! ### Part 4 — the verbatim primitive -/

/-- THE VERBATIM PRIMITIVE IMPLIES THE CORRECTED ONE.  `R15A.tailF_tower_primitive` has the same
hypothesis and the stronger conclusion `s + 2 ≤ i`. -/
theorem tower_primitive_exact_of_verbatim (h : R15A.tailF_tower_primitive) :
    TowerPrimitiveExact := by
  intro s core hs hfree hfam hdodge
  obtain ⟨i, hi, hfire⟩ := h s core hs hfree hfam hdodge
  exact ⟨i, by omega, hfire⟩

/-- The gate from the verbatim tower primitive and the row half, through the exact half (the
lane's `R17B.exact_row_tower` is this implication). -/
theorem gate_of_verbatim_and_row (hV : R15A.tailF_tower_primitive) (hRow : R17B.RowExact 5) :
    R1D.Gate :=
  gate_of_row_and_tower_half hRow
    (tower_half_of_primitive_exact (tower_primitive_exact_of_verbatim hV))

/-- KERNEL RECEIPT (the audit's remark on the verbatim primitive, at its smallest instance).  At
`(s, core) = (1, 22)` the core is a three-free family core, the window dodge holds (its window
`3 ≤ k ≤ 2` is empty), and the sheet power `4 ^ (3 * 22)` fires first at position 4 = `2 s + 2`,
its sheet row: positions 0 .. 3 are not 2, position 4 is 2, positions 5, 6, 7 are not 2, and the
next fire is at position 8 (depth 6).  The first fire has depth `s + 1 = 2`, which the verbatim
bound `s + 2` excludes; the verbatim conclusion at this pair is reached only by the second fire.
So the bound `s + 1` of `TowerPrimitiveExact` is attained and the first-fire argument does not
prove `TowerHalf → R15A.tailF_tower_primitive`. -/
theorem receipt_sheet_row_22 :
    (∀ k : Nat, 3 ≤ k → k ≤ 1 + 1 → (omegaCutWord 1 1 * 22) % 3 ^ k < 2 * 3 ^ (k - 1)) ∧
      22 % 9 = 4 ∧ ¬ 3 ∣ 22 ∧
      (∀ p : Nat, p < 4 → R7B.digitMod (3 ^ 1 * 22) p ≠ 2) ∧
      R7B.digitMod (3 ^ 1 * 22) 4 = 2 ∧
      R7B.digitMod (3 ^ 1 * 22) 5 ≠ 2 ∧ R7B.digitMod (3 ^ 1 * 22) 6 ≠ 2 ∧
      R7B.digitMod (3 ^ 1 * 22) 7 ≠ 2 ∧ R7B.digitMod (3 ^ 1 * 22) 8 = 2 := by
  refine ⟨fun _ hk3 hks => absurd hk3 (by omega), by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-! ### Part 5 — the no-dust statement -/

/-- **THE NO-DUST STATEMENT.**  No three-free family core is in the survivor dust (the cores whose
scaled diagonal dodges the top third at every level from three upward).  The sheet index `s` does
not occur in the body: the statement is about the core alone. -/
def NoTowerDust : Prop :=
  ∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) →
    ¬ R15A.omega_diagonal_survivor_dust core

/-- The no-dust statement phrased with the cut word: a family core dodging the top third at every
level from three upward does not exist. -/
def NoDodgingCore : Prop :=
  ∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) →
    (∀ k : Nat, 3 ≤ k → (omegaCutWord (k - 1) 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)) → False

/-- The two phrasings of the no-dust statement are the same statement. -/
theorem no_dodging_core_iff : NoDodgingCore ↔ NoTowerDust := by
  constructor
  · intro h s core hs hfree hfam hdust
    exact h s core hs hfree hfam hdust
  · intro h s core hs hfree hfam hdodge
    exact h s core hs hfree hfam hdodge

/-- The level-`k` dust test is the diagonal fire at level `k`: the test passes exactly when the
primitive diagonal `4 ^ (3 ^ (k - 1) * core)` has no digit 2 at `2 k - 1`. -/
theorem dustTest_iff_no_diagonal_fire (k core : Nat) (hk : 1 ≤ k) :
    R17D.dustTest k core ↔ d (2 * k - 1) (4 ^ (3 ^ (k - 1) * core)) ≠ 2 := by
  unfold R17D.dustTest
  rw [R17D.dust_level_iff_digit (k - 1) k core (by omega) (by omega),
    show k - 1 + k = 2 * k - 1 from by omega]

/-- **THE SHEET DIGIT IS THE DIAGONAL FIRE.**  For `2 ≤ j ≤ s` the digit `s + 1 + j` of the
sheet-`s` power is 2 exactly when the diagonal `4 ^ (3 ^ j * core)` fires at `2 j + 1`: every
sheet from `j` on reads the same diagonal level `j + 1`. -/
theorem sheet_digit_iff_diagonal_fire (s j core : Nat) (hj2 : 2 ≤ j) (hjs : j ≤ s) :
    d (s + 1 + j) (4 ^ (3 ^ s * core)) = 2 ↔
      d (2 * (j + 1) - 1) (4 ^ (3 ^ ((j + 1) - 1) * core)) = 2 := by
  have h := (sheet_digit_iff_diagonal_test s j core hj2 hjs).trans
    (dustTest_iff_no_diagonal_fire (j + 1) core (by omega))
  constructor
  · intro hA
    exact Classical.byContradiction fun hB => (h.mpr hB) hA
  · intro hB
    exact Classical.byContradiction fun hA => (h.mp hA) hB

/-- **THE LEAST DIAGONAL LEVEL.**  For a core outside the dust there is a level `k ≥ 3` that fails
the dust test, with every smaller level from three upward passing it (so the core carries the
level-`(k - 1)` dust), and from that level on the whole tower is dead: every sheet `S ≥ k - 1`
owns its digit 2 at position `S + k` (depth `k - 1`). -/
theorem least_diagonal_level (core : Nat) (h : ¬ R15A.omega_diagonal_survivor_dust core) :
    ∃ k : Nat, 3 ≤ k ∧ R17D.DustAt (k - 1) core ∧ ¬ R17D.dustTest k core ∧
      ∀ S : Nat, k - 1 ≤ S → d (S + k) (4 ^ (3 ^ S * core)) = 2 := by
  have hex : ∃ k : Nat, 3 ≤ k ∧ ¬ R17D.dustTest k core := by
    apply Classical.byContradiction
    intro hc
    apply h
    intro k hk3
    by_cases hlt : (omegaCutWord (k - 1) 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)
    · exact hlt
    · exact absurd ⟨k, hk3, hlt⟩ hc
  obtain ⟨k, ⟨hk3, hkfire⟩, hmin⟩ :=
    R1A.nat_least_witness (p := fun k => 3 ≤ k ∧ ¬ R17D.dustTest k core) hex
  refine ⟨k, hk3, ?_, hkfire, ?_⟩
  · intro k' hk3' hk'
    apply Classical.byContradiction
    intro hno
    have hle : k ≤ k' := hmin k' ⟨hk3', hno⟩
    omega
  · intro S hS
    have hno : ¬ (omegaCutWord (k - 1) 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1) := hkfire
    have hfire : 2 * 3 ^ (k - 1) ≤ (omegaCutWord (k - 1) 1 * core) % 3 ^ k := by omega
    exact R15A.omega_tower_kill_of_diagonal_two core k S (by omega) (by omega)
      (R15A.omega_diagonal_two_universal k core (by omega) hfire)

/-- WHAT THE NO-DUST STATEMENT BUYS.  Under `NoTowerDust` every family core has a diagonal level
`k ≥ 3` from which its whole tower dies at depth `k - 1`; and every sheet `s` below that level
(`s + 1 ≤ k - 1`) dodges its window, so the fire of such a sheet — if it fires at all — lies at or
beyond its sheet row (`dustAt_iff_sheet_quiet_window`).  The sheets below the diagonal level are
the residual of the no-dust statement: whether they fire is not decided by it
(`receipt_5215`: the least diagonal level of the core 5215 is 28 and its sheets 1 .. 4 fire at
or beyond their sheet rows). -/
theorem no_dust_tower_dies (h : NoTowerDust) (s core : Nat) (hs : 1 ≤ s) (hfree : ¬ 3 ∣ core)
    (hfam : core % 9 = 4 ∨ core % 9 = 7) :
    ∃ k : Nat, 3 ≤ k ∧ (∀ S : Nat, k - 1 ≤ S → d (S + k) (4 ^ (3 ^ S * core)) = 2) ∧
      (s + 1 ≤ k - 1 → R17D.DustAt (s + 1) core) := by
  obtain ⟨k, hk3, hdust, _hno, hdies⟩ := least_diagonal_level core (h s core hs hfree hfam)
  exact ⟨k, hk3, hdies, fun hs' => R17D.dust_at_mono (s + 1) (k - 1) core hs' hdust⟩

/-- KERNEL RECEIPT (by the modular mirror of the lane): the family core 7 (7 modulo 9) carries
the level-14 dust and leaves the dust at level 15. -/
theorem dust_seven_fourteen : R17D.DustAt 14 7 ∧ ¬ R17D.DustAt 15 7 := by
  refine ⟨(R17D.dustAtB_iff 14 7).mp (by decide), ?_⟩
  intro hd
  have h15 : R17D.dustTest 15 7 := hd 15 (by decide) (by decide)
  have hb : R17D.dustTestB 15 7 = false := by decide
  have hb' : R17D.dustTestB 15 7 = true := (R17D.dustTestB_iff 15 7 (by decide)).mpr h15
  rw [hb] at hb'
  exact Bool.noConfusion hb'

/-- **THE FAMILY DUST IS IMMORTAL.**  At every level `m ≥ 3` there is a core congruent to 7 modulo
9 that carries the level-`m` dust: the dust children `c + j * 3 ^ m` of a level-`m` dust core keep
its class modulo 9 for `m ≥ 2`.  So no finite-level form of "no family core in the dust" holds. -/
theorem family_dust_immortal : ∀ m : Nat, 3 ≤ m → ∃ c : Nat, c % 9 = 7 ∧ R17D.DustAt m c := by
  intro m
  induction m with
  | zero => intro h; exact absurd h (by omega)
  | succ m ih =>
      intro hm
      rcases Nat.lt_or_ge m 3 with hlt | hge
      · have hm2 : m = 2 := by omega
        subst hm2
        exact ⟨7, by decide, R17D.dust_at_mono 3 14 7 (by decide) dust_seven_fourteen.1⟩
      · obtain ⟨c, hc9, hcd⟩ := ih (by omega)
        obtain ⟨j, _, hchild⟩ := R17D.dust_surviving_child m c hcd
        refine ⟨c + j * 3 ^ m, ?_, hchild⟩
        have hpow : 3 ^ m = 9 * 3 ^ (m - 2) := R17B.pow_three_two_le m (by omega)
        have hmul : j * 3 ^ m = 9 * (j * 3 ^ (m - 2)) := by rw [hpow]; nring
        have hmod : (c + j * 3 ^ m) % 9 = c % 9 := by rw [hmul, Nat.add_mul_mod_self_left]
        rw [hmod, hc9]

/-- KERNEL RECEIPT (by the modular arithmetic of the lane).  The family core 5215 (4 modulo 9)
carries the dust through level 27 and leaves it at level 28: its least diagonal level is 28.  Its
sheet-1 power `4 ^ (3 * 5215)` is quiet in its digits `0 .. 6` and fires first at position 7
(depth 5), beyond its sheet row; its sheet-2, sheet-3 and sheet-4 powers fire first at positions
6, 8, 10 — their sheet rows `2 s + 2` (depths `s + 1`).  No diagonal level `≤ 27` explains these
fires, and the sheets `1 .. 4` lie below the least diagonal level `28`: the first diagonal fire
of a core outside the dust does not reach its low sheets, and a core deep in the dust at finite
levels has no quiet sheet. -/
theorem receipt_5215 :
    R17D.DustAt 27 5215 ∧ ¬ R17D.DustAt 28 5215 ∧
      (∀ p : Nat, p < 7 → R7B.digitMod (3 ^ 1 * 5215) p ≠ 2) ∧
      R7B.digitMod (3 ^ 1 * 5215) 7 = 2 ∧
      (∀ p : Nat, p < 6 → R7B.digitMod (3 ^ 2 * 5215) p ≠ 2) ∧
      R7B.digitMod (3 ^ 2 * 5215) 6 = 2 ∧
      (∀ p : Nat, p < 8 → R7B.digitMod (3 ^ 3 * 5215) p ≠ 2) ∧
      R7B.digitMod (3 ^ 3 * 5215) 8 = 2 ∧
      (∀ p : Nat, p < 10 → R7B.digitMod (3 ^ 4 * 5215) p ≠ 2) ∧
      R7B.digitMod (3 ^ 4 * 5215) 10 = 2 := by
  refine ⟨(R17D.dustAtB_iff 27 5215).mp (by decide), ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  intro hd
  have h28 : R17D.dustTest 28 5215 := hd 28 (by decide) (by decide)
  have hb : R17D.dustTestB 28 5215 = false := by decide
  have hb' : R17D.dustTestB 28 5215 = true := (R17D.dustTestB_iff 28 5215 (by decide)).mpr h28
  rw [hb] at hb'
  exact Bool.noConfusion hb'

/-- REFUTED FORM 1: "a family core in the dust has a quiet sheet power" (the reading
`dust → quiet sheet` of "the sheet power fires iff the core is outside the dust").  Smallest
counterexample: the core 7, in the dust through level 14; its sheet-1 power `4 ^ (3 * 7)` is
quiet in its digits `0 .. 3` and fires at position 4, its sheet row. -/
theorem refuted_dust_gives_quiet_sheet :
    R17D.DustAt 14 7 ∧ 7 % 9 = 7 ∧ d 4 (4 ^ (3 ^ 1 * 7)) = 2 ∧
      (∀ p : Nat, p < 4 → d p (4 ^ (3 ^ 1 * 7)) ≠ 2) := by
  refine ⟨R17D.dust_at_mono 14 14 7 (by decide) dust_seven_fourteen.1, by decide, by decide, ?_⟩
  decide

/-! ### Part 6 — the depth law -/

/-- **THE DEPTH LAW.**  Under the tower half, for every sheet `s ≥ 1` of a family core the first
digit 2 of the sheet power `4 ^ (3 ^ s * core)` sits at position `s + 1 + j` with a depth `j ≥ 2`
(the digits `0 .. s + 2` are quiet), and exactly one of the following holds.
  (a) `j ≤ s`: the fire is inside the window; the level-`(j + 1)` dust test of the core fails,
    the core is outside the dust, and the universal blade kills every sheet `S ≥ j` at position
    `S + (j + 1)` (depth `j`).
  (b) `s + 1 ≤ j`: the fire is at or beyond the sheet row; the core carries the level-`(s + 1)`
    dust, i.e. the sheet is quiet through position `2 s + 1`. -/
theorem depth_law (hT : TowerHalf) (s core : Nat) (hs : 1 ≤ s) (hfree : ¬ 3 ∣ core)
    (hfam : core % 9 = 4 ∨ core % 9 = 7) :
    ∃ j : Nat, 2 ≤ j ∧
      (∀ q : Nat, q < j → d (s + 1 + q) (4 ^ (3 ^ s * core)) ≠ 2) ∧
      d (s + 1 + j) (4 ^ (3 ^ s * core)) = 2 ∧
      ((j ≤ s ∧ ¬ R17D.dustTest (j + 1) core ∧
          (∀ S : Nat, j ≤ S → d (S + (j + 1)) (4 ^ (3 ^ S * core)) = 2) ∧
          ¬ R15A.omega_diagonal_survivor_dust core)
        ∨ (s + 1 ≤ j ∧ R17D.DustAt (s + 1) core)) := by
  obtain ⟨p, hp⟩ := hT s core hs hfree hfam
  have hquiet := family_sheet_quiet_window s core hs hfam
  have hp2 : s + 3 ≤ p := by
    rcases Nat.lt_or_ge p (s + 3) with hlt | hge
    · exact absurd hp (hquiet p (by omega))
    · exact hge
  have hex : ∃ j : Nat, d (s + 1 + j) (4 ^ (3 ^ s * core)) = 2 := by
    refine ⟨p - (s + 1), ?_⟩
    rw [show s + 1 + (p - (s + 1)) = p from by omega]
    exact hp
  obtain ⟨j, hj, hmin⟩ := R1A.nat_least_witness hex
  have hmin' : ∀ q : Nat, q < j → d (s + 1 + q) (4 ^ (3 ^ s * core)) ≠ 2 :=
    fun q hq hfire => Nat.lt_irrefl q (Nat.lt_of_lt_of_le hq (hmin q hfire))
  have hj2 : 2 ≤ j := by
    rcases Nat.lt_or_ge j 2 with hlt | hge
    · exact absurd hj (hquiet _ (by omega))
    · exact hge
  refine ⟨j, hj2, hmin', hj, ?_⟩
  rcases Nat.lt_or_ge j (s + 1) with hlt | hge
  · have hno : ¬ R17D.dustTest (j + 1) core := by
      intro hdust
      have hk := (R17D.dust_level_iff_digit s (j + 1) core (by omega) (by omega)).mp hdust
      rw [show s + (j + 1) = s + 1 + j from by omega] at hk
      exact hk hj
    have hfire : 2 * 3 ^ (j + 1 - 1) ≤ (omegaCutWord (j + 1 - 1) 1 * core) % 3 ^ (j + 1) := by
      unfold R17D.dustTest at hno
      omega
    have hdustno : ¬ R15A.omega_diagonal_survivor_dust core := by
      intro hdust
      exact hno (hdust (j + 1) (by omega))
    refine Or.inl ⟨by omega, hno, ?_, hdustno⟩
    intro S hS
    exact R15A.omega_tower_kill_of_diagonal_two core (j + 1) S (by omega) (by omega)
      (R15A.omega_diagonal_two_universal (j + 1) core (by omega) hfire)
  · refine Or.inr ⟨hge, ?_⟩
    intro k hk3 hks
    have hmk := hmin' (k - 1) (by omega)
    rw [show s + 1 + (k - 1) = s + k from by omega] at hmk
    exact (R17D.dust_level_iff_digit s k core (by omega) hks).mpr hmk

/-- THE DEPTH LAW AT THE LEAST DIAGONAL LEVEL.  Under the tower half, a sheet `s` at or above the
least diagonal level `k` of a core outside the dust fires first exactly at depth `k - 1`:
positions `s + 1 .. s + k - 1` are not 2 and position `s + k` is 2. -/
theorem first_fire_at_least_level (hT : TowerHalf) (s core : Nat) (hs : 1 ≤ s)
    (hfree : ¬ 3 ∣ core) (hfam : core % 9 = 4 ∨ core % 9 = 7) {k : Nat} (hk3 : 3 ≤ k)
    (hdust : R17D.DustAt (k - 1) core) (hno : ¬ R17D.dustTest k core) (hkS : k - 1 ≤ s) :
    (∀ q : Nat, q < k - 1 → d (s + 1 + q) (4 ^ (3 ^ s * core)) ≠ 2) ∧
      d (s + 1 + (k - 1)) (4 ^ (3 ^ s * core)) = 2 := by
  have hfire : 2 * 3 ^ (k - 1) ≤ (omegaCutWord (k - 1) 1 * core) % 3 ^ k := by
    unfold R17D.dustTest at hno
    omega
  have hkill : d (s + k) (4 ^ (3 ^ s * core)) = 2 :=
    R15A.omega_tower_kill_of_diagonal_two core k s (by omega) (by omega)
      (R15A.omega_diagonal_two_universal k core (by omega) hfire)
  rw [show s + k = s + 1 + (k - 1) from by omega] at hkill
  refine ⟨?_, hkill⟩
  intro q hq
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · exact family_sheet_quiet_window s core hs hfam _ (by omega)
  · have h := (R17D.dust_level_iff_digit s (q + 1) core (by omega) (by omega)).mp
      (hdust (q + 1) (by omega) (by omega))
    rw [show s + (q + 1) = s + 1 + q from by omega] at h
    exact h

/-! ### Part 7 — kernel receipts and the refuted level forms -/

/-- THE TOWER HALF BELOW 2187 (from the lane's exact survivor list `R4D.shadow_below_three_pow`):
every tower-family exponent below 2187 owns a digit 2. -/
theorem tower_half_below_2187 : ∀ s core : Nat, 1 ≤ s → 3 ^ s * core < 2187 →
    ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) → ∃ p : Nat, d p (4 ^ (3 ^ s * core)) = 2 := by
  intro s core hs hK _ hfam
  have h12 : 12 ≤ 3 ^ s * core := family_exponent_ge s core hs hfam
  have hshadow : ¬ R4D.Shadow (3 ^ s * core) := by
    intro hsh
    rcases (R4D.shadow_below_three_pow (3 ^ s * core) hK).mp hsh with h0 | h1 | h4
    · rw [h0] at h12; omega
    · rw [h1] at h12; omega
    · rw [h4] at h12; omega
  exact R1D.exists_digit_of_not_quiet (4 ^ (3 ^ s * core)) hshadow

/-- REFUTED LEVEL FORM 2: "no core below `3 ^ 9` congruent to 1 modulo 3 carries the level-12
dust" (the finite-level form of the no-dust statement).  Smallest counterexample: the family
core 7 (in the dust through level 14). -/
theorem refuted_no_dust_twelve : R17D.DustAt 12 7 ∧ 7 % 3 = 1 ∧ 7 % 9 = 7 ∧ 7 < 3 ^ 9 :=
  ⟨R17D.dust_at_mono 12 14 7 (by decide) dust_seven_fourteen.1, by decide, by decide, by decide⟩

/-- REFUTED LEVEL FORM 3: "no family core carries the level-3 dust" (the deepest finite level at
which the family dust could be empty).  Smallest counterexample: the core 4. -/
theorem refuted_family_dust_empty_three : R17D.DustAt 3 4 ∧ 4 % 9 = 4 ∧ 4 < 3 ^ 9 :=
  ⟨(R17D.dustAtB_iff 3 4).mp (by decide), by decide, by decide⟩

/-! ### Audit: axioms of the main theorems -/

#print axioms family_mod_three
#print axioms family_cut_digit_one
#print axioms family_sheet_quiet_two
#print axioms sheet_quiet_low
#print axioms family_sheet_quiet_window
#print axioms family_exponent_ge
#print axioms sheet_word_stable
#print axioms sheet_digit_stable
#print axioms sheet_digit_iff_diagonal_test
#print axioms window_dodge_iff_dustAt
#print axioms dustAt_iff_sheet_quiet_window
#print axioms dust_iff_every_sheet
#print axioms dust_iff_all_sheets_quiet
#print axioms tower_half_of_gate
#print axioms gate_of_row_and_tower_half
#print axioms gate_iff_row_and_tower_half
#print axioms window_ge_of_digit_two
#print axioms tower_primitive_exact_of_half
#print axioms tower_half_of_primitive_exact
#print axioms tower_primitive_exact_iff
#print axioms tower_primitive_exact_iff_dust
#print axioms tower_primitive_exact_of_verbatim
#print axioms gate_of_verbatim_and_row
#print axioms receipt_sheet_row_22
#print axioms no_dodging_core_iff
#print axioms dustTest_iff_no_diagonal_fire
#print axioms sheet_digit_iff_diagonal_fire
#print axioms least_diagonal_level
#print axioms no_dust_tower_dies
#print axioms dust_seven_fourteen
#print axioms family_dust_immortal
#print axioms receipt_5215
#print axioms refuted_dust_gives_quiet_sheet
#print axioms depth_law
#print axioms first_fire_at_least_level
#print axioms tower_half_below_2187
#print axioms refuted_no_dust_twelve
#print axioms refuted_family_dust_empty_three

end R19B
