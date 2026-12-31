/-
rA15a_tower.lean — SELECTOR ROUND r15a — THE TOWER AND ROW LAWS OF THE MONOLITH'S FOURTH DIMENSION
IN CORE LEAN (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `r1b_runs`, `r5b_order`, `r7b_modpow`, `r8c_omegatail`,
`rA11a_ustar`, `r1d_statement`, all of them earlier lane modules: the capital `A` sorts after every
digit and `rA15a_tower.lean` sorts after `rA14c_crown2.lean`).  No placeholders, no new axioms, no
kernel-bypass tactics, no `exponentiation.threshold` option.  Kernel evaluation (`decide`) only on
closed constants whose powers have exponents below the default threshold (the largest is
`4 ^ 225`); the digits of the larger fixed powers are read through the modular arithmetic of the
lane (`R7B.digitMod`; `digit_of_modPow` turns a modular digit into the digit of the power).

This file ports the unconditional content of `GSTTailFFourthDimension.lean` (§1 the extended
observation law, §2 the descent blade, §3 and §3b the diagonal ignition and the tower kills, §4 the
two named primitives and their composition, §5 the dead dodge, §6 the row lattice and §7 its
survivors, §7b the uniform ignition and the survivor dust) to the lane.  The monolith's `digit3`
is the lane's `d` (`R8C.digit3_eq`), its `lteCoeff` is `e` (`R8C.lteCoeff_eq`), and its cut word,
geometric mean and tail are those of `R8C` (`omegaCutWord`, `OmegaTail`, `TailF`).

Contents.
  Part 1 — the cycle laws (`four_pow_mod81`, `four_pow_mod243`, `four_pow_mod729`, instances of
    the period law `R5B.four_pow_mod_residue`) and the thirteen fired classes' values
    (`four_pow_19_mod81` … `four_pow_202_mod729`).
  Part 2 — the window lemma (`window_digit`, the monolith's `digit3_window`), the observer law
    (`omega_observed_digit`), the extended observation law (`tower_observation_digit_two`) and the
    uniform row law (`omega_row_level_digit_two`), all from `R8C.cut_digits`, `R8C.window_two` and
    `R8C.sheet_word_mod`.
  Part 3 — the descent blade: the exact cube lift (`omega_cut_word_cube_lift_exact`), the
    stabilization (`omega_cut_word_stabilizes`), the frozen window (`omega_tower_word_mod_stable`),
    the descent chain (`omega_tower_word_mod_chain`) and the diagonal kill
    (`omega_tower_kill_of_diagonal_two`).
  Part 4 — the ignition: the uniform law (`omega_diagonal_two_universal`), its residue-class form
    (`omega_diagonal_two_of_class`: the band test is a test on the representative), the two
    level-two/three classes (`omega_diagonal_two_of_mod_nine_one`, `…_mod27_thirteen`,
    `…_mod27_twentyfive`), the four level-four classes (`…_mod81_four`, `…_thirtyfour`,
    `…_fortynine`, `…_seventy`) and the eight level-five classes (`…_mod243_sixteen` …
    `…_onehundredeightyfour`), through the residue laws of `e` of R5B (`e_one`, `e_two`,
    `e_mod_nine`, `e_mod_27`) and the kernel-evaluated residues of `e 3` and `e 4`.
  Part 5 — the tower kills (`omega_tower_digit_two_of_mod_nine_one`, `…_mod27_band`,
    `…_mod81_band`, `…_mod243_band`, the uniform `omega_tower_digit_two_universal`) and the dead
    dodge (`tower_dodge_dead_of_mod27_band`).
  Part 6 — the two named primitives (`tailF_row_primitive`, `tailF_tower_primitive` as defs), the
    composition (`tailF_of_row_and_tower : both primitives give `R8C.TailF``), the even-exponent
    statement and the monolith's universal from the primitives, the diagonal restatement of the
    tower primitive (`tailF_tower_primitive_iff_diagonal`), the survivor dust and its two boundary
    laws.
  Part 7 — the row lattice: the generic level fires (`digit_of_class`), the thirteen fired classes
    (`s0_lattice_fire_class`, `s0_lattice_fire`), the seventeen survivors
    (`tailF_row_survivor_class`, `tailF_row_survivor_of_hard_nonfire`), the shrunk row input
    (`tailF_row_primitive_mod243`) and the replacement composition (`tailF_of_tower_and_row_mod243`).
  Part 7c — the engine's consequences (§7c of the monolith): the cut word's zeroth trit
    (`omega_cut_word_mod3`), the +1 lift law (`omega_cut_word_lift_one`), the three-window
    dichotomy (`omega_sheet_window_dichotomy`), the escalation law (`omega_window_dodge_escalates`)
    and the dust's shape (`omega_dust_shape_middle_third`).
  Part 8 — kernel receipts: one instance of every band law (the diagonal and the first tower level
    of each band), and the refuted all-window dodge (`refuted_all_window_dodge`: the diagonal
    restatement of the tower primitive needs the window bound `k ≤ s + 1`; instance
    `(s, core) = (1, 4)`, level `k = 4`).

Every statement of the monolith ported here is true as stated (no corrected form was needed); the
one refuted form is the window-free reading of the diagonal restatement of the tower primitive
(`refuted_all_window_dodge`).  The exact-arithmetic cross-check `../scripts/r15a_check.py` tests
every universal statement on all cores below 3 ^ 10 and on the bands' ranges.
-/

import spine
import r1b_runs
import r5b_order
import r7b_modpow
import r8c_omegatail
import rA11a_ustar
import r1d_statement

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace R15A

open R8C

/-! ### Part 1 — the cycle laws and the fired classes' values -/

/-- THE CYCLE LAW OF LEVEL 27 (the monolith's `four_pow_mod81`): the residue of `4 ^ m` modulo 81
is pinned by the class of `m` modulo 27. -/
theorem four_pow_mod81 (m : Nat) : 4 ^ m % 81 = 4 ^ (m % 27) % 81 := by
  have h := R5B.four_pow_mod_residue 3 m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide, show (3 : Nat) ^ 3 = 27 from by decide] at h
  exact h

/-- THE CYCLE LAW OF LEVEL 81 (the monolith's `four_pow_mod243`): the residue of `4 ^ m` modulo 243
is pinned by the class of `m` modulo 81. -/
theorem four_pow_mod243 (m : Nat) : 4 ^ m % 243 = 4 ^ (m % 81) % 243 := by
  have h := R5B.four_pow_mod_residue 4 m
  rw [show (3 : Nat) ^ (4 + 1) = 243 from by decide, show (3 : Nat) ^ 4 = 81 from by decide] at h
  exact h

/-- THE CYCLE LAW OF LEVEL 243 (the monolith's `four_pow_mod729`): the residue of `4 ^ m` modulo 729
is pinned by the class of `m` modulo 243. -/
theorem four_pow_mod729 (m : Nat) : 4 ^ m % 729 = 4 ^ (m % 243) % 729 := by
  have h := R5B.four_pow_mod_residue 5 m
  rw [show (3 : Nat) ^ (5 + 1) = 729 from by decide, show (3 : Nat) ^ 5 = 243 from by decide] at h
  exact h

/-- The fired classes' level values, computed in the kernel at their levels (the monolith's thirteen
receipts). -/
theorem four_pow_19_mod81 : 4 ^ 19 % 81 = 58 := by decide
theorem four_pow_22_mod81 : 4 ^ 22 % 81 = 67 := by decide
theorem four_pow_55_mod243 : 4 ^ 55 % 243 = 166 := by decide
theorem four_pow_58_mod243 : 4 ^ 58 % 243 = 175 := by decide
theorem four_pow_64_mod243 : 4 ^ 64 % 243 = 193 := by decide
theorem four_pow_67_mod243 : 4 ^ 67 % 243 = 202 := by decide
theorem four_pow_85_mod729 : 4 ^ 85 % 729 = 499 := by decide
theorem four_pow_91_mod729 : 4 ^ 91 % 729 = 517 := by decide
theorem four_pow_112_mod729 : 4 ^ 112 % 729 = 580 := by decide
theorem four_pow_163_mod729 : 4 ^ 163 % 729 = 490 := by decide
theorem four_pow_175_mod729 : 4 ^ 175 % 729 = 526 := by decide
theorem four_pow_190_mod729 : 4 ^ 190 % 729 = 571 := by decide
theorem four_pow_202_mod729 : 4 ^ 202 % 729 = 607 := by decide

/-- A kernel receipt for a digit of a fixed power through the modular arithmetic of the lane: the
kernel never forms `4 ^ K`. -/
theorem digit_of_modPow (K p : Nat) (h : R7B.digitMod K p = 2) : d p (4 ^ K) = 2 :=
  (R7B.digitMod_eq K p).symm.trans h

/-! ### Part 2 — the window lemma, the observer law, the observation laws -/

/-- THE TOP TRIT OF THE RESIDUE WINDOW (the monolith's `digit3_window`).  Digit `j` of `x` is the
top trit of the residue window of `j + 1` columns: `x % 3 ^ (j + 1) / 3 ^ j = d j x`. -/
theorem window_digit (x j : Nat) : x % 3 ^ (j + 1) / 3 ^ j = d j x := by
  have h := R1B.mod_split x j
  have hl : x % 3 ^ j < 3 ^ j := Nat.mod_lt _ (three_pow_pos j)
  rw [h, Nat.add_comm (3 ^ j * d j x) (x % 3 ^ j), Nat.add_mul_div_left _ _ (three_pow_pos j),
    Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The mean rotation of the monolith is the sheet word: `omegaCutWord s 1 * core = e s * core`. -/
theorem tower_word (s core : Nat) : omegaCutWord s 1 * core = e s * core := by
  rw [R8C.cut_word_one]

/-- THE OBSERVER LAW (the monolith's `omega_observed_digit`).  For every sheet level `s`, every core
and every tower level `k` with `1 ≤ k ≤ s + 1`: digit `s + k` of the power `4 ^ (3 ^ s * core)` is
the `(k − 1)`-th trit of the mean rotation `omegaCutWord s 1 * core`, read as the top trit of its
residue window modulo `3 ^ k`. -/
theorem omega_observed_digit (s core k : Nat) (hk : 1 ≤ k) (hks : k ≤ s + 1) :
    d (s + k) (4 ^ (3 ^ s * core)) = (omegaCutWord s 1 * core) % 3 ^ k / 3 ^ (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : d (s + (k' + 1)) (4 ^ (3 ^ s * core)) = d k' (omegaCutWord s core) := by
    rw [show s + (k' + 1) = s + 1 + k' by omega]
    exact R8C.cut_digits s core k'
  rw [h1, window_digit, tower_word]
  exact digit_eq_of_mod (k := k' + 1) (p := k') (Nat.le_refl _)
    (R8C.sheet_word_mod s core (k' + 1) hks).symm

/-- THE EXTENDED OBSERVATION LAW (the monolith's `tower_observation_digit_two`).  For every sheet
level `s`, every core and EVERY depth `j`: if the cut word's own trit at depth `j` sits in the top
third of its residue window modulo `3 ^ (j + 1)`, the tower power `4 ^ (3 ^ s * core)` owns its
ternary digit 2 at position `s + 1 + j`.  No window bound. -/
theorem tower_observation_digit_two (s core j : Nat)
    (hkill : 2 * 3 ^ j ≤ omegaCutWord s core % 3 ^ (j + 1)) :
    d (s + 1 + j) (4 ^ (3 ^ s * core)) = 2 :=
  (R8C.cut_digits s core j).trans (R8C.window_two (omegaCutWord s core) j hkill)

/-- THE UNIFORM ROW LAW (the monolith's `omega_row_level_digit_two`).  For every core and every depth
`j`: if the row word — the cut word at sheet zero — has its top trit 2 in the window modulo
`3 ^ (j + 1)`, then `4 ^ core` owns its ternary digit 2 at position `1 + j`. -/
theorem omega_row_level_digit_two (core j : Nat)
    (hkill : 2 * 3 ^ j ≤ omegaCutWord 0 core % 3 ^ (j + 1)) :
    d (1 + j) (4 ^ core) = 2 := by
  have h := R8C.cut_digits 0 core j
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h
  exact h.trans (R8C.window_two (omegaCutWord 0 core) j hkill)

/-! ### Part 3 — the descent blade -/

/-- THE WAVE ENGINE — THE EXACT CUBE LIFT (the monolith's `omega_cut_word_cube_lift_exact`).  For
every sheet level `s` and every core, the cut word of the next sheet is the cut word of this sheet
plus exactly `3 ^ (s + 1)` times `(W ^ 2 + 3 ^ s * W ^ 3)` where `W` is this sheet's own cut word. -/
theorem omega_cut_word_cube_lift_exact (s core : Nat) :
    omegaCutWord (s + 1) core = omegaCutWord s core +
      3 ^ (s + 1) * (omegaCutWord s core * omegaCutWord s core +
        3 ^ s * (omegaCutWord s core * omegaCutWord s core * omegaCutWord s core)) := by
  have hf0 := R8C.omega_cut_factor s core
  have hf1 := R8C.omega_cut_factor (s + 1) core
  have hpow : 4 ^ (3 ^ (s + 1) * core) = (4 ^ (3 ^ s * core)) ^ 3 := by
    rw [show 3 ^ (s + 1) * core = 3 ^ s * core * 3 by rw [Nat.pow_succ 3 s]; nring, Nat.pow_mul]
  have hp2 : 3 ^ (s + 1 + 1) = 3 ^ s * 3 * 3 := by
    rw [Nat.pow_succ 3 (s + 1), Nat.pow_succ 3 s]
  have hcube : (1 + 3 ^ (s + 1) * omegaCutWord s core) ^ 3 =
      1 + 3 ^ (s + 1 + 1) * (omegaCutWord s core +
        3 ^ (s + 1) * (omegaCutWord s core * omegaCutWord s core +
          3 ^ s * (omegaCutWord s core * omegaCutWord s core * omegaCutWord s core))) := by
    rw [pow_three, Nat.pow_succ 3 s, hp2]
    nring
  have hE : 4 ^ (3 ^ (s + 1) * core) =
      1 + 3 ^ (s + 1 + 1) * (omegaCutWord s core +
        3 ^ (s + 1) * (omegaCutWord s core * omegaCutWord s core +
          3 ^ s * (omegaCutWord s core * omegaCutWord s core * omegaCutWord s core))) := by
    rw [hpow, hf0]
    exact hcube
  have hAB : 3 ^ (s + 1 + 1) * omegaCutWord (s + 1) core =
      3 ^ (s + 1 + 1) * (omegaCutWord s core +
        3 ^ (s + 1) * (omegaCutWord s core * omegaCutWord s core +
          3 ^ s * (omegaCutWord s core * omegaCutWord s core * omegaCutWord s core))) :=
    Nat.add_left_cancel (hf1.symm.trans hE)
  exact Nat.eq_of_mul_eq_mul_left (three_pow_pos (s + 1 + 1)) hAB

/-- THE CUBE-LIFT STABILIZATION (the monolith's `omega_cut_word_stabilizes`).  The cut word of sheet
level `s + 1` is the cut word of level `s` plus a multiple of `3 ^ (s + 1)`: every trit below
position `s + 1` is frozen as the sheet level grows. -/
theorem omega_cut_word_stabilizes (s core : Nat) :
    ∃ t : Nat, omegaCutWord (s + 1) core = omegaCutWord s core + 3 ^ (s + 1) * t :=
  ⟨omegaCutWord s core * omegaCutWord s core +
    3 ^ s * (omegaCutWord s core * omegaCutWord s core * omegaCutWord s core),
    omega_cut_word_cube_lift_exact s core⟩

/-- THE FROZEN WINDOW (the monolith's `omega_tower_word_mod_stable`).  For every tower level
`k ≤ s + 1`, the level-`s` and level-`s + 1` tower words agree modulo `3 ^ k`. -/
theorem omega_tower_word_mod_stable (s core k : Nat) (hk : k ≤ s + 1) :
    (omegaCutWord (s + 1) 1 * core) % 3 ^ k = (omegaCutWord s 1 * core) % 3 ^ k := by
  rw [tower_word, tower_word]
  obtain ⟨t, ht⟩ := omega_cut_word_stabilizes s 1
  rw [R8C.cut_word_one, R8C.cut_word_one] at ht
  obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 3 hk
  have hmul : 3 ^ (s + 1) * t * core = 3 ^ (s + 1) * (t * core) := by nring
  rw [ht, Nat.add_mul, hmul, hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- THE DESCENT TO THE PRIMITIVE (the monolith's `omega_tower_word_mod_chain`).  For every sheet
level `s` at or above `k − 1`, the tower word at modulus `3 ^ k` is the primitive level-`(k − 1)`
word at modulus `3 ^ k`. -/
theorem omega_tower_word_mod_chain (core k : Nat) :
    ∀ s : Nat, k - 1 ≤ s → (omegaCutWord s 1 * core) % 3 ^ k = (omegaCutWord (k - 1) 1 * core) % 3 ^ k := by
  intro s
  induction s with
  | zero =>
      intro h
      rw [show k - 1 = 0 from by omega]
  | succ s ih =>
      intro h
      rcases Nat.lt_or_ge k (s + 2) with hlt | hge
      · rw [omega_tower_word_mod_stable s core k (by omega), ih (by omega)]
      · rw [show k - 1 = s + 1 from by omega]

/-- THE DIAGONAL KILL (the monolith's `omega_tower_kill_of_diagonal_two`).  One ternary digit 2 on
the primitive diagonal at level `k − 1` kills the tower dodge at EVERY sheet level `S ≥ k − 1` at
once: digit `S + k` of `4 ^ (3 ^ S * core)` is 2. -/
theorem omega_tower_kill_of_diagonal_two (core k S : Nat)
    (hk1 : 1 ≤ k) (hkS : k ≤ S + 1)
    (hTwo : d (2 * k - 1) (4 ^ (3 ^ (k - 1) * core)) = 2) :
    d (S + k) (4 ^ (3 ^ S * core)) = 2 := by
  have hobs := omega_observed_digit (k - 1) core k hk1 (by omega)
  rw [show k - 1 + k = 2 * k - 1 from by omega] at hobs
  rw [omega_observed_digit S core k hk1 hkS, omega_tower_word_mod_chain core k S (by omega)]
  exact hobs.symm.trans hTwo

/-! ### Part 4 — the diagonal ignition -/

/-- THE UNIFORM IGNITION (the monolith's `omega_diagonal_two_universal`).  Whenever the level-`k`
tower word of `core` — `omegaCutWord (k − 1) 1 * core` — sits in the top third of its window modulo
`3 ^ k`, the primitive diagonal fires: `4 ^ (3 ^ (k − 1) * core)` owns its ternary digit 2 at index
`2 k − 1`.  Every band law below is an instance. -/
theorem omega_diagonal_two_universal (k core : Nat) (hk : 1 ≤ k)
    (hfire : 2 * 3 ^ (k - 1) ≤ (omegaCutWord (k - 1) 1 * core) % 3 ^ k) :
    d (2 * k - 1) (4 ^ (3 ^ (k - 1) * core)) = 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hfire
  rw [Nat.add_sub_cancel]
  have h1 : d (2 * (k' + 1) - 1) (4 ^ (3 ^ k' * core)) = d k' (omegaCutWord k' core) := by
    rw [show 2 * (k' + 1) - 1 = k' + 1 + k' from by omega]
    exact R8C.cut_digits k' core k'
  rw [h1]
  apply R8C.window_two
  rw [← R8C.sheet_word_mod k' core (k' + 1) (Nat.le_refl _), ← tower_word]
  exact hfire

/-- THE RESIDUE-CLASS FORM OF THE IGNITION.  If `core` lies in the class `c` modulo `3 ^ k` and the
representative's tower word `e (k − 1) * c` sits in the top third of its window modulo `3 ^ k`, the
primitive diagonal fires for `core`: the band test is a test on the representative. -/
theorem omega_diagonal_two_of_class (k core c : Nat) (hk : 1 ≤ k) (h : core % 3 ^ k = c)
    (hc : 2 * 3 ^ (k - 1) ≤ (e (k - 1) * c) % 3 ^ k) :
    d (2 * k - 1) (4 ^ (3 ^ (k - 1) * core)) = 2 :=
  omega_diagonal_two_universal k core hk (by
    rw [tower_word, ← R11A.mul_mod_right_cancel (e (k - 1)) core (3 ^ k), h]
    exact hc)

/-- THE CLASS-ONE IGNITION (the monolith's `omega_diagonal_two_of_mod_nine_one`).  Every core
`≡ 1 (mod 9)` fires the primitive diagonal at index 3: the level-one tower word is `e 1 = 7`, and
`7 * core ≡ 7 (mod 9)` sits in the top third. -/
theorem omega_diagonal_two_of_mod_nine_one (core : Nat) (h : core % 9 = 1) :
    d (2 * 2 - 1) (4 ^ (3 ^ (2 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 2 core 1 (by decide)
    (by rw [show (3 : Nat) ^ 2 = 9 from rfl]; exact h) (by decide)

/-- THE MOD-27 THIRTEEN IGNITION (the monolith's `omega_diagonal_two_of_mod27_thirteen`).  Every core
`≡ 13 (mod 27)` fires the primitive diagonal at index 5: the level-two tower word is
`e 2 = 9709 ≡ 16 (mod 27)`, and `16 * 13 ≡ 19 (mod 27)` lands in the top third. -/
theorem omega_diagonal_two_of_mod27_thirteen (core : Nat) (h : core % 27 = 13) :
    d (2 * 3 - 1) (4 ^ (3 ^ (3 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 3 core 13 (by decide)
    (by rw [show (3 : Nat) ^ 3 = 27 from rfl]; exact h) (by decide)

/-- THE MOD-27 TWENTY-FIVE IGNITION (the monolith's `omega_diagonal_two_of_mod27_twentyfive`).
Every core `≡ 25 (mod 27)` fires the primitive diagonal at index 5: `16 * 25 ≡ 22 (mod 27)`. -/
theorem omega_diagonal_two_of_mod27_twentyfive (core : Nat) (h : core % 27 = 25) :
    d (2 * 3 - 1) (4 ^ (3 ^ (3 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 3 core 25 (by decide)
    (by rw [show (3 : Nat) ^ 3 = 27 from rfl]; exact h) (by decide)

/-- THE MOD-81 FOUR IGNITION (the monolith's `omega_diagonal_two_of_mod81_four`).  Every core
`≡ 4 (mod 81)` fires the primitive diagonal at index 7: the level-three tower word is
`e 3 ≡ 16 (mod 81)`, and `16 * 4 ≡ 64 (mod 81)` lands in the top third. -/
theorem omega_diagonal_two_of_mod81_four (core : Nat) (h : core % 81 = 4) :
    d (2 * 4 - 1) (4 ^ (3 ^ (4 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 4 core 4 (by decide)
    (by rw [show (3 : Nat) ^ 4 = 81 from rfl]; exact h) (by decide)

/-- THE MOD-81 THIRTY-FOUR IGNITION (the monolith's `omega_diagonal_two_of_mod81_thirtyfour`).
Every core `≡ 34 (mod 81)` fires the primitive diagonal at index 7: `16 * 34 ≡ 58 (mod 81)`. -/
theorem omega_diagonal_two_of_mod81_thirtyfour (core : Nat) (h : core % 81 = 34) :
    d (2 * 4 - 1) (4 ^ (3 ^ (4 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 4 core 34 (by decide)
    (by rw [show (3 : Nat) ^ 4 = 81 from rfl]; exact h) (by decide)

/-- THE MOD-81 FORTY-NINE IGNITION (the monolith's `omega_diagonal_two_of_mod81_fortynine`).
Every core `≡ 49 (mod 81)` fires the primitive diagonal at index 7: `16 * 49 ≡ 55 (mod 81)`. -/
theorem omega_diagonal_two_of_mod81_fortynine (core : Nat) (h : core % 81 = 49) :
    d (2 * 4 - 1) (4 ^ (3 ^ (4 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 4 core 49 (by decide)
    (by rw [show (3 : Nat) ^ 4 = 81 from rfl]; exact h) (by decide)

/-- THE MOD-81 SEVENTY IGNITION (the monolith's `omega_diagonal_two_of_mod81_seventy`).  Every core
`≡ 70 (mod 81)` fires the primitive diagonal at index 7: `16 * 70 ≡ 67 (mod 81)`. -/
theorem omega_diagonal_two_of_mod81_seventy (core : Nat) (h : core % 81 = 70) :
    d (2 * 4 - 1) (4 ^ (3 ^ (4 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 4 core 70 (by decide)
    (by rw [show (3 : Nat) ^ 4 = 81 from rfl]; exact h) (by decide)

/-- THE MOD-243 SIXTEEN IGNITION (the monolith's `omega_diagonal_two_of_mod243_sixteen`).  Every
core `≡ 16 (mod 243)` fires the primitive diagonal at index 9: the level-four tower word is
`e 4 ≡ 178 (mod 243)`, and `178 * 16 ≡ 175 (mod 243)` lands in the top third. -/
theorem omega_diagonal_two_of_mod243_sixteen (core : Nat) (h : core % 243 = 16) :
    d (2 * 5 - 1) (4 ^ (3 ^ (5 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 5 core 16 (by decide)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact h) (by decide)

/-- THE MOD-243 THIRTY-ONE IGNITION (the monolith's `omega_diagonal_two_of_mod243_thirtyone`).
Every core `≡ 31 (mod 243)` fires the primitive diagonal at index 9: `178 * 31 ≡ 172 (mod 243)`. -/
theorem omega_diagonal_two_of_mod243_thirtyone (core : Nat) (h : core % 243 = 31) :
    d (2 * 5 - 1) (4 ^ (3 ^ (5 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 5 core 31 (by decide)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact h) (by decide)

/-- THE MOD-243 SIXTY-ONE IGNITION (the monolith's `omega_diagonal_two_of_mod243_sixtyone`).
Every core `≡ 61 (mod 243)` fires the primitive diagonal at index 9: `178 * 61 ≡ 166 (mod 243)`. -/
theorem omega_diagonal_two_of_mod243_sixtyone (core : Nat) (h : core % 243 = 61) :
    d (2 * 5 - 1) (4 ^ (3 ^ (5 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 5 core 61 (by decide)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact h) (by decide)

/-- THE MOD-243 SEVENTY-SIX IGNITION (the monolith's `omega_diagonal_two_of_mod243_seventysix`).
Every core `≡ 76 (mod 243)` fires the primitive diagonal at index 9: `178 * 76 ≡ 163 (mod 243)`. -/
theorem omega_diagonal_two_of_mod243_seventysix (core : Nat) (h : core % 243 = 76) :
    d (2 * 5 - 1) (4 ^ (3 ^ (5 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 5 core 76 (by decide)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact h) (by decide)

/-- THE MOD-243 ONE HUNDRED TWENTY-FOUR IGNITION (the monolith's
`omega_diagonal_two_of_mod243_onehundredtwentyfour`).  Every core `≡ 124 (mod 243)` fires the
primitive diagonal at index 9: `178 * 124 ≡ 202 (mod 243)`. -/
theorem omega_diagonal_two_of_mod243_onehundredtwentyfour (core : Nat) (h : core % 243 = 124) :
    d (2 * 5 - 1) (4 ^ (3 ^ (5 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 5 core 124 (by decide)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact h) (by decide)

/-- THE MOD-243 ONE HUNDRED THIRTY-NINE IGNITION (the monolith's
`omega_diagonal_two_of_mod243_onehundredthirtynine`).  Every core `≡ 139 (mod 243)` fires the
primitive diagonal at index 9: `178 * 139 ≡ 199 (mod 243)`. -/
theorem omega_diagonal_two_of_mod243_onehundredthirtynine (core : Nat) (h : core % 243 = 139) :
    d (2 * 5 - 1) (4 ^ (3 ^ (5 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 5 core 139 (by decide)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact h) (by decide)

/-- THE MOD-243 ONE HUNDRED SIXTY-NINE IGNITION (the monolith's
`omega_diagonal_two_of_mod243_onehundredsixtynine`).  Every core `≡ 169 (mod 243)` fires the
primitive diagonal at index 9: `178 * 169 ≡ 193 (mod 243)`. -/
theorem omega_diagonal_two_of_mod243_onehundredsixtynine (core : Nat) (h : core % 243 = 169) :
    d (2 * 5 - 1) (4 ^ (3 ^ (5 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 5 core 169 (by decide)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact h) (by decide)

/-- THE MOD-243 ONE HUNDRED EIGHTY-FOUR IGNITION (the monolith's
`omega_diagonal_two_of_mod243_onehundredeightyfour`).  Every core `≡ 184 (mod 243)` fires the
primitive diagonal at index 9: `178 * 184 ≡ 190 (mod 243)`. -/
theorem omega_diagonal_two_of_mod243_onehundredeightyfour (core : Nat) (h : core % 243 = 184) :
    d (2 * 5 - 1) (4 ^ (3 ^ (5 - 1) * core)) = 2 :=
  omega_diagonal_two_of_class 5 core 184 (by decide)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact h) (by decide)

/-! ### Part 5 — the tower kills and the dead dodge -/

/-- THE UNIFORM BLADE (the monolith's `omega_tower_digit_two_universal`): for every level `k ≥ 1`,
every core and every sheet `S ≥ k − 1`, the single band test on the tower word delivers the power's
ternary digit 2 at position `S + k`. -/
theorem omega_tower_digit_two_universal (k core S : Nat) (hk : 1 ≤ k) (hkS : k ≤ S + 1)
    (hfire : 2 * 3 ^ (k - 1) ≤ (omegaCutWord (k - 1) 1 * core) % 3 ^ k) :
    d (S + k) (4 ^ (3 ^ S * core)) = 2 :=
  omega_tower_kill_of_diagonal_two core k S hk hkS (omega_diagonal_two_universal k core hk hfire)

/-- THE CLASS-ONE TOWER KILL (the monolith's `omega_tower_digit_two_of_mod_nine_one`).  One residue
test on the core (`core ≡ 1 (mod 9)`) and the entire tower dies at every level `S ≥ 1`. -/
theorem omega_tower_digit_two_of_mod_nine_one (core : Nat) (h : core % 9 = 1) :
    ∀ S : Nat, 1 ≤ S → d (S + 2) (4 ^ (3 ^ S * core)) = 2 := by
  intro S _
  exact omega_tower_kill_of_diagonal_two core 2 S (by decide) (by omega)
    (omega_diagonal_two_of_mod_nine_one core h)

/-- THE MOD-27 BAND TOWER KILL (the monolith's `omega_tower_digit_two_of_mod27_band`).  Every core
in the mod-27 firing band (`13` or `25`) kills its whole tower from level two upward. -/
theorem omega_tower_digit_two_of_mod27_band (core : Nat)
    (h : core % 27 = 13 ∨ core % 27 = 25) :
    ∀ S : Nat, 2 ≤ S → d (S + 3) (4 ^ (3 ^ S * core)) = 2 := by
  intro S _
  rcases h with h13 | h25
  · exact omega_tower_kill_of_diagonal_two core 3 S (by decide) (by omega)
      (omega_diagonal_two_of_mod27_thirteen core h13)
  · exact omega_tower_kill_of_diagonal_two core 3 S (by decide) (by omega)
      (omega_diagonal_two_of_mod27_twentyfive core h25)

/-- THE MOD-81 BAND TOWER KILL (the monolith's `omega_tower_digit_two_of_mod81_band`).  Every core
in the mod-81 firing band (`4`, `34`, `49` or `70`) kills its whole tower from level three upward. -/
theorem omega_tower_digit_two_of_mod81_band (core : Nat)
    (h : core % 81 = 4 ∨ core % 81 = 34 ∨ core % 81 = 49 ∨ core % 81 = 70) :
    ∀ S : Nat, 3 ≤ S → d (S + 4) (4 ^ (3 ^ S * core)) = 2 := by
  intro S _
  rcases h with h4 | h34 | h49 | h70
  · exact omega_tower_kill_of_diagonal_two core 4 S (by decide) (by omega)
      (omega_diagonal_two_of_mod81_four core h4)
  · exact omega_tower_kill_of_diagonal_two core 4 S (by decide) (by omega)
      (omega_diagonal_two_of_mod81_thirtyfour core h34)
  · exact omega_tower_kill_of_diagonal_two core 4 S (by decide) (by omega)
      (omega_diagonal_two_of_mod81_fortynine core h49)
  · exact omega_tower_kill_of_diagonal_two core 4 S (by decide) (by omega)
      (omega_diagonal_two_of_mod81_seventy core h70)

/-- THE MOD-243 BAND TOWER KILL (the monolith's `omega_tower_digit_two_of_mod243_band`).  Every core
in the mod-243 firing band (`16`, `31`, `61`, `76`, `124`, `139`, `169` or `184`) kills its whole
tower from level four upward. -/
theorem omega_tower_digit_two_of_mod243_band (core : Nat)
    (h : core % 243 = 16 ∨ core % 243 = 31 ∨ core % 243 = 61 ∨
      core % 243 = 76 ∨ core % 243 = 124 ∨ core % 243 = 139 ∨
      core % 243 = 169 ∨ core % 243 = 184) :
    ∀ S : Nat, 4 ≤ S → d (S + 5) (4 ^ (3 ^ S * core)) = 2 := by
  intro S _
  rcases h with h16 | h31 | h61 | h76 | h124 | h139 | h169 | h184
  · exact omega_tower_kill_of_diagonal_two core 5 S (by decide) (by omega)
      (omega_diagonal_two_of_mod243_sixteen core h16)
  · exact omega_tower_kill_of_diagonal_two core 5 S (by decide) (by omega)
      (omega_diagonal_two_of_mod243_thirtyone core h31)
  · exact omega_tower_kill_of_diagonal_two core 5 S (by decide) (by omega)
      (omega_diagonal_two_of_mod243_sixtyone core h61)
  · exact omega_tower_kill_of_diagonal_two core 5 S (by decide) (by omega)
      (omega_diagonal_two_of_mod243_seventysix core h76)
  · exact omega_tower_kill_of_diagonal_two core 5 S (by decide) (by omega)
      (omega_diagonal_two_of_mod243_onehundredtwentyfour core h124)
  · exact omega_tower_kill_of_diagonal_two core 5 S (by decide) (by omega)
      (omega_diagonal_two_of_mod243_onehundredthirtynine core h139)
  · exact omega_tower_kill_of_diagonal_two core 5 S (by decide) (by omega)
      (omega_diagonal_two_of_mod243_onehundredsixtynine core h169)
  · exact omega_tower_kill_of_diagonal_two core 5 S (by decide) (by omega)
      (omega_diagonal_two_of_mod243_onehundredeightyfour core h184)

/-- Reducing the second factor of a product in a residue class: if `core % m = c` then
`(a * core) % m = (a * c) % m`. -/
theorem mul_mod_of_class (a core m c : Nat) (h : core % m = c) : (a * core) % m = (a * c) % m := by
  rw [← R11A.mul_mod_right_cancel a core m, h]

/-- THE BAND DODGE IS DEAD (the monolith's `tower_dodge_dead_of_mod27_band`).  For every sheet level
`s ≥ 2` and every core in the mod-27 firing band (`13` or `25` mod 27), the tower-dodge clause of
the shadow package FAILS at `k = 3`: the stabilized tower word fires its top third inside the
clause's own window. -/
theorem tower_dodge_dead_of_mod27_band (s core : Nat) (hs : 2 ≤ s)
    (h : core % 27 = 13 ∨ core % 27 = 25) :
    ¬ (∀ k : Nat, 3 ≤ k → k ≤ s + 1 →
      (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)) := by
  intro hD
  have hdodge := hD 3 (by omega) (by omega)
  rw [show (3 : Nat) ^ 3 = 27 from rfl, show (3 : Nat) ^ (3 - 1) = 9 from rfl,
    tower_word] at hdodge
  rcases h with h13 | h25
  · rw [mul_mod_of_class (e s) core 27 13 h13, Nat.mul_mod, R5B.e_mod_27 s hs,
      show (13 : Nat) % 27 = 13 from by decide] at hdodge
    omega
  · rw [mul_mod_of_class (e s) core 27 25 h25, Nat.mul_mod, R5B.e_mod_27 s hs,
      show (25 : Nat) % 27 = 25 from by decide] at hdodge
    omega

/-! ### Part 6 — the two named primitives and their composition -/

/-- THE ROW PRIMITIVE (the monolith's `tailF_row_primitive`) — the sheet-zero family's entire carried
content, as one named 3-adic trit statement: the row word of every 3-free class-one core above the
kernel base owns its top-third fire at some depth. -/
def tailF_row_primitive : Prop :=
  ∀ core : Nat, 500 < core → ¬ 3 ∣ core →
    (core % 9 = 1 ∨ core % 9 = 4) →
      ∃ j : Nat, 2 * 3 ^ j ≤ (omegaCutWord 0 core) % 3 ^ (j + 1)

/-- THE TOWER PRIMITIVE (the monolith's `tailF_tower_primitive`) — the tower family's entire carried
content, as one named 3-adic trit statement: every diagonal-dodging tower's cut word fires its top
third in its deep tail, at depth at least `s + 2` — beyond the package's own dodge band. -/
def tailF_tower_primitive : Prop :=
  ∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core →
    (core % 9 = 4 ∨ core % 9 = 7) →
    (∀ k : Nat, 3 ≤ k → k ≤ s + 1 →
      (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)) →
      ∃ i : Nat, s + 2 ≤ i ∧
        2 * 3 ^ i ≤ (omegaCutWord s core) % 3 ^ (i + 1)

/-- THE DECOMPOSITION OF THE INPUT (the monolith's `tailF_of_row_and_tower`).  The two named
primitives compose into the full second-observer input: the row primitive carries the sheet-zero
family through the uniform row law, the tower primitive carries the tower family through the
extended observation law. -/
theorem tailF_of_row_and_tower
    (hRow : tailF_row_primitive)
    (hTower : tailF_tower_primitive) :
    R8C.TailF := by
  intro K hK hshadow
  obtain ⟨s, core, hKsc, hfree, hres, _hA, _hB1, _hB2, _hC, hD⟩ := hshadow
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · have hc14 : core % 9 = 1 ∨ core % 9 = 4 := by
      rcases hres with h4 | ⟨_, h1⟩ | ⟨h1s, h7⟩
      · exact Or.inr h4
      · exact Or.inl h1
      · exact absurd h1s (by omega)
    rw [Nat.pow_zero, Nat.one_mul] at hKsc
    have hKc : 500 < core := by rw [← hKsc]; exact hK
    obtain ⟨j, hj⟩ := hRow core hKc hfree hc14
    refine ⟨1 + j, ?_⟩
    rw [hKsc]
    exact omega_row_level_digit_two core j hj
  · have hc47 : core % 9 = 4 ∨ core % 9 = 7 := by
      rcases hres with h4 | ⟨hs0, h1⟩ | ⟨hs1', h7⟩
      · exact Or.inl h4
      · exact absurd hs0 (by omega)
      · exact Or.inr h7
    obtain ⟨i, _, hfire⟩ := hTower s core hs1 hfree hc47 hD
    refine ⟨s + 1 + i, ?_⟩
    rw [hKsc]
    exact tower_observation_digit_two s core i hfire

/-- THE EVEN-EXPONENT STATEMENT FROM THE TWO PRIMITIVES (the monolith's
`even_conjecture_of_row_and_tower`): through the lane's identification of the tail input with the
gate, the two named primitives carry the whole even-exponent statement. -/
theorem even_conjecture_of_row_and_tower
    (hRow : tailF_row_primitive)
    (hTower : tailF_tower_primitive) :
    ∀ K : Nat, 8 ≤ K → R1D.noTernaryTwo (4 ^ K) = false := fun K hK =>
  R1D.not_quiet_pow4 (R8C.tailF_iff_gate.mp (tailF_of_row_and_tower hRow hTower)) K (by omega)

/-- THE MONOLITH'S UNIVERSAL FROM THE TWO PRIMITIVES (the monolith's
`erdos_ternary_2_universal_of_row_and_tower`). -/
theorem erdos_ternary_2_universal_of_row_and_tower
    (hRow : tailF_row_primitive)
    (hTower : tailF_tower_primitive) : R1D.ErdosTernary2 :=
  R1D.erdos_ternary_2_universal (R8C.tailF_iff_gate.mp (tailF_of_row_and_tower hRow hTower))

/-- THE TOWER PRIMITIVE, READ AS THE DIAGONAL (the monolith's `tailF_tower_primitive_iff_diagonal`).
Through the descent chain, the tower primitive's window dodge IS the diagonal dodge of the core
inside the sheet's own window (the levels `3 ≤ k ≤ s + 1`): the two forms of the hypothesis are
interchangeable.  The window bound belongs to the statement: dropping it (the all-window diagonal
dodge as the hypothesis) gives a form the descent chain does not decide — the two dodge hypotheses
differ already at `(s, core) = (1, 4)` (`refuted_all_window_dodge`). -/
theorem tailF_tower_primitive_iff_diagonal :
    tailF_tower_primitive ↔
      ∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core →
        (core % 9 = 4 ∨ core % 9 = 7) →
        (∀ k : Nat, 3 ≤ k → k ≤ s + 1 →
          (omegaCutWord (k - 1) 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)) →
        ∃ i : Nat, s + 2 ≤ i ∧
          2 * 3 ^ i ≤ (omegaCutWord s core) % 3 ^ (i + 1) := by
  constructor
  · intro h s core hs hfree hres hDdiag
    refine h s core hs hfree hres ?_
    intro k hk3 hks
    rw [omega_tower_word_mod_chain core k s (by omega)]
    exact hDdiag k hk3 hks
  · intro h s core hs hfree hres hDwin
    refine h s core hs hfree hres ?_
    intro k hk3 hks
    rw [← omega_tower_word_mod_chain core k s (by omega)]
    exact hDwin k hk3 hks

/-- THE REFUTED ALL-WINDOW DODGE.  The window dodge of the pair `(s, core) = (1, 4)` holds (its
window `3 ≤ k ≤ 2` is empty) while the diagonal dodge of the core `4` fails at level 4 (the
level-four tower word `e 3 * 4 ≡ 64 (mod 81)` lies in the top third).  So the window dodge and the
all-window diagonal dodge are different hypotheses (they coincide exactly inside the window
`3 ≤ k ≤ s + 1`); the diagonal restatement of the tower primitive therefore keeps the window
bound.  (The pair `(1, 4)` is the mod-81 four class of the monolith's level-four band; the
two dodge hypotheses coincide exactly inside the window, `../scripts/r15a_check.py`.) -/
theorem refuted_all_window_dodge :
    (∀ k : Nat, 3 ≤ k → k ≤ 1 + 1 →
        (omegaCutWord 1 1 * 4) % 3 ^ k < 2 * 3 ^ (k - 1)) ∧
      ¬ (∀ k : Nat, 3 ≤ k → (omegaCutWord (k - 1) 1 * 4) % 3 ^ k < 2 * 3 ^ (k - 1)) := by
  refine ⟨fun _ hk3 hks => absurd hk3 (by omega), ?_⟩
  intro hall
  have h4 := hall 4 (by decide)
  rw [show (3 : Nat) ^ 4 = 81 from rfl, show (3 : Nat) ^ (4 - 1) = 27 from rfl,
    show omegaCutWord (4 - 1) 1 * 4 % 81 = 64 from by decide] at h4
  omega

/-- THE SURVIVOR DUST (the monolith's `omega_diagonal_survivor_dust`): the cores whose tower word
dodges the top third at EVERY level from three upward — the exact complement of the ignition
ladder, as one predicate on the core. -/
def omega_diagonal_survivor_dust (core : Nat) : Prop :=
  ∀ k : Nat, 3 ≤ k →
    (omegaCutWord (k - 1) 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)

/-- THE DUST BOUNDARY, FIRE SIDE (the monolith's `omega_diagonal_fire_of_not_dust`).  Every core
outside the dust fires the primitive diagonal at some level. -/
theorem omega_diagonal_fire_of_not_dust (core : Nat)
    (h : ¬ omega_diagonal_survivor_dust core) :
    ∃ k : Nat, 3 ≤ k ∧
      d (2 * k - 1) (4 ^ (3 ^ (k - 1) * core)) = 2 := by
  apply Classical.byContradiction
  intro hc
  apply h
  show ∀ k : Nat, 3 ≤ k → (omegaCutWord (k - 1) 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)
  intro k hk3
  by_cases hfire : 2 * 3 ^ (k - 1) ≤ (omegaCutWord (k - 1) 1 * core) % 3 ^ k
  · exact absurd ⟨k, hk3, omega_diagonal_two_universal k core (by omega) hfire⟩ hc
  · omega

/-- THE DUST BOUNDARY, TOWER SIDE (the monolith's `omega_tower_dies_of_not_dust`).  Every core
outside the dust has its WHOLE tower dead: every sheet from its first fire's level upward owns the
digit 2. -/
theorem omega_tower_dies_of_not_dust (core : Nat)
    (h : ¬ omega_diagonal_survivor_dust core) :
    ∃ k : Nat, 3 ≤ k ∧ ∀ S : Nat, k - 1 ≤ S →
      d (S + k) (4 ^ (3 ^ S * core)) = 2 := by
  obtain ⟨k, hk3, hfire⟩ := omega_diagonal_fire_of_not_dust core h
  refine ⟨k, hk3, ?_⟩
  intro S hS
  exact omega_tower_kill_of_diagonal_two core k S (by omega) (by omega) hfire

/-! ### Part 7 — the row lattice -/

/-- THE GENERIC LEVEL FIRE.  A core in class `c` modulo `3 ^ p` whose level value `4 ^ c % 3 ^ (p + 1)`
sits in the top third (`v / 3 ^ p = 2`) owns digit `p` of `4 ^ core` outright (the monolith's
`digit3_pow4_pos3_of_class`, `…_pos4_…`, `…_pos5_…` in one statement). -/
theorem digit_of_class (core c p v : Nat) (h : core % 3 ^ p = c) (hv : 4 ^ c % 3 ^ (p + 1) = v)
    (hv2 : v / 3 ^ p = 2) : d p (4 ^ core) = 2 := by
  have hm : 4 ^ core % 3 ^ (p + 1) = v := by
    rw [R5B.four_pow_mod_residue p core, h]
    exact hv
  rw [← window_digit (4 ^ core) p, hm, hv2]

/-- The generic level-27 fire (the monolith's `digit3_pow4_pos3_of_class`): a core in class `c`
modulo 27 whose level value `4 ^ c % 81 = v` sits in the top third (`v / 27 = 2`) owns digit 3 of
`4 ^ core` outright. -/
theorem digit3_pow4_pos3_of_class (core c v : Nat)
    (h : core % 27 = c) (hv : 4 ^ c % 81 = v) (hv2 : v / 27 = 2) :
    d 3 (4 ^ core) = 2 :=
  digit_of_class core c 3 v (by rw [show (3 : Nat) ^ 3 = 27 from rfl]; exact h)
    (by rw [show (3 : Nat) ^ 4 = 81 from rfl]; exact hv)
    (by rw [show (3 : Nat) ^ 3 = 27 from rfl]; exact hv2)

/-- The generic level-81 fire (the monolith's `digit3_pow4_pos4_of_class`). -/
theorem digit3_pow4_pos4_of_class (core c v : Nat)
    (h : core % 81 = c) (hv : 4 ^ c % 243 = v) (hv2 : v / 81 = 2) :
    d 4 (4 ^ core) = 2 :=
  digit_of_class core c 4 v (by rw [show (3 : Nat) ^ 4 = 81 from rfl]; exact h)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact hv)
    (by rw [show (3 : Nat) ^ 4 = 81 from rfl]; exact hv2)

/-- The generic level-243 fire (the monolith's `digit3_pow4_pos5_of_class`). -/
theorem digit3_pow4_pos5_of_class (core c v : Nat)
    (h : core % 243 = c) (hv : 4 ^ c % 729 = v) (hv2 : v / 243 = 2) :
    d 5 (4 ^ core) = 2 :=
  digit_of_class core c 5 v (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact h)
    (by rw [show (3 : Nat) ^ 6 = 729 from rfl]; exact hv)
    (by rw [show (3 : Nat) ^ 5 = 243 from rfl]; exact hv2)

/-- THE THIRTEEN FIRED CLASSES (the monolith's `s0_lattice_fire_class`): the lattice's fired classes
of the hard family, at their three levels. -/
def s0_lattice_fire_class (core : Nat) : Prop :=
  core % 27 = 19 ∨ core % 27 = 22 ∨
  core % 81 = 55 ∨ core % 81 = 58 ∨ core % 81 = 64 ∨ core % 81 = 67 ∨
  core % 243 = 85 ∨ core % 243 = 91 ∨ core % 243 = 112 ∨ core % 243 = 163 ∨
  core % 243 = 175 ∨ core % 243 = 190 ∨ core % 243 = 202

/-- THE LATTICE FIRE (the monolith's `s0_lattice_fire`).  Every one of the thirteen fired classes
owns its digit 2 unconditionally — no package, no input, no gates. -/
theorem s0_lattice_fire (core : Nat) (h : s0_lattice_fire_class core) :
    ∃ p : Nat, d p (4 ^ core) = 2 := by
  unfold s0_lattice_fire_class at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨3, digit3_pow4_pos3_of_class core 19 58 h four_pow_19_mod81 (by decide)⟩
  · exact ⟨3, digit3_pow4_pos3_of_class core 22 67 h four_pow_22_mod81 (by decide)⟩
  · exact ⟨4, digit3_pow4_pos4_of_class core 55 166 h four_pow_55_mod243 (by decide)⟩
  · exact ⟨4, digit3_pow4_pos4_of_class core 58 175 h four_pow_58_mod243 (by decide)⟩
  · exact ⟨4, digit3_pow4_pos4_of_class core 64 193 h four_pow_64_mod243 (by decide)⟩
  · exact ⟨4, digit3_pow4_pos4_of_class core 67 202 h four_pow_67_mod243 (by decide)⟩
  · exact ⟨5, digit3_pow4_pos5_of_class core 85 499 h four_pow_85_mod729 (by decide)⟩
  · exact ⟨5, digit3_pow4_pos5_of_class core 91 517 h four_pow_91_mod729 (by decide)⟩
  · exact ⟨5, digit3_pow4_pos5_of_class core 112 580 h four_pow_112_mod729 (by decide)⟩
  · exact ⟨5, digit3_pow4_pos5_of_class core 163 490 h four_pow_163_mod729 (by decide)⟩
  · exact ⟨5, digit3_pow4_pos5_of_class core 175 526 h four_pow_175_mod729 (by decide)⟩
  · exact ⟨5, digit3_pow4_pos5_of_class core 190 571 h four_pow_190_mod729 (by decide)⟩
  · exact ⟨5, digit3_pow4_pos5_of_class core 202 607 h four_pow_202_mod729 (by decide)⟩

/-- THE SEVENTEEN SURVIVORS (the monolith's `tailF_row_survivor_class`): the hard family's residue
classes that no lattice level has fired. -/
def tailF_row_survivor_class (core : Nat) : Prop :=
  core % 243 = 1 ∨ core % 243 = 4 ∨ core % 243 = 10 ∨ core % 243 = 13 ∨
  core % 243 = 28 ∨ core % 243 = 31 ∨ core % 243 = 37 ∨ core % 243 = 40 ∨
  core % 243 = 82 ∨ core % 243 = 94 ∨ core % 243 = 109 ∨ core % 243 = 118 ∨
  core % 243 = 121 ∨ core % 243 = 166 ∨ core % 243 = 172 ∨ core % 243 = 193 ∨
  core % 243 = 199

/-- THE BRIDGE (the monolith's `tailF_row_survivor_of_hard_nonfire`).  Every hard-family core that
no lattice level has fired is one of the seventeen survivors: the case tree 6 → 12 → 24 closes the
thirteen fired leaves by contradiction and lands the seventeen survivors by arithmetic. -/
theorem tailF_row_survivor_of_hard_nonfire (core : Nat)
    (hc14 : core % 9 = 1 ∨ core % 9 = 4)
    (hf : ¬ s0_lattice_fire_class core) :
    tailF_row_survivor_class core := by
  unfold tailF_row_survivor_class
  unfold s0_lattice_fire_class at hf
  -- the thirteen non-fires, read off the negated disjunction (core Lean has no `push_neg`)
  have hf' : core % 27 ≠ 19 ∧ core % 27 ≠ 22 ∧ core % 81 ≠ 55 ∧ core % 81 ≠ 58 ∧
      core % 81 ≠ 64 ∧ core % 81 ≠ 67 ∧ core % 243 ≠ 85 ∧ core % 243 ≠ 91 ∧
      core % 243 ≠ 112 ∧ core % 243 ≠ 163 ∧ core % 243 ≠ 175 ∧ core % 243 ≠ 190 ∧
      core % 243 ≠ 202 :=
    ⟨fun hc => hf (Or.inl hc),
      fun hc => hf (Or.inr (Or.inl hc)),
      fun hc => hf (Or.inr (Or.inr (Or.inl hc))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inl hc)))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))))))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))))))),
      fun hc => hf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))))))))⟩
  obtain ⟨n19, n22, n55, n58, n64, n67, n85, n91, n112, n163, n175, n190, n202⟩ := hf'
  clear hf
  -- the three levels of the case tree, as arithmetic disjunctions
  rcases hc14 with h1 | h4
  · have h27 : core % 27 = 1 ∨ core % 27 = 10 ∨ core % 27 = 19 := by omega
    rcases h27 with c1 | c10 | c19
    · have h81 : core % 81 = 1 ∨ core % 81 = 28 ∨ core % 81 = 55 := by omega
      rcases h81 with d1 | d28 | d55
      · have h243 : core % 243 = 1 ∨ core % 243 = 82 ∨ core % 243 = 163 := by omega
        rcases h243 with e1 | e82 | e163
        · omega
        · omega
        · exact absurd e163 n163
      · have h243 : core % 243 = 28 ∨ core % 243 = 109 ∨ core % 243 = 190 := by omega
        rcases h243 with e28 | e109 | e190
        · omega
        · omega
        · exact absurd e190 n190
      · exact absurd d55 n55
    · have h81 : core % 81 = 10 ∨ core % 81 = 37 ∨ core % 81 = 64 := by omega
      rcases h81 with d10 | d37 | d64
      · have h243 : core % 243 = 10 ∨ core % 243 = 91 ∨ core % 243 = 172 := by omega
        rcases h243 with e10 | e91 | e172
        · omega
        · exact absurd e91 n91
        · omega
      · have h243 : core % 243 = 37 ∨ core % 243 = 118 ∨ core % 243 = 199 := by omega
        rcases h243 with e37 | e118 | e199
        · omega
        · omega
        · omega
      · exact absurd d64 n64
    · exact absurd c19 n19
  · have h27 : core % 27 = 4 ∨ core % 27 = 13 ∨ core % 27 = 22 := by omega
    rcases h27 with c4 | c13 | c22
    · have h81 : core % 81 = 4 ∨ core % 81 = 31 ∨ core % 81 = 58 := by omega
      rcases h81 with d4 | d31 | d58
      · have h243 : core % 243 = 4 ∨ core % 243 = 85 ∨ core % 243 = 166 := by omega
        rcases h243 with e4 | e85 | e166
        · omega
        · exact absurd e85 n85
        · omega
      · have h243 : core % 243 = 31 ∨ core % 243 = 112 ∨ core % 243 = 193 := by omega
        rcases h243 with e31 | e112 | e193
        · omega
        · exact absurd e112 n112
        · omega
      · exact absurd d58 n58
    · have h81 : core % 81 = 13 ∨ core % 81 = 40 ∨ core % 81 = 67 := by omega
      rcases h81 with d13 | d40 | d67
      · have h243 : core % 243 = 13 ∨ core % 243 = 94 ∨ core % 243 = 175 := by omega
        rcases h243 with e13 | e94 | e175
        · omega
        · omega
        · exact absurd e175 n175
      · have h243 : core % 243 = 40 ∨ core % 243 = 121 ∨ core % 243 = 202 := by omega
        rcases h243 with e40 | e121 | e202
        · omega
        · omega
        · exact absurd e202 n202
      · exact absurd d67 n67
    · exact absurd c22 n22

/-- THE SHRUNK ROW INPUT (the monolith's `tailF_row_primitive_mod243`): the row primitive with all
thirteen fired classes removed. -/
def tailF_row_primitive_mod243 : Prop :=
  ∀ core : Nat, 500 < core → ¬ 3 ∣ core →
    tailF_row_survivor_class core →
      ∃ j : Nat, 2 * 3 ^ j ≤ (omegaCutWord 0 core) % 3 ^ (j + 1)

/-- THE WEAKNESS RECEIPT (the monolith's `tailF_row_primitive_mod243_of_row`): every survivor class
is a class of the hard family, so the shrunk row input follows from the row primitive. -/
theorem tailF_row_primitive_mod243_of_row (hRow : tailF_row_primitive) :
    tailF_row_primitive_mod243 := by
  intro core hK hfree hclass
  refine hRow core hK hfree ?_
  unfold tailF_row_survivor_class at hclass
  rcases hclass with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

/-- THE REPLACEMENT OF THE INPUT'S ROW HALF (the monolith's `tailF_of_tower_and_row_mod243`): the
tower primitive plus the seventeen-survivor row primitive compose into the full second-observer
input. -/
theorem tailF_of_tower_and_row_mod243
    (hTower : tailF_tower_primitive)
    (hRowMod : tailF_row_primitive_mod243) :
    R8C.TailF := by
  intro K hK hshadow
  obtain ⟨s, core, hKsc, hfree, hres, _hA, _hB1, _hB2, _hC, hD⟩ := hshadow
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · have hc14 : core % 9 = 1 ∨ core % 9 = 4 := by
      rcases hres with h4 | ⟨_, h1⟩ | ⟨h1s, h7⟩
      · exact Or.inr h4
      · exact Or.inl h1
      · exact absurd h1s (by omega)
    rw [Nat.pow_zero, Nat.one_mul] at hKsc
    have hKc : 500 < core := by rw [← hKsc]; exact hK
    by_cases hf : s0_lattice_fire_class core
    · obtain ⟨p, hp⟩ := s0_lattice_fire core hf
      rw [hKsc]
      exact ⟨p, hp⟩
    · obtain ⟨j, hj⟩ := hRowMod core hKc hfree
        (tailF_row_survivor_of_hard_nonfire core hc14 hf)
      refine ⟨1 + j, ?_⟩
      rw [hKsc]
      exact omega_row_level_digit_two core j hj
  · have hc47 : core % 9 = 4 ∨ core % 9 = 7 := by
      rcases hres with h4 | ⟨hs0, h1⟩ | ⟨hs1', h7⟩
      · exact Or.inl h4
      · exact absurd hs0 (by omega)
      · exact Or.inr h7
    obtain ⟨i, _, hfire⟩ := hTower s core hs1 hfree hc47 hD
    refine ⟨s + 1 + i, ?_⟩
    rw [hKsc]
    exact tower_observation_digit_two s core i hfire

/-- THE EVEN STATEMENT ON THE REPLACEMENT INPUT (the monolith's
`even_conjecture_of_tower_and_row_mod243`). -/
theorem even_conjecture_of_tower_and_row_mod243
    (hTower : tailF_tower_primitive)
    (hRowMod : tailF_row_primitive_mod243) :
    ∀ K : Nat, 8 ≤ K → R1D.noTernaryTwo (4 ^ K) = false := fun K hK =>
  R1D.not_quiet_pow4 (R8C.tailF_iff_gate.mp (tailF_of_tower_and_row_mod243 hTower hRowMod)) K (by omega)

/-! ### Part 7c — the wave engine's consequences: the +1 lift, the window dichotomy, the dust's shape -/

/-- The geometric mean is the core modulo three at every sheet level (the monolith's
`omega_geo_mod3`): every term of the mean is one modulo three. -/
theorem omega_geo_mod3 (s : Nat) : ∀ core : Nat, omegaGeoSum s core % 3 = core % 3 := by
  intro core
  induction core with
  | zero => rfl
  | succ core ih =>
      have hterm : ((4 ^ (3 ^ s)) ^ core) % 3 = 1 := by
        rw [Nat.pow_mod, pow4_mod_three, Nat.one_pow]
      have hgeo : omegaGeoSum s (core + 1) = omegaGeoSum s core + (4 ^ (3 ^ s)) ^ core := rfl
      rw [hgeo, Nat.add_mod, ih, hterm]
      omega

/-- The cut word's zeroth trit is the core's residue (the monolith's `omega_cut_word_mod3`). -/
theorem omega_cut_word_mod3 (s core : Nat) : omegaCutWord s core % 3 = core % 3 := by
  rw [R8C.cut_word_e, Nat.mul_mod, e_mod_three, omega_geo_mod3 s core]
  omega

/-- THE +1 LIFT LAW (the monolith's `omega_cut_word_lift_one`).  For every sheet from one onward and
every three-free core, the next sheet's cut word is this sheet's cut word plus exactly ONE unit of
the sheet's own modulus, modulo `3 ^ (s + 2)`: the square of a three-free word is one modulo three,
so the engine's increment `3 ^ (s + 1) * (W ^ 2 + 3 ^ s * W ^ 3)` is `3 ^ (s + 1)` modulo
`3 ^ (s + 2)`. -/
theorem omega_cut_word_lift_one (s core : Nat) (hs : 1 ≤ s)
    (hfree : core % 3 = 1 ∨ core % 3 = 2) :
    omegaCutWord (s + 1) core % 3 ^ (s + 1 + 1)
      = (omegaCutWord s core + 3 ^ (s + 1)) % 3 ^ (s + 1 + 1) := by
  have hmod3 : omegaCutWord s core % 3 = 1 ∨ omegaCutWord s core % 3 = 2 := by
    rw [omega_cut_word_mod3]
    exact hfree
  obtain ⟨w, hw⟩ : ∃ w, omegaCutWord s core * omegaCutWord s core = w := ⟨_, rfl⟩
  have hsq : w % 3 = 1 := by
    rcases hmod3 with h | h <;> rw [← hw, Nat.mul_mod, h] <;> decide
  obtain ⟨u, hu⟩ : ∃ u, w = 1 + 3 * u :=
    ⟨(w - 1) / 3, by omega⟩
  rw [← hw] at hu
  have heng := omega_cut_word_cube_lift_exact s core
  have hp1 : 3 ^ (s + 1) * 3 ^ s = 3 ^ (s + 1 + 1) * 3 ^ (s - 1) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have he : (s + 1) + s = (s + 1 + 1) + (s - 1) := by omega
    rw [he]
  have hp2 : 3 ^ (s + 1 + 1) = 3 * 3 ^ (s + 1) := by
    rw [Nat.pow_succ 3 (s + 1)]
    nring
  have hAB2 : 3 ^ (s + 1) * (omegaCutWord s core * omegaCutWord s core +
        3 ^ s * (omegaCutWord s core * omegaCutWord s core * omegaCutWord s core))
      = 3 ^ (s + 1) + 3 ^ (s + 1 + 1) * (u + 3 ^ (s - 1) *
        (omegaCutWord s core * omegaCutWord s core * omegaCutWord s core)) := by
    have hA : 3 ^ (s + 1) * (omegaCutWord s core * omegaCutWord s core)
        = 3 ^ (s + 1) + 3 ^ (s + 1 + 1) * u := by
      rw [hu, hp2]
      nring
    rw [Nat.mul_add, hA, ← Nat.mul_assoc (3 ^ (s + 1)) (3 ^ s)
      (omegaCutWord s core * omegaCutWord s core * omegaCutWord s core), hp1]
    nring
  obtain ⟨v, hv⟩ : ∃ v, omegaCutWord (s + 1) core
      = omegaCutWord s core + 3 ^ (s + 1) + 3 ^ (s + 1 + 1) * v :=
    ⟨u + 3 ^ (s - 1) * (omegaCutWord s core * omegaCutWord s core * omegaCutWord s core), by
      rw [heng, hAB2]
      nring⟩
  rw [hv]
  have hz : (3 ^ (s + 1 + 1) * v) % 3 ^ (s + 1 + 1) = 0 := Nat.mod_eq_zero_of_dvd ⟨v, rfl⟩
  rw [Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod]

/-- THE THREE-WINDOW DICHOTOMY (the monolith's `omega_sheet_window_dichotomy`).  Every sheet
`s ≥ 1` of every three-free core, read through its own window `omegaCutWord s core % 3 ^ (s + 2)`:
either the window sits in the top third and the power `4 ^ (3 ^ s * core)` owns its digit 2 at
position `2 s + 2`; or the window sits in the bottom third (the dodge); or the window sits in the
middle third, and then the `+1` lift makes the next sheet fire, and the blade kills every sheet
`S ≥ s + 1` at once. -/
theorem omega_sheet_window_dichotomy (s core : Nat) (hs : 1 ≤ s)
    (hfree : core % 3 = 1 ∨ core % 3 = 2) :
    (2 * 3 ^ (s + 1) ≤ omegaCutWord s core % 3 ^ (s + 1 + 1)
      ∧ d (2 * s + 2) (4 ^ (3 ^ s * core)) = 2)
    ∨ (omegaCutWord s core % 3 ^ (s + 1 + 1) < 3 ^ (s + 1))
    ∨ (3 ^ (s + 1) ≤ omegaCutWord s core % 3 ^ (s + 1 + 1)
      ∧ omegaCutWord s core % 3 ^ (s + 1 + 1) < 2 * 3 ^ (s + 1)
      ∧ ∀ S : Nat, s + 1 ≤ S → d (S + (s + 1 + 1)) (4 ^ (3 ^ S * core)) = 2) := by
  have hp3 : 3 ^ (s + 1 + 1) = 3 * 3 ^ (s + 1) := by
    rw [Nat.pow_succ 3 (s + 1)]
    nring
  have h3lt : 3 ^ (s + 1) < 3 ^ (s + 1 + 1) := by
    have hpos : 0 < 3 ^ (s + 1) := three_pow_pos _
    omega
  by_cases h1 : 2 * 3 ^ (s + 1) ≤ omegaCutWord s core % 3 ^ (s + 1 + 1)
  · refine Or.inl ⟨h1, ?_⟩
    have hobs := tower_observation_digit_two s core (s + 1) h1
    rw [show s + 1 + (s + 1) = 2 * s + 2 from by omega] at hobs
    exact hobs
  · by_cases h2 : 3 ^ (s + 1) ≤ omegaCutWord s core % 3 ^ (s + 1 + 1)
    · have hlift := omega_cut_word_lift_one s core hs hfree
      have hmodsum : omegaCutWord s core % 3 ^ (s + 1 + 1) + 3 ^ (s + 1) < 3 ^ (s + 1 + 1) := by
        omega
      have hmod : (omegaCutWord s core + 3 ^ (s + 1)) % 3 ^ (s + 1 + 1)
          = omegaCutWord s core % 3 ^ (s + 1 + 1) + 3 ^ (s + 1) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h3lt]
        exact Nat.mod_eq_of_lt hmodsum
      have hkill' : 2 * 3 ^ (s + 1) ≤ omegaCutWord (s + 1) core % 3 ^ (s + 1 + 1) := by
        rw [hlift, hmod]
        omega
      have hobs := tower_observation_digit_two (s + 1) core (s + 1) hkill'
      rw [show s + 1 + 1 + (s + 1) = 2 * (s + 1 + 1) - 1 from by omega] at hobs
      refine Or.inr (Or.inr ⟨h2, ?_, ?_⟩)
      · omega
      · intro S _
        exact omega_tower_kill_of_diagonal_two core (s + 1 + 1) S (by omega) (by omega) hobs
    · exact Or.inr (Or.inl (by omega))

/-- THE ESCALATION LAW (the monolith's `omega_window_dodge_escalates`).  If every sheet `s ≥ 1` of a
three-free core dodges its own window, then at every level `k ≥ 3` the scaled diagonal
`omegaCutWord (k − 1) 1 * core` sits at or above the middle of its window: the `+1` lift advances
the frozen diagonal one full trit per sheet, and a window-dodging sheet advances from zero or one,
never from minus one. -/
theorem omega_window_dodge_escalates (core : Nat) (hfree : core % 3 = 1 ∨ core % 3 = 2)
    (hwin : ∀ s : Nat, 1 ≤ s → omegaCutWord s core % 3 ^ (s + 1 + 1) < 2 * 3 ^ (s + 1)) :
    ∀ k : Nat, 3 ≤ k → 3 ^ (k - 1) ≤ (omegaCutWord (k - 1) 1 * core) % 3 ^ k := by
  intro k hk
  have hp3 : 3 ^ k = 3 * 3 ^ (k - 1) := by
    obtain ⟨t', rfl⟩ : ∃ t', k = t' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ]
    nring
  have hwin' := hwin (k - 2) (by omega)
  have hlift := omega_cut_word_lift_one (k - 2) core (by omega) hfree
  have e1 : k - 2 + 1 + 1 = k := by omega
  have e2 : k - 2 + 1 = k - 1 := by omega
  rw [e1, e2] at hwin' hlift
  obtain ⟨t, ht⟩ := R8C.cut_word_linear (k - 1) core
  rw [show k - 1 + 1 = k from by omega] at ht
  have h3lt : 3 ^ (k - 1) < 3 ^ k := by
    have hpos : 0 < 3 ^ (k - 1) := three_pow_pos _
    omega
  have hmod : (omegaCutWord (k - 2) core + 3 ^ (k - 1)) % 3 ^ k
      = omegaCutWord (k - 2) core % 3 ^ k + 3 ^ (k - 1) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt h3lt]
    have hsum : omegaCutWord (k - 2) core % 3 ^ k + 3 ^ (k - 1) < 3 ^ k := by omega
    exact Nat.mod_eq_of_lt hsum
  have hmods : (omegaCutWord (k - 1) 1 * core) % 3 ^ k = omegaCutWord (k - 1) core % 3 ^ k := by
    rw [tower_word, ht, Nat.add_mod]
    have hz : (3 ^ k * t) % 3 ^ k = 0 := Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
    rw [hz, Nat.add_zero, Nat.mod_mod]
  rw [hmods, hlift, hmod]
  omega

/-- THE DUST'S SHAPE (the monolith's `omega_dust_shape_middle_third`).  A three-free core whose
sheets all dodge their windows and whose diagonal dodges the fire band at every level from three
upward (the survivor dust) parks its scaled diagonal in the EXACT middle third of every window:
never the bottom third (the escalation law), never the top third (the dust). -/
theorem omega_dust_shape_middle_third (core : Nat) (hfree : core % 3 = 1 ∨ core % 3 = 2)
    (hwin : ∀ s : Nat, 1 ≤ s → omegaCutWord s core % 3 ^ (s + 1 + 1) < 2 * 3 ^ (s + 1))
    (hdust : omega_diagonal_survivor_dust core) :
    ∀ k : Nat, 3 ≤ k →
      3 ^ (k - 1) ≤ (omegaCutWord (k - 1) 1 * core) % 3 ^ k
        ∧ (omegaCutWord (k - 1) 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1) := fun k hk =>
  ⟨omega_window_dodge_escalates core hfree hwin k hk, hdust k hk⟩

/-! ### Part 8 — kernel receipts: one instance of every band law -/

/-- Instance `core = 1` of the class-one ignition: digit 3 of `4 ^ 3` is 2 (`64 = 2101₃`). -/
theorem omega_diagonal_two_of_mod_nine_one_receipt : d (2 * 2 - 1) (4 ^ (3 ^ (2 - 1) * 1)) = 2 := by
  decide

/-- Instance `core = 1`, `S = 2` of the class-one tower kill: digit 4 of `4 ^ 9` is 2. -/
theorem omega_tower_digit_two_of_mod_nine_one_receipt : d (2 + 2) (4 ^ (3 ^ 2 * 1)) = 2 := by
  decide

/-- Instance `core = 13` of the mod-27 thirteen ignition: digit 5 of `4 ^ 117` is 2. -/
theorem omega_diagonal_two_of_mod27_thirteen_receipt : d (2 * 3 - 1) (4 ^ (3 ^ (3 - 1) * 13)) = 2 := by
  decide

/-- Instance `core = 25` of the mod-27 twenty-five ignition: digit 5 of `4 ^ 225` is 2. -/
theorem omega_diagonal_two_of_mod27_twentyfive_receipt : d (2 * 3 - 1) (4 ^ (3 ^ (3 - 1) * 25)) = 2 := by
  decide

/-- Instance `core = 13`, `S = 3` of the mod-27 band tower kill, read through the modular
arithmetic of the lane: digit 6 of `4 ^ (27 * 13)` is 2 (`digit_of_modPow (27 * 13) 6 this`). -/
theorem omega_tower_digit_two_of_mod27_band_receipt : R7B.digitMod (27 * 13) 6 = 2 := by decide

/-- Instance `core = 4` of the mod-81 four ignition: digit 7 of `4 ^ 108` is 2. -/
theorem omega_diagonal_two_of_mod81_four_receipt : d (2 * 4 - 1) (4 ^ (3 ^ (4 - 1) * 4)) = 2 := by
  decide

/-- Instance `core = 34` of the mod-81 thirty-four ignition, read through the modular arithmetic of
the lane: digit 7 of `4 ^ (27 * 34)` is 2 (`digit_of_modPow (27 * 34) 7 this`). -/
theorem omega_diagonal_two_of_mod81_thirtyfour_receipt : R7B.digitMod (27 * 34) 7 = 2 := by decide

/-- Instance `core = 49` of the mod-81 forty-nine ignition, read through the modular arithmetic of
the lane: digit 7 of `4 ^ (27 * 49)` is 2 (`digit_of_modPow (27 * 49) 7 this`). -/
theorem omega_diagonal_two_of_mod81_fortynine_receipt : R7B.digitMod (27 * 49) 7 = 2 := by decide

/-- Instance `core = 70` of the mod-81 seventy ignition, read through the modular arithmetic of the
lane: digit 7 of `4 ^ (27 * 70)` is 2 (`digit_of_modPow (27 * 70) 7 this`). -/
theorem omega_diagonal_two_of_mod81_seventy_receipt : R7B.digitMod (27 * 70) 7 = 2 := by decide

/-- Instance `core = 4`, `S = 4` of the mod-81 band tower kill, read through the modular arithmetic
of the lane: digit 8 of `4 ^ (81 * 4)` is 2 (`digit_of_modPow (81 * 4) 8 this`). -/
theorem omega_tower_digit_two_of_mod81_band_receipt : R7B.digitMod (81 * 4) 8 = 2 := by decide

/-- Instance `core = 16` of the mod-243 sixteen ignition, read through the modular
arithmetic of the lane: digit 9 of `4 ^ (81 * 16)` is 2 (`digit_of_modPow (81 * 16) 9 this`). -/
theorem omega_diagonal_two_of_mod243_sixteen_receipt : R7B.digitMod (81 * 16) 9 = 2 := by decide

/-- Instance `core = 31` of the mod-243 thirty-one ignition, read through the modular
arithmetic of the lane: digit 9 of `4 ^ (81 * 31)` is 2 (`digit_of_modPow (81 * 31) 9 this`). -/
theorem omega_diagonal_two_of_mod243_thirtyone_receipt : R7B.digitMod (81 * 31) 9 = 2 := by decide

/-- Instance `core = 61` of the mod-243 sixty-one ignition, read through the modular
arithmetic of the lane: digit 9 of `4 ^ (81 * 61)` is 2 (`digit_of_modPow (81 * 61) 9 this`). -/
theorem omega_diagonal_two_of_mod243_sixtyone_receipt : R7B.digitMod (81 * 61) 9 = 2 := by decide

/-- Instance `core = 76` of the mod-243 seventy-six ignition, read through the modular
arithmetic of the lane: digit 9 of `4 ^ (81 * 76)` is 2 (`digit_of_modPow (81 * 76) 9 this`). -/
theorem omega_diagonal_two_of_mod243_seventysix_receipt : R7B.digitMod (81 * 76) 9 = 2 := by decide

/-- Instance `core = 124` of the mod-243 one hundred twenty-four ignition, read through the modular
arithmetic of the lane: digit 9 of `4 ^ (81 * 124)` is 2 (`digit_of_modPow (81 * 124) 9 this`). -/
theorem omega_diagonal_two_of_mod243_onehundredtwentyfour_receipt : R7B.digitMod (81 * 124) 9 = 2 := by decide

/-- Instance `core = 139` of the mod-243 one hundred thirty-nine ignition, read through the modular
arithmetic of the lane: digit 9 of `4 ^ (81 * 139)` is 2 (`digit_of_modPow (81 * 139) 9 this`). -/
theorem omega_diagonal_two_of_mod243_onehundredthirtynine_receipt : R7B.digitMod (81 * 139) 9 = 2 := by decide

/-- Instance `core = 169` of the mod-243 one hundred sixty-nine ignition, read through the modular
arithmetic of the lane: digit 9 of `4 ^ (81 * 169)` is 2 (`digit_of_modPow (81 * 169) 9 this`). -/
theorem omega_diagonal_two_of_mod243_onehundredsixtynine_receipt : R7B.digitMod (81 * 169) 9 = 2 := by decide

/-- Instance `core = 184` of the mod-243 one hundred eighty-four ignition, read through the modular
arithmetic of the lane: digit 9 of `4 ^ (81 * 184)` is 2 (`digit_of_modPow (81 * 184) 9 this`). -/
theorem omega_diagonal_two_of_mod243_onehundredeightyfour_receipt : R7B.digitMod (81 * 184) 9 = 2 := by decide

/-- Instance `core = 16`, `S = 5` of the mod-243 band tower kill, read through the modular
arithmetic of the lane: digit 10 of `4 ^ (243 * 16)` is 2 (`digit_of_modPow (243 * 16) 10 this`). -/
theorem omega_tower_digit_two_of_mod243_band_receipt : R7B.digitMod (243 * 16) 10 = 2 := by decide

/-- The lattice fire at one core of each of the thirteen fired classes: digit 3 of `4 ^ 19`, `4 ^ 22`
(and their lifts `46`, `49`), digit 4 of `4 ^ 55`, `4 ^ 58`, `4 ^ 64`, `4 ^ 67`, and digit 5 of
`4 ^ 85`, `4 ^ 91`, `4 ^ 112`, `4 ^ 163`, `4 ^ 175`, `4 ^ 190`, `4 ^ 202` are 2. -/
theorem s0_lattice_fire_receipts :
    d 3 (4 ^ 19) = 2 ∧ d 3 (4 ^ 46) = 2 ∧ d 3 (4 ^ 22) = 2 ∧ d 3 (4 ^ 49) = 2 ∧
    d 4 (4 ^ 55) = 2 ∧ d 4 (4 ^ 58) = 2 ∧ d 4 (4 ^ 64) = 2 ∧ d 4 (4 ^ 67) = 2 ∧
    d 5 (4 ^ 85) = 2 ∧ d 5 (4 ^ 91) = 2 ∧ d 5 (4 ^ 112) = 2 ∧ d 5 (4 ^ 163) = 2 ∧
    d 5 (4 ^ 175) = 2 ∧ d 5 (4 ^ 190) = 2 ∧ d 5 (4 ^ 202) = 2 := by
  decide

/-! ### Audit: axioms of the main theorems -/

#print axioms four_pow_mod81
#print axioms four_pow_mod243
#print axioms four_pow_mod729
#print axioms four_pow_163_mod729
#print axioms window_digit
#print axioms omega_observed_digit
#print axioms tower_observation_digit_two
#print axioms omega_row_level_digit_two
#print axioms omega_cut_word_cube_lift_exact
#print axioms omega_cut_word_stabilizes
#print axioms omega_tower_word_mod_stable
#print axioms omega_tower_word_mod_chain
#print axioms omega_tower_kill_of_diagonal_two
#print axioms omega_diagonal_two_universal
#print axioms omega_diagonal_two_of_class
#print axioms omega_diagonal_two_of_mod_nine_one
#print axioms omega_diagonal_two_of_mod27_thirteen
#print axioms omega_diagonal_two_of_mod27_twentyfive
#print axioms omega_diagonal_two_of_mod81_four
#print axioms omega_diagonal_two_of_mod81_thirtyfour
#print axioms omega_diagonal_two_of_mod81_fortynine
#print axioms omega_diagonal_two_of_mod81_seventy
#print axioms omega_diagonal_two_of_mod243_sixteen
#print axioms omega_diagonal_two_of_mod243_thirtyone
#print axioms omega_diagonal_two_of_mod243_sixtyone
#print axioms omega_diagonal_two_of_mod243_seventysix
#print axioms omega_diagonal_two_of_mod243_onehundredtwentyfour
#print axioms omega_diagonal_two_of_mod243_onehundredthirtynine
#print axioms omega_diagonal_two_of_mod243_onehundredsixtynine
#print axioms omega_diagonal_two_of_mod243_onehundredeightyfour
#print axioms omega_tower_digit_two_universal
#print axioms omega_tower_digit_two_of_mod_nine_one
#print axioms omega_tower_digit_two_of_mod27_band
#print axioms omega_tower_digit_two_of_mod81_band
#print axioms omega_tower_digit_two_of_mod243_band
#print axioms tower_dodge_dead_of_mod27_band
#print axioms tailF_of_row_and_tower
#print axioms even_conjecture_of_row_and_tower
#print axioms erdos_ternary_2_universal_of_row_and_tower
#print axioms tailF_tower_primitive_iff_diagonal
#print axioms refuted_all_window_dodge
#print axioms omega_diagonal_fire_of_not_dust
#print axioms omega_tower_dies_of_not_dust
#print axioms digit_of_class
#print axioms s0_lattice_fire
#print axioms tailF_row_survivor_of_hard_nonfire
#print axioms tailF_row_primitive_mod243_of_row
#print axioms tailF_of_tower_and_row_mod243
#print axioms even_conjecture_of_tower_and_row_mod243
#print axioms omega_cut_word_mod3
#print axioms omega_cut_word_lift_one
#print axioms omega_sheet_window_dichotomy
#print axioms omega_window_dodge_escalates
#print axioms omega_dust_shape_middle_third

end R15A
