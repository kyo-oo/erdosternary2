/-
rA17d_dust.lean — SELECTOR ROUND r17d — THE INFINITE READ OF THE SURVIVOR DUST, ITS DICTIONARY TO
THE LANE'S DIGITS, THE DUST TREE AND THE ONE-LANE DICHOTOMY IN CORE LEAN (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1b_runs`, `r1d_statement`, `r3a_descent`,
`r4a_kill`, `r4d_element`, `r5b_order`, `r7b_modpow`, `r8c_omegatail`, `rA14b_climbfamily`,
`rA15a_tower`, all earlier lane modules; `rA17d_dust.lean` sorts after `rA16b_parity.lean`).  No
placeholders, no new axioms, no kernel-bypass tactics, no `exponentiation.threshold` option.  Kernel
evaluation (`decide`) only on closed lists and closed numerals (the largest fixed power is `4 ^ 9`;
the digits of the sheet receipts are read through the modular arithmetic of the lane, `R7B.digitMod`
and `R8C.cutModB`).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed (the monolith's `digit3 x p`).
The monolith's `omegaCutWord` is `R8C.omegaCutWord` (the module `rA15a_tower.lean` only opens `R8C`),
its `lteCoeff` is `e` (`R8C.lteCoeff_eq`), its `four_power_omega_shadow_wave_tailF` is `R8C.TailF`.

This file ports `GSTTailFInfiniteRead.lean` (the survivor dust read at every level at one time) and
`one_lane_complete` of `GSTTailFOneLane.lean`, and translates the dust into the lane's digits.

  Part 1 — the port of `GSTTailFInfiniteRead.lean` (nine declarations, no corrected statement):
    `DustAt`, `dust_at_all_iff_dust`, `dust_child_anatomy`, `dust_firing_child`,
    `dust_child_inherits`, `dust_surviving_child`, `dust_base_three`, `dust_immortal`,
    `dust_blade_eats_one_of_three`, and the receipt `the_infinite_read` whose fifth slot is the
    floor identity `R8C.TailF ↔ ∀ K, 8 ≤ K → noTernaryTwo (4 ^ K) = false` (`floor_identity`).
  Part 2 — the dictionary between the dust and the digits of the sheet powers
    (`window_ne_two_iff`, `dust_level_iff_digit`, `dust_at_iff_digits`, `dust_at_iff_diagonal`).
  Part 3 — the Cantor arithmetic of the dust: the unique firing child
    (`dust_unique_firing_child`), the two-children law in dust form (`dust_two_children`) and in
    digit form (`two_children_digits`), the dust tree `dustTree` with its membership law
    (`dustTree_mem`: the members are the tower survivors `TowerSurv n`), its count
    (`dustTree_length`: `2 ^ (n - 1)` classes at every level n ≥ 1), its being duplicate-free
    (`dustTree_nodup`), the count of the survivor classes below `3 ^ n` (`tower_classes_count`),
    the tower survivors read on a sheet power (`towerSurv_iff_sheet_digits`) and their own
    two-children law (`tower_two_children`).
  Part 4 — kernel receipts by modular powers (`dustTestB`, `dustAtB`, `towerSurvB`, `sheetQuietB`,
    `tower_count_receipts`, `tower_sheet_receipts`, `dust_seven_receipt`).
  Part 5 — the one-lane dichotomy (`DustCertificate`, `one_lane`), the certificate as the quiet
    power (`dust_certificate_iff`), the gate forms (`gate_iff_exists_digit`, `gate_of_one_lane`).
  Part 6 — the refuted forms, each with its smallest counterexample.

Exact true forms (the statements of the seat brief that needed a correction):

  * Dictionary.  For every sheet `s` and every `m ≤ s + 1`,
    `DustAt m core ↔ ∀ j, 2 ≤ j → j + 1 ≤ m → d (s + 1 + j) (4 ^ (3 ^ s * core)) ≠ 2`
    (`dust_at_iff_digits`): the level-`k` dust is digit `s + k` of the sheet-`s` power, so the
    levels `3..m` are the offsets `j = 2..m - 1` after the cut `s + 1`, and the observer law stops
    at `k = s + 1`.  The form with the offsets `3 ≤ j ≤ m` is refuted at `(s, m, core) = (2, 3, 1)`
    (`refuted_dictionary_index`: `DustAt 3 1` holds and digit 6 of `4 ^ 9` is 2); the form without
    the window bound `m ≤ s + 1` is refuted at `(s, m, core) = (1, 3, 2)` (exact arithmetic,
    `../scripts/r17d_check.py`).
  * Tower survivors.  `TowerSurv n core` is `core % 3 = 1` together with the dust tests at the
    levels `2..n`.  The dust `DustAt n` itself starts at level 3, so among the cores `≡ 1 (mod 3)`
    it has `3 * 2 ^ (n - 2)` classes below `3 ^ n` (the three classes `1, 4, 7` modulo 9 all pass);
    the level-2 test removes the class 1, and `TowerSurv n` has `2 ^ (n - 1)` classes below `3 ^ n`
    at every level `n ≥ 1` (`tower_classes_count`).  On a sheet `s` with `n ≤ s + 1` the survivors
    are the cores of the family whose sheet power `4 ^ (3 ^ s * core)` is quiet in its digits
    `0..s + n` (`towerSurv_iff_sheet_digits`).  The literal reading "digits `0..n` of
    `4 ^ (3 ^ s * core)` quiet" has `3 ^ s * 2 ^ (n - s - 1)` classes (for `s + 1 ≤ n ≤ 2 s + 1`),
    not `2 ^ (n - 1)`: refuted at `(s, n) = (1, 2)`, where the three classes `1, 4, 7` pass
    (`refuted_literal_tower_count`).
  * Two-children law.  Exactly one of `core`, `core + 3 ^ n`, `core + 2 * 3 ^ n` fails the
    level-`(n + 1)` dust test, for every `n` (`dust_unique_firing_child`, written as existence and
    uniqueness, as core Lean has no `∃!` notation); a level-`n` dust parent with `n ≥ 2` has exactly
    two dust children at level `n + 1` (`dust_two_children`; the level `DustAt (n + 1)` starts at
    level 3, so the reading needs `n + 1 ≥ 3`).  Read on the digits of a sheet-`s` power this needs
    `n ≤ s` (`two_children_digits`).  The literal reading on the digits
    `0..n + 1` of the sheet-`s` power with `n > s` is refuted at `(s, n, core) = (1, 2, 4)`, where
    none of the three children carries digit 2 at position 3, and at `(1, 2, 1)`, where all three
    do (`refuted_literal_two_children`).
  * One lane.  The dichotomy needs `1 ≤ K`: at `K = 0` neither disjunct holds
    (`refuted_one_lane_zero`).  The one-lane certificate is the quiet power
    (`dust_certificate_iff : DustCertificate K ↔ 1 ≤ K ∧ quiet (4 ^ K)`), so below `3 ^ 12` it has
    exactly the two instances `K = 1` and `K = 4`.  The certificate and the survivor dust
    `R15A.omega_diagonal_survivor_dust` are different notions: `K = 4` carries the certificate and
    its core is not in the dust (`refuted_certificate_imp_dust`), and the core 7 is in the dust
    through level 13 without carrying the certificate (`refuted_dust_imp_certificate`).

Exact-arithmetic cross-check: `../scripts/r17d_check.py`.
-/

import spine
import quiet_tree
import r1b_runs
import r1d_statement
import r3a_descent
import r4a_kill
import r4d_element
import r5b_order
import r7b_modpow
import r8c_omegatail
import rA14b_climbfamily
import rA15a_tower

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
set_option autoImplicit false

namespace R17D

open R8C

/-! ### Part 1 — the port of the infinite read -/

/-- **THE LEVEL-`m` DUST** (the monolith's `DustAt`): the survivor dust truncated at level `m`:
every level `k` with `3 ≤ k ≤ m` of the scaled diagonal `omegaCutWord (k - 1) 1 * core` dodges the
top third of its window modulo `3 ^ k`. -/
def DustAt (m core : Nat) : Prop :=
  ∀ k : Nat, 3 ≤ k → k ≤ m → (omegaCutWord (k - 1) 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)

/-- **THE ALL-LEVELS TRUNCATION IS THE DUST** (the monolith's `dust_at_all_iff_dust`): the
truncations at all levels `m ≥ 3` together are the survivor dust of the fourth dimension. -/
theorem dust_at_all_iff_dust (core : Nat) :
    (∀ m : Nat, 3 ≤ m → DustAt m core) ↔ R15A.omega_diagonal_survivor_dust core := by
  constructor
  · intro h k hk3
    exact h k hk3 k hk3 (by omega)
  · intro h m _ k hk3 _
    exact h k hk3

/-- The truncations are monotone: the level-`m` dust follows from the level-`m'` dust for `m ≤ m'`. -/
theorem dust_at_mono (m m' core : Nat) (h : m ≤ m') (hd : DustAt m' core) : DustAt m core :=
  fun k hk3 hkm => hd k hk3 (by omega)

/-- THE CONGRUENCE LAW OF THE LEVELS.  A level-`k` dust test reads the core modulo `3 ^ k` only:
for `k ≤ m`, adding `j` sheets of size `3 ^ m` to the core leaves the level-`k` residue unchanged. -/
theorem dust_level_congr (k c j m : Nat) (hkm : k ≤ m) :
    (omegaCutWord (k - 1) 1 * (c + j * 3 ^ m)) % 3 ^ k = (omegaCutWord (k - 1) 1 * c) % 3 ^ k := by
  have hsplit : 3 ^ m = 3 ^ k * 3 ^ (m - k) := by
    rw [← Nat.pow_add]
    exact congrArg (Nat.pow 3) (by omega)
  have hexp : omegaCutWord (k - 1) 1 * (c + j * 3 ^ m)
      = omegaCutWord (k - 1) 1 * c + 3 ^ k * (omegaCutWord (k - 1) 1 * j * 3 ^ (m - k)) := by
    rw [hsplit]
    nring
  rw [hexp, Nat.add_mul_mod_self_left]

/-- **THE CHILD ANATOMY** (the monolith's `dust_child_anatomy`).  For every core `c` and level `m`
the level-`(m + 1)` residue of the parent splits as `q * 3 ^ m + u` with `u < 3 ^ m`, and every
child `c + j * 3 ^ m` has the level-`(m + 1)` residue `((q + j) % 3) * 3 ^ m + u`: the three
children `j = 0, 1, 2` occupy the three thirds of the next level exactly once each. -/
theorem dust_child_anatomy (m c : Nat) :
    ∃ q u : Nat, u < 3 ^ m ∧
      (omegaCutWord m 1 * c) % 3 ^ (m + 1) = q * 3 ^ m + u ∧
      ∀ j : Nat, (omegaCutWord m 1 * (c + j * 3 ^ m)) % 3 ^ (m + 1)
        = ((q + j) % 3) * 3 ^ m + u := by
  obtain ⟨r, hr⟩ : ∃ r, (omegaCutWord m 1 * c) % 3 ^ (m + 1) = r := ⟨_, rfl⟩
  have hu : r % 3 ^ m < 3 ^ m := Nat.mod_lt _ (three_pow_pos m)
  have hdec : r / 3 ^ m * 3 ^ m + r % 3 ^ m = r := by
    have h := Nat.div_add_mod r (3 ^ m)
    rw [Nat.mul_comm (3 ^ m)] at h
    exact h
  have h31 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ]; nring
  refine ⟨r / 3 ^ m, r % 3 ^ m, hu, ?_, ?_⟩
  · rw [hr]
    exact hdec.symm
  · intro j
    have hm3 : omegaCutWord m 1 % 3 = 1 := by
      rw [R15A.omega_cut_word_mod3]
    obtain ⟨w, hw⟩ : ∃ w, omegaCutWord m 1 = 3 * w + 1 := by
      refine ⟨omegaCutWord m 1 / 3, ?_⟩
      have hdm := Nat.div_add_mod (omegaCutWord m 1) 3
      rw [hm3] at hdm
      omega
    have hshift : (omegaCutWord m 1 * (c + j * 3 ^ m)) % 3 ^ (m + 1)
        = (omegaCutWord m 1 * c + j * 3 ^ m) % 3 ^ (m + 1) := by
      have hexp : omegaCutWord m 1 * (c + j * 3 ^ m)
          = (omegaCutWord m 1 * c + j * 3 ^ m) + 3 ^ (m + 1) * (j * w) := by
        rw [hw, h31]
        nring
      rw [hexp, Nat.add_mul_mod_self_left]
    obtain ⟨t0, ht0⟩ : ∃ t0, omegaCutWord m 1 * c = 3 ^ (m + 1) * t0 + r := by
      refine ⟨(omegaCutWord m 1 * c) / 3 ^ (m + 1), ?_⟩
      have hdm := Nat.div_add_mod (omegaCutWord m 1 * c) (3 ^ (m + 1))
      rw [hr] at hdm
      exact hdm.symm
    have hstep1 : (omegaCutWord m 1 * c + j * 3 ^ m) % 3 ^ (m + 1)
        = (r + j * 3 ^ m) % 3 ^ (m + 1) := by
      have hE : omegaCutWord m 1 * c + j * 3 ^ m = (r + j * 3 ^ m) + 3 ^ (m + 1) * t0 := by
        rw [ht0]
        nring
      rw [hE, Nat.add_mul_mod_self_left]
    have hdj := Nat.div_add_mod (r / 3 ^ m + j) 3
    have hcongr : (r / 3 ^ m + j) * 3 ^ m
        = (3 * ((r / 3 ^ m + j) / 3) + (r / 3 ^ m + j) % 3) * 3 ^ m := by
      rw [hdj]
    have hsplit : r + j * 3 ^ m
        = ((r / 3 ^ m + j) % 3) * 3 ^ m + r % 3 ^ m
          + 3 ^ (m + 1) * ((r / 3 ^ m + j) / 3) := by
      calc r + j * 3 ^ m
          = (r / 3 ^ m * 3 ^ m + r % 3 ^ m) + j * 3 ^ m := by rw [hdec]
        _ = (r / 3 ^ m + j) * 3 ^ m + r % 3 ^ m := by nring
        _ = (3 * ((r / 3 ^ m + j) / 3) + (r / 3 ^ m + j) % 3) * 3 ^ m
              + r % 3 ^ m := by rw [hcongr]
        _ = ((r / 3 ^ m + j) % 3) * 3 ^ m + r % 3 ^ m
              + 3 ^ (m + 1) * ((r / 3 ^ m + j) / 3) := by rw [h31]; nring
    have hv : (r / 3 ^ m + j) % 3 ≤ 2 := by
      have hlt : (r / 3 ^ m + j) % 3 < 3 := by omega
      omega
    have hprod : (r / 3 ^ m + j) % 3 * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ hv
    have hbound : (r / 3 ^ m + j) % 3 * 3 ^ m + r % 3 ^ m < 3 ^ (m + 1) := by
      rw [h31]
      omega
    rw [hshift, hstep1, hsplit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hbound

/-- **THE FIRING CHILD** (the monolith's `dust_firing_child`).  For every core `c` and level `m`
one of the three children `c`, `c + 3 ^ m`, `c + 2 * 3 ^ m` lands its level-`(m + 1)` residue in
the top third: the blade eats one of every three children, unconditionally. -/
theorem dust_firing_child (m c : Nat) :
    ∃ j : Nat, j < 3 ∧
      2 * 3 ^ m ≤ (omegaCutWord m 1 * (c + j * 3 ^ m)) % 3 ^ (m + 1) := by
  obtain ⟨q, u, _hu, _hru, hdigit⟩ := dust_child_anatomy m c
  have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq3 with hq3 | hq3 | hq3
  · refine ⟨2, by decide, ?_⟩
    have hdj := hdigit 2
    have hqj : (q + 2) % 3 = 2 := by omega
    rw [hqj] at hdj
    rw [hdj]
    omega
  · refine ⟨1, by decide, ?_⟩
    have hdj := hdigit 1
    have hqj : (q + 1) % 3 = 2 := by omega
    rw [hqj] at hdj
    rw [hdj]
    omega
  · refine ⟨0, by decide, ?_⟩
    have hdj := hdigit 0
    have hqj : (q + 0) % 3 = 2 := by omega
    rw [hqj] at hdj
    rw [hdj]
    omega

/-- The level-`k` dust test: the `k`-th conjunct of the dust, for every level `k ≥ 1`. -/
def dustTest (k c : Nat) : Prop :=
  (omegaCutWord (k - 1) 1 * c) % 3 ^ k < 2 * 3 ^ (k - 1)

/-- The level-`m` dust is the conjunction of its tests at the levels `3..m`. -/
theorem DustAt_eq (m c : Nat) : DustAt m c ↔ ∀ k : Nat, 3 ≤ k → k ≤ m → dustTest k c := Iff.rfl

/-- **THE UNIQUE FIRING CHILD.**  For every core `c` and level `m` exactly one of the three
children `c + j * 3 ^ m` (`j < 3`) fails the level-`(m + 1)` dust test: the other two sit in the
bottom and the middle third of the next level. -/
theorem dust_unique_firing_child (m c : Nat) :
    ∃ j : Nat, j < 3 ∧ ¬ dustTest (m + 1) (c + j * 3 ^ m) ∧
      ∀ j' : Nat, j' < 3 → ¬ dustTest (m + 1) (c + j' * 3 ^ m) → j' = j := by
  obtain ⟨q, u, hu, _, hdigit⟩ := dust_child_anatomy m c
  have hfire : ∀ j : Nat, (¬ dustTest (m + 1) (c + j * 3 ^ m)) ↔ (q + j) % 3 = 2 := by
    intro j
    have hmj : (q + j) % 3 < 3 := by omega
    have hd := hdigit j
    unfold dustTest
    rw [Nat.add_sub_cancel, hd]
    constructor
    · intro hbig
      apply Classical.byContradiction
      intro hne
      have hle1 : (q + j) % 3 ≤ 1 := by omega
      have hprod : (q + j) % 3 * 3 ^ m ≤ 1 * 3 ^ m := Nat.mul_le_mul_right _ hle1
      rw [Nat.one_mul] at hprod
      omega
    · intro h2
      rw [h2]
      omega
  have hq : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq with h0 | h1 | h2
  · refine ⟨2, ⟨by decide, (hfire 2).mpr (by omega)⟩, ?_⟩
    intro j' hj' hfire'
    have h := (hfire j').mp hfire'
    omega
  · refine ⟨1, ⟨by decide, (hfire 1).mpr (by omega)⟩, ?_⟩
    intro j' hj' hfire'
    have h := (hfire j').mp hfire'
    omega
  · refine ⟨0, ⟨by decide, (hfire 0).mpr (by omega)⟩, ?_⟩
    intro j' hj' hfire'
    have h := (hfire j').mp hfire'
    omega

/-- **THE INHERITANCE** (the monolith's `dust_child_inherits`).  A child `c + j * 3 ^ m` of a
level-`m` dust parent inherits every level `k ≤ m` untouched: the added multiple of `3 ^ m` is
invisible modulo `3 ^ k`. -/
theorem dust_child_inherits (m c j k : Nat) (hk3 : 3 ≤ k) (hkm : k ≤ m)
    (hc : DustAt m c) :
    (omegaCutWord (k - 1) 1 * (c + j * 3 ^ m)) % 3 ^ k < 2 * 3 ^ (k - 1) := by
  rw [dust_level_congr k c j m hkm]
  exact hc k hk3 hkm

/-- **THE SURVIVING CHILD** (the monolith's `dust_surviving_child`).  For every level-`m` dust
parent one of the three children is a level-`(m + 1)` dust survivor: every survivor spawns a
survivor. -/
theorem dust_surviving_child (m c : Nat) (hc : DustAt m c) :
    ∃ j : Nat, j < 3 ∧ DustAt (m + 1) (c + j * 3 ^ m) := by
  obtain ⟨q, u, hu, _hru, hdigit⟩ := dust_child_anatomy m c
  have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq3 with hq3 | hq3 | hq3
  · refine ⟨0, by decide, ?_⟩
    intro k hk3 hkm1
    have hcases : k ≤ m ∨ k = m + 1 := by omega
    rcases hcases with hkm | hkm
    · exact dust_child_inherits m c 0 k hk3 hkm hc
    · subst hkm
      have hqj : (q + 0) % 3 = 0 := by omega
      have hdj := hdigit 0
      rw [hqj] at hdj
      show (omegaCutWord m 1 * (c + 0 * 3 ^ m)) % 3 ^ (m + 1) < 2 * 3 ^ m
      rw [hdj, Nat.zero_mul, Nat.zero_add]
      omega
  · refine ⟨0, by decide, ?_⟩
    intro k hk3 hkm1
    have hcases : k ≤ m ∨ k = m + 1 := by omega
    rcases hcases with hkm | hkm
    · exact dust_child_inherits m c 0 k hk3 hkm hc
    · subst hkm
      have hqj : (q + 0) % 3 = 1 := by omega
      have hdj := hdigit 0
      rw [hqj] at hdj
      show (omegaCutWord m 1 * (c + 0 * 3 ^ m)) % 3 ^ (m + 1) < 2 * 3 ^ m
      rw [hdj, Nat.one_mul]
      omega
  · refine ⟨1, by decide, ?_⟩
    intro k hk3 hkm1
    have hcases : k ≤ m ∨ k = m + 1 := by omega
    rcases hcases with hkm | hkm
    · exact dust_child_inherits m c 1 k hk3 hkm hc
    · subst hkm
      have hqj : (q + 1) % 3 = 0 := by omega
      have hdj := hdigit 1
      rw [hqj] at hdj
      show (omegaCutWord m 1 * (c + 1 * 3 ^ m)) % 3 ^ (m + 1) < 2 * 3 ^ m
      rw [hdj, Nat.zero_mul, Nat.zero_add]
      omega

/-- **THE BASE** (the monolith's `dust_base_three`): the unit core carries the level-three dust
(`9709 % 27 = 16 < 18`). -/
theorem dust_base_three : DustAt 3 1 := by
  intro k hk3 hkm
  have hk : k = 3 := by omega
  subst hk
  show (omegaCutWord 2 1 * 1) % 27 < 2 * 9
  have hW : omegaCutWord 2 1 = 9709 := by rw [R8C.cut_word_one, R5B.e_two]
  rw [hW, Nat.mul_one] <;> decide

/-- **THE IMMORTALITY OF THE DUST** (the monolith's `dust_immortal`).  At every level `m ≥ 3`
there is a positive core carrying the level-`m` dust: the dust never empties at a finite level. -/
theorem dust_immortal : ∀ m : Nat, 3 ≤ m → ∃ c : Nat, 0 < c ∧ DustAt m c := by
  intro m
  induction m with
  | zero => intro h3; exact absurd h3 (by omega)
  | succ m ih =>
      intro h3
      have hcases : m = 2 ∨ 3 ≤ m := by omega
      rcases hcases with hm2 | hm3
      · rw [hm2]
        exact ⟨1, by decide, dust_base_three⟩
      · obtain ⟨c, hc0, hcd⟩ := ih hm3
        obtain ⟨j, _hj, hcd1⟩ := dust_surviving_child m c hcd
        exact ⟨c + j * 3 ^ m, by omega, hcd1⟩

/-- **THE BLADE EATS ONE OF THREE** (the monolith's `dust_blade_eats_one_of_three`).  For every
core `c` and level `m`, one of the three children has its whole tower dead: every sheet `S ≥ m`
of `4 ^ (3 ^ S * child)` owns its digit 2 at position `S + (m + 1)`. -/
theorem dust_blade_eats_one_of_three (m c : Nat) :
    ∃ j : Nat, j < 3 ∧ ∀ S : Nat, m ≤ S →
      d (S + (m + 1)) (4 ^ (3 ^ S * (c + j * 3 ^ m))) = 2 := by
  obtain ⟨j, hj3, hfire⟩ := dust_firing_child m c
  refine ⟨j, hj3, fun S _hS => ?_⟩
  exact R15A.omega_tower_digit_two_universal (m + 1) (c + j * 3 ^ m) S
    (by omega) (by omega) hfire

/-- The three exponents between the gate base and the floor base own their digit 2 in column 2. -/
theorem small_powers_loud : d 2 (4 ^ 5) = 2 ∧ d 2 (4 ^ 6) = 2 ∧ d 2 (4 ^ 7) = 2 := by decide

/-- **THE FLOOR IDENTITY.**  The gate is the even-exponent statement from the floor 8: every
`4 ^ K` with `K ≥ 8` owns a ternary digit 2.  (The exponents 5, 6, 7 are paid by the kernel.) -/
theorem floor_identity : R1D.Gate ↔ ∀ K : Nat, 8 ≤ K → R1D.noTernaryTwo (4 ^ K) = false := by
  constructor
  · intro h K hK
    exact R1D.not_quiet_pow4 h K (by omega)
  · intro h K hK
    rcases Nat.lt_or_ge K 8 with h8 | h8
    · have hk : K = 5 ∨ K = 6 ∨ K = 7 := by omega
      rcases hk with rfl | rfl | rfl
      · exact R1D.loud_of_digit small_powers_loud.1
      · exact R1D.loud_of_digit small_powers_loud.2.1
      · exact R1D.loud_of_digit small_powers_loud.2.2
    · intro hq
      have ht : R1D.noTernaryTwo (4 ^ K) = true := (R1D.quiet_iff_no_two (4 ^ K)).mp hq
      have hn := h K h8
      rw [hn] at ht
      exact Bool.noConfusion ht

/-- **THE INFINITE READ** (the monolith's `the_infinite_read`): (1) the dust is nonempty at every
level `m ≥ 3`; (2) the blade always eats one of every three children; (3) every dust survivor
spawns a dust survivor at the next level; (4) every core outside the dust has its whole tower
dead; (5) the floor identity: the input `TailF` and the even-exponent statement from the floor 8
are one object.  No hypothesis. -/
theorem the_infinite_read :
    (∀ m : Nat, 3 ≤ m → ∃ c : Nat, 0 < c ∧ DustAt m c) ∧
    (∀ m c : Nat, ∃ j : Nat, j < 3 ∧
      2 * 3 ^ m ≤ (omegaCutWord m 1 * (c + j * 3 ^ m)) % 3 ^ (m + 1)) ∧
    (∀ m c : Nat, DustAt m c →
      ∃ j : Nat, j < 3 ∧ DustAt (m + 1) (c + j * 3 ^ m)) ∧
    (∀ core : Nat, ¬ R15A.omega_diagonal_survivor_dust core →
      ∃ k : Nat, 3 ≤ k ∧ ∀ S : Nat, k - 1 ≤ S →
        d (S + k) (4 ^ (3 ^ S * core)) = 2) ∧
    (R8C.TailF ↔ ∀ K : Nat, 8 ≤ K → R1D.noTernaryTwo (4 ^ K) = false) :=
  ⟨dust_immortal,
    fun m c => dust_firing_child m c,
    fun m c hc => dust_surviving_child m c hc,
    fun core h => R15A.omega_tower_dies_of_not_dust core h,
    R8C.tailF_iff_gate.trans floor_identity⟩

/-! ### Part 2 — the dictionary between the dust and the digits of the sheet powers -/

/-- A digit is not 2 exactly when its residue window lies below two thirds of its modulus. -/
theorem window_ne_two_iff (x n : Nat) : d n x ≠ 2 ↔ x % 3 ^ (n + 1) < 2 * 3 ^ n := by
  constructor
  · exact R8C.window_lt_two x n
  · intro h h2
    rw [R1B.mod_split x n, h2] at h
    omega

/-- **THE DICTIONARY, ONE LEVEL.**  For every sheet `s`, every core and every level `k` with
`1 ≤ k ≤ s + 1`: the level-`k` dust test on the core is digit `s + k` of the sheet-`s` power
`4 ^ (3 ^ s * core)` not being 2. -/
theorem dust_level_iff_digit (s k core : Nat) (hk1 : 1 ≤ k) (hks : k ≤ s + 1) :
    (omegaCutWord (k - 1) 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1) ↔
      d (s + k) (4 ^ (3 ^ s * core)) ≠ 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [← R15A.omega_tower_word_mod_chain core (k' + 1) s (by omega),
    R15A.omega_observed_digit s core (k' + 1) (by omega) (by omega), Nat.add_sub_cancel,
    R15A.window_digit]
  exact (window_ne_two_iff _ _).symm

/-- **THE DICTIONARY** (the exact form of the seat's statement).  For every sheet `s` and every
`m ≤ s + 1`: the level-`m` dust on the core is the quietness of the digits `s + 3, …, s + m` of
the sheet-`s` power `4 ^ (3 ^ s * core)`, that is of the offsets `j = 2, …, m - 1` after the cut
`s + 1`. -/
theorem dust_at_iff_digits (s m core : Nat) (hm : m ≤ s + 1) :
    DustAt m core ↔
      ∀ j : Nat, 2 ≤ j → j + 1 ≤ m → d (s + 1 + j) (4 ^ (3 ^ s * core)) ≠ 2 := by
  constructor
  · intro h j _hj2 hjm
    have ht := h (j + 1) (by omega) hjm
    rw [dust_level_iff_digit s (j + 1) core (by omega) (by omega),
      show s + (j + 1) = s + 1 + j from by omega] at ht
    exact ht
  · intro h k hk3 hkm
    have hj := h (k - 1) (by omega) (by omega)
    rw [show s + 1 + (k - 1) = s + k from by omega] at hj
    exact (dust_level_iff_digit s k core (by omega) (by omega)).mpr hj

/-- **THE DICTIONARY, DIAGONAL FORM.**  The level-`m` dust on the core is the quietness of the
digits `2 k - 1` of the diagonal powers `4 ^ (3 ^ (k - 1) * core)` for the levels `3 ≤ k ≤ m`. -/
theorem dust_at_iff_diagonal (m core : Nat) :
    DustAt m core ↔
      ∀ k : Nat, 3 ≤ k → k ≤ m → d (2 * k - 1) (4 ^ (3 ^ (k - 1) * core)) ≠ 2 := by
  constructor
  · intro h k hk3 hkm
    have ht := h k hk3 hkm
    rw [dust_level_iff_digit (k - 1) k core (by omega) (by omega),
      show k - 1 + k = 2 * k - 1 from by omega] at ht
    exact ht
  · intro h k hk3 hkm
    rw [dust_level_iff_digit (k - 1) k core (by omega) (by omega),
      show k - 1 + k = 2 * k - 1 from by omega]
    exact h k hk3 hkm

/-! ### Part 3 — the Cantor arithmetic of the dust: the two-children law and the dust tree -/

/-- **THE TWO-CHILDREN LAW, DUST FORM.**  Every level-`n` dust parent with `n ≥ 2` has exactly two
dust children at level `n + 1`: the third child fails the level-`(n + 1)` test. -/
theorem dust_two_children (n c : Nat) (hn : 2 ≤ n) (hc : DustAt n c) :
    ∃ a b : Nat, a < 3 ∧ b < 3 ∧ a ≠ b ∧
      DustAt (n + 1) (c + a * 3 ^ n) ∧ DustAt (n + 1) (c + b * 3 ^ n) ∧
      ∀ j : Nat, j < 3 → j ≠ a → j ≠ b → ¬ DustAt (n + 1) (c + j * 3 ^ n) := by
  obtain ⟨j, hj, hfire, huniq⟩ := dust_unique_firing_child n c
  have hj3 : j < 3 := hj.1
  unfold dustTest at hfire
  have htest : ∀ j' : Nat, j' < 3 → j' ≠ j → dustTest (n + 1) (c + j' * 3 ^ n) := by
    intro j' hj' hne
    apply Classical.byContradiction
    intro hcon
    exact hne (huniq j' hj' hcon)
  have hdust : ∀ j' : Nat, j' < 3 → j' ≠ j → DustAt (n + 1) (c + j' * 3 ^ n) := by
    intro j' hj' hne
    intro k hk3 hk
    rcases Nat.lt_or_ge k (n + 1) with hlt | heq
    · rw [dust_level_congr k c j' n (by omega)]
      exact hc k hk3 (by omega)
    · have hke : k = n + 1 := by omega
      subst hke
      exact htest j' hj' hne
  have hja : (j + 1) % 3 ≠ j := by omega
  have hjb : (j + 2) % 3 ≠ j := by omega
  have ha : (j + 1) % 3 < 3 := by omega
  have hb : (j + 2) % 3 < 3 := by omega
  refine ⟨(j + 1) % 3, (j + 2) % 3, ha, hb, by omega, hdust _ ha hja, hdust _ hb hjb, ?_⟩
  intro j' hj' hja' hjb' hD
  have hX : (omegaCutWord (n + 1 - 1) 1 * (c + j' * 3 ^ n)) % 3 ^ (n + 1) < 2 * 3 ^ (n + 1 - 1) :=
    hD (n + 1) (by omega) (by omega)
  have hje : j' = j := by omega
  subst hje
  exact hfire hX

/-- **THE TWO-CHILDREN LAW, DIGIT FORM.**  For every sheet `s` with `n ≤ s` and every core,
exactly one of the three children `core`, `core + 3 ^ n`, `core + 2 * 3 ^ n` dies at the next
digit: digit `s + n + 1` of its sheet-`s` power is 2. -/
theorem two_children_digits (s n c : Nat) (hns : n ≤ s) :
    ∃ j : Nat, j < 3 ∧ d (s + (n + 1)) (4 ^ (3 ^ s * (c + j * 3 ^ n))) = 2 ∧
      ∀ j' : Nat, j' < 3 → d (s + (n + 1)) (4 ^ (3 ^ s * (c + j' * 3 ^ n))) = 2 → j' = j := by
  obtain ⟨j, hj, hfire, huniq⟩ := dust_unique_firing_child n c
  have hkey : ∀ j' : Nat,
      (d (s + (n + 1)) (4 ^ (3 ^ s * (c + j' * 3 ^ n))) = 2) ↔ ¬ dustTest (n + 1) (c + j' * 3 ^ n) := by
    intro j'
    have hobs := dust_level_iff_digit s (n + 1) (c + j' * 3 ^ n) (by omega) (by omega)
    constructor
    · intro h2 htest
      exact (hobs.mp htest) h2
    · intro hnt
      apply Classical.byContradiction
      intro hne
      exact hnt (hobs.mpr hne)
  refine ⟨j, ⟨hj.1, (hkey j).mpr hfire⟩, ?_⟩
  intro j' hj'
  exact huniq j' hj'.1 ((hkey j').mp hj'.2)

/-- The child `j` of a class `c` at level `n`, kept when it passes the level-`(n + 1)` test. -/
def dustChild (n c j : Nat) : List Nat :=
  if (omegaCutWord n 1 * (c + j * 3 ^ n)) % 3 ^ (n + 1) < 2 * 3 ^ n then [c + j * 3 ^ n] else []

/-- The lifts of a class `c` at level `n`: its three children `c + j * 3 ^ n` (`j < 3`) that pass
the level-`(n + 1)` dust test. -/
def dustLift (n c : Nat) : List Nat := dustChild n c 0 ++ dustChild n c 1 ++ dustChild n c 2

/-- The members of a child list. -/
theorem dustChild_mem (n c j x : Nat) :
    x ∈ dustChild n c j ↔ dustTest (n + 1) (c + j * 3 ^ n) ∧ x = c + j * 3 ^ n := by
  unfold dustChild
  by_cases h : (omegaCutWord n 1 * (c + j * 3 ^ n)) % 3 ^ (n + 1) < 2 * 3 ^ n
  · rw [if_pos h, List.mem_singleton]
    constructor
    · intro hx
      exact ⟨h, hx⟩
    · intro hpair
      exact hpair.2
  · rw [if_neg h]
    constructor
    · intro hpair
      exact absurd hpair.1 h
    · intro hx
      exact absurd hx (List.not_mem_nil x)

/-- The members of a lift list are the children that pass the next test. -/
theorem dustLift_mem (n c x : Nat) :
    x ∈ dustLift n c ↔ ∃ j : Nat, j < 3 ∧ dustTest (n + 1) (c + j * 3 ^ n) ∧ x = c + j * 3 ^ n := by
  unfold dustLift
  rw [List.mem_append, List.mem_append, dustChild_mem, dustChild_mem, dustChild_mem]
  constructor
  · intro h
    rcases h with h | h
    · rcases h with h | h
      · exact ⟨0, by decide, h.1, h.2⟩
      · exact ⟨1, by decide, h.1, h.2⟩
    · exact ⟨2, by decide, h.1, h.2⟩
  · intro h
    obtain ⟨j, hj, htest, hx⟩ := h
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · have hj0 : j = 0 := by omega
      subst hj0
      exact Or.inl (Or.inl ⟨htest, hx⟩)
    · rcases Nat.lt_or_ge j 2 with h2 | h2
      · have hj1 : j = 1 := by omega
        subst hj1
        exact Or.inl (Or.inr ⟨htest, hx⟩)
      · have hj2 : j = 2 := by omega
        subst hj2
        exact Or.inr ⟨htest, hx⟩

/-- The length of a child list that passes the test. -/
theorem dustChild_length_of_test (n c j : Nat) (h : dustTest (n + 1) (c + j * 3 ^ n)) :
    (dustChild n c j).length = 1 := by
  have h' : (omegaCutWord n 1 * (c + j * 3 ^ n)) % 3 ^ (n + 1) < 2 * 3 ^ n := h
  unfold dustChild
  rw [if_pos h', List.length_singleton]

/-- The length of a child list that fails the test. -/
theorem dustChild_length_of_fail (n c j : Nat) (h : ¬ dustTest (n + 1) (c + j * 3 ^ n)) :
    (dustChild n c j).length = 0 := by
  have h' : ¬ (omegaCutWord n 1 * (c + j * 3 ^ n)) % 3 ^ (n + 1) < 2 * 3 ^ n := h
  unfold dustChild
  rw [if_neg h', List.length_nil]

/-- Every class has exactly two surviving children. -/
theorem dustLift_length (n c : Nat) : (dustLift n c).length = 2 := by
  obtain ⟨j, hj, hfire, huniq⟩ := dust_unique_firing_child n c
  have hpass : ∀ j' : Nat, j' < 3 → j' ≠ j → dustTest (n + 1) (c + j' * 3 ^ n) := by
    intro j' hj' hne
    apply Classical.byContradiction
    intro hcon
    exact hne (huniq j' hj' hcon)
  unfold dustLift
  rw [List.length_append, List.length_append]
  rcases Nat.lt_or_ge j 1 with h1 | h1
  · have hj0 : j = 0 := by omega
    subst hj0
    rw [dustChild_length_of_fail n c 0 hfire,
      dustChild_length_of_test n c 1 (hpass 1 (by decide) (by decide)),
      dustChild_length_of_test n c 2 (hpass 2 (by decide) (by decide))] <;> decide
  · rcases Nat.lt_or_ge j 2 with h2 | h2
    · have hj1 : j = 1 := by omega
      subst hj1
      rw [dustChild_length_of_test n c 0 (hpass 0 (by decide) (by decide)),
        dustChild_length_of_fail n c 1 hfire,
        dustChild_length_of_test n c 2 (hpass 2 (by decide) (by decide))] <;> decide
    · have hj2 : j = 2 := by omega
      subst hj2
      rw [dustChild_length_of_test n c 0 (hpass 0 (by decide) (by decide)),
        dustChild_length_of_test n c 1 (hpass 1 (by decide) (by decide)),
        dustChild_length_of_fail n c 2 hfire] <;> decide

/-- **THE DUST TREE.**  Level 1 is the class 1; every next level is the list of the lifts of the
previous level. -/
def dustTree : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | n + 2 => (dustTree (n + 1)).flatMap (dustLift (n + 1))

/-- The step of the dust tree. -/
theorem dustTree_succ (n : Nat) : dustTree (n + 2) = (dustTree (n + 1)).flatMap (dustLift (n + 1)) :=
  rfl

/-- **THE TOWER SURVIVORS.**  The tower family's survivor classes at level `n`: the cores of the
family (`core % 3 = 1`) whose dust tests hold at the levels `2..n`. -/
def TowerSurv (n c : Nat) : Prop := c % 3 = 1 ∧ ∀ k : Nat, 2 ≤ k → k ≤ n → dustTest k c

/-- **THE MEMBERSHIP LAW OF THE DUST TREE.**  At every level `n + 1` the members of the tree are
exactly the classes below `3 ^ (n + 1)` that survive at level `n + 1`. -/
theorem dustTree_mem : ∀ n x : Nat, x ∈ dustTree (n + 1) ↔ x < 3 ^ (n + 1) ∧ TowerSurv (n + 1) x := by
  intro n
  induction n with
  | zero =>
      intro x
      rw [show dustTree 1 = [1] from rfl, List.mem_singleton]
      constructor
      · intro hx
        refine ⟨?_, ?_, ?_⟩
        · rw [hx] <;> decide
        · rw [hx] <;> decide
        · intro k hk2 hk1
          exact absurd hk2 (by omega)
      · rintro ⟨hlt, hc1, -⟩
        have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases hx with h | h | h <;> omega
  | succ n ih =>
      intro x
      rw [dustTree_succ, List.mem_flatMap]
      constructor
      · rintro ⟨c, hc, hx⟩
        obtain ⟨hlt, hsurv⟩ := (ih c).mp hc
        obtain ⟨j, hj, htest, rfl⟩ := (dustLift_mem (n + 1) c x).mp hx
        have hpow : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by rw [Nat.pow_succ]; nring
        have hjb : j * 3 ^ (n + 1) ≤ 2 * 3 ^ (n + 1) :=
          Nat.mul_le_mul_right _ (show j ≤ 2 by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hpow]
          omega
        · have hmul : j * 3 ^ (n + 1) = 3 * (j * 3 ^ n) := by rw [Nat.pow_succ]; nring
          rw [hmul, Nat.add_mul_mod_self_left, hsurv.1]
        · intro k hk2 hk
          rcases Nat.lt_or_ge k (n + 1 + 1) with hlt2 | heq
          · unfold dustTest
            rw [dust_level_congr k c j (n + 1) (by omega)]
            exact hsurv.2 k hk2 (by omega)
          · have hke : k = n + 1 + 1 := by omega
            subst hke
            exact htest
      · rintro ⟨hlt, hc1, htests⟩
        have hpow : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by rw [Nat.pow_succ]; nring
        rw [hpow] at hlt
        have hsplit : 3 ^ (n + 1) * (x / 3 ^ (n + 1)) + x % 3 ^ (n + 1) = x :=
          Nat.div_add_mod x _
        have hrlt : x % 3 ^ (n + 1) < 3 ^ (n + 1) := Nat.mod_lt x (three_pow_pos _)
        have htl : x / 3 ^ (n + 1) < 3 := by
          rcases Nat.lt_or_ge (x / 3 ^ (n + 1)) 3 with h | h
          · exact h
          · exfalso
            have hle : 3 ^ (n + 1) * 3 ≤ 3 ^ (n + 1) * (x / 3 ^ (n + 1)) := Nat.mul_le_mul_left _ h
            omega
        have hd3 : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [Nat.pow_succ]; nring⟩
        have hmod3 : x % 3 = x % 3 ^ (n + 1) % 3 := (Nat.mod_mod_of_dvd x hd3).symm
        have hlift : x = x % 3 ^ (n + 1) + x / 3 ^ (n + 1) * 3 ^ (n + 1) := by
          have hsplit' : x / 3 ^ (n + 1) * 3 ^ (n + 1) + x % 3 ^ (n + 1) = x := by
            rw [Nat.mul_comm]
            exact hsplit
          omega
        have hpar : x % 3 ^ (n + 1) < 3 ^ (n + 1) ∧ TowerSurv (n + 1) (x % 3 ^ (n + 1)) := by
          refine ⟨hrlt, ?_, ?_⟩
          · rw [← hmod3]
            omega
          · intro k hk2 hk
            unfold dustTest
            rw [← dust_level_congr k (x % 3 ^ (n + 1)) (x / 3 ^ (n + 1)) (n + 1) (by omega),
              ← hlift]
            exact htests k hk2 (by omega)
        have htest : dustTest (n + 1 + 1) (x % 3 ^ (n + 1) + x / 3 ^ (n + 1) * 3 ^ (n + 1)) := by
          rw [← hlift]
          exact htests (n + 1 + 1) (by omega) (by omega)
        have hmem : x % 3 ^ (n + 1) ∈ dustTree (n + 1) := (ih _).mpr hpar
        have hliftmem : x ∈ dustLift (n + 1) (x % 3 ^ (n + 1)) :=
          (dustLift_mem (n + 1) (x % 3 ^ (n + 1)) x).mpr ⟨x / 3 ^ (n + 1), htl, htest, hlift⟩
        exact ⟨x % 3 ^ (n + 1), hmem, hliftmem⟩

/-- The membership law at a level `n ≥ 1`. -/
theorem dustTree_mem_level (n : Nat) (hn : 1 ≤ n) (x : Nat) :
    x ∈ dustTree n ↔ x < 3 ^ n ∧ TowerSurv n x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact dustTree_mem m x

/-- **THE COUNT OF THE DUST TREE.**  At every level `n + 1` the tree has `2 ^ n` classes: the
two-children law doubles the count at every step, from the single class 1. -/
theorem dustTree_length : ∀ n : Nat, (dustTree (n + 1)).length = 2 ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [dustTree_succ, List.length_flatMap,
        sum_map_const _ 2 _ (fun a _ => dustLift_length (n + 1) a), ih, Nat.pow_succ]

/-- The count at a level `n ≥ 1`: `2 ^ (n - 1)` classes. -/
theorem dustTree_length_level (n : Nat) (hn : 1 ≤ n) : (dustTree n).length = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact dustTree_length m

/-- Two lifts of classes below `3 ^ (n + 1)` that coincide have the same class and the same digit. -/
theorem dust_lift_inj (n a j b j' : Nat) (ha : a < 3 ^ (n + 1)) (hb : b < 3 ^ (n + 1))
    (h : a + j * 3 ^ (n + 1) = b + j' * 3 ^ (n + 1)) : a = b ∧ j = j' := by
  have hm := congrArg (fun y : Nat => y % 3 ^ (n + 1)) h
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at hm
  refine ⟨hm, ?_⟩
  rw [hm] at h
  exact Nat.eq_of_mul_eq_mul_right (three_pow_pos _) (Nat.add_left_cancel h)

/-- A child list is duplicate-free (it is empty or a singleton). -/
theorem dustChild_nodup (n c j : Nat) : (dustChild n c j).Nodup := by
  unfold dustChild
  split <;> simp

/-- Two different children of a class never coincide. -/
theorem dustChild_disjoint (n c j j' : Nat) (hne : j ≠ j') (x y : Nat)
    (hx : x ∈ dustChild n c j) (hy : y ∈ dustChild n c j') : x ≠ y := by
  obtain ⟨_, rfl⟩ := (dustChild_mem n c j x).mp hx
  obtain ⟨_, hy'⟩ := (dustChild_mem n c j' y).mp hy
  intro hxy
  apply hne
  exact Nat.eq_of_mul_eq_mul_right (three_pow_pos n) (Nat.add_left_cancel (hxy.trans hy'))

/-- The lifts of one class are duplicate-free. -/
theorem dustLift_nodup (n c : Nat) : (dustLift n c).Nodup := by
  unfold dustLift
  rw [List.nodup_append]
  refine ⟨?_, dustChild_nodup n c 2, ?_⟩
  · rw [List.nodup_append]
    exact ⟨dustChild_nodup n c 0, dustChild_nodup n c 1,
      dustChild_disjoint n c 0 1 (by decide)⟩
  · intro x hx y hy
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact dustChild_disjoint n c 0 2 (by decide) x y hx hy
    · exact dustChild_disjoint n c 1 2 (by decide) x y hx hy

/-- **THE DUST TREE IS DUPLICATE-FREE** at every level `n + 1`. -/
theorem dustTree_nodup : ∀ n : Nat, (dustTree (n + 1)).Nodup := by
  intro n
  induction n with
  | zero => rw [show dustTree 1 = [1] from rfl]; decide
  | succ n ih =>
      rw [dustTree_succ]
      refine nodup_flatMap _ _ ih (fun a _ => dustLift_nodup (n + 1) a) ?_
      intro a ha b hb hab x hx y hy
      obtain ⟨j, hj, htest, rfl⟩ := (dustLift_mem (n + 1) a x).mp hx
      obtain ⟨j', hj', htest', hy'⟩ := (dustLift_mem (n + 1) b y).mp hy
      obtain ⟨ha_lt, -⟩ := (dustTree_mem n a).mp ha
      obtain ⟨hb_lt, -⟩ := (dustTree_mem n b).mp hb
      intro hxy
      obtain ⟨hab', -⟩ := dust_lift_inj n a j b j' ha_lt hb_lt (hxy.trans hy')
      exact hab hab'

/-- The tree is duplicate-free at every level `n ≥ 1`. -/
theorem dustTree_nodup_level (n : Nat) (hn : 1 ≤ n) : (dustTree n).Nodup := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact dustTree_nodup m

/-- The digit of a lift of a survivor class is decided by the level-`(n + 1)` test alone. -/
theorem tower_lift_iff (n c j : Nat) (hn : 1 ≤ n) (hc : TowerSurv n c) (hj : j < 3) :
    TowerSurv (n + 1) (c + j * 3 ^ n) ↔ dustTest (n + 1) (c + j * 3 ^ n) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hc1, htests⟩ := hc
  constructor
  · intro h
    exact h.2 (n' + 1 + 1) (by omega) (by omega)
  · intro htest
    refine ⟨?_, ?_⟩
    · have hmul : j * 3 ^ (n' + 1) = 3 * (j * 3 ^ n') := by rw [Nat.pow_succ]; nring
      rw [hmul, Nat.add_mul_mod_self_left, hc1]
    · intro k hk2 hk
      rcases Nat.lt_or_ge k (n' + 1 + 1) with hlt | heq
      · unfold dustTest
        rw [dust_level_congr k c j (n' + 1) (by omega)]
        exact htests k hk2 (by omega)
      · have hke : k = n' + 1 + 1 := by omega
        subst hke
        exact htest

/-- **THE TWO-CHILDREN LAW OF THE TOWER SURVIVORS.**  Every survivor class at level `n ≥ 1` has
exactly two survivor children at level `n + 1`. -/
theorem tower_two_children (n c : Nat) (hn : 1 ≤ n) (hc : TowerSurv n c) :
    ∃ j : Nat, j < 3 ∧ ¬ TowerSurv (n + 1) (c + j * 3 ^ n) ∧
      ∀ j' : Nat, j' < 3 → ¬ TowerSurv (n + 1) (c + j' * 3 ^ n) → j' = j := by
  obtain ⟨j, hj, hfire, huniq⟩ := dust_unique_firing_child n c
  refine ⟨j, ⟨hj.1, fun h => hfire ((tower_lift_iff n c j hn hc hj.1).mp h)⟩, ?_⟩
  intro j' hj'
  exact huniq j' hj'.1 (fun h => hj'.2 ((tower_lift_iff n c j' hn hc hj'.1).mpr h))

/-- The digits `0..s` of a sheet-`s` power of a core of the family are those of `4 ^ (3 ^ s)`. -/
theorem sheet_low_digits (s c p : Nat) (_hc1 : c % 3 = 1) (hp : p ≤ s) :
    d p (4 ^ (3 ^ s * c)) = d p 1 := by
  have hmod : 3 ^ s * c % 3 ^ (s + 1) = 3 ^ s := by
    have hdm : 3 * (c / 3) + c % 3 = c := Nat.div_add_mod c 3
    have hsplit : 3 ^ s * c = 3 ^ (s + 1) * (c / 3) + 3 ^ s * (c % 3) := by
      calc 3 ^ s * c = 3 ^ s * (3 * (c / 3) + c % 3) := by rw [hdm]
        _ = 3 ^ s * 3 * (c / 3) + 3 ^ s * (c % 3) := by nring
        _ = 3 ^ (s + 1) * (c / 3) + 3 ^ s * (c % 3) := by rw [Nat.pow_succ]
    have hlt : 3 ^ s < 3 ^ (s + 1) := by
      have hpos : 0 < 3 ^ s := three_pow_pos s
      rw [Nat.pow_succ]
      omega
    rw [hsplit, Nat.add_comm (3 ^ (s + 1) * (c / 3)) (3 ^ s * (c % 3)), Nat.add_mul_mod_self_left,
      _hc1, Nat.mul_one, Nat.mod_eq_of_lt hlt]
  have hd : d p (4 ^ (3 ^ s * c)) = d p (4 ^ (3 ^ s)) := by
    rw [R4A.digits_below_mod' (s + 1) (3 ^ s * c) p (by omega), hmod]
  have hd1 : d p (4 ^ (3 ^ s)) = d p 1 := by
    rw [pow4_3s_eq]
    exact digit_add_multiple 1 (e s) s p (by omega)
  rw [hd, hd1]

/-- The unit of sheet zero is one. -/
theorem e_zero : e 0 = 1 := by decide

/-- Digit `s + 1` of a sheet-`s` power of a core of the family is 1 (the level-one test). -/
theorem sheet_level_one (s c : Nat) (hc1 : c % 3 = 1) : d (s + 1) (4 ^ (3 ^ s * c)) ≠ 2 := by
  have hlt : dustTest 1 c := by
    unfold dustTest
    have he0 : omegaCutWord 0 1 = 1 := by rw [R8C.cut_word_one, e_zero]
    show (omegaCutWord 0 1 * c) % 3 ^ 1 < 2 * 3 ^ 0
    rw [he0, Nat.one_mul]
    omega
  exact (dust_level_iff_digit s 1 c (by omega) (by omega)).mp hlt

/-- **THE TOWER SURVIVORS ON A SHEET POWER.**  For every sheet `s` and `n ≤ s + 1`: the class
`core` survives at level `n` exactly when it is of the family and its sheet-`s` power
`4 ^ (3 ^ s * core)` is quiet in the digits `0..s + n` (the digits `0..s + 1` are automatic for
the family; the digits `s + 2..s + n` are the levels `2..n`). -/
theorem towerSurv_iff_sheet_digits (s n c : Nat) (hns : n ≤ s + 1) :
    TowerSurv n c ↔ c % 3 = 1 ∧ ∀ p : Nat, p ≤ s + n → d p (4 ^ (3 ^ s * c)) ≠ 2 := by
  constructor
  · intro h
    have hc1 : c % 3 = 1 := h.1
    have htests : ∀ k : Nat, 2 ≤ k → k ≤ n → dustTest k c := h.2
    refine ⟨hc1, ?_⟩
    intro p hp
    rcases Nat.lt_or_ge p (s + 2) with hlt | hge
    · rcases Nat.lt_or_ge p (s + 1) with hlt2 | hge2
      · rw [sheet_low_digits s c p hc1 (by omega)]
        unfold d
        have h1 : 1 / 3 ^ p ≤ 1 := Nat.div_le_self _ _
        have h2 : 1 / 3 ^ p < 3 := by omega
        rw [Nat.mod_eq_of_lt h2]
        omega
      · have hp1 : p = s + 1 := by omega
        subst hp1
        exact sheet_level_one s c hc1
    · obtain ⟨k, rfl⟩ : ∃ k, p = s + k := ⟨p - s, by omega⟩
      have hk2 : 2 ≤ k := by omega
      have hkn : k ≤ n := by omega
      exact (dust_level_iff_digit s k c (by omega) (by omega)).mp (htests k hk2 hkn)
  · intro h
    have hc1 : c % 3 = 1 := h.1
    have hdigits : ∀ p : Nat, p ≤ s + n → d p (4 ^ (3 ^ s * c)) ≠ 2 := h.2
    refine ⟨hc1, ?_⟩
    intro k hk2 hkn
    exact (dust_level_iff_digit s k c (by omega) (by omega)).mpr (hdigits (s + k) (by omega))

/-! ### Part 4 — kernel receipts by modular powers -/

/-- The modular mirror of the level-`k` dust test: the unit `e (k - 1)` is read modulo `3 ^ k`
through `modPow`, so the kernel never forms `4 ^ (3 ^ (k - 1))`. -/
def dustTestB (k c : Nat) : Bool :=
  decide ((R8C.cutModB (3 ^ (k - 1)) (k - 1) k * c) % 3 ^ k < 2 * 3 ^ (k - 1))

/-- The mirror decides the test. -/
theorem dustTestB_iff (k c : Nat) (hk : 1 ≤ k) : dustTestB k c = true ↔ dustTest k c := by
  unfold dustTestB dustTest
  rw [R8C.cut_word_one]
  have he := R8C.e_mod_modPow (k - 1) k hk
  have hmul : (e (k - 1) * c) % 3 ^ k = ((e (k - 1) % 3 ^ k) * c) % 3 ^ k := by
    simp only [Nat.mul_mod, Nat.mod_mod]
  rw [hmul, he]
  exact decide_eq_true_iff

/-- The modular mirror of the level-`m` dust. -/
def dustAtB (m c : Nat) : Bool := (List.range (m - 2)).all (fun i => dustTestB (i + 3) c)

/-- The mirror decides the level-`m` dust. -/
theorem dustAtB_iff (m c : Nat) : dustAtB m c = true ↔ DustAt m c := by
  unfold dustAtB
  rw [List.all_eq_true, DustAt_eq]
  constructor
  · intro h k hk3 hkm
    have hb := h (k - 3) (List.mem_range.mpr (by omega))
    have ht := (dustTestB_iff (k - 3 + 3) c (by omega)).mp hb
    rwa [show k - 3 + 3 = k from by omega] at ht
  · intro h i hi
    have hi' : i < m - 2 := List.mem_range.mp hi
    exact (dustTestB_iff (i + 3) c (by omega)).mpr (h (i + 3) (by omega) (by omega))

/-- The modular mirror of the tower survivors at level `n`. -/
def towerSurvB (n c : Nat) : Bool :=
  decide (c % 3 = 1) && ((List.range (n - 1)).all (fun i => dustTestB (i + 2) c))

/-- The mirror decides the tower survivors. -/
theorem towerSurvB_iff (n c : Nat) : towerSurvB n c = true ↔ TowerSurv n c := by
  unfold towerSurvB TowerSurv
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  constructor
  · rintro ⟨hc1, hall⟩
    refine ⟨hc1, ?_⟩
    intro k hk2 hkn
    have hb := hall (k - 2) (List.mem_range.mpr (by omega))
    have ht := (dustTestB_iff (k - 2 + 2) c (by omega)).mp hb
    rwa [show k - 2 + 2 = k from by omega] at ht
  · intro h
    refine ⟨h.1, ?_⟩
    intro i hi
    have hi' : i < n - 1 := List.mem_range.mp hi
    exact (dustTestB_iff (i + 2) c (by omega)).mpr (h.2 (i + 2) (by omega) (by omega))

/-- **THE COUNT OF THE TOWER SURVIVORS BELOW `3 ^ n`.**  For every level `n ≥ 1` exactly
`2 ^ (n - 1)` residue classes below `3 ^ n` survive at level `n`. -/
theorem tower_classes_count (n : Nat) (hn : 1 ≤ n) :
    ((List.range (3 ^ n)).filter (fun c => towerSurvB n c)).length = 2 ^ (n - 1) := by
  refine Eq.trans (?_ : _ = (dustTree n).length) (dustTree_length_level n hn)
  apply length_eq_of_mem
  · exact nodup_filter _ _ List.nodup_range
  · exact dustTree_nodup_level n hn
  · intro x
    rw [List.mem_filter, List.mem_range, towerSurvB_iff]
    exact (dustTree_mem_level n hn x).symm

/-- The modular mirror of "the sheet-`s` power is quiet in its digits `0..n`". -/
def sheetQuietB (s c n : Nat) : Bool :=
  (List.range (n + 1)).all (fun p => R7B.digitMod (3 ^ s * c) p != 2)

/-- The mirror decides the quietness of the digits `0..n` of the sheet-`s` power. -/
theorem sheetQuietB_iff (s c n : Nat) :
    sheetQuietB s c n = true ↔ ∀ p : Nat, p ≤ n → d p (4 ^ (3 ^ s * c)) ≠ 2 := by
  unfold sheetQuietB
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    have hb := h p (List.mem_range.mpr (by omega))
    rw [R7B.digitMod_eq] at hb
    exact bne_iff_ne.mp hb
  · intro h p hp
    have hp' : p < n + 1 := List.mem_range.mp hp
    rw [R7B.digitMod_eq]
    exact bne_iff_ne.mpr (h p (by omega))

/-- **KERNEL RECEIPTS OF THE COUNT** (by the modular arithmetic of the lane): the survivor classes
below `3 ^ n` number `2 ^ (n - 1)` for `n = 2, …, 7` (2, 4, 8, 16, 32, 64 classes). -/
theorem tower_count_receipts :
    ((List.range (3 ^ 2)).filter (fun c => towerSurvB 2 c)).length = 2 ^ (2 - 1) ∧
    ((List.range (3 ^ 3)).filter (fun c => towerSurvB 3 c)).length = 2 ^ (3 - 1) ∧
    ((List.range (3 ^ 4)).filter (fun c => towerSurvB 4 c)).length = 2 ^ (4 - 1) ∧
    ((List.range (3 ^ 5)).filter (fun c => towerSurvB 5 c)).length = 2 ^ (5 - 1) ∧
    ((List.range (3 ^ 6)).filter (fun c => towerSurvB 6 c)).length = 2 ^ (6 - 1) ∧
    ((List.range (3 ^ 7)).filter (fun c => towerSurvB 7 c)).length = 2 ^ (7 - 1) := by
  decide

/-- **KERNEL RECEIPTS ON THE SHEETS `s = 1, 2, 3`** (by the modular arithmetic of the lane): the
cores below `3 ^ (s + 1)` of the family whose sheet-`s` power is quiet in its digits `0..2 s + 1`
number `2 ^ s` (2, 4, 8 classes) — the dictionary `towerSurv_iff_sheet_digits` at the full window
of each sheet. -/
theorem tower_sheet_receipts :
    ((List.range (3 ^ 2)).filter (fun c => decide (c % 3 = 1) && sheetQuietB 1 c 3)).length
        = 2 ^ (2 - 1) ∧
    ((List.range (3 ^ 3)).filter (fun c => decide (c % 3 = 1) && sheetQuietB 2 c 5)).length
        = 2 ^ (3 - 1) ∧
    ((List.range (3 ^ 4)).filter (fun c => decide (c % 3 = 1) && sheetQuietB 3 c 7)).length
        = 2 ^ (4 - 1) := by
  decide

/-- **KERNEL RECEIPT**: the core 7 is in the dust through level 13. -/
theorem dust_seven_receipt : DustAt 13 7 := (dustAtB_iff 13 7).mp (by decide)

/-! ### Part 5 — the one-lane dichotomy -/

/-- The fire at the cut row: a core `≡ 2 (mod 3)` puts digit 2 at position `s + 1` of its sheet
power. -/
theorem fire_of_mod3_two (s core : Nat) (h : core % 3 = 2) :
    d (s + 1) (4 ^ (3 ^ s * core)) = 2 := by
  have hd : d (s + 1) (4 ^ (3 ^ s * core)) = d 0 (omegaCutWord s core) := by
    rw [show s + 1 = s + 1 + 0 from by omega]
    exact R8C.cut_digits s core 0
  have hd0 : d 0 (omegaCutWord s core) = 2 := by
    rw [R1D.d_zero, R15A.omega_cut_word_mod3, h]
  rw [hd, hd0]

/-- The fire above the cut: a core `≡ 1 (mod 9)` at a sheet `s ≥ 1` puts digit 2 at position
`s + 2` of its sheet power (the cut word is `7 * core` modulo 9 there). -/
theorem fire_of_mod9_one (s core : Nat) (hs : 1 ≤ s) (h : core % 9 = 1) :
    d (s + 2) (4 ^ (3 ^ s * core)) = 2 := by
  have h9 : omegaCutWord s core % 9 = 7 := by
    rw [R8C.cut_word_mod9 s core hs, Nat.mul_mod, h] <;> decide
  have hw : d 1 (omegaCutWord s core) = 2 := by
    apply R8C.window_two
    rw [show (3 : Nat) ^ (1 + 1) = 9 from rfl, h9] <;> decide
  have hd : d (s + 2) (4 ^ (3 ^ s * core)) = d 1 (omegaCutWord s core) := by
    rw [show s + 2 = s + 1 + 1 from by omega]
    exact R8C.cut_digits s core 1
  rw [hd]
  exact hw

/-- **THE ONE-LANE DUST CERTIFICATE** (the dust kind of the monolith's `one_lane_complete`): the
exponent's sheet-core pair carries the family clause of the shadow package and a cut word that
never fires its top third at any depth. -/
def DustCertificate (K : Nat) : Prop :=
  ∃ s core : Nat, K = 3 ^ s * core ∧ ¬ 3 ∣ core ∧
    (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧
    (∀ i : Nat, (omegaCutWord s core) % 3 ^ (i + 1) < 2 * 3 ^ i)

/-- **THE ONE-LANE DICHOTOMY.**  For every positive exponent `K`: either `4 ^ K` owns a ternary
digit 2, or the exponent carries the one-lane dust certificate. -/
theorem one_lane (K : Nat) (hK : 1 ≤ K) : (∃ p : Nat, d p (4 ^ K) = 2) ∨ DustCertificate K := by
  obtain ⟨s, core, hKsc, hfree⟩ : ∃ s core : Nat, K = 3 ^ s * core ∧ ¬ 3 ∣ core := by
    obtain ⟨hm, hc3⟩ := v3_spec K hK
    exact ⟨v3 K, K / 3 ^ v3 K, hm, fun hd => hc3 (Nat.dvd_iff_mod_eq_zero.mp hd)⟩
  by_cases hfire : ∃ p : Nat, d p (4 ^ K) = 2
  · exact Or.inl hfire
  · refine Or.inr ⟨s, core, hKsc, hfree, ?_, ?_⟩
    · have hq : ∀ p : Nat, d p (4 ^ (3 ^ s * core)) ≠ 2 := by
        intro p hp
        exact hfire ⟨p, by rw [hKsc]; exact hp⟩
      have h03 : core % 3 ≠ 0 := fun h0 => hfree (Nat.dvd_iff_mod_eq_zero.mpr h0)
      rcases Nat.lt_or_ge (core % 3) 2 with hlt | hge
      · have hc1 : core % 3 = 1 := by omega
        have h9 : core % 9 = 1 ∨ core % 9 = 4 ∨ core % 9 = 7 := by omega
        rcases h9 with h1 | h4 | h7
        · rcases Nat.eq_zero_or_pos s with rfl | hs1
          · exact Or.inr (Or.inl ⟨rfl, h1⟩)
          · exact absurd (fire_of_mod9_one s core hs1 h1) (hq (s + 2))
        · exact Or.inl h4
        · rcases Nat.eq_zero_or_pos s with rfl | hs1
          · rw [Nat.pow_zero, Nat.one_mul] at hq
            exact absurd (R14B.dust_fire_row_two core h7) (hq 2)
          · exact Or.inr (Or.inr ⟨hs1, h7⟩)
      · have hc2 : core % 3 = 2 := by
          have hlt3 : core % 3 < 3 := Nat.mod_lt _ (by decide)
          omega
        exact absurd (fire_of_mod3_two s core hc2) (hq (s + 1))
    · intro i
      by_cases htop : 2 * 3 ^ i ≤ omegaCutWord s core % 3 ^ (i + 1)
      · exact absurd (R15A.tower_observation_digit_two s core i htop)
          (fun h2 => hfire ⟨s + 1 + i, by rw [hKsc]; exact h2⟩)
      · have hlt : omegaCutWord s core % 3 ^ (i + 1) < 3 ^ (i + 1) :=
          Nat.mod_lt _ (three_pow_pos _)
        omega


/-- **THE CERTIFICATE IS THE QUIET POWER.**  An exponent carries the one-lane dust certificate
exactly when it is positive and `4 ^ K` is quiet: the certificate is the lane's shadow in the
words of the monolith (the digits `0..s` of the sheet power are those of `4 ^ (3 ^ s)`, the
digits from `s + 1` on are the digits of the cut word). -/
theorem dust_certificate_iff (K : Nat) : DustCertificate K ↔ 1 ≤ K ∧ R1D.quiet (4 ^ K) := by
  constructor
  · intro hcert
    obtain ⟨s, core, hKsc, _hfree, hfam, hnever⟩ := hcert
    have hc1 : core % 3 = 1 := by
      rcases hfam with h4 | ⟨_, h1⟩ | ⟨_, h7⟩ <;> omega
    have hc0 : 0 < core := by
      omega
    refine ⟨?_, ?_⟩
    · rw [hKsc]
      exact Nat.mul_pos (three_pow_pos s) hc0
    · show ∀ p : Nat, d p (4 ^ K) ≠ 2
      intro p hp
      have hd : d p (4 ^ (3 ^ s * core)) ≠ 2 := by
        rcases Nat.lt_or_ge p (s + 2) with hlt | hge
        · rcases Nat.lt_or_ge p (s + 1) with hlt2 | hge2
          · rw [sheet_low_digits s core p hc1 (by omega)]
            unfold d
            have h1 : 1 / 3 ^ p ≤ 1 := Nat.div_le_self _ _
            have h2 : 1 / 3 ^ p < 3 := by omega
            rw [Nat.mod_eq_of_lt h2] <;> omega
          · have hp1 : p = s + 1 := by omega
            subst hp1
            exact sheet_level_one s core hc1
        · obtain ⟨i, rfl⟩ : ∃ i, p = s + 1 + i := ⟨p - s - 1, by omega⟩
          rw [R8C.cut_digits]
          exact (window_ne_two_iff _ _).mpr (hnever i)
      rw [hKsc] at hp
      exact hd hp
  · intro h
    obtain ⟨hK, hq⟩ := h
    rcases one_lane K hK with hfire | hcert
    · exfalso
      obtain ⟨p, hp⟩ := hfire
      exact hq p hp
    · exact hcert

/-- **THE GATE IN EXISTENTIAL FORM.**  The gate says that every exponent from 5 on owns a column
with digit 2. -/
theorem gate_iff_exists_digit :
    R1D.Gate ↔ ∀ K : Nat, 5 ≤ K → ∃ p : Nat, d p (4 ^ K) = 2 := by
  constructor
  · intro h K hK
    exact R1D.exists_digit_of_not_quiet (4 ^ K) (h K hK)
  · intro h K hK hq
    obtain ⟨p, hp⟩ := h K hK
    exact hq p hp

/-- **THE GATE AS THE EMPTINESS OF THE DUST ABOVE THE KERNEL BASE.**  The gate holds exactly when
no exponent from 5 on carries the one-lane dust certificate. -/
theorem gate_of_one_lane : R1D.Gate ↔ ¬ ∃ K : Nat, 5 ≤ K ∧ DustCertificate K := by
  constructor
  · intro h
    intro hex
    obtain ⟨K, hK, hc⟩ := hex
    obtain ⟨_, hq⟩ := (dust_certificate_iff K).mp hc
    exact h K hK hq
  · intro h K hK
    by_cases hfire : ∃ p : Nat, d p (4 ^ K) = 2
    · intro hq
      obtain ⟨p, hp⟩ := hfire
      exact hq p hp
    · exact absurd ⟨K, hK, (one_lane K (by omega)).resolve_left hfire⟩ h

/-! ### Part 6 — the refuted forms, with their smallest counterexamples -/

/-- REFUTED FORM 1: the one-lane dichotomy without the positivity hypothesis.  Smallest
counterexample `K = 0`: the power `4 ^ 0 = 1` has no digit 2 and `0 = 3 ^ s * core` forces
`3 ∣ core`. -/
theorem refuted_one_lane_zero : ¬ ((∃ p : Nat, d p (4 ^ 0) = 2) ∨ DustCertificate 0) := by
  intro h
  rcases h with ⟨p, hp⟩ | hc
  · have h1 : (4 : Nat) ^ 0 = 1 := by decide
    rw [h1] at hp
    unfold d at hp
    have h1' : 1 / 3 ^ p ≤ 1 := Nat.div_le_self _ _
    have h2 : 1 / 3 ^ p < 3 := by omega
    rw [Nat.mod_eq_of_lt h2] at hp
    omega
  · obtain ⟨s, core, hKsc, hfree, _, _⟩ := hc
    have h0 : core = 0 := by
      rcases Nat.mul_eq_zero.mp (show 3 ^ s * core = 0 by rw [← hKsc]) with hz | hz
      · exact absurd hz (Nat.ne_of_gt (three_pow_pos s))
      · exact hz
    subst h0
    exact hfree ⟨0, rfl⟩

/-- REFUTED FORM 2: "the one-lane certificate implies the survivor dust".  Smallest counterexample
`K = 4`: it carries the certificate (`4 ^ 4 = 256 = 100111₃` is quiet) and its core 4 fires the
diagonal at level 4 (the level-4 tower word `e 3 * 4` is 64 modulo 81). -/
theorem refuted_certificate_imp_dust :
    DustCertificate 4 ∧ ¬ R15A.omega_diagonal_survivor_dust 4 := by
  refine ⟨(dust_certificate_iff 4).mpr ⟨by decide, ?_⟩, fun h => ?_⟩
  · exact (R4D.shadow_below_three_pow 4 (by decide)).mpr (Or.inr (Or.inr rfl))
  · exact R15A.refuted_all_window_dodge.2 h

/-- REFUTED FORM 3: "the survivor dust implies the one-lane certificate".  Smallest counterexample
`K = 7`: its core 7 is in the dust through level 13 and `4 ^ 7` has digit 2 in column 2. -/
theorem refuted_dust_imp_certificate : DustAt 13 7 ∧ ¬ DustCertificate 7 := by
  refine ⟨dust_seven_receipt, fun hc => ?_⟩
  have hq := ((dust_certificate_iff 7).mp hc).2
  have hd : d 2 (4 ^ 7) = 2 := by decide
  exact hq 2 hd

/-- REFUTED FORM 4: the dictionary with the offsets `3 ≤ j ≤ m`.  Smallest counterexample
`(s, m, core) = (2, 3, 1)`: `DustAt 3 1` holds while digit `2 + 1 + 3 = 6` of `4 ^ (3 ^ 2 * 1)` is 2. -/
theorem refuted_dictionary_index : DustAt 3 1 ∧ d (2 + 1 + 3) (4 ^ (3 ^ 2 * 1)) = 2 := by
  refine ⟨dust_base_three, ?_⟩
  decide

/-- REFUTED FORM 5: the dictionary without the window bound `m ≤ s + 1`.  Smallest counterexample
`(s, m, core) = (1, 3, 2)`: `DustAt 3 2` holds while digit `1 + 1 + 2 = 4` of `4 ^ (3 ^ 1 * 2)` is 2. -/
theorem refuted_dictionary_window : DustAt 3 2 ∧ d (1 + 1 + 2) (4 ^ (3 ^ 1 * 2)) = 2 := by
  refine ⟨(dustAtB_iff 3 2).mp (by decide), ?_⟩
  decide

/-- REFUTED FORM 6: the literal tower survivor set "digits `0..n` of the sheet-`s` power quiet".
Smallest counterexample `(s, n) = (1, 2)`: the three classes `1, 4, 7` pass, not `2 ^ (n - 1) = 2`. -/
theorem refuted_literal_tower_count :
    ((List.range (3 ^ 2)).filter (fun c => decide (c % 3 = 1) && sheetQuietB 1 c 2)).length = 3 ∧
      (2 : Nat) ^ (2 - 1) = 2 := by
  decide

/-- REFUTED FORM 7: the literal two-children law on the digits `0..n + 1` of the sheet-`s` power
with `n > s`.  Smallest counterexamples `(s, n, core) = (1, 2, 4)`, where none of the three
children `4, 13, 22` dies at digit 3 of `4 ^ (3 * core)`, and `(1, 2, 1)`, where all three
children `1, 10, 19` die there. -/
theorem refuted_literal_two_children :
    (∀ j : Nat, j < 3 → R7B.digitMod (3 * (4 + j * 9)) 3 ≠ 2) ∧
      (∀ j : Nat, j < 3 → R7B.digitMod (3 * (1 + j * 9)) 3 = 2) := by
  decide

/-! ### Audit: axioms of the main theorems -/

#print axioms dust_at_all_iff_dust
#print axioms dust_child_anatomy
#print axioms dust_firing_child
#print axioms dust_unique_firing_child
#print axioms dust_child_inherits
#print axioms dust_surviving_child
#print axioms dust_base_three
#print axioms dust_immortal
#print axioms dust_blade_eats_one_of_three
#print axioms floor_identity
#print axioms the_infinite_read
#print axioms dust_level_iff_digit
#print axioms dust_at_iff_digits
#print axioms dust_at_iff_diagonal
#print axioms dust_two_children
#print axioms two_children_digits
#print axioms dustLift_length
#print axioms dustTree_mem
#print axioms dustTree_mem_level
#print axioms dustTree_length
#print axioms dustTree_length_level
#print axioms dustTree_nodup
#print axioms dustTree_nodup_level
#print axioms tower_two_children
#print axioms towerSurv_iff_sheet_digits
#print axioms dustTestB_iff
#print axioms dustAtB_iff
#print axioms towerSurvB_iff
#print axioms tower_classes_count
#print axioms sheetQuietB_iff
#print axioms tower_count_receipts
#print axioms tower_sheet_receipts
#print axioms dust_seven_receipt
#print axioms one_lane
#print axioms dust_certificate_iff
#print axioms gate_iff_exists_digit
#print axioms gate_of_one_lane
#print axioms refuted_one_lane_zero
#print axioms refuted_certificate_imp_dust
#print axioms refuted_dust_imp_certificate
#print axioms refuted_dictionary_index
#print axioms refuted_dictionary_window
#print axioms refuted_literal_tower_count
#print axioms refuted_literal_two_children

end R17D
