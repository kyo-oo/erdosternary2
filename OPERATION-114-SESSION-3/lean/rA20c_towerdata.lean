/-
rA20c_towerdata.lean — SELECTOR ROUND r20c — THE TOWER FAMILY AND THE DUST TREE: EXACT DATA WITH
KERNEL RECEIPTS (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1d_statement`, `r4a_kill`, `r4d_element`,
`r5b_order`, `r7b_modpow`, `r8c_omegatail`, `rA11b_tables`, `rA17d_dust`, `rA18c_ghostray`,
`rA19b_towerhalf`, all of them earlier lane modules).  No placeholders, no new axioms, no
kernel-bypass tactics, no `exponentiation.threshold` option.  Kernel evaluation (`decide`) only on
closed constants: the level dust of three fixed cores through the modular mirror `R17D.dustAtB` /
`R17D.dustTestB` of the lane, a few modular digits `R7B.digitMod` and modular tests `R7B.quietMod`
of fixed sheet powers, the residues `R8C.cutModB` of three fixed cut words, and one closed list of
2046 fixed exponents.  The kernel never forms a power `4 ^ K`.

Digit convention of the lane: `d p x = x / 3 ^ p % 3`.  The level dust is `R17D.DustAt` /
`R17D.dustTest`, the window dodge is `R18C.WindowDodge`, the tower half is `R19B.TowerHalf`.

THE DATA (exact arithmetic, `../scripts/r20c_research.py`; the tables are in
`../scripts/ternary/RESEARCH_TOWER_FAMILY.md`; every receipt and every table entry is cross-checked
by `../scripts/r20c_check.py`).

  * The dust tree.  The level-m dust of the cores ≡ 1 (mod 3) has 3 · 2 ^ (m − 2) members below
    3 ^ m (6, 12, 24, … at the levels 3, 4, 5, …); its level-3 roots are 1, 4, 7, 16, 19, 22.  The
    traversal of the two-children law reaches level 26 (50 331 648 cores, below the cap 2 ^ 26).
    At every level one third of the cores are the integers of the level below (the child `j = 0`).
    Every one of the 50 331 648 integers of level 26 leaves the dust at a finite level; the deepest
    are 2055224300626 (in the dust at the levels 3 .. 75, born at level 26; class 1 mod 9), 1314669197704
    (levels 3 .. 72, born at level 26; class 4 mod 9) and 490246152316 (levels 3 .. 71, born at
    level 25; class 7 mod 9).  None of the three has the window dodge (`R18C.WindowDodge`): the first
    two fail at sheet 1, the third at sheet 3.
  * The first fire of the tower family.  For the sheets s = 1 .. 4 and the family cores u < 3 ^ 10
    (13 122 cores per sheet) the first digit 2 of `4 ^ (3 ^ s · u)` lies at a depth j ≥ 2, the depth
    law `R19B.depth_law` holds on all 52 488 (sheet, core) pairs, and the deepest first fires are
    sheet 1, u = 53539 (position 32), sheet 3, u = 48838 (position 32), sheet 2, u = 43207
    (position 29) and sheet 4, u = 43747 (position 28).  The verbatim tower primitive
    `R15A.tailF_tower_primitive` holds on the range (every window-dodging sheet owns a digit 2 at a
    depth ≥ s + 2, the deepest one at depth 30).
  * The tower half below 3 ^ 12.  The 59 048 tower exponents below 3 ^ 12 with a sheet s ≥ 1 and a
    family core: the 57 002 outside the level-12 table `R11B.levelUp 12` are killed at a column at
    most 12 (`R11B.fire_row_twelve`); the other 2046 are the closed list `familyQuietTwelve` below,
    each killed at a column at most 32.  `tower_half_below_three_pow_twelve` is `R19B.TowerHalf` on
    the range `3 ^ s · u < 3 ^ 12`.
  * The kill bound for the tower family: `c (K) ≤ 3 · D (K) + 3` for every K = 3 ^ s · u with
    u < 3 ^ 10, u ≡ 4 or 7 (mod 9) and 1 ≤ s ≤ 4 (52 488 exponents, no violation); the maximisers
    of c (K) − 3 · D (K) per sheet are K = 12, 36, 432 and 567, the last one the equality case.

Contents.
  Part 0 — two reading lemmas (`exists_digit_of_quietMod_false`, `digits_of_receipt`,
    `dodge_sheet_iff`).
  Part 1 — the three deepest dust cores: `dust_deepest_one/two/three`, `head_deepest_one/two/three`,
    `fire_deepest_one/two/three`, `first_fire_deepest_one/two/three`, `no_window_dodge_deepest_one/
    two/three`, `dodge_sheets_deepest_three`.
  Part 2 — the maximisers of the first fire: `dust_max_sheet_one/two/three/four`,
    `fire_max_sheet_one/two/three/four`, `first_fire_max_sheet_one/two/three/four`.
  Part 3 — the tower half below 3 ^ 12: `familySearch`, `familySearch_of_witness`,
    `familyQuietTwelve`, `familyQuietTwelve_filter`, `familyQuietTwelve_fire`,
    `tower_half_below_three_pow_twelve`.
  Part 4 — the kill bound for the family: `record_432`, `kill_432`, `kill_columns_family_maximisers`,
    `kill_bound_family_maximisers`.
-/

import spine
import quiet_tree
import r1d_statement
import r4a_kill
import r4d_element
import r5b_order
import r7b_modpow
import r8c_omegatail
import rA11b_tables
import rA17d_dust
import rA18c_ghostray
import rA19b_towerhalf

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
set_option autoImplicit false

namespace R20C

/-! ### Part 0 — reading lemmas for the modular receipts -/

/-- A failing modular quietness test is a digit 2 below the window: if `R7B.quietMod n K` is false,
then `4 ^ K` carries the digit 2 in some column below `n`. -/
theorem exists_digit_of_quietMod_false {n K : Nat} (h : R7B.quietMod n K = false) :
    ∃ p : Nat, p < n ∧ d p (4 ^ K) = 2 := by
  have hne : R7B.quietMod n K ≠ true := by
    rw [h]
    decide
  have hqn : ¬ quietN n K := fun hq => hne ((R7B.quietMod_iff n K).mpr hq)
  exact R11B.exists_digit_two hqn

/-- A DIGIT RECEIPT READ ON THE POWER.  A modular receipt (no digit 2 in the columns below `P`, the
digit 2 in column `P`) says that `P` is the first column of the digit 2 of `4 ^ K`. -/
theorem digits_of_receipt (K P : Nat)
    (h : (∀ p : Nat, p < P → R7B.digitMod K p ≠ 2) ∧ R7B.digitMod K P = 2) :
    (∀ p : Nat, p < P → d p (4 ^ K) ≠ 2) ∧ d P (4 ^ K) = 2 := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [← R7B.digitMod_eq]
    exact h.1 p hp
  · rw [← R7B.digitMod_eq]
    exact h.2

/-- THE SHEET-`s` CONJUNCT OF THE WINDOW DODGE BY MODULAR ARITHMETIC.  The cut word of `u` at the
sheet `s` lies below two thirds of its window modulo `3 ^ (s + 2)` exactly when the modular residue
`R8C.cutModB (3 ^ s * u) s (s + 2)` does. -/
theorem dodge_sheet_iff (s u : Nat) :
    omegaCutWord s u % 3 ^ (s + 1 + 1) < 2 * 3 ^ (s + 1) ↔
      R8C.cutModB (3 ^ s * u) s (s + 1 + 1) < 2 * 3 ^ (s + 1) := by
  rw [R8C.cut_mod_modPow s u (s + 1 + 1) (by omega)]

/-- A sheet at which the dodge fails refutes the window dodge. -/
theorem no_window_dodge_of_sheet (u s : Nat) (hs : 1 ≤ s)
    (h : ¬ (R8C.cutModB (3 ^ s * u) s (s + 1 + 1) < 2 * 3 ^ (s + 1))) : ¬ R18C.WindowDodge u := by
  intro hd
  have hs' := hd s hs
  rw [dodge_sheet_iff] at hs'
  exact h hs'

/-! ### Part 1 — the three deepest dust cores of the traversal -/

/-- KERNEL RECEIPT (the modular mirror of the lane): the core 2055224300626 (19 modulo 27) carries
the dust at every level from 3 to 75 and leaves it at level 76; as an integer it is born at level 26
(it lies between 3 ^ 25 and 3 ^ 26). -/
theorem dust_deepest_one :
    R17D.DustAt 75 2055224300626 ∧ ¬ R17D.DustAt 76 2055224300626 ∧
      3 ^ 25 ≤ 2055224300626 ∧ 2055224300626 < 3 ^ 26 := by
  refine ⟨(R17D.dustAtB_iff 75 2055224300626).mp (by decide), ?_, by decide, by decide⟩
  intro hd
  have h76 : R17D.dustTest 76 2055224300626 := hd 76 (by decide) (by decide)
  have hb : R17D.dustTestB 76 2055224300626 = false := by decide
  have hb' : R17D.dustTestB 76 2055224300626 = true :=
    (R17D.dustTestB_iff 76 2055224300626 (by decide)).mpr h76
  rw [hb] at hb'
  exact Bool.noConfusion hb'

/-- KERNEL RECEIPT: the core 1314669197704 (22 modulo 27) carries the dust at every level from 3 to
72 and leaves it at level 73; it is born at level 26. -/
theorem dust_deepest_two :
    R17D.DustAt 72 1314669197704 ∧ ¬ R17D.DustAt 73 1314669197704 ∧
      3 ^ 25 ≤ 1314669197704 ∧ 1314669197704 < 3 ^ 26 := by
  refine ⟨(R17D.dustAtB_iff 72 1314669197704).mp (by decide), ?_, by decide, by decide⟩
  intro hd
  have h73 : R17D.dustTest 73 1314669197704 := hd 73 (by decide) (by decide)
  have hb : R17D.dustTestB 73 1314669197704 = false := by decide
  have hb' : R17D.dustTestB 73 1314669197704 = true :=
    (R17D.dustTestB_iff 73 1314669197704 (by decide)).mpr h73
  rw [hb] at hb'
  exact Bool.noConfusion hb'

/-- KERNEL RECEIPT: the core 490246152316 (16 modulo 27, a family core: 7 modulo 9) carries the dust
at every level from 3 to 71 and leaves it at level 72; it is born at level 25. -/
theorem dust_deepest_three :
    R17D.DustAt 71 490246152316 ∧ ¬ R17D.DustAt 72 490246152316 ∧
      3 ^ 24 ≤ 490246152316 ∧ 490246152316 < 3 ^ 25 := by
  refine ⟨(R17D.dustAtB_iff 71 490246152316).mp (by decide), ?_, by decide, by decide⟩
  intro hd
  have h72 : R17D.dustTest 72 490246152316 := hd 72 (by decide) (by decide)
  have hb : R17D.dustTestB 72 490246152316 = false := by decide
  have hb' : R17D.dustTestB 72 490246152316 = true :=
    (R17D.dustTestB_iff 72 490246152316 (by decide)).mpr h72
  rw [hb] at hb'
  exact Bool.noConfusion hb'

/-- KERNEL RECEIPT: the head of 2055224300626 is 7 (the core is 1 modulo 9). -/
theorem head_deepest_one : (e 1 * 2055224300626) % 9 = 7 ∧ 2055224300626 % 9 = 1 := by
  decide

/-- KERNEL RECEIPT: the head of 1314669197704 is 1 (the core is 4 modulo 9). -/
theorem head_deepest_two : (e 1 * 1314669197704) % 9 = 1 ∧ 1314669197704 % 9 = 4 := by
  decide

/-- KERNEL RECEIPT: the head of 490246152316 is 4 (the core is 7 modulo 9). -/
theorem head_deepest_three : (e 1 * 490246152316) % 9 = 4 ∧ 490246152316 % 9 = 7 := by
  decide

/-- KERNEL RECEIPT: the sheet-1 power of 2055224300626 fires first at position 3 and its sheet-2
power at position 4 (both are the positions `s + 2` of a core that is 1 modulo 9). -/
theorem fire_deepest_one :
    (∀ p : Nat, p < 3 → R7B.digitMod (3 ^ 1 * 2055224300626) p ≠ 2) ∧
      R7B.digitMod (3 ^ 1 * 2055224300626) 3 = 2 ∧
      (∀ p : Nat, p < 4 → R7B.digitMod (3 ^ 2 * 2055224300626) p ≠ 2) ∧
      R7B.digitMod (3 ^ 2 * 2055224300626) 4 = 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- KERNEL RECEIPT: the sheet-1 power of 1314669197704 fires first at position 4 (its sheet row)
and its sheet-2 power at position 20. -/
theorem fire_deepest_two :
    (∀ p : Nat, p < 4 → R7B.digitMod (3 ^ 1 * 1314669197704) p ≠ 2) ∧
      R7B.digitMod (3 ^ 1 * 1314669197704) 4 = 2 ∧
      (∀ p : Nat, p < 20 → R7B.digitMod (3 ^ 2 * 1314669197704) p ≠ 2) ∧
      R7B.digitMod (3 ^ 2 * 1314669197704) 20 = 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- KERNEL RECEIPT: the sheet-1 power of 490246152316 fires first at position 7 (depth 5, beyond
its sheet row) and its sheet-2 power at position 10 (depth 7). -/
theorem fire_deepest_three :
    (∀ p : Nat, p < 7 → R7B.digitMod (3 ^ 1 * 490246152316) p ≠ 2) ∧
      R7B.digitMod (3 ^ 1 * 490246152316) 7 = 2 ∧
      (∀ p : Nat, p < 10 → R7B.digitMod (3 ^ 2 * 490246152316) p ≠ 2) ∧
      R7B.digitMod (3 ^ 2 * 490246152316) 10 = 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The first fires of the deepest core 2055224300626, read on its sheet powers. -/
theorem first_fire_deepest_one :
    (∀ p : Nat, p < 3 → d p (4 ^ (3 ^ 1 * 2055224300626)) ≠ 2) ∧ d 3 (4 ^ (3 ^ 1 * 2055224300626)) = 2 ∧
      (∀ p : Nat, p < 4 → d p (4 ^ (3 ^ 2 * 2055224300626)) ≠ 2) ∧
      d 4 (4 ^ (3 ^ 2 * 2055224300626)) = 2 :=
  ⟨digits_of_receipt (3 ^ 1 * 2055224300626) 3 ⟨fire_deepest_one.1, fire_deepest_one.2.1⟩.1,
    digits_of_receipt (3 ^ 1 * 2055224300626) 3 ⟨fire_deepest_one.1, fire_deepest_one.2.1⟩.2,
    digits_of_receipt (3 ^ 2 * 2055224300626) 4 ⟨fire_deepest_one.2.2.1, fire_deepest_one.2.2.2⟩.1,
    digits_of_receipt (3 ^ 2 * 2055224300626) 4 ⟨fire_deepest_one.2.2.1, fire_deepest_one.2.2.2⟩.2⟩

/-- The first fires of the deepest core 1314669197704, read on its sheet powers. -/
theorem first_fire_deepest_two :
    (∀ p : Nat, p < 4 → d p (4 ^ (3 ^ 1 * 1314669197704)) ≠ 2) ∧ d 4 (4 ^ (3 ^ 1 * 1314669197704)) = 2 ∧
      (∀ p : Nat, p < 20 → d p (4 ^ (3 ^ 2 * 1314669197704)) ≠ 2) ∧
      d 20 (4 ^ (3 ^ 2 * 1314669197704)) = 2 :=
  ⟨digits_of_receipt (3 ^ 1 * 1314669197704) 4 ⟨fire_deepest_two.1, fire_deepest_two.2.1⟩.1,
    digits_of_receipt (3 ^ 1 * 1314669197704) 4 ⟨fire_deepest_two.1, fire_deepest_two.2.1⟩.2,
    digits_of_receipt (3 ^ 2 * 1314669197704) 20 ⟨fire_deepest_two.2.2.1, fire_deepest_two.2.2.2⟩.1,
    digits_of_receipt (3 ^ 2 * 1314669197704) 20 ⟨fire_deepest_two.2.2.1, fire_deepest_two.2.2.2⟩.2⟩

/-- The first fires of the deepest core 490246152316, read on its sheet powers. -/
theorem first_fire_deepest_three :
    (∀ p : Nat, p < 7 → d p (4 ^ (3 ^ 1 * 490246152316)) ≠ 2) ∧ d 7 (4 ^ (3 ^ 1 * 490246152316)) = 2 ∧
      (∀ p : Nat, p < 10 → d p (4 ^ (3 ^ 2 * 490246152316)) ≠ 2) ∧
      d 10 (4 ^ (3 ^ 2 * 490246152316)) = 2 :=
  ⟨digits_of_receipt (3 ^ 1 * 490246152316) 7 ⟨fire_deepest_three.1, fire_deepest_three.2.1⟩.1,
    digits_of_receipt (3 ^ 1 * 490246152316) 7 ⟨fire_deepest_three.1, fire_deepest_three.2.1⟩.2,
    digits_of_receipt (3 ^ 2 * 490246152316) 10 ⟨fire_deepest_three.2.2.1, fire_deepest_three.2.2.2⟩.1,
    digits_of_receipt (3 ^ 2 * 490246152316) 10 ⟨fire_deepest_three.2.2.1, fire_deepest_three.2.2.2⟩.2⟩

/-- KERNEL RECEIPT: the deepest core 2055224300626 does not dodge its window at sheet 1 (the
residue of its sheet-1 cut word modulo 27 lies in the top third), so it has no window dodge. -/
theorem no_window_dodge_deepest_one : ¬ R18C.WindowDodge 2055224300626 := by
  no_window_dodge_of_sheet 2055224300626 1 (by decide) (by decide)

/-- KERNEL RECEIPT: the deepest core 1314669197704 does not dodge its window at sheet 1. -/
theorem no_window_dodge_deepest_two : ¬ R18C.WindowDodge 1314669197704 := by
  no_window_dodge_of_sheet 1314669197704 1 (by decide) (by decide)

/-- KERNEL RECEIPT: the deepest core 490246152316 dodges its window at the sheets 1 and 2 and not
at sheet 3, so it has no window dodge. -/
theorem dodge_sheets_deepest_three :
    (R8C.cutModB (3 ^ 1 * 490246152316) 1 (1 + 1 + 1) < 2 * 3 ^ (1 + 1)) ∧
      (R8C.cutModB (3 ^ 2 * 490246152316) 2 (2 + 1 + 1) < 2 * 3 ^ (2 + 1)) ∧
      ¬ (R8C.cutModB (3 ^ 3 * 490246152316) 3 (3 + 1 + 1) < 2 * 3 ^ (3 + 1)) := by
  decide

/-- KERNEL RECEIPT: the deepest core 490246152316 has no window dodge (it fails at sheet 3). -/
theorem no_window_dodge_deepest_three : ¬ R18C.WindowDodge 490246152316 :=
  no_window_dodge_of_sheet 490246152316 3 (by decide) dodge_sheets_deepest_three.2.2

/-! ### Part 2 — the maximisers of the first fire of the tower family -/

/-- KERNEL RECEIPT: the core 53539 fails the level-3 dust test, so it is in the dust at no level
(the maximiser of the sheet-1 first fire is outside the dust from the start). -/
theorem dust_max_sheet_one : ¬ R17D.DustAt 3 53539 := by
  intro hd
  have h3 : R17D.dustTest 3 53539 := hd 3 (by decide) (by decide)
  have hb : R17D.dustTestB 3 53539 = false := by decide
  have hb' : R17D.dustTestB 3 53539 = true := (R17D.dustTestB_iff 3 53539 (by decide)).mpr h3
  rw [hb] at hb'
  exact Bool.noConfusion hb'

/-- KERNEL RECEIPT: the core 43207 carries the level-3 dust and leaves it at level 4. -/
theorem dust_max_sheet_two : R17D.DustAt 3 43207 ∧ ¬ R17D.DustAt 4 43207 := by
  refine ⟨(R17D.dustAtB_iff 3 43207).mp (by decide), ?_⟩
  intro hd
  have h4 : R17D.dustTest 4 43207 := hd 4 (by decide) (by decide)
  have hb : R17D.dustTestB 4 43207 = false := by decide
  have hb' : R17D.dustTestB 4 43207 = true := (R17D.dustTestB_iff 4 43207 (by decide)).mpr h4
  rw [hb] at hb'
  exact Bool.noConfusion hb'

/-- KERNEL RECEIPT: the core 48838 carries the dust at the levels 3 .. 6 and leaves it at level 7. -/
theorem dust_max_sheet_three : R17D.DustAt 6 48838 ∧ ¬ R17D.DustAt 7 48838 := by
  refine ⟨(R17D.dustAtB_iff 6 48838).mp (by decide), ?_⟩
  intro hd
  have h7 : R17D.dustTest 7 48838 := hd 7 (by decide) (by decide)
  have hb : R17D.dustTestB 7 48838 = false := by decide
  have hb' : R17D.dustTestB 7 48838 = true := (R17D.dustTestB_iff 7 48838 (by decide)).mpr h7
  rw [hb] at hb'
  exact Bool.noConfusion hb'

/-- KERNEL RECEIPT: the core 43747 carries the dust at the levels 3 .. 7 and leaves it at level 8. -/
theorem dust_max_sheet_four : R17D.DustAt 7 43747 ∧ ¬ R17D.DustAt 8 43747 := by
  refine ⟨(R17D.dustAtB_iff 7 43747).mp (by decide), ?_⟩
  intro hd
  have h8 : R17D.dustTest 8 43747 := hd 8 (by decide) (by decide)
  have hb : R17D.dustTestB 8 43747 = false := by decide
  have hb' : R17D.dustTestB 8 43747 = true := (R17D.dustTestB_iff 8 43747 (by decide)).mpr h8
  rw [hb] at hb'
  exact Bool.noConfusion hb'

/-- KERNEL RECEIPT (the deepest first fire of the range): the sheet-1 power `4 ^ (3 · 53539)` is
quiet in its columns 0 .. 31 and carries the digit 2 in column 32. -/
theorem fire_max_sheet_one :
    (∀ p : Nat, p < 32 → R7B.digitMod (3 ^ 1 * 53539) p ≠ 2) ∧ R7B.digitMod (3 ^ 1 * 53539) 32 = 2 :=
  ⟨by decide, by decide⟩

/-- KERNEL RECEIPT: the sheet-2 power `4 ^ (9 · 43207)` is quiet in its columns 0 .. 28 and carries
the digit 2 in column 29. -/
theorem fire_max_sheet_two :
    (∀ p : Nat, p < 29 → R7B.digitMod (3 ^ 2 * 43207) p ≠ 2) ∧ R7B.digitMod (3 ^ 2 * 43207) 29 = 2 :=
  ⟨by decide, by decide⟩

/-- KERNEL RECEIPT: the sheet-3 power `4 ^ (27 · 48838)` is quiet in its columns 0 .. 31 and carries
the digit 2 in column 32. -/
theorem fire_max_sheet_three :
    (∀ p : Nat, p < 32 → R7B.digitMod (3 ^ 3 * 48838) p ≠ 2) ∧ R7B.digitMod (3 ^ 3 * 48838) 32 = 2 :=
  ⟨by decide, by decide⟩

/-- KERNEL RECEIPT: the sheet-4 power `4 ^ (81 · 43747)` is quiet in its columns 0 .. 27 and carries
the digit 2 in column 28. -/
theorem fire_max_sheet_four :
    (∀ p : Nat, p < 28 → R7B.digitMod (3 ^ 4 * 43747) p ≠ 2) ∧ R7B.digitMod (3 ^ 4 * 43747) 28 = 2 :=
  ⟨by decide, by decide⟩

/-- The first fire of the sheet-1 maximiser, read on the power: position 32. -/
theorem first_fire_max_sheet_one :
    (∀ p : Nat, p < 32 → d p (4 ^ (3 ^ 1 * 53539)) ≠ 2) ∧ d 32 (4 ^ (3 ^ 1 * 53539)) = 2 :=
  digits_of_receipt (3 ^ 1 * 53539) 32 fire_max_sheet_one

/-- The first fire of the sheet-2 maximiser, read on the power: position 29. -/
theorem first_fire_max_sheet_two :
    (∀ p : Nat, p < 29 → d p (4 ^ (3 ^ 2 * 43207)) ≠ 2) ∧ d 29 (4 ^ (3 ^ 2 * 43207)) = 2 :=
  digits_of_receipt (3 ^ 2 * 43207) 29 fire_max_sheet_two

/-- The first fire of the sheet-3 maximiser, read on the power: position 32. -/
theorem first_fire_max_sheet_three :
    (∀ p : Nat, p < 32 → d p (4 ^ (3 ^ 3 * 48838)) ≠ 2) ∧ d 32 (4 ^ (3 ^ 3 * 48838)) = 2 :=
  digits_of_receipt (3 ^ 3 * 48838) 32 fire_max_sheet_three

/-- The first fire of the sheet-4 maximiser, read on the power: position 28. -/
theorem first_fire_max_sheet_four :
    (∀ p : Nat, p < 28 → d p (4 ^ (3 ^ 4 * 43747)) ≠ 2) ∧ d 28 (4 ^ (3 ^ 4 * 43747)) = 2 :=
  digits_of_receipt (3 ^ 4 * 43747) 28 fire_max_sheet_four

/-! ### Part 3 — the tower half below 3 ^ 12 through a closed kernel list -/

/-- THE BOUNDED SEARCH FOR THE SHEET OF A FAMILY EXPONENT.  `familySearch f K` is true when some
sheet `s` with `s < f` divides `K` into a core `K / 3 ^ s` that is 4 or 7 modulo 9.  Such a core is
one modulo 3, so it is three-free and `s` is the exact power of three in `K`: `K` is a tower
exponent `3 ^ s · u` of the family with a sheet `s ≥ 1`. -/
def familySearch : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, K => familySearch f K || decide (0 < f ∧ (K / 3 ^ f % 9 = 4 ∨ K / 3 ^ f % 9 = 7))

/-- The step of the search. -/
theorem familySearch_succ (f K : Nat) :
    familySearch (f + 1) K =
      (familySearch f K || decide (0 < f ∧ (K / 3 ^ f % 9 = 4 ∨ K / 3 ^ f % 9 = 7))) :=
  rfl

/-- A WITNESS INSIDE THE BOUND MAKES THE SEARCH TRUE.  If `s < f`, `s ≥ 1` and `K / 3 ^ s` is 4 or 7
modulo 9, then `familySearch f K` is true. -/
theorem familySearch_of_witness : ∀ (f s K : Nat), s < f → 0 < s →
    (K / 3 ^ s % 9 = 4 ∨ K / 3 ^ s % 9 = 7) → familySearch f K = true
  | 0, s, K, hs, _, _ => absurd hs (by omega)
  | f + 1, s, K, hs, h0, h => by
      rw [familySearch_succ]
      rcases Nat.lt_or_ge s f with hlt | hge
      · rw [familySearch_of_witness f s K hlt h0 h]
        rfl
      · have hs' : s = f := by omega
        subst hs'
        cases hf : familySearch f K with
        | true => rw [hf]; rfl
        | false =>
            rw [hf]
            exact decide_eq_true_iff.mpr (⟨h0, h⟩ : 0 < f ∧ (K / 3 ^ f % 9 = 4 ∨ K / 3 ^ f % 9 = 7))

/-- THE CLOSED LIST: the 2046 tower exponents below 3 ^ 12 (a sheet `s ≥ 1`, a core 4 or 7 modulo
9) whose powers are quiet through column 12 — the tower exponents among the members of the level-12
table `R11B.levelUp 12`, in ascending order (exact arithmetic,
`../scripts/r20c_research.py`, section 3). -/
def familyQuietTwelve : List Nat :=
  [
  93, 432, 567, 630, 822, 939, 1227, 1668, 2376, 3438, 3681, 3843, 4017, 4332, 4341, 4692,
  4698, 4968, 5103, 5211, 5346, 6447, 6519, 6573, 6597, 6624, 6681, 7083, 7176, 7353, 7398, 7410,
  7788, 8013, 8229, 8325, 8460, 8580, 9597, 9840, 9975, 10416, 10704, 10947, 11124, 11322, 11376, 11457,
  11502, 12225, 12429, 12729, 13080, 13215, 13359, 13737, 13944, 14223, 14295, 14688, 14769, 14967, 15174, 15276,
  15309, 15345, 15750, 15924, 16038, 16158, 16482, 17328, 17454, 17463, 17508, 17820, 18192, 18333, 18543, 19290,
  19326, 19677, 19695, 19746, 19803, 20532, 20649, 20784, 20844, 21135, 21384, 21702, 22464, 22905, 23043, 23571,
  23715, 23943, 24444, 24489, 24753, 25821, 26109, 26238, 26280, 26811, 26874, 27417, 27534, 27540, 28755, 29061,
  29997, 30099, 30252, 30387, 30612, 30681, 31347, 31557, 31653, 31908, 32265, 32400, 33192, 33237, 33492, 33597,
  33627, 34569, 34704, 35310, 35607, 36153, 36351, 36444, 36813, 36948, 37011, 37146, 37191, 37368, 37503, 37701,
  38016, 38151, 39078, 39378, 39402, 39486, 39753, 39888, 40107, 40188, 40332, 40467, 40656, 40818, 41994, 42519,
  42618, 42654, 42804, 42849, 42912, 43209, 43455, 43707, 43977, 44181, 44436, 45639, 45792, 45921, 45927, 45939,
  46047, 46614, 46623, 46668, 46866, 46974, 47178, 47379, 47709, 47979, 48114, 48150, 48303, 49149, 49179, 49680,
  49944, 50313, 51240, 51660, 51795, 51957, 52374, 53280, 53325, 53415, 53460, 53535, 53589, 53784, 54189, 54387,
  55269, 55305, 55767, 55836, 55902, 56496, 56520, 56577, 56925, 57429, 57558, 57897, 57909, 58644, 58914, 59043,
  59286, 59481, 59616, 59679, 60141, 60339, 60615, 62802, 63066, 63309, 63381, 63516, 63660, 64152, 64395, 64782,
  65070, 65496, 66132, 66297, 66351, 66402, 66459, 66537, 66702, 66771, 66900, 67278, 67374, 67392, 67455, 67509,
  67629, 67764, 68862, 68889, 68958, 69024, 69453, 69498, 69591, 69618, 70077, 70173, 70416, 70425, 70506, 70578,
  70713, 72408, 72786, 72858, 73143, 73218, 73344, 73422, 74676, 74682, 74799, 74988, 75150, 75285, 75609, 75654,
  75810, 76260, 76503, 76539, 76608, 76734, 76863, 78039, 78201, 78309, 78597, 78732, 79473, 79581, 80379, 80433,
  80514, 81108, 81648, 81711, 81846, 81885, 81984, 82020, 82413, 82485, 82713, 82749, 82821, 84465, 85062, 85179,
  85989, 86130, 86220, 86232, 86265, 86340, 86385, 86466, 86589, 86961, 87516, 88110, 88302, 88572, 88641, 88707,
  88974, 89136, 89148, 89310, 89436, 89661, 89730, 89760, 90234, 90261, 90702, 90957, 91449, 91497, 91740, 92091,
  92286, 92469, 92676, 93150, 93420, 93699, 93906, 94041, 94656, 95133, 95268, 95709, 95886, 95997, 96186, 96348,
  96546, 97200, 97518, 97722, 98184, 98427, 98478, 98535, 98652, 98847, 99045, 99237, 99264, 99507, 99516, 99576,
  100062, 100197, 101196, 101217, 101424, 101637, 101853, 102258, 102303, 102396, 102747, 102756, 102882, 103113, 103176, 103221,
  103383, 103485, 103518, 103626, 103836, 104553, 104970, 104976, 104988, 105039, 105096, 105543, 105825, 105948, 106149, 106227,
  106428, 106740, 106995, 107130, 107487, 108957, 109182, 109344, 109470, 109539, 109737, 109872, 110289, 110709, 110844, 110997,
  111006, 111180, 112464, 112503, 112710, 113184, 113238, 113760, 114165, 114453, 115392, 115680, 115797, 115905, 116478, 116850,
  116958, 117201, 117732, 117867, 118134, 118485, 118620, 118920, 119664, 119799, 120900, 120972, 121107, 121644, 122130, 122439,
  122709, 122913, 123066, 124293, 124371, 124428, 124671, 124695, 124779, 125289, 125400, 125820, 125949, 125955, 126111, 126504,
  126711, 126846, 127164, 127587, 127668, 127812, 127881, 127947, 128298, 128514, 128802, 128865, 129153, 129270, 129762, 130068,
  130323, 130935, 131607, 131652, 131916, 132042, 132186, 132267, 132285, 132867, 132984, 133443, 134001, 134022, 134094, 134148,
  134766, 135714, 135783, 135918, 136116, 136431, 136533, 136641, 137358, 137376, 137493, 137781, 137793, 137901, 138348, 138522,
  138720, 138846, 138882, 140409, 140934, 141069, 141264, 141813, 142851, 143127, 143202, 143802, 143976, 144057, 144207, 144336,
  144342, 144864, 144972, 145038, 145134, 145434, 145569, 145593, 145632, 146241, 146565, 146718, 148095, 148359, 148809, 148953,
  149157, 149283, 149655, 150075, 150372, 150789, 150861, 150996, 151290, 151695, 151740, 151830, 152199, 152469, 152604, 152667,
  152802, 153057, 153777, 153831, 153939, 154251, 154341, 154449, 154935, 155163, 155595, 155799, 155844, 156312, 157071, 157098,
  157176, 157557, 157701, 157896, 158094, 158205, 158529, 158556, 158625, 158691, 159030, 159132, 159483, 160092, 160245, 160338,
  160380, 160443, 160578, 160617, 160686, 160752, 160824, 160947, 161445, 161931, 162075, 162156, 162567, 163740, 163983, 164640,
  164721, 164766, 165186, 165789, 165807, 165870, 166179, 166401, 166530, 166842, 166953, 167061, 167178, 167313, 167664, 167706,
  167913, 168006, 168042, 168462, 168588, 168831, 168921, 170046, 170181, 170193, 170229, 170301, 170472, 171282, 171423, 171558,
  171633, 171651, 171837, 173097, 173214, 173403, 173565, 173700, 173946, 174069, 174441, 174954, 175023, 175932, 175995, 176250,
  176616, 176724, 176790, 176916, 177012, 177240, 177384, 177534, 177669, 178086, 178239, 178374, 178815, 178848, 179523, 179949,
  180156, 180585, 180693, 180828, 180900, 180990, 181614, 181839, 181845, 181962, 182358, 182880, 183420, 183477, 183666, 183771,
  184323, 184545, 184635, 184800, 184935, 185004, 185862, 186717, 186744, 187056, 187551, 187596, 187689, 187914, 188094, 188175,
  188202, 188469, 188514, 188649, 188676, 189117, 189576, 189876, 190227, 190362, 190701, 191235, 191370, 191520, 191835, 192114,
  192321, 192423, 192456, 192780, 193050, 193185, 193248, 193305, 193383, 193629, 193752, 194475, 194610, 194637, 194655, 194763,
  194961, 195339, 195582, 196137, 196299, 196437, 196473, 196824, 196893, 197796, 197991, 198282, 198477, 198612, 198849, 199206,
  199611, 200052, 200190, 200511, 200718, 200811, 201090, 201591, 201636, 202251, 202851, 202968, 203025, 203160, 203391, 203427,
  203958, 204228, 204363, 204642, 205902, 206400, 207399, 208002, 208494, 209124, 209412, 209421, 209595, 210639, 210879, 211653,
  211797, 212004, 212139, 212457, 212826, 212880, 213390, 213591, 213807, 213960, 214158, 214212, 214293, 214338, 214446, 214515,
  214650, 214893, 215163, 215616, 216147, 216282, 216549, 216576, 216900, 217035, 217479, 217578, 217803, 217965, 218079, 219315,
  219387, 219429, 219492, 219522, 219627, 219765, 220059, 220401, 220602, 221274, 221319, 221328, 221481, 221934, 222651, 222786,
  222789, 222939, 223641, 223761, 224013, 224121, 224235, 224919, 225126, 225261, 225297, 225579, 225585, 226002, 226227, 226296,
  226326, 226362, 226713, 226755, 226827, 227280, 227460, 227568, 229350, 230331, 230427, 230601, 230700, 230736, 230931, 231282,
  231534, 231858, 232416, 232914, 232983, 233049, 233643, 233667, 233724, 233895, 234705, 234948, 235773, 235791, 235830, 236190,
  236196, 236232, 236289, 236628, 236763, 236826, 237135, 237423, 237486, 237864, 239070, 240213, 240228, 240456, 240528, 240888,
  240894, 241299, 241407, 241542, 242217, 242391, 242643, 242715, 242820, 243279, 243372, 243387, 243444, 243549, 243606, 243984,
  244425, 244521, 244539, 244656, 244776, 244809, 244944, 245262, 245685, 245793, 245910, 245979, 246009, 246036, 246045, 246171,
  246396, 246765, 247320, 247368, 247518, 247572, 247653, 247698, 248925, 249033, 249276, 249411, 249555, 249705, 249933, 250005,
  250014, 250290, 250383, 250491, 250884, 251082, 251472, 251823, 251946, 252135, 252192, 252234, 252246, 252354, 252678, 252756,
  252864, 252957, 253407, 253650, 253755, 254214, 255474, 255486, 255522, 255591, 255744, 256446, 256728, 256818, 256944, 257040,
  257580, 257898, 258507, 258660, 258795, 258858, 258993, 259101, 259131, 259239, 259362, 259632, 259896, 259968, 261225, 261612,
  262155, 262326, 262476, 262962, 263232, 263367, 263379, 263487, 263613, 263667, 263736, 264108, 264339, 264816, 265257, 265719,
  265788, 265854, 266121, 266283, 266295, 266583, 266808, 266877, 267255, 267408, 267849, 268104, 268461, 268596, 268959, 269094,
  269238, 269433, 269616, 269823, 269838, 271155, 271803, 272037, 272280, 272415, 273144, 273207, 273333, 273342, 273387, 273699,
  274212, 274347, 274410, 274869, 275169, 275574, 275655, 275682, 275949, 276084, 276384, 276411, 276528, 276663, 276789, 277014,
  277209, 277230, 277344, 277581, 278922, 279000, 279108, 279405, 279894, 279903, 280254, 280260, 280377, 280632, 280773, 281835,
  281988, 282081, 282117, 282123, 282135, 282186, 282243, 282738, 282972, 283095, 283296, 283374, 283575, 284142, 284940, 285159,
  285876, 286011, 286491, 286509, 286560, 286884, 286929, 287436, 287856, 287991, 288153, 288279, 288291, 289476, 289611, 289785,
  289857, 289935, 290385, 290583, 291195, 291465, 291600, 291663, 291798, 292032, 292044, 292167, 292692, 292827, 293625, 293754,
  294030, 294105, 294714, 294888, 295239, 296067, 296535, 296811, 297621, 298683, 298926, 299088, 299505, 299586, 299856, 300213,
  301266, 301818, 301842, 301926, 302493, 302547, 302643, 302967, 303096, 303258, 303588, 303651, 305058, 305661, 305814, 305949,
  306192, 306909, 307470, 307674, 309054, 309189, 309339, 309414, 309468, 310014, 310212, 310419, 310554, 310590, 310872, 311169,
  311184, 311805, 312006, 312456, 312573, 312708, 312753, 312804, 312930, 313065, 313437, 313578, 313788, 314505, 314793, 314922,
  314928, 314940, 314991, 315048, 315669, 315894, 316029, 316380, 317844, 317907, 318042, 318081, 318180, 318216, 318681, 318816,
  318945, 318960, 319017, 319188, 319689, 319734, 319998, 320661, 321066, 321354, 321375, 321483, 322056, 322119, 322185, 322416,
  322428, 322536, 322581, 322779, 323157, 323712, 324000, 324768, 324837, 324903, 325170, 325242, 325332, 325497, 325506, 325956,
  326430, 326457, 326592, 326802, 327936, 328287, 328437, 328665, 328737, 328842, 329346, 329616, 329814, 329949, 330555, 331329,
  331398, 331464, 331596, 331689, 332058, 332082, 332382, 332613, 332742, 332946, 333918, 334323, 334647, 334848, 335043, 335241,
  335352, 335460, 335703, 335772, 335901, 336258, 336393, 337239, 337392, 337764, 337833, 337863, 337899, 338094, 338592, 338700,
  338943, 339078, 339222, 339309, 339714, 339822, 341235, 341859, 341868, 341913, 342021, 342111, 342144, 342219, 342345, 342936,
  342954, 343191, 343224, 343326, 343359, 343395, 343548, 344394, 344424, 345153, 345189, 345540, 345735, 345933, 346068, 347193,
  347376, 347619, 348570, 348705, 348780, 348906, 349029, 350361, 350550, 350649, 351012, 351147, 351588, 351765, 351822, 351876,
  352101, 352170, 353142, 353397, 353889, 354063, 354159, 354531, 354681, 354726, 354816, 354861, 354924, 355116, 355386, 355995,
  357096, 357303, 357840, 358047, 358311, 358626, 358635, 358761, 359109, 359262, 359397, 359640, 360027, 360567, 360624, 360741,
  360867, 360891, 360975, 361377, 361647, 361704, 361782, 361947, 362151, 362307, 362523, 362619, 362754, 362874, 363009, 363864,
  364134, 364203, 364269, 364698, 364710, 364743, 364836, 364998, 365061, 365322, 365349, 365418, 365661, 365670, 365751, 365823,
  366264, 366519, 367653, 367848, 368031, 368238, 368382, 368589, 368667, 369063, 369639, 369927, 370044, 370197, 370218, 370395,
  370530, 370899, 371748, 371784, 371910, 372108, 372114, 372627, 372729, 372837, 373284, 373446, 373989, 374097, 374826, 375078,
  375624, 375678, 375759, 376353, 377658, 377958, 378009, 379047, 379398, 379998, 380172, 380307, 380403, 380532, 380538, 381168,
  381375, 381510, 381711, 381789, 381828, 381834, 383355, 383547, 384291, 384393, 384681, 384906, 384975, 385149, 385851, 385947,
  386202, 386271, 386568, 386694, 386742, 387486, 387531, 387891, 387921, 388026, 388800, 388863, 388944, 388998, 389151, 389286,
  389901, 389973, 390027, 390447, 390537, 390645, 390954, 391242, 391359, 391593, 391995, 392040, 392445, 392763, 393294, 393372,
  393429, 393672, 393723, 393780, 394401, 394482, 394725, 394761, 395226, 396288, 396462, 396534, 396576, 396639, 396669, 396774,
  396813, 396948, 397098, 397143, 397503, 397548, 398001, 398271, 398421, 398466, 398628, 398730, 399081, 399798, 399936, 400215,
  400221, 400233, 400341, 400788, 400917, 400962, 401382, 401472, 401673, 402003, 402066, 402597, 402726, 402732, 403149, 403374,
  403509, 403860, 403902, 404238, 404427, 404715, 405534, 405954, 406089, 406251, 406497, 406668, 407478, 407619, 407709, 407748,
  407754, 407829, 407847, 408429, 408483, 409005, 409599, 411042, 411219, 411723, 412095, 412191, 412203, 412920, 412977, 413208,
  413343, 413379, 413436, 413580, 414282, 414435, 414570, 414909, 415011, 416217, 417096, 417375, 417810, 417954, 418035, 418041,
  418554, 419076, 419538, 419862, 419967, 420519, 420534, 420645, 420831, 420996, 421065, 421131, 421194, 421749, 421956, 422058,
  422091, 422409, 422832, 422940, 423057, 423126, 423192, 423252, 423543, 423747, 423792, 423885, 424371, 424515, 424665, 424710,
  424845, 424872, 425007, 426072, 426180, 426423, 426558, 426852, 427161, 427512, 427530, 427716, 428031, 428229, 428619, 428976,
  429339, 429381, 429393, 429444, 429501, 429579, 429825, 429948, 430011, 430833, 431028, 431157, 431361, 432333, 432495, 432603,
  432621, 432633, 432669, 432738, 433026, 433593, 433767, 433965, 434091, 434187, 434673, 434808, 435045, 435402, 435654, 435807,
  436179, 436248, 436314, 436386, 436509, 436707, 437007, 438372, 439302, 439356, 439623, 440109, 440283, 440379, 440424, 440559,
  440679, 440814, 441486, 441810, 441963, 442596, 443604, 444054, 444402, 444528, 445608, 445791, 446034, 446106, 446241, 446985,
  447444, 447714, 447993, 448200, 448302, 448335, 449184, 450003, 450180, 450354, 450489, 450534, 450642, 450840, 450846, 451359,
  451557, 451812, 452316, 452478, 452772, 452802, 452946, 453096, 453141, 453231, 453339, 453675, 453801, 453870, 453936, 454161,
  454377, 454728, 455490, 455511, 455718, 455931, 456069, 456255, 456597, 456690, 457176, 457401, 457470, 457515, 457524, 457677,
  457812, 458130, 458847, 458982, 459135, 459228, 459837, 459885, 461034, 461424, 461781, 462087, 462306, 463023, 463158, 463251,
  463476, 463656, 463707, 463764, 463833, 464076, 464166, 465291, 465426, 465438, 465474, 466623, 466797, 466932, 467082, 467478,
  467730, 468054, 468342, 468459, 468612, 468810, 468945, 469179, 469191, 469314, 469686, 469839, 470091, 470199, 470901, 471144,
  471177, 471495, 471861, 472026, 472035, 472161, 472386, 472428, 472779, 472914, 473682, 474093, 474768, 475194, 475266, 475401,
  475830, 475938, 476073, 476235, 476424, 476652, 477207, 478413, 478587, 478665, 478722, 479583, 479640, 479790, 480249, 480735,
  481005, 481140, 481458, 481881, 481962, 482106, 482175, 482205, 482241, 482592, 482961, 483159, 483339, 483447, 483564, 484362,
  484821, 485229, 485901, 485946, 486201, 486210, 486480, 486486, 486579, 486615, 487278, 487359, 487566, 487701, 488019, 488295,
  488331, 488388, 488442, 488952, 489060, 489153, 489603, 489720, 489855, 489900, 489951, 490008, 490410, 490584, 490827, 491670,
  491787, 491940, 492069, 492138, 492642, 493014, 493041, 493140, 493527, 494703, 494991, 495054, 495189, 495327, 495558, 495828,
  495963, 496092, 496164, 496335, 496836, 496881, 497421, 497496, 497808, 498096, 498213, 498270, 498351, 498522, 498636, 499158,
  499203, 499428, 499563, 499575, 499683, 499863, 499887, 500304, 500535, 501012, 501147, 501915, 501984, 502050, 502317, 502479,
  502644, 503247, 503451, 503604, 503739, 504369, 504666, 505155, 505290, 505434, 505812, 505884, 506034, 506124, 506898, 507351,
  507702, 508071, 508125, 508233, 508476, 508611, 508635, 508836, 509205, 509457, 509529, 509760, 510138, 510606, 511065, 511365,
  511392, 511794, 511851, 512607, 512823, 512985, 513048, 513324, 513405, 513426, 513540, 513777, 514632, 514674, 514737, 514872,
  515010, 515118, 515847, 516090, 516450, 516456, 516969, 518034, 518277, 518382, 518934, 519006, 519168, 519258, 519291, 519366,
  519480, 519492, 520164, 520338, 520371, 520506, 520542, 520824, 521136, 521247, 521355, 521472, 521541, 521571, 521607, 521958,
  522000, 522207, 522687, 522756, 523080, 523125, 524475, 524487, 524595, 525576, 525945, 526053, 526131, 526176, 527391, 527796,
  527859, 527994, 528159, 528240, 528294, 528363, 528912, 528969, 529023, 530226, 530910, 531018, 531036, 531084
  ]

/-- KERNEL RECEIPT: the tower exponents among the 4096 members of the level-12 table of the lane
are exactly the entries of the closed list (the kernel evaluates the bounded search on the table). -/
theorem familyQuietTwelve_filter :
    (R11B.levelUp 12).filter (fun K => familySearch 12 K) = familyQuietTwelve := by
  decide

/-- KERNEL RECEIPT: every entry of the closed list owns its digit 2 below column 33 (the modular
test `R7B.quietMod 33` fails; the largest kill column among the entries is 32). -/
theorem familyQuietTwelve_fire :
    familyQuietTwelve.all (fun K => decide (R7B.quietMod 33 K = false)) = true := by
  decide

/-- **THE TOWER HALF BELOW 3 ^ 12.**  Every tower exponent `3 ^ s · u < 3 ^ 12` of a sheet `s ≥ 1`
with a three-free core congruent to 4 or 7 modulo 9 owns a ternary digit 2: this is `R19B.TowerHalf`
on the range `3 ^ s · u < 3 ^ 12`.  A tower exponent outside the level-12 table is killed at a column
at most 12 (`R11B.fire_row_twelve`); a tower exponent inside the table is an entry of the closed list
`familyQuietTwelve` and owns its digit 2 below column 33. -/
theorem tower_half_below_three_pow_twelve : ∀ s u : Nat, 1 ≤ s → 3 ^ s * u < 3 ^ 12 →
    ¬ 3 ∣ u → (u % 9 = 4 ∨ u % 9 = 7) → ∃ p : Nat, d p (4 ^ (3 ^ s * u)) = 2 := by
  intro s u hs hK _ hfam
  have hu : 4 ≤ u := by
    rcases hfam with h | h <;> omega
  by_cases hmem : 3 ^ s * u ∈ R11B.levelUp 12
  · have hs12 : s < 12 := by
      by_contra h
      have hle : 3 ^ 12 ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 3 ^ s * 4 ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu
      omega
    have hcore : 3 ^ s * u / 3 ^ s = u := Nat.div_eq_of_eq_mul_right (three_pow_pos s) rfl
    have hsearch : familySearch 12 (3 ^ s * u) = true :=
      familySearch_of_witness 12 s (3 ^ s * u) hs12 hs (by rw [hcore]; exact hfam)
    have hin : 3 ^ s * u ∈ familyQuietTwelve := by
      rw [← familyQuietTwelve_filter, List.mem_filter]
      exact ⟨hmem, hsearch⟩
    have hall := (List.all_eq_true.mp familyQuietTwelve_fire) (3 ^ s * u) hin
    have hb : R7B.quietMod 33 (3 ^ s * u) = false := of_decide_eq_true hall
    obtain ⟨p, _, hd⟩ := exists_digit_of_quietMod_false hb
    exact ⟨p, hd⟩
  · obtain ⟨p, _, _, _, hp⟩ := R11B.fire_row_twelve (3 ^ s * u) hK hmem
    exact ⟨p, hp⟩

/-! ### Part 4 — the kill bound for the tower family -/

/-- KERNEL RECEIPT: the exponent 432 = 3 ^ 3 · 16 has 6 ternary digits; its power is quiet in the
columns 0 .. 13 and carries the digit 2 in column 14.  It is the maximiser of `c − 3 · D` among
the tower exponents of sheet 3 (exact arithmetic, section 4 of the research note). -/
theorem record_432 : (∀ p, p < 14 → R7B.digitMod 432 p ≠ 2) ∧ R7B.digitMod 432 14 = 2 ∧
    R4A.D 432 = 6 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 432 is 14. -/
theorem kill_432 : R4A.killColumn 432 = some 14 :=
  R7C.killColumn_of_digitMod 432 14 record_432.1 record_432.2.1 (by decide)

/-- KERNEL RECEIPT: the kill columns and the digit counts of the four maximisers of `c − 3 · D` in
the tower family (one per sheet): K = 12 (sheet 1), 36 (sheet 2), 432 (sheet 3) and 567 (sheet 4). -/
theorem kill_columns_family_maximisers :
    R4A.killColumn 12 = some 10 ∧ R4A.D 12 = 3 ∧
    R4A.killColumn 36 = some 11 ∧ R4A.D 36 = 4 ∧
    R4A.killColumn 432 = some 14 ∧ R4A.D 432 = 6 ∧
    R4A.killColumn 567 = some 21 ∧ R4A.D 567 = 6 :=
  ⟨R7C.kill_12, R7C.record_12.2.2, R7C.kill_36, R7C.record_36.2.2, kill_432, record_432.2.2,
    R7C.kill_567, R7C.record_567.2.2⟩

/-- THE KILL BOUND AT THE MAXIMISERS OF THE FAMILY: for each of the four maximisers the kill column
of `4 ^ K` lies below `3 · D K + 3` (the gaps `c − 3 · D` are 1, − 1, − 4 and 3; the last one attains
the bound). -/
theorem kill_bound_family_maximisers :
    (∃ p, p ≤ 3 * R4A.D 12 + 3 ∧ d p (4 ^ 12) = 2) ∧
    (∃ p, p ≤ 3 * R4A.D 36 + 3 ∧ d p (4 ^ 36) = 2) ∧
    (∃ p, p ≤ 3 * R4A.D 432 + 3 ∧ d p (4 ^ 432) = 2) ∧
    (∃ p, p ≤ 3 * R4A.D 567 + 3 ∧ d p (4 ^ 567) = 2) := by
  refine ⟨R7C.kill_bound5_501 12 (by decide) (by decide), R7C.kill_bound5_501 36 (by decide) (by decide),
    R7C.kill_bound5_501 432 (by decide) (by decide), ?_⟩
  obtain ⟨_, hd, hD⟩ := R4A.kill_bound_tight_567
  exact ⟨21, by rw [hD]; decide, hd⟩

/-! ### Audit: axioms of the main theorems -/

#print axioms exists_digit_of_quietMod_false
#print axioms digits_of_receipt
#print axioms dodge_sheet_iff
#print axioms no_window_dodge_of_sheet
#print axioms dust_deepest_one
#print axioms dust_deepest_two
#print axioms dust_deepest_three
#print axioms head_deepest_one
#print axioms head_deepest_two
#print axioms head_deepest_three
#print axioms fire_deepest_one
#print axioms fire_deepest_two
#print axioms fire_deepest_three
#print axioms first_fire_deepest_one
#print axioms first_fire_deepest_two
#print axioms first_fire_deepest_three
#print axioms no_window_dodge_deepest_one
#print axioms no_window_dodge_deepest_two
#print axioms dodge_sheets_deepest_three
#print axioms no_window_dodge_deepest_three
#print axioms dust_max_sheet_one
#print axioms dust_max_sheet_two
#print axioms dust_max_sheet_three
#print axioms dust_max_sheet_four
#print axioms fire_max_sheet_one
#print axioms fire_max_sheet_two
#print axioms fire_max_sheet_three
#print axioms fire_max_sheet_four
#print axioms first_fire_max_sheet_one
#print axioms first_fire_max_sheet_two
#print axioms first_fire_max_sheet_three
#print axioms first_fire_max_sheet_four
#print axioms familySearch_of_witness
#print axioms familyQuietTwelve_filter
#print axioms familyQuietTwelve_fire
#print axioms tower_half_below_three_pow_twelve
#print axioms record_432
#print axioms kill_432
#print axioms kill_columns_family_maximisers
#print axioms kill_bound_family_maximisers

end R20C
