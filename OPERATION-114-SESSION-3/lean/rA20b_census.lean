import spine
import quiet_tree
import r1d_statement
import r4a_kill
import r4b_phi
import r4d_element
import r7b_modpow
import r8c_omegatail
import rA16c_socket
import rA17b_rowlattice
import rA17d_dust
import rA19a_quietarith

/-
rA20b_census.lean — SELECTOR ROUND r20b — THE SURVIVOR TREE BY FAMILIES: A CENSUS LAW COMBINING
FIVE MODULES (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1d_statement`, `r4a_kill`, `r4b_phi`,
`r4d_element`, `r7b_modpow`, `r8c_omegatail`, `rA16c_socket`, `rA17b_rowlattice`, `rA17d_dust`,
`rA19a_quietarith`, all earlier lane modules).  No placeholders, no new axioms, no kernel-bypass
tactics, no `exponentiation.threshold` option.  Kernel evaluation (`decide`) only on closed
constants: the digit receipts `d 2 (4 ^ 6) = 2`, `d 2 (4 ^ 7) = 2`, `d 3 (4 ^ 3) = 2`, the
nodup receipt of the sixteen classes of level 5, the three half-census receipts (81, 27 and 9
classes, read through the modular arithmetic of the lane `R7B.quietMod`), the two tower receipts
(`R17D.towerSurvB`), and the two-digit counterexamples of the refuted forms.

Digit convention of the lane: `d p x = x / 3 ^ p % 3`; `quietN n r` : no digit 2 in the columns
0..n-1 of `4 ^ r`; level n of the survivor tree: the classes `c < 3 ^ n` with `quietN (n + 1) c`
(`2 ^ n` of them, `quiet_classes_count` = `R16C.surv_census`).  The hard family of `R17B` is
`hard c := c % 9 = 1 ∨ c % 9 = 4`; the sheet-one family is the multiples of 3 (`c = 3 ^ 1 * u`).

Contents.
  Part 0 — the digits 0, 1, 2 of `4 ^ c` by the class of `c` modulo 9 (`d1_of_mod3_two`,
    `d2_of_mod9_six`, `d2_of_mod9_seven`), and THE SPLIT (`survivor_split`): every survivor of a
    level n ≥ 2 is hard or a multiple of 3.
  Part 1 — THE HALF CENSUS (`half_census`, `hard_half_census`, `half_census_all`,
    `hard_census_all`, `halves_partition`): the two families have `2 ^ (n - 1)` classes each at
    every level n ≥ 2; for n ≥ 5 this is derived from the total census `R16C.surv_census` and
    the row lattice count `R17B.length_rowSurv` through the split, for n = 2, 3, 4 by kernel
    receipts.  (The row lists `R17B.rowSurv n` are shown duplicate-free, `rowSurv_nodup`.)
  Part 2 — THE SHEET-ONE DESCRIPTION (`sheet_one_iff`, `sheetB`, `sheet_one_census`,
    `sheet_two_children`): the class `3 * u` survives level n exactly when the sheet-one cut
    word `omegaCutWord 1 u` (the digits of `64 ^ u` from column 2 on, read through `e 1`) has
    no digit 2 in its columns 0..n-2; the sheet-one half has `2 ^ (n - 1)` classes
    (`sheet_one_census`, and `sheetTest_census` in the window form of the dust tests).
  Part 3 — the dictionary with the tower of `R17D` (`sheetTest`, `sheetTest_dust`,
    `tower_sheet_one_window`) and the refuted identification with `TowerSurv` outside the
    dictionary window.
  Part 4 — THE TWO-FAMILY FORM OF THE GATE (`gate_two_families`, `row_half_of_gate`,
    `sheet_one_half_of_gate`, `gate_of_two_families`) and the exact bounds.
  Part 5 — THE CENSUS AS A STATEMENT ABOUT QUIET NUMBERS (`quiet_below_count_two_pow`,
    `hard_phi_iff`, `three_phi_iff`, `hard_phi_bval`, `three_phi_bval`): the `2 ^ n` quiet
    numbers below `3 ^ n` split into `2 ^ (n - 1)` with residue 1 and `2 ^ (n - 1)` with
    residue 0 modulo 3, and under the binary-string parametrisation `R4B.phi` / `R4B.bval` the
    hard half is the set of strings whose first digit is true.

Refuted forms (exact arithmetic: `../scripts/r20b_check.py`; smallest counterexamples).
  * "the classes 3 and 6 modulo 9 die at digit 0": digit 0 of every power of 4 is 1; the classes
    2, 5, 8 modulo 9 die at digit 1, the classes 6, 7 die at digit 2 (the class 5 has digit 2 in
    columns 1 and 2), the classes 0, 1, 3, 4 survive the first three digits (the class 3 dies at
    digit 3).
  * "the sheet-one half of level n is 3 times the survivor set of level n - 1": false at
    n = 4, u = 1 (`refuted_scaled_level`: 1 survives level 3 and `4 ^ 3` has digit 2 in
    column 3); among the 8 survivors u of level 3 exactly 6 lift (all four multiples of 3 and
    the two hard classes 4, 13).
  * "for u ≡ 1 (mod 3), 3 * u survives level n iff u is a tower survivor at level n - 1":
    true for n ≤ 3 (`tower_sheet_one_window`), false at (n, u) = (4, 7) and (4, 13)
    (`refuted_tower_sheet_one`, `refuted_tower_sheet_one'`).
  * "the digits of `64 ^ u` from column 2 on are the digits of `e 1 * u = 7 * u`": true for the
    columns 0, 1 of the cut word (`R18C.diagonal_window_law`), false at column 2: the smallest
    counterexample is (n, u) = (5, 13): `4 ^ 39` has digit 2 in column 5 while `7 * 13 = 91`
    has no digit 2 below column 4.
  * the two-family gate without the bounds: `∀ u, ∃ p, d p (4 ^ (3 * u)) = 2` is false at u = 0
    (`refuted_sheet_family_zero`); `∀ c, hard c → ∃ p, d p (4 ^ c) = 2` is false at c = 1
    (`refuted_row_family_one`).  The exact bounds are `5 ≤ c` and `1 ≤ u`.
-/

set_option maxHeartbeats 4000000
set_option autoImplicit false

namespace R20B

/-! ### Boolean helpers (the lane's core states `Bool.and_eq_true` as an equality of propositions) -/

/-- A conjunction of Booleans that is true has both factors true. -/
theorem and_true_mp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rw [← Bool.and_eq_true]
  exact h

/-- Two Booleans that are true have a true conjunction. -/
theorem and_true_mpr {a b : Bool} (h : a = true ∧ b = true) : (a && b) = true := by
  rw [Bool.and_eq_true]
  exact h

/-- A Boolean that is not true is false. -/
theorem eq_false_of_ne_true {a : Bool} (h : ¬ a = true) : a = false := by
  cases ha : a with
  | true => exact absurd ha h
  | false => rfl

/-- `a ^ n = a ^ (n - 1) * a` for n ≥ 1, without rewriting the exponent `n - 1 + 1`. -/
theorem pow_succ_sub_one (a n : Nat) (hn : 1 ≤ n) : a ^ n = a ^ (n - 1) * a := by
  have h := Nat.pow_add a (n - 1) 1
  rw [Nat.pow_one] at h
  exact (congrArg (fun k => a ^ k) (show n = n - 1 + 1 from by omega)).trans h

/-! ### Part 0 — the digits 0, 1, 2 of a power of 4 and the split of the survivors -/

/-- The residue of `4 ^ c` modulo 9 is 7 for every class `c ≡ 2 (mod 3)`. -/
theorem pow4_mod9_of_mod3_two (c : Nat) (h : c % 3 = 2) : 4 ^ c % 9 = 7 := by
  have hc : c = 3 * (c / 3) + 2 := by omega
  rw [hc]
  exact R1D.four_pow_3m2_mod9 (c / 3)

/-- A class `c ≡ 2 (mod 3)` (the residues 2, 5, 8 modulo 9) dies at digit 1. -/
theorem d1_of_mod3_two (c : Nat) (h : c % 3 = 2) : d 1 (4 ^ c) = 2 :=
  R1D.d1_of_mod9 (pow4_mod9_of_mod3_two c h)

/-- A class `c ≡ 6 (mod 9)` dies at digit 2 (the first three digits of `4 ^ 6 = 4096` are 1, 0, 2). -/
theorem d2_of_mod9_six (c : Nat) (h : c % 9 = 6) : d 2 (4 ^ c) = 2 := by
  rw [R4A.digits_below_mod' 2 c 2 (by decide), show (3 : Nat) ^ 2 = 9 from rfl, h]
  decide

/-- A class `c ≡ 7 (mod 9)` dies at digit 2 (the first three digits of `4 ^ 7 = 16384` are 1, 1, 2). -/
theorem d2_of_mod9_seven (c : Nat) (h : c % 9 = 7) : d 2 (4 ^ c) = 2 := by
  rw [R4A.digits_below_mod' 2 c 2 (by decide), show (3 : Nat) ^ 2 = 9 from rfl, h]
  decide

/-- The residue of `4 ^ c` modulo 9 is 1 for every multiple of 3. -/
theorem pow4_mod9_of_three_dvd (c : Nat) (h : 3 ∣ c) : 4 ^ c % 9 = 1 := by
  have hm : c % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  obtain ⟨q, rfl⟩ : ∃ q, c = 3 * q := ⟨c / 3, by omega⟩
  rw [Nat.pow_mul]
  exact R1D.pow64_mod9 q

/-- Digit 1 of the power of a multiple of 3 is 0. -/
theorem d1_of_three_dvd (c : Nat) (h : 3 ∣ c) : d 1 (4 ^ c) = 0 := by
  have hm := pow4_mod9_of_three_dvd c h
  unfold d
  rw [Nat.pow_one]
  omega

/-- Digit 1 of the power of a class `c ≡ 1 (mod 3)` is 1. -/
theorem d1_of_mod3_one (c : Nat) (h : c % 3 = 1) : d 1 (4 ^ c) = 1 := by
  have hc : c = 3 * (c / 3) + 1 := by omega
  have hp : 4 ^ (3 * (c / 3) + 1) = 64 ^ (c / 3) * 4 := by
    rw [Nat.pow_add, Nat.pow_mul]
  have hm := R1D.pow64_mod9 (c / 3)
  have hm4 : 64 ^ (c / 3) * 4 % 9 = 4 := by
    rw [Nat.mul_mod, hm]
  rw [hc, hp]
  unfold d
  rw [Nat.pow_one]
  omega

/-- Digit 1 of a power of 4 is 0, 1 or 2. -/
theorem d1_cases (c : Nat) : d 1 (4 ^ c) = 0 ∨ d 1 (4 ^ c) = 1 ∨ d 1 (4 ^ c) = 2 := by
  rcases (show c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 by omega) with h | h | h
  · exact Or.inl (d1_of_three_dvd c (Nat.dvd_iff_mod_eq_zero.mpr h))
  · exact Or.inr (Or.inl (d1_of_mod3_one c h))
  · exact Or.inr (Or.inr (d1_of_mod3_two c h))

/-- THE DIGIT ANALYSIS. A class whose power has no digit 2 in the columns 0, 1, 2 is hard or a
multiple of 3: the classes 2, 5, 8 modulo 9 die at digit 1, the classes 6, 7 die at digit 2. -/
theorem hard_or_three_of_digits (c : Nat) (h1 : d 1 (4 ^ c) ≠ 2) (h2 : d 2 (4 ^ c) ≠ 2) :
    R17B.hard c ∨ 3 ∣ c := by
  have hm3 : c % 3 ≠ 2 := fun h => h1 (d1_of_mod3_two c h)
  have hm9a : c % 9 ≠ 6 := fun h => h2 (d2_of_mod9_six c h)
  have hm9b : c % 9 ≠ 7 := fun h => h2 (d2_of_mod9_seven c h)
  have hr : c % 9 = 0 ∨ c % 9 = 1 ∨ c % 9 = 3 ∨ c % 9 = 4 := by
    have hlt9 : c % 9 < 9 := Nat.mod_lt _ (by decide)
    have hlt3 : c % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  rcases hr with h | h | h | h
  · exact Or.inr (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  · exact show R17B.hard c ∨ 3 ∣ c from Or.inl (show c % 9 = 1 ∨ c % 9 = 4 from Or.inl h)
  · exact Or.inr (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  · exact show R17B.hard c ∨ 3 ∣ c from Or.inl (show c % 9 = 1 ∨ c % 9 = 4 from Or.inr h)

/-- THE SPLIT OF THE SURVIVORS INTO TWO FAMILIES. For every level n ≥ 2 and every class c below
3 ^ n: the survivors of level n are exactly the hard survivors together with the multiples of 3
that survive; equivalently, every survivor is hard or a multiple of 3. -/
theorem survivor_split (n : Nat) (hn : 2 ≤ n) (c : Nat) (_hc : c < 3 ^ n) :
    ((R17B.hard c ∧ quietN (n + 1) c) ∨ (3 ∣ c ∧ quietN (n + 1) c)) ↔ quietN (n + 1) c := by
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro h
    rcases hard_or_three_of_digits c (h 1 (by omega)) (h 2 (by omega)) with hhard | hdvd
    · exact Or.inl ⟨hhard, h⟩
    · exact Or.inr ⟨hdvd, h⟩

/-! ### Part 1 — the half census -/

/-- Lengths of two disjoint filters: if no member of l satisfies both p and q, and r is the
disjunction of p and q on l, the filters of l by p and by q have together as many members as the
filter by r. -/
theorem length_filter_disj {α : Type} (p q r : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, r a = (p a || q a)) → (∀ a ∈ l, ¬ (p a = true ∧ q a = true)) →
      (l.filter p).length + (l.filter q).length = (l.filter r).length := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons a l ih =>
    intro hr hd
    have hd' : ∀ b ∈ l, ¬ (p b = true ∧ q b = true) := fun b hb => hd b (List.mem_cons_of_mem a hb)
    rw [List.filter_cons, List.filter_cons, List.filter_cons, hr a List.mem_cons_self]
    by_cases hp : p a = true
    · have hq : ¬ q a = true := fun hq => hd a List.mem_cons_self ⟨hp, hq⟩
      have hor : (p a || q a) = true := by rw [hp, Bool.true_or]
      rw [if_pos hp, if_neg hq, if_pos hor, List.length_cons, List.length_cons]
      have hih := ih (fun b hb => hr b (List.mem_cons_of_mem a hb)) hd'
      omega
    · have hp' : p a = false := eq_false_of_ne_true hp
      by_cases hq : q a = true
      · have hor : (p a || q a) = true := by rw [hq, Bool.or_true]
        rw [if_neg hp, if_pos hq, if_pos hor, List.length_cons, List.length_cons]
        have hih := ih (fun b hb => hr b (List.mem_cons_of_mem a hb)) hd'
        omega
      · have hq' : q a = false := eq_false_of_ne_true hq
        have hor : ¬ (p a || q a) = true := by rw [hp', hq']; decide
        rw [if_neg hp, if_neg hq, if_neg hor]
        exact ih (fun b hb => hr b (List.mem_cons_of_mem a hb)) hd'

open Classical in
/-- The total census in the digit test of the lane: `R16C.surv_census` (through `R16C.survL_iff`
and `surv_mem`) says that exactly `2 ^ L` classes below `3 ^ L` pass the digit test `quietB (L + 1)`. -/
theorem surv_census_quietB (L : Nat) :
    ((List.range (3 ^ L)).filter (fun r => quietB (L + 1) r)).length = 2 ^ L := by
  have hcongr : (List.range (3 ^ L)).filter (fun r => decide (R16C.SurvL L r)) =
      (List.range (3 ^ L)).filter (fun r => quietB (L + 1) r) := by
    apply List.filter_congr
    intro r hr
    have hlt : r < 3 ^ L := List.mem_range.mp hr
    by_cases hs : R16C.SurvL L r
    · rw [decide_eq_true hs]
      exact ((quietB_iff (L + 1) r).mpr (((surv_mem L r).mp ((R16C.survL_iff L r).mp hs)).2)).symm
    · rw [decide_eq_false hs]
      have hb : ¬ quietB (L + 1) r = true := fun h =>
        hs ((R16C.survL_iff L r).mpr ((surv_mem L r).mpr ⟨hlt, (quietB_iff (L + 1) r).mp h⟩))
      exact (eq_false_of_ne_true hb).symm
  exact (congrArg List.length hcongr).symm.trans (R16C.surv_census L)

/-- The lift step of the row lattice is duplicate-free. -/
theorem liftStep_nodup (n r : Nat) : (R17B.liftStep n r).Nodup := by
  unfold R17B.liftStep
  apply nodup_map_of_inj
  · exact nodup_filter _ _ List.nodup_range
  · intro t _ t' _ h
    exact Nat.eq_of_mul_eq_mul_right (three_pow_pos n) (by dsimp [lift] at h; omega)

/-- The exact survivor lists of the row lattice are duplicate-free at every level. -/
theorem rowSurvN_nodup : ∀ m, (R17B.rowSurvN m).Nodup := by
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    have hsucc : R17B.rowSurvN (m + 1) = (R17B.rowSurvN m).flatMap (R17B.liftStep (m + 5)) := rfl
    rw [hsucc]
    refine nodup_flatMap _ _ ih (fun a _ => liftStep_nodup (m + 5) a) ?_
    intro a ha b hb hab x hx y hy
    obtain ⟨t, ht, rfl, -⟩ := (R17B.mem_liftStep (m + 5) a x).mp hx
    obtain ⟨t', ht', hy', -⟩ := (R17B.mem_liftStep (m + 5) b y).mp hy
    obtain ⟨ha_lt, -, -⟩ := (R17B.mem_rowSurvN m a).mp ha
    obtain ⟨hb_lt, -, -⟩ := (R17B.mem_rowSurvN m b).mp hb
    intro hxy
    obtain ⟨rfl, rfl⟩ := lift_inj (m + 5) a t b t' ha_lt hb_lt (hxy.trans hy')
    exact hab rfl

/-- The exact survivor list of level n (n ≥ 5) is duplicate-free. -/
theorem rowSurv_nodup (n : Nat) : (R17B.rowSurv n).Nodup := rowSurvN_nodup (n - 5)

/-- THE HARD HALF AT LEVELS n ≥ 5. The classes below `3 ^ n` that are hard and whose power is
quiet below column n + 1 are exactly the members of the row lattice `R17B.rowSurv n`, so there
are `2 ^ (n - 1)` of them (`R17B.length_rowSurv`). -/
theorem hard_half_census (n : Nat) (hn : 5 ≤ n) :
    ((List.range (3 ^ n)).filter (fun c => decide (R17B.hard c) && quietB (n + 1) c)).length
      = 2 ^ (n - 1) := by
  refine Eq.trans (length_eq_of_mem _ (R17B.rowSurv n) (nodup_filter _ _ List.nodup_range)
    (rowSurv_nodup n) ?_) (R17B.length_rowSurv n hn)
  intro c
  rw [List.mem_filter, List.mem_range, R17B.mem_rowSurv_full n hn c]
  constructor
  · intro h
    obtain ⟨hlt, hc⟩ := h
    obtain ⟨h1, h2⟩ := and_true_mp hc
    exact ⟨hlt, of_decide_eq_true h1, (quietB_iff (n + 1) c).mp h2⟩
  · intro h
    obtain ⟨hlt, hhard, hq⟩ := h
    exact ⟨hlt, and_true_mpr
      ⟨decide_eq_true hhard, (quietB_iff (n + 1) c).mpr hq⟩⟩

open Classical in
/-- THE PARTITION OF EVERY LEVEL n ≥ 2 INTO THE TWO FAMILIES. The hard survivors and the
multiples of 3 that survive are disjoint, and together they are all the survivors: their counts
add up to `2 ^ n`. -/
theorem halves_partition (n : Nat) (hn : 2 ≤ n) :
    ((List.range (3 ^ n)).filter (fun c => decide (R17B.hard c) && quietB (n + 1) c)).length +
      ((List.range (3 ^ n)).filter (fun c => decide (3 ∣ c) && quietB (n + 1) c)).length
      = 2 ^ n := by
  have hdisj : ∀ c ∈ List.range (3 ^ n),
      ¬ ((decide (R17B.hard c) && quietB (n + 1) c) = true ∧
        (decide (3 ∣ c) && quietB (n + 1) c) = true) := by
    intro c _ h
    obtain ⟨hh, hm⟩ := h
    have hhard : R17B.hard c := of_decide_eq_true (and_true_mp hh).1
    have hdvd : 3 ∣ c := of_decide_eq_true (and_true_mp hm).1
    have hm3 : c % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    rcases (show c % 9 = 1 ∨ c % 9 = 4 from hhard) with h | h
    · omega
    · omega
  have hlen := length_filter_disj (fun c => decide (R17B.hard c) && quietB (n + 1) c)
    (fun c => decide (3 ∣ c) && quietB (n + 1) c)
    (fun c => (decide (R17B.hard c) && quietB (n + 1) c) || (decide (3 ∣ c) && quietB (n + 1) c))
    (List.range (3 ^ n)) (fun _ _ => rfl) hdisj
  have hcongr : ((List.range (3 ^ n)).filter
      (fun c => (decide (R17B.hard c) && quietB (n + 1) c) || (decide (3 ∣ c) && quietB (n + 1) c))) =
      (List.range (3 ^ n)).filter (fun c => quietB (n + 1) c) := by
    apply List.filter_congr
    intro c hc
    have hlt : c < 3 ^ n := List.mem_range.mp hc
    by_cases hq : quietB (n + 1) c = true
    · have hqn : quietN (n + 1) c := (quietB_iff (n + 1) c).mp hq
      rcases (survivor_split n hn c hlt).mpr hqn with ⟨hhard, _⟩ | ⟨hdvd, _⟩
      · simp [decide_eq_true hhard, hq]
      · simp [decide_eq_true hdvd, hq]
    · simp [eq_false_of_ne_true hq]
  exact hlen.trans ((congrArg List.length hcongr).trans (surv_census_quietB n))

open Classical in
/-- THE HALF CENSUS AT LEVELS n ≥ 5, derived from the total census and the row lattice. Exactly
`2 ^ (n - 1)` multiples of 3 below `3 ^ n` have a power quiet below column n + 1. -/
theorem half_census (n : Nat) (hn : 5 ≤ n) :
    ((List.range (3 ^ n)).filter (fun c => decide (3 ∣ c) && quietB (n + 1) c)).length = 2 ^ (n - 1) := by
  have hpart := halves_partition n (by omega)
  rw [hard_half_census n hn] at hpart
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := pow_succ_sub_one 2 n (by omega)
  omega

/-- KERNEL RECEIPTS (the modular arithmetic of the lane): the multiples-of-3 half and the hard
half of the levels 2, 3, 4 have 2, 4 and 8 classes. -/
theorem half_census_receipts :
    ((List.range (3 ^ 2)).filter (fun c => decide (c % 3 = 0) && R7B.quietMod 3 c)).length
        = 2 ^ (2 - 1) ∧
    ((List.range (3 ^ 3)).filter (fun c => decide (c % 3 = 0) && R7B.quietMod 4 c)).length
        = 2 ^ (3 - 1) ∧
    ((List.range (3 ^ 4)).filter (fun c => decide (c % 3 = 0) && R7B.quietMod 5 c)).length
        = 2 ^ (4 - 1) ∧
    ((List.range (3 ^ 2)).filter (fun c => decide (R17B.hard c) && R7B.quietMod 3 c)).length
        = 2 ^ (2 - 1) ∧
    ((List.range (3 ^ 3)).filter (fun c => decide (R17B.hard c) && R7B.quietMod 4 c)).length
        = 2 ^ (3 - 1) ∧
    ((List.range (3 ^ 4)).filter (fun c => decide (R17B.hard c) && R7B.quietMod 5 c)).length
        = 2 ^ (4 - 1) := by
  decide

open Classical in
/-- The modular receipt of level 4, in the digit test of the lane. -/
theorem half_census_four : ((List.range (3 ^ 4)).filter (fun c => decide (3 ∣ c) && quietB 5 c)).length
    = 2 ^ (4 - 1) := by
  refine Eq.trans (congrArg List.length ?_) half_census_receipts.2.2.1
  apply List.filter_congr
  intro c _
  rw [R7B.quietMod_eq_quietB]
  by_cases hm : c % 3 = 0
  · rw [decide_eq_true hm, decide_eq_true (Nat.dvd_iff_mod_eq_zero.mpr hm)]
  · rw [decide_eq_false hm, decide_eq_false (fun h => hm (Nat.dvd_iff_mod_eq_zero.mp h))]

open Classical in
/-- The modular receipt of level 3, in the digit test of the lane. -/
theorem half_census_three : ((List.range (3 ^ 3)).filter (fun c => decide (3 ∣ c) && quietB 4 c)).length
    = 2 ^ (3 - 1) := by
  refine Eq.trans (congrArg List.length ?_) half_census_receipts.2.1
  apply List.filter_congr
  intro c _
  rw [R7B.quietMod_eq_quietB]
  by_cases hm : c % 3 = 0
  · rw [decide_eq_true hm, decide_eq_true (Nat.dvd_iff_mod_eq_zero.mpr hm)]
  · rw [decide_eq_false hm, decide_eq_false (fun h => hm (Nat.dvd_iff_mod_eq_zero.mp h))]

open Classical in
/-- The modular receipt of level 2, in the digit test of the lane. -/
theorem half_census_two : ((List.range (3 ^ 2)).filter (fun c => decide (3 ∣ c) && quietB 3 c)).length
    = 2 ^ (2 - 1) := by
  refine Eq.trans (congrArg List.length ?_) half_census_receipts.1
  apply List.filter_congr
  intro c _
  rw [R7B.quietMod_eq_quietB]
  by_cases hm : c % 3 = 0
  · rw [decide_eq_true hm, decide_eq_true (Nat.dvd_iff_mod_eq_zero.mpr hm)]
  · rw [decide_eq_false hm, decide_eq_false (fun h => hm (Nat.dvd_iff_mod_eq_zero.mp h))]

theorem hard_census_four : ((List.range (3 ^ 4)).filter (fun c => decide (R17B.hard c) && quietB 5 c)).length
    = 2 ^ (4 - 1) := by
  refine Eq.trans (congrArg List.length ?_) half_census_receipts.2.2.2.2.2
  apply List.filter_congr
  intro c _
  rw [R7B.quietMod_eq_quietB]

theorem hard_census_three : ((List.range (3 ^ 3)).filter (fun c => decide (R17B.hard c) && quietB 4 c)).length
    = 2 ^ (3 - 1) := by
  refine Eq.trans (congrArg List.length ?_) half_census_receipts.2.2.2.2.1
  apply List.filter_congr
  intro c _
  rw [R7B.quietMod_eq_quietB]

theorem hard_census_two : ((List.range (3 ^ 2)).filter (fun c => decide (R17B.hard c) && quietB 3 c)).length
    = 2 ^ (2 - 1) := by
  refine Eq.trans (congrArg List.length ?_) half_census_receipts.2.2.2.1
  apply List.filter_congr
  intro c _
  rw [R7B.quietMod_eq_quietB]

open Classical in
/-- THE HALF CENSUS AT EVERY LEVEL n ≥ 2 (the sheet-one half): exactly `2 ^ (n - 1)` multiples
of 3 below `3 ^ n` have a power quiet below column n + 1. -/
theorem half_census_all (n : Nat) (hn : 2 ≤ n) :
    ((List.range (3 ^ n)).filter (fun c => decide (3 ∣ c) && quietB (n + 1) c)).length = 2 ^ (n - 1) := by
  rcases Nat.lt_or_ge n 5 with h | h
  · rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl
    · exact half_census_two
    · exact half_census_three
    · exact half_census_four
  · exact half_census n h

/-- THE HARD CENSUS AT EVERY LEVEL n ≥ 2: exactly `2 ^ (n - 1)` hard classes below `3 ^ n` have a
power quiet below column n + 1 (the count `R17B.length_rowSurv` of the row lattice, extended to
the levels 2, 3, 4). -/
theorem hard_census_all (n : Nat) (hn : 2 ≤ n) :
    ((List.range (3 ^ n)).filter (fun c => decide (R17B.hard c) && quietB (n + 1) c)).length
      = 2 ^ (n - 1) := by
  rcases Nat.lt_or_ge n 5 with h | h
  · rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl
    · exact hard_census_two
    · exact hard_census_three
    · exact hard_census_four
  · exact hard_half_census n h

/-! ### Part 2 — the sheet-one description of the multiples of 3 -/

/-- The power of a multiple of 3 through the sheet-one cut word: `4 ^ (3 * u) = 1 + 9 * W` with
`W = omegaCutWord 1 u` (the digits of `W` are the digits of `64 ^ u` from column 2 on). -/
theorem pow4_three_mul (u : Nat) : 4 ^ (3 * u) = 1 + 3 ^ (1 + 1) * R8C.omegaCutWord 1 u := by
  have h := R8C.omega_cut_factor 1 u
  rw [Nat.pow_one] at h
  exact h

/-- THE SHEET-ONE IDENTITY. The class `3 * u` survives level n (no digit 2 in the columns 0..n
of `4 ^ (3 * u) = 64 ^ u`) exactly when the sheet-one cut word `omegaCutWord 1 u` has no digit 2
in its columns 0..n-2: the columns 0, 1 of the power are 1, 0, and from column 2 on the power
reads the cut word (`R8C.cut_digits`). -/
theorem sheet_one_iff (n u : Nat) :
    quietN (n + 1) (3 * u) ↔ ∀ i, i + 2 ≤ n → d i (R8C.omegaCutWord 1 u) ≠ 2 := by
  have hcut : ∀ i, d (1 + 1 + i) (4 ^ (3 * u)) = d i (R8C.omegaCutWord 1 u) := by
    intro i
    have h := R8C.cut_digits 1 u i
    rw [Nat.pow_one] at h
    exact h
  constructor
  · intro h i hi
    rw [← hcut i]
    exact h (1 + 1 + i) (by omega)
  · intro h q hq
    rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · rw [pow4_three_mul, digit_add_multiple 1 (R8C.omegaCutWord 1 u) 1 q (by omega)]
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
      · decide
      · decide
    · obtain ⟨i, rfl⟩ : ∃ i, q = 1 + 1 + i := ⟨q - 2, by omega⟩
      rw [hcut i]
      exact h i (by omega)

/-- The Boolean form of the sheet-one condition at level n: no digit 2 in the columns 0..n-2 of
the sheet-one cut word. -/
def sheetB (n u : Nat) : Bool := (List.range (n - 1)).all (fun i => d i (R8C.omegaCutWord 1 u) != 2)

theorem sheetB_iff (n u : Nat) :
    sheetB n u = true ↔ ∀ i, i + 2 ≤ n → d i (R8C.omegaCutWord 1 u) ≠ 2 := by
  unfold sheetB
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    exact bne_iff_ne.mp (h i (List.mem_range.mpr (by omega)))
  · intro h i hi
    have hi' : i < n - 1 := List.mem_range.mp hi
    exact bne_iff_ne.mpr (h i (by omega))

/-- A transport of lengths: if the members of a duplicate-free list `l₂` are exactly the images
`f a` of the members of a duplicate-free list `l`, and `f` is injective on `l`, the lengths agree. -/
theorem length_eq_of_map {α β : Type} (l : List α) (f : α → β) (l₂ : List β) (hl : l.Nodup)
    (h2 : l₂.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
    (h : ∀ y, y ∈ l₂ ↔ ∃ a, a ∈ l ∧ f a = y) : l₂.length = l.length := by
  refine Eq.trans (length_eq_of_mem l₂ (l.map f) h2 (nodup_map_of_inj f l hl hinj) ?_)
    (by rw [List.length_map] : (l.map f).length = l.length)
  intro y
  rw [List.mem_map]
  exact h y

open Classical in
/-- THE SHEET-ONE CENSUS. For every level n ≥ 2 exactly `2 ^ (n - 1)` classes u below
`3 ^ (n - 1)` have a sheet-one cut word without digit 2 in the columns 0..n-2: the sheet-one
half of level n is `3 * u` for these u. -/
theorem sheet_one_census (n : Nat) (hn : 2 ≤ n) :
    ((List.range (3 ^ (n - 1))).filter (fun u => sheetB n u)).length = 2 ^ (n - 1) := by
  have hpow : 3 ^ n = 3 ^ (n - 1) * 3 := pow_succ_sub_one 3 n (by omega)
  have hmem : ∀ c, c ∈ (List.range (3 ^ n)).filter (fun c => decide (3 ∣ c) && quietB (n + 1) c) ↔
      ∃ u, u ∈ (List.range (3 ^ (n - 1))).filter (fun u => sheetB n u) ∧ 3 * u = c := by
    intro c
    constructor
    · intro hcl
      obtain ⟨hlt, hc⟩ := List.mem_filter.mp hcl
      have hdvd : 3 ∣ c := of_decide_eq_true (and_true_mp hc).1
      have hmod : c % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
      obtain ⟨u, rfl⟩ : ∃ u, c = 3 * u := ⟨c / 3, by omega⟩
      have hlt' : 3 * u < 3 ^ n := List.mem_range.mp hlt
      refine ⟨u, ?_, rfl⟩
      rw [List.mem_filter, List.mem_range]
      have hq : quietN (n + 1) (3 * u) := (quietB_iff (n + 1) (3 * u)).mp (and_true_mp hc).2
      exact ⟨by omega, (sheetB_iff n u).mpr fun i hi => (sheet_one_iff n u).mp hq i hi⟩
    · rintro ⟨u, hu, rfl⟩
      rw [List.mem_filter, List.mem_range]
      obtain ⟨hult, hb⟩ := List.mem_filter.mp hu
      have hult' : u < 3 ^ (n - 1) := List.mem_range.mp hult
      refine ⟨by omega, and_true_mpr
        ⟨decide_eq_true (Nat.dvd_iff_mod_eq_zero.mpr (by omega)),
          (quietB_iff (n + 1) (3 * u)).mpr ((sheet_one_iff n u).mpr fun i hi => (sheetB_iff n u).mp hb i hi)⟩⟩
  exact (length_eq_of_map ((List.range (3 ^ (n - 1))).filter (fun u => sheetB n u)) (fun u => 3 * u)
    ((List.range (3 ^ n)).filter (fun c => decide (3 ∣ c) && quietB (n + 1) c))
    (nodup_filter _ _ List.nodup_range) (nodup_filter _ _ List.nodup_range)
    (fun a _ b _ h => by omega) hmem).symm.trans (half_census_all n hn)

/-- The sheet-one condition at level n for the lift `u + t * 3 ^ (n - 1)` of u is the condition
of level n + 1: `3 * (u + t * 3 ^ (n - 1)) = lift n (3 * u) t`. -/
theorem sheet_lift_eq (n u t : Nat) (hn : 1 ≤ n) : lift n (3 * u) t = 3 * (u + t * 3 ^ (n - 1)) := by
  have h : 3 ^ n = 3 ^ (n - 1) * 3 := pow_succ_sub_one 3 n hn
  unfold lift
  rw [h]
  nring

/-- THE TWO-CHILDREN LAW OF THE SHEET-ONE LATTICE. For every sheet-one class u at level n ≥ 1
exactly one of the three children `u`, `u + 3 ^ (n - 1)`, `u + 2 * 3 ^ (n - 1)` fails the
sheet-one condition at level n + 1. -/
theorem sheet_two_children (n u : Nat) (hn : 1 ≤ n) (hu : sheetB n u = true) :
    ∃ t, t < 3 ∧ ¬ sheetB (n + 1) (u + t * 3 ^ (n - 1)) = true ∧
      ∀ t', t' < 3 → ¬ sheetB (n + 1) (u + t' * 3 ^ (n - 1)) = true → t' = t := by
  have hq : quietN (n + 1) (3 * u) := (sheet_one_iff n u).mpr ((sheetB_iff n u).mp hu)
  obtain ⟨t, ht, hfail, huniq⟩ := R17B.two_children_unique n (3 * u) hq
  refine ⟨t, ht, ?_, ?_⟩
  · intro hs
    have hq' : quietN (n + 2) (3 * (u + t * 3 ^ (n - 1))) :=
      (sheet_one_iff (n + 1) (u + t * 3 ^ (n - 1))).mpr ((sheetB_iff (n + 1) _).mp hs)
    rw [← sheet_lift_eq n u t hn] at hq'
    exact hfail hq'
  · intro t' ht' hs
    refine huniq t' ht' ?_
    intro hq'
    apply hs
    have hs' : quietN (n + 2) (3 * (u + t' * 3 ^ (n - 1))) := by
      rw [← sheet_lift_eq n u t' hn]
      exact hq'
    exact (sheetB_iff (n + 1) _).mpr ((sheet_one_iff (n + 1) (u + t' * 3 ^ (n - 1))).mp hs')

/-! ### Part 3 — the sheet-one lattice and the tower of `R17D` -/

/-- The sheet-one test at level k in the window form of the dust tests of `R17D`: the window of
k + 1 columns of the sheet-one cut word lies below two thirds of its modulus (digit k is not 2). -/
def sheetTest (k u : Nat) : Prop := R8C.omegaCutWord 1 u % 3 ^ (k + 1) < 2 * 3 ^ k

theorem sheetTest_iff (k u : Nat) : sheetTest k u ↔ d k (R8C.omegaCutWord 1 u) ≠ 2 :=
  (R17D.window_ne_two_iff _ _).symm

open Classical in
/-- THE SHEET-ONE CENSUS IN THE WINDOW FORM OF THE DUST TESTS. For every level n ≥ 2 exactly
`2 ^ (n - 1)` classes u below `3 ^ (n - 1)` pass the sheet-one tests at the levels 0..n-2 (the
windows of the sheet-one cut word lie below two thirds of their moduli). -/
theorem sheetTest_census (n : Nat) (hn : 2 ≤ n) :
    ((List.range (3 ^ (n - 1))).filter (fun u => decide (∀ k, k + 2 ≤ n → sheetTest k u))).length
      = 2 ^ (n - 1) := by
  refine Eq.trans (congrArg List.length ?_) (sheet_one_census n hn)
  apply List.filter_congr
  intro u _
  by_cases hs : ∀ k, k + 2 ≤ n → sheetTest k u
  · rw [decide_eq_true hs]
    exact ((sheetB_iff n u).mpr fun i hi => (sheetTest_iff i u).mp (hs i hi)).symm
  · rw [decide_eq_false hs]
    have hb : ¬ sheetB n u = true := fun h =>
      hs (fun k hk => (sheetTest_iff k u).mpr ((sheetB_iff n u).mp h k hk))
    exact (eq_false_of_ne_true hb).symm

/-- THE DICTIONARY AT SHEET ONE. The sheet-one test at level k (k ≤ 1) is the dust test of
`R17D` at level k + 1: the dust tests at the levels 1 and 2 read the digits 0 and 1 of the
sheet-one cut word (`R17D.dust_level_iff_digit`). -/
theorem sheetTest_dust (k u : Nat) (hk : k = 0 ∨ k = 1) : sheetTest k u ↔ R17D.dustTest (k + 1) u := by
  have h := R17D.dust_level_iff_digit 1 (k + 1) u (by omega) (by omega)
  have hc := R8C.cut_digits 1 u k
  rw [Nat.pow_one] at hc
  have hcong : d (1 + (k + 1)) (4 ^ (3 * u)) = d k (R8C.omegaCutWord 1 u) := by
    rw [show 1 + (k + 1) = 1 + 1 + k from by omega]
    exact hc
  unfold R17D.dustTest
  rw [sheetTest_iff, h, Nat.pow_one, hcong]

/-- THE TOWER SURVIVORS ON SHEET ONE, INSIDE THE DICTIONARY WINDOW. For a level n ≤ 2 the tower
survivors `TowerSurv n u` of `R17D` are exactly the cores `u ≡ 1 (mod 3)` whose sheet-one cut
word has no digit 2 in the columns 0..n-1 (equivalently: for which `3 * u` survives level n + 1). -/
theorem tower_sheet_one_window (n u : Nat) (hn : n ≤ 2) :
    R17D.TowerSurv n u ↔ (u % 3 = 1 ∧ ∀ i, i + 2 ≤ n + 1 → d i (R8C.omegaCutWord 1 u) ≠ 2) := by
  rw [R17D.towerSurv_iff_sheet_digits 1 n u hn, Nat.pow_one]
  constructor
  · rintro ⟨h1, h⟩
    refine ⟨h1, ?_⟩
    exact (sheet_one_iff (n + 1) u).mp (fun q hq => h q (by omega))
  · rintro ⟨h1, h⟩
    exact ⟨h1, fun p hp => (sheet_one_iff (n + 1) u).mpr h p (by omega)⟩

/-- REFUTED FORM: "for u ≡ 1 (mod 3), `3 * u` survives level n iff u is a tower survivor at level
n - 1" beyond the window n ≤ 3.  Smallest counterexample of the direction "tower survivor but
dead": (n, u) = (4, 7): `TowerSurv 3 7` holds and column 4 of `4 ^ 21` is the digit 2. -/
theorem refuted_tower_sheet_one : R17D.TowerSurv 3 7 ∧ d 4 (4 ^ (3 * 7)) = 2 := by
  refine ⟨(R17D.towerSurvB_iff 3 7).mp (by decide), ?_⟩
  exact (R7B.digitMod_eq 21 4).symm.trans (by decide)

/-- REFUTED FORM (other direction): smallest counterexample of the direction "survivor but no
tower survivor": (n, u) = (4, 13): `3 * 13 = 39` survives level 4 and `TowerSurv 3 13` fails. -/
theorem refuted_tower_sheet_one' : quietN 5 (3 * 13) ∧ ¬ R17D.TowerSurv 3 13 := by
  refine ⟨(R7B.quietMod_iff 5 39).mp (by decide), ?_⟩
  intro h
  exact absurd ((R17D.towerSurvB_iff 3 13).mpr h) (by decide)

/-- REFUTED FORM: "the sheet-one half of level n is three times the survivor set of level n - 1".
Smallest counterexample: the class 1 survives level 3 and column 3 of `4 ^ 3` is the digit 2. -/
theorem refuted_scaled_level : quietN 4 1 ∧ d 3 (4 ^ (3 * 1)) = 2 := by
  refine ⟨(R7B.quietMod_iff 4 1).mp (by decide), ?_⟩
  decide

/-! ### Part 4 — the two-family form of the gate -/

/-- THE HARD HALF OF THE GATE: the gate kills every hard class from 5 on. -/
theorem row_half_of_gate (h : R1D.Gate) : ∀ c, 5 ≤ c → R17B.hard c → ∃ p, d p (4 ^ c) = 2 :=
  fun c hc _ => (R17D.gate_iff_exists_digit.mp h) c hc

/-- THE SHEET-ONE HALF OF THE GATE: the gate kills `3 * u` for every u ≥ 1 (the class u = 1,
that is K = 3, is killed at column 3 by a kernel receipt; the gate starts at K = 6). -/
theorem sheet_one_half_of_gate (h : R1D.Gate) : ∀ u, 1 ≤ u → ∃ p, d p (4 ^ (3 * u)) = 2 := by
  intro u hu
  by_cases hu1 : u = 1
  · subst hu1
    exact ⟨3, by decide⟩
  · exact (R17D.gate_iff_exists_digit.mp h) (3 * u) (by omega)

/-- THE GATE FROM THE TWO FAMILIES. If every hard class from 5 on and every positive multiple of
3 own a column with digit 2, then the gate holds: the other exponents from 5 on are the classes
2, 5, 8 modulo 9 (digit 1) and the classes 7 modulo 9 (digit 2). -/
theorem gate_of_two_families (h1 : ∀ c, 5 ≤ c → R17B.hard c → ∃ p, d p (4 ^ c) = 2)
    (h2 : ∀ u, 1 ≤ u → ∃ p, d p (4 ^ (3 * u)) = 2) : R1D.Gate := by
  rw [R17D.gate_iff_exists_digit]
  intro K hK
  rcases (show K % 3 = 0 ∨ K % 3 = 1 ∨ K % 3 = 2 by omega) with h | h | h
  · obtain ⟨u, rfl⟩ : ∃ u, K = 3 * u := ⟨K / 3, by omega⟩
    exact h2 u (by omega)
  · rcases (show K % 9 = 1 ∨ K % 9 = 4 ∨ K % 9 = 7 by omega) with h | h | h
    · exact h1 K hK (show R17B.hard K from Or.inl h)
    · exact h1 K hK (show R17B.hard K from Or.inr h)
    · exact ⟨2, d2_of_mod9_seven K h⟩
  · exact ⟨1, d1_of_mod3_two K h⟩

/-- THE TWO-FAMILY FORM OF THE GATE (exact bounds). The gate holds exactly when every hard class
from 5 on and every positive multiple of 3 own a column with digit 2. -/
theorem gate_two_families : R1D.Gate ↔ (∀ c, 5 ≤ c → R17B.hard c → ∃ p, d p (4 ^ c) = 2) ∧
    (∀ u, 1 ≤ u → ∃ p, d p (4 ^ (3 * u)) = 2) :=
  ⟨fun h => ⟨row_half_of_gate h, sheet_one_half_of_gate h⟩, fun ⟨h1, h2⟩ => gate_of_two_families h1 h2⟩

/-- The two-family form with the bound `2 ≤ u` of the sheet-one family (K = 3 * u ≥ 6). -/
theorem gate_two_families_two : R1D.Gate ↔ (∀ c, 5 ≤ c → R17B.hard c → ∃ p, d p (4 ^ c) = 2) ∧
    (∀ u, 2 ≤ u → ∃ p, d p (4 ^ (3 * u)) = 2) := by
  constructor
  · intro h
    exact ⟨row_half_of_gate h, fun u hu => sheet_one_half_of_gate h u (by omega)⟩
  · rintro ⟨h1, h2⟩
    refine gate_of_two_families h1 ?_
    intro u hu
    by_cases hu1 : u = 1
    · subst hu1
      exact ⟨3, by decide⟩
    · exact h2 u (by omega)

/-- REFUTED FORM: the sheet-one family without the bound `1 ≤ u` is false at u = 0 (`4 ^ 0 = 1`
has no digit 2). -/
theorem refuted_sheet_family_zero : ¬ (∀ u, ∃ p, d p (4 ^ (3 * u)) = 2) := by
  intro h
  obtain ⟨p, hp⟩ := h 0
  rw [Nat.mul_zero, Nat.pow_zero] at hp
  unfold d at hp
  have hle : 1 / 3 ^ p ≤ 1 := Nat.div_le_self _ _
  have hlt : 1 / 3 ^ p < 3 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hp
  omega

/-- REFUTED FORM: the hard family without the bound `5 ≤ c` is false at c = 1 (`4 ^ 1 = 4 = 11₃`
has no digit 2). -/
theorem refuted_row_family_one : ¬ (∀ c, R17B.hard c → ∃ p, d p (4 ^ c) = 2) := by
  intro h
  obtain ⟨p, hp⟩ := h 1 (show R17B.hard 1 from Or.inl rfl)
  exact (R4D.shadow_below_three_pow 1 (by decide)).mpr (Or.inr (Or.inl rfl)) p hp

/-! ### Part 5 — the census as a statement about quiet numbers -/

/-- Digit 0 of `3 * y + 1` is 1. -/
theorem d_zero_three_add_one (y : Nat) : d 0 (3 * y + 1) = 1 := by
  rw [R1D.d_zero]
  omega

/-- The digits of `3 * y + 1` from column 1 on are the digits of y. -/
theorem d_succ_three_add_one (y q : Nat) : d (q + 1) (3 * y + 1) = d q y := by
  rw [← R4B.digit_shift_down]
  congr 1
  omega

/-- Digit 0 of `3 * y` is 0. -/
theorem d_zero_three (y : Nat) : d 0 (3 * y) = 0 := by
  rw [R1D.d_zero]
  omega

/-- The digits of `3 * y` from column 1 on are the digits of y. -/
theorem d_succ_three (y q : Nat) : d (q + 1) (3 * y) = d q y := by
  rw [← R4B.digit_shift_down]
  congr 1
  omega

/-- `3 * y + 1` is quiet below column n exactly when y is quiet below column n - 1. -/
theorem quietBn_three_add_one (n y : Nat) (hn : 1 ≤ n) :
    R19A.quietBn n (3 * y + 1) = true ↔ R19A.quietBn (n - 1) y = true := by
  rw [R19A.quietBn_iff, R19A.quietBn_iff]
  constructor
  · intro h q hq
    rw [← d_succ_three_add_one]
    exact h (q + 1) (by omega)
  · intro h q hq
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [d_zero_three_add_one]
      decide
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [d_succ_three_add_one]
      exact h q' (by omega)

/-- `3 * y` is quiet below column n exactly when y is quiet below column n - 1. -/
theorem quietBn_three (n y : Nat) (hn : 1 ≤ n) :
    R19A.quietBn n (3 * y) = true ↔ R19A.quietBn (n - 1) y = true := by
  rw [R19A.quietBn_iff, R19A.quietBn_iff]
  constructor
  · intro h q hq
    rw [← d_succ_three]
    exact h (q + 1) (by omega)
  · intro h q hq
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [d_zero_three]
      decide
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [d_succ_three]
      exact h q' (by omega)

/-- THE CENSUS OF THE QUIET NUMBERS BELOW `3 ^ n` BY THE TWO FAMILIES. The `2 ^ n` quiet numbers
below `3 ^ n` (`R19A.quiet_below_count`) are the `3 * y + 1` and the `3 * y` with y quiet below
`3 ^ (n - 1)`: exactly `2 ^ (n - 1)` have residue 1 and exactly `2 ^ (n - 1)` have residue 0
modulo 3. -/
theorem quiet_below_count_two_pow (n : Nat) (hn : 2 ≤ n) :
    ((List.range (3 ^ n)).filter (fun x => R19A.quietBn n x && decide (x % 3 = 1))).length
        = 2 ^ (n - 1) ∧
    ((List.range (3 ^ n)).filter (fun x => R19A.quietBn n x && decide (x % 3 = 0))).length
        = 2 ^ (n - 1) := by
  have hpow : 3 ^ n = 3 ^ (n - 1) * 3 := pow_succ_sub_one 3 n (by omega)
  have hmem1 : ∀ x, x ∈ (List.range (3 ^ n)).filter (fun x => R19A.quietBn n x && decide (x % 3 = 1)) ↔
      ∃ y, y ∈ (List.range (3 ^ (n - 1))).filter (fun y => R19A.quietBn (n - 1) y) ∧ 3 * y + 1 = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨hlt, hxq⟩ := List.mem_filter.mp hx
      obtain ⟨hb, hr⟩ := and_true_mp hxq
      have h1 : x % 3 = 1 := of_decide_eq_true hr
      obtain ⟨y, rfl⟩ : ∃ y, x = 3 * y + 1 := ⟨x / 3, by omega⟩
      have hlt' : 3 * y + 1 < 3 ^ n := List.mem_range.mp hlt
      refine ⟨y, ?_, rfl⟩
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, (quietBn_three_add_one n y (by omega)).mp hb⟩
    · rintro ⟨y, hy, rfl⟩
      rw [List.mem_filter, List.mem_range]
      obtain ⟨hylt, hb⟩ := List.mem_filter.mp hy
      have hylt' : y < 3 ^ (n - 1) := List.mem_range.mp hylt
      exact ⟨by omega, and_true_mpr
        ⟨(quietBn_three_add_one n y (by omega)).mpr hb, decide_eq_true (by omega)⟩⟩
  have hmem0 : ∀ x, x ∈ (List.range (3 ^ n)).filter (fun x => R19A.quietBn n x && decide (x % 3 = 0)) ↔
      ∃ y, y ∈ (List.range (3 ^ (n - 1))).filter (fun y => R19A.quietBn (n - 1) y) ∧ 3 * y = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨hlt, hxq⟩ := List.mem_filter.mp hx
      obtain ⟨hb, hr⟩ := and_true_mp hxq
      have h1 : x % 3 = 0 := of_decide_eq_true hr
      obtain ⟨y, rfl⟩ : ∃ y, x = 3 * y := ⟨x / 3, by omega⟩
      have hlt' : 3 * y < 3 ^ n := List.mem_range.mp hlt
      refine ⟨y, ?_, rfl⟩
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, (quietBn_three n y (by omega)).mp hb⟩
    · rintro ⟨y, hy, rfl⟩
      rw [List.mem_filter, List.mem_range]
      obtain ⟨hylt, hb⟩ := List.mem_filter.mp hy
      have hylt' : y < 3 ^ (n - 1) := List.mem_range.mp hylt
      exact ⟨by omega, and_true_mpr
        ⟨(quietBn_three n y (by omega)).mpr hb, decide_eq_true (by omega)⟩⟩
  have hlen1 := length_eq_of_map ((List.range (3 ^ (n - 1))).filter (fun y => R19A.quietBn (n - 1) y))
    (fun y => 3 * y + 1) ((List.range (3 ^ n)).filter (fun x => R19A.quietBn n x && decide (x % 3 = 1)))
    (nodup_filter _ _ List.nodup_range) (nodup_filter _ _ List.nodup_range)
    (fun a _ b _ h => by omega) hmem1
  have hlen0 := length_eq_of_map ((List.range (3 ^ (n - 1))).filter (fun y => R19A.quietBn (n - 1) y))
    (fun y => 3 * y) ((List.range (3 ^ n)).filter (fun x => R19A.quietBn n x && decide (x % 3 = 0)))
    (nodup_filter _ _ List.nodup_range) (nodup_filter _ _ List.nodup_range)
    (fun a _ b _ h => by omega) hmem0
  rw [R19A.quiet_below_count (n - 1)] at hlen1 hlen0
  exact ⟨hlen1, hlen0⟩

/-- THE HARD HALF IN THE BINARY-STRING PARAMETRISATION. For a string s and a level n ≥ 2 the
class `phi n s` is hard exactly when the first digit of s is true (the digit of column 1 of
`4 ^ (phi n s)`). -/
theorem hard_phi_iff (n : Nat) (hn : 2 ≤ n) (s : List Bool) :
    R17B.hard (R4B.phi n s) ↔ s.getD 0 false = true := by
  have hd : d (0 + 1) (4 ^ R4B.phi n s) = R4B.bit (s.getD 0 false) := R4B.phi_digits n s 0 (by omega)
  have hd1 : d 1 (4 ^ R4B.phi n s) = R4B.bit (s.getD 0 false) := hd
  have hsurv : quietN (n + 1) (R4B.phi n s) := ((surv_mem n _).mp (R4B.phi_mem n s)).2
  constructor
  · intro hh
    have h1 : R4B.phi n s % 3 = 1 := by
      rcases (show R4B.phi n s % 9 = 1 ∨ R4B.phi n s % 9 = 4 from hh) with h | h
      · omega
      · omega
    have hval : R4B.bit (s.getD 0 false) = 1 := hd1.symm.trans (d1_of_mod3_one _ h1)
    exact R4B.bit_inj (show R4B.bit (s.getD 0 false) = R4B.bit true from hval.trans R4B.bit_true.symm)
  · intro hget
    rw [hget, R4B.bit_true] at hd1
    have hm3 : R4B.phi n s % 3 = 1 := by
      rcases (show R4B.phi n s % 3 = 0 ∨ R4B.phi n s % 3 = 1 ∨ R4B.phi n s % 3 = 2 by omega) with h | h | h
      · exact absurd (d1_of_three_dvd _ (Nat.dvd_iff_mod_eq_zero.mpr h)) (by rw [hd1]; decide)
      · exact h
      · exact absurd (d1_of_mod3_two _ h) (by rw [hd1]; decide)
    rcases (show R4B.phi n s % 9 = 1 ∨ R4B.phi n s % 9 = 4 ∨ R4B.phi n s % 9 = 7 by omega) with h | h | h
    · exact show R17B.hard (R4B.phi n s) from Or.inl h
    · exact show R17B.hard (R4B.phi n s) from Or.inr h
    · exact absurd (hsurv 2 (by omega)) (by rw [d2_of_mod9_seven _ h]; simp)

/-- THE SHEET-ONE HALF IN THE BINARY-STRING PARAMETRISATION. For a string s and a level n ≥ 1
the class `phi n s` is a multiple of 3 exactly when the first digit of s is false. -/
theorem three_phi_iff (n : Nat) (hn : 1 ≤ n) (s : List Bool) :
    3 ∣ R4B.phi n s ↔ s.getD 0 false = false := by
  have hd : d (0 + 1) (4 ^ R4B.phi n s) = R4B.bit (s.getD 0 false) := R4B.phi_digits n s 0 (by omega)
  have hd1 : d 1 (4 ^ R4B.phi n s) = R4B.bit (s.getD 0 false) := hd
  constructor
  · intro h
    have hval : R4B.bit (s.getD 0 false) = 0 := hd1.symm.trans (d1_of_three_dvd _ h)
    exact R4B.bit_inj (show R4B.bit (s.getD 0 false) = R4B.bit false from hval.trans R4B.bit_false.symm)
  · intro hget
    rw [hget, R4B.bit_false] at hd1
    rcases (show R4B.phi n s % 3 = 0 ∨ R4B.phi n s % 3 = 1 ∨ R4B.phi n s % 3 = 2 by omega) with h | h | h
    · exact Nat.dvd_iff_mod_eq_zero.mpr h
    · exact absurd (d1_of_mod3_one _ h) (by rw [hd1]; decide)
    · exact absurd (d1_of_mod3_two _ h) (by rw [hd1]; decide)

/-- The value of a nonempty string has the first digit of the string as residue modulo 3. -/
theorem bval_mod_three (s : List Bool) (hs : 0 < s.length) : R4B.bval s % 3 = R4B.bit (s.getD 0 false) := by
  have h := R19A.bval_digit s 0
  rw [if_pos hs, R1D.d_zero] at h
  exact h

/-- THE TWO FAMILIES ON THE QUIET NUMBERS OF THE STRINGS. For a string s of length n ≥ 2 the
class `phi n s` is hard exactly when the quiet number `bval s` (`R19A.quiet_bval`) has residue
1 modulo 3. -/
theorem hard_phi_bval (n : Nat) (hn : 2 ≤ n) (s : List Bool) (hs : s.length = n) :
    R17B.hard (R4B.phi n s) ↔ R4B.bval s % 3 = 1 := by
  rw [hard_phi_iff n hn s, bval_mod_three s (by omega)]
  constructor
  · intro h
    rw [h, R4B.bit_true]
  · intro h
    exact R4B.bit_inj (show R4B.bit (s.getD 0 false) = R4B.bit true from h.trans R4B.bit_true.symm)

/-- For a string s of length n ≥ 1 the class `phi n s` is a multiple of 3 exactly when the
quiet number `bval s` has residue 0 modulo 3. -/
theorem three_phi_bval (n : Nat) (hn : 1 ≤ n) (s : List Bool) (hs : s.length = n) :
    3 ∣ R4B.phi n s ↔ R4B.bval s % 3 = 0 := by
  rw [three_phi_iff n hn s, bval_mod_three s (by omega)]
  constructor
  · intro h
    rw [h, R4B.bit_false]
  · intro h
    exact R4B.bit_inj (show R4B.bit (s.getD 0 false) = R4B.bit false from h.trans R4B.bit_false.symm)

/-! ### Audit: axioms of the main theorems -/

#print axioms and_true_mp
#print axioms and_true_mpr
#print axioms eq_false_of_ne_true
#print axioms pow_succ_sub_one
#print axioms survivor_split
#print axioms length_filter_disj
#print axioms surv_census_quietB
#print axioms rowSurvN_nodup
#print axioms rowSurv_nodup
#print axioms hard_half_census
#print axioms halves_partition
#print axioms half_census
#print axioms half_census_receipts
#print axioms half_census_two
#print axioms half_census_three
#print axioms half_census_four
#print axioms hard_census_two
#print axioms hard_census_three
#print axioms hard_census_four
#print axioms half_census_all
#print axioms hard_census_all
#print axioms sheet_one_iff
#print axioms sheetB_iff
#print axioms length_eq_of_map
#print axioms sheet_one_census
#print axioms sheet_lift_eq
#print axioms sheet_two_children
#print axioms sheetTest_iff
#print axioms sheetTest_census
#print axioms sheetTest_dust
#print axioms tower_sheet_one_window
#print axioms refuted_tower_sheet_one
#print axioms refuted_tower_sheet_one'
#print axioms refuted_scaled_level
#print axioms row_half_of_gate
#print axioms sheet_one_half_of_gate
#print axioms gate_of_two_families
#print axioms gate_two_families
#print axioms gate_two_families_two
#print axioms refuted_sheet_family_zero
#print axioms refuted_row_family_one
#print axioms quiet_below_count_two_pow
#print axioms hard_phi_iff
#print axioms three_phi_iff
#print axioms hard_phi_bval
#print axioms three_phi_bval

end R20B
