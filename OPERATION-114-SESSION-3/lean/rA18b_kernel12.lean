/-
rA18b_kernel12.lean — SELECTOR ROUND r18b — THE KERNEL BASE RAISED FROM 3 ^ 7 TO 3 ^ 12 AND 3 ^ 13:
THE QUIET EXPONENTS, THE GATE, THE SHADOWS, THE CANTORIAN POWERS, THE KILL BOUND AND THE KILL
COLUMN BELOW THE NEW BASES, AND THE ADJACENT PAIRS OF THE CLASSES BELOW 3 ^ 13 (Operation 114,
session 3).

Lean 4.33.0-rc2 core only (imports the lane modules `spine`, `quiet_tree`, `r1c_tree_gate`,
`r1d_statement`, `r3a_descent`, `r4a_kill`, `r4c2_modpow`, `r4d_element`, `r7b_modpow`,
`r7c_records`, `rA11b_tables`, `rA14b_climbfamily`, `rA15d_adjacent`, all of them earlier lane
modules).  No placeholders, no new axioms, no kernel-bypass tactics and no
`exponentiation.threshold` option: the kernel never forms a power 4 ^ K; every receipt reads the
digits of 4 ^ K through the modular mirror `R4C2.digitMod` of the lane (the only powers the kernel
forms are the moduli 3 ^ (p + 1) with p below 43).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.  `R1D.quiet x` : no
ternary digit of x equals 2 (the gate's predicate; `R1C.quiet`, `R4D.quiet` and `R4D.Shadow` are
the same predicate).  Kill column: `R4A.killColumn K = some c`, the least column c of 4 ^ K
carrying the digit 2 (`none` when 4 ^ K is quiet).  Digit count: `R4A.D K`.  Level L + 1 of the
quiet tree: `surv (L + 1)`, the classes r < 3 ^ L whose power 4 ^ r has no digit 2 in the columns
0..L; its ascending table is `R11B.levelUp L` for L = 12 and 13 (`R11B.mem_twelve`,
`R11B.mem_thirteen`).

THE METHOD.  The kernel base of the lane was 3 ^ 7 (`R4D.shadow_below_three_pow`: the shadows
below 2187 are exactly 0, 1, 4; `R4A.kill_bound_501`: the kill bound below 501).  This module
raises it to the tables of levels 12 and 13.  For a level L with the cap 3 · L + 3 (the bound
column of the candidate kill bound `R7C.KillBound5` at that level) the kernel evaluates
  * the kill table `kills<Level>`: for every class r below 3 ^ L the first column at or after
    L + 1 at which 4 ^ r carries the digit 2, searched through column 3 · L + 3 by `R15D.killFrom`
    (`kills_<level>`), with the kernel receipts that the entries at the cap are the paid classes
    only (`kills_<level>_cap`), that every other entry lies at a column at most 3 · D + 3 of its
    class (`kills_<level>_bound`, D the fuelled digit count `R4A.Dfuel L`, which is `R4A.D` below
    3 ^ L), at a column at most the maximum of the level (`kills_<level>_max`), and that the
    maximiser is unique (`kills_<level>_maximiser`);
  * at level 12 also the modular filter `R4C2.quietMod 40` of the classes below 3 ^ 12, which
    keeps the paid classes 0, 1 and 4 only (`quiet_twelve_mod`; the quiet set of level 12 is proved
    from this filter and, as a consistency receipt, from the kill table: `quiet_below_three_pow_
    twelve_table`); at the deeper levels the kill table alone certifies the quiet set, at a fraction
    of the kernel work of the filter;
  * for level 13 the adjacent pairs of the classes below 3 ^ L (`pairs_below_<level>`), the kill
    columns of both members of every pair (`pair_kills_below_<level>`) and the dying column of
    every pair other than the paid pair (`pairs_below_<level>_die`); for level 12 the pairs are
    the receipt of rA15d_adjacent.lean (`R15D.pairsThirteen`).
The theorems are then proved once, for every level, from these receipts (Parts 1–4): the quiet
exponents below 3 ^ L are exactly 0, 1 and 4 (`quiet_below_three_pow_<level>`), the gate holds
below 3 ^ L (`gate_below_three_pow_<level>`), the shadows and the Cantorian powers below 3 ^ L
are exactly 0, 1 and 4, the monolith's statement holds for the powers 2 ^ n with n / 2 < 3 ^ L
(`erdos_receipt_<level>`), the kill bound 3 · D(K) + 3 holds for 5 ≤ K < 3 ^ L
(`kill_bound5_below_three_pow_<level>`), the kill column below 3 ^ L is at most the maximum of
the level (`kill_column_max_<level>`) with a unique maximiser (`maximiser_<level>_unique`), and no
two consecutive quiet powers sit below 3 ^ L (`no_adjacent_below_three_pow_<level>`).

Exact-arithmetic cross-check: `../scripts/r18b_check.py` (python3 -I; the tables of this file are
regenerated entry by entry and every theorem is tested on all exponents below the reached bound;
`--gen` prints the literals).

Research facts (exact arithmetic, `../scripts/r18b_check.py`): below 3 ^ 12 (531441) the 4096
classes quiet through column 12 have their first digit 2 at a column at most 36 (the maximiser
K = 124984, the only one; 3 · D + 3 = 36 is attained), and only 0, 1, 4 are quiet through column
39.  Below 3 ^ 13 (1594323) the 8192 classes quiet through column 13 have their first digit 2 at
a column at most 36 (the same maximiser).  The candidate kill bound has no violation below 3 ^ 13
and its equality cases there are K = 567 (21) and K = 124984 (36).  The adjacent pairs of the
classes below 3 ^ 12 number 233 = fib 13 (rA15d); those below 3 ^ 13 number 377 = fib 14, and
the deepest pair K = 128802 has both members quiet through column 22.

Refuted forms (exact arithmetic, `../scripts/r18b_check.py`; smallest counterexamples):
  * "the kill bound can be sharpened to 3 · D(K) + 2 below 3 ^ L": false at K = 567 (kill column
    21 = 3 · 6 + 3) for every level (`kill_bound_3D2_below_three_pow_<level>_refuted`).
-/

import spine
import quiet_tree
import r1c_tree_gate
import r1d_statement
import r3a_descent
import r4a_kill
import r4c2_modpow
import r4d_element
import r7b_modpow
import r7c_records
import rA11b_tables
import rA14b_climbfamily
import rA15d_adjacent

-- The kernel receipts of this file evaluate one modular search per class of the levels 12 and 13
-- (exponents below 3 ^ 13, moduli below 3 ^ 44) and walk lists of up to 8192 entries; the heartbeat
-- budget and the recursion depth of the elaborator are raised for them (the kernel has no such
-- limits).  No `exponentiation.threshold` is set anywhere in this file.
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace R18B


/-! ### 1. Tools: the kill search from a start column, the class list of a level -/

/-- The quietness of R1C (r1c_tree_gate.lean) is the quietness of R1D (r1d_statement.lean):
both are the predicate `∀ p, d p x ≠ 2` (the reflexive rewriting). -/
theorem quiet_r1c_iff_r1d (x : Nat) : R1C.quiet x ↔ R1D.quiet x := Iff.rfl

/-- The quietness of R4D (r4d_element.lean) is the quietness of R1D (the reflexive rewriting). -/
theorem quiet_r4d_iff_r1d (x : Nat) : R4D.quiet x ↔ R1D.quiet x := Iff.rfl

/-- THE SEARCH STAYS BELOW ITS CAP.  `R15D.killFrom K s c` searches the columns s, …, s + c − 1
of the power 4 ^ K by modular arithmetic and returns s + c when none of them carries the digit 2. -/
theorem killFrom_le (K s c : Nat) : R15D.killFrom K s c ≤ s + c := by
  induction c generalizing s with
  | zero => exact Nat.le_refl s
  | succ c ih =>
    simp only [R15D.killFrom]
    split
    · omega
    · exact Nat.le_trans (ih (s + 1)) (show (s + 1) + c ≤ s + (c + 1) by omega)

/-- THE CLASSES OF LEVEL L BELOW 3 ^ L: the members of the table `R11B.levelUp L` (the members of
level L + 1 of the survivor tree, `R11B.mem_<level>`) that are below 3 ^ L. -/
def classesOf (L : Nat) : List Nat := (R11B.levelUp L).filter (fun r => decide (r < 3 ^ L))

/-- Membership in the class list of level L: the classes below 3 ^ L are the members of level L + 1
that are below 3 ^ L (every member of a level is below the level's period). -/
theorem mem_classesOf (L : Nat) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1)) (r : Nat) :
    r ∈ classesOf L ↔ (r < 3 ^ L ∧ r ∈ surv (L + 1)) := by
  unfold classesOf
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h2, (hmem r).mp h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hmem r).mpr h2, decide_eq_true h1⟩

/-- Membership in the list [0, 1, 4]. -/
theorem eq_zero_one_four_of_mem {K : Nat} (h : K ∈ [0, 1, 4]) : K = 0 ∨ K = 1 ∨ K = 4 := by
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr (Or.inl h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr (Or.inr h)
      · cases h

/-! ### 2. The quiet exponents below 3 ^ L from the modular filter of the table -/

/-- THE QUIET EXPONENTS BELOW 3 ^ L FROM THE MODULAR FILTER OF THE TABLE.  If the classes of level
L below 3 ^ L that pass the modular test `R4C2.quietMod N` are exactly 0, 1 and 4, then the
exponents K < 3 ^ L whose power 4 ^ K is quiet are exactly 0, 1 and 4.  A quiet exponent K < 3 ^ L
is a member of level L + 1 (its residue modulo 3 ^ L, which is K itself: `R1C.quiet_surv_mod`),
hence a class of the table, and its power passes every modular test; the three paid exponents are
quiet (`R4D.shadow_zero`, `shadow_one`, `shadow_four`). -/
theorem quiet_of_mod_filter (L N : Nat) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1))
    (hfilter : (classesOf L).filter (fun r => R4C2.quietMod N r) = [0, 1, 4]) :
    ∀ K, K < 3 ^ L → (R1D.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4) := by
  intro K hK
  constructor
  · intro hq
    have hs : K ∈ surv (L + 1) := by
      have h := R1C.quiet_surv_mod L K hq
      rwa [Nat.mod_eq_of_lt hK] at h
    have h1 : K ∈ classesOf L := (mem_classesOf L hmem K).mpr ⟨hK, hs⟩
    have h2 : K ∈ (classesOf L).filter (fun r => R4C2.quietMod N r) :=
      List.mem_filter.mpr ⟨h1, (R4C2.quietMod_iff N K).mpr fun q _ => hq q⟩
    rw [hfilter] at h2
    exact eq_zero_one_four_of_mem h2
  · rintro (rfl | rfl | rfl)
    · exact R4D.shadow_zero
    · exact R4D.shadow_one
    · exact R4D.shadow_four

/-- THE QUIET EXPONENTS BELOW 3 ^ L FROM THE KILL TABLE.  Under the hypotheses of `entry_hit` (the
entries at the cap L + 1 + n are the paid classes): the exponents K < 3 ^ L whose power 4 ^ K is
quiet are exactly 0, 1 and 4.  A quiet exponent is a class of the level, so its pair is an entry
of the table; a hit below the cap would be a digit 2 of a quiet power, so the entry sits at the
cap and the class is paid. -/
theorem quiet_of_kill_table (L n : Nat) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1))
    (kills : List (Nat × Nat))
    (htab : (classesOf L).map (fun r => (r, R15D.killFrom r (L + 1) n)) = kills)
    (hcap : ∀ rc ∈ kills, rc.2 < L + 1 + n ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) :
    ∀ K, K < 3 ^ L → (R1D.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4) := by
  intro K hK
  constructor
  · intro hq
    have hs : K ∈ surv (L + 1) := (surv_mem L K).mpr ⟨hK, fun q _ => hq q⟩
    have h1 : K ∈ classesOf L := (mem_classesOf L hmem K).mpr ⟨hK, hs⟩
    have h2 : (K, R15D.killFrom K (L + 1) n) ∈ kills := by
      rw [← htab]
      exact List.mem_map_of_mem h1
    rcases hcap _ h2 with h | h | h | h
    · exact absurd (R15D.killFrom_lt K (L + 1) n h) (hq _)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    · exact R4D.shadow_zero
    · exact R4D.shadow_one
    · exact R4D.shadow_four

/-! ### 3. The kill column below 3 ^ L from the kill table of the classes -/

/-- A PAID EXPONENT HAS NO KILL COLUMN: the search for the first digit 2 of 4 ^ 0, 4 ^ 1 and 4 ^ 4
returns `none` (`R7C.killColumn_zero`, `killColumn_one`, `killColumn_four`). -/
theorem not_killColumn_of_paid {K c : Nat} (hc : R4A.killColumn K = some c) :
    ¬ (K = 0 ∨ K = 1 ∨ K = 4) := by
  rintro (h | h | h)
  · rw [h] at hc; rw [R7C.killColumn_zero] at hc; simp at hc
  · rw [h] at hc; rw [R7C.killColumn_one] at hc; simp at hc
  · rw [h] at hc; rw [R7C.killColumn_four] at hc; simp at hc

/-- THE ENTRY OF A NON-PAID CLASS IS A HIT BELOW THE CAP.  Let `kills` list, for every class r of
level L below 3 ^ L, the pair (r, killFrom r (L + 1) n), and let every entry at the cap L + 1 + n
be a paid class.  Then for a member r of level L + 1 that is not paid the search finds a digit 2
of 4 ^ r at a column below the cap, and the pair (r, killFrom r (L + 1) n) is an entry of `kills`. -/
theorem entry_hit (L n : Nat) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1))
    (kills : List (Nat × Nat))
    (htab : (classesOf L).map (fun r => (r, R15D.killFrom r (L + 1) n)) = kills)
    (hcap : ∀ rc ∈ kills, rc.2 < L + 1 + n ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4)
    (r : Nat) (hr : r ∈ surv (L + 1)) (hnp : ¬ (r = 0 ∨ r = 1 ∨ r = 4)) :
    R15D.killFrom r (L + 1) n < L + 1 + n ∧ (r, R15D.killFrom r (L + 1) n) ∈ kills := by
  have hlt : r < 3 ^ L := ((surv_mem L r).mp hr).1
  have h1 : r ∈ classesOf L := (mem_classesOf L hmem r).mpr ⟨hlt, hr⟩
  have h2 : (r, R15D.killFrom r (L + 1) n) ∈ kills := by
    rw [← htab]
    exact List.mem_map_of_mem h1
  rcases hcap _ h2 with h | h | h | h
  · exact ⟨h, h2⟩
  · exact absurd (Or.inl h) hnp
  · exact absurd (Or.inr (Or.inl h)) hnp
  · exact absurd (Or.inr (Or.inr h)) hnp

/-- THE KILL COLUMN OF A CLASS IS AT MOST THE ENTRY OF ITS ROW.  Under the hypotheses of
`entry_hit`: a member r of level L + 1 whose kill column is c (the least column carrying the digit
2 of 4 ^ r) satisfies c ≤ killFrom r (L + 1) n, and its pair is an entry of the table. -/
theorem kill_le_entry (L n : Nat) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1))
    (kills : List (Nat × Nat))
    (htab : (classesOf L).map (fun r => (r, R15D.killFrom r (L + 1) n)) = kills)
    (hcap : ∀ rc ∈ kills, rc.2 < L + 1 + n ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4)
    (r : Nat) (hr : r ∈ surv (L + 1)) (c : Nat) (hc : R4A.killColumn r = some c) :
    c ≤ R15D.killFrom r (L + 1) n ∧ (r, R15D.killFrom r (L + 1) n) ∈ kills := by
  obtain ⟨hltc, h2⟩ := entry_hit L n hmem kills htab hcap r hr (not_killColumn_of_paid hc)
  have hd : d (R15D.killFrom r (L + 1) n) (4 ^ r) = 2 := R15D.killFrom_lt r (L + 1) n hltc
  obtain ⟨_, _, hlow⟩ := R4A.killColumn_some r c hc
  exact ⟨Nat.not_lt.mp fun hlt => hlow _ hlt hd, h2⟩

/-- THE LARGEST KILL COLUMN BELOW 3 ^ L FROM THE TABLE.  Under the hypotheses of `kill_le_entry`,
if every entry of the table lies at a column at most M or is paid, and L ≤ M, then the kill column
of every exponent below 3 ^ L is at most M.  A class of the level reads its row of the table; an
exponent that is not a class of the level has its first digit 2 at a column at most L
(`R11B.fire_row_of_table`), which bounds its kill column. -/
theorem kill_max_of_table (L n M : Nat) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1))
    (kills : List (Nat × Nat))
    (htab : (classesOf L).map (fun r => (r, R15D.killFrom r (L + 1) n)) = kills)
    (hcap : ∀ rc ∈ kills, rc.2 < L + 1 + n ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4)
    (hmax : ∀ rc ∈ kills, rc.2 ≤ M ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) (hLM : L ≤ M) :
    ∀ K, K < 3 ^ L → ∀ c, R4A.killColumn K = some c → c ≤ M := by
  intro K hK c hc
  by_cases hs : K ∈ surv (L + 1)
  · obtain ⟨hcle, h2⟩ := kill_le_entry L n hmem kills htab hcap K hs c hc
    rcases hmax _ h2 with h | h | h | h
    · omega
    · exact absurd (Or.inl h) (not_killColumn_of_paid hc)
    · exact absurd (Or.inr (Or.inl h)) (not_killColumn_of_paid hc)
    · exact absurd (Or.inr (Or.inr h)) (not_killColumn_of_paid hc)
  · obtain ⟨p, _, hpL, _, hpd⟩ := R11B.fire_row_of_table L hmem K hK (fun h => hs ((hmem K).mp h))
    obtain ⟨_, _, hlow⟩ := R4A.killColumn_some K c hc
    have hcp : c ≤ p := Nat.not_lt.mp fun hlt => hlow p hlt hpd
    omega

/-- THE MAXIMISER IS UNIQUE.  Under the hypotheses of `kill_le_entry`: if every entry at a column
at least M is MAX or a paid class, and L < M, then MAX is the only exponent below 3 ^ L whose kill
column is M (a paid class has no kill column; an exponent with kill column M ≥ L + 1 is a class of
level L + 1 by `R7C.surv_below`). -/
theorem maximiser_of_table (L n M MAX : Nat) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1))
    (kills : List (Nat × Nat))
    (htab : (classesOf L).map (fun r => (r, R15D.killFrom r (L + 1) n)) = kills)
    (hcap : ∀ rc ∈ kills, rc.2 < L + 1 + n ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4)
    (hsingle : ∀ rc ∈ kills, rc.1 = MAX ∨ rc.2 < M ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) (hLM : L + 1 ≤ M) :
    ∀ K, K < 3 ^ L → R4A.killColumn K = some M → K = MAX := by
  intro K hK hc
  have hs : K ∈ surv (L + 1) := by
    refine (R7C.surv_below K L hK).mpr ?_
    intro c hc'
    have heq : M = c := Option.some.inj (hc.symm.trans hc')
    rw [← heq]
    omega
  obtain ⟨hcle, h2⟩ := kill_le_entry L n hmem kills htab hcap K hs M hc
  rcases hsingle _ h2 with h | h | h | h | h
  · exact h
  · omega
  · exact absurd (Or.inl h) (not_killColumn_of_paid hc)
  · exact absurd (Or.inr (Or.inl h)) (not_killColumn_of_paid hc)
  · exact absurd (Or.inr (Or.inr h)) (not_killColumn_of_paid hc)

/-- The digit count of 501 is 6 (3 ^ 5 = 243 ≤ 501 < 729 = 3 ^ 6); the fuel is cut to six steps. -/
theorem D_501 : R4A.D 501 = 6 := by
  rw [R4A.D_fuel 6 501 (by decide)]
  rfl

/-- THE KILL BOUND BELOW 3 ^ L FROM THE TABLE.  Under the hypotheses of `entry_hit`: if every entry
of the table lies at a column at most 3 · (digit count of its class) + 3 or is paid, and L ≤ 21,
then every exponent 5 ≤ K < 3 ^ L has a digit 2 in a column at most 3 · D(K) + 3.  A class of the
level reads its row (`R4A.D_fuel`: below 3 ^ L the digit count is the fuelled counter at fuel L);
an exponent below 501 is covered by the receipt of round 7 (`R7C.kill_bound5_501`); an exponent
501 ≤ K that is not a class of the level has its first digit 2 at a column at most L ≤ 21 =
3 · 6 + 3 ≤ 3 · D(K) + 3 (D is monotone and D(501) = 6). -/
theorem kill_bound_of_table (L n : Nat) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1))
    (kills : List (Nat × Nat))
    (htab : (classesOf L).map (fun r => (r, R15D.killFrom r (L + 1) n)) = kills)
    (hcap : ∀ rc ∈ kills, rc.2 < L + 1 + n ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4)
    (hbound : ∀ rc ∈ kills, rc.2 ≤ 3 * R4A.Dfuel L rc.1 + 3 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4)
    (hL21 : L ≤ 21) :
    ∀ K, 5 ≤ K → K < 3 ^ L → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2 := by
  have h6 : R4A.D 501 = 6 := D_501
  intro K hK5 hK
  by_cases hs : K ∈ surv (L + 1)
  · have hnp : ¬ (K = 0 ∨ K = 1 ∨ K = 4) := by
      rintro (rfl | rfl | rfl) <;> omega
    obtain ⟨hltc, h2⟩ := entry_hit L n hmem kills htab hcap K hs hnp
    rcases hbound _ h2 with h | h | h | h
    · refine ⟨R15D.killFrom K (L + 1) n, ?_, R15D.killFrom_lt K (L + 1) n hltc⟩
      rw [R4A.D_fuel L K hK]
      omega
    · exact absurd (Or.inl h) hnp
    · exact absurd (Or.inr (Or.inl h)) hnp
    · exact absurd (Or.inr (Or.inr h)) hnp
  · by_cases h501 : K < 501
    · exact R7C.kill_bound5_501 K hK5 h501
    · obtain ⟨p, _, hpL, _, hpd⟩ := R11B.fire_row_of_table L hmem K hK (fun h => hs ((hmem K).mp h))
      have hmono : R4A.D 501 ≤ R4A.D K := R4A.digits_mono 501 K (by omega)
      exact ⟨p, by omega, hpd⟩

/-! ### 4. The adjacent pairs of the classes of a level -/

/-- The adjacent pairs of the classes of level L: the members r of the table `R11B.levelUp L` whose
successor r + 1 passes the modular test of the level (the pairs (r, r + 1) of classes of level
L + 1 below 3 ^ L). -/
def pairsOf (L : Nat) : List Nat := (R11B.levelUp L).filter (fun r => R4C2.quietMod (L + 1) (r + 1))

/-- Membership in the pair list of level L (L ≥ 1): r is in the list exactly when r and r + 1 are
both members of level L + 1.  The successor r + 1 is below 3 ^ L because a class is not congruent
to 2 modulo 3 (the digit of column 1 would be 2: `rung_two`) and 3 ^ 1 divides 3 ^ L. -/
theorem mem_pairsOf (L : Nat) (hL : 1 ≤ L) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1))
    (r : Nat) :
    r ∈ pairsOf L ↔ (r ∈ surv (L + 1) ∧ r + 1 ∈ surv (L + 1)) := by
  unfold pairsOf
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have hs : r ∈ surv (L + 1) := (hmem r).mp h1
    obtain ⟨hlt, hq⟩ := (surv_mem L r).mp hs
    have hr3 : r % 3 ≠ 2 := fun h => hq 1 (by omega) (rung_two r h)
    have hm3 : 3 ^ L % 3 = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
      exact pow3_succ_mod m
    have hlt1 : r + 1 < 3 ^ L := by omega
    exact ⟨hs, (surv_mem L (r + 1)).mpr ⟨hlt1, (R4C2.quietMod_iff (L + 1) (r + 1)).mp h2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hmem r).mpr h1, (R4C2.quietMod_iff (L + 1) (r + 1)).mpr ((surv_mem L (r + 1)).mp h2).2⟩

/-- One member of the pair (r, r + 1) dies by column M: the search from column s over n columns
finds a digit 2 at a column at most M, for r or for r + 1 (reducible, so that the kernel test finds
the decidable instance). -/
@[reducible] def pairDiesFrom (r s n M : Nat) : Prop :=
  R15D.killFrom r s n ≤ M ∨ R15D.killFrom (r + 1) s n ≤ M

/-- NO ADJACENT QUIET POWERS BELOW 3 ^ L FROM THE PAIR LIST.  Let `pairs` be the list of the
adjacent pairs of the classes of level L (L ≥ 1), let one member of every pair other than the paid
pair (0, 1) die by column M in the search from column L + 1 over n columns, and let M be below the
cap L + 1 + n.  Then no exponent 1 ≤ K < 3 ^ L gives two consecutive quiet powers 4 ^ K and
4 ^ (K + 1).  Two consecutive quiet powers below 3 ^ L form a pair of classes of level L + 1
(`mem_pairsOf`; K + 1 < 3 ^ L because K ≢ 2 mod 3), hence an entry of the list, and the digit 2
of the dying member contradicts its quietness. -/
theorem no_adjacent_of_pairs (L n M : Nat) (hL : 1 ≤ L) (hmem : ∀ x, x ∈ R11B.levelUp L ↔ x ∈ surv (L + 1))
    (pairs : List Nat)
    (hpairs : (R11B.levelUp L).filter (fun r => R4C2.quietMod (L + 1) (r + 1)) = pairs)
    (hdie : ((pairs.filter (fun r => decide (0 < r))).all
      (fun r => decide (pairDiesFrom r (L + 1) n M))) = true)
    (hM : M < L + 1 + n) :
    ∀ K, 1 ≤ K → K < 3 ^ L → ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1))) := by
  intro K hK hKlt hpair
  obtain ⟨hq, hq1⟩ := hpair
  have hr3 : K % 3 ≠ 2 := fun h => hq 1 (rung_two K h)
  have hm3 : 3 ^ L % 3 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    exact pow3_succ_mod m
  have hlt1 : K + 1 < 3 ^ L := by omega
  have hKp : K ∈ pairs := by
    rw [← hpairs]
    exact (mem_pairsOf L hL hmem K).mpr ⟨(surv_mem L K).mpr ⟨hKlt, fun q _ => hq q⟩,
      (surv_mem L (K + 1)).mpr ⟨hlt1, fun q _ => hq1 q⟩⟩
  have hd := R15D.all_decide_imp (fun r => pairDiesFrom r (L + 1) n M)
    (pairs.filter (fun r => decide (0 < r))) hdie K
    (List.mem_filter.mpr ⟨hKp, decide_eq_true_iff.mpr (show 0 < K by omega)⟩)
  rcases hd with h | h
  · exact hq (R15D.killFrom K (L + 1) n) (R15D.killFrom_lt K (L + 1) n (by omega))
  · exact hq1 (R15D.killFrom (K + 1) (L + 1) n) (R15D.killFrom_lt (K + 1) (L + 1) n (by omega))


/-! ### Level 12: the exponents below 3 ^ 12 = 531441 -/

/-- KERNEL RECEIPT (LEVEL 12, THE QUIET CLASSES): of the 4096 classes below 3 ^ 12 whose powers are quiet through column 12 (the table `R11B.levelUp 12`), exactly the three paid classes 0, 1 and 4 pass the modular test of the lane through column 39 = 3 · 12 + 3, the bound column of the candidate kill bound at this level (the kernel evaluates one modular test of 40 columns per class, cut at the first digit 2). -/
theorem quiet_twelve_mod : (classesOf 12).filter (fun r => R4C2.quietMod 40 r) = [0, 1, 4] := by
  decide

/-- The kill column table of the classes below 3 ^ 12: for every class r of the table the entry (r, c), where c is the first column at or after 13 (the first column the table leaves open) at which the power 4 ^ r carries the digit 2, searched through column 39; the cap 40 marks a class without a digit 2 in the columns 13..39.  The literal is produced by `../scripts/r18b_check.py --gen`. -/
def killsTwelve : List (Nat × Nat) :=
[
    (0, 40), (1, 40), (4, 40), (93, 13), (166, 15), (432, 14), (496, 13), (567, 21),
    (630, 13), (822, 15), (939, 15), (1227, 13), (1228, 13), (1668, 16), (1732, 13), (1741, 14),
    (2376, 13), (2623, 15), (3280, 13), (3415, 15), (3438, 14), (3681, 13), (3843, 14), (4017, 13),
    (4060, 17), (4332, 15), (4341, 13), (4483, 14), (4692, 15), (4698, 14), (4888, 14), (4968, 14),
    (5103, 14), (5211, 15), (5346, 14), (5347, 14), (5620, 13), (5755, 19), (5761, 14), (6427, 13),
    (6447, 14), (6519, 13), (6573, 13), (6597, 14), (6601, 14), (6624, 13), (6655, 15), (6681, 15),
    (6886, 19), (7057, 19), (7083, 13), (7176, 13), (7300, 14), (7353, 13), (7398, 14), (7399, 14),
    (7410, 18), (7726, 16), (7732, 18), (7788, 20), (7789, 19), (8013, 14), (8101, 13), (8229, 15),
    (8325, 14), (8460, 16), (8461, 17), (8518, 17), (8580, 13), (8995, 13), (9031, 16), (9505, 13),
    (9597, 17), (9757, 15), (9840, 14), (9841, 14), (9892, 21), (9975, 17), (9976, 15), (10129, 13),
    (10219, 13), (10288, 13), (10416, 14), (10704, 16), (10786, 13), (10858, 13), (10947, 16), (11017, 13),
    (11124, 13), (11182, 15), (11322, 15), (11376, 15), (11457, 15), (11458, 13), (11502, 13), (11758, 13),
    (12225, 16), (12322, 17), (12403, 20), (12406, 14), (12429, 15), (12729, 27), (13080, 16), (13162, 13),
    (13215, 14), (13216, 17), (13231, 17), (13315, 14), (13359, 13), (13366, 14), (13558, 15), (13717, 13),
    (13737, 13), (13944, 16), (14223, 16), (14293, 15), (14295, 14), (14590, 13), (14688, 17), (14769, 18),
    (14967, 13), (15079, 14), (15174, 13), (15276, 17), (15309, 16), (15345, 18), (15556, 15), (15589, 15),
    (15592, 13), (15750, 16), (15889, 16), (15924, 16), (16038, 13), (16039, 13), (16158, 13), (16318, 16),
    (16453, 14), (16482, 13), (16849, 13), (17284, 14), (17328, 16), (17454, 13), (17463, 16), (17508, 16),
    (17509, 19), (17617, 13), (17820, 13), (18192, 17), (18319, 18), (18333, 14), (18418, 19), (18543, 15),
    (18739, 18), (18964, 13), (18994, 13), (19237, 15), (19290, 13), (19326, 13), (19549, 14), (19612, 17),
    (19677, 14), (19684, 13), (19695, 21), (19746, 17), (19803, 13), (20413, 17), (20521, 13), (20532, 15),
    (20533, 13), (20649, 19), (20686, 14), (20784, 14), (20844, 13), (21135, 14), (21151, 15), (21307, 15),
    (21384, 17), (21556, 14), (21702, 13), (21952, 13), (22366, 18), (22464, 13), (22465, 13), (22905, 13),
    (22963, 13), (23035, 15), (23043, 18), (23095, 13), (23098, 16), (23356, 17), (23571, 14), (23715, 16),
    (23943, 13), (24301, 13), (24444, 14), (24489, 13), (24753, 19), (24796, 18), (25444, 15), (25798, 13),
    (25821, 18), (26109, 15), (26238, 13), (26245, 13), (26280, 13), (26284, 15), (26488, 17), (26811, 15),
    (26874, 15), (26977, 13), (27172, 13), (27388, 14), (27417, 13), (27496, 15), (27534, 14), (27540, 13),
    (27901, 13), (28755, 14), (28756, 14), (29061, 13), (29524, 15), (29659, 14), (29997, 15), (30099, 13),
    (30163, 15), (30252, 15), (30387, 14), (30388, 14), (30406, 13), (30612, 13), (30681, 13), (31347, 23),
    (31557, 16), (31653, 13), (31864, 15), (31908, 13), (31999, 14), (32005, 14), (32089, 20), (32242, 13),
    (32265, 14), (32400, 20), (32401, 13), (32593, 13), (32845, 13), (33085, 14), (33088, 14), (33192, 15),
    (33237, 13), (33241, 13), (33400, 17), (33492, 19), (33538, 14), (33597, 14), (33627, 14), (33628, 14),
    (33727, 16), (33733, 13), (33949, 23), (34569, 14), (34704, 15), (35272, 21), (35310, 14), (35607, 13),
    (35995, 13), (36153, 13), (36351, 13), (36444, 19), (36490, 14), (36813, 13), (36948, 14), (36949, 13),
    (36967, 13), (37011, 14), (37146, 16), (37191, 18), (37368, 15), (37503, 16), (37693, 14), (37701, 14),
    (37759, 13), (38016, 13), (38017, 13), (38101, 13), (38151, 13), (38152, 18), (38155, 15), (38920, 19),
    (38962, 13), (39078, 14), (39378, 14), (39379, 13), (39402, 13), (39486, 13), (39487, 19), (39753, 14),
    (39862, 17), (39888, 15), (39889, 15), (39961, 13), (40096, 13), (40107, 13), (40188, 15), (40189, 13),
    (40216, 13), (40288, 14), (40332, 13), (40467, 14), (40656, 16), (40818, 15), (41149, 13), (41239, 17),
    (41404, 14), (41635, 15), (41989, 14), (41994, 15), (42310, 15), (42519, 14), (42529, 17), (42618, 17),
    (42654, 20), (42778, 13), (42804, 14), (42849, 16), (42912, 13), (42934, 16), (43051, 15), (43209, 14),
    (43210, 13), (43455, 13), (43707, 19), (43933, 15), (43977, 15), (43984, 16), (44181, 20), (44436, 19),
    (44479, 14), (44713, 14), (44716, 13), (44911, 14), (44992, 15), (45481, 13), (45639, 13), (45640, 13),
    (45792, 16), (45921, 14), (45927, 18), (45939, 13), (46036, 13), (46047, 21), (46441, 17), (46614, 14),
    (46623, 27), (46660, 16), (46668, 14), (46866, 13), (46900, 13), (46936, 15), (46974, 18), (47020, 13),
    (47071, 18), (47155, 13), (47178, 15), (47179, 20), (47314, 13), (47379, 13), (47659, 13), (47709, 14),
    (47979, 23), (47980, 17), (48114, 14), (48115, 14), (48118, 13), (48150, 16), (48196, 15), (48280, 13),
    (48303, 16), (48694, 13), (49042, 13), (49149, 15), (49179, 13), (49654, 17), (49680, 16), (49771, 13),
    (49944, 17), (50313, 14), (50314, 14), (50341, 15), (50395, 15), (51058, 13), (51240, 13), (51472, 14),
    (51544, 13), (51660, 18), (51795, 16), (51957, 14), (52276, 20), (52374, 13), (52771, 23), (52852, 15),
    (53280, 13), (53325, 15), (53410, 18), (53415, 15), (53460, 14), (53497, 14), (53535, 17), (53589, 13),
    (53632, 14), (53784, 13), (54189, 13), (54387, 13), (54922, 20), (55039, 15), (55269, 22), (55270, 15),
    (55305, 16), (55767, 13), (55836, 14), (55902, 15), (56161, 13), (56496, 13), (56520, 17), (56577, 16),
    (56925, 14), (57376, 15), (57385, 18), (57429, 13), (57558, 13), (57712, 16), (57838, 13), (57897, 14),
    (57909, 16), (58360, 15), (58644, 17), (58645, 16), (58914, 14), (58972, 15), (59043, 14), (59050, 14),
    (59053, 13), (59215, 16), (59286, 13), (59413, 14), (59481, 17), (59545, 14), (59572, 16), (59616, 15),
    (59679, 15), (59788, 19), (60141, 14), (60274, 17), (60292, 16), (60339, 14), (60615, 13), (60781, 17),
    (60790, 14), (60949, 13), (61087, 26), (61102, 13), (61237, 15), (61600, 13), (61672, 13), (61993, 13),
    (62239, 14), (62482, 15), (62707, 14), (62802, 15), (62968, 14), (63066, 13), (63274, 16), (63309, 21),
    (63381, 19), (63516, 15), (63660, 13), (63937, 17), (64152, 13), (64273, 13), (64395, 13), (64396, 13),
    (64782, 13), (64810, 13), (64909, 17), (64921, 16), (65070, 13), (65496, 19), (65539, 14), (66132, 15),
    (66297, 15), (66349, 13), (66351, 15), (66402, 17), (66459, 18), (66537, 15), (66702, 14), (66771, 14),
    (66775, 13), (66781, 17), (66838, 13), (66900, 13), (67278, 14), (67342, 15), (67351, 13), (67374, 13),
    (67392, 18), (67455, 16), (67509, 13), (67510, 13), (67629, 13), (67726, 13), (67764, 13), (68530, 15),
    (68554, 17), (68806, 15), (68862, 13), (68889, 14), (68890, 14), (68941, 13), (68958, 14), (68962, 15),
    (69024, 15), (69025, 19), (69337, 20), (69453, 14), (69498, 17), (69591, 13), (69618, 14), (69907, 15),
    (70066, 16), (70077, 13), (70093, 17), (70105, 13), (70173, 20), (70177, 14), (70231, 13), (70416, 16),
    (70425, 23), (70506, 16), (70564, 16), (70578, 13), (70713, 14), (70906, 16), (71227, 17), (71452, 15),
    (72184, 15), (72211, 14), (72265, 16), (72292, 18), (72408, 13), (72496, 13), (72607, 13), (72766, 15),
    (72786, 13), (72858, 14), (72901, 15), (73143, 16), (73218, 13), (73344, 14), (73422, 14), (73639, 16),
    (73711, 19), (73954, 14), (74128, 14), (74605, 14), (74641, 16), (74676, 14), (74682, 19), (74799, 14),
    (74953, 13), (74988, 13), (75150, 15), (75285, 26), (75334, 15), (75583, 14), (75609, 20), (75654, 14),
    (75810, 16), (75844, 14), (76260, 15), (76333, 13), (76503, 13), (76539, 13), (76608, 13), (76734, 15),
    (76863, 13), (77284, 13), (77368, 13), (77788, 13), (78039, 14), (78043, 14), (78201, 14), (78309, 16),
    (78597, 13), (78598, 13), (78732, 13), (78733, 14), (79168, 13), (79246, 19), (79462, 16), (79473, 13),
    (79570, 28), (79581, 21), (79582, 19), (79705, 16), (80356, 14), (80379, 13), (80389, 19), (80433, 13),
    (80514, 13), (80923, 14), (81001, 15), (81085, 14), (81108, 15), (81199, 13), (81514, 18), (81648, 15),
    (81649, 16), (81711, 14), (81846, 16), (81885, 13), (81984, 14), (82020, 13), (82084, 14), (82144, 16),
    (82405, 13), (82413, 13), (82485, 13), (82651, 14), (82713, 15), (82749, 18), (82821, 13), (82957, 15),
    (83188, 25), (83845, 15), (83863, 18), (84465, 16), (84493, 13), (84577, 16), (84604, 15), (84847, 16),
    (85062, 13), (85179, 15), (85297, 13), (85459, 16), (85486, 13), (85537, 13), (85989, 14), (86130, 13),
    (86143, 18), (86220, 17), (86221, 17), (86232, 14), (86265, 13), (86340, 13), (86385, 15), (86437, 13),
    (86466, 13), (86589, 14), (86950, 18), (86961, 13), (87166, 17), (87516, 15), (88110, 19), (88302, 15),
    (88572, 16), (88573, 16), (88641, 14), (88645, 16), (88707, 14), (88708, 14), (88974, 14), (89136, 19),
    (89148, 13), (89310, 14), (89353, 15), (89436, 14), (89661, 13), (89730, 15), (89760, 13), (89911, 18),
    (90234, 23), (90261, 14), (90702, 20), (90913, 13), (90957, 13), (91048, 13), (91291, 17), (91449, 15),
    (91450, 22), (91497, 13), (91642, 14), (91740, 14), (91777, 13), (91894, 16), (92091, 14), (92286, 17),
    (92290, 14), (92377, 13), (92449, 13), (92469, 15), (92587, 16), (92676, 14), (92857, 16), (93097, 13),
    (93106, 13), (93150, 17), (93420, 14), (93637, 14), (93699, 13), (93906, 16), (94041, 15), (94366, 15),
    (94477, 14), (94656, 13), (95017, 13), (95133, 13), (95266, 22), (95268, 14), (95709, 13), (95886, 14),
    (95997, 14), (95998, 15), (96016, 17), (96151, 20), (96186, 13), (96348, 13), (96475, 13), (96546, 14),
    (96742, 13), (96967, 13), (97200, 20), (97201, 14), (97518, 14), (97714, 13), (97722, 13), (98128, 16),
    (98184, 14), (98203, 14), (98427, 14), (98478, 18), (98535, 13), (98652, 16), (98847, 17), (98929, 16),
    (98938, 13), (99045, 16), (99145, 15), (99237, 21), (99238, 17), (99264, 14), (99265, 17), (99337, 15),
    (99388, 15), (99507, 15), (99508, 13), (99516, 16), (99576, 14), (99580, 14), (100062, 14), (100197, 14),
    (100198, 14), (100453, 14), (100606, 20), (100684, 13), (100768, 15), (101196, 15), (101217, 13), (101359, 18),
    (101424, 13), (101637, 13), (101827, 15), (101853, 16), (101983, 15), (102100, 13), (102258, 17), (102259, 17),
    (102303, 13), (102396, 21), (102747, 15), (102756, 19), (102829, 15), (102882, 15), (102883, 13), (103113, 17),
    (103176, 16), (103221, 16), (103383, 15), (103485, 14), (103518, 16), (103528, 14), (103546, 13), (103626, 14),
    (103627, 21), (103765, 16), (103836, 15), (103960, 13), (104530, 15), (104553, 16), (104689, 15), (104970, 15),
    (104976, 13), (104988, 13), (105039, 14), (105096, 17), (105259, 15), (105301, 17), (105472, 14), (105490, 14),
    (105543, 15), (105825, 14), (105826, 14), (105948, 16), (105949, 18), (105985, 15), (106120, 13), (106149, 13),
    (106227, 13), (106428, 13), (106708, 15), (106740, 13), (106933, 13), (106995, 14), (107014, 16), (107130, 16),
    (107410, 13), (107446, 13), (107487, 13), (107659, 13), (107743, 20), (108409, 19), (108957, 13), (109182, 14),
    (109344, 14), (109363, 13), (109470, 14), (109539, 13), (109594, 13), (109737, 14), (109872, 17), (109873, 19),
    (110107, 14), (110173, 14), (110289, 13), (110593, 20), (110709, 13), (110844, 13), (110997, 16), (111006, 17),
    (111180, 15), (111325, 14), (111460, 16), (111646, 14), (112060, 13), (112464, 16), (112503, 14), (112710, 22),
    (112762, 15), (112780, 14), (113161, 13), (113184, 14), (113238, 14), (113760, 14), (114165, 14), (114304, 13),
    (114319, 16), (114453, 13), (114454, 13), (114457, 13), (115210, 18), (115264, 13), (115392, 16), (115680, 16),
    (115797, 15), (115905, 15), (115924, 15), (116425, 14), (116434, 18), (116478, 15), (116850, 13), (116958, 14),
    (117201, 17), (117397, 17), (117535, 17), (117732, 14), (117867, 15), (118027, 14), (118134, 13), (118378, 13),
    (118462, 13), (118485, 16), (118620, 18), (118621, 13), (118837, 21), (118920, 17), (119191, 13), (119263, 13),
    (119323, 13), (119326, 14), (119341, 13), (119566, 15), (119664, 17), (119799, 14), (119998, 18), (120136, 16),
    (120151, 14), (120214, 15), (120286, 14), (120649, 19), (120900, 14), (120972, 13), (121042, 18), (121107, 13),
    (121288, 13), (121531, 15), (121644, 13), (121756, 13), (122017, 16), (122130, 13), (122323, 13), (122439, 13),
    (122512, 14), (122566, 13), (122709, 13), (122913, 19), (123066, 20), (123322, 14), (123718, 14), (123853, 18),
    (123958, 13), (123970, 13), (124293, 14), (124371, 13), (124428, 13), (124588, 13), (124660, 13), (124671, 13),
    (124695, 14), (124753, 16), (124779, 16), (124984, 36), (125289, 13), (125400, 19), (125820, 13), (125949, 13),
    (125955, 13), (126111, 21), (126391, 15), (126400, 14), (126504, 18), (126697, 14), (126711, 13), (126775, 14),
    (126846, 13), (127164, 17), (127579, 13), (127587, 16), (127668, 14), (127812, 13), (127881, 15), (127947, 19),
    (128011, 15), (128092, 16), (128227, 17), (128298, 15), (128317, 16), (128514, 15), (128578, 18), (128802, 23),
    (128803, 23), (128821, 13), (128865, 21), (128884, 14), (129142, 15), (129153, 22), (129154, 17), (129226, 15),
    (129270, 15), (129613, 19), (129762, 15), (129955, 13), (130068, 14), (130276, 13), (130285, 13), (130323, 14),
    (130420, 13), (130935, 16), (131233, 18), (131341, 15), (131413, 13), (131545, 16), (131607, 15), (131652, 13),
    (131916, 13), (131950, 13), (132042, 16), (132043, 16), (132148, 22), (132186, 13), (132267, 13), (132285, 20),
    (132607, 17), (132760, 14), (132844, 18), (132867, 14), (132984, 21), (133003, 13), (133443, 13), (133687, 14),
    (134001, 13), (134002, 15), (134022, 19), (134094, 17), (134137, 15), (134140, 16), (134148, 15), (134335, 17),
    (134383, 13), (134632, 13), (134766, 14), (134893, 13), (134947, 14), (135714, 13), (135715, 16), (135783, 15),
    (135918, 14), (136116, 17), (136174, 16), (136333, 14), (136431, 13), (136432, 13), (136533, 14), (136641, 15),
    (137358, 13), (137376, 16), (137493, 13), (137781, 20), (137793, 16), (137794, 14), (137901, 13), (137902, 13),
    (138217, 17), (138295, 13), (138348, 13), (138376, 13), (138522, 13), (138720, 16), (138754, 13), (138784, 14),
    (138846, 13), (138882, 22), (139249, 14), (139438, 19), (139654, 13), (139972, 16), (140134, 16), (140248, 15),
    (140409, 14), (140698, 17), (140934, 13), (140944, 16), (141061, 14), (141069, 13), (141196, 15), (141264, 16),
    (141700, 13), (141813, 15), (141841, 18), (142006, 13), (142237, 14), (142264, 14), (142399, 15), (142851, 21),
    (142912, 14), (143127, 14), (143202, 13), (143401, 13), (143536, 17), (143626, 22), (143653, 13), (143802, 15),
    (143976, 15), (144057, 13), (144207, 14), (144208, 15), (144336, 13), (144342, 15), (144343, 15), (144346, 14),
    (144382, 17), (144436, 19), (144508, 13), (144535, 15), (144864, 17), (144972, 16), (145038, 23), (145134, 16),
    (145180, 13), (145192, 13), (145434, 17), (145569, 13), (145593, 13), (145594, 14), (145632, 22), (145882, 14),
    (146215, 15), (146241, 13), (146533, 13), (146565, 13), (146611, 14), (146695, 13), (146718, 14), (147694, 13),
    (148095, 15), (148359, 15), (148402, 13), (148567, 17), (148809, 13), (148953, 14), (148960, 14), (149157, 19),
    (149283, 15), (149655, 14), (149887, 29), (150075, 13), (150187, 14), (150372, 17), (150789, 18), (150826, 16),
    (150861, 14), (150996, 20), (151096, 14), (151147, 15), (151267, 16), (151290, 13), (151426, 15), (151695, 14),
    (151740, 14), (151830, 16), (151831, 23), (151906, 14), (151912, 13), (152047, 13), (152074, 15), (152146, 18),
    (152155, 18), (152199, 13), (152469, 13), (152604, 13), (152667, 13), (152686, 20), (152802, 15), (153057, 14),
    (153415, 13), (153526, 13), (153777, 15), (153831, 14), (153939, 18), (154066, 20), (154093, 15), (154099, 14),
    (154234, 14), (154251, 17), (154315, 13), (154341, 19), (154449, 14), (154588, 13), (154935, 16), (155163, 13),
    (155200, 21), (155524, 14), (155595, 15), (155799, 13), (155844, 13), (156016, 17), (156115, 21), (156199, 17),
    (156312, 13), (156745, 13), (156763, 16), (157018, 14), (157060, 17), (157071, 17), (157098, 15), (157176, 14),
    (157177, 16), (157252, 15), (157387, 16), (157557, 18), (157701, 17), (157896, 17), (157960, 13), (157978, 15),
    (158059, 14), (158094, 14), (158205, 13), (158437, 15), (158467, 14), (158529, 13), (158556, 16), (158557, 24),
    (158625, 15), (158629, 13), (158691, 14), (159030, 13), (159132, 13), (159196, 14), (159205, 13), (159483, 13),
    (159655, 13), (159817, 13), (160092, 13), (160147, 16), (160245, 15), (160338, 13), (160380, 13), (160443, 18),
    (160578, 16), (160617, 32), (160686, 14), (160752, 14), (160824, 18), (160947, 13), (161445, 20), (161878, 16),
    (161931, 31), (161932, 18), (162031, 17), (162075, 14), (162156, 14), (162352, 14), (162567, 13), (162595, 18),
    (162676, 13), (162811, 13), (163740, 13), (163983, 16), (164308, 16), (164350, 13), (164521, 14), (164640, 16),
    (164721, 19), (164758, 13), (164766, 14), (164875, 13), (165118, 18), (165186, 15), (165190, 13), (165789, 16),
    (165807, 15), (165870, 14), (165982, 14), (166063, 15), (166179, 14), (166294, 14), (166401, 14), (166459, 17),
    (166495, 17), (166530, 18), (166537, 13), (166708, 15), (166842, 15), (166953, 15), (166969, 20), (167061, 13),
    (167178, 14), (167313, 19), (167458, 14), (167664, 15), (167706, 14), (167752, 14), (167913, 14), (168006, 13),
    (168042, 19), (168439, 13), (168462, 15), (168493, 13), (168588, 17), (168643, 14), (168831, 16), (168921, 13),
    (168922, 13), (169222, 14), (169570, 16), (170046, 13), (170181, 13), (170193, 15), (170229, 15), (170301, 15),
    (170472, 13), (170509, 14), (170695, 13), (170866, 20), (170869, 13), (171109, 18), (171282, 20), (171423, 13),
    (171508, 15), (171558, 15), (171595, 13), (171633, 14), (171651, 14), (171811, 17), (171829, 13), (171837, 13),
    (172054, 13), (172210, 16), (172543, 13), (173056, 22), (173097, 15), (173137, 14), (173214, 13), (173353, 14),
    (173403, 21), (173503, 16), (173506, 22), (173565, 14), (173700, 24), (173776, 13), (173946, 15), (174069, 19),
    (174271, 13), (174313, 14), (174441, 14), (174954, 16), (174973, 13), (175023, 14), (175783, 17), (175810, 15),
    (175932, 16), (175936, 16), (175995, 14), (176203, 13), (176250, 16), (176446, 13), (176584, 21), (176616, 18),
    (176724, 13), (176790, 16), (176916, 16), (177012, 13), (177013, 13), (177076, 14), (177147, 13), (177148, 15),
    (177151, 14), (177240, 14), (177313, 17), (177384, 13), (177427, 16), (177534, 14), (177669, 14), (177985, 15),
    (178086, 13), (178239, 14), (178240, 20), (178312, 15), (178374, 17), (178375, 13), (178615, 18), (178771, 17),
    (178815, 15), (178848, 13), (179263, 13), (179523, 14), (179770, 14), (179929, 14), (179949, 17), (180156, 13),
    (180499, 15), (180585, 16), (180693, 16), (180820, 13), (180828, 25), (180900, 13), (180990, 17), (181561, 14),
    (181614, 16), (181615, 14), (181714, 17), (181839, 13), (181845, 16), (181962, 13), (182035, 19), (182358, 19),
    (182767, 13), (182773, 14), (182880, 16), (182902, 15), (182908, 15), (183420, 14), (183477, 13), (183666, 14),
    (183709, 16), (183771, 17), (183802, 15), (183817, 26), (183952, 13), (184033, 14), (184323, 15), (184545, 13),
    (184635, 13), (184636, 13), (184800, 14), (184801, 14), (184935, 13), (184936, 16), (185004, 17), (185095, 13),
    (185365, 13), (185746, 14), (185761, 13), (185862, 13), (185896, 13), (186652, 13), (186717, 14), (186744, 13),
    (186823, 13), (187056, 17), (187141, 13), (187276, 13), (187366, 13), (187551, 13), (187552, 13), (187596, 15),
    (187627, 13), (187689, 13), (187852, 13), (187870, 16), (187914, 24), (187933, 13), (188005, 13), (188094, 13),
    (188122, 13), (188175, 13), (188176, 13), (188202, 15), (188329, 14), (188469, 18), (188514, 16), (188649, 14),
    (188676, 19), (189117, 15), (189328, 13), (189334, 16), (189463, 13), (189469, 16), (189576, 13), (189876, 22),
    (190227, 18), (190362, 14), (190363, 14), (190462, 17), (190701, 17), (190864, 13), (191092, 13), (191197, 13),
    (191235, 13), (191370, 13), (191520, 14), (191656, 15), (191737, 13), (191835, 15), (191893, 22), (192114, 15),
    (192321, 15), (192423, 13), (192456, 14), (192703, 14), (192736, 14), (192780, 14), (192820, 20), (193050, 14),
    (193185, 14), (193186, 13), (193189, 14), (193248, 13), (193305, 14), (193383, 13), (193384, 13), (193629, 16),
    (193752, 15), (193996, 13), (194413, 14), (194475, 13), (194610, 13), (194637, 13), (194655, 24), (194763, 13),
    (194764, 13), (194961, 13), (195223, 15), (195339, 13), (195481, 14), (195493, 14), (195582, 15), (195886, 15),
    (196137, 14), (196141, 13), (196299, 13), (196437, 14), (196473, 15), (196696, 17), (196824, 14), (196834, 13),
    (196843, 14), (196893, 14), (196951, 15), (196996, 14), (197425, 15), (197560, 14), (197653, 16), (197668, 13),
    (197796, 15), (197833, 16), (197991, 15), (198282, 13), (198298, 14), (198477, 17), (198612, 18), (198613, 18),
    (198703, 16), (198849, 16), (199099, 13), (199206, 13), (199611, 16), (199612, 13), (199993, 14), (200052, 20),
    (200110, 13), (200190, 16), (200242, 13), (200245, 25), (200503, 14), (200511, 16), (200718, 13), (200811, 16),
    (200890, 15), (201090, 20), (201313, 15), (201448, 13), (201591, 13), (201636, 16), (201943, 17), (202251, 13),
    (202375, 17), (202450, 15), (202585, 13), (202851, 15), (202968, 14), (203025, 18), (203104, 13), (203160, 13),
    (203257, 13), (203391, 13), (203392, 13), (203427, 14), (203431, 15), (203485, 16), (203635, 21), (203905, 16),
    (203958, 14), (204130, 13), (204228, 17), (204229, 19), (204319, 13), (204363, 14), (204364, 14), (204400, 14),
    (204535, 17), (204562, 17), (204642, 17), (204643, 14), (204931, 13), (205048, 13), (205291, 13), (205582, 15),
    (205660, 13), (205744, 14), (205902, 13), (206400, 16), (206587, 17), (206671, 15), (206722, 13), (206806, 19),
    (207399, 13), (207616, 13), (207688, 14), (207847, 13), (208002, 15), (208012, 13), (208494, 13), (208522, 18),
    (208936, 19), (209124, 14), (209233, 15), (209236, 14), (209389, 13), (209412, 17), (209421, 13), (209595, 13),
    (209992, 13), (210046, 15), (210145, 16), (210196, 15), (210316, 13), (210388, 13), (210639, 13), (210685, 18),
    (210879, 13), (210880, 13), (210961, 16), (211096, 16), (211123, 15), (211653, 15), (211797, 16), (212004, 13),
    (212139, 16), (212457, 14), (212826, 17), (212880, 14), (213142, 13), (213148, 14), (213283, 14), (213390, 13),
    (213591, 18), (213637, 15), (213807, 13), (213960, 15), (214114, 13), (214158, 14), (214212, 13), (214293, 16),
    (214338, 19), (214446, 13), (214515, 13), (214650, 13), (214840, 16), (214893, 14), (215163, 19), (215164, 13),
    (215248, 13), (215616, 16), (215794, 16), (216067, 14), (216109, 13), (216147, 16), (216282, 14), (216436, 13),
    (216549, 19), (216576, 13), (216877, 14), (216900, 17), (217009, 19), (217035, 14), (217036, 14), (217108, 13),
    (217363, 13), (217435, 16), (217479, 16), (217516, 13), (217578, 13), (217738, 15), (217756, 13), (217803, 13),
    (217965, 18), (218079, 14), (218245, 22), (218254, 14), (218296, 13), (218566, 15), (218701, 15), (219196, 13),
    (219315, 13), (219387, 13), (219429, 18), (219457, 14), (219492, 14), (219522, 13), (219627, 13), (219703, 13),
    (219765, 16), (219946, 16), (220059, 14), (220081, 15), (220171, 21), (220198, 14), (220401, 16), (220602, 14),
    (221080, 18), (221274, 15), (221319, 13), (221328, 13), (221401, 13), (221481, 15), (221860, 16), (221863, 13),
    (221934, 14), (222058, 21), (222373, 13), (222628, 13), (222651, 13), (222786, 14), (222787, 13), (222789, 13),
    (222939, 15), (223588, 15), (223641, 16), (223761, 14), (223807, 14), (224013, 26), (224047, 13), (224083, 14),
    (224121, 13), (224167, 13), (224235, 13), (224239, 15), (224815, 24), (224919, 13), (225126, 13), (225190, 13),
    (225261, 13), (225297, 13), (225343, 19), (225579, 18), (225585, 18), (225586, 16), (225841, 13), (225994, 13),
    (226002, 16), (226018, 15), (226227, 15), (226296, 13), (226326, 17), (226362, 14), (226713, 21), (226755, 16),
    (226801, 17), (226827, 14), (227280, 19), (227460, 13), (227461, 15), (227488, 15), (227542, 15), (227568, 14),
    (227569, 14), (227641, 14), (228205, 13), (228619, 16), (228691, 13), (229072, 14), (229231, 13), (229350, 16),
    (229423, 14), (229915, 16), (229918, 16), (229960, 14), (230331, 19), (230368, 16), (230427, 16), (230557, 14),
    (230601, 17), (230644, 15), (230700, 14), (230736, 15), (230931, 17), (231103, 14), (231282, 15), (231534, 15),
    (231592, 22), (231858, 14), (232105, 13), (232186, 14), (232416, 13), (232417, 14), (232825, 20), (232914, 14),
    (232983, 13), (233049, 15), (233308, 13), (233320, 16), (233643, 14), (233667, 14), (233724, 13), (233895, 14),
    (234705, 17), (234832, 18), (234859, 22), (234948, 13), (234982, 24), (234985, 13), (235252, 15), (235773, 15),
    (235791, 14), (235830, 14), (236062, 14), (236190, 13), (236196, 14), (236197, 15), (236200, 13), (236232, 16),
    (236289, 14), (236362, 14), (236628, 13), (236763, 13), (236826, 19), (237034, 16), (237118, 27), (237135, 13),
    (237421, 14), (237423, 17), (237439, 14), (237486, 14), (237820, 13), (237853, 14), (237864, 14), (238234, 14),
    (238249, 13), (238384, 16), (238747, 13), (238819, 13), (238978, 18), (239070, 13), (239113, 14), (239548, 13),
    (239764, 14), (239869, 15), (239881, 15), (240040, 14), (240213, 14), (240228, 15), (240456, 17), (240528, 19),
    (240652, 17), (240763, 13), (240888, 13), (240894, 13), (241084, 14), (241299, 15), (241407, 13), (241420, 13),
    (241542, 16), (241546, 14), (241822, 14), (241957, 13), (242041, 13), (242056, 15), (242217, 15), (242391, 14),
    (242643, 13), (242715, 14), (242761, 15), (242820, 14), (242866, 13), (242923, 13), (242950, 15), (243001, 19),
    (243279, 19), (243372, 15), (243387, 14), (243444, 15), (243549, 14), (243606, 13), (243685, 18), (243850, 13),
    (243984, 13), (243985, 13), (244144, 15), (244414, 14), (244425, 14), (244489, 18), (244521, 14), (244539, 15),
    (244656, 16), (244776, 14), (244809, 17), (244810, 19), (244873, 13), (244944, 15), (244945, 15), (245262, 14),
    (245524, 13), (245685, 19), (245701, 16), (245793, 13), (245872, 18), (245910, 13), (245979, 17), (246009, 14),
    (246036, 13), (246045, 14), (246171, 13), (246396, 14), (246601, 14), (246765, 13), (246817, 15), (247054, 14),
    (247144, 14), (247171, 14), (247225, 16), (247320, 14), (247368, 15), (247378, 13), (247518, 13), (247572, 13),
    (247653, 13), (247698, 17), (247711, 18), (248053, 16), (248377, 14), (248512, 18), (248925, 16), (249033, 15),
    (249276, 16), (249331, 15), (249411, 14), (249412, 14), (249439, 14), (249555, 15), (249643, 13), (249705, 20),
    (249913, 16), (249933, 17), (250005, 13), (250014, 13), (250290, 19), (250321, 17), (250383, 17), (250491, 14),
    (250786, 17), (250884, 13), (251082, 22), (251101, 17), (251472, 13), (251752, 15), (251823, 13), (251869, 25),
    (251946, 13), (252135, 16), (252192, 15), (252234, 15), (252246, 22), (252354, 14), (252678, 15), (252730, 17),
    (252756, 13), (252864, 13), (252957, 13), (253407, 13), (253462, 13), (253615, 14), (253650, 15), (253755, 16),
    (253939, 15), (254214, 21), (254215, 14), (254431, 13), (254542, 14), (254935, 13), (255190, 15), (255474, 15),
    (255486, 14), (255522, 15), (255591, 17), (255592, 22), (255744, 18), (255745, 13), (255883, 14), (256045, 13),
    (256315, 13), (256393, 15), (256446, 14), (256609, 15), (256618, 16), (256702, 13), (256717, 15), (256728, 16),
    (256818, 14), (256852, 14), (256944, 13), (257040, 15), (257536, 14), (257580, 14), (257662, 18), (257779, 14),
    (257898, 15), (258148, 16), (258430, 13), (258507, 14), (258660, 14), (258661, 14), (258795, 13), (258796, 14),
    (258858, 16), (258993, 13), (259101, 16), (259131, 14), (259239, 19), (259291, 14), (259362, 13), (259552, 13),
    (259632, 15), (259798, 15), (259896, 13), (259968, 21), (260104, 15), (260335, 19), (260992, 15), (261010, 16),
    (261091, 13), (261103, 13), (261225, 13), (261424, 13), (261612, 14), (261751, 14), (262153, 15), (262155, 13),
    (262326, 16), (262369, 13), (262476, 20), (262684, 13), (262723, 13), (262954, 13), (262962, 13), (263179, 15),
    (263232, 13), (263367, 13), (263368, 17), (263379, 14), (263413, 20), (263449, 14), (263487, 16), (263584, 13),
    (263611, 13), (263613, 17), (263667, 13), (263736, 19), (264097, 14), (264108, 14), (264339, 14), (264340, 14),
    (264816, 15), (265123, 13), (265257, 14), (265636, 13), (265719, 13), (265720, 17), (265771, 14), (265788, 18),
    (265792, 16), (265854, 13), (265855, 16), (266121, 20), (266283, 13), (266295, 16), (266500, 14), (266583, 13),
    (266737, 17), (266808, 15), (266877, 14), (266896, 16), (266923, 17), (267058, 21), (267061, 14), (267255, 17),
    (267394, 15), (267408, 13), (267571, 14), (267736, 13), (267849, 14), (268104, 14), (268282, 13), (268438, 14),
    (268461, 13), (268596, 13), (268959, 14), (269014, 16), (269041, 17), (269094, 23), (269095, 19), (269122, 21),
    (269238, 13), (269433, 14), (269437, 15), (269524, 13), (269616, 13), (269731, 14), (269734, 15), (269823, 13),
    (269838, 13), (270226, 14), (270244, 13), (270541, 15), (271155, 15), (271624, 16), (271803, 14), (272037, 24),
    (272164, 13), (272280, 16), (272415, 14), (273144, 14), (273163, 14), (273207, 15), (273333, 16), (273342, 16),
    (273387, 15), (273699, 14), (273889, 13), (274212, 14), (274347, 15), (274410, 19), (274861, 13), (274869, 14),
    (274999, 14), (275169, 20), (275275, 16), (275350, 16), (275574, 14), (275655, 15), (275682, 21), (275842, 13),
    (275926, 14), (275949, 13), (275998, 15), (276084, 13), (276085, 13), (276384, 16), (276411, 14), (276412, 14),
    (276484, 17), (276528, 14), (276663, 16), (276787, 13), (276789, 14), (276790, 20), (276805, 15), (277014, 20),
    (277209, 13), (277230, 13), (277344, 13), (277345, 27), (277581, 13), (277615, 14), (277678, 15), (277750, 13),
    (277753, 15), (277915, 16), (278029, 16), (278506, 15), (278752, 15), (278922, 19), (278995, 13), (279000, 13),
    (279108, 16), (279130, 14), (279220, 17), (279247, 13), (279405, 13), (279894, 15), (279903, 22), (280254, 19),
    (280260, 21), (280377, 22), (280632, 14), (280773, 20), (280774, 15), (280912, 14), (281107, 13), (281422, 15),
    (281677, 14), (281835, 21), (281836, 15), (281988, 13), (282081, 15), (282117, 13), (282123, 16), (282135, 14),
    (282186, 15), (282243, 16), (282448, 15), (282637, 19), (282738, 14), (282972, 13), (282973, 20), (283095, 13),
    (283096, 22), (283132, 14), (283296, 14), (283374, 15), (283575, 14), (283864, 13), (283996, 17), (284080, 13),
    (284142, 14), (284239, 27), (284557, 13), (284593, 13), (284806, 13), (284890, 14), (284940, 13), (285043, 15),
    (285159, 13), (285691, 13), (285781, 15), (285876, 13), (286011, 17), (286491, 13), (286509, 13), (286510, 13),
    (286560, 13), (286618, 13), (286690, 13), (286884, 13), (286929, 14), (287254, 15), (287320, 16), (287436, 17),
    (287740, 17), (287749, 13), (287856, 15), (287991, 21), (288121, 15), (288153, 13), (288279, 14), (288280, 14),
    (288291, 17), (288472, 15), (288607, 14), (289009, 17), (289417, 13), (289476, 14), (289611, 13), (289785, 15),
    (289857, 16), (289909, 15), (289935, 16), (289936, 16), (290071, 14), (290385, 17), (290583, 14), (291195, 18),
    (291196, 14), (291307, 13), (291451, 13), (291465, 15), (291466, 15), (291600, 21), (291601, 13), (291663, 14),
    (291798, 19), (291799, 20), (292032, 24), (292044, 16), (292167, 14), (292357, 14), (292411, 13), (292692, 14),
    (292827, 17), (293071, 14), (293179, 16), (293625, 14), (293754, 14), (294030, 14), (294031, 21), (294105, 13),
    (294714, 18), (294888, 14), (295033, 22), (295239, 13), (295525, 13), (296067, 18), (296167, 13), (296338, 13),
    (296410, 13), (296470, 13), (296488, 13), (296535, 22), (296713, 15), (296811, 19), (296902, 14), (297283, 14),
    (297298, 15), (297361, 14), (297433, 17), (297621, 13), (297796, 16), (298162, 13), (298525, 14), (298660, 13),
    (298683, 18), (298813, 13), (298926, 13), (298930, 13), (299088, 17), (299089, 14), (299305, 16), (299505, 14),
    (299586, 17), (299659, 15), (299701, 13), (299713, 13), (299728, 14), (299856, 14), (300213, 14), (300469, 23),
    (300595, 24), (301090, 14), (301105, 13), (301266, 14), (301672, 13), (301807, 13), (301810, 17), (301818, 16),
    (301842, 18), (301846, 13), (301926, 20), (301972, 15), (301999, 15), (302302, 14), (302493, 18), (302547, 13),
    (302643, 14), (302644, 14), (302967, 15), (303096, 14), (303258, 13), (303346, 13), (303538, 14), (303588, 13),
    (303651, 13), (303763, 13), (303844, 20), (303922, 15), (304240, 14), (304276, 13), (304573, 22), (305058, 14),
    (305239, 14), (305661, 20), (305725, 20), (305814, 13), (305866, 13), (305949, 13), (305950, 22), (305968, 13),
    (306192, 13), (306193, 13), (306703, 13), (306760, 16), (306909, 13), (307003, 14), (307102, 13), (307432, 13),
    (307470, 14), (307651, 13), (307674, 16), (308380, 16), (308476, 15), (308488, 14), (308611, 14), (308692, 16),
    (309054, 13), (309189, 13), (309190, 27), (309295, 19), (309339, 13), (309370, 13), (309414, 14), (309468, 13),
    (309538, 14), (309754, 20), (309991, 16), (310014, 15), (310150, 13), (310212, 13), (310419, 13), (310554, 15),
    (310590, 14), (310872, 13), (311134, 13), (311169, 15), (311184, 21), (311287, 14), (311482, 17), (311563, 15),
    (311698, 19), (311779, 13), (311805, 16), (312006, 13), (312456, 13), (312573, 13), (312664, 13), (312708, 13),
    (312753, 21), (312754, 22), (312804, 14), (312930, 13), (312988, 18), (313065, 13), (313264, 13), (313321, 14),
    (313437, 13), (313480, 20), (313578, 14), (313579, 13), (313663, 13), (313788, 16), (314209, 13), (314482, 13),
    (314505, 15), (314641, 19), (314793, 14), (314857, 14), (314922, 17), (314928, 14), (314940, 22), (314941, 22),
    (314991, 14), (315048, 14), (315049, 13), (315364, 14), (315442, 13), (315523, 13), (315667, 13), (315669, 15),
    (315894, 14), (315901, 13), (316029, 13), (316380, 13), (316585, 14), (316828, 14), (317479, 14), (317611, 21),
    (317844, 15), (317845, 15), (317907, 13), (318042, 16), (318081, 14), (318091, 14), (318180, 14), (318216, 15),
    (318681, 15), (318816, 14), (318847, 13), (318945, 13), (318960, 14), (318988, 14), (319017, 15), (319153, 13),
    (319188, 14), (319384, 18), (319411, 16), (319689, 15), (319734, 13), (319998, 13), (320059, 18), (320140, 23),
    (320152, 18), (320548, 13), (320661, 13), (320683, 14), (320800, 13), (321066, 14), (321354, 18), (321355, 18),
    (321375, 20), (321418, 18), (321483, 14), (321583, 17), (321772, 18), (322056, 16), (322119, 16), (322185, 13),
    (322222, 16), (322327, 13), (322416, 17), (322428, 15), (322536, 15), (322581, 13), (322779, 13), (323029, 15),
    (323157, 20), (323680, 13), (323712, 15), (323758, 17), (323842, 13), (324000, 14), (324001, 14), (324172, 14),
    (324768, 13), (324837, 13), (324841, 13), (324903, 13), (325170, 13), (325242, 17), (325332, 20), (325408, 13),
    (325497, 13), (325506, 13), (325549, 13), (325633, 15), (325651, 18), (325714, 14), (325956, 22), (325972, 14),
    (326107, 17), (326430, 13), (326443, 16), (326457, 20), (326592, 15), (326785, 16), (326802, 14), (327034, 21),
    (327250, 17), (327936, 15), (328063, 18), (328171, 17), (328243, 15), (328287, 13), (328294, 14), (328330, 16),
    (328333, 18), (328414, 19), (328437, 14), (328573, 14), (328665, 13), (328737, 13), (328780, 13), (328842, 15),
    (328873, 18), (328972, 15), (329059, 13), (329221, 14), (329275, 14), (329293, 14), (329346, 14), (329590, 15),
    (329616, 16), (329814, 16), (329949, 14), (330517, 16), (330555, 17), (330673, 13), (331213, 17), (331246, 17),
    (331329, 15), (331381, 18), (331398, 13), (331464, 14), (331596, 13), (331689, 19), (332058, 27), (332082, 13),
    (332382, 15), (332613, 22), (332742, 13), (332946, 21), (333004, 20), (333400, 13), (333892, 13), (333910, 15),
    (333918, 15), (334048, 13), (334323, 16), (334324, 16), (334399, 16), (334534, 14), (334624, 14), (334647, 13),
    (334732, 13), (334848, 15), (334891, 14), (335043, 13), (335047, 14), (335241, 13), (335352, 15), (335460, 14),
    (335614, 26), (335703, 18), (335772, 13), (335839, 15), (335901, 13), (336258, 20), (336343, 15), (336352, 13),
    (336393, 15), (336484, 15), (336727, 13), (336802, 13), (336964, 13), (337078, 17), (337234, 13), (337239, 14),
    (337294, 14), (337392, 13), (337764, 13), (337774, 18), (337833, 20), (337863, 15), (337899, 13), (338094, 15),
    (338592, 16), (338700, 14), (338943, 16), (339078, 17), (339222, 14), (339229, 23), (339309, 13), (339499, 17),
    (339714, 18), (339822, 13), (339823, 13), (340237, 19), (341235, 13), (341281, 13), (341497, 13), (341859, 14),
    (341868, 15), (341913, 13), (342021, 13), (342022, 13), (342111, 15), (342144, 14), (342219, 13), (342337, 13),
    (342345, 14), (342400, 15), (342424, 16), (342559, 13), (342936, 16), (342954, 14), (343045, 13), (343129, 17),
    (343191, 18), (343224, 16), (343225, 15), (343326, 14), (343359, 14), (343360, 14), (343363, 14), (343395, 15),
    (343525, 18), (343548, 15), (343606, 14), (343642, 14), (343684, 13), (343855, 15), (344116, 14), (344287, 13),
    (344394, 14), (344424, 15), (344740, 15), (344830, 17), (345016, 13), (345153, 14), (345189, 15), (345540, 13),
    (345735, 17), (345933, 14), (346068, 16), (346369, 15), (346798, 16), (347193, 14), (347376, 13), (347619, 16),
    (347656, 19), (348013, 21), (348097, 14), (348570, 19), (348705, 14), (348780, 14), (348877, 16), (348906, 15),
    (348958, 16), (348985, 21), (349029, 13), (349120, 14), (349201, 13), (349690, 13), (350167, 15), (350203, 16),
    (350245, 13), (350356, 14), (350361, 14), (350500, 22), (350550, 14), (350649, 14), (350650, 14), (350848, 13),
    (350923, 13), (351012, 14), (351147, 20), (351418, 13), (351460, 16), (351588, 13), (351765, 14), (351822, 13),
    (351876, 17), (352101, 18), (352120, 13), (352170, 19), (352228, 18), (352930, 16), (353142, 16), (353350, 13),
    (353397, 15), (353605, 14), (353889, 16), (353890, 16), (354063, 18), (354082, 13), (354159, 14), (354160, 13),
    (354217, 13), (354531, 14), (354574, 14), (354681, 13), (354726, 15), (354790, 17), (354816, 13), (354861, 16),
    (354924, 17), (355116, 15), (355132, 14), (355386, 14), (355387, 14), (355459, 14), (355762, 19), (355918, 16),
    (355995, 15), (356026, 15), (356035, 13), (356410, 13), (357076, 15), (357096, 13), (357303, 19), (357574, 14),
    (357646, 14), (357709, 23), (357840, 14), (357967, 13), (358047, 16), (358311, 18), (358354, 15), (358626, 15),
    (358635, 14), (358708, 17), (358761, 17), (358762, 15), (358777, 13), (358861, 15), (359109, 19), (359262, 13),
    (359397, 13), (359640, 13), (359641, 13), (359920, 17), (360027, 13), (360567, 18), (360624, 16), (360721, 16),
    (360741, 13), (360856, 15), (360867, 15), (360891, 13), (360895, 17), (360964, 17), (360975, 15), (361099, 13),
    (361351, 13), (361377, 25), (361594, 13), (361647, 14), (361693, 16), (361704, 13), (361782, 20), (361783, 13),
    (361947, 13), (361948, 15), (362020, 22), (362026, 14), (362151, 21), (362242, 13), (362307, 13), (362395, 15),
    (362512, 13), (362523, 16), (362619, 13), (362754, 13), (362755, 13), (362812, 14), (362874, 15), (362893, 16),
    (362908, 13), (363009, 14), (363043, 13), (363289, 15), (363325, 17), (363864, 13), (363970, 13), (364051, 14),
    (364134, 13), (364135, 13), (364186, 13), (364203, 14), (364269, 13), (364270, 13), (364288, 13), (364582, 18),
    (364698, 18), (364699, 13), (364710, 14), (364743, 16), (364774, 13), (364836, 17), (364998, 13), (364999, 13),
    (365017, 16), (365061, 15), (365269, 13), (365311, 16), (365322, 14), (365323, 13), (365349, 13), (365418, 25),
    (365661, 15), (365670, 14), (365751, 14), (365752, 14), (365823, 13), (366052, 14), (366264, 13), (366475, 13),
    (366481, 16), (366519, 15), (366610, 13), (366697, 16), (366700, 15), (367456, 18), (367525, 13), (367653, 14),
    (367660, 13), (367848, 15), (367852, 14), (368031, 14), (368238, 13), (368239, 13), (368344, 13), (368382, 15),
    (368587, 14), (368589, 14), (368667, 16), (368803, 15), (369040, 14), (369063, 13), (369373, 13), (369639, 17),
    (369886, 14), (369927, 17), (369967, 17), (370044, 16), (370183, 14), (370197, 16), (370218, 15), (370336, 17),
    (370395, 16), (370530, 17), (370531, 13), (370612, 15), (370747, 15), (370899, 14), (371560, 15), (371578, 15),
    (371748, 17), (371784, 14), (371803, 13), (371910, 25), (372108, 14), (372114, 18), (372370, 14), (372613, 15),
    (372627, 15), (372628, 15), (372640, 18), (372712, 14), (372729, 13), (372837, 19), (373258, 14), (373284, 17),
    (373446, 20), (373531, 14), (373906, 13), (373978, 14), (373981, 13), (373989, 24), (373990, 15), (374097, 14),
    (374098, 15), (374143, 15), (374572, 14), (374800, 14), (374826, 15), (374827, 15), (375078, 13), (375601, 13),
    (375624, 13), (375678, 13), (375759, 13), (375760, 14), (376353, 16), (376660, 13), (377140, 17), (377329, 13),
    (377658, 13), (377958, 17), (378009, 13), (378037, 14), (378460, 14), (379047, 13), (379398, 16), (379522, 17),
    (379597, 14), (379732, 13), (379738, 13), (379998, 13), (380092, 15), (380172, 13), (380251, 13), (380307, 16),
    (380403, 13), (380404, 13), (380532, 17), (380538, 14), (380632, 22), (381052, 17), (381168, 13), (381271, 17),
    (381277, 13), (381375, 13), (381376, 14), (381510, 13), (381511, 16), (381547, 15), (381709, 14), (381711, 15),
    (381789, 17), (381828, 13), (381834, 14), (382078, 13), (382438, 13), (382729, 14), (382807, 13), (382891, 15),
    (383050, 18), (383355, 14), (383547, 13), (383734, 14), (383869, 13), (384291, 13), (384393, 14), (384457, 15),
    (384681, 13), (384682, 13), (384700, 17), (384763, 13), (384835, 16), (384906, 14), (384975, 14), (384994, 13),
    (385149, 16), (385159, 13), (385669, 15), (385851, 15), (385947, 14), (386083, 18), (386158, 14), (386202, 17),
    (386271, 15), (386293, 17), (386299, 15), (386380, 14), (386568, 17), (386694, 16), (386695, 15), (386742, 16),
    (386887, 14), (387193, 14), (387292, 15), (387343, 20), (387379, 22), (387382, 13), (387463, 13), (387486, 15),
    (387531, 15), (387694, 13), (387891, 13), (387921, 13), (387922, 13), (388021, 13), (388026, 16), (388108, 16),
    (388270, 14), (388800, 16), (388863, 29), (388944, 13), (388998, 13), (389151, 15), (389286, 21), (389566, 13),
    (389901, 17), (389973, 13), (390027, 14), (390295, 16), (390430, 16), (390447, 14), (390537, 16), (390645, 14),
    (390954, 14), (391242, 14), (391243, 14), (391359, 17), (391593, 14), (391995, 17), (392040, 18), (392053, 16),
    (392445, 16), (392446, 14), (392449, 14), (392763, 13), (392941, 23), (393294, 17), (393372, 13), (393429, 14),
    (393583, 13), (393672, 14), (393673, 14), (393723, 16), (393780, 15), (393781, 14), (394024, 15), (394390, 19),
    (394401, 17), (394482, 15), (394483, 15), (394663, 13), (394725, 14), (394761, 14), (394885, 15), (394903, 13),
    (395226, 15), (395392, 15), (395401, 25), (395533, 16), (395698, 13), (395713, 18), (395848, 14), (395929, 13),
    (396283, 16), (396288, 15), (396343, 13), (396462, 16), (396534, 19), (396576, 16), (396639, 13), (396669, 14),
    (396774, 16), (396813, 13), (396823, 13), (396850, 13), (396948, 13), (397072, 14), (397093, 16), (397098, 15),
    (397143, 14), (397318, 14), (397503, 15), (397504, 15), (397548, 13), (398001, 15), (398271, 16), (398278, 13),
    (398421, 14), (398466, 15), (398548, 13), (398628, 21), (398730, 15), (398773, 15), (399081, 13), (399286, 16),
    (399520, 13), (399798, 18), (399936, 19), (400215, 13), (400221, 13), (400233, 14), (400330, 15), (400341, 17),
    (400788, 17), (400917, 15), (400962, 13), (401365, 13), (401382, 14), (401386, 22), (401449, 21), (401472, 13),
    (401473, 13), (401608, 14), (401673, 16), (401953, 16), (401962, 14), (402003, 13), (402066, 14), (402274, 18),
    (402337, 13), (402409, 15), (402412, 18), (402574, 15), (402597, 13), (402726, 13), (402732, 13), (402733, 16),
    (403141, 13), (403149, 13), (403165, 16), (403336, 14), (403374, 16), (403509, 13), (403860, 13), (403902, 13),
    (404065, 15), (404238, 15), (404427, 13), (404715, 13), (404716, 16), (404788, 16), (405534, 15), (405954, 13),
    (406089, 13), (406219, 15), (406251, 15), (406378, 13), (406497, 17), (406668, 20), (407062, 16), (407107, 21),
    (407146, 13), (407478, 15), (407515, 14), (407619, 14), (407709, 14), (407748, 15), (407754, 13), (407829, 15),
    (407847, 14), (407926, 15), (408250, 15), (408429, 14), (408483, 14), (408739, 14), (409005, 15), (409216, 13),
    (409252, 13), (409599, 13), (409972, 18), (410467, 14), (411042, 13), (411219, 13), (411670, 14), (411679, 17),
    (411723, 18), (411979, 17), (412095, 16), (412129, 14), (412191, 13), (412203, 13), (412399, 25), (412654, 13),
    (412920, 14), (412939, 13), (412977, 14), (413208, 15), (413209, 15), (413266, 14), (413343, 22), (413379, 13),
    (413436, 14), (413580, 15), (413707, 16), (413839, 15), (413866, 13), (414082, 15), (414181, 15), (414265, 15),
    (414282, 20), (414435, 14), (414570, 16), (414909, 17), (414967, 13), (415000, 15), (415011, 13), (415075, 13),
    (415084, 18), (415243, 18), (416125, 14), (416217, 14), (416260, 17), (416287, 15), (416533, 16), (416695, 13),
    (416776, 13), (416911, 16), (417001, 16), (417016, 14), (417028, 15), (417096, 14), (417187, 15), (417262, 13),
    (417375, 13), (417568, 15), (417799, 14), (417810, 15), (417910, 13), (417954, 15), (418035, 15), (418041, 16),
    (418554, 14), (418690, 15), (418693, 16), (418969, 16), (419076, 15), (419188, 13), (419215, 14), (419538, 13),
    (419833, 13), (419862, 14), (419908, 19), (419967, 13), (420013, 13), (420070, 13), (420097, 16), (420148, 14),
    (420519, 17), (420534, 13), (420643, 14), (420645, 13), (420831, 14), (420832, 14), (420996, 13), (420997, 13),
    (421065, 13), (421069, 28), (421075, 13), (421131, 18), (421194, 15), (421291, 15), (421561, 15), (421645, 16),
    (421749, 14), (421804, 15), (421956, 13), (421957, 15), (422058, 19), (422091, 13), (422092, 18), (422409, 14),
    (422671, 13), (422824, 14), (422832, 13), (422940, 14), (423019, 14), (423057, 16), (423100, 13), (423126, 19),
    (423184, 15), (423192, 14), (423235, 20), (423252, 13), (423256, 13), (423319, 14), (423543, 14), (423631, 14),
    (423747, 15), (423748, 15), (423792, 13), (423885, 17), (423964, 15), (424291, 16), (424318, 15), (424360, 14),
    (424371, 14), (424372, 17), (424387, 16), (424399, 15), (424471, 13), (424515, 13), (424665, 15), (424710, 13),
    (424845, 13), (424872, 14), (425007, 17), (425521, 13), (425524, 15), (425659, 15), (425746, 13), (426072, 13),
    (426180, 15), (426423, 13), (426505, 13), (426558, 13), (426852, 17), (426901, 15), (427161, 15), (427195, 13),
    (427468, 14), (427512, 16), (427530, 16), (427716, 13), (428005, 14), (428031, 14), (428229, 14), (428422, 16),
    (428619, 16), (428935, 13), (428976, 13), (429016, 16), (429247, 20), (429339, 13), (429381, 13), (429393, 16),
    (429444, 14), (429501, 14), (429579, 14), (429628, 14), (429825, 15), (429948, 13), (430011, 17), (430138, 13),
    (430609, 13), (430627, 14), (430762, 15), (430833, 17), (431028, 16), (431086, 18), (431157, 17), (431361, 15),
    (431362, 15), (431662, 16), (431689, 15), (432333, 13), (432495, 15), (432603, 13), (432621, 19), (432633, 14),
    (432669, 16), (432738, 13), (432739, 14), (433026, 16), (433027, 16), (433030, 15), (433192, 13), (433593, 13),
    (433765, 14), (433767, 16), (433849, 13), (433876, 13), (433965, 13), (434091, 18), (434187, 13), (434650, 16),
    (434673, 14), (434808, 18), (434809, 19), (434926, 16), (435045, 17), (435217, 13), (435379, 13), (435402, 14),
    (435493, 14), (435577, 13), (435654, 15), (435807, 13), (436179, 15), (436248, 13), (436314, 16), (436378, 15),
    (436386, 13), (436509, 21), (436707, 19), (437007, 15), (438238, 13), (438250, 13), (438372, 14), (438571, 13),
    (438787, 15), (438871, 13), (439141, 13), (439300, 14), (439302, 16), (439356, 16), (439516, 13), (439591, 14),
    (439623, 13), (439753, 14), (439780, 17), (439870, 13), (440101, 13), (440109, 15), (440283, 13), (440326, 15),
    (440379, 21), (440424, 17), (440437, 15), (440559, 15), (440560, 14), (440596, 15), (440679, 13), (440758, 13),
    (440814, 17), (441460, 14), (441486, 13), (441487, 15), (441810, 13), (441963, 14), (442270, 13), (442596, 13),
    (442783, 13), (442918, 20), (443604, 13), (443884, 15), (444043, 14), (444054, 20), (444070, 15), (444208, 21),
    (444402, 14), (444528, 17), (444541, 15), (444718, 16), (444883, 13), (445207, 15), (445342, 14), (445429, 13),
    (445608, 15), (445744, 15), (445791, 14), (445936, 13), (446034, 14), (446071, 15), (446106, 13), (446161, 18),
    (446241, 13), (446242, 14), (446269, 17), (446743, 16), (446878, 16), (446985, 14), (447151, 13), (447373, 16),
    (447400, 14), (447444, 13), (447688, 14), (447714, 13), (447931, 15), (447993, 15), (448200, 15), (448302, 13),
    (448335, 13), (448660, 13), (449184, 16), (449560, 13), (450003, 15), (450180, 15), (450292, 13), (450354, 13),
    (450445, 13), (450489, 13), (450534, 13), (450642, 14), (450769, 14), (450840, 13), (450846, 17), (451261, 19),
    (451359, 13), (451495, 13), (451557, 13), (451812, 13), (452146, 15), (452316, 22), (452478, 14), (452772, 14),
    (452802, 15), (452946, 15), (452989, 13), (453073, 25), (453096, 21), (453141, 15), (453145, 14), (453223, 17),
    (453231, 14), (453339, 18), (453439, 14), (453532, 13), (453675, 14), (453682, 18), (453801, 15), (453802, 15),
    (453870, 16), (453874, 16), (453934, 13), (453936, 14), (453937, 14), (453952, 14), (454161, 13), (454377, 14),
    (454728, 14), (454747, 17), (454762, 15), (454825, 15), (454897, 13), (454978, 14), (455176, 14), (455490, 21),
    (455511, 18), (455718, 14), (455899, 14), (455931, 22), (456069, 13), (456121, 14), (456142, 13), (456255, 13),
    (456367, 14), (456553, 15), (456597, 14), (456690, 16), (457123, 13), (457176, 15), (457177, 15), (457401, 19),
    (457470, 13), (457515, 15), (457524, 14), (457677, 13), (457812, 13), (457822, 13), (457840, 21), (458130, 13),
    (458569, 16), (458847, 14), (458982, 13), (459135, 14), (459228, 15), (459553, 13), (459766, 17), (459837, 13),
    (459885, 13), (460414, 16), (461002, 13), (461011, 13), (461034, 15), (461143, 16), (461308, 13), (461386, 14),
    (461424, 17), (461781, 14), (462087, 19), (462190, 14), (462306, 15), (462703, 13), (462838, 13), (462928, 15),
    (463023, 15), (463158, 14), (463251, 14), (463476, 13), (463656, 18), (463707, 17), (463764, 13), (463765, 13),
    (463833, 19), (463837, 13), (463888, 14), (464076, 15), (464166, 13), (464167, 13), (464896, 13), (465268, 16),
    (465291, 13), (465426, 13), (465427, 15), (465438, 13), (465474, 13), (465940, 13), (466156, 14), (466354, 17),
    (466564, 13), (466623, 13), (466797, 14), (466932, 23), (467074, 13), (467082, 13), (467083, 14), (467218, 19),
    (467455, 15), (467478, 13), (467730, 13), (468054, 13), (468342, 16), (468343, 27), (468454, 13), (468459, 13),
    (468612, 14), (468751, 17), (468810, 26), (468945, 14), (468946, 14), (469179, 20), (469191, 17), (469314, 16),
    (469686, 13), (469839, 14), (470091, 13), (470199, 25), (470326, 14), (470719, 13), (470728, 13), (470901, 14),
    (471144, 16), (471177, 15), (471178, 17), (471495, 15), (471691, 13), (471829, 13), (471861, 15), (472026, 14),
    (472035, 13), (472161, 15), (472180, 20), (472321, 20), (472386, 14), (472428, 19), (472756, 19), (472779, 20),
    (472914, 21), (472915, 21), (473131, 13), (473314, 13), (473620, 15), (473682, 13), (474049, 15), (474093, 13),
    (474292, 19), (474768, 14), (475194, 13), (475266, 14), (475309, 13), (475336, 16), (475401, 15), (475582, 14),
    (475672, 21), (475807, 13), (475825, 15), (475830, 24), (475938, 14), (475960, 13), (476050, 15), (476073, 15),
    (476077, 13), (476235, 15), (476236, 15), (476311, 14), (476424, 16), (476452, 25), (476617, 22), (476652, 13),
    (476848, 13), (476875, 18), (477207, 13), (477742, 15), (478012, 22), (478147, 13), (478237, 15), (478264, 14),
    (478413, 13), (478587, 13), (478665, 17), (478722, 15), (478819, 13), (478882, 14), (478957, 14), (478993, 13),
    (479047, 13), (479119, 14), (479146, 14), (479278, 14), (479449, 15), (479583, 14), (479640, 13), (479790, 13),
    (479791, 24), (480249, 15), (480493, 13), (480694, 13), (480735, 14), (480910, 13), (481005, 14), (481140, 14),
    (481387, 15), (481423, 13), (481458, 20), (481720, 14), (481873, 24), (481881, 13), (481962, 13), (482106, 14),
    (482175, 13), (482205, 14), (482241, 15), (482305, 15), (482521, 14), (482592, 16), (482611, 17), (482961, 21),
    (483013, 13), (483159, 15), (483178, 18), (483339, 14), (483340, 13), (483436, 13), (483447, 13), (483448, 13),
    (483520, 14), (483564, 13), (483850, 13), (484150, 17), (484362, 16), (484570, 18), (484714, 17), (484798, 13),
    (484821, 13), (485229, 17), (485623, 14), (485707, 15), (485758, 15), (485901, 13), (485946, 15), (486201, 18),
    (486210, 14), (486244, 23), (486480, 15), (486486, 14), (486517, 13), (486579, 18), (486615, 15), (486685, 16),
    (487054, 13), (487278, 13), (487359, 14), (487566, 16), (487701, 14), (487981, 18), (488019, 14), (488281, 13),
    (488295, 14), (488296, 16), (488331, 13), (488388, 13), (488431, 13), (488442, 15), (488677, 18), (488710, 15),
    (488845, 14), (488952, 14), (489060, 19), (489153, 18), (489187, 16), (489241, 13), (489603, 14), (489720, 14),
    (489811, 13), (489855, 15), (489900, 13), (489901, 14), (489951, 13), (490008, 15), (490009, 15), (490135, 14),
    (490410, 13), (490411, 13), (490584, 14), (490810, 13), (490827, 13), (491356, 13), (491629, 13), (491670, 13),
    (491787, 20), (491788, 14), (491940, 13), (492004, 15), (492069, 13), (492138, 15), (492642, 16), (492814, 13),
    (493014, 13), (493041, 13), (493078, 13), (493140, 16), (493527, 15), (493543, 16), (493948, 14), (493975, 16),
    (494266, 14), (494428, 14), (494542, 14), (494626, 18), (494703, 13), (494758, 28), (494991, 14), (495054, 15),
    (495189, 14), (495327, 13), (495355, 17), (495490, 13), (495558, 15), (495828, 13), (495963, 13), (496092, 18),
    (496164, 15), (496335, 14), (496693, 13), (496836, 13), (496881, 15), (497287, 16), (497299, 14), (497421, 19),
    (497496, 14), (497808, 14), (497920, 14), (498096, 18), (498213, 15), (498270, 13), (498351, 17), (498522, 13),
    (498565, 16), (498636, 13), (498637, 13), (498640, 13), (498676, 13), (498802, 16), (498829, 13), (498919, 14),
    (499158, 14), (499203, 14), (499369, 21), (499428, 14), (499486, 16), (499563, 14), (499575, 13), (499683, 26),
    (499863, 15), (499887, 16), (499888, 16), (500304, 15), (500509, 13), (500535, 14), (501012, 13), (501147, 13),
    (501148, 17), (501319, 18), (501915, 15), (501984, 25), (502050, 18), (502317, 17), (502479, 15), (502555, 13),
    (502644, 17), (502780, 15), (502798, 15), (503119, 22), (503247, 14), (503451, 13), (503590, 20), (503604, 17),
    (503739, 13), (503932, 16), (504369, 18), (504397, 14), (504481, 13), (504666, 13), (505120, 13), (505155, 13),
    (505210, 22), (505290, 13), (505318, 16), (505434, 14), (505477, 14), (505480, 16), (505812, 18), (505884, 16),
    (505927, 13), (506020, 16), (506034, 15), (506119, 14), (506124, 13), (506125, 13), (506200, 18), (506341, 18),
    (506422, 20), (506449, 14), (506737, 17), (506898, 17), (506980, 13), (507351, 13), (507664, 16), (507702, 13),
    (507709, 16), (508071, 13), (508125, 14), (508233, 16), (508387, 15), (508476, 15), (508609, 17), (508611, 13),
    (508635, 13), (508836, 13), (508882, 18), (509205, 19), (509457, 15), (509494, 23), (509529, 15), (509760, 13),
    (509818, 13), (510138, 14), (510151, 14), (510310, 15), (510409, 13), (510493, 14), (510547, 13), (510606, 15),
    (511065, 13), (511195, 13), (511312, 13), (511354, 13), (511365, 16), (511392, 15), (511771, 15), (511794, 15),
    (511851, 21), (511879, 13), (512038, 19), (512194, 17), (512254, 15), (512272, 13), (512353, 13), (512607, 13),
    (512731, 13), (512823, 14), (512851, 13), (512923, 14), (512985, 14), (512986, 14), (513048, 14), (513324, 14),
    (513405, 15), (513426, 16), (513540, 19), (513631, 15), (513777, 16), (513874, 13), (514225, 14), (514381, 13),
    (514632, 18), (514674, 15), (514737, 17), (514872, 13), (514921, 15), (515010, 13), (515118, 13), (515847, 14),
    (516090, 13), (516172, 20), (516226, 13), (516325, 13), (516376, 14), (516450, 14), (516456, 14), (516889, 14),
    (516969, 15), (517105, 18), (517384, 17), (518034, 19), (518277, 17), (518382, 16), (518428, 13), (518602, 18),
    (518815, 13), (518934, 13), (519006, 13), (519052, 14), (519168, 16), (519258, 16), (519291, 18), (519366, 14),
    (519412, 16), (519480, 13), (519492, 14), (519547, 15), (519571, 16), (519706, 13), (520164, 13), (520192, 13),
    (520338, 13), (520357, 14), (520371, 13), (520372, 14), (520506, 13), (520507, 15), (520510, 16), (520542, 13),
    (520588, 18), (520672, 15), (520824, 13), (521136, 14), (521247, 13), (521355, 22), (521434, 13), (521472, 14),
    (521541, 13), (521571, 15), (521607, 13), (521752, 16), (521887, 14), (521958, 13), (521977, 20), (522000, 21),
    (522046, 15), (522163, 13), (522207, 13), (522687, 14), (522733, 14), (522756, 14), (522787, 14), (522937, 17),
    (523080, 15), (523125, 13), (523216, 16), (523864, 14), (523945, 14), (524475, 19), (524487, 13), (524595, 15),
    (524989, 17), (525163, 14), (525244, 15), (525403, 17), (525576, 24), (525802, 13), (525889, 14), (525945, 14),
    (526024, 14), (526053, 13), (526123, 16), (526131, 18), (526132, 14), (526176, 15), (526267, 15), (526504, 13),
    (527314, 14), (527391, 13), (527392, 13), (527431, 13), (527503, 18), (527796, 13), (527800, 13), (527859, 13),
    (527994, 13), (527995, 13), (528159, 14), (528240, 15), (528294, 13), (528363, 13), (528912, 17), (528969, 15),
    (529023, 13), (529375, 14), (530104, 13), (530226, 13), (530230, 16), (530740, 17), (530752, 15), (530878, 17),
    (530910, 13), (531018, 14), (531036, 14), (531037, 14), (531084, 13), (531229, 13), (531364, 13), (531370, 13),
  ]

/-- KERNEL RECEIPT (LEVEL 12, THE KILL COLUMNS): the table lists the search result of every class below 3 ^ 12 (4096 modular searches from column 13, cut at the first digit 2). -/
theorem kills_twelve : (classesOf 12).map (fun r => (r, R15D.killFrom r 13 27)) = killsTwelve := by
  decide

/-- KERNEL RECEIPT: the entries at the cap 40 are the paid classes 0, 1 and 4 only; every other class has its first digit 2 at or after column 13 in a column at most 39. -/
theorem kills_twelve_cap :
    (killsTwelve.all (fun rc => decide (rc.2 < 40 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- KERNEL RECEIPT: every entry other than the paid classes lies in a column at most 3 · D + 3, where D is the digit count of its class (the fuelled counter `R4A.Dfuel 12`, which is `R4A.D` below 3 ^ 12). -/
theorem kills_twelve_bound :
    (killsTwelve.all (fun rc => decide (rc.2 ≤ 3 * R4A.Dfuel 12 rc.1 + 3 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- KERNEL RECEIPT: every entry other than the paid classes lies at or before column 36. -/
theorem kills_twelve_max :
    (killsTwelve.all (fun rc => decide (rc.2 ≤ 36 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- KERNEL RECEIPT: the only entry at column 36 or beyond it, other than the paid entries at the cap, is the class 124984. -/
theorem kills_twelve_maximiser :
    (killsTwelve.all (fun rc => decide (rc.1 = 124984 ∨ rc.2 < 36 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- THE QUIET EXPONENTS BELOW 3 ^ 12: the exponents K < 3 ^ 12 whose power 4 ^ K has no ternary digit 2 are exactly 0, 1 and 4 (the paid exponents).  A quiet exponent K < 3 ^ 12 is a member of level 13 of the survivor tree (`R1C.quiet_surv_mod`: its residue modulo 3 ^ 12, which is K itself), hence a class of the table, and it passes every modular test; the receipt leaves 0, 1 and 4 only. -/
theorem quiet_below_three_pow_twelve : ∀ K, K < 3 ^ 12 → (R1D.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  quiet_of_mod_filter 12 40 R11B.mem_twelve quiet_twelve_mod

/-- CONSISTENCY RECEIPT: the kill table of level 12 gives the same quiet set (`quiet_of_kill_table` with `kills_twelve_cap`). -/
theorem quiet_below_three_pow_twelve_table : ∀ K, K < 3 ^ 12 → (R1D.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  quiet_of_kill_table 12 27 R11B.mem_twelve killsTwelve kills_twelve
    (R15D.all_decide_imp (fun rc => rc.2 < 40 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsTwelve kills_twelve_cap)

/-- The same statement in the vocabulary of the quiet tree (`R1C.quiet` of r1c_tree_gate.lean is the same predicate as `R1D.quiet`). -/
theorem quiet_tree_below_three_pow_twelve : ∀ K, K < 3 ^ 12 → (R1C.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  fun K hK => Iff.rfl.trans (quiet_below_three_pow_twelve K hK)

/-- The same statement in the survivor tree: for 1 ≤ K < 3 ^ 12, K is a member of its own level 2 · K (`R1C.quiet_iff_surv`) exactly when K is 1 or 4. -/
theorem surv_below_three_pow_twelve : ∀ K, 1 ≤ K → K < 3 ^ 12 → (K ∈ surv (2 * K) ↔ K = 1 ∨ K = 4) := by
  intro K hK hKlt
  have h1 : R1C.quiet (4 ^ K) ↔ K ∈ surv (2 * K) := R1C.quiet_iff_surv K hK
  have h2 : R1C.quiet (4 ^ K) ↔ (K = 0 ∨ K = 1 ∨ K = 4) :=
    Iff.rfl.trans (quiet_below_three_pow_twelve K hKlt)
  rw [← h1, h2]
  constructor
  · rintro (rfl | rfl | rfl)
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- THE GATE BELOW 3 ^ 12: every exponent 5 ≤ K < 3 ^ 12 owns a column of 4 ^ K carrying the digit 2. -/
theorem gate_below_three_pow_twelve : ∀ K, 5 ≤ K → K < 3 ^ 12 → ∃ p, d p (4 ^ K) = 2 := by
  intro K hK5 hK
  have h : ¬ R1D.quiet (4 ^ K) := by
    intro hq
    rcases (quiet_below_three_pow_twelve K hK).mp hq with h | h | h <;> omega
  exact (R1C.not_quiet_iff (4 ^ K)).mp h

/-- The gate form: no exponent 5 ≤ K < 3 ^ 12 is quiet. -/
theorem not_quiet_below_three_pow_twelve : ∀ K, 5 ≤ K → K < 3 ^ 12 → ¬ R1D.quiet (4 ^ K) := by
  intro K hK5 hK hq
  rcases (quiet_below_three_pow_twelve K hK).mp hq with h | h | h <;> omega

/-- THE SHADOWS BELOW 3 ^ 12 (`R4D.Shadow` of r4d_element.lean is the quietness of the power): the shadows below 3 ^ 12 are exactly 0, 1 and 4. -/
theorem shadow_below_three_pow_twelve : ∀ K, K < 3 ^ 12 → (R4D.Shadow K ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  fun K hK => Iff.rfl.trans (quiet_below_three_pow_twelve K hK)

/-- THE CANTORIAN POWERS BELOW 3 ^ 12: the Cantorian exponents of the monolith (`R14B.CantorianPower`) below 3 ^ 12 are exactly 0, 1 and 4 (`R14B.cantorian_iff_shadow`). -/
theorem cantorian_below_three_pow_twelve : ∀ m, m < 3 ^ 12 → (R14B.CantorianPower m ↔ m = 0 ∨ m = 1 ∨ m = 4) :=
  fun m hm => (R14B.cantorian_iff_shadow m).trans (shadow_below_three_pow_twelve m hm)

/-- THE MONOLITH'S STATEMENT BELOW THE NEW BASE: for every n ≥ 9 with n / 2 < 3 ^ 12 the power 2 ^ n carries a ternary digit 2.  An odd n is loud (`R1D.odd_loud`); an even n is the power 4 ^ (n / 2) with n / 2 ≥ 5 (`R1D.two_pow_even`).  The form with the hypothesis 2 ^ n < 3 ^ 12 (the corollary below) is weaker: it stops at n = 19, whereas n / 2 < 3 ^ 12 covers every even n with n / 2 below the base. -/
theorem erdos_receipt_twelve : ∀ n, 9 ≤ n → n / 2 < 3 ^ 12 → R1D.noTernaryTwo (2 ^ n) = false := by
  intro n hn hK
  by_cases hodd : n % 2 = 1
  · exact R1D.odd_loud n hodd
  · have heven : n % 2 = 0 := by omega
    have hK5 : 5 ≤ n / 2 := by omega
    obtain ⟨p, hp⟩ := gate_below_three_pow_twelve (n / 2) hK5 hK
    apply (R1D.noTernaryTwo_false_iff (2 ^ n)).mpr
    refine ⟨p, ?_⟩
    rw [R1D.two_pow_even n heven]
    exact hp

/-- The weaker form of the research note: for every n ≥ 9 with 2 ^ n < 3 ^ 12 the power 2 ^ n is loud (this hypothesis stops at n = 19, since 2 ^ 20 > 3 ^ 12). -/
theorem erdos_receipt_twelve_literal : ∀ n, 9 ≤ n → 2 ^ n < 3 ^ 12 → R1D.noTernaryTwo (2 ^ n) = false := by
  intro n hn hlt
  have h3 : (3 : Nat) ^ 12 = 531441 := by decide
  have hpow : 531441 < (2 : Nat) ^ 20 := by decide
  refine erdos_receipt_twelve n hn ?_
  rw [h3]
  rw [h3] at hlt
  apply Classical.byContradiction
  intro hcon
  have hn' : 20 ≤ n := by omega
  have hle : 2 ^ 20 ≤ 2 ^ n :=
    Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < (2 : Nat))) (Nat.pow_dvd_pow 2 hn')
  omega

/-- THE KILL COLUMN BELOW 3 ^ 12 IS AT MOST 36.  A class of level 13 with kill column c has c at most the entry of its row of the table (`kill_le_entry`), and the entry is at most 36 unless the class is paid (a paid class has no kill column); an exponent that is not a class of the level has its first digit 2 at a column at most 12 (`R11B.fire_row_of_table`). -/
theorem kill_column_max_twelve_all : ∀ K, K < 3 ^ 12 → ∀ c, R4A.killColumn K = some c → c ≤ 36 :=
  kill_max_of_table 12 27 36 R11B.mem_twelve killsTwelve kills_twelve
    (R15D.all_decide_imp (fun rc => rc.2 < 40 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsTwelve kills_twelve_cap)
    (R15D.all_decide_imp (fun rc => rc.2 ≤ 36 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsTwelve kills_twelve_max)
    (by decide)

/-- The form with the hypothesis 5 ≤ K (the kill column bound named in the statement). -/
theorem kill_column_max_twelve : ∀ K c, 5 ≤ K → K < 3 ^ 12 → R4A.killColumn K = some c → c ≤ 36 :=
  fun K c _ hK hc => kill_column_max_twelve_all K hK c hc

/-- THE MAXIMISER OF THE KILL COLUMN BELOW 3 ^ 12: K = 124984 has kill column 36 (`R7C.kill_124984`) and it lies below 3 ^ 12. -/
theorem maximiser_twelve : R4A.killColumn 124984 = some 36 ∧ 124984 < 3 ^ 12 :=
  ⟨R7C.kill_124984, by decide⟩

/-- The maximiser is unique below 3 ^ 12. -/
theorem maximiser_twelve_unique : ∀ K, K < 3 ^ 12 → R4A.killColumn K = some 36 → K = 124984 :=
  maximiser_of_table 12 27 36 124984 R11B.mem_twelve killsTwelve kills_twelve
    (R15D.all_decide_imp (fun rc => rc.2 < 40 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsTwelve kills_twelve_cap)
    (R15D.all_decide_imp (fun rc => rc.1 = 124984 ∨ rc.2 < 36 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsTwelve kills_twelve_maximiser)
    (by decide)

/-- THE KILL BOUND BELOW 3 ^ 12: every exponent 5 ≤ K < 3 ^ 12 has a digit 2 in a column at most 3 · D(K) + 3 (the candidate kill bound `R7C.KillBound5` below the new base).  A class of the level reads its row of the table (`R4A.D_fuel`: the digit count is the fuelled counter at fuel 12); an exponent below 501 is covered by the receipt of round 7 (`R7C.kill_bound5_501`); an exponent 501 ≤ K that is not a class of the level has its first digit 2 at a column at most 12 ≤ 21 = 3 · 6 + 3 ≤ 3 · D(K) + 3 (D is monotone and D 501 = 6). -/
theorem kill_bound5_below_three_pow_twelve : ∀ K, 5 ≤ K → K < 3 ^ 12 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2 :=
  kill_bound_of_table 12 27 R11B.mem_twelve killsTwelve kills_twelve
    (R15D.all_decide_imp (fun rc => rc.2 < 40 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsTwelve kills_twelve_cap)
    (R15D.all_decide_imp (fun rc => rc.2 ≤ 3 * R4A.Dfuel 12 rc.1 + 3 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsTwelve kills_twelve_bound)
    (by decide)

/-- REFUTED FORM: the kill bound cannot be sharpened to 3 · D(K) + 2 below 3 ^ 12.  The kill column of K = 567 is 21 (`R7C.kill_567`) and 3 · D(567) + 2 = 20, so no column at most 3 · D(K) + 2 carries the digit 2 of 4 ^ 567; 567 is the smallest counterexample (the other one below 3 ^ 12 is K = 124984 with the kill column 36 = 3 · 11 + 3). -/
theorem kill_bound_3D2_below_three_pow_twelve_refuted :
    ¬ (∀ K, 5 ≤ K → K < 3 ^ 12 → ∃ p, p ≤ 3 * R4A.D K + 2 ∧ d p (4 ^ K) = 2) := by
  intro h
  obtain ⟨p, hp, hdp⟩ := h 567 (by decide) (by decide)
  obtain ⟨_, _, hlow⟩ := R4A.killColumn_some 567 21 R7C.kill_567
  have hge : 21 ≤ p := Nat.not_lt.mp fun hlt => hlow p hlt hdp
  rw [R7C.record_567.2.2] at hp
  omega

/-- NO ADJACENT QUIET POWERS BELOW 3 ^ 12: the receipt of the adjacent-shadow seat (rA15d_adjacent.lean), restated in the numbering of this file.  The 233 = fib 13 adjacent pairs of the classes below 3 ^ 12 are the list `R15D.pairsThirteen`; one member of every pair other than the paid pair has its first digit 2 at a column at most 23. -/
theorem no_adjacent_below_three_pow_twelve : ∀ K, 1 ≤ K → K < 3 ^ 12 →
    ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1))) :=
  R15D.no_adjacent_below_three_pow_twelve


/-! ### Level 13: the exponents below 3 ^ 13 = 1594323 -/

/-- The kill column table of the classes below 3 ^ 13: for every class r of the table the entry (r, c), where c is the first column at or after 14 (the first column the table leaves open) at which the power 4 ^ r carries the digit 2, searched through column 42; the cap 43 marks a class without a digit 2 in the columns 14..42.  The literal is produced by `../scripts/r18b_check.py --gen`. -/
def killsThirteen : List (Nat × Nat) :=
[
    (0, 43), (1, 43), (4, 43), (166, 15), (432, 14), (567, 21), (822, 15), (939, 15),
    (1668, 16), (1741, 14), (2623, 15), (3415, 15), (3438, 14), (3843, 14), (4060, 17), (4332, 15),
    (4483, 14), (4692, 15), (4698, 14), (4888, 14), (4968, 14), (5103, 14), (5211, 15), (5346, 14),
    (5347, 14), (5755, 19), (5761, 14), (6447, 14), (6597, 14), (6601, 14), (6655, 15), (6681, 15),
    (6886, 19), (7057, 19), (7300, 14), (7398, 14), (7399, 14), (7410, 18), (7726, 16), (7732, 18),
    (7788, 20), (7789, 19), (8013, 14), (8229, 15), (8325, 14), (8460, 16), (8461, 17), (8518, 17),
    (9031, 16), (9597, 17), (9757, 15), (9840, 14), (9841, 14), (9892, 21), (9975, 17), (9976, 15),
    (10416, 14), (10704, 16), (10947, 16), (11182, 15), (11322, 15), (11376, 15), (11457, 15), (12225, 16),
    (12322, 17), (12403, 20), (12406, 14), (12429, 15), (12729, 27), (13080, 16), (13215, 14), (13216, 17),
    (13231, 17), (13315, 14), (13366, 14), (13558, 15), (13944, 16), (14223, 16), (14293, 15), (14295, 14),
    (14688, 17), (14769, 18), (15079, 14), (15276, 17), (15309, 16), (15345, 18), (15556, 15), (15589, 15),
    (15750, 16), (15889, 16), (15924, 16), (16318, 16), (16453, 14), (17284, 14), (17328, 16), (17463, 16),
    (17508, 16), (17509, 19), (18192, 17), (18319, 18), (18333, 14), (18418, 19), (18543, 15), (18739, 18),
    (19237, 15), (19549, 14), (19612, 17), (19677, 14), (19695, 21), (19746, 17), (20413, 17), (20532, 15),
    (20649, 19), (20686, 14), (20784, 14), (21135, 14), (21151, 15), (21307, 15), (21384, 17), (21556, 14),
    (22366, 18), (23035, 15), (23043, 18), (23098, 16), (23356, 17), (23571, 14), (23715, 16), (24444, 14),
    (24753, 19), (24796, 18), (25444, 15), (25821, 18), (26109, 15), (26284, 15), (26488, 17), (26811, 15),
    (26874, 15), (27388, 14), (27496, 15), (27534, 14), (28755, 14), (28756, 14), (29524, 15), (29659, 14),
    (29997, 15), (30163, 15), (30252, 15), (30387, 14), (30388, 14), (31347, 23), (31557, 16), (31864, 15),
    (31999, 14), (32005, 14), (32089, 20), (32265, 14), (32400, 20), (33085, 14), (33088, 14), (33192, 15),
    (33400, 17), (33492, 19), (33538, 14), (33597, 14), (33627, 14), (33628, 14), (33727, 16), (33949, 23),
    (34569, 14), (34704, 15), (35272, 21), (35310, 14), (36444, 19), (36490, 14), (36948, 14), (37011, 14),
    (37146, 16), (37191, 18), (37368, 15), (37503, 16), (37693, 14), (37701, 14), (38152, 18), (38155, 15),
    (38920, 19), (39078, 14), (39378, 14), (39487, 19), (39753, 14), (39862, 17), (39888, 15), (39889, 15),
    (40188, 15), (40288, 14), (40467, 14), (40656, 16), (40818, 15), (41239, 17), (41404, 14), (41635, 15),
    (41989, 14), (41994, 15), (42310, 15), (42519, 14), (42529, 17), (42618, 17), (42654, 20), (42804, 14),
    (42849, 16), (42934, 16), (43051, 15), (43209, 14), (43707, 19), (43933, 15), (43977, 15), (43984, 16),
    (44181, 20), (44436, 19), (44479, 14), (44713, 14), (44911, 14), (44992, 15), (45792, 16), (45921, 14),
    (45927, 18), (46047, 21), (46441, 17), (46614, 14), (46623, 27), (46660, 16), (46668, 14), (46936, 15),
    (46974, 18), (47071, 18), (47178, 15), (47179, 20), (47709, 14), (47979, 23), (47980, 17), (48114, 14),
    (48115, 14), (48150, 16), (48196, 15), (48303, 16), (49149, 15), (49654, 17), (49680, 16), (49944, 17),
    (50313, 14), (50314, 14), (50341, 15), (50395, 15), (51472, 14), (51660, 18), (51795, 16), (51957, 14),
    (52276, 20), (52771, 23), (52852, 15), (53325, 15), (53410, 18), (53415, 15), (53460, 14), (53497, 14),
    (53535, 17), (53632, 14), (54922, 20), (55039, 15), (55269, 22), (55270, 15), (55305, 16), (55836, 14),
    (55902, 15), (56520, 17), (56577, 16), (56925, 14), (57376, 15), (57385, 18), (57712, 16), (57897, 14),
    (57909, 16), (58360, 15), (58644, 17), (58645, 16), (58914, 14), (58972, 15), (59043, 14), (59050, 14),
    (59215, 16), (59413, 14), (59481, 17), (59545, 14), (59572, 16), (59616, 15), (59679, 15), (59788, 19),
    (60141, 14), (60274, 17), (60292, 16), (60339, 14), (60781, 17), (60790, 14), (61087, 26), (61237, 15),
    (62239, 14), (62482, 15), (62707, 14), (62802, 15), (62968, 14), (63274, 16), (63309, 21), (63381, 19),
    (63516, 15), (63937, 17), (64909, 17), (64921, 16), (65496, 19), (65539, 14), (66132, 15), (66297, 15),
    (66351, 15), (66402, 17), (66459, 18), (66537, 15), (66702, 14), (66771, 14), (66781, 17), (67278, 14),
    (67342, 15), (67392, 18), (67455, 16), (68530, 15), (68554, 17), (68806, 15), (68889, 14), (68890, 14),
    (68958, 14), (68962, 15), (69024, 15), (69025, 19), (69337, 20), (69453, 14), (69498, 17), (69618, 14),
    (69907, 15), (70066, 16), (70093, 17), (70173, 20), (70177, 14), (70416, 16), (70425, 23), (70506, 16),
    (70564, 16), (70713, 14), (70906, 16), (71227, 17), (71452, 15), (72184, 15), (72211, 14), (72265, 16),
    (72292, 18), (72766, 15), (72858, 14), (72901, 15), (73143, 16), (73344, 14), (73422, 14), (73639, 16),
    (73711, 19), (73954, 14), (74128, 14), (74605, 14), (74641, 16), (74676, 14), (74682, 19), (74799, 14),
    (75150, 15), (75285, 26), (75334, 15), (75583, 14), (75609, 20), (75654, 14), (75810, 16), (75844, 14),
    (76260, 15), (76734, 15), (78039, 14), (78043, 14), (78201, 14), (78309, 16), (78733, 14), (79246, 19),
    (79462, 16), (79570, 28), (79581, 21), (79582, 19), (79705, 16), (80356, 14), (80389, 19), (80923, 14),
    (81001, 15), (81085, 14), (81108, 15), (81514, 18), (81648, 15), (81649, 16), (81711, 14), (81846, 16),
    (81984, 14), (82084, 14), (82144, 16), (82651, 14), (82713, 15), (82749, 18), (82957, 15), (83188, 25),
    (83845, 15), (83863, 18), (84465, 16), (84577, 16), (84604, 15), (84847, 16), (85179, 15), (85459, 16),
    (85989, 14), (86143, 18), (86220, 17), (86221, 17), (86232, 14), (86385, 15), (86589, 14), (86950, 18),
    (87166, 17), (87516, 15), (88110, 19), (88302, 15), (88572, 16), (88573, 16), (88641, 14), (88645, 16),
    (88707, 14), (88708, 14), (88974, 14), (89136, 19), (89310, 14), (89353, 15), (89436, 14), (89730, 15),
    (89911, 18), (90234, 23), (90261, 14), (90702, 20), (91291, 17), (91449, 15), (91450, 22), (91642, 14),
    (91740, 14), (91894, 16), (92091, 14), (92286, 17), (92290, 14), (92469, 15), (92587, 16), (92676, 14),
    (92857, 16), (93150, 17), (93420, 14), (93637, 14), (93906, 16), (94041, 15), (94366, 15), (94477, 14),
    (95266, 22), (95268, 14), (95886, 14), (95997, 14), (95998, 15), (96016, 17), (96151, 20), (96546, 14),
    (97200, 20), (97201, 14), (97518, 14), (98128, 16), (98184, 14), (98203, 14), (98427, 14), (98478, 18),
    (98652, 16), (98847, 17), (98929, 16), (99045, 16), (99145, 15), (99237, 21), (99238, 17), (99264, 14),
    (99265, 17), (99337, 15), (99388, 15), (99507, 15), (99516, 16), (99576, 14), (99580, 14), (100062, 14),
    (100197, 14), (100198, 14), (100453, 14), (100606, 20), (100768, 15), (101196, 15), (101359, 18), (101827, 15),
    (101853, 16), (101983, 15), (102258, 17), (102259, 17), (102396, 21), (102747, 15), (102756, 19), (102829, 15),
    (102882, 15), (103113, 17), (103176, 16), (103221, 16), (103383, 15), (103485, 14), (103518, 16), (103528, 14),
    (103626, 14), (103627, 21), (103765, 16), (103836, 15), (104530, 15), (104553, 16), (104689, 15), (104970, 15),
    (105039, 14), (105096, 17), (105259, 15), (105301, 17), (105472, 14), (105490, 14), (105543, 15), (105825, 14),
    (105826, 14), (105948, 16), (105949, 18), (105985, 15), (106708, 15), (106995, 14), (107014, 16), (107130, 16),
    (107743, 20), (108409, 19), (109182, 14), (109344, 14), (109470, 14), (109737, 14), (109872, 17), (109873, 19),
    (110107, 14), (110173, 14), (110593, 20), (110997, 16), (111006, 17), (111180, 15), (111325, 14), (111460, 16),
    (111646, 14), (112464, 16), (112503, 14), (112710, 22), (112762, 15), (112780, 14), (113184, 14), (113238, 14),
    (113760, 14), (114165, 14), (114319, 16), (115210, 18), (115392, 16), (115680, 16), (115797, 15), (115905, 15),
    (115924, 15), (116425, 14), (116434, 18), (116478, 15), (116958, 14), (117201, 17), (117397, 17), (117535, 17),
    (117732, 14), (117867, 15), (118027, 14), (118485, 16), (118620, 18), (118837, 21), (118920, 17), (119326, 14),
    (119566, 15), (119664, 17), (119799, 14), (119998, 18), (120136, 16), (120151, 14), (120214, 15), (120286, 14),
    (120649, 19), (120900, 14), (121042, 18), (121531, 15), (122017, 16), (122512, 14), (122913, 19), (123066, 20),
    (123322, 14), (123718, 14), (123853, 18), (124293, 14), (124695, 14), (124753, 16), (124779, 16), (124984, 36),
    (125400, 19), (126111, 21), (126391, 15), (126400, 14), (126504, 18), (126697, 14), (126775, 14), (127164, 17),
    (127587, 16), (127668, 14), (127881, 15), (127947, 19), (128011, 15), (128092, 16), (128227, 17), (128298, 15),
    (128317, 16), (128514, 15), (128578, 18), (128802, 23), (128803, 23), (128865, 21), (128884, 14), (129142, 15),
    (129153, 22), (129154, 17), (129226, 15), (129270, 15), (129613, 19), (129762, 15), (130068, 14), (130323, 14),
    (130935, 16), (131233, 18), (131341, 15), (131545, 16), (131607, 15), (132042, 16), (132043, 16), (132148, 22),
    (132285, 20), (132607, 17), (132760, 14), (132844, 18), (132867, 14), (132984, 21), (133687, 14), (134002, 15),
    (134022, 19), (134094, 17), (134137, 15), (134140, 16), (134148, 15), (134335, 17), (134766, 14), (134947, 14),
    (135715, 16), (135783, 15), (135918, 14), (136116, 17), (136174, 16), (136333, 14), (136533, 14), (136641, 15),
    (137376, 16), (137781, 20), (137793, 16), (137794, 14), (138217, 17), (138720, 16), (138784, 14), (138882, 22),
    (139249, 14), (139438, 19), (139972, 16), (140134, 16), (140248, 15), (140409, 14), (140698, 17), (140944, 16),
    (141061, 14), (141196, 15), (141264, 16), (141813, 15), (141841, 18), (142237, 14), (142264, 14), (142399, 15),
    (142851, 21), (142912, 14), (143127, 14), (143536, 17), (143626, 22), (143802, 15), (143976, 15), (144207, 14),
    (144208, 15), (144342, 15), (144343, 15), (144346, 14), (144382, 17), (144436, 19), (144535, 15), (144864, 17),
    (144972, 16), (145038, 23), (145134, 16), (145434, 17), (145594, 14), (145632, 22), (145882, 14), (146215, 15),
    (146611, 14), (146718, 14), (148095, 15), (148359, 15), (148567, 17), (148953, 14), (148960, 14), (149157, 19),
    (149283, 15), (149655, 14), (149887, 29), (150187, 14), (150372, 17), (150789, 18), (150826, 16), (150861, 14),
    (150996, 20), (151096, 14), (151147, 15), (151267, 16), (151426, 15), (151695, 14), (151740, 14), (151830, 16),
    (151831, 23), (151906, 14), (152074, 15), (152146, 18), (152155, 18), (152686, 20), (152802, 15), (153057, 14),
    (153777, 15), (153831, 14), (153939, 18), (154066, 20), (154093, 15), (154099, 14), (154234, 14), (154251, 17),
    (154341, 19), (154449, 14), (154935, 16), (155200, 21), (155524, 14), (155595, 15), (156016, 17), (156115, 21),
    (156199, 17), (156763, 16), (157018, 14), (157060, 17), (157071, 17), (157098, 15), (157176, 14), (157177, 16),
    (157252, 15), (157387, 16), (157557, 18), (157701, 17), (157896, 17), (157978, 15), (158059, 14), (158094, 14),
    (158437, 15), (158467, 14), (158556, 16), (158557, 24), (158625, 15), (158691, 14), (159196, 14), (160147, 16),
    (160245, 15), (160443, 18), (160578, 16), (160617, 32), (160686, 14), (160752, 14), (160824, 18), (161445, 20),
    (161878, 16), (161931, 31), (161932, 18), (162031, 17), (162075, 14), (162156, 14), (162352, 14), (162595, 18),
    (163983, 16), (164308, 16), (164521, 14), (164640, 16), (164721, 19), (164766, 14), (165118, 18), (165186, 15),
    (165789, 16), (165807, 15), (165870, 14), (165982, 14), (166063, 15), (166179, 14), (166294, 14), (166401, 14),
    (166459, 17), (166495, 17), (166530, 18), (166708, 15), (166842, 15), (166953, 15), (166969, 20), (167178, 14),
    (167313, 19), (167458, 14), (167664, 15), (167706, 14), (167752, 14), (167913, 14), (168042, 19), (168462, 15),
    (168588, 17), (168643, 14), (168831, 16), (169222, 14), (169570, 16), (170193, 15), (170229, 15), (170301, 15),
    (170509, 14), (170866, 20), (171109, 18), (171282, 20), (171508, 15), (171558, 15), (171633, 14), (171651, 14),
    (171811, 17), (172210, 16), (173056, 22), (173097, 15), (173137, 14), (173353, 14), (173403, 21), (173503, 16),
    (173506, 22), (173565, 14), (173700, 24), (173946, 15), (174069, 19), (174313, 14), (174441, 14), (174954, 16),
    (175023, 14), (175783, 17), (175810, 15), (175932, 16), (175936, 16), (175995, 14), (176250, 16), (176584, 21),
    (176616, 18), (176790, 16), (176916, 16), (177076, 14), (177148, 15), (177151, 14), (177240, 14), (177313, 17),
    (177427, 16), (177534, 14), (177669, 14), (177985, 15), (178239, 14), (178240, 20), (178312, 15), (178374, 17),
    (178615, 18), (178771, 17), (178815, 15), (179523, 14), (179770, 14), (179929, 14), (179949, 17), (180499, 15),
    (180585, 16), (180693, 16), (180828, 25), (180990, 17), (181561, 14), (181614, 16), (181615, 14), (181714, 17),
    (181845, 16), (182035, 19), (182358, 19), (182773, 14), (182880, 16), (182902, 15), (182908, 15), (183420, 14),
    (183666, 14), (183709, 16), (183771, 17), (183802, 15), (183817, 26), (184033, 14), (184323, 15), (184800, 14),
    (184801, 14), (184936, 16), (185004, 17), (185746, 14), (186717, 14), (187056, 17), (187596, 15), (187870, 16),
    (187914, 24), (188202, 15), (188329, 14), (188469, 18), (188514, 16), (188649, 14), (188676, 19), (189117, 15),
    (189334, 16), (189469, 16), (189876, 22), (190227, 18), (190362, 14), (190363, 14), (190462, 17), (190701, 17),
    (191520, 14), (191656, 15), (191835, 15), (191893, 22), (192114, 15), (192321, 15), (192456, 14), (192703, 14),
    (192736, 14), (192780, 14), (192820, 20), (193050, 14), (193185, 14), (193189, 14), (193305, 14), (193629, 16),
    (193752, 15), (194413, 14), (194655, 24), (195223, 15), (195481, 14), (195493, 14), (195582, 15), (195886, 15),
    (196137, 14), (196437, 14), (196473, 15), (196696, 17), (196824, 14), (196843, 14), (196893, 14), (196951, 15),
    (196996, 14), (197425, 15), (197560, 14), (197653, 16), (197796, 15), (197833, 16), (197991, 15), (198298, 14),
    (198477, 17), (198612, 18), (198613, 18), (198703, 16), (198849, 16), (199611, 16), (199993, 14), (200052, 20),
    (200190, 16), (200245, 25), (200503, 14), (200511, 16), (200811, 16), (200890, 15), (201090, 20), (201313, 15),
    (201636, 16), (201943, 17), (202375, 17), (202450, 15), (202851, 15), (202968, 14), (203025, 18), (203427, 14),
    (203431, 15), (203485, 16), (203635, 21), (203905, 16), (203958, 14), (204228, 17), (204229, 19), (204363, 14),
    (204364, 14), (204400, 14), (204535, 17), (204562, 17), (204642, 17), (204643, 14), (205582, 15), (205744, 14),
    (206400, 16), (206587, 17), (206671, 15), (206806, 19), (207688, 14), (208002, 15), (208522, 18), (208936, 19),
    (209124, 14), (209233, 15), (209236, 14), (209412, 17), (210046, 15), (210145, 16), (210196, 15), (210685, 18),
    (210961, 16), (211096, 16), (211123, 15), (211653, 15), (211797, 16), (212139, 16), (212457, 14), (212826, 17),
    (212880, 14), (213148, 14), (213283, 14), (213591, 18), (213637, 15), (213960, 15), (214158, 14), (214293, 16),
    (214338, 19), (214840, 16), (214893, 14), (215163, 19), (215616, 16), (215794, 16), (216067, 14), (216147, 16),
    (216282, 14), (216549, 19), (216877, 14), (216900, 17), (217009, 19), (217035, 14), (217036, 14), (217435, 16),
    (217479, 16), (217738, 15), (217965, 18), (218079, 14), (218245, 22), (218254, 14), (218566, 15), (218701, 15),
    (219429, 18), (219457, 14), (219492, 14), (219765, 16), (219946, 16), (220059, 14), (220081, 15), (220171, 21),
    (220198, 14), (220401, 16), (220602, 14), (221080, 18), (221274, 15), (221481, 15), (221860, 16), (221934, 14),
    (222058, 21), (222786, 14), (222939, 15), (223588, 15), (223641, 16), (223761, 14), (223807, 14), (224013, 26),
    (224083, 14), (224239, 15), (224815, 24), (225343, 19), (225579, 18), (225585, 18), (225586, 16), (226002, 16),
    (226018, 15), (226227, 15), (226326, 17), (226362, 14), (226713, 21), (226755, 16), (226801, 17), (226827, 14),
    (227280, 19), (227461, 15), (227488, 15), (227542, 15), (227568, 14), (227569, 14), (227641, 14), (228619, 16),
    (229072, 14), (229350, 16), (229423, 14), (229915, 16), (229918, 16), (229960, 14), (230331, 19), (230368, 16),
    (230427, 16), (230557, 14), (230601, 17), (230644, 15), (230700, 14), (230736, 15), (230931, 17), (231103, 14),
    (231282, 15), (231534, 15), (231592, 22), (231858, 14), (232186, 14), (232417, 14), (232825, 20), (232914, 14),
    (233049, 15), (233320, 16), (233643, 14), (233667, 14), (233895, 14), (234705, 17), (234832, 18), (234859, 22),
    (234982, 24), (235252, 15), (235773, 15), (235791, 14), (235830, 14), (236062, 14), (236196, 14), (236197, 15),
    (236232, 16), (236289, 14), (236362, 14), (236826, 19), (237034, 16), (237118, 27), (237421, 14), (237423, 17),
    (237439, 14), (237486, 14), (237853, 14), (237864, 14), (238234, 14), (238384, 16), (238978, 18), (239113, 14),
    (239764, 14), (239869, 15), (239881, 15), (240040, 14), (240213, 14), (240228, 15), (240456, 17), (240528, 19),
    (240652, 17), (241084, 14), (241299, 15), (241542, 16), (241546, 14), (241822, 14), (242056, 15), (242217, 15),
    (242391, 14), (242715, 14), (242761, 15), (242820, 14), (242950, 15), (243001, 19), (243279, 19), (243372, 15),
    (243387, 14), (243444, 15), (243549, 14), (243685, 18), (244144, 15), (244414, 14), (244425, 14), (244489, 18),
    (244521, 14), (244539, 15), (244656, 16), (244776, 14), (244809, 17), (244810, 19), (244944, 15), (244945, 15),
    (245262, 14), (245685, 19), (245701, 16), (245872, 18), (245979, 17), (246009, 14), (246045, 14), (246396, 14),
    (246601, 14), (246817, 15), (247054, 14), (247144, 14), (247171, 14), (247225, 16), (247320, 14), (247368, 15),
    (247698, 17), (247711, 18), (248053, 16), (248377, 14), (248512, 18), (248925, 16), (249033, 15), (249276, 16),
    (249331, 15), (249411, 14), (249412, 14), (249439, 14), (249555, 15), (249705, 20), (249913, 16), (249933, 17),
    (250290, 19), (250321, 17), (250383, 17), (250491, 14), (250786, 17), (251082, 22), (251101, 17), (251752, 15),
    (251869, 25), (252135, 16), (252192, 15), (252234, 15), (252246, 22), (252354, 14), (252678, 15), (252730, 17),
    (253615, 14), (253650, 15), (253755, 16), (253939, 15), (254214, 21), (254215, 14), (254542, 14), (255190, 15),
    (255474, 15), (255486, 14), (255522, 15), (255591, 17), (255592, 22), (255744, 18), (255883, 14), (256393, 15),
    (256446, 14), (256609, 15), (256618, 16), (256717, 15), (256728, 16), (256818, 14), (256852, 14), (257040, 15),
    (257536, 14), (257580, 14), (257662, 18), (257779, 14), (257898, 15), (258148, 16), (258507, 14), (258660, 14),
    (258661, 14), (258796, 14), (258858, 16), (259101, 16), (259131, 14), (259239, 19), (259291, 14), (259632, 15),
    (259798, 15), (259968, 21), (260104, 15), (260335, 19), (260992, 15), (261010, 16), (261612, 14), (261751, 14),
    (262153, 15), (262326, 16), (262476, 20), (263179, 15), (263368, 17), (263379, 14), (263413, 20), (263449, 14),
    (263487, 16), (263613, 17), (263736, 19), (264097, 14), (264108, 14), (264339, 14), (264340, 14), (264816, 15),
    (265257, 14), (265720, 17), (265771, 14), (265788, 18), (265792, 16), (265855, 16), (266121, 20), (266295, 16),
    (266500, 14), (266737, 17), (266808, 15), (266877, 14), (266896, 16), (266923, 17), (267058, 21), (267061, 14),
    (267255, 17), (267394, 15), (267571, 14), (267849, 14), (268104, 14), (268438, 14), (268959, 14), (269014, 16),
    (269041, 17), (269094, 23), (269095, 19), (269122, 21), (269433, 14), (269437, 15), (269731, 14), (269734, 15),
    (270226, 14), (270541, 15), (271155, 15), (271624, 16), (271803, 14), (272037, 24), (272280, 16), (272415, 14),
    (273144, 14), (273163, 14), (273207, 15), (273333, 16), (273342, 16), (273387, 15), (273699, 14), (274212, 14),
    (274347, 15), (274410, 19), (274869, 14), (274999, 14), (275169, 20), (275275, 16), (275350, 16), (275574, 14),
    (275655, 15), (275682, 21), (275926, 14), (275998, 15), (276384, 16), (276411, 14), (276412, 14), (276484, 17),
    (276528, 14), (276663, 16), (276789, 14), (276790, 20), (276805, 15), (277014, 20), (277345, 27), (277615, 14),
    (277678, 15), (277753, 15), (277915, 16), (278029, 16), (278506, 15), (278752, 15), (278922, 19), (279108, 16),
    (279130, 14), (279220, 17), (279894, 15), (279903, 22), (280254, 19), (280260, 21), (280377, 22), (280632, 14),
    (280773, 20), (280774, 15), (280912, 14), (281422, 15), (281677, 14), (281835, 21), (281836, 15), (282081, 15),
    (282123, 16), (282135, 14), (282186, 15), (282243, 16), (282448, 15), (282637, 19), (282738, 14), (282973, 20),
    (283096, 22), (283132, 14), (283296, 14), (283374, 15), (283575, 14), (283996, 17), (284142, 14), (284239, 27),
    (284890, 14), (285043, 15), (285781, 15), (286011, 17), (286929, 14), (287254, 15), (287320, 16), (287436, 17),
    (287740, 17), (287856, 15), (287991, 21), (288121, 15), (288279, 14), (288280, 14), (288291, 17), (288472, 15),
    (288607, 14), (289009, 17), (289476, 14), (289785, 15), (289857, 16), (289909, 15), (289935, 16), (289936, 16),
    (290071, 14), (290385, 17), (290583, 14), (291195, 18), (291196, 14), (291465, 15), (291466, 15), (291600, 21),
    (291663, 14), (291798, 19), (291799, 20), (292032, 24), (292044, 16), (292167, 14), (292357, 14), (292692, 14),
    (292827, 17), (293071, 14), (293179, 16), (293625, 14), (293754, 14), (294030, 14), (294031, 21), (294714, 18),
    (294888, 14), (295033, 22), (296067, 18), (296535, 22), (296713, 15), (296811, 19), (296902, 14), (297283, 14),
    (297298, 15), (297361, 14), (297433, 17), (297796, 16), (298525, 14), (298683, 18), (299088, 17), (299089, 14),
    (299305, 16), (299505, 14), (299586, 17), (299659, 15), (299728, 14), (299856, 14), (300213, 14), (300469, 23),
    (300595, 24), (301090, 14), (301266, 14), (301810, 17), (301818, 16), (301842, 18), (301926, 20), (301972, 15),
    (301999, 15), (302302, 14), (302493, 18), (302643, 14), (302644, 14), (302967, 15), (303096, 14), (303538, 14),
    (303844, 20), (303922, 15), (304240, 14), (304573, 22), (305058, 14), (305239, 14), (305661, 20), (305725, 20),
    (305950, 22), (306760, 16), (307003, 14), (307470, 14), (307674, 16), (308380, 16), (308476, 15), (308488, 14),
    (308611, 14), (308692, 16), (309190, 27), (309295, 19), (309414, 14), (309538, 14), (309754, 20), (309991, 16),
    (310014, 15), (310554, 15), (310590, 14), (311169, 15), (311184, 21), (311287, 14), (311482, 17), (311563, 15),
    (311698, 19), (311805, 16), (312753, 21), (312754, 22), (312804, 14), (312988, 18), (313321, 14), (313480, 20),
    (313578, 14), (313788, 16), (314505, 15), (314641, 19), (314793, 14), (314857, 14), (314922, 17), (314928, 14),
    (314940, 22), (314941, 22), (314991, 14), (315048, 14), (315364, 14), (315669, 15), (315894, 14), (316585, 14),
    (316828, 14), (317479, 14), (317611, 21), (317844, 15), (317845, 15), (318042, 16), (318081, 14), (318091, 14),
    (318180, 14), (318216, 15), (318681, 15), (318816, 14), (318960, 14), (318988, 14), (319017, 15), (319188, 14),
    (319384, 18), (319411, 16), (319689, 15), (320059, 18), (320140, 23), (320152, 18), (320683, 14), (321066, 14),
    (321354, 18), (321355, 18), (321375, 20), (321418, 18), (321483, 14), (321583, 17), (321772, 18), (322056, 16),
    (322119, 16), (322222, 16), (322416, 17), (322428, 15), (322536, 15), (323029, 15), (323157, 20), (323712, 15),
    (323758, 17), (324000, 14), (324001, 14), (324172, 14), (325242, 17), (325332, 20), (325633, 15), (325651, 18),
    (325714, 14), (325956, 22), (325972, 14), (326107, 17), (326443, 16), (326457, 20), (326592, 15), (326785, 16),
    (326802, 14), (327034, 21), (327250, 17), (327936, 15), (328063, 18), (328171, 17), (328243, 15), (328294, 14),
    (328330, 16), (328333, 18), (328414, 19), (328437, 14), (328573, 14), (328842, 15), (328873, 18), (328972, 15),
    (329221, 14), (329275, 14), (329293, 14), (329346, 14), (329590, 15), (329616, 16), (329814, 16), (329949, 14),
    (330517, 16), (330555, 17), (331213, 17), (331246, 17), (331329, 15), (331381, 18), (331464, 14), (331689, 19),
    (332058, 27), (332382, 15), (332613, 22), (332946, 21), (333004, 20), (333910, 15), (333918, 15), (334323, 16),
    (334324, 16), (334399, 16), (334534, 14), (334624, 14), (334848, 15), (334891, 14), (335047, 14), (335352, 15),
    (335460, 14), (335614, 26), (335703, 18), (335839, 15), (336258, 20), (336343, 15), (336393, 15), (336484, 15),
    (337078, 17), (337239, 14), (337294, 14), (337774, 18), (337833, 20), (337863, 15), (338094, 15), (338592, 16),
    (338700, 14), (338943, 16), (339078, 17), (339222, 14), (339229, 23), (339499, 17), (339714, 18), (340237, 19),
    (341859, 14), (341868, 15), (342111, 15), (342144, 14), (342345, 14), (342400, 15), (342424, 16), (342936, 16),
    (342954, 14), (343129, 17), (343191, 18), (343224, 16), (343225, 15), (343326, 14), (343359, 14), (343360, 14),
    (343363, 14), (343395, 15), (343525, 18), (343548, 15), (343606, 14), (343642, 14), (343855, 15), (344116, 14),
    (344394, 14), (344424, 15), (344740, 15), (344830, 17), (345153, 14), (345189, 15), (345735, 17), (345933, 14),
    (346068, 16), (346369, 15), (346798, 16), (347193, 14), (347619, 16), (347656, 19), (348013, 21), (348097, 14),
    (348570, 19), (348705, 14), (348780, 14), (348877, 16), (348906, 15), (348958, 16), (348985, 21), (349120, 14),
    (350167, 15), (350203, 16), (350356, 14), (350361, 14), (350500, 22), (350550, 14), (350649, 14), (350650, 14),
    (351012, 14), (351147, 20), (351460, 16), (351765, 14), (351876, 17), (352101, 18), (352170, 19), (352228, 18),
    (352930, 16), (353142, 16), (353397, 15), (353605, 14), (353889, 16), (353890, 16), (354063, 18), (354159, 14),
    (354531, 14), (354574, 14), (354726, 15), (354790, 17), (354861, 16), (354924, 17), (355116, 15), (355132, 14),
    (355386, 14), (355387, 14), (355459, 14), (355762, 19), (355918, 16), (355995, 15), (356026, 15), (357076, 15),
    (357303, 19), (357574, 14), (357646, 14), (357709, 23), (357840, 14), (358047, 16), (358311, 18), (358354, 15),
    (358626, 15), (358635, 14), (358708, 17), (358761, 17), (358762, 15), (358861, 15), (359109, 19), (359920, 17),
    (360567, 18), (360624, 16), (360721, 16), (360856, 15), (360867, 15), (360895, 17), (360964, 17), (360975, 15),
    (361377, 25), (361647, 14), (361693, 16), (361782, 20), (361948, 15), (362020, 22), (362026, 14), (362151, 21),
    (362395, 15), (362523, 16), (362812, 14), (362874, 15), (362893, 16), (363009, 14), (363289, 15), (363325, 17),
    (364051, 14), (364203, 14), (364582, 18), (364698, 18), (364710, 14), (364743, 16), (364836, 17), (365017, 16),
    (365061, 15), (365311, 16), (365322, 14), (365418, 25), (365661, 15), (365670, 14), (365751, 14), (365752, 14),
    (366052, 14), (366481, 16), (366519, 15), (366697, 16), (366700, 15), (367456, 18), (367653, 14), (367848, 15),
    (367852, 14), (368031, 14), (368382, 15), (368587, 14), (368589, 14), (368667, 16), (368803, 15), (369040, 14),
    (369639, 17), (369886, 14), (369927, 17), (369967, 17), (370044, 16), (370183, 14), (370197, 16), (370218, 15),
    (370336, 17), (370395, 16), (370530, 17), (370612, 15), (370747, 15), (370899, 14), (371560, 15), (371578, 15),
    (371748, 17), (371784, 14), (371910, 25), (372108, 14), (372114, 18), (372370, 14), (372613, 15), (372627, 15),
    (372628, 15), (372640, 18), (372712, 14), (372837, 19), (373258, 14), (373284, 17), (373446, 20), (373531, 14),
    (373978, 14), (373989, 24), (373990, 15), (374097, 14), (374098, 15), (374143, 15), (374572, 14), (374800, 14),
    (374826, 15), (374827, 15), (375760, 14), (376353, 16), (377140, 17), (377958, 17), (378037, 14), (378460, 14),
    (379398, 16), (379522, 17), (379597, 14), (380092, 15), (380307, 16), (380532, 17), (380538, 14), (380632, 22),
    (381052, 17), (381271, 17), (381376, 14), (381511, 16), (381547, 15), (381709, 14), (381711, 15), (381789, 17),
    (381834, 14), (382729, 14), (382891, 15), (383050, 18), (383355, 14), (383734, 14), (384393, 14), (384457, 15),
    (384700, 17), (384835, 16), (384906, 14), (384975, 14), (385149, 16), (385669, 15), (385851, 15), (385947, 14),
    (386083, 18), (386158, 14), (386202, 17), (386271, 15), (386293, 17), (386299, 15), (386380, 14), (386568, 17),
    (386694, 16), (386695, 15), (386742, 16), (386887, 14), (387193, 14), (387292, 15), (387343, 20), (387379, 22),
    (387486, 15), (387531, 15), (388026, 16), (388108, 16), (388270, 14), (388800, 16), (388863, 29), (389151, 15),
    (389286, 21), (389901, 17), (390027, 14), (390295, 16), (390430, 16), (390447, 14), (390537, 16), (390645, 14),
    (390954, 14), (391242, 14), (391243, 14), (391359, 17), (391593, 14), (391995, 17), (392040, 18), (392053, 16),
    (392445, 16), (392446, 14), (392449, 14), (392941, 23), (393294, 17), (393429, 14), (393672, 14), (393673, 14),
    (393723, 16), (393780, 15), (393781, 14), (394024, 15), (394390, 19), (394401, 17), (394482, 15), (394483, 15),
    (394725, 14), (394761, 14), (394885, 15), (395226, 15), (395392, 15), (395401, 25), (395533, 16), (395713, 18),
    (395848, 14), (396283, 16), (396288, 15), (396462, 16), (396534, 19), (396576, 16), (396669, 14), (396774, 16),
    (397072, 14), (397093, 16), (397098, 15), (397143, 14), (397318, 14), (397503, 15), (397504, 15), (398001, 15),
    (398271, 16), (398421, 14), (398466, 15), (398628, 21), (398730, 15), (398773, 15), (399286, 16), (399798, 18),
    (399936, 19), (400233, 14), (400330, 15), (400341, 17), (400788, 17), (400917, 15), (401382, 14), (401386, 22),
    (401449, 21), (401608, 14), (401673, 16), (401953, 16), (401962, 14), (402066, 14), (402274, 18), (402409, 15),
    (402412, 18), (402574, 15), (402733, 16), (403165, 16), (403336, 14), (403374, 16), (404065, 15), (404238, 15),
    (404716, 16), (404788, 16), (405534, 15), (406219, 15), (406251, 15), (406497, 17), (406668, 20), (407062, 16),
    (407107, 21), (407478, 15), (407515, 14), (407619, 14), (407709, 14), (407748, 15), (407829, 15), (407847, 14),
    (407926, 15), (408250, 15), (408429, 14), (408483, 14), (408739, 14), (409005, 15), (409972, 18), (410467, 14),
    (411670, 14), (411679, 17), (411723, 18), (411979, 17), (412095, 16), (412129, 14), (412399, 25), (412920, 14),
    (412977, 14), (413208, 15), (413209, 15), (413266, 14), (413343, 22), (413436, 14), (413580, 15), (413707, 16),
    (413839, 15), (414082, 15), (414181, 15), (414265, 15), (414282, 20), (414435, 14), (414570, 16), (414909, 17),
    (415000, 15), (415084, 18), (415243, 18), (416125, 14), (416217, 14), (416260, 17), (416287, 15), (416533, 16),
    (416911, 16), (417001, 16), (417016, 14), (417028, 15), (417096, 14), (417187, 15), (417568, 15), (417799, 14),
    (417810, 15), (417954, 15), (418035, 15), (418041, 16), (418554, 14), (418690, 15), (418693, 16), (418969, 16),
    (419076, 15), (419215, 14), (419862, 14), (419908, 19), (420097, 16), (420148, 14), (420519, 17), (420643, 14),
    (420831, 14), (420832, 14), (421069, 28), (421131, 18), (421194, 15), (421291, 15), (421561, 15), (421645, 16),
    (421749, 14), (421804, 15), (421957, 15), (422058, 19), (422092, 18), (422409, 14), (422824, 14), (422940, 14),
    (423019, 14), (423057, 16), (423126, 19), (423184, 15), (423192, 14), (423235, 20), (423319, 14), (423543, 14),
    (423631, 14), (423747, 15), (423748, 15), (423885, 17), (423964, 15), (424291, 16), (424318, 15), (424360, 14),
    (424371, 14), (424372, 17), (424387, 16), (424399, 15), (424665, 15), (424872, 14), (425007, 17), (425524, 15),
    (425659, 15), (426180, 15), (426852, 17), (426901, 15), (427161, 15), (427468, 14), (427512, 16), (427530, 16),
    (428005, 14), (428031, 14), (428229, 14), (428422, 16), (428619, 16), (429016, 16), (429247, 20), (429393, 16),
    (429444, 14), (429501, 14), (429579, 14), (429628, 14), (429825, 15), (430011, 17), (430627, 14), (430762, 15),
    (430833, 17), (431028, 16), (431086, 18), (431157, 17), (431361, 15), (431362, 15), (431662, 16), (431689, 15),
    (432495, 15), (432621, 19), (432633, 14), (432669, 16), (432739, 14), (433026, 16), (433027, 16), (433030, 15),
    (433765, 14), (433767, 16), (434091, 18), (434650, 16), (434673, 14), (434808, 18), (434809, 19), (434926, 16),
    (435045, 17), (435402, 14), (435493, 14), (435654, 15), (436179, 15), (436314, 16), (436378, 15), (436509, 21),
    (436707, 19), (437007, 15), (438372, 14), (438787, 15), (439300, 14), (439302, 16), (439356, 16), (439591, 14),
    (439753, 14), (439780, 17), (440109, 15), (440326, 15), (440379, 21), (440424, 17), (440437, 15), (440559, 15),
    (440560, 14), (440596, 15), (440814, 17), (441460, 14), (441487, 15), (441963, 14), (442918, 20), (443884, 15),
    (444043, 14), (444054, 20), (444070, 15), (444208, 21), (444402, 14), (444528, 17), (444541, 15), (444718, 16),
    (445207, 15), (445342, 14), (445608, 15), (445744, 15), (445791, 14), (446034, 14), (446071, 15), (446161, 18),
    (446242, 14), (446269, 17), (446743, 16), (446878, 16), (446985, 14), (447373, 16), (447400, 14), (447688, 14),
    (447931, 15), (447993, 15), (448200, 15), (449184, 16), (450003, 15), (450180, 15), (450642, 14), (450769, 14),
    (450846, 17), (451261, 19), (452146, 15), (452316, 22), (452478, 14), (452772, 14), (452802, 15), (452946, 15),
    (453073, 25), (453096, 21), (453141, 15), (453145, 14), (453223, 17), (453231, 14), (453339, 18), (453439, 14),
    (453675, 14), (453682, 18), (453801, 15), (453802, 15), (453870, 16), (453874, 16), (453936, 14), (453937, 14),
    (453952, 14), (454377, 14), (454728, 14), (454747, 17), (454762, 15), (454825, 15), (454978, 14), (455176, 14),
    (455490, 21), (455511, 18), (455718, 14), (455899, 14), (455931, 22), (456121, 14), (456367, 14), (456553, 15),
    (456597, 14), (456690, 16), (457176, 15), (457177, 15), (457401, 19), (457515, 15), (457524, 14), (457840, 21),
    (458569, 16), (458847, 14), (459135, 14), (459228, 15), (459766, 17), (460414, 16), (461034, 15), (461143, 16),
    (461386, 14), (461424, 17), (461781, 14), (462087, 19), (462190, 14), (462306, 15), (462928, 15), (463023, 15),
    (463158, 14), (463251, 14), (463656, 18), (463707, 17), (463833, 19), (463888, 14), (464076, 15), (465268, 16),
    (465427, 15), (466156, 14), (466354, 17), (466797, 14), (466932, 23), (467083, 14), (467218, 19), (467455, 15),
    (468342, 16), (468343, 27), (468612, 14), (468751, 17), (468810, 26), (468945, 14), (468946, 14), (469179, 20),
    (469191, 17), (469314, 16), (469839, 14), (470199, 25), (470326, 14), (470901, 14), (471144, 16), (471177, 15),
    (471178, 17), (471495, 15), (471861, 15), (472026, 14), (472161, 15), (472180, 20), (472321, 20), (472386, 14),
    (472428, 19), (472756, 19), (472779, 20), (472914, 21), (472915, 21), (473620, 15), (474049, 15), (474292, 19),
    (474768, 14), (475266, 14), (475336, 16), (475401, 15), (475582, 14), (475672, 21), (475825, 15), (475830, 24),
    (475938, 14), (476050, 15), (476073, 15), (476235, 15), (476236, 15), (476311, 14), (476424, 16), (476452, 25),
    (476617, 22), (476875, 18), (477742, 15), (478012, 22), (478237, 15), (478264, 14), (478665, 17), (478722, 15),
    (478882, 14), (478957, 14), (479119, 14), (479146, 14), (479278, 14), (479449, 15), (479583, 14), (479791, 24),
    (480249, 15), (480735, 14), (481005, 14), (481140, 14), (481387, 15), (481458, 20), (481720, 14), (481873, 24),
    (482106, 14), (482205, 14), (482241, 15), (482305, 15), (482521, 14), (482592, 16), (482611, 17), (482961, 21),
    (483159, 15), (483178, 18), (483339, 14), (483520, 14), (484150, 17), (484362, 16), (484570, 18), (484714, 17),
    (485229, 17), (485623, 14), (485707, 15), (485758, 15), (485946, 15), (486201, 18), (486210, 14), (486244, 23),
    (486480, 15), (486486, 14), (486579, 18), (486615, 15), (486685, 16), (487359, 14), (487566, 16), (487701, 14),
    (487981, 18), (488019, 14), (488295, 14), (488296, 16), (488442, 15), (488677, 18), (488710, 15), (488845, 14),
    (488952, 14), (489060, 19), (489153, 18), (489187, 16), (489603, 14), (489720, 14), (489855, 15), (489901, 14),
    (490008, 15), (490009, 15), (490135, 14), (490584, 14), (491787, 20), (491788, 14), (492004, 15), (492138, 15),
    (492642, 16), (493140, 16), (493527, 15), (493543, 16), (493948, 14), (493975, 16), (494266, 14), (494428, 14),
    (494542, 14), (494626, 18), (494758, 28), (494991, 14), (495054, 15), (495189, 14), (495355, 17), (495558, 15),
    (496092, 18), (496164, 15), (496335, 14), (496881, 15), (497287, 16), (497299, 14), (497421, 19), (497496, 14),
    (497808, 14), (497920, 14), (498096, 18), (498213, 15), (498351, 17), (498565, 16), (498802, 16), (498919, 14),
    (499158, 14), (499203, 14), (499369, 21), (499428, 14), (499486, 16), (499563, 14), (499683, 26), (499863, 15),
    (499887, 16), (499888, 16), (500304, 15), (500535, 14), (501148, 17), (501319, 18), (501915, 15), (501984, 25),
    (502050, 18), (502317, 17), (502479, 15), (502644, 17), (502780, 15), (502798, 15), (503119, 22), (503247, 14),
    (503590, 20), (503604, 17), (503932, 16), (504369, 18), (504397, 14), (505210, 22), (505318, 16), (505434, 14),
    (505477, 14), (505480, 16), (505812, 18), (505884, 16), (506020, 16), (506034, 15), (506119, 14), (506200, 18),
    (506341, 18), (506422, 20), (506449, 14), (506737, 17), (506898, 17), (507664, 16), (507709, 16), (508125, 14),
    (508233, 16), (508387, 15), (508476, 15), (508609, 17), (508882, 18), (509205, 19), (509457, 15), (509494, 23),
    (509529, 15), (510138, 14), (510151, 14), (510310, 15), (510493, 14), (510606, 15), (511365, 16), (511392, 15),
    (511771, 15), (511794, 15), (511851, 21), (512038, 19), (512194, 17), (512254, 15), (512823, 14), (512923, 14),
    (512985, 14), (512986, 14), (513048, 14), (513324, 14), (513405, 15), (513426, 16), (513540, 19), (513631, 15),
    (513777, 16), (514225, 14), (514632, 18), (514674, 15), (514737, 17), (514921, 15), (515847, 14), (516172, 20),
    (516376, 14), (516450, 14), (516456, 14), (516889, 14), (516969, 15), (517105, 18), (517384, 17), (518034, 19),
    (518277, 17), (518382, 16), (518602, 18), (519052, 14), (519168, 16), (519258, 16), (519291, 18), (519366, 14),
    (519412, 16), (519492, 14), (519547, 15), (519571, 16), (520357, 14), (520372, 14), (520507, 15), (520510, 16),
    (520588, 18), (520672, 15), (521136, 14), (521355, 22), (521472, 14), (521571, 15), (521752, 16), (521887, 14),
    (521977, 20), (522000, 21), (522046, 15), (522687, 14), (522733, 14), (522756, 14), (522787, 14), (522937, 17),
    (523080, 15), (523216, 16), (523864, 14), (523945, 14), (524475, 19), (524595, 15), (524989, 17), (525163, 14),
    (525244, 15), (525403, 17), (525576, 24), (525889, 14), (525945, 14), (526024, 14), (526123, 16), (526131, 18),
    (526132, 14), (526176, 15), (526267, 15), (527314, 14), (527503, 18), (528159, 14), (528240, 15), (528912, 17),
    (528969, 15), (529375, 14), (530230, 16), (530740, 17), (530752, 15), (530878, 17), (531018, 14), (531036, 14),
    (531037, 14), (531441, 14), (531442, 16), (531445, 15), (531534, 14), (531937, 14), (532071, 14), (532380, 15),
    (532668, 18), (532669, 18), (533173, 21), (533817, 19), (534064, 16), (534721, 18), (534856, 22), (535122, 14),
    (535458, 17), (535501, 15), (535782, 14), (536133, 15), (536329, 14), (536409, 15), (536544, 24), (536787, 17),
    (537061, 14), (537196, 15), (537868, 15), (537888, 15), (537960, 14), (538014, 15), (538038, 16), (538042, 14),
    (538065, 16), (538096, 19), (538524, 14), (538617, 17), (538794, 15), (538839, 15), (538840, 14), (538851, 18),
    (539167, 15), (539173, 15), (539229, 21), (539230, 17), (539454, 17), (539542, 16), (539766, 15), (539901, 14),
    (539959, 15), (540021, 16), (540436, 20), (540472, 16), (540946, 16), (541038, 14), (541198, 17), (541281, 16),
    (541416, 21), (541570, 18), (541660, 16), (541729, 15), (542145, 16), (542227, 16), (542299, 14), (542388, 14),
    (542458, 15), (542565, 14), (542623, 16), (542899, 15), (542943, 15), (543199, 18), (543763, 15), (543844, 17),
    (543847, 14), (543870, 18), (544603, 16), (544800, 14), (544999, 17), (545158, 15), (545178, 14), (545385, 16),
    (545664, 14), (545734, 16), (546031, 15), (546210, 18), (546408, 15), (546615, 14), (546717, 14), (547033, 18),
    (547330, 16), (547479, 20), (547480, 16), (547599, 14), (547759, 15), (547894, 14), (547923, 18), (548290, 15),
    (548725, 14), (548769, 17), (548895, 20), (548904, 14), (549058, 22), (549261, 15), (549633, 17), (549760, 15),
    (549859, 15), (550405, 16), (550435, 16), (550678, 22), (550731, 14), (550767, 20), (551125, 17), (551244, 14),
    (551854, 16), (551962, 19), (551974, 14), (552127, 14), (552225, 22), (552285, 16), (552576, 25), (552825, 14),
    (552997, 14), (553143, 16), (553393, 16), (553905, 14), (553906, 14), (554346, 14), (554404, 15), (554536, 15),
    (554539, 15), (555012, 18), (555156, 14), (555384, 15), (555742, 14), (555885, 16), (555930, 14), (556194, 19),
    (556237, 17), (557239, 14), (557550, 17), (557679, 15), (557686, 14), (557721, 18), (557725, 17), (558315, 17),
    (558418, 14), (558613, 15), (558858, 15), (558975, 16), (558981, 15), (559342, 15), (560196, 16), (560197, 14),
    (560502, 20), (561438, 14), (561540, 14), (561604, 21), (561693, 15), (561828, 16), (561847, 14), (562053, 14),
    (562122, 16), (562788, 15), (563094, 17), (563305, 17), (563349, 15), (563440, 14), (563446, 14), (563530, 18),
    (563683, 14), (563842, 14), (564034, 27), (564286, 14), (564526, 14), (564678, 14), (564682, 27), (564933, 18),
    (565038, 17), (565068, 15), (565174, 15), (565390, 15), (566145, 14), (567048, 15), (567436, 15), (567594, 17),
    (567792, 16), (568254, 15), (568390, 17), (568408, 14), (568809, 14), (568944, 14), (569200, 14), (569457, 14),
    (569458, 14), (569542, 20), (569592, 18), (569593, 16), (569596, 16), (570361, 15), (570403, 14), (570519, 16),
    (570820, 20), (570843, 14), (570927, 15), (570928, 17), (571303, 18), (571402, 22), (571537, 17), (571548, 17),
    (571630, 14), (571657, 17), (571773, 15), (572097, 24), (572590, 21), (572680, 18), (573430, 14), (573751, 24),
    (573960, 16), (574095, 14), (574219, 17), (574353, 15), (574492, 16), (574651, 15), (574896, 14), (575374, 16),
    (575622, 14), (575920, 14), (576154, 14), (576157, 14), (576433, 16), (576922, 15), (577080, 16), (577081, 16),
    (577362, 17), (577368, 15), (577380, 14), (577477, 19), (577882, 18), (578109, 16), (578307, 16), (578341, 15),
    (578377, 17), (578415, 17), (578461, 15), (578596, 16), (578619, 16), (578755, 15), (578820, 20), (579100, 14),
    (579150, 15), (579420, 15), (579421, 15), (579555, 20), (579556, 14), (579559, 20), (579591, 15), (579721, 14),
    (579744, 22), (580135, 15), (580483, 23), (580590, 14), (580620, 17), (581212, 15), (581754, 17), (581755, 14),
    (582499, 16), (582681, 18), (582985, 17), (583101, 14), (583236, 23), (583815, 15), (584721, 20), (584851, 15),
    (584901, 15), (584938, 14), (585030, 17), (585073, 14), (585225, 16), (585630, 22), (585828, 15), (586480, 19),
    (586710, 16), (586711, 16), (586746, 14), (587208, 14), (587277, 18), (587602, 14), (587937, 14), (588018, 16),
    (588366, 15), (588817, 17), (588826, 21), (588870, 14), (588999, 17), (589153, 16), (589279, 15), (589338, 15),
    (589350, 17), (590413, 18), (590484, 15), (590494, 14), (590656, 17), (590727, 16), (590854, 14), (590922, 14),
    (590986, 14), (591057, 16), (591229, 15), (592056, 15), (592231, 14), (592390, 19), (592543, 17), (592678, 16),
    (593041, 14), (593113, 14), (593434, 14), (593680, 14), (594148, 14), (594507, 14), (594715, 15), (595101, 19),
    (595593, 14), (595714, 15), (595836, 14), (595837, 14), (596223, 17), (596251, 15), (596362, 16), (596511, 14),
    (596937, 14), (597790, 17), (597792, 14), (597900, 17), (598143, 15), (598212, 22), (598216, 14), (598279, 16),
    (598341, 16), (598792, 23), (598815, 15), (598950, 16), (598951, 15), (599070, 14), (599167, 14), (599205, 21),
    (599971, 19), (599995, 15), (600303, 14), (600330, 16), (600331, 14), (600382, 14), (600399, 17), (600465, 15),
    (600466, 15), (600778, 15), (600939, 14), (601032, 16), (601059, 18), (601507, 15), (601518, 14), (601534, 15),
    (601546, 14), (601672, 14), (601857, 14), (601866, 14), (601947, 14), (602019, 15), (602347, 19), (603706, 16),
    (603849, 16), (603937, 15), (604048, 16), (604207, 17), (604227, 21), (604299, 22), (604659, 15), (604863, 17),
    (605080, 16), (605152, 19), (605569, 14), (606046, 14), (606117, 17), (606123, 18), (606240, 16), (606394, 14),
    (606429, 14), (606775, 16), (607050, 14), (607095, 15), (607251, 27), (607701, 14), (607774, 18), (607944, 15),
    (607980, 15), (608049, 18), (608304, 21), (608725, 14), (608809, 17), (609229, 15), (609480, 18), (609750, 22),
    (610038, 14), (610039, 14), (610173, 14), (610174, 14), (610609, 14), (610914, 17), (611011, 18), (611797, 14),
    (611820, 15), (611830, 15), (611874, 15), (611955, 14), (612442, 16), (612640, 20), (612955, 24), (613089, 19),
    (613090, 19), (613287, 14), (613326, 19), (613461, 16), (613525, 14), (613585, 16), (613846, 15), (613854, 14),
    (613926, 16), (614092, 14), (614190, 14), (614262, 16), (614398, 17), (614629, 15), (615304, 15), (615934, 14),
    (616045, 18), (616503, 25), (616738, 16), (616900, 17), (616927, 14), (616978, 15), (617430, 21), (617571, 14),
    (617584, 15), (617661, 14), (617662, 15), (617706, 25), (617781, 16), (617826, 15), (617878, 17), (617907, 21),
    (618391, 15), (618402, 14), (618607, 18), (618957, 20), (619743, 14), (620013, 16), (620014, 16), (620086, 17),
    (620148, 15), (620149, 14), (620577, 15), (620589, 15), (620751, 16), (620877, 15), (621102, 19), (621201, 16),
    (621352, 15), (621702, 16), (622354, 30), (622398, 14), (622489, 18), (622890, 16), (622891, 19), (622938, 14),
    (623218, 14), (623532, 15), (623818, 18), (623890, 15), (623910, 15), (624028, 15), (624117, 18), (624538, 14),
    (624547, 16), (624591, 14), (624861, 15), (625078, 14), (625140, 14), (625482, 14), (625918, 14), (626097, 14),
    (626458, 15), (626574, 24), (627150, 16), (627627, 17), (627789, 14), (627916, 18), (627987, 20), (628183, 14),
    (628408, 16), (628959, 18), (629155, 18), (629163, 17), (629569, 15), (629976, 17), (630370, 15), (630379, 14),
    (630586, 16), (630778, 19), (630829, 19), (630949, 14), (631021, 14), (631503, 15), (631638, 16), (631639, 14),
    (631894, 14), (632047, 15), (632125, 16), (632209, 16), (632658, 24), (632865, 14), (633078, 15), (633268, 23),
    (633294, 15), (633424, 17), (633541, 19), (633699, 15), (633700, 15), (633744, 17), (634324, 14), (634617, 14),
    (634824, 14), (634959, 18), (634987, 19), (635277, 14), (635401, 23), (636130, 16), (636411, 14), (636417, 20),
    (636429, 14), (636913, 14), (636984, 14), (637266, 15), (637267, 14), (637389, 14), (637390, 15), (637561, 14),
    (637590, 14), (637668, 14), (637869, 14), (638181, 14), (638374, 16), (638851, 14), (638887, 21), (638928, 17),
    (639100, 18), (640398, 14), (640623, 16), (640785, 15), (640804, 14), (640911, 16), (640980, 15), (641035, 16),
    (641178, 24), (641313, 14), (641548, 14), (641730, 17), (642034, 15), (642150, 15), (642285, 14), (642438, 14),
    (642447, 15), (642621, 14), (642766, 14), (643501, 24), (643905, 14), (644203, 16), (644602, 18), (644625, 16),
    (645201, 15), (645606, 17), (645745, 18), (645894, 14), (645895, 14), (645898, 14), (646651, 16), (646705, 15),
    (646833, 17), (647238, 14), (647365, 17), (648291, 16), (648399, 15), (649468, 14), (649575, 14), (649819, 17),
    (649903, 14), (650062, 14), (650632, 21), (650704, 14), (650764, 14), (650767, 14), (650782, 15), (651007, 17),
    (651240, 21), (651439, 18), (651577, 16), (651592, 14), (652341, 19), (652413, 14), (652483, 15), (652548, 15),
    (652729, 15), (652972, 18), (653085, 16), (653197, 14), (653458, 15), (653571, 15), (653764, 17), (653880, 16),
    (654007, 22), (654150, 14), (654354, 14), (655159, 14), (655399, 15), (655411, 15), (655734, 15), (655812, 20),
    (655869, 15), (656029, 16), (656101, 16), (656112, 23), (656425, 20), (656730, 22), (656841, 14), (657261, 14),
    (657390, 14), (657396, 18), (657552, 18), (657832, 16), (657945, 14), (658152, 18), (658216, 14), (658287, 15),
    (659020, 16), (659028, 16), (659109, 17), (659253, 14), (659322, 17), (659452, 17), (659533, 19), (659668, 16),
    (659758, 16), (660019, 18), (660243, 20), (660244, 18), (660262, 18), (660325, 14), (660594, 19), (660667, 16),
    (660711, 15), (661054, 18), (661203, 14), (661396, 18), (661717, 16), (661726, 15), (661861, 16), (662674, 15),
    (662782, 16), (662854, 18), (662986, 15), (663048, 16), (663093, 17), (663357, 14), (663391, 17), (663483, 16),
    (663484, 16), (663627, 19), (663708, 14), (664048, 23), (664425, 14), (664444, 14), (664884, 15), (665128, 14),
    (665442, 15), (665443, 18), (665535, 19), (665824, 17), (666073, 18), (666334, 14), (667155, 15), (667156, 15),
    (667224, 16), (667359, 17), (667557, 15), (667774, 14), (667872, 17), (667873, 22), (667974, 19), (668799, 14),
    (668817, 14), (668934, 15), (669342, 14), (669343, 14), (669736, 15), (669789, 17), (669817, 14), (669963, 15),
    (670161, 14), (670195, 17), (670287, 18), (670323, 19), (670690, 14), (671095, 15), (671413, 22), (671575, 17),
    (671689, 18), (671850, 15), (672375, 14), (672502, 14), (672510, 20), (673141, 15), (673282, 19), (673447, 15),
    (673705, 14), (674292, 14), (674643, 14), (674842, 14), (674977, 15), (675067, 17), (675094, 16), (675417, 15),
    (675498, 16), (675777, 14), (675783, 14), (675949, 15), (676479, 14), (676621, 14), (676633, 18), (676875, 18),
    (677010, 15), (677034, 14), (677035, 14), (677073, 17), (677682, 23), (677974, 14), (678006, 14), (678136, 18),
    (678159, 17), (679135, 17), (679800, 14), (679843, 14), (680008, 15), (680250, 18), (680598, 14), (680724, 19),
    (681328, 15), (681516, 17), (681813, 15), (682302, 15), (682437, 14), (682588, 16), (682708, 16), (682731, 16),
    (682867, 18), (683271, 14), (683347, 14), (683353, 15), (683488, 16), (683515, 17), (683587, 15), (683596, 20),
    (683640, 15), (683910, 14), (684045, 15), (684108, 14), (684498, 16), (684856, 16), (684967, 20), (685218, 14),
    (685534, 16), (685540, 14), (685675, 14), (685692, 14), (685756, 14), (685782, 14), (685890, 17), (686029, 14),
    (686376, 18), (686604, 16), (686641, 15), (687036, 14), (687240, 14), (687285, 15), (687457, 15), (687640, 16),
    (687753, 14), (688186, 21), (688204, 18), (688693, 18), (688828, 15), (689337, 17), (689401, 15), (689535, 16),
    (689646, 15), (689908, 14), (689970, 14), (690066, 14), (690070, 15), (690471, 16), (690573, 15), (690646, 19),
    (690924, 15), (691096, 20), (691258, 16), (691533, 17), (691686, 17), (691779, 17), (691821, 18), (692019, 14),
    (692058, 16), (692193, 16), (692265, 14), (692388, 14), (693319, 16), (694008, 15), (694036, 16), (694117, 15),
    (694252, 15), (695181, 22), (695749, 16), (695791, 16), (696081, 14), (696199, 15), (696207, 18), (696316, 14),
    (696559, 17), (696627, 14), (696631, 15), (697311, 15), (697504, 19), (697735, 14), (697971, 14), (697978, 15),
    (698149, 17), (698394, 14), (698410, 15), (698502, 18), (698754, 16), (698899, 14), (699105, 14), (699193, 14),
    (699354, 18), (699447, 14), (699880, 15), (699934, 16), (700084, 14), (700272, 17), (700362, 16), (700363, 16),
    (700663, 14), (701011, 15), (701487, 19), (701622, 19), (701634, 14), (701670, 15), (701913, 18), (701950, 14),
    (702136, 14), (702307, 15), (702310, 18), (702550, 21), (702864, 14), (703036, 22), (703270, 14), (703278, 15),
    (703495, 14), (703984, 16), (704497, 15), (704538, 14), (704655, 17), (704944, 19), (705006, 15), (705141, 14),
    (705217, 17), (705510, 16), (705712, 19), (705754, 14), (705882, 30), (706414, 15), (707373, 15), (707377, 15),
    (707644, 15), (707887, 15), (708025, 15), (708057, 15), (708165, 18), (708231, 14), (708453, 16), (708454, 16),
    (708588, 15), (708589, 16), (708592, 14), (708825, 14), (708868, 16), (708975, 16), (709110, 24), (709426, 16),
    (709527, 16), (709816, 14), (710212, 16), (710256, 15), (710289, 14), (710704, 14), (711211, 14), (711370, 14),
    (711390, 14), (711597, 16), (711940, 16), (712026, 19), (712261, 14), (712341, 14), (712431, 15), (713002, 14),
    (713155, 15), (713280, 22), (713286, 15), (713403, 18), (713476, 16), (713799, 14), (714208, 17), (714214, 14),
    (714321, 25), (714343, 20), (714918, 17), (715150, 20), (715243, 17), (715393, 14), (715986, 21), (716076, 20),
    (716077, 15), (716241, 21), (716242, 14), (716376, 16), (716377, 16), (716536, 17), (716806, 14), (717187, 14),
    (717202, 17), (717303, 14), (717337, 16), (718093, 14), (718158, 15), (718185, 14), (718264, 23), (718582, 14),
    (718717, 15), (718807, 17), (718992, 14), (718993, 14), (719068, 17), (719130, 16), (719293, 20), (719374, 14),
    (719446, 16), (719535, 14), (719563, 19), (719616, 14), (719617, 14), (719643, 15), (719770, 14), (719910, 14),
    (720117, 14), (720558, 16), (720769, 18), (720775, 15), (720904, 17), (720910, 15), (721017, 14), (721317, 17),
    (721668, 14), (721803, 17), (722305, 14), (722533, 17), (722638, 15), (722676, 18), (722811, 14), (723178, 15),
    (723276, 14), (723334, 15), (723864, 14), (723897, 15), (724627, 16), (724630, 14), (724689, 18), (724824, 17),
    (724825, 17), (725437, 14), (725854, 14), (725916, 19), (726051, 14), (726078, 14), (726096, 14), (726204, 16),
    (726205, 17), (726402, 14), (726664, 25), (726780, 17), (726922, 14), (727023, 14), (727582, 14), (727740, 14),
    (728265, 19), (728275, 16), (728284, 14), (728334, 17), (728437, 14), (728866, 16), (729001, 14), (729094, 15),
    (729109, 14), (729237, 14), (729274, 19), (729723, 21), (729918, 14), (730053, 15), (730054, 15), (730144, 16),
    (730540, 14), (730647, 14), (731053, 16), (731434, 14), (731551, 14), (731631, 16), (731683, 14), (731686, 15),
    (731952, 14), (732159, 15), (732889, 18), (733032, 15), (733384, 18), (733692, 15), (734026, 14), (734292, 17),
    (734409, 20), (734466, 17), (734545, 19), (734601, 21), (734698, 16), (734832, 16), (734833, 16), (734872, 19),
    (734926, 16), (735399, 21), (735571, 17), (735669, 15), (735670, 15), (735760, 15), (735804, 20), (735805, 14),
    (735841, 14), (736372, 14), (736489, 14), (736732, 14), (737101, 14), (737343, 15), (737841, 14), (738163, 14),
    (738840, 15), (739057, 20), (739288, 14), (739453, 21), (739935, 14), (739963, 16), (740677, 14), (740830, 16),
    (740853, 17), (740862, 14), (741036, 17), (741433, 17), (741586, 15), (741757, 15), (741829, 15), (742080, 16),
    (742320, 16), (742321, 15), (742402, 15), (742537, 15), (743238, 14), (743445, 17), (743898, 16), (744267, 14),
    (744583, 14), (744831, 16), (745032, 16), (745248, 14), (745555, 15), (745599, 19), (745653, 20), (745734, 14),
    (745779, 17), (745887, 14), (745956, 20), (746091, 16), (746605, 17), (746689, 18), (747057, 20), (747235, 15),
    (747508, 14), (747550, 15), (747877, 14), (748017, 18), (748341, 15), (748450, 23), (748476, 15), (748549, 14),
    (748804, 18), (748957, 16), (749019, 14), (749197, 14), (749244, 15), (749406, 14), (749686, 15), (749737, 15),
    (750007, 19), (750637, 14), (750756, 15), (750828, 18), (750898, 14), (750933, 18), (750963, 14), (751068, 16),
    (751144, 14), (751206, 14), (751387, 18), (751639, 14), (751842, 14), (752521, 16), (752760, 21), (752769, 20),
    (752842, 14), (753301, 15), (753304, 16), (753375, 24), (753814, 15), (754069, 15), (754092, 16), (754228, 16),
    (754230, 17), (754380, 14), (755029, 19), (755202, 17), (755488, 14), (755524, 14), (755562, 15), (755608, 15),
    (755676, 17), (756256, 18), (756360, 15), (756567, 14), (756631, 18), (756702, 16), (756738, 14), (757020, 24),
    (757026, 14), (757027, 15), (757282, 15), (757435, 14), (757443, 14), (757737, 15), (757803, 19), (758154, 17),
    (758196, 17), (758268, 19), (758721, 19), (758901, 16), (758902, 16), (759009, 17), (759010, 14), (759082, 14),
    (759646, 15), (760132, 14), (760672, 17), (761401, 14), (761809, 18), (761998, 14), (762085, 16), (762544, 14),
    (763546, 17), (763627, 14), (763857, 14), (763858, 14), (764424, 15), (764490, 14), (764749, 16), (765108, 16),
    (765165, 21), (765336, 15), (766273, 20), (766300, 18), (766389, 15), (766423, 15), (766426, 14), (766693, 19),
    (767232, 17), (767503, 14), (767631, 17), (767641, 15), (767673, 14), (767803, 14), (768069, 17), (768204, 14),
    (768267, 14), (768559, 15), (768576, 16), (768927, 17), (769261, 15), (769294, 14), (769305, 15), (769690, 15),
    (769825, 15), (770188, 18), (770260, 15), (770511, 14), (770989, 14), (771205, 14), (771310, 16), (771322, 18),
    (771481, 14), (771669, 16), (771897, 16), (771969, 14), (772204, 15), (772329, 24), (772335, 19), (772848, 15),
    (772861, 14), (773398, 15), (773482, 20), (773832, 21), (774084, 14), (774261, 15), (774307, 16), (774364, 14),
    (774442, 15), (774720, 14), (774828, 17), (774885, 15), (774990, 16), (775047, 17), (775126, 15), (775291, 14),
    (775425, 16), (775426, 21), (775585, 16), (775855, 14), (775866, 20), (775980, 14), (776250, 14), (776251, 18),
    (776314, 16), (776385, 14), (776386, 19), (776965, 21), (777126, 17), (777142, 19), (777234, 14), (777313, 18),
    (777351, 16), (777477, 17), (777612, 15), (778042, 14), (778206, 16), (778585, 14), (778761, 15), (778809, 14),
    (778819, 20), (778959, 15), (779013, 21), (779094, 16), (779139, 14), (779494, 15), (780366, 16), (780717, 14),
    (780852, 18), (780853, 14), (781084, 14), (781354, 15), (781446, 17), (781455, 19), (781731, 14), (781762, 15),
    (781932, 16), (782227, 18), (782325, 17), (782913, 15), (783193, 22), (783264, 15), (783310, 15), (783387, 17),
    (783633, 15), (783675, 14), (784197, 19), (784305, 14), (784398, 19), (784848, 14), (784903, 14), (785056, 14),
    (785872, 15), (785983, 14), (786376, 16), (787032, 15), (787033, 15), (787186, 17), (787486, 21), (787756, 15),
    (787887, 15), (788143, 17), (788158, 18), (788169, 14), (788259, 18), (788385, 20), (788481, 16), (788977, 14),
    (789220, 14), (789589, 15), (789871, 15), (790101, 15), (790102, 14), (790236, 14), (790237, 14), (790299, 20),
    (790434, 16), (790542, 14), (790572, 15), (790680, 17), (790732, 14), (790803, 19), (790993, 14), (791239, 17),
    (791337, 14), (791545, 16), (791776, 16), (792451, 19), (792532, 17), (792544, 18), (792666, 16), (792865, 20),
    (793053, 20), (793192, 14), (793594, 17), (793596, 17), (793767, 14), (793810, 23), (793917, 16), (794125, 17),
    (794164, 17), (794395, 18), (794403, 15), (794620, 16), (794673, 16), (794808, 17), (794809, 15), (794820, 33),
    (795025, 16), (795052, 14), (795108, 16), (795177, 15), (795538, 14), (795780, 17), (795781, 14), (796564, 14),
    (796698, 16), (797077, 14), (797160, 18), (797161, 18), (797212, 14), (797229, 15), (797233, 15), (797295, 15),
    (797296, 16), (797562, 15), (797724, 14), (798024, 15), (798178, 15), (798318, 15), (798337, 18), (798364, 18),
    (798499, 19), (798849, 15), (799177, 16), (799290, 18), (799723, 14), (799902, 18), (800037, 14), (800400, 17),
    (800535, 14), (800536, 15), (800679, 18), (800874, 17), (800965, 14), (801057, 18), (801175, 16), (801264, 17),
    (801279, 16), (801667, 14), (801685, 18), (801982, 17), (802596, 15), (803065, 29), (803605, 14), (803856, 15),
    (804585, 15), (804648, 14), (804783, 27), (804828, 15), (805330, 15), (805653, 15), (805788, 14), (805851, 14),
    (806302, 14), (806440, 14), (806716, 15), (807015, 15), (807283, 14), (807367, 14), (807390, 14), (807525, 16),
    (807526, 17), (807825, 14), (807852, 18), (807925, 17), (808104, 14), (808228, 15), (808246, 20), (808455, 16),
    (808650, 17), (808671, 14), (808785, 15), (808786, 15), (809022, 14), (809191, 18), (809194, 17), (809356, 19),
    (809470, 16), (810363, 14), (810436, 17), (810441, 14), (810549, 19), (810571, 14), (810661, 18), (810688, 14),
    (810846, 14), (811335, 15), (811344, 16), (811701, 14), (812073, 25), (812214, 19), (812548, 18), (812863, 18),
    (813276, 16), (813277, 16), (813429, 16), (813558, 14), (813627, 19), (813684, 16), (814179, 20), (814413, 15),
    (814414, 17), (814536, 16), (814537, 16), (815305, 15), (815521, 14), (815583, 16), (815680, 15), (815998, 15),
    (816034, 16), (816247, 19), (816381, 17), (816600, 15), (817132, 14), (817317, 14), (817932, 20), (817950, 16),
    (817951, 15), (818001, 18), (818059, 14), (818131, 25), (818325, 17), (818695, 19), (819181, 22), (819190, 19),
    (819562, 16), (819594, 14), (819720, 15), (819721, 14), (819732, 14), (819913, 19), (820858, 14), (820917, 15),
    (821052, 16), (821298, 14), (821350, 17), (821376, 15), (821377, 15), (821512, 14), (821826, 16), (822024, 15),
    (822748, 15), (822892, 14), (823042, 16), (823798, 14), (823852, 17), (824268, 14), (824512, 14), (825066, 26),
    (825546, 19), (826329, 17), (826474, 20), (826680, 14), (826966, 14), (827508, 21), (827608, 15), (827779, 17),
    (827851, 21), (827911, 16), (827929, 14), (827976, 14), (828154, 16), (828252, 14), (828724, 14), (828739, 19),
    (829062, 15), (829603, 14), (830101, 14), (830254, 15), (830367, 15), (830371, 22), (830746, 16), (830946, 28),
    (831142, 16), (831154, 14), (831654, 16), (832036, 15), (832546, 18), (832707, 17), (833113, 16), (833248, 14),
    (833251, 16), (833283, 15), (833287, 16), (833367, 14), (833440, 17), (833934, 17), (833988, 14), (834084, 16),
    (834085, 14), (834699, 15), (834787, 16), (834979, 14), (835029, 16), (835092, 16), (835204, 17), (835363, 17),
    (835717, 14), (836680, 14), (837102, 16), (837166, 15), (837255, 16), (837307, 15), (837390, 19), (837391, 17),
    (837409, 14), (837633, 14), (837634, 14), (838144, 14), (838201, 16), (838350, 16), (838543, 14), (838873, 15),
    (838911, 17), (839092, 17), (839115, 14), (839821, 15), (839929, 14), (840133, 22), (840495, 20), (840630, 19),
    (840631, 18), (840780, 15), (840811, 14), (840909, 17), (840979, 14), (841195, 17), (841455, 17), (841591, 16),
    (841653, 16), (841860, 14), (842313, 14), (842575, 15), (842610, 14), (842625, 14), (843004, 16), (843139, 17),
    (843220, 16), (843447, 15), (843897, 14), (844014, 14), (844105, 17), (844149, 17), (844194, 14), (844195, 15),
    (844245, 25), (844371, 14), (844429, 16), (844506, 18), (844705, 16), (844878, 14), (844921, 18), (845020, 15),
    (845104, 18), (845229, 14), (845650, 14), (845923, 15), (846234, 15), (846363, 18), (846369, 17), (846381, 22),
    (846490, 15), (846883, 23), (846964, 15), (847108, 14), (847335, 16), (847342, 14), (847470, 15), (847821, 18),
    (849348, 14), (849621, 19), (850122, 22), (850257, 17), (850288, 20), (850386, 15), (850401, 15), (850429, 14),
    (850594, 15), (850852, 15), (851130, 16), (851175, 14), (851439, 14), (851581, 15), (851989, 16), (852102, 16),
    (852124, 14), (852241, 14), (852795, 15), (852816, 16), (852859, 15), (853560, 14), (853626, 14), (853768, 16),
    (853869, 14), (854022, 16), (854220, 15), (855121, 17), (855283, 16), (855441, 17), (855442, 14), (855613, 14),
    (856209, 15), (856278, 15), (856282, 14), (856344, 17), (856611, 14), (856683, 14), (856849, 15), (856938, 16),
    (856947, 14), (856990, 18), (857074, 18), (857155, 14), (857871, 14), (857884, 15), (858033, 17), (858243, 17),
    (858475, 15), (858691, 22), (859377, 14), (859504, 21), (859612, 15), (859728, 14), (859735, 14), (859771, 16),
    (859774, 15), (859855, 18), (860014, 14), (860106, 16), (860178, 17), (860221, 14), (860283, 16), (860314, 15),
    (860413, 22), (860500, 15), (860662, 14), (860734, 14), (861390, 15), (861996, 18), (862114, 19), (862687, 17),
    (862822, 15), (862839, 15), (862905, 22), (863037, 15), (863130, 14), (863523, 14), (864054, 14), (864183, 14),
    (864841, 16), (865333, 17), (865351, 16), (865359, 23), (865489, 16), (865764, 15), (865840, 19), (865975, 14),
    (866088, 15), (866173, 18), (866289, 15), (866332, 14), (866484, 14), (866488, 14), (866682, 16), (866901, 15),
    (867055, 15), (867144, 14), (867213, 16), (867280, 20), (867342, 14), (867793, 14), (867925, 16), (868168, 15),
    (868243, 14), (868405, 14), (868675, 14), (868833, 14), (869205, 18), (869215, 15), (869274, 19), (869304, 14),
    (869340, 16), (870033, 16), (870384, 16), (870519, 14), (870663, 15), (870750, 15), (871263, 23), (871264, 18),
    (871678, 19), (872676, 14), (872722, 15), (872938, 16), (873300, 15), (873309, 14), (873354, 20), (873462, 20),
    (873463, 15), (873660, 14), (873778, 14), (874000, 14), (874377, 14), (874395, 16), (874486, 17), (874632, 14),
    (874665, 22), (874666, 22), (874767, 15), (874800, 15), (874801, 14), (874836, 14), (874989, 19), (875125, 14),
    (875296, 16), (875557, 14), (875728, 14), (875835, 26), (876271, 15), (876457, 19), (876630, 14), (876981, 14),
    (877176, 14), (877810, 18), (878239, 16), (878817, 16), (879097, 16), (879454, 15), (879538, 14), (880146, 16),
    (880221, 16), (880318, 16), (880347, 14), (880470, 20), (880642, 18), (881131, 17), (881608, 19), (881644, 15),
    (881686, 14), (881991, 17), (882090, 15), (882091, 14), (882289, 14), (882364, 14), (882588, 14), (882859, 18),
    (882901, 17), (883029, 19), (883263, 15), (883317, 14), (883542, 17), (883561, 14), (883611, 16), (883669, 15),
    (884583, 17), (884791, 14), (884838, 15), (885046, 14), (885504, 14), (885523, 17), (885601, 15), (885658, 16),
    (886015, 14), (886122, 16), (886167, 14), (886231, 18), (886257, 15), (886302, 17), (886557, 15), (886573, 14),
    (886827, 26), (887359, 15), (887467, 16), (887476, 18), (887851, 16), (888517, 21), (888537, 14), (889015, 14),
    (889087, 14), (889281, 17), (889408, 15), (890067, 14), (890149, 23), (890202, 23), (890218, 14), (890302, 18),
    (890703, 14), (890838, 14), (891081, 14), (891082, 14), (891361, 15), (891468, 14), (892008, 17), (892162, 17),
    (892182, 16), (892297, 17), (892332, 14), (892416, 14), (892540, 15), (892792, 15), (893035, 14), (893145, 16),
    (893224, 14), (893388, 16), (893389, 16), (893592, 14), (893683, 18), (893748, 17), (893836, 16), (893953, 16),
    (893964, 26), (894060, 14), (894195, 18), (894196, 17), (894334, 16), (894349, 14), (894484, 14), (894730, 22),
    (895305, 15), (895411, 14), (895575, 17), (895576, 15), (895627, 15), (895644, 15), (895710, 21), (895711, 18),
    (895729, 20), (896023, 18), (896140, 18), (896151, 16), (896184, 14), (896215, 14), (896439, 20), (896440, 16),
    (896502, 15), (896710, 14), (896752, 21), (896764, 15), (896790, 15), (897102, 14), (897111, 17), (897192, 21),
    (897193, 14), (897264, 18), (897493, 14), (897705, 14), (897916, 15), (897922, 15), (897960, 14), (898051, 14),
    (898897, 15), (898966, 22), (899101, 14), (899289, 14), (899679, 18), (899680, 16), (899785, 14), (900030, 15),
    (900108, 19), (900481, 14), (900504, 21), (900814, 15), (901080, 15), (901327, 14), (901368, 15), (901485, 21),
    (901638, 17), (901659, 15), (901777, 15), (901972, 14), (902340, 16), (903001, 17), (903244, 16), (903811, 14),
    (904068, 14), (904069, 17), (904170, 14), (904278, 16), (904699, 14), (904725, 16), (905347, 15), (905419, 14),
    (905422, 18), (905430, 17), (905431, 17), (905584, 16), (906013, 14), (906241, 14), (906267, 14), (906268, 25),
    (906519, 15), (907042, 14), (907065, 16), (907119, 16), (907200, 14), (907201, 14), (908101, 18), (908581, 18),
    (908770, 14), (909099, 16), (909399, 14), (909450, 15), (910488, 15), (911173, 15), (911179, 19), (911439, 14),
    (911533, 16), (911613, 17), (911692, 14), (911844, 15), (911845, 22), (912073, 18), (912609, 16), (912712, 15),
    (912718, 16), (912816, 14), (912817, 14), (912951, 15), (912952, 15), (912988, 17), (913230, 14), (913269, 16),
    (913519, 16), (913879, 16), (914248, 15), (914988, 14), (915310, 17), (915732, 15), (916122, 19), (916123, 15),
    (916141, 15), (916204, 14), (916435, 19), (916590, 14), (916600, 15), (917110, 17), (917292, 14), (917712, 19),
    (918135, 17), (918136, 17), (918328, 14), (918733, 19), (918823, 17), (918904, 15), (918927, 18), (919135, 16),
    (919332, 14), (919362, 15), (919363, 17), (919462, 14), (919549, 15), (920241, 14), (920304, 14), (920385, 17),
    (920439, 19), (920727, 14), (921007, 15), (921414, 14), (921468, 18), (922683, 18), (922684, 14), (923436, 14),
    (923481, 15), (923494, 16), (924204, 20), (924382, 15), (924735, 14), (924813, 14), (924870, 17), (925024, 15),
    (925113, 17), (925114, 14), (925831, 15), (925923, 14), (925924, 22), (926104, 15), (926202, 18), (926344, 15),
    (926667, 19), (926833, 17), (927139, 15), (927154, 15), (927370, 15), (927729, 22), (927784, 15), (928017, 14),
    (928080, 18), (928254, 15), (928264, 17), (928291, 17), (928389, 14), (928513, 14), (928534, 15), (928539, 14),
    (928584, 20), (928944, 14), (928945, 17), (928989, 15), (929442, 14), (929712, 14), (929719, 20), (929862, 15),
    (929989, 16), (930069, 14), (930171, 15), (930522, 15), (930961, 14), (931656, 15), (931662, 16), (931771, 17),
    (931782, 19), (932229, 14), (932358, 15), (932403, 17), (932806, 15), (932890, 15), (932913, 16), (932914, 15),
    (933049, 14), (933394, 15), (933403, 14), (933444, 14), (933778, 14), (933853, 17), (934015, 16), (934038, 18),
    (934167, 15), (934173, 20), (934174, 20), (934582, 16), (934590, 14), (934777, 14), (934815, 14), (934950, 15),
    (935301, 16), (935343, 14), (935506, 22), (935679, 15), (935868, 16), (936156, 17), (936157, 15), (936229, 18),
    (937395, 16), (937530, 22), (937692, 14), (937819, 17), (937938, 20), (938548, 19), (938587, 14), (938919, 15),
    (938956, 14), (939060, 15), (939150, 16), (939189, 15), (939195, 14), (939270, 14), (939288, 17), (939691, 16),
    (939870, 16), (940446, 18), (940657, 14), (940693, 16), (941040, 18), (942483, 17), (942660, 14), (943420, 18),
    (943570, 14), (943632, 14), (943644, 19), (943840, 15), (944095, 14), (944361, 15), (944380, 23), (944418, 19),
    (944649, 14), (944650, 16), (944784, 15), (944820, 16), (944877, 15), (945307, 15), (945706, 16), (945876, 15),
    (946011, 14), (946408, 14), (946441, 16), (946452, 19), (946516, 16), (946684, 15), (947728, 18), (948136, 15),
    (948217, 15), (948352, 15), (948457, 14), (948469, 16), (948537, 15), (948628, 17), (948703, 18), (948816, 14),
    (949251, 15), (949351, 14), (950131, 18), (950629, 14), (950979, 19), (951274, 14), (951303, 17), (951408, 16),
    (951454, 15), (951511, 17), (951589, 14), (951960, 17), (951975, 15), (952084, 14), (952086, 14), (952272, 18),
    (952273, 14), (952437, 15), (952438, 19), (952506, 14), (952510, 15), (952516, 17), (952732, 17), (953002, 16),
    (953086, 16), (953190, 15), (953245, 19), (953397, 15), (953398, 19), (953532, 16), (953533, 15), (953850, 30),
    (954112, 16), (954273, 17), (954460, 14), (954541, 16), (954567, 14), (954633, 16), (954676, 17), (954693, 14),
    (954697, 15), (954984, 15), (955188, 14), (955189, 18), (955233, 16), (955732, 15), (955840, 19), (955912, 15),
    (955956, 14), (956151, 17), (956286, 15), (956448, 14), (956962, 16), (957187, 18), (957513, 19), (957621, 14),
    (957864, 14), (957946, 17), (957999, 16), (958293, 14), (958342, 17), (958636, 15), (958909, 14), (958971, 14),
    (959157, 14), (959670, 18), (960376, 14), (960417, 16), (960457, 15), (960688, 16), (960780, 15), (960822, 16),
    (960834, 16), (960885, 17), (960942, 18), (961020, 17), (961266, 14), (961389, 14), (961579, 14), (962050, 15),
    (962068, 14), (962203, 17), (962469, 15), (962802, 14), (963103, 15), (963130, 18), (963774, 14), (963936, 14),
    (964044, 17), (964062, 14), (964074, 17), (964110, 17), (964179, 14), (964180, 14), (964633, 16), (965034, 16),
    (965290, 14), (965317, 16), (965406, 21), (965628, 14), (966367, 15), (966486, 19), (966658, 15), (966820, 15),
    (966843, 15), (966934, 14), (967018, 14), (967095, 17), (967248, 16), (967689, 17), (967827, 16), (968448, 14),
    (969679, 14), (969691, 17), (970012, 14), (970228, 17), (970312, 15), (970582, 19), (970741, 14), (970957, 16),
    (971032, 14), (971064, 14), (971221, 15), (971311, 16), (971542, 15), (971724, 15), (971767, 17), (972120, 15),
    (972199, 16), (972927, 16), (972928, 16), (973251, 17), (973404, 20), (973711, 16), (974037, 14), (974224, 15),
    (974359, 15), (975045, 18), (975325, 18), (975484, 14), (975511, 17), (975843, 17), (975969, 16), (976324, 14),
    (976648, 16), (976783, 14), (976870, 17), (977377, 16), (977475, 15), (977512, 17), (977547, 20), (977682, 14),
    (977683, 14), (978184, 18), (978592, 14), (978814, 15), (978841, 14), (978885, 24), (979129, 14), (979155, 14),
    (979641, 19), (979743, 17), (979776, 15), (980101, 15), (980625, 16), (981001, 21), (981621, 14), (981733, 14),
    (981795, 14), (981886, 17), (981930, 15), (981975, 15), (982210, 14), (982281, 15), (982287, 16), (982702, 18),
    (982800, 18), (982936, 14), (982998, 18), (983253, 15), (983587, 18), (983757, 14), (983919, 17), (984213, 15),
    (984243, 15), (984387, 14), (984430, 16), (984514, 18), (984582, 17), (984780, 15), (984973, 15), (985116, 15),
    (985242, 14), (985243, 16), (985311, 14), (985375, 14), (985377, 16), (985393, 14), (985602, 15), (986338, 14),
    (986419, 14), (986617, 14), (986931, 15), (987510, 14), (987583, 14), (987696, 14), (987808, 14), (988131, 16),
    (988564, 14), (988617, 14), (988618, 16), (988842, 16), (988911, 15), (988956, 20), (988965, 22), (989118, 15),
    (989253, 17), (989263, 14), (989281, 15), (989571, 14), (990010, 15), (990288, 15), (990423, 14), (990669, 14),
    (990994, 14), (991278, 15), (991326, 19), (991855, 16), (992443, 14), (992452, 14), (992749, 19), (992827, 14),
    (992865, 17), (994144, 14), (994279, 16), (994599, 22), (994917, 15), (995205, 19), (995206, 18), (995278, 18),
    (995329, 14), (995517, 17), (995607, 15), (995608, 15), (996337, 14), (996709, 19), (996732, 17), (996867, 17),
    (996868, 19), (996879, 14), (996915, 14), (997381, 14), (997795, 15), (998005, 22), (998064, 20), (998238, 16),
    (998373, 19), (998515, 14), (998523, 14), (998524, 14), (998659, 17), (998896, 17), (998919, 14), (999171, 22),
    (999495, 14), (999783, 14), (999895, 18), (999900, 14), (1000053, 18), (1000192, 15), (1000251, 16), (1000386, 24),
    (1000620, 14), (1000632, 29), (1000755, 15), (1001127, 15), (1001280, 17), (1001532, 14), (1001640, 14), (1002160, 14),
    (1002169, 15), (1002342, 15), (1002618, 21), (1002936, 14), (1003132, 16), (1003270, 16), (1003302, 14), (1003467, 15),
    (1003476, 20), (1003602, 14), (1003621, 15), (1004197, 15), (1004220, 15), (1004355, 15), (1004356, 15), (1004572, 15),
    (1004755, 14), (1005123, 14), (1005534, 14), (1006635, 15), (1006750, 16), (1007023, 14), (1007248, 15), (1007271, 14),
    (1007401, 19), (1007491, 17), (1007518, 19), (1007676, 14), (1007893, 17), (1008058, 15), (1008093, 15), (1008289, 14),
    (1008648, 15), (1009183, 19), (1009588, 16), (1009705, 14), (1009854, 15), (1010028, 15), (1010260, 14), (1010323, 14),
    (1010398, 14), (1010434, 17), (1010488, 14), (1010587, 14), (1011081, 16), (1011231, 16), (1011232, 18), (1011934, 14),
    (1012135, 15), (1012351, 14), (1012864, 19), (1012899, 14), (1013314, 16), (1013322, 19), (1013403, 17), (1013616, 18),
    (1013646, 15), (1013682, 14), (1014033, 14), (1014454, 14), (1014600, 14), (1014781, 28), (1014877, 15), (1014888, 16),
    (1014889, 16), (1015005, 16), (1015291, 16), (1015803, 14), (1016011, 15), (1016155, 18), (1016239, 21), (1016262, 16),
    (1016670, 14), (1017148, 16), (1017342, 26), (1017685, 15), (1017958, 16), (1018020, 14), (1018126, 16), (1018495, 14),
    (1018719, 16), (1019142, 18), (1019722, 14), (1019772, 16), (1019829, 17), (1019872, 15), (1019883, 15), (1020118, 25),
    (1020151, 16), (1020286, 14), (1020393, 16), (1020501, 14), (1020628, 22), (1020682, 14), (1021252, 17), (1021341, 14),
    (1021342, 14), (1021392, 17), (1021576, 14), (1021851, 15), (1021852, 16), (1022251, 15), (1022268, 19), (1022797, 15),
    (1023070, 14), (1023111, 18), (1023381, 19), (1023510, 16), (1023579, 16), (1024255, 17), (1024455, 14), (1024482, 15),
    (1024519, 17), (1025389, 14), (1026144, 14), (1026432, 22), (1026630, 16), (1026768, 16), (1026931, 14), (1026999, 18),
    (1027269, 14), (1027404, 16), (1027605, 14), (1027776, 23), (1028134, 15), (1028277, 14), (1028728, 18), (1028862, 14),
    (1029537, 15), (1029654, 16), (1029711, 15), (1029963, 16), (1030006, 15), (1030077, 15), (1030078, 15), (1030081, 15),
    (1030117, 14), (1030243, 15), (1030270, 14), (1030599, 15), (1030644, 16), (1030869, 15), (1030927, 16), (1031004, 17),
    (1031016, 14), (1031124, 18), (1031745, 14), (1031950, 16), (1032453, 14), (1032588, 16), (1032589, 17), (1032760, 15),
    (1033920, 14), (1033996, 14), (1034221, 16), (1034688, 15), (1034892, 17), (1035031, 15), (1035045, 14), (1035180, 14),
    (1035838, 14), (1035922, 16), (1036107, 15), (1036561, 14), (1036596, 15), (1036651, 17), (1036731, 14), (1036759, 15),
    (1036918, 14), (1036921, 15), (1037368, 21), (1037461, 15), (1037475, 14), (1037560, 14), (1037565, 17), (1037566, 19),
    (1037782, 19), (1038421, 18), (1038792, 17), (1039143, 16), (1039150, 15), (1039512, 14), (1039566, 15), (1039674, 16),
    (1039917, 14), (1040050, 15), (1040052, 16), (1040076, 17), (1040277, 14), (1040323, 15), (1040646, 14), (1040970, 14),
    (1041201, 15), (1041259, 15), (1041850, 16), (1041988, 15), (1042506, 14), (1042636, 17), (1042753, 15), (1042795, 17),
    (1042806, 14), (1042833, 14), (1043292, 17), (1043320, 14), (1043479, 21), (1043635, 15), (1043695, 22), (1043713, 15),
    (1043794, 14), (1044048, 15), (1044172, 15), (1044292, 17), (1044364, 14), (1044426, 15), (1044427, 14), (1044846, 14),
    (1044981, 14), (1045072, 17), (1045315, 14), (1045822, 18), (1046178, 15), (1046313, 15), (1046362, 17), (1046451, 14),
    (1046559, 14), (1047288, 15), (1047531, 17), (1047667, 15), (1047766, 16), (1047891, 15), (1048546, 16), (1048825, 17),
    (1049718, 14), (1049869, 14), (1050256, 14), (1050375, 14), (1050447, 15), (1050493, 14), (1050699, 14), (1050732, 17),
    (1050921, 15), (1050933, 18), (1051147, 20), (1051605, 14), (1051633, 14), (1051779, 14), (1051812, 14), (1051813, 14),
    (1051947, 19), (1051948, 17), (1051983, 15), (1052265, 14), (1052577, 18), (1052688, 14), (1052875, 15), (1052913, 15),
    (1052982, 17), (1053012, 15), (1053048, 17), (1053399, 14), (1053418, 15), (1053441, 14), (1053604, 19), (1053648, 14),
    (1054174, 14), (1054197, 17), (1054228, 14), (1054521, 16), (1054566, 17), (1054657, 15), (1055386, 14), (1055928, 14),
    (1056036, 15), (1056430, 16), (1056604, 14), (1056685, 16), (1057017, 14), (1057243, 14), (1057330, 14), (1057386, 18),
    (1057465, 14), (1057494, 14), (1057564, 15), (1057945, 18), (1058755, 14), (1058832, 15), (1058833, 15), (1058872, 16),
    (1059237, 21), (1059241, 14), (1059300, 14), (1059435, 15), (1059436, 15), (1059600, 18), (1059681, 15), (1059735, 14),
    (1059804, 25), (1060353, 15), (1060464, 14), (1060816, 14), (1061545, 14), (1061667, 17), (1062181, 19), (1062193, 16),
    (1062351, 15), (1062477, 15), (1062525, 14), (1062670, 14), (1062805, 15), (1062811, 14), (1062975, 16), (1063048, 14),
    (1063314, 17), (1063378, 14), (1063449, 14), (1063512, 16), (1063704, 15), (1064109, 14), (1064110, 15), (1064550, 18),
    (1064614, 16), (1064623, 16), (1065258, 14), (1066162, 15), (1066320, 21), (1066563, 15), (1066725, 15), (1066899, 16),
    (1067214, 14), (1067223, 15), (1067365, 16), (1067580, 20), (1068093, 19), (1068229, 19), (1068502, 14), (1068643, 19),
    (1069309, 16), (1069401, 16), (1069455, 14), (1069506, 21), (1069563, 14), (1069768, 14), (1069939, 15), (1069965, 20),
    (1070058, 14), (1070182, 22), (1070235, 19), (1070983, 15), (1071111, 15), (1071343, 17), (1071462, 17), (1071877, 17),
    (1072387, 15), (1072723, 15), (1072774, 14), (1072858, 14), (1073011, 15), (1073101, 16), (1073170, 18), (1073298, 16),
    (1073668, 16), (1073740, 14), (1073899, 25), (1074006, 18), (1074204, 16), (1074258, 16), (1074339, 18), (1074340, 18),
    (1074384, 14), (1074640, 22), (1075107, 14), (1075611, 17), (1075962, 14), (1076044, 15), (1076097, 16), (1076098, 16),
    (1076113, 14), (1076197, 17), (1076241, 15), (1076248, 16), (1076599, 19), (1076619, 15), (1077177, 15), (1077472, 18),
    (1077570, 15), (1077849, 20), (1077961, 15), (1078056, 15), (1078191, 14), (1078227, 14), (1078438, 20), (1078471, 14),
    (1078474, 15), (1078632, 14), (1078806, 19), (1078920, 14), (1078921, 15), (1079040, 15), (1079364, 14), (1079731, 18),
    (1080336, 17), (1080390, 14), (1080391, 14), (1080499, 17), (1080702, 14), (1081215, 23), (1081425, 15), (1081621, 15),
    (1081846, 16), (1081876, 15), (1082172, 21), (1082208, 14), (1082431, 16), (1082494, 15), (1082559, 15), (1082566, 16),
    (1082577, 17), (1082628, 14), (1082685, 15), (1083403, 17), (1083414, 14), (1083415, 14), (1083531, 14), (1083726, 15),
    (1084033, 14), (1084189, 25), (1084584, 14), (1084834, 21), (1085248, 14), (1085346, 20), (1085347, 14), (1085787, 16),
    (1085845, 16), (1085917, 18), (1085925, 17), (1085977, 22), (1086238, 14), (1086825, 14), (1087183, 14), (1087371, 19),
    (1088326, 14), (1088680, 14), (1088703, 14), (1089120, 14), (1089127, 14), (1089162, 14), (1089370, 16), (1089693, 14),
    (1089859, 14), (1090054, 16), (1090270, 15), (1090299, 14), (1090378, 14), (1090422, 19), (1090783, 16), (1091943, 15),
    (1092406, 14), (1092541, 15), (1092981, 18), (1093270, 15), (1093288, 14), (1093494, 15), (1093563, 18), (1094439, 14),
    (1094535, 15), (1094790, 15), (1095124, 14), (1095147, 17), (1095282, 14), (1095283, 14), (1095475, 15), (1095727, 14),
    (1095970, 16), (1096074, 14), (1096119, 17), (1096123, 15), (1096282, 14), (1096420, 16), (1096510, 18), (1096609, 15),
    (1096615, 21), (1097451, 24), (1098154, 14), (1098192, 15), (1098489, 15), (1098877, 18), (1099035, 16), (1099233, 19),
    (1099326, 16), (1099372, 17), (1099695, 14), (1099830, 18), (1099831, 15), (1099849, 14), (1099893, 15), (1100028, 14),
    (1100073, 23), (1100575, 26), (1100583, 19), (1100641, 14), (1100898, 17), (1100899, 14), (1100983, 18), (1101033, 14),
    (1101844, 14), (1102260, 16), (1102261, 15), (1102284, 15), (1102368, 15), (1102635, 15), (1102770, 14), (1102771, 14),
    (1102843, 16), (1102978, 16), (1102989, 22), (1103070, 14), (1103071, 14), (1103098, 15), (1103170, 20), (1103214, 15),
    (1103349, 15), (1103700, 14), (1104031, 26), (1104286, 15), (1104517, 17), (1104876, 14), (1105411, 14), (1105500, 14),
    (1105660, 15), (1105686, 15), (1105731, 17), (1105794, 14), (1105816, 14), (1106091, 15), (1106092, 17), (1106337, 16),
    (1106589, 14), (1106859, 14), (1106866, 14), (1107318, 16), (1107598, 14), (1107793, 15), (1108363, 21), (1108521, 14),
    (1108522, 16), (1108674, 15), (1108821, 15), (1108918, 15), (1108929, 21), (1109496, 20), (1109505, 16), (1109542, 16),
    (1109748, 17), (1109782, 17), (1109902, 17), (1109953, 14), (1110037, 15), (1110061, 14), (1110196, 17), (1110261, 17),
    (1110541, 14), (1111000, 15), (1111078, 22), (1111162, 14), (1111576, 17), (1111924, 15), (1112061, 22), (1112536, 17),
    (1112562, 14), (1112653, 20), (1112826, 16), (1113223, 14), (1113277, 14), (1113940, 17), (1114122, 14), (1114354, 19),
    (1114426, 15), (1114839, 15), (1115158, 15), (1115256, 15), (1115653, 14), (1115734, 18), (1116162, 21), (1116207, 22),
    (1116297, 18), (1116417, 14), (1116471, 14), (1116666, 26), (1117071, 15), (1117269, 17), (1117804, 20), (1118649, 20),
    (1118784, 14), (1119043, 14), (1119378, 16), (1119402, 14), (1120311, 22), (1120440, 16), (1120720, 18), (1121242, 17),
    (1121526, 14), (1121527, 14), (1121796, 19), (1121932, 15), (1121935, 14), (1122168, 14), (1122454, 14), (1122561, 25),
    (1123023, 15), (1123156, 14), (1123174, 14), (1123221, 21), (1123497, 14), (1123663, 14), (1123831, 15), (1123969, 16),
    (1123984, 22), (1124482, 14), (1124554, 14), (1124875, 14), (1125364, 14), (1125684, 16), (1125850, 15), (1125948, 19),
    (1126191, 18), (1126263, 14), (1126398, 15), (1126542, 16), (1126819, 14), (1127034, 15), (1127155, 17), (1127277, 19),
    (1127278, 14), (1127664, 14), (1127692, 17), (1127791, 15), (1127952, 15), (1128421, 16), (1129014, 17), (1129179, 15),
    (1129231, 15), (1129284, 14), (1129419, 16), (1129657, 14), (1129663, 17), (1129720, 16), (1129782, 17), (1130160, 15),
    (1130224, 14), (1130233, 17), (1130256, 14), (1130274, 15), (1130337, 16), (1130391, 17), (1130392, 20), (1130511, 16),
    (1130608, 14), (1130646, 14), (1131688, 16), (1131744, 17), (1131823, 14), (1131844, 14), (1132335, 15), (1132473, 14),
    (1132789, 16), (1132959, 16), (1132987, 14), (1133055, 14), (1133059, 16), (1133113, 14), (1133446, 14), (1133460, 17),
    (1133595, 18), (1134109, 14), (1134334, 14), (1135066, 14), (1135093, 16), (1135174, 17), (1135290, 14), (1135378, 17),
    (1135489, 19), (1135668, 14), (1135783, 14), (1136025, 17), (1136100, 15), (1136226, 18), (1136836, 16), (1137523, 17),
    (1137835, 14), (1137870, 18), (1138032, 18), (1138167, 15), (1138465, 15), (1138726, 17), (1139215, 15), (1139385, 15),
    (1139421, 14), (1139490, 15), (1139616, 14), (1139745, 14), (1140166, 14), (1140250, 15), (1140670, 18), (1140925, 16),
    (1141083, 15), (1141479, 17), (1141480, 14), (1141614, 15), (1142050, 14), (1142128, 15), (1142344, 15), (1142355, 14),
    (1142463, 14), (1142464, 14), (1142587, 14), (1143261, 16), (1143315, 14), (1143396, 15), (1143805, 16), (1143967, 21),
    (1143990, 28), (1144081, 18), (1144593, 18), (1144767, 17), (1144866, 15), (1144902, 14), (1145287, 21), (1145295, 17),
    (1145367, 15), (1145595, 14), (1145703, 14), (1146727, 18), (1147347, 14), (1147375, 14), (1147459, 14), (1147729, 14),
    (1147944, 17), (1148061, 14), (1148179, 15), (1148368, 14), (1148419, 21), (1149012, 18), (1149114, 16), (1149147, 14),
    (1149222, 14), (1149319, 28), (1149348, 14), (1149471, 16), (1149843, 15), (1150992, 14), (1151523, 18), (1151856, 15),
    (1152030, 14), (1152235, 14), (1152543, 14), (1152612, 14), (1152642, 14), (1153116, 14), (1153584, 14), (1153795, 16),
    (1153839, 18), (1153930, 15), (1154173, 15), (1154379, 15), (1154524, 15), (1154622, 17), (1154659, 14), (1154776, 14),
    (1155168, 14), (1155172, 15), (1155259, 23), (1155331, 16), (1155739, 15), (1155979, 14), (1155988, 15), (1156581, 15),
    (1156788, 14), (1157248, 14), (1157538, 15), (1157899, 20), (1158015, 14), (1158148, 14), (1158150, 15), (1158591, 14),
    (1158768, 15), (1158879, 15), (1158880, 19), (1158898, 15), (1159033, 14), (1159068, 14), (1159230, 15), (1159357, 15),
    (1159624, 14), (1159849, 16), (1160082, 15), (1160083, 15), (1160596, 16), (1160604, 14), (1161066, 17), (1161085, 22),
    (1161309, 15), (1161360, 17), (1161417, 19), (1161534, 14), (1161729, 14), (1161820, 14), (1161927, 14), (1162119, 14),
    (1162120, 14), (1162146, 16), (1162147, 16), (1162389, 14), (1162390, 14), (1162398, 14), (1162458, 15), (1163566, 17),
    (1164078, 14), (1164099, 16), (1164241, 15), (1164306, 23), (1164519, 14), (1164982, 15), (1165185, 15), (1165278, 17),
    (1165629, 15), (1165638, 19), (1165711, 20), (1165764, 14), (1165765, 14), (1165995, 16), (1166103, 14), (1166367, 16),
    (1166410, 16), (1166428, 17), (1166508, 22), (1166509, 15), (1166647, 15), (1166842, 15), (1167412, 16), (1167435, 16),
    (1167858, 17), (1167870, 17), (1167921, 16), (1167978, 18), (1168141, 17), (1168183, 15), (1168372, 20), (1168867, 14),
    (1169002, 14), (1169031, 16), (1169109, 18), (1169310, 15), (1169590, 17), (1169622, 15), (1169815, 15), (1169877, 16),
    (1169896, 14), (1170012, 17), (1170292, 14), (1170328, 15), (1170369, 20), (1170541, 15), (1170625, 15), (1171291, 15),
    (1171839, 17), (1172245, 14), (1172421, 14), (1172476, 15), (1172755, 15), (1173055, 17), (1173171, 16), (1173591, 25),
    (1173726, 16), (1174342, 15), (1174528, 17), (1174942, 15), (1175385, 19), (1175592, 14), (1175662, 18), (1176043, 17),
    (1176120, 18), (1177186, 15), (1177201, 15), (1177335, 17), (1177336, 14), (1177339, 14), (1178146, 17), (1178562, 14),
    (1178787, 14), (1179307, 15), (1179316, 14), (1179360, 14), (1179732, 20), (1180083, 14), (1180279, 14), (1180417, 14),
    (1180614, 15), (1180749, 14), (1181016, 17), (1181260, 15), (1181344, 14), (1181367, 14), (1181502, 14), (1181503, 14),
    (1181719, 14), (1181802, 18), (1182073, 15), (1182145, 14), (1182205, 14), (1182223, 16), (1182546, 17), (1183096, 14),
    (1183168, 21), (1183531, 14), (1183854, 15), (1183989, 14), (1184170, 18), (1184526, 15), (1184638, 14), (1185012, 14),
    (1185205, 15), (1185321, 20), (1185394, 18), (1185448, 30), (1185591, 17), (1185948, 14), (1186204, 16), (1186735, 14),
    (1186840, 23), (1186852, 16), (1187253, 14), (1187310, 14), (1187470, 15), (1187542, 15), (1187553, 14), (1187577, 15),
    (1187635, 15), (1187661, 14), (1188171, 16), (1188702, 15), (1188831, 16), (1188837, 14), (1189282, 15), (1189579, 15),
    (1189593, 19), (1189728, 18), (1190046, 14), (1190461, 15), (1190694, 19), (1190829, 14), (1191180, 14), (1191396, 15),
    (1191703, 18), (1191747, 14), (1192024, 18), (1192036, 14), (1192837, 15), (1192950, 20), (1193158, 20), (1193167, 16),
    (1193205, 15), (1193302, 16), (1193817, 14), (1194295, 16), (1194534, 14), (1194798, 16), (1194832, 16), (1195030, 34),
    (1195068, 14), (1195149, 19), (1195167, 14), (1195642, 15), (1195726, 14), (1195749, 15), (1195885, 14), (1196325, 14),
    (1196883, 19), (1196904, 14), (1197019, 14), (1197022, 16), (1197030, 15), (1197217, 15), (1197265, 15), (1197514, 17),
    (1197648, 22), (1197775, 14), (1197829, 23), (1198596, 14), (1199056, 15), (1199313, 14), (1199314, 18), (1199523, 14),
    (1200240, 18), (1200375, 14), (1200663, 14), (1200675, 16), (1200676, 16), (1200783, 16), (1200784, 14), (1201099, 15),
    (1201177, 20), (1201230, 14), (1201258, 14), (1201404, 14), (1201636, 15), (1201666, 17), (1201728, 19), (1202320, 14),
    (1202536, 16), (1203580, 15), (1203816, 16), (1203826, 15), (1203951, 16), (1204078, 18), (1204146, 14), (1204582, 18),
    (1204695, 14), (1204888, 20), (1205119, 16), (1205281, 17), (1205794, 21), (1206009, 19), (1206084, 18), (1206283, 14),
    (1206535, 15), (1206684, 14), (1206939, 16), (1207089, 16), (1207090, 16), (1207218, 16), (1207225, 16), (1207228, 17),
    (1207264, 16), (1207318, 14), (1207390, 16), (1207417, 17), (1207746, 17), (1207854, 15), (1208016, 16), (1208062, 14),
    (1208074, 17), (1208451, 15), (1208475, 16), (1208764, 15), (1209097, 18), (1209123, 16), (1209415, 14), (1209447, 16),
    (1209493, 17), (1209577, 16), (1210576, 15), (1210977, 19), (1211284, 14), (1211691, 14), (1211835, 20), (1211842, 16),
    (1212537, 17), (1212957, 14), (1213069, 17), (1213671, 14), (1213708, 16), (1213978, 15), (1214172, 14), (1214577, 17),
    (1214622, 19), (1214713, 20), (1214794, 16), (1214929, 16), (1215081, 14), (1215351, 18), (1215486, 14), (1215549, 15),
    (1215568, 14), (1215684, 14), (1216297, 18), (1216408, 16), (1216713, 15), (1216821, 19), (1216948, 14), (1217197, 14),
    (1217470, 14), (1218045, 14), (1218406, 16), (1218681, 16), (1218726, 20), (1218997, 18), (1219194, 15), (1219627, 17),
    (1219900, 15), (1219942, 17), (1219953, 14), (1219980, 14), (1220058, 15), (1220059, 20), (1220439, 18), (1220583, 16),
    (1220842, 16), (1220860, 16), (1220941, 17), (1221087, 15), (1221319, 18), (1221411, 15), (1221438, 14), (1221439, 14),
    (1221511, 16), (1221573, 15), (1221912, 15), (1222014, 14), (1222078, 15), (1222087, 19), (1222365, 14), (1222537, 16),
    (1222699, 15), (1222974, 14), (1223029, 14), (1223220, 14), (1223262, 14), (1223325, 14), (1223568, 16), (1223829, 15),
    (1224327, 17), (1224813, 14), (1224814, 14), (1224913, 14), (1224957, 17), (1225038, 19), (1225234, 16), (1225449, 23),
    (1225558, 16), (1225693, 16), (1226622, 14), (1226865, 14), (1227232, 15), (1227403, 16), (1227603, 14), (1227640, 20),
    (1227757, 14), (1228072, 16), (1228671, 15), (1228689, 14), (1228864, 21), (1229061, 17), (1229283, 15), (1229341, 17),
    (1229377, 19), (1229419, 23), (1229724, 19), (1229943, 14), (1230060, 18), (1230588, 17), (1230888, 17), (1230924, 14),
    (1231321, 21), (1231344, 19), (1231375, 15), (1231470, 16), (1231803, 15), (1231804, 15), (1232928, 14), (1233063, 14),
    (1233183, 15), (1233354, 14), (1233577, 14), (1233751, 15), (1234164, 14), (1234305, 16), (1234390, 16), (1234440, 14),
    (1234477, 18), (1234515, 15), (1234533, 16), (1234693, 18), (1234711, 14), (1234719, 14), (1234936, 14), (1235092, 14),
    (1235425, 16), (1236019, 19), (1236096, 14), (1236235, 18), (1236285, 14), (1236388, 15), (1236658, 16), (1236828, 15),
    (1237153, 15), (1237836, 17), (1237855, 16), (1237905, 17), (1238665, 14), (1238692, 16), (1238877, 20), (1239085, 17),
    (1239132, 21), (1239328, 19), (1239606, 29), (1239798, 14), (1239894, 14), (1239895, 17), (1239958, 15), (1240029, 27),
    (1240122, 18), (1240195, 15), (1240266, 15), (1240968, 14), (1241121, 16), (1241122, 16), (1241194, 16), (1241256, 14),
    (1241257, 14), (1241497, 16), (1241730, 15), (1242145, 14), (1242405, 18), (1243038, 14), (1243575, 14), (1243702, 14),
    (1243710, 18), (1243782, 18), (1244496, 16), (1244497, 17), (1244721, 14), (1244844, 15), (1245649, 16), (1245790, 16),
    (1246302, 17), (1246359, 14), (1246548, 18), (1246653, 14), (1246699, 16), (1246834, 14), (1246915, 15), (1247205, 14),
    (1247427, 14), (1247517, 16), (1247518, 16), (1247817, 14), (1247886, 16), (1247977, 15), (1248247, 14), (1248643, 20),
    (1248744, 18), (1248778, 20), (1249534, 14), (1249626, 16), (1249705, 15), (1249938, 14), (1250023, 14), (1250158, 17),
    (1250248, 18), (1250433, 15), (1250434, 14), (1250478, 29), (1250509, 15), (1250571, 14), (1250734, 17), (1250752, 14),
    (1250796, 16), (1250815, 14), (1250887, 17), (1250976, 15), (1251004, 15), (1251057, 16), (1251058, 14), (1251396, 15),
    (1251531, 17), (1252210, 15), (1252345, 16), (1252458, 17), (1253245, 19), (1253344, 14), (1253583, 15), (1253746, 14),
    (1253974, 20), (1254079, 18), (1254117, 16), (1254252, 18), (1254402, 17), (1254538, 16), (1254619, 17), (1254996, 14),
    (1255203, 16), (1255305, 18), (1255585, 15), (1255618, 15), (1255662, 18), (1255702, 14), (1255932, 21), (1256067, 17),
    (1256068, 21), (1256130, 15), (1256187, 15), (1256265, 15), (1256266, 15), (1256511, 14), (1256634, 14), (1256878, 14),
    (1257357, 14), (1257492, 17), (1257519, 18), (1257645, 14), (1257646, 19), (1257843, 20), (1258221, 14), (1258375, 15),
    (1258768, 14), (1259019, 16), (1259023, 14), (1259181, 15), (1259319, 23), (1259355, 14), (1259578, 19), (1259716, 19),
    (1259833, 14), (1260550, 14), (1260873, 14), (1261164, 16), (1261180, 15), (1261731, 14), (1261981, 14), (1262088, 17),
    (1262493, 17), (1262494, 17), (1262934, 15), (1262992, 14), (1263124, 14), (1263385, 15), (1263600, 14), (1263693, 14),
    (1263772, 14), (1263972, 14), (1264195, 14), (1264330, 16), (1264473, 14), (1264518, 15), (1265133, 14), (1265257, 15),
    (1265332, 17), (1265467, 14), (1265986, 22), (1266042, 17), (1266139, 15), (1266273, 14), (1266274, 17), (1266309, 17),
    (1266517, 14), (1266787, 17), (1267012, 15), (1267201, 16), (1267417, 15), (1267444, 14), (1267524, 15), (1267525, 15),
    (1267813, 14), (1267930, 14), (1268173, 14), (1268464, 17), (1268542, 14), (1268626, 15), (1268784, 14), (1269469, 14),
    (1269553, 16), (1269604, 14), (1269688, 14), (1270281, 14), (1270498, 15), (1270570, 17), (1270729, 14), (1270884, 14),
    (1270894, 15), (1271376, 17), (1271818, 16), (1272006, 17), (1272115, 14), (1272271, 15), (1272303, 15), (1272477, 17),
    (1272874, 15), (1272928, 17), (1273078, 17), (1273198, 19), (1273270, 17), (1273521, 14), (1273567, 14), (1273761, 17),
    (1273762, 19), (1274005, 14), (1274535, 22), (1274886, 15), (1275021, 17), (1275762, 16), (1276024, 14), (1276030, 15),
    (1276165, 15), (1276272, 17), (1276519, 14), (1276689, 17), (1276842, 14), (1276996, 17), (1277094, 16), (1277328, 18),
    (1277397, 16), (1277532, 15), (1277722, 15), (1277775, 16), (1278045, 18), (1278046, 16), (1278130, 15), (1278991, 18),
    (1279029, 14), (1279164, 16), (1279318, 14), (1279431, 18), (1279458, 21), (1279759, 21), (1279918, 15), (1279990, 14),
    (1280245, 15), (1280317, 14), (1280361, 17), (1280398, 15), (1280460, 16), (1280620, 18), (1280638, 14), (1280685, 14),
    (1280961, 15), (1281136, 15), (1281178, 20), (1281583, 14), (1282078, 14), (1282197, 14), (1282269, 14), (1282311, 20),
    (1282404, 15), (1282509, 15), (1282585, 14), (1282941, 15), (1282963, 19), (1283053, 16), (1283484, 20), (1284156, 14),
    (1284201, 15), (1284210, 15), (1284283, 14), (1284363, 18), (1284745, 15), (1284940, 15), (1285255, 16), (1285510, 17),
    (1285533, 18), (1285668, 16), (1285669, 16), (1285671, 14), (1286523, 18), (1286689, 18), (1286895, 17), (1286929, 14),
    (1287003, 14), (1287049, 16), (1287117, 14), (1287121, 14), (1287801, 14), (1288008, 16), (1288072, 19), (1288143, 14),
    (1288179, 15), (1288225, 14), (1288723, 22), (1288876, 14), (1288900, 18), (1289109, 14), (1289178, 23), (1289208, 20),
    (1289683, 14), (1290342, 16), (1290370, 16), (1290424, 17), (1291087, 16), (1291501, 23), (1291573, 14), (1291954, 15),
    (1292113, 15), (1292232, 16), (1292305, 17), (1292797, 22), (1292800, 17), (1293213, 16), (1293309, 14), (1293483, 17),
    (1293582, 17), (1293618, 14), (1293813, 14), (1294164, 14), (1294416, 14), (1294474, 17), (1294740, 17), (1294987, 20),
    (1295298, 15), (1295707, 14), (1295796, 16), (1295865, 14), (1296190, 18), (1296202, 18), (1296525, 22), (1296606, 14),
    (1297587, 16), (1297830, 14), (1297867, 14), (1298655, 14), (1298712, 16), (1299072, 25), (1299078, 17), (1299079, 17),
    (1299082, 16), (1299171, 15), (1299510, 15), (1299645, 16), (1299916, 15), (1300017, 17), (1300303, 17), (1300305, 14),
    (1300321, 15), (1300702, 22), (1301116, 17), (1301131, 17), (1301629, 15), (1301701, 16), (1301860, 14), (1301952, 19),
    (1301995, 18), (1302430, 14), (1303095, 15), (1303534, 14), (1303645, 16), (1303770, 18), (1303776, 17), (1303966, 17),
    (1304181, 26), (1304289, 14), (1304302, 14), (1304424, 15), (1304428, 19), (1304704, 17), (1304839, 21), (1304923, 17),
    (1304938, 14), (1305099, 16), (1305525, 16), (1305597, 16), (1305643, 14), (1305748, 22), (1305805, 14), (1305832, 14),
    (1306254, 15), (1306488, 14), (1306732, 14), (1306866, 14), (1306867, 17), (1307371, 15), (1307403, 15), (1307538, 14),
    (1307658, 15), (1307755, 15), (1308144, 17), (1308406, 17), (1308675, 15), (1308792, 17), (1308861, 15), (1308891, 22),
    (1308918, 21), (1308927, 17), (1309053, 14), (1309278, 18), (1309647, 16), (1309699, 21), (1309936, 15), (1310053, 17),
    (1310107, 14), (1310260, 20), (1310400, 20), (1310454, 16), (1310535, 18), (1310593, 16), (1311259, 15), (1311394, 14),
    (1311915, 14), (1312213, 17), (1312321, 16), (1312437, 14), (1312525, 14), (1312587, 15), (1312815, 14), (1312887, 23),
    (1312896, 16), (1313265, 14), (1313766, 14), (1313964, 14), (1313983, 15), (1314354, 14), (1314705, 15), (1314828, 14),
    (1315017, 15), (1315128, 18), (1315236, 17), (1315560, 14), (1315612, 15), (1315638, 15), (1315746, 15), (1315839, 14),
    (1316289, 16), (1316344, 14), (1316532, 15), (1316637, 14), (1316821, 14), (1317096, 19), (1317097, 19), (1317313, 19),
    (1317817, 15), (1318072, 14), (1318356, 16), (1318368, 16), (1318404, 15), (1318626, 32), (1318627, 16), (1318765, 15),
    (1318927, 16), (1319197, 16), (1319275, 14), (1319491, 14), (1319500, 14), (1319584, 15), (1319734, 15), (1319826, 17),
    (1320462, 17), (1320544, 16), (1320780, 15), (1321312, 16), (1321389, 17), (1321677, 19), (1321875, 15), (1322244, 16),
    (1322434, 14), (1322514, 14), (1322778, 16), (1322850, 14), (1323874, 14), (1323973, 15), (1323985, 15), (1324107, 14),
    (1324306, 15), (1325037, 20), (1325251, 18), (1325566, 15), (1325605, 15), (1325836, 16), (1325844, 16), (1326114, 23),
    (1326249, 16), (1326295, 14), (1326331, 16), (1326369, 14), (1326466, 16), (1326493, 14), (1326495, 14), (1326549, 16),
    (1326990, 16), (1327698, 14), (1328005, 14), (1328518, 14), (1328601, 14), (1328736, 15), (1329165, 15), (1329177, 14),
    (1329382, 15), (1329465, 15), (1329690, 14), (1329943, 21), (1330137, 14), (1330276, 14), (1330290, 14), (1330453, 17),
    (1330618, 20), (1330986, 17), (1331164, 14), (1331320, 17), (1331343, 15), (1331478, 16), (1331896, 14), (1331923, 20),
    (1332004, 14), (1332120, 16), (1332319, 14), (1332406, 14), (1332498, 14), (1332613, 19), (1332705, 19), (1332720, 14),
    (1333126, 15), (1334685, 16), (1334919, 17), (1335046, 14), (1335162, 14), (1336045, 20), (1336215, 14), (1336581, 20),
    (1336771, 16), (1337743, 14), (1337751, 19), (1338051, 14), (1338232, 14), (1338537, 15), (1338564, 18), (1338724, 14),
    (1338831, 16), (1338880, 16), (1338966, 14), (1338967, 15), (1339294, 18), (1339410, 16), (1339669, 16), (1339671, 22),
    (1339672, 15), (1340091, 14), (1340112, 15), (1340226, 14), (1340463, 17), (1340497, 15), (1340560, 16), (1340632, 16),
    (1341388, 14), (1341634, 16), (1341877, 15), (1341882, 15), (1342129, 14), (1342287, 15), (1343136, 16), (1343259, 14),
    (1343656, 14), (1343794, 18), (1343989, 15), (1344559, 17), (1344870, 14), (1344963, 14), (1344999, 15), (1345005, 14),
    (1345017, 17), (1345330, 14), (1345519, 15), (1345854, 15), (1345977, 15), (1346014, 15), (1346178, 21), (1346256, 16),
    (1346457, 19), (1346746, 17), (1346878, 18), (1346962, 14), (1347439, 16), (1347475, 15), (1347688, 15), (1347772, 15),
    (1347822, 15), (1347925, 18), (1348041, 14), (1348573, 14), (1348663, 14), (1348758, 15), (1348893, 14), (1349373, 16),
    (1349391, 16), (1349392, 21), (1349442, 15), (1349500, 14), (1349572, 16), (1349766, 14), (1349811, 15), (1350202, 14),
    (1350318, 16), (1350631, 15), (1350738, 14), (1350873, 15), (1351035, 15), (1351489, 19), (1351891, 14), (1352299, 14),
    (1352493, 19), (1352667, 15), (1354077, 17), (1354078, 16), (1354189, 16), (1354333, 14), (1354347, 14), (1354348, 14),
    (1354482, 15), (1354483, 15), (1354545, 17), (1354680, 14), (1354681, 14), (1354914, 16), (1354926, 16), (1355049, 18),
    (1355293, 15), (1355574, 19), (1356061, 15), (1356636, 16), (1356912, 15), (1356913, 16), (1356987, 16), (1357596, 18),
    (1358121, 16), (1358407, 14), (1359049, 17), (1359220, 15), (1359292, 15), (1359352, 15), (1359370, 14), (1359784, 16),
    (1360243, 15), (1360315, 17), (1360503, 14), (1360678, 17), (1361044, 14), (1361407, 16), (1361542, 14), (1361565, 15),
    (1361695, 17), (1361808, 16), (1361812, 15), (1361970, 17), (1361971, 17), (1362468, 19), (1362541, 14), (1362583, 15),
    (1362595, 14), (1362610, 17), (1362738, 15), (1363351, 14), (1363972, 16), (1363987, 15), (1364554, 18), (1364689, 14),
    (1364700, 14), (1364728, 16), (1364854, 17), (1365184, 17), (1365429, 15), (1365849, 18), (1365978, 15), (1366140, 14),
    (1366228, 19), (1366470, 14), (1366533, 15), (1366645, 21), (1366726, 14), (1367122, 15), (1367158, 14), (1367455, 17),
    (1367940, 15), (1368696, 16), (1368748, 16), (1368831, 14), (1368850, 14), (1369074, 17), (1369075, 14), (1369585, 14),
    (1369791, 17), (1369885, 15), (1369984, 14), (1370314, 16), (1370533, 15), (1371358, 14), (1371493, 15), (1371936, 21),
    (1372071, 14), (1372177, 14), (1372221, 14), (1372252, 14), (1372296, 16), (1372350, 16), (1372873, 16), (1373032, 15),
    (1373094, 14), (1373301, 20), (1373436, 14), (1373472, 15), (1373754, 17), (1374016, 20), (1374169, 19), (1374364, 14),
    (1374661, 16), (1374687, 14), (1374888, 15), (1375338, 17), (1375455, 17), (1375546, 19), (1375590, 17), (1375812, 24),
    (1375947, 14), (1376146, 16), (1376203, 15), (1376319, 16), (1376460, 15), (1376461, 18), (1376545, 15), (1377091, 14),
    (1377364, 19), (1377387, 17), (1377523, 14), (1377739, 16), (1377823, 14), (1377873, 17), (1377930, 18), (1377931, 17),
    (1378246, 21), (1378324, 15), (1378405, 17), (1378549, 14), (1378551, 14), (1378783, 14), (1378911, 14), (1379262, 14),
    (1379467, 16), (1379710, 20), (1380361, 17), (1380493, 15), (1380726, 14), (1380727, 14), (1380789, 23), (1380924, 14),
    (1380963, 15), (1380973, 17), (1381098, 15), (1381729, 19), (1381827, 14), (1381899, 14), (1382035, 17), (1382070, 23),
    (1382266, 15), (1382616, 15), (1382880, 16), (1382941, 16), (1383034, 16), (1383430, 15), (1383543, 14), (1383682, 14),
    (1383948, 17), (1384237, 14), (1384365, 15), (1384465, 18), (1384654, 20), (1384938, 14), (1385067, 16), (1385104, 14),
    (1385209, 15), (1385298, 14), (1385418, 15), (1385463, 14), (1385661, 14), (1385911, 17), (1386039, 14), (1386562, 16),
    (1386594, 18), (1386640, 17), (1386724, 15), (1387650, 14), (1387719, 19), (1387723, 14), (1387785, 21), (1388052, 15),
    (1388214, 20), (1388290, 16), (1388379, 14), (1388388, 15), (1388431, 17), (1388533, 14), (1388838, 14), (1388854, 16),
    (1388989, 15), (1389312, 20), (1389339, 16), (1389667, 14), (1391125, 14), (1391169, 21), (1391319, 21), (1391547, 17),
    (1391619, 14), (1391662, 14), (1391941, 16), (1392157, 15), (1392228, 16), (1392472, 16), (1392498, 15), (1392696, 16),
    (1393399, 22), (1393555, 15), (1394095, 17), (1394211, 14), (1394280, 16), (1394478, 14), (1394940, 14), (1394964, 16),
    (1395264, 14), (1395624, 15), (1395828, 15), (1395886, 16), (1396282, 15), (1396774, 20), (1396930, 18), (1397206, 14),
    (1397506, 20), (1397529, 16), (1397614, 20), (1397925, 15), (1398123, 14), (1398234, 15), (1398654, 18), (1398783, 25),
    (1399140, 15), (1399225, 14), (1399234, 14), (1399275, 17), (1399609, 18), (1399684, 14), (1399846, 14), (1399960, 14),
    (1400116, 14), (1400121, 17), (1400176, 16), (1400274, 18), (1400646, 14), (1400781, 21), (1400976, 17), (1401582, 15),
    (1402111, 14), (1402191, 14), (1402381, 20), (1402596, 14), (1402704, 15), (1402705, 15), (1404117, 15), (1404163, 19),
    (1404379, 17), (1404795, 17), (1404903, 17), (1404904, 17), (1404993, 14), (1405026, 16), (1405101, 16), (1405219, 14),
    (1405227, 16), (1405282, 14), (1405306, 18), (1405441, 14), (1405927, 15), (1406011, 14), (1406245, 18), (1406407, 14),
    (1406488, 18), (1406524, 16), (1406566, 14), (1407169, 14), (1407306, 15), (1407622, 16), (1407898, 19), (1408035, 16),
    (1408422, 23), (1408815, 22), (1408950, 14), (1410075, 15), (1410258, 14), (1410501, 14), (1411452, 16), (1411840, 14),
    (1411867, 14), (1411911, 15), (1412002, 16), (1412083, 15), (1412572, 19), (1413127, 14), (1413238, 19), (1413243, 17),
    (1413382, 14), (1413730, 14), (1413805, 14), (1413894, 18), (1414300, 15), (1414470, 22), (1414647, 15), (1414704, 14),
    (1415002, 14), (1415812, 20), (1416232, 14), (1416771, 14), (1416772, 14), (1416964, 15), (1417041, 15), (1417042, 16),
    (1417099, 15), (1417413, 23), (1417563, 14), (1417698, 14), (1417806, 14), (1418269, 25), (1418341, 15), (1418644, 14),
    (1418877, 19), (1418917, 17), (1419292, 16), (1419978, 17), (1420185, 14), (1420591, 14), (1420849, 19), (1420929, 17),
    (1421193, 20), (1421236, 17), (1421517, 18), (1421644, 14), (1421659, 14), (1421991, 14), (1422144, 15), (1422279, 17),
    (1422522, 21), (1422523, 14), (1422909, 16), (1423506, 14), (1423623, 20), (1423749, 14), (1423773, 15), (1423777, 15),
    (1423846, 14), (1423981, 19), (1424233, 16), (1424259, 14), (1424476, 14), (1424529, 16), (1424575, 14), (1424586, 14),
    (1424664, 14), (1424665, 14), (1424829, 16), (1424902, 14), (1424908, 21), (1425124, 15), (1425189, 16), (1425394, 16),
    (1425501, 19), (1425636, 14), (1425637, 17), (1425694, 20), (1425756, 15), (1425790, 14), (1425891, 15), (1425925, 14),
    (1426207, 14), (1426746, 15), (1426852, 14), (1426933, 15), (1427016, 19), (1427017, 19), (1427068, 20), (1427151, 14),
    (1427152, 17), (1427170, 16), (1427580, 18), (1427581, 18), (1427656, 14), (1427718, 14), (1427880, 14), (1427881, 16),
    (1427899, 16), (1428151, 14), (1428204, 22), (1428205, 21), (1428231, 14), (1428300, 14), (1428705, 15), (1429146, 18),
    (1429357, 16), (1429492, 14), (1429579, 17), (1429582, 20), (1430407, 15), (1430535, 19), (1430542, 14), (1430734, 17),
    (1430913, 19), (1431120, 14), (1431121, 16), (1431226, 14), (1431264, 15), (1431469, 15), (1431685, 14), (1431945, 16),
    (1432255, 17), (1432849, 15), (1433065, 15), (1433277, 14), (1433412, 14), (1433413, 14), (1433494, 19), (1433629, 14),
    (1434460, 20), (1434630, 18), (1434666, 15), (1434685, 15), (1434792, 14), (1434990, 16), (1434996, 15), (1435495, 14),
    (1435522, 14), (1435594, 15), (1435611, 15), (1436328, 20), (1436413, 18), (1436788, 17), (1436863, 15), (1436979, 15),
    (1436980, 19), (1437960, 15), (1438483, 14), (1438506, 15), (1438560, 14), (1438641, 17), (1439235, 17), (1439542, 19),
    (1440211, 14), (1440540, 15), (1440891, 14), (1440919, 15), (1441342, 18), (1441929, 14), (1442280, 14), (1442404, 14),
    (1442479, 15), (1442614, 21), (1442620, 15), (1442880, 17), (1443054, 14), (1443133, 14), (1443189, 16), (1443285, 18),
    (1443286, 16), (1443414, 14), (1443420, 15), (1443934, 14), (1444050, 17), (1444159, 15), (1444257, 16), (1444392, 14),
    (1444591, 16), (1444593, 14), (1444710, 18), (1444716, 15), (1444960, 17), (1445320, 16), (1445611, 15), (1445689, 17),
    (1445773, 14), (1445932, 14), (1446237, 15), (1446429, 17), (1446616, 20), (1446751, 20), (1447173, 14), (1447275, 23),
    (1447339, 14), (1447563, 19), (1447564, 16), (1447645, 14), (1447717, 14), (1447788, 16), (1447857, 21), (1447876, 15),
    (1448041, 21), (1448829, 15), (1448965, 14), (1449040, 22), (1449084, 17), (1449175, 17), (1449181, 14), (1449262, 15),
    (1449450, 17), (1449624, 20), (1450075, 16), (1450225, 14), (1450261, 14), (1450264, 18), (1450345, 16), (1450413, 14),
    (1450576, 17), (1450773, 15), (1450803, 15), (1450804, 15), (1450903, 14), (1450908, 14), (1451152, 15), (1451826, 16),
    (1451880, 14), (1452033, 14), (1452448, 17), (1452783, 21), (1452855, 16), (1453177, 15), (1453312, 15), (1453329, 16),
    (1453419, 14), (1453527, 18), (1453836, 17), (1454241, 16), (1454475, 20), (1455327, 20), (1455328, 21), (1455331, 26),
    (1455645, 14), (1456254, 15), (1456465, 22), (1456605, 14), (1456662, 15), (1456663, 15), (1456906, 14), (1457283, 20),
    (1457545, 19), (1457607, 17), (1457767, 14), (1457785, 25), (1458283, 14), (1458415, 17), (1458580, 18), (1458730, 18),
    (1458811, 17), (1459165, 16), (1459225, 20), (1459344, 14), (1459416, 14), (1459521, 14), (1459551, 15), (1459656, 14),
    (1459695, 15), (1459705, 16), (1459732, 15), (1459830, 16), (1460200, 24), (1460430, 16), (1461160, 15), (1461348, 14),
    (1461430, 20), (1461655, 14), (1461963, 15), (1462168, 15), (1462402, 14), (1462680, 14), (1462818, 14), (1463097, 15),
    (1463103, 15), (1463115, 15), (1463844, 18), (1464247, 16), (1464264, 17), (1464268, 15), (1464354, 17), (1464355, 20),
    (1464555, 17), (1464885, 15), (1464948, 15), (1465156, 15), (1465219, 14), (1465291, 14), (1465479, 18), (1465608, 14),
    (1465614, 15), (1466023, 17), (1466031, 15), (1466047, 14), (1466391, 15), (1466742, 14), (1466784, 18), (1467309, 14),
    (1467597, 18), (1468416, 14), (1468836, 14), (1468971, 15), (1469101, 14), (1469260, 17), (1469550, 18), (1469944, 14),
    (1470028, 14), (1470636, 15), (1470808, 14), (1471365, 16), (1471621, 21), (1472098, 14), (1472134, 16), (1472481, 14),
    (1472854, 17), (1473349, 17), (1473924, 17), (1474101, 19), (1474552, 17), (1474561, 17), (1474605, 14), (1474977, 14),
    (1475073, 18), (1475085, 14), (1475536, 14), (1475821, 15), (1476148, 27), (1476261, 15), (1476462, 14), (1476589, 15),
    (1476721, 14), (1476748, 24), (1476964, 18), (1477063, 14), (1477164, 17), (1477791, 15), (1477849, 14), (1477893, 16),
    (1477957, 18), (1477966, 15), (1479007, 15), (1479099, 16), (1479142, 15), (1479415, 15), (1479577, 16), (1479658, 18),
    (1479883, 15), (1480144, 15), (1480257, 18), (1480450, 14), (1480681, 15), (1480792, 14), (1480836, 15), (1480917, 15),
    (1480923, 14), (1481436, 22), (1481575, 14), (1481851, 20), (1481958, 17), (1482070, 14), (1482097, 15), (1482420, 17),
    (1482715, 14), (1482790, 15), (1482849, 14), (1482895, 16), (1482952, 16), (1482979, 15), (1483416, 14), (1483527, 16),
    (1483878, 15), (1483879, 15), (1483947, 20), (1483957, 17), (1484013, 14), (1484076, 15), (1484838, 16), (1484940, 14),
    (1484973, 19), (1485553, 16), (1485706, 19), (1485714, 14), (1485822, 15), (1485939, 19), (1485982, 15), (1486066, 18),
    (1486134, 17), (1486138, 16), (1486201, 16), (1486513, 15), (1486674, 14), (1486767, 14), (1486846, 14), (1487200, 14),
    (1487242, 15), (1487253, 17), (1487254, 15), (1487269, 15), (1487353, 21), (1487397, 15), (1487547, 14), (1487592, 14),
    (1487727, 18), (1487754, 15), (1488403, 15), (1488406, 14), (1488541, 21), (1488628, 15), (1488954, 14), (1489305, 15),
    (1489387, 22), (1489440, 16), (1490043, 15), (1490077, 17), (1490394, 19), (1490598, 16), (1490887, 16), (1490913, 28),
    (1491304, 15), (1491501, 14), (1491817, 14), (1491858, 19), (1492221, 14), (1492263, 18), (1492510, 18), (1492830, 15),
    (1492893, 19), (1493020, 14), (1493491, 16), (1493715, 14), (1493968, 15), (1494039, 14), (1494244, 17), (1495215, 18),
    (1495485, 15), (1495620, 15), (1495908, 14), (1495909, 14), (1495912, 14), (1496074, 15), (1496475, 14), (1496647, 16),
    (1496649, 14), (1496731, 14), (1496758, 15), (1496847, 20), (1496973, 18), (1497069, 19), (1497532, 15), (1497555, 15),
    (1497690, 14), (1497691, 14), (1498099, 16), (1498261, 17), (1498459, 14), (1498689, 14), (1499061, 15), (1499130, 16),
    (1499196, 14), (1499260, 16), (1499268, 14), (1499391, 14), (1499589, 14), (1501120, 14), (1501132, 15), (1501254, 15),
    (1501453, 14), (1501753, 19), (1502023, 15), (1502184, 16), (1502238, 16), (1502398, 16), (1502505, 16), (1502635, 20),
    (1502752, 15), (1502983, 21), (1502991, 14), (1503165, 15), (1503261, 14), (1503306, 14), (1503319, 14), (1503441, 17),
    (1503442, 17), (1503478, 16), (1503561, 14), (1503640, 16), (1503696, 24), (1504342, 16), (1504368, 14), (1504692, 21),
    (1505152, 16), (1505478, 19), (1505665, 16), (1506486, 23), (1506936, 14), (1507090, 14), (1507423, 17), (1507600, 15),
    (1507765, 14), (1508311, 21), (1508490, 14), (1508626, 16), (1508673, 17), (1508818, 15), (1508988, 17), (1509043, 16),
    (1509123, 15), (1509151, 15), (1509760, 15), (1509867, 15), (1510033, 14), (1510326, 14), (1510596, 15), (1510813, 14),
    (1510875, 14), (1511184, 14), (1511217, 14), (1511542, 17), (1512442, 19), (1512885, 14), (1513174, 14), (1513236, 15),
    (1513327, 16), (1513371, 14), (1513416, 14), (1513524, 15), (1513722, 15), (1514241, 14), (1514377, 14), (1514439, 19),
    (1514694, 15), (1515871, 15), (1515978, 15), (1516027, 15), (1516105, 15), (1516113, 16), (1516321, 18), (1516414, 16),
    (1516564, 16), (1516756, 15), (1516816, 14), (1516819, 15), (1517043, 14), (1517259, 20), (1517610, 15), (1517629, 15),
    (1517644, 16), (1517707, 14), (1517779, 14), (1518393, 17), (1518600, 19), (1518781, 15), (1518813, 17), (1518951, 17),
    (1519003, 15), (1519024, 14), (1519137, 16), (1519435, 17), (1519479, 16), (1520005, 14), (1520352, 14), (1520559, 14),
    (1520694, 16), (1520704, 14), (1521012, 16), (1521864, 16), (1522017, 17), (1522435, 14), (1522648, 14), (1522719, 14),
    (1522767, 16), (1523884, 14), (1523893, 14), (1523916, 14), (1524025, 14), (1524190, 15), (1524663, 16), (1524969, 14),
    (1525072, 15), (1525188, 14), (1525585, 14), (1525720, 17), (1525810, 16), (1525905, 18), (1526133, 16), (1526358, 15),
    (1526538, 17), (1526589, 14), (1526646, 25), (1526647, 19), (1526715, 15), (1526719, 15), (1527048, 14), (1527049, 16),
    (1527778, 14), (1528173, 14), (1528308, 14), (1528320, 17), (1528356, 19), (1528822, 14), (1529038, 15), (1529446, 15),
    (1529505, 14), (1529956, 14), (1529964, 15), (1530360, 17), (1530612, 14), (1530936, 19), (1531225, 16), (1531336, 16),
    (1531341, 20), (1531828, 19), (1532568, 14), (1532973, 20), (1533208, 15), (1533601, 14), (1533610, 16), (1534026, 25),
    (1534060, 14), (1534573, 19), (1534711, 23), (1534917, 16), (1535203, 14), (1535268, 15), (1535310, 14), (1536013, 16),
    (1536196, 14), (1536502, 20), (1536564, 19), (1536931, 16), (1536975, 17), (1537174, 16), (1537650, 22), (1538076, 15),
    (1538148, 15), (1538191, 15), (1538218, 15), (1538283, 14), (1538554, 14), (1538689, 16), (1538707, 14), (1538820, 15),
    (1538842, 16), (1538955, 14), (1538959, 15), (1539118, 17), (1539193, 15), (1539306, 16), (1539534, 15), (1539730, 14),
    (1539757, 16), (1540089, 14), (1540894, 17), (1541029, 15), (1541119, 14), (1541295, 14), (1541469, 15), (1541547, 15),
    (1541604, 14), (1541701, 14), (1541875, 19), (1541929, 14), (1542001, 15), (1542160, 16), (1542331, 16), (1542465, 24),
    (1542522, 14), (1542672, 14), (1543131, 18), (1543375, 14), (1543576, 16), (1543617, 15), (1543792, 14), (1543887, 20),
    (1544022, 15), (1544269, 14), (1544305, 15), (1544602, 21), (1544763, 14), (1544844, 18), (1544988, 15), (1545057, 16),
    (1545187, 14), (1545403, 18), (1545493, 14), (1545843, 21), (1545895, 14), (1546060, 16), (1546221, 17), (1546222, 15),
    (1546318, 17), (1546329, 14), (1546330, 15), (1546402, 17), (1546446, 14), (1546732, 16), (1547032, 14), (1547680, 15),
    (1547703, 17), (1548505, 16), (1548640, 16), (1548783, 18), (1548828, 16), (1549083, 20), (1549092, 15), (1549362, 14),
    (1549368, 18), (1549399, 15), (1549497, 15), (1549936, 14), (1550160, 14), (1550241, 20), (1550448, 17), (1550863, 14),
    (1550901, 18), (1551163, 14), (1551177, 15), (1551178, 18), (1551213, 17), (1551270, 14), (1551313, 16), (1552035, 16),
    (1552123, 14), (1552485, 16), (1552602, 16), (1552693, 15), (1552737, 15), (1552782, 15), (1552833, 14), (1552890, 14),
    (1552891, 14), (1553292, 19), (1553293, 16), (1553466, 15), (1553692, 18), (1553709, 16), (1554238, 17), (1554511, 14),
    (1554552, 14), (1554669, 19), (1554670, 16), (1554822, 14), (1554886, 19), (1554951, 14), (1555524, 21), (1555696, 15),
    (1555896, 19), (1555923, 15), (1555960, 16), (1556022, 16), (1556409, 14), (1556425, 14), (1556857, 20), (1557148, 18),
    (1557310, 18), (1557424, 15), (1557508, 14), (1557585, 19), (1557640, 14), (1557936, 17), (1558209, 16), (1558237, 25),
    (1558372, 14), (1558710, 16), (1558845, 14), (1558974, 14), (1559575, 20), (1559718, 24), (1559763, 23), (1560181, 17),
    (1560378, 15), (1560690, 20), (1560802, 15), (1561152, 14), (1561233, 26), (1561404, 14), (1561518, 14), (1561519, 16),
    (1561522, 19), (1561558, 14), (1561711, 14), (1561801, 16), (1562251, 18), (1562457, 15), (1562745, 15), (1562769, 14),
    (1562770, 14), (1563391, 15), (1563417, 16), (1563894, 16), (1564029, 14), (1564797, 14), (1564866, 14), (1564932, 19),
    (1565199, 17), (1565437, 14), (1565526, 14), (1565680, 17), (1566001, 15), (1566333, 14), (1566621, 19), (1566814, 16),
    (1567251, 15), (1567363, 16), (1567548, 17), (1568002, 14), (1568037, 15), (1568172, 20), (1568316, 15), (1568694, 19),
    (1568766, 14), (1568809, 15), (1569006, 14), (1569007, 19), (1569082, 15), (1569304, 15), (1569331, 18), (1569619, 14),
    (1569780, 15), (1569862, 16), (1570233, 17), (1570546, 14), (1570584, 14), (1570953, 17), (1571269, 14), (1571493, 16),
    (1571517, 14), (1571718, 19), (1572339, 14), (1572376, 14), (1572642, 16), (1572700, 16), (1573020, 15), (1573033, 17),
    (1573192, 16), (1573291, 15), (1573375, 17), (1573429, 16), (1573488, 14), (1573947, 21), (1574077, 15), (1574194, 16),
    (1574236, 15), (1574653, 14), (1574676, 14), (1574761, 14), (1575154, 20), (1575235, 14), (1575489, 15), (1575613, 17),
    (1575705, 15), (1575733, 15), (1575930, 15), (1576206, 17), (1576308, 14), (1576659, 14), (1576756, 14), (1577107, 24),
    (1577263, 30), (1577514, 14), (1577556, 21), (1577754, 14), (1577892, 16), (1578000, 15), (1578972, 14), (1579054, 14),
    (1579108, 18), (1579207, 17), (1579258, 15), (1579338, 17), (1579771, 17), (1579851, 14), (1580916, 14), (1581264, 16),
    (1581310, 14), (1581484, 14), (1581697, 14), (1581816, 17), (1581888, 15), (1582050, 16), (1582248, 15), (1582294, 14),
    (1582362, 14), (1582429, 21), (1582453, 14), (1582588, 15), (1583046, 16), (1583074, 14), (1583220, 20), (1583239, 18),
    (1583253, 15), (1583388, 14), (1583392, 14), (1583424, 17), (1583470, 14), (1583554, 18), (1583706, 16), (1584129, 28),
    (1584237, 14), (1584316, 16), (1584423, 14), (1584489, 14), (1584634, 15), (1584769, 15), (1584840, 18), (1584928, 14),
    (1585045, 19), (1585089, 17), (1585569, 15), (1585819, 14), (1586007, 17), (1586746, 17), (1587357, 16), (1587369, 16),
    (1588285, 16), (1588684, 14), (1588935, 24), (1589013, 20), (1589014, 18), (1589058, 14), (1589149, 19), (1589386, 15),
    (1590273, 14), (1590274, 16), (1590313, 16), (1590385, 14), (1590678, 14), (1590682, 14), (1590741, 27), (1590876, 14),
    (1590877, 20), (1591176, 16), (1591245, 19), (1591851, 14), (1591905, 19), (1592986, 14), (1593108, 15), (1593112, 14),
    (1593760, 14), (1593792, 18), (1593900, 16), (1593919, 15), (1593966, 17), (1594111, 14), (1594246, 16), (1594252, 14),
  ]

/-- KERNEL RECEIPT (LEVEL 13, THE KILL COLUMNS): the table lists the search result of every class below 3 ^ 13 (8192 modular searches from column 14, cut at the first digit 2). -/
theorem kills_thirteen : (classesOf 13).map (fun r => (r, R15D.killFrom r 14 29)) = killsThirteen := by
  decide

/-- KERNEL RECEIPT: the entries at the cap 43 are the paid classes 0, 1 and 4 only; every other class has its first digit 2 at or after column 14 in a column at most 42. -/
theorem kills_thirteen_cap :
    (killsThirteen.all (fun rc => decide (rc.2 < 43 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- KERNEL RECEIPT: every entry other than the paid classes lies in a column at most 3 · D + 3, where D is the digit count of its class (the fuelled counter `R4A.Dfuel 13`, which is `R4A.D` below 3 ^ 13). -/
theorem kills_thirteen_bound :
    (killsThirteen.all (fun rc => decide (rc.2 ≤ 3 * R4A.Dfuel 13 rc.1 + 3 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- KERNEL RECEIPT: every entry other than the paid classes lies at or before column 36. -/
theorem kills_thirteen_max :
    (killsThirteen.all (fun rc => decide (rc.2 ≤ 36 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- KERNEL RECEIPT: the only entry at column 36 or beyond it, other than the paid entries at the cap, is the class 124984. -/
theorem kills_thirteen_maximiser :
    (killsThirteen.all (fun rc => decide (rc.1 = 124984 ∨ rc.2 < 36 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- THE QUIET EXPONENTS BELOW 3 ^ 13: the exponents K < 3 ^ 13 whose power 4 ^ K has no ternary digit 2 are exactly 0, 1 and 4 (the paid exponents).  A quiet exponent K < 3 ^ 13 is a member of level 14 of the survivor tree, hence a class of the table, so its pair is an entry of the kill table; a hit of the search below the cap would be a digit 2 of a quiet power, so the entry sits at the cap 43, and the entries at the cap are the paid classes (`kills_thirteen_cap`).  (The modular filter through column 42 of every class, the receipt of level 12, is not repeated at this level: the kill table certifies the same set at about a sixth of the kernel work.) -/
theorem quiet_below_three_pow_thirteen : ∀ K, K < 3 ^ 13 → (R1D.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  quiet_of_kill_table 13 29 R11B.mem_thirteen killsThirteen kills_thirteen
    (R15D.all_decide_imp (fun rc => rc.2 < 43 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsThirteen kills_thirteen_cap)

/-- The same statement in the vocabulary of the quiet tree (`R1C.quiet` of r1c_tree_gate.lean is the same predicate as `R1D.quiet`). -/
theorem quiet_tree_below_three_pow_thirteen : ∀ K, K < 3 ^ 13 → (R1C.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  fun K hK => Iff.rfl.trans (quiet_below_three_pow_thirteen K hK)

/-- The same statement in the survivor tree: for 1 ≤ K < 3 ^ 13, K is a member of its own level 2 · K (`R1C.quiet_iff_surv`) exactly when K is 1 or 4. -/
theorem surv_below_three_pow_thirteen : ∀ K, 1 ≤ K → K < 3 ^ 13 → (K ∈ surv (2 * K) ↔ K = 1 ∨ K = 4) := by
  intro K hK hKlt
  have h1 : R1C.quiet (4 ^ K) ↔ K ∈ surv (2 * K) := R1C.quiet_iff_surv K hK
  have h2 : R1C.quiet (4 ^ K) ↔ (K = 0 ∨ K = 1 ∨ K = 4) :=
    Iff.rfl.trans (quiet_below_three_pow_thirteen K hKlt)
  rw [← h1, h2]
  constructor
  · rintro (rfl | rfl | rfl)
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- THE GATE BELOW 3 ^ 13: every exponent 5 ≤ K < 3 ^ 13 owns a column of 4 ^ K carrying the digit 2. -/
theorem gate_below_three_pow_thirteen : ∀ K, 5 ≤ K → K < 3 ^ 13 → ∃ p, d p (4 ^ K) = 2 := by
  intro K hK5 hK
  have h : ¬ R1D.quiet (4 ^ K) := by
    intro hq
    rcases (quiet_below_three_pow_thirteen K hK).mp hq with h | h | h <;> omega
  exact (R1C.not_quiet_iff (4 ^ K)).mp h

/-- The gate form: no exponent 5 ≤ K < 3 ^ 13 is quiet. -/
theorem not_quiet_below_three_pow_thirteen : ∀ K, 5 ≤ K → K < 3 ^ 13 → ¬ R1D.quiet (4 ^ K) := by
  intro K hK5 hK hq
  rcases (quiet_below_three_pow_thirteen K hK).mp hq with h | h | h <;> omega

/-- THE SHADOWS BELOW 3 ^ 13 (`R4D.Shadow` of r4d_element.lean is the quietness of the power): the shadows below 3 ^ 13 are exactly 0, 1 and 4. -/
theorem shadow_below_three_pow_thirteen : ∀ K, K < 3 ^ 13 → (R4D.Shadow K ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  fun K hK => Iff.rfl.trans (quiet_below_three_pow_thirteen K hK)

/-- THE CANTORIAN POWERS BELOW 3 ^ 13: the Cantorian exponents of the monolith (`R14B.CantorianPower`) below 3 ^ 13 are exactly 0, 1 and 4 (`R14B.cantorian_iff_shadow`). -/
theorem cantorian_below_three_pow_thirteen : ∀ m, m < 3 ^ 13 → (R14B.CantorianPower m ↔ m = 0 ∨ m = 1 ∨ m = 4) :=
  fun m hm => (R14B.cantorian_iff_shadow m).trans (shadow_below_three_pow_thirteen m hm)

/-- THE MONOLITH'S STATEMENT BELOW THE NEW BASE: for every n ≥ 9 with n / 2 < 3 ^ 13 the power 2 ^ n carries a ternary digit 2.  An odd n is loud (`R1D.odd_loud`); an even n is the power 4 ^ (n / 2) with n / 2 ≥ 5 (`R1D.two_pow_even`).  The form with the hypothesis 2 ^ n < 3 ^ 13 (the corollary below) is weaker: it stops at n = 20, whereas n / 2 < 3 ^ 13 covers every even n with n / 2 below the base. -/
theorem erdos_receipt_thirteen : ∀ n, 9 ≤ n → n / 2 < 3 ^ 13 → R1D.noTernaryTwo (2 ^ n) = false := by
  intro n hn hK
  by_cases hodd : n % 2 = 1
  · exact R1D.odd_loud n hodd
  · have heven : n % 2 = 0 := by omega
    have hK5 : 5 ≤ n / 2 := by omega
    obtain ⟨p, hp⟩ := gate_below_three_pow_thirteen (n / 2) hK5 hK
    apply (R1D.noTernaryTwo_false_iff (2 ^ n)).mpr
    refine ⟨p, ?_⟩
    rw [R1D.two_pow_even n heven]
    exact hp

/-- The weaker form of the research note: for every n ≥ 9 with 2 ^ n < 3 ^ 13 the power 2 ^ n is loud (this hypothesis stops at n = 20, since 2 ^ 21 > 3 ^ 13). -/
theorem erdos_receipt_thirteen_literal : ∀ n, 9 ≤ n → 2 ^ n < 3 ^ 13 → R1D.noTernaryTwo (2 ^ n) = false := by
  intro n hn hlt
  have h3 : (3 : Nat) ^ 13 = 1594323 := by decide
  have hpow : 1594323 < (2 : Nat) ^ 21 := by decide
  refine erdos_receipt_thirteen n hn ?_
  rw [h3]
  rw [h3] at hlt
  apply Classical.byContradiction
  intro hcon
  have hn' : 21 ≤ n := by omega
  have hle : 2 ^ 21 ≤ 2 ^ n :=
    Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < (2 : Nat))) (Nat.pow_dvd_pow 2 hn')
  omega

/-- THE KILL COLUMN BELOW 3 ^ 13 IS AT MOST 36.  A class of level 14 with kill column c has c at most the entry of its row of the table (`kill_le_entry`), and the entry is at most 36 unless the class is paid (a paid class has no kill column); an exponent that is not a class of the level has its first digit 2 at a column at most 13 (`R11B.fire_row_of_table`). -/
theorem kill_column_max_thirteen_all : ∀ K, K < 3 ^ 13 → ∀ c, R4A.killColumn K = some c → c ≤ 36 :=
  kill_max_of_table 13 29 36 R11B.mem_thirteen killsThirteen kills_thirteen
    (R15D.all_decide_imp (fun rc => rc.2 < 43 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsThirteen kills_thirteen_cap)
    (R15D.all_decide_imp (fun rc => rc.2 ≤ 36 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsThirteen kills_thirteen_max)
    (by decide)

/-- The form with the hypothesis 5 ≤ K (the kill column bound named in the statement). -/
theorem kill_column_max_thirteen : ∀ K c, 5 ≤ K → K < 3 ^ 13 → R4A.killColumn K = some c → c ≤ 36 :=
  fun K c _ hK hc => kill_column_max_thirteen_all K hK c hc

/-- THE MAXIMISER OF THE KILL COLUMN BELOW 3 ^ 13: K = 124984 has kill column 36 (`R7C.kill_124984`) and it lies below 3 ^ 13. -/
theorem maximiser_thirteen : R4A.killColumn 124984 = some 36 ∧ 124984 < 3 ^ 13 :=
  ⟨R7C.kill_124984, by decide⟩

/-- The maximiser is unique below 3 ^ 13. -/
theorem maximiser_thirteen_unique : ∀ K, K < 3 ^ 13 → R4A.killColumn K = some 36 → K = 124984 :=
  maximiser_of_table 13 29 36 124984 R11B.mem_thirteen killsThirteen kills_thirteen
    (R15D.all_decide_imp (fun rc => rc.2 < 43 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsThirteen kills_thirteen_cap)
    (R15D.all_decide_imp (fun rc => rc.1 = 124984 ∨ rc.2 < 36 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsThirteen kills_thirteen_maximiser)
    (by decide)

/-- THE KILL BOUND BELOW 3 ^ 13: every exponent 5 ≤ K < 3 ^ 13 has a digit 2 in a column at most 3 · D(K) + 3 (the candidate kill bound `R7C.KillBound5` below the new base).  A class of the level reads its row of the table (`R4A.D_fuel`: the digit count is the fuelled counter at fuel 13); an exponent below 501 is covered by the receipt of round 7 (`R7C.kill_bound5_501`); an exponent 501 ≤ K that is not a class of the level has its first digit 2 at a column at most 13 ≤ 21 = 3 · 6 + 3 ≤ 3 · D(K) + 3 (D is monotone and D 501 = 6). -/
theorem kill_bound5_below_three_pow_thirteen : ∀ K, 5 ≤ K → K < 3 ^ 13 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2 :=
  kill_bound_of_table 13 29 R11B.mem_thirteen killsThirteen kills_thirteen
    (R15D.all_decide_imp (fun rc => rc.2 < 43 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsThirteen kills_thirteen_cap)
    (R15D.all_decide_imp (fun rc => rc.2 ≤ 3 * R4A.Dfuel 13 rc.1 + 3 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsThirteen kills_thirteen_bound)
    (by decide)

/-- REFUTED FORM: the kill bound cannot be sharpened to 3 · D(K) + 2 below 3 ^ 13.  The kill column of K = 567 is 21 (`R7C.kill_567`) and 3 · D(567) + 2 = 20, so no column at most 3 · D(K) + 2 carries the digit 2 of 4 ^ 567; 567 is the smallest counterexample (the other one below 3 ^ 13 is K = 124984 with the kill column 36 = 3 · 11 + 3). -/
theorem kill_bound_3D2_below_three_pow_thirteen_refuted :
    ¬ (∀ K, 5 ≤ K → K < 3 ^ 13 → ∃ p, p ≤ 3 * R4A.D K + 2 ∧ d p (4 ^ K) = 2) := by
  intro h
  obtain ⟨p, hp, hdp⟩ := h 567 (by decide) (by decide)
  obtain ⟨_, _, hlow⟩ := R4A.killColumn_some 567 21 R7C.kill_567
  have hge : 21 ≤ p := Nat.not_lt.mp fun hlt => hlow p hlt hdp
  rw [R7C.record_567.2.2] at hp
  omega

/-- The adjacent pairs of the classes below 3 ^ 13: the classes r < 3 ^ 13 whose power 4 ^ r and the power 4 ^ (r + 1) of its successor are both quiet through column 13, in ascending order (the paid pair (0, 1) first); 377 = fib 14 pairs.  The literal is produced by `../scripts/r18b_check.py --gen`. -/
def pairsBelowThirteen : List Nat :=
[
          0,    5346,    7398,    7788,    8460,    9840,    9975,   13215,   17508,   28755,   30387,   33627,
      39888,   47178,   47979,   48114,   50313,   55269,   58644,   68889,   69024,   79581,   81648,   86220,
      88572,   88707,   91449,   95997,   97200,   99237,   99264,  100197,  102258,  103626,  105825,  105948,
     109872,  128802,  129153,  132042,  137793,  144207,  144342,  151830,  157176,  158556,  161931,  178239,
     181614,  184800,  190362,  198612,  204228,  204363,  204642,  217035,  225585,  227568,  236196,  244809,
     244944,  249411,  254214,  255591,  258660,  264339,  269094,  276411,  276789,  280773,  281835,  288279,
     289935,  291195,  291465,  291798,  294030,  299088,  302643,  312753,  314940,  317844,  321354,  324000,
     334323,  343224,  343359,  350649,  353889,  355386,  358761,  365751,  372627,  373989,  374097,  374826,
     386694,  391242,  392445,  393672,  393780,  394482,  397503,  413208,  420831,  423747,  424371,  431361,
     433026,  434808,  440559,  453801,  453936,  457176,  468342,  468945,  471177,  472914,  476235,  488295,
     490008,  491787,  499887,  512985,  526131,  531036,  531441,  532668,  538839,  539229,  547479,  553905,
     560196,  569457,  569592,  570927,  577080,  579420,  579555,  581754,  586710,  595836,  598950,  600330,
     600465,  610038,  610173,  613089,  617661,  620013,  620148,  622890,  631638,  633699,  637266,  637389,
     645894,  660243,  663483,  665442,  667155,  667872,  669342,  677034,  700362,  708453,  708588,  716076,
     716241,  716376,  718992,  719616,  724824,  726204,  730053,  734832,  735669,  735804,  742320,  757026,
     758901,  759009,  763857,  775425,  776250,  776385,  780852,  787032,  790101,  790236,  794808,  795780,
     797160,  797295,  800535,  807525,  808785,  813276,  814413,  814536,  817950,  819720,  821376,  834084,
     837390,  837633,  840630,  844194,  855441,  871263,  873462,  874665,  874800,  882090,  891081,  893388,
     894195,  895575,  895710,  896439,  897192,  899679,  904068,  905430,  906267,  907200,  911844,  912816,
     912951,  916122,  918135,  919362,  922683,  925113,  925923,  928944,  932913,  934173,  936156,  944649,
     952272,  952437,  953397,  953532,  955188,  964179,  972927,  977682,  985242,  988617,  995205,  995607,
     996867,  998523, 1004355, 1011231, 1014888, 1021341, 1021851, 1030077, 1032588, 1037565, 1044426, 1051812,
    1051947, 1058832, 1059435, 1064109, 1074339, 1076097, 1078920, 1080390, 1083414, 1085346, 1095282, 1099830,
    1100898, 1102260, 1102770, 1103070, 1106091, 1108521, 1121526, 1127277, 1130391, 1141479, 1142463, 1158879,
    1160082, 1162119, 1162146, 1162389, 1165764, 1166508, 1177335, 1181502, 1199313, 1200675, 1200783, 1207089,
    1220058, 1221438, 1224813, 1231803, 1239894, 1241121, 1241256, 1244496, 1247517, 1250433, 1251057, 1256067,
    1256265, 1257645, 1262493, 1266273, 1267524, 1273761, 1278045, 1285668, 1299078, 1306866, 1317096, 1318626,
    1338966, 1339671, 1349391, 1354077, 1354347, 1354482, 1354680, 1356912, 1361970, 1369074, 1376460, 1377930,
    1380726, 1402704, 1404903, 1416771, 1417041, 1422522, 1424664, 1425636, 1427016, 1427151, 1427580, 1427880,
    1428204, 1431120, 1433412, 1436979, 1443285, 1447563, 1450803, 1455327, 1456662, 1464354, 1483878, 1487253,
    1495908, 1497690, 1503441, 1526646, 1527048, 1546221, 1546329, 1551177, 1552890, 1553292, 1554669, 1561518,
    1562769, 1569006, 1589013, 1590273, 1590876,
  ]

/-- The number of adjacent pairs of the classes below 3 ^ 13 is fib 14 = 377. -/
theorem pairs_below_thirteen_count : pairsBelowThirteen.length = R5A.fib 14 := by
  rfl

/-- KERNEL RECEIPT: the adjacent pairs of the classes below 3 ^ 13 are exactly the members of the table `R11B.levelUp 13` whose successor passes the modular test of the level (the kernel evaluates one modular test of 14 columns per class, cut at the first digit 2). -/
theorem pairs_below_thirteen : (R11B.levelUp 13).filter (fun r => R4C2.quietMod 14 (r + 1)) = pairsBelowThirteen := by
  decide

/-- The kill columns of both members of every pair, in the order of the list: the search from column 14 over 64 columns; the cap 78 marks a member without a digit 2 below column 78 (the paid pair). -/
def pairKillsBelowThirteen : List (Nat × Nat) :=
[
    (78, 78), (14, 14), (14, 14), (20, 19), (16, 17), (14, 14), (17, 15), (14, 17),
    (16, 19), (14, 14), (14, 14), (14, 14), (15, 15), (15, 20), (23, 17), (14, 14),
    (14, 14), (22, 15), (17, 16), (14, 14), (15, 19), (21, 19), (15, 16), (17, 17),
    (16, 16), (14, 14), (15, 22), (14, 15), (20, 14), (21, 17), (14, 17), (14, 14),
    (17, 17), (14, 21), (14, 14), (16, 18), (17, 19), (23, 23), (22, 17), (16, 16),
    (16, 14), (14, 15), (15, 15), (16, 23), (14, 16), (16, 24), (31, 18), (14, 20),
    (16, 14), (14, 14), (14, 14), (18, 18), (17, 19), (14, 14), (17, 14), (14, 14),
    (18, 16), (14, 14), (14, 15), (17, 19), (15, 15), (14, 14), (21, 14), (17, 22),
    (14, 14), (14, 14), (23, 19), (14, 14), (14, 20), (20, 15), (21, 15), (14, 14),
    (16, 16), (18, 14), (15, 15), (19, 20), (14, 21), (17, 14), (14, 14), (21, 22),
    (22, 22), (15, 15), (18, 18), (14, 14), (16, 16), (16, 15), (14, 14), (14, 14),
    (16, 16), (14, 14), (17, 15), (14, 14), (15, 15), (24, 15), (14, 15), (15, 15),
    (16, 15), (14, 14), (16, 14), (14, 14), (15, 14), (15, 15), (15, 15), (15, 15),
    (14, 14), (15, 15), (14, 17), (15, 15), (16, 16), (18, 19), (15, 14), (15, 15),
    (14, 14), (15, 15), (16, 27), (14, 14), (15, 17), (21, 21), (15, 15), (14, 16),
    (15, 15), (20, 14), (16, 16), (14, 14), (18, 14), (14, 14), (14, 16), (18, 18),
    (15, 14), (21, 17), (20, 16), (14, 14), (16, 14), (14, 14), (18, 16), (15, 17),
    (16, 16), (15, 15), (20, 14), (17, 14), (16, 16), (14, 14), (16, 15), (16, 14),
    (15, 15), (14, 14), (14, 14), (19, 19), (14, 15), (16, 16), (15, 14), (16, 19),
    (16, 14), (15, 15), (15, 14), (14, 15), (14, 14), (20, 18), (16, 16), (15, 18),
    (15, 15), (17, 22), (14, 14), (14, 14), (16, 16), (16, 16), (15, 16), (20, 15),
    (21, 14), (16, 16), (14, 14), (14, 14), (17, 17), (16, 17), (15, 15), (16, 16),
    (15, 15), (20, 14), (16, 15), (14, 15), (16, 16), (17, 14), (14, 14), (16, 21),
    (14, 18), (14, 19), (18, 14), (15, 15), (15, 14), (14, 14), (17, 15), (17, 14),
    (18, 18), (15, 16), (14, 15), (16, 17), (15, 15), (16, 16), (15, 17), (16, 16),
    (16, 15), (15, 14), (15, 15), (16, 14), (19, 17), (14, 14), (19, 18), (14, 15),
    (17, 14), (23, 18), (20, 15), (22, 22), (15, 14), (15, 14), (14, 14), (16, 16),
    (18, 17), (17, 15), (21, 18), (20, 16), (21, 14), (18, 16), (14, 17), (17, 17),
    (14, 25), (14, 14), (15, 22), (14, 14), (15, 15), (19, 15), (17, 17), (15, 17),
    (18, 14), (17, 14), (14, 22), (14, 17), (16, 15), (20, 20), (17, 15), (14, 16),
    (18, 14), (15, 19), (15, 19), (16, 15), (14, 18), (14, 14), (16, 16), (14, 14),
    (14, 16), (14, 16), (19, 18), (15, 15), (17, 19), (14, 14), (15, 15), (16, 18),
    (16, 16), (14, 14), (15, 16), (15, 15), (16, 17), (17, 19), (15, 14), (14, 14),
    (19, 17), (15, 15), (15, 15), (14, 15), (18, 18), (16, 16), (14, 15), (14, 14),
    (14, 14), (20, 14), (14, 14), (18, 15), (17, 14), (16, 15), (14, 14), (14, 14),
    (15, 17), (14, 16), (14, 14), (19, 14), (17, 20), (17, 14), (14, 14), (15, 19),
    (15, 15), (14, 14), (16, 16), (14, 14), (14, 14), (22, 15), (17, 14), (14, 14),
    (14, 18), (16, 16), (16, 14), (16, 16), (15, 20), (14, 14), (14, 14), (15, 15),
    (14, 17), (16, 16), (14, 14), (16, 17), (16, 16), (15, 14), (16, 14), (17, 21),
    (15, 15), (14, 19), (17, 17), (14, 17), (15, 15), (17, 19), (18, 16), (16, 16),
    (17, 17), (14, 17), (19, 19), (32, 16), (14, 15), (22, 15), (16, 21), (17, 16),
    (14, 14), (15, 15), (14, 14), (15, 16), (17, 17), (17, 14), (15, 18), (18, 17),
    (14, 14), (15, 15), (17, 17), (14, 14), (15, 16), (21, 14), (14, 14), (14, 17),
    (19, 19), (14, 17), (18, 18), (14, 16), (22, 21), (14, 16), (14, 14), (15, 19),
    (18, 16), (19, 16), (15, 15), (20, 21), (15, 15), (17, 20), (15, 15), (17, 15),
    (14, 14), (14, 14), (17, 17), (25, 19), (14, 16), (17, 15), (14, 15), (15, 18),
    (14, 14), (19, 16), (19, 16), (14, 16), (14, 14), (14, 19), (20, 18), (14, 16),
    (14, 20),
  ]

/-- KERNEL RECEIPT: the kill columns of both members of every pair of the classes below 3 ^ 13.  The deepest pair is r = [128802] with the kill columns [(23, 23)]; the largest single kill column is 32. -/
theorem pair_kills_below_thirteen :
    pairsBelowThirteen.map (fun r => (R15D.killFrom r 14 64, R15D.killFrom (r + 1) 14 64)) = pairKillsBelowThirteen := by
  decide

/-- KERNEL RECEIPT: one member of every pair other than the paid pair has its first digit 2 at a column at most 23 (the search from column 14 over the columns 14..23 suffices). -/
theorem pairs_below_thirteen_die :
    ((pairsBelowThirteen.filter (fun r => decide (0 < r))).all
      (fun r => decide (pairDiesFrom r 14 10 23))) = true := by
  decide

/-- NO ADJACENT QUIET POWERS BELOW 3 ^ 13: no exponent 1 ≤ K < 3 ^ 13 gives two consecutive quiet powers 4 ^ K and 4 ^ (K + 1).  A pair of quiet powers below 3 ^ 13 is a pair of classes of level 14 (`mem_pairsOf`), hence an entry of the received list, and one of its members carries the digit 2 at a column at most 23. -/
theorem no_adjacent_below_three_pow_thirteen : ∀ K, 1 ≤ K → K < 3 ^ 13 →
    ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1))) :=
  no_adjacent_of_pairs 13 10 23 (by decide) R11B.mem_thirteen pairsBelowThirteen pairs_below_thirteen pairs_below_thirteen_die
    (by decide)


/-! ### Audit: axioms of the main theorems -/


#print axioms kills_twelve
#print axioms kills_twelve_cap
#print axioms kills_twelve_bound
#print axioms kills_twelve_max
#print axioms kills_twelve_maximiser
#print axioms quiet_twelve_mod
#print axioms quiet_below_three_pow_twelve_table
#print axioms quiet_below_three_pow_twelve
#print axioms quiet_tree_below_three_pow_twelve
#print axioms surv_below_three_pow_twelve
#print axioms gate_below_three_pow_twelve
#print axioms not_quiet_below_three_pow_twelve
#print axioms shadow_below_three_pow_twelve
#print axioms cantorian_below_three_pow_twelve
#print axioms erdos_receipt_twelve
#print axioms erdos_receipt_twelve_literal
#print axioms kill_column_max_twelve_all
#print axioms kill_column_max_twelve
#print axioms maximiser_twelve
#print axioms maximiser_twelve_unique
#print axioms kill_bound5_below_three_pow_twelve
#print axioms kill_bound_3D2_below_three_pow_twelve_refuted
#print axioms no_adjacent_below_three_pow_twelve

#print axioms kills_thirteen
#print axioms kills_thirteen_cap
#print axioms kills_thirteen_bound
#print axioms kills_thirteen_max
#print axioms kills_thirteen_maximiser
#print axioms quiet_below_three_pow_thirteen
#print axioms quiet_tree_below_three_pow_thirteen
#print axioms surv_below_three_pow_thirteen
#print axioms gate_below_three_pow_thirteen
#print axioms not_quiet_below_three_pow_thirteen
#print axioms shadow_below_three_pow_thirteen
#print axioms cantorian_below_three_pow_thirteen
#print axioms erdos_receipt_thirteen
#print axioms erdos_receipt_thirteen_literal
#print axioms kill_column_max_thirteen_all
#print axioms kill_column_max_thirteen
#print axioms maximiser_thirteen
#print axioms maximiser_thirteen_unique
#print axioms kill_bound5_below_three_pow_thirteen
#print axioms kill_bound_3D2_below_three_pow_thirteen_refuted
#print axioms pairs_below_thirteen_count
#print axioms pairs_below_thirteen
#print axioms pair_kills_below_thirteen
#print axioms pairs_below_thirteen_die
#print axioms no_adjacent_below_three_pow_thirteen

#print axioms killFrom_le
#print axioms mem_classesOf
#print axioms eq_zero_one_four_of_mem
#print axioms quiet_of_mod_filter
#print axioms quiet_of_kill_table
#print axioms not_killColumn_of_paid
#print axioms entry_hit
#print axioms kill_le_entry
#print axioms kill_max_of_table
#print axioms maximiser_of_table
#print axioms D_501
#print axioms kill_bound_of_table
#print axioms mem_pairsOf
#print axioms no_adjacent_of_pairs

end R18B
