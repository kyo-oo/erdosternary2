/-
rA18b_kernel12.lean — SELECTOR ROUND r18b — THE KERNEL BASE RAISED FROM 3 ^ 7 TO 3 ^ 12, 3 ^ 13 AND 3 ^ 14:
THE QUIET EXPONENTS, THE GATE, THE SHADOWS, THE CANTORIAN POWERS, THE KILL BOUND AND THE KILL
COLUMN BELOW THE NEW BASES, AND THE ADJACENT PAIRS OF THE CLASSES BELOW 3 ^ 13 AND 3 ^ 14
(Operation 114,
session 3).

Lean 4.33.0-rc2 core only (imports the lane modules `spine`, `quiet_tree`, `r1c_tree_gate`,
`r1d_statement`, `r3a_descent`, `r4a_kill`, `r4c2_modpow`, `r4d_element`, `r7b_modpow`,
`r7c_records`, `rA11b_tables`, `rA14b_climbfamily`, `rA15d_adjacent`, all of them earlier lane
modules).  No placeholders, no new axioms, no kernel-bypass tactics and no
`exponentiation.threshold` option: the kernel never forms a power 4 ^ K; every receipt reads the
digits of 4 ^ K through the modular mirror `R4C2.digitMod` of the lane (the only powers the kernel
forms are the moduli 3 ^ (p + 1) with p below 46).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.  `R1D.quiet x` : no
ternary digit of x equals 2 (the gate's predicate; `R1C.quiet`, `R4D.quiet` and `R4D.Shadow` are
the same predicate).  Kill column: `R4A.killColumn K = some c`, the least column c of 4 ^ K
carrying the digit 2 (`none` when 4 ^ K is quiet).  Digit count: `R4A.D K`.  Level L + 1 of the
quiet tree: `surv (L + 1)`, the classes r < 3 ^ L whose power 4 ^ r has no digit 2 in the columns
0..L; its ascending table is `R11B.levelUp L` for L = 12, 13 and 14 (`R11B.mem_<level>`).

THE METHOD.  The kernel base of the lane was 3 ^ 7 (`R4D.shadow_below_three_pow`: the shadows
below 2187 are exactly 0, 1, 4; `R4A.kill_bound_501`: the kill bound below 501).  This module
raises it to the tables of levels 12, 13 and 14.  For a level L with the cap 3 · L + 3 (the bound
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
  * for the levels 13 and 14 the adjacent pairs of the classes below 3 ^ L as the children of
    the pairs of the level below (`pairChildren`: the pair tree of R15D, one lift step read from
    two modular digits per pair; `pairs_below_<level>` lists them in ascending order) and the
    dying column of every pair other than the paid pair (`pairs_below_<level>_die`); for level 12
    the pairs are the receipt of rA15d_adjacent.lean (`R15D.pairsThirteen`).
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
a column at most 36 (the same maximiser).  Below 3 ^ 14 (4782969) the 16384 classes quiet through
column 14 have their first digit 2 at a column at most 42 (the maximiser K = 4538457, the only
one; 3 · D + 3 = 45).  The candidate kill bound has no violation below 3 ^ 14 and its equality
cases there are K = 567 (21) and K = 124984 (36).  The adjacent pairs of the classes below 3 ^ 12
number 233 = fib 13 (rA15d); those below 3 ^ 13 number 377 = fib 14 and those below 3 ^ 14
number 610 = fib 15; the deepest pairs are K = 128802 (both members quiet through column 22,
below 3 ^ 13) and K = 4062108 (both members quiet through column 24, below 3 ^ 14).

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

-- The kernel receipts of this file evaluate one modular search per class of the levels 12, 13
-- and 14 (exponents below 3 ^ 14, moduli below 3 ^ 47) and walk lists of up to 16384 entries; the heartbeat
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

/-- NO ADJACENT QUIET POWERS BELOW 3 ^ L FROM THE PAIR LIST.  Let `pairs` list the pairs of
classes of level L + 1: x is in the list exactly when x and x + 1 are both members of level
L + 1 (L ≥ 1).  Let one member of every pair other than the paid pair (0, 1) die by column M in the
search from column L + 1 over n columns, and let M be below the cap L + 1 + n.  Then no exponent
1 ≤ K < 3 ^ L gives two consecutive quiet powers 4 ^ K and 4 ^ (K + 1).  Two consecutive quiet
powers below 3 ^ L form a pair of classes of level L + 1 (K + 1 < 3 ^ L because K ≢ 2 mod 3),
hence an entry of the list, and the digit 2 of the dying member contradicts its quietness. -/
theorem no_adjacent_of_pairs (L n M : Nat) (hL : 1 ≤ L) (pairs : List Nat)
    (hpairs : ∀ x, x ∈ pairs ↔ (x ∈ surv (L + 1) ∧ x + 1 ∈ surv (L + 1)))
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
  have hKp : K ∈ pairs :=
    (hpairs K).mpr ⟨(surv_mem L K).mpr ⟨hKlt, fun q _ => hq q⟩,
      (surv_mem L (K + 1)).mpr ⟨hlt1, fun q _ => hq1 q⟩⟩
  have hd := R15D.all_decide_imp (fun r => pairDiesFrom r (L + 1) n M)
    (pairs.filter (fun r => decide (0 < r))) hdie K
    (List.mem_filter.mpr ⟨hKp, decide_eq_true_iff.mpr (show 0 < K by omega)⟩)
  rcases hd with h | h
  · exact hq (R15D.killFrom K (L + 1) n) (R15D.killFrom_lt K (L + 1) n (by omega))
  · exact hq1 (R15D.killFrom (K + 1) (L + 1) n) (R15D.killFrom_lt (K + 1) (L + 1) n (by omega))

/-! ### 5. The pairs of a level as the children of the pairs of the level below -/

/-- THE CHILDREN OF A PAIR.  The lifts r + t · 3 ^ n (t = 0, 1, 2) of a pair (r, r + 1) of level
n + 1 that are pairs of level n + 2, read from two modular digits of 4 ^ r: by the lift law of
R15D (`R15D.pair_lift_iff`) and the odometer law, the lift by t is a pair exactly when the two new
digits (a + t) % 3 and (a + t + δ) % 3 avoid the digit 2, where a and δ are the digits of the
columns n + 1 and n of 4 ^ r. -/
def pairChildren (n r : Nat) : List Nat :=
  ((List.range 3).filter
    (fun t => decide ((R4C2.digitMod r (n + 1) + t) % 3 ≠ 2 ∧
      (R4C2.digitMod r (n + 1) + t + R4C2.digitMod r n) % 3 ≠ 2))).map (lift n r)

/-- Membership in the children of a pair: the lifts by the admissible digits. -/
theorem mem_pairChildren (n r x : Nat) :
    x ∈ pairChildren n r ↔ ∃ t : Nat, t < 3 ∧ x = lift n r t ∧
      (R4C2.digitMod r (n + 1) + t) % 3 ≠ 2 ∧ (R4C2.digitMod r (n + 1) + t + R4C2.digitMod r n) % 3 ≠ 2 := by
  unfold pairChildren
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := of_decide_eq_true (List.mem_filter.mp ht).2
    exact ⟨t, List.mem_range.mp (List.mem_filter.mp ht).1, rfl, h1, h2⟩
  · rintro ⟨t, ht, rfl, h1, h2⟩
    exact ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr ht, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩

/-- Membership in the pair list of level 13 of R15D without the bound on the member: the list
`R15D.pairsThirteen` holds exactly the pairs of classes of level 13 (its members are members of
the table of level 12, hence below 3 ^ 12). -/
theorem mem_pairsThirteen (r : Nat) : r ∈ R15D.pairsThirteen ↔ (r ∈ surv 13 ∧ r + 1 ∈ surv 13) := by
  constructor
  · intro hr
    have h0 : r ∈ (R11B.levelUp 12).filter (fun r => R4C2.quietMod 13 (r + 1)) := by
      rw [← R15D.pairs_thirteen]
      exact hr
    have h1 : r ∈ R11B.levelUp 12 := (List.mem_filter.mp h0).1
    exact (R15D.mem_pairsThirteen_iff r ((surv_mem 12 r).mp ((R11B.mem_twelve r).mp h1)).1).mp hr
  · intro h
    exact (R15D.mem_pairsThirteen_iff r ((surv_mem 12 r).mp h.1).1).mpr h

/-- THE PAIRS OF LEVEL n + 2 ARE THE CHILDREN OF THE PAIRS OF LEVEL n + 1.  Let `pairs` hold
exactly the pairs of classes of level n + 1 (n ≥ 1).  Then the lifts of the entries of `pairs` by
the admissible digits are exactly the pairs of classes of level n + 2: a pair of level n + 2 is
the lift of a pair of level n + 1 by one and the same digit (`R15D.pair_parent`), and the lift of
a pair is a pair exactly under the digit condition of `R15D.pair_lift_iff`. -/
theorem mem_flatMap_pairChildren (n : Nat) (hn : 1 ≤ n) (pairs : List Nat)
    (hp : ∀ r, r ∈ pairs → (r ∈ surv (n + 1) ∧ r + 1 ∈ surv (n + 1)))
    (hp' : ∀ r, r ∈ surv (n + 1) → r + 1 ∈ surv (n + 1) → r ∈ pairs) (x : Nat) :
    x ∈ pairs.flatMap (pairChildren n) ↔ (x ∈ surv (n + 2) ∧ x + 1 ∈ surv (n + 2)) := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨t, ht, rfl, h1, h2⟩ := (mem_pairChildren n r x).mp hx
    obtain ⟨hr1, hr2⟩ := hp r hr
    rw [R4C2.digitMod_eq r (n + 1)] at h1 h2
    rw [R4C2.digitMod_eq r n] at h2
    exact (R15D.pair_lift_iff n r hr1 hr2 t ht).mpr ⟨h1, h2⟩
  · rintro ⟨hx, hx1⟩
    obtain ⟨h1, h2⟩ := R15D.pair_parent n x hn hx hx1
    have hlt : x < 3 ^ (n + 1) := ((surv_mem (n + 1) x).mp hx).1
    have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    have ht : x / 3 ^ n < 3 := by
      by_contra h
      have hge : 3 ≤ x / 3 ^ n := by omega
      have hmul : 3 ^ n * 3 ≤ 3 ^ n * (x / 3 ^ n) := Nat.mul_le_mul_left _ hge
      have hdm := Nat.div_add_mod x (3 ^ n)
      omega
    have hdm := Nat.div_add_mod x (3 ^ n)
    have hxl : x = lift n (x % 3 ^ n) (x / 3 ^ n) := by
      unfold lift
      rw [Nat.mul_comm]
      omega
    have hx' : lift n (x % 3 ^ n) (x / 3 ^ n) ∈ surv (n + 2) := by
      rw [hxl]
      exact hx
    have hx1' : lift n (x % 3 ^ n) (x / 3 ^ n) + 1 ∈ surv (n + 2) := by
      rw [hxl]
      exact hx1
    obtain ⟨c1, c2⟩ := (R15D.pair_lift_iff n (x % 3 ^ n) h1 h2 (x / 3 ^ n) ht).mp ⟨hx', hx1'⟩
    rw [← R4C2.digitMod_eq (x % 3 ^ n) (n + 1)] at c1 c2
    rw [← R4C2.digitMod_eq (x % 3 ^ n) n] at c2
    exact ⟨x % 3 ^ n, hp' _ h1 h2, (mem_pairChildren n (x % 3 ^ n) x).mpr ⟨x / 3 ^ n, ht, hxl, c1, c2⟩⟩

/-- THE ASCENDING LIST OF THE CHILDREN.  The merge sort of R11B keeps the members (`R11B.mem_msort`),
so the sorted list of the children holds exactly the pairs of classes of level n + 2. -/
theorem mem_msort_pairChildren (n : Nat) (hn : 1 ≤ n) (pairs : List Nat)
    (hp : ∀ r, r ∈ pairs → (r ∈ surv (n + 1) ∧ r + 1 ∈ surv (n + 1)))
    (hp' : ∀ r, r ∈ surv (n + 1) → r + 1 ∈ surv (n + 1) → r ∈ pairs) (x : Nat) :
    x ∈ R11B.msort (pairs.flatMap (pairChildren n)) ↔ (x ∈ surv (n + 2) ∧ x + 1 ∈ surv (n + 2)) := by
  rw [R11B.mem_msort]
  exact mem_flatMap_pairChildren n hn pairs hp hp' x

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


/-- The adjacent pairs of the classes below 3 ^ 13: the children of the pairs of the classes below 3 ^ 12 (`R15D.pairsThirteen`) by the admissible lift digits (`pairChildren 12`), in ascending order (`R11B.msort`); 377 = fib 14 pairs with the paid pair (0, 1) first. -/
def pairsBelowThirteen : List Nat :=
  R11B.msort (R15D.pairsThirteen.flatMap (pairChildren 12))

/-- The pairs of the list are exactly the pairs of classes of level 14 (`mem_msort_pairChildren`). -/
theorem mem_pairsBelowThirteen (x : Nat) : x ∈ pairsBelowThirteen ↔ (x ∈ surv 14 ∧ x + 1 ∈ surv 14) :=
  mem_msort_pairChildren 12 (by decide) R15D.pairsThirteen
    (fun r hr => (mem_pairsThirteen r).mp hr) (fun r h1 h2 => (mem_pairsThirteen r).mpr ⟨h1, h2⟩) x

/-- The number of adjacent pairs of the classes below 3 ^ 13 is fib 14 = 377 (the kernel sorts the 377 children and counts them; the count of the pair tree of R15D is `R15D.count_pairs_level`). -/
theorem pairs_below_thirteen_count : pairsBelowThirteen.length = R5A.fib 14 := by
  rfl

/-- KERNEL RECEIPT: one member of every pair other than the paid pair has its first digit 2 at a column at most 23 (the search from column 14 over the columns 14..23 suffices; the kernel sorts the children and evaluates the search for the 376 pairs). -/
theorem pairs_below_thirteen_die :
    ((pairsBelowThirteen.filter (fun r => decide (0 < r))).all
      (fun r => decide (pairDiesFrom r 14 10 23))) = true := by
  decide

/-- NO ADJACENT QUIET POWERS BELOW 3 ^ 13: no exponent 1 ≤ K < 3 ^ 13 gives two consecutive quiet powers 4 ^ K and 4 ^ (K + 1).  A pair of quiet powers below 3 ^ 13 is a pair of classes of level 14 (`mem_pairsBelowThirteen`), hence an entry of the list, and one of its members carries the digit 2 at a column at most 23. -/
theorem no_adjacent_below_three_pow_thirteen : ∀ K, 1 ≤ K → K < 3 ^ 13 →
    ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1))) :=
  no_adjacent_of_pairs 13 10 23 (by decide) pairsBelowThirteen (mem_pairsBelowThirteen) pairs_below_thirteen_die
    (by decide)


/-! ### Level 14: the exponents below 3 ^ 14 = 4782969 -/

/-- The kill column table of the classes below 3 ^ 14: for every class r of the table the entry (r, c), where c is the first column at or after 15 (the first column the table leaves open) at which the power 4 ^ r carries the digit 2, searched through column 45; the cap 46 marks a class without a digit 2 in the columns 15..45.  The literal is produced by `../scripts/r18b_check.py --gen`. -/
def killsFourteen : List (Nat × Nat) :=
[
    (0, 46), (1, 46), (4, 46), (166, 15), (567, 21), (822, 15), (939, 15), (1668, 16),
    (2623, 15), (3415, 15), (4060, 17), (4332, 15), (4692, 15), (5211, 15), (5755, 19), (6655, 15),
    (6681, 15), (6886, 19), (7057, 19), (7410, 18), (7726, 16), (7732, 18), (7788, 20), (7789, 19),
    (8229, 15), (8460, 16), (8461, 17), (8518, 17), (9031, 16), (9597, 17), (9757, 15), (9892, 21),
    (9975, 17), (9976, 15), (10704, 16), (10947, 16), (11182, 15), (11322, 15), (11376, 15), (11457, 15),
    (12225, 16), (12322, 17), (12403, 20), (12429, 15), (12729, 27), (13080, 16), (13216, 17), (13231, 17),
    (13558, 15), (13944, 16), (14223, 16), (14293, 15), (14688, 17), (14769, 18), (15276, 17), (15309, 16),
    (15345, 18), (15556, 15), (15589, 15), (15750, 16), (15889, 16), (15924, 16), (16318, 16), (17328, 16),
    (17463, 16), (17508, 16), (17509, 19), (18192, 17), (18319, 18), (18418, 19), (18543, 15), (18739, 18),
    (19237, 15), (19612, 17), (19695, 21), (19746, 17), (20413, 17), (20532, 15), (20649, 19), (21151, 15),
    (21307, 15), (21384, 17), (22366, 18), (23035, 15), (23043, 18), (23098, 16), (23356, 17), (23715, 16),
    (24753, 19), (24796, 18), (25444, 15), (25821, 18), (26109, 15), (26284, 15), (26488, 17), (26811, 15),
    (26874, 15), (27496, 15), (29524, 15), (29997, 15), (30163, 15), (30252, 15), (31347, 23), (31557, 16),
    (31864, 15), (32089, 20), (32400, 20), (33192, 15), (33400, 17), (33492, 19), (33727, 16), (33949, 23),
    (34704, 15), (35272, 21), (36444, 19), (37146, 16), (37191, 18), (37368, 15), (37503, 16), (38152, 18),
    (38155, 15), (38920, 19), (39487, 19), (39862, 17), (39888, 15), (39889, 15), (40188, 15), (40656, 16),
    (40818, 15), (41239, 17), (41635, 15), (41994, 15), (42310, 15), (42529, 17), (42618, 17), (42654, 20),
    (42849, 16), (42934, 16), (43051, 15), (43707, 19), (43933, 15), (43977, 15), (43984, 16), (44181, 20),
    (44436, 19), (44992, 15), (45792, 16), (45927, 18), (46047, 21), (46441, 17), (46623, 27), (46660, 16),
    (46936, 15), (46974, 18), (47071, 18), (47178, 15), (47179, 20), (47979, 23), (47980, 17), (48150, 16),
    (48196, 15), (48303, 16), (49149, 15), (49654, 17), (49680, 16), (49944, 17), (50341, 15), (50395, 15),
    (51660, 18), (51795, 16), (52276, 20), (52771, 23), (52852, 15), (53325, 15), (53410, 18), (53415, 15),
    (53535, 17), (54922, 20), (55039, 15), (55269, 22), (55270, 15), (55305, 16), (55902, 15), (56520, 17),
    (56577, 16), (57376, 15), (57385, 18), (57712, 16), (57909, 16), (58360, 15), (58644, 17), (58645, 16),
    (58972, 15), (59215, 16), (59481, 17), (59572, 16), (59616, 15), (59679, 15), (59788, 19), (60274, 17),
    (60292, 16), (60781, 17), (61087, 26), (61237, 15), (62482, 15), (62802, 15), (63274, 16), (63309, 21),
    (63381, 19), (63516, 15), (63937, 17), (64909, 17), (64921, 16), (65496, 19), (66132, 15), (66297, 15),
    (66351, 15), (66402, 17), (66459, 18), (66537, 15), (66781, 17), (67342, 15), (67392, 18), (67455, 16),
    (68530, 15), (68554, 17), (68806, 15), (68962, 15), (69024, 15), (69025, 19), (69337, 20), (69498, 17),
    (69907, 15), (70066, 16), (70093, 17), (70173, 20), (70416, 16), (70425, 23), (70506, 16), (70564, 16),
    (70906, 16), (71227, 17), (71452, 15), (72184, 15), (72265, 16), (72292, 18), (72766, 15), (72901, 15),
    (73143, 16), (73639, 16), (73711, 19), (74641, 16), (74682, 19), (75150, 15), (75285, 26), (75334, 15),
    (75609, 20), (75810, 16), (76260, 15), (76734, 15), (78309, 16), (79246, 19), (79462, 16), (79570, 28),
    (79581, 21), (79582, 19), (79705, 16), (80389, 19), (81001, 15), (81108, 15), (81514, 18), (81648, 15),
    (81649, 16), (81846, 16), (82144, 16), (82713, 15), (82749, 18), (82957, 15), (83188, 25), (83845, 15),
    (83863, 18), (84465, 16), (84577, 16), (84604, 15), (84847, 16), (85179, 15), (85459, 16), (86143, 18),
    (86220, 17), (86221, 17), (86385, 15), (86950, 18), (87166, 17), (87516, 15), (88110, 19), (88302, 15),
    (88572, 16), (88573, 16), (88645, 16), (89136, 19), (89353, 15), (89730, 15), (89911, 18), (90234, 23),
    (90702, 20), (91291, 17), (91449, 15), (91450, 22), (91894, 16), (92286, 17), (92469, 15), (92587, 16),
    (92857, 16), (93150, 17), (93906, 16), (94041, 15), (94366, 15), (95266, 22), (95998, 15), (96016, 17),
    (96151, 20), (97200, 20), (98128, 16), (98478, 18), (98652, 16), (98847, 17), (98929, 16), (99045, 16),
    (99145, 15), (99237, 21), (99238, 17), (99265, 17), (99337, 15), (99388, 15), (99507, 15), (99516, 16),
    (100606, 20), (100768, 15), (101196, 15), (101359, 18), (101827, 15), (101853, 16), (101983, 15), (102258, 17),
    (102259, 17), (102396, 21), (102747, 15), (102756, 19), (102829, 15), (102882, 15), (103113, 17), (103176, 16),
    (103221, 16), (103383, 15), (103518, 16), (103627, 21), (103765, 16), (103836, 15), (104530, 15), (104553, 16),
    (104689, 15), (104970, 15), (105096, 17), (105259, 15), (105301, 17), (105543, 15), (105948, 16), (105949, 18),
    (105985, 15), (106708, 15), (107014, 16), (107130, 16), (107743, 20), (108409, 19), (109872, 17), (109873, 19),
    (110593, 20), (110997, 16), (111006, 17), (111180, 15), (111460, 16), (112464, 16), (112710, 22), (112762, 15),
    (114319, 16), (115210, 18), (115392, 16), (115680, 16), (115797, 15), (115905, 15), (115924, 15), (116434, 18),
    (116478, 15), (117201, 17), (117397, 17), (117535, 17), (117867, 15), (118485, 16), (118620, 18), (118837, 21),
    (118920, 17), (119566, 15), (119664, 17), (119998, 18), (120136, 16), (120214, 15), (120649, 19), (121042, 18),
    (121531, 15), (122017, 16), (122913, 19), (123066, 20), (123853, 18), (124753, 16), (124779, 16), (124984, 36),
    (125400, 19), (126111, 21), (126391, 15), (126504, 18), (127164, 17), (127587, 16), (127881, 15), (127947, 19),
    (128011, 15), (128092, 16), (128227, 17), (128298, 15), (128317, 16), (128514, 15), (128578, 18), (128802, 23),
    (128803, 23), (128865, 21), (129142, 15), (129153, 22), (129154, 17), (129226, 15), (129270, 15), (129613, 19),
    (129762, 15), (130935, 16), (131233, 18), (131341, 15), (131545, 16), (131607, 15), (132042, 16), (132043, 16),
    (132148, 22), (132285, 20), (132607, 17), (132844, 18), (132984, 21), (134002, 15), (134022, 19), (134094, 17),
    (134137, 15), (134140, 16), (134148, 15), (134335, 17), (135715, 16), (135783, 15), (136116, 17), (136174, 16),
    (136641, 15), (137376, 16), (137781, 20), (137793, 16), (138217, 17), (138720, 16), (138882, 22), (139438, 19),
    (139972, 16), (140134, 16), (140248, 15), (140698, 17), (140944, 16), (141196, 15), (141264, 16), (141813, 15),
    (141841, 18), (142399, 15), (142851, 21), (143536, 17), (143626, 22), (143802, 15), (143976, 15), (144208, 15),
    (144342, 15), (144343, 15), (144382, 17), (144436, 19), (144535, 15), (144864, 17), (144972, 16), (145038, 23),
    (145134, 16), (145434, 17), (145632, 22), (146215, 15), (148095, 15), (148359, 15), (148567, 17), (149157, 19),
    (149283, 15), (149887, 29), (150372, 17), (150789, 18), (150826, 16), (150996, 20), (151147, 15), (151267, 16),
    (151426, 15), (151830, 16), (151831, 23), (152074, 15), (152146, 18), (152155, 18), (152686, 20), (152802, 15),
    (153777, 15), (153939, 18), (154066, 20), (154093, 15), (154251, 17), (154341, 19), (154935, 16), (155200, 21),
    (155595, 15), (156016, 17), (156115, 21), (156199, 17), (156763, 16), (157060, 17), (157071, 17), (157098, 15),
    (157177, 16), (157252, 15), (157387, 16), (157557, 18), (157701, 17), (157896, 17), (157978, 15), (158437, 15),
    (158556, 16), (158557, 24), (158625, 15), (160147, 16), (160245, 15), (160443, 18), (160578, 16), (160617, 32),
    (160824, 18), (161445, 20), (161878, 16), (161931, 31), (161932, 18), (162031, 17), (162595, 18), (163983, 16),
    (164308, 16), (164640, 16), (164721, 19), (165118, 18), (165186, 15), (165789, 16), (165807, 15), (166063, 15),
    (166459, 17), (166495, 17), (166530, 18), (166708, 15), (166842, 15), (166953, 15), (166969, 20), (167313, 19),
    (167664, 15), (168042, 19), (168462, 15), (168588, 17), (168831, 16), (169570, 16), (170193, 15), (170229, 15),
    (170301, 15), (170866, 20), (171109, 18), (171282, 20), (171508, 15), (171558, 15), (171811, 17), (172210, 16),
    (173056, 22), (173097, 15), (173403, 21), (173503, 16), (173506, 22), (173700, 24), (173946, 15), (174069, 19),
    (174954, 16), (175783, 17), (175810, 15), (175932, 16), (175936, 16), (176250, 16), (176584, 21), (176616, 18),
    (176790, 16), (176916, 16), (177148, 15), (177313, 17), (177427, 16), (177985, 15), (178240, 20), (178312, 15),
    (178374, 17), (178615, 18), (178771, 17), (178815, 15), (179949, 17), (180499, 15), (180585, 16), (180693, 16),
    (180828, 25), (180990, 17), (181614, 16), (181714, 17), (181845, 16), (182035, 19), (182358, 19), (182880, 16),
    (182902, 15), (182908, 15), (183709, 16), (183771, 17), (183802, 15), (183817, 26), (184323, 15), (184936, 16),
    (185004, 17), (187056, 17), (187596, 15), (187870, 16), (187914, 24), (188202, 15), (188469, 18), (188514, 16),
    (188676, 19), (189117, 15), (189334, 16), (189469, 16), (189876, 22), (190227, 18), (190462, 17), (190701, 17),
    (191656, 15), (191835, 15), (191893, 22), (192114, 15), (192321, 15), (192820, 20), (193629, 16), (193752, 15),
    (194655, 24), (195223, 15), (195582, 15), (195886, 15), (196473, 15), (196696, 17), (196951, 15), (197425, 15),
    (197653, 16), (197796, 15), (197833, 16), (197991, 15), (198477, 17), (198612, 18), (198613, 18), (198703, 16),
    (198849, 16), (199611, 16), (200052, 20), (200190, 16), (200245, 25), (200511, 16), (200811, 16), (200890, 15),
    (201090, 20), (201313, 15), (201636, 16), (201943, 17), (202375, 17), (202450, 15), (202851, 15), (203025, 18),
    (203431, 15), (203485, 16), (203635, 21), (203905, 16), (204228, 17), (204229, 19), (204535, 17), (204562, 17),
    (204642, 17), (205582, 15), (206400, 16), (206587, 17), (206671, 15), (206806, 19), (208002, 15), (208522, 18),
    (208936, 19), (209233, 15), (209412, 17), (210046, 15), (210145, 16), (210196, 15), (210685, 18), (210961, 16),
    (211096, 16), (211123, 15), (211653, 15), (211797, 16), (212139, 16), (212826, 17), (213591, 18), (213637, 15),
    (213960, 15), (214293, 16), (214338, 19), (214840, 16), (215163, 19), (215616, 16), (215794, 16), (216147, 16),
    (216549, 19), (216900, 17), (217009, 19), (217435, 16), (217479, 16), (217738, 15), (217965, 18), (218245, 22),
    (218566, 15), (218701, 15), (219429, 18), (219765, 16), (219946, 16), (220081, 15), (220171, 21), (220401, 16),
    (221080, 18), (221274, 15), (221481, 15), (221860, 16), (222058, 21), (222939, 15), (223588, 15), (223641, 16),
    (224013, 26), (224239, 15), (224815, 24), (225343, 19), (225579, 18), (225585, 18), (225586, 16), (226002, 16),
    (226018, 15), (226227, 15), (226326, 17), (226713, 21), (226755, 16), (226801, 17), (227280, 19), (227461, 15),
    (227488, 15), (227542, 15), (228619, 16), (229350, 16), (229915, 16), (229918, 16), (230331, 19), (230368, 16),
    (230427, 16), (230601, 17), (230644, 15), (230736, 15), (230931, 17), (231282, 15), (231534, 15), (231592, 22),
    (232825, 20), (233049, 15), (233320, 16), (234705, 17), (234832, 18), (234859, 22), (234982, 24), (235252, 15),
    (235773, 15), (236197, 15), (236232, 16), (236826, 19), (237034, 16), (237118, 27), (237423, 17), (238384, 16),
    (238978, 18), (239869, 15), (239881, 15), (240228, 15), (240456, 17), (240528, 19), (240652, 17), (241299, 15),
    (241542, 16), (242056, 15), (242217, 15), (242761, 15), (242950, 15), (243001, 19), (243279, 19), (243372, 15),
    (243444, 15), (243685, 18), (244144, 15), (244489, 18), (244539, 15), (244656, 16), (244809, 17), (244810, 19),
    (244944, 15), (244945, 15), (245685, 19), (245701, 16), (245872, 18), (245979, 17), (246817, 15), (247225, 16),
    (247368, 15), (247698, 17), (247711, 18), (248053, 16), (248512, 18), (248925, 16), (249033, 15), (249276, 16),
    (249331, 15), (249555, 15), (249705, 20), (249913, 16), (249933, 17), (250290, 19), (250321, 17), (250383, 17),
    (250786, 17), (251082, 22), (251101, 17), (251752, 15), (251869, 25), (252135, 16), (252192, 15), (252234, 15),
    (252246, 22), (252678, 15), (252730, 17), (253650, 15), (253755, 16), (253939, 15), (254214, 21), (255190, 15),
    (255474, 15), (255522, 15), (255591, 17), (255592, 22), (255744, 18), (256393, 15), (256609, 15), (256618, 16),
    (256717, 15), (256728, 16), (257040, 15), (257662, 18), (257898, 15), (258148, 16), (258858, 16), (259101, 16),
    (259239, 19), (259632, 15), (259798, 15), (259968, 21), (260104, 15), (260335, 19), (260992, 15), (261010, 16),
    (262153, 15), (262326, 16), (262476, 20), (263179, 15), (263368, 17), (263413, 20), (263487, 16), (263613, 17),
    (263736, 19), (264816, 15), (265720, 17), (265788, 18), (265792, 16), (265855, 16), (266121, 20), (266295, 16),
    (266737, 17), (266808, 15), (266896, 16), (266923, 17), (267058, 21), (267255, 17), (267394, 15), (269014, 16),
    (269041, 17), (269094, 23), (269095, 19), (269122, 21), (269437, 15), (269734, 15), (270541, 15), (271155, 15),
    (271624, 16), (272037, 24), (272280, 16), (273207, 15), (273333, 16), (273342, 16), (273387, 15), (274347, 15),
    (274410, 19), (275169, 20), (275275, 16), (275350, 16), (275655, 15), (275682, 21), (275998, 15), (276384, 16),
    (276484, 17), (276663, 16), (276790, 20), (276805, 15), (277014, 20), (277345, 27), (277678, 15), (277753, 15),
    (277915, 16), (278029, 16), (278506, 15), (278752, 15), (278922, 19), (279108, 16), (279220, 17), (279894, 15),
    (279903, 22), (280254, 19), (280260, 21), (280377, 22), (280773, 20), (280774, 15), (281422, 15), (281835, 21),
    (281836, 15), (282081, 15), (282123, 16), (282186, 15), (282243, 16), (282448, 15), (282637, 19), (282973, 20),
    (283096, 22), (283374, 15), (283996, 17), (284239, 27), (285043, 15), (285781, 15), (286011, 17), (287254, 15),
    (287320, 16), (287436, 17), (287740, 17), (287856, 15), (287991, 21), (288121, 15), (288291, 17), (288472, 15),
    (289009, 17), (289785, 15), (289857, 16), (289909, 15), (289935, 16), (289936, 16), (290385, 17), (291195, 18),
    (291465, 15), (291466, 15), (291600, 21), (291798, 19), (291799, 20), (292032, 24), (292044, 16), (292827, 17),
    (293179, 16), (294031, 21), (294714, 18), (295033, 22), (296067, 18), (296535, 22), (296713, 15), (296811, 19),
    (297298, 15), (297433, 17), (297796, 16), (298683, 18), (299088, 17), (299305, 16), (299586, 17), (299659, 15),
    (300469, 23), (300595, 24), (301810, 17), (301818, 16), (301842, 18), (301926, 20), (301972, 15), (301999, 15),
    (302493, 18), (302967, 15), (303844, 20), (303922, 15), (304573, 22), (305661, 20), (305725, 20), (305950, 22),
    (306760, 16), (307674, 16), (308380, 16), (308476, 15), (308692, 16), (309190, 27), (309295, 19), (309754, 20),
    (309991, 16), (310014, 15), (310554, 15), (311169, 15), (311184, 21), (311482, 17), (311563, 15), (311698, 19),
    (311805, 16), (312753, 21), (312754, 22), (312988, 18), (313480, 20), (313788, 16), (314505, 15), (314641, 19),
    (314922, 17), (314940, 22), (314941, 22), (315669, 15), (317611, 21), (317844, 15), (317845, 15), (318042, 16),
    (318216, 15), (318681, 15), (319017, 15), (319384, 18), (319411, 16), (319689, 15), (320059, 18), (320140, 23),
    (320152, 18), (321354, 18), (321355, 18), (321375, 20), (321418, 18), (321583, 17), (321772, 18), (322056, 16),
    (322119, 16), (322222, 16), (322416, 17), (322428, 15), (322536, 15), (323029, 15), (323157, 20), (323712, 15),
    (323758, 17), (325242, 17), (325332, 20), (325633, 15), (325651, 18), (325956, 22), (326107, 17), (326443, 16),
    (326457, 20), (326592, 15), (326785, 16), (327034, 21), (327250, 17), (327936, 15), (328063, 18), (328171, 17),
    (328243, 15), (328330, 16), (328333, 18), (328414, 19), (328842, 15), (328873, 18), (328972, 15), (329590, 15),
    (329616, 16), (329814, 16), (330517, 16), (330555, 17), (331213, 17), (331246, 17), (331329, 15), (331381, 18),
    (331689, 19), (332058, 27), (332382, 15), (332613, 22), (332946, 21), (333004, 20), (333910, 15), (333918, 15),
    (334323, 16), (334324, 16), (334399, 16), (334848, 15), (335352, 15), (335614, 26), (335703, 18), (335839, 15),
    (336258, 20), (336343, 15), (336393, 15), (336484, 15), (337078, 17), (337774, 18), (337833, 20), (337863, 15),
    (338094, 15), (338592, 16), (338943, 16), (339078, 17), (339229, 23), (339499, 17), (339714, 18), (340237, 19),
    (341868, 15), (342111, 15), (342400, 15), (342424, 16), (342936, 16), (343129, 17), (343191, 18), (343224, 16),
    (343225, 15), (343395, 15), (343525, 18), (343548, 15), (343855, 15), (344424, 15), (344740, 15), (344830, 17),
    (345189, 15), (345735, 17), (346068, 16), (346369, 15), (346798, 16), (347619, 16), (347656, 19), (348013, 21),
    (348570, 19), (348877, 16), (348906, 15), (348958, 16), (348985, 21), (350167, 15), (350203, 16), (350500, 22),
    (351147, 20), (351460, 16), (351876, 17), (352101, 18), (352170, 19), (352228, 18), (352930, 16), (353142, 16),
    (353397, 15), (353889, 16), (353890, 16), (354063, 18), (354726, 15), (354790, 17), (354861, 16), (354924, 17),
    (355116, 15), (355762, 19), (355918, 16), (355995, 15), (356026, 15), (357076, 15), (357303, 19), (357709, 23),
    (358047, 16), (358311, 18), (358354, 15), (358626, 15), (358708, 17), (358761, 17), (358762, 15), (358861, 15),
    (359109, 19), (359920, 17), (360567, 18), (360624, 16), (360721, 16), (360856, 15), (360867, 15), (360895, 17),
    (360964, 17), (360975, 15), (361377, 25), (361693, 16), (361782, 20), (361948, 15), (362020, 22), (362151, 21),
    (362395, 15), (362523, 16), (362874, 15), (362893, 16), (363289, 15), (363325, 17), (364582, 18), (364698, 18),
    (364743, 16), (364836, 17), (365017, 16), (365061, 15), (365311, 16), (365418, 25), (365661, 15), (366481, 16),
    (366519, 15), (366697, 16), (366700, 15), (367456, 18), (367848, 15), (368382, 15), (368667, 16), (368803, 15),
    (369639, 17), (369927, 17), (369967, 17), (370044, 16), (370197, 16), (370218, 15), (370336, 17), (370395, 16),
    (370530, 17), (370612, 15), (370747, 15), (371560, 15), (371578, 15), (371748, 17), (371910, 25), (372114, 18),
    (372613, 15), (372627, 15), (372628, 15), (372640, 18), (372837, 19), (373284, 17), (373446, 20), (373989, 24),
    (373990, 15), (374098, 15), (374143, 15), (374826, 15), (374827, 15), (376353, 16), (377140, 17), (377958, 17),
    (379398, 16), (379522, 17), (380092, 15), (380307, 16), (380532, 17), (380632, 22), (381052, 17), (381271, 17),
    (381511, 16), (381547, 15), (381711, 15), (381789, 17), (382891, 15), (383050, 18), (384457, 15), (384700, 17),
    (384835, 16), (385149, 16), (385669, 15), (385851, 15), (386083, 18), (386202, 17), (386271, 15), (386293, 17),
    (386299, 15), (386568, 17), (386694, 16), (386695, 15), (386742, 16), (387292, 15), (387343, 20), (387379, 22),
    (387486, 15), (387531, 15), (388026, 16), (388108, 16), (388800, 16), (388863, 29), (389151, 15), (389286, 21),
    (389901, 17), (390295, 16), (390430, 16), (390537, 16), (391359, 17), (391995, 17), (392040, 18), (392053, 16),
    (392445, 16), (392941, 23), (393294, 17), (393723, 16), (393780, 15), (394024, 15), (394390, 19), (394401, 17),
    (394482, 15), (394483, 15), (394885, 15), (395226, 15), (395392, 15), (395401, 25), (395533, 16), (395713, 18),
    (396283, 16), (396288, 15), (396462, 16), (396534, 19), (396576, 16), (396774, 16), (397093, 16), (397098, 15),
    (397503, 15), (397504, 15), (398001, 15), (398271, 16), (398466, 15), (398628, 21), (398730, 15), (398773, 15),
    (399286, 16), (399798, 18), (399936, 19), (400330, 15), (400341, 17), (400788, 17), (400917, 15), (401386, 22),
    (401449, 21), (401673, 16), (401953, 16), (402274, 18), (402409, 15), (402412, 18), (402574, 15), (402733, 16),
    (403165, 16), (403374, 16), (404065, 15), (404238, 15), (404716, 16), (404788, 16), (405534, 15), (406219, 15),
    (406251, 15), (406497, 17), (406668, 20), (407062, 16), (407107, 21), (407478, 15), (407748, 15), (407829, 15),
    (407926, 15), (408250, 15), (409005, 15), (409972, 18), (411679, 17), (411723, 18), (411979, 17), (412095, 16),
    (412399, 25), (413208, 15), (413209, 15), (413343, 22), (413580, 15), (413707, 16), (413839, 15), (414082, 15),
    (414181, 15), (414265, 15), (414282, 20), (414570, 16), (414909, 17), (415000, 15), (415084, 18), (415243, 18),
    (416260, 17), (416287, 15), (416533, 16), (416911, 16), (417001, 16), (417028, 15), (417187, 15), (417568, 15),
    (417810, 15), (417954, 15), (418035, 15), (418041, 16), (418690, 15), (418693, 16), (418969, 16), (419076, 15),
    (419908, 19), (420097, 16), (420519, 17), (421069, 28), (421131, 18), (421194, 15), (421291, 15), (421561, 15),
    (421645, 16), (421804, 15), (421957, 15), (422058, 19), (422092, 18), (423057, 16), (423126, 19), (423184, 15),
    (423235, 20), (423747, 15), (423748, 15), (423885, 17), (423964, 15), (424291, 16), (424318, 15), (424372, 17),
    (424387, 16), (424399, 15), (424665, 15), (425007, 17), (425524, 15), (425659, 15), (426180, 15), (426852, 17),
    (426901, 15), (427161, 15), (427512, 16), (427530, 16), (428422, 16), (428619, 16), (429016, 16), (429247, 20),
    (429393, 16), (429825, 15), (430011, 17), (430762, 15), (430833, 17), (431028, 16), (431086, 18), (431157, 17),
    (431361, 15), (431362, 15), (431662, 16), (431689, 15), (432495, 15), (432621, 19), (432669, 16), (433026, 16),
    (433027, 16), (433030, 15), (433767, 16), (434091, 18), (434650, 16), (434808, 18), (434809, 19), (434926, 16),
    (435045, 17), (435654, 15), (436179, 15), (436314, 16), (436378, 15), (436509, 21), (436707, 19), (437007, 15),
    (438787, 15), (439302, 16), (439356, 16), (439780, 17), (440109, 15), (440326, 15), (440379, 21), (440424, 17),
    (440437, 15), (440559, 15), (440596, 15), (440814, 17), (441487, 15), (442918, 20), (443884, 15), (444054, 20),
    (444070, 15), (444208, 21), (444528, 17), (444541, 15), (444718, 16), (445207, 15), (445608, 15), (445744, 15),
    (446071, 15), (446161, 18), (446269, 17), (446743, 16), (446878, 16), (447373, 16), (447931, 15), (447993, 15),
    (448200, 15), (449184, 16), (450003, 15), (450180, 15), (450846, 17), (451261, 19), (452146, 15), (452316, 22),
    (452802, 15), (452946, 15), (453073, 25), (453096, 21), (453141, 15), (453223, 17), (453339, 18), (453682, 18),
    (453801, 15), (453802, 15), (453870, 16), (453874, 16), (454747, 17), (454762, 15), (454825, 15), (455490, 21),
    (455511, 18), (455931, 22), (456553, 15), (456690, 16), (457176, 15), (457177, 15), (457401, 19), (457515, 15),
    (457840, 21), (458569, 16), (459228, 15), (459766, 17), (460414, 16), (461034, 15), (461143, 16), (461424, 17),
    (462087, 19), (462306, 15), (462928, 15), (463023, 15), (463656, 18), (463707, 17), (463833, 19), (464076, 15),
    (465268, 16), (465427, 15), (466354, 17), (466932, 23), (467218, 19), (467455, 15), (468342, 16), (468343, 27),
    (468751, 17), (468810, 26), (469179, 20), (469191, 17), (469314, 16), (470199, 25), (471144, 16), (471177, 15),
    (471178, 17), (471495, 15), (471861, 15), (472161, 15), (472180, 20), (472321, 20), (472428, 19), (472756, 19),
    (472779, 20), (472914, 21), (472915, 21), (473620, 15), (474049, 15), (474292, 19), (475336, 16), (475401, 15),
    (475672, 21), (475825, 15), (475830, 24), (476050, 15), (476073, 15), (476235, 15), (476236, 15), (476424, 16),
    (476452, 25), (476617, 22), (476875, 18), (477742, 15), (478012, 22), (478237, 15), (478665, 17), (478722, 15),
    (479449, 15), (479791, 24), (480249, 15), (481387, 15), (481458, 20), (481873, 24), (482241, 15), (482305, 15),
    (482592, 16), (482611, 17), (482961, 21), (483159, 15), (483178, 18), (484150, 17), (484362, 16), (484570, 18),
    (484714, 17), (485229, 17), (485707, 15), (485758, 15), (485946, 15), (486201, 18), (486244, 23), (486480, 15),
    (486579, 18), (486615, 15), (486685, 16), (487566, 16), (487981, 18), (488296, 16), (488442, 15), (488677, 18),
    (488710, 15), (489060, 19), (489153, 18), (489187, 16), (489855, 15), (490008, 15), (490009, 15), (491787, 20),
    (492004, 15), (492138, 15), (492642, 16), (493140, 16), (493527, 15), (493543, 16), (493975, 16), (494626, 18),
    (494758, 28), (495054, 15), (495355, 17), (495558, 15), (496092, 18), (496164, 15), (496881, 15), (497287, 16),
    (497421, 19), (498096, 18), (498213, 15), (498351, 17), (498565, 16), (498802, 16), (499369, 21), (499486, 16),
    (499683, 26), (499863, 15), (499887, 16), (499888, 16), (500304, 15), (501148, 17), (501319, 18), (501915, 15),
    (501984, 25), (502050, 18), (502317, 17), (502479, 15), (502644, 17), (502780, 15), (502798, 15), (503119, 22),
    (503590, 20), (503604, 17), (503932, 16), (504369, 18), (505210, 22), (505318, 16), (505480, 16), (505812, 18),
    (505884, 16), (506020, 16), (506034, 15), (506200, 18), (506341, 18), (506422, 20), (506737, 17), (506898, 17),
    (507664, 16), (507709, 16), (508233, 16), (508387, 15), (508476, 15), (508609, 17), (508882, 18), (509205, 19),
    (509457, 15), (509494, 23), (509529, 15), (510310, 15), (510606, 15), (511365, 16), (511392, 15), (511771, 15),
    (511794, 15), (511851, 21), (512038, 19), (512194, 17), (512254, 15), (513405, 15), (513426, 16), (513540, 19),
    (513631, 15), (513777, 16), (514632, 18), (514674, 15), (514737, 17), (514921, 15), (516172, 20), (516969, 15),
    (517105, 18), (517384, 17), (518034, 19), (518277, 17), (518382, 16), (518602, 18), (519168, 16), (519258, 16),
    (519291, 18), (519412, 16), (519547, 15), (519571, 16), (520507, 15), (520510, 16), (520588, 18), (520672, 15),
    (521355, 22), (521571, 15), (521752, 16), (521977, 20), (522000, 21), (522046, 15), (522937, 17), (523080, 15),
    (523216, 16), (524475, 19), (524595, 15), (524989, 17), (525244, 15), (525403, 17), (525576, 24), (526123, 16),
    (526131, 18), (526176, 15), (526267, 15), (527503, 18), (528240, 15), (528912, 17), (528969, 15), (530230, 16),
    (530740, 17), (530752, 15), (530878, 17), (531442, 16), (531445, 15), (532380, 15), (532668, 18), (532669, 18),
    (533173, 21), (533817, 19), (534064, 16), (534721, 18), (534856, 22), (535458, 17), (535501, 15), (536133, 15),
    (536409, 15), (536544, 24), (536787, 17), (537196, 15), (537868, 15), (537888, 15), (538014, 15), (538038, 16),
    (538065, 16), (538096, 19), (538617, 17), (538794, 15), (538839, 15), (538851, 18), (539167, 15), (539173, 15),
    (539229, 21), (539230, 17), (539454, 17), (539542, 16), (539766, 15), (539959, 15), (540021, 16), (540436, 20),
    (540472, 16), (540946, 16), (541198, 17), (541281, 16), (541416, 21), (541570, 18), (541660, 16), (541729, 15),
    (542145, 16), (542227, 16), (542458, 15), (542623, 16), (542899, 15), (542943, 15), (543199, 18), (543763, 15),
    (543844, 17), (543870, 18), (544603, 16), (544999, 17), (545158, 15), (545385, 16), (545734, 16), (546031, 15),
    (546210, 18), (546408, 15), (547033, 18), (547330, 16), (547479, 20), (547480, 16), (547759, 15), (547923, 18),
    (548290, 15), (548769, 17), (548895, 20), (549058, 22), (549261, 15), (549633, 17), (549760, 15), (549859, 15),
    (550405, 16), (550435, 16), (550678, 22), (550767, 20), (551125, 17), (551854, 16), (551962, 19), (552225, 22),
    (552285, 16), (552576, 25), (553143, 16), (553393, 16), (554404, 15), (554536, 15), (554539, 15), (555012, 18),
    (555384, 15), (555885, 16), (556194, 19), (556237, 17), (557550, 17), (557679, 15), (557721, 18), (557725, 17),
    (558315, 17), (558613, 15), (558858, 15), (558975, 16), (558981, 15), (559342, 15), (560196, 16), (560502, 20),
    (561604, 21), (561693, 15), (561828, 16), (562122, 16), (562788, 15), (563094, 17), (563305, 17), (563349, 15),
    (563530, 18), (564034, 27), (564682, 27), (564933, 18), (565038, 17), (565068, 15), (565174, 15), (565390, 15),
    (567048, 15), (567436, 15), (567594, 17), (567792, 16), (568254, 15), (568390, 17), (569542, 20), (569592, 18),
    (569593, 16), (569596, 16), (570361, 15), (570519, 16), (570820, 20), (570927, 15), (570928, 17), (571303, 18),
    (571402, 22), (571537, 17), (571548, 17), (571657, 17), (571773, 15), (572097, 24), (572590, 21), (572680, 18),
    (573751, 24), (573960, 16), (574219, 17), (574353, 15), (574492, 16), (574651, 15), (575374, 16), (576433, 16),
    (576922, 15), (577080, 16), (577081, 16), (577362, 17), (577368, 15), (577477, 19), (577882, 18), (578109, 16),
    (578307, 16), (578341, 15), (578377, 17), (578415, 17), (578461, 15), (578596, 16), (578619, 16), (578755, 15),
    (578820, 20), (579150, 15), (579420, 15), (579421, 15), (579555, 20), (579559, 20), (579591, 15), (579744, 22),
    (580135, 15), (580483, 23), (580620, 17), (581212, 15), (581754, 17), (582499, 16), (582681, 18), (582985, 17),
    (583236, 23), (583815, 15), (584721, 20), (584851, 15), (584901, 15), (585030, 17), (585225, 16), (585630, 22),
    (585828, 15), (586480, 19), (586710, 16), (586711, 16), (587277, 18), (588018, 16), (588366, 15), (588817, 17),
    (588826, 21), (588999, 17), (589153, 16), (589279, 15), (589338, 15), (589350, 17), (590413, 18), (590484, 15),
    (590656, 17), (590727, 16), (591057, 16), (591229, 15), (592056, 15), (592390, 19), (592543, 17), (592678, 16),
    (594715, 15), (595101, 19), (595714, 15), (596223, 17), (596251, 15), (596362, 16), (597790, 17), (597900, 17),
    (598143, 15), (598212, 22), (598279, 16), (598341, 16), (598792, 23), (598815, 15), (598950, 16), (598951, 15),
    (599205, 21), (599971, 19), (599995, 15), (600330, 16), (600399, 17), (600465, 15), (600466, 15), (600778, 15),
    (601032, 16), (601059, 18), (601507, 15), (601534, 15), (602019, 15), (602347, 19), (603706, 16), (603849, 16),
    (603937, 15), (604048, 16), (604207, 17), (604227, 21), (604299, 22), (604659, 15), (604863, 17), (605080, 16),
    (605152, 19), (606117, 17), (606123, 18), (606240, 16), (606775, 16), (607095, 15), (607251, 27), (607774, 18),
    (607944, 15), (607980, 15), (608049, 18), (608304, 21), (608809, 17), (609229, 15), (609480, 18), (609750, 22),
    (610914, 17), (611011, 18), (611820, 15), (611830, 15), (611874, 15), (612442, 16), (612640, 20), (612955, 24),
    (613089, 19), (613090, 19), (613326, 19), (613461, 16), (613585, 16), (613846, 15), (613926, 16), (614262, 16),
    (614398, 17), (614629, 15), (615304, 15), (616045, 18), (616503, 25), (616738, 16), (616900, 17), (616978, 15),
    (617430, 21), (617584, 15), (617662, 15), (617706, 25), (617781, 16), (617826, 15), (617878, 17), (617907, 21),
    (618391, 15), (618607, 18), (618957, 20), (620013, 16), (620014, 16), (620086, 17), (620148, 15), (620577, 15),
    (620589, 15), (620751, 16), (620877, 15), (621102, 19), (621201, 16), (621352, 15), (621702, 16), (622354, 30),
    (622489, 18), (622890, 16), (622891, 19), (623532, 15), (623818, 18), (623890, 15), (623910, 15), (624028, 15),
    (624117, 18), (624547, 16), (624861, 15), (626458, 15), (626574, 24), (627150, 16), (627627, 17), (627916, 18),
    (627987, 20), (628408, 16), (628959, 18), (629155, 18), (629163, 17), (629569, 15), (629976, 17), (630370, 15),
    (630586, 16), (630778, 19), (630829, 19), (631503, 15), (631638, 16), (632047, 15), (632125, 16), (632209, 16),
    (632658, 24), (633078, 15), (633268, 23), (633294, 15), (633424, 17), (633541, 19), (633699, 15), (633700, 15),
    (633744, 17), (634959, 18), (634987, 19), (635401, 23), (636130, 16), (636417, 20), (637266, 15), (637390, 15),
    (638374, 16), (638887, 21), (638928, 17), (639100, 18), (640623, 16), (640785, 15), (640911, 16), (640980, 15),
    (641035, 16), (641178, 24), (641730, 17), (642034, 15), (642150, 15), (642447, 15), (643501, 24), (644203, 16),
    (644602, 18), (644625, 16), (645201, 15), (645606, 17), (645745, 18), (646651, 16), (646705, 15), (646833, 17),
    (647365, 17), (648291, 16), (648399, 15), (649819, 17), (650632, 21), (650782, 15), (651007, 17), (651240, 21),
    (651439, 18), (651577, 16), (652341, 19), (652483, 15), (652548, 15), (652729, 15), (652972, 18), (653085, 16),
    (653458, 15), (653571, 15), (653764, 17), (653880, 16), (654007, 22), (655399, 15), (655411, 15), (655734, 15),
    (655812, 20), (655869, 15), (656029, 16), (656101, 16), (656112, 23), (656425, 20), (656730, 22), (657396, 18),
    (657552, 18), (657832, 16), (658152, 18), (658287, 15), (659020, 16), (659028, 16), (659109, 17), (659322, 17),
    (659452, 17), (659533, 19), (659668, 16), (659758, 16), (660019, 18), (660243, 20), (660244, 18), (660262, 18),
    (660594, 19), (660667, 16), (660711, 15), (661054, 18), (661396, 18), (661717, 16), (661726, 15), (661861, 16),
    (662674, 15), (662782, 16), (662854, 18), (662986, 15), (663048, 16), (663093, 17), (663391, 17), (663483, 16),
    (663484, 16), (663627, 19), (664048, 23), (664884, 15), (665442, 15), (665443, 18), (665535, 19), (665824, 17),
    (666073, 18), (667155, 15), (667156, 15), (667224, 16), (667359, 17), (667557, 15), (667872, 17), (667873, 22),
    (667974, 19), (668934, 15), (669736, 15), (669789, 17), (669963, 15), (670195, 17), (670287, 18), (670323, 19),
    (671095, 15), (671413, 22), (671575, 17), (671689, 18), (671850, 15), (672510, 20), (673141, 15), (673282, 19),
    (673447, 15), (674977, 15), (675067, 17), (675094, 16), (675417, 15), (675498, 16), (675949, 15), (676633, 18),
    (676875, 18), (677010, 15), (677073, 17), (677682, 23), (678136, 18), (678159, 17), (679135, 17), (680008, 15),
    (680250, 18), (680724, 19), (681328, 15), (681516, 17), (681813, 15), (682302, 15), (682588, 16), (682708, 16),
    (682731, 16), (682867, 18), (683353, 15), (683488, 16), (683515, 17), (683587, 15), (683596, 20), (683640, 15),
    (684045, 15), (684498, 16), (684856, 16), (684967, 20), (685534, 16), (685890, 17), (686376, 18), (686604, 16),
    (686641, 15), (687285, 15), (687457, 15), (687640, 16), (688186, 21), (688204, 18), (688693, 18), (688828, 15),
    (689337, 17), (689401, 15), (689535, 16), (689646, 15), (690070, 15), (690471, 16), (690573, 15), (690646, 19),
    (690924, 15), (691096, 20), (691258, 16), (691533, 17), (691686, 17), (691779, 17), (691821, 18), (692058, 16),
    (692193, 16), (693319, 16), (694008, 15), (694036, 16), (694117, 15), (694252, 15), (695181, 22), (695749, 16),
    (695791, 16), (696199, 15), (696207, 18), (696559, 17), (696631, 15), (697311, 15), (697504, 19), (697978, 15),
    (698149, 17), (698410, 15), (698502, 18), (698754, 16), (699354, 18), (699880, 15), (699934, 16), (700272, 17),
    (700362, 16), (700363, 16), (701011, 15), (701487, 19), (701622, 19), (701670, 15), (701913, 18), (702307, 15),
    (702310, 18), (702550, 21), (703036, 22), (703278, 15), (703984, 16), (704497, 15), (704655, 17), (704944, 19),
    (705006, 15), (705217, 17), (705510, 16), (705712, 19), (705882, 30), (706414, 15), (707373, 15), (707377, 15),
    (707644, 15), (707887, 15), (708025, 15), (708057, 15), (708165, 18), (708453, 16), (708454, 16), (708588, 15),
    (708589, 16), (708868, 16), (708975, 16), (709110, 24), (709426, 16), (709527, 16), (710212, 16), (710256, 15),
    (711597, 16), (711940, 16), (712026, 19), (712431, 15), (713155, 15), (713280, 22), (713286, 15), (713403, 18),
    (713476, 16), (714208, 17), (714321, 25), (714343, 20), (714918, 17), (715150, 20), (715243, 17), (715986, 21),
    (716076, 20), (716077, 15), (716241, 21), (716376, 16), (716377, 16), (716536, 17), (717202, 17), (717337, 16),
    (718158, 15), (718264, 23), (718717, 15), (718807, 17), (719068, 17), (719130, 16), (719293, 20), (719446, 16),
    (719563, 19), (719643, 15), (720558, 16), (720769, 18), (720775, 15), (720904, 17), (720910, 15), (721317, 17),
    (721803, 17), (722533, 17), (722638, 15), (722676, 18), (723178, 15), (723334, 15), (723897, 15), (724627, 16),
    (724689, 18), (724824, 17), (724825, 17), (725916, 19), (726204, 16), (726205, 17), (726664, 25), (726780, 17),
    (728265, 19), (728275, 16), (728334, 17), (728866, 16), (729094, 15), (729274, 19), (729723, 21), (730053, 15),
    (730054, 15), (730144, 16), (731053, 16), (731631, 16), (731686, 15), (732159, 15), (732889, 18), (733032, 15),
    (733384, 18), (733692, 15), (734292, 17), (734409, 20), (734466, 17), (734545, 19), (734601, 21), (734698, 16),
    (734832, 16), (734833, 16), (734872, 19), (734926, 16), (735399, 21), (735571, 17), (735669, 15), (735670, 15),
    (735760, 15), (735804, 20), (737343, 15), (738840, 15), (739057, 20), (739453, 21), (739963, 16), (740830, 16),
    (740853, 17), (741036, 17), (741433, 17), (741586, 15), (741757, 15), (741829, 15), (742080, 16), (742320, 16),
    (742321, 15), (742402, 15), (742537, 15), (743445, 17), (743898, 16), (744831, 16), (745032, 16), (745555, 15),
    (745599, 19), (745653, 20), (745779, 17), (745956, 20), (746091, 16), (746605, 17), (746689, 18), (747057, 20),
    (747235, 15), (747550, 15), (748017, 18), (748341, 15), (748450, 23), (748476, 15), (748804, 18), (748957, 16),
    (749244, 15), (749686, 15), (749737, 15), (750007, 19), (750756, 15), (750828, 18), (750933, 18), (751068, 16),
    (751387, 18), (752521, 16), (752760, 21), (752769, 20), (753301, 15), (753304, 16), (753375, 24), (753814, 15),
    (754069, 15), (754092, 16), (754228, 16), (754230, 17), (755029, 19), (755202, 17), (755562, 15), (755608, 15),
    (755676, 17), (756256, 18), (756360, 15), (756631, 18), (756702, 16), (757020, 24), (757027, 15), (757282, 15),
    (757737, 15), (757803, 19), (758154, 17), (758196, 17), (758268, 19), (758721, 19), (758901, 16), (758902, 16),
    (759009, 17), (759646, 15), (760672, 17), (761809, 18), (762085, 16), (763546, 17), (764424, 15), (764749, 16),
    (765108, 16), (765165, 21), (765336, 15), (766273, 20), (766300, 18), (766389, 15), (766423, 15), (766693, 19),
    (767232, 17), (767631, 17), (767641, 15), (768069, 17), (768559, 15), (768576, 16), (768927, 17), (769261, 15),
    (769305, 15), (769690, 15), (769825, 15), (770188, 18), (770260, 15), (771310, 16), (771322, 18), (771669, 16),
    (771897, 16), (772204, 15), (772329, 24), (772335, 19), (772848, 15), (773398, 15), (773482, 20), (773832, 21),
    (774261, 15), (774307, 16), (774442, 15), (774828, 17), (774885, 15), (774990, 16), (775047, 17), (775126, 15),
    (775425, 16), (775426, 21), (775585, 16), (775866, 20), (776251, 18), (776314, 16), (776386, 19), (776965, 21),
    (777126, 17), (777142, 19), (777313, 18), (777351, 16), (777477, 17), (777612, 15), (778206, 16), (778761, 15),
    (778819, 20), (778959, 15), (779013, 21), (779094, 16), (779494, 15), (780366, 16), (780852, 18), (781354, 15),
    (781446, 17), (781455, 19), (781762, 15), (781932, 16), (782227, 18), (782325, 17), (782913, 15), (783193, 22),
    (783264, 15), (783310, 15), (783387, 17), (783633, 15), (784197, 19), (784398, 19), (785872, 15), (786376, 16),
    (787032, 15), (787033, 15), (787186, 17), (787486, 21), (787756, 15), (787887, 15), (788143, 17), (788158, 18),
    (788259, 18), (788385, 20), (788481, 16), (789589, 15), (789871, 15), (790101, 15), (790299, 20), (790434, 16),
    (790572, 15), (790680, 17), (790803, 19), (791239, 17), (791545, 16), (791776, 16), (792451, 19), (792532, 17),
    (792544, 18), (792666, 16), (792865, 20), (793053, 20), (793594, 17), (793596, 17), (793810, 23), (793917, 16),
    (794125, 17), (794164, 17), (794395, 18), (794403, 15), (794620, 16), (794673, 16), (794808, 17), (794809, 15),
    (794820, 33), (795025, 16), (795108, 16), (795177, 15), (795780, 17), (796698, 16), (797160, 18), (797161, 18),
    (797229, 15), (797233, 15), (797295, 15), (797296, 16), (797562, 15), (798024, 15), (798178, 15), (798318, 15),
    (798337, 18), (798364, 18), (798499, 19), (798849, 15), (799177, 16), (799290, 18), (799902, 18), (800400, 17),
    (800536, 15), (800679, 18), (800874, 17), (801057, 18), (801175, 16), (801264, 17), (801279, 16), (801685, 18),
    (801982, 17), (802596, 15), (803065, 29), (803856, 15), (804585, 15), (804783, 27), (804828, 15), (805330, 15),
    (805653, 15), (806716, 15), (807015, 15), (807525, 16), (807526, 17), (807852, 18), (807925, 17), (808228, 15),
    (808246, 20), (808455, 16), (808650, 17), (808785, 15), (808786, 15), (809191, 18), (809194, 17), (809356, 19),
    (809470, 16), (810436, 17), (810549, 19), (810661, 18), (811335, 15), (811344, 16), (812073, 25), (812214, 19),
    (812548, 18), (812863, 18), (813276, 16), (813277, 16), (813429, 16), (813627, 19), (813684, 16), (814179, 20),
    (814413, 15), (814414, 17), (814536, 16), (814537, 16), (815305, 15), (815583, 16), (815680, 15), (815998, 15),
    (816034, 16), (816247, 19), (816381, 17), (816600, 15), (817932, 20), (817950, 16), (817951, 15), (818001, 18),
    (818131, 25), (818325, 17), (818695, 19), (819181, 22), (819190, 19), (819562, 16), (819720, 15), (819913, 19),
    (820917, 15), (821052, 16), (821350, 17), (821376, 15), (821377, 15), (821826, 16), (822024, 15), (822748, 15),
    (823042, 16), (823852, 17), (825066, 26), (825546, 19), (826329, 17), (826474, 20), (827508, 21), (827608, 15),
    (827779, 17), (827851, 21), (827911, 16), (828154, 16), (828739, 19), (829062, 15), (830254, 15), (830367, 15),
    (830371, 22), (830746, 16), (830946, 28), (831142, 16), (831654, 16), (832036, 15), (832546, 18), (832707, 17),
    (833113, 16), (833251, 16), (833283, 15), (833287, 16), (833440, 17), (833934, 17), (834084, 16), (834699, 15),
    (834787, 16), (835029, 16), (835092, 16), (835204, 17), (835363, 17), (837102, 16), (837166, 15), (837255, 16),
    (837307, 15), (837390, 19), (837391, 17), (838201, 16), (838350, 16), (838873, 15), (838911, 17), (839092, 17),
    (839821, 15), (840133, 22), (840495, 20), (840630, 19), (840631, 18), (840780, 15), (840909, 17), (841195, 17),
    (841455, 17), (841591, 16), (841653, 16), (842575, 15), (843004, 16), (843139, 17), (843220, 16), (843447, 15),
    (844105, 17), (844149, 17), (844195, 15), (844245, 25), (844429, 16), (844506, 18), (844705, 16), (844921, 18),
    (845020, 15), (845104, 18), (845923, 15), (846234, 15), (846363, 18), (846369, 17), (846381, 22), (846490, 15),
    (846883, 23), (846964, 15), (847335, 16), (847470, 15), (847821, 18), (849621, 19), (850122, 22), (850257, 17),
    (850288, 20), (850386, 15), (850401, 15), (850594, 15), (850852, 15), (851130, 16), (851581, 15), (851989, 16),
    (852102, 16), (852795, 15), (852816, 16), (852859, 15), (853768, 16), (854022, 16), (854220, 15), (855121, 17),
    (855283, 16), (855441, 17), (856209, 15), (856278, 15), (856344, 17), (856849, 15), (856938, 16), (856990, 18),
    (857074, 18), (857884, 15), (858033, 17), (858243, 17), (858475, 15), (858691, 22), (859504, 21), (859612, 15),
    (859771, 16), (859774, 15), (859855, 18), (860106, 16), (860178, 17), (860283, 16), (860314, 15), (860413, 22),
    (860500, 15), (861390, 15), (861996, 18), (862114, 19), (862687, 17), (862822, 15), (862839, 15), (862905, 22),
    (863037, 15), (864841, 16), (865333, 17), (865351, 16), (865359, 23), (865489, 16), (865764, 15), (865840, 19),
    (866088, 15), (866173, 18), (866289, 15), (866682, 16), (866901, 15), (867055, 15), (867213, 16), (867280, 20),
    (867925, 16), (868168, 15), (869205, 18), (869215, 15), (869274, 19), (869340, 16), (870033, 16), (870384, 16),
    (870663, 15), (870750, 15), (871263, 23), (871264, 18), (871678, 19), (872722, 15), (872938, 16), (873300, 15),
    (873354, 20), (873462, 20), (873463, 15), (874395, 16), (874486, 17), (874665, 22), (874666, 22), (874767, 15),
    (874800, 15), (874989, 19), (875296, 16), (875835, 26), (876271, 15), (876457, 19), (877810, 18), (878239, 16),
    (878817, 16), (879097, 16), (879454, 15), (880146, 16), (880221, 16), (880318, 16), (880470, 20), (880642, 18),
    (881131, 17), (881608, 19), (881644, 15), (881991, 17), (882090, 15), (882859, 18), (882901, 17), (883029, 19),
    (883263, 15), (883542, 17), (883611, 16), (883669, 15), (884583, 17), (884838, 15), (885523, 17), (885601, 15),
    (885658, 16), (886122, 16), (886231, 18), (886257, 15), (886302, 17), (886557, 15), (886827, 26), (887359, 15),
    (887467, 16), (887476, 18), (887851, 16), (888517, 21), (889281, 17), (889408, 15), (890149, 23), (890202, 23),
    (890302, 18), (891361, 15), (892008, 17), (892162, 17), (892182, 16), (892297, 17), (892540, 15), (892792, 15),
    (893145, 16), (893388, 16), (893389, 16), (893683, 18), (893748, 17), (893836, 16), (893953, 16), (893964, 26),
    (894195, 18), (894196, 17), (894334, 16), (894730, 22), (895305, 15), (895575, 17), (895576, 15), (895627, 15),
    (895644, 15), (895710, 21), (895711, 18), (895729, 20), (896023, 18), (896140, 18), (896151, 16), (896439, 20),
    (896440, 16), (896502, 15), (896752, 21), (896764, 15), (896790, 15), (897111, 17), (897192, 21), (897264, 18),
    (897916, 15), (897922, 15), (898897, 15), (898966, 22), (899679, 18), (899680, 16), (900030, 15), (900108, 19),
    (900504, 21), (900814, 15), (901080, 15), (901368, 15), (901485, 21), (901638, 17), (901659, 15), (901777, 15),
    (902340, 16), (903001, 17), (903244, 16), (904069, 17), (904278, 16), (904725, 16), (905347, 15), (905422, 18),
    (905430, 17), (905431, 17), (905584, 16), (906268, 25), (906519, 15), (907065, 16), (907119, 16), (908101, 18),
    (908581, 18), (909099, 16), (909450, 15), (910488, 15), (911173, 15), (911179, 19), (911533, 16), (911613, 17),
    (911844, 15), (911845, 22), (912073, 18), (912609, 16), (912712, 15), (912718, 16), (912951, 15), (912952, 15),
    (912988, 17), (913269, 16), (913519, 16), (913879, 16), (914248, 15), (915310, 17), (915732, 15), (916122, 19),
    (916123, 15), (916141, 15), (916435, 19), (916600, 15), (917110, 17), (917712, 19), (918135, 17), (918136, 17),
    (918733, 19), (918823, 17), (918904, 15), (918927, 18), (919135, 16), (919362, 15), (919363, 17), (919549, 15),
    (920385, 17), (920439, 19), (921007, 15), (921468, 18), (922683, 18), (923481, 15), (923494, 16), (924204, 20),
    (924382, 15), (924870, 17), (925024, 15), (925113, 17), (925831, 15), (925924, 22), (926104, 15), (926202, 18),
    (926344, 15), (926667, 19), (926833, 17), (927139, 15), (927154, 15), (927370, 15), (927729, 22), (927784, 15),
    (928080, 18), (928254, 15), (928264, 17), (928291, 17), (928534, 15), (928584, 20), (928945, 17), (928989, 15),
    (929719, 20), (929862, 15), (929989, 16), (930171, 15), (930522, 15), (931656, 15), (931662, 16), (931771, 17),
    (931782, 19), (932358, 15), (932403, 17), (932806, 15), (932890, 15), (932913, 16), (932914, 15), (933394, 15),
    (933853, 17), (934015, 16), (934038, 18), (934167, 15), (934173, 20), (934174, 20), (934582, 16), (934950, 15),
    (935301, 16), (935506, 22), (935679, 15), (935868, 16), (936156, 17), (936157, 15), (936229, 18), (937395, 16),
    (937530, 22), (937819, 17), (937938, 20), (938548, 19), (938919, 15), (939060, 15), (939150, 16), (939189, 15),
    (939288, 17), (939691, 16), (939870, 16), (940446, 18), (940693, 16), (941040, 18), (942483, 17), (943420, 18),
    (943644, 19), (943840, 15), (944361, 15), (944380, 23), (944418, 19), (944650, 16), (944784, 15), (944820, 16),
    (944877, 15), (945307, 15), (945706, 16), (945876, 15), (946441, 16), (946452, 19), (946516, 16), (946684, 15),
    (947728, 18), (948136, 15), (948217, 15), (948352, 15), (948469, 16), (948537, 15), (948628, 17), (948703, 18),
    (949251, 15), (950131, 18), (950979, 19), (951303, 17), (951408, 16), (951454, 15), (951511, 17), (951960, 17),
    (951975, 15), (952272, 18), (952437, 15), (952438, 19), (952510, 15), (952516, 17), (952732, 17), (953002, 16),
    (953086, 16), (953190, 15), (953245, 19), (953397, 15), (953398, 19), (953532, 16), (953533, 15), (953850, 30),
    (954112, 16), (954273, 17), (954541, 16), (954633, 16), (954676, 17), (954697, 15), (954984, 15), (955189, 18),
    (955233, 16), (955732, 15), (955840, 19), (955912, 15), (956151, 17), (956286, 15), (956962, 16), (957187, 18),
    (957513, 19), (957946, 17), (957999, 16), (958342, 17), (958636, 15), (959670, 18), (960417, 16), (960457, 15),
    (960688, 16), (960780, 15), (960822, 16), (960834, 16), (960885, 17), (960942, 18), (961020, 17), (962050, 15),
    (962203, 17), (962469, 15), (963103, 15), (963130, 18), (964044, 17), (964074, 17), (964110, 17), (964633, 16),
    (965034, 16), (965317, 16), (965406, 21), (966367, 15), (966486, 19), (966658, 15), (966820, 15), (966843, 15),
    (967095, 17), (967248, 16), (967689, 17), (967827, 16), (969691, 17), (970228, 17), (970312, 15), (970582, 19),
    (970957, 16), (971221, 15), (971311, 16), (971542, 15), (971724, 15), (971767, 17), (972120, 15), (972199, 16),
    (972927, 16), (972928, 16), (973251, 17), (973404, 20), (973711, 16), (974224, 15), (974359, 15), (975045, 18),
    (975325, 18), (975511, 17), (975843, 17), (975969, 16), (976648, 16), (976870, 17), (977377, 16), (977475, 15),
    (977512, 17), (977547, 20), (978184, 18), (978814, 15), (978885, 24), (979641, 19), (979743, 17), (979776, 15),
    (980101, 15), (980625, 16), (981001, 21), (981886, 17), (981930, 15), (981975, 15), (982281, 15), (982287, 16),
    (982702, 18), (982800, 18), (982998, 18), (983253, 15), (983587, 18), (983919, 17), (984213, 15), (984243, 15),
    (984430, 16), (984514, 18), (984582, 17), (984780, 15), (984973, 15), (985116, 15), (985243, 16), (985377, 16),
    (985602, 15), (986931, 15), (988131, 16), (988618, 16), (988842, 16), (988911, 15), (988956, 20), (988965, 22),
    (989118, 15), (989253, 17), (989281, 15), (990010, 15), (990288, 15), (991278, 15), (991326, 19), (991855, 16),
    (992749, 19), (992865, 17), (994279, 16), (994599, 22), (994917, 15), (995205, 19), (995206, 18), (995278, 18),
    (995517, 17), (995607, 15), (995608, 15), (996709, 19), (996732, 17), (996867, 17), (996868, 19), (997795, 15),
    (998005, 22), (998064, 20), (998238, 16), (998373, 19), (998659, 17), (998896, 17), (999171, 22), (999895, 18),
    (1000053, 18), (1000192, 15), (1000251, 16), (1000386, 24), (1000632, 29), (1000755, 15), (1001127, 15), (1001280, 17),
    (1002169, 15), (1002342, 15), (1002618, 21), (1003132, 16), (1003270, 16), (1003467, 15), (1003476, 20), (1003621, 15),
    (1004197, 15), (1004220, 15), (1004355, 15), (1004356, 15), (1004572, 15), (1006635, 15), (1006750, 16), (1007248, 15),
    (1007401, 19), (1007491, 17), (1007518, 19), (1007893, 17), (1008058, 15), (1008093, 15), (1008648, 15), (1009183, 19),
    (1009588, 16), (1009854, 15), (1010028, 15), (1010434, 17), (1011081, 16), (1011231, 16), (1011232, 18), (1012135, 15),
    (1012864, 19), (1013314, 16), (1013322, 19), (1013403, 17), (1013616, 18), (1013646, 15), (1014781, 28), (1014877, 15),
    (1014888, 16), (1014889, 16), (1015005, 16), (1015291, 16), (1016011, 15), (1016155, 18), (1016239, 21), (1016262, 16),
    (1017148, 16), (1017342, 26), (1017685, 15), (1017958, 16), (1018126, 16), (1018719, 16), (1019142, 18), (1019772, 16),
    (1019829, 17), (1019872, 15), (1019883, 15), (1020118, 25), (1020151, 16), (1020393, 16), (1020628, 22), (1021252, 17),
    (1021392, 17), (1021851, 15), (1021852, 16), (1022251, 15), (1022268, 19), (1022797, 15), (1023111, 18), (1023381, 19),
    (1023510, 16), (1023579, 16), (1024255, 17), (1024482, 15), (1024519, 17), (1026432, 22), (1026630, 16), (1026768, 16),
    (1026999, 18), (1027404, 16), (1027776, 23), (1028134, 15), (1028728, 18), (1029537, 15), (1029654, 16), (1029711, 15),
    (1029963, 16), (1030006, 15), (1030077, 15), (1030078, 15), (1030081, 15), (1030243, 15), (1030599, 15), (1030644, 16),
    (1030869, 15), (1030927, 16), (1031004, 17), (1031124, 18), (1031950, 16), (1032588, 16), (1032589, 17), (1032760, 15),
    (1034221, 16), (1034688, 15), (1034892, 17), (1035031, 15), (1035922, 16), (1036107, 15), (1036596, 15), (1036651, 17),
    (1036759, 15), (1036921, 15), (1037368, 21), (1037461, 15), (1037565, 17), (1037566, 19), (1037782, 19), (1038421, 18),
    (1038792, 17), (1039143, 16), (1039150, 15), (1039566, 15), (1039674, 16), (1040050, 15), (1040052, 16), (1040076, 17),
    (1040323, 15), (1041201, 15), (1041259, 15), (1041850, 16), (1041988, 15), (1042636, 17), (1042753, 15), (1042795, 17),
    (1043292, 17), (1043479, 21), (1043635, 15), (1043695, 22), (1043713, 15), (1044048, 15), (1044172, 15), (1044292, 17),
    (1044426, 15), (1045072, 17), (1045822, 18), (1046178, 15), (1046313, 15), (1046362, 17), (1047288, 15), (1047531, 17),
    (1047667, 15), (1047766, 16), (1047891, 15), (1048546, 16), (1048825, 17), (1050447, 15), (1050732, 17), (1050921, 15),
    (1050933, 18), (1051147, 20), (1051947, 19), (1051948, 17), (1051983, 15), (1052577, 18), (1052875, 15), (1052913, 15),
    (1052982, 17), (1053012, 15), (1053048, 17), (1053418, 15), (1053604, 19), (1054197, 17), (1054521, 16), (1054566, 17),
    (1054657, 15), (1056036, 15), (1056430, 16), (1056685, 16), (1057386, 18), (1057564, 15), (1057945, 18), (1058832, 15),
    (1058833, 15), (1058872, 16), (1059237, 21), (1059435, 15), (1059436, 15), (1059600, 18), (1059681, 15), (1059804, 25),
    (1060353, 15), (1061667, 17), (1062181, 19), (1062193, 16), (1062351, 15), (1062477, 15), (1062805, 15), (1062975, 16),
    (1063314, 17), (1063512, 16), (1063704, 15), (1064110, 15), (1064550, 18), (1064614, 16), (1064623, 16), (1066162, 15),
    (1066320, 21), (1066563, 15), (1066725, 15), (1066899, 16), (1067223, 15), (1067365, 16), (1067580, 20), (1068093, 19),
    (1068229, 19), (1068643, 19), (1069309, 16), (1069401, 16), (1069506, 21), (1069939, 15), (1069965, 20), (1070182, 22),
    (1070235, 19), (1070983, 15), (1071111, 15), (1071343, 17), (1071462, 17), (1071877, 17), (1072387, 15), (1072723, 15),
    (1073011, 15), (1073101, 16), (1073170, 18), (1073298, 16), (1073668, 16), (1073899, 25), (1074006, 18), (1074204, 16),
    (1074258, 16), (1074339, 18), (1074340, 18), (1074640, 22), (1075611, 17), (1076044, 15), (1076097, 16), (1076098, 16),
    (1076197, 17), (1076241, 15), (1076248, 16), (1076599, 19), (1076619, 15), (1077177, 15), (1077472, 18), (1077570, 15),
    (1077849, 20), (1077961, 15), (1078056, 15), (1078438, 20), (1078474, 15), (1078806, 19), (1078921, 15), (1079040, 15),
    (1079731, 18), (1080336, 17), (1080499, 17), (1081215, 23), (1081425, 15), (1081621, 15), (1081846, 16), (1081876, 15),
    (1082172, 21), (1082431, 16), (1082494, 15), (1082559, 15), (1082566, 16), (1082577, 17), (1082685, 15), (1083403, 17),
    (1083726, 15), (1084189, 25), (1084834, 21), (1085346, 20), (1085787, 16), (1085845, 16), (1085917, 18), (1085925, 17),
    (1085977, 22), (1087371, 19), (1089370, 16), (1090054, 16), (1090270, 15), (1090422, 19), (1090783, 16), (1091943, 15),
    (1092541, 15), (1092981, 18), (1093270, 15), (1093494, 15), (1093563, 18), (1094535, 15), (1094790, 15), (1095147, 17),
    (1095475, 15), (1095970, 16), (1096119, 17), (1096123, 15), (1096420, 16), (1096510, 18), (1096609, 15), (1096615, 21),
    (1097451, 24), (1098192, 15), (1098489, 15), (1098877, 18), (1099035, 16), (1099233, 19), (1099326, 16), (1099372, 17),
    (1099830, 18), (1099831, 15), (1099893, 15), (1100073, 23), (1100575, 26), (1100583, 19), (1100898, 17), (1100983, 18),
    (1102260, 16), (1102261, 15), (1102284, 15), (1102368, 15), (1102635, 15), (1102843, 16), (1102978, 16), (1102989, 22),
    (1103098, 15), (1103170, 20), (1103214, 15), (1103349, 15), (1104031, 26), (1104286, 15), (1104517, 17), (1105660, 15),
    (1105686, 15), (1105731, 17), (1106091, 15), (1106092, 17), (1106337, 16), (1107318, 16), (1107793, 15), (1108363, 21),
    (1108522, 16), (1108674, 15), (1108821, 15), (1108918, 15), (1108929, 21), (1109496, 20), (1109505, 16), (1109542, 16),
    (1109748, 17), (1109782, 17), (1109902, 17), (1110037, 15), (1110196, 17), (1110261, 17), (1111000, 15), (1111078, 22),
    (1111576, 17), (1111924, 15), (1112061, 22), (1112536, 17), (1112653, 20), (1112826, 16), (1113940, 17), (1114354, 19),
    (1114426, 15), (1114839, 15), (1115158, 15), (1115256, 15), (1115734, 18), (1116162, 21), (1116207, 22), (1116297, 18),
    (1116666, 26), (1117071, 15), (1117269, 17), (1117804, 20), (1118649, 20), (1119378, 16), (1120311, 22), (1120440, 16),
    (1120720, 18), (1121242, 17), (1121796, 19), (1121932, 15), (1122561, 25), (1123023, 15), (1123221, 21), (1123831, 15),
    (1123969, 16), (1123984, 22), (1125684, 16), (1125850, 15), (1125948, 19), (1126191, 18), (1126398, 15), (1126542, 16),
    (1127034, 15), (1127155, 17), (1127277, 19), (1127692, 17), (1127791, 15), (1127952, 15), (1128421, 16), (1129014, 17),
    (1129179, 15), (1129231, 15), (1129419, 16), (1129663, 17), (1129720, 16), (1129782, 17), (1130160, 15), (1130233, 17),
    (1130274, 15), (1130337, 16), (1130391, 17), (1130392, 20), (1130511, 16), (1131688, 16), (1131744, 17), (1132335, 15),
    (1132789, 16), (1132959, 16), (1133059, 16), (1133460, 17), (1133595, 18), (1135093, 16), (1135174, 17), (1135378, 17),
    (1135489, 19), (1136025, 17), (1136100, 15), (1136226, 18), (1136836, 16), (1137523, 17), (1137870, 18), (1138032, 18),
    (1138167, 15), (1138465, 15), (1138726, 17), (1139215, 15), (1139385, 15), (1139490, 15), (1140250, 15), (1140670, 18),
    (1140925, 16), (1141083, 15), (1141479, 17), (1141614, 15), (1142128, 15), (1142344, 15), (1143261, 16), (1143396, 15),
    (1143805, 16), (1143967, 21), (1143990, 28), (1144081, 18), (1144593, 18), (1144767, 17), (1144866, 15), (1145287, 21),
    (1145295, 17), (1145367, 15), (1146727, 18), (1147944, 17), (1148179, 15), (1148419, 21), (1149012, 18), (1149114, 16),
    (1149319, 28), (1149471, 16), (1149843, 15), (1151523, 18), (1151856, 15), (1153795, 16), (1153839, 18), (1153930, 15),
    (1154173, 15), (1154379, 15), (1154524, 15), (1154622, 17), (1155172, 15), (1155259, 23), (1155331, 16), (1155739, 15),
    (1155988, 15), (1156581, 15), (1157538, 15), (1157899, 20), (1158150, 15), (1158768, 15), (1158879, 15), (1158880, 19),
    (1158898, 15), (1159230, 15), (1159357, 15), (1159849, 16), (1160082, 15), (1160083, 15), (1160596, 16), (1161066, 17),
    (1161085, 22), (1161309, 15), (1161360, 17), (1161417, 19), (1162146, 16), (1162147, 16), (1162458, 15), (1163566, 17),
    (1164099, 16), (1164241, 15), (1164306, 23), (1164982, 15), (1165185, 15), (1165278, 17), (1165629, 15), (1165638, 19),
    (1165711, 20), (1165995, 16), (1166367, 16), (1166410, 16), (1166428, 17), (1166508, 22), (1166509, 15), (1166647, 15),
    (1166842, 15), (1167412, 16), (1167435, 16), (1167858, 17), (1167870, 17), (1167921, 16), (1167978, 18), (1168141, 17),
    (1168183, 15), (1168372, 20), (1169031, 16), (1169109, 18), (1169310, 15), (1169590, 17), (1169622, 15), (1169815, 15),
    (1169877, 16), (1170012, 17), (1170328, 15), (1170369, 20), (1170541, 15), (1170625, 15), (1171291, 15), (1171839, 17),
    (1172476, 15), (1172755, 15), (1173055, 17), (1173171, 16), (1173591, 25), (1173726, 16), (1174342, 15), (1174528, 17),
    (1174942, 15), (1175385, 19), (1175662, 18), (1176043, 17), (1176120, 18), (1177186, 15), (1177201, 15), (1177335, 17),
    (1178146, 17), (1179307, 15), (1179732, 20), (1180614, 15), (1181016, 17), (1181260, 15), (1181802, 18), (1182073, 15),
    (1182223, 16), (1182546, 17), (1183168, 21), (1183854, 15), (1184170, 18), (1184526, 15), (1185205, 15), (1185321, 20),
    (1185394, 18), (1185448, 30), (1185591, 17), (1186204, 16), (1186840, 23), (1186852, 16), (1187470, 15), (1187542, 15),
    (1187577, 15), (1187635, 15), (1188171, 16), (1188702, 15), (1188831, 16), (1189282, 15), (1189579, 15), (1189593, 19),
    (1189728, 18), (1190461, 15), (1190694, 19), (1191396, 15), (1191703, 18), (1192024, 18), (1192837, 15), (1192950, 20),
    (1193158, 20), (1193167, 16), (1193205, 15), (1193302, 16), (1194295, 16), (1194798, 16), (1194832, 16), (1195030, 34),
    (1195149, 19), (1195642, 15), (1195749, 15), (1196883, 19), (1197022, 16), (1197030, 15), (1197217, 15), (1197265, 15),
    (1197514, 17), (1197648, 22), (1197829, 23), (1199056, 15), (1199314, 18), (1200240, 18), (1200675, 16), (1200676, 16),
    (1200783, 16), (1201099, 15), (1201177, 20), (1201636, 15), (1201666, 17), (1201728, 19), (1202536, 16), (1203580, 15),
    (1203816, 16), (1203826, 15), (1203951, 16), (1204078, 18), (1204582, 18), (1204888, 20), (1205119, 16), (1205281, 17),
    (1205794, 21), (1206009, 19), (1206084, 18), (1206535, 15), (1206939, 16), (1207089, 16), (1207090, 16), (1207218, 16),
    (1207225, 16), (1207228, 17), (1207264, 16), (1207390, 16), (1207417, 17), (1207746, 17), (1207854, 15), (1208016, 16),
    (1208074, 17), (1208451, 15), (1208475, 16), (1208764, 15), (1209097, 18), (1209123, 16), (1209447, 16), (1209493, 17),
    (1209577, 16), (1210576, 15), (1210977, 19), (1211835, 20), (1211842, 16), (1212537, 17), (1213069, 17), (1213708, 16),
    (1213978, 15), (1214577, 17), (1214622, 19), (1214713, 20), (1214794, 16), (1214929, 16), (1215351, 18), (1215549, 15),
    (1216297, 18), (1216408, 16), (1216713, 15), (1216821, 19), (1218406, 16), (1218681, 16), (1218726, 20), (1218997, 18),
    (1219194, 15), (1219627, 17), (1219900, 15), (1219942, 17), (1220058, 15), (1220059, 20), (1220439, 18), (1220583, 16),
    (1220842, 16), (1220860, 16), (1220941, 17), (1221087, 15), (1221319, 18), (1221411, 15), (1221511, 16), (1221573, 15),
    (1221912, 15), (1222078, 15), (1222087, 19), (1222537, 16), (1222699, 15), (1223568, 16), (1223829, 15), (1224327, 17),
    (1224957, 17), (1225038, 19), (1225234, 16), (1225449, 23), (1225558, 16), (1225693, 16), (1227232, 15), (1227403, 16),
    (1227640, 20), (1228072, 16), (1228671, 15), (1228864, 21), (1229061, 17), (1229283, 15), (1229341, 17), (1229377, 19),
    (1229419, 23), (1229724, 19), (1230060, 18), (1230588, 17), (1230888, 17), (1231321, 21), (1231344, 19), (1231375, 15),
    (1231470, 16), (1231803, 15), (1231804, 15), (1233183, 15), (1233751, 15), (1234305, 16), (1234390, 16), (1234477, 18),
    (1234515, 15), (1234533, 16), (1234693, 18), (1235425, 16), (1236019, 19), (1236235, 18), (1236388, 15), (1236658, 16),
    (1236828, 15), (1237153, 15), (1237836, 17), (1237855, 16), (1237905, 17), (1238692, 16), (1238877, 20), (1239085, 17),
    (1239132, 21), (1239328, 19), (1239606, 29), (1239895, 17), (1239958, 15), (1240029, 27), (1240122, 18), (1240195, 15),
    (1240266, 15), (1241121, 16), (1241122, 16), (1241194, 16), (1241497, 16), (1241730, 15), (1242405, 18), (1243710, 18),
    (1243782, 18), (1244496, 16), (1244497, 17), (1244844, 15), (1245649, 16), (1245790, 16), (1246302, 17), (1246548, 18),
    (1246699, 16), (1246915, 15), (1247517, 16), (1247518, 16), (1247886, 16), (1247977, 15), (1248643, 20), (1248744, 18),
    (1248778, 20), (1249626, 16), (1249705, 15), (1250158, 17), (1250248, 18), (1250433, 15), (1250478, 29), (1250509, 15),
    (1250734, 17), (1250796, 16), (1250887, 17), (1250976, 15), (1251004, 15), (1251057, 16), (1251396, 15), (1251531, 17),
    (1252210, 15), (1252345, 16), (1252458, 17), (1253245, 19), (1253583, 15), (1253974, 20), (1254079, 18), (1254117, 16),
    (1254252, 18), (1254402, 17), (1254538, 16), (1254619, 17), (1255203, 16), (1255305, 18), (1255585, 15), (1255618, 15),
    (1255662, 18), (1255932, 21), (1256067, 17), (1256068, 21), (1256130, 15), (1256187, 15), (1256265, 15), (1256266, 15),
    (1257492, 17), (1257519, 18), (1257646, 19), (1257843, 20), (1258375, 15), (1259019, 16), (1259181, 15), (1259319, 23),
    (1259578, 19), (1259716, 19), (1261164, 16), (1261180, 15), (1262088, 17), (1262493, 17), (1262494, 17), (1262934, 15),
    (1263385, 15), (1264330, 16), (1264518, 15), (1265257, 15), (1265332, 17), (1265986, 22), (1266042, 17), (1266139, 15),
    (1266274, 17), (1266309, 17), (1266787, 17), (1267012, 15), (1267201, 16), (1267417, 15), (1267524, 15), (1267525, 15),
    (1268464, 17), (1268626, 15), (1269553, 16), (1270498, 15), (1270570, 17), (1270894, 15), (1271376, 17), (1271818, 16),
    (1272006, 17), (1272271, 15), (1272303, 15), (1272477, 17), (1272874, 15), (1272928, 17), (1273078, 17), (1273198, 19),
    (1273270, 17), (1273761, 17), (1273762, 19), (1274535, 22), (1274886, 15), (1275021, 17), (1275762, 16), (1276030, 15),
    (1276165, 15), (1276272, 17), (1276689, 17), (1276996, 17), (1277094, 16), (1277328, 18), (1277397, 16), (1277532, 15),
    (1277722, 15), (1277775, 16), (1278045, 18), (1278046, 16), (1278130, 15), (1278991, 18), (1279164, 16), (1279431, 18),
    (1279458, 21), (1279759, 21), (1279918, 15), (1280245, 15), (1280361, 17), (1280398, 15), (1280460, 16), (1280620, 18),
    (1280961, 15), (1281136, 15), (1281178, 20), (1282311, 20), (1282404, 15), (1282509, 15), (1282941, 15), (1282963, 19),
    (1283053, 16), (1283484, 20), (1284201, 15), (1284210, 15), (1284363, 18), (1284745, 15), (1284940, 15), (1285255, 16),
    (1285510, 17), (1285533, 18), (1285668, 16), (1285669, 16), (1286523, 18), (1286689, 18), (1286895, 17), (1287049, 16),
    (1288008, 16), (1288072, 19), (1288179, 15), (1288723, 22), (1288900, 18), (1289178, 23), (1289208, 20), (1290342, 16),
    (1290370, 16), (1290424, 17), (1291087, 16), (1291501, 23), (1291954, 15), (1292113, 15), (1292232, 16), (1292305, 17),
    (1292797, 22), (1292800, 17), (1293213, 16), (1293483, 17), (1293582, 17), (1294474, 17), (1294740, 17), (1294987, 20),
    (1295298, 15), (1295796, 16), (1296190, 18), (1296202, 18), (1296525, 22), (1297587, 16), (1298712, 16), (1299072, 25),
    (1299078, 17), (1299079, 17), (1299082, 16), (1299171, 15), (1299510, 15), (1299645, 16), (1299916, 15), (1300017, 17),
    (1300303, 17), (1300321, 15), (1300702, 22), (1301116, 17), (1301131, 17), (1301629, 15), (1301701, 16), (1301952, 19),
    (1301995, 18), (1303095, 15), (1303645, 16), (1303770, 18), (1303776, 17), (1303966, 17), (1304181, 26), (1304424, 15),
    (1304428, 19), (1304704, 17), (1304839, 21), (1304923, 17), (1305099, 16), (1305525, 16), (1305597, 16), (1305748, 22),
    (1306254, 15), (1306867, 17), (1307371, 15), (1307403, 15), (1307658, 15), (1307755, 15), (1308144, 17), (1308406, 17),
    (1308675, 15), (1308792, 17), (1308861, 15), (1308891, 22), (1308918, 21), (1308927, 17), (1309278, 18), (1309647, 16),
    (1309699, 21), (1309936, 15), (1310053, 17), (1310260, 20), (1310400, 20), (1310454, 16), (1310535, 18), (1310593, 16),
    (1311259, 15), (1312213, 17), (1312321, 16), (1312587, 15), (1312887, 23), (1312896, 16), (1313983, 15), (1314705, 15),
    (1315017, 15), (1315128, 18), (1315236, 17), (1315612, 15), (1315638, 15), (1315746, 15), (1316289, 16), (1316532, 15),
    (1317096, 19), (1317097, 19), (1317313, 19), (1317817, 15), (1318356, 16), (1318368, 16), (1318404, 15), (1318626, 32),
    (1318627, 16), (1318765, 15), (1318927, 16), (1319197, 16), (1319584, 15), (1319734, 15), (1319826, 17), (1320462, 17),
    (1320544, 16), (1320780, 15), (1321312, 16), (1321389, 17), (1321677, 19), (1321875, 15), (1322244, 16), (1322778, 16),
    (1323973, 15), (1323985, 15), (1324306, 15), (1325037, 20), (1325251, 18), (1325566, 15), (1325605, 15), (1325836, 16),
    (1325844, 16), (1326114, 23), (1326249, 16), (1326331, 16), (1326466, 16), (1326549, 16), (1326990, 16), (1328736, 15),
    (1329165, 15), (1329382, 15), (1329465, 15), (1329943, 21), (1330453, 17), (1330618, 20), (1330986, 17), (1331320, 17),
    (1331343, 15), (1331478, 16), (1331923, 20), (1332120, 16), (1332613, 19), (1332705, 19), (1333126, 15), (1334685, 16),
    (1334919, 17), (1336045, 20), (1336581, 20), (1336771, 16), (1337751, 19), (1338537, 15), (1338564, 18), (1338831, 16),
    (1338880, 16), (1338967, 15), (1339294, 18), (1339410, 16), (1339669, 16), (1339671, 22), (1339672, 15), (1340112, 15),
    (1340463, 17), (1340497, 15), (1340560, 16), (1340632, 16), (1341634, 16), (1341877, 15), (1341882, 15), (1342287, 15),
    (1343136, 16), (1343794, 18), (1343989, 15), (1344559, 17), (1344999, 15), (1345017, 17), (1345519, 15), (1345854, 15),
    (1345977, 15), (1346014, 15), (1346178, 21), (1346256, 16), (1346457, 19), (1346746, 17), (1346878, 18), (1347439, 16),
    (1347475, 15), (1347688, 15), (1347772, 15), (1347822, 15), (1347925, 18), (1348758, 15), (1349373, 16), (1349391, 16),
    (1349392, 21), (1349442, 15), (1349572, 16), (1349811, 15), (1350318, 16), (1350631, 15), (1350873, 15), (1351035, 15),
    (1351489, 19), (1352493, 19), (1352667, 15), (1354077, 17), (1354078, 16), (1354189, 16), (1354482, 15), (1354483, 15),
    (1354545, 17), (1354914, 16), (1354926, 16), (1355049, 18), (1355293, 15), (1355574, 19), (1356061, 15), (1356636, 16),
    (1356912, 15), (1356913, 16), (1356987, 16), (1357596, 18), (1358121, 16), (1359049, 17), (1359220, 15), (1359292, 15),
    (1359352, 15), (1359784, 16), (1360243, 15), (1360315, 17), (1360678, 17), (1361407, 16), (1361565, 15), (1361695, 17),
    (1361808, 16), (1361812, 15), (1361970, 17), (1361971, 17), (1362468, 19), (1362583, 15), (1362610, 17), (1362738, 15),
    (1363972, 16), (1363987, 15), (1364554, 18), (1364728, 16), (1364854, 17), (1365184, 17), (1365429, 15), (1365849, 18),
    (1365978, 15), (1366228, 19), (1366533, 15), (1366645, 21), (1367122, 15), (1367455, 17), (1367940, 15), (1368696, 16),
    (1368748, 16), (1369074, 17), (1369791, 17), (1369885, 15), (1370314, 16), (1370533, 15), (1371493, 15), (1371936, 21),
    (1372296, 16), (1372350, 16), (1372873, 16), (1373032, 15), (1373301, 20), (1373472, 15), (1373754, 17), (1374016, 20),
    (1374169, 19), (1374661, 16), (1374888, 15), (1375338, 17), (1375455, 17), (1375546, 19), (1375590, 17), (1375812, 24),
    (1376146, 16), (1376203, 15), (1376319, 16), (1376460, 15), (1376461, 18), (1376545, 15), (1377364, 19), (1377387, 17),
    (1377739, 16), (1377873, 17), (1377930, 18), (1377931, 17), (1378246, 21), (1378324, 15), (1378405, 17), (1379467, 16),
    (1379710, 20), (1380361, 17), (1380493, 15), (1380789, 23), (1380963, 15), (1380973, 17), (1381098, 15), (1381729, 19),
    (1382035, 17), (1382070, 23), (1382266, 15), (1382616, 15), (1382880, 16), (1382941, 16), (1383034, 16), (1383430, 15),
    (1383948, 17), (1384365, 15), (1384465, 18), (1384654, 20), (1385067, 16), (1385209, 15), (1385418, 15), (1385911, 17),
    (1386562, 16), (1386594, 18), (1386640, 17), (1386724, 15), (1387719, 19), (1387785, 21), (1388052, 15), (1388214, 20),
    (1388290, 16), (1388388, 15), (1388431, 17), (1388854, 16), (1388989, 15), (1389312, 20), (1389339, 16), (1391169, 21),
    (1391319, 21), (1391547, 17), (1391941, 16), (1392157, 15), (1392228, 16), (1392472, 16), (1392498, 15), (1392696, 16),
    (1393399, 22), (1393555, 15), (1394095, 17), (1394280, 16), (1394964, 16), (1395624, 15), (1395828, 15), (1395886, 16),
    (1396282, 15), (1396774, 20), (1396930, 18), (1397506, 20), (1397529, 16), (1397614, 20), (1397925, 15), (1398234, 15),
    (1398654, 18), (1398783, 25), (1399140, 15), (1399275, 17), (1399609, 18), (1400121, 17), (1400176, 16), (1400274, 18),
    (1400781, 21), (1400976, 17), (1401582, 15), (1402381, 20), (1402704, 15), (1402705, 15), (1404117, 15), (1404163, 19),
    (1404379, 17), (1404795, 17), (1404903, 17), (1404904, 17), (1405026, 16), (1405101, 16), (1405227, 16), (1405306, 18),
    (1405927, 15), (1406245, 18), (1406488, 18), (1406524, 16), (1407306, 15), (1407622, 16), (1407898, 19), (1408035, 16),
    (1408422, 23), (1408815, 22), (1410075, 15), (1411452, 16), (1411911, 15), (1412002, 16), (1412083, 15), (1412572, 19),
    (1413238, 19), (1413243, 17), (1413894, 18), (1414300, 15), (1414470, 22), (1414647, 15), (1415812, 20), (1416964, 15),
    (1417041, 15), (1417042, 16), (1417099, 15), (1417413, 23), (1418269, 25), (1418341, 15), (1418877, 19), (1418917, 17),
    (1419292, 16), (1419978, 17), (1420849, 19), (1420929, 17), (1421193, 20), (1421236, 17), (1421517, 18), (1422144, 15),
    (1422279, 17), (1422522, 21), (1422909, 16), (1423623, 20), (1423773, 15), (1423777, 15), (1423981, 19), (1424233, 16),
    (1424529, 16), (1424829, 16), (1424908, 21), (1425124, 15), (1425189, 16), (1425394, 16), (1425501, 19), (1425637, 17),
    (1425694, 20), (1425756, 15), (1425891, 15), (1426746, 15), (1426933, 15), (1427016, 19), (1427017, 19), (1427068, 20),
    (1427152, 17), (1427170, 16), (1427580, 18), (1427581, 18), (1427881, 16), (1427899, 16), (1428204, 22), (1428205, 21),
    (1428705, 15), (1429146, 18), (1429357, 16), (1429579, 17), (1429582, 20), (1430407, 15), (1430535, 19), (1430734, 17),
    (1430913, 19), (1431121, 16), (1431264, 15), (1431469, 15), (1431945, 16), (1432255, 17), (1432849, 15), (1433065, 15),
    (1433494, 19), (1434460, 20), (1434630, 18), (1434666, 15), (1434685, 15), (1434990, 16), (1434996, 15), (1435594, 15),
    (1435611, 15), (1436328, 20), (1436413, 18), (1436788, 17), (1436863, 15), (1436979, 15), (1436980, 19), (1437960, 15),
    (1438506, 15), (1438641, 17), (1439235, 17), (1439542, 19), (1440540, 15), (1440919, 15), (1441342, 18), (1442479, 15),
    (1442614, 21), (1442620, 15), (1442880, 17), (1443189, 16), (1443285, 18), (1443286, 16), (1443420, 15), (1444050, 17),
    (1444159, 15), (1444257, 16), (1444591, 16), (1444710, 18), (1444716, 15), (1444960, 17), (1445320, 16), (1445611, 15),
    (1445689, 17), (1446237, 15), (1446429, 17), (1446616, 20), (1446751, 20), (1447275, 23), (1447563, 19), (1447564, 16),
    (1447788, 16), (1447857, 21), (1447876, 15), (1448041, 21), (1448829, 15), (1449040, 22), (1449084, 17), (1449175, 17),
    (1449262, 15), (1449450, 17), (1449624, 20), (1450075, 16), (1450264, 18), (1450345, 16), (1450576, 17), (1450773, 15),
    (1450803, 15), (1450804, 15), (1451152, 15), (1451826, 16), (1452448, 17), (1452783, 21), (1452855, 16), (1453177, 15),
    (1453312, 15), (1453329, 16), (1453527, 18), (1453836, 17), (1454241, 16), (1454475, 20), (1455327, 20), (1455328, 21),
    (1455331, 26), (1456254, 15), (1456465, 22), (1456662, 15), (1456663, 15), (1457283, 20), (1457545, 19), (1457607, 17),
    (1457785, 25), (1458415, 17), (1458580, 18), (1458730, 18), (1458811, 17), (1459165, 16), (1459225, 20), (1459551, 15),
    (1459695, 15), (1459705, 16), (1459732, 15), (1459830, 16), (1460200, 24), (1460430, 16), (1461160, 15), (1461430, 20),
    (1461963, 15), (1462168, 15), (1463097, 15), (1463103, 15), (1463115, 15), (1463844, 18), (1464247, 16), (1464264, 17),
    (1464268, 15), (1464354, 17), (1464355, 20), (1464555, 17), (1464885, 15), (1464948, 15), (1465156, 15), (1465479, 18),
    (1465614, 15), (1466023, 17), (1466031, 15), (1466391, 15), (1466784, 18), (1467597, 18), (1468971, 15), (1469260, 17),
    (1469550, 18), (1470636, 15), (1471365, 16), (1471621, 21), (1472134, 16), (1472854, 17), (1473349, 17), (1473924, 17),
    (1474101, 19), (1474552, 17), (1474561, 17), (1475073, 18), (1475821, 15), (1476148, 27), (1476261, 15), (1476589, 15),
    (1476748, 24), (1476964, 18), (1477164, 17), (1477791, 15), (1477893, 16), (1477957, 18), (1477966, 15), (1479007, 15),
    (1479099, 16), (1479142, 15), (1479415, 15), (1479577, 16), (1479658, 18), (1479883, 15), (1480144, 15), (1480257, 18),
    (1480681, 15), (1480836, 15), (1480917, 15), (1481436, 22), (1481851, 20), (1481958, 17), (1482097, 15), (1482420, 17),
    (1482790, 15), (1482895, 16), (1482952, 16), (1482979, 15), (1483527, 16), (1483878, 15), (1483879, 15), (1483947, 20),
    (1483957, 17), (1484076, 15), (1484838, 16), (1484973, 19), (1485553, 16), (1485706, 19), (1485822, 15), (1485939, 19),
    (1485982, 15), (1486066, 18), (1486134, 17), (1486138, 16), (1486201, 16), (1486513, 15), (1487242, 15), (1487253, 17),
    (1487254, 15), (1487269, 15), (1487353, 21), (1487397, 15), (1487727, 18), (1487754, 15), (1488403, 15), (1488541, 21),
    (1488628, 15), (1489305, 15), (1489387, 22), (1489440, 16), (1490043, 15), (1490077, 17), (1490394, 19), (1490598, 16),
    (1490887, 16), (1490913, 28), (1491304, 15), (1491858, 19), (1492263, 18), (1492510, 18), (1492830, 15), (1492893, 19),
    (1493491, 16), (1493968, 15), (1494244, 17), (1495215, 18), (1495485, 15), (1495620, 15), (1496074, 15), (1496647, 16),
    (1496758, 15), (1496847, 20), (1496973, 18), (1497069, 19), (1497532, 15), (1497555, 15), (1498099, 16), (1498261, 17),
    (1499061, 15), (1499130, 16), (1499260, 16), (1501132, 15), (1501254, 15), (1501753, 19), (1502023, 15), (1502184, 16),
    (1502238, 16), (1502398, 16), (1502505, 16), (1502635, 20), (1502752, 15), (1502983, 21), (1503165, 15), (1503441, 17),
    (1503442, 17), (1503478, 16), (1503640, 16), (1503696, 24), (1504342, 16), (1504692, 21), (1505152, 16), (1505478, 19),
    (1505665, 16), (1506486, 23), (1507423, 17), (1507600, 15), (1508311, 21), (1508626, 16), (1508673, 17), (1508818, 15),
    (1508988, 17), (1509043, 16), (1509123, 15), (1509151, 15), (1509760, 15), (1509867, 15), (1510596, 15), (1511542, 17),
    (1512442, 19), (1513236, 15), (1513327, 16), (1513524, 15), (1513722, 15), (1514439, 19), (1514694, 15), (1515871, 15),
    (1515978, 15), (1516027, 15), (1516105, 15), (1516113, 16), (1516321, 18), (1516414, 16), (1516564, 16), (1516756, 15),
    (1516819, 15), (1517259, 20), (1517610, 15), (1517629, 15), (1517644, 16), (1518393, 17), (1518600, 19), (1518781, 15),
    (1518813, 17), (1518951, 17), (1519003, 15), (1519137, 16), (1519435, 17), (1519479, 16), (1520694, 16), (1521012, 16),
    (1521864, 16), (1522017, 17), (1522767, 16), (1524190, 15), (1524663, 16), (1525072, 15), (1525720, 17), (1525810, 16),
    (1525905, 18), (1526133, 16), (1526358, 15), (1526538, 17), (1526646, 25), (1526647, 19), (1526715, 15), (1526719, 15),
    (1527049, 16), (1528320, 17), (1528356, 19), (1529038, 15), (1529446, 15), (1529964, 15), (1530360, 17), (1530936, 19),
    (1531225, 16), (1531336, 16), (1531341, 20), (1531828, 19), (1532973, 20), (1533208, 15), (1533610, 16), (1534026, 25),
    (1534573, 19), (1534711, 23), (1534917, 16), (1535268, 15), (1536013, 16), (1536502, 20), (1536564, 19), (1536931, 16),
    (1536975, 17), (1537174, 16), (1537650, 22), (1538076, 15), (1538148, 15), (1538191, 15), (1538218, 15), (1538689, 16),
    (1538820, 15), (1538842, 16), (1538959, 15), (1539118, 17), (1539193, 15), (1539306, 16), (1539534, 15), (1539757, 16),
    (1540894, 17), (1541029, 15), (1541469, 15), (1541547, 15), (1541875, 19), (1542001, 15), (1542160, 16), (1542331, 16),
    (1542465, 24), (1543131, 18), (1543576, 16), (1543617, 15), (1543887, 20), (1544022, 15), (1544305, 15), (1544602, 21),
    (1544844, 18), (1544988, 15), (1545057, 16), (1545403, 18), (1545843, 21), (1546060, 16), (1546221, 17), (1546222, 15),
    (1546318, 17), (1546330, 15), (1546402, 17), (1546732, 16), (1547680, 15), (1547703, 17), (1548505, 16), (1548640, 16),
    (1548783, 18), (1548828, 16), (1549083, 20), (1549092, 15), (1549368, 18), (1549399, 15), (1549497, 15), (1550241, 20),
    (1550448, 17), (1550901, 18), (1551177, 15), (1551178, 18), (1551213, 17), (1551313, 16), (1552035, 16), (1552485, 16),
    (1552602, 16), (1552693, 15), (1552737, 15), (1552782, 15), (1553292, 19), (1553293, 16), (1553466, 15), (1553692, 18),
    (1553709, 16), (1554238, 17), (1554669, 19), (1554670, 16), (1554886, 19), (1555524, 21), (1555696, 15), (1555896, 19),
    (1555923, 15), (1555960, 16), (1556022, 16), (1556857, 20), (1557148, 18), (1557310, 18), (1557424, 15), (1557585, 19),
    (1557936, 17), (1558209, 16), (1558237, 25), (1558710, 16), (1559575, 20), (1559718, 24), (1559763, 23), (1560181, 17),
    (1560378, 15), (1560690, 20), (1560802, 15), (1561233, 26), (1561519, 16), (1561522, 19), (1561801, 16), (1562251, 18),
    (1562457, 15), (1562745, 15), (1563391, 15), (1563417, 16), (1563894, 16), (1564932, 19), (1565199, 17), (1565680, 17),
    (1566001, 15), (1566621, 19), (1566814, 16), (1567251, 15), (1567363, 16), (1567548, 17), (1568037, 15), (1568172, 20),
    (1568316, 15), (1568694, 19), (1568809, 15), (1569007, 19), (1569082, 15), (1569304, 15), (1569331, 18), (1569780, 15),
    (1569862, 16), (1570233, 17), (1570953, 17), (1571493, 16), (1571718, 19), (1572642, 16), (1572700, 16), (1573020, 15),
    (1573033, 17), (1573192, 16), (1573291, 15), (1573375, 17), (1573429, 16), (1573947, 21), (1574077, 15), (1574194, 16),
    (1574236, 15), (1575154, 20), (1575489, 15), (1575613, 17), (1575705, 15), (1575733, 15), (1575930, 15), (1576206, 17),
    (1577107, 24), (1577263, 30), (1577556, 21), (1577892, 16), (1578000, 15), (1579108, 18), (1579207, 17), (1579258, 15),
    (1579338, 17), (1579771, 17), (1581264, 16), (1581816, 17), (1581888, 15), (1582050, 16), (1582248, 15), (1582429, 21),
    (1582588, 15), (1583046, 16), (1583220, 20), (1583239, 18), (1583253, 15), (1583424, 17), (1583554, 18), (1583706, 16),
    (1584129, 28), (1584316, 16), (1584634, 15), (1584769, 15), (1584840, 18), (1585045, 19), (1585089, 17), (1585569, 15),
    (1586007, 17), (1586746, 17), (1587357, 16), (1587369, 16), (1588285, 16), (1588935, 24), (1589013, 20), (1589014, 18),
    (1589149, 19), (1589386, 15), (1590274, 16), (1590313, 16), (1590741, 27), (1590877, 20), (1591176, 16), (1591245, 19),
    (1591905, 19), (1593108, 15), (1593792, 18), (1593900, 16), (1593919, 15), (1593966, 17), (1594246, 16), (1594323, 15),
    (1594324, 17), (1594327, 16), (1594755, 16), (1594890, 15), (1596064, 16), (1596946, 15), (1597738, 15), (1597761, 15),
    (1598166, 17), (1598655, 20), (1598806, 19), (1599021, 15), (1599211, 17), (1599291, 16), (1599426, 15), (1599669, 16),
    (1599670, 20), (1600084, 15), (1600770, 15), (1600920, 16), (1600924, 15), (1601004, 16), (1601380, 25), (1601623, 17),
    (1601721, 16), (1601722, 16), (1602049, 21), (1602055, 18), (1602336, 17), (1602648, 18), (1602783, 19), (1602784, 17),
    (1603354, 20), (1603920, 17), (1604080, 15), (1604163, 16), (1604164, 21), (1604739, 17), (1605270, 15), (1605505, 15),
    (1606548, 15), (1606645, 17), (1606729, 16), (1607403, 16), (1607538, 16), (1607539, 16), (1607638, 17), (1607689, 19),
    (1608546, 15), (1608616, 15), (1608618, 15), (1609402, 25), (1609599, 18), (1609632, 15), (1609668, 15), (1609879, 15),
    (1610073, 18), (1610776, 15), (1611607, 15), (1611786, 15), (1611831, 16), (1612642, 19), (1612656, 18), (1613062, 16),
    (1613872, 15), (1613935, 16), (1614000, 15), (1614069, 15), (1614855, 23), (1614972, 30), (1615009, 16), (1615107, 16),
    (1615458, 16), (1615630, 15), (1615707, 16), (1615879, 19), (1617358, 15), (1617894, 15), (1618038, 15), (1618767, 16),
    (1619119, 16), (1620144, 15), (1620811, 23), (1621134, 17), (1621711, 17), (1621857, 17), (1623078, 15), (1623079, 15),
    (1623982, 16), (1624320, 17), (1624486, 15), (1624710, 16), (1624711, 20), (1625880, 15), (1626322, 16), (1626328, 15),
    (1626412, 18), (1626588, 16), (1626723, 15), (1627408, 19), (1627411, 16), (1627515, 22), (1627861, 15), (1627920, 22),
    (1627950, 15), (1627951, 15), (1628050, 18), (1628272, 18), (1628892, 15), (1629027, 18), (1629633, 15), (1630813, 18),
    (1631271, 17), (1631334, 15), (1631469, 15), (1631691, 16), (1631826, 18), (1632016, 16), (1632024, 15), (1632475, 17),
    (1633243, 26), (1633401, 16), (1633701, 16), (1634076, 16), (1634185, 16), (1634211, 17), (1634511, 16), (1634611, 16),
    (1634790, 15), (1635141, 31), (1635727, 16), (1635958, 15), (1636312, 16), (1636317, 18), (1636842, 18), (1636941, 15),
    (1636977, 15), (1637127, 17), (1637374, 15), (1637532, 17), (1638030, 15), (1638300, 16), (1638504, 15), (1638802, 15),
    (1639036, 15), (1639234, 16), (1640244, 17), (1640764, 16), (1640937, 17), (1640983, 24), (1640991, 16), (1642032, 17),
    (1642437, 18), (1642438, 16), (1642519, 15), (1643472, 16), (1643977, 16), (1644003, 20), (1644636, 19), (1644637, 17),
    (1645795, 20), (1645983, 18), (1646280, 17), (1646599, 16), (1647175, 15), (1647733, 17), (1647783, 16), (1647820, 15),
    (1647858, 15), (1647955, 15), (1649245, 16), (1649362, 15), (1649628, 21), (1650159, 15), (1650225, 16), (1650843, 19),
    (1651248, 21), (1651699, 15), (1652220, 21), (1652683, 15), (1652967, 18), (1653237, 16), (1653366, 15), (1653373, 18),
    (1653538, 17), (1653736, 15), (1653804, 16), (1653868, 15), (1654464, 15), (1654662, 16), (1655113, 15), (1655410, 16),
    (1655560, 15), (1656562, 16), (1657030, 15), (1657291, 17), (1657597, 19), (1657704, 23), (1659232, 21), (1659819, 15),
    (1659862, 16), (1660674, 17), (1660725, 15), (1661025, 15), (1661094, 22), (1661104, 17), (1661601, 15), (1662877, 16),
    (1663129, 15), (1663212, 16), (1663213, 16), (1663281, 15), (1663660, 16), (1663776, 18), (1663821, 16), (1663941, 21),
    (1664230, 15), (1664389, 18), (1664496, 15), (1664500, 17), (1664739, 17), (1664748, 16), (1664829, 17), (1665036, 15),
    (1666534, 16), (1666588, 17), (1666615, 21), (1667089, 15), (1667181, 17), (1667667, 17), (1667745, 15), (1667962, 19),
    (1668034, 16), (1668277, 21), (1668451, 15), (1668928, 16), (1668964, 18), (1668999, 17), (1669122, 15), (1669906, 16),
    (1669932, 15), (1669977, 17), (1670167, 18), (1670583, 17), (1671057, 18), (1672362, 15), (1672366, 16), (1672524, 19),
    (1673056, 15), (1673569, 17), (1673785, 17), (1673893, 16), (1673904, 20), (1674679, 18), (1675246, 20), (1675324, 15),
    (1675408, 16), (1676034, 15), (1676169, 15), (1676307, 15), (1676407, 15), (1676974, 16), (1677036, 16), (1677072, 17),
    (1677511, 21), (1678168, 15), (1678186, 16), (1678788, 26), (1678927, 15), (1679502, 18), (1680312, 17), (1680466, 16),
    (1680543, 16), (1680544, 16), (1680555, 17), (1680912, 15), (1681489, 17), (1682433, 20), (1682625, 16), (1682964, 15),
    (1683030, 15), (1683031, 15), (1683297, 19), (1683633, 17), (1683759, 15), (1684053, 20), (1684234, 16), (1684557, 15),
    (1684584, 15), (1685025, 16), (1685614, 18), (1685965, 17), (1686063, 17), (1686414, 15), (1686609, 16), (1686613, 16),
    (1686999, 18), (1687180, 17), (1687473, 18), (1687743, 16), (1687960, 16), (1688229, 18), (1688364, 17), (1688800, 16),
    (1689591, 15), (1690209, 16), (1690320, 15), (1690321, 15), (1690339, 16), (1690869, 16), (1691524, 20), (1691841, 20),
    (1692451, 18), (1692507, 18), (1692526, 16), (1692750, 15), (1692975, 15), (1693170, 16), (1693368, 15), (1693468, 15),
    (1693560, 15), (1693587, 16), (1693588, 16), (1693830, 16), (1693839, 15), (1693899, 20), (1693903, 16), (1694385, 16),
    (1694520, 15), (1694521, 15), (1694776, 15), (1695519, 16), (1695682, 19), (1696150, 15), (1696306, 15), (1697152, 15),
    (1697205, 18), (1697499, 15), (1697544, 24), (1697706, 17), (1697808, 23), (1697851, 16), (1697949, 16), (1697950, 16),
    (1698088, 18), (1698159, 22), (1698853, 15), (1699012, 15), (1699293, 18), (1699362, 17), (1699582, 15), (1699624, 18),
    (1699795, 17), (1699813, 20), (1699866, 16), (1700148, 15), (1700149, 15), (1700271, 17), (1700272, 18), (1701031, 15),
    (1701318, 28), (1702066, 16), (1702732, 16), (1703505, 18), (1703667, 15), (1703793, 16), (1704060, 15), (1704195, 15),
    (1704196, 16), (1704430, 16), (1704496, 15), (1704916, 21), (1705320, 17), (1705503, 17), (1705648, 16), (1705783, 19),
    (1705969, 19), (1706787, 20), (1706826, 17), (1707033, 15), (1707085, 15), (1707103, 15), (1707507, 17), (1707561, 18),
    (1708083, 19), (1708488, 15), (1708642, 18), (1710003, 15), (1710120, 20), (1710228, 18), (1710247, 15), (1710748, 22),
    (1710801, 16), (1711281, 15), (1711524, 15), (1712055, 15), (1712190, 17), (1712350, 17), (1712808, 15), (1712943, 15),
    (1713649, 16), (1713889, 15), (1714122, 15), (1714459, 18), (1714474, 16), (1714609, 15), (1715223, 16), (1715854, 15),
    (1716835, 17), (1717236, 15), (1717389, 17), (1717645, 15), (1718041, 17), (1718616, 15), (1719018, 17), (1719076, 20),
    (1719102, 15), (1719307, 16), (1719723, 15), (1720714, 15), (1720723, 18), (1720827, 15), (1721020, 18), (1721098, 15),
    (1721487, 18), (1721991, 23), (1722270, 15), (1722334, 15), (1722415, 22), (1722621, 16), (1722640, 17), (1723188, 15),
    (1723207, 17), (1723465, 15), (1724085, 20), (1724391, 15), (1724646, 15), (1725258, 16), (1725664, 15), (1725868, 20),
    (1726471, 21), (1726608, 18), (1726930, 16), (1727083, 16), (1727190, 16), (1727307, 17), (1728010, 20), (1728345, 17),
    (1728463, 19), (1728658, 17), (1729089, 15), (1729270, 22), (1730038, 20), (1730241, 16), (1730497, 18), (1730656, 19),
    (1730856, 16), (1730964, 22), (1731699, 25), (1732104, 16), (1732117, 15), (1732540, 18), (1733043, 15), (1733107, 15),
    (1733572, 16), (1734571, 15), (1734732, 16), (1735021, 16), (1735267, 18), (1735384, 16), (1735519, 15), (1735587, 23),
    (1736136, 18), (1736560, 18), (1736587, 15), (1736722, 15), (1737174, 21), (1737235, 15), (1737450, 15), (1737859, 16),
    (1738125, 23), (1738530, 15), (1738531, 15), (1738665, 20), (1738666, 15), (1738669, 18), (1738705, 16), (1738858, 15),
    (1739361, 17), (1739917, 18), (1740205, 17), (1740538, 15), (1740934, 15), (1741041, 16), (1742682, 21), (1742890, 17),
    (1743276, 16), (1743283, 17), (1743480, 17), (1743978, 16), (1744210, 16), (1744510, 24), (1745112, 18), (1745149, 21),
    (1745184, 15), (1745319, 18), (1745419, 16), (1746018, 17), (1746063, 16), (1746153, 17), (1746154, 25), (1746229, 22),
    (1746478, 18), (1747125, 18), (1747380, 17), (1748100, 16), (1748154, 15), (1748416, 15), (1748422, 16), (1748557, 19),
    (1748574, 15), (1748664, 19), (1748772, 19), (1749523, 21), (1749847, 20), (1749918, 17), (1750438, 16), (1751086, 17),
    (1751341, 18), (1751383, 16), (1751394, 17), (1751421, 16), (1751499, 16), (1751500, 19), (1751710, 27), (1752301, 15),
    (1752382, 18), (1752417, 15), (1752760, 15), (1752790, 15), (1752879, 16), (1752948, 18), (1753014, 15), (1753519, 16),
    (1754766, 15), (1754901, 15), (1755009, 15), (1755075, 17), (1755147, 15), (1756201, 20), (1756254, 15), (1756398, 16),
    (1756479, 29), (1756675, 15), (1756918, 25), (1758306, 16), (1758631, 25), (1758844, 15), (1758963, 15), (1759044, 17),
    (1759089, 20), (1759441, 19), (1759509, 17), (1760130, 17), (1760193, 16), (1760305, 15), (1760502, 16), (1760617, 15),
    (1760724, 20), (1760782, 18), (1760818, 17), (1760853, 15), (1761031, 15), (1761276, 18), (1761501, 16), (1761781, 16),
    (1761987, 17), (1762029, 15), (1762075, 16), (1762236, 15), (1762365, 20), (1762966, 19), (1763545, 19), (1763893, 17),
    (1764516, 20), (1764832, 19), (1765189, 16), (1765605, 20), (1765831, 15), (1765881, 20), (1765956, 15), (1765974, 16),
    (1766134, 17), (1767420, 18), (1767460, 19), (1767676, 15), (1767726, 15), (1767829, 16), (1767888, 19), (1768023, 15),
    (1768636, 17), (1768764, 16), (1769346, 15), (1770133, 15), (1770259, 18), (1770318, 15), (1770907, 16), (1771113, 15),
    (1771239, 15), (1771399, 16), (1771474, 15), (1771563, 19), (1771636, 19), (1771857, 15), (1771992, 20), (1772562, 16),
    (1772563, 16), (1772635, 15), (1772697, 15), (1772938, 16), (1773846, 15), (1774093, 16), (1774252, 16), (1774272, 23),
    (1774822, 15), (1775016, 17), (1775884, 15), (1775938, 18), (1776358, 21), (1776681, 15), (1777096, 16), (1777225, 15),
    (1777231, 15), (1777743, 15), (1777989, 20), (1778032, 18), (1778094, 16), (1778125, 15), (1778140, 17), (1778356, 16),
    (1778646, 17), (1779123, 22), (1779124, 23), (1779259, 17), (1780069, 15), (1781040, 15), (1781379, 15), (1782652, 20),
    (1782792, 18), (1782972, 16), (1782999, 16), (1783657, 23), (1784550, 23), (1784685, 18), (1784686, 20), (1785843, 15),
    (1785979, 15), (1786158, 16), (1786216, 16), (1786437, 17), (1786779, 19), (1787026, 24), (1787059, 16), (1787103, 15),
    (1787373, 32), (1787508, 15), (1787512, 15), (1787628, 15), (1787952, 15), (1788075, 18), (1788736, 21), (1788978, 23),
    (1789546, 15), (1789804, 16), (1789816, 18), (1789905, 16), (1790460, 15), (1790760, 17), (1790796, 16), (1791019, 16),
    (1791147, 25), (1791166, 23), (1791216, 19), (1791319, 19), (1791883, 18), (1791976, 18), (1792119, 17), (1792314, 18),
    (1792621, 17), (1792800, 20), (1793026, 25), (1793172, 16), (1794316, 16), (1794568, 16), (1794826, 19), (1794834, 15),
    (1795134, 16), (1795413, 15), (1796698, 17), (1796773, 15), (1797291, 17), (1797750, 15), (1797754, 15), (1798228, 18),
    (1798281, 15), (1798686, 15), (1798687, 15), (1798723, 15), (1798858, 16), (1798966, 20), (1799905, 15), (1800067, 17),
    (1800723, 16), (1800994, 15), (1802011, 15), (1802325, 20), (1802845, 17), (1803259, 16), (1803447, 16), (1803559, 19),
    (1804369, 15), (1804519, 15), (1805284, 17), (1806120, 17), (1806780, 17), (1807149, 17), (1807203, 16), (1807471, 20),
    (1807606, 17), (1808283, 18), (1808481, 19), (1808616, 16), (1809163, 17), (1809216, 15), (1810117, 18), (1810390, 16),
    (1810470, 16), (1810605, 16), (1811200, 22), (1811358, 17), (1811359, 17), (1812061, 15), (1812288, 15), (1812402, 16),
    (1812577, 17), (1812889, 15), (1813780, 15), (1813815, 15), (1814088, 15), (1814382, 16), (1814404, 15), (1814494, 16),
    (1814521, 15), (1814724, 15), (1814925, 18), (1815403, 16), (1815597, 17), (1816183, 21), (1816257, 16), (1816381, 16),
    (1817109, 15), (1817262, 20), (1818084, 20), (1818130, 15), (1818406, 18), (1819138, 16), (1819908, 19), (1819909, 18),
    (1820325, 15), (1820341, 15), (1820550, 17), (1820685, 17), (1821150, 22), (1821811, 15), (1821865, 15), (1821891, 24),
    (1821892, 16), (1821964, 16), (1822942, 21), (1823395, 20), (1823746, 16), (1824238, 18), (1824241, 18), (1824283, 16),
    (1824691, 20), (1824750, 18), (1824880, 15), (1824967, 15), (1825023, 22), (1825059, 17), (1825254, 15), (1825426, 15),
    (1825605, 31), (1825857, 17), (1825915, 19), (1826181, 16), (1826509, 15), (1826740, 15), (1827237, 16), (1827372, 18),
    (1827643, 19), (1827966, 23), (1827990, 15), (1828218, 15), (1829182, 18), (1829575, 15), (1830096, 16), (1830114, 16),
    (1830153, 16), (1830385, 17), (1830519, 15), (1830520, 15), (1830555, 15), (1830612, 15), (1830685, 17), (1831149, 16),
    (1831357, 21), (1831744, 18), (1831746, 17), (1831762, 20), (1831809, 17), (1832176, 15), (1832187, 15), (1832557, 18),
    (1833436, 16), (1834087, 15), (1834363, 15), (1834536, 15), (1834851, 18), (1835407, 16), (1835869, 15), (1836145, 17),
    (1836714, 32), (1837038, 16), (1837143, 18), (1837602, 19), (1837710, 18), (1837872, 16), (1838467, 15), (1838737, 15),
    (1838748, 16), (1838812, 16), (1838844, 18), (1838862, 16), (1838979, 17), (1839099, 15), (1839132, 15), (1839133, 16),
    (1839267, 17), (1839268, 15), (1839585, 16), (1840332, 20), (1840368, 17), (1840719, 16), (1840924, 15), (1841140, 15),
    (1841377, 16), (1841467, 17), (1841494, 22), (1841643, 16), (1841691, 19), (1842021, 15), (1842034, 16), (1842376, 17),
    (1842700, 17), (1843356, 18), (1843599, 15), (1843654, 15), (1843734, 18), (1843735, 16), (1843762, 16), (1843878, 16),
    (1844256, 19), (1844613, 18), (1844644, 19), (1844706, 15), (1844814, 16), (1845405, 15), (1845424, 22), (1846557, 17),
    (1846677, 18), (1847001, 16), (1847053, 17), (1847938, 16), (1848078, 15), (1848538, 15), (1848865, 16), (1849809, 16),
    (1850206, 17), (1850769, 19), (1851051, 16), (1851141, 16), (1851175, 17), (1851859, 15), (1851903, 22), (1851985, 18),
    (1852102, 19), (1852830, 16), (1852983, 17), (1852984, 17), (1853119, 21), (1853424, 26), (1853454, 15), (1853614, 16),
    (1853955, 18), (1854291, 15), (1854427, 15), (1855935, 15), (1856074, 15), (1856649, 15), (1857502, 15), (1857702, 17),
    (1857772, 15), (1857810, 16), (1857936, 17), (1858420, 15), (1858431, 20), (1858662, 15), (1858663, 15), (1859139, 16),
    (1859580, 15), (1860043, 17), (1860094, 19), (1860115, 18), (1860618, 15), (1860823, 20), (1861131, 20), (1861200, 17),
    (1861246, 16), (1861384, 16), (1861578, 19), (1861894, 16), (1862172, 15), (1862427, 16), (1862761, 16), (1863282, 18),
    (1863364, 17), (1863417, 15), (1863418, 18), (1863756, 16), (1864054, 20), (1864057, 15), (1864549, 17), (1866126, 18),
    (1866603, 15), (1866738, 15), (1867467, 15), (1867486, 16), (1867530, 16), (1867656, 15), (1868022, 17), (1868535, 17),
    (1868670, 27), (1868733, 16), (1869192, 16), (1869322, 17), (1869492, 15), (1869897, 15), (1870249, 15), (1870321, 15),
    (1870707, 15), (1870734, 17), (1870735, 28), (1870807, 18), (1870851, 20), (1870986, 16), (1871112, 22), (1871113, 16),
    (1871668, 16), (1871938, 19), (1872001, 15), (1872076, 15), (1872238, 23), (1873075, 15), (1873245, 18), (1873453, 16),
    (1873543, 17), (1874583, 16), (1874700, 15), (1874955, 22), (1875235, 17), (1875745, 15), (1876000, 15), (1876404, 17),
    (1876446, 15), (1876458, 27), (1876960, 17), (1877061, 17), (1877455, 16), (1877619, 17), (1877898, 16), (1878319, 17),
    (1878465, 17), (1879213, 17), (1879366, 15), (1880334, 16), (1881252, 17), (1881577, 15), (1882179, 17), (1882602, 18),
    (1882603, 18), (1882614, 17), (1882930, 19), (1883799, 16), (1884180, 15), (1884394, 16), (1884906, 17), (1885519, 15),
    (1885788, 16), (1885986, 15), (1886121, 15), (1886490, 15), (1886680, 16), (1887015, 19), (1887150, 15), (1887394, 15),
    (1887502, 17), (1887948, 15), (1888077, 19), (1888353, 17), (1888354, 17), (1889211, 25), (1890858, 15), (1891134, 16),
    (1891225, 15), (1891606, 16), (1891621, 15), (1891684, 16), (1891756, 16), (1892119, 18), (1892848, 15), (1893412, 15),
    (1893628, 19), (1893828, 17), (1894051, 15), (1894179, 15), (1894536, 20), (1895413, 16), (1895589, 15), (1896133, 16),
    (1896141, 16), (1896249, 15), (1896295, 15), (1896322, 15), (1896625, 15), (1896966, 21), (1896967, 21), (1897419, 15),
    (1897861, 16), (1898245, 15), (1898563, 20), (1898896, 21), (1899381, 15), (1899562, 20), (1900048, 24), (1900273, 18),
    (1901083, 17), (1901326, 16), (1901793, 16), (1901997, 19), (1902703, 23), (1902811, 15), (1902934, 16), (1903513, 16),
    (1903737, 17), (1903861, 18), (1904314, 19), (1904877, 16), (1904913, 17), (1905492, 18), (1905507, 19), (1905610, 15),
    (1905886, 15), (1906128, 15), (1907076, 15), (1907077, 18), (1907127, 15), (1907311, 16), (1907644, 16), (1907803, 16),
    (1907901, 16), (1908111, 15), (1909116, 19), (1909180, 15), (1909251, 22), (1909314, 17), (1909371, 18), (1909687, 18),
    (1909992, 17), (1910217, 22), (1910908, 15), (1911151, 19), (1911802, 15), (1911934, 16), (1912167, 20), (1912365, 15),
    (1912404, 15), (1912414, 18), (1912503, 17), (1913139, 19), (1913283, 18), (1913311, 17), (1913340, 30), (1913511, 16),
    (1913707, 18), (1913734, 21), (1914382, 17), (1914463, 16), (1914475, 16), (1915006, 15), (1915389, 17), (1915741, 19),
    (1915806, 15), (1915906, 17), (1916095, 23), (1916379, 17), (1916442, 15), (1916739, 16), (1916751, 19), (1917352, 15),
    (1917480, 17), (1918081, 16), (1918323, 26), (1918324, 16), (1918495, 16), (1919565, 15), (1920037, 19), (1920279, 32),
    (1920295, 26), (1920430, 18), (1921125, 16), (1922259, 20), (1922617, 15), (1922737, 18), (1922760, 15), (1922896, 16),
    (1923295, 15), (1923544, 17), (1923598, 23), (1923616, 18), (1923669, 17), (1923913, 15), (1924272, 16), (1924840, 18),
    (1925536, 16), (1925569, 16), (1925652, 21), (1925704, 16), (1925787, 18), (1926012, 18), (1926381, 15), (1926705, 16),
    (1926936, 15), (1927327, 16), (1928722, 17), (1928857, 15), (1928947, 18), (1929214, 17), (1929370, 15), (1929783, 15),
    (1930026, 19), (1930162, 15), (1930807, 15), (1931562, 23), (1931617, 15), (1932186, 18), (1933023, 15), (1933401, 15),
    (1933545, 15), (1933822, 16), (1934037, 17), (1934560, 16), (1936182, 15), (1936191, 17), (1936434, 25), (1936467, 18),
    (1936668, 16), (1936747, 20), (1937259, 15), (1937277, 15), (1937514, 15), (1937649, 15), (1937682, 22), (1937683, 25),
    (1937686, 27), (1937718, 20), (1937929, 15), (1937965, 16), (1938439, 16), (1938717, 15), (1939063, 15), (1939476, 16),
    (1939512, 19), (1940058, 20), (1940256, 18), (1940391, 15), (1941516, 21), (1941942, 16), (1942420, 19), (1943028, 15),
    (1943103, 23), (1943229, 16), (1943443, 15), (1944490, 15), (1944526, 27), (1944679, 18), (1944684, 15), (1944873, 19),
    (1944972, 17), (1944973, 17), (1945335, 17), (1945470, 20), (1945783, 17), (1946088, 17), (1946199, 17), (1946551, 19),
    (1947253, 20), (1947928, 22), (1948212, 15), (1948386, 15), (1948482, 17), (1948854, 16), (1948897, 18), (1949049, 16),
    (1949247, 15), (1949455, 15), (1949709, 20), (1949710, 17), (1949782, 17), (1950241, 24), (1951399, 15), (1951626, 15),
    (1951897, 17), (1951969, 16), (1952163, 15), (1952677, 15), (1952949, 17), (1952958, 18), (1953184, 15), (1953432, 15),
    (1954243, 16), (1954947, 15), (1955044, 19), (1955190, 16), (1955218, 16), (1955298, 17), (1955700, 16), (1955970, 17),
    (1956105, 16), (1956349, 15), (1956474, 16), (1956718, 15), (1957135, 21), (1957332, 15), (1958374, 16), (1958526, 16),
    (1958905, 16), (1959033, 17), (1959066, 15), (1959159, 15), (1959340, 17), (1959634, 20), (1959645, 18), (1959741, 16),
    (1959984, 17), (1959993, 15), (1960074, 15), (1960075, 15), (1960375, 15), (1960842, 18), (1961020, 18), (1961023, 15),
    (1961976, 16), (1962171, 16), (1962175, 17), (1962354, 18), (1962910, 17), (1962912, 15), (1963363, 15), (1964209, 17),
    (1964290, 16), (1964506, 17), (1964718, 15), (1964853, 15), (1964935, 15), (1965222, 15), (1965901, 15), (1966107, 15),
    (1966233, 20), (1966431, 21), (1966693, 15), (1966950, 17), (1966951, 15), (1967035, 16), (1967581, 19), (1967854, 15),
    (1968301, 17), (1968420, 15), (1968421, 15), (1968895, 15), (1969123, 16), (1969149, 21), (1969150, 15), (1970083, 17),
    (1972281, 17), (1972360, 16), (1972783, 15), (1973721, 15), (1973920, 16), (1974415, 15), (1974855, 18), (1974861, 16),
    (1974955, 16), (1975594, 16), (1975699, 17), (1975834, 18), (1975870, 15), (1976032, 15), (1976034, 19), (1976112, 15),
    (1976157, 25), (1977052, 18), (1977678, 18), (1978057, 27), (1978716, 16), (1979023, 27), (1979229, 19), (1979298, 15),
    (1979472, 15), (1980174, 16), (1980270, 18), (1980481, 20), (1980616, 16), (1980703, 16), (1981210, 15), (1981516, 15),
    (1981615, 15), (1981854, 16), (1982349, 17), (1982593, 20), (1983123, 15), (1983186, 15), (1983474, 16), (1983609, 20),
    (1984350, 17), (1984618, 17), (1984753, 20), (1984770, 20), (1984860, 22), (1984968, 15), (1985277, 17), (1985565, 21),
    (1985566, 21), (1985916, 17), (1986318, 15), (1986376, 20), (1986769, 15), (1986772, 20), (1987617, 17), (1987752, 21),
    (1987995, 18), (1987996, 16), (1988046, 19), (1988104, 19), (1988713, 17), (1988805, 19), (1988806, 15), (1989048, 18),
    (1989084, 17), (1989715, 15), (1989856, 22), (1990171, 15), (1990606, 18), (1990785, 15), (1990857, 15), (1990899, 18),
    (1990992, 15), (1991097, 15), (1991395, 19), (1991416, 17), (1991421, 21), (1991466, 16), (1991641, 17), (1991826, 17),
    (1991827, 15), (1992324, 20), (1992594, 16), (1992744, 24), (1992789, 21), (1992951, 15), (1993609, 17), (1994121, 16),
    (1994259, 15), (1994556, 15), (1994653, 15), (1995111, 23), (1995705, 15), (1995709, 16), (1995931, 15), (1996276, 20),
    (1996285, 21), (1996389, 21), (1996597, 21), (1996897, 15), (1997659, 16), (1997697, 15), (1998388, 15), (1999857, 17),
    (2000574, 17), (2001430, 16), (2001838, 17), (2001942, 16), (2002032, 15), (2002152, 17), (2002170, 24), (2002573, 15),
    (2002752, 15), (2002806, 15), (2003062, 24), (2004295, 17), (2004790, 18), (2005993, 18), (2006002, 17), (2006046, 25),
    (2006302, 17), (2006418, 15), (2006452, 16), (2007243, 16), (2007300, 18), (2007531, 16), (2007532, 15), (2007589, 16),
    (2007759, 15), (2007903, 17), (2008030, 20), (2008405, 15), (2008588, 15), (2008758, 15), (2008893, 16), (2009323, 15),
    (2009407, 25), (2009566, 16), (2010448, 16), (2010540, 16), (2010583, 16), (2010856, 17), (2011324, 17), (2011339, 15),
    (2011351, 15), (2011419, 19), (2011510, 15), (2012122, 22), (2012364, 15), (2012877, 18), (2013292, 21), (2013538, 16),
    (2014185, 18), (2014231, 17), (2014420, 20), (2014471, 17), (2014966, 18), (2015154, 15), (2015155, 15), (2015392, 16),
    (2015454, 19), (2015884, 15), (2016072, 22), (2016127, 15), (2016381, 15), (2016732, 19), (2017147, 16), (2017263, 15),
    (2017342, 16), (2017449, 15), (2017507, 15), (2017515, 19), (2017642, 16), (2017866, 15), (2017954, 16), (2018070, 18),
    (2018071, 15), (2018208, 17), (2018683, 18), (2018694, 18), (2018695, 16), (2018710, 19), (2018722, 15), (2018988, 18),
    (2019195, 25), (2019330, 20), (2019982, 15), (2020503, 16), (2021175, 15), (2021791, 15), (2021853, 15), (2022328, 15),
    (2022354, 15), (2022552, 17), (2022745, 20), (2022942, 15), (2023339, 23), (2023767, 15), (2023824, 20), (2023902, 17),
    (2023951, 24), (2024148, 25), (2024950, 15), (2025156, 18), (2025409, 17), (2025480, 15), (2025684, 17), (2025685, 15),
    (2026818, 19), (2026944, 15), (2026956, 19), (2027062, 15), (2027349, 15), (2028088, 16), (2028090, 16), (2028973, 17),
    (2028996, 17), (2029131, 15), (2029249, 18), (2029725, 18), (2029816, 18), (2030637, 15), (2030701, 15), (2030832, 15),
    (2031030, 15), (2031330, 17), (2032695, 16), (2033623, 16), (2033914, 15), (2034076, 15), (2034103, 20), (2034432, 16),
    (2034702, 16), (2034747, 16), (2034883, 16), (2034919, 15), (2035783, 16), (2035810, 15), (2036286, 15), (2037241, 16),
    (2038207, 15), (2038366, 18), (2038377, 15), (2038725, 15), (2038864, 15), (2039041, 18), (2039665, 15), (2039931, 16),
    (2040067, 15), (2040114, 17), (2040357, 15), (2040394, 15), (2040484, 16), (2040565, 20), (2040592, 16), (2041066, 17),
    (2041201, 17), (2041308, 17), (2041696, 18), (2041723, 18), (2042011, 15), (2042316, 16), (2044326, 18), (2044503, 18),
    (2044965, 15), (2045092, 15), (2045584, 18), (2046639, 15), (2046801, 18), (2047095, 16), (2047269, 17), (2047468, 23),
    (2047546, 16), (2047554, 17), (2047762, 19), (2047998, 15), (2048005, 18), (2048124, 20), (2048125, 15), (2048193, 15),
    (2048197, 20), (2048259, 16), (2048260, 18), (2048275, 15), (2048700, 16), (2049051, 15), (2049070, 17), (2049085, 15),
    (2049301, 17), (2049499, 20), (2050041, 20), (2050222, 17), (2050444, 16), (2050690, 25), (2050876, 15), (2050920, 15),
    (2051499, 20), (2051500, 15), (2051847, 20), (2052163, 17), (2053170, 19), (2053458, 15), (2053551, 16), (2055357, 16),
    (2055709, 15), (2056104, 17), (2056410, 15), (2056513, 18), (2056629, 17), (2057251, 15), (2057481, 17), (2057574, 16),
    (2058030, 15), (2058211, 15), (2059591, 18), (2059750, 15), (2060479, 16), (2060677, 17), (2061120, 17), (2061406, 15),
    (2061541, 22), (2062665, 17), (2062666, 20), (2062935, 15), (2063074, 16), (2063268, 20), (2063269, 19), (2063502, 20),
    (2064162, 20), (2064522, 19), (2064649, 18), (2065224, 15), (2065818, 16), (2066184, 18), (2066349, 15), (2066484, 27),
    (2066503, 17), (2066709, 15), (2066751, 15), (2067079, 23), (2067943, 15), (2068372, 15), (2068615, 16), (2069091, 16),
    (2069589, 15), (2069659, 17), (2069724, 16), (2069905, 21), (2070153, 15), (2070261, 17), (2070373, 15), (2070396, 16),
    (2070558, 17), (2070559, 15), (2070634, 22), (2071198, 17), (2072065, 15), (2072335, 17), (2072587, 19), (2073045, 16),
    (2073205, 20), (2073280, 20), (2073442, 18), (2073469, 20), (2073601, 15), (2073772, 15), (2073906, 15), (2074114, 16),
    (2075058, 16), (2075328, 16), (2075463, 20), (2075781, 15), (2076043, 17), (2076429, 15), (2076528, 15), (2076564, 17),
    (2076844, 15), (2076915, 16), (2077482, 18), (2077501, 16), (2077662, 25), (2077843, 16), (2078685, 15), (2078893, 16),
    (2079037, 17), (2079552, 17), (2079946, 15), (2080081, 15), (2080533, 15), (2080567, 17), (2080803, 18), (2080809, 16),
    (2080902, 22), (2081008, 20), (2081682, 15), (2082024, 15), (2082342, 16), (2082618, 16), (2082619, 29), (2083168, 23),
    (2083275, 16), (2083383, 15), (2083926, 16), (2084043, 19), (2084224, 17), (2084331, 19), (2084458, 17), (2084907, 15),
    (2086111, 15), (2086327, 15), (2087850, 20), (2088271, 15), (2088298, 21), (2088589, 15), (2088751, 15), (2088865, 16),
    (2089314, 15), (2089512, 16), (2089678, 17), (2090415, 15), (2090487, 17), (2090658, 16), (2091622, 18), (2091744, 16),
    (2091819, 15), (2092131, 16), (2092243, 18), (2093242, 16), (2093481, 16), (2093526, 18), (2093692, 17), (2093751, 17),
    (2093886, 15), (2094210, 15), (2094627, 17), (2094858, 15), (2095471, 16), (2095642, 23), (2096238, 16), (2096307, 16),
    (2096802, 21), (2096967, 15), (2097103, 15), (2097121, 15), (2097442, 16), (2097570, 15), (2097913, 16), (2097927, 19),
    (2098255, 24), (2098720, 22), (2099533, 19), (2099641, 18), (2099757, 15), (2099800, 17), (2099803, 20), (2100207, 16),
    (2100343, 17), (2100357, 16), (2100442, 17), (2100523, 18), (2100664, 20), (2100745, 16), (2100772, 20), (2102032, 25),
    (2102448, 15), (2102799, 19), (2103205, 16), (2103528, 15), (2103780, 20), (2103852, 18), (2104461, 21), (2104474, 18),
    (2104633, 15), (2104816, 15), (2104929, 16), (2105688, 16), (2105715, 17), (2106117, 16), (2106361, 21), (2106577, 15),
    (2107146, 15), (2107246, 20), (2107308, 15), (2107309, 15), (2107371, 15), (2107647, 15), (2107728, 16), (2107749, 16),
    (2107863, 15), (2108100, 16), (2108548, 18), (2108955, 22), (2109244, 15), (2110170, 15), (2110699, 18), (2110773, 15),
    (2110779, 16), (2111212, 15), (2111292, 20), (2111428, 18), (2112357, 18), (2112600, 17), (2113375, 16), (2113581, 15),
    (2113689, 15), (2113815, 20), (2113870, 15), (2114680, 15), (2114695, 15), (2114830, 15), (2114995, 15), (2115459, 15),
    (2115678, 18), (2115795, 15), (2116075, 20), (2116210, 16), (2116300, 18), (2116323, 15), (2117010, 15), (2117056, 16),
    (2117079, 15), (2117110, 18), (2117539, 26), (2118187, 15), (2118268, 17), (2119486, 17), (2119726, 16), (2119899, 15),
    (2120212, 16), (2120268, 17), (2120347, 16), (2120455, 15), (2120499, 20), (2120590, 15), (2121637, 18), (2122482, 17),
    (2123292, 21), (2123698, 16), (2125063, 16), (2125341, 15), (2125359, 17), (2125360, 17), (2125764, 16), (2125765, 17),
    (2125768, 15), (2125857, 16), (2126260, 19), (2126394, 16), (2126703, 21), (2126991, 15), (2126992, 16), (2127496, 16),
    (2128140, 16), (2128387, 21), (2129179, 18), (2129445, 16), (2130105, 15), (2130456, 16), (2130652, 15), (2131384, 21),
    (2132283, 16), (2132337, 17), (2132365, 17), (2132847, 15), (2132940, 19), (2133163, 17), (2133174, 27), (2133490, 15),
    (2133496, 15), (2133552, 15), (2134224, 15), (2134759, 17), (2134795, 17), (2135361, 21), (2135521, 16), (2135739, 18),
    (2136468, 16), (2136550, 19), (2136622, 18), (2136711, 15), (2136888, 16), (2136946, 17), (2137222, 15), (2137266, 18),
    (2138086, 15), (2138170, 15), (2138193, 16), (2138926, 22), (2139123, 15), (2139501, 15), (2139708, 16), (2139987, 15),
    (2140057, 17), (2140354, 15), (2140533, 15), (2140938, 17), (2141040, 16), (2141802, 21), (2141803, 21), (2141922, 15),
    (2142217, 17), (2142246, 15), (2143048, 16), (2143092, 15), (2143227, 15), (2143584, 17), (2143956, 15), (2144083, 15),
    (2144728, 18), (2144758, 17), (2145054, 17), (2145090, 21), (2145448, 19), (2145567, 15), (2146297, 15), (2146450, 15),
    (2147148, 15), (2147320, 17), (2147466, 15), (2148228, 18), (2148229, 16), (2148669, 16), (2148727, 15), (2149479, 16),
    (2149707, 17), (2150065, 19), (2150253, 15), (2150517, 15), (2150560, 16), (2151562, 15), (2151873, 16), (2152002, 24),
    (2152009, 18), (2152044, 15), (2152638, 16), (2152741, 15), (2152936, 15), (2153181, 17), (2154520, 16), (2155761, 17),
    (2155863, 16), (2155927, 23), (2156016, 17), (2156170, 15), (2156376, 15), (2157111, 22), (2157763, 15), (2157769, 17),
    (2157853, 27), (2158006, 15), (2158165, 15), (2158609, 18), (2158849, 18), (2159001, 15), (2159256, 15), (2159497, 15),
    (2159713, 15), (2160468, 16), (2161759, 15), (2162577, 16), (2162731, 19), (2163132, 19), (2163267, 15), (2163523, 16),
    (2163780, 16), (2163781, 17), (2163915, 17), (2163916, 17), (2164684, 15), (2164726, 16), (2165166, 16), (2165626, 16),
    (2165953, 15), (2166420, 17), (2166913, 16), (2167753, 15), (2168418, 15), (2168542, 16), (2168676, 18), (2168815, 21),
    (2169219, 16), (2169945, 19), (2170243, 17), (2170477, 17), (2170480, 15), (2171403, 15), (2171404, 20), (2171691, 16),
    (2171703, 15), (2172205, 17), (2172738, 21), (2172919, 18), (2172942, 24), (2173078, 15), (2173423, 15), (2173743, 17),
    (2173879, 15), (2173882, 16), (2173914, 16), (2174044, 20), (2174067, 15), (2174806, 16), (2174913, 17), (2176078, 15),
    (2176822, 27), (2177004, 15), (2177424, 15), (2177559, 15), (2179174, 15), (2179261, 22), (2179353, 18), (2179396, 21),
    (2180803, 18), (2181033, 15), (2181069, 15), (2181531, 17), (2181925, 16), (2182260, 16), (2182341, 16), (2183140, 21),
    (2183193, 16), (2183602, 15), (2183673, 18), (2184817, 17), (2184979, 25), (2185050, 15), (2185177, 23), (2185245, 15),
    (2185309, 17), (2185380, 17), (2186379, 17), (2186554, 16), (2186866, 16), (2187001, 17), (2187364, 17), (2187436, 20),
    (2187757, 15), (2188003, 17), (2188471, 16), (2188830, 21), (2189038, 15), (2189916, 17), (2190037, 15), (2190159, 15),
    (2190160, 15), (2190546, 16), (2190574, 15), (2190834, 24), (2191260, 15), (2192113, 16), (2192115, 20), (2192223, 15),
    (2192539, 15), (2193115, 18), (2193138, 16), (2193393, 18), (2193490, 17), (2193528, 17), (2194318, 15), (2194626, 18),
    (2194654, 15), (2194705, 19), (2194788, 22), (2195101, 15), (2195262, 15), (2195355, 16), (2195830, 15), (2195841, 16),
    (2195869, 15), (2195995, 16), (2196180, 15), (2196189, 15), (2196270, 15), (2198029, 21), (2198172, 16), (2198371, 18),
    (2198530, 16), (2198550, 15), (2199403, 23), (2199475, 19), (2199892, 16), (2200369, 21), (2200446, 15), (2200717, 16),
    (2200752, 21), (2201373, 22), (2201574, 15), (2202024, 18), (2202303, 16), (2202627, 17), (2203048, 15), (2203132, 16),
    (2203552, 15), (2204073, 15), (2204361, 16), (2204362, 17), (2204496, 17), (2204497, 17), (2204932, 18), (2205237, 17),
    (2205334, 19), (2206120, 17), (2206197, 16), (2206278, 17), (2206765, 18), (2206963, 19), (2207412, 16), (2207610, 16),
    (2207784, 16), (2207848, 21), (2208177, 17), (2208415, 18), (2208513, 17), (2208585, 15), (2208952, 15), (2209627, 15),
    (2210257, 18), (2210368, 20), (2211250, 15), (2211301, 15), (2211894, 16), (2211907, 15), (2211984, 15), (2211985, 15),
    (2212029, 15), (2212104, 15), (2212149, 26), (2212201, 17), (2212230, 20), (2212725, 15), (2212930, 28), (2213280, 17),
    (2214066, 16), (2214336, 15), (2214472, 20), (2214900, 19), (2214912, 16), (2215425, 18), (2215524, 15), (2215675, 15),
    (2216677, 16), (2216721, 16), (2217213, 23), (2217261, 15), (2217541, 17), (2218233, 16), (2218861, 15), (2218870, 18),
    (2218914, 15), (2219401, 15), (2219463, 16), (2219805, 16), (2220241, 15), (2220420, 15), (2220781, 15), (2220897, 15),
    (2221473, 15), (2221950, 15), (2222112, 15), (2222506, 21), (2223486, 16), (2223892, 15), (2224702, 19), (2224909, 17),
    (2225272, 15), (2225344, 20), (2225962, 16), (2226217, 19), (2226448, 17), (2227188, 17), (2227401, 17), (2227591, 18),
    (2227617, 16), (2227747, 16), (2227864, 16), (2228022, 17), (2228647, 15), (2228940, 16), (2229147, 17), (2229282, 15),
    (2229600, 20), (2229724, 16), (2230453, 17), (2230734, 16), (2230752, 19), (2231236, 19), (2231307, 17), (2231590, 18),
    (2231712, 15), (2231713, 15), (2231884, 16), (2231913, 16), (2231991, 15), (2232192, 15), (2232504, 16), (2232697, 19),
    (2233174, 17), (2233423, 16), (2234721, 23), (2235127, 16), (2235303, 18), (2235358, 17), (2235636, 17), (2235871, 24),
    (2236357, 15), (2236608, 16), (2236761, 15), (2236770, 17), (2236944, 16), (2237089, 21), (2238228, 15), (2238526, 21),
    (2238925, 17), (2240068, 19), (2240217, 15), (2240218, 15), (2240221, 15), (2241028, 15), (2241156, 15), (2241561, 18),
    (2241688, 17), (2243791, 15), (2243898, 17), (2244226, 16), (2244385, 15), (2245027, 15), (2245087, 17), (2245090, 15),
    (2245330, 17), (2245900, 25), (2245915, 20), (2246736, 15), (2246871, 20), (2247295, 16), (2247520, 15), (2247894, 20),
    (2248087, 17), (2248330, 18), (2248473, 16), (2248677, 20), (2249482, 15), (2249722, 15), (2250135, 15), (2250192, 17),
    (2250352, 19), (2250435, 22), (2250748, 17), (2251164, 15), (2251584, 16), (2251713, 20), (2251719, 15), (2251875, 17),
    (2252155, 19), (2252268, 17), (2252539, 16), (2253343, 17), (2253351, 16), (2253576, 16), (2253645, 18), (2253775, 16),
    (2253856, 19), (2254081, 19), (2254566, 15), (2254585, 18), (2254648, 21), (2254917, 15), (2255034, 16), (2255526, 16),
    (2255719, 16), (2256049, 15), (2257105, 20), (2257177, 16), (2257309, 15), (2257371, 17), (2257416, 15), (2257680, 29),
    (2257806, 15), (2257950, 15), (2258031, 18), (2258371, 16), (2258748, 15), (2258767, 15), (2259207, 18), (2259451, 23),
    (2259858, 21), (2260147, 16), (2260396, 19), (2260657, 20), (2261478, 16), (2261479, 15), (2261547, 22), (2261880, 17),
    (2262097, 17), (2262195, 15), (2262196, 16), (2263122, 15), (2263140, 15), (2263257, 18), (2263665, 16), (2263666, 16),
    (2264059, 15), (2264112, 19), (2264140, 22), (2264286, 18), (2264484, 15), (2264646, 17), (2265013, 15), (2265418, 15),
    (2266012, 16), (2266698, 17), (2266825, 16), (2268028, 16), (2268615, 22), (2268966, 16), (2269165, 15), (2269300, 15),
    (2269417, 21), (2269740, 17), (2270100, 18), (2270106, 23), (2270272, 15), (2270802, 17), (2270944, 15), (2270956, 22),
    (2271198, 19), (2271357, 16), (2271358, 20), (2271396, 18), (2272297, 26), (2272329, 15), (2273458, 16), (2274123, 18),
    (2274166, 16), (2274331, 15), (2274573, 22), (2274921, 15), (2275047, 17), (2275651, 15), (2275839, 15), (2276136, 17),
    (2276760, 17), (2277054, 15), (2277594, 15), (2277670, 22), (2277676, 15), (2277919, 19), (2277963, 20), (2278233, 15),
    (2278368, 16), (2278431, 18), (2279541, 16), (2279857, 17), (2279863, 16), (2279998, 15), (2280015, 18), (2280079, 15),
    (2280105, 15), (2280352, 22), (2280699, 15), (2280927, 15), (2280964, 15), (2281359, 16), (2281563, 16), (2282076, 16),
    (2282509, 16), (2282527, 16), (2283151, 15), (2283660, 15), (2284231, 17), (2284293, 15), (2284389, 18), (2284896, 16),
    (2284969, 18), (2285247, 17), (2285419, 16), (2285581, 23), (2285856, 18), (2286009, 16), (2286102, 17), (2286144, 15),
    (2286342, 16), (2286381, 15), (2286588, 15), (2286711, 18), (2287642, 18), (2288359, 26), (2288440, 15), (2289504, 20),
    (2290072, 22), (2290114, 17), (2290404, 15), (2290639, 16), (2290882, 17), (2290950, 16), (2290954, 15), (2292058, 16),
    (2292294, 15), (2292472, 17), (2292717, 17), (2292825, 19), (2293077, 16), (2293222, 19), (2293428, 16), (2293516, 15),
    (2293770, 21), (2294407, 16), (2294595, 15), (2294986, 15), (2295334, 15), (2295810, 15), (2295945, 16), (2295957, 17),
    (2295993, 18), (2296236, 15), (2296273, 15), (2296459, 16), (2296630, 15), (2297187, 18), (2297359, 16), (2297593, 18),
    (2297601, 17), (2297818, 16), (2298861, 20), (2298978, 15), (2299464, 21), (2299540, 16), (2299833, 15), (2300077, 15),
    (2300737, 15), (2301696, 18), (2301700, 15), (2302348, 15), (2302380, 18), (2302554, 15), (2302776, 15), (2302777, 22),
    (2302915, 16), (2303148, 15), (2303850, 15), (2304139, 19), (2304579, 22), (2304612, 20), (2305027, 18), (2305534, 20),
    (2305693, 18), (2305713, 16), (2305920, 15), (2306263, 17), (2306349, 15), (2306584, 16), (2306664, 19), (2306754, 17),
    (2307325, 20), (2307603, 15), (2307609, 18), (2307799, 18), (2308122, 16), (2308537, 15), (2308644, 15), (2308666, 18),
    (2309241, 15), (2309473, 16), (2309566, 17), (2309716, 16), (2310309, 15), (2310565, 15), (2310699, 15), (2310700, 19),
    (2310859, 16), (2311129, 18), (2311510, 31), (2311626, 17), (2312416, 18), (2312508, 16), (2312905, 17), (2313040, 15),
    (2313130, 16), (2313315, 16), (2313316, 16), (2313391, 16), (2313453, 15), (2313697, 16), (2313858, 15), (2313886, 18),
    (2313939, 16), (2313940, 16), (2313966, 17), (2314093, 18), (2314233, 15), (2314440, 15), (2314881, 18), (2315098, 15),
    (2315227, 16), (2315340, 15), (2315640, 15), (2315991, 18), (2316628, 15), (2317134, 17), (2317599, 17), (2317657, 15),
    (2318187, 16), (2318953, 17), (2319760, 15), (2320177, 15), (2320239, 17), (2320374, 20), (2320401, 16), (2320419, 17),
    (2320527, 16), (2320528, 16), (2320725, 18), (2320987, 18), (2321103, 18), (2321245, 17), (2321346, 20), (2321905, 18),
    (2322063, 16), (2322607, 15), (2322760, 17), (2323324, 19), (2323417, 15), (2323432, 20), (2323560, 16), (2324241, 15),
    (2324376, 16), (2324467, 18), (2324863, 22), (2324970, 17), (2325376, 25), (2325757, 15), (2325874, 15), (2325954, 16),
    (2326006, 18), (2326009, 15), (2326275, 16), (2326482, 16), (2327212, 18), (2327355, 24), (2328015, 20), (2328349, 17),
    (2328615, 16), (2328789, 17), (2329021, 18), (2329155, 15), (2329156, 17), (2329195, 16), (2329894, 17), (2329992, 23),
    (2330128, 18), (2330164, 16), (2330695, 17), (2330812, 18), (2331055, 17), (2331424, 16), (2331666, 17), (2332164, 16),
    (2332486, 17), (2333163, 16), (2333380, 16), (2333611, 15), (2334258, 15), (2334286, 19), (2335000, 17), (2335176, 15),
    (2335185, 16), (2336152, 15), (2336403, 15), (2336725, 15), (2337561, 15), (2338590, 23), (2338906, 20), (2339355, 16),
    (2339571, 16), (2340057, 17), (2340102, 17), (2340210, 19), (2340928, 18), (2341012, 17), (2341380, 15), (2341558, 15),
    (2341831, 15), (2341873, 15), (2342200, 16), (2342664, 22), (2342872, 16), (2343127, 16), (2343342, 16), (2343520, 21),
    (2343567, 18), (2343729, 15), (2344330, 17), (2344960, 15), (2345079, 16), (2345151, 15), (2345221, 17), (2345286, 15),
    (2345467, 15), (2345529, 15), (2345962, 17), (2346165, 23), (2346844, 17), (2347165, 16), (2347624, 15), (2348392, 15),
    (2348553, 15), (2348703, 16), (2349811, 15), (2349847, 19), (2349885, 16), (2349931, 15), (2349999, 16), (2350579, 16),
    (2350683, 16), (2350890, 15), (2351025, 22), (2351061, 17), (2351343, 17), (2351349, 15), (2351350, 15), (2351605, 15),
    (2351758, 17), (2351766, 15), (2352477, 15), (2352519, 15), (2353044, 15), (2353333, 16), (2353405, 15), (2354455, 23),
    (2354995, 16), (2355724, 15), (2356132, 22), (2356321, 18), (2356408, 20), (2356867, 20), (2357950, 16), (2358180, 19),
    (2358181, 19), (2358747, 18), (2358813, 17), (2359072, 17), (2359488, 19), (2360623, 23), (2360712, 16), (2360749, 17),
    (2361016, 21), (2361826, 16), (2361996, 16), (2362126, 15), (2362527, 19), (2362590, 15), (2363584, 15), (2363617, 20),
    (2364834, 17), (2365312, 17), (2365528, 17), (2365804, 16), (2365992, 22), (2366220, 16), (2366292, 19), (2366527, 15),
    (2367171, 21), (2367184, 15), (2367805, 18), (2368407, 18), (2368630, 18), (2368687, 23), (2369043, 15), (2369208, 16),
    (2369370, 15), (2369614, 17), (2369748, 16), (2369749, 16), (2369908, 17), (2370178, 18), (2370303, 17), (2370573, 21),
    (2370574, 22), (2370637, 18), (2370708, 16), (2370709, 16), (2371449, 15), (2371557, 15), (2371935, 16), (2372365, 16),
    (2372908, 18), (2373132, 16), (2373462, 17), (2373817, 15), (2374689, 16), (2375040, 15), (2375176, 16), (2375407, 15),
    (2376054, 15), (2376085, 15), (2376648, 16), (2377236, 16), (2377710, 15), (2377956, 17), (2377998, 16), (2378628, 16),
    (2378721, 17), (2379171, 16), (2379226, 23), (2379379, 22), (2380195, 15), (2380306, 15), (2381355, 17), (2381509, 23),
    (2382466, 17), (2382492, 16), (2382804, 23), (2383300, 19), (2383543, 15), (2384194, 15), (2384425, 16), (2384559, 20),
    (2384560, 16), (2384622, 15), (2384865, 15), (2385003, 15), (2385055, 15), (2385316, 15), (2385660, 18), (2385868, 19),
    (2386989, 15), (2387515, 16), (2388090, 15), (2388133, 19), (2388240, 15), (2388718, 20), (2388943, 19), (2389375, 18),
    (2389500, 16), (2389861, 18), (2390104, 18), (2390887, 18), (2391400, 15), (2391483, 15), (2391484, 19), (2391535, 15),
    (2391552, 16), (2391556, 15), (2391885, 19), (2392047, 16), (2392687, 17), (2393172, 18), (2393500, 17), (2394046, 16),
    (2394360, 17), (2394858, 15), (2394859, 15), (2395288, 18), (2395380, 15), (2395498, 22), (2395602, 15), (2395990, 15),
    (2396008, 17), (2396919, 16), (2397928, 17), (2398971, 17), (2399106, 17), (2399151, 18), (2399653, 15), (2400111, 16),
    (2400174, 15), (2400625, 16), (2400763, 16), (2401606, 20), (2401690, 20), (2401713, 16), (2401848, 18), (2401849, 17),
    (2402148, 15), (2402248, 16), (2402427, 18), (2402778, 16), (2402973, 15), (2402994, 15), (2403108, 21), (2403109, 15),
    (2403345, 16), (2403517, 23), (2403679, 17), (2404686, 17), (2404759, 18), (2404764, 18), (2404872, 15), (2404894, 18),
    (2404984, 20), (2405011, 24), (2405169, 16), (2405658, 17), (2405667, 16), (2406024, 15), (2406537, 15), (2407186, 16),
    (2407599, 15), (2407752, 18), (2407881, 15), (2407950, 16), (2408007, 15), (2409628, 15), (2409844, 16), (2410357, 18),
    (2410923, 16), (2411455, 18), (2411640, 18), (2412382, 15), (2412648, 15), (2413018, 16), (2413917, 16), (2414044, 16),
    (2414055, 20), (2415181, 15), (2415621, 15), (2415699, 16), (2415835, 16), (2416149, 15), (2417215, 17), (2417365, 19),
    (2418121, 17), (2418591, 15), (2418835, 19), (2421003, 17), (2421289, 15), (2421831, 20), (2421931, 15), (2422102, 16),
    (2422234, 18), (2422252, 15), (2422299, 15), (2422575, 15), (2423047, 16), (2423062, 16), (2423385, 16), (2423926, 15),
    (2424424, 18), (2425069, 17), (2425477, 17), (2427571, 18), (2427574, 17), (2427606, 19), (2427690, 15), (2427763, 16),
    (2428257, 17), (2428311, 15), (2428408, 15), (2429022, 16), (2429302, 27), (2429352, 15), (2429527, 16), (2429686, 17),
    (2430040, 20), (2431003, 15), (2431425, 15), (2431489, 15), (2431713, 15), (2431714, 17), (2431732, 20), (2431956, 18),
    (2431957, 20), (2432467, 17), (2432524, 19), (2432866, 15), (2433438, 15), (2434144, 15), (2434252, 18), (2434953, 15),
    (2434954, 16), (2435103, 17), (2435134, 15), (2435302, 18), (2435778, 19), (2435914, 17), (2435976, 15), (2436183, 18),
    (2436636, 16), (2436898, 15), (2436933, 22), (2436948, 15), (2437327, 19), (2438220, 18), (2438337, 17), (2438517, 15),
    (2438518, 15), (2438694, 19), (2438752, 19), (2438829, 16), (2439028, 17), (2439201, 18), (2439244, 16), (2439552, 15),
    (2439973, 15), (2440246, 15), (2440686, 15), (2440704, 15), (2441287, 15), (2441431, 16), (2441665, 21), (2441793, 21),
    (2442144, 22), (2443671, 15), (2444445, 25), (2444611, 17), (2444709, 17), (2444752, 15), (2444917, 15), (2445175, 15),
    (2445453, 18), (2445498, 16), (2445762, 20), (2445904, 15), (2446425, 23), (2446447, 16), (2446564, 18), (2447118, 24),
    (2447139, 15), (2447182, 15), (2447883, 16), (2447949, 17), (2448091, 19), (2448192, 21), (2448345, 16), (2448543, 16),
    (2449606, 17), (2449765, 15), (2449936, 15), (2450532, 18), (2450605, 15), (2450934, 19), (2451006, 16), (2451172, 15),
    (2451261, 15), (2451270, 15), (2451313, 25), (2451478, 15), (2452194, 16), (2452356, 16), (2453700, 19), (2454051, 16),
    (2454058, 17), (2454178, 25), (2454337, 16), (2454501, 17), (2454544, 15), (2454606, 17), (2454736, 19), (2454985, 17),
    (2455057, 15), (2456319, 15), (2456437, 16), (2457010, 16), (2457145, 15), (2457360, 17), (2457453, 16), (2457846, 16),
    (2458377, 17), (2458506, 15), (2459682, 17), (2460087, 16), (2460163, 17), (2460298, 24), (2460496, 16), (2460612, 16),
    (2460655, 17), (2460807, 24), (2460811, 22), (2461005, 15), (2461467, 17), (2461603, 20), (2461665, 20), (2462116, 16),
    (2462248, 17), (2462566, 18), (2462728, 15), (2462998, 18), (2463156, 16), (2463528, 17), (2463597, 15), (2463627, 17),
    (2464356, 16), (2464707, 16), (2464842, 15), (2465073, 19), (2466001, 16), (2466999, 18), (2467632, 17), (2467983, 20),
    (2468101, 16), (2468323, 16), (2468700, 16), (2468955, 15), (2468988, 15), (2469124, 16), (2469159, 20), (2469312, 16),
    (2469448, 15), (2469880, 15), (2470051, 15), (2470780, 16), (2470953, 16), (2471304, 16), (2471499, 15), (2473140, 15),
    (2473861, 15), (2474670, 16), (2474965, 19), (2475454, 16), (2475931, 17), (2475967, 15), (2476009, 22), (2476414, 16),
    (2476612, 15), (2476687, 16), (2476911, 17), (2477182, 16), (2477224, 16), (2477586, 16), (2477640, 18), (2477865, 18),
    (2477884, 15), (2477934, 15), (2477992, 15), (2478906, 15), (2479114, 15), (2479161, 18), (2479369, 15), (2479827, 15),
    (2479846, 16), (2480338, 15), (2480445, 15), (2480490, 19), (2480580, 22), (2480625, 15), (2480880, 16), (2480896, 19),
    (2481682, 15), (2482174, 21), (2482840, 16), (2482860, 16), (2483338, 20), (2483410, 19), (2483731, 15), (2484390, 18),
    (2484525, 18), (2484541, 16), (2484625, 17), (2485026, 20), (2485161, 15), (2485404, 17), (2485405, 16), (2485684, 15),
    (2485791, 16), (2486331, 15), (2486485, 16), (2486655, 17), (2486739, 22), (2486863, 15), (2487115, 15), (2487358, 16),
    (2487468, 16), (2487547, 22), (2487915, 15), (2488159, 25), (2488276, 18), (2488287, 20), (2488383, 15), (2488518, 15),
    (2488519, 16), (2488672, 19), (2488807, 17), (2489734, 15), (2490033, 18), (2490034, 36), (2490346, 17), (2490463, 16),
    (2490507, 17), (2490538, 15), (2490762, 20), (2490763, 17), (2490825, 16), (2491033, 16), (2491075, 16), (2491113, 16),
    (2491425, 16), (2491516, 17), (2491816, 25), (2492028, 15), (2492239, 15), (2492283, 16), (2492374, 19), (2493424, 17),
    (2493612, 20), (2494002, 19), (2494003, 19), (2494108, 16), (2494431, 15), (2494804, 16), (2495403, 17), (2495650, 22),
    (2495691, 17), (2495808, 15), (2495961, 15), (2495982, 18), (2496295, 15), (2497567, 18), (2498134, 18), (2498391, 16),
    (2498392, 16), (2498493, 15), (2498601, 16), (2499022, 18), (2499048, 15), (2499670, 15), (2499742, 15), (2499745, 17),
    (2499753, 17), (2500336, 17), (2500564, 15), (2500590, 17), (2500591, 16), (2501365, 15), (2501442, 19), (2501523, 15),
    (2501524, 15), (2503093, 15), (2503722, 25), (2503773, 17), (2504811, 19), (2505762, 16), (2505856, 17), (2505936, 17),
    (2506015, 16), (2506396, 16), (2507035, 15), (2507139, 15), (2507140, 15), (2507274, 18), (2507275, 15), (2507311, 16),
    (2507553, 17), (2507842, 17), (2508202, 17), (2508571, 15), (2509311, 18), (2509633, 16), (2510055, 18), (2510464, 15),
    (2510527, 17), (2510758, 16), (2510913, 15), (2510923, 15), (2511615, 20), (2512035, 27), (2512458, 15), (2512651, 17),
    (2513056, 16), (2513227, 15), (2513250, 16), (2513655, 16), (2513785, 16), (2514564, 18), (2514627, 17), (2514762, 16),
    (2515050, 15), (2515737, 16), (2517007, 21), (2517759, 17), (2517804, 16), (2517817, 18), (2518527, 19), (2519058, 18),
    (2519136, 24), (2519437, 16), (2520154, 15), (2520246, 17), (2520247, 16), (2520427, 15), (2520667, 15), (2520990, 20),
    (2521156, 22), (2521693, 15), (2522052, 17), (2522107, 15), (2522340, 15), (2522403, 15), (2522587, 16), (2522712, 17),
    (2522836, 15), (2522857, 15), (2522862, 19), (2523267, 16), (2523268, 16), (2523765, 16), (2524035, 19), (2524312, 17),
    (2524392, 16), (2524494, 19), (2525284, 15), (2526094, 23), (2526105, 19), (2526552, 15), (2526681, 17), (2527372, 17),
    (2527717, 15), (2527726, 22), (2527767, 16), (2528101, 17), (2528338, 17), (2528490, 16), (2528913, 15), (2529100, 15),
    (2529138, 15), (2529624, 16), (2529666, 19), (2529829, 16), (2530002, 20), (2530191, 16), (2531718, 15), (2532015, 16),
    (2532261, 18), (2532871, 19), (2532910, 17), (2533242, 19), (2533279, 15), (2533512, 22), (2533518, 17), (2533593, 25),
    (2534014, 18), (2534769, 16), (2534980, 17), (2535016, 17), (2535363, 15), (2536983, 15), (2537743, 26), (2537893, 15),
    (2537955, 15), (2537967, 15), (2538418, 22), (2538972, 17), (2538973, 17), (2539107, 18), (2540029, 19), (2540334, 16),
    (2540731, 16), (2540764, 20), (2540839, 18), (2541007, 15), (2542540, 15), (2542780, 17), (2542792, 20), (2542951, 16),
    (2543139, 15), (2543574, 17), (2543674, 16), (2544952, 17), (2545597, 21), (2545731, 24), (2545912, 15), (2546283, 15),
    (2546298, 16), (2546407, 15), (2546409, 16), (2546596, 18), (2546829, 16), (2546833, 15), (2546839, 16), (2547325, 18),
    (2547568, 16), (2548435, 18), (2548596, 15), (2548783, 15), (2548864, 18), (2548890, 21), (2549016, 15), (2549020, 15),
    (2549511, 16), (2549512, 16), (2549556, 19), (2550163, 16), (2550279, 15), (2550474, 16), (2550771, 15), (2551836, 21),
    (2551944, 16), (2552187, 15), (2552616, 18), (2553232, 20), (2553294, 15), (2553480, 16), (2554699, 15), (2554780, 15),
    (2555103, 20), (2555157, 16), (2555589, 24), (2555712, 16), (2555902, 19), (2556391, 18), (2556792, 20), (2557125, 16),
    (2558097, 22), (2558259, 16), (2558385, 16), (2558433, 15), (2558502, 19), (2558503, 18), (2558956, 17), (2559357, 15),
    (2559613, 18), (2559640, 17), (2559951, 19), (2560690, 15), (2560809, 15), (2561257, 23), (2561341, 15), (2561418, 16),
    (2561571, 15), (2562150, 15), (2562771, 22), (2564002, 20), (2564014, 16), (2564335, 15), (2564635, 15), (2564905, 16),
    (2565064, 16), (2565355, 30), (2565387, 16), (2565544, 15), (2565634, 17), (2566443, 19), (2566522, 21), (2567250, 15),
    (2567251, 19), (2568034, 17), (2568360, 23), (2568547, 15), (2568682, 15), (2569648, 16), (2569807, 16), (2570292, 15),
    (2570647, 18), (2571106, 17), (2571193, 17), (2571835, 18), (2572005, 15), (2572006, 15), (2572507, 16), (2572915, 16),
    (2573137, 15), (2573164, 15), (2573208, 16), (2573452, 18), (2573478, 18), (2573964, 16), (2574066, 15), (2574099, 19),
    (2574948, 16), (2575944, 20), (2576056, 16), (2576118, 15), (2576209, 16), (2576253, 17), (2576298, 16), (2576533, 16),
    (2576610, 15), (2577025, 19), (2577123, 15), (2577259, 16), (2578080, 15), (2578566, 17), (2578710, 16), (2578753, 26),
    (2578905, 24), (2579103, 17), (2579296, 15), (2579565, 17), (2579566, 17), (2579634, 19), (2579698, 16), (2579716, 17),
    (2579925, 18), (2580661, 18), (2580742, 15), (2580940, 15), (2581254, 25), (2581833, 21), (2581906, 15), (2582019, 16),
    (2582131, 21), (2582454, 15), (2582887, 17), (2582940, 17), (2582941, 17), (2583165, 16), (2583234, 19), (2583279, 16),
    (2583441, 22), (2583586, 20), (2583604, 15), (2583894, 20), (2584746, 16), (2584992, 16), (2585317, 18), (2585601, 20),
    (2586766, 15), (2586775, 15), (2587072, 24), (2587150, 18), (2587188, 15), (2588467, 17), (2589601, 16), (2589652, 18),
    (2589840, 16), (2589930, 22), (2589931, 15), (2590660, 15), (2591032, 18), (2591055, 16), (2591190, 15), (2591191, 16),
    (2591202, 24), (2591238, 18), (2591704, 17), (2592118, 15), (2592387, 17), (2592696, 15), (2592838, 15), (2592846, 22),
    (2592847, 22), (2592982, 17), (2593242, 17), (2593494, 17), (2593818, 15), (2594106, 15), (2594218, 16), (2594223, 21),
    (2594515, 15), (2594574, 15), (2594943, 15), (2594955, 15), (2595078, 18), (2595450, 22), (2595855, 16), (2595963, 17),
    (2596483, 19), (2596941, 18), (2597259, 20), (2597593, 18), (2597625, 16), (2597925, 20), (2597944, 15), (2598520, 15),
    (2598543, 17), (2598678, 18), (2599078, 18), (2599446, 16), (2599857, 15), (2601073, 17), (2601346, 19), (2601594, 20),
    (2601724, 16), (2601814, 16), (2601841, 16), (2601999, 16), (2602612, 18), (2602971, 18), (2603506, 17), (2603911, 17),
    (2604028, 15), (2604177, 18), (2604583, 17), (2604646, 15), (2604721, 15), (2604757, 17), (2604811, 18), (2604910, 16),
    (2605404, 16), (2605554, 17), (2605555, 22), (2606257, 20), (2606674, 23), (2607222, 15), (2607645, 19), (2608005, 17),
    (2608356, 17), (2608777, 16), (2608923, 22), (2609200, 15), (2609211, 15), (2609212, 20), (2609328, 16), (2609614, 18),
    (2610126, 16), (2610334, 15), (2610478, 22), (2610562, 18), (2610993, 18), (2612008, 15), (2612343, 17), (2612449, 21),
    (2612818, 24), (2613042, 15), (2614045, 15), (2614152, 17), (2614206, 16), (2614609, 15), (2614824, 18), (2615005, 16),
    (2615575, 16), (2615664, 15), (2615665, 15), (2615715, 15), (2615899, 15), (2616574, 15), (2617120, 15), (2617393, 15),
    (2617434, 20), (2617704, 15), (2617833, 16), (2617902, 17), (2618578, 17), (2618778, 17), (2619712, 18), (2620467, 15),
    (2621254, 16), (2621322, 21), (2621592, 19), (2621727, 17), (2621928, 20), (2622457, 15), (2622600, 15), (2623185, 15),
    (2623860, 16), (2623977, 17), (2624034, 16), (2624286, 16), (2624400, 16), (2624401, 15), (2624440, 15), (2624593, 15),
    (2625339, 15), (2625447, 15), (2626068, 17), (2626273, 29), (2626776, 20), (2626911, 22), (2626912, 19), (2627083, 15),
    (2628243, 16), (2628319, 16), (2628544, 17), (2629215, 15), (2629354, 15), (2629368, 15), (2629503, 17), (2630161, 15),
    (2630884, 18), (2630974, 17), (2631054, 17), (2631082, 15), (2631241, 15), (2631244, 15), (2631691, 17), (2631784, 15),
    (2631798, 20), (2631883, 17), (2631888, 15), (2631889, 16), (2632105, 18), (2633466, 16), (2633473, 15), (2633835, 18),
    (2633997, 15), (2634240, 19), (2634399, 15), (2634600, 22), (2634646, 15), (2634969, 15), (2635293, 17), (2636173, 20),
    (2636311, 15), (2636829, 15), (2636959, 18), (2637118, 22), (2637129, 16), (2637156, 19), (2637615, 15), (2637643, 17),
    (2637802, 19), (2638018, 20), (2638036, 15), (2638117, 17), (2638495, 15), (2638615, 17), (2638687, 16), (2638750, 17),
    (2639169, 17), (2639304, 26), (2639638, 21), (2640501, 25), (2640636, 16), (2640685, 19), (2640774, 16), (2640882, 15),
    (2641854, 17), (2641990, 15), (2642089, 22), (2642869, 20), (2644041, 24), (2644192, 15), (2644579, 17), (2644698, 21),
    (2644816, 17), (2645022, 15), (2645055, 15), (2645244, 16), (2645470, 18), (2645928, 15), (2645956, 15), (2646102, 20),
    (2646135, 16), (2646136, 16), (2646270, 15), (2646271, 16), (2646588, 17), (2647011, 18), (2647198, 15), (2647305, 15),
    (2647335, 17), (2647371, 15), (2647722, 16), (2647741, 15), (2647764, 22), (2647971, 15), (2648497, 15), (2648551, 17),
    (2648844, 17), (2648980, 15), (2649709, 15), (2650251, 16), (2650359, 16), (2650927, 19), (2651340, 15), (2651566, 15),
    (2651653, 16), (2651788, 15), (2651817, 18), (2652268, 17), (2653078, 16), (2653155, 16), (2653156, 15), (2653560, 15),
    (2653564, 20), (2653623, 15), (2653758, 20), (2653759, 15), (2654004, 17), (2654058, 16), (2654676, 18), (2654787, 18),
    (2655139, 15), (2655868, 16), (2656504, 17), (2656848, 18), (2656993, 15), (2657128, 15), (2657134, 15), (2657371, 16),
    (2657701, 15), (2657772, 26), (2658027, 17), (2658432, 15), (2658433, 15), (2658873, 18), (2658937, 17), (2658946, 20),
    (2659581, 15), (2661222, 16), (2661537, 17), (2661688, 19), (2662416, 15), (2662552, 16), (2662825, 15), (2662966, 18),
    (2663778, 19), (2663829, 15), (2663886, 16), (2664091, 20), (2664381, 16), (2664505, 19), (2664558, 16), (2665434, 20),
    (2665785, 15), (2666200, 16), (2667046, 15), (2667097, 17), (2667181, 17), (2667991, 18), (2668063, 15), (2668527, 15),
    (2668581, 15), (2668662, 15), (2668663, 18), (2668707, 17), (2669430, 15), (2669934, 15), (2670285, 16), (2670367, 15),
    (2670436, 24), (2670520, 19), (2670571, 18), (2671795, 16), (2671893, 23), (2672172, 16), (2672284, 15), (2672514, 16),
    (2672550, 17), (2672794, 15), (2672955, 18), (2673129, 15), (2673243, 15), (2673244, 15), (2673687, 15), (2674659, 15),
    (2674713, 16), (2674714, 16), (2675025, 16), (2675748, 21), (2676169, 17), (2676199, 15), (2676531, 25), (2676754, 18),
    (2676889, 18), (2676900, 17), (2676951, 16), (2677737, 17), (2677738, 17), (2677854, 16), (2678049, 18), (2678356, 15),
    (2678907, 15), (2679571, 18), (2679670, 15), (2680168, 23), (2680248, 17), (2680561, 18), (2681148, 16), (2681506, 15),
    (2682649, 15), (2683003, 18), (2683026, 16), (2683443, 16), (2683450, 15), (2683485, 20), (2684016, 15), (2684182, 16),
    (2684377, 19), (2684593, 15), (2684622, 28), (2684701, 15), (2684745, 25), (2686266, 19), (2686729, 16), (2686864, 15),
    (2687593, 15), (2687611, 18), (2687886, 15), (2688762, 15), (2688858, 19), (2689113, 19), (2689447, 23), (2689605, 18),
    (2689606, 18), (2690050, 20), (2690293, 17), (2690397, 15), (2690605, 18), (2690743, 17), (2690833, 19), (2690938, 16),
    (2692477, 16), (2692812, 16), (2693200, 18), (2693358, 15), (2693556, 15), (2693649, 15), (2693695, 16), (2694018, 16),
    (2694172, 27), (2694351, 15), (2694396, 24), (2694898, 17), (2694964, 16), (2695222, 15), (2695356, 15), (2696167, 17),
    (2696691, 17), (2697093, 15), (2697094, 15), (2697312, 15), (2697393, 16), (2697394, 18), (2697493, 16), (2697537, 16),
    (2698023, 19), (2698354, 17), (2698609, 15), (2699199, 15), (2699734, 18), (2699823, 15), (2699983, 15), (2700054, 16),
    (2700117, 22), (2700139, 15), (2700912, 15), (2701182, 17), (2701189, 16), (2701641, 15), (2701921, 18), (2702116, 15),
    (2702844, 16), (2702845, 21), (2702997, 16), (2703252, 18), (2703828, 15), (2704071, 15), (2704276, 16), (2704360, 15),
    (2704384, 16), (2704519, 16), (2704584, 19), (2704864, 16), (2705323, 15), (2705485, 17), (2706247, 15), (2706384, 15),
    (2706885, 16), (2707149, 15), (2707546, 16), (2707600, 16), (2708263, 16), (2708445, 15), (2708677, 19), (2709579, 16),
    (2709976, 15), (2710485, 15), (2710530, 15), (2710620, 15), (2710740, 15), (2710794, 16), (2710989, 15), (2711394, 16),
    (2711592, 18), (2713107, 16), (2713366, 15), (2713725, 18), (2714763, 15), (2715043, 21), (2715849, 22), (2715850, 16),
    (2716255, 15), (2716258, 19), (2716491, 15), (2716777, 18), (2716884, 15), (2717479, 18), (2717497, 16), (2717820, 17),
    (2717986, 24), (2718307, 17), (2718805, 22), (2718877, 16), (2719198, 16), (2719687, 17), (2720007, 15), (2720173, 15),
    (2720514, 15), (2720586, 20), (2720721, 16), (2720865, 15), (2721142, 22), (2721478, 16), (2721601, 23), (2721987, 15),
    (2722015, 16), (2722744, 18), (2723337, 15), (2723502, 18), (2723554, 15), (2723607, 18), (2723742, 15), (2723980, 19),
    (2724105, 15), (2724547, 17), (2724556, 17), (2724579, 18), (2724597, 20), (2724660, 17), (2724714, 15), (2724931, 15),
    (2724969, 17), (2726146, 15), (2726167, 16), (2726796, 16), (2727310, 21), (2727378, 25), (2727382, 18), (2727436, 15),
    (2727769, 15), (2727783, 16), (2728432, 21), (2728657, 15), (2729389, 20), (2729416, 17), (2729613, 17), (2729812, 20),
    (2729991, 15), (2730106, 15), (2730348, 16), (2730423, 21), (2731159, 19), (2732158, 17), (2732355, 15), (2732490, 17),
    (2732788, 15), (2733049, 16), (2733708, 18), (2733744, 19), (2733813, 18), (2733939, 15), (2734068, 16), (2734489, 16),
    (2734573, 15), (2734993, 16), (2735248, 18), (2735803, 15), (2736373, 16), (2736678, 25), (2736786, 18), (2736787, 23),
    (2736910, 16), (2737584, 17), (2737638, 18), (2738128, 19), (2738290, 16), (2738313, 15), (2738404, 18), (2739090, 15),
    (2739225, 17), (2739690, 18), (2739918, 16), (2740026, 15), (2741670, 19), (2741698, 23), (2741782, 15), (2742052, 21),
    (2742267, 17), (2742384, 17), (2742691, 17), (2742742, 16), (2743470, 18), (2743545, 15), (2743642, 18), (2743671, 17),
    (2745315, 17), (2746353, 18), (2746558, 15), (2746866, 17), (2746935, 15), (2746965, 15), (2747439, 18), (2747907, 16),
    (2748118, 17), (2748847, 15), (2748982, 16), (2749099, 15), (2749491, 20), (2749495, 15), (2750302, 17), (2750311, 15),
    (2751111, 16), (2751571, 15), (2752222, 18), (2752338, 15), (2752471, 23), (2752914, 15), (2753356, 18), (2753391, 15),
    (2753947, 16), (2754405, 18), (2754406, 15), (2754927, 15), (2755408, 16), (2755683, 20), (2755740, 18), (2755857, 15),
    (2756052, 21), (2756143, 15), (2756250, 19), (2756442, 15), (2756443, 15), (2756712, 16), (2756713, 25), (2756721, 15),
    (2757889, 16), (2758401, 15), (2758422, 16), (2758842, 17), (2759305, 15), (2759508, 16), (2759601, 15), (2759952, 16),
    (2759961, 15), (2760087, 18), (2760088, 16), (2760318, 21), (2760426, 16), (2760733, 18), (2761165, 15), (2761758, 18),
    (2762181, 15), (2762301, 15), (2762695, 16), (2763190, 15), (2763325, 15), (2764138, 15), (2764219, 17), (2764335, 18),
    (2764615, 21), (2764692, 15), (2764864, 15), (2766568, 15), (2766744, 18), (2766799, 15), (2767378, 17), (2767494, 15),
    (2767914, 16), (2768851, 16), (2769915, 15), (2769985, 16), (2770366, 16), (2771509, 15), (2771659, 17), (2771662, 16),
    (2772469, 16), (2772885, 15), (2773110, 16), (2773630, 15), (2773639, 19), (2773683, 15), (2774055, 29), (2774406, 15),
    (2774602, 20), (2774740, 21), (2775072, 19), (2775667, 15), (2775690, 24), (2775825, 16), (2775826, 16), (2776042, 16),
    (2776125, 20), (2776468, 16), (2776528, 15), (2776869, 21), (2777419, 15), (2777491, 17), (2777854, 15), (2778312, 19),
    (2778849, 16), (2778961, 20), (2779335, 16), (2779528, 15), (2779644, 15), (2779717, 16), (2779771, 21), (2780271, 17),
    (2780527, 22), (2781058, 15), (2781163, 30), (2781576, 19), (2781633, 18), (2781793, 15), (2781876, 17), (2781984, 15),
    (2782494, 15), (2783160, 18), (2783605, 15), (2783902, 15), (2783916, 15), (2784051, 17), (2784369, 16), (2784784, 15),
    (2785152, 15), (2785503, 18), (2785719, 16), (2786026, 16), (2786070, 15), (2786359, 18), (2787160, 15), (2787490, 19),
    (2788140, 16), (2788618, 19), (2788857, 25), (2789391, 15), (2789490, 18), (2789965, 15), (2790049, 17), (2790208, 17),
    (2790648, 16), (2791206, 25), (2791227, 16), (2791342, 15), (2791353, 22), (2791588, 15), (2791837, 17), (2792098, 17),
    (2792152, 16), (2792919, 16), (2793636, 19), (2793637, 19), (2793846, 16), (2794698, 17), (2794986, 17), (2794998, 15),
    (2794999, 18), (2795107, 15), (2795500, 32), (2795553, 15), (2795581, 17), (2795727, 18), (2795989, 16), (2796051, 20),
    (2796643, 19), (2796859, 21), (2798274, 16), (2798469, 16), (2799018, 15), (2799442, 18), (2800117, 16), (2800606, 17),
    (2800858, 15), (2801007, 15), (2801262, 15), (2801551, 20), (2801641, 15), (2801713, 19), (2802069, 16), (2802177, 20),
    (2802339, 17), (2802385, 16), (2802397, 17), (2802774, 20), (2803087, 15), (2803446, 15), (2803738, 15), (2803816, 19),
    (2804899, 15), (2805300, 15), (2805607, 16), (2806014, 17), (2806165, 17), (2807280, 19), (2807392, 16), (2807994, 16),
    (2808301, 15), (2808495, 16), (2809117, 18), (2809404, 16), (2809809, 17), (2809891, 17), (2810007, 15), (2811144, 15),
    (2811271, 19), (2811520, 16), (2811793, 15), (2812368, 15), (2812729, 20), (2813049, 18), (2813950, 16), (2814223, 15),
    (2814276, 21), (2814303, 16), (2814762, 15), (2814906, 16), (2815264, 16), (2815410, 17), (2815761, 16), (2815762, 16),
    (2816235, 18), (2816337, 17), (2816401, 15), (2816410, 23), (2816688, 20), (2816860, 20), (2817022, 15), (2817297, 15),
    (2817352, 18), (2817543, 20), (2817585, 23), (2817648, 19), (2818650, 17), (2819136, 15), (2819137, 15), (2819236, 23),
    (2819557, 17), (2819772, 16), (2819881, 17), (2820945, 19), (2821188, 16), (2821555, 15), (2821726, 18), (2821926, 16),
    (2822080, 15), (2822395, 17), (2822994, 17), (2823012, 15), (2823187, 16), (2824047, 15), (2824266, 20), (2825247, 17),
    (2825667, 15), (2825793, 20), (2826126, 16), (2827251, 16), (2827386, 15), (2827506, 20), (2827677, 15), (2827900, 18),
    (2828487, 16), (2828763, 15), (2828800, 16), (2829034, 15), (2829042, 16), (2829259, 15), (2829415, 15), (2830342, 23),
    (2830419, 17), (2830558, 16), (2830608, 16), (2830981, 18), (2831151, 22), (2832159, 15), (2832178, 19), (2832988, 15),
    (2833455, 17), (2833929, 15), (2834121, 15), (2834217, 18), (2834218, 16), (2834281, 15), (2834352, 16), (2835291, 15),
    (2835579, 15), (2835580, 15), (2836468, 17), (2837361, 15), (2837898, 18), (2838025, 23), (2838033, 16), (2838819, 16),
    (2838820, 16), (2839044, 15), (2839167, 18), (2840682, 15), (2840976, 16), (2841157, 18), (2841238, 15), (2841528, 16),
    (2841750, 17), (2841840, 15), (2842140, 15), (2842209, 18), (2842300, 15), (2842570, 18), (2843857, 15), (2844261, 18),
    (2844346, 15), (2844481, 16), (2844571, 16), (2844757, 16), (2844801, 15), (2844832, 15), (2844894, 15), (2845075, 16),
    (2845119, 16), (2845138, 16), (2845327, 15), (2845381, 15), (2845719, 16), (2846668, 17), (2847568, 16), (2847667, 19),
    (2847906, 20), (2848069, 20), (2848440, 16), (2849319, 15), (2849526, 15), (2849908, 15), (2849941, 15), (2850025, 18),
    (2850453, 17), (2850588, 17), (2850834, 15), (2850957, 15), (2851201, 16), (2851680, 16), (2851968, 16), (2851969, 16),
    (2852544, 16), (2852698, 15), (2853091, 15), (2853346, 15), (2853678, 19), (2854156, 17), (2854873, 16), (2855196, 15),
    (2855487, 16), (2855503, 15), (2856054, 18), (2856304, 16), (2856816, 16), (2856817, 16), (2857257, 18), (2857315, 17),
    (2857447, 17), (2857708, 15), (2857923, 20), (2858016, 16), (2858095, 15), (2858295, 15), (2858518, 15), (2858653, 19),
    (2858796, 16), (2858841, 16), (2859456, 16), (2859790, 16), (2860365, 15), (2860462, 15), (2860596, 19), (2860597, 16),
    (2860840, 19), (2861335, 15), (2861767, 19), (2861847, 21), (2861848, 15), (2862136, 15), (2862253, 18), (2862496, 17),
    (2862865, 18), (2862949, 15), (2863107, 18), (2863792, 16), (2863927, 19), (2864011, 15), (2864604, 16), (2864821, 15),
    (2864893, 19), (2865052, 16), (2865207, 16), (2866438, 15), (2866800, 15), (2867593, 18), (2867844, 15), (2867890, 15),
    (2868084, 15), (2868328, 15), (2868858, 15), (2869209, 27), (2869344, 16), (2870347, 24), (2870353, 15), (2870488, 15),
    (2870595, 15), (2870842, 17), (2871165, 17), (2871417, 15), (2871720, 15), (2871855, 21), (2872368, 17), (2872369, 17),
    (2872453, 15), (2873314, 17), (2873352, 16), (2873641, 22), (2873754, 16), (2873781, 15), (2874082, 16), (2874241, 15),
    (2874313, 20), (2874568, 15), (2874640, 16), (2874684, 15), (2874961, 17), (2875008, 16), (2875459, 15), (2875906, 15),
    (2876401, 17), (2876520, 17), (2876592, 15), (2876634, 17), (2876832, 16), (2876908, 22), (2878479, 15), (2878524, 16),
    (2878533, 19), (2878606, 15), (2878686, 15), (2879833, 16), (2879856, 15), (2879994, 15), (2880846, 16), (2881012, 17),
    (2881218, 18), (2881252, 18), (2881326, 19), (2881372, 18), (2881440, 15), (2881444, 17), (2882124, 18), (2882466, 15),
    (2882548, 19), (2883046, 18), (2883199, 15), (2883432, 16), (2883501, 16), (2883531, 15), (2884006, 18), (2884665, 15),
    (2885896, 15), (2886277, 15), (2886436, 15), (2886555, 16), (2886628, 16), (2887536, 16), (2887632, 23), (2887806, 18),
    (2887941, 16), (2888136, 19), (2888487, 15), (2888739, 15), (2890030, 23), (2890188, 18), (2890513, 16), (2890929, 17),
    (2891910, 16), (2892153, 19), (2892190, 16), (2892978, 15), (2893395, 15), (2893833, 19), (2894340, 15), (2894626, 16),
    (2894628, 24), (2894644, 15), (2895025, 16), (2895439, 16), (2896183, 22), (2896318, 17), (2896753, 16), (2897857, 19),
    (2897968, 20), (2898093, 17), (2898099, 15), (2898289, 24), (2898504, 15), (2898612, 16), (2898625, 20), (2898747, 16),
    (2898751, 18), (2899027, 17), (2899246, 17), (2899261, 15), (2899422, 15), (2899966, 16), (2900071, 16), (2900128, 15),
    (2900155, 16), (2900577, 18), (2900811, 15), (2901055, 18), (2901189, 16), (2901190, 16), (2901861, 17), (2902078, 15),
    (2903115, 15), (2903184, 19), (2903241, 15), (2903376, 16), (2903970, 16), (2904259, 15), (2904376, 17), (2904430, 22),
    (2904723, 16), (2904777, 15), (2904858, 15), (2905582, 15), (2905717, 15), (2906238, 22), (2906644, 19), (2906760, 18),
    (2906848, 16), (2906910, 21), (2907138, 16), (2907210, 18), (2907219, 16), (2907588, 15), (2908089, 15), (2908287, 16),
    (2908677, 19), (2909028, 18), (2909151, 17), (2909340, 18), (2909451, 30), (2909883, 16), (2909961, 19), (2910162, 16),
    (2910667, 15), (2910855, 16), (2910960, 17), (2911144, 16), (2911419, 16), (2911420, 16), (2911636, 20), (2912395, 21),
    (2912679, 15), (2912727, 18), (2912949, 17), (2912950, 17), (2913088, 15), (2913598, 15), (2913814, 15), (2913823, 21),
    (2913907, 15), (2914057, 15), (2914149, 15), (2915103, 18), (2915635, 17), (2916198, 16), (2916567, 15), (2916757, 17),
    (2916837, 15), (2917173, 15), (2918197, 15), (2918430, 21), (2919360, 18), (2919574, 20), (2920159, 19), (2920167, 17),
    (2920437, 15), (2920572, 15), (2920618, 17), (2920654, 18), (2920692, 17), (2920816, 18), (2920818, 18), (2920872, 16),
    (2922021, 15), (2922328, 17), (2922841, 17), (2922924, 15), (2923059, 16), (2923500, 15), (2923705, 15), (2923788, 23),
    (2924013, 16), (2924266, 16), (2924460, 21), (2924599, 17), (2924613, 16), (2924776, 20), (2924941, 17), (2925487, 16),
    (2925643, 16), (2925666, 17), (2926219, 15), (2926327, 19), (2926443, 15), (2926642, 16), (2926729, 15), (2926821, 15),
    (2926936, 16), (2927028, 15), (2927043, 21), (2927449, 15), (2929242, 17), (2929369, 16), (2929485, 15), (2930368, 16),
    (2930538, 15), (2931094, 19), (2932066, 19), (2932374, 15), (2932555, 16), (2932860, 17), (2932887, 20), (2933047, 15),
    (2933289, 15), (2933290, 15), (2933617, 21), (2934414, 21), (2934549, 17), (2934820, 15), (2935711, 15), (2936200, 15),
    (2936452, 15), (2937459, 15), (2937582, 16), (2937979, 15), (2938117, 17), (2938882, 17), (2939193, 15), (2939286, 19),
    (2939328, 16), (2939653, 15), (2940177, 18), (2940300, 20), (2940337, 15), (2940579, 15), (2941069, 16), (2941285, 15),
    (2941798, 15), (2942095, 15), (2942145, 23), (2942364, 16), (2942896, 15), (2942986, 17), (2943216, 21), (2943696, 15),
    (2943714, 16), (2943765, 17), (2943823, 22), (2944089, 18), (2944525, 18), (2944641, 16), (2945061, 15), (2945196, 16),
    (2945812, 18), (2946214, 19), (2946622, 16), (2946816, 15), (2946990, 18), (2948400, 20), (2948401, 22), (2948656, 15),
    (2948670, 15), (2948671, 15), (2948805, 17), (2948806, 15), (2949003, 16), (2949004, 16), (2949237, 20), (2949249, 15),
    (2951310, 15), (2951919, 16), (2952730, 22), (2953372, 16), (2953543, 15), (2953675, 15), (2953693, 17), (2954107, 21),
    (2954566, 15), (2954826, 17), (2955367, 18), (2955730, 27), (2955865, 15), (2955888, 19), (2956131, 23), (2956293, 16),
    (2956294, 16), (2956791, 19), (2956864, 19), (2956918, 18), (2956933, 16), (2957674, 17), (2958295, 23), (2959012, 15),
    (2959023, 16), (2959507, 17), (2960172, 15), (2960463, 17), (2960793, 19), (2960856, 16), (2960968, 16), (2961049, 15),
    (2961445, 15), (2961481, 17), (2963019, 15), (2963154, 15), (2963173, 15), (2963398, 17), (2963908, 17), (2964114, 15),
    (2964208, 15), (2964307, 18), (2965681, 15), (2965816, 15), (2966259, 15), (2966394, 15), (2966500, 16), (2966544, 18),
    (2966575, 21), (2966673, 16), (2967355, 15), (2967417, 16), (2967759, 15), (2968339, 20), (2968492, 17), (2968687, 16),
    (2969010, 17), (2969211, 22), (2969913, 24), (2970270, 15), (2970469, 17), (2970526, 15), (2971414, 19), (2971687, 16),
    (2971710, 15), (2971846, 17), (2972062, 21), (2972146, 16), (2972569, 17), (2972728, 22), (2972872, 15), (2972874, 20),
    (2973106, 15), (2973234, 16), (2973585, 16), (2973790, 19), (2974033, 26), (2974684, 17), (2975049, 15), (2975050, 15),
    (2975247, 18), (2975296, 22), (2975421, 16), (2976052, 16), (2976150, 17), (2976222, 17), (2976358, 17), (2977866, 15),
    (2978005, 15), (2978560, 17), (2979261, 16), (2979427, 16), (2979532, 15), (2979621, 16), (2979741, 21), (2979786, 16),
    (2979984, 20), (2980362, 16), (2980917, 15), (2981047, 15), (2981973, 17), (2982042, 19), (2982046, 17), (2982108, 15),
    (2982537, 16), (2982613, 18), (2982702, 15), (2982754, 17), (2982856, 15), (2983161, 22), (2983177, 20), (2983662, 21),
    (2983990, 16), (2985448, 16), (2985870, 15), (2985942, 18), (2985985, 19), (2986480, 15), (2986821, 16), (2987019, 19),
    (2987878, 15), (2988534, 17), (2988603, 18), (2988801, 17), (2989263, 15), (2989587, 16), (2990151, 16), (2991529, 18),
    (2991829, 18), (2991852, 17), (2991937, 16), (2992446, 16), (2992557, 16), (2992977, 15), (2993463, 17), (2993548, 16),
    (2993557, 16), (2993598, 15), (2994007, 15), (2994169, 20), (2994283, 16), (2994439, 15), (2994499, 21), (2994969, 18),
    (2995104, 17), (2995299, 15), (2996434, 17), (2996514, 17), (2996919, 19), (2997027, 16), (2999118, 15), (2999226, 17),
    (2999316, 17), (2999542, 20), (2999605, 22), (2999764, 15), (3000334, 18), (3000568, 26), (3000730, 15), (3000811, 16),
    (3000847, 18), (3000889, 16), (3001492, 17), (3001629, 17), (3002221, 16), (3003273, 19), (3004581, 15), (3004824, 22),
    (3005775, 17), (3006163, 17), (3006190, 16), (3006234, 16), (3006325, 19), (3006406, 15), (3006895, 16), (3007450, 19),
    (3007561, 34), (3007705, 19), (3008053, 16), (3008128, 15), (3008623, 15), (3008793, 20), (3009027, 16), (3009325, 16),
    (3010555, 20), (3011094, 16), (3011095, 16), (3011287, 15), (3011886, 16), (3012021, 20), (3012129, 21), (3012592, 18),
    (3012664, 15), (3012967, 16), (3013200, 15), (3013615, 18), (3014508, 15), (3014914, 16), (3015172, 16), (3015252, 16),
    (3015516, 15), (3015967, 22), (3015982, 15), (3016314, 18), (3016846, 15), (3017829, 15), (3017946, 17), (3018072, 16),
    (3018169, 21), (3018304, 20), (3018556, 18), (3018582, 16), (3018799, 16), (3018898, 16), (3018909, 16), (3018987, 16),
    (3018988, 21), (3019152, 15), (3019225, 15), (3019231, 16), (3019512, 15), (3019717, 18), (3019959, 18), (3019960, 16),
    (3020017, 20), (3020079, 16), (3020113, 16), (3020248, 16), (3020530, 15), (3021069, 19), (3021175, 22), (3021256, 15),
    (3021339, 18), (3021474, 17), (3021475, 17), (3021903, 16), (3021904, 16), (3021979, 18), (3022041, 15), (3022203, 17),
    (3022204, 19), (3022474, 15), (3022554, 16), (3022623, 17), (3023028, 20), (3023680, 17), (3023815, 15), (3024865, 15),
    (3025057, 20), (3025443, 21), (3025444, 17), (3025549, 16), (3025587, 17), (3025792, 15), (3026008, 15), (3026268, 15),
    (3027388, 15), (3027600, 24), (3027735, 16), (3027736, 16), (3027952, 15), (3028953, 15), (3029008, 15), (3029115, 18),
    (3029319, 19), (3029818, 21), (3029845, 15), (3029917, 15), (3030651, 16), (3030736, 20), (3031111, 17), (3031186, 15),
    (3032283, 17), (3032806, 16), (3032829, 19), (3032883, 15), (3033558, 16), (3034534, 16), (3034863, 16), (3035214, 17),
    (3035242, 15), (3035665, 17), (3036252, 16), (3036603, 15), (3036727, 16), (3036802, 15), (3037377, 19), (3037456, 15),
    (3037512, 15), (3037608, 18), (3037737, 16), (3038257, 21), (3038373, 15), (3038715, 16), (3038914, 18), (3038916, 17),
    (3039033, 15), (3039283, 16), (3039643, 17), (3039934, 15), (3040012, 18), (3040096, 16), (3040255, 17), (3040939, 16),
    (3041074, 16), (3041496, 16), (3041662, 17), (3041886, 18), (3041968, 15), (3042040, 15), (3042199, 15), (3042364, 17),
    (3043288, 17), (3043363, 25), (3043407, 20), (3043504, 15), (3043585, 15), (3043773, 16), (3043947, 17), (3044398, 18),
    (3044548, 25), (3044584, 16), (3044668, 18), (3044736, 15), (3045126, 17), (3045226, 23), (3045231, 17), (3045475, 15),
    (3046149, 15), (3046203, 15), (3046356, 15), (3047106, 19), (3047742, 19), (3048564, 16), (3049650, 16), (3049651, 16),
    (3049654, 18), (3049968, 16), (3050928, 17), (3050985, 16), (3050986, 15), (3051229, 17), (3051606, 15), (3051868, 16),
    (3052090, 15), (3052108, 18), (3052606, 15), (3053053, 18), (3053134, 16), (3053548, 16), (3053667, 15), (3053739, 15),
    (3053844, 17), (3053979, 17), (3054018, 16), (3054028, 17), (3054523, 16), (3054753, 17), (3055671, 15), (3055753, 16),
    (3055978, 15), (3056286, 16), (3056725, 17), (3057003, 16), (3057141, 15), (3057420, 18), (3057426, 18), (3058167, 20),
    (3058677, 15), (3058878, 15), (3059542, 15), (3059614, 15), (3059802, 15), (3059931, 19), (3059937, 21), (3060370, 16),
    (3060714, 16), (3061065, 18), (3061632, 22), (3061920, 20), (3062739, 16), (3063159, 16), (3063294, 18), (3063424, 16),
    (3063873, 17), (3064267, 19), (3064351, 19), (3065131, 15), (3065944, 19), (3066421, 15), (3066457, 28), (3066804, 20),
    (3067672, 16), (3068247, 15), (3068875, 16), (3068928, 17), (3069300, 15), (3069408, 15), (3069859, 19), (3070471, 16),
    (3070584, 16), (3070785, 16), (3071044, 15), (3071386, 15), (3071487, 18), (3072114, 20), (3072172, 23), (3072216, 15),
    (3072280, 18), (3073330, 15), (3073981, 17), (3074773, 16), (3075004, 15), (3075115, 22), (3075159, 17), (3075240, 16),
    (3075246, 16), (3075898, 15), (3076281, 15), (3076393, 18), (3076420, 15), (3076743, 15), (3077038, 17), (3077172, 15),
    (3077739, 17), (3078201, 22), (3078280, 16), (3078336, 19), (3078399, 16), (3079161, 17), (3079263, 15), (3079296, 15),
    (3079876, 21), (3080029, 16), (3080037, 15), (3080262, 25), (3080305, 15), (3080461, 21), (3080524, 17), (3080836, 15),
    (3080997, 15), (3081090, 18), (3081169, 15), (3081523, 16), (3081565, 15), (3081870, 15), (3081915, 15), (3082050, 17),
    (3082729, 19), (3083277, 17), (3083763, 16), (3084366, 16), (3084717, 17), (3085210, 20), (3085824, 15), (3086140, 19),
    (3086181, 15), (3086544, 17), (3086586, 15), (3086833, 20), (3087216, 21), (3087343, 15), (3088038, 18), (3088362, 15),
    (3089808, 19), (3090231, 16), (3090232, 16), (3090235, 16), (3090397, 15), (3090798, 17), (3090970, 20), (3090972, 16),
    (3091054, 15), (3091081, 15), (3091170, 21), (3091296, 15), (3092013, 21), (3092014, 20), (3092782, 19), (3093012, 21),
    (3093384, 18), (3093453, 15), (3093519, 15), (3093591, 15), (3093714, 17), (3093912, 16), (3095443, 15), (3095455, 15),
    (3095776, 16), (3096076, 16), (3096346, 15), (3096507, 16), (3096561, 16), (3096958, 16), (3097075, 15), (3097314, 15),
    (3097488, 16), (3097584, 16), (3097629, 19), (3097642, 16), (3097764, 15), (3097765, 18), (3097884, 17), (3097963, 20),
    (3098019, 18), (3098665, 17), (3098691, 16), (3099015, 15), (3099475, 22), (3099988, 18), (3100809, 15), (3101259, 15),
    (3101413, 17), (3102088, 15), (3102634, 20), (3102813, 15), (3103311, 15), (3104356, 19), (3104649, 15), (3105136, 15),
    (3105198, 15), (3105507, 15), (3105540, 22), (3107208, 18), (3107497, 16), (3107650, 17), (3107694, 17), (3107739, 16),
    (3108045, 17), (3108564, 16), (3108700, 18), (3108762, 15), (3109017, 17), (3110194, 15), (3110301, 20), (3110350, 15),
    (3110644, 16), (3110737, 17), (3111139, 16), (3111142, 15), (3111366, 17), (3112030, 15), (3112102, 21), (3112716, 15),
    (3113104, 15), (3113136, 16), (3113326, 15), (3113347, 23), (3114328, 29), (3114675, 18), (3114882, 16), (3115017, 15),
    (3115027, 18), (3116758, 19), (3116971, 25), (3117042, 16), (3117090, 16), (3118207, 19), (3118216, 17), (3118239, 15),
    (3118348, 18), (3118513, 15), (3119292, 17), (3119395, 15), (3119511, 18), (3119908, 16), (3120228, 15), (3120681, 16),
    (3120861, 17), (3120912, 23), (3120969, 15), (3121038, 22), (3121042, 15), (3121371, 21), (3121372, 21), (3122101, 17),
    (3122496, 15), (3122631, 17), (3123145, 15), (3123361, 15), (3123828, 15), (3124279, 17), (3124935, 15), (3125659, 17),
    (3126151, 16), (3126891, 19), (3127531, 15), (3127924, 20), (3128349, 15), (3128383, 18), (3129034, 18), (3129240, 16),
    (3129526, 17), (3129633, 16), (3130519, 16), (3132399, 22), (3132514, 15), (3132606, 16), (3132877, 17), (3133030, 18),
    (3133165, 22), (3133278, 15), (3133282, 15), (3133516, 15), (3133629, 21), (3133857, 16), (3134053, 15), (3134412, 17),
    (3135352, 15), (3135442, 16), (3135618, 18), (3135792, 16), (3135870, 19), (3135927, 16), (3136024, 18), (3136198, 20),
    (3136252, 15), (3136324, 15), (3136483, 17), (3136845, 16), (3136995, 15), (3137454, 15), (3137698, 16), (3138115, 18),
    (3138592, 17), (3138925, 18), (3139086, 20), (3139167, 21), (3139380, 15), (3139510, 21), (3139726, 22), (3139816, 15),
    (3140166, 15), (3140218, 16), (3140641, 18), (3140652, 15), (3140653, 15), (3140725, 16), (3140769, 17), (3141055, 20),
    (3141355, 15), (3142003, 15), (3142026, 15), (3142828, 18), (3143106, 15), (3143151, 15), (3143406, 15), (3143685, 18),
    (3143820, 16), (3144259, 20), (3144483, 16), (3144771, 16), (3145186, 16), (3145486, 22), (3145536, 15), (3145593, 18),
    (3146358, 15), (3146446, 15), (3147016, 15), (3147060, 19), (3147156, 20), (3147213, 17), (3147214, 17), (3147615, 18),
    (3148015, 18), (3148032, 15), (3148561, 16), (3148834, 21), (3148875, 15), (3148992, 17), (3148993, 17), (3149145, 16),
    (3149274, 33), (3149847, 16), (3150019, 15), (3150246, 20), (3150345, 16), (3150732, 23), (3150748, 17), (3151471, 16),
    (3151633, 16), (3151747, 15), (3151831, 16), (3151963, 16), (3152259, 15), (3152532, 15), (3152695, 16), (3153168, 15),
    (3153297, 15), (3153898, 17), (3154086, 15), (3154504, 17), (3155125, 15), (3155475, 16), (3155556, 15), (3155727, 17),
    (3155841, 17), (3155842, 17), (3155881, 16), (3156034, 16), (3156124, 18), (3157068, 19), (3157092, 17), (3157093, 18),
    (3157714, 15), (3158352, 15), (3159120, 16), (3159189, 20), (3159255, 15), (3159522, 19), (3159760, 21), (3159849, 15),
    (3160656, 17), (3161574, 16), (3161871, 16), (3162325, 15), (3162360, 18), (3163017, 17), (3163089, 16), (3163132, 15),
    (3163329, 17), (3163330, 16), (3163654, 16), (3163942, 26), (3164103, 18), (3164556, 15), (3164869, 24), (3164907, 17),
    (3165592, 16), (3165816, 15), (3165840, 17), (3166662, 23), (3166699, 15), (3166965, 17), (3167356, 16), (3167614, 15),
    (3167698, 16), (3167752, 20), (3167811, 15), (3168400, 15), (3168559, 15), (3168976, 20), (3168999, 15), (3169084, 19),
    (3169477, 16), (3169558, 15), (3169812, 16), (3169936, 16), (3170056, 15), (3170631, 17), (3170982, 17), (3171079, 17),
    (3171430, 16), (3171837, 17), (3171879, 15), (3172077, 17), (3173295, 18), (3173377, 15), (3173431, 19), (3173530, 21),
    (3173581, 15), (3174094, 23), (3174174, 15), (3175239, 19), (3175587, 19), (3175633, 16), (3175807, 15), (3176020, 15),
    (3176211, 22), (3176373, 16), (3176617, 15), (3176685, 18), (3176776, 18), (3176911, 15), (3177397, 16), (3177562, 16),
    (3177711, 21), (3177715, 16), (3177747, 18), (3177793, 18), (3178560, 17), (3178639, 17), (3178746, 18), (3178812, 15),
    (3179092, 15), (3179251, 15), (3180142, 18), (3180330, 15), (3181069, 17), (3181680, 17), (3183007, 17), (3183336, 16),
    (3183337, 16), (3183381, 15), (3183709, 15), (3184596, 19), (3184597, 18), (3184708, 17), (3185001, 19), (3185005, 18),
    (3185199, 16), (3185200, 16), (3185568, 15), (3186174, 17), (3187309, 16), (3187431, 17), (3187435, 15), (3188083, 15),
    (3188115, 16), (3188242, 15), (3188434, 19), (3188569, 17), (3188575, 18), (3188812, 19), (3189078, 15), (3189468, 24),
    (3189585, 17), (3190314, 16), (3190387, 17), (3192084, 22), (3192489, 16), (3192706, 15), (3193129, 16), (3193338, 17),
    (3193344, 26), (3193534, 18), (3193614, 15), (3193749, 17), (3193857, 17), (3193992, 20), (3193993, 17), (3194401, 16),
    (3194407, 15), (3195093, 18), (3195243, 19), (3195247, 15), (3195301, 16), (3195532, 19), (3195946, 17), (3196044, 15),
    (3196045, 28), (3196056, 19), (3196434, 15), (3196435, 15), (3196659, 18), (3196875, 24), (3196971, 15), (3197164, 23),
    (3198486, 16), (3198487, 16), (3198538, 19), (3198621, 17), (3198622, 18), (3199062, 18), (3199350, 16), (3199968, 16),
    (3200022, 16), (3200103, 24), (3201049, 20), (3201052, 17), (3201075, 16), (3201375, 15), (3201861, 15), (3201877, 15),
    (3201961, 16), (3202012, 16), (3202204, 22), (3202590, 16), (3202941, 16), (3203334, 18), (3203415, 17), (3203725, 21),
    (3204235, 18), (3204535, 15), (3204570, 15), (3204964, 15), (3205099, 15), (3205930, 15), (3205974, 15), (3206155, 15),
    (3206838, 15), (3206979, 15), (3207064, 16), (3207189, 21), (3207883, 16), (3208195, 15), (3208323, 20), (3208341, 22),
    (3209059, 16), (3209332, 18), (3209430, 15), (3209781, 15), (3209797, 22), (3210202, 16), (3211012, 15), (3211689, 22),
    (3211744, 18), (3212002, 20), (3212217, 29), (3213090, 19), (3213399, 15), (3214090, 21), (3214755, 18), (3214930, 18),
    (3215520, 16), (3216034, 17), (3216142, 16), (3216180, 21), (3217401, 16), (3217402, 15), (3218170, 16), (3218305, 18),
    (3218898, 19), (3219033, 16), (3219034, 16), (3219993, 15), (3220510, 18), (3220645, 19), (3220651, 15), (3220911, 15),
    (3221731, 16), (3221734, 20), (3222046, 20), (3222138, 15), (3222184, 15), (3222243, 19), (3222273, 18), (3222274, 15),
    (3223215, 17), (3223918, 16), (3223956, 16), (3225090, 15), (3225136, 16), (3225594, 17), (3225657, 17), (3225837, 19),
    (3226339, 21), (3226347, 18), (3226801, 16), (3227724, 28), (3228024, 16), (3228133, 15), (3228399, 18), (3228535, 18),
    (3228934, 17), (3229113, 16), (3229302, 16), (3229885, 19), (3230050, 19), (3230635, 18), (3230956, 17), (3231165, 15),
    (3231175, 15), (3231450, 20), (3231495, 15), (3231580, 18), (3231855, 16), (3232579, 16), (3232630, 15), (3233082, 15),
    (3233125, 15), (3233359, 15), (3233557, 30), (3233638, 21), (3234438, 17), (3234567, 15), (3234573, 15), (3234693, 18),
    (3235260, 17), (3235269, 15), (3235314, 16), (3235582, 16), (3235620, 18), (3235717, 16), (3235824, 19), (3235825, 16),
    (3236355, 15), (3236625, 15), (3236626, 15), (3236760, 17), (3236761, 17), (3236796, 15), (3236949, 19), (3238590, 15),
    (3238959, 15), (3238960, 17), (3238987, 16), (3239041, 16), (3240118, 21), (3240441, 20), (3240603, 16), (3241417, 19),
    (3241971, 17), (3242061, 18), (3242106, 15), (3242143, 15), (3242278, 15), (3243915, 16), (3243916, 16), (3244482, 18),
    (3245223, 16), (3245571, 15), (3246031, 16), (3246358, 15), (3246543, 15), (3246555, 16), (3247291, 15), (3247560, 15),
    (3247618, 17), (3247689, 19), (3247696, 17), (3248059, 15), (3248191, 15), (3248218, 19), (3248262, 16), (3248325, 17),
    (3248434, 15), (3248787, 16), (3248920, 20), (3248938, 17), (3248985, 15), (3249427, 15), (3249436, 15), (3250885, 21),
    (3251128, 17), (3251353, 15), (3251448, 17), (3251614, 18), (3251955, 15), (3252162, 16), (3252583, 15), (3253567, 15),
    (3254185, 21), (3254778, 17), (3254943, 19), (3255105, 15), (3255183, 16), (3255348, 20), (3255417, 21), (3255924, 17),
    (3255988, 16), (3256038, 16), (3256101, 15), (3257176, 20), (3257535, 15), (3257536, 17), (3257604, 19), (3257608, 20),
    (3257670, 17), (3257671, 16), (3258099, 16), (3258264, 24), (3258739, 15), (3258823, 19), (3259210, 23), (3259359, 19),
    (3259552, 15), (3259873, 15), (3260098, 16), (3260830, 18), (3260857, 24), (3261504, 17), (3261547, 21), (3261789, 15),
    (3261990, 17), (3262068, 16), (3262600, 16), (3262774, 15), (3263251, 18), (3263322, 19), (3263328, 17), (3263445, 17),
    (3263796, 18), (3263931, 16), (3263980, 16), (3264229, 20), (3264300, 15), (3264456, 15), (3264490, 17), (3266685, 17),
    (3266689, 17), (3266847, 16), (3266955, 24), (3267379, 15), (3268228, 15), (3268351, 17), (3269002, 17), (3269035, 15),
    (3269569, 18), (3269731, 18), (3269754, 16), (3270160, 17), (3270294, 18), (3270295, 18), (3270357, 18), (3270630, 18),
    (3270730, 15), (3270790, 19), (3271297, 18), (3271603, 19), (3273223, 17), (3273493, 15), (3274105, 15), (3274635, 15),
    (3274878, 15), (3275031, 17), (3275235, 20), (3275596, 15), (3276162, 17), (3277218, 15), (3277219, 15), (3277287, 18),
    (3277291, 15), (3277353, 22), (3277354, 15), (3277620, 16), (3277782, 15), (3277956, 18), (3277999, 16), (3278082, 16),
    (3278907, 16), (3280095, 16), (3280096, 17), (3280288, 16), (3280386, 15), (3280540, 20), (3280737, 19), (3280936, 19),
    (3281115, 17), (3281233, 18), (3281322, 15), (3282066, 15), (3282283, 18), (3283012, 16), (3283123, 17), (3283912, 15),
    (3283914, 16), (3284532, 17), (3284643, 17), (3284797, 15), (3285192, 15), (3285846, 17), (3285847, 19), (3286164, 15),
    (3286830, 20), (3286849, 17), (3287073, 16), (3287124, 15), (3287575, 15), (3287884, 16), (3287910, 15), (3287983, 21),
    (3288034, 17), (3288222, 16), (3288226, 17), (3288708, 15), (3288843, 16), (3288844, 15), (3289099, 15), (3289252, 16),
    (3289414, 16), (3290499, 15), (3290904, 15), (3290905, 15), (3291042, 15), (3291393, 16), (3291402, 15), (3291759, 15),
    (3292131, 15), (3292164, 17), (3292174, 17), (3292272, 15), (3293199, 15), (3293685, 15), (3293742, 15), (3294118, 16),
    (3294136, 18), (3294471, 17), (3294472, 15), (3294631, 17), (3295641, 15), (3295660, 15), (3295776, 16), (3297828, 15),
    (3297990, 17), (3298116, 15), (3298383, 19), (3298753, 19), (3298819, 15), (3299652, 15), (3299971, 17), (3300292, 17),
    (3301149, 22), (3301426, 15), (3301830, 16), (3301884, 15), (3302406, 15), (3302811, 23), (3303856, 16), (3304038, 15),
    (3305071, 17), (3305080, 18), (3305604, 21), (3306043, 18), (3306181, 15), (3306378, 16), (3306673, 16), (3307483, 16),
    (3307566, 17), (3307972, 17), (3308310, 15), (3308445, 17), (3308644, 17), (3308797, 17), (3308860, 17), (3308932, 15),
    (3309295, 17), (3309546, 15), (3309688, 15), (3310663, 17), (3311158, 16), (3311968, 15), (3312364, 18), (3312499, 18),
    (3312939, 22), (3313341, 21), (3314757, 17), (3315046, 19), (3315343, 20), (3315421, 15), (3316233, 16), (3316314, 18),
    (3316527, 21), (3316873, 15), (3317160, 17), (3317224, 15), (3317448, 15), (3317449, 15), (3317530, 16), (3317799, 15),
    (3317800, 15), (3317872, 16), (3317916, 18), (3318259, 15), (3318714, 17), (3318969, 18), (3319879, 16), (3320253, 21),
    (3320688, 15), (3320689, 15), (3321406, 21), (3321490, 15), (3321513, 19), (3322333, 16), (3322648, 17), (3322740, 17),
    (3322783, 17), (3322794, 17), (3323412, 17), (3323593, 17), (3324429, 16), (3324564, 18), (3324762, 15), (3324979, 26),
    (3325179, 16), (3326439, 15), (3326440, 15), (3327430, 15), (3327528, 18), (3327895, 27), (3328084, 15), (3328618, 15),
    (3328780, 15), (3329055, 15), (3329707, 19), (3330487, 17), (3330883, 16), (3330910, 15), (3331558, 15), (3331773, 16),
    (3332272, 15), (3332622, 22), (3332853, 17), (3332992, 16), (3333082, 17), (3333510, 15), (3333618, 18), (3333780, 15),
    (3334080, 17), (3334240, 18), (3334278, 19), (3334528, 16), (3335257, 15), (3335364, 18), (3336741, 19), (3337599, 15),
    (3337606, 16), (3337929, 18), (3338301, 15), (3338833, 16), (3339018, 15), (3339507, 16), (3339742, 18), (3339793, 16),
    (3339913, 15), (3340072, 21), (3340341, 15), (3340386, 15), (3340552, 17), (3340720, 16), (3340792, 15), (3341332, 17),
    (3341703, 18), (3342477, 21), (3342585, 15), (3342712, 15), (3342745, 17), (3342880, 18), (3343095, 16), (3343581, 17),
    (3344170, 18), (3344662, 15), (3344845, 15), (3345664, 20), (3345822, 25), (3345898, 23), (3346203, 15), (3346347, 23),
    (3346542, 21), (3346705, 17), (3346740, 18), (3347113, 15), (3347203, 15), (3347337, 18), (3347842, 17), (3348793, 15),
    (3348891, 18), (3349263, 15), (3349332, 16), (3349398, 15), (3350091, 18), (3350578, 23), (3350677, 15), (3350721, 16),
    (3350802, 15), (3350998, 15), (3353167, 15), (3353412, 15), (3354435, 17), (3354516, 15), (3354628, 15), (3354709, 21),
    (3354825, 16), (3354940, 15), (3355047, 17), (3355488, 20), (3355615, 15), (3355824, 15), (3355959, 17), (3356104, 20),
    (3356352, 17), (3356398, 22), (3356559, 17), (3357108, 20), (3357234, 15), (3357289, 23), (3357477, 19), (3357868, 16),
    (3358875, 20), (3358947, 24), (3359155, 17), (3359755, 18), (3360279, 16), (3360297, 15), (3360856, 19), (3361702, 17),
    (3361783, 18), (3361999, 15), (3362149, 17), (3362211, 15), (3362592, 17), (3362715, 16), (3362959, 19), (3363087, 15),
    (3363600, 15), (3363669, 25), (3364429, 16), (3364578, 15), (3364641, 17), (3364896, 16), (3365262, 15), (3365722, 17),
    (3365794, 16), (3365797, 15), (3365886, 20), (3366073, 17), (3366180, 20), (3366315, 17), (3366631, 16), (3366885, 15),
    (3367417, 15), (3367461, 16), (3368169, 18), (3368416, 17), (3368575, 21), (3369231, 18), (3369474, 15), (3369636, 15),
    (3370207, 15), (3370260, 16), (3370261, 16), (3370360, 17), (3370491, 15), (3371419, 17), (3371526, 23), (3372066, 17),
    (3372312, 18), (3372679, 25), (3373446, 15), (3373447, 16), (3373650, 15), (3374392, 15), (3375363, 16), (3376242, 19),
    (3376516, 15), (3376560, 17), (3376848, 20), (3376975, 20), (3377160, 19), (3377295, 15), (3377763, 22), (3378115, 15),
    (3378522, 15), (3379008, 15), (3379009, 16), (3379108, 15), (3379347, 20), (3380166, 17), (3380967, 18), (3381102, 15),
    (3381349, 16), (3381382, 22), (3381426, 16), (3381466, 15), (3381696, 15), (3381831, 17), (3381835, 15), (3381951, 17),
    (3383059, 16), (3384127, 21), (3384139, 16), (3384532, 22), (3384783, 16), (3385083, 15), (3385470, 15), (3385489, 16),
    (3385539, 25), (3385597, 19), (3385642, 17), (3386071, 16), (3386206, 16), (3386479, 15), (3386944, 16), (3387258, 15),
    (3387259, 15), (3388257, 15), (3388639, 17), (3388698, 16), (3388836, 16), (3389149, 17), (3389536, 20), (3389959, 18),
    (3390282, 19), (3390589, 16), (3391497, 18), (3391614, 18), (3391671, 22), (3392073, 17), (3392131, 15), (3392281, 16),
    (3392604, 22), (3392874, 15), (3392875, 15), (3393009, 20), (3393010, 15), (3393046, 15), (3393208, 15), (3393288, 16),
    (3393289, 16), (3394390, 16), (3395233, 16), (3395452, 16), (3396334, 15), (3397770, 15), (3397879, 22), (3397882, 21),
    (3398058, 18), (3398791, 17), (3399331, 18), (3399742, 15), (3399769, 16), (3400299, 19), (3400785, 15), (3401103, 15),
    (3401526, 15), (3401794, 19), (3401929, 16), (3402237, 18), (3402283, 23), (3402804, 15), (3402984, 18), (3403539, 18),
    (3403809, 15), (3404262, 15), (3404713, 18), (3404928, 15), (3405195, 15), (3405523, 16), (3405546, 15), (3405655, 16),
    (3405681, 15), (3405682, 17), (3406081, 15), (3406125, 15), (3406725, 17), (3406891, 18), (3406900, 17), (3407347, 20),
    (3408075, 15), (3408103, 15), (3408138, 16), (3408592, 15), (3408705, 20), (3408844, 15), (3409248, 20), (3410127, 17),
    (3410580, 16), (3411432, 16), (3412234, 17), (3412287, 15), (3412407, 21), (3412453, 15), (3412659, 18), (3412729, 16),
    (3412885, 16), (3413989, 15), (3414225, 17), (3414972, 15), (3415008, 18), (3415359, 15), (3415401, 20), (3415447, 18),
    (3415473, 19), (3415926, 15), (3416107, 19), (3416214, 18), (3416215, 18), (3416287, 20), (3417718, 16), (3417996, 16),
    (3418069, 21), (3418606, 18), (3418977, 17), (3419203, 15), (3419247, 21), (3419346, 19), (3419749, 15), (3420504, 15),
    (3420832, 15), (3421063, 15), (3421471, 15), (3421560, 15), (3422289, 21), (3422313, 23), (3422541, 18), (3423351, 23),
    (3423478, 15), (3423628, 15), (3424437, 20), (3424476, 15), (3424708, 22), (3424842, 16), (3424935, 20), (3425008, 16),
    (3425764, 16), (3426067, 16), (3426085, 16), (3426132, 18), (3426499, 15), (3426510, 16), (3426880, 16), (3427030, 15),
    (3427624, 16), (3427759, 17), (3428410, 15), (3428515, 16), (3428527, 16), (3428686, 15), (3428859, 16), (3428874, 17),
    (3429102, 23), (3429298, 16), (3429730, 17), (3429945, 19), (3430188, 20), (3430192, 15), (3430468, 17), (3430702, 17),
    (3430863, 18), (3431037, 15), (3431361, 15), (3431407, 18), (3431466, 15), (3431596, 18), (3431647, 15), (3432018, 16),
    (3432033, 18), (3432090, 16), (3432195, 20), (3432331, 15), (3433060, 15), (3433071, 15), (3433167, 16), (3433422, 19),
    (3433908, 15), (3434331, 15), (3434347, 17), (3434518, 18), (3434625, 16), (3434655, 18), (3434691, 15), (3435042, 16),
    (3435247, 15), (3435700, 17), (3435790, 16), (3435817, 19), (3435871, 15), (3435966, 15), (3437023, 18), (3437158, 16),
    (3437571, 16), (3438057, 19), (3438058, 19), (3438085, 17), (3438351, 16), (3438559, 15), (3439137, 16), (3439432, 18),
    (3440398, 17), (3440515, 17), (3440781, 23), (3440838, 19), (3440892, 19), (3441000, 22), (3442261, 18), (3442296, 16),
    (3442585, 18), (3442860, 15), (3442861, 15), (3443188, 17), (3443836, 18), (3444120, 18), (3444132, 16), (3444168, 21),
    (3444237, 15), (3444238, 15), (3444390, 15), (3444529, 16), (3445039, 18), (3445092, 15), (3445255, 18), (3445264, 19),
    (3445363, 21), (3445464, 15), (3445498, 18), (3445686, 16), (3446182, 15), (3446226, 15), (3446425, 19), (3446544, 21),
    (3446794, 15), (3447153, 15), (3447306, 15), (3447307, 18), (3447442, 17), (3447504, 17), (3447777, 16), (3447885, 15),
    (3447937, 17), (3448444, 21), (3448981, 16), (3449638, 23), (3449656, 24), (3450258, 16), (3450397, 15), (3450799, 20),
    (3451122, 24), (3452014, 15), (3452025, 18), (3452059, 15), (3452095, 15), (3452382, 15), (3452743, 15), (3452754, 15),
    (3452985, 16), (3452986, 15), (3453903, 19), (3454417, 20), (3454434, 15), (3454501, 15), (3454767, 15), (3455146, 19),
    (3455383, 17), (3455523, 15), (3455542, 17), (3455704, 17), (3455707, 21), (3456040, 20), (3456217, 17), (3456495, 17),
    (3456750, 16), (3457084, 17), (3457605, 15), (3457660, 18), (3457768, 15), (3458079, 20), (3458083, 20), (3458377, 17),
    (3458872, 16), (3459187, 18), (3459801, 21), (3460270, 15), (3460449, 15), (3460683, 18), (3461061, 18), (3461790, 16),
    (3461809, 17), (3461988, 16), (3462033, 17), (3462345, 15), (3462858, 15), (3463515, 15), (3463645, 16), (3463921, 15),
    (3463996, 15), (3464220, 17), (3464301, 21), (3464328, 19), (3464572, 15), (3465057, 15), (3465058, 21), (3465174, 17),
    (3465435, 21), (3465451, 17), (3465660, 17), (3466261, 16), (3466675, 18), (3467152, 19), (3467754, 17), (3467776, 23),
    (3468540, 19), (3468549, 17), (3468900, 15), (3469278, 17), (3469419, 19), (3469420, 17), (3469558, 16), (3470323, 15),
    (3470481, 21), (3470482, 17), (3470781, 15), (3470832, 16), (3470889, 15), (3471094, 16), (3471384, 15), (3471619, 15),
    (3471742, 16), (3471778, 22), (3471942, 17), (3472020, 16), (3472221, 15), (3472788, 18), (3472885, 15), (3473536, 16),
    (3474427, 19), (3475575, 23), (3475966, 15), (3476082, 18), (3476386, 31), (3476637, 19), (3476767, 16), (3476925, 15),
    (3476926, 17), (3477118, 17), (3477253, 16), (3477655, 20), (3478122, 15), (3478431, 16), (3478555, 18), (3478581, 15),
    (3478582, 15), (3478717, 20), (3479031, 16), (3479229, 15), (3479841, 15), (3479842, 15), (3480112, 16), (3480246, 16),
    (3480309, 18), (3480445, 16), (3480678, 15), (3480690, 15), (3480813, 18), (3481003, 22), (3481338, 15), (3481717, 15),
    (3482271, 17), (3482400, 19), (3482676, 16), (3483360, 15), (3483534, 15), (3483679, 15), (3484713, 21), (3485359, 17),
    (3485548, 15), (3485929, 17), (3486007, 23), (3487171, 15), (3487329, 16), (3487734, 15), (3487735, 15), (3488151, 23),
    (3488232, 19), (3488305, 17), (3488374, 15), (3488502, 16), (3488859, 16), (3489115, 15), (3489241, 16), (3489736, 18),
    (3489912, 21), (3490488, 15), (3490948, 15), (3491139, 19), (3491289, 16), (3491290, 16), (3491613, 18), (3491742, 22),
    (3492184, 17), (3492490, 17), (3492886, 19), (3493704, 16), (3493885, 17), (3494307, 15), (3495649, 17), (3496116, 15),
    (3497122, 16), (3497134, 15), (3497257, 20), (3497338, 17), (3497941, 15), (3498060, 22), (3498184, 18), (3498400, 16),
    (3498660, 29), (3499236, 16), (3499933, 15), (3500128, 16), (3500344, 16), (3501450, 17), (3501967, 17), (3502224, 17),
    (3503151, 19), (3503287, 15), (3503439, 15), (3503503, 15), (3503568, 15), (3503574, 18), (3503586, 15), (3503587, 15),
    (3503637, 15), (3503694, 15), (3504010, 16), (3504540, 18), (3505231, 15), (3505474, 19), (3506125, 15), (3506491, 19),
    (3506727, 19), (3506737, 16), (3506826, 15), (3506862, 17), (3507327, 20), (3507462, 19), (3507606, 15), (3507634, 16),
    (3507834, 15), (3508335, 17), (3509329, 15), (3509712, 15), (3510000, 15), (3510001, 15), (3510021, 15), (3510129, 20),
    (3510868, 15), (3511182, 17), (3512358, 21), (3512646, 18), (3512647, 21), (3512818, 17), (3513978, 15), (3514279, 20),
    (3514297, 16), (3514360, 18), (3514618, 16), (3515089, 18), (3515103, 15), (3515238, 18), (3515431, 15), (3515448, 16),
    (3515680, 15), (3515896, 16), (3516709, 15), (3516817, 18), (3516889, 17), (3516940, 15), (3516976, 18), (3516979, 17),
    (3517083, 25), (3517219, 17), (3517488, 23), (3517519, 16), (3517867, 16), (3517921, 18), (3517939, 19), (3517992, 15),
    (3518262, 18), (3518460, 15), (3518595, 15), (3519201, 15), (3520110, 15), (3521592, 22), (3522556, 16), (3522564, 17),
    (3522969, 15), (3522970, 15), (3523180, 15), (3523270, 20), (3523494, 17), (3523537, 16), (3523693, 15), (3523998, 16),
    (3524106, 19), (3524260, 18), (3524904, 17), (3524989, 17), (3525039, 16), (3525724, 16), (3525885, 15), (3525940, 15),
    (3526420, 16), (3526479, 16), (3526740, 17), (3527238, 16), (3527346, 16), (3527589, 16), (3527868, 24), (3527875, 16),
    (3530505, 19), (3530790, 15), (3530991, 15), (3531046, 17), (3531600, 16), (3531775, 15), (3531870, 19), (3531871, 18),
    (3531972, 16), (3532005, 15), (3532006, 17), (3532009, 16), (3532171, 16), (3532194, 17), (3532252, 15), (3532288, 17),
    (3532501, 17), (3532762, 18), (3533040, 16), (3533070, 18), (3533476, 25), (3533799, 16), (3534579, 15), (3535015, 18),
    (3535444, 30), (3535839, 17), (3536302, 15), (3536659, 15), (3536743, 16), (3537216, 15), (3537351, 16), (3537426, 15),
    (3537523, 17), (3537604, 15), (3537631, 15), (3537766, 15), (3539002, 16), (3539007, 17), (3539146, 15), (3539196, 25),
    (3539295, 15), (3539296, 19), (3539658, 17), (3540411, 16), (3540747, 18), (3540816, 20), (3541788, 18), (3542043, 20),
    (3542251, 16), (3542536, 19), (3542805, 16), (3543177, 15), (3543220, 18), (3543436, 18), (3543507, 28), (3543762, 16),
    (3543778, 15), (3544032, 15), (3544033, 17), (3544105, 16), (3544408, 15), (3544641, 18), (3544672, 16), (3546220, 16),
    (3546292, 18), (3546355, 15), (3546486, 16), (3546693, 15), (3546957, 15), (3547281, 18), (3547354, 15), (3547407, 17),
    (3547408, 17), (3549213, 16), (3549502, 18), (3549610, 18), (3550293, 15), (3550339, 15), (3550594, 17), (3550666, 16),
    (3550672, 15), (3551169, 16), (3551458, 18), (3551520, 20), (3551539, 15), (3551655, 16), (3551935, 22), (3551971, 19),
    (3552697, 17), (3552849, 15), (3553344, 15), (3553356, 15), (3553707, 21), (3553968, 15), (3554316, 16), (3554397, 17),
    (3554398, 15), (3554698, 15), (3555127, 15), (3556102, 22), (3556299, 16), (3556498, 16), (3556677, 18), (3557028, 20),
    (3557233, 17), (3557235, 17), (3557313, 17), (3557449, 18), (3557686, 15), (3558285, 15), (3558532, 17), (3558573, 15),
    (3558690, 19), (3558829, 16), (3558843, 21), (3558864, 16), (3558982, 16), (3559393, 17), (3559545, 16), (3560206, 21),
    (3560394, 15), (3560430, 16), (3560754, 17), (3560760, 17), (3561016, 15), (3561259, 18), (3561286, 17), (3561358, 17),
    (3561483, 24), (3561904, 16), (3561930, 17), (3562092, 15), (3562177, 15), (3562624, 16), (3562635, 18), (3562636, 26),
    (3562743, 17), (3562789, 16), (3563218, 15), (3563446, 17), (3564406, 16), (3564999, 15), (3565786, 15), (3566683, 21),
    (3567106, 15), (3568168, 16), (3568243, 19), (3568953, 15), (3569184, 17), (3569698, 16), (3570022, 19), (3570355, 15),
    (3570480, 16), (3571375, 23), (3571537, 21), (3571696, 17), (3572001, 16), (3572380, 16), (3573039, 15), (3573103, 17),
    (3573481, 17), (3573552, 18), (3573621, 21), (3574315, 19), (3574593, 16), (3574729, 15), (3574804, 16), (3574848, 24),
    (3574917, 17), (3574945, 17), (3575026, 17), (3575214, 15), (3575340, 20), (3575341, 20), (3575388, 16), (3575533, 15),
    (3575839, 15), (3575989, 15), (3576025, 16), (3576132, 16), (3576754, 15), (3576916, 16), (3578547, 23), (3578673, 15),
    (3579093, 15), (3579291, 17), (3579600, 19), (3579888, 22), (3579889, 19), (3580005, 21), (3580239, 15), (3580686, 15),
    (3581091, 15), (3581092, 15), (3581095, 16), (3581587, 15), (3582075, 15), (3582318, 19), (3582319, 17), (3582426, 16),
    (3582427, 18), (3582670, 19), (3583047, 15), (3583371, 15), (3583407, 20), (3583531, 17), (3583872, 19), (3584047, 16),
    (3584359, 15), (3584494, 15), (3584934, 17), (3585315, 22), (3585718, 18), (3585789, 18), (3585964, 16), (3587067, 15),
    (3587376, 17), (3587419, 21), (3588879, 17), (3588987, 17), (3589563, 20), (3590028, 19), (3590095, 16), (3590254, 15),
    (3590319, 15), (3590608, 18), (3590712, 16), (3591055, 18), (3591058, 15), (3591379, 19), (3591811, 15), (3591982, 17),
    (3592884, 17), (3593362, 30), (3593434, 15), (3594865, 17), (3595143, 17), (3595314, 17), (3595708, 15), (3596124, 17),
    (3596161, 16), (3596265, 15), (3596355, 18), (3596394, 16), (3596493, 26), (3596572, 16), (3597075, 16), (3597129, 19),
    (3597385, 18), (3597651, 16), (3599113, 16), (3600316, 17), (3600775, 17), (3601045, 15), (3601566, 15), (3601623, 15),
    (3601912, 18), (3601989, 15), (3602082, 16), (3602485, 16), (3602827, 16), (3602928, 18), (3603081, 19), (3603555, 16),
    (3604771, 18), (3604863, 15), (3604933, 18), (3605557, 17), (3605662, 15), (3605742, 15), (3606214, 16), (3606445, 16),
    (3606456, 19), (3606600, 16), (3606681, 18), (3607200, 15), (3607336, 17), (3607339, 17), (3607722, 18), (3607861, 22),
    (3608508, 15), (3608794, 16), (3609165, 15), (3609289, 20), (3609477, 16), (3609478, 15), (3609840, 24), (3609937, 24),
    (3610291, 15), (3610395, 15), (3610603, 19), (3610738, 15), (3611055, 20), (3611470, 18), (3611586, 19), (3611665, 18),
    (3611703, 16), (3611838, 17), (3611881, 16), (3611965, 20), (3612189, 17), (3612277, 17), (3612610, 16), (3612937, 19),
    (3612964, 16), (3613006, 18), (3613017, 22), (3613518, 23), (3614170, 28), (3615547, 18), (3615807, 17), (3616114, 15),
    (3616158, 16), (3616651, 15), (3616677, 17), (3616875, 21), (3617893, 16), (3618039, 16), (3618090, 21), (3618147, 21),
    (3618225, 16), (3618274, 16), (3618657, 15), (3619273, 15), (3619408, 18), (3619674, 15), (3620308, 17), (3620335, 19),
    (3621279, 20), (3621315, 15), (3621385, 15), (3621673, 17), (3621676, 18), (3622411, 17), (3622737, 15), (3623319, 16),
    (3623455, 16), (3623691, 15), (3624048, 15), (3624139, 16), (3624300, 16), (3624825, 20), (3627018, 18), (3627433, 18),
    (3627946, 19), (3627948, 16), (3628002, 16), (3628237, 15), (3628399, 15), (3628972, 19), (3629083, 16), (3629205, 16),
    (3629206, 26), (3629460, 17), (3630106, 18), (3630609, 21), (3632689, 17), (3632716, 22), (3632854, 15), (3633048, 22),
    (3633174, 16), (3633853, 16), (3633988, 15), (3634437, 18), (3634680, 20), (3634888, 23), (3635631, 16), (3636046, 18),
    (3636334, 15), (3636577, 19), (3636846, 17), (3637830, 16), (3639288, 16), (3639415, 15), (3639492, 16), (3640792, 19),
    (3641124, 19), (3641418, 15), (3641448, 21), (3641719, 15), (3641742, 16), (3641787, 22), (3641791, 16), (3641877, 15),
    (3641985, 15), (3642085, 17), (3642321, 24), (3642582, 16), (3642583, 16), (3642598, 15), (3643023, 15), (3643374, 16),
    (3643471, 17), (3643624, 22), (3643822, 19), (3644136, 15), (3644157, 15), (3644364, 15), (3644545, 16), (3644577, 15),
    (3644767, 17), (3645013, 23), (3645243, 19), (3645336, 15), (3646047, 17), (3646161, 20), (3646170, 16), (3647215, 15),
    (3647493, 15), (3647781, 16), (3648412, 18), (3649060, 19), (3649789, 15), (3650032, 15), (3650070, 15), (3650427, 15),
    (3650836, 16), (3651669, 16), (3651804, 20), (3651897, 15), (3652302, 26), (3652479, 16), (3652534, 15), (3652722, 22),
    (3654802, 20), (3655443, 15), (3655578, 15), (3655729, 15), (3656101, 19), (3657258, 17), (3657456, 18), (3657591, 16),
    (3657592, 16), (3657837, 15), (3657960, 15), (3658485, 15), (3658972, 16), (3659547, 19), (3659790, 15), (3659823, 17),
    (3659824, 16), (3660672, 20), (3660967, 15), (3661032, 18), (3661425, 15), (3661560, 15), (3661561, 15), (3663414, 15),
    (3663912, 16), (3664228, 17), (3664318, 15), (3664471, 16), (3664584, 18), (3664957, 16), (3665070, 15), (3665098, 19),
    (3665263, 17), (3666883, 16), (3666910, 16), (3667311, 16), (3667528, 16), (3667603, 18), (3667765, 16), (3667792, 16),
    (3667924, 15), (3668229, 17), (3668895, 16), (3669381, 19), (3669651, 15), (3669786, 16), (3670033, 16), (3670366, 17),
    (3670519, 15), (3670752, 20), (3670851, 18), (3670951, 16), (3671167, 15), (3671257, 16), (3671607, 15), (3671985, 24),
    (3672166, 25), (3672796, 16), (3674269, 15), (3674353, 16), (3674592, 21), (3674847, 15), (3674856, 17), (3675132, 15),
    (3675261, 20), (3676005, 17), (3676212, 15), (3676347, 17), (3676627, 16), (3676665, 16), (3676941, 17), (3677088, 16),
    (3677323, 15), (3677356, 17), (3677491, 18), (3677598, 18), (3677799, 15), (3677833, 17), (3678249, 15), (3678366, 20),
    (3678501, 16), (3678547, 17), (3678655, 20), (3678781, 18), (3679230, 18), (3680433, 15), (3680434, 15), (3680784, 18),
    (3681288, 15), (3681786, 16), (3682189, 15), (3682594, 15), (3682912, 15), (3683074, 15), (3683188, 19), (3683272, 15),
    (3683404, 16), (3683637, 19), (3683700, 18), (3683835, 18), (3684204, 17), (3684981, 16), (3685527, 21), (3685933, 17),
    (3685945, 19), (3686142, 19), (3686454, 15), (3686566, 20), (3686742, 15), (3686859, 22), (3686997, 15), (3687211, 15),
    (3687448, 27), (3687565, 23), (3687804, 15), (3687849, 16), (3688074, 15), (3688132, 15), (3688209, 16), (3688329, 15),
    (3688509, 17), (3688534, 20), (3689181, 16), (3690696, 15), (3690963, 15), (3691893, 18), (3693015, 23), (3693043, 20),
    (3694080, 16), (3694123, 17), (3694458, 17), (3694765, 20), (3695095, 16), (3695383, 15), (3695544, 16), (3696310, 15),
    (3696771, 20), (3696879, 15), (3697033, 22), (3697255, 15), (3698140, 16), (3698784, 16), (3698797, 16), (3699139, 15),
    (3700417, 17), (3700497, 15), (3700840, 17), (3701469, 16), (3701569, 16), (3701631, 16), (3701632, 15), (3701694, 18),
    (3701970, 16), (3702277, 19), (3702871, 16), (3703320, 16), (3703383, 15), (3704493, 18), (3704818, 17), (3705022, 16),
    (3705096, 18), (3705102, 15), (3705535, 15), (3706030, 19), (3707028, 15), (3707248, 17), (3707698, 17), (3707814, 16),
    (3707937, 20), (3708012, 17), (3708058, 18), (3708138, 15), (3708217, 15), (3709003, 15), (3709018, 15), (3709156, 15),
    (3709234, 18), (3709782, 17), (3710118, 17), (3710217, 18), (3710533, 17), (3710692, 19), (3711333, 16), (3711379, 19),
    (3711402, 16), (3711433, 16), (3711583, 15), (3711726, 21), (3712510, 15), (3712591, 17), (3713121, 15), (3713241, 16),
    (3713635, 16), (3713809, 17), (3713890, 17), (3714535, 18), (3714591, 15), (3714670, 18), (3714769, 15), (3714777, 15),
    (3714778, 15), (3715960, 16), (3716149, 15), (3716805, 17), (3716886, 20), (3717558, 15), (3718021, 17), (3718876, 19),
    (3719398, 18), (3719524, 17), (3719664, 16), (3719682, 15), (3719683, 19), (3720087, 27), (3720180, 16), (3720583, 16),
    (3720717, 18), (3723367, 20), (3723768, 15), (3724104, 19), (3724147, 17), (3724428, 18), (3724975, 15), (3725055, 19),
    (3725190, 16), (3725433, 15), (3725707, 16), (3725842, 17), (3726514, 16), (3726534, 22), (3726606, 16), (3726684, 15),
    (3726688, 17), (3726711, 19), (3726742, 15), (3727170, 16), (3727440, 16), (3727485, 20), (3727486, 16), (3727876, 16),
    (3728100, 20), (3728188, 15), (3728412, 17), (3728547, 20), (3728605, 17), (3728667, 15), (3729592, 15), (3729684, 15),
    (3729927, 16), (3730216, 18), (3730306, 15), (3730375, 17), (3730945, 16), (3731034, 20), (3731104, 20), (3731211, 17),
    (3731845, 15), (3732490, 15), (3732493, 15), (3733446, 21), (3733645, 15), (3733804, 17), (3733824, 25), (3734310, 16),
    (3735054, 16), (3735261, 15), (3735363, 15), (3735679, 16), (3735976, 23), (3736245, 16), (3736405, 16), (3736540, 16),
    (3736936, 17), (3737371, 18), (3737541, 15), (3737550, 16), (3737704, 15), (3738505, 22), (3739324, 15), (3739377, 15),
    (3739890, 16), (3740500, 15), (3740608, 18), (3740620, 15), (3740773, 15), (3740871, 15), (3740931, 15), (3741222, 15),
    (3741471, 17), (3741643, 16), (3742039, 17), (3742551, 18), (3742552, 21), (3742992, 17), (3743182, 17), (3743185, 17),
    (3743658, 16), (3743802, 26), (3744388, 16), (3744531, 15), (3744576, 19), (3745885, 15), (3746332, 17), (3746371, 15),
    (3747064, 15), (3747621, 16), (3747627, 17), (3747988, 18), (3748842, 17), (3748843, 17), (3749148, 15), (3750084, 15),
    (3750186, 16), (3750474, 16), (3750493, 15), (3750699, 17), (3750768, 17), (3751740, 15), (3751951, 15), (3751995, 16),
    (3752086, 15), (3752092, 16), (3752329, 15), (3752488, 15), (3752680, 20), (3752932, 16), (3753172, 16), (3753324, 22),
    (3753328, 20), (3753684, 15), (3753714, 21), (3754791, 15), (3755694, 18), (3756240, 16), (3756438, 19), (3757036, 21),
    (3757054, 19), (3757455, 15), (3757590, 18), (3757846, 17), (3758103, 23), (3758104, 23), (3758188, 15), (3758242, 15),
    (3759049, 17), (3759165, 15), (3759466, 16), (3759489, 15), (3759573, 26), (3759574, 16), (3760048, 16), (3760183, 16),
    (3760194, 15), (3760276, 15), (3760303, 16), (3760419, 18), (3761326, 15), (3762076, 15), (3762397, 33), (3762606, 15),
    (3762741, 17), (3763297, 20), (3763542, 16), (3764020, 15), (3764268, 16), (3764566, 16), (3764800, 23), (3764803, 15),
    (3765079, 18), (3765568, 17), (3766008, 15), (3766026, 16), (3766123, 15), (3766755, 16), (3766953, 15), (3766987, 19),
    (3767023, 16), (3767107, 16), (3767466, 21), (3767746, 15), (3767796, 16), (3768067, 17), (3768201, 15), (3768202, 15),
    (3768367, 17), (3768781, 16), (3769236, 15), (3769266, 15), (3769858, 20), (3770400, 15), (3770401, 15), (3771631, 15),
    (3771747, 21), (3772461, 19), (3773367, 16), (3773547, 18), (3773584, 19), (3773719, 19), (3773871, 17), (3774276, 15),
    (3774474, 18), (3775357, 18), (3775392, 17), (3775854, 15), (3775923, 16), (3776248, 18), (3776583, 16), (3777012, 17),
    (3777472, 15), (3777516, 17), (3777645, 15), (3777799, 27), (3777984, 17), (3779059, 15), (3779130, 17), (3779140, 20),
    (3779500, 16), (3779568, 19), (3779632, 17), (3779875, 24), (3780877, 19), (3781036, 15), (3781687, 16), (3781759, 16),
    (3782080, 15), (3782326, 19), (3782794, 21), (3783153, 17), (3783747, 15), (3784239, 15), (3784482, 17), (3784483, 15),
    (3785008, 17), (3785157, 15), (3785583, 19), (3786438, 22), (3786789, 22), (3786858, 15), (3786862, 15), (3786925, 15),
    (3786987, 15), (3787596, 20), (3787597, 20), (3787716, 17), (3787813, 16), (3788617, 15), (3788949, 22), (3788976, 15),
    (3788977, 15), (3789028, 21), (3789045, 19), (3789112, 16), (3789585, 17), (3789705, 20), (3790164, 16), (3790180, 16),
    (3790192, 15), (3790318, 20), (3790503, 20), (3790512, 16), (3790593, 17), (3790665, 22), (3790993, 16), (3792583, 20),
    (3792945, 19), (3793305, 22), (3793509, 17), (3794215, 25), (3794692, 21), (3794763, 18), (3794886, 24), (3795040, 23),
    (3795075, 16), (3795421, 15), (3795696, 17), (3795741, 16), (3796347, 19), (3796420, 19), (3796590, 17), (3796695, 15),
    (3797371, 15), (3798126, 16), (3798684, 18), (3798685, 18), (3798819, 15), (3798820, 18), (3799255, 16), (3800443, 16),
    (3800466, 16), (3800476, 19), (3800601, 15), (3801601, 15), (3801736, 15), (3801933, 19), (3801972, 15), (3802171, 16),
    (3802231, 15), (3802492, 17), (3802500, 16), (3802572, 15), (3802738, 18), (3802836, 15), (3803044, 15), (3804580, 16),
    (3805149, 18), (3805384, 17), (3805546, 16), (3805573, 15), (3806076, 15), (3806217, 17), (3806307, 16), (3807037, 18),
    (3807048, 17), (3808389, 16), (3808660, 17), (3808732, 16), (3808794, 22), (3808795, 16), (3809397, 16), (3809523, 16),
    (3810348, 21), (3811044, 15), (3811135, 16), (3811537, 15), (3811584, 17), (3811864, 16), (3812178, 16), (3812464, 16),
    (3812536, 16), (3812674, 16), (3812763, 15), (3813184, 15), (3813237, 16), (3813507, 20), (3813724, 15), (3813786, 15),
    (3814128, 15), (3814564, 15), (3814743, 17), (3816435, 22), (3816562, 18), (3816633, 15), (3816829, 20), (3817054, 19),
    (3817605, 15), (3817801, 16), (3818622, 17), (3819016, 17), (3819025, 16), (3819424, 15), (3819475, 16), (3819595, 15),
    (3819667, 17), (3820149, 22), (3820284, 19), (3820285, 19), (3820540, 18), (3820693, 17), (3820855, 15), (3821304, 17),
    (3821511, 15), (3822346, 19), (3822390, 15), (3822970, 15), (3823263, 19), (3823470, 15), (3823633, 19), (3823923, 17),
    (3825057, 16), (3825063, 27), (3825075, 15), (3825559, 16), (3825630, 15), (3825912, 18), (3825913, 16), (3826035, 17),
    (3826207, 18), (3826236, 16), (3826314, 16), (3826515, 17), (3826827, 15), (3827497, 23), (3827533, 19), (3827574, 18),
    (3829044, 15), (3829269, 15), (3829431, 16), (3829450, 18), (3829557, 15), (3829824, 16), (3829959, 21), (3830194, 16),
    (3830376, 15), (3830796, 16), (3830931, 18), (3831084, 19), (3831267, 16), (3831412, 17), (3832147, 15), (3832551, 27),
    (3833271, 15), (3833847, 23), (3834252, 16), (3834540, 19), (3834541, 15), (3834544, 15), (3835297, 15), (3835884, 18),
    (3836937, 16), (3837045, 16), (3838114, 15), (3838221, 16), (3838465, 15), (3838549, 17), (3838708, 15), (3839278, 16),
    (3839350, 15), (3839410, 16), (3839413, 15), (3839428, 16), (3839886, 16), (3840085, 15), (3840238, 16), (3840987, 15),
    (3841059, 18), (3841129, 16), (3841375, 17), (3841731, 15), (3841843, 15), (3842104, 16), (3842526, 15), (3842796, 16),
    (3843000, 17), (3843805, 15), (3844057, 18), (3844380, 22), (3844747, 15), (3845376, 18), (3845487, 18), (3845907, 15),
    (3846036, 17), (3846591, 19), (3846798, 18), (3846862, 17), (3846933, 19), (3847755, 17), (3847899, 15), (3848314, 19),
    (3848665, 22), (3848890, 22), (3848971, 16), (3849313, 15), (3849700, 16), (3849849, 15), (3850363, 25), (3850507, 18),
    (3851320, 16), (3852003, 15), (3852037, 16), (3852130, 19), (3852354, 15), (3853071, 20), (3853090, 15), (3853774, 16),
    (3854088, 18), (3854089, 16), (3854980, 16), (3856005, 15), (3856420, 17), (3856620, 18), (3857445, 16), (3857463, 19),
    (3857988, 15), (3857989, 21), (3858463, 16), (3858807, 16), (3858841, 15), (3858933, 21), (3859336, 15), (3860059, 16),
    (3860221, 16), (3860496, 16), (3861021, 18), (3861148, 19), (3861156, 18), (3861787, 25), (3861928, 15), (3862093, 16),
    (3862351, 17), (3862938, 15), (3863289, 15), (3863488, 15), (3863713, 22), (3864144, 15), (3864423, 21), (3864429, 15),
    (3865125, 15), (3865267, 15), (3865656, 17), (3865680, 19), (3865681, 19), (3866328, 20), (3866620, 17), (3866652, 17),
    (3866782, 15), (3866805, 15), (3868446, 18), (3868489, 18), (3869244, 17), (3870948, 16), (3871083, 15), (3871234, 17),
    (3871354, 19), (3871513, 18), (3871917, 17), (3871993, 16), (3872134, 17), (3872161, 16), (3872233, 18), (3872556, 19),
    (3872754, 15), (3873144, 16), (3873502, 17), (3873613, 15), (3873864, 16), (3874186, 17), (3874321, 15), (3874338, 16),
    (3874402, 15), (3874428, 19), (3874536, 15), (3874675, 18), (3875682, 16), (3875886, 19), (3875931, 17), (3876103, 17),
    (3876286, 17), (3876399, 15), (3877339, 15), (3878047, 21), (3878181, 19), (3878292, 18), (3878554, 25), (3878616, 17),
    (3878712, 15), (3878716, 16), (3879117, 15), (3880665, 17), (3880839, 15), (3880911, 16), (3881034, 15), (3882654, 17),
    (3882898, 16), (3884727, 16), (3884845, 19), (3884853, 15), (3884962, 18), (3885273, 15), (3885957, 16), (3886150, 15),
    (3886381, 18), (3886617, 19), (3886624, 17), (3887040, 17), (3887056, 16), (3887545, 19), (3887751, 16), (3887839, 15),
    (3888000, 16), (3888093, 21), (3888526, 19), (3888580, 20), (3888730, 20), (3889008, 15), (3889009, 15), (3889309, 15),
    (3890280, 17), (3890596, 15), (3890782, 19), (3890956, 16), (3891196, 15), (3891510, 16), (3891916, 16), (3892141, 18),
    (3892630, 15), (3893143, 18), (3893184, 15), (3893590, 15), (3893652, 17), (3893787, 16), (3894358, 16), (3894400, 15),
    (3894528, 15), (3896290, 22), (3896533, 17), (3896811, 16), (3896877, 16), (3897234, 18), (3897235, 18), (3897238, 17),
    (3897471, 17), (3897514, 15), (3897621, 21), (3897756, 15), (3898072, 19), (3898462, 16), (3898858, 19), (3898935, 15),
    (3899350, 16), (3899857, 17), (3900016, 16), (3900036, 15), (3900907, 22), (3900987, 22), (3901648, 16), (3901801, 17),
    (3902049, 15), (3902445, 18), (3902854, 15), (3902860, 15), (3904039, 21), (3904722, 20), (3904723, 24), (3904887, 15),
    (3904888, 15), (3905452, 18), (3905833, 16), (3905848, 18), (3905949, 19), (3905983, 17), (3906739, 16), (3906804, 16),
    (3906831, 15), (3906910, 15), (3907228, 16), (3907638, 15), (3907639, 18), (3907939, 15), (3908020, 17), (3908092, 15),
    (3908181, 16), (3908262, 15), (3908263, 17), (3908416, 16), (3908556, 20), (3908763, 17), (3909415, 16), (3909556, 16),
    (3909663, 16), (3910314, 15), (3910449, 15), (3910951, 15), (3911179, 15), (3911284, 17), (3911322, 18), (3911457, 15),
    (3911824, 16), (3911922, 15), (3912510, 16), (3912543, 16), (3913273, 17), (3913276, 16), (3913335, 15), (3913470, 15),
    (3913471, 15), (3914083, 15), (3914500, 15), (3914697, 15), (3914724, 16), (3914742, 15), (3915048, 15), (3915568, 16),
    (3915669, 22), (3916228, 16), (3916386, 15), (3916911, 15), (3916921, 15), (3916930, 15), (3916980, 15), (3917083, 16),
    (3917512, 17), (3917647, 17), (3917755, 17), (3917883, 16), (3917920, 16), (3918369, 26), (3918564, 16), (3918700, 16),
    (3919186, 17), (3919293, 18), (3920080, 15), (3920197, 15), (3920329, 16), (3920598, 18), (3922030, 15), (3922672, 16),
    (3923055, 15), (3923191, 17), (3923247, 15), (3923572, 20), (3924045, 16), (3924316, 21), (3924406, 20), (3924450, 17),
    (3924451, 18), (3924487, 17), (3925018, 19), (3925135, 18), (3925378, 17), (3925747, 18), (3926487, 15), (3926809, 17),
    (3927934, 15), (3928099, 16), (3928581, 28), (3929323, 17), (3929476, 20), (3929508, 15), (3929682, 15), (3930079, 21),
    (3930232, 16), (3930403, 16), (3930966, 18), (3930967, 19), (3931183, 16), (3931884, 21), (3932091, 15), (3932544, 15),
    (3932913, 15), (3933229, 17), (3933477, 21), (3933894, 15), (3934201, 18), (3934245, 15), (3934299, 15), (3934380, 15),
    (3934533, 15), (3934602, 16), (3934737, 15), (3936154, 15), (3936523, 18), (3936663, 16), (3937096, 15), (3937122, 17),
    (3937195, 17), (3937603, 17), (3937665, 15), (3937843, 16), (3938052, 19), (3938332, 18), (3938383, 17), (3939283, 15),
    (3939544, 27), (3939579, 19), (3939609, 19), (3939714, 15), (3939790, 15), (3939852, 20), (3940033, 16), (3940285, 16),
    (3940488, 18), (3941406, 15), (3941415, 15), (3941488, 18), (3941950, 17), (3942021, 21), (3942460, 16), (3942738, 17),
    (3942874, 18), (3943026, 15), (3943675, 19), (3943848, 17), (3944134, 15), (3944170, 16), (3945213, 16), (3945277, 16),
    (3945384, 15), (3945672, 16), (3946081, 16), (3946089, 18), (3946383, 16), (3946449, 24), (3946914, 15), (3947547, 15),
    (3947548, 15), (3947655, 17), (3947656, 25), (3947728, 15), (3948292, 16), (3948778, 17), (3950047, 15), (3950644, 17),
    (3951190, 16), (3952192, 15), (3952273, 19), (3952503, 15), (3952504, 16), (3953136, 17), (3953754, 18), (3953982, 16),
    (3954919, 19), (3955069, 18), (3955072, 16), (3955878, 15), (3956149, 17), (3956277, 15), (3956287, 16), (3956319, 21),
    (3956449, 15), (3956715, 15), (3956850, 16), (3956913, 16), (3957205, 18), (3957222, 15), (3957573, 20), (3957940, 20),
    (3957951, 22), (3958336, 20), (3958471, 18), (3958834, 20), (3958906, 16), (3959157, 15), (3959635, 16), (3959851, 19),
    (3959956, 21), (3959968, 15), (3960127, 18), (3960615, 15), (3960975, 17), (3960981, 18), (3961507, 15), (3962044, 16),
    (3962478, 15), (3962730, 15), (3962907, 17), (3963010, 29), (3963088, 16), (3963366, 19), (3963474, 15), (3963636, 15),
    (3963772, 18), (3963937, 17), (3964501, 18), (3964512, 15), (3964626, 15), (3964896, 16), (3965031, 15), (3965611, 15),
    (3965788, 15), (3965880, 17), (3965959, 15), (3965997, 15), (3966123, 15), (3966688, 18), (3966852, 16), (3967231, 16),
    (3967407, 20), (3967455, 16), (3967465, 15), (3967605, 16), (3967659, 20), (3967740, 17), (3967785, 16), (3969363, 17),
    (3969498, 20), (3969499, 17), (3969730, 15), (3970000, 19), (3970092, 17), (3970101, 17), (3970377, 16), (3970578, 16),
    (3970873, 15), (3971839, 15), (3971910, 16), (3971956, 18), (3972321, 15), (3972843, 15), (3972951, 15), (3973494, 16),
    (3973549, 19), (3973702, 18), (3974629, 15), (3975022, 15), (3975679, 20), (3976132, 15), (3976402, 16), (3976533, 20),
    (3976804, 17), (3976815, 15), (3976905, 15), (3977031, 15), (3977623, 19), (3977866, 15), (3978235, 17), (3978747, 16),
    (3978748, 17), (3978882, 17), (3978883, 17), (3979080, 15), (3979188, 19), (3979218, 16), (3979378, 15), (3979449, 16),
    (3979639, 15), (3979885, 15), (3979983, 17), (3980422, 15), (3981097, 15), (3981178, 15), (3981190, 16), (3981511, 15),
    (3981699, 18), (3981838, 18), (3982240, 21), (3982242, 17), (3982413, 16), (3982771, 15), (3982810, 19), (3983049, 17),
    (3983319, 17), (3983454, 17), (3983455, 19), (3983466, 18), (3983671, 18), (3983698, 18), (3983754, 16), (3984184, 18),
    (3984426, 17), (3984427, 18), (3985210, 16), (3985344, 18), (3985723, 15), (3985858, 15), (3985941, 16), (3985942, 18),
    (3986370, 15), (3986670, 18), (3986824, 18), (3986964, 18), (3986983, 15), (3987145, 15), (3987936, 16), (3988369, 18),
    (3988548, 15), (3988683, 16), (3989046, 15), (3989181, 20), (3989325, 15), (3989520, 15), (3989611, 16), (3989910, 15),
    (3990313, 15), (3990628, 16), (3991711, 16), (3992251, 16), (3992502, 18), (3993231, 16), (3993294, 21), (3994299, 18),
    (3994434, 15), (3994497, 16), (3994948, 22), (3995086, 17), (3995362, 16), (3995661, 24), (3995929, 23), (3996013, 20),
    (3996036, 19), (3996471, 22), (3996498, 15), (3996750, 15), (3996874, 21), (3996892, 23), (3997317, 16), (3997668, 16),
    (3997837, 16), (3998116, 15), (3999009, 15), (3999087, 15), (3999217, 17), (3999334, 19), (3999492, 15), (4000347, 18),
    (4000719, 17), (4001194, 15), (4001923, 17), (4002204, 17), (4002825, 15), (4003059, 26), (4003060, 18), (4003182, 15),
    (4003183, 15), (4004167, 17), (4004229, 16), (4004326, 18), (4004644, 16), (4004893, 15), (4005027, 15), (4005778, 16),
    (4005963, 15), (4006578, 15), (4006596, 16), (4006597, 16), (4006647, 15), (4006705, 15), (4006777, 15), (4007827, 15),
    (4007836, 15), (4008208, 15), (4008240, 15), (4008366, 16), (4008367, 17), (4008378, 15), (4008559, 15), (4009504, 15),
    (4009563, 16), (4009698, 21), (4009944, 17), (4009996, 21), (4010023, 16), (4010158, 17), (4010670, 17), (4011394, 16),
    (4011538, 17), (4012444, 16), (4012498, 15), (4012914, 16), (4013158, 20), (4013712, 18), (4014192, 15), (4014975, 15),
    (4015120, 21), (4015326, 23), (4015612, 15), (4016497, 16), (4016575, 15), (4016622, 19), (4016800, 30), (4016898, 17),
    (4017370, 18), (4018249, 15), (4018747, 20), (4018900, 19), (4019013, 21), (4019017, 16), (4019592, 18), (4019788, 15),
    (4019800, 17), (4020300, 15), (4020682, 19), (4021192, 15), (4021353, 16), (4021759, 17), (4021894, 18), (4021933, 15),
    (4022013, 17), (4022634, 19), (4022730, 15), (4022731, 15), (4023433, 19), (4023625, 17), (4023738, 15), (4024363, 18),
    (4025326, 15), (4025901, 15), (4025953, 19), (4026055, 16), (4026279, 19), (4026280, 19), (4026790, 17), (4026996, 22),
    (4027189, 15), (4027519, 17), (4027557, 15), (4027738, 20), (4027761, 22), (4028575, 16), (4028779, 15), (4029141, 15),
    (4029457, 15), (4029555, 21), (4029625, 18), (4029841, 15), (4030506, 18), (4030959, 15), (4031256, 17), (4031271, 18),
    (4031785, 15), (4031866, 17), (4032093, 16), (4032543, 15), (4032660, 15), (4032751, 15), (4032795, 20), (4032840, 19),
    (4032891, 16), (4033017, 19), (4033524, 18), (4033666, 20), (4033750, 22), (4033875, 16), (4034296, 15), (4034880, 17),
    (4035015, 15), (4035136, 22), (4035529, 15), (4035754, 19), (4035981, 16), (4035988, 16), (4037994, 16), (4038267, 15),
    (4038903, 15), (4039047, 19), (4039075, 15), (4039821, 15), (4040085, 17), (4040635, 19), (4040770, 18), (4040887, 16),
    (4042206, 17), (4042272, 18), (4042515, 24), (4043767, 15), (4044087, 15), (4044088, 15), (4044259, 15), (4044924, 19),
    (4044928, 15), (4044990, 15), (4045257, 15), (4045329, 19), (4045593, 20), (4045720, 15), (4045801, 15), (4046517, 20),
    (4046530, 20), (4046889, 20), (4047121, 19), (4047337, 15), (4048023, 22), (4048150, 18), (4048258, 19), (4048374, 16),
    (4048381, 19), (4048417, 15), (4048420, 19), (4048660, 17), (4048752, 15), (4048867, 15), (4048960, 16), (4049146, 27),
    (4049308, 16), (4049380, 15), (4050036, 16), (4051485, 16), (4051551, 15), (4051776, 15), (4052169, 20), (4052700, 16),
    (4052829, 21), (4053487, 18), (4053979, 16), (4053997, 25), (4054135, 15), (4054621, 18), (4054734, 17), (4054978, 16),
    (4055130, 15), (4055134, 25), (4055547, 20), (4055701, 18), (4055790, 15), (4055859, 17), (4055988, 17), (4056439, 21),
    (4056814, 16), (4056889, 17), (4057051, 15), (4057321, 17), (4057479, 17), (4057861, 17), (4057950, 17), (4057986, 16),
    (4059165, 20), (4059309, 21), (4059909, 15), (4059910, 15), (4061322, 15), (4061368, 27), (4061584, 23), (4061946, 18),
    (4061955, 19), (4062000, 15), (4062108, 25), (4062109, 25), (4062306, 19), (4062424, 20), (4062646, 18), (4063023, 17),
    (4063041, 23), (4063132, 15), (4063278, 19), (4063312, 16), (4063413, 22), (4063446, 16), (4063447, 17), (4063482, 15),
    (4063771, 15), (4063942, 19), (4064203, 15), (4064374, 15), (4064481, 18), (4064917, 17), (4065276, 16), (4065627, 16),
    (4065822, 16), (4066456, 15), (4066885, 15), (4067743, 21), (4068100, 17), (4068184, 15), (4068792, 18), (4068867, 15),
    (4068964, 15), (4068993, 16), (4069116, 15), (4070332, 16), (4070637, 15), (4070736, 16), (4070737, 21), (4070935, 15),
    (4071010, 17), (4071234, 15), (4071675, 17), (4071963, 15), (4072207, 15), (4073437, 15), (4073692, 15), (4074150, 16),
    (4074247, 16), (4074304, 18), (4074661, 15), (4074813, 15), (4074877, 15), (4075219, 16), (4075473, 15), (4076113, 15),
    (4076122, 15), (4077183, 16), (4077661, 16), (4077733, 24), (4077927, 17), (4078713, 19), (4078795, 20), (4078864, 23),
    (4079349, 15), (4079484, 23), (4079727, 18), (4079728, 18), (4080114, 17), (4080828, 16), (4080943, 20), (4080978, 15),
    (4081062, 18), (4081681, 17), (4081870, 24), (4082034, 15), (4082035, 15), (4082238, 18), (4082329, 15), (4082394, 15),
    (4082706, 16), (4082980, 18), (4082995, 25), (4083130, 19), (4083376, 15), (4083951, 20), (4084057, 15), (4084221, 17),
    (4084222, 17), (4084273, 16), (4084290, 18), (4084375, 15), (4084797, 15), (4084830, 18), (4084861, 15), (4085356, 21),
    (4085410, 16), (4085748, 15), (4085757, 17), (4085838, 16), (4085839, 16), (4085910, 15), (4086139, 18), (4086351, 16),
    (4086568, 16), (4086606, 16), (4086697, 17), (4087543, 17), (4087612, 15), (4087747, 21), (4087935, 15), (4088431, 17),
    (4088676, 24), (4089127, 17), (4089150, 16), (4089460, 16), (4089973, 19), (4090423, 20), (4090618, 15), (4090986, 17),
    (4091647, 15), (4092457, 22), (4092714, 15), (4092816, 22), (4093345, 16), (4094065, 15), (4094077, 15), (4094230, 15),
    (4094659, 16), (4094887, 15), (4094913, 17), (4095165, 18), (4095688, 15), (4095711, 15), (4095846, 19), (4095847, 15),
    (4096747, 16), (4097227, 18), (4097416, 15), (4097745, 15), (4098045, 15), (4099819, 19), (4099825, 15), (4100085, 25),
    (4100338, 17), (4100490, 19), (4100491, 16), (4101255, 28), (4101364, 15), (4101462, 16), (4101463, 15), (4101876, 16),
    (4101915, 15), (4103634, 15), (4104768, 23), (4104769, 24), (4104850, 16), (4105236, 16), (4105756, 16), (4105938, 17),
    (4106782, 16), (4106974, 20), (4107469, 15), (4107781, 23), (4107978, 15), (4108008, 18), (4108009, 20), (4108108, 20),
    (4108195, 16), (4108887, 17), (4108950, 16), (4109031, 17), (4109373, 16), (4109653, 22), (4110060, 15), (4110114, 15),
    (4111329, 20), (4111330, 18), (4112082, 16), (4113028, 19), (4113381, 15), (4113459, 15), (4113516, 15), (4113670, 18),
    (4113759, 17), (4113760, 20), (4114569, 17), (4114848, 20), (4115785, 18), (4115800, 19), (4116663, 19), (4116900, 19),
    (4116937, 17), (4117035, 18), (4117159, 15), (4117185, 15), (4117230, 15), (4117590, 15), (4117635, 16), (4118088, 16),
    (4118358, 15), (4118365, 15), (4118508, 17), (4118715, 19), (4119168, 17), (4119607, 15), (4120302, 18), (4120308, 15),
    (4120875, 16), (4121049, 17), (4121452, 19), (4121536, 16), (4121559, 21), (4121560, 18), (4121695, 17), (4122049, 27),
    (4122090, 15), (4122424, 17), (4122499, 17), (4122684, 18), (4122819, 15), (4122820, 15), (4123228, 15), (4123236, 16),
    (4123423, 15), (4123461, 16), (4123596, 17), (4123989, 17), (4124802, 17), (4124803, 17), (4124875, 16), (4126176, 15),
    (4126338, 15), (4126465, 18), (4127233, 17), (4127602, 15), (4127706, 20), (4127796, 22), (4127841, 15), (4127916, 18),
    (4127934, 17), (4128516, 21), (4129303, 19), (4131129, 15), (4131306, 18), (4132216, 15), (4132278, 16), (4132486, 19),
    (4132741, 16), (4133007, 16), (4133026, 15), (4133064, 15), (4133295, 15), (4133466, 15), (4133523, 16), (4133953, 16),
    (4134522, 19), (4134657, 15), (4135054, 18), (4135098, 15), (4136374, 16), (4136782, 16), (4136998, 16), (4137103, 16),
    (4137183, 16), (4137349, 19), (4137462, 16), (4137997, 17), (4138777, 16), (4139275, 17), (4139625, 15), (4139920, 16),
    (4139949, 15), (4140100, 16), (4140157, 15), (4140235, 15), (4140730, 15), (4140732, 16), (4140918, 18), (4140919, 18),
    (4141083, 17), (4141084, 16), (4141152, 23), (4141378, 19), (4141732, 21), (4141836, 17), (4142043, 16), (4142044, 17),
    (4142178, 17), (4142179, 17), (4142496, 17), (4143106, 15), (4143213, 19), (4143279, 16), (4143322, 15), (4143339, 24),
    (4143630, 21), (4143834, 15), (4144378, 26), (4144558, 21), (4144602, 20), (4144932, 22), (4145094, 16), (4145608, 15),
    (4145833, 15), (4146267, 16), (4146510, 23), (4146592, 15), (4146645, 16), (4146939, 17), (4146988, 15), (4147282, 23),
    (4147555, 17), (4147617, 19), (4147803, 21), (4148316, 15), (4149022, 15), (4149063, 21), (4149334, 15), (4149468, 17),
    (4149531, 16), (4149588, 19), (4149666, 15), (4149912, 19), (4150035, 15), (4150225, 16), (4150696, 17), (4150714, 18),
    (4150849, 15), (4151448, 15), (4151749, 18), (4151776, 15), (4152420, 16), (4152582, 15), (4152690, 15), (4152708, 21),
    (4152720, 17), (4152825, 15), (4152826, 18), (4153936, 21), (4154052, 17), (4154274, 19), (4155304, 16), (4155466, 23),
    (4155489, 17), (4155580, 16), (4155664, 15), (4156335, 17), (4157094, 19), (4158325, 18), (4158658, 15), (4158874, 20),
    (4159387, 26), (4159603, 17), (4159678, 18), (4159710, 17), (4160188, 23), (4160370, 18), (4160413, 18), (4161897, 16),
    (4162050, 16), (4162683, 19), (4163691, 15), (4164130, 17), (4164157, 22), (4164489, 16), (4164970, 18), (4165294, 15),
    (4165429, 16), (4166023, 19), (4166121, 16), (4166193, 15), (4166328, 17), (4166329, 15), (4167238, 32), (4167487, 15),
    (4167775, 16), (4167801, 15), (4168747, 18), (4169647, 16), (4170267, 15), (4170379, 19), (4170441, 17), (4170856, 17),
    (4170927, 16), (4171582, 21), (4171644, 16), (4171899, 17), (4172233, 15), (4172403, 17), (4172565, 17), (4172859, 16),
    (4173033, 16), (4173160, 16), (4173762, 16), (4173888, 17), (4173957, 17), (4174021, 17), (4174023, 16), (4174039, 18),
    (4174984, 16), (4175065, 15), (4175263, 15), (4176156, 15), (4176229, 15), (4176342, 22), (4176454, 18), (4177210, 17),
    (4177263, 17), (4177611, 15), (4177899, 16), (4177909, 16), (4178217, 15), (4178656, 20), (4178934, 21), (4179069, 19),
    (4179315, 16), (4179640, 19), (4179972, 17), (4180501, 15), (4181089, 15), (4181098, 15), (4181473, 16), (4182790, 16),
    (4182925, 15), (4183245, 15), (4183563, 17), (4183851, 15), (4183852, 15), (4183975, 17), (4184983, 15), (4185525, 15),
    (4185561, 15), (4186027, 16), (4186651, 19), (4186884, 15), (4187161, 15), (4187169, 15), (4187170, 16), (4187542, 15),
    (4187565, 19), (4188141, 17), (4188429, 17), (4188546, 16), (4188699, 16), (4189032, 15), (4189266, 16), (4189926, 15),
    (4190178, 15), (4190286, 15), (4190806, 16), (4190815, 20), (4190988, 19), (4191582, 20), (4191778, 20), (4191948, 15),
    (4192113, 21), (4192122, 22), (4192248, 18), (4193002, 18), (4193218, 19), (4193401, 16), (4193769, 15), (4194180, 18),
    (4195281, 18), (4195669, 16), (4195894, 20), (4195917, 16), (4196322, 15), (4196539, 15), (4196704, 19), (4196739, 17),
    (4196935, 18), (4198351, 15), (4198674, 16), (4198906, 16), (4198969, 15), (4199044, 15), (4199134, 16), (4199233, 18),
    (4200580, 20), (4200781, 18), (4200997, 16), (4201510, 16), (4201545, 20), (4201960, 17), (4202049, 17), (4202262, 24),
    (4202292, 22), (4202328, 20), (4202679, 15), (4203100, 17), (4203246, 17), (4203427, 17), (4204449, 20), (4204908, 19),
    (4205316, 15), (4205794, 15), (4205988, 16), (4206604, 18), (4206666, 15), (4207141, 16), (4207788, 21), (4208368, 15),
    (4208418, 24), (4208518, 16), (4208764, 19), (4208797, 17), (4208932, 15), (4209039, 15), (4209147, 16), (4209274, 15),
    (4209328, 17), (4209987, 19), (4209988, 15), (4210222, 15), (4210497, 20), (4210498, 20), (4210914, 15), (4211716, 15),
    (4213101, 18), (4213128, 22), (4213165, 15), (4214035, 16), (4214790, 16), (4215078, 16), (4215276, 15), (4215414, 15),
    (4215577, 17), (4215915, 16), (4216251, 18), (4216422, 17), (4216923, 16), (4217374, 15), (4217508, 18), (4218652, 16),
    (4218727, 17), (4218763, 15), (4218889, 16), (4218916, 15), (4219245, 16), (4219290, 15), (4219515, 18), (4219573, 20),
    (4219650, 17), (4219662, 20), (4220391, 18), (4221099, 16), (4222566, 15), (4222642, 19), (4223334, 16), (4223691, 16),
    (4223826, 21), (4224484, 15), (4224568, 15), (4224753, 16), (4225207, 16), (4225242, 17), (4225377, 15), (4225564, 15),
    (4226121, 15), (4226206, 16), (4227067, 16), (4227438, 15), (4228158, 24), (4228212, 17), (4228563, 19), (4228696, 17),
    (4228698, 15), (4228923, 17), (4229292, 16), (4229616, 17), (4229847, 16), (4229905, 16), (4231152, 18), (4231399, 18),
    (4231452, 15), (4231479, 18), (4231966, 17), (4232281, 17), (4232440, 16), (4232694, 16), (4233010, 17), (4233072, 16),
    (4233073, 17), (4233492, 15), (4233627, 16), (4233718, 18), (4233961, 18), (4234468, 15), (4235097, 16), (4235205, 20),
    (4235934, 17), (4236537, 17), (4237471, 15), (4238364, 15), (4238515, 15), (4238902, 16), (4239021, 19), (4239093, 19),
    (4239139, 19), (4239345, 16), (4239579, 15), (4240251, 18), (4240279, 15), (4240425, 15), (4240458, 15), (4240459, 21),
    (4240629, 19), (4240911, 18), (4241223, 16), (4241334, 23), (4241559, 16), (4242045, 15), (4242087, 16), (4242250, 19),
    (4242294, 19), (4242820, 15), (4242843, 17), (4242874, 16), (4243212, 19), (4244032, 15), (4244574, 16), (4245076, 15),
    (4245250, 23), (4245331, 15), (4245663, 17), (4245889, 15), (4245976, 21), (4246032, 15), (4246111, 15), (4246140, 22),
    (4246210, 18), (4247401, 23), (4247518, 15), (4247887, 21), (4247946, 18), (4248246, 21), (4248381, 15), (4248450, 17),
    (4249110, 15), (4249462, 15), (4250191, 22), (4250313, 15), (4250839, 15), (4250997, 16), (4251123, 16), (4251171, 18),
    (4251316, 15), (4251457, 15), (4251621, 16), (4251694, 24), (4251960, 16), (4252024, 15), (4252095, 15), (4252158, 15),
    (4252755, 16), (4253904, 23), (4254808, 17), (4254966, 15), (4255209, 16), (4255371, 16), (4255860, 17), (4255869, 16),
    (4256226, 15), (4257148, 15), (4257955, 18), (4258047, 16), (4258101, 18), (4258209, 16), (4258414, 16), (4258585, 20),
    (4258611, 19), (4258704, 15), (4259629, 19), (4259989, 18), (4261033, 17), (4261420, 17), (4261504, 17), (4261657, 18),
    (4261747, 18), (4261816, 16), (4261944, 16), (4262386, 15), (4262545, 22), (4262652, 15), (4263030, 15), (4263286, 20),
    (4263753, 22), (4264608, 15), (4264743, 15), (4264744, 15), (4264759, 17), (4264887, 17), (4265245, 18), (4265265, 16),
    (4265823, 16), (4266702, 16), (4266837, 15), (4266873, 15), (4267084, 19), (4267117, 15), (4267120, 16), (4267278, 19),
    (4267566, 16), (4267686, 16), (4268010, 16), (4268377, 17), (4269036, 15), (4269037, 20), (4269145, 16), (4269348, 15),
    (4269861, 17), (4270267, 16), (4270818, 15), (4270854, 15), (4271140, 22), (4271205, 24), (4271274, 15), (4271331, 16),
    (4272049, 15), (4272060, 17), (4272061, 17), (4272177, 15), (4272679, 15), (4272835, 20), (4273230, 16), (4273480, 15),
    (4273894, 19), (4273992, 15), (4273993, 15), (4274433, 15), (4274563, 16), (4274623, 18), (4274884, 16), (4275471, 16),
    (4275829, 15), (4276017, 19), (4276972, 15), (4277326, 16), (4277349, 15), (4277766, 16), (4277773, 15), (4277808, 18),
    (4278016, 18), (4278339, 21), (4278505, 20), (4278945, 18), (4279024, 15), (4279429, 18), (4281052, 20), (4281627, 19),
    (4281934, 17), (4282140, 16), (4283085, 17), (4283770, 17), (4283793, 16), (4283928, 15), (4283929, 16), (4284121, 19),
    (4284373, 16), (4284720, 17), (4284765, 16), (4284769, 18), (4284928, 16), (4285255, 17), (4286097, 15), (4286800, 21),
    (4286838, 23), (4288341, 16), (4288476, 21), (4288477, 17), (4288495, 16), (4288539, 17), (4288674, 19), (4289229, 15),
    (4289287, 24), (4289544, 15), (4289545, 15), (4289629, 24), (4289679, 16), (4290490, 16), (4290906, 16), (4290907, 16),
    (4290930, 16), (4291281, 17), (4291416, 19), (4291417, 15), (4291489, 15), (4291624, 15), (4291716, 16), (4291717, 16),
    (4291744, 16), (4291995, 17), (4292346, 18), (4293163, 15), (4293522, 17), (4294057, 25), (4294146, 19), (4294332, 18),
    (4294440, 15), (4294462, 15), (4294737, 16), (4294738, 20), (4294983, 16), (4295235, 16), (4295505, 18), (4295512, 17),
    (4296244, 19), (4297009, 15), (4297167, 20), (4297467, 16), (4297564, 21), (4298142, 18), (4298188, 15), (4298428, 16),
    (4298548, 15), (4298599, 17), (4298707, 17), (4299187, 21), (4299724, 15), (4299808, 16), (4300222, 15), (4301182, 16),
    (4301208, 17), (4301299, 20), (4301869, 19), (4301923, 17), (4302768, 20), (4303072, 17), (4303485, 16), (4303804, 16),
    (4304299, 15), (4304380, 16), (4305063, 16), (4305117, 15), (4306450, 15), (4307295, 15), (4307430, 16), (4307689, 15),
    (4308024, 16), (4308048, 16), (4308957, 15), (4309888, 19), (4310172, 17), (4310173, 17), (4310442, 16), (4310581, 16),
    (4310814, 16), (4311100, 16), (4311669, 16), (4311802, 21), (4311820, 18), (4311867, 15), (4312143, 15), (4312309, 17),
    (4312477, 20), (4312615, 15), (4313128, 16), (4313200, 17), (4313521, 23), (4314010, 20), (4314594, 17), (4314909, 15),
    (4315465, 17), (4315680, 16), (4315923, 16), (4315924, 16), (4316310, 16), (4316437, 17), (4316598, 16), (4317930, 15),
    (4318303, 16), (4318309, 20), (4318366, 19), (4318806, 24), (4318870, 16), (4318902, 15), (4319038, 23), (4319157, 16),
    (4319254, 15), (4319292, 15), (4320334, 15), (4320390, 17), (4320469, 15), (4320490, 17), (4320981, 16), (4321119, 15),
    (4321435, 20), (4321605, 16), (4321633, 20), (4321701, 15), (4321759, 15), (4322092, 15), (4322241, 15), (4322755, 16),
    (4322980, 15), (4323712, 18), (4323820, 15), (4323936, 15), (4324024, 19), (4324314, 17), (4324429, 15), (4324872, 20),
    (4326169, 15), (4326481, 16), (4326516, 15), (4327861, 20), (4328067, 21), (4328262, 17), (4328391, 15), (4328812, 22),
    (4329729, 16), (4330125, 15), (4330126, 15), (4330260, 16), (4330696, 17), (4330774, 18), (4330990, 18), (4331001, 15),
    (4331109, 15), (4331110, 16), (4331233, 17), (4331961, 15), (4332042, 17), (4333239, 15), (4333512, 17), (4333548, 15),
    (4333933, 20), (4333941, 15), (4334241, 16), (4334349, 18), (4335373, 15), (4335993, 17), (4336021, 16), (4336105, 15),
    (4336375, 18), (4336707, 19), (4336825, 16), (4337014, 24), (4337658, 15), (4337760, 15), (4337793, 16), (4337868, 16),
    (4337994, 15), (4338117, 15), (4338489, 17), (4339638, 16), (4340169, 15), (4340502, 16), (4340676, 18), (4340881, 15),
    (4341189, 15), (4341258, 16), (4341288, 17), (4341762, 15), (4342230, 19), (4342485, 15), (4342576, 18), (4342819, 22),
    (4343025, 16), (4343268, 15), (4343305, 17), (4343422, 15), (4343814, 16), (4343905, 15), (4343977, 18), (4344385, 19),
    (4344625, 18), (4345227, 16), (4345434, 19), (4345894, 15), (4346184, 17), (4346661, 16), (4346794, 20), (4346796, 16),
    (4347237, 16), (4347414, 22), (4347525, 23), (4347526, 16), (4347544, 16), (4347679, 17), (4347714, 16), (4347876, 17),
    (4348003, 21), (4348270, 18), (4348495, 15), (4349242, 15), (4349250, 16), (4349712, 17), (4349955, 16), (4350180, 29),
    (4350375, 16), (4350466, 15), (4350573, 15), (4350765, 19), (4350766, 15), (4350792, 15), (4350793, 15), (4351035, 16),
    (4351036, 16), (4351044, 19), (4351104, 17), (4352724, 16), (4352887, 21), (4352952, 15), (4353165, 15), (4354357, 16),
    (4354410, 25), (4354411, 26), (4354749, 21), (4355013, 15), (4355074, 15), (4355154, 16), (4355155, 16), (4355293, 18),
    (4356058, 18), (4356516, 15), (4356567, 23), (4356787, 16), (4356829, 18), (4357513, 15), (4357648, 15), (4357677, 16),
    (4357755, 18), (4357956, 16), (4358236, 17), (4358268, 16), (4358523, 15), (4358542, 17), (4358938, 16), (4358974, 17),
    (4359271, 25), (4359937, 16), (4360485, 15), (4360891, 15), (4361067, 15), (4361401, 18), (4362372, 15), (4362988, 17),
    (4363588, 19), (4364031, 19), (4364238, 16), (4364766, 17), (4365847, 19), (4365981, 21), (4365982, 32), (4365985, 19),
    (4367208, 21), (4367433, 16), (4367962, 20), (4368006, 16), (4368729, 19), (4368925, 16), (4369063, 16), (4369260, 16),
    (4369395, 18), (4369662, 15), (4369906, 20), (4369990, 15), (4370013, 15), (4370148, 15), (4370149, 17), (4370365, 17),
    (4370719, 16), (4370791, 20), (4370851, 15), (4370869, 21), (4371742, 15), (4372177, 15), (4372500, 17), (4372635, 18),
    (4372816, 15), (4373284, 16), (4373658, 15), (4374237, 20), (4374594, 19), (4375381, 15), (4375498, 15), (4375899, 16),
    (4375956, 21), (4376188, 20), (4376199, 15), (4376223, 18), (4376281, 17), (4376307, 19), (4377348, 18), (4377477, 16),
    (4377483, 16), (4378692, 15), (4379340, 15), (4379475, 17), (4379826, 22), (4380393, 16), (4380670, 15), (4380682, 16),
    (4381596, 15), (4381804, 15), (4381851, 16), (4381948, 15), (4382463, 15), (4383180, 16), (4383444, 15), (4383478, 15),
    (4383676, 17), (4383714, 18), (4383795, 15), (4383813, 15), (4384372, 16), (4384395, 16), (4384531, 21), (4384971, 15),
    (4385550, 15), (4385665, 15), (4385668, 15), (4385863, 19), (4386294, 15), (4386421, 18), (4387242, 16), (4387702, 17),
    (4387959, 16), (4388169, 16), (4388886, 26), (4389021, 15), (4389309, 16), (4389429, 15), (4389430, 15), (4389745, 17),
    (4389876, 16), (4389904, 20), (4390050, 26), (4390282, 16), (4390966, 19), (4392226, 16), (4392462, 16), (4392472, 17),
    (4392724, 16), (4392792, 17), (4393228, 15), (4393341, 17), (4393534, 15), (4393927, 15), (4394655, 15), (4394730, 15),
    (4394929, 16), (4395330, 21), (4395735, 15), (4395736, 15), (4395864, 16), (4395871, 15), (4395910, 15), (4395964, 15),
    (4396063, 16), (4396708, 19), (4397121, 15), (4397743, 15), (4398061, 15), (4398093, 24), (4398223, 18), (4399930, 17),
    (4400337, 15), (4400481, 15), (4401183, 15), (4401603, 16), (4402317, 15), (4402354, 15), (4402818, 18), (4403223, 16),
    (4403268, 16), (4403359, 20), (4403575, 15), (4403727, 15), (4403997, 18), (4404132, 15), (4404195, 18), (4404214, 16),
    (4404330, 16), (4404943, 15), (4405054, 21), (4405359, 17), (4405594, 17), (4405843, 19), (4406116, 15), (4406691, 16),
    (4407327, 15), (4407643, 16), (4407840, 16), (4408588, 16), (4408599, 15), (4408626, 16), (4408704, 26), (4408705, 16),
    (4409488, 17), (4409506, 15), (4409965, 15), (4410057, 20), (4410084, 15), (4410085, 21), (4410157, 15), (4410219, 19),
    (4410660, 23), (4411011, 18), (4411620, 18), (4411675, 16), (4411866, 15), (4411908, 16), (4411971, 15), (4412214, 15),
    (4412475, 16), (4413459, 16), (4413460, 15), (4413559, 17), (4413603, 18), (4413684, 15), (4414339, 18), (4415268, 15),
    (4415511, 15), (4416249, 15), (4416286, 15), (4416403, 15), (4417335, 23), (4417707, 21), (4417929, 17), (4417987, 15),
    (4418023, 15), (4418065, 17), (4418589, 15), (4418706, 15), (4419234, 15), (4419534, 17), (4419570, 15), (4419967, 15),
    (4420021, 27), (4420450, 16), (4421574, 17), (4421709, 18), (4422000, 17), (4422223, 16), (4422397, 16), (4422810, 15),
    (4422951, 15), (4423036, 20), (4423086, 19), (4423161, 18), (4423179, 15), (4423339, 21), (4423357, 15), (4423365, 15),
    (4423582, 15), (4423738, 15), (4424071, 18), (4424742, 16), (4424931, 15), (4425034, 16), (4425799, 16), (4426551, 15),
    (4427311, 15), (4427338, 20), (4427523, 15), (4427731, 18), (4427974, 18), (4428444, 20), (4428540, 18), (4428768, 19),
    (4428841, 24), (4428912, 16), (4429614, 16), (4429767, 15), (4429768, 15), (4429840, 20), (4429902, 19), (4429903, 15),
    (4430143, 19), (4430376, 16), (4430791, 16), (4431051, 15), (4431684, 21), (4432221, 18), (4432348, 16), (4432428, 15),
    (4433367, 18), (4434295, 17), (4434436, 15), (4434948, 15), (4435005, 18), (4435194, 24), (4435299, 18), (4435345, 20),
    (4435480, 16), (4435851, 16), (4436073, 16), (4436164, 20), (4436463, 17), (4436893, 18), (4437289, 15), (4437390, 19),
    (4437424, 15), (4438180, 15), (4438272, 15), (4438351, 20), (4438584, 15), (4438669, 15), (4439079, 16), (4439080, 18),
    (4439217, 17), (4439380, 16), (4439398, 25), (4439461, 20), (4439533, 16), (4439622, 16), (4439703, 15), (4439704, 15),
    (4440177, 16), (4440856, 19), (4441104, 17), (4441990, 16), (4442392, 17), (4442620, 16), (4442725, 17), (4442898, 15),
    (4443048, 15), (4443184, 15), (4443265, 16), (4443642, 21), (4443951, 17), (4444308, 15), (4444348, 16), (4444578, 19),
    (4444713, 15), (4444714, 15), (4444833, 27), (4444912, 18), (4445157, 18), (4445280, 20), (4445524, 17), (4446003, 15),
    (4446138, 15), (4446165, 18), (4446291, 15), (4446489, 15), (4446867, 15), (4447414, 15), (4447665, 15), (4447669, 15),
    (4447827, 16), (4447965, 15), (4448001, 21), (4448224, 16), (4448362, 16), (4448479, 16), (4449196, 19), (4449519, 18),
    (4450377, 15), (4450627, 17), (4450734, 15), (4451638, 16), (4451770, 16), (4452246, 15), (4452339, 15), (4452418, 15),
    (4452618, 16), (4452841, 15), (4453119, 15), (4453779, 16), (4453903, 18), (4453978, 16), (4454113, 17), (4454632, 15),
    (4454919, 19), (4454955, 15), (4455163, 17), (4455433, 18), (4455847, 29), (4456063, 23), (4456090, 19), (4456459, 15),
    (4456576, 18), (4456819, 17), (4457110, 16), (4457188, 16), (4457430, 15), (4458115, 20), (4458199, 19), (4458250, 20),
    (4458334, 15), (4458927, 16), (4459375, 17), (4459530, 16), (4459540, 21), (4460022, 16), (4460464, 17), (4460652, 17),
    (4460761, 15), (4460917, 16), (4460949, 16), (4461520, 25), (4461574, 16), (4461724, 15), (4461844, 15), (4462167, 17),
    (4462213, 15), (4462408, 19), (4462651, 15), (4464408, 15), (4464670, 16), (4465165, 17), (4465335, 15), (4465488, 17),
    (4465642, 15), (4465974, 15), (4466368, 18), (4466421, 15), (4467675, 15), (4467810, 15), (4467964, 17), (4468636, 16),
    (4468963, 18), (4469044, 16), (4469106, 15), (4469266, 15), (4469284, 19), (4469331, 16), (4469607, 16), (4469824, 16),
    (4470229, 15), (4470724, 17), (4470843, 18), (4470915, 24), (4471050, 17), (4471231, 17), (4471587, 19), (4471609, 16),
    (4471699, 15), (4472130, 18), (4472802, 20), (4472929, 15), (4473391, 16), (4473586, 22), (4473901, 18), (4474314, 15),
    (4474315, 15), (4474317, 20), (4475575, 16), (4475649, 17), (4475763, 21), (4475767, 16), (4476447, 15), (4476654, 17),
    (4476718, 15), (4476789, 18), (4476825, 17), (4476871, 16), (4477522, 15), (4477546, 15), (4477755, 16), (4478329, 16),
    (4479016, 17), (4479070, 16), (4479733, 17), (4480147, 16), (4480219, 15), (4481443, 16), (4481446, 15), (4481955, 17),
    (4482228, 17), (4482264, 16), (4482459, 15), (4482810, 19), (4483062, 20), (4483120, 15), (4483386, 17), (4483633, 18),
    (4483944, 18), (4484353, 21), (4484442, 15), (4484511, 15), (4484848, 15), (4485171, 18), (4485252, 15), (4486476, 19),
    (4486513, 17), (4487301, 17), (4487358, 15), (4487724, 15), (4487725, 15), (4487728, 15), (4487817, 17), (4488291, 15),
    (4488562, 18), (4488951, 15), (4489777, 22), (4490275, 17), (4490347, 15), (4490506, 18), (4490598, 15), (4491076, 19),
    (4491741, 28), (4492180, 19), (4492935, 15), (4492948, 19), (4493485, 16), (4493584, 15), (4494171, 15), (4494243, 15),
    (4494289, 22), (4494451, 15), (4494478, 21), (4495134, 16), (4495378, 20), (4495512, 15), (4496017, 16), (4496049, 16),
    (4496184, 19), (4496304, 19), (4496790, 15), (4497052, 16), (4497321, 24), (4497537, 18), (4497573, 15), (4497699, 16),
    (4497924, 18), (4498345, 15), (4498753, 19), (4498906, 20), (4499239, 15), (4500040, 15), (4500561, 18), (4500859, 20),
    (4501083, 19), (4501171, 18), (4501461, 15), (4501911, 20), (4502412, 22), (4502610, 15), (4502629, 19), (4503000, 17),
    (4503474, 20), (4503882, 17), (4504206, 16), (4504258, 26), (4504392, 16), (4504485, 15), (4504935, 16), (4504990, 15),
    (4505283, 15), (4505467, 23), (4506463, 22), (4506718, 16), (4507014, 16), (4507573, 22), (4507843, 15), (4507921, 15),
    (4508137, 15), (4508146, 16), (4509108, 20), (4509190, 17), (4510035, 17), (4510323, 15), (4511080, 21), (4511160, 21),
    (4511424, 16), (4511496, 20), (4512520, 15), (4512619, 17), (4512631, 16), (4512753, 17), (4512952, 19), (4514212, 18),
    (4514251, 18), (4514941, 16), (4515015, 15), (4515112, 15), (4515139, 18), (4515141, 15), (4515636, 15), (4516344, 16),
    (4516651, 16), (4517164, 17), (4517247, 17), (4517811, 16), (4517823, 19), (4518336, 16), (4518783, 16), (4518922, 17),
    (4518936, 15), (4519632, 25), (4519810, 24), (4520124, 15), (4520542, 15), (4520569, 15), (4520650, 16), (4520965, 17),
    (4521052, 15), (4521144, 17), (4521366, 19), (4523331, 15), (4523692, 17), (4523808, 17), (4524861, 24), (4525227, 19),
    (4526389, 16), (4526397, 32), (4526697, 16), (4526878, 19), (4527370, 15), (4527477, 15), (4527526, 19), (4527612, 21),
    (4528056, 16), (4528315, 17), (4528317, 18), (4528318, 18), (4528737, 16), (4528758, 17), (4528872, 15), (4529109, 18),
    (4529206, 15), (4529278, 15), (4530034, 15), (4530280, 18), (4530528, 20), (4530775, 15), (4530933, 16), (4531905, 15),
    (4532302, 15), (4532635, 17), (4533516, 19), (4533609, 18), (4533645, 19), (4533651, 15), (4533663, 15), (4533976, 15),
    (4534165, 21), (4534824, 18), (4535103, 15), (4535524, 19), (4535608, 15), (4536085, 15), (4536334, 21), (4536571, 18),
    (4536687, 16), (4537219, 15), (4537309, 16), (4537404, 17), (4537539, 16), (4538038, 15), (4538146, 16), (4538218, 19),
    (4538412, 17), (4538457, 42), (4538848, 19), (4539277, 18), (4539384, 21), (4539681, 16), (4540537, 16), (4540945, 17),
    (4542835, 15), (4542979, 15), (4542993, 16), (4542994, 15), (4543191, 15), (4543326, 15), (4543327, 21), (4543695, 15),
    (4543939, 31), (4544220, 15), (4544707, 19), (4545282, 16), (4545558, 18), (4545559, 20), (4546767, 16), (4547053, 21),
    (4547938, 20), (4548016, 16), (4548961, 16), (4549149, 15), (4549324, 15), (4549690, 17), (4550188, 15), (4550341, 15),
    (4550458, 16), (4551187, 18), (4551229, 18), (4551241, 19), (4551384, 17), (4551997, 16), (4552633, 18), (4553200, 15),
    (4553335, 15), (4553346, 15), (4553374, 20), (4553500, 17), (4554075, 17), (4554624, 18), (4554786, 23), (4554874, 15),
    (4555116, 17), (4555372, 15), (4555804, 17), (4556101, 15), (4556586, 16), (4557394, 18), (4557477, 17), (4557496, 15),
    (4557720, 17), (4557721, 17), (4558231, 17), (4558630, 16), (4558960, 17), (4559179, 17), (4560004, 15), (4560717, 16),
    (4560823, 17), (4560867, 15), (4560898, 16), (4560942, 16), (4561519, 15), (4561740, 17), (4561947, 15), (4562082, 16),
    (4562118, 16), (4562400, 15), (4563010, 23), (4563307, 15), (4563333, 15), (4563984, 15), (4564101, 15), (4564192, 22),
    (4564458, 15), (4564593, 20), (4564965, 16), (4565106, 16), (4565107, 17), (4565191, 22), (4565737, 18), (4566169, 17),
    (4566469, 19), (4566519, 16), (4566576, 15), (4566577, 15), (4566970, 19), (4567195, 15), (4567197, 22), (4567429, 15),
    (4567557, 16), (4567908, 15), (4569139, 18), (4569372, 17), (4569373, 15), (4569435, 22), (4569570, 15), (4569609, 20),
    (4570473, 19), (4570545, 17), (4570716, 15), (4570912, 17), (4571262, 22), (4571526, 16), (4571587, 20), (4571680, 15),
    (4572076, 16), (4572189, 21), (4572328, 15), (4572594, 16), (4572883, 16), (4573011, 19), (4573111, 15), (4573300, 15),
    (4573584, 21), (4573713, 16), (4573750, 20), (4573944, 17), (4574109, 15), (4574307, 17), (4574557, 15), (4574685, 15),
    (4575208, 20), (4575286, 16), (4576296, 17), (4576369, 16), (4576698, 21), (4577025, 22), (4577034, 16), (4577179, 15),
    (4577484, 15), (4577635, 19), (4577958, 15), (4578313, 17), (4579771, 26), (4579815, 17), (4579965, 15), (4580265, 15),
    (4580308, 16), (4580587, 19), (4580874, 19), (4581118, 15), (4582045, 16), (4582741, 15), (4582857, 17), (4583124, 15),
    (4583586, 17), (4583610, 15), (4583910, 16), (4584270, 17), (4584532, 15), (4584928, 16), (4585420, 15), (4585576, 16),
    (4585852, 16), (4586571, 16), (4586769, 17), (4587429, 19), (4587871, 19), (4587880, 18), (4588255, 16), (4588330, 15),
    (4588492, 26), (4588606, 18), (4588762, 15), (4588767, 16), (4588920, 15), (4589292, 15), (4590228, 16), (4590757, 19),
    (4590837, 15), (4591027, 16), (4591242, 19), (4591351, 16), (4592763, 18), (4592809, 16), (4593025, 15), (4593550, 15),
    (4593639, 18), (4593672, 24), (4593747, 16), (4593865, 20), (4593873, 15), (4593928, 19), (4593952, 16), (4594087, 15),
    (4594573, 17), (4594657, 16), (4595053, 15), (4595212, 17), (4595815, 17), (4596268, 18), (4596681, 16), (4597068, 21),
    (4597461, 16), (4597596, 15), (4598721, 17), (4598904, 16), (4599147, 15), (4600486, 16), (4600513, 18), (4601773, 19),
    (4601889, 15), (4602028, 16), (4602376, 19), (4602451, 15), (4602540, 19), (4603293, 16), (4603350, 16), (4603648, 17),
    (4604458, 15), (4604878, 17), (4605417, 15), (4605418, 20), (4605687, 18), (4605688, 18), (4605745, 16), (4606059, 15),
    (4606209, 23), (4606344, 15), (4606452, 15), (4607290, 17), (4607563, 20), (4608624, 21), (4608831, 16), (4609237, 18),
    (4609882, 15), (4610163, 17), (4610290, 16), (4610305, 15), (4610637, 15), (4610790, 16), (4610925, 19), (4611168, 15),
    (4611169, 15), (4611555, 15), (4612152, 18), (4612395, 16), (4612419, 17), (4612423, 17), (4612492, 16), (4612905, 18),
    (4613122, 18), (4613175, 19), (4613221, 18), (4613232, 15), (4613310, 22), (4613311, 24), (4613548, 15), (4613770, 20),
    (4614147, 20), (4614282, 19), (4614436, 20), (4614537, 20), (4614571, 23), (4614853, 15), (4615498, 33), (4615663, 15),
    (4615714, 16), (4615797, 15), (4615816, 23), (4616302, 16), (4616364, 16), (4616526, 15), (4616545, 15), (4616797, 15),
    (4616850, 15), (4616851, 15), (4616877, 16), (4616946, 16), (4617792, 23), (4618138, 15), (4618225, 16), (4618228, 16),
    (4619053, 19), (4619181, 17), (4619188, 15), (4619559, 17), (4619766, 15), (4619872, 17), (4620331, 15), (4620901, 15),
    (4621495, 17), (4621923, 15), (4622058, 15), (4622059, 18), (4622140, 15), (4622275, 15), (4623106, 16), (4623312, 32),
    (4623438, 15), (4623636, 16), (4624141, 21), (4624168, 15), (4624257, 19), (4625625, 18), (4625626, 18), (4627129, 22),
    (4627206, 23), (4627287, 18), (4628188, 15), (4628857, 17), (4629537, 15), (4630575, 16), (4630926, 19), (4631050, 21),
    (4631260, 15), (4631266, 20), (4631526, 15), (4631700, 15), (4631779, 15), (4631932, 15), (4632060, 15), (4632066, 16),
    (4632580, 17), (4632805, 16), (4632903, 19), (4633038, 15), (4633239, 17), (4633362, 18), (4634419, 18), (4634578, 16),
    (4634883, 16), (4635075, 15), (4635819, 15), (4635921, 15), (4635985, 22), (4636210, 15), (4636291, 15), (4636363, 15),
    (4636434, 16), (4636503, 15), (4637475, 16), (4637611, 17), (4637821, 15), (4637827, 15), (4638871, 16), (4638907, 18),
    (4638910, 19), (4639059, 16), (4639222, 15), (4639419, 16), (4639450, 17), (4639549, 19), (4639554, 18), (4640526, 16),
    (4640679, 16), (4641094, 18), (4641501, 15), (4641823, 16), (4641958, 16), (4641975, 21), (4642065, 17), (4642173, 15),
    (4642482, 23), (4643121, 15), (4644291, 15), (4644900, 19), (4645111, 15), (4645251, 18), (4645552, 17), (4646253, 15),
    (4646413, 15), (4646929, 15), (4647061, 16), (4647226, 15), (4647811, 15), (4647990, 17), (4648062, 16), (4648167, 16),
    (4648197, 19), (4648302, 15), (4648378, 17), (4648476, 16), (4649806, 21), (4649994, 22), (4650301, 15), (4650814, 16),
    (4651048, 16), (4651326, 17), (4651464, 16), (4651761, 20), (4652893, 26), (4652910, 15), (4652914, 16), (4653001, 19),
    (4653531, 17), (4653594, 16), (4653802, 18), (4653865, 15), (4653937, 15), (4654254, 18), (4654669, 16), (4654677, 16),
    (4654693, 20), (4655388, 15), (4655430, 15), (4655955, 15), (4657062, 16), (4657482, 19), (4657747, 17), (4657906, 15),
    (4658590, 16), (4658674, 18), (4659282, 17), (4659454, 15), (4660011, 15), (4660744, 15), (4661127, 16), (4661500, 15),
    (4662747, 16), (4663207, 18), (4663251, 18), (4663623, 18), (4663719, 19), (4663731, 21), (4664182, 16), (4664467, 17),
    (4665108, 16), (4665235, 17), (4665367, 15), (4665394, 16), (4665610, 15), (4665709, 15), (4666495, 18), (4666612, 16),
    (4667745, 15), (4667788, 16), (4668061, 18), (4668223, 15), (4668529, 19), (4668790, 20), (4668903, 25), (4669096, 21),
    (4669438, 17), (4669569, 15), (4670082, 21), (4670221, 15), (4670497, 16), (4670716, 20), (4671361, 16), (4671436, 18),
    (4671495, 17), (4671541, 17), (4671598, 21), (4671625, 17), (4672062, 15), (4672173, 16), (4672525, 16), (4672593, 15),
    (4672659, 15), (4673586, 18), (4674360, 21), (4674468, 18), (4674712, 20), (4674780, 16), (4675320, 20), (4675413, 15),
    (4675492, 15), (4675846, 17), (4675899, 17), (4675900, 18), (4675915, 18), (4675999, 15), (4676043, 17), (4676193, 17),
    (4676238, 24), (4676400, 19), (4677049, 17), (4677052, 19), (4677187, 19), (4677274, 18), (4677600, 15), (4677951, 17),
    (4678033, 26), (4678723, 16), (4679244, 15), (4679559, 15), (4679950, 17), (4680147, 17), (4680463, 24), (4680867, 17),
    (4681476, 17), (4681666, 15), (4682137, 15), (4682361, 15), (4682614, 23), (4682685, 21), (4682890, 15), (4683861, 15),
    (4684266, 21), (4684554, 15), (4684555, 17), (4684558, 21), (4685121, 19), (4685295, 15), (4685377, 15), (4685715, 15),
    (4686178, 19), (4686201, 20), (4686336, 15), (4686337, 17), (4686745, 15), (4686907, 15), (4687105, 16), (4687335, 17),
    (4687842, 18), (4687906, 17), (4687914, 24), (4688037, 15), (4688235, 15), (4689766, 15), (4689900, 16), (4690099, 20),
    (4691044, 15), (4691151, 15), (4691629, 16), (4691637, 19), (4691907, 17), (4691952, 16), (4691965, 19), (4692124, 15),
    (4692207, 17), (4693014, 17), (4694124, 18), (4695582, 17), (4695736, 21), (4696069, 18), (4696246, 17), (4696411, 15),
    (4697136, 16), (4697272, 15), (4697319, 21), (4697464, 16), (4697689, 15), (4697769, 18), (4697797, 17), (4698406, 26),
    (4698513, 18), (4698679, 19), (4698972, 18), (4699242, 16), (4699459, 15), (4699521, 18), (4699830, 24), (4699863, 15),
    (4700188, 18), (4701088, 15), (4701531, 17), (4701820, 17), (4701882, 16), (4702017, 18), (4702062, 16), (4702170, 16),
    (4702887, 17), (4703023, 16), (4704751, 16), (4704759, 19), (4705210, 17), (4705402, 17), (4705462, 18), (4705689, 18),
    (4705905, 15), (4706256, 18), (4706275, 16), (4706290, 15), (4706353, 15), (4706425, 20), (4707246, 15), (4707597, 15),
    (4707670, 17), (4707783, 15), (4708081, 15), (4708125, 15), (4708651, 19), (4708998, 15), (4709205, 15), (4709350, 16),
    (4709658, 15), (4710510, 15), (4710663, 15), (4711081, 18), (4711294, 18), (4711365, 15), (4712530, 17), (4712539, 17),
    (4712562, 19), (4712671, 16), (4713309, 19), (4713615, 15), (4713834, 19), (4714231, 24), (4714366, 16), (4714456, 18),
    (4714779, 15), (4715235, 15), (4715293, 17), (4715694, 15), (4716424, 17), (4716819, 18), (4716954, 16), (4716966, 15),
    (4717002, 15), (4717468, 15), (4718092, 28), (4718151, 19), (4718602, 16), (4718610, 20), (4719006, 15), (4719258, 17),
    (4719582, 16), (4719871, 17), (4719987, 15), (4721214, 19), (4721619, 15), (4722247, 18), (4722256, 18), (4722706, 18),
    (4723219, 15), (4723849, 17), (4723914, 18), (4723956, 15), (4724659, 17), (4724842, 19), (4725148, 16), (4725210, 15),
    (4725577, 15), (4725621, 18), (4725820, 17), (4726296, 16), (4726794, 16), (4726864, 19), (4726929, 16), (4727200, 16),
    (4727335, 15), (4727353, 16), (4727466, 20), (4727601, 23), (4727764, 15), (4728376, 15), (4728403, 18), (4728735, 15),
    (4729540, 15), (4729765, 19), (4729941, 15), (4730250, 16), (4730347, 17), (4730575, 15), (4730977, 15), (4731111, 15),
    (4731168, 15), (4731318, 19), (4732021, 21), (4732222, 15), (4732263, 16), (4732438, 16), (4732533, 16), (4732668, 17),
    (4732915, 16), (4732951, 16), (4733409, 15), (4733634, 16), (4733833, 16), (4734139, 15), (4734541, 23), (4734706, 15),
    (4734867, 17), (4734868, 19), (4734975, 18), (4735092, 15), (4735678, 15), (4737286, 15), (4737738, 16), (4738008, 19),
    (4738014, 16), (4738045, 16), (4738582, 17), (4738806, 19), (4738887, 15), (4739509, 19), (4739547, 18), (4739809, 18),
    (4739823, 16), (4739824, 17), (4739916, 15), (4739959, 17), (4740769, 15), (4741131, 15), (4741248, 16), (4741428, 17),
    (4741479, 17), (4741536, 17), (4741537, 17), (4741939, 15), (4742112, 16), (4743157, 18), (4743198, 16), (4743468, 18),
    (4743532, 15), (4743597, 15), (4744542, 18), (4744606, 17), (4745055, 17), (4745071, 16), (4745503, 16), (4746154, 20),
    (4746231, 19), (4746286, 17), (4746883, 15), (4747018, 18), (4747356, 15), (4747491, 17), (4747620, 17), (4748364, 19),
    (4749024, 16), (4749336, 18), (4749798, 16), (4750050, 15), (4750164, 15), (4750168, 15), (4750204, 25), (4750357, 19),
    (4750897, 15), (4751103, 16), (4751415, 15), (4751416, 16), (4752063, 15), (4752540, 15), (4752675, 19), (4753443, 16),
    (4753512, 16), (4754083, 20), (4754172, 28), (4754326, 16), (4754647, 16), (4754979, 16), (4755267, 15), (4755460, 15),
    (4756009, 19), (4756648, 15), (4756818, 15), (4756962, 22), (4757412, 15), (4757652, 19), (4757728, 20), (4757950, 19),
    (4758265, 21), (4758508, 15), (4759192, 16), (4759230, 15), (4759599, 17), (4759915, 21), (4760163, 16), (4760364, 19),
    (4760985, 17), (4761022, 15), (4761346, 15), (4761666, 25), (4761838, 15), (4762134, 17), (4762593, 16), (4762840, 15),
    (4763299, 19), (4763322, 19), (4763407, 20), (4763881, 15), (4764351, 16), (4764576, 16), (4764852, 15), (4764954, 15),
    (4765305, 15), (4765402, 17), (4765909, 20), (4766160, 15), (4766400, 15), (4766538, 16), (4766646, 19), (4767618, 15),
    (4767700, 15), (4767984, 16), (4768497, 20), (4769562, 15), (4769956, 18), (4770130, 15), (4770343, 15), (4770462, 21),
    (4770894, 17), (4770940, 15), (4771008, 15), (4771075, 17), (4771099, 16), (4771692, 19), (4771720, 19), (4771866, 15),
    (4771899, 18), (4772034, 16), (4772038, 17), (4772116, 16), (4772200, 18), (4772352, 16), (4772775, 19), (4772883, 15),
    (4773069, 16), (4773135, 19), (4773280, 17), (4773486, 15), (4773574, 15), (4773691, 15), (4773735, 21), (4774215, 18),
    (4774465, 16), (4776015, 16), (4776931, 18), (4777330, 16), (4777581, 18), (4777704, 17), (4777795, 15), (4778919, 15),
    (4778959, 19), (4779031, 16), (4779324, 16), (4779328, 16), (4779387, 16), (4779522, 15), (4779822, 15), (4780497, 17),
    (4780551, 15), (4781632, 20), (4781758, 15), (4782406, 15), (4782546, 15), (4782612, 20), (4782757, 16), (4782898, 16),
  ]

/-- KERNEL RECEIPT (LEVEL 14, THE KILL COLUMNS): the table lists the search result of every class below 3 ^ 14 (16384 modular searches from column 15, cut at the first digit 2). -/
theorem kills_fourteen : (classesOf 14).map (fun r => (r, R15D.killFrom r 15 31)) = killsFourteen := by
  decide

/-- KERNEL RECEIPT: the entries at the cap 46 are the paid classes 0, 1 and 4 only; every other class has its first digit 2 at or after column 15 in a column at most 45. -/
theorem kills_fourteen_cap :
    (killsFourteen.all (fun rc => decide (rc.2 < 46 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- KERNEL RECEIPT: every entry other than the paid classes lies in a column at most 3 · D + 3, where D is the digit count of its class (the fuelled counter `R4A.Dfuel 14`, which is `R4A.D` below 3 ^ 14). -/
theorem kills_fourteen_bound :
    (killsFourteen.all (fun rc => decide (rc.2 ≤ 3 * R4A.Dfuel 14 rc.1 + 3 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- KERNEL RECEIPT: every entry other than the paid classes lies at or before column 42. -/
theorem kills_fourteen_max :
    (killsFourteen.all (fun rc => decide (rc.2 ≤ 42 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- KERNEL RECEIPT: the only entry at column 42 or beyond it, other than the paid entries at the cap, is the class 4538457. -/
theorem kills_fourteen_maximiser :
    (killsFourteen.all (fun rc => decide (rc.1 = 4538457 ∨ rc.2 < 42 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4))) = true := by
  decide

/-- THE QUIET EXPONENTS BELOW 3 ^ 14: the exponents K < 3 ^ 14 whose power 4 ^ K has no ternary digit 2 are exactly 0, 1 and 4 (the paid exponents).  A quiet exponent K < 3 ^ 14 is a member of level 15 of the survivor tree, hence a class of the table, so its pair is an entry of the kill table; a hit of the search below the cap would be a digit 2 of a quiet power, so the entry sits at the cap 46, and the entries at the cap are the paid classes (`kills_fourteen_cap`).  (The modular filter through column 45 of every class, the receipt of level 12, is not repeated at this level: the kill table certifies the same set at about a sixth of the kernel work.) -/
theorem quiet_below_three_pow_fourteen : ∀ K, K < 3 ^ 14 → (R1D.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  quiet_of_kill_table 14 31 R11B.mem_fourteen killsFourteen kills_fourteen
    (R15D.all_decide_imp (fun rc => rc.2 < 46 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsFourteen kills_fourteen_cap)

/-- The same statement in the vocabulary of the quiet tree (`R1C.quiet` of r1c_tree_gate.lean is the same predicate as `R1D.quiet`). -/
theorem quiet_tree_below_three_pow_fourteen : ∀ K, K < 3 ^ 14 → (R1C.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  fun K hK => Iff.rfl.trans (quiet_below_three_pow_fourteen K hK)

/-- The same statement in the survivor tree: for 1 ≤ K < 3 ^ 14, K is a member of its own level 2 · K (`R1C.quiet_iff_surv`) exactly when K is 1 or 4. -/
theorem surv_below_three_pow_fourteen : ∀ K, 1 ≤ K → K < 3 ^ 14 → (K ∈ surv (2 * K) ↔ K = 1 ∨ K = 4) := by
  intro K hK hKlt
  have h1 : R1C.quiet (4 ^ K) ↔ K ∈ surv (2 * K) := R1C.quiet_iff_surv K hK
  have h2 : R1C.quiet (4 ^ K) ↔ (K = 0 ∨ K = 1 ∨ K = 4) :=
    Iff.rfl.trans (quiet_below_three_pow_fourteen K hKlt)
  rw [← h1, h2]
  constructor
  · rintro (rfl | rfl | rfl)
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- THE GATE BELOW 3 ^ 14: every exponent 5 ≤ K < 3 ^ 14 owns a column of 4 ^ K carrying the digit 2. -/
theorem gate_below_three_pow_fourteen : ∀ K, 5 ≤ K → K < 3 ^ 14 → ∃ p, d p (4 ^ K) = 2 := by
  intro K hK5 hK
  have h : ¬ R1D.quiet (4 ^ K) := by
    intro hq
    rcases (quiet_below_three_pow_fourteen K hK).mp hq with h | h | h <;> omega
  exact (R1C.not_quiet_iff (4 ^ K)).mp h

/-- The gate form: no exponent 5 ≤ K < 3 ^ 14 is quiet. -/
theorem not_quiet_below_three_pow_fourteen : ∀ K, 5 ≤ K → K < 3 ^ 14 → ¬ R1D.quiet (4 ^ K) := by
  intro K hK5 hK hq
  rcases (quiet_below_three_pow_fourteen K hK).mp hq with h | h | h <;> omega

/-- THE SHADOWS BELOW 3 ^ 14 (`R4D.Shadow` of r4d_element.lean is the quietness of the power): the shadows below 3 ^ 14 are exactly 0, 1 and 4. -/
theorem shadow_below_three_pow_fourteen : ∀ K, K < 3 ^ 14 → (R4D.Shadow K ↔ K = 0 ∨ K = 1 ∨ K = 4) :=
  fun K hK => Iff.rfl.trans (quiet_below_three_pow_fourteen K hK)

/-- THE CANTORIAN POWERS BELOW 3 ^ 14: the Cantorian exponents of the monolith (`R14B.CantorianPower`) below 3 ^ 14 are exactly 0, 1 and 4 (`R14B.cantorian_iff_shadow`). -/
theorem cantorian_below_three_pow_fourteen : ∀ m, m < 3 ^ 14 → (R14B.CantorianPower m ↔ m = 0 ∨ m = 1 ∨ m = 4) :=
  fun m hm => (R14B.cantorian_iff_shadow m).trans (shadow_below_three_pow_fourteen m hm)

/-- THE MONOLITH'S STATEMENT BELOW THE NEW BASE: for every n ≥ 9 with n / 2 < 3 ^ 14 the power 2 ^ n carries a ternary digit 2.  An odd n is loud (`R1D.odd_loud`); an even n is the power 4 ^ (n / 2) with n / 2 ≥ 5 (`R1D.two_pow_even`).  The form with the hypothesis 2 ^ n < 3 ^ 14 (the corollary below) is weaker: it stops at n = 22, whereas n / 2 < 3 ^ 14 covers every even n with n / 2 below the base. -/
theorem erdos_receipt_fourteen : ∀ n, 9 ≤ n → n / 2 < 3 ^ 14 → R1D.noTernaryTwo (2 ^ n) = false := by
  intro n hn hK
  by_cases hodd : n % 2 = 1
  · exact R1D.odd_loud n hodd
  · have heven : n % 2 = 0 := by omega
    have hK5 : 5 ≤ n / 2 := by omega
    obtain ⟨p, hp⟩ := gate_below_three_pow_fourteen (n / 2) hK5 hK
    apply (R1D.noTernaryTwo_false_iff (2 ^ n)).mpr
    refine ⟨p, ?_⟩
    rw [R1D.two_pow_even n heven]
    exact hp

/-- The weaker form of the research note: for every n ≥ 9 with 2 ^ n < 3 ^ 14 the power 2 ^ n is loud (this hypothesis stops at n = 22, since 2 ^ 23 > 3 ^ 14). -/
theorem erdos_receipt_fourteen_literal : ∀ n, 9 ≤ n → 2 ^ n < 3 ^ 14 → R1D.noTernaryTwo (2 ^ n) = false := by
  intro n hn hlt
  have h3 : (3 : Nat) ^ 14 = 4782969 := by decide
  have hpow : 4782969 < (2 : Nat) ^ 23 := by decide
  refine erdos_receipt_fourteen n hn ?_
  rw [h3]
  rw [h3] at hlt
  apply Classical.byContradiction
  intro hcon
  have hn' : 23 ≤ n := by omega
  have hle : 2 ^ 23 ≤ 2 ^ n :=
    Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < (2 : Nat))) (Nat.pow_dvd_pow 2 hn')
  omega

/-- THE KILL COLUMN BELOW 3 ^ 14 IS AT MOST 42.  A class of level 15 with kill column c has c at most the entry of its row of the table (`kill_le_entry`), and the entry is at most 42 unless the class is paid (a paid class has no kill column); an exponent that is not a class of the level has its first digit 2 at a column at most 14 (`R11B.fire_row_of_table`). -/
theorem kill_column_max_fourteen_all : ∀ K, K < 3 ^ 14 → ∀ c, R4A.killColumn K = some c → c ≤ 42 :=
  kill_max_of_table 14 31 42 R11B.mem_fourteen killsFourteen kills_fourteen
    (R15D.all_decide_imp (fun rc => rc.2 < 46 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsFourteen kills_fourteen_cap)
    (R15D.all_decide_imp (fun rc => rc.2 ≤ 42 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsFourteen kills_fourteen_max)
    (by decide)

/-- The form with the hypothesis 5 ≤ K (the kill column bound named in the statement). -/
theorem kill_column_max_fourteen : ∀ K c, 5 ≤ K → K < 3 ^ 14 → R4A.killColumn K = some c → c ≤ 42 :=
  fun K c _ hK hc => kill_column_max_fourteen_all K hK c hc

/-- THE MAXIMISER OF THE KILL COLUMN BELOW 3 ^ 14: K = 4538457 has kill column 42 (`R7C.kill_4538457`) and it lies below 3 ^ 14. -/
theorem maximiser_fourteen : R4A.killColumn 4538457 = some 42 ∧ 4538457 < 3 ^ 14 :=
  ⟨R7C.kill_4538457, by decide⟩

/-- The maximiser is unique below 3 ^ 14. -/
theorem maximiser_fourteen_unique : ∀ K, K < 3 ^ 14 → R4A.killColumn K = some 42 → K = 4538457 :=
  maximiser_of_table 14 31 42 4538457 R11B.mem_fourteen killsFourteen kills_fourteen
    (R15D.all_decide_imp (fun rc => rc.2 < 46 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsFourteen kills_fourteen_cap)
    (R15D.all_decide_imp (fun rc => rc.1 = 4538457 ∨ rc.2 < 42 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsFourteen kills_fourteen_maximiser)
    (by decide)

/-- THE KILL BOUND BELOW 3 ^ 14: every exponent 5 ≤ K < 3 ^ 14 has a digit 2 in a column at most 3 · D(K) + 3 (the candidate kill bound `R7C.KillBound5` below the new base).  A class of the level reads its row of the table (`R4A.D_fuel`: the digit count is the fuelled counter at fuel 14); an exponent below 501 is covered by the receipt of round 7 (`R7C.kill_bound5_501`); an exponent 501 ≤ K that is not a class of the level has its first digit 2 at a column at most 14 ≤ 21 = 3 · 6 + 3 ≤ 3 · D(K) + 3 (D is monotone and D 501 = 6). -/
theorem kill_bound5_below_three_pow_fourteen : ∀ K, 5 ≤ K → K < 3 ^ 14 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2 :=
  kill_bound_of_table 14 31 R11B.mem_fourteen killsFourteen kills_fourteen
    (R15D.all_decide_imp (fun rc => rc.2 < 46 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsFourteen kills_fourteen_cap)
    (R15D.all_decide_imp (fun rc => rc.2 ≤ 3 * R4A.Dfuel 14 rc.1 + 3 ∨ rc.1 = 0 ∨ rc.1 = 1 ∨ rc.1 = 4) killsFourteen kills_fourteen_bound)
    (by decide)

/-- REFUTED FORM: the kill bound cannot be sharpened to 3 · D(K) + 2 below 3 ^ 14.  The kill column of K = 567 is 21 (`R7C.kill_567`) and 3 · D(567) + 2 = 20, so no column at most 3 · D(K) + 2 carries the digit 2 of 4 ^ 567; 567 is the smallest counterexample (the other one below 3 ^ 14 is K = 124984 with the kill column 36 = 3 · 11 + 3). -/
theorem kill_bound_3D2_below_three_pow_fourteen_refuted :
    ¬ (∀ K, 5 ≤ K → K < 3 ^ 14 → ∃ p, p ≤ 3 * R4A.D K + 2 ∧ d p (4 ^ K) = 2) := by
  intro h
  obtain ⟨p, hp, hdp⟩ := h 567 (by decide) (by decide)
  obtain ⟨_, _, hlow⟩ := R4A.killColumn_some 567 21 R7C.kill_567
  have hge : 21 ≤ p := Nat.not_lt.mp fun hlt => hlow p hlt hdp
  rw [R7C.record_567.2.2] at hp
  omega


/-- The adjacent pairs of the classes below 3 ^ 14: the children of the pairs of the classes below 3 ^ 13 (`pairsBelowThirteen`) by the admissible lift digits (`pairChildren 13`), in ascending order (`R11B.msort`); 610 = fib 15 pairs with the paid pair (0, 1) first. -/
def pairsBelowFourteen : List Nat :=
  R11B.msort (pairsBelowThirteen.flatMap (pairChildren 13))

/-- The pairs of the list are exactly the pairs of classes of level 15 (`mem_msort_pairChildren`). -/
theorem mem_pairsBelowFourteen (x : Nat) : x ∈ pairsBelowFourteen ↔ (x ∈ surv 15 ∧ x + 1 ∈ surv 15) :=
  mem_msort_pairChildren 13 (by decide) pairsBelowThirteen
    (fun r hr => (mem_pairsBelowThirteen r).mp hr) (fun r h1 h2 => (mem_pairsBelowThirteen r).mpr ⟨h1, h2⟩) x

/-- The number of adjacent pairs of the classes below 3 ^ 14 is fib 15 = 610 (the kernel sorts the 610 children and counts them; the count of the pair tree of R15D is `R15D.count_pairs_level`). -/
theorem pairs_below_fourteen_count : pairsBelowFourteen.length = R5A.fib 15 := by
  rfl

/-- KERNEL RECEIPT: one member of every pair other than the paid pair has its first digit 2 at a column at most 25 (the search from column 15 over the columns 15..25 suffices; the kernel sorts the children and evaluates the search for the 609 pairs). -/
theorem pairs_below_fourteen_die :
    ((pairsBelowFourteen.filter (fun r => decide (0 < r))).all
      (fun r => decide (pairDiesFrom r 15 11 25))) = true := by
  decide

/-- NO ADJACENT QUIET POWERS BELOW 3 ^ 14: no exponent 1 ≤ K < 3 ^ 14 gives two consecutive quiet powers 4 ^ K and 4 ^ (K + 1).  A pair of quiet powers below 3 ^ 14 is a pair of classes of level 15 (`mem_pairsBelowFourteen`), hence an entry of the list, and one of its members carries the digit 2 at a column at most 25. -/
theorem no_adjacent_below_three_pow_fourteen : ∀ K, 1 ≤ K → K < 3 ^ 14 →
    ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1))) :=
  no_adjacent_of_pairs 14 11 25 (by decide) pairsBelowFourteen (mem_pairsBelowFourteen) pairs_below_fourteen_die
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
#print axioms mem_pairsBelowThirteen
#print axioms pairs_below_thirteen_die
#print axioms no_adjacent_below_three_pow_thirteen

#print axioms kills_fourteen
#print axioms kills_fourteen_cap
#print axioms kills_fourteen_bound
#print axioms kills_fourteen_max
#print axioms kills_fourteen_maximiser
#print axioms quiet_below_three_pow_fourteen
#print axioms quiet_tree_below_three_pow_fourteen
#print axioms surv_below_three_pow_fourteen
#print axioms gate_below_three_pow_fourteen
#print axioms not_quiet_below_three_pow_fourteen
#print axioms shadow_below_three_pow_fourteen
#print axioms cantorian_below_three_pow_fourteen
#print axioms erdos_receipt_fourteen
#print axioms erdos_receipt_fourteen_literal
#print axioms kill_column_max_fourteen_all
#print axioms kill_column_max_fourteen
#print axioms maximiser_fourteen
#print axioms maximiser_fourteen_unique
#print axioms kill_bound5_below_three_pow_fourteen
#print axioms kill_bound_3D2_below_three_pow_fourteen_refuted
#print axioms pairs_below_fourteen_count
#print axioms mem_pairsBelowFourteen
#print axioms pairs_below_fourteen_die
#print axioms no_adjacent_below_three_pow_fourteen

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
#print axioms mem_pairChildren
#print axioms mem_pairsThirteen
#print axioms mem_flatMap_pairChildren
#print axioms mem_msort_pairChildren

end R18B
