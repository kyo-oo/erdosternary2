/-
rA15b_deep24.lean — SELECTOR ROUND r15b — THE KILL COLUMN THROUGH D = 24: THE TREE LAW OF THE KILL
COLUMN (DOMINATION ALONG THE LIFTS, THE TAIL COUNTS OF THE LEVELS, THE LEVEL-13 TABLE AS A LOWER
BOUND) AND KERNEL RECEIPTS FOR THE MAXIMISERS OF THE DEEP LEVELS (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1c_tree_gate`, `r4a_kill`, `r7b_modpow`,
`r7c_records`, `rA11b_tables`, all of them earlier lane modules). No placeholders, no new axioms, no
kernel-bypass tactics, and NO `exponentiation.threshold` option: the default (256) stays in force
throughout the file. The kernel never forms 4 ^ K: every receipt is a kernel evaluation of a closed
statement through `R7B.digitMod` (`digitMod K p = d p (4 ^ K)`).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
Kill column: `R4A.killColumn K = some c`, the least column c of 4 ^ K carrying the digit 2 (`none`
exactly when 4 ^ K is quiet). Digit count: `R4A.D K`.
Survivor tree: `x ∈ surv (n + 1) ↔ x < 3 ^ n ∧ quietN (n + 1) x`, where `quietN (n + 1) x` says that
the columns 0 .. n of 4 ^ x carry no digit 2 (quiet_tree.lean); level n + 2 is the set of lifts
`lift n r t = r + t * 3 ^ n` (t = 0, 1, 2) of the members r of level n + 1 whose column n + 1 is not
the digit 2 (`quiet_lift_iff`, `odometer`: the column n + 1 of a lift is (column n + 1 of 4 ^ r + t) % 3).

Contents.
  1. The tree law of the kill column (unconditional, every level):
     `lift_mem_surv` (a lift whose new column is not 2 is a member of the next level, with the
     residue of its class), `kill_lift_mono` (a member r of level D + 1 with kill column c owns a
     lift in level D + 2 whose kill column, whenever it exists, is at least c), `kill_lift_step`
     (the same step for every member, without a kill column hypothesis: whenever the kill column of
     the lift exists, the kill column of r exists and is at most it), `kill_descendants` (the step
     iterated: every member of level D + 1 owns, at every deeper level E + 1, a member with its
     residue modulo 3 ^ D that dominates its kill column in that sense).
  2. The tail counts of the levels: `tail L M`, the members of level L + 1 whose kill column,
     whenever it exists, is at least M; `mem_tail`; `tail_descendant`; `tail_length_mono` (for
     D ≤ E the tail of level D + 1 is at most as long as the tail of level E + 1: the number of
     survivors whose kill column reaches a column M never decreases with the level);
     `tail_thirteen` (the tail of level 13 is the count of the entries of the ascending level-13
     table `R11B.levelUp 13` with that property) and `tail_ge_table` (for D ≥ 13 that table count is
     a lower bound for the tail count of level D + 1).
  3. Kernel receipts for the maximisers of the kill column below 3 ^ 23 and 3 ^ 24 (exact
     arithmetic, `../scripts/r15b_research.py`): `record_<K>` (no digit 2 below the kill column,
     digit 2 in the kill column, digit count), `kill_<K>` (the kill column) and `mem_surv_<K>`
     (membership of the survivor level of the kill column, `R7C.mem_surv_of_kill`).

Exact-arithmetic cross-check: `../scripts/r15b_check.py` (every universal statement on all members
of the levels up to surv 13, all below 3 ^ 13: 101 969 matches, 0 mismatches; with `--deep` the
maximiser claims of the receipts are recomputed by a second construction of the residues of the
survivors, the lift identity 4 ^ (r + t · 3 ^ n) = 4 ^ r · (4 ^ (3 ^ n)) ^ t modulo 3 ^ m, which
reproduces the kill-column distributions of the levels 23 and 24 member by member).

Research facts (exact arithmetic, `../scripts/r15b_research.py`; the maximum of the kill column
over K < 3 ^ D, its smallest maximiser, the number of K < 3 ^ D with c (K) ≥ 3 D and the largest
c (K) − 3 D):
  D = 22: 62 at K = 28235272252 (`R7C.record_28235272252`), 0, − 4;
  D = 23: 65 at K = 83500028338 (the only maximiser), 0, − 4;
  D = 24: 67 at K = 100814614518 (the only maximiser), 0, − 5 (16 777 216 survivors).
Through D = 24 the candidate bound `R7C.KillBound5` (c (K) ≤ 3 D (K) + 3) has no violation (its
equality cases are still K = 567 and K = 124984 only); the maximum tracks the random model
D + log_{3/2} (2 ^ D) = 2.71 D (62 / 59.6, 65 / 62.3, 67 / 65.0). Over the survivors of a level
the excess c (r) − D is geometric with ratio 2 / 3 (the tail fits 0.6646 at D = 23 and 0.6666 at
D = 24; mean 3.000), and the tail counts grow with the level, as `tail_length_mono` predicts
(0 violations on 16 777 146 members and 1092 (level, M) pairs). The first Happy column H (r) (the
least column where 4 ^ r and 4 ^ (r + 1) both carry the digit 2) is NOT geometric with ratio
2 / 3 over the survivors: H (r) − D has the ratio 0.827 (tail fits 0.8268 and 0.8266), the growth
rate 2.4812 / 3 of the obstruction language of rA12a_happy.lean; H = c for 50.00 % of the
survivors, H − c = 2 never occurs, and the largest first Happy column below 3 ^ 24 is 114
(K = 98533766817); every survivor below 3 ^ 24 owns one below column 151.

Refuted forms (exact arithmetic, `../scripts/r15b_check.py`; smallest counterexamples):
  * "for every member r of level D + 1 with kill column c there is a lift r + t · 3 ^ D with
    t ≠ 0 in level D + 2 whose kill column, whenever it exists, is at least c" — false; the
    non-trivial lifts own fresh digits above column D + 1 (the odometer law fixes column D + 1
    only).  Smallest counterexample: D = 3, r = 12 (kill column 10); its non-trivial lifts in
    level 5 are 39 (kill column 5) and 66 (kill column 4).  1158 members of the levels up to
    surv 12 are counterexamples (`../scripts/r15b_check.py`, section 4).
  * "the number of members of level L + 1 whose kill column EXISTS and is at least M never decreases
    with the level" is not provable from the lane's laws alone: a lift may be a quiet exponent,
    which has no kill column.  The provable form `tail_length_mono` counts the quiet exponents
    (members of every level) on both sides.
-/

import spine
import quiet_tree
import r1c_tree_gate
import r4a_kill
import r7b_modpow
import r7c_records
import rA11b_tables

-- The receipts nest bounded-quantifier steps over at most 80 columns; the recursion depth and the
-- heartbeat budget of the elaborator are raised for them (the kernel has no such limits). No
-- `exponentiation.threshold` is set anywhere.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace R15B

/-! ### 1. Lifts of a member of a level -/

/-- A LIFT WHOSE NEW COLUMN IS NOT 2 IS A MEMBER OF THE NEXT LEVEL. If r is a member of level D + 1
(r < 3 ^ D and the columns 0 .. D of 4 ^ r carry no digit 2) and t < 3 is a digit whose lift
r + t · 3 ^ D keeps column D + 1 free of the digit 2, then the lift is a member of level D + 2, and
it has the residue r modulo 3 ^ D. -/
theorem lift_mem_surv (D r t : Nat) (hr : r ∈ surv (D + 1)) (ht : t < 3)
    (hne : d (D + 1) (4 ^ (lift D r t)) ≠ 2) :
    lift D r t ∈ surv (D + 2) ∧ lift D r t % 3 ^ D = r % 3 ^ D := by
  obtain ⟨hlt, hq⟩ := (surv_mem D r).mp hr
  have hpow : 3 ^ (D + 1) = 3 ^ D * 3 := Nat.pow_succ 3 D
  have hle : t * 3 ^ D ≤ 2 * 3 ^ D := Nat.mul_le_mul_right _ (show t ≤ 2 by omega)
  have hbound : lift D r t < 3 ^ (D + 1) := by
    dsimp [lift]
    rw [hpow]
    omega
  refine ⟨(surv_mem (D + 1) (lift D r t)).mpr ⟨hbound, (quiet_lift_iff D r t).mpr ⟨hq, hne⟩⟩, ?_⟩
  show (r + t * 3 ^ D) % 3 ^ D = r % 3 ^ D
  exact Nat.add_mul_mod_self_right r t (3 ^ D)

/-- THE KILL COLUMN IS DOMINATED ALONG THE TREE. Let r be a member of level D + 1 whose kill
column is c. Then there is a lift r' of r (one of r, r + 3 ^ D, r + 2 · 3 ^ D) that is a member of
level D + 2 and whose kill column, whenever it exists, is at least c. If column D + 1 of 4 ^ r
carries the digit 2 then c = D + 1 and the lift r + 3 ^ D has its kill column beyond column D + 1
(the odometer law: its column D + 1 is 0); otherwise r itself is a member of level D + 2. REFUTED
FORM: "the lift can be chosen different from r" is false (`../scripts/r15b_check.py`, section 4). -/
theorem kill_lift_mono (D : Nat) (r : Nat) (hr : r ∈ surv (D + 1)) (c : Nat)
    (hc : R4A.killColumn r = some c) :
    ∃ r', r' ∈ surv (D + 2) ∧ r' % 3 ^ D = r % 3 ^ D ∧ ∀ c', R4A.killColumn r' = some c' → c ≤ c' := by
  have hDc : D + 1 ≤ c := R7C.kill_ge_of_surv r D hr c hc
  obtain ⟨hlt, hq⟩ := (surv_mem D r).mp hr
  obtain ⟨_, _, hlow⟩ := R4A.killColumn_some r c hc
  by_cases ha : d (D + 1) (4 ^ r) = 2
  · have hc1 : c = D + 1 := Nat.le_antisymm (Nat.not_lt.mp fun hlt' => hlow (D + 1) hlt' ha) hDc
    have hne : d (D + 1) (4 ^ (lift D r 1)) ≠ 2 := by
      rw [odometer D r 1, ha]
      decide
    have hmem : lift D r 1 ∈ surv (D + 2) := (lift_mem_surv D r 1 hr (by decide) hne).1
    refine ⟨lift D r 1, hmem, Nat.add_mul_mod_self_right r 1 (3 ^ D), ?_⟩
    intro c' hc'
    have h := R7C.kill_ge_of_surv (lift D r 1) (D + 1) hmem c' hc'
    omega
  · have hmem : r ∈ surv (D + 2) := by
      refine (surv_mem (D + 1) r).mpr ⟨?_, ?_⟩
      · exact Nat.lt_of_lt_of_le hlt (R1C.three_pow_le_of_le (show D ≤ D + 1 by omega))
      · intro q hq'
        by_cases hqE : q = D + 1
        · subst hqE
          exact ha
        · exact hq q (by omega)
    exact ⟨r, hmem, rfl, fun c' hc' => by
      have hcc : c = c' := Option.some.inj (hc.symm.trans hc')
      omega⟩

/-- THE STEP ALONG A LIFT, FOR EVERY MEMBER OF A LEVEL. For every member r of level E + 1 there is
a lift r' of r (one of r, r + 3 ^ E, r + 2 · 3 ^ E) that is a member of level E + 2 such that
whenever the kill column of r' exists, the kill column of r exists and is at most it. No kill column
hypothesis is needed: a member without a kill column (a quiet exponent) is its own lift. -/
theorem kill_lift_step (E : Nat) (r : Nat) (hr : r ∈ surv (E + 1)) :
    ∃ r', r' ∈ surv (E + 2) ∧ r' % 3 ^ E = r % 3 ^ E ∧
      ∀ c', R4A.killColumn r' = some c' → ∃ c, R4A.killColumn r = some c ∧ c ≤ c' := by
  obtain ⟨hlt, hq⟩ := (surv_mem E r).mp hr
  by_cases ha : d (E + 1) (4 ^ r) = 2
  · -- column E + 1 of 4 ^ r carries the digit 2: the kill column of r is E + 1 and the lift by 1
    -- survives with its kill column beyond column E + 1
    have hr0 : r ≠ 0 := by
      intro h0
      subst h0
      exact absurd ha (R7C.digit_pow_zero_ne_two (E + 1))
    obtain ⟨c, hc, _⟩ := R7C.killColumn_of_hasTwoBelow r (E + 2) (by omega) ⟨E + 1, by omega, ha⟩
    have hEc : E + 1 ≤ c := R7C.kill_ge_of_surv r E hr c hc
    obtain ⟨_, _, hlow⟩ := R4A.killColumn_some r c hc
    have hc1 : c = E + 1 := Nat.le_antisymm (Nat.not_lt.mp fun hlt' => hlow (E + 1) hlt' ha) hEc
    have hne : d (E + 1) (4 ^ (lift E r 1)) ≠ 2 := by
      rw [odometer E r 1, ha]
      decide
    have hmem : lift E r 1 ∈ surv (E + 2) := (lift_mem_surv E r 1 hr (by decide) hne).1
    refine ⟨lift E r 1, hmem, Nat.add_mul_mod_self_right r 1 (3 ^ E), ?_⟩
    intro c' hc'
    have h := R7C.kill_ge_of_surv (lift E r 1) (E + 1) hmem c' hc'
    exact ⟨c, hc, by omega⟩
  · -- column E + 1 of 4 ^ r is free of the digit 2: r is its own lift by 0
    have hmem : r ∈ surv (E + 2) := by
      refine (surv_mem (E + 1) r).mpr ⟨?_, ?_⟩
      · exact Nat.lt_of_lt_of_le hlt (R1C.three_pow_le_of_le (show E ≤ E + 1 by omega))
      · intro q hq'
        by_cases hqE : q = E + 1
        · subst hqE
          exact ha
        · exact hq q (by omega)
    exact ⟨r, hmem, rfl, fun c' hc' => ⟨c', hc', Nat.le_refl c'⟩⟩

/-- THE DESCENDANTS OF A MEMBER OF A LEVEL. For D ≤ E and every member r of level D + 1 there is a
member r' of level E + 1 with the residue of r modulo 3 ^ D (a descendant of r in the survivor
tree) such that whenever the kill column of r' exists, the kill column of r exists and is at most
it. In particular: a member whose kill column is at least M owns, at every deeper level, a member
with its residue whose kill column is at least M whenever it exists (`tail_descendant`). -/
theorem kill_descendants (D : Nat) : ∀ (E : Nat), D ≤ E → ∀ r : Nat, r ∈ surv (D + 1) →
    ∃ r', r' ∈ surv (E + 1) ∧ r' % 3 ^ D = r % 3 ^ D ∧
      ∀ c', R4A.killColumn r' = some c' → ∃ c, R4A.killColumn r = some c ∧ c ≤ c' := by
  intro E
  induction E with
  | zero =>
      intro hDE r hr
      have hD : D = 0 := Nat.le_zero.mp hDE
      subst hD
      exact ⟨r, hr, rfl, fun c' hc' => ⟨c', hc', Nat.le_refl c'⟩⟩
  | succ E ih =>
      intro hDE r hr
      by_cases hDE' : D = E + 1
      · subst hDE'
        exact ⟨r, hr, rfl, fun c' hc' => ⟨c', hc', Nat.le_refl c'⟩⟩
      · have hD : D ≤ E := by omega
        obtain ⟨r', hr', hmod, hdom⟩ := ih hD r hr
        obtain ⟨r'', hr'', hmod', hdom'⟩ := kill_lift_step E r' hr'
        refine ⟨r'', hr'', ?_, ?_⟩
        · calc r'' % 3 ^ D = (r'' % 3 ^ E) % 3 ^ D :=
                (Nat.mod_mod_of_dvd r'' (Nat.pow_dvd_pow 3 hD)).symm
            _ = (r' % 3 ^ E) % 3 ^ D := by rw [hmod']
            _ = r' % 3 ^ D := Nat.mod_mod_of_dvd r' (Nat.pow_dvd_pow 3 hD)
            _ = r % 3 ^ D := hmod
        · intro c' hc'
          obtain ⟨c₁, hc₁, hle₁⟩ := hdom' c' hc'
          obtain ⟨c, hc, hle⟩ := hdom c₁ hc₁
          exact ⟨c, hc, Nat.le_trans hle hle₁⟩

/-! ### 2. The tail counts of the levels -/

/-- THE TAIL OF A LEVEL. The members of level L + 1 whose kill column, whenever it exists, is at
least M. The quiet exponents (members of every level) satisfy every bound and are counted on every
level; a member with kill column c is in the tail exactly when M ≤ c. -/
def tail (L M : Nat) : List Nat :=
  (surv (L + 1)).filter (fun r => decide (∀ c, R4A.killColumn r = some c → M ≤ c))

/-- Membership in the tail. -/
theorem mem_tail (L M r : Nat) :
    r ∈ tail L M ↔ (r ∈ surv (L + 1) ∧ ∀ c, R4A.killColumn r = some c → M ≤ c) := by
  unfold tail
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, of_decide_eq_true h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, decide_eq_true h2⟩

/-- A member of a tail owns a member of the deeper tail with its residue. -/
theorem tail_descendant (D E M : Nat) (hDE : D ≤ E) (r : Nat) (hr : r ∈ tail D M) :
    ∃ r', r' ∈ tail E M ∧ r' % 3 ^ D = r % 3 ^ D := by
  obtain ⟨hs, hb⟩ := (mem_tail D M r).mp hr
  obtain ⟨r', hr', hmod, hdom⟩ := kill_descendants D E hDE r hs
  refine ⟨r', (mem_tail E M r').mpr ⟨hr', ?_⟩, hmod⟩
  intro c' hc'
  obtain ⟨c, hc, hle⟩ := hdom c' hc'
  exact Nat.le_trans (hb c hc) hle

/-- THE TAIL COUNTS DO NOT DECREASE WITH THE LEVEL. For D ≤ E the number of members of level D + 1
whose kill column, whenever it exists, is at least M is at most the number of members of level E + 1
with that property: every member of the first tail owns a member of the second tail with its residue
modulo 3 ^ D (`tail_descendant`), and two members of level D + 1 with the same residue modulo 3 ^ D
are equal. So the number of survivors whose kill column reaches a given column M never decreases
when the level grows (exact arithmetic: the tails grow like 3 ^ L, `../scripts/r15b_research.py`). -/
theorem tail_length_mono (D E M : Nat) (hDE : D ≤ E) : (tail D M).length ≤ (tail E M).length := by
  have key : ∀ r : Nat, ∃ r', r ∈ tail D M → (r' ∈ tail E M ∧ r' % 3 ^ D = r % 3 ^ D) := by
    intro r
    by_cases hr : r ∈ tail D M
    · exact ⟨(tail_descendant D E M hDE r hr).choose, fun _ => (tail_descendant D E M hDE r hr).choose_spec⟩
    · exact ⟨0, fun h => absurd h hr⟩
  obtain ⟨f, hf⟩ : ∃ f : Nat → Nat, ∀ r : Nat, r ∈ tail D M →
      (f r ∈ tail E M ∧ f r % 3 ^ D = r % 3 ^ D) :=
    ⟨fun r => Classical.choose (key r), fun r hr => Classical.choose_spec (key r) hr⟩
  have hnd : (tail D M).Nodup := nodup_filter _ _ (surv_nodup D)
  have hlt3 : ∀ a ∈ tail D M, a < 3 ^ D := fun a ha => ((surv_mem D a).mp ((mem_tail D M a).mp ha).1).1
  have hinj : ∀ a ∈ tail D M, ∀ b ∈ tail D M, f a = f b → a = b := by
    intro a ha b hb hab
    have h1 := (hf a ha).2
    have h2 := (hf b hb).2
    rw [hab, Nat.mod_eq_of_lt (hlt3 a ha)] at h1
    rw [Nat.mod_eq_of_lt (hlt3 b hb)] at h2
    omega
  have hsub : ∀ x ∈ (tail D M).map f, x ∈ tail E M := by
    intro x hx
    obtain ⟨a, ha, hfa⟩ := List.mem_map.mp hx
    rw [← hfa]
    exact (hf a ha).1
  calc (tail D M).length = ((tail D M).map f).length := by simp
    _ ≤ (tail E M).length := R1C.length_le_of_subset _ (nodup_map_of_inj f _ hnd hinj) _ hsub

/-- THE TAIL OF LEVEL 13 IS A COUNT OF THE LEVEL-13 TABLE. The number of members of level 14 whose
kill column, whenever it exists, is at least M is the number of entries of the ascending level-13
table `R11B.levelUp 13` with that property (the table has the members of `surv 14`, and both filters
have the same members). -/
theorem tail_thirteen (M : Nat) :
    (tail 13 M).length =
      ((R11B.levelUp 13).filter (fun r => decide (∀ c, R4A.killColumn r = some c → M ≤ c))).length := by
  have hnd : (R11B.levelUp 13).Nodup := by
    rw [← R11B.table_eq_thirteen]
    exact nodup_filter _ _ List.nodup_range
  unfold tail
  apply length_eq_of_mem
  · exact nodup_filter _ _ (surv_nodup 13)
  · exact nodup_filter _ _ hnd
  · intro x
    constructor
    · intro hx
      have hx' := List.mem_filter.mp hx
      have h1 : x ∈ R11B.levelUp 13 := (R11B.mem_thirteen x).mp hx'.1
      exact List.mem_filter.mpr ⟨h1, hx'.2⟩
    · intro hx
      have hx' := List.mem_filter.mp hx
      have h1 : x ∈ surv 14 := (R11B.mem_thirteen x).mpr hx'.1
      exact List.mem_filter.mpr ⟨h1, hx'.2⟩

/-- THE LEVEL-13 TABLE IS A LOWER BOUND FOR THE TAIL COUNTS OF THE DEEPER LEVELS. For D ≥ 13 the
number of members of level D + 1 whose kill column, whenever it exists, is at least M is at least
the number of entries of the level-13 table with that property. -/
theorem tail_ge_table (D M : Nat) (hD : 13 ≤ D) :
    ((R11B.levelUp 13).filter (fun r => decide (∀ c, R4A.killColumn r = some c → M ≤ c))).length ≤
      (tail D M).length := by
  rw [← tail_thirteen M]
  exact tail_length_mono 13 D M hD

/-! ### 3. Kernel receipts for the maximisers of the deep levels -/

/-- The exponent 83500028338 = 21222112021000221021011 subscript 3 has 23 ternary digits (the fuel of
the digit counter is cut to 23 steps by `R4A.D_fuel`). -/
theorem D_83500028338 : R4A.D 83500028338 = 23 := by
  rw [R4A.D_fuel 23 83500028338 (by decide)]
  rfl

/-- THE MAXIMISER AT D = 23. K = 83500028338 = 21222112021000221021011 subscript 3 (23 ternary
digits): the columns below 65 of 4 ^ 83500028338 carry no digit 2 and column 65 carries it. By
exact arithmetic it is the only exponent below 3 ^ 23 with the largest kill column (65; the
candidate bound 3 * 23 + 3 = 72 leaves a gap of 7). The exponent is 325195638 times the default
threshold; the kernel evaluates 66 modular digits. -/
theorem record_83500028338 : (∀ p, p < 65 → R7B.digitMod 83500028338 p ≠ 2) ∧
    R7B.digitMod 83500028338 65 = 2 ∧ R4A.D 83500028338 = 23 :=
  ⟨by decide, by decide, D_83500028338⟩

/-- The kill column of 4 ^ 83500028338 is 65. -/
theorem kill_83500028338 : R4A.killColumn 83500028338 = some 65 :=
  R7C.killColumn_of_digitMod 83500028338 65 record_83500028338.1 record_83500028338.2.1 (by decide)

/-- 83500028338 is a member of level 65 (the level of its kill column). -/
theorem mem_surv_83500028338 : 83500028338 ∈ surv 65 :=
  R7C.mem_surv_of_kill 83500028338 65 kill_83500028338 (by decide)

/-- The exponent 100814614518 = 100122012221111001021210 subscript 3 has 24 ternary digits. -/
theorem D_100814614518 : R4A.D 100814614518 = 24 := by
  rw [R4A.D_fuel 24 100814614518 (by decide)]
  rfl

/-- THE MAXIMISER AT D = 24. K = 100814614518 = 100122012221111001021210 subscript 3 (24 ternary
digits): the columns below 67 of 4 ^ 100814614518 carry no digit 2 and column 67 carries it (the
digit of column 66 is 0, so the first digit 2 is a Happy cell, and column 68 carries the digit 2
as well). By exact arithmetic it is the only exponent below 3 ^ 24 with the largest kill column
(67; the candidate bound 3 * 24 + 3 = 75 leaves a gap of 8). The exponent is 393025837 times the
default threshold; the kernel evaluates 68 modular digits. -/
theorem record_100814614518 : (∀ p, p < 67 → R7B.digitMod 100814614518 p ≠ 2) ∧
    R7B.digitMod 100814614518 67 = 2 ∧ R4A.D 100814614518 = 24 :=
  ⟨by decide, by decide, D_100814614518⟩

/-- The kill column of 4 ^ 100814614518 is 67. -/
theorem kill_100814614518 : R4A.killColumn 100814614518 = some 67 :=
  R7C.killColumn_of_digitMod 100814614518 67 record_100814614518.1 record_100814614518.2.1 (by decide)

/-- 100814614518 is a member of level 67 (the level of its kill column). -/
theorem mem_surv_100814614518 : 100814614518 ∈ surv 67 :=
  R7C.mem_surv_of_kill 100814614518 67 kill_100814614518 (by decide)

/-- The candidate kill bound `R7C.KillBound5` at the two maximisers: the kill column lies below
3 * D (K) + 3 (the gaps are 7 and 8). -/
theorem kill_bound5_83500028338 : ∃ p, p ≤ 3 * R4A.D 83500028338 + 3 ∧ d p (4 ^ 83500028338) = 2 := by
  obtain ⟨_, hd, hD⟩ := record_83500028338
  exact ⟨65, by rw [hD]; decide, (R7B.digitMod_eq 83500028338 65).symm.trans hd⟩

/-- The candidate kill bound `R7C.KillBound5` at the maximiser of level 25. -/
theorem kill_bound5_100814614518 : ∃ p, p ≤ 3 * R4A.D 100814614518 + 3 ∧ d p (4 ^ 100814614518) = 2 := by
  obtain ⟨_, hd, hD⟩ := record_100814614518
  exact ⟨67, by rw [hD]; decide, (R7B.digitMod_eq 100814614518 67).symm.trans hd⟩

/-! ### Audit: axioms of every theorem in this file -/

#print axioms lift_mem_surv
#print axioms kill_lift_mono
#print axioms kill_lift_step
#print axioms kill_descendants
#print axioms mem_tail
#print axioms tail_descendant
#print axioms tail_length_mono
#print axioms tail_thirteen
#print axioms tail_ge_table
#print axioms D_83500028338
#print axioms record_83500028338
#print axioms kill_83500028338
#print axioms mem_surv_83500028338
#print axioms D_100814614518
#print axioms record_100814614518
#print axioms kill_100814614518
#print axioms mem_surv_100814614518
#print axioms kill_bound5_83500028338
#print axioms kill_bound5_100814614518

end R15B
