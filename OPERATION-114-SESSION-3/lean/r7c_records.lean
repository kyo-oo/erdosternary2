/-
r7c_records.lean — SELECTOR ROUND r7c — THE KILL COLUMN DATA BY EXACT ARITHMETIC: THE LEVEL LAWS OF THE
SURVIVOR TREE, THE CANDIDATE KILL BOUND IN LEVEL FORM, AND KERNEL RECEIPTS FOR THE RECORD HOLDERS
(Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r4a_kill`, `r7b_modpow`). No placeholders,
no new axioms, no kernel-bypass tactics, and NO `exponentiation.threshold` option: the default (256)
stays in force throughout the file. The kernel never forms 4 ^ K: every receipt is a kernel evaluation
of a closed statement through `R7B.digitMod` (`digitMod K p = d p (4 ^ K)`), with at most 62 cases.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
Kill column: `R4A.killColumn K = some c`, the least column c of 4 ^ K carrying the digit 2 (`none`
exactly when 4 ^ K is quiet, K ≥ 1). Digit count: `R4A.D K`.
Survivor tree: `x ∈ surv (n + 1) ↔ x < 3 ^ n ∧ quietN (n + 1) x`, where `quietN (n + 1) x` says that
the columns 0 .. n of 4 ^ x carry no digit 2 (quiet_tree.lean).

Contents.
  1. Level laws (unconditional, every n, every K):
     `surv_mono_digits` / `surv_mono` (the residue of a survivor is a survivor of the lower levels),
     `kill_ge_of_surv` (a member of level n + 1 has kill column at least n + 1),
     `surv_below` (THE IDENTITY BEHIND THE RESEARCH SHORTCUT: for K < 3 ^ D, K is a member of level
     D + 1 exactly when its kill column, if it exists, is at least D + 1), `kill_max_surv` (to bound
     the kill column of every K < 3 ^ D by M ≥ D it suffices to bound it on the 2 ^ D members of
     surv (D + 1)), and the candidate kill bound in level form: `kill_bound_refuted` (the lane's
     `R4A.KillBound` is false: K = 1 is quiet), `KillBound5` (the bound from K = 5 on),
     `kill_bound5_iff_surv` (it says that no exponent K ≥ 5 is a member of level 3 * D K + 4),
     `gate_of_kill_bound5`, `kill_bound5_501` (the kernel receipt `R4A.kill_bound_501` for the
     corrected bound).
  2. Kernel receipts for the record holders (the exponents at which the largest kill column below
     3 ^ D grows; exact arithmetic, `../scripts/r7c_research.py`): `record_K` for
     K = 2, 3, 12, 13, 36, 166, 567, 12729, 124984, 4538457, 45031339, 150948939, 5932892100,
     28235272252, each the kernel evaluation of `∀ p < c, digitMod K p ≠ 2 ∧ digitMod K c = 2 ∧
     D K = D`, with the kill column `kill_K : R4A.killColumn K = some c` derived from it, the
     membership of the record holders in the survivor level of their kill column (`mem_surv_of_kill`,
     `thirteen_mem_surv_10`, `record_mem_surv_4538457`, `record_mem_surv_28235272252`), and
     the rank receipts `first_2`, `first_3`, `first_12`, `first_36`, `first_166` (no smaller exponent
     has a kill column as large; kernel evaluation of the modular window table below the exponent,
     at most 166 cases).

Refuted forms (exact arithmetic `../scripts/r7c_check.py`; smallest counterexamples):
  * `R4A.KillBound`, i.e. "∀ K ≥ 1, some column at most 3 * D K + 3 of 4 ^ K carries the digit 2" —
    false at K = 1 (4 ^ 1 = 4 = 11 subscript 3 is quiet; K = 4 is the other exception). The
    implication `R4A.gate_of_kill_bound` is therefore vacuous; the corrected bound `KillBound5`
    starts at K = 5 and implies the gate (`gate_of_kill_bound5`).
  * "for K < 3 ^ D: c (K) ≥ D ↔ K ∈ surv (D + 1)" — false at K = 2, D = 1 (2 < 3, the kill column of
    4 ^ 2 = 121 subscript 3 is 1 ≥ 1, but 2 ∉ surv 2 = [0, 1]). The columns 0 .. D are free of 2 for
    a member of surv (D + 1), so the exact threshold is D + 1 (`surv_below`).
  * "for K < 3 ^ D: (∃ c, killColumn K = some c ∧ D + 1 ≤ c) ↔ K ∈ surv (D + 1)" — false at K = 0
    (any D ≥ 0): 4 ^ 0 = 1 has no digit 2, so there is no c, while 0 ∈ surv (D + 1). The quiet
    exponents 0, 1, 4 are members of the levels below them; the exact form is the universal one of
    `surv_below`.
  * "K ∈ surv (D + 1) ↔ ∀ c, killColumn K = some c → D + 1 ≤ c" without `K < 3 ^ D` — false at
    K = 3, D = 1 (the kill column of 4 ^ 3 is 3 ≥ 2, but 3 ≥ 3 ^ 1, so 3 ∉ surv 2).
-/

import spine
import quiet_tree
import r4a_kill
import r7b_modpow

-- The receipts nest at most 62 bounded-quantifier steps and the window tables evaluate the modular
-- test on at most 166 exponents; the recursion depth and the heartbeat budget of the elaborator are
-- raised for them (the kernel has no such limits). No `exponentiation.threshold` is set anywhere.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace R7C

/-! ### 1. Level laws of the survivor tree -/

/-- THE RESIDUE OF A SURVIVOR IS A SURVIVOR OF THE LEVEL BELOW. If r is a member of level n + 2
(the columns 0 .. n + 1 of 4 ^ r carry no digit 2), then its residue modulo 3 ^ n is a member of
level n + 1: the columns 0 .. n of 4 ^ r are those of the power of its residue (`R4A.digits_below_mod'`)
and they are free of 2. -/
theorem surv_mono_digits (r n : Nat) (h : r ∈ surv (n + 2)) : r % 3 ^ n ∈ surv (n + 1) := by
  obtain ⟨_, hq⟩ := (surv_mem (n + 1) r).mp h
  refine (surv_mem n (r % 3 ^ n)).mpr ⟨Nat.mod_lt r (three_pow_pos n), ?_⟩
  intro q hq'
  rw [← R4A.digits_below_mod' n r q (by omega)]
  exact hq q (by omega)

/-- THE RESIDUE OF A SURVIVOR IS A SURVIVOR OF EVERY LOWER LEVEL. For n ≤ m the residue modulo
3 ^ n of a member of level m + 1 is a member of level n + 1. -/
theorem surv_mono (r m n : Nat) (hmn : n ≤ m) (h : r ∈ surv (m + 1)) : r % 3 ^ n ∈ surv (n + 1) := by
  obtain ⟨_, hq⟩ := (surv_mem m r).mp h
  refine (surv_mem n (r % 3 ^ n)).mpr ⟨Nat.mod_lt r (three_pow_pos n), ?_⟩
  intro q hq'
  rw [← R4A.digits_below_mod' n r q (by omega)]
  exact hq q (by omega)

/-- A SURVIVOR'S KILL COLUMN LIES BEYOND ITS LEVEL. If K is a member of level n + 1 (the columns
0 .. n of 4 ^ K carry no digit 2) and its kill column is c, then n + 1 ≤ c. The bound is attained:
K = 13 = 111 subscript 3 is a member of surv 10 (`thirteen_mem_surv_10`) and its kill column is 10. -/
theorem kill_ge_of_surv (K n : Nat) (h : K ∈ surv (n + 1)) (c : Nat) (hc : R4A.killColumn K = some c) :
    n + 1 ≤ c := by
  obtain ⟨_, hq⟩ := (surv_mem n K).mp h
  obtain ⟨_, hd, _⟩ := R4A.killColumn_some K c hc
  exact Classical.byContradiction fun hcon => hq c (by omega) hd

/-- No column of 4 ^ 0 = 1 carries the digit 2: column 0 is 1 and every other column is 0. -/
theorem digit_pow_zero_ne_two (q : Nat) : d q (4 ^ 0) ≠ 2 := by
  rw [Nat.pow_zero]
  by_cases hq : q = 0
  · subst hq
    decide
  · rw [R1A.digit_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3)
      (R1C.three_pow_le_of_le (show 1 ≤ q by omega)))]
    decide

/-- A DIGIT 2 BELOW COLUMN n GIVES A KILL COLUMN BELOW n. For K ≥ 1: if some column q < n of 4 ^ K
carries the digit 2, then 4 ^ K is not quiet, so its kill column exists (`R4A.killColumn_none_iff_quiet`),
and it is at most q. -/
theorem killColumn_of_hasTwoBelow (K n : Nat) (hK : 1 ≤ K) (h : R4A.hasTwoBelow n K) :
    ∃ c, R4A.killColumn K = some c ∧ c < n := by
  obtain ⟨q, hq, hd⟩ := h
  have hnl : ¬ R1D.quiet (4 ^ K) := fun hq' => hq' q hd
  have hne : R4A.killColumn K ≠ none := fun hn => hnl ((R4A.killColumn_none_iff_quiet K hK).mp hn)
  cases hkc : R4A.killColumn K with
  | none => exact absurd hkc hne
  | some c =>
      -- `cases hkc :` has replaced the kill column by `some c` in the goal, so the equation is `rfl`
      obtain ⟨_, _, hlow⟩ := R4A.killColumn_some K c hkc
      have hle : c ≤ q := Nat.not_lt.mp fun hqc => hlow q hqc hd
      exact ⟨c, rfl, by omega⟩

/-- THE IDENTITY BEHIND THE RESEARCH SHORTCUT. For K < 3 ^ D:
K is a member of level D + 1 (the columns 0 .. D of 4 ^ K carry no digit 2) if and only if its kill
column, whenever it exists, is at least D + 1. Hence the exponents below 3 ^ D whose kill column
is not below D + 1 are exactly the 2 ^ D members of surv (D + 1), and the largest kill column
below 3 ^ D can be computed on the members of surv (D + 1) alone (`kill_max_surv`). The quiet
exponents (0, 1, 4) are members of the levels below them and have no kill column; they are covered
by the universal form of the right-hand side. REFUTED FORM: "K ∈ surv (D + 1) ↔ ∃ c, killColumn K =
some c ∧ D + 1 ≤ c" is false at K = 0, D = 0 (4 ^ 0 = 1 has no digit 2 and 0 ∈ surv 1 = [0]). -/
theorem surv_below (K D : Nat) (hK : K < 3 ^ D) :
    K ∈ surv (D + 1) ↔ ∀ c, R4A.killColumn K = some c → D + 1 ≤ c := by
  constructor
  · intro h c hc
    exact kill_ge_of_surv K D h c hc
  · intro h
    refine (surv_mem D K).mpr ⟨hK, ?_⟩
    intro q hq
    by_cases hd : d q (4 ^ K) = 2
    · by_cases hK0 : K = 0
      · subst hK0
        exact absurd hd (digit_pow_zero_ne_two q)
      · obtain ⟨c, hc, hclt⟩ := killColumn_of_hasTwoBelow K (D + 1) (by omega) ⟨q, hq, hd⟩
        have := h c hc
        omega
    · exact hd

/-- THE SHORTCUT FOR MAXIMA. If D ≤ M and the kill column of every member of surv (D + 1) is at
most M, then the kill column of every K < 3 ^ D is at most M: a K < 3 ^ D whose kill column c is
at least D + 1 is a member of surv (D + 1) (`surv_below`), and otherwise c ≤ D ≤ M. So the largest
kill column below 3 ^ D is the maximum of D and the largest kill column on the 2 ^ D members of
surv (D + 1). -/
theorem kill_max_surv (D M : Nat) (hDM : D ≤ M)
    (h : ∀ r ∈ surv (D + 1), ∀ c, R4A.killColumn r = some c → c ≤ M) :
    ∀ K, K < 3 ^ D → ∀ c, R4A.killColumn K = some c → c ≤ M := by
  intro K hK c hc
  by_cases hle : D + 1 ≤ c
  · refine h K ?_ c hc
    refine (surv_below K D hK).mpr ?_
    intro c' hc'
    have heq : c' = c := (Option.some.inj (hc.symm.trans hc')).symm
    rw [heq]
    exact hle
  · omega

/-! ### 2. The candidate kill bound in level form -/

/-- REFUTED: THE LANE'S CANDIDATE BOUND IS FALSE. `R4A.KillBound` asks for a digit 2 in a column at
most 3 * D K + 3 of 4 ^ K for every K ≥ 1; K = 1 is a counterexample (4 ^ 1 = 4 = 11 subscript 3 is
quiet, `R1D.quiet_pow_two_two`). So `R4A.gate_of_kill_bound` has an unsatisfiable hypothesis. The
smallest counterexamples are K = 1 and K = 4 (exact arithmetic). -/
theorem kill_bound_refuted : ¬ R4A.KillBound := by
  intro h
  obtain ⟨p, _, hd⟩ := h 1 (by decide)
  exact R1D.quiet_pow_two_two p hd

/-- THE CANDIDATE KILL BOUND OF THE DATA SEAT, CORRECTED: for every K ≥ 5 some column at most
3 * D K + 3 of 4 ^ K carries the digit 2 (equivalently: the kill column of 4 ^ K is at most
3 * D K + 3). The two quiet exponents 1 and 4 of the range K ≥ 1 are excluded; this is the form
that implies the gate (`gate_of_kill_bound5`). It is a conjecture of the data seat; it is not proved
here (exact arithmetic: no violation below 3 ^ 22, `../scripts/r7c_research.py`). -/
def KillBound5 : Prop := ∀ K, 5 ≤ K → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2

/-- The corrected bound follows from the bound on the loud exponents K ≥ 1. -/
theorem kill_bound5_of_excl
    (h : ∀ K, 1 ≤ K → K ≠ 1 → K ≠ 4 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2) : KillBound5 :=
  fun K hK => h K (by omega) (by omega) (by omega)

/-- THE CORRECTED CANDIDATE KILL BOUND AS A LEVEL STATEMENT. `KillBound5` holds exactly when no
exponent K ≥ 5 is a member of level 3 * D K + 4: the members of that level are the exponents whose
columns 0 .. 3 * D K + 3 are free of 2 (and every K lies below 3 ^ (3 * D K + 3)). This is the form
of the gate of `R1C.quiet_iff_surv` (`quiet (4 ^ K) ↔ K ∈ surv (2 * K)`): the bound says that the
survivor tree has no member with D digits at level 3 * D + 4. -/
theorem kill_bound5_iff_surv :
    KillBound5 ↔ ∀ K, 5 ≤ K → K ∉ surv (3 * R4A.D K + 4) := by
  constructor
  · intro hK K h5 hsurv
    obtain ⟨_, hq⟩ := (surv_mem (3 * R4A.D K + 3) K).mp hsurv
    obtain ⟨p, hp, hd⟩ := hK K h5
    exact hq p (by omega) hd
  · intro h K h5
    have hlt : K < 3 ^ (3 * R4A.D K + 3) :=
      Nat.lt_of_lt_of_le (R4A.lt_three_pow_digits K) (R1C.three_pow_le_of_le (by omega))
    by_cases hq : quietN (3 * R4A.D K + 4) K
    · exact absurd ((surv_mem (3 * R4A.D K + 3) K).mpr ⟨hlt, hq⟩) (h K h5)
    · refine Classical.byContradiction fun hcon => ?_
      exact hq fun q hq' hd => hcon ⟨q, by omega, hd⟩

/-- THE GATE FROM THE CORRECTED CANDIDATE KILL BOUND. The witness lies below 2 * K
(`R4A.kill_bound_arith`), so `R4A.gate_of_window` applies. -/
theorem gate_of_kill_bound5 (h : KillBound5) : R1D.Gate :=
  R4A.gate_of_window (fun K => 3 * R4A.D K + 3) (fun K hK => by
    obtain ⟨p, hp, hd⟩ := h K hK
    have har := R4A.kill_bound_arith K hK
    exact ⟨p, by omega, hd⟩)

/-- THE KERNEL RECEIPT OF ROUND 4 FOR THE CORRECTED BOUND: the corrected bound holds for every
K with 5 ≤ K < 501 (`R4A.kill_bound_501`, 501 kernel-evaluated cases). -/
theorem kill_bound5_501 : ∀ K, 5 ≤ K → K < 501 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2 :=
  fun K h5 hK => R4A.kill_bound_501 K hK (by omega) (by omega) (by omega)

/-! ### 3. Kernel receipts for the record holders -/

/-- FROM A MODULAR RECEIPT TO THE KILL COLUMN. If the modular digits of 4 ^ K in the columns below c
differ from 2, the modular digit in column c is 2, and c < 2 * K, then the kill column of 4 ^ K is c
(the modular digits are the digits, `R7B.digitMod_eq`; the search is exact, `R4A.firstTwoFrom_eq_of_least`). -/
theorem killColumn_of_digitMod (K c : Nat) (hlow : ∀ p, p < c → R7B.digitMod K p ≠ 2)
    (hd : R7B.digitMod K c = 2) (hc : c < 2 * K) : R4A.killColumn K = some c := by
  unfold R4A.killColumn
  refine R4A.firstTwoFrom_eq_of_least 0 (2 * K) c K (Nat.zero_le c) hc ?_ ?_
  · rw [← R7B.digitMod_eq K c]
    exact hd
  · intro q _ hq
    rw [← R7B.digitMod_eq K q]
    exact hlow q hq

/-- FROM A KILL COLUMN TO THE LEVEL. If the kill column of 4 ^ K is c and K < 3 ^ (c − 1), then K
is a member of level c: the columns 0 .. c − 1 are free of 2 (`surv_below` at D = c − 1). -/
theorem mem_surv_of_kill (K c : Nat) (hc : R4A.killColumn K = some c) (hK : K < 3 ^ (c - 1)) :
    K ∈ surv c := by
  have hc0 : 0 < c := by
    cases c with
    | zero =>
        obtain ⟨_, hd, _⟩ := R4A.killColumn_some K 0 hc
        rw [digit_zero_pow4 K] at hd
        omega
    | succ c => exact Nat.succ_pos c
  have h1 : c - 1 + 1 = c := by omega
  rw [← h1]
  refine (surv_below K (c - 1) hK).mpr ?_
  intro c' hc'
  have heq : c' = c := (Option.some.inj (hc.symm.trans hc')).symm
  rw [heq, h1]
  exact Nat.le_refl c

/-- The record holder K = 2 = 2 subscript 3 (one ternary digit): the columns below 1 of 4 ^ 2 carry
no digit 2 and column 1 carries it (4 ^ 2 = 16 = 121 subscript 3). It is the first exponent whose
kill column reaches 1 (`first_2`). -/
theorem record_2 : (∀ p, p < 1 → R7B.digitMod 2 p ≠ 2) ∧ R7B.digitMod 2 1 = 2 ∧ R4A.D 2 = 1 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 2 is 1. -/
theorem kill_2 : R4A.killColumn 2 = some 1 :=
  killColumn_of_digitMod 2 1 record_2.1 record_2.2.1 (by decide)

/-- The record holder K = 3 = 10 subscript 3 (two ternary digits): the columns below 3 of 4 ^ 3
carry no digit 2 and column 3 carries it. It is the first exponent whose kill column reaches 3
(`first_3`). -/
theorem record_3 : (∀ p, p < 3 → R7B.digitMod 3 p ≠ 2) ∧ R7B.digitMod 3 3 = 2 ∧ R4A.D 3 = 2 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 3 is 3. -/
theorem kill_3 : R4A.killColumn 3 = some 3 :=
  killColumn_of_digitMod 3 3 record_3.1 record_3.2.1 (by decide)

/-- The record holder K = 12 = 110 subscript 3 (three ternary digits): the columns below 10 of
4 ^ 12 carry no digit 2 and column 10 carries it. It is the first exponent whose kill column
reaches 10 (`first_12`); the exponent 13 = 111 subscript 3 is the other one below 27 (`record_13`). -/
theorem record_12 : (∀ p, p < 10 → R7B.digitMod 12 p ≠ 2) ∧ R7B.digitMod 12 10 = 2 ∧ R4A.D 12 = 3 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 12 is 10. -/
theorem kill_12 : R4A.killColumn 12 = some 10 :=
  killColumn_of_digitMod 12 10 record_12.1 record_12.2.1 (by decide)

/-- The record holder K = 13 = 111 subscript 3 (three ternary digits): the columns below 10 of
4 ^ 13 carry no digit 2 and column 10 carries it (the same kill column as 12). -/
theorem record_13 : (∀ p, p < 10 → R7B.digitMod 13 p ≠ 2) ∧ R7B.digitMod 13 10 = 2 ∧ R4A.D 13 = 3 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 13 is 10. -/
theorem kill_13 : R4A.killColumn 13 = some 10 :=
  killColumn_of_digitMod 13 10 record_13.1 record_13.2.1 (by decide)

/-- 13 is a member of level 10: the kill column receipt and the level law `surv_below` put every
record holder into the survivor level of its kill column. -/
theorem thirteen_mem_surv_10 : 13 ∈ surv 10 :=
  mem_surv_of_kill 13 10 kill_13 (by decide)

/-- The record holder K = 36 = 1100 subscript 3 (four ternary digits): the columns below 11 of
4 ^ 36 carry no digit 2 and column 11 carries it. It is the first exponent whose kill column
reaches 11 (`first_36`). -/
theorem record_36 : (∀ p, p < 11 → R7B.digitMod 36 p ≠ 2) ∧ R7B.digitMod 36 11 = 2 ∧ R4A.D 36 = 4 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 36 is 11. -/
theorem kill_36 : R4A.killColumn 36 = some 11 :=
  killColumn_of_digitMod 36 11 record_36.1 record_36.2.1 (by decide)

/-- The record holder K = 166 = 20011 subscript 3 (five ternary digits): the columns below 15 of
4 ^ 166 carry no digit 2 and column 15 carries it. It is the first exponent whose kill column
reaches 15 (`first_166`). -/
theorem record_166 : (∀ p, p < 15 → R7B.digitMod 166 p ≠ 2) ∧ R7B.digitMod 166 15 = 2 ∧
    R4A.D 166 = 5 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 166 is 15. -/
theorem kill_166 : R4A.killColumn 166 = some 15 :=
  killColumn_of_digitMod 166 15 record_166.1 record_166.2.1 (by decide)

/-- The record holder K = 567 = 210000 subscript 3 (six ternary digits): the columns below 21 of
4 ^ 567 carry no digit 2 and column 21 carries it. By exact arithmetic it is the first exponent whose
kill column reaches 21; it attains the candidate bound (3 * 6 + 3 = 21; `R4A.kill_bound_tight_567`). -/
theorem record_567 : (∀ p, p < 21 → R7B.digitMod 567 p ≠ 2) ∧ R7B.digitMod 567 21 = 2 ∧
    R4A.D 567 = 6 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 567 is 21 (`R4A.kill_567` by modular arithmetic). -/
theorem kill_567 : R4A.killColumn 567 = some 21 :=
  killColumn_of_digitMod 567 21 record_567.1 record_567.2.1 (by decide)

/-- The exponent 12729 = 122110110 subscript 3 has 9 ternary digits (the fuel of the digit counter
is cut to 9 steps by `R4A.D_fuel`). -/
theorem D_12729 : R4A.D 12729 = 9 := by
  rw [R4A.D_fuel 9 12729 (by decide)]
  rfl

/-- The record holder K = 12729 = 122110110 subscript 3 (nine ternary digits): the columns below 27
of 4 ^ 12729 carry no digit 2 and column 27 carries it. By exact arithmetic it is the first exponent
whose kill column reaches 27. -/
theorem record_12729 : (∀ p, p < 27 → R7B.digitMod 12729 p ≠ 2) ∧ R7B.digitMod 12729 27 = 2 ∧
    R4A.D 12729 = 9 :=
  ⟨by decide, by decide, D_12729⟩

/-- The kill column of 4 ^ 12729 is 27. -/
theorem kill_12729 : R4A.killColumn 12729 = some 27 :=
  killColumn_of_digitMod 12729 27 record_12729.1 record_12729.2.1 (by decide)

/-- The record holder K = 124984 = 20100110001 subscript 3 (eleven ternary digits): the columns
below 36 of 4 ^ 124984 carry no digit 2 and column 36 carries it (`R7B.record_124984`). By exact
arithmetic it is the first exponent whose kill column reaches 36; it attains the candidate bound
(3 * 11 + 3 = 36). -/
theorem record_124984 : (∀ p, p < 36 → R7B.digitMod 124984 p ≠ 2) ∧ R7B.digitMod 124984 36 = 2 ∧
    R4A.D 124984 = 11 :=
  R7B.record_124984

/-- The kill column of 4 ^ 124984 is 36. -/
theorem kill_124984 : R4A.killColumn 124984 = some 36 :=
  killColumn_of_digitMod 124984 36 record_124984.1 record_124984.2.1 (by decide)

/-- The record holder K = 4538457 = 22112120121000 subscript 3 (fourteen ternary digits): the columns
below 42 of 4 ^ 4538457 carry no digit 2 and column 42 carries it (`R7B.record_4538457`). By exact
arithmetic it is the first exponent whose kill column reaches 42. -/
theorem record_4538457 : (∀ p, p < 42 → R7B.digitMod 4538457 p ≠ 2) ∧ R7B.digitMod 4538457 42 = 2 ∧
    R4A.D 4538457 = 14 :=
  R7B.record_4538457

/-- The kill column of 4 ^ 4538457 is 42. -/
theorem kill_4538457 : R4A.killColumn 4538457 = some 42 :=
  killColumn_of_digitMod 4538457 42 record_4538457.1 record_4538457.2.1 (by decide)

/-- 4538457 is a member of level 42 (the level of its kill column). -/
theorem record_mem_surv_4538457 : 4538457 ∈ surv 42 :=
  mem_surv_of_kill 4538457 42 kill_4538457 (by decide)

/-- The exponent 45031339 = 10010201211101101 subscript 3 has 17 ternary digits. -/
theorem D_45031339 : R4A.D 45031339 = 17 := by
  rw [R4A.D_fuel 17 45031339 (by decide)]
  rfl

/-- THE NEW RECORD HOLDER AT D = 17. K = 45031339 = 10010201211101101 subscript 3 (17 ternary
digits): the columns below 49 of 4 ^ 45031339 carry no digit 2 and column 49 carries it. By exact
arithmetic it is the smallest exponent below 3 ^ 17 with the largest kill column (49; the candidate
bound 3 * 17 + 3 = 54 leaves a gap of 5). The exponent is 176294 times the default threshold; the
kernel evaluates 50 modular digits. -/
theorem record_45031339 : (∀ p, p < 49 → R7B.digitMod 45031339 p ≠ 2) ∧ R7B.digitMod 45031339 49 = 2 ∧
    R4A.D 45031339 = 17 :=
  ⟨by decide, by decide, D_45031339⟩

/-- The kill column of 4 ^ 45031339 is 49. -/
theorem kill_45031339 : R4A.killColumn 45031339 = some 49 :=
  killColumn_of_digitMod 45031339 49 record_45031339.1 record_45031339.2.1 (by decide)

/-- The exponent 150948939 = 101112001000000110 subscript 3 has 18 ternary digits. -/
theorem D_150948939 : R4A.D 150948939 = 18 := by
  rw [R4A.D_fuel 18 150948939 (by decide)]
  rfl

/-- THE NEW RECORD HOLDER AT D = 18, 19, 20. K = 150948939 = 101112001000000110 subscript 3 (18
ternary digits): the columns below 55 of 4 ^ 150948939 carry no digit 2 and column 55 carries it.
By exact arithmetic it is the smallest exponent below 3 ^ 20 with the largest kill column (55; the
candidate bound 3 * 18 + 3 = 57 leaves a gap of 2). The exponent is 589644 times the default
threshold; the kernel evaluates 56 modular digits. -/
theorem record_150948939 : (∀ p, p < 55 → R7B.digitMod 150948939 p ≠ 2) ∧ R7B.digitMod 150948939 55 = 2 ∧
    R4A.D 150948939 = 18 :=
  ⟨by decide, by decide, D_150948939⟩

/-- The kill column of 4 ^ 150948939 is 55. -/
theorem kill_150948939 : R4A.killColumn 150948939 = some 55 :=
  killColumn_of_digitMod 150948939 55 record_150948939.1 record_150948939.2.1 (by decide)

/-- The exponent 5932892100 = 120022110210010221110 subscript 3 has 21 ternary digits. -/
theorem D_5932892100 : R4A.D 5932892100 = 21 := by
  rw [R4A.D_fuel 21 5932892100 (by decide)]
  rfl

/-- THE NEW RECORD HOLDER AT D = 21. K = 5932892100 = 120022110210010221110 subscript 3 (21 ternary
digits): the columns below 56 of 4 ^ 5932892100 carry no digit 2 and column 56 carries it. By exact
arithmetic it is the smallest exponent below 3 ^ 21 with the largest kill column (56; the candidate
bound 3 * 21 + 3 = 66 leaves a gap of 10). The exponent is 23175359 times the default threshold; the
kernel evaluates 57 modular digits. -/
theorem record_5932892100 : (∀ p, p < 56 → R7B.digitMod 5932892100 p ≠ 2) ∧
    R7B.digitMod 5932892100 56 = 2 ∧ R4A.D 5932892100 = 21 :=
  ⟨by decide, by decide, D_5932892100⟩

/-- The kill column of 4 ^ 5932892100 is 56. -/
theorem kill_5932892100 : R4A.killColumn 5932892100 = some 56 :=
  killColumn_of_digitMod 5932892100 56 record_5932892100.1 record_5932892100.2.1 (by decide)

/-- The exponent 28235272252 = 2200212202122110000011 subscript 3 has 22 ternary digits. -/
theorem D_28235272252 : R4A.D 28235272252 = 22 := by
  rw [R4A.D_fuel 22 28235272252 (by decide)]
  rfl

/-- THE NEW RECORD HOLDER AT D = 22. K = 28235272252 = 2200212202122110000011 subscript 3 (22
ternary digits): the columns below 62 of 4 ^ 28235272252 carry no digit 2 and column 62 carries it.
By exact arithmetic it is the smallest exponent below 3 ^ 22 with the largest kill column (62; the
candidate bound 3 * 22 + 3 = 69 leaves a gap of 7). The exponent is 110294028 times the default
threshold; the kernel evaluates 63 modular digits. -/
theorem record_28235272252 : (∀ p, p < 62 → R7B.digitMod 28235272252 p ≠ 2) ∧
    R7B.digitMod 28235272252 62 = 2 ∧ R4A.D 28235272252 = 22 :=
  ⟨by decide, by decide, D_28235272252⟩

/-- The kill column of 4 ^ 28235272252 is 62. -/
theorem kill_28235272252 : R4A.killColumn 28235272252 = some 62 :=
  killColumn_of_digitMod 28235272252 62 record_28235272252.1 record_28235272252.2.1 (by decide)

/-- 28235272252 is a member of level 62 (the level of its kill column). -/
theorem record_mem_surv_28235272252 : 28235272252 ∈ surv 62 :=
  mem_surv_of_kill 28235272252 62 kill_28235272252 (by decide)

/-! ### 4. Rank receipts: no smaller exponent has as large a kill column -/

/-- The quiet exponents 0, 1 and 4 have no kill column (the search over the columns below 2 * K finds
no digit 2 in 4 ^ 0 = 1, 4 ^ 1 = 11 subscript 3 and 4 ^ 4 = 100111 subscript 3). -/
theorem killColumn_zero : R4A.killColumn 0 = none := by decide
theorem killColumn_one : R4A.killColumn 1 = none := by decide
theorem killColumn_four : R4A.killColumn 4 = none := by decide

/-- FROM THE WINDOW TABLE TO THE RANK. If every exponent below K is 0, 1 or 4 or carries a modular
digit 2 in a column below c, then every exponent below K that has a kill column has one below c. -/
theorem kill_lt_of_table (K c : Nat)
    (h : ∀ K', K' < K → K' = 0 ∨ K' = 1 ∨ K' = 4 ∨ R7B.quietMod c K' = false) :
    ∀ K', K' < K → ∀ c', R4A.killColumn K' = some c' → c' < c := by
  intro K' hK' c' hc'
  rcases h K' hK' with h0 | h1 | h4 | hq
  · subst h0
    rw [killColumn_zero] at hc'
    exact Option.noConfusion hc'
  · subst h1
    rw [killColumn_one] at hc'
    exact Option.noConfusion hc'
  · subst h4
    rw [killColumn_four] at hc'
    exact Option.noConfusion hc'
  · have hf : R7B.quietMod c K' = false := hq
    have hne : R7B.quietMod c K' ≠ true := by
      rw [hf]
      decide
    have hqn : ¬ quietN c K' := fun hq' => hne ((R7B.quietMod_iff c K').mpr hq')
    obtain ⟨p, hp, hdp⟩ : ∃ p, p < c ∧ d p (4 ^ K') = 2 :=
      Classical.byContradiction fun hcon => hqn fun p hp hd => hcon ⟨p, hp, hd⟩
    obtain ⟨_, _, hlow⟩ := R4A.killColumn_some K' c' hc'
    have hle : c' ≤ p := Nat.not_lt.mp fun hpc => hlow p hpc hdp
    omega

/-- WINDOW TABLE BELOW 2. Every exponent below 2 is 0 or 1 (both quiet). -/
theorem table_2 : ∀ K', K' < 2 → K' = 0 ∨ K' = 1 ∨ K' = 4 ∨ R7B.quietMod 1 K' = false := by
  decide

/-- RANK RECEIPT: every exponent below 2 that has a kill column has one below column 1 (in fact
none has a kill column: 0 and 1 are quiet, `killColumn_zero`, `killColumn_one`). -/
theorem first_2 : ∀ K', K' < 2 → ∀ c', R4A.killColumn K' = some c' → c' < 1 :=
  kill_lt_of_table 2 1 table_2

/-- WINDOW TABLE BELOW 3. Every exponent below 3 is 0, 1 or carries the digit 2 in column 0. -/
theorem table_3 : ∀ K', K' < 3 → K' = 0 ∨ K' = 1 ∨ K' = 4 ∨ R7B.quietMod 3 K' = false := by
  decide

/-- RANK RECEIPT: 3 is the first exponent whose kill column reaches 3. -/
theorem first_3 : ∀ K', K' < 3 → ∀ c', R4A.killColumn K' = some c' → c' < 3 :=
  kill_lt_of_table 3 3 table_3

/-- WINDOW TABLE BELOW 12 (kernel evaluation of the modular test on 12 exponents, 10 columns each):
every exponent below 12 is 0, 1, 4 or carries the digit 2 in a column below 10. -/
theorem table_12 : ∀ K', K' < 12 → K' = 0 ∨ K' = 1 ∨ K' = 4 ∨ R7B.quietMod 10 K' = false := by
  decide

/-- RANK RECEIPT: 12 is the first exponent whose kill column reaches 10 (and 13 is the only other
one below 27 with this column, by exact arithmetic). -/
theorem first_12 : ∀ K', K' < 12 → ∀ c', R4A.killColumn K' = some c' → c' < 10 :=
  kill_lt_of_table 12 10 table_12

/-- WINDOW TABLE BELOW 36 (kernel evaluation of the modular test on 36 exponents, 11 columns each):
every exponent below 36 is 0, 1, 4 or carries the digit 2 in a column below 11. -/
theorem table_36 : ∀ K', K' < 36 → K' = 0 ∨ K' = 1 ∨ K' = 4 ∨ R7B.quietMod 11 K' = false := by
  decide

/-- RANK RECEIPT: 36 is the first exponent whose kill column reaches 11. -/
theorem first_36 : ∀ K', K' < 36 → ∀ c', R4A.killColumn K' = some c' → c' < 11 :=
  kill_lt_of_table 36 11 table_36

/-- WINDOW TABLE BELOW 166 (kernel evaluation of the modular test on 166 exponents, 15 columns
each): every exponent below 166 is 0, 1, 4 or carries the digit 2 in a column below 15. -/
theorem table_166 : ∀ K', K' < 166 → K' = 0 ∨ K' = 1 ∨ K' = 4 ∨ R7B.quietMod 15 K' = false := by
  decide

/-- RANK RECEIPT: 166 is the first exponent whose kill column reaches 15. (The next record
holders 567, 12729, … lie beyond the cap of 501 kernel cases; their rank is exact arithmetic.) -/
theorem first_166 : ∀ K', K' < 166 → ∀ c', R4A.killColumn K' = some c' → c' < 15 :=
  kill_lt_of_table 166 15 table_166

/-! ### Audit: axioms of every theorem in this file -/

#print axioms surv_mono_digits
#print axioms surv_mono
#print axioms kill_ge_of_surv
#print axioms digit_pow_zero_ne_two
#print axioms killColumn_of_hasTwoBelow
#print axioms surv_below
#print axioms kill_max_surv
#print axioms kill_bound_refuted
#print axioms kill_bound5_of_excl
#print axioms kill_bound5_iff_surv
#print axioms gate_of_kill_bound5
#print axioms kill_bound5_501
#print axioms killColumn_of_digitMod
#print axioms mem_surv_of_kill
#print axioms record_2
#print axioms kill_2
#print axioms record_3
#print axioms kill_3
#print axioms record_12
#print axioms kill_12
#print axioms record_13
#print axioms kill_13
#print axioms thirteen_mem_surv_10
#print axioms record_36
#print axioms kill_36
#print axioms record_166
#print axioms kill_166
#print axioms record_567
#print axioms kill_567
#print axioms D_12729
#print axioms record_12729
#print axioms kill_12729
#print axioms record_124984
#print axioms kill_124984
#print axioms record_4538457
#print axioms kill_4538457
#print axioms record_mem_surv_4538457
#print axioms D_45031339
#print axioms record_45031339
#print axioms kill_45031339
#print axioms D_150948939
#print axioms record_150948939
#print axioms kill_150948939
#print axioms D_5932892100
#print axioms record_5932892100
#print axioms kill_5932892100
#print axioms D_28235272252
#print axioms record_28235272252
#print axioms kill_28235272252
#print axioms record_mem_surv_28235272252
#print axioms killColumn_zero
#print axioms killColumn_one
#print axioms killColumn_four
#print axioms kill_lt_of_table
#print axioms table_2
#print axioms first_2
#print axioms table_3
#print axioms first_3
#print axioms table_12
#print axioms first_12
#print axioms table_36
#print axioms first_36
#print axioms table_166
#print axioms first_166

end R7C
