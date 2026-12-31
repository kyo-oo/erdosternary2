/-
r7c_records.lean — SELECTOR ROUND r7c — THE KILL COLUMN DATA BY EXACT ARITHMETIC: THE LEVEL LAWS OF THE
SURVIVOR TREE AND KERNEL RECEIPTS FOR THE RECORD HOLDERS (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r4a_kill`, `r7b_modpow`). No placeholders,
no new axioms, no kernel-bypass tactics, and NO `exponentiation.threshold` option: the default (256)
stays in force throughout the file. The kernel never forms 4 ^ K: every receipt is a kernel evaluation
of a closed statement through `R7B.digitMod` (`digitMod K p = d p (4 ^ K)`).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
Kill column: `R4A.killColumn K = some c`, the least column c of 4 ^ K carrying the digit 2 (`none`
exactly when 4 ^ K is quiet, K ≥ 1). Digit count: `R4A.D K`.
Survivor tree: `x ∈ surv (n + 1) ↔ x < 3 ^ n ∧ quietN (n + 1) x`, where `quietN (n + 1) x` says that
the columns 0 .. n of 4 ^ x carry no digit 2 (quiet_tree.lean).

Contents.
  1. Level laws (unconditional, every n, every K):
     `surv_mono_digits` / `surv_mono` (the residue of a survivor is a survivor of the lower level),
     `kill_ge_of_surv` (a survivor of level n + 1 has kill column at least n + 1),
     `surv_below` (THE IDENTITY BEHIND THE RESEARCH SHORTCUT: for K < 3 ^ D, K survives level D + 1
     exactly when its kill column is at least D + 1 — or it has none), `kill_max_surv` (to bound the
     kill column of every K < 3 ^ D by M ≥ D it suffices to bound it on the 2 ^ D members of
     surv (D + 1)), `kill_bound_iff_surv` (the candidate kill bound of the data seat says that no
     positive exponent survives level 3 * D K + 4).
  2. Kernel receipts for the record holders (the exponents whose kill column is the largest among
     all smaller exponents): `record_K` for K = 2, 3, 12, 13, 36, 166, 567, …, each the kernel
     evaluation of `∀ p < c, digitMod K p ≠ 2 ∧ digitMod K c = 2 ∧ D K = D`, and the kill column
     `kill_K : R4A.killColumn K = some c` derived from it.

Refuted forms (exact arithmetic `../scripts/r7c_check.py`; smallest counterexamples):
  * "for K < 3 ^ D: c (K) ≥ D ↔ K ∈ surv (D + 1)" — false at K = 2, D = 1 (2 < 3, the kill column of
    4 ^ 2 = 121 subscript 3 is 1 ≥ 1, but 2 ∉ surv 2 = [0, 1]). The columns 0 .. D are free of 2 for
    a member of surv (D + 1), so the exact threshold is D + 1 (`surv_below`).
  * "for K < 3 ^ D: (∃ c, killColumn K = some c ∧ D + 1 ≤ c) ↔ K ∈ surv (D + 1)" — false at K = 0
    (any D ≥ 0): 4 ^ 0 = 1 has no digit 2, so there is no c, while 0 ∈ surv (D + 1). The quiet
    exponents 0, 1, 4 are members of every level; the exact form is the universal one of `surv_below`.
  * "K ∈ surv (D + 1) ↔ ∀ c, killColumn K = some c → D + 1 ≤ c" without `K < 3 ^ D` — false at
    K = 3, D = 1 (the kill column of 4 ^ 3 is 3 ≥ 2, but 3 ≥ 3 ^ 1, so 3 ∉ surv 2).
-/

import spine
import quiet_tree
import r4a_kill
import r7b_modpow

-- The receipts nest at most 60 bounded-quantifier steps; the recursion depth and the heartbeat
-- budget of the elaborator are raised for them (the kernel has no such limits). No
-- `exponentiation.threshold` is set anywhere.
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
K = 13 = 111 subscript 3 is a member of surv 10 and its kill column is 10. -/
theorem kill_ge_of_surv (K n : Nat) (h : K ∈ surv (n + 1)) (c : Nat) (hc : R4A.killColumn K = some c) :
    n + 1 ≤ c := by
  obtain ⟨_, hq⟩ := (surv_mem n K).mp h
  obtain ⟨_, hd, _⟩ := R4A.killColumn_some K c hc
  by_contra hcon
  exact hq c (by omega) hd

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
      obtain ⟨_, _, _, hlow⟩ := R4A.killColumn_some K c hkc
      have hle : c ≤ q := Nat.not_lt.mp fun hqc => hlow q hqc hd
      exact ⟨c, hkc, by omega⟩

/-- THE IDENTITY BEHIND THE RESEARCH SHORTCUT. For K < 3 ^ D:
K is a member of level D + 1 (the columns 0 .. D of 4 ^ K carry no digit 2) if and only if its kill
column, whenever it exists, is at least D + 1. Hence the exponents below 3 ^ D whose kill column
is not below D + 1 are exactly the 2 ^ D members of surv (D + 1), and the largest kill column
below 3 ^ D can be computed on the members of surv (D + 1) alone (`kill_max_surv`). The quiet
exponents (0, 1, 4) are members of every level and have no kill column; they are covered by the
universal form of the right-hand side. REFUTED FORM: "K ∈ surv (D + 1) ↔ ∃ c, killColumn K = some c ∧
D + 1 ≤ c" is false at K = 0, D = 0 (4 ^ 0 = 1 has no digit 2 and 0 ∈ surv 1 = [0]). -/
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
    have heq : c' = c := (Option.some.inj (hc'.trans hc.symm)).symm
    rw [heq]
    exact hle
  · omega

/-- THE CANDIDATE KILL BOUND AS A LEVEL STATEMENT. `R4A.KillBound` (for every K ≥ 1 some column at
most 3 * D K + 3 of 4 ^ K carries the digit 2) holds exactly when no positive exponent is a member
of level 3 * D K + 4: the members of that level are the exponents whose columns 0 .. 3 * D K + 3
are free of 2, and every K lies below 3 ^ (3 * D K + 3). This is the form of the gate of
`R1C.quiet_iff_surv` (`quiet (4 ^ K) ↔ K ∈ surv (2 * K)`). -/
theorem kill_bound_iff_surv :
    R4A.KillBound ↔ ∀ K, 1 ≤ K → K ∉ surv (3 * R4A.D K + 4) := by
  constructor
  · intro hK K h1 hsurv
    obtain ⟨_, hq⟩ := (surv_mem (3 * R4A.D K + 3) K).mp hsurv
    obtain ⟨p, hp, hd⟩ := hK K h1
    exact hq p (by omega) hd
  · intro h K h1
    have hlt : K < 3 ^ (3 * R4A.D K + 3) :=
      Nat.lt_of_lt_of_le (R4A.lt_three_pow_digits K) (R1C.three_pow_le_of_le (by omega))
    by_cases hq : quietN (3 * R4A.D K + 4) K
    · exact absurd ((surv_mem (3 * R4A.D K + 3) K).mpr ⟨hlt, hq⟩) (h K h1)
    · refine Classical.byContradiction fun hcon => ?_
      exact hq fun q hq' hd => hcon ⟨q, by omega, hd⟩

/-! ### 2. Kernel receipts for the record holders -/

/-- FROM A MODULAR RECEIPT TO THE KILL COLUMN. If the modular digits of 4 ^ K in the columns below c
differ from 2, the modular digit in column c is 2, and c < 2 * K, then the kill column of 4 ^ K is c
(the modular digits are the digits, `R7B.digitMod_eq`; the search is exact, `R4A.firstTwoFrom_eq_of_least`). -/
theorem killColumn_of_digitMod (K c : Nat) (hlow : ∀ p, p < c → R7B.digitMod K p ≠ 2)
    (hd : R7B.digitMod K c = 2) (hc : c < 2 * K) : R4A.killColumn K = some c := by
  unfold R4A.killColumn
  refine R4A.firstTwoFrom_eq_of_least 0 (2 * K) c K (Nat.zero_le c) hc ?_ ?_
  · rw [R7B.digitMod_eq K c]
    exact hd
  · intro q _ hq
    rw [R7B.digitMod_eq K q]
    exact hlow q hq

/-- The record holder K = 2 = 2 subscript 3 (one ternary digit): the columns below 1 of 4 ^ 2 carry
no digit 2 and column 1 carries it (4 ^ 2 = 16 = 121 subscript 3). It is the first exponent whose
kill column reaches 1. -/
theorem record_2 : (∀ p, p < 1 → R7B.digitMod 2 p ≠ 2) ∧ R7B.digitMod 2 1 = 2 ∧ R4A.D 2 = 1 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 2 is 1. -/
theorem kill_2 : R4A.killColumn 2 = some 1 :=
  killColumn_of_digitMod 2 1 record_2.1 record_2.2.1 (by decide)

/-- The record holder K = 3 = 10 subscript 3 (two ternary digits): the columns below 3 of 4 ^ 3
carry no digit 2 and column 3 carries it. By exact arithmetic it is the first exponent whose kill
column reaches 3. -/
theorem record_3 : (∀ p, p < 3 → R7B.digitMod 3 p ≠ 2) ∧ R7B.digitMod 3 3 = 2 ∧ R4A.D 3 = 2 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 3 is 3. -/
theorem kill_3 : R4A.killColumn 3 = some 3 :=
  killColumn_of_digitMod 3 3 record_3.1 record_3.2.1 (by decide)

/-- The record holder K = 12 = 110 subscript 3 (three ternary digits): the columns below 10 of
4 ^ 12 carry no digit 2 and column 10 carries it. By exact arithmetic it is the first exponent whose
kill column reaches 10; the exponent 13 = 111 subscript 3 is the other one below 27 (`record_13`). -/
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

/-- The record holder K = 36 = 1100 subscript 3 (four ternary digits): the columns below 11 of
4 ^ 36 carry no digit 2 and column 11 carries it. By exact arithmetic it is the first exponent whose
kill column reaches 11. -/
theorem record_36 : (∀ p, p < 11 → R7B.digitMod 36 p ≠ 2) ∧ R7B.digitMod 36 11 = 2 ∧ R4A.D 36 = 4 :=
  ⟨by decide, by decide, by decide⟩

/-- The kill column of 4 ^ 36 is 11. -/
theorem kill_36 : R4A.killColumn 36 = some 11 :=
  killColumn_of_digitMod 36 11 record_36.1 record_36.2.1 (by decide)

/-- The record holder K = 166 = 20011 subscript 3 (five ternary digits): the columns below 15 of
4 ^ 166 carry no digit 2 and column 15 carries it. By exact arithmetic it is the first exponent whose
kill column reaches 15. -/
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

/-! ### Audit: axioms of every theorem in this file -/

#print axioms surv_mono_digits
#print axioms surv_mono
#print axioms kill_ge_of_surv
#print axioms digit_pow_zero_ne_two
#print axioms killColumn_of_hasTwoBelow
#print axioms surv_below
#print axioms kill_max_surv
#print axioms kill_bound_iff_surv
#print axioms killColumn_of_digitMod
#print axioms record_2
#print axioms kill_2
#print axioms record_3
#print axioms kill_3
#print axioms record_12
#print axioms kill_12
#print axioms record_13
#print axioms kill_13
#print axioms record_36
#print axioms kill_36
#print axioms record_166
#print axioms kill_166
#print axioms record_567
#print axioms kill_567

end R7C
