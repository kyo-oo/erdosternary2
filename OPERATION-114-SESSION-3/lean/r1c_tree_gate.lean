import quiet_tree

namespace R1C

/-
r1c_tree_gate.lean — finite determination of quietness, the gate of the powers-of-4 problem
written as an integer-point exclusion in the survivor tree, and the density law of the quiet
exponents (Operation 114, session 3, selector round r1c).

Lean 4.33.0-rc2 core only (plus `spine.lean` and `quiet_tree.lean`, same toolchain).
No placeholders, no new axioms, kernel evaluation only on closed numerals.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`quiet x` : no ternary digit of x equals 2.

Part 1 (finite determination and the gate):
  * `four_pow_lt`       : 4 ^ K < 3 ^ (2 * K) for K ≥ 1, so every digit of 4 ^ K at a column
                          ≥ 2 * K vanishes (`digit_zero_of_lt`);
  * `quiet_iff_finite`  : quietness of 4 ^ K is decided by its digits below column 2 * K;
  * `quietN_mod`        : the digits below column n + 1 depend only on the exponent mod 3 ^ n;
  * `quiet_iff_surv`    : quiet (4 ^ K) ↔ K is a member of level 2 * K of the survivor tree;
  * `gate_iff_tree`, `erdos_pow4_iff_tree` : the gate and the full conjecture, written as the
                          absence of an integer point K ≥ 5 in level 2 * K of the tree.

Part 2 (density law):
  * `quiet_period_count` : one block of 3 ^ n exponents holds exactly 2 ^ n classes that pass
                          column n + 1 (`quiet_classes_count`);
  * `quiet_block_bound`  : at most 2 ^ n * (N / 3 ^ n + 1) exponents below N pass column n + 1;
  * `quiet_exponents_bound`, `quiet_density_zero` : consequences for the quiet exponents.
-/

/-- All ternary digits of x lie in {0, 1}. -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-! ### Part 1 — finite determination of quietness -/

/-- For K ≥ 1 the power 4 ^ K is below 3 ^ (2 * K) (induction on K from 4 < 9). -/
theorem four_pow_lt (K : Nat) (hK : 1 ≤ K) : 4 ^ K < 3 ^ (2 * K) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0
      decide
    · have e1 : 4 ^ (K + 1) = 4 ^ K * 4 := Nat.pow_succ 4 K
      have e2 : 3 ^ (2 * (K + 1)) = 3 ^ (2 * K) * 9 := by
        have h3 : 3 ^ 2 = 9 := by decide
        rw [show 2 * (K + 1) = 2 * K + 2 from by omega, Nat.pow_add, h3]
      have e3 := ih (by omega)
      omega

/-- A number below 3 ^ p has digit 0 in column p. -/
theorem digit_zero_of_lt {p x : Nat} (h : x < 3 ^ p) : d p x = 0 := by
  unfold d
  rw [Nat.div_eq_of_lt h]

/-- The powers of 3 are monotone in the exponent. -/
theorem three_pow_le_of_le {m n : Nat} (h : m ≤ n) : 3 ^ m ≤ 3 ^ n :=
  Nat.le_of_dvd (three_pow_pos n) (Nat.pow_dvd_pow 3 h)

/-- K < 3 ^ K. -/
theorem lt_three_pow (K : Nat) : K < 3 ^ K := by
  induction K with
  | zero => exact three_pow_pos 0
  | succ K ih =>
    have h2 : 3 ^ (K + 1) = 3 ^ K * 3 := Nat.pow_succ 3 K
    omega

/-- FINITE DETERMINATION: for K ≥ 1, quietness of 4 ^ K is decided by its digits below column
2 * K (every digit at a column ≥ 2 * K is 0). -/
theorem quiet_iff_finite (K : Nat) (hK : 1 ≤ K) : quiet (4 ^ K) ↔ quietN (2 * K) K := by
  constructor
  · intro h q hq
    exact h q
  · intro h p
    by_cases hp : p < 2 * K
    · exact h p hp
    · have h1 := four_pow_lt K hK
      have h2 := three_pow_le_of_le (show 2 * K ≤ p by omega)
      have hlt : 4 ^ K < 3 ^ p := by omega
      rw [digit_zero_of_lt hlt]
      decide

/-- PERIODICITY: the digits of 4 ^ K below column n + 1 depend only on K mod 3 ^ n. -/
theorem quietN_mod (n K : Nat) : quietN (n + 1) (K % 3 ^ n) ↔ quietN (n + 1) K := by
  have hK : K = lift n (K % 3 ^ n) (K / 3 ^ n) := by
    dsimp [lift]
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div K (3 ^ n)).symm
  have key : ∀ q, q ≤ n → d q (4 ^ K) = d q (4 ^ (K % 3 ^ n)) := by
    intro q hq
    have h1 : d q (4 ^ (lift n (K % 3 ^ n) (K / 3 ^ n))) = d q (4 ^ (K % 3 ^ n)) :=
      digits_lift n _ _ hq
    rw [← hK] at h1
    exact h1
  constructor
  · intro h q hq
    rw [key q (by omega)]
    exact h q hq
  · intro h q hq
    rw [← key q (by omega)]
    exact h q hq

/-- TREE FORM: for K ≥ 1, quiet (4 ^ K) ↔ K is a member of level 2 * K of the survivor tree. -/
theorem quiet_iff_surv (K : Nat) (hK : 1 ≤ K) : quiet (4 ^ K) ↔ K ∈ surv (2 * K) := by
  have hm := surv_mem (2 * K - 1) K
  rw [show (2 * K - 1) + 1 = 2 * K from by omega] at hm
  rw [hm]
  constructor
  · intro h
    refine ⟨?_, (quiet_iff_finite K hK).mp h⟩
    have h1 := lt_three_pow K
    have h2 := three_pow_le_of_le (show K ≤ 2 * K - 1 by omega)
    omega
  · intro h
    exact (quiet_iff_finite K hK).mpr h.2

/-- A number that is not quiet has a digit 2 (classical). -/
theorem not_quiet_iff (x : Nat) : ¬ quiet x ↔ ∃ p, d p x = 2 := by
  constructor
  · intro h
    exact Classical.byContradiction fun hc => h fun p hdp => hc ⟨p, hdp⟩
  · intro h
    obtain ⟨p, hp⟩ := h
    intro hq
    exact hq p hp

/-- THE GATE IN TREE FORM: "no quiet power of 4 for K ≥ 5" ↔ "no integer point K ≥ 5 in level
2 * K of the survivor tree". -/
theorem gate_iff_tree :
    (∀ K, 5 ≤ K → ¬ quiet (4 ^ K)) ↔ ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K) := by
  constructor
  · intro h hex
    obtain ⟨K, hK5, hmem⟩ := hex
    exact h K hK5 ((quiet_iff_surv K (by omega)).mpr hmem)
  · intro h K hK5 hq
    exact h ⟨K, hK5, (quiet_iff_surv K (by omega)).mp hq⟩

/-- The Erdős ternary conjecture for powers of 4, written as the absence of an integer point
K ≥ 5 in level 2 * K of the survivor tree. -/
theorem erdos_pow4_iff_tree :
    (∀ K, 5 ≤ K → ∃ p, d p (4 ^ K) = 2) ↔ ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K) := by
  constructor
  · intro h
    refine gate_iff_tree.mp fun K hK5 hq => ?_
    exact (not_quiet_iff _).mpr (h K hK5) hq
  · intro h K hK5
    exact (not_quiet_iff _).mp ((gate_iff_tree.mpr h) K hK5)

/-! ### Part 2 — the density of the quiet exponents -/

/-- Two numbers with the same digits below column n have the same Boolean quietness. -/
theorem quietB_eq_of_iff {n x y : Nat} (h : quietN n x ↔ quietN n y) : quietB n x = quietB n y := by
  cases hx : quietB n x with
  | true =>
    have hy : quietB n y = true := (quietB_iff n y).mpr (h.mp ((quietB_iff n x).mp hx))
    rw [hy]
  | false =>
    cases hy : quietB n y with
    | true =>
      have hx' : quietB n x = true := (quietB_iff n x).mpr (h.mpr ((quietB_iff n y).mp hy))
      exact Bool.noConfusion (hx'.symm.trans hx)
    | false => rfl

/-- Digits below column n + 1 are unchanged when the exponent is lifted by a multiple of 3 ^ n. -/
theorem quietN_lift (n b r : Nat) : quietN (n + 1) (r + b * 3 ^ n) ↔ quietN (n + 1) r := by
  have hkey : ∀ q, q ≤ n → d q (4 ^ (r + b * 3 ^ n)) = d q (4 ^ r) :=
    fun q hq => digits_lift n r b hq
  constructor
  · intro h q hq
    rw [← hkey q (by omega)]
    exact h q hq
  · intro h q hq
    rw [hkey q (by omega)]
    exact h q hq

/-- The Boolean quietness of an exponent at depth n + 1 has period 3 ^ n. -/
theorem quietB_mod (n b r : Nat) : quietB (n + 1) (b * 3 ^ n + r) = quietB (n + 1) r := by
  have h : b * 3 ^ n + r = r + b * 3 ^ n := Nat.add_comm (b * 3 ^ n) r
  rw [h]
  exact quietB_eq_of_iff (quietN_lift n b r)

/-- Nesting of the survivor levels: a class of level n + 2 reduces modulo 3 ^ n to a class of
level n + 1. (The levels are lists of representatives in [0, 3 ^ n) and are not nested as
lists; the nesting is a nesting of residue classes.) -/
theorem surv_mono (n : Nat) : ∀ x, x ∈ surv (n + 2) → x % 3 ^ n ∈ surv (n + 1) := by
  intro x hx
  obtain ⟨_, hq⟩ := (surv_mem (n + 1) x).mp hx
  exact (surv_mem n (x % 3 ^ n)).mpr
    ⟨Nat.mod_lt _ (three_pow_pos n), (quietN_mod n x).mpr fun q hq' => hq q (by omega)⟩

/-- Every quiet exponent lies in every survivor level, modulo the level's period. -/
theorem quiet_surv_mod (n K : Nat) (h : quiet (4 ^ K)) : K % 3 ^ n ∈ surv (n + 1) :=
  (surv_mem n _).mpr ⟨Nat.mod_lt _ (three_pow_pos n), (quietN_mod n K).mpr fun q _ => h q⟩

/-- One block of 3 ^ n exponents holds exactly 2 ^ n classes that pass column n + 1
(restatement of `quiet_classes_count`). -/
theorem quiet_period_count (n : Nat) :
    ((List.range (3 ^ n)).filter (fun r => quietB (n + 1) r)).length = 2 ^ n :=
  quiet_classes_count n

/-- The number of elements of a list on which a Boolean predicate holds. -/
def countB (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: l => countB p l + (if p a = true then 1 else 0)

theorem countB_cons_eq (p : Nat → Bool) (a : Nat) (l : List Nat) :
    countB p (a :: l) = countB p l + (if p a = true then 1 else 0) := rfl

/-- The count is the length of the filtered list. -/
theorem countB_filter_length (p : Nat → Bool) : ∀ l : List Nat, (l.filter p).length = countB p l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, countB_cons_eq]
    by_cases hp : p a = true
    · rw [if_pos hp, if_pos hp, List.length_cons, ih]
    · rw [if_neg hp, if_neg hp, ih, Nat.add_zero]

/-- Pointwise equal predicates count the same. -/
theorem countB_congr (p q : Nat → Bool) : ∀ (l : List Nat), (∀ x ∈ l, p x = q x) →
    countB p l = countB q l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [countB_cons_eq, countB_cons_eq, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- The count over an appended list is the sum of the counts. -/
theorem countB_append (p : Nat → Bool) : ∀ (l₁ l₂ : List Nat),
    countB p (l₁ ++ l₂) = countB p l₁ + countB p l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂
    rw [List.nil_append, show countB p ([] : List Nat) = 0 from rfl, Nat.zero_add]
  | cons a l ih =>
    intro l₂
    rw [List.cons_append, countB_cons_eq, countB_cons_eq, ih l₂]
    omega

/-- The count over a mapped list is the count of the composed predicate. -/
theorem countB_map (q : Nat → Bool) (f : Nat → Nat) : ∀ (l : List Nat),
    countB q (l.map f) = countB (fun x => q (f x)) l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, countB_cons_eq, countB_cons_eq, ih]

/-- A range of length m, shifted by a, is a mapped range. -/
theorem range_add_map (m : Nat) : ∀ a : Nat,
    List.range (a + m) = List.range a ++ (List.range m).map (fun j => a + j) := by
  induction m with
  | zero => intro a; simp
  | succ m ih =>
    intro a
    have h1 : a + (m + 1) = a + m + 1 := by omega
    simp only [h1, List.range_succ, ih a, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc]

/-- The count over a range splits at a shift. -/
theorem countB_range_add (q : Nat → Bool) (a m : Nat) :
    countB q (List.range (a + m)) =
      countB q (List.range a) + countB (fun j => q (a + j)) (List.range m) := by
  rw [range_add_map m a, countB_append, countB_map]

/-- A longer range counts at least as much. -/
theorem countB_range_le (q : Nat → Bool) (m n : Nat) :
    countB q (List.range m) ≤ countB q (List.range (m + n)) := by
  rw [countB_range_add]
  omega

/-- A predicate with period P: the count below k periods. -/
theorem countB_periodic (P : Nat) (q : Nat → Bool) (hper : ∀ k r, q (P * k + r) = q r) (k : Nat) :
    countB q (List.range (P * k)) = countB q (List.range P) * k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, List.range_zero]
    rfl
  | succ k ih =>
    rw [Nat.mul_succ P k, countB_range_add,
      countB_congr (fun j => q (P * k + j)) q (List.range P) (fun j _ => hper k j), ih,
      Nat.mul_succ (countB q (List.range P)) k]

/-- A predicate with period P: the count below N is at most the count of the
complete periods of N plus the count of the incomplete last one. -/
theorem countB_periodic_le (P : Nat) (q : Nat → Bool) (hper : ∀ k r, q (P * k + r) = q r) (N : Nat) :
    countB q (List.range N) ≤ countB q (List.range P) * (N / P) + countB q (List.range (N % P)) := by
  have h1 : List.range N = List.range (P * (N / P) + N % P) :=
    congrArg List.range (Nat.div_add_mod N P).symm
  rw [h1, countB_range_add,
    countB_congr (fun j => q (P * (N / P) + j)) q (List.range (N % P)) (fun j _ => hper (N / P) j),
    countB_periodic P q hper (N / P)]
  exact Nat.le_refl _

/-- THE BLOCK BOUND: at most 2 ^ n * (N / 3 ^ n + 1) exponents below N pass column n + 1 —
exactly 2 ^ n in each of the N / 3 ^ n complete blocks of length 3 ^ n (by periodicity), and at
most 2 ^ n in the incomplete last block. -/
theorem quiet_block_bound (n N : Nat) :
    ((List.range N).filter (fun K => quietB (n + 1) K)).length ≤ 2 ^ n * (N / 3 ^ n + 1) := by
  rw [countB_filter_length]
  have hper : ∀ k r, (fun K => quietB (n + 1) K) (3 ^ n * k + r) = (fun K => quietB (n + 1) K) r := by
    intro k r
    show quietB (n + 1) (3 ^ n * k + r) = quietB (n + 1) r
    rw [Nat.mul_comm (3 ^ n) k]
    exact quietB_mod n k r
  have hle := countB_periodic_le (3 ^ n) (fun K => quietB (n + 1) K) hper N
  have hfull : countB (fun K => quietB (n + 1) K) (List.range (3 ^ n)) = 2 ^ n := by
    rw [← countB_filter_length]
    exact quiet_period_count n
  have hrest : countB (fun K => quietB (n + 1) K) (List.range (N % 3 ^ n))
      ≤ countB (fun K => quietB (n + 1) K) (List.range (3 ^ n)) := by
    have hmod : N % 3 ^ n < 3 ^ n := Nat.mod_lt _ (three_pow_pos n)
    have h := countB_range_le (fun K => quietB (n + 1) K) (N % 3 ^ n) (3 ^ n - N % 3 ^ n)
    rw [show N % 3 ^ n + (3 ^ n - N % 3 ^ n) = 3 ^ n from by omega] at h
    exact h
  rw [hfull] at hle hrest
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- A member of a list splits the list around it. -/
theorem append_of_mem (a : Nat) : ∀ (l : List Nat), a ∈ l → ∃ s t, l = s ++ a :: t := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons b l ih =>
    intro h
    rcases List.mem_cons.mp h with hba | h
    · subst hba
      exact ⟨[], l, rfl⟩
    · obtain ⟨s, t, ht⟩ := ih h
      exact ⟨b :: s, t, by rw [ht, List.cons_append]⟩

/-- A list without repetition inside another list is at most as long. -/
theorem length_le_of_subset : ∀ (l₁ : List Nat), l₁.Nodup → ∀ l₂ : List Nat,
    (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ l₂ _; simp
  | cons a l ih =>
    intro hnd l₂ hsub
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    obtain ⟨s, t, hlt⟩ := append_of_mem a l₂ (hsub a List.mem_cons_self)
    have hsub' : ∀ x ∈ l, x ∈ s ++ t := by
      intro x hx
      have hxl : x ∈ s ++ a :: t := by rw [← hlt]; exact hsub x (List.mem_cons_of_mem a hx)
      rcases List.mem_append.mp hxl with hx' | hx'
      · exact List.mem_append.mpr (Or.inl hx')
      · rcases List.mem_cons.mp hx' with hxa | hx'
        · rw [hxa] at hx; exact absurd hx ha
        · exact List.mem_append.mpr (Or.inr hx')
    have hlen := ih hl (s ++ t) hsub'
    rw [List.length_append] at hlen
    rw [hlt, List.length_append, List.length_cons, List.length_cons]
    omega

/-- CONSEQUENCE: a duplicate-free list of quiet exponents below N has at most
2 ^ n * (N / 3 ^ n + 1) members, for every depth n. -/
theorem quiet_exponents_bound (n N : Nat) (l : List Nat) (hl : l.Nodup)
    (h : ∀ K ∈ l, K < N ∧ quiet (4 ^ K)) : l.length ≤ 2 ^ n * (N / 3 ^ n + 1) := by
  have hsub : ∀ K ∈ l, K ∈ (List.range N).filter (fun K => quietB (n + 1) K) := by
    intro K hK
    obtain ⟨hlt, hq⟩ := h K hK
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, (quietB_iff (n + 1) K).mpr fun q _ => hq q⟩
  calc l.length ≤ ((List.range N).filter (fun K => quietB (n + 1) K)).length :=
        length_le_of_subset l hl _ hsub
    _ ≤ 2 ^ n * (N / 3 ^ n + 1) := quiet_block_bound n N

/-- DENSITY ZERO: the number of exponents below N passing column n + 1, multiplied by 3 ^ n,
is at most 2 ^ n * (N + 3 ^ n). -/
theorem quiet_density_zero (n N : Nat) :
    ((List.range N).filter (fun K => quietB (n + 1) K)).length * 3 ^ n ≤ 2 ^ n * (N + 3 ^ n) := by
  have h := quiet_block_bound n N
  have hdm : 3 ^ n * (N / 3 ^ n) + N % 3 ^ n = N := Nat.div_add_mod N (3 ^ n)
  have h1 : ((List.range N).filter (fun K => quietB (n + 1) K)).length * 3 ^ n
      ≤ 2 ^ n * (N / 3 ^ n + 1) * 3 ^ n := Nat.mul_le_mul_right _ h
  have h2 : 2 ^ n * (N / 3 ^ n + 1) * 3 ^ n = 2 ^ n * (3 ^ n * (N / 3 ^ n) + 3 ^ n) := by
    nring
  have h3 : 2 ^ n * (3 ^ n * (N / 3 ^ n) + 3 ^ n) ≤ 2 ^ n * (N + 3 ^ n) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-! ### Audit -/

#print axioms four_pow_lt
#print axioms digit_zero_of_lt
#print axioms three_pow_le_of_le
#print axioms lt_three_pow
#print axioms quiet_iff_finite
#print axioms quietN_mod
#print axioms quiet_iff_surv
#print axioms not_quiet_iff
#print axioms gate_iff_tree
#print axioms erdos_pow4_iff_tree
#print axioms quietB_eq_of_iff
#print axioms quietN_lift
#print axioms quietB_mod
#print axioms surv_mono
#print axioms quiet_surv_mod
#print axioms quiet_period_count
#print axioms countB_cons_eq
#print axioms countB_filter_length
#print axioms countB_congr
#print axioms countB_append
#print axioms countB_map
#print axioms range_add_map
#print axioms countB_range_add
#print axioms countB_range_le
#print axioms countB_periodic
#print axioms countB_periodic_le
#print axioms quiet_block_bound
#print axioms append_of_mem
#print axioms length_le_of_subset
#print axioms quiet_exponents_bound
#print axioms quiet_density_zero

end R1C
