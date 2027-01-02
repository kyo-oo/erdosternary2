import ErdosTernary2
import R6OdometerLocalityLaw
import N1SpectralBadSpaceLaw

/-!
# Operation 114, seat N11 (wave 20) — THE ρ LAW AS A THEOREM: THE LIFT TRICHOTOMY, THE SURVIVOR COUNT, THE LENGTH LAW

Boss.  Repository mathematics only: the monolith `ErdosTernary2.lean` (line numbers refer to it), seat R6's law
`R6OdometerLocalityLaw.lean` (the residual Ω∞ parent orbit is an odometer in the child origin `m`), seat N1's law
`N1SpectralBadSpaceLaw.lean` (the recurrence step, the Navigation shift, the digit odometer), and Boss's own
modules/0035_docs_GST_GRAPH_OMEGA_INFINITY_INTEGRATED.md §13–13.1 (the bad space, the spectral law of bad infinity,
`ρ ≈ 2.48119 < 3`: "the number of length-N bad prefixes grows like O(ρ^N), whereas the full ternary space has 3^N
prefixes" — "to be proved as a counting law").

THE OBJECT.  A chart `(s,k,m)` has the residual Ω∞ parent orbit of `gstOmega` (L6870-L6886): at row `j` the parent
digit is `gstDigit (X m) j` and the parent carry is the seeded carry `gstAffineMulCarry 4 δ (X m) j`, with
`X m = c s / 3^k + 4^(3^s) * Q(s+k, m)` and the bridge seed `δ = (4 * (c s % 3^k)) / 3^k`.  A row is a SURVIVE
cell — a Happy Gate, digit two in NULL or GST+ — exactly when the gate polynomial vanishes (L6943); every other row
is a bad row (`GSTBadPair`, L4996).  The survivor tree: by R6 the rows `0..r-1` of the orbit of `m` are the rows of
its class `m % 3^r`; the three lifts of a class `ρ < 3^r` are `ρ + 3^r * t`, `t = 0, 1, 2` (HFTAIL_HANDOFF L41:
"Native increment (u→u+t3^n) fixes lower normalized rows and increments row (n) by (t mod 3)").

RESULTS.
  §1 THE LIFT TRICHOTOMY — Boss's ρ law as a theorem.  The three lifts of a class share the carry `C` into the new
     row `r` and carry the three digits `(e + t) % 3` (N1's digit odometer); exactly one lift has digit two at row
     `r`; the carry is always one of `0, 1, 2, 3`.  Carry `0` or `3` ⟹ that lift is the SURVIVE cell (it exits) and
     the other two lifts are bad at row `r` (×2).  Carry `1` or `2` ⟹ all three lifts are bad at row `r` (×3).
  §2 THE COUNTING COROLLARY.  `N_(r+1) = 2 * g_r + 3 * h_r`, where `N_r` is the number of survivor classes of row
     `r` and `g_r` (resp. `h_r`) counts those whose shared carry is `0` or `3` (resp. `1` or `2`); hence
     `2 * N_r ≤ N_(r+1) ≤ 3 * N_r`, `g_r + h_r = N_r`, and `2^r ≤ N_r ≤ 3^r`: the survivor tree is perfect.
     Kernel-decided rows of the tree on charts `(1,1)` (`3, 7, 18`; `g_1 = 2`, `h_1 = 1`) and `(1,2)` (`2, 6`).
  §3 THE LENGTH LAW.  The exit row of a natural origin as a function of its ternary length: the law as a `def`
     (NOT CLAIMED), kernel-decided instances, the induction step on the ternary length stated exactly (NOT CLAIMED),
     the bridge "step + base ⟹ law" PROVED, the locality half of the step PROVED, and a kernel-decided refutation of
     the step with `A = 1`.
Tactics: exact, show, rw, refine, intro, obtain, rcases, induction, by_cases, omega, `simp only` with core Bool and
Nat lemmas, `Nat.strongRecOn`, decide on closed numerals with exponents ≤ 234.  No sorry / admit / axiom /
native_decide / set_option.
-/

/-! ## §0 The row of a class: digit, carry, SURVIVE cell, bad row -/

/-- The parent digit of chart `(s,k,m)` at row `r`: `gstDigit (X m) r` (L6883). -/
def op114_n11_digit (s k m r : Nat) : Nat := gstDigit (op114_n1_X s k m) r

/-- The parent carry of chart `(s,k,m)` at row `r`: the seeded affine carry of `X m` (L6777, L6882). -/
def op114_n11_carry (s k m r : Nat) : Nat := gstAffineMulCarry 4 (op114_n1_seed s k) (op114_n1_X s k m) r

/-- SURVIVE CELL (Happy Gate): the gate polynomial of the parent row vanishes. -/
def op114_n11_survive (s k m r : Nat) : Prop := GSTOmegaGatePolynomial (gstOmega s k m r) = 0

/-- BAD ROW: the gate polynomial of the parent row is nonzero (`GSTOmegaBadSet`, L7013). -/
def op114_n11_badRow (s k m r : Nat) : Prop := GSTOmegaGatePolynomial (gstOmega s k m r) ≠ 0

/-- A bad row is decidable (the gate polynomial is an integer). -/
instance op114_n11_decidableBadRow (s k m r : Nat) : Decidable (op114_n11_badRow s k m r) := by
  unfold op114_n11_badRow
  infer_instance

/-- A SURVIVE cell is decidable. -/
instance op114_n11_decidableSurvive (s k m r : Nat) : Decidable (op114_n11_survive s k m r) := by
  unfold op114_n11_survive
  infer_instance

/-- The parent fields of `gstOmega` in the vocabulary of this file.  LABEL: RESTATEMENT (of seat N1
`op114_n1_parent_fields`, itself `gstOmega` L6882-L6883). -/
theorem op114_n11_fields (s k m r : Nat) :
    (gstOmega s k m r).parentDigit = op114_n11_digit s k m r ∧
      (gstOmega s k m r).parentCarry = op114_n11_carry s k m r :=
  op114_n1_parent_fields s k m r

/-- A row is a SURVIVE cell iff its digit is two and its carry is NULL (0) or GST+ (3).  LABEL: RESTATEMENT (of
`gst_omega_gate_polynomial_zero_iff` L6943-L6945). -/
theorem op114_n11_survive_iff (s k m r : Nat) :
    op114_n11_survive s k m r ↔
      op114_n11_digit s k m r = 2 ∧ (op114_n11_carry s k m r = 0 ∨ op114_n11_carry s k m r = 3) :=
  gst_omega_gate_polynomial_zero_iff (gstOmega s k m r)

/-- A row is bad iff its vertex is Boss's bad pair.  LABEL: RESTATEMENT (of seat N1 `op114_n1_badAt_iff`). -/
theorem op114_n11_badRow_iff (s k m r : Nat) :
    op114_n11_badRow s k m r ↔ GSTBadPair (op114_n11_carry s k m r) (op114_n11_digit s k m r) :=
  op114_n1_badAt_iff s k m r

/-- Every digit is a trit.  LABEL: NEW (from `gstDigit` L4769). -/
theorem op114_n11_digit_lt_three (s k m r : Nat) : op114_n11_digit s k m r < 3 :=
  Nat.mod_lt _ (by decide)

/-- The bridge seed is a carry: `δ ≤ 3`.  LABEL: NEW (arithmetic, L6874). -/
theorem op114_n11_seed_le_three (s k : Nat) : op114_n1_seed s k ≤ 3 := by
  have h1 : c s % 3^k < 3^k := Nat.mod_lt _ (Nat.pow_pos (show 0 < 3 from by decide))
  have h2 : 4 * (c s % 3^k) < 4 * 3^k :=
    (Nat.mul_lt_mul_left (show 0 < 4 from by decide)).mpr h1
  have h3 : 4 * (c s % 3^k) / 3^k < 4 :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (show 0 < 3 from by decide))).mpr h2
  show 4 * (c s % 3^k) / 3^k ≤ 3
  omega

/-- THE FOUR CARRIES.  The parent carry into any row is `0`, `1`, `2` or `3` (NULL, ALT-, ALT- or GST+).  LABEL: NEW. -/
theorem op114_n11_carry_le_three (s k m r : Nat) : op114_n11_carry s k m r ≤ 3 := by
  have hδ := op114_n11_seed_le_three s k
  have h1 : op114_n1_X s k m % 3^r < 3^r := Nat.mod_lt _ (Nat.pow_pos (show 0 < 3 from by decide))
  show (op114_n1_seed s k + 4 * (op114_n1_X s k m % 3^r)) / 3^r ≤ 3
  have h2 : op114_n1_seed s k + 4 * (op114_n1_X s k m % 3^r) < 4 * 3^r := by omega
  have h3 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (show 0 < 3 from by decide))).mpr h2
  omega

/-! ## §1 The lift trichotomy: Boss's ρ law as a theorem -/

/-- The lift of a class `ρ` at row `r` by the trit `t`: `ρ + 3^r * t` (HFTAIL_HANDOFF L41). -/
def op114_n11_lift (ρ r t : Nat) : Nat := ρ + 3^r * t

/-- SHARED CARRY.  The three lifts of a class have the same carry into the new row `r`.  LABEL: RESTATEMENT (of seat
N1 `op114_n1_lift_carry`). -/
theorem op114_n11_lift_carry (s k ρ r t : Nat) (hs : 1 ≤ s) :
    op114_n11_carry s k (op114_n11_lift ρ r t) r = op114_n11_carry s k ρ r :=
  op114_n1_lift_carry s k ρ r t hs

/-- DIGIT ODOMETER.  The lift `ρ + 3^r * t` (`t < 3`) carries digit `(e + t) % 3` at row `r`, where `e` is the digit
of the class.  LABEL: RESTATEMENT (of seat N1 `op114_n1_lift_digit`). -/
theorem op114_n11_lift_digit (s k ρ r t : Nat) (hs : 1 ≤ s) (hρ : ρ < 3^r) (ht : t < 3) :
    op114_n11_digit s k (op114_n11_lift ρ r t) r = (op114_n11_digit s k ρ r + t) % 3 :=
  op114_n1_lift_digit s k ρ r t hs hρ ht

/-- The new row of a lift is bad iff Boss's bad pair holds at the shared carry and the lifted digit.  LABEL: NEW. -/
theorem op114_n11_lift_badRow_iff (s k ρ r t : Nat) (hs : 1 ≤ s) (hρ : ρ < 3^r) (ht : t < 3) :
    op114_n11_badRow s k (op114_n11_lift ρ r t) r ↔
      GSTBadPair (op114_n11_carry s k ρ r) ((op114_n11_digit s k ρ r + t) % 3) := by
  rw [op114_n11_badRow_iff, op114_n11_lift_carry s k ρ r t hs, op114_n11_lift_digit s k ρ r t hs hρ ht]

/-- Exactly one of the three lifts carries digit two at the new row.  LABEL: NEW (from the digit odometer). -/
theorem op114_n11_lift_two_unique (s k ρ r : Nat) (hs : 1 ≤ s) (hρ : ρ < 3^r) :
    ∃ t, t < 3 ∧ op114_n11_digit s k (op114_n11_lift ρ r t) r = 2 ∧
      ∀ t', t' < 3 → op114_n11_digit s k (op114_n11_lift ρ r t') r = 2 → t' = t := by
  have hd : ∀ t, t < 3 → op114_n11_digit s k (op114_n11_lift ρ r t) r = (op114_n11_digit s k ρ r + t) % 3 :=
    fun t ht => op114_n11_lift_digit s k ρ r t hs hρ ht
  have hc : op114_n11_digit s k ρ r = 0 ∨ op114_n11_digit s k ρ r = 1 ∨ op114_n11_digit s k ρ r = 2 := by
    have := op114_n11_digit_lt_three s k ρ r
    omega
  have hex : ∃ t, t < 3 ∧ op114_n11_digit s k (op114_n11_lift ρ r t) r = 2 := by
    rcases hc with h | h | h
    · refine ⟨2, by decide, ?_⟩
      rw [hd 2 (by decide)]
      omega
    · refine ⟨1, by decide, ?_⟩
      rw [hd 1 (by decide)]
      omega
    · refine ⟨0, by decide, ?_⟩
      rw [hd 0 (by decide)]
      omega
  obtain ⟨t₀, ht₀, hd₂⟩ := hex
  refine ⟨t₀, ht₀, hd₂, fun t₁ ht₁ hd₁ => ?_⟩
  rw [hd t₀ ht₀] at hd₂
  rw [hd t₁ ht₁] at hd₁
  omega

/-- (a) NULL / GST+ carry (`0` or `3`): a lift is the SURVIVE cell of row `r` iff it carries digit two.  LABEL: NEW. -/
theorem op114_n11_lift_survive_null (s k ρ r t : Nat) (hs : 1 ≤ s)
    (hC : op114_n11_carry s k ρ r = 0 ∨ op114_n11_carry s k ρ r = 3) :
    op114_n11_survive s k (op114_n11_lift ρ r t) r ↔ op114_n11_digit s k (op114_n11_lift ρ r t) r = 2 := by
  rw [op114_n11_survive_iff, op114_n11_lift_carry s k ρ r t hs]
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases hC with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- (b) ALT− carry (`1` or `2`): every lift is bad at row `r` — no lift is the SURVIVE cell.  LABEL: NEW. -/
theorem op114_n11_lift_bad_alt (s k ρ r t : Nat) (hs : 1 ≤ s)
    (hC : op114_n11_carry s k ρ r = 1 ∨ op114_n11_carry s k ρ r = 2) :
    op114_n11_badRow s k (op114_n11_lift ρ r t) r := by
  rw [op114_n11_badRow_iff, op114_n11_lift_carry s k ρ r t hs]
  unfold GSTBadPair
  rintro ⟨h2, hC'⟩
  omega

/-- (a) in counting form: with carry `0` or `3`, exactly two of the three lifts are bad at row `r` (the third is the
SURVIVE cell).  LABEL: NEW. -/
theorem op114_n11_lift_bad_count_null (s k ρ r : Nat) (hs : 1 ≤ s) (hρ : ρ < 3^r)
    (hC : op114_n11_carry s k ρ r = 0 ∨ op114_n11_carry s k ρ r = 3) :
    (List.range 3).countP (fun t => decide (op114_n11_badRow s k (op114_n11_lift ρ r t) r)) = 2 := by
  obtain ⟨t₀, ht₀, hd₂, hunique⟩ := op114_n11_lift_two_unique s k ρ r hs hρ
  have hsurv : op114_n11_survive s k (op114_n11_lift ρ r t₀) r :=
    (op114_n11_lift_survive_null s k ρ r t₀ hs hC).mpr hd₂
  have hnot : decide (op114_n11_badRow s k (op114_n11_lift ρ r t₀) r) = false :=
    decide_eq_false (fun h => h hsurv)
  have htwo : ∀ t, t < 3 → t ≠ t₀ → decide (op114_n11_badRow s k (op114_n11_lift ρ r t) r) = true := by
    intro t ht hne
    apply decide_eq_true
    intro hsurv'
    apply hne
    refine hunique t ht ?_
    exact (op114_n11_lift_survive_null s k ρ r t hs hC).mp hsurv'
  have hr : List.range 3 = [0, 1, 2] := by decide
  rw [hr, List.countP_cons, List.countP_cons, List.countP_cons, List.countP_nil]
  show (0 + (if decide (op114_n11_badRow s k (op114_n11_lift ρ r 2) r) = true then 1 else 0) +
      (if decide (op114_n11_badRow s k (op114_n11_lift ρ r 1) r) = true then 1 else 0)) +
      (if decide (op114_n11_badRow s k (op114_n11_lift ρ r 0) r) = true then 1 else 0) = 2
  have ht : t₀ = 0 ∨ t₀ = 1 ∨ t₀ = 2 := by omega
  rcases ht with h | h | h
  · subst h
    rw [hnot, htwo 1 (by decide) (by decide), htwo 2 (by decide) (by decide)]
    decide
  · subst h
    rw [hnot, htwo 0 (by decide) (by decide), htwo 2 (by decide) (by decide)]
    decide
  · subst h
    rw [hnot, htwo 0 (by decide) (by decide), htwo 1 (by decide) (by decide)]
    decide

/-- (b) in counting form: with carry `1` or `2`, all three lifts are bad at row `r`.  LABEL: NEW. -/
theorem op114_n11_lift_bad_count_alt (s k ρ r : Nat) (hs : 1 ≤ s)
    (hC : op114_n11_carry s k ρ r = 1 ∨ op114_n11_carry s k ρ r = 2) :
    (List.range 3).countP (fun t => decide (op114_n11_badRow s k (op114_n11_lift ρ r t) r)) = 3 := by
  have hbad : ∀ t, t < 3 → decide (op114_n11_badRow s k (op114_n11_lift ρ r t) r) = true :=
    fun t ht => decide_eq_true (op114_n11_lift_bad_alt s k ρ r t hs hC)
  have hr : List.range 3 = [0, 1, 2] := by decide
  rw [hr, List.countP_cons, List.countP_cons, List.countP_cons, List.countP_nil]
  show (0 + (if decide (op114_n11_badRow s k (op114_n11_lift ρ r 2) r) = true then 1 else 0) +
      (if decide (op114_n11_badRow s k (op114_n11_lift ρ r 1) r) = true then 1 else 0)) +
      (if decide (op114_n11_badRow s k (op114_n11_lift ρ r 0) r) = true then 1 else 0) = 3
  rw [hbad 0 (by decide), hbad 1 (by decide), hbad 2 (by decide)]
  decide

/-- (a) in pair-counting form: with carry `0` or `3`, exactly two lifts are bad at row `r`.  LABEL: NEW. -/
theorem op114_n11_lift_pair_count_null (s k ρ r : Nat) (hs : 1 ≤ s) (hρ : ρ < 3^r)
    (hC : op114_n11_carry s k ρ r = 0 ∨ op114_n11_carry s k ρ r = 3) :
    (List.range 3).countP (fun t =>
      decide (GSTBadPair (op114_n11_carry s k ρ r) ((op114_n11_digit s k ρ r + t) % 3))) = 2 :=
  (List.countP_congr (l := List.range 3) (fun t ht =>
    (decide_eq_true_iff).trans
      ((op114_n11_lift_badRow_iff s k ρ r t hs hρ (List.mem_range.mp ht)).trans decide_eq_true_iff.symm))).symm
    |>.trans (op114_n11_lift_bad_count_null s k ρ r hs hρ hC)

/-- (b) in pair-counting form: with carry `1` or `2`, all three lifts are bad at row `r`.  LABEL: NEW. -/
theorem op114_n11_lift_pair_count_alt (s k ρ r : Nat) (hs : 1 ≤ s) (hρ : ρ < 3^r)
    (hC : op114_n11_carry s k ρ r = 1 ∨ op114_n11_carry s k ρ r = 2) :
    (List.range 3).countP (fun t =>
      decide (GSTBadPair (op114_n11_carry s k ρ r) ((op114_n11_digit s k ρ r + t) % 3))) = 3 :=
  (List.countP_congr (l := List.range 3) (fun t ht =>
    (decide_eq_true_iff).trans
      ((op114_n11_lift_badRow_iff s k ρ r t hs hρ (List.mem_range.mp ht)).trans decide_eq_true_iff.symm))).symm
    |>.trans (op114_n11_lift_bad_count_alt s k ρ r hs hC)

/-! ## §2 The counting corollary: `N_(r+1) = 2 * g_r + 3 * h_r` -/

/-- Counting the trit list with `Bool.toNat` instead of `if`.  LABEL: NEW (core arithmetic). -/
theorem op114_n11_countP_cons_toNat (p : Nat → Bool) (a : Nat) (l : List Nat) :
    (a :: l).countP p = (p a).toNat + l.countP p := by
  rw [List.countP_cons]
  cases h : p a with
  | true =>
    rw [Bool.toNat_true, if_pos rfl]
    omega
  | false =>
    rw [Bool.toNat_false, if_neg (by decide)]
    omega

/-- `countP` over a `flatMap` is the sum of the `countP`s of the pieces.  LABEL: NEW (core arithmetic). -/
theorem op114_n11_countP_flatMap (l : List Nat) (f : Nat → List Nat) (p : Nat → Bool) :
    (l.flatMap f).countP p = (l.map (fun a => (f a).countP p)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]

/-- `countP` through a map.  LABEL: NEW (from `List.countP_map`). -/
theorem op114_n11_countP_map (l : List Nat) (f : Nat → Nat) (p : Nat → Bool) :
    (l.map f).countP p = l.countP (fun a => p (f a)) :=
  List.countP_map

/-- Sum of a constant times an indicator.  LABEL: NEW (core arithmetic). -/
theorem op114_n11_sum_toNat (l : List Nat) (q : Nat → Bool) (c : Nat) :
    (l.map (fun a => c * (q a).toNat)).sum = c * l.countP q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, op114_n11_countP_cons_toNat]
    cases h : q a with
    | true =>
      rw [ih, Bool.toNat_true, Nat.mul_add, Nat.mul_one]
      try omega
    | false =>
      rw [ih, Bool.toNat_false, Nat.mul_add]
      try omega

/-- Sum of an indicator.  LABEL: NEW (from `op114_n11_sum_toNat`). -/
theorem op114_n11_sum_toNat_one (l : List Nat) (q : Nat → Bool) :
    (l.map (fun a => (q a).toNat)).sum = l.countP q := by
  have h := op114_n11_sum_toNat l q 1
  rw [List.map_congr_left (fun a _ => Nat.one_mul _)] at h
  rw [h, Nat.one_mul]

/-- The sum of a pointwise sum.  LABEL: NEW (core arithmetic). -/
theorem op114_n11_sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    omega

/-- A list without repeats counts each of its members once.  LABEL: NEW (core arithmetic). -/
theorem op114_n11_count_one : ∀ (l : List Nat), l.Nodup → ∀ a : Nat, a ∈ l → l.count a = 1 := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons b l ih =>
    intro h a ha
    rw [List.nodup_cons] at h
    obtain ⟨hb, h⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [List.count_cons, beq_self_eq_true, if_pos rfl, List.count_eq_zero.mpr hb]
      try rw [Nat.zero_add]
    · have hba : b ≠ a := fun h => hb (show b ∈ l from h ▸ ha)
      rw [List.count_cons, beq_false_of_ne hba, if_neg (by decide), Nat.add_zero]
      exact ih h a ha

/-- `flatMap` of disjoint nodup lists over a nodup list is nodup.  LABEL: NEW (core arithmetic). -/
theorem op114_n11_nodup_flatMap (f : Nat → List Nat) : ∀ (l : List Nat), l.Nodup →
    (∀ a ∈ l, (f a).Nodup) → (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ u ∈ f a, ∀ v ∈ f b, u ≠ v) →
    (l.flatMap f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _ _; exact List.nodup_nil
  | cons a l ih =>
    intro hl hf hdisj
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl⟩ := hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hl (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (fun b hb c hc => hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)), ?_⟩
    intro x hx y hy
    rw [List.mem_flatMap] at hy
    obtain ⟨b, hb, hyb⟩ := hy
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
      (fun h => ha (h ▸ hb)) x hx y hyb

/-- The lifts of the classes below `n` are all distinct (the three lifts of a class are distinct, and lifts of
distinct classes are distinct).  LABEL: NEW (arithmetic). -/
theorem op114_n11_nodup_lifts (n : Nat) (hn : 0 < n) :
    ((List.range n).flatMap (fun ρ => (List.range 3).map (fun t => ρ + n * t))).Nodup := by
  refine op114_n11_nodup_flatMap _ _ List.nodup_range (fun ρ _ => ?_) (fun a ha b hb hab u hu v hv => ?_)
  · exact List.Pairwise.map _ (fun x y hxy h => hxy (Nat.mul_left_cancel hn (Nat.add_left_cancel h)))
      List.nodup_range
  · rw [List.mem_range] at ha hb
    rw [List.mem_map] at hu hv
    obtain ⟨t₁, ht₁, hu₁⟩ := hu
    obtain ⟨t₂, ht₂, hv₂⟩ := hv
    rw [List.mem_range] at ht₁ ht₂
    have hu₁' : a + n * t₁ = u := hu₁
    have hv₂' : b + n * t₂ = v := hv₂
    intro h
    have h' : a + n * t₁ = b + n * t₂ := hu₁'.trans (h.trans hv₂'.symm)
    have hmod : a % n = b % n := by
      calc a % n = (a + n * t₁) % n := (Nat.add_mul_mod_self_left a n t₁).symm
        _ = (b + n * t₂) % n := by rw [h']
        _ = b % n := Nat.add_mul_mod_self_left b n t₂
    exact hab ((Nat.mod_eq_of_lt ha).symm.trans (hmod.trans (Nat.mod_eq_of_lt hb)))

/-- THE GRID.  The classes below `3 * n` are exactly the three lifts of the classes below `n`, each taken once, so
counting any predicate over them is the same.  LABEL: NEW (core arithmetic). -/
theorem op114_n11_range_three (n : Nat) (hn : 0 < n) (p : Nat → Bool) :
    (List.range (3 * n)).countP p =
      ((List.range n).flatMap (fun ρ => (List.range 3).map (fun t => ρ + n * t))).countP p := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  refine List.Perm.length_eq (List.Perm.filter p ?_)
  refine List.perm_iff_count.mpr (fun a => ?_)
  by_cases ha : a < 3 * n
  · have h1 : a ∈ List.range (3 * n) := List.mem_range.mpr ha
    have h2 : a ∈ (List.range n).flatMap (fun ρ => (List.range 3).map (fun t => ρ + n * t)) := by
      rw [List.mem_flatMap]
      refine ⟨a % n, List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
      rw [List.mem_map]
      refine ⟨a / n, List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr ha), ?_⟩
      show a % n + n * (a / n) = a
      exact Nat.mod_add_div a n
    rw [op114_n11_count_one _ List.nodup_range _ h1, op114_n11_count_one _ (op114_n11_nodup_lifts n hn) _ h2]
  · have h1 : a ∉ List.range (3 * n) := fun h => ha (List.mem_range.mp h)
    have h2 : a ∉ (List.range n).flatMap (fun ρ => (List.range 3).map (fun t => ρ + n * t)) := by
      intro h
      rw [List.mem_flatMap] at h
      obtain ⟨ρ, hρ, hm⟩ := h
      rw [List.mem_map] at hm
      obtain ⟨t, ht, hm⟩ := hm
      rw [List.mem_range] at hρ ht
      have hm' : ρ + n * t = a := hm
      have hle : n * t ≤ n * 2 := Nat.mul_le_mul_left n (show t ≤ 2 by omega)
      exact ha (by omega)
    rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]

/-- NULL / GST+ indicator of a carry (`0` or `3`). -/
def op114_n11_isNull (C : Nat) : Bool := decide (C = 0 ∨ C = 3)

/-- ALT− indicator of a carry (`1` or `2`). -/
def op114_n11_isAlt (C : Nat) : Bool := decide (C = 1 ∨ C = 2)

/-- The survivor count of row `r`: the classes `ρ < 3^r` whose parent orbit is bad on rows `0..r-1` (the row of the
survivor tree; N1's `op114_n1_count` without the restriction `3 ∤ ρ`).  LABEL: NEW. -/
def op114_n11_N (s k r : Nat) : Nat := (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r)

/-- The survivor classes of row `r` whose shared carry into row `r` is NULL or GST+.  LABEL: NEW. -/
def op114_n11_g (s k r : Nat) : Nat :=
  (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r))

/-- The survivor classes of row `r` whose shared carry into row `r` is ALT−.  LABEL: NEW. -/
def op114_n11_h (s k r : Nat) : Nat :=
  (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r))

/-- PER-CLASS COUNT.  The lifts of a class `ρ < 3^r` that survive row `r` (are bad on rows `0..r`) number
`2 * [ρ survives rows 0..r-1 ∧ carry 0 or 3] + 3 * [ρ survives ∧ carry 1 or 2]`.  LABEL: NEW (the trichotomy on
`op114_n1_badPrefix_lift_iff`). -/
theorem op114_n11_lift_count (s k ρ r : Nat) (hs : 1 ≤ s) (hρ : ρ < 3^r) :
    (List.range 3).countP (fun t => op114_n1_badB s k (ρ + 3^r * t) (r+1)) =
      2 * (op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)).toNat +
      3 * (op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)).toNat := by
  have hsplit : ∀ t, t < 3 →
      (op114_n1_badB s k (ρ + 3^r * t) (r+1) = true ↔
        GSTOmegaBadPrefix s k ρ r ∧ GSTBadPair (op114_n11_carry s k ρ r) ((op114_n11_digit s k ρ r + t) % 3)) := by
    intro t ht
    rw [op114_n1_badB_iff, op114_n1_badPrefix_lift_iff s k ρ t r hs hρ]
    refine and_congr_right (fun _ => ?_)
    exact op114_n11_lift_badRow_iff s k ρ r t hs hρ ht
  have hb : op114_n1_badB s k ρ r = true ∨ op114_n1_badB s k ρ r = false := by
    cases op114_n1_badB s k ρ r with
    | true => exact Or.inl rfl
    | false => exact Or.inr rfl
  rcases hb with hb | hb
  · have hbp : GSTOmegaBadPrefix s k ρ r := (op114_n1_badB_iff s k ρ r).1 hb
    have hcongr := List.countP_congr (l := List.range 3)
      (fun t ht => (hsplit t (List.mem_range.mp ht)).trans
        ⟨fun h => decide_eq_true h.2, fun h => ⟨hbp, decide_eq_true_iff.mp h⟩⟩)
    rw [hcongr, hb, Bool.true_and, Bool.true_and]
    by_cases hnull : op114_n11_carry s k ρ r = 0 ∨ op114_n11_carry s k ρ r = 3
    · have hn : op114_n11_isNull (op114_n11_carry s k ρ r) = true := decide_eq_true hnull
      have ha : op114_n11_isAlt (op114_n11_carry s k ρ r) = false := by
        unfold op114_n11_isAlt
        apply decide_eq_false
        intro h
        rcases h with h | h
        · rcases hnull with h' | h' <;> omega
        · rcases hnull with h' | h' <;> omega
      have hcount := op114_n11_lift_pair_count_null s k ρ r hs hρ hnull
      rw [hcount, hn, ha]
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    · have halt : op114_n11_carry s k ρ r = 1 ∨ op114_n11_carry s k ρ r = 2 := by
        have := op114_n11_carry_le_three s k ρ r
        omega
      have ha : op114_n11_isAlt (op114_n11_carry s k ρ r) = true := decide_eq_true halt
      have hn : op114_n11_isNull (op114_n11_carry s k ρ r) = false := by
        unfold op114_n11_isNull
        apply decide_eq_false
        intro h
        rcases h with h | h
        · rcases halt with h' | h' <;> omega
        · rcases halt with h' | h' <;> omega
      have hcount := op114_n11_lift_pair_count_alt s k ρ r hs hρ halt
      rw [hcount, hn, ha]
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.zero_add]
  · have hbp : ¬ GSTOmegaBadPrefix s k ρ r := fun h =>
      Bool.noConfusion (hb.symm.trans ((op114_n1_badB_iff s k ρ r).mpr h))
    have h0 : ∀ t, op114_n1_badB s k (ρ + 3^r * t) (r+1) = false := by
      intro t
      apply Bool.eq_false_iff.mpr
      intro h
      rw [op114_n1_badB_iff] at h
      rw [op114_n1_badPrefix_lift_iff s k ρ t r hs hρ] at h
      exact hbp h.1
    have hz : (List.range 3).countP (fun t => op114_n1_badB s k (ρ + 3^r * t) (r+1)) = 0 :=
      List.countP_eq_zero.mpr (fun t ht h => Bool.eq_false_iff.mp (h0 t) h)
    rw [hz, hb]
    simp only [Bool.false_and, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]

/-- THE COUNTING COROLLARY (Boss's ρ law as a sum).  The survivor row `r+1` is two lifts of every survivor class of
row `r` with a NULL / GST+ carry and three lifts of every survivor class with an ALT− carry.  LABEL: NEW. -/
theorem op114_n11_count_succ (s k r : Nat) (hs : 1 ≤ s) :
    op114_n11_N s k (r+1) = 2 * op114_n11_g s k r + 3 * op114_n11_h s k r := by
  have hpow : 0 < 3^r := Nat.pow_pos (show 0 < 3 from by decide)
  show (List.range (3^(r+1))).countP (fun ρ => op114_n1_badB s k ρ (r+1)) =
    2 * (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)) +
    3 * (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r))
  rw [show 3^(r+1) = 3 * 3^r from (Nat.pow_succ 3 r).trans (Nat.mul_comm (3^r) 3)]
  calc (List.range (3 * 3^r)).countP (fun m => op114_n1_badB s k m (r+1)) =
        ((List.range (3^r)).flatMap (fun ρ => (List.range 3).map (fun t => ρ + 3^r * t))).countP
          (fun m => op114_n1_badB s k m (r+1)) :=
      op114_n11_range_three (3^r) hpow _
    _ = ((List.range (3^r)).map (fun ρ =>
          (List.range 3).countP (fun t => op114_n1_badB s k (ρ + 3^r * t) (r+1)))).sum :=
      (op114_n11_countP_flatMap _ _ _).trans
        (congrArg List.sum (List.map_congr_left
          (fun ρ _ => op114_n11_countP_map (List.range 3) (fun t => ρ + 3^r * t) _)))
    _ = ((List.range (3^r)).map (fun ρ =>
          2 * (op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)).toNat +
          3 * (op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)).toNat)).sum :=
      congrArg List.sum (List.map_congr_left
        (fun ρ hρ => op114_n11_lift_count s k ρ r hs (List.mem_range.mp hρ)))
    _ = ((List.range (3^r)).map (fun ρ =>
          2 * (op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)).toNat)).sum +
        ((List.range (3^r)).map (fun ρ =>
          3 * (op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)).toNat)).sum :=
      (op114_n11_sum_map_add (List.range (3^r)) (fun ρ =>
        2 * (op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)).toNat) (fun ρ =>
        3 * (op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)).toNat))
    _ = 2 * (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)) +
        3 * (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)) :=
      (congrArg (fun x => x + ((List.range (3^r)).map (fun ρ =>
          3 * (op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)).toNat)).sum)
        (op114_n11_sum_toNat (List.range (3^r))
          (fun ρ => op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)) 2)).trans
        (congrArg (fun y => (2 * (List.range (3^r)).countP
            (fun ρ => op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r))) + y)
          (op114_n11_sum_toNat (List.range (3^r))
            (fun ρ => op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)) 3))

/-- Every survivor class has a NULL / GST+ carry or an ALT− carry, never both.  LABEL: NEW (from the four carries). -/
theorem op114_n11_indicator_split (s k ρ r : Nat) :
    (op114_n1_badB s k ρ r).toNat =
      (op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)).toNat +
      (op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)).toNat := by
  have hC := op114_n11_carry_le_three s k ρ r
  cases hb : op114_n1_badB s k ρ r with
  | false =>
    simp only [Bool.false_and, Bool.toNat_false, Nat.add_zero]
  | true =>
    rw [Bool.true_and, Bool.true_and, Bool.toNat_true]
    have hc : op114_n11_carry s k ρ r = 0 ∨ op114_n11_carry s k ρ r = 1 ∨ op114_n11_carry s k ρ r = 2 ∨
      op114_n11_carry s k ρ r = 3 := by omega
    rcases hc with h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide

/-- The survivor classes split into the NULL / GST+ ones and the ALT− ones.  LABEL: NEW. -/
theorem op114_n11_count_split (s k r : Nat) : op114_n11_g s k r + op114_n11_h s k r = op114_n11_N s k r := by
  show (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)) +
      (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)) =
    (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r)
  rw [← op114_n11_sum_toNat_one, ← op114_n11_sum_toNat_one, ← op114_n11_sum_toNat_one]
  show ((List.range (3^r)).map (fun ρ =>
        (op114_n1_badB s k ρ r && op114_n11_isNull (op114_n11_carry s k ρ r)).toNat)).sum +
      ((List.range (3^r)).map (fun ρ =>
        (op114_n1_badB s k ρ r && op114_n11_isAlt (op114_n11_carry s k ρ r)).toNat)).sum =
    ((List.range (3^r)).map (fun ρ => (op114_n1_badB s k ρ r).toNat)).sum
  rw [← op114_n11_sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun ρ _ => (op114_n11_indicator_split s k ρ r).symm))

/-- Each survivor class keeps at least two survivor lifts.  LABEL: NEW. -/
theorem op114_n11_count_succ_ge (s k r : Nat) (hs : 1 ≤ s) : 2 * op114_n11_N s k r ≤ op114_n11_N s k (r+1) := by
  rw [op114_n11_count_succ s k r hs, ← op114_n11_count_split s k r]
  omega

/-- Each survivor class keeps at most three survivor lifts.  LABEL: NEW. -/
theorem op114_n11_count_succ_le (s k r : Nat) (hs : 1 ≤ s) : op114_n11_N s k (r+1) ≤ 3 * op114_n11_N s k r := by
  rw [op114_n11_count_succ s k r hs, ← op114_n11_count_split s k r]
  omega

/-- The empty row: the single class `0` survives row `0` of the tree (no rows to be bad on).  LABEL: NEW. -/
theorem op114_n11_count_zero (s k : Nat) : op114_n11_N s k 0 = 1 := by
  have h1 : op114_n1_badB s k 0 0 = true := decide_eq_true (op114_n1_badPrefix_zero s k 0)
  have hr : List.range (3^0) = [0] := by rw [Nat.pow_zero]; decide
  show (List.range (3^0)).countP (fun ρ => op114_n1_badB s k ρ 0) = 1
  rw [hr, op114_n11_countP_cons_toNat, h1, Bool.toNat_true]
  rfl

/-- THE PERFECT TREE, LOWER BOUND.  The survivor rows are never empty: `2^r ≤ N_r`.  LABEL: NEW. -/
theorem op114_n11_count_lower (s k : Nat) (hs : 1 ≤ s) : ∀ r : Nat, 2^r ≤ op114_n11_N s k r := by
  intro r
  induction r with
  | zero =>
    rw [op114_n11_count_zero, Nat.pow_zero]
    try exact Nat.le_refl 1
  | succ r ih =>
    have h := op114_n11_count_succ_ge s k r hs
    rw [Nat.pow_succ]
    omega

/-- THE PERFECT TREE, UPPER BOUND.  There are only `3^r` classes at row `r`: `N_r ≤ 3^r`.  LABEL: NEW. -/
theorem op114_n11_count_upper (s k : Nat) : ∀ r : Nat, op114_n11_N s k r ≤ 3^r := by
  intro r
  have h := List.countP_le_length (p := fun ρ : Nat => op114_n1_badB s k ρ r) (l := List.range (3^r))
  rw [List.length_range] at h
  exact h

/-! ## §3 The length law: the exit row against the ternary length -/

/-- Ternary length by fuel (structural recursion, so the kernel reduces it on numerals). -/
def op114_n11_len3aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, m => if m = 0 then 0 else 1 + op114_n11_len3aux fuel (m / 3)

/-- THE TERNARY LENGTH: the number of ternary digits of `m` (`len3 0 = 0`, `len3 1 = 1`, `len3 26 = 3`). -/
def op114_n11_len3 (m : Nat) : Nat := op114_n11_len3aux (m+1) m

/-- `n ≤ 3^n`.  LABEL: NEW (arithmetic). -/
theorem op114_n11_le_pow_three : ∀ n : Nat, n ≤ 3^n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 3^n := Nat.pow_pos (show 0 < 3 from by decide)
    rw [Nat.pow_succ]
    omega

/-- The empty word has length zero at every fuel.  LABEL: NEW. -/
theorem op114_n11_len3aux_zero (fuel : Nat) : op114_n11_len3aux fuel 0 = 0 := by
  cases fuel with
  | zero => rfl
  | succ fuel => rfl

/-- FUEL INDEPENDENCE.  For `m < 3^fuel` the fuel does not matter: `len3aux fuel m` is the ternary length.
LABEL: NEW (arithmetic, strong induction on `m`). -/
theorem op114_n11_len3aux_indep : ∀ (m f₁ f₂ : Nat), m < 3^f₁ → m < 3^f₂ →
    op114_n11_len3aux f₁ m = op114_n11_len3aux f₂ m := by
  intro m
  refine Nat.strongRecOn m (fun n ih f₁ f₂ h₁ h₂ => ?_)
  cases f₁ with
  | zero =>
    rw [Nat.pow_zero] at h₁
    have hn : n = 0 := by omega
    subst hn
    exact (op114_n11_len3aux_zero 0).trans (op114_n11_len3aux_zero f₂).symm
  | succ f₁ =>
    cases f₂ with
    | zero =>
      rw [Nat.pow_zero] at h₂
      have hn : n = 0 := by omega
      subst hn
      exact (op114_n11_len3aux_zero (f₁ + 1)).trans (op114_n11_len3aux_zero 0).symm
    | succ f₂ =>
      rw [Nat.pow_succ 3 f₁] at h₁
      rw [Nat.pow_succ 3 f₂] at h₂
      show (if n = 0 then 0 else 1 + op114_n11_len3aux f₁ (n / 3)) =
        (if n = 0 then 0 else 1 + op114_n11_len3aux f₂ (n / 3))
      by_cases hn : n = 0
      · subst hn
        rfl
      · rw [if_neg hn, if_neg hn]
        have hlt : n / 3 < n := Nat.div_lt_self (show 0 < n from by omega) (by decide)
        have hl1 : n / 3 < 3^f₁ := by
          apply (Nat.div_lt_iff_lt_mul (show 0 < 3 from by decide)).mpr
          omega
        have hl2 : n / 3 < 3^f₂ := by
          apply (Nat.div_lt_iff_lt_mul (show 0 < 3 from by decide)).mpr
          omega
        rw [ih (n / 3) hlt f₁ f₂ hl1 hl2]

/-- The length of the empty word.  LABEL: NEW. -/
theorem op114_n11_len3_zero : op114_n11_len3 0 = 0 := rfl

/-- THE LENGTH RECURRENCE.  A positive word has one digit more than its parent word `m / 3`.  LABEL: NEW. -/
theorem op114_n11_len3_pos (m : Nat) (hm : 1 ≤ m) : op114_n11_len3 m = 1 + op114_n11_len3 (m / 3) := by
  show (if m = 0 then 0 else 1 + op114_n11_len3aux m (m / 3)) =
    1 + op114_n11_len3aux (m / 3 + 1) (m / 3)
  rw [if_neg (show m ≠ 0 from by omega)]
  have hlt : m / 3 < m := Nat.div_lt_self (show 0 < m from by omega) (by decide)
  have h1 : m / 3 < 3^m := by
    have := op114_n11_le_pow_three m
    omega
  have h2 : m / 3 < 3^(m / 3 + 1) := by
    have hp := op114_n11_le_pow_three (m / 3)
    have hpos : 0 < 3^(m / 3) := Nat.pow_pos (show 0 < 3 from by decide)
    rw [Nat.pow_succ]
    omega
  rw [op114_n11_len3aux_indep (m / 3) m (m / 3 + 1) h1 h2]

/-- THE LENGTH CHARACTERISED.  A word with `3^r ≤ m < 3^(r+1)` has `r + 1` ternary digits.  LABEL: NEW
(induction on `r`). -/
theorem op114_n11_len3_of_ge_of_le : ∀ (r m : Nat), 3^r ≤ m → m < 3^(r+1) → op114_n11_len3 m = r + 1 := by
  intro r
  induction r with
  | zero =>
    intro m h₁ h₂
    rw [Nat.pow_succ, Nat.pow_zero] at h₂
    rw [Nat.pow_zero] at h₁
    have hm : 1 ≤ m := by omega
    have h0 : m / 3 = 0 := by omega
    rw [op114_n11_len3_pos m hm, h0, op114_n11_len3_zero, Nat.add_zero]
    try rw [Nat.zero_add]
  | succ r ih =>
    intro m h₁ h₂
    rw [Nat.pow_succ] at h₁ h₂
    have hm : 1 ≤ m := by
      have := op114_n11_le_pow_three (r + 1)
      omega
    have hge : 3^r ≤ m / 3 := by
      apply (Nat.le_div_iff_mul_le (show 0 < 3 from by decide)).mpr
      omega
    have hlt : m / 3 < 3^(r+1) := by
      apply (Nat.div_lt_iff_lt_mul (show 0 < 3 from by decide)).mpr
      omega
    rw [op114_n11_len3_pos m hm, ih (m / 3) hge hlt]
    omega

/-- THE LENGTH OF A LIFT.  The lifts `ρ + 3^r * t` (`ρ < 3^r`, `t = 1, 2`) are exactly the words of `r + 1`
digits.  LABEL: NEW. -/
theorem op114_n11_len3_lift (ρ r t : Nat) (hρ : ρ < 3^r) (ht₁ : 1 ≤ t) (ht₂ : t ≤ 2) :
    op114_n11_len3 (ρ + 3^r * t) = r + 1 := by
  have hge : 3^r ≤ ρ + 3^r * t := by
    have h : 3^r * 1 ≤ 3^r * t := Nat.mul_le_mul_left (3^r) ht₁
    rw [Nat.mul_one] at h
    omega
  have hlt : ρ + 3^r * t < 3^(r+1) := by
    have h3 : 3^(r+1) = 3^r * 3 := Nat.pow_succ 3 r
    have h : 3^r * t ≤ 3^r * 2 := Nat.mul_le_mul_left (3^r) ht₂
    omega
  exact op114_n11_len3_of_ge_of_le r _ hge hlt

/-- KERNEL-DECIDED ROWS of the survivor tree on chart `(1,1)`: the full rows `3, 7, 18` (Boss's bad-stream rows
from the ALT− seed; the N11 model: `g_1 = 2`, `h_1 = 1`, `g_2 = 3`, `h_2 = 4`).  LABEL: NEW (kernel-decided;
exponents ≤ 234). -/
theorem op114_n11_rows_111 : op114_n11_N 1 1 1 = 3 ∧ op114_n11_N 1 1 2 = 7 ∧ op114_n11_N 1 1 3 = 18 := by
  decide

theorem op114_n11_gh_111 :
    op114_n11_g 1 1 1 = 2 ∧ op114_n11_h 1 1 1 = 1 ∧ op114_n11_g 1 1 2 = 3 ∧ op114_n11_h 1 1 2 = 4 := by
  decide

/-- KERNEL-DECIDED ROWS on chart `(1,2)`: the bridge seed is a Happy Gate (`g_0 = 1`, `h_0 = 0`), rows `2, 6`
(the N11 model continues `14, 36`; row 3 needs exponents up to `27 * 26`, beyond the kernel's threshold).
LABEL: NEW (kernel-decided; exponents ≤ 216). -/
theorem op114_n11_rows_121 : op114_n11_N 1 2 1 = 2 ∧ op114_n11_N 1 2 2 = 6 := by
  decide

theorem op114_n11_gh_121 : op114_n11_g 1 2 0 = 1 ∧ op114_n11_h 1 2 0 = 0 := by
  decide

/-- THE LENGTH SPECIFIED.  A positive word of length `L` satisfies `3^(L-1) ≤ m < 3^L`.  LABEL: NEW (strong
induction on `m`). -/
theorem op114_n11_len3_spec : ∀ m : Nat, 1 ≤ m →
    3^(op114_n11_len3 m - 1) ≤ m ∧ m < 3^(op114_n11_len3 m) := by
  intro m
  refine Nat.strongRecOn m (fun n ih hn => ?_)
  by_cases h3 : n < 3
  · have hlen : op114_n11_len3 n = 1 := op114_n11_len3_of_ge_of_le 0 n hn h3
    rw [hlen, Nat.pow_zero, Nat.pow_one]
    omega
  · have hdiv : 1 ≤ n / 3 := by omega
    obtain ⟨h₁, h₂⟩ := ih (n / 3) (Nat.div_lt_self (show 0 < n from by omega) (by decide)) hdiv
    have hlenpos : 1 ≤ op114_n11_len3 (n / 3) := by
      have := op114_n11_len3_pos (n / 3) hdiv
      omega
    have hlen : op114_n11_len3 n = 1 + op114_n11_len3 (n / 3) := op114_n11_len3_pos n hn
    have hL1 : op114_n11_len3 (n / 3) - 1 + 1 = op114_n11_len3 (n / 3) := by omega
    have e1 : 3^(op114_n11_len3 (n / 3)) = 3^(op114_n11_len3 (n / 3) - 1) * 3 := by
      rw [← hL1]
      exact Nat.pow_succ _ _
    have e2 : 3^(1 + op114_n11_len3 (n / 3)) = 3^(op114_n11_len3 (n / 3)) * 3 :=
      (congrArg (fun e => 3^e) (Nat.add_comm 1 (op114_n11_len3 (n / 3)))).trans (Nat.pow_succ _ _)
    rw [hlen, show 1 + op114_n11_len3 (n / 3) - 1 = op114_n11_len3 (n / 3) from by omega]
    omega

/-- EXIT BY ROW `e`: the parent orbit of `m` has a SURVIVE cell among the rows `0..e` (the exit row is at most `e`).
This is `¬ GSTOmegaBadPrefix s k m (e+1)`. -/
def op114_n11_exitBy (s k m e : Nat) : Prop := ¬ GSTOmegaBadPrefix s k m (e+1)

/-- Exit by a smaller row gives exit by a larger row.  LABEL: RESTATEMENT (of seat N1 `op114_n1_badPrefix_antitone`). -/
theorem op114_n11_exitBy_mono (s k m e e' : Nat) (h : e ≤ e') (hx : op114_n11_exitBy s k m e) :
    op114_n11_exitBy s k m e' :=
  fun hb => hx (op114_n1_badPrefix_antitone s k m (e+1) (e'+1) (by omega) hb)

/-- THE LENGTH LAW (NOT CLAIMED; the N11 model verifies it up to `m = 10^6`): the parent orbit of every natural
origin `m` with `3 ∤ m` exits by row `A * len3 m + B` — the exit row is linear in the ternary length.  A `def`,
not an axiom. -/
def op114_n11_length_law (s k A B : Nat) : Prop :=
  ∀ m, 1 ≤ m → m % 3 ≠ 0 → op114_n11_exitBy s k m (A * op114_n11_len3 m + B)

/-- KERNEL-DECIDED INSTANCE, chart `(1,1)`, the six open origins of at most two trits, with the model's best pair
on `m ≤ 10^6` `(A, B) = (8, 2)` (exit rows `7, 2, 17, 2, 1, 8`).  LABEL: NEW (kernel-decided; exponents ≤ 72). -/
theorem op114_n11_length_111_1 : op114_n11_exitBy 1 1 1 (8 * op114_n11_len3 1 + 2) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_111_2 : op114_n11_exitBy 1 1 2 (8 * op114_n11_len3 2 + 2) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_111_4 : op114_n11_exitBy 1 1 4 (8 * op114_n11_len3 4 + 2) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_111_5 : op114_n11_exitBy 1 1 5 (8 * op114_n11_len3 5 + 2) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_111_7 : op114_n11_exitBy 1 1 7 (8 * op114_n11_len3 7 + 2) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_111_8 : op114_n11_exitBy 1 1 8 (8 * op114_n11_len3 8 + 2) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

/-- KERNEL-DECIDED INSTANCE, chart `(1,2)`, the open origins `1, 2, 4, 7, 8`, with the model's best pair on the
open origins `(A, B) = (6, 4)` (exit rows `2, 0, 2, 5, 0`).  LABEL: NEW (kernel-decided; exponents ≤ 72). -/
theorem op114_n11_length_121_1 : op114_n11_exitBy 1 2 1 (6 * op114_n11_len3 1 + 4) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_121_2 : op114_n11_exitBy 1 2 2 (6 * op114_n11_len3 2 + 4) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_121_4 : op114_n11_exitBy 1 2 4 (6 * op114_n11_len3 4 + 4) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_121_7 : op114_n11_exitBy 1 2 7 (6 * op114_n11_len3 7 + 4) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_121_8 : op114_n11_exitBy 1 2 8 (6 * op114_n11_len3 8 + 4) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

/-- KERNEL-DECIDED INSTANCE, chart `(2,1)`, the open origins `1, 2, 4, 7, 8`, with the model's best pair
`(A, B) = (8, 1)` (exit rows `8, 6, 1, 3, 6`).  LABEL: NEW (kernel-decided; exponents ≤ 216). -/
theorem op114_n11_length_211_1 : op114_n11_exitBy 2 1 1 (8 * op114_n11_len3 1 + 1) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_211_2 : op114_n11_exitBy 2 1 2 (8 * op114_n11_len3 2 + 1) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_211_4 : op114_n11_exitBy 2 1 4 (8 * op114_n11_len3 4 + 1) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_211_7 : op114_n11_exitBy 2 1 7 (8 * op114_n11_len3 7 + 1) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_211_8 : op114_n11_exitBy 2 1 8 (8 * op114_n11_len3 8 + 1) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

/-- KERNEL-DECIDED INSTANCE, chart `(3,1)`, the open origins `1, 2`, with the model's best pair `(A, B) = (8, 3)`
(exit rows `6, 8`).  LABEL: NEW (kernel-decided; exponents ≤ 162). -/
theorem op114_n11_length_311_1 : op114_n11_exitBy 3 1 1 (8 * op114_n11_len3 1 + 3) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

theorem op114_n11_length_311_2 : op114_n11_exitBy 3 1 2 (8 * op114_n11_len3 2 + 3) := by
  unfold op114_n11_exitBy
  rw [← op114_n1_badB_iff]
  decide

/-- THE INDUCTION STEP ON THE TERNARY LENGTH (NOT CLAIMED; refuted for `A = 1` by `op114_n11_not_step_111_1`).
The exit of a lift `ρ + 3^r * t` of a natural class `ρ` (`1 ≤ r`, `ρ < 3^r`, `3 ∤ ρ`, `t = 1, 2` — so the lift
has `r + 1` ternary digits and `ρ` is its parent class) exceeds the exit of `ρ` by at most `A`: whenever `ρ`
exits by row `e`, the lift exits by row `e + A`. -/
def op114_n11_length_step (s k A : Nat) : Prop :=
  ∀ ρ r t, 1 ≤ r → ρ < 3^r → 1 ≤ t → t ≤ 2 → ρ % 3 ≠ 0 →
    ∀ e, op114_n11_exitBy s k ρ e → op114_n11_exitBy s k (ρ + 3^r * t) (e + A)

/-- THE BASE OF THE INDUCTION: the law on the one-trit origins (`1 ≤ m < 3`). -/
def op114_n11_length_base (s k A B : Nat) : Prop :=
  ∀ m, 1 ≤ m → m < 3 → op114_n11_exitBy s k m (A + B)

/-- A lift keeps the residue mod three: `(ρ + 3^w * 3 * t) % 3 = ρ % 3`.  LABEL: NEW (arithmetic). -/
theorem op114_n11_lift_mod_three (ρ w t : Nat) : (ρ + 3^w * 3 * t) % 3 = ρ % 3 :=
  calc (ρ + 3^w * 3 * t) % 3 = (ρ + 3^w * t * 3) % 3 := by
        rw [Nat.mul_assoc, Nat.mul_comm 3 t, ← Nat.mul_assoc]
    _ = (ρ % 3 + (3^w * t * 3) % 3) % 3 := Nat.add_mod _ _ _
    _ = ρ % 3 := by rw [Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]

/-- THE BRIDGE: step + base ⟹ the length law (strong induction on the origin).  If the exit of every lift of a
natural class exceeds the exit of the class by at most `A`, and the law holds on the one-trit origins, then it
holds on every natural origin.  LABEL: NEW. -/
theorem op114_n11_length_law_of_step (s k A B : Nat) (hstep : op114_n11_length_step s k A)
    (hbase : op114_n11_length_base s k A B) : op114_n11_length_law s k A B := by
  intro n
  refine Nat.strongRecOn n (fun n ih hn hn3 => ?_)
  by_cases h3 : n < 3
  · have hlen : op114_n11_len3 n = 1 := op114_n11_len3_of_ge_of_le 0 n hn h3
    show op114_n11_exitBy s k n (A * op114_n11_len3 n + B)
    rw [hlen, Nat.mul_one]
    exact hbase n hn h3
  · obtain ⟨h₁, h₂⟩ := op114_n11_len3_spec n hn
    have hr1 : 1 ≤ op114_n11_len3 n - 1 := by
      have h1 := op114_n11_len3_pos n hn
      have h2 := op114_n11_len3_pos (n / 3) (show 1 ≤ n / 3 from by omega)
      omega
    -- the parent class ρ and the new trit t of n
    obtain ⟨ρ, t, hρ, ht₁, ht₃, hn'⟩ : ∃ ρ t, ρ < 3^(op114_n11_len3 n - 1) ∧ 1 ≤ t ∧
        t < 3 ∧ n = ρ + 3^(op114_n11_len3 n - 1) * t := by
      refine ⟨n % 3^(op114_n11_len3 n - 1), n / 3^(op114_n11_len3 n - 1),
        Nat.mod_lt _ (Nat.pow_pos (show 0 < 3 from by decide)), ?_, ?_, ?_⟩
      · apply (Nat.le_div_iff_mul_le (k := 3^(op114_n11_len3 n - 1))
            (Nat.pow_pos (show 0 < 3 from by decide))).mpr
        rw [Nat.one_mul]
        exact h₁
      · apply (Nat.div_lt_iff_lt_mul (k := 3^(op114_n11_len3 n - 1))
            (Nat.pow_pos (show 0 < 3 from by decide))).mpr
        have h3' : 3^(op114_n11_len3 n) = 3^(op114_n11_len3 n - 1) * 3 := by
          have e : op114_n11_len3 n - 1 + 1 = op114_n11_len3 n := by omega
          rw [← e]
          exact Nat.pow_succ _ _
        omega
      · exact (Nat.mod_add_div n _).symm
    -- ρ is a natural origin: `3 ∤ n` forces `ρ ≥ 3`'s residue to be nonzero
    have hmod : n % 3 = ρ % 3 := by
      cases hw : op114_n11_len3 n - 1 with
      | zero => omega
      | succ w =>
        rw [hw, Nat.pow_succ] at hn'
        rw [hn', op114_n11_lift_mod_three]
    have ht₂ : t ≤ 2 := by omega
    have hρ1 : 1 ≤ ρ := by
      by_cases hρ0 : 1 ≤ ρ
      · exact hρ0
      · exfalso
        apply hn3
        show n % 3 = 0
        rw [hmod]
        omega
    have hρ3 : ρ % 3 ≠ 0 := by
      intro h
      apply hn3
      show n % 3 = 0
      rw [hmod, h]
    have hρlen : op114_n11_len3 ρ ≤ op114_n11_len3 n - 1 := by
      obtain ⟨hg₁, _⟩ := op114_n11_len3_spec ρ hρ1
      by_cases hcon : op114_n11_len3 ρ ≤ op114_n11_len3 n - 1
      · exact hcon
      · exfalso
        have hle : op114_n11_len3 n - 1 ≤ op114_n11_len3 ρ - 1 := by omega
        have hpow : 3^(op114_n11_len3 n - 1) ≤ 3^(op114_n11_len3 ρ - 1) :=
          Nat.pow_le_pow_right (show 0 < 3 from by decide) hle
        omega
    have hρlt : ρ < n := by
      have hp : 0 < 3^(op114_n11_len3 n - 1) := Nat.pow_pos (show 0 < 3 from by decide)
      have hmul : 3^(op114_n11_len3 n - 1) * 1 ≤ 3^(op114_n11_len3 n - 1) * t := Nat.mul_le_mul_left _ ht₁
      rw [Nat.mul_one] at hmul
      omega
    obtain hx := hstep ρ (op114_n11_len3 n - 1) t hr1 hρ ht₁ ht₂ hρ3 _ (ih ρ hρlt hρ1 hρ3)
    rw [← hn'] at hx
    refine op114_n11_exitBy_mono s k n _ (A * op114_n11_len3 n + B) ?_ hx
    have hmul : A * (op114_n11_len3 ρ + 1) ≤ A * op114_n11_len3 n :=
      Nat.mul_le_mul_left A (by omega)
    have heq : A * (op114_n11_len3 ρ + 1) = A * op114_n11_len3 ρ + A := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- LOCALITY — the proved half of the step: rows below `r` do not see the lift.  If the class `m % 3^r` exits by
row `e` with `e < r`, so does `m`.  LABEL: RESTATEMENT (of R6 `op114_r6_badPrefix_residual`, `op114_r6_badPrefix_congr`). -/
theorem op114_n11_exit_local (s k m r e : Nat) (hs : 1 ≤ s) (her : e < r)
    (h : op114_n11_exitBy s k (m % 3^r) e) : op114_n11_exitBy s k m e :=
  fun hm => h ((op114_r6_badPrefix_congr s k (m % 3^r) m (e+1) hs
    ((op114_r6_residue_mod m r (e+1) (by omega)).symm)).2 hm)

/-- THE STEP WITH `A = 1` IS FALSE on chart `(1,1)` (kernel-decided): the class `1` exits by row `7`, and its lift
`4 = 1 + 3` is bad on rows `0..8` (the N11 model: exit row `17`).  So the naive induction step cannot prove the
length law with `A = 1`; on the N11 model the excess `exit(m) − exit(m mod 3^(len−1))` reaches `62` (chart `(1,1)`,
`m = 153290`).  LABEL: NEW (kernel-decided; exponents ≤ 36). -/
theorem op114_n11_not_step_111_1 : ¬ op114_n11_length_step 1 1 1 := by
  intro hstep
  have h7 : op114_n11_exitBy 1 1 1 7 := by
    unfold op114_n11_exitBy
    rw [← op114_n1_badB_iff]
    decide
  have hx := hstep 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) 7 h7
  have hbad : GSTOmegaBadPrefix 1 1 4 9 := by rw [← op114_n1_badB_iff]; decide
  exact hx hbad

#print axioms op114_n11_decidableBadRow
#print axioms op114_n11_decidableSurvive
#print axioms op114_n11_fields
#print axioms op114_n11_survive_iff
#print axioms op114_n11_badRow_iff
#print axioms op114_n11_digit_lt_three
#print axioms op114_n11_seed_le_three
#print axioms op114_n11_carry_le_three
#print axioms op114_n11_lift_carry
#print axioms op114_n11_lift_digit
#print axioms op114_n11_lift_badRow_iff
#print axioms op114_n11_lift_two_unique
#print axioms op114_n11_lift_survive_null
#print axioms op114_n11_lift_bad_alt
#print axioms op114_n11_lift_bad_count_null
#print axioms op114_n11_lift_bad_count_alt
#print axioms op114_n11_lift_pair_count_null
#print axioms op114_n11_lift_pair_count_alt
#print axioms op114_n11_countP_cons_toNat
#print axioms op114_n11_countP_flatMap
#print axioms op114_n11_countP_map
#print axioms op114_n11_sum_toNat
#print axioms op114_n11_sum_toNat_one
#print axioms op114_n11_sum_map_add
#print axioms op114_n11_count_one
#print axioms op114_n11_nodup_flatMap
#print axioms op114_n11_nodup_lifts
#print axioms op114_n11_range_three
#print axioms op114_n11_lift_count
#print axioms op114_n11_count_succ
#print axioms op114_n11_indicator_split
#print axioms op114_n11_count_split
#print axioms op114_n11_count_succ_ge
#print axioms op114_n11_count_succ_le
#print axioms op114_n11_count_zero
#print axioms op114_n11_count_lower
#print axioms op114_n11_count_upper
#print axioms op114_n11_le_pow_three
#print axioms op114_n11_len3aux_zero
#print axioms op114_n11_len3aux_indep
#print axioms op114_n11_len3_zero
#print axioms op114_n11_len3_pos
#print axioms op114_n11_len3_of_ge_of_le
#print axioms op114_n11_len3_lift
#print axioms op114_n11_len3_spec
#print axioms op114_n11_exitBy_mono
#print axioms op114_n11_length_111_1
#print axioms op114_n11_length_111_2
#print axioms op114_n11_length_111_4
#print axioms op114_n11_length_111_5
#print axioms op114_n11_length_111_7
#print axioms op114_n11_length_111_8
#print axioms op114_n11_length_121_1
#print axioms op114_n11_length_121_2
#print axioms op114_n11_length_121_4
#print axioms op114_n11_length_121_7
#print axioms op114_n11_length_121_8
#print axioms op114_n11_length_211_1
#print axioms op114_n11_length_211_2
#print axioms op114_n11_length_211_4
#print axioms op114_n11_length_211_7
#print axioms op114_n11_length_211_8
#print axioms op114_n11_length_311_1
#print axioms op114_n11_length_311_2
#print axioms op114_n11_lift_mod_three
#print axioms op114_n11_length_law_of_step
#print axioms op114_n11_exit_local
#print axioms op114_n11_not_step_111_1
#print axioms op114_n11_rows_111
#print axioms op114_n11_gh_111
#print axioms op114_n11_rows_121
#print axioms op114_n11_gh_121
