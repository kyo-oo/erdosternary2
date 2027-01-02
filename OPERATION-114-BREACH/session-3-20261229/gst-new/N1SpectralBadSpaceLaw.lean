import ErdosTernary2
import R6OdometerLocalityLaw

/-!
# Operation 114, seat N1 (wave 20) — THE SPECTRAL LAW OF BAD INFINITY AS A COUNTING LAW ON THE RESIDUAL Ω∞ ORBIT

Boss.  Repository mathematics only: the monolith `ErdosTernary2.lean` (line numbers refer to it) and seat R6's law
`R6OdometerLocalityLaw.lean` (the parent Ω∞ orbit is an odometer in the child origin `m`).  Boss's unexecuted moves
#3 and #4 of the palette (modules/0035_docs_GST_GRAPH_OMEGA_INFINITY_INTEGRATED.md L373-L427):

* the bad space `B_C` of ternary streams whose GST ×4 trajectory from carry `C` never meets a Happy Gate is the
  greatest fixed point of the graph `B₀ = 3B₀ ∪ (1+3B₁)`, `B₁ = 3B₀ ∪ (1+3B₁) ∪ (2+3B₃)`,
  `B₂ = 3B₀ ∪ (1+3B₂) ∪ (2+3B₃)`, `B₃ = 3B₁ ∪ (1+3B₂)` (L377-L383), with the structural matrix
  `M = [1 1 0 0; 1 1 0 1; 1 0 1 1; 0 1 1 0]` (L397-L401), characteristic polynomial `(λ-1)(λ³-2λ²-2λ+2)`
  (L407) and Perron root `ρ ≈ 2.48119 < 3` (L413): "the number of length-N bad prefixes grows like O(ρ^N), whereas
  the full ternary space has 3^N prefixes" (L416-L417) — "to be proved as a counting law".

This file proves that law EXACTLY, row by row, on the residual Ω∞ charts `(s,k,m)` of the repository.

Objects (all repository): `Q(s,b) := gstNavigationConstant s b` (L5102), `T := Q(s+k, m)` the child, the affine
product `X m := c s / 3^k + 4^(3^s) * Q(s+k, m)` and the bridge seed `δ := (4 * (c s % 3^k)) / 3^k` of `gstOmega`
(L6870-L6886): the parent digit at index `j` is `gstDigit (X m) j`, the parent carry is the seeded carry
`gstAffineMulCarry 4 δ (X m) j` (L6777).  `GSTBadPair C d := ¬ (d = 2 ∧ (C = 0 ∨ C = 3))` (L4996) is Boss's bad
pair (the Happy Gate is `d = 2` in NULL or GST+); the gate polynomial (L6939) is nonzero exactly at bad pairs.

RESULTS.
  §1 THE RECURRENCE STEP (R6's locality as a finite step on residue classes): a class is bad on `0..r` iff its
     parent class `m % 3^r` is bad on `0..r-1` and its new row `r` is bad; the lift form for `ρ + 3^r * d`.
  §2 THE NAVIGATION SHIFT (the exponent tree and the Navigation tree are one tree): `Q(t, m + 3^r) = Q(t, m) +
     3^r * c (t+r) * 4^(3^t * m)`; hence the three lifts of a class share the carry into the new index and carry
     there the three digits `(e + d) % 3` — the digit odometer.
  §3 BOSS'S BAD-STREAM COUNT as a repository function (the carry recursion of `gstOmegaStep`, the bad pair at every
     vertex) with its first rows kernel-decided; the counting law, the per-class law, Boss's recurrence and the
     spectral bound as `def … : Prop` — verified on the N1 model, NOT CLAIMED.
  §5 KERNEL-DECIDED ROWS for the charts whose numerals allow it (exponents ≤ 256); the bound `N_r ≤ 3^r`.
  §6 WHAT THE LAW CANNOT BUY — statements only (`def … : Prop`, nothing claimed): the graph form of the word rows,
     the per-residue-class law, the cone-thinning statement (false on the N1 model), and the natural-exit
     statement that closes the gap.
Tactics: exact, show, rw, calc, refine, intro, obtain, induction, by_cases, omega, decide on closed numerals with
exponents ≤ 256.  No sorry / admit / axiom / native_decide / set_option.
-/

/-! ## §0 The parent orbit of a chart as a seeded digit stream -/

/-- The affine product of `gstOmega` (L6875): `X m = c s / 3^k + 4^(3^s) * Q(s+k, m)`.  LABEL: NEW (definitional). -/
def op114_n1_X (s k m : Nat) : Nat := c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m

/-- The bridge seed of `gstOmega` (L6874): the carry injected into the parent by the lower prefix `c s % 3^k`. -/
def op114_n1_seed (s k : Nat) : Nat := (4 * (c s % 3^k)) / 3^k

/-- The parent fields of the Ω∞ state are the digit and the seeded carry of the affine product.
LABEL: RESTATEMENT (of seat R6 `op114_r6_parent_digit_eq` / `op114_r6_parent_carry_eq`; `gstOmega` L6882-L6883). -/
theorem op114_n1_parent_fields (s k m j : Nat) :
    (gstOmega s k m j).parentDigit = gstDigit (op114_n1_X s k m) j ∧
      (gstOmega s k m j).parentCarry = gstAffineMulCarry 4 (op114_n1_seed s k) (op114_n1_X s k m) j :=
  ⟨rfl, rfl⟩

/-- An index of the parent orbit is bad (gate polynomial nonzero, `GSTOmegaBadSet` L7013) exactly when its vertex is
Boss's bad pair.  LABEL: NEW (from `gst_omega_gate_polynomial_zero_iff` L6943-L6945 and `GSTBadPair` L4996). -/
theorem op114_n1_badAt_iff (s k m j : Nat) :
    GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0 ↔
      GSTBadPair (gstAffineMulCarry 4 (op114_n1_seed s k) (op114_n1_X s k m) j) (gstDigit (op114_n1_X s k m) j) := by
  constructor
  · intro h hb
    exact h ((gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)).2 hb)
  · intro h h0
    exact h ((gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)).1 h0)

/-! ## §1 The recurrence step: bad on `0..r` = parent class bad on `0..r-1` and the new row bad -/

/-- RECURRENCE STEP.  The orbit of `m` is bad on indices `0..r` iff the orbit of its parent class `m % 3^r` is bad
on `0..r-1` and the new row `r` of `m` is bad.  LABEL: NEW (from R6 `op114_r6_badPrefix_iff`,
`op114_r6_gate_zero_congr`, `op114_r6_residue_mod`). -/
theorem op114_n1_badPrefix_succ_iff (s k m r : Nat) (hs : 1 ≤ s) :
    GSTOmegaBadPrefix s k m (r+1) ↔
      GSTOmegaBadPrefix s k (m % 3^r) r ∧ GSTOmegaGatePolynomial (gstOmega s k m r) ≠ 0 := by
  rw [op114_r6_badPrefix_iff, op114_r6_badPrefix_iff]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, h r (Nat.lt_succ_self r)⟩
    have hjres : m % 3^(j+1) = (m % 3^r) % 3^(j+1) := op114_r6_residue_mod m r (j+1) (by omega)
    exact fun h0 => h j (by omega) ((op114_r6_gate_zero_congr s k m (m % 3^r) j hs hjres).2 h0)
  · rintro ⟨hbelow, hnew⟩ j hj
    by_cases hjr : j = r
    · subst hjr
      exact hnew
    · have hjres : (m % 3^r) % 3^(j+1) = m % 3^(j+1) := (op114_r6_residue_mod m r (j+1) (by omega)).symm
      exact fun h0 => hbelow j (by omega) ((op114_r6_gate_zero_congr s k (m % 3^r) m j hs hjres).2 h0)

/-- LIFT FORM.  A lift `ρ + 3^r * d` of a class `ρ < 3^r` is bad on `0..r` iff `ρ` is bad on `0..r-1` and the new
row of the lift is bad.  LABEL: NEW. -/
theorem op114_n1_badPrefix_lift_iff (s k ρ d r : Nat) (hs : 1 ≤ s) (hρ : ρ < 3^r) :
    GSTOmegaBadPrefix s k (ρ + 3^r * d) (r+1) ↔
      GSTOmegaBadPrefix s k ρ r ∧ GSTOmegaGatePolynomial (gstOmega s k (ρ + 3^r * d) r) ≠ 0 := by
  rw [op114_n1_badPrefix_succ_iff s k _ r hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]

/-- The empty row: every orbit is bad on the empty index set.  LABEL: NEW (definitional, L7161). -/
theorem op114_n1_badPrefix_zero (s k m : Nat) : GSTOmegaBadPrefix s k m 0 :=
  fun j hj => (Nat.not_lt_zero j hj).elim

/-- The bad-prefix rows are nested.  LABEL: RESTATEMENT (of `gst_omega_badPrefixSet_antitone` L7170 on a point). -/
theorem op114_n1_badPrefix_antitone (s k m r₁ r₂ : Nat) (hr : r₁ ≤ r₂) (h : GSTOmegaBadPrefix s k m r₂) :
    GSTOmegaBadPrefix s k m r₁ :=
  fun j hj => h j (Nat.lt_of_lt_of_le hj hr)

/-- Boolean form of "bad on `0..r-1`" through the gate polynomial (decidable in core and on the lane). -/
def op114_n1_badB (s k m r : Nat) : Bool :=
  decide (∀ j, j < r → GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0)

/-- The boolean form is the repository's bad prefix.  LABEL: NEW (from R6 `op114_r6_badPrefix_iff`). -/
theorem op114_n1_badB_iff (s k m r : Nat) : op114_n1_badB s k m r = true ↔ GSTOmegaBadPrefix s k m r := by
  rw [op114_n1_badB, decide_eq_true_iff, op114_r6_badPrefix_iff]

/-- The survivor count of row `r` over the residue classes: the number of `ρ < 3^r` with `3 ∤ ρ` whose parent
orbit is bad on `0..r-1` (R3's `N_r`).  LABEL: NEW. -/
def op114_n1_count (s k r : Nat) : Nat :=
  (List.range (3^r)).countP (fun ρ => decide (ρ % 3 ≠ 0) && op114_n1_badB s k ρ r)

/-- THE BOUND `N_r ≤ 3^r`: there are only `3^r` residue classes at row `r`.  LABEL: NEW. -/
theorem op114_n1_count_le (s k r : Nat) : op114_n1_count s k r ≤ 3^r := by
  have h := List.countP_le_length (p := fun ρ : Nat => decide (ρ % 3 ≠ 0) && op114_n1_badB s k ρ r)
    (l := List.range (3^r))
  rw [List.length_range] at h
  exact h

/-! ## §2 The Navigation shift: the exponent tree and the Navigation tree are one tree -/

/-- NAVIGATION SHIFT.  Moving the child origin up by one ternary level `3^r` adds to the Navigation Constant
`3^r * c (t+r) * 4^(3^t * m)`: a multiple of `3^r` whose cofactor is `1` modulo `3`.  Ingredients: `lte_identity`
L371 at the level `t+r`, `gst_navigation_decomposition` L5220.  LABEL: NEW. -/
theorem op114_n1_nav_shift (t m r : Nat) (ht : 1 ≤ t) :
    gstNavigationConstant t (m + 3^r) = gstNavigationConstant t m + 3^r * c (t + r) * 4^(3^t * m) := by
  have hdecomp := gst_navigation_decomposition t m ht
  have hdecomp' := gst_navigation_decomposition t (m + 3^r) ht
  have hexp : 3^t * (m + 3^r) = 3^t * m + 3^(t+r) := by
    rw [Nat.mul_add, ← Nat.pow_add]
  have h3 : 3^(t+r+1) = 3^(t+1) * 3^r := by
    rw [show t+r+1 = (t+1)+r from by omega, Nat.pow_add]
  have step : ∀ a : Nat, 4^(3^t * m) + 3^(t+r+1) * c (t+r) * a =
      (1 + 3^(t+1) * gstNavigationConstant t m) + 3^(t+r+1) * c (t+r) * a := by
    intro a
    rw [hdecomp]
  have hpow : 4^(3^t * (m + 3^r)) = 1 + 3^(t+1) * (gstNavigationConstant t m + 3^r * c (t+r) * 4^(3^t * m)) := by
    calc 4^(3^t * (m + 3^r)) = 4^(3^t * m) * 4^(3^(t+r)) := by rw [hexp, Nat.pow_add]
      _ = 4^(3^t * m) * (1 + 3^(t+r+1) * c (t+r)) := by rw [lte_identity (t+r) (by omega)]
      _ = 4^(3^t * m) + 3^(t+r+1) * c (t+r) * 4^(3^t * m) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (4^(3^t * m)) (3^(t+r+1) * c (t+r))]
      _ = (1 + 3^(t+1) * gstNavigationConstant t m) + 3^(t+r+1) * c (t+r) * 4^(3^t * m) := step _
      _ = (1 + 3^(t+1) * gstNavigationConstant t m) + (3^(t+1) * 3^r) * c (t+r) * 4^(3^t * m) := by rw [h3]
      _ = 1 + 3^(t+1) * (gstNavigationConstant t m + 3^r * c (t+r) * 4^(3^t * m)) := by
          rw [Nat.mul_add]
          ac_rfl
  rw [hpow] at hdecomp'
  have hpos : 0 < 3^(t+1) := Nat.pow_pos (show 0 < 3 from by decide)
  exact (Nat.mul_left_cancel hpos (Nat.add_left_cancel hdecomp')).symm

/-- Every power of four is `1` modulo `3`.  LABEL: NEW. -/
theorem op114_n1_pow4_mod_three : ∀ n : Nat, 4^n % 3 = 1
  | 0 => rfl
  | n+1 => by
    rw [Nat.pow_succ, Nat.mul_mod, op114_n1_pow4_mod_three n]

/-- A bounded digit scales: `3^P * x ≤ 3^P * 3` for `x ≤ 3`.  LABEL: NEW (arithmetic). -/
theorem op114_n1_pow_mul_le (P x : Nat) (hx : x ≤ 2) : 3^P * x ≤ 3^P * 2 :=
  calc 3^P * x = x * 3^P := Nat.mul_comm _ _
    _ ≤ 2 * 3^P := Nat.mul_le_mul hx (Nat.le_refl _)
    _ = 3^P * 2 := Nat.mul_comm _ _

/-- If `w ≡ 1 (mod 3)` then `3^r * w ≡ 3^r (mod 3^(r+1))`.  LABEL: NEW (arithmetic). -/
theorem op114_n1_unit_shift_mod (r w : Nat) (hw : w % 3 = 1) : (3^r * w) % 3^(r+1) = 3^r := by
  have hd : 3^r * w = 3^r * (w % 3) + 3^(r+1) * (w / 3) := by
    calc 3^r * w = 3^r * (3 * (w / 3) + w % 3) := by rw [Nat.div_add_mod]
      _ = 3^r * (w % 3) + 3^(r+1) * (w / 3) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.add_comm]
  have hlt : 3^r < 3^(r+1) := by
    have h3 : 3^(r+1) = 3^r * 3 := Nat.pow_succ 3 r
    have hp : 0 < 3^r := Nat.pow_pos (show 0 < 3 from by decide)
    omega
  rw [hd, Nat.add_mod, hw, Nat.mul_one, Nat.mul_mod_right, Nat.add_zero]
  exact (Nat.mod_mod (3^r) (3^(r+1))).trans (Nat.mod_eq_of_lt hlt)

/-- One lift step of the affine product, modulo `3^(r+1)`: `X (m + 3^r) ≡ X m + 3^r`.  LABEL: NEW. -/
theorem op114_n1_lift_residue_step (s k m r : Nat) (hs : 1 ≤ s) :
    op114_n1_X s k (m + 3^r) % 3^(r+1) = (op114_n1_X s k m + 3^r) % 3^(r+1) := by
  have hshift := op114_n1_nav_shift (s+k) m r (show 1 ≤ s+k from by omega)
  have hX : op114_n1_X s k (m + 3^r) =
      op114_n1_X s k m + 3^r * (4^(3^s) * c (s+k+r) * 4^(3^(s+k) * m)) := by
    calc op114_n1_X s k (m + 3^r) =
        c s / 3^k + 4^(3^s) * (gstNavigationConstant (s+k) m + 3^r * c (s+k+r) * 4^(3^(s+k) * m)) := by
            rw [op114_n1_X, hshift]
      _ = c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m +
            4^(3^s) * (3^r * c (s+k+r) * 4^(3^(s+k) * m)) := by rw [Nat.mul_add, ← Nat.add_assoc]
      _ = op114_n1_X s k m + 3^r * (4^(3^s) * c (s+k+r) * 4^(3^(s+k) * m)) := by rw [op114_n1_X]; ac_rfl
  have hunit : (4^(3^s) * c (s+k+r) * 4^(3^(s+k) * m)) % 3 = 1 := by
    calc (4^(3^s) * c (s+k+r) * 4^(3^(s+k) * m)) % 3 =
        ((4^(3^s) * c (s+k+r)) % 3 * (4^(3^(s+k) * m) % 3)) % 3 := Nat.mul_mod _ _ _
      _ = ((4^(3^s) % 3 * (c (s+k+r) % 3)) % 3 * (4^(3^(s+k) * m) % 3)) % 3 :=
        by rw [Nat.mul_mod (4^(3^s)) (c (s+k+r)) 3]
      _ = ((1 * 1) % 3 * 1) % 3 := by
          rw [op114_n1_pow4_mod_three, c_mod3 (s+k+r) (by omega), op114_n1_pow4_mod_three]
      _ = 1 := by decide
  have hlt : 3^r < 3^(r+1) := by
    have h3 : 3^(r+1) = 3^r * 3 := Nat.pow_succ 3 r
    have hp : 0 < 3^r := Nat.pow_pos (show 0 < 3 from by decide)
    omega
  calc op114_n1_X s k (m + 3^r) % 3^(r+1) =
        (op114_n1_X s k m + 3^r * (4^(3^s) * c (s+k+r) * 4^(3^(s+k) * m))) % 3^(r+1) := by rw [hX]
    _ = (op114_n1_X s k m % 3^(r+1) + 3^r * (4^(3^s) * c (s+k+r) * 4^(3^(s+k) * m)) % 3^(r+1)) % 3^(r+1) :=
        Nat.add_mod _ _ _
    _ = (op114_n1_X s k m % 3^(r+1) + 3^r) % 3^(r+1) := by rw [op114_n1_unit_shift_mod r _ hunit]
    _ = (op114_n1_X s k m % 3^(r+1) + 3^r % 3^(r+1)) % 3^(r+1) := by rw [Nat.mod_eq_of_lt hlt]
    _ = (op114_n1_X s k m + 3^r) % 3^(r+1) := (Nat.add_mod _ _ _).symm

/-- LIFT RESIDUE LAW.  Every lift `ρ + 3^r * d` of a class is `X ρ + 3^r * d` modulo `3^(r+1)`: the lifts differ
in the new digit only.  LABEL: NEW. -/
theorem op114_n1_lift_residue (s k ρ r : Nat) (hs : 1 ≤ s) : ∀ d : Nat,
    op114_n1_X s k (ρ + 3^r * d) % 3^(r+1) = (op114_n1_X s k ρ + 3^r * d) % 3^(r+1) := by
  intro d
  induction d with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ d ih =>
    have h1 : ρ + 3^r * (d+1) = (ρ + 3^r * d) + 3^r := by rw [Nat.mul_succ, ← Nat.add_assoc]
    calc op114_n1_X s k (ρ + 3^r * (d+1)) % 3^(r+1) = op114_n1_X s k ((ρ + 3^r * d) + 3^r) % 3^(r+1) := by rw [h1]
      _ = (op114_n1_X s k (ρ + 3^r * d) + 3^r) % 3^(r+1) := op114_n1_lift_residue_step s k _ r hs
      _ = ((op114_n1_X s k (ρ + 3^r * d)) % 3^(r+1) + 3^r % 3^(r+1)) % 3^(r+1) := Nat.add_mod _ _ _
      _ = ((op114_n1_X s k ρ + 3^r * d) % 3^(r+1) + 3^r % 3^(r+1)) % 3^(r+1) := by rw [ih]
      _ = (op114_n1_X s k ρ + 3^r * d + 3^r) % 3^(r+1) := by rw [← Nat.add_mod]
      _ = (op114_n1_X s k ρ + 3^r * (d+1)) % 3^(r+1) := by rw [Nat.mul_succ, ← Nat.add_assoc]

/-- The carry into the new index is the same for all lifts of a class (it reads `X mod 3^r`).  LABEL: NEW. -/
theorem op114_n1_lift_carry (s k ρ r d : Nat) (hs : 1 ≤ s) :
    gstAffineMulCarry 4 (op114_n1_seed s k) (op114_n1_X s k (ρ + 3^r * d)) r =
      gstAffineMulCarry 4 (op114_n1_seed s k) (op114_n1_X s k ρ) r := by
  have h := op114_n1_lift_residue s k ρ r hs d
  have hlow : op114_n1_X s k (ρ + 3^r * d) % 3^r = op114_n1_X s k ρ % 3^r := by
    rw [op114_r6_residue_lower _ _ _ h, Nat.add_mul_mod_self_left]
  show (op114_n1_seed s k + 4 * (op114_n1_X s k (ρ + 3^r * d) % 3^r)) / 3^r =
    (op114_n1_seed s k + 4 * (op114_n1_X s k ρ % 3^r)) / 3^r
  rw [hlow]

/-- Splitting a number modulo `3^(P+1)` into its low part and its new digit.  LABEL: NEW (arithmetic). -/
theorem op114_n1_split_mod (n P : Nat) :
    n % 3^(P+1) = n % 3^P + 3^P * (n / 3^P % 3) := by
  have h3 : 3^(P+1) = 3^P * 3 := Nat.pow_succ 3 P
  have hp : 0 < 3^P := Nat.pow_pos (show 0 < 3 from by decide)
  have hlt : n % 3^P + 3^P * (n / 3^P % 3) < 3^(P+1) := by
    have h1 : n % 3^P < 3^P := Nat.mod_lt _ hp
    have h2 : 3^P * (n / 3^P % 3) ≤ 3^P * 2 :=
      op114_n1_pow_mul_le P (n / 3^P % 3) (by
        have := show n / 3^P % 3 < 3 from Nat.mod_lt _ (show 0 < 3 from by decide)
        omega)
    omega
  have hs : 3^P * (n / 3^P) = 3^P * (3 * ((n / 3^P) / 3) + (n / 3^P % 3)) := by rw [Nat.div_add_mod]
  have hd : n = 3^(P+1) * ((n / 3^P) / 3) + (n % 3^P + 3^P * (n / 3^P % 3)) := by
    calc n = 3^P * (n / 3^P) + n % 3^P := (Nat.div_add_mod n (3^P)).symm
      _ = 3^P * (3 * ((n / 3^P) / 3) + (n / 3^P % 3)) + n % 3^P := by rw [hs]
      _ = 3^P * 3 * ((n / 3^P) / 3) + 3^P * (n / 3^P % 3) + n % 3^P := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3^(P+1) * ((n / 3^P) / 3) + (n % 3^P + 3^P * (n / 3^P % 3)) := by rw [← h3]; ac_rfl
  have step : ∀ x : Nat, x = 3^(P+1) * ((n / 3^P) / 3) + (n % 3^P + 3^P * (n / 3^P % 3)) →
      x % 3^(P+1) = n % 3^P + 3^P * (n / 3^P % 3) := by
    intro x hx
    rw [hx, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hlt
  exact step n hd

/-- DIGIT ODOMETER.  The lift `ρ + 3^r * d` (`d < 3`) of a class `ρ < 3^r` carries at the new index `r` the digit
`(e + d) % 3`, where `e` is the new digit of `X ρ`: the three lifts carry all three digits.  LABEL: NEW. -/
theorem op114_n1_lift_digit (s k ρ r d : Nat) (hs : 1 ≤ s) (hρ : ρ < 3^r) (hd : d < 3) :
    gstDigit (op114_n1_X s k (ρ + 3^r * d)) r = (gstDigit (op114_n1_X s k ρ) r + d) % 3 := by
  have hres := op114_n1_lift_residue s k ρ r hs d
  have hsplit : op114_n1_X s k ρ % 3^(r+1) = op114_n1_X s k ρ % 3^r + 3^r * gstDigit (op114_n1_X s k ρ) r :=
    op114_n1_split_mod (op114_n1_X s k ρ) r
  have hu : 3^r * gstDigit (op114_n1_X s k ρ) r + 3^r * d =
      3^(r+1) * ((gstDigit (op114_n1_X s k ρ) r + d) / 3) + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3) := by
    calc 3^r * gstDigit (op114_n1_X s k ρ) r + 3^r * d = 3^r * (gstDigit (op114_n1_X s k ρ) r + d) := (Nat.mul_add _ _ _).symm
      _ = 3^r * (3 * ((gstDigit (op114_n1_X s k ρ) r + d) / 3) + (gstDigit (op114_n1_X s k ρ) r + d) % 3) := by
          rw [Nat.div_add_mod]
      _ = 3^r * 3 * ((gstDigit (op114_n1_X s k ρ) r + d) / 3) + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3) := by
          rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3^(r+1) * ((gstDigit (op114_n1_X s k ρ) r + d) / 3) + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3) := by
          rw [Nat.pow_succ]
  have hlt : op114_n1_X s k ρ % 3^r + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3) < 3^(r+1) := by
    have h3 : 3^(r+1) = 3^r * 3 := Nat.pow_succ 3 r
    have hp : 0 < 3^r := Nat.pow_pos (show 0 < 3 from by decide)
    have h1 : op114_n1_X s k ρ % 3^r < 3^r := Nat.mod_lt _ hp
    have h2 : 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3) ≤ 3^r * 2 :=
      op114_n1_pow_mul_le r ((gstDigit (op114_n1_X s k ρ) r + d) % 3) (by
        have := show (gstDigit (op114_n1_X s k ρ) r + d) % 3 < 3 from Nat.mod_lt _ (show 0 < 3 from by decide)
        omega)
    omega
  have hmod : (op114_n1_X s k ρ + 3^r * d) % 3^(r+1) =
      op114_n1_X s k ρ % 3^r + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3) := by
    calc (op114_n1_X s k ρ + 3^r * d) % 3^(r+1) = (op114_n1_X s k ρ % 3^(r+1) + 3^r * d) % 3^(r+1) :=
        (Nat.mod_add_mod _ _ _).symm
      _ = (op114_n1_X s k ρ % 3^r + (3^r * gstDigit (op114_n1_X s k ρ) r + 3^r * d)) % 3^(r+1) := by
          rw [hsplit, Nat.add_assoc]
      _ = (op114_n1_X s k ρ % 3^r +
            (3^(r+1) * ((gstDigit (op114_n1_X s k ρ) r + d) / 3) + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3))) % 3^(r+1) := by
          rw [hu]
      _ = (op114_n1_X s k ρ % 3^r + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3) +
            3^(r+1) * ((gstDigit (op114_n1_X s k ρ) r + d) / 3)) % 3^(r+1) := by
          rw [← Nat.add_assoc, Nat.add_right_comm]
      _ = (op114_n1_X s k ρ % 3^r + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3)) % 3^(r+1) :=
        Nat.add_mul_mod_self_left _ _ _
      _ = op114_n1_X s k ρ % 3^r + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3) := Nat.mod_eq_of_lt hlt
  calc gstDigit (op114_n1_X s k (ρ + 3^r * d)) r = (op114_n1_X s k (ρ + 3^r * d) % 3^(r+1)) / 3^r % 3 :=
        digit_identity _ _
    _ = ((op114_n1_X s k ρ + 3^r * d) % 3^(r+1)) / 3^r % 3 := by rw [hres]
    _ = (op114_n1_X s k ρ % 3^r + 3^r * ((gstDigit (op114_n1_X s k ρ) r + d) % 3)) / 3^r % 3 := by rw [hmod]
    _ = ((op114_n1_X s k ρ % 3^r + (gstDigit (op114_n1_X s k ρ) r + d) % 3 * 3^r) / 3^r) % 3 := by
        rw [Nat.mul_comm (3^r) ((gstDigit (op114_n1_X s k ρ) r + d) % 3)]
    _ = (op114_n1_X s k ρ % 3^r / 3^r + (gstDigit (op114_n1_X s k ρ) r + d) % 3) % 3 :=
        congrArg (fun x : Nat => x % 3) (Nat.add_mul_div_right _ _ (Nat.pow_pos (show 0 < 3 from by decide)))
    _ = (0 + (gstDigit (op114_n1_X s k ρ) r + d) % 3) % 3 := by
        have hpsi : op114_n1_X s k ρ % 3^r / 3^r = 0 :=
          Nat.div_eq_of_lt (show op114_n1_X s k ρ % 3^r < 3^r from Nat.mod_lt _ (show 0 < 3^r from Nat.pow_pos (show 0 < 3 from by decide)))
        rw [hpsi]
    _ = (gstDigit (op114_n1_X s k ρ) r + d) % 3 := by rw [Nat.zero_add, Nat.mod_mod]

/-! ## §3 The two trees and the counting law -/

/-! ## §4 Boss's recurrence on the graph: the matrix, its characteristic polynomial, the bounds -/

/-- The transpose of Boss's matrix `M` acting on state-resolved counts (rows = carry into the index). -/
def op114_n1_tr (v : Nat → Nat) : Nat → Nat
  | 0 => v 0 + v 1 + v 2
  | 1 => v 0 + v 1 + v 3
  | 2 => v 2 + v 3
  | 3 => v 1 + v 2
  | _ => v 1 + v 2

/-- Iterating the matrix. -/
def op114_n1_iter : Nat → (Nat → Nat) → Nat → Nat
  | 0, v => v
  | n+1, v => op114_n1_tr (op114_n1_iter n v)

/-! ## §3-§4 The graph side of Boss's law and the statements the model verifies (NOT CLAIMED) -/

/-- The bad pair is decidable. -/
instance op114_n1_decidableBadPair (C d : Nat) : Decidable (GSTBadPair C d) := by
  unfold GSTBadPair
  infer_instance

/-- BOSS'S BAD-STREAM COUNT: the number of ternary digit words of length `r` whose GST ×4 trajectory from the carry `C`
— the carry recursion `(C + 4 d) / 3` of `gstOmegaStep` (L6865) at every digit, the bad pair `GSTBadPair` at every
vertex — never meets a Happy Gate.  This is Boss's `B_C` read to depth `r` (modules/0035 L373-L417).  LABEL: NEW
(definition; R3's rows equal it exactly, report §2). -/
def op114_n1_stream : Nat → Nat → Nat
  | 0, _ => 1
  | r+1, C =>
    (List.range 3).foldr (fun d acc => (if GSTBadPair C d then op114_n1_stream r ((C + 4 * d) / 3) else 0) + acc) 0

/-- Boss's first rows from the carry `1` (the index-0 carry of chart `(1,1)`): `1, 3, 7, 18, 44, 110` — the sequence
of R3's Table B for `ρ ≡ 2 (mod 3)`.  LABEL: NEW (kernel-decided). -/
theorem op114_n1_stream_rows_carry1 : (List.map (fun r => op114_n1_stream r 1) [0, 1, 2, 3, 4, 5]) = [1, 3, 7, 18, 44, 110] := by
  decide

/-- Boss's first rows from the carry `0`: `1, 2, 5, 12, 30, 74` (R3's Table B for `ρ ≡ 1 (mod 3)`).
LABEL: NEW (kernel-decided). -/
theorem op114_n1_stream_rows_carry0 : (List.map (fun r => op114_n1_stream r 0) [0, 1, 2, 3, 4, 5]) = [1, 2, 5, 12, 30, 74] := by
  decide

/-- THE COUNTING LAW (verified to row 13 on all nine charts `(s,k) ∈ {1,2,3}²`, report §2): the Ω∞ survivor row of
chart `(s,k)` — the classes `ρ < 3^r` whose parent orbit is bad on `0..r-1` — has exactly as many members as Boss's bad
space has streams of length `r` from the bridge seed (the digit odometer `op114_n1_lift_digit` is the reason).
NOT CLAIMED. -/
def op114_n1_counting_law (s k : Nat) : Prop := ∀ r : Nat,
    (List.range (3^r)).countP (fun ρ => op114_n1_badB s k ρ r) = op114_n1_stream r (op114_n1_seed s k)

/-- BOSS'S RECURRENCE `(λ-1)(λ³-2λ²-2λ+2)` on the bad-stream counts of every carry (verified on the model for every
component to row 17): `N_(r+4) + 4 N_(r+1) = 3 N_(r+3) + 2 N_r`.  NOT CLAIMED. -/
def op114_n1_recurrence_law : Prop := ∀ (r C : Nat),
    op114_n1_stream (r + 4) C + 4 * op114_n1_stream (r + 1) C = 3 * op114_n1_stream (r + 3) C + 2 * op114_n1_stream r C

/-- Boss's `ρ < 3` as a counting bound: `2^r * N_r ≤ 6 * 5^r` (certificate `(10,15,15,12)`; the rows never empty,
`2^r ≤ N_r`).  NOT CLAIMED. -/
def op114_n1_spectral_bound : Prop := ∀ (r C : Nat),
    2^r ≤ op114_n1_stream r C ∧ 2^r * 10 * op114_n1_stream r C ≤ 15 * 5^r

/-! ## §5 Kernel-decided rows, and the statements the law cannot buy -/

/-- Chart `(1,1)`, rows 1-3: the survivor counts over the classes with `3 ∤ ρ` are `2, 5, 12`
(Boss's graph counts `g_r(1)` restricted to the two open classes).  LABEL: NEW (kernel-decided; exponents ≤ 234). -/
theorem op114_n1_count_111_1 : op114_n1_count 1 1 1 = 2 := by decide
theorem op114_n1_count_111_2 : op114_n1_count 1 1 2 = 5 := by decide
theorem op114_n1_count_111_3 : op114_n1_count 1 1 3 = 12 := by decide

/-- Chart `(1,2)`: rows 1-2 give `1, 3` (the class `ρ ≡ 2` exits at index 0: digit two, carry three). -/
theorem op114_n1_count_121_1 : op114_n1_count 1 2 1 = 1 := by decide
theorem op114_n1_count_121_2 : op114_n1_count 1 2 2 = 3 := by decide

/-- Chart `(2,1)`: rows 1-2 give `2, 5`. -/
theorem op114_n1_count_211_1 : op114_n1_count 2 1 1 = 2 := by decide
theorem op114_n1_count_211_2 : op114_n1_count 2 1 2 = 5 := by decide

/-- The row-1 counts of charts `(1,3)`, `(2,2)`, `(3,1)`: `2, 1, 2`. -/
theorem op114_n1_count_131_1 : op114_n1_count 1 3 1 = 2 := by decide
theorem op114_n1_count_221_1 : op114_n1_count 2 2 1 = 1 := by decide
theorem op114_n1_count_311_1 : op114_n1_count 3 1 1 = 2 := by decide

/-- THE PER-RESIDUE-CLASS LAW (R3's Table B, exact to row 13 on the N1 model; the rows with `ρ ≡ ρ₀ mod 3` are the
graph counts from the carry after the index-0 vertex).  NOT CLAIMED here. -/
def op114_n1_class_law (s k : Nat) : Prop := ∀ (r ρ₀ : Nat), ρ₀ < 3 → 0 < ρ₀ →
    (List.range (3^r)).countP (fun ρ => decide (ρ % 3 = ρ₀) && op114_n1_badB s k ρ r) =
      (if GSTBadPair (op114_n1_seed s k) ((c s / 3^k + ρ₀) % 3) then op114_n1_stream 0 (op114_n1_seed s k) else 0)

/-- THE CONE-THINNING STATEMENT (thinning + witness cone): every child-gate cone kills the survivor tree above it at
some row.  If it held it would close the gap; the N1 model shows it is FALSE (every cone still contains survivors
at row 13).  NOT CLAIMED. -/
def op114_n1_cone_thinning (s k : Nat) : Prop := ∀ (j ρ : Nat), ρ < 3^(j+1) → ρ % 3 ≠ 0 →
    ((gstOmega s k ρ j).childDigit = 2 ∧ ((gstOmega s k ρ j).childCarry = 0 ∨ (gstOmega s k ρ j).childCarry = 3)) →
    ∃ r, ∀ ρ', ρ' < 3^r → ρ' % 3^(j+1) = ρ → ¬ GSTOmegaBadPrefix s k ρ' r

/-- NATURAL EXIT: every natural child origin with a child witness leaves the survivor tree at some row.  This is the
statement that would close the gap; by `gst_omega_noInfiniteBadTrace_iff_finite_escape` (L7179) it is the residual
termination law without its boundary condition.  NOT CLAIMED (0 violations on 118,098 charts of the N1 model). -/
def op114_n1_natural_exit : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
    GSTNavigationWitness (gstNavigationConstant (s+k) m) → ∃ r, ¬ GSTOmegaBadPrefix s k m r

/-- The natural-exit statement closes the gap.  LABEL: NEW (from L7179). -/
theorem op114_n1_residual_of_natural_exit (h : op114_n1_natural_exit) : GSTResidualOmegaTermination := by
  intro s k m hs hk hm hm3 _ hw
  obtain ⟨r, hr⟩ := h s k m hs hk hm hm3 hw
  exact (gst_omega_noInfiniteBadTrace_iff_finite_escape s k m).2 ⟨r, fun hp => hr hp⟩

#print axioms op114_n1_parent_fields
#print axioms op114_n1_badAt_iff
#print axioms op114_n1_badPrefix_succ_iff
#print axioms op114_n1_badPrefix_lift_iff
#print axioms op114_n1_badPrefix_zero
#print axioms op114_n1_badPrefix_antitone
#print axioms op114_n1_badB_iff
#print axioms op114_n1_count_le
#print axioms op114_n1_nav_shift
#print axioms op114_n1_pow4_mod_three
#print axioms op114_n1_pow_mul_le
#print axioms op114_n1_unit_shift_mod
#print axioms op114_n1_lift_residue_step
#print axioms op114_n1_lift_residue
#print axioms op114_n1_lift_carry
#print axioms op114_n1_split_mod
#print axioms op114_n1_lift_digit
#print axioms op114_n1_stream_rows_carry1
#print axioms op114_n1_stream_rows_carry0
#print axioms op114_n1_count_111_1
#print axioms op114_n1_count_111_2
#print axioms op114_n1_count_111_3
#print axioms op114_n1_count_121_1
#print axioms op114_n1_count_121_2
#print axioms op114_n1_count_211_1
#print axioms op114_n1_count_211_2
#print axioms op114_n1_count_131_1
#print axioms op114_n1_count_221_1
#print axioms op114_n1_count_311_1
#print axioms op114_n1_residual_of_natural_exit
