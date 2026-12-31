/-
r9b_automaton.lean — SELECTOR ROUND r9b — THE QUIET AUTOMATON IN CORE LEAN: THE DIVISION-BY-4 PASS
TRANSDUCER, ITS ×4 MIRROR, THE DIHEDRAL MONOID OF THE PASS STEPS, THE ACCEPTING LANGUAGE {0, 11}* AND
THE CONSEQUENCES (Operation 114, session 3; port of the repository's GSTQuietAutomaton.lean).

Lean 4.33.0-rc2 core only (imports the lane modules `spine`, `r1a_roof`, `r1b_runs`, `r4b_phi`,
`r4c_transducers`, `r5a_tiling`).  No placeholders, no new axioms, no kernel-bypass tactics, no options;
the kernel evaluates closed numerals only (`division_death_cell`, the eight-element table of the dihedral
monoid, with eight indices and two test points).

The definitions of the monolith are copied verbatim on natural numbers.  The monolith's `digit3 X p`
is the lane's `d p X = X / 3 ^ p % 3`; the digit argument of a transition is called `b` here because `d`
is the lane's digit function.  `Quiet X := ∀ p, d p X ≤ 1` is the lane's `R1B.quiet` (`quiet_iff_Quiet`).

Contents.
  §1  the division automaton: `pass_state_step` (the descent is the automaton), `pass_emit_quotient`
      (the run emits the quotient word), `division_death_cell`.
  §2  the identification with the lane's alternating states: `alt_eq_pass` — for X ≡ 0 (mod 4) the pass
      state at column p is the state `R1B.alt X p` modulo 4 — and `pass_accept_iff_alt`,
      `pass_accept_iff_quiet_quotient` (S5: the pass accepts X iff X / 4 is quiet).
  §3  the mirror automaton: `carry4_succ`, `digit_mul_four_carry`, `mirror_cell`, `interface_identity`,
      `mirror_tile_map`, `mirror_quiet_iff_no_adjacent`.
  §4  the dihedral monoid: `passStep_reflection`, `dihedral_monoid`, `dihedral_monoid_generated`,
      `dihedral_monoid_eight` (a finite verification of eight elements), `pass_state_reversible`.
  §5  the tiling language: `tiles01_iff_tiling`, `tiled01_iff` (the bound), `tiled01_mod_four`,
      `tiling_iff` (identification with `R5A.div_four_tiling_iff`), `even_runs_iff_tiled01`,
      `quiet_pass_language_div4`, `quiet_pass_language`, `quiet_pass_even_runs`,
      `mirror_division_inverse_transducers`.
  §6  the pumping rejection: `quiet_pass_intersection_zero`, `no_three_consecutive_quiet`,
      `quiet_pass_power_iff`, `cycle_rejection_iff_no_adjacent_pair`,
      `quiet_pass_no_eventually_zero_cycle`.
  §7  the density law `quiet_carry_word_density`, the strip `strip_period_closed`, and the bottom-third
      squeeze `quiet_tower_bottom_third`.

Refuted or restricted forms (exact arithmetic with the semantics of ℕ, `../scripts/r9b_check.py`).
  (a) The fourth clause of the monolith's `dihedral_monoid`,
      `deltaMap e (deltaMap d a) = tauMap ((e + 4 - d) % 4) a`, is false in ℕ: the subtraction
      truncates.  Smallest counterexample d = 5, e = 0, a = 0 (`0 + 4 - 5 = 0`, left side 3).  The
      proved form is `tauMap ((e + 4 - d % 4) % 4) a`.
  (b) The monolith's `dihedral_monoid_generated` without the bound `a < 4` is false: the empty word
      leaves the state unchanged, `passRun [] a = a`, which is none of the eight maps at a = 4 (the
      smallest counterexample: w = [], a = 4).  The proved form bounds the state by 4.
  (c) The unconditional `quiet_pass_no_eventually_zero_cycle` of the monolith is equivalent to
      "no two consecutive powers 4 ^ K, 4 ^ (K + 1) with K ≥ 1 are both quiet" (`cycle_rejection_iff_
      no_adjacent_pair`), a statement the lane does not prove (the dead distances of r6b_distances are
      2, 6, 10, 13, 17, 21, not 1).  It is stated here under that hypothesis; the equivalence is proved.
  (d) `pass_emit_quotient` holds without the hypothesis `h4` and `strip_period_closed` without `hr`; the
      hypotheses are kept for the verbatim statement.  The bound `r < 3 ^ p` of `strip_period_closed`
      is necessary (r = 28, p = 2: 199 ≠ 196).
-/

import spine
import r1a_roof
import r1b_runs
import r4b_phi
import r4c_transducers
import r5a_tiling

namespace R9B

/-! ### 0. The definitions of the monolith -/

/-- Quiet word: every ternary digit of X is 0 or 1 (`digit3 X p ≤ 1` in the monolith). -/
def Quiet (X : Nat) : Prop := ∀ p : Nat, d p X ≤ 1

/-- Division-pass state at column p: the descent ⌊X / 3 ^ p⌋ mod 4, a carry residue in Z / 4. -/
def passState (X p : Nat) : Nat := (X / 3 ^ p) % 4

/-- The explicit transition: reading the digit b roof-down from state a, the next state is (3a + b) mod 4. -/
def passStep (a b : Nat) : Nat := (3 * a + b) % 4

/-- The division cell's emission: ⌊(3a + b) / 4⌋. -/
def passEmit (a b : Nat) : Nat := (3 * a + b) / 4

/-- Bridge-B acceptance: every division state is live (at most 1). -/
def passAccepted (X : Nat) : Prop := ∀ p : Nat, passState X p ≤ 1

/-- No adjacent ternary ones. -/
def NoAdjOnes (X : Nat) : Prop := ∀ p : Nat, ¬ (d p X = 1 ∧ d (p + 1) X = 1)

/-- Length of the run of ones ending at position j (counting down). -/
def onesRunDown (X : Nat) : Nat → Nat
  | 0 => if d 0 X = 1 then 1 else 0
  | j + 1 => if d (j + 1) X = 1 then onesRunDown X j + 1 else 0

/-- Even 1-runs: every maximal run of ternary ones has even length. -/
def EvenRuns (X : Nat) : Prop := ∀ j : Nat, d j X = 1 ∧ d (j + 1) X ≠ 1 → 2 ∣ onesRunDown X j

/-- Roof-down {0, 11} tiling of the top B digit positions: each tile is 0 (one position) or 11 (two
positions, read roof-down). -/
def Tiles01 (X : Nat) : Nat → Prop
  | 0 => True
  | 1 => d 0 X = 0
  | p + 2 => (d (p + 1) X = 0 ∧ Tiles01 X (p + 1)) ∨ (d (p + 1) X = 1 ∧ d p X = 1 ∧ Tiles01 X p)

/-- Free-monoid membership {0, 11}*: the whole digit word (to a roof) tiles roof-down by 0 and 11.  The
bound X < 3 ^ B is load-bearing: without it a truncated word would tile spuriously. -/
def Tiled01 (X : Nat) : Prop := ∃ B : Nat, X < 3 ^ B ∧ Tiles01 X B

/-- The ×4-carry residue at column p: ⌊4 · (R mod 3 ^ p) / 3 ^ p⌋ (the monolith's `carry4`). -/
def carry4 (R p : Nat) : Nat := (4 * (R % 3 ^ p)) / 3 ^ p

/-- Mirror state at column p: the ×4-carry residue (reading LSB-up). -/
def mirrorState (X p : Nat) : Nat := carry4 X p

/-- Mirror transition (LSB-up): (c + 4b) / 3. -/
def mirrorStep (c b : Nat) : Nat := (c + 4 * b) / 3

/-- Mirror emission: (c + 4b) % 3. -/
def mirrorEmit (c b : Nat) : Nat := (c + 4 * b) % 3

/-- Digit action on carry residues: δ_b : a ↦ (b − a) mod 4, a reflection of the residue square. -/
def deltaMap (b : Nat) : Nat → Nat := fun a => (b + 4 - a % 4) % 4

/-- Rotation of the residue square: τ_k : a ↦ (a + k) mod 4. -/
def tauMap (k : Nat) : Nat → Nat := fun a => (a + k) % 4

/-- A digit word's full run on the automaton: head digit read first (roof-down). -/
def passRun : List Nat → Nat → Nat
  | [], a => a
  | b :: w, a => passRun w (passStep a b)

/-- The horizontal strip quotient: ⌊4 ^ j · r / M⌋ (the monolith's `stripQuotient`). -/
def stripQuotient (r M j : Nat) : Nat := (4 ^ j * r) / M

/-- The horizontal strip carry: ⌊4 · ((4 ^ j · r) mod M) / M⌋ (the monolith's `stripCarry`). -/
def stripCarry (r M j : Nat) : Nat := (4 * ((4 ^ j * r) % M)) / M

/-! ### 0 bis. Bridges between the two vocabularies -/

/-- The monolith's `Quiet X` is the lane's `R1B.quiet X`: every digit is at most 1 exactly when no digit
is 2 (every digit is below 3). -/
theorem quiet_iff_Quiet (X : Nat) : R1B.quiet X ↔ Quiet X := by
  constructor
  · intro h p
    have hne := h p
    have hlt := R1B.digit_lt p X
    omega
  · intro h p
    have hle := h p
    omega

/-- Column 0 of the pass is the residue modulo 4. -/
theorem passState_zero (X : Nat) : passState X 0 = X % 4 := by
  unfold passState
  rw [Nat.pow_zero, Nat.div_one]

/-- Shifting down by one column: the state of X / 3 at column q is the state of X at column q + 1. -/
theorem passState_div_three (X q : Nat) : passState X (q + 1) = passState (X / 3) q := by
  unfold passState
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 3 (3 ^ q), ← Nat.pow_succ]

/-- Dividing a quiet word by 3 keeps it quiet (the digits of X / 3 are the digits of X from column 1). -/
theorem quiet_div_three (X : Nat) (hQ : Quiet X) : Quiet (X / 3) := by
  intro q
  rw [R4B.digit_shift_down]
  exact hQ (q + 1)

/-- The states at columns at least 1 are those of X / 3; so for X ≡ 1 (mod 4) the pass accepts X exactly
when it accepts X / 3. -/
theorem passAccepted_div_three (X : Nat) (h4 : X % 4 = 1) : passAccepted X ↔ passAccepted (X / 3) := by
  constructor
  · intro h q
    rw [← passState_div_three X q]
    exact h (q + 1)
  · intro h p
    cases p with
    | zero =>
      rw [passState_zero]
      omega
    | succ q =>
      rw [passState_div_three]
      exact h q

/-! ### 1. The division automaton -/

/-- One step down of a division: X / 3 ^ p = 3 · (X / 3 ^ (p + 1)) + digit p of X. -/
theorem div_pow_succ (X p : Nat) : X / 3 ^ p = 3 * (X / 3 ^ (p + 1)) + d p X := by
  have h := Nat.div_add_mod (X / 3 ^ p) 3
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h
  exact h.symm

/-- S1 — THE DESCENT IS THE AUTOMATON.  The pass state at column p is the step of the pass state at
column p + 1 reading the digit p of X. -/
theorem pass_state_step (X p : Nat) :
    passState X p = passStep (passState X (p + 1)) (d p X) := by
  unfold passState passStep
  rw [div_pow_succ]
  omega

/-- The emission identity on the residues: for a state residue r < 4, a digit b < 3 and any q ≡ r
(mod 4), the emission ⌊(3 · r + b) / 4⌋ equals ⌊(3 · q + b) / 4⌋ modulo 3. -/
theorem emit_residue (q r b : Nat) (hr : r < 4) (hb : b < 3) (hqr : q % 4 = r) :
    (3 * r + b) / 4 = (3 * q + b) / 4 % 3 := by
  have hdm : 4 * (q / 4) + q % 4 = q := Nat.div_add_mod q 4
  have hsplit : 3 * q + b = (3 * r + b) + 4 * (3 * (q / 4)) := by
    calc 3 * q + b = 3 * (4 * (q / 4) + q % 4) + b := by rw [hdm]
      _ = (3 * r + b) + 4 * (3 * (q / 4)) := by rw [← hqr]; nring
  have hlt : (3 * r + b) / 4 < 3 := by
    apply Nat.div_lt_of_lt_mul
    omega
  calc (3 * r + b) / 4 = ((3 * r + b) / 4) % 3 := (Nat.mod_eq_of_lt hlt).symm
    _ = ((3 * r + b) / 4 + 3 * (q / 4)) % 3 := (Nat.add_mul_mod_self_left ((3 * r + b) / 4) 3 (q / 4)).symm
    _ = ((3 * r + b) + 4 * (3 * (q / 4))) / 4 % 3 :=
        congrArg (fun t : Nat => t % 3) (Nat.add_mul_div_left (3 * r + b) (3 * (q / 4)) (by decide : 0 < 4)).symm
    _ = (3 * q + b) / 4 % 3 := by rw [hsplit]

/-- S2 — THE RUN EMITS THE QUOTIENT WORD.  For X divisible by 4 (the hypothesis is not needed), the
emission of the cell reading digit p from the state at column p + 1 is the digit p of X / 4. -/
theorem pass_emit_quotient (X p : Nat) (_h4 : X % 4 = 0) :
    passEmit (passState X (p + 1)) (d p X) = d p (X / 4) := by
  have hl : passEmit (passState X (p + 1)) (d p X) = (3 * ((X / 3 ^ (p + 1)) % 4) + d p X) / 4 := rfl
  have hr : d p (X / 4) = (X / 4) / 3 ^ p % 3 := rfl
  have hdiv : (X / 4) / 3 ^ p = (X / 3 ^ p) / 4 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 4 (3 ^ p)]
  rw [hl, hr, hdiv, div_pow_succ X p]
  exact emit_residue (X / 3 ^ (p + 1)) ((X / 3 ^ (p + 1)) % 4) (d p X)
    (Nat.mod_lt _ (by decide)) (R1B.digit_lt p X) rfl

/-- The death receipt (finite table, decided by the kernel): the only exit from the live set {0, 1} on a
quiet digit is 1 --0--> 3, and from state 3 every quiet input emits 2. -/
theorem division_death_cell :
    passStep 0 0 = 0 ∧ passStep 0 1 = 1 ∧ passStep 1 0 = 3 ∧
      passStep 1 1 = 0 ∧ passEmit 3 0 = 2 ∧ passEmit 3 1 = 2 := by
  decide

/-! ### 2. The identification with the alternating states of the lane -/

/-- One step down of the identification: if ⌊X / 3 ^ p⌋ = s + alt X p + 4u in ℤ, then
⌊X / 3 ^ (p + 1)⌋ = -s + alt X (p + 1) + 4u' for some u'. -/
theorem pass_alt_step (X p : Nat) (s u : Int)
    (h : ((X / 3 ^ p : Nat) : Int) = s + R1B.alt X p + 4 * u) :
    ∃ u' : Int, ((X / 3 ^ (p + 1) : Nat) : Int) = -s + R1B.alt X (p + 1) + 4 * u' := by
  have hA0 : ((X / 3 ^ p : Nat) : Int) = ((3 * (X / 3 ^ (p + 1)) + d p X : Nat) : Int) := by
    rw [← div_pow_succ X p]
  have hA : ((X / 3 ^ p : Nat) : Int) = 3 * ((X / 3 ^ (p + 1) : Nat) : Int) + (d p X : Int) := by
    rw [hA0]
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]
  have hrec : R1B.alt X (p + 1) + R1B.alt X p = (d p X : Int) := R1B.alt_rec X p
  refine ⟨((X / 3 ^ (p + 1) : Nat) : Int) - u, ?_⟩
  omega

/-- The identification at even and odd columns: ⌊X / 3 ^ p⌋ = ±X + alt X p (mod 4), with the sign + at even
columns and − at odd columns. -/
theorem pass_alt_even_odd (X : Nat) : ∀ k : Nat,
    (∃ u : Int, ((X / 3 ^ (2 * k) : Nat) : Int) = (X : Int) + R1B.alt X (2 * k) + 4 * u) ∧
      (∃ u : Int, ((X / 3 ^ (2 * k + 1) : Nat) : Int) = -(X : Int) + R1B.alt X (2 * k + 1) + 4 * u) := by
  intro k
  induction k with
  | zero =>
    have hb : ((X / 3 ^ 0 : Nat) : Int) = (X : Int) + R1B.alt X 0 + 4 * 0 := by
      have h0 : R1B.alt X 0 = 0 := rfl
      have hp : (3 : Nat) ^ 0 = 1 := rfl
      rw [h0, hp, Nat.div_one]
      omega
    constructor
    · exact ⟨0, hb⟩
    · obtain ⟨u, h⟩ := pass_alt_step X 0 ((X : Int)) 0 hb
      exact ⟨u, h⟩
  | succ k ih =>
    obtain ⟨u1, h1⟩ := ih.1
    obtain ⟨u2, h2⟩ := ih.2
    obtain ⟨u3, h3⟩ := pass_alt_step X (2 * k + 1) (-(X : Int)) u2 h2
    have hidx : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have h3' : ((X / 3 ^ (2 * (k + 1)) : Nat) : Int) = (X : Int) + R1B.alt X (2 * (k + 1)) + 4 * u3 := by
      rw [hidx]
      omega
    obtain ⟨u4, h4⟩ := pass_alt_step X (2 * (k + 1)) ((X : Int)) u3 h3'
    exact ⟨⟨u3, h3'⟩, u4, h4⟩

/-- For X ≡ 0 (mod 4) the descent at column p is the alternating state at p up to a multiple of 4. -/
theorem passState_alt (X p : Nat) (h4 : X % 4 = 0) :
    ∃ w : Int, ((X / 3 ^ p : Nat) : Int) = R1B.alt X p + 4 * w := by
  have hX : X = 4 * (X / 4) := by
    have := Nat.mod_add_div X 4
    omega
  have hXi : (X : Int) = 4 * ((X / 4 : Nat) : Int) := by
    have hc : (X : Int) = ((4 * (X / 4) : Nat) : Int) := by rw [← hX]
    rw [hc]
    simp only [Int.natCast_mul, Int.cast_ofNat_Int]
  have hdm : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
  by_cases hp : p % 2 = 0
  · obtain ⟨u, h⟩ := (pass_alt_even_odd X (p / 2)).1
    have hidx : 2 * (p / 2) = p := by omega
    rw [hidx, hXi] at h
    exact ⟨((X / 4 : Nat) : Int) + u, by omega⟩
  · obtain ⟨u, h⟩ := (pass_alt_even_odd X (p / 2)).2
    have hidx : 2 * (p / 2) + 1 = p := by omega
    rw [hidx, hXi] at h
    exact ⟨u - ((X / 4 : Nat) : Int), by omega⟩

/-- THE IDENTIFICATION.  For X ≡ 0 (mod 4) the pass state at column p is the alternating state
`R1B.alt X p` of the lane modulo 4 (so the pass state is 0 or 1 exactly when the alternating state
is 0 or 1, as long as all earlier states are live). -/
theorem alt_eq_pass (X p : Nat) (h4 : X % 4 = 0) :
    ((passState X p : Nat) : Int) = (R1B.alt X p) % 4 := by
  obtain ⟨w, h⟩ := passState_alt X p h4
  have hem : ((passState X p : Nat) : Int) = ((X / 3 ^ p : Nat) : Int) % 4 :=
    Int.natCast_emod (X / 3 ^ p) 4
  omega

/-- A live alternating state gives a live pass state (X ≡ 0 mod 4). -/
theorem alt_live_of_pass (X p : Nat) (h4 : X % 4 = 0) (h : R1B.alt X p = 0 ∨ R1B.alt X p = 1) :
    passState X p ≤ 1 := by
  have heq := alt_eq_pass X p h4
  omega

/-- S5 IN TERMS OF THE LANE.  For X ≡ 0 (mod 4): the pass accepts X exactly when every alternating
state of X is 0 or 1. -/
theorem pass_accept_iff_alt (X : Nat) (h4 : X % 4 = 0) :
    passAccepted X ↔ ∀ k : Nat, R1B.alt X k = 0 ∨ R1B.alt X k = 1 := by
  constructor
  · intro h k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      have hk := alt_eq_pass X k h4
      have hk1 := alt_eq_pass X (k + 1) h4
      have hrec := R1B.alt_rec X k
      have hlt := R1B.digit_lt k X
      have hle := h k
      have hle1 := h (k + 1)
      omega
  · intro h p
    exact alt_live_of_pass X p h4 (h p)

/-- S5 — BRIDGE B AS AUTOMATON ACCEPTANCE.  For quiet X divisible by 4: the pass accepts X exactly when
the quotient word X / 4 is quiet (the lane's division law `R1B.div_four_iff` read through
`alt_eq_pass`). -/
theorem pass_accept_iff_quiet_quotient (X : Nat) (_hQ : Quiet X) (h4 : X % 4 = 0) :
    passAccepted X ↔ Quiet (X / 4) :=
  (pass_accept_iff_alt X h4).trans ((R1B.div_four_iff X (X / 4) (by omega)).symm.trans (quiet_iff_Quiet (X / 4)))

/-! ### 3. The ×4 mirror automaton -/

/-- The carry residues are below 4. -/
theorem carry4_lt (X p : Nat) : carry4 X p < 4 := by
  unfold carry4
  have hr : X % 3 ^ p < 3 ^ p := Nat.mod_lt _ (three_pow_pos p)
  apply Nat.div_lt_of_lt_mul
  have h := Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 4)
  omega

/-- The mirror transition: the carry at column p + 1 is the step of the carry at column p reading digit p. -/
theorem carry4_succ (X p : Nat) : carry4 X (p + 1) = mirrorStep (carry4 X p) (d p X) := by
  have hs : X % 3 ^ (p + 1) = 3 ^ p * d p X + X % 3 ^ p := R1B.mod_split X p
  have hp : 3 ^ (p + 1) = 3 ^ p * 3 := Nat.pow_succ 3 p
  unfold carry4 mirrorStep
  rw [hs, hp]
  have hshape : 4 * (3 ^ p * d p X + X % 3 ^ p) = 4 * (X % 3 ^ p) + 3 ^ p * (4 * d p X) := by nring
  rw [hshape, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (three_pow_pos p)]

/-- The mirror emission: the digit p of 4 · X is (carry p + 4 · digit p) mod 3. -/
theorem digit_mul_four_carry (X p : Nat) : d p (4 * X) = mirrorEmit (carry4 X p) (d p X) := by
  have hdm : 3 ^ p * (X / 3 ^ p) + X % 3 ^ p = X := Nat.div_add_mod X (3 ^ p)
  have h4 : 4 * X = 4 * (X % 3 ^ p) + 3 ^ p * (4 * (X / 3 ^ p)) := by
    calc 4 * X = 4 * (3 ^ p * (X / 3 ^ p) + X % 3 ^ p) := by rw [hdm]
      _ = 4 * (X % 3 ^ p) + 3 ^ p * (4 * (X / 3 ^ p)) := by nring
  have hd : d p (4 * X) = (4 * X) / 3 ^ p % 3 := rfl
  have he : mirrorEmit (carry4 X p) (d p X) = (4 * (X % 3 ^ p) / 3 ^ p + 4 * (X / 3 ^ p % 3)) % 3 := rfl
  rw [hd, he, h4, Nat.add_mul_div_left _ _ (three_pow_pos p)]
  omega

/-- THE MIRROR CELL LAWS: the mirror automaton computes the digits of 4 · X from the digits of X and the
carry states alone. -/
theorem mirror_cell (X p : Nat) :
    d p (4 * X) = mirrorEmit (mirrorState X p) (d p X) ∧
      mirrorState X (p + 1) = mirrorStep (mirrorState X p) (d p X) :=
  ⟨digit_mul_four_carry X p, carry4_succ X p⟩

/-- S6 — THE INTERFACE IDENTITY.  The pass state of 4 · X at column p is the ×4-carry of X at column p:
⌊4X / 3 ^ p⌋ = 4 · ⌊X / 3 ^ p⌋ + carry, so the two residues modulo 4 coincide. -/
theorem interface_identity (X p : Nat) : passState (4 * X) p = carry4 X p := by
  have hdm : 3 ^ p * (X / 3 ^ p) + X % 3 ^ p = X := Nat.div_add_mod X (3 ^ p)
  have h4 : 4 * X = 4 * (X % 3 ^ p) + 3 ^ p * (4 * (X / 3 ^ p)) := by
    calc 4 * X = 4 * (3 ^ p * (X / 3 ^ p) + X % 3 ^ p) := by rw [hdm]
      _ = 4 * (X % 3 ^ p) + 3 ^ p * (4 * (X / 3 ^ p)) := by nring
  have hdiv : (4 * X) / 3 ^ p = 4 * (X % 3 ^ p) / 3 ^ p + 4 * (X / 3 ^ p) := by
    rw [h4, Nat.add_mul_div_left _ _ (three_pow_pos p)]
  calc passState (4 * X) p = ((4 * X) / 3 ^ p) % 4 := rfl
    _ = (4 * (X % 3 ^ p) / 3 ^ p + 4 * (X / 3 ^ p)) % 4 := congrArg (fun t : Nat => t % 4) hdiv
    _ = (4 * (X % 3 ^ p) / 3 ^ p) % 4 := Nat.add_mul_mod_self_left _ _ _
    _ = 4 * (X % 3 ^ p) / 3 ^ p := Nat.mod_eq_of_lt (carry4_lt X p)
    _ = carry4 X p := rfl

/-- Column 0 of 4 · X carries the digit of X (the lane's law). -/
theorem tile_zero (X : Nat) : d 0 (4 * X) = d 0 X := R1B.digit_mul_four_zero X

/-- The tile map at column p + 1: the digit of 4 · X is the sum of the digits p + 1 and p of X (the lane's
multiplication law, for quiet X). -/
theorem tile_succ (X : Nat) (hQ : Quiet X) (p : Nat) : d (p + 1) (4 * X) = d (p + 1) X + d p X :=
  R1B.digit_mul_four X ((quiet_iff_Quiet X).mpr hQ) p

/-- THE TILE MAP (W1').  On a quiet word the mirror writes each digit of 4 · X as the digit of X in the
same column plus the digit one column below (0 below column 0). -/
theorem mirror_tile_map (X : Nat) (hQ : Quiet X) (p : Nat) :
    d p (4 * X) = d p X + (if p = 0 then 0 else d (p - 1) X) := by
  cases p with
  | zero =>
    rw [tile_zero]
    split
    · rw [Nat.add_zero]
    · omega
  | succ p =>
    rw [tile_succ X hQ p]
    split
    · omega
    · rw [Nat.add_sub_cancel]

/-- S7 — THE MIRROR'S QUIET-ACCEPTANCE IS THE NO-ADJACENT-1s LANGUAGE.  On quiet input, 4 · X is quiet
exactly when X has no two adjacent digits 1. -/
theorem mirror_quiet_iff_no_adjacent (X : Nat) (hQ : Quiet X) : Quiet (4 * X) ↔ NoAdjOnes X := by
  constructor
  · intro h p hp
    have h2 := h (p + 1)
    rw [tile_succ X hQ p, hp.1, hp.2] at h2
    omega
  · intro h p
    cases p with
    | zero =>
      rw [tile_zero]
      exact hQ 0
    | succ p =>
      rw [tile_succ X hQ p]
      have hn := h p
      have hl1 : d (p + 1) X ≤ 1 := hQ (p + 1)
      have hl0 : d p X ≤ 1 := hQ p
      by_cases h1 : d p X = 1
      · have h2 : d (p + 1) X ≠ 1 := fun hc => hn ⟨h1, hc⟩
        omega
      · omega

/-! ### 4. The transition monoid is dihedral -/

/-- Every digit is a reflection: passStep a b = δ_b a (3 ≡ −1 mod 4). -/
theorem passStep_reflection (a b : Nat) : passStep a b = deltaMap b a := by
  unfold passStep deltaMap
  omega

/-- THE DIHEDRAL MONOID D₄.  Each digit is the reflection δ_b; two reflections compose to the translation
τ_{e − b} (the fourth clause in the form that avoids the truncation of subtraction in ℕ); every
reflection is an involution; the rotation τ_1 is a 4-cycle. -/
theorem dihedral_monoid (b e a : Nat) :
    passStep a b = deltaMap b a ∧
      passStep (passStep a 0) 1 = tauMap 1 a ∧
      deltaMap b (deltaMap b a) = a % 4 ∧
      deltaMap e (deltaMap b a) = tauMap ((e + 4 - b % 4) % 4) a ∧
      tauMap 1 (tauMap 1 (tauMap 1 (tauMap 1 a))) = a % 4 := by
  unfold passStep deltaMap tauMap
  omega

theorem deltaMap_lt (b a : Nat) : deltaMap b a < 4 := Nat.mod_lt _ (by decide)
theorem passStep_lt (a b : Nat) : passStep a b < 4 := Nat.mod_lt _ (by decide)

/-- Reading the head digit first. -/
theorem passRun_cons (w : List Nat) (b a : Nat) : passRun (b :: w) a = passRun w (passStep a b) := rfl

/-- Reading a last digit b after the word w. -/
theorem passRun_snoc : ∀ (w : List Nat) (b a : Nat), passRun (w ++ [b]) a = passStep (passRun w a) b := by
  intro w
  induction w with
  | nil => intro b a; rfl
  | cons c w ih =>
    intro b a
    show passRun (w ++ [b]) (passStep a c) = passStep (passRun (c :: w) a) b
    rw [ih]
    rfl

/-- CLOSURE — the generated monoid consists of the eight maps: on the states 0, 1, 2, 3 every digit word's
run is one of the translations τ_0, …, τ_3 or one of the reflections δ_0, …, δ_3. -/
theorem dihedral_monoid_generated (w : List Nat) :
    (∃ k : Nat, k < 4 ∧ ∀ a : Nat, a < 4 → passRun w a = tauMap k a) ∨
      (∃ e : Nat, e < 4 ∧ ∀ a : Nat, a < 4 → passRun w a = deltaMap e a) := by
  induction w with
  | nil => exact Or.inl ⟨0, by decide, fun a ha => show a = (a + 0) % 4 by omega⟩
  | cons b w ih =>
    rcases ih with ⟨k, hk, h⟩ | ⟨e, he, h⟩
    · right
      refine ⟨(b + k) % 4, Nat.mod_lt _ (by decide), fun a ha => ?_⟩
      have h1 : passRun (b :: w) a = passRun w (deltaMap b a) := by
        rw [passRun_cons, passStep_reflection]
      have h2 : deltaMap b a < 4 := deltaMap_lt b a
      rw [h1, h (deltaMap b a) h2]
      unfold tauMap deltaMap
      omega
    · left
      refine ⟨(e + 4 - b % 4) % 4, Nat.mod_lt _ (by decide), fun a ha => ?_⟩
      have h1 : passRun (b :: w) a = passRun w (deltaMap b a) := by
        rw [passRun_cons, passStep_reflection]
      have h2 : deltaMap b a < 4 := deltaMap_lt b a
      rw [h1, h (deltaMap b a) h2]
      exact (dihedral_monoid b e a).2.2.2.1

/-- The eight maps of the dihedral group, indexed 0 … 7: the translations τ_0, …, τ_3 and the
reflections δ_0, …, δ_3. -/
def d4map (i a : Nat) : Nat := if i < 4 then tauMap i a else deltaMap (i - 4) a

theorem d4map_lt_four (i a : Nat) (h : i < 4) : d4map i a = tauMap i a := if_pos h
theorem d4map_ge_four (i a : Nat) (h : ¬ i < 4) : d4map i a = deltaMap (i - 4) a := if_neg h

/-- FINITE VERIFICATION OF THE EIGHT ELEMENTS (decided by the kernel: eight indices, two test points):
two of the eight maps that agree at the points 0 and 1 have the same index. -/
theorem dihedral_eight_table : ∀ i : Nat, i < 8 → ∀ j : Nat, j < 8 →
    d4map i 0 = d4map j 0 → d4map i 1 = d4map j 1 → i = j := by
  decide

/-- EXACTLY EIGHT: the translations are pairwise distinct as maps (τ_k = τ_k' iff k ≡ k' mod 4), the
reflections are pairwise distinct (δ_b = δ_b' iff b ≡ b' mod 4), and no translation is a reflection. -/
theorem dihedral_monoid_eight :
    (∀ k k' : Nat, tauMap k = tauMap k' ↔ k % 4 = k' % 4) ∧
      (∀ b b' : Nat, deltaMap b = deltaMap b' ↔ b % 4 = b' % 4) ∧
      (∀ k b : Nat, tauMap k ≠ deltaMap b) := by
  have htau : ∀ k a : Nat, tauMap k a = tauMap (k % 4) a := by
    intro k a
    unfold tauMap
    omega
  have hdel : ∀ b a : Nat, deltaMap b a = deltaMap (b % 4) a := by
    intro b a
    unfold deltaMap
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro k k'
    constructor
    · intro h
      have h0 := congrFun h 0
      rw [htau k 0, htau k' 0] at h0
      unfold tauMap at h0
      omega
    · intro h
      apply funext
      intro a
      rw [htau k a, htau k' a, h]
  · intro b b'
    constructor
    · intro h
      have h0 := congrFun h 0
      unfold deltaMap at h0
      simp only [Nat.zero_mod, Nat.sub_zero] at h0
      omega
    · intro h
      apply funext
      intro a
      rw [hdel b a, hdel b' a, h]
  · intro k b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have hi : k % 4 < 8 := by omega
    have hj : 4 + b % 4 < 8 := by omega
    have hik : k % 4 < 4 := Nat.mod_lt _ (by decide)
    have hpi : ¬ (4 + b % 4 < 4) := by omega
    have hsub : 4 + b % 4 - 4 = b % 4 := by omega
    have hti : d4map (k % 4) 0 = d4map (4 + b % 4) 0 := by
      rw [d4map_lt_four (k % 4) 0 hik, d4map_ge_four (4 + b % 4) 0 hpi, hsub]
      unfold tauMap deltaMap at h0 ⊢
      omega
    have hti1 : d4map (k % 4) 1 = d4map (4 + b % 4) 1 := by
      rw [d4map_lt_four (k % 4) 1 hik, d4map_ge_four (4 + b % 4) 1 hpi, hsub]
      unfold tauMap deltaMap at h1 ⊢
      omega
    have hij := dihedral_eight_table (k % 4) hi (4 + b % 4) hj hti hti1
    omega

/-- STATE-REVERSIBLE: every digit word's run is inverted by the reversed word (each reflection is an
involution) on the states 0, 1, 2, 3. -/
theorem pass_state_reversible (w : List Nat) :
    ∃ w' : List Nat, ∀ a : Nat, a < 4 → passRun w' (passRun w a) = a := by
  induction w with
  | nil => exact ⟨[], fun a _ => rfl⟩
  | cons b w ih =>
    obtain ⟨w', hw'⟩ := ih
    refine ⟨w' ++ [b], fun a ha => ?_⟩
    have h1 : passRun (b :: w) a = passRun w (passStep a b) := rfl
    have hs : passStep a b < 4 := passStep_lt a b
    have h2 := hw' (passStep a b) hs
    have h3 : passRun (w' ++ [b]) (passRun (b :: w) a) = passStep (passRun w' (passRun (b :: w) a)) b :=
      passRun_snoc w' b _
    rw [h3, h1, h2, passStep_reflection, passStep_reflection]
    have hinv := (dihedral_monoid b b a).2.2.1
    omega

/-! ### 5. The accepting language {0, 11}* -/

/-- The defining equations of `Tiles01` as equivalences. -/
theorem tiles01_zero (X : Nat) : Tiles01 X 0 ↔ True := ⟨fun _ => trivial, fun _ => trivial⟩
theorem tiles01_one (X : Nat) : Tiles01 X 1 ↔ d 0 X = 0 := ⟨fun h => h, fun h => h⟩
theorem tiles01_succ_two (X p : Nat) : Tiles01 X (p + 1 + 1) ↔
    (d (p + 1) X = 0 ∧ Tiles01 X (p + 1)) ∨ (d (p + 1) X = 1 ∧ d p X = 1 ∧ Tiles01 X p) :=
  ⟨fun h => h, fun h => h⟩

/-- Padding: a window of length k + 1 whose top digit is 0 tiles exactly when the window of length k tiles. -/
theorem tiles01_pad (X k : Nat) (h : d k X = 0) : Tiles01 X (k + 1) ↔ Tiles01 X k := by
  cases k with
  | zero => exact ⟨fun _ => trivial, fun _ => h⟩
  | succ k =>
    rw [tiles01_succ_two]
    constructor
    · intro ht
      rcases ht with ⟨_, ht'⟩ | ⟨hd, _, _⟩
      · exact ht'
      · rw [h] at hd
        omega
    · intro ht
      exact Or.inl ⟨h, ht⟩

/-- A tiling of a window inside a roof extends upwards to the roof. -/
theorem tiles01_up (X B : Nat) (hX : X < 3 ^ B) : ∀ k : Nat, B ≤ k → Tiles01 X B → Tiles01 X k := by
  intro k
  induction k with
  | zero =>
    intro hB h
    have hB0 : B = 0 := by omega
    exact hB0 ▸ h
  | succ k ih =>
    intro hB h
    by_cases hBk : B = k + 1
    · exact hBk ▸ h
    · have hBk' : B ≤ k := by omega
      have hXk : X < 3 ^ k := Nat.lt_of_lt_of_le hX (R1A.three_pow_le hBk')
      exact (tiles01_pad X k (R1A.digit_zero_of_lt hXk)).mpr (ih hBk' h)

/-- A tiling of a window that reaches above the roof restricts to the roof. -/
theorem tiles01_down_all (X : Nat) : ∀ (B k : Nat), X < 3 ^ k → k ≤ B → Tiles01 X B → Tiles01 X k := by
  intro B
  induction B with
  | zero =>
    intro k _ hk h
    have hk0 : k = 0 := by omega
    exact hk0 ▸ h
  | succ B ih =>
    intro k hX hk h
    by_cases hkB : k = B + 1
    · exact hkB ▸ h
    · have hkB' : k ≤ B := by omega
      have hd : d B X = 0 :=
        R1A.digit_zero_of_lt (Nat.lt_of_lt_of_le hX (R1A.three_pow_le hkB'))
      exact ih k hX hkB' ((tiles01_pad X B hd).mp h)

/-- THE BOUND IS INNOCUOUS: for X < 3 ^ k the word of X tiles (in the sense of `Tiled01`) exactly when
the window of length k tiles. -/
theorem tiled01_iff (X k : Nat) (hX : X < 3 ^ k) : Tiled01 X ↔ Tiles01 X k := by
  constructor
  · rintro ⟨B, hB, hT⟩
    by_cases hkB : k ≤ B
    · exact tiles01_down_all X B k hX hkB hT
    · exact tiles01_up X B hB k (by omega) hT
  · exact fun h => ⟨k, hX, h⟩

/-- Every tiled window has residue 0 modulo 4 at its roof: each tile 0 contributes nothing and each tile 11
contributes 3 ^ (p + 1) + 3 ^ p = 4 · 3 ^ p. -/
theorem tiles01_mod_four_aux (X : Nat) : ∀ p : Nat,
    (Tiles01 X p → ∃ t : Nat, X % 3 ^ p = 4 * t) ∧
      (Tiles01 X (p + 1) → ∃ t : Nat, X % 3 ^ (p + 1) = 4 * t) := by
  intro p
  induction p with
  | zero =>
    constructor
    · intro _
      refine ⟨0, ?_⟩
      rw [Nat.pow_zero, Nat.mod_one]
    · intro h
      refine ⟨0, ?_⟩
      have h0 : d 0 X = 0 := h
      have hd : d 0 X = X % 3 := R1B.digit_zero X
      have hp : (3 : Nat) ^ (0 + 1) = 3 := rfl
      rw [hp]
      omega
  | succ p ih =>
    constructor
    · exact ih.2
    · intro h
      rcases (tiles01_succ_two X p).mp h with ⟨hd, hT⟩ | ⟨hd1, hd0, hT⟩
      · obtain ⟨t, ht⟩ := ih.2 hT
        refine ⟨t, ?_⟩
        have hs : X % 3 ^ (p + 1 + 1) = 3 ^ (p + 1) * d (p + 1) X + X % 3 ^ (p + 1) :=
          R1B.mod_split X (p + 1)
        rw [hd, Nat.mul_zero, Nat.zero_add] at hs
        exact hs.trans ht
      · obtain ⟨t, ht⟩ := ih.1 hT
        refine ⟨3 ^ p + t, ?_⟩
        have hs1 : X % 3 ^ (p + 1) = 3 ^ p * d p X + X % 3 ^ p := R1B.mod_split X p
        have hs2 : X % 3 ^ (p + 1 + 1) = 3 ^ (p + 1) * d (p + 1) X + X % 3 ^ (p + 1) :=
          R1B.mod_split X (p + 1)
        have hp : 3 ^ (p + 1) = 3 * 3 ^ p := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hd1, Nat.mul_one, hs1, hd0, Nat.mul_one, ht, hp] at hs2
        omega

/-- A tiled word is 0 modulo 4. -/
theorem tiled01_mod_four (X : Nat) (h : Tiled01 X) : X % 4 = 0 := by
  obtain ⟨B, hB, hT⟩ := h
  obtain ⟨t, ht⟩ := (tiles01_mod_four_aux X B).1 hT
  have hm : X % 3 ^ B = X := Nat.mod_eq_of_lt hB
  rw [hm] at ht
  omega

/-! The identification with the tilings of the lane -/

/-- A Boolean string followed by 0 tiles exactly when the string tiles. -/
theorem tiling_snoc_false : ∀ w : List Bool, R5A.Tiling (w ++ [false]) ↔ R5A.Tiling w := by
  apply R5A.list_strong
  intro w ih
  cases w with
  | nil => exact Iff.rfl
  | cons b w' =>
    cases b with
    | false =>
      have hl : (false :: w').length = w'.length + 1 := rfl
      rw [List.cons_append, R5A.tiling_false_iff, R5A.tiling_false_iff]
      exact ih w' (by omega)
    | true =>
      cases w' with
      | nil =>
        constructor
        · intro h
          exact absurd h (R5A.tiling_true_false [])
        · intro h
          exact absurd h R5A.tiling_singleton_true_not
      | cons b' w'' =>
        cases b' with
        | false =>
          constructor
          · intro h
            exact absurd h (R5A.tiling_true_false (w'' ++ [false]))
          · intro h
            exact absurd h (R5A.tiling_true_false w'')
        | true =>
          have hl : (true :: true :: w'').length = w''.length + 2 := rfl
          rw [List.cons_append, List.cons_append, R5A.tiling_true_true_iff, R5A.tiling_true_true_iff]
          exact ih w'' (by omega)

/-- A Boolean string followed by 11 tiles exactly when the string tiles. -/
theorem tiling_snoc_true_true : ∀ w : List Bool, R5A.Tiling (w ++ [true, true]) ↔ R5A.Tiling w := by
  apply R5A.list_strong
  intro w ih
  cases w with
  | nil => exact Iff.rfl
  | cons b w' =>
    cases b with
    | false =>
      have hl : (false :: w').length = w'.length + 1 := rfl
      rw [List.cons_append, R5A.tiling_false_iff, R5A.tiling_false_iff]
      exact ih w' (by omega)
    | true =>
      cases w' with
      | nil =>
        constructor
        · intro h
          exact absurd ((R5A.tiling_true_true_iff [true]).mp h) R5A.tiling_singleton_true_not
        · intro h
          exact absurd h R5A.tiling_singleton_true_not
      | cons b' w'' =>
        cases b' with
        | false =>
          constructor
          · intro h
            exact absurd h (R5A.tiling_true_false (w'' ++ [true, true]))
          · intro h
            exact absurd h (R5A.tiling_true_false w'')
        | true =>
          have hl : (true :: true :: w'').length = w''.length + 2 := rfl
          rw [List.cons_append, List.cons_append, R5A.tiling_true_true_iff, R5A.tiling_true_true_iff]
          exact ih w'' (by omega)

/-- A Boolean string followed by 01 never tiles (the final 1 is alone). -/
theorem tiling_snoc_false_true : ∀ w : List Bool, ¬ R5A.Tiling (w ++ [false, true]) := by
  apply R5A.list_strong
  intro w ih
  cases w with
  | nil =>
    intro h
    exact R5A.tiling_singleton_true_not ((R5A.tiling_false_iff [true]).mp h)
  | cons b w' =>
    cases b with
    | false =>
      have hl : (false :: w').length = w'.length + 1 := rfl
      rw [List.cons_append, R5A.tiling_false_iff]
      exact ih w' (by omega)
    | true =>
      cases w' with
      | nil => intro h; exact R5A.tiling_true_false [true] h
      | cons b' w'' =>
        cases b' with
        | false => intro h; exact R5A.tiling_true_false (w'' ++ [false, true]) h
        | true =>
          have hl : (true :: true :: w'').length = w''.length + 2 := rfl
          rw [List.cons_append, List.cons_append, R5A.tiling_true_true_iff]
          exact ih w'' (by omega)

/-- Appending two digits: the tiling predicate does not depend on the bracketing of the append. -/
theorem tiling_append_two (w : List Bool) (a b : Bool) :
    R5A.Tiling ((w ++ [a]) ++ [b]) ↔ R5A.Tiling (w ++ [a, b]) :=
  Iff.of_eq (congrArg R5A.Tiling (List.append_assoc w [a] [b]))

/-- The identification of the two tiling predicates, by a two-step induction (the auxiliary form). -/
theorem tiles01_iff_tiling_aux (X : Nat) (hQ : Quiet X) : ∀ p : Nat,
    (Tiles01 X p ↔ R5A.Tiling (R4B.bits X p)) ∧
      (Tiles01 X (p + 1) ↔ R5A.Tiling (R4B.bits X (p + 1))) := by
  intro p
  induction p with
  | zero =>
    constructor
    · exact ⟨fun _ => rfl, fun _ => trivial⟩
    · have hbits := R5A.bits_succ X 0
      have hb0 : R4B.bits (X / 3) 0 = [] := rfl
      rw [hbits, hb0]
      by_cases h1 : d 0 X = 1
      · have hb : decide (d 0 X = 1) = true := by simp [h1]
        rw [hb]
        constructor
        · intro h
          have h' : d 0 X = 0 := (tiles01_one X).mp h
          omega
        · intro h
          exact absurd h R5A.tiling_singleton_true_not
      · have h0 : d 0 X = 0 := by
          have hle := hQ 0
          omega
        have hb : decide (d 0 X = 1) = false := by simp [h1]
        rw [hb]
        constructor
        · intro _
          exact R5A.tiling_false_iff [] |>.mpr rfl
        · intro _
          exact (tiles01_one X).mpr h0
  | succ p ih =>
    refine ⟨ih.2, ?_⟩
    have hb := R5A.bits_snoc X (p + 1)
    have hb' := R5A.bits_snoc X p
    have hl1 : d p X ≤ 1 := hQ p
    have hl2 : d (p + 1) X ≤ 1 := hQ (p + 1)
    have e0 : decide ((0 : Nat) = 1) = false := rfl
    have e1 : decide ((1 : Nat) = 1) = true := rfl
    rw [hb]
    by_cases h2 : d (p + 1) X = 0
    · rw [h2, e0, tiling_snoc_false, ← ih.2, tiles01_succ_two, h2]
      constructor
      · intro h
        rcases h with ⟨_, h'⟩ | ⟨hd, _, _⟩
        · exact h'
        · omega
      · intro h
        exact Or.inl ⟨rfl, h⟩
    · have h2' : d (p + 1) X = 1 := by omega
      rw [h2', e1, hb', tiling_append_two, tiles01_succ_two, h2']
      by_cases h1 : d p X = 1
      · rw [h1, e1, tiling_snoc_true_true, ← ih.1]
        constructor
        · intro h
          rcases h with ⟨hd, _⟩ | ⟨_, _, h'⟩
          · omega
          · exact h'
        · intro h
          exact Or.inr ⟨rfl, rfl, h⟩
      · have h1' : d p X = 0 := by omega
        rw [h1', e0]
        constructor
        · intro h
          rcases h with ⟨hd, _⟩ | ⟨_, hd, _⟩
          · omega
          · omega
        · intro h
          exact (tiling_snoc_false_true _ h).elim

/-- THE IDENTIFICATION OF THE TWO TILING PREDICATES.  For quiet X the window of length B tiles roof-down
by 0 and 11 (the monolith's `Tiles01`) exactly when the Boolean digit string of X of length B (the
lane's `R4B.bits`) is a concatenation of the blocks 0 and 11 (the lane's `R5A.Tiling`). -/
theorem tiles01_iff_tiling (X : Nat) (hQ : Quiet X) (B : Nat) :
    Tiles01 X B ↔ R5A.Tiling (R4B.bits X B) := by
  cases B with
  | zero => exact (tiles01_iff_tiling_aux X hQ 0).1
  | succ B => exact (tiles01_iff_tiling_aux X hQ B).2

/-- `Tiled01` in the vocabulary of the lane. -/
theorem tiled01_iff_tiling (X : Nat) (hQ : Quiet X) :
    Tiled01 X ↔ ∃ k : Nat, X < 3 ^ k ∧ R5A.Tiling (R4B.bits X k) := by
  constructor
  · rintro ⟨B, hB, hT⟩
    exact ⟨B, hB, (tiles01_iff_tiling X hQ B).mp hT⟩
  · rintro ⟨k, hk, hT⟩
    exact ⟨k, hk, (tiles01_iff_tiling X hQ k).mpr hT⟩

/-- For quiet X divisible by 4, the word of X tiles by 0 and 11 exactly when the quotient X / 4 is quiet
(the lane's division law in tiling form, `R5A.div_four_tiling_iff`). -/
theorem tiled01_quiet_quotient (X : Nat) (hQ : Quiet X) (h4 : X % 4 = 0) : Tiled01 X ↔ Quiet (X / 4) := by
  have hqx : R1B.quiet X := (quiet_iff_Quiet X).mpr hQ
  have hx : X = 4 * (X / 4) := by omega
  constructor
  · rintro ⟨B, hB, hT⟩
    have htil : R5A.Tiling (R4B.bits X B) := (tiles01_iff_tiling X hQ B).mp hT
    have hq := (R5A.div_four_tiling_iff X (X / 4) B hqx hx hB).mpr htil
    exact (quiet_iff_Quiet (X / 4)).mp hq
  · intro h
    have hk : X < 3 ^ (X + 1) :=
      Nat.lt_of_lt_of_le (R4C.lt_three_pow_self X) (R1A.three_pow_le (Nat.le_succ X))
    refine ⟨X + 1, hk, ?_⟩
    rw [tiles01_iff_tiling X hQ (X + 1)]
    exact (R5A.div_four_tiling_iff X (X / 4) (X + 1) hqx hx hk).mp ((quiet_iff_Quiet (X / 4)).mpr h)

/-- THE PURIFIED LANGUAGE.  For quiet X divisible by 4 the division automaton accepts X exactly when the
digit word of X tiles by 0 and 11. -/
theorem quiet_pass_language_div4 (X : Nat) (hQ : Quiet X) (h4 : X % 4 = 0) :
    passAccepted X ↔ Tiled01 X :=
  (pass_accept_iff_quiet_quotient X hQ h4).trans (tiled01_quiet_quotient X hQ h4).symm

/-- THE IDENTIFICATION OF THE TWO FORMALISATIONS OF THE DIVISION LAW (digit-list form).  For quiet x the
Boolean digit string of x of length k (the lane's `R4B.bits`, least significant first) is a concatenation
of the blocks 0 and 11 (`R5A.Tiling`) exactly when the window of length k tiles roof-down by 0 and 11
(the monolith's `Tiles01`). -/
theorem tiling_iff (x : Nat) (hQ : Quiet x) (k : Nat) :
    R5A.Tiling (R4B.bits x k) ↔ Tiles01 x k :=
  (tiles01_iff_tiling x hQ k).symm

/-- THE IDENTIFICATION OF THE TWO FORMALISATIONS OF THE DIVISION LAW (statement form).  For a quiet
x = 4 · y below 3 ^ k the lane's division law in tiling form (`R5A.div_four_tiling_iff`: y is quiet iff
the digit string of x of length k tiles) reads: y is quiet iff the window of length k of x tiles
roof-down by 0 and 11. -/
theorem div_four_tiling_identification (x y k : Nat) (hq : R1B.quiet x) (hx : x = 4 * y)
    (hk : x < 3 ^ k) : R1B.quiet y ↔ Tiles01 x k :=
  (R5A.div_four_tiling_iff x y k hq hx hk).trans (tiling_iff x ((quiet_iff_Quiet x).mp hq) k)

/-! Even runs -/

/-- The window condition of length B: every digit 1 in column j < B whose run is cut at column j + 1 (by
a digit other than 1, or by the end of the window) sits at the top of an even run. -/
def WinRuns (B X : Nat) : Prop :=
  ∀ j : Nat, j < B → d j X = 1 → (d (j + 1) X ≠ 1 ∨ j + 1 = B) → 2 ∣ onesRunDown X j

/-- The run ending at 0 has length 1 when the digit 0 is 1. -/
theorem onesRunDown_zeroth (X : Nat) (h : d 0 X = 1) : onesRunDown X 0 = 1 := by
  show (if d 0 X = 1 then 1 else 0) = 1
  rw [if_pos h]

/-- A run through a digit that is not 1 has length 0. -/
theorem onesRunDown_zero (X : Nat) : ∀ j : Nat, d j X ≠ 1 → onesRunDown X j = 0 := by
  intro j
  cases j with
  | zero =>
    intro h
    show (if d 0 X = 1 then 1 else 0) = 0
    rw [if_neg h]
  | succ j =>
    intro h
    show (if d (j + 1) X = 1 then onesRunDown X j + 1 else 0) = 0
    rw [if_neg h]

/-- A run through a digit 1 is one longer than the run below it. -/
theorem onesRunDown_succ (X j : Nat) (h : d (j + 1) X = 1) :
    onesRunDown X (j + 1) = onesRunDown X j + 1 := by
  show (if d (j + 1) X = 1 then onesRunDown X j + 1 else 0) = onesRunDown X j + 1
  rw [if_pos h]

/-- A tiling of a window satisfies the window condition: the ones of every 11 tile are paired from the
top of each run. -/
theorem tiles01_win (X : Nat) : ∀ B : Nat, Tiles01 X B → WinRuns B X := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    cases B with
    | zero => intro _ j hj _ _; omega
    | succ B =>
      cases B with
      | zero =>
        intro h j hj hdj _
        have h0 : d 0 X = 0 := h
        have hj0 : j = 0 := by omega
        subst hj0
        omega
      | succ p =>
        intro h
        rcases (tiles01_succ_two X p).mp h with ⟨hd, hT⟩ | ⟨hd1, hd0, hT⟩
        · intro j hj hdj hcond
          by_cases hjp : j = p + 1
          · subst hjp
            omega
          · refine ih (p + 1) (by omega) hT j (by omega) hdj ?_
            rcases hcond with hc | hc
            · exact Or.inl hc
            · exact absurd (show j = p + 1 by omega) hjp
        · intro j hj hdj hcond
          by_cases hjp : j = p + 1
          · subst hjp
            cases p with
            | zero =>
              have e1 : onesRunDown X (0 + 1) = onesRunDown X 0 + 1 := onesRunDown_succ X 0 hd1
              have e2 : onesRunDown X 0 = 1 := onesRunDown_zeroth X hd0
              omega
            | succ q =>
              have e1 : onesRunDown X (q + 1 + 1) = onesRunDown X (q + 1) + 1 := onesRunDown_succ X (q + 1) hd1
              have e2 : onesRunDown X (q + 1) = onesRunDown X q + 1 := onesRunDown_succ X q hd0
              by_cases hdq : d q X = 1
              · have heven := ih (q + 1) (by omega) hT q (by omega) hdq (Or.inr rfl)
                omega
              · have e0 : onesRunDown X q = 0 := onesRunDown_zero X q hdq
                omega
          · by_cases hjp2 : j = p
            · subst hjp2
              rcases hcond with hc | hc
              · omega
              · omega
            · refine ih p (by omega) hT j (by omega) hdj ?_
              rcases hcond with hc | hc
              · exact Or.inl hc
              · exact absurd (show j = p + 1 by omega) hjp

/-- Conversely the window condition forces the tiling of the window (on a quiet word: a digit other than
1 is 0). -/
theorem win_tiles01 (X : Nat) (hQ : Quiet X) : ∀ B : Nat, WinRuns B X → Tiles01 X B := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    cases B with
    | zero => intro _; trivial
    | succ B =>
      cases B with
      | zero =>
        intro h
        by_cases hd : d 0 X = 1
        · have hven := h 0 (by omega) hd (Or.inr rfl)
          have e : onesRunDown X 0 = 1 := onesRunDown_zeroth X hd
          omega
        · have hle := hQ 0
          exact (show d 0 X = 0 by omega)
      | succ p =>
        intro h
        by_cases hd : d (p + 1) X = 0
        · refine Or.inl ⟨hd, ih (p + 1) (by omega) ?_⟩
          intro j hj hdj hcond
          rcases hcond with hc | hc
          · exact h j (by omega) hdj (Or.inl hc)
          · have hdj1 : d (j + 1) X = 0 := by rw [hc]; exact hd
            exact h j (by omega) hdj (Or.inl (by omega))
        · have hd1 : d (p + 1) X = 1 := by
            have hle := hQ (p + 1)
            omega
          have heven := h (p + 1) (by omega) hd1 (Or.inr rfl)
          have e1 : onesRunDown X (p + 1) = onesRunDown X p + 1 := onesRunDown_succ X p hd1
          by_cases hdp : d p X = 1
          · refine Or.inr ⟨hd1, hdp, ih p (by omega) ?_⟩
            intro j hj hdj hcond
            rcases hcond with hc | hc
            · exact h j (by omega) hdj (Or.inl hc)
            · have hdj1 : d (j + 1) X = 1 := by rw [hc]; exact hdp
              have e2 : onesRunDown X (j + 1) = onesRunDown X j + 1 := onesRunDown_succ X j hdj1
              rw [hc] at e2
              omega
          · have e0 : onesRunDown X p = 0 := onesRunDown_zero X p hdp
            omega

/-- EVEN 1-RUNS ↔ THE {0, 11} TILING.  For a quiet word, every maximal run of ones has even length
exactly when the digit word tiles roof-down by 0 and 11. -/
theorem even_runs_iff_tiled01 (X : Nat) (hQ : Quiet X) : EvenRuns X ↔ Tiled01 X := by
  have hk : X < 3 ^ (X + 1) :=
    Nat.lt_of_lt_of_le (R4C.lt_three_pow_self X) (R1A.three_pow_le (Nat.le_succ X))
  constructor
  · intro h
    refine ⟨X + 1, hk, win_tiles01 X hQ (X + 1) ?_⟩
    intro j hj hdj hcond
    have hc : d (j + 1) X ≠ 1 := by
      rcases hcond with hc | hc
      · exact hc
      · rw [hc]
        have hz : d (X + 1) X = 0 := R1A.digit_zero_of_lt hk
        omega
    exact h j ⟨hdj, hc⟩
  · rintro ⟨B, hB, hT⟩ j ⟨hdj, hdj1⟩
    by_cases hj : j < B
    · exact tiles01_win X B hT j hj hdj (Or.inl hdj1)
    · rw [R1A.digits_above_of_lt hB (by omega)] at hdj
      exact absurd hdj (by decide)

/-! ### 6. The language theorems -/

/-- THE ACCEPTING LANGUAGE.  On a quiet word the division automaton accepts exactly the {0, 11}-tilings,
with the boundary dichotomy: the sole exception to tiling is the bottom lone one (final state 1, i.e.
X ≡ 1 mod 4, with X / 3 tiled). -/
theorem quiet_pass_language (X : Nat) (hQ : Quiet X) :
    passAccepted X ↔ Tiled01 X ∨ (d 0 X = 1 ∧ Tiled01 (X / 3)) := by
  have hd0 : d 0 X = X % 3 := R1B.digit_zero X
  rcases Nat.lt_or_ge (X % 4) 2 with h01 | h23
  · rcases Nat.lt_or_ge (X % 4) 1 with h0 | h1
    · have h0' : X % 4 = 0 := by omega
      rw [quiet_pass_language_div4 X hQ h0']
      constructor
      · exact fun h => Or.inl h
      · rintro (h | ⟨h1, hT3⟩)
        · exact h
        · have := tiled01_mod_four _ hT3
          omega
    · have h1' : X % 4 = 1 := by omega
      by_cases hd : d 0 X = 0
      · constructor
        · intro h
          have h1s := h 1
          have hs : passState X 1 = (X / 3) % 4 := by
            unfold passState
            rw [Nat.pow_one]
          rw [hs] at h1s
          omega
        · rintro (⟨B, hB, hT⟩ | ⟨h1, hT3⟩)
          · have := tiled01_mod_four X ⟨B, hB, hT⟩
            omega
          · omega
      · have hd1 : d 0 X = 1 := by
          have hle := hQ 0
          omega
        have hq3 : Quiet (X / 3) := quiet_div_three X hQ
        have h34 : X / 3 % 4 = 0 := by omega
        rw [passAccepted_div_three X h1', quiet_pass_language_div4 (X / 3) hq3 h34]
        constructor
        · exact fun h => Or.inr ⟨hd1, h⟩
        · rintro (⟨B, hB, hT⟩ | ⟨_, hT3⟩)
          · have := tiled01_mod_four X ⟨B, hB, hT⟩
            omega
          · exact hT3
  · constructor
    · intro h
      have h0 := h 0
      rw [passState_zero] at h0
      omega
    · rintro (⟨B, hB, hT⟩ | ⟨h1, hT3⟩)
      · have := tiled01_mod_four X ⟨B, hB, hT⟩
        omega
      · have := tiled01_mod_four _ hT3
        omega

/-- S4 — ACCEPTANCE = EVEN 1-RUNS = THE {0, 11} TILING.  For quiet X divisible by 4 the pass accepts X
exactly when every maximal run of ones of X has even length. -/
theorem quiet_pass_even_runs (X : Nat) (hQ : Quiet X) (h4 : X % 4 = 0) :
    passAccepted X ↔ EvenRuns X :=
  (quiet_pass_language_div4 X hQ h4).trans (even_runs_iff_tiled01 X hQ).symm

/-- INVERSE TRANSDUCERS, TILE FOR TILE.  The mirror of a quiet word without adjacent ones is tiled by
0 and 11 (each isolated 1 becomes an 11 pair one column up), and the division pass of a quiet accepted
word divisible by 4 emits a word without adjacent ones. -/
theorem mirror_division_inverse_transducers :
    (∀ X : Nat, Quiet X → NoAdjOnes X → Tiled01 (4 * X)) ∧
      (∀ X : Nat, Quiet X → X % 4 = 0 → passAccepted X → NoAdjOnes (X / 4)) := by
  constructor
  · intro X hQ hN
    have h4X : Quiet (4 * X) := (mirror_quiet_iff_no_adjacent X hQ).mpr hN
    have hmod : 4 * X % 4 = 0 := by omega
    have hdiv : 4 * X / 4 = X := by omega
    have hA : passAccepted (4 * X) := by
      apply (pass_accept_iff_quiet_quotient (4 * X) h4X hmod).mpr
      rw [hdiv]
      exact hQ
    exact (quiet_pass_language_div4 (4 * X) h4X hmod).mp hA
  · intro X hQ h4 hA
    have hy : Quiet (X / 4) := (pass_accept_iff_quiet_quotient X hQ h4).mp hA
    have hX : X = 4 * (X / 4) := by omega
    have hQ4 : Quiet (4 * (X / 4)) := by rw [← hX]; exact hQ
    exact (mirror_quiet_iff_no_adjacent (X / 4) hy).mp hQ4

/-- A tiling of a window without adjacent ones has no digit 1 in the window: every 11 tile is excluded. -/
theorem tiles01_no_ones (X : Nat) (hN : NoAdjOnes X) : ∀ B : Nat, Tiles01 X B → ∀ j, j < B → d j X = 0 := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    cases B with
    | zero => intro _ j hj; omega
    | succ B =>
      cases B with
      | zero =>
        intro h j hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact h
      | succ p =>
        intro h
        rcases (tiles01_succ_two X p).mp h with ⟨hd, hT⟩ | ⟨hd1, hd0, hT⟩
        · intro j hj
          by_cases hjp : j = p + 1
          · subst hjp
            exact hd
          · exact ih (p + 1) (by omega) hT j (by omega)
        · exact (hN p ⟨hd0, hd1⟩).elim

/-- A number is 0 modulo 3 ^ B exactly when its digits below column B vanish. -/
theorem mod_eq_zero_iff_digits (X : Nat) : ∀ B : Nat, X % 3 ^ B = 0 ↔ ∀ j, j < B → d j X = 0 := by
  intro B
  induction B with
  | zero =>
    constructor
    · intro _ j hj; omega
    · intro _
      rw [Nat.pow_zero, Nat.mod_one]
  | succ B ih =>
    constructor
    · intro h j hj
      have hs : X % 3 ^ (B + 1) = 3 ^ B * d B X + X % 3 ^ B := R1B.mod_split X B
      rw [h] at hs
      have hp : 0 < 3 ^ B := three_pow_pos B
      have hz : 3 ^ B = 0 ∨ d B X = 0 := Nat.mul_eq_zero.mp (show 3 ^ B * d B X = 0 by omega)
      by_cases hjB : j = B
      · subst hjB
        rcases hz with hz | hz
        · omega
        · exact hz
      · exact (ih.mp (by omega)) j (by omega)
    · intro h
      have hs : X % 3 ^ (B + 1) = 3 ^ B * d B X + X % 3 ^ B := R1B.mod_split X B
      rw [h B (by omega), Nat.mul_zero, Nat.zero_add] at hs
      exact hs.trans (ih.mpr fun j hj => h j (by omega))

/-- W6 — {0, 11}* ∩ no-11 = {0}*.  A quiet word divisible by 4 that is accepted by the pass and has no
adjacent ones is zero.  Each hypothesis is necessary (witnesses X = 1 without h4, X = 16 without the
quietness, X = 4 without the no-adjacent condition, X = 28 without acceptance). -/
theorem quiet_pass_intersection_zero (X : Nat) (h4 : X % 4 = 0) (hQ : Quiet X)
    (hA : passAccepted X) (hN : NoAdjOnes X) : X = 0 := by
  obtain ⟨B, hB, hT⟩ := (quiet_pass_language_div4 X hQ h4).mp hA
  have hz : ∀ j, j < B → d j X = 0 := tiles01_no_ones X hN B hT
  have hm : X % 3 ^ B = 0 := (mod_eq_zero_iff_digits X B).mpr hz
  rwa [Nat.mod_eq_of_lt hB] at hm

/-- W4 — NO THREE CONSECUTIVE QUIET POWERS.  If 4 ^ m and 4 ^ (m + 1) are quiet, then 4 ^ (m + 2) is
loud (the lane's `R4C.no_gap_two_powers`). -/
theorem no_three_consecutive_quiet (m : Nat) (h0 : Quiet (4 ^ m)) (_h1 : Quiet (4 ^ (m + 1))) :
    ¬ Quiet (4 ^ (m + 2)) := by
  intro h2
  exact R4C.no_gap_two_powers m ⟨(quiet_iff_Quiet _).mpr h0, (quiet_iff_Quiet _).mpr h2⟩

/-- THE PASS ON THE POWERS OF 4.  For m ≥ 1 with 4 ^ m quiet, the pass accepts 4 ^ m exactly when
4 ^ (m − 1) is quiet (S5 on the power: 4 ^ m / 4 = 4 ^ (m − 1)). -/
theorem quiet_pass_power_iff (m : Nat) (hm : 1 ≤ m) (hQ : Quiet (4 ^ m)) :
    passAccepted (4 ^ m) ↔ Quiet (4 ^ (m - 1)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h4 : 4 ^ (m' + 1) % 4 = 0 := by
    rw [Nat.pow_succ]
    omega
  rw [pass_accept_iff_quiet_quotient (4 ^ (m' + 1)) hQ h4]
  have hp : 4 ^ (m' + 1) / 4 = 4 ^ m' := by
    rw [Nat.pow_succ]
    omega
  rw [hp, Nat.add_sub_cancel]

/-- THE CYCLE REJECTION IS THE ABSENCE OF AN ADJACENT QUIET PAIR.  "For every m ≥ 2 the pass does not
accept a quiet 4 ^ m" holds exactly when no two consecutive powers 4 ^ K, 4 ^ (K + 1) with K ≥ 1 are
both quiet. -/
theorem cycle_rejection_iff_no_adjacent_pair :
    (∀ m : Nat, 2 ≤ m → Quiet (4 ^ m) → ¬ passAccepted (4 ^ m)) ↔
      (∀ K : Nat, 1 ≤ K → ¬ (Quiet (4 ^ K) ∧ Quiet (4 ^ (K + 1)))) := by
  constructor
  · intro h K _ hpair
    have hQ' : Quiet (4 ^ (K + 1 - 1)) := by
      rw [Nat.add_sub_cancel]
      exact hpair.1
    have hA : passAccepted (4 ^ (K + 1)) := (quiet_pass_power_iff (K + 1) (by omega) hpair.2).mpr hQ'
    exact h (K + 1) (by omega) hpair.2 hA
  · intro h m _ hQ hA
    obtain ⟨K, rfl⟩ : ∃ K, m = K + 1 := ⟨m - 1, by omega⟩
    have hQ' : Quiet (4 ^ (K + 1 - 1)) := (quiet_pass_power_iff (K + 1) (by omega) hQ).mp hA
    rw [Nat.add_sub_cancel] at hQ'
    exact h K (by omega) ⟨hQ', hQ⟩

/-- W7 — THE CYCLE REJECTION, UNDER ITS HYPOTHESIS.  If no two consecutive powers 4 ^ K and 4 ^ (K + 1)
with K ≥ 1 are both quiet, then no quiet power 4 ^ m with m ≥ 2 is accepted by the pass.  The
hypothesis is the right side of `cycle_rejection_iff_no_adjacent_pair`; the unconditional form of the
monolith is equivalent to it and is not proved. -/
theorem quiet_pass_no_eventually_zero_cycle
    (hpair : ∀ K : Nat, 1 ≤ K → ¬ (Quiet (4 ^ K) ∧ Quiet (4 ^ (K + 1)))) :
    ∀ m : Nat, 2 ≤ m → Quiet (4 ^ m) → ¬ passAccepted (4 ^ m) :=
  (cycle_rejection_iff_no_adjacent_pair).mpr hpair

/-! ### 7. The density law, the strip period and the bottom-third squeeze -/

/-- S10a — THE DENSITY LAW.  A base-4 word of N digits all at most 1 is at most (4 ^ N − 1) / 3. -/
theorem quiet_carry_word_density_aux (N : Nat) : ∀ W : Nat, W < 4 ^ N →
    (∀ j : Nat, j < N → (W / 4 ^ j) % 4 ≤ 1) → 3 * W ≤ 4 ^ N - 1 := by
  induction N with
  | zero =>
    intro W hW _
    rw [Nat.pow_zero] at hW ⊢
    omega
  | succ N ih =>
    intro W hW h
    have hp : 4 ^ (N + 1) = 4 ^ N * 4 := Nat.pow_succ 4 N
    rw [hp] at hW ⊢
    have h0 : W % 4 ≤ 1 := by
      have h0' := h 0 (by omega)
      rw [Nat.pow_zero, Nat.div_one] at h0'
      exact h0'
    have hW' : W / 4 < 4 ^ N := by omega
    have h' : ∀ j : Nat, j < N → ((W / 4) / 4 ^ j) % 4 ≤ 1 := by
      intro j hj
      have hj1 := h (j + 1) (by omega)
      have heq : W / 4 ^ (j + 1) = (W / 4) / 4 ^ j := by
        rw [Nat.pow_succ, Nat.mul_comm (4 ^ j) 4, ← Nat.div_div_eq_div_mul]
      rw [heq] at hj1
      exact hj1
    have ih' := ih (W / 4) hW' h'
    have hdm : 4 * (W / 4) + W % 4 = W := Nat.div_add_mod W 4
    have hpos : 0 < 4 ^ N := Nat.pow_pos (by decide)
    omega

/-- S10a — THE DENSITY LAW.  A base-4 word of N digits all at most 1 is at most (4 ^ N − 1) / 3. -/
theorem quiet_carry_word_density (W N : Nat) (hW : W < 4 ^ N)
    (h : ∀ j : Nat, j < N → (W / 4 ^ j) % 4 ≤ 1) :
    3 * W ≤ 4 ^ N - 1 :=
  quiet_carry_word_density_aux N W hW h

/-- The strip carries are below 4. -/
theorem stripCarry_lt_four (r M j : Nat) (hM : 0 < M) : stripCarry r M j < 4 := by
  unfold stripCarry
  have hr : 4 ^ j * r % M < M := Nat.mod_lt _ hM
  apply Nat.div_lt_of_lt_mul
  have hmul := Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 4)
  omega

/-- The strip word is written in base 4: the quotient at j + 1 is four times the quotient at j plus the
carry at j. -/
theorem stripQuotient_succ (r M j : Nat) (hM : 0 < M) :
    stripQuotient r M (j + 1) = 4 * stripQuotient r M j + stripCarry r M j := by
  unfold stripQuotient stripCarry
  have hsplit : 4 ^ j * r = M * ((4 ^ j * r) / M) + (4 ^ j * r) % M := (Nat.div_add_mod (4 ^ j * r) M).symm
  have hnumPow : 4 ^ (j + 1) * r = 4 * (4 ^ j * r) := by rw [Nat.pow_succ]; nring
  calc (4 ^ (j + 1) * r) / M = (4 * (4 ^ j * r)) / M := by rw [hnumPow]
    _ = (4 * (M * ((4 ^ j * r) / M) + (4 ^ j * r) % M)) / M := by rw [← hsplit]
    _ = (4 * ((4 ^ j * r) % M) + M * (4 * ((4 ^ j * r) / M))) / M := by nring
    _ = (4 * ((4 ^ j * r) % M)) / M + 4 * ((4 ^ j * r) / M) := Nat.add_mul_div_left _ _ hM
    _ = 4 * ((4 ^ j * r) / M) + (4 * ((4 ^ j * r) % M)) / M := by nring

/-- The base-4 digits of the strip word are the carries. -/
theorem stripQuotient_succ_mod_four (r M j : Nat) (hM : 0 < M) :
    stripQuotient r M (j + 1) % 4 = stripCarry r M j := by
  rw [stripQuotient_succ r M j hM]
  have hc := stripCarry_lt_four r M j hM
  omega

/-- The period of the strip word, as an identity on the stabilised unit e of the lane: for r < 3 ^ p the
strip quotient of r at the period 3 ^ (p − 1) is r · e (p − 1). -/
theorem strip_period (r p : Nat) (hp : 1 ≤ p) (hrlt : r < 3 ^ p) :
    stripQuotient r (3 ^ p) (3 ^ (p - 1)) = r * e (p - 1) := by
  have hM : 0 < 3 ^ p := three_pow_pos p
  have hp1 : p - 1 + 1 = p := by omega
  have hlt : 4 ^ (3 ^ (p - 1)) = 1 + 3 ^ p * e (p - 1) := by
    have h := pow4_3s_eq (p - 1)
    rw [hp1] at h
    exact h
  unfold stripQuotient
  have hsplit : 4 ^ (3 ^ (p - 1)) * r = r + 3 ^ p * (e (p - 1) * r) := by rw [hlt]; nring
  rw [hsplit, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hrlt, Nat.zero_add]
  exact Nat.mul_comm _ _

/-- S13 — THE PERIOD CARRY WORD'S CLOSED FORM.  For r < 3 ^ p (the residue of a power of 4 modulo
3 ^ p) the strip quotient of r over one period is r · (4 ^ (3 ^ (p − 1)) − 1) / 3 ^ p; the hypothesis
`hr` is kept from the monolith and is not needed. -/
theorem strip_period_closed (r p : Nat) (hp : 1 ≤ p) (_hr : r % 3 ≠ 0) (hrlt : r < 3 ^ p) :
    stripQuotient r (3 ^ p) (3 ^ (p - 1)) = r * (4 ^ (3 ^ (p - 1)) - 1) / 3 ^ p := by
  have hM : 0 < 3 ^ p := three_pow_pos p
  have hp1 : p - 1 + 1 = p := by omega
  have hlt : 4 ^ (3 ^ (p - 1)) = 1 + 3 ^ p * e (p - 1) := by
    have h := pow4_3s_eq (p - 1)
    rw [hp1] at h
    exact h
  have hsub : 4 ^ (3 ^ (p - 1)) - 1 = 3 ^ p * e (p - 1) := by
    rw [hlt]
    omega
  rw [strip_period r p hp hrlt, hsub]
  have hcomm : r * (3 ^ p * e (p - 1)) = 3 ^ p * (r * e (p - 1)) := by nring
  rw [hcomm, Nat.mul_div_cancel_left _ hM]

/-- Division by M commutes with the extraction of the residue for the multiples of 4: for n ≥ 1 the
residue modulo 4 of ⌊X · 4 ^ n / M⌋ is that of ⌊4 ^ n · (X mod M) / M⌋. -/
theorem mul_pow_div_mod (X n M : Nat) (hM : 0 < M) (hn : 1 ≤ n) :
    (X * 4 ^ n / M) % 4 = (4 ^ n * (X % M) / M) % 4 := by
  have hdm : M * (X / M) + X % M = X := Nat.div_add_mod X M
  have hX : X * 4 ^ n = 4 ^ n * (X % M) + M * (X / M * 4 ^ n) := by
    calc X * 4 ^ n = (M * (X / M) + X % M) * 4 ^ n := by rw [hdm]
      _ = 4 ^ n * (X % M) + M * (X / M * 4 ^ n) := by nring
  rw [hX, Nat.add_mul_div_left _ _ hM]
  have hn' : n = (n - 1) + 1 := by omega
  have hq : X / M * 4 ^ n % 4 = 0 := by
    rw [hn', Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
  have ham := Nat.add_mod (4 ^ n * (X % M) / M) (X / M * 4 ^ n) 4
  omega

/-- S10b — THE BOTTOM-THIRD SQUEEZE.  If over one full ×4-period 3 ^ (p − 1) at scale p (p ≥ 1) every
pass state at column p of the powers 4 ^ (m + 1 + j) is live, then the residue 4 ^ m mod 3 ^ p lies in
the bottom third: it is at most 3 ^ (p − 1). -/
theorem quiet_tower_bottom_third (m p : Nat) (hp : 1 ≤ p)
    (hT : ∀ j : Nat, j < 3 ^ (p - 1) → passState (4 ^ (m + 1 + j)) p ≤ 1) :
    (4 ^ m) % 3 ^ p ≤ 3 ^ (p - 1) := by
  have hM : 0 < 3 ^ p := three_pow_pos p
  have hp1 : p - 1 + 1 = p := by omega
  have hM3 : 3 ^ p = 3 * 3 ^ (p - 1) := by
    have h : 3 ^ (p - 1 + 1) = 3 ^ (p - 1) * 3 := Nat.pow_succ 3 (p - 1)
    rw [hp1] at h
    rw [h, Nat.mul_comm]
  have hrM : 4 ^ m % 3 ^ p < 3 ^ p := Nat.mod_lt _ hM
  -- (1) the pass states of the cycle are the strip carries
  have hstate : ∀ j : Nat, passState (4 ^ (m + 1 + j)) p = stripCarry (4 ^ m % 3 ^ p) (3 ^ p) j := by
    intro j
    have hpow : 4 ^ (m + 1 + j) = 4 ^ m * 4 ^ (j + 1) := by
      rw [show m + 1 + j = m + (j + 1) from by omega, Nat.pow_add]
    have h1 : passState (4 ^ (m + 1 + j)) p = (4 ^ m * 4 ^ (j + 1) / 3 ^ p) % 4 := by
      unfold passState
      rw [hpow]
    rw [h1, mul_pow_div_mod (4 ^ m) (j + 1) (3 ^ p) hM (by omega)]
    exact stripQuotient_succ_mod_four (4 ^ m % 3 ^ p) (3 ^ p) j hM
  have hc : ∀ j : Nat, j < 3 ^ (p - 1) → stripCarry (4 ^ m % 3 ^ p) (3 ^ p) j ≤ 1 := by
    intro j hj
    rw [← hstate j]
    exact hT j hj
  -- (2) the strip word at the period has base-4 digits at most 1
  have hSdiv : ∀ j : Nat, stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) (j + 1) / 4
      = stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) j := by
    intro j
    have hlt := stripCarry_lt_four (4 ^ m % 3 ^ p) (3 ^ p) j hM
    rw [stripQuotient_succ _ _ _ hM]
    omega
  have hSmod : ∀ j : Nat, stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) (j + 1) % 4
      = stripCarry (4 ^ m % 3 ^ p) (3 ^ p) j :=
    fun j => stripQuotient_succ_mod_four _ _ _ hM
  have hSdivpow : ∀ (i n : Nat), i ≤ n →
      stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) n / 4 ^ i = stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) (n - i) := by
    intro i
    induction i with
    | zero => intro n _; simp
    | succ i ih =>
      intro n hin
      have hn1 : n - i = n - i - 1 + 1 := by omega
      have heq : stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) n / 4 ^ (i + 1)
          = stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) n / 4 ^ i / 4 := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      rw [heq, ih n (by omega), hn1, hSdiv]
      congr 1
  have hdig : ∀ i : Nat, i < 3 ^ (p - 1) →
      (stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) (3 ^ (p - 1)) / 4 ^ i) % 4 ≤ 1 := by
    intro i hi
    have h1 := hSdivpow i (3 ^ (p - 1)) (by omega)
    have h2 : 3 ^ (p - 1) - i = 3 ^ (p - 1) - i - 1 + 1 := by omega
    rw [h1, h2, hSmod]
    exact hc _ (by omega)
  -- (3) the density law bounds the strip word at the period
  have hTpos : 0 < 4 ^ (3 ^ (p - 1)) := Nat.pow_pos (by decide)
  have hSW : stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) (3 ^ (p - 1)) < 4 ^ (3 ^ (p - 1)) := by
    unfold stripQuotient
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm (3 ^ p) (4 ^ (3 ^ (p - 1)))]
    exact Nat.mul_lt_mul_of_pos_left hrM hTpos
  have hden := quiet_carry_word_density (stripQuotient (4 ^ m % 3 ^ p) (3 ^ p) (3 ^ (p - 1))) (3 ^ (p - 1)) hSW hdig
  -- (4) the period closes: the strip word at the period is r · e (p − 1)
  have hlt : 4 ^ (3 ^ (p - 1)) = 1 + 3 ^ p * e (p - 1) := by
    have h := pow4_3s_eq (p - 1)
    rw [hp1] at h
    exact h
  have hE : 4 ^ (3 ^ (p - 1)) - 1 = 3 * (3 ^ (p - 1) * e (p - 1)) := by
    rw [hlt, hM3]
    nring
  have he : 1 ≤ e (p - 1) := by
    rcases Nat.lt_or_ge (e (p - 1)) 1 with h0 | h1
    · have h0' : e (p - 1) = 0 := by omega
      rw [h0', Nat.mul_zero] at hlt
      have hf : (4 : Nat) ^ 1 = 4 := rfl
      have h4T : (4 : Nat) ^ 1 ≤ 4 ^ (3 ^ (p - 1)) := Nat.pow_le_pow_right (by decide) (three_pow_pos (p - 1))
      rw [hf] at h4T
      omega
    · exact h1
  rw [strip_period (4 ^ m % 3 ^ p) p hp hrM, hE] at hden
  -- (5) cancel the positive unit
  rcases Nat.lt_or_ge (3 ^ (p - 1)) (4 ^ m % 3 ^ p) with hrlt | hle
  · exfalso
    have h1 : (3 ^ (p - 1) + 1) * e (p - 1) ≤ 4 ^ m % 3 ^ p * e (p - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 ^ (p - 1) + 1) * e (p - 1) = 3 ^ (p - 1) * e (p - 1) + e (p - 1) := by nring
    omega
  · exact hle

/-! ### Audit: axioms of the main theorems -/

#print axioms quiet_iff_Quiet
#print axioms passState_zero
#print axioms passState_div_three
#print axioms quiet_div_three
#print axioms passAccepted_div_three
#print axioms pass_state_step
#print axioms pass_emit_quotient
#print axioms division_death_cell
#print axioms alt_eq_pass
#print axioms alt_live_of_pass
#print axioms pass_accept_iff_alt
#print axioms pass_accept_iff_quiet_quotient
#print axioms carry4_lt
#print axioms carry4_succ
#print axioms digit_mul_four_carry
#print axioms mirror_cell
#print axioms interface_identity
#print axioms mirror_tile_map
#print axioms mirror_quiet_iff_no_adjacent
#print axioms passStep_reflection
#print axioms dihedral_monoid
#print axioms dihedral_monoid_generated
#print axioms dihedral_eight_table
#print axioms dihedral_monoid_eight
#print axioms pass_state_reversible
#print axioms tiles01_pad
#print axioms tiles01_up
#print axioms tiles01_down_all
#print axioms tiled01_iff
#print axioms tiled01_mod_four
#print axioms tiles01_iff_tiling
#print axioms tiled01_iff_tiling
#print axioms tiled01_quiet_quotient
#print axioms quiet_pass_language_div4
#print axioms tiling_iff
#print axioms tiles01_win
#print axioms win_tiles01
#print axioms even_runs_iff_tiled01
#print axioms quiet_pass_language
#print axioms quiet_pass_even_runs
#print axioms mirror_division_inverse_transducers
#print axioms tiles01_no_ones
#print axioms mod_eq_zero_iff_digits
#print axioms quiet_pass_intersection_zero
#print axioms no_three_consecutive_quiet
#print axioms quiet_pass_power_iff
#print axioms cycle_rejection_iff_no_adjacent_pair
#print axioms quiet_pass_no_eventually_zero_cycle
#print axioms quiet_carry_word_density
#print axioms stripCarry_lt_four
#print axioms stripQuotient_succ
#print axioms stripQuotient_succ_mod_four
#print axioms strip_period
#print axioms strip_period_closed
#print axioms mul_pow_div_mod
#print axioms quiet_tower_bottom_third

end R9B
