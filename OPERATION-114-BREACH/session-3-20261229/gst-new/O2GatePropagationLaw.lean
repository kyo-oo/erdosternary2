/-
O2GatePropagationLaw.lean — OPERATION 114, seat O2 (wave 20): DOES A HAPPY GATE CLIMB THE THREEFOLD EXPONENT? —
the gate-propagation test, its exact obstruction, the two-scale identification that does hold, and the climb's
survivor tree extended to rows 6 and 7.

Boss's words. "The climb is the PAIR demand — a digit two whose x4-carry is zero or three — which is strictly
stronger than digit-two existence. That is why the climb's floor is exactly eight." (GSTClimbTruthValue.lean L31-33).
"A Happy Gate is a digit-two vertex in GST+ or NULL: `digit(R,p) = 2 and carry(R,p) ∈ {0,3}`." (modules/0035 L151-155).
THE TWO DISPLAYS `4 ^ (3m) = 1 + 9 * Z_m`, `4 ^ (3m + 1) = 4 + 36 * Z_m` (BX1RepunitReductionLaw.lean §1).
THE ODOMETER: "Adding the lifted trit `a * 3^p` to the exponent shifts digit `p+1` of `4^m` by exactly `a`, at every
level `p` and for every trit `a < 3`." (S4OdometerCutLaw.lean L43-47).
THE CELL: `carry4 R p + 4 * digit3 R p = digit3 (4 * R) p + 3 * carry4 R (p+1)` (PFDivisionFCarryGeometryLaw.lean L75).

THE MOVE THAT WAS TESTED. Every `K ≥ 24` is `3K' + j` with `K' ≥ 8`, so a law "a gate of `4^K` at row `r` forces a gate of
`4^(3K+j)` at row `r + c`" for one fixed small `c` would turn the climb into an induction from the kernel base
`8 ≤ K ≤ 30`. The test (exact arithmetic, `K ≤ 20000`, 19 993 exponents with a gate at a row ≥ 3):
  weak form  (SOME gate row of `4^K` propagates)    holds for 96.6 % … 97.2 % of the exponents, for every `j < 3`,
                                                    `c ≤ 3`; first failures at `K = 8` and `K = 9`
  strong form (EVERY gate row propagates)           holds for 0 … 2 of 19 993 exponents
  the weaker demand "a DIGIT TWO, any carry, at row r + c"   holds for 99.85 % … 99.90 % — also not a law
  two-scale form: a gate of `Z_m` at row `p` IS a gate of `4^(3m)` at row `p + 2` (exact, §2); it does NOT give a gate
  of `4^(3m+1)` at row `p + 2` (fails at `m = 3`), and a gate of `4^K` at row `r` does NOT give a gate of `Z_K` at
  row `r - 2` (fails at `K = 9`)
No fixed shift propagates the pair demand. The route is closed by a kernel-decided obstruction, not by a census.

STATUS, STATED PLAINLY. Nothing in this file proves the target, the climb (`four_power_happy_climb`) or residual
termination. What is proved:
  §0 THE CELL AND ITS CLASS LAW (restated from the root modules): a gate of `4^K` at row `q` is a fact about
      `K mod 3^q`; the exponent splits the kernel can evaluate (`4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `4 ^ ρ = 64^(ρ/3) · 4^(ρ%3)`)
  §1 THE OBSTRUCTION (kernel-decided): the gate rows of `4^8` at rows ≥ 3 are exactly 4, 6, 7 and of `4^9` exactly 7;
      for every `j < 3` and `c ≤ 3` a gate of `4^8` fails to propagate (strong form) and at `K = 8` or `K = 9` NO gate
      row propagates (weak form) — the exact obstruction `op114_o2_no_fixed_shift`
  §2 THE TWO-SCALE IDENTIFICATION (the propagation that holds): `carry4 (1 + 9Y) (p+2) = carry4 Y p`, hence a Happy Gate
      of `Z_m` at row `p` IS a Happy Gate of `4^(3m)` at row `p + 2`; the climb on `K ≡ 0 (mod 3)` is exactly the pair
      demand on the repunit state `Z_m` at rows ≥ 1; the overlap law in two-scale form (the digit two survives into the
      second display, the pair does not)
  §3 THE SURVIVOR TREE OF THE CLIMB (the odometer's child law): the three children `κ + a·3^p` of a class share rows
      `0..p` and the carry into row `p+1`; their digits at row `p+1` are `d, d+1, d+2` — exactly ONE child reads digit two,
      and it is a Happy Gate exactly when the shared carry is 0 or 3
  §4 THE CHARTS AT ROWS 5, 6, 7 (kernel-decided): residual 142 (mod 243) → 352 (mod 729) → 874 (mod 2187); gate
      parents 74 of 142 and 182 of 352; the residual thins: 3·142 − 74 = 352, 3·352 − 182 = 874
  §5 THE CLIMB IS ITS RESIDUAL: the climb holds iff every `K ≥ 8` in the 874 classes mod 2187 owns a gate at a row ≥ 7
  §6 THE CHAIN THE PROPAGATION WOULD HAVE CLOSED (conditional): propagation + the kernel base `8 ≤ K ≤ 30` ⟹ the climb
      ⟹ residual termination ⟹ the target; the propagation fails at `K = 8, 9`, so the chain is not closed
Repository mathematics only: ErdosTernary2.lean, GSTCanonicalSevenAxisBridge, GSTU2DEventTransport,
GSTInfiniteFourPowerNavigation, GSTFourPowerDirectResidue, and the lane-passed law files PFDivisionFCarryGeometryLaw,
S4OdometerCutLaw, BX1RepunitReductionLaw, R5InputMapLaw, D4LevelZeroDescentLaw.
Every theorem is preceded by a `-- LABEL:` line: RESTATEMENT of a repository theorem, or NEW (what it combines).
Tactics: exact, apply, refine, intro, obtain, rcases, by_cases, rw, unfold, omega, decide on closed numerals (every
power the kernel evaluates is `4^r` with `r ≤ 80`, `64^q` with `q ≤ 243`, or a product of such). No sorry / admit /
axiom / native_decide / set_option. No Mathlib lemma is used.
-/
import ErdosTernary2
import PFDivisionFCarryGeometryLaw
import S4OdometerCutLaw
import BX1RepunitReductionLaw
import R5InputMapLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GSTInfiniteFourPowerNavigation (four_power_happy_climb)

/-! ## §0 The cell, the class law, the exponent splits -/

/-- A HAPPY GATE OF A NUMBER `R` at row `p`: digit two whose x4-carry is zero or three — the pair demand
(GSTClimbTruthValue.lean L31-32), on any number. -/
-- LABEL: NEW (definition)
def op114_o2_gateN (R p : Nat) : Prop := HappyCell (carry4 R p) (digit3 R p)

/-- A HAPPY GATE OF A POWER at row `p`. -/
-- LABEL: NEW (definition)
def op114_o2_gate (K p : Nat) : Prop := op114_o2_gateN (4 ^ K) p

/-- THE CLIMB AT ONE EXPONENT: a Happy Gate at a row ≥ 3. -/
-- LABEL: NEW (definition)
def op114_o2_climbAt (K : Nat) : Prop := ∃ p : Nat, 3 ≤ p ∧ op114_o2_gate K p

/-- CLIMB-QUIET THROUGH ROW `P`, for a number: no Happy Gate at any row `3..P`. -/
-- LABEL: NEW (definition)
def op114_o2_quietToN (R P : Nat) : Prop := ∀ q : Nat, 3 ≤ q → q ≤ P → ¬ op114_o2_gateN R q

/-- CLIMB-QUIET THROUGH ROW `P`, for a power: the climb's residual through `P`. -/
-- LABEL: NEW (definition)
def op114_o2_quietTo (K P : Nat) : Prop := op114_o2_quietToN (4 ^ K) P

/-- The climb, read cell by cell: `four_power_happy_climb` is exactly "every `K ≥ 8` owns a gate at a row ≥ 3".
LABEL: RESTATEMENT of `GSTInfiniteFourPowerNavigation.four_power_happy_climb` (L141) by definition. -/
-- LABEL: RESTATEMENT of GSTInfiniteFourPowerNavigation.four_power_happy_climb (L141)
theorem op114_o2_climb_iff : four_power_happy_climb ↔ ∀ K : Nat, 8 ≤ K → op114_o2_climbAt K := Iff.rfl
#print axioms op114_o2_climb_iff

/-- `4^(3^p·u) ≡ 1 (mod 3^q)` for every row `1 ≤ q ≤ p + 1`.  LABEL: NEW (from `pow4_scaled_mod_next`,
GSTFourPowerDirectResidue.lean L64). -/
-- LABEL: NEW (GSTFourPowerDirectResidue.pow4_scaled_mod_next L64 + Nat.mod_mod_of_dvd)
theorem op114_o2_four_pow_period_mod (q p u : Nat) (hq : 1 ≤ q ∧ q ≤ p + 1) : 4 ^ (3 ^ p * u) % 3 ^ q = 1 := by
  have h := GSTFourPowerDirectResidue.pow4_scaled_mod_next p u
  have hdvd : 3 ^ q ∣ 3 ^ (p + 1) := Nat.pow_dvd_pow 3 hq.2
  rw [← Nat.mod_mod_of_dvd (4 ^ (3 ^ p * u)) hdvd, h]
  exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide : 1 < 3))
#print axioms op114_o2_four_pow_period_mod

/-- `4^K mod 3^q` is a class fact: for `K = r + 3^p·u` with `1 ≤ q ≤ p + 1` it is `4^r mod 3^q`.  LABEL: NEW. -/
-- LABEL: NEW (op114_o2_four_pow_period_mod)
theorem op114_o2_four_pow_mod_class (K r p u q : Nat) (hq : 1 ≤ q ∧ q ≤ p + 1) (hK : K = r + 3 ^ p * u) :
    4 ^ K % 3 ^ q = 4 ^ r % 3 ^ q := by
  rw [hK, Nat.pow_add, Nat.mul_mod, op114_o2_four_pow_period_mod q p u hq, Nat.mul_one, Nat.mod_mod]
#print axioms op114_o2_four_pow_mod_class

/-- The carry into row `q` of `4^K` is a class fact mod `3^p` for `q ≤ p + 1`.  LABEL: NEW. -/
-- LABEL: NEW (carry4 × op114_o2_four_pow_mod_class)
theorem op114_o2_carry_class (K r p u q : Nat) (hq : 1 ≤ q ∧ q ≤ p) (hK : K = r + 3 ^ p * u) :
    carry4 (4 ^ K) q = carry4 (4 ^ r) q := by
  unfold carry4
  rw [op114_o2_four_pow_mod_class K r p u q ⟨hq.1, by omega⟩ hK]
#print axioms op114_o2_carry_class

/-- Row `q` of `4^K` is a class fact mod `3^p` for `q ≤ p`.
LABEL: RESTATEMENT of `pow4_digit_period` (GSTFourPowerDirectResidue.lean L106). -/
-- LABEL: RESTATEMENT of GSTFourPowerDirectResidue.pow4_digit_period (L106)
theorem op114_o2_digit_class (K r p u q : Nat) (hq : q ≤ p) (hK : K = r + 3 ^ p * u) :
    digit3 (4 ^ K) q = digit3 (4 ^ r) q := by
  have hpow : 3 ^ q * (u * 3 ^ (p - q)) = 3 ^ p * u := by
    rw [← Nat.mul_assoc, Nat.mul_right_comm, ← Nat.pow_add, show q + (p - q) = p from by omega]
  have h := GSTFourPowerDirectResidue.pow4_digit_period q r (u * 3 ^ (p - q))
  rw [hpow] at h
  rw [hK]
  exact h
#print axioms op114_o2_digit_class

/-- **THE CLASS LAW OF A HAPPY GATE.**  A gate of `4^K` at a row `1 ≤ q ≤ p` is decided by the class `K mod 3^p`.
LABEL: RESTATEMENT of N14 `op114_n14_gate_class` (N14WorldtraceLaw.lean L400), from the root modules. -/
-- LABEL: RESTATEMENT of N14 op114_n14_gate_class (L400)
theorem op114_o2_gate_class (K r p u q : Nat) (hq : 1 ≤ q ∧ q ≤ p) (hK : K = r + 3 ^ p * u) :
    op114_o2_gate K q ↔ op114_o2_gate r q := by
  unfold op114_o2_gate op114_o2_gateN
  rw [op114_o2_digit_class K r p u q hq.2 hK, op114_o2_carry_class K r p u q hq hK]
#print axioms op114_o2_gate_class

/-- Climb-quietness through row `P ≤ p` is a class fact mod `3^p`.  LABEL: NEW (the class law on rows `3..P`). -/
-- LABEL: NEW (op114_o2_gate_class on rows 3..P)
theorem op114_o2_quietTo_class (K r p u P : Nat) (hP : P ≤ p) (hK : K = r + 3 ^ p * u) :
    op114_o2_quietTo K P ↔ op114_o2_quietTo r P := by
  constructor
  · intro h q h3 hq hg
    exact h q h3 hq ((op114_o2_gate_class K r p u q ⟨by omega, by omega⟩ hK).2 hg)
  · intro h q h3 hq hg
    exact h q h3 hq ((op114_o2_gate_class K r p u q ⟨by omega, by omega⟩ hK).1 hg)
#print axioms op114_o2_quietTo_class

/-- The carry into row `q ≤ p` of `4^K` is a class fact mod `3^p`.  LABEL: NEW. -/
-- LABEL: NEW (op114_o2_four_pow_mod_class at q ≤ p)
theorem op114_o2_carry_class_low (K r p u q : Nat) (hq : 1 ≤ q ∧ q ≤ p) (hK : K = r + 3 ^ p * u) :
    carry4 (4 ^ K) q = carry4 (4 ^ r) q :=
  op114_o2_carry_class K r p u q hq hK
#print axioms op114_o2_carry_class_low

/-- Climb-quietness is read off the class representative `K mod 3^p`.  LABEL: NEW. -/
-- LABEL: NEW (op114_o2_quietTo_class at u = K / 3^p)
theorem op114_o2_quietTo_mod_iff (K P p : Nat) (hP : P ≤ p) :
    op114_o2_quietTo K P ↔ op114_o2_quietTo (K % 3 ^ p) P :=
  op114_o2_quietTo_class K (K % 3 ^ p) p (K / 3 ^ p) P hP (by
    have hd := Nat.div_add_mod K (3 ^ p)
    omega)
#print axioms op114_o2_quietTo_mod_iff

/-- Climb-quietness is monotone in the row.  LABEL: NEW. -/
-- LABEL: NEW (definitional)
theorem op114_o2_quietToN_mono (R P Q : Nat) (h : op114_o2_quietToN R Q) (hPQ : P ≤ Q) : op114_o2_quietToN R P :=
  fun q h3 hP => h q h3 (by omega)
#print axioms op114_o2_quietToN_mono

/-- Climb-quiet through row `P + 1` means: quiet through row `P` and no gate at row `P + 1`.  LABEL: NEW. -/
-- LABEL: NEW (definitional)
theorem op114_o2_quietToN_succ (R P : Nat) (hP : 3 ≤ P + 1) :
    op114_o2_quietToN R (P + 1) ↔ op114_o2_quietToN R P ∧ ¬ op114_o2_gateN R (P + 1) := by
  constructor
  · intro h
    exact ⟨fun q h3 hq => h q h3 (by omega), h (P + 1) hP (by omega)⟩
  · intro h q h3 hq
    rcases Nat.lt_or_ge q (P + 1) with hlt | hge
    · exact h.1 q h3 (by omega)
    · have hq' : q = P + 1 := by omega
      rw [hq']
      exact h.2
#print axioms op114_o2_quietToN_succ

/-- Climb-quiet through row 5 means: no gate at rows 3, 4, 5.  LABEL: NEW. -/
-- LABEL: NEW (definitional)
theorem op114_o2_quietToN_five (R : Nat) :
    op114_o2_quietToN R 5 ↔ (¬ op114_o2_gateN R 3 ∧ ¬ op114_o2_gateN R 4 ∧ ¬ op114_o2_gateN R 5) := by
  constructor
  · intro h
    exact ⟨h 3 (by omega) (by omega), h 4 (by omega) (by omega), h 5 (by omega) (by omega)⟩
  · intro h q h3 hq
    rcases Nat.lt_or_ge q 4 with hlt | hge
    · have hq3 : q = 3 := by omega
      rw [hq3]
      exact h.1
    · rcases Nat.lt_or_ge q 5 with hlt5 | hge5
      · have hq4 : q = 4 := by omega
        rw [hq4]
        exact h.2.1
      · have hq5 : q = 5 := by omega
        rw [hq5]
        exact h.2.2
#print axioms op114_o2_quietToN_five

/-- Climb-quiet through row 6 means: quiet through row 5 and no gate at row 6.  LABEL: NEW. -/
-- LABEL: NEW (op114_o2_quietToN_succ at P = 5)
theorem op114_o2_quietTo_six (K : Nat) :
    op114_o2_quietTo K 6 ↔ op114_o2_quietTo K 5 ∧ ¬ op114_o2_gate K 6 :=
  op114_o2_quietToN_succ (4 ^ K) 5 (by decide)
#print axioms op114_o2_quietTo_six

/-- Climb-quiet through row 7 means: quiet through row 6 and no gate at row 7.  LABEL: NEW. -/
-- LABEL: NEW (op114_o2_quietToN_succ at P = 6)
theorem op114_o2_quietTo_seven (K : Nat) :
    op114_o2_quietTo K 7 ↔ op114_o2_quietTo K 6 ∧ ¬ op114_o2_gate K 7 :=
  op114_o2_quietToN_succ (4 ^ K) 6 (by decide)
#print axioms op114_o2_quietTo_seven

/-- The five-row quiet conjunction, for any number. -/
-- LABEL: NEW (definition)
def op114_o2_quietN5 (R : Nat) : Prop :=
  ¬ op114_o2_gateN R 3 ∧ ¬ op114_o2_gateN R 4 ∧ ¬ op114_o2_gateN R 5 ∧ ¬ op114_o2_gateN R 6 ∧ ¬ op114_o2_gateN R 7

/-- Quiet through row 7 is the five-row conjunction.  LABEL: NEW. -/
-- LABEL: NEW (op114_o2_quietToN_succ × 2, op114_o2_quietToN_five)
theorem op114_o2_quietToN_seven (R : Nat) : op114_o2_quietToN R 7 ↔ op114_o2_quietN5 R := by
  have h6 : op114_o2_quietToN R 6 ↔ op114_o2_quietToN R 5 ∧ ¬ op114_o2_gateN R 6 := op114_o2_quietToN_succ R 5 (by decide)
  have h7 : op114_o2_quietToN R 7 ↔ op114_o2_quietToN R 6 ∧ ¬ op114_o2_gateN R 7 := op114_o2_quietToN_succ R 6 (by decide)
  rw [h7, h6, op114_o2_quietToN_five]
  unfold op114_o2_quietN5
  constructor
  · intro h
    obtain ⟨⟨⟨h3, h4, h5⟩, h6⟩, h7⟩ := h
    exact ⟨h3, h4, h5, h6, h7⟩
  · intro h
    obtain ⟨h3, h4, h5, h6, h7⟩ := h
    exact ⟨⟨⟨h3, h4, h5⟩, h6⟩, h7⟩
#print axioms op114_o2_quietToN_seven

/-- **THE EXPONENT SPLIT AT 81.**  `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`: the kernel evaluates `64^q` up to `q = 243`.
LABEL: NEW (core arithmetic; `4 ^ 3 = 64`). -/
-- LABEL: NEW (Nat.pow_add, Nat.pow_mul)
theorem op114_o2_four_pow_split81 (ρ k : Nat) : 4 ^ (ρ + 81 * k) = 4 ^ ρ * 64 ^ (27 * k) := by
  have h64 : (4 : Nat) ^ 3 = 64 := by decide
  have he : 3 * (27 * k) = 81 * k := by omega
  rw [Nat.pow_add, ← h64, ← Nat.pow_mul, he]
#print axioms op114_o2_four_pow_split81

/-- **THE EXPONENT SPLIT AT 3.**  `4 ^ ρ = 64^(ρ/3) · 4^(ρ%3)`.  LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (Nat.div_add_mod, Nat.pow_add, Nat.pow_mul)
theorem op114_o2_four_pow_split3 (ρ : Nat) : 4 ^ ρ = 64 ^ (ρ / 3) * 4 ^ (ρ % 3) := by
  have h : 4 ^ (3 * (ρ / 3) + ρ % 3) = 64 ^ (ρ / 3) * 4 ^ (ρ % 3) := by
    rw [Nat.pow_add, Nat.pow_mul]
  have hρ : ρ = 3 * (ρ / 3) + ρ % 3 := by omega
  have h1 : 4 ^ ρ = 4 ^ (3 * (ρ / 3) + ρ % 3) := congrArg (fun n : Nat => 4 ^ n) hρ
  rw [h1]
  exact h
#print axioms op114_o2_four_pow_split3

/-- **THE CHILD SPLIT AT 729.**  `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`: the children of a class mod 729.
LABEL: NEW (core arithmetic; `4 ^ 729 = 64 ^ 243`). -/
-- LABEL: NEW (Nat.pow_add, Nat.pow_mul)
theorem op114_o2_four_pow_child729 (ρ c : Nat) : 4 ^ (ρ + 729 * c) = 4 ^ ρ * (64 ^ 243) ^ c := by
  have h64 : (4 : Nat) ^ 3 = 64 := by decide
  have h729 : (4 : Nat) ^ (3 * 243) = (4 ^ 3) ^ 243 := Nat.pow_mul 4 3 243
  rw [Nat.pow_add, Nat.pow_mul, show (729 : Nat) = 3 * 243 from by decide, h729, h64]
#print axioms op114_o2_four_pow_child729

/-! ## §1 The obstruction: no fixed shift propagates the pair demand (kernel-decided) -/

/-- Above its ternary length a number reads digit zero.  LABEL: NEW. -/
-- LABEL: NEW (core arithmetic)
theorem op114_o2_digit_zero_of_length (T n j : Nat) (hT : T < 3 ^ n) (hj : n ≤ j) : digit3 T j = 0 := by
  have hpow : 3 ^ n ≤ 3 ^ j := Nat.pow_le_pow_of_le (by decide : 1 < 3) hj
  unfold digit3
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hT hpow)]
  try decide
#print axioms op114_o2_digit_zero_of_length

/-- A power owns no gate above its ternary length.  LABEL: NEW. -/
-- LABEL: NEW (op114_o2_digit_zero_of_length)
theorem op114_o2_gate_zero_of_length (K n j : Nat) (hT : 4 ^ K < 3 ^ n) (hj : n ≤ j) : ¬ op114_o2_gate K j := by
  have hz := op114_o2_digit_zero_of_length (4 ^ K) n j hT hj
  unfold op114_o2_gate op114_o2_gateN HappyCell
  rw [hz]
  intro h
  exact absurd h.1 (by decide)
#print axioms op114_o2_gate_zero_of_length

/-- **THE GATE ROWS OF `4^8`.**  At rows ≥ 3 the power `4^8` owns Happy Gates exactly at rows 4, 6, 7 — and nowhere
else (rows ≥ 11 read zero).  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_pow_eight_gate_rows : ∀ r : Nat, 3 ≤ r → (op114_o2_gate 8 r ↔ r = 4 ∨ r = 6 ∨ r = 7) := by
  intro r hr
  rcases Nat.lt_or_ge r 11 with hlt | hge
  · have h : ∀ r < 11, 3 ≤ r → (op114_o2_gate 8 r ↔ r = 4 ∨ r = 6 ∨ r = 7) := by
      unfold op114_o2_gate op114_o2_gateN HappyCell
      decide
    exact h r hlt hr
  · have hz := op114_o2_gate_zero_of_length 8 11 r (by decide : 4 ^ 8 < 3 ^ 11) hge
    constructor
    · intro hg
      exact absurd hg hz
    · intro hcase
      rcases hcase with rfl | rfl | rfl <;> exact absurd hge (by omega)
#print axioms op114_o2_pow_eight_gate_rows

/-- **THE GATE ROWS OF `4^9`.**  At rows ≥ 3 the power `4^9` owns exactly one Happy Gate, at row 7.
LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_pow_nine_gate_rows : ∀ r : Nat, 3 ≤ r → (op114_o2_gate 9 r ↔ r = 7) := by
  intro r hr
  rcases Nat.lt_or_ge r 12 with hlt | hge
  · have h : ∀ r < 12, 3 ≤ r → (op114_o2_gate 9 r ↔ r = 7) := by
      unfold op114_o2_gate op114_o2_gateN HappyCell
      decide
    exact h r hlt hr
  · have hz := op114_o2_gate_zero_of_length 9 12 r (by decide : 4 ^ 9 < 3 ^ 12) hge
    constructor
    · intro hg
      exact absurd hg hz
    · intro hcase
      rcases hcase with rfl
      exact absurd hge (by omega)
#print axioms op114_o2_pow_nine_gate_rows

/-- `4^8` owns a gate at row 4.  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_pow_eight_gate_four : op114_o2_gate 8 4 := by
  unfold op114_o2_gate op114_o2_gateN HappyCell
  decide
#print axioms op114_o2_pow_eight_gate_four

/-- `4^8` owns a gate at row 6.  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_pow_eight_gate_six : op114_o2_gate 8 6 := by
  unfold op114_o2_gate op114_o2_gateN HappyCell
  decide
#print axioms op114_o2_pow_eight_gate_six

/-- `4^8` owns a gate at row 7.  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_pow_eight_gate_seven : op114_o2_gate 8 7 := by
  unfold op114_o2_gate op114_o2_gateN HappyCell
  decide
#print axioms op114_o2_pow_eight_gate_seven

/-- `4^8` climbs (its gate at row 4).  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_pow_eight_climbs : op114_o2_climbAt 8 := ⟨4, by omega, op114_o2_pow_eight_gate_four⟩
#print axioms op114_o2_pow_eight_climbs

/-- `4^9` owns a gate at row 7.  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_pow_nine_gate_seven : op114_o2_gate 9 7 := by
  unfold op114_o2_gate op114_o2_gateN HappyCell
  decide
#print axioms op114_o2_pow_nine_gate_seven

/-- `4^9` climbs (its only gate at a row ≥ 3).  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_pow_nine_climbs : op114_o2_climbAt 9 := ⟨7, by omega, op114_o2_pow_nine_gate_seven⟩
#print axioms op114_o2_pow_nine_climbs

/-- **THE SHIFTED CELLS OF THE CHILDREN OF `4^8`.**  For every `j < 3` and `c ≤ 3`: the gate of `4^8` at row 4 or
its gate at row 6 fails to reappear as a gate of `4^(24+j)` at the shifted row.  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided (12 shifts × 2 rows)
theorem op114_o2_pow_eight_shift_cells (j c : Nat) (hj : j < 3) (hc : c ≤ 3) :
    ¬ op114_o2_gate (24 + j) (4 + c) ∨ ¬ op114_o2_gate (24 + j) (6 + c) := by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hj' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl <;>
    unfold op114_o2_gate op114_o2_gateN HappyCell <;> decide
#print axioms op114_o2_pow_eight_shift_cells

/-- THE STRONG SHIFT `(j, c)`: every gate of `4^K` at a row ≥ 3 reappears as a gate of `4^(3K+j)` at row `r + c`.
 -/
-- LABEL: NEW (definition)
def op114_o2_shift_all (j c : Nat) : Prop :=
  ∀ K r : Nat, 8 ≤ K → 3 ≤ r → op114_o2_gate K r → op114_o2_gate (3 * K + j) (r + c)

/-- **THE STRONG SHIFT FAILS AT `K = 8`** for every `j < 3` and every `c ≤ 3`.  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided (op114_o2_pow_eight_shift_cells)
theorem op114_o2_shift_all_fails (j c : Nat) (hj : j < 3) (hc : c ≤ 3) : ¬ op114_o2_shift_all j c := by
  intro h
  rcases op114_o2_pow_eight_shift_cells j c hj hc with h4 | h6
  · exact h4 (h 8 4 (by omega) (by omega) op114_o2_pow_eight_gate_four)
  · exact h6 (h 8 6 (by omega) (by omega) op114_o2_pow_eight_gate_six)
#print axioms op114_o2_shift_all_fails

/-- THE WEAK SHIFT AT `K`: `4^K` climbs and SOME gate of `4^K` at a row ≥ 3 reappears as a gate of `4^(3K+j)` at
row `r + c`. -/
-- LABEL: NEW (definition)
def op114_o2_shift_at (K j c : Nat) : Prop :=
  op114_o2_climbAt K ∧ ∃ r : Nat, 3 ≤ r ∧ op114_o2_gate K r ∧ op114_o2_gate (3 * K + j) (r + c)

/-- THE WEAK SHIFT `(j, c)`: the weak shift at every `K ≥ 8` — the law an induction would need.
 -/
-- LABEL: NEW (definition)
def op114_o2_shift (j c : Nat) : Prop := ∀ K : Nat, 8 ≤ K → op114_o2_shift_at K j c

/-- At `K = 9` the weak shift fails whenever row `7 + c` of `4^(27+j)` is not a gate (row 7 is the only gate).
LABEL: NEW (op114_o2_pow_nine_gate_rows). -/
-- LABEL: NEW (op114_o2_pow_nine_gate_rows)
theorem op114_o2_not_shift_at_nine (j c : Nat) (h : ¬ op114_o2_gate (27 + j) (7 + c)) : ¬ op114_o2_shift_at 9 j c := by
  intro ⟨hcl, r, hr, hg, hg'⟩
  have h7 : r = 7 := (op114_o2_pow_nine_gate_rows r hr).1 hg
  rw [h7] at hg'
  exact h hg'
#print axioms op114_o2_not_shift_at_nine

/-- At `K = 8` the weak shift fails whenever rows `4 + c`, `6 + c`, `7 + c` of `4^(24+j)` are not gates.
LABEL: NEW (op114_o2_pow_eight_gate_rows). -/
-- LABEL: NEW (op114_o2_pow_eight_gate_rows)
theorem op114_o2_not_shift_at_eight (j c : Nat) (h4 : ¬ op114_o2_gate (24 + j) (4 + c))
    (h6 : ¬ op114_o2_gate (24 + j) (6 + c)) (h7 : ¬ op114_o2_gate (24 + j) (7 + c)) : ¬ op114_o2_shift_at 8 j c := by
  intro ⟨hcl, r, hr, hg, hg'⟩
  rcases (op114_o2_pow_eight_gate_rows r hr).1 hg with rfl | rfl | rfl
  · exact h4 hg'
  · exact h6 hg'
  · exact h7 hg'
#print axioms op114_o2_not_shift_at_eight

/-- **THE EXACT OBSTRUCTION.**  For every `j < 3` and every `c ≤ 3` the weak shift `(j, c)` fails at `K = 8` or at
`K = 9`: a climbing exponent whose gates do not climb to the threefold exponent at the shifted rows.
LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided (the cells of 4^24, 4^25, 4^26 at rows 4..10 and of 4^27, 4^28 at rows 7..10)
theorem op114_o2_no_fixed_shift (j c : Nat) (hj : j < 3) (hc : c ≤ 3) : ¬ op114_o2_shift j c := by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hj' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl
  · exact fun h => op114_o2_not_shift_at_nine 0 0 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 9 (by omega))
  · exact fun h => op114_o2_not_shift_at_eight 0 1 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide)
      (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 8 (by omega))
  · exact fun h => op114_o2_not_shift_at_nine 0 2 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 9 (by omega))
  · exact fun h => op114_o2_not_shift_at_eight 0 3 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide)
      (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 8 (by omega))
  · exact fun h => op114_o2_not_shift_at_nine 1 0 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 9 (by omega))
  · exact fun h => op114_o2_not_shift_at_nine 1 1 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 9 (by omega))
  · exact fun h => op114_o2_not_shift_at_eight 1 2 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide)
      (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 8 (by omega))
  · exact fun h => op114_o2_not_shift_at_nine 1 3 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 9 (by omega))
  · exact fun h => op114_o2_not_shift_at_eight 2 0 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide)
      (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 8 (by omega))
  · exact fun h => op114_o2_not_shift_at_eight 2 1 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide)
      (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 8 (by omega))
  · exact fun h => op114_o2_not_shift_at_eight 2 2 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide)
      (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 8 (by omega))
  · exact fun h => op114_o2_not_shift_at_eight 2 3 (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide)
      (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (by unfold op114_o2_gate op114_o2_gateN HappyCell; decide) (h 8 (by omega))
#print axioms op114_o2_no_fixed_shift

/-! ## §2 The two-scale identification: what does propagate -/

/-- `(1 + 9Y) mod 3^(p+2) = 1 + 9·(Y mod 3^p)`: the low `p + 2` trits of the first display.
LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_o2_mod_one_add_nine (Y p : Nat) : (1 + 9 * Y) % 3 ^ (p + 2) = 1 + 9 * (Y % 3 ^ p) := by
  have hpow : 9 * 3 ^ p = 3 ^ (p + 2) := by
    have h2 : (3 : Nat) ^ 2 = 9 := by decide
    rw [Nat.pow_add, h2, Nat.mul_comm]
  have hlt : Y % 3 ^ p < 3 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have key : 9 * 3 ^ p * (Y / 3 ^ p) + 9 * (Y % 3 ^ p) = 9 * Y := by
    rw [Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod]
  have hsplit : 1 + 9 * Y = 1 + 9 * (Y % 3 ^ p) + 3 ^ (p + 2) * (Y / 3 ^ p) := by
    rw [← hpow, Nat.add_assoc, Nat.add_comm (9 * (Y % 3 ^ p)) (9 * 3 ^ p * (Y / 3 ^ p)), ← key]
  have hsmall : 1 + 9 * (Y % 3 ^ p) < 3 ^ (p + 2) := by
    rw [← hpow]
    omega
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
#print axioms op114_o2_mod_one_add_nine

/-- **THE CARRY IDENTIFICATION OF THE FIRST DISPLAY.**  The carry into row `p + 2` of `1 + 9·Y` is the carry into
row `p` of `Y`: rows ≥ 2 of `1 + 9Y` are the rows of `Y`, digit AND carry.  LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic; the carry analogue of BX1 `op114_bx1_rows_one_add_nine`)
theorem op114_o2_carry_one_add_nine (Y p : Nat) : carry4 (1 + 9 * Y) (p + 2) = carry4 Y p := by
  unfold carry4
  rw [op114_o2_mod_one_add_nine]
  have hpow : 9 * 3 ^ p = 3 ^ (p + 2) := by
    have h2 : (3 : Nat) ^ 2 = 9 := by decide
    rw [Nat.pow_add, h2, Nat.mul_comm]
  have hr : 4 * (Y % 3 ^ p) % 3 ^ p < 3 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hd : 3 ^ p * (4 * (Y % 3 ^ p) / 3 ^ p) + 4 * (Y % 3 ^ p) % 3 ^ p = 4 * (Y % 3 ^ p) :=
    Nat.div_add_mod (4 * (Y % 3 ^ p)) (3 ^ p)
  have hA : 9 * 3 ^ p * (4 * (Y % 3 ^ p) / 3 ^ p) + 9 * (4 * (Y % 3 ^ p) % 3 ^ p) = 36 * (Y % 3 ^ p) := by
    rw [Nat.mul_assoc, ← Nat.mul_add, hd]
    omega
  have hsplit2 : 4 * (1 + 9 * (Y % 3 ^ p)) =
      (4 + 9 * (4 * (Y % 3 ^ p) % 3 ^ p)) + 3 ^ (p + 2) * (4 * (Y % 3 ^ p) / 3 ^ p) := by
    rw [← hpow]
    omega
  have hsmall2 : 4 + 9 * (4 * (Y % 3 ^ p) % 3 ^ p) < 3 ^ (p + 2) := by
    rw [← hpow]
    omega
  rw [hsplit2, Nat.add_mul_div_left _ _ (by omega : 0 < 3 ^ (p + 2)), Nat.div_eq_of_lt hsmall2]
  omega
#print axioms op114_o2_carry_one_add_nine

/-- **THE TWO-SCALE GATE IDENTIFICATION.**  A Happy Gate of the repunit state `Z_m` at row `p` IS a Happy Gate of
`4^(3m)` at row `p + 2` — the pair demand transfers exactly across the first display `4^(3m) = 1 + 9·Z_m`.
LABEL: NEW (BX1 `op114_bx1_display_zero`, `op114_bx1_rows_one_add_nine` × `op114_o2_carry_one_add_nine`). -/
-- LABEL: NEW (BX1 op114_bx1_display_zero L132, op114_bx1_rows_one_add_nine L94 × op114_o2_carry_one_add_nine)
theorem op114_o2_gate_Z_iff (m p : Nat) : op114_o2_gateN (op114_bx1_Z m) p ↔ op114_o2_gate (3 * m) (p + 2) := by
  unfold op114_o2_gate
  rw [op114_bx1_display_zero m]
  unfold op114_o2_gateN HappyCell
  rw [(op114_bx1_rows_one_add_nine (op114_bx1_Z m)).2.2 p, op114_o2_carry_one_add_nine]
#print axioms op114_o2_gate_Z_iff

/-- The digit of the second display at row `p + 2` is the output digit of the cell `(carry4 Z_m p, digit3 Z_m p)`
— PF's horizontal arm on `Y = Z_m`.  LABEL: NEW (PF `op114_pf_cell_horizontal` × BX1 `op114_bx1_rows_one`). -/
-- LABEL: NEW (PF op114_pf_cell_horizontal L69 × BX1 op114_bx1_rows_one L176)
theorem op114_o2_digit_second_display (m p : Nat) :
    digit3 (4 ^ (3 * m + 1)) (p + 2) = (carry4 (op114_bx1_Z m) p + 4 * digit3 (op114_bx1_Z m) p) % 3 := by
  rw [(op114_bx1_rows_one m).2.2 p]
  exact op114_pf_cell_horizontal (op114_bx1_Z m) p
#print axioms op114_o2_digit_second_display

/-- **THE OVERLAP IN TWO-SCALE FORM.**  A Happy Gate of `Z_m` at row `p` is a DIGIT TWO of `4^(3m+1)` at row `p + 2`
(the digit two survives into the second display).  LABEL: RESTATEMENT of N7 `op114_n7_overlap_shared_digit_two`
(N7TwoWaveLaw.lean, from L4940) in the two-scale form, from PF's horizontal arm. -/
-- LABEL: RESTATEMENT of N7 op114_n7_overlap_shared_digit_two (monolith L4940) in two-scale form
theorem op114_o2_overlap_second_display (m p : Nat) (h : op114_o2_gateN (op114_bx1_Z m) p) :
    digit3 (4 ^ (3 * m + 1)) (p + 2) = 2 := by
  rw [op114_o2_digit_second_display]
  unfold op114_o2_gateN HappyCell at h
  rw [h.1]
  rcases h.2 with h | h <;> rw [h] <;> decide
#print axioms op114_o2_overlap_second_display

/-- **THE CLIMB ON THE ZERO SHEET IS THE PAIR DEMAND ON `Z_m`.**  The climb holds for `K ≡ 0 (mod 3)` exactly when
every `Z_m` with `m ≥ 3` owns a Happy Gate at a row ≥ 1.  LABEL: NEW (op114_o2_gate_Z_iff). -/
-- LABEL: NEW (op114_o2_gate_Z_iff)
theorem op114_o2_climb_zero_iff :
    (∀ K : Nat, 8 ≤ K → K % 3 = 0 → op114_o2_climbAt K) ↔
      (∀ m : Nat, 3 ≤ m → ∃ p : Nat, 1 ≤ p ∧ op114_o2_gateN (op114_bx1_Z m) p) := by
  constructor
  · intro h m hm
    obtain ⟨r, hr, hg⟩ := h (3 * m) (by omega) (by omega)
    have hp : r = (r - 2) + 2 := by omega
    rw [hp] at hg
    exact ⟨r - 2, by omega, (op114_o2_gate_Z_iff m (r - 2)).2 hg⟩
  · intro h K hK hmod
    obtain ⟨m, hm⟩ : ∃ m : Nat, K = 3 * m := ⟨K / 3, by omega⟩
    rw [hm] at hK ⊢
    obtain ⟨p, hp, hg⟩ := h m (by omega)
    exact ⟨p + 2, by omega, (op114_o2_gate_Z_iff m p).1 hg⟩
#print axioms op114_o2_climb_zero_iff

/-- **THE TWO-SCALE OBSTRUCTION, FIRST FORM.**  `4^9` owns a gate at row 7, but `Z_9` reads digit 0 (carry 2) at
row 5: a gate of `4^K` at row `r` does not give a gate of `Z_K` at row `r - 2`.  LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_Z_obstruction : op114_o2_gate 9 7 ∧ digit3 (op114_bx1_Z 9) 5 = 0 ∧ carry4 (op114_bx1_Z 9) 5 = 2 := by
  refine ⟨op114_o2_pow_nine_gate_seven, ?_, ?_⟩
  · have h : op114_bx1_Z 9 = 2001599834386887 := by decide
    rw [h]
    decide
  · have h : op114_bx1_Z 9 = 2001599834386887 := by decide
    rw [h]
    decide
#print axioms op114_o2_Z_obstruction

/-- **THE TWO-SCALE OBSTRUCTION, SECOND FORM.**  `Z_3` owns a gate at row 5 (carry 3, digit 2), and `4^10` reads
digit two with carry 1 at row 7: the digit two survives into the second display, the pair does not.
LABEL: NEW, kernel-decided. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_second_display_obstruction :
    op114_o2_gateN (op114_bx1_Z 3) 5 ∧ digit3 (4 ^ 10) 7 = 2 ∧ carry4 (4 ^ 10) 7 = 1 := by
  refine ⟨?_, by decide, by decide⟩
  unfold op114_o2_gateN HappyCell
  have h : op114_bx1_Z 3 = 29127 := by decide
  rw [h]
  decide
#print axioms op114_o2_second_display_obstruction

/-! ## §3 The survivor tree of the climb: the odometer's child law -/

/-- **THE ODOMETER** (S4 L43) in the bridge's digit: adding the trit `a·3^p` to the exponent shifts digit `p + 1`
of the power by `a`.  LABEL: RESTATEMENT of S4 `op114_s4_odometer_law` (L43). -/
-- LABEL: RESTATEMENT of S4 op114_s4_odometer_law (L43)
theorem op114_o2_odometer_digit (p m a : Nat) (ha : a < 3) :
    digit3 (4 ^ (m + a * 3 ^ p)) (p + 1) = (digit3 (4 ^ m) (p + 1) + a) % 3 :=
  op114_s4_odometer_law p m a ha
#print axioms op114_o2_odometer_digit

/-- **THE SHARED CARRY.**  The three children `κ + a·3^p` of a class share the carry into row `p + 1` (it reads
`4^K mod 3^(p+1)`, which the trit does not change).  LABEL: NEW (op114_o2_carry_class). -/
-- LABEL: NEW (op114_o2_carry_class)
theorem op114_o2_child_carry (p m a : Nat) : carry4 (4 ^ (m + a * 3 ^ p)) (p + 1) = carry4 (4 ^ m) (p + 1) := by
  have hK : m + a * 3 ^ p = m + 3 ^ p * a := by rw [Nat.mul_comm]
  rw [hK]
  unfold carry4
  rw [op114_o2_four_pow_mod_class _ m p a (p + 1) ⟨by omega, by omega⟩ rfl]
#print axioms op114_o2_child_carry

/-- The children of a class share its rows `0..p`: a gate at a row `q ≤ p` is a gate of the class.
LABEL: NEW (op114_o2_gate_class). -/
-- LABEL: NEW (op114_o2_gate_class)
theorem op114_o2_child_gate_low (p m a : Nat) (q : Nat) (hq : 1 ≤ q ∧ q ≤ p) :
    op114_o2_gate (m + a * 3 ^ p) q ↔ op114_o2_gate m q := by
  have hK : m + a * 3 ^ p = m + 3 ^ p * a := by rw [Nat.mul_comm]
  rw [hK]
  exact op114_o2_gate_class _ m p a q hq rfl
#print axioms op114_o2_child_gate_low

/-- **THE DIGIT-TWO CHILD.**  Among the three children `κ + a·3^p`, the one with `a = 2 - digit_{p+1}(4^κ)` reads
digit two at row `p + 1`. -/
-- LABEL: NEW (definition)
def op114_o2_two_child (m p : Nat) : Nat := 2 - digit3 (4 ^ m) (p + 1)

/-- Exactly one child reads digit two at row `p + 1`.  LABEL: NEW (the odometer). -/
-- LABEL: NEW (op114_o2_odometer_digit, op114_pf_digit3_lt_three)
theorem op114_o2_child_digit_two (p m a : Nat) (ha : a < 3) :
    digit3 (4 ^ (m + a * 3 ^ p)) (p + 1) = 2 ↔ a = op114_o2_two_child m p := by
  rw [op114_o2_odometer_digit p m a ha]
  have hd := op114_pf_digit3_lt_three (4 ^ m) (p + 1)
  unfold op114_o2_two_child
  omega
#print axioms op114_o2_child_digit_two

/-- **THE CHILD CELL LAW.**  The cell of the child `κ + a·3^p` at row `p + 1` is a Happy Gate exactly when the child
is the digit-two child and the shared carry into row `p + 1` is zero or three.
LABEL: NEW (odometer × shared carry). -/
-- LABEL: NEW (op114_o2_child_digit_two × op114_o2_child_carry)
theorem op114_o2_child_cell (p m a : Nat) (ha : a < 3) :
    op114_o2_gate (m + a * 3 ^ p) (p + 1) ↔
      (a = op114_o2_two_child m p ∧ (carry4 (4 ^ m) (p + 1) = 0 ∨ carry4 (4 ^ m) (p + 1) = 3)) := by
  unfold op114_o2_gate op114_o2_gateN HappyCell
  rw [op114_o2_child_digit_two p m a ha, op114_o2_child_carry]
#print axioms op114_o2_child_cell

/-- **THE CHILD LAW OF THE SURVIVOR TREE.**  A child of a class is climb-quiet through row `p + 1` exactly when the
class is climb-quiet through row `p` AND the child is not the digit-two child of a class whose carry into row `p + 1`
is zero or three.  Hence each residual class keeps two or three residual children — never fewer.
LABEL: NEW (op114_o2_child_gate_low × op114_o2_child_cell). -/
-- LABEL: NEW (op114_o2_child_gate_low × op114_o2_child_cell)
theorem op114_o2_children_quiet (p m a : Nat) (hp : 3 ≤ p) (ha : a < 3) :
    op114_o2_quietTo (m + a * 3 ^ p) (p + 1) ↔
      (op114_o2_quietTo m p ∧
        ¬ (a = op114_o2_two_child m p ∧ (carry4 (4 ^ m) (p + 1) = 0 ∨ carry4 (4 ^ m) (p + 1) = 3))) := by
  have h := op114_o2_quietToN_succ (4 ^ (m + a * 3 ^ p)) p (by omega)
  show op114_o2_quietToN (4 ^ (m + a * 3 ^ p)) (p + 1) ↔ _
  rw [h]
  constructor
  · intro hq
    refine ⟨fun q h3 hq' hg => hq.1 q h3 hq' ((op114_o2_child_gate_low p m a q (by omega)).2 hg), ?_⟩
    intro hcell
    exact hq.2 ((op114_o2_child_cell p m a ha).2 hcell)
  · intro hq
    constructor
    · intro q h3 hq' hg
      exact hq.1 q h3 hq' ((op114_o2_child_gate_low p m a q (by omega)).1 hg)
    · intro hg
      exact hq.2 ((op114_o2_child_cell p m a ha).1 hg)
#print axioms op114_o2_children_quiet

/-- For a residual class the child's quietness through the new row is exactly the absence of a gate at the new row
(the rows below are the parent's quiet rows).  LABEL: NEW (op114_o2_children_quiet). -/
-- LABEL: NEW (op114_o2_children_quiet)
theorem op114_o2_residual_child (p m a : Nat) (hp : 3 ≤ p) (ha : a < 3) (hq : op114_o2_quietTo m p) :
    op114_o2_quietTo (m + a * 3 ^ p) (p + 1) ↔ ¬ op114_o2_gate (m + a * 3 ^ p) (p + 1) := by
  rw [op114_o2_children_quiet p m a hp ha]
  constructor
  · intro h
    intro hcell
    exact h.2 ((op114_o2_child_cell p m a ha).1 hcell)
  · intro h
    exact ⟨hq, fun hcell => h ((op114_o2_child_cell p m a ha).2 hcell)⟩
#print axioms op114_o2_residual_child

/-! ## §4 The charts: the residual at rows 5, 6, 7 (kernel-decided) -/

/-- THE RESIDUAL AT LEVEL FIVE (mod 243), low piece: the classes `r < 81` whose power is climb-quiet through row 5. -/
-- LABEL: NEW (list; the classes mod 243 below 81)
def op114_o2_residual_243_lo : List Nat :=
    [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34,
     35, 36, 37, 39, 40, 43, 44, 47, 49, 50, 59, 60, 62, 63, 64, 65, 67, 69, 74, 75, 80]

/-- The residual at level five, middle piece (classes `81 ≤ r < 162`). -/
-- LABEL: NEW (list; the classes mod 243 in 81..161)
def op114_o2_residual_243_mid : List Nat :=
    [81, 82, 83, 84, 88, 92, 93, 94, 96, 97, 98, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113,
     118, 119, 120, 121, 125, 128, 129, 130, 131, 140, 141, 142, 143, 144, 148, 150, 151, 152, 155, 156,
     158, 159, 161]

/-- The residual at level five, high piece (classes `162 ≤ r < 243`). -/
-- LABEL: NEW (list; the classes mod 243 in 162..242)
def op114_o2_residual_243_hi : List Nat :=
    [165, 166, 167, 168, 169, 171, 172, 173, 177, 178, 183, 184, 186, 188, 189, 190, 191, 192, 193, 194,
     195, 196, 197, 198, 199, 200, 201, 202, 205, 206, 209, 210, 211, 212, 222, 223, 224, 225, 226, 227,
     231, 232, 233, 236, 237, 239, 240, 242]

/-- THE RESIDUAL AT LEVEL FIVE: the 142 classes mod 243 climb-quiet through row 5 (N14's chart, re-decided in §4). -/
-- LABEL: NEW (list; the same classes as N14 `op114_n14_uncovered_243`, re-decided below)
def op114_o2_residual_243 : List Nat :=
  op114_o2_residual_243_lo ++ op114_o2_residual_243_mid ++ op114_o2_residual_243_hi

/-- **THE GATE PARENTS OF ROW 6**: the residual classes mod 243 whose carry into row 6 is zero or three — the
parents whose digit-two child is a Happy Gate at row 6 (74 classes). -/
-- LABEL: NEW (list; kernel-decided by op114_o2_row6_parents_iff)
def op114_o2_row6_parents : List Nat :=
    [0, 1, 2, 3, 12, 13, 15, 17, 22, 23, 24, 26, 27, 28, 30, 32, 39, 40, 49, 60, 62, 63, 74, 80, 88, 92,
     96, 97, 103, 108, 110, 111, 112, 113, 118, 120, 125, 128, 129, 130, 131, 142, 143, 150, 151, 155, 156,
     159, 165, 166, 167, 169, 172, 173, 178, 186, 188, 190, 191, 193, 195, 197, 198, 199, 202, 206, 209,
     212, 222, 225, 227, 231, 237, 242]

/-- The residual at level six (mod 729), range piece 0: the residual classes in `[0, 81)`. -/
-- LABEL: NEW (list; range piece 0 of the residual mod 729)
def op114_o2_residual_729_piece_0 : List Nat :=
    [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39,
     40, 43, 44, 47, 49, 50, 59, 60, 62, 63, 64, 65, 67, 69, 75]

/-- The residual at level six (mod 729), range piece 1: the residual classes in `[81, 162)`. -/
-- LABEL: NEW (list; range piece 1 of the residual mod 729)
def op114_o2_residual_729_piece_1 : List Nat :=
    [81, 82, 83, 84, 88, 92, 93, 94, 96, 97, 98, 102, 103, 104, 105, 107, 108, 109, 119, 120, 121, 125,
     140, 141, 144, 148, 152, 155, 156, 158, 159, 161]

/-- The residual at level six (mod 729), range piece 2: the residual classes in `[162, 243)`. -/
-- LABEL: NEW (list; range piece 2 of the residual mod 729)
def op114_o2_residual_729_piece_2 : List Nat :=
    [165, 166, 167, 168, 171, 177, 183, 184, 186, 188, 189, 190, 191, 192, 193, 194, 196, 197, 198, 199,
     200, 201, 202, 205, 206, 209, 210, 211, 212, 223, 224, 225, 226, 232, 233, 236, 237, 239, 240, 242]

/-- The residual at level six (mod 729), range piece 3: the residual classes in `[243, 324)`. -/
-- LABEL: NEW (list; range piece 3 of the residual mod 729)
def op114_o2_residual_729_piece_3 : List Nat :=
    [243, 244, 245, 246, 247, 248, 249, 250, 252, 253, 254, 259, 260, 265, 266, 267, 272, 273, 274, 275,
     276, 277, 278, 279, 280, 282, 283, 286, 287, 290, 293, 302, 305, 306, 307, 308, 310, 312, 317, 318,
     323]

/-- The residual at level six (mod 729), range piece 4: the residual classes in `[324, 405)`. -/
-- LABEL: NEW (list; range piece 4 of the residual mod 729)
def op114_o2_residual_729_piece_4 : List Nat :=
    [324, 325, 326, 327, 335, 336, 337, 341, 345, 346, 347, 348, 350, 352, 353, 354, 355, 356, 361, 362,
     363, 364, 371, 372, 373, 374, 383, 384, 385, 386, 387, 391, 393, 394, 395, 401, 402, 404]

/-- The residual at level six (mod 729), range piece 5: the residual classes in `[405, 486)`. -/
-- LABEL: NEW (list; range piece 5 of the residual mod 729)
def op114_o2_residual_729_piece_5 : List Nat :=
    [411, 412, 414, 415, 416, 420, 421, 426, 427, 429, 431, 432, 435, 436, 437, 438, 439, 440, 441, 442,
     443, 444, 445, 448, 449, 453, 454, 465, 466, 467, 469, 470, 474, 475, 476, 479, 482, 483]

/-- The residual at level six (mod 729), range piece 6: the residual classes in `[486, 567)`. -/
-- LABEL: NEW (list; range piece 6 of the residual mod 729)
def op114_o2_residual_729_piece_6 : List Nat :=
    [490, 491, 492, 493, 495, 496, 497, 498, 499, 501, 502, 508, 509, 510, 512, 513, 514, 515, 516, 517,
     519, 520, 521, 522, 523, 529, 530, 533, 535, 536, 545, 546, 550, 551, 553, 555, 560, 561, 566]

/-- The residual at level six (mod 729), range piece 7: the residual classes in `[567, 648)`. -/
-- LABEL: NEW (list; range piece 7 of the residual mod 729)
def op114_o2_residual_729_piece_7 : List Nat :=
    [567, 568, 569, 570, 574, 579, 580, 582, 583, 584, 588, 590, 591, 593, 594, 595, 596, 597, 598, 599,
     604, 605, 607, 611, 614, 615, 616, 617, 626, 627, 628, 629, 630, 634, 636, 637, 638, 641, 642, 644,
     647]

/-- The residual at level six (mod 729), range piece 8: the residual classes in `[648, 729)`. -/
-- LABEL: NEW (list; range piece 8 of the residual mod 729)
def op114_o2_residual_729_piece_8 : List Nat :=
    [651, 652, 653, 654, 655, 657, 658, 659, 663, 664, 669, 670, 675, 676, 677, 678, 680, 681, 682, 686,
     687, 691, 695, 696, 697, 698, 708, 709, 710, 711, 712, 713, 717, 718, 719, 722, 723, 725, 726, 728]

/-! The nine range pieces as one function of the range index. -/
/-- The residual at level six (mod 729) by range index `k < 9`: piece `k` holds the classes in `[81k, 81(k+1))`.
-/

-- LABEL: NEW (definition; the nine range pieces)

def op114_o2_residual_729_piece : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37,
39, 40, 43, 44, 47, 49, 50, 59, 60, 62, 63, 64, 65, 67, 69, 75]
  | 1 => [81, 82, 83, 84, 88, 92, 93, 94, 96, 97, 98, 102, 103, 104, 105, 107, 108, 109, 119, 120, 121, 125,
140, 141, 144, 148, 152, 155, 156, 158, 159, 161]
  | 2 => [165, 166, 167, 168, 171, 177, 183, 184, 186, 188, 189, 190, 191, 192, 193, 194, 196, 197, 198,
199, 200, 201, 202, 205, 206, 209, 210, 211, 212, 223, 224, 225, 226, 232, 233, 236, 237, 239, 240,
242]
  | 3 => [243, 244, 245, 246, 247, 248, 249, 250, 252, 253, 254, 259, 260, 265, 266, 267, 272, 273, 274,
275, 276, 277, 278, 279, 280, 282, 283, 286, 287, 290, 293, 302, 305, 306, 307, 308, 310, 312, 317,
318, 323]
  | 4 => [324, 325, 326, 327, 335, 336, 337, 341, 345, 346, 347, 348, 350, 352, 353, 354, 355, 356, 361,
362, 363, 364, 371, 372, 373, 374, 383, 384, 385, 386, 387, 391, 393, 394, 395, 401, 402, 404]
  | 5 => [411, 412, 414, 415, 416, 420, 421, 426, 427, 429, 431, 432, 435, 436, 437, 438, 439, 440, 441,
442, 443, 444, 445, 448, 449, 453, 454, 465, 466, 467, 469, 470, 474, 475, 476, 479, 482, 483]
  | 6 => [490, 491, 492, 493, 495, 496, 497, 498, 499, 501, 502, 508, 509, 510, 512, 513, 514, 515, 516,
517, 519, 520, 521, 522, 523, 529, 530, 533, 535, 536, 545, 546, 550, 551, 553, 555, 560, 561, 566]
  | 7 => [567, 568, 569, 570, 574, 579, 580, 582, 583, 584, 588, 590, 591, 593, 594, 595, 596, 597, 598,
599, 604, 605, 607, 611, 614, 615, 616, 617, 626, 627, 628, 629, 630, 634, 636, 637, 638, 641, 642,
644, 647]
  | 8 => [651, 652, 653, 654, 655, 657, 658, 659, 663, 664, 669, 670, 675, 676, 677, 678, 680, 681, 682,
686, 687, 691, 695, 696, 697, 698, 708, 709, 710, 711, 712, 713, 717, 718, 719, 722, 723, 725, 726,
728]
  | _ => []

/-- **THE GATE PARENTS OF ROW 7** by range index `k < 9`: the residual classes mod 729 in `[81k, 81(k+1))`
whose carry into row 7 is zero or three (182 classes in total).
-/

-- LABEL: NEW (definition; kernel-decided by `op114_o2_row7_parents_iff`)

def op114_o2_row7_parents_piece : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 6, 9, 11, 17, 31, 33, 35, 37, 40, 44, 59, 63, 64, 65, 67, 69, 75]
  | 1 => [81, 82, 84, 93, 102, 103, 104, 107, 119, 120, 121, 141, 144, 148, 152, 158, 159, 161]
  | 2 => [177, 184, 189, 193, 194, 196, 197, 198, 199, 200, 201, 205, 206, 211, 223, 224, 232, 233, 236,
239, 240]
  | 3 => [248, 249, 250, 252, 253, 254, 259, 266, 267, 272, 274, 277, 279, 280, 286, 290, 293, 308, 310,
318, 323]
  | 4 => [324, 326, 327, 337, 341, 345, 348, 350, 352, 354, 356, 362, 372, 373, 383, 385, 386, 387, 391,
394, 395, 401]
  | 5 => [411, 412, 414, 415, 416, 421, 426, 435, 438, 439, 444, 448, 453, 454, 466, 469, 470, 474, 475,
479, 483]
  | 6 => [490, 491, 493, 496, 498, 499, 502, 512, 514, 515, 519, 520, 521, 522, 529, 530, 533, 536, 545,
546, 550, 555]
  | 7 => [568, 569, 579, 580, 582, 584, 590, 591, 594, 595, 607, 626, 627, 641, 647]
  | 8 => [652, 653, 654, 657, 663, 669, 670, 675, 677, 678, 680, 686, 695, 696, 698, 710, 712, 719, 723, 725]
  | _ => []

/-- **THE RESIDUAL AT LEVEL SEVEN** (mod 2187) by the parent's range index `k < 9`: piece `k` holds the
residual classes `r` with `(r mod 729) div 81 = k` — the children `ρ + 729c` of the residual classes `ρ` in
`[81k, 81(k+1))` that stay quiet through row 7 (874 classes in total).
-/

-- LABEL: NEW (definition; kernel-decided by `op114_o2_residual_2187_iff`)

def op114_o2_residual_2187_piece : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16, 17, 26, 27, 28, 29, 31, 32, 34, 35, 36, 39, 40,
43, 44, 47, 49, 50, 60, 62, 63, 64, 65, 67, 69, 75, 729, 730, 731, 732, 733, 734, 736, 738, 739,
740, 741, 742, 744, 745, 755, 756, 757, 758, 761, 762, 763, 765, 766, 768, 772, 773, 776, 778, 779,
788, 789, 791, 792, 793, 794, 796, 798, 804, 1463, 1464, 1465, 1467, 1468, 1470, 1471, 1473, 1474,
1475, 1484, 1485, 1486, 1487, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1497, 1498, 1501, 1505,
1507, 1508, 1517, 1518, 1520]
  | 1 => [81, 82, 83, 88, 92, 93, 94, 96, 97, 98, 102, 103, 104, 105, 108, 109, 119, 120, 121, 125, 140,
141, 144, 155, 156, 158, 159, 161, 812, 813, 817, 821, 822, 823, 825, 826, 827, 834, 836, 837, 838,
848, 849, 850, 854, 869, 870, 877, 881, 884, 885, 887, 888, 890, 1539, 1540, 1541, 1542, 1546,
1550, 1552, 1554, 1555, 1556, 1560, 1561, 1562, 1563, 1565, 1566, 1567, 1583, 1598, 1602, 1606,
1610, 1613, 1614]
  | 2 => [165, 166, 167, 168, 171, 183, 184, 186, 188, 189, 190, 191, 192, 193, 194, 202, 205, 206, 209,
210, 211, 212, 223, 224, 225, 226, 232, 233, 236, 237, 239, 240, 242, 894, 895, 896, 897, 900, 906,
912, 913, 915, 917, 919, 920, 921, 922, 923, 925, 926, 927, 928, 929, 930, 931, 938, 939, 940, 941,
952, 953, 954, 955, 961, 962, 965, 966, 968, 969, 971, 1623, 1624, 1625, 1626, 1629, 1635, 1641,
1644, 1646, 1647, 1648, 1649, 1650, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1663, 1664, 1667,
1668, 1670, 1683, 1684, 1695, 1700]
  | 3 => [243, 244, 245, 246, 247, 248, 249, 250, 260, 265, 266, 267, 272, 273, 275, 276, 278, 279, 280,
282, 283, 286, 287, 302, 305, 306, 307, 310, 312, 317, 318, 323, 972, 973, 974, 975, 976, 981, 982,
983, 988, 989, 994, 995, 996, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1011, 1012, 1016,
1019, 1022, 1031, 1034, 1035, 1036, 1037, 1041, 1046, 1047, 1701, 1702, 1703, 1704, 1705, 1706,
1707, 1708, 1710, 1711, 1712, 1717, 1718, 1723, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1740,
1741, 1744, 1745, 1748, 1751, 1760, 1763, 1764, 1765, 1766, 1768, 1770, 1775, 1781]
  | 4 => [324, 325, 335, 336, 337, 345, 346, 347, 348, 350, 352, 353, 354, 355, 361, 363, 364, 371, 374,
384, 385, 386, 387, 391, 393, 394, 395, 402, 404, 1054, 1055, 1056, 1064, 1065, 1066, 1070, 1075,
1076, 1077, 1081, 1082, 1084, 1085, 1090, 1091, 1092, 1093, 1100, 1101, 1102, 1103, 1112, 1113,
1120, 1122, 1130, 1131, 1133, 1782, 1783, 1784, 1785, 1793, 1794, 1799, 1803, 1804, 1805, 1808,
1811, 1812, 1813, 1814, 1819, 1820, 1821, 1822, 1829, 1830, 1831, 1832, 1841, 1842, 1843, 1844,
1845, 1851, 1852, 1853, 1859, 1860, 1862]
  | 5 => [420, 421, 426, 427, 429, 431, 432, 435, 436, 437, 438, 439, 440, 441, 442, 443, 445, 449, 453,
454, 465, 466, 467, 474, 475, 476, 482, 483, 1140, 1141, 1143, 1144, 1145, 1149, 1150, 1155, 1156,
1158, 1160, 1161, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1177, 1178,
1194, 1196, 1198, 1199, 1205, 1208, 1211, 1212, 1869, 1870, 1872, 1873, 1874, 1878, 1885, 1887,
1889, 1890, 1894, 1895, 1898, 1899, 1900, 1901, 1902, 1903, 1906, 1907, 1911, 1912, 1923, 1924,
1925, 1927, 1928, 1932, 1933, 1934, 1937, 1940]
  | 6 => [490, 491, 492, 495, 496, 497, 501, 502, 508, 509, 510, 513, 514, 515, 516, 517, 519, 520, 521,
522, 523, 533, 535, 536, 545, 546, 550, 551, 553, 555, 560, 561, 566, 1219, 1220, 1221, 1222, 1224,
1225, 1226, 1227, 1228, 1230, 1231, 1237, 1238, 1239, 1241, 1242, 1243, 1244, 1245, 1246, 1248,
1249, 1250, 1251, 1252, 1258, 1259, 1264, 1279, 1280, 1282, 1289, 1290, 1295, 1950, 1951, 1953,
1955, 1956, 1957, 1959, 1966, 1967, 1968, 1970, 1971, 1974, 1975, 1981, 1987, 1988, 1991, 1993,
1994, 2003, 2004, 2009, 2011, 2013, 2018, 2019, 2024]
  | 7 => [567, 568, 569, 570, 574, 579, 580, 582, 583, 584, 588, 590, 591, 593, 594, 595, 596, 597, 598,
599, 604, 605, 607, 611, 614, 615, 616, 617, 626, 627, 628, 629, 630, 634, 636, 637, 638, 642, 644,
1296, 1299, 1303, 1311, 1312, 1317, 1319, 1320, 1322, 1325, 1326, 1327, 1328, 1333, 1334, 1336,
1340, 1343, 1344, 1345, 1346, 1357, 1358, 1359, 1363, 1365, 1366, 1367, 1370, 1371, 1373, 1376,
2025, 2026, 2027, 2028, 2032, 2037, 2038, 2041, 2042, 2046, 2051, 2052, 2053, 2054, 2055, 2056,
2057, 2062, 2063, 2069, 2072, 2073, 2074, 2075, 2084, 2085, 2086, 2087, 2088, 2092, 2094, 2095,
2096, 2099, 2100, 2102, 2105]
  | 8 => [651, 655, 658, 659, 663, 664, 669, 670, 676, 677, 678, 681, 682, 686, 687, 691, 695, 696, 697,
698, 708, 709, 711, 712, 713, 717, 718, 722, 726, 728, 1380, 1381, 1382, 1383, 1384, 1386, 1387,
1388, 1392, 1393, 1398, 1399, 1404, 1405, 1406, 1407, 1409, 1410, 1411, 1416, 1420, 1426, 1427,
1437, 1438, 1439, 1440, 1441, 1442, 1446, 1447, 1448, 1451, 1452, 1454, 1455, 1457, 2109, 2110,
2111, 2112, 2113, 2115, 2116, 2117, 2122, 2133, 2134, 2138, 2139, 2140, 2144, 2145, 2149, 2153,
2154, 2155, 2166, 2167, 2168, 2169, 2171, 2175, 2176, 2177, 2180, 2181, 2183, 2184, 2186]
  | _ => []

/-- Membership of a class mod 243 in the residual at level five. -/
-- LABEL: NEW (definition)
def op114_o2_in_residual_243 (r : Nat) : Prop :=
  r ∈ op114_o2_residual_243

/-- Membership of a class mod 729 in the residual at level six (its range piece). -/
-- LABEL: NEW (definition)
def op114_o2_in_residual_729 (r : Nat) : Prop :=
  r ∈ op114_o2_residual_729_piece (r / 81)

/-- Membership of a class mod 2187 in the residual at level seven (the piece of its parent's range). -/
-- LABEL: NEW (definition)
def op114_o2_in_residual_2187 (r : Nat) : Prop :=
  r ∈ op114_o2_residual_2187_piece ((r % 729) / 81)



/-- Climb-quiet through row 5 for the classes `0..80` of the residual mod 243 (chunk 0 of 3). -/
-- LABEL: NEW, kernel-decided (chunk 0 of 3; RESTATEMENT of N14 `op114_n14_uncovered_243_chunk0` L634)
theorem op114_o2_residual_243_chunk0 : ∀ r < 81, (¬ op114_o2_gateN (4 ^ r) 3 ∧ ¬ op114_o2_gateN (4 ^ r) 4 ∧ ¬ op114_o2_gateN (4 ^ r) 5) ↔ r ∈ op114_o2_residual_243 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_243_chunk0


/-- Climb-quiet through row 5 for the classes `81..161` of the residual mod 243 (chunk 1 of 3). -/
-- LABEL: NEW, kernel-decided (chunk 1 of 3; RESTATEMENT of N14 `op114_n14_uncovered_243_chunk1` L641)
theorem op114_o2_residual_243_chunk1 : ∀ r < 81, (¬ op114_o2_gateN (4 ^ (r + 81)) 3 ∧ ¬ op114_o2_gateN (4 ^ (r + 81)) 4 ∧ ¬ op114_o2_gateN (4 ^ (r + 81)) 5) ↔ r + 81 ∈ op114_o2_residual_243 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_243_chunk1


/-- Climb-quiet through row 5 for the classes `162..242` of the residual mod 243 (chunk 2 of 3). -/
-- LABEL: NEW, kernel-decided (chunk 2 of 3; RESTATEMENT of N14 `op114_n14_uncovered_243_chunk2` L648)
theorem op114_o2_residual_243_chunk2 : ∀ r < 81, (¬ op114_o2_gateN (4 ^ (r + 162)) 3 ∧ ¬ op114_o2_gateN (4 ^ (r + 162)) 4 ∧ ¬ op114_o2_gateN (4 ^ (r + 162)) 5) ↔ r + 162 ∈ op114_o2_residual_243 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_243_chunk2


/-- **THE RESIDUAL AT LEVEL FIVE, EXACT**: a class mod 243 is climb-quiet through row 5 exactly when it is one of the 142 listed. -/
-- LABEL: RESTATEMENT of N14 `op114_n14_uncovered_243_iff` (L655), kernel-decided here in three chunks
theorem op114_o2_residual_243_iff : ∀ r < 243, op114_o2_quietTo r 5 ↔ r ∈ op114_o2_residual_243 := by
  intro r hr
  unfold op114_o2_quietTo
  rw [op114_o2_quietToN_five]
  rcases Nat.lt_or_ge r 81 with h | h
  · exact op114_o2_residual_243_chunk0 r h
  · rcases Nat.lt_or_ge r 162 with h2 | h2
    · have hr' : r = (r - 81) + 81 := by omega
      rw [hr']
      exact op114_o2_residual_243_chunk1 (r - 81) (by omega)
    · have hr' : r = (r - 162) + 162 := by omega
      rw [hr']
      exact op114_o2_residual_243_chunk2 (r - 162) (by omega)

#print axioms op114_o2_residual_243_iff


/-- The residual at level five has 142 classes. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_residual_243_size : op114_o2_residual_243.length = 142 := by
  show (op114_o2_residual_243_lo ++ op114_o2_residual_243_mid ++ op114_o2_residual_243_hi).length = 142
  rw [List.length_append, List.length_append]
  decide

#print axioms op114_o2_residual_243_size


/-- The residual classes mod 243 (piece `lo`) whose carry into row 6 is zero or three. -/
-- LABEL: NEW, kernel-decided (chunk 0 of 3)
theorem op114_o2_row6_parents_chunk0 : ∀ κ ∈ op114_o2_residual_243_lo, (carry4 (4 ^ κ) 6 = 0 ∨ carry4 (4 ^ κ) 6 = 3) ↔ κ ∈ op114_o2_row6_parents := by
  unfold carry4
  decide

#print axioms op114_o2_row6_parents_chunk0


/-- The residual classes mod 243 (piece `mid`) whose carry into row 6 is zero or three. -/
-- LABEL: NEW, kernel-decided (chunk 1 of 3)
theorem op114_o2_row6_parents_chunk1 : ∀ κ ∈ op114_o2_residual_243_mid, (carry4 (4 ^ κ) 6 = 0 ∨ carry4 (4 ^ κ) 6 = 3) ↔ κ ∈ op114_o2_row6_parents := by
  unfold carry4
  decide

#print axioms op114_o2_row6_parents_chunk1


/-- The residual classes mod 243 (piece `hi`) whose carry into row 6 is zero or three. -/
-- LABEL: NEW, kernel-decided (chunk 2 of 3)
theorem op114_o2_row6_parents_chunk2 : ∀ κ ∈ op114_o2_residual_243_hi, (carry4 (4 ^ κ) 6 = 0 ∨ carry4 (4 ^ κ) 6 = 3) ↔ κ ∈ op114_o2_row6_parents := by
  unfold carry4
  decide

#print axioms op114_o2_row6_parents_chunk2


/-- **THE GATE PARENTS OF ROW 6, EXACT**: among the 142 residual classes, the carry into row 6 is zero or three exactly for the 74 listed. -/
-- LABEL: NEW (the three chunks)
theorem op114_o2_row6_parents_iff : ∀ κ ∈ op114_o2_residual_243, (carry4 (4 ^ κ) 6 = 0 ∨ carry4 (4 ^ κ) 6 = 3) ↔ κ ∈ op114_o2_row6_parents := by
  intro κ hκ
  have hκ' : κ ∈ op114_o2_residual_243_lo ++ op114_o2_residual_243_mid ++ op114_o2_residual_243_hi := hκ
  rw [List.mem_append, List.mem_append] at hκ'
  rcases hκ' with (h | h) | h
  · exact op114_o2_row6_parents_chunk0 κ h
  · exact op114_o2_row6_parents_chunk1 κ h
  · exact op114_o2_row6_parents_chunk2 κ h

#print axioms op114_o2_row6_parents_iff


/-- 74 of the 142 residual classes are gate parents of row 6. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_row6_parents_size : op114_o2_row6_parents.length = 74 := by
  decide

#print axioms op114_o2_row6_parents_size



/-- Climb-quiet through row 6 for the classes `0..80` of mod 729 (range chunk 0 of 9). -/
-- LABEL: NEW, kernel-decided (range chunk 0 of 9; the exponent split `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `27k ≤ 216`)
theorem op114_o2_residual_729_chunk0 : ∀ ρ < 81, ((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 0)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 0)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 0)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 0)) 6) ↔ ρ + 81 * 0 ∈ op114_o2_residual_729_piece 0 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_729_chunk0


/-- Climb-quiet through row 6 for the classes `81..161` of mod 729 (range chunk 1 of 9). -/
-- LABEL: NEW, kernel-decided (range chunk 1 of 9; the exponent split `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `27k ≤ 216`)
theorem op114_o2_residual_729_chunk1 : ∀ ρ < 81, ((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 1)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 1)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 1)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 1)) 6) ↔ ρ + 81 * 1 ∈ op114_o2_residual_729_piece 1 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_729_chunk1


/-- Climb-quiet through row 6 for the classes `162..242` of mod 729 (range chunk 2 of 9). -/
-- LABEL: NEW, kernel-decided (range chunk 2 of 9; the exponent split `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `27k ≤ 216`)
theorem op114_o2_residual_729_chunk2 : ∀ ρ < 81, ((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 2)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 2)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 2)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 2)) 6) ↔ ρ + 81 * 2 ∈ op114_o2_residual_729_piece 2 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_729_chunk2


/-- Climb-quiet through row 6 for the classes `243..323` of mod 729 (range chunk 3 of 9). -/
-- LABEL: NEW, kernel-decided (range chunk 3 of 9; the exponent split `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `27k ≤ 216`)
theorem op114_o2_residual_729_chunk3 : ∀ ρ < 81, ((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 3)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 3)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 3)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 3)) 6) ↔ ρ + 81 * 3 ∈ op114_o2_residual_729_piece 3 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_729_chunk3


/-- Climb-quiet through row 6 for the classes `324..404` of mod 729 (range chunk 4 of 9). -/
-- LABEL: NEW, kernel-decided (range chunk 4 of 9; the exponent split `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `27k ≤ 216`)
theorem op114_o2_residual_729_chunk4 : ∀ ρ < 81, ((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 4)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 4)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 4)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 4)) 6) ↔ ρ + 81 * 4 ∈ op114_o2_residual_729_piece 4 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_729_chunk4


/-- Climb-quiet through row 6 for the classes `405..485` of mod 729 (range chunk 5 of 9). -/
-- LABEL: NEW, kernel-decided (range chunk 5 of 9; the exponent split `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `27k ≤ 216`)
theorem op114_o2_residual_729_chunk5 : ∀ ρ < 81, ((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 5)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 5)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 5)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 5)) 6) ↔ ρ + 81 * 5 ∈ op114_o2_residual_729_piece 5 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_729_chunk5


/-- Climb-quiet through row 6 for the classes `486..566` of mod 729 (range chunk 6 of 9). -/
-- LABEL: NEW, kernel-decided (range chunk 6 of 9; the exponent split `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `27k ≤ 216`)
theorem op114_o2_residual_729_chunk6 : ∀ ρ < 81, ((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 6)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 6)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 6)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 6)) 6) ↔ ρ + 81 * 6 ∈ op114_o2_residual_729_piece 6 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_729_chunk6


/-- Climb-quiet through row 6 for the classes `567..647` of mod 729 (range chunk 7 of 9). -/
-- LABEL: NEW, kernel-decided (range chunk 7 of 9; the exponent split `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `27k ≤ 216`)
theorem op114_o2_residual_729_chunk7 : ∀ ρ < 81, ((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 7)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 7)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 7)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 7)) 6) ↔ ρ + 81 * 7 ∈ op114_o2_residual_729_piece 7 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_729_chunk7


/-- Climb-quiet through row 6 for the classes `648..728` of mod 729 (range chunk 8 of 9). -/
-- LABEL: NEW, kernel-decided (range chunk 8 of 9; the exponent split `4 ^ (ρ + 81k) = 4^ρ · 64^(27k)`, `27k ≤ 216`)
theorem op114_o2_residual_729_chunk8 : ∀ ρ < 81, ((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 8)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 8)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 8)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 8)) 6) ↔ ρ + 81 * 8 ∈ op114_o2_residual_729_piece 8 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_729_chunk8


/-- **THE RESIDUAL AT LEVEL SIX, EXACT**: a class mod 729 is climb-quiet through row 6 exactly when it lies in its range piece of the residual (352 classes). -/
-- LABEL: NEW (the nine range chunks × the exponent split at 81)
theorem op114_o2_residual_729_iff : ∀ r < 729, op114_o2_quietTo r 6 ↔ r ∈ op114_o2_residual_729_piece (r / 81) := by
  intro r hr
  obtain ⟨ρ, k, hρ, hk, rfl⟩ : ∃ ρ k, ρ < 81 ∧ k < 9 ∧ r = ρ + 81 * k :=
    ⟨r % 81, r / 81, Nat.mod_lt r (by decide), by omega, by omega⟩
  have hdiv : (ρ + 81 * k) / 81 = k := by omega
  rw [hdiv, op114_o2_quietTo_six]
  unfold op114_o2_quietTo op114_o2_gate
  rw [op114_o2_quietToN_five, op114_o2_four_pow_split81 ρ k]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact op114_o2_residual_729_chunk0 ρ hρ
  · exact op114_o2_residual_729_chunk1 ρ hρ
  · exact op114_o2_residual_729_chunk2 ρ hρ
  · exact op114_o2_residual_729_chunk3 ρ hρ
  · exact op114_o2_residual_729_chunk4 ρ hρ
  · exact op114_o2_residual_729_chunk5 ρ hρ
  · exact op114_o2_residual_729_chunk6 ρ hρ
  · exact op114_o2_residual_729_chunk7 ρ hρ
  · exact op114_o2_residual_729_chunk8 ρ hρ

#print axioms op114_o2_residual_729_iff


/-- The residual at level six has 352 classes (3·142 − 74). -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_residual_729_size : (op114_o2_residual_729_piece 0).length + (op114_o2_residual_729_piece 1).length + (op114_o2_residual_729_piece 2).length + (op114_o2_residual_729_piece 3).length + (op114_o2_residual_729_piece 4).length + (op114_o2_residual_729_piece 5).length + (op114_o2_residual_729_piece 6).length + (op114_o2_residual_729_piece 7).length + (op114_o2_residual_729_piece 8).length = 352 := by
  decide

#print axioms op114_o2_residual_729_size



/-- The classes `0..80` that are climb-quiet through row 6 AND read carry zero or three into row 7. -/
-- LABEL: NEW, kernel-decided (range chunk 0 of 9)
theorem op114_o2_row7_parents_chunk0 : ∀ ρ < 81,
    (((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 0)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 0)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 0)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 0)) 6) ∧
      (carry4 (4 ^ ρ * 64 ^ (27 * 0)) 7 = 0 ∨ carry4 (4 ^ ρ * 64 ^ (27 * 0)) 7 = 3)) ↔ ρ + 81 * 0 ∈ op114_o2_row7_parents_piece 0 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_row7_parents_chunk0


/-- Climb-quiet through row 7 for the three children of every class `0..80` of mod 729. -/
-- LABEL: NEW, kernel-decided (range chunk 0 of 9 × the three children; the child split `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`)
theorem op114_o2_residual_2187_chunk0 : ∀ ρ ∈ List.range 81, ∀ c < 3,
    op114_o2_quietN5 ((4 ^ ρ * 64 ^ (27 * 0)) * (64 ^ 243) ^ c) ↔
      ρ + 81 * 0 + 729 * c ∈ op114_o2_residual_2187_piece 0 := by
  unfold op114_o2_quietN5 op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_2187_chunk0


/-- The classes `81..161` that are climb-quiet through row 6 AND read carry zero or three into row 7. -/
-- LABEL: NEW, kernel-decided (range chunk 1 of 9)
theorem op114_o2_row7_parents_chunk1 : ∀ ρ < 81,
    (((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 1)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 1)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 1)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 1)) 6) ∧
      (carry4 (4 ^ ρ * 64 ^ (27 * 1)) 7 = 0 ∨ carry4 (4 ^ ρ * 64 ^ (27 * 1)) 7 = 3)) ↔ ρ + 81 * 1 ∈ op114_o2_row7_parents_piece 1 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_row7_parents_chunk1


/-- Climb-quiet through row 7 for the three children of every class `81..161` of mod 729. -/
-- LABEL: NEW, kernel-decided (range chunk 1 of 9 × the three children; the child split `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`)
theorem op114_o2_residual_2187_chunk1 : ∀ ρ ∈ List.range 81, ∀ c < 3,
    op114_o2_quietN5 ((4 ^ ρ * 64 ^ (27 * 1)) * (64 ^ 243) ^ c) ↔
      ρ + 81 * 1 + 729 * c ∈ op114_o2_residual_2187_piece 1 := by
  unfold op114_o2_quietN5 op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_2187_chunk1


/-- The classes `162..242` that are climb-quiet through row 6 AND read carry zero or three into row 7. -/
-- LABEL: NEW, kernel-decided (range chunk 2 of 9)
theorem op114_o2_row7_parents_chunk2 : ∀ ρ < 81,
    (((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 2)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 2)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 2)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 2)) 6) ∧
      (carry4 (4 ^ ρ * 64 ^ (27 * 2)) 7 = 0 ∨ carry4 (4 ^ ρ * 64 ^ (27 * 2)) 7 = 3)) ↔ ρ + 81 * 2 ∈ op114_o2_row7_parents_piece 2 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_row7_parents_chunk2


/-- Climb-quiet through row 7 for the three children of every class `162..242` of mod 729. -/
-- LABEL: NEW, kernel-decided (range chunk 2 of 9 × the three children; the child split `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`)
theorem op114_o2_residual_2187_chunk2 : ∀ ρ ∈ List.range 81, ∀ c < 3,
    op114_o2_quietN5 ((4 ^ ρ * 64 ^ (27 * 2)) * (64 ^ 243) ^ c) ↔
      ρ + 81 * 2 + 729 * c ∈ op114_o2_residual_2187_piece 2 := by
  unfold op114_o2_quietN5 op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_2187_chunk2


/-- The classes `243..323` that are climb-quiet through row 6 AND read carry zero or three into row 7. -/
-- LABEL: NEW, kernel-decided (range chunk 3 of 9)
theorem op114_o2_row7_parents_chunk3 : ∀ ρ < 81,
    (((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 3)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 3)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 3)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 3)) 6) ∧
      (carry4 (4 ^ ρ * 64 ^ (27 * 3)) 7 = 0 ∨ carry4 (4 ^ ρ * 64 ^ (27 * 3)) 7 = 3)) ↔ ρ + 81 * 3 ∈ op114_o2_row7_parents_piece 3 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_row7_parents_chunk3


/-- Climb-quiet through row 7 for the three children of every class `243..323` of mod 729. -/
-- LABEL: NEW, kernel-decided (range chunk 3 of 9 × the three children; the child split `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`)
theorem op114_o2_residual_2187_chunk3 : ∀ ρ ∈ List.range 81, ∀ c < 3,
    op114_o2_quietN5 ((4 ^ ρ * 64 ^ (27 * 3)) * (64 ^ 243) ^ c) ↔
      ρ + 81 * 3 + 729 * c ∈ op114_o2_residual_2187_piece 3 := by
  unfold op114_o2_quietN5 op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_2187_chunk3


/-- The classes `324..404` that are climb-quiet through row 6 AND read carry zero or three into row 7. -/
-- LABEL: NEW, kernel-decided (range chunk 4 of 9)
theorem op114_o2_row7_parents_chunk4 : ∀ ρ < 81,
    (((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 4)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 4)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 4)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 4)) 6) ∧
      (carry4 (4 ^ ρ * 64 ^ (27 * 4)) 7 = 0 ∨ carry4 (4 ^ ρ * 64 ^ (27 * 4)) 7 = 3)) ↔ ρ + 81 * 4 ∈ op114_o2_row7_parents_piece 4 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_row7_parents_chunk4


/-- Climb-quiet through row 7 for the three children of every class `324..404` of mod 729. -/
-- LABEL: NEW, kernel-decided (range chunk 4 of 9 × the three children; the child split `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`)
theorem op114_o2_residual_2187_chunk4 : ∀ ρ ∈ List.range 81, ∀ c < 3,
    op114_o2_quietN5 ((4 ^ ρ * 64 ^ (27 * 4)) * (64 ^ 243) ^ c) ↔
      ρ + 81 * 4 + 729 * c ∈ op114_o2_residual_2187_piece 4 := by
  unfold op114_o2_quietN5 op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_2187_chunk4


/-- The classes `405..485` that are climb-quiet through row 6 AND read carry zero or three into row 7. -/
-- LABEL: NEW, kernel-decided (range chunk 5 of 9)
theorem op114_o2_row7_parents_chunk5 : ∀ ρ < 81,
    (((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 5)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 5)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 5)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 5)) 6) ∧
      (carry4 (4 ^ ρ * 64 ^ (27 * 5)) 7 = 0 ∨ carry4 (4 ^ ρ * 64 ^ (27 * 5)) 7 = 3)) ↔ ρ + 81 * 5 ∈ op114_o2_row7_parents_piece 5 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_row7_parents_chunk5


/-- Climb-quiet through row 7 for the three children of every class `405..485` of mod 729. -/
-- LABEL: NEW, kernel-decided (range chunk 5 of 9 × the three children; the child split `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`)
theorem op114_o2_residual_2187_chunk5 : ∀ ρ ∈ List.range 81, ∀ c < 3,
    op114_o2_quietN5 ((4 ^ ρ * 64 ^ (27 * 5)) * (64 ^ 243) ^ c) ↔
      ρ + 81 * 5 + 729 * c ∈ op114_o2_residual_2187_piece 5 := by
  unfold op114_o2_quietN5 op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_2187_chunk5


/-- The classes `486..566` that are climb-quiet through row 6 AND read carry zero or three into row 7. -/
-- LABEL: NEW, kernel-decided (range chunk 6 of 9)
theorem op114_o2_row7_parents_chunk6 : ∀ ρ < 81,
    (((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 6)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 6)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 6)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 6)) 6) ∧
      (carry4 (4 ^ ρ * 64 ^ (27 * 6)) 7 = 0 ∨ carry4 (4 ^ ρ * 64 ^ (27 * 6)) 7 = 3)) ↔ ρ + 81 * 6 ∈ op114_o2_row7_parents_piece 6 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_row7_parents_chunk6


/-- Climb-quiet through row 7 for the three children of every class `486..566` of mod 729. -/
-- LABEL: NEW, kernel-decided (range chunk 6 of 9 × the three children; the child split `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`)
theorem op114_o2_residual_2187_chunk6 : ∀ ρ ∈ List.range 81, ∀ c < 3,
    op114_o2_quietN5 ((4 ^ ρ * 64 ^ (27 * 6)) * (64 ^ 243) ^ c) ↔
      ρ + 81 * 6 + 729 * c ∈ op114_o2_residual_2187_piece 6 := by
  unfold op114_o2_quietN5 op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_2187_chunk6


/-- The classes `567..647` that are climb-quiet through row 6 AND read carry zero or three into row 7. -/
-- LABEL: NEW, kernel-decided (range chunk 7 of 9)
theorem op114_o2_row7_parents_chunk7 : ∀ ρ < 81,
    (((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 7)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 7)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 7)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 7)) 6) ∧
      (carry4 (4 ^ ρ * 64 ^ (27 * 7)) 7 = 0 ∨ carry4 (4 ^ ρ * 64 ^ (27 * 7)) 7 = 3)) ↔ ρ + 81 * 7 ∈ op114_o2_row7_parents_piece 7 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_row7_parents_chunk7


/-- Climb-quiet through row 7 for the three children of every class `567..647` of mod 729. -/
-- LABEL: NEW, kernel-decided (range chunk 7 of 9 × the three children; the child split `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`)
theorem op114_o2_residual_2187_chunk7 : ∀ ρ ∈ List.range 81, ∀ c < 3,
    op114_o2_quietN5 ((4 ^ ρ * 64 ^ (27 * 7)) * (64 ^ 243) ^ c) ↔
      ρ + 81 * 7 + 729 * c ∈ op114_o2_residual_2187_piece 7 := by
  unfold op114_o2_quietN5 op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_2187_chunk7


/-- The classes `648..728` that are climb-quiet through row 6 AND read carry zero or three into row 7. -/
-- LABEL: NEW, kernel-decided (range chunk 8 of 9)
theorem op114_o2_row7_parents_chunk8 : ∀ ρ < 81,
    (((¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 8)) 3 ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 8)) 4 ∧
      ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 8)) 5) ∧ ¬ op114_o2_gateN (4 ^ ρ * 64 ^ (27 * 8)) 6) ∧
      (carry4 (4 ^ ρ * 64 ^ (27 * 8)) 7 = 0 ∨ carry4 (4 ^ ρ * 64 ^ (27 * 8)) 7 = 3)) ↔ ρ + 81 * 8 ∈ op114_o2_row7_parents_piece 8 := by
  unfold op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_row7_parents_chunk8


/-- Climb-quiet through row 7 for the three children of every class `648..728` of mod 729. -/
-- LABEL: NEW, kernel-decided (range chunk 8 of 9 × the three children; the child split `4 ^ (ρ + 729c) = 4^ρ · (64^243)^c`)
theorem op114_o2_residual_2187_chunk8 : ∀ ρ ∈ List.range 81, ∀ c < 3,
    op114_o2_quietN5 ((4 ^ ρ * 64 ^ (27 * 8)) * (64 ^ 243) ^ c) ↔
      ρ + 81 * 8 + 729 * c ∈ op114_o2_residual_2187_piece 8 := by
  unfold op114_o2_quietN5 op114_o2_gateN HappyCell
  decide

#print axioms op114_o2_residual_2187_chunk8


/-- **THE GATE PARENTS OF ROW 7, EXACT**: among the residual classes mod 729, the carry into row 7 is zero or three exactly for the 182 listed. -/
-- LABEL: NEW (the nine range chunks)
theorem op114_o2_row7_parents_iff : ∀ ρ : Nat, ρ < 729 → op114_o2_quietTo ρ 6 →
    ((carry4 (4 ^ ρ) 7 = 0 ∨ carry4 (4 ^ ρ) 7 = 3) ↔ ρ ∈ op114_o2_row7_parents_piece (ρ / 81)) := by
  intro ρ hρ hq
  obtain ⟨ρ', k, hρ', hk, rfl⟩ : ∃ ρ' k, ρ' < 81 ∧ k < 9 ∧ ρ = ρ' + 81 * k :=
    ⟨ρ % 81, ρ / 81, Nat.mod_lt ρ (by decide), by omega, by omega⟩
  have hdiv : (ρ' + 81 * k) / 81 = k := by omega
  rw [hdiv, op114_o2_four_pow_split81 ρ' k]
  have hq5 := (op114_o2_quietTo_six (ρ' + 81 * k)).1 hq
  have hq4 := (op114_o2_quietToN_five (4 ^ (ρ' + 81 * k))).1 hq5.1
  have hq' : (¬ op114_o2_gateN (4 ^ (ρ' + 81 * k)) 3 ∧ ¬ op114_o2_gateN (4 ^ (ρ' + 81 * k)) 4 ∧
      ¬ op114_o2_gateN (4 ^ (ρ' + 81 * k)) 5) ∧ ¬ op114_o2_gateN (4 ^ (ρ' + 81 * k)) 6 :=
    ⟨⟨hq4.1, hq4.2.1, hq4.2.2⟩, hq5.2⟩
  rw [op114_o2_four_pow_split81 ρ' k] at hq'
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · constructor
    · intro hcar
      exact (op114_o2_row7_parents_chunk0 ρ' hρ').1 ⟨hq', hcar⟩
    · intro hmem
      exact ((op114_o2_row7_parents_chunk0 ρ' hρ').2 hmem).2
  · constructor
    · intro hcar
      exact (op114_o2_row7_parents_chunk1 ρ' hρ').1 ⟨hq', hcar⟩
    · intro hmem
      exact ((op114_o2_row7_parents_chunk1 ρ' hρ').2 hmem).2
  · constructor
    · intro hcar
      exact (op114_o2_row7_parents_chunk2 ρ' hρ').1 ⟨hq', hcar⟩
    · intro hmem
      exact ((op114_o2_row7_parents_chunk2 ρ' hρ').2 hmem).2
  · constructor
    · intro hcar
      exact (op114_o2_row7_parents_chunk3 ρ' hρ').1 ⟨hq', hcar⟩
    · intro hmem
      exact ((op114_o2_row7_parents_chunk3 ρ' hρ').2 hmem).2
  · constructor
    · intro hcar
      exact (op114_o2_row7_parents_chunk4 ρ' hρ').1 ⟨hq', hcar⟩
    · intro hmem
      exact ((op114_o2_row7_parents_chunk4 ρ' hρ').2 hmem).2
  · constructor
    · intro hcar
      exact (op114_o2_row7_parents_chunk5 ρ' hρ').1 ⟨hq', hcar⟩
    · intro hmem
      exact ((op114_o2_row7_parents_chunk5 ρ' hρ').2 hmem).2
  · constructor
    · intro hcar
      exact (op114_o2_row7_parents_chunk6 ρ' hρ').1 ⟨hq', hcar⟩
    · intro hmem
      exact ((op114_o2_row7_parents_chunk6 ρ' hρ').2 hmem).2
  · constructor
    · intro hcar
      exact (op114_o2_row7_parents_chunk7 ρ' hρ').1 ⟨hq', hcar⟩
    · intro hmem
      exact ((op114_o2_row7_parents_chunk7 ρ' hρ').2 hmem).2
  · constructor
    · intro hcar
      exact (op114_o2_row7_parents_chunk8 ρ' hρ').1 ⟨hq', hcar⟩
    · intro hmem
      exact ((op114_o2_row7_parents_chunk8 ρ' hρ').2 hmem).2

#print axioms op114_o2_row7_parents_iff


/-- **THE RESIDUAL AT LEVEL SEVEN, EXACT**: a class mod 2187 is climb-quiet through row 7 exactly when it lies in its piece of the residual (874 classes). -/
-- LABEL: NEW (the nine range chunks × the child split at 729)
theorem op114_o2_residual_2187_iff : ∀ r < 2187, op114_o2_quietTo r 7 ↔ op114_o2_in_residual_2187 r := by
  intro r hr
  obtain ⟨ρ, c, hρ, hc, rfl⟩ : ∃ ρ c, ρ < 729 ∧ c < 3 ∧ r = ρ + 729 * c :=
    ⟨r % 729, r / 729, Nat.mod_lt r (by decide), by omega, by omega⟩
  obtain ⟨ρ', k, hρ', hk, rfl⟩ : ∃ ρ' k, ρ' < 81 ∧ k < 9 ∧ ρ = ρ' + 81 * k :=
    ⟨ρ % 81, ρ / 81, Nat.mod_lt ρ (by decide), by omega, by omega⟩
  unfold op114_o2_in_residual_2187
  have hm : (ρ' + 81 * k + 729 * c) % 729 = ρ' + 81 * k := by omega
  have hd : (ρ' + 81 * k) / 81 = k := by omega
  rw [hm, hd]
  unfold op114_o2_quietTo
  rw [op114_o2_quietToN_seven, op114_o2_four_pow_child729 (ρ' + 81 * k) c, op114_o2_four_pow_split81 ρ' k]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact op114_o2_residual_2187_chunk0 ρ' (List.mem_range.mpr hρ') c hc
  · exact op114_o2_residual_2187_chunk1 ρ' (List.mem_range.mpr hρ') c hc
  · exact op114_o2_residual_2187_chunk2 ρ' (List.mem_range.mpr hρ') c hc
  · exact op114_o2_residual_2187_chunk3 ρ' (List.mem_range.mpr hρ') c hc
  · exact op114_o2_residual_2187_chunk4 ρ' (List.mem_range.mpr hρ') c hc
  · exact op114_o2_residual_2187_chunk5 ρ' (List.mem_range.mpr hρ') c hc
  · exact op114_o2_residual_2187_chunk6 ρ' (List.mem_range.mpr hρ') c hc
  · exact op114_o2_residual_2187_chunk7 ρ' (List.mem_range.mpr hρ') c hc
  · exact op114_o2_residual_2187_chunk8 ρ' (List.mem_range.mpr hρ') c hc

#print axioms op114_o2_residual_2187_iff


/-- 182 of the 352 residual classes mod 729 are gate parents of row 7. -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_row7_parents_size : (op114_o2_row7_parents_piece 0).length + (op114_o2_row7_parents_piece 1).length + (op114_o2_row7_parents_piece 2).length + (op114_o2_row7_parents_piece 3).length + (op114_o2_row7_parents_piece 4).length + (op114_o2_row7_parents_piece 5).length + (op114_o2_row7_parents_piece 6).length + (op114_o2_row7_parents_piece 7).length + (op114_o2_row7_parents_piece 8).length = 182 := by
  decide

#print axioms op114_o2_row7_parents_size


/-- The residual at level seven has 874 classes (3·352 − 182). -/
-- LABEL: NEW, kernel-decided
theorem op114_o2_residual_2187_size : (op114_o2_residual_2187_piece 0).length + (op114_o2_residual_2187_piece 1).length + (op114_o2_residual_2187_piece 2).length + (op114_o2_residual_2187_piece 3).length + (op114_o2_residual_2187_piece 4).length + (op114_o2_residual_2187_piece 5).length + (op114_o2_residual_2187_piece 6).length + (op114_o2_residual_2187_piece 7).length + (op114_o2_residual_2187_piece 8).length = 874 := by
  decide

#print axioms op114_o2_residual_2187_size



/-! ## §5 The climb is its residual -/

/-- **WHICH CLASSES MOD 729 GET A GATE AT ROW 6 FROM THEIR PARENT**: the child `κ + 243a` of a class mod 243 is climb-quiet through row 6 exactly when `κ` is quiet through row 5 and the child is not the digit-two child of a parent with carry zero or three into row 6. -/
-- LABEL: NEW (the child law at level 5; `3 ^ 5 = 243`)
theorem op114_o2_children_quiet_six : ∀ κ a : Nat, a < 3 →
    (op114_o2_quietTo (κ + a * 243) 6 ↔
      (op114_o2_quietTo κ 5 ∧
        ¬ (a = op114_o2_two_child κ 5 ∧ (carry4 (4 ^ κ) 6 = 0 ∨ carry4 (4 ^ κ) 6 = 3)))) := by
  intro κ a ha
  have h := op114_o2_children_quiet 5 κ a (by omega) ha
  rw [show (3 : Nat) ^ 5 = 243 from by decide] at h
  exact h

#print axioms op114_o2_children_quiet_six


/-- **WHICH CLASSES MOD 2187 GET A GATE AT ROW 7**: the same law one level up. -/
-- LABEL: NEW (the child law at level 6; `3 ^ 6 = 729`)
theorem op114_o2_children_quiet_seven : ∀ ρ c : Nat, c < 3 →
    (op114_o2_quietTo (ρ + c * 729) 7 ↔
      (op114_o2_quietTo ρ 6 ∧
        ¬ (c = op114_o2_two_child ρ 6 ∧ (carry4 (4 ^ ρ) 7 = 0 ∨ carry4 (4 ^ ρ) 7 = 3)))) := by
  intro ρ c hc
  have h := op114_o2_children_quiet 6 ρ c (by omega) hc
  rw [show (3 : Nat) ^ 6 = 729 from by decide] at h
  exact h

#print axioms op114_o2_children_quiet_seven


/-- **THE SURVIVOR TREE AT ROW 6**: the residual mod 729 is described by the row-5 structure of the parent class — the parent must be residual, and the digit-two child is removed exactly for the gate parents. -/
-- LABEL: NEW (op114_o2_children_quiet_six on the decomposition `r = r % 243 + 243·(r / 243)`)
theorem op114_o2_residual_729_structure : ∀ r < 729,
    op114_o2_quietTo r 6 ↔ (op114_o2_quietTo (r % 243) 5 ∧
      (r / 243 ≠ op114_o2_two_child (r % 243) 5 ∨
        ¬ (carry4 (4 ^ (r % 243)) 6 = 0 ∨ carry4 (4 ^ (r % 243)) 6 = 3))) := by
  intro r hr
  obtain ⟨κ, a, hκ, ha, rfl⟩ : ∃ κ a, κ < 243 ∧ a < 3 ∧ r = κ + a * 243 :=
    ⟨r % 243, r / 243, Nat.mod_lt r (by decide), by omega, by omega⟩
  have hm : (κ + a * 243) % 243 = κ := by omega
  have hd : (κ + a * 243) / 243 = a := by omega
  rw [hm, hd, op114_o2_children_quiet_six κ a ha]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases hc : a = op114_o2_two_child κ 5
    · exact Or.inr (fun hcar => h2 ⟨hc, hcar⟩)
    · exact Or.inl hc
  · intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro ⟨hc, hcar⟩
    rcases h2 with h | h
    · exact h hc
    · exact h hcar

#print axioms op114_o2_residual_729_structure


/-- **THE SURVIVOR TREE AT ROW 7**, by the row-6 structure of the parent class. -/
-- LABEL: NEW (op114_o2_children_quiet_seven on the decomposition `r = r % 729 + 729·(r / 729)`)
theorem op114_o2_residual_2187_structure : ∀ r < 2187,
    op114_o2_quietTo r 7 ↔ (op114_o2_quietTo (r % 729) 6 ∧
      (r / 729 ≠ op114_o2_two_child (r % 729) 6 ∨
        ¬ (carry4 (4 ^ (r % 729)) 7 = 0 ∨ carry4 (4 ^ (r % 729)) 7 = 3))) := by
  intro r hr
  obtain ⟨ρ, c, hρ, hc, rfl⟩ : ∃ ρ c, ρ < 729 ∧ c < 3 ∧ r = ρ + c * 729 :=
    ⟨r % 729, r / 729, Nat.mod_lt r (by decide), by omega, by omega⟩
  have hm : (ρ + c * 729) % 729 = ρ := by omega
  have hd : (ρ + c * 729) / 729 = c := by omega
  rw [hm, hd, op114_o2_children_quiet_seven ρ c hc]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases hc' : c = op114_o2_two_child ρ 6
    · exact Or.inr (fun hcar => h2 ⟨hc', hcar⟩)
    · exact Or.inl hc'
  · intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro ⟨hc', hcar⟩
    rcases h2 with h | h
    · exact h hc'
    · exact h hcar

#print axioms op114_o2_residual_2187_structure


/-- **THE RESIDUAL THINS, IT DOES NOT DOUBLE**: 142 → 352 → 874; each residual class keeps two children, or three when its carry into the new row is one or two (3·142 − 74 = 352, 3·352 − 182 = 874). -/
-- LABEL: NEW (the four kernel-decided sizes)
theorem op114_o2_residual_thins : ((op114_o2_residual_729_piece 0).length + (op114_o2_residual_729_piece 1).length + (op114_o2_residual_729_piece 2).length + (op114_o2_residual_729_piece 3).length + (op114_o2_residual_729_piece 4).length + (op114_o2_residual_729_piece 5).length + (op114_o2_residual_729_piece 6).length + (op114_o2_residual_729_piece 7).length + (op114_o2_residual_729_piece 8).length) = 3 * op114_o2_residual_243.length - op114_o2_row6_parents.length ∧
    ((op114_o2_residual_2187_piece 0).length + (op114_o2_residual_2187_piece 1).length + (op114_o2_residual_2187_piece 2).length + (op114_o2_residual_2187_piece 3).length + (op114_o2_residual_2187_piece 4).length + (op114_o2_residual_2187_piece 5).length + (op114_o2_residual_2187_piece 6).length + (op114_o2_residual_2187_piece 7).length + (op114_o2_residual_2187_piece 8).length) = 3 * ((op114_o2_residual_729_piece 0).length + (op114_o2_residual_729_piece 1).length + (op114_o2_residual_729_piece 2).length + (op114_o2_residual_729_piece 3).length + (op114_o2_residual_729_piece 4).length + (op114_o2_residual_729_piece 5).length + (op114_o2_residual_729_piece 6).length + (op114_o2_residual_729_piece 7).length + (op114_o2_residual_729_piece 8).length) - ((op114_o2_row7_parents_piece 0).length + (op114_o2_row7_parents_piece 1).length + (op114_o2_row7_parents_piece 2).length + (op114_o2_row7_parents_piece 3).length + (op114_o2_row7_parents_piece 4).length + (op114_o2_row7_parents_piece 5).length + (op114_o2_row7_parents_piece 6).length + (op114_o2_row7_parents_piece 7).length + (op114_o2_row7_parents_piece 8).length) := by
  rw [op114_o2_residual_243_size, op114_o2_row6_parents_size]
  have h6 := op114_o2_residual_729_size
  have h7p := op114_o2_row7_parents_size
  have h7 := op114_o2_residual_2187_size
  constructor <;> omega

#print axioms op114_o2_residual_thins


/-- **THE CLIMB OUTSIDE THE RESIDUAL (mod 729)**: every exponent whose class mod 729 is not residual owns a gate at a row ≤ 6. -/
-- LABEL: NEW (the chart `op114_o2_residual_729_iff` × the class law)
theorem op114_o2_climb_of_not_residual_729 : ∀ K : Nat, ¬ op114_o2_in_residual_729 (K % 729) → op114_o2_climbAt K := by
  intro K h
  by_cases hg3 : op114_o2_gate K 3
  · exact ⟨3, by omega, hg3⟩
  by_cases hg4 : op114_o2_gate K 4
  · exact ⟨4, by omega, hg4⟩
  by_cases hg5 : op114_o2_gate K 5
  · exact ⟨5, by omega, hg5⟩
  by_cases hg6 : op114_o2_gate K 6
  · exact ⟨6, by omega, hg6⟩
  · exfalso
    apply h
    have hq : op114_o2_quietTo K 6 := by
      intro q h3 hq6
      rcases (by omega : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) with rfl | rfl | rfl | rfl
      · exact hg3
      · exact hg4
      · exact hg5
      · exact hg6
    have hmod := (op114_o2_quietTo_mod_iff K 6 6 (by decide)).1 hq
    have hpow : (3 : Nat) ^ 6 = 729 := by decide
    rw [hpow] at hmod
    have hlt : K % 729 < 729 := Nat.mod_lt _ (by decide)
    exact (op114_o2_residual_729_iff (K % 729) hlt).1 hmod

#print axioms op114_o2_climb_of_not_residual_729


/-- **THE CLIMB OUTSIDE THE RESIDUAL (mod 2187)**: every exponent whose class mod 2187 is not residual owns a gate at a row ≤ 7. -/
-- LABEL: NEW (the chart `op114_o2_residual_2187_iff` × the class law)
theorem op114_o2_climb_of_not_residual_2187 : ∀ K : Nat, ¬ op114_o2_in_residual_2187 (K % 2187) → op114_o2_climbAt K := by
  intro K h
  by_cases hg3 : op114_o2_gate K 3
  · exact ⟨3, by omega, hg3⟩
  by_cases hg4 : op114_o2_gate K 4
  · exact ⟨4, by omega, hg4⟩
  by_cases hg5 : op114_o2_gate K 5
  · exact ⟨5, by omega, hg5⟩
  by_cases hg6 : op114_o2_gate K 6
  · exact ⟨6, by omega, hg6⟩
  by_cases hg7 : op114_o2_gate K 7
  · exact ⟨7, by omega, hg7⟩
  · exfalso
    apply h
    have hq : op114_o2_quietTo K 7 := by
      intro q h3 hq6
      rcases (by omega : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with rfl | rfl | rfl | rfl | rfl
      · exact hg3
      · exact hg4
      · exact hg5
      · exact hg6
      · exact hg7
    have hmod := (op114_o2_quietTo_mod_iff K 7 7 (by decide)).1 hq
    have hpow : (3 : Nat) ^ 7 = 2187 := by decide
    rw [hpow] at hmod
    have hlt : K % 2187 < 2187 := Nat.mod_lt _ (by decide)
    exact (op114_o2_residual_2187_iff (K % 2187) hlt).1 hmod

#print axioms op114_o2_climb_of_not_residual_2187


/-- **THE CLIMB IS ITS RESIDUAL (mod 729)**: the climb holds iff every `K ≥ 8` in the 352 residual classes mod 729 owns a gate at a row ≥ 6. -/
-- LABEL: NEW (the chart × the class law)
theorem op114_o2_climb_iff_residual_729 : four_power_happy_climb ↔ ∀ K : Nat, 8 ≤ K → op114_o2_in_residual_729 (K % 729) →
      ∃ p : Nat, 6 ≤ p ∧ op114_o2_gate K p := by
  rw [op114_o2_climb_iff]
  constructor
  · intro h K hK hres
    obtain ⟨p, hp, hg⟩ := h K hK
    have hmod : op114_o2_quietTo (K % 729) 6 := (op114_o2_residual_729_iff (K % 729) (Nat.mod_lt _ (by decide))).2 hres
    have hpow : (3 : Nat) ^ 6 = 729 := by decide
    have hmod' : op114_o2_quietTo (K % 3 ^ 6) 6 := by
      rw [hpow]
      exact hmod
    have hq : op114_o2_quietTo K 6 := (op114_o2_quietTo_mod_iff K 6 6 (by decide)).2 hmod'
    by_cases h7 : 6 ≤ p
    · exact ⟨p, h7, hg⟩
    · exact absurd hg (hq p hp (by omega))
  · intro h K hK
    by_cases hres : op114_o2_in_residual_729 (K % 729)
    · obtain ⟨p, hp, hg⟩ := h K hK hres
      exact ⟨p, by omega, hg⟩
    · exact op114_o2_climb_of_not_residual_729 K hres

#print axioms op114_o2_climb_iff_residual_729


/-- **THE CLIMB IS ITS RESIDUAL (mod 2187)**: the climb holds iff every `K ≥ 8` in the 874 residual classes mod 2187 owns a gate at a row ≥ 7. -/
-- LABEL: NEW (the chart × the class law)
theorem op114_o2_climb_iff_residual_2187 : four_power_happy_climb ↔ ∀ K : Nat, 8 ≤ K → op114_o2_in_residual_2187 (K % 2187) →
      ∃ p : Nat, 7 ≤ p ∧ op114_o2_gate K p := by
  rw [op114_o2_climb_iff]
  constructor
  · intro h K hK hres
    obtain ⟨p, hp, hg⟩ := h K hK
    have hmod : op114_o2_quietTo (K % 2187) 7 := (op114_o2_residual_2187_iff (K % 2187) (Nat.mod_lt _ (by decide))).2 hres
    have hpow : (3 : Nat) ^ 7 = 2187 := by decide
    have hmod' : op114_o2_quietTo (K % 3 ^ 7) 7 := by
      rw [hpow]
      exact hmod
    have hq : op114_o2_quietTo K 7 := (op114_o2_quietTo_mod_iff K 7 7 (by decide)).2 hmod'
    by_cases h7 : 7 ≤ p
    · exact ⟨p, h7, hg⟩
    · exact absurd hg (hq p hp (by omega))
  · intro h K hK
    by_cases hres : op114_o2_in_residual_2187 (K % 2187)
    · obtain ⟨p, hp, hg⟩ := h K hK hres
      exact ⟨p, by omega, hg⟩
    · exact op114_o2_climb_of_not_residual_2187 K hres

#print axioms op114_o2_climb_iff_residual_2187



/-! ## §6 The chain the propagation would have closed (conditional) -/

/-- Climb at `K = 8`: the Happy Gate (kernel-decided) at row 4. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_8` (kernel-decided here)
theorem op114_o2_climb_base_8 : op114_o2_climbAt 8 := by
  exact ⟨4, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_8


/-- Climb at `K = 9`: the Happy Gate (kernel-decided) at row 7. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_9` (kernel-decided here)
theorem op114_o2_climb_base_9 : op114_o2_climbAt 9 := by
  exact ⟨7, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_9


/-- Climb at `K = 10`: the Happy Gate (kernel-decided) at row 10. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_10` (kernel-decided here)
theorem op114_o2_climb_base_10 : op114_o2_climbAt 10 := by
  exact ⟨10, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_10


/-- Climb at `K = 11`: the Happy Gate (kernel-decided) at row 10. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_11` (kernel-decided here)
theorem op114_o2_climb_base_11 : op114_o2_climbAt 11 := by
  exact ⟨10, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_11


/-- Climb at `K = 12`: the Happy Gate (kernel-decided) at row 10. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_12` (kernel-decided here)
theorem op114_o2_climb_base_12 : op114_o2_climbAt 12 := by
  exact ⟨10, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_12


/-- Climb at `K = 13`: the Happy Gate (kernel-decided) at row 14. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_13` (kernel-decided here)
theorem op114_o2_climb_base_13 : op114_o2_climbAt 13 := by
  exact ⟨14, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_13


/-- Climb at `K = 14`: the Happy Gate (kernel-decided) at row 3. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_14` (kernel-decided here)
theorem op114_o2_climb_base_14 : op114_o2_climbAt 14 := by
  exact ⟨3, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_14


/-- Climb at `K = 15`: the Happy Gate (kernel-decided) at row 8. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_15` (kernel-decided here)
theorem op114_o2_climb_base_15 : op114_o2_climbAt 15 := by
  exact ⟨8, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_15


/-- Climb at `K = 16`: the Happy Gate (kernel-decided) at row 8. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_16` (kernel-decided here)
theorem op114_o2_climb_base_16 : op114_o2_climbAt 16 := by
  exact ⟨8, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_16


/-- Climb at `K = 17`: the Happy Gate (kernel-decided) at row 11. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_17` (kernel-decided here)
theorem op114_o2_climb_base_17 : op114_o2_climbAt 17 := by
  exact ⟨11, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_17


/-- Climb at `K = 18`: the Happy Gate (kernel-decided) at row 3. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_18` (kernel-decided here)
theorem op114_o2_climb_base_18 : op114_o2_climbAt 18 := by
  exact ⟨3, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_18


/-- Climb at `K = 19`: the Happy Gate (kernel-decided) at row 3. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_19` (kernel-decided here)
theorem op114_o2_climb_base_19 : op114_o2_climbAt 19 := by
  exact ⟨3, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_19


/-- Climb at `K = 20`: the Happy Gate (kernel-decided) at row 4. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_20` (kernel-decided here)
theorem op114_o2_climb_base_20 : op114_o2_climbAt 20 := by
  exact ⟨4, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_20


/-- Climb at `K = 21`: the Happy Gate (kernel-decided) at row 5. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_21` (kernel-decided here)
theorem op114_o2_climb_base_21 : op114_o2_climbAt 21 := by
  exact ⟨5, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_21


/-- Climb at `K = 22`: the Happy Gate (kernel-decided) at row 6. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_22` (kernel-decided here)
theorem op114_o2_climb_base_22 : op114_o2_climbAt 22 := by
  exact ⟨6, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_22


/-- Climb at `K = 23`: the Happy Gate (kernel-decided) at row 6. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_23` (kernel-decided here)
theorem op114_o2_climb_base_23 : op114_o2_climbAt 23 := by
  exact ⟨6, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_23


/-- Climb at `K = 24`: the Happy Gate (kernel-decided) at row 6. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_24` (kernel-decided here)
theorem op114_o2_climb_base_24 : op114_o2_climbAt 24 := by
  exact ⟨6, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_24


/-- Climb at `K = 25`: the Happy Gate (kernel-decided) at row 3. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_25` (kernel-decided here)
theorem op114_o2_climb_base_25 : op114_o2_climbAt 25 := by
  exact ⟨3, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_25


/-- Climb at `K = 26`: the Happy Gate (kernel-decided) at row 12. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_26` (kernel-decided here)
theorem op114_o2_climb_base_26 : op114_o2_climbAt 26 := by
  exact ⟨12, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_26


/-- Climb at `K = 27`: the Happy Gate (kernel-decided) at row 11. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_27` (kernel-decided here)
theorem op114_o2_climb_base_27 : op114_o2_climbAt 27 := by
  exact ⟨11, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_27


/-- Climb at `K = 28`: the Happy Gate (kernel-decided) at row 11. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_28` (kernel-decided here)
theorem op114_o2_climb_base_28 : op114_o2_climbAt 28 := by
  exact ⟨11, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_28


/-- Climb at `K = 29`: the Happy Gate (kernel-decided) at row 10. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_29` (kernel-decided here)
theorem op114_o2_climb_base_29 : op114_o2_climbAt 29 := by
  exact ⟨10, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_29


/-- Climb at `K = 30`: the Happy Gate (kernel-decided) at row 6. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_30` (kernel-decided here)
theorem op114_o2_climb_base_30 : op114_o2_climbAt 30 := by
  exact ⟨6, by omega, by unfold op114_o2_gate op114_o2_gateN HappyCell; decide⟩

#print axioms op114_o2_climb_base_30


/-- **THE CLIMB HOLDS FOR 8 ≤ K ≤ 30**, by kernel computation (one exhibited gate row per exponent). A finite fact; it is not the climb. -/
-- LABEL: RESTATEMENT of N7 `op114_n7_climb_base_8_30` (N7TwoWaveLaw.lean L779), kernel-decided here
theorem op114_o2_climb_base_8_30 : ∀ K : Nat, 8 ≤ K → K ≤ 30 → op114_o2_climbAt K := by
  intro K hlo hhi
  have hd : K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 ∨ K = 13 ∨ K = 14 ∨ K = 15 ∨ K = 16 ∨ K = 17 ∨ K = 18 ∨ K = 19 ∨ K = 20 ∨ K = 21 ∨ K = 22 ∨ K = 23 ∨ K = 24 ∨ K = 25 ∨ K = 26 ∨ K = 27 ∨ K = 28 ∨ K = 29 ∨ K = 30 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact op114_o2_climb_base_8
  · exact op114_o2_climb_base_9
  · exact op114_o2_climb_base_10
  · exact op114_o2_climb_base_11
  · exact op114_o2_climb_base_12
  · exact op114_o2_climb_base_13
  · exact op114_o2_climb_base_14
  · exact op114_o2_climb_base_15
  · exact op114_o2_climb_base_16
  · exact op114_o2_climb_base_17
  · exact op114_o2_climb_base_18
  · exact op114_o2_climb_base_19
  · exact op114_o2_climb_base_20
  · exact op114_o2_climb_base_21
  · exact op114_o2_climb_base_22
  · exact op114_o2_climb_base_23
  · exact op114_o2_climb_base_24
  · exact op114_o2_climb_base_25
  · exact op114_o2_climb_base_26
  · exact op114_o2_climb_base_27
  · exact op114_o2_climb_base_28
  · exact op114_o2_climb_base_29
  · exact op114_o2_climb_base_30

#print axioms op114_o2_climb_base_8_30


/-- **THE PROPAGATION WOULD HAVE SUFFICED.**  If the climb at `K` implied the climb at `3K + j` for all `j < 3` (any fixed-shift law implies this), then the climb would follow from the kernel base `8 ≤ K ≤ 30`. By §1 the shift laws fail at `K = 8, 9`; the hypothesis is not paid. -/
-- LABEL: NEW (strong induction: every `K ≥ 31` is `3K' + j` with `K' ≥ 10`)
theorem op114_o2_climb_of_propagation :     (∀ K : Nat, 8 ≤ K → op114_o2_climbAt K → ∀ j : Nat, j < 3 → op114_o2_climbAt (3 * K + j)) →
    (∀ K : Nat, 8 ≤ K → K ≤ 30 → op114_o2_climbAt K) →
    four_power_happy_climb := by
  intro hprop hbase
  rw [op114_o2_climb_iff]
  intro K hK
  have key : ∀ d K : Nat, 8 ≤ K → K < d → op114_o2_climbAt K := by
    intro d
    induction d with
    | zero =>
        intro K hK hlt
        omega
    | succ d ih =>
        intro K hK hlt
        rcases Nat.lt_or_ge K 31 with h31 | h31
        · exact hbase K hK (by omega)
        · have hprev := ih (K / 3) (by omega) (by omega)
          have hm : K = 3 * (K / 3) + K % 3 := by omega
          have hcl := hprop (K / 3) (by omega) hprev (K % 3) (Nat.mod_lt _ (by decide))
          rw [hm]
          exact hcl
  exact key (K + 1) K hK (by omega)

#print axioms op114_o2_climb_of_propagation


/-- The chain the climb closes: climb ⟹ residual termination ⟹ the target. -/
-- LABEL: RESTATEMENT of R5 `op114_r5_climb_to_termination` (R5InputMapLaw.lean L235) × D4 `d4_target_of_termination` (D4LevelZeroDescentLaw.lean L558)
theorem op114_o2_climb_pays_target : four_power_happy_climb → sz1Target := by
  intro hC
  exact d4_target_of_termination (op114_r5_climb_to_termination hC)

#print axioms op114_o2_climb_pays_target


/-- **THE WHOLE CHAIN, CONDITIONAL**: propagation + base ⟹ the climb ⟹ residual termination ⟹ the target. The target is NOT proved: the propagation hypothesis is refuted at `K = 8, 9` (`op114_o2_no_fixed_shift` for every fixed shift; the free form remains an open input). -/
-- LABEL: NEW (op114_o2_climb_of_propagation × op114_o2_climb_pays_target)
theorem op114_o2_target_of_propagation :     (∀ K : Nat, 8 ≤ K → op114_o2_climbAt K → ∀ j : Nat, j < 3 → op114_o2_climbAt (3 * K + j)) →
    (∀ K : Nat, 8 ≤ K → K ≤ 30 → op114_o2_climbAt K) →
    sz1Target := by
  intro hprop hbase
  exact op114_o2_climb_pays_target (op114_o2_climb_of_propagation hprop hbase)

#print axioms op114_o2_target_of_propagation


