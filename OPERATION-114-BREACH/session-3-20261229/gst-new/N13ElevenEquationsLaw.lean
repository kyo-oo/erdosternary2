/-
N13ElevenEquationsLaw.lean — BOSS'S ELEVEN EQUATIONS AS LEAN OBJECTS, AND THE INTERCONNECTION ARROWS THAT HOLD
(Operation 114, wave 20, seat N13).

Boss's vocabulary (BOSS-PALETTE): GST graph, cell (carry, digit), CREATE / DESTROY / SURVIVE / NEITHER, Quiet,
Cardinal, bridge signature `c s mod 9 = 7`, cascade cubic / c-tower (`c`, `c_stable`), `lte_identity`, Navigation
Constant `Q_s(b) = gstNavigationConstant`, world projection, cross-world evaluation, paradox (energy), mirror,
worlds (2^j, 3^j, 6^j).  Source: GST_V2_11_EQUATION_INTERCONNECTION_MASTER.md (ker07-snapshot, branch
16_sol_latest; line numbers EQ:n below).  Repository mathematics only: the monolith ErdosTernary2.lean (`c` L255,
`c_stable` L1213, `v3` L2537, `v2r` L1102, `hasTernaryTwo` L195, `c_mod9_all` L413, `lte_identity` L371,
`gstNavigationConstant` L5102), the root file GSTCanonicalSevenAxisBridge (`digit3`, `carry4`), and the
kernel-checked law files PFDivisionFCarryGeometryLaw (the ×4 cell law), MY10WorldProjectionLaw (EQ10, the world
projection, the cross-world evaluation) and N6ExoticSpaceLaw (the typed object; the world projection in it).

THE ELEVEN EQUATIONS (EQ:36-46), as this file holds them:
  EQ1  `Ξ(R)`  Cascade Omega, "an alternating analytic series using `c_stable(j)`" (EQ:36) — NO FORMULA is stated
       anywhere in the repository; Boss bars the coded form (EQ §10).  Not defined here; §9 records what IS exact:
       the repository's `c_stable` IS the exact c-tower (`op114_n13_cstable_is_tower`).
  EQ2  `W(R,p)` GST Duality Wave (EQ:63):        `op114_n13_duality_wave` (cleared of denominators), §1.
  EQ3  `B(a,b)`  Bridge Cross-Section (EQ:102):  `op114_n13_bridge_cross_section`, §2.
  EQ4  `Δ(R)`    Dimensionless first-two shift (EQ:128): `op114_n13_first_two_shift`, §3.
  EQ5  `ℛ(a,k)`  Bridge Resonance `8^a mod 3^k` (EQ:150): `op114_n13_bridge_resonance`, §4.
  EQ6  `L(s,b,k)` Cascade Lifting `Q_s(b) mod 3^k` (EQ:202): `op114_n13_cascade_lifting`, §5.
  EQ7  `Φ(R)`    Carry-Weighted Infinite Paradox (EQ:42) — NO FORMULA in the repository; Boss bars its classifier
       (EQ §11).  Not defined; the exact carry recurrence it uses is PF's cell law (restated in §8).
  EQ8  `Π(n)`    Infinite Paradox valuation (EQ:168): `op114_n13_infinite_paradox_valuation`, §6.
  EQ9  `𝒞(n)`    Cardinal-world digit-two decomposition density (EQ:392): `op114_n13_cardinal_count`, §7.
  EQ10 `ℰ(a,k)`  weighted normalized residue sum for `4^a` (EQ:45): `op114_n13_weighted_residue_sum`, §8.
  EQ11 `Σ(n)`    Bridge Singularity `v3(n) - v2(n)` (EQ:186): `op114_n13_bridge_singularity`, §6.

ARROWS (master §14): EQ2 → EQ3 (§2), EQ2 → EQ4 (§3), EQ5 ↔ c-tower ↔ EQ6 (§4, §5), EQ5 ↔ EQ8 (§6),
EQ8 + EQ11 → the valuations (§6), EQ10 ↔ world projection / cross-world evaluation (§8), EQ6 level 0 = the
word of `4^K` (§5).  FAILED arrows with counterexamples: EQ3 ↛ EQ2 (§2), EQ4 is partial (§3), EQ9 ↛ a pointwise
separator (§7), and Boss's own two (EQ1, EQ7: no exact formula).
Every theorem carries a `-- LABEL:` line: RESTATEMENT (of which repository statement) or NEW (what it combines).
Tactics: exact, apply, refine, intro, induction, rcases, obtain, rw, omega, decide on closed small numerals.
No sorry / admit / axiom / native_decide / set_option.
THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE.
Harness: operation-114/wave-20/N13 (byte-exact definitions + verbatim ingredient statements; core Lean 4.33).
-/
import ErdosTernary2
import N6ExoticSpaceLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## 0. The ternary residue tower as a digit word (Lean core + MY10's residue step) -/

/-- `Σ_{i<p} f i * 3^i`: the digit word of `f` read as a ternary block.  `dsum f 0 = 0`,
`dsum f (p+1) = dsum f p + f p * 3^p`.
LABEL: NEW (definition of the ternary block sum).
-/
def op114_n13_dsum (f : Nat → Nat) (p : Nat) : Nat :=
  match p with
  | 0 => 0
  | p+1 => op114_n13_dsum f p + f p * 3 ^ p

-- LABEL: NEW (definitional).
theorem op114_n13_dsum_zero (f : Nat → Nat) : op114_n13_dsum f 0 = 0 := rfl

-- LABEL: NEW (definitional).
theorem op114_n13_dsum_succ (f : Nat → Nat) (p : Nat) :
    op114_n13_dsum f (p+1) = op114_n13_dsum f p + f p * 3 ^ p := rfl

/-- One ternary descent shifts the digit word: `digit3 (R / 3) p = digit3 R (p+1)`.
LABEL: NEW (definitional, the root `digit3`). -/
theorem op114_n13_digit_shift (R p : Nat) : digit3 (R / 3) p = digit3 R (p + 1) := by
  unfold digit3
  rw [Nat.pow_succ, Nat.mul_comm (3 ^ p) 3, ← Nat.div_div_eq_div_mul]

/-- **THE RESIDUE TOWER IS THE DIGIT WORD**: `R % 3^p = Σ_{i<p} digit3 R i * 3^i`.
LABEL: RESTATEMENT of MY10 `op114_my10_residue_succ` (the step), by induction. -/
theorem op114_n13_residue_eq_dsum (R : Nat) : ∀ p : Nat, op114_n13_dsum (digit3 R) p = R % 3 ^ p := by
  intro p
  induction p with
  | zero => rw [op114_n13_dsum_zero, Nat.pow_zero, Nat.mod_one]
  | succ p ih => rw [op114_n13_dsum_succ, ih, op114_my10_residue_succ R p]

/-- `hasTernaryTwo n = true` IS "some ternary digit of `n` is two" (`digit3` form).
LABEL: RESTATEMENT of L3414 `hasTernaryTwo_of_digit` and L3432 `hasTernaryTwo_pos`. -/
theorem op114_n13_has_two_iff (n : Nat) : hasTernaryTwo n = true ↔ ∃ p : Nat, digit3 n p = 2 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hasTernaryTwo_pos n h
    exact ⟨p, hp⟩
  · intro h
    obtain ⟨p, hp⟩ := h
    exact hasTernaryTwo_of_digit n p hp

/-- A number with a ternary digit two is positive.
LABEL: NEW (from `digit3 0 p = 0`). -/
theorem op114_n13_pos_of_has_two (n : Nat) (h : ∃ p : Nat, digit3 n p = 2) : 0 < n := by
  obtain ⟨p, hp⟩ := h
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [h0] at hp
  unfold digit3 at hp
  rw [Nat.zero_div, Nat.zero_mod] at hp
  exact (by decide : (0 : Nat) ≠ 2) hp

/-! ## 1. EQ2 — THE GST DUALITY WAVE `W(R,p)`: the complete GST event-word encoder (master §2) -/

/-- **THE EVENT SYMBOL** (EQ:77) `J_p = d_p + 3 e_p ∈ {0,...,8}` with `d_p = digit3 R p` the input digit and
`e_p = digit3 (4 R) p` the output digit of the ×4 GST graph.
LABEL: RESTATEMENT of EQ:77 as a definition (the event symbol `J_p`).
-/
def op114_n13_event_symbol (R p : Nat) : Nat := digit3 R p + 3 * digit3 (4 * R) p

/-- **EQ2, THE GST DUALITY WAVE**, cleared of denominators (EQ:58-63: `x_p = (R mod 3^p)/3^p`,
`y_p = ((4 R) mod 3^p)/3^p`, `W_p = y_p + x_p/3`), i.e. `3^(p+1) * W_p`.
LABEL: RESTATEMENT of EQ:58-63 as a definition (EQ2, cleared of denominators).
-/
def op114_n13_duality_wave (R p : Nat) : Nat := 3 * ((4 * R) % 3 ^ p) + R % 3 ^ p

/-- **THE FOUR ROW CLASSES OF THE GST GRAPH IN BOSS'S DIGIT FORM** (EQ:87-90): SURVIVE `(d,e) = (2,2)`,
CREATE `d ≠ 2, e = 2`, DESTROY `d = 2, e ≠ 2`, NEITHER.
LABEL: RESTATEMENT of EQ:87 as a definition (SURVIVE row).
LABEL: RESTATEMENT of EQ:88 as a definition (CREATE row).
LABEL: RESTATEMENT of EQ:89 as a definition (DESTROY row).
LABEL: RESTATEMENT of EQ:90 as a definition (NEITHER row).
-/
def op114_n13_survive_row (R p : Nat) : Prop := digit3 R p = 2 ∧ digit3 (4 * R) p = 2

def op114_n13_create_row (R p : Nat) : Prop := digit3 R p ≠ 2 ∧ digit3 (4 * R) p = 2

def op114_n13_destroy_row (R p : Nat) : Prop := digit3 R p = 2 ∧ digit3 (4 * R) p ≠ 2

def op114_n13_neither_row (R p : Nat) : Prop := digit3 R p ≠ 2 ∧ digit3 (4 * R) p ≠ 2

/-- **THE WAVE RECURRENCE** (EQ:73 `W_(p+1) = W_p/3 + (3 e_p + d_p)/9`), cleared: `W_(p+1) = W_p + J_p * 3^p`.
LABEL: RESTATEMENT of EQ:73 (from MY10 `op114_my10_residue_succ`). -/
theorem op114_n13_wave_succ (R p : Nat) :
    op114_n13_duality_wave R (p + 1)
      = op114_n13_duality_wave R p + op114_n13_event_symbol R p * 3 ^ p := by
  unfold op114_n13_duality_wave op114_n13_event_symbol
  rw [op114_my10_residue_succ (4 * R) p, op114_my10_residue_succ R p]
  rw [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc 3 (digit3 (4 * R) p) (3 ^ p)]
  omega

/-- **EQ2 IS THE NORMALIZED BASE-3 PREFIX OF THE EVENT WORD** (EQ:81):
`3^(p+1) W(R,p) = Σ_{i<p} J_i 3^i`.
LABEL: RESTATEMENT of EQ:81 (the residue tower as a digit word × the wave recurrence). -/
theorem op114_n13_wave_eq_event_word (R : Nat) : ∀ p : Nat,
    op114_n13_duality_wave R p = op114_n13_dsum (op114_n13_event_symbol R) p := by
  intro p
  induction p with
  | zero =>
      rw [op114_n13_duality_wave, op114_n13_dsum_zero, Nat.pow_zero, Nat.mod_one, Nat.mod_one, Nat.mul_zero,
        Nat.add_zero]
  | succ p ih => rw [op114_n13_wave_succ, ih, op114_n13_dsum_succ]

/-- **SURVIVE IS THE EVENT SYMBOL 8** (EQ:87).  LABEL: RESTATEMENT of EQ:87 (digits are below three). -/
theorem op114_n13_survive_iff (R p : Nat) :
    op114_n13_event_symbol R p = 8 ↔ op114_n13_survive_row R p := by
  unfold op114_n13_event_symbol op114_n13_survive_row
  have hd := op114_pf_digit3_lt_three R p
  have he := op114_pf_digit3_lt_three (4 * R) p
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro h
    have h1 := h.1
    have h2 := h.2
    omega

/-- **CREATE IS THE EVENT SYMBOL 6 OR 7** (EQ:88).  LABEL: RESTATEMENT of EQ:88. -/
theorem op114_n13_create_iff (R p : Nat) :
    (op114_n13_event_symbol R p = 6 ∨ op114_n13_event_symbol R p = 7) ↔ op114_n13_create_row R p := by
  unfold op114_n13_event_symbol op114_n13_create_row
  have hd := op114_pf_digit3_lt_three R p
  have he := op114_pf_digit3_lt_three (4 * R) p
  constructor
  · intro h
    rcases h with h | h <;> exact ⟨by omega, by omega⟩
  · intro h
    have h1 := h.1
    have h2 := h.2
    omega

/-- **DESTROY IS THE EVENT SYMBOL 2 OR 5** (EQ:89).  LABEL: RESTATEMENT of EQ:89. -/
theorem op114_n13_destroy_iff (R p : Nat) :
    (op114_n13_event_symbol R p = 2 ∨ op114_n13_event_symbol R p = 5) ↔ op114_n13_destroy_row R p := by
  unfold op114_n13_event_symbol op114_n13_destroy_row
  have hd := op114_pf_digit3_lt_three R p
  have he := op114_pf_digit3_lt_three (4 * R) p
  constructor
  · intro h
    rcases h with h | h <;> exact ⟨by omega, by omega⟩
  · intro h
    have h1 := h.1
    have h2 := h.2
    omega

/-- **NEITHER IS THE EVENT SYMBOL 0, 1, 3 OR 4** (EQ:90).  LABEL: RESTATEMENT of EQ:90. -/
theorem op114_n13_neither_iff (R p : Nat) :
    (op114_n13_event_symbol R p = 0 ∨ op114_n13_event_symbol R p = 1 ∨
      op114_n13_event_symbol R p = 3 ∨ op114_n13_event_symbol R p = 4) ↔ op114_n13_neither_row R p := by
  unfold op114_n13_event_symbol op114_n13_neither_row
  have hd := op114_pf_digit3_lt_three R p
  have he := op114_pf_digit3_lt_three (4 * R) p
  constructor
  · intro h
    rcases h with h | h | h | h <;> exact ⟨by omega, by omega⟩
  · intro h
    have h1 := h.1
    have h2 := h.2
    omega

/-- **COMPLETE NO-SURVIVE IS THE SYMBOLIC AVOIDANCE LAW** `∀ p, J_p ≠ 8` (EQ:92-94).
LABEL: RESTATEMENT of EQ:94 (from the SURVIVE classification). -/
theorem op114_n13_no_survive_iff (R : Nat) :
    (∀ p : Nat, op114_n13_event_symbol R p ≠ 8) ↔ ∀ p : Nat, ¬ op114_n13_survive_row R p := by
  constructor
  · intro h p hs
    exact h p (op114_n13_survive_iff R p |>.2 hs)
  · intro h p hj
    exact h p (op114_n13_survive_iff R p |>.1 hj)

/-- **THE DIGIT IS THE READOUT OF THE EVENT WORD** (Boss's Principle 6): the input digit at row `p` is two
exactly when `J_p ∈ {2, 5, 8}`; hence `hasTernaryTwo R` is a statement about EQ2's word alone.
LABEL: NEW (EQ2 × `op114_n13_has_two_iff`). -/
theorem op114_n13_input_two_iff (R p : Nat) :
    (op114_n13_event_symbol R p = 2 ∨ op114_n13_event_symbol R p = 5 ∨
      op114_n13_event_symbol R p = 8) ↔ digit3 R p = 2 := by
  unfold op114_n13_event_symbol
  have hd := op114_pf_digit3_lt_three R p
  have he := op114_pf_digit3_lt_three (4 * R) p
  constructor
  · intro h
    rcases h with h | h | h <;> omega
  · intro h
    rw [h]
    omega

/-- The readout of the whole word: `hasTernaryTwo R = true ↔ ∃ p, J_p ∈ {2, 5, 8}`.
LABEL: NEW (composition). -/
theorem op114_n13_has_two_iff_event_word (R : Nat) :
    hasTernaryTwo R = true ↔ ∃ p : Nat, (op114_n13_event_symbol R p = 2 ∨ op114_n13_event_symbol R p = 5 ∨
      op114_n13_event_symbol R p = 8) := by
  rw [op114_n13_has_two_iff]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, (op114_n13_input_two_iff R p).2 hp⟩
  · intro h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, (op114_n13_input_two_iff R p).1 hp⟩

/-! ## 2. EQ3 — THE BRIDGE CROSS-SECTION `B(a,b)`: the directed NULL-crossing projection of EQ2 (master §3) -/

/-- **EQ3, THE BRIDGE CROSS-SECTION** (EQ:102) `B(a,b) = ((a+b) mod 3) * ((a-b) mod 3) mod 3`, over the integers
(`a - b` is signed; `mod 3` is the nonnegative residue).
LABEL: RESTATEMENT of EQ:102 as a definition (EQ3, over the integers).
-/
def op114_n13_bridge_cross_section (a b : Int) : Int := ((a + b) % 3) * ((a - b) % 3) % 3

/-- `B(a,b) ≡ a² - e² (mod 3)` (EQ:106), in fact `B(a,b) = (a² - b²) mod 3` as a residue.
LABEL: RESTATEMENT of EQ:106 (Int modular arithmetic). -/
theorem op114_n13_cross_section_sq (a b : Int) : op114_n13_bridge_cross_section a b = (a * a - b * b) % 3 := by
  unfold op114_n13_bridge_cross_section
  rw [← Int.mul_emod, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

/-- **THE NULL-CROSSING CLASSIFICATION** (EQ:108-112), digit form: `B = 1` exactly when the input digit is
nonzero and the output digit is zero.  LABEL: RESTATEMENT of EQ:110 (nine closed digit cases). -/
theorem op114_n13_cross_section_one (d e : Int) (hd : d = 0 ∨ d = 1 ∨ d = 2) (he : e = 0 ∨ e = 1 ∨ e = 2) :
    op114_n13_bridge_cross_section d e = 1 ↔ (d ≠ 0 ∧ e = 0) := by
  rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;> decide

/-- `B = 2` exactly when the input digit is zero and the output digit is nonzero (EQ:111).
LABEL: RESTATEMENT of EQ:111. -/
theorem op114_n13_cross_section_two (d e : Int) (hd : d = 0 ∨ d = 1 ∨ d = 2) (he : e = 0 ∨ e = 1 ∨ e = 2) :
    op114_n13_bridge_cross_section d e = 2 ↔ (d = 0 ∧ e ≠ 0) := by
  rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;> decide

/-- `B = 0` exactly when input and output are on the same zero/nonzero side (EQ:112).
LABEL: RESTATEMENT of EQ:112. -/
theorem op114_n13_cross_section_zero (d e : Int) (hd : d = 0 ∨ d = 1 ∨ d = 2) (he : e = 0 ∨ e = 1 ∨ e = 2) :
    op114_n13_bridge_cross_section d e = 0 ↔ (d = 0 ↔ e = 0) := by
  rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;> decide

/-- The digits of a GST row, as integers, are among `0, 1, 2`.  LABEL: NEW (PF `op114_pf_digit3_lt_three`). -/
theorem op114_n13_digit_cases (R p : Nat) :
    (digit3 R p = 0 ∨ digit3 R p = 1 ∨ digit3 R p = 2) ∧
      (digit3 (4 * R) p = 0 ∨ digit3 (4 * R) p = 1 ∨ digit3 (4 * R) p = 2) := by
  have hd := op114_pf_digit3_lt_three R p
  have he := op114_pf_digit3_lt_three (4 * R) p
  refine ⟨?_, ?_⟩ <;> omega

/-- **EQ3 IN EVENT-SYMBOL COORDINATES** (EQ:116-118): `B = 1` at `J = 1, 2`; `B = 2` at `J = 3, 6`;
`B = 0` otherwise.  This is the arrow EQ2 → EQ3: the cross-section of a GST row is a function of its symbol.
LABEL: RESTATEMENT of EQ:116-118 (nine closed digit cases × the symbol `J = d + 3 e`). -/
theorem op114_n13_cross_section_of_symbol (R p : Nat) :
    ((op114_n13_event_symbol R p = 1 ∨ op114_n13_event_symbol R p = 2) →
        op114_n13_bridge_cross_section (digit3 R p) (digit3 (4 * R) p) = 1) ∧
    ((op114_n13_event_symbol R p = 3 ∨ op114_n13_event_symbol R p = 6) →
        op114_n13_bridge_cross_section (digit3 R p) (digit3 (4 * R) p) = 2) ∧
    ((op114_n13_event_symbol R p = 0 ∨ op114_n13_event_symbol R p = 4 ∨ op114_n13_event_symbol R p = 5 ∨
      op114_n13_event_symbol R p = 7 ∨ op114_n13_event_symbol R p = 8) →
        op114_n13_bridge_cross_section (digit3 R p) (digit3 (4 * R) p) = 0) := by
  obtain ⟨hd, he⟩ := op114_n13_digit_cases R p
  unfold op114_n13_event_symbol
  rcases hd with h | h | h <;> rcases he with k | k | k <;> rw [h, k] <;> decide

/-- **THE ARROW EQ3 → EQ2 FAILS: the cross-section loses the event.**  SURVIVE `(d,e) = (2,2)` and the NEITHER
row `(0,0)` have the same cross-section `0`; DESTROY `(2,1)` and the NEITHER row `(1,1)` have the same
cross-section `0`.  So EQ3 (a "lower-resolution coordinate", EQ:120) does not recover the event word.
LABEL: NEW (counterexample by closed numerals). -/
theorem op114_n13_cross_section_loses_events :
    op114_n13_bridge_cross_section 2 2 = 0 ∧ op114_n13_bridge_cross_section 0 0 = 0 ∧
      op114_n13_bridge_cross_section 2 1 = 0 ∧ op114_n13_bridge_cross_section 1 1 = 0 ∧
      (2 + 3 * 2 : Int) = 8 ∧ (0 + 3 * 0 : Int) = 0 := by decide

/-! ## 3. EQ4 — THE DIMENSIONLESS FIRST-TWO SHIFT `Δ(R)` (master §4) -/

/-- **`first2(n)`**: the position of the first ternary digit two of `n` (EQ:128).  Boss asserts `Δ` only "when
both positions exist" (EQ:130); for a Quiet number (`no digit two`) this returns `0` and nothing is claimed.
LABEL: RESTATEMENT of EQ:128 `first2` as a definition (0 when absent).
-/
def op114_n13_first2 (n : Nat) : Nat :=
  if n = 0 then 0
  else if digit3 n 0 = 2 then 0
  else op114_n13_first2 (n / 3) + 1
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide : 1 < 3)

/-- **THE FIRST-TWO SHIFT** (EQ:128) `Δ(R) = first2(4 R) - first2(R)`, over the integers.
LABEL: RESTATEMENT of EQ:128 as a definition (EQ4).
-/
def op114_n13_first_two_shift (R : Nat) : Int :=
  (op114_n13_first2 (4 * R) : Int) - (op114_n13_first2 R : Int)

/-- The position of the first active event of the EQ2 word: the earlier of the two first-two positions.
LABEL: NEW (definition: the first active position of the EQ2 word).
-/
def op114_n13_first_active (R : Nat) : Nat := min (op114_n13_first2 R) (op114_n13_first2 (4 * R))

/-- `first2` is the least position with digit two.  LABEL: RESTATEMENT of L4108 `hasTernaryTwo_first_pos`
(same descent, position form). -/
theorem op114_n13_first2_spec : ∀ n : Nat, (∃ q : Nat, digit3 n q = 2) →
    digit3 n (op114_n13_first2 n) = 2 ∧ ∀ q : Nat, q < op114_n13_first2 n → digit3 n q ≠ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    rw [op114_n13_first2.eq_def n]
    by_cases hn : n = 0
    · exfalso
      obtain ⟨q, hq⟩ := h
      rw [hn] at hq
      unfold digit3 at hq
      rw [Nat.zero_div, Nat.zero_mod] at hq
      exact (by decide : (0 : Nat) ≠ 2) hq
    · rw [if_neg hn]
      by_cases hd : digit3 n 0 = 2
      · rw [if_pos hd]
        exact ⟨hd, fun q hq => absurd hq (Nat.not_lt_zero q)⟩
      · rw [if_neg hd]
        obtain ⟨q, hq⟩ := h
        have hq0 : 0 < q := by
          rw [Nat.pos_iff_ne_zero]
          intro h0
          rw [h0] at hq
          exact hd hq
        have hdiv : n / 3 < n := Nat.div_lt_self (op114_n13_pos_of_has_two n ⟨q, hq⟩) (by decide : 1 < 3)
        have hdown : digit3 (n / 3) (q - 1) = 2 := by
          rw [op114_n13_digit_shift, Nat.sub_add_cancel hq0]
          exact hq
        obtain ⟨h1, h2⟩ := ih (n / 3) hdiv ⟨q - 1, hdown⟩
        refine ⟨?_, ?_⟩
        · rw [← op114_n13_digit_shift]
          exact h1
        · intro q' hq'
          rcases q' with _ | q'
          · exact hd
          · rw [← op114_n13_digit_shift]
            exact h2 q' (by omega)

/-- **EQ4 IS THE ORIENTATION OF THE FIRST ACTIVE EVENT OF THE EQ2 WORD** (EQ:132-138): with `m` the first
active position, `Δ < 0` ↔ CREATE first (`J_m ∈ {6,7}`), `Δ > 0` ↔ DESTROY first (`J_m ∈ {2,5}`),
`Δ = 0` ↔ SURVIVE first (`J_m = 8`); and the event at `m` is active (a digit two participates).
This is the arrow EQ2 → EQ4.  LABEL: RESTATEMENT of EQ:132-138 (from `op114_n13_first2_spec`). -/
theorem op114_n13_shift_orientation (R : Nat) (hR : ∃ q : Nat, digit3 R q = 2)
    (h4 : ∃ q : Nat, digit3 (4 * R) q = 2) :
    (op114_n13_first_two_shift R < 0 ↔
        (op114_n13_event_symbol R (op114_n13_first_active R) = 6 ∨
          op114_n13_event_symbol R (op114_n13_first_active R) = 7)) ∧
    (op114_n13_first_two_shift R > 0 ↔
        (op114_n13_event_symbol R (op114_n13_first_active R) = 2 ∨
          op114_n13_event_symbol R (op114_n13_first_active R) = 5)) ∧
    (op114_n13_first_two_shift R = 0 ↔ op114_n13_event_symbol R (op114_n13_first_active R) = 8) ∧
    (digit3 R (op114_n13_first_active R) = 2 ∨ digit3 (4 * R) (op114_n13_first_active R) = 2) := by
  obtain ⟨hd, hmin⟩ := op114_n13_first2_spec R hR
  obtain ⟨he, hemin⟩ := op114_n13_first2_spec (4 * R) h4
  have hd3 : digit3 R (op114_n13_first_active R) < 3 := op114_pf_digit3_lt_three _ _
  have he3 : digit3 (4 * R) (op114_n13_first_active R) < 3 := op114_pf_digit3_lt_three _ _
  unfold op114_n13_first_two_shift op114_n13_first_active at hd3 he3 ⊢
  unfold op114_n13_event_symbol
  rcases Nat.lt_trichotomy (op114_n13_first2 (4 * R)) (op114_n13_first2 R) with h | h | h
  · rw [Nat.min_eq_right (Nat.le_of_lt h)] at hd3 he3 ⊢
    have hd2 : digit3 R (op114_n13_first2 (4 * R)) ≠ 2 := hmin _ h
    exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, ⟨fun _ => by omega, fun _ => by omega⟩,
      ⟨fun _ => by omega, fun _ => by omega⟩, Or.inr he⟩
  · rw [h, Nat.min_eq_left (Nat.le_refl _)] at hd3 he3 ⊢
    rw [h] at he
    exact ⟨⟨fun hc => by omega, fun hc => by omega⟩, ⟨fun hc => by omega, fun hc => by omega⟩,
      ⟨fun _ => by omega, fun _ => by omega⟩, Or.inl hd⟩
  · rw [Nat.min_eq_left (Nat.le_of_lt h)] at hd3 he3 ⊢
    have he2 : digit3 (4 * R) (op114_n13_first2 R) ≠ 2 := hemin _ h
    exact ⟨⟨fun hc => by omega, fun hc => by omega⟩, ⟨fun _ => by omega, fun _ => by omega⟩,
      ⟨fun _ => by omega, fun _ => by omega⟩, Or.inl hd⟩

/-- **Δ IS PARTIAL** (EQ:130 "when both positions exist"): the Quiet number `4 = 11_3` has no first-two
position while `4 * 4 = 16 = 121_3` has one.  For a Quiet world `R` the shift is not Boss's `Δ`.
LABEL: NEW (counterexample by closed numerals). -/
theorem op114_n13_shift_is_partial : (∀ q : Nat, digit3 4 q ≠ 2) ∧ digit3 16 1 = 2 := by
  refine ⟨?_, by decide⟩
  intro q
  unfold digit3
  rcases q with _ | _ | q
  · rw [Nat.pow_zero, Nat.div_one]
    decide
  · rw [Nat.pow_one]
    decide
  · have hq : 2 ≤ q + 2 := by omega
    have h9 : 9 ≤ 3 ^ (q + 2) :=
      Nat.le_of_dvd (Nat.pow_pos (by decide : (0 : Nat) < 3)) (Nat.pow_dvd_pow 3 hq)
    have hlt : 4 < 3 ^ (q + 2) := by omega
    rw [Nat.div_eq_of_lt hlt]
    decide

/-- One ternary ascent of the digit word: `digit3 (3^t R) (t + q) = digit3 R q`.
LABEL: NEW (the digit-shift law, by induction on `t`). -/
theorem op114_n13_digit_scale (R : Nat) : ∀ (t q : Nat), digit3 (3 ^ t * R) (t + q) = digit3 R q := by
  intro t
  induction t with
  | zero => intro q; rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | succ t ih =>
    intro q
    rw [show 3 ^ (t + 1) * R = 3 * (3 ^ t * R) by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm],
      show t + 1 + q = (t + q) + 1 from by omega, ← op114_n13_digit_shift,
      Nat.mul_div_cancel_left _ (by decide : (0 : Nat) < 3)]
    exact ih q

/-- One ternary scale step moves the first-two position by one.  LABEL: NEW. -/
theorem op114_n13_first2_step (n : Nat) (hn : ∃ q : Nat, digit3 n q = 2) :
    op114_n13_first2 (3 * n) = op114_n13_first2 n + 1 := by
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hn
    exact absurd (op114_n13_pos_of_has_two 0 hn) (Nat.lt_irrefl 0)
  have hd : digit3 (3 * n) 0 ≠ 2 := by
    unfold digit3
    rw [Nat.pow_zero, Nat.div_one, Nat.mul_mod_right]
    decide
  rw [op114_n13_first2.eq_def (3 * n), if_neg (by omega : 3 * n ≠ 0), if_neg hd,
    Nat.mul_div_cancel_left n (by decide : (0 : Nat) < 3)]

/-- **ONE EXACT SENSE IN WHICH EQ4 IS DIMENSIONLESS**: the shift does not depend on the ternary scale of the
world — multiplying `R` by a power of three shifts both first-two positions alike.
LABEL: NEW (the digit-shift law × `first2`). -/
theorem op114_n13_first2_scale (R : Nat) (hR : ∃ q : Nat, digit3 R q = 2) (t : Nat) :
    op114_n13_first2 (3 ^ t * R) = t + op114_n13_first2 R := by
  induction t with
  | zero => rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | succ t ih =>
    have hR' : ∃ q : Nat, digit3 (3 ^ t * R) q = 2 := by
      obtain ⟨q, hq⟩ := hR
      exact ⟨t + q, by rw [op114_n13_digit_scale R t q]; exact hq⟩
    rw [show 3 ^ (t + 1) * R = 3 * (3 ^ t * R) by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm],
      op114_n13_first2_step _ hR', ih]
    omega

/-- **THE SHIFT IS INVARIANT UNDER THE TERNARY SCALE**: `Δ(3^t R) = Δ(R)` whenever both shifts are defined.
LABEL: NEW (from `op114_n13_first2_scale`). -/
theorem op114_n13_shift_dimensionless (R : Nat) (hR : ∃ q : Nat, digit3 R q = 2)
    (h4 : ∃ q : Nat, digit3 (4 * R) q = 2) (t : Nat) :
    op114_n13_first_two_shift (3 ^ t * R) = op114_n13_first_two_shift R := by
  have hR' : ∃ q : Nat, digit3 (3 ^ t * R) q = 2 := by
    obtain ⟨q, hq⟩ := hR
    exact ⟨t + q, by rw [op114_n13_digit_scale R t q]; exact hq⟩
  have he : 4 * (3 ^ t * R) = 3 ^ t * (4 * R) := by rw [Nat.mul_left_comm 4 (3 ^ t) R]
  have h4' : ∃ q : Nat, digit3 (3 ^ t * (4 * R)) q = 2 := by
    obtain ⟨q, hq⟩ := h4
    exact ⟨t + q, by rw [op114_n13_digit_scale (4 * R) t q]; exact hq⟩
  have h1 := op114_n13_first2_scale R hR t
  have h2 := op114_n13_first2_scale (4 * R) h4 t
  unfold op114_n13_first_two_shift
  rw [he, op114_n13_first2_scale (4 * R) h4 t, op114_n13_first2_scale R hR t]
  omega

/-! ## 4. EQ5 — THE BRIDGE RESONANCE `ℛ(a,k) = 8^a mod 3^k` and the c-tower (master §5, §8) -/

/-- **EQ5, THE BRIDGE RESONANCE** (EQ:150).
LABEL: RESTATEMENT of EQ:150 as a definition (EQ5).
-/
def op114_n13_bridge_resonance (a k : Nat) : Nat := 8 ^ a % 3 ^ k

/-- `8^(2a) = 4^(3a)`: the bridge base `8` reads the pure powers of four.  LABEL: NEW (closed numerals + `Nat.pow_mul`). -/
theorem op114_n13_eight_pow_eq_four_pow (a : Nat) : 8 ^ (2 * a) = 4 ^ (3 * a) := by
  rw [Nat.pow_mul, show (8 : Nat) ^ 2 = 64 from by decide, show (64 : Nat) = 4 ^ 3 from by decide,
    ← Nat.pow_mul]

/-- **THE RESONANCE AT THE FIRST RESONANCE DEPTH IS THE C-TOWER** (EQ:154 `ord_(3^(r+2))(8) = 2·3^r`, the
divisibility half; EQ:162): `8^(2·3^s) = 4^(3^(s+1)) = 1 + 3^(s+2) · c(s+1)` — the resonance exponent of the
bridge is exactly Boss's `lte_identity` one level up.  LABEL: RESTATEMENT of L371 `lte_identity` through
`8^(2a) = 4^(3a)`. -/
theorem op114_n13_resonance_tower (s : Nat) (hs : 1 ≤ s) :
    8 ^ (2 * 3 ^ s) = 1 + 3 ^ (s + 2) * c (s + 1) := by
  rw [op114_n13_eight_pow_eq_four_pow, show 3 * 3 ^ s = 3 ^ (s + 1) from by rw [Nat.pow_succ']]
  exact lte_identity (s + 1) (by omega)

/-- **THE ORDER DIVIDES `2·3^s` AT DEPTH `s+2`** (EQ:154): `ℛ(2·3^s, s+2) = 1`.
LABEL: RESTATEMENT of EQ:154, divisibility half (the exact-order half is not proved here). -/
theorem op114_n13_resonance_order (s : Nat) (hs : 1 ≤ s) :
    op114_n13_bridge_resonance (2 * 3 ^ s) (s + 2) = 1 := by
  unfold op114_n13_bridge_resonance
  rw [op114_n13_resonance_tower s hs, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.one_lt_pow (n := s + 2) (a := 3) (by omega) (by decide : (1 : Nat) < 3))]

/-- **THE BRIDGE SIGNATURE IS A RESONANCE RESIDUE**: two ternary rows deeper, `ℛ(2·3^s, s+4) = 1 + 7·3^(s+2)`:
the `7` of `c s mod 9 = 7` (L413 `c_mod9_all`, `7 = 21_3`) is read off the bridge resonance.  This is the arrow
EQ5 ↔ the cascade c-tower (bridge signature).  LABEL: NEW (the tower law × L413 `c_mod9_all`). -/
theorem op114_n13_resonance_signature (s : Nat) (hs : 1 ≤ s) :
    op114_n13_bridge_resonance (2 * 3 ^ s) (s + 4) = 1 + 7 * 3 ^ (s + 2) := by
  have h := op114_n13_resonance_tower s hs
  have h7 := c_mod9_all s
  obtain ⟨t, ht⟩ : ∃ t : Nat, c (s + 1) = 7 + 9 * t := by
    have hdiv := Nat.mod_add_div (c (s + 1)) 9
    rw [h7] at hdiv
    exact ⟨c (s + 1) / 9, hdiv.symm⟩
  rw [ht] at h
  have hpow : 3 ^ (s + 4) = 9 * 3 ^ (s + 2) := by
    rw [show s + 4 = (s + 2) + 2 from by omega, Nat.pow_add, show (3 : Nat) ^ 2 = 9 from by decide,
      Nat.mul_comm (3 ^ (s + 2)) 9]
  have hsplit : 3 ^ (s + 2) * (7 + 9 * t) = 7 * 3 ^ (s + 2) + 3 ^ (s + 4) * t := by
    rw [Nat.mul_add]
    have h1 : 3 ^ (s + 2) * 7 = 7 * 3 ^ (s + 2) := Nat.mul_comm (3 ^ (s + 2)) 7
    have h2 : 3 ^ (s + 2) * (9 * t) = 3 ^ (s + 4) * t := by
      rw [hpow, Nat.mul_assoc 9 (3 ^ (s + 2)) t, Nat.mul_left_comm (3 ^ (s + 2)) 9 t]
    rw [h1, h2]
  rw [hsplit, ← Nat.add_assoc] at h
  unfold op114_n13_bridge_resonance
  rw [h, Nat.add_mul_mod_self_left]
  have hlt : 1 + 7 * 3 ^ (s + 2) < 3 ^ (s + 4) := by
    rw [hpow]
    have hp : 0 < 3 ^ (s + 2) := Nat.pow_pos (by decide : (0 : Nat) < 3)
    omega
  exact Nat.mod_eq_of_lt hlt

/-- `(m - 1)² = m·(m - 2) + 1` for `m ≥ 2`: the square of `-1`.  LABEL: NEW. -/
theorem op114_n13_square_of_minus_one (m : Nat) (hm : 2 ≤ m) : (m - 1) * (m - 1) = m * (m - 2) + 1 := by
  obtain ⟨v, hv⟩ : ∃ v : Nat, m = 2 + v := ⟨m - 2, by omega⟩
  have h1 : 2 + v - 1 = 1 + v := by omega
  have h2 : 2 + v - 2 = v := by omega
  rw [hv, h1, h2]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.two_mul]
  omega

/-- **A UNIT CUBED, ONE DEPTH DOWN**: if `A ≡ -1 (mod m)` and `3 | m` then `A³ ≡ -1 (mod 3m)`.
LABEL: NEW (`A³ + 1 = (A + 1)(A² - A + 1)`, the cube sum; no binomial law). -/
theorem op114_n13_unit_cube (A m : Nat) (hm : 2 ≤ m) (hA : A % m = m - 1) (h3 : m % 3 = 0) :
    A ^ 3 % (3 * m) = 3 * m - 1 := by
  have hm0 : 0 < m := by omega
  have hA1 : A + 1 = m * (A / m + 1) := by
    have h := Nat.mod_add_div A m
    rw [hA] at h
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hApos : 0 < A := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [h0, Nat.zero_mod] at hA
    omega
  obtain ⟨u, hu⟩ : ∃ u : Nat, A = 1 + u := ⟨A - 1, by omega⟩
  have h1 : (A + 1) % 3 = 0 := by
    rw [hA1, Nat.mul_mod, h3, Nat.zero_mul, Nat.zero_mod]
  have hA3 : A % 3 = 2 := by omega
  have hu3 : u % 3 = 1 := by omega
  have hu' : u = A - 1 := by omega
  have hmid : A * A - A + 1 = A * u + 1 := by
    rw [hu', Nat.mul_sub]
    omega
  have hcomp : (2 * 1 % 3 + 1 % 3) % 3 = 0 := by decide
  have hmid3 : (A * A - A + 1) % 3 = 0 := by
    rw [hmid, Nat.add_mod, Nat.mul_mod, hA3, hu3]
    try exact hcomp
  obtain ⟨z, hz⟩ : ∃ z : Nat, A * A - A + 1 = 3 * z := by
    have h := Nat.mod_add_div (A * A - A + 1) 3
    rw [hmid3] at h
    exact ⟨(A * A - A + 1) / 3, by omega⟩
  have hz1 : 0 < z := by
    have : 0 < A * u + 1 := Nat.succ_pos _
    omega
  have hcube : A ^ 3 + 1 = (A + 1) * (A * A - A + 1) := by
    rw [hmid, hu, cubic_expansion]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul,
      Nat.mul_add, Nat.mul_assoc u u u, Nat.mul_assoc 3 u u]
    omega
  have hz' : A * u + 1 = 3 * z := hmid.symm.trans hz
  have hprod : A ^ 3 + 1 = 3 * m * ((A / m + 1) * z) := by
    rw [hcube, hA1, hmid, hz']
    rw [Nat.mul_assoc m (A / m + 1) (3 * z), ← Nat.mul_assoc (A / m + 1) 3 z,
      Nat.mul_comm (A / m + 1) 3, Nat.mul_assoc 3 (A / m + 1) z, ← Nat.mul_assoc m 3 ((A / m + 1) * z),
      Nat.mul_comm m 3]
  have hw : 0 < (A / m + 1) * z := Nat.mul_pos (Nat.succ_pos _) hz1
  have hsub : 3 * m * ((A / m + 1) * z) = 3 * m * (((A / m + 1) * z - 1) + 1) := by
    rw [Nat.sub_add_cancel hw]
  rw [Nat.mul_add, Nat.mul_one] at hsub
  have hp2 := hprod.trans hsub
  have hcube' : A ^ 3 = 3 * m * ((A / m + 1) * z - 1) + (3 * m - 1) := by omega
  rw [hcube', Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- **THE PARITY ORIENTATION OF THE BRIDGE** (EQ:158-162: `a = 3^s b`, `3 ∤ b`, `8^(3^s b) ≡ (-1)^b (mod 3^(s+2))`):
here for every `b`: `ℛ(3^s b, s+2) = 1` if `b` is even and `3^(s+2) - 1` if `b` is odd.  This is the
"binary/parity orientation attached to a nested ternary phase address" (EQ:164).
LABEL: RESTATEMENT of EQ:162 (by induction on `b` through `op114_n13_unit_cube`). -/
theorem op114_n13_resonance_parity (s b : Nat) :
    op114_n13_bridge_resonance (3 ^ s * b) (s + 2) = if b % 2 = 0 then 1 else 3 ^ (s + 2) - 1 := by
  have hunit : 8 ^ 3 ^ s % 3 ^ (s + 2) = 3 ^ (s + 2) - 1 := by
    induction s with
    | zero =>
      show 8 ^ 3 ^ 0 % 3 ^ (0 + 2) = 3 ^ (0 + 2) - 1
      decide
    | succ s ih =>
      have hp1 : (3 : Nat) ^ (s + 1) = 3 * 3 ^ s := @Nat.pow_succ' 3 s
      have hp2 : (3 : Nat) ^ (s + 1 + 2) = 3 * 3 ^ (s + 2) := @Nat.pow_succ' 3 (s + 2)
      rw [hp1, Nat.mul_comm 3 (3 ^ s), Nat.pow_mul, hp2]
      have h3 : 3 ^ (s + 2) % 3 = 0 := by
        have hp : (3 : Nat) ^ (s + 2) = 3 * 3 ^ (s + 1) := @Nat.pow_succ' 3 (s + 1)
        rw [hp, Nat.mul_mod_right]
      have hm' : 2 ≤ 3 ^ (s + 2) :=
        Nat.one_lt_pow (n := s + 2) (a := 3) (by omega) (by decide : (1 : Nat) < 3)
      exact op114_n13_unit_cube (8 ^ 3 ^ s) (3 ^ (s + 2)) hm' ih h3
  have hm : 2 ≤ 3 ^ (s + 2) := Nat.one_lt_pow (n := s + 2) (a := 3) (by omega) (by decide : (1 : Nat) < 3)
  unfold op114_n13_bridge_resonance
  induction b with
  | zero =>
    have h1 : 1 % 3 ^ (s + 2) = 1 :=
      Nat.mod_eq_of_lt (Nat.one_lt_pow (n := s + 2) (a := 3) (by omega) (by decide : (1 : Nat) < 3))
    rw [Nat.mul_zero, Nat.pow_zero, h1]
    try exact (if_pos (by decide : (0 : Nat) % 2 = 0)).symm
  | succ b ih =>
    have hstep : 3 ^ s * (b + 1) = 3 ^ s * b + 3 ^ s := (Nat.mul_add (3 ^ s) b 1).trans (by rw [Nat.mul_one])
    rw [hstep, Nat.pow_add, Nat.mul_mod, ih, hunit]
    have hlt : 3 ^ (s + 2) - 1 < 3 ^ (s + 2) := by omega
    have hmod : (3 ^ (s + 2) - 1) % 3 ^ (s + 2) = 3 ^ (s + 2) - 1 := Nat.mod_eq_of_lt hlt
    by_cases hb : b % 2 = 0
    · have hb1 : (b + 1) % 2 ≠ 0 := by omega
      rw [if_pos hb, if_neg hb1, Nat.one_mul, hmod]
    · have hb0 : (b + 1) % 2 = 0 := by omega
      rw [if_neg hb, if_pos hb0, Nat.mul_mod, hmod, op114_n13_square_of_minus_one (3 ^ (s + 2)) hm,
        Nat.add_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)

/-! ## 5. EQ6 — THE CASCADE LIFTING `L(s,b,k) = Q_s(b) mod 3^k` (master §6) -/

/-- **EQ6, THE CASCADE LIFTING** (EQ:202-206) with `Q_s(b) = gstNavigationConstant s b = 4^(3^s b)/3^(s+1)`
(L5102; the quotient form is `op114_n13_lifting_eq_quotient`).
LABEL: RESTATEMENT of EQ:202 as a definition (EQ6, in the monolith's `gstNavigationConstant`).
-/
def op114_n13_cascade_lifting (s b k : Nat) : Nat := gstNavigationConstant s b % 3 ^ k

/-- `(1 + M)^b = 1 + M·b + M·M·u` for some `u`: the first-order expansion, exact to depth two.
LABEL: NEW (induction on `b`; no binomial law). -/
theorem op114_n13_one_add_pow (M : Nat) : ∀ b : Nat, ∃ u : Nat, (1 + M) ^ b = 1 + M * b + M * M * u := by
  intro b
  induction b with
  | zero => exact ⟨0, by rw [Nat.pow_zero]; omega⟩
  | succ b ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u + b + M * u, ?_⟩
    rw [Nat.pow_add, Nat.pow_one, hu, Nat.mul_add, Nat.mul_one]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_assoc M b M, Nat.mul_comm b M, ← Nat.mul_assoc M M b]
    rw [Nat.mul_assoc (M * M) u M, Nat.mul_comm u M]
    rw [Nat.mul_add M b 1, Nat.mul_one, Nat.mul_add (M * M) (u + b) (M * u), Nat.mul_add (M * M) u b]
    omega

/-- `(p·c)·b + (p·c)·(p·c)·u = p·(c·b + p·c·c·u)`: the mass split of the first-order expansion.
LABEL: NEW (core `Nat` reassociation). -/
theorem op114_n13_mass_split (p c b u : Nat) : (p * c) * b + (p * c) * (p * c) * u = p * (c * b + p * c * c * u) := by
  rw [Nat.mul_add, Nat.mul_assoc p c b, Nat.mul_assoc (p * c) (p * c) u, Nat.mul_assoc p c u,
    Nat.mul_assoc p c (p * (c * u)), Nat.mul_assoc p c c, Nat.mul_assoc p (c * c) u,
    Nat.mul_left_comm c p (c * u), Nat.mul_assoc c c u]

/-- **THE PURE-POWER SPLIT** (the exact content of EQ:206 at level `s`): `4^(3^s b) = 1 + 3^(s+1)·T` with
`T = c s · b + 3^(s+1) · c s · c s · u`.  LABEL: NEW (L371 `lte_identity` × `op114_n13_one_add_pow`). -/
theorem op114_n13_pure_power_split (s b : Nat) (hs : 1 ≤ s) :
    ∃ u : Nat, 4 ^ (3 ^ s * b) = 1 + 3 ^ (s + 1) * (c s * b + 3 ^ (s + 1) * c s * c s * u) := by
  obtain ⟨u, hu⟩ := op114_n13_one_add_pow (3 ^ (s + 1) * c s) b
  refine ⟨u, ?_⟩
  rw [Nat.pow_mul, lte_identity s hs, hu, ← op114_n13_mass_split, Nat.add_assoc]

/-- **THE EXACT PURE-POWER EQUATION** (EQ:491) `1 + 3^(s+1) Q_s(b) = 4^(3^s b)`.
LABEL: RESTATEMENT of EQ:491 (from the pure-power split). -/
theorem op114_n13_pure_power_equation (s b : Nat) (hs : 1 ≤ s) :
    4 ^ (3 ^ s * b) = 1 + 3 ^ (s + 1) * gstNavigationConstant s b := by
  obtain ⟨u, hu⟩ := op114_n13_pure_power_split s b hs
  have hgt : 1 < 3 ^ (s + 1) := Nat.one_lt_pow (n := s + 1) (a := 3) (by omega) (by decide : (1 : Nat) < 3)
  have : gstNavigationConstant s b = c s * b + 3 ^ (s + 1) * c s * c s * u := by
    unfold gstNavigationConstant
    rw [hu, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : (0 : Nat) < 3)), Nat.div_eq_of_lt hgt,
      Nat.zero_add]
  rw [this, hu]

/-- **EQ6 IS BOSS'S QUOTIENT FORM** (EQ:206) `Q_s(b) = (4^(3^s b) - 1)/3^(s+1)`.
LABEL: RESTATEMENT of EQ:206 (from the pure-power equation). -/
theorem op114_n13_lifting_eq_quotient (s b : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s b = (4 ^ (3 ^ s * b) - 1) / 3 ^ (s + 1) := by
  rw [op114_n13_pure_power_equation s b hs, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : (0 : Nat) < 3))]

/-- **EQ6 AT `b = 1` IS THE C-TOWER** (EQ6 ↔ EQ1's exact tower): `Q_s(1) = c s`.
LABEL: RESTATEMENT of L371 `lte_identity` (read as a Navigation Constant). -/
theorem op114_n13_lifting_one (s : Nat) (hs : 1 ≤ s) : gstNavigationConstant s 1 = c s := by
  have h := lte_identity s hs
  have hgt : 1 < 3 ^ (s + 1) := Nat.one_lt_pow (n := s + 1) (a := 3) (by omega) (by decide : (1 : Nat) < 3)
  unfold gstNavigationConstant
  rw [Nat.mul_one]
  have hdiv : (1 + 3 ^ (s + 1) * c s) / 3 ^ (s + 1) = c s := by
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : (0 : Nat) < 3)), Nat.div_eq_of_lt hgt, Nat.zero_add]
  rw [h]
  exact hdiv

/-- Two ternary rows below `3^(s+1)` everything is zero modulo nine.  LABEL: NEW. -/
theorem op114_n13_nine_dvd_pow (s X : Nat) (hs : 1 ≤ s) : (3 ^ (s + 1) * X) % 9 = 0 := by
  have hp : 3 ^ (s + 1) = 9 * 3 ^ (s - 1) := by
    rw [show s + 1 = (s - 1) + 2 from by omega, Nat.pow_add, show (3 : Nat) ^ 2 = 9 from by decide,
      Nat.mul_comm (3 ^ (s - 1)) 9]
  rw [hp, Nat.mul_assoc, Nat.mul_mod_right]

/-- **THE TWO-TRIT DEPTH** (EQ:222-236): `Q_s(b) ≡ 7·b (mod 9)` — `A_t = 4^(3^t) ≡ 1 (mod 9)` and
`c_t ≡ 7 (mod 9)`.  LABEL: RESTATEMENT of EQ:224 (the pure-power split × L413 `c_mod9_all`). -/
theorem op114_n13_lifting_two_trit (s b : Nat) (hs : 1 ≤ s) : gstNavigationConstant s b % 9 = (7 * b) % 9 := by
  obtain ⟨u, hu⟩ := op114_n13_pure_power_split s b hs
  have hgt : 1 < 3 ^ (s + 1) := Nat.one_lt_pow (n := s + 1) (a := 3) (by omega) (by decide : (1 : Nat) < 3)
  have hQ : gstNavigationConstant s b = c s * b + 3 ^ (s + 1) * c s * c s * u := by
    unfold gstNavigationConstant
    rw [hu, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : (0 : Nat) < 3)), Nat.div_eq_of_lt hgt,
      Nat.zero_add]
  have hprod : 3 ^ (s + 1) * c s * c s * u = 3 ^ (s + 1) * (c s * (c s * u)) := by
    rw [Nat.mul_assoc (3 ^ (s + 1) * c s) (c s) u, Nat.mul_assoc (3 ^ (s + 1)) (c s) (c s * u)]
  have hzero : (3 ^ (s + 1) * c s * c s * u) % 9 = 0 := by
    rw [hprod, op114_n13_nine_dvd_pow s _ hs]
  have h7 : c s % 9 = 7 := by
    rw [show s = s - 1 + 1 from by omega]
    exact c_mod9_all (s - 1)
  rw [hQ, Nat.add_mod, hzero, Nat.add_zero, Nat.mul_mod (c s) b 9, Nat.mul_mod 7 b 9, h7,
    Nat.mod_eq_of_lt (by decide : (7 : Nat) < 9), Nat.mod_mod]

/-- **ONE TRIT**: `Q_s(b) ≡ b (mod 3)` — the next origin trit is the next physical trit (EQ:236 at depth one).
LABEL: RESTATEMENT of EQ:236 at depth one (from the two-trit law). -/
theorem op114_n13_lifting_mod_three (s b : Nat) (hs : 1 ≤ s) : gstNavigationConstant s b % 3 = b % 3 := by
  have h := op114_n13_lifting_two_trit s b hs
  have hdvd : 3 ∣ 9 := by
    rw [show (9 : Nat) = 3 * 3 from by decide]
    exact Nat.dvd_mul_right 3 3
  have h1 := Nat.mod_mod_of_dvd (gstNavigationConstant s b) hdvd
  have h2 := Nat.mod_mod_of_dvd (7 * b) hdvd
  rw [h] at h1
  rw [← h1, h2, Nat.mul_mod]
  omega

/-- The quotient form at level zero (no hypothesis): `Q_0(K) = 4^K / 3`.  LABEL: NEW (definitional). -/
theorem op114_n13_lifting_eq_quotient_zero (K : Nat) : gstNavigationConstant 0 K = 4 ^ K / 3 := by
  unfold gstNavigationConstant
  rw [Nat.pow_zero, Nat.zero_add, Nat.pow_one, Nat.one_mul]

/-- **EQ6 AT LEVEL ZERO IS THE WORD OF `4^K`** (EQ:491 at `s = 0`): `Q_0(K) = 4^K / 3` and the digits of `4^K`
from position one up are the digits of the Navigation Constant at level zero.  So Boss's nested ternary phase
address at level zero carries the whole ternary word of the pure power.
LABEL: NEW (definitional: `gstNavigationConstant 0 K = 4^(3^0 * K) / 3`). -/
theorem op114_n13_lifting_zero_is_power_word (K p : Nat) :
    gstNavigationConstant 0 K = 4 ^ K / 3 ∧ digit3 (4 ^ K) (p + 1) = digit3 (gstNavigationConstant 0 K) p := by
  refine ⟨op114_n13_lifting_eq_quotient_zero K, ?_⟩
  rw [op114_n13_lifting_eq_quotient_zero K, op114_n13_digit_shift]

/-- `4^K ≡ 1 (mod 3)`: the origin trit of every pure power of four is one.
LABEL: NEW (induction on `K`). -/
theorem op114_n13_four_pow_mod_three (K : Nat) : 4 ^ K % 3 = 1 := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- **THE TARGET IS A STATEMENT ABOUT EQ6 AT LEVEL ZERO**: `4^K` has a ternary digit two exactly when the
level-zero Navigation Constant `Q_0(K)` has one.  (The target — for `K ≥ 5` — is not proved here.)
LABEL: NEW (composition). -/
theorem op114_n13_power_two_iff_level_zero (K : Nat) :
    hasTernaryTwo (4 ^ K) = true ↔ hasTernaryTwo (gstNavigationConstant 0 K) = true := by
  rw [op114_n13_has_two_iff (4 ^ K), op114_n13_has_two_iff (gstNavigationConstant 0 K)]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h
    rcases p with _ | p
    · unfold digit3 at hp
      rw [Nat.pow_zero, Nat.div_one, op114_n13_four_pow_mod_three] at hp
      exact absurd hp (by decide)
    · exact ⟨p, (op114_n13_lifting_zero_is_power_word K p).2 ▸ hp⟩
  · intro h
    obtain ⟨p, hp⟩ := h
    exact ⟨p + 1, (op114_n13_lifting_zero_is_power_word K p).2.symm ▸ hp⟩

/-! ## 6. EQ8 `Π(n)` and EQ11 `Σ(n)`: the scale / valuation bridge (master §5) -/

/-- **EQ8, THE INFINITE PARADOX VALUATION** (EQ:168) `Π(n) = v3(n² - 1) + v3(n + 1) + v3(n - 1)`.
LABEL: RESTATEMENT of EQ:168 as a definition (EQ8).
-/
def op114_n13_infinite_paradox_valuation (n : Nat) : Nat := v3 (n * n - 1) + v3 (n + 1) + v3 (n - 1)

/-- **EQ11, THE BRIDGE SINGULARITY** (EQ:186) `Σ(n) = v3(n) - v2(n)`, over the integers (`v2` is the monolith's
`v2r`, L1102).
LABEL: RESTATEMENT of EQ:186 as a definition (EQ11; `v2` is the monolith's `v2r`).
-/
def op114_n13_bridge_singularity (n : Nat) : Int := (v3 n : Int) - (v2r n : Int)

/-- `3 | x·y` iff `3 | x` or `3 | y` (nine residue cases).  LABEL: NEW. -/
theorem op114_n13_three_dvd_mul (x y : Nat) : (x * y) % 3 = 0 ↔ x % 3 = 0 ∨ y % 3 = 0 := by
  rw [Nat.mul_mod]
  have hx : x % 3 < 3 := Nat.mod_lt _ (by decide)
  have hy : y % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;>
    rcases (by omega : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2) with k | k | k <;>
    rw [h, k] <;> decide

/-- **A FACTOR COPRIME TO THREE DOES NOT CHANGE THE TERNARY VALUATION**: `v3 (x·y) = v3 x` when `3 ∤ y`.
LABEL: NEW (strong induction on `x`; L2550 `v3_succ_of_div3`, L2546 `v3_zero_of_not_div3`). -/
theorem op114_n13_v3_mul_coprime (x y : Nat) (hy : 0 < y) (h3 : y % 3 ≠ 0) : v3 (x * y) = v3 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · rw [hx, Nat.zero_mul, v3.eq_def, if_pos rfl]
    · have hx0 : 0 < x := by omega
      by_cases hx3 : x % 3 = 0
      · have hxv : v3 x = 1 + v3 (x / 3) := v3_succ_of_div3 x hx0 hx3
        have hdiv : x / 3 * 3 = x := by
          have h := Nat.div_add_mod x 3
          rw [hx3, Nat.add_zero] at h
          omega
        have hxy : x * y = 3 * ((x / 3) * y) := by
          calc x * y = (x / 3 * 3) * y := by rw [hdiv]
            _ = 3 * ((x / 3) * y) := by rw [Nat.mul_comm (x / 3) 3, Nat.mul_assoc]
        have hxy0 : 0 < (x / 3) * y := Nat.mul_pos (Nat.div_pos (by omega) (by decide)) hy
        rw [hxy, v3_succ_of_div3 (3 * ((x / 3) * y)) (by omega) (Nat.mul_mod_right _ _),
          Nat.mul_div_cancel_left _ (by decide : (0 : Nat) < 3),
          ih (x / 3) (Nat.div_lt_self hx0 (by decide : 1 < 3)), hxv]
      · have hxy : (x * y) % 3 ≠ 0 := by
          intro h
          rw [op114_n13_three_dvd_mul] at h
          rcases h with h | h
          · exact hx3 h
          · exact h3 h
        rw [v3_zero_of_not_div3 (x * y) (Nat.mul_pos hx0 hy) hxy, v3_zero_of_not_div3 x hx0 hx3]

/-- **A POWER OF THREE ADDS ITS EXPONENT**: `v3 (3^m · z) = m + v3 z`.
LABEL: NEW (induction on `m`; L2550 `v3_succ_of_div3`). -/
theorem op114_n13_v3_three_pow_mul (m z : Nat) (hz : 0 < z) : v3 (3 ^ m * z) = m + v3 z := by
  induction m with
  | zero => rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | succ m ih =>
    have hz' : 0 < 3 ^ m * z := Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 3)) hz
    rw [Nat.pow_succ', Nat.mul_assoc, v3_succ_of_div3 (3 * (3 ^ m * z)) (by omega) (Nat.mul_mod_right _ _),
      Nat.mul_div_cancel_left _ (by decide : (0 : Nat) < 3), ih]
    omega

/-- **EQ8 IS TWICE THE VALUATION OF `n² - 1`** (EQ:170-172): for `n > 1`, `v3(n² - 1) = v3(n - 1) + v3(n + 1)`
and so `Π(n) = 2·v3(n² - 1)`.  LABEL: RESTATEMENT of EQ:172 (`n² - 1 = (n - 1)(n + 1)` × the coprime law). -/
theorem op114_n13_paradox_valuation_double (n : Nat) (hn : 2 ≤ n) :
    op114_n13_infinite_paradox_valuation n = 2 * v3 (n * n - 1) := by
  have hle : n ≤ n * n := Nat.le_mul_of_pos_right n (by omega)
  have hsq : (n - 1) * (n + 1) + 1 = n * n := by
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul, Nat.add_assoc,
      Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hle]
  have hsplit : (n - 1) * (n + 1) = n * n - 1 := by omega
  have hn1 : 0 < n - 1 := by omega
  have hn1' : 0 < n + 1 := by omega
  by_cases h : (n - 1) % 3 = 0
  · have hn1v : v3 (n - 1) = 1 + v3 ((n - 1) / 3) := v3_succ_of_div3 _ hn1 h
    have hnp1 : (n + 1) % 3 ≠ 0 := by omega
    have hv : v3 (n * n - 1) = v3 (n - 1) := by
      rw [← hsplit, op114_n13_v3_mul_coprime (n - 1) (n + 1) hn1' hnp1]
    unfold op114_n13_infinite_paradox_valuation
    rw [hv, v3_zero_of_not_div3 (n + 1) hn1' hnp1]
    omega
  · by_cases h' : (n + 1) % 3 = 0
    · have hnm1 : (n - 1) % 3 ≠ 0 := by omega
      have hv : v3 (n * n - 1) = v3 (n + 1) := by
        rw [← hsplit, Nat.mul_comm, op114_n13_v3_mul_coprime (n + 1) (n - 1) hn1 hnm1]
      unfold op114_n13_infinite_paradox_valuation
      rw [hv, v3_zero_of_not_div3 (n - 1) hn1 hnm1]
      omega
    · have hprod : (n * n - 1) % 3 ≠ 0 := by
        intro h
        rw [← hsplit] at h
        rw [op114_n13_three_dvd_mul] at h
        omega
      unfold op114_n13_infinite_paradox_valuation
      rw [v3_zero_of_not_div3 (n * n - 1) (by omega) hprod, v3_zero_of_not_div3 (n - 1) hn1 h,
        v3_zero_of_not_div3 (n + 1) hn1' h']
      try omega

/-- **THE SCALE OF THE BRIDGE** (EQ:174-176): `v3(8^(2a) - 1) = 2 + v3(a)`.  Through `8^(2a) = 4^(3a)` and
`a = 3^s b` this is EQ6 at level `s + 1`: `8^(2a) - 1 = 3^(s+2)·Q_(s+1)(b)` with `3 ∤ Q_(s+1)(b)`.
This is the arrow EQ5 ↔ EQ8 through EQ6.  LABEL: RESTATEMENT of EQ:176 (EQ6 × the valuation laws). -/
theorem op114_n13_v3_eight_pow (a : Nat) (ha : 0 < a) : v3 (8 ^ (2 * a) - 1) = 2 + v3 a := by
  have hvd := pow_v3_dvd a ha
  have hdm : a / 3 ^ v3 a * 3 ^ v3 a = a := Nat.div_mul_cancel hvd
  have hb : 0 < a / 3 ^ v3 a := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [h0, Nat.zero_mul] at hdm
    omega
  have hb3 : (a / 3 ^ v3 a) % 3 ≠ 0 := v3_maximal a ha
  have hkey : 3 * a = 3 ^ (v3 a + 1) * (a / 3 ^ v3 a) := by
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_comm (3 ^ v3 a) (a / 3 ^ v3 a), hdm]
  rw [op114_n13_eight_pow_eq_four_pow, hkey, op114_n13_pure_power_equation _ _ (by omega),
    Nat.add_sub_cancel_left]
  have hQ : 0 < gstNavigationConstant (v3 a + 1) (a / 3 ^ v3 a) := by
    have h := op114_n13_lifting_mod_three (v3 a + 1) (a / 3 ^ v3 a) (by omega)
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [h0] at h
    omega
  rw [op114_n13_v3_three_pow_mul (v3 a + 2) _ hQ]
  have hQ3 : v3 (gstNavigationConstant (v3 a + 1) (a / 3 ^ v3 a)) = 0 := by
    apply v3_zero_of_not_div3 _ hQ
    rw [op114_n13_lifting_mod_three _ _ (by omega)]
    exact hb3
  rw [hQ3]
  omega

/-- **EQ8 ON THE BRIDGE BASE** (EQ:180): `Π(8^a) = 2·(2 + v3 a)`; for `a = 3^s b` EQ8 gives the exact ternary
scale `s + 2` (EQ:182).  LABEL: RESTATEMENT of EQ:180 (the two laws above). -/
theorem op114_n13_paradox_valuation_eight_pow (a : Nat) (ha : 0 < a) :
    op114_n13_infinite_paradox_valuation (8 ^ a) = 2 * (2 + v3 a) := by
  have h8a : 8 ^ a = 2 ^ (3 * a) := by
    rw [show (8 : Nat) = 2 ^ 3 from by decide, Nat.pow_mul]
  have h8 : 2 ≤ 8 ^ a := by
    rw [h8a]
    have h1 : (2 : Nat) ^ 1 = 2 := by decide
    have h2 : (2 : Nat) ^ 1 ≤ 2 ^ (3 * a) :=
      Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) (by omega)
    omega
  have hsq : 8 ^ a * 8 ^ a = 8 ^ (2 * a) := by
    rw [← Nat.mul_pow, show (8 : Nat) * 8 = 8 ^ 2 from by decide, Nat.pow_mul]
  rw [op114_n13_paradox_valuation_double (8 ^ a) h8, hsq, op114_n13_v3_eight_pow a ha]

/-- **EQ8 + EQ11 RECOVER BOTH VALUATIONS** (EQ:188): `2·v3(a) = Π(8^a) - 4` and `v2(a) = v3(a) - Σ(a)`.
LABEL: RESTATEMENT of EQ:188 (the two laws above). -/
theorem op114_n13_valuations_recovered (a : Nat) (ha : 0 < a) :
    (2 * v3 a : Int) = (op114_n13_infinite_paradox_valuation (8 ^ a) : Int) - 4 ∧
      (v2r a : Int) = (v3 a : Int) - op114_n13_bridge_singularity a := by
  have h := op114_n13_paradox_valuation_eight_pow a ha
  unfold op114_n13_bridge_singularity
  omega

/-- **EQ8 GIVES THE TERNARY SCALE OF EQ6** (EQ:182): for `a = 3^s b` with `3 ∤ b`, `v3 a = s`, so
`Π(8^a) = 2·(s + 2)`: the scale index of EQ6 is read off the bridge valuation.
LABEL: RESTATEMENT of EQ:182. -/
theorem op114_n13_scale_of_paradox_valuation (s b : Nat) (hb : 0 < b) (hb3 : b % 3 ≠ 0) :
    op114_n13_infinite_paradox_valuation (8 ^ (3 ^ s * b)) = 2 * (s + 2) := by
  have hv : v3 (3 ^ s * b) = s := by
    rw [op114_n13_v3_three_pow_mul s b hb, v3_zero_of_not_div3 b hb hb3, Nat.add_zero]
  rw [op114_n13_paradox_valuation_eight_pow _ (Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 3)) hb), hv]
  omega

/-! ## 7. EQ9 — THE CARDINAL-WORLD DIGIT-TWO DECOMPOSITION DENSITY `𝒞(n)` (master §12) -/

/-- `Σ_{k<n} f k`: a bounded row sum.
LABEL: NEW (definition of a bounded row sum).
-/
def op114_n13_sum (f : Nat → Nat) (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n+1 => op114_n13_sum f n + f n

-- LABEL: NEW (definitional).
theorem op114_n13_sum_zero (f : Nat → Nat) : op114_n13_sum f 0 = 0 := rfl

-- LABEL: NEW (definitional).
theorem op114_n13_sum_succ (f : Nat → Nat) (n : Nat) : op114_n13_sum f (n+1) = op114_n13_sum f n + f n := rfl

/-- **EQ9, THE NUMERATOR OF THE CARDINAL-WORLD DIGIT-TWO DECOMPOSITION DENSITY** (EQ:392):
`𝒞(n) = #{k < n : k has digit2 ∧ n - k has digit2} / n`; the density is the pair `(count n, n)`.
LABEL: RESTATEMENT of EQ:392 as a definition (the numerator of EQ9).
-/
def op114_n13_cardinal_count (n : Nat) : Nat :=
  op114_n13_sum (fun k => if hasTernaryTwo k && hasTernaryTwo (n - k) then 1 else 0) n

/-- The row sums are monotone.  LABEL: NEW. -/
theorem op114_n13_sum_mono (f : Nat → Nat) : ∀ {m n : Nat}, m ≤ n → op114_n13_sum f m ≤ op114_n13_sum f n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
      rw [op114_n13_sum_succ]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- A row sum of indicators is at most its length.  LABEL: NEW. -/
theorem op114_n13_sum_le (f : Nat → Nat) (hf : ∀ k, f k ≤ 1) : ∀ n : Nat, op114_n13_sum f n ≤ n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [op114_n13_sum_succ]
    have := hf n
    omega

/-- `𝒞(n) ≤ 1`: the count of two-sided BIG2 decompositions is at most `n`.  LABEL: NEW. -/
theorem op114_n13_cardinal_count_le (n : Nat) : op114_n13_cardinal_count n ≤ n := by
  unfold op114_n13_cardinal_count
  apply op114_n13_sum_le
  intro k
  by_cases h : (hasTernaryTwo k && hasTernaryTwo (n - k)) = true
  · rw [if_pos h]
    try omega
  · rw [if_neg h]
    try omega

/-- **THE QUIET EXCEPTIONS OF THE REPOSITORY** (Boss's `4^1`, `4^4`): `4 = 11_3` and `256 = 100111_3` have no
ternary digit two.  LABEL: NEW (closed numerals). -/
theorem op114_n13_quiet_exceptions : (∀ q : Nat, digit3 4 q ≠ 2) ∧ (∀ q : Nat, digit3 256 q ≠ 2) := by
  refine ⟨op114_n13_shift_is_partial.1, ?_⟩
  have h6 : ∀ q : Nat, q < 6 → digit3 256 q ≠ 2 := by decide
  intro q
  rcases Nat.lt_or_ge q 6 with hq | hq
  · exact h6 q hq
  · have h729 : 729 ≤ 3 ^ q :=
      Nat.le_of_dvd (Nat.pow_pos (by decide : (0 : Nat) < 3)) (Nat.pow_dvd_pow 3 hq)
    have hlt : 256 < 3 ^ q := by omega
    unfold digit3
    rw [Nat.div_eq_of_lt hlt]
    decide

/-- `hasTernaryTwo 2 = true`.  LABEL: RESTATEMENT of L3414 `hasTernaryTwo_of_digit` (closed numeral). -/
theorem op114_n13_has_two_two : hasTernaryTwo 2 = true := hasTernaryTwo_of_digit 2 0 (by decide)

/-- **THE ARROW EQ9 → A POINTWISE SEPARATOR FAILS** (EQ:394 "by itself it does not identify the specific
canonical power orbit"): the Quiet number `4 = 11_3` (no ternary digit two) has the two-sided BIG2 decomposition
`4 = 2 + 2` with `2 = 2_3` on both sides, so `1 ≤ 𝒞(4)·4`.  LABEL: NEW (counterexample). -/
theorem op114_n13_cardinal_count_quiet_four : 1 ≤ op114_n13_cardinal_count 4 := by
  have htwo : (if hasTernaryTwo 2 && hasTernaryTwo (4 - 2) then (1 : Nat) else 0) = 1 := by
    rw [op114_n13_has_two_two]
    try exact (if_pos rfl)
  unfold op114_n13_cardinal_count
  show op114_n13_sum (fun k => if hasTernaryTwo k && hasTernaryTwo (4 - k) then (1 : Nat) else 0) (3 + 1) ≥ 1
  rw [op114_n13_sum_succ]
  have h3 : op114_n13_sum (fun k => if hasTernaryTwo k && hasTernaryTwo (4 - k) then (1 : Nat) else 0) 3
      = op114_n13_sum (fun k => if hasTernaryTwo k && hasTernaryTwo (4 - k) then (1 : Nat) else 0) 2
        + (if hasTernaryTwo 2 && hasTernaryTwo (4 - 2) then (1 : Nat) else 0) := op114_n13_sum_succ _ 2
  rw [h3, htwo]
  omega

/-! ## 8. EQ10 — THE WEIGHTED RESIDUE SUM `ℰ(a,k)`, the cross-world evaluation and the world projection
(master §7-§9), in the typed object of N6 -/

/-- **EQ10, THE WEIGHTED NORMALIZED RESIDUE SUM FOR `4^a`** (EQ:45): MY10's `op114_my10_eres` at the pure power
`4^a` (`Σ_{p<k} 6^(k-1-p)·(4^a mod 3^(p+1))`).
LABEL: RESTATEMENT of EQ:45 as a definition (EQ10, through MY10 `op114_my10_eres`).
-/
def op114_n13_weighted_residue_sum (a k : Nat) : Nat := op114_my10_eres (4 ^ a) k

/-- `4^K = 2^(2K) < 3^(2K+1)`: every pure power of four fits a ternary block of `2K+1` rows.
LABEL: NEW (closed numerals + `Nat.pow_lt_pow_left`). -/
theorem op114_n13_four_pow_lt (K : Nat) : 4 ^ K < 3 ^ (2 * K + 1) := by
  have h1 : 4 ^ K = 2 ^ (2 * K) := by
    rw [show (4 : Nat) = 2 ^ 2 from by decide, Nat.pow_mul]
  have hp : (3 : Nat) ^ (2 * K + 1) = 3 * 3 ^ (2 * K) := by
    rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm (3 ^ (2 * K)) 3]
  rw [h1, hp]
  have h2 : 2 ^ (2 * K) ≤ 3 ^ (2 * K) := Nat.pow_le_pow_left (by decide : (2 : Nat) ≤ 3) (2 * K)
  have hx : 0 < 3 ^ (2 * K) := Nat.pow_pos (by decide : (0 : Nat) < 3)
  omega

/-- `4·4^K = 4^(K+1) < 3^(2K+2)`: the child world fits a ternary block of `2K+2` rows.
LABEL: NEW (closed numerals + `Nat.pow_lt_pow_left`). -/
theorem op114_n13_child_lt (K : Nat) : 4 * 4 ^ K < 3 ^ (2 * K + 2) := by
  have hp : (3 : Nat) ^ (2 * K + 2) = 9 * 3 ^ (2 * K) := by
    rw [Nat.pow_add, show (3 : Nat) ^ 2 = 9 from by decide, Nat.mul_comm (3 ^ (2 * K)) 9]
  have hq : 4 * 4 ^ K = 4 * 2 ^ (2 * K) := by
    rw [show (4 : Nat) ^ K = 2 ^ (2 * K) from by rw [show (4 : Nat) = 2 ^ 2 from by decide, Nat.pow_mul]]
  rw [hp, hq]
  have h2 : 2 ^ (2 * K) ≤ 3 ^ (2 * K) := Nat.pow_le_pow_left (by decide : (2 : Nat) ≤ 3) (2 * K)
  have h4a : 4 * 2 ^ (2 * K) ≤ 4 * 3 ^ (2 * K) := Nat.mul_le_mul_left 4 h2
  have hx : 0 < 3 ^ (2 * K) := Nat.pow_pos (by decide : (0 : Nat) < 3)
  omega

/-- **THE CROSS-WORLD EVALUATION AT THE PURE POWER** (EQ:256 `ℰ_∞(R) = (2/5)·D_R(1/2)` at `R = 4^K`), exact
integer form on the block `2K+1`: `5·ℰ(K, 2K+1) + 4^K = 2·3^(2K+1)·D_(4^K)(1/2)`.
LABEL: RESTATEMENT of EQ:256 (MY10 `op114_my10_cross_world_of_lt` at `R = 4^K`). -/
theorem op114_n13_cross_world_power (K : Nat) :
    5 * op114_n13_weighted_residue_sum K (2 * K + 1) + 4 ^ K
      = 2 * 3 ^ (2 * K + 1) * op114_my10_bsum (digit3 (4 ^ K)) (2 * K + 1) :=
  op114_my10_cross_world_of_lt (4 ^ K) (2 * K) (op114_n13_four_pow_lt K)

/-- **THE WORLD PROJECTION OF THE PURE-POWER WORLD**, cleared (EQ:332 at `R = 4^K`, block `2K+2`, every
cardinality `κ`): `4·D = E + (κ-1)·C`.  LABEL: RESTATEMENT of EQ:332 (MY10 `op114_my10_world_projection_of_lt`). -/
theorem op114_n13_world_projection_power (K κ : Nat) (hκ : 1 ≤ κ) :
    4 * op114_my10_wsum (digit3 (4 ^ K)) κ (2 * K + 2)
      = op114_my10_wsum (digit3 (4 * (4 ^ K))) κ (2 * K + 2)
        + (κ - 1) * op114_my10_wsum (carry4 (4 ^ K)) κ (2 * K + 2) :=
  op114_my10_world_projection_of_lt (4 ^ K) κ (2 * K + 2) hκ (op114_n13_child_lt K)

/-- **THE WORLD PROJECTION IN THE TYPED OBJECT, RESTATED** (N6 `op114_n6_world_projection_cleared`, the Exotic
Space of Ternary of one world).  LABEL: RESTATEMENT of N6 L271 (imported and restated). -/
theorem op114_n13_world_projection_typed (R : Nat) (E : N6ExoticSpace R) (K N : Nat) (hK : 1 ≤ K)
    (hN : carry4 R N = 0) :
    4 * op114_my10_wsum (digit3 R) K N
      = op114_my10_wsum (digit3 (4 * R)) K N + (K - 1) * op114_my10_wsum (carry4 R) K N :=
  op114_n6_world_projection_cleared R E K N hK hN

/-- **THE FACTORS FIVE AND SEVEN OF THE PURE-POWER WORLD** (EQ:311-318 `35 = 5·7 = 6² - 1`): at `K = 6`
(`x = 1/2`) the factor is `5`, at `K = 8` (`x = 3/8`, the bridge base) the factor is `7`.
LABEL: RESTATEMENT of EQ:317-318 (N6 `op114_n6_factor_five`, `op114_n6_factor_seven` at `R = 4^K`). -/
theorem op114_n13_factors_five_seven_power (K : Nat) (E : N6ExoticSpace (4 ^ K)) :
    (4 * op114_my10_wsum (digit3 (4 ^ K)) 6 (2 * K + 2)
        = op114_my10_wsum (digit3 (4 * (4 ^ K))) 6 (2 * K + 2)
          + 5 * op114_my10_wsum (carry4 (4 ^ K)) 6 (2 * K + 2)) ∧
    (4 * op114_my10_wsum (digit3 (4 ^ K)) 8 (2 * K + 2)
        = op114_my10_wsum (digit3 (4 * (4 ^ K))) 8 (2 * K + 2)
          + 7 * op114_my10_wsum (carry4 (4 ^ K)) 8 (2 * K + 2)) := by
  have hzero : carry4 (4 ^ K) (2 * K + 2) = 0 :=
    op114_my10_carry4_eq_zero_of_lt (4 ^ K) (2 * K + 2) (op114_n13_child_lt K)
  exact ⟨op114_n6_factor_five (4 ^ K) E (2 * K + 2) hzero, op114_n6_factor_seven (4 ^ K) E (2 * K + 2) hzero⟩

/-- **EQ10 IS THE GLOBAL CARRY-FLUX POTENTIAL OF THE PURE-POWER WORLD** (EQ:277): `4·ℰ(K) = ℰ(K+1) + 2·3^N·C_R(1/2)`
on the block `N = 2K+2` — the cross-world evaluation of the parent minus that of the child is the binary carry
potential.  LABEL: RESTATEMENT of EQ:277 (MY10 `op114_my10_carry_flux_potential` at `R = 4^K`). -/
theorem op114_n13_carry_flux_power (K : Nat) :
    4 * op114_n13_weighted_residue_sum K (2 * K + 2)
      = op114_n13_weighted_residue_sum (K + 1) (2 * K + 2)
        + 2 * 3 ^ (2 * K + 2) * op114_my10_bsum (carry4 (4 ^ K)) (2 * K + 2) := by
  have h := op114_my10_carry_flux_potential (4 ^ K) (2 * K + 1) (op114_n13_child_lt K)
  unfold op114_n13_weighted_residue_sum
  have he : 4 * 4 ^ K = 4 ^ (K + 1) := (Nat.pow_succ' (m := 4) (n := K)).symm
  rw [he] at h
  have hn : 2 * K + 1 + 1 = 2 * K + 2 := by omega
  rw [hn] at h
  exact h

/-- **THE EXACT CARRY RECURRENCE INSIDE EQ7** (EQ:382 "the exact carry recurrence inside EQ7 is valid GST
mechanics"): the ×4 cell law of the world, restated.  LABEL: RESTATEMENT of EQ:382 (PF `op114_pf_cell_mass`). -/
theorem op114_n13_cell_mass (R p : Nat) :
    carry4 R p + 4 * digit3 R p = digit3 (4 * R) p + 3 * carry4 R (p + 1) :=
  op114_pf_cell_mass R p

/-! ## 9. EQ1 — what is exact about the Cascade Omega (master §10) -/

/-- **THE REPOSITORY'S `c_stable` IS THE EXACT C-TOWER** (EQ:360-372): Boss's indexing defect belongs to the
source helper; the monolith's `c_stable k = c (k+1) % 3^k` agrees with every tower level `s ≥ k+1` modulo `3^k`
(L2833), agrees with every level `s ≥ k+1` modulo `3^k`, passes the depth-two test (`c_stable 2 = 7`, L1227) and carries the bridge signature at every depth
`k ≥ 2`: `c_stable k % 9 = 7`.  So a repaired `Ξ(R)` using the exact tower may use the repository's `c_stable`.
LABEL: RESTATEMENT of L2833 `c_mod_eq_c_stable` and L413 `c_mod9_all`. -/
theorem op114_n13_cstable_is_tower :
    c_stable 2 = 7 ∧ (∀ s k : Nat, k + 1 ≤ s → c s % 3 ^ k = c_stable k) ∧
      ∀ k : Nat, 2 ≤ k → c_stable k % 9 = 7 ∧ c_stable k % 3 = 1 := by
  refine ⟨c_stable_2, fun s k hsk => c_mod_eq_c_stable s k hsk, ?_⟩
  intro k hk
  have hdef : c_stable k = c (k + 1) % 3 ^ k := rfl
  have h9 : c (k + 1) % 9 = 7 := c_mod9_all k
  have h3 : c (k + 1) % 3 = 1 := c_mod3 (k + 1) (by omega)
  refine ⟨?_, ?_⟩
  · rw [hdef, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hk), h9]
  · rw [hdef, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k)), h3]

#print axioms op114_n13_dsum_zero
#print axioms op114_n13_dsum_succ
#print axioms op114_n13_digit_shift
#print axioms op114_n13_residue_eq_dsum
#print axioms op114_n13_has_two_iff
#print axioms op114_n13_pos_of_has_two
#print axioms op114_n13_wave_succ
#print axioms op114_n13_wave_eq_event_word
#print axioms op114_n13_survive_iff
#print axioms op114_n13_create_iff
#print axioms op114_n13_destroy_iff
#print axioms op114_n13_neither_iff
#print axioms op114_n13_no_survive_iff
#print axioms op114_n13_input_two_iff
#print axioms op114_n13_has_two_iff_event_word
#print axioms op114_n13_cross_section_sq
#print axioms op114_n13_cross_section_one
#print axioms op114_n13_cross_section_two
#print axioms op114_n13_cross_section_zero
#print axioms op114_n13_digit_cases
#print axioms op114_n13_cross_section_of_symbol
#print axioms op114_n13_cross_section_loses_events
#print axioms op114_n13_first2_spec
#print axioms op114_n13_shift_orientation
#print axioms op114_n13_shift_is_partial
#print axioms op114_n13_digit_scale
#print axioms op114_n13_first2_step
#print axioms op114_n13_first2_scale
#print axioms op114_n13_shift_dimensionless
#print axioms op114_n13_eight_pow_eq_four_pow
#print axioms op114_n13_resonance_tower
#print axioms op114_n13_resonance_order
#print axioms op114_n13_resonance_signature
#print axioms op114_n13_square_of_minus_one
#print axioms op114_n13_unit_cube
#print axioms op114_n13_resonance_parity
#print axioms op114_n13_one_add_pow
#print axioms op114_n13_mass_split
#print axioms op114_n13_pure_power_split
#print axioms op114_n13_pure_power_equation
#print axioms op114_n13_lifting_eq_quotient
#print axioms op114_n13_lifting_one
#print axioms op114_n13_nine_dvd_pow
#print axioms op114_n13_lifting_two_trit
#print axioms op114_n13_lifting_mod_three
#print axioms op114_n13_lifting_zero_is_power_word
#print axioms op114_n13_lifting_eq_quotient_zero
#print axioms op114_n13_four_pow_mod_three
#print axioms op114_n13_power_two_iff_level_zero
#print axioms op114_n13_three_dvd_mul
#print axioms op114_n13_v3_mul_coprime
#print axioms op114_n13_v3_three_pow_mul
#print axioms op114_n13_paradox_valuation_double
#print axioms op114_n13_v3_eight_pow
#print axioms op114_n13_paradox_valuation_eight_pow
#print axioms op114_n13_valuations_recovered
#print axioms op114_n13_scale_of_paradox_valuation
#print axioms op114_n13_sum_zero
#print axioms op114_n13_sum_succ
#print axioms op114_n13_sum_mono
#print axioms op114_n13_sum_le
#print axioms op114_n13_cardinal_count_le
#print axioms op114_n13_quiet_exceptions
#print axioms op114_n13_has_two_two
#print axioms op114_n13_cardinal_count_quiet_four
#print axioms op114_n13_four_pow_lt
#print axioms op114_n13_child_lt
#print axioms op114_n13_cross_world_power
#print axioms op114_n13_world_projection_power
#print axioms op114_n13_world_projection_typed
#print axioms op114_n13_factors_five_seven_power
#print axioms op114_n13_carry_flux_power
#print axioms op114_n13_cell_mass
#print axioms op114_n13_cstable_is_tower
