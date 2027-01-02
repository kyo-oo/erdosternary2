-- Operation 114, seat N04B (round 4): THE GATE-FREE NUMBERS — THE BALANCED-PREFIX LAW, THE COUNTS, THE
-- DIGIT-FREE SUBSET AND THE SOCKETS IN SET FORM.  Repository mathematics only: the monolith `ErdosTernary2.lean`
-- (`c` L255, `c_mod3` L435, `carry_in_123` L4549, `gstCarry` L4766, `gstDigit` L4769, `gstSpaceAt` L4778,
-- `gstOutputDigit` L4874, `gstDigit_mul_three_shift` L4894, `gstCarry_mul_three_shift` L4904,
-- `GSTNavigationWitness` L5108, `GSTOmegaState` L6844, `gstOmega` L6870, `gstOmegaEvent` L8041,
-- `gst_omega_event_survive_iff_raw` L8044), N03AGateTreeLaw (the gate cell `op114_n03a_gate`, the gate-free CLASSES
-- `op114_n03a_gateFree r s`, `op114_n03a_tower_eq_spine`, `op114_n03a_cell_congr`, `op114_n03a_gate_congr`,
-- `op114_n03a_gateFree_mod`, `op114_n03a_world_gate_iff`, `op114_n03a_aux_uniform_pair`, the gate socket
-- `op114_n03a_gate_socket`), B2SpineLaw (`op114_b2_E`, `op114_b2_E_stable`, `op114_b2_E_stable_step`),
-- N01CSocketLaw (`digit3`, `op114_n01c_socket`), MY49QuietTilingLaw (`my49_digit3_congr`),
-- PBDivisionBTransformationLaw (the physical row event `pbRowEvent`), S2MirrorLaw (`gst_omega_event_destroy_iff_raw`),
-- N2SurviveCellLaw (`op114_n2_event_congr`, `op114_n2_survive_row_iff`).  Mathlib lemmas and tactics inside proofs only.
--
-- OBJECT.  N03A studies the gate-free CLASSES of the odometer `r * c s` at scale `s`.  This file studies the gate-free
-- NUMBERS themselves, with no unit in front: a number `Y` is GATE-FREE below depth `J` when no row `p < J` of `Y` is a
-- gate cell (digit two with carry zero or three).  The law behind everything is
--   §1 THE BALANCED-PREFIX LAW: the carry at row `p` is the quotient of four times the prefix `Y % 3^p` by `3^p`, so
--      `gstCarry Y p = 0 ↔ 4 (Y % 3^p) < 3^p`, `gstCarry Y p = 3 ↔ 3 · 3^p ≤ 4 (Y % 3^p)` and the carry is 1 or 2
--      exactly when the prefix is BALANCED (`3^p ≤ 4 (Y % 3^p) < 3 · 3^p`).  Read on the spaces and on the events: a
--      digit-two row is SURVIVE (a gate) exactly when its prefix is extreme, DESTROY (the ALT- space) exactly when its
--      prefix is balanced; a number is gate-free below `J` exactly when every digit-two row below `J` is a DESTROY row;
--   §2 THE GATE-FREE NUMBERS: congruence and reduction, the lift law (the three lifts `r + t 3^J` share rows `< J`,
--      their digits at row `J` run through `0, 1, 2` and their carry at row `J` is common: a gate-free number has
--      exactly two or three gate-free lifts), the prefix law;
--   §3 THE COUNTS: `|GF (J+1)| = 2 A J + 3 B J`, the bounds, the identity `|GF J| = N (J - 1)` with the odometer tree
--      of N03A (multiplication by the tower value is a permutation of the residues), and the kernel-decided counts;
--   §4 THE DIGIT-FREE SUBSET: numbers without a digit two are gate-free, there are `2^J` of them below `3^J`, and
--      the inclusion fails from `J = 2` on (`7 = 21₃`, the smallest counterexample);
--   §5 THE SOCKETS IN SET FORM (unproved inputs, stated as `Prop`): the gate socket and the digit socket on the
--      numbers `m * E_(J-2)`; each is EQUIVALENT to the socket of N03A / N01C; the gate socket gives every nonzero
--      class a first-block exit of its world (a Navigation witness of `gstNavigationConstant s m`).
--
-- DUPLICATE CHECK (scripts/swarm/dupcheck.sh, 2027-01-02, head 4cd8774a):
--   `gateFree|gate_free`      nearest: N03A `op114_n03a_gateFree r s` (CLASSES `r` through the odometer `r * c s`,
--                             rows `≤ s`), R2 `op114_n02c_*` / `op114_r2_prefix_gate_free` (rows below `k` of a parent).
--                             No declaration of the branch states gate-freeness of a NUMBER; `op114_n04b_gateFree Y J`
--                             (rows `< J`, no unit) is new.  (The concurrent seat N03D defines `op114_n03d_gf y J` with
--                             the same body; N03D is not on the branch at the start of this seat.)
--   `balanced`                no hit.  `prefix`: nearest R6 `op114_r6_badPrefix_iff`, `gst_affine_prefix_*` (L5408+),
--                             the prefix-residue law `gst_state_eq_of_prefix_residueS`: none compares the carry with
--                             the prefix residue.  New.
--   `gstCarry.*= 0|= 3`       nearest: O1 `op114_o1_space_null_iff` / `_plus_iff` (space ↔ carry), N02C
--                             `op114_n02c_null_criterion` (seeded carry), `carry_in_123` L4549 (carry ∈ {1,2,3} from
--                             ≠ 0), `carry_bound` L4313 (carry < 4).  The trichotomy by the prefix is new.
--   `destroy`, `survive.*iff` nearest: N2 `op114_n2_survive_row_iff` (the physical row event is SURVIVE exactly at a
--                             gate cell — the cell form), S2 `gst_omega_event_destroy_iff_raw` (the state form),
--                             N2 `op114_n2_omega_survive_iff_gate`.  No row-level DESTROY law and no prefix form of
--                             either event exists: new.  The orbit form in uniform charts (`gstOmegaEvent s k m j` read
--                             on the odometer `m * c s` through the prefix) is new (N03A has the prefix of the orbit
--                             through the class, not the events).
--   `digitFree|digit_free`    nearest: N03A `op114_n03a_digitFree r s` (classes).  The numbers and their count `2^J`
--                             are new.
--   `socket`                  nearest: N01C `op114_n01c_socket` (digit socket of the units), N03A
--                             `op114_n03a_gate_socket` + `op114_n03a_socket_closes_uniform` (parent worlds
--                             `gstNavigationConstant s (1 + 3^k u)`).  The set forms on `m * E_(J-2)` for every nonzero
--                             `m`, their equivalences, and the exit of the world `gstNavigationConstant s m` of the
--                             class itself are new.
--   `op114_n04`               no hit.
--
-- CALCULATION (scripts/swarm/calc/N04BGateFreeSetLaw.py, `python3 -I`, 47 checks, 0 FAILS on 2027-01-02):
--   balanced-prefix law over `Y < 3^7`, `p ≤ 7` (three equivalences); extreme / balanced partition the rows;
--   space form (null ↔ below a quarter, gstPlus ↔ from three quarters up, altMinus ↔ balanced), event form
--   (`pbRowEvent Y p` is SURVIVE ↔ digit two and extreme, DESTROY ↔ digit two and balanced), `Y < 3^6`, `p ≤ 6`;
--   gate-free below J ↔ every digit-two row below J is balanced ↔ no SURVIVE row below J (`Y < 3^6`, `J ≤ 6`);
--   gate-free numbers below `3^J`, J = 1..7: 2, 5, 12, 30, 74, 184, 456 = the odometer class counts N (J - 1);
--   `r ↦ r * c s mod 3^(s+1)` is a permutation mapping the gate-free classes onto the gate-free numbers (s ≤ 6);
--   GF 1 = {0, 1}, GF 2 = {0, 1, 3, 4, 7}, GF 3 = {0, 1, 3, 4, 7, 9, 10, 12, 13, 16, 21, 22}, GF 4 = GF 3 ∪
--   {27, 28, 30, 31, 34, 36, 37, 39, 40, 43, 48, 49, 61, 63, 64, 66, 67, 70};
--   A J (carry 0 or 3 at row J), J = 1..7: 1, 3, 6, 16, 38, 96, 236; B J: 1, 2, 6, 14, 36, 88, 220;
--   `|GF (J+1)| = 2 A J + 3 B J` (J ≤ 6); carry distribution at row 7 over GF 7: 148, 161, 59, 88;
--   lift law over `J ≤ 6`, `r < 3^J`, `t < 3`: digit `t`, common carry, 2 or 3 gate-free lifts (160 numbers with 2,
--   147 with 3); prefix law; digit-free lift law (`t ≠ 2`);
--   digit-free numbers below `3^J`: 2^J; gate-free numbers with a digit two, J = 1..7: 0, 1, 4, 14, 42, 120, 328
--   (below 27: 021, 121, 210, 211); `7 = 21₃` is the smallest gate-free number with a digit two (row 1: prefix 1,
--   `3 ≤ 4 < 9`, carry 1, DESTROY);
--   socket statistics on the limit odometer `m E∞` for `1 ≤ m < 3^6`: first gate row ≤ 32 (at `m = 567 = 3^4 · 7`);
--   over the 486 units: first gate row ≤ 28 (at `u = 7`), histogram 0: 243, 2: 54, 3: 27, 4: 30, 5: 22, 6: 20, 7: 17,
--   8: 12, 9: 11, 10: 8, 11: 3, 12: 4, 13: 8, 14: 3, 15: 7, 16: 4, 17: 2, 18: 3, then one or two per row up to 28;
--   the least `J ≥ 2` with a gate in `m E_(J-2)` below row `J` is `max(2, g(m) + 1) ≤ 33` and every smaller depth is
--   gate-free; the least N03A scale of a unit is `max(1, g(u))` (243, 54, 27, 30, 22, 20, 17, 12 units at scales
--   1..8, 61 units beyond scale 8 — N03A's list); the world `gstNavigationConstant s u` has a gate at row `g(u) ≤ s`;
--   first digit-two row minus first gate row: 0 for 321 units, 1 for 52, up to 26.
--   REFUTATIONS RECORDED (the brief / CHART-FACTS 19 announce "first digit-2 row ≤ 16, first gate row ≤ 22 over the
--   units u < 3^6"): the maximal first digit-two row is 19 (unit 679; the maximal first socket trit of N01C) and the
--   maximal first gate row is 28 (units 7, 235, 466, 679, 403 lie above 22).  Nothing in this file uses those bounds.
--
-- THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination`, L7058) and the target stay
-- unproved.  The two sockets `op114_n04b_gate_socket` and `op114_n04b_digit_socket` are UNPROVED INPUTS stated as
-- `Prop` and never proved; what is proved is that the set forms are equivalent to the sockets of N03A and N01C and
-- what the gate socket would give.  The rows beyond the first block are not touched.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals (numbers below 729).
import ErdosTernary2
import B2SpineLaw
import N03AGateTreeLaw
import N01CSocketLaw
import N2SurviveCellLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## §0 The vocabulary of the gate-free numbers -/

/-- A NUMBER `Y` is GATE-FREE below depth `J` when no row `p < J` of `Y` is a gate cell (N03A `op114_n03a_gate`:
digit two with carry zero or three).  No unit in front: the object is the number itself. -/
-- LABEL: NEW (definitional)
def op114_n04b_gateFree (Y J : Nat) : Prop := ∀ p < J, ¬ op114_n03a_gate Y p

/-- The Boolean gate-free flag of a number below depth `J`. -/
-- LABEL: NEW (definitional)
def op114_n04b_gateFreeB (Y J : Nat) : Bool :=
  (List.range J).all (fun p => op114_n03a_gateB Y p = false)

/-- The gate-free numbers below `3^J`. -/
-- LABEL: NEW (definitional)
def op114_n04b_GF (J : Nat) : Finset Nat :=
  (Finset.range (3 ^ J)).filter (fun Y => op114_n04b_gateFreeB Y J = true)

/-- The gate-free numbers below `3^J` whose carry at row `J` is 0 or 3 (they lose one lift). -/
-- LABEL: NEW (definitional)
def op114_n04b_A (J : Nat) : Nat :=
  ((op114_n04b_GF J).filter (fun Y => gstCarry Y J = 0 ∨ gstCarry Y J = 3)).card

/-- The gate-free numbers below `3^J` whose carry at row `J` is 1 or 2 (they keep all three lifts). -/
-- LABEL: NEW (definitional)
def op114_n04b_B (J : Nat) : Nat :=
  ((op114_n04b_GF J).filter (fun Y => ¬ (gstCarry Y J = 0 ∨ gstCarry Y J = 3))).card

/-- The Boolean gate-free flag decides gate-freeness. -/
-- LABEL: NEW (List.all_eq_true + N03A `op114_n03a_gateB_iff`)
theorem op114_n04b_gateFreeB_iff (Y J : Nat) : op114_n04b_gateFreeB Y J = true ↔ op114_n04b_gateFree Y J := by
  constructor
  · intro h p hp
    have hall := (List.all_eq_true).1 h p (List.mem_range.2 hp)
    have hb : op114_n03a_gateB Y p = false := of_decide_eq_true hall
    intro hg
    have ht : op114_n03a_gateB Y p = true := (op114_n03a_gateB_iff _ _).2 hg
    rw [ht] at hb
    exact Bool.noConfusion hb
  · intro h
    unfold op114_n04b_gateFreeB
    rw [List.all_eq_true]
    intro p hp
    have hb : op114_n03a_gateB Y p = false :=
      Bool.eq_false_iff.2 (fun ht => h p (List.mem_range.1 hp) ((op114_n03a_gateB_iff _ _).1 ht))
    exact decide_eq_true hb

/-- Membership in the set of gate-free numbers. -/
-- LABEL: NEW (op114_n04b_gateFreeB_iff)
theorem op114_n04b_mem_GF (J Y : Nat) : Y ∈ op114_n04b_GF J ↔ Y < 3 ^ J ∧ op114_n04b_gateFree Y J := by
  constructor
  · intro h
    have h' := Finset.mem_filter.1 h
    exact ⟨Finset.mem_range.1 h'.1, (op114_n04b_gateFreeB_iff Y J).1 h'.2⟩
  · intro h
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, (op114_n04b_gateFreeB_iff Y J).2 h.2⟩

/-- Gate-freeness is vacuous at depth zero. -/
-- LABEL: NEW (definitional)
theorem op114_n04b_gateFree_zero (Y : Nat) : op114_n04b_gateFree Y 0 := by
  intro p hp
  omega

/-! ## §1 The balanced-prefix law -/

/-- THE DIVISION TRICHOTOMY BELOW FOUR QUARTERS, CORE FORM: for `q * d + r = a` with `r < q` and `d < 4`:
`d = 0 ↔ a < q`, `d = 3 ↔ 3 q ≤ a`, and `d ∈ {1, 2} ↔ q ≤ a < 3 q`. -/
-- LABEL: NEW (core arithmetic; linear in `q, d, r, a`)
theorem op114_n04b_aux_div_trichotomy_core (a q d r : Nat) (hq : 0 < q) (hdm : q * d + r = a) (hlt : r < q)
    (hd : d < 4) :
    (d = 0 ↔ a < q) ∧ (d = 3 ↔ 3 * q ≤ a) ∧ (d = 1 ∨ d = 2 ↔ q ≤ a ∧ a < 3 * q) := by
  have key : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases key with h | h | h | h <;> subst h
  · rw [Nat.mul_zero, Nat.zero_add] at hdm
    exact ⟨⟨fun _ => by omega, fun _ => rfl⟩,
      ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by omega)⟩,
      ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by omega)⟩⟩
  · rw [Nat.mul_one] at hdm
    exact ⟨⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by omega)⟩,
      ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by omega)⟩,
      ⟨fun _ => ⟨by omega, by omega⟩, fun _ => Or.inl rfl⟩⟩
  · exact ⟨⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by omega)⟩,
      ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by omega)⟩,
      ⟨fun _ => ⟨by omega, by omega⟩, fun _ => Or.inr rfl⟩⟩
  · exact ⟨⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by omega)⟩,
      ⟨fun _ => by omega, fun _ => rfl⟩,
      ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by omega)⟩⟩

/-- THE DIVISION TRICHOTOMY BELOW FOUR QUARTERS.  For `0 < q` and `a < 4 q`: `a / q = 0 ↔ a < q`,
`a / q = 3 ↔ 3 q ≤ a`, and `a / q ∈ {1, 2} ↔ q ≤ a < 3 q`. -/
-- LABEL: NEW (core arithmetic: `Nat.div_add_mod`, `Nat.mod_lt`, `Nat.div_lt_of_lt_mul`)
theorem op114_n04b_aux_div_trichotomy (a q : Nat) (hq : 0 < q) (ha : a < 4 * q) :
    (a / q = 0 ↔ a < q) ∧ (a / q = 3 ↔ 3 * q ≤ a) ∧ (a / q = 1 ∨ a / q = 2 ↔ q ≤ a ∧ a < 3 * q) := by
  have hdm : q * (a / q) + a % q = a := Nat.div_add_mod a q
  have hlt : a % q < q := Nat.mod_lt a hq
  have hd : a / q < 4 := Nat.div_lt_of_lt_mul (by omega : a < q * 4)
  exact op114_n04b_aux_div_trichotomy_core a q (a / q) (a % q) hq hdm hlt hd

/-- The carry never exceeds three (every row, including row zero). -/
-- LABEL: NEW (`Nat.div_lt_of_lt_mul`)
theorem op114_n04b_carry_le_three (Y p : Nat) : gstCarry Y p ≤ 3 := by
  unfold gstCarry
  have hmod : Y % 3 ^ p < 3 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  have hlt : 4 * (Y % 3 ^ p) / 3 ^ p < 4 :=
    Nat.div_lt_of_lt_mul (by omega : 4 * (Y % 3 ^ p) < 3 ^ p * 4)
  omega

/-- THE BALANCED-PREFIX LAW, NULL PART: the carry at row `p` is zero exactly when four times the prefix `Y % 3^p`
stays below `3^p` (the prefix is below a quarter). -/
-- LABEL: NEW (op114_n04b_aux_div_trichotomy on the definition of `gstCarry`)
theorem op114_n04b_carry_zero_iff (Y p : Nat) : gstCarry Y p = 0 ↔ 4 * (Y % 3 ^ p) < 3 ^ p := by
  unfold gstCarry
  have hmod : Y % 3 ^ p < 3 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  exact (op114_n04b_aux_div_trichotomy (4 * (Y % 3 ^ p)) (3 ^ p) (Nat.pow_pos (by decide : 0 < 3))
    (by omega : 4 * (Y % 3 ^ p) < 4 * 3 ^ p)).1

/-- THE BALANCED-PREFIX LAW, GST+ PART: the carry at row `p` is three exactly when four times the prefix reaches
`3 · 3^p` (the prefix is from three quarters up). -/
-- LABEL: NEW (op114_n04b_aux_div_trichotomy on the definition of `gstCarry`)
theorem op114_n04b_carry_three_iff (Y p : Nat) : gstCarry Y p = 3 ↔ 3 * 3 ^ p ≤ 4 * (Y % 3 ^ p) := by
  unfold gstCarry
  have hmod : Y % 3 ^ p < 3 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  exact (op114_n04b_aux_div_trichotomy (4 * (Y % 3 ^ p)) (3 ^ p) (Nat.pow_pos (by decide : 0 < 3))
    (by omega : 4 * (Y % 3 ^ p) < 4 * 3 ^ p)).2.1

/-- THE BALANCED-PREFIX LAW, ALT- PART: the carry at row `p` is one or two exactly when the prefix is balanced,
`3^p ≤ 4 (Y % 3^p) < 3 · 3^p`. -/
-- LABEL: NEW (op114_n04b_aux_div_trichotomy on the definition of `gstCarry`)
theorem op114_n04b_carry_middle_iff (Y p : Nat) :
    (gstCarry Y p = 1 ∨ gstCarry Y p = 2) ↔ 3 ^ p ≤ 4 * (Y % 3 ^ p) ∧ 4 * (Y % 3 ^ p) < 3 * 3 ^ p := by
  unfold gstCarry
  have hmod : Y % 3 ^ p < 3 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  exact (op114_n04b_aux_div_trichotomy (4 * (Y % 3 ^ p)) (3 ^ p) (Nat.pow_pos (by decide : 0 < 3))
    (by omega : 4 * (Y % 3 ^ p) < 4 * 3 ^ p)).2.2

/-- The prefix of `Y` at row `p` is EXTREME: below a quarter, or from three quarters up (the gate carries). -/
-- LABEL: NEW (definitional)
def op114_n04b_extreme (Y p : Nat) : Prop :=
  4 * (Y % 3 ^ p) < 3 ^ p ∨ 3 * 3 ^ p ≤ 4 * (Y % 3 ^ p)

/-- The prefix of `Y` at row `p` is BALANCED: between a quarter and three quarters (the ALT- carries). -/
-- LABEL: NEW (definitional)
def op114_n04b_balanced (Y p : Nat) : Prop :=
  3 ^ p ≤ 4 * (Y % 3 ^ p) ∧ 4 * (Y % 3 ^ p) < 3 * 3 ^ p

/-- The reading of the balanced-prefix law on the carries: the carry is 0 or 3 exactly at an extreme prefix. -/
-- LABEL: NEW (op114_n04b_carry_zero_iff, op114_n04b_carry_three_iff)
theorem op114_n04b_extreme_iff (Y p : Nat) :
    op114_n04b_extreme Y p ↔ (gstCarry Y p = 0 ∨ gstCarry Y p = 3) := by
  constructor
  · rintro (h | h)
    · exact Or.inl ((op114_n04b_carry_zero_iff Y p).2 h)
    · exact Or.inr ((op114_n04b_carry_three_iff Y p).2 h)
  · rintro (h | h)
    · exact Or.inl ((op114_n04b_carry_zero_iff Y p).1 h)
    · exact Or.inr ((op114_n04b_carry_three_iff Y p).1 h)

/-- The reading of the balanced-prefix law on the carries: the carry is 1 or 2 exactly at a balanced prefix. -/
-- LABEL: NEW (op114_n04b_carry_middle_iff)
theorem op114_n04b_balanced_iff (Y p : Nat) :
    op114_n04b_balanced Y p ↔ (gstCarry Y p = 1 ∨ gstCarry Y p = 2) := by
  constructor
  · intro h
    exact (op114_n04b_carry_middle_iff Y p).2 h
  · intro h
    exact (op114_n04b_carry_middle_iff Y p).1 h

/-- Every row is extreme or balanced, never both: the two kinds of prefix partition the rows. -/
-- LABEL: NEW (op114_n04b_extreme_iff, op114_n04b_balanced_iff, op114_n04b_carry_le_three)
theorem op114_n04b_prefix_dichotomy (Y p : Nat) :
    (op114_n04b_extreme Y p ∨ op114_n04b_balanced Y p) ∧ ¬ (op114_n04b_extreme Y p ∧ op114_n04b_balanced Y p) := by
  have hle := op114_n04b_carry_le_three Y p
  rw [op114_n04b_extreme_iff, op114_n04b_balanced_iff]
  omega

/-- The NULL space reads the carry zero. -/
-- LABEL: NEW (definitional, by cases on the carry)
theorem op114_n04b_space_null_iff_carry (Y p : Nat) :
    gstSpaceAt Y p = GSTSpace.null ↔ gstCarry Y p = 0 := by
  unfold gstSpaceAt
  by_cases hc : gstCarry Y p = 0
  · rw [if_pos hc]
    exact ⟨fun _ => hc, fun _ => rfl⟩
  · rw [if_neg hc]
    constructor
    · intro h
      by_cases hc3 : gstCarry Y p = 3
      · rw [if_pos hc3] at h
        exact absurd h (by simp)
      · rw [if_neg hc3] at h
        exact absurd h (by simp)
    · intro h
      exact absurd h hc

/-- The GST+ space reads the carry three. -/
-- LABEL: NEW (definitional, by cases on the carry)
theorem op114_n04b_space_plus_iff_carry (Y p : Nat) :
    gstSpaceAt Y p = GSTSpace.gstPlus ↔ gstCarry Y p = 3 := by
  unfold gstSpaceAt
  by_cases hc : gstCarry Y p = 0
  · rw [if_pos hc]
    constructor
    · intro h
      exact absurd h (by simp)
    · intro h
      rw [h] at hc
      exact absurd hc (by decide)
  · rw [if_neg hc]
    by_cases hc3 : gstCarry Y p = 3
    · rw [if_pos hc3]
      exact ⟨fun _ => hc3, fun _ => rfl⟩
    · rw [if_neg hc3]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro h
        exact absurd h hc3

/-- THE SPACE FORM: NULL is the prefix below a quarter, GST+ the prefix from three quarters up, ALT- the balanced
prefix. -/
-- LABEL: NEW (the balanced-prefix law on `gstSpaceAt`)
theorem op114_n04b_space_iff (Y p : Nat) :
    (gstSpaceAt Y p = GSTSpace.null ↔ 4 * (Y % 3 ^ p) < 3 ^ p) ∧
      (gstSpaceAt Y p = GSTSpace.gstPlus ↔ 3 * 3 ^ p ≤ 4 * (Y % 3 ^ p)) ∧
      (gstSpaceAt Y p = GSTSpace.altMinus ↔ op114_n04b_balanced Y p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [op114_n04b_space_null_iff_carry, op114_n04b_carry_zero_iff]
  · rw [op114_n04b_space_plus_iff_carry, op114_n04b_carry_three_iff]
  · unfold gstSpaceAt
    have hle := op114_n04b_carry_le_three Y p
    constructor
    · intro h
      by_cases hc : gstCarry Y p = 0
      · rw [if_pos hc] at h
        exact absurd h (by simp)
      · rw [if_neg hc] at h
        by_cases hc3 : gstCarry Y p = 3
        · rw [if_pos hc3] at h
          exact absurd h (by simp)
        · rw [if_neg hc3] at h
          exact (op114_n04b_balanced_iff Y p).2 (by omega)
    · intro h
      have hb := (op114_n04b_balanced_iff Y p).1 h
      have hn0 : ¬ (gstCarry Y p = 0) := fun hc => by omega
      have hn3 : ¬ (gstCarry Y p = 3) := fun hc3 => by omega
      rw [if_neg hn0, if_neg hn3]

/-- THE GATE CELL IN PREFIX FORM: digit two with an extreme prefix. -/
-- LABEL: NEW (op114_n04b_extreme_iff)
theorem op114_n04b_gate_iff (Y p : Nat) :
    op114_n03a_gate Y p ↔ gstDigit Y p = 2 ∧ op114_n04b_extreme Y p := by
  rw [op114_n03a_gate, op114_n04b_extreme_iff]

/-- A gate cell is a Navigation witness row of its number: the space is GST+ or NULL. -/
-- LABEL: NEW (op114_n04b_space_null_iff_carry, op114_n04b_space_plus_iff_carry)
theorem op114_n04b_gate_imp_witness (R p : Nat) (h : op114_n03a_gate R p) :
    gstSpaceAt R p = GSTSpace.gstPlus ∨ gstSpaceAt R p = GSTSpace.null := by
  rcases h.2 with h0 | h3
  · exact Or.inr ((op114_n04b_space_null_iff_carry R p).2 h0)
  · exact Or.inl ((op114_n04b_space_plus_iff_carry R p).2 h3)

/-- THE EVENT FORM, SURVIVE: the physical row event of `Y` at row `p` is SURVIVE exactly when the digit is two and
the prefix is extreme.  Ingredients: N2 `op114_n2_survive_row_iff`, the balanced-prefix law. -/
-- LABEL: NEW (N2 `op114_n2_survive_row_iff` + the balanced-prefix law)
theorem op114_n04b_row_survive_iff (Y p : Nat) :
    pbRowEvent Y p = GSTOmegaEvent.survive ↔ gstDigit Y p = 2 ∧ op114_n04b_extreme Y p := by
  rw [op114_n2_survive_row_iff]
  constructor
  · rintro ⟨hd, h0 | h3⟩
    · exact ⟨hd, Or.inl ((op114_n04b_carry_zero_iff Y p).1 h0)⟩
    · exact ⟨hd, Or.inr ((op114_n04b_carry_three_iff Y p).1 h3)⟩
  · rintro ⟨hd, h | h⟩
    · exact ⟨hd, Or.inl ((op114_n04b_carry_zero_iff Y p).2 h)⟩
    · exact ⟨hd, Or.inr ((op114_n04b_carry_three_iff Y p).2 h)⟩

/-- THE EVENT FORM, DESTROY: the physical row event of `Y` at row `p` is DESTROY exactly when the digit is two and
the prefix is balanced (the ALT- space).  Ingredients: S2 `gst_omega_event_destroy_iff_raw`, PB `pbRowEvent_eq`,
the balanced-prefix law. -/
-- LABEL: NEW (S2 `gst_omega_event_destroy_iff_raw` + the balanced-prefix law; no row-level DESTROY law existed)
theorem op114_n04b_row_destroy_iff (Y p : Nat) :
    pbRowEvent Y p = GSTOmegaEvent.destroy ↔ gstDigit Y p = 2 ∧ op114_n04b_balanced Y p := by
  rw [pbRowEvent_eq, gst_omega_event_destroy_iff_raw, pbCell_parentDigit, pbCell_output]
  constructor
  · rintro ⟨hd, hne⟩
    refine ⟨hd, ?_⟩
    rw [hd] at hne
    have hne' : (gstCarry Y p + 4 * 2) % 3 ≠ 2 := hne
    have hle := op114_n04b_carry_le_three Y p
    exact (op114_n04b_balanced_iff Y p).2 (by omega)
  · rintro ⟨hd, hbal⟩
    have hmid := (op114_n04b_balanced_iff Y p).1 hbal
    refine ⟨hd, ?_⟩
    have hdS : gstDigitS Y p = 2 := hd
    rw [hdS]
    have heq : gstCarry Y p = gstCarryS Y p := rfl
    intro hcon
    have hcon' : (gstCarry Y p + 4 * 2) % 3 = 2 := hcon
    omega

/-! ## §2 The gate-free numbers: congruence, lift law, prefix law -/

/-- Gate-freeness below depth `J` is a property of the residue modulo `3^J`. -/
-- LABEL: NEW (N03A `op114_n03a_gate_congr` + `Nat.mod_mod_of_dvd`)
theorem op114_n04b_gateFree_congr (Y Z J : Nat) (h : Y % 3 ^ J = Z % 3 ^ J) :
    op114_n04b_gateFree Y J ↔ op114_n04b_gateFree Z J := by
  constructor
  · intro hg p hp hgate
    have hdvd : 3 ^ (p + 1) ∣ 3 ^ J := Nat.pow_dvd_pow 3 (by omega : p + 1 ≤ J)
    have hres : Y % 3 ^ (p + 1) = Z % 3 ^ (p + 1) := by
      rw [← Nat.mod_mod_of_dvd Y hdvd, h, Nat.mod_mod_of_dvd Z hdvd]
    exact hg p hp ((op114_n03a_gate_congr Y Z p hres).2 hgate)
  · intro hg p hp hgate
    have hdvd : 3 ^ (p + 1) ∣ 3 ^ J := Nat.pow_dvd_pow 3 (by omega : p + 1 ≤ J)
    have hres : Y % 3 ^ (p + 1) = Z % 3 ^ (p + 1) := by
      rw [← Nat.mod_mod_of_dvd Y hdvd, h, Nat.mod_mod_of_dvd Z hdvd]
    exact hg p hp ((op114_n03a_gate_congr Y Z p hres).1 hgate)

/-- Reduction: a number and its residue modulo `3^J` share gate-freeness below depth `J`. -/
-- LABEL: NEW (op114_n04b_gateFree_congr)
theorem op114_n04b_gateFree_mod (Y J : Nat) : op114_n04b_gateFree (Y % 3 ^ J) J ↔ op114_n04b_gateFree Y J :=
  op114_n04b_gateFree_congr (Y % 3 ^ J) Y J (Nat.mod_mod Y (3 ^ J))

/-- Monotonicity: gate-free below a deeper depth is gate-free below a shallower one. -/
-- LABEL: NEW (definitional)
theorem op114_n04b_gateFree_stable (Y J K : Nat) (hK : K ≤ J) (h : op114_n04b_gateFree Y J) :
    op114_n04b_gateFree Y K := fun p hp => h p (by omega)

/-- Depth one: a number is gate-free below row 1 exactly when its first trit is not two. -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_gateFree_one (Y : Nat) : op114_n04b_gateFree Y 1 ↔ Y % 3 ≠ 2 := by
  constructor
  · intro h h2
    have hd : gstDigit Y 0 = 2 := by
      unfold gstDigit
      simp only [Nat.pow_zero, Nat.div_one]
      omega
    have hc : gstCarry Y 0 = 0 := by
      unfold gstCarry
      simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]
    exact h 0 (by omega) ⟨hd, Or.inl hc⟩
  · intro h p hp ⟨hd, _⟩
    have hp0 : p = 0 := by omega
    subst hp0
    have h3 : Y % 3 = 2 := by
      unfold gstDigit at hd
      simp only [Nat.pow_zero, Nat.div_one] at hd
      exact hd
    exact h h3

/-- The digit at row `J` of a lift `r + t · 3^J` is `t` (the lift index). -/
-- LABEL: NEW (core arithmetic)
theorem op114_n04b_lift_digit (J r t : Nat) (hr : r < 3 ^ J) : gstDigit (r + t * 3 ^ J) J = t % 3 := by
  unfold gstDigit
  rw [Nat.mul_comm t (3 ^ J), Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3)),
    Nat.div_eq_of_lt hr, Nat.zero_add]

/-- The carry at row `J` of a lift is the carry of `r` at row `J`: the lifts share one carry. -/
-- LABEL: NEW (core arithmetic: the carry depends on the residue below the row only)
theorem op114_n04b_lift_carry (J r t : Nat) : gstCarry (r + t * 3 ^ J) J = gstCarry r J := by
  unfold gstCarry
  rw [Nat.add_mul_mod_self_right]

/-- Rows below `J` of a lift are the rows of `r`: digit and carry. -/
-- LABEL: NEW (N03A `op114_n03a_cell_congr`)
theorem op114_n04b_lift_rows (J r t p : Nat) (hp : p < J) :
    gstDigit (r + t * 3 ^ J) p = gstDigit r p ∧ gstCarry (r + t * 3 ^ J) p = gstCarry r p := by
  have hpow : 3 ^ J = 3 ^ (J - (p + 1)) * 3 ^ (p + 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hres : (r + t * 3 ^ J) % 3 ^ (p + 1) = r % 3 ^ (p + 1) := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  exact op114_n03a_cell_congr _ _ p hres

/-- THE PREFIX LAW: a number gate-free below depth `J + 1` reduces modulo `3^J` to a number gate-free below `J`. -/
-- LABEL: NEW (N03A `op114_n03a_gate_congr` + `Nat.mod_mod_of_dvd`)
theorem op114_n04b_prefix (J Y : Nat) (h : op114_n04b_gateFree Y (J + 1)) :
    op114_n04b_gateFree (Y % 3 ^ J) J := by
  intro p hp hgate
  have hdvd : 3 ^ (p + 1) ∣ 3 ^ J := Nat.pow_dvd_pow 3 (by omega : p + 1 ≤ J)
  exact h p (by omega) ((op114_n03a_gate_congr (Y % 3 ^ J) Y p (Nat.mod_mod_of_dvd Y hdvd)).1 hgate)

/-- THE LIFT LAW FOR NUMBERS.  For `r < 3^J` the lift `r + t · 3^J` is gate-free below `J + 1` exactly when `r` is
gate-free below `J` and the lift is not a gate at row `J`: digit `t % 3 = 2` with the common carry 0 or 3. -/
-- LABEL: NEW (the number form of N03A `op114_n03a_lift_iff`, proved directly on the cells)
theorem op114_n04b_lift_iff (J r t : Nat) (hr : r < 3 ^ J) :
    op114_n04b_gateFree (r + t * 3 ^ J) (J + 1) ↔
      op114_n04b_gateFree r J ∧ ¬ (t % 3 = 2 ∧ (gstCarry r J = 0 ∨ gstCarry r J = 3)) := by
  constructor
  · intro h
    have hp := op114_n04b_prefix J (r + t * 3 ^ J) h
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at hp
    refine ⟨hp, ?_⟩
    intro ⟨ht, hc⟩
    refine h J (Nat.le_refl _) ⟨?_, ?_⟩
    · rw [op114_n04b_lift_digit J r t hr]
      exact ht
    · rw [op114_n04b_lift_carry]
      exact hc
  · rintro ⟨hgf, hnew⟩ p hp hg
    rcases Nat.lt_or_ge p J with hlt | hge
    · apply hgf p hlt
      obtain ⟨hd, hC⟩ := op114_n04b_lift_rows J r t p hlt
      exact ⟨by rw [← hd]; exact hg.1, by rw [← hC]; exact hg.2⟩
    · have hpe : J = p := by omega
      subst hpe
      apply hnew
      obtain ⟨hd, hC⟩ := hg
      rw [op114_n04b_lift_digit J r t hr] at hd
      rw [op114_n04b_lift_carry] at hC
      exact ⟨hd, hC⟩

/-- THE LIFTS OF A GATE-FREE NUMBER: TWO OR THREE.  The number of gate-free lifts `r + t · 3^J`, `t ∈ {0, 1, 2}`, of a
gate-free number `r < 3^J` is 2 when the common carry `gstCarry r J` is 0 or 3 and 3 otherwise. -/
-- LABEL: NEW (op114_n04b_lift_iff + kernel numerals)
theorem op114_n04b_fiber_card (J r : Nat) (hr : r < 3 ^ J) (hgf : op114_n04b_gateFree r J) :
    ((Finset.range 3).filter
        (fun t => op114_n04b_gateFreeB (r + t * 3 ^ J) (J + 1) = true)).card =
      if gstCarry r J = 0 ∨ gstCarry r J = 3 then 2 else 3 := by
  have hset : (Finset.range 3).filter
        (fun t => op114_n04b_gateFreeB (r + t * 3 ^ J) (J + 1) = true) =
      (Finset.range 3).filter
        (fun t => ¬ (t % 3 = 2 ∧ (gstCarry r J = 0 ∨ gstCarry r J = 3))) := by
    apply Finset.filter_congr
    intro t _
    refine (op114_n04b_gateFreeB_iff _ _).trans ?_
    rw [op114_n04b_lift_iff J r t hr]
    exact ⟨fun h => h.2, fun h => ⟨hgf, h⟩⟩
  rw [hset]
  obtain ⟨C, hC⟩ : ∃ C, gstCarry r J = C := ⟨_, rfl⟩
  have hC4 : C ≤ 3 := by rw [← hC]; exact op114_n04b_carry_le_three r J
  rw [hC]
  rcases (show C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 by omega) with h | h | h | h <;> subst h <;> decide

/-- THE TREE NEVER DIES (witness form): every gate-free number below `3^J` has a gate-free lift below `3^(J+1)`. -/
-- LABEL: NEW (op114_n04b_fiber_card)
theorem op114_n04b_lift_exists (J r : Nat) (hr : r < 3 ^ J) (hgf : op114_n04b_gateFree r J) :
    ∃ t : Nat, t < 3 ∧ op114_n04b_gateFree (r + t * 3 ^ J) (J + 1) := by
  have h := op114_n04b_fiber_card J r hr hgf
  have hpos : 0 < ((Finset.range 3).filter
      (fun t => op114_n04b_gateFreeB (r + t * 3 ^ J) (J + 1) = true)).card := by
    rw [h]
    split <;> omega
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
  exact ⟨t, Finset.mem_range.1 ht1, (op114_n04b_gateFreeB_iff _ _).1 ht2⟩

/-- Every number below `3^(J+1)` is the lift `r + t · 3^J`, `t < 3`, of its residue modulo `3^J`. -/
-- LABEL: NEW (arithmetic)
theorem op114_n04b_lift_decomp (J x : Nat) (hx : x < 3 ^ (J + 1)) :
    x = x % 3 ^ J + x / 3 ^ J * 3 ^ J ∧ x / 3 ^ J < 3 := by
  have hP : 0 < 3 ^ J := Nat.pow_pos (by decide : 0 < 3)
  have hm := Nat.div_add_mod x (3 ^ J)
  rw [Nat.mul_comm] at hm
  have hpow : 3 ^ (J + 1) = 3 * 3 ^ J := by rw [Nat.mul_comm]; exact Nat.pow_succ 3 J
  rw [hpow] at hx
  exact ⟨by omega, (Nat.div_lt_iff_lt_mul hP).2 hx⟩

/-! ## §3 The counts -/

/-- `A J` as a sum of indicators over the gate-free numbers. -/
-- LABEL: NEW (Finset.card_filter)
theorem op114_n04b_A_eq_sum (J : Nat) :
    op114_n04b_A J = ∑ Y ∈ op114_n04b_GF J,
      if gstCarry Y J = 0 ∨ gstCarry Y J = 3 then 1 else 0 := by
  unfold op114_n04b_A
  exact Finset.card_filter (fun Y => gstCarry Y J = 0 ∨ gstCarry Y J = 3) (op114_n04b_GF J)

/-- `B J` as a sum of indicators over the gate-free numbers. -/
-- LABEL: NEW (Finset.card_filter)
theorem op114_n04b_B_eq_sum (J : Nat) :
    op114_n04b_B J = ∑ Y ∈ op114_n04b_GF J,
      if gstCarry Y J = 0 ∨ gstCarry Y J = 3 then 0 else 1 := by
  unfold op114_n04b_B
  rw [Finset.card_filter (fun Y => ¬ (gstCarry Y J = 0 ∨ gstCarry Y J = 3))]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  by_cases h : gstCarry Y J = 0 ∨ gstCarry Y J = 3 <;> simp [h]

/-- THE PARTITION: every gate-free number below `3^J` has carry 0 or 3 at row `J`, or not. -/
-- LABEL: NEW (op114_n04b_A_eq_sum, op114_n04b_B_eq_sum)
theorem op114_n04b_partition (J : Nat) : op114_n04b_A J + op114_n04b_B J = (op114_n04b_GF J).card := by
  rw [op114_n04b_A_eq_sum, op114_n04b_B_eq_sum]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  by_cases h : gstCarry Y J = 0 ∨ gstCarry Y J = 3 <;> simp [h]

/-- THE COUNT LAW.  The gate-free numbers below `3^(J+1)` are exactly the gate-free lifts of the gate-free numbers
below `3^J`; each number keeps two or three lifts: `|GF (J+1)| = 2 A J + 3 B J`. -/
-- LABEL: NEW (op114_n04b_prefix + op114_n04b_lift_decomp + op114_n04b_fiber_card)
theorem op114_n04b_count (J : Nat) :
    (op114_n04b_GF (J + 1)).card = 2 * op114_n04b_A J + 3 * op114_n04b_B J := by
  have hmaps : ∀ x ∈ op114_n04b_GF (J + 1), x % 3 ^ J ∈ op114_n04b_GF J := by
    intro x hx
    have hx' := (op114_n04b_mem_GF (J + 1) x).1 hx
    exact (op114_n04b_mem_GF J (x % 3 ^ J)).2
      ⟨Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)), op114_n04b_prefix J x hx'.2⟩
  have hpow : 3 ^ (J + 1) = 3 * 3 ^ J := by rw [Nat.mul_comm]; exact Nat.pow_succ 3 J
  have hfiber : ∀ r ∈ op114_n04b_GF J,
      ((op114_n04b_GF (J + 1)).filter (fun x => x % 3 ^ J = r)).card =
        ((Finset.range 3).filter
          (fun t => op114_n04b_gateFreeB (r + t * 3 ^ J) (J + 1) = true)).card := by
    intro r hr
    have hr' : r < 3 ^ J := ((op114_n04b_mem_GF J r).1 hr).1
    have hP : 0 < 3 ^ J := Nat.pow_pos (by decide : 0 < 3)
    symm
    apply Finset.card_bij (fun t _ => r + t * 3 ^ J)
    · intro t ht
      have ht' := Finset.mem_filter.1 ht
      have ht3 : t < 3 := Finset.mem_range.1 ht'.1
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · refine (op114_n04b_mem_GF (J + 1) _).2 ⟨?_, ?_⟩
        · rw [hpow]
          have hmul : t * 3 ^ J ≤ 2 * 3 ^ J := Nat.mul_le_mul_right _ (by omega : t ≤ 2)
          omega
        · exact (op114_n04b_gateFreeB_iff _ _).1 ht'.2
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
    · intro t₁ ht₁ t₂ ht₂ heq
      have h3 : t₁ * 3 ^ J = t₂ * 3 ^ J := Nat.add_left_cancel heq
      have h2 : 3 ^ J * t₁ = 3 ^ J * t₂ := by
        calc 3 ^ J * t₁ = t₁ * 3 ^ J := Nat.mul_comm _ _
          _ = t₂ * 3 ^ J := h3
          _ = 3 ^ J * t₂ := Nat.mul_comm _ _
      exact Nat.eq_of_mul_eq_mul_left hP h2
    · intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hxm := (op114_n04b_mem_GF (J + 1) x).1 hx'.1
      rw [hpow] at hxm
      have hm := Nat.div_add_mod x (3 ^ J)
      rw [Nat.mul_comm] at hm
      have hxdecomp : r + x / 3 ^ J * 3 ^ J = x := by omega
      refine ⟨x / 3 ^ J,
        Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hP).2 hxm.1), ?_⟩, hxdecomp⟩
      show op114_n04b_gateFreeB (r + x / 3 ^ J * 3 ^ J) (J + 1) = true
      rw [hxdecomp]
      exact (op114_n04b_gateFreeB_iff x (J + 1)).2 hxm.2
  rw [op114_n04b_A_eq_sum, op114_n04b_B_eq_sum, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hfiber,
    Finset.sum_congr rfl (fun r hr =>
      op114_n04b_fiber_card J r ((op114_n04b_mem_GF J r).1 hr).1 ((op114_n04b_mem_GF J r).1 hr).2),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases h : gstCarry r J = 0 ∨ gstCarry r J = 3 <;> simp [h]

/-- THE COUNT BOUNDS: the gate-free numbers at least double and at most triple at each depth. -/
-- LABEL: NEW (op114_n04b_count + op114_n04b_partition)
theorem op114_n04b_count_bounds (J : Nat) :
    2 * (op114_n04b_GF J).card ≤ (op114_n04b_GF (J + 1)).card ∧
      (op114_n04b_GF (J + 1)).card ≤ 3 * (op114_n04b_GF J).card := by
  rw [op114_n04b_count J]
  have hpart := op114_n04b_partition J
  omega

/-- The other form of the count law: exactly the `A J` numbers lose one lift. -/
-- LABEL: NEW (op114_n04b_count + op114_n04b_partition)
theorem op114_n04b_count_lost (J : Nat) :
    (op114_n04b_GF (J + 1)).card = 3 * (op114_n04b_GF J).card - op114_n04b_A J := by
  rw [op114_n04b_count J]
  have hpart := op114_n04b_partition J
  omega

/-- THE INVERSE OF A UNIT ALONG THE POWERS OF THREE (the residue's successor rule): if `k ≡ 1 (mod 3)` then for
every `J` there is a `u` with `k · u ≡ 1 (mod 3^(J+1))`. -/
-- LABEL: NEW (core arithmetic: `Nat.div_add_mod`, induction on `J`)
theorem op114_n04b_aux_unit_inverse (k : Nat) (hk : k % 3 = 1) :
    ∀ J : Nat, ∃ u : Nat, k * u % 3 ^ (J + 1) = 1 := by
  intro J
  induction J with
  | zero =>
      refine ⟨1, ?_⟩
      simp only [Nat.zero_add, Nat.pow_one, Nat.mul_one]
      exact hk
  | succ J ih =>
      obtain ⟨u, hu⟩ := ih
      have hdm : 3 ^ (J + 1) * (k * u / 3 ^ (J + 1)) + k * u % 3 ^ (J + 1) = k * u :=
        Nat.div_add_mod (k * u) (3 ^ (J + 1))
      rw [hu] at hdm
      obtain ⟨A, hA⟩ : ∃ A, 3 ^ (J + 1) = A := ⟨_, rfl⟩
      have hApos : 0 < A := by
        rw [← hA]
        exact Nat.pow_pos (by decide : 0 < 3)
      rw [hA] at hdm hu
      set S := k * u / A with hS
      set t := (3 - S % 3) % 3 with ht
      have hlt : S % 3 < 3 := Nat.mod_lt _ (by decide)
      have hkt : (S + k * t) % 3 = 0 := by
        rw [ht, Nat.add_mod, Nat.mul_mod, hk]
        omega
      have hdm2 : 3 * ((S + k * t) / 3) + (S + k * t) % 3 = S + k * t := Nat.div_add_mod _ _
      rw [hkt, Nat.add_zero] at hdm2
      have hpow : 3 ^ (J + 1 + 1) = 3 * A := by
        have h : 3 ^ (J + 1 + 1) = 3 * 3 ^ (J + 1) := by
          rw [Nat.mul_comm]
          exact Nat.pow_succ 3 (J + 1)
        rw [hA] at h
        exact h
      refine ⟨u + A * t, ?_⟩
      have hk' : k * (u + A * t) = 1 + A * (3 * ((S + k * t) / 3)) := by
        rw [Nat.mul_add, ← hdm, hdm2]
        ring
      have hk'' : k * (u + A * t) = 1 + 3 * A * ((S + k * t) / 3) := by
        rw [hk']
        ring
      rw [hpow, hk'', Nat.add_mul_mod_self_left]
      have hA3 : 3 ≤ 3 ^ (J + 1 + 1) :=
        Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega : 1 ≤ J + 1 + 1)
      rw [hpow] at hA3
      exact Nat.mod_eq_of_lt (by omega)

/-- Multiplying a residue by the inverse of the unit recovers the residue: `(x · u mod n) · c ≡ x (mod n)`. -/
-- LABEL: NEW (core arithmetic)
theorem op114_n04b_aux_unit_mul (n c u x : Nat) (hu : c * u % n = 1) : (x * u % n) * c % n = x % n := by
  have h1 : (x * u % n) * c % n = x * u * c % n := Nat.mod_mul_mod (x * u) c n
  have h2 : x * u * c = x * (c * u) := by ring
  have h3 : x * (c * u) % n = (x % n * (c * u % n)) % n := Nat.mul_mod x (c * u) n
  rw [h1, h2, h3, hu, Nat.mul_one, Nat.mod_mod]

/-- THE UNIT CANCELS: `x · c ≡ y · c (mod n)` gives `x ≡ y (mod n)` when `c` has an inverse. -/
-- LABEL: NEW (core arithmetic)
theorem op114_n04b_aux_unit_cancel (n c u x y : Nat) (hu : c * u % n = 1) (h : x * c % n = y * c % n) :
    x % n = y % n := by
  have h1 : (x * c % n) * u % n = (y * c % n) * u % n := by rw [h]
  simp only [Nat.mod_mul_mod, show x * c * u = x * (c * u) from by ring,
    show y * c * u = y * (c * u) from by ring] at h1
  rw [Nat.mul_mod x (c * u) n, Nat.mul_mod y (c * u) n, hu, Nat.mul_one, Nat.mul_one,
    Nat.mod_mod, Nat.mod_mod] at h1
  exact h1

/-- THE GATE-FREE NUMBERS ARE THE ODOMETER TREE: for `J ≥ 1` the gate-free numbers below `3^J` are as many as the
gate-free classes of N03A at scale `J - 1` — multiplication by the tower value `c (J - 1)`, a unit modulo three,
permutes the residues modulo `3^J` and carries the classes onto the numbers. -/
-- LABEL: NEW (op114_n04b_aux_unit_inverse + op114_n04b_aux_unit_cancel; the bridge between N03A's classes and the numbers)
theorem op114_n04b_count_odometer (J : Nat) (hJ : 1 ≤ J) : (op114_n04b_GF J).card = op114_n03a_N (J - 1) := by
  have hc1 : c (J - 1) % 3 = 1 := by
    rcases Nat.eq_zero_or_pos (J - 1) with h0 | h1
    · rw [h0]
      decide
    · obtain ⟨s, hs⟩ : ∃ s, J - 1 = s + 1 := ⟨J - 2, by omega⟩
      rw [hs]
      exact op114_n03a_c_succ_unit s
  obtain ⟨u, hu⟩ := op114_n04b_aux_unit_inverse (c (J - 1)) hc1 (J - 1)
  have hpow : 3 ^ (J - 1 + 1) = 3 ^ J := by congr 1; omega
  rw [hpow] at hu
  have hbridge : ∀ r : Nat,
      op114_n04b_gateFree (r * c (J - 1) % 3 ^ J) J ↔ op114_n03a_gateFree r (J - 1) := by
    intro r
    rw [op114_n04b_gateFree_mod]
    unfold op114_n04b_gateFree op114_n03a_gateFree
    constructor
    · intro h p hp
      exact h p (by omega)
    · intro h p hp
      exact h p (by omega)
  have hbound : ∀ r ∈ op114_n03a_classes (J - 1), r < 3 ^ J := by
    intro r hr
    have h := ((op114_n03a_mem_classes (J - 1) r).1 hr).1
    rw [hpow] at h
    exact h
  unfold op114_n03a_N
  symm
  apply Finset.card_bij (fun r _ => r * c (J - 1) % 3 ^ J)
  · intro r hr
    refine (op114_n04b_mem_GF J _).2 ⟨Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)), ?_⟩
    exact (hbridge r).2 ((op114_n03a_mem_classes (J - 1) r).1 hr).2
  · intro r₁ hr₁ r₂ hr₂ heq
    have hcancel := op114_n04b_aux_unit_cancel (3 ^ J) (c (J - 1)) u r₁ r₂ hu heq
    rw [Nat.mod_eq_of_lt (hbound r₁ hr₁), Nat.mod_eq_of_lt (hbound r₂ hr₂)] at hcancel
    exact hcancel
  · intro Y hY
    have hY' := (op114_n04b_mem_GF J Y).1 hY
    have hf : (Y * u % 3 ^ J) * c (J - 1) % 3 ^ J = Y := by
      rw [op114_n04b_aux_unit_mul (3 ^ J) (c (J - 1)) u Y hu, Nat.mod_eq_of_lt hY'.1]
    refine ⟨Y * u % 3 ^ J, ?_, hf⟩
    refine (op114_n03a_mem_classes (J - 1) _).2 ⟨?_, ?_⟩
    · rw [hpow]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
    · refine (hbridge (Y * u % 3 ^ J)).1 ?_
      rw [hf]
      exact hY'.2

/-- The gate-free numbers below 3 are `0` and `1` (kernel numerals). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_GF_one : op114_n04b_GF 1 = {0, 1} := by decide

/-- The gate-free numbers below 9 (kernel numerals). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_GF_two : op114_n04b_GF 2 = {0, 1, 3, 4, 7} := by decide

/-- The gate-free numbers below 27 (kernel numerals). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_GF_three :
    op114_n04b_GF 3 = {0, 1, 3, 4, 7, 9, 10, 12, 13, 16, 21, 22} := by decide

/-- `|GF 1| = 2` (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_card_one : (op114_n04b_GF 1).card = 2 := by decide

/-- `|GF 2| = 5` (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_card_two : (op114_n04b_GF 2).card = 5 := by decide

/-- `|GF 3| = 12` (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_card_three : (op114_n04b_GF 3).card = 12 := by decide

/-- `|GF 4| = 30` (kernel-decided: the 81 numbers below 81). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_card_four : (op114_n04b_GF 4).card = 30 := by decide

/-- `|GF 5| = 74` (kernel-decided: the 243 numbers below 243). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_card_five : (op114_n04b_GF 5).card = 74 := by decide

-- `|GF 6| = 184` is NOT kernel-decided here: the decision of the 729 numbers below 729 exceeds the elaborator's
-- recursion depth (pre-check run 53263478555); the number is a fact of the calculation only.

/-- `A 1 = 1`, `B 1 = 1`: among `0` and `1` only `0` has carry 0 or 3 at row 1 (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_A_one : op114_n04b_A 1 = 1 := by decide

/-- `B 1 = 1` (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_B_one : op114_n04b_B 1 = 1 := by decide

/-- `A 2 = 3` (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_A_two : op114_n04b_A 2 = 3 := by decide

/-- `B 2 = 2` (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_B_two : op114_n04b_B 2 = 2 := by decide

/-- The count law at depth 1 read on the numerals: `|GF 2| = 2 · A 1 + 3 · B 1 = 2 · 1 + 3 · 1`. -/
-- LABEL: NEW (op114_n04b_count + the numerals above)
theorem op114_n04b_count_one : (op114_n04b_GF 2).card = 2 * op114_n04b_A 1 + 3 * op114_n04b_B 1 :=
  op114_n04b_count 1

/-- The count law at depth 2 read on the numerals: `|GF 3| = 2 · 3 + 3 · 2 = 12`. -/
-- LABEL: NEW (op114_n04b_count + the numerals above)
theorem op114_n04b_count_two : (op114_n04b_GF 3).card = 2 * 3 + 3 * 2 := by
  rw [op114_n04b_count 2, op114_n04b_A_two, op114_n04b_B_two]

/-! ## §4 The digit-free subset -/

/-- A number `Y` is DIGIT-FREE below depth `J` when no row `p < J` has digit two. -/
-- LABEL: NEW (definitional)
def op114_n04b_digitFree (Y J : Nat) : Prop := ∀ p < J, gstDigit Y p ≠ 2

/-- The Boolean digit-free flag of a number below depth `J`. -/
-- LABEL: NEW (definitional)
def op114_n04b_digitFreeB (Y J : Nat) : Bool := (List.range J).all (fun p => decide (gstDigit Y p ≠ 2))

/-- The digit-free numbers below `3^J`. -/
-- LABEL: NEW (definitional)
def op114_n04b_DF (J : Nat) : Finset Nat :=
  (Finset.range (3 ^ J)).filter (fun Y => op114_n04b_digitFreeB Y J = true)

/-- The Boolean digit-free flag decides digit-freeness. -/
-- LABEL: NEW (List.all_eq_true)
theorem op114_n04b_digitFreeB_iff (Y J : Nat) : op114_n04b_digitFreeB Y J = true ↔ op114_n04b_digitFree Y J := by
  constructor
  · intro h p hp
    have hall := (List.all_eq_true).1 h p (List.mem_range.2 hp)
    exact of_decide_eq_true hall
  · intro h
    unfold op114_n04b_digitFreeB
    rw [List.all_eq_true]
    intro p hp
    exact decide_eq_true (h p (List.mem_range.1 hp))

/-- Membership in the set of digit-free numbers. -/
-- LABEL: NEW (op114_n04b_digitFreeB_iff)
theorem op114_n04b_mem_DF (J Y : Nat) : Y ∈ op114_n04b_DF J ↔ Y < 3 ^ J ∧ op114_n04b_digitFree Y J := by
  constructor
  · intro h
    have h' := Finset.mem_filter.1 h
    exact ⟨Finset.mem_range.1 h'.1, (op114_n04b_digitFreeB_iff Y J).1 h'.2⟩
  · intro h
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, (op114_n04b_digitFreeB_iff Y J).2 h.2⟩

/-- DIGIT-FREE NUMBERS ARE GATE-FREE. -/
-- LABEL: NEW (definitional)
theorem op114_n04b_digitFree_imp_gateFree (Y J : Nat) (h : op114_n04b_digitFree Y J) :
    op114_n04b_gateFree Y J := by
  intro p hp hg
  exact h p hp hg.1

/-- Digits at row `p` depend on the residue modulo `3^(p+1)` only. -/
-- LABEL: NEW (N03A `op114_n03a_cell_congr`)
theorem op114_n04b_digit_congr (Y Z p : Nat) (h : Y % 3 ^ (p + 1) = Z % 3 ^ (p + 1)) :
    gstDigit Y p = gstDigit Z p := (op114_n03a_cell_congr Y Z p h).1

/-- Digit-freeness below depth `J` is a property of the residue modulo `3^J`. -/
-- LABEL: NEW (op114_n04b_digit_congr + `Nat.mod_mod_of_dvd`)
theorem op114_n04b_digitFree_congr (Y Z J : Nat) (h : Y % 3 ^ J = Z % 3 ^ J) :
    op114_n04b_digitFree Y J ↔ op114_n04b_digitFree Z J := by
  have hdvd : ∀ p : Nat, p < J → 3 ^ (p + 1) ∣ 3 ^ J := fun p hp => Nat.pow_dvd_pow 3 (by omega : p + 1 ≤ J)
  constructor
  · intro hg p hp hd
    have hres : Y % 3 ^ (p + 1) = Z % 3 ^ (p + 1) := by
      rw [← Nat.mod_mod_of_dvd Y (hdvd p hp), h, Nat.mod_mod_of_dvd Z (hdvd p hp)]
    rw [← op114_n04b_digit_congr Y Z p hres] at hd
    exact hg p hp hd
  · intro hg p hp hd
    have hres : Z % 3 ^ (p + 1) = Y % 3 ^ (p + 1) := by
      rw [← Nat.mod_mod_of_dvd Z (hdvd p hp), ← h, Nat.mod_mod_of_dvd Y (hdvd p hp)]
    rw [← op114_n04b_digit_congr Z Y p hres] at hd
    exact hg p hp hd

/-- THE LIFT LAW OF THE DIGIT-FREE NUMBERS: exactly two lifts. -/
-- LABEL: NEW (op114_n04b_lift_rows / op114_n04b_lift_digit on digits)
theorem op114_n04b_digitFree_lift_iff (J r t : Nat) (hr : r < 3 ^ J) :
    op114_n04b_digitFree (r + t * 3 ^ J) (J + 1) ↔ op114_n04b_digitFree r J ∧ t % 3 ≠ 2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp hd
      exact h p (by omega) (by rw [(op114_n04b_lift_rows J r t p hp).1]; exact hd)
    · intro ht
      have hd : gstDigit (r + t * 3 ^ J) J ≠ 2 := h J (Nat.le_refl _)
      rw [op114_n04b_lift_digit J r t hr, ht] at hd
      exact hd rfl
  · rintro ⟨h, ht⟩ p hp hd
    rcases Nat.lt_or_ge p J with hlt | hge
    · exact h p hlt (by rw [← (op114_n04b_lift_rows J r t p hlt).1]; exact hd)
    · have hpe : J = p := by omega
      subst hpe
      rw [op114_n04b_lift_digit J r t hr] at hd
      exact ht hd

/-- THE DIGIT-FREE NUMBERS ARE `2^J` BELOW `3^J`: each digit-free number has exactly two digit-free lifts. -/
-- LABEL: NEW (op114_n04b_digitFree_lift_iff + fiberwise counting)
theorem op114_n04b_DF_card (J : Nat) : (op114_n04b_DF J).card = 2 ^ J := by
  induction J with
  | zero => decide
  | succ J ih =>
      have hmaps : ∀ x ∈ op114_n04b_DF (J + 1), x % 3 ^ J ∈ op114_n04b_DF J := by
        intro x hx
        have hx' := (op114_n04b_mem_DF (J + 1) x).1 hx
        refine (op114_n04b_mem_DF J (x % 3 ^ J)).2 ⟨Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)), ?_⟩
        intro p hp hd
        have hdvd : 3 ^ (p + 1) ∣ 3 ^ J := Nat.pow_dvd_pow 3 (by omega : p + 1 ≤ J)
        have hd' : gstDigit (x % 3 ^ J) p = gstDigit x p :=
          op114_n04b_digit_congr _ _ p (Nat.mod_mod_of_dvd x hdvd)
        exact hx'.2 p (by omega) (by rw [← hd']; exact hd)
      have hpow : 3 ^ (J + 1) = 3 * 3 ^ J := by rw [Nat.mul_comm]; exact Nat.pow_succ 3 J
      have hfiber : ∀ r ∈ op114_n04b_DF J,
          ((op114_n04b_DF (J + 1)).filter (fun x => x % 3 ^ J = r)).card = 2 := by
        intro r hr
        have hr' : r < 3 ^ J := ((op114_n04b_mem_DF J r).1 hr).1
        have hdf : op114_n04b_digitFree r J := ((op114_n04b_mem_DF J r).1 hr).2
        have hP : 0 < 3 ^ J := Nat.pow_pos (by decide : 0 < 3)
        rw [← Finset.card_range 2]
        symm
        apply Finset.card_bij (fun t _ => r + t * 3 ^ J)
        · intro t ht
          have ht2 : t < 2 := Finset.mem_range.1 ht
          refine Finset.mem_filter.2 ⟨?_, ?_⟩
          · refine (op114_n04b_mem_DF (J + 1) _).2 ⟨?_, ?_⟩
            · rw [hpow]
              have hmul : t * 3 ^ J ≤ 1 * 3 ^ J := Nat.mul_le_mul_right _ (by omega : t ≤ 1)
              omega
            · exact (op114_n04b_digitFree_lift_iff J r t hr').2 ⟨hdf, by omega⟩
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
        · intro t₁ ht₁ t₂ ht₂ heq
          have h3 : t₁ * 3 ^ J = t₂ * 3 ^ J := Nat.add_left_cancel heq
          have h2 : 3 ^ J * t₁ = 3 ^ J * t₂ := by
            calc 3 ^ J * t₁ = t₁ * 3 ^ J := Nat.mul_comm _ _
              _ = t₂ * 3 ^ J := h3
              _ = 3 ^ J * t₂ := Nat.mul_comm _ _
          exact Nat.eq_of_mul_eq_mul_left hP h2
        · intro x hx
          have hx' := Finset.mem_filter.1 hx
          have hxm := (op114_n04b_mem_DF (J + 1) x).1 hx'.1
          rw [hpow] at hxm
          have hm := Nat.div_add_mod x (3 ^ J)
          rw [Nat.mul_comm] at hm
          have hxd : x / 3 ^ J < 2 := by
            have hd : gstDigit x J ≠ 2 := hxm.2 J (by omega)
            unfold gstDigit at hd
            have hlt : x / 3 ^ J % 3 < 3 := Nat.mod_lt _ (by decide)
            have hle : x / 3 ^ J < 3 := (Nat.div_lt_iff_lt_mul hP).2 hxm.1
            omega
          have hxdecomp : r + x / 3 ^ J * 3 ^ J = x := by omega
          exact ⟨x / 3 ^ J, Finset.mem_range.2 hxd, hxdecomp⟩
      have h1 : (op114_n04b_DF (J + 1)).card = ∑ _r ∈ op114_n04b_DF J, 2 := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber]
      have h2 : ∑ _r ∈ op114_n04b_DF J, 2 = 2 * (op114_n04b_DF J).card := by
        rw [Finset.card_eq_sum_ones, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by omega)
      rw [h1, h2, ih, Nat.pow_succ]
      ring

/-- The digit-free numbers are among the gate-free numbers. -/
-- LABEL: NEW (op114_n04b_digitFree_imp_gateFree)
theorem op114_n04b_DF_subset_GF (J : Nat) : op114_n04b_DF J ⊆ op114_n04b_GF J := by
  intro Y hY
  have hY' := (op114_n04b_mem_DF J Y).1 hY
  exact (op114_n04b_mem_GF J Y).2 ⟨hY'.1, op114_n04b_digitFree_imp_gateFree Y J hY'.2⟩

/-- At least `2^J` gate-free numbers below `3^J`. -/
-- LABEL: NEW (op114_n04b_DF_card + `Finset.card_le_card`)
theorem op114_n04b_count_lower (J : Nat) : 2 ^ J ≤ (op114_n04b_GF J).card := by
  rw [← op114_n04b_DF_card J]
  exact Finset.card_le_card (op114_n04b_DF_subset_GF J)

/-- GATE-FREE DOES NOT IMPLY DIGIT-FREE: `7 = 21₃` is gate-free below 2, has a digit two at row 1 with carry 1 —
a DESTROY row (kernel numerals). -/
-- LABEL: NEW (kernel numerals + op114_n04b_row_destroy_iff)
theorem op114_n04b_seven :
    op114_n04b_gateFree 7 2 ∧ ¬ op114_n04b_digitFree 7 2 ∧ gstCarry 7 1 = 1 ∧
      pbRowEvent 7 1 = GSTOmegaEvent.destroy := by
  have hc : gstCarry 7 1 = 1 := by decide
  refine ⟨?_, ?_, hc, ?_⟩
  · exact (op114_n04b_gateFreeB_iff 7 2).1 (by decide)
  · intro h
    have h2 : gstDigit 7 1 = 2 := by decide
    exact h 1 (by omega) h2
  · exact (op114_n04b_row_destroy_iff 7 1).2 ⟨by decide, (op114_n04b_balanced_iff 7 1).2 (Or.inl hc)⟩

/-- Below 7 the gate-free numbers below 9 are the digit-free ones: `7` is the smallest gate-free number with a
digit two (kernel numerals). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n04b_smallest : ∀ Y < 7, op114_n04b_gateFree Y 2 → op114_n04b_digitFree Y 2 := by
  have hb : ∀ Y < 7, op114_n04b_gateFreeB Y 2 = true → op114_n04b_digitFreeB Y 2 = true := by decide
  intro Y hY hgf
  exact (op114_n04b_digitFreeB_iff Y 2).1 (hb Y hY ((op114_n04b_gateFreeB_iff Y 2).2 hgf))

/-! ## §5 The sockets in set form (unproved inputs) -/

/-- THE GATE-FREE NUMBERS READ THROUGH THE ODOMETER: for `J ≥ 2` the number `m · E_(J-2)` is gate-free below `J`
exactly when the class `m` is gate-free at scale `J - 1` in the sense of N03A (`E (J-2) = c (J-1)`). -/
-- LABEL: NEW (N03A `op114_n03a_tower_eq_spine`)
theorem op114_n04b_gateFree_odometer (m J : Nat) (hJ : 2 ≤ J) :
    op114_n04b_gateFree (m * op114_b2_E (J - 2)) J ↔ op114_n03a_gateFree m (J - 1) := by
  have hE : c (J - 1) = op114_b2_E (J - 2) := by
    have h := op114_n03a_tower_eq_spine (J - 2)
    rw [show J - 2 + 1 = J - 1 by omega] at h
    exact h
  rw [← hE]
  unfold op114_n04b_gateFree op114_n03a_gateFree
  constructor
  · intro h p hp
    exact h p (by omega)
  · intro h p hp
    exact h p (by omega)

/-- THE ROW SHIFT: multiplication by three shifts every row by one edge; the lift `3 · Y` is gate-free below
`J + 1` exactly when `Y` is gate-free below `J` (row zero of `3 · Y` has digit zero). -/
-- LABEL: NEW (`gstDigit_mul_three_shift`, `gstCarry_mul_three_shift`)
theorem op114_n04b_gateFree_shift (Y J : Nat) :
    op114_n04b_gateFree (3 * Y) (J + 1) ↔ op114_n04b_gateFree Y J := by
  constructor
  · intro h p hp hg
    refine h (p + 1) (by omega) ⟨?_, ?_⟩
    · rw [gstDigit_mul_three_shift]
      exact hg.1
    · rw [gstCarry_mul_three_shift]
      exact hg.2
  · intro h p hp hg
    rcases Nat.eq_zero_or_pos p with h0 | h1
    · subst h0
      have hd : gstDigit (3 * Y) 0 = 0 := by
        unfold gstDigit
        simp only [Nat.pow_zero, Nat.div_one, Nat.mul_mod_right]
      exact absurd hg.1 (by rw [hd]; decide)
    · obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      subst hp'
      refine h p' (by omega) ⟨?_, ?_⟩
      · rw [← gstDigit_mul_three_shift]
        exact hg.1
      · rw [← gstCarry_mul_three_shift]
        exact hg.2

/-- The one-step stability of the spine unit: `E (J - 1) ≡ E (J - 2) (mod 3^J)` for `J ≥ 2`. -/
-- LABEL: RESTATEMENT of B2 `op114_b2_E_stable_step` at the index `J - 2` (necessary bridge of the socket equivalence).
theorem op114_n04b_E_step (J : Nat) (hJ : 2 ≤ J) :
    op114_b2_E (J - 1) % 3 ^ J = op114_b2_E (J - 2) % 3 ^ J := by
  have h := op114_b2_E_stable_step (J - 2)
  rw [show J - 2 + 1 = J - 1 by omega, show J - 2 + 2 = J by omega] at h
  exact h

/-- THE ROW SHIFT FOR DIGITS. -/
-- LABEL: NEW (`gstDigit_mul_three_shift`)
theorem op114_n04b_digitFree_shift (Y J : Nat) :
    op114_n04b_digitFree (3 * Y) (J + 1) ↔ op114_n04b_digitFree Y J := by
  constructor
  · intro h p hp hd
    exact h (p + 1) (by omega) (by rw [gstDigit_mul_three_shift]; exact hd)
  · intro h p hp hd
    rcases Nat.eq_zero_or_pos p with h0 | h1
    · subst h0
      have hd0 : gstDigit (3 * Y) 0 = 0 := by
        unfold gstDigit
        simp only [Nat.pow_zero, Nat.div_one, Nat.mul_mod_right]
      exact absurd hd (by rw [hd0]; decide)
    · obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      subst hp'
      exact h p' (by omega) (by rw [← gstDigit_mul_three_shift]; exact hd)

/-- THE GATE SOCKET IN SET FORM (unproved input, never proved here): every nonzero class `m` leaves the gate-free
numbers at some depth `J ≥ 2` — the number `m · E_(J-2)` has a gate below row `J`.  Equivalent to N03A's gate socket
(`op114_n04b_gate_socket_iff`).  Calculation: over `1 ≤ m < 3^6` the least such `J` is at most 33. -/
-- LABEL: NEW (statement only; NOT proved)
def op114_n04b_gate_socket : Prop :=
  ∀ m : Nat, 1 ≤ m → ∃ J : Nat, 2 ≤ J ∧ ¬ op114_n04b_gateFree (m * op114_b2_E (J - 2)) J

/-- THE DIGIT SOCKET IN SET FORM (unproved input, never proved here): every nonzero class `m` has a digit two below
row `J` in `m · E_(J-2)` for some `J ≥ 2`.  Equivalent to the chart socket of N01C (`op114_n04b_digit_socket_iff`). -/
-- LABEL: NEW (statement only; NOT proved)
def op114_n04b_digit_socket : Prop :=
  ∀ m : Nat, 1 ≤ m → ∃ J : Nat, 2 ≤ J ∧ ¬ op114_n04b_digitFree (m * op114_b2_E (J - 2)) J

/-- THE SET FORM OF THE GATE SOCKET IMPLIES N03A'S SOCKET. -/
-- LABEL: NEW (op114_n04b_gateFree_odometer + N03A `op114_n03a_gateFree_mod`)
theorem op114_n04b_socket_imp_n03a (hsock : op114_n04b_gate_socket) : op114_n03a_gate_socket := by
  intro u hu hu3
  obtain ⟨J, hJ, hng⟩ := hsock u hu
  refine ⟨J - 1, by omega, ?_⟩
  intro hgf
  apply hng
  refine (op114_n04b_gateFree_odometer u J hJ).2 ?_
  rw [← op114_n03a_gateFree_mod u (J - 1)]
  exact hgf

/-- N03A'S SOCKET IMPLIES THE SET FORM OF THE GATE SOCKET: the units leave through the odometer, the other classes
through the row shift (strong induction on the class). -/
-- LABEL: NEW (op114_n04b_gateFree_odometer + op114_n04b_gateFree_shift + op114_n04b_gateFree_congr)
theorem op114_n04b_n03a_imp_socket (hsock : op114_n03a_gate_socket) : op114_n04b_gate_socket := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos (m % 3) with h0 | h3
      · have hdm := Nat.div_add_mod m 3
        rw [h0, Nat.add_zero] at hdm
        have hd : m = 3 * (m / 3) := by omega
        obtain ⟨J', hJ', hng⟩ := ih (m / 3) (by omega) (by omega)
        have hstep := op114_n04b_E_step J' hJ'
        have hcongr : (m / 3) * op114_b2_E (J' - 1) % 3 ^ J' = (m / 3) * op114_b2_E (J' - 2) % 3 ^ J' := by
          rw [Nat.mul_mod (m / 3) (op114_b2_E (J' - 1)) (3 ^ J'),
            Nat.mul_mod (m / 3) (op114_b2_E (J' - 2)) (3 ^ J'), hstep]
        have hsplit : 3 * (m / 3) * op114_b2_E (J' - 1) = 3 * ((m / 3) * op114_b2_E (J' - 1)) := by ring
        refine ⟨J' + 1, by omega, ?_⟩
        show ¬ op114_n04b_gateFree (m * op114_b2_E (J' + 1 - 2)) (J' + 1)
        rw [show J' + 1 - 2 = J' - 1 by omega, hd, hsplit, op114_n04b_gateFree_shift]
        intro hgf
        exact hng ((op114_n04b_gateFree_congr _ _ _ hcongr).1 hgf)
      · obtain ⟨s, hs, hnot⟩ := hsock m hm (Nat.ne_of_gt h3)
        refine ⟨s + 1, by omega, ?_⟩
        show ¬ op114_n04b_gateFree (m * op114_b2_E (s + 1 - 2)) (s + 1)
        rw [op114_n04b_gateFree_odometer m (s + 1) (by omega), show s + 1 - 1 = s by omega]
        intro hgf
        apply hnot
        rw [op114_n03a_gateFree_mod m s]
        exact hgf

/-- THE GATE SOCKET IN SET FORM IS N03A'S GATE SOCKET. -/
-- LABEL: NEW (op114_n04b_socket_imp_n03a + op114_n04b_n03a_imp_socket)
theorem op114_n04b_gate_socket_iff : op114_n04b_gate_socket ↔ op114_n03a_gate_socket :=
  ⟨op114_n04b_socket_imp_n03a, op114_n04b_n03a_imp_socket⟩

/-- THE SET FORM OF THE DIGIT SOCKET IMPLIES N01C'S CHART SOCKET. -/
-- LABEL: NEW (B2 `op114_b2_E_stable`, `op114_b2_E_stable_step`, MY49 `my49_digit3_congr`)
theorem op114_n04b_digit_socket_imp_n01c (hsock : op114_n04b_digit_socket) : op114_n01c_socket := by
  intro u hu hu3
  obtain ⟨J, hJ, hng⟩ := hsock u hu
  obtain ⟨p, hp, hd⟩ : ∃ p, p < J ∧ gstDigit (u * op114_b2_E (J - 2)) p = 2 := by
    by_contra hall
    apply hng
    intro p hp hdp
    exact hall ⟨p, hp, hdp⟩
  refine ⟨p, ?_⟩
  show digit3 (u * op114_b2_E p) p = 2
  have hE : op114_b2_E (J - 2) % 3 ^ (p + 1) = op114_b2_E p % 3 ^ (p + 1) := by
    rcases Nat.lt_or_ge p (J - 1) with hlt | hge
    · have hstable := op114_b2_E_stable p (J - 2) (by omega : p ≤ J - 2)
      have hdvd : 3 ^ (p + 1) ∣ 3 ^ (p + 2) := Nat.pow_dvd_pow 3 (by omega : p + 1 ≤ p + 2)
      rw [← Nat.mod_mod_of_dvd (op114_b2_E (J - 2)) hdvd, ← Nat.mod_mod_of_dvd (op114_b2_E p) hdvd, hstable]
    · have hp1 : p + 1 = J := by omega
      have hpJ : p = J - 1 := by omega
      have hstep := op114_n04b_E_step J hJ
      rw [hp1, hpJ]
      exact hstep.symm
  have hres : (u * op114_b2_E (J - 2)) % 3 ^ (p + 1) = (u * op114_b2_E p) % 3 ^ (p + 1) := by
    rw [Nat.mul_mod u (op114_b2_E (J - 2)) (3 ^ (p + 1)), Nat.mul_mod u (op114_b2_E p) (3 ^ (p + 1)), hE]
  have hcongr := my49_digit3_congr (u * op114_b2_E (J - 2)) (u * op114_b2_E p) (p + 1) p hres (by omega)
  rw [← hcongr]
  exact hd

/-- N01C'S CHART SOCKET IMPLIES THE SET FORM OF THE DIGIT SOCKET (strong induction on the class). -/
-- LABEL: NEW (op114_n04b_digitFree_shift + op114_n04b_digit_congr + B2 stability)
theorem op114_n04b_n01c_imp_digit_socket (hsock : op114_n01c_socket) : op114_n04b_digit_socket := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos (m % 3) with h0 | h3
      · have hdm := Nat.div_add_mod m 3
        rw [h0, Nat.add_zero] at hdm
        have hd : m = 3 * (m / 3) := by omega
        obtain ⟨J', hJ', hng⟩ := ih (m / 3) (by omega) (by omega)
        obtain ⟨p', hp', hd2⟩ : ∃ p', p' < J' ∧ gstDigit ((m / 3) * op114_b2_E (J' - 2)) p' = 2 := by
          by_contra hall
          apply hng
          intro p hp hdp
          exact hall ⟨p, hp, hdp⟩
        have hstep := op114_n04b_E_step J' hJ'
        have hcongr : (m / 3) * op114_b2_E (J' - 1) % 3 ^ J' = (m / 3) * op114_b2_E (J' - 2) % 3 ^ J' := by
          rw [Nat.mul_mod (m / 3) (op114_b2_E (J' - 1)) (3 ^ J'),
            Nat.mul_mod (m / 3) (op114_b2_E (J' - 2)) (3 ^ J'), hstep]
        have hdvd : 3 ^ (p' + 1) ∣ 3 ^ J' := Nat.pow_dvd_pow 3 (by omega : p' + 1 ≤ J')
        have hres : (m / 3) * op114_b2_E (J' - 1) % 3 ^ (p' + 1) =
            (m / 3) * op114_b2_E (J' - 2) % 3 ^ (p' + 1) := by
          rw [← Nat.mod_mod_of_dvd ((m / 3) * op114_b2_E (J' - 1)) hdvd, hcongr,
            Nat.mod_mod_of_dvd ((m / 3) * op114_b2_E (J' - 2)) hdvd]
        have hdig : gstDigit ((m / 3) * op114_b2_E (J' - 1)) p' = 2 := by
          rw [op114_n04b_digit_congr _ _ p' hres]
          exact hd2
        have hsplit : 3 * (m / 3) * op114_b2_E (J' - 1) = 3 * ((m / 3) * op114_b2_E (J' - 1)) := by ring
        refine ⟨J' + 1, by omega, ?_⟩
        show ¬ op114_n04b_digitFree (m * op114_b2_E (J' + 1 - 2)) (J' + 1)
        rw [show J' + 1 - 2 = J' - 1 by omega, hd, hsplit, op114_n04b_digitFree_shift]
        intro hdf
        exact hdf p' hp' hdig
      · obtain ⟨q, hq⟩ := hsock m hm (Nat.ne_of_gt h3)
        refine ⟨q + 2, by omega, ?_⟩
        show ¬ op114_n04b_digitFree (m * op114_b2_E (q + 2 - 2)) (q + 2)
        rw [show q + 2 - 2 = q by omega]
        intro hdf
        have h := hdf q (by omega)
        exact h hq

/-- THE DIGIT SOCKET IN SET FORM IS N01C'S CHART SOCKET. -/
-- LABEL: NEW (op114_n04b_digit_socket_imp_n01c + op114_n04b_n01c_imp_digit_socket)
theorem op114_n04b_digit_socket_iff : op114_n04b_digit_socket ↔ op114_n01c_socket :=
  ⟨op114_n04b_digit_socket_imp_n01c, op114_n04b_n01c_imp_digit_socket⟩

/-- The gate socket implies the digit socket (a gate is a digit two). -/
-- LABEL: NEW (op114_n04b_digitFree_imp_gateFree)
theorem op114_n04b_gate_socket_imp_digit_socket (hsock : op114_n04b_gate_socket) :
    op114_n04b_digit_socket := by
  intro m hm
  obtain ⟨J, hJ, hng⟩ := hsock m hm
  refine ⟨J, hJ, fun hdf => hng (op114_n04b_digitFree_imp_gateFree _ J hdf)⟩

/-- WHAT THE GATE SOCKET GIVES: under the socket every nonzero class `m` has a scale `s ≥ 1` at which its world
`gstNavigationConstant s m` has a gate in its first block — a Navigation witness.  (N03A
`op114_n03a_socket_closes_uniform` closes the PARENT worlds `gstNavigationConstant s (1 + 3^k u)`; here the world
of the class itself exits.)  The socket is a hypothesis; nothing here proves it. -/
-- LABEL: NEW (op114_n04b_gateFree_odometer + N03A `op114_n03a_world_gate_iff`)
theorem op114_n04b_socket_witness (hsock : op114_n04b_gate_socket) (m : Nat) (hm : 1 ≤ m) :
    ∃ s : Nat, 1 ≤ s ∧ GSTNavigationWitness (gstNavigationConstant s m) := by
  obtain ⟨J, hJ, hng⟩ := hsock m hm
  have hnot : ¬ op114_n03a_gateFree m (J - 1) := fun hgf => hng ((op114_n04b_gateFree_odometer m J hJ).2 hgf)
  obtain ⟨p, hp, hg⟩ : ∃ p, p ≤ J - 1 ∧ op114_n03a_gate (m * c (J - 1)) p := by
    by_contra hall
    apply hnot
    intro p hp hg
    exact hall ⟨p, hp, hg⟩
  have hs : 1 ≤ J - 1 := by omega
  have hgw : op114_n03a_gate (gstNavigationConstant (J - 1) m) p :=
    (op114_n03a_world_gate_iff (J - 1) m p hs hp).2 hg
  exact ⟨J - 1, hs, p, hgw.1, op114_n04b_gate_imp_witness _ _ hgw⟩

/-- THE ORBIT EVENT IN A UNIFORM CHART IS THE ROW EVENT OF THE ODOMETER. -/
-- LABEL: NEW (N03A `op114_n03a_aux_uniform_pair` + N2 `op114_n2_event_congr`)
theorem op114_n04b_omega_event_uniform (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : 4 * c s < 3 ^ k) :
    gstOmegaEvent s k m j = pbRowEvent (m * c s) j := by
  unfold gstOmegaEvent pbRowEvent
  apply op114_n2_event_congr
  · rw [(op114_n03a_aux_uniform_pair s k m j hs hj hk).1]
    rfl
  · rw [(op114_n03a_aux_uniform_pair s k m j hs hj hk).2]
    rfl

/-- SURVIVE on the orbit of a uniform chart is digit two with an extreme prefix of the odometer. -/
-- LABEL: NEW (op114_n04b_omega_event_uniform + op114_n04b_row_survive_iff)
theorem op114_n04b_omega_survive_uniform_iff (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : 4 * c s < 3 ^ k) :
    gstOmegaEvent s k m j = GSTOmegaEvent.survive ↔
      gstDigit (m * c s) j = 2 ∧ op114_n04b_extreme (m * c s) j := by
  rw [op114_n04b_omega_event_uniform s k m j hs hj hk]
  exact op114_n04b_row_survive_iff _ _

/-- DESTROY on the orbit of a uniform chart is digit two with a balanced prefix of the odometer. -/
-- LABEL: NEW (op114_n04b_omega_event_uniform + op114_n04b_row_destroy_iff)
theorem op114_n04b_omega_destroy_uniform_iff (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : 4 * c s < 3 ^ k) :
    gstOmegaEvent s k m j = GSTOmegaEvent.destroy ↔
      gstDigit (m * c s) j = 2 ∧ op114_n04b_balanced (m * c s) j := by
  rw [op114_n04b_omega_event_uniform s k m j hs hj hk]
  exact op114_n04b_row_destroy_iff _ _

/-- GATE-FREE BELOW `J` = NO SURVIVE ROW BELOW `J`: the gate-free numbers are the numbers whose physical row events
below depth `J` are never SURVIVE. -/
-- LABEL: NEW (op114_n04b_row_survive_iff + op114_n04b_gate_iff)
theorem op114_n04b_gateFree_iff_no_survive (Y J : Nat) :
    op114_n04b_gateFree Y J ↔ ∀ p < J, pbRowEvent Y p ≠ GSTOmegaEvent.survive := by
  constructor
  · intro h p hp hs
    obtain ⟨hd, hx⟩ := (op114_n04b_row_survive_iff Y p).1 hs
    exact h p hp ((op114_n04b_gate_iff Y p).2 ⟨hd, hx⟩)
  · intro h p hp hg
    have hx := (op114_n04b_gate_iff Y p).1 hg
    exact h p hp ((op114_n04b_row_survive_iff Y p).2 hx)

/-- GATE-FREE BELOW `J` = EVERY DIGIT-TWO ROW BELOW `J` IS A DESTROY ROW (a balanced prefix). -/
-- LABEL: NEW (the balanced-prefix law on the rows of a number)
theorem op114_n04b_gateFree_iff_destroy_rows (Y J : Nat) :
    op114_n04b_gateFree Y J ↔ ∀ p < J, gstDigit Y p = 2 → pbRowEvent Y p = GSTOmegaEvent.destroy := by
  constructor
  · intro h p hp hd
    rcases op114_n04b_prefix_dichotomy Y p with ⟨hx | hb, hnb⟩
    · exact absurd (h p hp ((op114_n04b_gate_iff Y p).2 ⟨hd, hx⟩)) id
    · exact (op114_n04b_row_destroy_iff Y p).2 ⟨hd, hb⟩
  · intro h p hp hg
    have hd : gstDigit Y p = 2 := hg.1
    have hdes := (op114_n04b_row_destroy_iff Y p).1 (h p hp hd)
    have hb := (op114_n04b_balanced_iff Y p).1 hdes.2
    have hc : gstCarry Y p = 0 ∨ gstCarry Y p = 3 := hg.2
    omega

/-- NOT GATE-FREE BELOW `J` = A NAVIGATION WITNESS BELOW ROW `J`. -/
-- LABEL: NEW (op114_n04b_gate_imp_witness)
theorem op114_n04b_not_gateFree_iff_witness (Y J : Nat) :
    ¬ op114_n04b_gateFree Y J ↔
      ∃ p : Nat, p < J ∧ gstDigit Y p = 2 ∧
        (gstSpaceAt Y p = GSTSpace.gstPlus ∨ gstSpaceAt Y p = GSTSpace.null) := by
  constructor
  · intro h
    by_contra hall
    apply h
    intro p hp hg
    exact hall ⟨p, hp, hg.1, op114_n04b_gate_imp_witness Y p hg⟩
  · rintro ⟨p, hp, hd, hsp⟩ h
    refine h p hp ⟨hd, ?_⟩
    rcases hsp with hs | hs
    · exact Or.inr ((op114_n04b_space_plus_iff_carry Y p).1 hs)
    · exact Or.inl ((op114_n04b_space_null_iff_carry Y p).1 hs)

#print axioms op114_n04b_gateFreeB_iff
#print axioms op114_n04b_mem_GF
#print axioms op114_n04b_gateFree_zero
#print axioms op114_n04b_aux_div_trichotomy_core
#print axioms op114_n04b_aux_div_trichotomy
#print axioms op114_n04b_carry_le_three
#print axioms op114_n04b_carry_zero_iff
#print axioms op114_n04b_carry_three_iff
#print axioms op114_n04b_carry_middle_iff
#print axioms op114_n04b_extreme_iff
#print axioms op114_n04b_balanced_iff
#print axioms op114_n04b_prefix_dichotomy
#print axioms op114_n04b_space_null_iff_carry
#print axioms op114_n04b_space_plus_iff_carry
#print axioms op114_n04b_space_iff
#print axioms op114_n04b_gate_iff
#print axioms op114_n04b_gate_imp_witness
#print axioms op114_n04b_row_survive_iff
#print axioms op114_n04b_row_destroy_iff
#print axioms op114_n04b_gateFree_congr
#print axioms op114_n04b_gateFree_mod
#print axioms op114_n04b_gateFree_stable
#print axioms op114_n04b_gateFree_one
#print axioms op114_n04b_lift_digit
#print axioms op114_n04b_lift_carry
#print axioms op114_n04b_lift_rows
#print axioms op114_n04b_prefix
#print axioms op114_n04b_lift_iff
#print axioms op114_n04b_fiber_card
#print axioms op114_n04b_lift_exists
#print axioms op114_n04b_lift_decomp
#print axioms op114_n04b_A_eq_sum
#print axioms op114_n04b_B_eq_sum
#print axioms op114_n04b_partition
#print axioms op114_n04b_count
#print axioms op114_n04b_count_bounds
#print axioms op114_n04b_count_lost
#print axioms op114_n04b_aux_unit_inverse
#print axioms op114_n04b_aux_unit_mul
#print axioms op114_n04b_aux_unit_cancel
#print axioms op114_n04b_count_odometer
#print axioms op114_n04b_GF_one
#print axioms op114_n04b_GF_two
#print axioms op114_n04b_GF_three
#print axioms op114_n04b_card_one
#print axioms op114_n04b_card_two
#print axioms op114_n04b_card_three
#print axioms op114_n04b_card_four
#print axioms op114_n04b_card_five
#print axioms op114_n04b_A_one
#print axioms op114_n04b_B_one
#print axioms op114_n04b_A_two
#print axioms op114_n04b_B_two
#print axioms op114_n04b_count_one
#print axioms op114_n04b_count_two
#print axioms op114_n04b_digitFreeB_iff
#print axioms op114_n04b_mem_DF
#print axioms op114_n04b_digitFree_imp_gateFree
#print axioms op114_n04b_digit_congr
#print axioms op114_n04b_digitFree_congr
#print axioms op114_n04b_digitFree_lift_iff
#print axioms op114_n04b_DF_card
#print axioms op114_n04b_DF_subset_GF
#print axioms op114_n04b_count_lower
#print axioms op114_n04b_seven
#print axioms op114_n04b_smallest
#print axioms op114_n04b_gateFree_odometer
#print axioms op114_n04b_gateFree_shift
#print axioms op114_n04b_E_step
#print axioms op114_n04b_digitFree_shift
#print axioms op114_n04b_socket_imp_n03a
#print axioms op114_n04b_n03a_imp_socket
#print axioms op114_n04b_gate_socket_iff
#print axioms op114_n04b_digit_socket_imp_n01c
#print axioms op114_n04b_n01c_imp_digit_socket
#print axioms op114_n04b_digit_socket_iff
#print axioms op114_n04b_gate_socket_imp_digit_socket
#print axioms op114_n04b_socket_witness
#print axioms op114_n04b_omega_event_uniform
#print axioms op114_n04b_omega_survive_uniform_iff
#print axioms op114_n04b_omega_destroy_uniform_iff
#print axioms op114_n04b_gateFree_iff_no_survive
#print axioms op114_n04b_gateFree_iff_destroy_rows
#print axioms op114_n04b_not_gateFree_iff_witness
