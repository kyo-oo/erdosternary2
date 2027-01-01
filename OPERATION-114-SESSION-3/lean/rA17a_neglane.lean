/-
rA17a_neglane.lean — SELECTOR ROUND r17a — THE NEGATIVE LANE OF THE MONOLITH IN CORE LEAN: THE INVERSE
RECEIPT, THE ANTI-SYMMETRY E ∩ E⁻¹ = {1}, THE GATE KILLS OF BOTH LANES, THE OFFSET-1 LAW, THE SHARED
DEATH OF THE MIRROR, THE λ_L RIDER, THE QUOTA TRICHOTOMY AND THE INTEGER CLASSIFICATION
(Operation 114, session 3; port of the repository's GSTNegativeLane.lean, whose 17 proof bodies are
placeholders).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1a_roof`, `r1c_tree_gate`, `r1d_statement`,
`r4a_kill`, `r4d_element`, `r5b_order`, `r10b_rider`, all of them earlier lane modules). No
placeholders, no new axioms, no kernel-bypass tactics, no `exponentiation.threshold` option (the
kernel evaluates only closed numeral identities here).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed (the monolith's `digit3 x p`).
The stabilised unit `e s = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)` of spine.lean is the monolith's `lteCoeff`
and its `lambdaL L`; `4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * e s` (`pow4_3s_eq`) and `e s % 3 = 1`.

THE DEFINITIONS OF THE MONOLITH, verbatim on ℕ:
  negExp m p     := if m % 3 ^ p = 0 then 0 else 3 ^ p - m % 3 ^ p     the exponent representing −m at scale p
  digit3Inv m p  := d p (4 ^ negExp m p)                               row p of 4 ^ (−m)
  NegShadowed m  := ∀ p, digit3Inv m p ≠ 2                              −m is a point of E
  mirrorVal n W  := 4 ^ negExp n W % 3 ^ (W + 1)                        the mirror in the (W + 1)-row window
  lambdaL L      := (4 ^ (3 ^ L) - 1) / 3 ^ (L + 1) = e L              the second source

THE INTEGER STATEMENTS OF THE MONOLITH IN ℕ.  The monolith states four theorems over ℤ
(`gate_law`, `offset_one_law`, the third conjunct of `lambda_L_rider`, `lambda_L_rider_second_order`)
and quantifies over ℤ in `intShadowed` and `all_integer_lane_classification`.  As in R6A's `Thin`,
an integer is carried by a sign parameter: the pair `(s, m)` reads the integer `m` when `s = 0` and
`−m` when `s = 1`.  `intShadowed s m` is the monolith's predicate at that integer.  An integer
divisibility `3 ^ k ∣ X − Y` is written as the congruence of ℕ obtained by moving the negative term
to the other side (`offset_one_law`: `X + 3 ^ (L + 1) ≡ Y`; the rider: `X + λ · A ≡ B`); the
geometric form of the rider is a statement of ℕ already and is kept verbatim.

Contents.
  Section 0 — the definitions and two window helpers: `mul_mod_right_self` (a multiple of the modulus
      is 0 modulo the modulus), `offset_reflect` (x + y ≡ a modulo n with x, y < n gives
      x ≡ a + n − y; variable modulus, the two cases x + y < n and n ≤ x + y < 2 n).
  Section 1 — the exponent bridge: `negExp_eq_target` (`negExp` is R10B's target residue of the added
      rider, the residue of −m), `negExp_lt`, `negExp_add_mod`, `negExp_mod_of_le` (the levels are
      nested), `negExp_of_add`, `negExp_unique`, `negExp_mirror` (the mirror `3 ^ L − m` at scale
      p ≤ L reads `m % 3 ^ p`), `negExp_mirror_succ` (at scale L + 1 it reads `2 · 3 ^ L + m`),
      `negExp_mirror_two` (at scale 2 L + 1 it reads `3 ^ L · (3 ^ (L + 1) − 1) + m`).
  Section 2 — `negExp_inverse_receipt` (4 ^ negExp m p · 4 ^ m ≡ 1 mod 3 ^ (p + 1); the hypothesis
      of the monolith is not needed), `digit3Inv_stable` (rows 0 .. p of `4 ^ negExp m p` are the
      negative-lane digits of m).
  Section 3 — the gate kills: `gate_digit_pos`, `gate_kill_pos`, `negExp_pow_mul`, `gate_digit_neg`,
      `gate_kill_neg`, `lane_gates_antisymmetric`, `gate_law` (sign parameter).
  Section 4 — anti-symmetry: `clean_unit_kill_row` (the kill at row v₃(u − 1); the case j = 0 of the
      monolith's proof route is handled by its own computation), `inverse_receipt_triviality`
      (E ∩ E⁻¹ = {1}), `clean_four_power_unit`, `inverse_receipt_triviality_four_power` (no m has
      both halves clean), `shadow_not_negShadowed`.
  Section 5 — the mirror: `shadow_mirror_prefix`, `shared_death_law`, `offset_one_law`,
      `offset_one_reflection`, `mirror_quota_trichotomy`.
  Section 6 — the rider: `rider_algebra`, `rider_core` (the additive form of the geometric law),
      `lambda_L_rider` (five conjuncts); the second order: `q_square_step`, `q_square_pred_step`,
      `q_square_pred_multiple` (the quadratic coefficient q(u² − 1) ≡ 1 modulo u),
      `negExp_mirror_three`, `rider_algebra_second`, `rider_core_second`,
      `lambda_L_rider_second_order`.
  Section 7 — the empty lane and the classification: `NegativeLaneEmpty` (the hypothesis),
      `all_integer_lane_classification`, `integer_classification_iff` (the classification is
      equivalent to the conjunction of the positive half and `NegativeLaneEmpty`),
      `gate_iff_exists_digit`, `negShadowed_iff_levels` (the negative lane in the survivor tree),
      and the relation of `NegativeLaneEmpty` to the gate (comment block).

THE RELATION OF `NegativeLaneEmpty` TO THE GATE.  `NegativeLaneEmpty` says that for every m ≥ 1 some
row p of `4 ^ negExp m p` carries the digit 2, where `negExp m p < 3 ^ p` is the residue of −m
modulo 3 ^ p: the witness is one row of a power of four whose exponent lies below 3 ^ p, and the
row is the row of the exponent's own scale.  The gate says that every power `4 ^ K` with K ≥ 5 has a
digit 2 in some row.  Neither statement implies the other by anything the lane proves:
  * `NegShadowed n` is equivalent to `∀ L, negExp n L ∈ surv (L + 1)` (`negShadowed_iff_levels`): the
    negative lane asks the survivor tree about the integer −n, the gate about the integer m
    (`R4D.shadow_iff_levels`); the two integers run through different residue classes
    (`lane_gates_antisymmetric`: a positive survivor is ≡ 3 ^ a modulo 3 ^ (a + 1), a negative one
    ≡ 2 · 3 ^ a), and no symmetry of the tree under r ↦ −r is available;
  * through the mirror, `NegShadowed (3 ^ L − m)` gives `d q (4 ^ m) ≠ 2` for q ≤ L only
    (`shadow_mirror_prefix`): a negative survivor at the mirror `3 ^ L − m` forces `4 ^ m` to be
    clean through row L at every scale L, which is the hypothesis of the gate's least
    counterexample, not its conclusion;
  * the lane proves the complementary relation: the integer classification is equivalent to
    "gate ∧ NegativeLaneEmpty" (`integer_classification_iff`).
Exact arithmetic (`../scripts/r17a_check.py`): `NegativeLaneEmpty` holds for all 0 < m < 3 ^ 12 with
the witness row at most 33 (the largest death row is 33, at m = 249318); the positive death row
(the least row carrying a digit 2) of the same exponents is at most 36 (at m = 124984).

REFUTED AND CORRECTED FORMS (exact arithmetic, `../scripts/r17a_check.py`; smallest counterexamples):
  * "negExp n L = (3 ^ L − n) % 3 ^ L for all n, L" — false; smallest counterexample n = 4, L = 1
    (negExp 4 1 = 2, (3 − 4) % 3 = 0).  The identity holds for n ≤ 3 ^ L (`negExp_mirror_mod`);
    the residue of −n modulo 3 ^ L is `negExp n L = (3 ^ L − n % 3 ^ L) % 3 ^ L` in general.
  * the hypothesis `0 < m % 3 ^ p` of `negExp_inverse_receipt` is redundant: the receipt holds
    for every m and p (`negExp_inverse_receipt'`), 78 732 cases 0 < m < 3 ^ 8, p < 12.
  * the docstring route of `clean_unit_kill_row` ("u⁻¹ ≡ 1 − 3 ^ j · y mod 3 ^ (j + 1)") fails at
    j = 0 (u = 1 + y with y ≡ 1 mod 3 is ≡ 2 mod 3 and its inverse is ≡ 2 mod 3, not 0); the
    statement holds at j = 0 as well and the proof treats j = 0 by its own computation.
  * "for every k ≥ 1 some row p with 3 ^ p > k of 4 ^ (3 ^ p − k) carries the digit 2" (the reading
    of `NegativeLaneEmpty` with the witness row forced above the exponent): the lane's witness p
    for m = k need not satisfy 3 ^ p > k and no such row is produced; the statement is not claimed.
Every theorem of the monolith holds in ℕ in the form stated below; no statement needed a
mathematical correction.
-/

import spine
import quiet_tree
import r1a_roof
import r1c_tree_gate
import r1d_statement
import r4a_kill
import r4d_element
import r5b_order
import r10b_rider

set_option maxHeartbeats 1000000

namespace R17A

/-! ### Section 0 — the definitions of the monolith -/

/-- The monolith's `negExp`: the positive exponent representing `−m` at scale `p` (the class of
`−m` modulo `3 ^ p` is `3 ^ p − m % 3 ^ p`). -/
def negExp (m p : Nat) : Nat := if m % 3 ^ p = 0 then 0 else 3 ^ p - m % 3 ^ p

/-- The negative-lane digit: row `p` of `4 ^ (−m)`, a digit of the POSITIVE power `4 ^ negExp m p`. -/
def digit3Inv (m p : Nat) : Nat := d p (4 ^ negExp m p)

/-- `−m` is a point of E: every row of `4 ^ (−m)` avoids the digit 2. -/
def NegShadowed (m : Nat) : Prop := ∀ p : Nat, digit3Inv m p ≠ 2

/-- THE SHADOW PREDICATE ON ℤ, through the sign parameter: the pair `(s, m)` reads the integer
`m` when `s = 0` and `−m` when `s = 1`; `intShadowed s m` says that this integer is a point of E
(every row of its power of four avoids the digit 2). -/
def intShadowed (s m : Nat) : Prop :=
  (s = 0 ∧ ∀ p : Nat, d p (4 ^ m) ≠ 2) ∨ (s = 1 ∧ NegShadowed m)

/-- The mirror value: the canonical representative of `4 ^ (−n)` in the `(W + 1)`-row window. -/
def mirrorVal (n W : Nat) : Nat := 4 ^ negExp n W % 3 ^ (W + 1)

/-- THE SECOND SOURCE of the rider: `λ_L = (4 ^ (3 ^ L) − 1) / 3 ^ (L + 1)`, the stabilised unit
`e L` of spine.lean (`lambdaL L = e L` by definition). -/
def lambdaL (L : Nat) : Nat := (4 ^ (3 ^ L) - 1) / 3 ^ (L + 1)

/-- A multiple of the modulus is 0 modulo the modulus (`a · n ≡ 0` modulo `n`). -/
theorem mul_mod_right_self (a n : Nat) : a * n % n = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left n a)

/-- REFLECTION OF AN OFFSET IN A WINDOW (variable modulus): if `x < n`, `y < n` and `x + y ≡ a`
modulo `n`, then `x ≡ a + n − y` modulo `n`.  The case `x + y < n` gives `x + y = a`, the case
`n ≤ x + y < n + n` gives `x + y − n = a`. -/
theorem offset_reflect (x y a n : Nat) (hx : x < n) (hy : y < n) (h : (x + y) % n = a) :
    x = (a + n - y) % n := by
  have hn : 0 < n := by omega
  have ha : a < n := by rw [← h]; exact Nat.mod_lt _ hn
  rcases Nat.lt_or_ge (x + y) n with hlt1 | hge1
  · have h' : (x + y) % n = x + y := Nat.mod_eq_of_lt hlt1
    rw [h'] at h
    have heq : a + n - y = x + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have hsub : (x + y - n) + n = x + y := by omega
    have h' : (x + y) % n = x + y - n := by
      calc (x + y) % n = ((x + y - n) + n) % n := congrArg (fun z => z % n) hsub.symm
        _ = (x + y - n) % n := Nat.add_mod_right _ _
        _ = x + y - n := Nat.mod_eq_of_lt (by omega)
    rw [h'] at h
    have heq : a + n - y = x := by omega
    rw [heq, Nat.mod_eq_of_lt hx]

/-! ### Section 1 — the exponent bridge -/

/-- `negExp m p` is R10B's target residue of the added rider: the residue of `−m` modulo `3 ^ p`. -/
theorem negExp_eq_target (m p : Nat) : negExp m p = R10B.target 1 m p := by
  unfold negExp
  rw [R10B.target_one]
  by_cases h : m % 3 ^ p = 0
  · rw [if_pos h, h, Nat.sub_zero, Nat.mod_self]
  · rw [if_neg h, Nat.mod_eq_of_lt
      (show 3 ^ p - m % 3 ^ p < 3 ^ p by have hlt := Nat.mod_lt m (three_pow_pos p); omega)]

/-- The exponent bridge is a residue: `negExp m p < 3 ^ p`. -/
theorem negExp_lt (m p : Nat) : negExp m p < 3 ^ p := by
  rw [negExp_eq_target]; exact R10B.target_lt 1 m p

/-- The exponent bridge represents `−m`: `negExp m p + m ≡ 0` modulo `3 ^ p`. -/
theorem negExp_add_mod (m p : Nat) : (negExp m p + m) % 3 ^ p = 0 := by
  rw [negExp_eq_target]; exact R10B.target_add m p

/-- Any number that cancels `m` modulo `3 ^ p` carries the exponent of `m` as its residue. -/
theorem negExp_of_add {X m p : Nat} (h : (X + m) % 3 ^ p = 0) : X % 3 ^ p = negExp m p := by
  rw [negExp_eq_target]; exact R10B.target_of_add h

/-- THE LEVELS ARE NESTED: the exponent at scale `p` reduces modulo `3 ^ q` (q ≤ p) to the exponent
at scale `q`. -/
theorem negExp_mod_of_le (m : Nat) : ∀ (q p : Nat), q ≤ p → negExp m p % 3 ^ q = negExp m q := by
  intro q p hq
  have h1 : (negExp m p + m) % 3 ^ q = 0 := by
    have h := Nat.mod_mod_of_dvd (negExp m p + m) (Nat.pow_dvd_pow 3 hq)
    rw [negExp_add_mod] at h
    exact h.symm
  exact negExp_of_add h1

/-- Any number below `3 ^ p` that cancels `m` modulo `3 ^ p` IS the exponent of `m` at scale `p`. -/
theorem negExp_unique {Y m p : Nat} (h : (Y + m) % 3 ^ p = 0) (hY : Y < 3 ^ p) : Y = negExp m p := by
  rw [← Nat.mod_eq_of_lt hY, negExp_of_add h]

/-- The residue of `−n` modulo `3 ^ L` is the exponent of `n` at scale `L`. -/
theorem negExp_mod (n L : Nat) : (3 ^ L - n % 3 ^ L) % 3 ^ L = negExp n L := by
  rw [negExp_eq_target, R10B.target_one]

/-- THE MIRROR EXPONENT AT SCALE p ≤ L: for `m < 3 ^ L` the mirror `3 ^ L − m` reads `m % 3 ^ p`. -/
theorem negExp_mirror (m L p : Nat) (hml : m < 3 ^ L) (hp : p ≤ L) :
    negExp (3 ^ L - m) p = m % 3 ^ p := by
  refine (negExp_of_add (X := m) (m := 3 ^ L - m) ?_).symm
  have hd : 3 ^ p ∣ 3 ^ L := Nat.pow_dvd_pow 3 hp
  have h : (m + (3 ^ L - m)) % 3 ^ p = 3 ^ L % 3 ^ p := by congr 1; omega
  rw [h, Nat.mod_eq_zero_of_dvd hd]

/-- For `n ≤ 3 ^ L` the exponent of `n` at scale `L` is `(3 ^ L − n) % 3 ^ L`. -/
theorem negExp_mirror_mod (n L : Nat) (hn : n ≤ 3 ^ L) : negExp n L = (3 ^ L - n) % 3 ^ L := by
  refine (negExp_of_add (X := 3 ^ L - n) ?_).symm
  have h : 3 ^ L - n + n = 3 ^ L := by omega
  rw [h, Nat.mod_self]

/-- THE MIRROR EXPONENT AT SCALE L + 1: for `0 < m < 3 ^ L` it is `2 · 3 ^ L + m`, the representative
of the integer `m − 3 ^ L`. -/
theorem negExp_mirror_succ (m L : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    negExp (3 ^ L - m) (L + 1) = 2 * 3 ^ L + m := by
  symm
  apply negExp_unique
  · have h : 2 * 3 ^ L + m + (3 ^ L - m) = 3 * 3 ^ L := by omega
    rw [h, ← Nat.pow_succ, Nat.mod_self]
  · rw [Nat.pow_succ]
    omega

/-- THE MIRROR EXPONENT AT SCALE 2 L + 1: for `0 < m < 3 ^ L` it is `3 ^ L · (3 ^ (L + 1) − 1) + m`,
the representative of `m − 3 ^ L` in the window of `2 L + 2` rows. -/
theorem negExp_mirror_two (m L : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    negExp (3 ^ L - m) (2 * L + 1) = 3 ^ L * (3 ^ (L + 1) - 1) + m := by
  have h2 : m + (3 ^ L - m) = 3 ^ L := by omega
  have h3 : 3 ^ (L + 1) - 1 + 1 = 3 ^ (L + 1) := by have := three_pow_pos (L + 1); omega
  have hp : 3 ^ (2 * L + 1) = 3 ^ L * 3 ^ (L + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hstep : 3 ^ L * (3 ^ (L + 1) - 1) + 3 ^ L = 3 ^ L * 3 ^ (L + 1) := by
    have h1 : 3 ^ L * 3 ^ (L + 1) = 3 ^ L * (3 ^ (L + 1) - 1 + 1) := by rw [h3]
    rw [h1, Nat.mul_add, Nat.mul_one]
  have h1 : 3 ^ L * (3 ^ (L + 1) - 1) + m + (3 ^ L - m) = 3 ^ L * 3 ^ (L + 1) := by
    calc 3 ^ L * (3 ^ (L + 1) - 1) + m + (3 ^ L - m) = 3 ^ L * (3 ^ (L + 1) - 1) + 3 ^ L := by omega
      _ = 3 ^ L * 3 ^ (L + 1) := hstep
  symm
  apply negExp_unique
  · rw [h1, hp, Nat.mod_self]
  · rw [hp]
    calc 3 ^ L * (3 ^ (L + 1) - 1) + m < 3 ^ L * (3 ^ (L + 1) - 1) + 3 ^ L := by omega
      _ = 3 ^ L * 3 ^ (L + 1) := hstep

/-! ### Section 2 — the inverse receipt and the coherence of the negative-lane digits -/

/-- THE INVERSE RECEIPT without hypothesis: `4 ^ negExp m p · 4 ^ m ≡ 1` modulo `3 ^ (p + 1)` for
every `m` and `p` (the exponent `negExp m p + m` is a multiple of `3 ^ p`, and `4 ^ (3 ^ p * k) ≡ 1`
modulo `3 ^ (p + 1)`). -/
theorem negExp_inverse_receipt' (m p : Nat) : (4 ^ negExp m p * 4 ^ m) % 3 ^ (p + 1) = 1 := by
  have h0 : negExp m p + m = 3 ^ p * ((negExp m p + m) / 3 ^ p) := by
    have hd := Nat.div_add_mod (negExp m p + m) (3 ^ p)
    rw [negExp_add_mod] at hd
    omega
  calc (4 ^ negExp m p * 4 ^ m) % 3 ^ (p + 1) = 4 ^ (negExp m p + m) % 3 ^ (p + 1) := by
        rw [← Nat.pow_add]
    _ = 4 ^ (0 + 3 ^ p * ((negExp m p + m) / 3 ^ p)) % 3 ^ (p + 1) := by rw [h0, Nat.zero_add]
    _ = 4 ^ 0 % 3 ^ (p + 1) := R5B.four_pow_mod_period_mul 0 p _
    _ = 1 := by rw [Nat.pow_zero, R5B.one_mod_three_pow]

/-- **THE INVERSE RECEIPT** (the monolith's `negExp_inverse_receipt`): for `m` not divisible by
`3 ^ p`, `4 ^ negExp m p · 4 ^ m ≡ 1` modulo `3 ^ (p + 1)`.  The hypothesis is the monolith's; the
receipt holds without it (`negExp_inverse_receipt'`). -/
theorem negExp_inverse_receipt (m p : Nat) (hm : 0 < m % 3 ^ p) :
    (4 ^ negExp m p * 4 ^ m) % 3 ^ (p + 1) = 1 :=
  negExp_inverse_receipt' m p

/-- COHERENCE: for `q ≤ p` row `q` of the power `4 ^ negExp m p` is the negative-lane digit
`digit3Inv m q` (row `q` of a power of four has the exponent period `3 ^ q`, and the exponents at
the scales `p` and `q` agree modulo `3 ^ q`). -/
theorem digit3Inv_stable (m : Nat) : ∀ (q p : Nat), q ≤ p → d q (4 ^ negExp m p) = digit3Inv m q := by
  intro q p hq
  unfold digit3Inv
  apply digit_eq_of_mod (k := q + 1) (p := q) (Nat.le_refl _)
  exact (R5B.four_pow_congr_iff q (negExp m p) (negExp m q)).mpr
    ((negExp_mod_of_le m q p hq).trans (Nat.mod_eq_of_lt (negExp_lt m q)).symm)

/-- `negExp 0 p = 0`: the exponent of `−0` is `0`. -/
theorem negExp_zero (p : Nat) : negExp 0 p = 0 := by
  unfold negExp
  simp

/-- The integer `0` is a point of E through the negative lane: `NegShadowed 0`. -/
theorem negShadowed_zero : NegShadowed 0 := by
  intro p h2
  unfold digit3Inv at h2
  rw [negExp_zero] at h2
  exact R4D.shadow_zero p h2

/-! ### Section 3 — the gate kills of the two lanes -/

/-- ROW a + 1 OF `4 ^ (3 ^ a · t)` IS `t % 3` (the exact spine at exponent zero: row `a + 1` is
digit 0 of `t · e a`, and `e a ≡ 1` modulo 3). -/
theorem gate_digit_pos (a t : Nat) : d (a + 1) (4 ^ (3 ^ a * t)) = t % 3 := by
  have hlt : 4 ^ 0 < 3 ^ (a + 1) := by
    rw [Nat.pow_zero]; exact R5B.three_pow_succ_gt_one a
  have h := theorem_I' 0 t a 0 hlt (Nat.zero_le a)
  rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.add_zero] at h
  rw [h]
  unfold d
  rw [Nat.pow_zero, Nat.div_one, Nat.mul_mod, e_mod_three]
  have ht : t % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

/-- **GATE KILL, POSITIVE LANE**: `m = 3 ^ a · t` with `t ≡ 2` modulo 3 dies at row `a + 1`. -/
theorem gate_kill_pos (a t : Nat) (ht : t % 3 = 2) : d (a + 1) (4 ^ (3 ^ a * t)) = 2 := by
  rw [gate_digit_pos, ht]

/-- The exponent of `−(3 ^ a · t)` at scale `a + 1`: `3 ^ a · (3 − t % 3)` when `3 ∤ t`. -/
theorem negExp_pow_mul (a t : Nat) (ht : t % 3 ≠ 0) :
    negExp (3 ^ a * t) (a + 1) = 3 ^ a * (3 - t % 3) := by
  symm
  apply negExp_unique
  · have hdm : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
    have hte : 3 ^ a * t = 3 ^ a * (3 * (t / 3) + t % 3) := by
      rw [Nat.mul_add]; exact congrArg (fun z => 3 ^ a * z) hdm.symm
    have hr : t % 3 < 3 := Nat.mod_lt _ (by decide)
    have hr0 : 0 < t % 3 := by omega
    have hfac : 3 - t % 3 + (3 * (t / 3) + t % 3) = 3 * (t / 3 + 1) := by omega
    have hcalc : 3 ^ a * (3 - t % 3) + 3 ^ a * t = (t / 3 + 1) * 3 ^ (a + 1) := by
      calc 3 ^ a * (3 - t % 3) + 3 ^ a * t
          = 3 ^ a * (3 - t % 3) + 3 ^ a * (3 * (t / 3) + t % 3) := by rw [← hte]
        _ = 3 ^ a * (3 - t % 3 + (3 * (t / 3) + t % 3)) := by nring
        _ = 3 ^ a * (3 * (t / 3 + 1)) := by rw [hfac]
        _ = (t / 3 + 1) * 3 ^ (a + 1) := by rw [Nat.pow_succ]; nring
    rw [hcalc, mul_mod_right_self]
  · rw [Nat.pow_succ]
    have hr : t % 3 < 3 := Nat.mod_lt _ (by decide)
    have hr0 : 0 < t % 3 := by omega
    exact Nat.mul_lt_mul_of_pos_left (by omega) (three_pow_pos a)

/-- ROW a + 1 OF `4 ^ (−(3 ^ a · t))` IS `−t` modulo 3 (for `3 ∤ t`): the mirror exponent at scale
`a + 1` is `3 ^ a · (3 − t % 3)`. -/
theorem gate_digit_neg (a t : Nat) (ht : t % 3 ≠ 0) :
    digit3Inv (3 ^ a * t) (a + 1) = (3 - t % 3) % 3 := by
  unfold digit3Inv
  rw [negExp_pow_mul a t ht, gate_digit_pos]

/-- **GATE KILL, NEGATIVE LANE**: `m = 3 ^ a · t` with `t ≡ 1` modulo 3 dies on the negative lane at
row `a + 1` (the mirror exponent at window `a + 1` is `2 · 3 ^ a`). -/
theorem gate_kill_neg (a t : Nat) (ht : t % 3 = 1) : digit3Inv (3 ^ a * t) (a + 1) = 2 := by
  rw [gate_digit_neg a t (by rw [ht]; decide), ht]

/-- **THE GATE KILLS EXACTLY ONE OF EACH PAIR ±m** (the monolith's `lane_gates_antisymmetric`): for
`m ≠ 0` a positive survivor `m` is `3 ^ a · t` with `t ≡ 1` modulo 3, and a negative survivor is
`3 ^ a · t` with `t ≡ 2` modulo 3; the other class dies at row `a + 1` of the respective lane. -/
theorem lane_gates_antisymmetric (m : Nat) (hm : m ≠ 0) :
    ((∀ p : Nat, d p (4 ^ m) ≠ 2) → ∃ a t : Nat, m = 3 ^ a * t ∧ t % 3 = 1) ∧
      (NegShadowed m → ∃ a t : Nat, m = 3 ^ a * t ∧ t % 3 = 2) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  obtain ⟨hspec, h3m⟩ := v3_spec m hm1
  have hmod3 : (m / 3 ^ v3 m) % 3 = 1 ∨ (m / 3 ^ v3 m) % 3 = 2 := by
    have h := R10B.mod_three_cases (m / 3 ^ v3 m)
    omega
  constructor
  · intro hq
    rcases hmod3 with h1 | h2
    · exact ⟨v3 m, m / 3 ^ v3 m, hspec, h1⟩
    · exfalso
      have hk := gate_kill_pos (v3 m) (m / 3 ^ v3 m) h2
      rw [← hspec] at hk
      exact hq (v3 m + 1) hk
  · intro hn
    rcases hmod3 with h1 | h2
    · exfalso
      have hk := gate_kill_neg (v3 m) (m / 3 ^ v3 m) h1
      rw [← hspec] at hk
      exact hn (v3 m + 1) hk
    · exact ⟨v3 m, m / 3 ^ v3 m, hspec, h2⟩

/-- **THE GATE LAW** (the monolith's `gate_law`, sign parameter): a nonzero integer point of E has
lowest nonzero ternary digit ONE.  The integer read by `(s, m)` with `m ≠ 0` is `3 ^ a · t` with
`t ≡ 1` modulo 3 when it is positive (`s = 0`) and `t ≡ 2` modulo 3 when it is negative (`s = 1`):
in both cases the integer is `3 ^ a · t'` with `t' ≡ 1` modulo 3 (`t' = t`, resp. `t' = −t`). -/
theorem gate_law (s m : Nat) (hm : m ≠ 0) (hE : intShadowed s m) :
    ∃ (a t : Nat), m = 3 ^ a * t ∧ ((s = 0 ∧ t % 3 = 1) ∨ (s = 1 ∧ t % 3 = 2)) := by
  obtain ⟨hpos, hneg⟩ := lane_gates_antisymmetric m hm
  rcases hE with ⟨hs0, hq⟩ | ⟨hs1, hn⟩
  · obtain ⟨a, t, hmt, ht⟩ := hpos hq
    exact ⟨a, t, hmt, Or.inl ⟨hs0, ht⟩⟩
  · obtain ⟨a, t, hmt, ht⟩ := hneg hn
    exact ⟨a, t, hmt, Or.inr ⟨hs1, ht⟩⟩

/-! ### Section 4 — anti-symmetry: E ∩ E⁻¹ = {1} -/

/-- **THE KILL-ROW LAW** (the monolith's `clean_unit_kill_row`): if `u = 1 + 3 ^ j · y` with
`y ≡ 1` modulo 3, `j < K`, and `u · w ≡ 1` modulo `3 ^ K`, then row `j` of `w` is the digit 2 (the
inverse of a clean unit dies at the row `j = v₃(u − 1)`).  For `j = 0` the unit is `≡ 2` modulo 3
and so is its inverse; for `j ≥ 1` write `w = 1 + 3 ^ j · c` and compare `u · w ≡ 1` modulo
`3 ^ (j + 1)`: `c + y ≡ 0` modulo 3. -/
theorem clean_unit_kill_row (K u w j y : Nat)
    (hjy : u = 1 + 3 ^ j * y) (hy : y % 3 = 1) (hjK : j < K)
    (hinv : u * w % 3 ^ K = 1) : d j w = 2 := by
  cases j with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at hjy
    have hu3 : u % 3 = 2 := by
      rw [hjy, Nat.add_mod, hy]
    have h3 : u * w % 3 = 1 := by
      have h := Nat.mod_mod_of_dvd (u * w) (Nat.pow_dvd_pow 3 (show 1 ≤ K by omega))
      rw [hinv, Nat.pow_one] at h
      exact h.symm.trans (Nat.mod_eq_of_lt (by decide : (1 : Nat) < 3))
    rw [Nat.mul_mod, hu3] at h3
    unfold d
    simp only [Nat.pow_zero, Nat.div_one]
    have hw : w % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  | succ j' =>
    have hK2 : j' + 2 ≤ K := by omega
    have hmod : u * w % 3 ^ (j' + 2) = 1 := by
      have h := Nat.mod_mod_of_dvd (u * w) (Nat.pow_dvd_pow 3 hK2)
      rw [hinv] at h
      exact h.symm.trans (R5B.one_mod_three_pow (j' + 1))
    obtain ⟨Q, hQ⟩ : ∃ Q, u * w = 3 ^ (j' + 2) * Q + 1 := by
      have hd := Nat.div_add_mod (u * w) (3 ^ (j' + 2))
      rw [hmod] at hd
      exact ⟨(u * w) / 3 ^ (j' + 2), by omega⟩
    have huw : u * w = w + 3 ^ (j' + 1) * (y * w) := by rw [hjy]; nring
    have hw1 : w % 3 ^ (j' + 1) = 1 := by
      calc w % 3 ^ (j' + 1) = (u * w) % 3 ^ (j' + 1) := by rw [huw, Nat.add_mul_mod_self_left]
        _ = 1 % 3 ^ (j' + 1) := by
          have h := Nat.mod_mod_of_dvd (u * w) (Nat.pow_dvd_pow 3 (show j' + 1 ≤ j' + 2 by omega))
          rw [hmod] at h
          exact h.symm
        _ = 1 := R5B.one_mod_three_pow j'
    obtain ⟨c, hw⟩ : ∃ c, w = 1 + 3 ^ (j' + 1) * c := by
      have hd := Nat.div_add_mod w (3 ^ (j' + 1))
      rw [hw1] at hd
      exact ⟨w / 3 ^ (j' + 1), by omega⟩
    have hexp : u * w = 1 + 3 ^ (j' + 1) * (y + c + 3 ^ (j' + 1) * (y * c)) := by
      rw [hjy, hw]; nring
    rw [hexp] at hQ
    have hps : 3 ^ (j' + 2) = 3 ^ (j' + 1) * 3 := by rw [Nat.pow_succ]
    rw [hps] at hQ
    have hc3 : Q * 3 = y + c + 3 ^ (j' + 1) * (y * c) := by
      apply Nat.eq_of_mul_eq_mul_left (three_pow_pos (j' + 1))
      rw [show 3 ^ (j' + 1) * (Q * 3) = 3 ^ (j' + 1) * 3 * Q from by nring]
      omega
    have hmod3 : (y + c) % 3 = 0 := by
      have h := congrArg (fun z => z % 3) hc3
      rw [mul_mod_right_self, Nat.add_mod, Nat.mul_mod, pow3_succ_mod j', Nat.zero_mul,
        Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at h
      omega
    have hclt : c % 3 < 3 := Nat.mod_lt _ (by decide)
    have hylt : y % 3 < 3 := Nat.mod_lt _ (by decide)
    unfold d
    rw [hw, Nat.add_mul_div_left _ _ (three_pow_pos (j' + 1)),
      Nat.div_eq_of_lt (R5B.three_pow_succ_gt_one j'), Nat.zero_add]
    omega

/-- **E ∩ E⁻¹ = {1}** (the monolith's `inverse_receipt_triviality`): a unit `u < 3 ^ K` whose rows
below `K` avoid the digit 2 and whose window-inverse `w` (`u · w ≡ 1` modulo `3 ^ K`) also avoids the
digit 2 below `K` is `1`. -/
theorem inverse_receipt_triviality (K u w : Nat)
    (hu : u < 3 ^ K) (hunit : u % 3 = 1)
    (hclean : ∀ p : Nat, p < K → d p u ≠ 2)
    (hinv : u * w % 3 ^ K = 1)
    (hclean' : ∀ p : Nat, p < K → d p w ≠ 2) : u = 1 := by
  refine Classical.byContradiction fun hne => ?_
  have hu1 : 1 ≤ u := by
    have hd := Nat.div_add_mod u 3
    rw [hunit] at hd
    omega
  have hK : 1 ≤ K := by
    cases K with
    | zero => rw [Nat.pow_zero] at hu; omega
    | succ K' => omega
  have hsub1 : 1 ≤ u - 1 := by omega
  have hdvd : 3 ^ 1 ∣ u - 1 := by
    refine ⟨u / 3, ?_⟩
    have hd := Nat.div_add_mod u 3
    rw [hunit] at hd
    omega
  obtain ⟨hspec, h3m⟩ := v3_spec (u - 1) hsub1
  obtain ⟨j, y, hjy, hy0⟩ : ∃ j y, u - 1 = 3 ^ j * y ∧ y % 3 ≠ 0 :=
    ⟨v3 (u - 1), (u - 1) / 3 ^ v3 (u - 1), hspec, h3m⟩
  have hj1 : 1 ≤ j := by
    have hd2 : 3 ^ 1 ∣ y * 3 ^ j := by rw [Nat.mul_comm, ← hjy]; exact hdvd
    have h3 := R10B.unit_dvd 1 y (3 ^ j) hy0 hd2
    cases j with
    | zero =>
        rw [Nat.pow_zero, Nat.pow_one] at h3
        have := Nat.le_of_dvd (show 0 < 1 by decide) h3
        omega
    | succ j' => omega
  have hjK : j < K := by
    refine Classical.byContradiction fun h => ?_
    have hp : 3 ^ K ∣ 3 ^ j := Nat.pow_dvd_pow 3 (by omega)
    have hle := Nat.le_of_dvd (show 0 < u - 1 by omega) (Nat.dvd_trans hp ⟨_, hjy⟩)
    omega
  have huj : u = 1 + 3 ^ j * y := by omega
  have hlt3 : 1 < 3 ^ j := by
    obtain ⟨j'', rfl⟩ : ∃ j'', j = j'' + 1 := ⟨j - 1, by omega⟩
    exact R5B.three_pow_succ_gt_one j''
  have hdj : d j u = y % 3 := by
    unfold d
    rw [huj, Nat.add_mul_div_left _ _ (three_pow_pos j), Nat.div_eq_of_lt hlt3, Nat.zero_add]
  have hy1 : y % 3 = 1 := by
    have h := hclean j hjK
    rw [hdj] at h
    have hylt : y % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  exact hclean' j hjK (clean_unit_kill_row K u w j y huj hy1 hjK hinv)

/-- The monolith's route for `inverse_receipt_triviality_four_power`: if both halves of `m` are
clean, then `4 ^ m ≡ 1` modulo `3 ^ K` for every `K ≥ 1` (apply `inverse_receipt_triviality` to
`u = 4 ^ m % 3 ^ K` and its inverse `w = 4 ^ negExp m (K − 1)`). -/
theorem clean_four_power_unit (m : Nat) (hpos : ∀ p : Nat, d p (4 ^ m) ≠ 2) (hneg : NegShadowed m)
    (K : Nat) (hK : 1 ≤ K) : 4 ^ m % 3 ^ K = 1 := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hu : 4 ^ m % 3 ^ (K' + 1) < 3 ^ (K' + 1) := Nat.mod_lt _ (three_pow_pos _)
  have hunit : (4 ^ m % 3 ^ (K' + 1)) % 3 = 1 := by
    have h := Nat.mod_mod_of_dvd (4 ^ m) (Nat.pow_dvd_pow 3 (show 1 ≤ K' + 1 by omega))
    rw [Nat.pow_one] at h
    rw [pow4_mod_three] at h
    exact h
  have hinv : (4 ^ m % 3 ^ (K' + 1)) * 4 ^ negExp m K' % 3 ^ (K' + 1) = 1 := by
    have h := negExp_inverse_receipt' m K'
    calc (4 ^ m % 3 ^ (K' + 1)) * 4 ^ negExp m K' % 3 ^ (K' + 1)
        = (4 ^ negExp m K' * 4 ^ m) % 3 ^ (K' + 1) := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; nring
      _ = 1 := h
  have hclean : ∀ p : Nat, p < K' + 1 → d p (4 ^ m % 3 ^ (K' + 1)) ≠ 2 := by
    intro p hp
    rw [digit_eq_of_mod (p := p) (k := K' + 1) (by omega) (Nat.mod_mod _ _)]
    exact hpos p
  have hclean' : ∀ p : Nat, p < K' + 1 → d p (4 ^ negExp m K') ≠ 2 := by
    intro p hp
    rw [digit3Inv_stable m p K' (by omega)]
    exact hneg p
  exact inverse_receipt_triviality (K' + 1) (4 ^ m % 3 ^ (K' + 1)) (4 ^ negExp m K') hu hunit hclean hinv hclean'

/-- **NO EXPONENT HAS BOTH HALVES CLEAN** (the monolith's `inverse_receipt_triviality_four_power`): if
`4 ^ m` is clean and `−m` is a point of E, then `m = 0` (through `clean_four_power_unit` and the
lifting-the-exponent law: `3 ^ (v₃ m + 2)` does not divide `4 ^ m − 1`). -/
theorem inverse_receipt_triviality_four_power (m : Nat)
    (hpos : ∀ p : Nat, d p (4 ^ m) ≠ 2) (hneg : NegShadowed m) : m = 0 := by
  by_cases hm : m = 0
  · exact hm
  · exfalso
    have h1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have h := clean_four_power_unit m hpos hneg (v3 m + 2) (by omega)
    have hdvd : 3 ^ (v3 m + 2) ∣ 4 ^ m - 1 := by
      have hd := Nat.div_add_mod (4 ^ m) (3 ^ (v3 m + 2))
      rw [h] at hd
      refine ⟨4 ^ m / 3 ^ (v3 m + 2), ?_⟩
      have hp : 1 ≤ 4 ^ m := Nat.one_le_pow _ 4 (by decide)
      omega
    exact (lte_pow4 m h1).2 hdvd

/-- The same through the gate kills: a shadow `m ≠ 0` is not a negative-lane survivor
(`Shadow m ∧ NegShadowed m → m = 0`). -/
theorem shadow_not_negShadowed (m : Nat) (hm : m ≠ 0) (h : R4D.Shadow m) : ¬ NegShadowed m := by
  intro hn
  obtain ⟨_, hneg⟩ := lane_gates_antisymmetric m hm
  obtain ⟨a, t, hmt, ht⟩ := hneg hn
  have hk := gate_kill_pos a t ht
  rw [← hmt] at hk
  exact h (a + 1) hk

/-! ### Section 5 — the mirror: shared prefix, shared death, the offset-1 law, the trichotomy -/

/-- **THE SHARED PREFIX** (the monolith's `shadow_mirror_prefix`): for `m < 3 ^ L` the rows
`0 .. L` of the mirror `4 ^ (−(3 ^ L − m))` are the rows `0 .. L` of `4 ^ m` (the mirror exponent at
scale `p ≤ L` is `m % 3 ^ p`). -/
theorem shadow_mirror_prefix (m L : Nat) (hml : m < 3 ^ L) :
    ∀ p : Nat, p ≤ L → digit3Inv (3 ^ L - m) p = d p (4 ^ m) := by
  intro p hp
  unfold digit3Inv
  rw [negExp_mirror m L p hml hp, R4A.digits_below_mod' p m p (Nat.le_refl p)]

/-- **THE SHARED-DEATH LAW** (the monolith's `shared_death_law`): if `4 ^ m` fires for the first time
at its own row `r ≤ L`, the mirror `3 ^ L − m` fires at the same row `r` and not below it. -/
theorem shared_death_law (L m r : Nat) (hm : 0 < m) (hml : m < 3 ^ L) (hr : r ≤ L)
    (hfire : d r (4 ^ m) = 2)
    (hfirst : ∀ q : Nat, q < r → d q (4 ^ m) ≠ 2) :
    digit3Inv (3 ^ L - m) r = 2 ∧
      ∀ q : Nat, q < r → digit3Inv (3 ^ L - m) q ≠ 2 :=
  ⟨by rw [shadow_mirror_prefix m L hml r hr]; exact hfire,
   fun q hq => by rw [shadow_mirror_prefix m L hml q (by omega)]; exact hfirst q hq⟩

/-- Pure algebra of the offset-1 law: `f · (1 + u e)² + u = f + u · (2 f e + 1) + v · (w f e²)`
when `u · u · e² = v · (w · e²)`. -/
theorem offset_algebra (f u v w e : Nat) (h2 : u * (u * (e * e)) = v * (w * (e * e))) :
    f * (1 + u * e) * (1 + u * e) + u = f + u * (f * e + f * e + 1) + v * (w * f * e * e) := by
  have hexp : f * (1 + u * e) * (1 + u * e) = f + u * (f * e + f * e) + u * (u * (e * e)) * f := by
    nring
  rw [hexp, h2]
  nring

/-- **THE OFFSET-1 LAW** (the monolith's `offset_one_law`, as a congruence of ℕ): for `0 < m < 3 ^ L`
the mirror exponent at scale `L + 1` is `2 · 3 ^ L + m` and
`4 ^ (m − 3 ^ L) ≡ 4 ^ m − 3 ^ (L + 1)` modulo `3 ^ (L + 2)`, i.e.
`(4 ^ negExp (3 ^ L − m) (L + 1) + 3 ^ (L + 1)) % 3 ^ (L + 2) = 4 ^ m % 3 ^ (L + 2)`. -/
theorem offset_one_law (m L : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    (4 ^ negExp (3 ^ L - m) (L + 1) + 3 ^ (L + 1)) % 3 ^ (L + 2) = 4 ^ m % 3 ^ (L + 2) := by
  rw [negExp_mirror_succ m L hm hml]
  have hA : 4 ^ (3 ^ L) = 1 + 3 ^ (L + 1) * e L := pow4_3s_eq L
  have h2 : 4 ^ (2 * 3 ^ L + m) = 4 ^ m * (4 ^ 3 ^ L) * (4 ^ 3 ^ L) := by
    have he : 2 * 3 ^ L + m = 3 ^ L + (3 ^ L + m) := by nring
    rw [he, Nat.pow_add, Nat.pow_add]; nring
  have hu2 : 3 ^ (L + 1) * (3 ^ (L + 1) * (e L * e L)) = 3 ^ (L + 2) * (3 ^ L * (e L * e L)) := by
    rw [pow3_sq_pointwise L (e L * e L)]
    rw [show 3 ^ (L + 2) * (3 ^ L * (e L * e L)) = (3 ^ (L + 2) * 3 ^ L) * (e L * e L) from by
      nring]
    rw [← Nat.pow_add, show L + 2 + L = 2 * L + 2 from by omega]
  have hexp := offset_algebra (4 ^ m) (3 ^ (L + 1)) (3 ^ (L + 2)) (3 ^ L) (e L) hu2
  obtain ⟨c, hc⟩ : ∃ c, 4 ^ m * e L + 4 ^ m * e L + 1 = 3 * c := by
    obtain ⟨x, hx⟩ : ∃ x, 4 ^ m = 3 * x + 1 := ⟨4 ^ m / 3, by have := pow4_mod_three m; omega⟩
    obtain ⟨y, hy⟩ : ∃ y, e L = 3 * y + 1 := ⟨e L / 3, by have := e_mod_three L; omega⟩
    exact ⟨2 * 4 ^ m * y + 2 * x + 1, by rw [hx, hy]; nring⟩
  have hu3 : ∀ z, 3 ^ (L + 1) * (3 * z) = 3 ^ (L + 2) * z := by
    intro z
    calc 3 ^ (L + 1) * (3 * z) = (3 ^ (L + 1) * 3) * z := by nring
      _ = 3 ^ (L + 1 + 1) * z := by rw [← Nat.pow_succ]
      _ = 3 ^ (L + 2) * z := by rw [show L + 1 + 1 = L + 2 from by omega]
  have hsum : 4 ^ m + 3 ^ (L + 2) * c + 3 ^ (L + 2) * (3 ^ L * 4 ^ m * e L * e L)
      = 4 ^ m + (c + 3 ^ L * 4 ^ m * e L * e L) * 3 ^ (L + 2) := by nring
  rw [h2, hA, hexp, hc, hu3 c, hsum, Nat.add_mul_mod_self_right]

/-- **THE OFFSET-1 LAW, DIGIT FORM** (the monolith's `offset_one_reflection`): the row `L + 1` of the
mirror is the row `L + 1` of `4 ^ m` minus one (`d ↦ (d + 2) % 3`). -/
theorem offset_one_reflection (m L : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    digit3Inv (3 ^ L - m) (L + 1) = (d (L + 1) (4 ^ m) + 2) % 3 := by
  have hl := offset_one_law m L hm hml
  unfold digit3Inv
  have heq : d (L + 1) (4 ^ negExp (3 ^ L - m) (L + 1) + 3 ^ (L + 1)) = d (L + 1) (4 ^ m) :=
    digit_eq_of_mod (k := L + 2) (p := L + 1) (by omega) hl
  have heq' : d (L + 1) (4 ^ negExp (3 ^ L - m) (L + 1) + 3 ^ (L + 1) * 1) = d (L + 1) (4 ^ m) := by
    rw [Nat.mul_one]; exact heq
  rw [digit_add_shift] at heq'
  unfold d at heq' ⊢
  omega

/-- **THE QUOTA TRICHOTOMY** (the monolith's `mirror_quota_trichotomy`): for `0 < m < 3 ^ L` exactly
one of (i) `4 ^ m` fires at its own row `r ≤ L` and the mirror fires at the same row and not below,
(ii) `4 ^ m` is clean through `L`, its row `L + 1` is 0 and the mirror fires exactly at `L + 1`,
(iii) `4 ^ m` is clean through `L`, its row `L + 1` is nonzero and the mirror survives `L + 1`. -/
theorem mirror_quota_trichotomy (m L : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    (∃ r : Nat, r ≤ L ∧ d r (4 ^ m) = 2 ∧ (∀ q : Nat, q < r → d q (4 ^ m) ≠ 2)
        ∧ digit3Inv (3 ^ L - m) r = 2 ∧ (∀ q : Nat, q < r → digit3Inv (3 ^ L - m) q ≠ 2))
    ∨ ((∀ q : Nat, q ≤ L → d q (4 ^ m) ≠ 2) ∧
        ((d (L + 1) (4 ^ m) = 0 ∧ (∀ q : Nat, q ≤ L → digit3Inv (3 ^ L - m) q ≠ 2)
            ∧ digit3Inv (3 ^ L - m) (L + 1) = 2)
        ∨ (d (L + 1) (4 ^ m) ≠ 0 ∧ (∀ q : Nat, q ≤ L + 1 → digit3Inv (3 ^ L - m) q ≠ 2)))) := by
  by_cases hex : ∃ r : Nat, r ≤ L ∧ d r (4 ^ m) = 2
  · obtain ⟨r, hpr, hmin⟩ := R1A.nat_least_witness
      (p := fun r => r ≤ L ∧ d r (4 ^ m) = 2) hex
    obtain ⟨hr, hd⟩ := hpr
    have hfirst : ∀ q : Nat, q < r → d q (4 ^ m) ≠ 2 := by
      intro q hq h
      exact absurd (hmin q ⟨by omega, h⟩) (by omega)
    obtain ⟨hfire', hfirst'⟩ := shared_death_law L m r hm hml hr hd hfirst
    exact Or.inl ⟨r, hr, hd, hfirst, hfire', hfirst'⟩
  · have hclean : ∀ q : Nat, q ≤ L → d q (4 ^ m) ≠ 2 := by
      intro q hq h
      exact hex ⟨q, hq, h⟩
    refine Or.inr ⟨hclean, ?_⟩
    by_cases h0 : d (L + 1) (4 ^ m) = 0
    · refine Or.inl ⟨h0, ?_, ?_⟩
      · intro q hq
        rw [shadow_mirror_prefix m L hml q hq]
        exact hclean q hq
      · rw [offset_one_reflection m L hm hml, h0]
    · refine Or.inr ⟨h0, ?_⟩
      intro q hq
      by_cases hqL : q ≤ L
      · rw [shadow_mirror_prefix m L hml q hqL]
        exact hclean q hqL
      · have hqL1 : q = L + 1 := by omega
        subst hqL1
        rw [offset_one_reflection m L hm hml]
        have hd : d (L + 1) (4 ^ m) < 3 := Nat.mod_lt _ (by decide)
        omega

/-! ### Section 6 — the λ_L rider -/

/-- Pure algebra of the first-order rider: with `u = j + 1` and `u · s + r = A · e`, the second-order
binomial expansion of `A · (1 + u e) ^ j` satisfies
`A · (1 + j · u e + (u e)² q j + (u e)³ c) + u · r + u² · s = A + u² · (A e² q j + u · A e³ c + A e)`. -/
theorem rider_algebra (A u e j s r c : Nat) (hju : u = j + 1) (hsr : u * s + r = A * e) :
    A * (1 + j * (u * e) + (u * e) * (u * e) * q j + (u * e) * (u * e) * (u * e) * c) + u * r + u * u * s
      = A + u * u * (A * e * e * q j + u * (A * e * e * e * c) + A * e) := by
  have hI1 : A * (1 + j * (u * e) + (u * e) * (u * e) * q j + (u * e) * (u * e) * (u * e) * c)
      = A + u * (A * j * e) + u * u * (A * e * e * q j + u * (A * e * e * e * c)) := by nring
  have h1 : A * j * e + r + u * s = u * (A * e) := by
    rw [Nat.add_right_comm, Nat.add_assoc, hsr, hju]; nring
  have h2 : u * (A * j * e) + u * r + u * u * s = u * u * (A * e) := by
    calc u * (A * j * e) + u * r + u * u * s = u * (A * j * e + r + u * s) := by nring
      _ = u * (u * (A * e)) := by rw [h1]
      _ = u * u * (A * e) := by nring
  have h3 : u * u * (A * e * e * q j + u * (A * e * e * e * c))
        + (u * (A * j * e) + u * r + u * u * s)
      = u * u * (A * e * e * q j + u * (A * e * e * e * c) + A * e) := by
    rw [h2]; nring
  rw [hI1]
  omega

/-- THE RIDER CORE, ADDITIVE FORM: with `u = 3 ^ (L + 1)`, `r = (4 ^ m · λ_L) % u` and
`s = (4 ^ m · λ_L) / u`, `4 ^ (−(3 ^ L − m)) + u · r + u² · s = 4 ^ m + u² · E` for some `E`
(the mirror exponent at scale `2 L + 1` is `3 ^ L · (u − 1) + m`, and the binomial expansion of
`(1 + u λ_L) ^ (u − 1)` is read modulo `u²`). -/
theorem rider_core (L m : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    ∃ E : Nat, 4 ^ negExp (3 ^ L - m) (2 * L + 1)
        + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1))
        + 3 ^ (L + 1) * 3 ^ (L + 1) * ((4 ^ m * e L) / 3 ^ (L + 1))
      = 4 ^ m + 3 ^ (L + 1) * 3 ^ (L + 1) * E := by
  obtain ⟨c, hc⟩ := binom_quad (3 ^ (L + 1) * e L) (3 ^ (L + 1) - 1)
  have hpow : 4 ^ negExp (3 ^ L - m) (2 * L + 1)
      = 4 ^ m * (1 + (3 ^ (L + 1) - 1) * (3 ^ (L + 1) * e L)
          + (3 ^ (L + 1) * e L) * (3 ^ (L + 1) * e L) * q (3 ^ (L + 1) - 1)
          + (3 ^ (L + 1) * e L) * (3 ^ (L + 1) * e L) * (3 ^ (L + 1) * e L) * c) := by
    rw [negExp_mirror_two m L hm hml, Nat.pow_add, Nat.pow_mul, pow4_3s_eq L, hc]; nring
  have hd := Nat.div_add_mod (4 ^ m * e L) (3 ^ (L + 1))
  have halg := rider_algebra (4 ^ m) (3 ^ (L + 1)) (e L) (3 ^ (L + 1) - 1)
    ((4 ^ m * e L) / 3 ^ (L + 1)) ((4 ^ m * e L) % 3 ^ (L + 1)) c
    (by have := three_pow_pos (L + 1); omega) hd
  rw [← hpow] at halg
  exact ⟨4 ^ m * e L * e L * q (3 ^ (L + 1) - 1) + 3 ^ (L + 1) * (4 ^ m * e L * e L * e L * c) + 4 ^ m * e L,
    halg⟩

/-- `b · (a % n) ≡ a · b` modulo `n`. -/
theorem mul_mod_comm' (a b n : Nat) : b * (a % n) % n = a * b % n := by
  rw [Nat.mul_mod b (a % n) n, Nat.mod_mod, Nat.mul_comm (b % n) (a % n), ← Nat.mul_mod]

/-- **THE λ_L RIDER** (the monolith's `lambda_L_rider`).  For `0 < m < 3 ^ L`, with `n = 3 ^ L − m`:
(1) `λ_L ≡ 1` modulo 3; (2) rows `0 .. L` of the mirror `4 ^ (−n)` are those of `4 ^ m`;
(3) rows `L + 1 .. 2 L + 1` of the mirror are those of `4 ^ m` minus `λ_L · (rows 0 .. L of 4 ^ m)`
— as a congruence of ℕ: `Mh + λ_L · Al ≡ Ah` modulo `3 ^ (L + 1)`; (4) the multiplicative form
`4 ^ (−n) · 4 ^ (3 ^ L) ≡ 4 ^ m` modulo `3 ^ (2 L + 2)`; (5) the geometric form
`4 ^ (−n) ≡ 4 ^ m · (1 − 3 ^ (L + 1) · λ_L)` modulo `3 ^ (2 L + 2)` (verbatim). -/
theorem lambda_L_rider (L m : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    lambdaL L % 3 = 1 ∧
    mirrorVal (3 ^ L - m) (2 * L + 1) % 3 ^ (L + 1) = 4 ^ m % 3 ^ (L + 1) ∧
    ((mirrorVal (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1) % 3 ^ (L + 1)
        + lambdaL L * (4 ^ m % 3 ^ (L + 1))) % 3 ^ (L + 1)
      = (4 ^ m / 3 ^ (L + 1) % 3 ^ (L + 1)) % 3 ^ (L + 1)) ∧
    mirrorVal (3 ^ L - m) (2 * L + 1) * 4 ^ (3 ^ L) % 3 ^ (2 * L + 2) = 4 ^ m % 3 ^ (2 * L + 2) ∧
    mirrorVal (3 ^ L - m) (2 * L + 1)
      = (4 ^ m % 3 ^ (2 * L + 2) + 3 ^ (2 * L + 2)
          - 3 ^ (L + 1) * ((4 ^ m * lambdaL L) % 3 ^ (L + 1))) % 3 ^ (2 * L + 2) := by
  have hu2 : 3 ^ (2 * L + 2) = 3 ^ (L + 1) * 3 ^ (L + 1) := (pow3_sq L).symm
  have hdvd : 3 ^ (L + 1) ∣ 3 ^ (2 * L + 2) := Nat.pow_dvd_pow 3 (by omega)
  have hpow : 3 ^ (2 * L + 1 + 1) = 3 ^ (2 * L + 2) := by
    rw [show 2 * L + 1 + 1 = 2 * L + 2 from by omega]
  obtain ⟨E, hE⟩ := rider_core L m hm hml
  have hMV : mirrorVal (3 ^ L - m) (2 * L + 1)
      = 4 ^ negExp (3 ^ L - m) (2 * L + 1) % 3 ^ (2 * L + 2) := by
    unfold mirrorVal; rw [hpow]
  have hMVlt : mirrorVal (3 ^ L - m) (2 * L + 1) < 3 ^ (2 * L + 2) := by
    rw [hMV]; exact Nat.mod_lt _ (three_pow_pos _)
  have hrlt : (4 ^ m * e L) % 3 ^ (L + 1) < 3 ^ (L + 1) := Nat.mod_lt _ (three_pow_pos _)
  -- the additive congruence of the rider core, read modulo u²
  have hcong : (4 ^ negExp (3 ^ L - m) (2 * L + 1) + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1)))
      % 3 ^ (2 * L + 2) = 4 ^ m % 3 ^ (2 * L + 2) := by
    rw [hu2]
    calc (4 ^ negExp (3 ^ L - m) (2 * L + 1) + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1)))
          % (3 ^ (L + 1) * 3 ^ (L + 1))
        = (4 ^ negExp (3 ^ L - m) (2 * L + 1) + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1))
            + ((4 ^ m * e L) / 3 ^ (L + 1)) * (3 ^ (L + 1) * 3 ^ (L + 1)))
          % (3 ^ (L + 1) * 3 ^ (L + 1)) := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = (4 ^ negExp (3 ^ L - m) (2 * L + 1) + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1))
            + 3 ^ (L + 1) * 3 ^ (L + 1) * ((4 ^ m * e L) / 3 ^ (L + 1)))
          % (3 ^ (L + 1) * 3 ^ (L + 1)) := by rw [show ((4 ^ m * e L) / 3 ^ (L + 1)) * (3 ^ (L + 1) * 3 ^ (L + 1)) = 3 ^ (L + 1) * 3 ^ (L + 1) * ((4 ^ m * e L) / 3 ^ (L + 1)) from by nring]
      _ = 4 ^ m % (3 ^ (L + 1) * 3 ^ (L + 1)) := by rw [show 3 ^ (L + 1) * 3 ^ (L + 1) * E = E * (3 ^ (L + 1) * 3 ^ (L + 1)) from by nring, Nat.add_mul_mod_self_right]
  -- (2): rows 0 .. L
  have hX : (4 ^ negExp (3 ^ L - m) (2 * L + 1) + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1)))
      % 3 ^ (L + 1) = 4 ^ negExp (3 ^ L - m) (2 * L + 1) % 3 ^ (L + 1) :=
    Nat.add_mul_mod_self_left _ _ _
  have h2 : mirrorVal (3 ^ L - m) (2 * L + 1) % 3 ^ (L + 1) = 4 ^ m % 3 ^ (L + 1) := by
    have h := Nat.mod_mod_of_dvd
      (4 ^ negExp (3 ^ L - m) (2 * L + 1) + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1))) hdvd
    rw [hcong, hX] at h
    rw [hMV, Nat.mod_mod_of_dvd (4 ^ negExp (3 ^ L - m) (2 * L + 1)) hdvd]
    exact h.symm.trans (Nat.mod_mod_of_dvd (4 ^ m) hdvd)
  -- (3): rows L + 1 .. 2 L + 1
  have hdiv : 4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1)
      = mirrorVal (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1)
        + 3 ^ (L + 1) * (4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (2 * L + 2)) := by
    have hd : 3 ^ (2 * L + 2) * (4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (2 * L + 2))
        + mirrorVal (3 ^ L - m) (2 * L + 1) = 4 ^ negExp (3 ^ L - m) (2 * L + 1) := by
      have h := Nat.div_add_mod (4 ^ negExp (3 ^ L - m) (2 * L + 1)) (3 ^ (2 * L + 2))
      rw [← hMV] at h
      exact h
    calc 4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1)
        = (3 ^ (2 * L + 2) * (4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (2 * L + 2))
            + mirrorVal (3 ^ L - m) (2 * L + 1)) / 3 ^ (L + 1) := by rw [hd]
      _ = (mirrorVal (3 ^ L - m) (2 * L + 1)
            + 3 ^ (L + 1) * (3 ^ (L + 1) * (4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (2 * L + 2))))
          / 3 ^ (L + 1) := by rw [hu2]; nring
      _ = mirrorVal (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1)
          + 3 ^ (L + 1) * (4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (2 * L + 2)) :=
        Nat.add_mul_div_left _ _ (three_pow_pos (L + 1))
  have hm1 : mirrorVal (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1) % 3 ^ (L + 1)
      = 4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1) % 3 ^ (L + 1) := by
    rw [hdiv, Nat.add_mul_mod_self_left]
  have hm2 : lambdaL L * (4 ^ m % 3 ^ (L + 1)) % 3 ^ (L + 1) = (4 ^ m * e L) % 3 ^ (L + 1) :=
    mul_mod_comm' (4 ^ m) (e L) (3 ^ (L + 1))
  have hl : (4 ^ negExp (3 ^ L - m) (2 * L + 1)
        + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1))
        + 3 ^ (L + 1) * 3 ^ (L + 1) * ((4 ^ m * e L) / 3 ^ (L + 1))) / 3 ^ (L + 1)
      = 4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1) + (4 ^ m * e L) % 3 ^ (L + 1)
        + 3 ^ (L + 1) * ((4 ^ m * e L) / 3 ^ (L + 1)) := by
    rw [show 3 ^ (L + 1) * 3 ^ (L + 1) * ((4 ^ m * e L) / 3 ^ (L + 1))
        = 3 ^ (L + 1) * (3 ^ (L + 1) * ((4 ^ m * e L) / 3 ^ (L + 1))) from by nring]
    rw [Nat.add_mul_div_left _ _ (three_pow_pos (L + 1)), Nat.add_mul_div_left _ _ (three_pow_pos (L + 1))]
  have hr' : (4 ^ m + 3 ^ (L + 1) * 3 ^ (L + 1) * E) / 3 ^ (L + 1)
      = 4 ^ m / 3 ^ (L + 1) + 3 ^ (L + 1) * E := by
    rw [show 3 ^ (L + 1) * 3 ^ (L + 1) * E = 3 ^ (L + 1) * (3 ^ (L + 1) * E) from by nring]
    exact Nat.add_mul_div_left _ _ (three_pow_pos (L + 1))
  have hkey : 4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1) + (4 ^ m * e L) % 3 ^ (L + 1)
        + 3 ^ (L + 1) * ((4 ^ m * e L) / 3 ^ (L + 1))
      = 4 ^ m / 3 ^ (L + 1) + 3 ^ (L + 1) * E := by
    rw [← hl, ← hr', hE]
  have hrest : 4 ^ negExp (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1) + 4 ^ m * e L
      = 4 ^ m / 3 ^ (L + 1) + 3 ^ (L + 1) * E := by
    have hdm := Nat.div_add_mod (4 ^ m * e L) (3 ^ (L + 1))
    omega
  have h3 : ((mirrorVal (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1) % 3 ^ (L + 1)
        + lambdaL L * (4 ^ m % 3 ^ (L + 1))) % 3 ^ (L + 1)
      = (4 ^ m / 3 ^ (L + 1) % 3 ^ (L + 1)) % 3 ^ (L + 1)) := by
    rw [hm1, Nat.add_mod, hm2, Nat.mod_mod, ← Nat.add_mod, hrest, Nat.add_mul_mod_self_left,
      Nat.mod_mod]
  -- (4): the multiplicative form
  have h4 : mirrorVal (3 ^ L - m) (2 * L + 1) * 4 ^ (3 ^ L) % 3 ^ (2 * L + 2) = 4 ^ m % 3 ^ (2 * L + 2) := by
    rw [hMV, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add, ← hpow]
    refine (R5B.four_pow_congr_iff (2 * L + 1) (negExp (3 ^ L - m) (2 * L + 1) + 3 ^ L) m).mpr ?_
    have hsum : negExp (3 ^ L - m) (2 * L + 1) + 3 ^ L
        = negExp (3 ^ L - m) (2 * L + 1) + (3 ^ L - m) + m := by
      have hpos := three_pow_pos L; omega
    rw [hsum, Nat.add_mod, negExp_add_mod, Nat.zero_add, Nat.mod_mod]
  -- (5): the geometric form
  have hcong' : (mirrorVal (3 ^ L - m) (2 * L + 1) + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1)))
      % 3 ^ (2 * L + 2) = 4 ^ m % 3 ^ (2 * L + 2) := by
    rw [hMV, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hcong]
  have h5 : mirrorVal (3 ^ L - m) (2 * L + 1)
      = (4 ^ m % 3 ^ (2 * L + 2) + 3 ^ (2 * L + 2)
          - 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1))) % 3 ^ (2 * L + 2) := by
    have hur : 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (L + 1)) < 3 ^ (2 * L + 2) := by
      rw [hu2]; exact Nat.mul_lt_mul_of_pos_left hrlt (three_pow_pos _)
    exact offset_reflect _ _ _ _ hMVlt hur hcong'
  exact ⟨e_mod_three L, h2, h3, h4, h5⟩

/-- Pure algebra: `(a − 1)(a − 2) + 3a = a² + 2` for `a ≥ 2`. -/
theorem q_square_step (a : Nat) (ha : 2 ≤ a) : (a - 1) * (a - 2) + 3 * a = a * a + 2 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  rw [show b + 2 - 1 = b + 1 from by omega, show b + 2 - 2 = b from by omega]
  nring

/-- THE QUADRATIC COEFFICIENT OF THE SECOND-ORDER EXPONENT: for `u ≥ 3` the number `q (u² − 1)` is at
least 1 and `2 (q (u² − 1) − 1) = u · (u · (u² − 3))` (from `2 q = (u² − 1)(u² − 2) = u⁴ − 3u² + 2`),
so `q (u² − 1) ≡ 1` modulo `u` once the unit 2 is cancelled. -/
theorem q_square_pred_step (u : Nat) (hu : 3 ≤ u) :
    1 ≤ q (u * u - 1) ∧ 2 * (q (u * u - 1) - 1) = u * (u * (u * u - 3)) := by
  have h9 : 3 * 3 ≤ u * u := Nat.mul_le_mul hu hu
  have hu2 : 2 ≤ u * u := by omega
  have hp3 : 3 ≤ u * u := by omega
  have hp : 3 * (u * u) ≤ u * u * (u * u) := Nat.mul_le_mul_right (u * u) hp3
  have hq := two_mul_q (u * u - 1)
  have h1 : u * u - 1 - 1 = u * u - 2 := by omega
  rw [h1] at hq
  have h2 := q_square_step (u * u) hu2
  have hz : u * (u * (u * u - 3)) + 3 * (u * u) = u * u * (u * u) := by
    have e1 : u * (u * (u * u - 3)) = u * u * (u * u - 3) := by nring
    rw [e1, Nat.mul_sub]
    have e2 : u * u * 3 = 3 * (u * u) := by nring
    rw [e2]
    omega
  have h8 : 8 * 7 ≤ (u * u - 1) * (u * u - 2) := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨by omega, by omega⟩

/-- For `n ≥ 1` the quadratic coefficient of the second-order exponent is `1` modulo `3 ^ n`:
`q (3 ^ 2n − 1) = 1 + 3 ^ n · w` for some `w` (the step above and the unit 2). -/
theorem q_square_pred_multiple (n : Nat) (hn : 1 ≤ n) :
    ∃ w : Nat, q (3 ^ n * 3 ^ n - 1) = 1 + 3 ^ n * w := by
  have hu : 3 ≤ 3 ^ n := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    calc 3 = 3 ^ 1 := (Nat.pow_one 3).symm
      _ ≤ 3 ^ (n' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hq1, hkey⟩ := q_square_pred_step (3 ^ n) hu
  have hd : 3 ^ n ∣ 2 * (q (3 ^ n * 3 ^ n - 1) - 1) := ⟨_, hkey⟩
  have hd' := R10B.unit_dvd n 2 (q (3 ^ n * 3 ^ n - 1) - 1) (by decide) hd
  obtain ⟨w, hw⟩ := hd'
  exact ⟨w, by omega⟩

/-- THE MIRROR EXPONENT AT SCALE 3 L + 2: for `0 < m < 3 ^ L` it is
`3 ^ L · (3 ^ (2 L + 2) − 1) + m`, the representative of `m − 3 ^ L` in the window of `3 L + 3`
rows. -/
theorem negExp_mirror_three (m L : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    negExp (3 ^ L - m) (3 * L + 2) = 3 ^ L * (3 ^ (2 * L + 2) - 1) + m := by
  have h3 : 3 ^ (2 * L + 2) - 1 + 1 = 3 ^ (2 * L + 2) := by
    have := three_pow_pos (2 * L + 2); omega
  have hstep : 3 ^ L * (3 ^ (2 * L + 2) - 1) + 3 ^ L = 3 ^ L * 3 ^ (2 * L + 2) := by
    have h1 : 3 ^ L * 3 ^ (2 * L + 2) = 3 ^ L * (3 ^ (2 * L + 2) - 1 + 1) := by rw [h3]
    rw [h1, Nat.mul_add, Nat.mul_one]
  have hp : 3 ^ (3 * L + 2) = 3 ^ L * 3 ^ (2 * L + 2) := by rw [← Nat.pow_add]; congr 1; omega
  have h2 : m + (3 ^ L - m) = 3 ^ L := by omega
  symm
  apply negExp_unique
  · have h1 : 3 ^ L * (3 ^ (2 * L + 2) - 1) + m + (3 ^ L - m) = 3 ^ L * 3 ^ (2 * L + 2) := by
      calc 3 ^ L * (3 ^ (2 * L + 2) - 1) + m + (3 ^ L - m)
          = 3 ^ L * (3 ^ (2 * L + 2) - 1) + 3 ^ L := by omega
        _ = 3 ^ L * 3 ^ (2 * L + 2) := hstep
    rw [h1, hp, Nat.mod_self]
  · rw [hp]
    calc 3 ^ L * (3 ^ (2 * L + 2) - 1) + m < 3 ^ L * (3 ^ (2 * L + 2) - 1) + 3 ^ L := by omega
      _ = 3 ^ L * 3 ^ (2 * L + 2) := hstep

/-- Pure algebra of the second-order rider: with `u² = j + 1`, `u² s + r = A e`, `u t + r2 = A e²`
and `q j = 1 + u w`, the binomial expansion of `A · (1 + u e) ^ j` satisfies
`A · (1 + j u e + (u e)² q j + (u e)³ c) + u r + u³ s = A + u² r2 + u³ (A e + t + A e² w + A e³ c)`. -/
theorem rider_algebra_second (A u e j s r t r2 w c : Nat) (hju : u * u = j + 1)
    (hsr : u * u * s + r = A * e) (htr : u * t + r2 = A * e * e) (hq : q j = 1 + u * w) :
    A * (1 + j * (u * e) + (u * e) * (u * e) * q j + (u * e) * (u * e) * (u * e) * c) + u * r
        + u * u * u * s
      = A + u * u * r2 + u * u * u * (A * e + t + A * e * e * w + A * e * e * e * c) := by
  have hI1 : A * (1 + j * (u * e) + (u * e) * (u * e) * q j + (u * e) * (u * e) * (u * e) * c)
      = A + u * (A * j * e) + u * u * (A * e * e) * q j + u * u * u * (A * e * e * e * c) := by nring
  have hq' : u * u * (A * e * e) * q j = u * u * (A * e * e) + u * u * u * (A * e * e * w) := by
    rw [hq]; nring
  have h1 : A * j * e + r + u * u * s = u * u * (A * e) := by
    rw [Nat.add_right_comm, Nat.add_assoc, hsr, hju]; nring
  have h2 : u * (A * j * e) + u * r + u * u * u * s = u * u * u * (A * e) := by
    calc u * (A * j * e) + u * r + u * u * u * s = u * (A * j * e + r + u * u * s) := by nring
      _ = u * (u * u * (A * e)) := by rw [h1]
      _ = u * u * u * (A * e) := by nring
  have h3 : u * u * (A * e * e) = u * u * r2 + u * u * u * t := by
    calc u * u * (A * e * e) = u * u * (u * t + r2) := by rw [← htr]
      _ = u * u * r2 + u * u * u * t := by nring
  have h4 : u * u * u * (A * e + t + A * e * e * w + A * e * e * e * c)
      = u * u * u * (A * e) + u * u * u * t + u * u * u * (A * e * e * w)
        + u * u * u * (A * e * e * e * c) := by nring
  rw [hI1, hq']
  omega

/-- THE SECOND-ORDER RIDER CORE, ADDITIVE FORM: with `u = 3 ^ (L + 1)`,
`r = (4 ^ m λ_L) % u²`, `s = (4 ^ m λ_L) / u²` and `r2 = (4 ^ m · ((λ_L²) % u)) % u`,
`4 ^ (−(3 ^ L − m)) + u · r + u³ · s = 4 ^ m + u² · r2 + u³ · F` for some `F` (the mirror exponent
at scale `3 L + 2` is `3 ^ L · (u² − 1) + m`, the binomial expansion of `(1 + u λ_L) ^ (u² − 1)`
is read modulo `u³`, and its quadratic coefficient is `q (u² − 1) ≡ 1` modulo `u`). -/
theorem rider_core_second (L m : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    ∃ F : Nat, 4 ^ negExp (3 ^ L - m) (3 * L + 2)
        + 3 ^ (L + 1) * ((4 ^ m * e L) % 3 ^ (2 * L + 2))
        + 3 ^ (3 * L + 3) * ((4 ^ m * e L) / 3 ^ (2 * L + 2))
      = 4 ^ m + 3 ^ (2 * L + 2) * ((4 ^ m * ((e L * e L) % 3 ^ (L + 1))) % 3 ^ (L + 1))
        + 3 ^ (3 * L + 3) * F := by
  have hu2 : 3 ^ (L + 1) * 3 ^ (L + 1) = 3 ^ (2 * L + 2) := pow3_sq L
  have hu3 : 3 ^ (L + 1) * 3 ^ (L + 1) * 3 ^ (L + 1) = 3 ^ (3 * L + 3) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  obtain ⟨w, hw0⟩ := q_square_pred_multiple (L + 1) (by omega)
  have hw : q (3 ^ (2 * L + 2) - 1) = 1 + 3 ^ (L + 1) * w := by
    have h : 3 ^ (L + 1) * 3 ^ (L + 1) - 1 = 3 ^ (2 * L + 2) - 1 := by rw [hu2]
    rw [h] at hw0; exact hw0
  obtain ⟨c, hc⟩ := binom_quad (3 ^ (L + 1) * e L) (3 ^ (2 * L + 2) - 1)
  have hpow : 4 ^ negExp (3 ^ L - m) (3 * L + 2)
      = 4 ^ m * (1 + (3 ^ (2 * L + 2) - 1) * (3 ^ (L + 1) * e L)
          + (3 ^ (L + 1) * e L) * (3 ^ (L + 1) * e L) * q (3 ^ (2 * L + 2) - 1)
          + (3 ^ (L + 1) * e L) * (3 ^ (L + 1) * e L) * (3 ^ (L + 1) * e L) * c) := by
    rw [negExp_mirror_three m L hm hml, Nat.pow_add, Nat.pow_mul, pow4_3s_eq L, hc]; nring
  have hsr : 3 ^ (L + 1) * 3 ^ (L + 1) * ((4 ^ m * e L) / 3 ^ (2 * L + 2))
      + (4 ^ m * e L) % 3 ^ (2 * L + 2) = 4 ^ m * e L := by
    rw [hu2]
    exact Nat.div_add_mod (4 ^ m * e L) (3 ^ (2 * L + 2))
  have hmod : (4 ^ m * e L * e L) % 3 ^ (L + 1)
      = (4 ^ m * ((e L * e L) % 3 ^ (L + 1))) % 3 ^ (L + 1) := by
    calc (4 ^ m * e L * e L) % 3 ^ (L + 1) = (4 ^ m * (e L * e L)) % 3 ^ (L + 1) := by nring
      _ = (4 ^ m * ((e L * e L) % 3 ^ (L + 1))) % 3 ^ (L + 1) := R10B.mul_mod_right _ _ _
  have htr : 3 ^ (L + 1) * ((4 ^ m * e L * e L) / 3 ^ (L + 1))
      + (4 ^ m * ((e L * e L) % 3 ^ (L + 1))) % 3 ^ (L + 1) = 4 ^ m * e L * e L := by
    have hd := Nat.div_add_mod (4 ^ m * e L * e L) (3 ^ (L + 1))
    rw [hmod] at hd
    exact hd
  have halg := rider_algebra_second (4 ^ m) (3 ^ (L + 1)) (e L) (3 ^ (2 * L + 2) - 1)
    ((4 ^ m * e L) / 3 ^ (2 * L + 2)) ((4 ^ m * e L) % 3 ^ (2 * L + 2))
    ((4 ^ m * e L * e L) / 3 ^ (L + 1)) ((4 ^ m * ((e L * e L) % 3 ^ (L + 1))) % 3 ^ (L + 1)) w c
    (by rw [hu2]; have := three_pow_pos (2 * L + 2); omega) hsr htr hw
  rw [← hpow, hu3, hu2] at halg
  exact ⟨_, halg⟩

/-- **THE RIDER'S SECOND ORDER** (the monolith's `lambda_L_rider_second_order`, as a congruence of ℕ):
through the window of `3 L + 3` rows the mirror reads the two-term geometric series
`4 ^ m − 3 ^ (L + 1) · (4 ^ m λ_L) + 3 ^ (2 L + 2) · (4 ^ m λ_L²)`, each product reduced to the
window of its own scale: `(mirrorVal n (3 L + 2) + 3 ^ (L + 1) · (4 ^ m λ_L % 3 ^ (2 L + 2))) % 3 ^ (3 L + 3)
= (4 ^ m + 3 ^ (2 L + 2) · (4 ^ m · ((λ_L · λ_L) % 3 ^ (L + 1)) % 3 ^ (L + 1))) % 3 ^ (3 L + 3)`. -/
theorem lambda_L_rider_second_order (L m : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    (mirrorVal (3 ^ L - m) (3 * L + 2) + 3 ^ (L + 1) * (4 ^ m * lambdaL L % 3 ^ (2 * L + 2))) % 3 ^ (3 * L + 3)
      = (4 ^ m + 3 ^ (2 * L + 2)
          * (4 ^ m * ((lambdaL L * lambdaL L) % 3 ^ (L + 1)) % 3 ^ (L + 1))) % 3 ^ (3 * L + 3) := by
  rw [show lambdaL L = e L from rfl]
  have hpow : 3 ^ (3 * L + 2 + 1) = 3 ^ (3 * L + 3) := by
    rw [show 3 * L + 2 + 1 = 3 * L + 3 from by omega]
  obtain ⟨F, hF⟩ := rider_core_second L m hm hml
  have hMV : mirrorVal (3 ^ L - m) (3 * L + 2)
      = 4 ^ negExp (3 ^ L - m) (3 * L + 2) % 3 ^ (3 * L + 3) := by
    unfold mirrorVal; rw [hpow]
  rw [hMV]
  calc (4 ^ negExp (3 ^ L - m) (3 * L + 2) % 3 ^ (3 * L + 3)
          + 3 ^ (L + 1) * (4 ^ m * e L % 3 ^ (2 * L + 2))) % 3 ^ (3 * L + 3)
      = (4 ^ negExp (3 ^ L - m) (3 * L + 2) + 3 ^ (L + 1) * (4 ^ m * e L % 3 ^ (2 * L + 2)))
          % 3 ^ (3 * L + 3) := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = (4 ^ negExp (3 ^ L - m) (3 * L + 2) + 3 ^ (L + 1) * (4 ^ m * e L % 3 ^ (2 * L + 2))
          + 3 ^ (3 * L + 3) * ((4 ^ m * e L) / 3 ^ (2 * L + 2))) % 3 ^ (3 * L + 3) := by rw [show 3 ^ (3 * L + 3) * ((4 ^ m * e L) / 3 ^ (2 * L + 2)) = ((4 ^ m * e L) / 3 ^ (2 * L + 2)) * 3 ^ (3 * L + 3) from by nring, Nat.add_mul_mod_self_right]
    _ = (4 ^ m + 3 ^ (2 * L + 2) * ((4 ^ m * ((e L * e L) % 3 ^ (L + 1))) % 3 ^ (L + 1))
          + 3 ^ (3 * L + 3) * F) % 3 ^ (3 * L + 3) := by rw [hF]
    _ = (4 ^ m + 3 ^ (2 * L + 2) * ((4 ^ m * ((e L * e L) % 3 ^ (L + 1))) % 3 ^ (L + 1)))
          % 3 ^ (3 * L + 3) := by rw [show 3 ^ (3 * L + 3) * F = F * 3 ^ (3 * L + 3) from by nring, Nat.add_mul_mod_self_right]

/-! ### Section 7 — the empty lane and the classification of the integer points -/

/-- **THE NEGATIVE LANE IS EMPTY** (the monolith's `negative_lane_empty`, as a hypothesis): for every
`m ≥ 1` some row of `4 ^ (−m)` carries the digit 2.  The witness is a row `p` of the power
`4 ^ negExp m p`, whose exponent `negExp m p < 3 ^ p` is the residue of `−m` modulo `3 ^ p`.  Not
proved here; the header records its relation to the gate. -/
def NegativeLaneEmpty : Prop := ∀ m : Nat, 0 < m → ∃ p : Nat, digit3Inv m p = 2

/-- The gate in the form of a digit: `R1D.Gate` says that every exponent `m ≥ 5` has a row `p` with
`d p (4 ^ m) = 2`. -/
theorem gate_iff_exists_digit : R1D.Gate ↔ ∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2 := by
  constructor
  · intro h m hm
    refine Classical.byContradiction fun hc => ?_
    exact h m hm (fun p hp => hc ⟨p, hp⟩)
  · intro h K hK
    obtain ⟨p, hp⟩ := h K hK
    exact R1D.loud_of_digit hp

/-- Row 1 of `4 ^ (−1)` is the digit 2 (the exponent of `−1` at scale 1 is 2 and `4 ^ 2 = 121₃`). -/
theorem digit3Inv_one_one : digit3Inv 1 1 = 2 := by decide

/-- **THE ALL-INTEGER CLASSIFICATION** (the monolith's `all_integer_lane_classification`, sign
parameter): if the positive half holds (every exponent `m ≥ 5` has a digit 2) and the negative lane
is empty, then the integer points of E are exactly `0`, `1` and `4`: the integer read by `(s, m)`
is a point of E exactly when it is `0` (either sign) or `+1` or `+4`. -/
theorem all_integer_lane_classification
    (hpos : ∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2)
    (hneg : NegativeLaneEmpty) :
    ∀ (s m : Nat), intShadowed s m ↔ ((s = 0 ∨ s = 1) ∧ m = 0) ∨ (s = 0 ∧ (m = 1 ∨ m = 4)) := by
  intro s m
  constructor
  · intro hE
    rcases hE with ⟨hs0, hq⟩ | ⟨hs1, hn⟩
    · subst hs0
      by_cases hm5 : 5 ≤ m
      · obtain ⟨p, hp⟩ := hpos m hm5
        exact absurd hp (hq p)
      · have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
        rcases hm4 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨Or.inl rfl, rfl⟩
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
        · exact absurd hq R4D.loud_two
        · exact absurd hq R4D.loud_three
        · exact Or.inr ⟨rfl, Or.inr rfl⟩
    · subst hs1
      by_cases hm0 : m = 0
      · exact Or.inl ⟨Or.inr rfl, hm0⟩
      · obtain ⟨p, hp⟩ := hneg m (by omega)
        exact absurd hp (hn p)
  · intro h
    rcases h with ⟨hs, hm0⟩ | ⟨hs0, hm14⟩
    · rcases hs with hs0 | hs1
      · subst hs0; subst hm0; exact Or.inl ⟨rfl, R4D.shadow_zero⟩
      · subst hs1; subst hm0; exact Or.inr ⟨rfl, negShadowed_zero⟩
    · subst hs0
      rcases hm14 with rfl | rfl
      · exact Or.inl ⟨rfl, R4D.shadow_one⟩
      · exact Or.inl ⟨rfl, R4D.shadow_four⟩

/-- THE CLASSIFICATION IS THE CONJUNCTION OF THE TWO HALVES: the integer points of E are exactly
`0`, `1`, `4` if and only if the positive half (every exponent `m ≥ 5` has a digit 2) and the
emptiness of the negative lane both hold. -/
theorem integer_classification_iff :
    (∀ (s m : Nat), intShadowed s m ↔ ((s = 0 ∨ s = 1) ∧ m = 0) ∨ (s = 0 ∧ (m = 1 ∨ m = 4)))
    ↔ ((∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2) ∧ NegativeLaneEmpty) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro m hm
      refine Classical.byContradiction fun hc => ?_
      have hE : intShadowed 0 m := Or.inl ⟨rfl, fun p hp => hc ⟨p, hp⟩⟩
      rcases (h 0 m).mp hE with ⟨_, hm0⟩ | ⟨_, hm14⟩
      · omega
      · omega
    · intro m hm
      refine Classical.byContradiction fun hc => ?_
      have hE : intShadowed 1 m := Or.inr ⟨rfl, fun p hp => hc ⟨p, hp⟩⟩
      rcases (h 1 m).mp hE with ⟨_, hm0⟩ | ⟨hs1, _⟩
      · omega
      · exact absurd hs1 (by decide)
  · intro hh
    exact all_integer_lane_classification hh.1 hh.2

/-- The classification from the gate and the empty negative lane. -/
theorem classification_of_gate (hg : R1D.Gate) (hn : NegativeLaneEmpty) :
    ∀ (s m : Nat), intShadowed s m ↔ ((s = 0 ∨ s = 1) ∧ m = 0) ∨ (s = 0 ∧ (m = 1 ∨ m = 4)) :=
  all_integer_lane_classification ((gate_iff_exists_digit).mp hg) hn

/-- THE NEGATIVE LANE IN THE SURVIVOR TREE: `−n` is a point of E exactly when the exponent of `n` at
every scale `L` is a member of level `L + 1` of the survivor tree (compare `R4D.shadow_iff_levels`:
`m` is a shadow exactly when `m % 3 ^ L` is a member at every level). -/
theorem negShadowed_iff_levels (n : Nat) : NegShadowed n ↔ ∀ L : Nat, negExp n L ∈ surv (L + 1) := by
  constructor
  · intro h L
    rw [surv_mem]
    refine ⟨negExp_lt n L, fun q hq => ?_⟩
    rw [digit3Inv_stable n q L (by omega)]
    exact h q
  · intro h q
    have hm := h q
    rw [surv_mem] at hm
    exact hm.2 q (Nat.lt_succ_self q)

/-- The empty lane asks the tree for every positive integer at some level: `NegativeLaneEmpty`
holds exactly when for every `n ≥ 1` some level `L` has `negExp n L ∉ surv (L + 1)`. -/
theorem negative_lane_empty_iff_levels :
    NegativeLaneEmpty ↔ ∀ n : Nat, 0 < n → ∃ L : Nat, negExp n L ∉ surv (L + 1) := by
  constructor
  · intro h n hn
    refine Classical.byContradiction fun hc => ?_
    have hnS : NegShadowed n := (negShadowed_iff_levels n).mpr
      fun L => Classical.byContradiction fun h' => hc ⟨L, h'⟩
    obtain ⟨p, hp⟩ := h n hn
    exact hnS p hp
  · intro h n hn
    refine Classical.byContradiction fun hc => ?_
    have hnS : NegShadowed n := fun p hp => hc ⟨p, hp⟩
    obtain ⟨L, hL⟩ := h n hn
    exact hL ((negShadowed_iff_levels n).mp hnS L)

/-- The integer `0` is a point of E through both signs. -/
theorem intShadowed_zero : intShadowed 0 0 ∧ intShadowed 1 0 :=
  ⟨Or.inl ⟨rfl, R4D.shadow_zero⟩, Or.inr ⟨rfl, negShadowed_zero⟩⟩

/-- The integers `1` and `4` are points of E. -/
theorem intShadowed_one_four : intShadowed 0 1 ∧ intShadowed 0 4 :=
  ⟨Or.inl ⟨rfl, R4D.shadow_one⟩, Or.inl ⟨rfl, R4D.shadow_four⟩⟩

/-- The integers `−1`, `2` and `3` are not points of E (`4 ^ 2 = 121₃`, `4 ^ 3 = 2101₃`,
`4 ^ (−1)` has the digit 2 in row 1). -/
theorem not_intShadowed_small : ¬ intShadowed 1 1 ∧ ¬ intShadowed 0 2 ∧ ¬ intShadowed 0 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases h with ⟨hs1, _⟩ | ⟨hs1, hn⟩
    · exact absurd hs1 (by decide)
    · exact hn 1 digit3Inv_one_one
  · intro h
    rcases h with ⟨_, hq⟩ | ⟨hs1, _⟩
    · exact absurd hq R4D.loud_two
    · exact absurd hs1 (by decide)
  · intro h
    rcases h with ⟨_, hq⟩ | ⟨hs1, _⟩
    · exact absurd hq R4D.loud_three
    · exact absurd hs1 (by decide)

/-- THE POSITIVE HALF IS UNCONDITIONAL BELOW FIVE: a positive integer below 5 in E is `0`, `1` or
`4` (the two other exponents below five are loud). -/
theorem intShadowed_pos_small (m : Nat) (hm : m < 5) (h : intShadowed 0 m) : m = 0 ∨ m = 1 ∨ m = 4 := by
  rcases h with ⟨_, hq⟩ | ⟨hs1, _⟩
  · rcases Nat.lt_or_ge m 1 with h0 | h1
    · omega
    · rcases Nat.lt_or_ge m 2 with h1' | h2
      · omega
      · rcases Nat.lt_or_ge m 3 with h2' | h3
        · have hm2 : m = 2 := by omega
          subst hm2
          exact absurd hq R4D.loud_two
        · rcases Nat.lt_or_ge m 4 with h3' | h4
          · have hm3 : m = 3 := by omega
            subst hm3
            exact absurd hq R4D.loud_three
          · omega
  · exact absurd hs1 (by decide)

#print axioms negExp_eq_target
#print axioms negExp_lt
#print axioms negExp_add_mod
#print axioms negExp_of_add
#print axioms negExp_mod_of_le
#print axioms negExp_unique
#print axioms negExp_mod
#print axioms negExp_mirror
#print axioms negExp_mirror_mod
#print axioms negExp_mirror_succ
#print axioms negExp_mirror_two
#print axioms negExp_inverse_receipt'
#print axioms negExp_inverse_receipt
#print axioms digit3Inv_stable
#print axioms negExp_zero
#print axioms negShadowed_zero
#print axioms gate_digit_pos
#print axioms gate_kill_pos
#print axioms negExp_pow_mul
#print axioms gate_digit_neg
#print axioms gate_kill_neg
#print axioms lane_gates_antisymmetric
#print axioms gate_law
#print axioms clean_unit_kill_row
#print axioms inverse_receipt_triviality
#print axioms clean_four_power_unit
#print axioms inverse_receipt_triviality_four_power
#print axioms shadow_not_negShadowed
#print axioms shadow_mirror_prefix
#print axioms shared_death_law
#print axioms offset_algebra
#print axioms offset_one_law
#print axioms offset_one_reflection
#print axioms mirror_quota_trichotomy
#print axioms rider_algebra
#print axioms rider_core
#print axioms mul_mod_comm'
#print axioms lambda_L_rider
#print axioms q_square_step
#print axioms q_square_pred_step
#print axioms q_square_pred_multiple
#print axioms negExp_mirror_three
#print axioms rider_algebra_second
#print axioms rider_core_second
#print axioms lambda_L_rider_second_order
#print axioms gate_iff_exists_digit
#print axioms digit3Inv_one_one
#print axioms all_integer_lane_classification
#print axioms integer_classification_iff
#print axioms classification_of_gate
#print axioms negShadowed_iff_levels
#print axioms negative_lane_empty_iff_levels
#print axioms intShadowed_zero
#print axioms intShadowed_one_four
#print axioms not_intShadowed_small
#print axioms intShadowed_pos_small
#print axioms mul_mod_right_self
#print axioms offset_reflect

end R17A

