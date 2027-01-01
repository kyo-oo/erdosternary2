-- Operation 114, seat R6 (wave 20): THE PARENT Ω∞ ORBIT IS AN ODOMETER IN THE CHILD ORIGIN `m`.
-- Repository mathematics only: ErdosTernary2.lean (the monolith).  Line numbers refer to the clone.
-- Seat R3's census (operation-114/reports/R3.md) OBSERVED two laws of the residual Ω∞ parent orbit; this file
-- turns them into Lean theorems about the repository's own definitions.
--
-- Notation (all repository): `Q(s,b) := gstNavigationConstant s b` (L5102), `T := Q(s+k, m)` (the child),
-- `X := c s / 3^k + 4^(3^s) * T` (the affine product of `gstOmega`, L6875).  By `gstOmega` (L6882-6883) the parent
-- fields of the Ω∞ state at index `j` are `gstDigit X j` and `gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) X j`.
--
-- MAIN RESULTS (every one NEW; `s ≥ 1` is the only hypothesis, `k`, `m` and `j` are arbitrary):
--   §1  The Navigation Constant is LINEAR in its exponent below the cascade depth:
--         `Q(s,b) % 3^N = (b * c s) % 3^N` for `N ≤ s+1`   (the factoring inside `cascade_universal` L475, isolated;
--         it generalises `cascade_universal_mod9` L500, which is the instance `N = 2`).
--   §2  The c-tower is constant below its own level: `c (s+k) % 3^(s+1) = c s % 3^(s+1)`   (from `c_recursion` L293).
--   §3  L1, THE FIRST BLOCK (`j ≤ s`): the parent pair of `gstOmega s k m j` is the digit / seeded carry of the
--         LINEAR ODOMETER `c s / 3^k + m * c s` at position `j`  —  equivalently the digit / carry of
--         `c s * (1 + 3^k * m)` at position `k + j`.  (This generalises the cut-creation theorem L5723, which is
--         the single index `j = 0`, to the whole first block.)  The echo term `3^(s+1) * c s * T` of
--         `gst_omega_affine_tail_block_echo` (L7304) is invisible below `3^(s+1)`.
--   §4  L2, LOCALITY (every `j`): if `m % 3^(j+1) = m' % 3^(j+1)` then the parent digit AND the parent carry at
--         index `j` agree.  Route: the residue of the power `4^(3^t * m)` modulo `3^(t+1+N)` is `3^N`-periodic in
--         `m` (`lte_identity` L371 at level `t+N`), and `gst_orthogonal_origin_fingerprint` (L5275) turns that into
--         a statement about `T % 3^N`.
--   §5  L2 in the gate-polynomial vocabulary (Happy-Gate positions are local in `m`).
--   §6  RESIDUE-CONE FORM: "bad at indices 0..L-1" (`GSTOmegaBadPrefix` L7161) is a statement about `m % 3^L` only:
--         `GSTOmegaBadPrefix s k m L ↔ GSTOmegaBadPrefix s k (m % 3^L) L`.
--   §7  COROLLARY: a Happy cell (digit two, carry 0 or 3) of `c s * (1 + 3^k * m)` at a position `k + j` with
--         `j ≤ s` closes the parent: `GSTNavigationWitness (gstNavigationConstant s (1+3^k*m))`.
--
-- Tactics: exact, apply, refine, intro, obtain, rintro, rw, induction, calc, omega, ac_rfl, simp only, decide on
-- closed numerals.  No sorry / admit / axiom / native_decide / set_option.  Every `rw` chain ends on a goal it
-- closes; nothing follows a closing `rw`.
--
-- LABELS (every theorem of this file):
--   op114_r6_parent_digit_eq               NEW (definitional: `gstOmega` L6870-6886 with the `let`s spelled out)
--   op114_r6_parent_carry_eq               NEW (definitional, same)
--   op114_r6_residue_lower                 NEW (arithmetic: a residue mod `3^(N+1)` fixes the one mod `3^N`)
--   op114_r6_residue_mod                   NEW (arithmetic: `m % 3^r` is fixed by `m % 3^L`, `r ≤ L`)
--   op114_r6_nav_const_factored            NEW (the factoring inside `cascade_universal` L475, isolated)
--   op114_r6_nav_const_linear_residue      NEW (generalises `cascade_universal_mod9` L500 to every `N ≤ s+1`)
--   op114_r6_c_tower_residue               NEW (from `c_recursion` L293 and `add_mod_drop2` L397)
--   op114_r6_first_block_residue           NEW (L1, residue form)
--   op114_r6_first_block_digit             NEW (L1, digit; generalises `gst_navigation_constant_cut_witness` L5723)
--   op114_r6_first_block_carry             NEW (L1, seeded carry)
--   op114_r6_first_block_shifted           NEW (L1, shifted form `c s * (1 + 3^k * m)` at `k + j`)
--   op114_r6_first_block_gate_zero_iff     NEW (L1 in gate-polynomial vocabulary)
--   op114_r6_pow_residue_local             NEW (the power is `3^N`-periodic in its exponent below the next level)
--   op114_r6_nav_const_local               NEW (locality of the Navigation Constant in its exponent)
--   op114_r6_add_mul_mod_congr             NEW (modular arithmetic)
--   op114_r6_affine_residue_local          NEW (locality of the affine product `X`)
--   op114_r6_local_digit                   NEW (L2, digit)
--   op114_r6_local_carry                   NEW (L2, carry)
--   op114_r6_gate_congr_of_fields          NEW (definitional: the gate polynomial reads two fields)
--   op114_r6_gate_congr                    NEW (L2 in gate-polynomial vocabulary)
--   op114_r6_gate_zero_congr               NEW (L2: "index j is a Happy-Gate position" is local in `m`)
--   op114_r6_badPrefix_iff                 NEW (definitional bridge to `GSTOmegaBadPrefix` L7161; `Iff.rfl`)
--   op114_r6_badBelow_congr                NEW (residue-cone form, congruence)
--   op114_r6_badPrefix_congr               NEW (residue-cone form in repository vocabulary)
--   op114_r6_badPrefix_residual            NEW (residue-cone form: `GSTOmegaBadPrefix s k m L` is about `m % 3^L`)
--   op114_r6_escape_residue                NEW (the exit-by-`L` statement is about `m % 3^L`)
--   op114_r6_first_block_happy_cell_closes_parent   NEW (corollary with `gst_omega_gate_zero_closes_parent` L6973)
import ErdosTernary2

/-! ## §0 The parent fields of the Ω∞ state, and two arithmetic helpers -/

/-- The parent digit of the Ω∞ state is the ternary digit of the affine product
`X := c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m` (the `X` of `gstOmega`, L6875).
LABEL: NEW (definitional; `gstOmega` L6883). -/
theorem op114_r6_parent_digit_eq (s k m j : Nat) :
    (gstOmega s k m j).parentDigit =
      gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j := by
  rfl

/-- The parent carry of the Ω∞ state is the affine carry of `X` with the bridge seed
`(4 * (c s % 3^k)) / 3^k` (the carry injected by the lower prefix `c s % 3^k`, L5611).
LABEL: NEW (definitional; `gstOmega` L6882). -/
theorem op114_r6_parent_carry_eq (s k m j : Nat) :
    (gstOmega s k m j).parentCarry =
      gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j := by
  rfl

/-- A residue modulo `3^(N+1)` fixes the residue modulo `3^N`.
LABEL: NEW (arithmetic). -/
theorem op114_r6_residue_lower (X Y N : Nat) (h : X % 3^(N+1) = Y % 3^(N+1)) : X % 3^N = Y % 3^N := by
  have hdvd : 3^N ∣ 3^(N+1) := ⟨3, (Nat.pow_succ 3 N).symm⟩
  calc X % 3^N = X % 3^(N+1) % 3^N := (Nat.mod_mod_of_dvd X hdvd).symm
    _ = Y % 3^(N+1) % 3^N := by rw [h]
    _ = Y % 3^N := Nat.mod_mod_of_dvd Y hdvd

/-- `m % 3^r` is fixed by `m % 3^L` whenever `r ≤ L`.
LABEL: NEW (arithmetic). -/
theorem op114_r6_residue_mod (m L r : Nat) (h : r ≤ L) : m % 3^r = (m % 3^L) % 3^r :=
  (Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 3 h)).symm

/-! ## §1 The Navigation Constant is linear in its exponent below the cascade depth -/

/-- `Q(s,b) = b * c s + 3^(s+1) * (c s)^2 * q` for some `q`: the factoring inside `cascade_universal` (L475-L485),
isolated as an existence statement.  Ingredients: `lte_identity` L371, `gst_navigation_decomposition` L5220,
`binom_mod_sq_local` L448, `mul_pow_local` L276.
LABEL: NEW. -/
theorem op114_r6_nav_const_factored (s b : Nat) (hs : 1 ≤ s) :
    ∃ q : Nat, gstNavigationConstant s b = b * c s + 3^(s+1) * (c s)^2 * q := by
  have hlte : 4^(3^s) = 1 + 3^(s+1) * c s := lte_identity s hs
  obtain ⟨q, hq⟩ := binom_mod_sq_local b (3^(s+1) * c s)
  have hdecomp := gst_navigation_decomposition s b hs
  rw [Nat.pow_mul, hlte, hq] at hdecomp
  have hsquare : (3^(s+1) * c s)^2 = 3^(s+1) * (3^(s+1) * (c s)^2) := by
    rw [mul_pow_local]
    have h2 : (3^(s+1))^2 = 3^(s+1) * 3^(s+1) := by
      calc (3^(s+1))^2 = 3^((s+1) * 2) := (Nat.pow_mul 3 (s+1) 2).symm
        _ = 3^((s+1) + (s+1)) := by rw [show (s+1) * 2 = (s+1) + (s+1) from by omega]
        _ = 3^(s+1) * 3^(s+1) := Nat.pow_add 3 (s+1) (s+1)
    rw [h2, Nat.mul_assoc]
  rw [hsquare] at hdecomp
  refine ⟨q, ?_⟩
  have hcollect : 1 + b * (3^(s+1) * c s) + 3^(s+1) * (3^(s+1) * (c s)^2) * q =
      1 + 3^(s+1) * (b * c s + 3^(s+1) * (c s)^2 * q) := by
    rw [Nat.mul_add]
    ac_rfl
  rw [hcollect] at hdecomp
  have hpos : 0 < 3^(s+1) := Nat.pow_pos (by decide)
  exact (Nat.mul_left_cancel hpos (Nat.add_left_cancel hdecomp)).symm

/-- LINEAR RESIDUE OF THE NAVIGATION CONSTANT.  Below the cascade depth `s+1` the Navigation Constant is the
linear odometer of its exponent: `Q(s,b) % 3^N = (b * c s) % 3^N` for every `N ≤ s+1`.  The instance `N = 2`
is `cascade_universal_mod9` (L500).  No hypothesis on `b`.
LABEL: NEW (generalises `cascade_universal_mod9` L500). -/
theorem op114_r6_nav_const_linear_residue (s b N : Nat) (hs : 1 ≤ s) (hN : N ≤ s+1) :
    gstNavigationConstant s b % 3^N = (b * c s) % 3^N := by
  obtain ⟨q, hq⟩ := op114_r6_nav_const_factored s b hs
  rw [hq, Nat.add_mod]
  have hzero : (3^(s+1) * (c s)^2 * q) % 3^N = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 3 hN
    exact ⟨d * ((c s)^2 * q), by rw [hd]; ac_rfl⟩
  rw [hzero, Nat.add_zero, Nat.mod_mod]

/-! ## §2 The c-tower is constant below its own level -/

/-- `c (s+k) % 3^(s+1) = c s % 3^(s+1)`: every later block `c (s+k)` agrees with `c s` below `3^(s+1)`, because
the correction terms of `c_recursion` (L293) are multiples of the current level.  Ingredients: `c_recursion` L293,
`add_mod_drop2` L397.  No hypothesis on `k`.
LABEL: NEW. -/
theorem op114_r6_c_tower_residue (s k : Nat) (hs : 1 ≤ s) :
    c (s+k) % 3^(s+1) = c s % 3^(s+1) := by
  induction k with
  | zero => rw [Nat.add_zero]
  | succ k ih =>
    have hrec := c_recursion (s+k) (show 1 ≤ s+k from by omega)
    have hidx : s + (k+1) = (s+k) + 1 := by omega
    have h1 : (3^(s+k+1) * (c (s+k))^2) % 3^(s+1) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 3 (show s+1 ≤ s+k+1 from by omega)
      exact ⟨d * (c (s+k))^2, by rw [hd]; ac_rfl⟩
    have h2 : (3^(2*(s+k)+1) * (c (s+k))^3) % 3^(s+1) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 3 (show s+1 ≤ 2*(s+k)+1 from by omega)
      exact ⟨d * (c (s+k))^3, by rw [hd]; ac_rfl⟩
    rw [hidx, hrec, add_mod_drop2 _ _ _ _ h1 h2, ih]

/-! ## §3 L1 — the first block of the parent orbit is the linear odometer -/

/-- L1, RESIDUE FORM.  For `j ≤ s` the affine product `X` and the linear odometer `c s / 3^k + m * c s` have the
same residue modulo `3^(j+1)`: the multiplier `4^(3^s)` is `1` modulo `3^(s+1)` (`lte_identity` L371), the child
`Q(s+k,m)` is `m * c s` modulo `3^(s+1)` (§1, §2), and the echo term of L7304 is a multiple of `3^(s+1)`.
LABEL: NEW. -/
theorem op114_r6_first_block_residue (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^(j+1) =
      (c s / 3^k + m * c s) % 3^(j+1) := by
  have hA : 4^(3^s) % 3^(j+1) = 1 := by
    rw [lte_identity s hs, Nat.add_mod]
    have hzero : (3^(s+1) * c s) % 3^(j+1) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 3 (show j+1 ≤ s+1 from by omega)
      exact ⟨d * c s, by rw [hd]; ac_rfl⟩
    have hlt : 1 < 3^(j+1) := by
      have h := Nat.pow_le_pow_of_le (show 1 < 3 from by decide) (show 1 ≤ j+1 from by omega)
      rw [Nat.pow_one] at h
      omega
    rw [hzero, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
  have hT : gstNavigationConstant (s+k) m % 3^(j+1) = (m * c s) % 3^(j+1) := by
    have hdvd : 3^(j+1) ∣ 3^(s+1) := Nat.pow_dvd_pow 3 (show j+1 ≤ s+1 from by omega)
    calc gstNavigationConstant (s+k) m % 3^(j+1)
        = (m * c (s+k)) % 3^(j+1) :=
          op114_r6_nav_const_linear_residue (s+k) m (j+1) (show 1 ≤ s+k from by omega)
            (show j+1 ≤ s+k+1 from by omega)
      _ = (m % 3^(j+1) * (c (s+k) % 3^(j+1))) % 3^(j+1) := Nat.mul_mod m (c (s+k)) (3^(j+1))
      _ = (m % 3^(j+1) * (c (s+k) % 3^(s+1) % 3^(j+1))) % 3^(j+1) := by
          rw [← Nat.mod_mod_of_dvd (c (s+k)) hdvd]
      _ = (m % 3^(j+1) * (c s % 3^(s+1) % 3^(j+1))) % 3^(j+1) := by
          rw [op114_r6_c_tower_residue s k hs]
      _ = (m % 3^(j+1) * (c s % 3^(j+1))) % 3^(j+1) := by
          rw [Nat.mod_mod_of_dvd (c s) hdvd]
      _ = (m * c s) % 3^(j+1) := (Nat.mul_mod m (c s) (3^(j+1))).symm
  have hlhs : (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^(j+1) =
      (c s / 3^k % 3^(j+1) + (m * c s) % 3^(j+1)) % 3^(j+1) := by
    rw [Nat.add_mod, Nat.mul_mod, hA, hT, Nat.one_mul, Nat.mod_mod]
  have hrhs : (c s / 3^k + m * c s) % 3^(j+1) =
      (c s / 3^k % 3^(j+1) + (m * c s) % 3^(j+1)) % 3^(j+1) := by
    rw [Nat.add_mod]
  rw [hlhs, hrhs]

/-- L1, DIGIT.  For every index `j ≤ s` the parent digit of `gstOmega s k m j` is the ternary digit of the
linear odometer `c s / 3^k + m * c s` at position `j`.  (The cut-creation theorem L5723 is the case `j = 0`.)
LABEL: NEW (generalises `gst_navigation_constant_cut_witness` L5723). -/
theorem op114_r6_first_block_digit (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    (gstOmega s k m j).parentDigit = gstDigit (c s / 3^k + m * c s) j := by
  calc (gstOmega s k m j).parentDigit =
        gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j :=
      op114_r6_parent_digit_eq s k m j
    _ = (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^(j+1) / 3^j % 3 :=
      digit_identity _ j
    _ = (c s / 3^k + m * c s) % 3^(j+1) / 3^j % 3 := by
      rw [op114_r6_first_block_residue s k m j hs hj]
    _ = gstDigit (c s / 3^k + m * c s) j := (digit_identity _ j).symm

/-- L1, SEEDED CARRY.  For every index `j ≤ s` the parent carry of `gstOmega s k m j` is the affine carry of the
linear odometer `c s / 3^k + m * c s` with the bridge seed `(4 * (c s % 3^k)) / 3^k`.  (The seed is essential:
the parent carry is NOT the plain `gstCarry` of `c s / 3^k + m * c s`; see `op114_r6_first_block_shifted` for the
plain form, which is the carry of `c s * (1 + 3^k * m)` at position `k + j`.)
LABEL: NEW. -/
theorem op114_r6_first_block_carry (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    (gstOmega s k m j).parentCarry =
      gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + m * c s) j := by
  rw [op114_r6_parent_carry_eq]
  have hmod : (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^j =
      (c s / 3^k + m * c s) % 3^j :=
    op114_r6_residue_lower _ _ _ (op114_r6_first_block_residue s k m j hs hj)
  simp only [gstAffineMulCarry, hmod]

/-- L1, SHIFTED FORM.  For `j ≤ s` the parent pair of `gstOmega s k m j` is exactly the digit and the carry of
`c s * (1 + 3^k * m)` at position `k + j`: the parent reads the linear odometer `c s * b` of its own exponent
`b = 1 + 3^k * m` through the prefix shift `c s = c s % 3^k + 3^k * (c s / 3^k)`
(`gst_affine_shift_digit_exact` L5600, `gst_affine_shift_carry_exact` L5611).
LABEL: NEW. -/
theorem op114_r6_first_block_shifted (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    (gstOmega s k m j).parentDigit = gstDigit (c s * (1 + 3^k * m)) (k + j) ∧
    (gstOmega s k m j).parentCarry = gstCarry (c s * (1 + 3^k * m)) (k + j) := by
  have hc0 : c s % 3^k < 3^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hsplit : c s * (1 + 3^k * m) = c s % 3^k + 3^k * (c s / 3^k + m * c s) := by
    have hc : c s % 3^k + 3^k * (c s / 3^k) = c s := Nat.mod_add_div (c s) (3^k)
    have h2 : c s % 3^k + 3^k * (c s / 3^k + m * c s) = c s + 3^k * (m * c s) := by
      rw [Nat.mul_add, ← Nat.add_assoc, hc]
    calc c s * (1 + 3^k * m) = c s + 3^k * (m * c s) := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      _ = c s % 3^k + 3^k * (c s / 3^k + m * c s) := h2.symm
  rw [hsplit, gst_affine_shift_digit_exact _ _ k j hc0,
    gst_affine_shift_carry_exact _ _ k j hc0]
  exact ⟨op114_r6_first_block_digit s k m j hs hj, op114_r6_first_block_carry s k m j hs hj⟩

/-- L1 in gate-polynomial vocabulary: inside the first block the Ω∞ gate vanishes exactly at the Happy cells of
`c s * (1 + 3^k * m)` at positions `k + j`, `j ≤ s`.  Ingredient: `gst_omega_gate_polynomial_zero_iff` L6943.
LABEL: NEW. -/
theorem op114_r6_first_block_gate_zero_iff (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔
      gstDigit (c s * (1 + 3^k * m)) (k + j) = 2 ∧
        (gstCarry (c s * (1 + 3^k * m)) (k + j) = 0 ∨
          gstCarry (c s * (1 + 3^k * m)) (k + j) = 3) := by
  rw [gst_omega_gate_polynomial_zero_iff]
  obtain ⟨hd, hC⟩ := op114_r6_first_block_shifted s k m j hs hj
  rw [hd, hC]

/-! ## §4 L2 — locality of the parent orbit in the child origin -/

/-- The power `4^(3^t * m)`, read modulo `3^(t+1+N)`, is `3^N`-periodic in the exponent factor `m`: adding a
multiple `3^(t+N) * u` of `3^N` to the exponent `3^t * m` multiplies the power by
`(4^(3^(t+N)))^u = (1 + 3^(t+N+1) * c (t+N))^u`, which is `1` modulo `3^(t+1+N)` (`lte_identity` L371 at the
level `t + N`).
LABEL: NEW. -/
theorem op114_r6_pow_residue_local (t m N : Nat) (ht : 1 ≤ t) :
    4^(3^t * m) % 3^(t+1+N) = 4^(3^t * (m % 3^N)) % 3^(t+1+N) := by
  have hexp : 3^t * m = 3^t * (m % 3^N) + 3^(t+N) * (m / 3^N) := by
    calc 3^t * m = 3^t * (3^N * (m / 3^N) + m % 3^N) := by rw [Nat.div_add_mod]
      _ = 3^t * (m % 3^N) + 3^t * 3^N * (m / 3^N) := by rw [Nat.mul_add]; ac_rfl
      _ = 3^t * (m % 3^N) + 3^(t+N) * (m / 3^N) := by rw [Nat.pow_add]
  rw [hexp, Nat.pow_add, Nat.mul_mod, Nat.pow_mul 4 (3^(t+N)) (m / 3^N),
    Nat.pow_mod (4^(3^(t+N))) (m / 3^N) (3^(t+1+N)), lte_identity (t+N) (by omega)]
  have hM : 1 < 3^(t+1+N) := by
    have h := Nat.pow_le_pow_of_le (show 1 < 3 from by decide) (show 1 ≤ t+1+N from by omega)
    rw [Nat.pow_one] at h
    omega
  have hz : (3^(t+N+1) * c (t+N)) % 3^(t+1+N) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 3 (show t+1+N ≤ t+N+1 from by omega)
    exact ⟨d * c (t+N), by rw [hd]; ac_rfl⟩
  simp only [add_mod_drop _ _ _ hz, Nat.mod_eq_of_lt hM, Nat.one_pow, Nat.mul_one, Nat.mod_mod]

/-- LOCALITY OF THE NAVIGATION CONSTANT.  The residue of `Q(s+k, m)` modulo `3^N` depends on `m` only through
`m % 3^N`.  Route: `op114_r6_pow_residue_local` for the power, then `gst_orthogonal_origin_fingerprint` (L5275),
which encodes `Q % 3^N` in the power's residue modulo `3^(s+k+1+N)`.
LABEL: NEW. -/
theorem op114_r6_nav_const_local (s k m m' N : Nat) (hs : 1 ≤ s) (h : m % 3^N = m' % 3^N) :
    gstNavigationConstant (s+k) m % 3^N = gstNavigationConstant (s+k) m' % 3^N := by
  have hsk : 1 ≤ s + k := by omega
  have hfp := gst_orthogonal_origin_fingerprint (s+k) m N hsk
  have hfp' := gst_orthogonal_origin_fingerprint (s+k) m' N hsk
  have hpow : 4^(3^(s+k) * m) % 3^(s+k+1+N) = 4^(3^(s+k) * m') % 3^(s+k+1+N) := by
    rw [op114_r6_pow_residue_local (s+k) m N hsk, op114_r6_pow_residue_local (s+k) m' N hsk, h]
  rw [hpow, hfp'] at hfp
  have hhpow : 3^(s+k+1+N) = 3^(s+k+1) * 3^N := Nat.pow_add 3 (s+k+1) N
  rw [hhpow] at hfp
  have hD : 0 < 3^(s+k+1) := Nat.pow_pos (by decide)
  have hmod : ∀ u : Nat, u < 3^N →
      (1 + 3^(s+k+1) * u) % (3^(s+k+1) * 3^N) = 1 + 3^(s+k+1) * u := by
    intro u hu
    apply Nat.mod_eq_of_lt
    have hle : 3^(s+k+1) * u + 3^(s+k+1) ≤ 3^(s+k+1) * 3^N := by
      have h := Nat.mul_le_mul (show u + 1 ≤ 3^N from by omega) (Nat.le_refl (3^(s+k+1)))
      calc 3^(s+k+1) * u + 3^(s+k+1) = (u + 1) * 3^(s+k+1) := by
            rw [Nat.add_mul, Nat.one_mul]; ac_rfl
        _ ≤ 3^N * 3^(s+k+1) := h
        _ = 3^(s+k+1) * 3^N := Nat.mul_comm _ _
    omega
  have hu : gstNavigationConstant (s+k) m % 3^N < 3^N := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hu' : gstNavigationConstant (s+k) m' % 3^N < 3^N := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [hmod _ hu, hmod _ hu'] at hfp
  exact (Nat.mul_left_cancel hD (Nat.add_left_cancel hfp)).symm

/-- Congruence of an affine product below a modulus.
LABEL: NEW (modular arithmetic). -/
theorem op114_r6_add_mul_mod_congr (z A u u' N : Nat) (h : u % N = u' % N) :
    (z + A * u) % N = (z + A * u') % N := by
  have hz : (z + A * u) % N = (z % N + (A % N * (u % N)) % N) % N := by
    rw [Nat.add_mod, Nat.mul_mod]
  have hz' : (z + A * u') % N = (z % N + (A % N * (u' % N)) % N) % N := by
    rw [Nat.add_mod, Nat.mul_mod]
  rw [hz, hz', h]

/-- LOCALITY OF THE AFFINE PRODUCT.  The residue of `X = c s / 3^k + 4^(3^s) * Q(s+k, m)` modulo `3^N` depends
on `m` only through `m % 3^N`.
LABEL: NEW. -/
theorem op114_r6_affine_residue_local (s k m m' N : Nat) (hs : 1 ≤ s) (h : m % 3^N = m' % 3^N) :
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^N =
      (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m') % 3^N :=
  op114_r6_add_mul_mod_congr _ _ _ _ _ (op114_r6_nav_const_local s k m m' N hs h)

/-- L2, DIGIT.  If `m` and `m'` agree modulo `3^(j+1)` then the parent digit of the Ω∞ orbit at index `j` is the
same for both child origins.  (No hypothesis on `j`: the law holds on the whole orbit, not only on the first block.)
LABEL: NEW (L2 of the R3 census). -/
theorem op114_r6_local_digit (s k m m' j : Nat) (hs : 1 ≤ s)
    (h : m % 3^(j+1) = m' % 3^(j+1)) :
    (gstOmega s k m j).parentDigit = (gstOmega s k m' j).parentDigit := by
  rw [op114_r6_parent_digit_eq, op114_r6_parent_digit_eq]
  show (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^j % 3 =
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m') / 3^j % 3
  rw [digit_identity (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j,
    op114_r6_affine_residue_local s k m m' (j+1) hs h]
  exact (digit_identity _ _).symm

/-- L2, CARRY.  If `m` and `m'` agree modulo `3^(j+1)` then the parent carry of the Ω∞ orbit at index `j` is the
same for both child origins.  The carry reads `X % 3^j`, which the residue modulo `3^(j+1)` already fixes.
LABEL: NEW (L2 of the R3 census). -/
theorem op114_r6_local_carry (s k m m' j : Nat) (hs : 1 ≤ s)
    (h : m % 3^(j+1) = m' % 3^(j+1)) :
    (gstOmega s k m j).parentCarry = (gstOmega s k m' j).parentCarry := by
  rw [op114_r6_parent_carry_eq, op114_r6_parent_carry_eq]
  have hmod : (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^j =
      (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m') % 3^j :=
    op114_r6_residue_lower _ _ _ (op114_r6_affine_residue_local s k m m' (j+1) hs h)
  simp only [gstAffineMulCarry, hmod]

/-! ## §5 L2 in the repository's gate-polynomial vocabulary -/

/-- The gate polynomial reads only the two parent fields of the state.
LABEL: NEW (definitional; `GSTOmegaGatePolynomial` L6939). -/
theorem op114_r6_gate_congr_of_fields (w w' : GSTOmegaState) (hd : w.parentDigit = w'.parentDigit)
    (hC : w.parentCarry = w'.parentCarry) : GSTOmegaGatePolynomial w = GSTOmegaGatePolynomial w' := by
  simp only [GSTOmegaGatePolynomial, hd, hC]

/-- L2, GATE FORM.  Under `m % 3^(j+1) = m' % 3^(j+1)` the gate polynomials of the two orbits at index `j`
coincide.  LABEL: NEW. -/
theorem op114_r6_gate_congr (s k m m' j : Nat) (hs : 1 ≤ s)
    (h : m % 3^(j+1) = m' % 3^(j+1)) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = GSTOmegaGatePolynomial (gstOmega s k m' j) :=
  op114_r6_gate_congr_of_fields _ _ (op114_r6_local_digit s k m m' j hs h)
    (op114_r6_local_carry s k m m' j hs h)

/-- L2, HAPPY-GATE FORM.  "Index `j` is a zero of the Ω∞ gate polynomial" (a Happy-Gate position of the parent,
`GSTOmegaZeroSet` L7009 / `gst_omega_gate_zero_closes_parent` L6973) is a statement about `m % 3^(j+1)`.
LABEL: NEW. -/
theorem op114_r6_gate_zero_congr (s k m m' j : Nat) (hs : 1 ≤ s)
    (h : m % 3^(j+1) = m' % 3^(j+1)) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔ GSTOmegaGatePolynomial (gstOmega s k m' j) = 0 := by
  rw [op114_r6_gate_congr s k m m' j hs h]

/-! ## §6 The residue-cone form: `GSTOmegaBadPrefix s k m L` is a statement about `m % 3^L` -/

/-- Definitional bridge: `GSTOmegaBadPrefix s k m L` (L7161: `∀ j < L, j ∈ GSTOmegaBadSet s k m`, and
`GSTOmegaBadSet` L7013 is `{j | GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0}`) is, by unfolding the set
membership, the statement that the gate polynomial is nonzero at every index below `L`.
LABEL: NEW (definitional; `Iff.rfl`). -/
theorem op114_r6_badPrefix_iff (s k m L : Nat) :
    GSTOmegaBadPrefix s k m L ↔ ∀ j, j < L → GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0 :=
  Iff.rfl

/-- RESIDUE-CONE FORM, congruence.  If `m` and `m'` agree modulo `3^L` then the two Ω∞ orbits are bad at exactly
the same indices below `L`.  LABEL: NEW. -/
theorem op114_r6_badBelow_congr (s k m m' L : Nat) (hs : 1 ≤ s) (h : m % 3^L = m' % 3^L) :
    (∀ j, j < L → GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0) ↔
      (∀ j, j < L → GSTOmegaGatePolynomial (gstOmega s k m' j) ≠ 0) := by
  have key : ∀ (m m' : Nat), m % 3^L = m' % 3^L →
      ∀ j, j < L → GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0 →
        GSTOmegaGatePolynomial (gstOmega s k m' j) ≠ 0 := by
    intro m m' h j hjL hne h0
    have hjres : m % 3^(j+1) = m' % 3^(j+1) := by
      rw [op114_r6_residue_mod m L (j+1) (by omega : j+1 ≤ L), h,
        ← op114_r6_residue_mod m' L (j+1) (by omega : j+1 ≤ L)]
    exact hne ((op114_r6_gate_zero_congr s k m m' j hs hjres).2 h0)
  constructor
  · intro hbad j hjL
    exact key m m' h j hjL (hbad j hjL)
  · intro hbad j hjL
    exact key m' m h.symm j hjL (hbad j hjL)

/-- RESIDUE-CONE FORM in repository vocabulary.  `GSTOmegaBadPrefix s k m L` is a union of residue classes
modulo `3^L`.  LABEL: NEW. -/
theorem op114_r6_badPrefix_congr (s k m m' L : Nat) (hs : 1 ≤ s) (h : m % 3^L = m' % 3^L) :
    GSTOmegaBadPrefix s k m L ↔ GSTOmegaBadPrefix s k m' L := by
  rw [op114_r6_badPrefix_iff, op114_r6_badPrefix_iff,
    op114_r6_badBelow_congr s k m m' L hs h]

/-- RESIDUE-CONE FORM.  "The orbit of `m` is bad at indices `0..L-1`" is a statement about `m % 3^L` alone: it
has a representative `m % 3^L < 3^L` in the terminal exponent cone `GSTNaturalExponentCone L` (L7195).
LABEL: NEW. -/
theorem op114_r6_badPrefix_residual (s k m L : Nat) (hs : 1 ≤ s) :
    GSTOmegaBadPrefix s k m L ↔ GSTOmegaBadPrefix s k (m % 3^L) L :=
  op114_r6_badPrefix_congr s k m (m % 3^L) L hs (Nat.mod_mod m (3^L)).symm

/-- The exit statement "some index below `L` is a zero of the gate polynomial" is likewise about `m % 3^L`
(it is the negation of `m ∈ GSTOmegaBadPrefixSet s k L`, L7166).
LABEL: NEW. -/
theorem op114_r6_escape_residue (s k m L : Nat) (hs : 1 ≤ s) :
    (∃ j, j < L ∧ GSTOmegaGatePolynomial (gstOmega s k m j) = 0) ↔
      ∃ j, j < L ∧ GSTOmegaGatePolynomial (gstOmega s k (m % 3^L) j) = 0 := by
  constructor
  · rintro ⟨j, hjL, h0⟩
    have hjres : m % 3^(j+1) = (m % 3^L) % 3^(j+1) :=
      op114_r6_residue_mod m L (j+1) (by omega : j+1 ≤ L)
    exact ⟨j, hjL, (op114_r6_gate_zero_congr s k m (m % 3^L) j hs hjres).1 h0⟩
  · rintro ⟨j, hjL, h0⟩
    have hjres : (m % 3^L) % 3^(j+1) = m % 3^(j+1) :=
      (op114_r6_residue_mod m L (j+1) (by omega : j+1 ≤ L)).symm
    exact ⟨j, hjL, (op114_r6_gate_zero_congr s k (m % 3^L) m j hs hjres).1 h0⟩

/-! ## §7 Corollary: a first-block Happy cell closes the parent -/

/-- COROLLARY.  A Happy cell of the linear odometer `c s * (1 + 3^k * m)` — digit two with carry `0` (NULL) or
carry `3` (GST+) — at a position `k + j` with `j ≤ s` gives the parent `gstNavigationConstant s (1 + 3^k * m)` a
Navigation witness.  This is the first-block law L1 feeding `gst_omega_gate_zero_closes_parent` (L6973); the
cut-creation theorem L5723 is the instance `j = 0` (there the cell is produced from the child's residue `r`).
LABEL: NEW. -/
theorem op114_r6_first_block_happy_cell_closes_parent (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s)
    (hcell : gstDigit (c s * (1 + 3^k * m)) (k + j) = 2 ∧
      (gstCarry (c s * (1 + 3^k * m)) (k + j) = 0 ∨
        gstCarry (c s * (1 + 3^k * m)) (k + j) = 3)) :
    GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) := by
  apply gst_omega_gate_zero_closes_parent s k m hs
  exact ⟨j, (op114_r6_first_block_gate_zero_iff s k m j hs hj).2 hcell⟩

#print axioms op114_r6_parent_digit_eq
#print axioms op114_r6_parent_carry_eq
#print axioms op114_r6_residue_lower
#print axioms op114_r6_residue_mod
#print axioms op114_r6_nav_const_factored
#print axioms op114_r6_nav_const_linear_residue
#print axioms op114_r6_c_tower_residue
#print axioms op114_r6_first_block_residue
#print axioms op114_r6_first_block_digit
#print axioms op114_r6_first_block_carry
#print axioms op114_r6_first_block_shifted
#print axioms op114_r6_first_block_gate_zero_iff
#print axioms op114_r6_pow_residue_local
#print axioms op114_r6_nav_const_local
#print axioms op114_r6_add_mul_mod_congr
#print axioms op114_r6_affine_residue_local
#print axioms op114_r6_local_digit
#print axioms op114_r6_local_carry
#print axioms op114_r6_gate_congr_of_fields
#print axioms op114_r6_gate_congr
#print axioms op114_r6_gate_zero_congr
#print axioms op114_r6_badPrefix_iff
#print axioms op114_r6_badBelow_congr
#print axioms op114_r6_badPrefix_congr
#print axioms op114_r6_badPrefix_residual
#print axioms op114_r6_escape_residue
#print axioms op114_r6_first_block_happy_cell_closes_parent
