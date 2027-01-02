-- Operation 114, seat N04A (round 4): THE TOWER IN THE 3-ADIC INTEGERS — the Cauchy law of the tower, the limit `C∞`
-- in `ℤ_[3]`, the trits of the limit, the survivor set of the chart as a closed (hence compact) subset of `ℤ_[3]`, and
-- the two sockets as statements about the natural numbers in the survivor sets.  Repository mathematics only: the
-- monolith `ErdosTernary2.lean` (`c` L255, `gstCarry` L4766, `gstDigit` L4769, `gstNavigationConstant` L5102), R6
-- (`op114_r6_c_tower_residue`), B2 (`op114_b2_E`, `op114_b2_digit_shift`), MY49 (`my49_digit3_congr`), N01C
-- (`op114_n01c_ustar_trit`, `op114_n01c_socket`), N03A (`op114_n03a_gate`, `op114_n03a_gateFree`,
-- `op114_n03a_gateFreeB`, `op114_n03a_digitFree`, `op114_n03a_gate_socket`, `op114_n03a_tower_eq_spine`,
-- `op114_n03a_gate_congr`, `op114_n03a_aux_odom_mod`).  BOSS permits Mathlib modules for the swarm: the module
-- `Mathlib.NumberTheory.Padics.ProperSpace` supplies the 3-adic integers `PadicInt 3` (notation `ℤ_[3]`), the
-- completeness and compactness of `ℤ_[3]`, the residue maps `PadicInt.appr` / `PadicInt.toZModPow` below depth `J`,
-- and the characterisation of the norm by divisibility.  Every `ℤ_[3]` statement is about the repository's tower
-- `c` through the coercion of the naturals; the Mathlib lemmas live inside proofs and in the definitional wrappers.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals.
--
-- CONTENTS:
--   §1 THE CAUCHY LAW OF THE TOWER (repository form, no Mathlib): for every depth `J ≥ 1` all tower values `c t`,
--      `t ≥ J`, have the same residue modulo `3^J`; the statement form (`∃ s0`) and the trit stability law;
--   §2 THE SURVIVOR TREE OF NATURALS `Surv J` (the classes `m < 3^J` whose odometer `m * c (J-1)` is gate-free below
--      row `J`): membership, tower-value independence (the tree at depth `J` is computed by every later tower value),
--      the row shift (`3^a x` below row `a + J` is `x` below row `J`), class 0, the digit socket in tree form and its
--      equivalence with the chart socket of N01C;
--   §3 THE TOWER IN `ℤ_[3]`: the tower is Cauchy in the 3-adic norm and converges to `C∞ : ℤ_[3]`; the approximation
--      law (`‖C∞ - c s‖ ≤ 3^-(s+1)`, ideal form); the limit is a unit (`‖C∞‖ = 1`); the residue of the limit and of
--      the limit odometer `n * C∞`; the trits of the limit are the repository's limit trits `op114_n01c_ustar_trit`;
--   §4 THE SURVIVOR SET `S ⊆ ℤ_[3]` (`μ` whose limit odometer is gate-free at every depth from 2 on): `S` is closed,
--      `0 ∈ S`, `S` is compact; membership of a natural in `S` read on the gate-free tree of N03A; THE GATE SOCKET
--      (unproved input) in this vocabulary (`S ∩ ℕ = {0}`) is equivalent to the gate socket `op114_n03a_gate_socket`;
--   §5 THE DIGIT SURVIVOR SET `S_d ⊆ ℤ_[3]`: closed, compact, `0 ∈ S_d`; the digit socket (unproved input) in this
--      vocabulary is equivalent to the chart socket `op114_n01c_socket`.
--
-- DUPLICATE CHECK (scripts/swarm/dupcheck.sh on the newest branch 93be4bf5, 2027-01-02):
--   `PadicInt|padic`, `cauchy|Cauchy`, `zmodPow|toZModPow|ZMod \(3`, `op114_n04a|op114_n4a`:  NO DECLARATION of the
--     branch mentions the 3-adic integers, a Cauchy sequence or a residue map `ℤ_[3] → ZMod (3^J)`; the prefix
--     `op114_n04a_` is free.  Every `ℤ_[3]` statement of §3–§5 is new.
--   `tower`: nearest are ErdosTernary2 `c_tower_stabilizes (s k) (hsk : k + 1 ≤ s) : c s % 3^k = c (k + 1) % 3^k`
--     (L2798) and R6 `op114_r6_c_tower_residue (s k) (hs : 1 ≤ s) : c (s + k) % 3 ^ (s + 1) = c s % 3 ^ (s + 1)`
--     (the modulus is tied to the scale `s`).  `op114_n04a_tower_cauchy` states the Cauchy form — an ARBITRARY depth
--     `J` with the bound `s0 = J`, independent of the starting scale — and its statement form: new (both are proved
--     from the R6 law).  `op114_n04a_tower_tendsto` (convergence in `ℤ_[3]`) is new.
--   `limit|Limit`: B2 `op114_b2_E_limit (j) : op114_b2_E j = (4 ^ (3 ^ (j + 1)) - 1) / 3 ^ (j + 2)` is the closed form
--     of the Nat-level approximation; MY34 `op114_my34_descent_limit` is a descent statement.  Neither defines a limit
--     in `ℤ_[3]`: `op114_n04a_Cinf` and its laws are new.
--   `gateFree|digitFree`: N03A `op114_n03a_gateFree r s` (rows `0..s` of `r * c s`), `op114_n03a_digitFree r s`.
--     `op114_n04a_gfBelow x J` (rows `0..J-1` of a NUMBER) and `op114_n04a_Surv J` are the depth-indexed forms;
--     `op114_n04a_gateFree_iff_gfBelow`, `op114_n04a_gf_class`, `op114_n04a_df_class` are the definitional bridges.
--   `c_increasing` (ErdosTernary2 L2111, one step `c j ≤ c (j+1)`): `op114_n04a_c_mono` iterates it over a distance
--     `k` (`c s ≤ c (s + k)`): new (the general form).  `op114_n04a_c_step` (the residue of the step `J-1 → J` modulo
--     `3^J`) is the one-step law at the depth `J`: new.
--   `op114_b2_E_digits` (B2): `digit3 (E t) q = digit3 (E j) q` for `q < j + 2`.  `op114_n04a_trit_stable` is the same
--     law on the tower (`c (s + 1) = E s`): labelled RESTATEMENT (necessary bridge); it is proved from R6 directly.
--   `op114_b2_digit_shift` (B2): `digit3 (3 ^ j * y) (j + q) = digit3 y q`.  `op114_n04a_digit_shift` is that law on
--     `gstDigit` (RESTATEMENT, bridge); `op114_n04a_carry_shift` (the carry law, new), `op114_n04a_digit_shift_zero`
--     (rows below the shift, new) and the row shifts `op114_n04a_gfBelow_shift` / `op114_n04a_dfBelow_shift` are new.
--     N03D (in pre-check, not on the branch, not imported) has a row-shift statement `op114_n03d_row_shift` for the
--     odometer tree; the statements here are about the numbers `3^a * x` and the survivor sets of `ℤ_[3]`.
--   `socket`: N01C `op114_n01c_socket` (digit socket on the trits of the limit value), N03A `op114_n03a_gate_socket`
--     (gate socket on the gate-free tree).  `op114_n04a_gate_socket_z`, `op114_n04a_digit_socket_z` (the naturals in
--     the survivor sets of `ℤ_[3]`), `op114_n04a_digit_socket_tree` (tree form) are new UNPROVED INPUTS; the
--     equivalences `op114_n04a_gate_socket_z_iff`, `op114_n04a_digit_socket_tree_iff`,
--     `op114_n04a_digit_socket_z_iff` are new theorems.
--   `op114_c4_mr`: C4MinusHalfLaw `op114_c4_mr r = (3^r - 1)/2` (the all-ones word).  The calculation below shows that
--     the alternating path and the all-ones word are NOT in the survivor set (REFUTATION of the brief's claim); no
--     theorem about them is stated.
--
-- CALCULATION (scripts/swarm/calc/N04APadicTowerLaw.py, `python3 -I`, 0 FAILS on 2027-01-02):
--   modular arithmetic `Z m mod 3^L = (64^m mod (9·3^L) − 1)/9`, `c s = Z (3^(s−1)) / 3^(s−1)` (s ≥ 1), checked
--     against the full tower for `s ≤ 6` modulo `3^60`; `c 0..4 = 7, 7, 9709, 222399981598543, 24057640120673299065081231814259802792690247621`;
--   CAUCHY LAW: `c s % 3^J = c t % 3^J` for `1 ≤ J ≤ s ≤ t ≤ 12` (all `J ≤ 9`), and the one-block form
--     `c t % 3^(s+1) = c s % 3^(s+1)` for `1 ≤ s ≤ t ≤ 12`; `c s mod 3^J` for `J = 3`, `s = 0..5`: `7, 7, 16, 16, 16, 16`;
--     for `J = 4`: `7, 7, 70, 16, 16, 16` (the residue is fixed from the scale `J − 1` on);
--   TRIT STABILITY: `digit3 (c s) q = digit3 (c t) q` for `1 ≤ s ≤ t ≤ 12`, `q < s + 1`; the diagonal
--     `digit3 (c s) q = digit3 (c q) q` for `q < s ≤ 11`, `q < 40`;
--   THE FIRST 40 TRITS OF THE LIMIT (`trit q = digit3 (c q) q = digit3 (E q) q = op114_n01c_ustar_trit q`):
--     1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2, 1, 0, 1, 1, 2, 1, 0, 0, 0, 1, 2, 0, 0, 1, 2, 0, 1, 0, 0, 0, 2, 1, 2, 0, 1, 1, 2, 1
--     (the brief's 35 entries and N01C's list); `digit3 (c s) q = trit q` for `q ≤ s ≤ 11`, `q < 40`;
--   THE LIMIT ODOMETER: `C∞ mod 3^J = c t mod 3^J` for every `t ≥ J − 1` (`J ≤ 10`); `n · C∞ = n · c (J−1)` mod `3^J`
--     for `n < 3^6`, `J ≤ 8`; tower-value independence `m · c t` gate-free below row `J` ⟺ `m · c (J−1)` gate-free
--     below row `J` (`J ≤ 8`, `t ≥ J − 1`, `m < 3^6`);
--   SURVIVOR TREE `|Surv J|`, `J = 1..8`: 2, 5, 12, 30, 74, 184, 456, 1132 (N03A's counts at scales `0..7`);
--     `Surv 1 = {0, 1}` (mod 3), `Surv 2 = {0, 1, 3, 4, 7}` (mod 9), `Surv 3 = {0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 25}`
--     (mod 27); prefix law `m ∈ Surv K → m mod 3^J ∈ Surv J` (`J < K ≤ 7`); class 0 survives every depth;
--   ROW SHIFT: `3^a x` gate-free below row `a + J` ⟺ `x` gate-free below row `J` (`a ≤ 3`, `J ≤ 7`); digit and carry
--     at row `a + p` of `3^a x` equal those at row `p` of `x` (`a ≤ 3`, `p < 6`); on the tree `(3 r)` gate-free at
--     scale `s + 1` ⟺ `r` gate-free at scale `s` (`s ≤ 7`, `r < 3^6`);
--   THE NATURALS IN THE SURVIVOR SET through depth 9 below `3^6`: 94 numbers, the 61 long units 7, 28, 52, 58, 70, 97,
--     100, 109, 133, 139, 151, 163, 166, 178, 208, 220, 235, 238, 265, 271, 286, 298, 301, 313, 328, 346, 355, 367,
--     370, 376, 394, 397, 403, 406, 436, 457, 466, 514, 529, 541, 544, 556, 565, 568, 574, 583, 610, 613, 622, 625, 637,
--     649, 655, 664, 667, 670, 679, 691, 700, 706, 724 and 33 of their multiples by 3; `3 n ∈ S` through depth 9
--     ⟺ `n ∈ S` through depth 8` (`n < 3^5`); first scale with a first-block gate among the units `u < 3^6`:
--     1: 243, 2: 54, 3: 27, 4: 30, 5: 22, 6: 20, 7: 17, 8: 12, none up to 8: 61 (N03A's statistics);
--   REFUTATION RECORDED: the brief claims the alternating path `Σ 3^(2i)` lies in the survivor set.  It does not: the
--     class `1 + 9 = 10` of the path has a gate cell at scale 2 (row 2); the alternating word `S_j = 1 + 9 + … + 9^(j−1)`
--     is gate-free at scale 1 only (first gate at scale 2, row 2) for `j ≥ 2`, and the all-ones word `mr r = (3^r − 1)/2`
--     is gate-free at scales 1–3 for `r ≤ 2` (first gate at scale 4, row 4) and at scale 1 only for `r ≥ 3`.  The
--     survivor set is nonempty through `0` only (`op114_n04a_zero_mem_S`);
--   DIGIT SOCKET in tree form: for the 162 units `u < 3^5` the first scale with a digit two in the first block is at
--     most `Q(u) + 1` (`Q(u)` the first socket trit of N01C); histogram of `Q(u)`: 0: 81, 1: 27, 2: 18, 3: 12, 4: 8,
--     5: 5, 6: 5, 7: 3, 8: 1, 14: 1, 16: 1 (maximal 16) — the digit socket holds on this range.
--
-- THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination`, L7058) and the target stay
-- unproved.  The gate socket (`op114_n03a_gate_socket`, here `op114_n04a_gate_socket_z`) and the digit socket
-- (`op114_n01c_socket`, here `op114_n04a_digit_socket_z` / `op114_n04a_digit_socket_tree`) are UNPROVED INPUTS, stated
-- as definitions of `Prop` and never proved; the theorems of §4–§5 only translate them into the vocabulary of the
-- survivor sets of `ℤ_[3]` and prove that the survivor sets are closed and compact.  What is proved: the tower
-- converges in `ℤ_[3]`, its limit is a unit with the repository's limit trits, and the sockets are exactly the
-- statements that the survivor sets contain no natural number but zero.
import ErdosTernary2
import B2SpineLaw
import R6OdometerLocalityLaw
import MY49QuietTilingLaw
import N01CSocketLaw
import N03AGateTreeLaw
import Mathlib.NumberTheory.Padics.ProperSpace

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## §1 The Cauchy law of the tower (repository form) -/

/-- A residue is lowered from the modulus `3^(J+1)` to the modulus `3^J`. -/
-- LABEL: NEW (arithmetic)
theorem op114_n04a_aux_mod_lower (X J : Nat) : X % 3 ^ (J + 1) % 3 ^ J = X % 3 ^ J :=
  Nat.mod_mod_of_dvd X (Nat.pow_dvd_pow 3 (by omega : J ≤ J + 1))

/-- THE CAUCHY LAW OF THE TOWER (repository form).  For every depth `J ≥ 1` the tower values `c t` with `t ≥ J` all
have the same residue modulo `3^J`: the modulus is independent of the starting scale. -/
-- LABEL: NEW (the Cauchy form of R6 `op114_r6_c_tower_residue`: there the modulus `3^(s+1)` is tied to the scale `s`;
-- here the modulus `3^J` is arbitrary and the bound is `s0 = J`)
theorem op114_n04a_tower_cauchy (J : Nat) (hJ : 1 ≤ J) (s t : Nat) (hs : J ≤ s) (hst : s ≤ t) :
    c s % 3 ^ J = c t % 3 ^ J := by
  have key : ∀ u : Nat, J ≤ u → c u % 3 ^ J = c J % 3 ^ J := by
    intro u hu
    obtain ⟨k, hk⟩ : ∃ k : Nat, u = J + k := ⟨u - J, by omega⟩
    have hres := op114_r6_c_tower_residue J k hJ
    rw [hk]
    calc c (J + k) % 3 ^ J = c (J + k) % 3 ^ (J + 1) % 3 ^ J := (op114_n04a_aux_mod_lower _ J).symm
      _ = c J % 3 ^ (J + 1) % 3 ^ J := by rw [hres]
      _ = c J % 3 ^ J := op114_n04a_aux_mod_lower _ J
  rw [key s hs, key t (by omega)]

/-- THE TOWER IS A CAUCHY SEQUENCE (statement form): for every depth `J ≥ 1` there is a scale `s0` from which all
tower values agree modulo `3^J`. -/
-- LABEL: NEW (op114_n04a_tower_cauchy with `s0 = J`)
theorem op114_n04a_tower_cauchy_exists (J : Nat) (hJ : 1 ≤ J) :
    ∃ s0 : Nat, ∀ s t : Nat, s0 ≤ s → s0 ≤ t → c s % 3 ^ J = c t % 3 ^ J :=
  ⟨J, fun s t hs ht =>
    (op114_n04a_tower_cauchy J hJ J s (Nat.le_refl J) hs).symm.trans
      (op114_n04a_tower_cauchy J hJ J t (Nat.le_refl J) ht)⟩

/-- TRIT STABILITY OF THE TOWER: for `1 ≤ s ≤ t` and `q < s + 1`, trit `q` of `c s` is trit `q` of `c t`. -/
-- LABEL: RESTATEMENT of B2 `op114_b2_E_digits` through `op114_n03a_tower_eq_spine` (necessary bridge of the trits
-- of the limit; proved here from R6's residue law and the digit congruence of MY49)
theorem op114_n04a_trit_stable (q s t : Nat) (hs : 1 ≤ s) (hst : s ≤ t) (hq : q < s + 1) :
    digit3 (c s) q = digit3 (c t) q := by
  have h := op114_r6_c_tower_residue s (t - s) hs
  rw [show s + (t - s) = t from by omega] at h
  exact (my49_digit3_congr (c t) (c s) (s + 1) q h hq).symm

/-- A residue congruence is lowered from the modulus `3^J` to the modulus `3^(p+1)` (`p < J`). -/
-- LABEL: NEW (arithmetic; depth-indexed form of N03A `op114_n03a_aux_residue_lower`)
theorem op114_n04a_aux_residue_lower (X Y J p : Nat) (hp : p < J) (h : X % 3 ^ J = Y % 3 ^ J) :
    X % 3 ^ (p + 1) = Y % 3 ^ (p + 1) := by
  have hdvd : 3 ^ (p + 1) ∣ 3 ^ J := Nat.pow_dvd_pow 3 (by omega : p + 1 ≤ J)
  rw [← Nat.mod_mod_of_dvd X hdvd, ← Nat.mod_mod_of_dvd Y hdvd, h]

/-- The odometer of a class at two scales: `m * c t ≡ m * c s (mod 3^(s+1))` for `t ≥ s ≥ 1`. -/
-- LABEL: NEW (R6 `op114_r6_c_tower_residue` multiplied by the class)
theorem op114_n04a_aux_odom_stable (m s t : Nat) (hs : 1 ≤ s) (hst : s ≤ t) :
    m * c t % 3 ^ (s + 1) = m * c s % 3 ^ (s + 1) := by
  have h := op114_r6_c_tower_residue s (t - s) hs
  rw [show s + (t - s) = t from by omega] at h
  rw [Nat.mul_mod m (c t), Nat.mul_mod m (c s), h]

/-- THE TOWER IS NONDECREASING ALONG A DISTANCE: `c s ≤ c (s + k)` for `s ≥ 1` (the iterated form of the monolith's
one-step law `c_increasing`, L2111). -/
-- LABEL: NEW (the iterated form of `c_increasing` L2111: a distance `k` instead of one step)
theorem op114_n04a_c_mono (s k : Nat) (hs : 1 ≤ s) : c s ≤ c (s + k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h := c_increasing (s + k) (by omega)
    have hidx : s + k + 1 = s + (k + 1) := by omega
    rw [hidx] at h
    exact le_trans ih h

/-- ONE STEP DOWN: `c J ≡ c (J-1)` modulo `3^J` for `J ≥ 1`. -/
-- LABEL: NEW (R6 `op114_r6_c_tower_residue` at the step `J-1 → J`; the kernel numerals at `J = 1`)
theorem op114_n04a_c_step (J : Nat) (hJ : 1 ≤ J) : c J % 3 ^ J = c (J - 1) % 3 ^ J := by
  rcases Nat.lt_or_ge J 2 with hlt | hge
  · have hJ1 : J = 1 := by omega
    subst hJ1
    rfl
  · have h := op114_r6_c_tower_residue (J - 1) 1 (by omega)
    rw [show J - 1 + 1 = J from by omega] at h
    exact h

/-! ## §2 The survivor tree of naturals -/

/-- GATE-FREE BELOW ROW `J`: the number `x` has no gate cell (N03A `op114_n03a_gate`) at rows `0..J-1`. -/
-- LABEL: NEW (definitional; the depth-indexed form of N03A's `op114_n03a_gateFree`)
def op114_n04a_gfBelow (x J : Nat) : Prop := ∀ p < J, ¬ op114_n03a_gate x p

/-- DIGIT-FREE BELOW ROW `J`: the number `x` has no digit two at rows `0..J-1`. -/
-- LABEL: NEW (definitional; the depth-indexed form of N03A's `op114_n03a_digitFree`)
def op114_n04a_dfBelow (x J : Nat) : Prop := ∀ p < J, gstDigit x p ≠ 2

/-- The depth form of a gate-free class: the class `r` is gate-free at scale `s` exactly when its odometer is
gate-free below row `s + 1`. -/
-- LABEL: NEW (definitional bridge)
theorem op114_n04a_gateFree_iff_gfBelow (r s : Nat) :
    op114_n03a_gateFree r s ↔ op114_n04a_gfBelow (r * c s) (s + 1) := by
  constructor <;> intro h p hp hgate
  · exact h p (by omega) hgate
  · exact h p (by omega) hgate

/-- THE SURVIVOR TREE at depth `J`: the classes `m < 3^J` whose odometer `m * c (J-1)` is gate-free below row `J`
(at depth `J = s + 1` this is N03A's class list `op114_n03a_classes s`). -/
-- LABEL: NEW (definitional)
def op114_n04a_Surv (J : Nat) : Finset Nat :=
  (Finset.range (3 ^ J)).filter (fun m => op114_n03a_gateFreeB m (J - 1))

/-- Membership in the survivor tree at depth `J ≥ 1`. -/
-- LABEL: NEW (N03A `op114_n03a_gateFreeB_iff` + the depth form)
theorem op114_n04a_mem_Surv {J : Nat} (hJ : 1 ≤ J) (m : Nat) :
    m ∈ op114_n04a_Surv J ↔ m < 3 ^ J ∧ op114_n04a_gfBelow (m * c (J - 1)) J := by
  unfold op114_n04a_Surv
  constructor
  · intro h
    have h' := Finset.mem_filter.1 h
    refine ⟨Finset.mem_range.1 h'.1, ?_⟩
    have hgf := (op114_n03a_gateFreeB_iff m (J - 1)).1 h'.2
    have hb := (op114_n04a_gateFree_iff_gfBelow m (J - 1)).1 hgf
    rw [Nat.sub_add_cancel hJ] at hb
    exact hb
  · intro h
    have hb : op114_n04a_gfBelow (m * c (J - 1)) (J - 1 + 1) := by
      rw [Nat.sub_add_cancel hJ]; exact h.2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, (op114_n03a_gateFreeB_iff m (J - 1)).2 ?_⟩
    exact (op114_n04a_gateFree_iff_gfBelow m (J - 1)).2 hb

/-- CLASS ZERO SURVIVES EVERY DEPTH. -/
-- LABEL: NEW (kernel numerals: the odometer of class 0 has digit 0 at every row)
theorem op114_n04a_zero_mem_Surv (J : Nat) (hJ : 1 ≤ J) : 0 ∈ op114_n04a_Surv J := by
  refine (op114_n04a_mem_Surv hJ 0).2 ⟨Nat.pow_pos (by decide : 0 < 3), ?_⟩
  intro p hp hgate
  have hd : gstDigit (0 * c (J - 1)) p = 0 := by
    unfold gstDigit
    simp
  have h2 := hgate.1
  rw [hd] at h2
  exact (by decide : (0 : Nat) ≠ 2) h2

/-- GATE-FREENESS BELOW A DEPTH IS A PROPERTY OF THE RESIDUE: numbers congruent modulo `3^J` have the same gate
cells at rows `0..J-1`. -/
-- LABEL: NEW (N03A `op114_n03a_gate_congr` at every row below the depth)
theorem op114_n04a_gfBelow_congr (x y J : Nat) (h : x % 3 ^ J = y % 3 ^ J) :
    op114_n04a_gfBelow x J ↔ op114_n04a_gfBelow y J := by
  have hc : ∀ p < J, op114_n03a_gate x p ↔ op114_n03a_gate y p := fun p hp =>
    op114_n03a_gate_congr x y p (op114_n04a_aux_residue_lower x y J p hp h)
  constructor <;> intro hf p hp hgate
  · exact hf p hp ((hc p hp).2 hgate)
  · exact hf p hp ((hc p hp).1 hgate)

/-- DIGIT-FREENESS BELOW A DEPTH IS A PROPERTY OF THE RESIDUE. -/
-- LABEL: NEW (MY49 `my49_digit3_congr` at every row below the depth)
theorem op114_n04a_dfBelow_congr (x y J : Nat) (h : x % 3 ^ J = y % 3 ^ J) :
    op114_n04a_dfBelow x J ↔ op114_n04a_dfBelow y J := by
  constructor <;> intro hf p hp hd
  · exact hf p hp ((my49_digit3_congr x y J p h hp).trans hd)
  · exact hf p hp ((my49_digit3_congr y x J p h.symm hp).trans hd)

/-- TOWER-VALUE INDEPENDENCE OF THE SURVIVOR TREE: for `t ≥ J - 1` the odometer `m * c t` is gate-free below row `J`
exactly when `m * c (J-1)` is — the survivor tree at depth `J` is computed by every later tower value. -/
-- LABEL: NEW (op114_n04a_gfBelow_congr + the Cauchy law + the one-step law)
theorem op114_n04a_surv_tower_value (J t m : Nat) (hJ : 1 ≤ J) (ht : J - 1 ≤ t) :
    op114_n04a_gfBelow (m * c t) J ↔ op114_n04a_gfBelow (m * c (J - 1)) J := by
  have hres : c t % 3 ^ J = c (J - 1) % 3 ^ J := by
    rcases Nat.lt_or_ge t J with hlt | hge
    · rw [show t = J - 1 from by omega]
    · exact (op114_n04a_tower_cauchy J hJ J t (Nat.le_refl J) hge).symm.trans (op114_n04a_c_step J hJ)
  apply op114_n04a_gfBelow_congr
  rw [Nat.mul_mod m (c t), Nat.mul_mod m (c (J - 1)), hres]

/-- TOWER-VALUE INDEPENDENCE FOR THE DIGIT TREE. -/
-- LABEL: NEW (op114_n04a_dfBelow_congr + the Cauchy law + the one-step law)
theorem op114_n04a_df_tower_value (J t m : Nat) (hJ : 1 ≤ J) (ht : J - 1 ≤ t) :
    op114_n04a_dfBelow (m * c t) J ↔ op114_n04a_dfBelow (m * c (J - 1)) J := by
  have hres : c t % 3 ^ J = c (J - 1) % 3 ^ J := by
    rcases Nat.lt_or_ge t J with hlt | hge
    · rw [show t = J - 1 from by omega]
    · exact (op114_n04a_tower_cauchy J hJ J t (Nat.le_refl J) hge).symm.trans (op114_n04a_c_step J hJ)
  apply op114_n04a_dfBelow_congr
  rw [Nat.mul_mod m (c t), Nat.mul_mod m (c (J - 1)), hres]

/-- DIGIT SHIFT BY A POWER OF THREE: trit `a + p` of `3^a * x` is trit `p` of `x` (B2's digit shift on `gstDigit`). -/
-- LABEL: RESTATEMENT of B2 `op114_b2_digit_shift` on `gstDigit` (necessary bridge of the row shift)
theorem op114_n04a_digit_shift (a p x : Nat) : gstDigit (3 ^ a * x) (a + p) = gstDigit x p :=
  op114_b2_digit_shift a p x

/-- CARRY SHIFT BY A POWER OF THREE: the carry at row `a + p` of `3^a * x` is the carry at row `p` of `x`. -/
-- LABEL: NEW (the repository's carry `gstCarry` under the shift; the companion of B2's digit shift)
theorem op114_n04a_carry_shift (a p x : Nat) : gstCarry (3 ^ a * x) (a + p) = gstCarry x p := by
  unfold gstCarry
  rw [Nat.pow_add, Nat.mul_mod_mul_left]
  have hcomm : 4 * (3 ^ a * (x % 3 ^ p)) = 3 ^ a * (4 * (x % 3 ^ p)) := by ring
  rw [hcomm, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide : 0 < 3))]

/-- The rows below `a` of `3^a * x` have digit zero. -/
-- LABEL: NEW (digit shift + kernel arithmetic)
theorem op114_n04a_digit_shift_zero (a p x : Nat) (hp : p < a) : gstDigit (3 ^ a * x) p = 0 := by
  have hpow : 3 ^ a = 3 ^ p * 3 ^ (a - p) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow, Nat.mul_assoc]
  have h := op114_n04a_digit_shift p 0 (3 ^ (a - p) * x)
  rw [Nat.add_zero] at h
  rw [h]
  unfold gstDigit
  rw [Nat.pow_zero, Nat.div_one]
  obtain ⟨k, hk⟩ : ∃ k : Nat, a - p = k + 1 := ⟨a - p - 1, by omega⟩
  rw [hk, Nat.pow_succ]
  have hcomm : 3 ^ k * 3 * x = 3 * (3 ^ k * x) := by ring
  rw [hcomm]
  exact Nat.mul_mod_right _ _

/-- ROW SHIFT: `3^a * x` is gate-free below row `a + J` exactly when `x` is gate-free below row `J`. -/
-- LABEL: NEW (digit shift + carry shift + the zero rows below the shift)
theorem op114_n04a_gfBelow_shift (a J x : Nat) :
    op114_n04a_gfBelow (3 ^ a * x) (a + J) ↔ op114_n04a_gfBelow x J := by
  have hc : ∀ p < J, op114_n03a_gate (3 ^ a * x) (a + p) ↔ op114_n03a_gate x p := by
    intro p hp
    unfold op114_n03a_gate
    rw [op114_n04a_digit_shift, op114_n04a_carry_shift]
  constructor
  · intro h p hp hgate
    exact h (a + p) (by omega) ((hc p hp).2 hgate)
  · intro h p hp hgate
    rcases Nat.lt_or_ge p a with hpa | hap
    · exfalso
      have hd := op114_n04a_digit_shift_zero a p x hpa
      have h2 := hgate.1
      rw [hd] at h2
      exact (by decide : (0 : Nat) ≠ 2) h2
    · obtain ⟨q, hq⟩ : ∃ q : Nat, p = a + q := ⟨p - a, by omega⟩
      subst hq
      exact h q (by omega) ((hc q (by omega)).1 hgate)

/-- ROW SHIFT FOR THE DIGIT TREE. -/
-- LABEL: NEW (digit shift + the zero rows below the shift)
theorem op114_n04a_dfBelow_shift (a J x : Nat) :
    op114_n04a_dfBelow (3 ^ a * x) (a + J) ↔ op114_n04a_dfBelow x J := by
  constructor
  · intro h p hp hd
    exact h (a + p) (by omega) ((op114_n04a_digit_shift a p x).trans hd)
  · intro h p hp hd
    rcases Nat.lt_or_ge p a with hpa | hap
    · rw [op114_n04a_digit_shift_zero a p x hpa] at hd
      exact (by decide : (0 : Nat) ≠ 2) hd
    · obtain ⟨q, hq⟩ : ∃ q : Nat, p = a + q := ⟨p - a, by omega⟩
      subst hq
      exact h q (by omega) ((op114_n04a_digit_shift a q x).symm.trans hd)

/-- A CLASS READ ON ITS ODOMETER: for every `s`, the class `u mod 3^(s+1)` is gate-free at scale `s` exactly when the
odometer `u * c s` is gate-free below row `s + 1`. -/
-- LABEL: NEW (N03A `op114_n03a_aux_odom_mod` + the residue law of gate-freeness below a depth)
theorem op114_n04a_gf_class (u s : Nat) :
    op114_n03a_gateFree (u % 3 ^ (s + 1)) s ↔ op114_n04a_gfBelow (u * c s) (s + 1) := by
  rw [op114_n04a_gateFree_iff_gfBelow]
  apply op114_n04a_gfBelow_congr
  exact op114_n03a_aux_odom_mod u s

/-- A CLASS READ ON ITS ODOMETER (digit tree). -/
-- LABEL: NEW (N03A `op114_n03a_aux_odom_mod` + the residue law of digit-freeness below a depth)
theorem op114_n04a_df_class (u s : Nat) :
    op114_n03a_digitFree (u % 3 ^ (s + 1)) s ↔ op114_n04a_dfBelow (u * c s) (s + 1) := by
  constructor
  · intro h p hp hd
    exact h p (by omega)
      ((my49_digit3_congr (u % 3 ^ (s + 1) * c s) (u * c s) (s + 1) p (op114_n03a_aux_odom_mod u s)
        (by omega)).trans hd)
  · intro h p hp hd
    exact h p (by omega)
      ((my49_digit3_congr (u * c s) (u % 3 ^ (s + 1) * c s) (s + 1) p (op114_n03a_aux_odom_mod u s).symm
        (by omega)).trans hd)

/-- Every natural number that is not zero is a power of three times a unit. -/
-- LABEL: NEW (arithmetic; strong induction)
theorem op114_n04a_aux_unit_decomp (n : Nat) (hn : n ≠ 0) :
    ∃ a u : Nat, n = 3 ^ a * u ∧ 1 ≤ u ∧ u % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h3 : 3 ∣ n
    · obtain ⟨m, hm⟩ := h3
      have hm0 : m ≠ 0 := by
        intro h0
        omega
      have hmn : m < n := by
        have : 1 ≤ m := Nat.pos_of_ne_zero hm0
        omega
      obtain ⟨b, u, hb, hu1, hu3⟩ := ih m hmn hm0
      refine ⟨b + 1, u, ?_, hu1, hu3⟩
      calc n = 3 * m := hm
        _ = 3 * (3 ^ b * u) := by rw [hb]
        _ = 3 ^ (b + 1) * u := by rw [Nat.pow_succ]; ring
    · exact ⟨0, n, by simp, by omega, fun hmod => h3 (Nat.dvd_of_mod_eq_zero hmod)⟩

/-- The trit of the odometer of a unit at a row of the first block is read at the scale of the row: for `p ≤ s`,
`1 ≤ s`, trit `p` of `u * c s` is trit `p` of `u * c (p+1)`. -/
-- LABEL: NEW (R6's residue law at the scale `p + 1` and at the scale `s`)
theorem op114_n04a_trit_at_own_scale (u s p : Nat) (hs : 1 ≤ s) (hp : p ≤ s) :
    digit3 (u * c (p + 1)) p = digit3 (u * c s) p := by
  rcases Nat.lt_or_ge p s with hlt | hge
  · have h := op114_n04a_aux_odom_stable u (p + 1) s (by omega) (by omega)
    exact (my49_digit3_congr (u * c s) (u * c (p + 1)) (p + 1 + 1) p h (by omega)).symm
  · have hpe : p = s := by omega
    rw [hpe]
    exact my49_digit3_congr (u * c (s + 1)) (u * c s) (s + 1) s
      (op114_n04a_aux_odom_stable u s (s + 1) hs (by omega)) (by omega)

/-- THE DIGIT SOCKET IN TREE FORM (unproved input, never proved here): every unit leaves the digit-free tree of
N03A — some scale `s ≥ 1` has a digit two in the first block of its class. -/
-- LABEL: NEW (statement only; NOT proved)
def op114_n04a_digit_socket_tree : Prop :=
  ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 → ∃ s : Nat, 1 ≤ s ∧ ¬ op114_n03a_digitFree (u % 3 ^ (s + 1)) s

/-- THE DIGIT SOCKET IN TREE FORM IS THE CHART SOCKET OF N01C. -/
-- LABEL: NEW (op114_n04a_trit_at_own_scale + N03A `op114_n03a_tower_eq_spine` + N03A `op114_n03a_aux_odom_mod`)
theorem op114_n04a_digit_socket_tree_iff : op114_n04a_digit_socket_tree ↔ op114_n01c_socket := by
  constructor
  · intro h u hu1 hu3
    obtain ⟨s, hs, hnd⟩ := h u hu1 hu3
    have hex : ∃ p ≤ s, gstDigit (u % 3 ^ (s + 1) * c s) p = 2 := by
      by_contra hcon
      apply hnd
      intro p hp hd
      exact hcon ⟨p, hp, hd⟩
    obtain ⟨p, hp, hd⟩ := hex
    refine ⟨p, ?_⟩
    have h2 : digit3 (u * c s) p = digit3 (u % 3 ^ (s + 1) * c s) p :=
      my49_digit3_congr _ _ (s + 1) p (op114_n03a_aux_odom_mod u s).symm (by omega)
    rw [← op114_n03a_tower_eq_spine]
    exact (op114_n04a_trit_at_own_scale u s p hs hp).trans (h2.trans hd)
  · intro h u hu1 hu3
    obtain ⟨q, hq⟩ := h u hu1 hu3
    refine ⟨q + 1, by omega, ?_⟩
    intro hdf
    have hd : gstDigit (u % 3 ^ (q + 1 + 1) * c (q + 1)) q = 2 := by
      have hd' : digit3 (u % 3 ^ (q + 1 + 1) * c (q + 1)) q = 2 := by
        have h2 : digit3 (u % 3 ^ (q + 1 + 1) * c (q + 1)) q = digit3 (u * c (q + 1)) q :=
          my49_digit3_congr _ _ (q + 1 + 1) q (op114_n03a_aux_odom_mod u (q + 1)) (by omega)
        rw [h2, op114_n03a_tower_eq_spine]
        exact hq
      exact hd'
    exact hdf q (by omega) hd

/-! ## §3 The tower in the 3-adic integers `ℤ_[3]` -/

/-- THE TOWER IS CAUCHY IN THE 3-ADIC NORM: for `1 ≤ s ≤ t`, `‖c t − c s‖ ≤ 3^−(s+1)`. -/
-- LABEL: NEW (R6's residue law through `PadicInt.norm_int_le_pow_iff_dvd`)
theorem op114_n04a_tower_norm (s t : Nat) (hs : 1 ≤ s) (hst : s ≤ t) :
    ‖((c t : ℕ) : ℤ_[3]) - ((c s : ℕ) : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := by
  have hres := op114_r6_c_tower_residue s (t - s) hs
  rw [show s + (t - s) = t from by omega] at hres
  have hnat : 3 ^ (s + 1) ∣ c t - c s :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hres)
  obtain ⟨d, hd⟩ := hnat
  have hct : c s ≤ c t := by
    obtain ⟨k, hk⟩ : ∃ k : Nat, t = s + k := ⟨t - s, by omega⟩
    rw [hk]
    exact op114_n04a_c_mono s k hs
  have hmem : ((c t - c s : ℕ) : ℤ_[3]) ∈ (Ideal.span {((3 : ℕ) : ℤ_[3]) ^ (s + 1)} : Ideal ℤ_[3]) := by
    rw [hd, Nat.cast_mul, Nat.cast_pow]
    exact Ideal.mem_span_singleton'.2 ⟨((d : ℕ) : ℤ_[3]), by ring⟩
  have hn : ‖((c t - c s : ℕ) : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ (s + 1)).1 hmem
  rw [← Nat.cast_sub hct]
  exact hn

/-- THE TOWER CONVERGES IN `ℤ_[3]`: the sequence of the tower values is Cauchy in the 3-adic norm, and `ℤ_[3]` is
complete. -/
-- LABEL: NEW (Mathlib `cauchySeq_tendsto_of_complete`, `PadicInt.completeSpace`; repository input `op114_n04a_tower_norm`)
theorem op114_n04a_tower_tendsto :
    ∃ C : ℤ_[3], Filter.Tendsto (fun s : ℕ => ((c s : ℕ) : ℤ_[3])) Filter.atTop (nhds C) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.uniformity_basis_dist.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt 3 hε
  refine ⟨k + 1, ?_⟩
  intro m hm n hn
  show dist ((c m : ℕ) : ℤ_[3]) ((c n : ℕ) : ℤ_[3]) < ε
  rcases le_total m n with hmn | hnm
  · calc dist ((c m : ℕ) : ℤ_[3]) ((c n : ℕ) : ℤ_[3]) =
          ‖((c m : ℕ) : ℤ_[3]) - ((c n : ℕ) : ℤ_[3])‖ := dist_eq_norm _ _
      _ = ‖((c n : ℕ) : ℤ_[3]) - ((c m : ℕ) : ℤ_[3])‖ := norm_sub_rev _ _
      _ ≤ (3 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := op114_n04a_tower_norm m n (by omega) hmn
      _ ≤ (3 : ℝ) ^ (-((k : ℕ) : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
      _ < ε := hk
  · calc dist ((c m : ℕ) : ℤ_[3]) ((c n : ℕ) : ℤ_[3]) =
          ‖((c n : ℕ) : ℤ_[3]) - ((c m : ℕ) : ℤ_[3])‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := op114_n04a_tower_norm n m (by omega) hnm
      _ ≤ (3 : ℝ) ^ (-((k : ℕ) : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
      _ < ε := hk

/-- THE LIMIT OF THE TOWER in the 3-adic integers. -/
-- LABEL: NEW (definitional: the limit whose existence is `op114_n04a_tower_tendsto`)
noncomputable def op114_n04a_Cinf : ℤ_[3] := Classical.choose op114_n04a_tower_tendsto

/-- The limit is the limit: the tower tends to `C∞` in `ℤ_[3]`. -/
-- LABEL: NEW (Classical.choose_spec)
theorem op114_n04a_Cinf_spec :
    Filter.Tendsto (fun s : ℕ => ((c s : ℕ) : ℤ_[3])) Filter.atTop (nhds op114_n04a_Cinf) :=
  Classical.choose_spec op114_n04a_tower_tendsto

/-- THE APPROXIMATION LAW: for `s ≥ 1` the limit is `3^(s+1)`-close to the tower value `c s`. -/
-- LABEL: NEW (the limit lands in every closed ball that contains a tail of the tower; the ultrametric max law)
theorem op114_n04a_Cinf_approx (s : Nat) (hs : 1 ≤ s) :
    ‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := by
  by_contra hcon
  have hlt : (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) < ‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ := lt_of_not_ge hcon
  have hR : 0 < (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num : (0 : ℝ) < 3) _
  have hεpos : 0 < ‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ - (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := sub_pos.2 hlt
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 op114_n04a_Cinf_spec) _ hεpos
  have h1 : dist ((c (max N s) : ℕ) : ℤ_[3]) op114_n04a_Cinf <
      ‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ - (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) :=
    hN (max N s) (le_max_left N s)
  have hns : s ≤ max N s := le_max_right N s
  have h2 : ‖((c (max N s) : ℕ) : ℤ_[3]) - ((c s : ℕ) : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) :=
    op114_n04a_tower_norm s (max N s) hs hns
  have h3 : ‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ ≤
      max ‖op114_n04a_Cinf - ((c (max N s) : ℕ) : ℤ_[3])‖ ‖((c (max N s) : ℕ) : ℤ_[3]) - ((c s : ℕ) : ℤ_[3])‖ := by
    have h := PadicInt.nonarchimedean (op114_n04a_Cinf - ((c (max N s) : ℕ) : ℤ_[3]))
      (((c (max N s) : ℕ) : ℤ_[3]) - ((c s : ℕ) : ℤ_[3]))
    simpa only [sub_add_sub_cancel] using h
  have h1' : ‖op114_n04a_Cinf - ((c (max N s) : ℕ) : ℤ_[3])‖ <
      ‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ - (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact h1
  have hmax : ‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ ≤
      max (‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ - (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ))) (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) :=
    h3.trans (max_le_max h1'.le h2)
  have hmaxlt : max (‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ - (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ))) (3 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) <
      ‖op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3])‖ := max_lt (sub_lt_self _ hR) hlt
  linarith

/-- THE APPROXIMATION LAW in ideal form: `C∞ − c s` lies in the ideal generated by `3^(s+1)`. -/
-- LABEL: NEW (op114_n04a_Cinf_approx + Mathlib `PadicInt.norm_le_pow_iff_mem_span_pow`)
theorem op114_n04a_Cinf_mem_span (s : Nat) (hs : 1 ≤ s) :
    op114_n04a_Cinf - ((c s : ℕ) : ℤ_[3]) ∈ (Ideal.span {(3 : ℤ_[3]) ^ (s + 1)} : Ideal ℤ_[3]) :=
  (PadicInt.norm_le_pow_iff_mem_span_pow _ (s + 1)).1 (op114_n04a_Cinf_approx s hs)

/-- THE LIMIT IS A UNIT: `‖C∞‖ = 1` (the limit is `1` modulo `3`: `C∞ ≡ c 1 = 7`). -/
-- LABEL: NEW (op114_n04a_Cinf_approx at `s = 1` + the ultrametric max law `PadicInt.norm_add_eq_max_of_ne`)
theorem op114_n04a_Cinf_norm_one : ‖op114_n04a_Cinf‖ = 1 := by
  have h7 : ‖((7 : ℕ) : ℤ_[3])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 3 7)
  have hc1 : ((c 1 : ℕ) : ℤ_[3]) = ((7 : ℕ) : ℤ_[3]) := rfl
  have h1 : ‖op114_n04a_Cinf - ((c 1 : ℕ) : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-((1 + 1 : ℕ) : ℤ)) :=
    op114_n04a_Cinf_approx 1 (by omega)
  have h1' : ‖op114_n04a_Cinf - ((c 1 : ℕ) : ℤ_[3])‖ < (3 : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
    have h := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ _).1 h1
    have hexp : (-((1 + 1 : ℕ) : ℤ)) + 1 = -((1 : ℕ) : ℤ) := by norm_num
    rw [hexp] at h
    exact h
  have hle : (3 : ℝ) ^ (-((1 : ℕ) : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (-((1 : ℕ) : ℤ)) ≤ 0)
  have hlt : ‖op114_n04a_Cinf - ((c 1 : ℕ) : ℤ_[3])‖ < ‖((7 : ℕ) : ℤ_[3])‖ := by
    rw [h7]; exact lt_of_lt_of_le h1' hle
  have hne : ‖op114_n04a_Cinf - ((c 1 : ℕ) : ℤ_[3])‖ ≠ ‖((c 1 : ℕ) : ℤ_[3])‖ := ne_of_lt hlt
  have hsplit : op114_n04a_Cinf = (op114_n04a_Cinf - ((c 1 : ℕ) : ℤ_[3])) + ((c 1 : ℕ) : ℤ_[3]) :=
    (sub_add_cancel _ _).symm
  rw [hsplit, PadicInt.norm_add_eq_max_of_ne hne, hc1, h7, max_eq_right (PadicInt.norm_le_one _)]

/-- The limit is invertible in `ℤ_[3]`. -/
-- LABEL: NEW (Mathlib `PadicInt.isUnit_iff` + op114_n04a_Cinf_norm_one)
theorem op114_n04a_Cinf_isUnit : IsUnit op114_n04a_Cinf := PadicInt.isUnit_iff.2 op114_n04a_Cinf_norm_one

/-- The residue of a 3-adic integer below depth `J` (Mathlib's `PadicInt.appr`): the natural number below `3^J`
that represents the class of the integer modulo `3^J`. -/
-- LABEL: NEW (definitional wrapper)
noncomputable def op114_n04a_res (μ : ℤ_[3]) (J : Nat) : ℕ := PadicInt.appr μ J

/-- The residue is below `3^J`. -/
-- LABEL: NEW (Mathlib `PadicInt.appr_lt`)
theorem op114_n04a_res_lt (μ : ℤ_[3]) (J : Nat) : op114_n04a_res μ J < 3 ^ J := PadicInt.appr_lt μ J

/-- The integer and its residue are congruent modulo `3^J`. -/
-- LABEL: NEW (Mathlib `PadicInt.appr_spec`)
theorem op114_n04a_res_spec (μ : ℤ_[3]) (J : Nat) :
    μ - ((op114_n04a_res μ J : ℕ) : ℤ_[3]) ∈ (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3]) :=
  PadicInt.appr_spec J μ

/-- THE RESIDUE OF A NATURAL IS ITS REMAINDER: `res (n : ℤ_[3]) J = n % 3^J`. -/
-- LABEL: NEW (Mathlib `PadicInt.toZModPow` is a ring homomorphism)
theorem op114_n04a_res_nat (n J : Nat) : op114_n04a_res ((n : ℕ) : ℤ_[3]) J = n % 3 ^ J := by
  have h : (PadicInt.toZModPow J) ((n : ℕ) : ℤ_[3]) = ((n : ℕ) : ZMod (3 ^ J)) := map_natCast _ n
  simp only [PadicInt.toZModPow, PadicInt.toZModHom, RingHom.coe_mk] at h
  have h' := (ZMod.natCast_eq_natCast_iff' n (PadicInt.appr ((n : ℕ) : ℤ_[3]) J) (3 ^ J)).1 h.symm
  rw [Nat.mod_eq_of_lt (PadicInt.appr_lt _ J)] at h'
  exact h'.symm

/-- CONGRUENT 3-ADIC INTEGERS HAVE THE SAME RESIDUE: if `x − y` lies in the ideal generated by `3^J`, then
`res x J = res y J`. -/
-- LABEL: NEW (Mathlib `PadicInt.zmod_congr_of_sub_mem_span` + the size of the residue)
theorem op114_n04a_res_congr (x y : ℤ_[3]) (J : Nat)
    (h : x - y ∈ (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3])) : op114_n04a_res x J = op114_n04a_res y J := by
  have hx := op114_n04a_res_spec x J
  have hy := op114_n04a_res_spec y J
  have hxy : x - ((op114_n04a_res y J : ℕ) : ℤ_[3]) ∈ (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3]) := by
    have heq : x - ((op114_n04a_res y J : ℕ) : ℤ_[3]) = (x - y) + (y - ((op114_n04a_res y J : ℕ) : ℤ_[3])) := by
      ring
    rw [heq]
    exact (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3]).add_mem h hy
  have hz := PadicInt.zmod_congr_of_sub_mem_span J x (op114_n04a_res x J) (op114_n04a_res y J) hx hxy
  have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hz
  rw [Nat.mod_eq_of_lt (op114_n04a_res_lt x J), Nat.mod_eq_of_lt (op114_n04a_res_lt y J)] at h'
  exact h'

/-- The approximation ideal is lowered from depth `J + 1` to depth `J`. -/
-- LABEL: NEW (`Ideal.span_le`; `3^J ∣ 3^(J+1)`)
theorem op114_n04a_aux_span_lower (x : ℤ_[3]) (J : Nat)
    (h : x ∈ (Ideal.span {(3 : ℤ_[3]) ^ (J + 1)} : Ideal ℤ_[3])) :
    x ∈ (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3]) := by
  apply (Ideal.span_le.2 ?_) h
  refine Set.singleton_subset_iff.2 (Ideal.mem_span_singleton'.2 ⟨(3 : ℤ_[3]), ?_⟩)
  rw [pow_succ]
  ring

/-- THE RESIDUE OF THE LIMIT IS THE TOWER'S RESIDUE: for `J ≥ 1`, `res C∞ J = c J % 3^J`. -/
-- LABEL: NEW (op114_n04a_aux_span_lower + op114_n04a_res_congr + op114_n04a_res_nat)
theorem op114_n04a_res_Cinf (J : Nat) (hJ : 1 ≤ J) : op114_n04a_res op114_n04a_Cinf J = c J % 3 ^ J := by
  have h := op114_n04a_aux_span_lower _ J (op114_n04a_Cinf_mem_span J hJ)
  exact (op114_n04a_res_congr _ _ J h).trans (op114_n04a_res_nat _ _)

/-- THE LIMIT ODOMETER READ ON THE TOWER: for `J ≥ 1` the residue below depth `J` of `n * C∞` is the class of
`n * c J` modulo `3^J` (and, by the one-step law `op114_n04a_c_step`, the class of `n * c (J-1)`). -/
-- LABEL: NEW (the approximation law + the residue of a natural)
theorem op114_n04a_res_odom (n : Nat) (J : Nat) (hJ : 1 ≤ J) :
    op114_n04a_res (((n : ℕ) : ℤ_[3]) * op114_n04a_Cinf) J = n * c J % 3 ^ J := by
  have hA : ((n : ℕ) : ℤ_[3]) * op114_n04a_Cinf - ((n : ℕ) : ℤ_[3]) * ((c J : ℕ) : ℤ_[3]) ∈
      (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3]) := by
    have h := op114_n04a_aux_span_lower _ J (op114_n04a_Cinf_mem_span J hJ)
    have heq : ((n : ℕ) : ℤ_[3]) * op114_n04a_Cinf - ((n : ℕ) : ℤ_[3]) * ((c J : ℕ) : ℤ_[3]) =
        ((n : ℕ) : ℤ_[3]) * (op114_n04a_Cinf - ((c J : ℕ) : ℤ_[3])) := by ring
    rw [heq]
    exact (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3]).mul_mem_left _ h
  have hB : ((n : ℕ) : ℤ_[3]) * ((c J : ℕ) : ℤ_[3]) - ((n * c J % 3 ^ J : ℕ) : ℤ_[3]) ∈
      (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3]) := by
    have hd : (((3 ^ J * (n * c J / 3 ^ J) + n * c J % 3 ^ J : ℕ) : ℤ_[3])) =
        ((n * c J : ℕ) : ℤ_[3]) := by rw [Nat.div_add_mod]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hd
    have hn : ((n : ℕ) : ℤ_[3]) * ((c J : ℕ) : ℤ_[3]) = ((n * c J : ℕ) : ℤ_[3]) := by
      rw [Nat.cast_mul]
    refine Ideal.mem_span_singleton'.2 ⟨((n * c J / 3 ^ J : ℕ) : ℤ_[3]), ?_⟩
    rw [hn]
    linear_combination hd
  have hxy : ((n : ℕ) : ℤ_[3]) * op114_n04a_Cinf - ((n * c J % 3 ^ J : ℕ) : ℤ_[3]) ∈
      (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3]) := by
    have heq : ((n : ℕ) : ℤ_[3]) * op114_n04a_Cinf - ((n * c J % 3 ^ J : ℕ) : ℤ_[3]) =
        (((n : ℕ) : ℤ_[3]) * op114_n04a_Cinf - ((n : ℕ) : ℤ_[3]) * ((c J : ℕ) : ℤ_[3])) +
          (((n : ℕ) : ℤ_[3]) * ((c J : ℕ) : ℤ_[3]) - ((n * c J % 3 ^ J : ℕ) : ℤ_[3])) := by
      ring
    rw [heq]
    exact (Ideal.span {(3 : ℤ_[3]) ^ J} : Ideal ℤ_[3]).add_mem hA hB
  have hyres : op114_n04a_res ((n * c J % 3 ^ J : ℕ) : ℤ_[3]) J = n * c J % 3 ^ J := by
    rw [op114_n04a_res_nat, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)))]
  exact (op114_n04a_res_congr _ _ J hxy).trans hyres

/-- THE TRITS OF THE LIMIT: trit `q` of the residue of `C∞` below depth `q + 1` is the repository's limit trit
`op114_n01c_ustar_trit q`. -/
-- LABEL: NEW (the residue of the limit + MY49's digit congruence + N01C `op114_n01c_ustar_trit`)
theorem op114_n04a_Cinf_trits (q : Nat) :
    digit3 (op114_n04a_res op114_n04a_Cinf (q + 1)) q = op114_n01c_ustar_trit q := by
  calc digit3 (op114_n04a_res op114_n04a_Cinf (q + 1)) q = digit3 (c (q + 1) % 3 ^ (q + 1)) q := by
        rw [op114_n04a_res_Cinf (q + 1) (by omega)]
    _ = digit3 (c (q + 1)) q := my49_digit3_congr _ _ (q + 1) q (Nat.mod_mod _ _) (by omega)
    _ = digit3 (op114_b2_E q) q := by rw [op114_n03a_tower_eq_spine]
    _ = op114_n01c_ustar_trit q := rfl

/-! ## §4 The survivor set of the chart in `ℤ_[3]` -/

/-- CLOSEDNESS OF A SURVIVOR SET: if the predicate `Q` of the odometer is determined by the residue below the depth,
the set of `μ` whose limit odometer satisfies `Q` at every depth from 2 on is closed. -/
-- LABEL: NEW (Mathlib: the closed ball `Metric.closedBall_mem_nhds`, `PadicInt.norm_le_pow_iff_mem_span_pow`,
-- `PadicInt.zmod_congr_of_sub_mem_span`)
theorem op114_n04a_isClosed_of_residue (Q : ℕ → ℕ → Prop)
    (hQ : ∀ x y J : ℕ, x % 3 ^ J = y % 3 ^ J → Q x J → Q y J) :
    IsClosed {μ : ℤ_[3] | ∀ J : ℕ, Q (op114_n04a_res (μ * op114_n04a_Cinf) (J + 2)) (J + 2)} := by
  rw [show ({μ : ℤ_[3] | ∀ J : ℕ, Q (op114_n04a_res (μ * op114_n04a_Cinf) (J + 2)) (J + 2)} : Set ℤ_[3]) =
      ({μ : ℤ_[3] | ∀ J : ℕ, Q (op114_n04a_res (μ * op114_n04a_Cinf) (J + 2)) (J + 2)} : Set ℤ_[3])ᶜᶜ from
        (compl_compl _).symm, isClosed_compl_iff, isOpen_iff_mem_nhds]
  intro μ hμ
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ¬ Q (op114_n04a_res (μ * op114_n04a_Cinf) (J + 2)) (J + 2) := by
    by_contra hc
    exact hμ (fun J => not_not.1 (fun hn => hc ⟨J, hn⟩))
  refine Filter.mem_of_superset
    (Metric.closedBall_mem_nhds μ (zpow_pos (by norm_num : (0 : ℝ) < 3) (-((J + 2 : ℕ) : ℤ)))) ?_
  intro ν hν hmem
  apply hJ
  have hd : dist ν μ ≤ (3 : ℝ) ^ (-((J + 2 : ℕ) : ℤ)) := Metric.mem_closedBall.1 hν
  have hnorm : ‖ν - μ‖ ≤ (3 : ℝ) ^ (-((J + 2 : ℕ) : ℤ)) := by
    rw [← dist_eq_norm]
    exact hd
  have hdiff : ν - μ ∈ (Ideal.span {((3 : ℕ) : ℤ_[3]) ^ (J + 2)} : Ideal ℤ_[3]) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ (J + 2)).1 hnorm
  have hmul : (ν * op114_n04a_Cinf) - (μ * op114_n04a_Cinf) ∈
      (Ideal.span {(3 : ℤ_[3]) ^ (J + 2)} : Ideal ℤ_[3]) := by
    have heq : (ν * op114_n04a_Cinf) - (μ * op114_n04a_Cinf) = (ν - μ) * op114_n04a_Cinf := by ring
    rw [heq]
    exact (Ideal.span {((3 : ℕ) : ℤ_[3]) ^ (J + 2)} : Ideal ℤ_[3]).mul_mem_right _ hdiff
  have hres := op114_n04a_res_congr (ν * op114_n04a_Cinf) (μ * op114_n04a_Cinf) (J + 2) hmul
  rw [← hres]
  exact hmem J

/-- THE SURVIVOR SET OF THE CHART in the 3-adic integers: the `μ` whose limit odometer `μ * C∞` is gate-free at
every depth from 2 on. -/
-- LABEL: NEW (definitional)
def op114_n04a_S : Set ℤ_[3] :=
  {μ | ∀ J : ℕ, op114_n04a_gfBelow (op114_n04a_res (μ * op114_n04a_Cinf) (J + 2)) (J + 2)}

/-- THE SURVIVOR SET IS CLOSED. -/
-- LABEL: NEW (op114_n04a_isClosed_of_residue + op114_n04a_gfBelow_congr)
theorem op114_n04a_isClosed_S : IsClosed op114_n04a_S :=
  op114_n04a_isClosed_of_residue op114_n04a_gfBelow (fun x y J h hx => (op114_n04a_gfBelow_congr x y J h).1 hx)

/-- ZERO IS A SURVIVOR: `0 ∈ S`. -/
-- LABEL: NEW (kernel numerals: the zero odometer has digit 0 at every row)
theorem op114_n04a_zero_mem_S : (0 : ℤ_[3]) ∈ op114_n04a_S := by
  show ∀ J : ℕ, op114_n04a_gfBelow (op114_n04a_res ((0 : ℤ_[3]) * op114_n04a_Cinf) (J + 2)) (J + 2)
  intro J
  have h0 : (0 : ℤ_[3]) * op114_n04a_Cinf = 0 := zero_mul _
  have hres : op114_n04a_res ((0 : ℤ_[3]) * op114_n04a_Cinf) (J + 2) = 0 := by
    rw [h0]
    exact (op114_n04a_res_nat 0 (J + 2)).trans (Nat.zero_mod _)
  rw [hres]
  intro p hp hgate
  have hd : gstDigit 0 p = 0 := by
    unfold gstDigit
    simp
  have h2 := hgate.1
  rw [hd] at h2
  exact (by decide : (0 : Nat) ≠ 2) h2

/-- THE SURVIVOR SET IS COMPACT: a closed subset of the compact space `ℤ_[3]`. -/
-- LABEL: NEW (Mathlib `PadicInt.compactSpace`, `IsClosed.isCompact`)
theorem op114_n04a_isCompact_S : IsCompact op114_n04a_S := op114_n04a_isClosed_S.isCompact

/-- Membership of a natural number in the survivor set, read on the gate-free tree of N03A. -/
-- LABEL: NEW (op114_n04a_res_odom + op114_n04a_gf_class)
theorem op114_n04a_mem_S_iff (n : Nat) :
    ((n : ℕ) : ℤ_[3]) ∈ op114_n04a_S ↔ ∀ s : Nat, 1 ≤ s → op114_n03a_gateFree (n % 3 ^ (s + 1)) s := by
  constructor
  · intro h s hs
    have hJ := h (s - 1)
    rw [op114_n04a_res_odom n (s - 1 + 2) (by omega)] at hJ
    simp only [show s - 1 + 2 = s + 1 from by omega] at hJ
    have h1 : op114_n04a_gfBelow (n * c (s + 1)) (s + 1) :=
      (op114_n04a_gfBelow_congr _ _ _ (Nat.mod_mod _ _)).1 hJ
    have h2 : op114_n04a_gfBelow (n * c (s + 1 - 1)) (s + 1) :=
      (op114_n04a_surv_tower_value (s + 1) (s + 1) n (by omega) (by omega)).1 h1
    rw [show s + 1 - 1 = s from by omega] at h2
    exact (op114_n04a_gf_class n s).2 h2
  · intro h J
    rw [op114_n04a_res_odom n (J + 2) (by omega)]
    have h2 : op114_n04a_gfBelow (n * c (J + 1)) (J + 2) := (op114_n04a_gf_class n (J + 1)).1 (h (J + 1) (by omega))
    have h2' : op114_n04a_gfBelow (n * c (J + 2 - 1)) (J + 2) := by
      rw [show J + 2 - 1 = J + 1 from by omega]
      exact h2
    exact (op114_n04a_gfBelow_congr _ _ _ (Nat.mod_mod _ _)).2
      ((op114_n04a_surv_tower_value (J + 2) (J + 2) n (by omega) (by omega)).2 h2')

/-- THE GATE SOCKET IN THE 3-ADIC SURVIVOR SET (unproved input, never proved here): the only natural number in the
survivor set is zero. -/
-- LABEL: NEW (statement only; NOT proved)
def op114_n04a_gate_socket_z : Prop := ∀ n : Nat, ((n : ℕ) : ℤ_[3]) ∈ op114_n04a_S → n = 0

/-- THE GATE SOCKET OF THE TREE IS THE STATEMENT THAT THE SURVIVOR SET OF `ℤ_[3]` CONTAINS NO NATURAL NUMBER BUT
ZERO. -/
-- LABEL: NEW (op114_n04a_mem_S_iff + the row shift + the unit decomposition)
theorem op114_n04a_gate_socket_z_iff : op114_n04a_gate_socket_z ↔ op114_n03a_gate_socket := by
  constructor
  · intro hz u hu1 hu3
    have hnot : ((u : ℕ) : ℤ_[3]) ∉ op114_n04a_S := fun hmem => by
      have := hz u hmem
      omega
    rw [op114_n04a_mem_S_iff, not_forall] at hnot
    obtain ⟨s, hs⟩ := hnot
    push_neg at hs
    exact ⟨s, hs.1, hs.2⟩
  · intro hsock n hmem
    by_contra hn0
    obtain ⟨a, u, hn, hu1, hu3⟩ := op114_n04a_aux_unit_decomp n hn0
    obtain ⟨s, hs1, hng⟩ := hsock u hu1 hu3
    have hJ := hmem (s + a - 1)
    rw [op114_n04a_res_odom n (s + a - 1 + 2) (by omega)] at hJ
    simp only [show s + a - 1 + 2 = s + a + 1 from by omega] at hJ
    have h1 : op114_n04a_gfBelow (n * c (s + a + 1)) (s + a + 1) :=
      (op114_n04a_gfBelow_congr _ _ _ (Nat.mod_mod _ _)).1 hJ
    have heq : n * c (s + a + 1) = 3 ^ a * (u * c (s + a + 1)) := by
      rw [hn]; ring
    rw [heq] at h1
    have h1' : op114_n04a_gfBelow (3 ^ a * (u * c (s + a + 1))) (a + (s + 1)) := by
      rw [show a + (s + 1) = s + a + 1 from by omega]
      exact h1
    have h2 : op114_n04a_gfBelow (u * c (s + a + 1)) (s + 1) := (op114_n04a_gfBelow_shift a (s + 1) _).1 h1'
    have h3 : op114_n04a_gfBelow (u * c (s + 1 - 1)) (s + 1) :=
      (op114_n04a_surv_tower_value (s + 1) (s + a + 1) u (by omega) (by omega)).1 h2
    rw [show s + 1 - 1 = s from by omega] at h3
    exact hng ((op114_n04a_gf_class u s).2 h3)

/-! ## §5 The digit survivor set in `ℤ_[3]` -/

/-- THE DIGIT SURVIVOR SET in the 3-adic integers: the `μ` whose limit odometer has no digit two at every depth
from 2 on. -/
-- LABEL: NEW (definitional)
def op114_n04a_Sd : Set ℤ_[3] :=
  {μ | ∀ J : ℕ, op114_n04a_dfBelow (op114_n04a_res (μ * op114_n04a_Cinf) (J + 2)) (J + 2)}

/-- THE DIGIT SURVIVOR SET IS CLOSED. -/
-- LABEL: NEW (op114_n04a_isClosed_of_residue + MY49 `my49_digit3_congr`)
theorem op114_n04a_isClosed_Sd : IsClosed op114_n04a_Sd :=
  op114_n04a_isClosed_of_residue op114_n04a_dfBelow
    (fun x y J h hx p hp hd => hx p hp ((my49_digit3_congr x y J p h hp).trans hd))

/-- THE DIGIT SURVIVOR SET IS COMPACT. -/
-- LABEL: NEW (Mathlib `PadicInt.compactSpace`, `IsClosed.isCompact`)
theorem op114_n04a_isCompact_Sd : IsCompact op114_n04a_Sd := op114_n04a_isClosed_Sd.isCompact

/-- ZERO IS A DIGIT SURVIVOR. -/
-- LABEL: NEW (kernel numerals: the zero odometer has digit 0 at every row)
theorem op114_n04a_zero_mem_Sd : (0 : ℤ_[3]) ∈ op114_n04a_Sd := by
  show ∀ J : ℕ, op114_n04a_dfBelow (op114_n04a_res ((0 : ℤ_[3]) * op114_n04a_Cinf) (J + 2)) (J + 2)
  intro J
  have h0 : (0 : ℤ_[3]) * op114_n04a_Cinf = 0 := zero_mul _
  have hres : op114_n04a_res ((0 : ℤ_[3]) * op114_n04a_Cinf) (J + 2) = 0 := by
    rw [h0]
    exact (op114_n04a_res_nat 0 (J + 2)).trans (Nat.zero_mod _)
  rw [hres]
  intro p hp hd
  have hz : gstDigit 0 p = 0 := by
    unfold gstDigit
    simp
  rw [hz] at hd
  exact (by decide : (0 : Nat) ≠ 2) hd

/-- Membership of a natural number in the digit survivor set, read on the digit-free tree of N03A. -/
-- LABEL: NEW (op114_n04a_res_odom + op114_n04a_df_class)
theorem op114_n04a_mem_Sd_iff (n : Nat) :
    ((n : ℕ) : ℤ_[3]) ∈ op114_n04a_Sd ↔ ∀ s : Nat, 1 ≤ s → op114_n03a_digitFree (n % 3 ^ (s + 1)) s := by
  constructor
  · intro h s hs
    have hJ := h (s - 1)
    rw [op114_n04a_res_odom n (s - 1 + 2) (by omega)] at hJ
    simp only [show s - 1 + 2 = s + 1 from by omega] at hJ
    have h1 : op114_n04a_dfBelow (n * c (s + 1)) (s + 1) :=
      (op114_n04a_dfBelow_congr _ _ _ (Nat.mod_mod _ _)).1 hJ
    have h2 : op114_n04a_dfBelow (n * c (s + 1 - 1)) (s + 1) :=
      (op114_n04a_df_tower_value (s + 1) (s + 1) n (by omega) (by omega)).1 h1
    rw [show s + 1 - 1 = s from by omega] at h2
    exact (op114_n04a_df_class n s).2 h2
  · intro h J
    rw [op114_n04a_res_odom n (J + 2) (by omega)]
    have h2 : op114_n04a_dfBelow (n * c (J + 1)) (J + 2) := (op114_n04a_df_class n (J + 1)).1 (h (J + 1) (by omega))
    have h2' : op114_n04a_dfBelow (n * c (J + 2 - 1)) (J + 2) := by
      rw [show J + 2 - 1 = J + 1 from by omega]
      exact h2
    exact (op114_n04a_dfBelow_congr _ _ _ (Nat.mod_mod _ _)).2
      ((op114_n04a_df_tower_value (J + 2) (J + 2) n (by omega) (by omega)).2 h2')

/-- THE DIGIT SOCKET IN THE 3-ADIC SURVIVOR SET (unproved input, never proved here): the only natural number in the
digit survivor set is zero. -/
-- LABEL: NEW (statement only; NOT proved)
def op114_n04a_digit_socket_z : Prop := ∀ n : Nat, ((n : ℕ) : ℤ_[3]) ∈ op114_n04a_Sd → n = 0

/-- THE DIGIT SOCKET IN THE 3-ADIC SURVIVOR SET IS THE DIGIT SOCKET IN TREE FORM. -/
-- LABEL: NEW (op114_n04a_mem_Sd_iff + the digit row shift + the unit decomposition)
theorem op114_n04a_digit_socket_z_iff_tree : op114_n04a_digit_socket_z ↔ op114_n04a_digit_socket_tree := by
  constructor
  · intro hz u hu1 hu3
    have hnot : ((u : ℕ) : ℤ_[3]) ∉ op114_n04a_Sd := fun hmem => by
      have := hz u hmem
      omega
    rw [op114_n04a_mem_Sd_iff, not_forall] at hnot
    obtain ⟨s, hs⟩ := hnot
    push_neg at hs
    exact ⟨s, hs.1, hs.2⟩
  · intro hsock n hmem
    by_contra hn0
    obtain ⟨a, u, hn, hu1, hu3⟩ := op114_n04a_aux_unit_decomp n hn0
    obtain ⟨s, hs1, hng⟩ := hsock u hu1 hu3
    have hJ := hmem (s + a - 1)
    rw [op114_n04a_res_odom n (s + a - 1 + 2) (by omega)] at hJ
    simp only [show s + a - 1 + 2 = s + a + 1 from by omega] at hJ
    have h1 : op114_n04a_dfBelow (n * c (s + a + 1)) (s + a + 1) :=
      (op114_n04a_dfBelow_congr _ _ _ (Nat.mod_mod _ _)).1 hJ
    have heq : n * c (s + a + 1) = 3 ^ a * (u * c (s + a + 1)) := by
      rw [hn]; ring
    rw [heq] at h1
    have h1' : op114_n04a_dfBelow (3 ^ a * (u * c (s + a + 1))) (a + (s + 1)) := by
      rw [show a + (s + 1) = s + a + 1 from by omega]
      exact h1
    have h2 : op114_n04a_dfBelow (u * c (s + a + 1)) (s + 1) := (op114_n04a_dfBelow_shift a (s + 1) _).1 h1'
    have h3 : op114_n04a_dfBelow (u * c (s + 1 - 1)) (s + 1) :=
      (op114_n04a_df_tower_value (s + 1) (s + a + 1) u (by omega) (by omega)).1 h2
    rw [show s + 1 - 1 = s from by omega] at h3
    exact hng ((op114_n04a_df_class u s).2 h3)

/-- THE DIGIT SOCKET IN THE 3-ADIC SURVIVOR SET IS THE CHART SOCKET OF N01C. -/
-- LABEL: NEW (op114_n04a_digit_socket_z_iff_tree + op114_n04a_digit_socket_tree_iff)
theorem op114_n04a_digit_socket_z_iff : op114_n04a_digit_socket_z ↔ op114_n01c_socket :=
  op114_n04a_digit_socket_z_iff_tree.trans op114_n04a_digit_socket_tree_iff

#print axioms op114_n04a_aux_mod_lower
#print axioms op114_n04a_tower_cauchy
#print axioms op114_n04a_tower_cauchy_exists
#print axioms op114_n04a_trit_stable
#print axioms op114_n04a_aux_residue_lower
#print axioms op114_n04a_aux_odom_stable
#print axioms op114_n04a_c_mono
#print axioms op114_n04a_c_step
#print axioms op114_n04a_gateFree_iff_gfBelow
#print axioms op114_n04a_mem_Surv
#print axioms op114_n04a_zero_mem_Surv
#print axioms op114_n04a_gfBelow_congr
#print axioms op114_n04a_dfBelow_congr
#print axioms op114_n04a_surv_tower_value
#print axioms op114_n04a_df_tower_value
#print axioms op114_n04a_digit_shift
#print axioms op114_n04a_carry_shift
#print axioms op114_n04a_digit_shift_zero
#print axioms op114_n04a_gfBelow_shift
#print axioms op114_n04a_dfBelow_shift
#print axioms op114_n04a_gf_class
#print axioms op114_n04a_df_class
#print axioms op114_n04a_aux_unit_decomp
#print axioms op114_n04a_trit_at_own_scale
#print axioms op114_n04a_digit_socket_tree_iff
#print axioms op114_n04a_tower_norm
#print axioms op114_n04a_tower_tendsto
#print axioms op114_n04a_Cinf_spec
#print axioms op114_n04a_Cinf_approx
#print axioms op114_n04a_Cinf_mem_span
#print axioms op114_n04a_Cinf_norm_one
#print axioms op114_n04a_Cinf_isUnit
#print axioms op114_n04a_res_lt
#print axioms op114_n04a_res_spec
#print axioms op114_n04a_res_nat
#print axioms op114_n04a_res_congr
#print axioms op114_n04a_aux_span_lower
#print axioms op114_n04a_res_Cinf
#print axioms op114_n04a_res_odom
#print axioms op114_n04a_Cinf_trits
#print axioms op114_n04a_isClosed_of_residue
#print axioms op114_n04a_isClosed_S
#print axioms op114_n04a_zero_mem_S
#print axioms op114_n04a_isCompact_S
#print axioms op114_n04a_mem_S_iff
#print axioms op114_n04a_gate_socket_z_iff
#print axioms op114_n04a_isClosed_Sd
#print axioms op114_n04a_isCompact_Sd
#print axioms op114_n04a_zero_mem_Sd
#print axioms op114_n04a_mem_Sd_iff
#print axioms op114_n04a_digit_socket_z_iff_tree
#print axioms op114_n04a_digit_socket_z_iff
