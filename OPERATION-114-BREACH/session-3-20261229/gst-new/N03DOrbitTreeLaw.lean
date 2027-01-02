/-
N03DOrbitTreeLaw — R3 (round 3, seat N03DOrbitTreeLaw): THE ORBIT TREE OF THE UNIFORM CHARTS.
The parent orbit's gate-free classes are a unit twist of the first-block gate-free tree, and the uniform
charts reduce to the gate socket.

## DUPLICATE CHECK (dupcheck.sh over every declaration of the newest branch, plus the digests)

  searches                                  nearest existing statements (none is restated here)
  ---------------------------------------------------------------------------
  `op114_n03d|op114_n3d`                    nothing on the branch (the prefix is free)
  `4 ^ (3 ^ s) = 1 + 3 ^ (s + 1)`           `lte_identity` (ErdosTernary2 L371) — used, not restated
  `gstNavigationConstant (s + k) m % 3`     `op114_r6_nav_const_linear_residue` (R6 L129): the child
                                            `Q(t, m) ≡ m * c t` mod `3^N`, `N ≤ t+1` — used at the
                                            child's scale `t = s+k`; here it is combined with the power
                                            identity into the chart's FIRST-BLOCK UNIT `V`
  `uniform_cell|uniform_gate_iff`           `op114_n02a_uniform_cell/_gate_iff` (N02A): the parent cell of
                                            a uniform chart is the cell of the echo number for `j ≤ 2s+1`;
                                            here the range is the WHOLE first block of the child `j < s+k+1`
                                            and the number is the unit multiple `m * V` (a different object:
                                            no echo term, no bound `j ≤ 2s+1`)
  `first_block_digit|first_block_carry`     R6 L207/L223: rows `j ≤ s` only
  `badPrefix_congr|badBelow_congr`          R6 L398/L417: the bad prefix is a union of classes mod `3^L`;
                                            here the classes are IDENTIFIED with the gate-free tree
  `op114_b2_E_stable`                       B2 L355: `E t ≡ E j` mod `3^(j+2)` — used through N02A's
                                            `op114_n02a_aux_c_E : c (j+1) = E j` (auxiliary bridge here)
  `gate_free|GateFree|gateFree|Surv`        `op114_r2_prefix_gate_free*` (R2: rows `< k` of the parent
                                            world carry no gate — a different statement: no tree, no
                                            odometer, no socket)
  `socket`                                  `op114_n01c_socket*` (N01C: the DIGIT socket of the trits of
                                            the limit value) — a different unproved input; the GATE socket
                                            below is new
  `tree_sizes|card_.*filter`                nothing on the branch about the size of the orbit tree
  why new: every theorem below is either a new object (the first-block unit, the gate-free tree, the
  gate socket), a strict extension of range (N02A's `j ≤ 2s+1` to `j < s+k+1`), or a new combination
  (orbit tree = odometer tree twisted by the chart's multiplier `4^(3^s)`; sizes; reduction to the socket).

## CALCULATION (`scripts/swarm/calc/N03DOrbitTreeLaw.py`, run with `python3 -I`, ALL CHECKS PASSED)

  Modular arithmetic: `Z m mod 3^L = (64^m mod (9·3^L) − 1)/9`, `Q t n mod 3^L = Z (3^(t−1) n) mod 3^(L+t−1) / 3^(t−1)`,
  `c t = Q t 1` (checked `t ≤ 5` mod `3^12`); `c 0..4 = 7, 7, 9709, 222399981598543,
  24057640120673299065081231814259802792690247621`; `4^(3^s) = 1 + 3^(s+1) c s` for `s = 1..4`.
  1. UNIT CONGRUENCE (every chart, uniform or not): `X = c s / 3^k + 4^(3^s) Q(s+k, m)` satisfies
     `X ≡ c s / 3^k + m V (mod 3^(s+k+1))`, `V = c (s+k) (1 + 3^(s+1) c s)`; verified on all 2592 triples
     `s ≤ 4`, `k ≤ 8`, `m < 3^4`, and mod `3^J` for every `J ≤ s+k+1` on (1,4), (2,3), (4,8).
  2. ORBIT-CELL LAW through the parent projection (`gst_omega_parent_projection`): parent row `k+j` of
     `Q s (1 + 3^k m)` = cell of `m V` at row `j` = Ω parent cell, for the uniform charts (1,4) rows `j < 6`,
     (1,6) `j < 8`, (2,10) `j < 13`, (3,32) `j < 13`, all `m < 41`; the seed `(4 (c s mod 3^k))/3^k` is 0.
  3. TREES at depths 1..7 for (1,4), (1,6), (2,10), (3,32): orbit = {m : `m V` gate-free} = odometer tree
     {r : `r c(J−1)` gate-free} twisted by `m ↦ m 4^(3^s) mod 3^J`, for every `J ≤ s+k+1`; sizes
     2, 5, 12, 30, 74, 184, 456 on all four charts (chart (1,4) through depth 6 = `s+k+1`).
     The twist unit `E∞ / V = (4^(3^s))^(−1)` mod `3^6`: (1,4) `A = 64`, `A⁻¹ = 262`; (2,10) `A = 433`,
     `A⁻¹ = 298`; (3,32) `A = 568`, `A⁻¹ = 163` (`A · A⁻¹ ≡ 1`).
     Beyond the first block of the child (chart (1,4)): depth 7 orbit = `m V` tree (456) but the odometer
     twist with `c 6` fails; depth 8: sizes 1132 = 1132, the SETS differ. Non-uniform charts (seed ≠ 0):
     sizes [3, 7, 18, 44, 110, 272] for (1,1), (2,3); [2, 6, 14, 36, 88, 220] for (1,2), (2,4).
  4. REDUCTION: with `t(u)` = least scale with `u c t` not gate-free below `t+1` ("leaving scale"), for
     `m < 200` on (1,4), (1,6), (2,10): the orbit exits at an index `≤ t(m 4^(3^s))` whenever
     `t(m 4^(3^s)) ≤ s+k`. Classes whose twisted class leaves only beyond the first block: 43 on (1,4),
     26 on (1,6), 1 on (2,10); orbits with no gate below index 20: (1,4) 117, 129, 147, 148, 199;
     (1,6) 25, 75, 156; (2,10) 27, 34, 75, 81, 109, 136, 138, 190 — these are the remaining cases.
     Row shift: `t(3 r) = t(r) + 1` for every `u < 82` whose third leaves by scale 13.
  5. DEPTH-3 TABLE: `c t mod 27 = 16` for `t ≥ 2`; `4^(3^s) mod 27` = 10 (s = 1), 1 (s ≥ 2); the 12 classes:
     s = 1: [0, 3, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25]; s ≥ 2: [0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 25];
     they are the depth-3 survivor classes of (1,4), (1,6) resp. (2,10), (3,32).

## THE TARGET IS NOT PROVED HERE
  - `op114_n03d_gate_socket` (every unit leaves the odometer tree at some scale) is an UNPROVED INPUT,
    stated as a definition; every statement using it carries it as a hypothesis.
  - The reduction reaches a chart `(s, k)` only when the leaving scale of the twisted class `m 4^(3^s)`
    is at most `s + k` (the length of the child's first block); the quantifier order is stated in
    `op114_n03d_socket_reduction`. Indices beyond the child's first block remain.
  - Non-uniform charts (`4 c s ≥ 3^k`, a different tree) remain.
-/

import ErdosTernary2
import B2SpineLaw
import R2TerminationExplicitLaw
import R6OdometerLocalityLaw
import N02AEchoNumberLaw

/-! ## 1. Objects -/

/-- The first-block unit of the chart `(s, k)`: the number whose plain cells at rows `< s+k+1` are the
cells of the seeded parent of a uniform chart. -/
def op114_n03d_V (s k : Nat) : Nat := c (s + k) * (1 + 3 ^ (s + 1) * c s)

/-- Gate-free below row `J`: no cell (digit two with carry zero or three) in rows `0 .. J-1`. -/
def op114_n03d_gf (y J : Nat) : Prop :=
  ∀ j < J, ¬ (gstDigit y j = 2 ∧ (gstCarry y j = 0 ∨ gstCarry y j = 3))

/-- The first-block gate-free tree (the odometer tree) at scale `t`: the class `r` whose odometer
`r * c t` is gate-free below row `t+1`. -/
def op114_n03d_odometer_free (r t : Nat) : Prop := op114_n03d_gf (r * c t) (t + 1)

/-- THE GATE SOCKET (unproved input): every unit class leaves the odometer tree at some scale. -/
def op114_n03d_gate_socket : Prop :=
  ∀ m : Nat, 1 ≤ m → m % 3 ≠ 0 → ∃ t : Nat, ¬ op114_n03d_odometer_free m t

/-! ## 2. Auxiliary bridges -/

/-- Digit and carry at row `j` read the class modulo `3^(j+1)`: two numbers congruent modulo `3^(j+1)`
have the same cell at row `j`.  LABEL: NEW (aux; `op114_r2_digit_residue`, `op114_r2_carry_residue`). -/
-- LABEL: NEW (aux)
theorem op114_n03d_aux_cell_congr (x y j : Nat) (h : x % 3 ^ (j + 1) = y % 3 ^ (j + 1)) :
    gstDigit x j = gstDigit y j ∧ gstCarry x j = gstCarry y j := by
  have hx_d : gstDigit (x % 3 ^ (j + 1)) j = gstDigit x j :=
    op114_r2_digit_residue x (j + 1) j (by omega : j < j + 1)
  have hx_c : gstCarry (x % 3 ^ (j + 1)) j = gstCarry x j :=
    op114_r2_carry_residue x (j + 1) j (by omega : j ≤ j + 1)
  have hy_d : gstDigit (y % 3 ^ (j + 1)) j = gstDigit y j :=
    op114_r2_digit_residue y (j + 1) j (by omega : j < j + 1)
  have hy_c : gstCarry (y % 3 ^ (j + 1)) j = gstCarry y j :=
    op114_r2_carry_residue y (j + 1) j (by omega : j ≤ j + 1)
  constructor
  · rw [← hx_d, h, hy_d]
  · rw [← hx_c, h, hy_c]

/-- Gate-freeness below row `J` is a statement about the class modulo `3^J` (one direction).
LABEL: NEW (aux; `op114_r6_residue_mod`). -/
-- LABEL: NEW (aux)
theorem op114_n03d_aux_gf_mono (x y J : Nat) (h : x % 3 ^ J = y % 3 ^ J) (hx : op114_n03d_gf x J) :
    op114_n03d_gf y J := by
  unfold op114_n03d_gf at hx ⊢
  intro j hj hgate
  have hres : x % 3 ^ (j + 1) = y % 3 ^ (j + 1) := by
    rw [op114_r6_residue_mod x J (j + 1) (by omega : j + 1 ≤ J), h,
      ← op114_r6_residue_mod y J (j + 1) (by omega : j + 1 ≤ J)]
  obtain ⟨hdc, hcc⟩ := op114_n03d_aux_cell_congr x y j hres
  obtain ⟨hd, hc⟩ := hgate
  apply hx j hj
  exact ⟨hdc.symm.trans hd, by rw [hcc]; exact hc⟩

/-- Gate-freeness below row `J` is a statement about the class modulo `3^J`.  LABEL: NEW (aux). -/
-- LABEL: NEW (aux)
theorem op114_n03d_aux_gf_congr (x y J : Nat) (h : x % 3 ^ J = y % 3 ^ J) :
    op114_n03d_gf x J ↔ op114_n03d_gf y J :=
  ⟨op114_n03d_aux_gf_mono x y J h, op114_n03d_aux_gf_mono y x J h.symm⟩

/-- A fixed factor on the left preserves a congruence.  LABEL: NEW (aux; `Nat.ModEq.mul_left`). -/
-- LABEL: NEW (aux)
theorem op114_n03d_aux_mul_congr_l (u v w J : Nat) (h : u % 3 ^ J = v % 3 ^ J) :
    (w * u) % 3 ^ J = (w * v) % 3 ^ J :=
  Nat.ModEq.mul_left w h

/-- A fixed factor on the right preserves a congruence.  LABEL: NEW (aux; `Nat.ModEq.mul_right`). -/
-- LABEL: NEW (aux)
theorem op114_n03d_aux_mul_congr_r (u v w J : Nat) (h : u % 3 ^ J = v % 3 ^ J) :
    (u * w) % 3 ^ J = (v * w) % 3 ^ J :=
  Nat.ModEq.mul_right w h

/-- `x % n ≡ x` modulo `n`, multiplied by a fixed factor on the right.  LABEL: NEW (aux; `Nat.mod_mod`). -/
-- LABEL: NEW (aux)
theorem op114_n03d_aux_mul_mod (x w n : Nat) : ((x % n) * w) % n = (x * w) % n :=
  Nat.ModEq.mul_right w (Nat.mod_mod x n)

/-- The stability of the navigation constant along the tower: `c t ≡ c j` modulo `3^(j+1)` for `j ≤ t`
(B2's `op114_b2_E_stable` through N02A's `c (j+1) = op114_b2_E j`).  LABEL: NEW (aux). -/
-- LABEL: NEW (aux)
theorem op114_n03d_aux_c_stable (j t : Nat) (h : j ≤ t) : c t % 3 ^ (j + 1) = c j % 3 ^ (j + 1) := by
  rcases Nat.eq_zero_or_pos j with h0 | h1
  · subst h0
    show c t % 3 = c 0 % 3
    rcases Nat.eq_zero_or_pos t with ht0 | ht1
    · subst ht0
      decide
    · rw [c_mod3 t ht1]
      decide
  · have hpow : 3 ^ ((j - 1) + 2) = 3 ^ (j + 1) := by
      congr 1
      omega
    have hE := op114_b2_E_stable (j - 1) (t - 1) (by omega : j - 1 ≤ t - 1)
    rw [hpow] at hE
    have ht : op114_b2_E (t - 1) = c t := by
      rw [← op114_n02a_aux_c_E (t - 1), show (t - 1) + 1 = t from by omega]
    have hj : op114_b2_E (j - 1) = c j := by
      rw [← op114_n02a_aux_c_E (j - 1), show (j - 1) + 1 = j from by omega]
    rw [ht, hj] at hE
    exact hE

/-- A modular inverse from the linear identity of the gcd: if `n` and `a` are coprime and `1 < n`, there is
`v` with `v * a ≡ 1` modulo `n`.  LABEL: NEW (aux; `Nat.gcd_eq_gcd_ab`). -/
-- LABEL: NEW (aux)
theorem op114_n03d_aux_inverse (n a : Nat) (hn : 1 < n) (h : Nat.Coprime n a) :
    ∃ v, v * a % n = 1 := by
  have hb := Nat.gcd_eq_gcd_ab n a
  rw [h.gcd_eq_one] at hb
  refine ⟨Nat.gcdB n a, ?_⟩
  have hstep : (a * Nat.gcdB n a) % n = (n * Nat.gcdA n a + a * Nat.gcdB n a) % n := by
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  rw [Nat.mul_comm, hstep, ← hb, Nat.mod_eq_of_lt hn]

/-! ## 3. The first-block unit congruence (every chart) -/

/-- THE FIRST-BLOCK UNIT CONGRUENCE.  In EVERY chart (uniform or not) the seeded parent
`X = c s / 3^k + 4^(3^s) Q(s+k, m)` is congruent to `c s / 3^k + m V` modulo `3^J` for every `J ≤ s+k+1`,
where `V = c (s+k) (1 + 3^(s+1) c s)` is the first-block unit: the child's linear odometer `m c (s+k)`
(R6) multiplied by the chart's multiplier `4^(3^s) = 1 + 3^(s+1) c s` (the power identity).
LABEL: NEW (`op114_r6_nav_const_linear_residue` at the child's scale × `lte_identity`). -/
-- LABEL: NEW
theorem op114_n03d_unit_congr (s k m J : Nat) (hs : 1 ≤ s) (hJ : J ≤ s + k + 1) :
    (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ J =
      (c s / 3 ^ k + m * op114_n03d_V s k) % 3 ^ J := by
  have hsk : 1 ≤ s + k := by omega
  have hT : gstNavigationConstant (s + k) m % 3 ^ J = (m * c (s + k)) % 3 ^ J := by
    have h1 := op114_r6_nav_const_linear_residue (s + k) m (s + k + 1) hsk (Nat.le_refl (s + k + 1))
    rw [op114_r6_residue_mod (gstNavigationConstant (s + k) m) (s + k + 1) J hJ, h1,
      ← op114_r6_residue_mod (m * c (s + k)) (s + k + 1) J hJ]
  have hA : 4 ^ (3 ^ s) * (m * c (s + k)) = m * op114_n03d_V s k := by
    unfold op114_n03d_V
    rw [lte_identity s hs]
    ring
  rw [← hA]
  exact Nat.ModEq.add_left (c s / 3 ^ k) (Nat.ModEq.mul_left (4 ^ (3 ^ s)) hT)

/-- THE ORBIT-CELL LAW ON THE WHOLE FIRST BLOCK OF THE CHILD.  On a uniform chart (`4 c s < 3^k`, the
seed is zero) the Ω∞ parent cell at every index `j < s+k+1` is the plain cell of the unit multiple
`m V` at row `j` (digit and carry).  This extends N02A's `op114_n02a_uniform_cell` (indices `≤ 2s+1`)
and R6's first-block law (indices `≤ s`) to the whole first block of the child.
LABEL: NEW (`op114_r6_parent_digit_eq`/`_carry_eq` × `op114_n03d_unit_congr` × `op114_n03d_aux_cell_congr`). -/
-- LABEL: NEW
theorem op114_n03d_orbit_cell (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j < s + k + 1) :
    (gstOmega s k m j).parentDigit = gstDigit (m * op114_n03d_V s k) j ∧
      (gstOmega s k m j).parentCarry = gstCarry (m * op114_n03d_V s k) j := by
  have hclt : c s < 3 ^ k := by omega
  have hdiv : c s / 3 ^ k = 0 := Nat.div_eq_of_lt hclt
  have hmod : c s % 3 ^ k = c s := Nat.mod_eq_of_lt hclt
  have hseed : (4 * (c s % 3 ^ k)) / 3 ^ k = 0 := by
    rw [hmod]
    exact Nat.div_eq_of_lt hk
  have hX : c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m =
      4 ^ (3 ^ s) * gstNavigationConstant (s + k) m := by rw [hdiv, Nat.zero_add]
  have hcongr := op114_n03d_unit_congr s k m (j + 1) hs (by omega : j + 1 ≤ s + k + 1)
  simp only [hdiv, Nat.zero_add] at hcongr
  obtain ⟨hd, hc⟩ := op114_n03d_aux_cell_congr (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m)
    (m * op114_n03d_V s k) j hcongr
  constructor
  · rw [op114_r6_parent_digit_eq s k m j, hX]
    exact hd
  · rw [op114_r6_parent_carry_eq s k m j, hX, hseed]
    show (0 + 4 * ((4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ j)) / 3 ^ j = _
    rw [Nat.zero_add]
    show gstCarry (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j = _
    exact hc

/-- THE GATE CRITERION ON THE WHOLE FIRST BLOCK.  On a uniform chart the gate polynomial of the Ω∞ orbit
vanishes at index `j < s+k+1` iff the unit multiple `m V` carries the Happy cell at row `j`.
LABEL: NEW (`gst_omega_gate_polynomial_zero_iff` × `op114_n03d_orbit_cell`). -/
-- LABEL: NEW
theorem op114_n03d_gate_iff (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j < s + k + 1) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔
      gstDigit (m * op114_n03d_V s k) j = 2 ∧
        (gstCarry (m * op114_n03d_V s k) j = 0 ∨ gstCarry (m * op114_n03d_V s k) j = 3) := by
  obtain ⟨hd, hc⟩ := op114_n03d_orbit_cell s k m j hs hk hj
  rw [gst_omega_gate_polynomial_zero_iff]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [← hd]; exact h1, by rw [← hc]; exact h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [hd]; exact h1, by rw [hc]; exact h2⟩

/-! ## 4. The orbit tree of the uniform charts -/

/-- THE ORBIT TREE LAW.  On a uniform chart, for every depth `J ≤ s+k+1`: the orbit of `m` is bad at
all indices `< J` iff the unit multiple `m V` is gate-free below row `J`.  So the depth-`J` survivor
classes of the orbit are the classes `m mod 3^J` with `m V` gate-free below `J`.
LABEL: NEW (`op114_n03d_gate_iff` × `GSTOmegaBadPrefix`). -/
-- LABEL: NEW
theorem op114_n03d_orbit_tree (s k m J : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hJ : J ≤ s + k + 1) :
    GSTOmegaBadPrefix s k m J ↔ op114_n03d_gf (m * op114_n03d_V s k) J := by
  constructor
  · intro hbad
    rw [op114_r6_badPrefix_iff s k m J] at hbad
    unfold op114_n03d_gf
    intro j hj hgate
    exact hbad j hj ((op114_n03d_gate_iff s k m j hs hk (by omega : j < s + k + 1)).2 hgate)
  · intro hgf
    rw [op114_r6_badPrefix_iff s k m J]
    intro j hj hzero
    exact hgf j hj ((op114_n03d_gate_iff s k m j hs hk (by omega : j < s + k + 1)).1 hzero)

/-- THE ORBIT TREE IS A UNIT TWIST OF THE ODOMETER TREE.  On a uniform chart, for every scale
`t ≤ s+k`: the orbit of `m` is bad at all indices `≤ t` iff the class `m 4^(3^s)` is gate-free on the
odometer tree at scale `t`.  The twist is the chart's multiplier `4^(3^s)` (a unit, `≡ 1` modulo
`3^(s+1)`); the survivor classes of the orbit are the odometer classes divided by that unit.
LABEL: NEW (`op114_n03d_orbit_tree` × `op114_n03d_aux_c_stable`). -/
-- LABEL: NEW
theorem op114_n03d_tree_twist (s k m t : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (ht : t ≤ s + k) :
    GSTOmegaBadPrefix s k m (t + 1) ↔ op114_n03d_odometer_free (m * 4 ^ (3 ^ s)) t := by
  have hA : 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * c s := lte_identity s hs
  have hEq : m * op114_n03d_V s k = (m * 4 ^ (3 ^ s)) * c (s + k) := by
    unfold op114_n03d_V
    rw [hA]
    ring
  have hstab : c (s + k) % 3 ^ (t + 1) = c t % 3 ^ (t + 1) :=
    op114_n03d_aux_c_stable t (s + k) ht
  have hkey : ((m * 4 ^ (3 ^ s)) * c (s + k)) % 3 ^ (t + 1) = ((m * 4 ^ (3 ^ s)) * c t) % 3 ^ (t + 1) :=
    op114_n03d_aux_mul_congr_l (c (s + k)) (c t) (m * 4 ^ (3 ^ s)) (t + 1) hstab
  rw [op114_n03d_orbit_tree s k m (t + 1) hs hk (by omega : t + 1 ≤ s + k + 1)]
  unfold op114_n03d_odometer_free
  apply op114_n03d_aux_gf_congr
  rw [hEq, hkey]

/-- EXIT BELOW THE LEAVING SCALE.  On a uniform chart, if the twisted class `m 4^(3^s)` has left the
odometer tree at scale `t ≤ s+k`, the orbit has a gate at an index `≤ t` (below the leaving depth `t+1`).
No socket is needed.  LABEL: NEW (`op114_n03d_tree_twist`). -/
-- LABEL: NEW
theorem op114_n03d_exit_below_leaving (s k m t : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k)
    (ht : t ≤ s + k) (hleave : ¬ op114_n03d_odometer_free (m * 4 ^ (3 ^ s)) t) :
    ∃ j, j < t + 1 ∧ GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := by
  have hnot : ¬ GSTOmegaBadPrefix s k m (t + 1) := fun h =>
    hleave ((op114_n03d_tree_twist s k m t hs hk ht).1 h)
  by_contra hno
  apply hnot
  rw [op114_r6_badPrefix_iff s k m (t + 1)]
  intro j hj hzero
  exact hno ⟨j, hj, hzero⟩

/-- The exit below the leaving scale closes the parent: no infinite bad trace and a Navigation witness for
the parent world `Q s (1 + 3^k m)`.  LABEL: NEW (`gst_omega_gate_zero_closes_parent`). -/
-- LABEL: NEW
theorem op114_n03d_exit_closes (s k m t : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k)
    (ht : t ≤ s + k) (hleave : ¬ op114_n03d_odometer_free (m * 4 ^ (3 ^ s)) t) :
    ¬ GSTOmegaInfiniteBadTrace s k m ∧
      GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m)) := by
  obtain ⟨j, hj, h0⟩ := op114_n03d_exit_below_leaving s k m t hs hk ht hleave
  exact ⟨fun hbad => hbad j h0, gst_omega_gate_zero_closes_parent s k m hs ⟨j, h0⟩⟩

/-! ## 5. Reduction of the uniform charts to the gate socket -/

/-- ROW SHIFT.  If the class `r` has left the odometer tree at scale `t`, the class `3 r` has left it at
scale `t+1`: rows `1 .. t+1` of `3 r c (t+1)` are rows `0 .. t` of `r c (t+1)`, and `c (t+1) ≡ c t`
modulo `3^(t+1)`.  LABEL: NEW (`gstDigit_mul_three_shift`, `gstCarry_mul_three_shift` × `op114_n03d_aux_c_stable`). -/
-- LABEL: NEW
theorem op114_n03d_row_shift (r t : Nat) (h : ¬ op114_n03d_odometer_free r t) :
    ¬ op114_n03d_odometer_free (3 * r) (t + 1) := by
  intro hfree
  unfold op114_n03d_odometer_free op114_n03d_gf at h hfree
  have hstab : c (t + 1) % 3 ^ (t + 1) = c t % 3 ^ (t + 1) :=
    op114_n03d_aux_c_stable t (t + 1) (Nat.le_succ t)
  have hcongr : (r * c (t + 1)) % 3 ^ (t + 1) = (r * c t) % 3 ^ (t + 1) :=
    op114_n03d_aux_mul_congr_l (c (t + 1)) (c t) r (t + 1) hstab
  have hcells : ∀ j, j ≤ t → gstDigit (r * c (t + 1)) j = gstDigit (r * c t) j ∧
      gstCarry (r * c (t + 1)) j = gstCarry (r * c t) j := by
    intro j hj
    apply op114_n03d_aux_cell_congr
    rw [op114_r6_residue_mod (r * c (t + 1)) (t + 1) (j + 1) (by omega : j + 1 ≤ t + 1), hcongr,
      ← op114_r6_residue_mod (r * c t) (t + 1) (j + 1) (by omega : j + 1 ≤ t + 1)]
  apply h
  intro j hj hgate
  obtain ⟨hd, hc⟩ := hcells j (by omega : j ≤ t)
  apply hfree (j + 1) (by omega : j + 1 < t + 1 + 1)
  refine ⟨?_, ?_⟩
  · show gstDigit (3 * r * c (t + 1)) (j + 1) = 2
    rw [Nat.mul_assoc, gstDigit_mul_three_shift, hd]
    exact hgate.1
  · show gstCarry (3 * r * c (t + 1)) (j + 1) = 0 ∨ gstCarry (3 * r * c (t + 1)) (j + 1) = 3
    rw [Nat.mul_assoc, gstCarry_mul_three_shift, hc]
    exact hgate.2

/-- THE SOCKET FOR EVERY NONZERO CLASS.  The gate socket for units (the essential case) gives the leaving
scale of every nonzero class by the row shift.  LABEL: NEW (`op114_n03d_row_shift`, strong induction). -/
-- LABEL: NEW
theorem op114_n03d_socket_all (Hsock : op114_n03d_gate_socket) :
    ∀ m : Nat, 1 ≤ m → ∃ t : Nat, ¬ op114_n03d_odometer_free m t := by
  unfold op114_n03d_gate_socket at Hsock
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos (m % 3) with h0 | h3
    · have hd : m = 3 * (m / 3) := by
        have hdm := Nat.div_add_mod m 3
        rw [h0, Nat.add_zero] at hdm
        exact hdm.symm
      obtain ⟨t, ht⟩ := ih (m / 3) (by omega : m / 3 < m) (by omega : 1 ≤ m / 3)
      refine ⟨t + 1, ?_⟩
      rw [hd]
      exact op114_n03d_row_shift (m / 3) t ht
    · exact Hsock m hm (Nat.ne_of_gt h3)

/-- THE REDUCTION OF THE UNIFORM CHARTS TO THE GATE SOCKET.  Under the gate socket, for every uniform
chart and every `m ≥ 1` there is a scale `t` (the leaving scale of the twisted class `m 4^(3^s)`, given by
the socket) such that IF `t ≤ s + k` (the first block of the child reaches the leaving depth) THEN the
orbit of `m` has no infinite bad trace and the parent world has a Navigation witness.
QUANTIFIER ORDER: the leaving scale exists first (from the socket, for the class `m 4^(3^s)`); the
conclusion for the chart follows whenever the chart's first block is at least that long.
LABEL: NEW (`op114_n03d_socket_all` × `op114_n03d_exit_closes`). -/
-- LABEL: NEW
theorem op114_n03d_socket_reduction (Hsock : op114_n03d_gate_socket) (s k m : Nat) (hs : 1 ≤ s)
    (hk : 4 * c s < 3 ^ k) (hm : 1 ≤ m) :
    ∃ t, t ≤ s + k → (¬ GSTOmegaInfiniteBadTrace s k m ∧
      GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m))) := by
  have hu : 1 ≤ m * 4 ^ (3 ^ s) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by omega : 0 < m) (Nat.pos_pow_of_pos _ (by decide : 0 < 4)))
  obtain ⟨t, ht⟩ := op114_n03d_socket_all Hsock (m * 4 ^ (3 ^ s)) hu
  exact ⟨t, fun htJ => op114_n03d_exit_closes s k m t hs hk htJ ht⟩

/-! ## 6. Kernel-decided instances at depth 3 -/

/-- The depth-3 table of the odometer tree twisted by 64 (the multiplier of the world `s = 1`): the
twelve classes `r mod 27` with `r * 64 * 9709` gate-free below row 3.  LABEL: NEW (decided by the kernel). -/
-- LABEL: NEW
theorem op114_n03d_depth_three_table_one (r : Nat) (hr : r < 27) :
    (op114_n03d_gf (r * 64 * 9709) 3 ↔ r ∈ [0, 3, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25]) := by
  have h : ∀ r : Nat, r < 27 →
      ((∀ j < 3, ¬ (gstDigit (r * 64 * 9709) j = 2 ∧
        (gstCarry (r * 64 * 9709) j = 0 ∨ gstCarry (r * 64 * 9709) j = 3))) ↔
        r ∈ [0, 3, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25]) := by
    decide
  exact h r hr

/-- The depth-3 table of the odometer tree at scale 2 (`c 2 = 9709`): the twelve classes `r mod 27` with
`r * 9709` gate-free below row 3.  LABEL: NEW (decided by the kernel). -/
-- LABEL: NEW
theorem op114_n03d_depth_three_table (r : Nat) (hr : r < 27) :
    (op114_n03d_gf (r * 9709) 3 ↔ r ∈ [0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 25]) := by
  have h : ∀ r : Nat, r < 27 →
      ((∀ j < 3, ¬ (gstDigit (r * 9709) j = 2 ∧
        (gstCarry (r * 9709) j = 0 ∨ gstCarry (r * 9709) j = 3))) ↔
        r ∈ [0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 25]) := by
    decide
  exact h r hr

/-- THE DEPTH-3 SURVIVOR CLASSES OF EVERY UNIFORM CHART WITH `s + k ≥ 2`: the classes `m mod 27` with
`(m mod 27) 4^(3^s) 9709` gate-free below row 3 — the odometer tree at scale 2 twisted by the chart's
multiplier.  LABEL: NEW (`op114_n03d_tree_twist` at scale 2). -/
-- LABEL: NEW
theorem op114_n03d_survivors_three (s k m : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k)
    (hsk : 2 ≤ s + k) :
    GSTOmegaBadPrefix s k m 3 ↔ op114_n03d_gf ((m % 27) * 4 ^ (3 ^ s) * 9709) 3 := by
  have hc2 : c 2 = 9709 := by
    have h := op114_n02a_aux_c_E 1
    rw [op114_b2_E_one] at h
    exact h
  rw [op114_n03d_tree_twist s k m 2 hs hk (by omega : 2 ≤ s + k)]
  unfold op114_n03d_odometer_free
  rw [hc2]
  apply op114_n03d_aux_gf_congr
  show (m * 4 ^ (3 ^ s) * 9709) % 27 = ((m % 27) * 4 ^ (3 ^ s) * 9709) % 27
  have h1 : ((m % 27) * 4 ^ (3 ^ s)) % 27 = (m * 4 ^ (3 ^ s)) % 27 :=
    Nat.ModEq.mul_right (4 ^ (3 ^ s)) (Nat.mod_mod m 27)
  have h2 : (9709 * ((m % 27) * 4 ^ (3 ^ s))) % 27 = (9709 * (m * 4 ^ (3 ^ s))) % 27 :=
    op114_n03d_aux_mul_congr_l _ _ _ _ h1
  rw [Nat.mul_comm (m * 4 ^ (3 ^ s)) 9709, Nat.mul_comm ((m % 27) * 4 ^ (3 ^ s)) 9709]
  exact h2.symm

/-- THE DEPTH-3 TABLE OF THE WORLD `s = 1`: on every uniform chart `(1, k)` (so `k ≥ 4`) the survivor
classes at depth 3 are the twelve classes modulo 27 of the first table.  LABEL: NEW (instance). -/
-- LABEL: NEW
theorem op114_n03d_survivors_three_one (k m : Nat) (hk : 4 * c 1 < 3 ^ k) :
    GSTOmegaBadPrefix 1 k m 3 ↔ m % 27 ∈ [0, 3, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25] := by
  have h64 : (4 : Nat) ^ (3 ^ 1) = 64 := by decide
  have hk1 : 1 ≤ k := by
    have hc1 : c 1 = 7 := by decide
    rw [hc1] at hk
    rcases Nat.eq_zero_or_pos k with h0 | h1
    · subst h0
      rw [Nat.pow_zero] at hk
      omega
    · omega
  rw [op114_n03d_survivors_three 1 k m (by omega : 1 ≤ 1) hk (by omega : 2 ≤ 1 + k), h64]
  exact op114_n03d_depth_three_table_one (m % 27) (by omega : m % 27 < 27)

/-- THE DEPTH-3 TABLE OF THE WORLDS `s ≥ 2`: on every uniform chart `(s, k)` with `s ≥ 2` the survivor
classes at depth 3 are the twelve classes modulo 27 of the second table (`4^(3^s) ≡ 1` modulo 27).
LABEL: NEW (instance; `Nat.pow_mul`, `Nat.pow_mod`). -/
-- LABEL: NEW
theorem op114_n03d_survivors_three_two (s k m : Nat) (hs : 2 ≤ s) (hk : 4 * c s < 3 ^ k) :
    GSTOmegaBadPrefix s k m 3 ↔ m % 27 ∈ [0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 25] := by
  have hexp : 3 ^ s = 9 * 3 ^ (s - 2) := by
    have hs' : s = 2 + (s - 2) := by omega
    calc 3 ^ s = 3 ^ (2 + (s - 2)) := by
            conv_lhs => rw [hs']
      _ = 3 ^ 2 * 3 ^ (s - 2) := Nat.pow_add 3 2 (s - 2)
      _ = 9 * 3 ^ (s - 2) := by norm_num
  have hA : (4 : Nat) ^ (3 ^ s) % 27 = 1 := by
    rw [hexp, Nat.pow_mul, Nat.pow_mod, (by decide : (4 : Nat) ^ 9 % 27 = 1), one_pow,
      Nat.mod_eq_of_lt (by decide : 1 < 27)]
  rw [op114_n03d_survivors_three s k m (by omega : 1 ≤ s) hk (by omega : 2 ≤ s + k), hA]
  exact op114_n03d_depth_three_table (m % 27) (by omega : m % 27 < 27)

/-! ## 7. The sizes of the two trees -/

/-- decidability of the bad prefix for the count below (classical) -/
local instance instN03dDecidableBadPrefix (s k m L : Nat) : Decidable (GSTOmegaBadPrefix s k m L) :=
  Classical.propDecidable _

local instance instN03dDecidableOdometerFree (r t : Nat) : Decidable (op114_n03d_odometer_free r t) :=
  Classical.propDecidable _

/-- THE TWO TREES HAVE THE SAME SIZE AT EVERY SCALE OF THE FIRST BLOCK.  On a uniform chart, for every
`t ≤ s+k`: the number of classes modulo `3^(t+1)` whose orbit is bad at all indices `≤ t` equals the
number of classes gate-free on the odometer tree at scale `t`.  (The map `m ↦ m 4^(3^s) mod 3^(t+1)` is a
bijection between the two trees: the multiplier is a unit, and its modular inverse is the inverse map.)
LABEL: NEW (`op114_n03d_tree_twist` × `op114_n03d_aux_inverse` × `Finset.card_le_of_injOn`). -/
-- LABEL: NEW
theorem op114_n03d_tree_sizes (s k t : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (ht : t ≤ s + k) :
    ((Finset.range (3 ^ (t + 1))).filter (fun m => GSTOmegaBadPrefix s k m (t + 1))).card =
      ((Finset.range (3 ^ (t + 1))).filter (fun r => op114_n03d_odometer_free r t)).card := by
  have hpos : 0 < 3 ^ (t + 1) := Nat.pos_pow_of_pos _ (by decide : 0 < 3)
  have hone : 1 < 3 ^ (t + 1) := by
    have h := Nat.pow_le_pow_left (by decide : 1 ≤ 3) (by omega : 1 ≤ t + 1)
    simp only [Nat.pow_one] at h
    omega
  have hcop : Nat.Coprime (3 ^ (t + 1)) (4 ^ (3 ^ s)) :=
    (by decide : Nat.Coprime 3 4).pow (t + 1) (3 ^ s)
  obtain ⟨v, hv⟩ := op114_n03d_aux_inverse (3 ^ (t + 1)) (4 ^ (3 ^ s)) hone hcop
  have hvA : v * 4 ^ (3 ^ s) % 3 ^ (t + 1) = 1 % 3 ^ (t + 1) := by
    rw [hv, Nat.mod_eq_of_lt hone]
  -- the inverse map: the class r is recovered from (r v mod n) by multiplying by the chart's multiplier
  have key : ∀ r, r < 3 ^ (t + 1) → ((r * v) % 3 ^ (t + 1) * 4 ^ (3 ^ s)) % 3 ^ (t + 1) = r := by
    intro r hr
    calc ((r * v) % 3 ^ (t + 1) * 4 ^ (3 ^ s)) % 3 ^ (t + 1)
        = ((r * v) * 4 ^ (3 ^ s)) % 3 ^ (t + 1) :=
          op114_n03d_aux_mul_mod (r * v) (4 ^ (3 ^ s)) (3 ^ (t + 1))
      _ = (r * (v * 4 ^ (3 ^ s))) % 3 ^ (t + 1) := by rw [Nat.mul_assoc]
      _ = (r * 1) % 3 ^ (t + 1) := op114_n03d_aux_mul_congr_l _ _ _ _ hvA
      _ = r := by rw [Nat.mul_one, Nat.mod_eq_of_lt hr]
  have key' : ∀ r, r < 3 ^ (t + 1) → ((r * v) % 3 ^ (t + 1) * 4 ^ (3 ^ s)) % 3 ^ (t + 1) = r % 3 ^ (t + 1) := by
    intro r hr
    rw [key r hr, Nat.mod_eq_of_lt hr]
  have hmem : ∀ m, m < 3 ^ (t + 1) → (GSTOmegaBadPrefix s k m (t + 1) ↔
      op114_n03d_odometer_free ((m * 4 ^ (3 ^ s)) % 3 ^ (t + 1)) t) := by
    intro m hm
    rw [op114_n03d_tree_twist s k m t hs hk ht]
    unfold op114_n03d_odometer_free
    apply op114_n03d_aux_gf_congr
    exact (op114_n03d_aux_mul_mod (m * 4 ^ (3 ^ s)) (c t) (3 ^ (t + 1))).symm
  apply le_antisymm
  · -- the orbit tree injects into the odometer tree by the multiplier
    apply Finset.card_le_of_injOn (fun m => (m * 4 ^ (3 ^ s)) % 3 ^ (t + 1))
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact ⟨Nat.mod_lt _ hpos, (hmem m hm.1).1 hm.2⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_range] at hx hy
      have hmul : 4 ^ (3 ^ s) * x % 3 ^ (t + 1) = 4 ^ (3 ^ s) * y % 3 ^ (t + 1) := by
        rw [Nat.mul_comm (4 ^ (3 ^ s)) x, Nat.mul_comm (4 ^ (3 ^ s)) y]
        exact hxy
      have hcancel : x % 3 ^ (t + 1) = y % 3 ^ (t + 1) :=
        Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hmul
      rw [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hcancel
      exact hcancel
  · -- the odometer tree injects into the orbit tree by the inverse
    apply Finset.card_le_of_injOn (fun r => (r * v) % 3 ^ (t + 1))
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨Nat.mod_lt _ hpos, ?_⟩
      rw [hmem ((r * v) % 3 ^ (t + 1)) (Nat.mod_lt _ hpos)]
      unfold op114_n03d_odometer_free
      apply op114_n03d_aux_gf_congr
      exact op114_n03d_aux_mul_congr_r _ _ _ _ (key' r hr.1)
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_range] at hx hy
      calc x = ((x * v) % 3 ^ (t + 1) * 4 ^ (3 ^ s)) % 3 ^ (t + 1) := (key x hx.1).symm
        _ = ((y * v) % 3 ^ (t + 1) * 4 ^ (3 ^ s)) % 3 ^ (t + 1) := by rw [hxy]
        _ = y := key y hy.1

/-! ## Axiom audit -/

#print axioms op114_n03d_aux_cell_congr
#print axioms op114_n03d_aux_gf_mono
#print axioms op114_n03d_aux_gf_congr
#print axioms op114_n03d_aux_mul_congr_l
#print axioms op114_n03d_aux_mul_congr_r
#print axioms op114_n03d_aux_mul_mod
#print axioms op114_n03d_aux_c_stable
#print axioms op114_n03d_aux_inverse
#print axioms op114_n03d_unit_congr
#print axioms op114_n03d_orbit_cell
#print axioms op114_n03d_gate_iff
#print axioms op114_n03d_orbit_tree
#print axioms op114_n03d_tree_twist
#print axioms op114_n03d_exit_below_leaving
#print axioms op114_n03d_exit_closes
#print axioms op114_n03d_row_shift
#print axioms op114_n03d_socket_all
#print axioms op114_n03d_socket_reduction
#print axioms op114_n03d_depth_three_table_one
#print axioms op114_n03d_depth_three_table
#print axioms op114_n03d_survivors_three
#print axioms op114_n03d_survivors_three_one
#print axioms op114_n03d_survivors_three_two
#print axioms op114_n03d_tree_sizes
