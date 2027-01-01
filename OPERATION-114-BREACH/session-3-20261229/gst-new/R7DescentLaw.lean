/-
R7DescentLaw.lean — the explicit DESCENT behind residual termination (Operation 114, wave 20, seat R7).

THE HYPOTHESIS IS NOT PROVED.  `GSTResidualOmegaTermination` (ErdosTernary2.lean L7058) stays open.
This file makes the descent of the quarantined block (L7347–L7459) explicit, step by step, with no
search (`simp_all` / `aesop`) and no closing `omega`; every live lemma is applied by name.

Index diagram (T := Q(s+k,m), A := 4^(3^s) = 1 + 3^(s+1)·c s, z := c s / 3^k, δ := 4(c s % 3^k)/3^k,
X := z + A·T, parent := Q(s, 1+3^k·m) = (c s % 3^k) + 3^k·X):

   child index  j :        0 .. s | s+1 .. 2s+1 | 2(s+1) ...          (blocks of width s+1)
   parent index k+j:       k .. k+s | ...
   parent Ω index j :      gstDigit X j, carry δ through X's low j digits (L6870–6886, L6925)

  * first block (j ≤ s):   X ≡ z + T (mod 3^(s+1))   — the echo 3^(s+1)·c s·T is silent
                           (`op114_r7_first_block_digit`, `op114_r7_first_block_carry`)
  * any cut Q:             the parent trace from Q on IS the seeded trace of X / 3^Q with seed
                           γ_Q = gstAffineMulCarry 4 δ X Q      (`op114_r7_shift_eq`,
                           `op114_r7_descent_shift`; live L7672/L7684/L7690)
  * block memory:          X / 3^(s+1) = c s·(T % 3^(s+1)) + (z + T % 3^(s+1))/3^(s+1)
                                      + A·(T / 3^(s+1))          (`op114_r7_block_memory`;
                           live L7700 + L7780): the shifted parent is "memory + A × (child shifted
                           by one block)" — the same affine shape, one block further.
  * transport:             the child's gate at Q + r becomes a parent gate at Q + r whenever the
                           memory vanishes on the gate's prefix and the parent's seed at the cut
                           equals the child's own carry at the cut (`op114_r7_transport_gate`).
                           This generalises L7108 (which is Q = 0) to every block.

Every theorem in this file is NEW (none restates a monolith theorem).  Labels: all NEW.
-/
import ErdosTernary2

-- ============================================================================
-- §0  Reindexing: the parent trace from a cut Q on
-- ============================================================================

/-- NEW.  Parent index `Q + i` is index `i` of the cut number `X / 3^Q` with the cut carry as
seed (live `gst_seeded_affine_digit_shift` L7684 and `gst_seeded_affine_carry_semigroup` L7672). -/
theorem op114_r7_shift_eq (D X Q i : Nat) :
    gstDigit X (Q + i) = gstDigit (X / 3^Q) i ∧
      gstAffineMulCarry 4 D X (Q + i) =
        gstAffineMulCarry 4 (gstAffineMulCarry 4 D X Q) (X / 3^Q) i :=
  ⟨gst_seeded_affine_digit_shift X Q i, gst_seeded_affine_carry_semigroup D X Q i⟩

/-- NEW.  DESCENT IN INDEX SPACE.  A complete-bad parent orbit at chart `(s,k,m)` is, after
any cut `Q`, a complete-bad seeded trace of `X / 3^Q` (live `gst_seeded_affine_bad_shift` L7690,
through the seeded-affine dictionary L7276). -/
theorem op114_r7_descent_shift (s k m Q : Nat) (hbad : GSTOmegaInfiniteBadTrace s k m) :
    GSTSeededAffineBadTrace
      (gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) Q)
      ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^Q) :=
  gst_seeded_affine_bad_shift ((4 * (c s % 3^k)) / 3^k)
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) Q
    ((gst_omega_infiniteBadTrace_iff_seededAffine s k m).1 hbad)

-- ============================================================================
-- §1  Transport of a child gate through a cut (the generalised zero-block theorem)
-- ============================================================================

/-- NEW.  A child Happy Gate at `Q + r` is a parent Happy Gate at parent index `Q + r` as soon as
(i) the cut number agrees with the cut child through `r + 1` digits and (ii) the parent's cut
carry equals the child's own cut carry.  For `Q = 0` this is the zero-block theorem L7108. -/
theorem op114_r7_transport_gate (s k m Q r : Nat)
    (hmem : ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^Q) % 3^(r+1) =
      (gstNavigationConstant (s+k) m / 3^Q) % 3^(r+1))
    (hseed : gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) Q =
      gstCarry (gstNavigationConstant (s+k) m) Q)
    (hgate : gstDigit (gstNavigationConstant (s+k) m) (Q + r) = 2 ∧
      (gstCarry (gstNavigationConstant (s+k) m) (Q + r) = 0 ∨
        gstCarry (gstNavigationConstant (s+k) m) (Q + r) = 3)) :
    GSTOmegaGatePolynomial (gstOmega s k m (Q + r)) = 0 := by
  have hdvd : 3^r ∣ 3^(r+1) := ⟨3, (Nat.pow_succ 3 r).symm⟩
  have hmemr : ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^Q) % 3^r =
      (gstNavigationConstant (s+k) m / 3^Q) % 3^r := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, hmem]
    exact Nat.mod_mod_of_dvd _ hdvd
  have hdig : gstDigit
      ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^Q) r =
      gstDigit (gstNavigationConstant (s+k) m / 3^Q) r := by
    simp only [gstDigit]
    rw [digit_identity
        ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^Q) r,
      digit_identity (gstNavigationConstant (s+k) m / 3^Q) r, hmem]
  apply (gst_omega_gate_polynomial_zero_iff (gstOmega s k m (Q + r))).2
  refine ⟨?_, ?_⟩
  · have hd1 : (gstOmega s k m (Q + r)).parentDigit =
        gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) (Q + r) := rfl
    rw [hd1, gst_seeded_affine_digit_shift _ Q r, hdig,
      ← gst_seeded_affine_digit_shift (gstNavigationConstant (s+k) m) Q r]
    exact hgate.1
  · have hc1 : (gstOmega s k m (Q + r)).parentCarry =
        gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
          (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) (Q + r) := rfl
    rw [hc1, gst_seeded_affine_carry_semigroup _ _ Q r, hseed]
    have hcut : gstAffineMulCarry 4 (gstCarry (gstNavigationConstant (s+k) m) Q)
        ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^Q) r =
        gstAffineMulCarry 4 (gstCarry (gstNavigationConstant (s+k) m) Q)
          (gstNavigationConstant (s+k) m / 3^Q) r := by
      simp only [gstAffineMulCarry]
      rw [hmemr]
    rw [hcut, ← gst_child_carry_reindex_seeded (gstNavigationConstant (s+k) m) Q r]
    exact hgate.2

/-- NEW.  One transportable child gate destroys the complete-bad parent orbit. -/
theorem op114_r7_transport_kills_bad_trace (s k m Q r : Nat)
    (hmem : ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^Q) % 3^(r+1) =
      (gstNavigationConstant (s+k) m / 3^Q) % 3^(r+1))
    (hseed : gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) Q =
      gstCarry (gstNavigationConstant (s+k) m) Q)
    (hgate : gstDigit (gstNavigationConstant (s+k) m) (Q + r) = 2 ∧
      (gstCarry (gstNavigationConstant (s+k) m) (Q + r) = 0 ∨
        gstCarry (gstNavigationConstant (s+k) m) (Q + r) = 3)) :
    ¬ GSTOmegaInfiniteBadTrace s k m := by
  intro hbad
  have hne : GSTOmegaGatePolynomial (gstOmega s k m (Q + r)) ≠ 0 := hbad (Q + r)
  exact hne (op114_r7_transport_gate s k m Q r hmem hseed hgate)

-- ============================================================================
-- §2  The echo: first block and block memory
-- ============================================================================

/-- NEW.  Inside the first block the echo `3^(s+1)·c s·T` is silent: the parent digit is the
digit of `z + T` (live `gst_affine_prefix_digit` L5420). -/
theorem op114_r7_first_block_digit (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j =
      gstDigit (c s / 3^k + gstNavigationConstant (s+k) m) j := by
  have hX : c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m =
      (c s / 3^k + gstNavigationConstant (s+k) m) +
        3^(s+1) * c s * gstNavigationConstant (s+k) m := by
    rw [lte_identity s hs]
    simp only [Nat.add_mul, Nat.one_mul]
    ac_rfl
  rw [hX]
  exact gst_affine_prefix_digit _ _ _ (s+1) j (by omega)

/-- NEW.  The same silence for the seeded parent carry (live `gst_affine_prefix_mod` L5408). -/
theorem op114_r7_first_block_carry (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j =
      gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + gstNavigationConstant (s+k) m) j := by
  have hX : c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m =
      (c s / 3^k + gstNavigationConstant (s+k) m) +
        3^(s+1) * c s * gstNavigationConstant (s+k) m := by
    rw [lte_identity s hs]
    simp only [Nat.add_mul, Nat.one_mul]
    ac_rfl
  simp only [gstAffineMulCarry]
  rw [hX, gst_affine_prefix_mod _ _ _ (s+1) j (by omega)]

/-- NEW.  BLOCK MEMORY.  After one block the parent number is
`c s·(T % 3^(s+1)) + (z + T % 3^(s+1))/3^(s+1) + A·(T / 3^(s+1))`: a memory that depends only
on the child's first block, plus the multiplier `A` times the child shifted by one block
(live `gst_affine_tail_div_decomposition` L7700 and `gst_affine_block_memory` L7780). -/
theorem op114_r7_block_memory (s k m : Nat) (hs : 1 ≤ s) :
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^(s+1) =
      c s * (gstNavigationConstant (s+k) m % 3^(s+1)) +
        (c s / 3^k + gstNavigationConstant (s+k) m % 3^(s+1)) / 3^(s+1) +
        4^(3^s) * (gstNavigationConstant (s+k) m / 3^(s+1)) := by
  rw [gst_affine_tail_div_decomposition (c s / 3^k) (4^(3^s))
      (gstNavigationConstant (s+k) m) (s+1),
    gst_affine_block_memory (c s / 3^k) (4^(3^s)) (c s) (3^(s+1))
      (gstNavigationConstant (s+k) m) (Nat.pow_pos (by decide)) (lte_identity s hs)]

-- ============================================================================
-- §3  The descent step, assembled
-- ============================================================================

/-- NEW.  THE DESCENT STEP.  A complete-bad parent orbit at `(s,k,m)` gives
(a) a bad first block of `z + T` (seeded by δ), and
(b) a complete-bad seeded trace of "memory + A × (child shifted by one block)"
    seeded by the parent carry γ at index `s+1`. -/
theorem op114_r7_descent_step (s k m : Nat) (hs : 1 ≤ s)
    (hbad : GSTOmegaInfiniteBadTrace s k m) :
    (∀ j, j ≤ s → GSTBadPair
        (gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
          (c s / 3^k + gstNavigationConstant (s+k) m) j)
        (gstDigit (c s / 3^k + gstNavigationConstant (s+k) m) j)) ∧
    GSTSeededAffineBadTrace
      (gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) (s+1))
      (c s * (gstNavigationConstant (s+k) m % 3^(s+1)) +
        (c s / 3^k + gstNavigationConstant (s+k) m % 3^(s+1)) / 3^(s+1) +
        4^(3^s) * (gstNavigationConstant (s+k) m / 3^(s+1))) := by
  have hseeded := (gst_omega_infiniteBadTrace_iff_seededAffine s k m).1 hbad
  refine ⟨?_, ?_⟩
  · intro j hj
    have h := hseeded j
    rw [op114_r7_first_block_digit s k m j hs hj,
      op114_r7_first_block_carry s k m j hs hj] at h
    exact h
  · have hshift := op114_r7_descent_shift s k m (s+1) hbad
    rw [op114_r7_block_memory s k m hs] at hshift
    exact hshift

/-- NEW.  The far tail carries no information: the seeded trace of the number `0` is always
bad, whatever the seed.  Hence a contradiction can never come from indices beyond the digits
of `X`; it must come from a cut with `X / 3^Q ≠ 0`. -/
theorem op114_r7_zero_trace_bad (D : Nat) : GSTSeededAffineBadTrace D 0 := by
  intro j
  have hd : gstDigit 0 j = 0 := by simp only [gstDigit, Nat.zero_div, Nat.zero_mod]
  show ¬ (gstDigit 0 j = 2 ∧ _)
  intro h
  rw [hd] at h
  exact absurd h.1 (by decide)

-- ============================================================================
-- §4  The base of the origin descent, and the world s = 1 made explicit
-- ============================================================================

/-- NEW.  BASE: a residue-two child origin terminates at its NULL gate (live L5209), so the
child zero set of every `m ≡ 2 (mod 3)` chart contains a gate (live L7226). -/
theorem op114_r7_base_child_gate (s k m : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) (hm2 : m % 3 = 2) :
    (GSTOmegaChildZeroSet s k m).Nonempty :=
  gst_omega_childZeroSet_nonempty_of_navigation_witness s k m
    (gst_navigation_constant_b2_witness (s+k) m (by omega) hm hm2)

/-- NEW.  The child zero set is exactly the child's Happy-Gate set (the converse direction of
L7226, by the definition of `gstOmega`). -/
theorem op114_r7_witness_of_child_gate (s k m j : Nat) (hj : j ∈ GSTOmegaChildZeroSet s k m) :
    GSTNavigationWitness (gstNavigationConstant (s+k) m) := by
  have hd : (gstOmega s k m j).childDigit = gstDigit (gstNavigationConstant (s+k) m) j := rfl
  have hc : (gstOmega s k m j).childCarry = gstCarry (gstNavigationConstant (s+k) m) j := rfl
  have hj' : (gstOmega s k m j).childDigit = 2 ∧
      ((gstOmega s k m j).childCarry = 0 ∨ (gstOmega s k m j).childCarry = 3) := hj
  refine ⟨j, hd.trans hj'.1, ?_⟩
  rcases hj'.2 with h0 | h3
  · right
    show gstSpaceAt (gstNavigationConstant (s+k) m) j = GSTSpace.null
    have h0' : gstCarry (gstNavigationConstant (s+k) m) j = 0 := hc.trans h0
    unfold gstSpaceAt
    rw [h0']
    decide
  · left
    show gstSpaceAt (gstNavigationConstant (s+k) m) j = GSTSpace.gstPlus
    have h3' : gstCarry (gstNavigationConstant (s+k) m) j = 3 := hc.trans h3
    unfold gstSpaceAt
    rw [h3']
    decide

/-- NEW.  The s = 1 charts: `c 1 = 7`, so the origin and seed of the affine parent are
`(z, δ) = (2,1), (0,3), (0,1)` at `k = 1, 2, 3` and `(0,0)` for `k ≥ 4` — at `k ≥ 4` the
parent trace is the UNSEEDED trace of `64 · Q(1+k, m)`. -/
theorem op114_r7_s1_chart_k1 : c 1 / 3^1 = 2 ∧ (4 * (c 1 % 3^1)) / 3^1 = 1 := by decide
theorem op114_r7_s1_chart_k2 : c 1 / 3^2 = 0 ∧ (4 * (c 1 % 3^2)) / 3^2 = 3 := by decide
theorem op114_r7_s1_chart_k3 : c 1 / 3^3 = 0 ∧ (4 * (c 1 % 3^3)) / 3^3 = 1 := by decide

theorem op114_r7_s1_chart_large (k : Nat) (hk : 4 ≤ k) :
    c 1 / 3^k = 0 ∧ (4 * (c 1 % 3^k)) / 3^k = 0 := by
  have hc : c 1 = 7 := by decide
  have h81 : 3^4 = 81 := by decide
  have hpow : 3^4 ≤ 3^k := Nat.pow_le_pow_of_le (by decide : 1 < 3) hk
  have hlt : 7 < 3^k := by omega
  rw [hc, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, Nat.div_eq_of_lt (by omega)⟩

/-- NEW.  On the residue-two boundary of the `s = 1` world (`k = 1` and `k = 3`) the child's
index-`0` gate does NOT transport: the parent is bad at index `0` (digit two, carry one). -/
theorem op114_r7_s1_r2_index0_bad_11 : GSTOmegaGatePolynomial (gstOmega 1 1 2 0) ≠ 0 := by decide
theorem op114_r7_s1_r2_index0_bad_13 : GSTOmegaGatePolynomial (gstOmega 1 3 2 0) ≠ 0 := by decide

/-- NEW.  The leftover state of the quarantined proof, exhibited on the chart `(1,1,1)`:
the child's gate sits at index `4` (digit two, carry three) while the parent is bad at
index `4` and at every index below `7`; the parent's own gate is at index `7`.  So every
hypothesis of the leftover context that speaks about index `4` (or any index `≤ 6`) is TRUE
on this chart, and no contradiction can be drawn from them. -/
theorem op114_r7_chart_111_child_gate :
    (gstOmega 1 1 1 4).childDigit = 2 ∧ (gstOmega 1 1 1 4).childCarry = 3 := by decide
theorem op114_r7_chart_111_bad_at_4 : GSTOmegaGatePolynomial (gstOmega 1 1 1 4) ≠ 0 := by decide
theorem op114_r7_chart_111_bad_prefix :
    ∀ j, j < 7 → GSTOmegaGatePolynomial (gstOmega 1 1 1 j) ≠ 0 := by decide
theorem op114_r7_chart_111_exit : GSTOmegaGatePolynomial (gstOmega 1 1 1 7) = 0 := by decide

-- ============================================================================
-- §5  The closing lemma (NOT PROVED) and what it would close
-- ============================================================================

/-- The single lemma that closes the gap: a complete-bad parent orbit leaves the child with no
Happy Gate at any index.  With L7226 (child witness → child gate) this is exactly residual
termination.  It is a definition, not an assumption of this file. -/
def op114_r7_closing_lemma : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    GSTOmegaInfiniteBadTrace s k m → ∀ j, j ∉ GSTOmegaChildZeroSet s k m

/-- NEW.  The closing lemma closes residual termination (one application of L7226). -/
theorem op114_r7_residual_termination_of_closing (hclosing : op114_r7_closing_lemma) :
    GSTResidualOmegaTermination := by
  intro s k m hs hk hm _ _ hchild hbad
  obtain ⟨j, hj⟩ := gst_omega_childZeroSet_nonempty_of_navigation_witness s k m hchild
  exact hclosing s k m hs hk hm hbad j hj

/-- NEW.  A sufficient form of the closing lemma in the descent's own terms: if in every world
some child gate is transportable through some cut (memory vanishing on its prefix, seed equal to
the child's cut carry), the closing lemma follows — by the transport theorem of §1 alone. -/
theorem op114_r7_closing_of_transportable_gate
    (h : ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → GSTNavigationWitness (gstNavigationConstant (s+k) m) →
      ∃ Q r, (((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^Q) % 3^(r+1) =
          (gstNavigationConstant (s+k) m / 3^Q) % 3^(r+1)) ∧
        (gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
          (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) Q =
          gstCarry (gstNavigationConstant (s+k) m) Q) ∧
        (gstDigit (gstNavigationConstant (s+k) m) (Q + r) = 2 ∧
          (gstCarry (gstNavigationConstant (s+k) m) (Q + r) = 0 ∨
            gstCarry (gstNavigationConstant (s+k) m) (Q + r) = 3))) :
    op114_r7_closing_lemma := by
  intro s k m hs hk hm hbad j hj
  obtain ⟨Q, r, hmem, hseed, hgate⟩ :=
    h s k m hs hk hm (op114_r7_witness_of_child_gate s k m j hj)
  exact absurd hbad (op114_r7_transport_kills_bad_trace s k m Q r hmem hseed hgate)

#print axioms op114_r7_shift_eq
#print axioms op114_r7_descent_shift
#print axioms op114_r7_transport_gate
#print axioms op114_r7_transport_kills_bad_trace
#print axioms op114_r7_first_block_digit
#print axioms op114_r7_first_block_carry
#print axioms op114_r7_block_memory
#print axioms op114_r7_descent_step
#print axioms op114_r7_zero_trace_bad
#print axioms op114_r7_base_child_gate
#print axioms op114_r7_witness_of_child_gate
#print axioms op114_r7_s1_chart_k1
#print axioms op114_r7_s1_chart_k2
#print axioms op114_r7_s1_chart_k3
#print axioms op114_r7_s1_chart_large
#print axioms op114_r7_s1_r2_index0_bad_11
#print axioms op114_r7_s1_r2_index0_bad_13
#print axioms op114_r7_chart_111_child_gate
#print axioms op114_r7_chart_111_bad_at_4
#print axioms op114_r7_chart_111_bad_prefix
#print axioms op114_r7_chart_111_exit
#print axioms op114_r7_residual_termination_of_closing
#print axioms op114_r7_closing_of_transportable_gate
