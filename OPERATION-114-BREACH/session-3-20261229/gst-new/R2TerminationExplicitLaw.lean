/-
R2TerminationExplicitLaw.lean — seat R2 (wave 20), OPERATION 114.

STATUS (read this first): the three residual termination worlds are NOT proved unconditionally
here.  The quarantined monolith proofs (ErdosTernary2.lean L7351–L7437) close with a search
(`simp_all … <;> (first | contradiction | omega | aesop …)`); under the byte-exact R2 harness
that search leaves the goal `False` open with no pair of contradictory hypotheses (report R2 §2).
This file replaces the search by explicit steps as far as the repository's live lemmas reach:

  * NO theorem of this file has the bare statement `GSTResidualOmegaTermination`; every
    theorem whose name ends in `_of_lift`, `_of_worlds`, `_of_bad_reflection` carries that
    statement as an explicit hypothesis.  The commanded unconditional names
    `op114_r2_termination_s1/_s3/_stable` and `op114_r2_residual_termination` are therefore NOT
    declared (a name without its hypothesis would be a false receipt).
  * the worlds are proved EXPLICITLY from the residual Navigation lift (`GSTResidualNavigationLift`),
    hence from the repository's own prefix-one statement `GSTPrefixOneBadReflection` (L7629)
    through the live chain L7666 → L7924 (§4, §5); the only new arithmetic is "the parent prefix
    `c s % 3^k` has no Happy Gate below position `k` on the residual boundary" (§3);
  * the exact remaining statement is isolated as the seeded reflection (§6) and the applicability
    of the live zero-block transport on the residual boundary is tabulated by `decide` (§7);
  * the assembly of the three worlds is explicit and search-free (§5).

LABELS: every theorem is NEW unless marked RESTATEMENT.  No `sorry`, `axiom`, `native_decide`,
`set_option`.  Ingredient theorems of ErdosTernary2.lean are only applied, never restated.
Vocabulary: repository only.
-/
import ErdosTernary2

-- ============================================================================
-- §0 Elementary carry/digit facts from the definitions (explicit)
-- ============================================================================

/-- The carry coordinate at position zero is zero.  LABEL: NEW. -/
theorem op114_r2_carry_zero_at_zero (R : Nat) : gstCarry R 0 = 0 := by
  show (4 * (R % 3^0)) / 3^0 = 0
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]

/-- Below `3^p` the digit at `p` is zero.  LABEL: NEW. -/
theorem op114_r2_digit_lt_pow (N p : Nat) (hN : N < 3^p) : gstDigit N p = 0 := by
  show N / 3^p % 3 = 0
  rw [Nat.div_eq_of_lt hN, Nat.zero_mod]

/-- A GST+/NULL space label is exactly carry zero or carry three; this is the definition of
`gstSpaceAt` read backwards, with no divisibility or bound lemma.  LABEL: NEW. -/
theorem op114_r2_witness_carry (R p : Nat)
    (hspace : gstSpaceAt R p = GSTSpace.gstPlus ∨ gstSpaceAt R p = GSTSpace.null) :
    gstCarry R p = 0 ∨ gstCarry R p = 3 := by
  rcases hspace with hplus | hnull
  · right
    have h : (if gstCarry R p = 0 then GSTSpace.null
              else if gstCarry R p = 3 then GSTSpace.gstPlus else GSTSpace.altMinus)
             = GSTSpace.gstPlus := hplus
    by_cases h0 : gstCarry R p = 0
    · rw [if_pos h0] at h
      exact GSTSpace.noConfusion h
    · rw [if_neg h0] at h
      by_cases h3 : gstCarry R p = 3
      · exact h3
      · rw [if_neg h3] at h
        exact GSTSpace.noConfusion h
  · left
    have h : (if gstCarry R p = 0 then GSTSpace.null
              else if gstCarry R p = 3 then GSTSpace.gstPlus else GSTSpace.altMinus)
             = GSTSpace.null := hnull
    by_cases h0 : gstCarry R p = 0
    · exact h0
    · rw [if_neg h0] at h
      by_cases h3 : gstCarry R p = 3
      · rw [if_pos h3] at h
        exact GSTSpace.noConfusion h
      · rw [if_neg h3] at h
        exact GSTSpace.noConfusion h

/-- Taking a residue modulo `3^k` changes no carry at position `p ≤ k`.  LABEL: NEW. -/
theorem op114_r2_carry_residue (N k p : Nat) (hpk : p ≤ k) :
    gstCarry (N % 3^k) p = gstCarry N p := by
  show (4 * ((N % 3^k) % 3^p)) / 3^p = (4 * (N % 3^p)) / 3^p
  rw [Nat.mod_mod_of_dvd N (Nat.pow_dvd_pow 3 hpk)]

/-- Taking a residue modulo `3^k` changes no digit at position `p < k`
(uses the repository's `digit_identity`, L3958).  LABEL: NEW. -/
theorem op114_r2_digit_residue (N k p : Nat) (hpk : p < k) :
    gstDigit (N % 3^k) p = gstDigit N p := by
  have h1 : gstDigit (N % 3^k) p = ((N % 3^k) % 3^(p+1)) / 3^p % 3 := digit_identity (N % 3^k) p
  have h2 : gstDigit N p = (N % 3^(p+1)) / 3^p % 3 := digit_identity N p
  have hmod : (N % 3^k) % 3^(p+1) = N % 3^(p+1) :=
    Nat.mod_mod_of_dvd N (Nat.pow_dvd_pow 3 (by omega : p + 1 ≤ k))
  rw [h1, h2, hmod]

/-- A shifted tail `3^k * X` contributes nothing to a digit strictly below `k`.  LABEL: NEW. -/
theorem op114_r2_prefix_digit (c0 X k p : Nat) (hpk : p < k) :
    gstDigit (c0 + 3^k * X) p = gstDigit c0 p := by
  show (c0 + 3^k * X) / 3^p % 3 = c0 / 3^p % 3
  have hpow : 3^k = 3^p * 3^(k - p) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpos : 0 < 3^p := Nat.pow_pos (by decide)
  have hthree : 3^(k - p) * X % 3 = 0 := by
    have hsplit : 3^(k - p) = 3^((k - p - 1) + 1) := by congr 1; omega
    rw [hsplit, Nat.pow_succ]
    simp only [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mul, Nat.zero_mod]
  have hd : (c0 + 3^p * (3^(k - p) * X)) / 3^p = c0 / 3^p + 3^(k - p) * X :=
    Nat.add_mul_div_left _ _ hpos
  rw [hpow, Nat.mul_assoc, hd, Nat.add_mod, hthree, Nat.add_zero, Nat.mod_mod]

/-- A shifted tail `3^k * X` contributes nothing to a carry at position `p ≤ k`.  LABEL: NEW. -/
theorem op114_r2_prefix_carry (c0 X k p : Nat) (hpk : p ≤ k) :
    gstCarry (c0 + 3^k * X) p = gstCarry c0 p := by
  show (4 * ((c0 + 3^k * X) % 3^p)) / 3^p = (4 * (c0 % 3^p)) / 3^p
  congr 1
  have h0 : 3^k % 3^p = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hpk)
  simp only [Nat.add_mod, Nat.mul_mod, h0, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]

/-- The bad-pair shape at a position of the parent, written out.  LABEL: NEW. -/
def op114_r2_parent_gate (P p : Nat) : Prop :=
  gstDigit P p = 2 ∧ (gstCarry P p = 0 ∨ gstCarry P p = 3)

/-- Below the shift `k`, the parent `Q(s, 1 + 3^k m)` is the residue `c s % 3^k`: its digits and
carries there are those of `c s` itself.  LABEL: NEW. -/
theorem op114_r2_prefix_gate_free (s k m p : Nat) (hs : 1 ≤ s) (hpk : p < k)
    (hd : gstDigit (c s) p ≠ 2 ∨ (gstCarry (c s) p ≠ 0 ∧ gstCarry (c s) p ≠ 3)) :
    ¬ op114_r2_parent_gate (gstNavigationConstant s (1 + 3^k*m)) p := by
  simp only [op114_r2_parent_gate]
  rw [gst_navigation_affine_split s k m hs]
  rw [op114_r2_prefix_digit _ _ k p hpk, op114_r2_prefix_carry _ _ k p (by omega),
    op114_r2_digit_residue (c s) k p hpk, op114_r2_carry_residue (c s) k p (by omega)]
  intro hgate
  rcases hd with hd | hd
  · exact hd hgate.1
  · rcases hgate.2 with h0 | h3
    · exact hd.1 h0
    · exact hd.2 h3

-- ============================================================================
-- §1 The boundary carries no closed origin (explicit finite case split)
-- ============================================================================

/-- The residual boundary is disjoint from the closed-origin list; this is the converse of the
repository's `gst_origin_not_closed_boundary` (L5980) and is the same finite case split.
LABEL: NEW. -/
theorem op114_r2_boundary_not_closed (s k r : Nat)
    (hb : GSTResidualBoundary s k r) : ¬ GSTOriginClosed s k r := by
  intro hclosed
  simp only [GSTResidualBoundary, GSTOriginClosed, GSTLargePrefixClosed] at hb hclosed
  omega

-- ============================================================================
-- §2 Explicit bridge: a parent Navigation witness sits at or beyond the shift
-- ============================================================================

/-- EXPLICIT BRIDGE.  If the residual Navigation lift holds and the parent has no Happy Gate
below the shift `k`, then the parent orbit has a zero of the Ω∞ collision polynomial, so the
infinite bad trace is impossible.  Step (i) the lift hands a gate at some position `p`;
(ii) a position `p < k` is excluded by the prefix hypothesis; (iii) at `i = p - k` the parent
projection (L6925) identifies digit and carry with the Ω∞ coordinates; (iv) the gate polynomial
vanishes there (L6943) and the bad trace says it does not.  LABEL: NEW. -/
theorem op114_r2_no_bad_trace_of_lift (hlift : GSTResidualNavigationLift)
    (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hnot : ¬ GSTOriginClosed s k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m))
    (hpref : ∀ p, p < k → ¬ op114_r2_parent_gate (gstNavigationConstant s (1 + 3^k*m)) p) :
    ¬ GSTOmegaInfiniteBadTrace s k m := by
  intro hbad
  -- (i) the lift hands a Navigation witness for the parent
  obtain ⟨p, hd, hspace⟩ := hlift s k m hs hk hm hm3 hnot hchild
  have hC : gstCarry (gstNavigationConstant s (1 + 3^k*m)) p = 0 ∨
      gstCarry (gstNavigationConstant s (1 + 3^k*m)) p = 3 :=
    op114_r2_witness_carry _ _ hspace
  -- (ii) the witness cannot sit below the shift
  have hkp : k ≤ p := by
    rcases Nat.lt_or_ge p k with hlt | hge
    · exact absurd (And.intro hd hC) (hpref p hlt)
    · exact hge
  -- (iii) the parent projection at index i = p - k
  have hproj := gst_omega_parent_projection s k m (p - k) hs
  have hidx : k + (p - k) = p := by omega
  rw [hidx] at hproj
  have hdOmega : (gstOmega s k m (p - k)).parentDigit = 2 := hproj.1.symm.trans hd
  have hCOmega : (gstOmega s k m (p - k)).parentCarry = 0 ∨
      (gstOmega s k m (p - k)).parentCarry = 3 := by
    rcases hC with h0 | h3
    · left
      rw [← hproj.2]
      exact h0
    · right
      rw [← hproj.2]
      exact h3
  -- (iv) the gate polynomial vanishes at i, contradicting the bad trace there
  have hzero : GSTOmegaGatePolynomial (gstOmega s k m (p - k)) = 0 :=
    (gst_omega_gate_polynomial_zero_iff _).2 ⟨hdOmega, hCOmega⟩
  have hneq : GSTOmegaGatePolynomial (gstOmega s k m (p - k)) ≠ 0 := hbad (p - k)
  exact hneq hzero

-- ============================================================================
-- §3 The parent prefix is gate-free on the residual boundary (explicit arithmetic)
-- ============================================================================

/-- Level one: `c 1 = 7 = 21₃`; its digit two sits at position one with carry one, so no
position is a Happy Gate.  LABEL: NEW. -/
theorem op114_r2_prefix_c1 (p : Nat) :
    gstDigit (c 1) p ≠ 2 ∨ (gstCarry (c 1) p ≠ 0 ∧ gstCarry (c 1) p ≠ 3) := by
  rcases Nat.lt_or_ge p 2 with hlt | hge
  · have hp : p = 0 ∨ p = 1 := by omega
    rcases hp with rfl | rfl <;> decide
  · left
    have h9 : (9 : Nat) = 3^2 := by decide
    have hle : 3^2 ≤ 3^p := Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega : 2 ≤ p)
    have hlt7 : (7 : Nat) < 3^p := by omega
    have h7 : c 1 = 7 := rfl
    rw [h7, op114_r2_digit_lt_pow 7 p hlt7]
    decide

/-- The step equation of `c` as an equality (definitional).  LABEL: NEW. -/
theorem op114_r2_c_step (j : Nat) :
    c (j+2) = c (j+1) + 3^(j+2) * (c (j+1))^2 + 3^(2*(j+1)+1) * (c (j+1))^3 := rfl

/-- The recursion of `c` adds only multiples of `3^(s+1)` and `3^(2s+1)`: modulo any `M` dividing
both, `c (s+1)` and `c s` agree.  LABEL: NEW. -/
theorem op114_r2_c_mod_step (s M : Nat) (hs : 1 ≤ s) (h1 : M ∣ 3^((s+1) : Nat))
    (h2 : M ∣ 3^(2*s+1)) : c (s+1) % M = c s % M := by
  have hstep : c (s + 1) =
      c s + 3^(s+1) * (c s)^2 + 3^(2*s+1) * (c s)^3 := by
    have h := op114_r2_c_step (s - 1)
    rw [show s - 1 + 2 = (s - 1 + 1) + 1 from (Nat.add_assoc (s - 1) 1 1).symm,
      Nat.sub_add_cancel hs] at h
    exact h
  have hm1 : (3^((s+1) : Nat)) % M = 0 := Nat.mod_eq_zero_of_dvd h1
  have hm2 : (3^(2*s+1)) % M = 0 := Nat.mod_eq_zero_of_dvd h2
  rw [hstep]
  simp only [Nat.add_mod, Nat.mul_mod, hm1, hm2, Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
    Nat.mod_mod]

/-- From level three on, `c s` is `16 = 121₃` modulo `3^4` (induction on `s - 3`).  LABEL: NEW. -/
theorem op114_r2_c_mod81_aux (t : Nat) : c (3 + t) % 3^4 = 16 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hidx : 3 + (t + 1) = (3 + t) + 1 := (Nat.add_assoc 3 t 1).symm
    have hd1 : (3^4) ∣ 3^((3 + t) + 1) :=
      Nat.pow_dvd_pow 3 (Nat.succ_le_succ (Nat.le_add_right 3 t))
    have hd2 : (3^4) ∣ 3^(2 * (3 + t) + 1) :=
      Nat.pow_dvd_pow 3 (Nat.le_trans (by decide : (4 : Nat) ≤ 2 * 3 + 1)
        (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_add_right 3 t))))
    have hone : (1 : Nat) ≤ 3 + t := Nat.le_trans (by decide : (1 : Nat) ≤ 3) (Nat.le_add_right 3 t)
    rw [hidx, op114_r2_c_mod_step (3 + t) (3^4) hone hd1 hd2]
    exact ih

/-- From level three on, `c s` is `16 = 121₃` modulo `3^4`.  LABEL: NEW. -/
theorem op114_r2_c_mod81 (s : Nat) (hs : 3 ≤ s) : c s % 3^4 = 16 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  exact op114_r2_c_mod81_aux t

/-- From level four on, `c s` is `178 = 20121₃` modulo `3^5` (induction on `s - 4`).
LABEL: NEW. -/
theorem op114_r2_c_mod243_aux (t : Nat) : c (4 + t) % 3^5 = 178 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hidx : 4 + (t + 1) = (4 + t) + 1 := (Nat.add_assoc 4 t 1).symm
    have hd1 : (3^5) ∣ 3^((4 + t) + 1) :=
      Nat.pow_dvd_pow 3 (Nat.succ_le_succ (Nat.le_add_right 4 t))
    have hd2 : (3^5) ∣ 3^(2 * (4 + t) + 1) :=
      Nat.pow_dvd_pow 3 (Nat.le_trans (by decide : (5 : Nat) ≤ 2 * 4 + 1)
        (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_add_right 4 t))))
    have hone : (1 : Nat) ≤ 4 + t := Nat.le_trans (by decide : (1 : Nat) ≤ 4) (Nat.le_add_right 4 t)
    rw [hidx, op114_r2_c_mod_step (4 + t) (3^5) hone hd1 hd2]
    exact ih

/-- Modulo `3^5`, `c 3` is `97` and every later `c s` is `178`.  LABEL: NEW. -/
theorem op114_r2_c_mod243 (s : Nat) (hs : 3 ≤ s) :
    c s % 3^5 = 97 ∨ c s % 3^5 = 178 := by
  rcases Nat.lt_or_ge s 4 with hlt | hge
  · left
    have hs3 : s = 3 := by omega
    rw [hs3]
    decide
  · right
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge
    exact op114_r2_c_mod243_aux t

/-- Stable levels (`s ≥ 2`, `s ≠ 3`): below position four, `c s` is `70 = 2121₃` (`s = 2`) or
`16 = 121₃` (`s ≥ 4`; digits listed from position three down to zero); the digit twos at
positions one and three carry one and two, so no position below four is a Happy Gate.
LABEL: NEW. -/
theorem op114_r2_prefix_stable (s p : Nat) (hs : 2 ≤ s) (_hs3 : s ≠ 3) (hp : p ≤ 3) :
    gstDigit (c s) p ≠ 2 ∨ (gstCarry (c s) p ≠ 0 ∧ gstCarry (c s) p ≠ 3) := by
  have hmod : c s % 3^4 = 70 ∨ c s % 3^4 = 16 := by
    rcases Nat.lt_or_ge s 3 with hlt | hge
    · left
      have hs2 : s = 2 := by omega
      rw [hs2]
      decide
    · right
      exact op114_r2_c_mod81 s (by omega)
  rw [← op114_r2_digit_residue (c s) 4 p (by omega : p < 4),
    ← op114_r2_carry_residue (c s) 4 p (by omega : p ≤ 4)]
  have hp4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hmod with h | h
  · rw [h]
    rcases hp4 with rfl | rfl | rfl | rfl <;> decide
  · rw [h]
    rcases hp4 with rfl | rfl | rfl | rfl <;> decide

/-- Level three: the first seven positions of `c 3` carry no Happy Gate (its digit two at
position one has carry one).  LABEL: NEW. -/
theorem op114_r2_prefix_c3 (p : Nat) (hp : p ≤ 6) :
    gstDigit (c 3) p ≠ 2 ∨ (gstCarry (c 3) p ≠ 0 ∧ gstCarry (c 3) p ≠ 3) := by
  have hp7 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hp7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- World one: no Happy Gate in the parent prefix, for every shift `k ≥ 1`.  LABEL: NEW. -/
theorem op114_r2_prefix_gate_free_s1 (k m p : Nat) (_hk : 1 ≤ k) (hpk : p < k) :
    ¬ op114_r2_parent_gate (gstNavigationConstant 1 (1 + 3^k*m)) p :=
  op114_r2_prefix_gate_free 1 k m p (by decide) hpk (op114_r2_prefix_c1 p)

/-- Stable world: no Happy Gate in the parent prefix for `k ≤ 4`.  LABEL: NEW. -/
theorem op114_r2_prefix_gate_free_stable (s k m p : Nat) (hs : 2 ≤ s) (hs3 : s ≠ 3)
    (hk : k ≤ 4) (hpk : p < k) :
    ¬ op114_r2_parent_gate (gstNavigationConstant s (1 + 3^k*m)) p :=
  op114_r2_prefix_gate_free s k m p (by omega : 1 ≤ s) hpk
    (op114_r2_prefix_stable s p hs hs3 (by omega))

/-- World three: no Happy Gate in the parent prefix for `k ≤ 7`.  LABEL: NEW. -/
theorem op114_r2_prefix_gate_free_s3 (k m p : Nat) (hk : k ≤ 7) (hpk : p < k) :
    ¬ op114_r2_parent_gate (gstNavigationConstant 3 (1 + 3^k*m)) p :=
  op114_r2_prefix_gate_free 3 k m p (by decide) hpk (op114_r2_prefix_c3 p (by omega))

-- ============================================================================
-- §4 The three worlds, explicitly from the residual Navigation lift
-- ============================================================================

/-- World one from the lift.  LABEL: NEW (conditional on `GSTResidualNavigationLift`). -/
theorem op114_r2_termination_s1_of_lift (hlift : GSTResidualNavigationLift)
    (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hboundary : GSTResidualBoundary 1 k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (1+k) m)) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m :=
  op114_r2_no_bad_trace_of_lift hlift 1 k m (by decide) hk hm hm3
    (op114_r2_boundary_not_closed _ _ _ hboundary) hchild
    (fun p hpk => op114_r2_prefix_gate_free_s1 k m p hk hpk)

/-- World three from the lift.  LABEL: NEW (conditional on `GSTResidualNavigationLift`). -/
theorem op114_r2_termination_s3_of_lift (hlift : GSTResidualNavigationLift)
    (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hboundary : GSTResidualBoundary 3 k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (3+k) m)) :
    ¬ GSTOmegaInfiniteBadTrace 3 k m := by
  have hk7 : k ≤ 7 := by
    -- the second disjunct of the boundary is the only one with `s = 3`
    simp only [GSTResidualBoundary] at hboundary
    omega
  exact op114_r2_no_bad_trace_of_lift hlift 3 k m (by decide) hk hm hm3
    (op114_r2_boundary_not_closed _ _ _ hboundary) hchild
    (fun p hpk => op114_r2_prefix_gate_free_s3 k m p hk7 hpk)

/-- Stable world from the lift.  LABEL: NEW (conditional on `GSTResidualNavigationLift`). -/
theorem op114_r2_termination_stable_of_lift (hlift : GSTResidualNavigationLift)
    (s k m : Nat) (hs : 2 ≤ s) (hs3 : s ≠ 3)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hboundary : GSTResidualBoundary s k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m)) :
    ¬ GSTOmegaInfiniteBadTrace s k m := by
  have hk4 : k ≤ 4 := by
    simp only [GSTResidualBoundary] at hboundary
    omega
  exact op114_r2_no_bad_trace_of_lift hlift s k m (by omega : 1 ≤ s) hk hm hm3
    (op114_r2_boundary_not_closed _ _ _ hboundary) hchild
    (fun p hpk => op114_r2_prefix_gate_free_stable s k m p hs hs3 hk4 hpk)

-- ============================================================================
-- §5 Explicit assembly of the three worlds (search-free)
-- ============================================================================

/-- The residue `m % 3` with `3 ∤ m` is one or two.  LABEL: NEW. -/
theorem op114_r2_mod3_range (m : Nat) (hm3 : m % 3 ≠ 0) : m % 3 = 1 ∨ m % 3 = 2 := by
  have hlt : m % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with h | h | h
  · exact absurd h hm3
  · exact Or.inl h
  · exact Or.inr h

/-- EXPLICIT ASSEMBLY (the quarantined `gst_residual_omega_termination`, L7440, without the
three world proofs): the three worlds pay the residual termination law.  LABEL: NEW. -/
theorem op114_r2_residual_termination_of_worlds
    (hw1 : ∀ k m, 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary 1 k (m % 3) →
      GSTNavigationWitness (gstNavigationConstant (1+k) m) → ¬ GSTOmegaInfiniteBadTrace 1 k m)
    (hw3 : ∀ k m, 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary 3 k (m % 3) →
      GSTNavigationWitness (gstNavigationConstant (3+k) m) → ¬ GSTOmegaInfiniteBadTrace 3 k m)
    (hwst : ∀ s k m, 2 ≤ s → s ≠ 3 → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
      GSTResidualBoundary s k (m % 3) →
      GSTNavigationWitness (gstNavigationConstant (s+k) m) → ¬ GSTOmegaInfiniteBadTrace s k m) :
    GSTResidualOmegaTermination := by
  intro s k m hs hk hm hm3 hnot hchild
  -- the residue is one or two, so the boundary classification (L5980) applies
  have hboundary := gst_origin_not_closed_boundary s k (m % 3) hs hk
    (op114_r2_mod3_range m hm3) hnot
  rcases hboundary with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | hstable
  · exact hw1 k m hk hm hm3 (Or.inl ⟨rfl, hcase⟩) hchild
  · exact hw3 k m hk hm hm3 (Or.inr (Or.inl ⟨rfl, hcase⟩)) hchild
  · exact hwst s k m hstable.1 hstable.2.1 hk hm hm3 (Or.inr (Or.inr hstable)) hchild

/-- Residual termination from the residual Navigation lift: the three worlds of §4 assembled
by §5.  LABEL: NEW (conditional on `GSTResidualNavigationLift`). -/
theorem op114_r2_residual_termination_of_lift (hlift : GSTResidualNavigationLift) :
    GSTResidualOmegaTermination :=
  op114_r2_residual_termination_of_worlds
    (fun k m hk hm hm3 hb hchild => op114_r2_termination_s1_of_lift hlift k m hk hm hm3 hb hchild)
    (fun k m hk hm hm3 hb hchild => op114_r2_termination_s3_of_lift hlift k m hk hm hm3 hb hchild)
    (fun s k m hs hs3 hk hm hm3 hb hchild =>
      op114_r2_termination_stable_of_lift hlift s k m hs hs3 hk hm hm3 hb hchild)

/-- The three worlds under their R2 names, paid by the repository's prefix-one bad reflection
(`GSTPrefixOneBadReflection`, L7629) through the live chain
`gst_prefix_one_navigation_lift_of_bad_reflection` (L7666) →
`gst_residual_navigation_lift_of_prefix_one` (L7924).  LABEL: NEW (conditional). -/
theorem op114_r2_termination_s1_of_bad_reflection (hreflect : GSTPrefixOneBadReflection)
    (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hboundary : GSTResidualBoundary 1 k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (1+k) m)) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m :=
  op114_r2_termination_s1_of_lift
    (gst_residual_navigation_lift_of_prefix_one
      (gst_prefix_one_navigation_lift_of_bad_reflection hreflect))
    k m hk hm hm3 hboundary hchild

/-- World three paid by the prefix-one bad reflection.  LABEL: NEW (conditional). -/
theorem op114_r2_termination_s3_of_bad_reflection (hreflect : GSTPrefixOneBadReflection)
    (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hboundary : GSTResidualBoundary 3 k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (3+k) m)) :
    ¬ GSTOmegaInfiniteBadTrace 3 k m :=
  op114_r2_termination_s3_of_lift
    (gst_residual_navigation_lift_of_prefix_one
      (gst_prefix_one_navigation_lift_of_bad_reflection hreflect))
    k m hk hm hm3 hboundary hchild

/-- Stable world paid by the prefix-one bad reflection.  LABEL: NEW (conditional). -/
theorem op114_r2_termination_stable_of_bad_reflection (hreflect : GSTPrefixOneBadReflection)
    (s k m : Nat) (hs : 2 ≤ s) (hs3 : s ≠ 3)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hboundary : GSTResidualBoundary s k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m)) :
    ¬ GSTOmegaInfiniteBadTrace s k m :=
  op114_r2_termination_stable_of_lift
    (gst_residual_navigation_lift_of_prefix_one
      (gst_prefix_one_navigation_lift_of_bad_reflection hreflect))
    s k m hs hs3 hk hm hm3 hboundary hchild

/-- Residual termination paid by the prefix-one bad reflection.  The unconditional statement
`GSTResidualOmegaTermination` is NOT proved in this file: the reflection is the remaining
hypothesis.  LABEL: NEW (conditional). -/
theorem op114_r2_residual_termination_of_bad_reflection (hreflect : GSTPrefixOneBadReflection) :
    GSTResidualOmegaTermination :=
  op114_r2_residual_termination_of_lift
    (gst_residual_navigation_lift_of_prefix_one
      (gst_prefix_one_navigation_lift_of_bad_reflection hreflect))

-- ============================================================================
-- §6 The exact remaining statement: seeded reflection (no Ω∞ vocabulary)
-- ============================================================================

/-- A child Happy Gate at index `j`: digit two with carry zero or three.  LABEL: NEW. -/
def op114_r2_child_gate (T j : Nat) : Prop :=
  gstDigit T j = 2 ∧ (gstCarry T j = 0 ∨ gstCarry T j = 3)

/-- A seeded parent Happy Gate at index `i`: digit two of `X` with seeded carry zero or three.
LABEL: NEW. -/
def op114_r2_seeded_gate (D X i : Nat) : Prop :=
  gstDigit X i = 2 ∧ (gstAffineMulCarry 4 D X i = 0 ∨ gstAffineMulCarry 4 D X i = 3)

/-- A Navigation witness for the child is a child Happy Gate at some index
(L7226, unfolded).  LABEL: NEW. -/
theorem op114_r2_child_gate_of_witness (s k m : Nat)
    (hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m)) :
    ∃ j, op114_r2_child_gate (gstNavigationConstant (s+k) m) j := by
  obtain ⟨j, hj⟩ := gst_omega_childZeroSet_nonempty_of_navigation_witness s k m hchild
  exact ⟨j, hj⟩

/-- The bad trace says exactly that the seeded parent `X = c s / 3^k + 4^(3^s) Q(s+k, m)` with
seed `(4 * (c s % 3^k)) / 3^k` has no seeded Happy Gate at any index
(L7040, L6943, L7276, definitions unfolded).  LABEL: NEW. -/
theorem op114_r2_no_bad_trace_iff_seeded_gate (s k m : Nat) :
    ¬ GSTOmegaInfiniteBadTrace s k m ↔
      ∃ i, op114_r2_seeded_gate ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) i := by
  constructor
  · intro hno
    obtain ⟨i, hi⟩ := (gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty s k m).1 hno
    obtain ⟨hd, hC⟩ := (gst_omega_gate_polynomial_zero_iff (gstOmega s k m i)).1 hi
    refine ⟨i, hd, ?_⟩
    exact hC
  · intro ⟨i, hd, hC⟩ hbad
    have hzero : GSTOmegaGatePolynomial (gstOmega s k m i) = 0 :=
      (gst_omega_gate_polynomial_zero_iff _).2 ⟨hd, hC⟩
    exact hbad i hzero

/-- Seeded reflection for a residual chart `(s, k)`: a child Happy Gate somewhere forces a seeded
parent Happy Gate somewhere.  On the residual boundary this single statement is equivalent to
the termination world at `(s, k)`.  LABEL: NEW. -/
def op114_r2_seeded_reflection (s k m : Nat) : Prop :=
    (∃ j, op114_r2_child_gate (gstNavigationConstant (s+k) m) j) →
    ∃ i, op114_r2_seeded_gate ((4 * (c s % 3^k)) / 3^k)
      (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) i

/-- The world at `(s, k)` and the seeded reflection at `(s, k)` are the same statement.
LABEL: NEW. -/
theorem op114_r2_world_iff_reflection (s k : Nat) :
    (∀ m, 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary s k (m % 3) →
        GSTNavigationWitness (gstNavigationConstant (s+k) m) → ¬ GSTOmegaInfiniteBadTrace s k m) ↔
      ∀ m, 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary s k (m % 3) → op114_r2_seeded_reflection s k m := by
  constructor
  · intro hworld m hm hm3 hb
    intro hgate
    have hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m) := by
      obtain ⟨j, hd, hC⟩ := hgate
      -- the space label is read off the carry from the definition of `gstSpaceAt`
      rcases hC with h0 | h3
      · refine ⟨j, hd, Or.inr ?_⟩
        show (if gstCarry (gstNavigationConstant (s+k) m) j = 0 then GSTSpace.null
              else if gstCarry (gstNavigationConstant (s+k) m) j = 3 then GSTSpace.gstPlus
              else GSTSpace.altMinus) = GSTSpace.null
        rw [if_pos h0]
      · refine ⟨j, hd, Or.inl ?_⟩
        show (if gstCarry (gstNavigationConstant (s+k) m) j = 0 then GSTSpace.null
              else if gstCarry (gstNavigationConstant (s+k) m) j = 3 then GSTSpace.gstPlus
              else GSTSpace.altMinus) = GSTSpace.gstPlus
        rw [if_neg (by rw [h3]; exact (by decide : (3 : Nat) ≠ 0)), if_pos h3]
    exact (op114_r2_no_bad_trace_iff_seeded_gate s k m).1 (hworld m hm hm3 hb hchild)
  · intro hreflect m hm hm3 hb hchild hbad
    -- a bad trace leaves no seeded gate anywhere …
    have hnone : ¬ ∃ i, op114_r2_seeded_gate ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) i :=
      fun hex => (op114_r2_no_bad_trace_iff_seeded_gate s k m).2 hex hbad
    -- … while the reflection produces one from the child witness
    exact hnone (hreflect m hm hm3 hb (op114_r2_child_gate_of_witness s k m hchild))

-- ============================================================================
-- §7 Where the live zero-block transport applies on the residual boundary (`decide` facts)
-- ============================================================================

/-- World one, shifts one to three (the `r = 2` residual cases): the margin hypothesis of the
live transport (L7108) fails.  LABEL: NEW. -/
theorem op114_r2_s1_margin_fails :
    ¬ (4 * (c 1 % 3^1) < 3^1) ∧ ¬ (4 * (c 1 % 3^2) < 3^2) ∧ ¬ (4 * (c 1 % 3^3) < 3^3) := by
  decide

/-- World one, shifts from four on (`r = 1` only): the margin holds and `c 1 / 3^k = 0`, so the
live transport applies exactly to a child gate at index zero or one.  LABEL: NEW. -/
theorem op114_r2_s1_margin_holds :
    (4 * (c 1 % 3^4) < 3^4) ∧ c 1 / 3^4 = 0 := by
  decide

/-- Stable world, level two: the margin fails for every shift `k ≤ 4`.  LABEL: NEW. -/
theorem op114_r2_s2_margin_fails :
    ¬ (4 * (c 2 % 3^1) < 3^1) ∧ ¬ (4 * (c 2 % 3^2) < 3^2) ∧ ¬ (4 * (c 2 % 3^3) < 3^3) ∧
      ¬ (4 * (c 2 % 3^4) < 3^4) := by
  decide

/-- World three: the margin fails at shifts one, two, three, five.  LABEL: NEW. -/
theorem op114_r2_s3_margin_fails :
    ¬ (4 * (c 3 % 3^1) < 3^1) ∧ ¬ (4 * (c 3 % 3^2) < 3^2) ∧ ¬ (4 * (c 3 % 3^3) < 3^3) ∧
      ¬ (4 * (c 3 % 3^5) < 3^5) := by
  decide

/-- World three, shift four: the margin holds but `c 3 / 3^4` is not divisible by three, so the
zero-block hypothesis of the live transport fails already at index zero.  LABEL: NEW. -/
theorem op114_r2_s3_k4_zero_block_fails :
    (4 * (c 3 % 3^4) < 3^4) ∧ (c 3 / 3^4) % 3^1 ≠ 0 := by
  decide

/-- World three, shift six: the live transport applies only to a child gate at index zero.
LABEL: NEW. -/
theorem op114_r2_s3_k6_transport_index :
    (4 * (c 3 % 3^6) < 3^6) ∧ (c 3 / 3^6) % 3^1 = 0 ∧ (c 3 / 3^6) % 3^2 ≠ 0 := by
  decide

/-- World three, shift seven: the margin holds but the zero-block hypothesis fails at index zero.
LABEL: NEW. -/
theorem op114_r2_s3_k7_zero_block_fails :
    (4 * (c 3 % 3^7) < 3^7) ∧ (c 3 / 3^7) % 3^1 ≠ 0 := by
  decide

/-- Stable world, shift four at level three and beyond (`c s % 3^4 = 16`, so `c s / 3^4` is one
or two modulo three): the margin holds but the zero-block hypothesis fails at index zero.
LABEL: NEW. -/
theorem op114_r2_stable_k4_zero_block_fails (s : Nat) (hs : 3 ≤ s) :
    4 * (c s % 3^4) < 3^4 ∧ (c s / 3^4) % 3^1 ≠ 0 := by
  have hmod := op114_r2_c_mod81 s hs
  constructor
  · rw [hmod]
    decide
  · rw [Nat.pow_one, digit_identity (c s) 4]
    rcases op114_r2_c_mod243 s hs with h | h <;> rw [h] <;> decide

/-- SAME-INDEX TRANSPORT IS FALSE.  At the residual chart `(s, k, m) = (1, 1, 1)` the child
`Q(2, 1)` has its first Happy Gate at index four, while the seeded parent
`c 1 / 3 + 4^(3^1) Q(2, 1)` with seed `(4 * (c 1 % 3^1)) / 3^1 = 1` has NO seeded Happy Gate at
index four (its first one is at index seven).  Hence a contradiction between "bad child at the
witness index" and "bad parent everywhere" cannot be read off at the same index: the quarantined
proof's `hj` and `hbadChild` are facts about different graph positions.  LABEL: NEW (`decide`). -/
theorem op114_r2_same_index_transport_fails :
    gstDigit (gstNavigationConstant (1+1) 1) 4 = 2 ∧
      (gstCarry (gstNavigationConstant (1+1) 1) 4 = 0 ∨
        gstCarry (gstNavigationConstant (1+1) 1) 4 = 3) ∧
    ¬ (gstDigit (c 1 / 3^1 + 4^(3^1) * gstNavigationConstant (1+1) 1) 4 = 2 ∧
      (gstAffineMulCarry 4 ((4 * (c 1 % 3^1)) / 3^1)
          (c 1 / 3^1 + 4^(3^1) * gstNavigationConstant (1+1) 1) 4 = 0 ∨
       gstAffineMulCarry 4 ((4 * (c 1 % 3^1)) / 3^1)
          (c 1 / 3^1 + 4^(3^1) * gstNavigationConstant (1+1) 1) 4 = 3)) := by
  decide

/-- The parent of the same chart does have a seeded Happy Gate — at index seven, not at the
child's index four.  LABEL: NEW (`decide`). -/
theorem op114_r2_parent_gate_elsewhere :
    gstDigit (c 1 / 3^1 + 4^(3^1) * gstNavigationConstant (1+1) 1) 7 = 2 ∧
      gstAffineMulCarry 4 ((4 * (c 1 % 3^1)) / 3^1)
        (c 1 / 3^1 + 4^(3^1) * gstNavigationConstant (1+1) 1) 7 = 0 := by
  decide

-- ============================================================================
-- §8 Axiom audit
-- ============================================================================

#print axioms op114_r2_carry_zero_at_zero
#print axioms op114_r2_digit_lt_pow
#print axioms op114_r2_witness_carry
#print axioms op114_r2_carry_residue
#print axioms op114_r2_digit_residue
#print axioms op114_r2_prefix_digit
#print axioms op114_r2_prefix_carry
#print axioms op114_r2_prefix_gate_free
#print axioms op114_r2_boundary_not_closed
#print axioms op114_r2_no_bad_trace_of_lift
#print axioms op114_r2_prefix_c1
#print axioms op114_r2_c_step
#print axioms op114_r2_c_mod_step
#print axioms op114_r2_c_mod81_aux
#print axioms op114_r2_c_mod81
#print axioms op114_r2_c_mod243_aux
#print axioms op114_r2_c_mod81
#print axioms op114_r2_c_mod243
#print axioms op114_r2_prefix_stable
#print axioms op114_r2_prefix_c3
#print axioms op114_r2_prefix_gate_free_s1
#print axioms op114_r2_prefix_gate_free_stable
#print axioms op114_r2_prefix_gate_free_s3
#print axioms op114_r2_termination_s1_of_lift
#print axioms op114_r2_termination_s3_of_lift
#print axioms op114_r2_termination_stable_of_lift
#print axioms op114_r2_mod3_range
#print axioms op114_r2_residual_termination_of_worlds
#print axioms op114_r2_residual_termination_of_lift
#print axioms op114_r2_termination_s1_of_bad_reflection
#print axioms op114_r2_termination_s3_of_bad_reflection
#print axioms op114_r2_termination_stable_of_bad_reflection
#print axioms op114_r2_residual_termination_of_bad_reflection
#print axioms op114_r2_child_gate_of_witness
#print axioms op114_r2_no_bad_trace_iff_seeded_gate
#print axioms op114_r2_world_iff_reflection
#print axioms op114_r2_s1_margin_fails
#print axioms op114_r2_s1_margin_holds
#print axioms op114_r2_s2_margin_fails
#print axioms op114_r2_s3_margin_fails
#print axioms op114_r2_s3_k4_zero_block_fails
#print axioms op114_r2_s3_k6_transport_index
#print axioms op114_r2_s3_k7_zero_block_fails
#print axioms op114_r2_stable_k4_zero_block_fails
#print axioms op114_r2_same_index_transport_fails
#print axioms op114_r2_parent_gate_elsewhere
