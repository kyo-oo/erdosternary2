-- Operation 114, seat R4 (wave 20): THE SECOND ROUTE from residual termination to the target — the retired
-- graph-witness route of ErdosTernary2.lean (the unlabelled block comment L7462-L7589), revived as a CONDITIONAL
-- law file, so that "R → target" is proved twice by two independent proofs (the first is D4's
-- `d4_target_of_termination`, gst-new/D4LevelZeroDescentLaw.lean; nothing here uses it).
--   (R)  GSTResidualOmegaTermination   ErdosTernary2.lean L7058: the repository's residual Ω∞ termination law
--   (T)  sz1Target                     SZ1ResidualFaceLaw.lean L43: every 4^K with K ≥ 5 owns a digit two at a row ≥ 1
-- MAIN RESULT: `op114_r4_sz1 (hT : GSTResidualOmegaTermination) : sz1Target`.  The route, in words:
--   R gives the residual Navigation lift (LIVE `gst_residual_navigation_lift_of_omega_termination`, L7066),
--   the lift gives a Navigation witness for every `Nav s b` with s, b ≥ 1, 3 ∤ b (LIVE
--   `gst_navigation_witness_all_of_residual`, L6013), the witness's digit two is a digit two of the FULL power
--   4^(3^s*b) at row s+1+j (L7499 on L7489 on L7464, revived below), hence every exponent k ≥ 5 divisible by 3
--   owns a bounded graph witness (L7511, revived under `hT`), hence every exponent a ≥ 5 has a digit two
--   (L7552, revived under `hT`), and the Boolean `hasTernaryTwo` hands over a row p with digit two; row 0 of
--   4^K is the digit 1, so p ≥ 1 (NEW bridge).
-- Repository mathematics only: ErdosTernary2.lean (hasTernaryTwo L195, even_case_a_mod3_2 L728, v3 L2537 and its
-- three laws L2550/L2557/L2573, hasTernaryTwo_of_digit L3414, modular_check_base L3489, carry/digit/space
-- L4766/L4769/L4778, graph witness L4822, carry laws L4828/L4889, cascade L4940, Navigation L5102/L5108, residual
-- lift L6004/L6013/L6092, termination and its lift L7058/L7066) and SZ1ResidualFaceLaw (sz1Target; its `digit3` is
-- GSTCanonicalSevenAxisBridge.digit3, `R / 3^p % 3`).  Tactics: exact, apply, refine, intro, obtain, rcases, rw,
-- by_cases, induction, subst, omega, decide, simp / simp only / simpa only.  No sorry / admit / axiom / native_decide /
-- set_option.
--
-- LABELS (every theorem of this file):
--   op114_r4_four_pow_lt_three_pow_twice       RESTATEMENT of L7464 `gst_four_pow_lt_three_pow_twice` (retired)
--   op114_r4_digit_two_position_lt_twice       RESTATEMENT of L7489 `gst_digit_two_position_lt_twice` (retired)
--   op114_r4_graph_witness_of_navigation       RESTATEMENT of L7499 `gst_graph_witness_of_navigation` (retired)
--   op114_r4_graph_witness_four_pow_div_three  RESTATEMENT of L7511 `gst_graph_witness_four_pow_div_three` (retired):
--                                               the dead `gst_residual_navigation_lift` (L7456, quarantined block) is
--                                               replaced by `gst_residual_navigation_lift_of_omega_termination hT`
--                                               (L7066, LIVE); `hT` is threaded as an explicit argument
--   op114_r4_even_universal                    RESTATEMENT of L7552 `erdos_ternary_2_even_universal` (retired), under
--                                               `hT`; the retired NAME is not reused because a LIVE theorem with
--                                               that name sits at L16963 (under a different hypothesis)
--   op114_r4_digit_of_hasTernaryTwo            NEW (the Boolean L195 yields a witnessed digit-two row)
--   op114_r4_sz1                               NEW (the bridge to the session's statement `sz1Target`)
-- The five revived proofs are copied verbatim except for the `op114_r4_` prefixes, the dead-reference replacement
-- with its `hT` threading, and four substitutions into a form that core Lean 4.33 (without Mathlib) proves as well,
-- so that the sandbox pre-check compiles the very same text the lane compiles (`ac_rfl` at L7582 IS a core tactic
-- in 4.33, Init/Tactics.lean, and is kept verbatim):
--   L7491 `by_contra hnot`            → `by_cases hnot : p < 2*k` with two bullets
--   L7495 `lt_of_lt_of_le`            → `Nat.lt_of_lt_of_le`
--   L7536 `norm_num at hk_eq`         → `simp only [Nat.pow_one] at hk_eq`
--   L7539 `by_contra hnot`            → `by_cases hnot : 1 < k / 3` with two bullets
--
-- THE HYPOTHESIS IS NOT PROVED.  `GSTResidualOmegaTermination` is an open statement of the repository.  This file
-- proves the target ONLY under that hypothesis and claims nothing unconditional.
import ErdosTernary2
import SZ1ResidualFaceLaw

/-! ## §1 The retired route (ErdosTernary2.lean L7462-L7589), revived -/

/-- Numerical ceiling used to bound every power-of-four graph witness.
LABEL: RESTATEMENT of `gst_four_pow_lt_three_pow_twice` (ErdosTernary2.lean L7464, retired block). -/
theorem op114_r4_four_pow_lt_three_pow_twice (k : Nat) (hk : 1 ≤ k) :
    4^k < 3^(2*k) := by
  have h4k_lt_9k : 4^k < 9^k := by
    have hstep : ∀ n ≥ 1, 4^n < 9^n := by
      intro n hn
      induction n with
      | zero => omega
      | succ q ih =>
          rw [Nat.pow_succ, Nat.pow_succ]
          by_cases hq : q = 0
          · simp only [hq, Nat.pow_zero]
            decide
          · have hq1 : 1 ≤ q := by omega
            have ih' : 4^q < 9^q := ih hq1
            have h9q : 0 < 9^q := Nat.pow_pos (by decide)
            have h1 : 4 * 4^q ≤ 4 * 9^q :=
              Nat.mul_le_mul_left _ (Nat.le_of_lt ih')
            have h2 : 4 * 9^q < 9 * 9^q :=
              Nat.mul_lt_mul_of_lt_of_le (by decide : 4 < 9)
                (Nat.le_refl _) h9q
            omega
    exact hstep k hk
  rw [show (9 : Nat) = 3^2 from by decide, ← Nat.pow_mul] at h4k_lt_9k
  exact h4k_lt_9k

/-- A digit two of `4^k` sits below row `2k` (rows `≥ 2k` are past the number, since `4^k < 3^(2k)`).
LABEL: RESTATEMENT of `gst_digit_two_position_lt_twice` (ErdosTernary2.lean L7489, retired block); `by_contra` is
written as `by_cases` and `lt_of_lt_of_le` as `Nat.lt_of_lt_of_le` (core-provable form). -/
theorem op114_r4_digit_two_position_lt_twice (k p : Nat) (hk : 1 ≤ k)
    (hd : gstDigit (4^k) p = 2) : p < 2*k := by
  by_cases hnot : p < 2*k
  · exact hnot
  · have hpow : 3^(2*k) ≤ 3^p :=
      Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega)
    have hlt : 4^k < 3^p :=
      Nat.lt_of_lt_of_le (op114_r4_four_pow_lt_three_pow_twice k hk) hpow
    have hdiv : 4^k / 3^p = 0 := Nat.div_eq_of_lt hlt
    simp [gstDigit, hdiv] at hd

/-- A Navigation witness of `Nav s b` is a bounded graph witness of the full power `4^(3^s*b)` at row `s+1+j`.
LABEL: RESTATEMENT of `gst_graph_witness_of_navigation` (ErdosTernary2.lean L7499, retired block). -/
theorem op114_r4_graph_witness_of_navigation
    (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0)
    (hnav : GSTNavigationWitness (gstNavigationConstant s b)) :
    ∃ p, GSTGraphWitness (4^(3^s*b)) (2*(3^s*b)) p := by
  obtain ⟨j, hQ⟩ := hnav
  have hfull := (gst_navigation_position_universal s b j hs hb hb3).2 hQ
  have hk : 1 ≤ 3^s*b :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hbound : s + 1 + j < 2*(3^s*b) :=
    op114_r4_digit_two_position_lt_twice (3^s*b) (s+1+j) hk hfull.1
  exact ⟨s+1+j, by exact ⟨by omega, hbound, hfull.1, hfull.2⟩⟩

/-- Every exponent `k ≥ 5` divisible by 3 owns a bounded graph witness of `4^k`, UNDER residual termination.
LABEL: RESTATEMENT of `gst_graph_witness_four_pow_div_three` (ErdosTernary2.lean L7511, retired block), with the dead
`gst_residual_navigation_lift` (L7456, quarantined block) replaced by `gst_residual_navigation_lift_of_omega_termination
hT` (L7066, LIVE) and `hT` threaded explicitly; `norm_num`/`by_contra` are written in core-provable form. -/
theorem op114_r4_graph_witness_four_pow_div_three
    (hT : GSTResidualOmegaTermination)
    (k : Nat) (hk : 5 ≤ k) (hk3 : k % 3 = 0) :
    ∃ p, GSTGraphWitness (4^k) (2*k) p := by
  have hkpos : 0 < k := by omega
  have hs : 1 ≤ v3 k := by
    rw [v3_succ_of_div3 k hkpos hk3]
    omega
  have hdvd : 3^(v3 k) ∣ k := pow_v3_dvd k hkpos
  have hmod : k % 3^(v3 k) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hk_eq : k = 3^(v3 k) * (k / 3^(v3 k)) := by
    have h := Nat.div_add_mod k (3^(v3 k))
    rw [hmod, Nat.add_zero] at h
    exact h.symm
  have hb : 1 ≤ k / 3^(v3 k) := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    rw [hz, Nat.mul_zero] at hk_eq
    omega
  have hb3 : (k / 3^(v3 k)) % 3 ≠ 0 := v3_maximal k hkpos
  have hdomain : 2 ≤ v3 k ∨ 1 < k / 3^(v3 k) := by
    by_cases hs2 : 2 ≤ v3 k
    · exact Or.inl hs2
    · right
      have hs1 : v3 k = 1 := by omega
      rw [hs1] at hk_eq
      simp only [Nat.pow_one] at hk_eq
      have hb' : 1 ≤ k / 3 := by simpa [hs1] using hb
      have hsmall : 1 < k / 3 := by
        by_cases hnot : 1 < k / 3
        · exact hnot
        · have hb_eq : k / 3 = 1 := by omega
          rw [hb_eq] at hk_eq
          omega
      simpa only [hs1, Nat.pow_one] using hsmall
  have hnav : GSTNavigationWitness
      (gstNavigationConstant (v3 k) (k / 3^(v3 k))) :=
    gst_navigation_witness_all_of_residual (gst_residual_navigation_lift_of_omega_termination hT)
      (v3 k) (k / 3^(v3 k)) hs hb hb3 hdomain
  have hgraph := op114_r4_graph_witness_of_navigation
    (v3 k) (k / 3^(v3 k)) hs hb hb3 hnav
  simpa only [← hk_eq] using hgraph

/-- Every `4^a` with `a ≥ 5` has a ternary digit two, UNDER residual termination (R).
LABEL: RESTATEMENT of `erdos_ternary_2_even_universal` (ErdosTernary2.lean L7552, retired block) under `hT`; the
retired name is not reused (a LIVE theorem of that name with a different hypothesis sits at L16963). -/
theorem op114_r4_even_universal (hT : GSTResidualOmegaTermination) (a : Nat) (ha : 5 ≤ a) :
    hasTernaryTwo (4^a) = true := by
  by_cases ha500 : a ≤ 500
  · exact modular_check_base a ha ha500
  · have hmodlt : a % 3 < 3 := Nat.mod_lt _ (by decide)
    by_cases hmod2 : a % 3 = 2
    · exact even_case_a_mod3_2 a hmod2
    · by_cases hmod0 : a % 3 = 0
      · obtain ⟨p, hp⟩ := op114_r4_graph_witness_four_pow_div_three hT a ha hmod0
        exact hasTernaryTwo_of_digit (4^a) p hp.2.2.1
      · have hmod1 : a % 3 = 1 := by omega
        have ham1 : 5 ≤ a - 1 := by omega
        have hamod : (a - 1) % 3 = 0 := by omega
        obtain ⟨p, hp⟩ :=
          op114_r4_graph_witness_four_pow_div_three hT (a-1) ham1 hamod
        have hCmod : gstCarry (4^(a-1)) p % 3 = 0 :=
          gstGoodSpace_carry_mod3_zero (4^(a-1)) p hp.2.2.2
        have hClt : gstCarry (4^(a-1)) p < 4 :=
          gstCarry_lt_four (4^(a-1)) p hp.1
        have hgood : gstCarry (4^(a-1)) p = 0 ∨
            gstCarry (4^(a-1)) p = 3 := by omega
        have hlift := gst_pure_lift_or_forced_cascade
          (4^(a-1)) p hp.1 hp.2.2.1 hgood
        have hd4 : gstDigit (4 * 4^(a-1)) p = 2 := by
          rcases hlift with h | h
          · exact h.1
          · exact h.1
        have hpow : 4 * 4^(a-1) = 4^a := by
          have hae : a = (a-1) + 1 := by omega
          calc
            4 * 4^(a-1) = 4^(a-1) * 4 := by ac_rfl
            _ = 4^((a-1)+1) := (Nat.pow_succ 4 (a-1)).symm
            _ = 4^a := by rw [← hae]
        rw [hpow] at hd4
        exact hasTernaryTwo_of_digit (4^a) p hd4

/-! ## §2 The bridge from the Boolean to the session's statement -/

/-- The repository's Boolean is witnessed: `hasTernaryTwo n = true` hands over a row `p` of `n` with digit two.
The proof descends the definition's own axis `n → n / 3` (ErdosTernary2.lean L195) by strong induction.
LABEL: NEW (core arithmetic on the repository's definition of `hasTernaryTwo`). -/
theorem op114_r4_digit_of_hasTernaryTwo (n : Nat) (h : hasTernaryTwo n = true) :
    ∃ p, n / 3^p % 3 = 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [hasTernaryTwo.eq_def] at h
    by_cases h0 : n = 0
    · rw [if_pos h0] at h
      simp at h
    · rw [if_neg h0] at h
      by_cases h2 : n % 3 = 2
      · exact ⟨0, by simp [h2]⟩
      · rw [if_neg h2] at h
        obtain ⟨p, hp⟩ := ih (n / 3) (Nat.div_lt_self (by omega) (by decide : 1 < 3)) h
        refine ⟨p + 1, ?_⟩
        have hstep : n / 3 ^ (p + 1) = n / 3 / 3 ^ p := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hstep]
        exact hp

/-- **(R) → (T)**, the second route: residual termination alone implies the target.  The revived crown gives the
Boolean of `4^K`; the witness lemma hands over a row `p` with digit two; row 0 of `4^K` carries the digit 1
(`4^K % 3 = 1` by `Nat.pow_mod`), so `p ≥ 1`; and `digit3 R p` is `R / 3^p % 3` by definition.
LABEL: NEW bridge (`op114_r4_even_universal` × `op114_r4_digit_of_hasTernaryTwo` × `Nat.pow_mod`), independent of
D4's `d4_target_of_termination`. -/
theorem op114_r4_sz1 (hT : GSTResidualOmegaTermination) : sz1Target := by
  intro K hK
  obtain ⟨p, hp⟩ := op114_r4_digit_of_hasTernaryTwo (4 ^ K) (op114_r4_even_universal hT K hK)
  refine ⟨p, ?_, ?_⟩
  · by_cases hp0 : p = 0
    · subst hp0
      rw [Nat.pow_zero, Nat.div_one] at hp
      have hmod : (4:Nat) ^ K % 3 = 1 := by simp [Nat.pow_mod]
      omega
    · omega
  · exact hp

#print axioms op114_r4_four_pow_lt_three_pow_twice
#print axioms op114_r4_digit_two_position_lt_twice
#print axioms op114_r4_graph_witness_of_navigation
#print axioms op114_r4_graph_witness_four_pow_div_three
#print axioms op114_r4_even_universal
#print axioms op114_r4_digit_of_hasTernaryTwo
#print axioms op114_r4_sz1
