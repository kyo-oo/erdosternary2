-- Operation 114, seat PY (alien attack on the residual face, GST-only): RESIDUAL FACE LAWS.
-- Repository mathematics only: the monolith (ErdosTernary2.lean), GSTTailFFourthDimension.lean,
-- GSTGraphV2OmegaWaveLaw.lean, and the kernel-checked law modules PDDivisionDDecimationLaw,
-- S4OdometerCutLaw, PADivisionAForcingLaw (imported by module name).  Every theorem below is a
-- reduction of one of the six open statements named in the seat brief; the open content that
-- remains is stated in operation-114/reports/PY.md, never assumed here.
-- Tactics: exact, intro, refine, obtain, rcases, rw, omega, by_cases, by_contra on decidable-free
-- goals.  No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import GSTTailFFourthDimension
import GSTGraphV2OmegaWaveLaw
import GSTClimbInfiniteFamily
import PDDivisionDDecimationLaw
import S4OdometerCutLaw
import PADivisionAForcingLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## §0 Digit-two reading of the cut-word inequalities -/

/-- Remainder of a multiple plus a small part. -/
theorem op114_py_mod_split (a b r : Nat) (h : r < a) : (a * b + r) % a = r := by
  rw [Nat.mul_comm a b, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- The top-third remainder. -/
theorem op114_py_lower_bound_aux (j b r : Nat) (hr : r < 3^j) :
    (3^(j+1) * b + (2 * 3^j + r)) % 3^(j+1) = 2 * 3^j + r := by
  have hpow : 3^(j+1) = 3^j * 3 := Nat.pow_succ 3 j
  rw [op114_py_mod_split]
  rw [hpow]
  omega

/-- A digit two at row `j` is exactly the primitive's "top third" inequality. -/
theorem op114_py_lower_bound_of_digit_two (N j : Nat) (h : gstDigit N j = 2) :
    2 * 3^j ≤ N % 3^(j+1) := by
  have h' : N / 3^j % 3 = 2 := h
  have hq : N / 3^j = 3 * (N / 3^j / 3) + 2 := by
    have h1 := Nat.div_add_mod (N / 3^j) 3
    rw [h'] at h1
    exact h1.symm
  have hdm : N = 3^j * (N / 3^j) + N % 3^j := by
    have h1 := Nat.div_add_mod N (3^j)
    exact h1.symm
  rw [hq] at hdm
  have hlt : N % 3^j < 3^j := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hpow : 3^(j+1) = 3^j * 3 := Nat.pow_succ 3 j
  have hkey : 3^(j+1) * (N / 3^j / 3) + (2 * 3^j + N % 3^j) = N := by
    rw [hpow]
    have hm : 3^j * 3 * (N / 3^j / 3) = 3^j * (3 * (N / 3^j / 3)) := Nat.mul_assoc (3^j) 3 _
    have hm2 : 3^j * (3 * (N / 3^j / 3) + 2) = 3^j * (3 * (N / 3^j / 3)) + 3^j * 2 :=
      Nat.mul_add _ _ _
    rw [hm]
    omega
  have hmod := op114_py_lower_bound_aux j (N / 3^j / 3) (N % 3^j) hlt
  rw [hkey] at hmod
  rw [hmod]
  omega

/-- ROW PRIMITIVE ⟸ POWER DIGIT TWO.  The sheet-zero family's entire carried content is the
statement that every hard-family core above the kernel base owns a digit two above row zero:
`omegaCutWord 0 core` is the Navigation constant `Nav(0,core)` (PD L64) and its row-`p-1` digit is
digit `p` of the power `4^core` (S4 bridge). -/
theorem op114_py_row_primitive_of_power_digit_two
    (h : ∀ core : Nat, 500 < core → ¬ 3 ∣ core → (core % 9 = 1 ∨ core % 9 = 4) →
      ∃ p : Nat, 1 ≤ p ∧ digit3 (4^core) p = 2) :
    GSTTailFFourthDimension.tailF_row_primitive := by
  intro core hK hfree hc14
  obtain ⟨p, hp, hd⟩ := h core hK hfree hc14
  refine ⟨p - 1, ?_⟩
  rw [op114_pd_omega_cut_word_eq_navigation]
  have hb2 : gstNavigationConstant 0 core / 3^(p-1) % 3 = 4^core / 3^p % 3 := by
    have hb := op114_s4_navigation_digit_is_power_digit 0 core (p - 1)
    unfold gstDigitS at hb
    rw [show 0 + (p - 1) + 1 = p from by omega, Nat.pow_zero, Nat.one_mul] at hb
    exact hb
  unfold digit3 at hd
  exact op114_py_lower_bound_of_digit_two _ _ (by unfold gstDigit; rw [hb2, hd])

/-- ROW PRIMITIVE ⟸ NO CANTORIAN SHEET-ZERO CORE.  Through PA's digit-two extraction
(`op114_pa_exists_digit_two_of_not_cantorian`, PA L202) the row primitive follows from the
absence of a Cantorian power `4^core` on the hard family. -/
theorem op114_py_row_primitive_of_not_cantorian
    (h : ∀ core : Nat, 500 < core → ¬ 3 ∣ core → (core % 9 = 1 ∨ core % 9 = 4) →
      ¬ GSTClimbInfiniteFamily.CantorianPower core) :
    GSTTailFFourthDimension.tailF_row_primitive :=
  op114_py_row_primitive_of_power_digit_two (fun core hK hfree hc14 =>
    op114_pa_exists_digit_two_of_not_cantorian core (h core hK hfree hc14))

/-! ## §2 The tower primitive (residual family) and the terminal input -/

/-- THE TERMINAL INPUT ⟸ ROW PRIMITIVE + RESIDUAL Ω TERMINATION.  On the tower family
(`s ≥ 1`, `K = 3^s * core`, `K > 500`) every gate and dodge clause of the shadow package is
dispensed with: residual Ω termination gives the residual Navigation lift (L7066), hence a
Navigation witness for `Nav(s,core)` (L6013; the domain clause `(2 ≤ s ∨ 1 < core)` holds because
`K > 500`), and the witness row `j` is digit `s+1+j` of the power (S4 bridge). -/
theorem op114_py_tailF_of_row_and_termination
    (hRow : GSTTailFFourthDimension.tailF_row_primitive)
    (hterm : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF := by
  intro K hK hshadow
  obtain ⟨s, core, hKsc, hfree, hres, hA, hB1, hB2, hC, hD⟩ := hshadow
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · have hc14 : core % 9 = 1 ∨ core % 9 = 4 := by
      rcases hres with h4 | ⟨_, h1⟩ | ⟨h1s, h7⟩
      · exact Or.inr h4
      · exact Or.inl h1
      · exact absurd h1s (by omega)
    rw [Nat.pow_zero, Nat.one_mul] at hKsc
    have hKc : 500 < core := by rw [← hKsc]; exact hK
    obtain ⟨j, hj⟩ := hRow core hKc hfree hc14
    refine ⟨1+j, ?_⟩
    rw [hKsc]
    exact GSTGraphV2OmegaWaveLaw.omega_row_level_digit_two core j hj
  · have hcore : 1 ≤ core := by
      rcases Nat.eq_zero_or_pos core with h0 | h0
      · rw [h0, Nat.mul_zero] at hKsc
        omega
      · exact h0
    have hdom : 2 ≤ s ∨ 1 < core := by
      by_cases hs2 : s = 1
      · rw [hs2] at hKsc
        rcases Nat.lt_or_ge 1 core with h | h
        · exact Or.inr h
        · omega
      · exact Or.inl (by omega)
    have hm3 : core % 3 ≠ 0 := fun h0 => hfree (Nat.dvd_of_mod_eq_zero h0)
    obtain ⟨j, hj, hsp⟩ := gst_navigation_witness_all_of_residual
      (gst_residual_navigation_lift_of_omega_termination hterm) s core hs1 hcore hm3 hdom
    refine ⟨s + 1 + j, ?_⟩
    rw [hKsc]
    have hb2 := op114_s4_navigation_digit_is_power_digit s core j
    unfold gstDigitS at hb2
    unfold gstDigit at hj
    rw [hj] at hb2
    rw [show s + 1 + j = s + j + 1 from by omega]
    unfold digit3
    exact hb2.symm

/-- TOWER PRIMITIVE ⟸ RESIDUAL Ω TERMINATION + THE LOW-ROW CONDITION.  Under the tower dodge the
witness row supplied by the Navigation chain cannot lie in rows `2..s` (the dodge is the top-third
inequality for the scaled diagonal, which coincides with `Nav(s,core)` below row `s+1`: PD L64/L70/L89),
so only rows `0`, `1` and the window row `s+1` have to be excluded by hand.  Those three rows are
decided by the residue of the core alone (report PY.md §4). -/
theorem op114_py_tower_primitive_of_termination_and_window
    (hterm : GSTResidualOmegaTermination)
    (hwin : ∀ s core : Nat, 1 ≤ s → (core % 9 = 4 ∨ core % 9 = 7) →
      gstDigit (gstNavigationConstant s core) 0 ≠ 2 ∧
      gstDigit (gstNavigationConstant s core) 1 ≠ 2 ∧
      gstDigit (gstNavigationConstant s core) (s+1) ≠ 2) :
    GSTTailFFourthDimension.tailF_tower_primitive := by
  intro s core hs1 hfree hres hD
  have hcore : 1 ≤ core := by rcases hres with h | h <;> omega
  have hm3 : core % 3 ≠ 0 := fun h0 => hfree (Nat.dvd_of_mod_eq_zero h0)
  obtain ⟨j, hj, hsp⟩ := gst_navigation_witness_all_of_residual
    (gst_residual_navigation_lift_of_omega_termination hterm) s core hs1 hcore hm3
    (Or.inr (by rcases hres with h | h <;> omega))
  have hwj := hwin s core hs1 hres
  have hlow : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ s + 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro he
      rw [he] at hj
      exact hwj.1 hj
    · intro he
      rw [he] at hj
      exact hwj.2.1 hj
    · intro he
      rw [he] at hj
      exact hwj.2.2 hj
  have hdodge : ∀ i : Nat, 2 ≤ i → i ≤ s → gstDigit (gstNavigationConstant s core) i ≠ 2 := by
    intro i hi his hi2
    have hd := op114_py_lower_bound_of_digit_two (gstNavigationConstant s core) i hi2
    have hcd : GSTGraphV2OmegaWaveLaw.omegaCutWord s 1 * core = GSTTowerFire.c s * core := by
      rw [op114_pd_omega_cut_word_eq_navigation, op114_pd_tower_c_eq_navigation]
    rw [hcd] at hD
    have hD' : (GSTTowerFire.c s * core) % 3^(i+1) < 2 * 3^i := hD (i+1) (by omega) (by omega)
    have hdvd : 3^(i+1) ∣ 3^(s+1) := ⟨3^(s-i), by rw [← Nat.pow_add]; congr 1; omega⟩
    have h1 : gstNavigationConstant s core % 3^(i+1) = (GSTTowerFire.c s * core) % 3^(i+1) := by
      rw [← Nat.mod_mod_of_dvd (gstNavigationConstant s core) hdvd, op114_pd_cut_diagonal s core,
        Nat.mod_mod_of_dvd _ hdvd]
    rw [h1] at hd
    omega
  have hdj : ¬ (2 ≤ j ∧ j ≤ s) := fun hh => hdodge j hh.1 hh.2 hj
  have hge : s + 2 ≤ j := by omega
  refine ⟨j, hge, ?_⟩
  rw [op114_pd_omega_cut_word_eq_navigation]
  exact op114_py_lower_bound_of_digit_two _ _ hj

/-! ## §3 The residual boundary is the open face, exactly -/

/-- The boundary shape and non-closure are the same condition (the converse of L5980). -/
theorem op114_py_not_closed_of_boundary (s k r : Nat) (hb : GSTResidualBoundary s k r) :
    ¬ GSTOriginClosed s k r := by
  rcases hb with ⟨hs1, hr1⟩ | ⟨hs3, hk7, hn2, hn4, hn6⟩ | ⟨hs2, hs3, hk4, hn2⟩
  · subst hs1
    intro hc
    simp only [GSTOriginClosed, GSTLargePrefixClosed] at hc
    omega
  · subst hs3
    intro hc
    simp only [GSTOriginClosed, GSTLargePrefixClosed] at hc
    omega
  · intro hc
    simp only [GSTOriginClosed, GSTLargePrefixClosed] at hc
    omega

/-- RESIDUAL Ω TERMINATION, BOUNDARY FORM: exactly the three residual worlds. -/
theorem op114_py_termination_iff_boundary : GSTResidualOmegaTermination ↔
    ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
      GSTResidualBoundary s k (m % 3) →
      GSTNavigationWitness (gstNavigationConstant (s+k) m) →
      ¬ GSTOmegaInfiniteBadTrace s k m := by
  constructor
  · intro h s k m hs hk hm hm3 hb hw
    exact h s k m hs hk hm hm3 (op114_py_not_closed_of_boundary s k _ hb) hw
  · intro h s k m hs hk hm hm3 hnc hw
    apply h s k m hs hk hm hm3 ?_ hw
    refine gst_origin_not_closed_boundary s k (m % 3) hs hk ?_ hnc
    have h3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
    exact h3

/-- THE INFINITE-SUPPORT BRIDGE IS THE LEVEL-ONE TERMINATION.  `GSTCanonicalResidualInfiniteSupportBridgeS`
(L15941) holds iff residual Ω termination holds at `k = 1` for every origin (the `k = 1` origins are never
closed).  Forward: the repository consumer L15952; backward: a bad trace would force infinite ternary
support of an ordinary natural, contradicted by L14056. -/
theorem op114_py_bridge_iff_termination_level_one :
    GSTCanonicalResidualInfiniteSupportBridgeS ↔
      (∀ s n, 1 ≤ s → 1 ≤ n → n % 3 ≠ 0 →
        GSTNavigationWitness (gstNavigationConstant (s+1) n) →
        ¬ GSTOmegaInfiniteBadTrace s 1 n) := by
  constructor
  · intro h s n hs hn hn3 hw
    exact gst_residual_prefix_one_no_bad_of_infinite_support_bridgeS h s n hs hn hn3 hw
  · intro h s n hs hn hn3 hw hbad
    exact (h s n hs hn hn3 hw hbad).elim

/-- RESIDUAL Ω TERMINATION ⟹ THE BRIDGE (the `k = 1` instance). -/
theorem op114_py_bridge_of_termination (h : GSTResidualOmegaTermination) :
    GSTCanonicalResidualInfiniteSupportBridgeS :=
  op114_py_bridge_iff_termination_level_one.mpr (fun s n hs hn hn3 hw =>
    h s 1 n hs (by omega) hn hn3 (by
      intro hc
      simp only [GSTOriginClosed, GSTLargePrefixClosed] at hc
      omega) hw)

/-! ## §4 Termination as a descent statement (the Ω U-potential along the orbit) -/

/-- TERMINATION ⟺ U-POTENTIAL DESCENT.  A residual Ω orbit is the row sequence of the parent
`Nav(s, 1+3^k*m)` from row `k` on (L6908).  By L6946 a zero of the gate polynomial is exactly a
digit-two row with carry `0` or `3`, i.e. exactly a NON-bad pair; and a bad pair is exactly a
non-decrease `24*d + U(C) ≤ 3*U(C')` of the handwritten U-potential (L9401).  So residual Ω
termination says precisely: along every residual orbit with a child witness the U-potential has a
strict descent cell. -/
theorem op114_py_termination_iff_u_descent : GSTResidualOmegaTermination ↔
    ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
      GSTNavigationWitness (gstNavigationConstant (s+k) m) →
      ∃ j : Nat, ¬ GSTBadPairS (gstCarry (gstNavigationConstant s (1+3^k*m)) (k+j))
        (gstDigit (gstNavigationConstant s (1+3^k*m)) (k+j)) := by
  constructor
  · intro h s k m hs hk hm hm3 hnc hw
    have hno := h s k m hs hk hm hm3 hnc hw
    refine Classical.byContradiction (fun hex => ?_)
    apply hno
    intro j
    show GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
    intro hzero
    have hgate := (gst_omega_gate_polynomial_zero_iff _).1 hzero
    have hproj := gst_omega_parent_projection s k m j hs
    have hbp : ¬ GSTBadPairS (gstCarry (gstNavigationConstant s (1+3^k*m)) (k+j))
        (gstDigit (gstNavigationConstant s (1+3^k*m)) (k+j)) := by
      intro hbp
      unfold GSTBadPairS at hbp
      apply hbp
      refine ⟨?_, ?_⟩
      · rw [hproj.1]
        exact hgate.1
      · rw [hproj.2]
        exact hgate.2
    exact absurd hbp (fun hb => hex ⟨j, hb⟩)
  · intro h s k m hs hk hm hm3 hnc hw hbad
    obtain ⟨j, hj⟩ := h s k m hs hk hm hm3 hnc hw
    unfold GSTBadPairS at hj
    have hgate : gstDigit (gstNavigationConstant s (1+3^k*m)) (k+j) = 2 ∧
        (gstCarry (gstNavigationConstant s (1+3^k*m)) (k+j) = 0 ∨
          gstCarry (gstNavigationConstant s (1+3^k*m)) (k+j) = 3) :=
      Classical.byContradiction (fun hneg => hj hneg)
    apply hbad j
    show GSTOmegaGatePolynomial (gstOmega s k m j) = 0
    apply (gst_omega_gate_polynomial_zero_iff _).2
    have hproj := gst_omega_parent_projection s k m j hs
    refine ⟨?_, ?_⟩
    · rw [← hproj.1]
      exact hgate.1
    · rw [← hproj.2]
      exact hgate.2

/-- PA FORCING ALONG THE ORBIT: termination forces a digit two into every residual parent word. -/
theorem op114_py_termination_forces_parent_two (h : GSTResidualOmegaTermination) :
    ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
      GSTNavigationWitness (gstNavigationConstant (s+k) m) →
      ∃ i : Nat, gstDigit (gstNavigationConstant s (1+3^k*m)) i = 2 := by
  intro s k m hs hk hm hm3 hnc hw
  refine Classical.byContradiction (fun hq => ?_)
  apply h s k m hs hk hm hm3 hnc hw
  exact op114_pa_omega_bad_of_quiet s k m hs (fun i hi => hq ⟨i, hi⟩)

#print axioms op114_py_lower_bound_of_digit_two
#print axioms op114_py_row_primitive_of_power_digit_two
#print axioms op114_py_row_primitive_of_not_cantorian
#print axioms op114_py_tailF_of_row_and_termination
#print axioms op114_py_tower_primitive_of_termination_and_window
#print axioms op114_py_not_closed_of_boundary
#print axioms op114_py_termination_iff_boundary
#print axioms op114_py_bridge_iff_termination_level_one
#print axioms op114_py_bridge_of_termination
#print axioms op114_py_termination_iff_u_descent
#print axioms op114_py_termination_forces_parent_two
