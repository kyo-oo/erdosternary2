-- Operation 114, seat MY11 (wave 19, session 3): THE CARDINAL CHAIN LAWS AND THE 3-ADIC ISOMETRY.
--
-- Boss's moves 11 (recursive geometric cardinal chains, D-fold theory), 17 (universal origin modulus theorem) and
-- 36 (the structural theorem that kills finite classifiers), as exact integer laws.
-- Repository mathematics only: ErdosTernary2.lean (the monolith) and the kernel-checked seat modules
-- PGDivisionGNavigationLaw, QW1InverseChartLaw, S4OdometerCutLaw.  Sources: DC:43-66 (origin modulus), DC:97-100
-- (nested binary quotient tower), DC:158-166 (permutation/isometry, finite classifiers), DC:216-238 (prefix-one
-- parent residue H_s, fingerprint), DC:246-270 (affine-unit form, nested branches).
--
-- Objects.  `gstNavigationConstant s b = 4^(3^s b) / 3^(s+1)` (ET L5102) is the cardinal chain `Q_s b`.
-- `op114_my11_H s n := (Q_s (1+3n) - 1) / 3` is the canonical parent residue (DC:216 `Q_s(1+3n) = 1 + 3 H_s(n)`),
-- `op114_my11_z s := (Q_s 1 - 1) / 3`, `op114_my11_M t := Q_t 2` (the nested binary quotient), `op114_my11_v3` the
-- 3-adic valuation.  Labels (RESTATEMENT = a repository theorem in the chart's form; NEW = not in the clone):
--   RESTATEMENT: op114_my11_origin_modulus_all (ET gst_canonical_origin_modulusS, extended to level 0),
--     op114_my11_mul3 (ET gst_navigation_constant_mul3 at all levels), op114_my11_H_law (DC:216),
--     op114_my11_H_affine (DC:246), op114_my11_transport_residue (PG pg_past_transport_two_cuts in residue form).
--   NEW: exact remainder form of the origin modulus law and its modular embedding (op114_my11_origin_modulus_exact,
--     op114_my11_origin_recover), the D-fold block law (op114_my11_dfold), the t-fold composition (op114_my11_lift_pow3),
--     nesting and two-level modulus (op114_my11_nest, op114_my11_two_level_modulus), the tower laws
--     (op114_my11_tower_step, op114_my11_tower_cofactor, op114_my11_multiplier_order, op114_my11_parity_*),
--     the affine-unit form at every level (op114_my11_H_affine_all, op114_my11_H_zero), row transport
--     (op114_my11_H_rows), the H-chart odometer (op114_my11_H_odometer), THE PERMUTATION (op114_my11_H_isometry),
--     THE ISOMETRY (op114_my11_H_isometry_v3, op114_my11_Q_isometry_v3), the shadow theorem (op114_my11_shadow),
--     the prefix-one fingerprint (op114_my11_fingerprint_*, op114_my11_H_303), the nested recursion
--     (op114_my11_H_nested_*), and the finite-classifier no-go (op114_my11_classifier_nogo,
--     op114_my11_no_correct_classifier, op114_my11_survivor_has_loud, op114_my11_two_quiet_lifts).
--
-- Tactics: core Lean only.  No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import S4OdometerCutLaw
import PGDivisionGNavigationLaw
import QW1InverseChartLaw

/-- Unified decomposition (all levels, including 0). -/
theorem op114_my11_decomp (s b : Nat) : 4^(3^s * b) = 1 + 3^(s+1) * gstNavigationConstant s b := by
  by_cases hs : 1 ≤ s
  · exact gst_navigation_decomposition s b hs
  · have hs0 : s = 0 := by omega
    subst hs0
    exact pg_navigation_decomposition_zero b

theorem op114_my11_pow3_pos (k : Nat) : 0 < 3^k := Nat.pow_pos (by decide)

theorem op114_my11_Q_zero (s : Nat) : gstNavigationConstant s 0 = 0 := by
  unfold gstNavigationConstant
  rw [Nat.mul_zero, Nat.pow_zero]
  exact Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero s) (by decide))

theorem op114_my11_Q_one_pos (s : Nat) : 0 < gstNavigationConstant s 1 := by
  have h := op114_my11_decomp s 1
  rw [Nat.mul_one] at h
  have h4 : 4^1 ≤ 4^(3^s) := Nat.pow_le_pow_right (by decide) (Nat.one_le_of_lt (op114_my11_pow3_pos s))
  rw [Nat.pow_one] at h4
  rcases Nat.eq_zero_or_pos (gstNavigationConstant s 1) with h0 | h0
  · rw [h0, Nat.mul_zero, Nat.add_zero] at h
    omega
  · exact h0

/-- ADDITIVE ORIGIN LAW at every level (incl. 0). -/
theorem op114_my11_add (s a b : Nat) :
    gstNavigationConstant s (a + b) = gstNavigationConstant s a + 4^(3^s * a) * gstNavigationConstant s b := by
  have ha := op114_my11_decomp s a
  have hb := op114_my11_decomp s b
  have hab := op114_my11_decomp s (a + b)
  have hexp : 3^s * (a + b) = 3^s * a + 3^s * b := Nat.mul_add (3^s) a b
  have hpow : 4^(3^s * (a + b)) = 4^(3^s * a) * 4^(3^s * b) := by rw [hexp, Nat.pow_add]
  have hcur : 1 + 3^(s+1) * gstNavigationConstant s (a + b)
      = (1 + 3^(s+1) * gstNavigationConstant s a) * (1 + 3^(s+1) * gstNavigationConstant s b) := by
    rw [← hab, hpow, ← ha, ← hb]
  have hstep : (1 + 3^(s+1) * gstNavigationConstant s a) * (1 + 3^(s+1) * gstNavigationConstant s b)
      = (1 + 3^(s+1) * gstNavigationConstant s a) + 4^(3^s * a) * (3^(s+1) * gstNavigationConstant s b) := by
    rw [Nat.mul_add, Nat.mul_one, ← ha]
  have hcomb : 1 + 3^(s+1) * gstNavigationConstant s (a + b)
      = 1 + 3^(s+1) * (gstNavigationConstant s a + 4^(3^s * a) * gstNavigationConstant s b) := by
    calc 1 + 3^(s+1) * gstNavigationConstant s (a + b)
        = (1 + 3^(s+1) * gstNavigationConstant s a) * (1 + 3^(s+1) * gstNavigationConstant s b) := hcur
      _ = (1 + 3^(s+1) * gstNavigationConstant s a) + 4^(3^s * a) * (3^(s+1) * gstNavigationConstant s b) := hstep
      _ = 4^(3^s * a) + 4^(3^s * a) * (3^(s+1) * gstNavigationConstant s b) := by rw [← ha]
      _ = 4^(3^s * a) + 3^(s+1) * (4^(3^s * a) * gstNavigationConstant s b) :=
        by rw [Nat.mul_left_comm (4^(3^s * a)) (3^(s+1))]
      _ = (1 + 3^(s+1) * gstNavigationConstant s a) + 3^(s+1) * (4^(3^s * a) * gstNavigationConstant s b) := by rw [ha]
      _ = 1 + 3^(s+1) * (gstNavigationConstant s a + 4^(3^s * a) * gstNavigationConstant s b) := by
        rw [Nat.mul_add, Nat.add_assoc]
  exact Nat.eq_of_mul_eq_mul_left (op114_my11_pow3_pos (s+1)) (Nat.add_left_cancel hcomb)

/-- The geometric recursion of the chain: Q_s(b+1) = c s + A_s Q_s b (1 ≤ s). -/
theorem op114_my11_step (s b : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (b + 1) = c s + 4^(3^s) * gstNavigationConstant s b := by
  have h := op114_my11_add s 1 b
  rw [gstNavigationConstant_one s hs, Nat.mul_one (3^s)] at h
  calc gstNavigationConstant s (b + 1) = gstNavigationConstant s (1 + b) := by rw [Nat.add_comm]
    _ = c s + 4^(3^s) * gstNavigationConstant s b := h

/-- Strict monotonicity. -/
theorem op114_my11_strict_mono (s b : Nat) : gstNavigationConstant s b < gstNavigationConstant s (b + 1) := by
  have h := op114_my11_add s b 1
  have hpos : 0 < 4^(3^s * b) * gstNavigationConstant s 1 := Nat.mul_pos (Nat.pow_pos (by decide)) (op114_my11_Q_one_pos s)
  rw [h]
  omega

theorem op114_my11_mono (s a b : Nat) (h : a ≤ b) : gstNavigationConstant s a ≤ gstNavigationConstant s b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have hs := op114_my11_strict_mono s m
    have h1 : gstNavigationConstant s (m + 1) = gstNavigationConstant s (Nat.succ m) := rfl
    omega

theorem op114_my11_lt_of_lt (s a b : Nat) (h : a < b) : gstNavigationConstant s a < gstNavigationConstant s b := by
  have h1 := op114_my11_strict_mono s a
  have h2 := op114_my11_mono s (a + 1) b (by omega)
  omega

theorem op114_my11_dvd_mul_left (k a b : Nat) (h : a ∣ b) : a ∣ k * b := by
  obtain ⟨c, hc⟩ := h
  exact ⟨k * c, by rw [hc]; exact Nat.mul_left_comm k a c⟩

/-- Multiples: Q_s m divides Q_s (q * m). -/
theorem op114_my11_multiple_dvd (s m q : Nat) : gstNavigationConstant s m ∣ gstNavigationConstant s (q * m) := by
  induction q with
  | zero => rw [Nat.zero_mul, op114_my11_Q_zero]; exact Nat.dvd_zero _
  | succ q ih =>
    have h : (q + 1) * m = q * m + m := Nat.succ_mul q m
    rw [h, op114_my11_add s (q * m) m]
    exact Nat.dvd_add ih (op114_my11_dvd_mul_left _ _ _ (Nat.dvd_refl _))

/-- Universal origin modulus at every level. -/
theorem op114_my11_origin_modulus_all (s b m : Nat) :
    gstNavigationConstant s b % gstNavigationConstant s m = gstNavigationConstant s (b % m) % gstNavigationConstant s m := by
  have hb : b % m + (b / m) * m = b := by
    have h := Nat.mod_add_div b m
    rw [Nat.mul_comm] at h
    omega
  have hadd := op114_my11_add s (b % m) ((b / m) * m)
  have hdvd := op114_my11_multiple_dvd s m (b / m)
  have h1 : gstNavigationConstant s b % gstNavigationConstant s m
      = (gstNavigationConstant s (b % m) + 4^(3^s * (b % m)) * gstNavigationConstant s ((b / m) * m)) % gstNavigationConstant s m := by
    calc gstNavigationConstant s b % gstNavigationConstant s m
        = gstNavigationConstant s (b % m + (b / m) * m) % gstNavigationConstant s m := by rw [hb]
      _ = (gstNavigationConstant s (b % m) + 4^(3^s * (b % m)) * gstNavigationConstant s ((b / m) * m)) % gstNavigationConstant s m := by
        rw [hadd]
  rw [h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd (op114_my11_dvd_mul_left _ _ _ hdvd), Nat.add_zero, Nat.mod_mod]

/-- Exact remainder form (strict monotonicity). -/
theorem op114_my11_origin_modulus_exact (s b m : Nat) (hm : 0 < m) :
    gstNavigationConstant s b % gstNavigationConstant s m = gstNavigationConstant s (b % m) := by
  rw [op114_my11_origin_modulus_all s b m]
  exact Nat.mod_eq_of_lt (op114_my11_lt_of_lt s (b % m) m (Nat.mod_lt b hm))



/-! ## The D-fold law and the nesting of the chain -/

/-- The D-fold block sum of the chain at level `s` with block width `m`: `Σ_{i<D} A_s^(i·m)`, `A_s = 4^(3^s)`. -/
def op114_my11_blocks (s m : Nat) : Nat → Nat
  | 0 => 0
  | D + 1 => 4^(3^s * (D * m)) + op114_my11_blocks s m D

/-- THE D-FOLD LAW: `D` blocks of width `m` compose geometrically. -/
theorem op114_my11_dfold (s m D : Nat) :
    gstNavigationConstant s (D * m) = gstNavigationConstant s m * op114_my11_blocks s m D := by
  induction D with
  | zero => rw [Nat.zero_mul, op114_my11_Q_zero, op114_my11_blocks, Nat.mul_zero]
  | succ D ih =>
    have h : (D + 1) * m = D * m + m := Nat.succ_mul D m
    have hadd := op114_my11_add s (D * m) m
    rw [op114_my11_blocks, Nat.mul_add, h, hadd, ih]
    ac_rfl

theorem op114_my11_blocks_mod3 (s m D : Nat) : op114_my11_blocks s m D % 3 = D % 3 := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [op114_my11_blocks, Nat.add_mod, gst_pow4_mod3_oneS, ih]
    have hlt : D % 3 < 3 := Nat.mod_lt _ (by decide)
    omega

/-- Removing three factors: `Q_s (3m) = 3 · Q_(s+1) m` at every level. -/
theorem op114_my11_mul3 (s m : Nat) : gstNavigationConstant s (3 * m) = 3 * gstNavigationConstant (s+1) m := by
  have h := op114_my11_decomp s (3 * m)
  have h' := op114_my11_decomp (s+1) m
  have hexp : 3^s * (3 * m) = 3^(s+1) * m := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ]
  rw [hexp] at h
  have hp : 3^(s+1+1) = 3^(s+1) * 3 := Nat.pow_succ 3 (s+1)
  have hkey := Nat.add_left_cancel (h.symm.trans h')
  rw [hp, Nat.mul_assoc] at hkey
  exact Nat.eq_of_mul_eq_mul_left (op114_my11_pow3_pos (s+1)) hkey

/-- NESTING STEP: `Q_s m ∣ Q_(s+1) m` for every origin modulus `m`. -/
theorem op114_my11_nest_step (s m : Nat) : gstNavigationConstant s m ∣ gstNavigationConstant (s+1) m := by
  have h1 : gstNavigationConstant s (3 * m) = gstNavigationConstant s m * op114_my11_blocks s m 3 := op114_my11_dfold s m 3
  have h2 := op114_my11_mul3 s m
  have h3 : 3 ∣ op114_my11_blocks s m 3 := by
    have h := op114_my11_blocks_mod3 s m 3
    omega
  obtain ⟨e, he⟩ := h3
  rw [h1, he] at h2
  have h6 : 3 * gstNavigationConstant (s+1) m = 3 * (gstNavigationConstant s m * e) := by
    rw [← h2]; ac_rfl
  exact ⟨e, Nat.eq_of_mul_eq_mul_left (by decide) h6⟩

/-- NESTED QUOTIENT TOWER for every origin modulus: `t ≤ s → Q_t m ∣ Q_s m`. -/
theorem op114_my11_nest (t s m : Nat) (h : t ≤ s) : gstNavigationConstant t m ∣ gstNavigationConstant s m := by
  induction h with
  | refl => exact Nat.dvd_refl _
  | @step u _ ih => exact Nat.dvd_trans ih (op114_my11_nest_step u m)

/-- TWO-LEVEL MODULUS: a higher-level chain read by a lower-level modulus sees only the origin residue. -/
theorem op114_my11_two_level_modulus (t s b m : Nat) (h : t ≤ s) :
    gstNavigationConstant s b % gstNavigationConstant t m = gstNavigationConstant s (b % m) % gstNavigationConstant t m := by
  have hb : b % m + (b / m) * m = b := by
    have hk := Nat.mod_add_div b m
    rw [Nat.mul_comm] at hk
    omega
  have hadd := op114_my11_add s (b % m) ((b / m) * m)
  have hdvd : gstNavigationConstant t m ∣ gstNavigationConstant s ((b / m) * m) :=
    Nat.dvd_trans (op114_my11_nest t s m h) (op114_my11_multiple_dvd s m (b / m))
  calc gstNavigationConstant s b % gstNavigationConstant t m
      = gstNavigationConstant s (b % m + (b / m) * m) % gstNavigationConstant t m := by rw [hb]
    _ = (gstNavigationConstant s (b % m) + 4^(3^s * (b % m)) * gstNavigationConstant s ((b / m) * m)) % gstNavigationConstant t m := by
      rw [hadd]
    _ = gstNavigationConstant s (b % m) % gstNavigationConstant t m := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (op114_my11_dvd_mul_left _ _ _ hdvd), Nat.add_zero, Nat.mod_mod]

/-! ## The binary quotient tower `M_t = Q_t(2)` -/

/-- The nested binary quotient `M_t := Q_t(2)` (DC:97-100). -/
def op114_my11_M (t : Nat) : Nat := gstNavigationConstant t 2

theorem op114_my11_M_one : op114_my11_M 1 = 455 := by decide

/-- The explicit three-block sum. -/
theorem op114_my11_blocks_three (s m : Nat) :
    op114_my11_blocks s m 3 = 1 + 4^(3^s * m) + 4^(3^s * (2 * m)) := by
  rw [op114_my11_blocks, op114_my11_blocks, op114_my11_blocks, op114_my11_blocks, Nat.zero_mul, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
  omega

/-- The exact tower step (DC:150): `3·M_(t+1) = M_t · (1 + A_t^2 + A_t^4)`, `A_t^2 = 4^(3^t·2)`. -/
theorem op114_my11_tower_cofactor (t : Nat) :
    3 * op114_my11_M (t + 1) = op114_my11_M t * (1 + 4^(3^t * 2) + 4^(3^t * (2 * 2))) := by
  have h2 := op114_my11_mul3 t 2
  have h3 : gstNavigationConstant t (3 * 2) = gstNavigationConstant t 2 * op114_my11_blocks t 2 3 := op114_my11_dfold t 2 3
  have h4 := op114_my11_blocks_three t 2
  unfold op114_my11_M
  rw [← h2, h3, h4]

/-- TOWER STEP: `M_t ∣ M_(t+1)` (DC:154). -/
theorem op114_my11_tower_step (t : Nat) : op114_my11_M t ∣ op114_my11_M (t + 1) :=
  op114_my11_nest_step t 2

/-- THE NESTED TOWER: `t ≤ s → M_t ∣ M_s` (DC:156). -/
theorem op114_my11_tower (t s : Nat) (h : t ≤ s) : op114_my11_M t ∣ op114_my11_M s :=
  op114_my11_nest t s 2 h

theorem op114_my11_M_pos (t : Nat) : 0 < op114_my11_M t :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (op114_my11_lt_of_lt t 1 2 (by omega))

theorem op114_my11_unit_pow (x k : Nat) : ∃ c, (1 + x)^k = 1 + x * c := by
  induction k with
  | zero => exact ⟨0, by rw [Nat.pow_zero, Nat.mul_zero]⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 1 + x * c, ?_⟩
    rw [Nat.pow_succ, hc]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    ac_rfl

theorem op114_my11_unit_pow_mod (x k n : Nat) (hd : n ∣ x) : (1 + x)^k % n = 1 % n := by
  obtain ⟨d, hd'⟩ := hd
  obtain ⟨c, hc⟩ := op114_my11_unit_pow (n * d) k
  have hc' : (1 + n * d)^k = 1 + n * (d * c) := by
    rw [hc, Nat.mul_assoc]
  rw [hd', hc', Nat.add_mul_mod_self_left]

/-- ORDER DIVIDING TWO: for `t ≤ s` the higher-level multiplier satisfies `A_s^2 ≡ 1 (mod M_t)` (DC:160-162). -/
theorem op114_my11_multiplier_order (t s : Nat) (h : t ≤ s) :
    (4^(3^s))^2 % op114_my11_M t = 1 % op114_my11_M t := by
  have hsq : (4^(3^s))^2 = 4^(3^s * 2) := by rw [← Nat.pow_mul]
  have hsplit : 3^s = 3^t * 3^(s - t) := by
    have hk := (Nat.pow_add 3 t (s - t)).symm
    rw [show t + (s - t) = s from by omega] at hk
    exact hk.symm
  have hpow : 4^(3^s * 2) = (4^(3^t * 2))^(3^(s - t)) := by
    have e : 3^s * 2 = (3^t * 2) * 3^(s - t) := by rw [hsplit]; ac_rfl
    rw [e, Nat.pow_mul]
  have hA : 4^(3^t * 2) = 1 + 3^(t+1) * op114_my11_M t := op114_my11_decomp t 2
  have hM := op114_my11_M_pos t
  rw [hsq, hpow, hA]
  exact op114_my11_unit_pow_mod _ _ _ ⟨3^(t+1), Nat.mul_comm _ _⟩



/-! ## Toolbox (core arithmetic) -/

theorem op114_my11_dvd_of_mul_dvd (k a b : Nat) (hk : 0 < k) (h : k * a ∣ k * b) : a ∣ b := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have : k * b = k * (a * c) := by rw [hc]; ac_rfl
  exact Nat.eq_of_mul_eq_mul_left hk this

theorem op114_my11_mod_bound (M x : Nat) (hM : 0 < M) : x % M < M := Nat.mod_lt x hM

/-- `(y + x) % M = y` with `y, x < M` forces `x = 0`. -/
theorem op114_my11_add_mod_self_eq (M y x : Nat) (hy : y < M) (hx : x < M) (h : (y + x) % M = y) : x = 0 := by
  by_cases hlt : y + x < M
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ y + x), Nat.mod_eq_of_lt (by omega : y + x - M < M)] at h
    omega

theorem op114_my11_dvd_sub_of_mod (M a b : Nat) (hM : 0 < M) (hle : b ≤ a) (h : a % M = b % M) : M ∣ a - b := by
  apply Nat.dvd_of_mod_eq_zero
  have had := Nat.add_mod b (a - b) M
  have hsub : b + (a - b) = a := by omega
  rw [hsub, h] at had
  have hx : (a - b) % M % M = 0 := by
    have h2 : ((b % M) % M + (a - b) % M % M) % M = (b % M) % M := by rw [Nat.mod_mod, Nat.mod_mod]; exact had.symm
    exact op114_my11_add_mod_self_eq M ((b % M) % M) ((a - b) % M % M) (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) h2
  rw [Nat.mod_mod] at hx
  exact hx

theorem op114_my11_res_eq_of_dvd_sub (M a b : Nat) (hle : b ≤ a) (h : M ∣ a - b) : a % M = b % M := by
  have hz : (a - b) % M = 0 := Nat.mod_eq_zero_of_dvd h
  have had := Nat.add_mod b (a - b) M
  have hsub : b + (a - b) = a := by omega
  rw [hsub, hz, Nat.add_zero, Nat.mod_mod] at had
  exact had

/-- Dividing a congruence between numbers `≡ 1 (mod 3)` by three. -/
theorem op114_my11_div3_dvd (x y L : Nat) (hxy : y ≤ x) (h : 3^(L+1) ∣ (1 + 3*x) - (1 + 3*y)) : 3^L ∣ x - y := by
  have hd2 : (1 + 3*x) - (1 + 3*y) = 3 * (x - y) := by omega
  rw [hd2] at h
  have hp : 3^(L+1) = 3^L * 3 := Nat.pow_succ 3 L
  rw [hp, Nat.mul_comm (3^L) 3] at h
  exact op114_my11_dvd_of_mul_dvd 3 _ _ (by decide) h

/-- Congruences modulo `3^(L+1)` between numbers `≡ 1 (mod 3)` are congruences of their thirds modulo `3^L`. -/
theorem op114_my11_mod_div3 (a b L : Nat) (h : (1 + 3*a) % 3^(L+1) = (1 + 3*b) % 3^(L+1)) : a % 3^L = b % 3^L := by
  rcases Nat.le_total a b with hle | hle
  · have hd : 3^(L+1) ∣ (1 + 3*b) - (1 + 3*a) := op114_my11_dvd_sub_of_mod _ _ _ (op114_my11_pow3_pos _) (by omega) h.symm
    exact (op114_my11_res_eq_of_dvd_sub _ _ _ hle (op114_my11_div3_dvd b a L hle hd)).symm
  · have hd : 3^(L+1) ∣ (1 + 3*a) - (1 + 3*b) := op114_my11_dvd_sub_of_mod _ _ _ (op114_my11_pow3_pos _) (by omega) h
    exact op114_my11_res_eq_of_dvd_sub _ _ _ hle (op114_my11_div3_dvd a b L hle hd)

theorem op114_my11_one_mod_pow3 (L : Nat) : 1 % 3^(L+1) = 1 :=
  Nat.mod_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero L) (by decide))

theorem op114_my11_mod_mul3 (a L : Nat) : (3 * a) % 3^(L+1) = 3 * (a % 3^L) := by
  have hp : 3^(L+1) = 3^L * 3 := Nat.pow_succ 3 L
  rw [hp, Nat.mul_comm (3^L) 3]
  exact Nat.mul_mod_mul_left 3 a (3^L)

theorem op114_my11_mod_div3_iff (a b L : Nat) : (1 + 3*a) % 3^(L+1) = (1 + 3*b) % 3^(L+1) ↔ a % 3^L = b % 3^L := by
  constructor
  · exact op114_my11_mod_div3 a b L
  · intro h
    have key : ∀ x, (1 + 3 * x) % 3^(L+1) = (1 + 3 * (x % 3^L)) % 3^(L+1) := by
      intro x
      have hle : x % 3^L ≤ x := Nat.mod_le x (3^L)
      have had' : 3^L * (x / 3^L) = x - x % 3^L := by
        have had := Nat.mod_add_div x (3^L)
        omega
      have hp : 3^(L+1) = 3 * 3^L := by rw [Nat.pow_succ 3 L]; exact Nat.mul_comm _ _
      apply op114_my11_res_eq_of_dvd_sub _ _ _ (by omega)
      refine ⟨x / 3^L, ?_⟩
      rw [hp, Nat.mul_assoc, had']
      have hs : 3 * (x - x % 3^L) = 3 * x - 3 * (x % 3^L) := Nat.mul_sub _ _ _
      rw [hs]
      omega
    rw [key a, key b, h]

/-- Cancelling a common addend. -/
theorem op114_my11_add_mod_cancel (c u v M : Nat) (hM : 0 < M) : (c + u) % M = (c + v) % M ↔ u % M = v % M := by
  constructor
  · intro h
    rcases Nat.le_total u v with hle | hle
    · have hd : M ∣ (c + v) - (c + u) := op114_my11_dvd_sub_of_mod M _ _ hM (by omega) h.symm
      have hd2 : (c + v) - (c + u) = v - u := Nat.add_sub_add_left c v u
      rw [hd2] at hd
      exact (op114_my11_res_eq_of_dvd_sub M v u hle hd).symm
    · have hd : M ∣ (c + u) - (c + v) := op114_my11_dvd_sub_of_mod M _ _ hM (by omega) h
      have hd2 : (c + u) - (c + v) = u - v := Nat.add_sub_add_left c u v
      rw [hd2] at hd
      exact op114_my11_res_eq_of_dvd_sub M u v hle hd
  · intro h
    rw [Nat.add_mod c u M, Nat.add_mod c v M, h]

theorem op114_my11_mul_mod_right (M a x : Nat) : a * (x % M) % M = a * x % M := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem op114_my11_coprime_3_4pow (k L : Nat) : (3^L).Coprime (4^k) := Nat.Coprime.pow L k (by decide)

/-- UNIT CANCELLATION: `4^k` is a unit modulo every `3^L`. -/
theorem op114_my11_unit_cancel (k L x y : Nat) (h : 4^k * x % 3^L = 4^k * y % 3^L) : x % 3^L = y % 3^L := by
  have h' : 4^k * (x % 3^L) % 3^L = 4^k * (y % 3^L) % 3^L := by
    rw [op114_my11_mul_mod_right, op114_my11_mul_mod_right]; exact h
  rcases Nat.le_total (y % 3^L) (x % 3^L) with hle | hle
  · have hd : 3^L ∣ 4^k * (x % 3^L) - 4^k * (y % 3^L) := op114_my11_dvd_sub_of_mod _ _ _ (op114_my11_pow3_pos L) (Nat.mul_le_mul_left _ hle) h'
    have hd2 : 4^k * ((x % 3^L) - (y % 3^L)) = 4^k * (x % 3^L) - 4^k * (y % 3^L) := Nat.mul_sub _ _ _
    rw [← hd2] at hd
    have hres := op114_my11_res_eq_of_dvd_sub (3^L) (x % 3^L) (y % 3^L) hle (Nat.Coprime.dvd_of_dvd_mul_left (op114_my11_coprime_3_4pow k L) hd)
    rwa [Nat.mod_mod, Nat.mod_mod] at hres
  · have hd : 3^L ∣ 4^k * (y % 3^L) - 4^k * (x % 3^L) := op114_my11_dvd_sub_of_mod _ _ _ (op114_my11_pow3_pos L) (Nat.mul_le_mul_left _ hle) h'.symm
    have hd2 : 4^k * ((y % 3^L) - (x % 3^L)) = 4^k * (y % 3^L) - 4^k * (x % 3^L) := Nat.mul_sub _ _ _
    rw [← hd2] at hd
    have hres := op114_my11_res_eq_of_dvd_sub (3^L) (y % 3^L) (x % 3^L) hle (Nat.Coprime.dvd_of_dvd_mul_left (op114_my11_coprime_3_4pow k L) hd)
    rw [Nat.mod_mod, Nat.mod_mod] at hres
    exact hres.symm

/-! ## The two-cut transport in state-residue form (PG) -/

/-- **THE TWO-CUT TRANSPORT, STATE FORM.**  PG's Past transport (`pg_past_transport_two_cuts`) divided by
`3^(s+1)`: for cuts `s < s+k` and depth `K ≥ k`, modulo `3^K`,
`Q_s (1 + 3^k m) ≡ c_s + 4^(3^s) · 3^k · Q_(s+k) m`. -/
theorem op114_my11_transport_residue (s k m K : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hK : k ≤ K) :
    gstNavigationConstant s (1 + 3^k * m) % 3^K
      = ((c s % 3^K) + 4^(3^s) * (3^k * (gstNavigationConstant (s+k) m % 3^(K - k)))) % 3^K := by
  have h := pg_past_transport_two_cuts s k m K hs hk hK
  unfold gstParadoxPast at h
  have hpow : 3^(s+k+1) = 3^(s+1) * 3^k := by rw [show s + k + 1 = (s + 1) + k from by omega]; exact Nat.pow_add 3 (s+1) k
  have hmod : 3^(s+1+K) = 3^(s+1) * 3^K := Nat.pow_add 3 (s+1) K
  have hY : 3^(s+1) * (c s % 3^K) + 4^(3^s) * (3^(s+k+1) * (gstNavigationConstant (s+k) m % 3^(K - k)))
      = 3^(s+1) * ((c s % 3^K) + 4^(3^s) * (3^k * (gstNavigationConstant (s+k) m % 3^(K - k)))) := by
    rw [hpow, Nat.mul_add (3^(s+1))]
    ac_rfl
  rw [hmod, hY] at h
  rw [Nat.mul_mod_mul_left (3^(s+1)) _ (3^K)] at h
  exact Nat.eq_of_mul_eq_mul_left (op114_my11_pow3_pos (s+1)) h

/-! ## The parent residue `H_s` -/

/-- The parent residue of the prefix-one chart (DC:216): defined by `Q_s (1 + 3n) = 1 + 3·H_s(n)`. -/
def op114_my11_H (s n : Nat) : Nat := (gstNavigationConstant s (1 + 3 * n) - 1) / 3

theorem op114_my11_Q_one_mod3 (s : Nat) : gstNavigationConstant s 1 % 3 = 1 := by
  by_cases hs : 1 ≤ s
  · rw [gstNavigationConstant_one s hs, c_mod3 s hs]
  · have hs0 : s = 0 := by omega
    subst hs0
    rw [pg_navigation_unit_zero]

/-- **THE DEFINING LAW OF `H_s`** (DC:216), at every level `s`. -/
theorem op114_my11_H_law (s n : Nat) : 3 * op114_my11_H s n + 1 = gstNavigationConstant s (1 + 3 * n) := by
  have hrec := pg_navigation_recurrence_all_cuts s n
  have h1 : gstNavigationConstant s (1 + 3 * n) % 3 = 1 := by
    rw [hrec, Nat.mul_assoc, Nat.add_mul_mod_self_left, op114_my11_Q_one_mod3]
  have h2 := Nat.div_add_mod (gstNavigationConstant s (1 + 3 * n)) 3
  unfold op114_my11_H
  omega

/-- **THE AFFINE-UNIT FORM** (DC:158-162): `H_s n = (c_s - 1)/3 + 4^(3^s) · Q_(s+1) n` for `1 ≤ s`:
the parent residue is the child's Navigation state through the affine unit map `x ↦ u + A_s x`. -/
theorem op114_my11_H_affine (s n : Nat) (hs : 1 ≤ s) :
    op114_my11_H s n = (c s - 1) / 3 + 4^(3^s) * gstNavigationConstant (s+1) n := by
  have hrec : gstNavigationConstant s (1 + 3 * n) = c s + 3 * 4^(3^s) * gstNavigationConstant (s+1) n :=
    gst_navigation_constant_b1_recurrence s n hs
  have hmod : c s % 3 = 1 := c_mod3 s hs
  have hrec' : 3 * op114_my11_H s n + 1 = c s + 3 * (4^(3^s) * gstNavigationConstant (s+1) n) := by
    rw [op114_my11_H_law s n, hrec, Nat.mul_assoc]
  have h1 : 3 * op114_my11_H s n = (c s - 1) + 3 * (4^(3^s) * gstNavigationConstant (s+1) n) := by omega
  have h2 : 3 * ((c s - 1) / 3) = c s - 1 := by omega
  have h3 : 3 * ((c s - 1) / 3 + 4^(3^s) * gstNavigationConstant (s+1) n) = (c s - 1) + 3 * (4^(3^s) * gstNavigationConstant (s+1) n) := by
    rw [Nat.mul_add, h2]
  exact Nat.eq_of_mul_eq_mul_left (by decide) (h1.trans h3.symm)

/-- The affine-unit form in residues. -/
theorem op114_my11_H_residue (s L n : Nat) (hs : 1 ≤ s) :
    op114_my11_H s n % 3^L = (((c s - 1) / 3) + 4^(3^s) * (gstNavigationConstant (s+1) n % 3^L)) % 3^L := by
  rw [op114_my11_H_affine s n hs,
    Nat.add_mod ((c s - 1) / 3) (4^(3^s) * gstNavigationConstant (s+1) n) (3^L),
    Nat.add_mod ((c s - 1) / 3) (4^(3^s) * (gstNavigationConstant (s+1) n % 3^L)) (3^L),
    op114_my11_mul_mod_right]



/-! ## The canonical map `H_s` at every level: affine-unit form, row transport, odometer -/

/-- The offset of the affine unit map: `z_s := (Q_s 1 - 1)/3` (`= (c_s - 1)/3` for `1 ≤ s`, `= 0` at `s = 0`). -/
def op114_my11_z (s : Nat) : Nat := (gstNavigationConstant s 1 - 1) / 3

theorem op114_my11_Q_one_eq (s : Nat) : gstNavigationConstant s 1 = 1 + 3 * op114_my11_z s := by
  have hm := op114_my11_Q_one_mod3 s
  have hd := Nat.div_add_mod (gstNavigationConstant s 1 - 1) 3
  have h1 : (gstNavigationConstant s 1 - 1) % 3 = 0 := by
    have : gstNavigationConstant s 1 % 3 = 1 := hm
    omega
  unfold op114_my11_z
  have hpos := op114_my11_Q_one_pos s
  omega

/-- **THE AFFINE-UNIT FORM AT EVERY LEVEL** (DC:246 `H_s(n)=z_s + A_s*Q_(s+1)(n)`, here for all `s ≥ 0`). -/
theorem op114_my11_H_affine_all (s n : Nat) :
    op114_my11_H s n = op114_my11_z s + 4^(3^s) * gstNavigationConstant (s+1) n := by
  have hrec := pg_navigation_recurrence_all_cuts s n
  have hlaw := op114_my11_H_law s n
  have h1 : 3 * op114_my11_H s n + 1
      = 1 + 3 * op114_my11_z s + 3 * (4^(3^s) * gstNavigationConstant (s+1) n) := by
    rw [hlaw, hrec, op114_my11_Q_one_eq, Nat.mul_assoc]
  have h2 : 3 * (op114_my11_z s + 4^(3^s) * gstNavigationConstant (s+1) n)
      = 3 * op114_my11_z s + 3 * (4^(3^s) * gstNavigationConstant (s+1) n) := Nat.mul_add _ _ _
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by omega)

theorem op114_my11_z_zero : op114_my11_z 0 = 0 :=
  Eq.trans (congrArg (fun x => (x - 1) / 3) pg_navigation_unit_zero) rfl

theorem op114_my11_z_of_c (s : Nat) (hs : 1 ≤ s) : op114_my11_z s = (c s - 1) / 3 := by
  unfold op114_my11_z
  rw [gstNavigationConstant_one s hs]

/-- The level-zero chart is the level-one chain: `H_0 n = 4 · Q_1 n`. -/
theorem op114_my11_H_zero (n : Nat) : op114_my11_H 0 n = 4 * gstNavigationConstant 1 n := by
  rw [op114_my11_H_affine_all, op114_my11_z_zero, Nat.pow_zero, Nat.pow_one, Nat.zero_add]

/-- Row shift: row `j` of `x` is row `j+1` of `1 + 3x`. -/
theorem op114_my11_digit_shift (x j : Nat) : gstDigitS (3 * x + 1) (j + 1) = gstDigitS x j := by
  have hd : (3 * x + 1) / 3 = x := by
    have hdm := Nat.div_add_mod (1 + 3 * x) 3
    have hm : (1 + 3 * x) % 3 = 1 := by omega
    omega
  unfold gstDigitS
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hd]

/-- **ROW TRANSPORT** (P35:238-239): row `j` of `H_s n` is row `s+2+j` of the power `4^(3^s(1+3n))`. -/
theorem op114_my11_H_rows (s n j : Nat) :
    gstDigitS (op114_my11_H s n) j = gstDigitS (4^(3^s * (1 + 3 * n))) (s + 2 + j) := by
  have h1 : gstDigitS (op114_my11_H s n) j = gstDigitS (3 * op114_my11_H s n + 1) (j + 1) :=
    (op114_my11_digit_shift (op114_my11_H s n) j).symm
  have h2 : gstDigitS (3 * op114_my11_H s n + 1) (j + 1)
      = gstDigitS (gstNavigationConstant s (1 + 3 * n)) (j + 1) := by
    rw [op114_my11_H_law s n]
  have h3 : gstDigitS (gstNavigationConstant s (1 + 3 * n)) (j + 1)
      = gstDigitS (4^(3^s * (1 + 3 * n))) (s + 2 + j) := by
    rw [op114_s4_navigation_digit_is_power_digit, show s + (j + 1) + 1 = s + 2 + j from by omega]
  rw [h1, h2, h3]

/-- **THE H-CHART ODOMETER LAW**: row `L` of `H_s (n + t·3^L)` is row `L` of `H_s n` advanced by `t`. -/
theorem op114_my11_H_odometer (s L n t : Nat) (ht : t < 3) :
    gstDigitS (op114_my11_H s (n + t * 3^L)) L = (gstDigitS (op114_my11_H s n) L + t) % 3 := by
  rw [op114_my11_H_rows, op114_my11_H_rows]
  have hpow : 3 ^ (s + L + 1) = 3^s * (3 * 3^L) := by
    rw [show s + L + 1 = s + (L + 1) from by omega, Nat.pow_add, Nat.pow_succ']
  have e1 : 3 * (n + t * 3^L) = 3 * n + t * (3 * 3^L) := by
    rw [Nat.mul_add, Nat.mul_left_comm 3 t (3^L)]
  have e3 : 3^s * (3 * n + t * (3 * 3^L)) = 3^s * (3 * n) + 3^s * (t * (3 * 3^L)) := Nat.mul_add _ _ _
  have e4 : 3^s * (t * (3 * 3^L)) = t * (3^s * (3 * 3^L)) := by ac_rfl
  have hexp : 3^s * (1 + 3 * (n + t * 3^L)) = 3^s * (1 + 3 * n) + t * 3^(s + L + 1) := by
    rw [hpow, e1, Nat.mul_add (3^s) 1 (3 * n + t * (3 * 3^L)), Nat.mul_add (3^s) 1 (3 * n), e3, e4,
      Nat.add_assoc]
  have hod := op114_s4_odometer_law (s + L + 1) (3^s * (1 + 3 * n)) t ht
  rw [show s + L + 1 + 1 = s + 2 + L from by omega] at hod
  rw [hexp, hod]



/-! ## The isometry: the Q tree (QW1 inverse chart) and the canonical map `H_s` -/

/-- Equal rows below `L` give equal residues mod `3^L`. -/
theorem op114_my11_mod_of_rows (L : Nat) (x y : Nat) (h : ∀ j, j < L → gstDigitS x j = gstDigitS y j) :
    x % 3^L = y % 3^L := by
  induction L with
  | zero => rw [Nat.pow_zero]; exact (Nat.mod_one x).trans (Nat.mod_one y).symm
  | succ L ih =>
    have h' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hd : x / 3^L % 3 = y / 3^L % 3 := h L (Nat.lt_succ_self L)
    rw [op114_qw1_class_split x L, op114_qw1_class_split y L, h', hd]

/-- Equal residues mod `3^L` give equal rows below `L`. -/
theorem op114_my11_rows_of_mod (L : Nat) (x y : Nat) (h : x % 3^L = y % 3^L) (j : Nat) (hj : j < L) :
    gstDigitS x j = gstDigitS y j := by
  rw [← op114_qw1_digit_mod x L j hj, ← op114_qw1_digit_mod y L j hj, h]

/-- **THE Q-TREE ISOMETRY** (QW1's inverse chart in residue form): the state `Q_t n` mod `3^L`
determines the origin class `n mod 3^L`, at every level `t` and every depth `L`, and conversely. -/
theorem op114_my11_Q_isometry (t L n n' : Nat) :
    gstNavigationConstant t n % 3^L = gstNavigationConstant t n' % 3^L ↔ n % 3^L = n' % 3^L := by
  constructor
  · intro h
    have hrows : ∀ j, j < L → gstDigitS (gstNavigationConstant t n) j = gstDigitS (gstNavigationConstant t n') j :=
      fun j hj => op114_my11_rows_of_mod L _ _ h j hj
    have h1 := op114_qw1_recover_digits t n L
    have h2 := op114_qw1_recover_digits t n' L
    have h3 := op114_qw1_recover_agree t _ _ L hrows
    rw [h3] at h1
    exact h1.symm.trans h2
  · intro h
    apply op114_my11_mod_of_rows
    intro j hj
    rw [← op114_qw1_rows_class t n j L hj, ← op114_qw1_rows_class t n' j L hj, h]

/-- **THE CANONICAL MAP IS A 3-ADIC PERMUTATION** (DC:158-162): `n mod 3^L ↦ H_s(n) mod 3^L` is injective
on the classes mod `3^L`, for every level `s` and every depth `L` (composition of the Q-tree isometry with the
affine unit map `x ↦ z_s + A_s x`). -/
theorem op114_my11_H_isometry (s L n n' : Nat) :
    op114_my11_H s n % 3^L = op114_my11_H s n' % 3^L ↔ n % 3^L = n' % 3^L := by
  rw [op114_my11_H_affine_all, op114_my11_H_affine_all]
  constructor
  · intro h
    have hu := (op114_my11_add_mod_cancel _ _ _ _ (op114_my11_pow3_pos L)).mp h
    exact (op114_my11_Q_isometry (s+1) L n n').mp (op114_my11_unit_cancel (3^s) L _ _ hu)
  · intro h
    have hq := (op114_my11_Q_isometry (s+1) L n n').mpr h
    apply (op114_my11_add_mod_cancel _ _ _ _ (op114_my11_pow3_pos L)).mpr
    rw [(op114_my11_mul_mod_right (3^L) (4^(3^s)) (gstNavigationConstant (s+1) n)).symm,
      (op114_my11_mul_mod_right (3^L) (4^(3^s)) (gstNavigationConstant (s+1) n')).symm, hq]

/-- The canonical map is strictly increasing. -/
theorem op114_my11_H_strict_mono (s n : Nat) : op114_my11_H s n < op114_my11_H s (n + 1) := by
  rw [op114_my11_H_affine_all, op114_my11_H_affine_all]
  have h := op114_my11_strict_mono (s+1) n
  have hA : 0 < 4^(3^s) := Nat.pow_pos (by decide)
  have := Nat.mul_lt_mul_of_pos_left h hA
  omega

/-- Ordered-difference form: for `n' ≤ n`, `3^L` divides `H_s n − H_s n'` iff it divides `n − n'`. -/
theorem op114_my11_H_dvd_iff (s L n n' : Nat) (hle : n' ≤ n) :
    3^L ∣ op114_my11_H s n - op114_my11_H s n' ↔ 3^L ∣ n - n' := by
  have hH : op114_my11_H s n' ≤ op114_my11_H s n := by
    have := op114_my11_H_strict_mono s n'
    have hmono : ∀ k, op114_my11_H s k ≤ op114_my11_H s (k + 1) := fun k => Nat.le_of_lt (op114_my11_H_strict_mono s k)
    induction hle with
    | refl => exact Nat.le_refl _
    | @step m _ ih => exact Nat.le_trans ih (hmono m)
  constructor
  · intro h
    have hm := (op114_my11_H_isometry s L n n').mp
      (op114_my11_res_eq_of_dvd_sub (3^L) (op114_my11_H s n) (op114_my11_H s n') hH h)
    exact op114_my11_dvd_sub_of_mod (3^L) n n' (op114_my11_pow3_pos L) hle hm
  · intro h
    have hm := (op114_my11_H_isometry s L n n').mpr
      (op114_my11_res_eq_of_dvd_sub (3^L) n n' hle h)
    exact op114_my11_dvd_sub_of_mod (3^L) (op114_my11_H s n) (op114_my11_H s n') (op114_my11_pow3_pos L) hH hm



/-! ## The valuation form of the isometry -/

/-- Divisibility by `3^k` of `y` is divisibility by `3^(k+1)` of `3y`. -/
theorem op114_my11_dvd_mul3 (k y : Nat) : 3^k ∣ y ↔ 3^(k+1) ∣ 3 * y := by
  constructor
  · intro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm, Nat.pow_succ]
    ac_rfl
  · intro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hp : 3^(k+1) = 3 * 3^k := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
    rw [hp, Nat.mul_assoc] at hm
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hm

/-- The exponent of `3` in a natural number, as an `Option Nat` (`none` reads as `∞`, i.e. `0`). -/
def op114_my11_v3 : Nat → Option Nat
  | 0 => none
  | x + 1 => if (x + 1) % 3 = 0 then (op114_my11_v3 ((x + 1) / 3)).map (fun k => k + 1) else some 0
  decreasing_by exact Nat.div_lt_self (by omega) (by decide : 1 < 3)

theorem op114_my11_v3_succ_mod (x : Nat) (hd : (x + 1) % 3 ≠ 0) : op114_my11_v3 (x + 1) = some 0 := by
  rw [op114_my11_v3, if_neg hd]

theorem op114_my11_v3_succ_div (x : Nat) (hd : (x + 1) % 3 = 0) :
    op114_my11_v3 (x + 1) = (op114_my11_v3 ((x + 1) / 3)).map (fun k => k + 1) := by
  rw [op114_my11_v3, if_pos hd]

theorem op114_my11_three_mul_div (x : Nat) (hd : (x + 1) % 3 = 0) : 3 * ((x + 1) / 3) = x + 1 := by
  have h := Nat.div_add_mod (x + 1) 3
  omega

theorem op114_my11_div_lt (x : Nat) : (x + 1) / 3 < x + 1 := Nat.div_lt_self (by omega) (by decide : 1 < 3)

/-- **THE SPECIFICATION OF THE VALUATION**: `v3 x = some L` iff `3^L` divides `x` and `3^(L+1)` does not. -/
theorem op114_my11_v3_eq_some (x : Nat) (L : Nat) :
    op114_my11_v3 x = some L ↔ (3^L ∣ x ∧ ¬ 3^(L+1) ∣ x) := by
  revert L
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro L
    match x with
    | 0 =>
      constructor
      · intro h
        rw [op114_my11_v3] at h
        cases h
      · intro ⟨_, hn⟩
        exact absurd (Nat.dvd_zero _) hn
    | x + 1 =>
      by_cases hd : (x + 1) % 3 = 0
      · rw [op114_my11_v3_succ_div x hd]
        constructor
        · intro h
          cases hy : op114_my11_v3 ((x + 1) / 3) with
          | none => rw [hy, Option.map_none] at h; cases h
          | some k =>
            rw [hy, Option.map_some] at h
            have hk : k + 1 = L := Option.some.inj h
            subst hk
            have hs := (ih ((x + 1) / 3) (op114_my11_div_lt x) k).mp hy
            have h3 := op114_my11_three_mul_div x hd
            rw [← h3]
            exact ⟨(op114_my11_dvd_mul3 k _).mp hs.1, fun hc => hs.2 ((op114_my11_dvd_mul3 (k+1) _).mpr hc)⟩
        · intro ⟨hd1, hd2⟩
          have hL : 1 ≤ L := by
            rcases Nat.eq_zero_or_pos L with h0 | h0
            · subst h0
              have h3 : 3^(0+1) = 3 := by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
              rw [h3] at hd2
              exact absurd (Nat.dvd_iff_mod_eq_zero.mpr hd) hd2
            · exact h0
          have h3 := op114_my11_three_mul_div x hd
          rw [← h3, ← Nat.sub_add_cancel hL] at hd1 hd2
          have hs := (ih ((x + 1) / 3) (op114_my11_div_lt x) (L - 1)).mpr
            ⟨(op114_my11_dvd_mul3 (L - 1) _).mpr hd1,
              fun hc => hd2 ((op114_my11_dvd_mul3 (L - 1 + 1) _).mp hc)⟩
          rw [hs, Option.map_some, Nat.sub_add_cancel hL]
      · rw [op114_my11_v3_succ_mod x hd]
        constructor
        · intro h
          have h0 : 0 = L := Option.some.inj h
          subst h0
          exact ⟨Nat.one_dvd _, fun hc => hd (Nat.dvd_iff_mod_eq_zero.mp hc)⟩
        · intro ⟨hd1, hn⟩
          have hL : L = 0 := by
            rcases Nat.eq_zero_or_pos L with h0 | h0
            · exact h0
            · exfalso
              have hp := @Nat.pow_succ' 3 (L - 1)
              rw [Nat.succ_eq_add_one, Nat.sub_add_cancel h0] at hp
              rw [hp] at hd1
              exact hd (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_mul_right 3 _) hd1))
          subst hL
          rfl

/-- Every nonzero number has a valuation. -/
theorem op114_my11_v3_exists (x : Nat) (hx : x ≠ 0) : ∃ L, op114_my11_v3 x = some L := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases x with
    | zero => exact absurd rfl hx
    | succ x =>
      by_cases hd : (x + 1) % 3 = 0
      · rw [op114_my11_v3_succ_div x hd]
        have hy : (x + 1) / 3 ≠ 0 := by
          intro h0
          have : 3 * ((x + 1) / 3) = x + 1 := op114_my11_three_mul_div x hd
          omega
        obtain ⟨L, hL⟩ := ih ((x + 1) / 3) (op114_my11_div_lt x) hy
        exact ⟨L + 1, by rw [hL, Option.map_some]⟩
      · exact ⟨0, op114_my11_v3_succ_mod x hd⟩

/-- Equal divisibility by every `3^L` means equal valuations. -/
theorem op114_my11_v3_eq_of_dvd (X Y : Nat) (h : ∀ L, (3^L ∣ X ↔ 3^L ∣ Y)) :
    op114_my11_v3 X = op114_my11_v3 Y := by
  cases hX : op114_my11_v3 X with
  | none =>
    have h0 : X = 0 := by
      rcases Nat.eq_zero_or_pos X with h0 | hpos
      · exact h0
      · obtain ⟨L, hL⟩ := op114_my11_v3_exists X (Nat.ne_of_gt hpos)
        rw [hL] at hX
        cases hX.symm
    rw [h0] at h
    have hY : ∀ L, 3^L ∣ Y := fun L => (h L).mp (Nat.dvd_zero _)
    cases hYv : op114_my11_v3 Y with
    | none => rfl
    | some L =>
      exact absurd (hY (L+1)) ((op114_my11_v3_eq_some Y L).mp hYv).2
  | some L =>
    have hs := (op114_my11_v3_eq_some X L).mp hX
    rw [(op114_my11_v3_eq_some Y L).mpr ⟨(h L).mp hs.1, fun hc => hs.2 ((h (L+1)).mpr hc)⟩]

/-- The canonical map is increasing. -/
theorem op114_my11_H_mono (s a b : Nat) (h : a ≤ b) : op114_my11_H s a ≤ op114_my11_H s b := by
  rw [op114_my11_H_affine_all, op114_my11_H_affine_all]
  have := Nat.mul_le_mul_left (4^(3^s)) (op114_my11_mono (s+1) a b h)
  omega

/-- The canonical map is strictly increasing. -/
theorem op114_my11_H_lt_of_lt (s a b : Nat) (h : a < b) : op114_my11_H s a < op114_my11_H s b :=
  Nat.lt_of_lt_of_le (op114_my11_H_strict_mono s a) (op114_my11_H_mono s (a+1) b h)

/-- **THE ISOMETRY, VALUATION FORM** (DC:158-162): `v₃(H_s n − H_s n') = v₃(n − n')` for all `n, n'`
(the truncated differences vanish together because `H_s` is strictly increasing). -/
theorem op114_my11_H_isometry_v3 (s n n' : Nat) :
    op114_my11_v3 (op114_my11_H s n - op114_my11_H s n') = op114_my11_v3 (n - n') := by
  apply op114_my11_v3_eq_of_dvd
  intro L
  rcases Nat.lt_trichotomy n n' with h | h | h
  · have hH : op114_my11_H s n < op114_my11_H s n' := op114_my11_H_lt_of_lt s n n' h
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h), Nat.sub_eq_zero_of_le (Nat.le_of_lt hH)]
  · subst h
    rw [Nat.sub_self (op114_my11_H s n), Nat.sub_self n]
  · exact op114_my11_H_dvd_iff s L n n' (Nat.le_of_lt h)

/-- The same for the chain itself: `v₃(Q_t n − Q_t n') = v₃(n − n')`. -/
theorem op114_my11_Q_isometry_v3 (t n n' : Nat) :
    op114_my11_v3 (gstNavigationConstant t n - gstNavigationConstant t n') = op114_my11_v3 (n - n') := by
  apply op114_my11_v3_eq_of_dvd
  intro L
  rcases Nat.lt_trichotomy n n' with h | h | h
  · have hQ : gstNavigationConstant t n < gstNavigationConstant t n' := op114_my11_lt_of_lt t n n' h
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h), Nat.sub_eq_zero_of_le (Nat.le_of_lt hQ)]
  · subst h
    rw [Nat.sub_self _, Nat.sub_self _]
  · have hle : n' ≤ n := Nat.le_of_lt h
    constructor
    · intro hd
      have hm := (op114_my11_Q_isometry t L n n').mp
        (op114_my11_res_eq_of_dvd_sub (3^L) (gstNavigationConstant t n) (gstNavigationConstant t n')
          (op114_my11_mono t n' n hle) hd)
      exact op114_my11_dvd_sub_of_mod (3^L) n n' (op114_my11_pow3_pos L) hle hm
    · intro hd
      have hm := (op114_my11_Q_isometry t L n n').mpr (op114_my11_res_eq_of_dvd_sub (3^L) n n' hle hd)
      exact op114_my11_dvd_sub_of_mod (3^L) (gstNavigationConstant t n) (gstNavigationConstant t n')
        (op114_my11_pow3_pos L) (op114_my11_mono t n' n hle) hm



/-! ## The shadow theorem, and the chain laws of the canonical map -/

/-- Among the three lifts `t < 3` of a row-`L` value `d < 3`, the advanced value `(d + t) % 3` hits any `δ < 3`. -/
theorem op114_my11_lift_digit (d δ : Nat) (hd : d < 3) (hδ : δ < 3) : (d + (δ + 3 - d) % 3) % 3 = δ := by
  omega

/-- **THE SHADOW THEOREM** (DC:162 "arbitrary finite bad parent prefixes can be shadowed by canonical origin
prefixes"): every word `w < 3^L` is the depth-`L` residue of `H_s n` for exactly one class `n mod 3^L`
(uniqueness is the permutation law); here is the existence half. -/
theorem op114_my11_shadow (s L : Nat) (w : Nat) (hw : w < 3^L) :
    ∃ n, n < 3^L ∧ op114_my11_H s n % 3^L = w := by
  induction L generalizing w with
  | zero =>
    have hw0 : w = 0 := by rw [Nat.pow_zero] at hw; omega
    refine ⟨0, ?_, ?_⟩
    · rw [Nat.pow_zero]; exact Nat.zero_lt_one
    · rw [hw0, Nat.pow_zero]; exact Nat.mod_one _
  | succ L ih =>
    have hpow : 3^(L+1) = 3 * 3^L := by rw [Nat.pow_succ, Nat.mul_comm]
    have hw0 : w % 3^L < 3^L := Nat.mod_lt _ (op114_my11_pow3_pos L)
    obtain ⟨n₀, hn₀, hn₀H⟩ := ih (w % 3^L) hw0
    have hδ : w / 3^L < 3 := by
      rw [hpow] at hw
      exact (Nat.div_lt_iff_lt_mul (op114_my11_pow3_pos L)).mpr (by omega)
    have hd : gstDigitS (op114_my11_H s n₀) L < 3 := gst_digitS_lt_three_allS _ _
    obtain ⟨t, ht⟩ : ∃ t, t = (w / 3^L + 3 - gstDigitS (op114_my11_H s n₀) L) % 3 := ⟨_, rfl⟩
    have htb : t < 3 := by rw [ht]; exact Nat.mod_lt _ (by decide)
    have hdt : (gstDigitS (op114_my11_H s n₀) L + t) % 3 = w / 3^L := by
      rw [ht]
      exact op114_my11_lift_digit _ _ hd hδ
    have hbound : n₀ + t * 3^L < 3^(L+1) := by
      have hmul := Nat.mul_le_mul_right (3^L) (show t ≤ 2 from by omega)
      omega
    refine ⟨n₀ + t * 3^L, hbound, ?_⟩
    have hclass : (n₀ + t * 3^L) % 3^L = n₀ % 3^L := Nat.add_mul_mod_self_right _ _ _
    have hHL : op114_my11_H s (n₀ + t * 3^L) % 3^L = w % 3^L := by
      rw [← hn₀H, (op114_my11_H_isometry s L _ _).mpr hclass]
    have hod : op114_my11_H s (n₀ + t * 3^L) / 3^L % 3 = (gstDigitS (op114_my11_H s n₀) L + t) % 3 :=
      op114_my11_H_odometer s L n₀ t htb
    rw [← Nat.mod_eq_of_lt hw, op114_qw1_class_split _ L, op114_qw1_class_split w L, hHL, hod, hdt,
      Nat.mod_eq_of_lt hδ]

/-- The canonical map is a class function modulo every chain modulus `Q_t m` (`t ≤ s+1`). -/
theorem op114_my11_H_class_chain (s t m n : Nat) (h : t ≤ s + 1) :
    op114_my11_H s n % gstNavigationConstant t m = op114_my11_H s (n % m) % gstNavigationConstant t m := by
  rw [op114_my11_H_affine_all, op114_my11_H_affine_all,
    Nat.add_mod (op114_my11_z s) (4^(3^s) * gstNavigationConstant (s+1) n) (gstNavigationConstant t m),
    Nat.add_mod (op114_my11_z s) (4^(3^s) * gstNavigationConstant (s+1) (n % m)) (gstNavigationConstant t m),
    (op114_my11_mul_mod_right _ (4^(3^s)) (gstNavigationConstant (s+1) n)).symm,
    (op114_my11_mul_mod_right _ (4^(3^s)) (gstNavigationConstant (s+1) (n % m))).symm,
    op114_my11_two_level_modulus t (s+1) n m h]

/-- The class function law at depth `L` (the permutation preserves classes). -/
theorem op114_my11_H_class (s L n t : Nat) :
    op114_my11_H s (n + t * 3^L) % 3^L = op114_my11_H s n % 3^L := by
  rw [(op114_my11_H_isometry s L _ _).mpr (Nat.add_mul_mod_self_right n t (3^L))]

/-! ## The t-fold composition of the level lift -/

/-- **THE t-FOLD COMPOSITION** of the lift law `Q_s (3m) = 3 Q_(s+1) m`: `Q_s (3^k m) = 3^k Q_(s+k) m`. -/
theorem op114_my11_lift_pow3 (s k m : Nat) : gstNavigationConstant s (3^k * m) = 3^k * gstNavigationConstant (s + k) m := by
  induction k generalizing s with
  | zero => rw [Nat.pow_zero, Nat.one_mul, Nat.one_mul, Nat.add_zero]
  | succ k ih =>
    have e1 : 3^(k+1) * m = 3 * (3^k * m) := by rw [Nat.pow_succ]; ac_rfl
    have e2 : s + (k + 1) = (s + 1) + k := by omega
    rw [e1, op114_my11_mul3, ih (s + 1), e2, Nat.pow_succ, Nat.mul_comm (3^k) 3]
    ac_rfl

/-! ## The binary quotient tower: parity and the prefix-one fingerprint -/

/-- **PARITY IN EVERY QUOTIENT `M_t`** (DC:98-99): a chain state `Q_s b` is `0` in `M_t` for even `b`
and `Q_s 1` (= `c_s`) for odd `b`, for every `t ≤ s`. -/
theorem op114_my11_parity_even (s t b : Nat) (h : t ≤ s) (hb : b % 2 = 0) :
    gstNavigationConstant s b % op114_my11_M t = 0 := by
  have hmod : gstNavigationConstant s b % op114_my11_M s = gstNavigationConstant s (b % 2) :=
    op114_my11_origin_modulus_exact s b 2 (by decide)
  have hd : op114_my11_M t ∣ op114_my11_M s := op114_my11_tower t s h
  calc gstNavigationConstant s b % op114_my11_M t
      = gstNavigationConstant s b % op114_my11_M s % op114_my11_M t :=
        (Nat.mod_mod_of_dvd (gstNavigationConstant s b) hd).symm
    _ = gstNavigationConstant s (b % 2) % op114_my11_M t := by rw [hmod]
    _ = 0 := by rw [hb, op114_my11_Q_zero]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_zero _)

theorem op114_my11_parity_odd (s t b : Nat) (h : t ≤ s) (hb : b % 2 = 1) :
    gstNavigationConstant s b % op114_my11_M t = gstNavigationConstant s 1 % op114_my11_M t := by
  have hmod : gstNavigationConstant s b % op114_my11_M s = gstNavigationConstant s (b % 2) :=
    op114_my11_origin_modulus_exact s b 2 (by decide)
  rw [hb] at hmod
  have hd : op114_my11_M t ∣ op114_my11_M s := op114_my11_tower t s h
  rw [(Nat.mod_mod_of_dvd (gstNavigationConstant s b) hd).symm, hmod]

/-- **THE PREFIX-ONE FINGERPRINT, ODD ORIGIN** (DC:224 `3H_s(n) ≡ -1 (mod M_t)`): for odd `n` and `t ≤ s`,
`M_t` divides `3 H_s(n) + 1`. -/
theorem op114_my11_fingerprint_odd (s t n : Nat) (h : t ≤ s) (hn : n % 2 = 1) :
    op114_my11_M t ∣ 3 * op114_my11_H s n + 1 := by
  have hb : (1 + 3 * n) % 2 = 0 := by omega
  have hmod := op114_my11_parity_even s t (1 + 3 * n) h hb
  rw [op114_my11_H_law s n]
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

/-- **THE PREFIX-ONE FINGERPRINT, EVEN ORIGIN** (DC:232 `3H_s(n) ≡ c_s - 1 (mod M_t)`): for even `n` and
`t ≤ s`, `M_t` divides `(3 H_s(n) + 1) - Q_s 1`. -/
theorem op114_my11_fingerprint_even (s t n : Nat) (h : t ≤ s) (hn : n % 2 = 0) :
    op114_my11_M t ∣ (3 * op114_my11_H s n + 1) - gstNavigationConstant s 1 := by
  have hb : (1 + 3 * n) % 2 = 1 := by omega
  have hmod := op114_my11_parity_odd s t (1 + 3 * n) h hb
  have hle : gstNavigationConstant s 1 ≤ gstNavigationConstant s (1 + 3 * n) :=
    op114_my11_mono s 1 (1 + 3 * n) (by omega)
  rw [op114_my11_H_law s n]
  exact op114_my11_dvd_sub_of_mod (op114_my11_M t) (gstNavigationConstant s (1 + 3 * n)) (gstNavigationConstant s 1)
    (op114_my11_M_pos t) hle hmod

/-- The universal mod-455 residue (DC:238): `H_s(n) ≡ 303 (mod 455)` for odd `n`, `1 ≤ s`. -/
theorem op114_my11_H_303 (s n : Nat) (hs : 1 ≤ s) (hn : n % 2 = 1) : op114_my11_H s n % 455 = 303 := by
  have hd := op114_my11_fingerprint_odd s 1 n (by omega) hn
  rw [op114_my11_M_one] at hd
  obtain ⟨j, hj⟩ := hd
  have hdm := Nat.div_add_mod (op114_my11_H s n) 455
  have hlt : op114_my11_H s n % 455 < 455 := Nat.mod_lt _ (by decide)
  omega

/-! ## The recursion of the canonical map across levels (DC:256) -/

/-- **NESTED PREFIX-ONE STATE** (DC:256 `H_s(3u+1) = 3 (w_s + A_s H_(s+1)(u))`, `3 w_s = z_s + A_s`):
the parent residue at origin `3u+1` is the child's parent residue through the affine unit map `x ↦ A_s x`. -/
theorem op114_my11_H_nested_one (s u : Nat) :
    op114_my11_H s (3 * u + 1) = op114_my11_z s + 4^(3^s) + 3 * 4^(3^s) * op114_my11_H (s + 1) u := by
  rw [op114_my11_H_affine_all, show 3 * u + 1 = 1 + 3 * u from by omega, ← op114_my11_H_law (s+1) u,
    Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (4^(3^s)) 3]
  ac_rfl

/-- The divisible-origin branch: `H_s(3u) = z_s + 3 A_s Q_(s+2)(u)` (the child tail, no prefix one). -/
theorem op114_my11_H_nested_zero (s u : Nat) :
    op114_my11_H s (3 * u) = op114_my11_z s + 3 * 4^(3^s) * gstNavigationConstant (s + 2) u := by
  rw [op114_my11_H_affine_all, op114_my11_mul3 (s+1) u]
  ac_rfl



/-! ## The finite-classifier no-go (DC:164-166) -/

/-- **EVERY CLASS CARRIES A LOUD ROW**: in every class `n mod 3^L` there is a lift whose `H_s` state has the
digit 2 at row `L` (the odometer advances row `L` through all three trits). -/
theorem op114_my11_class_has_loud_lift (s L n : Nat) :
    ∃ t, t < 3 ∧ gstDigitS (op114_my11_H s (n + t * 3^L)) L = 2 := by
  have hd : gstDigitS (op114_my11_H s n) L < 3 := gst_digitS_lt_three_allS _ _
  refine ⟨(2 + 3 - gstDigitS (op114_my11_H s n) L) % 3, Nat.mod_lt _ (by decide), ?_⟩
  rw [op114_my11_H_odometer s L n _ (Nat.mod_lt _ (by decide))]
  exact op114_my11_lift_digit (gstDigitS (op114_my11_H s n) L) 2 hd (by decide)

/-- **EVERY CLASS CARRIES A LOUD POWER**: in every class `n mod 3^L` there is a lift whose power
`4^(3^s (1 + 3n))` carries a digit 2 (at column `s + 2 + L`). -/
theorem op114_my11_class_has_loud_power (s L n : Nat) :
    ∃ t, t < 3 ∧ hasTernaryTwo (4^(3^s * (1 + 3 * (n + t * 3^L)))) = true := by
  obtain ⟨t, ht, hd⟩ := op114_my11_class_has_loud_lift s L n
  refine ⟨t, ht, ?_⟩
  rw [op114_my11_H_rows s (n + t * 3^L) L] at hd
  exact hasTernaryTwo_of_digit _ (s + 2 + L) hd

/-- Level zero: every class `n mod 3^L` contains an exponent whose power `4^(1+3n)` carries a digit 2. -/
theorem op114_my11_class_has_loud_zero (L n : Nat) :
    ∃ t, t < 3 ∧ hasTernaryTwo (4^(1 + 3 * (n + t * 3^L))) = true := by
  obtain ⟨t, ht, hd⟩ := op114_my11_class_has_loud_power 0 L n
  refine ⟨t, ht, ?_⟩
  rw [Nat.pow_zero, Nat.one_mul] at hd
  exact hd

/-- The power `4^1 = 4 = 11_3` is quiet. -/
theorem op114_my11_hasTwo_four : hasTernaryTwo 4 = false := by
  rw [hasTernaryTwo.eq_def 4, if_neg (show 4 ≠ 0 from by decide), if_neg (show 4 % 3 ≠ 2 from by decide),
    show 4 / 3 = 1 from by decide, hasTernaryTwo.eq_def 1, if_neg (show 1 ≠ 0 from by decide),
    if_neg (show 1 % 3 ≠ 2 from by decide), show 1 / 3 = 0 from by decide]
  exact hasTernaryTwo_zero_lemma

/-- The power `4^(1+3n)` is quiet iff the state `H_0 n` is quiet: `4^(1+3n) = 4 + 9 H_0 n`. -/
theorem op114_my11_power_eq (n : Nat) : 4^(1 + 3 * n) = 4 + 9 * op114_my11_H 0 n := by
  have h0 := pg_navigation_decomposition_zero (1 + 3 * n)
  have h1 := op114_my11_H_law 0 n
  have e : 3 ^ 0 * (1 + 3 * n) = 1 + 3 * n := by rw [Nat.pow_zero, Nat.one_mul]
  rw [e] at h0
  omega

theorem op114_my11_one_add_three_div (y : Nat) : (1 + 3 * y) / 3 = y := by omega

theorem op114_my11_hasTwo_add4_mul9 (x : Nat) : hasTernaryTwo (4 + 9 * x) = hasTernaryTwo x := by
  have h1 : 4 + 9 * x = 1 + 3 * (1 + 3 * x) := by omega
  have h2 : hasTernaryTwo (1 + 3 * (1 + 3 * x)) = hasTernaryTwo (1 + 3 * x) := by
    rw [hasTernaryTwo]
    rw [if_neg (show 1 + 3 * (1 + 3 * x) ≠ 0 from by omega), if_neg (show (1 + 3 * (1 + 3 * x)) % 3 ≠ 2 from by omega),
      op114_my11_one_add_three_div]
  have h3 : hasTernaryTwo (1 + 3 * x) = hasTernaryTwo x := by
    rw [hasTernaryTwo]
    rw [if_neg (show 1 + 3 * x ≠ 0 from by omega), if_neg (show (1 + 3 * x) % 3 ≠ 2 from by omega),
      op114_my11_one_add_three_div]
  rw [h1, h2, h3]

/-- **QUIET POWERS ARE QUIET STATES**: `4^(1+3n)` has no digit 2 iff `H_0 n` has none. -/
theorem op114_my11_quiet_iff (n : Nat) :
    hasTernaryTwo (4^(1 + 3 * n)) = false ↔ hasTernaryTwo (op114_my11_H 0 n) = false := by
  rw [op114_my11_power_eq, op114_my11_hasTwo_add4_mul9]

/-- **THE FINITE-CLASSIFIER NO-GO**: a classifier that reads only the class `n mod 3^L` and never calls a
loud power quiet must call every exponent loud. -/
theorem op114_my11_classifier_nogo (L : Nat) (C : Nat → Bool)
    (hC : ∀ n n', n % 3^L = n' % 3^L → C n = C n')
    (hsound : ∀ n, C n = false → hasTernaryTwo (4^(1 + 3 * n)) = false) :
    ∀ n, C n = true := by
  intro n
  cases hCn : C n with
  | true => rfl
  | false =>
    obtain ⟨t, ht, hd⟩ := op114_my11_class_has_loud_zero L n
    have hsame : C (n + t * 3^L) = C n := hC _ _ (Nat.add_mul_mod_self_right n t (3^L))
    rw [hsound (n + t * 3^L) (hsame.trans hCn)] at hd
    cases hd

/-- **NO CORRECT FINITE CLASSIFIER EXISTS**: for every depth `L`, no classifier depending on `n mod 3^L`
only is correct on all exponents `1 + 3n` (the quiet powers `4^1`, `4^4` sit in classes it must call loud). -/
theorem op114_my11_no_correct_classifier (L : Nat) (C : Nat → Bool)
    (hC : ∀ n n', n % 3^L = n' % 3^L → C n = C n') :
    ∃ n, C n ≠ hasTernaryTwo (4^(1 + 3 * n)) := by
  have hq : hasTernaryTwo (4^(1 + 3 * 0)) = false := by
    rw [Nat.mul_zero, Nat.add_zero, Nat.pow_one]
    exact op114_my11_hasTwo_four
  refine Classical.byContradiction (fun h => ?_)
  have hall : ∀ n, C n = hasTernaryTwo (4^(1 + 3 * n)) := by
    intro n
    have hn : ¬ (C n ≠ hasTernaryTwo (4^(1 + 3 * n))) := fun hk => h ⟨n, hk⟩
    exact Classical.not_not.mp hn
  have htrue := op114_my11_classifier_nogo L C hC (fun n hk => (hall n).symm.trans hk) 0
  rw [hall 0, hq] at htrue
  cases htrue

/-- Survivor class at depth `L`: the first `L` rows of the `H_s` state avoid the digit 2. -/
def op114_my11_survivor (s L n : Nat) : Prop := ∀ j, j < L → gstDigitS (op114_my11_H s n) j ≠ 2

/-- Survivor classes are classes: the property depends on `n mod 3^L` only (the permutation law). -/
theorem op114_my11_survivor_class (s L n t : Nat) (h : op114_my11_survivor s L n) :
    op114_my11_survivor s L (n + t * 3^L) := by
  intro j hj
  have hres := op114_my11_H_class s L n t
  rw [op114_my11_rows_of_mod L _ _ hres j hj]
  exact h j hj

/-- **SURVIVOR CLASSES ARE NOT QUIET CLASSES**: inside every survivor class at depth `L` there is an
exponent of the same class that is still a survivor and whose power carries a digit 2 (at column `L + 2`). -/
theorem op114_my11_survivor_has_loud (L n : Nat) (h : op114_my11_survivor 0 L n) :
    ∃ m, m % 3^L = n % 3^L ∧ op114_my11_survivor 0 L m ∧ hasTernaryTwo (4^(1 + 3 * m)) = true := by
  obtain ⟨t, ht, hd⟩ := op114_my11_class_has_loud_zero L n
  refine ⟨n + t * 3^L, Nat.add_mul_mod_self_right n t (3^L), op114_my11_survivor_class 0 L n t h, hd⟩

/-- **THE QUIET TREE IS BINARY IN THE `H` CHART**: of the three lifts of a survivor class, exactly two are
survivors at the next depth (the third carries the digit 2 at row `L`). -/
theorem op114_my11_two_quiet_lifts (s L n : Nat) (h : op114_my11_survivor s L n) :
    ∃ t₁ t₂, t₁ < t₂ ∧ t₂ < 3 ∧ op114_my11_survivor s (L+1) (n + t₁ * 3^L)
      ∧ op114_my11_survivor s (L+1) (n + t₂ * 3^L)
      ∧ ∀ t, t < 3 → op114_my11_survivor s (L+1) (n + t * 3^L) → t = t₁ ∨ t = t₂ := by
  have hd : gstDigitS (op114_my11_H s n) L < 3 := gst_digitS_lt_three_allS _ _
  have hod : ∀ t, t < 3 → gstDigitS (op114_my11_H s (n + t * 3^L)) L = (gstDigitS (op114_my11_H s n) L + t) % 3 :=
    fun t ht => op114_my11_H_odometer s L n t ht
  have hrows : ∀ t, ∀ j, j < L → gstDigitS (op114_my11_H s (n + t * 3^L)) j = gstDigitS (op114_my11_H s n) j := by
    intro t j hj
    have hres := op114_my11_H_class s L n t
    rw [op114_my11_rows_of_mod L _ _ hres j hj]
  have hcase : gstDigitS (op114_my11_H s n) L = 0 ∨ gstDigitS (op114_my11_H s n) L = 1
      ∨ gstDigitS (op114_my11_H s n) L = 2 := by omega
  have hsurv : ∀ t, t < 3 → gstDigitS (op114_my11_H s (n + t * 3^L)) L ≠ 2 →
      op114_my11_survivor s (L+1) (n + t * 3^L) := by
    intro t ht hne j hj
    rcases Nat.lt_or_ge j L with hjL | hjL
    · rw [hrows t j hjL]; exact h j hjL
    · have : j = L := by omega
      subst this
      exact hne
  rcases hcase with hc | hc | hc
  · refine ⟨0, 1, by decide, by decide, ?_, ?_, ?_⟩
    · refine hsurv 0 (by decide) ?_
      rw [hod 0 (by decide), hc]
      decide
    · refine hsurv 1 (by decide) ?_
      rw [hod 1 (by decide), hc]
      decide
    · intro t ht hs
      have hne : gstDigitS (op114_my11_H s (n + t * 3^L)) L ≠ 2 := hs L (by omega)
      rw [hod t ht, hc] at hne
      omega
  · refine ⟨0, 2, by decide, by decide, ?_, ?_, ?_⟩
    · refine hsurv 0 (by decide) ?_
      rw [hod 0 (by decide), hc]
      decide
    · refine hsurv 2 (by decide) ?_
      rw [hod 2 (by decide), hc]
      decide
    · intro t ht hs
      have hne : gstDigitS (op114_my11_H s (n + t * 3^L)) L ≠ 2 := hs L (by omega)
      rw [hod t ht, hc] at hne
      omega
  · refine ⟨1, 2, by decide, by decide, ?_, ?_, ?_⟩
    · refine hsurv 1 (by decide) ?_
      rw [hod 1 (by decide), hc]
      decide
    · refine hsurv 2 (by decide) ?_
      rw [hod 2 (by decide), hc]
      decide
    · intro t ht hs
      have hne : gstDigitS (op114_my11_H s (n + t * 3^L)) L ≠ 2 := hs L (by omega)
      rw [hod t ht, hc] at hne
      omega

/-! ## Axioms -/

#print axioms op114_my11_decomp
#print axioms op114_my11_pow3_pos
#print axioms op114_my11_Q_zero
#print axioms op114_my11_Q_one_pos
#print axioms op114_my11_add
#print axioms op114_my11_step
#print axioms op114_my11_strict_mono
#print axioms op114_my11_mono
#print axioms op114_my11_lt_of_lt
#print axioms op114_my11_dvd_mul_left
#print axioms op114_my11_multiple_dvd
#print axioms op114_my11_origin_modulus_all
#print axioms op114_my11_origin_modulus_exact
#print axioms op114_my11_dfold
#print axioms op114_my11_blocks_mod3
#print axioms op114_my11_mul3
#print axioms op114_my11_nest_step
#print axioms op114_my11_nest
#print axioms op114_my11_two_level_modulus
#print axioms op114_my11_M_one
#print axioms op114_my11_blocks_three
#print axioms op114_my11_tower_cofactor
#print axioms op114_my11_tower_step
#print axioms op114_my11_tower
#print axioms op114_my11_M_pos
#print axioms op114_my11_unit_pow
#print axioms op114_my11_unit_pow_mod
#print axioms op114_my11_multiplier_order
#print axioms op114_my11_dvd_of_mul_dvd
#print axioms op114_my11_mod_bound
#print axioms op114_my11_add_mod_self_eq
#print axioms op114_my11_dvd_sub_of_mod
#print axioms op114_my11_res_eq_of_dvd_sub
#print axioms op114_my11_div3_dvd
#print axioms op114_my11_mod_div3
#print axioms op114_my11_one_mod_pow3
#print axioms op114_my11_mod_mul3
#print axioms op114_my11_mod_div3_iff
#print axioms op114_my11_add_mod_cancel
#print axioms op114_my11_mul_mod_right
#print axioms op114_my11_coprime_3_4pow
#print axioms op114_my11_unit_cancel
#print axioms op114_my11_transport_residue
#print axioms op114_my11_Q_one_mod3
#print axioms op114_my11_H_law
#print axioms op114_my11_H_affine
#print axioms op114_my11_H_residue
#print axioms op114_my11_Q_one_eq
#print axioms op114_my11_H_affine_all
#print axioms op114_my11_z_zero
#print axioms op114_my11_z_of_c
#print axioms op114_my11_H_zero
#print axioms op114_my11_digit_shift
#print axioms op114_my11_H_rows
#print axioms op114_my11_H_odometer
#print axioms op114_my11_mod_of_rows
#print axioms op114_my11_rows_of_mod
#print axioms op114_my11_Q_isometry
#print axioms op114_my11_H_isometry
#print axioms op114_my11_H_strict_mono
#print axioms op114_my11_H_dvd_iff
#print axioms op114_my11_dvd_mul3
#print axioms op114_my11_v3_succ_mod
#print axioms op114_my11_v3_succ_div
#print axioms op114_my11_three_mul_div
#print axioms op114_my11_div_lt
#print axioms op114_my11_v3_eq_some
#print axioms op114_my11_v3_exists
#print axioms op114_my11_v3_eq_of_dvd
#print axioms op114_my11_H_mono
#print axioms op114_my11_H_lt_of_lt
#print axioms op114_my11_H_isometry_v3
#print axioms op114_my11_Q_isometry_v3
#print axioms op114_my11_lift_digit
#print axioms op114_my11_shadow
#print axioms op114_my11_H_class_chain
#print axioms op114_my11_H_class
#print axioms op114_my11_lift_pow3
#print axioms op114_my11_parity_even
#print axioms op114_my11_parity_odd
#print axioms op114_my11_fingerprint_odd
#print axioms op114_my11_fingerprint_even
#print axioms op114_my11_H_303
#print axioms op114_my11_H_nested_one
#print axioms op114_my11_H_nested_zero
#print axioms op114_my11_class_has_loud_lift
#print axioms op114_my11_class_has_loud_power
#print axioms op114_my11_class_has_loud_zero
#print axioms op114_my11_hasTwo_four
#print axioms op114_my11_power_eq
#print axioms op114_my11_one_add_three_div
#print axioms op114_my11_hasTwo_add4_mul9
#print axioms op114_my11_quiet_iff
#print axioms op114_my11_classifier_nogo
#print axioms op114_my11_no_correct_classifier
#print axioms op114_my11_survivor_class
#print axioms op114_my11_survivor_has_loud
#print axioms op114_my11_two_quiet_lifts
