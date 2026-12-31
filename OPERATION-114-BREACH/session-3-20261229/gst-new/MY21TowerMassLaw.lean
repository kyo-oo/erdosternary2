-- Operation 114, seat MY21 (wave 19, session 3): THE TOWER, THE CONSERVED MASS, AND THE FORCING OPERATOR.
--
-- Boss's moves 20 (the nested binary quotient tower), 21 (EQ2 global weight: the event word as one conserved
-- mass) and 25 (the handwritten Ω/U/Navigation operator, forcing part), as exact laws or exact no-gos.
-- Repository mathematics only: ErdosTernary2.lean (the monolith) and the kernel-checked seat modules
-- MY11CardinalChainLaw, PADivisionAForcingLaw, PFDivisionFCarryGeometryLaw, S2MirrorLaw.  Sources: DC:97-100
-- (tower), DC:104-108 (EQ2 factor 13), EQ:52-140 (the event word `J_p`, its classification, EQ3/EQ4 as its
-- projections), ET L11495-11749 (HandwrittenOmegaOperatorScratch: "the parts of Boss's handwritten operator that
-- can be stated without any new forcing axiom"), GST_V2_HANDWRITTEN_SEED_RECONSTRUCTION §12-13 (the forcing
-- statement and the prohibition of "an axiom saying the half-phase must cross").
--
-- Objects.  `op114_my11_M t = Q_t(2)` (MY11) is the tower; `op114_my21_symbol R p = d_p(R) + 3·e_p(R)` with
-- `e_p(R) = d_p(4R)` is Boss's event symbol (EQ:77); `op114_my21_mass R N = Σ_{p<N} J_p·3^p` is the mass of the
-- event word; `op114_my21_forcing` is the unbuilt forcing part of the handwritten operator as a proposition
-- (every canonical parent `Q_s(1+3n)`, `s ≥ 1`, `n ≥ 1`, is forced through a Happy Gate).  The target
-- (every `4^K`, `K ≥ 5`, has a ternary digit two) is NOT proved by this file.
-- Labels (RESTATEMENT = a repository theorem in the palette's form; NEW = not in the clone):
--   RESTATEMENT: op114_my21_tower_step (MY11), op114_my21_three_H_minus_one (MY11 fingerprint, residue form),
--     op114_my21_mass_prefix (EQ:83), op114_my21_mass_total / _ceiling (DC:104-108),
--     op114_my21_event_of_symbol_* (EQ:85-94 through S2 and PF), op114_my21_forcing_iff_no_bad_trace
--     (ET L8548 / L8586).
--   NEW: the period law of the powers of four in the tower and the parity detector (op114_my21_power_unit,
--     op114_my21_power_period, op114_my21_power_parity, op114_my21_power_not_one, op114_my21_parity_iff,
--     op114_my21_tower_product, op114_my21_tower_gt_one);
--     the quiet-classes no-go (op114_my21_pigeonhole, op114_my21_three_pow_congruent_one,
--     op114_my21_quiet_tower_*, op114_my21_quiet_classes, op114_my21_quiet_classes_infinite,
--     op114_my21_tower_not_divisible, op114_my21_tower_quiet_classes);
--     the digit-sum identity, the quiet row-word laws (op114_my21_cell_symbols,
--     op114_my21_cell_symbol_carry_one, op114_my21_quiet_row_symbols, op114_my21_quiet_row_tile); the forcing
--     definition and its exact status (op114_my21_forcing, op114_my21_forcing_forbids_cantorian,
--     op114_my21_forcing_implies_target_three, op114_my21_target_split, op114_my21_target_of_forcing,
--     op114_my21_forcing_fails_at_zero, op114_my21_one_origin_exceptions, op114_my21_quiet_power_four).
--   Helpers (core arithmetic or single-module restatements): op114_my21_power_unit_aux, op114_my21_three_pow_ge,
--     op114_my21_digit_low / _zero / _one / _high, op114_my21_quiet_shift, op114_my21_quiet_digits_hasTwo_false,
--     op114_my21_state_*, op114_my21_event_neither_iff, op114_my21_dead_class, the two TEST theorems.
--
-- Tactics: core Lean only.  No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import MY11CardinalChainLaw
import PADivisionAForcingLaw
import PFDivisionFCarryGeometryLaw
import S2MirrorLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTClimbInfiniteFamily (CantorianPower)

/-! ## A. The tower and the powers of four (move 20) -/

/-- RESTATEMENT (MY11 `op114_my11_tower_step`, DC:97-100): the nested binary quotient tower `M_t = Q_t(2)`
satisfies `M_t ∣ M_(t+1)`. -/
theorem op114_my21_tower_step (t : Nat) : op114_my11_M t ∣ op114_my11_M (t + 1) :=
  op114_my11_tower_step t

/-- RESTATEMENT (MY11 `op114_my11_fingerprint_odd`, DC:224, in residue form): for odd `n` and `t ≤ s` the
canonical parent residue satisfies `3·H_s(n) ≡ −1 (mod M_t)`. -/
theorem op114_my21_three_H_minus_one (s t n : Nat) (h : t ≤ s) (hn : n % 2 = 1) :
    3 * op114_my11_H s n % op114_my11_M t = op114_my11_M t - 1 := by
  have hM : 0 < op114_my11_M t := op114_my11_M_pos t
  obtain ⟨k, hk⟩ := op114_my11_fingerprint_odd s t n h hn
  cases k with
  | zero => rw [Nat.mul_zero] at hk; omega
  | succ k =>
    rw [Nat.mul_succ] at hk
    have e : 3 * op114_my11_H s n = op114_my11_M t * k + (op114_my11_M t - 1) := by omega
    rw [e, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.sub_lt hM (by decide))]

/-- The decomposition at `b = 2`: `4^(2·3^t) = 1 + 3^(t+1)·M_t`. -/
theorem op114_my21_power_unit_aux (t : Nat) : 4 ^ (2 * 3^t) = 1 + 3^(t+1) * op114_my11_M t := by
  unfold op114_my11_M
  rw [show 2 * 3^t = 3^t * 2 from Nat.mul_comm 2 (3^t), op114_my11_decomp t 2]

/-- The tower as a product: `M_t = Q_t(1) · (1 + 4^(3^t))`. -/
theorem op114_my21_tower_product (t : Nat) :
    op114_my11_M t = gstNavigationConstant t 1 * (1 + 4^(3^t)) := by
  unfold op114_my11_M
  rw [show 2 = 1 + 1 from by decide, op114_my11_add t 1 1, Nat.mul_one, Nat.mul_add, Nat.mul_one,
    Nat.mul_comm (4 ^ 3^t) (gstNavigationConstant t 1)]

/-- Every quotient of the tower exceeds one. -/
theorem op114_my21_tower_gt_one (t : Nat) : 1 < op114_my11_M t := by
  rw [op114_my21_tower_product]
  have hc := op114_my11_Q_one_pos t
  have hA : 4 ≤ 4^(3^t) := Nat.pow_le_pow_of_le (by decide : 1 < 4) (op114_my11_pow3_pos t)
  have h : 1 * 5 ≤ gstNavigationConstant t 1 * (1 + 4^(3^t)) :=
    Nat.mul_le_mul hc (by omega)
  omega

/-- **THE PERFECT POWER IS ONE IN THE TOWER** (NEW): `4^(2·3^t) ≡ 1 (mod M_t)`. -/
theorem op114_my21_power_unit (t : Nat) : 4 ^ (2 * 3^t) % op114_my11_M t = 1 % op114_my11_M t := by
  rw [op114_my21_power_unit_aux, Nat.add_mul_mod_self_right]

/-- **THE PERIOD LAW** (NEW): in every quotient `M_t` the powers of four repeat with period `2·3^t`: the residue
of `4^K` in `M_t` depends only on `K mod 2·3^t`. -/
theorem op114_my21_power_period (t K : Nat) :
    4 ^ K % op114_my11_M t = 4 ^ (K % (2 * 3^t)) % op114_my11_M t := by
  have hK : (2 * 3^t) * (K / (2 * 3^t)) + K % (2 * 3^t) = K := by
    have h := Nat.mod_add_div K (2 * 3^t); omega
  have hexp : 4 ^ ((2 * 3^t) * (K / (2 * 3^t)) + K % (2 * 3^t))
      = (4 ^ (2 * 3^t)) ^ (K / (2 * 3^t)) * 4 ^ (K % (2 * 3^t)) := by
    rw [Nat.pow_add, Nat.pow_mul]
  have hunit : (4 ^ (2 * 3^t)) ^ (K / (2 * 3^t)) % op114_my11_M t = 1 % op114_my11_M t := by
    rw [op114_my21_power_unit_aux]
    exact op114_my11_unit_pow_mod _ _ _ ⟨3^(t+1), Nat.mul_comm _ _⟩
  have step1 : 4 ^ K % op114_my11_M t
      = 4 ^ ((2 * 3^t) * (K / (2 * 3^t)) + K % (2 * 3^t)) % op114_my11_M t := by rw [hK]
  rw [step1, hexp, Nat.mul_mod, hunit, Nat.mod_eq_of_lt (op114_my21_tower_gt_one t), Nat.one_mul, Nat.mod_mod]

theorem op114_my21_three_pow_ge (t : Nat) : t + 1 ≤ 3^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hp : 0 < 3^t := op114_my11_pow3_pos t
    rw [Nat.pow_succ]
    omega

/-- **THE POWER READS THE ORIGIN'S PARITY** (NEW; DC:98-99 for the chain, here for the power itself): for `t ≤ s`
the residue of `4^(3^s·b)` in `M_t` is `1` when `b` is even and `4^(3^t)` when `b` is odd. -/
theorem op114_my21_power_parity (s t b : Nat) (h : t ≤ s) :
    4 ^ (3^s * b) % op114_my11_M t = 4 ^ (3^t * (b % 2)) % op114_my11_M t := by
  have hsplit : 3^s = 3^t * 3^(s - t) := by
    have hk := (Nat.pow_add 3 t (s - t)).symm
    rw [show t + (s - t) = s from by omega] at hk
    exact hk.symm
  have hpow : 3^s * b = 3^t * (3^(s - t) * b) := by rw [hsplit]; ac_rfl
  have h3 : 3^(s - t) % 2 = 1 := by
    rw [Nat.pow_mod, show 3 % 2 = 1 from by decide, Nat.one_pow] <;>
      rw [Nat.mod_eq_of_lt (by decide : 1 < 2)]
  have hy : (3^(s - t) * b) % 2 = b % 2 := by rw [Nat.mul_mod, h3, Nat.one_mul, Nat.mod_mod]
  have e : (3^t * (3^(s - t) * b)) % (2 * 3^t) = 3^t * (b % 2) := by
    rw [show 2 * 3^t = 3^t * 2 from Nat.mul_comm 2 (3^t), Nat.mod_mul, Nat.mul_mod_right, Nat.zero_add,
      Nat.mul_div_cancel_left _ (op114_my11_pow3_pos t), hy]
  rw [op114_my21_power_period, hpow, e]


/-- **THE ORDER LAW** (NEW): `4^(3^t) ≢ 1 (mod M_t)`.  The order of four in `M_t` divides `2·3^t` (the period
law) and does not divide `3^t`. -/
theorem op114_my21_power_not_one (t : Nat) : 4 ^ (3^t) % op114_my11_M t ≠ 1 % op114_my11_M t := by
  have hc : 0 < gstNavigationConstant t 1 := op114_my11_Q_one_pos t
  have hM := op114_my21_tower_product t
  have hroom : 3^(t+1) + 1 ≤ 4^(3^t) := by
    have hA : 3^t ≤ 4^t := Nat.pow_le_pow_left (by decide : 3 ≤ 4) t
    have hA' : 3 * 3^t + 1 ≤ 4 * 4^t := by
      have h1 := op114_my11_pow3_pos t
      omega
    rw [← Nat.pow_succ', ← Nat.pow_succ'] at hA'
    exact Nat.le_trans hA' (Nat.pow_le_pow_of_le (by decide : 1 < 4) (op114_my21_three_pow_ge t))
  have hA : (3^(t+1) + 1) * gstNavigationConstant t 1 ≤ 4^(3^t) * gstNavigationConstant t 1 :=
    Nat.mul_le_mul_right _ hroom
  have hB : 1 + 3^(t+1) * gstNavigationConstant t 1 ≤ (3^(t+1) + 1) * gstNavigationConstant t 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add_left hc _
  have hM' : gstNavigationConstant t 1 * (1 + 4^(3^t))
      = gstNavigationConstant t 1 + 4^(3^t) * gstNavigationConstant t 1 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (4^(3^t)) (gstNavigationConstant t 1)]
  have hC : 4^(3^t) * gstNavigationConstant t 1 < op114_my11_M t := by
    rw [hM, hM']
    exact Nat.lt_add_of_pos_left hc
  have hmod : 4 ^ (3^t) % op114_my11_M t = 1 + 3^(t+1) * gstNavigationConstant t 1 := by
    have h1 := op114_my11_decomp t 1
    rw [Nat.mul_one] at h1
    rw [h1]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hB hA) hC)
  rw [hmod, Nat.mod_eq_of_lt (op114_my21_tower_gt_one t)]
  intro h
  have hx : 3^(t+1) * gstNavigationConstant t 1 = 0 :=
    Nat.add_left_cancel (by rw [← Nat.add_zero 1]; exact h)
  exact absurd hx (Nat.ne_of_gt (Nat.mul_pos (op114_my11_pow3_pos (t+1)) hc))

/-- **COROLLARY — THE TOWER IS A PARITY DETECTOR OF THE ORIGIN** (NEW): in every quotient `M_t` (`t ≤ s`) two
origins give the same residue of `4^(3^s·b)` iff they have the same parity. -/
theorem op114_my21_parity_iff (s t b b' : Nat) (h : t ≤ s) :
    4 ^ (3^s * b) % op114_my11_M t = 4 ^ (3^s * b') % op114_my11_M t ↔ b % 2 = b' % 2 := by
  rw [op114_my21_power_parity s t b h, op114_my21_power_parity s t b' h]
  have hzero : 4 ^ (3^t * 0) % op114_my11_M t = 1 % op114_my11_M t := by
    rw [Nat.mul_zero, Nat.pow_zero]
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rcases Nat.mod_two_eq_zero_or_one b' with hb' | hb'
  · rw [hb, hb']
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [hb, hb', hzero, Nat.mul_one]
    constructor
    · intro h; exact absurd h.symm (op114_my21_power_not_one t)
    · intro h; exact absurd h (by decide)
  · rw [hb, hb', hzero, Nat.mul_one]
    constructor
    · intro h; exact absurd h (op114_my21_power_not_one t)
    · intro h; exact absurd h (by decide)
  · rw [hb, hb']
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## A2. The tower does not read quietness (no-go) -/

/-- **PIGEONHOLE** (core arithmetic): among `M+1` numbers below `M` two coincide. -/
theorem op114_my21_pigeonhole (M : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ M → f i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ f i = f j := by
  induction M generalizing f with
  | zero => have := hf 0 (Nat.zero_le 0); omega
  | succ M ih =>
    by_cases hex : ∃ i, i ≤ M ∧ f i = f (M + 1)
    · obtain ⟨i, hi, hfi⟩ := hex
      exact ⟨i, M + 1, by omega, Nat.le_refl _, hfi⟩
    · have hex' : ∀ i, i ≤ M → f i ≠ f (M + 1) := fun i hi hfi => hex ⟨i, hi, hfi⟩
      have hv : f (M + 1) < M + 1 := hf (M + 1) (Nat.le_refl _)
      obtain ⟨i, j, hij, hjM, hg⟩ := ih (fun i => if f i < f (M + 1) then f i else f i - 1)
        (by
          intro i hi
          have hfi := hf i (Nat.le_succ_of_le hi)
          have hne := hex' i hi
          by_cases h : f i < f (M + 1)
          · rw [if_pos h]; omega
          · rw [if_neg h]; omega)
      refine ⟨i, j, hij, Nat.le_succ_of_le hjM, ?_⟩
      have hfi := hf i (Nat.le_succ_of_le (by omega : i ≤ M))
      have hfj := hf j (Nat.le_succ_of_le (by omega : j ≤ M))
      have hnei := hex' i (by omega)
      have hnej := hex' j (by omega)
      split at hg <;> split at hg <;> omega

/-- **EULER FOR THREE** (core proof: pigeonhole + unit cancellation): if `0 < M` and `3 ∤ M`, then `3^d ≡ 1
(mod M)` for some `d > 0`. -/
theorem op114_my21_three_pow_congruent_one (M : Nat) (hM : 0 < M) (h3 : M % 3 ≠ 0) :
    ∃ d, 0 < d ∧ 3^d % M = 1 % M := by
  obtain ⟨i, j, hij, _, heq⟩ := op114_my21_pigeonhole M (fun i => 3^i % M) (fun i _ => Nat.mod_lt _ hM)
  have hcop : M.Coprime 3 := by
    have hmod : M % 3 < 3 := Nat.mod_lt _ (by decide)
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
    rcases (show M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 by omega) with h | h | h
    · exact absurd h h3
    · rw [h, Nat.gcd_one_left]
    · rw [h, Nat.gcd_rec, show 3 % 2 = 1 from by decide, Nat.gcd_one_left]
  have hcop' : M.Coprime (3^i) := hcop.pow_right i
  have hpow : 3^j = 3^i * 3^(j - i) := by rw [← Nat.pow_add]; congr 1; omega
  have hmul : 3^i * 3^(j - i) % M = 3^i * 1 % M := by rw [← hpow, Nat.mul_one]; exact heq.symm
  have hp : 0 < 3^(j - i) := op114_my11_pow3_pos _
  have hd : M ∣ 3^i * (3^(j - i) - 1) := by
    have hsub : 3^i * (3^(j - i) - 1) = 3^i * 3^(j - i) - 3^i * 1 := Nat.mul_sub _ _ _
    rw [hsub]
    exact op114_my11_dvd_sub_of_mod M (3^i * 3^(j - i)) (3^i * 1) hM
      (Nat.mul_le_mul_left _ (Nat.one_le_of_lt hp)) hmul
  have hd' : M ∣ 3^(j - i) - 1 := hcop'.dvd_of_dvd_mul_left hd
  exact ⟨j - i, by omega, op114_my11_res_eq_of_dvd_sub M (3^(j - i)) 1 (Nat.one_le_of_lt hp) hd'⟩

/-- Digit transport below a shift: for `j < L` the digits of `3^L·y + z` below `L` are those of `z`
(through the repository's `gstDigitS_eq_prefix_residue_divS`). -/
theorem op114_my21_digit_low (L y z j : Nat) (hj : j + 1 ≤ L) :
    gstDigitS (3^L * y + z) j = gstDigitS z j := by
  rw [gstDigitS_eq_prefix_residue_divS, gstDigitS_eq_prefix_residue_divS]
  congr 1
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hj), Nat.zero_mul, Nat.zero_mod,
    Nat.zero_add, Nat.mod_mod]

theorem op114_my21_digit_zero (j : Nat) : gstDigitS 0 j = 0 := by
  rw [gstDigitS, Nat.zero_div, Nat.zero_mod]

theorem op114_my21_digit_one (j : Nat) : gstDigitS 1 j ≠ 2 := by
  cases j with
  | zero => rw [gstDigitS, Nat.pow_zero, Nat.div_one]; decide
  | succ j =>
    rw [gstDigitS]
    have h1 : 1 / 3^(j + 1) = 0 := Nat.div_eq_of_lt (by
      have h := op114_my11_pow3_pos (j + 1)
      rw [Nat.pow_succ] at h
      omega)
    rw [h1, Nat.zero_mod]
    decide

/-- Digit transport above a shift: for `z < 3^L` the digits of `3^L·y + z` from `L` upward are those of `y`. -/
theorem op114_my21_digit_high (L y z j : Nat) (hz : z < 3^L) :
    gstDigitS (3^L * y + z) (L + j) = gstDigitS y j := by
  rw [gstDigitS, gstDigitS, show 3^(L + j) = 3^L * 3^j from Nat.pow_add 3 L j,
    ← Nat.div_div_eq_div_mul, Nat.add_comm (3^L * y) z,
    Nat.add_mul_div_left _ _ (op114_my11_pow3_pos L), Nat.div_eq_of_lt hz, Nat.zero_add]

/-- The quiet tower `X_d(r) = Σ_{k<r} 3^(k·d)`: a sum of widely separated powers of three. -/
def op114_my21_quiet_tower (d : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => 3^(r * d) + op114_my21_quiet_tower d r

theorem op114_my21_quiet_tower_pos (d k : Nat) (hk : 1 ≤ k) : 0 < op114_my21_quiet_tower d k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [op114_my21_quiet_tower]
    have := op114_my11_pow3_pos (k * d)
    omega

theorem op114_my21_quiet_tower_lt (d r : Nat) (hd : 0 < d) : op114_my21_quiet_tower d r < 3^(r * d) := by
  induction r with
  | zero => rw [op114_my21_quiet_tower, Nat.zero_mul] <;> exact op114_my11_pow3_pos 0
  | succ r ih =>
    have hd1 : 3 ≤ 3^d := by
      have h := Nat.pow_le_pow_of_le (show 1 < 3 from by decide) hd
      rw [Nat.pow_one] at h
      exact h
    have hge : 3 * 3^(r * d) ≤ 3^d * 3^(r * d) := Nat.mul_le_mul_right _ hd1
    have h1 : 3 ^ ((r + 1) * d) = 3^d * 3^(r * d) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (3 ^ (r * d)) (3 ^ d)]
    rw [op114_my21_quiet_tower, h1]
    calc 3^(r * d) + op114_my21_quiet_tower d r < 3^(r * d) + 3^(r * d) := Nat.add_lt_add_left ih _
      _ = 2 * 3^(r * d) := by omega
      _ ≤ 3 * 3^(r * d) := by omega
      _ ≤ 3^d * 3^(r * d) := hge

/-- The residue of the quiet tower: `X_d(r) ≡ r (mod M)` whenever `3^d ≡ 1 (mod M)`. -/
theorem op114_my21_quiet_tower_mod (d r M : Nat) (h : 3^d % M = 1 % M) (hM : 0 < M) :
    op114_my21_quiet_tower d r % M = r % M := by
  rcases Nat.eq_zero_or_pos (M - 1) with hM1 | hM1
  · have hM1' : M = 1 := by omega
    subst hM1'
    rw [Nat.mod_one, Nat.mod_one]
  · have h1 : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
    induction r with
    | zero => rw [op114_my21_quiet_tower]
    | succ r ih =>
      have hpow : 3^(r * d) % M = 1 % M := by
        rw [Nat.mul_comm r d, Nat.pow_mul, Nat.pow_mod, h, h1, Nat.one_pow] <;> exact h1
      have e : (r + 1) % M = (1 % M + r % M) % M := by
        rw [Nat.add_mod, Nat.add_comm (r % M) (1 % M)]
      rw [op114_my21_quiet_tower, Nat.add_mod, ih, hpow, h1, e, h1]

/-- The quiet tower is quiet: no ternary digit equals two. -/
theorem op114_my21_quiet_tower_quiet (d : Nat) (hd : 0 < d) :
    ∀ r j, gstDigitS (op114_my21_quiet_tower d r) j ≠ 2 := by
  intro r
  induction r with
  | zero => intro j; rw [op114_my21_quiet_tower, op114_my21_digit_zero]; decide
  | succ r ih =>
    have hlt := op114_my21_quiet_tower_lt d r hd
    have hX : op114_my21_quiet_tower d (r + 1) = 3^(r * d) * 1 + op114_my21_quiet_tower d r := by
      rw [op114_my21_quiet_tower, Nat.mul_one]
    intro j
    rw [hX]
    by_cases hj : j + 1 ≤ r * d
    · rw [op114_my21_digit_low _ _ _ j hj]; exact ih j
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (by omega : r * d ≤ j)
      rw [op114_my21_digit_high _ _ _ j' hlt]
      exact op114_my21_digit_one j'

/-- A number all of whose digits differ from two is quiet for the repository's `hasTernaryTwo`. -/
theorem op114_my21_quiet_digits_hasTwo_false (X : Nat) (h : ∀ q, gstDigitS X q ≠ 2) :
    hasTernaryTwo X = false := by
  induction X using Nat.strongRecOn with
  | ind X ih =>
    rw [hasTernaryTwo.eq_def X]
    by_cases hX : X = 0
    · rw [if_pos hX]
    · rw [if_neg hX]
      have h0 : gstDigitS X 0 ≠ 2 := h 0
      rw [gstDigitS, Nat.pow_zero, Nat.div_one] at h0
      rw [if_neg h0]
      refine ih (X / 3) (Nat.div_lt_self (by omega) (by decide)) ?_
      intro q
      have hq := h (q + 1)
      rw [gstDigitS, Nat.pow_succ'] at hq
      rw [gstDigitS, Nat.div_div_eq_div_mul]
      exact hq

/-- The quiet tower is quiet in the repository's `noTernaryTwo`. -/
theorem op114_my21_quiet_tower_no_two (d : Nat) (hd : 0 < d) (r : Nat) :
    noTernaryTwo (op114_my21_quiet_tower d r) = true :=
  op114_pa_no_two_of_digits _ (op114_my21_quiet_tower_quiet d hd r)

/-- **THE QUIET-CLASSES NO-GO** (NEW): every residue class modulo `M` (`0 < M`, `3 ∤ M`) contains a positive
quiet number. -/
theorem op114_my21_quiet_classes (M : Nat) (hM : 0 < M) (h3 : M % 3 ≠ 0) (r : Nat) :
    ∃ X, 0 < X ∧ (∀ j, gstDigitS X j ≠ 2) ∧ X % M = r % M := by
  obtain ⟨d, hd0, hd⟩ := op114_my21_three_pow_congruent_one M hM h3
  refine ⟨op114_my21_quiet_tower d (r + M), op114_my21_quiet_tower_pos d _ (by omega),
    op114_my21_quiet_tower_quiet d hd0 (r + M), ?_⟩
  rw [op114_my21_quiet_tower_mod d (r + M) M hd hM, Nat.add_mod_right]

/-- Shifting a quiet number by a power of three keeps it quiet. -/
theorem op114_my21_quiet_shift (X L : Nat) (hX : ∀ j, gstDigitS X j ≠ 2) :
    ∀ j, gstDigitS (3^L * X) j ≠ 2 := by
  intro j
  have hY : 3^L * X = 3^L * X + 0 := (Nat.add_zero _).symm
  rw [hY]
  by_cases hj : j + 1 ≤ L
  · rw [op114_my21_digit_low _ _ _ j hj, op114_my21_digit_zero]; decide
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (by omega : L ≤ j)
    rw [op114_my21_digit_high _ _ _ j' (op114_my11_pow3_pos _)]
    exact hX j'

/-- **THE QUIET-CLASSES NO-GO, INFINITE FORM** (NEW): every residue class modulo `M` (`3 ∤ M`) contains
infinitely many quiet numbers: no congruence can exclude a quiet state. -/
theorem op114_my21_quiet_classes_infinite (M : Nat) (hM : 0 < M) (h3 : M % 3 ≠ 0) (r N : Nat) :
    ∃ X, N < X ∧ (∀ j, gstDigitS X j ≠ 2) ∧ X % M = r % M := by
  rcases Nat.eq_zero_or_pos (M - 1) with hM1 | hM1
  · have hM1' : M = 1 := by omega
    subst hM1'
    refine ⟨3^(N + 1), gst_nat_lt_three_pow_succ N, fun j => ?_, by rw [Nat.mod_one, Nat.mod_one]⟩
    have h := op114_my21_quiet_shift 1 (N + 1) op114_my21_digit_one j
    rwa [Nat.mul_one] at h
  obtain ⟨X, hX0, hXq, hXm⟩ := op114_my21_quiet_classes M hM h3 r
  obtain ⟨d, hd0, hd⟩ := op114_my21_three_pow_congruent_one M hM h3
  have h1 : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
  have hL : 3^(d * (N + 1)) % M = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, hd, h1, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  refine ⟨3^(d * (N + 1)) * X, ?_, op114_my21_quiet_shift X (d * (N + 1)) hXq, ?_⟩
  · have hle : N + 1 ≤ d * (N + 1) := by
      have h := Nat.le_mul_of_pos_right (N + 1) hd0
      rw [Nat.mul_comm (N + 1) d] at h
      exact h
    have hA : 3^(N + 1) ≤ 3^(d * (N + 1)) := Nat.pow_le_pow_of_le (by decide : 1 < 3) hle
    have hB : 3^(d * (N + 1)) ≤ 3^(d * (N + 1)) * X := Nat.le_mul_of_pos_right _ hX0
    have hC := gst_nat_lt_three_pow_succ N
    omega
  · rw [Nat.mul_mod, hL, Nat.one_mul, Nat.mod_mod, hXm]

/-- The quotients of the tower are coprime to three: `M_t ≡ 2 (mod 3)`. -/
theorem op114_my21_tower_not_divisible (t : Nat) : op114_my11_M t % 3 ≠ 0 := by
  rw [op114_my21_tower_product, Nat.mul_mod, Nat.add_mod, op114_my11_Q_one_mod3, gst_pow4_mod3_oneS]
  omega

/-- **THE TOWER DOES NOT READ QUIETNESS** (NEW): every residue class of every quotient `M_t` contains infinitely
many quiet numbers.  In particular neither fingerprint class (`3H ≡ −1`, `3H ≡ Q_s(1) − 1 (mod M_t)`) can
exclude a quiet state by congruence alone. -/
theorem op114_my21_tower_quiet_classes (t r N : Nat) :
    ∃ X, N < X ∧ noTernaryTwo X = true ∧ X % op114_my11_M t = r % op114_my11_M t := by
  obtain ⟨X, hXN, hXq, hXm⟩ :=
    op114_my21_quiet_classes_infinite _ (op114_my11_M_pos t) (op114_my21_tower_not_divisible t) r N
  exact ⟨X, hXN, op114_pa_no_two_of_digits X hXq, hXm⟩

/-! ## B. The conserved mass of the event word (move 21, EQ2) -/

/-- The digit sum `Σ_{i<N} d_i(R)·3^i`: the low `N` ternary digits of `R` as a number. -/
def op114_my21_digit_sum (R : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => gstDigitS R N * 3^N + op114_my21_digit_sum R N

/-- Boss's event symbol (EQ:77): `J_p = d_p + 3·e_p`, `d_p` the input digit of `R`, `e_p` the output digit of `4R`. -/
def op114_my21_symbol (R p : Nat) : Nat := gstDigitS R p + 3 * gstDigitS (4 * R) p

/-- The mass of the event word: `Σ_{p<N} J_p·3^p`. -/
def op114_my21_mass (R : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => op114_my21_symbol R N * 3^N + op114_my21_mass R N

/-- The low `N` digits of `R` carry exactly `R mod 3^N` (core arithmetic on the repository digit). -/
theorem op114_my21_digit_sum_eq (R : Nat) (N : Nat) : op114_my21_digit_sum R N = R % 3^N := by
  induction N with
  | zero => rw [op114_my21_digit_sum, Nat.pow_zero, Nat.mod_one]
  | succ N ih =>
    rw [op114_my21_digit_sum, ih, show 3^(N+1) = 3^N * 3 from Nat.pow_succ 3 N, Nat.mod_mul, gstDigitS]
    ac_rfl

/-- RESTATEMENT of EQ:83 (EQ2 is the complete event-word encoder): the event-word mass through row `p` is
`(R mod 3^p) + 3·(4R mod 3^p)`, the exact `3^(p+1)·W_p`. -/
theorem op114_my21_mass_prefix (R : Nat) (p : Nat) :
    op114_my21_mass R p = R % 3^p + 3 * (4 * R % 3^p) := by
  induction p with
  | zero => rw [op114_my21_mass, Nat.pow_zero, Nat.mod_one, Nat.mod_one, Nat.mul_zero, Nat.add_zero]
  | succ p ih =>
    rw [op114_my21_mass, ih, show 3^(p+1) = 3^p * 3 from Nat.pow_succ 3 p, Nat.mod_mul,
      Nat.mod_mul, Nat.mul_add, op114_my21_symbol, gstDigitS, gstDigitS, Nat.add_mul]
    ac_rfl

/-- RESTATEMENT of DC:104-108 (EQ2 global factor 13): above the ceiling the event word is one conserved mass,
`Σ_p J_p·3^p = R + 3·(4R) = 13·R`. -/
theorem op114_my21_mass_total (R : Nat) (N : Nat) (hN : 4 * R < 3^N) : op114_my21_mass R N = 13 * R := by
  rw [op114_my21_mass_prefix, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hN]
  omega

/-- The ceiling form: `N = 4R + 1` always exceeds the word (ET `gst_nat_lt_three_pow_succ`). -/
theorem op114_my21_mass_ceiling (R : Nat) : op114_my21_mass R (4 * R + 1) = 13 * R := by
  refine op114_my21_mass_total R (4 * R + 1) ?_
  have h := gst_nat_lt_three_pow_succ (4 * R)
  omega

/-- The Ω state of one cell of the `×4` graph of `R`: carry and digit of row `p` in the parent coordinates. -/
def op114_my21_state (R p : Nat) : GSTOmegaState :=
  ⟨0, 0, 0, 0, 0, gstCarryS R p, gstDigitS R p, 0, 0⟩

theorem op114_my21_state_digit (R p : Nat) : (op114_my21_state R p).parentDigit = gstDigitS R p := rfl

theorem op114_my21_state_output (R p : Nat) :
    gstOmegaParentOutputDigit (op114_my21_state R p) = gstDigitS (4 * R) p := by
  exact (op114_pf_cell_horizontal R p).symm

/-- The NEITHER branch of the repository's classifier (the other three are ET L8044 and S2). -/
theorem op114_my21_event_neither_iff (w : GSTOmegaState) :
    gstOmegaEventOfState w = GSTOmegaEvent.neither ↔
      (w.parentDigit ≠ 2 ∧ gstOmegaParentOutputDigit w ≠ 2) := by
  rw [gst_omega_event_of_state_eq_if]
  constructor
  · intro h
    by_cases hd : w.parentDigit = 2
    · rw [if_pos hd] at h
      by_cases he : gstOmegaParentOutputDigit w = 2
      · rw [if_pos he] at h; exact GSTOmegaEvent.noConfusion h
      · rw [if_neg he] at h; exact GSTOmegaEvent.noConfusion h
    · rw [if_neg hd] at h
      by_cases he : gstOmegaParentOutputDigit w = 2
      · rw [if_pos he] at h; exact GSTOmegaEvent.noConfusion h
      · rw [if_neg he] at h; exact ⟨hd, he⟩
  · intro h
    rw [if_neg h.1, if_neg h.2]

/-- RESTATEMENT of EQ:85-94 through ET, S2 and PF: the Ω event of row `p` read off the event symbol.
SURVIVE `(2,2) ⟺ J = 8`. -/
theorem op114_my21_event_of_symbol_survive (R p : Nat) :
    gstOmegaEventOfState (op114_my21_state R p) = GSTOmegaEvent.survive ↔ op114_my21_symbol R p = 8 := by
  rw [gst_omega_event_survive_iff_raw, op114_my21_state_output, op114_my21_state_digit, op114_my21_symbol]
  have hd := gst_digitS_lt_three_allS R p
  have he := gst_digitS_lt_three_allS (4 * R) p
  exact ⟨fun ⟨hd2, he2⟩ => by rw [hd2, he2], fun h => ⟨by omega, by omega⟩⟩

/-- CREATE `(d ≠ 2, e = 2) ⟺ J ∈ {6, 7}`. -/
theorem op114_my21_event_of_symbol_create (R p : Nat) :
    gstOmegaEventOfState (op114_my21_state R p) = GSTOmegaEvent.create ↔
      (op114_my21_symbol R p = 6 ∨ op114_my21_symbol R p = 7) := by
  rw [gst_omega_event_create_iff_raw, op114_my21_state_output, op114_my21_state_digit, op114_my21_symbol]
  have hd := gst_digitS_lt_three_allS R p
  have he := gst_digitS_lt_three_allS (4 * R) p
  constructor
  · rintro ⟨hd2, he2⟩; omega
  · intro h
    have he2 : gstDigitS (4 * R) p = 2 := by rcases h with h | h <;> omega
    exact ⟨by omega, he2⟩

/-- DESTROY `(d = 2, e ≠ 2) ⟺ J ∈ {2, 5}`. -/
theorem op114_my21_event_of_symbol_destroy (R p : Nat) :
    gstOmegaEventOfState (op114_my21_state R p) = GSTOmegaEvent.destroy ↔
      (op114_my21_symbol R p = 2 ∨ op114_my21_symbol R p = 5) := by
  rw [gst_omega_event_destroy_iff_raw, op114_my21_state_output, op114_my21_state_digit, op114_my21_symbol]
  have hd := gst_digitS_lt_three_allS R p
  have he := gst_digitS_lt_three_allS (4 * R) p
  constructor
  · rintro ⟨hd2, he2⟩; omega
  · intro h
    have hd2 : gstDigitS R p = 2 := by rcases h with h | h <;> omega
    exact ⟨hd2, by omega⟩

/-- NEITHER `(d ≠ 2, e ≠ 2) ⟺ J ∈ {0, 1, 3, 4}`. -/
theorem op114_my21_event_of_symbol_neither (R p : Nat) :
    gstOmegaEventOfState (op114_my21_state R p) = GSTOmegaEvent.neither ↔
      (op114_my21_symbol R p = 0 ∨ op114_my21_symbol R p = 1 ∨ op114_my21_symbol R p = 3 ∨
        op114_my21_symbol R p = 4) := by
  rw [op114_my21_event_neither_iff, op114_my21_state_output, op114_my21_state_digit, op114_my21_symbol]
  have hd := gst_digitS_lt_three_allS R p
  have he := gst_digitS_lt_three_allS (4 * R) p
  constructor
  · rintro ⟨hd2, he2⟩; omega
  · intro h
    have hd2 : gstDigitS R p ≠ 2 := by
      intro hc; rw [hc] at h; omega
    have he2 : gstDigitS (4 * R) p ≠ 2 := by
      intro hc; rw [hc] at h; omega
    exact ⟨hd2, he2⟩

/-- The four quiet cells `(carry, digit) ∈ {(0,0), (1,0), (0,1), (1,1)}` and their symbols: a cell whose output
digit is not two has symbol `0`, `3` or `4`. -/
theorem op114_my21_cell_symbols (c d e : Nat) (hc : c ≤ 1) (hd : d ≤ 1)
    (he : e = (c + 4 * d) % 3) (he2 : e ≠ 2) :
    d + 3 * e = 0 ∨ d + 3 * e = 3 ∨ d + 3 * e = 4 := by
  have hc' : c = 0 ∨ c = 1 := by omega
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
  · omega
  · omega
  · omega
  · exfalso; apply he2; rw [he]

/-- The quiet cell with incoming carry one: its symbol is `3`. -/
theorem op114_my21_cell_symbol_carry_one (d e : Nat) (hd : d ≤ 1)
    (he : e = (1 + 4 * d) % 3) (he2 : e ≠ 2) : d + 3 * e = 3 := by
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hd' with rfl | rfl
  · omega
  · exfalso; apply he2; rw [he]

/-- **THE QUIET ROW-WORD** (NEW): if neither `R` nor `4R` has a digit two, every event symbol is `0`, `3` or `4`
(the word is NEITHER everywhere); in particular the symbol `1` never occurs. -/
theorem op114_my21_quiet_row_symbols (R : Nat) (hR : ∀ q, gstDigitS R q ≠ 2)
    (h4 : ∀ q, gstDigitS (4 * R) q ≠ 2) (p : Nat) :
    op114_my21_symbol R p = 0 ∨ op114_my21_symbol R p = 3 ∨ op114_my21_symbol R p = 4 := by
  have hb := op114_pf_quiet_band R p (fun q _ => hR q) p (Nat.le_refl p)
  have he := op114_pf_cell_horizontal R p
  rw [op114_pf_carry4_eq_gstCarryS R p, op114_pf_digit3_eq_gstDigitS R p] at hb he
  rw [op114_pf_digit3_eq_gstDigitS (4 * R) p] at he
  have he2 : gstDigitS (4 * R) p ≠ 2 := h4 p
  rw [op114_my21_symbol]
  exact op114_my21_cell_symbols (gstCarryS R p) (gstDigitS R p) (gstDigitS (4 * R) p) hb.1 hb.2 he he2

/-- **THE QUIET ROW-WORD TILES BY `0` AND `43`** (NEW): on a quiet row-word a symbol `4` (the digit one of `R`
at row `p`) is followed by the symbol `3` at row `p+1`. -/
theorem op114_my21_quiet_row_tile (R : Nat) (hR : ∀ q, gstDigitS R q ≠ 2)
    (h4 : ∀ q, gstDigitS (4 * R) q ≠ 2) (p : Nat) (h : op114_my21_symbol R p = 4) :
    op114_my21_symbol R (p + 1) = 3 := by
  have hb := op114_pf_quiet_band R p (fun q _ => hR q) p (Nat.le_refl p)
  have he := op114_pf_cell_horizontal R p
  rw [op114_pf_carry4_eq_gstCarryS R p, op114_pf_digit3_eq_gstDigitS R p] at hb he
  rw [op114_pf_digit3_eq_gstDigitS (4 * R) p] at he
  have hcp := op114_pf_quiet_next_eq_digit R p (hR p) hb.1
  rw [op114_pf_carry4_eq_gstCarryS R (p + 1), op114_pf_digit3_eq_gstDigitS R p] at hcp
  have hdlt : gstDigitS R p < 3 := gst_digitS_lt_three_allS R p
  have helt : gstDigitS (4 * R) p < 3 := gst_digitS_lt_three_allS (4 * R) p
  have he2 : gstDigitS (4 * R) p ≠ 2 := h4 p
  rw [op114_my21_symbol] at h
  generalize hcv : gstCarryS R p = c at hb he hcp
  generalize hdv : gstDigitS R p = d at hb he hdlt h hcp
  generalize hev : gstDigitS (4 * R) p = e at he helt he2 h
  have hd1 : d = 1 := by omega
  have hb' := op114_pf_quiet_band R (p + 1) (fun q _ => hR q) (p + 1) (Nat.le_refl (p + 1))
  have he' := op114_pf_cell_horizontal R (p + 1)
  rw [op114_pf_carry4_eq_gstCarryS R (p + 1), op114_pf_digit3_eq_gstDigitS R (p + 1)] at hb' he'
  rw [op114_pf_digit3_eq_gstDigitS (4 * R) (p + 1)] at he'
  have he2' : gstDigitS (4 * R) (p + 1) ≠ 2 := h4 (p + 1)
  rw [hcp, hd1] at he'
  rw [op114_my21_symbol]
  exact op114_my21_cell_symbol_carry_one (gstDigitS R (p + 1)) (gstDigitS (4 * R) (p + 1)) hb'.2 he' he2'

/-- TEST (exact): the quiet powers `4^1 = 11_3` and `4^4 = 100111_3` both contain `11`, so their `×4` outputs
have a digit two at row one: neither quiet power is the source of a quiet row-word. -/
theorem op114_my21_quiet_powers_not_row_words :
    gstDigitS (4 * 4^1) 1 = 2 ∧ gstDigitS (4 * 4^4) 1 = 2 := by
  rw [Nat.pow_one]
  decide

/-- TEST (exact): the power `R = 1` is a quiet row-word: symbols `4, 3`, mass `13 = 13·1`. -/
theorem op114_my21_row_word_one :
    op114_my21_mass 1 2 = 13 ∧ op114_my21_symbol 1 0 = 4 ∧ op114_my21_symbol 1 1 = 3 := by
  decide

/-! ## C. The forcing operator (move 25): exact status -/

/-- **THE FORCING OPERATOR**: Boss's handwritten operator, the part ET leaves unformalised, as a proposition and
NOT as an axiom.  On every canonical parent `Q_s(1+3n)` (`s ≥ 1`, `n ≥ 1`) the operator must force an active
event — a Happy Gate, i.e. a digit two whose carry is `0` or `3` (CREATE or SURVIVE). -/
def op114_my21_forcing : Prop :=
  ∀ s n : Nat, 1 ≤ s → 1 ≤ n → GSTNavigationWitness (gstNavigationConstant s (1 + 3 * n))

/-- The target of Operation 114 as a proposition (not proved here). -/
def op114_my21_target : Prop := ∀ K : Nat, 5 ≤ K → hasTernaryTwo (4 ^ K) = true

/-- RESTATEMENT (ET L8548 and L8586): the forcing operator is exactly the statement that no canonical Ω∞
orbit `(s,1,n)` (`s ≥ 1`, `n ≥ 1`) is completely bad — the termination of the residual Ω orbit, the
repository's named open statement (`GSTResidualOmegaTermination` at `k = 1`, without its residual hypotheses). -/
theorem op114_my21_forcing_iff_no_bad_trace :
    op114_my21_forcing ↔ ∀ s n : Nat, 1 ≤ s → 1 ≤ n → ¬ GSTOmegaInfiniteBadTrace s 1 n := by
  constructor
  · intro hF s n hs hn hbad
    exact gst_prefix_one_no_parent_navigation_of_omega_bad_atomic s n hs hn hbad (hF s n hs hn)
  · intro h s n hs hn
    refine Classical.byContradiction fun hno => ?_
    exact h s n hs hn (gst_prefix_one_omega_bad_of_no_parent_navigation_inline s n hs hno)

/-- The dead class (ET `four_pow_mod9_of_2`): `K ≡ 2 (mod 3)` always has a digit two. -/
theorem op114_my21_dead_class (K : Nat) (hK : K % 3 = 2) : hasTernaryTwo (4 ^ K) = true := by
  have h9 : 4 ^ K % 9 = 7 := four_pow_mod9_of_2 K hK
  have hm := Nat.mod_mul (x := 4 ^ K) (a := 3) (b := 3)
  have hlt : 4 ^ K / 3 % 3 < 3 := Nat.mod_lt _ (by decide)
  have hlt0 : 4 ^ K % 3 < 3 := Nat.mod_lt _ (by decide)
  refine hasTernaryTwo_of_digit (4 ^ K) 1 ?_
  show 4 ^ K / 3 ^ 1 % 3 = 2
  rw [Nat.pow_one]
  omega

/-- **THE FORCING OPERATOR FORBIDS EVERY CANTORIAN POWER WITH `3 ∣ K`** (NEW; PA forcing law 2 and forbidden
origin, strong induction on the origin): under the forcing operator no `4^(3^s·b)` with `s ≥ 1`, `b ≥ 1`, is
Cantorian. -/
theorem op114_my21_forcing_forbids_cantorian (hF : op114_my21_forcing) :
    ∀ b s : Nat, 1 ≤ b → 1 ≤ s → ¬ CantorianPower (3^s * b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro s hb hs hC
    have hmod : b % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 by omega) with hb3 | hb3 | hb3
    · have hb' : 1 ≤ b / 3 := by
        have h := Nat.div_add_mod b 3
        omega
      have hdiv : 3 * (b / 3) = b := by
        have h := Nat.div_add_mod b 3
        omega
      have heq : 3^s * b = 3^(s + 1) * (b / 3) := by
        rw [show 3^(s + 1) = 3 * 3^s from Nat.pow_succ']
        have e : 3 * 3^s * (b / 3) = 3^s * (3 * (b / 3)) := by ac_rfl
        have e2 : 3^s * (3 * (b / 3)) = 3^s * b := congrArg (fun x => 3^s * x) hdiv
        rw [e, e2]
      have hC' : CantorianPower (3^(s + 1) * (b / 3)) := by rw [← heq]; exact hC
      exact ih (b / 3) (Nat.div_lt_self hb (by decide)) (s + 1) hb' (by omega) hC'
    · obtain ⟨m, hm⟩ : ∃ m, b = 1 + 3 * m := ⟨(b - 1) / 3, by omega⟩
      rcases Nat.eq_zero_or_pos m with m0 | mpos
      · rw [m0, Nat.mul_zero, Nat.add_zero] at hm
        subst hm
        rcases Nat.eq_zero_or_pos (s - 1) with s0 | spos
        · have hs1 : s = 1 := by omega
          subst hs1
          exact hC 3 (by decide) (by decide)
        · exact absurd hC (op114_pa_cantorian_forbids_origin_one s (by omega))
      · have hbad : GSTOmegaInfiniteBadTrace s 1 m :=
          -- REPAIR (lane run 52953908261): under Mathlib the goal keeps `3 ^ 1`; reduce it before rewriting.
          op114_pa_cantorian_omega_bad s 1 m hs
            (by try rw [show 1 + 3 ^ 1 * m = 1 + 3 * m by rw [Nat.pow_one]]; rw [← hm]; exact hC)
        exact (op114_my21_forcing_iff_no_bad_trace.1 hF s m hs mpos) hbad
    · exact absurd hC (op114_pa_cantorian_forbids_origin_two s b hs hb hb3)

/-- **THE FORCING OPERATOR IMPLIES THE TARGET ON `3 ∣ K`** (NEW): under the forcing operator every `4^K` with
`3 ∣ K`, `K ≥ 3`, carries a digit two. -/
theorem op114_my21_forcing_implies_target_three (hF : op114_my21_forcing) (K : Nat) (h3 : 3 ∣ K) (hK : 3 ≤ K) :
    hasTernaryTwo (4 ^ K) = true := by
  have hnot : ¬ CantorianPower K := by
    intro hC
    obtain ⟨b, hb⟩ := h3
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, Nat.mul_zero] at hb; omega
    · have heq : 3^1 * b = K := by rw [Nat.pow_one]; exact hb.symm
      exact op114_my21_forcing_forbids_cantorian hF b 1 h0 (by decide) (by rw [heq]; exact hC)
  obtain ⟨p, hp, hd⟩ := op114_pa_exists_digit_two_of_not_cantorian K hnot
  rw [op114_pf_digit3_eq_gstDigitS] at hd
  exact hasTernaryTwo_of_digit (4 ^ K) p hd

/-- **THE EXACT SPLIT OF THE TARGET** (NEW): the target is the dead class, the `3 ∣ K` class and the one-origin
class `K = 1 + 3n`, `n ≥ 2`.  The forcing operator discharges the middle class; the one-origin class is exactly
the statement about the zero-level states `H_0(n) = 4·Q_1(n)` (MY11's `op114_my11_quiet_iff`). -/
theorem op114_my21_target_split :
    op114_my21_target ↔
      (∀ K : Nat, 3 ∣ K → 3 ≤ K → hasTernaryTwo (4 ^ K) = true) ∧
        (∀ n : Nat, 2 ≤ n → hasTernaryTwo (op114_my11_H 0 n) = true) := by
  constructor
  · intro hT
    refine ⟨fun K _ hK => ?_, ?_⟩
    rcases Nat.eq_zero_or_pos (K - 3) with h | h
    · have hK3 : K = 3 := by omega
      subst hK3
      exact hasTernaryTwo_of_digit (4 ^ 3) 3 (by decide)
    · exact hT K (by omega)
    intro n hn
    have h := hT (1 + 3 * n) (by omega)
    rcases Bool.eq_false_or_eq_true (hasTernaryTwo (op114_my11_H 0 n)) with ht | hf
    · exact ht
    · exact absurd ((op114_my11_quiet_iff n).2 hf) (fun e => by rw [h] at e; exact Bool.noConfusion e)
  · rintro ⟨h3, h1⟩ K hK
    have hmod : K % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show K % 3 = 0 ∨ K % 3 = 1 ∨ K % 3 = 2 by omega) with hk | hk | hk
    · exact h3 K ⟨K / 3, by omega⟩ (by omega)
    · obtain ⟨n, hn⟩ : ∃ n, K = 1 + 3 * n := ⟨(K - 1) / 3, by omega⟩
      have hn2 : 2 ≤ n := by rw [hn] at hK; omega
      have h := h1 n hn2
      rw [hn]
      rcases Bool.eq_false_or_eq_true (hasTernaryTwo (4 ^ (1 + 3 * n))) with ht | hf
      · exact ht
      · rw [(op114_my11_quiet_iff n).1 hf] at h; exact Bool.noConfusion h
    · exact op114_my21_dead_class K hk

/-- **THE TARGET FROM THE FORCING OPERATOR AND THE ONE-ORIGIN CLASS** (NEW). -/
theorem op114_my21_target_of_forcing (hF : op114_my21_forcing)
    (h1 : ∀ n : Nat, 2 ≤ n → hasTernaryTwo (op114_my11_H 0 n) = true) : op114_my21_target :=
  op114_my21_target_split.2 ⟨op114_my21_forcing_implies_target_three hF, h1⟩

/-- **THE FORCING OPERATOR FAILS AT `n = 0`** (NEW): the unit parent at level one is `Q_1(1) = 7 = 21_3`: a digit
two with carry one, never a gate.  The bound `n ≥ 1` in the definition is therefore necessary. -/
theorem op114_my21_forcing_fails_at_zero : ¬ GSTNavigationWitness (gstNavigationConstant 1 1) := by
  have hq : gstNavigationConstant 1 1 = 7 := by decide
  rintro ⟨j, hd, hc⟩
  rw [hq] at hd hc
  cases j with
  | zero => rw [gstDigit, Nat.pow_zero, Nat.div_one] at hd; exact absurd hd (by decide)
  | succ j =>
    rcases Nat.eq_zero_or_pos j with j0 | jpos
    · rw [j0] at hc
      exact absurd hc (by decide)
    · rw [gstDigit] at hd
      have hbig : 7 < 3^(j + 1) := by
        have h := Nat.pow_le_pow_of_le (show 1 < 3 from by decide) (show 2 ≤ j + 1 by omega)
        have h9 : 3^2 = 9 := by decide
        omega
      rw [Nat.div_eq_of_lt hbig] at hd
      exact absurd hd (by decide)

/-- The two quiet exceptions at level zero: `H_0(0) = 0` and `H_0(1) = 28 = 1001_3`. -/
theorem op114_my21_one_origin_exceptions :
    op114_my11_H 0 0 = 0 ∧ hasTernaryTwo (op114_my11_H 0 1) = false := by
  constructor
  · rw [op114_my11_H_zero]; decide
  · rw [op114_my11_H_zero]
    have h28 : gstNavigationConstant 1 1 = 7 := by decide
    rw [h28, show 4 * 7 = 28 from by decide]
    refine op114_my21_quiet_digits_hasTwo_false 28 ?_
    intro q
    by_cases hq : 4 ≤ q
    · rw [gstDigitS, Nat.div_eq_of_lt (by
        have h := Nat.pow_le_pow_of_le (show 1 < 3 from by decide) hq
        have h81 : 3^4 = 81 := by decide
        omega)]
      decide
    · rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

/-- The one-origin exceptions are the quiet powers `4^1` and `4^4`: the bound `n ≥ 2` in the split is necessary. -/
theorem op114_my21_quiet_power_four : hasTernaryTwo (4 ^ 4) = false := by
  have h := (op114_my11_quiet_iff 1).2 op114_my21_one_origin_exceptions.2
  have hexp : 4 ^ (1 + 3 * 1) = 4 ^ 4 := by decide
  rw [hexp] at h
  exact h

#print axioms op114_my21_tower_step
#print axioms op114_my21_three_H_minus_one
#print axioms op114_my21_power_unit_aux
#print axioms op114_my21_power_unit
#print axioms op114_my21_power_period
#print axioms op114_my21_tower_product
#print axioms op114_my21_tower_gt_one
#print axioms op114_my21_three_pow_ge
#print axioms op114_my21_power_parity
#print axioms op114_my21_power_not_one
#print axioms op114_my21_parity_iff
#print axioms op114_my21_pigeonhole
#print axioms op114_my21_three_pow_congruent_one
#print axioms op114_my21_digit_low
#print axioms op114_my21_digit_zero
#print axioms op114_my21_digit_one
#print axioms op114_my21_digit_high
#print axioms op114_my21_quiet_tower_pos
#print axioms op114_my21_quiet_tower_lt
#print axioms op114_my21_quiet_tower_mod
#print axioms op114_my21_quiet_tower_quiet
#print axioms op114_my21_quiet_digits_hasTwo_false
#print axioms op114_my21_quiet_tower_no_two
#print axioms op114_my21_quiet_classes
#print axioms op114_my21_quiet_shift
#print axioms op114_my21_quiet_classes_infinite
#print axioms op114_my21_tower_not_divisible
#print axioms op114_my21_tower_quiet_classes
#print axioms op114_my21_digit_sum_eq
#print axioms op114_my21_mass_prefix
#print axioms op114_my21_mass_total
#print axioms op114_my21_mass_ceiling
#print axioms op114_my21_state_digit
#print axioms op114_my21_state_output
#print axioms op114_my21_event_neither_iff
#print axioms op114_my21_event_of_symbol_survive
#print axioms op114_my21_event_of_symbol_create
#print axioms op114_my21_event_of_symbol_destroy
#print axioms op114_my21_event_of_symbol_neither
#print axioms op114_my21_cell_symbols
#print axioms op114_my21_cell_symbol_carry_one
#print axioms op114_my21_quiet_row_symbols
#print axioms op114_my21_quiet_row_tile
#print axioms op114_my21_quiet_powers_not_row_words
#print axioms op114_my21_row_word_one
#print axioms op114_my21_forcing_iff_no_bad_trace
#print axioms op114_my21_dead_class
#print axioms op114_my21_forcing_forbids_cantorian
#print axioms op114_my21_forcing_implies_target_three
#print axioms op114_my21_target_split
#print axioms op114_my21_target_of_forcing
#print axioms op114_my21_forcing_fails_at_zero
#print axioms op114_my21_one_origin_exceptions
#print axioms op114_my21_quiet_power_four
