-- Operation 114, seat C1 (wave 20 round 3, session 3): THE ISOLATION LAWS OF QUIET POWERS.
-- Isolation sets S_j := {Y : Y quiet ∧ 4^j·Y quiet}.  Repository mathematics only (GST framework): the monolith's
-- digit coordinate `digit3` (GSTCanonicalSevenAxisBridge, L22) and core arithmetic; every other ingredient is proved
-- here from the definitions (the general cell law of the xK pass, the finite-state pipeline automaton theorem).
-- RESULTS.  S_2 = {0} (`op114_c1_isol_two`) and S_6 = {0} (`op114_c1_isol_six`), unconditionally, by a
-- kernel-checked finite-state argument (5 and 181 states).  S_5 ≠ {0}: `4961182 ∈ S_5`
-- (`op114_c1_isol_five_counterexample`) - the conjectured isolation law for j = 5 is FALSE.  The factor-11 law for
-- the x4 pass (`op114_c1_factor_eleven`), the mod-9 low digits of 4^K (`op114_c1_low_digits`; note 4^3 = 64 = 2101_3
-- has NO factor 11, so the task's premise "4^N ≡ 4 (mod 9)" is false), the gap law (`op114_c1_gap_law`) and its
-- corollaries on pairs of quiet exponents (`op114_c1_quiet_pairs`, `op114_c1_no_quiet_2_to_9`).
-- CONTENTS: §0 quiet, the general cell law; §1 the finite-state automaton theorem; §2 the x4 pass (factor 11);
-- §3 S_2 = {0}; §4 S_6 = {0}; §5 a nonzero element of S_5; §6 the gap law; §7 corollaries.
-- Tactics: exact, intro, rw, refine, obtain/rcases, induction, dsimp only, omega, decide.  No sorry / admit / axiom /
-- native_decide / set_option.  Harness: operation-114/wave-20/C1 (byte-exact definition of `digit3`; core Lean 4.33).
import ErdosTernary2

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 0. Quietness and the general carry law of the xK pass -/

/-- `op114_c1_quiet x`: no ternary digit of `x` equals 2 (the repository's `a1Quiet`). -/
def op114_c1_quiet (x : Nat) : Prop := ∀ q, digit3 x q ≠ 2

/-- The general carry of the xK pass: `op114_c1_carryK K R p = K * (R % 3^p) / 3^p` (the repository's `carry4` at `K = 4`). -/
def op114_c1_carryK (K R p : Nat) : Nat := K * (R % 3 ^ p) / 3 ^ p

-- LABEL: NEW (core arithmetic)
theorem op114_c1_pow3_pos (p : Nat) : 0 < 3 ^ p := Nat.pow_pos (by decide)

-- LABEL: NEW (core arithmetic; the bridge file's `vertex_digit_lt_three`)
theorem op114_c1_digit_lt (R p : Nat) : digit3 R p < 3 := Nat.mod_lt _ (by decide)

-- LABEL: NEW (core arithmetic; the bridge file's `carry4_forward_exact` splitting, general K)
theorem op114_c1_mod_mul (R p : Nat) : R % (3 ^ p * 3) = R % 3 ^ p + 3 ^ p * digit3 R p := by
  rw [Nat.mod_mul]
  rfl

-- LABEL: NEW (core arithmetic; PF's `op114_pf_carry4_zero` for general K)
theorem op114_c1_carryK_zero (K R : Nat) : op114_c1_carryK K R 0 = 0 := by
  unfold op114_c1_carryK
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]

-- LABEL: NEW (generalisation of the bridge file's `carry4_forward_exact` / `digit3_mul_four_exact` to any constant K)
/-- **THE GENERAL CELL LAW OF THE xK PASS.**  For every constant `K` and every `R`:
`digit3 (K * R) p = (K * digit3 R p + op114_c1_carryK K R p) % 3` and the carry recurs by
`op114_c1_carryK K R (p+1) = (K * digit3 R p + op114_c1_carryK K R p) / 3`. -/
theorem op114_c1_cell (K R p : Nat) :
    digit3 (K * R) p = (K * digit3 R p + op114_c1_carryK K R p) % 3 ∧
      op114_c1_carryK K R (p + 1) = (K * digit3 R p + op114_c1_carryK K R p) / 3 := by
  have hp : 0 < 3 ^ p := op114_c1_pow3_pos p
  have hX : K * (R % (3 ^ p * 3)) / 3 ^ p = op114_c1_carryK K R p + K * digit3 R p := by
    rw [op114_c1_mod_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K (3 ^ p), Nat.mul_assoc,
      Nat.add_mul_div_left _ _ hp]
    rfl
  refine ⟨?_, ?_⟩
  · show (K * R / 3 ^ p) % 3 = _
    have hR : R % (3 ^ p * 3) + (3 ^ p * 3) * (R / (3 ^ p * 3)) = R := Nat.mod_add_div R _
    have hs : K * R = K * (R % (3 ^ p * 3)) + 3 ^ p * (3 * (K * (R / (3 ^ p * 3)))) := by
      calc K * R = K * (R % (3 ^ p * 3) + (3 ^ p * 3) * (R / (3 ^ p * 3))) := by rw [hR]
        _ = K * (R % (3 ^ p * 3)) + 3 ^ p * (3 * (K * (R / (3 ^ p * 3)))) := by
            simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    rw [hs, Nat.add_mul_div_left _ _ hp, hX, Nat.add_mul_mod_self_left]
    omega
  · show K * (R % (3 ^ p * 3)) / (3 ^ p * 3) = _
    rw [← Nat.div_div_eq_div_mul, hX]
    omega

/-! ## 1. Digits beyond the length; the finite-state automaton theorem -/

-- LABEL: NEW (core arithmetic; A1's `a1_digits_zero_of_lt` for a shifted index)
theorem op114_c1_digit_zero_of_lt (R n i : Nat) (h : R < 3 ^ n) : digit3 R (n + i) = 0 := by
  unfold digit3
  have hle : 3 ^ n ≤ 3 ^ (n + i) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right n i)
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h hle)]

-- LABEL: NEW (core arithmetic)
theorem op114_c1_lt_pow3_succ (R : Nat) : R < 3 ^ (R + 1) := by
  induction R with
  | zero => exact Nat.lt_succ_of_lt (by decide)
  | succ R ih =>
    have h : 3 ^ (R + 1) ≥ 3 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show 1 ≤ R + 1 by omega)
      omega
    have hpow : 3 ^ (R + 2) = 3 * 3 ^ (R + 1) := by
      rw [show R + 2 = (R + 1) + 1 from by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega

-- LABEL: NEW (core arithmetic)
theorem op114_c1_digit_div (R q : Nat) : digit3 (R / 3) q = digit3 R (q + 1) := by
  unfold digit3
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

-- LABEL: NEW (core arithmetic)
theorem op114_c1_all_digits_zero (R : Nat) (h : ∀ q, digit3 R q = 0) : R = 0 := by
  have hgen : ∀ n R, R < 3 ^ n → (∀ q, digit3 R q = 0) → R = 0 := by
    intro n
    induction n with
    | zero => intro R hR _; omega
    | succ n ih =>
      intro R hR hd
      have h0 : R % 3 = 0 := by
        have := hd 0
        unfold digit3 at this
        rw [Nat.pow_zero, Nat.div_one] at this
        exact this
      have hdiv : R / 3 < 3 ^ n :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).2 (by rw [← Nat.pow_succ]; exact hR)
      have hd3 : ∀ q, digit3 (R / 3) q = 0 := by
        intro q
        rw [op114_c1_digit_div]
        exact hd (q + 1)
      have : R / 3 = 0 := ih (R / 3) hdiv hd3
      omega
  exact hgen (R + 1) R (op114_c1_lt_pow3_succ R) h

/-- The state after `i` zero letters starting from `s`. -/
def op114_c1_zrun {S : Type} (step : S → Nat → S) : Nat → S → S
  | 0, s => s
  | i + 1, s => op114_c1_zrun step i (step s 0)

/-- `true` iff the zero tail from `s` outputs a digit 2 within `T` rows. -/
def op114_c1_tailBad {S : Type} (step : S → Nat → S) (out : S → Nat → Nat) : Nat → S → Bool
  | 0, _ => false
  | T + 1, s => decide (out s 0 = 2) || op114_c1_tailBad step out T (step s 0)

-- LABEL: NEW - THE FINITE-STATE AUTOMATON THEOREM
/-- **THE FINITE-STATE AUTOMATON THEOREM.**  Let `step`/`out` be a letter automaton on a state type `S` with a
zero state `z`, let `A` be a finite set of states containing `z` that is closed under quiet transitions
(`out s l ≠ 2`), such that from every state of `A` other than `z` every quiet transition enters a state whose zero
tail outputs a 2 within `T` rows, while the zero tail of `z` is quiet, and `step z l = z` only for `l = 0`.  If the
digit sequence of a quiet `R` drives the automaton (`st 0 = z`, `st (p+1) = step (st p) (digit3 R p)`) and
`out (st p) (digit3 R p)` is digit `p` of `M * R` for a quiet `M * R`, then `R = 0`. -/
theorem op114_c1_auto_zero {S : Type} [DecidableEq S] (step : S → Nat → S) (out : S → Nat → Nat) (z : S)
    (A : List S) (T M R : Nat)
    (h0 : z ∈ A)
    (h1 : ∀ s ∈ A, ∀ l, l < 2 → out s l ≠ 2 → step s l ∈ A)
    (h2 : ∀ s ∈ A, s ≠ z → ∀ l, l < 2 → out s l ≠ 2 → op114_c1_tailBad step out T (step s l) = true)
    (h3 : op114_c1_tailBad step out T z = false)
    (h4 : ∀ l, l < 2 → step z l = z → l = 0)
    (st : Nat → S) (hs0 : st 0 = z) (hs : ∀ p, st (p + 1) = step (st p) (digit3 R p))
    (hout : ∀ p, digit3 (M * R) p = out (st p) (digit3 R p))
    (hq : op114_c1_quiet R) (hM : op114_c1_quiet (M * R)) : R = 0 := by
  have hdig : ∀ q, digit3 R q < 2 := by
    intro q
    have := hq q
    have hlt := op114_c1_digit_lt R q
    omega
  have hbeyond : ∀ q, R + 1 ≤ q → digit3 R q = 0 := by
    intro q hq'
    have hidx : R + 1 + (q - (R + 1)) = q := by omega
    rw [← hidx]
    exact op114_c1_digit_zero_of_lt R (R + 1) (q - (R + 1)) (op114_c1_lt_pow3_succ R)
  have hmem : ∀ p, st p ∈ A := by
    intro p
    induction p with
    | zero => rw [hs0]; exact h0
    | succ p ih =>
      have ho : out (st p) (digit3 R p) ≠ 2 := by rw [← hout p]; exact hM p
      have := h1 (st p) ih (digit3 R p) (hdig p) ho
      rw [hs p]
      exact this
  have htail : ∀ T p, R + 1 ≤ p → op114_c1_tailBad step out T (st p) = false := by
    intro T
    induction T with
    | zero => intro p _; rfl
    | succ T ih =>
      intro p hp
      have ho : out (st p) 0 ≠ 2 := by
        have hh := hout p
        rw [hbeyond p hp] at hh
        rw [← hh]; exact hM p
      have e1 : decide (out (st p) 0 = 2) = false := by
        rw [decide_eq_false_iff_not]; exact ho
      have hstep : step (st p) (digit3 R p) = st (p + 1) := (hs p).symm
      rw [hbeyond p hp] at hstep
      rw [op114_c1_tailBad, e1, Bool.false_or, hstep]
      exact ih (p + 1) (by omega)
  have hzero : ∀ p, R + 1 ≤ p → st p = z := by
    intro p hp
    refine Classical.byContradiction (fun hne => ?_)
    have ho : out (st p) 0 ≠ 2 := by
      have hh := hout p
      rw [hbeyond p hp] at hh
      rw [← hh]; exact hM p
    have hbad := h2 (st p) (hmem p) hne 0 (by decide) ho
    have hstep : step (st p) (digit3 R p) = st (p + 1) := (hs p).symm
    rw [hbeyond p hp] at hstep
    rw [hstep, htail T (p + 1) (by omega)] at hbad
    exact Bool.noConfusion hbad
  have hdesc : ∀ k p, p + k = R + 1 → st p = z ∧ ∀ q, p ≤ q → digit3 R q = 0 := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hp' : p = R + 1 := by omega
      refine ⟨?_, fun q hq => hbeyond q (by omega)⟩
      rw [hp']
      exact hzero (R + 1) (Nat.le_refl _)
    | succ k ih =>
      intro p hp
      obtain ⟨h0', hd⟩ := ih (p + 1) (by omega)
      have hstp : st p = z := by
        refine Classical.byContradiction (fun hne => ?_)
        have ho : out (st p) (digit3 R p) ≠ 2 := by rw [← hout p]; exact hM p
        have hbad := h2 (st p) (hmem p) hne (digit3 R p) (hdig p) ho
        have hstep : step (st p) (digit3 R p) = st (p + 1) := (hs p).symm
        rw [hstep, h0', h3] at hbad
        exact Bool.noConfusion hbad
      have hstep : step (st p) (digit3 R p) = st (p + 1) := (hs p).symm
      rw [hstp, h0'] at hstep
      have hdp : digit3 R p = 0 := h4 (digit3 R p) (hdig p) hstep
      refine ⟨hstp, fun q hq => ?_⟩
      rcases Nat.lt_or_ge q (p + 1) with hlt | hge
      · have : q = p := by omega
        rw [this]; exact hdp
      · exact hd q (by omega)
  obtain ⟨_, hdall⟩ := hdesc (R + 1) 0 (by omega)
  exact op114_c1_all_digits_zero R (fun q => hdall q (by omega))

/-! ## 2. The x4 pass: the factor-11 law -/

/-- The pipeline state of an xK pass: the small carry `c` into the next row and the pending contributions of the
digits already read to the next rows. -/
structure op114_c1_St1 where
  c : Nat
  q1 : Nat
  deriving DecidableEq

/-- Row sum of the x4 pass (`4 = 11_3`): carry + letter + pending `Q_1`. -/
def op114_c1_sig4 (s : op114_c1_St1) (l : Nat) : Nat := s.c + l + s.q1
def op114_c1_out4 (s : op114_c1_St1) (l : Nat) : Nat := op114_c1_sig4 s l % 3
def op114_c1_step4 (s : op114_c1_St1) (l : Nat) : op114_c1_St1 :=
  ⟨op114_c1_sig4 s l / 3, l⟩

/-- The run of the x4 pipeline on the digits of `R`. -/
def op114_c1_st4 (R : Nat) : Nat → op114_c1_St1
  | 0 => ⟨0, 0⟩
  | p + 1 => op114_c1_step4 (op114_c1_st4 R p) (digit3 R p)

-- LABEL: NEW (definitional; the run of the x4 pipeline)
theorem op114_c1_st4_eq (R : Nat) : ∀ p, op114_c1_st4 R (p + 1) = op114_c1_step4 (op114_c1_st4 R p) (digit3 R p) :=
  fun _ => rfl

-- LABEL: NEW (the pipeline invariant of the x4 pass; from the general cell law)
theorem op114_c1_inv4 (R : Nat) : ∀ p, op114_c1_carryK 4 R p = (op114_c1_st4 R p).c + (op114_c1_st4 R p).q1 := by
  intro p
  induction p with
  | zero => rw [op114_c1_carryK_zero]; rfl
  | succ p ih =>
    have hlt := op114_c1_digit_lt R p
    have hc := (op114_c1_cell 4 R p).2
    rw [ih] at hc
    rw [hc, op114_c1_st4_eq]
    dsimp only [op114_c1_step4, op114_c1_sig4]
    omega

-- LABEL: NEW (from the invariant; the small carry of the x4 pass vanishes on quiet input)
theorem op114_c1_st4_quiet (R : Nat) (hR : op114_c1_quiet R) :
    ∀ p, (op114_c1_st4 R (p + 1)).c = 0 ∧ (op114_c1_st4 R (p + 1)).q1 = digit3 R p := by
  intro p
  induction p with
  | zero =>
    have hlt := op114_c1_digit_lt R 0
    have hq := hR 0
    have e : op114_c1_st4 R (0 + 1) = op114_c1_step4 ⟨0, 0⟩ (digit3 R 0) := rfl
    rw [e]
    dsimp only [op114_c1_step4, op114_c1_sig4]
    omega
  | succ p ih =>
    have hlt1 := op114_c1_digit_lt R (p + 1)
    have hq1 := hR (p + 1)
    have hlt0 := op114_c1_digit_lt R p
    have hq0 := hR p
    have e : op114_c1_st4 R (p + 1 + 1) = op114_c1_step4 (op114_c1_st4 R (p + 1)) (digit3 R (p + 1)) :=
      op114_c1_st4_eq R (p + 1)
    rw [e]
    dsimp only [op114_c1_step4, op114_c1_sig4]
    obtain ⟨ihc, ihq⟩ := ih
    omega

-- LABEL: NEW (RESTATEMENT of the session's f03/f04 digit law "for quiet Y, 4Y is quiet iff the word of Y has no
-- factor 11", in the direction used here: a factor 11 makes `4 * Y` loud) - THE FACTOR-11 LAW
/-- **THE FACTOR-11 LAW.**  For a quiet `Y`, digit `p + 1` of `4 * Y` is `(digit3 Y (p+1) + digit3 Y p) % 3`; hence
a factor `11` of the word of `Y` makes `4 * Y` loud. -/
theorem op114_c1_factor_eleven (Y p : Nat) (hY : op114_c1_quiet Y) (h0 : digit3 Y p = 1) (h1 : digit3 Y (p + 1) = 1) :
    digit3 (4 * Y) (p + 1) = 2 := by
  have hc := (op114_c1_cell 4 Y (p + 1)).1
  rw [op114_c1_inv4] at hc
  obtain ⟨hc0, hq0⟩ := op114_c1_st4_quiet Y hY p
  show digit3 (4 * Y) (p + 1) = 2
  rw [hc, hc0, hq0]
  omega

/-! ## 3. The x16 pass: S_2 = {0} -/

structure op114_c1_St2 where
  c : Nat
  q1 : Nat
  q2 : Nat
  deriving DecidableEq

/-- Row sum of the x16 pass (`16 = 121_3`): carry + letter + pending `Q_1`; new pending `Q'_1 = 2 * letter + Q_2`,
`Q'_2 = letter`. -/
def op114_c1_sig2 (s : op114_c1_St2) (l : Nat) : Nat := s.c + l + s.q1
def op114_c1_out2 (s : op114_c1_St2) (l : Nat) : Nat := op114_c1_sig2 s l % 3
def op114_c1_step2 (s : op114_c1_St2) (l : Nat) : op114_c1_St2 :=
  ⟨op114_c1_sig2 s l / 3, 2 * l + s.q2, l⟩

def op114_c1_st2 (R : Nat) : Nat → op114_c1_St2
  | 0 => ⟨0, 0, 0⟩
  | p + 1 => op114_c1_step2 (op114_c1_st2 R p) (digit3 R p)

-- LABEL: NEW (definitional; the run of the x16 pipeline)
theorem op114_c1_st2_eq (R : Nat) : ∀ p, op114_c1_st2 R (p + 1) = op114_c1_step2 (op114_c1_st2 R p) (digit3 R p) :=
  fun _ => rfl

-- LABEL: NEW (the pipeline invariant of the x16 pass; from the general cell law)
theorem op114_c1_inv2 (R : Nat) (hR : op114_c1_quiet R) :
    ∀ p, op114_c1_carryK 16 R p = (op114_c1_st2 R p).c + (op114_c1_st2 R p).q1 + 3 * (op114_c1_st2 R p).q2 ∧
      (op114_c1_st2 R p).q2 ≤ 1 := by
  intro p
  induction p with
  | zero =>
    rw [op114_c1_carryK_zero]
    exact ⟨rfl, Nat.zero_le _⟩
  | succ p ih =>
    obtain ⟨ih, ihq⟩ := ih
    have hlt := op114_c1_digit_lt R p
    have hq := hR p
    have hc := (op114_c1_cell 16 R p).2
    rw [ih] at hc
    rw [hc, op114_c1_st2_eq]
    dsimp only [op114_c1_step2, op114_c1_sig2]
    omega

-- LABEL: NEW (from the invariant and the general cell law)
theorem op114_c1_out2_eq (R : Nat) (hR : op114_c1_quiet R) (p : Nat) :
    digit3 (16 * R) p = op114_c1_out2 (op114_c1_st2 R p) (digit3 R p) := by
  have hlt := op114_c1_digit_lt R p
  have hq := hR p
  have hc := (op114_c1_cell 16 R p).1
  rw [(op114_c1_inv2 R hR p).1] at hc
  show digit3 (16 * R) p = _
  rw [hc]
  dsimp only [op114_c1_out2, op114_c1_sig2]
  omega

def op114_c1_A2 : List op114_c1_St2 :=
  [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 2, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 1⟩]

-- LABEL: NEW (finite computation, kernel-checked by `decide`)
theorem op114_c1_facts2 :
    (⟨0, 0, 0⟩ : op114_c1_St2) ∈ op114_c1_A2 ∧
    (∀ s ∈ op114_c1_A2, ∀ l, l < 2 → op114_c1_out2 s l ≠ 2 → op114_c1_step2 s l ∈ op114_c1_A2) ∧
    (∀ s ∈ op114_c1_A2, s ≠ ⟨0, 0, 0⟩ → ∀ l, l < 2 → op114_c1_out2 s l ≠ 2 →
      op114_c1_tailBad op114_c1_step2 op114_c1_out2 2 (op114_c1_step2 s l) = true) ∧
    op114_c1_tailBad op114_c1_step2 op114_c1_out2 2 ⟨0, 0, 0⟩ = false ∧
    (∀ l, l < 2 → op114_c1_step2 ⟨0, 0, 0⟩ l = ⟨0, 0, 0⟩ → l = 0) := by
  decide

-- LABEL: NEW - THE ISOLATION LAW OF THE x16 PASS
/-- **S_2 = {0}.**  If `Y` is quiet and `16 * Y` is quiet then `Y = 0`. -/
theorem op114_c1_isol_two (Y : Nat) (hY : op114_c1_quiet Y) (h4 : op114_c1_quiet (16 * Y)) : Y = 0 := by
  obtain ⟨h0, h1, h2, h3, h4'⟩ := op114_c1_facts2
  exact op114_c1_auto_zero op114_c1_step2 op114_c1_out2 ⟨0, 0, 0⟩ op114_c1_A2 2 16 Y h0 h1 h2 h3 h4'
    (op114_c1_st2 Y) rfl (op114_c1_st2_eq Y) (op114_c1_out2_eq Y hY) hY h4

/-! ## 4. The x4096 pass: S_6 = {0} -/

structure op114_c1_St7 where
  c : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat
  deriving DecidableEq

/-- Row sum of the x4096 pass (`4096 = 12121131_3`, digits `a_0..a_7 = 1 0 2 1 2 1 2 1` from the bottom): carry +
letter + pending `Q_1`; new pending `Q'_i = a_i * letter + Q_(i+1)` for `i < 7`, `Q'_7 = letter`. -/
def op114_c1_sig6 (s : op114_c1_St7) (l : Nat) : Nat := s.c + l + s.q1
def op114_c1_out6 (s : op114_c1_St7) (l : Nat) : Nat := op114_c1_sig6 s l % 3
def op114_c1_step6 (s : op114_c1_St7) (l : Nat) : op114_c1_St7 :=
  ⟨op114_c1_sig6 s l / 3, s.q2, 2 * l + s.q3, l + s.q4, 2 * l + s.q5, l + s.q6, 2 * l + s.q7, l⟩

def op114_c1_st6 (R : Nat) : Nat → op114_c1_St7
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  | p + 1 => op114_c1_step6 (op114_c1_st6 R p) (digit3 R p)

-- LABEL: NEW (definitional; the run of the x4096 pipeline)
theorem op114_c1_st6_eq (R : Nat) : ∀ p, op114_c1_st6 R (p + 1) = op114_c1_step6 (op114_c1_st6 R p) (digit3 R p) :=
  fun _ => rfl

-- LABEL: NEW (the pipeline invariant of the x4096 pass; from the general cell law)
theorem op114_c1_inv6 (R : Nat) (hR : op114_c1_quiet R) :
    ∀ p, op114_c1_carryK 4096 R p = (op114_c1_st6 R p).c + (op114_c1_st6 R p).q1 + 3 * (op114_c1_st6 R p).q2 +
        9 * (op114_c1_st6 R p).q3 + 27 * (op114_c1_st6 R p).q4 + 81 * (op114_c1_st6 R p).q5 +
        243 * (op114_c1_st6 R p).q6 + 729 * (op114_c1_st6 R p).q7 ∧
      (op114_c1_st6 R p).c ≤ 5 ∧ (op114_c1_st6 R p).q1 ≤ 9 ∧ (op114_c1_st6 R p).q2 ≤ 9 ∧
      (op114_c1_st6 R p).q3 ≤ 7 ∧ (op114_c1_st6 R p).q4 ≤ 6 ∧ (op114_c1_st6 R p).q5 ≤ 4 ∧
      (op114_c1_st6 R p).q6 ≤ 3 ∧ (op114_c1_st6 R p).q7 ≤ 1 := by
  intro p
  induction p with
  | zero =>
    have h0 : op114_c1_st6 R 0 = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
    rw [h0, op114_c1_carryK_zero]
    exact ⟨rfl, by decide⟩
  | succ p ih =>
    obtain ⟨ih, ihc, ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩ := ih
    have hlt := op114_c1_digit_lt R p
    have hq := hR p
    have hc := (op114_c1_cell 4096 R p).2
    rw [ih] at hc
    rw [hc, op114_c1_st6_eq]
    dsimp only [op114_c1_step6, op114_c1_sig6]
    omega

-- LABEL: NEW (from the invariant and the general cell law)
theorem op114_c1_out6_eq (R : Nat) (hR : op114_c1_quiet R) (p : Nat) :
    digit3 (4096 * R) p = op114_c1_out6 (op114_c1_st6 R p) (digit3 R p) := by
  have hlt := op114_c1_digit_lt R p
  have hq := hR p
  have hc := (op114_c1_cell 4096 R p).1
  rw [(op114_c1_inv6 R hR p).1] at hc
  show digit3 (4096 * R) p = _
  rw [hc]
  dsimp only [op114_c1_out6, op114_c1_sig6]
  omega

-- The reachable states of the x4096 pipeline (181 states, in four chunks; generated by
-- operation-114/wave-20/C1/gen_auto.py).
def op114_c1_A61 : List op114_c1_St7 :=
  [⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0, 0, 0, 0⟩, ⟨1, 2, 1, 0, 0, 0, 0, 0⟩, ⟨1, 3, 1, 0, 0, 0, 0, 0⟩, ⟨2, 3, 1, 0, 0, 0, 0, 0⟩, ⟨1, 1, 2, 1, 0, 0, 0, 0⟩, ⟨2, 2, 2, 1, 0, 0, 0, 0⟩, ⟨1, 3, 3, 1, 0, 0, 0, 0⟩, ⟨2, 3, 3, 1, 0, 0, 0, 0⟩, ⟨2, 4, 3, 1, 0, 0, 0, 0⟩, ⟨3, 4, 3, 1, 0, 0, 0, 0⟩, ⟨1, 2, 1, 2, 1, 0, 0, 0⟩, ⟨1, 3, 1, 2, 1, 0, 0, 0⟩, ⟨2, 3, 1, 2, 1, 0, 0, 0⟩, ⟨1, 4, 2, 2, 1, 0, 0, 0⟩, ⟨2, 4, 2, 2, 1, 0, 0, 0⟩, ⟨2, 5, 2, 2, 1, 0, 0, 0⟩, ⟨1, 3, 3, 3, 1, 0, 0, 0⟩, ⟨2, 3, 3, 3, 1, 0, 0, 0⟩, ⟨2, 4, 3, 3, 1, 0, 0, 0⟩, ⟨3, 4, 3, 3, 1, 0, 0, 0⟩, ⟨2, 5, 4, 3, 1, 0, 0, 0⟩, ⟨3, 6, 4, 3, 1, 0, 0, 0⟩, ⟨1, 1, 2, 1, 2, 1, 0, 0⟩, ⟨2, 2, 2, 1, 2, 1, 0, 0⟩, ⟨1, 3, 3, 1, 2, 1, 0, 0⟩, ⟨2, 3, 3, 1, 2, 1, 0, 0⟩, ⟨2, 4, 3, 1, 2, 1, 0, 0⟩, ⟨3, 4, 3, 1, 2, 1, 0, 0⟩, ⟨2, 2, 4, 2, 2, 1, 0, 0⟩, ⟨2, 3, 4, 2, 2, 1, 0, 0⟩, ⟨3, 3, 4, 2, 2, 1, 0, 0⟩, ⟨2, 4, 5, 2, 2, 1, 0, 0⟩, ⟨3, 4, 5, 2, 2, 1, 0, 0⟩, ⟨3, 5, 5, 2, 2, 1, 0, 0⟩, ⟨1, 3, 3, 3, 3, 1, 0, 0⟩, ⟨2, 3, 3, 3, 3, 1, 0, 0⟩, ⟨2, 4, 3, 3, 3, 1, 0, 0⟩, ⟨3, 4, 3, 3, 3, 1, 0, 0⟩, ⟨2, 5, 4, 3, 3, 1, 0, 0⟩, ⟨3, 6, 4, 3, 3, 1, 0, 0⟩, ⟨2, 4, 5, 4, 3, 1, 0, 0⟩, ⟨3, 4, 5, 4, 3, 1, 0, 0⟩, ⟨3, 5, 5, 4, 3, 1, 0, 0⟩, ⟨3, 6, 6, 4, 3, 1, 0, 0⟩, ⟨4, 7, 6, 4, 3, 1, 0, 0⟩]

def op114_c1_A62 : List op114_c1_St7 :=
  [⟨0, 2, 1, 2, 1, 2, 1, 0⟩, ⟨1, 2, 1, 2, 1, 2, 1, 0⟩, ⟨1, 3, 1, 2, 1, 2, 1, 0⟩, ⟨1, 4, 2, 2, 1, 2, 1, 0⟩, ⟨2, 5, 2, 2, 1, 2, 1, 0⟩, ⟨1, 3, 3, 3, 1, 2, 1, 0⟩, ⟨2, 4, 3, 3, 1, 2, 1, 0⟩, ⟨2, 5, 4, 3, 1, 2, 1, 0⟩, ⟨2, 6, 4, 3, 1, 2, 1, 0⟩, ⟨3, 6, 4, 3, 1, 2, 1, 0⟩, ⟨1, 4, 2, 4, 2, 2, 1, 0⟩, ⟨2, 5, 2, 4, 2, 2, 1, 0⟩, ⟨1, 6, 3, 4, 2, 2, 1, 0⟩, ⟨2, 6, 3, 4, 2, 2, 1, 0⟩, ⟨2, 7, 3, 4, 2, 2, 1, 0⟩, ⟨3, 7, 3, 4, 2, 2, 1, 0⟩, ⟨2, 5, 4, 5, 2, 2, 1, 0⟩, ⟨2, 6, 4, 5, 2, 2, 1, 0⟩, ⟨3, 6, 4, 5, 2, 2, 1, 0⟩, ⟨2, 7, 5, 5, 2, 2, 1, 0⟩, ⟨3, 7, 5, 5, 2, 2, 1, 0⟩, ⟨3, 8, 5, 5, 2, 2, 1, 0⟩, ⟨1, 3, 3, 3, 3, 3, 1, 0⟩, ⟨2, 4, 3, 3, 3, 3, 1, 0⟩, ⟨1, 5, 4, 3, 3, 3, 1, 0⟩, ⟨2, 5, 4, 3, 3, 3, 1, 0⟩, ⟨2, 6, 4, 3, 3, 3, 1, 0⟩, ⟨3, 6, 4, 3, 3, 3, 1, 0⟩, ⟨2, 4, 5, 4, 3, 3, 1, 0⟩, ⟨3, 5, 5, 4, 3, 3, 1, 0⟩, ⟨2, 6, 6, 4, 3, 3, 1, 0⟩, ⟨3, 6, 6, 4, 3, 3, 1, 0⟩, ⟨3, 7, 6, 4, 3, 3, 1, 0⟩, ⟨4, 7, 6, 4, 3, 3, 1, 0⟩, ⟨1, 5, 4, 5, 4, 3, 1, 0⟩, ⟨2, 5, 4, 5, 4, 3, 1, 0⟩, ⟨2, 6, 4, 5, 4, 3, 1, 0⟩, ⟨3, 6, 4, 5, 4, 3, 1, 0⟩, ⟨2, 7, 5, 5, 4, 3, 1, 0⟩, ⟨3, 8, 5, 5, 4, 3, 1, 0⟩, ⟨2, 6, 6, 6, 4, 3, 1, 0⟩, ⟨3, 6, 6, 6, 4, 3, 1, 0⟩, ⟨3, 7, 6, 6, 4, 3, 1, 0⟩, ⟨4, 7, 6, 6, 4, 3, 1, 0⟩, ⟨3, 8, 7, 6, 4, 3, 1, 0⟩, ⟨4, 9, 7, 6, 4, 3, 1, 0⟩]

def op114_c1_A63 : List op114_c1_St7 :=
  [⟨0, 0, 2, 1, 2, 1, 2, 1⟩, ⟨1, 0, 2, 1, 2, 1, 2, 1⟩, ⟨1, 1, 2, 1, 2, 1, 2, 1⟩, ⟨2, 1, 2, 1, 2, 1, 2, 1⟩, ⟨1, 2, 3, 1, 2, 1, 2, 1⟩, ⟨2, 3, 3, 1, 2, 1, 2, 1⟩, ⟨1, 1, 4, 2, 2, 1, 2, 1⟩, ⟨2, 1, 4, 2, 2, 1, 2, 1⟩, ⟨2, 2, 4, 2, 2, 1, 2, 1⟩, ⟨2, 3, 5, 2, 2, 1, 2, 1⟩, ⟨3, 4, 5, 2, 2, 1, 2, 1⟩, ⟨1, 2, 3, 3, 3, 1, 2, 1⟩, ⟨2, 3, 3, 3, 3, 1, 2, 1⟩, ⟨2, 4, 4, 3, 3, 1, 2, 1⟩, ⟨2, 5, 4, 3, 3, 1, 2, 1⟩, ⟨3, 5, 4, 3, 3, 1, 2, 1⟩, ⟨2, 3, 5, 4, 3, 1, 2, 1⟩, ⟨3, 4, 5, 4, 3, 1, 2, 1⟩, ⟨2, 5, 6, 4, 3, 1, 2, 1⟩, ⟨3, 5, 6, 4, 3, 1, 2, 1⟩, ⟨3, 6, 6, 4, 3, 1, 2, 1⟩, ⟨4, 6, 6, 4, 3, 1, 2, 1⟩, ⟨1, 1, 4, 2, 4, 2, 2, 1⟩, ⟨2, 2, 4, 2, 4, 2, 2, 1⟩, ⟨2, 3, 5, 2, 4, 2, 2, 1⟩, ⟨3, 4, 5, 2, 4, 2, 2, 1⟩, ⟨2, 2, 6, 3, 4, 2, 2, 1⟩, ⟨3, 3, 6, 3, 4, 2, 2, 1⟩, ⟨3, 4, 7, 3, 4, 2, 2, 1⟩, ⟨3, 5, 7, 3, 4, 2, 2, 1⟩, ⟨4, 5, 7, 3, 4, 2, 2, 1⟩, ⟨2, 3, 5, 4, 5, 2, 2, 1⟩, ⟨2, 4, 5, 4, 5, 2, 2, 1⟩, ⟨3, 4, 5, 4, 5, 2, 2, 1⟩, ⟨2, 5, 6, 4, 5, 2, 2, 1⟩, ⟨3, 5, 6, 4, 5, 2, 2, 1⟩, ⟨3, 6, 6, 4, 5, 2, 2, 1⟩, ⟨4, 6, 6, 4, 5, 2, 2, 1⟩, ⟨2, 4, 7, 5, 5, 2, 2, 1⟩, ⟨3, 4, 7, 5, 5, 2, 2, 1⟩, ⟨3, 5, 7, 5, 5, 2, 2, 1⟩, ⟨4, 5, 7, 5, 5, 2, 2, 1⟩, ⟨3, 6, 8, 5, 5, 2, 2, 1⟩, ⟨4, 6, 8, 5, 5, 2, 2, 1⟩, ⟨4, 7, 8, 5, 5, 2, 2, 1⟩, ⟨0, 2, 3, 3, 3, 3, 3, 1⟩]

def op114_c1_A64 : List op114_c1_St7 :=
  [⟨1, 2, 3, 3, 3, 3, 3, 1⟩, ⟨1, 3, 3, 3, 3, 3, 3, 1⟩, ⟨2, 3, 3, 3, 3, 3, 3, 1⟩, ⟨1, 4, 4, 3, 3, 3, 3, 1⟩, ⟨2, 5, 4, 3, 3, 3, 3, 1⟩, ⟨1, 3, 5, 4, 3, 3, 3, 1⟩, ⟨2, 3, 5, 4, 3, 3, 3, 1⟩, ⟨2, 4, 5, 4, 3, 3, 3, 1⟩, ⟨3, 4, 5, 4, 3, 3, 3, 1⟩, ⟨2, 5, 6, 4, 3, 3, 3, 1⟩, ⟨3, 6, 6, 4, 3, 3, 3, 1⟩, ⟨1, 4, 4, 5, 4, 3, 3, 1⟩, ⟨2, 5, 4, 5, 4, 3, 3, 1⟩, ⟨2, 6, 5, 5, 4, 3, 3, 1⟩, ⟨3, 7, 5, 5, 4, 3, 3, 1⟩, ⟨2, 5, 6, 6, 4, 3, 3, 1⟩, ⟨3, 6, 6, 6, 4, 3, 3, 1⟩, ⟨2, 7, 7, 6, 4, 3, 3, 1⟩, ⟨3, 7, 7, 6, 4, 3, 3, 1⟩, ⟨3, 8, 7, 6, 4, 3, 3, 1⟩, ⟨4, 8, 7, 6, 4, 3, 3, 1⟩, ⟨1, 3, 5, 4, 5, 4, 3, 1⟩, ⟨2, 3, 5, 4, 5, 4, 3, 1⟩, ⟨2, 4, 5, 4, 5, 4, 3, 1⟩, ⟨2, 5, 6, 4, 5, 4, 3, 1⟩, ⟨3, 6, 6, 4, 5, 4, 3, 1⟩, ⟨2, 4, 7, 5, 5, 4, 3, 1⟩, ⟨3, 5, 7, 5, 5, 4, 3, 1⟩, ⟨3, 6, 8, 5, 5, 4, 3, 1⟩, ⟨3, 7, 8, 5, 5, 4, 3, 1⟩, ⟨4, 7, 8, 5, 5, 4, 3, 1⟩, ⟨2, 5, 6, 6, 6, 4, 3, 1⟩, ⟨3, 6, 6, 6, 6, 4, 3, 1⟩, ⟨2, 7, 7, 6, 6, 4, 3, 1⟩, ⟨3, 7, 7, 6, 6, 4, 3, 1⟩, ⟨3, 8, 7, 6, 6, 4, 3, 1⟩, ⟨4, 8, 7, 6, 6, 4, 3, 1⟩, ⟨3, 6, 8, 7, 6, 4, 3, 1⟩, ⟨3, 7, 8, 7, 6, 4, 3, 1⟩, ⟨4, 7, 8, 7, 6, 4, 3, 1⟩, ⟨3, 8, 9, 7, 6, 4, 3, 1⟩, ⟨4, 8, 9, 7, 6, 4, 3, 1⟩, ⟨4, 9, 9, 7, 6, 4, 3, 1⟩]

def op114_c1_A6 : List op114_c1_St7 :=
  op114_c1_A61 ++ op114_c1_A62 ++ op114_c1_A63 ++ op114_c1_A64

-- LABEL: NEW (finite computation, kernel-checked by `decide`; the 181 states are split into four chunks so that the
-- kernel's default recursion depth suffices - no `set_option`)
theorem op114_c1_facts6_mem : (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : op114_c1_St7) ∈ op114_c1_A6 := by
  unfold op114_c1_A6 op114_c1_A61
  decide

-- LABEL: NEW (finite computation, kernel-checked by `decide`)
theorem op114_c1_facts6_tail :
    op114_c1_tailBad op114_c1_step6 op114_c1_out6 7 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ = false ∧
    (∀ l, l < 2 → op114_c1_step6 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ l = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ → l = 0) := by
  decide

-- LABEL: NEW (finite computation, kernel-checked by `decide`; chunk 1 of 4)
theorem op114_c1_facts6_closure1 :
    (∀ s ∈ op114_c1_A61, ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 → op114_c1_step6 s l ∈ op114_c1_A6) ∧
    (∀ s ∈ op114_c1_A61, s ≠ ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ → ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 →
      op114_c1_tailBad op114_c1_step6 op114_c1_out6 7 (op114_c1_step6 s l) = true) := by
  decide

-- LABEL: NEW (finite computation, kernel-checked by `decide`; chunk 2 of 4)
theorem op114_c1_facts6_closure2 :
    (∀ s ∈ op114_c1_A62, ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 → op114_c1_step6 s l ∈ op114_c1_A6) ∧
    (∀ s ∈ op114_c1_A62, s ≠ ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ → ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 →
      op114_c1_tailBad op114_c1_step6 op114_c1_out6 7 (op114_c1_step6 s l) = true) := by
  decide

-- LABEL: NEW (finite computation, kernel-checked by `decide`; chunk 3 of 4)
theorem op114_c1_facts6_closure3 :
    (∀ s ∈ op114_c1_A63, ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 → op114_c1_step6 s l ∈ op114_c1_A6) ∧
    (∀ s ∈ op114_c1_A63, s ≠ ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ → ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 →
      op114_c1_tailBad op114_c1_step6 op114_c1_out6 7 (op114_c1_step6 s l) = true) := by
  decide

-- LABEL: NEW (finite computation, kernel-checked by `decide`; chunk 4 of 4)
theorem op114_c1_facts6_closure4 :
    (∀ s ∈ op114_c1_A64, ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 → op114_c1_step6 s l ∈ op114_c1_A6) ∧
    (∀ s ∈ op114_c1_A64, s ≠ ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ → ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 →
      op114_c1_tailBad op114_c1_step6 op114_c1_out6 7 (op114_c1_step6 s l) = true) := by
  decide

-- LABEL: NEW (assembly of the four chunks)
theorem op114_c1_facts6 :
    (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : op114_c1_St7) ∈ op114_c1_A6 ∧
    (∀ s ∈ op114_c1_A6, ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 → op114_c1_step6 s l ∈ op114_c1_A6) ∧
    (∀ s ∈ op114_c1_A6, s ≠ ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ → ∀ l, l < 2 → op114_c1_out6 s l ≠ 2 →
      op114_c1_tailBad op114_c1_step6 op114_c1_out6 7 (op114_c1_step6 s l) = true) ∧
    op114_c1_tailBad op114_c1_step6 op114_c1_out6 7 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ = false ∧
    (∀ l, l < 2 → op114_c1_step6 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ l = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ → l = 0) := by
  refine ⟨op114_c1_facts6_mem, ?_, ?_, op114_c1_facts6_tail.1, op114_c1_facts6_tail.2⟩
  · intro s hs l hl ho
    rw [op114_c1_A6, List.mem_append, List.mem_append, List.mem_append] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact op114_c1_facts6_closure1.1 s hs l hl ho
    · exact op114_c1_facts6_closure2.1 s hs l hl ho
    · exact op114_c1_facts6_closure3.1 s hs l hl ho
    · exact op114_c1_facts6_closure4.1 s hs l hl ho
  · intro s hs hne l hl ho
    rw [op114_c1_A6, List.mem_append, List.mem_append, List.mem_append] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact op114_c1_facts6_closure1.2 s hs hne l hl ho
    · exact op114_c1_facts6_closure2.2 s hs hne l hl ho
    · exact op114_c1_facts6_closure3.2 s hs hne l hl ho
    · exact op114_c1_facts6_closure4.2 s hs hne l hl ho

-- LABEL: NEW - THE ISOLATION LAW OF THE x4096 PASS
/-- **S_6 = {0}.**  If `Y` is quiet and `4096 * Y` is quiet then `Y = 0`. -/
theorem op114_c1_isol_six (Y : Nat) (hY : op114_c1_quiet Y) (h4 : op114_c1_quiet (4096 * Y)) : Y = 0 := by
  obtain ⟨h0, h1, h2, h3, h4'⟩ := op114_c1_facts6
  exact op114_c1_auto_zero op114_c1_step6 op114_c1_out6 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ op114_c1_A6 7 4096 Y h0 h1 h2 h3 h4'
    (op114_c1_st6 Y) rfl (op114_c1_st6_eq Y) (op114_c1_out6_eq Y hY) hY h4

/-! ## 5. A nonzero element of S_5: the isolation law FAILS for the x1024 pass -/

-- LABEL: NEW (finite computation, kernel-checked by `decide`)
theorem op114_c1_quiet_4961182 : op114_c1_quiet 4961182 := by
  have hb : ∀ q, q < 15 → digit3 4961182 q ≠ 2 := by decide
  intro q
  rcases Nat.lt_or_ge q 15 with h | h
  · exact hb q h
  · have hz : digit3 4961182 (15 + (q - 15)) = 0 := op114_c1_digit_zero_of_lt 4961182 15 (q - 15) (by decide)
    have hq : digit3 4961182 q = 0 := by rw [show q = 15 + (q - 15) from by omega]; exact hz
    rw [hq]
    decide

-- LABEL: NEW (finite computation, kernel-checked by `decide`)
theorem op114_c1_quiet_1024_4961182 : op114_c1_quiet (1024 * 4961182) := by
  have hb : ∀ q, q < 21 → digit3 (1024 * 4961182) q ≠ 2 := by decide
  intro q
  rcases Nat.lt_or_ge q 21 with h | h
  · exact hb q h
  · have hz : digit3 (1024 * 4961182) (21 + (q - 21)) = 0 :=
      op114_c1_digit_zero_of_lt (1024 * 4961182) 21 (q - 21) (by decide)
    have hq : digit3 (1024 * 4961182) q = 0 := by rw [show q = 21 + (q - 21) from by omega]; exact hz
    rw [hq]
    decide

-- LABEL: NEW - COUNTEREXAMPLE TO THE ISOLATION LAW OF THE x1024 PASS
/-- **S_5 ≠ {0}.**  `Y = 4961182 = 1001110000100111_3` is quiet and `4^5 * Y = 1024 * Y` is quiet, while `Y ≠ 0`.
It is the only nonzero element of `S_5` below `3^15` (computation, operation-114/wave-20/C1/verify5.py). -/
theorem op114_c1_isol_five_counterexample :
    op114_c1_quiet 4961182 ∧ op114_c1_quiet (4 ^ 5 * 4961182) ∧ 4961182 ≠ 0 := by
  refine ⟨op114_c1_quiet_4961182, ?_, by decide⟩
  show op114_c1_quiet (1024 * 4961182)
  exact op114_c1_quiet_1024_4961182

/-! ## 6. The gap law -/

/-- The isolation predicate: `Y` and `4^j * Y` are both quiet (`Y ∈ S_j`). -/
def op114_c1_isol (j Y : Nat) : Prop := op114_c1_quiet Y ∧ op114_c1_quiet (4 ^ j * Y)

-- LABEL: NEW (core arithmetic)
theorem op114_c1_pow4_pos (k : Nat) : 0 < 4 ^ k := Nat.pow_pos (by decide)

-- LABEL: NEW (core arithmetic)
theorem op114_c1_pow_add (N j : Nat) : 4 ^ (N + j) = 4 ^ j * 4 ^ N := by rw [Nat.pow_add, Nat.mul_comm]

-- LABEL: NEW (core arithmetic on the repository's `digit3`)
theorem op114_c1_digit_of_mod9 (x r : Nat) (h : x % 9 = r) (hr : r < 9) : digit3 x 0 = r % 3 ∧ digit3 x 1 = r / 3 := by
  have hmad : x % 9 + 9 * (x / 9) = x := Nat.mod_add_div x 9
  have hdvd : 3 ∣ 9 := by decide
  have hx : x = r + 3 * (3 * (x / 9)) := by
    calc x = x % 9 + 9 * (x / 9) := hmad.symm
      _ = r + 9 * (x / 9) := by rw [h]
      _ = r + 3 * (3 * (x / 9)) := by omega
  refine ⟨?_, ?_⟩
  · unfold digit3
    rw [Nat.pow_zero, Nat.div_one, ← Nat.mod_mod_of_dvd x hdvd, h]
  · unfold digit3
    rw [Nat.pow_one, hx, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_mul_mod_self_left]
    have : r / 3 < 3 := by omega
    rw [Nat.mod_eq_of_lt this]

-- LABEL: NEW (core arithmetic)
theorem op114_c1_pow64_mod9 (m : Nat) : 64 ^ m % 9 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

-- LABEL: NEW (core arithmetic; the period-3 cycle of `4` modulo 9: 4^3 = 64 ≡ 1)
theorem op114_c1_pow4_mod9 (K : Nat) :
    (K % 3 = 1 → 4 ^ K % 9 = 4) ∧ (K % 3 = 2 → 4 ^ K % 9 = 7) ∧ (K % 3 = 0 → 4 ^ K % 9 = 1) := by
  have h3 : 4 ^ 3 = 64 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    obtain ⟨m, hm⟩ : ∃ m, K = 3 * m + 1 := ⟨(K - 1) / 3, by omega⟩
    rw [hm, Nat.add_comm, Nat.pow_add, Nat.pow_mul, h3, Nat.mul_mod, op114_c1_pow64_mod9]
  · intro h2
    obtain ⟨m, hm⟩ : ∃ m, K = 3 * m + 2 := ⟨(K - 2) / 3, by omega⟩
    rw [hm, Nat.add_comm, Nat.pow_add, Nat.pow_mul, h3, Nat.mul_mod, op114_c1_pow64_mod9]
  · intro h0
    obtain ⟨m, hm⟩ : ∃ m, K = 3 * m := ⟨K / 3, by omega⟩
    rw [hm, Nat.pow_mul, h3, op114_c1_pow64_mod9]

-- LABEL: NEW (the low digits of `4^K` according to `K` mod 3: the brief's "K = 3m+2 is dead" and the bottom
-- factor 11 for K = 3m+1; note 4^3 = 64 = 2101_3 has NO factor 11 - the task's premise "4^N ≡ 4 (mod 9)" is false)
theorem op114_c1_low_digits (K : Nat) :
    (K % 3 = 1 → digit3 (4 ^ K) 0 = 1 ∧ digit3 (4 ^ K) 1 = 1) ∧
    (K % 3 = 2 → digit3 (4 ^ K) 1 = 2) := by
  obtain ⟨m1, m2, _⟩ := op114_c1_pow4_mod9 K
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · exact op114_c1_digit_of_mod9 (4 ^ K) 4 (m1 h1) (by decide)
  · exact (op114_c1_digit_of_mod9 (4 ^ K) 7 (m2 h2) (by decide)).2

-- LABEL: NEW (factor-11 law + the mod-9 low digits)
/-- A power `4^K` with `K ≡ 1 (mod 3)` starts with the factor `11`, so `4 * 4^K` is loud. -/
theorem op114_c1_loud_of_four_pow (K : Nat) (h1 : K % 3 = 1) (hK : op114_c1_quiet (4 ^ K)) :
    ¬ op114_c1_quiet (4 * 4 ^ K) := by
  obtain ⟨d0, d1⟩ := (op114_c1_low_digits K).1 h1
  intro h
  exact h 1 (op114_c1_factor_eleven (4 ^ K) 0 hK d0 d1)

-- LABEL: NEW (RESTATEMENT of the brief's "K = 3m+2 is dead": 4^(3m+2) = 7 = 21_3 mod 9)
/-- A power `4^K` with `K ≡ 2 (mod 3)` is loud (the brief's dead class). -/
theorem op114_c1_loud_of_mod_two (K : Nat) (h2 : K % 3 = 2) : ¬ op114_c1_quiet (4 ^ K) := by
  intro h
  exact h 1 ((op114_c1_low_digits K).2 h2)

/-! ## 7. Corollaries -/
-- LABEL: NEW (core arithmetic; quietness of an explicit number is a finite check)
theorem op114_c1_quiet_of_lt (x n : Nat) (h : x < 3 ^ n) (hd : ∀ q, q < n → digit3 x q ≠ 2) : op114_c1_quiet x := by
  intro q
  rcases Nat.lt_or_ge q n with hq | hq
  · exact hd q hq
  · have hz : digit3 x (n + (q - n)) = 0 := op114_c1_digit_zero_of_lt x n (q - n) h
    have hq' : digit3 x q = 0 := by rw [show q = n + (q - n) from by omega]; exact hz
    rw [hq']
    decide

-- LABEL: NEW (the isolation law of the x16 pass)
theorem op114_c1_not_isol_two_pow (N : Nat) : ¬ op114_c1_isol 2 (4 ^ N) := by
  intro h
  have hz := op114_c1_isol_two _ h.1 h.2
  have hp := op114_c1_pow4_pos N
  rw [hz] at hp
  exact absurd hp (by decide)

-- LABEL: NEW (the isolation law of the x4096 pass)
theorem op114_c1_not_isol_six_pow (N : Nat) : ¬ op114_c1_isol 6 (4 ^ N) := by
  intro h
  have hz := op114_c1_isol_six _ h.1 h.2
  have hp := op114_c1_pow4_pos N
  rw [hz] at hp
  exact absurd hp (by decide)

-- LABEL: NEW - THE GAP LAW
/-- **THE GAP LAW.**  Let `N ≥ 2` with `4 ^ N` quiet.  Then `4 ^ (N+2)` and `4 ^ (N+6)` are loud; `4 ^ (N+1)` is loud
when `N ≡ 1 (mod 3)`; `4 ^ (N-2)` is loud when `N ≥ 3`, `4 ^ (N-6)` is loud when `N ≥ 7`, and `4 ^ (N-1)` is loud when
`N ≢ 1 (mod 3)`.  (NOT covered: distance 1 for `N ≡ 0 (mod 3)`, and distances 3, 4, 5 - `S_5 ≠ {0}`, and for
`j = 3, 4` no power of 4 above `4` is known to be in `S_j` but nothing is proved.  The task's premise
"`4^N ≡ 4 (mod 9)` for `N ≥ 1`" is false: `4^3 = 64 = 2101_3`.) -/
theorem op114_c1_gap_law (N : Nat) (hN : 2 ≤ N) (hq : op114_c1_quiet (4 ^ N)) :
    ¬ op114_c1_quiet (4 ^ (N + 2)) ∧ ¬ op114_c1_quiet (4 ^ (N + 6)) ∧
    (N % 3 = 1 → ¬ op114_c1_quiet (4 ^ (N + 1))) ∧
    (3 ≤ N → ¬ op114_c1_quiet (4 ^ (N - 2))) ∧ (7 ≤ N → ¬ op114_c1_quiet (4 ^ (N - 6))) ∧
    (N % 3 ≠ 1 → ¬ op114_c1_quiet (4 ^ (N - 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact op114_c1_not_isol_two_pow N ⟨hq, by rw [← op114_c1_pow_add N 2]; exact h⟩
  · intro h
    exact op114_c1_not_isol_six_pow N ⟨hq, by rw [← op114_c1_pow_add N 6]; exact h⟩
  · intro h1 h
    -- REPAIR (lane run 53180317935): under Mathlib `4 ^ 1` is not reduced to `4` after the rewrite.
    have e : 4 ^ (N + 1) = 4 * 4 ^ N := by rw [op114_c1_pow_add] <;> rw [Nat.pow_one]
    rw [e] at h
    exact op114_c1_loud_of_four_pow N h1 hq h
  · intro h3 h
    have e2 : N - 2 + 2 = N := by omega
    have e : 4 ^ N = 4 ^ 2 * 4 ^ (N - 2) := by rw [← op114_c1_pow_add (N - 2) 2, e2]
    exact op114_c1_not_isol_two_pow (N - 2) ⟨h, by rw [← e]; exact hq⟩
  · intro h7 h
    have e6 : N - 6 + 6 = N := by omega
    have e : 4 ^ N = 4 ^ 6 * 4 ^ (N - 6) := by rw [← op114_c1_pow_add (N - 6) 6, e6]
    exact op114_c1_not_isol_six_pow (N - 6) ⟨h, by rw [← e]; exact hq⟩
  · intro h1 h
    have e1 : N - 1 + 1 = N := by omega
    -- REPAIR (lane run 53180317935): state the intermediate with `4 ^ 1` so the rewrite pattern is present.
    have e : 4 ^ N = 4 ^ 1 * 4 ^ (N - 1) := by rw [← op114_c1_pow_add (N - 1) 1, e1]
    rw [Nat.pow_one] at e
    rw [e] at hq
    have hmod : (N - 1) % 3 = 1 ∨ (N - 1) % 3 = 2 := by omega
    rcases hmod with hm | hm
    · exact op114_c1_loud_of_four_pow (N - 1) hm h hq
    · exact absurd h (op114_c1_loud_of_mod_two (N - 1) hm)

-- LABEL: NEW (corollary of the gap law) - QUIET EXPONENTS ARE FAR APART
/-- Two quiet exponents `K < L` with `L ≥ 2` do not differ by 2 or by 6, and if they differ by 1 then `K ≡ 0 (mod 3)`. -/
theorem op114_c1_quiet_pairs (K L : Nat) (hK : op114_c1_quiet (4 ^ K)) (hL : op114_c1_quiet (4 ^ L))
    (hKL : K < L) (hL2 : 2 ≤ L) : L - K ≠ 2 ∧ L - K ≠ 6 ∧ (L - K = 1 → K % 3 = 0) := by
  have hKe : K + (L - K) = L := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e : K + 2 = L := by omega
    rcases Nat.lt_or_ge K 2 with hK2 | hK2
    · have : L = 2 ∨ L = 3 := by omega
      rcases this with hL' | hL'
      · rw [hL'] at hL; exact hL 1 (by decide)
      · rw [hL'] at hL; exact hL 3 (by decide)
    · have hd := (op114_c1_gap_law K hK2 hK).1
      rw [e] at hd
      exact hd hL
  · intro h
    have e : K + 6 = L := by omega
    rcases Nat.lt_or_ge K 2 with hK2 | hK2
    · have : L = 6 ∨ L = 7 := by omega
      rcases this with hL' | hL'
      · rw [hL'] at hL; exact hL 6 (by decide)
      · rw [hL'] at hL; exact hL 8 (by decide)
    · have hd := (op114_c1_gap_law K hK2 hK).2.1
      rw [e] at hd
      exact hd hL
  · intro h
    have e : K + 1 = L := by omega
    have hn1 : K % 3 ≠ 1 := by
      intro h1
      rcases Nat.lt_or_ge K 2 with hK2 | hK2
      · have hK1' : K = 1 := by omega
        rw [hK1'] at e
        have hL2' : L = 2 := by omega
        rw [hL2'] at hL
        exact hL 1 (by decide)
      · have hd := (op114_c1_gap_law K hK2 hK).2.2.1 h1
        rw [e] at hd
        exact hd hL
    have hn2 : K % 3 ≠ 2 := fun h2 => absurd hK (op114_c1_loud_of_mod_two K h2)
    omega

-- LABEL: NEW (finite computation, kernel-checked by `decide`)
/-- No power `4^K` with `2 ≤ K ≤ 9` is quiet except `4^4`. -/
theorem op114_c1_no_quiet_2_to_9 : ∀ K, 2 ≤ K → K ≤ 9 → K ≠ 4 → ¬ op114_c1_quiet (4 ^ K) := by
  intro K h2 h9 h4
  have hdis : K = 2 ∨ K = 3 ∨ K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 := by omega
  rcases hdis with h | h | h | h | h | h | h
  · rw [h]; intro hq; exact hq 1 (by decide)
  · rw [h]; intro hq; exact hq 3 (by decide)
  · rw [h]; intro hq; exact hq 2 (by decide)
  · rw [h]; intro hq; exact hq 6 (by decide)
  · rw [h]; intro hq; exact hq 8 (by decide)
  · rw [h]; intro hq; exact hq 7 (by decide)
  · rw [h]; intro hq; exact hq 7 (by decide)

-- LABEL: NEW (finite computation, kernel-checked by `decide`; the two known quiet pairs {1,4} and {0,4}:
-- `4 ∈ S_3` and `1 ∈ S_4`)
theorem op114_c1_known_pairs : op114_c1_isol 3 4 ∧ op114_c1_isol 4 1 ∧ op114_c1_quiet (4 ^ 4) := by
  refine ⟨⟨op114_c1_quiet_of_lt 4 3 (by decide) (by decide),
      op114_c1_quiet_of_lt (4 ^ 3 * 4) 6 (by decide) (by decide)⟩,
    ⟨⟨op114_c1_quiet_of_lt 1 1 (by decide) (by decide),
      op114_c1_quiet_of_lt (4 ^ 4 * 1) 6 (by decide) (by decide)⟩,
    op114_c1_quiet_of_lt (4 ^ 4) 6 (by decide) (by decide)⟩⟩

#print axioms op114_c1_quiet
#print axioms op114_c1_carryK
#print axioms op114_c1_mod_mul
#print axioms op114_c1_carryK_zero
#print axioms op114_c1_cell
#print axioms op114_c1_digit_zero_of_lt
#print axioms op114_c1_lt_pow3_succ
#print axioms op114_c1_digit_div
#print axioms op114_c1_all_digits_zero
#print axioms op114_c1_auto_zero
#print axioms op114_c1_inv4
#print axioms op114_c1_st4_quiet
#print axioms op114_c1_factor_eleven
#print axioms op114_c1_inv2
#print axioms op114_c1_out2_eq
#print axioms op114_c1_facts2
#print axioms op114_c1_isol_two
#print axioms op114_c1_inv6
#print axioms op114_c1_out6_eq
#print axioms op114_c1_facts6
#print axioms op114_c1_isol_six
#print axioms op114_c1_quiet_4961182
#print axioms op114_c1_quiet_1024_4961182
#print axioms op114_c1_isol_five_counterexample
#print axioms op114_c1_digit_of_mod9
#print axioms op114_c1_pow64_mod9
#print axioms op114_c1_pow4_mod9
#print axioms op114_c1_low_digits
#print axioms op114_c1_loud_of_four_pow
#print axioms op114_c1_loud_of_mod_two
#print axioms op114_c1_quiet_of_lt
#print axioms op114_c1_not_isol_two_pow
#print axioms op114_c1_not_isol_six_pow
#print axioms op114_c1_gap_law
#print axioms op114_c1_quiet_pairs
#print axioms op114_c1_no_quiet_2_to_9
#print axioms op114_c1_pow3_pos
#print axioms op114_c1_digit_lt
#print axioms op114_c1_st4_eq
#print axioms op114_c1_st2_eq
#print axioms op114_c1_st6_eq
#print axioms op114_c1_facts6_mem
#print axioms op114_c1_facts6_tail
#print axioms op114_c1_facts6_closure1
#print axioms op114_c1_facts6_closure2
#print axioms op114_c1_facts6_closure3
#print axioms op114_c1_facts6_closure4
#print axioms op114_c1_pow4_pos
#print axioms op114_c1_pow_add
#print axioms op114_c1_known_pairs
