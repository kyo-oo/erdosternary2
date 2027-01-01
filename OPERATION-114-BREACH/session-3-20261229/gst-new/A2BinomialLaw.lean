-- Operation 114, seat A2 (wave 20): BINOMIAL EXPANSION AND FACTORIAL VALUATION.
-- Repository mathematics only: core arithmetic on BX1's `op114_bx1_Z`. All theorems NEW.
-- No Mathlib lemma, sorry, admit, axiom, native_decide, or set_option is used.
-- `op114_a2_sum f j` is the core-recursive finite sum f(1)+...+f(j); `op114_a2_choose`
-- is the binomial coefficient (choose-step identity) (the lane may identify it with Nat.choose).
-- PROVED: the binomial expansion; valuation specification/multiplicativity; the factorial-valuation sum.
-- NOT PROVED: digit-sum/carry forms, a Lean entry-row theorem, or the target (A)/(B).
import ErdosTernary2
import BX1RepunitReductionLaw

def op114_a2_choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => op114_a2_choose n k + op114_a2_choose n (k + 1)

def op114_a2_sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => op114_a2_sum f j + f (j + 1)

def op114_a2_term (m j : Nat) : Nat := 7 ^ j * 3 ^ (2 * j - 2) * op114_a2_choose m j

def op114_a2_S (m j : Nat) : Nat := op114_a2_sum (op114_a2_term m) j

def op114_a2_v3 : Nat → Nat
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 3 = 0 then op114_a2_v3 ((n + 1) / 3) + 1 else 0
  termination_by n => n
  decreasing_by
    exact Nat.div_lt_self (Nat.succ_pos n) (by decide)


theorem op114_a2_sum_succ (f : Nat → Nat) (j : Nat) :
    op114_a2_sum f (j + 1) = op114_a2_sum f j + f (j + 1) := rfl

theorem op114_a2_choose_step (n k : Nat) :
    op114_a2_choose (n + 1) (k + 1) = op114_a2_choose n k + op114_a2_choose n (k + 1) := rfl

theorem op114_a2_choose_zero_of_lt : ∀ n k, n < k → op114_a2_choose n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; cases k with | zero => omega | succ k => rfl
  | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
          rw [op114_a2_choose_step]
          rw [ih (k + 1) (by omega), ih k (by omega)]

theorem op114_a2_S_succ' (m j : Nat) :
    op114_a2_S m (j + 1) = op114_a2_S m j + op114_a2_term m (j + 1) := rfl

theorem op114_a2_term_succ (m j : Nat) :
    op114_a2_term (m + 1) (j + 1) = op114_a2_term m (j + 1) +
      7 ^ (j + 1) * 3 ^ (2 * (j + 1) - 2) * op114_a2_choose m j := by
  unfold op114_a2_term
  rw [op114_a2_choose_step, Nat.left_distrib]
  omega

theorem op114_a2_term_shift (j : Nat) (c : Nat) :
    7 ^ (j + 2) * 3 ^ (2 * (j + 2) - 2) * c =
      63 * (7 ^ (j + 1) * 3 ^ (2 * (j + 1) - 2) * c) := by
  have h7 : 7 ^ (j + 2) = 7 * 7 ^ (j + 1) := by
    rw [show j + 2 = (j + 1) + 1 by omega, Nat.pow_succ]
    exact Nat.mul_comm _ _
  have he : 2 * (j + 2) - 2 = (2 * (j + 1) - 2) + 2 := by omega
  have h3 : 3 ^ (2 * (j + 2) - 2) = 9 * 3 ^ (2 * (j + 1) - 2) := by
    rw [he, Nat.pow_add]
    exact Nat.mul_comm _ _
  have h63 : (63 : Nat) = 7 * 9 := rfl
  rw [h7, h3, h63]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem op114_a2_reindex_succ (m j : Nat) :
    op114_a2_sum (fun i => 7 ^ i * 3 ^ (2 * i - 2) * op114_a2_choose m (i - 1)) (j + 1) =
      7 + 63 * op114_a2_S m j := by
  induction j with
  | zero => simp [op114_a2_S, op114_a2_sum, op114_a2_choose]
  | succ j ih =>
      rw [op114_a2_sum_succ, ih, op114_a2_S_succ']
      simp only [show j + 1 + 1 = j + 2 by omega, show j + 2 - 1 = j + 1 by omega]
      have hs := op114_a2_term_shift j (op114_a2_choose m (j + 1))
      have heq : 7 ^ (j + 2) * 3 ^ (2 * (j + 2) - 2) * op114_a2_choose m (j + 1) =
          63 * op114_a2_term m (j + 1) := by
        unfold op114_a2_term
        exact hs
      rw [heq]
      omega

theorem op114_a2_S_succ (m : Nat) : ∀ j,
    op114_a2_S (m + 1) j = op114_a2_S m j +
      op114_a2_sum (fun i => 7 ^ i * 3 ^ (2 * i - 2) * op114_a2_choose m (i - 1)) j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [op114_a2_S_succ', op114_a2_S_succ', op114_a2_sum_succ, ih, op114_a2_term_succ]
      simp only [Nat.add_sub_cancel]
      omega

theorem op114_a2_Z_binomial (m : Nat) : op114_bx1_Z m = op114_a2_S m m := by
  induction m with
  | zero => exact op114_bx1_Z_zero
  | succ m ih =>
      rw [op114_bx1_Z_succ, ih, op114_a2_S_succ m (m + 1), op114_a2_reindex_succ m m]
      have hzero : op114_a2_choose m (m + 1) = 0 := op114_a2_choose_zero_of_lt m (m + 1) (by omega)
      have hS : op114_a2_S m (m + 1) = op114_a2_S m m := by
        rw [op114_a2_S_succ']
        unfold op114_a2_term
        rw [hzero]
        simp
      rw [hS]
      omega

theorem op114_a2_v3_succ (n : Nat) :
    op114_a2_v3 (n + 1) = if (n + 1) % 3 = 0 then op114_a2_v3 ((n + 1) / 3) + 1 else 0 := by
  rw [op114_a2_v3]

theorem op114_a2_v3_succ_mod (n : Nat) (h : (n + 1) % 3 ≠ 0) : op114_a2_v3 (n + 1) = 0 := by
  rw [op114_a2_v3_succ, if_neg h]

theorem op114_a2_v3_succ_div (n : Nat) (h : (n + 1) % 3 = 0) :
    op114_a2_v3 (n + 1) = op114_a2_v3 ((n + 1) / 3) + 1 := by
  rw [op114_a2_v3_succ, if_pos h]

theorem op114_a2_v3_spec : ∀ n, 0 < n → (3 ^ op114_a2_v3 n ∣ n ∧ ¬ 3 ^ (op114_a2_v3 n + 1) ∣ n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ n =>
          intro hp
          by_cases h : (n + 1) % 3 = 0
          · have hd : (3 : Nat) ∣ n + 1 := Nat.dvd_of_mod_eq_zero h
            have hq : (n + 1) / 3 * 3 = n + 1 := Nat.div_mul_cancel hd
            have hqlt : (n + 1) / 3 < n + 1 := Nat.div_lt_self (by omega) (by decide)
            have hqpos : 0 < (n + 1) / 3 := Nat.div_pos (by omega) (by decide)
            obtain ⟨hd1, hd2⟩ := ih ((n + 1) / 3) hqlt hqpos
            rw [op114_a2_v3_succ_div n h]
            constructor
            · calc
                3 ^ (op114_a2_v3 ((n + 1) / 3) + 1) =
                    3 ^ op114_a2_v3 ((n + 1) / 3) * 3 := Nat.pow_succ _ _
                _ ∣ ((n + 1) / 3) * 3 := Nat.mul_dvd_mul hd1 (Nat.dvd_refl 3)
                _ = n + 1 := hq
            · intro hc
              have hp : 3 ^ (op114_a2_v3 ((n + 1) / 3) + 1 + 1) =
                  3 * 3 ^ (op114_a2_v3 ((n + 1) / 3) + 1) := by
                rw [show op114_a2_v3 ((n + 1) / 3) + 1 + 1 = op114_a2_v3 ((n + 1) / 3) + 1 + 1 by omega]
                rw [Nat.pow_succ]
                exact Nat.mul_comm _ _
              have hq' : 3 * ((n + 1) / 3) = n + 1 := by
                rw [Nat.mul_comm]
                exact hq
              have hc' : 3 * 3 ^ (op114_a2_v3 ((n + 1) / 3) + 1) ∣ 3 * ((n + 1) / 3) := by
                calc
                  3 * 3 ^ (op114_a2_v3 ((n + 1) / 3) + 1) =
                      3 ^ (op114_a2_v3 ((n + 1) / 3) + 1 + 1) := hp.symm
                  _ ∣ n + 1 := hc
                  _ = 3 * ((n + 1) / 3) := hq'.symm
              exact hd2 (Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 by decide) hc')
          · rw [op114_a2_v3_succ_mod n h]
            constructor
            · simp
            · intro hc
              have hd : (3 : Nat) ∣ n + 1 := hc
              have hm : (n + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
              exact h hm

theorem op114_a2_three_not_dvd_of_not (n : Nat) (h : ¬ (3 : Nat) ∣ n) : n % 3 ≠ 0 := by
  intro hm
  exact h (Nat.dvd_of_mod_eq_zero hm)

theorem op114_a2_three_dvd_mul : ∀ a b, (3 : Nat) ∣ a * b → (3 : Nat) ∣ a ∨ (3 : Nat) ∣ b := by
  intro a b h
  by_cases ha : (3 : Nat) ∣ a
  · exact Or.inl ha
  by_cases hb : (3 : Nat) ∣ b
  · exact Or.inr hb
  exfalso
  have ha' : a % 3 ≠ 0 := op114_a2_three_not_dvd_of_not a ha
  have hb' : b % 3 ≠ 0 := op114_a2_three_not_dvd_of_not b hb
  have hmod : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at hmod
  have ham : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hbm : b % 3 < 3 := Nat.mod_lt b (by decide)
  have ha2 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb2 : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha2 with ha1 | ha1 <;> rcases hb2 with hb1 | hb1 <;>
    rw [ha1, hb1] at hmod <;> simp at hmod

theorem op114_a2_v3_mul : ∀ a b, 0 < a → 0 < b →
    op114_a2_v3 (a * b) = op114_a2_v3 a + op114_a2_v3 b := by
  intro a b ha hb
  obtain ⟨ha1, ha2⟩ := op114_a2_v3_spec a ha
  obtain ⟨hb1, hb2⟩ := op114_a2_v3_spec b hb
  have hab : 3 ^ (op114_a2_v3 a + op114_a2_v3 b) ∣ a * b := by
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul ha1 hb1
  have hle : op114_a2_v3 a + op114_a2_v3 b ≤ op114_a2_v3 (a * b) := by
    rcases Nat.lt_or_ge (op114_a2_v3 (a * b)) (op114_a2_v3 a + op114_a2_v3 b) with hbad | hge
    · exfalso
      have hpow : 3 ^ (op114_a2_v3 (a * b) + 1) ∣ 3 ^ (op114_a2_v3 a + op114_a2_v3 b) :=
        Nat.pow_dvd_pow 3 (show op114_a2_v3 (a * b) + 1 ≤ op114_a2_v3 a + op114_a2_v3 b by omega)
      exact (op114_a2_v3_spec (a * b) (Nat.mul_pos ha hb)).2 (Nat.dvd_trans hpow hab)
    · omega
  rcases Nat.lt_or_ge (op114_a2_v3 a + op114_a2_v3 b) (op114_a2_v3 (a * b)) with hlt | heq
  · exfalso
    have hd := (op114_a2_v3_spec (a * b) (Nat.mul_pos ha hb)).1
    have hnext : 3 ^ (op114_a2_v3 a + op114_a2_v3 b + 1) ∣ a * b :=
      Nat.dvd_trans (Nat.pow_dvd_pow 3
        (show op114_a2_v3 a + op114_a2_v3 b + 1 ≤ op114_a2_v3 (a * b) by omega)) hd
    have haEq : 3 ^ op114_a2_v3 a * (a / 3 ^ op114_a2_v3 a) = a := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel ha1
    have hbEq : 3 ^ op114_a2_v3 b * (b / 3 ^ op114_a2_v3 b) = b := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hb1
    have hA : ¬ (3 : Nat) ∣ a / 3 ^ op114_a2_v3 a := by
      intro h3
      apply ha2
      calc
        3 ^ (op114_a2_v3 a + 1) = 3 ^ op114_a2_v3 a * 3 := Nat.pow_succ _ _
        _ ∣ 3 ^ op114_a2_v3 a * (a / 3 ^ op114_a2_v3 a) := Nat.mul_dvd_mul_left _ h3
        _ = a := haEq
    have hB : ¬ (3 : Nat) ∣ b / 3 ^ op114_a2_v3 b := by
      intro h3
      apply hb2
      calc
        3 ^ (op114_a2_v3 b + 1) = 3 ^ op114_a2_v3 b * 3 := Nat.pow_succ _ _
        _ ∣ 3 ^ op114_a2_v3 b * (b / 3 ^ op114_a2_v3 b) := Nat.mul_dvd_mul_left _ h3
        _ = b := hbEq
    have hprod : 3 ^ (op114_a2_v3 a + op114_a2_v3 b) *
        ((a / 3 ^ op114_a2_v3 a) * (b / 3 ^ op114_a2_v3 b)) = a * b := by
      rw [Nat.pow_add]
      calc
        (3 ^ op114_a2_v3 a * 3 ^ op114_a2_v3 b) *
            ((a / 3 ^ op114_a2_v3 a) * (b / 3 ^ op114_a2_v3 b)) =
            (3 ^ op114_a2_v3 a * (a / 3 ^ op114_a2_v3 a)) *
              (3 ^ op114_a2_v3 b * (b / 3 ^ op114_a2_v3 b)) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = a * b := by rw [haEq, hbEq]
    rw [Nat.pow_succ, ← hprod] at hnext
    have h3 : (3 : Nat) ∣ (a / 3 ^ op114_a2_v3 a) * (b / 3 ^ op114_a2_v3 b) :=
      Nat.dvd_of_mul_dvd_mul_left (@Nat.pow_pos 3 _ (by decide)) hnext
    rcases op114_a2_three_dvd_mul _ _ h3 with hu | hu
    · exact hA hu
    · exact hB hu
  · omega

def op114_a2_fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * op114_a2_fact n

def op114_a2_count (n : Nat) : Nat :=
  op114_a2_sum (fun i => if (3 : Nat) ^ i ∣ n then 1 else 0) n

def op114_a2_F (n : Nat) : Nat := op114_a2_sum (fun i => n / (3 : Nat) ^ i) n

theorem op114_a2_sum_add (f g : Nat → Nat) : ∀ j,
    op114_a2_sum (fun i => f i + g i) j = op114_a2_sum f j + op114_a2_sum g j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [op114_a2_sum_succ, op114_a2_sum_succ, op114_a2_sum_succ, ih]; omega

theorem op114_a2_sum_eq_zero (f : Nat → Nat) : ∀ j, (∀ i, 1 ≤ i → i ≤ j → f i = 0) →
    op114_a2_sum f j = 0 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
      intro h
      rw [op114_a2_sum_succ, ih (fun i hi hj => h i hi (by omega)), h (j + 1) (by omega) (by omega)]

theorem op114_a2_sum_congr (f g : Nat → Nat) : ∀ j, (∀ i, 1 ≤ i → i ≤ j → f i = g i) →
    op114_a2_sum f j = op114_a2_sum g j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
      intro h
      rw [op114_a2_sum_succ, op114_a2_sum_succ, ih (fun i hi hj => h i hi (by omega)), h (j + 1) (by omega) (by omega)]

theorem op114_a2_sum_extend_zero (f : Nat → Nat) : ∀ j k, j ≤ k →
    (∀ i, j < i → i ≤ k → f i = 0) → op114_a2_sum f k = op114_a2_sum f j := by
  intro j k
  induction k with
  | zero =>
      intro hjk _
      have : j = 0 := by omega
      subst j
      rfl
  | succ k ih =>
      intro hjk h
      by_cases heq : j = k + 1
      · rw [heq]
      · have hle : j ≤ k := by omega
        rw [op114_a2_sum_succ, ih hle (fun i hi hik => h i (by omega) (by omega)), h (k + 1) (by omega) (by omega)]
        omega

theorem op114_a2_sum_shift (f : Nat → Nat) : ∀ k,
    op114_a2_sum (fun i => f (i - 1)) (k + 1) = f 0 + op114_a2_sum f k := by
  intro k
  induction k with
  | zero => simp [op114_a2_sum]
  | succ k ih =>
      rw [op114_a2_sum_succ, ih, op114_a2_sum_succ]
      simp only [show k + 2 - 1 = k + 1 by omega]
      omega

theorem op114_a2_not_dvd_of_lt : ∀ a b : Nat, 0 < a → a < b → ¬ (b ∣ a) := by
  intro a b ha h hd
  have hle := Nat.le_of_dvd ha hd
  omega

theorem op114_a2_count_nondiv (n : Nat) (h : ¬ (3 : Nat) ∣ n) : op114_a2_count n = 0 := by
  apply op114_a2_sum_eq_zero
  intro i hi _
  by_cases hd : (3 : Nat) ^ i ∣ n
  · exfalso
    apply h
    have hpow : (3 : Nat) ∣ (3 : Nat) ^ i := by
      rw [← Nat.pow_one 3]
      exact Nat.pow_dvd_pow 3 (by omega)
    exact Nat.dvd_trans hpow hd
  · simp [hd]

theorem op114_a2_count_div (n q : Nat) (hq : n + 1 = 3 * q) :
    op114_a2_count (n + 1) = op114_a2_count q + 1 := by
  have hfg : ∀ j, (if (3 : Nat) ^ (j + 1) ∣ n + 1 then 1 else 0) =
      (if (3 : Nat) ^ j ∣ q then 1 else 0) := by
    intro j
    have hp : (3 : Nat) ^ (j + 1) = 3 * (3 : Nat) ^ j := by
      rw [Nat.pow_succ]
      exact Nat.mul_comm _ _
    rw [hp, hq]
    by_cases hd : (3 : Nat) ^ j ∣ q
    · rw [if_pos (Nat.mul_dvd_mul_left _ hd), if_pos hd]
    · rw [if_neg (fun h => hd (Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 by decide) h)), if_neg hd]
  unfold op114_a2_count
  have hs : op114_a2_sum (fun i => if (3 : Nat) ^ i ∣ n + 1 then 1 else 0) (n + 1) =
      op114_a2_sum (fun i => if (3 : Nat) ^ (i - 1) ∣ q then 1 else 0) (n + 1) := by
    apply op114_a2_sum_congr
    intro i hi _
    simpa only [show i - 1 + 1 = i by omega] using hfg (i - 1)
  rw [hs, op114_a2_sum_shift (fun j => if (3 : Nat) ^ j ∣ q then 1 else 0) n]
  have hzero : (if (3 : Nat) ^ 0 ∣ q then 1 else 0) = 1 := by simp
  rw [hzero]
  have heq : op114_a2_sum (fun i => if (3 : Nat) ^ i ∣ q then 1 else 0) n =
      op114_a2_sum (fun i => if (3 : Nat) ^ i ∣ q then 1 else 0) q := by
    apply op114_a2_sum_extend_zero (fun j => if (3 : Nat) ^ j ∣ q then 1 else 0) q n (by omega)
    intro i hi _
    have hlt : q < (3 : Nat) ^ i := by
      have h0 := @Nat.lt_pow_self q 3 (by decide)
      have hle : (3 : Nat) ^ q ≤ (3 : Nat) ^ i := Nat.pow_le_pow_right (show 0 < 3 by decide) (by omega)
      omega
    exact if_neg (op114_a2_not_dvd_of_lt q _ (by omega) hlt)
  rw [heq]
  omega

theorem op114_a2_count_eq : ∀ n, 0 < n → op114_a2_count n = op114_a2_v3 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ n =>
          intro hp
          by_cases h : (n + 1) % 3 = 0
          · have hd : (3 : Nat) ∣ n + 1 := Nat.dvd_of_mod_eq_zero h
            have hq : (n + 1) / 3 * 3 = n + 1 := Nat.div_mul_cancel hd
            have hq' : n + 1 = 3 * ((n + 1) / 3) := by
              rw [Nat.mul_comm]
              exact hq.symm
            have hqlt : (n + 1) / 3 < n + 1 := Nat.div_lt_self (by omega) (by decide)
            have hqpos : 0 < (n + 1) / 3 := Nat.div_pos (by omega) (by decide)
            rw [op114_a2_count_div n _ hq', ih _ hqlt hqpos, op114_a2_v3_succ_div n h]
          · have hnd : ¬ (3 : Nat) ∣ n + 1 := by
              intro hd
              exact h (Nat.mod_eq_zero_of_dvd hd)
            rw [op114_a2_count_nondiv _ hnd, op114_a2_v3_succ_mod n h]

theorem op114_a2_F_succ (n : Nat) : op114_a2_F (n + 1) = op114_a2_F n + op114_a2_v3 (n + 1) := by
  unfold op114_a2_F
  have hconv : op114_a2_sum (fun i => (n + 1) / (3 : Nat) ^ i) (n + 1) =
      op114_a2_sum (fun i => n / (3 : Nat) ^ i + if (3 : Nat) ^ i ∣ n + 1 then 1 else 0) (n + 1) := by
    apply op114_a2_sum_congr
    intro i _ _
    exact Nat.succ_div
  rw [hconv, op114_a2_sum_add, op114_a2_sum_succ]
  have hlast : n / (3 : Nat) ^ (n + 1) = 0 := by
    apply Nat.div_eq_of_lt
    have h := @Nat.lt_pow_self n 3 (by decide)
    have hle : (3 : Nat) ^ n ≤ (3 : Nat) ^ (n + 1) :=
      Nat.pow_le_pow_right (show 0 < 3 by decide) (by omega)
    omega
  rw [hlast]
  have hc : op114_a2_sum (fun i => if (3 : Nat) ^ i ∣ n + 1 then 1 else 0) (n + 1) =
      op114_a2_v3 (n + 1) := op114_a2_count_eq (n + 1) (by omega)
  rw [hc]
  omega

theorem op114_a2_fact_pos : ∀ n, 0 < op114_a2_fact n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih => simp [op114_a2_fact, ih]

theorem op114_a2_v3_fact : ∀ n, op114_a2_v3 (op114_a2_fact n) = op114_a2_F n := by
  intro n
  induction n with
  | zero => simp [op114_a2_fact, op114_a2_F, op114_a2_v3, op114_a2_sum]
  | succ n ih =>
      rw [op114_a2_fact, op114_a2_v3_mul (n + 1) (op114_a2_fact n) (by omega) (op114_a2_fact_pos n),
        op114_a2_F_succ, ih]
      omega


#print axioms op114_a2_sum_succ
#print axioms op114_a2_choose_step
#print axioms op114_a2_choose_zero_of_lt
#print axioms op114_a2_S_succ
#print axioms op114_a2_term_succ
#print axioms op114_a2_term_shift
#print axioms op114_a2_reindex_succ
#print axioms op114_a2_S_succ
#print axioms op114_a2_Z_binomial
#print axioms op114_a2_v3_succ
#print axioms op114_a2_v3_succ_mod
#print axioms op114_a2_v3_succ_div
#print axioms op114_a2_v3_spec
#print axioms op114_a2_three_not_dvd_of_not
#print axioms op114_a2_three_dvd_mul
#print axioms op114_a2_v3_mul
#print axioms op114_a2_sum_add
#print axioms op114_a2_sum_eq_zero
#print axioms op114_a2_sum_congr
#print axioms op114_a2_sum_extend_zero
#print axioms op114_a2_sum_shift
#print axioms op114_a2_not_dvd_of_lt
#print axioms op114_a2_count_nondiv
#print axioms op114_a2_count_div
#print axioms op114_a2_count_eq
#print axioms op114_a2_F_succ
#print axioms op114_a2_fact_pos
#print axioms op114_a2_v3_fact
