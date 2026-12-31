import spine
import quiet_tree
import r1a_roof
import r1b_runs

/-!
r4b_phi.lean — SELECTOR ROUND r4b — THE BINARY-STRING PARAMETRISATION OF THE QUIET TREE

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1a_roof`, `r1b_runs`). No placeholders, no new
axioms, no kernel-bypass tactics, no options.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`quietN n r` : the digits of `4 ^ r` in columns 0..n-1 are not 2. By `surv_mem`, `surv (n + 1)` is the
set of classes r < 3 ^ n with `quietN (n + 1) r` (columns 0..n).

INDEX CONVENTION (it differs from the wording of the seat task; the refuted forms are listed below).
Column 0 of every power of 4 is 1 and cannot be parametrised. A string s of length n therefore describes
the digits of `4 ^ r` in columns 1 .. n, least significant first: `s.getD q false` is the digit of
column q + 1. The parametrisation reads the digit of index n at step n + 1:
    phi 0 s = 0,
    phi (n + 1) s = lift n (phi n s) (tOf (d (n + 1) (4 ^ phi n s)) (s.getD n false)),
so a string of the wrong length is read up to index n - 1 (an excess digit is ignored, a missing
digit is 0). The odometer law (`odometer`) fixes column n + 1 of the lift to `(c + t) % 3`, and
`tOf c b` chooses t so that this digit is `bit b`.

Contents.
  0. `bit`, `bval` (value of a digit string, least significant first), `tOf` (the lift digit).
  1. `phi` and its laws: `phi_lt`, `phi_mem`, `phi_digits` (the digits of `4 ^ (phi n s)` in columns
     1..n are the first n digits of s), `phi_digits_take`, `phi_congr`, `phi_inj`, `phi_digitsOf`
     (every class below 3 ^ n quiet below column n + 1 is `phi n` applied to its own digit string),
     and the consequences `surv_bijection`, `phi_surv`, `surv_digits_inj`.
  2. Receipts: `phi_zero` (the class of exponent 0), `phi_table_4` (kernel evaluation),
     `pow4_mod_bval` and `pow4_phi_mod` (the residue of `4 ^ r` below column n + 1 is
     1 + 3 * bval of the digit string).
  3. New law with R1B: `digit_succ` (the multiplication law of R1B on a residue: for i < n the digit
     of `4 ^ (r + 1)` in column i + 1 is the sum of the digits of `4 ^ r` in columns i and i + 1),
     `quiet_succ_iff`, `succ_both_quiet_iff`, `succ_both_string_iff`, `succ_both_digits_iff`:
     r and r + 1 are both in surv (n + 1) exactly when r is in surv (n + 1), r + 1 < 3 ^ n, and the
     digits of `4 ^ r` in columns 0..n carry no two adjacent 1s (in string form: the digit of column
     1 is 0 and the string of columns 1..n carries no two adjacent 1s).

Refuted forms (exact arithmetic: `../scripts/r4b_check.py`; smallest counterexamples).
  (a) "d q (4 ^ phi n s) = s.getD q false for q < n" (digits in columns 0..n-1): false for
      n = 1, s = [false], q = 0, because d 0 (4 ^ r) = 1 for every r. Correct: columns 1..n.
  (b) "phi (n + 1) (b :: s) = lift n (phi n s) (tOf (d (n + 1) (4 ^ phi n s)) b)": with this recursion
      the head b is the digit of column n + 1, the top column (most significant first), which
      contradicts the least-significant-first convention of `bval` and of the receipt `phi_zero`.
      With it, phi 2 [true, false] = 3 and the digits of 4 ^ 3 in columns 1, 2 are 0, 1.
  (c) "phi n (true :: List.replicate (n - 1) false) = 0 for 1 ≤ n": false at n = 1: phi 1 [true] = 1
      (the digit of 4 ^ 1 = 11₃ in column 1 is 1). The class of exponent 0 has digits 1, 0, ..., 0 in
      columns 0..n, so its string (columns 1..n) is all false: `phi_zero`.
  (d) "surv_digits_inj with ∀ q < n": false at n = 1, r = 0, r' = 1 (d 0 (4 ^ 0) = d 0 (4 ^ 1) = 1).
      The digits in columns 0..n (q < n + 1) do determine the survivor: `surv_digits_inj`.
  (e) "r, r + 1 both in surv (n + 1) ↔ no two adjacent 1s inside the string": false at n = 1,
      s = [true] (phi 1 [true] = 1 and 4 ^ 2 = 121₃ is loud). Column 0 is 1, so column 1 must be 0;
      the exact condition is "no two adjacent 1s in columns 0..n".
  (f) `digit_succ` without its hypothesis: r = 2, n = 2, i = 0 (4 ^ 2 = 121₃ has a digit 2).
-/

namespace R4B

/-! ### 0. Boolean digits, the value of a string, the lift digit -/

/-- The digit carried by a Boolean: 1 for true, 0 for false. -/
def bit : Bool → Nat
  | true => 1
  | false => 0

theorem bit_true : bit true = 1 := rfl

theorem bit_false : bit false = 0 := rfl

/-- A Boolean digit is 0 or 1. -/
theorem bit_lt (b : Bool) : bit b < 2 := by
  cases b <;> decide

/-- A Boolean digit is never 2. -/
theorem bit_ne_two (b : Bool) : bit b ≠ 2 := by
  cases b <;> decide

/-- Two Booleans with the same digit are equal. -/
theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a with
  | true =>
    cases b with
    | true => rfl
    | false =>
      rw [bit_true, bit_false] at h
      exact absurd h (by decide)
  | false =>
    cases b with
    | true =>
      rw [bit_true, bit_false] at h
      exact absurd h (by decide)
    | false => rfl

/-- A digit below 3 that is not 2 is recovered from its Boolean: bit (decide (a = 1)) = a. -/
theorem bit_of_decide {a : Nat} (ha : a < 3) (hne : a ≠ 2) : bit (decide (a = 1)) = a := by
  have h : a = 0 ∨ a = 1 := by omega
  obtain rfl | rfl := h <;> rfl

/-- Value of a digit string, least significant digit first: bval [] = 0 and
bval (b :: s) = bit b + 3 * bval s (the ternary number whose digits are the bits of s). -/
def bval : List Bool → Nat
  | [] => 0
  | b :: s => bit b + 3 * bval s

/-- The value of a string is below 3 ^ (its length). -/
theorem bval_lt (s : List Bool) : bval s < 3 ^ s.length := by
  induction s with
  | nil => exact three_pow_pos 0
  | cons b s ih =>
    have hpow : 3 ^ (s.length + 1) = 3 ^ s.length * 3 := Nat.pow_succ 3 s.length
    have hpos : 0 < 3 ^ s.length := three_pow_pos _
    have hb := bit_lt b
    show bit b + 3 * bval s < 3 ^ (s.length + 1)
    rw [hpow]
    omega

/-- The lift digit: tOf c b is the unique t < 3 with (c + t) % 3 = bit b. -/
def tOf (c : Nat) (b : Bool) : Nat := (3 - c % 3 + bit b) % 3

/-- The lift digit is 0, 1 or 2. -/
theorem tOf_lt (c : Nat) (b : Bool) : tOf c b < 3 := Nat.mod_lt _ (by decide)

/-- The lift digit realises the Boolean digit b in the lifted column. -/
theorem tOf_spec (c : Nat) (b : Bool) : (c + tOf c b) % 3 = bit b := by
  unfold tOf
  cases b with
  | true => rw [bit_true]; omega
  | false => rw [bit_false]; omega

/-- Uniqueness of the lift digit: any t < 3 with (c + t) % 3 = bit b is tOf c b. -/
theorem tOf_uniq {c t : Nat} {b : Bool} (ht : t < 3) (h : (c + t) % 3 = bit b) : t = tOf c b := by
  have hspec := tOf_spec c b
  rw [← h] at hspec
  have hlt := tOf_lt c b
  omega

/-! ### 1. The parametrisation -/

/-- The parametrisation of the quiet tree by binary strings: phi n s is the class below 3 ^ n whose
digits in columns 1..n are the first n digits of s (a missing digit is 0, an excess digit is ignored). -/
def phi : Nat → List Bool → Nat
  | 0, _ => 0
  | n + 1, s => lift n (phi n s) (tOf (d (n + 1) (4 ^ phi n s)) (s.getD n false))

theorem phi_0 (s : List Bool) : phi 0 s = 0 := rfl

theorem phi_succ (n : Nat) (s : List Bool) :
    phi (n + 1) s = lift n (phi n s) (tOf (d (n + 1) (4 ^ phi n s)) (s.getD n false)) := rfl

/-- A lift of a class below 3 ^ n by a digit below 3 is below 3 ^ (n + 1). -/
theorem lift_lt (n r t : Nat) (hr : r < 3 ^ n) (ht : t < 3) : lift n r t < 3 ^ (n + 1) := by
  have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
  have hpos : 0 < 3 ^ n := three_pow_pos n
  have hmul : 3 ^ n * t ≤ 3 ^ n * 2 := Nat.mul_le_mul_left _ (show t ≤ 2 by omega)
  unfold lift
  rw [Nat.mul_comm t (3 ^ n), hpow]
  omega

/-- phi n s is a class below 3 ^ n. -/
theorem phi_lt (n : Nat) : ∀ s, phi n s < 3 ^ n := by
  induction n with
  | zero =>
    intro s
    rw [phi_0]
    exact three_pow_pos 0
  | succ n ih =>
    intro s
    rw [phi_succ]
    exact lift_lt n _ _ (ih s) (tOf_lt _ _)

/-- phi n s survives below column n + 1: it is a member of surv (n + 1). -/
theorem phi_mem (n : Nat) : ∀ s, phi n s ∈ surv (n + 1) := by
  induction n with
  | zero =>
    intro s
    rw [phi_0]
    refine (surv_mem 0 0).mpr ⟨by decide, ?_⟩
    intro q hq
    obtain rfl : q = 0 := by omega
    rw [digit_zero_pow4]
    decide
  | succ n ih =>
    intro s
    have hprev := (surv_mem n (phi n s)).mp (ih s)
    have h1 : phi (n + 1) s < 3 ^ (n + 1) := by
      rw [phi_succ]
      exact lift_lt n _ _ hprev.1 (tOf_lt _ _)
    have h2 : quietN (n + 1 + 1) (phi (n + 1) s) := by
      rw [phi_succ]
      refine (quiet_lift_iff n _ _).2 ⟨hprev.2, ?_⟩
      rw [odometer, tOf_spec]
      exact bit_ne_two _
    exact (surv_mem (n + 1) (phi (n + 1) s)).mpr ⟨h1, h2⟩

/-- The digits of 4 ^ (phi n s) in columns 1..n are exactly the first n digits of s. -/
theorem phi_digits (n : Nat) : ∀ (s : List Bool) (q : Nat), q < n →
    d (q + 1) (4 ^ phi n s) = bit (s.getD q false) := by
  induction n with
  | zero => intro s q hq; exact absurd hq (by omega)
  | succ n ih =>
    intro s q hq
    rw [phi_succ]
    by_cases hqn : q = n
    · subst hqn
      rw [odometer, tOf_spec]
    · rw [digits_lift n (phi n s) _ (show q + 1 ≤ n by omega)]
      exact ih s q (by omega)

/-- phi only reads the first n digits of its string. -/
theorem phi_congr (n : Nat) : ∀ (s s' : List Bool),
    (∀ q, q < n → s.getD q false = s'.getD q false) → phi n s = phi n s' := by
  induction n with
  | zero => intro s s' _; rw [phi_0, phi_0]
  | succ n ih =>
    intro s s' h
    rw [phi_succ, phi_succ, h n (by omega), ih s s' (fun q hq => h q (by omega))]

/-- Elementary facts about `List.getD` with the default false. -/
theorem getD_nil (q : Nat) : ([] : List Bool).getD q false = false := rfl

theorem getD_cons_zero (b : Bool) (s : List Bool) : (b :: s).getD 0 false = b := rfl

theorem getD_cons_succ (b : Bool) (s : List Bool) (q : Nat) :
    (b :: s).getD (q + 1) false = s.getD q false := rfl

/-- Two strings of the same length n that agree in their first n digits are equal. -/
theorem list_eq_of_getD : ∀ (n : Nat) (s s' : List Bool), s.length = n → s'.length = n →
    (∀ q, q < n → s.getD q false = s'.getD q false) → s = s' := by
  intro n
  induction n with
  | zero =>
    intro s s' hs hs' _
    cases s with
    | nil =>
      cases s' with
      | nil => rfl
      | cons b' u' =>
        have hpos : 0 < (b' :: u').length := Nat.succ_pos _
        exact absurd hs' (by omega)
    | cons b u =>
      have hpos : 0 < (b :: u).length := Nat.succ_pos _
      exact absurd hs (by omega)
  | succ n ih =>
    intro s s' hs hs' h
    cases s with
    | nil =>
      have h0 : ([] : List Bool).length = 0 := rfl
      exact absurd hs (by omega)
    | cons b u =>
      cases s' with
      | nil =>
        have h0 : ([] : List Bool).length = 0 := rfl
        exact absurd hs' (by omega)
      | cons b' u' =>
        have hlen : (b :: u).length = u.length + 1 := rfl
        have hlen' : (b' :: u').length = u'.length + 1 := rfl
        have hb : b = b' := by
          have h0 := h 0 (by omega)
          rwa [getD_cons_zero, getD_cons_zero] at h0
        have hu : u = u' := by
          refine ih u u' ?_ ?_ ?_
          · omega
          · omega
          · intro q hq
            have hq1 := h (q + 1) (by omega)
            rwa [getD_cons_succ, getD_cons_succ] at hq1
        rw [hb, hu]

/-- The parametrisation is injective on strings of length n. -/
theorem phi_inj (n : Nat) (s s' : List Bool) (hs : s.length = n) (hs' : s'.length = n)
    (h : phi n s = phi n s') : s = s' := by
  refine list_eq_of_getD n s s' hs hs' (fun q hq => ?_)
  have h1 := phi_digits n s q hq
  have h2 := phi_digits n s' q hq
  rw [h] at h1
  exact bit_inj (h1.symm.trans h2)

/-- The first n digits of a string. -/
def sTake : Nat → List Bool → List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, b :: s => b :: sTake n s

theorem sTake_getD : ∀ (n : Nat) (s : List Bool) (q : Nat), q < n →
    (sTake n s).getD q false = s.getD q false := by
  intro n
  induction n with
  | zero => intro s q hq; exact absurd hq (by omega)
  | succ n ih =>
    intro s q hq
    cases s with
    | nil =>
      cases q with
      | zero => rfl
      | succ q => rfl
    | cons b s =>
      cases q with
      | zero => rfl
      | succ q => exact ih s q (by omega)

/-- phi ignores the digits of index at least n. -/
theorem phi_sTake (n : Nat) (s : List Bool) : phi n (sTake n s) = phi n s :=
  phi_congr n (sTake n s) s (fun q hq => sTake_getD n s q hq)

/-- The digits of 4 ^ (phi n (sTake n s)) in columns 1..n are the first n digits of s. -/
theorem phi_digits_take (n : Nat) (s : List Bool) (q : Nat) (hq : q < n) :
    d (q + 1) (4 ^ phi n (sTake n s)) = bit (s.getD q false) := by
  rw [phi_sTake]
  exact phi_digits n s q hq

/-! ### 2. The digit string of a class -/

/-- The low n ternary digits of x as Booleans, least significant first (a digit 2 is rendered false). -/
def bits (x : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => decide (d 0 x = 1) :: bits (x / 3) n

theorem bits_length : ∀ (n x : Nat), (bits x n).length = n := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    have hb : bits x (n + 1) = decide (d 0 x = 1) :: bits (x / 3) n := rfl
    rw [hb, List.length_cons, ih (x / 3)]

/-- Shifting down by one column: the digit q of x / 3 is the digit q + 1 of x. -/
theorem digit_shift_down (x q : Nat) : d q (x / 3) = d (q + 1) x := by
  have h := digit_shift x 0 q
  rw [show 3 ^ (0 + 1) = 3 from rfl, show 0 + 1 + q = q + 1 by omega] at h
  exact h.symm

/-- The j-th element of `bits x n` is the digit j of x, read as a Boolean. -/
theorem bits_getD : ∀ (n x j : Nat), j < n → (bits x n).getD j false = decide (d j x = 1) := by
  intro n
  induction n with
  | zero => intro x j hj; exact absurd hj (by omega)
  | succ n ih =>
    intro x j hj
    by_cases hj0 : j = 0
    · subst hj0
      rfl
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h := ih (x / 3) j (by omega)
      rw [← digit_shift_down x j]
      exact h

/-- The digit string of the class r at level n + 1: the digits of 4 ^ r in columns 1..n
(column 0 is always 1 and is not recorded), least significant first. -/
def digitsOf (r n : Nat) : List Bool := bits (4 ^ r / 3) n

/-- The digit string of a class at level n + 1 has length n. -/
theorem digitsOf_length (r n : Nat) : (digitsOf r n).length = n := bits_length n (4 ^ r / 3)

/-- The q-th element of the digit string of r is the digit of 4 ^ r in column q + 1. -/
theorem digitsOf_getD (r n j : Nat) (hj : j < n) :
    (digitsOf r n).getD j false = decide (d (j + 1) (4 ^ r) = 1) := by
  have h := bits_getD n (4 ^ r / 3) j hj
  rw [digit_shift_down (4 ^ r) j] at h
  exact h

/-- Every class below 3 ^ n that is quiet below column n + 1 is phi n applied to its digit string. -/
theorem phi_digitsOf (n : Nat) : ∀ r, r < 3 ^ n → quietN (n + 1) r → phi n (digitsOf r n) = r := by
  induction n with
  | zero =>
    intro r hr _
    rw [Nat.pow_zero, Nat.lt_one_iff] at hr
    rw [hr, phi_0]
  | succ n ih =>
    intro r hr hq
    have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    rw [hpow] at hr
    have hmod : r % 3 ^ n < 3 ^ n := Nat.mod_lt r (three_pow_pos n)
    have hdm : 3 ^ n * (r / 3 ^ n) + r % 3 ^ n = r := Nat.div_add_mod r (3 ^ n)
    have ht : r / 3 ^ n < 3 := by
      by_cases h : r / 3 ^ n < 3
      · exact h
      · exfalso
        have hge : 3 ≤ r / 3 ^ n := by omega
        have hmul : 3 ^ n * 3 ≤ 3 ^ n * (r / 3 ^ n) := Nat.mul_le_mul_left _ hge
        omega
    have hlift : r = lift n (r % 3 ^ n) (r / 3 ^ n) := by
      unfold lift
      rw [Nat.mul_comm (r / 3 ^ n) (3 ^ n)]
      omega
    -- the lower class r % 3 ^ n is quiet below column n + 1
    have hqr' : quietN (n + 1) (r % 3 ^ n) := by
      intro q hq'
      have hl := digits_lift n (r % 3 ^ n) (r / 3 ^ n) (show q ≤ n by omega)
      rw [← hlift] at hl
      rw [← hl]
      exact hq q (by omega)
    -- the lower string: the first n digits of the string of r are the string of r % 3 ^ n
    have hrec : phi n (digitsOf r (n + 1)) = r % 3 ^ n := by
      rw [phi_congr n (digitsOf r (n + 1)) (digitsOf (r % 3 ^ n) n) (by
        intro q hq'
        rw [digitsOf_getD r (n + 1) q (show q < n + 1 by omega),
          digitsOf_getD (r % 3 ^ n) n q hq']
        have hl := digits_lift n (r % 3 ^ n) (r / 3 ^ n) (show q + 1 ≤ n by omega)
        rw [← hlift] at hl
        rw [hl])]
      exact ih (r % 3 ^ n) hmod hqr'
    -- the top digit
    have hod : d (n + 1) (4 ^ r) = (d (n + 1) (4 ^ (r % 3 ^ n)) + r / 3 ^ n) % 3 := by
      have ho := odometer n (r % 3 ^ n) (r / 3 ^ n)
      rw [← hlift] at ho
      exact ho
    have hv : d (n + 1) (4 ^ r) < 3 := digit_lt _ _
    have hne : d (n + 1) (4 ^ r) ≠ 2 := hq (n + 1) (by omega)
    have hb : r / 3 ^ n = tOf (d (n + 1) (4 ^ (r % 3 ^ n))) (decide (d (n + 1) (4 ^ r) = 1)) := by
      refine tOf_uniq ht ?_
      rw [← hod, bit_of_decide hv hne]
    rw [phi_succ, hrec, digitsOf_getD r (n + 1) n (show n < n + 1 by omega), ← hb]
    exact hlift.symm

/-- THE BIJECTION. Below 3 ^ n, the classes quiet below column n + 1 are exactly the classes phi n
applied to their own digit string. -/
theorem surv_bijection (n r : Nat) (hr : r < 3 ^ n) :
    r ∈ surv (n + 1) ↔ r = phi n (digitsOf r n) := by
  constructor
  · intro h
    exact (phi_digitsOf n r hr ((surv_mem n r).mp h).2).symm
  · intro h
    rw [h]
    exact phi_mem n _

/-- Every class quiet below column n + 1 is phi n applied to a string of length n. -/
theorem phi_surv (n r : Nat) (hr : r ∈ surv (n + 1)) :
    ∃ s, s.length = n ∧ phi n s = r :=
  ⟨digitsOf r n, digitsOf_length r n,
    phi_digitsOf n r ((surv_mem n r).mp hr).1 ((surv_mem n r).mp hr).2⟩

/-- Two classes quiet below column n + 1 with the same digits in columns 0..n are equal. -/
theorem surv_digits_inj (n r r' : Nat) (hr : r ∈ surv (n + 1)) (hr' : r' ∈ surv (n + 1))
    (h : ∀ q, q < n + 1 → d q (4 ^ r) = d q (4 ^ r')) : r = r' := by
  have hr1 := (surv_mem n r).mp hr
  have hr1' := (surv_mem n r').mp hr'
  have hdeq : digitsOf r n = digitsOf r' n := by
    refine list_eq_of_getD n _ _ (digitsOf_length r n) (digitsOf_length r' n) (fun q hq => ?_)
    rw [digitsOf_getD r n q hq, digitsOf_getD r' n q hq, h (q + 1) (by omega)]
  exact (phi_digitsOf n r hr1.1 hr1.2).symm.trans
    ((congrArg (phi n) hdeq).trans (phi_digitsOf n r' hr1'.1 hr1'.2))

/-! ### 3. Receipts -/

/-- The all-false string of length n. -/
def zeros : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeros n

theorem zeros_getD (n : Nat) : ∀ q, q < n → (zeros n).getD q false = false := by
  induction n with
  | zero => intro q hq; exact absurd hq (by omega)
  | succ n ih =>
    intro q hq
    cases q with
    | zero => rfl
    | succ q => exact ih q (by omega)

theorem zeros_eq_replicate (n : Nat) : zeros n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun l => false :: l) ih

/-- The class of exponent 0 has digits 1, 0, 0, ... in columns 0, 1, 2, ..., so its string of
length n (the digits of columns 1..n) is the all-false string. -/
theorem phi_zeros (n : Nat) : phi n (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : phi n (zeros (n + 1)) = phi n (zeros n) := by
      refine phi_congr n _ _ (fun q hq => ?_)
      rw [zeros_getD (n + 1) q (by omega), zeros_getD n q hq]
    rw [phi_succ, h1, ih, zeros_getD (n + 1) n (by omega)]
    have hd : d (n + 1) (4 ^ 0) = 0 := by
      rw [Nat.pow_zero]
      exact R1A.digit_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3)
        (Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ n + 1 by omega)))
    rw [hd]
    show 0 + tOf 0 false * 3 ^ n = 0
    rw [show tOf 0 false = 0 from rfl]
    omega

/-- RECEIPT: the class of exponent 0 is parametrised by the all-false string (`phi_zero`). -/
theorem phi_zero (n : Nat) : phi n (List.replicate n false) = 0 := by
  rw [← zeros_eq_replicate n]
  exact phi_zeros n

/-- The four binary digits of r (for r < 16), least significant first. -/
def bits4 (r : Nat) : List Bool :=
  [decide (r / 1 % 2 = 1), decide (r / 2 % 2 = 1), decide (r / 4 % 2 = 1), decide (r / 8 % 2 = 1)]

/-- RECEIPT (kernel evaluation): the 16 classes below 3 ^ 4 = 81 quiet below column 5, in the order
of their digit strings: the digit string (columns 1..4) of 4 ^ (phi 4 (bits4 r)) is bits4 r. -/
theorem phi_table_4 : (List.range 16).map (fun r => phi 4 (bits4 r))
    = [0, 1, 12, 4, 36, 10, 48, 13, 27, 28, 39, 31, 63, 37, 75, 40] := by
  decide

/-- The residue below column n + 1 splits off its lowest digit: y % 3 ^ (n + 1) = d 0 y + 3 * ((y / 3) % 3 ^ n). -/
theorem mod_bottom (y n : Nat) : y % 3 ^ (n + 1) = d 0 y + 3 * ((y / 3) % 3 ^ n) := by
  have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; nring
  have hzlt : y % 3 ^ (n + 1) < 3 * 3 ^ n := by rw [← hp]; exact Nat.mod_lt _ (three_pow_pos _)
  have hdm : 3 ^ (n + 1) * (y / 3 ^ (n + 1)) + y % 3 ^ (n + 1) = y := Nat.div_add_mod y _
  have hdm' : 3 * 3 ^ n * (y / 3 ^ (n + 1)) + y % 3 ^ (n + 1) = y := by rw [← hp]; exact hdm
  have hdvd : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, hp⟩
  have hzmod : y % 3 ^ (n + 1) % 3 = y % 3 := Nat.mod_mod_of_dvd y hdvd
  have h1 : y / 3 = y % 3 ^ (n + 1) / 3 + 3 ^ n * (y / 3 ^ (n + 1)) := by
    have h3 : y / 3 = (y % 3 ^ (n + 1) + 3 * (3 ^ n * (y / 3 ^ (n + 1)))) / 3 := by
      rw [show y % 3 ^ (n + 1) + 3 * (3 ^ n * (y / 3 ^ (n + 1)))
            = 3 * 3 ^ n * (y / 3 ^ (n + 1)) + y % 3 ^ (n + 1) by nring, hdm']
    rw [h3, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  have h4 : (y / 3) % 3 ^ n = (y % 3 ^ (n + 1) / 3) % 3 ^ n := by rw [h1, Nat.add_mul_mod_self_left]
  have h5 : y % 3 ^ (n + 1) / 3 < 3 ^ n := by omega
  have h6 : 3 * (y % 3 ^ (n + 1) / 3) + y % 3 ^ (n + 1) % 3 = y % 3 ^ (n + 1) :=
    Nat.div_add_mod (y % 3 ^ (n + 1)) 3
  rw [hzmod] at h6
  rw [h4, Nat.mod_eq_of_lt h5]
  unfold d
  rw [Nat.pow_zero, Nat.div_one]
  omega

/-- The Boolean digits of a number without digit 2 in columns 0..n-1 have, as a string, the value
of the number below column n. -/
theorem bval_bits (n : Nat) : ∀ x : Nat, (∀ q, q < n → d q x ≠ 2) → bval (bits x n) = x % 3 ^ n := by
  induction n with
  | zero =>
    intro x _
    rw [Nat.pow_zero, Nat.mod_one]
    rfl
  | succ n ih =>
    intro x hx
    have hx' : ∀ q, q < n → d q (x / 3) ≠ 2 := by
      intro q hq
      rw [digit_shift_down]
      exact hx (q + 1) (by omega)
    show bval (decide (d 0 x = 1) :: bits (x / 3) n) = x % 3 ^ (n + 1)
    rw [bval, ih (x / 3) hx', mod_bottom x n, bit_of_decide (digit_lt 0 x) (hx 0 (by omega))]

/-- RECEIPT: for a class r quiet below column n + 1, the residue of 4 ^ r below column n + 1 is
1 plus three times the value of its digit string. -/
theorem pow4_mod_bval (n r : Nat) (hr : r ∈ surv (n + 1)) :
    4 ^ r % 3 ^ (n + 1) = 1 + 3 * bval (digitsOf r n) := by
  have hq := (surv_mem n r).mp hr
  have hx : ∀ q, q < n → d q (4 ^ r / 3) ≠ 2 := by
    intro q hq'
    rw [digit_shift_down]
    exact hq.2 (q + 1) (by omega)
  have h1 := bval_bits n (4 ^ r / 3) hx
  show 4 ^ r % 3 ^ (n + 1) = 1 + 3 * bval (bits (4 ^ r / 3) n)
  rw [h1, mod_bottom (4 ^ r) n, digit_zero_pow4]

/-- The digit string of the class phi n s is s itself when s has length n. -/
theorem digitsOf_phi (n : Nat) (s : List Bool) (hs : s.length = n) : digitsOf (phi n s) n = s :=
  phi_inj n (digitsOf (phi n s) n) s (digitsOf_length _ n) hs
    (phi_digitsOf n (phi n s) (phi_lt n s) ((surv_mem n (phi n s)).mp (phi_mem n s)).2)

/-- RECEIPT: for a string of length n, the residue of 4 ^ (phi n s) below column n + 1 is
1 plus three times the value of the string. -/
theorem pow4_phi_mod (n : Nat) (s : List Bool) (hs : s.length = n) :
    4 ^ phi n s % 3 ^ (n + 1) = 1 + 3 * bval s := by
  rw [pow4_mod_bval n (phi n s) (phi_mem n s), digitsOf_phi n s hs]

/-! ### 4. The finite multiplication law and adjacent ones -/

/-- The residue below column n + 1 of a number has the same digits as the number in columns 0..n. -/
theorem digit_residue (n x : Nat) (p : Nat) (hp : p ≤ n) : d p (x % 3 ^ (n + 1)) = d p x :=
  digit_eq_of_mod (k := n + 1) (p := p) (by omega) (Nat.mod_mod x (3 ^ (n + 1)))

/-- The residue below column n + 1 of a number without digit 2 in columns 0..n has no digit 2 at all
(the digits of the residue vanish above column n). -/
theorem quiet_residue (n x : Nat) (hx : ∀ q, q ≤ n → d q x ≠ 2) : R1B.quiet (x % 3 ^ (n + 1)) := by
  intro p
  by_cases hp : p ≤ n
  · rw [digit_residue n x p hp]
    exact hx p hp
  · rw [R1A.digit_zero_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt x (three_pow_pos (n + 1)))
      (R1A.three_pow_le (show n + 1 ≤ p by omega)))]
    decide

/-- THE FINITE MULTIPLICATION LAW (from R1B.digit_mul_four, applied to the residue). If 4 ^ r has no
digit 2 in columns 0..n, then for i < n the digit of 4 ^ (r + 1) = 4 * 4 ^ r in column i + 1 is the
sum of the digits of 4 ^ r in columns i and i + 1. -/
theorem digit_succ (n r : Nat) (hr : quietN (n + 1) r) (i : Nat) (hi : i < n) :
    d (i + 1) (4 ^ (r + 1)) = d (i + 1) (4 ^ r) + d i (4 ^ r) := by
  have hx : ∀ q, q ≤ n → d q (4 ^ r) ≠ 2 := fun q hq => hr q (by omega)
  have hzq : R1B.quiet (4 ^ r % 3 ^ (n + 1)) := quiet_residue n (4 ^ r) hx
  have hlaw := R1B.digit_mul_four (4 ^ r % 3 ^ (n + 1)) hzq i
  rw [digit_residue n (4 ^ r) (i + 1) (by omega), digit_residue n (4 ^ r) i (by omega)] at hlaw
  rw [← hlaw]
  have hsplit : 4 ^ (r + 1) = 4 * (4 ^ r % 3 ^ (n + 1)) + 3 ^ (n + 1) * (4 * (4 ^ r / 3 ^ (n + 1))) := by
    have hdm : 3 ^ (n + 1) * (4 ^ r / 3 ^ (n + 1)) + 4 ^ r % 3 ^ (n + 1) = 4 ^ r := Nat.div_add_mod _ _
    have hpow : 4 ^ (r + 1) = 4 * 4 ^ r := by rw [Nat.pow_succ]; nring
    calc 4 ^ (r + 1) = 4 * 4 ^ r := hpow
      _ = 4 * (3 ^ (n + 1) * (4 ^ r / 3 ^ (n + 1)) + 4 ^ r % 3 ^ (n + 1)) := by rw [hdm]
      _ = 4 * (4 ^ r % 3 ^ (n + 1)) + 3 ^ (n + 1) * (4 * (4 ^ r / 3 ^ (n + 1))) := by nring
  rw [hsplit]
  exact digit_add_multiple (4 * (4 ^ r % 3 ^ (n + 1))) (4 * (4 ^ r / 3 ^ (n + 1))) n (i + 1)
    (by omega)

/-- For a class r quiet below column n + 1: the class r + 1 is quiet below column n + 1 exactly when
the digits of 4 ^ r in columns 0..n carry no two adjacent 1s. -/
theorem quiet_succ_iff (n r : Nat) (hr : quietN (n + 1) r) :
    quietN (n + 1) (r + 1) ↔ ∀ i, i < n → ¬ (d i (4 ^ r) = 1 ∧ d (i + 1) (4 ^ r) = 1) := by
  constructor
  · intro h i hi h1
    have h2 := h (i + 1) (by omega)
    rw [digit_succ n r hr i hi, h1.1, h1.2] at h2
    omega
  · intro h q hq
    by_cases hq0 : q = 0
    · subst hq0
      rw [digit_zero_pow4]
      decide
    · obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
      rw [digit_succ n r hr i (by omega)]
      have hn := h i (by omega)
      have hl0 : d i (4 ^ r) < 3 := digit_lt _ _
      have hl1 : d (i + 1) (4 ^ r) < 3 := digit_lt _ _
      have hn0 : d i (4 ^ r) ≠ 2 := hr i (by omega)
      have hn1 : d (i + 1) (4 ^ r) ≠ 2 := hr (i + 1) (by omega)
      omega

/-- NEW LAW (with R1B). The classes r and r + 1 are both in surv (n + 1) exactly when r is in
surv (n + 1), r + 1 < 3 ^ n, and the digits of 4 ^ r in columns 0..n carry no two adjacent 1s
(column 0 is 1, so in particular the digit of column 1 is 0). -/
theorem succ_both_quiet_iff (n r : Nat) :
    r ∈ surv (n + 1) ∧ r + 1 ∈ surv (n + 1) ↔
      r ∈ surv (n + 1) ∧ r + 1 < 3 ^ n ∧
        ∀ i, i < n → ¬ (d i (4 ^ r) = 1 ∧ d (i + 1) (4 ^ r) = 1) := by
  rw [surv_mem n (r + 1)]
  constructor
  · rintro ⟨h1, h2lt, h2q⟩
    exact ⟨h1, h2lt, (quiet_succ_iff n r ((surv_mem n r).mp h1).2).mp h2q⟩
  · rintro ⟨h1, h2lt, h2⟩
    exact ⟨h1, h2lt, (quiet_succ_iff n r ((surv_mem n r).mp h1).2).mpr h2⟩

/-- String form of the new law. For every string s, the classes phi n s and phi n s + 1 are both in
surv (n + 1) exactly when phi n s + 1 < 3 ^ n, the first digit of s (column 1) is 0, and s carries
no two adjacent 1s. -/
theorem succ_both_string_iff (n : Nat) (s : List Bool) :
    phi n s ∈ surv (n + 1) ∧ phi n s + 1 ∈ surv (n + 1) ↔
      phi n s + 1 < 3 ^ n ∧ bit (s.getD 0 false) = 0 ∧
        ∀ j, j + 1 < n → ¬ (bit (s.getD j false) = 1 ∧ bit (s.getD (j + 1) false) = 1) := by
  rw [succ_both_quiet_iff]
  constructor
  · rintro ⟨-, hlt, h⟩
    by_cases hn : n = 0
    · rw [hn, Nat.pow_zero] at hlt
      omega
    · refine ⟨hlt, ?_, fun j hj => ?_⟩
      · have h0 : ¬ (d 0 (4 ^ phi n s) = 1 ∧ d (0 + 1) (4 ^ phi n s) = 1) := h 0 (by omega)
        rw [digit_zero_pow4, phi_digits n s 0 (by omega)] at h0
        have hb := bit_lt (s.getD 0 false)
        omega
      · have hj := h (j + 1) (by omega)
        rw [phi_digits n s j (by omega), phi_digits n s (j + 1) (by omega)] at hj
        exact hj
  · rintro ⟨hlt, h0, h⟩
    refine ⟨phi_mem n s, hlt, fun i hi => ?_⟩
    by_cases hi0 : i = 0
    · subst hi0
      rw [digit_zero_pow4, phi_digits n s 0 (by omega)]
      have hb := bit_lt (s.getD 0 false)
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [phi_digits n s j (by omega), phi_digits n s (j + 1) (by omega)]
      exact h j (by omega)

/-- Digit-string form of the new law: the same statement for the digit string digitsOf r n of r. -/
theorem succ_both_digits_iff (n r : Nat) :
    r ∈ surv (n + 1) ∧ r + 1 ∈ surv (n + 1) ↔
      r ∈ surv (n + 1) ∧ r + 1 < 3 ^ n ∧ bit ((digitsOf r n).getD 0 false) = 0 ∧
        ∀ j, j + 1 < n → ¬ (bit ((digitsOf r n).getD j false) = 1 ∧
          bit ((digitsOf r n).getD (j + 1) false) = 1) := by
  rw [succ_both_quiet_iff]
  constructor
  · rintro ⟨h1, hlt, h⟩
    have hq := (surv_mem n r).mp h1
    by_cases hn : n = 0
    · rw [hn, Nat.pow_zero] at hlt
      omega
    · refine ⟨h1, hlt, ?_, fun j hj => ?_⟩
      · have h0 := h 0 (by omega)
        rw [digit_zero_pow4] at h0
        rw [digitsOf_getD r n 0 (by omega),
          bit_of_decide (digit_lt (0 + 1) (4 ^ r)) (hq.2 (0 + 1) (by omega))]
        have hl := digit_lt (0 + 1) (4 ^ r)
        have hn := hq.2 (0 + 1) (by omega)
        omega
      · have hj := h (j + 1) (by omega)
        rw [digitsOf_getD r n j (by omega), digitsOf_getD r n (j + 1) (by omega),
          bit_of_decide (digit_lt (j + 1) (4 ^ r)) (hq.2 (j + 1) (by omega)),
          bit_of_decide (digit_lt (j + 1 + 1) (4 ^ r)) (hq.2 (j + 1 + 1) (by omega))]
        exact hj
  · rintro ⟨h1, hlt, h0, h⟩
    have hq := (surv_mem n r).mp h1
    refine ⟨h1, hlt, fun i hi => ?_⟩
    by_cases hi0 : i = 0
    · subst hi0
      rw [digit_zero_pow4]
      rw [digitsOf_getD r n 0 (by omega),
        bit_of_decide (digit_lt (0 + 1) (4 ^ r)) (hq.2 (0 + 1) (by omega))] at h0
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj := h j (by omega)
      rw [digitsOf_getD r n j (by omega), digitsOf_getD r n (j + 1) (by omega),
        bit_of_decide (digit_lt (j + 1) (4 ^ r)) (hq.2 (j + 1) (by omega)),
        bit_of_decide (digit_lt (j + 1 + 1) (4 ^ r)) (hq.2 (j + 1 + 1) (by omega))] at hj
      exact hj

/-! ### Audit: axioms of the main theorems -/

#print axioms bval_lt
#print axioms tOf_lt
#print axioms tOf_spec
#print axioms tOf_uniq
#print axioms phi_lt
#print axioms phi_mem
#print axioms phi_digits
#print axioms phi_digits_take
#print axioms phi_congr
#print axioms phi_inj
#print axioms phi_digitsOf
#print axioms surv_bijection
#print axioms phi_surv
#print axioms surv_digits_inj
#print axioms phi_zero
#print axioms phi_table_4
#print axioms pow4_mod_bval
#print axioms pow4_phi_mod
#print axioms digit_succ
#print axioms quiet_succ_iff
#print axioms succ_both_quiet_iff
#print axioms succ_both_string_iff
#print axioms succ_both_digits_iff

end R4B
