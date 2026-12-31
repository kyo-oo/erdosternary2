import r4b_phi

/-!
r5a_tiling.lean — SELECTOR ROUND r5a — THE DIVISION LAW IN RUN FORM, THE TILING LAW AND THE FIBONACCI
COUNT OF CONSECUTIVE SURVIVORS (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `r4b_phi`, hence `spine`, `quiet_tree`, `r1a_roof`, `r1b_runs`).
No placeholders, no new axioms, no kernel-bypass tactics, no options. The kernel evaluates closed
constants only (the base cases of the Fibonacci counts).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`R1B.quiet x` : no ternary digit of x equals 2.
`surv (n + 1)` : the classes below 3 ^ n whose power of 4 has no digit 2 in columns 0..n (`surv_mem`).
`R4B.bits x k` : the digits of x in columns 0..k-1 as Booleans (a digit 2 is rendered false).
`R4B.digitsOf r n = R4B.bits (4 ^ r / 3) n` : the digits of 4 ^ r in columns 1..n.

THE STATE AUTOMATON. `OK z w` reads a Boolean string w from the left, starting in the state z: a
digit 0 maps z to -z, a digit 1 maps z to 1 - z; every state entering a digit and the final state
must be 0 or 1. This is the alternating state `alt` of R1B read on the string (Part 1). Two string
predicates describe the automaton (Part 2):
  `Tiling w`  : w is a concatenation of the blocks 0 and 11;
  `TilPref w` : w is a prefix of such a concatenation: a tiling, or a tiling followed by one digit 1
                whose block 11 is cut off by the end of the window (`tilpref_iff`).
`OK 0 w ↔ TilPref w`. With one more digit 0 at the end (the digits of a number x below 3 ^ k in
columns 0..k end with the digit 0 of column k) this is `Tiling w`: every maximal run of 1s of w has
even length (Part 4).

Contents.
  Part 0 — rendered digits.
  Part 1 — `altr` (the alternating states on the rendered digits) and the bridge `ok_iff_altr`.
  Part 2 — `Tiling`, `TilPref`, `Pend`, `OK 0 w ↔ TilPref w` (`ok_zero_one`), `tilpref_snoc_false`,
           `tilpref_iff`.
  Part 3 — the finite division law: for x = 4 · y with no digit 2 in columns 0..n, the digits of y
           in columns 0..n avoid 2 exactly when `OK 0 (bits x (n + 1))` (`window_ok_iff`,
           `window_tilpref_iff`, `window_tiling_iff`).
  Part 4 — `runsOf`, `even_runs_iff_tiling`, and the run form `div_four_run_iff` of the division
           law for a quiet x, equivalent to `R1B.div_four_iff` (`run_iff_alt`).
  Part 5 — `fib`, `strings`, the counts of tilings and of prefixes of tilings.
  Part 6 — the predecessor law `pred_both_quiet_iff`, its string form `pred_string_iff`, the count
           `count_pred_survivors`, the successor law in the same string form (`succ_pred_symmetry`,
           `succ_both_tilpref_iff`) and the count `count_succ_survivors`.

Refuted forms (exact arithmetic: `../scripts/r5a_check.py`; smallest counterexamples).
  (a) "x = 4 · y, y quiet ↔ every maximal run of 1s of x has even length" without the hypothesis
      `quiet x`: false at x = 8 = 22₃, y = 2 (x has no run of 1s at all, y is loud).
  (b) "K - 1 ∈ surv (n + 1) ↔ the digits of 4 ^ K in columns 0..n tile" (a complete tiling instead
      of a prefix): false at n = 2, K = 4: 4 ^ 4 = 100111₃ has the digits 1, 1, 1 in columns 0..2,
      3 is in surv 3, and [1, 1, 1] is not a tiling (it is a tiling with one pending 1). Correct:
      `TilPref (true :: digitsOf K n)` (`pred_both_quiet_iff`).
  (c) "K - 1 ∈ surv (n + 1) ↔ the digits of 4 ^ K in columns 0..n+1 tile": false at n = 2, K = 4
      (digits 1, 1, 1, 0 in columns 0..3, not a tiling; 3 ∈ surv 3).
  (d) "the string of 4 ^ 0 = 1 is [1, 0, 0, …] and tiles trivially": [1, 0, 0, …] is neither a
      tiling nor a prefix of one (`tiling_true_false`, `tilpref_true_false`). The string of exponent
      0 in the sense of R4B (columns 1..n) is the all-false string and does tile; column 0 is
      always 1 and belongs to the division law.
  (e) `0 < phi n s ∧ phi n s - 1 ∈ surv (n + 1) ↔ TilPref (true :: s)` without `1 ≤ n`: false at
      n = 0, s = [] (phi 0 [] = 0 has no predecessor; TilPref [true] holds).
  (f) `((surv (n + 1)).filter (fun r => decide (0 < r ∧ r - 1 ∈ surv (n + 1)))).length = fib (n + 1)`
      for every n: false at n = 0 (surv 1 = [0], the filtered list is empty, 0 ≠ fib 1). True for
      every n ≥ 1 (`count_pred_survivors`); the Fibonacci index at level n + 1 is n + 1, not n + 2.
-/

namespace R5A

/-! ### Part 0 — rendered digits -/

/-- A digit below 3 is rendered as a Boolean by `decide (· = 1)`; its value `bit` is the digit
modulo 2 (a digit 2 is rendered like 0). -/
theorem bit_decide_mod (a : Nat) (ha : a < 3) : R4B.bit (decide (a = 1)) = a % 2 := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl | rfl | rfl
  · rfl
  · rfl
  · rfl

/-! ### Part 1 — the alternating states on the rendered digits -/

/-- The alternating states of the rendered digits of x started at the state z:
altr z x 0 = z, altr z x (k + 1) = (d k x % 2) - altr z x k. -/
def altr (z : Int) (x : Nat) : Nat → Int
  | 0 => z
  | k + 1 => ((d k x % 2 : Nat) : Int) - altr z x k

/-- Reading the first digit of x is reading the whole string of x / 3 started one step later. -/
theorem altr_shift : ∀ (k : Nat) (z : Int) (x : Nat),
    altr z x (k + 1) = altr (((d 0 x % 2 : Nat) : Int) - z) (x / 3) k := by
  intro k
  induction k with
  | zero => intro z x; rfl
  | succ k ih =>
    intro z x
    show ((d (k + 1) x % 2 : Nat) : Int) - altr z x (k + 1)
      = altr (((d 0 x % 2 : Nat) : Int) - z) (x / 3) (k + 1)
    rw [ih z x, show d (k + 1) x % 2 = d k (x / 3) % 2 from by rw [R4B.digit_shift_down x k]]
    rfl

/-- The states of the rendered digits are the states `alt` of R1B below every digit 2. -/
theorem altr_zero_eq_alt : ∀ (i x : Nat), (∀ j, j < i → d j x ≠ 2) → altr 0 x i = R1B.alt x i := by
  intro i
  induction i with
  | zero => intro x _; rfl
  | succ i ih =>
    intro x hq
    have hi : altr 0 x i = R1B.alt x i := ih x (fun j hj => hq j (by omega))
    have hd : d i x % 2 = d i x := by
      have h := hq i (by omega)
      have hlt := R1B.digit_lt i x
      omega
    show ((d i x % 2 : Nat) : Int) - altr 0 x i = (d i x : Int) - R1B.alt x i
    rw [hd, hi]

/-- The state automaton on a Boolean string: in state z, a digit b leads to the state bit b - z; the
state entering every digit and the final state must be 0 or 1. -/
def OK : Int → List Bool → Prop
  | z, [] => z = 0 ∨ z = 1
  | z, b :: w => (z = 0 ∨ z = 1) ∧ OK (((R4B.bit b : Nat) : Int) - z) w

/-- The empty string is accepted from the state z exactly when z is 0 or 1. -/
theorem OK_nil (z : Int) : OK z [] ↔ (z = 0 ∨ z = 1) := Iff.rfl

/-- Reading a digit b from the state z: the state must be 0 or 1 and the rest is read from bit b - z. -/
theorem OK_cons (z : Int) (b : Bool) (w : List Bool) :
    OK z (b :: w) ↔ ((z = 0 ∨ z = 1) ∧ OK (((R4B.bit b : Nat) : Int) - z) w) := Iff.rfl

/-- A state outside {0, 1} fails immediately. -/
theorem ok_bad : ∀ (w : List Bool) (z : Int), z ≠ 0 → z ≠ 1 → ¬ OK z w := by
  intro w
  induction w with
  | nil =>
    intro z h0 h1 h
    rw [OK_nil] at h
    omega
  | cons _b _w _ih =>
    intro z h0 h1 h
    rw [OK_cons] at h
    exact absurd h.1 (by omega)

/-- THE BRIDGE. The automaton accepts the rendered digits of x from the state z exactly when all
the states altr z x 0, ..., altr z x k are 0 or 1. No hypothesis on the digits of x. -/
theorem ok_iff_altr : ∀ (k x : Nat) (z : Int),
    (OK z (R4B.bits x k) ↔ ∀ i, i ≤ k → altr z x i = 0 ∨ altr z x i = 1) := by
  intro k
  induction k with
  | zero =>
    intro x z
    constructor
    · intro h i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact h
    · intro h
      exact h 0 (by omega)
  | succ k ih =>
    intro x z
    have hrec : R4B.bits x (k + 1) = decide (d 0 x = 1) :: R4B.bits (x / 3) k := rfl
    have hb : R4B.bit (decide (d 0 x = 1)) = d 0 x % 2 := bit_decide_mod _ (R1B.digit_lt 0 x)
    rw [hrec, OK_cons, hb]
    constructor
    · intro h i hi
      by_cases hi0 : i = 0
      · subst hi0
        exact h.1
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [altr_shift i z x]
        exact (ih (x / 3) _).mp h.2 i (by omega)
    · intro h
      refine ⟨h 0 (by omega), ?_⟩
      apply (ih (x / 3) _).mpr
      intro i hi
      rw [← altr_shift i z x]
      exact h (i + 1) (by omega)

/-! ### Part 2 — tilings -/

/-- Tiling by the blocks 0 and 11, as a decision procedure: a string is a tiling when it is empty, or
starts with 0 followed by a tiling, or starts with 11 followed by a tiling. -/
def tiling : List Bool → Bool
  | [] => true
  | false :: s => tiling s
  | true :: true :: s => tiling s
  | true :: false :: _ => false
  | [true] => false

/-- The digit string w is a concatenation of blocks 0 and 11. -/
def Tiling (w : List Bool) : Prop := tiling w = true

/-- Prefix of a tiling, as a decision procedure: as `tiling`, but a final lone 1 is allowed (the
second half of its block lies beyond the end of the string). -/
def tilpref : List Bool → Bool
  | [] => true
  | false :: s => tilpref s
  | true :: true :: s => tilpref s
  | true :: false :: _ => false
  | [true] => true

/-- The digit string w is a prefix of a concatenation of blocks 0 and 11. -/
def TilPref (w : List Bool) : Prop := tilpref w = true

/-- The pending condition: the string is empty, or starts with a digit 1 (the block 11 can be completed). -/
def Pend (w : List Bool) : Prop := w = [] ∨ ∃ w', w = true :: w' ∧ TilPref w'

/-- The defining equations of `tiling`: a block 0 or a block 11 can be stripped off the front; the
pattern 10 cannot start a tiling; the single digit 1 is not a tiling. -/
theorem tiling_false_cons (s : List Bool) : tiling (false :: s) = tiling s := rfl
theorem tiling_true_true_cons (s : List Bool) : tiling (true :: true :: s) = tiling s := rfl
theorem tiling_true_false_cons (s : List Bool) : tiling (true :: false :: s) = false := rfl
theorem tiling_singleton_true : tiling [true] = false := rfl

/-- The defining equations of `tilpref`: as for `tiling`, except that the single digit 1 is a prefix
of a tiling. -/
theorem tilpref_false_cons (s : List Bool) : tilpref (false :: s) = tilpref s := rfl
theorem tilpref_true_true_cons (s : List Bool) : tilpref (true :: true :: s) = tilpref s := rfl
theorem tilpref_true_false_cons (s : List Bool) : tilpref (true :: false :: s) = false := rfl

/-- A string starting with 0 tiles exactly when the rest tiles. -/
theorem tiling_false_iff (s : List Bool) : Tiling (false :: s) ↔ Tiling s := by
  unfold Tiling; rw [tiling_false_cons]
/-- A string starting with 11 tiles exactly when the rest tiles. -/
theorem tiling_true_true_iff (s : List Bool) : Tiling (true :: true :: s) ↔ Tiling s := by
  unfold Tiling; rw [tiling_true_true_cons]
/-- A string starting with 10 does not tile. -/
theorem tiling_true_false (s : List Bool) : ¬ Tiling (true :: false :: s) := by
  intro h
  have h' : tiling (true :: false :: s) = true := h
  rw [tiling_true_false_cons] at h'
  exact Bool.noConfusion h'
/-- The single digit 1 does not tile. -/
theorem tiling_singleton_true_not : ¬ Tiling [true] := by
  intro h
  have h' : tiling [true] = true := h
  rw [tiling_singleton_true] at h'
  exact Bool.noConfusion h'

/-- A string starting with 0 is a prefix of a tiling exactly when the rest is. -/
theorem tilpref_false_iff (s : List Bool) : TilPref (false :: s) ↔ TilPref s := by
  unfold TilPref; rw [tilpref_false_cons]
/-- A string starting with 11 is a prefix of a tiling exactly when the rest is. -/
theorem tilpref_true_true_iff (s : List Bool) : TilPref (true :: true :: s) ↔ TilPref s := by
  unfold TilPref; rw [tilpref_true_true_cons]
/-- A string starting with 10 is not a prefix of a tiling. -/
theorem tilpref_true_false (s : List Bool) : ¬ TilPref (true :: false :: s) := by
  intro h
  have h' : tilpref (true :: false :: s) = true := h
  rw [tilpref_true_false_cons] at h'
  exact Bool.noConfusion h'

/-- A string starting with 0 is never pending. -/
theorem pend_false (w : List Bool) : ¬ Pend (false :: w) := by
  intro h
  unfold Pend at h
  rcases h with h | ⟨u, hu, _⟩
  · simp at h
  · injection hu with h1 _
    exact Bool.noConfusion h1

/-- A string starting with 1 is pending exactly when the rest is a prefix of a tiling. -/
theorem pend_true (w : List Bool) : Pend (true :: w) ↔ TilPref w := by
  constructor
  · intro h
    unfold Pend at h
    rcases h with h | ⟨u, hu, huT⟩
    · simp at h
    · injection hu with _ hu
      subst hu
      exact huT
  · intro h
    exact Or.inr ⟨w, rfl, h⟩

/-- A string starting with 1 is a prefix of a tiling exactly when the rest is pending. -/
theorem tilpref_true_cons (w : List Bool) : TilPref (true :: w) ↔ Pend w := by
  cases w with
  | nil =>
    constructor
    · intro _; exact Or.inl rfl
    · intro _; exact rfl
  | cons b w' =>
    cases b with
    | false =>
      constructor
      · intro h
        have h' : tilpref (true :: false :: w') = true := h
        rw [tilpref_true_false_cons] at h'
        exact Bool.noConfusion h'
      · intro h
        exact (pend_false w' h).elim
    | true =>
      constructor
      · intro h
        have h' : tilpref (true :: true :: w') = true := h
        rw [tilpref_true_true_cons] at h'
        exact Or.inr ⟨w', rfl, h'⟩
      · intro h
        unfold Pend at h
        rcases h with h | ⟨u, hu, huT⟩
        · simp at h
        · injection hu with _ hu
          subst hu
          show tilpref (true :: true :: w') = true
          rw [tilpref_true_true_cons]
          exact huT

/-- THE STRING FORM OF THE AUTOMATON. From state 0 the automaton accepts exactly the prefixes of
tilings; from state 1 it accepts exactly the pending strings. -/
theorem ok_zero_one : ∀ (w : List Bool), (OK 0 w ↔ TilPref w) ∧ (OK 1 w ↔ Pend w) := by
  intro w
  induction w with
  | nil =>
    constructor
    · constructor
      · intro _; exact rfl
      · intro _; exact Or.inl rfl
    · constructor
      · intro _; exact Or.inl rfl
      · intro _; exact Or.inr rfl
  | cons b w ih =>
    -- the four states reached after reading one digit, as explicit rewrites to the literals 0, 1 and
    -- -1 (the state `↑(bit false) - 1` is not accepted in place of `-1` by unification)
    have e0 : (((0 : Nat) : Int)) - (0 : Int) = 0 := by omega
    have e1 : (((0 : Nat) : Int)) - (1 : Int) = -1 := by omega
    have e2 : (((1 : Nat) : Int)) - (0 : Int) = 1 := by omega
    have e3 : (((1 : Nat) : Int)) - (1 : Int) = 0 := by omega
    cases b with
    | false =>
      rw [OK_cons, OK_cons, R4B.bit_false, e0, e1]
      constructor
      · constructor
        · intro h
          exact (tilpref_false_iff w).mpr (ih.1.mp h.2)
        · intro h
          exact ⟨Or.inl rfl, ih.1.mpr ((tilpref_false_iff w).mp h)⟩
      · constructor
        · intro h
          exact (ok_bad w (-1) (by omega) (by omega) h.2).elim
        · intro h
          exact (pend_false w h).elim
    | true =>
      rw [OK_cons, OK_cons, R4B.bit_true, e2, e3]
      constructor
      · constructor
        · intro h
          exact (tilpref_true_cons w).mpr (ih.2.mp h.2)
        · intro h
          exact ⟨Or.inl rfl, ih.2.mpr ((tilpref_true_cons w).mp h)⟩
      · constructor
        · intro h
          exact (pend_true w).mpr (ih.1.mp h.2)
        · intro h
          exact ⟨Or.inr rfl, ih.1.mpr ((pend_true w).mp h)⟩

/-- Strong induction on the length of a Boolean string, with a length bound as the induction fuel. -/
theorem list_strong_aux {p : List Bool → Prop} (h : ∀ w, (∀ v, v.length < w.length → p v) → p w) :
    ∀ (n : Nat) (w : List Bool), w.length ≤ n → p w := by
  intro n
  induction n with
  | zero =>
    intro w hw
    exact h w (fun v hv => absurd hv (by omega))
  | succ n ih =>
    intro w hw
    exact h w (fun v hv => ih v (by omega))

/-- Strong induction on the length of a Boolean string. -/
theorem list_strong {p : List Bool → Prop} (h : ∀ w, (∀ v, v.length < w.length → p v) → p w) :
    ∀ (w : List Bool), p w :=
  fun w => list_strong_aux h w.length w (Nat.le_refl _)

/-- A prefix of a tiling followed by a digit 0 is a tiling. -/
theorem tilpref_snoc_false : ∀ (w : List Bool), TilPref (w ++ [false]) ↔ Tiling w := by
  apply list_strong
  intro w ih
  cases w with
  | nil => exact Iff.rfl
  | cons b w' =>
    cases b with
    | false =>
      rw [List.cons_append, tilpref_false_iff, tiling_false_iff]
      have hl : (false :: w').length = w'.length + 1 := rfl
      exact ih w' (by omega)
    | true =>
      cases w' with
      | nil => exact Iff.rfl
      | cons b' w'' =>
        cases b' with
        | false => exact Iff.rfl
        | true =>
          rw [List.cons_append, List.cons_append, tilpref_true_true_iff, tiling_true_true_iff]
          have hl : (true :: true :: w'').length = w''.length + 2 := rfl
          exact ih w'' (by omega)

/-- A string is a prefix of a tiling exactly when it is a tiling, or becomes one when a single digit
1 is appended (the pending 1 completes its block 11). -/
theorem tilpref_iff : ∀ (w : List Bool), TilPref w ↔ (Tiling w ∨ Tiling (w ++ [true])) := by
  apply list_strong
  intro w ih
  cases w with
  | nil =>
    constructor
    · intro _; exact Or.inl rfl
    · intro _; exact rfl
  | cons b w' =>
    cases b with
    | false =>
      rw [List.cons_append, tiling_false_iff, tiling_false_iff, tilpref_false_iff]
      have hl : (false :: w').length = w'.length + 1 := rfl
      exact ih w' (by omega)
    | true =>
      cases w' with
      | nil =>
        constructor
        · intro _; exact Or.inr rfl
        · intro h
          rcases h with h | h
          · exact (tiling_singleton_true_not h).elim
          · exact rfl
      | cons b' w'' =>
        cases b' with
        | false =>
          constructor
          · intro h; exact (tilpref_true_false w'' h).elim
          · intro h
            rcases h with h | h
            · exact (tiling_true_false w'' h).elim
            · exact (tiling_true_false (w'' ++ [true]) h).elim
        | true =>
          rw [List.cons_append, List.cons_append, tiling_true_true_iff, tiling_true_true_iff,
            tilpref_true_true_iff]
          have hl : (true :: true :: w'').length = w''.length + 2 := rfl
          exact ih w'' (by omega)

/-! ### Part 3 — the finite division law -/

/-- FINITE FORM OF `R1B.alt_digits`. If the states alt x 0, ..., alt x (n + 1) of x = 4 · y are 0 or
1, then the digits of y in columns 0..n are not 2. -/
theorem digits_of_states (x y n : Nat) (hx : x = 4 * y)
    (h : ∀ i, i ≤ n + 1 → R1B.alt x i = 0 ∨ R1B.alt x i = 1) : ∀ p, p ≤ n → d p y ≠ 2 := by
  intro p hp
  obtain ⟨W, _, hd, hw⟩ := R1B.state_residue x y p hx (fun j hj => h j (by omega))
  have ha := h (p + 1) (by omega)
  have hmod : ((W % 3 : Nat) : Int) = ((W : Nat) : Int) % 3 := Int.natCast_emod W 3
  rw [hd]
  omega

/-- FINITE FORM OF THE CONTRAPOSITIVE OF `R1B.alt_bad_loud`. If the digits of y = x / 4 are not 2 in
columns 0..n, then the states alt x 0, ..., alt x (n + 1) are 0 or 1. -/
theorem states_of_digits (x y n : Nat) (hx : x = 4 * y) (hy : ∀ p, p ≤ n → d p y ≠ 2) :
    ∀ i, i ≤ n + 1 → R1B.alt x i = 0 ∨ R1B.alt x i = 1 := by
  have key : ∀ i, i ≤ n + 1 → ∀ j, j ≤ i → R1B.alt x j = 0 ∨ R1B.alt x j = 1 := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact Or.inl rfl
    | succ i ih =>
      intro hi j hj
      by_cases hji : j = i + 1
      · subst hji
        by_cases hs : R1B.alt x (i + 1) = 0 ∨ R1B.alt x (i + 1) = 1
        · exact hs
        · exfalso
          have h0 : R1B.alt x (i + 1) ≠ 0 := fun hc => hs (Or.inl hc)
          have h1 : R1B.alt x (i + 1) ≠ 1 := fun hc => hs (Or.inr hc)
          exact hy i (by omega) (R1B.alt_bad_loud x y hx i (ih (by omega)) h0 h1)
      · exact ih (by omega) j (by omega)
  intro i hi
  exact key i hi i (Nat.le_refl i)

/-- THE FINITE DIVISION LAW (automaton form). For x = 4 · y whose digits in columns 0..n are not 2:
the digits of y in columns 0..n avoid the digit 2 exactly when the automaton accepts the rendered
digits of x in columns 0..n. -/
theorem window_ok_iff (x y n : Nat) (hx : x = 4 * y) (hxq : ∀ i, i ≤ n → d i x ≠ 2) :
    (∀ p, p ≤ n → d p y ≠ 2) ↔ OK 0 (R4B.bits x (n + 1)) := by
  rw [ok_iff_altr (n + 1) x 0]
  have halt : ∀ i, i ≤ n + 1 → altr 0 x i = R1B.alt x i := fun i hi =>
    altr_zero_eq_alt i x (fun j hj => hxq j (by omega))
  constructor
  · intro h i hi
    rw [halt i hi]
    exact states_of_digits x y n hx h i hi
  · intro h p hp
    refine digits_of_states x y n hx ?_ p hp
    intro i hi
    rw [← halt i hi]
    exact h i hi

/-- THE FINITE DIVISION LAW (string form). For x = 4 · y whose digits in columns 0..n are not 2:
the digits of y in columns 0..n avoid the digit 2 exactly when the rendered digits of x in columns
0..n are a prefix of a tiling by 0 and 11. -/
theorem window_tilpref_iff (x y n : Nat) (hx : x = 4 * y) (hxq : ∀ i, i ≤ n → d i x ≠ 2) :
    (∀ p, p ≤ n → d p y ≠ 2) ↔ TilPref (R4B.bits x (n + 1)) := by
  rw [window_ok_iff x y n hx hxq, (ok_zero_one _).1]

/-- The rendered digits of x in columns 0..k are the digit of column 0 followed by the rendered
digits of x / 3 in columns 0..k-1. -/
theorem bits_succ (x k : Nat) : R4B.bits x (k + 1) = decide (d 0 x = 1) :: R4B.bits (x / 3) k := rfl

/-- The rendered digits of x in columns 0..k are the digits in columns 0..k-1 followed by column k. -/
theorem bits_snoc (x k : Nat) : R4B.bits x (k + 1) = R4B.bits x k ++ [decide (d k x = 1)] := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    show decide (d 0 x = 1) :: R4B.bits (x / 3) (k + 1)
      = (decide (d 0 x = 1) :: R4B.bits (x / 3) k) ++ [decide (d (k + 1) x = 1)]
    rw [ih (x / 3), List.cons_append, R4B.digit_shift_down x k]

/-- THE FINITE DIVISION LAW (tiling form). For x = 4 · y whose digits in columns 0..n are not 2 and
whose digit in column n is 0: the digits of y in columns 0..n avoid the digit 2 exactly when the
digits of x in columns 0..n-1 tile by 0 and 11. -/
theorem window_tiling_iff (x y n : Nat) (hx : x = 4 * y) (hxq : ∀ i, i ≤ n → d i x ≠ 2)
    (hxn : d n x = 0) : (∀ p, p ≤ n → d p y ≠ 2) ↔ Tiling (R4B.bits x n) := by
  rw [window_tilpref_iff x y n hx hxq, bits_snoc, hxn,
    show decide ((0 : Nat) = 1) = false from rfl, tilpref_snoc_false]

/-! ### Part 4 — maximal runs of 1s -/

/-- The lengths of the maximal blocks of digits 1 of a Boolean string, with a pending block of c
digits 1 in front of the string. -/
def runsFrom : Nat → List Bool → List Nat
  | 0, [] => []
  | c + 1, [] => [c + 1]
  | 0, false :: t => runsFrom 0 t
  | 0, true :: t => runsFrom 1 t
  | c + 1, false :: t => (c + 1) :: runsFrom 0 t
  | c + 1, true :: t => runsFrom (c + 2) t

/-- The lengths of the maximal blocks of digits 1 of a list of digits (the digits other than 1
separate the blocks). -/
def runsOf (l : List Nat) : List Nat := runsFrom 0 (l.map (fun a => decide (a = 1)))

/-- Every entry of the list is even. -/
def AllEven (l : List Nat) : Prop := ∀ r, r ∈ l → r % 2 = 0

/-- The defining equations of `runsFrom`: without a pending block, a digit 0 changes nothing and a
digit 1 opens a block; a pending block of c + 1 digits 1 is closed by a digit 0 (it is recorded) and
extended by a digit 1; at the end of the string a pending block is recorded. -/
theorem runsFrom_zero_nil : runsFrom 0 [] = [] := rfl
theorem runsFrom_succ_nil (c : Nat) : runsFrom (c + 1) [] = [c + 1] := rfl
theorem runsFrom_zero_false (t : List Bool) : runsFrom 0 (false :: t) = runsFrom 0 t := rfl
theorem runsFrom_zero_true (t : List Bool) : runsFrom 0 (true :: t) = runsFrom 1 t := rfl
theorem runsFrom_succ_false (c : Nat) (t : List Bool) :
    runsFrom (c + 1) (false :: t) = (c + 1) :: runsFrom 0 t := rfl
theorem runsFrom_succ_true (c : Nat) (t : List Bool) :
    runsFrom (c + 1) (true :: t) = runsFrom (c + 2) t := rfl

/-- The empty list of blocks satisfies the parity condition. -/
theorem allEven_nil : AllEven [] := fun r hr => absurd hr (by simp)

/-- A list of blocks satisfies the parity condition exactly when its first entry is even and the rest
satisfies it. -/
theorem allEven_cons (a : Nat) (l : List Nat) : AllEven (a :: l) ↔ (a % 2 = 0 ∧ AllEven l) := by
  constructor
  · intro h
    exact ⟨h a List.mem_cons_self, fun r hr => h r (List.mem_cons_of_mem _ hr)⟩
  · intro h r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact h.2 r hr

/-- A single block satisfies the parity condition exactly when its length is even. -/
theorem allEven_singleton (a : Nat) : AllEven [a] ↔ a % 2 = 0 := by
  constructor
  · intro h; exact h a (List.mem_singleton.mpr rfl)
  · intro h r hr
    rcases List.mem_singleton.mp hr with rfl
    exact h

/-- Two pending blocks of the same parity give the same parity condition on the whole list of blocks. -/
theorem runs_invariant : ∀ (l : List Bool) (c c' : Nat), c % 2 = c' % 2 →
    (AllEven (runsFrom c l) ↔ AllEven (runsFrom c' l)) := by
  intro l
  induction l with
  | nil =>
    intro c c' h2
    cases c with
    | zero =>
      cases c' with
      | zero => exact Iff.rfl
      | succ c' =>
        rw [runsFrom_zero_nil, runsFrom_succ_nil, allEven_singleton]
        constructor
        · intro h; omega
        · intro h; exact allEven_nil
    | succ c =>
      cases c' with
      | zero =>
        rw [runsFrom_succ_nil, runsFrom_zero_nil, allEven_singleton]
        constructor
        · intro h; exact allEven_nil
        · intro h; omega
      | succ c' =>
        rw [runsFrom_succ_nil, runsFrom_succ_nil, allEven_singleton, allEven_singleton]
        constructor <;> intro h <;> omega
  | cons b t ih =>
    intro c c' h2
    cases c with
    | zero =>
      cases c' with
      | zero =>
        cases b with
        | false => exact Iff.rfl
        | true => exact ih 1 1 (by omega)
      | succ c' =>
        cases b with
        | false =>
          rw [runsFrom_zero_false, runsFrom_succ_false, allEven_cons]
          constructor
          · intro h; exact ⟨by omega, h⟩
          · intro h; exact h.2
        | true => exact ih 1 (c' + 2) (by omega)
    | succ c =>
      cases c' with
      | zero =>
        cases b with
        | false =>
          rw [runsFrom_succ_false, runsFrom_zero_false, allEven_cons]
          constructor
          · intro h; exact h.2
          · intro h; exact ⟨by omega, h⟩
        | true => exact ih (c + 2) 1 (by omega)
      | succ c' =>
        cases b with
        | false =>
          rw [runsFrom_succ_false, runsFrom_succ_false, allEven_cons, allEven_cons]
          constructor <;> intro h <;> exact ⟨by omega, h.2⟩
        | true => exact ih (c + 2) (c' + 2) (by omega)

/-- THE RUN FORM OF TILING (with a length bound as the induction fuel). -/
theorem even_runs_iff_tiling_aux : ∀ (n : Nat) (w : List Bool), w.length ≤ n →
    (Tiling w ↔ AllEven (runsFrom 0 w)) := by
  intro n
  induction n with
  | zero =>
    intro w hw
    cases w with
    | nil =>
      constructor
      · intro _; exact allEven_nil
      · intro _; exact rfl
    | cons b w => exact absurd hw (by simp)
  | succ n ih =>
    intro w hw
    cases w with
    | nil =>
      constructor
      · intro _; exact allEven_nil
      · intro _; exact rfl
    | cons b w =>
      cases b with
      | false =>
        have hl : (false :: w).length = w.length + 1 := rfl
        rw [tiling_false_iff, runsFrom_zero_false]
        exact ih w (by omega)
      | true =>
        cases w with
        | nil =>
          constructor
          · intro h; exact (tiling_singleton_true_not h).elim
          · intro h
            have h' : AllEven [1] := h
            have h1 := (allEven_singleton 1).mp h'
            omega
        | cons b' w' =>
          cases b' with
          | false =>
            constructor
            · intro h; exact (tiling_true_false w' h).elim
            · intro h
              have h' : AllEven (1 :: runsFrom 0 w') := h
              have h1 := (allEven_cons 1 (runsFrom 0 w')).mp h'
              omega
          | true =>
            have hl : (true :: true :: w').length = w'.length + 2 := rfl
            have hr : AllEven (runsFrom 0 (true :: true :: w')) ↔ AllEven (runsFrom 0 w') := by
              show AllEven (runsFrom 2 w') ↔ AllEven (runsFrom 0 w')
              exact runs_invariant w' 2 0 (by omega)
            rw [tiling_true_true_iff, hr]
            exact ih w' (by omega)

/-- THE RUN FORM OF TILING. A Boolean string is a tiling by the blocks 0 and 11 exactly when every
maximal block of its digits 1 has even length. -/
theorem even_runs_iff_tiling (w : List Bool) : Tiling w ↔ AllEven (runsFrom 0 w) :=
  even_runs_iff_tiling_aux w.length w (Nat.le_refl _)

/-- The ternary digits of x in columns 0..k-1, least significant first. -/
def digs (x : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => d 0 x :: digs (x / 3) k

/-- The digits of x in columns 0..k are the digit of column 0 followed by the digits of x / 3 in
columns 0..k-1. -/
theorem digs_succ (x k : Nat) : digs x (k + 1) = d 0 x :: digs (x / 3) k := rfl

/-- Rendering the digits of x in columns 0..k-1 gives the Boolean string `bits x k` of R4B. -/
theorem digs_map_bits : ∀ (k x : Nat), (digs x k).map (fun a => decide (a = 1)) = R4B.bits x k := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [digs_succ, List.map_cons, bits_succ, ih (x / 3)]

/-- The maximal blocks of digits 1 of the digit list of x are the blocks of its rendered digits. -/
theorem runsOf_digs (x k : Nat) : runsOf (digs x k) = runsFrom 0 (R4B.bits x k) := by
  show runsFrom 0 ((digs x k).map (fun a => decide (a = 1))) = runsFrom 0 (R4B.bits x k)
  exact congrArg (runsFrom 0) (digs_map_bits k x)

/-- THE DIVISION LAW IN TILING FORM. For a quiet x = 4 · y below 3 ^ k: y is quiet exactly when the
digits of x in columns 0..k-1 (which are all the digits of x) tile by the blocks 0 and 11. -/
theorem div_four_tiling_iff (x y k : Nat) (hq : R1B.quiet x) (hx : x = 4 * y) (hk : x < 3 ^ k) :
    R1B.quiet y ↔ Tiling (R4B.bits x k) := by
  have hxn : d k x = 0 := R1A.digit_zero_of_lt hk
  have hxq : ∀ i, i ≤ k → d i x ≠ 2 := fun i _ => hq i
  have hy_lt : y < 3 ^ k := by
    have : y ≤ x := by omega
    omega
  have hwin := window_tiling_iff x y k hx hxq hxn
  constructor
  · intro h
    exact hwin.mp (fun p _ => h p)
  · intro h p
    by_cases hp : p < k
    · exact (hwin.mpr h) p (by omega)
    · rw [R1A.digits_above_of_lt hy_lt (show k ≤ p by omega)]
      exact (by decide : (0 : Nat) ≠ 2)

/-- THE DIVISION LAW IN RUN FORM. For a quiet x = 4 · y below 3 ^ k: y is quiet exactly when every
maximal run of 1s in the digits of x has even length (the runs of the digit list in columns 0..k-1,
which are all the digits of x, since the digits of x at and above column k vanish). -/
theorem div_four_run_iff (x y k : Nat) (hq : R1B.quiet x) (hx : x = 4 * y) (hk : x < 3 ^ k) :
    R1B.quiet y ↔ ∀ r, r ∈ runsOf (digs x k) → r % 2 = 0 := by
  rw [div_four_tiling_iff x y k hq hx hk, even_runs_iff_tiling, runsOf_digs]
  exact Iff.rfl

/-- The run form is the alternating-state form of `R1B.div_four_iff`: for a quiet x = 4 · y below
3 ^ k the run condition on the digits of x is equivalent to the condition on the alternating states
of x. -/
theorem run_iff_alt (x y k : Nat) (hq : R1B.quiet x) (hx : x = 4 * y) (hk : x < 3 ^ k) :
    (∀ r, r ∈ runsOf (digs x k) → r % 2 = 0) ↔ ∀ j, R1B.alt x j = 0 ∨ R1B.alt x j = 1 := by
  rw [← div_four_run_iff x y k hq hx hk, R1B.div_four_iff x y hx]

/-! ### Part 5 — Fibonacci numbers and the enumeration of the binary strings -/

/-- The Fibonacci numbers: fib 0 = 0, fib 1 = 1, fib (n + 2) = fib (n + 1) + fib n. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- The recursion of the Fibonacci numbers. -/
theorem fib_succ_succ (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl

/-- All binary strings of length n, in an explicit list (a string of length n + 1 is 0 or 1 followed
by a string of length n). -/
def strings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (strings n).map (fun s => false :: s) ++ (strings n).map (fun s => true :: s)

/-- The strings of length n + 1 are 0 followed by a string of length n, then 1 followed by a string
of length n. -/
theorem strings_succ (n : Nat) :
    strings (n + 1) = (strings n).map (fun s => false :: s) ++ (strings n).map (fun s => true :: s) := rfl

/-- Every string of the list `strings n` has length n. -/
theorem strings_length : ∀ (n : Nat) (s : List Bool), s ∈ strings n → s.length = n := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rcases List.mem_singleton.mp hs with rfl
    rfl
  | succ n ih =>
    intro s hs
    rw [strings_succ] at hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      show t.length + 1 = n + 1
      rw [ih t ht]
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      show t.length + 1 = n + 1
      rw [ih t ht]

/-- Every Boolean string of length n is in the list `strings n`. -/
theorem mem_strings : ∀ (n : Nat) (s : List Bool), s.length = n → s ∈ strings n := by
  intro n
  induction n with
  | zero =>
    intro s hs
    cases s with
    | nil => exact List.mem_singleton.mpr rfl
    | cons b s => exact absurd hs (by simp)
  | succ n ih =>
    intro s hs
    cases s with
    | nil => exact absurd hs (by simp)
    | cons b s =>
      rw [strings_succ]
      have hl : s.length = n := by
        have : (b :: s).length = s.length + 1 := rfl
        omega
      cases b with
      | false => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨s, ih s hl, rfl⟩))
      | true => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨s, ih s hl, rfl⟩))

/-- The list `strings n` has no duplicates. -/
theorem strings_nodup : ∀ n : Nat, (strings n).Nodup := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [strings_succ, List.nodup_append]
    refine ⟨nodup_map_of_inj _ _ ih (fun a _ b _ h => (List.cons.inj h).2),
      nodup_map_of_inj _ _ ih (fun a _ b _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb hab
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s', _, rfl⟩ := List.mem_map.mp hb
    injection hab with h1 _
    exact Bool.noConfusion h1

/-- Length of a filter over an appended list. -/
theorem filter_append_length {α : Type} (p : α → Bool) : ∀ (l₁ l₂ : List α),
    ((l₁ ++ l₂).filter p).length = (l₁.filter p).length + (l₂.filter p).length := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂
    show (l₂.filter p).length = 0 + (l₂.filter p).length
    omega
  | cons a l₁ ih =>
    intro l₂
    rw [List.cons_append, List.filter_cons, List.filter_cons]
    by_cases hp : p a = true
    · rw [if_pos hp, if_pos hp, List.length_cons, List.length_cons, ih l₂]
      omega
    · rw [if_neg hp, if_neg hp, ih l₂]

/-- Length of a filter over a mapped list, in terms of a filter of the original list. -/
theorem filter_map_length {α β : Type} (l : List α) (f : α → β) (p : β → Bool) (q : α → Bool)
    (h : ∀ a, q a = p (f a)) : ((l.map f).filter p).length = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, h a]
    by_cases hp : p (f a) = true
    · rw [if_pos hp, if_pos hp, List.length_cons, List.length_cons, ih]
    · rw [if_neg hp, if_neg hp, ih]

/-- A filter by a predicate that is everywhere false is empty. -/
theorem filter_const_false_length {α : Type} (q : α → Bool) (h : ∀ a, q a = false) :
    ∀ (l : List α), (l.filter q).length = 0 := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hn : ¬ (q a = true) := by rw [h a]; decide
    rw [List.filter_cons, if_neg hn, ih]

/-- The strings of length n + 1 filtered by p: the strings of length n filtered by "p on 0 :: s"
plus the strings of length n filtered by "p on 1 :: s". -/
theorem filter_strings_succ (p qf qt : List Bool → Bool) (hf : ∀ s, qf s = p (false :: s))
    (ht : ∀ s, qt s = p (true :: s)) (n : Nat) :
    ((strings (n + 1)).filter p).length = ((strings n).filter qf).length + ((strings n).filter qt).length := by
  rw [strings_succ, filter_append_length p,
    filter_map_length (strings n) (fun s => false :: s) p qf hf,
    filter_map_length (strings n) (fun s => true :: s) p qt ht]

/-- The recursion of the count of tilings: a tiling of length n + 2 is 0 followed by a tiling of
length n + 1, or 11 followed by a tiling of length n. -/
theorem count_tiling_rec (n : Nat) :
    ((strings (n + 1 + 1)).filter tiling).length =
      ((strings (n + 1)).filter tiling).length + ((strings n).filter tiling).length := by
  rw [filter_strings_succ tiling tiling (fun s => tiling (true :: s))
      (fun s => (tiling_false_cons s).symm) (fun s => rfl) (n + 1),
    filter_strings_succ (fun s => tiling (true :: s)) (fun s => tiling (true :: false :: s))
      (fun s => tiling (true :: true :: s)) (fun s => rfl) (fun s => rfl) n]
  have h0 : ((strings n).filter (fun s => tiling (true :: false :: s))).length = 0 :=
    filter_const_false_length _ (fun a => tiling_true_false_cons a) _
  have ht : (fun s => tiling (true :: true :: s)) = tiling := funext (fun s => tiling_true_true_cons s)
  rw [h0, ht, Nat.zero_add]

/-- The two counts of tilings, for the lengths n and n + 1, at once (the induction form of
`count_tilings`). -/
theorem count_tilings_aux (n : Nat) :
    ((strings n).filter tiling).length = fib (n + 1) ∧
      ((strings (n + 1)).filter tiling).length = fib (n + 2) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show ((strings (n + 1 + 1)).filter tiling).length = fib (n + 2) + fib (n + 1)
    rw [count_tiling_rec n, ih.1, ih.2]

/-- THE COUNT OF TILINGS. The binary strings of length n that are concatenations of the blocks 0
and 11 are fib (n + 1) many. -/
theorem count_tilings (n : Nat) : ((strings n).filter tiling).length = fib (n + 1) :=
  (count_tilings_aux n).1

/-- The recursion of the count of the prefixes of tilings. -/
theorem count_tilpref_rec (n : Nat) :
    ((strings (n + 1 + 1)).filter tilpref).length =
      ((strings (n + 1)).filter tilpref).length + ((strings n).filter tilpref).length := by
  rw [filter_strings_succ tilpref tilpref (fun s => tilpref (true :: s))
      (fun s => (tilpref_false_cons s).symm) (fun s => rfl) (n + 1),
    filter_strings_succ (fun s => tilpref (true :: s)) (fun s => tilpref (true :: false :: s))
      (fun s => tilpref (true :: true :: s)) (fun s => rfl) (fun s => rfl) n]
  have h0 : ((strings n).filter (fun s => tilpref (true :: false :: s))).length = 0 :=
    filter_const_false_length _ (fun a => tilpref_true_false_cons a) _
  have ht : (fun s => tilpref (true :: true :: s)) = tilpref := funext (fun s => tilpref_true_true_cons s)
  rw [h0, ht, Nat.zero_add]

/-- The two counts of the prefixes of tilings, for the lengths n and n + 1, at once (the induction
form of `count_tilpref`). -/
theorem count_tilpref_aux (n : Nat) :
    ((strings n).filter tilpref).length = fib (n + 2) ∧
      ((strings (n + 1)).filter tilpref).length = fib (n + 3) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show ((strings (n + 1 + 1)).filter tilpref).length = fib (n + 3) + fib (n + 2)
    rw [count_tilpref_rec n, ih.1, ih.2]

/-- THE COUNT OF THE PREFIXES OF TILINGS. The binary strings of length n that are prefixes of
concatenations of the blocks 0 and 11 are fib (n + 2) many. -/
theorem count_tilpref (n : Nat) : ((strings n).filter tilpref).length = fib (n + 2) :=
  (count_tilpref_aux n).1

/-- THE COUNT OF THE PREDECESSOR STRINGS. The strings s of length n + 1 whose extension 1 :: s is a
prefix of a tiling are fib (n + 2) many. -/
theorem count_pred_strings (n : Nat) :
    ((strings (n + 1)).filter (fun s => tilpref (true :: s))).length = fib (n + 2) := by
  rw [filter_strings_succ (fun s => tilpref (true :: s)) (fun s => tilpref (true :: false :: s)) tilpref
      (fun s => rfl) (fun s => (tilpref_true_true_cons s).symm) n]
  have h0 : ((strings n).filter (fun s => tilpref (true :: false :: s))).length = 0 :=
    filter_const_false_length _ (fun a => tilpref_true_false_cons a) _
  rw [h0, Nat.zero_add, count_tilpref n]

/-! ### Part 6 — consecutive survivors -/

/-- The rendered digits of 4 ^ K in columns 0..n are the digit 1 of column 0 followed by the digit
string of K (the digits of columns 1..n). -/
theorem bits_pow4_succ (K n : Nat) : R4B.bits (4 ^ K) (n + 1) = true :: R4B.digitsOf K n := by
  have h1 : decide (((1 : Nat)) = 1) = true := rfl
  show decide (d 0 (4 ^ K) = 1) :: R4B.bits (4 ^ K / 3) n = true :: R4B.bits (4 ^ K / 3) n
  rw [digit_zero_pow4, h1]

/-- THE PREDECESSOR LAW. For a class K of level n + 1 with K ≥ 1: K - 1 is a member of level n + 1
exactly when the digits of 4 ^ K in columns 0..n, read as a string, are a prefix of a tiling by 0
and 11 (column 0 carries the digit 1, so the string starts with 11). -/
theorem pred_both_quiet_iff (n K : Nat) (hK : K ∈ surv (n + 1)) (hpos : 0 < K) :
    (K - 1 ∈ surv (n + 1)) ↔ TilPref (true :: R4B.digitsOf K n) := by
  have hKm := (surv_mem n K).mp hK
  have hxp : 4 ^ K = 4 * 4 ^ (K - 1) := by
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hxq : ∀ i, i ≤ n → d i (4 ^ K) ≠ 2 := fun i hi => hKm.2 i (by omega)
  have hlt : K - 1 < 3 ^ n := by omega
  rw [← bits_pow4_succ K n]
  constructor
  · intro h
    apply (window_tilpref_iff (4 ^ K) (4 ^ (K - 1)) n hxp hxq).mp
    intro p hp
    exact ((surv_mem n (K - 1)).mp h).2 p (by omega)
  · intro h
    refine (surv_mem n (K - 1)).mpr ⟨hlt, fun q hq => ?_⟩
    exact ((window_tilpref_iff (4 ^ K) (4 ^ (K - 1)) n hxp hxq).mpr h) q (by omega)

/-- The all-false string of length n has length n. -/
theorem zeros_length : ∀ n : Nat, (R4B.zeros n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (R4B.zeros n).length + 1 = n + 1
    rw [ih]

/-- THE PREDECESSOR LAW IN STRING FORM. For a string s of length n ≥ 1: phi n s has a predecessor
in level n + 1 exactly when 1 :: s is a prefix of a tiling. -/
theorem pred_string_iff (n : Nat) (hn : 1 ≤ n) (s : List Bool) (hs : s.length = n) :
    (0 < R4B.phi n s ∧ R4B.phi n s - 1 ∈ surv (n + 1)) ↔ TilPref (true :: s) := by
  by_cases hpos : 0 < R4B.phi n s
  · have h1 := pred_both_quiet_iff n (R4B.phi n s) (R4B.phi_mem n s) hpos
    rw [R4B.digitsOf_phi n s hs] at h1
    constructor
    · intro h
      exact h1.mp h.2
    · intro h
      exact ⟨hpos, h1.mpr h⟩
  · have h0 : R4B.phi n s = 0 := by omega
    have hs0 : s = R4B.zeros n := by
      refine R4B.phi_inj n s (R4B.zeros n) hs (zeros_length n) ?_
      rw [h0, R4B.phi_zeros n]
    subst hs0
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : ¬ TilPref (true :: R4B.zeros (m + 1)) := by
      show ¬ (tilpref (true :: false :: R4B.zeros m) = true)
      rw [tilpref_true_false_cons]
      exact fun h => Bool.noConfusion h
    constructor
    · rintro ⟨h, _⟩
      exact absurd h (by omega)
    · intro h
      exact (h1 h).elim

/-- THE COUNT OF THE CLASSES WHOSE PREDECESSOR SURVIVES. At level n + 2 the classes K with K ≥ 1 and
K - 1 in the level are fib (n + 2) many (one Fibonacci number below the size 2 ^ (n + 1) of the level). -/
theorem count_pred_survivors (n : Nat) :
    ((surv (n + 2)).filter (fun r => decide (0 < r ∧ r - 1 ∈ surv (n + 2)))).length = fib (n + 2) := by
  have key : (((strings (n + 1)).filter (fun s => tilpref (true :: s))).map (R4B.phi (n + 1))).length =
      ((surv (n + 2)).filter (fun r => decide (0 < r ∧ r - 1 ∈ surv (n + 2)))).length := by
    apply length_eq_of_mem
    · apply nodup_map_of_inj
      · exact nodup_filter _ _ (strings_nodup (n + 1))
      · intro a ha b hb h
        exact R4B.phi_inj (n + 1) a b (strings_length (n + 1) a (List.mem_filter.mp ha).1)
          (strings_length (n + 1) b (List.mem_filter.mp hb).1) h
    · exact nodup_filter _ _ (surv_nodup (n + 1))
    · intro x
      constructor
      · intro hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        have hs1 := (List.mem_filter.mp hs).1
        have htil := (List.mem_filter.mp hs).2
        have h := (pred_string_iff (n + 1) (by omega) s (strings_length (n + 1) s hs1)).mpr htil
        exact List.mem_filter.mpr ⟨R4B.phi_mem (n + 1) s, decide_eq_true_iff.mpr ⟨h.1, h.2⟩⟩
      · intro hx
        have hx1 := (List.mem_filter.mp hx).1
        obtain ⟨hpos, hpred⟩ := decide_eq_true_iff.mp (List.mem_filter.mp hx).2
        refine List.mem_map.mpr ⟨R4B.digitsOf x (n + 1),
          List.mem_filter.mpr ⟨mem_strings (n + 1) _ (R4B.digitsOf_length x (n + 1)),
            (pred_both_quiet_iff (n + 1) x hx1 hpos).mp hpred⟩,
          ((R4B.surv_bijection (n + 1) x ((surv_mem (n + 1) x).mp hx1).1).mp hx1).symm⟩
  exact key.symm.trans ((List.length_map _).trans (count_pred_strings n))

/-- THE COUNT OF THE CLASSES WHOSE SUCCESSOR SURVIVES: the same Fibonacci number. r and r + 1 are
both members of level n + 2 for fib (n + 2) classes r. -/
theorem count_succ_survivors (n : Nat) :
    ((surv (n + 2)).filter (fun r => decide (r + 1 ∈ surv (n + 2)))).length = fib (n + 2) := by
  have key : (((surv (n + 2)).filter (fun r => decide (r + 1 ∈ surv (n + 2)))).map (fun r => r + 1)).length =
      ((surv (n + 2)).filter (fun r => decide (0 < r ∧ r - 1 ∈ surv (n + 2)))).length := by
    apply length_eq_of_mem
    · apply nodup_map_of_inj
      · exact nodup_filter _ _ (surv_nodup (n + 1))
      · intro a _ b _ h; omega
    · exact nodup_filter _ _ (surv_nodup (n + 1))
    · intro x
      constructor
      · intro hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        have hr1 : r ∈ surv (n + 2) := (List.mem_filter.mp hr).1
        have hr2 : r + 1 ∈ surv (n + 2) := decide_eq_true_iff.mp (List.mem_filter.mp hr).2
        have h3 : r + 1 - 1 ∈ surv (n + 2) := by rw [Nat.add_sub_cancel]; exact hr1
        exact List.mem_filter.mpr ⟨hr2, decide_eq_true_iff.mpr ⟨by omega, h3⟩⟩
      · intro hx
        have hx1 := (List.mem_filter.mp hx).1
        obtain ⟨hpos, hp⟩ := decide_eq_true_iff.mp (List.mem_filter.mp hx).2
        have he : x - 1 + 1 = x := by omega
        have hsucc : decide (x - 1 + 1 ∈ surv (n + 2)) = true :=
          decide_eq_true_iff.mpr (by rw [he]; exact hx1)
        exact List.mem_map.mpr ⟨x - 1, List.mem_filter.mpr ⟨hp, hsucc⟩, he⟩
  exact ((List.length_map _).symm.trans key).trans (count_pred_survivors n)

/-- For a class r of level n + 1, the states of 4 ^ (r + 1) up to n + 1 are the digits of 4 ^ r as
long as 4 ^ r has no two adjacent digits 1 in columns 0..i. -/
theorem altr_succ_digit (n r : Nat) (hr : quietN (n + 1) r) :
    ∀ i, i ≤ n → (∀ j, j < i → ¬ (d j (4 ^ r) = 1 ∧ d (j + 1) (4 ^ r) = 1)) →
      altr 0 (4 ^ (r + 1)) (i + 1) = (d i (4 ^ r) : Int) := by
  intro i
  induction i with
  | zero =>
    intro _ _
    show ((d 0 (4 ^ (r + 1)) % 2 : Nat) : Int) - altr 0 (4 ^ (r + 1)) 0 = (d 0 (4 ^ r) : Int)
    rw [digit_zero_pow4, digit_zero_pow4]
    show (((1 % 2 : Nat) : Int)) - ((0 : Int)) = (((1 : Nat) : Int))
    omega
  | succ i ih =>
    intro hi hnoadj
    show ((d (i + 1) (4 ^ (r + 1)) % 2 : Nat) : Int) - altr 0 (4 ^ (r + 1)) (i + 1)
      = (d (i + 1) (4 ^ r) : Int)
    rw [ih (by omega) (fun j hj => hnoadj j (by omega)), R4B.digit_succ n r hr i (by omega)]
    have ha : d (i + 1) (4 ^ r) < 3 := R1B.digit_lt _ _
    have hb : d i (4 ^ r) < 3 := R1B.digit_lt _ _
    have hna : d (i + 1) (4 ^ r) ≠ 2 := hr (i + 1) (by omega)
    have hnb : d i (4 ^ r) ≠ 2 := hr i (by omega)
    have hna' : ¬ (d i (4 ^ r) = 1 ∧ d (i + 1) (4 ^ r) = 1) := hnoadj i (by omega)
    omega

/-- The first adjacent pair of digits 1 of 4 ^ r makes the state i + 2 of 4 ^ (r + 1) equal to -1. -/
theorem altr_succ_bad (n r : Nat) (hr : quietN (n + 1) r) (i : Nat) (hi : i < n)
    (hnoadj : ∀ j, j < i → ¬ (d j (4 ^ r) = 1 ∧ d (j + 1) (4 ^ r) = 1))
    (hadj : d i (4 ^ r) = 1 ∧ d (i + 1) (4 ^ r) = 1) :
    altr 0 (4 ^ (r + 1)) (i + 2) = -1 := by
  have h1 : altr 0 (4 ^ (r + 1)) (i + 1) = (d i (4 ^ r) : Int) :=
    altr_succ_digit n r hr i (by omega) hnoadj
  show ((d (i + 1) (4 ^ (r + 1)) % 2 : Nat) : Int) - altr 0 (4 ^ (r + 1)) (i + 1) = -1
  rw [h1, R4B.digit_succ n r hr i hi, hadj.1, hadj.2]
  show ((((1 + 1) % 2 : Nat) : Int)) - (((1 : Nat) : Int)) = (-1 : Int)
  omega

/-- THE SUCCESSOR LAW IN AUTOMATON FORM. For a class r of level n + 1: the automaton accepts the
rendered digits of 4 ^ (r + 1) in columns 0..n exactly when the digits of 4 ^ r in columns 0..n carry
no two adjacent digits 1 — the condition of `R4B.succ_both_quiet_iff`. -/
theorem succ_ok_iff (n r : Nat) (hr : r ∈ surv (n + 1)) :
    OK 0 (R4B.bits (4 ^ (r + 1)) (n + 1)) ↔
      (∀ i, i < n → ¬ (d i (4 ^ r) = 1 ∧ d (i + 1) (4 ^ r) = 1)) := by
  have hq := (surv_mem n r).mp hr
  have hrec : quietN (n + 1) r := hq.2
  rw [ok_iff_altr (n + 1) (4 ^ (r + 1)) 0]
  constructor
  · intro hall
    have H' : ∀ i, ∀ j, j ≤ i → j < n → ¬ (d j (4 ^ r) = 1 ∧ d (j + 1) (4 ^ r) = 1) := by
      intro i
      induction i with
      | zero =>
        intro j hj hn hadj
        have hb := altr_succ_bad n r hrec j hn (fun j' hj' => absurd hj' (by omega)) hadj
        have hg := hall (j + 2) (by omega)
        omega
      | succ i ih =>
        intro j hj hn hadj
        by_cases hji : j ≤ i
        · exact ih j hji hn hadj
        · have hj1 : j = i + 1 := by omega
          subst hj1
          have hb := altr_succ_bad n r hrec (i + 1) hn
            (fun j' hj' => ih j' (by omega) (by omega)) hadj
          have hg := hall (i + 1 + 2) (by omega)
          omega
    intro i hi
    exact H' i i (Nat.le_refl i) hi
  · intro h k hk
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl rfl
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [altr_succ_digit n r hrec j (by omega) (fun j' hj' => h j' (by omega))]
      have hd := hrec j (by omega)
      have hlt := R1B.digit_lt j (4 ^ r)
      omega

/-- SUCC_PRED_SYMMETRY (string form). For a class r of level n + 1 with r + 1 < 3 ^ n: r + 1 is a
member of the level exactly when the digits of 4 ^ (r + 1) in columns 0..n are a prefix of a tiling
— the same string condition that `pred_both_quiet_iff` attaches to K = r + 1. The successor law of
R4B (no two adjacent 1s in the digits of 4 ^ r) and the predecessor law of this file read the same
digits of 4 ^ (r + 1). -/
theorem succ_pred_symmetry (n r : Nat) (hr : r ∈ surv (n + 1)) (hlt : r + 1 < 3 ^ n) :
    (r + 1 ∈ surv (n + 1)) ↔ TilPref (true :: R4B.digitsOf (r + 1) n) := by
  rw [← bits_pow4_succ (r + 1) n, ← (ok_zero_one _).1, succ_ok_iff n r hr]
  constructor
  · intro h
    exact ((R4B.succ_both_quiet_iff n r).mp ⟨hr, h⟩).2.2
  · intro h
    exact ((R4B.succ_both_quiet_iff n r).mpr ⟨hr, hlt, h⟩).2

/-- THE TWO LAWS ON ONE STRING. r and r + 1 are both members of level n + 1 exactly when r is a
member, r + 1 < 3 ^ n, and the digits of 4 ^ (r + 1) in columns 0..n are a prefix of a tiling; by
`R4B.succ_both_quiet_iff` this is also: the digit string of r starts with 0 and carries no two
adjacent 1s. -/
theorem succ_both_tilpref_iff (n r : Nat) :
    (r ∈ surv (n + 1) ∧ r + 1 ∈ surv (n + 1)) ↔
      (r ∈ surv (n + 1) ∧ r + 1 < 3 ^ n ∧ TilPref (true :: R4B.digitsOf (r + 1) n)) := by
  constructor
  · intro ⟨h1, h2⟩
    have hl := ((surv_mem n (r + 1)).mp h2).1
    exact ⟨h1, hl, (succ_pred_symmetry n r h1 hl).mp h2⟩
  · intro ⟨h1, hlt, hp⟩
    exact ⟨h1, (succ_pred_symmetry n r h1 hlt).mpr hp⟩

/-- THE LEVEL OF THE PREDECESSOR LAW AT LEVEL n + 1 (n ≥ 1). At level n + 1 the classes K with
K ≥ 1 and K - 1 in the level are fib (n + 1) many; at level 1 (n = 0) there is none. -/
theorem count_pred_survivors_level (n : Nat) (hn : 1 ≤ n) :
    ((surv (n + 1)).filter (fun r => decide (0 < r ∧ r - 1 ∈ surv (n + 1)))).length = fib (n + 1) := by
  have h : n - 1 + 2 = n + 1 := by omega
  rw [← h]
  exact count_pred_survivors (n - 1)

/-! ### Audit: axioms of the main theorems -/

#print axioms bit_decide_mod
#print axioms altr_shift
#print axioms altr_zero_eq_alt
#print axioms ok_bad
#print axioms ok_iff_altr
#print axioms ok_zero_one
#print axioms tilpref_snoc_false
#print axioms tilpref_iff
#print axioms digits_of_states
#print axioms states_of_digits
#print axioms window_ok_iff
#print axioms window_tilpref_iff
#print axioms window_tiling_iff
#print axioms runs_invariant
#print axioms even_runs_iff_tiling
#print axioms div_four_tiling_iff
#print axioms div_four_run_iff
#print axioms run_iff_alt
#print axioms strings_length
#print axioms mem_strings
#print axioms strings_nodup
#print axioms filter_strings_succ
#print axioms count_tilings
#print axioms count_tilpref
#print axioms count_pred_strings
#print axioms pred_both_quiet_iff
#print axioms pred_string_iff
#print axioms count_pred_survivors
#print axioms count_succ_survivors
#print axioms altr_succ_digit
#print axioms altr_succ_bad
#print axioms succ_ok_iff
#print axioms succ_pred_symmetry
#print axioms succ_both_tilpref_iff
#print axioms count_pred_survivors_level

end R5A
