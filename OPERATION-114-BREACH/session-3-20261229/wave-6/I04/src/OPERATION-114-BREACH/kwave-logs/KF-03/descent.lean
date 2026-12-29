import Init

/-!
# KF-03 — THE DESCENT LEMMA (KA-11 P2) + TERMINAL CERTIFICATE, Lean 4

Campaign: OPERATION 114 / K-WAVE, seat KF-03.  This file formalizes and **fully
machine-checks** (Lean 4 core, NO Mathlib, NO `sorry`) the descent lemma of
KA-11 §1.1 (P2) / §3.3 LINK 5, together with its eleven-string terminal
certificate and the KC-07 power-of-2 shift reduction.

## Statement (KA-11 P2, exact)
If `n = 2^w` is a NON-QUIET member of `F_ε` (`ε ∈ {0,1}`), then either
  (a) the target already fails: `∃ u ≥ 5, 4^u` is quiet, or
  (b) some `4^v` with `v ∉ {0,1,4}` is a non-quiet `F_ε`-core (a primitive).

## Ingredient ledger (charter: "the core definition, ODD-2, the mod-8 lemma,
and 11 explicit strings"; see the report's audit for the two documented
strengthenings: the odd-w kill is proved by the one-trit mod-3 digit-0
argument (the charter's own Task-2 argument), and ODD-2's mod-9 form is
included as a proved-but-unused companion; the strings `4^15`, `4^16` are
certified-but-unused rows of the membership table, exactly as in KA-11 A5/A6).

## Compile: `lean descent.lean` (Lean 4.37.1, pure Init).  No axioms beyond
propext/Classical.choice/Quot.sound (see `#print axioms` at the end).
-/

/-! ## Section 0 — Definitions (frozen per brief) -/

/-- Ternary digit: `d p Y = (Y / 3^p) % 3` (`p = 0` = units trit). -/
def d (p Y : Nat) : Nat := (Y / 3 ^ p) % 3

/-- `Quiet X`: every ternary digit of `X` lies in `{0,1}`. -/
def Quiet (X : Nat) : Prop := ∀ p, d p X ≤ 1

/-- `NonQuiet n`: `n` has a ternary digit 2 (the charter's `nonquiet`). -/
def NonQuiet (n : Nat) : Prop := ¬ Quiet n

/-- `MemF σ n`: σ-face membership (the charter's `member`), `σ ∈ {0,1}`:
    `F₀ = {n : n³ quiet}`, `F₁ = {n : 4n³ quiet}`. -/
def MemF (σ n : Nat) : Prop := Quiet (4 ^ σ * n ^ 3)

/-- Brief-frozen `F-member`: either face. -/
def FMem (n : Nat) : Prop := MemF 0 n ∨ MemF 1 n

/-- Core (primitive), same-face reading of KA-11 P2 ("an F-member not of the form
    `c'·(3^j+1)`, `j ≥ 1`, with `c'` an F-member of the same face").  The frozen
    brief definition is face-agnostic; KA-11 notes both readings carry the descent
    unchanged (see report audit). -/
def Core (σ n : Nat) : Prop :=
  MemF σ n ∧ ∀ (j c' : Nat), 1 ≤ j → n = c' * (3 ^ j + 1) → ¬ MemF σ c'

/-- The descent conclusion: (a) the target fails, or (b) a non-quiet pow2 primitive. -/
def DescendConclusion (ε : Nat) : Prop :=
  (∃ u : Nat, 5 ≤ u ∧ Quiet (4 ^ u))
  ∨ (∃ v : Nat, v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 4 ∧ NonQuiet (4 ^ v) ∧ Core ε (4 ^ v))

/-! ## Section 1 — Digit machinery and the TERMINAL CERTIFICATE (kernel-`decide`) -/

/-- Boolean check of positions `0..k-1`. -/
def quietUpTo (k X : Nat) : Bool := (List.range k).all (fun p => decide ((X / 3 ^ p) % 3 ≤ 1))

theorem digit_zero (X : Nat) : d 0 X = X % 3 := by
  unfold d; rw [Nat.pow_zero, Nat.div_one]

theorem digit_beyond (X : Nat) {k p : Nat} (hk : X < 3 ^ k) (hkp : k ≤ p) : d p X = 0 := by
  have h1 : X / 3 ^ p = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hkp))
  unfold d; rw [h1, Nat.zero_mod]

theorem quiet_of_quietUpTo {X k : Nat} (hX : X < 3 ^ k) (h : quietUpTo k X = true) : Quiet X := by
  have hall : ∀ p, p < k → (X / 3 ^ p) % 3 ≤ 1 := by
    intro p hp
    have hb := (List.all_eq_true.mp h) p (List.mem_range.mpr hp)
    simpa using hb
  intro p
  rcases Nat.lt_or_ge p k with hp | hp
  · exact hall p hp
  · have h0 := digit_beyond X hX hp
    have : d p X ≤ 1 := by rw [h0]; exact Nat.zero_le 1
    exact this

/-- All numerals below are `< 3^21 = 10460353203 > 4^16 = 2^32`, so a uniform
    bound `k = 21` certifies every string and every membership row. -/
theorem quiet_dec (X : Nat) (hX : X < 3 ^ 21) (h : quietUpTo 21 X = true) : Quiet X :=
  quiet_of_quietUpTo hX h

theorem nonquiet_of_digit2 (X : Nat) (p : Nat) (h : (X / 3 ^ p) % 3 = 2) : NonQuiet X := by
  intro hq
  have h1 : d p X ≤ 1 := hq p
  have h2 : d p X = 2 := h
  omega

/-- **The eleven strings.**  `4^m` for `m ∈ {0,1,2,3,4,6,7,12,13,15,16}`,
    quiet exactly for `m ∈ {0,1,4}`:
    `1 = 1₃`, `4 = 11₃`, `16 = 121₃`, `64 = 2101₃`, `256 = 100111₃`,
    `4096 = 12121201₃`, `16384 = 211110211₃`,
    `4^12 = 1011120101000101₃`, `4^13 = 11200021111001111₃`,
    `4^15 = 2202211102201212201₃`, `4^16 = 102002022201221111211₃`. -/
theorem quiet_4pow_0 : Quiet (4 ^ 0) := quiet_dec _ (by decide) (by decide)
theorem quiet_4pow_1 : Quiet (4 ^ 1) := quiet_dec _ (by decide) (by decide)
theorem quiet_4pow_4 : Quiet (4 ^ 4) := quiet_dec _ (by decide) (by decide)
theorem nq_4pow_2 : NonQuiet (4 ^ 2) := nonquiet_of_digit2 _ 1 (by decide)
theorem nq_4pow_3 : NonQuiet (4 ^ 3) := nonquiet_of_digit2 _ 3 (by decide)
theorem nq_4pow_6 : NonQuiet (4 ^ 6) := nonquiet_of_digit2 _ 2 (by decide)
theorem nq_4pow_7 : NonQuiet (4 ^ 7) := nonquiet_of_digit2 _ 2 (by decide)
theorem nq_4pow_12 : NonQuiet (4 ^ 12) := nonquiet_of_digit2 _ 10 (by decide)
theorem nq_4pow_13 : NonQuiet (4 ^ 13) := nonquiet_of_digit2 _ 10 (by decide)
theorem nq_4pow_15 : NonQuiet (4 ^ 15) := nonquiet_of_digit2 _ 2 (by decide)
theorem nq_4pow_16 : NonQuiet (4 ^ 16) := nonquiet_of_digit2 _ 2 (by decide)

/-- **The membership table** `{1,2,4,16,256,1024} × {F0,F1}`:
    `F0 ∩ table = {1}`, `F1 ∩ table = {1,4}` (KA-11 A4/A5). -/
theorem memF0_one : MemF 0 1 := quiet_dec _ (by decide) (by decide)          -- 1
theorem memF1_one : MemF 1 1 := quiet_dec _ (by decide) (by decide)          -- 4
theorem memF1_four : MemF 1 4 := quiet_dec _ (by decide) (by decide)         -- 4·4³ = 256
theorem not_memF0_two : ¬ MemF 0 2 := nonquiet_of_digit2 _ 0 (by decide)     -- 8 = 22₃
theorem not_memF1_two : ¬ MemF 1 2 := nonquiet_of_digit2 _ 0 (by decide)     -- 32 = 1012₃
theorem not_memF0_four : ¬ MemF 0 4 := nonquiet_of_digit2 _ 3 (by decide)    -- 64 = 2101₃
theorem not_memF0_16 : ¬ MemF 0 16 := nonquiet_of_digit2 _ 2 (by decide)     -- 16³ = 4⁶
theorem not_memF1_16 : ¬ MemF 1 16 := nonquiet_of_digit2 _ 2 (by decide)     -- 4·16³ = 4⁷
theorem not_memF0_256 : ¬ MemF 0 256 := nonquiet_of_digit2 _ 10 (by decide)  -- 256³ = 4¹²
theorem not_memF1_256 : ¬ MemF 1 256 := nonquiet_of_digit2 _ 10 (by decide) -- 4·256³ = 4¹³
theorem not_memF0_1024 : ¬ MemF 0 1024 := nonquiet_of_digit2 _ 2 (by decide)  -- 1024³ = 4¹⁵
theorem not_memF1_1024 : ¬ MemF 1 1024 := nonquiet_of_digit2 _ 2 (by decide)  -- 4·1024³ = 4¹⁶

/-! ## Section 2 — Generic lemmas: odd-w digit-0 kill, face arithmetic, mod-8 shift lemma,
pow2 extraction -/

/-- `2^(2u+1) ≡ 2 (mod 3)`: an odd power of 2 has units trit 2. -/
theorem two_pow_odd_mod3 : ∀ (u : Nat), (2 : Nat) ^ (2 * u + 1) % 3 = 2 := by
  intro u
  induction u with
  | zero => decide
  | succ u ih =>
    have hexp : 2 * (u + 1) + 1 = (2 * u + 1) + 2 := by omega
    rw [hexp, Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_mod,
        show (4 : Nat) % 3 = 1 from rfl, Nat.mul_one, ih]

/-- **ODD-2** (banked, proved here for the record; NOT used by the descent —
    the one-trit `two_pow_odd_mod3` above suffices): `2^(2u+1) mod 9 ∈ {2,5,8}`,
    i.e. a 2 within the last two trits. -/
theorem odd2 : ∀ (u : Nat), (2 : Nat) ^ (2 * u + 1) % 9 = 2 ∨
    (2 : Nat) ^ (2 * u + 1) % 9 = 5 ∨ (2 : Nat) ^ (2 * u + 1) % 9 = 8 := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u IH =>
    rcases Nat.lt_or_ge u 3 with h3 | h3
    · rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
      · decide
      · decide
      · decide
    · have hprev := IH (u - 3) (by omega)
      have hexp : 2 * u + 1 = 2 * (u - 3) + 1 + 6 := by omega
      have h64 : (2 : Nat) ^ (2 * (u - 3) + 1 + 6) = 64 * 2 ^ (2 * (u - 3) + 1) := by
        rw [Nat.pow_add, show (2 : Nat) ^ 6 = 64 from rfl, Nat.mul_comm]
      rw [hexp, h64, Nat.mul_mod, show (64 : Nat) % 9 = 1 from rfl, Nat.mul_one]
      have hmod : ((2 : Nat) ^ (2 * (u - 3) + 1) % 9) % 9 =
          (2 : Nat) ^ (2 * (u - 3) + 1) % 9 := by omega
      rw [hmod]
      exact hprev

/-- Face arithmetic: `4^σ · (2^w)³ = 2^(3w+2σ)` for `σ ≤ 1`. -/
theorem face_arith (σ w : Nat) (hσ : σ ≤ 1) : 4 ^ σ * (2 ^ w) ^ 3 = 2 ^ (3 * w + 2 * σ) := by
  have hc : (2 : Nat) ^ w ^ 3 = 2 ^ (w * 3) := (Nat.pow_mul 2 w 3).symm
  have hb : 4 ^ σ = 2 ^ (2 * σ) := by
    rcases σ with _ | σ'
    · rfl
    · have h0 : σ' = 0 := by omega
      subst h0; rfl
  rw [hb, hc, ← Nat.pow_add]
  congr 1
  omega

/-- **The odd-w kill** (descent step 1): `w` odd ⟹ `2^w ∉ F_σ` — the σ-face
    `2^(3w+2σ)` has an odd exponent, so its units trit is 2. -/
theorem odd_w_not_mem (σ w : Nat) (hσ : σ ≤ 1) (hw : w % 2 = 1) : ¬ MemF σ (2 ^ w) := by
  intro hmem
  unfold MemF at hmem
  rw [face_arith σ w hσ] at hmem
  obtain ⟨u, hu⟩ : ∃ u, w = 2 * u + 1 := ⟨w / 2, by omega⟩
  have hexp : 2 * (3 * u + σ + 1) + 1 = 3 * w + 2 * σ := by rw [hu]; omega
  have hmod := two_pow_odd_mod3 (3 * u + σ + 1)
  rw [hexp] at hmod
  have hd0 : d 0 (2 ^ (3 * w + 2 * σ)) = 2 := by
    rw [digit_zero]; exact hmod
  have h2 := hmem 0
  rw [hd0] at h2
  omega

/-- Even extraction: `w` even ⟹ `2^w = 4^(w/2)` with the witness equation. -/
theorem even_pow2_eq (w : Nat) (hw : w % 2 = 0) : ∃ v, w = 2 * v ∧ 2 ^ w = 4 ^ v := by
  refine ⟨w / 2, by omega, ?_⟩
  conv_lhs => rw [show w = 2 * (w / 2) by omega]
  rw [Nat.pow_mul]
  rfl

theorem mul9_mod8 (t : Nat) : (3 : Nat) ^ t * 9 % 8 = 3 ^ t % 8 := by
  have hm := Nat.mul_mod (3 ^ t) 9 8
  rw [show (9 : Nat) % 8 = 1 from rfl, Nat.mul_one] at hm
  rw [hm]
  omega

/-- `3^j mod 8` is `1` (j even) resp. `3` (j odd). -/
theorem three_pow_mod8 (k : Nat) :
    (3 : Nat) ^ (2 * k) % 8 = 1 ∧ (3 : Nat) ^ (2 * k + 1) % 8 = 3 := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    constructor
    · have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
      have hstep : (3 : Nat) ^ (2 * k + 2) = 3 ^ (2 * k) * 9 := by
        rw [Nat.pow_add]; rfl
      rw [hexp, hstep, mul9_mod8]
      exact ih.1
    · have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hstep : (3 : Nat) ^ ((2 * k + 1) + 2) = 3 ^ (2 * k + 1) * 9 := by
        rw [Nat.pow_add]; rfl
      rw [hexp, hstep, mul9_mod8]
      exact ih.2

theorem pow2_e_plus_3 (e : Nat) : (2 : Nat) ^ (e + 3) % 8 = 0 := by
  rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_mod,
      show (8 : Nat) % 8 = 0 from rfl, Nat.mul_zero, Nat.zero_mod]

theorem pow2_mod8_eq_2 {e : Nat} (h : (2 : Nat) ^ e % 8 = 2) : e = 1 := by
  rcases Nat.lt_or_ge e 3 with h3 | h3
  · rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
    · exact absurd h (by decide)
    · rfl
    · exact absurd h (by decide)
  · rw [pow2_e_plus_3] at h; omega

theorem pow2_mod8_eq_4 {e : Nat} (h : (2 : Nat) ^ e % 8 = 4) : e = 2 := by
  rcases Nat.lt_or_ge e 3 with h3 | h3
  · rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rfl
  · rw [pow2_e_plus_3] at h; omega

/-- **The mod-8 shift lemma** (KC-07; replaces Catalan/Mihailescu):
    `3^j + 1` is a power of 2 iff `j ∈ {0,1}`. -/
theorem shift_pow2_mod8 {j e : Nat} (h : (3 : Nat) ^ j + 1 = 2 ^ e) : j = 0 ∨ j = 1 := by
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · rcases Nat.lt_or_ge j 1 with hj1 | hj1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · exfalso
    rcases Nat.mod_two_eq_zero_or_one j with hje | hjo
    · obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
      have h3 : (3 : Nat) ^ j % 8 = 1 := by rw [hk]; exact (three_pow_mod8 k).1
      have h8 : ((3 : Nat) ^ j + 1) % 8 = 2 := by
        rw [Nat.add_mod, h3, show (1 : Nat) % 8 = 1 from rfl]
      rw [h] at h8
      have he1 := pow2_mod8_eq_2 h8
      rw [he1] at h
      -- h : 3^j + 1 = 2^1, so 3^j = 1, so j = 0
      have hj0 : j = 0 := by
        have hp : (3 : Nat) ^ j = 3 ^ 0 := by
          have h2 := h
          rw [show (2 : Nat) ^ 1 = 2 from rfl] at h2
          omega
        exact (Nat.pow_right_inj (show (1 : Nat) < 3 by decide)).mp hp
      omega
    · obtain ⟨k, hk⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
      have h3 : (3 : Nat) ^ j % 8 = 3 := by rw [hk]; exact (three_pow_mod8 k).2
      have h8 : ((3 : Nat) ^ j + 1) % 8 = 4 := by
        rw [Nat.add_mod, h3, show (1 : Nat) % 8 = 1 from rfl]
      rw [h] at h8
      have he2 := pow2_mod8_eq_4 h8
      rw [he2] at h
      -- h : 3^j + 1 = 2^2 = 4, so 3^j = 3, so j = 1
      have hj1 : j = 1 := by
        have hp : (3 : Nat) ^ j = 3 ^ 1 := by
          have h4 := h
          rw [show (2 : Nat) ^ 2 = 4 from rfl] at h4
          omega
        exact (Nat.pow_right_inj (show (1 : Nat) < 3 by decide)).mp hp
      omega

/-- **Odd-factor lemma**: an odd divisor of `2^w` is 1. -/
theorem odd_factor : ∀ (w s : Nat), s ∣ 2 ^ w → ¬ 2 ∣ s → s = 1 := by
  intro w
  induction w with
  | zero => intro s hs _; exact Nat.dvd_one.mp hs
  | succ w IH =>
    intro s hs hodd
    have hs0 : 0 < s := by omega
    have hdvd : (2 : Nat) * 2 ^ w % s = 0 := by
      rw [← Nat.pow_succ]
      exact Nat.dvd_iff_mod_eq_zero.mp hs
    have hmod : (2 : Nat) * 2 ^ w % s = (2 ^ w % s + 2 ^ w % s) % s := by
      rw [Nat.mul_two, ← Nat.add_mod]
    rw [hdvd, hmod] at hdvd
    -- hdvd : (r + r) % s = 0  where r = 2^w % s
    have hr : 2 ^ w % s < s := Nat.mod_lt _ hs0
    rcases Nat.eq_zero_or_pos (2 ^ w % s) with h0 | hpos
    · -- r = 0: s | 2^w, apply the induction hypothesis
      have hdiv : s ∣ 2 ^ w := Nat.dvd_iff_mod_eq_zero.mpr h0
      exact IH s hdiv hodd
    · exfalso
      -- 0 < r < s and s ∣ (r + r)  ⟹  r + r = s (the only multiple below 2s)
      obtain ⟨q, hq⟩ : s ∣ 2 ^ w % s + 2 ^ w % s := Nat.dvd_iff_mod_eq_zero.mpr hdvd
      have hlt : 2 ^ w % s + 2 ^ w % s < s + s := by omega
      rw [← Nat.two_mul s] at hlt
      rw [hq] at hlt
      have hq2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt
      rcases q with _ | q'
      · omega
      · have hq'0 : q' = 0 := by omega
        rw [hq'0] at hq
        have hq1 : s * (0 + 1) = s := by rw [Nat.mul_one]
        rw [hq1] at hq
        -- hq : r + r = s, so 2 | s — contradiction
        have hd2 : (2 : Nat) ∣ s := by
          refine ⟨2 ^ w % s, ?_⟩
          exact hq.symm.trans (Nat.two_mul (2 ^ w % s)).symm
        exact hodd hd2

/-- Every positive `x` factors as `2^a · s` with `s` odd (or 1). -/
theorem pow2_decomp : ∀ (x : Nat), 0 < x →
    ∃ (a s : Nat), x = 2 ^ a * s ∧ 0 < s ∧ (s = 1 ∨ ¬ 2 ∣ s) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x IH =>
    intro hx
    rcases Nat.mod_two_eq_zero_or_one x with h2x | h2x
    · obtain ⟨y, hy⟩ : 2 ∣ x := ⟨x / 2, by omega⟩
      have hy0 : 0 < y := by omega
      obtain ⟨a, s, hs, hs0, hs1⟩ := IH y (by omega) hy0
      refine ⟨a + 1, s, ?_, hs0, hs1⟩
      rw [Nat.pow_succ, hy, hs, (Nat.mul_assoc 2 (2 ^ a) s).symm, Nat.mul_comm 2 (2 ^ a)]
    · exact ⟨0, x, by rw [Nat.pow_zero, Nat.one_mul], hx, Or.inr h2x⟩

/-- **KC-07 (c), single shift**: if `c·(3^j+1) = 2^w` with `j ≥ 1`, then `j = 1`,
    `3^j + 1 = 4`, and `c = 2^(w-2)`.  (The multi-shift product form follows by
    iterating this one step at a time — the descent does exactly that.) -/
theorem shift_strip {j w c : Nat} (hj : 1 ≤ j) (h : c * (3 ^ j + 1) = 2 ^ w) :
    3 ^ j + 1 = 4 ∧ ∃ w', w = w' + 2 ∧ c = 2 ^ w' := by
  have hx0 : 0 < 3 ^ j + 1 := Nat.add_one_pos _
  obtain ⟨e, s, hs, hs0, hs1⟩ := pow2_decomp (3 ^ j + 1) hx0
  have hdvds : s ∣ 2 ^ w := by
    refine ⟨c * 2 ^ e, ?_⟩
    rw [← Nat.mul_assoc, ← hs]
    exact h
  have hs1' : s = 1 := by
    rcases hs1 with h | h
    · exact h
    · exact odd_factor w s hdvds h
  rw [hs1'] at hs
  -- hs : 3^j + 1 = 2^e
  rw [hs] at h
  rcases shift_pow2_mod8 hs with hj0 | hj1
  · omega
  · -- j = 1
    have he2 : e = 2 := by
      have hp : (2 : Nat) ^ e = 2 ^ 2 := by rw [← hs, hj1]; rfl
      exact (Nat.pow_right_inj (show (1 : Nat) < 2 by decide)).mp hp
    rw [he2] at h
    have h4 : (2 : Nat) ^ 2 = 4 := rfl
    rw [h4] at h
    -- h : c * 4 = 2^w ; w ≥ 2
    rcases w with _ | _ | w''
    · rw [Nat.pow_zero] at h; omega
    · rw [Nat.pow_one] at h; omega
    · have hexp : (2 : Nat) ^ (w'' + 2) = 4 * 2 ^ w'' := by
        rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
      rw [hexp] at h
      have hc : c = 2 ^ w'' :=
        Nat.mul_right_cancel (show (0 : Nat) < 4 by decide) (by rw [h]; exact Nat.mul_comm 4 _)
      exact ⟨by rw [hj1]; rfl, w'', rfl, hc⟩

/-! ## Section 3 — THE DESCENT LEMMA (KA-11 P2, exact) -/

theorem nat5cases (u : Nat) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ 5 ≤ u := by omega

/-- **DESCENT LEMMA** (KA-11 P2).  Every non-quiet power-of-2 `F_ε`-member
    either witnesses the target's failure (`4^u` quiet, `u ≥ 5`) or bottoms at a
    non-quiet power-of-4 `F_ε`-core `4^v`, `v ∉ {0,1,4}`.

    Proof: strong induction on `w` (KA-11 §3.3 LINK 5).  Odd `w`: dead by the
    mod-3 digit-0 kill.  Even `w`: `n = 4^v`.  Core case: output the primitive
    (`v ∉ {0,1,4}` because `4^0, 4^1, 4^4` are quiet while `n = 4^v` is not).
    Non-core case: strip the shift (KC-07: `j = 1`, `c' = 2^(w-2) ∈ F_ε`); if
    `c'` is non-quiet, sub-induct; if `c'` is quiet, `c' = 4^{u'}` and the
    eleven strings close `u' ∈ {0,1,2,3,4}`, while `u' ≥ 5` is conclusion (a). -/
theorem descent_lemma (ε : Nat) (hε : ε ≤ 1) :
    ∀ (w n : Nat), n = 2 ^ w → MemF ε n → NonQuiet n → DescendConclusion ε := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w IH =>
    intro n hn hmem hnq
    have hε01 : ε = 0 ∨ ε = 1 := by omega
    rcases Nat.mod_two_eq_zero_or_one w with hwe | hwo
    · -- w even: n = 4^v
      obtain ⟨v, hwv, h4v⟩ := even_pow2_eq w hwe
      have hn4v : n = 4 ^ v := by rw [hn]; exact h4v
      rcases Classical.em
          (∃ (j c' : Nat), 1 ≤ j ∧ n = c' * (3 ^ j + 1) ∧ MemF ε c') with hex | hex
      · -- NON-CORE: strip the shift
        obtain ⟨j, c', hj, heq, hmemc⟩ := hex
        rw [hn] at heq
        obtain ⟨hshift, w', hw', hc'⟩ := shift_strip hj heq.symm
        -- hshift : 3^j + 1 = 4 ; hw' : w = w' + 2 ; hc' : c' = 2^w'
        have hwn : n = c' * 4 := by rw [hn, heq, hshift]
        rcases Classical.em (Quiet c') with hqc | hnqc
        · -- quiet cofactor: terminal analysis
          rcases Nat.mod_two_eq_zero_or_one w' with hw'e | hw'o
          · obtain ⟨u', hw'u', hu'c⟩ := even_pow2_eq w' hw'e
            -- hu'c : 2^w' = 4^u', so c' = 4^u' is quiet
            have hq4 : Quiet (4 ^ u') := by rw [← hu'c, ← hc']; exact hqc
            rcases nat5cases u' with rfl | rfl | rfl | rfl | rfl | h5
            · -- u' = 0: c' = 1, n = 4, quiet — contradiction
              exfalso
              have hc1 : c' = 1 := by rw [hc', hw'u']; rfl
              have hn4 : n = 4 := by rw [hwn, hc1]; rfl
              exact hnq (by rw [hn4]; exact quiet_4pow_1)
            · -- u' = 1: c' = 4, n = 16 ∉ F_ε — contradiction
              exfalso
              have hc4 : c' = 4 := by rw [hc', hw'u']; rfl
              have hn16 : n = 16 := by rw [hwn, hc4]; rfl
              rw [hn16] at hmem
              rcases hε01 with rfl | rfl
              · exact not_memF0_16 hmem
              · exact not_memF1_16 hmem
            · -- u' = 2: c' = 16 is non-quiet — contradiction with hqc
              exfalso
              exact absurd hq4 nq_4pow_2
            · -- u' = 3: c' = 64 is non-quiet — contradiction
              exfalso
              exact absurd hq4 nq_4pow_3
            · -- u' = 4: c' = 256 ∉ F_ε — contradiction with hmemc
              exfalso
              have hc256 : c' = 256 := by rw [hc', hw'u']; rfl
              rw [hc256] at hmemc
              rcases hε01 with rfl | rfl
              · exact not_memF0_256 hmemc
              · exact not_memF1_256 hmemc
            · -- u' ≥ 5: conclusion (a) — the target fails at u'
              exact Or.inl ⟨u', h5, hq4⟩
          · -- w' odd: c' = 2^w' ∉ F_ε — contradiction with hmemc
            exact absurd hmemc (odd_w_not_mem ε w' hε hw'o)
        · -- non-quiet cofactor: sub-induction at w' < w
          exact IH w' (by omega) c' hc' hmemc hnqc
      · -- CORE: output the primitive 4^v
        have hprim : ∀ (j c'' : Nat), 1 ≤ j → n = c'' * (3 ^ j + 1) → ¬ MemF ε c'' := by
          intro j c'' hj heq'' hmem''
          exact hex ⟨j, c'', hj, heq'', hmem''⟩
        unfold DescendConclusion
        right
        refine ⟨v, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
        · intro h0; exact hnq (by rw [hn, hwv, h0]; exact quiet_4pow_0)
        · intro h1; exact hnq (by rw [hn, hwv, h1]; exact quiet_4pow_1)
        · intro h4; exact hnq (by rw [hn, hwv, h4]; exact quiet_4pow_4)
        · intro hq4v; exact hnq (by rw [← hn4v]; exact hq4v)
        · rw [← hn4v]; exact hmem
        · intro j c'' hj heq4v
          exact hprim j c'' hj (by rw [← hn4v]; exact heq4v)
    · -- w odd: n ∉ F_ε — contradiction
      exact absurd hmem (odd_w_not_mem ε w hε hwo)

/-! ## Section 4 — Corollaries (the forms the CKT assembly uses) -/

/-- **In-context form** (KA-11 LINK 8 / KB-09 Link 4): if no `4^u` with `u ≥ 5`
    is quiet (the minimality IH of the conditional kill theorem), then every
    non-quiet pow2 `F_ε`-member bottoms at a non-quiet pow2 primitive. -/
theorem descent_incontext (ε : Nat) (hε : ε ≤ 1)
    (hkill : ∀ u : Nat, 5 ≤ u → NonQuiet (4 ^ u)) :
    ∀ (w n : Nat), n = 2 ^ w → MemF ε n → NonQuiet n →
      ∃ v : Nat, v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 4 ∧ NonQuiet (4 ^ v) ∧ Core ε (4 ^ v) := by
  intro w n hn hmem hnq
  rcases descent_lemma ε hε w n hn hmem hnq with ⟨u, hu, hqu⟩ | ⟨v, hv0, hv1, hv4, hnqv, hcore⟩
  · exact absurd hqu (hkill u hu)
  · exact ⟨v, hv0, hv1, hv4, hnqv, hcore⟩

/-- Face form of membership for powers of 4: `MemF σ (4^v) ↔ Quiet (4^(3v+σ))`. -/
theorem mem_face (σ v : Nat) : 4 ^ σ * (4 ^ v) ^ 3 = 4 ^ (3 * v + σ) := by
  have h1 : (4 : Nat) ^ v ^ 3 = 4 ^ (v * 3) := (Nat.pow_mul 4 v 3).symm
  rw [h1, ← Nat.pow_add]
  congr 1
  omega

/-- **The `2·4^a` terminal chains are dead** (KC-07 (a); the charter's first
    disjunct, realized as a contradiction branch): `2·4^a = 2^(2a+1)` has an
    odd exponent, so it lies in no `F_σ`. -/
theorem two_pow_arm_dead (a σ : Nat) (hσ : σ ≤ 1) : ¬ MemF σ (2 * 4 ^ a) := by
  have h4a : 4 ^ a = 2 ^ (2 * a) := by rw [← Nat.pow_mul]; rfl
  have hexp : 2 * 4 ^ a = 2 ^ (2 * a + 1) := by
    rw [h4a]
    calc (2 : Nat) * 2 ^ (2 * a) = 2 ^ 1 * 2 ^ (2 * a) := rfl
      _ = 2 ^ (1 + 2 * a) := Nat.pow_add 2 1 (2 * a)
      _ = 2 ^ (2 * a + 1) := by congr 1; omega
  have hnot := odd_w_not_mem σ (2 * a + 1) hσ (by omega)
  rw [hexp] at hnot
  exact hnot

/-- **KC-07 (c), product form (single shift)**: a power of 2 with a shift factor
    `3^j + 1` (`j ≥ 1`) is `4^b` or `2·4^b`. -/
theorem kc07_product {j w c : Nat} (hj : 1 ≤ j) (h : c * (3 ^ j + 1) = 2 ^ w) :
    ∃ b : Nat, 2 ^ w = 4 ^ b ∨ 2 ^ w = 2 * 4 ^ b := by
  obtain ⟨_, w', hw, hc'⟩ := shift_strip hj h
  -- w = w' + 2, and 2^w = 4 * 2^w'
  have hwexp : (2 : Nat) ^ (w' + 2) = 4 * 2 ^ w' := by
    rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
  have h2w : (2 : Nat) ^ w = 4 * 2 ^ w' := by rw [hw, hwexp]
  rcases Nat.mod_two_eq_zero_or_one w' with hw'e | hw'o
  · obtain ⟨a, _, ha⟩ := even_pow2_eq w' hw'e
    refine ⟨a + 1, Or.inl (by rw [h2w, ha, Nat.pow_add, Nat.pow_one, Nat.mul_comm])⟩
  · obtain ⟨a, h1, ha⟩ := even_pow2_eq (w' - 1) (by omega)
    have hw'a : w' = 2 * a + 1 := by omega
    have h2w' : (2 : Nat) ^ w' = 2 * 4 ^ a := by
      rw [hw'a, Nat.pow_add, show (2 : Nat) ^ 1 = 2 from rfl, ha]
    refine ⟨a + 1, Or.inr (by rw [h2w, h2w', Nat.pow_add, Nat.pow_one]; simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm])⟩

#print axioms descent_lemma
#print axioms descent_incontext
#print axioms two_pow_arm_dead
#print axioms kc07_product
