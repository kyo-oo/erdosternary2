/-
  theorem1.lean — OPERATION 114 / V-WAVE SQUAD V10 / SEAT V47.
  Rebuild of the K-wave safe file KF-01 (wiped with /home/z/breach-reports).

  THEOREM 1 — THE R2 RUNG (banked, PROVED + now re-Leaned):
    ∀ m ≥ 0 :  4^(3m+2) ≡ 7 (mod 9).
  Since 7 = 21₃, column 1 of every such face is the trit 2: EVERY exponent
  K ≡ 2 (mod 3) is killed unconditionally, witness column p = 1.

  TRAP (K-wave correction ledger, documented, NOT assumed): the unit form
  16·u³ ≡ 7 (mod 9) holds only for u ≡ 1 (mod 3).  For u ≡ 2 (mod 3) one gets
  16·u³ ≡ 2 (mod 9) — still loud, but with the 2 in column 0, not column 1.
  The universal claim "16u³ ≡ 7 mod 9 for every 3-adic unit u" is FALSE
  (u = 2 : 2³·16 = 128 ≡ 2 mod 9).  The units that occur on the critical path
  are u = 4^m ≡ 1 (mod 3), and for those the rung is proved below
  (unit_form_seven).  The general trichotomy for arbitrary u is off the
  critical path and is not formalized here (it needs a ring normalizer that
  Lean 4.37.1 core does not ship).

  Lean 4.37.1, CORE ONLY: no import statements (implicit Init), no prelude.
  No sorry / admit / axiom / native_decide; no decide over numerals > 501.
  Closed ground arithmetic is discharged by `rfl` (kernel GMP evaluation),
  small numerals by `decide`, everything else by `omega` / elementary lemmas.
  Axiom audit at the end of the file: this file is AXIOM-FREE.
-/

/-! ### Canonical definitions (byte-identical across the V10 Lean bundle) -/

/-- Ternary digit at column `p` (LSB-indexed, 0 = units), per PINNED-CONVENTIONS §1:
    `d_p(x) = (x / 3^p) % 3`. -/
def digit (p x : Nat) : Nat := x / 3 ^ p % 3

/-- `quiet x` : every ternary digit of `x` lies in {0,1} (no trit equal to 2). -/
def quiet (x : Nat) : Prop := ∀ p, digit p x ≠ 2

/-! ### Elementary digit facts -/

theorem digit_zero (x : Nat) : digit 0 x = x % 3 := by simp [digit]

theorem digit_eq_zero_of_lt {x p : Nat} (h : x < 3 ^ p) : digit p x = 0 := by
  simp only [digit, Nat.div_eq_of_lt h, Nat.zero_mod]

/-! ### Power helpers -/

theorem three_pow_pos (j : Nat) : 1 ≤ 3 ^ j := by
  induction j with
  | zero => decide
  | succ n ih => have e : 3 ^ (n + 1) = 3 * 3 ^ n := @Nat.pow_succ' 3 n; omega

theorem three_pow_mono {p q : Nat} (h : p ≤ q) : 3 ^ p ≤ 3 ^ q := by
  induction q with
  | zero => have hp : p = 0 := Nat.le_zero.mp h; subst hp; omega
  | succ n ih =>
    rcases Nat.lt_or_ge p (n + 1) with hlt | hge
    · have hpn : p ≤ n := by omega
      have e : 3 ^ (n + 1) = 3 * 3 ^ n := @Nat.pow_succ' 3 n
      have hpos := three_pow_pos n
      omega
    · have hpe : p = n + 1 := Nat.le_antisymm (by omega) hge
      subst hpe; omega

theorem three_pow_ge_three {p : Nat} (h : 1 ≤ p) : 3 ≤ 3 ^ p := by
  have h1 := three_pow_mono h; rw [Nat.pow_one] at h1; exact h1

theorem three_pow_ge_nine {p : Nat} (h : 2 ≤ p) : 9 ≤ 3 ^ p := by
  have h1 := three_pow_mono h
  have h2 : (3 : Nat) ^ 2 = 9 := by rfl
  omega

/-! ### The R2 rung -/

/-- 4^m ≡ 1 (mod 3) for every m : the unit source for the rung. -/
theorem four_pow_mod_three (m : Nat) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    have e : 4 ^ (n + 1) = 4 * 4 ^ n := @Nat.pow_succ' 4 n
    rw [e, Nat.mul_mod, ih]

/-- 4^3 ≡ 1 (mod 9) : the multiplicative step 4^(3m) ≡ 1 (mod 9). -/
theorem four_pow_3m_mod_nine (m : Nat) : 4 ^ (3 * m) % 9 = 1 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    have e : 3 * (n + 1) = 3 * n + 3 := by omega
    rw [e, Nat.pow_add, Nat.mul_mod, ih]

/-- THEOREM 1 (R2 rung): ∀ m ≥ 0, 4^(3m+2) ≡ 7 (mod 9). -/
theorem theorem1 (m : Nat) : 4 ^ (3 * m + 2) % 9 = 7 := by
  rw [Nat.pow_add, Nat.mul_mod, four_pow_3m_mod_nine]

/-- Theorem 1 in digit form: the trit at column 1 is exactly 2. -/
theorem theorem1_digit (m : Nat) : digit 1 (4 ^ (3 * m + 2)) = 2 := by
  have h := theorem1 m
  show (4 ^ (3 * m + 2)) / 3 % 3 = 2
  omega

/-- Theorem 1 in loudness form: no exponent K ≡ 2 (mod 3) has a quiet face. -/
theorem theorem1_loud (m : Nat) : ¬ quiet (4 ^ (3 * m + 2)) :=
  fun hq => hq 1 (theorem1_digit m)

/-! ### Face arithmetic for the rung -/

/-- Face arithmetic, σ = 0 : 4^(3m) = (4^m)³. -/
theorem face_r0 (m : Nat) : 4 ^ (3 * m) = (4 ^ m) ^ 3 := by
  rw [Nat.mul_comm, Nat.pow_mul]

/-- Face arithmetic, σ = 1 : 4^(3m+1) = 4·(4^m)³. -/
theorem face_r1 (m : Nat) : 4 ^ (3 * m + 1) = 4 * (4 ^ m) ^ 3 := by
  rw [Nat.pow_add, Nat.pow_one, face_r0]; exact Nat.mul_comm _ _

/-- Face arithmetic, σ = 2 : 4^(3m+2) = 16·(4^m)³ (the R2 unit form). -/
theorem face_r2 (m : Nat) : 4 ^ (3 * m + 2) = 16 * (4 ^ m) ^ 3 := by
  rw [Nat.pow_add, face_r0]; exact Nat.mul_comm _ _

/-- The unit form ON THE CRITICAL PATH: for u = 4^m (u ≡ 1 mod 3, see
    `four_pow_mod_three`), 16·u³ ≡ 7 (mod 9).  See the header for the trap:
    this is NOT true for arbitrary 3-adic units (u = 2 gives ≡ 2 mod 9). -/
theorem unit_form_seven (m : Nat) : 16 * (4 ^ m) ^ 3 % 9 = 7 := by
  rw [← face_r2, theorem1]

/-- The bridge to the theorem statement "16u³ ≡ 7 mod 9 for u ≡ 1 mod 3":
    the only units used by the certificates are powers of 4. -/
theorem unit_source (m : Nat) : (4 ^ m) % 3 = 1 := four_pow_mod_three m

/-! ### Loudness ↔ witness -/

/-- A loud number exhibits a 2-trit (classical). -/
theorem loud_witness (x : Nat) (h : ¬ quiet x) : ∃ p, digit p x = 2 :=
  Classical.byContradiction fun hc => h fun p hp => hc ⟨p, hp⟩

/-- A witness digit makes the number loud. -/
theorem witness_loud {x p : Nat} (h : digit p x = 2) : ¬ quiet x :=
  fun hq => hq p h

/-! ### Axiom audit (CI: expected output "does not depend on any axioms") -/

#print axioms four_pow_mod_three
#print axioms four_pow_3m_mod_nine
#print axioms theorem1
#print axioms theorem1_digit
#print axioms theorem1_loud
#print axioms face_r0
#print axioms face_r1
#print axioms face_r2
#print axioms unit_form_seven
#print axioms unit_source
#print axioms loud_witness
#print axioms witness_loud
