-- Operation 114, seat C3 (wave 20, session 3): THE PRUNED SEARCH LAW — finished (replaces the withdrawn
-- B3PrunedSearchLaw).  The lemmas that justify searching for quiet powers `4 ^ K` only inside the survivor classes
-- of the quiet tree of EXPONENTS, the survivor classes as a computable tree, and a kernel-checked finite piece of
-- the target itself.  Repository mathematics only (GST framework): the ternary digit coordinate `digit3` of
-- GSTCanonicalSevenAxisBridge and `hasTernaryTwo` of ErdosTernary2, with core arithmetic on them.  No Mathlib lemma
-- is used (the file is checked with core Lean alone through the byte-exact harness in operation-114/wave-20/C3).
-- Every theorem is preceded by a `-- LABEL:` line (NEW).  The file contains no proof gap, no new axiom, no
-- kernel-bypassing decision procedure and no changed option; its finite checks are evaluated by the kernel alone.
-- CONTENTS:
--   §1 THE ORACLE LEMMA: row `p` of a number is row `p` of its residue modulo `3 ^ (p + 1)`.
--   §2 LIFTING THE EXPONENT for 4 (induction through one cube identity): `4 ^ (3 ^ P) = c * 3 ^ (P + 1) + 1`
--      with `c ≡ 1 [MOD 3]`; the class lemma (`K ≡ K' [MOD 3 ^ P]` fixes rows `0..P`) and the pruning corollary.
--   §3 THE ODOMETER LAW (row `P + 1` of the lift `c + s * 3 ^ P` is row `P + 1` of `4 ^ c` plus `s`) and the
--      TWO-OF-THREE-LIFTS LAW (of the three lifts of a survivor exactly two survive).
-- THE TARGET (every `4 ^ K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE.
import Mathlib
import ErdosTernary2

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 0. Quietness below a row -/

/-- `x` has no ternary digit 2 in rows `0..n-1`.  LABEL: NEW -/
def op114_c3_quietBelow (x n : Nat) : Prop := ∀ p, p < n → digit3 x p ≠ 2

/-! ## 1. The oracle lemma -/

/-- **THE ORACLE LEMMA** (digit form): row `p` of a natural number is row `p` of its residue modulo
`3 ^ (p + 1)`: `(x / 3 ^ p) % 3 = (x % 3 ^ (p + 1)) / 3 ^ p % 3`.  LABEL: NEW -/
theorem op114_c3_oracle_digit (x p : Nat) : x / 3 ^ p % 3 = (x % 3 ^ (p + 1)) / 3 ^ p % 3 := by
  have h3 : 3 ^ (p + 1) = 3 * 3 ^ p := by rw [Nat.pow_succ, Nat.mul_comm]
  have hs : 0 < 3 ^ p := Nat.pow_pos (by decide)
  rw [h3]
  obtain ⟨q, r, hr, hx⟩ : ∃ q r, r < 3 * 3 ^ p ∧ x = 3 * 3 ^ p * q + r :=
    ⟨x / (3 * 3 ^ p), x % (3 * 3 ^ p), Nat.mod_lt _ (Nat.mul_pos (by decide) hs),
      (Nat.div_add_mod x (3 * 3 ^ p)).symm⟩
  rw [hx, Nat.add_comm (3 * 3 ^ p * q) r]
  have hq : 3 * 3 ^ p * q = q * (3 * 3 ^ p) := Nat.mul_comm _ _
  rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [← Nat.mul_assoc, Nat.mul_comm (q * 3) (3 ^ p), Nat.add_mul_div_left _ _ hs,
    Nat.add_mul_mod_self_right]

/-- **THE ORACLE LEMMA** for the powers of 4: `digit3 (4 ^ K) p = (4 ^ K % 3 ^ (p + 1)) / 3 ^ p % 3`, so row `p`
of `4 ^ K` is read off the residue of `4 ^ K` modulo `3 ^ (p + 1)`.  LABEL: NEW -/
theorem op114_c3_oracle (K p : Nat) : digit3 (4 ^ K) p = (4 ^ K % 3 ^ (p + 1)) / 3 ^ p % 3 :=
  op114_c3_oracle_digit (4 ^ K) p

/-! ## 2. Lifting the exponent for 4; the class lemma -/

/-- The cube identity of the induction step: for `x = 3 * c * a + 1` (so `x ≡ 1 [MOD 3]`),
`x ^ 3 = 9 * a * (c + 3 * c * c * a + 3 * c * c * c * a * a) + 1`.  LABEL: NEW -/
theorem op114_c3_cube (a c : Nat) :
    (c * (3 * a) + 1) ^ 3 = (c + 3 * c * c * a + 3 * c * c * c * a * a) * (3 * (3 * a)) + 1 := by
  have hpow : ∀ x : Nat, x ^ 3 = x * x * x := by
    intro x
    rw [show (3 : Nat) = 1 + 1 + 1 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  rw [hpow]
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_one, Nat.one_mul]
  simp only [← Nat.mul_assoc]
  omega

/-- **LIFTING THE EXPONENT for 4**: `4 ^ (3 ^ P) = c * 3 ^ (P + 1) + 1` for some `c`, and the unit `c` is
`1` modulo `3`.  By induction on `P`; base `4 ^ 1 = 1 * 3 + 1`.  (So `3 ^ (P + 1) ∣ 4 ^ (3 ^ P) − 1`.)
LABEL: NEW -/
theorem op114_c3_lte_unit (P : Nat) : ∃ c, 4 ^ (3 ^ P) = c * 3 ^ (P + 1) + 1 ∧ c % 3 = 1 := by
  induction P with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ P ih =>
    obtain ⟨c, hc, hcm⟩ := ih
    have hA : 3 ^ (P + 1) = 3 ^ P * 3 := Nat.pow_succ 3 P
    have hB : 3 ^ (P + 1 + 1) = 3 * (3 * 3 ^ P) := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    refine ⟨c + 3 * c * c * 3 ^ P + 3 * c * c * c * 3 ^ P * 3 ^ P, ?_, ?_⟩
    · rw [Nat.pow_succ, Nat.pow_mul, hc, hA, Nat.mul_comm (3 ^ P) 3, op114_c3_cube (3 ^ P) c, hB]
    · simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero,
        Nat.mod_eq_of_lt (by decide : (1 : Nat) < 3), hcm]

/-- Divisibility form of §2: `4 ^ (3 ^ P) = c * 3 ^ (P + 1) + 1`.  LABEL: NEW -/
theorem op114_c3_lte (P : Nat) : ∃ c, 4 ^ (3 ^ P) = c * 3 ^ (P + 1) + 1 :=
  let ⟨c, h, _⟩ := op114_c3_lte_unit P; ⟨c, h⟩

/-- `4 ^ (3 ^ P)` is `1` modulo every divisor `m > 1` of `3 ^ (P + 1)`.  LABEL: NEW -/
theorem op114_c3_unit (P m : Nat) (hm : m ∣ 3 ^ (P + 1)) (hm1 : 1 < m) : 4 ^ (3 ^ P) % m = 1 := by
  obtain ⟨c, hc, _⟩ := op114_c3_lte_unit P
  obtain ⟨w, hw⟩ := hm
  rw [hc, hw, Nat.mul_comm m w, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hm1]

/-- Shifting an exponent by a multiple of `3 ^ P` changes no residue modulo a divisor of `3 ^ (P + 1)`.  LABEL: NEW -/
theorem op114_c3_shift (P e t m : Nat) (hm : m ∣ 3 ^ (P + 1)) (hm1 : 1 < m) :
    4 ^ (e + 3 ^ P * t) % m = 4 ^ e % m := by
  rw [Nat.pow_add, Nat.mul_mod, Nat.pow_mul, Nat.pow_mod (4 ^ 3 ^ P) t m, op114_c3_unit P m hm hm1,
    Nat.one_pow, Nat.mod_eq_of_lt hm1, Nat.mul_one, Nat.mod_mod]

/-- **THE CLASS LEMMA**: if `K ≡ K' [MOD 3 ^ P]` then rows `0..P` of `4 ^ K` and `4 ^ K'` coincide.
(Row `P + 1` is the first row the class does not fix — that is the odometer law of §3.)  LABEL: NEW -/
theorem op114_c3_class (P K K' : Nat) (h : K % 3 ^ P = K' % 3 ^ P) (p : Nat) (hp : p ≤ P) :
    digit3 (4 ^ K) p = digit3 (4 ^ K') p := by
  have hm : 3 ^ (p + 1) ∣ 3 ^ (P + 1) := Nat.pow_dvd_pow 3 (by omega)
  have hm1 : 1 < 3 ^ (p + 1) := by
    have hp : 0 < 3 ^ p := Nat.pow_pos (by decide)
    have h := Nat.pow_succ 3 p
    omega
  have h1 := Nat.div_add_mod K (3 ^ P)
  have h2 := Nat.div_add_mod K' (3 ^ P)
  have h3 : K + 3 ^ P * (K' / 3 ^ P) = K' + 3 ^ P * (K / 3 ^ P) := by omega
  have e1 : 4 ^ (K + 3 ^ P * (K' / 3 ^ P)) % 3 ^ (p + 1) = 4 ^ K % 3 ^ (p + 1) :=
    op114_c3_shift P K _ _ hm hm1
  have e2 : 4 ^ (K' + 3 ^ P * (K / 3 ^ P)) % 3 ^ (p + 1) = 4 ^ K' % 3 ^ (p + 1) :=
    op114_c3_shift P K' _ _ hm hm1
  have e3 : 4 ^ (K + 3 ^ P * (K' / 3 ^ P)) = 4 ^ (K' + 3 ^ P * (K / 3 ^ P)) := congrArg (4 ^ ·) h3
  rw [op114_c3_oracle, op114_c3_oracle, ← e1, ← e2, e3]

/-- **PRUNING COROLLARY**: `4 ^ K` is quiet below row `P + 1` if and only if `4 ^ c` is, where `c = K % 3 ^ P`
is the class of `K` — a quiet power lives in one of the survivor classes of depth `P`.  LABEL: NEW -/
theorem op114_c3_prune (P K : Nat) :
    op114_c3_quietBelow (4 ^ K) (P + 1) ↔ op114_c3_quietBelow (4 ^ (K % 3 ^ P)) (P + 1) := by
  have hcls : K % 3 ^ P = (K % 3 ^ P) % 3 ^ P := (Nat.mod_mod_of_dvd K (Nat.dvd_refl (3 ^ P))).symm
  constructor
  · intro hq p hp
    rw [← op114_c3_class P K (K % 3 ^ P) hcls p (by omega)]; exact hq p hp
  · intro hq p hp
    rw [op114_c3_class P K (K % 3 ^ P) hcls p (by omega)]; exact hq p hp

/-! ## 3. The odometer law and the two-of-three-lifts law -/

/-- Every power of 4 is `1` modulo `3`.  LABEL: NEW -/
theorem op114_c3_pow_mod_three (K : Nat) : 4 ^ K % 3 = 1 := by
  rw [Nat.pow_mod, show (4 % 3 : Nat) = 1 by decide, Nat.one_pow, Nat.mod_eq_of_lt (by decide)]

/-- Row `P + 1` of a lift whose value has the form `4 ^ c + 3 ^ (P + 1) * u`: it is row `P + 1` of `4 ^ c`
advanced by `u` (modulo 3).  LABEL: NEW -/
theorem op114_c3_lift_digit (P c k u : Nat) (hval : 4 ^ (c + k * 3 ^ P) = 4 ^ c + 3 ^ (P + 1) * u)
    (hu : u % 3 = k % 3) : digit3 (4 ^ (c + k * 3 ^ P)) (P + 1) = (digit3 (4 ^ c) (P + 1) + k) % 3 := by
  have hpos : 0 < 3 ^ (P + 1) := Nat.pow_pos (by decide)
  show (4 ^ (c + k * 3 ^ P) / 3 ^ (P + 1)) % 3 = (4 ^ c / 3 ^ (P + 1) % 3 + k) % 3
  rw [hval, Nat.add_mul_div_left _ _ hpos, Nat.add_mod, hu,
    Nat.add_mod (4 ^ c / 3 ^ (P + 1) % 3) k 3, Nat.mod_mod]

/-- **THE ODOMETER LAW**: for `s < 3`, row `P + 1` of the lift `4 ^ (c + s * 3 ^ P)` is row `P + 1` of `4 ^ c`
advanced by exactly `s` (modulo 3); rows `0..P` do not move (class lemma).  LABEL: NEW -/
theorem op114_c3_odometer (P c s : Nat) (hs : s < 3) :
    digit3 (4 ^ (c + s * 3 ^ P)) (P + 1) = (digit3 (4 ^ c) (P + 1) + s) % 3 := by
  obtain ⟨h, hh, hh3⟩ := op114_c3_lte_unit P
  have hp : 4 ^ c % 3 = 1 := op114_c3_pow_mod_three c
  have hh' : 4 ^ (3 ^ P) = 1 + 3 ^ (P + 1) * h := by rw [hh, Nat.mul_comm, Nat.add_comm]
  have hpow : ∀ k : Nat, 4 ^ (c + k * 3 ^ P) = 4 ^ c * (4 ^ (3 ^ P)) ^ k := by
    intro k; rw [Nat.mul_comm k (3 ^ P), ← Nat.pow_mul, ← Nat.pow_add]
  have hsq : (1 + 3 ^ (P + 1) * h) * (1 + 3 ^ (P + 1) * h) = 1 + 2 * (3 ^ (P + 1) * h) + (3 ^ (P + 1) * h) * (3 ^ (P + 1) * h) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  have hp0 : (3 ^ (P + 1)) % 3 = 0 := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ P) 3, Nat.mul_mod_right]
  have hm1 : (h * 4 ^ c) % 3 = 1 := by
    simp only [Nat.mul_mod, Nat.mod_mod, hh3, hp, Nat.mod_eq_of_lt (by decide : (1 : Nat) < 3), Nat.mul_one,
      Nat.one_mul]
  have hm2 : (2 * h * 4 ^ c + 3 ^ (P + 1) * (h * h * 4 ^ c)) % 3 = 2 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, hp0, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, hp,
      Nat.mod_eq_of_lt (by decide : (1 : Nat) < 3), Nat.mul_one, Nat.one_mul, hh3,
      Nat.mod_eq_of_lt (by decide : (2 : Nat) < 3)]
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · exact op114_c3_lift_digit P c 0 0 (by simp) (by decide)
  · refine op114_c3_lift_digit P c 1 (h * 4 ^ c) ?_ ?_
    · rw [hpow 1, Nat.pow_one, hh', Nat.mul_add, Nat.mul_one]
      rw [show 4 ^ c * (3 ^ (P + 1) * h) = 3 ^ (P + 1) * (h * 4 ^ c) by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]]
    · rw [hm1]
  · refine op114_c3_lift_digit P c 2 (2 * h * 4 ^ c + 3 ^ (P + 1) * (h * h * 4 ^ c)) ?_ ?_
    · rw [hpow 2, Nat.pow_succ, Nat.pow_one, hh', hsq, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rw [show 4 ^ c * (2 * (3 ^ (P + 1) * h)) = 3 ^ (P + 1) * (2 * h * 4 ^ c) by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]]
      rw [show 4 ^ c * ((3 ^ (P + 1) * h) * (3 ^ (P + 1) * h)) = 3 ^ (P + 1) * (3 ^ (P + 1) * (h * h * 4 ^ c)) by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]]
      rw [Nat.mul_add, Nat.add_assoc]
    · rw [hm2]

/-- **THE TWO-OF-THREE-LIFTS LAW**: of the three lifts `c + s * 3 ^ P` (`s = 0, 1, 2`) of any class `c`, exactly
one has a `2` in row `P + 1`.  LABEL: NEW -/
theorem op114_c3_two_of_three (P c : Nat) :
    ∃ d, d < 3 ∧ ∀ s, s < 3 → (digit3 (4 ^ (c + s * 3 ^ P)) (P + 1) = 2 ↔ s = d) := by
  have hb : digit3 (4 ^ c) (P + 1) < 3 := Nat.mod_lt (4 ^ c / 3 ^ (P + 1)) (by decide)
  obtain ⟨D, hD⟩ : ∃ D, digit3 (4 ^ c) (P + 1) = D := ⟨_, rfl⟩
  refine ⟨(2 + 3 - D) % 3, by omega, ?_⟩
  intro s hs
  rw [op114_c3_odometer P c s hs, hD]
  constructor
  · intro h
    have : s % 3 = (2 + 3 - D) % 3 := by omega
    omega
  · intro h
    rw [h]
    omega

/-- Corollary in quietness form: if `4 ^ c` is quiet below row `P + 1`, exactly two of its three lifts are quiet
below row `P + 2` (the lift `d` is the one that dies).  LABEL: NEW -/
theorem op114_c3_two_of_three_quiet (P c : Nat) (hc : op114_c3_quietBelow (4 ^ c) (P + 1)) :
    ∃ d, d < 3 ∧ ∀ s, s < 3 → (op114_c3_quietBelow (4 ^ (c + s * 3 ^ P)) (P + 2) ↔ s ≠ d) := by
  obtain ⟨d, hd, hrow⟩ := op114_c3_two_of_three P c
  refine ⟨d, hd, fun s hs => ?_⟩
  have hlow : ∀ p, p ≤ P → digit3 (4 ^ (c + s * 3 ^ P)) p = digit3 (4 ^ c) p := by
    intro p hp
    exact op114_c3_class P (c + s * 3 ^ P) c (by simp [Nat.add_mul_mod_self_left]) p hp
  constructor
  · intro hq sdef
    rw [sdef] at hq
    exact hq (P + 1) (by omega) ((hrow d hd).mpr rfl)
  · intro hne p hp
    by_cases hpl : p ≤ P
    · rw [hlow p hpl]; exact hc p (by omega)
    · have hpe : p = P + 1 := by omega
      rw [hpe]
      intro htwo
      exact hne ((hrow s hs).1 htwo)

/-! ## 4. Residue splitting: an oracle the kernel can evaluate

The kernel evaluates `n ^ k` only for `k ≤ 256` (its exponentiation threshold); every exponent below is at most
`256`, and the exponent `K` of `4 ^ K` is split into its bytes.  All lemmas of this section are for `K < 2 ^ 32`. -/

/-- `4 ^ 256 % M`.  LABEL: NEW -/
def op114_c3_b1 (M : Nat) : Nat := 4 ^ 256 % M
/-- `4 ^ 65536 % M` (two bytes).  LABEL: NEW -/
def op114_c3_b2 (M : Nat) : Nat := op114_c3_b1 M ^ 256 % M
/-- `4 ^ 16777216 % M` (three bytes).  LABEL: NEW -/
def op114_c3_b3 (M : Nat) : Nat := op114_c3_b2 M ^ 256 % M

/-- The residue of `4 ^ K` modulo `M` through the bytes of `K` (every exponent at most `256`).  LABEL: NEW -/
def op114_c3_res (M K : Nat) : Nat :=
  ((op114_c3_b3 M ^ (K / 16777216) % M) * (op114_c3_b2 M ^ (K / 65536 % 256) % M) *
    (op114_c3_b1 M ^ (K / 256 % 256) % M) * (4 ^ (K % 256) % M)) % M

/-- The second byte constant is `4 ^ 65536 % M`.  LABEL: NEW -/
theorem op114_c3_b2_eq (M : Nat) : op114_c3_b2 M = 4 ^ 65536 % M := by
  rw [op114_c3_b2, op114_c3_b1, ← Nat.pow_mod (4 ^ 256) 256 M, ← Nat.pow_mul 4 256 256]

/-- The third byte constant is `4 ^ 16777216 % M`.  LABEL: NEW -/
theorem op114_c3_b3_eq (M : Nat) : op114_c3_b3 M = 4 ^ 16777216 % M := by
  rw [op114_c3_b3, op114_c3_b2_eq, ← Nat.pow_mod (4 ^ 65536) 256 M, ← Nat.pow_mul 4 65536 256]

/-- **RESIDUE SPLITTING IS EXACT**: for `K < 2 ^ 32`, `op114_c3_res M K = 4 ^ K % M`.  LABEL: NEW -/
theorem op114_c3_res_eq (M K : Nat) (hK : K < 4294967296) : op114_c3_res M K = 4 ^ K % M := by
  have hprod : ∀ x y z w : Nat, (x * y * z * w) % M = (x % M * (y % M) * (z % M) * (w % M)) % M := by
    intro x y z w; simp only [Nat.mul_mod, Nat.mod_mod]
  have hfac : ∀ e q : Nat, q < 256 → (4 ^ (e * q) % M) = (4 ^ e % M) ^ q % M := by
    intro e q hq; rw [Nat.pow_mul, Nat.pow_mod]
  have hgen : ∀ a b c d : Nat, K = 16777216 * a + 65536 * b + 256 * c + d → a < 256 → b < 256 → c < 256 →
      4 ^ K % M = (op114_c3_b3 M ^ a % M * (op114_c3_b2 M ^ b % M) * (op114_c3_b1 M ^ c % M) * (4 ^ d % M)) % M := by
    intro a b c d hKdec ha hb hc
    rw [hKdec, Nat.pow_add, Nat.pow_add, Nat.pow_add, hprod, hfac 16777216 _ ha, hfac 65536 _ hb,
      hfac 256 _ hc, ← op114_c3_b3_eq M, ← op114_c3_b2_eq M, ← op114_c3_b1]
  rw [hgen (K / 16777216) (K / 65536 % 256) (K / 256 % 256) (K % 256) (by omega) (by omega) (by omega) (by omega)]
  rfl

/-- **THE ORACLE IN RESIDUE FORM**: for `p ≤ R`, row `p` of `4 ^ K` is read off the single residue of `4 ^ K`
modulo `3 ^ (R + 1)`.  LABEL: NEW -/
theorem op114_c3_row_res (K p R : Nat) (hK : K < 4294967296) (hp : p ≤ R) :
    digit3 (4 ^ K) p = op114_c3_res (3 ^ (R + 1)) K / 3 ^ p % 3 := by
  have hd : 3 ^ (p + 1) ∣ 3 ^ (R + 1) := Nat.pow_dvd_pow 3 (by omega)
  rw [op114_c3_oracle, op114_c3_res_eq _ _ hK, op114_c3_oracle_digit (4 ^ K % 3 ^ (R + 1)) p,
    Nat.mod_mod_of_dvd (4 ^ K) hd]

/-! ## 5. The survivor classes -/

/-- Row `m + 1` of `4 ^ K` is not `2` (the oracle form of the lifting test).  LABEL: NEW -/
def op114_c3_survives (m K : Nat) : Bool :=
  decide (op114_c3_res (3 ^ (m + 1 + 1)) K / 3 ^ (m + 1) % 3 ≠ 2)

theorem op114_c3_survives_iff (m K : Nat) (hK : K < 4294967296) :
    op114_c3_survives m K = true ↔ digit3 (4 ^ K) (m + 1) ≠ 2 := by
  rw [op114_c3_survives, decide_eq_true_eq, op114_c3_row_res K (m + 1) (m + 1) hK (Nat.le_refl (m + 1))]

/-- The three lifts `c`, `c + 3 ^ m`, `c + 2 * 3 ^ m` of every element of `l`.  LABEL: NEW -/
def op114_c3_lifts (m : Nat) (l : List Nat) : List Nat :=
  l.flatMap fun c => [c, c + 3 ^ m, c + 2 * 3 ^ m]

/-- **THE SURVIVOR CLASSES** `C_m`: the classes `c < 3 ^ m` whose power `4 ^ c` is quiet below row `m + 1`,
computed from `C_0 = {0}` by lifting and keeping exactly the rows that are not `2` (the two-of-three law).  LABEL: NEW -/
def op114_c3_classes : Nat → List Nat
  | 0 => [0]
  | m + 1 => (op114_c3_lifts m (op114_c3_classes m)).filter (op114_c3_survives m)

/-- Every survivor class is below `3 ^ m` and its power is quiet below row `m + 1`.  LABEL: NEW -/
theorem op114_c3_classes_quiet (m : Nat) : 3 ^ m < 4294967296 →
    ∀ c ∈ op114_c3_classes m, c < 3 ^ m ∧ op114_c3_quietBelow (4 ^ c) (m + 1) := by
  induction m with
  | zero =>
    intro _ c hc
    have hc0 : c = 0 := List.mem_singleton.1 hc
    subst hc0
    refine ⟨by simp [Nat.pow_zero], ?_⟩
    intro p hp
    have hp0 : p = 0 := by omega
    subst hp0
    decide
  | succ m ih =>
    intro hm c hc
    have hm' : 3 ^ m < 4294967296 := by
      have hpow : (3 : Nat) ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hpow : (3 : Nat) ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [op114_c3_classes, List.mem_filter] at hc
    obtain ⟨hc', hsurv⟩ := hc
    rw [op114_c3_lifts, List.mem_flatMap] at hc'
    obtain ⟨c', hc'', hmem⟩ := hc'
    obtain ⟨hc'lt, hc'q⟩ := ih hm' c' hc''
    obtain ⟨s, hs, hsc⟩ : ∃ s, s < 3 ∧ c = c' + s * 3 ^ m := by
      rcases List.mem_cons.1 hmem with h | h
      · exact ⟨0, by decide, by rw [h, Nat.zero_mul, Nat.add_zero]⟩
      · rcases List.mem_cons.1 h with h | h
        · exact ⟨1, by decide, by rw [h, Nat.one_mul]⟩
        · exact ⟨2, by decide, by rw [List.mem_singleton.1 h]⟩
    subst hsc
    have hle : s * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by omega, ?_⟩
    intro p hp
    by_cases hpm : p ≤ m
    · rw [op114_c3_class m (c' + s * 3 ^ m) c' (Nat.add_mul_mod_self_right c' s (3 ^ m)) p hpm]
      exact hc'q p (by omega)
    · have hpe : p = m + 1 := by omega
      rw [hpe]
      exact (op114_c3_survives_iff m _ (by omega)).1 hsurv

/-- **THE SURVIVOR-CLASS PRUNING LAW**: if `4 ^ K` is quiet below row `m + 1` then the class `K % 3 ^ m` of `K`
is one of the survivor classes `C_m` — a power that is quiet in rows `0..m` lives in a survivor class.  LABEL: NEW -/
theorem op114_c3_prune_classes (m : Nat) : 3 ^ (m + 1) < 4294967296 →
    ∀ K : Nat, op114_c3_quietBelow (4 ^ K) (m + 1) → K % 3 ^ m ∈ op114_c3_classes m := by
  induction m with
  | zero => intro _ K _; simp [op114_c3_classes, Nat.mod_one]
  | succ m ih =>
    intro hm K h
    have hm' : 3 ^ (m + 1) < 4294967296 := by
      have hpow : (3 : Nat) ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hq : op114_c3_quietBelow (4 ^ K) (m + 1) := fun p hp => h p (by omega)
    have hprev := ih hm' K hq
    have hmod : K % 3 ^ (m + 1) % 3 ^ m = K % 3 ^ m := Nat.mod_mod_of_dvd K (Nat.pow_dvd_pow 3 (by omega))
    have hlt : K % 3 ^ (m + 1) < 3 ^ (m + 1) := Nat.mod_lt K (Nat.pow_pos (by decide))
    have hpow : (3 : Nat) ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 3 ^ m := Nat.pow_pos (by decide)
    have hs : K % 3 ^ (m + 1) / 3 ^ m < 3 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    have hsplit : K % 3 ^ m + K % 3 ^ (m + 1) / 3 ^ m * 3 ^ m = K % 3 ^ (m + 1) := by
      have hd := Nat.div_add_mod (K % 3 ^ (m + 1)) (3 ^ m)
      rw [hmod, Nat.mul_comm] at hd
      rw [Nat.add_comm]
      exact hd
    have hliftq : op114_c3_quietBelow (4 ^ (K % 3 ^ m + K % 3 ^ (m + 1) / 3 ^ m * 3 ^ m)) (m + 2) := by
      intro p hp
      rw [hsplit, op114_c3_class (m + 1) (K % 3 ^ (m + 1)) K (Nat.mod_mod_of_dvd K (Nat.dvd_refl _)) p (by omega)]
      exact h p (by omega)
    have hsurv : op114_c3_survives m (K % 3 ^ m + K % 3 ^ (m + 1) / 3 ^ m * 3 ^ m) = true := by
      rw [op114_c3_survives_iff m _ (by omega)]
      exact hliftq (m + 1) (by omega)
    rw [← hsplit, op114_c3_classes, List.mem_filter, op114_c3_lifts, List.mem_flatMap]
    refine ⟨⟨K % 3 ^ m, hprev, ?_⟩, hsurv⟩
    generalize hA : K % 3 ^ (m + 1) / 3 ^ m = A at hs ⊢
    rcases (by omega : A = 0 ∨ A = 1 ∨ A = 2) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero]; exact List.mem_cons.2 (Or.inl rfl)
    · simp only [Nat.one_mul]; exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
    · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))))

/-- The powers `3 ^ m`, `3 ^ (m + 1)`, `3 ^ (m + 1 + 1)` in the form the arithmetic tactics read them.  LABEL: NEW -/
theorem op114_c3_pow_pos (m : Nat) : 0 < 3 ^ m := Nat.pow_pos (by decide)
theorem op114_c3_pow_succ (m : Nat) : (3 : Nat) ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]

/-- `3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1)` in the form the arithmetic tactics read it.  LABEL: NEW -/
theorem op114_c3_pow_succ2 (m : Nat) : (3 : Nat) ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Bounds used for every lift: `c < 3 ^ m`, `s < 3`, `3 ^ (m + 1 + 1) < 2 ^ 32`.  LABEL: NEW -/
theorem op114_c3_lift_bounds (m : Nat) (hm : 3 ^ (m + 1 + 1) < 4294967296) {c s : Nat} (hc : c < 3 ^ m) (hs : s < 3) :
    c + s * 3 ^ m < 3 ^ (m + 1) ∧ c + s * 3 ^ m < 4294967296 := by
  have hle : s * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ (by omega)
  have h1 := op114_c3_pow_succ m
  have h2 := op114_c3_pow_succ2 m
  omega

/-- Membership in the survivor classes is quietness: for `c ∈ C_m` and `s < 3`, the lift `c + s * 3 ^ m` lies in
`C_(m + 1)` exactly when its power is quiet below row `m + 2`.  LABEL: NEW -/
theorem op114_c3_mem_classes_iff (m : Nat) (hm : 3 ^ (m + 1 + 1) < 4294967296) {c : Nat} (hc : c ∈ op114_c3_classes m)
    (s : Nat) (hs : s < 3) :
    c + s * 3 ^ m ∈ op114_c3_classes (m + 1) ↔ op114_c3_quietBelow (4 ^ (c + s * 3 ^ m)) (m + 2) := by
  have hclt : c < 3 ^ m :=
    (op114_c3_classes_quiet m (by have h := op114_c3_pow_succ m; omega) c hc).1
  have hb := op114_c3_lift_bounds m hm hclt hs
  constructor
  · intro hmem
    exact (op114_c3_classes_quiet (m + 1) (by have h := op114_c3_pow_succ2 m; omega) _ hmem).2
  · intro hq
    have hmem := op114_c3_prune_classes (m + 1) hm _ hq
    rwa [Nat.mod_eq_of_lt hb.1] at hmem

/-- **TWO-OF-THREE FOR THE CLASSES**: every class `c ∈ C_m` has exactly two lifts `c + s * 3 ^ m` in `C_(m + 1)`
(the lift `d` is the one that dies).  LABEL: NEW -/
theorem op114_c3_classes_two_of_three (m : Nat) (hm : 3 ^ (m + 1 + 1) < 4294967296) {c : Nat} (hc : c ∈ op114_c3_classes m) :
    ∃ d, d < 3 ∧ ∀ s, s < 3 → (c + s * 3 ^ m ∈ op114_c3_classes (m + 1) ↔ s ≠ d) := by
  have hq : op114_c3_quietBelow (4 ^ c) (m + 1) :=
    (op114_c3_classes_quiet m (by have h := op114_c3_pow_succ m; omega) c hc).2
  obtain ⟨d, hd, hq'⟩ := op114_c3_two_of_three_quiet m c hq
  exact ⟨d, hd, fun s hs => by rw [op114_c3_mem_classes_iff m hm hc s hs]; exact hq' s hs⟩

/-- Filtering after lifting is filtering inside the lifts.  LABEL: NEW -/
theorem op114_c3_filter_flatMap (p : Nat → Bool) (l : List Nat) (f : Nat → List Nat) :
    List.filter p (l.flatMap f) = l.flatMap fun a => List.filter p (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, ih]

/-- A list of two-element lists has twice the length (summed lengths).  LABEL: NEW -/
theorem op114_c3_sum_const (g : Nat → List Nat) : ∀ l : List Nat, (∀ a ∈ l, (g a).length = 2) →
    (l.map (fun a => (g a).length)).sum = 2 * l.length := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih (fun b hb => h b (List.mem_cons.2 (Or.inr hb))), h a (List.mem_cons.2 (Or.inl rfl))]
    omega

/-- **THE SURVIVOR TREE IS A FULL BINARY TREE**: there are exactly `2 ^ m` survivor classes at depth `m`.  LABEL: NEW -/
theorem op114_c3_classes_length (m : Nat) : 3 ^ (m + 1 + 1) < 4294967296 → (op114_c3_classes m).length = 2 ^ m := by
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hm' : 3 ^ (m + 1 + 1) < 4294967296 := by
      have h := op114_c3_pow_succ2 (m + 1)
      omega
    have hkey : ∀ c ∈ op114_c3_classes m,
        (([c, c + 3 ^ m, c + 2 * 3 ^ m] : List Nat).filter (op114_c3_survives m)).length = 2 := by
      intro c hc
      obtain ⟨d, hd, hrow⟩ := op114_c3_two_of_three m c
      have hclt : c < 3 ^ m :=
        (op114_c3_classes_quiet m (by have h := op114_c3_pow_succ m; omega) c hc).1
      have h32 : ∀ s : Nat, s < 3 → c + s * 3 ^ m < 4294967296 := fun s hs =>
        (op114_c3_lift_bounds m hm' hclt hs).2
      have hs : ∀ s : Nat, s < 3 → (op114_c3_survives m (c + s * 3 ^ m) = true ↔ s ≠ d) := by
        intro s hs3
        rw [op114_c3_survives_iff m _ (h32 s hs3)]
        exact not_congr (hrow s hs3)
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
      · have e0 : op114_c3_survives m c = false := by
          have h := hs 0 (by decide)
          rw [Nat.zero_mul, Nat.add_zero] at h
          rw [← Bool.not_eq_true]
          intro ht; exact (h.1 ht) rfl
        have e1 : op114_c3_survives m (c + 3 ^ m) = true := by
          have h := hs 1 (by decide)
          rw [Nat.one_mul] at h
          exact h.2 (by decide)
        have e2 : op114_c3_survives m (c + 2 * 3 ^ m) = true := (hs 2 (by decide)).2 (by decide)
        rw [List.filter_cons, e0, List.filter_cons, e1, List.filter_cons, e2, if_neg (by decide : ¬ ((false : Bool) = true)), if_pos rfl, if_pos rfl, List.filter_nil, List.length_cons, List.length_cons, List.length_nil]
      · have e0 : op114_c3_survives m c = true := by
          have h := hs 0 (by decide)
          rw [Nat.zero_mul, Nat.add_zero] at h
          exact h.2 (by decide)
        have e1 : op114_c3_survives m (c + 3 ^ m) = false := by
          have h := hs 1 (by decide)
          rw [Nat.one_mul] at h
          rw [← Bool.not_eq_true]
          intro ht; exact (h.1 ht) rfl
        have e2 : op114_c3_survives m (c + 2 * 3 ^ m) = true := (hs 2 (by decide)).2 (by decide)
        rw [List.filter_cons, e0, List.filter_cons, e1, List.filter_cons, e2, if_pos rfl, if_neg (by decide : ¬ ((false : Bool) = true)), if_pos rfl, List.filter_nil, List.length_cons, List.length_cons, List.length_nil]
      · have e0 : op114_c3_survives m c = true := by
          have h := hs 0 (by decide)
          rw [Nat.zero_mul, Nat.add_zero] at h
          exact h.2 (by decide)
        have e1 : op114_c3_survives m (c + 3 ^ m) = true := by
          have h := hs 1 (by decide)
          rw [Nat.one_mul] at h
          exact h.2 (by decide)
        have e2 : op114_c3_survives m (c + 2 * 3 ^ m) = false := by
          have h := hs 2 (by decide)
          rw [← Bool.not_eq_true]
          intro ht; exact (h.1 ht) rfl
        rw [List.filter_cons, e0, List.filter_cons, e1, List.filter_cons, e2, if_pos rfl, if_pos rfl, if_neg (by decide : ¬ ((false : Bool) = true)), List.filter_nil, List.length_cons, List.length_cons, List.length_nil]
    have hlen := ih hm'
    rw [op114_c3_classes, op114_c3_lifts, op114_c3_filter_flatMap, List.length_flatMap, op114_c3_sum_const _ _ hkey,
      hlen, Nat.pow_succ]
    omega

/-! ## 6. A kernel-checked finite piece of the target

Every `4 ^ K` with `5 ≤ K < 3 ^ 16` has a ternary digit 2.  The proof is the pruning law of §5 at depth 7 (a
`K` with quiet rows `0..16` has its class `K % 3 ^ 7` among the 128 survivor classes `C_7`) followed, for each of
the 128 classes `c`, by one kernel evaluation of its `3 ^ 9` lifts `c + 3 ^ 7 t`, `t < 3 ^ 9`: the rows `0..15`
are read from one residue (the guard), and a `2` is exhibited in rows `16..63` (the certificate).  Every exponent
in these evaluations is at most `256` (§4). -/

/-- Rows `0..3` of `x` contain no digit `2`.  LABEL: NEW -/
def op114_c3_quiet4 (x : Nat) : Bool :=
  (x % 3 != 2) && (x / 3 % 3 != 2) && (x / 9 % 3 != 2) && (x / 27 % 3 != 2)

/-- Rows `0..4k-1` of `x` contain no digit `2` (four rows per step).  LABEL: NEW -/
def op114_c3_quietRows : Nat → Nat → Bool
  | _, 0 => true
  | x, k + 1 => op114_c3_quiet4 x && op114_c3_quietRows (x / 81) k

theorem op114_c3_quiet4_iff (x : Nat) : op114_c3_quiet4 x = true ↔ ∀ p, p < 4 → digit3 x p ≠ 2 := by
  have e0 : (3 : Nat) ^ 0 = 1 := Nat.pow_zero 3
  have e1 : (3 : Nat) ^ 1 = 3 := Nat.pow_one 3
  have e2 : (3 : Nat) ^ 2 = 9 := by decide
  have e3 : (3 : Nat) ^ 3 = 27 := by decide
  have d0 : digit3 x 0 = x % 3 := by show x / 3 ^ 0 % 3 = x % 3; rw [e0, Nat.div_one]
  have d1 : digit3 x 1 = x / 3 % 3 := by show x / 3 ^ 1 % 3 = x / 3 % 3; rw [e1]
  have d2 : digit3 x 2 = x / 9 % 3 := by show x / 3 ^ 2 % 3 = x / 9 % 3; rw [e2]
  have d3 : digit3 x 3 = x / 27 % 3 := by show x / 3 ^ 3 % 3 = x / 27 % 3; rw [e3]
  constructor
  · intro h p hp
    simp only [op114_c3_quiet4, Bool.and_eq_true, bne_iff_ne] at h
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · rw [d0]; exact h.1.1.1
    · rw [d1]; exact h.1.1.2
    · rw [d2]; exact h.1.2
    · rw [d3]; exact h.2
  · intro h
    simp only [op114_c3_quiet4, Bool.and_eq_true, bne_iff_ne]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [← d0]; exact h 0 (by decide)
    · rw [← d1]; exact h 1 (by decide)
    · rw [← d2]; exact h 2 (by decide)
    · rw [← d3]; exact h 3 (by decide)

/-- `op114_c3_quietRows x k` holds exactly when rows `0..4k-1` of `x` contain no `2`.  LABEL: NEW -/
theorem op114_c3_quietRows_iff : ∀ (k x : Nat), op114_c3_quietRows x k = true ↔ ∀ p, p < 4 * k → digit3 x p ≠ 2 := by
  intro k
  induction k with
  | zero => intro x; simp [op114_c3_quietRows]
  | succ k ih =>
    intro x
    simp only [op114_c3_quietRows, Bool.and_eq_true]
    rw [ih (x / 81), op114_c3_quiet4_iff]
    constructor
    · rintro ⟨h4, hk⟩ p hp
      rcases (by omega : p < 4 ∨ 4 ≤ p) with h | h
      · exact h4 p h
      have hq : digit3 (x / 81) (p - 4) = digit3 x p := by
        show x / 81 / 3 ^ (p - 4) % 3 = x / 3 ^ p % 3
        rw [Nat.div_div_eq_div_mul, show (81 : Nat) = 3 ^ 4 by decide, ← Nat.pow_add,
          show (4 : Nat) + (p - 4) = p by omega]
      rw [← hq]; exact hk (p - 4) (by omega)
    · intro h
      refine ⟨fun p hp => h p (by omega), fun q hq => ?_⟩
      have hq' : digit3 (x / 81) q = digit3 x (q + 4) := by
        show x / 81 / 3 ^ q % 3 = x / 3 ^ (q + 4) % 3
        rw [Nat.div_div_eq_div_mul, show (81 : Nat) = 3 ^ 4 by decide, ← Nat.pow_add, Nat.add_comm 4 q]
      rw [hq']; exact h (q + 4) (by omega)

/-! The finite check uses two residues only, with their byte constants written as numerals (so the kernel never
recomputes them): every exponent below is at most `256`. -/

/-- `3 ^ 16` as a numeral.  LABEL: NEW -/
theorem op114_c3_pow16 : (3 : Nat) ^ 16 = 43046721 := by decide
/-- `3 ^ 64` as a numeral.  LABEL: NEW -/
theorem op114_c3_pow64 : (3 : Nat) ^ 64 = 3433683820292512484657849089281 := by decide

/-- `4 ^ 256 % 3 ^ 16`.  LABEL: NEW -/
def op114_c3_b16_1 : Nat := 11537923
/-- `4 ^ 65536 % 3 ^ 16`.  LABEL: NEW -/
def op114_c3_b16_2 : Nat := 24396817
/-- `4 ^ 256 % 3 ^ 64`.  LABEL: NEW -/
def op114_c3_b64_1 : Nat := 1859164258387259414672723559064
/-- `4 ^ 65536 % 3 ^ 64`.  LABEL: NEW -/
def op114_c3_b64_2 : Nat := 709841238278275502714477028415

/-- The byte constants are what they claim (kernel-checked).  LABEL: NEW -/
theorem op114_c3_bytes_eq :
    (op114_c3_b16_1 : Nat) = 4 ^ 256 % 43046721 ∧ op114_c3_b16_2 = (4 ^ 256 % 43046721) ^ 256 % 43046721 ∧
      op114_c3_b64_1 = 4 ^ 256 % 3433683820292512484657849089281 ∧
      op114_c3_b64_2 = (4 ^ 256 % 3433683820292512484657849089281) ^ 256 % 3433683820292512484657849089281 := by
  decide

/-- Residue of `4 ^ K` modulo `3 ^ 16` through the bytes of `K`.  LABEL: NEW -/
def op114_c3_res16 (K : Nat) : Nat :=
  ((op114_c3_b16_2 ^ (K / 65536) % 43046721) * (op114_c3_b16_1 ^ (K / 256 % 256) % 43046721) * (4 ^ (K % 256) % 43046721)) % 43046721

/-- Residue of `4 ^ K` modulo `3 ^ 64` through the bytes of `K`.  LABEL: NEW -/
def op114_c3_res64 (K : Nat) : Nat :=
  ((op114_c3_b64_2 ^ (K / 65536) % 3433683820292512484657849089281) * (op114_c3_b64_1 ^ (K / 256 % 256) % 3433683820292512484657849089281) * (4 ^ (K % 256) % 3433683820292512484657849089281)) % 3433683820292512484657849089281

/-- Both residues are exact for `K < 2 ^ 24`.  LABEL: NEW -/
theorem op114_c3_res16_res64_eq (K : Nat) (hK : K < 16777216) :
    op114_c3_res16 K = 4 ^ K % 43046721 ∧ op114_c3_res64 K = 4 ^ K % 3433683820292512484657849089281 := by
  have hb := op114_c3_bytes_eq
  have hKdec : K = 65536 * (K / 65536) + 256 * (K / 256 % 256) + K % 256 := by omega
  have ha : K / 65536 < 256 := by omega
  have hb' : K / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have hprod : ∀ x y z M : Nat, (x * y * z) % M = (x % M * (y % M) * (z % M)) % M := by
    intro x y z M; simp only [Nat.mul_mod, Nat.mod_mod]
  have hfac : ∀ e q M : Nat, q < 256 → (4 ^ (e * q) % M) = (4 ^ e % M) ^ q % M := by
    intro e q M hq; rw [Nat.pow_mul, Nat.pow_mod]
  have hgen : ∀ M a b d : Nat, K = 65536 * a + 256 * b + d → a < 256 → b < 256 →
      4 ^ K % M = ((4 ^ 65536 % M) ^ a % M * ((4 ^ 256 % M) ^ b % M) * (4 ^ d % M)) % M := by
    intro M a b d hKdec ha hb
    rw [hKdec, Nat.pow_add, Nat.pow_add, hprod, hfac 65536 _ _ ha, hfac 256 _ _ hb]
  have h65536 : ∀ M : Nat, (4 ^ 65536 % M) = ((4 ^ 256 % M) ^ 256 % M) := by
    intro M; rw [show (65536 : Nat) = 256 * 256 by decide, Nat.pow_mul, Nat.pow_mod]
  constructor
  · rw [op114_c3_res16, ← op114_c3_pow16]
    rw [hgen _ (K / 65536) (K / 256 % 256) (K % 256) hKdec ha hb', h65536, hb.1, hb.2.1] <;> rw [← op114_c3_pow16]
  · rw [op114_c3_res64, ← op114_c3_pow64]
    rw [hgen _ (K / 65536) (K / 256 % 256) (K % 256) hKdec ha hb', h65536, hb.2.2.1, hb.2.2.2] <;> rw [← op114_c3_pow64]

/-- Rows `0..15` of `4 ^ K` from the residue modulo `3 ^ 16`.  LABEL: NEW -/
theorem op114_c3_row_res16 (K p : Nat) (hK : K < 16777216) (hp : p ≤ 15) :
    digit3 (4 ^ K) p = op114_c3_res16 K / 3 ^ p % 3 := by
  have hd : 3 ^ (p + 1) ∣ 3 ^ 16 := Nat.pow_dvd_pow 3 (by omega)
  rw [op114_c3_oracle, (op114_c3_res16_res64_eq K hK).1, op114_c3_oracle_digit (4 ^ K % 43046721) p,
    ← op114_c3_pow16, Nat.mod_mod_of_dvd (4 ^ K) hd]

/-- Rows `0..63` of `4 ^ K` from the residue modulo `3 ^ 64`.  LABEL: NEW -/
theorem op114_c3_row_res64 (K p : Nat) (hK : K < 16777216) (hp : p ≤ 63) :
    digit3 (4 ^ K) p = op114_c3_res64 K / 3 ^ p % 3 := by
  have hd : 3 ^ (p + 1) ∣ 3 ^ 64 := Nat.pow_dvd_pow 3 (by omega)
  rw [op114_c3_oracle, (op114_c3_res16_res64_eq K hK).2, op114_c3_oracle_digit (4 ^ K % 3433683820292512484657849089281) p,
    ← op114_c3_pow64, Nat.mod_mod_of_dvd (4 ^ K) hd]

/-- The guard: rows `0..15` of `4 ^ K` are quiet.  LABEL: NEW -/
def op114_c3_guard (K : Nat) : Bool := op114_c3_quietRows (op114_c3_res16 K) 4

/-- The certificate: some row `16..63` of `4 ^ K` is `2`.  LABEL: NEW -/
def op114_c3_ok (K : Nat) : Bool := !op114_c3_quietRows (op114_c3_res64 K / 3 ^ 16) 12

theorem op114_c3_guard_iff (K : Nat) (hK : K < 16777216) :
    op114_c3_guard K = true ↔ op114_c3_quietBelow (4 ^ K) 16 := by
  rw [op114_c3_guard, op114_c3_quietRows_iff]
  constructor
  · intro h p hp
    rw [op114_c3_row_res16 K p hK (by omega)]
    exact h p (by omega)
  · intro h p hp
    show op114_c3_res16 K / 3 ^ p % 3 ≠ 2
    rw [← op114_c3_row_res16 K p hK (by omega)]
    exact h p (by omega)

/-- The certificate exhibits a `2` in rows `16..63` of `4 ^ K`.  LABEL: NEW -/
theorem op114_c3_ok_digit (K : Nat) (hK : K < 16777216) (h : op114_c3_ok K = true) :
    ∃ p, 16 ≤ p ∧ p < 64 ∧ digit3 (4 ^ K) p = 2 := by
  rw [op114_c3_ok] at h
  cases hq : op114_c3_quietRows (op114_c3_res64 K / 3 ^ 16) 12 with
  | true => rw [hq] at h; exact absurd h (by decide)
  | false =>
    have h' : ¬ op114_c3_quietRows (op114_c3_res64 K / 3 ^ 16) 12 = true := by
      rw [hq]; exact (by decide)
    rw [op114_c3_quietRows_iff] at h'
    have hex : ∃ q, q < 48 ∧ digit3 (op114_c3_res64 K / 3 ^ 16) q = 2 :=
      Classical.byContradiction fun hnone => h' fun q hq htwo => hnone ⟨q, hq, htwo⟩
    obtain ⟨q, hq, htwo⟩ := hex
    refine ⟨16 + q, by omega, by omega, ?_⟩
    have hrow : digit3 (op114_c3_res64 K / 3 ^ 16) q = digit3 (4 ^ K) (16 + q) := by
      show op114_c3_res64 K / 3 ^ 16 / 3 ^ q % 3 = digit3 (4 ^ K) (16 + q)
      rw [op114_c3_row_res64 K (16 + q) hK (by omega)]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [← hrow]; exact htwo

/-- The inner block of the finite check: for every `w < n`, the lift `base + step * w` of `base` whose rows
`0..15` are quiet (the guard) has a `2` in rows `16..63` (the certificate).  LABEL: NEW -/
def op114_c3_liftsOk (step base : Nat) : Nat → Bool
  | 0 => true
  | w + 1 =>
      (base + step * w < 5 || (!op114_c3_guard (base + step * w) || op114_c3_ok (base + step * w))) &&
        op114_c3_liftsOk step base w

/-- Meaning of a block: every lift `base + step * v` (`v < w`) that is at least `5` and passes the guard passes
the certificate.  LABEL: NEW -/
theorem op114_c3_liftsOk_iff (step base : Nat) : ∀ w, op114_c3_liftsOk step base w = true ↔
    ∀ v, v < w → 5 ≤ base + step * v → (op114_c3_guard (base + step * v) = true →
      op114_c3_ok (base + step * v) = true) := by
  intro w
  induction w with
  | zero => simp [op114_c3_liftsOk]
  | succ w ih =>
    simp only [op114_c3_liftsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, ih,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h, hall⟩ v hv h5 hg
      rcases (by omega : v = w ∨ v < w) with rfl | hlt
      · rcases h with h5' | h'
        · omega
        · rcases h' with hf | ho
          · rw [hg] at hf; exact absurd hf (by decide)
          · exact ho
      · exact hall v hlt h5 hg
    · intro h
      refine ⟨?_, fun v hv h5 hg => h v (by omega) h5 hg⟩
      by_cases h5 : base + step * w < 5
      · exact Or.inl h5
      · refine Or.inr ?_
        by_cases hg : op114_c3_guard (base + step * w) = true
        · exact Or.inr (h w (by omega) (by omega) hg)
        · exact Or.inl (by rw [← Bool.not_eq_true]; exact hg)

/-- The 128 survivor classes at depth 7 (the anchors of the finite check), in 8 groups of 16, in the order of
`op114_c3_classes 7`.  LABEL: NEW -/
def op114_c3_anchors : List Nat :=
  [0, 729, 972, 1701, 324, 1782, 567, 1296, 837, 1566, 594, 2052, 189, 1647, 432, 1161] ++
  [36, 1494, 522, 1251, 927, 1656, 441, 1899, 63, 792, 1035, 1764, 387, 1845, 630, 1359] ++
  [12, 741, 1227, 1956, 93, 822, 1065, 1794, 120, 849, 1092, 1821, 1173, 1902, 687, 2145] ++
  [1101, 1830, 615, 2073, 939, 1668, 696, 2154, 318, 1047, 1290, 2019, 237, 966, 1452, 2181] ++
  [1, 730, 244, 973, 82, 1540, 325, 1783, 757, 1486, 514, 1243, 109, 838, 595, 2053] ++
  [739, 1468, 496, 1225, 1144, 1873, 1387, 2116, 280, 1009, 523, 1252, 928, 1657, 1171, 1900] ++
  [4, 733, 247, 976, 166, 1624, 1381, 2110, 1003, 1732, 1246, 1975, 193, 922, 436, 1165] ++
  [13, 1471, 1228, 1957, 94, 823, 580, 2038, 40, 1498, 283, 1741, 121, 850, 364, 1093]

/-- The anchors ARE the survivor classes at depth 7 (kernel-checked).  LABEL: NEW -/
theorem op114_c3_classes_seven : op114_c3_classes 7 = op114_c3_anchors := by decide

/-- Finite check, anchors 0..15: every lift `c + 3 ^ 7 * a + 3 ^ 10 * b` (`a < 27`, `b < 27`) of these sixteen
classes whose rows `0..15` are quiet has a `2` in rows `16..63` (kernel-checked).  LABEL: NEW -/
theorem op114_c3_anchor_0 : ∀ c ∈ [0, 729, 972, 1701, 324, 1782, 567, 1296, 837, 1566, 594, 2052, 189, 1647, 432, 1161], ∀ a < 27,
    op114_c3_liftsOk 59049 (c + 2187 * a) 27 = true := by decide +kernel
/-- Finite check, anchors 16..31: every lift `c + 3 ^ 7 * a + 3 ^ 10 * b` (`a < 27`, `b < 27`) of these sixteen
classes whose rows `0..15` are quiet has a `2` in rows `16..63` (kernel-checked).  LABEL: NEW -/
theorem op114_c3_anchor_1 : ∀ c ∈ [36, 1494, 522, 1251, 927, 1656, 441, 1899, 63, 792, 1035, 1764, 387, 1845, 630, 1359], ∀ a < 27,
    op114_c3_liftsOk 59049 (c + 2187 * a) 27 = true := by decide +kernel
/-- Finite check, anchors 32..47: every lift `c + 3 ^ 7 * a + 3 ^ 10 * b` (`a < 27`, `b < 27`) of these sixteen
classes whose rows `0..15` are quiet has a `2` in rows `16..63` (kernel-checked).  LABEL: NEW -/
theorem op114_c3_anchor_2 : ∀ c ∈ [12, 741, 1227, 1956, 93, 822, 1065, 1794, 120, 849, 1092, 1821, 1173, 1902, 687, 2145], ∀ a < 27,
    op114_c3_liftsOk 59049 (c + 2187 * a) 27 = true := by decide +kernel
/-- Finite check, anchors 48..63: every lift `c + 3 ^ 7 * a + 3 ^ 10 * b` (`a < 27`, `b < 27`) of these sixteen
classes whose rows `0..15` are quiet has a `2` in rows `16..63` (kernel-checked).  LABEL: NEW -/
theorem op114_c3_anchor_3 : ∀ c ∈ [1101, 1830, 615, 2073, 939, 1668, 696, 2154, 318, 1047, 1290, 2019, 237, 966, 1452, 2181], ∀ a < 27,
    op114_c3_liftsOk 59049 (c + 2187 * a) 27 = true := by decide +kernel
/-- Finite check, anchors 64..79: every lift `c + 3 ^ 7 * a + 3 ^ 10 * b` (`a < 27`, `b < 27`) of these sixteen
classes whose rows `0..15` are quiet has a `2` in rows `16..63` (kernel-checked).  LABEL: NEW -/
theorem op114_c3_anchor_4 : ∀ c ∈ [1, 730, 244, 973, 82, 1540, 325, 1783, 757, 1486, 514, 1243, 109, 838, 595, 2053], ∀ a < 27,
    op114_c3_liftsOk 59049 (c + 2187 * a) 27 = true := by decide +kernel
/-- Finite check, anchors 80..95: every lift `c + 3 ^ 7 * a + 3 ^ 10 * b` (`a < 27`, `b < 27`) of these sixteen
classes whose rows `0..15` are quiet has a `2` in rows `16..63` (kernel-checked).  LABEL: NEW -/
theorem op114_c3_anchor_5 : ∀ c ∈ [739, 1468, 496, 1225, 1144, 1873, 1387, 2116, 280, 1009, 523, 1252, 928, 1657, 1171, 1900], ∀ a < 27,
    op114_c3_liftsOk 59049 (c + 2187 * a) 27 = true := by decide +kernel
/-- Finite check, anchors 96..111: every lift `c + 3 ^ 7 * a + 3 ^ 10 * b` (`a < 27`, `b < 27`) of these sixteen
classes whose rows `0..15` are quiet has a `2` in rows `16..63` (kernel-checked).  LABEL: NEW -/
theorem op114_c3_anchor_6 : ∀ c ∈ [4, 733, 247, 976, 166, 1624, 1381, 2110, 1003, 1732, 1246, 1975, 193, 922, 436, 1165], ∀ a < 27,
    op114_c3_liftsOk 59049 (c + 2187 * a) 27 = true := by decide +kernel
/-- Finite check, anchors 112..127: every lift `c + 3 ^ 7 * a + 3 ^ 10 * b` (`a < 27`, `b < 27`) of these sixteen
classes whose rows `0..15` are quiet has a `2` in rows `16..63` (kernel-checked).  LABEL: NEW -/
theorem op114_c3_anchor_7 : ∀ c ∈ [13, 1471, 1228, 1957, 94, 823, 580, 2038, 40, 1498, 283, 1741, 121, 850, 364, 1093], ∀ a < 27,
    op114_c3_liftsOk 59049 (c + 2187 * a) 27 = true := by decide +kernel
/-- Every anchor passes the finite check: for `c ∈ C_7` and `a < 27`, all `27` lifts by `3 ^ 10` of
`c + 3 ^ 7 * a` pass.  LABEL: NEW -/
theorem op114_c3_anchors_spec : ∀ c ∈ op114_c3_anchors, ∀ a < 27,
    op114_c3_liftsOk 59049 (c + 2187 * a) 27 = true := by
  rw [op114_c3_anchors]
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨op114_c3_anchor_0, op114_c3_anchor_1⟩, op114_c3_anchor_2⟩, op114_c3_anchor_3⟩, op114_c3_anchor_4⟩, op114_c3_anchor_5⟩, op114_c3_anchor_6⟩, op114_c3_anchor_7⟩

/-- **A KERNEL-CHECKED FINITE PIECE OF THE TARGET**: every `4 ^ K` with `5 ≤ K < 3 ^ 13 = 59049` has a ternary
digit `2`.  (The pruning law at depth 7 reduces `K` to one of `128` survivor classes; the `3 ^ 6` lifts of each
lift of each class are checked by the kernel through residues with exponents at most `256`.)  LABEL: NEW -/
theorem op114_c3_finite_13 : ∀ K : Nat, 5 ≤ K → K < 59049 → hasTernaryTwo (4 ^ K) = true := by
  intro K h5 hK
  by_cases hq : op114_c3_quietBelow (4 ^ K) 13
  · by_cases h2 : digit3 (4 ^ K) 13 = 2 ∨ digit3 (4 ^ K) 14 = 2 ∨ digit3 (4 ^ K) 15 = 2
    · rcases h2 with h | h | h
      · exact hasTernaryTwo_of_digit (4 ^ K) 13 h
      · exact hasTernaryTwo_of_digit (4 ^ K) 14 h
      · exact hasTernaryTwo_of_digit (4 ^ K) 15 h
    · have hq16 : op114_c3_quietBelow (4 ^ K) 16 := by
        intro p hp
        rcases (by omega : p < 13 ∨ p = 13 ∨ p = 14 ∨ p = 15) with h | h | h | h
        · exact hq p h
        · rw [h]; intro ht; exact h2 (Or.inl ht)
        · rw [h]; intro ht; exact h2 (Or.inr (Or.inl ht))
        · rw [h]; intro ht; exact h2 (Or.inr (Or.inr ht))
      have hguard : op114_c3_guard K = true := (op114_c3_guard_iff K (by omega)).2 hq16
      have h7 : K % 2187 ∈ op114_c3_classes 7 := by
        have h := op114_c3_prune_classes 7 (by decide) K (fun p hp => hq p (by omega))
        rw [show (3 : Nat) ^ 7 = 2187 from by decide] at h
        exact h
      rw [op114_c3_classes_seven] at h7
      have ha : K / 2187 % 27 < 27 := Nat.mod_lt _ (by decide)
      have h1 : K / 2187 = 27 * (K / 2187 / 27) + K / 2187 % 27 := (Nat.div_add_mod (K / 2187) 27).symm
      have h2 : K = 2187 * (K / 2187) + K % 2187 := (Nat.div_add_mod K 2187).symm
      have hlt : K / 2187 < 729 := by omega
      have hb : K / 2187 / 27 < 27 := by omega
      have hid : K % 2187 + 2187 * (K / 2187 % 27) + 59049 * (K / 2187 / 27) = K := by omega
      have hblock := op114_c3_anchors_spec (K % 2187) h7 (K / 2187 % 27) ha
      have hlift := (op114_c3_liftsOk_iff 59049 (K % 2187 + 2187 * (K / 2187 % 27)) 27).1 hblock
        (K / 2187 / 27) hb (by rw [hid]; exact h5)
      have hok : op114_c3_ok K = true := by
        have hg : op114_c3_guard (K % 2187 + 2187 * (K / 2187 % 27) + 59049 * (K / 2187 / 27)) = true := by
          rw [hid]; exact hguard
        have := hlift hg
        rw [hid] at this
        exact this
      obtain ⟨p, hp, hp2, hd⟩ := op114_c3_ok_digit K (by omega) hok
      exact hasTernaryTwo_of_digit (4 ^ K) p hd
  · obtain ⟨p, hp, hd⟩ : ∃ p, p < 13 ∧ digit3 (4 ^ K) p = 2 :=
      Classical.byContradiction fun hnone => hq fun p hp htwo => hnone ⟨p, hp, htwo⟩
    exact hasTernaryTwo_of_digit (4 ^ K) p hd

#print axioms op114_c3_oracle_digit
#print axioms op114_c3_oracle
#print axioms op114_c3_cube
#print axioms op114_c3_lte_unit
#print axioms op114_c3_lte
#print axioms op114_c3_unit
#print axioms op114_c3_shift
#print axioms op114_c3_class
#print axioms op114_c3_prune
#print axioms op114_c3_pow_mod_three
#print axioms op114_c3_lift_digit
#print axioms op114_c3_odometer
#print axioms op114_c3_two_of_three
#print axioms op114_c3_two_of_three_quiet
#print axioms op114_c3_b2_eq
#print axioms op114_c3_b3_eq
#print axioms op114_c3_res_eq
#print axioms op114_c3_row_res
#print axioms op114_c3_survives_iff
#print axioms op114_c3_classes_quiet
#print axioms op114_c3_prune_classes
#print axioms op114_c3_pow_pos
#print axioms op114_c3_pow_succ
#print axioms op114_c3_pow_succ2
#print axioms op114_c3_lift_bounds
#print axioms op114_c3_mem_classes_iff
#print axioms op114_c3_classes_two_of_three
#print axioms op114_c3_filter_flatMap
#print axioms op114_c3_sum_const
#print axioms op114_c3_classes_length
#print axioms op114_c3_quiet4_iff
#print axioms op114_c3_quietRows_iff
#print axioms op114_c3_guard_iff
#print axioms op114_c3_ok_digit
#print axioms op114_c3_classes_seven
#print axioms op114_c3_liftsOk_iff
#print axioms op114_c3_anchor_0
#print axioms op114_c3_anchor_1
#print axioms op114_c3_anchor_2
#print axioms op114_c3_anchor_3
#print axioms op114_c3_anchor_4
#print axioms op114_c3_anchor_5
#print axioms op114_c3_anchor_6
#print axioms op114_c3_anchor_7
#print axioms op114_c3_anchors_spec
#print axioms op114_c3_finite_13
#print axioms op114_c3_pow16
#print axioms op114_c3_pow64
#print axioms op114_c3_bytes_eq
#print axioms op114_c3_res16_res64_eq
#print axioms op114_c3_row_res16
#print axioms op114_c3_row_res64
