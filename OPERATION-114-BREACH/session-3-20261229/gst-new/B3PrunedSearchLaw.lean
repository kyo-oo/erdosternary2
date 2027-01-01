-- Operation 114, seat B3 (wave 20, session 3): THE PRUNED SEARCH LAW — the two lemmas that justify searching
-- for quiet powers `4 ^ K` only inside the survivor classes of the quiet tree of EXPONENTS.
-- Repository mathematics only (GST framework): the ternary digit coordinate `digit3` of
-- GSTCanonicalSevenAxisBridge (reached through `ErdosTernary2`) and core arithmetic on it.  No Mathlib lemma is
-- used (the file is checked with core Lean alone through the byte-exact harness in operation-114/wave-20/B3).
-- Every theorem is preceded by a `-- LABEL:` line (NEW).  No sorry / admit / axiom / native_decide / set_option.
-- CONTENTS:
--   §1 THE ORACLE LEMMA: row `p` of a number is row `p` of its residue modulo `3 ^ (p + 1)`; hence the modular
--      oracle `digit3 (4 ^ K) p = (4 ^ K % 3 ^ (p + 1)) / 3 ^ p % 3` is exact.
--   §2 LIFTING THE EXPONENT for 4 (by induction on P, through one cube identity):
--      `3 ^ (P + 1) ∣ 4 ^ (3 ^ P) − 1` (written `4 ^ (3 ^ P) = c * 3 ^ (P + 1) + 1`), i.e. `v_3` is `P + 1` at least;
--      consequently `4 ^ (3 ^ P) ≡ 1 [MOD m]` for every `m ∣ 3 ^ (P + 1)`.
--   §3 THE CLASS LEMMA: `K ≡ K' [MOD 3 ^ P]` implies rows `0..P` of `4 ^ K` and `4 ^ K'` coincide (p ≤ P);
--      the pruning corollary (`4 ^ K` is quiet below row `P + 1` iff `4 ^ (K % 3 ^ P)` is) and the
--      search-sufficiency theorem: testing the survivor classes and their lifts decides every `K ≤ N`.
-- THE TARGET (every `4 ^ K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE; these lemmas only justify the
-- finite verification reported in operation-114/reports/B3.md.
import Mathlib
import ErdosTernary2

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 0. Quietness below a row -/

/-- `x` has no ternary digit 2 in rows `0..n-1` (the quiet-below predicate used by the search). -/
def op114_b3_quietBelow (x n : Nat) : Prop := ∀ p, p < n → digit3 x p ≠ 2

/-! ## 1. The oracle lemma -/

/-- **THE ORACLE LEMMA** (digit form).  Row `p` of a natural number is row `p` of its residue modulo
`3 ^ (p + 1)`: `(x / 3 ^ p) % 3 = (x % 3 ^ (p + 1)) / 3 ^ p % 3`.  This is what makes a modular oracle exact.
LABEL: NEW -/
theorem op114_b3_oracle_digit (x p : Nat) : x / 3 ^ p % 3 = (x % 3 ^ (p + 1)) / 3 ^ p % 3 := by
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

/-- **THE ORACLE LEMMA** for the powers of 4: `digit3 (4 ^ K) p = (4 ^ K % 3 ^ (p + 1)) / 3 ^ p % 3`, so the
row `p` of `4 ^ K` is read off the residue of `4 ^ K` modulo `3 ^ (p + 1)` (the oracle of SEAT-COMMON).  LABEL: NEW -/
theorem op114_b3_oracle (K p : Nat) : digit3 (4 ^ K) p = (4 ^ K % 3 ^ (p + 1)) / 3 ^ p % 3 :=
  op114_b3_oracle_digit (4 ^ K) p

/-! ## 2. Lifting the exponent for 4 -/

/-- The cube identity of the induction step: for `x = 3 * c * a + 1` (so `x ≡ 1 [MOD 3]`),
`x ^ 3 = 9 * a * (c + 3 * c * c * a + 3 * c * c * c * a * a) + 1`.  LABEL: NEW -/
theorem op114_b3_cube (a c : Nat) :
    (c * (3 * a) + 1) ^ 3 = (c + 3 * c * c * a + 3 * c * c * c * a * a) * (3 * (3 * a)) + 1 := by
  have hpow : ∀ x : Nat, x ^ 3 = x * x * x := by
    intro x
    rw [show (3 : Nat) = 1 + 1 + 1 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  rw [hpow]
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_one, Nat.one_mul]
  simp only [← Nat.mul_assoc]
  omega

/-- **LIFTING THE EXPONENT for 4** (divisibility half): `3 ^ (P + 1) ∣ 4 ^ (3 ^ P) − 1`, written without
subtraction as `4 ^ (3 ^ P) = c * 3 ^ (P + 1) + 1`.  By induction on `P`; base `4 ^ 1 = 1 * 3 + 1`.  (So
`v_3 (4 ^ (3 ^ P) − 1) = P + 1` at least; numerically it is exactly `P + 1`.)  LABEL: NEW -/
theorem op114_b3_lte (P : Nat) : ∃ c, 4 ^ (3 ^ P) = c * 3 ^ (P + 1) + 1 := by
  induction P with
  | zero => exact ⟨1, by decide⟩
  | succ P ih =>
    obtain ⟨c, hc⟩ := ih
    have hA : 3 ^ (P + 1) = 3 ^ P * 3 := Nat.pow_succ 3 P
    have hB : 3 ^ (P + 1 + 1) = 3 * (3 * 3 ^ P) := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    refine ⟨c + 3 * c * c * 3 ^ P + 3 * c * c * c * 3 ^ P * 3 ^ P, ?_⟩
    rw [Nat.pow_succ, Nat.pow_mul, hc, hA, Nat.mul_comm (3 ^ P) 3, op114_b3_cube (3 ^ P) c, hB]

/-- Consequence: `4 ^ (3 ^ P)` is a unit congruent to 1 modulo every divisor `m > 1` of `3 ^ (P + 1)`.  LABEL: NEW -/
theorem op114_b3_unit (P m : Nat) (hm : m ∣ 3 ^ (P + 1)) (hm1 : 1 < m) : 4 ^ (3 ^ P) % m = 1 := by
  obtain ⟨c, hc⟩ := op114_b3_lte P
  obtain ⟨w, hw⟩ := hm
  rw [hc, hw, Nat.mul_comm m w, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hm1]

/-- Shifting an exponent by a multiple of `3 ^ P` changes no residue modulo a divisor of `3 ^ (P + 1)`.  LABEL: NEW -/
theorem op114_b3_shift (P e t m : Nat) (hm : m ∣ 3 ^ (P + 1)) (hm1 : 1 < m) :
    4 ^ (e + 3 ^ P * t) % m = 4 ^ e % m := by
  rw [Nat.pow_add, Nat.mul_mod, Nat.pow_mul, Nat.pow_mod (4 ^ 3 ^ P) t m, op114_b3_unit P m hm hm1, Nat.one_pow,
    Nat.mod_eq_of_lt hm1, Nat.mul_one, Nat.mod_mod]

/-! ## 3. The class lemma and the pruning of the search -/

/-- **THE CLASS LEMMA**: if `K ≡ K' [MOD 3 ^ P]` then rows `0..P` of `4 ^ K` and `4 ^ K'` coincide:
`digit3 (4 ^ K) p = digit3 (4 ^ K') p` for every `p ≤ P`.  (Row `P + 1` is the first row the class does not
fix — that is the repository's odometer law.)  LABEL: NEW -/
theorem op114_b3_class (P K K' : Nat) (h : K % 3 ^ P = K' % 3 ^ P) (p : Nat) (hp : p ≤ P) :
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
    op114_b3_shift P K _ _ hm hm1
  have e2 : 4 ^ (K' + 3 ^ P * (K / 3 ^ P)) % 3 ^ (p + 1) = 4 ^ K' % 3 ^ (p + 1) :=
    op114_b3_shift P K' _ _ hm hm1
  have e3 : 4 ^ (K + 3 ^ P * (K' / 3 ^ P)) = 4 ^ (K' + 3 ^ P * (K / 3 ^ P)) := congrArg (4 ^ ·) h3
  rw [op114_b3_oracle, op114_b3_oracle, ← e1, ← e2, e3]

/-- **PRUNING COROLLARY**: `4 ^ K` is quiet below row `P + 1` if and only if `4 ^ c` is, where `c = K % 3 ^ P`
is the class of `K` — so a quiet power lives in one of the survivor classes of depth `P`.  LABEL: NEW -/
theorem op114_b3_prune (P K : Nat) :
    op114_b3_quietBelow (4 ^ K) (P + 1) ↔ op114_b3_quietBelow (4 ^ (K % 3 ^ P)) (P + 1) := by
  have hcls : K % 3 ^ P = (K % 3 ^ P) % 3 ^ P := (Nat.mod_mod_of_dvd K (Nat.dvd_refl (3 ^ P))).symm
  constructor
  · intro hq p hp
    rw [← op114_b3_class P K (K % 3 ^ P) hcls p (by omega)]; exact hq p hp
  · intro hq p hp
    rw [op114_b3_class P K (K % 3 ^ P) hcls p (by omega)]; exact hq p hp

/-- **SEARCH SUFFICIENCY**: to prove that every `4 ^ K` with `5 ≤ K ≤ N` has a digit 2 in rows `0..R` (for
`R ≥ P`) it suffices to test, for every survivor class `c < 3 ^ P` (i.e. `4 ^ c` quiet below row `P + 1`), every
lift `c + 3 ^ P * t ≤ N`, `t ≥ 0`, with `c + 3 ^ P * t ≥ 5`.  LABEL: NEW -/
theorem op114_b3_search (P R N : Nat) (hR : P ≤ R)
    (htested : ∀ c < 3 ^ P, op114_b3_quietBelow (4 ^ c) (P + 1) → ∀ t : Nat,
      c + 3 ^ P * t ≤ N → 5 ≤ c + 3 ^ P * t → ∃ p, p ≤ R ∧ digit3 (4 ^ (c + 3 ^ P * t)) p = 2) :
    ∀ K : Nat, 5 ≤ K → K ≤ N → ∃ p, p ≤ R ∧ digit3 (4 ^ K) p = 2 := by
  intro K h5 hN
  have hQ : 0 < 3 ^ P := Nat.pow_pos (by decide)
  have hc : K % 3 ^ P < 3 ^ P := Nat.mod_lt K hQ
  have hsplit : K % 3 ^ P + 3 ^ P * (K / 3 ^ P) = K := by
    have h := Nat.div_add_mod K (3 ^ P); omega
  by_cases hq : op114_b3_quietBelow (4 ^ (K % 3 ^ P)) (P + 1)
  · obtain ⟨p, hp, hd⟩ := htested (K % 3 ^ P) hc hq (K / 3 ^ P) (by omega) (by omega)
    rw [hsplit] at hd
    exact ⟨p, hp, hd⟩
  · obtain ⟨p, hp, hd⟩ : ∃ p, p < P + 1 ∧ digit3 (4 ^ (K % 3 ^ P)) p = 2 :=
      Classical.byContradiction fun hnone => hq fun p hp hne => hnone ⟨p, hp, hne⟩
    have hp' : p ≤ P := by omega
    refine ⟨p, by omega, ?_⟩
    rw [op114_b3_class P K (K % 3 ^ P) ((Nat.mod_mod_of_dvd K (Nat.dvd_refl (3 ^ P))).symm) p hp']
    exact hd

#print axioms op114_b3_oracle_digit
#print axioms op114_b3_oracle
#print axioms op114_b3_cube
#print axioms op114_b3_lte
#print axioms op114_b3_unit
#print axioms op114_b3_shift
#print axioms op114_b3_class
#print axioms op114_b3_prune
#print axioms op114_b3_search
