-- Operation 114, seat R8 (wave 20, session 3): THE s = 1 BRIDGE between the two vocabularies of the campaign:
-- Boss's residual Ω world (`gstNavigationConstant`, `gstCarry`, `gstDigit`, `GSTOmegaInfiniteBadTrace`,
-- `GSTResidualOmegaTermination`, ErdosTernary2.lean L4766-L7058) and the session's repunit family
-- (`op114_bx1_Z`, statements (A) and (B), BX1RepunitReductionLaw.lean).  Repository mathematics only (GST
-- framework): the monolith's `four_mul_digit_equation` (L4248), `gstCarry_lt_four` (L4889), `digit_identity`
-- (L3958), `gst_omega_infiniteBadTrace_iff_seededAffine` (L7276), `gst_navigation_affine_product_state` (L5628),
-- `has_two_imp_not_no_two` (L661), `no_two_false_digit_witness` (L18354); BX1's `op114_bx1_display_zero`,
-- `op114_bx1_Z_add`, `op114_bx1_Z_dvd_iff`; the `HappyCell` of `GSTCanonicalTailStateIso` / `GSTU2DEventTransport`.
-- Every theorem is preceded by a `-- LABEL:` line: RESTATEMENT of a repository theorem, or NEW (what it combines).
-- Tactics: exact, apply, refine, obtain/rcases/rintro, rw, simp only on own definitions, omega, decide on closed
-- numerals.  No sorry / admit / axiom / native_decide / set_option.  No Mathlib lemma is used.
-- CONTENTS:
--   §0 `gstNavigationConstant 1 b = op114_bx1_Z b` (the s = 1 navigation constant IS the repunit state)
--   §1 the exact carry/digit dictionary: `gstDigit (4*R) p = (gstCarry R p + gstDigit R p) % 3`;
--      a Happy Cell is EXACTLY a digit two of `R` AND a digit two of `4*R` at the same position (the plain
--      "digit two of `4*R`" form of the converse is FALSE: kernel counterexample `R = 4 = 11₃`, `p = 1`)
--   §2 the low digits of `Z_(1 + 3^k m)`: `4 * Z_(1 + 3^k m) ≡ 28 = 1001₃ (mod 3^k)`, so the prefix below `k`
--      is forced quiet for `4 * Z`
--   §3 THE WORLD BRIDGE (exact, both directions): the s = 1 bad Ω trace is exactly "no common digit-two row
--      of `Z_(1 + 3^k m)` and `4 * Z_(1 + 3^k m)`"; the s = 1 instances of residual termination are exactly
--      "every residual parent has a common digit-two row".
-- THE TARGET IS NOT PROVED HERE.  Statement (B) ALONE does not give the s = 1 world through this bridge: (B) is
-- the digit two of `4 * Z` alone, the world needs the SAME row in `Z` and `4 * Z` (see `op114_r8_s1_world_of_common_B`).
import ErdosTernary2
import BX1RepunitReductionLaw

/-! ## 0. The s = 1 Navigation Constant is the repunit state `Z` -/

-- LABEL: NEW (core `Nat.pow_one`, numeral reduction × BX1 `op114_bx1_display_zero` (L132))
theorem op114_r8_nav_one_eq_Z (b : Nat) : gstNavigationConstant 1 b = op114_bx1_Z b := by
  have hd := op114_bx1_display_zero b
  have h1 : (3 : Nat) ^ 1 = 3 := Nat.pow_one 3
  have h9 : (3 : Nat) ^ (1 + 1) = 9 := by decide
  unfold gstNavigationConstant
  rw [h1, h9, hd]
  omega

/-! ## 1. The exact carry / digit dictionary -/

-- LABEL: NEW (monolith `gstCarry_lt_four` (L4889) × the position-zero computation)
theorem op114_r8_carry_lt_four_all (R p : Nat) : gstCarry R p < 4 := by
  by_cases hp : 1 ≤ p
  · exact gstCarry_lt_four R p hp
  · have hp0 : p = 0 := by omega
    subst hp0
    show (4 * (R % 3^0)) / 3^0 < 4
    rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]
    exact Nat.succ_pos 3

-- LABEL: NEW (monolith `four_mul_digit_equation` (L4248) × the position-zero computation)
theorem op114_r8_digit_four (R p : Nat) :
    gstDigit (4 * R) p = (gstCarry R p + gstDigit R p) % 3 := by
  by_cases hp : 1 ≤ p
  · simpa only [gstDigit, gstCarry, Nat.add_comm] using four_mul_digit_equation R p hp
  · have hp0 : p = 0 := by omega
    subst hp0
    show (4 * R) / 3^0 % 3 = ((4 * (R % 3^0)) / 3^0 + R / 3^0 % 3) % 3
    rw [Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.mul_zero, Nat.zero_div, Nat.zero_add,
      Nat.mul_mod, show (4 : Nat) % 3 = 1 from by decide, Nat.one_mul, Nat.div_one]

/-- **THE CORRECTED DICTIONARY.**  A Happy Cell of `R` at `p` (digit two with carry zero or three) is exactly a
digit two of `R` at `p` that is ALSO a digit two of `4 * R` at `p`.  The converse of the plain form
"`gstDigit (4 * R) p = 2 → HappyCell`" is false (`op114_r8_digit_four_not_happy`).
LABEL: NEW (own `op114_r8_digit_four` + own `op114_r8_carry_lt_four_all`). -/
-- LABEL: NEW (op114_r8_digit_four + op114_r8_carry_lt_four_all)
theorem op114_r8_happy_iff (R p : Nat) :
    GSTCanonicalTailStateIso.HappyCell (gstCarry R p) (gstDigit R p) ↔
      gstDigit R p = 2 ∧ gstDigit (4 * R) p = 2 := by
  constructor
  · rintro ⟨hd, h0 | h3⟩
    · exact ⟨hd, by rw [op114_r8_digit_four, hd, h0]; try decide⟩
    · exact ⟨hd, by rw [op114_r8_digit_four, hd, h3]; try decide⟩
  · rintro ⟨hd, hd4⟩
    have hlt := op114_r8_carry_lt_four_all R p
    rw [op114_r8_digit_four, hd] at hd4
    exact ⟨hd, by omega⟩

-- LABEL: NEW (same statement for the `HappyCell` of `GSTU2DEventTransport`; definitional copy of `op114_r8_happy_iff`)
theorem op114_r8_happy_iff_u2d (R p : Nat) :
    GSTU2DEventTransport.HappyCell (gstCarry R p) (gstDigit R p) ↔
      gstDigit R p = 2 ∧ gstDigit (4 * R) p = 2 :=
  op114_r8_happy_iff R p

-- LABEL: NEW (kernel counterexample to "digit two of `4 * R` implies Happy Cell": `R = 4 = 11₃`, `p = 1`,
-- the cell is `(C, d) = (1, 1)`)
theorem op114_r8_digit_four_not_happy :
    gstDigit (4 * 4) 1 = 2 ∧ ¬ GSTCanonicalTailStateIso.HappyCell (gstCarry 4 1) (gstDigit 4 1) := by
  have h1 : gstCarry 4 1 = 1 := by decide
  have h3 : gstDigit (4 * 4) 1 = 2 := by decide
  refine ⟨h3, ?_⟩
  rintro ⟨hd, h0 | h3'⟩
  · rw [h1] at h0
    exact absurd h0 (by decide)
  · rw [h1] at h3'
    exact absurd h3' (by decide)

/-! ## 2. The prefix below `k` of the residual parent `Z_(1 + 3^k m)` -/

-- LABEL: NEW (BX1 `op114_bx1_Z_add` (L354) + `op114_bx1_Z_dvd_iff` (L535); core arithmetic)
theorem op114_r8_four_Z_low (k m : Nat) :
    (4 * op114_bx1_Z (1 + 3^k * m)) % 3^k = 28 % 3^k := by
  have hadd := op114_bx1_Z_add 1 (3^k * m)
  rw [Nat.pow_one] at hadd
  have h1 : op114_bx1_Z 1 = 7 := rfl
  rw [h1] at hadd
  have hdvd : 3^k ∣ op114_bx1_Z (3^k * m) :=
    (op114_bx1_Z_dvd_iff k (3^k * m)).2 (Nat.dvd_mul_right (3^k) m)
  obtain ⟨u, hu⟩ := hdvd
  have hcalc : 4 * op114_bx1_Z (1 + 3^k * m) = 28 + 3^k * (256 * u) := by
    rw [hadd, hu, Nat.mul_add]
    have e1 : 4 * (64 * (3^k * u)) = 3^k * (256 * u) := by
      rw [← Nat.mul_assoc 4 64 (3^k * u), show 4 * 64 = 256 from rfl,
        Nat.mul_left_comm 256 (3^k) u]
    show 4 * (64 * (3^k * u)) + 4 * 7 = 28 + 3^k * (256 * u)
    rw [e1]
    exact Nat.add_comm _ _
  rw [hcalc, Nat.add_mul_mod_self_left]

-- LABEL: NEW (core arithmetic: `28 = 1001₃`)
theorem op114_r8_digit_28_ne_two (p : Nat) : gstDigit 28 p ≠ 2 := by
  intro h
  rcases Nat.lt_or_ge p 4 with h4 | h4
  · have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases hp with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  · have hle : (3 : Nat) ^ 4 ≤ 3 ^ p := Nat.pow_le_pow_of_le (by decide) h4
    have h81 : (3 : Nat) ^ 4 = 81 := by decide
    rw [h81] at hle
    have hz : 28 / 3^p = 0 := Nat.div_eq_of_lt (by omega)
    rw [gstDigit, hz] at h
    exact absurd h (by decide)

/-- The prefix below `k` of `4 * Z_(1 + 3^k m)` is forced quiet (rows of `28 = 1001₃`).
LABEL: NEW (own `op114_r8_four_Z_low` × monolith `digit_identity` (L3958)). -/
-- LABEL: NEW (op114_r8_four_Z_low + digit_identity)
theorem op114_r8_four_Z_prefix (k m p : Nat) (hp : p < k) :
    gstDigit (4 * op114_bx1_Z (1 + 3^k * m)) p ≠ 2 := by
  have hlow := op114_r8_four_Z_low k m
  have hdvd : 3^(p+1) ∣ 3^k := Nat.pow_dvd_pow 3 (by omega)
  have hres : (4 * op114_bx1_Z (1 + 3^k * m)) % 3^(p+1) = 28 % 3^(p+1) := by
    rw [← Nat.mod_mod_of_dvd (4 * op114_bx1_Z (1 + 3^k * m)) hdvd, hlow,
      Nat.mod_mod_of_dvd 28 hdvd]
  have h28 := op114_r8_digit_28_ne_two p
  rw [show gstDigit 28 p = 28 / 3^p % 3 from rfl, digit_identity 28 p] at h28
  show (4 * op114_bx1_Z (1 + 3^k * m)) / 3^p % 3 ≠ 2
  rw [digit_identity, hres]
  exact h28

/-! ## 3. THE WORLD BRIDGE -/

/-- The s = 1 bad Ω trace is exactly: the parent `gstNavigationConstant 1 (1 + 3^k m)` has no digit two that is
also a digit two of its quadruple, at any position `k + j` (no hypothesis on `k`).
LABEL: NEW (monolith `gst_omega_infiniteBadTrace_iff_seededAffine` (L7276) × `gst_navigation_affine_product_state`
(L5628) × own `op114_r8_happy_iff`). -/
-- LABEL: NEW (gst_omega_infiniteBadTrace_iff_seededAffine + gst_navigation_affine_product_state + op114_r8_happy_iff)
theorem op114_r8_badTrace_iff_parent (k m : Nat) :
    GSTOmegaInfiniteBadTrace 1 k m ↔
      ∀ j, ¬ (gstDigit (gstNavigationConstant 1 (1 + 3^k * m)) (k + j) = 2 ∧
        gstDigit (4 * gstNavigationConstant 1 (1 + 3^k * m)) (k + j) = 2) := by
  have hseed := gst_omega_infiniteBadTrace_iff_seededAffine 1 k m
  have hproj := fun j => gst_navigation_affine_product_state 1 k m j (by decide)
  constructor
  · intro hbad j ⟨hd, hd4⟩
    have hb := (hseed.1 hbad) j
    unfold GSTBadPair at hb
    have hj := hproj j
    apply hb
    refine ⟨?_, ?_⟩
    · rw [← hj.1]
      exact hd
    · have hh : GSTCanonicalTailStateIso.HappyCell
          (gstCarry (gstNavigationConstant 1 (1 + 3^k * m)) (k + j))
          (gstDigit (gstNavigationConstant 1 (1 + 3^k * m)) (k + j)) :=
        (op114_r8_happy_iff _ _).2 ⟨hd, hd4⟩
      rw [hj.2] at hh
      exact hh.2
  · intro hquiet
    apply hseed.2
    intro j
    unfold GSTBadPair
    intro hcell
    obtain ⟨hd, hC⟩ := hcell
    have hj := hproj j
    apply hquiet j
    refine ⟨?_, ?_⟩
    · rw [hj.1]
      exact hd
    · have hh : GSTCanonicalTailStateIso.HappyCell
          (gstCarry (gstNavigationConstant 1 (1 + 3^k * m)) (k + j))
          (gstDigit (gstNavigationConstant 1 (1 + 3^k * m)) (k + j)) :=
        ⟨by rw [hj.1]; exact hd, by rw [hj.2]; exact hC⟩
      exact ((op114_r8_happy_iff _ _).1 hh).2

/-- **THE WORLD BRIDGE (session's vocabulary).**  For `k ≥ 1`: the s = 1 bad Ω trace of `(k, m)` is exactly the
statement that `Z_(1 + 3^k m)` and `4 * Z_(1 + 3^k m)` have NO common digit-two row.
LABEL: NEW (own `op114_r8_badTrace_iff_parent` × `op114_r8_nav_one_eq_Z` × `op114_r8_four_Z_prefix`). -/
-- LABEL: NEW (op114_r8_badTrace_iff_parent + op114_r8_nav_one_eq_Z + op114_r8_four_Z_prefix)
theorem op114_r8_badTrace_iff (k m : Nat) (hk : 1 ≤ k) :
    GSTOmegaInfiniteBadTrace 1 k m ↔
      ∀ p, ¬ (gstDigit (op114_bx1_Z (1 + 3^k * m)) p = 2 ∧
        gstDigit (4 * op114_bx1_Z (1 + 3^k * m)) p = 2) := by
  rw [op114_r8_badTrace_iff_parent]
  constructor
  · intro h p ⟨hd, hd4⟩
    by_cases hpk : k ≤ p
    · obtain ⟨j, rfl⟩ : ∃ j, p = k + j := ⟨p - k, by omega⟩
      have h' := h j
      rw [op114_r8_nav_one_eq_Z] at h'
      exact h' ⟨hd, hd4⟩
    · exact op114_r8_four_Z_prefix k m p (by omega) hd4
  · intro h j
    have h' := h (k + j)
    rw [op114_r8_nav_one_eq_Z]
    exact h'

-- LABEL: NEW (op114_r8_badTrace_iff; the (B)-quiet world implies the s = 1 bad trace)
theorem op114_r8_badTrace_of_quiet_four (k m : Nat) (hk : 1 ≤ k)
    (h : ∀ p, gstDigit (4 * op114_bx1_Z (1 + 3^k * m)) p ≠ 2) :
    GSTOmegaInfiniteBadTrace 1 k m :=
  (op114_r8_badTrace_iff k m hk).2 (fun p hp => absurd hp.2 (h p))

/-- What the s = 1 world asserts, exactly: every parent has a common digit-two row of `Z` and `4 * Z`.
LABEL: NEW (op114_r8_badTrace_iff). -/
-- LABEL: NEW (op114_r8_badTrace_iff)
theorem op114_r8_common_two_of_not_badTrace (k m : Nat) (hk : 1 ≤ k)
    (h : ¬ GSTOmegaInfiniteBadTrace 1 k m) :
    ∃ p, gstDigit (op114_bx1_Z (1 + 3^k * m)) p = 2 ∧
      gstDigit (4 * op114_bx1_Z (1 + 3^k * m)) p = 2 := by
  apply Classical.byContradiction
  intro hc
  exact h ((op114_r8_badTrace_iff k m hk).2 (fun p hp => hc ⟨p, hp⟩))

-- LABEL: NEW (op114_r8_badTrace_iff)
theorem op114_r8_s1_world_iff :
    (∀ k m, 1 ≤ k → ¬ GSTOmegaInfiniteBadTrace 1 k m) ↔
      ∀ k m, 1 ≤ k → ∃ p, gstDigit (op114_bx1_Z (1 + 3^k * m)) p = 2 ∧
        gstDigit (4 * op114_bx1_Z (1 + 3^k * m)) p = 2 := by
  constructor
  · intro h k m hk
    exact op114_r8_common_two_of_not_badTrace k m hk (h k m hk)
  · intro h k m hk hbad
    obtain ⟨p, hp⟩ := h k m hk
    exact ((op114_r8_badTrace_iff k m hk).1 hbad) p hp

/-- The s = 1 instances of `GSTResidualOmegaTermination` (L7058), in the session's vocabulary.
LABEL: NEW (op114_r8_badTrace_iff). -/
-- LABEL: NEW (op114_r8_badTrace_iff)
theorem op114_r8_residual_s1_iff :
    (∀ k m, 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed 1 k (m % 3) →
        GSTNavigationWitness (gstNavigationConstant (1 + k) m) →
        ¬ GSTOmegaInfiniteBadTrace 1 k m) ↔
      (∀ k m, 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed 1 k (m % 3) →
        GSTNavigationWitness (gstNavigationConstant (1 + k) m) →
        ∃ p, gstDigit (op114_bx1_Z (1 + 3^k * m)) p = 2 ∧
          gstDigit (4 * op114_bx1_Z (1 + 3^k * m)) p = 2) := by
  constructor
  · intro h k m hk hm hm3 hnc hw
    exact op114_r8_common_two_of_not_badTrace k m hk (h k m hk hm hm3 hnc hw)
  · intro h k m hk hm hm3 hnc hw hbad
    obtain ⟨p, hp⟩ := h k m hk hm hm3 hnc hw
    exact ((op114_r8_badTrace_iff k m hk).1 hbad) p hp

-- LABEL: RESTATEMENT of the monolith `has_two_imp_not_no_two` (L661) × `no_two_false_digit_witness` (L18354),
-- applied to statement (B)
theorem op114_r8_B_witness (hB : op114_bx1_B) (n : Nat) (hn : 2 ≤ n) :
    ∃ p, gstDigit (4 * op114_bx1_Z n) p = 2 :=
  no_two_false_digit_witness _ (has_two_imp_not_no_two _ (hB n hn))

/-- The exact sufficient form of statement (B) for the s = 1 world: a COMMON digit-two row of `Z_n` and `4 * Z_n`
for every `n ≥ 2` gives the s = 1 world for every `(k, m)` with `k ≥ 1` and `m ≥ 1` (the index `m = 0`, the parent
`Z_1 = 7 = 21₃` with `4 * Z_1 = 28 = 1001₃`, is the handled member `K = 3`; it is excluded, as in
`GSTResidualOmegaTermination`).
LABEL: NEW (op114_r8_badTrace_iff). -/
-- LABEL: NEW (op114_r8_badTrace_iff)
theorem op114_r8_s1_world_of_common_B
    (hcommon : ∀ n, 2 ≤ n → ∃ p, gstDigit (op114_bx1_Z n) p = 2 ∧
      gstDigit (4 * op114_bx1_Z n) p = 2) :
    ∀ k m, 1 ≤ k → 1 ≤ m → ¬ GSTOmegaInfiniteBadTrace 1 k m := by
  intro k m hk hm hbad
  have hkpos : 0 < 3^k := Nat.pow_pos (by decide)
  have hprod : 0 < 3^k * m := Nat.mul_pos hkpos (by omega)
  have hmul : 1 ≤ 1 * (3^k * m) := Nat.le_mul_of_pos_right 1 hprod
  obtain ⟨p, hp⟩ := hcommon (1 + 3^k * m) (by omega)
  exact ((op114_r8_badTrace_iff k m hk).1 hbad) p hp

#print axioms op114_r8_nav_one_eq_Z
#print axioms op114_r8_carry_lt_four_all
#print axioms op114_r8_digit_four
#print axioms op114_r8_happy_iff
#print axioms op114_r8_happy_iff_u2d
#print axioms op114_r8_digit_four_not_happy
#print axioms op114_r8_four_Z_low
#print axioms op114_r8_digit_28_ne_two
#print axioms op114_r8_four_Z_prefix
#print axioms op114_r8_badTrace_iff_parent
#print axioms op114_r8_badTrace_iff
#print axioms op114_r8_badTrace_of_quiet_four
#print axioms op114_r8_common_two_of_not_badTrace
#print axioms op114_r8_s1_world_iff
#print axioms op114_r8_residual_s1_iff
#print axioms op114_r8_B_witness
#print axioms op114_r8_s1_world_of_common_B
