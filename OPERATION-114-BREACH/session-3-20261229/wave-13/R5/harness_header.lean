-- HARNESS R5 (Operation 114, seat R5) -- TEST DEVICE ONLY.  Never imported by the law files.
-- Lean 4.33.0-rc2 core, no Mathlib (same version as the GitHub kernel lane).  It carries
-- (i) verbatim copies of the definitions the S5 proofs unfold and (ii) the ingredient statements
-- as `axiom` stand-ins with their exact repository statements (line numbers in the doc comments).
-- build.sh concatenates: this header + the body of S5WorldtraceTailLaw.lean + the body of
-- S5WorldtraceCarryRead.lean (imports dropped) and compiles the result with `lean`.

/-- Verbatim: ErdosTernary2.lean L146. -/
def noTernaryTwo (n : Nat) : Bool :=
  if n = 0 then true
  else if n % 3 = 2 then false
  else noTernaryTwo (n / 3)
termination_by n
decreasing_by
  have hk : 0 < n := by omega
  exact Nat.div_lt_self hk (by decide : 1 < 3)

namespace Nat
/-- Stand-in only: `Nat.choose` lives in Mathlib (not in core); the S5 proofs use `Nat.choose m 2`
purely as an atom (never computed), so an opaque constant reproduces their elaboration exactly. -/
opaque choose (n k : Nat) : Nat
end Nat

/-- Verbatim: ErdosTernary2.lean L8993. -/
def gstDigitS (R p : Nat) : Nat := R / 3^p % 3

/-- Verbatim: ErdosTernary2.lean L8997. -/
def gstAffineMulCarryS (A z T p : Nat) : Nat := (z + A * (T % 3^p)) / 3^p

/-- Verbatim: ErdosTernary2.lean L9318. -/
def GSTBadPairS (C d : Nat) : Prop := ¬ (d = 2 ∧ (C = 0 ∨ C = 3))

/-- Verbatim: ErdosTernary2.lean L12247. -/
def gstPrefixedModulusS (B q : Nat) : Nat := B * 3^q

/-- Verbatim: ErdosTernary2.lean L12669. -/
def GSTNo22S (X : Nat) : Prop := ∀ j, ¬ (gstDigitS X j = 2 ∧ gstDigitS X (j+1) = 2)

namespace GSTCanonicalSevenAxisBridge
/-- Verbatim: GSTCanonicalSevenAxisBridge.lean L22. -/
def digit3 (R p : Nat) : Nat := R / 3^p % 3
end GSTCanonicalSevenAxisBridge

namespace GSTFourPowerDirectResidue
/-- Verbatim: GSTFourPowerDirectResidue.lean L9. -/
def digit3 (R p : Nat) : Nat := R / 3^p % 3
/-- GSTFourPowerDirectResidue.lean L77. -/
axiom digit3_eq_of_mod_next (R S p : Nat) (hmod : R % 3^(p+1) = S % 3^(p+1)) :
    digit3 R p = digit3 S p
end GSTFourPowerDirectResidue

namespace GSTTowerFire
/-- Verbatim: GSTTowerFire.lean L50. -/
def c (n : Nat) : Nat := (4^(3^n) - 1) / 3^(n+1)
/-- GSTTowerFire.lean L55. -/
axiom four_pow_three_pow_eq (n : Nat) : 4^(3^n) = 1 + 3^(n+1) * c n
end GSTTowerFire

namespace GSTWorldtraceArithmetic
/-- GSTWorldtraceArithmetic.lean L88. -/
axiom one_add_pow_three_term (x j : Nat) :
    ∃ R : Nat, (1+x)^j = 1 + j*x + Nat.choose j 2 * x * x + x*x*x*R
/-- GSTWorldtraceArithmetic.lean L156. -/
axiom wt_rebase (m : Nat) : 4^(1+3*m) = 4 * 64^m
/-- GSTWorldtraceArithmetic.lean L163, with `Nat.ModEq 729` unfolded (the `≡ [MOD _]` notation is
Mathlib's; `Nat.ModEq n a b` is by definition `a % n = b % n`, which is how the law file uses it). -/
axiom wt_quad_mod729 (m : Nat) : 4^(1+3*m) % 729 = (4 + 252*m + 15876*Nat.choose m 2) % 729
/-- GSTWorldtraceArithmetic.lean L810. -/
axiom pair_read_fire_general (T u j : Nat) (hj : 4 ≤ j) (hT : 4^T < 3^(j+2))
    (hkill : 18 ≤ (4^T * u * 16) % 27) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(T + 3^(j+1)*u)) (j+4) = 2
/-- GSTWorldtraceArithmetic.lean L1010. -/
axiom four_pow_mod9 (r : Nat) : (4:Nat)^r % 9 = 4^(r % 3) % 9
end GSTWorldtraceArithmetic

/-- ErdosTernary2.lean L12250. -/
axiom gst_prefixed_residue_exactS (P B H E q : Nat) (hB : 1 ≤ B) (hP : P < B) (hE : E = P + B*H) :
    E % gstPrefixedModulusS B q = P + B*(H % 3^q)
/-- ErdosTernary2.lean L12288. -/
axiom gst_prefixed_digit_two_iff_residue_jumpS (P B H E q : Nat) (hB : 1 ≤ B) (hP : P < B)
    (hE : E = P + B*H) : gstDigitS H q = 2 ↔
      E % gstPrefixedModulusS B (q+1) = E % gstPrefixedModulusS B q + 2 * gstPrefixedModulusS B q
/-- ErdosTernary2.lean L12673. -/
axiom gst_no22_of_seeded_badS (D X : Nat) (hD : D < 4)
    (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j)) : GSTNo22S X
/-- ErdosTernary2.lean L12682. -/
axiom gst_no22_div_three_powS (X q : Nat) (hno : GSTNo22S X) : GSTNo22S (X / 3^q)
/-- ErdosTernary2.lean L12734. -/
axiom gst_no22_nine_power_boundS (X m : Nat) (hX : X < 9^m) (hno : GSTNo22S X) :
    8 * X ≤ 7 * (9^m - 1)

namespace GSTClimbInfiniteFamily
/-- GSTClimbInfiniteFamily.lean L356 (the repository's kill chain). -/
axiom no22_of_digit_two (K p : Nat) (h : GSTFourPowerDirectResidue.digit3 (4^K) p = 2) :
    noTernaryTwo (4^K) = false
end GSTClimbInfiniteFamily

-- ================= end of the stand-in header; law-file bodies follow =================
