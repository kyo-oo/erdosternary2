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
-- Operation 114, seat S5 (GST-only law builder): WORLDTRACE ROWS READ THROUGH THE TAIL LAWS.
-- Repository mathematics only: ErdosTernary2.lean (the monolith) and GSTWorldtraceArithmetic.lean
-- (with GSTTowerFire, GSTFourPowerDirectResidue, GSTClimbInfiniteFamily, GSTCanonicalSevenAxisBridge).
-- Ingredient line numbers are listed in operation-114/reports/S5.md and in the doc comments.
-- Tactics used: exact, apply, intro, rw, unfold, obtain/rcases (case splits), decide (closed numerals
-- only), omega (linear arithmetic over naturals), Classical.byContradiction (contrapositive of a
-- universal statement, as in the repository's own kill proofs), `conv => lhs; rw` (core form of a
-- left-side-only rewrite; repaired by seat R5, wave 13).
-- No sorry / admit / axiom / native_decide / set_option.

/-! ## 0. Definitional bridges -/

/-- `GSTCanonicalSevenAxisBridge.digit3` (GSTCanonicalSevenAxisBridge.lean L22) and the monolith's
`gstDigitS` (ErdosTernary2.lean L8993) are the same function `R / 3^p % 3`. -/
theorem op114_s5_digit3_eq_gstDigitS (R p : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 R p = gstDigitS R p := rfl

#print axioms op114_s5_digit3_eq_gstDigitS

/-! ## 1. Law (a): the dust power is a prefixed chart, its Worldtrace tail is its residue tower
Main.lean L171 (the_worldtrace_wire, built from GSTWorldtraceArithmetic.wt_quad_mod729 and
wt_row_five_read) composed with ErdosTernary2.lean L12288
(gst_prefixed_digit_two_iff_residue_jumpS).  The chart is `E = 4 + 252 * H` with
`H = (64^m - 1)/63` the Worldtrace tail: `4^(1+3m) = 4 * 64^m = 4 * (1 + 63 H)`. -/

/-- The Worldtrace tail of the dust power `4^(1+3m)`: `H m = (64^m - 1)/63`. -/
def op114_s5_wtTail (m : Nat) : Nat := (64 ^ m - 1) / 63

/-- The tail is exact: `64^m = 1 + 63 * H m` (the three-term binomial ladder of the repository,
GSTWorldtraceArithmetic.lean L88, gives that `63` divides `64^m - 1`). -/
theorem op114_s5_wtTail_eq (m : Nat) : 64 ^ m = 1 + 63 * op114_s5_wtTail m := by
  obtain ⟨R, hR⟩ := GSTWorldtraceArithmetic.one_add_pow_three_term 63 m
  have h1 : (1 + 63 : Nat) = 64 := by decide
  rw [h1] at hR
  have hsplit : 64 ^ m = 1 + 63 * (m + Nat.choose m 2 * 63 + 63 * 63 * R) := by
    rw [hR]
    omega
  unfold op114_s5_wtTail
  rw [hsplit, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

#print axioms op114_s5_wtTail_eq

/-- **THE DUST CHART.**  Every dust power is `4 + 252 * H m`: the chart `E = P + B * H` of
ErdosTernary2.lean L12250/L12288 with prefix `P = 4`, base `B = 252` and tail `H m`
(built from `wt_rebase`, GSTWorldtraceArithmetic.lean L156). -/
theorem op114_s5_dust_chart (m : Nat) : 4 ^ (1 + 3 * m) = 4 + 252 * op114_s5_wtTail m := by
  rw [GSTWorldtraceArithmetic.wt_rebase m, op114_s5_wtTail_eq m]
  omega

#print axioms op114_s5_dust_chart

/-- The residue of the dust power modulo `252 * 3^q` is `4 + 252 * (H m % 3^q)`
(ErdosTernary2.lean L12250 on the dust chart). -/
theorem op114_s5_dust_residue_exact (m q : Nat) :
    4 ^ (1 + 3 * m) % (252 * 3 ^ q) = 4 + 252 * (op114_s5_wtTail m % 3 ^ q) :=
  gst_prefixed_residue_exactS 4 252 (op114_s5_wtTail m) (4 ^ (1 + 3 * m)) q
    (by decide) (by decide) (op114_s5_dust_chart m)

#print axioms op114_s5_dust_residue_exact

/-- **THE DUST JUMP LAW.**  Row `q` of the Worldtrace tail is 2 exactly when the residue tower of the
dust power `4^(1+3m)` itself (modulo `252 * 3^q`) makes the jump `+ 2 * (252 * 3^q)`
(ErdosTernary2.lean L12288 on the dust chart).  Exact for every level `q`. -/
theorem op114_s5_dust_jump (m q : Nat) :
    gstDigitS (op114_s5_wtTail m) q = 2 ↔
      4 ^ (1 + 3 * m) % (252 * 3 ^ (q + 1)) =
        4 ^ (1 + 3 * m) % (252 * 3 ^ q) + 2 * (252 * 3 ^ q) :=
  gst_prefixed_digit_two_iff_residue_jumpS 4 252 (op114_s5_wtTail m) (4 ^ (1 + 3 * m)) q
    (by decide) (by decide) (op114_s5_dust_chart m)

#print axioms op114_s5_dust_jump

/-- **THE ROW SHIFT.**  Because `4^(1+3m) = 4 + 9 * (28 * H m)`, row `q + 2` of the dust power is
row `q` of `28 * H m`: the power's own rows are the Worldtrace tail read through the factor 28. -/
theorem op114_s5_dust_row_shift (m q : Nat) :
    gstDigitS (4 ^ (1 + 3 * m)) (q + 2) = gstDigitS (28 * op114_s5_wtTail m) q := by
  have h32 : (3:Nat) ^ 2 = 9 := by decide
  have hpow : (3:Nat) ^ (q + 2) = 9 * 3 ^ q := by
    rw [Nat.pow_add, h32, Nat.mul_comm]
  -- `4^(1+3m) = 4 + 9 * (28 * H m)`, written in the exact shape `(x + y * z) / y` of
  -- `Nat.add_mul_div_left` (core states it as `(x + y * z) / y`, not `(x + z * y) / y`).
  have hE : 4 ^ (1 + 3 * m) = 4 + 9 * (28 * op114_s5_wtTail m) := by
    rw [op114_s5_dust_chart m]
    omega
  unfold gstDigitS
  rw [hpow, hE, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left 4 (28 * op114_s5_wtTail m) (by decide : 0 < 9),
    Nat.div_eq_of_lt (by decide : (4:Nat) < 9), Nat.zero_add]

#print axioms op114_s5_dust_row_shift

/-- Multiplication by 28 (= 1 + 27) changes no digit at rows 0, 1, 2 (the perturbation `27 * H`
is a multiple of 3, 9, 27). -/
theorem op114_s5_mul28_rows_agree (H : Nat) {q : Nat} (hq : q ≤ 2) :
    gstDigitS (28 * H) q = gstDigitS H q := by
  -- `Nat.add_mul_mod_self_left` rewrites exactly `(x + y * z) % y`; each `show` puts the
  -- perturbation `27 * H` in that shape (`3 * (9 * H)`, `9 * (3 * H)`, `27 * H`).
  have hmod : (28 * H) % 3 ^ (q + 1) = H % 3 ^ (q + 1) := by
    rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · rcases Nat.lt_or_ge q 1 with hq1 | hq1
      · rw [show q = 0 by omega, show (3:Nat) ^ (0 + 1) = 3 by decide,
          show 28 * H = H + 3 * (9 * H) by omega, Nat.add_mul_mod_self_left]
      · rw [show q = 1 by omega, show (3:Nat) ^ (1 + 1) = 9 by decide,
          show 28 * H = H + 9 * (3 * H) by omega, Nat.add_mul_mod_self_left]
    · rw [show q = 2 by omega, show (3:Nat) ^ (2 + 1) = 27 by decide,
        show 28 * H = H + 27 * H by omega, Nat.add_mul_mod_self_left]
  exact GSTFourPowerDirectResidue.digit3_eq_of_mod_next (28 * H) H q hmod

#print axioms op114_s5_mul28_rows_agree

/-- **ROWS 2, 3, 4 ARE JUMPS.**  For `q ∈ {0, 1, 2}`: row `q + 2` of the dust power is 2 exactly
when the power's residue tower (mod `252 * 3^q`) makes the jump `+ 2 * (252 * 3^q)`. -/
theorem op114_s5_dust_row_iff_jump (m : Nat) {q : Nat} (hq : q ≤ 2) :
    gstDigitS (4 ^ (1 + 3 * m)) (q + 2) = 2 ↔
      4 ^ (1 + 3 * m) % (252 * 3 ^ (q + 1)) =
        4 ^ (1 + 3 * m) % (252 * 3 ^ q) + 2 * (252 * 3 ^ q) := by
  rw [op114_s5_dust_row_shift m q, op114_s5_mul28_rows_agree (op114_s5_wtTail m) hq]
  exact op114_s5_dust_jump m q

#print axioms op114_s5_dust_row_iff_jump

/-- **A LOW JUMP KILLS.**  A `+2` jump of the dust tower at level `q ≤ 2` is a digit two of the dust
power, hence kills it through the repository's kill chain (ErdosTernary2.lean L12288 and
GSTClimbInfiniteFamily.lean L356, the chain of GSTWorldtraceArithmetic.lean L415/L761). -/
theorem op114_s5_dust_jump_kills (m : Nat) {q : Nat} (hq : q ≤ 2)
    (hj : gstDigitS (op114_s5_wtTail m) q = 2) :
    noTernaryTwo (4 ^ (1 + 3 * m)) = false := by
  have hd : gstDigitS (4 ^ (1 + 3 * m)) (q + 2) = 2 := by
    rw [op114_s5_dust_row_shift m q, op114_s5_mul28_rows_agree (op114_s5_wtTail m) hq]
    exact hj
  exact GSTClimbInfiniteFamily.no22_of_digit_two (1 + 3 * m) (q + 2) hd

#print axioms op114_s5_dust_jump_kills

/-- **ROW FIVE IS NOT A JUMP (counterexample to the naive reading).**  For `m = 2` the Worldtrace
tail has digit 2 at level 3 (so the dust tower jumps at level 3) while row 5 of the power is 1:
from row 5 on the rows are read through a carry, not as jumps.  Closed numerals. -/
theorem op114_s5_dust_row_five_counterexample :
    gstDigitS (op114_s5_wtTail 2) 3 = 2 ∧ gstDigitS (4 ^ (1 + 3 * 2)) 5 ≠ 2 := by
  decide

#print axioms op114_s5_dust_row_five_counterexample

/-! ### The quadratic blade of Main.lean L171 on the same chart -/

/-- The quadratic blade `4 + 252 m + 15876 C(m,2)` is the chart `4 + 252 * (m + 63 C(m,2))`. -/
theorem op114_s5_quad_chart (m : Nat) :
    4 + 252 * m + 15876 * Nat.choose m 2 = 4 + 252 * (m + 63 * Nat.choose m 2) := by
  omega

#print axioms op114_s5_quad_chart

/-- **THE QUADRATIC BLADE JUMP LAW.**  Row `q` of the blade's tail `m + 63 C(m,2)` is 2 exactly when
the blade's residue tower (mod `252 * 3^q`) jumps by `2 * (252 * 3^q)` (L12288 on the blade). -/
theorem op114_s5_quad_jump (m q : Nat) :
    gstDigitS (m + 63 * Nat.choose m 2) q = 2 ↔
      (4 + 252 * m + 15876 * Nat.choose m 2) % (252 * 3 ^ (q + 1)) =
        (4 + 252 * m + 15876 * Nat.choose m 2) % (252 * 3 ^ q) + 2 * (252 * 3 ^ q) :=
  gst_prefixed_digit_two_iff_residue_jumpS 4 252 (m + 63 * Nat.choose m 2)
    (4 + 252 * m + 15876 * Nat.choose m 2) q (by decide) (by decide) (op114_s5_quad_chart m)

#print axioms op114_s5_quad_jump

/-- The Worldtrace tail is the blade's tail up to a multiple of 81 (`63^2 = 49 * 81`). -/
theorem op114_s5_wtTail_mod81 (m : Nat) :
    op114_s5_wtTail m % 81 = (m + Nat.choose m 2 * 63) % 81 := by
  obtain ⟨R, hR⟩ := GSTWorldtraceArithmetic.one_add_pow_three_term 63 m
  have h1 : (1 + 63 : Nat) = 64 := by decide
  rw [h1] at hR
  have hnum : 1 + m * 63 + Nat.choose m 2 * 63 * 63 + 63 * 63 * 63 * R - 1
      = 63 * (m + Nat.choose m 2 * 63 + 63 * 63 * R) := by omega
  have hsplit : op114_s5_wtTail m = m + Nat.choose m 2 * 63 + 63 * 63 * R := by
    unfold op114_s5_wtTail
    rw [hR, hnum, Nat.mul_div_cancel_left _ (by decide)]
  rw [hsplit, show 63 * 63 * R = 81 * (49 * R) from by omega, Nat.add_mul_mod_self_left]

#print axioms op114_s5_wtTail_mod81

/-- Consequently the Worldtrace tail and the blade's tail agree on rows 0, 1, 2, 3. -/
theorem op114_s5_wtTail_quadratic_rows (m : Nat) {q : Nat} (hq : q ≤ 3) :
    gstDigitS (op114_s5_wtTail m) q = gstDigitS (m + Nat.choose m 2 * 63) q := by
  have h81 : (3:Nat) ^ 4 = 81 := by decide
  have hdvd : 3 ^ (q + 1) ∣ 81 := by
    rw [← h81]
    exact Nat.pow_dvd_pow 3 (show q + 1 ≤ 4 by omega)
  have hmod : op114_s5_wtTail m % 3 ^ (q + 1) = (m + Nat.choose m 2 * 63) % 3 ^ (q + 1) := by
    rw [← Nat.mod_mod_of_dvd (op114_s5_wtTail m) hdvd,
      ← Nat.mod_mod_of_dvd (m + Nat.choose m 2 * 63) hdvd, op114_s5_wtTail_mod81]
  exact GSTFourPowerDirectResidue.digit3_eq_of_mod_next _ _ q hmod

#print axioms op114_s5_wtTail_quadratic_rows

/-- The dust tower's jumps at levels 0..3 are the quadratic blade's jumps. -/
theorem op114_s5_quad_jump_agrees (m : Nat) {q : Nat} (hq : q ≤ 3) :
    gstDigitS (op114_s5_wtTail m) q = 2 ↔ gstDigitS (m + Nat.choose m 2 * 63) q = 2 := by
  rw [op114_s5_wtTail_quadratic_rows m hq]

#print axioms op114_s5_quad_jump_agrees

/-- **ROWS 2, 3, 4 OF THE DUST POWER ARE THE BLADE'S JUMPS** (Main.lean L171 through L12288):
for `q ≤ 2`, row `q + 2` of `4^(1+3m)` is 2 exactly when row `q` of the quadratic blade's tail
`m + 63 C(m,2)` is 2. -/
theorem op114_s5_dust_rows_read_quadratic_blade (m : Nat) {q : Nat} (hq : q ≤ 2) :
    gstDigitS (4 ^ (1 + 3 * m)) (q + 2) = 2 ↔ gstDigitS (m + Nat.choose m 2 * 63) q = 2 := by
  rw [op114_s5_dust_row_shift m q, op114_s5_mul28_rows_agree (op114_s5_wtTail m) hq,
    op114_s5_wtTail_quadratic_rows m (show q ≤ 3 by omega)]

#print axioms op114_s5_dust_rows_read_quadratic_blade

/-- **EVERY ROW UP TO FIVE IS THE QUADRATIC.**  `wt_row_five_read` (GSTWorldtraceArithmetic.lean
L229, the second component of Main.lean L171) is the instance `p = 5`: the dust power and the
quadratic blade agree on every row `p ≤ 5`, because `wt_quad_mod729` (L163) makes their residues
agree modulo `729 = 3^6`. -/
theorem op114_s5_quadratic_blade_rows (m : Nat) {p : Nat} (hp : p ≤ 5) :
    GSTCanonicalSevenAxisBridge.digit3 (4 ^ (1 + 3 * m)) p
      = GSTCanonicalSevenAxisBridge.digit3 (4 + 252 * m + 15876 * Nat.choose m 2) p := by
  have h729 : (3:Nat) ^ 6 = 729 := by decide
  have hdvd : 3 ^ (p + 1) ∣ 729 := by
    rw [← h729]
    exact Nat.pow_dvd_pow 3 (show p + 1 ≤ 6 by omega)
  have h' : 4 ^ (1 + 3 * m) % 729 = (4 + 252 * m + 15876 * Nat.choose m 2) % 729 :=
    GSTWorldtraceArithmetic.wt_quad_mod729 m
  have hmod : 4 ^ (1 + 3 * m) % 3 ^ (p + 1) = (4 + 252 * m + 15876 * Nat.choose m 2) % 3 ^ (p + 1) := by
    rw [← Nat.mod_mod_of_dvd (4 ^ (1 + 3 * m)) hdvd,
      ← Nat.mod_mod_of_dvd (4 + 252 * m + 15876 * Nat.choose m 2) hdvd, h']
  exact GSTFourPowerDirectResidue.digit3_eq_of_mod_next _ _ p hmod

#print axioms op114_s5_quadratic_blade_rows

/-! ## 2. Law (b): the bad-language ceiling on Worldtrace dust prefixes
ErdosTernary2.lean L12673 (seeded badness forbids `22`), L12734 (the exact magnitude bound of a
no-`22` word) and the kill chain of GSTWorldtraceArithmetic.lean L415/L761. -/

/-- The length-`2n` ternary prefix of any number is below `9^n` (`3^(2n) = 9^n`). -/
theorem op114_s5_prefix_mod_lt (E n : Nat) : E % 3 ^ (2 * n) < 9 ^ n := by
  have h9 : (3:Nat) ^ (2 * n) = 9 ^ n := by
    rw [Nat.pow_mul, show (3:Nat) ^ 2 = 9 from by decide]
  rw [← h9]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

#print axioms op114_s5_prefix_mod_lt

/-- **THE DUST PREFIX CEILING.**  Every 22-free dust prefix of even length `2q` satisfies the
bad-language ceiling `8 X ≤ 7 (9^q - 1)` (L12734 on `X = 4^(1+3m) % 3^(2q)`). -/
theorem op114_s5_dust_prefix_ceiling (m q : Nat) (hno : GSTNo22S (4 ^ (1 + 3 * m) % 3 ^ (2 * q))) :
    8 * (4 ^ (1 + 3 * m) % 3 ^ (2 * q)) ≤ 7 * (9 ^ q - 1) :=
  gst_no22_nine_power_boundS _ q (op114_s5_prefix_mod_lt _ q) hno

#print axioms op114_s5_dust_prefix_ceiling

/-- The ceiling follows already from complete seeded badness of the dust prefix (L12673 + L12734). -/
theorem op114_s5_dust_prefix_ceiling_of_seeded_bad (D m q : Nat) (hD : D < 4)
    (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D (4 ^ (1 + 3 * m) % 3 ^ (2 * q)) j)
      (gstDigitS (4 ^ (1 + 3 * m) % 3 ^ (2 * q)) j)) :
    8 * (4 ^ (1 + 3 * m) % 3 ^ (2 * q)) ≤ 7 * (9 ^ q - 1) :=
  op114_s5_dust_prefix_ceiling m q (gst_no22_of_seeded_badS D _ hD hbad)

#print axioms op114_s5_dust_prefix_ceiling_of_seeded_bad

/-- A digit below the cut of a ternary prefix is the digit of the whole number
(GSTFourPowerDirectResidue.lean L77). -/
theorem op114_s5_digit_of_prefix (E n j : Nat) (hj : j < n) :
    gstDigitS (E % 3 ^ n) j = gstDigitS E j := by
  have hle : j + 1 ≤ n := hj
  have h := GSTFourPowerDirectResidue.digit3_eq_of_mod_next E (E % 3 ^ n) j
    (Nat.mod_mod_of_dvd E (Nat.pow_dvd_pow 3 hle)).symm
  exact h.symm

#print axioms op114_s5_digit_of_prefix

/-- **THE CEILING FORCES A DIGIT TWO.**  A number whose length-`2n` ternary prefix violates the
ceiling `8 X ≤ 7 (9^n - 1)` has a digit 2 below row `2n`: the prefix contains the word `22`
(contrapositive of L12734), and the first 2 of that word is a digit of the number itself. -/
theorem op114_s5_prefix_ceiling_forces_two (E n : Nat)
    (hviol : 7 * (9 ^ n - 1) < 8 * (E % 3 ^ (2 * n))) :
    ∃ j, j < 2 * n ∧ gstDigitS E j = 2 := by
  have hX : E % 3 ^ (2 * n) < 9 ^ n := op114_s5_prefix_mod_lt E n
  have hno : ¬ GSTNo22S (E % 3 ^ (2 * n)) := by
    intro hno
    have hb := gst_no22_nine_power_boundS _ n hX hno
    exact absurd (Nat.lt_of_le_of_lt hb hviol) (Nat.lt_irrefl _)
  have hex : ∃ j, gstDigitS (E % 3 ^ (2 * n)) j = 2 ∧ gstDigitS (E % 3 ^ (2 * n)) (j + 1) = 2 := by
    apply Classical.byContradiction
    intro hc
    apply hno
    intro j hj
    exact hc ⟨j, hj⟩
  obtain ⟨j, hj, _⟩ := hex
  have hlt : E % 3 ^ (2 * n) < 3 ^ (2 * n) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rcases Nat.lt_or_ge j (2 * n) with hj2 | hj2
  · rw [op114_s5_digit_of_prefix E (2 * n) j hj2] at hj
    exact ⟨j, hj2, hj⟩
  · exfalso
    have hzero : E % 3 ^ (2 * n) / 3 ^ j = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega)))
    unfold gstDigitS at hj
    rw [hzero] at hj
    exact absurd hj (by decide)

#print axioms op114_s5_prefix_ceiling_forces_two

/-- **THE CEILING KILLS.**  A dust exponent `1 + 3m` whose length-`2q` prefix violates the
ceiling is killed through the repository's kill chain (`no22_of_digit_two`, the chain of
GSTWorldtraceArithmetic.lean L415 and L761). -/
theorem op114_s5_dust_prefix_ceiling_kill (m q : Nat)
    (hviol : 7 * (9 ^ q - 1) < 8 * (4 ^ (1 + 3 * m) % 3 ^ (2 * q))) :
    noTernaryTwo (4 ^ (1 + 3 * m)) = false := by
  obtain ⟨j, _, hj⟩ := op114_s5_prefix_ceiling_forces_two (4 ^ (1 + 3 * m)) q hviol
  exact GSTClimbInfiniteFamily.no22_of_digit_two (1 + 3 * m) j hj

#print axioms op114_s5_dust_prefix_ceiling_kill

/-! ## 3. Law (c): every trunk `T ≡ 4 (mod 9)` with a deep branch fires
GSTWorldtraceArithmetic.lean L810 (pair_read_fire_general, which uses `c_mod81`,
GSTTowerFire.lean L143) composed with the mod-27 period of `4^T` (GSTTowerFire.lean L55). -/

/-- `(1 + 27k)^n` is 1 modulo 27 (induction on `n`; no binomial expansion needed).  Each `rw`
closes its goal: `x ^ 0 % 27 = 1` and `(1 * (1 % 27)) % 27 = 1` hold by reduction. -/
theorem op114_s5_one_add_mul_pow_mod (k n : Nat) : (1 + 27 * k) ^ n % 27 = 1 := by
  induction n with
  | zero =>
      rw [Nat.pow_zero]
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, Nat.add_mul_mod_self_left]

#print axioms op114_s5_one_add_mul_pow_mod

/-- **THE TRUNK RESIDUE.**  For every trunk `T ≡ 4 (mod 9)`, `4^T ≡ 13 (mod 27)`: the period
`4^9 = 1 + 27 * c 2` (GSTTowerFire.lean L55, the tower constant) and `4^4 = 256 = 9 * 27 + 13`. -/
theorem op114_s5_four_pow_mod27_of_mod_nine_four (T : Nat) (hT : T % 9 = 4) :
    (4:Nat) ^ T % 27 = 13 := by
  have hW : T = 9 * (T / 9) + 4 := by
    -- `Nat.div_add_mod` is stated as `n * (m / n) + m % n = m` in core.
    have hdm := Nat.div_add_mod T 9
    omega
  have h49 : (4:Nat) ^ 9 = 1 + 27 * GSTTowerFire.c 2 := by
    have h32 : (3:Nat) ^ 2 = 9 := by decide
    have h27 : (3:Nat) ^ (2 + 1) = 27 := by decide
    have h := GSTTowerFire.four_pow_three_pow_eq 2
    rw [h32, h27] at h
    exact h
  have h4 : (4:Nat) ^ 4 = 256 := by decide
  -- `conv => lhs; ...` is the core form of `conv_lhs => ...`: only the left side is rewritten, so
  -- the `T` inside `T / 9` on the right is untouched.
  have hexp : (4:Nat) ^ T = 256 * (1 + 27 * GSTTowerFire.c 2) ^ (T / 9) := by
    conv => lhs; rw [hW, Nat.pow_add, Nat.pow_mul, h49, h4]
    exact Nat.mul_comm _ _
  rw [hexp, Nat.mul_mod, op114_s5_one_add_mul_pow_mod]

#print axioms op114_s5_four_pow_mod27_of_mod_nine_four

/-- The mod-9 period law (`four_pow_mod9`, GSTWorldtraceArithmetic.lean L1010) gives the trunk
residue `4` modulo 9 for the same trunks. -/
theorem op114_s5_four_pow_mod9_of_mod_nine_four (T : Nat) (hT : T % 9 = 4) :
    (4:Nat) ^ T % 9 = 4 := by
  rw [GSTWorldtraceArithmetic.four_pow_mod9 T, show T % 3 = 1 by omega, Nat.pow_one]

#print axioms op114_s5_four_pow_mod9_of_mod_nine_four

/-- The mod-9 period law alone does not reach the kill zone: the three residues `r ≡ 4 (mod 9)`
below 27 give the kill residues `(r * 16) % 27` = 10, 19, 1, and only 19 is `≥ 18`. -/
theorem op114_s5_mod9_alone_is_not_enough :
    (4 * 16) % 27 = 10 ∧ (13 * 16) % 27 = 19 ∧ (22 * 16) % 27 = 1 := by
  decide

#print axioms op114_s5_mod9_alone_is_not_enough

/-- **THE TRUNK-FOUR FIRE.**  Every trunk `T ≡ 4 (mod 9)` carrying a single deep branch fires at
row `j + 4`: `digit3 (4^(T + 3^(j+1))) (j+4) = 2` for every `j ≥ 4` with `4^T < 3^(j+2)`
(pair_read_fire_general, GSTWorldtraceArithmetic.lean L810; kill residue `13 * 16 = 19`). -/
theorem op114_s5_trunk_four_fire (T j : Nat) (hT : T % 9 = 4) (hj : 4 ≤ j)
    (hsmall : 4 ^ T < 3 ^ (j + 2)) :
    GSTCanonicalSevenAxisBridge.digit3 (4 ^ (T + 3 ^ (j + 1))) (j + 4) = 2 := by
  have h13 := op114_s5_four_pow_mod27_of_mod_nine_four T hT
  have hkill : 18 ≤ (4 ^ T * 1 * 16) % 27 := by
    rw [Nat.mul_one, Nat.mul_mod (4 ^ T) 16 27, h13]
    omega
  have h := GSTWorldtraceArithmetic.pair_read_fire_general T 1 j hj hsmall hkill
  rw [Nat.mul_one] at h
  exact h

#print axioms op114_s5_trunk_four_fire

/-- The same family is killed outright (`no22_of_digit_two`, the chain of L415/L761). -/
theorem op114_s5_trunk_four_kill (T j : Nat) (hT : T % 9 = 4) (hj : 4 ≤ j)
    (hsmall : 4 ^ T < 3 ^ (j + 2)) :
    noTernaryTwo (4 ^ (T + 3 ^ (j + 1))) = false :=
  GSTClimbInfiniteFamily.no22_of_digit_two (T + 3 ^ (j + 1)) (j + 4)
    (op114_s5_trunk_four_fire T j hT hj hsmall)

#print axioms op114_s5_trunk_four_kill

/-- **THE TRUNK-FOUR BRANCH FIRE.**  The repository's branch set `{1, 4, 7}` (pair_read_fire,
GSTWorldtraceArithmetic.lean L736) fires on every trunk `T ≡ 4 (mod 9)` (kill residues
19, 22, 25). -/
theorem op114_s5_trunk_four_branch_fire (T u j : Nat) (hT : T % 9 = 4)
    (hu : u = 1 ∨ u = 4 ∨ u = 7) (hj : 4 ≤ j) (hsmall : 4 ^ T < 3 ^ (j + 2)) :
    GSTCanonicalSevenAxisBridge.digit3 (4 ^ (T + 3 ^ (j + 1) * u)) (j + 4) = 2 := by
  have h13 := op114_s5_four_pow_mod27_of_mod_nine_four T hT
  have hkill : 18 ≤ (4 ^ T * u * 16) % 27 := by
    rw [Nat.mul_mod (4 ^ T * u) 16 27, Nat.mul_mod (4 ^ T) u 27, h13]
    rcases hu with rfl | rfl | rfl <;> omega
  exact GSTWorldtraceArithmetic.pair_read_fire_general T u j hj hsmall hkill

#print axioms op114_s5_trunk_four_branch_fire


-- Operation 114, seat S5: auxiliary laws (the exact carry read of every Worldtrace row, and the
-- ceiling under ternary cuts).  Kept apart from S5WorldtraceTailLaw.lean so that the three target
-- laws compile independently.  Repository mathematics only.  No sorry / admit / axiom /
-- native_decide / set_option.

/-- Row `q` of `28 * H` is row `q` of `H` plus the carry `⌊28 (H % 3^q) / 3^q⌋`, modulo 3. -/
theorem op114_s5_mul28_div_read (H p : Nat) (hp : 0 < p) :
    28 * H / p % 3 = ((H / p % 3 + 28 * (H % p) / p) % 3) % 3 := by
  -- `H = p * (H / p) + H % p` (core states `Nat.div_add_mod` as `n * (m / n) + m % n = m`), hence
  -- `28 * H = 28 * (H % p) + p * (28 * (H / p))`: the exact shape `(x + y * z) / y` that
  -- `Nat.add_mul_div_left` rewrites (core states it as `(x + y * z) / y = x / y + z`).
  have hdm : p * (H / p) + H % p = H := Nat.div_add_mod H p
  have hsplit : 28 * H = 28 * (H % p) + p * (28 * (H / p)) := by
    have h1 : 28 * H = 28 * (p * (H / p) + H % p) := by rw [hdm]
    rw [h1, Nat.mul_add, Nat.mul_left_comm, Nat.add_comm]
  rw [hsplit, Nat.add_mul_div_left (28 * (H % p)) (28 * (H / p)) hp]
  -- `28 * (H / p) = H / p + 27 * (H / p)`: the perturbation is a multiple of 3.
  have hz : 28 * (H / p) = H / p + 3 * (9 * (H / p)) := by omega
  rw [hz]
  omega

#print axioms op114_s5_mul28_div_read

/-- **THE CARRY READ OF EVERY WORLDTRACE ROW.**  Row `q + 2` of the dust power is the jump digit
of its residue tower (row `q` of the Worldtrace tail) plus the carry
`⌊28 (H % 3^q) / 3^q⌋`, modulo 3.  The carry vanishes exactly for `q ≤ 2`. -/
theorem op114_s5_dust_row_carry_read (m q : Nat) :
    gstDigitS (4 ^ (1 + 3 * m)) (q + 2)
      = ((gstDigitS (op114_s5_wtTail m) q + (28 * (op114_s5_wtTail m % 3 ^ q)) / 3 ^ q) % 3) % 3 := by
  rw [op114_s5_dust_row_shift m q]
  unfold gstDigitS
  exact op114_s5_mul28_div_read (op114_s5_wtTail m) (3 ^ q) (Nat.pow_pos (by decide))

#print axioms op114_s5_dust_row_carry_read

/-- **THE CEILING UNDER CUTS.**  A 22-free dust prefix of length `2n` keeps the ceiling after every
even ternary cut: `8 (X / 3^(2k)) ≤ 7 (9^(n-k) - 1)` for `k ≤ n`
(ErdosTernary2.lean L12682 + L12734). -/
theorem op114_s5_prefix_cut_ceiling (E n k : Nat) (hk : k ≤ n)
    (hno : GSTNo22S (E % 3 ^ (2 * n))) :
    8 * (E % 3 ^ (2 * n) / 3 ^ (2 * k)) ≤ 7 * (9 ^ (n - k) - 1) := by
  have hcut := gst_no22_div_three_powS (E % 3 ^ (2 * n)) (2 * k) hno
  have hX : E % 3 ^ (2 * n) < 9 ^ n := op114_s5_prefix_mod_lt E n
  have h32 : (3:Nat) ^ 2 = 9 := by decide
  have hprod : 9 ^ (n - k) * 3 ^ (2 * k) = 9 ^ n := by
    rw [← h32, ← Nat.pow_mul 3 2 (n - k), ← Nat.pow_add 3 (2 * (n - k)) (2 * k),
      show 2 * (n - k) + 2 * k = 2 * n by omega, Nat.pow_mul 3 2 n]
  have hlt : E % 3 ^ (2 * n) / 3 ^ (2 * k) < 9 ^ (n - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < (3:Nat))), hprod]
    exact hX
  exact gst_no22_nine_power_boundS _ (n - k) hlt hcut

#print axioms op114_s5_prefix_cut_ceiling
