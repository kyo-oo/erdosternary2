/-
rA16c_socket.lean — SELECTOR ROUND r16c — THE u* SOCKET OF THE MONOLITH IN CORE LEAN (Operation 114,
session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1d_statement`, `r4d_element`,
`r5b_order`, `r6a_selector`, `r7a_generator`, `r7b_modpow`, `r8c_omegatail`, `r9a_crown`,
`r9c_separation`, `rA11a_ustar`, `rA13a_stream`, `rA14b_climbfamily`; every imported module sorts
before this file).  No placeholders, no new axioms, no kernel-bypass tactics, no
`exponentiation.threshold` option: the kernel receipts below read every residue of `u*` through
the modular arithmetic of the lane (`R8C.e_mod_modPow`, `ustarMod`), so the kernel never forms a
power whose exponent reaches the default threshold.  Kernel evaluation (`decide`) only on closed
constants, on bounded universals below 501 (the lane's cap) and on one filter of the 128-entry
level-8 table.

This file ports `GSTUSTARSocket.lean` (the user's u* socket module: 46 declarations, 26 proof
bodies of the monolith are placeholders) to the lane.  The monolith's `digit3 x p` is the lane's
`d p x = x / 3 ^ p % 3`; its `lteCoeff L` is `R8C.lteCoeff L = e L`; its sets are the list
predicates of the lane (`R11A.MsetList`, `R11A.InStrata`); its integers are avoided (the two signed
statements carry their sign as a disjunction, as `R6A.Thin` does); core Lean has no `Nat.digits`
and no `Nat.factorial`, so `digits3` and `factorial` are defined below.

Every declaration of the monolith is present under its name, in the monolith's order (§1 … §7).
The theorems that `R11A` (`rA11a_ustar.lean`) and `R13A` (`rA13a_stream.lean`) already proved are
restated here in the monolith's form and proved from them.  Every other statement is proved, or
proved in a corrected form, or — where its proof needs an input the lane does not have — reduced to
a named clause.  The named clauses (all `def … : Prop`, none proved here, each listed as a
hypothesis of the theorems that use it):

  * `UstarSocket` (§7, the monolith's open socket): no positive integer multiple of `u*` is
    Cantor-clean — `∀ j, 1 ≤ j → ∃ w, udigit j w = 2`.  The monolith's own open object.
  * `UstarIrrational` (§4, the monolith's `ustar_irrational`, i.e. Mahler's theorem for `u*`):
    `¬ UstarRational`.  The monolith derives it from `MahlerSharp`, an input of another monolith
    file that the lane does not have; here it is the named hypothesis.
  * `ExpWindowLaw` (§5, clause (i) of `StabilizedDecimation`): row `w` of `4 ^ m` is the
    truncated-exponential read of the `u*`-window (`PhiExp`).  Clauses (ii) and (iii) are proved
    (`head_contact`, `step_law`); clause (i) is a kernel receipt at level 2 (`exp_window_receipt`)
    and the hypothesis of `m_strata_decimation_stabilized`.
  * `BankedWalls` (§6, the monolith's own hypothesis): every Cantorian `K > 500` exceeds `3 ^ 997`.
  * `ShadowCoreRides` (§7, THE OPEN BRIDGE of this file): every shadow `m ≥ 5` owns a covered
    anchor whose core rides the strata at every level.  The monolith's `ustar_socket_hypothesis`
    claims that `StabilizedDecimation` and `UstarSocket` alone kill every shadow `≥ 5`; the lane
    cannot derive it (a shadow puts its covered core in ONE stratum, `R11A.shadow_core_in_strata`,
    not in all of them, `R13A.refuted_window_extension`), so the theorem carries the bridge.

Corrections of the monolith (exact arithmetic: `../scripts/r16c_check.py`).
  * `socket_iff_gap`: the monolith's right-hand side `∀ B, ∃ w, ∀ a ∈ Mset w, a = 0 ∨ B < a` is
    TRUE without any hypothesis — the level `w = 0` witnesses it for every `B`, because
    `M_0 = {0}` (`gap_form_trivial`); so the monolith's equivalence is exactly the open socket
    (`socket_iff_gap_monolith`).  The corrected gap law asks for a level `1 ≤ w`
    (`socket_iff_gap`), and it is EQUIVALENT to the socket (both directions proved).
  * `decimation_receipt`: the range `j < 4000` of the monolith is a brute-force check of 3999
    cases; the lane's kernel receipts are capped at 501 (`decimation_receipt`: all `j < 501`), the
    universal part (`deathLevel_spec`) holds for every `j`, and the script checks the range of the
    monolith and every `j < 3 ^ 12`.
  * `extinction_receipt_1e11`: the range `j ≤ 10 ^ 11` cannot be evaluated in the kernel; the
    kernel receipt is `extinction_receipt_501` (every `1 ≤ j < 501` dies at a level `≤ 17`), the
    script checks every `j < 3 ^ 12` (death level `≤ 31`).
  * `ustar_irrational`: its proof is Mahler's theorem; the lane has no Mahler input, so the input
    is the named clause `UstarIrrational`.  The kernel receipt `ustar_not_rational_small` is the
    monolith's "no rational of height ≤ 3 ^ 20" on the range the kernel can evaluate (no rational
    `p / q` with `|p|, q ≤ 20` matches `u*` through seven digits).
  * `kappa_irrational`: the anchor defect `kappaS` and its rationality `KappaRational` are defined;
    the monolith's theorem (`kappa_irrational`, from the clause `UstarIrrational`) is stated
    below.

THE TWO SOCKETS.  `GSTUSTARSocket.lean` names `UstarSocket` (§7: no positive integer rides the
strata, i.e. no positive integer multiple of `u*` is Cantor-clean).  The selector monolith
`GSTShadowSelector.lean` names `ustar_socket` (no valid datum `(c, k, j)` has a clean power
`4 ^ (c + 3 ^ k * j)`); the lane ported it as `R6A.ustar_socket` and proved it equivalent to the
gate.  This file states both in the monoliths' forms: `ustar_socket_eq` identifies the selector
socket with `R6A.ustar_socket` and `ustar_socket_iff_gate` is the gate.  The two sockets are
different propositions (the rows of the powers of four against the digits of the integer multiples
of `u*`); the implication from the u* socket to the gate runs through the open bridge
`ShadowCoreRides` (`ustar_socket_hypothesis`).

Exact-arithmetic cross-check: `../scripts/r16c_check.py` (every statement on all `j < 3 ^ 12` and
all levels `≤ 12`, exact integers; MATCH / MISMATCH counts).
-/

import spine
import quiet_tree
import r1d_statement
import r4d_element
import r5b_order
import r6a_selector
import r7a_generator
import r7b_modpow
import r8c_omegatail
import r9a_crown
import r9c_separation
import rA11a_ustar
import rA13a_stream
import rA14b_climbfamily

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace R16C

/-! ### §1 The object `u* = log 4 / 3` -/

/-- The ladder rung (the monolith's `ustarL L := lteCoeff L`): the cascade unit `e L`. -/
def ustarL (L : Nat) : Nat := R8C.lteCoeff L

/-- The rung of this file is the rung of `R11A`: `ustarL L = R11A.ustarL L = e L`. -/
theorem ustarL_eq (L : Nat) : ustarL L = R11A.ustarL L := by
  unfold ustarL R11A.ustarL
  exact R8C.lteCoeff_eq L

/-- THE PRECISION-`s` VALUE OF `u*` (the monolith's `ustar`): the coherent read of the ladder at
scale `s`, `ustar s = ustarL (s - 1) % 3 ^ s`. -/
def ustar (s : Nat) : Nat := ustarL (s - 1) % 3 ^ s

/-- `ustar` is the `ustar` of `R11A`. -/
theorem ustar_eq (s : Nat) : ustar s = R11A.ustar s := by
  unfold ustar R11A.ustar
  rw [ustarL_eq]

/-- At precision zero the value is zero (`3 ^ 0 = 1`). -/
theorem ustar_zero : ustar 0 = 0 := by
  unfold ustar
  rw [Nat.pow_zero, Nat.mod_one]

/-- `u*` is a unit: `ustar n % 3 = 1` for `n ≥ 1`. -/
theorem ustar_mod_three (n : Nat) (hn : 1 ≤ n) : ustar n % 3 = 1 := by
  rw [ustar_eq]
  exact R11A.ustar_mod_three n hn

/-- `u*` at precision `s ≥ 1` by modular arithmetic: `ustarMod s = ustar s`, read from the residue
of `4 ^ (3 ^ (s - 1))` modulo `3 ^ (2 s)` (the kernel never forms the power). -/
def ustarMod (s : Nat) : Nat := R8C.cutModB (3 ^ (s - 1)) (s - 1) s

theorem ustarMod_eq (s : Nat) (hs : 1 ≤ s) : ustarMod s = ustar s := by
  unfold ustarMod ustar ustarL
  rw [R8C.lteCoeff_eq]
  exact (R8C.e_mod_modPow (s - 1) s hs).symm

/-- THE LEAST MODULAR INVERSE (the monolith's `modInv`): the least `x < B` with `u * x ≡ 1 [MOD B]`,
and `1` if there is none. -/
def modInv (u B : Nat) : Nat := ((List.range B).find? (fun x => u * x % B == 1)).getD 1

/-- The least inverse is the inverse of `R11A` (the largest one) whenever an inverse exists below
`B`: two inverses of `u` modulo `B` agree modulo `B` (`R11A.mul_inv_unique`), and both are `< B`. -/
theorem modInv_eq (u B : Nat) (h : ∃ x : Nat, x < B ∧ u * x % B = 1) :
    modInv u B = R11A.modInv u B := by
  obtain ⟨x, hx, hux⟩ := h
  have hmem : x ∈ List.range B := List.mem_range.mpr hx
  have hpred : (fun x => u * x % B == 1) x = true := by simp [hux]
  have his : ((List.range B).find? (fun x => u * x % B == 1)).isSome = true :=
    (List.find?_isSome).mpr ⟨x, hmem, hpred⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp his
  have hpy := List.find?_some hy
  have hmy := List.mem_of_find?_eq_some hy
  have hyB : y < B := List.mem_range.mp hmy
  have huy : u * y % B = 1 := by simpa using hpy
  have hR := R11A.modInv_spec u B ⟨x, hx, hux⟩
  unfold modInv
  rw [hy, Option.getD_some]
  have hco := R11A.mul_inv_unique u B y (R11A.modInv u B) huy hR.2
  rw [Nat.mod_eq_of_lt hyB, Nat.mod_eq_of_lt hR.1] at hco
  exact hco

/-- THE UNIT INVERSE (the monolith's `ustarInv`): `u*⁻¹` modulo `3 ^ n`, through the least
inverse. -/
def ustarInv (n : Nat) : Nat := modInv (ustar n) (3 ^ n)

/-- The inverse of this file is the inverse of `R11A` at every level. -/
theorem ustarInv_eq (n : Nat) : ustarInv n = R11A.ustarInv n := by
  unfold ustarInv R11A.ustarInv
  by_cases hn : 1 ≤ n
  · rw [ustar_eq, modInv_eq]
    exact R11A.unit_inverse_exists (R11A.ustar n) (R11A.ustar_mod_three n hn) n hn
  · have h0 : n = 0 := by omega
    subst h0
    decide

/-- THE INVERSE SPEC.  For `n ≥ 1`, `ustarInv n` is below `3 ^ n` and inverts `ustar n` modulo
`3 ^ n`. -/
theorem ustarInv_spec (n : Nat) (hn : 1 ≤ n) :
    ustarInv n < 3 ^ n ∧ ustar n * ustarInv n % 3 ^ n = 1 := by
  rw [ustar_eq, ustarInv_eq]
  exact R11A.ustarInv_spec n hn

/-- Digit `w` of the product `j · u*`, read LEVEL-LOCALLY (the monolith's `udigit`): only
`u* mod 3 ^ (w + 1)` enters. -/
def udigit (j w : Nat) : Nat := d w ((ustar (w + 1) * j) % 3 ^ (w + 1))

/-- Digit `w` of `j · u*` by modular arithmetic (the kernel-evaluable form of `udigit`). -/
def udigitMod (j w : Nat) : Nat := d w (ustarMod (w + 1) * j)

/-- The level-local read is the read of `R13A`. -/
theorem udigit_eq (j w : Nat) : udigit j w = R13A.udigit j w := by
  unfold udigit R13A.udigit
  rw [ustar_eq]
  exact digit_eq_of_mod (k := w + 1) (p := w) (Nat.le_refl _) (Nat.mod_mod _ _)

/-- Digit `w` of `j · u*` is the u*-multiple digit `R11A.uStarMulDigit j w = d w (j * e w)`. -/
theorem udigit_mul (j w : Nat) : udigit j w = R11A.uStarMulDigit j w :=
  udigit_eq j w |>.trans (R13A.udigit_eq j w)

/-- The modular read is the level-local digit. -/
theorem udigitMod_eq (j w : Nat) : udigitMod j w = udigit j w := by
  unfold udigitMod udigit
  rw [ustarMod_eq (w + 1) (by omega)]
  exact (digit_eq_of_mod (k := w + 1) (p := w) (Nat.le_refl _) (Nat.mod_mod _ _)).symm

/-- The anchor coupling (the monolith's `gammaW`): `γ_w (a) = digit_w (u* · a)`. -/
def gammaW (w a : Nat) : Nat := d w ((ustar (w + 1) * a) % 3 ^ (w + 1))

/-- The coupling is the level-local digit of the anchor: `gammaW w a = udigit a w`. -/
theorem gammaW_eq (w a : Nat) : gammaW w a = udigit a w := rfl

/-- THE LADDER IS COHERENT (the monolith's `ustar_coherent`): every rung from depth `s − 1` on
fixes the precision-`s` value of `u*`. -/
theorem ustar_coherent (s L : Nat) (hs : 1 ≤ s) (hL : s - 1 ≤ L) : ustarL L % 3 ^ s = ustar s := by
  rw [ustarL_eq, ustar_eq]
  exact R11A.ustar_coherent s L hs hL

/-- HEAD RECEIPTS (the monolith's `ustar_head_receipts`): `u* ≡ 1, 7, 16 [MOD 3, 9, 27]`,
`u*⁻¹ ≡ 1, 4, 22 [MOD 3, 9, 27]`, and the inverse is exact at every precision `n ≥ 1`. -/
theorem ustar_head_receipts :
    ustar 1 = 1 ∧ ustar 2 = 7 ∧ ustar 3 = 16 ∧
      ustarInv 1 = 1 ∧ ustarInv 2 = 4 ∧ ustarInv 3 = 22 ∧
      (∀ n : Nat, 1 ≤ n →
        ustar n % 3 = 1 ∧ ustar n * ustarInv n % 3 ^ n = 1 ∧ ustarInv n < 3 ^ n) := by
  simp only [ustar_eq, ustarInv_eq]
  exact R11A.ustar_head_receipts

/-- Reading a product with `e n` through the residue of `e n` modulo `3 ^ (n + 1)` (the modular
arithmetic of the lane): for `i ≤ n`, digit `i` of `a * e n` is digit `i` of `a * cutModB …`. -/
theorem digit_mul_e_cut (a i n : Nat) (hi : i + 1 ≤ n + 1) :
    d i (a * e n) = d i (a * R8C.cutModB (3 ^ n) n (n + 1)) := by
  refine digit_eq_of_mod (k := n + 1) (p := i) hi ?_
  rw [← R8C.e_mod_modPow n (n + 1) (by omega), R11A.mul_mod_right_cancel]

/-- The ladder rung of this file is the cascade unit `e L`. -/
theorem ustarL_e (L : Nat) : ustarL L = e L := by
  rw [ustarL_eq]
  exact (R11A.ustarL_eq L).trans (R8C.lteCoeff_eq L)

/-- Multiplication preserves a congruence. -/
theorem mod_mul_congr (M u x y : Nat) (h : x % M = y % M) : u * x % M = u * y % M := by
  rw [Nat.mul_mod u x M, Nat.mul_mod u y M, h]

/-- Coherence of the ladder inside a product: for `i ≤ n`, digit `i` of `a · e i` is digit `i`
of `a · e n`. -/
theorem digit_mul_e_stable (a i n : Nat) (hi : i ≤ n) : d i (a * e i) = d i (a * e n) := by
  refine digit_eq_of_mod (k := i + 1) (p := i) (Nat.le_refl _) ?_
  have h1 := ustar_coherent (i + 1) i (by omega) (by omega)
  have h2 := ustar_coherent (i + 1) n (by omega) (by omega)
  rw [ustarL_e] at h1 h2
  exact mod_mul_congr (3 ^ (i + 1)) a (e i) (e n) (h1.trans h2.symm)

/-! ### §2 The shifted Cantor set, the strata and the multiple IFS -/

/-- The Cantor predicate at level `n` (the monolith's `CantorSet n`): below `3 ^ n` with every
digit `0 .. n − 1` at most 1. -/
def CantorSet (n x : Nat) : Prop := x < 3 ^ n ∧ ∀ p : Nat, p < n → d p x ≤ 1

/-- The Cantor predicate is the one of `R11A`. -/
theorem cantorSet_eq (n x : Nat) : CantorSet n x ↔ R11A.CantorSet n x := Iff.rfl

/-- The multiplicative `u*`-shift at level `n` (the monolith's `Mset n`, as a predicate: the image
of the Cantor set under `c ↦ u*⁻¹ c` modulo `3 ^ n`). -/
def Mset (n j : Nat) : Prop := ∃ c : Nat, CantorSet n c ∧ j = (ustarInv n * c) % 3 ^ n

/-- Membership in the image is membership in the list `MsetList n` of the lane. -/
theorem mem_Mset_iff (n j : Nat) : Mset n j ↔ j ∈ R11A.MsetList n := by
  unfold Mset
  rw [R11A.mem_MsetList_iff_image]
  constructor
  · rintro ⟨c, hc, hj⟩
    exact ⟨c, (cantorSet_eq n c).mp hc, by rw [hj, ustarInv_eq]⟩
  · rintro ⟨c, hc, hj⟩
    exact ⟨c, (cantorSet_eq n c).mpr hc, by rw [hj, ustarInv_eq]⟩

/-- The strata ride (the monolith's `InStrata`): every level-`w` residue of `j` lies in `Mset w`. -/
def InStrata (j : Nat) : Prop := ∀ w : Nat, Mset w (j % 3 ^ w)

/-- The ride of this file is the ride `R11A.InStrata`. -/
theorem in_strata_eq (j : Nat) : InStrata j ↔ R11A.InStrata j := by
  unfold InStrata R11A.InStrata
  constructor
  · intro h w
    exact (mem_Mset_iff w (j % 3 ^ w)).mp (h w)
  · intro h w
    exact (mem_Mset_iff w (j % 3 ^ w)).mpr (h w)

/-- Every member of `Mset n` is a residue below `3 ^ n`. -/
theorem Mset_lt (n j : Nat) (h : Mset n j) : j < 3 ^ n := by
  obtain ⟨c, hc, hj⟩ := h
  rw [hj]
  exact Nat.mod_lt _ (three_pow_pos n)

/-- THE CENSUS (the monolith's `Mset_ncard`): `Mset n` has exactly `2 ^ n` members — the members
of `Mset n` are the `2 ^ n` entries of `MsetList n`, and they are pairwise distinct. -/
theorem Mset_ncard (n : Nat) :
    (R11A.MsetList n).length = 2 ^ n ∧ (R11A.MsetList n).Nodup ∧
      ∀ j : Nat, Mset n j ↔ j ∈ R11A.MsetList n :=
  ⟨R11A.MsetList_length n, R11A.MsetList_nodup n, mem_Mset_iff n⟩

/-- THE MULTIPLE IFS (the monolith's `multiple_ifs`): at every level the socket set splits into
the two map images `x ↦ 3 x` and `x ↦ u*⁻¹ + 3 x`, the first in the residue class 0 modulo 3 and
the second in the residue class 1. -/
theorem multiple_ifs (n : Nat) :
    (∀ y : Nat, Mset (n + 1) y ↔
      (∃ x : Nat, Mset n x ∧ y = 3 * x) ∨
        (∃ x : Nat, Mset n x ∧ y = (ustarInv (n + 1) + 3 * x) % 3 ^ (n + 1))) ∧
    (∀ x : Nat, Mset n x → 3 * x % 3 = 0) ∧
    (∀ x : Nat, Mset n x → (ustarInv (n + 1) + 3 * x) % 3 ^ (n + 1) % 3 = 1) := by
  have h := R13A.multiple_ifs n
  simp only [mem_Mset_iff, ustarInv_eq]
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- THE DESCENT LAW (the monolith's `strata_descent`): a strata rider divisible by 3 descends —
`j / 3` rides too. -/
theorem strata_descent (j : Nat) (h : InStrata j) (hj : j % 3 = 0) : InStrata (j / 3) :=
  (in_strata_eq (j / 3)).mpr (R13A.strata_descent j ((in_strata_eq j).mp h) hj)

/-- THE ASCENT LAW: if `3 ∣ j` and `j / 3` rides, so does `j`. -/
theorem strata_ascent (j : Nat) (h : InStrata (j / 3)) (hj : j % 3 = 0) : InStrata j :=
  (in_strata_eq j).mpr (R13A.strata_ascent j ((in_strata_eq (j / 3)).mp h) hj)

/-- THE DESCENT LAW AND ITS CONVERSE: for `3 ∣ j`, `j` rides exactly when `j / 3` does. -/
theorem strata_descent_iff (j : Nat) (hj : j % 3 = 0) : InStrata j ↔ InStrata (j / 3) := by
  rw [in_strata_eq, in_strata_eq]
  exact R13A.strata_descent_iff j hj

/-- Multiplying by three does not change the ride: `3 * x` rides exactly when `x` does. -/
theorem strata_mul_three (x : Nat) : InStrata (3 * x) ↔ InStrata x := by
  rw [in_strata_eq, in_strata_eq]
  exact R13A.in_strata_mul_three x

/-- THE RIDE DESCENDS THROUGH EVERY POWER OF THREE dividing the rider: if `3 ^ n ∣ j` and `j`
rides, then `j / 3 ^ n` rides. -/
theorem strata_pow_descent (j : Nat) (h : InStrata j) :
    ∀ n : Nat, 3 ^ n ∣ j → InStrata (j / 3 ^ n) := by
  have key : ∀ (n j : Nat), InStrata j → 3 ^ n ∣ j → InStrata (j / 3 ^ n) := by
    intro n
    induction n with
    | zero => intro j hj _; simpa using hj
    | succ n ih =>
        intro j hj hd
        obtain ⟨k, hk⟩ := hd
        have hp : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
        rw [hp] at hk
        have hk' : j = 3 * (3 ^ n * k) := by rw [hk]; nring
        have h3 : 3 ∣ j := ⟨3 ^ n * k, hk'⟩
        have hd3 : j % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
        have hj3 : j / 3 = 3 ^ n * k := by
          rw [hk']
          exact Nat.mul_div_right _ (by decide)
        have hride : InStrata (j / 3) := strata_descent j hj hd3
        have hnext := ih (j / 3) hride ⟨k, hj3⟩
        have heq : j / 3 / 3 ^ n = j / 3 ^ (n + 1) := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm 3 (3 ^ n), ← hp]
        rw [heq] at hnext
        exact hnext
  intro n hd
  exact key n j h hd

/-- THE STRATA RIDE IS THE CLEAN STREAM (the monolith's `in_strata_iff_clean`): `j` rides exactly
when no digit of `j · u*` is 2. -/
theorem in_strata_iff_clean (j : Nat) : InStrata j ↔ ∀ w : Nat, udigit j w ≠ 2 := by
  constructor
  · intro h w
    have hne := (R11A.in_strata_iff_clean j).mp ((in_strata_eq j).mp h) w
    rw [udigit_mul]
    exact hne
  · intro h
    apply (in_strata_eq j).mpr
    apply (R11A.in_strata_iff_clean j).mpr
    intro w
    rw [← udigit_mul j w]
    exact h w

/-- THE RIDER HAS CANTOR DIGITS: `j` rides exactly when every digit of `j · u*` is at most 1. -/
theorem in_strata_iff_cantor (j : Nat) : InStrata j ↔ ∀ w : Nat, udigit j w ≤ 1 := by
  rw [in_strata_iff_clean]
  constructor
  · intro h w
    have hlt := R11A.uStarMulDigit_lt j w
    rw [← udigit_mul j w] at hlt
    have hne := h w
    omega
  · intro h w hw
    have := h w
    omega

/-- A member of `Mset n` (`n ≥ 1`) is a residue below `3 ^ n` whose u*-multiple has no digit 2
below `n`. -/
theorem mset_clean_digits (n a : Nat) (hn : 1 ≤ n) (ha : Mset n a) :
    a < 3 ^ n ∧ ∀ v : Nat, v < n → udigit a v ≠ 2 := by
  have hmem : a ∈ R11A.MsetList n := (mem_Mset_iff n a).mp ha
  have hlt : a < 3 ^ n := Mset_lt n a ha
  have hd := (R11A.mem_MsetList_iff n hn a).mp (by rw [Nat.mod_eq_of_lt hlt]; exact hmem)
  refine ⟨hlt, fun v hv hval => ?_⟩
  have h2 := hd v hv
  rw [← udigit_mul a v, hval] at h2
  omega

/-- Every positive integer dies below some level (the socket) → for every bound `B` there is a
level below which every positive integer `≤ B` dies. -/
theorem kill_level (H : ∀ j : Nat, 1 ≤ j → ∃ w : Nat, udigit j w = 2) :
    ∀ B : Nat, ∃ w : Nat, ∀ a : Nat, 1 ≤ a → a ≤ B → ∃ v : Nat, v < w ∧ udigit a v = 2 := by
  intro B
  induction B with
  | zero => exact ⟨0, fun a ha hB => absurd ha (by omega)⟩
  | succ B ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨w1, h1⟩ := H (B + 1) (by omega)
      refine ⟨max w (w1 + 1), fun a ha hB => ?_⟩
      by_cases hle : a ≤ B
      · obtain ⟨v, hv, hval⟩ := hw a ha hle
        exact ⟨v, by omega, hval⟩
      · have haB : a = B + 1 := by omega
        subst haB
        exact ⟨w1, by omega, h1⟩

/-- Every natural number is below `3 ^ (n + 1)`. -/
theorem lt_three_pow_succ : ∀ n : Nat, n < 3 ^ (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ]
      omega

/-- THE MONOLITH'S GAP FORM IS TRIVIAL: the level `w = 0` witnesses the monolith's right-hand side
for every `B`, because `M_0 = {0}`. -/
theorem gap_form_trivial : ∀ B : Nat, ∃ w : Nat, ∀ a : Nat, Mset w a → a = 0 ∨ B < a := by
  intro B
  refine ⟨0, fun a ha => Or.inl ?_⟩
  have hmem : a ∈ R11A.MsetList 0 := (mem_Mset_iff 0 a).mp ha
  rw [R11A.MsetList_zero, List.mem_singleton] at hmem
  exact hmem

/-- THE GAP LAW EQUIVALENCE, CORRECTED (the monolith's `socket_iff_gap` with the level `1 ≤ w`
that its right-hand side needs): the socket — every positive `j` owns a digit 2 — holds exactly
when for every bound `B` some level `w ≥ 1` has no member other than `0` below or equal to `B`. -/
theorem socket_iff_gap :
    (∀ j : Nat, 1 ≤ j → ∃ w : Nat, udigit j w = 2) ↔
      ∀ B : Nat, ∃ w : Nat, 1 ≤ w ∧ ∀ a : Nat, Mset w a → a = 0 ∨ B < a := by
  constructor
  · intro H B
    obtain ⟨w, hw⟩ := kill_level H B
    refine ⟨max w 1, by omega, fun a ha => ?_⟩
    by_cases h0 : a = 0
    · exact Or.inl h0
    · right
      apply Classical.byContradiction
      intro hB
      have hle : a ≤ B := by omega
      obtain ⟨v, hv, hval⟩ := hw a (by omega) hle
      have hd := mset_clean_digits (max w 1) a (by omega) ha
      exact hd.2 v (by omega) hval
  · intro H j hj
    apply Classical.byContradiction
    intro hc
    have hride : R11A.InStrata j :=
      (in_strata_eq j).mp ((in_strata_iff_clean j).mpr fun w hw' => hc ⟨w, hw'⟩)
    obtain ⟨W, hW1, hW⟩ := H j
    have key : ∀ n : Nat, 3 ^ (n * W) ∣ j ∧ R11A.InStrata (j / 3 ^ (n * W)) := by
      intro n
      induction n with
      | zero => exact ⟨⟨j, by simp⟩, by simpa using hride⟩
      | succ n ih =>
          obtain ⟨hdvd, hride'⟩ := ih
          have hmem : Mset W ((j / 3 ^ (n * W)) % 3 ^ W) := (mem_Mset_iff W _).mpr (hride' W)
          have hW' := hW _ hmem
          have hle : j / 3 ^ (n * W) ≤ j := Nat.div_le_self j (3 ^ (n * W))
          have hz : (j / 3 ^ (n * W)) % 3 ^ W = 0 := by
            rcases hW' with h | h
            · exact h
            · exfalso
              have hmod := Nat.mod_le (j / 3 ^ (n * W)) (3 ^ W)
              exact Nat.lt_irrefl j (Nat.lt_of_lt_of_le h (Nat.le_trans hmod hle))
          have hdvdW : 3 ^ W ∣ j / 3 ^ (n * W) := Nat.dvd_of_mod_eq_zero hz
          have hpow : 3 ^ ((n + 1) * W) = 3 ^ (n * W) * 3 ^ W := by
            rw [show (n + 1) * W = n * W + W from by rw [Nat.add_mul, Nat.one_mul], Nat.pow_add]
          have hj : j = 3 ^ (n * W) * (j / 3 ^ (n * W)) := (Nat.mul_div_cancel' hdvd).symm
          refine ⟨?_, ?_⟩
          · rw [hpow, hj]
            exact Nat.mul_dvd_mul (Nat.dvd_refl _) hdvdW
          · have hdiv : j / 3 ^ (n * W) / 3 ^ W = j / 3 ^ ((n + 1) * W) := by
              rw [Nat.div_div_eq_div_mul, ← hpow]
            rw [← hdiv]
            exact (in_strata_eq _).mp (strata_pow_descent _ ((in_strata_eq _).mpr hride') _ hdvdW)
    obtain ⟨hdvd, -⟩ := key (j + 1)
    have hge : 3 ^ (j + 1) ≤ 3 ^ ((j + 1) * W) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right (j + 1) hW1)
    have hlt := lt_three_pow_succ j
    have hle := Nat.le_of_dvd (by omega : 0 < j) hdvd
    omega

/-- The monolith's own equivalence (without the level condition) is exactly the open socket, since
its right-hand side is trivially true. -/
theorem socket_iff_gap_monolith :
    ((∀ j : Nat, 1 ≤ j → ∃ w : Nat, udigit j w = 2) ↔
        (∀ B : Nat, ∃ w : Nat, ∀ a : Nat, Mset w a → a = 0 ∨ B < a)) ↔
      ∀ j : Nat, 1 ≤ j → ∃ w : Nat, udigit j w = 2 := by
  constructor
  · intro h
    have hG : (∀ B : Nat, ∃ w : Nat, ∀ a : Nat, Mset w a → a = 0 ∨ B < a) ↔ True :=
      ⟨fun _ => trivial, fun _ => gap_form_trivial⟩
    exact (h.trans hG).mpr trivial
  · intro h
    exact ⟨fun _ => gap_form_trivial, fun _ => h⟩

/-! ### §3 The decimation recursion — the level-local law -/

/-- `find?` over a list with one element appended. -/
theorem find?_append_singleton (p : Nat → Bool) : ∀ (l : List Nat) (a : Nat),
    (l ++ [a]).find? p = match l.find? p with
      | some x => some x
      | none => if p a then some a else none := by
  intro l
  induction l with
  | nil =>
      intro a
      rw [List.nil_append, List.find?_cons, List.find?_nil]
      split <;> simp_all
  | cons b l ih =>
      intro a
      by_cases hb : p b = true
      · rw [List.cons_append, List.find?_cons_of_pos hb, List.find?_cons_of_pos hb]
      · rw [List.cons_append, List.find?_cons_of_neg hb, List.find?_cons_of_neg hb, ih]

/-- THE SPEC OF THE SEARCH OVER A RANGE: if `p x` holds at some `x < n`, then the search over
`List.range n` returns some `y ≤ x` with `p y`, and no smaller index satisfies `p`. -/
theorem find_range_some (p : Nat → Bool) : ∀ (n x : Nat), x < n → p x = true →
    ∃ y : Nat, (List.range n).find? p = some y ∧ p y = true ∧ y ≤ x ∧
      ∀ z : Nat, z < y → p z = false := by
  intro n
  induction n with
  | zero => intro x hx _; omega
  | succ n ih =>
      intro x hx hpx
      have hr : List.range (n + 1) = List.range n ++ [n] := List.range_succ (n := n)
      by_cases hxn : x < n
      · rw [hr, find?_append_singleton]
        obtain ⟨y, hy, hpy, hle, hmin⟩ := ih x hxn hpx
        rw [hy]
        exact ⟨y, rfl, hpy, hle, hmin⟩
      · have hxne : x = n := by omega
        subst hxne
        rw [hr, find?_append_singleton]
        cases hf : (List.range x).find? p with
        | some y =>
            have hy : y ∈ List.range x := List.mem_of_find?_eq_some hf
            have hyx : y ≤ x := by
              have hylt := List.mem_range.mp hy
              omega
            obtain ⟨y', hy', hpy', hle', hmin'⟩ := ih y (List.mem_range.mp hy) (List.find?_some hf)
            rw [hf] at hy'
            have hyy : y' = y := (Option.some.inj hy').symm
            exact ⟨y, rfl, List.find?_some hf, hyx, by rw [← hyy]; exact hmin'⟩
        | none =>
            rw [hpx]
            refine ⟨x, rfl, hpx, Nat.le_refl x, fun z hz => ?_⟩
            have hb := List.find?_eq_none.mp hf z (List.mem_range.mpr hz)
            cases hbz : p z with
            | false => rfl
            | true => exact absurd hbz hb

/-- The death level (the monolith's `deathLevel`): the first level `w < 200` with
`digit_w (j · u*) = 2`, and `200` if there is none. -/
def deathLevel (j : Nat) : Nat := ((List.range 200).find? (fun w => udigit j w == 2)).getD 200

/-- The death level by modular arithmetic (the kernel-evaluable form). -/
def deathLevelMod (j : Nat) : Nat :=
  ((List.range 200).find? (fun w => udigitMod j w == 2)).getD 200

/-- THE DEATH LEVEL IS A DEATH LEVEL: if `j` dies at some level `w < 200`, then `deathLevel j` is
at most `w`, is below 200, is a level at which `j` dies, and no smaller level kills `j`. -/
theorem deathLevel_spec (j : Nat) (w : Nat) (hw : w < 200) (h : udigit j w = 2) :
    deathLevel j ≤ w ∧ deathLevel j < 200 ∧ udigit j (deathLevel j) = 2 ∧
      ∀ v : Nat, v < deathLevel j → udigit j v ≠ 2 := by
  obtain ⟨y, hy, hpy, hle, hmin⟩ :=
    find_range_some (fun w => udigit j w == 2) 200 w hw (by simp [h])
  unfold deathLevel
  rw [hy, Option.getD_some]
  refine ⟨hle, by omega, ?_, ?_⟩
  · simpa using hpy
  · intro v hv hval
    have hb := hmin v hv
    simp [hval] at hb

/-- If `j` never dies below level 200, its death level is the horizon 200. -/
theorem deathLevel_none (j : Nat) (h : ∀ w : Nat, w < 200 → udigit j w ≠ 2) : deathLevel j = 200 := by
  unfold deathLevel
  have hnone : (List.range 200).find? (fun w => udigit j w == 2) = none :=
    List.find?_eq_none.mpr (fun w hw => by
      have hlt := List.mem_range.mp hw
      have hne := h w hlt
      simp [hne])
  rw [hnone, Option.getD_none]

/-- THE DEATH LEVEL IS THE FIRST KILLING LEVEL: if `j` dies at `w < 200` and nowhere below, then
`deathLevel j = w`. -/
theorem deathLevel_eq_of_first (j w : Nat) (hw : w < 200) (h : udigit j w = 2)
    (hmin : ∀ v : Nat, v < w → udigit j v ≠ 2) : deathLevel j = w := by
  obtain ⟨hle, -, hy, hminy⟩ := deathLevel_spec j w hw h
  rcases Nat.lt_or_ge (deathLevel j) w with hlt | hge
  · exact (hmin (deathLevel j) hlt hy).elim
  · exact Nat.le_antisymm hle hge

/-- The value at the death level, for a rider that dies inside the horizon. -/
theorem deathLevel_value (j : Nat) (h : deathLevel j < 200) : udigit j (deathLevel j) = 2 := by
  apply Classical.byContradiction
  intro hne
  have hdie : ∃ w : Nat, w < 200 ∧ udigit j w = 2 := by
    apply Classical.byContradiction
    intro hno
    have hnone := deathLevel_none j (fun w hw hval => hno ⟨w, hw, hval⟩)
    rw [hnone] at h
    omega
  obtain ⟨w, hw, hval⟩ := hdie
  exact hne (deathLevel_spec j w hw hval).2.2.1

/-- `j` dies below the horizon exactly when its death level is below the horizon. -/
theorem deathLevel_lt_iff (j : Nat) : deathLevel j < 200 ↔ ∃ w : Nat, w < 200 ∧ udigit j w = 2 := by
  constructor
  · intro h
    exact ⟨deathLevel j, h, deathLevel_value j h⟩
  · intro ⟨w, hw, h⟩
    exact (deathLevel_spec j w hw h).2.1

/-- The two death levels (the monolith's and the modular one) coincide. -/
theorem deathLevelMod_eq (j : Nat) : deathLevelMod j = deathLevel j := by
  unfold deathLevelMod deathLevel
  have h : (fun w => udigitMod j w == 2) = (fun w => udigit j w == 2) := by
    funext w
    rw [udigitMod_eq]
  rw [h]

/-- THE DECIMATION RECURSION (the monolith's `decimation_recursion`, with its coupling
`γ_w (a) = udigit a w`): with the anchor `a_w = j % 3 ^ w` and the decimated quotient
`q_w = j / 3 ^ w`, digit `w` of `j · u*` is `(q_w + γ_w (a_w)) % 3`. -/
theorem decimation_recursion (j w : Nat) :
    udigit j w = (j / 3 ^ w + gammaW w (j % 3 ^ w)) % 3 := by
  simp only [gammaW_eq, udigit_eq]
  exact R13A.decimation_recursion j w

/-- THE DEATH LAW (the monolith's `death_law`): `j` survives level `w` exactly when the coupling
sum misses 2; digit `w` of `j` is the quotient `q_w` modulo 3, so the monolith's form with
`digit_w (j)` is the recursion. -/
theorem death_law (j w : Nat) :
    udigit j w ≠ 2 ↔ (d w j + gammaW w (j % 3 ^ w)) % 3 ≠ 2 := by
  have key : (j / 3 ^ w + gammaW w (j % 3 ^ w)) % 3 = (d w j + gammaW w (j % 3 ^ w)) % 3 := by
    rw [show d w j = j / 3 ^ w % 3 from rfl]
    simp only [Nat.add_mod, Nat.mod_mod]
  constructor
  · intro hne hval
    exact hne (by rw [decimation_recursion j w, key]; exact hval)
  · intro hne hval
    apply hne
    rw [← key, ← decimation_recursion j w]
    exact hval

/-- THE ANCHOR-DESCENT UPDATE (the monolith's `anchor_descent_step`):
`a_{w + 1} = a_w + 3 ^ w · digit_w (j)` and `(q_w − digit_w (j)) / 3 = q_{w + 1}`. -/
theorem anchor_descent_step (j w : Nat) :
    j % 3 ^ (w + 1) = (j % 3 ^ w) + 3 ^ w * d w j ∧ (j / 3 ^ w - d w j) / 3 = j / 3 ^ (w + 1) := by
  have hp : 3 ^ (w + 1) = 3 ^ w * 3 := Nat.pow_succ 3 w
  have hd : d w j = j / 3 ^ w % 3 := rfl
  have hsplit : 3 ^ w * (j / 3 ^ w) + j % 3 ^ w = j := Nat.div_add_mod j (3 ^ w)
  have key : j % (3 ^ w * 3) = (3 ^ w * (j / 3 ^ w % 3) + j % 3 ^ w) % (3 ^ w * 3) := by
    calc j % (3 ^ w * 3) = (3 ^ w * (j / 3 ^ w) + j % 3 ^ w) % (3 ^ w * 3) :=
          congrArg (fun x => x % (3 ^ w * 3)) hsplit.symm
      _ = (3 ^ w * (j / 3 ^ w % 3) + j % 3 ^ w) % (3 ^ w * 3) := by
          refine R13A.add_congr_right _ _ _ _ ?_
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  have hlt : 3 ^ w * (j / 3 ^ w % 3) + j % 3 ^ w < 3 ^ w * 3 := by
    have h1 := digit_lt w j
    have h2 : j % 3 ^ w < 3 ^ w := Nat.mod_lt j (three_pow_pos w)
    have h3 : 3 ^ w * (j / 3 ^ w % 3) ≤ 3 ^ w * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  constructor
  · rw [hp, key, hd, Nat.mod_eq_of_lt hlt, Nat.add_comm]
  · have hsub : j / 3 ^ w - d w j = 3 * (j / 3 ^ w / 3) := by
      rw [hd]
      have hq := Nat.div_add_mod (j / 3 ^ w) 3
      omega
    rw [hsub, Nat.mul_div_right _ (by decide), Nat.div_div_eq_div_mul, ← hp]

/-- Digit 0 of the u*-multiple is the residue of `j` (`u* ≡ 1 [MOD 3]`). -/
theorem udigit_zero_level (j : Nat) : udigit j 0 = j % 3 := by
  rw [udigit_mul, R11A.uStarMulDigit_head]

/-- Multiplying by three shifts the digits of the u*-multiple one level up. -/
theorem udigit_mul_three (x i : Nat) : udigit (3 * x) (i + 1) = udigit x i := by
  rw [udigit_mul, udigit_mul, R13A.uStarMulDigit_mul_three]

/-- Digit 0 of `3 x · u*` is 0. -/
theorem udigit_mul_three_zero (x : Nat) : udigit (3 * x) 0 = 0 := by
  rw [udigit_mul, R13A.uStarMulDigit_mul_three_zero]

/-- Multiplying by `3 ^ v` shifts the digits of the u*-multiple `v` levels up. -/
theorem udigit_mul_pow (v x i : Nat) : udigit (3 ^ v * x) (v + i) = udigit x i := by
  rw [udigit_mul, udigit_mul, R13A.uStarMulDigit_mul_pow]

/-- The digits of `3 ^ v x · u*` below level `v` vanish. -/
theorem udigit_lt_pow (v x i : Nat) (h : i < v) : udigit (3 ^ v * x) i = 0 := by
  rw [udigit_mul, R13A.uStarMulDigit_lt_pow v x i h]

/-- DECIMATION AT A PURE POWER: digit `w` of `3 ^ w t · u*` is `t` modulo 3. -/
theorem udigit_pow_mul (t w : Nat) : udigit (3 ^ w * t) w = t % 3 := by
  rw [decimation_recursion]
  have hdiv : 3 ^ w * t / 3 ^ w = t := Nat.mul_div_right _ (three_pow_pos w)
  rw [hdiv, Nat.mul_mod_right, gammaW_eq, udigit_mul, R11A.uStarMulDigit_zero]
  simp

/-- PURE ÷3 CHAINS (the monolith's `div3_chain`): `D (3 j) = D j + 1` when `D j` is inside the
horizon — the digits of `3 j · u*` are those of `j · u*` shifted one level up. -/
theorem div3_chain (j : Nat) (h : deathLevel j < 199) : deathLevel (3 * j) = deathLevel j + 1 := by
  have hval := deathLevel_value j (by omega)
  have hmin := (deathLevel_spec j (deathLevel j) (by omega) hval).2.2.2
  have hfirst : udigit (3 * j) (deathLevel j + 1) = 2 := by
    rw [udigit_mul_three]
    exact hval
  apply deathLevel_eq_of_first (3 * j) (deathLevel j + 1) (by omega) hfirst
  intro v hv
  rcases Nat.eq_zero_or_pos v with hv0 | hvpos
  · subst hv0
    rw [udigit_mul_three_zero j]
    decide
  · obtain ⟨i, rfl⟩ : ∃ i, v = i + 1 := ⟨v - 1, by omega⟩
    rw [udigit_mul_three]
    exact hmin i (by omega)

/-- THE UNBOUNDED-MEMORY VERDICT (the monolith's `gamma_memory_verdict`): for every `s ≥ 1` the
coupling `γ_w` does not factor through `M_w → M_{w − s}` — the witness is the pair `0, 243` at
level `w = 6` (they agree modulo `3 ^ (6 − s)` and `γ_6 0 = 0 ≠ 2 = γ_6 243`). -/
theorem gamma_memory_verdict :
    ∀ s : Nat, 1 ≤ s → ∃ w a a' : Nat, 6 ≤ w ∧ w ≤ 18 ∧ Mset w a ∧ Mset w a' ∧
      a % 3 ^ (w - s) = a' % 3 ^ (w - s) ∧ gammaW w a ≠ gammaW w a' := by
  intro s _
  refine ⟨6, 0, 243, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · apply (mem_Mset_iff 6 0).mpr
    rw [R11A.mem_MsetList_iff 6 (by omega) 0]
    intro i _
    rw [R11A.uStarMulDigit_zero]
    exact Nat.zero_le 1
  · have hc : ∀ i : Nat, i < 6 → d i (243 * R8C.cutModB (3 ^ 6) 6 7) ≤ 1 := by decide
    apply (mem_Mset_iff 6 243).mpr
    rw [R11A.mem_MsetList_iff 6 (by omega) 243]
    intro i hi
    unfold R11A.uStarMulDigit
    rw [digit_mul_e_stable 243 i 6 (by omega), digit_mul_e_cut 243 i 6 (by omega)]
    exact hc i hi
  · by_cases hs : 6 ≤ s
    · have h6 : 6 - s = 0 := by omega
      rw [h6]
    · have hle : 6 - s ≤ 5 := by omega
      have hdvd : 3 ^ (6 - s) ∣ 243 := by
        have h : 3 ^ (6 - s) ∣ 3 ^ 5 := Nat.pow_dvd_pow 3 hle
        have h5 : (3 : Nat) ^ 5 = 243 := by decide
        rw [h5] at h
        exact h
      rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd hdvd]
  · have h0 : gammaW 6 0 = 0 := by rw [gammaW_eq, udigit_mul, R11A.uStarMulDigit_zero]
    have h243 : gammaW 6 243 = 2 := by
      rw [gammaW_eq, udigit_mul]
      unfold R11A.uStarMulDigit
      rw [digit_mul_e_cut 243 6 6 (by omega)]
      decide
    rw [h0, h243]
    decide

/-- KERNEL RECEIPT of the decimation law: every `1 ≤ j < 501` dies at a level `≤ 17` (inside the
horizon 200), read through the modular arithmetic of the lane. -/
theorem decimation_receipt_kernel : ∀ j : Nat, j < 501 → 1 ≤ j →
    deathLevelMod j ≤ 17 ∧ udigitMod j (deathLevelMod j) = 2 := by decide

/-- THE DECIMATION RECEIPT (the monolith's `decimation_receipt`, on the kernel range of the lane):
for `1 ≤ j < 501` the level-local law fires exactly at the death level — both the digit read and
the coupling-sum form land on 2. -/
theorem decimation_receipt (j : Nat) (h1 : 1 ≤ j) (hj : j < 501) :
    udigit j (deathLevel j) = 2 ∧
      (d (deathLevel j) j + gammaW (deathLevel j) (j % 3 ^ deathLevel j)) % 3 = 2 := by
  have hk := decimation_receipt_kernel j hj h1
  rw [deathLevelMod_eq, udigitMod_eq] at hk
  refine ⟨hk.2, ?_⟩
  apply Classical.byContradiction
  intro hne
  have hkill := (death_law j (deathLevel j)).mpr hne
  omega

/-- CHAMPION RECEIPTS (the monolith's `champion_receipts`): the champions `7, 679, 3495775,
94385925, 4545937830, 68728276381` are clean below their death levels `14, 19, 45, 48, 58, 61` and
die there, read through the modular arithmetic of the lane. -/
theorem champion_receipts :
    (∀ v : Nat, v < 14 → udigit 7 v ≠ 2) ∧ udigit 7 14 = 2 ∧
      (∀ v : Nat, v < 19 → udigit 679 v ≠ 2) ∧ udigit 679 19 = 2 ∧
      (∀ v : Nat, v < 45 → udigit 3495775 v ≠ 2) ∧ udigit 3495775 45 = 2 ∧
      (∀ v : Nat, v < 48 → udigit 94385925 v ≠ 2) ∧ udigit 94385925 48 = 2 ∧
      (∀ v : Nat, v < 58 → udigit 4545937830 v ≠ 2) ∧ udigit 4545937830 58 = 2 ∧
      (∀ v : Nat, v < 61 → udigit 68728276381 v ≠ 2) ∧ udigit 68728276381 61 = 2 := by
  have h7 : (∀ v : Nat, v < 14 → udigitMod 7 v ≠ 2) ∧ udigitMod 7 14 = 2 := by decide
  have h679 : (∀ v : Nat, v < 19 → udigitMod 679 v ≠ 2) ∧ udigitMod 679 19 = 2 := by decide
  have h1 : (∀ v : Nat, v < 45 → udigitMod 3495775 v ≠ 2) ∧ udigitMod 3495775 45 = 2 := by decide
  have h2 : (∀ v : Nat, v < 48 → udigitMod 94385925 v ≠ 2) ∧ udigitMod 94385925 48 = 2 := by decide
  have h3 : (∀ v : Nat, v < 58 → udigitMod 4545937830 v ≠ 2) ∧ udigitMod 4545937830 58 = 2 := by decide
  have h4 : (∀ v : Nat, v < 61 → udigitMod 68728276381 v ≠ 2) ∧ udigitMod 68728276381 61 = 2 := by decide
  refine ⟨fun v hv => by rw [← udigitMod_eq]; exact h7.1 v hv, by rw [← udigitMod_eq]; exact h7.2,
    fun v hv => by rw [← udigitMod_eq]; exact h679.1 v hv, by rw [← udigitMod_eq]; exact h679.2,
    fun v hv => by rw [← udigitMod_eq]; exact h1.1 v hv, by rw [← udigitMod_eq]; exact h1.2,
    fun v hv => by rw [← udigitMod_eq]; exact h2.1 v hv, by rw [← udigitMod_eq]; exact h2.2,
    fun v hv => by rw [← udigitMod_eq]; exact h3.1 v hv, by rw [← udigitMod_eq]; exact h3.2,
    fun v hv => by rw [← udigitMod_eq]; exact h4.1 v hv, by rw [← udigitMod_eq]; exact h4.2⟩

/-- EXTINCTION RECEIPT (the monolith's `extinction_receipt_1e11` on the kernel range of the lane):
every `1 ≤ j < 501` owns a digit 2 at a level `≤ 17`. -/
theorem extinction_receipt_501 : ∀ j : Nat, j < 501 → 1 ≤ j → ∃ w : Nat, w ≤ 17 ∧ udigit j w = 2 := by
  intro j hj h1
  obtain ⟨hle, hval⟩ := decimation_receipt_kernel j hj h1
  refine ⟨deathLevelMod j, hle, ?_⟩
  rw [← udigitMod_eq]
  exact hval

/-! ### §4 The irrationality — the Q-exit -/

/-- `u* ∈ ℚ` (the monolith's `UstarRational`, without ℤ): a rational `p / q` with `q > 0`, `3 ∤ q`,
matching the coherent ladder at every precision — the integer `p` carries its sign in the
disjunction (`q · u* ≡ p` or `q · u* ≡ −p` modulo `3 ^ s`, for every `s ≥ 1`). -/
def UstarRational : Prop :=
  ∃ p q : Nat, 0 < q ∧ ¬ 3 ∣ q ∧
    ((∀ s : Nat, 1 ≤ s → q * ustar s % 3 ^ s = p % 3 ^ s) ∨
     (∀ s : Nat, 1 ≤ s → (q * ustar s + p) % 3 ^ s = 0))

/-- THE NAMED MAHLER CLAUSE: `u* ∉ ℚ` (the conclusion of the monolith's `ustar_irrational`; its
hypothesis `MahlerSharp` is an input the lane does not have). -/
def UstarIrrational : Prop := ¬ UstarRational

/-- **(1) THE IRRATIONALITY** (the monolith's `ustar_irrational`): `u* ∉ ℚ`.  The monolith derives
it from `MahlerSharp`; here the Mahler input is the named clause `UstarIrrational`. -/
theorem ustar_irrational (H : UstarIrrational) : ¬ UstarRational := H

/-- KERNEL RECEIPT of the rational reconstruction: no rational `p / q` with `|p| ≤ 20` and
`q ≤ 20` (in lowest terms with `3 ∤ q`) matches `u*` through the first seven digits — the
monolith's receipt "no rational of height ≤ 3 ^ 20" on the range the kernel can evaluate. -/
theorem ustar_not_rational_small : ∀ q : Nat, q < 21 → ∀ p : Nat, p < 21 →
    ¬ (0 < q ∧ q % 3 ≠ 0 ∧
      ((∀ s : Nat, s < 8 → 1 ≤ s → q * ustarMod s % 3 ^ s = p % 3 ^ s) ∨
       (∀ s : Nat, s < 8 → 1 ≤ s → (q * ustarMod s + p) % 3 ^ s = 0))) := by decide

/-- The anchor defect at precision `s` (the monolith's `kappaS`, without ℤ):
`κ (w, a, s) = (u*⁻¹ · c_a − a) / 3 ^ w` where `c_a = u* · a mod 3 ^ w`; for an anchor
`a ∈ Mset w` (so `a < 3 ^ w`) the numerator is `a` plus a multiple of `3 ^ w`, and the natural
division is the division of the monolith. -/
def kappaS (w a s : Nat) : Nat :=
  (ustarInv (w + s) * ((ustar (w + 1) * a) % 3 ^ w)) % 3 ^ (w + s) / 3 ^ w

/-- `κ (w, a)` is rational: some `p / q` (`q > 0`, `3 ∤ q`) matches the defect at every precision,
with the sign of `p` in the disjunction. -/
def KappaRational (w a : Nat) : Prop :=
  ∃ p q : Nat, 0 < q ∧ ¬ 3 ∣ q ∧
    ((∀ s : Nat, 1 ≤ s → q * kappaS w a s % 3 ^ s = p % 3 ^ s) ∨
     (∀ s : Nat, 1 ≤ s → (q * kappaS w a s + p) % 3 ^ s = 0))

/-- Every residue `ustar s` is below `3 ^ s`. -/
theorem ustar_lt (s : Nat) : ustar s < 3 ^ s := by
  unfold ustar
  exact Nat.mod_lt _ (three_pow_pos s)

/-- THE COHERENCE OF `u*`: the residue of level `s + 1` reduces to the residue of level `s`
(`R11A.uStarMod_coherent`). -/
theorem ustar_coh (s : Nat) (hs : 1 ≤ s) : ustar (s + 1) % 3 ^ s = ustar s := by
  rw [ustar_eq, ustar_eq, R11A.ustar_eq_uStarMod (s + 1) (by omega), R11A.ustar_eq_uStarMod s hs]
  exact R11A.uStarMod_coherent s

/-- The residues of `u*` at two levels agree below the lower modulus. -/
theorem ustar_mod_congr : ∀ (m n : Nat), n ≤ m → 1 ≤ n → ustar m % 3 ^ n = ustar n := by
  intro m
  induction m with
  | zero => intro n hn h1; omega
  | succ m ih =>
      intro n hn h1
      by_cases hnm : n ≤ m
      · have hdvd : 3 ^ n ∣ 3 ^ m := Nat.pow_dvd_pow 3 hnm
        rw [← Nat.mod_mod_of_dvd (ustar (m + 1)) hdvd, ustar_coh m (by omega)]
        exact ih n hnm h1
      · have hnm' : n = m + 1 := by omega
        subst hnm'
        exact Nat.mod_eq_of_lt (ustar_lt (m + 1))

/-- The inverses of two consecutive levels agree below the lower modulus (`R13A.ustarInv_succ_congr`). -/
theorem ustarInv_succ_congr (m : Nat) : ustarInv (m + 1) % 3 ^ m = ustarInv m % 3 ^ m := by
  by_cases hm : 1 ≤ m
  · rw [ustarInv_eq, ustarInv_eq]
    exact (R13A.ustarInv_succ_congr m).symm
  · have h0 : m = 0 := by omega
    subst h0
    simp [Nat.pow_zero, Nat.mod_one]

/-- The inverses of `u*` at two levels agree below the lower modulus. -/
theorem ustarInv_congr : ∀ (m n : Nat), n ≤ m → 1 ≤ n → ustarInv m % 3 ^ n = ustarInv n % 3 ^ n := by
  intro m
  induction m with
  | zero => intro n hn h1; omega
  | succ m ih =>
      intro n hn h1
      by_cases hnm : n ≤ m
      · have hdvd : 3 ^ n ∣ 3 ^ m := Nat.pow_dvd_pow 3 hnm
        rw [← Nat.mod_mod_of_dvd (ustarInv (m + 1)) hdvd, ustarInv_succ_congr m,
          Nat.mod_eq_of_lt (ustarInv_spec m (by omega)).1]
        exact ih n hnm h1
      · have hnm' : n = m + 1 := by omega
        subst hnm'
        rfl

/-- Cancelling a unit: if `inv · u ≡ 1` and `u · x ≡ u · y` modulo `M`, then `x ≡ y`. -/
theorem unit_cancel (M u inv x y : Nat) (hinv : inv * u % M = 1) (h : u * x % M = u * y % M) :
    x % M = y % M := by
  have hx : x % M = inv * (u * x) % M := by
    rw [show inv * (u * x) = inv * u * x from by nring, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
  have hy : y % M = inv * (u * y) % M := by
    rw [show inv * (u * y) = inv * u * y from by nring, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
  rw [hx, hy, Nat.mul_mod inv (u * x) M, Nat.mul_mod inv (u * y) M, h]

/-- Additive cancellation modulo a positive modulus: a common summand may be cancelled. -/
theorem add_cancel_mod (M x y z : Nat) (hM : 0 < M) (h : (x + z) % M = (y + z) % M) :
    x % M = y % M := by
  have key : ∀ t k : Nat, t < M → (t + k) % M = t → k % M = 0 := by
    intro t k ht hk
    obtain ⟨Q, r, hr, hk'⟩ : ∃ Q r : Nat, r < M ∧ k = M * Q + r :=
      ⟨k / M, k % M, Nat.mod_lt k hM, (Nat.div_add_mod k M).symm⟩
    have hk'' : t + k = M * Q + (t + r) := by rw [hk']; nring
    have h1 : (t + k) % M = (t + r) % M := by
      rw [hk'', Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    rw [hk] at h1
    rcases Nat.lt_or_ge (t + r) M with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1
      have hr0 : r = 0 := by omega
      rw [hk', hr0, Nat.add_zero, Nat.mul_mod_right]
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h2
      rw [hu, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : u < M)] at h1
      omega
  rcases Nat.le_total x y with hle | hle
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have h' : ((x + z) % M + k) % M = (x + z) % M := by
      rw [Nat.mod_add_mod, Nat.add_right_comm, ← hk]
      exact h.symm
    have hk0 : k % M = 0 := key ((x + z) % M) k (Nat.mod_lt _ hM) h'
    rw [hk, Nat.add_mod, hk0, Nat.add_zero, Nat.mod_mod]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have h' : ((y + z) % M + k) % M = (y + z) % M := by
      rw [Nat.mod_add_mod, Nat.add_right_comm, ← hk]
      exact h
    have hk0 : k % M = 0 := key ((y + z) % M) k (Nat.mod_lt _ hM) h'
    rw [hk, Nat.add_mod, hk0, Nat.add_zero, Nat.mod_mod]

/-- A summand that changes nothing modulo `M` vanishes modulo `M`. -/
theorem add_cancel_mod_self (M x z : Nat) (hM : 0 < M) (h : (x + z) % M = z % M) : x % M = 0 := by
  have h' : (x + z) % M = (0 + z) % M := by rw [Nat.zero_add]; exact h
  have := add_cancel_mod M x 0 z hM h'
  rw [Nat.zero_mod] at this
  exact this

/-- THE CANCELLATION OF A POWER OF THREE: a rational candidate `(P, Q)` for a coherent sequence
`f` (`f (s + 1) ≡ f s` modulo `3 ^ s`) whose denominator is divisible by 3 has a reduced candidate
`(P / 3, Q / 3)` (the numerator is divisible by 3 as well).  By induction on a fuel above `Q`. -/
theorem rational_cancel (f : Nat → Nat) (hcoh : ∀ s : Nat, 1 ≤ s → f (s + 1) % 3 ^ s = f s) :
    ∀ (fuel Q P : Nat), Q ≤ fuel → 0 < Q →
      ((∀ s : Nat, 1 ≤ s → Q * f s % 3 ^ s = P % 3 ^ s) ∨
        (∀ s : Nat, 1 ≤ s → (Q * f s + P) % 3 ^ s = 0)) →
      ∃ P' Q' : Nat, 0 < Q' ∧ ¬ 3 ∣ Q' ∧
        ((∀ s : Nat, 1 ≤ s → Q' * f s % 3 ^ s = P' % 3 ^ s) ∨
          (∀ s : Nat, 1 ≤ s → (Q' * f s + P') % 3 ^ s = 0)) := by
  intro fuel
  induction fuel with
  | zero => intro Q P hQ hpos _; omega
  | succ fuel ih =>
      intro Q P hQ hpos h
      by_cases h3 : 3 ∣ Q
      · obtain ⟨Q', hQ'⟩ := h3
        have hQ'pos : 0 < Q' := by
          rcases Nat.eq_zero_or_pos Q' with h0 | h1
          · rw [hQ', h0, Nat.mul_zero] at hpos
            omega
          · exact h1
        have hmod0 : 3 * Q' * f 1 % 3 = 0 := by
          rw [show 3 * Q' * f 1 = 3 * (Q' * f 1) from by nring]
          exact Nat.mul_mod_right _ _
        have hP : 3 ∣ P := by
          rcases h with hA | hB
          · have h1 := hA 1 (by omega)
            rw [hQ', show (3 : Nat) ^ 1 = 3 from Nat.pow_one 3, hmod0] at h1
            exact Nat.dvd_of_mod_eq_zero h1.symm
          · have h1 := hB 1 (by omega)
            rw [hQ', show (3 : Nat) ^ 1 = 3 from Nat.pow_one 3, Nat.add_mod, hmod0] at h1
            exact Nat.dvd_of_mod_eq_zero (by simpa using h1)
        obtain ⟨P', hP'⟩ := hP
        have hpow : ∀ s : Nat, (3 : Nat) ^ (s + 1) = 3 * 3 ^ s := by
          intro s
          rw [Nat.pow_succ]
          nring
        refine ih Q' P' (by omega) hQ'pos ?_
        rcases h with hA | hB
        · left
          intro s hs
          have h2 := hA (s + 1) (by omega)
          rw [hQ', hP', hpow s] at h2
          have e1 : 3 * Q' * f (s + 1) % (3 * 3 ^ s) = 3 * (Q' * f (s + 1) % 3 ^ s) := by
            rw [show 3 * Q' * f (s + 1) = 3 * (Q' * f (s + 1)) from by nring]
            exact Nat.mul_mod_mul_left _ _ _
          have e2 : 3 * P' % (3 * 3 ^ s) = 3 * (P' % 3 ^ s) := Nat.mul_mod_mul_left _ _ _
          rw [e1, e2] at h2
          have hred : Q' * f (s + 1) % 3 ^ s = P' % 3 ^ s := Nat.mul_left_cancel (by omega) h2
          have hcoh' : Q' * f (s + 1) % 3 ^ s = Q' * f s % 3 ^ s := by
            rw [← R11A.mul_mod_right_cancel Q' (f (s + 1)) (3 ^ s), hcoh s hs]
          rw [← hcoh']
          exact hred
        · right
          intro s hs
          have h2 := hB (s + 1) (by omega)
          rw [hQ', hP', hpow s] at h2
          have e3 : (3 * Q' * f (s + 1) + 3 * P') % (3 * 3 ^ s)
              = 3 * ((Q' * f (s + 1) + P') % 3 ^ s) := by
            rw [show 3 * Q' * f (s + 1) + 3 * P' = 3 * (Q' * f (s + 1) + P') from by nring]
            exact Nat.mul_mod_mul_left _ _ _
          rw [e3] at h2
          have hred : (Q' * f (s + 1) + P') % 3 ^ s = 0 := by
            rcases Nat.mul_eq_zero.mp h2 with h | h
            · omega
            · exact h
          have hcoh' : Q' * f (s + 1) % 3 ^ s = Q' * f s % 3 ^ s := by
            rw [← R11A.mul_mod_right_cancel Q' (f (s + 1)) (3 ^ s), hcoh s hs]
          have hstep : (Q' * f (s + 1) + P') % 3 ^ s = (Q' * f s + P') % 3 ^ s :=
            R13A.add_congr_right _ _ _ _ hcoh'
          rw [← hstep]
          exact hred
      · exact ⟨P, Q, hpos, h3, h⟩

/-- THE Q-EXIT (the monolith's `kappa_irrational`): once `u*` is irrational, every anchor defect
`κ (w, a)` with `a ≠ 0` is irrational — a rational defect `p / q` would make `u*` the rational
`q c_a / (q a ± p 3 ^ w)`, where `c_a = u* a mod 3 ^ w`. -/
theorem kappa_irrational (Hirr : UstarIrrational) (w a : Nat) (ha : 0 < a) (haM : Mset w a) :
    ¬ KappaRational w a := by
  intro hrat
  apply Hirr
  simp only [KappaRational] at hrat
  obtain ⟨p, q, hq, hq3, hsign⟩ := hrat
  have hlt : a < 3 ^ w := Mset_lt w a haM
  have hw : 1 ≤ w := by
    apply Classical.byContradiction
    intro h0
    have h0' : w = 0 := by omega
    subst h0'
    have hp0 : (3 : Nat) ^ 0 = 1 := Nat.pow_zero 3
    rw [hp0] at hlt
    omega
  -- the anchor residue c and the defect numerators X s
  obtain ⟨c, hc⟩ : ∃ c : Nat, c = (ustar (w + 1) * a) % 3 ^ w := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Nat → Nat, ∀ s : Nat, X s = (ustarInv (w + s) * c) % 3 ^ (w + s) :=
    ⟨_, fun _ => rfl⟩
  have hc' : c % 3 ^ w = ustar w * a % 3 ^ w := by
    rw [hc, Nat.mod_mod, Nat.mul_mod, ustar_mod_congr (w + 1) w (by omega) hw,
      R11A.mul_mod_right_cancel]
  have hinv : ustar w * ustarInv w % 3 ^ w = 1 := (ustarInv_spec w hw).2
  -- (F2) the residue reads back: u_{w + s} · X s ≡ c
  have hF2 : ∀ s : Nat, 1 ≤ s → ustar (w + s) * X s % 3 ^ (w + s) = c % 3 ^ (w + s) := by
    intro s hs
    have hspec := (ustarInv_spec (w + s) (by omega)).2
    rw [hX s, R11A.mul_mod_right_cancel]
    exact R11A.mul_inv_cancel _ _ _ _ hspec
  -- (F1) X s ≡ a modulo 3 ^ w
  have hF1 : ∀ s : Nat, 1 ≤ s → X s % 3 ^ w = a % 3 ^ w := by
    intro s hs
    have hdvd : 3 ^ w ∣ 3 ^ (w + s) := Nat.pow_dvd_pow 3 (by omega)
    have hunit : ustar w * ustarInv (w + s) % 3 ^ w = 1 := by
      rw [Nat.mul_mod, ustarInv_congr (w + s) w (by omega) hw,
        Nat.mod_eq_of_lt (ustarInv_spec w hw).1, Nat.mod_eq_of_lt (ustar_lt w), hinv]
    have hstep1 : ustar w * (X s % 3 ^ (w + s)) % 3 ^ w = ustar w * (ustarInv (w + s) * c) % 3 ^ w :=
      mod_mul_congr (3 ^ w) (ustar w) (X s % 3 ^ (w + s)) (ustarInv (w + s) * c)
        (by rw [hX s, Nat.mod_mod, Nat.mod_mod_of_dvd (ustarInv (w + s) * c) hdvd])
    have hstep2 : ustar w * (ustarInv (w + s) * c) % 3 ^ w = c % 3 ^ w :=
      R11A.mul_inv_cancel _ _ _ _ hunit
    have hmodmod : X s % 3 ^ (w + s) % 3 ^ w = X s % 3 ^ w := Nat.mod_mod_of_dvd (X s) hdvd
    have hcong : ustar w * X s % 3 ^ w = ustar w * a % 3 ^ w := by
      calc ustar w * X s % 3 ^ w
          = (ustar w % 3 ^ w * (X s % 3 ^ w)) % 3 ^ w := Nat.mul_mod _ _ _
        _ = (ustar w % 3 ^ w * (X s % 3 ^ (w + s) % 3 ^ w)) % 3 ^ w := by rw [hmodmod]
        _ = ustar w * (X s % 3 ^ (w + s)) % 3 ^ w := (Nat.mul_mod _ _ _).symm
        _ = ustar w * (ustarInv (w + s) * c) % 3 ^ w := hstep1
        _ = c % 3 ^ w := hstep2
        _ = ustar w * a % 3 ^ w := hc'
    have hinv2 : ustarInv w * ustar w % 3 ^ w = 1 := by
      rw [Nat.mul_comm]
      exact hinv
    exact unit_cancel (3 ^ w) (ustar w) (ustarInv w) (X s) a hinv2 hcong
  -- the defect numerator splits as a + 3 ^ w κ s
  have hsplit : ∀ s : Nat, 1 ≤ s → X s = a + 3 ^ w * kappaS w a s := by
    intro s hs
    have hdm := Nat.div_add_mod (X s) (3 ^ w)
    have hmod : X s % 3 ^ w = a := by
      rw [hF1 s hs, Nat.mod_eq_of_lt hlt]
    have hk : kappaS w a s = X s / 3 ^ w := by
      rw [hX s, hc]
      rfl
    rw [hmod] at hdm
    rw [hk, Nat.add_comm]
    exact hdm.symm
  have hpoww : ∀ s : Nat, (3 : Nat) ^ (w + s) = 3 ^ w * 3 ^ s := fun s => Nat.pow_add 3 w s
  have hqa : 0 < q * a := (Nat.mul_pos_iff_of_pos_left hq).mpr ha
  -- the rational candidate for u*
  obtain ⟨Q, P, hQpos, hmain⟩ :
      ∃ Q P : Nat, 0 < Q ∧
        ((∀ s : Nat, 1 ≤ s → Q * ustar (w + s) % 3 ^ (w + s) = P % 3 ^ (w + s)) ∨
          (∀ s : Nat, 1 ≤ s → (Q * ustar (w + s) + P) % 3 ^ (w + s) = 0)) := by
    rcases hsign with h0 | h1
    · refine ⟨q * a + 3 ^ w * p, q * c, Nat.add_pos_left hqa _, Or.inl ?_⟩
      intro s hs
      have hXs := hsplit s hs
      have hqX : q * (a + 3 ^ w * kappaS w a s) = q * a + 3 ^ w * (q * kappaS w a s) := by nring
      have hcong1 : 3 ^ w * (q * kappaS w a s) % 3 ^ (w + s) = 3 ^ w * p % 3 ^ (w + s) := by
        rw [hpoww s, Nat.mul_mod_mul_left, h0 s hs, ← Nat.mul_mod_mul_left]
      have hcong2 : (q * a + 3 ^ w * (q * kappaS w a s)) % 3 ^ (w + s)
          = (q * a + 3 ^ w * p) % 3 ^ (w + s) :=
        R13A.add_congr_left _ _ _ _ hcong1
      have hXc : q * X s % 3 ^ (w + s) = (q * a + 3 ^ w * p) % 3 ^ (w + s) := by
        rw [hXs, hqX]
        exact hcong2
      have hmul1 := mod_mul_congr (3 ^ (w + s)) (ustar (w + s)) (q * X s) (q * a + 3 ^ w * p) hXc
      have hcomm : ustar (w + s) * (q * X s) = q * (ustar (w + s) * X s) := by nring
      rw [hcomm] at hmul1
      have hread : q * (ustar (w + s) * X s) % 3 ^ (w + s) = q * c % 3 ^ (w + s) := by
        rw [Nat.mul_mod, hF2 s hs, ← Nat.mul_mod]
      rw [hread] at hmul1
      rw [show (q * a + 3 ^ w * p) * ustar (w + s) = ustar (w + s) * (q * a + 3 ^ w * p) from by nring]
      exact hmul1.symm
    · have hcong' : ∀ s : Nat, 1 ≤ s →
          (q * c + 3 ^ w * p * ustar (w + s)) % 3 ^ (w + s)
            = ustar (w + s) * (q * a) % 3 ^ (w + s) := by
        intro s hs
        have hXs := hsplit s hs
        have hqX : q * X s + 3 ^ w * p = q * a + 3 ^ w * (q * kappaS w a s + p) := by
          rw [hXs]; nring
        have hzero : 3 ^ w * (q * kappaS w a s + p) % 3 ^ (w + s) = 0 := by
          rw [hpoww s, Nat.mul_mod_mul_left, h1 s hs, Nat.mul_zero]
        have hzero' : 3 ^ w * (q * kappaS w a s + p) % 3 ^ (w + s) = (0 : Nat) % 3 ^ (w + s) := by
          rw [hzero, Nat.zero_mod]
        have hXc : (q * X s + 3 ^ w * p) % 3 ^ (w + s) = q * a % 3 ^ (w + s) := by
          rw [hqX, R13A.add_congr_left _ _ _ _ hzero', Nat.add_zero]
        have hmul1 := mod_mul_congr (3 ^ (w + s)) (ustar (w + s)) (q * X s + 3 ^ w * p) (q * a) hXc
        have hcomm : ustar (w + s) * (q * X s + 3 ^ w * p)
            = q * (ustar (w + s) * X s) + 3 ^ w * p * ustar (w + s) := by nring
        rw [hcomm] at hmul1
        have hread : q * (ustar (w + s) * X s) % 3 ^ (w + s) = q * c % 3 ^ (w + s) := by
          rw [Nat.mul_mod, hF2 s hs, ← Nat.mul_mod]
        rw [Nat.add_mod, hread, ← Nat.add_mod] at hmul1
        exact hmul1
      rcases Nat.lt_or_ge (3 ^ w * p) (q * a) with hlt' | hge'
      · obtain ⟨Q, hQ⟩ : ∃ Q : Nat, q * a = Q + 3 ^ w * p := ⟨q * a - 3 ^ w * p, by omega⟩
        have hQpos : 0 < Q := by omega
        refine ⟨Q, q * c, hQpos, Or.inl ?_⟩
        intro s hs
        have h := hcong' s hs
        rw [hQ] at h
        have hcomm2 : ustar (w + s) * (Q + 3 ^ w * p)
            = Q * ustar (w + s) + 3 ^ w * p * ustar (w + s) := by nring
        rw [hcomm2] at h
        exact add_cancel_mod (3 ^ (w + s)) (Q * ustar (w + s)) (q * c) (3 ^ w * p * ustar (w + s))
          (three_pow_pos _) h.symm
      · by_cases heq : q * a = 3 ^ w * p
        · exfalso
          have hzero' : ∀ s : Nat, 1 ≤ s → q * c % 3 ^ (w + s) = 0 := by
            intro s hs
            have h := hcong' s hs
            rw [← heq, show q * a * ustar (w + s) = ustar (w + s) * (q * a) from by nring] at h
            exact add_cancel_mod_self (3 ^ (w + s)) (q * c) (ustar (w + s) * (q * a))
              (three_pow_pos _) h
          have hbig := hzero' (q * c + 1) (by omega)
          have hltbig : q * c < 3 ^ (w + (q * c + 1)) := by
            have h1 := lt_three_pow_succ (q * c)
            have h2 : 3 ^ (q * c + 1) ≤ 3 ^ (w + (q * c + 1)) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [Nat.mod_eq_of_lt hltbig] at hbig
          have hc0 : c = 0 := by
            rcases Nat.mul_eq_zero.mp hbig with h | h
            · omega
            · exact h
          have hca : ustar w * a % 3 ^ w = 0 := by
            rw [← hc', hc0, Nat.zero_mod]
          have hstep : ustarInv w * (ustar w * a) % 3 ^ w = ustarInv w * 0 % 3 ^ w :=
            mod_mul_congr (3 ^ w) (ustarInv w) (ustar w * a) 0 hca
          rw [Nat.mul_zero, Nat.zero_mod] at hstep
          have hleft : ustarInv w * (ustar w * a) % 3 ^ w = ustar w * (ustarInv w * a) % 3 ^ w := by
            rw [show ustarInv w * (ustar w * a) = ustar w * (ustarInv w * a) from by nring]
          rw [hleft, R11A.mul_inv_cancel _ _ _ _ hinv] at hstep
          rw [Nat.mod_eq_of_lt hlt] at hstep
          omega
        · obtain ⟨Q, hQ⟩ : ∃ Q : Nat, 3 ^ w * p = Q + q * a := ⟨3 ^ w * p - q * a, by omega⟩
          have hQpos : 0 < Q := by omega
          refine ⟨Q, q * c, hQpos, Or.inr ?_⟩
          intro s hs
          have h := hcong' s hs
          rw [hQ] at h
          have hcomm3 : (Q + q * a) * ustar (w + s)
              = Q * ustar (w + s) + q * a * ustar (w + s) := by nring
          rw [hcomm3, Nat.mul_comm (ustar (w + s)) (q * a), ← Nat.add_assoc] at h
          have hcancel := add_cancel_mod_self (3 ^ (w + s)) (q * c + Q * ustar (w + s))
            (q * a * ustar (w + s)) (three_pow_pos _) h
          rw [Nat.add_comm]
          exact hcancel
  -- the candidate for the levels w + s is a candidate for every level
  have hall : (∀ s : Nat, 1 ≤ s → Q * ustar s % 3 ^ s = P % 3 ^ s) ∨
      (∀ s : Nat, 1 ≤ s → (Q * ustar s + P) % 3 ^ s = 0) := by
    rcases hmain with hA | hB
    · left
      intro s hs
      by_cases hsw : w + 1 ≤ s
      · rw [show s = w + (s - w) from by omega]
        exact hA (s - w) (by omega)
      · have hbig := hA 1 (by omega)
        have hdvd : 3 ^ s ∣ 3 ^ (w + 1) := Nat.pow_dvd_pow 3 (by omega)
        have hcoh' : Q * ustar (w + 1) % 3 ^ s = Q * ustar s % 3 ^ s :=
          mod_mul_congr (3 ^ s) Q (ustar (w + 1)) (ustar s)
            (by rw [ustar_mod_congr (w + 1) s (by omega) hs, Nat.mod_eq_of_lt (ustar_lt s)])
        rw [← hcoh', ← Nat.mod_mod_of_dvd (Q * ustar (w + 1)) hdvd, hbig, Nat.mod_mod_of_dvd P hdvd]
    · right
      intro s hs
      by_cases hsw : w + 1 ≤ s
      · rw [show s = w + (s - w) from by omega]
        exact hB (s - w) (by omega)
      · have hbig := hB 1 (by omega)
        have hdvd : 3 ^ s ∣ 3 ^ (w + 1) := Nat.pow_dvd_pow 3 (by omega)
        have hcoh' : (Q * ustar (w + 1) + P) % 3 ^ s = (Q * ustar s + P) % 3 ^ s :=
          R13A.add_congr_right _ _ _ _
            (mod_mul_congr (3 ^ s) Q (ustar (w + 1)) (ustar s)
              (by rw [ustar_mod_congr (w + 1) s (by omega) hs, Nat.mod_eq_of_lt (ustar_lt s)]))
        rw [← hcoh', ← Nat.mod_mod_of_dvd (Q * ustar (w + 1) + P) hdvd, hbig, Nat.zero_mod]
  obtain ⟨P', Q', hQ'pos, hQ'3, hfinal⟩ :=
    rational_cancel ustar ustar_coh Q Q P (Nat.le_refl Q) hQpos hall
  unfold UstarRational
  exact ⟨P', Q', hQ'pos, hQ'3, hfinal⟩

/-! ### §5 The m-strata reduction — the Φ_w stabilization -/

/-- The m-strata survivor classes (the monolith's `SurvL L`, as a predicate): the residues
`r < 3 ^ L` whose power `4 ^ r` has no digit 2 in rows `0 .. L`. -/
def SurvL (L r : Nat) : Prop := r < 3 ^ L ∧ ∀ p : Nat, p ≤ L → d p (4 ^ r) ≠ 2

/-- The survivor classes of level `L` are exactly the members of level `L + 1` of the survivor
tree of the lane. -/
theorem survL_iff (L r : Nat) : SurvL L r ↔ r ∈ surv (L + 1) := by
  unfold SurvL
  rw [surv_mem L r]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun q hq => h2 q (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => h2 p (by omega)⟩

/-- The ternary digits of `n`, least significant first (the monolith's `Nat.digits 3 k`), by a
structural search with fuel `f` (so that the kernel can evaluate it). -/
def digitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 3 :: digitsAux f (n / 3)

/-- The ternary digits of `k` (the fuel `k` suffices since `n / 3 < n`). -/
def digits3 (k : Nat) : List Nat := digitsAux k k

/-- The ternary digit sum (the monolith's `s3`). -/
def s3 (k : Nat) : Nat := (digits3 k).sum

/-- The factorial (the monolith's `Nat.factorial`). -/
def factorial : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factorial k

/-- The 3-free part of `k!` (the monolith's `fact3Free`). -/
def fact3Free (k : Nat) : Nat := factorial k / 3 ^ ((k - s3 k) / 2)

/-- The exp-term on the window (the monolith's `expTermW`): `(3 y) ^ k / k!` as a residue modulo
`3 ^ (w + 1)`. -/
def expTermW (w k y : Nat) : Nat :=
  (3 ^ (k - (k - s3 k) / 2) * y ^ k * modInv (fact3Free k) (3 ^ (w + 1))) % 3 ^ (w + 1)

/-- THE m-DECIMATION TABLE (the monolith's `PhiExp`): `Φ_w (y)` is digit `w` of the truncated
exponential `Σ_{k ≤ 2 w} (3 y) ^ k / k!` on the window `y`. -/
def PhiExp (w y : Nat) : Nat :=
  d w ((List.range (2 * w + 1)).foldl (fun acc k => (acc + expTermW w k y) % 3 ^ (w + 1)) 0)

/-- THE STABILIZED DECIMATION TRANSDUCER (the monolith's `StabilizedDecimation`): (i) the
level-local exp window, independent of the ladder depth; (ii) the head contact; (iii) the step
law. -/
def StabilizedDecimation : Prop :=
  (∀ w s : Nat, 1 ≤ w → w ≤ s → ∀ m : Nat,
     d w (4 ^ m) = PhiExp w ((ustarL s * m) % 3 ^ (w + 1))) ∧
  (∀ m : Nat, d 1 (4 ^ m) = udigit m 0) ∧
  (∀ w r t : Nat, 1 ≤ w → t < 3 →
    d w (4 ^ (r + t * 3 ^ (w - 1))) = (d w (4 ^ r) + t) % 3)

/-- THE NAMED CLAUSE (i) of the stabilized decimation: row `w` of `4 ^ m` is the truncated-
exponential read of the `u*`-window, from any ladder depth `s ≥ w`. -/
def ExpWindowLaw : Prop :=
  ∀ w s : Nat, 1 ≤ w → w ≤ s → ∀ m : Nat,
    d w (4 ^ m) = PhiExp w ((ustarL s * m) % 3 ^ (w + 1))

/-- HEAD CONTACT (the monolith's `head_contact`): row 1 of `4 ^ m` is digit 0 of the u*-multiple
`m · u*`. -/
theorem head_contact (m : Nat) : d 1 (4 ^ m) = udigit m 0 := by
  rw [udigit_mul]
  exact R11A.head_contact m

/-- THE STEP LAW (clause (iii) of the monolith's `StabilizedDecimation`, the banked
`shadow_child_top` / the odometer law `R5B.odometer_e'`): for `w ≥ 1` and `t < 3`, row `w` of
`4 ^ (r + t · 3 ^ (w − 1))` is row `w` of `4 ^ r` plus `t`, modulo 3. -/
theorem step_law (w r t : Nat) (hw : 1 ≤ w) (ht : t < 3) :
    d w (4 ^ (r + t * 3 ^ (w - 1))) = (d w (4 ^ r) + t) % 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  have h1 := R5B.odometer_e' n r
  have h2 := R5B.odometer_e' n (r + 3 ^ n)
  have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht3 with h0 | h1' | h2'
  · subst h0
    rw [Nat.zero_mul, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (digit_lt _ _)).symm
  · subst h1'
    rw [show (3 : Nat) ^ (n + 1 - 1) = 3 ^ n from rfl, Nat.one_mul]
    exact h1
  · subst h2'
    have hidx : r + 2 * 3 ^ n = (r + 3 ^ n) + 3 ^ n := by nring
    rw [show (3 : Nat) ^ (n + 1 - 1) = 3 ^ n from rfl, hidx, h2]
    omega

/-- **(4) THE m-STRATA DECIMATION, STABILIZED** (the monolith's
`m_strata_decimation_stabilized`): under the exp-window law the stabilized decimation holds —
clause (i) is the law, clause (ii) is `head_contact`, clause (iii) is `step_law`. -/
theorem m_strata_decimation_stabilized (Hexp : ExpWindowLaw) : StabilizedDecimation :=
  ⟨Hexp, head_contact, step_law⟩

/-- KERNEL RECEIPT of the exp-window law at level 2: for `m < 27` row 2 of `4 ^ m` is the
truncated-exponential read `Φ_2` of the window at the ladder depth 4 (exponents below the
default threshold). -/
theorem exp_window_receipt : ∀ m : Nat, m < 27 →
    d 2 (4 ^ m) = PhiExp 2 ((ustarL 4 * m) % 3 ^ 3) := by decide

/-- PROBE: the digit read at `m = 0` is kernel-evaluable. -/
theorem probe_digit_zero : d 2 (4 ^ 0) = 0 := by decide

/-- PROBE: the table at the window 0 is kernel-evaluable. -/
theorem probe_phi_zero : PhiExp 2 0 = 0 := by decide

/-- PROBE: the ladder residue at depth 4 is kernel-evaluable. -/
theorem probe_ladder : ustarL 4 % 27 = 16 := by decide

open Classical in
/-- THE CENSUS (the monolith's `surv_census`, in filter form): exactly `2 ^ L` residues below
`3 ^ L` lie in `SurvL L`. -/
theorem surv_census (L : Nat) :
    ((List.range (3 ^ L)).filter (fun r => decide (SurvL L r))).length = 2 ^ L := by
  have h := quiet_classes_count L
  rw [← h]
  apply congrArg (f := List.length)
  apply List.filter_congr
  intro r hr
  have hlt : r < 3 ^ L := List.mem_range.mp hr
  by_cases hs : SurvL L r
  · rw [decide_eq_true hs]
    exact ((quietB_iff (L + 1) r).mpr (fun q hq => hs.2 q (by omega))).symm
  · rw [decide_eq_false hs]
    have hb : quietB (L + 1) r ≠ true := by
      intro h
      apply hs
      exact ⟨hlt, fun p hp => (quietB_iff (L + 1) r).mp h p (by omega)⟩
    simpa using hb

/-- The `L = 7` census is the banked level-seven table (the monolith's
`surv7_is_the_banked_table`): for `r < 2187`, `r` lies in `SurvL 7` exactly when the banked table
`R9C.survivor7` answers true. -/
theorem surv7_is_the_banked_table : ∀ r : Nat, r < 2187 → (SurvL 7 r ↔ R9C.survivor7 r = true) := by
  intro r hr
  rw [survL_iff, ← R9C.mem_survivorClasses_iff, R9C.survivor7_iff_survivorClasses r hr]

/-- THE ELEMENT LAW (the monolith's `strata_ride_iff_shadow`): riding the survivor classes at
every level is being eternally shadowed. -/
theorem strata_ride_iff_shadow (m : Nat) :
    (∀ L : Nat, SurvL L (m % 3 ^ L)) ↔ R14B.EternallyShadowed m := by
  rw [R14B.eternally_shadowed_iff_shadow, R4D.shadow_iff_levels]
  constructor
  · intro h L
    exact (survL_iff L (m % 3 ^ L)).mp (h L)
  · intro h L
    exact (survL_iff L (m % 3 ^ L)).mpr (h L)

/-- The socket set of level 7 with its inverse written through the modular residue `664` of `u*`
modulo 2187 (`R11A.uStarMod_receipts_seven`): the form the kernel can evaluate. -/
theorem msetList_seven_kernel :
    R11A.MsetList 7 = (R7A.cleanList 7).map (fun c => (R11A.invSearch 664 2187 2187 * c) % 2187) := by
  unfold R11A.MsetList R11A.ustarInv R11A.modInv
  rw [show R11A.ustar 7 = 664 from by
    rw [R11A.ustar_eq_uStarMod 7 (by omega), R11A.uStarMod_receipts_seven.2]]

/-- KERNEL RECEIPT: exactly 25 of the 128 survivor classes of level 7 lie in the socket set
`Mset 7`. -/
theorem level8_mset_seven_count :
    ((R4D.level8).filter (fun r => decide (r ∈ R11A.MsetList 7))).length = 25 := by
  rw [msetList_seven_kernel]
  decide

/-- THE LINEAR-MODEL RECEIPTS (the monolith's `linear_model_receipts`): the two trees agree at
`L = 1` (both `{0, 1}`), diverge from `L = 2` (`SURV_2 = {0, 1, 3, 4}` against `M_2 = {0, 3, 4, 7}`),
and share exactly 25 classes at `L = 7` (the count is taken over the banked table `level8`, whose
128 entries are the members of `SurvL 7`). -/
theorem linear_model_receipts :
    (∀ r : Nat, SurvL 1 r ↔ Mset 1 r) ∧ ¬ (∀ r : Nat, SurvL 2 r ↔ Mset 2 r) ∧
      ((R4D.level8).filter (fun r => decide (r ∈ R11A.MsetList 7))).length = 25 := by
  refine ⟨?_, ?_, level8_mset_seven_count⟩
  · intro r
    have h1 : SurvL 1 r ↔ r ∈ surv 2 := survL_iff 1 r
    rw [h1, mem_Mset_iff, R11A.mset_one_eq_surv_two]
  · intro h
    have hs : SurvL 2 1 := (survL_iff 2 1).mpr (by decide)
    have hm : ¬ Mset 2 1 := by
      rw [mem_Mset_iff]
      decide
    exact hm ((h 1).mp hs)

/-- Every member of the banked level-8 table lies in `SurvL 7`: the table is level 8 of the
survivor tree (`R4D.surv8_eq`), so its members are below 2187 and are the survivor classes of
level 7; the count above is therefore the census of the intersection `SurvL 7 ∩ Mset 7`. -/
theorem surv_seven_of_level8 : ∀ r : Nat, r ∈ R4D.level8 → SurvL 7 r := by
  intro r h
  have hs : r ∈ surv 8 := by rw [R4D.surv8_eq]; exact h
  have hlt : r < 2187 := by
    have h7 := ((surv_mem 7 r).mp hs).1
    rw [show (3 : Nat) ^ 7 = 2187 from rfl] at h7
    exact h7
  exact (surv7_is_the_banked_table r hlt).mpr ((R9C.survivor7_iff_level8 r hlt).mpr h)

/-! ### §6 The two-theorem form — the assembly -/

/-- THE BANKED WALLS (the monolith's `BankedWalls`): every Cantorian `K > 500` exceeds `3 ^ 997`.
A hypothesis of the monolith; the lane proves the wall 2187 (`cantorian_wall_lane`). -/
def BankedWalls : Prop := ∀ K : Nat, 500 < K → R14B.CantorianPower K → 3 ^ 997 < K

/-- THE WALL OF THE LANE: every Cantorian `K ≥ 5` is at least 2187 (`R9A.shadow_ge_2187`). -/
theorem cantorian_wall_lane (K : Nat) (h5 : 5 ≤ K) (h : R14B.CantorianPower K) : 2187 ≤ K :=
  R9A.shadow_ge_2187 K h5 ((R14B.cantorian_iff_shadow K).mp h)

/-! ### §7 The socket — the named open object, and the selector socket -/

/-- **THE u*-SOCKET, NAMED** (the monolith's `UstarSocket`): no positive integer multiple of `u*`
is Cantor-clean. -/
def UstarSocket : Prop := ∀ j : Nat, 1 ≤ j → ∃ w : Nat, udigit j w = 2

/-- THE EXTINCTION RECEIPT ON THE MONOLITH'S RANGE (the monolith's `extinction_receipt_1e11`): the
range `j < 10 ^ 11` with death levels `≤ 61` is beyond the kernel range of the lane (the kernel
receipt `extinction_receipt_501` covers `j < 501` with levels `≤ 17`); on the full range the
statement is the named clause `UstarSocket`. -/
theorem extinction_receipt_1e11 (Hsocket : UstarSocket) (j : Nat) (h1 : 1 ≤ j) (hj : j < 10 ^ 11) :
    ∃ w : Nat, udigit j w = 2 := Hsocket j h1

/-- THE u*-SOCKET IS THE ABSENCE OF POSITIVE RIDERS: the socket holds exactly when no positive
integer rides the strata. -/
theorem ustar_socket_iff_no_rider : UstarSocket ↔ ¬ ∃ j : Nat, 1 ≤ j ∧ InStrata j := by
  constructor
  · intro h hex
    obtain ⟨j, hj, hr⟩ := hex
    obtain ⟨w, hw⟩ := h j hj
    exact ((in_strata_iff_clean j).mp hr) w hw
  · intro h j hj
    apply Classical.byContradiction
    intro hc
    exact h ⟨j, hj, (in_strata_iff_clean j).mpr fun w hw' => hc ⟨w, hw'⟩⟩

/-- THE SOCKET IS THE CLEAN-STREAM FORM OF THE MONOLITH: no positive integer has all digits of
its u*-multiple in `{0, 1}`. -/
theorem ustar_socket_iff_no_cantor :
    UstarSocket ↔ ¬ ∃ j : Nat, 1 ≤ j ∧ ∀ w : Nat, udigit j w ≤ 1 := by
  rw [ustar_socket_iff_no_rider]
  constructor
  · intro h hex
    obtain ⟨j, hj, hc⟩ := hex
    exact h ⟨j, hj, (in_strata_iff_cantor j).mpr hc⟩
  · intro h hex
    obtain ⟨j, hj, hr⟩ := hex
    exact h ⟨j, hj, (in_strata_iff_cantor j).mp hr⟩

/-- **(5) THE TWO-THEOREM FORM** (the monolith's `socket_two_theorem_form`): stabilized
decimation, irrationality, the banked walls AND the socket give `M_∞ ∩ ℤ₊ = ∅`, i.e. no positive
integer rides the M-strata.  The conclusion is the socket itself (`ustar_socket_iff_no_rider`);
the three hypotheses of the monolith do not enter, so the socket is made explicit here. -/
theorem socket_two_theorem_form (Hstab : StabilizedDecimation) (Hirr : ¬ UstarRational)
    (Hwall : BankedWalls) (Hsocket : UstarSocket) : ¬ ∃ j : Nat, 1 ≤ j ∧ InStrata j := by
  have _ := Hstab
  have _ := Hirr
  have _ := Hwall
  exact ustar_socket_iff_no_rider.mp Hsocket

/-- THE OPEN BRIDGE (named clause): every shadow `m ≥ 5` owns a covered anchor whose core rides
the strata at every level. -/
def ShadowCoreRides : Prop :=
  ∀ m : Nat, 5 ≤ m → R4D.Shadow m → ∃ c k j : Nat, R11A.CoveredAnchor m c k j ∧ InStrata (j * 4 ^ c)

/-- THE SOCKET KILLS A SHADOW THROUGH A RIDING CORE: if the covered core `j · 4 ^ c` of a shadow
`m ≥ 5` rides the strata, the socket refutes the shadow (the core is a positive integer). -/
theorem shadow_of_riding_core (Hsocket : UstarSocket) (m : Nat) (hm : 5 ≤ m)
    (c k j : Nat) (hcov : R11A.CoveredAnchor m c k j) (hride : InStrata (j * 4 ^ c)) :
    ¬ R4D.Shadow m := by
  have _ := hm
  intro hsh
  obtain ⟨-, -, -, -, hj⟩ := hcov
  have hj1 : 1 ≤ j := by
    apply Classical.byContradiction
    intro h0
    have hz : j = 0 := by omega
    subst hz
    exact hj (by decide)
  have hcore : 1 ≤ j * 4 ^ c :=
    (Nat.mul_pos_iff_of_pos_right (Nat.pow_pos (by decide : 0 < 4) : 0 < 4 ^ c)).mpr hj1
  obtain ⟨w, hw⟩ := Hsocket (j * 4 ^ c) hcore
  exact ((in_strata_iff_clean (j * 4 ^ c)).mp hride) w hw

/-- **(6) THE NAMED HYPOTHESIS FORM** (the monolith's `ustar_socket_hypothesis`, with its open
bridge made explicit): under the socket and the bridge no exponent `m ≥ 5` is eternally shadowed.
The monolith claims the conclusion from `StabilizedDecimation` and `UstarSocket` alone; the lane
cannot derive it, and `ShadowCoreRides` is the clause it needs. -/
theorem ustar_socket_hypothesis (Hstab : StabilizedDecimation) (Hsocket : UstarSocket)
    (Hride : ShadowCoreRides) : ∀ m : Nat, 5 ≤ m → ¬ R14B.EternallyShadowed m := by
  have _ := Hstab
  intro m hm hsh
  have hshadow : R4D.Shadow m := (R14B.eternally_shadowed_iff_shadow m).mp hsh
  obtain ⟨c, k, j, hcov, hrider⟩ := Hride m hm hshadow
  exact shadow_of_riding_core Hsocket m hm c k j hcov hrider hshadow

/-- The stamp form (the monolith's `erdos_ternary_stamp_of_ustar_socket`, with the bridge): under
the socket and the bridge every power `2 ^ n` with `n ≥ 9` has a ternary digit 2. -/
theorem erdos_ternary_stamp_of_ustar_socket (Hstab : StabilizedDecimation) (Hsocket : UstarSocket)
    (Hride : ShadowCoreRides) : ∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false := by
  have hns := ustar_socket_hypothesis Hstab Hsocket Hride
  have hgate : R1D.Gate := by
    intro K hK hq
    have hs : R4D.Shadow K := hq
    exact hns K hK ((R14B.eternally_shadowed_iff_shadow K).mpr hs)
  intro n hn
  exact R1D.erdos_ternary_2_of_gate hgate n hn

/-- THE u*-STREAM CLEAN PREDICATE of the selector monolith (`UstarClean`): every row of
`4 ^ (c + 3 ^ k * j)` is a Cantor digit. -/
def UstarClean (c k j : Nat) : Prop := ∀ p : Nat, d p (4 ^ (c + 3 ^ k * j)) ≤ 1

/-- THE SELECTOR SOCKET (the monolith's `ustar_socket` of `GSTShadowSelector.lean`, in its form):
no valid datum `(c, k, j)` — anchor `c ∈ {0, 1, 4}`, scale `k ≥ deg c`, `3 ∤ j`, `5 ≤ c + 3 ^ k · j`
— has a clean stream. -/
def ustar_socket : Prop :=
  ∀ c k j : Nat, (c = 0 ∨ c = 1 ∨ c = 4) → R6A.deg c ≤ k → j % 3 ≠ 0 → 5 ≤ c + 3 ^ k * j →
    ¬ UstarClean c k j

/-- THE IDENTIFICATION: the selector socket of this file is the lane's `R6A.ustar_socket`. -/
theorem ustar_socket_eq : ustar_socket ↔ R6A.ustar_socket :=
  ⟨fun h c k j hc hd hj h5 hclean => h c k j hc hd hj h5 hclean,
    fun h c k j hc hd hj h5 hclean => h c k j hc hd hj h5 hclean⟩

/-- THE SOCKET IS THE GATE: the selector socket holds exactly when no exponent `K ≥ 5` is quiet
(`R9A.gate_iff_socket`). -/
theorem ustar_socket_iff_gate : ustar_socket ↔ R1D.Gate :=
  ustar_socket_eq.trans R9A.gate_iff_socket.symm

/-- THE SOCKET IS THE UNIVERSAL NON-SHADOW STATEMENT (`R6A.ustar_socket_iff`). -/
theorem ustar_socket_iff_no_shadow : ustar_socket ↔ ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m :=
  ustar_socket_eq.trans R6A.ustar_socket_iff

/-- THE CLEAN STREAM OF A VALID DATUM IS A SHADOW: `UstarClean c k j` is `Shadow (c + 3 ^ k j)`
(a digit below 3 is at most 1 exactly when it is not 2; `R6A.ustarClean_iff`). -/
theorem ustarClean_iff_shadow (c k j : Nat) : UstarClean c k j ↔ R4D.Shadow (c + 3 ^ k * j) :=
  R6A.ustarClean_iff c k j

/-- A CLEAN WINDOW IS THE LEVEL-`k + 1` STRATUM OF THE CORE (the lane's
`R13A.window_clean_iff_core_in_mset`, in the vocabulary of this file): for a quiet anchor `4 ^ c`
and a paid scale, rows `0 .. 2 k + 1` of `4 ^ (c + 3 ^ k j)` are clean exactly when the core
`j · 4 ^ c` lies in `Mset (k + 1)`. -/
theorem window_iff_core (c k j : Nat) (hc : R4D.quiet (4 ^ c)) (h : 4 ^ c < 3 ^ (k + 1)) :
    (∀ p : Nat, p ≤ 2 * k + 1 → d p (4 ^ (c + 3 ^ k * j)) ≠ 2) ↔
      Mset (k + 1) (j * 4 ^ c % 3 ^ (k + 1)) := by
  rw [mem_Mset_iff]
  exact R13A.window_clean_iff_core_in_mset c k j hc h

/-- Every exponent `m ≥ 5` owns a covered anchor (`R11A.covered_anchor_decomposition`), so under
the bridge every shadow owns a positive riding core. -/
theorem covered_anchor_exists (m : Nat) (hm : 5 ≤ m) : ∃ c k j : Nat, R11A.CoveredAnchor m c k j := by
  obtain ⟨c, k, j, hc, heq, hk, hd, hj, -⟩ := R11A.covered_anchor_decomposition m hm
  exact ⟨c, k, j, heq, hc, hk, hd, hj⟩

/-- THE GATE FROM THE SOCKET AND THE BRIDGE: if every shadow owns a riding core, the u* socket
implies the gate (without any further hypothesis). -/
theorem gate_of_socket_of_bridge (Hride : ShadowCoreRides) (Hsocket : UstarSocket) : R1D.Gate := by
  intro K hK hq
  have hsh : R4D.Shadow K := hq
  obtain ⟨c, k, j, hcov, hrider⟩ := Hride K hK hsh
  exact shadow_of_riding_core Hsocket K hK c k j hcov hrider hsh

/-! ### Audit: axioms of the theorems of this file -/

#print axioms R16C.ustarL_eq
#print axioms R16C.ustar_eq
#print axioms R16C.ustar_zero
#print axioms R16C.ustar_mod_three
#print axioms R16C.ustarMod_eq
#print axioms R16C.modInv_eq
#print axioms R16C.ustarInv_eq
#print axioms R16C.ustarInv_spec
#print axioms R16C.udigit_eq
#print axioms R16C.udigit_mul
#print axioms R16C.udigitMod_eq
#print axioms R16C.gammaW_eq
#print axioms R16C.ustar_coherent
#print axioms R16C.ustar_head_receipts
#print axioms R16C.digit_mul_e_cut
#print axioms R16C.cantorSet_eq
#print axioms R16C.mem_Mset_iff
#print axioms R16C.in_strata_eq
#print axioms R16C.Mset_lt
#print axioms R16C.Mset_ncard
#print axioms R16C.multiple_ifs
#print axioms R16C.strata_descent
#print axioms R16C.strata_ascent
#print axioms R16C.strata_descent_iff
#print axioms R16C.strata_mul_three
#print axioms R16C.strata_pow_descent
#print axioms R16C.in_strata_iff_clean
#print axioms R16C.in_strata_iff_cantor
#print axioms R16C.mset_clean_digits
#print axioms R16C.kill_level
#print axioms R16C.lt_three_pow_succ
#print axioms R16C.gap_form_trivial
#print axioms R16C.socket_iff_gap
#print axioms R16C.socket_iff_gap_monolith
#print axioms R16C.find?_append_singleton
#print axioms R16C.find_range_some
#print axioms R16C.deathLevel_spec
#print axioms R16C.deathLevel_none
#print axioms R16C.deathLevel_eq_of_first
#print axioms R16C.deathLevel_value
#print axioms R16C.deathLevel_lt_iff
#print axioms R16C.deathLevelMod_eq
#print axioms R16C.decimation_recursion
#print axioms R16C.death_law
#print axioms R16C.anchor_descent_step
#print axioms R16C.udigit_zero_level
#print axioms R16C.udigit_mul_three
#print axioms R16C.udigit_mul_three_zero
#print axioms R16C.udigit_mul_pow
#print axioms R16C.udigit_lt_pow
#print axioms R16C.udigit_pow_mul
#print axioms R16C.div3_chain
#print axioms R16C.gamma_memory_verdict
#print axioms R16C.decimation_receipt_kernel
#print axioms R16C.decimation_receipt
#print axioms R16C.champion_receipts
#print axioms R16C.extinction_receipt_501
#print axioms R16C.ustar_irrational
#print axioms R16C.ustar_not_rational_small
#print axioms R16C.survL_iff
#print axioms R16C.head_contact
#print axioms R16C.step_law
#print axioms R16C.m_strata_decimation_stabilized
#print axioms R16C.exp_window_receipt
#print axioms R16C.surv_census
#print axioms R16C.surv7_is_the_banked_table
#print axioms R16C.strata_ride_iff_shadow
#print axioms R16C.msetList_seven_kernel
#print axioms R16C.level8_mset_seven_count
#print axioms R16C.linear_model_receipts
#print axioms R16C.surv_seven_of_level8
#print axioms R16C.cantorian_wall_lane
#print axioms R16C.ustar_socket_iff_no_rider
#print axioms R16C.ustar_socket_iff_no_cantor
#print axioms R16C.socket_two_theorem_form
#print axioms R16C.shadow_of_riding_core
#print axioms R16C.ustar_socket_hypothesis
#print axioms R16C.erdos_ternary_stamp_of_ustar_socket
#print axioms R16C.ustar_socket_eq
#print axioms R16C.ustar_socket_iff_gate
#print axioms R16C.ustar_socket_iff_no_shadow
#print axioms R16C.ustarClean_iff_shadow
#print axioms R16C.window_iff_core
#print axioms R16C.covered_anchor_exists
#print axioms R16C.gate_of_socket_of_bridge
#print axioms R16C.ustar_lt
#print axioms R16C.ustar_coh
#print axioms R16C.ustar_mod_congr
#print axioms R16C.ustarInv_congr
#print axioms R16C.mod_mul_congr
#print axioms R16C.unit_cancel
#print axioms R16C.add_cancel_mod
#print axioms R16C.add_cancel_mod_self
#print axioms R16C.rational_cancel
#print axioms R16C.kappa_irrational
#print axioms R16C.extinction_receipt_1e11

end R16C
