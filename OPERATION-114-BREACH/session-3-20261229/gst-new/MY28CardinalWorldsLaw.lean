import ErdosTernary2
import PADivisionAForcingLaw
import QW3DualityCriterionLaw

/-!
Operation 114, seat MY28 (wave 19): THE CARDINAL WORLDS POSTULATES — their exact status.
Repository mathematics only: ErdosTernary2.lean (the monolith: `d`, `v2r`, `ternaryLog3`, `noTernaryTwo`, `hasTernaryTwo`,
`gstDigit`; the Cardinal Worlds Postulates L838-L860), the kernel-checked modules QW3DualityCriterionLaw (the cardinal
identity `op114_qw3_cardinal_identity`) and PADivisionAForcingLaw (`CantorianPower`, prefix digits, extraction of a digit
two), and the root file GSTClimbInfiniteFamily (`CantorianPower`, `cantorian_no_two`) through PA's imports.

THE TARGET IS NOT PROVED HERE.  Results (every theorem is labelled RESTATEMENT / NEW):
- Postulate II (`v2r n ≤ ternaryLog3 n + 3` for primitive Cantor `n`) IMPLIES the target (ET L856-L859 claims it in prose;
  here it is a theorem, `op114_my28_postulateII_to_target`) — and Postulate II is FALSE (`op114_my28_postulateII_false`,
  counterexample `n = 711830699769856 = 2^35 * 20717`, `v2r = 35`, `ternaryLog3 = 31`); every constant `C ≤ 9` fails too.
- The valuation bound is vacuous on the bridge numbers `d j` (they are odd): Postulate II has no consequence for Postulate I.
- Postulate I (`d j` carries a ternary digit 2 for all `j ≥ 2`): the two proved congruence classes of the monolith are
  classes of `j` (even `j`, `j ≡ 3 [6]`), not of `K`; two new classes `j ≡ 11, 13 [18]` are proved; the open classes are
  exactly `j ≡ 1, 5, 7, 17 [18]`.
Tactics: exact, apply, refine, intro, rw, induction, by_cases, rcases, obtain, decide on closed numerals, omega, simp only
at `False`.  No sorry / admit / axiom / native_decide / set_option.
-/
open GSTCanonicalSevenAxisBridge (digit3)
open GSTClimbInfiniteFamily (CantorianPower cantorian_no_two)

/-! ## 0. The two postulates, formalised exactly as the monolith states them (ErdosTernary2.lean L838-L860) -/

/-- ET L846-847: "primitive Cantor n (n > 0, noTernaryTwo n = true, n mod 3 = 1)". -/
def my28PrimitiveCantor (n : Nat) : Prop := 0 < n ∧ noTernaryTwo n = true ∧ n % 3 = 1

/-- ET L845-847 with the constant made explicit: "v2(n) <= ternaryLog3(n) + C"; Postulate II is `C = 3`. -/
def my28ValuationBound (C : Nat) : Prop := ∀ n, my28PrimitiveCantor n → v2r n ≤ ternaryLog3 n + C

/-- POSTULATE II (The Valuation Bound), ET L845-847. -/
def my28PostulateII : Prop := my28ValuationBound 3

/-- "every number that crosses the bridge": ET L841 "for all j >= 2". -/
def my28CrossesBridge (j : Nat) : Prop := 2 ≤ j

/-- "carries the signature — a ternary digit 2": `d j` has a ternary digit 2, `d j = (3^(2^j) - 1) / 2^(j+2)` (ET L864). -/
def my28CarriesSignature (j : Nat) : Prop := hasTernaryTwo (d j) = true

/-- POSTULATE I (The Bridge Signature), ET L839-843. -/
def my28PostulateI : Prop := ∀ j, my28CrossesBridge j → my28CarriesSignature j

/-- The target of Operation 114. -/
def my28Target : Prop := ∀ K, 5 ≤ K → hasTernaryTwo (4 ^ K) = true

/-! ## 1. Repository lemmas re-proved from the verbatim definitions (so that the theorems of §2 depend on no stand-in) -/

-- LABEL: RESTATEMENT-of ErdosTernary2.lean L1193 (`v2r_two_pow`), proof copied.
theorem op114_my28_v2r_two_pow (n : Nat) : v2r (2^n) = n := by
  induction n with
  | zero => rw [Nat.pow_zero, v2r.eq_def 1, if_neg (by decide : ¬((1:Nat) = 0)), if_neg (by decide : ¬((1:Nat) % 2 = 0))]
  | succ n ih =>
    have hexp : 2^(n+1) = 2 * 2^n := by rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    rw [hexp]
    have hne : 2 * 2^n ≠ 0 := by have : 0 < 2^n := Nat.pow_pos (by decide); omega
    rw [v2r.eq_def (2 * 2^n), if_neg hne]
    have heven : (2 * 2^n) % 2 = 0 := by omega
    rw [if_pos heven, Nat.mul_div_cancel_left _ (by decide), ih]; omega

-- LABEL: RESTATEMENT-of ErdosTernary2.lean L1204 (`v2r_four_pow`), proof copied.
theorem op114_my28_v2r_four_pow (a : Nat) : v2r (4^a) = 2 * a := by
  have hexp : 4^a = 2^(2*a) := by rw [show (4:Nat) = 2^2 from by decide, ← Nat.pow_mul]
  rw [hexp, op114_my28_v2r_two_pow]

-- LABEL: RESTATEMENT-of ErdosTernary2.lean L1147 (`ternaryLog3_lt_of_lt_pow`), proof copied (induction generalising `n`).
theorem op114_my28_ternaryLog3_lt_of_lt_pow (n k : Nat) (hn : 0 < n) (hk : n < 3^k) : ternaryLog3 n < k := by
  induction k generalizing n with
  | zero => simp at hk; omega
  | succ k ih =>
    by_cases h3 : n < 3
    · rw [ternaryLog3, if_pos h3]; omega
    · have hlog : ternaryLog3 n = 1 + ternaryLog3 (n / 3) := by rw [ternaryLog3, if_neg h3]
      rw [hlog]
      have hn3 : 0 < n / 3 := by omega
      have h3k1 : 3^(k+1) = 3 * 3^k := by rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm]
      rw [h3k1] at hk
      have hn3lt : n / 3 < 3^k := by
        have hle : 3 * (n / 3) ≤ n := by omega
        omega
      have hih := ih (n / 3) hn3 hn3lt
      omega

-- LABEL: RESTATEMENT-of ErdosTernary2.lean L1174 (`three_pow_gt`), proof copied.
theorem op114_my28_three_pow_gt (k : Nat) : 3^(k+6) > 2^(k+9) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 3^(k+7) = 3 * 3^(k+6) := by
      rw [show k+7 = (k+6)+1 from by omega, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
    rw [h1]
    have h2 : 3 * 3^(k+6) > 3 * 2^(k+9) := by omega
    have h3 : 3 * 2^(k+9) > 2^((k+1)+9) := by
      have hk : 2^((k+1)+9) = 2 * 2^(k+9) := by
        rw [show (k+1)+9 = (k+9)+1 from by omega, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
      rw [hk]; have hx : 0 < 2^(k+9) := Nat.pow_pos (by decide); omega
    omega

-- LABEL: RESTATEMENT-of ErdosTernary2.lean L1188 (`three_pow_gt_two_pow`), proof copied.
theorem op114_my28_three_pow_gt_two_pow (n : Nat) (hn : 9 ≤ n) : 3^(n - 3) > 2^n := by
  have hgt := op114_my28_three_pow_gt (n - 9)
  rw [show n - 3 = (n - 9) + 6 from by omega, show n = (n - 9) + 9 from by omega]
  exact hgt

-- LABEL: RESTATEMENT-of ErdosTernary2.lean L394 (`pow4_mod3`): every power of four is one modulo three.
theorem op114_my28_pow4_mod3 (K : Nat) : 4^K % 3 = 1 := by
  induction K with
  | zero => decide
  | succ K ih => rw [Nat.pow_succ, Nat.mul_mod, ih] <;> decide

-- RESTATEMENT-of GSTClimbInfiniteFamily.lean L405 (`noTernaryTwo_of_forall_digit`) and ErdosTernary2.lean L3414
-- (`hasTernaryTwo_of_digit`), L661 (`has_two_imp_not_no_two`): quietness and the signature are each other's negation.
-- LABEL: RESTATEMENT (ET L405 / L3414 / L661): the two repository predicates are each other's negation.
theorem op114_my28_quiet_iff_no_signature (n : Nat) : noTernaryTwo n = true ↔ hasTernaryTwo n = false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rw [noTernaryTwo.eq_def 0, if_pos rfl, hasTernaryTwo.eq_def 0, if_pos rfl] <;> decide
    · by_cases h2 : n % 3 = 2
      · rw [noTernaryTwo.eq_def n, if_neg h0, if_pos h2]
        rw [hasTernaryTwo.eq_def n, if_neg h0, if_pos h2]
        decide
      · have hn : 0 < n := by omega
        have hdiv : n / 3 < n := Nat.div_lt_self hn (by decide)
        rw [noTernaryTwo.eq_def n, if_neg h0, if_neg h2]
        rw [hasTernaryTwo.eq_def n, if_neg h0, if_neg h2]
        exact ih (n / 3) hdiv

-- LABEL: RESTATEMENT-of ErdosTernary2.lean L3414 (`hasTernaryTwo_of_digit`): a digit two is the signature.
theorem op114_my28_hasTernaryTwo_of_digit (n : Nat) (q : Nat) (h : n / 3^q % 3 = 2) : hasTernaryTwo n = true := by
  induction q generalizing n with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one] at h
    have hn : n ≠ 0 := by intro hnn; rw [hnn, Nat.zero_mod] at h; exact absurd h (by decide)
    rw [hasTernaryTwo.eq_def n, if_neg hn, if_pos h]
  | succ q ih =>
    have hn : n ≠ 0 := by intro hnn; rw [hnn, Nat.zero_div, Nat.zero_mod] at h; exact absurd h (by decide)
    have hkey : n / 3^(q+1) = (n / 3) / 3^q := by
      rw [show 3^(q+1) = 3 * 3^q from by rw [Nat.pow_succ, Nat.mul_comm], Nat.div_div_eq_div_mul]
    rw [hkey] at h
    have hih : hasTernaryTwo (n / 3) = true := ih (n / 3) h
    by_cases hmod : n % 3 = 2
    · rw [hasTernaryTwo.eq_def n, if_neg hn, if_pos hmod]
    · rw [hasTernaryTwo.eq_def n, if_neg hn, if_neg hmod]; exact hih

/-! ## 2. POSTULATE II (the valuation bound): what it would give, and why it is false -/

-- LABEL: NEW (core arithmetic on the repository's `v2r`, ET L1102): one factor two raises the 2-adic depth by one.
theorem op114_my28_v2r_two_mul (m : Nat) (hm : m ≠ 0) : v2r (2 * m) = 1 + v2r m := by
  rw [v2r.eq_def (2 * m), if_neg (by omega : ¬(2 * m = 0)), if_pos (by omega : (2 * m) % 2 = 0),
    show 2 * m / 2 = m from by omega]

-- LABEL: NEW: `v2r (2^a * c) = a + v2r c` for `c ≠ 0` (the companion of ET L1193 `v2r_two_pow`).
theorem op114_my28_v2r_two_pow_mul (a : Nat) (c : Nat) (hc : c ≠ 0) : v2r (2^a * c) = a + v2r c := by
  induction a with
  | zero => rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | succ a ih =>
    have hnz : 2^a * c ≠ 0 := by
      intro h
      rcases Nat.mul_eq_zero.mp h with h' | h'
      · have hp : 0 < 2^a := Nat.pow_pos (by decide); omega
      · exact hc h'
    have hexp : 2^(a+1) * c = 2 * (2^a * c) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
    rw [hexp, op114_my28_v2r_two_mul _ hnz, ih]
    omega

-- LABEL: NEW: an odd number has 2-adic depth zero.
theorem op114_my28_v2r_odd {c : Nat} (hc : c % 2 = 1) : v2r c = 0 := by
  rw [v2r.eq_def c, if_neg (by omega : ¬(c = 0)), if_neg (by omega : ¬(c % 2 = 0))]

-- LABEL: RESTATEMENT-of ET L1188 (`three_pow_gt_two_pow`) at `n = 2K`: `4^K < 3^(2K-3)` for `K ≥ 5`.
theorem op114_my28_four_pow_size_three (K : Nat) (hK : 5 ≤ K) : 4 ^ K < 3 ^ (2 * K - 3) := by
  have h4 : 4^K = 2^(2*K) := by rw [show (4:Nat) = 2^2 from by decide, ← Nat.pow_mul]
  have hgt := op114_my28_three_pow_gt_two_pow (2*K) (by omega)
  rw [← h4] at hgt
  omega

-- LABEL: RESTATEMENT (ET L1147 × L1188 composed): `ternaryLog3 (4^K) + 3 < 2K` for `K ≥ 5` — the size gap Postulate II needs.
theorem op114_my28_ternaryLog3_four_pow (K : Nat) (hK : 5 ≤ K) : ternaryLog3 (4^K) + 3 < 2 * K := by
  have hlt : ternaryLog3 (4 ^ K) < 2 * K - 3 :=
    op114_my28_ternaryLog3_lt_of_lt_pow (4 ^ K) (2 * K - 3) (Nat.pow_pos (by decide)) (op114_my28_four_pow_size_three K hK)
  omega

-- LABEL: NEW: a quiet power of four with `4^K < 3^(2K-C)` violates the valuation bound with constant `C`.
theorem op114_my28_quiet_four_pow_violates (C K : Nat) (hsize : 4 ^ K < 3 ^ (2 * K - C))
    (hq : noTernaryTwo (4 ^ K) = true) : ¬ my28ValuationBound C := by
  intro hB
  have hpos : 0 < 4 ^ K := Nat.pow_pos (by decide)
  have hv := hB (4 ^ K) ⟨hpos, hq, op114_my28_pow4_mod3 K⟩
  have hv2 : v2r (4 ^ K) = 2 * K := op114_my28_v2r_four_pow K
  have hlt : ternaryLog3 (4 ^ K) < 2 * K - C :=
    op114_my28_ternaryLog3_lt_of_lt_pow (4 ^ K) (2 * K - C) hpos hsize
  omega

-- `4^K0 < 3^(2*K0 - C)`; the size inequality propagates to every `K ≥ K0` (`K0 = 0` is excluded by it).
-- LABEL: NEW (THE CLASS-C THEOREM): a valuation bound with constant `C` proves the target from exponent `K0` on, provided
theorem op114_my28_bound_to_target (C K0 : Nat) (hsize : 4 ^ K0 < 3 ^ (2 * K0 - C)) :
    my28ValuationBound C → ∀ K, K0 ≤ K → hasTernaryTwo (4 ^ K) = true := by
  have hC : C ≤ 2 * K0 := by
    by_cases hc : C ≤ 2 * K0
    · exact hc
    · have h0 : 2 * K0 - C = 0 := by omega
      rw [h0, Nat.pow_zero] at hsize
      have : 0 < 4 ^ K0 := Nat.pow_pos (by decide)
      omega
  intro hB K hK
  have hsizeK : 4 ^ K < 3 ^ (2 * K - C) := by
    induction K with
    | zero =>
      have h0 : K0 = 0 := by omega
      subst h0
      simp at hsize
    | succ K ih =>
      by_cases hle : K0 ≤ K
      · have hprev := ih hle
        have hx : 0 < 3 ^ (2 * K - C) := Nat.pow_pos (by decide)
        have e1 : 4 ^ (K + 1) = 4 * 4 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
        have e2 : 3 ^ (2 * (K + 1) - C) = 9 * 3 ^ (2 * K - C) := by
          have hexp : 2 * (K + 1) - C = (2 * K - C) + 2 := by omega
          rw [hexp, Nat.pow_add, show (3:Nat)^2 = 9 from by decide, Nat.mul_comm]
        rw [e1, e2] <;> omega
      · have h0 : K0 = K + 1 := by omega
        subst h0
        exact hsize
  by_cases hsig : hasTernaryTwo (4 ^ K) = true
  · exact hsig
  · have hf : hasTernaryTwo (4 ^ K) = false := by
      cases hh : hasTernaryTwo (4 ^ K) with
      | true => exact absurd hh hsig
      | false => rfl
    have hq : noTernaryTwo (4 ^ K) = true := (op114_my28_quiet_iff_no_signature (4 ^ K)).mpr hf
    exact absurd hB (op114_my28_quiet_four_pow_violates C K hsizeK hq)

-- LABEL: NEW (ET L856-L859 claims this in prose, unproved there): POSTULATE II IMPLIES THE TARGET.
theorem op114_my28_postulateII_to_target (h : my28PostulateII) : my28Target :=
  op114_my28_bound_to_target 3 5 (op114_my28_four_pow_size_three 5 (by omega)) h

-- LABEL: NEW: the instances `C = 4, 5, 9` (from exponents 6, 7, 13 on); `C = 9` is the largest constant not refuted in §2b.
theorem op114_my28_bound_four_to_target (h : my28ValuationBound 4) : ∀ K, 6 ≤ K → hasTernaryTwo (4 ^ K) = true :=
  op114_my28_bound_to_target 4 6 (by decide) h

-- LABEL: NEW: instance `C = 5`.
theorem op114_my28_bound_five_to_target (h : my28ValuationBound 5) : ∀ K, 7 ≤ K → hasTernaryTwo (4 ^ K) = true :=
  op114_my28_bound_to_target 5 7 (by decide) h

-- LABEL: NEW: instance `C = 9`.
theorem op114_my28_bound_nine_to_target (h : my28ValuationBound 9) : ∀ K, 13 ≤ K → hasTernaryTwo (4 ^ K) = true :=
  op114_my28_bound_to_target 9 13 (by decide) h

-- LABEL: NEW (kernel numerals; SZ1 decided the rows K = 5, 6, 7): the small exponents the larger constants leave over.
theorem op114_my28_exponents_five_to_twelve : ∀ K, 5 ≤ K → K ≤ 12 → hasTernaryTwo (4 ^ K) = true := by
  intro K hK hK12
  have hd : K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 := by omega
  rcases hd with h | h | h | h | h | h | h | h
  · subst h; exact op114_my28_hasTernaryTwo_of_digit (4 ^ 5) 1 (by decide)
  · subst h; exact op114_my28_hasTernaryTwo_of_digit (4 ^ 6) 2 (by decide)
  · subst h; exact op114_my28_hasTernaryTwo_of_digit (4 ^ 7) 2 (by decide)
  · subst h; exact op114_my28_hasTernaryTwo_of_digit (4 ^ 8) 1 (by decide)
  · subst h; exact op114_my28_hasTernaryTwo_of_digit (4 ^ 9) 4 (by decide)
  · subst h; exact op114_my28_hasTernaryTwo_of_digit (4 ^ 10) 7 (by decide)
  · subst h; exact op114_my28_hasTernaryTwo_of_digit (4 ^ 11) 1 (by decide)
  · subst h; exact op114_my28_hasTernaryTwo_of_digit (4 ^ 12) 10 (by decide)


-- LABEL: NEW (kernel evaluation of the verbatim `noTernaryTwo`, monolith idiom ET L753-L760): the counterexample to Postulate II is quiet.
theorem op114_my28_ce1_quiet : noTernaryTwo 711830699769856 = true := by
  rw [noTernaryTwo.eq_def 711830699769856, if_neg (by decide : (711830699769856:Nat) ≠ 0), if_neg (by decide : ¬(711830699769856 % 3 = 2))]
  rw [noTernaryTwo.eq_def 237276899923285, if_neg (by decide : (237276899923285:Nat) ≠ 0), if_neg (by decide : ¬(237276899923285 % 3 = 2))]
  rw [noTernaryTwo.eq_def 79092299974428, if_neg (by decide : (79092299974428:Nat) ≠ 0), if_neg (by decide : ¬(79092299974428 % 3 = 2))]
  rw [noTernaryTwo.eq_def 26364099991476, if_neg (by decide : (26364099991476:Nat) ≠ 0), if_neg (by decide : ¬(26364099991476 % 3 = 2))]
  rw [noTernaryTwo.eq_def 8788033330492, if_neg (by decide : (8788033330492:Nat) ≠ 0), if_neg (by decide : ¬(8788033330492 % 3 = 2))]
  rw [noTernaryTwo.eq_def 2929344443497, if_neg (by decide : (2929344443497:Nat) ≠ 0), if_neg (by decide : ¬(2929344443497 % 3 = 2))]
  rw [noTernaryTwo.eq_def 976448147832, if_neg (by decide : (976448147832:Nat) ≠ 0), if_neg (by decide : ¬(976448147832 % 3 = 2))]
  rw [noTernaryTwo.eq_def 325482715944, if_neg (by decide : (325482715944:Nat) ≠ 0), if_neg (by decide : ¬(325482715944 % 3 = 2))]
  rw [noTernaryTwo.eq_def 108494238648, if_neg (by decide : (108494238648:Nat) ≠ 0), if_neg (by decide : ¬(108494238648 % 3 = 2))]
  rw [noTernaryTwo.eq_def 36164746216, if_neg (by decide : (36164746216:Nat) ≠ 0), if_neg (by decide : ¬(36164746216 % 3 = 2))]
  rw [noTernaryTwo.eq_def 12054915405, if_neg (by decide : (12054915405:Nat) ≠ 0), if_neg (by decide : ¬(12054915405 % 3 = 2))]
  rw [noTernaryTwo.eq_def 4018305135, if_neg (by decide : (4018305135:Nat) ≠ 0), if_neg (by decide : ¬(4018305135 % 3 = 2))]
  rw [noTernaryTwo.eq_def 1339435045, if_neg (by decide : (1339435045:Nat) ≠ 0), if_neg (by decide : ¬(1339435045 % 3 = 2))]
  rw [noTernaryTwo.eq_def 446478348, if_neg (by decide : (446478348:Nat) ≠ 0), if_neg (by decide : ¬(446478348 % 3 = 2))]
  rw [noTernaryTwo.eq_def 148826116, if_neg (by decide : (148826116:Nat) ≠ 0), if_neg (by decide : ¬(148826116 % 3 = 2))]
  rw [noTernaryTwo.eq_def 49608705, if_neg (by decide : (49608705:Nat) ≠ 0), if_neg (by decide : ¬(49608705 % 3 = 2))]
  rw [noTernaryTwo.eq_def 16536235, if_neg (by decide : (16536235:Nat) ≠ 0), if_neg (by decide : ¬(16536235 % 3 = 2))]
  rw [noTernaryTwo.eq_def 5512078, if_neg (by decide : (5512078:Nat) ≠ 0), if_neg (by decide : ¬(5512078 % 3 = 2))]
  rw [noTernaryTwo.eq_def 1837359, if_neg (by decide : (1837359:Nat) ≠ 0), if_neg (by decide : ¬(1837359 % 3 = 2))]
  rw [noTernaryTwo.eq_def 612453, if_neg (by decide : (612453:Nat) ≠ 0), if_neg (by decide : ¬(612453 % 3 = 2))]
  rw [noTernaryTwo.eq_def 204151, if_neg (by decide : (204151:Nat) ≠ 0), if_neg (by decide : ¬(204151 % 3 = 2))]
  rw [noTernaryTwo.eq_def 68050, if_neg (by decide : (68050:Nat) ≠ 0), if_neg (by decide : ¬(68050 % 3 = 2))]
  rw [noTernaryTwo.eq_def 22683, if_neg (by decide : (22683:Nat) ≠ 0), if_neg (by decide : ¬(22683 % 3 = 2))]
  rw [noTernaryTwo.eq_def 7561, if_neg (by decide : (7561:Nat) ≠ 0), if_neg (by decide : ¬(7561 % 3 = 2))]
  rw [noTernaryTwo.eq_def 2520, if_neg (by decide : (2520:Nat) ≠ 0), if_neg (by decide : ¬(2520 % 3 = 2))]
  rw [noTernaryTwo.eq_def 840, if_neg (by decide : (840:Nat) ≠ 0), if_neg (by decide : ¬(840 % 3 = 2))]
  rw [noTernaryTwo.eq_def 280, if_neg (by decide : (280:Nat) ≠ 0), if_neg (by decide : ¬(280 % 3 = 2))]
  rw [noTernaryTwo.eq_def 93, if_neg (by decide : (93:Nat) ≠ 0), if_neg (by decide : ¬(93 % 3 = 2))]
  rw [noTernaryTwo.eq_def 31, if_neg (by decide : (31:Nat) ≠ 0), if_neg (by decide : ¬(31 % 3 = 2))]
  rw [noTernaryTwo.eq_def 10, if_neg (by decide : (10:Nat) ≠ 0), if_neg (by decide : ¬(10 % 3 = 2))]
  rw [noTernaryTwo.eq_def 3, if_neg (by decide : (3:Nat) ≠ 0), if_neg (by decide : ¬(3 % 3 = 2))]
  rw [noTernaryTwo.eq_def 1, if_neg (by decide : (1:Nat) ≠ 0), if_neg (by decide : ¬(1 % 3 = 2))]
  rw [noTernaryTwo.eq_def 0, if_pos rfl]

-- LABEL: NEW (kernel evaluation): the second counterexample (excess 10) is quiet.
theorem op114_my28_ce2_quiet : noTernaryTwo 667799382246031360 = true := by
  rw [noTernaryTwo.eq_def 667799382246031360, if_neg (by decide : (667799382246031360:Nat) ≠ 0), if_neg (by decide : ¬(667799382246031360 % 3 = 2))]
  rw [noTernaryTwo.eq_def 222599794082010453, if_neg (by decide : (222599794082010453:Nat) ≠ 0), if_neg (by decide : ¬(222599794082010453 % 3 = 2))]
  rw [noTernaryTwo.eq_def 74199931360670151, if_neg (by decide : (74199931360670151:Nat) ≠ 0), if_neg (by decide : ¬(74199931360670151 % 3 = 2))]
  rw [noTernaryTwo.eq_def 24733310453556717, if_neg (by decide : (24733310453556717:Nat) ≠ 0), if_neg (by decide : ¬(24733310453556717 % 3 = 2))]
  rw [noTernaryTwo.eq_def 8244436817852239, if_neg (by decide : (8244436817852239:Nat) ≠ 0), if_neg (by decide : ¬(8244436817852239 % 3 = 2))]
  rw [noTernaryTwo.eq_def 2748145605950746, if_neg (by decide : (2748145605950746:Nat) ≠ 0), if_neg (by decide : ¬(2748145605950746 % 3 = 2))]
  rw [noTernaryTwo.eq_def 916048535316915, if_neg (by decide : (916048535316915:Nat) ≠ 0), if_neg (by decide : ¬(916048535316915 % 3 = 2))]
  rw [noTernaryTwo.eq_def 305349511772305, if_neg (by decide : (305349511772305:Nat) ≠ 0), if_neg (by decide : ¬(305349511772305 % 3 = 2))]
  rw [noTernaryTwo.eq_def 101783170590768, if_neg (by decide : (101783170590768:Nat) ≠ 0), if_neg (by decide : ¬(101783170590768 % 3 = 2))]
  rw [noTernaryTwo.eq_def 33927723530256, if_neg (by decide : (33927723530256:Nat) ≠ 0), if_neg (by decide : ¬(33927723530256 % 3 = 2))]
  rw [noTernaryTwo.eq_def 11309241176752, if_neg (by decide : (11309241176752:Nat) ≠ 0), if_neg (by decide : ¬(11309241176752 % 3 = 2))]
  rw [noTernaryTwo.eq_def 3769747058917, if_neg (by decide : (3769747058917:Nat) ≠ 0), if_neg (by decide : ¬(3769747058917 % 3 = 2))]
  rw [noTernaryTwo.eq_def 1256582352972, if_neg (by decide : (1256582352972:Nat) ≠ 0), if_neg (by decide : ¬(1256582352972 % 3 = 2))]
  rw [noTernaryTwo.eq_def 418860784324, if_neg (by decide : (418860784324:Nat) ≠ 0), if_neg (by decide : ¬(418860784324 % 3 = 2))]
  rw [noTernaryTwo.eq_def 139620261441, if_neg (by decide : (139620261441:Nat) ≠ 0), if_neg (by decide : ¬(139620261441 % 3 = 2))]
  rw [noTernaryTwo.eq_def 46540087147, if_neg (by decide : (46540087147:Nat) ≠ 0), if_neg (by decide : ¬(46540087147 % 3 = 2))]
  rw [noTernaryTwo.eq_def 15513362382, if_neg (by decide : (15513362382:Nat) ≠ 0), if_neg (by decide : ¬(15513362382 % 3 = 2))]
  rw [noTernaryTwo.eq_def 5171120794, if_neg (by decide : (5171120794:Nat) ≠ 0), if_neg (by decide : ¬(5171120794 % 3 = 2))]
  rw [noTernaryTwo.eq_def 1723706931, if_neg (by decide : (1723706931:Nat) ≠ 0), if_neg (by decide : ¬(1723706931 % 3 = 2))]
  rw [noTernaryTwo.eq_def 574568977, if_neg (by decide : (574568977:Nat) ≠ 0), if_neg (by decide : ¬(574568977 % 3 = 2))]
  rw [noTernaryTwo.eq_def 191522992, if_neg (by decide : (191522992:Nat) ≠ 0), if_neg (by decide : ¬(191522992 % 3 = 2))]
  rw [noTernaryTwo.eq_def 63840997, if_neg (by decide : (63840997:Nat) ≠ 0), if_neg (by decide : ¬(63840997 % 3 = 2))]
  rw [noTernaryTwo.eq_def 21280332, if_neg (by decide : (21280332:Nat) ≠ 0), if_neg (by decide : ¬(21280332 % 3 = 2))]
  rw [noTernaryTwo.eq_def 7093444, if_neg (by decide : (7093444:Nat) ≠ 0), if_neg (by decide : ¬(7093444 % 3 = 2))]
  rw [noTernaryTwo.eq_def 2364481, if_neg (by decide : (2364481:Nat) ≠ 0), if_neg (by decide : ¬(2364481 % 3 = 2))]
  rw [noTernaryTwo.eq_def 788160, if_neg (by decide : (788160:Nat) ≠ 0), if_neg (by decide : ¬(788160 % 3 = 2))]
  rw [noTernaryTwo.eq_def 262720, if_neg (by decide : (262720:Nat) ≠ 0), if_neg (by decide : ¬(262720 % 3 = 2))]
  rw [noTernaryTwo.eq_def 87573, if_neg (by decide : (87573:Nat) ≠ 0), if_neg (by decide : ¬(87573 % 3 = 2))]
  rw [noTernaryTwo.eq_def 29191, if_neg (by decide : (29191:Nat) ≠ 0), if_neg (by decide : ¬(29191 % 3 = 2))]
  rw [noTernaryTwo.eq_def 9730, if_neg (by decide : (9730:Nat) ≠ 0), if_neg (by decide : ¬(9730 % 3 = 2))]
  rw [noTernaryTwo.eq_def 3243, if_neg (by decide : (3243:Nat) ≠ 0), if_neg (by decide : ¬(3243 % 3 = 2))]
  rw [noTernaryTwo.eq_def 1081, if_neg (by decide : (1081:Nat) ≠ 0), if_neg (by decide : ¬(1081 % 3 = 2))]
  rw [noTernaryTwo.eq_def 360, if_neg (by decide : (360:Nat) ≠ 0), if_neg (by decide : ¬(360 % 3 = 2))]
  rw [noTernaryTwo.eq_def 120, if_neg (by decide : (120:Nat) ≠ 0), if_neg (by decide : ¬(120 % 3 = 2))]
  rw [noTernaryTwo.eq_def 40, if_neg (by decide : (40:Nat) ≠ 0), if_neg (by decide : ¬(40 % 3 = 2))]
  rw [noTernaryTwo.eq_def 13, if_neg (by decide : (13:Nat) ≠ 0), if_neg (by decide : ¬(13 % 3 = 2))]
  rw [noTernaryTwo.eq_def 4, if_neg (by decide : (4:Nat) ≠ 0), if_neg (by decide : ¬(4 % 3 = 2))]
  rw [noTernaryTwo.eq_def 1, if_neg (by decide : (1:Nat) ≠ 0), if_neg (by decide : ¬(1 % 3 = 2))]
  rw [noTernaryTwo.eq_def 0, if_pos rfl]

-- `v2r n = 35` and `ternaryLog3 n ≤ 31` (`n < 3^32`), so `35 ≤ ternaryLog3 n + 3 ≤ 34` is impossible.
-- LABEL: NEW: POSTULATE II IS FALSE.  Counterexample `n = 711830699769856 = 2^35 * 20717 = 10110100101100110101001000110011_3`:
theorem op114_my28_postulateII_false : ¬ my28PostulateII := by
  intro h
  have hv : v2r 711830699769856 = 35 := by
    have he : (711830699769856 : Nat) = 2^35 * 20717 := by decide
    rw [he, op114_my28_v2r_two_pow_mul 35 20717 (by decide), op114_my28_v2r_odd (by decide)]
  have hv9 := h 711830699769856
    ⟨(by decide : 0 < 711830699769856), op114_my28_ce1_quiet, (by decide : (711830699769856 : Nat) % 3 = 1)⟩
  have hlt := op114_my28_ternaryLog3_lt_of_lt_pow 711830699769856 32 (by decide) (by decide)
  omega

-- is itself a counterexample to Postulate II — the exact content of "Postulate II implies the target".
-- LABEL: NEW (module GSTClimbInfiniteFamily `cantorian_no_two` through PA × the monolith lemmas): a Cantorian exponent `K ≥ 5`
theorem op114_my28_cantorian_violates_bound (K : Nat) (hK : 5 ≤ K) (hC : CantorianPower K) : ¬ my28PostulateII :=
  op114_my28_quiet_four_pow_violates 3 K (op114_my28_four_pow_size_three K hK) (cantorian_no_two K hC)

-- LABEL: NEW: Postulate II leaves no Cantorian exponent from five on (SZ1's `¬ CantorianPower` form of the target).
theorem op114_my28_postulateII_no_cantorian (h : my28PostulateII) (K : Nat) (hK : 5 ≤ K) : ¬ CantorianPower K :=
  fun hC => op114_my28_cantorian_violates_bound K hK hC h

-- LABEL: NEW (module PA `op114_pa_exists_digit_two_of_not_cantorian`): Postulate II gives a digit two at a row `p ≥ 1`.
theorem op114_my28_postulateII_digit (h : my28PostulateII) (K : Nat) (hK : 5 ≤ K) : ∃ p, 1 ≤ p ∧ digit3 (4^K) p = 2 :=
  op114_pa_exists_digit_two_of_not_cantorian K (op114_my28_postulateII_no_cantorian h K hK)

-- has `v2r n = 47` and `ternaryLog3 n ≤ 37` (`n < 3^38`): excess `10`.
-- LABEL: NEW: every constant `C ≤ 9` fails too — `n = 667799382246031360 = 2^47 * 4745 = 11110010110101101110101010110010110001_3`
theorem op114_my28_bound_nine_false : ¬ my28ValuationBound 9 := by
  intro h
  have hv : v2r 667799382246031360 = 47 := by
    have he : (667799382246031360 : Nat) = 2^47 * 4745 := by decide
    rw [he, op114_my28_v2r_two_pow_mul 47 4745 (by decide), op114_my28_v2r_odd (by decide)]
  have hv9 := h 667799382246031360
    ⟨(by decide : 0 < 667799382246031360), op114_my28_ce2_quiet, (by decide : (667799382246031360 : Nat) % 3 = 1)⟩
  have hlt := op114_my28_ternaryLog3_lt_of_lt_pow 667799382246031360 38 (by decide) (by decide)
  omega

-- LABEL: NEW: the bound is monotone in its constant.
theorem op114_my28_bound_mono (C C' : Nat) (h : C ≤ C') (hB : my28ValuationBound C) : my28ValuationBound C' :=
  fun n hn => Nat.le_trans (hB n hn) (Nat.add_le_add_left h _)

-- primitive Cantor number by its 3-adic depth plus `C`.
-- LABEL: NEW (THE EXACT NO-GO OF THE VALUATION-BOUND ROUTE, constants ≤ 9): no constant `C ≤ 9` bounds the 2-adic depth of a
theorem op114_my28_no_bound_below_ten (C : Nat) (hC : C ≤ 9) : ¬ my28ValuationBound C := fun hB =>
  op114_my28_bound_nine_false (op114_my28_bound_mono C 9 hC hB)

/-! ## 3. POSTULATE I (the bridge signature): the residue law of the bridge numbers and their congruence classes -/

-- LABEL: NEW (ET L1009 `two_pow_6q_mod9` generalised): `2^Q ≡ 1 [M]` gives `2^(Q*q) ≡ 1 [M]` for `M ≥ 2`.
theorem op114_my28_two_pow_period (M Q q : Nat) (hM : 2 ≤ M) (h1 : 2^Q % M = 1) : 2^(Q * q) % M = 1 := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_eq_of_lt hM]
  | succ q ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, h1, Nat.one_mul]
    exact Nat.mod_eq_of_lt hM

-- LABEL: NEW (ET L1018 `two_pow_j2_mod9_j_mod6_3` generalised — the period law of the 2-world inside the 3-world): if
-- `(j + 2) % Q = S` and `2^Q ≡ 1 [M]`, then `2^(j+2) % M = 2^S % M`.
theorem op114_my28_two_pow_of_class (j Q S M : Nat) (hM : 2 ≤ M) (h1 : 2^Q % M = 1)
    (hj : (j + 2) % Q = S) : 2^(j+2) % M = 2^S % M := by
  have hdiv := Nat.mod_add_div (j + 2) Q
  have hq : j + 2 = Q * ((j + 2) / Q) + S := by
    have e : S + Q * ((j + 2) / Q) = j + 2 := by rw [← hj]; exact hdiv
    omega
  rw [hq, Nat.pow_add, Nat.mul_mod, op114_my28_two_pow_period M Q _ hM h1, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (show 0 < M by omega))]

-- LABEL: RESTATEMENT-of ET L1035 (`three_pow_2j_mod9`) at depth `P`: `3^P ∣ 3^(2^j)` whenever `P ≤ 2^j`.
theorem op114_my28_three_pow_2j_mod (j P : Nat) (hP : P ≤ 2^j) : (3^(2^j)) % 3^P = 0 := by
  have hdiv : 3^P ∣ 3^(2^j) := by
    refine ⟨3^(2^j - P), ?_⟩
    calc 3^(2^j) = 3^((2^j - P) + P) := by congr 1; omega
      _ = 3^(2^j - P) * 3^P := Nat.pow_add 3 (2^j - P) P
      _ = 3^P * 3^(2^j - P) := Nat.mul_comm _ _
  exact Nat.mod_eq_zero_of_dvd hdiv

/-- THE SIGNATURE RESIDUE LAW (NEW).  For `1 ≤ j` and `P ≤ 2^j`: `d j % 3^P` is the unique residue `x < 3^P` with
`2^(j+2) * x ≡ -1 [3^P]`, i.e. `x = c' * (3^P - 1) % 3^P` for any `c'` inverting `c = 2^(j+2) % 3^P`.  So the low `P`
ternary digits of a bridge number are the 3-adic signature `-2^-(j+2)` and depend only on `j` modulo the order of 2. -/
-- LABEL: NEW (the signature residue law; QW3 `op114_qw3_cardinal_identity` × monolith definitions).
theorem op114_my28_bridge_residue (j : Nat) (hj : 1 ≤ j) (P : Nat) (hP : P ≤ 2^j) (c c' : Nat)
    (hc : 2^(j+2) % 3^P = c) (hinv : c' * c % 3^P = 1) : d j % 3^P = c' * (3^P - 1) % 3^P := by
  have hM0 : 0 < 3^P := Nat.pow_pos (by decide)
  have hM1 : 3^P - 1 < 3^P := by omega
  have h0 : (1 + 2^(j+2) * d j) % 3^P = 0 := by
    rw [← op114_qw3_cardinal_identity j hj, op114_my28_three_pow_2j_mod j P hP]
  have h1 : (2^(j+2) * d j) % 3^P = 3^P - 1 := by
    have hlt : (2^(j+2) * d j) % 3^P < 3^P := Nat.mod_lt _ hM0
    have e := Nat.add_mod 1 (2^(j+2) * d j) (3^P)
    rw [Nat.mod_eq_of_lt (show 1 < 3^P by omega)] at e
    by_cases heq : 1 + (2^(j+2) * d j) % 3^P = 3^P
    · omega
    · have hlt2 : 1 + (2^(j+2) * d j) % 3^P < 3^P := by omega
      rw [Nat.mod_eq_of_lt hlt2] at e
      omega
  have hx : (2^(j+2) % 3^P) * (d j % 3^P) % 3^P = 3^P - 1 := by
    exact (Nat.mul_mod (2^(j+2)) (d j) (3^P)).symm.trans h1
  rw [hc] at hx
  obtain ⟨x, hx0⟩ : ∃ x, d j % 3^P = x := ⟨_, rfl⟩
  rw [hx0] at hx
  have hxlt : x < 3^P := by rw [← hx0]; exact Nat.mod_lt _ hM0
  have hcc : (c' * (c * x)) % 3^P = x := by
    calc (c' * (c * x)) % 3^P = ((c' * c) * x) % 3^P := by rw [← Nat.mul_assoc]
      _ = ((c' * c) % 3^P) * (x % 3^P) % 3^P := Nat.mul_mod (c' * c) x (3^P)
      _ = 1 * (x % 3^P) % 3^P := by rw [hinv]
      _ = x := by rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hxlt]
  have hfin : x = c' * (3^P - 1) % 3^P := by
    have e1 : (c' * (c * x)) % 3^P = (c' * (3^P - 1)) % 3^P := by
      calc (c' * (c * x)) % 3^P = (c' % 3^P) * ((c * x) % 3^P) % 3^P := Nat.mul_mod c' (c * x) (3^P)
        _ = (c' % 3^P) * (3^P - 1) % 3^P := by rw [hx]
        _ = (c' % 3^P) * ((3^P - 1) % 3^P) % 3^P := by rw [Nat.mod_eq_of_lt hM1]
        _ = (c' * (3^P - 1)) % 3^P := (Nat.mul_mod c' (3^P - 1) (3^P)).symm
    exact (e1.symm.trans hcc).symm
  rw [hx0]; exact hfin

/-- Generic class lemma (NEW): if the residue `c' * (3^P - 1) % 3^P` has a digit two at position `p < P`, the bridge number
-- carries the signature (PA's prefix-digit law `op114_pa_prefix_digit` transports the digit from `d j % 3^P` to `d j`). -/
-- LABEL: NEW (QW3 cardinal identity × PA prefix digit × ET digit-two extraction).
theorem op114_my28_bridge_sig_of_residue (j : Nat) (hj : 1 ≤ j) (P p : Nat) (hP : P ≤ 2^j) (hp : p < P) (c c' : Nat)
    (hc : 2^(j+2) % 3^P = c) (hinv : c' * c % 3^P = 1)
    (hd : gstDigit (c' * (3^P - 1) % 3^P) p = 2) : hasTernaryTwo (d j) = true := by
  have hres := op114_my28_bridge_residue j hj P hP c c' hc hinv
  have hd2 : gstDigit (d j) p = 2 := by
    rw [← op114_pa_prefix_digit (d j) P p hp, hres]
    exact hd
  exact op114_my28_hasTernaryTwo_of_digit (d j) p hd2

-- LABEL: RESTATEMENT-of ET L977 (`two_pow_2k_mod3`): `2^(2k) ≡ 1 [3]`.
theorem op114_my28_two_pow_2k_mod3 (k : Nat) : (2^(2*k)) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, Nat.pow_add, Nat.mul_mod, ih] <;> decide

-- LABEL: RESTATEMENT-of ET L996 (`bridge_sig_even`), new uniform proof: `j` even, `j ≥ 2` — the signature is the digit 0 of `d j`.
theorem op114_my28_bridge_sig_even (j : Nat) (hj : 2 ≤ j) (heven : j % 2 = 0) : hasTernaryTwo (d j) = true := by
  have hexp : 2^(j+2) % 3 = 1 := by
    have hj2 : j + 2 = 2 * ((j + 2) / 2) := by omega
    rw [hj2]; exact op114_my28_two_pow_2k_mod3 _
  exact op114_my28_bridge_sig_of_residue j (by omega) 1 0 (by have h2 : (2:Nat)^1 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 1 ≤ j by omega); omega) (by decide) 1 1 hexp (by decide) (by decide)

-- LABEL: RESTATEMENT-of ET L1078 (`bridge_sig_j_mod6_3`), new uniform proof: `j ≡ 3 [6]` — the signature is digit 1 of `d j`.
theorem op114_my28_bridge_sig_j_mod6_3 (j : Nat) (hj : 3 ≤ j) (hmod : j % 6 = 3) : hasTernaryTwo (d j) = true := by
  have hexp : 2^(j+2) % 3^2 = 5 :=
    op114_my28_two_pow_of_class j 6 5 (3^2) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)
  exact op114_my28_bridge_sig_of_residue j (by omega) 2 1 (by have h2 : (2:Nat)^2 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 2 ≤ j by omega); omega) (by decide) 5 2 hexp (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 11 [18]`): the signature is digit 2 of `d j` (`d j % 27 = 22 = 211_3`).
theorem op114_my28_bridge_sig_j_mod18_11 (j : Nat) (hmod : j % 18 = 11) : hasTernaryTwo (d j) = true := by
  have hexp : 2^(j+2) % 3^3 = 11 :=
    op114_my28_two_pow_of_class j 18 13 (3^3) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)
  exact op114_my28_bridge_sig_of_residue j (by omega) 3 2 (by have h2 : (2:Nat)^3 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 3 ≤ j by omega); omega) (by decide) 11 5 hexp (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 13 [18]`): the signature is digit 2 of `d j` (`d j % 27 = 19 = 201_3`).
theorem op114_my28_bridge_sig_j_mod18_13 (j : Nat) (hmod : j % 18 = 13) : hasTernaryTwo (d j) = true := by
  have hexp : 2^(j+2) % 3^3 = 17 :=
    op114_my28_two_pow_of_class j 18 15 (3^3) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)
  have h2 : (2:Nat)^3 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 3 ≤ j by omega)
  exact op114_my28_bridge_sig_of_residue j (by omega) 3 2 (by omega) (by decide) 17 8 hexp (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASSES `j ≡ 19, 35, 41, 43 [54]`): the signature is digit 3 of `d j`.
theorem op114_my28_bridge_sig_j_mod54_19 (j : Nat) (hmod : j % 54 = 19) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 4 3 (by have h2 : (2:Nat)^2 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 2 ≤ j by omega); omega) (by decide) 62 17 (op114_my28_two_pow_of_class j 54 21 (3^4) (by decide) (by decide) (by omega)) (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 35 [54]`).
theorem op114_my28_bridge_sig_j_mod54_35 (j : Nat) (hmod : j % 54 = 35) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 4 3 (by have h2 : (2:Nat)^2 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 2 ≤ j by omega); omega) (by decide) 29 14 (op114_my28_two_pow_of_class j 54 37 (3^4) (by decide) (by decide) (by omega)) (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 41 [54]`).
theorem op114_my28_bridge_sig_j_mod54_41 (j : Nat) (hmod : j % 54 = 41) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 4 3 (by have h2 : (2:Nat)^2 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 2 ≤ j by omega); omega) (by decide) 74 23 (op114_my28_two_pow_of_class j 54 43 (3^4) (by decide) (by decide) (by omega)) (by decide) (by decide)

-- LABEL: NEW (POSTULATE I, NEW CLASS `j ≡ 43 [54]`).
theorem op114_my28_bridge_sig_j_mod54_43 (j : Nat) (hmod : j % 54 = 43) : hasTernaryTwo (d j) = true :=
  op114_my28_bridge_sig_of_residue j (by omega) 4 3 (by have h2 : (2:Nat)^2 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 2 ≤ j by omega); omega) (by decide) 53 26 (op114_my28_two_pow_of_class j 54 45 (3^4) (by decide) (by decide) (by omega)) (by decide) (by decide)

-- LABEL: NEW (the two classes the monolith leaves open have NO signature in digits 0 and 1): `j ≡ 1 [6]` gives `d j % 9 = 1 = 01_3`.
theorem op114_my28_bridge_low_j_mod6_1 (j : Nat) (hmod : j % 6 = 1) : d j % 3^2 = 1 := by
  have hexp : 2^(j+2) % 3^2 = 8 := op114_my28_two_pow_of_class j 6 3 (3^2) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)
  have h := op114_my28_bridge_residue j (by omega) 2 (by have h2 : (2:Nat)^1 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 1 ≤ j by omega); omega) 8 8 hexp (by decide)
  rw [show (8 : Nat) * (3^2 - 1) % 3^2 = 1 from by decide] at h
  exact h

-- LABEL: NEW: `j ≡ 5 [6]` gives `d j % 9 = 4 = 11_3`.
theorem op114_my28_bridge_low_j_mod6_5 (j : Nat) (hmod : j % 6 = 5) : d j % 3^2 = 4 := by
  have hexp : 2^(j+2) % 3^2 = 2 := op114_my28_two_pow_of_class j 6 1 (3^2) (by decide) (by decide) (by rw [Nat.add_mod, hmod] <;> decide)
  have h := op114_my28_bridge_residue j (by omega) 2 (by have h2 : (2:Nat)^2 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 2 ≤ j by omega); omega) 2 5 hexp (by decide)
  rw [show (5 : Nat) * (3^2 - 1) % 3^2 = 4 from by decide] at h
  exact h

/-! ## 4. COMBINE (Postulate II against the bridge numbers), the exact reductions of Postulate I, the ledger -/

-- LABEL: RESTATEMENT-of ET L896 (`sq_sub_one`) in the form `A * A - 1 = (A - 1) * (A + 1)`, proof copied.
theorem op114_my28_sq_sub_one (a : Nat) (ha : 1 ≤ a) : a * a - 1 = (a - 1) * (a + 1) := by
  have hkey : a * a = (a - 1) * a + a := by
    have h1 : ((a - 1) + 1) * a = (a - 1) * a + 1 * a := Nat.add_mul (a-1) 1 a
    rw [Nat.one_mul] at h1
    have h2 : (a - 1) + 1 = a := by omega
    rw [h2] at h1
    exact h1
  have hrhs : (a - 1) * (a + 1) = (a - 1) * a + (a - 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hkey, hrhs]
  omega

-- LABEL: NEW (module QW3 `op114_qw3_cardinal_identity` × ET L896): THE TOWER LAW OF THE BRIDGE NUMBERS —
-- `d (j+1) = d j * (2^(j+1) * d j + 1)` for `j ≥ 1`, the 2-adic dual of the cascade cubic of the `c` tower (ET L88).
theorem op114_my28_bridge_tower (j : Nat) (hj : 1 ≤ j) : d (j + 1) = d j * (2^(j+1) * d j + 1) := by
  have hA : 3^(2^j) = 1 + 2^(j+2) * d j := op114_qw3_cardinal_identity j hj
  have hA' : 3^(2^(j+1)) = 1 + 2^((j+1)+2) * d (j+1) := op114_qw3_cardinal_identity (j+1) (by omega)
  have h1 : 2^(j+1) = 2^j + 2^j := by have := Nat.pow_succ 2 j; rw [Nat.mul_comm] at this; omega
  have hsq : 3^(2^(j+1)) = 3^(2^j) * 3^(2^j) := by rw [h1, Nat.pow_add]
  have hA1 : 1 ≤ 3^(2^j) := Nat.pow_pos (by decide)
  have hfac : 3^(2^(j+1)) - 1 = (3^(2^j) - 1) * (3^(2^j) + 1) := by
    rw [hsq]; exact op114_my28_sq_sub_one _ hA1
  have hAm1 : 3^(2^j) - 1 = 2^(j+2) * d j := by omega
  have hp : 2^(j+2) = 2 * 2^(j+1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hAp1 : 3^(2^j) + 1 = 2 * (2^(j+1) * d j + 1) := by
    calc 3^(2^j) + 1 = (1 + 2^(j+2) * d j) + 1 := by rw [hA]
      _ = (1 + (2 * 2^(j+1)) * d j) + 1 := by rw [hp]
      _ = (1 + 2 * (2^(j+1) * d j)) + 1 := by rw [Nat.mul_assoc]
      _ = 2 * (2^(j+1) * d j + 1) := by omega
  have hkey : (3^(2^j) - 1) * (3^(2^j) + 1) = 2^((j+2)+1) * (d j * (2^(j+1) * d j + 1)) := by
    calc (3^(2^j) - 1) * (3^(2^j) + 1) = (2^(j+2) * d j) * (2 * (2^(j+1) * d j + 1)) := by rw [hAm1, hAp1]
      _ = (2^(j+2) * 2) * (d j * (2^(j+1) * d j + 1)) := Nat.mul_mul_mul_comm _ _ _ _
      _ = 2^((j+2)+1) * (d j * (2^(j+1) * d j + 1)) := by rw [Nat.pow_succ 2 (j+2)]
  have he : 2^((j+1)+2) = 2^((j+2)+1) := by rw [show (j+1)+2 = (j+2)+1 from by omega]
  have hA'1 : 3^(2^(j+1)) - 1 = 2^((j+2)+1) * d (j+1) := by
    rw [he] at hA'; omega
  have hfin : 2^((j+2)+1) * d (j+1) = 2^((j+2)+1) * (d j * (2^(j+1) * d j + 1)) := by
    rw [← hA'1, hfac, hkey]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hfin

-- LABEL: NEW (COMBINE — the exact no-go): every bridge number `d j` (`j ≥ 1`) is ODD: its 2-adic depth is 0, so EVERY
-- valuation bound — Postulate II, or any other constant, even `C = 0` — is trivially true on the bridge numbers.
-- Postulate II has no consequence for Postulate I.
theorem op114_my28_bridge_odd : ∀ j, 1 ≤ j → d j % 2 = 1 := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro hj
    by_cases h0 : j = 0
    · subst h0; decide
    · have hpre := ih (by omega)
      have hp : 2^(j+1) % 2 = 0 := by rw [Nat.pow_succ]; exact Nat.mul_mod_left _ _
      have hx : (2^(j+1) * d j) % 2 = 0 := by rw [Nat.mul_mod, hp, Nat.zero_mul] <;> try (rw [Nat.zero_mod])
      have hodd : (2^(j+1) * d j + 1) % 2 = 1 := by rw [Nat.add_mod, hx] <;> decide
      rw [op114_my28_bridge_tower j (by omega), Nat.mul_mod, hpre, hodd] <;> try decide

-- LABEL: NEW: the 2-adic depth of a bridge number is zero.
theorem op114_my28_bridge_v2r (j : Nat) (hj : 1 ≤ j) : v2r (d j) = 0 := op114_my28_v2r_odd (op114_my28_bridge_odd j hj)

-- LABEL: NEW: the valuation bound with ANY constant is trivially true on every primitive Cantor bridge number.
theorem op114_my28_bound_vacuous_on_bridge (C : Nat) (j : Nat) (hj : 1 ≤ j) :
    my28PrimitiveCantor (d j) → v2r (d j) ≤ ternaryLog3 (d j) + C := by
  intro _
  rw [op114_my28_bridge_v2r j hj] <;> exact Nat.zero_le _

-- LABEL: NEW (the exact reduction of Postulate I): it holds iff the bridge numbers of ODD `j ≥ 3` carry the signature.
theorem op114_my28_postulateI_iff_odd : my28PostulateI ↔ ∀ j, 3 ≤ j → j % 2 = 1 → hasTernaryTwo (d j) = true := by
  constructor
  · intro h j hj _; exact h j (show my28CrossesBridge j from (show 2 ≤ j from by omega))
  · intro h j hj
    have hj2 : 2 ≤ j := hj
    by_cases he : j % 2 = 0
    · exact op114_my28_bridge_sig_even j hj2 he
    · exact h j (by omega) (by omega)

-- LABEL: NEW (THE OPEN CLASSES OF POSTULATE I, EXACTLY): Postulate I holds iff the bridge numbers with `j ≥ 2` and
-- `j % 18 ∈ {1, 5, 7, 17}` carry the signature; all other classes are proved (even `j`; `j ≡ 3 [6]`; `j ≡ 11, 13 [18]`;
-- `j ≡ 19, 35, 41, 43 [54]`).
theorem op114_my28_postulateI_iff_open_classes :
    my28PostulateI ↔ ∀ j, 2 ≤ j → (j % 18 = 1 ∨ j % 18 = 5 ∨ j % 18 = 7 ∨ j % 18 = 17) → hasTernaryTwo (d j) = true := by
  constructor
  · intro h j hj _; exact h j hj
  · intro h j hj
    have hj2 : 2 ≤ j := hj
    by_cases he : j % 2 = 0
    · exact op114_my28_bridge_sig_even j hj2 he
    by_cases h3 : j % 6 = 3
    · exact op114_my28_bridge_sig_j_mod6_3 j (by omega) h3
    by_cases h11 : j % 18 = 11
    · exact op114_my28_bridge_sig_j_mod18_11 j h11
    by_cases h13 : j % 18 = 13
    · exact op114_my28_bridge_sig_j_mod18_13 j h13
    · apply h j hj
      have he2 : j % 2 = (j % 18) % 2 := by
        rw [show (18:Nat) = 2 * 9 from by decide]
        exact (Nat.mod_mod_of_dvd j (Nat.dvd_mul_right 2 9)).symm
      have he6 : j % 6 = (j % 18) % 6 := by
        rw [show (18:Nat) = 6 * 3 from by decide]
        exact (Nat.mod_mod_of_dvd j (Nat.dvd_mul_right 6 3)).symm
      omega

/-! ### The exponent classes (the brief's reading of "crosses the bridge" as a class of `K`): the `K ≡ 2 [3]` classes -/

-- LABEL: RESTATEMENT-of the state of record (SEAT-COMMON §2 "K = 3m+2 is dead unconditionally"): `4^(3m+2) ≡ 7 = 21_3 [9]`.
theorem op114_my28_four_pow_mod9 (m : Nat) : 4^(3*m+2) % 3^2 = 7 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : 3 * (m + 1) + 2 = (3 * m + 2) + 3 := by omega
    rw [h, Nat.pow_add, Nat.mul_mod, ih, show (4:Nat)^3 % 3^2 = 1 from by decide] <;> decide

-- LABEL: RESTATEMENT (ET L1018 pattern × PA prefix digit): every `4^(3m+2)` carries the signature at digit 1.
theorem op114_my28_sig_K_2_mod3 (m : Nat) : hasTernaryTwo (4^(3*m+2)) = true := by
  have hd : gstDigit (4^(3*m+2)) 1 = 2 := by
    rw [← op114_pa_prefix_digit (4^(3*m+2)) 2 1 (by decide), op114_my28_four_pow_mod9 m]; decide
  exact op114_my28_hasTernaryTwo_of_digit (4^(3*m+2)) 1 hd

-- LABEL: NEW (the target on the named subset `K ≡ 2 [3]` is unconditional): the target is equivalent to the target on
-- the classes `K ≡ 0, 1 [3]` (SZ1's sheet-zero / charted pieces live there).
theorem op114_my28_target_iff_K_not_2_mod3 :
    my28Target ↔ ∀ K, 5 ≤ K → K % 3 ≠ 2 → hasTernaryTwo (4 ^ K) = true := by
  constructor
  · intro h K hK _; exact h K hK
  · intro h K hK
    by_cases h2 : K % 3 = 2
    · have hm : K = 3 * ((K - 2) / 3) + 2 := by omega
      rw [hm]; exact op114_my28_sig_K_2_mod3 _
    · exact h K hK h2

/-! ### The ledger -/

-- LABEL: NEW (THE LEDGER OF THE CARDINAL WORLDS POSTULATES, modules PA / GSTClimbInfiniteFamily × monolith):
-- (1) Postulate II implies the target and leaves no Cantorian exponent from five on; (2) Postulate II is FALSE; (3) no
-- constant `C ≤ 9` gives a valuation bound; (4) the bridge numbers are odd, so the valuation bound is vacuous on them.
theorem op114_my28_ledger : (my28PostulateII → my28Target) ∧ (my28PostulateII → ∀ K, 5 ≤ K → ¬ CantorianPower K) ∧
    ¬ my28PostulateII ∧ (∀ C, C ≤ 9 → ¬ my28ValuationBound C) ∧
    (∀ C j, 1 ≤ j → my28PrimitiveCantor (d j) → v2r (d j) ≤ ternaryLog3 (d j) + C) :=
  ⟨op114_my28_postulateII_to_target, op114_my28_postulateII_no_cantorian, op114_my28_postulateII_false,
    op114_my28_no_bound_below_ten, op114_my28_bound_vacuous_on_bridge⟩

#print axioms op114_my28_v2r_two_pow
#print axioms op114_my28_v2r_four_pow
#print axioms op114_my28_ternaryLog3_lt_of_lt_pow
#print axioms op114_my28_three_pow_gt
#print axioms op114_my28_three_pow_gt_two_pow
#print axioms op114_my28_pow4_mod3
#print axioms op114_my28_quiet_iff_no_signature
#print axioms op114_my28_hasTernaryTwo_of_digit
#print axioms op114_my28_v2r_two_mul
#print axioms op114_my28_v2r_two_pow_mul
#print axioms op114_my28_v2r_odd
#print axioms op114_my28_four_pow_size_three
#print axioms op114_my28_ternaryLog3_four_pow
#print axioms op114_my28_quiet_four_pow_violates
#print axioms op114_my28_bound_to_target
#print axioms op114_my28_postulateII_to_target
#print axioms op114_my28_bound_four_to_target
#print axioms op114_my28_bound_five_to_target
#print axioms op114_my28_bound_nine_to_target
#print axioms op114_my28_exponents_five_to_twelve
#print axioms op114_my28_ce1_quiet
#print axioms op114_my28_ce2_quiet
#print axioms op114_my28_postulateII_false
#print axioms op114_my28_cantorian_violates_bound
#print axioms op114_my28_postulateII_no_cantorian
#print axioms op114_my28_postulateII_digit
#print axioms op114_my28_bound_nine_false
#print axioms op114_my28_bound_mono
#print axioms op114_my28_no_bound_below_ten
#print axioms op114_my28_two_pow_period
#print axioms op114_my28_two_pow_of_class
#print axioms op114_my28_three_pow_2j_mod
#print axioms op114_my28_bridge_residue
#print axioms op114_my28_bridge_sig_of_residue
#print axioms op114_my28_two_pow_2k_mod3
#print axioms op114_my28_bridge_sig_even
#print axioms op114_my28_bridge_sig_j_mod6_3
#print axioms op114_my28_bridge_sig_j_mod18_11
#print axioms op114_my28_bridge_sig_j_mod18_13
#print axioms op114_my28_bridge_sig_j_mod54_19
#print axioms op114_my28_bridge_sig_j_mod54_35
#print axioms op114_my28_bridge_sig_j_mod54_41
#print axioms op114_my28_bridge_sig_j_mod54_43
#print axioms op114_my28_bridge_low_j_mod6_1
#print axioms op114_my28_bridge_low_j_mod6_5
#print axioms op114_my28_sq_sub_one
#print axioms op114_my28_bridge_tower
#print axioms op114_my28_bridge_odd
#print axioms op114_my28_bridge_v2r
#print axioms op114_my28_bound_vacuous_on_bridge
#print axioms op114_my28_postulateI_iff_odd
#print axioms op114_my28_postulateI_iff_open_classes
#print axioms op114_my28_four_pow_mod9
#print axioms op114_my28_sig_K_2_mod3
#print axioms op114_my28_target_iff_K_not_2_mod3
#print axioms op114_my28_ledger
