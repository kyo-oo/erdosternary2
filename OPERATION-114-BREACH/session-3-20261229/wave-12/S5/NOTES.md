# S5 notes — ingredient statements (exact text copied from the repository clone)

Line numbers are lines of the clone. Root namespace unless a namespace is written.

## Monolith ErdosTernary2.lean
- L148    `def noTernaryTwo (n : Nat) : Bool := if n = 0 then true else if n % 3 = 2 then false else noTernaryTwo (n / 3)`
- L8993   `def gstDigitS (R p : Nat) : Nat := R / 3^p % 3`
- L8997   `def gstAffineMulCarryS (A z T p : Nat) : Nat := ...`
- L9318   `def GSTBadPairS (C d : Nat) : Prop := ...`
- L9322   `theorem gst_bad_trace_forbids_22S ...`
- L9042   `theorem gst_seeded_affine_digit_shiftS (X q j : Nat) : gstDigitS X (q+j) = gstDigitS (X / 3^q) j`
- L12247  `def gstPrefixedModulusS (B q : Nat) : Nat := B * 3^q`
- L12250  `theorem gst_prefixed_residue_exactS (P B H E q : Nat) (hB : 1 ≤ B) (hP : P < B) (hE : E = P + B*H) :
            E % gstPrefixedModulusS B q = P + B*(H % 3^q)`
- L12278  `theorem gst_prefixed_residue_stepS (P B H q : Nat) :
            P + B*(H % 3^(q+1)) = (P + B*(H % 3^q)) + gstPrefixedModulusS B q * gstDigitS H q`
- L12288  `theorem gst_prefixed_digit_two_iff_residue_jumpS (P B H E q : Nat) (hB : 1 ≤ B) (hP : P < B) (hE : E = P + B*H) :
            gstDigitS H q = 2 ↔ E % gstPrefixedModulusS B (q+1) = E % gstPrefixedModulusS B q + 2 * gstPrefixedModulusS B q`
- L12321  `theorem gst_prefixed_common_two_iff_double_residue_jumpS ...` (not used)
- L12669  `def GSTNo22S (X : Nat) : Prop := ∀ j, ¬ (gstDigitS X j = 2 ∧ gstDigitS X (j+1) = 2)`
- L12673  `theorem gst_no22_of_seeded_badS (D X : Nat) (hD : D < 4)
            (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j)) : GSTNo22S X`
- L12682  `theorem gst_no22_div_three_powS (X q : Nat) (hno : GSTNo22S X) : GSTNo22S (X / 3^q)`
- L12734  `theorem gst_no22_nine_power_boundS (X m : Nat) (hX : X < 9^m) (hno : GSTNo22S X) : 8 * X ≤ 7 * (9^m - 1)`

## GSTWorldtraceArithmetic.lean  (namespace GSTWorldtraceArithmetic; imports Mathlib, GSTTowerFire, GSTTheActConstruction, GSTFourPowerDirectResidue)
- L88     `theorem one_add_pow_three_term (x j : Nat) : ∃ R : Nat, (1+x)^j = 1 + j*x + Nat.choose j 2 * x * x + x*x*x*R`
- L156    `theorem wt_rebase (m : Nat) : 4^(1+3*m) = 4 * 64^m`
- L163    `theorem wt_quad_mod729 (m : Nat) : 4^(1+3*m) ≡ 4 + 252*m + 15876*Nat.choose m 2 [MOD 729]`
- L229    `theorem wt_row_five_read (m : Nat) : digit3 (4^(1+3*m)) 5 = digit3 (4 + 252*m + 15876*Nat.choose m 2) 5`
- L301    `theorem dust_fire_row_seven (K : Nat) (h : ...) : digit3 (4^K) 7 = 2`
- L415    `theorem no22_of_cascade_six (K : Nat) (h : ...) : noTernaryTwo (4^K) = false := no22_of_digit_two K 7 (dust_fire_row_seven K h)`
- L671    `theorem pair_read_formula (T u j : Nat) (hj : 1 ≤ j) (hT : 4^T < 3^(j+2)) :
            digit3 (4^(T + 3^(j+1)*u)) (j+4) = digit3 (4^T * u * GSTTowerFire.c (j+1)) 2`
- L761    `theorem no22_of_pair_read (u j : Nat) (hj : 4 ≤ j) (hu : u = 1 ∨ u = 4 ∨ u = 7) :
            noTernaryTwo (4^(4 + 3^(j+1)*u)) = false := no22_of_digit_two _ (j+4) (pair_read_fire u j hj hu)`
- L782    `theorem digit3_row_two_of_residue (x : Nat) (hx : 18 ≤ x % 27) : digit3 x 2 = 2`
- L792    `theorem pair_residue_mod27 (T u j : Nat) (hj : 2 ≤ j) : (4^T * u * GSTTowerFire.c (j+1)) % 27 = (4^T * u * 16) % 27`
- L810    `theorem pair_read_fire_general (T u j : Nat) (hj : 4 ≤ j) (hT : 4^T < 3^(j+2))
            (hkill : 18 ≤ (4^T * u * 16) % 27) : digit3 (4^(T + 3^(j+1)*u)) (j+4) = 2`
- L821    `theorem no22_of_pair_read_general (T u j : Nat) (hj : 4 ≤ j) (hT : 4^T < 3^(j+2))
            (hkill : 18 ≤ (4^T * u * 16) % 27) : noTernaryTwo (4^(T + 3^(j+1)*u)) = false`
- L1010   `theorem four_pow_mod9 (r : Nat) : (4:Nat)^r % 9 = 4^(r % 3) % 9`

## GSTTowerFire.lean (namespace GSTTowerFire)
- L50  `def c (n : Nat) : Nat := (4^(3^n) - 1) / 3^(n+1)`
- L55  `theorem four_pow_three_pow_eq (n : Nat) : 4^(3^n) = 1 + 3^(n+1) * c n`
- L143 `theorem c_mod81 (n : Nat) (hn : 3 ≤ n) : c n % 81 = 16`

## Other root files
- GSTFourPowerDirectResidue.lean L77 `theorem digit3_eq_of_mod_next (R S p : Nat) (hmod : R % 3^(p+1) = S % 3^(p+1)) : digit3 R p = digit3 S p`
- GSTClimbInfiniteFamily.lean L356 `theorem no22_of_digit_two (K p : Nat) (h : digit3 (4^K) p = 2) : noTernaryTwo (4^K) = false`
- GSTCanonicalSevenAxisBridge.lean L22 `def digit3 (R p : Nat) : Nat := R / 3^p % 3`
- Main.lean L171 `theorem the_worldtrace_wire : ... := ⟨wt_quad_mod729, wt_row_five_read, wt_row_seven_read, wt_quad_fire_demo, cantorian_dust_mod_2187⟩`

## Corrections to the maps (exact-integer checks, verify_abc.py)
- Map M5 law 4: the evidence script (lean-map/M5/evidence.py item 3) checks `P % 3^6 - P % 3^5 == 2*3^5`
  for P = 4+252m+15876C(m,2), i.e. digit5(P) — the trivial B = 1 chart of the polynomial, not a jump mod 252*3^q.
  The residue tower of E = 4^(1+3m) mod 252*3^q jumps by digit_q(H)*252*3^q with H = (64^m-1)/63 (VERIFIED, m<300, q<8).
  The power's own rows: digit_{q+2}(E) = digit_q(H) exactly for q <= 2 (rows 2,3,4); from row 5 on the reading carries
  (digit_{q+2}(E) = (digit_q(H) + floor(28*(H mod 3^q)/3^q)) mod 3).  Counterexample m = 2: digit_3(H) = 2, digit_5(E) = 1.
- Map M3 law D.1: `four_pow_mod9` (mod 9) is not enough for the kill zone: 4^T mod 27 in {4,13,22} gives kill residues
  {10,19,1}.  What is needed is the mod-27 period 4^9 = 1 mod 27, which is GSTTowerFire.four_pow_three_pow_eq 2.
