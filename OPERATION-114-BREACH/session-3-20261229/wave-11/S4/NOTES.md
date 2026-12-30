# S4 notes — exact ingredient statements (copied from the clone, branch astra/operation-114-session3)

## Definitions
- ErdosTernary2.lean L8993  `def gstDigitS (R p : Nat) : Nat := R / 3^p % 3`
- ErdosTernary2.lean L5102  `def gstNavigationConstant (s b : Nat) : Nat := 4^(3^s * b) / 3^(s+1)`
- ErdosTernary2.lean L255   `def c : Nat → Nat` (c 0 = 7, c 1 = 7, c (j+2) = c (j+1) + 3^(j+2) (c (j+1))^2 + 3^(2(j+1)+1) (c (j+1))^3)
- GSTCanonicalSevenAxisBridge.lean L22  `def digit3 (R p : Nat) : Nat := R / 3^p % 3`  (same function as gstDigitS)

## Odometer block (monolith tail, GSTExponentLiftScratch)
- L12387 `theorem gst_pow4_mod3_oneS (m : Nat) : 4^m % 3 = 1`
- L12393 `theorem gst_pow4_exponent_lift_one_digitS (p m c : Nat) (hA : 4^(3^p) = 1 + 3^(p+1)*c) (hc : c % 3 = 1) :
      gstDigitS (4^(m + 3^p)) (p+1) = (gstDigitS (4^m) (p+1) + 1) % 3`
- L12415 `theorem gst_pow4_exponent_lift_two_digitS (p m c : Nat) (hA) (hc) :
      gstDigitS (4^(m + 2*3^p)) (p+1) = (gstDigitS (4^m) (p+1) + 2) % 3`
- L12432 `theorem gst_pow4_exponent_trit_lift_digitS (p m c a : Nat) (ha : a < 3) (hA : 4^(3^p) = 1 + 3^(p+1)*c) (hc : c % 3 = 1) :
      gstDigitS (4^(m + a*3^p)) (p+1) = (gstDigitS (4^m) (p+1) + a) % 3`
  (same text as ker07-snapshot/branches/02_sol_ancient__run264-atomic-final/GSTExponentLiftScratch.lean L79 and root GSTExponentLiftScratch.lean L79;
   the hypotheses hA, hc are NEVER discharged anywhere in the repository: grep shows no other use of the three names)

## The LTE block at every level (monolith head)
- L371 `theorem lte_identity (j : Nat) (hj : 1 ≤ j) : 4^(3^j) = 1 + 3^(j+1) * c j`
- L435 `theorem c_mod3 (j : Nat) (hj : 1 ≤ j) : c j % 3 = 1`
  (level 0 is not covered: c 0 = 7; the level-0 witness is c = 1: 4^(3^0) = 4 = 1 + 3*1.)

## Navigation cut block (monolith tail, CanonicalOriginCutIntersectionScratch)
- L10979 `theorem gst_canonical_origin_cut_carryS (s a k m : Nat) (hs : 1 ≤ s) :
      gstCarryS (gstNavigationConstant s (a + 3^k*m)) k = gstCarryS (gstNavigationConstant s a) k`
- L11017 `theorem gst_navigation_constant_mod3_allS (s m : Nat) (hs : 1 ≤ s) : gstNavigationConstant s m % 3 = m % 3`
- L11037 `theorem gst_canonical_origin_cut_digitS (s a k m : Nat) (hs : 1 ≤ s) :
      gstDigitS (gstNavigationConstant s (a + 3^k*m)) k = (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3`
- L11065 `theorem gst_canonical_origin_cut_witnessS (s a k m : Nat) (hs : 1 ≤ s)
      (hcarry : gstCarryS (gstNavigationConstant s a) k = 0 ∨ gstCarryS (gstNavigationConstant s a) k = 3)
      (hdigit : (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3 = 2) :
      GSTNavigationWitness (gstNavigationConstant s (a + 3^k*m))`
- L11096 `theorem gst_canonical_bad_forbids_cut_shiftS (s a k m : Nat) (hs : 1 ≤ s) (hno : ¬ GSTNavigationWitness (gstNavigationConstant s (a + 3^k*m)))
      (hcarry : ...) : (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3 ≠ 2`

## Blade wave (root file + entry face)
- GSTBladeWave.lean L252 `theorem wave_digit_periodic (a n core t : Nat) :
      digit3 (4^(3^a * (core + 3^n * t))) (a + n) = digit3 (4^(3^a * core)) (a + n)`
- GSTBladeWave.lean L223 `theorem wave_mod (a n core t : Nat) : 4^(3^a * (core + 3^n * t)) % 3^(a+n+1) = 4^(3^a * core) % 3^(a+n+1)`
- Main.lean L81-92 `theorem the_blade_wave_wire`: four conjuncts; L86-88 is the fourth = wave_digit_periodic.
  Main.lean imports ErdosTernary2 + 11 root files; it is the root of lean_exe "erdosternary2", so `import Main` is NOT used here;
  `import GSTBladeWave` (a root of lean_lib GSTLocalClosure) gives the same theorem.

## Reading
Nav(s,b) = 4^(3^s b) / 3^(s+1), so digit_k(Nav(s,b)) = digit_{s+1+k}(4^(3^s b))  [bridge, definitional].
L11037 reads: digit_{s+k+1}(4^(3^s (a + 3^k m))) = (digit_{s+k+1}(4^(3^s a)) + m%3) % 3.
3^s (a + 3^k m) = 3^s a + 3^(s+k) m = [3^s a + 3^(s+k+1)(m/3)] + (m%3) 3^(s+k) =: M + (m%3) 3^(s+k), with p := s+k.
L12432 at level p with base M: digit_{p+1}(4^(M + (m%3) 3^p)) = (digit_{p+1}(4^M) + m%3) % 3.
wave_digit_periodic (a:=s, n:=k+1): digit_{s+k+1}(4^M) = digit_{s+k+1}(4^(3^s a)).
=> L11037 is L12432 + L88 read one row higher.  The odometer is unconditional (lte_identity/c_mod3 for p>=1, c=1 at p=0).

## Exact-integer evidence (evidence.py, python3 -I)
odometer law: 4920 checks, 0 failures (p in 0..40, random m < 3^42, a<3)
same-law identity: 1260 triples (s in 1..6, k in 0..6, a<81, m<2187): 0 failures (exponent identity, digit identity, shift)
blade-wave rows 2,3,4 for m<3000: 0 failures
