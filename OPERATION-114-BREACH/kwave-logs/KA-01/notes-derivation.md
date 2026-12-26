# KA-01 — Theorem A derivation notes (hand derivation, pre-machine)

Notation: d_p(X) := (X // 3^p) % 3 (little-endian ternary digit, d_0 = units).
Quiet(X, t) := digits 0..t-1 of X all in {0,1}. S1_t := {r mod 3^t : 3-|r, Quiet(4r^3, t)}; S0_t same with r^3.
Children of a level-t residue r: r_j = r + j*3^t, j in {0,1,2} (the three lifts to level t+1).

## Lemma 1 (exact binomial lift, F1)
delta = j*3^t. 4(r+delta)^3 = 4r^3 + 12 r^2 delta + 12 r delta^2 + 4 delta^3
                         = 4r^3 + 4 r^2 j 3^{t+1} + 4 r j^2 3^{2t+1} + 4 j^3 3^{3t}.
Error term E := 4 r j^2 3^{2t+1} + 4 j^3 3^{3t}.
  2t+1 >= t+2  <=>  t >= 1   (t=1: 3 = 3, ZERO slack — valuation exactly t+2 for generic r,j)
  3t   >= t+2  <=>  t >= 1   (t=1: 3 = 3, ZERO slack)
=> for t >= 1:  3^{t+2} | E, hence
   (I)   4 r_j^3 = 4 r^3 + 4 r^2 j 3^{t+1}   (mod 3^{t+2})
   (II)  4 r_j^3 = 4 r^3                     (mod 3^{t+1})   [all-or-nothing, stronger than charter's mod 3^t]
   t = 0 FAILS: 3t = 0 < 2; e.g. r=1,j=1: d_1(4*2^3)=d_1(32)=1 but (d_1(4)+4*1*1)%3 = (1+4)%3 = 2. Sharp.

## Lemma 2 (quotient shift)
X + K*3^p with K in Z  =>  floor((X + K*3^p)/3^p) = floor(X/3^p) + K  =>  d_p(X + K*3^p) = (d_p(X)+K) mod 3.

## Theorem A parts
(a) From (II): d_p(4 r_j^3) = d_p(4 r^3) for all p <= t, all j — children share 4u^3 mod 3^{t+1} (charter asked mod 3^t — stronger holds).
(a') Death test of the children (level t+1 needs digit t): all three children share digit t = d_t(4r^3):
     r in S1_t => r_j in S1_{t+1}  <=>  d_t(4r^3) != 2, INDEPENDENT of j  (all-or-nothing).
(b) From (I) + Lemma 2 with p = t+1, K = 4 r^2 j (E = 3^{t+1}*3m absorbed):
     d_{t+1}(4 r_j^3) = (D(r) + 4 r^2 j) mod 3,  D(r) := d_{t+1}(4 r^3) = ((4r^3 mod 3^{t+2}) // 3^{t+1}) % 3.
     D depends only on the parent. Master digit form:
     4 r_j^3 = a + d_t*3^t + (D + 4r^2 j)*3^{t+1}  (mod 3^{t+2}),  a = 4r^3 mod 3^t (quiet prefix).
(c) 3-|r => r = +-1 mod 3 => r^2 = 1 mod 3 => 4r^2 = 1 mod 3. So j -> d_{t+1}(4r_j^3) = D + j (mod 3)
     is a BIJECTION {0,1,2} -> {0,1,2}: exactly one child has the killing digit 2 (its line dies at level t+2),
     j*(r) = (2 - D) * (4r^2)^{-1} mod 3 = 2 - D (mod 3)   [(4r^2)^{-1} = 4r^2 = 1 in F_3].
     !! CONSTANT CORRECTION vs banked transcription (brief line 27, A-18 amendment line 65):
     banked "j* = -D*(4r^2)^{-1}" picks the digit-ZERO child (0 = D - D), NOT the killed (digit-2) child.
     Correct: kill digit is 2 (quiet = {0,1}) => j* = (2-D)*(4r^2)^{-1} = 2 - D mod 3. Machine-checked below.
     Hand check r=1,t=1: children 1,4,7; digits d_2(4u^3) = 0,1,2; D = d_2(4) = 0; killed j=2 = 2-D. Bank formula gives 0 = digit-0 child. Bank slip CONFIRMED by hand.
(iv) Doubling law: S1_1 = {1} (d_0(4r^3) = r mod 3 => root unique). fertile(r) := d_t(4r^3) != 2.
     fertile node => 3 children in S1_{t+1} (a'), exactly 2 fertile + 1 doomed (c);
     doomed node => 0 children. F_1 = 1 => F_t = 2^{t-1}, |S1_t| = 3 F_{t-1} = 3*2^{t-2} (t>=2).
     Fertile tree = full binary tree; infinite survivor paths ~ {0,1}^inf.

## Theorem A0 (F0 analogue)
r_j^3 = r^3 + r^2 j 3^{t+1} + r j^2 3^{2t+1} + j^3 3^{3t};  error divisible by 3^{t+2} for t >= 1.
(b0) d_{t+1}(r_j^3) = (D0(r) + r^2 j) mod 3 with D0 := d_{t+1}(r^3)  [coefficient 3r^2 j -> r^2 j mod 3, as charter guessed]
(c0) r^2 = 1 mod 3 => exactly one killed child j0* = (2 - D0)*(r^2)^{-1} = 2 - D0 (mod 3).
Same shape, same counts |S0_t| = 3*2^{t-2}. BUT the labelled trees differ: S0_4 != S1_4 (4 in S1_4 \ S0_4: 4^3=64=2011_3? no:
4^3 = 64 = 2*27+1*9+0*3+1 -> d_3(64)=2 => 4 doomed in F0 at level 4, while 4*4^3=256=100111_3 quiet => 4 fertile in F1).
General remark: same argument for f_sigma(r) = sigma r^3 with 3-|sigma: coef sigma r^2 = sigma mod 3 (unit) => exactly-one-kill;
sigma = 0 mod 3 => no branching (all children share every digit) — the unit coefficient is the whole mechanism.

## Verification plan (charter)
1. Full battery on EVERY node of S1_t and S0_t, t = 2..20 (t<=16 required; we do 20) — theoA_full.py
2. 10000 random deep nodes t = 17..24, both trees — theoA_deep.py
3. Second method: term-by-term big-int expansion vs formula + counterexample search — theoA_second.py
