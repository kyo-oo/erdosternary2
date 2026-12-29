# E03 notes (session 3) — literature on (Q): does 2^n / 4^K always contain ternary digit 2 for large n/K

## Identification of the problem
- OEIS A351928 (opened via JSON API https://oeis.org/search?q=id:A351928&fmt=json, 2026-12-29):
  "Erdős (~1978) conjectured that 1, 4, and 256 are the only powers of two whose ternary expansion consists solely of 0's and 1's."
  Ref: Paul Erdős, "Some unconventional problems in number theory", Mathematics Magazine 52(2) (1979) 67-70, https://www.jstor.org/stable/2689842
  Also linked: Robert I. Saye, "On two conjectures concerning the ternary digits of powers of two", arXiv:2202.13256, J. Integer Seq. 25 (2022) Art. 22.3.4
  Also linked: Michael A. Idowu, "Repunit Coordinates for the Erdős Ternary-Digit Problem", arXiv:2610.03789 [math.GM], 2026 (Table 5 p.17)
- OEIS A346497: powers of 2 in base 3 with no ZERO digit: 1,2,11,22,121,1122221122 (= 1,2,4,8,16,32768); a(7) > 2^(10^21) (Robert Saye, Mar 23 2022).
- OEIS A096288 (sum of digits of n in bases 2 and 3): "Senge and Straus proved in 1973 that s_a(n)+s_b(n) -> inf iff log a/log b irrational. Stewart (1980) obtained an effectively computable lower bound."
  Formula: a(n) > (log log n)/(log log log n + C) - 1 for n > 25 (Stewart 1980).
- Senge & Straus: Period. Math. Hungar. 3 (1973) 93-100 (not J. Number Theory); DOI 10.1007/BF02018464.
- Stewart: J. reine angew. Math. 319 (1980) 63-72; EuDML https://eudml.org/doc/152278 ; DOI 10.1515/crll.1980.319.63

## Own verification (quiet_exponents.py, incremental digit doubling)
- n <= 5000: 2^n has no ternary digit 2 iff n in {0,2,8} (1, 11_3, 100111_3). 4^k quiet iff k in {0,1,4}.

## Stewart 1980 — opened full text (GDZ scan, IIIF images pp. 67-69 of PPN243919689_0319 = article pp. 63-65)
URL of images: https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN243919689_0319:00000067/full/full/0/default.jpg (and ...68, ...69)
Viewer: https://gdz.sub.uni-goettingen.de/de/id/PPN243919689_0319?tify=%7B%22view%22:%22info%22,%22pages%22:%5B67%5D%7D
Verbatim (p.63): "In 1970 Senge and Strauss [4] proved that the number of integers, the sum of whose digits in each of
 the bases a and b lies below a fixed bound, is finite if and only if log a / log b is irrational. Their proof, which depends upon a
 generalization due to Mahler of the Thue-Siegel-Roth theorem, is not effective..."
Definitions (p.63): a,b,n integers > 1, 0<=alpha<a, 0<=beta<b. "Denote the numbers of digits in the canonical expansion of n in base a
 which are different from alpha by L_{alpha,a}(n). Define L_{beta,b}(n) similarly and put L_{alpha,alpha,beta,b}(n) = L_{alpha,a}(n)+L_{beta,b}(n)."
Theorem 1 (p.64): "If log a/log b is irrational then L_{alpha,a,beta,b}(n) > (log log n)/(log log log n + C) - 1, for n > 25, where C is a positive
 number which is effectively computable in terms of a and b only."
Theorem 2 (p.64): u_n general linear recurrence (1), a>1, alpha in [0,a), |lambda_1| > max{1,|lambda_2|,..}, P_1 not identically 0,
 log lambda_1 / log a irrational  ==>  L_{alpha,a}(u_n) > (log n)/(log log n + C_0) - 1 for n > 4, C_0 effectively computable.
Consequence for (Q): Theorem 2 with u_n = 2^n, a = 3, alpha = 2 gives only: number of ternary digits of 2^n DIFFERENT FROM 2 -> infinity
 (trivial: there are ~0.63 n digits). It gives no upper bound on that quantity, so it cannot exclude "all digits in {0,1}".
 alpha = 0 gives: number of nonzero ternary digits of 2^n -> infinity (NOT sufficient: 4^4 = 256 = 100111_3 has 4 nonzero digits and no 2).
Proof method: Baker's 1976 theorem (Lemma 1) + Loxton-van der Poorten (Lemma 2): linear forms in logarithms.

## Own verification extended
- n <= 40000: 2^n quiet iff n in {0,2,8}; 4^k quiet iff k in {0,1,4} (quiet_exponents_out_40000.txt).
