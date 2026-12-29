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

## Bugeaud 2012 (book PDF opened: https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf, text extracted with pdftotext to /tmp/e03_dl/bugeaud/bugeaud.txt)
- Sec. 6.4 "On the representation of an integer in two different bases" (p.134-135):
  "Stewart [664] established effectively that an integer cannot have few non-zero digits simultaneously in base 2 and in base 3,
   a result first obtained by Senge and Strauss [643] but with an ineffective proof; see also [60, 106, 159, 314, 515]."
  DC(n,b) := number of times a digit different from the previous one is read in the b-ary representation of n (DIGIT CHANGES).
  Theorem 6.9 (from [159] = Bugeaud, Cipu, Mignotte): r, s multiplicatively independent integers; exists effectively computable c(r,s)
   s.t. for every n >= 20:  DC(n,r) + DC(n,s) >= log log n / (log log log n + c) - 1.
  => a digit-CHANGE theorem exists (two bases, SUM of changes). Applied to n=2^k, r=2,s=3: DC(2^k,2)=0 so DC(2^k,3) -> infinity:
     the ternary expansion of 2^k has arbitrarily many digit changes. 0/1-words with many changes exist, so NOT sufficient for (Q).
- Exercise 6.4 (cf. [538] Narkiewicz 1980): "Let m be such that 2^m can be written as a sum of distinct powers of 3 ... 2^m can only take
  2^(k-1) distinct values mod 3^k ... there are at most 1.62 X^(log2/log3) integers m < X such that 2^m is a sum of distinct powers of 3."
  => published partial result: the set of quiet exponents is sparse (<= X^0.631). (= the operation's LOW END / binary tree.)
- Refs: [538] W. Narkiewicz, A note on a paper of H. Gupta concerning powers of 2 and 3, Univ. Beograd Publ. Elektrotehn. Fak. Ser. Mat. Fiz. 678-715 (1980), 173-174.
  [515] Senge, Straus, Sur les entiers qui s'ecrivent simplement en differentes bases, European J. Combin. 9 (1988), 307-316.
  [106] Blecksmith, Filaseta, Nicol, A result on the digits of a^n ..., Acta Arith. 64 (1993), 331-339.
  [314] M. Fuchs, Digital expansion of exponential sequences, J. Theor. Nombres Bordeaux 14 (2002), 477-487.
  [60] Barat, Tichy, Tijdeman, Digital blocks in linear numeration systems, in Number Theory in Progress vol 2 (1999) 607-631.
  [159] Bugeaud, Cipu, Mignotte, On the representation of Fibonacci and Lucas numbers in an integer base.
  [665] T. Stoll, On a problem of Erdos and Graham concerning digits, Acta Arith.
  [468] Mahler, An unsolved problem on the powers of 3/2, J. Austral. Math. Soc. 8 (1968), 313-321.
  [687] Tijdeman, Note on Mahler's 3/2-problem, Norske Vid. Selsk. Skr. 16 (1972), 1-4.
  [751] Zudilin, A new lower bound for ||(3/2)^k||, J. Theor. Nombres Bordeaux 19 (2007), 311-323.
- Sec 3.2 "Mahler's Z-numbers" p.50-51; Ch.10 open questions mention Z-numbers.

## Mahler Z-numbers (Bugeaud book Sec 3.2 p.50-51, opened)
Def 3.2: "A positive real number xi is a Z-number if the inequalities 0 <= {xi (3/2)^n} < 1/2 hold for all integers n >= 0."
  General: Z_alpha(s, s+t) = { xi != 0 : s <= {xi alpha^n} < s+t for all n >= 0 }.
"According to Mahler [468], the problem whether Z-numbers do exist was proposed to him by a Japanese colleague."
Mahler: each interval (m,m+1) contains at most one Z-number => at most countably many; #Z-numbers < x is O(x^delta), delta = log_2((1+sqrt5)/2);
  Flatto 1992 [307]: delta = log_2(3/2). Flatto, Lagarias, Pollington 1995 [308]:
Theorem 3.3: p>q>=2 coprime. For all non-zero real xi: limsup {xi (p/q)^n} - liminf {xi (p/q)^n} >= 1/p.
Pollington [568]: Z_{p/q}(0,1/p) ∩ R_{>0} is empty (reproved by Flatto). Dubickas-Mossinghoff [264]: no Z-numbers up to 2^57.
Related: ||(3/2)^n|| >= 0.5803^n for all large n (Dubickas [233], Habsieger [331], Zudilin [751]); Beukers [94]: >= 2^(-9n/10) for n>5000.
Problem 10.9 (Bugeaud, open): "There are no real numbers xi such that 0 <= {xi (3/2)^n} < 1/2 for every positive integer n."
Exercise 3.1 hint: for xi a Z-number, x_n = floor(xi(3/2)^n), eps_n = x_n mod 2:  3{xi} = eps_0 + (2/3) eps_1 + (2/3)^2 eps_2 + ...

## (Q) = ERDOS CONJECTURE (Problem 1, p.67 of Erdos, Some unconventional problems in number theory, Math. Mag. 52 (1979) 67-70)
- Saye, "On two conjectures concerning the ternary digits of powers of two", arXiv:2202.13256v2, J. Integer Seq. 25 (2022) Art. 22.3.4 (PDF opened, /tmp/e03_dl/saye):
  "Circa 1978, Erdos [2] conjectured that the only powers of two which do not have a 2 anywhere in their ternary representation are the numbers 2^0, 2^2, and 2^8."
  "Gupta [3] verified this ... for every 2^n with n <= 4373. ... a numerical study of Vardi [6] confirmed no counterexamples exist for n <= 2*3^20 ~ 7e9. The conjecture remains open;"
  "Dimitrov & Howe [1] ... prove that the only powers of two whose ternary representation contains no 2 and at most twenty-five 1s are ... 2^0, 2^2, 2^8."
  Saye: verified for all 16 <= n <= 2*3^45 ~ 5.9e21 (both Erdos and Sloane conjectures).
  Sloane conjecture: except {2^0..2^4, 2^15} every power of 2 has a 0 in base 3.  "contains a 1" version is equivalent to Erdos (exceptions 2^1,2^3,2^9).
  Refs: [3] H. Gupta, Powers of 2 and sums of distinct powers of 3, Univ. Beograd Publ. Elektrotehn. 602-633 (1978) 151-158.
        [4] J. C. Lagarias, Ternary expansions of powers of 2, J. Lond. Math. Soc. 79 (2009) 562-588, doi 10.1112/jlms/jdn080
        [6] I. Vardi, Computational Recreations in Mathematica, Addison-Wesley 1991.
- Dimitrov & Howe, "Powers of 3 with few nonzero bits and a conjecture of Erdos", arXiv:2105.06440v4 (3 Jul 2023) (PDF opened, /tmp/e03_dl/dh):
  Abstract: "Using completely elementary methods, we find all powers of 3 that can be written as the sum of at most twenty-two distinct powers of 2, as well as
   all powers of 2 that can be written as the sum of at most twenty-five distinct powers of 3."
  Theorem 1.2: "The only powers of 2 that can be written as the sum of twenty-five or fewer distinct powers of 3 are 2^0, 2^2, 2^8."
  "Stewart's theorem applies here as well, and says that if 2^x can be expressed in this manner [no 2s, <= 25 ones], then x is less than a computable bound that is larger than 5.4e54."
  Senge-Straus: "their result [20, Theorem 3, p. 100] implies that for any given n there are only finitely many x such that the binary representation of 3^x has n or fewer bits equal to 1."
  Stewart [21, Theorem 1, p.64] effective: bound B(n); B(22) > 4.9e46.
  Erdos conjecture = "[15, Problem 1, p. 67]". Other refs: [5] Bennett-Bugeaud-Mignotte, Perfect powers with few binary digits, Ann. Scuola Norm. Sup. Pisa 12 (2013) 941-953;
  [14] Dupuy-Weirich, Bits of 3^n in binary, Wieferich primes and a conjecture of Erdos, J. Number Theory 158 (2016) 268-280.
- MathOverflow 33942 (opened): "Do the base 3 digits of 2^n avoid the digit 2 infinitely often -- what is the status of this problem?" (Eric Tressler, July 30 2010).
  Gerry Myerson: still unsolved as of 2009 (Lagarias 2009 talk slides); Brian Hayes "Third Base" (American Scientist 2001): Ilan Vardi searched up to 2^6973568802 (only 2^2, 2^8 avoid digit 2).
  Gerald Edgar: Borel-Cantelli heuristics; "far too hard for today's tools". Gjergji Zaimi: concatenated digits are disjunctive; Stolarsky's conjecture.
- Roettger & Ren, "Ternary Digits of Powers of Two", arXiv:2511.03861 (5 Nov 2025): computations to n=10^6; "Even a much weaker conjecture by Erdos is still open."
- Idowu, "Repunit Coordinates for the Erdos Ternary-Digit Problem", arXiv:2610.03789 [math.GM] (30 Sep 2026): "the conjecture remains open. No proof of the Erdos conjecture is claimed."
- Kumar, "Mahler's 3/2 problem in Z+", arXiv:2411.03468: WITHDRAWN (18 Jun 2025); integer case trivial.

## Lagarias, "Ternary expansions of powers of 2", J. Lond. Math. Soc. (2) 79 (2009) 562-588; arXiv:math/0512006 (PDF opened, /tmp/e03_dl/lagarias/plain.txt)
Intro verbatim: "P. Erdos [4] asked the question of when the ternary expansion of 2^n omits the digit 2. This happens for 2^0=(1)_3, 2^2=4=(11)_3 and
 2^8=256=(100111)_3. He conjectured that it does not happen for all n >= 9, and commented that: 'As far as I can see, there is no method
 at our disposal to attack this conjecture.' This question was initially studied by Gupta [12] who found by a sieving procedure that there
 are no other solutions for n < 4374. In 1980 Narkiewicz [18] showed that the number N_1(X) := #{n <= X : (2^n)_3 omits the digit 2} has
 N_1(X) <= 1.62 X^alpha0 with alpha0 = log_3 2 ~ 0.63092. The Erdos question remains open and has appeared in several problem lists,
 e.g. Erdos and Graham [5] and Guy [13, Problem B33]."
"In this paper we call the 'Conjecture of Erdos' the weaker assertion that there are only finitely many exponents n such that (2^n)_3 omits the digit 2."
Theorem 1.1: for each lambda > 0: N_lambda(X) = #{n<=X : (floor(lambda 2^n))_3 omits digit 2} <= 25 X^0.9725 for all large X >= n_0(lambda).
Theorem 1.2: there exist uncountably many lambda > 0 with infinitely many n such that floor(lambda 2^n) omits digit 2 (so no "for all lambda" statement).
Theorem 1.4: for each nonzero lambda in Z_3 and X >= 2: #{n <= X : (lambda 2^n)_3 in Z_3 omits digit 2} <= 2 X^alpha0, alpha0 = log_3 2.
Theorem 1.5: dim_H E^(1)(Z_3) = alpha0; (1/2)log_3 2 <= dim_H E^(2)(Z_3) <= 1/2; ...
Conjecture B: E(Z_3) = {lambda : infinitely many (lambda 2^n)_3 omit digit 2} has Hausdorff dimension zero; "the conjecture of Erdos is equivalent
 to the assertion that 1 not in E(Z_3)". (NOTE: for lambda=1 in Z_3, 2^n is a positive integer so its Z_3 expansion ends in 2's; this remark
 concerns the dynamical system; the point is that the integer problem sits inside the 3-adic exceptional set problem.)
Conjecture 2' (Furstenberg 1970): p,q not powers of the same integer => any given finite pattern of consecutive base-pq digits occurs in (p^n)_pq
 for all large n. (e.g. B=6, p=2, q=3.) Linked: intersections of multiplicative translates of the 3-adic Cantor set.
Roettger & Ren (arXiv:2511.03861) list "C4 (Erdos): Every power 2^n with n > 8 has at least one ternary digit equal to 2" and quote Tao (blog,
 25 Aug 2011): even C4 is 'still a fair distance beyond what one can do with current technology'. (Tao's blog itself returned HTTP 403 here.)

## Point 5: p-adic transcendence (sources opened)
- K. Mahler, "Ein Beweis der Transzendenz der P-adischen Exponentialfunktion", J. reine angew. Math. 169 (1932) 61-66.
  GDZ scan opened (image p.61): https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN243919689_0169:00000065/full/full/0/default.jpg
  Verbatim: "In dieser Note wird gezeigt, dass die P-adische Exponentialfunktion e^z = 1 + z/1! + z^2/2! + ..., die bekanntlich fur alle
  durch P bzw. fur P = 2 durch P^2 teilbaren P-adischen Zahlen existiert, an jeder algebraischen P-adischen Stelle z != 0 im
  Existenzgebiet eine transzendente P-adische Zahl darstellt."
  => N=1 case of p-adic Lindemann-Weierstrass IS KNOWN (1932): exp_p(alpha) transcendental for algebraic alpha != 0, |alpha|_p < p^{-1/(p-1)}.
- K. Mahler, "Uber transzendente P-adische Zahlen", Compositio Math. 2 (1935) 259-275, Numdam PDF opened
  (https://www.numdam.org/item/CM_1935__2__259_0.pdf): p-adic Gelfond-Schneider: "Sei P eine natuerliche Primzahl, seien ferner
  alpha und beta zwei von 0 und 1 verschiedene algebraische P-adische Zahlen mit [betrag-1-Bedingung]. Wenn dann der Logarithmen-Quotient
  algebraisch ist, so ist er sogar eine rationale P-adische Zahl."
- Wikipedia "Lindemann-Weierstrass theorem" (opened via curl): "p-adic Lindemann-Weierstrass Conjecture: Suppose p is some prime number and
  alpha_1,...,alpha_n are p-adic numbers which are algebraic and linearly independent over Q, such that |alpha_i|_p < 1/p for all i; then the
  p-adic exponentials exp_p(alpha_1),...,exp_p(alpha_n) are p-adic numbers that are algebraically independent over Q." (stated as a conjecture).
- DERIVED (not a quote): Mahler 1932 => for algebraic alpha, |alpha-1|_p < 1 (p odd; p=2 needs |alpha-1|_2 <= 1/4), log_p(alpha) is 0 or
  transcendental (0 iff alpha is of p-power order). In particular log_3(4) is transcendental, so u* = log(4)/3 is transcendental,
  hence u* not in Q, hence n*u* is never a rational (in particular never an ordinary integer) for n >= 1.
- zbMATH Open API records (opened): J. Reine Angew. Math. 169, 61-66 (1932); Compos. Math. 2, 259-275 (1935).

## Final checks
- erdosproblems.com/406 (opened via curl; last edited 13 Apr 2026): "Is it true that there are only finitely many powers of 2 which have only the
  digits 0 and 1 when written in base 3? #406 [Er79,p.67] [ErGr80,p.80] ... Saye [Sa22] ... 16 <= n <= 5.9e21. N(x) <= 1.62 x^{log_3 2} (Narkiewicz [Na80]) ...
  Guy [Gu04] B33. see [AbLa14] (Abram-Lagarias, J. Fractal Geom. 1 (2014) 349-390), [La09]. Proof claims (0)."
- Crossref (opened): Dimitrov-Howe = Rocky Mountain J. Math. 55 (2025) no.1, 45-61. Aliyev, NNTDM 29 (2023) 474-485 (elementary "stairs" patterns).
- OEIS A102483 (opened): k with 2^k having no zeros in base 3: 0,1,2,3,4,15; "I conjectured in 1973 that there are no further terms. This question is still open." (Sloane); a(7) > 10^21 (Saye).
- zbMATH (opened): Mahler 1968 J. Aust. Math. Soc. 8, 313-321 (reprint Doc. Math. Mahler Selecta 2019); FLP Acta Arith. 70 (1995) 125-147; Zudilin JTNB 19 (2007) 311-323.
- arXiv API (opened): Kurganskyy-Potapov "De Bruijn graphs and powers of 3/2" (1811.02254, 2018): finite-automata approach, "sufficient conditions for the
  emptiness of the set of Z-numbers"; Vasilyev "Up or down at every integer" (2611.20344, 2026) Mahler map x -> ceil(3x/2) in a Collatz-type framework.
  Names Artin / Bundschuh / Tichy in connection with Z-numbers: NOT FOUND (Bundschuh-Zudilin 2004 is on Gelfond-Selberg, unrelated).
- Saye Lemma 3.1 (opened): u_k := 2*3^{k-1}; 2^{u_k} == 1 mod 3^k; (iii) d_{k+1}(2^{i u_k + j}) == d_{k+1}(2^j) + i*d_1(2^j) (mod 3).
  => the operation's LOW-END "odometer law" (lift by t*3^{P-2} advances column P-1 by exactly t) is the published Saye Lemma 3.1 (2022) (d_1(2^j)=1 for even j),
     and the count 2^{P-1} is Gupta 1978 / Narkiewicz 1980 / Bugeaud Ex. 6.4 / Lagarias Thm 1.4. NOT NEW.
- Not opened (blocked): Erdos 1979 full text (JSTOR/T&F), Senge-Straus 1973 full text/abstract (Springer 503), Tao blog (403), MO 262193 (snippet only), Hayes 2001.
