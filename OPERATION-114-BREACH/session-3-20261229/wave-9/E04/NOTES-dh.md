# E04 notes — Dimitrov–Howe (deep read)

SOURCES opened (2026-12-29):
 (i) https://arxiv.org/abs/2105.06440 (abs page, WebFetch): "Powers of 3 with few nonzero bits and a conjecture of Erdős"; comments "Corrected typos. Final version, 18 pages. To appear in Rocky Mountain Journal of Mathematics".
 (ii) https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-55/issue-1/Powers-of-3-with-few-nonzero-bits-and-a-conjecture-of-Erd%C5%91s/10.1216/rmj.2025.55.45.full (WebFetch): abstract + metadata only; "The full text requires subscription access." Metadata: Rocky Mountain J. Math. 55 (2025), no. 1, 45–61, February 2025, DOI 10.1216/rmj.2025.55.45.
 Full text read locally: /tmp/e03_dl/dh/plain.txt = arXiv:2105.06440v4 [math.NT], 3 Jul 2023 (18 pp.).
 => THEOREM NUMBERS BELOW ARE FROM arXiv v4 ("Final version"). The published RMJ numbering: NOT OPENED (paywalled); I cannot confirm it is identical.
Structure: §1 Intro; §2 Notation (Convention 2.1, Def 2.2 "determinate", Notation 2.3); §3 Extraneous solutions (Lemma 3.1, 3.2); §4 Lifting solutions; §5 proof of Thm 1.1; §6 proof of Thm 1.2. References [1]–[23].
Numbered statements in the whole paper: Theorem 1.1, Theorem 1.2, Convention 2.1, Definition 2.2, Notation 2.3, Lemma 3.1, Lemma 3.2. Nothing else.

## (a) Residue classes / tree / odometer-lifting law
NONE as a theorem. Only Lemma 3.2(2) (p.9) touches the lifting structure, and it is the PERIOD fact (= primitive root = Saye Lemma 3.1(i)-(ii) = Lagarias's primitive-root remark):
 "(2) Let z be an integer with z ≡ 1 mod 3. For every integer v ≥ 1 there is an integer e_0 such that the integers e that satisfy 2^e ≡ z mod 3^v are precisely the integers e ≡ e_0 mod 2·3^{v−1}. If y ≤ v is an integer with z ≡ 1 mod 3^y, then e_0 is divisible by 2·3^{y−1}."
No digit-advance law; no 2^{k−1} count; no tree of exponents (grep: "tree", "odometer", "Hensel", "3-adic", "residue class" — none).
Their "lifting" (§4) is a DIFFERENT notion: lifting solutions of 2^x ≡ Σ 3^{a_i} modulo M_{i−1} to modulo M_i, for a chain M_1 | M_2 | ... of composite moduli, using discrete logarithms (Magma). Stop "when ... all of the summands ... are determinate ...; at that point, each solution modulo M_i can be lifted uniquely to a solution in the integers, if it lifts to a solution at all."
Modulus chain for Theorem 1.2 (Table 4, p.17): m_1 = 2·3^4·13·757, m_2 = 7·19·37, m_3 = 5·73, m_4 = 530713, m_5 = 3^3, m_6 = 41·6481, m_7 = 282429005041, m_8 = 3^6; M_i = ∏_{j≤i} m_j. (3-part of M_8 is 3^13.)

## (b) Lower bound on nonzero digits / exact statement
Theorem 1.1 (arXiv v4, p.2): "The only powers of 3 that can be written as the sum of twenty-two or fewer distinct powers of 2 are 3^x, where 0 ≤ x ≤ 25."
Theorem 1.2 (arXiv v4, p.3): "The only powers of 2 that can be written as the sum of twenty-five or fewer distinct powers of 3 are: 2^0 = 3^0, 2^2 = 3^0 + 3^1, 2^8 = 3^0 + 3^1 + 3^2 + 3^5. Put differently, if x ∉ {0, 2, 8} then the base-3 representation of 2^x will contain either at least one 2, or at least twenty-six 1s."
 => the exact bound is TWENTY-SIX 1s (for x ∉ {0,2,8}): every 2^x, x ∉ {0,2,8}, has (≥ one digit 2) OR (≥ 26 ones). It is a classification at bounded budget, NOT a lower bound tending to infinity.
 §6: "if n is odd and greater than 1, then there are no solutions to equation (2), because no power of 2 (other than 1) can be written as the sum of an odd number of powers of 3."
 Stewart's bounds quoted (p.3): for the ternary problem "x is less than a computable bound that is larger than 5.4×10^54"; footnote 1: B(22) > 4.9×10^46 for the binary problem. Senge–Straus [20, Theorem 3, p. 100]: finitely many x with ≤ n ones (ineffective).

## (c) Open problems / methods said to fail or be insufficient
- Open: Erdős's conjecture [15, Problem 1, p. 67] — Theorem 1.2 "provides a tiny bit of confirmation".
- "proving that [fraction of 1s → 1/2] is the case seems far beyond the reach of existing techniques." (p.1)
- Abstract: elementary congruence techniques give results "that would be difficult or impossible to obtain with more advanced techniques involving, for example, linear forms in logarithms." (Stewart's effective bound is "much larger".)
- Bertók–Hajdu conjecture [7]: if an exponential Diophantine equation has finitely many solutions (+ natural restrictions) then some M exists such that solutions mod M lift uniquely to solutions in Z. "One can view our work in this paper as providing evidence in support of the Bertók–Hajdu conjectures."
- Motivation: "we were curious how far the modular methods discussed by Brenner and Foster can be pushed".
- They do NOT claim their method extends to unbounded budget.

## (d) Verification ranges
No exponent range: Theorems 1.1 and 1.2 are complete classifications for ALL x at budget ≤ 22 (binary) and ≤ 25 (ternary). Computations in Magma (§4, §5, §6: Tables 4–6), discrete logarithms mod primes m_i up to 282429005041.
