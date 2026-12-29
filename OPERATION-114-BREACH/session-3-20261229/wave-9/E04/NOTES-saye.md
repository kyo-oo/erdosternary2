# E04 notes — Saye 2022 (deep read)

SOURCE opened: https://arxiv.org/abs/2202.13256 (abs page, WebFetch, 2026-12-29) + full text v2 read locally (/tmp/e03_dl/saye/paper.txt, arXiv:2202.13256v2, 23 Mar 2022).
J. Integer Sequences 25 (2022), no. 3, Art. 22.3.4 (E03). Comments field: "5 pages, 2 figures, 1 algorithm".
Structure: Sec.1 Intro, Sec.2 Notation, Sec.3 Method (Lemma 3.1 + Algorithm 1), Sec.4 Results, Sec.5 Conclusions, Appendix A (proof of Lemma 3.1). References [1]-[6].
=> NO numbered theorems. ONE lemma (3 parts). No "open problems" section. No "methods that fail" section.

## Notation (Sec.2)
a ≡_k b means a ≡ b (mod 3^k). d_k(a) := k-th ternary digit, d_1 = LEAST significant (1-indexed!).
Operation's d_p is 0-indexed: Saye d_{p+1} = operation d_p.

## Lemma 3.1 (verbatim, Sec.3)
"For a positive integer k, define u_k := 2·3^{k−1}. Then
 (i) u_k is the smallest positive integer such that 2^{u_k} ≡_k 1;
 (ii) if i, j ∈ N and 2^i ≡_k 2^j, then i and j differ by a multiple of u_k;
 (iii) if i, j ∈ N, the (k+1)st ternary digit of 2^{i u_k + j} is related to that of 2^j via
     d_{k+1}(2^{i u_k + j}) ≡ d_{k+1}(2^j) + i·d_1(2^j)  (mod 3)."
Footnote 1: "u_k = φ(3^k), where φ is the Euler totient function".
Appendix A: (a) x ≡ (a[0]_{k−2}1)_3 => x^i ≡ a i 3^{k−1} + 1 (mod 3^k); (b) last k+1 ternary digits of 2^{u_k} are (1[0]_{k−1}1)_3.
Proof of (i) is inductive: the k-th digit of 2^{u_{k−1}} is 1, of 2^{2u_{k−1}} is 2, of 2^{3u_{k−1}} is 0 (so ≡ 1 mod 3^k).
=> (iii) IS the operation's odometer law (for 2^n; for 4^K take even exponents, d_1(2^{2m}) = 1).

## Tree / count (Sec.3, no number)
"In general, we observe that adding multiples of u_k to a number j < u_k allow us to explicitly construct powers of two whose last k digits match those of 2^j and whose (k+1)st digit is controlled; moreover, the recursive approach builds powers of two in smallest order possible."
"we may then use this approach to test the conjecture of Erdős, by starting with 2^0 ..., then generate the smallest powers of two whose trailing two digits are 01 and 11, then ... 001, 101, 011, and 111, etc."
"any such counterexample must be constructable by this process."
"A straightforward calculation shows that the total number of powers of two constructed by the recursive algorithm is Θ(2^K), and that every such power is less than 2^{u_K}. On the other hand, the total number of powers of two less than 2^{u_K} is Θ(3^K)."
=> count stated only as Θ(2^K) (asymptotic), NOT the exact 2^{P−1}. Exact count is in Lagarias/Narkiewicz (see lagarias notes).
"We note the recursive algorithm shares some aspects with the sieving method of Gupta [3]."

## Algorithm 1 (Fig.1) G_χ(k, u_k, 2^{u_k}, j, 2^j)
line 1: first occurrence of digit χ in 2^j; line 2: if χ not found and j > 16 => output j (counterexample); line 4: if d_k(2^j)=χ return; line 6: if k ≥ K return;
line 8: 2^{u_{k+1}} = (2^{u_k})^3; lines 9-11 recurse on j, j+u_k, j+2u_k.
Implementation: fixed κ = 54 ternary digits, 3 digits in base 2^18 (uint32_t); fallback exponentiation-by-squaring mod 3^ℓ for increasing ℓ when χ not in the 54 digits.
χ = 2: Erdős; χ = 0: Sloane (two base cases j=0, j=1).

## Results (Sec.4) — verification range
"the computational study in this work applied a maximum recursion depth of K = 46. This corresponds to testing the conjectures of Erdős and Sloane against all powers 2^n such that n ≤ u_46 = 2·3^46−1 ≈ 5.9 × 10^21. No counterexamples were found."
Intro: "we ... confirm that the ternary representation of 2^n contains every possible ternary digit, for all 16 ≤ n ≤ 2·3^45 ≈ 5.9 × 10^21."
Earlier bounds quoted: Gupta [3] n ≤ 4373; Vardi [6] n ≤ 2·3^20 ≈ 7×10^9.
Record breakers: ρ_χ(k) = min{n : 2^n ≥ 3^{k−1} and χ occurs nowhere in the last k ternary digits of 2^n}.
 ρ_2(100) = 710982592620911336; ρ_0(100) = 388128961376647359; ρ_1(k) = ρ_2(k)+1; ρ_2(k) = 201015414581294 for 82 ≤ k ≤ 98 (that power has ≈1.3×10^14 ternary digits).
Heuristic: expected rolls to get k non-χ digits = 3(3/2)^k − 3. Sequences OEIS A351927 (ρ_0), A351928 (ρ_2).

## Open problems / failing methods stated by Saye
- Open: Erdős conjecture (cited [2]), Sloane conjecture (cited [5]), "for all but finite number of cases, every power of two contains a 1" (said "essentially equivalent to the conjecture of Erdős (the exceptional cases being replaced by 2^1, 2^3, 2^9)").
- Methods: "the conjectures represent examples of exponential Diophantine equations for which few methods of attack have been found [1, 4]." Heuristic: digits "essentially random" / "rolls of a three-sided die". No method is said to fail explicitly.
