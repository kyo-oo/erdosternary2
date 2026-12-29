# E04 notes — Lagarias 2009 (deep read)

SOURCE opened: https://arxiv.org/abs/math/0512006 (abs page, WebFetch, 2026-12-29) + full text v4 read locally (/tmp/e03_dl/lagarias/plain.txt; arXiv:math/0512006v4 [math.DS], 11 Jul 2008).
Exact title: "Ternary Expansions of Powers of 2". J. London Math. Soc. 79 (2009), 562–588; DOI 10.1112/jlms/jdn080. v1 1 Dec 2005; v4 "major revision, much more detail to proofs, added material on intersections of Cantor sets".
Structure: §1 Intro (Thm 1.1–1.7, Conj. A, B, E, Problems 1–2); §2 real proofs (Lemma 2.1, 2.2); §3 3-adic proofs; §4 Cantor intersections (Lemma 4.1); §5 Furstenberg (Def 5.1, 5.2; Prop 5.1, 5.2); §6 history. References [1]–[24].

## (a) Residue classes / tree / lifting law
- Theorem 1.1 (p.2): "For each λ > 0, the upper bound N_λ(X) := #{n : 1 ≤ n ≤ X and (⌊λ2^n⌋)_3 omits the digit 2} ≤ 25 X^{0.9725} (1.3) holds for all sufficiently large X ≥ n_0(λ)."
  Proof (pp.8–13): leading k digits; k = #ternary digits of q_{l−1} (continued-fraction denominator); intervals J(b); at most six n per block per leading string.
  "We know there are exactly 2^{k−1} values of b = [b_0 b_1 ··· b_{k−1}]_3 that omit the ternary digit 2" (p.12) — this is the count of quiet LEADING strings (b_0 ≠ 0), i.e. 2^{k−1} of 2·3^{k−1}.
  Final line of proof: "M ≤ 18(2/3)^k X ≤ 18·(1200)^{(1−α0)/c0} X^{1−(1−α0)/c0} ≤ 25 X^{36/37} ≤ 25 X^{0.9725}."
  Lemma 2.2: |α_0 − p/q| ≥ 1/(1200 q^{c_0+1}), c_0 = 13.3; q_n ≤ 1200 (q_{n−1})^{c_0}. (Baker / Simons–de Weger / Rhin: linear forms in logarithms.)
- Theorem 1.2 (p.3): an infinite sequence S = {n_k}, n_1 = 2, 2^{14(n_{k−1}+2k−7)} ≤ n_k ≤ 2^{27}(n_{k−1}+2k+6), such that Σ(S) = {λ > 0 : all ⌊λ2^n⌋, n ∈ S, omit 2} is UNCOUNTABLE. (1.5)-(1.6): N_λ(X) ≥ log*(X) − 4 for λ ∈ Σ(S). => λ-uniform route FAILS for truncated reals.
- Theorem 1.3 (p.3): dim_H(E_T(R_+)) = log_3 2 ≈ 0.63092; nonzero log_3(2)-dimensional Hausdorff measure.
- Theorem 1.4 (p.4): "For each nonzero λ ∈ Z_3, the 3-adic integers, and each X ≥ 2, Ñ_λ(X) := #{n ≤ X : (λ2^n)_3 ∈ Z_3 omits the digit 2} ≤ 2 X^{α_0} (1.9) with α_0 = log_3 2 ≈ 0.63092." "extends the result of Narkiewicz [18] for λ = 1, using essentially the same proof."
  PROOF (pp.19–20) contains the exact count, UNNUMBERED: "The proof is based on the fact that 2 is a primitive root (mod 3^k) for each k ≥ 1. Thus, for each k ≥ 1 {λ2^n (mod 3) : 1 ≤ n ≤ φ(3^k) = 2·3^{k−1}} (3.3) runs over all 2·3^{k−1} invertible residue classes (mod 3^k). Of these, exactly 2^{k−1} residue classes have a 3-adic expansion that omits the digit 2." Then k with 2·3^{k−2} < X ≤ 2·3^{k−1} gives Ñ_λ(X) ≤ 2^{k−1} ≤ 2 X^{α_0}.
  => the "2^{P−1} classes" count: IDENTICAL (k = P, 2^n with n even = 4^K; d_0 = 1 forces n even).
  => NO lifting/odometer law anywhere in the paper (grep: no digit-advance statement; 3-adic side uses only the primitive-root fact). No 3-adic logarithm/exponential/Hensel (grep: none).
- Theorem 1.5 (p.4): (1) dim_H E^{(1)}(Z_3) = α_0; (2) (1/2)log_3 2 ≤ dim_H E^{(2)}(Z_3) ≤ 1/2; (3) (1/6)log_3 2 ≤ dim_H E^{(3)}(Z_3) ≤ dim_H E^{(2)}(Z_3). E^{(k)}(Z_3) = {λ : at least k values of λ2^n omit 2} (1.11). "It is not clear whether dim_H(E^{(k)}(Z_3)) > 0 for all k ≥ 1."
- Theorem 1.6 (p.6): M not a power of 3 ⟹ dim_H C(1,M) = dim_H(Σ_{3,2̄} ∩ (1/M)Σ_{3,2̄}) ≤ 1/2. "We do not know if this bound is sharp." dim_H C(1,7) = log_3((1+√5)/2) ≈ 0.438. Proof (pp.23–24): tree of admissible congruence classes λ mod 3^{r+1}; Claim 1: at most one admissible value of d_{2lm+k}, or two but at most three of four at the next pair.
- Theorem 1.7 (p.6): if N ∈ Σ_{3,2̄} ∩ Z with all N M_i ∈ Σ_{3,2̄} ∩ Z then dim_H C(M_1..M_k) ≥ log_3 2 / ⌈log_3(N M_k)⌉. Sufficient not necessary (C(1,52) has positive dim).
- Lemma 4.1 (p.22): (1) M ≡ 2 mod 3 ⟹ C(1,M) = {0}; (2) M ≡ 1 mod 3 ⟹ C(1,M) infinite. Proof of (2): digit recursion c_k ≡ d_k + Σ a_j d_{n−j} + e_{k−1} (mod 3), "Since we have two choices 0, 1 for d_k, at least one of them will force c_k ≠ 2 (mod 3). Thus we can recursively construct an admissible λ by induction on k." C(1,49) countably infinite; C(1,7) uncountable.

## (b) Lower bounds for nonzero digits
NONE. "Stewart" does not occur in the paper (grep count 0); "Senge" does not occur. No theorem on the number of nonzero digits.

## (c) Open problems and methods said to fail / be insufficient
- Erdős quote (p.1): "He conjectured that it does not happen for all n ≥ 9, and commented that: 'As far as I can see, there is no method at our disposal to attack this conjecture.'"
- Conjecture A (p.4): E(R_+) = {λ > 0 : infinitely many (λ2^n)_3 omit 2} has Hausdorff dimension zero. "As far as we know it could even be the empty set. The conjecture of Erdős is equivalent to the assertion that 1 ∉ E(R_+)."
- Conjecture B (p.5): E(Z_3) has Hausdorff dimension zero. "the conjecture of Erdős is equivalent to the assertion that 1 ∉ E(Z_3)."
- Conjecture E (p.7): p, q multiplicatively independent ⟹ every finite pattern P of q-ary digits occurs in (p^n)_q for all large n ≥ n_0(P). "this conjecture might more properly be formulated as a question".
- Problems 1, 2 (p.6–7): count |M_C ∩ [1,X]| and |M_H ∩ [1,X]|; M_C ⊂ M_H strict.
- §1.6 Summary (p.7): "the vast number of digits in the middle of the expansion are not exploited in either method; only a logarithmically small proportion of the available digits in the ternary expansion (2^n)_3 are considered in the two methods." "It seems a challenging problem to find a method that effectively combines the two approaches to find better upper bounds on N_1(X) than that given by Narkiewicz. Can one obtain an upper bound of O(X^β) for some β < log_3 2 in this way? Can one show that the high order digits and the low order digits in the ternary expansion (2^n)_3 are 'uncorrelated' in some quantifiable way?"
- Real exceptional set "is not known to be a (topologically) closed set, so that results on Hausdorff dimension on closed sets invariant under commuting semigroup actions cannot be directly applied." (p.4)
- §5 (p.26): "Conjectures A and B in the introduction are partially motivated by Furstenberg's framework but fall outside it." E(R/Z) "includes all dyadic rationals (thus λ = 1), which is a dense set in R/Z, so its closure is the whole space X, and is not covered by Furstenberg's results." "Furstenberg does not construct any transverse semigroups".
- Theorem 1.2: the λ-uniform (prove for all λ, deduce λ = 1) route fails for the truncated real system.
- "A much harder question seems to be to resolve whether the exceptional sets E(R_+) and E(Z_3) are countable or finite." (p.8)

## (d) Verification ranges
None of his own. p.1: Gupta [12] "found by a sieving procedure that there are no other solutions for n < 4374". Narkiewicz [18] (1980): N_1(X) ≤ 1.62 X^{α_0}.
[12] H. Gupta, Powers of 2 and sums of distinct powers of 3, Univ. Beograd Publ. Elektrotehn. Fak. Ser. Mat. Fiz. 602–633 (1978), 151–158.
[18] W. Narkiewicz, A note on a paper of H. Gupta concerning powers of 2 and 3, Univ. Beograd Publ. Elektrotehn. Fak. (1980). [NOT OPENED]

## §6 history
Lucas: 3 ∤ binom(2k+1, 2k) ⟺ ternary expansion of 2^n omits the digit 2. Erdős's binomial-conjecture was settled by Sárközy (1985), Granville–Ramare / Velammal (~1995) WITHOUT the ternary question.
