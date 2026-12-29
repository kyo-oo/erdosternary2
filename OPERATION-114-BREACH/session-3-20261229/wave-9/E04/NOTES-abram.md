# E04 notes — Abram–Lagarias 2014 and Abram–Bolshakov–Lagarias 2017 (sequels to Lagarias §4; opened because they bear on F02)

SOURCES opened (2026-12-29), both abs page (WebFetch) AND full text (PDF via curl -> pdftotext; /tmp/e04_dl/abram1/plain.txt, abram2/plain.txt):
 [AL14] W. Abram, J. C. Lagarias, "Intersections of multiplicative translates of 3-adic Cantor sets", arXiv:1308.3133 (v1, 14 Aug 2013, 31 pp.); J. Fractal Geometry 1 (2014), no. 4, 349–390. https://arxiv.org/abs/1308.3133
 [ABL17] W. C. Abram, A. Bolshakov, J. C. Lagarias, "Intersections of multiplicative translates of 3-adic Cantor sets II: two infinite families", arXiv:1508.05967 (v1 24 Aug 2015, v2 15 Dec 2015, 33 pp.); Experimental Mathematics 26 (2017), no. 4, 468–489. https://arxiv.org/abs/1508.05967
(E03 listed AL14 as NOT OPENED. It is the "which we consider elsewhere" of Lagarias 2009 p.22.)

## AL14 statements
- Conjecture 1.2 (Exceptional Set Conjecture): dim_H E(Z_3) = 0 (= Lagarias 2009 Conjecture B). Definition 1.3: restricted exceptional set E_1(Z_3). Definition 1.4 + Problem 1.5: generalized exceptional set E⋆.
- Theorem 1.6 (Dimension of C(1, M_1, ..., M_n))(1): "There is a terminating algorithm that takes as input any finite set of integers 1 ≤ M_1 < ... < M_n, and gives as output a labeled directed graph G = (G, L) with a marked starting vertex v_0, which is a presentation of a path set X = X(1, M_1, ..., M_n) describing the 3-adic expansions of the elements of the space C(1, M_1, ..., M_n) := Σ_3 ∩ (1/M_1)Σ_3 ∩ ... ∩ (1/M_n)Σ_3. ... The graph G has at most ∏_{i=1}^n (1 + ⌊½M_i⌋) vertices."
- Theorem 3.1: for M ≡ 1 (mod 3), C(1, M) = Σ_3 ∩ (1/M)Σ_3 has 3-adic expansions given by a path set X(1,M) with an algorithmically computable presentation (vertices v_m labeled with subsets of 0 ≤ m ≤ ⌊M/2⌋, at most ⌊M/2⌋ of them); right-resolving, connected, essential.
- Theorem 3.3: same for C(1, M_1, ..., M_n), all M_i ≡ 1 (mod 3); at most ∏(1 + ⌊M_i/2⌋) vertices.
- Theorem 3.4: "For any integers 1 ≤ M_1 < ... < M_n ... (1) The complete set of the 3-adic expansions of numbers in the set C(1, M_1, ..., M_n) is a path set in the alphabet A = {0,1,2}. (2) The Hausdorff dimension of C(1, M_1, ..., M_n) is log_3 β, where log β is the topological entropy of this path set. Here β necessarily satisfies 1 ≤ β ≤ 2, and β is a Perron number."
- Theorem 1.7: family L_k = (1^k)_3 = (3^k − 1)/2: dim_H C(1, L_k) = log_3 β_k, β_k root of λ^k − λ^{k−1} − 1; → 0.
- Theorem 1.8: family N_k = 3^k + 1 = (10^{k−1}1)_3: dim_H C(1, N_k) = log_3 φ ≈ 0.438018 for every k ≥ 1.
- Theorem 1.9: dim_H(E⋆) ≥ ½ log_3 2 ≈ 0.315464; "dim_H({λ ∈ Σ_{3,2̄} : N_{2k+1} λ ∈ Σ_{3,2̄} for all k ≥ 1}) ≥ ½ log_3 2".
- Worked examples: C(1) (Ex 3.1), C(1,7) (Ex 3.2; = log_3 φ), C(1,19) (Ex 3.3, reducible), C(1,7,19) (Ex 3.4), C(1,43) (Ex 3.5). NOT treated: C(1,4), C(1,16), C(1,4,16).
- Prop 2.2: path sets in Z_p are closed, their Hausdorff dimension = log_p β (β = spectral radius of adjacency matrix).

## ABL17 statements
- Conjecture 1.2: dim_H E(Z_3) = 0. "Clearly 0 ∈ E(Z_3), and our state of ignorance is such that we do not know whether E(Z_3) = {0} or not."
- Families P_k = 2·3^k + 1 = (20^{k−1}1)_3 and Q_k = 3^{2k} − 3^k + 1 = (2^k 0^{k−1} 1)_3 (Thm 2.1–2.6, Cor 2.7).
- **Theorem 6.2:** "For all M ≥ 1 with M ≡ 1 (mod 3), one has dim_H(C(1, M)) ≤ log_3 φ ≈ 0.438018, where φ = (1+√5)/2 is the golden ratio. Thus α_2 = log_3 φ ≈ 0.438018." (Proof: injective map C(1,M) → C(1,N_k).) => sharpens Lagarias 2009 Theorem 1.6 (≤ 1/2); dim_H E^{(2)}(Z_3) ≤ log_3 φ.
- Abstract: improved upper bound log_3 φ ≈ 0.438018 for dim_H E(Z_3) [upper bound for E(Z_3) via E^{(k)}]. (Abstract as reported by WebFetch: "yields an improved upper bound of log_3 φ for the Hausdorff dimension of E(Z_3)".)
- Theorem 6.1 quotes (C. L. Stewart) finiteness of n with few bits.

## Bearing on the operation (details in E04.md §4)
- F02 T2/T3 (Y quiet ⟹ 4Y quiet iff digit word of Y has no factor 11) = the path set X(1,4); by AL14 Thm 3.1/3.4 this classification is an INSTANCE of a general theorem (the case M = 4 is not written in AL14, but the algorithm produces it).
- Consequence: dim_H C(1,4) = log_3 φ (F02 T3 + AL14 Thm 3.4(2)), so M = 4 attains the ABL17 Thm 6.2 bound. Lagarias 2009 only had ½log_3 2 ≤ dim C(1,4) ≤ 1/2 (Σ_A ⊂ C(1,4); Thm 1.6).
- F02 T7 = C(1,4,16) = {0}; F02 T8 = C(1,16) ∩ Z_{≥1} = ∅ while C(1,16) ∋ −2/13. Not stated in AL14/ABL17; they are instances of the AL14 Thm 3.4 formalism (and of Lagarias 2009 Lemma 4.1(2): C(1,16) infinite).
- Lagarias 2009 Problem 1 (M_C): F02 T8 ⟹ 16 ∉ M_C.
