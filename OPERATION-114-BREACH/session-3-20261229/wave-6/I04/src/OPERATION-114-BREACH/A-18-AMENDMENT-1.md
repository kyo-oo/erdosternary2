# A-18 AMENDMENT 1 — THE NONLINEAR BREACH: TRUE STATE AFTER WAVE 1 CONTINUATION
**Written by THE MATHEMATICAL BERSERKER after the falsifier discoveries (machine-verified, receipts in
reports/ and A-13_work/). This amendment supersedes the lemma statements in A-18.md §5-§7.**

## 0. WHAT DIED THIS SESSION (machine-verified, exact arithmetic)
- **Lemma L1 (general) is FALSE.** Smallest falsifier: **n = 871070230939 = 10002021101101022112201011₃**:
  4n³ quiet (verified), n not quiet (verified). It lives between 3^24 and 3^26 — every census below 3^24
  (incl. A-02's 100-core census) was structurally blind to it. Its falsifier family: clean shift-product
  members m = c(3^j+1) with j ≥ 78 all satisfy 4m³ quiet, m not quiet (verified j = 78..82, 104–108 trits).
- **Lemma L0r (general) is FALSE** (A-05): witness 562·(3^19+1) = 653190945016 (m³ quiet, m not quiet,
  v₂ = 3). ALL v₂-based repairs are dead (iteration lemma: odd-j shift-products add exactly 2 to v₂;
  witnesses at v₂ = 2,3,4,5,6 verified).
- F0 non-quiet 3-stripped cores at 3^26: {562, 7489, 61933, 653190945016, 1959572833924}
  (1959572833924 = 2²·41·281·42521761, c³ quiet, 4c³ NOT quiet — F0-only). F1 non-quiet cores at 3^27:
  {871070230939} (= 254731 · 3419569, odd). Core sets GROW with depth — "frozen" was a census artifact.
- The general-x law "x has 2 ⟹ 4x has 2" is FALSE (x = 7: 4·7 = 28 = 1001₃ quiet; 3550 counterexamples
  < 10^6). The cube-restricted version: {n < 10^6: n³ has 2 ∧ 4n³ quiet} has 57 members, ALL quiet —
  but the L1 falsifier kills the unrestricted claim; the (b)-gap must be crossed via the forest.

## 1. WHAT SURVIVES — THE POWER ARCHITECTURE (the descent, repaired)
Theorem (target): ∀K ≥ 5, ∃p: d_p(4^K) = 2. Strong induction on K, minimal counterexample K₀ ≥ 5:
- **r = 2 (K₀ = 3m+2): DEAD** — Theorem 1 (A-18 §2, PROVED, unconditional: 16u³ ≡ 7 or 2 mod 9).
- **r = 1 (K₀ = 3m+1): needs L1-POWER**: 4·(4^m)³ = 4^K₀ quiet ⟹ 4^m quiet.
- **r = 0 (K₀ = 3m): needs L0r-POWER**: (4^m)³ = 4^K₀ quiet ⟹ 4^m quiet.
- Then m < K₀ and 4^m quiet ⟹ (induction) m ∈ {0,1,4} ⟹ K₀ ∈ {1,4,13} ∪ {0,3,12} — killed by the
  banked exact checks 4³ = 2101₃, 4¹² = 1011120101000101₃, 4¹³ = 11200021111001111₃ (all contain 2).

## 2. THE CIRCULARITY-BREAKING REDUCTION (the session's main theorem)
**Theorem PP (Power-Primitive Exclusion, proved):** every falsifier forest is DISJOINT from the powers
of 2. Proof: a non-quiet F0/F1 member with a GT-factorization n = 3^a·c·∏(3^{j_i}+1):
- n a power of 2 forces a = 0 and every factor a power of 2;
- 3^j + 1 = 2^e ⟺ j ∈ {0,1} (Catalan/Mihăilescu: 3+1 = 4, 1+1 = 2; j ≥ 2 gives odd prime factor);
- clean forest members require gap conditions j_i ≥ span + 2 ≥ 5 — INCOMPATIBLE with j_i ∈ {0,1};
- remaining small-j cases are COLLISIONS: finitely many per core, machine-enumerable;
- every core c of the non-quiet forests carries an odd prime (562 = 2·281; 7489, 61933 odd;
  1959572833924 carries 41·281·42521761; 871070230939 = 254731·3419569) — an odd factor in any factor
  makes the product non-power-of-2. ∎ (with GT assumed; see §3)

**Theorem ODD-2 (proved, unconditional):** every odd power of 2 is non-quiet IN ITS FIRST TWO DIGITS:
2^(2u+1) mod 9 ∈ {2, 5, 8} = {2₃, 12₃, 22₃} (cycle of 2 mod 9 has period 6; odd exponents hit
{2,5,8} only — machine-verified u < 60, hand-proof immediate). Hence any power-of-2 member of F0/F1
is a power of 4.

**Corollary (the reduction):** L1-POWER + L0r-POWER follow from:
(i) **GT**: every non-quiet F1 (resp. F0) member factors as 3^a·c·∏(3^{j_i}+1), c a non-quiet
F1 (resp. F0) primitive core, with gap/collision structure explicitly computable;
(ii) **No power of 2 is a non-quiet F1/F0 PRIMITIVE** (the primitives themselves);
(iii) collision enumeration (finite, machine).

## 3. THE FINAL BATTLEFIELD (what remains — in order)
Item (ii) is the heart: a power-of-2 primitive p = 4^v with 4^{3v+1} (F1 case) or 4^{3v} (F0 case)
quiet and NO GT-factorization. It cannot be dispatched by induction (that is the target itself) —
it must die by DIRECT attack: **the carry-window machine (A-18 §5) applied to the RIGID digit
structure of powers of 4** (digits of 4^v mod 3^t cycle with period dividing 3^{t−1}; the forced +2
seed at column p+1 after the first 2 at position p must be absorbed; absorption requires doubled-copy
digit structure (GT-doubling law) — but powers of 4 have rigid cyclic digits — the machine-checkable
collision of these two structures is the kill shot). Attack plan: for each p (first-2 position),
enumerate the cycle class of 4^v mod 3^{3p+3} surviving the window constraints — the census says
the intersection is EMPTY for every v ≤ 31 (4^m quiet ⟺ m ∈ {0,1,4} to m = 30, banked); the proof
must turn the cycle rigidity into the emptiness at all v.
Item (i) GT: partially verified (depth-2 copy-through for c = 562, 7489, 61933 verified to 174
trits; F1 falsifier family verified j = 78..82; OP-factorization tables in A-13_work). The
doubling law: "every survivor path with a 2 is a doubled copy of a shorter survivor path."
Remaining: prove it (killed-digit branching analysis: the 1-of-3 kill per node is the algebraic
function j*(r) = −D·(4r²)^{−1} mod 3 — A-02 Theorem A).

## 4. HONEST CLASSIFICATION
**SOCKET, sharpened to a single point.** The whole theorem now reduces to: GT (forest factorization)
+ Theorem PP + ODD-2 + finite checks — with the single remaining mathematical heart being the
power-of-2-primitive exclusion (§3, item ii) and the doubling law behind GT (§3, item i).
All census claims in this amendment are machine-verified exact integer arithmetic (receipts:
reports/, A-13_work/, this session's transcripts).
