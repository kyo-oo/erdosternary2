# Astra execution brief: direct GST route around HFTAIL

**Status: exact closing reduction and falsification tests verified; universal selector not proved.** This gives Astra the mathematical route, proof obligations, and acceptance test. It is not an unconditional proof or a guarantee that the missing selector exists in the proposed form.

## 1. Deliverable and scope

Prove the unconditional comparator `∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false`, using the branch's GST mathematics. Bypass HFTAIL in the dependency chain, not just in the declaration name. Cover all nonexceptional exponents; infinitely many covered exponents do not suffice unless a theorem proves coverage of **every** remaining exponent. Preserve the authentic original GST world, its core, real roof, and actual chronology. A readout is the consequence of a GST operation, not a substitute for it.

Research base: `main@1fbff4510cef8399e4be25036903044572043cd7` and [HFTAIL_HANDOFF.md](HFTAIL_HANDOFF.md). Original history marker: `de11dc2c5ee340fee1929ba2adc6834a72ab9879`. Implement on the chosen Astra proof branch with the direct crown already present, `astra/problem406-hypothesis-theorem-repair@5dba1bac6f9d14ba811fd9d353a58d29d3653386`, or port its verified dependencies explicitly. The original exact HFTAIL guard `omegaShadowTailF K`, (K>500), is a useful adversarial test and a narrower legacy target, **not** an extra assumption on an arbitrary counterexample to this direct crown.

## 2. Proposed route: compare two complete genuine roofs

Use natural-number minimality on the exponent, not a density argument on the survivor tree. Suppose (m≥5) is the least eternal shadow outside the paid set (0,1,4). Seek one **authenticated whole-roof descent**: a genuine (k) with (5≤k<m) whose true roof is quiet by a native GST comparison with the original state. That contradicts minimality. Equivalently, a native operation may emit an actual original terminal 2 before needing a smaller world; certify that independently. Do not assume either alternative.

### Paid bridge A: a copied window covers a smaller entire roof

Use a level (L), exponent (r=m\bmod 3^L), and certificate
`5 ≤ r ∧ r < m ∧ 4^r < 3^(L+1)`.

1. `GSTShadowGap.pow4_mod_window_class` gives equal original and child windows modulo (3^{L+1}).
2. `GSTShadowGap.digit3_mod_window` transfers each row below (L+1) from the original quiet window to the **actual** (4^r).
3. `GSTShadowExhibited.eternally_shadowed_iff_bounded_window` closes all remaining rows from (4^r<3^{L+1}), rather than postulating they are quiet.
4. Minimality contradicts (5≤r<m).

The bridge verifies a proposed cut; it does not produce one. If using exact equality of whole power windows, changing the representative does not help: the exact order of 4 modulo (3^{L+1}) is (3^L). Any nonexceptional smaller exponent whose whole roof fits has (k<3^L) and must be the same (r). A more general GST Π/Navigation transfer must supply a genuinely different comparison theorem, not another congruent representative.

### Paid bridge B: actual predecessor via its full reverse GST carry

For a quiet (X) with (4\mid X), the genuine predecessor (X/4) is quiet **iff every maximal run of 1s in (X) has even length**. Read the original rows from the real roof downward by base-3 division. The division cell has remainder (a∈\{0,1,2,3\}), original digit (d∈\{0,1\}), quotient digit (\lfloor(3a+d)/4\rfloor), and next remainder ((3a+d)\bmod4). State 3 emits a quotient 2 at the next row. From the zero roof the only transitions avoiding state 3 are (0\xrightarrow{0}0), (0\xrightarrow{1}1), (1\xrightarrow{1}0); ending at state 3 is excluded by divisibility. Thus the quiet pass tiles by `0` and `11`. For least shadow (m≥6), an even-run pass gives the smaller genuine quiet exponent (m-1). Use `not_shadow_five` for the bottom exception.

At positive scale the exact guard has isolated lowest 1 ((X≡1+3^{s+1}\pmod{3^{s+2}}), (s≥1)), so bridge B alone cannot close that branch. More generally, for a skip (i) with (0≤v=v_3(i)<s), write (i=3^v u). The genuine world (4^{m-i}), for (i≤m), has its first nonconstant row at (v+1) with digit (-u\bmod3): (4^m≡1\pmod{3^{v+2}}), while (4^i≡1+u3^{v+1}\pmod{3^{v+2}}). Thus every such skip with (u≡1\pmod3) immediately fails; the other sign is not certified quiet. This restriction is a paper derivation, not a new Lean declaration.

### One unpaid premise, stated as an operational contract

On the **least** nonexceptional authentic candidate, prove a native selector that returns either:

- a proper true-roof cut with the certificate in bridge A; **or**
- a concrete genuine smaller world plus a whole-roof reverse transport (a bridge B pass where applicable, or a new jump/Π/Navigation pass), with all original and transformed zero boundaries authenticated; **or**
- a witnessed CREATE or SURVIVE at the original terminal time, proven from the authentic preterminal dynamics.

For a new jump, spell out the two-world invariant: exact exponents and core, absolute time, mapping of rows, both roof conditions, and a preservation/progress proof. Showing the conclusion of the direct comparator by another name is not an acceptable selector. As long as the selector has an unproved branch, this route does not satisfy the request for certainty.

## 3. What Astra must not repeat

| Test | Exact reason it doesn't close |
| --- | --- |
| Fixed top/bottom GST windows or a long replay at fixed spatial width | The bottom replay is determined by a finite terminal residue and phase. A true-roof cap of width (w) is only active in its last (O(w)) doublings. Larger genuine worlds can share finite boundary traces without sharing their interiors. |
| Force a copied-roof cut from the exact guard alone | (K_J=858+\sum_{j=7}^{J}3^j), (J≥7), has (s=1), (Q_1\bmod81=4). At levels 1–7 its residues are (0,3,21,48,129,129,858); every residue ≥5 exceeds (L+1). For (8≤L≤J) the residue is at least (3^{L-1}); beyond (J) the exponent is unchanged. No proper copied-roof descent exists on these genuine guarded states. Wolfram checked (J=7…12); the argument covers the whole family. **They are not asserted to be quiet**. To salvage bridge A, exploit actual whole-roof quietness, not a tighter finite guard. |
| Signed centered exponent or quotient of quiet powers | For the negative representative, inversion changes the first nonconstant quiet digit from 1 to 2 in the shared window. Two genuine quiet powers (256) and (4) give quotient (64=2101_3); quietness is not closed under that quotient. |
| Bounded Navigation lift table | For every depth (M≥s+3), pick a genuine parent (Q_s(u)≡4\pmod{3^M}) using exact LTE isometry. Since (C_s≡7\pmod9), (u≡7\pmod9), and (Q_s(u)=C_s+3A_sT) gives genuine child (T≡2\pmod3). The child fires at row 0, yet the fully guarded parent is quiet through the prescribed window. Wolfram witnesses: (K=858,1101,3288,7662,33906) for (s=1,M=4…8). This refutes a bounded displacement claim, not every unbounded lift. The upper zone in `SEAM_DISSECTION.md` also needs overflow (\lfloor(z_s+(T\bmod3^{s+1}))/3^{s+1}\rfloor), verified nonzero at (s=1,n=5). |
| Infinite survivor families, carry-current telescopes, or long-lived packet tests by themselves | These classify, count, or verify possibilities. They don't independently produce an exit for each fixed authentic exponent. The existing GST packet survival law is useful **after** a preterminal source is supplied, not as the source. |

## 4. Source and dependency map

| Module | Dependency contract |
| --- | --- |
| [GSTShadowExhibited.lean:195–223](https://github.com/kyo-oo/erdosternary2/blob/5dba1bac6f9d14ba811fd9d353a58d29d3653386/GSTShadowExhibited.lean#L195-L223) | `crown_of_shadow_set` yields the exact comparator from exclusion of other eternal shadows. `shadow_set_iff_exhibited` exposes the equivalence: the wrapper does not discharge exclusion. |
| `GSTShadowExhibited.lean`, `GSTShadowGap.lean`, `GSTShadowSeparationAttack.lean:500–549` | Bounded-window lemma, residue-class transport, paid exceptions and (m=5); survivor membership iff clean finite window, killed-class witness. Two of three children and the level-seven table do not close a fixed exponent whose genuine quotient is already zero. |
| `GSTNavigationUnitTail.lean` on `astra/unit-tail-lemma@7dd31784` | Unit-tail Navigation paid for (s≥2). Seam dissection reduces the child by strict descent; authentic parent transport remains unpaid. |
| `GSTInfiniteCollision.lean`, `GSTGraphV2CanonicalDescentOntology.lean`, `GSTInfiniteCoupledLedger.lean` | Use to certify the actual graph, transition, and past/future synchronization. Canonical parent suffix is already the original state; applying its next ×4 event reads (K+1), not the original terminal (K). |
| `GSTWorldtraceBoundary.lean` on `astra/worldtrace-boundary-derivation@176537d1` | The boundary telescope retains upper carry and characterizes badness; it supplies no independent birth. Happy alone is SURVIVE, not every physical CREATE. |
| `GSTGraphV2OmegaWaveLaw.lean:2998–3016` | Legacy exact guarded HFTAIL, not an allowed assumption or a renamed dependency for the direct proof. |

## 5. Astra: execute this order

1. **Pin the sources and make a dependency graph.** Begin from `crown_of_shadow_set` and audit `THE_REMAINING_CONTENT` and imported contracts. Distinguish existing Lean from new paper lemmas. No final HFTAIL, no generic NoCantorian/ShadowSeparation assumption, no unproved child witness. If Lean names differ, resolve them on the pinned branch before coding.
2. **Prove the paid least-shadow reduction and bridge A first.** Turn the transparent cut conditions into a Lean certificate. Add bridge B if its exact division transitions help your selected native jump. Check (m=5), genuine roof equality boundaries, and exceptional worlds before a general statement.
3. **Spend the swarms on the selector, not wrapper code.** One wave attacks authentic copied-roof creation using whole-roof quietness; a separate wave designs a native nonlocal Π/Navigation reverse jump or preterminal CREATE/SURVIVE certificate; adversarial reviewers test each proposed provider against the guarded no-cut family, negative centering, and arbitrarily deep lift delay. If two mechanisms cover separate cases, supply an exact covering theorem for **all** least-candidate states, including the complements. A separate successful infinitude for each mechanism is not a cover.
4. **Check genuine time and roof before any claim.** On a birth certificate at actual time (t<N=2m), row (r), independently bound the actual deficit (\delta=3^r-(2^t\bmod3^r)) so that (2^{N-t}\delta<3^r). The paid survival law then gives the original terminal readout; guessing (r) from an already existing terminal 2 is circular. On a descent certificate, prove quietness through the other world's entire actual roof, not a shadow, scale substitute, or residue tail.
5. **Acceptance is a checked universal proof chain.** Assemble the selector → minimality contradiction → exclusion of other shadows → existing crown. Build the exact final declaration, audit its axioms and proof dependencies, record the commit and smallest reproducible check. No `sorry`, hidden new axioms, assumed comparator, conditional wrapper, finite experimental validation promoted to theorem, or a partial-family finish. If the selector fails, return the precise unproved branch and whether the proposed lemma was falsified; do not call the route guaranteed.

**Bottom line:** The best direct idea is genuine whole-roof descent with minimality, terminating at the existing HFTAIL-free crown. Its transfer machinery and acceptance criteria are explicit. Finding a selector that works on every least shadow is still the actual breakthrough Astra must supply.
