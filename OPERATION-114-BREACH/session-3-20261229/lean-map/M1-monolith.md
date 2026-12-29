# M1 — Lean map of the core (monolith ErdosTernary2.lean and companions) — Operation 114, session 3

Repository vocabulary only (GST framework). All names and line numbers below are copied from the source.

## 0. COVERAGE (read this first)
- READ IN FULL, line by line: ErdosTernary2.lean lines 1–10000 (20 chunks of 500; notes in `notes-0001-0500.md` … `notes-9501-10000.md` in this directory).
- NOT read line by line: lines 10001–18527. For these, every declaration name, kind, line and verbatim statement (up to `:=`) was extracted by script into
  `index-monolith.md` (1023 real declarations; the complete index for Section A). Only the names (through line ~14369) and grep counts were inspected.
- NOT read: GSTTactic.lean (only its first 10 declaration lines), Main.lean, ErdosTernary2/Basic.lean, modules/* (Challenge.lean, Solution.lean, Sol*.lean, docs).
  Reason: the step budget of the seat ran out (large file, 500-line chunks). The saved notes and index allow a follow-up seat to continue from line 10001.
- Facts that could NOT be located by reading: the terminal theorem `erdos_ternary_2_universal_of_tailF` and its hypothesis `hTailF`
  (grep: 11 and 21 mentions in the monolith, all after line 10000; the header at L115 says: "erdos_ternary_2_universal_of_tailF (hTailF): ∀ n ≥ 9, noTernaryTwo(2^n) = false — input-bound").
  The words GhostRay, HFTAIL, Worldtrace do NOT occur in ErdosTernary2.lean (grep count 0); "roof" occurs 33 times, "happy" 64, "climb" 5 — all after line 10000, unread.

## A. INDEX OF THE MONOLITH
Complete table (line, kind, name, verbatim statement): `index-monolith.md` (1023 rows). Counts (script over the whole file):
theorems 844, defs 168 (1 `noncomputable`), structures 6, inductives 4, classes 1, instances 0, **axiom declarations 0** (the two grep hits for `axiom` at L15459 and L16247 are inside
comments), **sorry 0**, `native_decide` 0 in live code. Live `#print axioms` lines: L2715–2720, 2794–2795, 2838–2839, 2893, 2959–2962, 3004, 3197, 3270–3271, 3296, 3314–3316, 3340, 3383.

Central definitions (lines 1–10000), with meaning in the repository's vocabulary:
| line | name | kind | meaning |
|---|---|---|---|
| 148 | noTernaryTwo | def | quiet: no ternary digit 2 |
| 195 | hasTernaryTwo | def | loud: some ternary digit 2 |
| 215 | hasD2AtPos | def | digit at column p equals 2 |
| 219 | carryAtPos | def | carry into column p for 4*R |
| 255 | c | def | cascade constant c(j); c 0 = c 1 = 7, cubic recursion |
| 864 | d | def | 2-adic dual tower (3^(2^j) − 1)/2^(j+2) |
| 1102 / 2537 | v2r / v3 | def | 2-adic / 3-adic valuation |
| 1108 / 2058 | ternaryLog3 / digitCount3 | def | ternary length |
| 1213 / 1215 | c_stable / c_mod_3k | def | stable cascade value c(k+1) mod 3^k (= 1, 7, 16, 16, …) |
| 1312 | hasTwoInFirstK | def | digit 2 among the first k columns |
| 3545 | gstDecide | def | modular digit-2 check |
| 4759 | GSTSpace | inductive | gstPlus, altMinus, null (carry 3 / 1,2 / 0) |
| 4766 / 4769 / 4772 / 4775 | gstCarry / gstDigit / gstWindow9 / gstDescent | def | carry coordinate, digit, 2-digit window, descent |
| 4778 | gstSpaceAt | def | space classifier |
| 4785 / 4818 / 4822 | GSTGraphNode / GSTForwardEdge / GSTGraphWitness | structure/def | seven-axis vertex, forward edge, Happy-Gate witness in the bounded graph |
| 4871 / 4874 / 4877 | gstStepCarry / gstOutputDigit / gstStep | def | edge arithmetic (C+4d)/3, (C+4d)%3 |
| 4996 | GSTBadPair | def | vertex without a Happy Gate |
| 5102 | gstNavigationConstant | def | **Navigation Constant** 4^(3^s b)/3^(s+1) |
| 5108 | GSTNavigationWitness | def | **Happy Gate** on a number: digit 2 with carry 0 or 3 |
| 5893 / 5964 / 5974 | GSTLargePrefixClosed / GSTOriginClosed / GSTResidualBoundary | def | closed and residual origin classes |
| 5921 / 6004 | GSTSmallShiftNavigationLift / GSTResidualNavigationLift | def | open lift hypotheses |
| 6777 | gstAffineMulCarry | def | seeded affine carry (z + A·(T mod 3^j))/3^j |
| 6827 | gstInfiniteParadoxEnergy | def | 1 + future + past |
| 6844 / 6857 / 6870 | GSTOmegaState / gstOmegaStep / gstOmega | structure/def | Ω∞ nine-coordinate state, its step, canonical orbit |
| 6939 | GSTOmegaGatePolynomial | def | integer gate equation (digit−2)^2 + (carry·(carry−3))^2 |
| 6997–7013 | GSTOmegaDigitTwoSet / NullSet / PlusSet / ZeroSet / BadSet | def | Ω∞ subspaces |
| 7035 / 7058 | GSTOmegaInfiniteBadTrace / GSTResidualOmegaTermination | def | forbidden orbit; open termination law |
| 7161 / 7166 / 7195 / 7220 / 7271 | GSTOmegaBadPrefix / BadPrefixSet / NaturalExponentCone / ChildZeroSet / GSTSeededAffineBadTrace | def | finite bad prefix, exponent cone, seeded bad language |
| 7600 / 7629 / 7636 | GSTSeedOneAffineWitness / GSTPrefixOneBadReflection / GSTPrefixOneSeedCore | def | prefix-one gate and two open hypotheses |
| 8023 | GSTOmegaEvent | inductive | create, destroy, survive, neither |
| 8066 / 8072 | GSTOmegaEvent.mirror / .Active | def | mirror swaps create/destroy |
| 8274 / 8276 / 8279 / 8319 | gstParadoxOrigin / gstParadoxFuture / gstParadoxPast / gstParadoxTransfer | def | **Paradox** split (1 = origin, future, past) and transfer |
| 8287 / 8293 | GSTParadoxComponent / .mirror | inductive/def | origin fixed, future ↔ past |
| 8484 | GSTCompleteBadTrace | def | every vertex bad |
| 8861 | GSTCanonicalOriginEnergyS | def | abstract certificate 4^(3^t n) = 1 + 3^(t+1)·Q t n |
| 9381 / 9414 | gstHandwrittenUChargeS / gstHandwrittenUJumpS | def | U-potential 5/15/15/21 and its signed jump |
| 9755 | gstInformationCarryAtS | def | base-4 coordinate of the information word |
Structures (6): DimGraph 3522, GSTGraphNode 4785, GSTOmegaState 6844, GSTPrefixOneOmegaData 8193, (two more after line 10000, see index). Inductives (4): GSTSpace 4759, GSTOmegaEvent 8023, GSTParadoxComponent 8287, (one after 10000). Class (1): after line 10000 (see index).

## B. THE DEFINITION TREE
```
Nat arithmetic
├─ noTernaryTwo 148 / hasTernaryTwo 195 / hasD2AtPos 215 / hasTwoInFirstK 1312   (quiet / loud)
├─ c 255 ── c_recursion 293, lte_cubic_step 302 ── lte_identity 371 (4^(3^j) = 1 + 3^(j+1)·c j)
│    └─ c_stable 1213 (c_mod_eq_c_stable 2833; c_tower_stabilizes 2798) ; c_mod81/243_stable 3061/3086
├─ v3 2537, v2r 1102 ── pow_v3_dvd 2557, v3_maximal 2573 ── generalized_cascade_terminates 2586 (b = 1 + 3^k·m)
├─ d 864 (2-adic dual of c) ── d_identity 967 ── bridge_sig_even 996, bridge_sig_j_mod6_3 1078
└─ carry / digit (GST graph)
     ├─ carryAtPos 219 = mockThetaAtTangent 3530 = gstCarry 4766 ; gstDigit 4769 ; gstDescent 4775 ; gstWindow9 4772
     ├─ carry_propagation 4269 = gstCarry_forward_exact 4880 ; four_mul_digit_equation 4248 = gstOutputDigit_forward_exact 4884
     ├─ GSTSpace 4759 ← gstSpaceAt 4778 ; GSTBadPair 4996 ; GSTForwardEdge 4818 ; GSTGraphNode 4785 ; GSTGraphWitness 4822
     ├─ Navigation: gstNavigationConstant 5102 (= 4^(3^s b)/3^(s+1)) ; gst_navigation_decomposition 5220
     │    ├─ GSTNavigationWitness 5108 (Happy Gate) ⟺ ¬ bad trace 5127
     │    ├─ recurrences: b1 5320, general 5378, mul3 5815, mul3_pow_atomic 8688, affine_split 5583
     │    ├─ closed classes: GSTLargePrefixClosed 5893, GSTOriginClosed 5964 ; residual: GSTResidualBoundary 5974
     │    └─ open lifts: GSTSmallShiftNavigationLift 5921 → GSTResidualNavigationLift 6004 → GSTPrefixOneNavigationLift 7595
     │         (each "→" is a theorem that the left hypothesis implies the right one: 7924, 7066, 7659/7666)
     ├─ Paradox: gstInfiniteParadoxEnergy 6827 = gstParadoxOrigin 8274 + gstParadoxFuture 8276 + gstParadoxPast 8279 ;
     │    gstParadoxTransfer 8319 ; GSTParadoxComponent 8287 with mirror 8293
     ├─ Ω∞: gstAffineMulCarry 6777 → GSTOmegaState 6844, gstOmegaStep 6857, gstOmega 6870 ;
     │    GSTOmegaGatePolynomial 6939 → ZeroSet 7009 / BadSet 7013 → GSTOmegaInfiniteBadTrace 7035 ;
     │    GSTOmegaEvent 8023 (+ mirror 8066) ; GSTResidualOmegaTermination 7058
     ├─ Information word: gstInformationCarryAtS 9755 (base-4 coordinates of S = D + 4Z, 9879)
     └─ U-potential: gstHandwrittenUChargeS 9381, gstHandwrittenUJumpS 9414 ; abstract Navigation map GSTCanonicalOriginEnergyS 8861
```

## C. THE AXIOMS AND UNPROVED HYPOTHESES
Axiom declarations: **none** (0). `sorry`: **none** (0). Classical.choice is used once (L142 `open scoped Classical`; L8231 `Classical.choose` in `gst_prefix_one_omegaData`).
Unproved hypotheses (exact text):
1. L1986 `erdos_ternary_2_proven (n : Nat) (hn : 9 ≤ n) (hcase : n % 2 = 1 ∨ (n % 2 = 0 ∧ ((n / 2) % 3 = 2 ∨ (n / 2) % 9 = 6 ∨ (n / 2) % 9 = 7 ∨ (n / 2) % 27 = 3))) : noTernaryTwo (2^n) = false`. Open cases (L1974): "Even n >= 10 with (n/2) mod 9 in {0, 1, 4} and (n/2) mod 27 ≠ 3."
2. L2024 `erdos_ternary_2_assembled` and L3205 `erdos_ternary_2_full` — same shape with longer `hcase` disjunctions (s ≥ 2 cascade classes; b ≡ 13, 25 mod 27; b ≡ 4, 49 mod 81).
3. L3880 `gst_duality (R : Nat) (hR_mod3 : R % 3 = 1) (hR_has : hasTernaryTwo R = true) (h_creation : ∃ p : Nat, 1 ≤ p ∧ R / 3^p % 3 = 2 ∧ ((4 * (R % 3^p)) / 3^p % 3 = 0 ∨ ((4 * (R % 3^p)) / 3^p % 3 = 1 ∧ R / 3^(p+1) % 3 = 2))) : hasTernaryTwo (4 * R) = true` — the CREATION HYPOTHESIS. Proved only for: R = 4^k with v3 k ≥ 1 and 3-free part ≡ 2 mod 3 (L3898 `h_creation_4pow_survive`), and by kernel `decide` for 5 ≤ k ≤ 500, k ≠ 7 (L4091 `hCreationCheck_univ`).
4. L3110 `cascade_lift (s b k : Nat) (hsk : k + 1 ≤ s) (hk1 : 1 ≤ k) (hncp : hasTwoInFirstK ((b * c_stable k) % (3^k)) k) : hasTernaryTwo (4^(3^s * b)) = true` — hypothesis NCP(b,k); proved for six residue classes only (L3299 `bridge_crossing_explicit`).
5. L5921 `GSTSmallShiftNavigationLift : Prop := ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTLargePrefixClosed s k → GSTNavigationWitness (gstNavigationConstant (s+k) m) → GSTNavigationWitness (gstNavigationConstant s (1 + 3^k*m))` — defined, never proved in the read part.
6. L6004 `GSTResidualNavigationLift : Prop := ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) → GSTNavigationWitness (gstNavigationConstant (s+k) m) → GSTNavigationWitness (gstNavigationConstant s (1 + 3^k*m))`.
7. L7058 `GSTResidualOmegaTermination : Prop := ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) → GSTNavigationWitness (gstNavigationConstant (s+k) m) → ¬ GSTOmegaInfiniteBadTrace s k m`. Its proof exists ONLY inside the quarantined comment L7347–7459 (`gst_residual_omega_termination`), i.e. not live.
8. L7595 `GSTPrefixOneNavigationLift : Prop := ∀ s n, 1 ≤ s → 1 ≤ n → GSTNavigationWitness (gstNavigationConstant (s + 1) n) → GSTNavigationWitness (gstNavigationConstant s (1 + 3 * n))`.
9. L7629 `GSTPrefixOneBadReflection : Prop := ∀ s n, 1 ≤ s → 1 ≤ n → let T := gstNavigationConstant (s + 1) n; let X := c s / 3 + 4^(3^s) * T; (∀ j, GSTBadPair (gstAffineMulCarry 4 1 X j) (gstDigit X j)) → ∀ j, GSTBadPair (gstCarry T j) (gstDigit T j)`.
10. L7636 `GSTPrefixOneSeedCore : Prop := ∀ s n, 1 ≤ s → 1 ≤ n → GSTNavigationWitness (gstNavigationConstant (s + 1) n) → GSTSeedOneAffineWitness (c s / 3 + 4^(3^s) * gstNavigationConstant (s + 1) n)`.
11. L6166 `gst_oscillation_from_navigation` — the conclusion is literally its hypothesis `hnav` (pure adapter). The file states (L6162–6165) the generic oscillation for arbitrary R is false ("R = 7, N = 4, start = 1").
12. Comment-only open items: "THE CARDINAL WORLDS POSTULATES" L837–861 (Postulate I Bridge Signature for all j ≥ 2; Postulate II Valuation Bound "v2(n) <= ternaryLog3(n) + 3" for n ≥ 3^9: "the ONE remaining unknown tactic", i.e. unproved); "THE CARRY-SURVIVAL LEMMA — THE CONJECTURE SLOT" L2626–2641 (not declared; the former axiom `senge_straus_base3_power4` "has been DELETED").
13. `hTailF` of `erdos_ternary_2_universal_of_tailF` — the live crown's input binder (L115, L6748, L7588); its exact text is after line 10000 and was NOT read.
Quarantined (commented, not live): L6412–6749 (`gst_four_power_creation_certificate_inline`, `mul4_lift_gst_duality`, `erdos_ternary_2_even_universal`), L7462–7589 (second `erdos_ternary_2_even_universal`), L7347–7459 (Ω termination stack).

## D. THE REDUCTION CHAIN toward the target
Live chain as far as read (arrows mean "reduces to"; each open face is named):
1. Target (header L115): `erdos_ternary_2_universal_of_tailF (hTailF) : ∀ n ≥ 9, noTernaryTwo (2^n) = false` — INPUT-BOUND; the input `hTailF` is after line 10000 (unread).
2. Even case, a > 500 (live form L7959 `gst_navigation_witness_four_pow_div_three_of_prefix_one` for a ≡ 0 mod 3; the a ≡ 1 mod 3 step exists only in the quarantined L7552–7586 proof using `gst_pure_lift_or_forced_cascade` L4940): reduce to `GSTNavigationWitness (gstNavigationConstant (v3 a) (a / 3^(v3 a)))` via `gst_full_power_navigation_of_constant` L7951 and `gst_navigation_position_universal` L6092 (shift by s+1, L6048/L6067).
3. `gst_navigation_witness_all_of_prefix_one` L7944 ← hypothesis `GSTPrefixOneNavigationLift` L7595 (k = 1 lift).
4. `gst_residual_navigation_lift_of_prefix_one` L7924: prefix-one ⟹ `GSTResidualNavigationLift` L6004 (general k reduced to k = 1 by `gst_navigation_constant_mul3_pow_witness` L7907).
5. `gst_navigation_witness_all_of_residual` L6013: strong induction on b (peel b = 1 + 3^k m, L2586). Closed branches: b = 1 (L5880), b ≡ 2 mod 3 (L5209), large prefix (L5899), cut creations (L5744, 5765, 5775, 5798, 5806), `GSTOriginClosed` (L5988). Open face: `GSTResidualBoundary` L5974 = (s=1, r∈{1,2}, k∈{1,3} for r=2), (s=3, k ≤ 7 except closed), (s≥2, s≠3, k ≤ 4 except k=2,r=1).
6. `gst_residual_navigation_lift_of_omega_termination` L7066: #5 ⟸ `GSTResidualOmegaTermination` L7058 (no infinite bad Ω∞ orbit) — proof quarantined (L7440).
7. Ω∞ side: bad trace ⟺ seeded affine bad language (L7276) ⟹ U-potential bound (L9579) ⟹ terminal bound `24·X + 15 ≤ 5·3^K` (L9593) when `1 + 4·X < 3^K`; the only two negative jumps of the potential are the SURVIVE cells (L9435).
8. Weaker earlier face: `gst_navigation_witness_all_of_small_shift` L5930 ← `GSTSmallShiftNavigationLift` L5921.
Base: `modular_check_base` L3489 (5 ≤ a ≤ 500, kernel decide; hard exponents 93, 166, 237, 280, 387, 432, 496 need 16 columns). Congruence classes closed unconditionally: a ≡ 2 mod 3 (L728), a ≡ 6, 7 mod 9 (L732, L738), a ≡ 3 mod 27 (L742), a−1 = 3^s b with b ≡ 2 mod 3 (L3739), m ≡ 1,2,5,6,8 mod 9 cubes (L3621).
Universal laws used throughout: lte_identity L371, cascade_universal L461, digit_formula L2767, carry recurrence L4269, first-d2 carry < 2 (L4232), Happy-Gate duality L5127, creation ⟺ pure gate L4918.

## E. COMBINABLE LAWS (candidates; each is a composition of monolith statements, not itself stated there)
1. L1857 digit_two_cubic_shift + L4269 carry_propagation → the cubic shift is two carry steps through a 2-digit; generalise to any R with digit pattern 0…0 2.
2. L2427 cubic_h_creation_lift + L4918 creation⟺pure → creation witnesses of 4^m become pure gates for (4^m)^3.
3. L2914 has_two_one_plus_3pow_mul + L5220 gst_navigation_decomposition → for 3-free b, s ≥ 1: 4^(3^s b) has a digit 2 ⟺ gstNavigationConstant s b has one (clean iff, position shift s+1 via L6048).
4. L3110 cascade_lift + L5102/L5108 → NCP(b,k) is exactly "a Happy Gate of Nav(s,b) below column k"; restate cascade_lift with GSTNavigationWitness.
5. L3299 bridge_crossing_explicit + L7924 → the six residue classes lift through every k (not only s ≥ k+1).
6. L6890 Ω∞ equation + L8359 transfer_exact → per-step Paradox transfer of the parent = 3^(s+1+j)·(child digit).
7. L6830 energy conservation + L6917 origin_exact → gstInfiniteParadoxEnergy (s+k) (Nav(s+k,m)) j = 4^(3^(s+k) m) for all j.
8. L8066 event mirror + L8293 component mirror → "create" moves transfer future→past, "destroy" past→future; survive is the mirror-fixed active event (L8083).
9. L9401 bad⟺potential nondecrease + L9277 state from origin prefix → badness of vertex j depends only on n mod 3^(j+1).
10. L9593 terminal U-bound + L9148 carry < multiplier → a bad prefix-one trace forces 24·(c s/3 + 4^(3^s)·Nav(s+1,n)) + 15 ≤ 5·3^K whenever 1+4X < 3^K; combine with L8885 energy regeneration to bound Nav from below.
11. L9322 bad forbids 22 + L9336 word 12102 + c_stable values (L1226–1264: 1, 7=21₃, 16=121₃, 178=20121₃) → any tail whose low digits begin 1,2,1,0,2 cannot be completely bad.
12. L9628 additive law + L9680 modulus embedding + L9699 (Q 1 2 = 455) → Nav(1,b) mod 455 depends only on b mod 2; extend to m = 3^q via L8919.
13. L8973 prefix residue + L4091 hCreationCheck_univ → the creation witness for 5 ≤ k ≤ 500 is a function of k mod 3^(p+1).
14. L3795 carry equation + L4232 first-d2 carry < 2 → at the first 2-column the doubled digit is 2 (carry 0) or 0 (carry 1), never 1.
15. L7721 null_two_regenerates + L7891 two_two gate → after a NULL gate the next carry is 2, so a following 2 with one more 2 is forced happy.
16. L4303 carry_reset_after_d2 + L7728 plus_two_propagates → inside a run of ≥ 2 twos every 2 after the first is a gate (carry 3).
17. L4520 carry after zero + L4501 bridge forces non-one → a 0 after a 3-carry gives carry 1, and the bridge at 2k forces a non-1 digit between.
18. L4326 highest_d2_carry + L4347 bridge_carry_zero + L4520 → above the highest 2 the carry walks 3 → 1 → 0 before column 2k.
19. L627 mod_has_two + L2767 digit_formula → rows 0..s of 4^(3^s b) are the digits of b·c s (Theorem I form).
20. L500 cascade_universal_mod9 + L1786 → b ≡ 1 mod 9 gives digit 2 at column s+2 for every s ≥ 2.
21. L3604 four_pow_mod81 + L3621 cubic_lift_mod81 → cube law for m ≡ 1,2,5,6,8 mod 9 (residues 64,46,73,55,19).
22. L461 cascade_universal + L3479 carry_manifold_has_two + L3739 → a ≡ 1 mod 3, a−1 = 3^s b, b ≡ 2 mod 3 ⇒ 4^a loud.
23. L3353 parity_lemma + L1204 v2r_four_pow → v2r(4^a − 1) = 1 for a ≥ 1.
24. L371 lte_identity + L967 d_identity → the 3-adic cascade and the 2-adic dual tower are the two faces of 3 = 1 + 2.
25. L2586 cascade_terminates + L5378 general recurrence → Nav(s, 1+3^k m) = c s + 3^k·4^(3^s)·Nav(s+k, m) for the peeled b.
26. L8688 mul3_pow_atomic + L8674 witness of mul_three_pow → GSTNavigationWitness (Nav(s, 3^r m)) ⟺ GSTNavigationWitness (Nav(s+r, m)).
27. L8885 energy regeneration + L8767 natural-origin step → one affine transducer step per ternary trit of the origin.
28. L8828 phase wrap + L8848 low-prefix bands → the three-phase orbit (seeds 0,1,2) occupies disjoint carry bands when D ≥ 9.
29. L7796 shared-information equation + L7855 null low quarter + L7868 plus high quarter → child gate type decides the quarter of the parent information state.
30. L7690 seeded bad shift + L7744 child reindex → a bad seeded trace stays bad under every ternary cut with its accumulated seed.
31. L5251 orthogonal origin split + L8282 Paradox split → same decomposition with t = s, T = Nav(s,b): origin 1, future 3^(s+1+j)·(T/3^j), past 3^(s+1)·(T mod 3^j).
32. L6092 position universal + L7951 full-power navigation + L6048 digit shift → gates of 4^(3^s b) above column s are exactly gates of Nav(s,b).
33. L4146 quiet bound + L1188 three_pow_gt_two_pow → archimedean ceiling: a quiet tail below q is ≤ (3^q − 1)/2, while 3^(n−3) > 2^n.
34. L6973 gate zero closes parent + L7108 zero of transportable child → child gate inside a zero block gives a parent gate and kills the bad trace (L7138).
35. L8548 + L8586 → no parent witness ⟺ Ω∞ bad trace (prefix one), an iff.
36. L9290 gate from origin prefix + L8461 gate below ceiling → every child gate lies at j < Nav(s+1,n)+1 and is determined by n mod 3^(j+1).
37. L7780 block memory + L7304 block echo → the second-order term c s·T is remembered in the affine carry after a 3^k cut.
38. L8504 digit-0 bad descends + L7247 origin parameter strict → bad traces descend along b → b/3 with decreasing parameter (well-founded).
39. L8519 + L8531 + L8504 → every completely bad Nav(s,b) with s ≥ 2 reduces to a bad Nav(s', b') with b' ≡ 1 mod 3, b' > 1 (the residual face).
40. L9458 telescoped bound + L9864 information bridge null → the bad-prefix potential sum terminates at the bridge depth 2N.
41. Carry laws with residue 21 and 63 (mod 81): c_stable 4 = 16, 16⁻¹ ≡ 76 mod 81; b ≡ 21·76 ≡ 57 and b ≡ 63·76 ≡ 9 (mod 81), both ≡ 0 mod 3 — so 21 and 63 are reached only through the b ≡ 0 mod 3 branch (L5815 mul3, L1670 seven_mul_three_pow_has_two). [EVIDENCE: hand arithmetic]
42. L5203 Nav mod 3 = b mod 3 + L4996 GSTBadPair → the origin vertex is good (carry 0, digit 1 or 2); a bad trace must leave NULL at its first 2 and can only return via a 0 digit (L4520).
43. L5127 Happy-Gate duality + L7040 no bad trace ⟺ zero set nonempty → "Nav has a gate" ⟺ "the Ω zero set of every parent is nonempty".
44. L4759–4781 spaces + L4970 transition table → the carry automaton is a 4-state transducer; a loud word with no gate is a word accepted at every vertex (bad language).

## F. TACTICS (GSTTactic.lean, 160 lines) — partially inspected
Seen (L4–46 of GSTTactic.lean): `nat_lt_four_cases (n) (hn : n < 4)`, `nat_lt_three_cases (d) (hd : d < 3)`, `nat_succ_lt_or_eq`, `nat_lt_four_imp_eq_two`, `nat_lt_four_imp_one_or_two`, `gst_three_ne_zero : (3 : Nat) ≠ 0`,
`carry3_at_bridge_contradicts (R N)`, and predicates `is_gst_positive`, `is_alt_negative`, `is_null_space` (carry 3 / 1,2 / 0). Usage in the monolith: `nat_lt_four_cases` at L4958 and L8115;
`gst_carry_cases`, `gst_digit_cases` at L4990–4991 and L5005–5006; the quarantined block (L6189–6208) uses `nat_lt_four_imp_one_or_two`, `nat_succ_lt_or_eq`, `gst_three_ne_zero`, `nat_lt_of_add_one_le`.
The rest of GSTTactic.lean (L47–160) and the macros it defines were not read. Proofs in the read part otherwise use `omega`, `decide`, `simp`, `norm_num`, `nlinarith` (L6952), `aesop` (quarantined), `ring`/`ring_nf`, and `Nat.*` lemmas.
