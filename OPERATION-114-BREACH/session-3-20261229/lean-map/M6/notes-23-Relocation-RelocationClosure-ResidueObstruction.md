# GSTGraphV2FourPowerRelocation.lean (280 lines) PASS | imports: GSTGraphV2NonlocalCascade, GSTGraphV2CanonicalEscape, GSTGraphV2CanonicalInfiniteCycle, GSTGraphV2CanonicalTerminalExtinctionProbe, GSTFinalPurePowerResidueTransplant | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- def FourPowerHappyPropagation : Prop := ∀ K p : Nat, 8 ≤ K → 1 ≤ p → HappyCell (graph 1 K p).seven.carry (graph 1 K p).seven.digit → ∃ q : Nat, 1 ≤ q ∧ HappyCell (graph 1 (K+1) q).seven.carry (graph 1 (K+1) q).seven.digit [L22]
- theorem graph_happy_iff_consecutive_digit_two (E t p : Nat) : HappyCell (graph E t p).seven.carry ..digit ↔ (graph E t p).seven.digit = 2 ∧ (graph E (t+1) p).seven.digit = 2 [L31]
- theorem four_power_happy_iff_consecutive_digit_two (K p : Nat) : GSTCanonicalTailStateIso.HappyCell (carry4 (4^K) p) (digit3 (4^K) p) ↔ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2 [L77]
- def FourPowerCanonicalHappyTarget : Prop := ∀ K : Nat, 5 ≤ K → K ≠ 7 → ∃ p : Nat, 1 ≤ p ∧ GSTCanonicalTailStateIso.HappyCell (carry4 (4^K) p) (digit3 (4^K) p) [L96]
- def FourPowerDigitOverlap : Prop := ∀ K : Nat, 5 ≤ K → K ≠ 7 → ∃ p : Nat, 1 ≤ p ∧ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2 [L104]
- theorem four_power_canonical_target_iff_digit_overlap : FourPowerCanonicalHappyTarget ↔ FourPowerDigitOverlap [L111]
- theorem four_power_digit_overlap_base_5 (row 2) [L122]; _base_6 (row 2) [L131]; _base_8 (row 4) [L140]
- theorem four_power_exponent_trit_lift (p m a : Nat) (ha : a < 3) : digit3 (4^(m + a*3^p)) (p+1) = (digit3 (4^m) (p+1) + a) % 3 [L151]
- def fourPowerSupportCutoff (K : Nat) : Nat := 4^(K+2) + 1 [L162]
- theorem four_power_support_cutoff_pow_lt (K : Nat) : 4^((K+1)+1) < 3^(fourPowerSupportCutoff K) [L175]
- theorem four_power_digit_zero_at_support_cutoff (K : Nat) : digit3 (4^(K+1)) (fourPowerSupportCutoff K) = 0 [L185]
- theorem four_power_graph_neutral_at_support_cutoff (K : Nat) : (graph 1 (K+1) (fourPowerSupportCutoff K)).seven.carry = 0 ∧ ..digit = 0 [L198]
- theorem latent_vertical_future_packet (K p : Nat) (hNext : (graph 1 (K+1) (p+1)).seven.carry = 3) : let C r := carry at (p+1+r); let d r := digit at (p+1+r); C 0 = 3 ∧ (∀ r, C r < 4) ∧ (∀ r, d r < 3) ∧ (∀ r, nextCarry (C r) (d r) = C (r+1)) [L211]
- theorem future_bad_of_no_relocated_happy (K p : Nat) (hNoRelocated : ¬ ∃ q, 1 ≤ q ∧ HappyCell (graph 1 (K+1) q) ..) : ∀ r, ¬ HappyCell (graph 1 (K+1) (p+1+r)) .. [L238]
Purpose: the Graph-V2 form of the induction edge (FourPowerHappyPropagation, an OPEN target); Happy = consecutive digit-2 overlap on the unit sheet; symbolic support cutoff where the sheet is neutral.

# GSTGraphV2FourPowerRelocationClosure.lean (114 lines) FAIL — line 24:62: error: Type mismatch | imports: GSTGraphV2FourPowerRelocation, GSTInfiniteFourPowerNavigation, GSTGraphV2FourPowerForcingBridge | same opts | namespace same | sorry 0 native_decide 0
- theorem four_power_happy_propagates : FourPowerHappyPropagation [L20]   <-- FAILS (L24): calls `GSTInfiniteFourPowerNavigation.four_power_happy_ge_three (K+1) (by omega)` WITHOUT the first argument `hClimb : four_power_happy_climb`
- theorem four_power_happy_base_5 / _base_6 / _base_8 : HappyCell witnesses [L30, L42, L54]
- theorem four_power_happy_all_from_eight (K : Nat) (hK : 8 ≤ K) : ∃ p, 1 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p) [L69]   (same missing-argument call at L76)
- theorem four_power_graph_forcing : FourPowerGraphForcing [L83]   (depends on the failing theorem)
- theorem four_power_creation_master : FourPowerCreationMaster [L96]
FAIL analysis (L24, col 62 = the `(by omega)` argument): `four_power_happy_ge_three` has signature `(hClimb : four_power_happy_climb) (k : Nat) (hk : 8 ≤ k)` (GSTInfiniteFourPowerNavigation.lean L148), so the file feeds `K+1` into the climb slot and `by omega` into the exponent slot — type mismatch. One-line repair plausible: NO without weakening — the theorems `four_power_happy_propagates`, `four_power_happy_all_from_eight`, `four_power_graph_forcing`, `four_power_creation_master` are stated UNCONDITIONALLY but can only hold under the open climb hypothesis; a correct version must add `(hClimb : four_power_happy_climb)` to each statement (as DirectExistenceFromHappy does).

# GSTGraphV2FourPowerResidueObstruction.lean (183 lines) PASS | imports: GSTGraphV2FourPowerRelocation | same opts | namespace same | sorry 0 native_decide 0
- theorem digit3_eq_of_mod_next (R S p : Nat) (hmod : R % 3^(p+1) = S % 3^(p+1)) : digit3 R p = digit3 S p [L14]  (digit3 = GSTCanonicalSevenAxisBridge.digit3)
- theorem pow4_digit_period (p K u : Nat) : digit3 (4^(K + 3^p*u)) p = digit3 (4^K) p [L44]
- theorem row_two_overlap_of_mod9_five_or_six (L : Nat) (hres : L % 9 = 5 ∨ L % 9 = 6) : digit3 (4^L) 2 = 2 ∧ digit3 (4^(L+1)) 2 = 2 [L54]
- theorem row_two_overlap_iff_mod9_five_or_six (L : Nat) : (digit3 (4^L) 2 = 2 ∧ digit3 (4^(L+1)) 2 = 2) ↔ (L % 9 = 5 ∨ L % 9 = 6) [L93]
- theorem no_common_two_forbids_mod9_five_six (K) (hNo : ¬ ∃ p, 1 ≤ p ∧ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2) : K % 9 ≠ 5 ∧ K % 9 ≠ 6 [L131]
- theorem no_relocated_happy_forbids_mod9_five_six (K : Nat) (hNo : ¬ ∃ q, 1 ≤ q ∧ HappyCell (graph 1 (K+1) q).seven.carry ..digit) : (K+1) % 9 ≠ 5 ∧ (K+1) % 9 ≠ 6 [L148]
Purpose: the DirectResidue spine re-proven on the Graph-V2 digit (handwritten LTE); a sheet K+1 with no Happy cell avoids residues 5, 6 mod 9.
