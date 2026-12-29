# M4 running notes — laws read in full (exact statements copied from the files)

## ker07-snapshot/Solution.lean (42 lines; def 1, theorem 2, axiom 0, sorry 0, native_decide 0) — READ IN FULL
- imports ErdosTernary2.
- def noTernaryDigitTwo (n : Nat) : Bool := if n = 0 then true else if n % 3 = 2 then false else noTernaryDigitTwo (n / 3)
- theorem noTernaryDigitTwo_eq_noTernaryTwo (n : Nat) : noTernaryDigitTwo n = noTernaryTwo n
- theorem erdos_ternary_2 : ∀ n : Nat, 9 ≤ n → noTernaryDigitTwo (2^n) = false   (proof: rewrite + `erdos_ternary_2_universal n hn`)
- OBSTRUCTION: `erdos_ternary_2_universal` is declared in NO Lean file of the snapshot (0 of 774) nor of the root;
  it exists only as text inside .github/workflows/sol_direct_finish.yml and sol_direct_finish_v2.yml.

## ker07-snapshot/Challenge.lean (28 lines; def 1, theorem 1, sorry 1) — READ IN FULL
- import Mathlib
- def noTernaryDigitTwo (same recursion)
- theorem erdos_ternary_2 : ∀ n : Nat, 9 ≤ n → noTernaryDigitTwo (2^n) = false := by sorry     <-- the challenge, open

## ker07-snapshot/ErdosTernary2.lean (641 lines, 30,729 bytes; theorem-decl 16, def 8) — READ IN FULL (lines 1-642)
- CORRUPT: invalid UTF-8 from byte 15715 = line 381; 242 of 641 lines contain control bytes (binary junk 381-641).
  Header claims "8290 lines, 0 sorry, 0 native_decide", "PROVEN", and "AXIOM AUDIT: [propext, choice, Quot.sound, unknown tactic]".
  None of erdos_ternary_2_universal / erdos_ternary_2_odd_universal / bridge_crossing_explicit / cascade_lift / tdt_mod3_2 /
  bounded_erdos_ternary_2 / modular_depth_60 is declared in it (or anywhere in the snapshot).
- set_option maxRecDepth 10000000 ; set_option maxHeartbeats 100000000 (lines 85-86 and 90-91) — far beyond 10x defaults.
- import GSTTactic; import Mathlib.Tactic.Linarith
- def noTernaryTwo (n : Nat) : Bool  (same recursion as noTernaryDigitTwo)
- def noTernaryTwoStruct : Nat → Nat → Bool | _, 0 => true | n, k+1 => if n = 0 then true else if n % 3 = 2 then false else noTernaryTwoStruct (n / 3) k
- theorem noTernaryTwo_eq_struct (n k : Nat) (hk : n + 1 ≤ k) : noTernaryTwo n = noTernaryTwoStruct n k
- def hasTernaryTwo (n) : Bool := if n = 0 then false else if n % 3 = 2 then true else hasTernaryTwo (n / 3)
- def hasTernaryTwoStruct : Nat → Nat → Bool | _, 0 => false | n, k+1 => ...
- def hasD2AtPos (R p : Nat) : Bool := (R / 3^p) % 3 = 2
- def carryAtPos (R p : Nat) : Nat := if p = 0 then 0 else (4 * (R % 3^p)) / 3^p
- theorem carryAtPos_bound (R p : Nat) : carryAtPos R p < 4
- theorem carryAtPos_one_mod3_0 (R) (h : R % 3 = 0) : carryAtPos R 1 = 0 ; _mod3_1 → = 1 ; _mod3_2 → = 2
- syntax "infinity" : tactic  (macro: first | rfl | rw [hasTwoInFirstK_eq_struct] | rw [noTernaryTwo_eq_struct] | rw [hasTernaryTwo_eq_struct] | decide)  — hasTernaryTwo_eq_struct was REMOVED (line 157) and hasTwoInFirstK_eq_struct is not defined in this file.
- theorem gst_decide_survival (R : Nat) (h : R % 3 = 2) : hasTernaryTwo (4 * R) = true
- def c : Nat → Nat := fun j => match j with | 0 => 7 | 1 => 7 | j+2 => c (j+1) + 3^(j+2) * (c (j+1))^2 + 3^(2*(j+1)+1) * (c (j+1))^3    (the cascade cubic)
- def powMod (b e m : Nat) : Nat ; theorem powMod_eq (b e m) (hm : 0 < m) : powMod b e m = b^e % m
- theorem mul_pow_local (a b n : Nat) : (a * b)^n = a^n * b^n
- theorem cubic_expansion (a : Nat) : (1 + a)^3 = 1 + 3*a + 3*a*a + a*a*a
- theorem c_recursion (s : Nat) (hs : 1 ≤ s) : c (s+1) = c s + 3^(s+1) * (c s)^2 + 3^(2*s+1) * (c s)^3
- theorem lte_cubic_step (s : Nat) (hs : 1 ≤ s) : (1 + 3^(s+1) * c s)^3 = 1 + 3^(s+2) * c (s+1)
- theorem lte_identity (j : Nat) (hj : 1 ≤ j) : 4^(3^j) = 1 + 3^(j+1) * c j          [LAW ABOUT 4^: the LTE identity]
- theorem pow3_mod9 (j) (hj : 2 ≤ j) : 3^j % 9 = 0 ; theorem mul_pow3_mod9 (j k) (hj : 2 ≤ j) : (3^j * k) % 9 = 0
- theorem add_mod_drop2 (x a b m) (ha : a % m = 0) (hb : b % m = 0) : (x + a + b) % m = x % m
- theorem c_mod9_all : ∀ k : Nat, c (k+1) % 9 = 7 := by  (proof CUT at line 380; rest of file is binary junk)   [c(j) ≡ 7 mod 9]
- Root monolith for comparison (git grep only): 18,525 lines, valid UTF-8, 844 theorem decls, 0 sorry, 2 native_decide;
  lte_identity at root line 371, c_mod9_all at root line 413.

## ker07-snapshot/GSTTactic.lean (215 lines; theorem 14, def 3, axiom 0, sorry 0) — READ IN FULL
- import Lean.Elab.Tactic; import Lean.Meta.Basic   (core only)
- theorems nat_lt_four_cases, nat_lt_three_cases, nat_succ_lt_or_eq, nat_lt_four_imp_eq_two, nat_lt_four_imp_one_or_two,
  gst_three_ne_zero, carry3_at_bridge_contradicts (R N) (hC1_3 : (4*(R%3^N))/3^N = 3) (h_bridge : (4*(R%3^N))/3^N = 0) : False
- def is_gst_positive (R p : Nat) : Prop := (4 * (R % 3^p)) / 3^p % 3 = 0     (GST+ space: carry 0 or 3; d2 SURVIVES)
- def is_alt_negative (R p : Nat) : Prop := (4 * (R % 3^p)) / 3^p % 3 ≠ 0     (ALT- space: carry 1 or 2; d2 CASCADES)
- def is_null_space (R p : Nat) : Prop := (4 * (R % 3^p)) / 3^p = 0           (NULL space: absorbing)
- theorem bridge_is_null_space (R N) (h_bridge : (4*(R%3^N))/3^N = 0) : is_null_space R N
- theorem gst_or_alt (R p : Nat) : is_gst_positive R p ∨ is_alt_negative R p
- theorem null_imp_gst_positive (R p) (h_null : is_null_space R p) : is_gst_positive R p
- theorem witness_is_gst_positive (R p) (hd2 : R / 3^p % 3 = 2) (hc0 : (4*(R%3^p))/3^p % 3 = 0) : is_gst_positive R p
- theorem cascade_is_alt_negative (R p) (hd2 : R / 3^p % 3 = 2) (hc_ne0 : ... % 3 ≠ 0) : is_alt_negative R p
- theorem nat_lt_of_add_one_le (n m) (h : n + 1 ≤ m) : n < m ; nat_lt_succ_of_le' (n m) (h : n ≤ m) : n < m + 1
- elab "gst_omega" : tactic ; syntax gst_carry_cases / gst_digit_cases / gst_carry_eq_cases / gst_origin_residue_cases

## workbench/SolOmegaSurgery.lean (183 lines; theorem 10, def 5) — READ IN FULL (from line 14; 1-13 are the git label)
- import ErdosTernary2 (root monolith needed; snapshot copy is corrupt). set_option maxRecDepth 10000000 / maxHeartbeats 100000000 (lines 25-26).
- inductive GSTOmegaEvent := create | destroy | survive | neither
- def gstOmegaParentOutputDigit (w : GSTOmegaState) : Nat := gstOutputDigit w.parentCarry w.parentDigit
- def gstOmegaEventOfState (w) : GSTOmegaEvent := let d := w.parentDigit; let e := gstOmegaParentOutputDigit w; if d = 2 then (if e = 2 then .survive else .destroy) else (if e = 2 then .create else .neither)
- def gstOmegaEvent (s k m j : Nat) : GSTOmegaEvent := gstOmegaEventOfState (gstOmega s k m j)
- theorem gst_omega_event_survive_iff_raw (w) : gstOmegaEventOfState w = .survive ↔ w.parentDigit = 2 ∧ gstOmegaParentOutputDigit w = 2
- def GSTOmegaEvent.mirror : create↔destroy, survive↦survive, neither↦neither ; def GSTOmegaEvent.Active : create/destroy/survive → True, neither → False
- theorem gst_omega_event_mirror_involutive : Function.Involutive GSTOmegaEvent.mirror
- theorem gst_omega_active_mirror_fixed_iff_survive (e) : e.Active ∧ e.mirror = e ↔ e = .survive
- theorem gst_omega_active_nonfixed_iff_create_or_destroy (e) : e.Active ∧ e.mirror ≠ e ↔ e = .create ∨ e = .destroy
- theorem gst_omega_prefix_one_parentCarry_lt_four (s n j) (hs : 1 ≤ s) : (gstOmega s 1 n j).parentCarry < 4
- theorem gst_omega_prefix_one_survive_implies_gate (s n j) (hs : 1 ≤ s) (hsurvive : gstOmegaEvent s 1 n j = .survive) : (gstOmega s 1 n j).parentDigit = 2 ∧ (parentCarry = 0 ∨ parentCarry = 3)
- theorem gst_omega_prefix_one_gate_implies_survive (s n j) (hgate : parentDigit = 2 ∧ (parentCarry = 0 ∨ parentCarry = 3)) : gstOmegaEvent s 1 n j = .survive
- theorem gst_omega_prefix_one_survive_iff_gatePolynomial_zero (s n j) (hs : 1 ≤ s) : gstOmegaEvent s 1 n j = .survive ↔ GSTOmegaGatePolynomial (gstOmega s 1 n j) = 0
- theorem gst_omega_prefix_one_active_fixed_iff_gate_zero (s n j) (hs : 1 ≤ s) : (event).Active ∧ (event).mirror = event ↔ GSTOmegaGatePolynomial (gstOmega s 1 n j) = 0
- theorem gst_prefix_one_bad_implies_no_survive (s n) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : ∀ j, gstOmegaEvent s 1 n j ≠ .survive
- uses from the monolith: gstOmega, gstOmegaState, gstOutputDigit, gstCarry, gstCarry_lt_four, gstNavigationConstant, GSTOmegaGatePolynomial, GSTOmegaInfiniteBadTrace,
  gst_omega_parent_projection, gst_omega_gate_polynomial_zero_iff, gst_omega_universal_equation, gst_omega_origin_exact, gst_omega_paradoxEnergy_succ,
  gst_omega_affine_tail_block_echo, gst_omega_childZeroSet_nonempty_of_navigation_witness, gst_omega_infiniteBadTrace_iff_seededAffine

## workbench/SolOmegaAK.lean (222 lines; theorem 12, def 10) — READ IN FULL
- import SolOmegaSurgery
- def GSTOmegaMirrorFixedAt (s n j) : Prop := (gstOmegaEvent s 1 n j).mirror = gstOmegaEvent s 1 n j
- def GSTOmegaActiveAt (s n j) : Prop := (gstOmegaEvent s 1 n j).Active
- def GSTOmegaFreeMirrorAt (s n j) : Prop := GSTOmegaActiveAt s n j ∧ ¬ GSTOmegaMirrorFixedAt s n j
- theorem gst_omega_freeMirror_iff_create_or_destroy (s n j) : GSTOmegaFreeMirrorAt s n j ↔ gstOmegaEvent s 1 n j = .create ∨ gstOmegaEvent s 1 n j = .destroy
- structure GSTPrefixOneOmegaData (s n) where childGateIndex : Nat; childGate : (gstOmega s 1 n childGateIndex).childDigit = 2 ∧ (childCarry = 0 ∨ childCarry = 3);
    energyExact : ∀ j, (gstOmega s 1 n j).paradoxEnergy = 4^(3^(s+1)*n); energyConserved : ∀ j, paradoxEnergy (j+1) = paradoxEnergy j;
    omegaStepExact : ∀ j, gstOmega s 1 n (j+1) = gstOmegaStep (4^(3^s)) (gstOmega s 1 n j);
    echoExact : c s / 3 + 4^(3^s) * gstNavigationConstant (s+1) n = c s / 3 + gstNavigationConstant (s+1) n + 3^(s+1) * c s * gstNavigationConstant (s+1) n
- noncomputable def gst_prefix_one_omegaData (s n) (hs : 1 ≤ s) (hchild : GSTNavigationWitness (gstNavigationConstant (s+1) n)) : GSTPrefixOneOmegaData s n
- theorem gst_prefix_one_bad_implies_active_free (s n) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : ∀ j, GSTOmegaActiveAt s n j → GSTOmegaFreeMirrorAt s n j
- theorem gst_prefix_one_bad_active_is_create_or_destroy (s n) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 n) (j) (hActive : GSTOmegaActiveAt s n j) : gstOmegaEvent s 1 n j = .create ∨ gstOmegaEvent s 1 n j = .destroy
- def gstParadoxOrigin : Nat := 1 ; def gstParadoxFuture (t T j) : Nat := 3^(t+1+j) * (T / 3^j) ; def gstParadoxPast (t T j) : Nat := 3^(t+1) * (T % 3^j)
- theorem gst_infinite_paradox_energy_split (t T j) : gstInfiniteParadoxEnergy t T j = gstParadoxOrigin + gstParadoxFuture t T j + gstParadoxPast t T j  (rfl)
- inductive GSTParadoxComponent := origin | future | past ; def .mirror (future↔past, origin↦origin)
- theorem gst_paradox_component_mirror_involutive : Function.Involutive GSTParadoxComponent.mirror
- theorem gst_paradox_component_fixed_iff_origin (x) : x.mirror = x ↔ x = .origin
- def gstParadoxComponentValue (t T j) : GSTParadoxComponent → Nat
- theorem gst_paradox_energy_as_components (t T j) : gstInfiniteParadoxEnergy t T j = Value .origin + Value .future + Value .past
- def gstParadoxTransfer (t T j) : Nat := 3^(t+1+j) * gstDigit T j
- theorem gst_paradox_future_transfer (t T j) : gstParadoxFuture t T j = gstParadoxFuture t T (j+1) + gstParadoxTransfer t T j
- theorem gst_paradox_past_transfer (t T j) : gstParadoxPast t T (j+1) = gstParadoxPast t T j + gstParadoxTransfer t T j
- theorem gst_paradox_transfer_exact (t T j) : (both of the above) ∧ ...
- theorem gst_paradox_transfer_pos_of_digit_two (t T j) (hd : gstDigit T j = 2) : 0 < gstParadoxTransfer t T j
- theorem gst_prefix_one_child_transfer_pos (s n) (data : GSTPrefixOneOmegaData s n) : 0 < gstParadoxTransfer (s+1) (gstNavigationConstant (s+1) n) data.childGateIndex

## workbench/SolOmegaOccurrence.lean (103 lines; theorem 6, def 1) — READ IN FULL (from line 14)
- import SolOmegaAK
- def gstPrefixOneTail (s n) : Nat := c s / 3 + 4^(3^s) * gstNavigationConstant (s+1) n      [exact affine tail, prefix-one Ω orbit]
- theorem gst_prefix_one_parent_output_is_seeded_mirror_digit (s n j) (hs : 1 ≤ s) : gstOmegaParentOutputDigit (gstOmega s 1 n j) = gstDigit (1 + 4 * gstPrefixOneTail s n) j
- theorem gst_prefix_one_survive_iff_shared_seeded_two (s n j) (hs : 1 ≤ s) : gstOmegaEvent s 1 n j = .survive ↔ gstDigit (gstPrefixOneTail s n) j = 2 ∧ gstDigit (1 + 4 * gstPrefixOneTail s n) j = 2
- theorem gst_nat_lt_three_pow_succ (T) : T < 3^(T+1)
- theorem gstDigit_eq_zero_above_nat_ceiling (T j) (hj : T + 1 ≤ j) : gstDigit T j = 0
- theorem gst_prefix_one_no_child_gate_above_ceiling (s n j) (hj : gstNavigationConstant (s+1) n + 1 ≤ j) : ¬ ((gstOmega s 1 n j).childDigit = 2 ∧ (childCarry = 0 ∨ childCarry = 3))
- theorem gst_prefix_one_child_gate_below_ceiling (s n j) (hgate : childDigit = 2 ∧ (childCarry = 0 ∨ = 3)) : j < gstNavigationConstant (s+1) n + 1

## workbench/SolOriginDescent.lean (91 lines; theorem 6, def 1) — READ IN FULL (from line 14)
- import SolOmegaSurgery ; set_option maxRecDepth 10000000 / maxHeartbeats 100000000 (lines 22-23)
- def GSTCompleteBadTrace (R) : Prop := ∀ j, GSTBadPair (gstCarry R j) (gstDigit R j)
- theorem gst_no_navigation_of_complete_bad (R) (hbad : GSTCompleteBadTrace R) : ¬ GSTNavigationWitness R
- theorem gst_complete_bad_of_no_navigation (R) (hno : ¬ GSTNavigationWitness R) : GSTCompleteBadTrace R
- theorem gst_origin_digit0_bad_descends (s m) (hs : 1 ≤ s) (hbad : GSTCompleteBadTrace (gstNavigationConstant s (3*m))) : GSTCompleteBadTrace (gstNavigationConstant (s+1) m)
- theorem gst_origin_digit2_bad_impossible (s b) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb2 : b % 3 = 2) (hbad : GSTCompleteBadTrace (gstNavigationConstant s b)) : False
- theorem gst_origin_one_bad_impossible (s) (hs : 2 ≤ s) (hbad : GSTCompleteBadTrace (gstNavigationConstant s 1)) : False
- theorem gst_origin_digit0_parameter_decreases (m) (hm : 1 ≤ m) : m < 3*m
- monolith laws used: gstNavigationWitness_iff_not_badTrace, gstBadTrace_of_no_navigation_witness, gst_navigation_constant_mul3_witness,
  gst_navigation_constant_b2_witness, gst_navigation_constant_one_witness_all

# BRANCH FILES (read in full from the end of the chronological label; exact statements of ALL laws are in catalogue.tsv)
## 02_sol_ancient/InformationDescentScratch.lean (284 l; th 18, def 4) READ. import Mathlib.
- def gstCarryS R p := (4 * (R % 3^p)) / 3^p ; def gstDigitS R p := R / 3^p % 3 ; def gstStepCarryS C d := (C + 4*d) / 3 ; def gstAffineMulCarryS A z T p := (z + A * (T % 3^p)) / 3^p
- thm gstCarryS_forward_exact_all (R p) : gstCarryS R (p+1) = gstStepCarryS (gstCarryS R p) (gstDigitS R p)      [ODOMETER of the carry]
- thm gst_null_two_regeneratesS (R p) (hC : gstCarryS R p = 0) (hd : gstDigitS R p = 2) : gstCarryS R (p+1) = 2
- thm gst_plus_two_propagatesS (R p) (hC : gstCarryS R p = 3) (hd : gstDigitS R p = 2) : gstCarryS R (p+1) = 3
- thm gst_seeded_affine_carry_semigroupS (D X q j) : gstAffineMulCarryS 4 D X (q+j) = gstAffineMulCarryS 4 (gstAffineMulCarryS 4 D X q) (X / 3^q) j
- thm gst_seeded_affine_digit_shiftS (X q j) : gstDigitS X (q+j) = gstDigitS (X / 3^q) j
- thm gst_child_carry_reindex_seededS (T q j) : gstCarryS T (q+j) = gstAffineMulCarryS 4 (gstCarryS T q) (T / 3^q) j
- thm gst_child_state_reindex_seededS, gst_parent_state_reindex_seededS (D X q j) : digit shift ∧ semigroup
- thm gst_child_gate_reindex_seededS (T q) (hgate : gstDigitS T q = 2 ∧ (gstCarryS T q = 0 ∨ gstCarryS T q = 3)) : gstDigitS (T / 3^q) 0 = 2 ∧ (seeded carry at 0 = 0 ∨ = 3)
- thm gst_affine_block_memoryS (z A c D T) (hD : 0 < D) (hA : A = 1 + D*c) : (z + A * (T % D)) / D = c * (T % D) + (z + T % D) / D
- thm gst_affine_tail_div_decompositionS (z A T q) : (z + A*T) / 3^q = gstAffineMulCarryS A z T q + A*(T / 3^q)
- thm gst_shared_information_carry_equationS (A z T q) : gstAffineMulCarryS A (1 + 4*z) (4*T) q + A * gstCarryS T q = gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q
- thm gst_affine_carry_lt_multiplierS (A z T q) (hA : 0 < A) (hz : z < A) : gstAffineMulCarryS A z T q < A
- thm gst_gst_offsets_lt_multiplierS (D c) (hD : 9 ≤ D) (hc : 1 ≤ c) : c / 3 < 1 + D*c ∧ 1 + 4*(c / 3) < 1 + D*c
- thm gst_shared_information_null_low_quarterS (A z T q) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hnull : gstCarryS T q = 0) : gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q < A
- thm gst_shared_information_plus_high_quarterS (... hplus : gstCarryS T q = 3) : 3*A ≤ [same sum] ∧ [same sum] < 4*A
- thm gstAffineS_forward_exact_all (D X p) : gstAffineMulCarryS 4 D X (p+1) = gstStepCarryS (gstAffineMulCarryS 4 D X p) (gstDigitS X p)
- thm gst_two_two_forces_happy_gateS (D X p) (hC : gstAffineMulCarryS 4 D X p < 4) (hd0 : gstDigitS X p = 2) (hd1 : gstDigitS X (p+1) = 2) : (digit p = 2 ∧ carry p ∈ {0,3}) ∨ (digit (p+1) = 2 ∧ carry (p+1) ∈ {0,3})   [22 is a universal synchronizer]

## 07_sol_former/HandwrittenOmegaOperatorScratch.lean (274 l; th 18, def 8) READ. imports OmegaSpacetimeScratch, CanonicalPrefixScratch.
- def gstOmegaNaturalTransferS t T i := 3^(t+1+i) * gstDigitS T i ; gstOmegaNaturalFutureS t T i := 3^(t+1+i) * (T / 3^i) ; gstOmegaNaturalPastS t T i := 3^(t+1) * (T % 3^i)
- thm gst_omega_natural_transfer_prefixS (t T K) : ∑ i in range K, Transfer = 3^(t+1) * (T % 3^K) ; _totalS (t T) : ∑ i in range (T+1) = 3^(t+1) * T ; _is_energyS : 1 + ∑ = gstOmegaPressureEnergyS t T
- thm gst_handwritten_navigation_omega_budgetS (Q) (hQ : GSTCanonicalOriginEnergyS Q) (t n) (ht : 1 ≤ t) : 1 + ∑ i in range (Q t n + 1), gstOmegaNaturalTransferS t (Q t n) i = 4^(3^t * n)   [POWER OF 4]
- thm gst_handwritten_prefix_one_omega_budgetS (Q) (hQ) (s n) (hs : 1 ≤ s) : 1 + ∑ i in range (Q (s+1) n + 1), Transfer (s+1) (Q (s+1) n) i = 4^(3^(s+1) * n)   [POWER OF 4]
- thm gst_omega_natural_transfer_pos_of_big2S (t T i) (hd : gstDigitS T i = 2) : 0 < Transfer ; _zero_above_ceilingS (hi : T+1 ≤ i) : Transfer = 0
- thm gst_handwritten_child_gate_packet_and_energyS (s T i) (hs : 1 ≤ s) (hgate : digit = 2 ∧ carry ∈ {0,3}) : 0 < Transfer (s+1) T i ∧ (let U := 1 + 3^(s+2) * T; gstDigitS U (s+2+i) = 2 ∧ gstCarryS U (s+2+i) ∈ {0,3})
- thm gst_omega_natural_energy_splitS (t T i) : gstOmegaPressureEnergyS t T = 1 + Future + Past ; _future_transferS ; _past_transferS ; _simultaneous_transferS
- def gstOriginNaturalTritS n t := n / 3^t % 3 ; thm gst_origin_phase_prefixS (s n K) : ∑ t<K, 3^(s+t) * trit = 3^s * (n % 3^K) ; _totalS (s n) : ∑ t<n+1 = 3^s * n
- thm gst_origin_phase_reconstructs_energyS (s n) : 4^(∑ t in range (n+1), 3^(s+t) * gstOriginNaturalTritS n t) = 4^(3^s * n)   [POWER OF 4]
- def gstOriginRemainingUS t n := 4^(3^t * n) ; gstOriginConsumedPhaseS t n := 4^(3^t * (n % 3)) ; gstOriginMultiplierStepS M t n := M * ConsumedPhase ; gstOriginConsumedPrefixUS t n K := 4^(3^t * (n % 3^K))
- thm gst_origin_simultaneous_mul_divS (M t n) : M * Remaining t n = MultiplierStep M t n * Remaining (t+1) (n/3)   [POWER OF 4]
- thm gst_origin_prefix_remaining_U_conservationS (t n K) : ConsumedPrefix t n K * Remaining (t+K) (n / 3^K) = Remaining t n   [POWER OF 4]
- thm gst_origin_total_U_absorbedS (t n) : ConsumedPrefix t n (n+1) = Remaining t n   [POWER OF 4]

## 07_sol_former/HandwrittenBigNOmegaScratch.lean (209 l; th 15, def 7) READ. import OmegaSpacetimeScratch.
- def gstBinaryBridgeOutputS a d := (a + 2*d) % 3 ; NextCarryS := (a + 2*d) / 3 ; MassS := a + 2*d ; EventS a d := d + 3 * Output
- thm gst_binary_bridge_exactS (a d) : Mass = Output + 3 * NextCarry ; thm gst_binary_bridge_event_seven_balanceS (a d) : Event + 9 * NextCarry = 7*d + 3*a
- thm gst_binary_bridge_event_six_valuesS (a d) (ha : a < 2) (hd : d < 3) : Event ∈ {0,1,3,5,7,8} ; thm gst_binary_bridge_event_ne_sixS : Event ≠ 6
- thm gst_binary_bridge_create_iff_event7S : (d ≠ 2 ∧ Output = 2) ↔ Event = 7 ; _destroy_iff_event5S : (d = 2 ∧ Output ≠ 2) ↔ Event = 5 ; _survive_iff_event8S : (d = 2 ∧ Output = 2) ↔ Event = 8
- thm gst_binary_bridge_phase1_hidden_pairS : Event 0 1 = 7 ∧ Event 0 2 = 5 ; _null_survive_pairS ; _plus_survive_pairS : Event 1 2 = 8 ∧ Event 1 2 = 8
- def gstBinaryBlockOutputS B C d := (C + B*d) % 3 ; thm gst_binary_block_event_balanceS (B C d) : Event + 9 * NextCarry = (1 + 3*B)*d + 3*C   [7 for B=2, 13 for B=4]
- thm gst_self_lt_three_powS : ∀ N, 1 ≤ N → N < 3^N ; gst_navigation_self_horizon_zeroS (hN : 1 ≤ N) : N / 3^N = 0 ; gst_navigation_self_digit_zeroS : gstDigitS N N = 0
- thm gst_omega_transfer_at_navigation_horizon_zeroS (t N) (hN : 1 ≤ N) : gstOmegaPressureTransferS t N N = 0

## 07_sol_former/HandwrittenKernelV2Scratch.lean (151 l; th 13, def 7) READ. import Mathlib.
- def gstMicroRotate6S m := m / 3 + 2*(m % 3) ; gstHandwrittenKernelDenomS m := 6 - m
- thm gst_micro_rotate6_tableS ; gst_micro_rotate6_fixed_iffS (m) (hm : m < 6) : Rotate m = m ↔ m = 0 ∨ m = 5 ; _nonzero_fixedS ; _four_cycleS : Rotate^4 1 = 1
- thm gst_handwritten_kernel_active_denomsS : D 2 = 4 ∧ D 4 = 2 ∧ D 5 = 1 ; _create_destroy_doubleS : D 2 = 2 * D 4 ; _destroy_create_halfS ; _survive_fixedS ; _cycle_telescopesS
- def gstMicroHighBitS C := C / 2 ; LowBitS C := C % 2 ; gstFirstMicroMassS C d := C/2 + 2*d ; gstFirstMicroOutputS ; gstSecondMicroMassS C d := C%2 + 2*FirstOutput
- thm gst_micro_big2_orientation_tableS : (F 0 1, S 0 1) = (2,4) ∧ (F 0 2, S 0 2) = (4,2) ∧ (F 3 2, S 3 2) = (5,5)
- thm gst_phase_one_micro_kernel_factor_twoS ; gst_phase_two_micro_kernel_factor_halfS ; gst_plus_survive_micro_kernel_fixedS

## 07/PrefixOneOriginPhaseRecursionScratch.lean (253 l; th 12, def 2) READ.
- def GSTHardPrefixOneTailS Q z t n := z t + 4^(3^t) * Q (t+1) n ; def GSTCanonicalBlockS t := 4^(3^t)
- thm gst_hard_tail_parent_navigationS (Q) (hQ : GSTCanonicalOriginEnergyS Q) (z) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (t n) (ht : 1 ≤ t) : Q t (1+3*n) = 1 + 3 * GSTHardPrefixOneTailS Q z t n   [4^]
- thm gst_hard_tail_origin_one_recursionS : Tail t (3*u+1) = z t + Block t + 3 * Block t * Tail (t+1) u   [4^]
- thm gst_canonical_origin_two_repunitS (Q) (hQ) (t) (ht : 1 ≤ t) : Q t 2 = Q t 1 + 4^(3^t) * Q t 1   [POWER OF 4]
- thm gst_hard_tail_origin_two_recursionS : Tail t (3*u+2) = z t + Block t * Q (t+1) 1 + Block t * Block (t+1) + 3 * Block t * Block (t+1) * Tail (t+1) u
- thm gst_hard_tail_origin_one_mod3S (hz3 : ∀ t, 1 ≤ t → z t % 3 = 2) : Tail t (3*u+1) % 3 = 0 ; _two_mod3S : Tail t (3*u+2) % 3 = 1 ; _one_div3S ; _two_div3S
- thm gst_bad_hard_tail_origin_one_regeneratesS (hbad : GSTSeededBadTraceS 1 (Tail t (3*u+1))) : GSTSeededBadTraceS 0 ((z t + Block t) / 3 + Block t * Tail (t+1) u) ; _two_regeneratesS (seed 1)
- thm gst_seed_one_fixed_of_parent_divisorS (M H) (hdiv : M ∣ 1 + 3*H) : (1 + 4*H) % M = H % M    [seeded map is a fixed point mod M]
- thm gst_hard_tail_odd_origin_binary_fixedS (hnodd : n % 2 = 1) : (1 + 4*Tail t n) % Q t 2 = Tail t n % Q t 2

## 02/GSTGraphV2Scratch.lean (254 l; th 11, def 4) READ.
- inductive GSTSpaceV2S := null | altMinus | gstPlus ; def gstSpaceV2S C := if C = 0 then .null else if C = 3 then .gstPlus else .altMinus
- structure GSTSevenAxisVertexV2S (x, xNext, carry, space, digit, boundary, descent, nextDescent) ; structure GSTGraphV2OverlayS (sharedCarrier, affineQuotient, highRemainder, phase, paradoxEnergy)
- def GSTParentHappyResidue12S S r : Prop := match r with | 0 => S % 12 = 8 ∨ S % 12 = 11 | 1 => S % 12 = 4 ∨ S % 12 = 7 | 2 => S % 12 = 0 ∨ S % 12 = 3 | _ => False
- thm gst_parent_happy_iff_shared_residue12S (S D Z r) (hD : D < 4) (hr : r < 3) (hS : S = D + 4*Z) : ((Z + r) % 3 = 2 ∧ (D = 0 ∨ D = 3)) ↔ GSTParentHappyResidue12S S r
- thm gst_parent_bad_iff_avoids_shared_residue12S : GSTBadPairS D ((Z+r) % 3) ↔ ¬ GSTParentHappyResidue12S S r ; thm gst_parent_bad_at_child_two_residue12S (hbad) : S % 12 ≠ 0 ∧ S % 12 ≠ 3
- thm gst_phase_micro_output01S (A z H0 H1) (hH1 : H1 = z + A*H0) : 1 + 4*H1 = (1 + 4*z) + A*(4*H0) ; _12S ; _20S ; gst_phase_micro_output_energyS (E D p H) (hE : E = 1 + p*D + 3*D*H) : 4*E = 4 + p*D + 3*D*(p + 4*H)
- thm gst_seeded_output_digit_exactS (seed H q) : gstDigitS (seed + 4*H) q = (gstAffineMulCarryS 4 seed H q + gstDigitS H q) % 3
- thm gst_seeded_happy_iff_common_twoS (seed H q) (hseed : seed < 4) : (gstDigitS H q = 2 ∧ gstAffineMulCarryS 4 seed H q ∈ {0,3}) ↔ (gstDigitS H q = 2 ∧ gstDigitS (seed + 4*H) q = 2)
- thm gst_seeded_bad_iff_no_common_twoS (seed H) (hseed : seed < 4) : GSTSeededBadTraceS seed H ↔ ∀ q, ¬ (gstDigitS H q = 2 ∧ gstDigitS (seed + 4*H) q = 2)
- def gstLocalRotateS x := ((x.1 + 4*x.2) / 3, (x.1 + 4*x.2) % 3) ; thm gst_local_rotate_fiveS (C d) (hC : C < 4) (hd : d < 3) : Rotate^5 (C,d) = (C,d)  [fixed (0,0),(3,2); two 5-cycles]

## 02/PurePowerResidueGraphScratch.lean (277 l; th 11, def 1) READ.  [POWERS OF 4]
- def gstResidueTowerModulusS D q := 3*D*3^q
- thm gst_residue_tower_stepS (D T q) : 1 + 3*D*(T % 3^(q+1)) = (1 + 3*D*(T % 3^q)) + gstResidueTowerModulusS D q * gstDigitS T q
- thm gst_pure_power_residue_tower_exactS (D T E K q) (hD : 1 ≤ D) (hE : E = 1 + 3*D*T) (hPow : E = 4^K) : 4^K % gstResidueTowerModulusS D q = 1 + 3*D*(T % 3^q)
- thm gst_residue_tower_modulus_canonicalS (s q) : gstResidueTowerModulusS (3^(s+1)) q = 3^(s+2+q)
- thm gst_residue_strip_carry_is_exact_power_carryS (s K q i) : gstStripCarryS (4^K % M) M i = gstCarryS (4^(K+i)) (s+2+q)
- thm gst_residue_strip_quotient_is_exact_power_wide_carryS (s K q width) : gstStripQuotientS (4^K % M) M width = (4^width * (4^K % 3^(s+2+q))) / 3^(s+2+q)
- thm gst_shared_state_is_pure_power_residue_stripS (N D c z T E K q) (hD3 : 3 ≤ D) (hA : 4^N = 1 + D*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*D*T) (hPow : E = 4^K) : gstStripQuotientS (4^K % M) M (N+1) = gstAffineMulCarryS 4 1 (z + 4^N*T) q + 4 * gstAffineMulCarryS (4^N) z T q
- thm gst_shared_state_is_exact_power_rectangleS (s N c z T E K q) (hs : 1 ≤ s) (hA : 4^N = 1 + 3^(s+1)*c) (hc) (hE : E = 1 + 3*3^(s+1)*T) (hPow : E = 4^K) : gstWideCarryS (4^(N+1)) (4^K) (s+2+q) = gstAffineMulCarryS 4 1 (z + 4^N*T) q + 4 * gstAffineMulCarryS (4^N) z T q
- thm gst_exact_power_rectangle_is_shared_carrierS (same hyps) : gstWideCarryS (4^(N+1)) (4^K) (s+2+q) = gstAffineMulCarryS (4*(4^N)) (1 + 4*z) T q
- thm gst_exact_power_block_channel_echoS (same hyps) : let U := (T / 3^q) % 3^(s+1); gstWideCarryS (4^(N+1)) (4^K) (s+2+(q+(s+1))) = 4*c*U + (gstWideCarryS (4^(N+1)) (4^K) (s+2+q) + 4*U) / 3^(s+1)
- thm gst_exact_power_rectangle_conservationS (s N K q) : 4^(N+1) * gstDigitS (4^K) (s+2+q) + gstWideCarryS (4^(N+1)) (4^K) (s+2+q) = gstDigitS (4^(K+N+1)) (s+2+q) + 3 * gstWideCarryS (4^(N+1)) (4^K) ((s+2+q)+1)
- thm gst_pure_power_parent_bad_forbids_residue_sectorS (... hbad : GSTBadPairS (gstAffineMulCarryS 4 1 (z + 4^N*T) q) (... % 3)) : let S := gstStripQuotientS (4^K % M) M (N+1); ¬ GSTParentHappyResidue12S S (gstDigitS T q)

## 07/HandwrittenKernelCanonicalLevelOneScratch.lean (102 l; th 9) READ.  [all 9 only in snapshot]
- thm gst_level_one_block_eq_64S : 4^(3^1) = 64 ; gst_level_one_Q1_eq_7S (Q) (hQ : GSTCanonicalOriginEnergyS Q) : Q 1 1 = 7 ; gst_level_one_z_eq_2S (hz : Q 1 1 = 1 + 3*z1) : z1 = 2
- thm gst_handwritten_six_is_level_one_prefix_displacementS (Q) (hQ) : Q 1 1 - 1 = 6 ; gst_level_one_Q2_eq_455S (Q) (hQ) : Q 1 2 = 455
- thm gst_level_one_455_canonical_factorS : Q 1 2 = Q 1 1 * (Q 1 1 - 2) * (2*Q 1 1 - 1) ; gst_level_one_455_six_world_factorS : Q 1 2 = (6^2 - 1) * (2*6 + 1)
- thm gst_level_one_Q2_ternary_121212S : Q 1 2 = 2*3^0 + 1*3^1 + 2*3^2 + 1*3^3 + 2*3^4 + 1*3^5 ; gst_level_one_event_factor_thirteenS : 13 = 2*6 + 1 ∧ 13 = 2*Q 1 1 - 1

## 07/HandwrittenUSpaceChargeScratch.lean (100 l; th 6, def 2) READ.  [6 only in snapshot]
- def gstV2SpaceChargeS C : Int := if C = 3 then 4 else -1 ; def gstFiveOrbitChargeS C d : Int (sum over 5 local rotations)
- thm gst_v2_space_charge_tableS ; gst_nonfixed_five_orbit_charge_zeroS (C d) (hC : C < 4) (hd : d < 3) (hnot0 : (C,d) ≠ (0,0)) (hnotPlus : (C,d) ≠ (3,2)) : gstFiveOrbitChargeS C d = 0
- thm gst_null_big2_five_orbit_charge_zeroS : Charge 0 2 = 0 ; gst_plus_survive_five_orbit_chargeS : Charge 3 2 = 20 ; gst_null_zero_five_orbit_chargeS : Charge 0 0 = -5
- thm gst_null_big2_orbit_explicitS : (0,2) → (2,2) → (3,1) → (2,1) → (2,0) → (0,2)

## 07/HandwrittenX6UPotentialChordScratch.lean (99 l; th 6, def 2) READ.  [4 only in snapshot]
- def gstHandwrittenXCoordS C d := FirstMass + SecondMass ; gstHandwrittenZOrientS C d : Int := SecondMass - FirstMass
- thm gst_handwritten_x_eq_six_iff_big2_orientationS (C d) (hC : C < 4) (hd : d < 3) : X C d = 6 ↔ (C = 0 ∧ d = 1) ∨ (C = 0 ∧ d = 2)
- thm gst_handwritten_x6_orientation_tableS : X 0 1 = 6 ∧ Z 0 1 = 2 ∧ X 0 2 = 6 ∧ Z 0 2 = -2
- thm gst_handwritten_x6_u_jump_orientationS (C d) (hC) (hd) (hx : X C d = 6) : gstHandwrittenUJumpS C d = 4 + 6 * Z C d
- thm gst_handwritten_x6_hidden_u_jumpS : UJump 0 1 = 16 ∧ Z 0 1 = 2 ; gst_handwritten_x6_exposed_u_jumpS : UJump 0 2 = -8 ∧ Z 0 2 = -2
- thm gst_handwritten_x6_negative_iff_exposedS (hx) : gstHandwrittenUJumpS C d < 0 ↔ (C = 0 ∧ d = 2)

## 07/GSTEventWordValueScratch.lean (108 l; th 5, def 2) READ. [5 only in snapshot]
- thm gst_digit_prefix_valueS (X K) : ∑ i in range K, 3^i * gstDigitS X i = X % 3^K ; gst_digit_total_valueS (X) : ∑ i in range (X+1) = X
- def gstEventSymbolValueS seed X i := gstDigitS X i + 3 * gstDigitS (seed + 4*X) i ; def gstEventNaturalCeilingS seed X := seed + 4*X + 1
- thm gst_event_word_value_exactS (seed X) (hseed : seed < 4) : ∑ i in range (seed+4*X+1), 3^i * Symbol = 13*X + 3*seed
- thm gst_event_word_unseeded_factor_thirteenS (X) : ∑ i in range (4*X+1) = 13*X ; gst_event_word_seed_one_factor_thirteenS (X) : ∑ i in range (4*X+2) = 13*X + 3

## 06/GSTPhaseCrossingTransferScratch.lean (109 l; th 5) READ. [5 only in snapshot]  [POWERS OF 4]
- thm gst_power_wide_carry_commuting_squareS (N R p) : gstWideCarryS (4^N) (4*R) p + 4^N * gstWideCarryS 4 R p = gstWideCarryS 4 (4^N*R) p + 4 * gstWideCarryS (4^N) R p
- thm gst_power_common_two_crosses_same_row_iffS (N R p) (hchild : gstWideDigitS R p = 2 ∧ gstWideDigitS (4*R) p = 2) : (gstWideDigitS (4^N*R) p = 2 ∧ gstWideDigitS (4^N*(4*R)) p = 2) ↔ (gstWideCarryS (4^N) R p % 3 = 0 ∧ gstWideCarryS (4^N) (4*R) p % 3 = 0)
- thm gst_power_common_two_failed_same_row_has_live_correctionS (hchild) (hfail) : gstWideCarryS (4^N) R p % 3 ≠ 0 ∨ gstWideCarryS (4^N) (4*R) p % 3 ≠ 0
- thm gst_power_wide_correction_forwardS (N R p) : gstWideCarryS (4^N) R (p+1) = (gstWideCarryS (4^N) R p + 4^N * gstWideDigitS R p) / 3
- thm gst_power_common_two_corrections_forwardS (hchild) : carry (p+1) = (carry p + 2*4^N)/3 ∧ (same for 4*R)

## 02/GSTPhaseCrossingScratch.lean (102 l; th 4, def 1) READ. [4 only in snapshot]
- thm gst_phase0_seeded_happy_iff_double_jumpS (D T E q) (hD : 3 ≤ D) (hE : E = 1 + 3*D*T) : (gstDigitS T q = 2 ∧ gstAffineMulCarryS 4 0 T q ∈ {0,3}) ↔ GSTDoubleJumpS (3*D) E q
- thm gst_phase1_seeded_happy_iff_double_jumpS (D H E q) (hD : 3 ≤ D) (hE : E = 1 + D + 3*D*H) : (gstDigitS H q = 2 ∧ gstAffineMulCarryS 4 1 H q ∈ {0,3}) ↔ GSTDoubleJumpS (3*D) E q
- thm gst_phase1_seeded_bad_iff_no_double_jumpS (D H E) (hD : 3 ≤ D) (hE : E = 1 + D + 3*D*H) : GSTSeededBadTraceS 1 H ↔ ∀ q, ¬ GSTDoubleJumpS (3*D) E q
- def GSTPhysicalPhaseCrossingS (D T H E0 E1) : Prop := (∃ q, GSTDoubleJumpS (3*D) E0 q) → ∃ q, GSTDoubleJumpS (3*D) E1 q     [OPEN: "deliberately a property, not an axiom or theorem claim"]
- thm gst_physical_crossing_contradicts_parent_badS (hcross : GSTPhysicalPhaseCrossingS D T H E0 E1) (hchild) (hparentBad : GSTSeededBadTraceS 1 H) : False

## 06/GSTPhaseCrossingCarrierScratch.lean (185 l; th 8) READ. [8 only in snapshot]  [POWERS OF 4]
- thm gst_power_wide_carry_is_strip_quotientS (R p i) : gstWideCarryS (4^i) R p = gstStripQuotientS (R % 3^p) (3^p) i  (rfl)
- thm gst_four_pow_mod_threeS (i) : 4^i % 3 = 1
- thm gst_power_strip_digit_transportS (R p i) : gstWideDigitS (4^i * R) p = (gstStripQuotientS (R % 3^p) (3^p) i + gstWideDigitS R p) % 3
- thm gst_power_strip_digit_from_twoS (h2 : gstWideDigitS R p = 2) : gstWideDigitS (4^i * R) p = (gstStripQuotientS (R % 3^p) (3^p) i + 2) % 3
- thm gst_power_strip_digit_two_iff_quotient_mod_three_zeroS (R p i) (h2) : gstWideDigitS (4^i * R) p = 2 ↔ gstStripQuotientS (R % 3^p) (3^p) i % 3 = 0
- thm gst_power_strip_quotient_stepS (R p i) : Q (i+1) = 4 * Q i + gstStripCarryS (R % 3^p) (3^p) i
- thm gst_power_strip_survive_pair_iffS (R p i) (h2) : (gstWideDigitS (4^i*R) p = 2 ∧ gstWideDigitS (4^(i+1)*R) p = 2) ↔ (Q i % 3 = 0 ∧ (C i = 0 ∨ C i = 3))

## 14/RightChordTwoDigitPayload.lean (159 l; th 7, def 12) READ. import Mathlib. [7 only in snapshot, names rc_*]
- thm rc_bridge_exact (a d) : Mass = Output + 3*NextCarry ; rc_bridge_event_seven_balance (a d) : Event + 9*NextCarry = 7*d + 3*a
- thm rc_two_digit_orientation_table : (F 0 1, S 0 1) = (2,4) ∧ (F 0 2, S 0 2) = (4,2) ∧ (F 3 2, S 3 2) = (5,5)
- thm rc_two_digit_big1_clear_forces_gst_plus (C d) (hC : C < 4) (hd : d < 3) (hd0 : d ≠ 0) (hin1 : d ≠ 1) (hmid1 : rcFirstMicroOutput C d ≠ 1) (hout1 : rcSecondMicroOutput C d ≠ 1) : C = 3 ∧ d = 2 ∧ FirstOutput = 2 ∧ SecondOutput = 2 ∧ masses (5,5)
- thm rc_two_digit_right_chord_35 (same hyps) : rcFirstMicroMass C d + 6 * rcSecondMicroMass C d = 35 ∧ 35 = 6^2 - 1 ∧ rcKernelDenom (First) = 1 ∧ rcKernelDenom (Second) = 1
- thm rc_aligned_36_state_chord : 8 = 2 + 3*2 ∧ 3 + 4*8 = 35 ∧ 35 = 6^2 - 1 ; def rcWorldProjectionCoefficient k := 6^k - 1 ; thm rc_world_projection_coefficient_two_digit : 6^2 - 1 = 35

## 10/GlobalPrefixOneFluxSurgeryScratch.lean (151 l; th 7, def 2) READ. [7 only in snapshot]  [powers of 2]
- def gstPhysicalBinaryCarryS R i p := gstWideCarryS 2 (2^i * R) p ; gstPhysicalBinaryDigitS R i p := gstWideDigitS (2^i * R) p
- thm gst_physical_binary_carry_lt_twoS (R i p) : gstPhysicalBinaryCarryS R i p < 2 ; gst_physical_binary_digit_lt_threeS : digit < 3
- thm gst_physical_binary_output_is_next_digitS (R i p) : gstMicroEventOutputS (carry i) (digit i) = gstPhysicalBinaryDigitS R (i+1) p
- thm gst_physical_micro_big2_flux_exactS (R i p) : gstMicroBig2FluxS (carry i) (digit i) = 7 * (gstMicroTwoIndicatorS (digit (i+1)) - gstMicroTwoIndicatorS (digit i))
- thm gst_physical_micro_kernel_decomposeS (R i p) : gstMicroKernelTwiceS (carry i) (digit i) = 14 * (Ind(i+1) - Ind i) + 7 * Ind i * Ind (i+1)
- thm gst_physical_x4_endpoint_big2_kernel_chordS (hleft : digit i = 2) (hright : digit (i+2) = 2) : KernelTwice i + KernelTwice (i+1) = 14 * Ind (digit (i+1))
- thm gst_physical_x4_big1_clear_kernel_chordS (hleft) (hmiddle : digit (i+1) = 2) (hright) : KernelTwice i + KernelTwice (i+1) = 14

## 06/PhaseCrossingSurgeryRED.lean (55 l; th 1) READ.  [RED TARGET, file ends mid-proof, NO sorry]
- thm gst_canonical_prefix_one_phase_crossing_RED (s n c z T H E0 E1 q0) (hs : 1 ≤ s) (hn : 1 ≤ n) (hA : 4^(3^s) = 1 + 3^(s+1)*c) (hc : c = 1 + 3*z) (hT : E0 = 1 + 3*3^(s+1)*T) (hH : H = z + 4^(3^s)*T) (hE0 : E0 = 4^(3^(s+1)*n)) (hE1 : E1 = 4^(3^s*(1+3*n))) (hchild : GSTDoubleJumpS (3*3^(s+1)) E0 q0) : ∃ q1, GSTDoubleJumpS (3*3^(s+1)) E1 q1
- proof reaches E1 = 4^(3^s) * E0 (line 53) and the file ENDS at line 55 with a comment; no closing term.

## 05/CanonicalPhaseCrossingRed.lean (46 l; th 1) READ.  [RED TARGET]
- thm gst_canonical_prefix_one_physical_crossing_red (s n T H E0 E1) (hs : 1 ≤ s) (hT : T = gstNavigationConstantS (s+1) n) (hH : H = cS s / 3 + 4^(3^s) * T) (hE0 : E0 = 1 + 3 * 3^(s+1) * T) (hE1 : E1 = 4^(3^s) * E0) : GSTPhysicalPhaseCrossingS (3^(s+1)) T H E0 E1
- proof calls gst_canonical_prefix_one_physical_crossing_transport — NOT declared anywhere in the snapshot (see report §C).
