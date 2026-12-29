# M3 notes 05 — ResidualOmegaRevival, ResidueSpacetime, Step6, TailFWorldtraceReplacement

## GSTResidualOmegaRevival.lean (220) UNRESOLVED (imports GSTFinalPrefixOneDirectU2DCollision FAIL + GSTFinalResidualConnector FAIL)  imports: ErdosTernary2, GSTFinalPrefixOneDirectU2DCollision, GSTFinalResidualConnector, GSTTheAct
set_option maxHeartbeats 0 (!), maxRecDepth 1000000. namespace GSTResidualOmegaRevival
Purpose: claims an ASSUMPTION-FREE proof of THE ACT and full Erdős via the direct U2D collision replacement. The chain rests on two FAILing imports, so the claim is not machine-checked on this branch.
- (private) standalone_navigation_of_gst (R) (h : GSTNavigationWitness R) : GSTCanonicalTailStateIso.Navigation R
- prefix_one_navigation_lift_direct : GSTPrefixOneNavigationLift   (by contradiction: no parent Navigation -> GSTOmegaInfiniteBadTrace s 1 n -> residual_bad_trace_to_right_bad -> direct U2D collision .elim)
- residual_navigation_lift : GSTResidualNavigationLift := gst_residual_navigation_lift_of_prefix_one prefix_one_navigation_lift_direct
- navigation_all : ∀ s b, 1 ≤ s → 1 ≤ b → b % 3 ≠ 0 → (2 ≤ s ∨ 1 < b) → GSTNavigationWitness (gstNavigationConstant s b)
- full_power_good_witness (s b) (hs) (hb) (hb3) (hQ : GSTNavigationWitness (gstNavigationConstant s b)) : ∃ p, 1 ≤ p ∧ gstDigit (4^(3^s * b)) p = 2 ∧ (space = gstPlus ∨ space = null)
- four_power_good_witness_div_three (k) (hk : 5 ≤ k) (hk3 : k % 3 = 0) : ∃ p, 1 ≤ p ∧ gstDigit (4^k) p = 2 ∧ (space ∈ {gstPlus, null})
- even_universal (a) (ha : 5 ≤ a) : hasTernaryTwo (4^a) = true   (a ≤ 500 by modular_check_base; a%3=2 by even_case_a_mod3_2; a%3=0 by div-three witness; a%3=1 by lifting from a-1 via gst_pure_lift_or_forced_cascade)
- the_act : GSTTheAct.the_act := fun K hK => has_two_imp_not_no_two (4^K) (even_universal K _)
- full_erdos : ∀ n, 9 ≤ n → noTernaryTwo (2^n) = false

## GSTResidueSpacetimeScratch.lean (152) PASS  imports: GSTGraphV2Scratch
Purpose: generic prefixed residue spacetime. Chart E = P + B*H (P < B) identifies ternary digits of H with successive jumps of the residue tower mod B*3^q.
- def gstPrefixedModulusS (B q) := B * 3^q
- gst_prefixed_residue_exactS (P B H E q) (hB : 1 ≤ B) (hP : P < B) (hE : E = P + B*H) : E % gstPrefixedModulusS B q = P + B*(H % 3^q)
- gst_prefixed_residue_stepS (P B H q) : P + B*(H % 3^(q+1)) = (P + B*(H % 3^q)) + gstPrefixedModulusS B q * gstDigitS H q
- gst_prefixed_digit_two_iff_residue_jumpS (P B H E q) (hB) (hP) (hE) : gstDigitS H q = 2 ↔ E % M(B,q+1) = E % M(B,q) + 2*M(B,q)
- gst_prefixed_common_two_iff_double_residue_jumpS (P0 P1 B H0 H1 E0 E1 q) (hB) (hP0) (hP1) (hE0) (hE1) : (digit H0 q = 2 ∧ digit H1 q = 2) ↔ (both towers make the +2 jump)
- def GSTDoubleJumpS (B E q) : Prop := E and 4*E both make the +2 jump mod B*3^q
- gst_phase0_common_two_iff_double_jumpS (D T E q) (hD : 3 ≤ D) (hE : E = 1 + 3*D*T) : (gstDigitS T q = 2 ∧ gstDigitS (4*T) q = 2) ↔ GSTDoubleJumpS (3*D) E q
- gst_phase1_common_two_iff_double_jumpS (D H E q) (hD : 3 ≤ D) (hE : E = 1 + D + 3*D*H) : (gstDigitS H q = 2 ∧ gstDigitS (1+4*H) q = 2) ↔ GSTDoubleJumpS (3*D) E q

## GSTStep6CollisionKernel.lean (43) PASS  imports: ErdosTernary2  (open GSTV2)
- gst_step6_collision_kernel (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) (s n) (hs : 1 ≤ s) (hn : 1 ≤ n) (hchild : GSTNavigationWitness (gstNavigationConstant (s+1) n)) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : False
  proof: gst_prefix_one_navigation_lift hClimb s n hs hn hchild gives parent Navigation; gst_prefix_one_no_parent_navigation_of_omega_bad_atomic s n hs hn hBad forbids it.
- gst_prefix_one_information_bad_descends_inline (hClimb) (s n) (hs) (hn) (hchild) (hBad) : False
- gst_prefix_one_child_gate_contradicts_parent_bad_inline (hClimb) ... : False

## GSTStep6Close.lean (73) FAIL line 26:42 "Application type mismatch"  imports: GSTStep6CollisionKernel, Mathlib
namespace GSTStep6Close
- gst_step6_collision_from_packets {s n} (hchild) (hBad) (hs) (hn) : False  -- NO hClimb hypothesis; proof applies the kernel WITHOUT its leading hClimb argument -> type mismatch.
- macro gst_step6_close_v2, gst_step6_close, gst_step6_packets (tactic wrappers)
- gst_step6_close_v2_selftest (s n) (hs) (hn) (hchild) (hBad) : False ; gst_step6_close_selftest : same

## GSTStep6CloseTest.lean (27) UNRESOLVED (imports the FAIL file)  imports: GSTStep6Close, GSTStep6CollisionKernel
- gst_step6_close_regression (s n) (hs) (hn) (hchild) (hBad) : False := gst_step6_collision_kernel s n hs hn hchild hBad  (same missing-hClimb defect)
- gst_step6_close_tactic_available : True

## GSTStep6CloseShellTest.lean (17) UNRESOLVED (imports the FAIL file)  imports: GSTStep6Close
- def GSTNavigationWitness (_ : Nat) : Prop := True ; def GSTOmegaInfiniteBadTrace (_ _ _ : Nat) : Prop := True  (mock heads; shadow the real names)
- example (R s n) (hNav) (hBad) (hFalse : False) : False := by gst_step6_packets; gst_step6_close

## GSTTailFWorldtraceReplacement.lean (42) PASS  imports: GSTWorldtraceMahlerRelativePrecision
namespace GSTTailFWorldtraceReplacement (open GSTWorldtraceMahler); set_option maxHeartbeats 20000000, maxRecDepth 20000
- crown (H : MahlerSharp) (HC : ResidualGhostCompression) : WorldtraceMahlerCrown := worldtrace_mahler_crown_of_residual_ghost H HC
- hTailF (H) (HC) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF := (crown H HC).tailF
- the_act (H) (HC) : GSTTheAct.the_act := (crown H HC).theAct
- full_erdos (H) (HC) : ∀ n, 9 ≤ n → noTernaryTwo (2^n) = false
