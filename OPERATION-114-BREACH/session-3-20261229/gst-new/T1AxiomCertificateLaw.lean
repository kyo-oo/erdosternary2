/-
T1AxiomCertificateLaw.lean — THE AXIOM CERTIFICATE OF THE TARGET'S INGREDIENTS.

The target (`T0TargetLaw.lean`) rests on Boss's theorem `gst_residual_omega_termination` in
`ErdosTernary2.lean`, whose proof composes three residual worlds.  This file prints the axiom
dependencies of every ingredient so that the lane log shows, name by name, that nothing beyond the
three logical axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`) is used anywhere.

Repository mathematics only.  LABEL: RESTATEMENT (certificate; no new theorem).
No sorry / admit / axiom / native_decide / set_option.
-/
import ErdosTernary2

#print axioms gst_residual_omega_termination
#print axioms gst_omega_termination_s1
#print axioms gst_omega_termination_s3
#print axioms gst_omega_termination_stable
#print axioms gst_origin_not_closed_boundary
