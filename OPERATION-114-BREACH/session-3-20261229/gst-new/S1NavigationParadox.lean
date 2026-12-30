-- Operation 114, seat S1: Paradox Past of a Navigation state = perfect-power residue of the
-- origin prefix minus 1.  Repository mathematics only (ErdosTernary2.lean); line numbers of the
-- ingredients are in operation-114/reports/S1.md.  No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2

/-- The head's Paradox Past (L8279) and the tail's Omega Natural Past (L11599) are the same
formula `3^(t+1) * (T % 3^j)`; this is definitional (`rfl`). -/
theorem op114_s1_paradox_past_eq_omega_past (t T j : Nat) :
    gstParadoxPast t T j = gstOmegaNaturalPastS t T j := rfl

/-- LAW 1 (canonical form).  For any canonical origin-energy map Q, the Paradox Past at depth K of
the state `Q t n` is the perfect-power residue of the origin prefix `n % 3^K` minus 1. -/
theorem op114_s1_paradox_past_is_power_residueS
    (Q : Nat → Nat → Nat)
    (hQ : GSTCanonicalOriginEnergyS Q)
    (t n K : Nat) (ht : 1 ≤ t) :
    1 + gstParadoxPast t (Q t n) K =
      4^(3^t * (n % 3^K)) % 3^(t+1+K) := by
  show 1 + gstOmegaNaturalPastS t (Q t n) K = 4^(3^t * (n % 3^K)) % 3^(t+1+K)
  exact (gst_omega_past_origin_power_fingerprintS Q hQ t n K ht).symm

/-- LAW 2 (origin-prefix form): the same Past is `3^(t+1)` times the K-residue of Q on the prefix. -/
theorem op114_s1_paradox_past_is_origin_prefixS
    (Q : Nat → Nat → Nat)
    (hQ : GSTCanonicalOriginEnergyS Q)
    (t n K : Nat) (ht : 1 ≤ t) :
    gstParadoxPast t (Q t n) K = 3^(t+1) * (Q t (n % 3^K) % 3^K) := by
  show gstOmegaNaturalPastS t (Q t n) K = 3^(t+1) * (Q t (n % 3^K) % 3^K)
  exact gst_omega_past_is_origin_prefixS Q hQ t n K ht

/-- LAW 3 (prefix stability): the Paradox Past of a canonical state does not change when the
origin is replaced by its K-prefix. -/
theorem op114_s1_paradox_past_prefix_stableS
    (Q : Nat → Nat → Nat)
    (hQ : GSTCanonicalOriginEnergyS Q)
    (t n K : Nat) (ht : 1 ≤ t) :
    gstParadoxPast t (Q t n) K = gstParadoxPast t (Q t (n % 3^K)) K := by
  show 3^(t+1) * (Q t n % 3^K) = 3^(t+1) * (Q t (n % 3^K) % 3^K)
  exact congrArg (fun c => 3^(t+1) * c) (gst_canonical_prefix_residueS Q hQ t n K ht)

/-- TARGET LAW (Navigation state form).  The Paradox Past of the Navigation state
`gstNavigationConstant t n` is the perfect-power residue of the origin prefix minus 1. -/
theorem op114_s1_paradox_past_navigation_power_residueS
    (t n K : Nat) (ht : 1 ≤ t) :
    1 + gstParadoxPast t (gstNavigationConstant t n) K =
      4^(3^t * (n % 3^K)) % 3^(t+1+K) :=
  op114_s1_paradox_past_is_power_residueS gstNavigationConstant
    gst_navigation_constant_origin_energyS t n K ht

/-- TARGET LAW, minus-one form. -/
theorem op114_s1_paradox_past_navigation_power_residue_sub_oneS
    (t n K : Nat) (ht : 1 ≤ t) :
    gstParadoxPast t (gstNavigationConstant t n) K =
      4^(3^t * (n % 3^K)) % 3^(t+1+K) - 1 := by
  have h := op114_s1_paradox_past_navigation_power_residueS t n K ht
  omega

/-- TARGET LAW, origin-prefix form on the Navigation state of the prefix itself. -/
theorem op114_s1_paradox_past_navigation_prefix_powerS
    (t n K : Nat) (ht : 1 ≤ t) :
    1 + gstParadoxPast t (gstNavigationConstant t (n % 3^K)) K =
      4^(3^t * (n % 3^K)) % 3^(t+1+K) := by
  have h := op114_s1_paradox_past_prefix_stableS gstNavigationConstant
    gst_navigation_constant_origin_energyS t n K ht
  rw [← h]
  exact op114_s1_paradox_past_navigation_power_residueS t n K ht

#print axioms op114_s1_paradox_past_eq_omega_past
#print axioms op114_s1_paradox_past_is_power_residueS
#print axioms op114_s1_paradox_past_is_origin_prefixS
#print axioms op114_s1_paradox_past_prefix_stableS
#print axioms op114_s1_paradox_past_navigation_power_residueS
#print axioms op114_s1_paradox_past_navigation_power_residue_sub_oneS
#print axioms op114_s1_paradox_past_navigation_prefix_powerS
