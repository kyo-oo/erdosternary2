# notes 35-36 — PrefixOneOriginPhaseRecursionScratch.lean (225, compile), PurePowerBadAxisScratch.lean (220, compile)
## 35 PrefixOneOriginPhaseRecursionScratch (imports CanonicalOriginModulusScratch, InformationRegenerationScratch; set_options 1e6/1e7; NO namespace)
- def GSTHardPrefixOneTailS (Q : Nat → Nat → Nat) (z : Nat → Nat) (t n : Nat) : Nat := z t + 4^(3^t) * Q (t+1) n   ("exact hard prefix-one tail")
- def GSTCanonicalBlockS (t : Nat) : Nat := 4^(3^t)
- theorem gst_hard_tail_parent_navigationS (Q) (hQ : GSTCanonicalOriginEnergyS Q) (z) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (t n : Nat) (ht : 1 ≤ t) : Q t (1+3*n) = 1 + 3 * GSTHardPrefixOneTailS Q z t n   (hard tail = forced-one suffix of the parent Navigation constant)
- theorem gst_hard_tail_origin_one_recursionS (Q) (hQ) (z) (hunit) (t u : Nat) (ht : 1 ≤ t) : GSTHardPrefixOneTailS Q z t (3*u + 1) = z t + GSTCanonicalBlockS t + 3 * GSTCanonicalBlockS t * GSTHardPrefixOneTailS Q z (t+1) u
- theorem gst_canonical_origin_two_repunitS (Q) (hQ) (t : Nat) (ht : 1 ≤ t) : Q t 2 = Q t 1 + 4^(3^t) * Q t 1
- theorem gst_hard_tail_origin_two_recursionS (Q) (hQ) (z) (hunit) (t u : Nat) (ht : 1 ≤ t) : GSTHardPrefixOneTailS Q z t (3*u + 2) = z t + GSTCanonicalBlockS t * Q (t+1) 1 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1) + 3 * GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1) * GSTHardPrefixOneTailS Q z (t+1) u
- theorem gst_hard_tail_origin_one_mod3S (Q) (hQ) (z) (hunit) (hz3 : ∀ t, 1 ≤ t → z t % 3 = 2) (t u : Nat) (ht : 1 ≤ t) : GSTHardPrefixOneTailS Q z t (3*u+1) % 3 = 0   (origin-one exposes digit zero)
- theorem gst_hard_tail_origin_two_mod3S (…) : GSTHardPrefixOneTailS Q z t (3*u+2) % 3 = 1   (origin-two exposes digit one)
- theorem gst_hard_tail_origin_one_div3S (…) : GSTHardPrefixOneTailS Q z t (3*u+1) / 3 = (z t + GSTCanonicalBlockS t) / 3 + GSTCanonicalBlockS t * GSTHardPrefixOneTailS Q z (t+1) u
- theorem gst_hard_tail_origin_two_div3S (…) : GSTHardPrefixOneTailS Q z t (3*u+2) / 3 = (z t + GSTCanonicalBlockS t * Q (t+1) 1 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1)) / 3 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1) * GSTHardPrefixOneTailS Q z (t+1) u
- theorem gst_bad_hard_tail_origin_one_regeneratesS (…) (hbad : GSTSeededBadTraceS 1 (GSTHardPrefixOneTailS Q z t (3*u+1))) : GSTSeededBadTraceS 0 ((z t + GSTCanonicalBlockS t) / 3 + GSTCanonicalBlockS t * GSTHardPrefixOneTailS Q z (t+1) u)   (complete badness regenerates on origin-one; seed 1 -> 0)
- theorem gst_bad_hard_tail_origin_two_regeneratesS (…) (hbad : GSTSeededBadTraceS 1 (GSTHardPrefixOneTailS Q z t (3*u+2))) : GSTSeededBadTraceS 1 ((z t + GSTCanonicalBlockS t * Q (t+1) 1 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1)) / 3 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1) * GSTHardPrefixOneTailS Q z (t+1) u)   (seed 1 -> 1)
- theorem gst_seed_one_fixed_of_parent_divisorS (M H : Nat) (hdiv : M ∣ 1 + 3*H) : (1 + 4*H) % M = H % M
- theorem gst_hard_tail_odd_origin_binary_fixedS (Q) (hQ) (z) (hunit) (t n : Nat) (ht : 1 ≤ t) (hnodd : n % 2 = 1) : (1 + 4*GSTHardPrefixOneTailS Q z t n) % Q t 2 = GSTHardPrefixOneTailS Q z t n % Q t 2
## 36 PurePowerBadAxisScratch (imports InformationDescentScratch, CanonicalPrefixScratch; set_options 1e6/1e7; NO namespace; label #0379/1132, 9 commits 2026-08-15)
Purpose: "Exact orthogonal certificate for the prefix-one information-descent surgery" — only algebraic consequences of the canonical perfect-power origin; no universal Erdős claim, no axiom.
- theorem gst_prefix_one_pure_power_axisS (A D c z T E : Nat) (hA : A = 1 + D*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*D*T) : 3*D*(z + A*T) + (1+D) = A*E   (THE PURE-POWER AXIS: parent linear form collapses to A*E — "the exact 2-adic/pure-power axis missing from arbitrary affine counterexamples")
- theorem gst_prefix_one_pure_power_axis_powS (A D c z T E N K : Nat) (…) (hApow : A = 4^N) (hEpow : E = 4^K) : 3*D*(z + A*T) + (1+D) = 4^(N+K)
- theorem gst_prefix_one_pure_two_axisS (…) (hApow : A = 2^(2*N)) (hEpow : E = 2^(2*K)) : 3*D*(z + A*T) + (1+D) = 2^(2*(N+K))   (exact binary purity)
- theorem gst_canonical_prefix_one_recurrenceS (Q) (hQ : GSTCanonicalOriginEnergyS Q) (t n : Nat) (ht : 1 ≤ t) : Q t (1 + 3*n) = Q t 1 + 3 * 4^(3^t) * Q (t+1) n
- theorem gst_canonical_prefix_one_energy_squareS (Q) (hQ) (t n : Nat) (ht : 1 ≤ t) : 1 + 3^(t+1) * Q t (1 + 3*n) = 4^(3^t) * (1 + 3^(t+2) * Q (t+1) n)   (one exact commuting pure-power square)
- theorem gst_prefixed_tail_digitS (L X r q : Nat) (hL : L < 3^r) : gstDigitS (L + 3^r * X) (r+q) = gstDigitS X q
- theorem gst_prefixed_tail_carryS (L X r q : Nat) (hL : L < 3^r) : gstCarryS (L + 3^r * X) (r+q) = gstAffineMulCarryS 4 ((4*L) / 3^r) X q   (prefix retained as incoming carry seed — source of child seed 0 vs parent seed 1)
- theorem gst_child_energy_stateS (s T q : Nat) (hs : 1 ≤ s) : let E := 1 + 3^(s+2) * T; gstDigitS E (s+2+q) = gstDigitS T q ∧ gstCarryS E (s+2+q) = gstCarryS T q   (child = ordinary seed-zero state)
- theorem gst_parent_forced_prefix_seedS (s : Nat) (hs : 1 ≤ s) : (4 * (1 + 3^(s+1))) / 3^(s+2) = 1
- theorem gst_parent_energy_stateS (s X q : Nat) (hs : 1 ≤ s) : let P := (1 + 3^(s+1)) + 3^(s+2) * X; gstDigitS P (s+2+q) = gstDigitS X q ∧ gstCarryS P (s+2+q) = gstAffineMulCarryS 4 1 X q   (parent = seed-one affine GST state)
