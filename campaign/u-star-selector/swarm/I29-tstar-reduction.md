# I29 — T* BUILT FROM THE VERIFIED KILL-RULE: NOT A PUMP — A REDUCER TO THE u* LANE

## THE IDEA (one paragraph)
T\* is the survivor-tree automaton whose STEP is now verified data, not hope: state (c, w, P, φ) =
(anchor c ∈ {0,1,4} — read off the input head by longest paid-prefix match, frozen; frozen window
w = 4^(m mod 243) mod 729 — constant along every edge for L ≥ 6, one of the 32 clean elements of
⟨4⟩ mod 729; pending 6-window P = rows L+1..L+6 of the node power — the live register; phase φ =
the correction-layer clock ⌊(L−k)/(k+1)⌋). Transition: kill rule t ≠ t\* = (2−d) mod 3, d = P mod 3
— exactly the digit-0 read of the 64-entry D1 kernel D1[w] = w·u\* mod 729 (D1[w]₀ ≡ 1 since
w ≡ u\* ≡ 1 mod 3) — plus window update P′ = ⌊(P + t·D1[w])/3⌋ mod 3⁵ + ν·3⁵, where ν = row L+7 of
the child power, THE FEED. I01's autopsy killed the dream of closing the feed finitely (state =
3^s values, injective coding) — T\* does not close it and does not pump; T\* IDENTIFIES the feed:
by the anchor decomposition m = c + 3^k·j (k = v₃(m−c) ≥ deg(c), 3∤j), the feed IS the digit stream
of the u\*-multiple j·4^c·u\* throughout the spine window, the register P IS its sliding window,
and — all orders at once — 4^m = 4^c·exp₃(3^(k+1)·j·u\*) EXACTLY: every infinite quiet path runs on
a u\*-multiple, and rejecting every m ≥ 5 is equivalent to one 3-adic statement about u\* = log 4/3
— the u\* lane (I19).

## WHY IT KILLS (the reduction to minor calculations — exact)
Layer decomposition, every layer certified (i29_verify.py, all counts zero-mismatch):
- HEAD (rows ≤ k of 4^m): = 4^c zero-padded — AUTOMATICALLY clean, no condition (4^c < 3^(k+1)).
- SPINE (rows k+1..2k+1): = digit_i(j·V_c), V_c := 4^c·u\*, i ≤ k — carry-free read of ONE 3-adic
  u\*-multiple, k-independent (6042/6042). First-order rejection: drop(m) = k+1+ρ(c,j) whenever
  ρ(c,j) ≤ k (I14 LAW 2, 2437/2437) — per-m kill CLOSED FORM.
- BOUNDARY (row 2k+2): = digit_{k+1}(jV_c) + digit_0(j²·u\*²/2) mod 3 (797/797) — the second u\*-lane term; corrections at rows i(k+1) = series terms 4^c·(3^(k+1)·j·u\*)^i/i!.
- ALL-ORDER: 4^m = 4^c·exp₃(3^(k+1)·j·u\*) (2996/2996 at N=26 AND N=34; 325/325 on the deep family
  k ≤ 12) — the whole power is one function of the u\*-multiple. T\* RUN = THE u\*-MULTIPLE: on
  depths L ∈ [k, 2k−5] the register is j·V_c's sliding window (1050/1050) and the feed ν is its
  next digit (630/630) — convergence, not pumping.
- ZERO-TAIL (I01 Autopsy 3 answered): after the freeze the input is 0^∞ and the checks are the
  digits of 4^m — now KNOWN to be the u\*-lane stream above. Census 5..3000: 2629 die on the
  first-order spine, 252 at the second-order boundary, 115 deep-zone residents — all dead by row
  21 via higher layers, uniformly covered by the all-order identity.
- THE REDUCTION THEOREM: Shadow(m) ⟺ CantorClean(4^c·exp₃(3^(k+1)·j·u\*)) — in the task's deg-form,
  with M = (m−c)/3^deg(c) (so 3^(k+1)·j = 3^(deg+1)·M): Shadow(m) ⟺ that deep stream of M·u\* is
  clean forever. Caveat: "M·u\* itself clean" is only first-order (necessary) — the exp₃ corrections
  are load-bearing (m = 7·3^k fires at row 2k+2 through j²u\*²/2).
- ROUTE: the residual is one named object — no exp₃-image of an integer u\*-multiple (with paid head
  4^c) is Cantor-clean — handed to I19. Census: no n·u\* (n < 10⁶) clean through 46 digits (record
  ρ = 29 at n = 822643); ρ unbounded ~ log_{3/2}, so a finite table can never finish it; the lane's
  weapon must be MahlerSharp's shape (integer linear forms in log 4 + growth control), with the
  all-depth same-core premise now CONCRETE: the core is u\* = log 4/3.

## NEW LEAN STATEMENTS (new file GSTTstarReduction.lean, ns GSTTstar; statements only)
```lean
def deg : ℕ → ℕ                                -- deg 0 = 0, deg 1 = 1, deg 4 = 5 (4^c < 3^(deg c+1))
def anchorOf (m : ℕ) : ℕ                       -- computable: the c ∈ {0,1,4} maximizing v₃(m−c)
def tstarWindow (r : ℕ) : ℕ := (4^r) % 729     -- frozen window (clean, in ⟨4⟩ mod 729)
def pending (L r : ℕ) : ℕ := ((4^r) / 3^(L+1)) % 729   -- rows L+1..L+6 of the node power
def d1 (w : ℕ) : ℕ := (w * lteCoeff 5) % 729    -- the 64-entry kernel: digits of w·u* (lteCoeff 5 ≡ u* mod 3^6)
/-- T1. THE STEP LAW (I14 LAW 4 as theorem; binomial + LTE + Law-6 stabilization). -/
theorem tstar_step (L r t : ℕ) (hL : 6 ≤ L) (ht : t < 3) :
    4^(r + t*3^L) % 3^(L+7) = (4^r + t * 3^(L+1) * d1 (tstarWindow r)) % 3^(L+7)
/-- T2. THE KILL RULE IS THE KERNEL'S DIGIT-0: child row L+1 = (d+t)%3; the murdered child. -/
theorem tstar_child_digit (L r t : ℕ) (hL : 6 ≤ L) (ht : t < 3) :
    digit3 (4^(r + t*3^L)) (L+1) = (digit3 (4^r) (L+1) + t) % 3
theorem tstar_kill (L r : ℕ) (hL : 6 ≤ L) : ∀ t < 3,
    survivesAt (r + t*3^L) (L+1) ↔ t ≠ (2 - digit3 (4^r) (L+1)) % 3
/-- T3. STATE: window frozen along every edge, set by the input's first 5 trits. -/
theorem tstar_window_frozen (L r t : ℕ) (hL : 6 ≤ L) (ht : t < 3) :
    tstarWindow (r + t*3^L) = tstarWindow r ∧ tstarWindow r = 4^(r % 243) % 729
/-- T4. T\* TRANSITION: register shift + kernel add + feed ν at the top. -/
theorem tstar_state_transition (L r t ν : ℕ) (hL : 6 ≤ L) (ht : t < 3)
    (hν : ν = digit3 (4^(r + t*3^L)) (L+7)) :
    pending (L+1) (r + t*3^L) = ((pending L r + t * d1 (tstarWindow r)) / 3) % 243 + ν * 243
/-- T5. ANCHOR: every m ≥ 5 has a unique deepest paid point (ties impossible for k ≥ 1). -/
theorem anchor_exists_unique (m : ℕ) (hm : 5 ≤ m) :
    ∃! c ∈ ({0,1,4} : Set ℕ), deg c ≤ v₃ (m - c) ∧ ∀ c' ∈ ({0,1,4} : Set ℕ), v₃ (m - c') ≤ v₃ (m - c)
/-- T6+T7. LAYERS: head free; spine rows = the u*-multiple, k-independent read. -/
theorem head_rows_free (c k j : ℕ) (h : 4^c < 3^(k+1)) : ∀ p ≤ k, digit3 (4^(c + 3^k*j)) p = digit3 (4^c) p
theorem spine_rows_ustar (c k j : ℕ) (h : 4^c < 3^(k+1)) (hj : j % 3 ≠ 0) :
    ∀ i ≤ k, digit3 (4^(c + 3^k*j)) (k+1+i) = digit3 (j * 4^c * lteCoeff k) i
/-- T8. THE ALL-ORDER IDENTITY: the whole power is one function of the u*-multiple. -/
def uStar : ℤ_[3]                                -- = lim lteCoeff L; digits 121022010212…
theorem uStar_eq_lteCoeff (L : ℕ) : (lteCoeff L : ℤ_[3]) ≡ uStar [MOD 3^(L+1)]
def exp3 : ℤ_[3] → ℤ_[3]                         -- Σ xⁱ/i!, convergent on 3ℤ₃
theorem power_is_exp_ustar (c k j : ℕ) : ((4:ℤ_[3])^(c + 3^k*j)) = (4:ℤ_[3])^c * exp3 (3^(k+1) * j * uStar)
/-- T9. THE REDUCTION THEOREM: shadow ⟺ the u\*-lane stream is clean (deg-form: replace k+1, j by
    deg c + 1, (m−c)/3^deg c — same stream; first-order shadow of M·u* is only necessary). -/
def cantorClean (x : ℤ_[3]) : Prop := ∀ p, digit3₃ x p ≤ 1
theorem shadow_iff_ustar_stream_clean (m : ℕ) (hm : 5 ≤ m) :
    EternallyShadowed m ↔ cantorClean ((4:ℤ_[3])^(anchorOf m) * exp3 (3^(v₃ (m - anchorOf m) + 1)
      * ((m - anchorOf m) / 3^(v₃ (m - anchorOf m))) * uStar))
/-- T10. CONVERGENCE (not pumping): on the spine window the T\* run IS the u\*-multiple —
    register digits and feed digit both coincide with the fixed 3-adic j·4^c·u\*. -/
theorem tstar_converges (c k j : ℕ) (hk : 6 ≤ k) :
    ∀ L, k ≤ L → L + 6 ≤ 2*k + 1 →
      (∀ i < 6, digit3 (4^(c + 3^k*j)) (L+1+i) = digit3₃ (j * 4^c * uStar) (L-k+i)) ∧
        digit3 (4^(c + 3^k*j)) (L+7) = digit3₃ (j * 4^c * uStar) (L+6-k)
/-- T11. FIRST-ORDER REJECTION (minor, per m — I14 LAW 2). -/
def rho (c j : ℕ) : ℕ := firstDirtyRow (j * 4^c * lteCoeff 40)   -- first dirty digit of j·V_c
theorem drop_of_ustar_multiple (c k j : ℕ) (h : 4^c < 3^(k+1)) (hj : j % 3 ≠ 0) (hρ : rho c j ≤ k) :
    firstDirtyRow (4^(c + 3^k*j)) = k + 1 + rho c j
/-- T12. THE HANDOFF SOCKET (route to I19): u\*-lane exclusion ⇒ the war. -/
theorem war_of_ustar_lane (H : ∀ c ∈ ({0,1,4} : Set ℕ), ∀ k ≥ deg c, ∀ j, j % 3 ≠ 0 → 5 ≤ c + 3^k*j →
    ¬ cantorClean ((4:ℤ_[3])^c * exp3 (3^(k+1) * j * uStar))) :
    ∀ m, 5 ≤ m → ¬ EternallyShadowed m
```

## BANKED LAWS USED (theorem names → files)
- I14 Laws 1–4 + statements 1–6 (swarm/I14-data.md; D1 in I14-data.json — recomputed, all 64 values
  match; occurring windows = the 32 clean ⟨4⟩-elements): kill rule, drop formula, spine tail,
  perturbation kernel — the transition's empirical base, now theorem-shaped.
- pow4_three_power_lte_exact, lteCoeff_mod3_one (GSTCanonicalTailLTE.lean:16/44) — 4^(3^L) = 1 +
  3^(L+1)·lteCoeff L, and lteCoeff ≡ 1 mod 3 (D1[w]₀ = 1 ⟹ kill rule);
- lteCoeff_step_mod (GSTNavigationUnitTail.lean:36), c_mod243_stable (ErdosTernary2.lean:3086) — Law-6
  stabilization u_L ≡ u\* — the kernel's depth-uniformity (d1 uses lteCoeff 5).
- shadow_child_top, shadow_two_children, shadow_perfect_binary_tree (GSTShadowPerfectTree.lean:105/115/208).
- wave_digit_periodic (GSTBladeWave.lean:252) — feed causality: row L+7 reads node mod 3^(L+7);
  prefaced_window_law, every_row_is_read (GSTClimbInfiniteFamily.lean:149/215) — rows as linear-form reads.
- I01 salvage: child_power_affine_transport, stabilized_window_table_exists (GSTStabilizedTransducer
  skeleton) — the binomial step at tree edges; I16 extension_rank_one_exact / tstar_stabilized_window
  (664-kernel form) — the same step, already Lean-stated by a sibling lane.
- EternallyShadowed, THE_REMAINING_CONTENT, comparator (GSTShadowGapReceipt.lean:122) — the socket;
  wall (m > 3^997) + level_seven_reach — squeeze in T12's assembly. HFTAIL: bypassed, never appears.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: no width is claimed to kill anything. The 6-wide core is ONE layer of an all-order 3-adic identity; per-width tables double (32/64/128/256 at widths 6/7/8/9 — the honest
   inverse limit, explicitly NOT collapsed); K_J = 858+Σ members die at their own rows via their
   own j·V_c read (drop formula covers each individually).
2. Copied-roof cut: no cut, no HFTAIL, no omegaShadowTailF — unconditional identities + a named
   external lane hypothesis (T12).
3. Signed/centered exponent or quotient of quiet powers: u\* enters via LTE on 4^(3^L) exactly; no
   256/4-style division; anchors are the canonical paid points; all arithmetic in ℕ/ℤ₃, no signed reps.
4. Bounded Navigation lift tables: T\* explicitly REFUSES finiteness (I01's grave) — the transition
   table is depth-uniform but the feed is not tabled; it is IDENTIFIED as the u\*-lane stream. Deep
   lift-delay (858, 1101, 3288, …) = deep-zone residents, each dying at its own correction row.
5. Infinite survivor families / telescopes alone: per-exponent exits are the certified drop formula
   (2437/2437 + 232/232 family + my 6042/6042); the universal quantifier is not claimed by T\* —
   it is routed, named, and owned by I19.
6. Conclusion renamed: THE HONEST FLAG. T8+T9 alone are identity-adjacent (that IS the reduction
   mechanic); the non-tautological content is T1–T7, T10, T11 (layer decomposition, convergence,
   closed-form kills) + the explicit external hypothesis in T12 — the MahlerSharp all-depth
   same-core premise made concrete: core = u\* = log 4/3, class = u\*-multiples under exp₃ —
   half-convicted on purpose: disclosed, not smuggled.
7. Dust/no-Cantorian wrappers: none — every observable is a digit read of 4^m or of a named 3-adic.

## WHAT REMAINS (the exact minor calculations + assembly steps left)
1. LAND NOW (near-paid): T1–T4 — binomial + pow4_three_power_lte_exact + lteCoeff stabilization + window freeze (order of 4 mod 729 = 243). Receipts: (B) 2496/2496, (B2) 2496/2496, (B') 2016/2016.
2. LAND NOW (I14's own statements 2/4/6 repackaged): T5–T7 + T11 — anchor bookkeeping, carry-free algebra. Receipts: (D) 6042/6042, (D2) 797/797, drop formula 2437/2437.
3. MODERATE: T8–T10 — the 3-adic API: uStar = lim lteCoeff (banked stabilization), exp₃ on 3ℤ₃
   (formal series; I16 Lane 3 needs the identical object — build once, share). Receipts: (A)
   2996/2996 twice, (A2) 325/325, (D'') 1050/1050 + 630/630.
4. THE HANDOFF (I19's war, not T\*'s): prove ∀ valid (c,k,j) with 5 ≤ c+3^k·j: the stream
   4^c·exp₃(3^(k+1)·j·u\*) has a dirty digit. Shape: MahlerSharp with integer linear forms in
   log 4 + growth/determinant control; same-core class = {exp₃-images of integer multiples of u\*}.
   Census: no n·u\* (n < 10⁶, 3∤n) clean through 46 digits (max ρ = 29 at n = 822643); all m ∈
   5..3000 dead by row 21. Fallback if I19 dies: T\* still yields the all-integer/all-negative
   classification of E in u\*-lane coordinates.
5. ASSEMBLY: T12 + wall (Cantorian K > 500 ⇒ K > 3^997) + level_seven_reach + THE_REMAINING_CONTENT.
