# I01 — THE STABILIZED TRANSDUCER T* (Third-Eye seed, developed to full power → AUTOPSIED)

Repo @5dba1ba. Frame: T* = finite automaton governing the survivor tree above depth j₀, reading m's
eventually-zero ternary digit stream. Outcome: pillar (1) FINITENESS DIES (§2); pillars (2)+(3)
survive as TRUE conditional minors, banked below as salvage. All laws green.

## THE IDEA (one paragraph)
An eternal shadow m walks the survivor tree (nodes = surviving residues r mod 3^L; exactly 2^L per
level, perfect binary — `shadow_perfect_binary_tree` PT:208) by its digit stream t_L = digit3 m L;
the depth-(L+1) check is digit3 (4^m)(L+1) = (d_L + t_L) % 3 ≠ 2 with d_L the pending digit of node
m mod 3^L (`shadow_child_top` PT:105, `shadow_two_children` PT:115). By the wall m > 3^997, so above
any fixed j₀ the walk has ≥ 998 − j₀ nontrivial steps before the freeze (3^L > m ⇒ node frozen = m,
ZERO TAIL). The seed's bet: Law 6 ((z_s,u_s) mod 3^j constant for s ≥ j) makes the walk's STATE
finite above j₀, so the walk = a run of a finite T* on an eventually-zero input; then (a) T* exists,
(b) pumping/decimation: every accepted eventually-zero input above {0,1,4} decimates to a shorter one
⇒ least shadow < 3^(j₀+N+2), (c) wall squeezes: j₀+N ≤ 995 kills all m ≥ 5. War = 2 theorems + 1
table. The bet on the state is the failure point.

## WHY IT KILLS — and where it dies (exact autopsy)
Intended reduction (valid as conditional): T* with N cross-depth behavior classes ⇒ least shadow m₀
satisfies m₀ < 3^(j₀+N+2) ∨ (m₀ paid-congruent mod 3^(j₀+1) ∧ ≤ N+1 nonzero digits above j₀); wall
m₀ > 3^997; j₀+N+2 ≤ 997 ⇒ residual prongs = sparse/finite families for the 128-class dispatch
(`level_seven_reach` PT:421). AUTOPSY 1 — STATE DOES NOT STABILIZE, ONLY THE C-TOWER DOES: Law 6
fixes every digit of c_s at rows ≤ s to a fixed 3-adic c_∞ (lteCoeff_step_mod :36, c_mod243_stable
ET2:3086), so the transport COEFFICIENTS are s-independent — but the walk's state is the NODE
r_s = m mod 3^s with its accumulated POWER 4^{r_s}: the next checks read rows of 4^{r_s}·(4^{3^s})^z,
and the power map x ↦ 4^x is not finite-state (its carry IS the partial product 4^{r_s}: 3^s values,
`node_power_coding_injective` below). Window filters are finite-state multiplication codings
(bounded carries, coefficient λ_r = 4^r·c_∞); the ACCUMULATED coefficient is not. Honest per-width
tables exist and are s-independent (`stabilized_window_table_exists` below) — but they nest as an
inverse limit; no banked law collapses them. AUTOPSY 2 — NOTHING TO CUT: node_s is strictly
increasing until the freeze, frozen after; the node sequence NEVER repeats, so decimation has no loop
— every cut must act through a behavior quotient, i.e. precisely through T*. AUTOPSY 3 — THE
ZERO-TAIL IS THE WAR: past the freeze the input is 0^∞ and the node is m; the pending checks are the
digits of 4^m above row log₃m — the raw conjecture (seed kill-criterion #2 fires verbatim). The
genuinely banked-dead zero-tail is the LOW-zero one (×3 tower): `tower_dust_empty` CL:1090.
AUTOPSY 4 — GRAVE #4'S SHADOW: T* finiteness is an ALL-DEPTH SAME-CORE premise — exactly the shape
the MahlerSharp note flags provider-less; deep-lift-delay (858,1101,3288,…) is its empirical shadow.

## NEW LEAN STATEMENTS (new file GSTStabilizedTransducer.lean, statements only)
```lean
/-- Suffix acceptance: node r at depth s accepts digit stream z when every row of
4^(r + 3^s·z) is clean. -/
def SurvivesSuffix (s r z : Nat) : Prop := ∀ p, digit3 (4^(r + 3^s*z)) p ≠ 2

/-- T* EXISTS: ≤ N behavior classes above j₀, CROSS-DEPTH coherent — the class of a
node at any depth ≥ j₀ determines its suffix acceptance at every depth. -/
def StabilizedTransducerExists (j₀ N : Nat) : Prop :=
  ∃ cls : Nat → Nat → Fin N,
    ∀ a ≥ j₀, ∀ r < 3^a, ∀ b ≥ j₀, ∀ r' < 3^b, cls a r = cls b r' →
      ∀ z, SurvivesSuffix a r z ↔ SurvivesSuffix b r' z

/-- (1) HONEST STABILIZED OBJECT (TRUE, minor): the w-width window check at
sheet s is s-independent for s ≥ w+1 — one explicit finite table per width. -/
theorem stabilized_window_table_exists (w : Nat) :
    ∃ tbl : (Nat × Nat) → Nat → Bool,
      ∀ s ≥ w + 1, ∀ m,
        tbl ((4^(m % 3^s) % 3^w, (4^(m % 3^s) / 3^(s+1)) % 3^w)) ((m / 3^s) % 3^w)
          = decide (∀ p, s < p → p ≤ s + w → digit3 (4^m) p ≠ 2)
-- kernel receipt instance: stabilized_window_table_w4_receipt (w = 4, decide)

/-- (2) Step transport with stabilized coefficients (binomial, minor). -/
theorem child_power_affine_transport (s r t : Nat) (hs : 1 ≤ s) (ht : t < 3) :
    4^(r + t*3^s) % 3^(s+3) = (4^r * (1 + t * 3^(s+1) * lteCoeff s)) % 3^(s+3)

/-- (3) PUMPING/DECIMATION (TRUE, minor conditional): T* + a nontrivial state-walk
repeat ⇒ a strictly smaller eternal shadow, same mod-3^(j₀+1) class. -/
theorem shadow_decimation_step (j₀ N : Nat) (hT : StabilizedTransducerExists j₀ N)
    (m : Nat) (hm : EternallyShadowed m)
    (hcut : ∃ a b, j₀ ≤ a ∧ a < b ∧ b ≤ j₀ + N + 1 ∧ (m / 3^a) % 3^(b - a) ≠ 0) :
    ∃ m', EternallyShadowed m' ∧ m' % 3^(j₀+1) = m % 3^(j₀+1) ∧ m' < m

/-- (4) STRONGEST: the least-shadow squeeze. T* small + the wall forces every
shadow ≥ 5 to be paid-congruent AND sparse — a concrete residual family. -/
theorem least_shadow_bound_of_transducer (j₀ N : Nat)
    (hT : StabilizedTransducerExists j₀ N) (m : Nat)
    (hm : EternallyShadowed m) (hm5 : 5 ≤ m) (hwall : 3^997 < m)
    (hN : j₀ + N + 2 ≤ 997) :
    m % 3^(j₀+1) ≤ 4 ∧
      ∃ ks : List Nat, ks.length ≤ N + 1 ∧
        ∀ k, j₀ ≤ k → digit3 m k ≠ 0 → k ∈ ks

/-- (5) Assembly socket: transducer + wall + a sparse-family kill = the war. -/
theorem war_of_transducer_and_wall (j₀ N : Nat)
    (hT : StabilizedTransducerExists j₀ N) (hN : j₀ + N + 2 ≤ 997)
    (hsparse : ∀ m, EternallyShadowed m → 5 ≤ m →
      (∃ ks : List Nat, ks.length ≤ N + 1 ∧
        ∀ k, j₀ ≤ k → digit3 m k ≠ 0 → k ∈ ks) → False) :
    ∀ m, 5 ≤ m → ¬ EternallyShadowed m

/-- (6) Kill census: the state coordinate does not compress — the node's power is a
full-depth code (ord₃(4) = 3^s at modulus 3^(s+1)). -/
theorem node_power_coding_injective (s : Nat) (r r' : Nat)
    (hr : r < 3^s) (hr' : r' < 3^s) :
    4^r % 3^(s+1) = 4^(r' % 3^s) % 3^(s+1) ↔ r = r'

/-- (7) Paid zero-tails below 8 (restated banked: cantorian_survivors_below_eight). -/
theorem paid_zero_tails_exact (m : Nat) (hm : m < 8)
    (h : ∀ p, digit3 (4^m) p ≠ 2) : m = 0 ∨ m = 1 ∨ m = 4
```

## BANKED LAWS USED (names → files)
- Law 6 STABILIZATION — SEAM_DISSECTION.md T4; lteCoeff_step_mod (GSTNavigationUnitTail.lean:36),
  c_mod243_stable (ErdosTernary2.lean:3086), lteCoeff_mod243 (GSTNavigationUnitTail.lean:60).
- gst_navigation_constant_general_recurrence (ErdosTernary2.lean:5378) + gst_navigation_affine_split
  (:5583) + gst_affine_cut_digit (:5458) — lift grammar / cut algebra feeding (2).
- prefaced_window_law (GSTClimbInfiniteFamily.lean:149) + every_row_is_read (:215) — rows v+1..2v+1
  of 4^(3^v·u+r) = rows of the linear form 4^r+3^(v+1)(4^r·c(v)·u); the engine of (1) with Law 6.
- shadow_child_top (:105) + shadow_two_children (:115) + shadow_perfect_binary_tree (:208)
  (GSTShadowPerfectTree.lean) — the tree step law.
- pow4_mod_window_class (GSTShadowGap.lean:105) + digit3_mod_window (:80) + survivors_are_lived_in
  (:549) + shadow_count_exact (:512) — window invariance + 2^L census (no-collapse obstruction).
- level_seven_reach + survivorTable7 (GSTShadowPerfectTree.lean:421/:335) — 128-class dispatch.
- pair_law (GSTClimbInfiniteFamily.lean:70) — every shadow's v₃-core ≡ 1 mod 3; tower_dust_empty
  (:1090) — low-zero tail banked-dead.
- THE_REMAINING_CONTENT + comparator_iff_even_digit_two (GSTShadowGapReceipt.lean:122/:77) — socket.
- Wall (BRIEF-banked, main-branch kill assembly): Cantorian K > 500 ⇒ K > 3^997;
  W1000/inv2W1000/K1000 receipts — the 3^997 squeeze in (4)/(5).
- cantorian_survivors_below_eight (GSTClimbInfiniteFamily.lean:542) — paid points in (7).

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: the salvage (1) is per-width — ALONE it is this grave (K_J = 858+Σ_{j=7..J}3^j
   survives every fixed width); escape requires the all-depth quotient — which is what dies. CONVICTED.
2. Copied-roof cut from the guard: no HFTAIL/omegaShadowTailF anywhere in the chain; pumping uses
   minimality + wall receipts only. Clean.
3. Signed/centered exponent: all nodes canonical representatives r < 3^s. Clean.
4. Bounded lift tables: T*'s state space is an unbounded-depth table in disguise; the deep-lift-delay
   family is the empirical form of this obstruction. THE ROUTE DIES HERE.
5. Families/classification alone: pumping + tables produce no per-exponent exits. Convicted as salvage.
6. Conclusion renamed: StabilizedTransducerExists is NOT a rename of ¬shadow (it yields bound +
   paid-congruence + sparsity) — but it IS an all-depth same-core global premise, the exact shape
   MahlerSharp flags provider-less. Half-convicted: honest flag.
7. Dust/no-Cantorian wrappers: none; tower direction cites tower_dust_empty directly. Clean.

## WHAT REMAINS (exact minor work + assembly)
1. LAND NOW (minor, true): (1)+(receipt w=4), (2) (one binomial), (7) (restated banked) — per-width
   s-independent tables + the step law: the seed's true content.
2. LAND NOW (minor conditional): (3)+(4)+(5) — pigeonhole on the state walk + cross-depth behavior
   transfer + minimality; auto-finishes the war the day ANY finite collapse is found, via the wall.
3. DO NOT FUND: T* finiteness. Every honest state coordinate (node class, 3^s values; carried power
   4^{r} mod 3^{s+w}; coding λ_r = 4^r·c_∞) grows in s; 2^L census + injective coding (6) show no collapse.
4. REDIRECT: the two residual prongs — paid-congruent (m ≡ 0,1,4 mod 3^{j₀+1}) and sparse (≤ N+1
   nonzero high digits) — are what a future frame must eat; level-7 dispatch + the tower_dust template
   (pin → Bézout → kernel residue → fire) is the right weapon for both.

## VERDICT
KILLED — stabilization is not actually finite (Law 6 fixes the c-tower coefficients, not the carried
node power: state = accumulated 4^{m mod 3^s}, 3^s values, node trajectory injective until the freeze
so decimation has no loop to cut) and the zero-tail check is not minor (past the freeze the checks ARE
the digits of 4^m — the raw conjecture). Salvage: (1)–(2) tables + (3)–(5) pumping engine, all minor.
