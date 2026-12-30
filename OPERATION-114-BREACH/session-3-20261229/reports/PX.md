# Operation 114 — seat PX (alien synthesis): THE QUIET-BAND MASTER LAW

Seat directory: `operation-114/wave-14/PX/`. Deliverables:
`erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PXAlienMasterLaw.lean` (22 theorems, 586 lines) and
`.../gst-new/PROBESPX.lean` (lane probe). Repository mathematics only (the monolith and the gst-new modules).
Labels: PROVED = complete Lean proof kernel-checked (core Lean 4.33.0-rc2 harness with byte-exact stand-ins, see §4);
VERIFIED = exact-integer computation with the stated ranges.

## 1. EXACT PROPOSED THEOREM (master law, `op114_px_alien_master_law`)

Notation of the repository: `digit3 R p = R / 3^p % 3`, `carry4 R p = (4 * (R % 3^p)) / 3^p`,
`Nav(s,b) = gstNavigationConstant s b = 4^(3^s b) / 3^(s+1)`, `Past_d = gstParadoxPast s (Nav(s,·)) d`,
`W_s(n) = GSTWorldtraceMahler.worldtraceWitness n s`, `U_p = gstUJumpExact` of the unit sheet cell of `4^(3^s n)` at row p
(`graph 1 (3^s n) p`), `Π(s,a,3,t) = pbRotate s a 3 t` (PB's signed-mirror rotation), `K = 3^s * (a + 27 t)`.

**Hypotheses:** `s ≥ 3`, `a < 27`, `t < 3`, and QUIET: `∀ q ≤ s + 4, digit3 (4^(3^s · (a + 27t))) q ≠ 2`
(the lifted power has no ternary digit two in rows 0 … s+4, i.e. the lifted Navigation state is quiet through its cut 3).
Put `X := digit_2(Nav(s,a)) = 1 ∧ (digit_3(Nav(s,a)) + t) % 3 = 1` (cut digits of the BASE state).

**Conclusion (one conjunction, seven stages):**
1. (PF) for all `p ≤ s+4`: `carry4 p ∈ {0,1}` and `digit3 p ∈ {0,1}`; for all `p < s+4`: `carry4 (p+1) = digit3 p`.
2. (S4) `digit3 (s+4) = (digit_3(Nav(s,a)) + t) % 3 ≠ 2` and `digit3 (s+3) = digit_2(Nav(s,a))`.
3. (S1, PB) `1 + Past_4 = 4^K % 3^(s+5)`; `Past_3` of the lifted state = `Past_3` of the base state;
   `event(Π) = mirror( pbRowEvent (1 + Past_4) (s+4) )` — the rotation's event is read off the Paradox Past alone.
4. (PB, S2) `event(Π) = DESTROY ↔ X`; `event(Π) = NEITHER ↔ ¬X`; `event(Π) ≠ CREATE`, `≠ SURVIVE`.
5. (PE) `3^(s+5) ∣ W_s(a + 27t) ↔ event(Π) = DESTROY ↔ digit3 (s+3) = 1 ∧ digit3 (s+4) = 1`;
   and `3^(s+4) ∣ W_s(a + 27t) ↔ digit3 (s+3) = 1`.
6. (S3) `(a + 27t) % 27 ∉ {3, 8, 13, 15, 18, 20, 25}`.
7. (S6) `∀ p ≤ 4, 0 ≤ U_p`; consequently `¬ RowFourClass (K % 81)`, `K % 27 ∉ {14, 18, 19, 25}`, `K % 9 ∉ {5, 6}`.

Corollaries (PROVED): `op114_px_alien_master_law_plain` (the `t = 0` form), `op114_px_jump_six_iff_destroy`
(`U_(s+4) = 6 ↔ event(Π) = DESTROY`: the S6 observable and the PB/S2 observable coincide on the band),
`op114_px_three_lifts` (a quiet base cut excludes exactly one of its three lifts: the one with
`t' = (2 − digit_3(Nav(s,a))) % 3` exposes a digit two at the cut row).

The alien content is stage 5: *the Worldtrace witness precision of the lifted origin is the mirror event of the signed-mirror
rotation of its cut row* — a PE quantity (3-adic precision of an integer witness) equals a PB/S2 quantity (an event class),
with PF's four-cell band as the only bridge between them, S4 supplying the cut digit, S1 the Past packet that carries the event,
S3 and S6 the residue/jump consequences of the same hypothesis.

## 2. NEW OPERATION

None beyond the composition. The chain PF → S4 → S1 → PB → S2 → S3 → S6 → PE has not been written down before; the
identification "CREATE cell (1,1) = jump-6 cell = DESTROY event of the rotation = first new witness precision" is new.

## 3. FULL DERIVATION (every step is a theorem of PXAlienMasterLaw.lean)

- Stage PF: `op114_pf_power_quiet_band` (PF L278) gives the band directly.
- Stage S4: `pb_orbit_digit s a 3 t` (PB L335 = S4 odometer) gives `digit_(s+4)(lifted) = (digit_3(Nav(s,a)) + t) % 3`;
  `pb_lift_digit_below` (PB L270) at `i = s+3` and S4's bridge `op114_s4_navigation_digit_is_power_digit` give
  `digit_(s+3)(lifted) = digit_2(Nav(s,a))`. `≠ 2` is the hypothesis at row `s+4` (`op114_px_quiet_lift_digit`).
- Stage S1/PB: `pb_lift_past_power`, `pb_lift_past`, `pbRotate_event_of_past` (PB L295, L283, L486; each uses S1's
  `op114_s1_paradox_past_navigation_power_residueS`) — `op114_px_past_packet`.
- Stage PB/S2 (`op114_px_quiet_row_event`, generic quiet row `p ≤ P`):
  (a) no SURVIVE, no DESTROY: both need `digit = 2` (`gst_omega_event_survive_iff_raw` L8044, S2 `gst_omega_event_destroy_iff_raw`);
  (b) in the band, S2 law 3 (`gst_mirror_moving_event_iff_create_or_destroy_massV2S`) says mirror-moving ↔ mass ∈ {2,5,9,10};
      band masses are {0,1,4,5}, so mirror-moving ↔ cell (1,1); S2 law 1 (`gst_mirror_fixed_event_is_survive_mass_cellV2S`)
      says mirror-fixed-active ↔ mass ∈ {8,11}, impossible in the band (`op114_px_band_mirror`);
  (c) CREATE → mirror-moving (S2 law 2 `gst_mirror_exchanges_create_destroy`: mirror CREATE = DESTROY ≠ CREATE), hence
      CREATE → cell (1,1); conversely cell (1,1) → Active ∧ moving → event ∈ {CREATE, DESTROY, SURVIVE} → CREATE by (a).
      So `event = CREATE ↔ cell (1,1) ↔ NEITHER otherwise`, and the mirror is DESTROY / NEITHER accordingly.
  At the cut row `s+4` the carry is the digit of row `s+3` (`op114_pf_quiet_carry_is_previous_digit`), so cell (1,1) ↔ X.
  `pbRotate_event` identifies the rotation's event with the mirror of the row event (`op114_px_rotation_event`).
- Stage PE: `op114_pe_worldtrace_witness_law 0 (a+27t) s 2` (PE L311; needs `3 ≤ s` and `4^0 < 3^(s+1)`):
  `3^(s+5) ∣ W_s(a+27t) ↔ digit3 (s+3) = 1 ∧ digit3 (s+4) = 1`, which by stage S4 is X, which by stage 4 is DESTROY.
- Stage S3: `op114_s3_residue_navigation_law` (S3 L476, `s ≥ 2`): each of the seven origin classes forces
  `gstDigit (Nav(s,b)) 2 = 2`, i.e. `digit3 (4^(3^s b)) (s+3) = 2` by S4's bridge — contradicting QUIET at row `s+3`.
- Stage S6: band cell → `gstUJumpExact` ∈ {10, 16, 0, 6} by `gst_u_jump_exact_table` (GSTGraphV2CoupledUFlux.lean L136);
  `op114_s6_unit_graph_carry_digit` identifies the unit-sheet cell with `(carry4, digit3)`; the contrapositives
  `op114_s6_nonnegative_jump_row4_excludes_mod81`, `op114_s6_nonnegative_jump_row3_excludes_mod27` and
  `op114_s6_mod9_negative_jump_row2` give the class exclusions.

## 4. MACHINE VERIFICATION

- Lean: `PXAlienMasterLaw.lean` compiles with **0 errors** in the core-Lean harness (`wave-14/PX/mk_harness.sh`): the import block is
  replaced by `import HarnessPX`, a prelude generated by `wave-14/PX/gen_prelude.py` from the real sources — 26 verbatim definitions
  (monolith L4759–4763, 4766, 4769, 4778–4781, 4874, 5102–5103, 5108–5110, 6844–6854, 8023–8028, 8030–8039, 8066–8076, 8279–8280,
  8991, 8993, 13005, 13007; SevenAxisBridge L22, L25; PB L29–38, 41, 90–99, 464–465; U2D L11–12; Residue81 L13–15) and 42
  ingredient theorems re-declared as axioms with byte-exact statements (plus three signature stubs for objects the
  deliverable never unfolds: the V2 graph, `gstUJumpExact`, `worldtraceWitness`). `#print axioms` on all 22 theorems: every dependency is one of the
  ingredient theorems (plus Lean's `propext, Classical.choice, Quot.sound`); no sorry/admit/axiom/native_decide/set_option in the deliverable.
  The file itself needs the repository's Mathlib lane (module imports); `PROBESPX.lean` returns every signature there and checks the
  definitional coincidences (all `rfl`). Harness: `HARNESS PASS, errors 0, axiom lines 22`; probes: 0 errors.
- Exact integers (`wave-14/PX/verify_links.py`, `python3 -I`, log `verify_links.out`):
  - L0 U-jump table reproduced from `jumpWith`; band values {0, 6, 10, 16}.
  - L1 quiet rows (K = 1..399, rows 1..Q, Q ≤ 12): 815 cells checked, 270 CREATE, 0 violations of "cell in band, carry(p) = digit(p−1), CREATE ↔ (1,1), else NEITHER".
  - L2 S3 residues (s = 2..5, all b mod 27): 0 violations; origin classes with power quiet through row s+3: exactly 8 of 27, {0, 4, 7, 9, 12, 16, 21, 22}.
  - L3 U-jump on quiet cells (K = 1..399): negative 0, nonnegative 1133.
  - L3b S6 classes (K = 0..80): classes mod 9 {5,6}, mod 27 {14,18,19,25}, mod 81 (14 classes) all force digit 2 and a negative jump; 0 violations.
  - L4 (s = 3..6, b = 1..399, power quiet through s+4): CREATE at row s+4 ⟺ 3^(s+5) ∣ W_s(b) ⟺ mirror event DESTROY: 0 violations;
    312 cores, precision present 80, absent 232.
  - L5 run form (s = 3..6): 3^(s+3+n) ∣ W_s(b) ⟺ rows s+3..s+2+n all one ⟺ CREATE at rows s+4..s+2+n: 51 configurations, 0 violations.
  - L5' lifted cut k = 3 (s = 3..6, a < 27, t < 3, lifted power quiet through s+4): cut digit = (digit_3(Nav(s,a)) + t) % 3,
    row s+3 conserved, rotation DESTROY ↔ X: 64 configurations, 0 violations; DESTROY 16, NEITHER 48.
  - Instances at s = 3 (lane-only `decide` checks in PROBESPX.lean): b = 43 (K = 321) rows 0..7 = 1,0,0,0,1,1,1,1, 3^8 ∣ W_3(43), 3^9 ∤ W_3(43);
    b = 7 (K = 189) rows 0..7 = 1,0,0,0,1,1,0,1, 3^7 ∤ W_3(7).

## 5. COUNTEREXAMPLE SEARCH — LINKS THAT FAILED (discarded)

- **"Quiet rows force a NEGATIVE U-jump" — FALSE.** On the band the jumps are 10, 16, 0, 6 (L3: 0 negative of 1133). Negativity (−8, −6) is the
  signature of the digit-two Happy cells. The repaired link is the contrapositive use of S6: quiet ⟹ nonnegative jump ⟹ exponent outside S6's classes.
- **"S3 residue classes ⟹ S6 U-jump sign" — NOT A LINK.** S3's classes are on the origin b mod 27 at level s; S6's on the exponent K mod 27.
  For s ≥ 3, K = 3^s b ≡ 0 (mod 27) and the S6 row-3 law is vacuous; at s = 2 only {8, 20} of S3's seven classes map into an S6 class (L7).
- **"Quietness forces new witness precision" — FALSE.** 58 of 118 cores quiet through s+3 (s = 2, 3, b < 200) have no 3^(s+4) ∣ W (L6; PE's own
  counterexample K = 63 is one). The master law therefore states an equivalence, not a forcing.
- **"Quietness forces the rotation to be DESTROY" — FALSE** (same data: 48 of 64 lifted configurations are NEITHER).
- A first version of the run-form check (L5) reported 27 violations: an indexing slip in the script (rows off by one), corrected; the mathematics held.

## 6. WHAT THE MASTER LAW DOES AND DOES NOT SAY ABOUT THE TARGET

It says: under the quiet-band hypothesis the lifted Navigation state's cut digit is a rotation of the base cut digit (S4), the signed-mirror
rotation of its cut row is an event read off the Paradox Past (S1, PB) that can only be DESTROY or NEITHER (S2), the Worldtrace witness of the
origin has its first new precision exactly in the DESTROY case (PE), the origin avoids seven residue classes mod 27 (S3), and the exponent
avoids S6's classes because the quiet band forces nonnegative U-jumps (S6).

It does not say anything toward a contradiction: both branches are realized by genuine quiet powers (K = 321: DESTROY with precision;
K = 189: NEITHER without), every consequence is consistent with a fully quiet (Cantorian) power — if one existed at level s ≥ 3 the law would
merely describe it. The residue exclusions are finite-level digit-position constraints (equivalent to quietness at the row, the closed route
"intersection theorems from digit positions"), and the precision clause is an equivalence. Remaining obstruction: the target needs a
contradiction from quietness at ALL rows; the chain shows the quiet band is a self-consistent world (band cells, jump ≥ 0, CREATE ⟺ jump 6 ⟺
precision) in which no module's law is violated.

## 7. VERDICT: STRONG (as a composition) / no progress on the target

An eight-module master law is proved end-to-end in Lean and confirmed on exact integers; it does not touch the target.
