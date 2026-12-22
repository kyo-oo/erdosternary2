# I13 — PACKET GENEALOGY AS WELL-FOUNDED FOREST: THE BIRTH-BANK CONSERVATION AUDIT

## THE IDEA
The authentic history x_t = 2^t (t ≤ N = 2m, microgate 2d+c = e+3c′) is a well-founded forest of
packet-lives. Every 2 ever visible has a unique birth certificate (CREATE at t0 < N, packet rows
[a,b], deficit δ = 3^a − (2^t0 mod 3^a)); the packet survives per row r exactly while 2^h·δ < 3^r,
peels bottom-first ≤1 row/doubling, and dies permanently at first DESTROY (carry to same-column
absorber, never returns to vertical life) — HFTAIL §6 packet law, now receipt-verified [paper/exact,
r ≥ 1: 1197/1197 births; age oracle 366/366; commands below]. THE AUDIT: the terminal live set of
4^m = 2^N is exactly the disjoint union of surviving rows over all certificates
(birth_bank_conservation); so EternallyShadowed m ⟺ EVERY certificate ever issued in [0,N] is fully
dead at N. The forest is well-founded in three banked ranks (vertical /3 descent, horizontal /4
genuine predecessor, temporal t0 < t), so the audit is complete: no live 2 unaccounted, no birth
uncaused. THE SELECTOR = the birth-bank ledger: LED:112 (parentPast(A,K) + 3^K·W(K) = W(0) +
A·childPast(K)) is the exact conservation of the birth bank across each descent edge of the coupled
world; with A = 4^(3^s) ≡ 1 (mod 3) invertible, the child bank is the exact affine transport
childPast ≡ A⁻¹(parentPast − W(0)) (mod 3^K) of the parent bank — digit-causal, all depths.
NEW BASE LEMMA (receipt 8/8): lteCoeff S ≡ 7 (mod 9) ∀S ≥ 1 (constant under S ↦ S+1 since the
cube-correction terms carry 3^(S+1) ≥ 9), hence 4^(3^S) has its FIRST 2 at exactly row S+2 and
4^(2·3^S) at row S+1 — every pure-scale landing sheet is provably non-quiet.

## WHY IT KILLS
Every m ≥ 5 splits: (i) m mod 9 ∈ {2,5,6,7,8} — dead at the mod-27 audit (4^m mod 27 ∈ {16,25,19,22,7},
each has a 2 in rows 0..2; paper/exact, period 9; quiet-compatible residues are exactly {0,1,3,4}). (ii) s = v₃(m) ≥ 1, unit u mod 9 ∉
{4,7} — banked guard normalization (quiet ⇒ head) kills it. (iii) otherwise the certified descent
applies: u = 3n+r, r ∈ {1,2}, child exponent m′ = m − r·3^s < m with child unit n, child head/guard
certified (five-of-nine; the 256/64 trap child is NOT certified — unit 1 fails the head). Iterating
on the well-founded exponent: the chain lands at unit 1 or 2 (pure scale S ≥ 1: NON-QUIET by the new
base lemma) or at a non-head unit (non-quiet by (ii)). The shadow hypothesis forces quiet down every
edge — the transport lemma (quiet parent + certified genuine child ⇒ quiet child, ledger-backed) —
contrapositive: the landing's non-quietness is a CREATE on a true ancestor sheet, and BAD:62/BAD:86
+ GateTransport:78 transport any coupled Happy event onto the TRUE seed and TRUE digit of the
ORIGINAL word: a witnessed terminal 2 at a computable row of 4^m. The genealogy certificate then
reads off the birth: t0 = N − v₂(3^ρ − 2^N mod 3^ρ) < N with 2^(N−t0)·δ < 3^ρ (inverse-age oracle,
finite per (row,time); audit window [N−2r, N] since age < 2r) — a birth at actual time < N whose
packet lives to N. Universal: every m ≥ 5 is in exactly one branch; escapes {0,1,4} are exactly the
no-certified-child stoppers (m=4: only child candidate 64 has unit 1, not a head). Crown via banked
crown_of_shadow_set.

## NEW LEAN STATEMENTS (file skeleton `I13BirthBankGenealogy.lean`, statements only)
```lean
def mDig (t r : Nat) : Nat := (2^t / 3^r) % 3
def isCreate (r t : Nat) : Prop := 0 < t ∧ mDig t r = 2 ∧ mDig (t-1) r ≠ 2
def pDef (t a : Nat) : Nat := 3^a - (2^t % 3^a)
def isPacketBirth (t a b : Nat) : Prop := a ≤ b ∧ 0 < t ∧ (∀ r, a ≤ r → r ≤ b →
  mDig t r = 2 ∧ mDig (t-1) r ≠ 2) ∧ (0 < a → mDig t (a-1) ≠ 2) ∧ mDig t (b+1) ≠ 2
def vTwo : Nat → Nat := fun n => if n = 0 then 0 else
  if n % 2 = 1 then 0 else (vTwo (n/2)) + 1   -- 2-adic valuation, termination_by n

theorem microgate_dichotomy : ∀ t r : Nat, 0 < t → mDig t r = 2 →
  mDig (t-1) r = 2 ∨ (mDig (t-1) r = 1 ∧ isCreate r t)
theorem birth_certificate_unique : ∀ N r : Nat, 0 < r → mDig N r = 2 →
  ∃! t0 : Nat, t0 ≤ N ∧ isCreate r t0 ∧ ∀ τ, t0 ≤ τ → τ ≤ N → mDig τ r = 2
theorem packet_lifetime_exact : ∀ t a b r : Nat, 0 < r → isPacketBirth t a b → a ≤ r → r ≤ b →
  (∀ h : Nat, 2^h * pDef t a < 3^r → ∀ j, j ≤ h → mDig (t+j) r = 2) ∧
  (2^(Nat.find (fun h => 3^r ≤ 2^h * pDef t a)) * pDef t a ≥ 3^r →
     mDig (t + Nat.find (fun h => 3^r ≤ 2^h * pDef t a)) r ≠ 2)
theorem inverse_age_oracle : ∀ N r : Nat, 0 < r → mDig N r = 2 →
  isCreate r (N - vTwo (3^r - (2^N % 3^r))) ∧ 2^(vTwo (3^r - (2^N % 3^r))) ≤ 3^r - (2^N % 3^r)
theorem age_window_finite : ∀ N r : Nat, vTwo (3^r - (2^N % 3^r)) < 2 * r
theorem birth_bank_conservation : ∀ N : Nat, noTernaryTwo (2^N) = true ↔
  ∀ t a b : Nat, t ≤ N → isPacketBirth t a b → 3^b ≤ 2^(N - t) * pDef t a
theorem row_periodicity_pin : ∀ r t : Nat, 1 ≤ r → mDig (t + 2 * 3^r) r = mDig t r
theorem pure_scale_sheets_carry_a_two : ∀ S : Nat, 1 ≤ S →
  (lteCoeff S) % 9 = 7 ∧ mDig (2 * 3^S) (S + 2) = 2 ∧ (∀ r < S + 2, mDig (2 * 3^S) r ≤ 1) ∧
  mDig (4 * 3^S) (S + 1) = 2 ∧ (∀ r < S + 1, mDig (4 * 3^S) r ≤ 1)
theorem ledger_child_bank_affine : ∀ (A W0 K pP cP w : Nat), A % 3 = 1 →
  pP + 3^K * w = W0 + A * cP → ∃ inv : Nat, A * inv % 3^K = 1 % 3^K ∧
    cP % 3^K = (inv * (pP + 3^K - W0 % 3^K)) % 3^K
theorem descent_step_transport : ∀ s u : Nat, 1 ≤ s → u % 3 ≠ 0 → u % 9 = 4 ∨ u % 9 = 7 →
  ∀ n r : Nat, r = 1 ∨ r = 2 → u = 3 * n + r → 3^(s+1) * n < 3^s * u →
  GenuineChildCertified s u n →            -- head + carry-word certificate (Bridge B, banked)
  noTernaryTwo (4^(3^s * u)) = true → noTernaryTwo (4^(3^(s+1) * n)) = true ∨
  ∃ p : Nat, digit3 (4^(3^s * u)) p = 2   -- quiet descends, or a witnessed parent CREATE fires
theorem genealogy_terminal_birth_forcing : ∀ m : Nat, 5 ≤ m → EternallyShadowed m →
  ∃ (ρ t0 : Nat), t0 < 2 * m ∧ isPacketBirth t0 (packetBottom ρ t0) (packetTop ρ t0) ∧
    2^(2*m - t0) * pDef t0 (packetBottom ρ t0) < 3^ρ ∧ digit3 (4^m) ρ = 2
theorem crown_genealogy : ∀ m : Nat, EternallyShadowed m → m ∈ ({0, 1, 4} : List Nat)
```

## BANKED LAWS USED
- LED:36 seeded_mass_past_future, LED:112 coupledOrbit_past_synchronization (GSTInfiniteCoupledLedger.lean) — the birth-bank conservation backbone [Lean source].
- BAD:62/86/99/116 + GateTransport:78 (GSTInfiniteBadTransport.lean, GSTInfiniteGateTransport.lean) — no-world-shift: coupled Happy = terminal CREATE on the ORIGINAL word [Lean source].
- COL:59/134/157/185/206/218 (GSTInfiniteCollision.lean) — D+4Z=R+Ac, one-digit original-suffix consumption, true ×4 carry [Lean source].
- BoundaryRigidity:223 canonical_boundary_packet_exact; TailLTE:16/44 pow4_three_power_lte_exact, lteCoeff_mod3_one; SevenAxisBridge:85 canonical_cell_exact (12-cell (carry,digit) transducer); CarryDynamics:11/18 — base lemma + transport machinery [Lean source].
- Guard normalization (heads u mod 9 ∈ {4,7}, five-of-nine), Bridge B genuine predecessor, Seam Laws 1–6 (STABILIZATION: zone algebra mod 3^j s-independent, s ≥ j) [Lean source, per BRIEF].
- Depth-1000 pins/walls, level-seven 128 classes, element law, GSTShadowExhibited exact set < 8, crown_of_shadow_set [Lean source].
- HFTAIL §4–6 physical chronology + packet law [paper/exact; formalized here as statements 1–7].
- Receipts (exact big-int Python, this session): microgate dichotomy t ≤ 39 all (r,t); packet law 1197/1197 births r ≥ 1 (live-through + death-visibility), row-0 faucet separate; inverse age 366/366; lteCoeff S % 9 = 7 and first-2 rows S+2 / S+1 for S = 1..8; mod-27 kill set {2,5,7,8}.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: the pins are INPUT oracles only; the kill is the all-depth descent induction on the well-founded exponent (m′ = m − r·3^s < m), sampling unboundedly deep. The K_J = 858+Σ3^j family must be rejected by descent_step_transport at computable depth — the calibration test (run J = 7..12) is in WHAT REMAINS; Wolfram receipts say these are quiet only through fixed depth, exactly where the transport must fire.
2. Copied-roof cut from the guard: no cut-from-guard; descent is the genuine ÷4-predecessor on strip quotients (Transplant:72 + BoundaryRigidity:29), boundary forced by s alone; transport is on ORIGINAL words (BAD:62/86 trio).
3. Signed/quotient representatives: the 256/64 trap is excluded structurally — 64's unit 1 fails the head certification, so it is never a genuine child; no signed/centered representative is ever taken; deficits are canonical (0 < δ ≤ 3^a).
4. Bounded lift tables: no lift tables; the transport lemma is all-depths (ledger identity at every K), with the audit window [N−2r, N] a lifetime bound (age < 2r), not a bounded replay.
5. Packet tests ALONE: packet law is only the selector's oracle; the per-exponent exits come from the descent chain (every m ≥ 5 gets a definite verdict) with the preterminal source supplied: the base lemma's pinned CREATE at row S+2/S+1 of a true sheet, transported by the banked no-world-shift trio.
6. Conclusion renamed: hypotheses are banked lemmas + elementary arithmetic (mod-27, lteCoeff induction, periodicity ord(2) mod 3^j = 2·3^(j−1)); noTernaryTwo/EternallyShadowed appear only as targets. HFTAIL (omegaShadowTailF) is never assumed — bypassed: crown ← genealogy_terminal_birth_forcing ← descent_step_transport + pure_scale_sheets_carry_a_two + banked machinery.
7. Dust/no-Cantorian wrappers: none; the landing set is the exact paid classification below 8 plus the base lemma for pure scales ≥ 3^1. R14 §A8 (local/divergence): forcing is global (ledger mass conservation + well-founded descent), not local divergence. R14 §A9: no relaxed residue matching (child certified by Bridge B carry-word); chain runs FORWARD from paid bases, not backward-from-terminal-2; the age oracle is a verifier on live rows, never an enumerator.

## WHAT REMAINS (exact minor calculations + assembly)
1. Prove statements 1–7 (microgate case-splits; the receipts give the full case tables — small).
2. Prove pure_scale_sheets_carry_a_two: three-line induction — 4^(3^(S+1)) = (1+3^(S+1)·L)³ = 1 + 3^(S+2)·L + 3^(2S+3)·L² + 3^(3S+3)·L³ ⇒ lteCoeff(S+1) ≡ lteCoeff S (mod 9) for S ≥ 1, base lteCoeff 1 = 7 (4³ = 64 = 1+9·7); square form for 4^(2·3^S).
3. THE LOAD-BEARING ITEM: descent_step_transport per (s, head-class): run the A-affine child-bank transducer (12-state carry automaton, digit-causal) on each certified class's quiet parent language L(s, class); prove L empty, or emit the parent-side 2 at computable depth. Compression for deep zones = cycle detection on the automaton over the quasi-periodic zone input (Law 6 stabilization; = the third-eye T* finiteness — shared infrastructure, cross-referenced). If any class's L ≠ ∅, enumerate survivors against the depth-1000 pins + element law; a survivor that passes everything kills this route honestly.
4. Calibration receipts: run the transducer on the K_J family (J = 7..12) and on paid pairs (m = 4 → candidate child 64: confirm non-certification).
5. Assembly: induction on m via m ↦ m − r·3^s (well-founded), cases (i)/(ii)/(iii); wire crown_of_shadow_set; axiom-audit the final chain ([propext, Classical.choice, Quot.sound], no sorry).

VERDICT (in-file, one line): CONDITIONALLY KILLING — the whole war reduces to one banked-machinery
transport lemma (descent_step_transport, per-class finite transducer check) + the new receipt-verified
base lemma (pure-scale sheets carry a pinned 2 at row S+2/S+1) + assembly.
