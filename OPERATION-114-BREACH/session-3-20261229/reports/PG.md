# PG — Division G (cardinal worlds and Navigation): the Navigation recurrence law, its Past transport, the mirror return, two cuts

Seat PG, wave 13, Operation 114, session 3. Repository mathematics only (ErdosTernary2.lean, S1NavigationParadox,
S2MirrorLaw, PBDivisionBTransformationLaw). Lean 4.33.0-rc2.

Deliverables (clone, `OPERATION-114-BREACH/session-3-20261229/gst-new/`):
- `PGDivisionGNavigationLaw.lean` — 28 theorems, complete proofs, no sorry / admit / axiom / native_decide / set_option,
  `#print axioms` on every theorem.
- `PROBESPG.lean` — signatures of every ingredient used (`#check`) + 13 closed-numeral kernel probes (`decide`).
- Seat directory `operation-114/wave-13/PG/`: `verify.py` (exact integers, `python3 -I verify.py`), `mk_harness.py`,
  `mk_harness.sh`, `HarnessPG.lean` (harness prelude, seat only), `check_statements.py`, logs.

Notation (repository names): `Nav(s,b) := gstNavigationConstant s b = 4^(3^s·b) / 3^(s+1)` (L5102); `c s` (L255, `c 0 = c 1 = 7`
by convention); `Nav(s,1) = c s` for `1 ≤ s` (L5845); `4^(3^s) = 1 + 3^(s+1)·c s` for `1 ≤ s` (L371);
`Past_t(T,K) := gstParadoxPast t T K = 3^(t+1)·(T mod 3^K)`, `Fut_t(T,K) := gstParadoxFuture = 3^(t+1+K)·(T / 3^K)` (L8279, L8276);
`E_t(T,K) := gstInfiniteParadoxEnergy = 1 + Fut + Past = 1 + 3^(t+1)·T` (L6827, L6830); `C_p(R) := gstCarryS R p` (L8991);
`pbRowEvent R p` (PB L41) = the repository event classifier (L8033) on the physical cell of row `p` of `R`;
`GSTOmegaEvent.mirror` (L8066): create ↔ destroy, survive and neither fixed.

## 1. EXACT PROPOSED THEOREMS (all PROVED in Lean; every hypothesis named)

§1 The recurrence (repository names).
- **PG1 `pg_navigation_recurrence_all_cuts`** (no hypothesis): for all `s, m`: `Nav(s, 1 + 3m) = Nav(s,1) + 3·4^(3^s)·Nav(s+1, m)`.
  For `1 ≤ s` this is the monolith's `gst_navigation_constant_b1_recurrence` (L5320) because `Nav(s,1) = c s`; so the brief's
  `Q_s(1+3m) = c_s + 3·4^(3^s)·Q_(s+1)(m)` holds for every cut `s ≥ 1`. At `s = 0` it holds with the unit constant
  `Nav(0,1) = 1` and NOT with `c 0 = 7` (`pg_navigation_unit_zero`, `pg_navigation_decomposition_zero`).
- **PG2 `pg_cut_word_is_navigation_constant`** (`1 ≤ s`): `GSTGraphV2OmegaWaveLaw.omegaCutWord s b = gstNavigationConstant s b`.
  The cut word of the `hTailF` hypothesis (GSTGraphV2OmegaWaveLaw.lean L138, used at L17097) is the Navigation constant.
  Consequences: `omegaCutWord s 1 = c s` (`pg_cut_word_unit`), `omegaCutWord s (1+3m) = c s + 3·4^(3^s)·omegaCutWord (s+1) m`
  (`pg_cut_word_recurrence`) — the recurrence in cut-word form.

§2 The Paradox Past of the lifted state through the Past at the next level (recurrence × S1 L43). Cuts `s < s+k`, `1 ≤ k`.
- **PG3 `pg_past_transport_multiplicative`** (`1 ≤ s`, `1 ≤ k`, `k ≤ K`):
  `1 + Past_s(Nav(s, 1 + 3^k·m), K) = 4^(3^s)·(1 + Past_(s+k)(Nav(s+k, m), K-k)) mod 3^(s+1+K)`.
- **PG4 `pg_past_transport_two_cuts`** (same hypotheses):
  `Past_s(Nav(s, 1 + 3^k·m), K) = (Past_s(c s, K) + 4^(3^s)·Past_(s+k)(Nav(s+k, m), K-k)) mod 3^(s+1+K)`.
- **PG5 `pg_past_transport`** (`1 ≤ s`, `1 ≤ K`) — the one-step form of the brief:
  `Past_s(Nav(s, 1 + 3m), K) = (Past_s(c s, K) + 4^(3^s)·Past_(s+1)(Nav(s+1, m), K-1)) mod 3^(s+1+K)`.
- **PG6 `pg_energy_transport`** (`1 ≤ s`; exact, no modulus, any depths `K, K'`):
  `E_s(Nav(s, 1 + 3^k·m), K) = 4^(3^s)·E_(s+k)(Nav(s+k, m), K')`.
- **PG7 `pg_future_plus_past_transport`** (`1 ≤ s`): `Fut_s(lifted, K) + Past_s(lifted, K) = 4^(3^s)·(Fut_(s+k)(x, K') + Past_(s+k)(x, K')) + 3^(s+1)·c s`
  with `x = Nav(s+k, m)`.

§3 The mirror returns an original event (S2 × PB). `Active` (L8072) = create ∨ destroy ∨ survive. `C := C_(s+k+1)(4^(3^s·a))`.
- **PG8 `pg_mirror_twice`**: `(e.mirror).mirror = e` (L8078, restated). **PG9 `pg_mirror_exchange_via_s2`** (`w.parentDigit < 3`,
  event `w = create`): `event(pbMirrorCell w) = destroy` (S2 L101 read on PB's signed mirror, PB L116).
- **PG10 `pg_signed_mirror_return_iff`** (`w.parentDigit < 3`): `event(pbMirrorCell (pbMirrorCell w)) = event w`, and
  `event(pbMirrorCell w) = destroy ↔ event w = create`, `= create ↔ = destroy`, `= survive ↔ = survive`, `= neither ↔ = neither`.
- **PG11 `pg_lifted_event_is_mirror_image_create`** (`t < 3`, base world `t` CREATE at the cut row `s+k+1`):
  `event(world (t + C) mod 3) = (event(world t)).mirror`. **PG11' `_destroy`**: for a DESTROY base world,
  `event(world (t + 3 - C mod 3) mod 3) = (event(world t)).mirror`.
  **PG11'' `_survive`**: for a SURVIVE base world `(t + C) mod 3 = t` (the lift is the base) and the event is mirror-fixed.
  Here `world t' := 4^(3^s·(a + 3^k·t'))`.
- **PG12 `pg_mirror_returns_original_event`** (`t < 3`, base event Active): `∃ t' < 3`, `event(world t') = (event(world t)).mirror`
  and `(event(world t')).mirror = event(world t)` — mirroring twice returns the original event.
- **PG13 `pg_rotation_exchange_iff`** (no hypothesis): the signed world `pbRotate s a k t` (PB L464) has the DESTROY event iff the
  physical cut-row event is CREATE, CREATE iff DESTROY, survive iff survive, neither iff neither, and
  `event(pbMirrorCell (pbRotate s a k t)) = pbRowEvent(world t, s+k+1)` (PB L517).

§4 Two independently chosen cuts `s < s' = s + k`.
- **PG14 `pg_past_mul3`** (`1 ≤ s`, `1 ≤ K`): `Past_s(Nav(s, 3m), K) = Past_(s+1)(Nav(s+1, m), K-1)` (mul3 law L5815).
- **PG15 `pg_two_cut_compatibility`** (`1 ≤ s`, `2 ≤ K`): for `M`, the one-step chart at `(s, s+1)` applied to the origin
  `1 + 3·(3M)` and the direct chart at `(s, s+2)` applied to the origin `1 + 3^2·M` give the SAME value
  `(Past_s(c s, K) + 4^(3^s)·Past_(s+2)(Nav(s+2, M), K-2)) mod 3^(s+1+K)`; and `1 + 3·(3M) = 1 + 3^2·M`.
- **PG16 `pg_two_cuts_simultaneous`** (`1 ≤ s`, `1 ≤ k`, `k ≤ K`), modulus `3^(s+1+K)`:
  (ii) `4^(3^s·(1+3^k·m)) ≡ 4^(3^s)·4^(3^(s+k)·m)`; (i) `4^(3^s·((1+3^k·m) mod 3^K)) ≡ 1 + Past_s(lifted, K)` (S1 at cut `s`);
  (iii) `4^(3^(s+k)·(m mod 3^(K-k))) ≡ 1 + Past_(s+k)(Nav(s+k,m), K-k)` (S1 at cut `s+k`, same modulus);
  (iv) compatibility `(i) = 4^(3^s)·(iii)`.

## 2. NEW CONSTRUCTION OR OPERATION

No new definition. New compositions: (a) the lift `m ↦ 1 + 3^k·m` read simultaneously at cut `s` (depth `K`) and at cut `s+k`
(depth `K-k`): the Past transports PG3–PG7 and the compatibility PG15/PG16; (b) the "mirror-image world" of PB's odometer orbit:
the one-trit lift of a base world whose event is the cardinal mirror of the base event (PG11–PG12), and the two-directional
exchange laws PG10/PG13 (S2 states one direction; the converse is the return law); (c) the identification of the cut word of the
`hTailF` hypothesis with the Navigation constant (PG2), which puts the recurrence in the language of the hypothesis.

## 3. FULL DERIVATION / PROOF (sketch; every step is a Lean theorem above)

- PG1 (`s ≥ 1`): L5320 + L5845. (`s = 0`): `4^(1+3m) = 4·4^(3m) = 4·(1 + 9·Nav(1,m))` (L5220 at cut 1) `= 1 + 3·(1 + 12·Nav(1,m))`,
  and `Nav(0,1) = 4/3 = 1`; `(1 + 3·Y)/3 = Y` in `Nat`.
- PG3: S1 at both cuts gives `1 + Past_s = 4^(3^s·((1+3^k·m) mod 3^K))`, `1 + Past_(s+k) = 4^(3^(s+k)·(m mod 3^(K-k)))` with the same modulus
  `3^(s+k+1+(K-k)) = 3^(s+1+K)`. The lifted prefix is `(1 + 3^k·m) mod 3^K = 1 + 3^k·(m mod 3^(K-k))` (`pg_lifted_residue`; needs `k ≥ 1`),
  and `3^s·(1 + 3^k·r) = 3^s + 3^(s+k)·r`, so `4^(3^s·(…)) ≡ 4^(3^s)·4^(3^(s+k)·r)`.
- PG4: the general recurrence L5378 `Nav(s,1+3^k·m) = c s + 3^k·4^(3^s)·x`; `Past_s = 3^(s+1)·((c s + B·x) mod 3^K)` with `B = 3^k·4^(3^s)`.
  Distribute the residue (`pg_past_add_aux`), replace `x mod 3^K` by `x mod 3^(K-k)` plus a multiple of `3^(K-k)` (`pg_absorb_lift`),
  which becomes a multiple of the Past modulus `3^(s+1)·3^K` and vanishes (`Nat.add_mul_mod_self_left`); what remains is
  `Past_s(c s, K) + 4^(3^s)·3^(s+k+1)·(x mod 3^(K-k)) = Past_s(c s, K) + 4^(3^s)·Past_(s+k)(x, K-k)`.
- PG6: `E_s = 1 + 3^(s+1)·Nav(s, 1+3^k·m) = 1 + 3^(s+1)·c s + 3^(s+k+1)·4^(3^s)·x = 4^(3^s)·(1 + 3^(s+k+1)·x) = 4^(3^s)·E_(s+k)` (L371).
  PG7 follows from PG6 and the energy split L8282. PG5 is PG4 at `k = 1`.
- PG9/PG10/PG11/PG12/PG13: `event(pbMirrorCell w) = (event w).mirror` (PB L116); the mirror is involutive (L8078); the physical
  mirror-image worlds are PB L427 (CREATE → DESTROY under `t ↦ (t + C) mod 3`) and PB L443 (DESTROY → CREATE under
  `t ↦ (t + 3 - C mod 3) mod 3`); SURVIVE forces `C mod 3 = 0` (PB L350), so the lift is the identity trit.
- PG14: `Nav(s,3m) = 3·Nav(s+1,m)` (L5815) and `(3x) mod (3·3^(K-1)) = 3·(x mod 3^(K-1))` (`Nat.mul_mod_mul_left`).
  PG15: PG5 at `m = 3M`, then PG14; equals PG4 at `k = 2`. PG16: `Nat.pow_add` + PG3.

## 4. MACHINE VERIFICATION

- Lean (core 4.33.0-rc2, no Mathlib in this sandbox): `mk_harness.sh` builds `HarnessPG.lean` = verbatim copies of 20 definitions
  + 29 ingredient statements as `axiom` stand-ins extracted PROGRAMMATICALLY from the real sources (`mk_harness.py`;
  `check_statements.py`: bad 0 — every stand-in and every definition copy is a whitespace-normalized verbatim copy of the
  repository text; the single non-verbatim item is `omegaCutWord`, a Mathlib `Finset` definition, kept as an opaque constant that the
  deliverable never unfolds). The harness copies of the two deliverables differ from the deliverables ONLY in the import block
  (checked by `diff`). Result: `PGDivisionGNavigationLaw.lean` 0 errors, 28 `#print axioms`, 0 `sorryAx`; `PROBESPG.lean` 0 errors,
  13 probes "does not depend on any axioms" (harness). Axiom dependencies in the harness: `propext`, `Quot.sound` and the stand-ins
  only (law_axioms.out). The real build (Mathlib) is for the compile lane; every ingredient signature was copied from the real file.
- Exact integers (`verify.py`, `python3 -I verify.py`, output `verify.out`): 17 024 cases, 0 failures.
  recurrence at all cuts `s = 0..7`, `m = 0..40` (328); general recurrence `s = 1..5`, `k = 1..4`, `m = 0..20` (420);
  multiplicative transport `s = 0..5, K = 1..6, m = 0..25` (936); additive transport `s = 1..5` (780); energy transport (2080);
  two-cut transports additive/multiplicative `s = 1..4, k = 1..4, K = k..k+4, m = 0..15` (1280 + 1280); mul3 Past shift and
  compatibility (520 + 624); Future+Past transport (1404); simultaneous congruence (ii)(i)(iii)(iv) (768 each); cut word =
  Navigation constant `a = 0..4`, `core = 0..20` (105), `lteCoeff a = c a` for `a ≥ 1`; mirror: `s = 1..5, k = 0..4, a = 0..20, t = 0..2`
  → 210 CREATE, 210 DESTROY, 315 SURVIVE base events: 735/735 mirror-image lifts realized and 735/735 returns; 420/420 double lifts
  return the original world; 210 cases confirm that the WRONG lift (by `3 - C` instead of `C`) does not mirror a CREATE event.

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN CLAIMS (each one changed a statement)

1. `(1 + B·m) mod (B·A) = 1 + B·(m mod A)` is FALSE for `B = 1` (`B = 1, A = 2, m = 1`: `3 mod 2 = 1 ≠ 2`). So the depth shift
   `K ↦ K-k` needs `k ≥ 1`: PG3/PG4/PG16 carry `1 ≤ k` (there is no `k = 0` two-cut statement).
2. The recurrence does NOT hold at `s = 0` with the repository's `c 0`: `Nav(0,1+3m) = 1 + 12·Nav(1,m)` while `c 0 = 7`
   (`Nav(0,1) = 1`). Hence the monolith's `1 ≤ s` is forced on the `c s` form; PG1 uses `Nav(s,1)`.
3. A DESTROY base event is mirrored by the lift `t ↦ (t + 3 - C mod 3) mod 3`, not by `t ↦ (t + C) mod 3` (my first script had
   210 failures with the wrong lift; verified 210 cases where the wrong lift fails).
4. The mirror image of a NEITHER event is NOT realized by a one-trit lift in general: in the search range 210 of 840 NEITHER
   worlds have CREATE/DESTROY at the "mirror lift" world. PG12 is therefore stated for ACTIVE events only.
5. The block does not transport the Future alone: `Fut_s(lifted, K) = 4^(3^s)·Fut_(s+1)(x, K-1) + 3^(s+1+K)·(c s / 3^K) + ε·3^(s+1+K)`
   with a carry bit `ε ∈ {0,1}` (first draft dropped `ε`; no Lean statement). Only the sum `Fut + Past` (PG7) and the energy (PG6) are clean.

## 6. WEAKEST REMAINING ASSUMPTION / PRECISE OBSTRUCTION

No unproved assumption in PG1–PG16. Obstruction towards the target: every law here is a RESTATEMENT/composition of repository
identities (`4^(a+b) = 4^a·4^b`, the LTE decomposition, the exponent-trit odometer, the mirror definition); none constrains a ternary
digit of `4^K` beyond what S1/S4/PB already give. The mirror return PG12 is an exact chart of one row, not a gate: the set of
exponents whose cut-row event is active is not controlled, and the NEITHER class (the "quiet" rows) is exactly the class the mirror
does not transport (item 4 of §5).

## 7. VERDICT: PARTIAL — three exact laws (Past/energy transport at two independent cuts; mirror return with the lifted
mirror-image world; cut word = Navigation constant) fully proved and kernel-checked in the harness; no progress on the target.

## REPAIR (seat RG, 2026-12-30) — kernel-lane failures at L87 and L125
- **Failures (GitHub kernel lane log `PGDivisionGNavigationLaw.lean.log`, run 52727697654, the last completed run).**
  L87:67 `pg_navigation_unit_zero`: `rw [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one]` left `4 / 3 ^ 1 = 1`
  (`Nat.pow_one` only rewrites the first instantiation `4 ^ 1`; `3 ^ 1` is not identified with the numeral `3`).
  L125:15, inside `pg_navigation_recurrence_all_cuts`: `rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3)]` looked for the
  pattern `(?a + 3 * ?b) / 3` in the target `(1 + 3 * ...) / 3 ^ 1`.  Both theorems carried `sorryAx` on the lane; every other
  theorem of the file passed there (28 axiom prints in the lane log, exactly 2 errors).
- **Cause (same pattern as seats RC/PD; VERIFIED from the three lane logs, the lane itself is not reproducible here).**
  The lane compiles with Mathlib imported.  Mathlib (rev 51e6992, `Mathlib/Algebra/Group/Defs.lean` L654-656) supplies
  `Pow M ℕ` through `@[default_instance high] instance NPow.toPow`, so `3 ^ 1 : ℕ` there is not the core term
  `Nat.pow 3 1`; `rw` matches at reducible transparency, where the numeral-power is not reduced to the numeral.  In core
  Lean alone (the harness) `Nat.pow 3 1` is reduced by the numeral oracle, which is why the harness passed and the lane failed.
  A core simulation of a competing default `Pow Nat Nat` instance reproduces both failures (`rw [Nat.pow_zero]` pattern not
  found; `(?a + 3 * ?b) / 3` not found in `(1 + 3 * x) / 3 ^ 1`).
- **Repair (file edited in place; no statement changed, nothing deleted, no sorry/admit/axiom/native_decide/set_option).**
  L87-93: the two closed powers are evaluated by the kernel, `have h1 : 4^(3^0 * 1) = 4 := by decide`,
  `have h2 : 3^(0+1) = 3 := by decide`, then `rw [h1, h2] <;> omega` (purely syntactic rewrites; no power is left to `rw`).
  L128-130: `rw [show 3^1 = 3 from by decide, hcomb, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]` — the divisor `3 ^ 1`
  becomes the numeral `3` by a kernel-evaluated equality BEFORE the division lemma is applied, so its pattern matches
  syntactically; the final `omega` needs no power value (the remaining `4 ^ 3 ^ 0` occurs identically on both sides).
  The header comment (tactics list) was updated to record the rule; the 28 `#print axioms` lines are untouched.
- **Harness (regenerated in operation-114/wave-14/RG; VERIFIED).**  `mk_harness.py`/`mk_harness.sh` rebuild `HarnessPG.lean`
  (51 blocks: 20 verbatim definition copies + 29 stand-ins + Mathlib's `Function.Involutive`) from the real sources
  (`git show HEAD:` for the root files, working tree for the gst-new modules); the harness copy of the deliverable differs
  from the deliverable only in its import block.  `check_statements.py`: 29 axioms + 20 copies whitespace-normalized verbatim,
  bad 0.  New `check_byte_exact.py`: every stand-in (read back as `theorem`) and every copy is a byte-for-byte contiguous
  substring of its source, and 46 of the 47 recorded line numbers point at that very line (the 47th, `omega_cut_factor`,
  carries no line number); bad 0.  Core Lean 4.33.0-rc2: `PGDivisionGNavigationLaw.harness.lean` **0 errors**, 28 axiom
  prints, 0 `sorryAx`; `pg_navigation_unit_zero` depends on no axiom, `pg_navigation_recurrence_all_cuts` only on stand-ins.
  `PROBESPG.harness.lean` (unchanged probes file): 0 errors.
  Stress test (core, with a simulated competing default `Pow Nat Nat` instance under which the ORIGINAL two proofs fail):
  both repaired proofs compile.
- **Verdict: REPAIRED (harness 0 errors); ready for recompilation on the kernel lane.**
