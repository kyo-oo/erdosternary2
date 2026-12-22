# V02-T5-REPAIR.md — Operation 128, Wave V (THE SEAM REPAIR SEAT): the I29-T5 anchor seam repair

**Target file:** `swarm/forge/GSTUSTARSpine.lean` — exact replacement statements (**the
diff only**, not the whole file), §2 below.
**Verification engine (this seat):** `swarm/forge/v02_t5_repair_verify.py` (pure big-int;
`ustar_mod`/`exp3` copied verbatim from F16's `f16_final_walk.py`; full log:
`swarm/forge/v02-t5-repair-receipt.txt`).
**Result:** F16's finding **reproduced in full** (21,398 counterexamples, first m = 13);
the covered-representation fallback **verified exhaustively** on m ∈ [5, 2·10⁵);
the corrected uniqueness law **verified** (0 exceptions in 199,995 m); T8/transport
re-verified on the fallback strata **18/18 + 640/640 + 1332/1332 + 13/13 (N = 60)**.

---

## §0 THE BUG (F16 FINAL-VERDICT.md §2/Gate 1, re-verified here)

`anchor_decomposition_unique` (GSTUSTARSpine.lean:166–169 = I29 T5 `anchor_exists_unique`,
I29-tstar-reduction.md:67) claims, for every m ≥ 5:

```
∃! c ∈ {0,1,4},  deg c ≤ v₃(m−c)   ∧   ∀ c' ∈ {0,1,4}, v₃(m−c') ≤ v₃(m−c)
                   (COVERED)               (RAW-MAXIMAL over ALL anchors)
```

**FALSE on the seam `m ≡ 4 (mod 9)` with `v₃(m−4) < 5`.**  Under `m ≡ 4 (mod 9)`,
`v₃(m−4) ≥ 2` always, so the announced zone "v₃(m−4) ∈ {1..4}" is **exactly**
`v₃(m−4) ∈ {2,3,4}` — the {1} arm is vacuous (`v₃(m−4) = 1` occurs at `m ≡ 7 (mod 9)`,
where the raw tie `{1,4}` at v₃ = 1 resolves to the covered `c = 1` and the old
statement **holds**).  On the seam (receipts [A1–A3, B3]):

* the **raw argmax is `c = 4`** (`v₃(m−4) ≥ 2 > v₃(m−1) = 1 > v₃(m) = 0`), but
  `c = 4` is **UNPAID**: `v₃(m−4) < deg 4 = 5` — the `c = 4` write is dead for the
  spine window (paid head `4^c < 3^(k+1)` fails) and cannot be the witness;
* the covered rivals `c = 1` (`k = v₃(m−1) = 1 = deg 1` **exactly**) and `c = 0`
  (`k = v₃(m) = 0 = deg 0`, `3 ∤ m` since `m ≡ 1 (mod 3)`) are **NOT raw-maximal** —
  so the conjunction **covered ∧ raw-maximal is EMPTY**: no witness, ∃! FALSE.

Census: **21,398 counterexamples in [5, 2·10⁵)** (10,699 ≤ 10⁵), first `m = 13`
(13, 22, 31, 40, 49, 58, 67, 76, 85, 94, 103, 112, …); seam v₃-histogram
`{2: 14,814, 3: 4,938, 4: 1,646}`; failure set == seam set **biconditionally** (the
old ∃! holds at EVERY m off the seam — ties elsewhere are `m ≡ 2 (mod 3)`, all at
v₃ = 0, where only `c = 0` is covered and dominates, and the `m ≡ 7 (mod 9)` raw tie
at v₃ = 1 resolves to the covered `c = 1`).  F16's `seam_pred` cross-check re-confirmed.

## §1 THE REPAIR — the correct decomposition law (verified exhaustively, [5, 2·10⁵))

**Every m ≥ 5 has a unique deepest COVERED anchor**: the maximum of `v₃(m−c)` over the
covered anchors `{c ∈ {0,1,4} : deg c ≤ v₃(m−c)}` is attained **exactly once**, and it is
the three-way covered priority

```
anchorOf m = 4   if v₃(m−4) ≥ deg 4 = 5,
           = 1   if v₃(m−4) < 5 ∧ v₃(m−1) ≥ deg 1 = 1    (the covered FALLBACK),
           = 0   otherwise                                (universal: deg 0 = 0),
```

with `k = v₃(m−c) ≥ deg c`, `j = (m−c)/3^k`, `3 ∤ j`, `m = c + 3^k·j`.  Every seam m
lands on the fallback `c = 1` with `k = v₃(m−1) = 1 = deg 1` **identically** and
`j = (m−1)/3` 3-free; `c = 0` is the universal backup (`k = v₃(m) = 0`, `j = m`).
Uniqueness mechanism (ties among covered anchors are impossible): a tie at `t` forces
`3^t ∣ c − c'` with `t ≤ v₃(c−c') ≤ 1` (`|c − c'| ≤ 4`); both covered at `t = 1`
needs `{c,c'} = {1,4}`, i.e. `5 ≤ v₃(m−4) > 1 = v₃(m−1)` — not a tie; at `t = 0`
(`m ≡ 2 (mod 3)`) only `c = 0` clears its `deg`.

Receipts [B1–B4]: **199,995/199,995** m covered; the priority pick is covered with a
3-free `j` everywhere (**anchorOf_spec: 0 failures**); deepest covered anchor attained
exactly once and `== anchorOf m` (**0 failures**); original ∃! failure set == seam set.

**Fallback rate (on [5, 2·10⁵), 199,995 m):** the covered fallback is invoked on
**21,398 m = 10.6993% ≈ 10.70%** of all m (raw anchor 4 dead → routed to `c = 1`);
fallback success **21,398/21,398 = 100%**.  `anchorOf` distribution: `c = 4` on 823
(⟺ `m ≡ 4 (mod 243)`, v₃(m−4) ≥ 5), `c = 1` on 65,842, `c = 0` on 133,330.

## §2 THE DIFF — exact replacements for `swarm/forge/GSTUSTARSpine.lean`

Six edits; everything else in the file is untouched.  No proof bodies change shape
(statements-only contract): each `sorry` keeps a TODO receipt note.

### REPLACE 1 — module docstring, Section 3 bullet (lines 26–28)

```lean
-- OLD
* **THE ANCHOR DECOMPOSITION** (Section 3): every `m ≥ 5` writes
  `m = c + 3^k * j` with the anchor `c ∈ {0, 1, 4}` the deepest paid
  point, `k = v₃ (m − c) ≥ deg c`, `3 ∤ j` — unique (I29 T5).
-- NEW
* **THE ANCHOR DECOMPOSITION** (Section 3): every `m ≥ 5` writes
  `m = c + 3^k * j` with the anchor `c ∈ {0, 1, 4}` the deepest
  COVERED paid point — `c = 4` when `v₃ (m − 4) ≥ deg 4 = 5`, else
  `c = 1` when `v₃ (m − 1) ≥ deg 1 = 1` (the covered fallback), else
  `c = 0` — with `k = v₃ (m − c) ≥ deg c`, `3 ∤ j`, unique among
  covered anchors (I29 T5, repaired V02: the raw maximizer is UNPAID
  on the seam `m ≡ 4 [MOD 9]`, `v₃ (m − 4) < 5` — 21,398 m < 2·10⁵,
  first 13; V02-T5-REPAIR.md).
```

### REPLACE 2 — `anchor_decomposition` → `covered_anchor_decomposition` (lines 151–160)

```lean
-- OLD (statement true but under-specified: no canonical arm; see V02)
/-- **THE ANCHOR DECOMPOSITION (I29 T5, existence).**  Every `m ≥ 5`
writes `m = c + 3^k * j` with the anchor `c ∈ {0, 1, 4}` the deepest
paid point, `k = v₃ (m − c) ≥ deg c`, and `3 ∤ j`.  The spine window
of `4^m` then runs on the u*-multiple `j * 4^c * u*` (Section 4). -/
theorem anchor_decomposition (m : Nat) (hm : 5 ≤ m) :
    ∃ c k j : Nat, c ∈ ({0, 1, 4} : Set Nat) ∧ m = c + 3^k * j ∧
      k = v3 (m - c) ∧ deg c ≤ k ∧ j % 3 ≠ 0 := by
  sorry -- TODO(Wave-F): the paid head match of I29 T5: `c = 4` when
        -- `v₃ (m − 4) ≥ 5`, else `c = 1` when `m ≡ 1 [MOD 3]`, else `c = 0`
        -- (with `j := (m − c) / 3^k`, `Nat.div_add_mod`).

-- NEW (existence + the explicit three-way covered priority)
/-- **THE COVERED ANCHOR DECOMPOSITION (I29 T5 existence, V02 repair).**
Every `m ≥ 5` writes `m = c + 3^k * j` with the anchor `c ∈ {0, 1, 4}`
chosen by the three-way COVERED priority — `c = 4` when `v₃ (m − 4) ≥
deg 4 = 5`, else `c = 1` when `v₃ (m − 1) ≥ deg 1 = 1` (the covered
fallback), else `c = 0` (the universal stratum: `deg 0 = 0`) — with
`k = v₃ (m − c) ≥ deg c` and `3 ∤ j`.  The spine window of `4^m` then
runs on the u*-multiple `j * 4^c * u*` (Section 4).  The bare argmax
of `v₃ (m − c)` is NOT the anchor on the seam `m ≡ 4 [MOD 9]` with
`v₃ (m − 4) < 5` (21,398 m < 2·10⁵, first `m = 13`): there it is
`c = 4`, UNPAID, and the fallback `c = 1` applies — `v₃ (m − 1) = 1 =
deg 1` exactly, `j = (m − 1) / 3` 3-free (V02-T5-REPAIR.md). -/
theorem covered_anchor_decomposition (m : Nat) (hm : 5 ≤ m) :
    ∃ c k j : Nat, c ∈ ({0, 1, 4} : Set Nat) ∧ m = c + 3^k * j ∧
      k = v3 (m - c) ∧ deg c ≤ k ∧ j % 3 ≠ 0 ∧
      ((deg 4 ≤ v3 (m - 4) ∧ c = 4) ∨
       (v3 (m - 4) < deg 4 ∧ deg 1 ≤ v3 (m - 1) ∧ c = 1) ∨
       (v3 (m - 4) < deg 4 ∧ v3 (m - 1) < deg 1 ∧ c = 0)) := by
  sorry -- TODO(Wave-F): the three covered arms of the V02 repair:
        -- `c = 4` when `v₃ (m−4) ≥ 5`, else `c = 1` when `m ≡ 1 [MOD 3]`,
        -- else `c = 0`; each arm by `Nat.div_add_mod` with
        -- `j := (m − c) / 3^k`.
```

### REPLACE 3 — `anchor_decomposition_unique` (FALSE as written) → `covered_anchor_unique` (lines 162–169)

```lean
-- OLD — FALSE: on the seam m ≡ 4 [MOD 9], v₃ (m − 4) < 5 the raw argmax
-- c = 4 is unpaid and NO anchor is covered AND raw-maximal (21,398 m < 2·10⁵).
/-- **THE ANCHOR DECOMPOSITION, UNIQUE (I29 T5).**  The deepest paid
point among `{0, 1, 4}` is single.  Ties are impossible — `1 ≡ 4
[MOD 3]`, but a common valuation `k ≥ deg 4 = 5` would force
`3 ≡ 0 [MOD 243]`; and at `k = 0` only `c = 0` clears its `deg`. -/
theorem anchor_decomposition_unique (m : Nat) (hm : 5 ≤ m) :
    ∃! c : Nat, c ∈ ({0, 1, 4} : Set Nat) ∧ deg c ≤ v3 (m - c) ∧
      ∀ c' ∈ ({0, 1, 4} : Set Nat), v3 (m - c') ≤ v3 (m - c) := by
  sorry -- TODO(Wave-F): the two-block case analysis of the doc comment.

-- NEW — TRUE (verified 199,995/199,995): maximality restricted to COVERED anchors
/-- **THE COVERED ANCHOR, UNIQUE (I29 T5, repaired V02).**  The deepest
paid point among `{0, 1, 4}` is single, READ ON THE COVERED STRATA:
the maximum of `v₃ (m − c)` over the covered anchors
`deg c ≤ v₃ (m − c)` is attained exactly once.  Ties among covered
anchors are impossible — a tie `v₃ (m − c) = v₃ (m − c') = t` at
covered `c ≠ c'` forces `3^t ∣ c − c'` with `t ≤ v₃ (c − c') ≤ 1`;
both covered at `t = 1` needs `{c, c'} = {1, 4}`, i.e.
`5 ≤ v₃ (m − 4) > 1 = v₃ (m − 1)` — not a tie; and at `t = 0`
(`m ≡ 2 [MOD 3]`) only `c = 0` clears its `deg`.  The ORIGINAL
statement maximized over ALL anchors — FALSE on the seam
`m ≡ 4 [MOD 9]`, `v₃ (m − 4) < 5`, where the raw argmax `c = 4` is
unpaid and NO anchor is covered AND maximal (21,398 counterexamples
below `2·10^5`, first `m = 13`; V02-T5-REPAIR.md). -/
theorem covered_anchor_unique (m : Nat) (hm : 5 ≤ m) :
    ∃! c : Nat, c ∈ ({0, 1, 4} : Set Nat) ∧ deg c ≤ v3 (m - c) ∧
      ∀ c' ∈ ({0, 1, 4} : Set Nat), deg c' ≤ v3 (m - c') →
        v3 (m - c') ≤ v3 (m - c) := by
  sorry -- TODO(Wave-F): the covered tie analysis of the doc comment;
        -- the witness is `anchorOf m` in all three arms (see
        -- `anchorOf_deepest_covered`): seam arm `m ≡ 4 [MOD 9]`,
        -- `v₃ (m − 4) < 5` — there `v₃ (m − 1) = 1` strictly beats
        -- `v₃ m = 0` and `c = 4` is uncovered; off the seam the
        -- strict-dominance blocks (a covered tie forces `3^t ∣ c − c'`).
```

### REPLACE 4 — `anchorOf` docstring only (lines 171–173; the def at 174–177 stays **byte-identical**)

```lean
-- OLD
/-- **THE COMPUTABLE ANCHOR.**  Longest paid-prefix match on the input
head: `c = 4` when `v₃ (m − 4) ≥ deg 4`, else `c = 1` when
`v₃ (m − 1) ≥ deg 1`, else `c = 0`. -/
-- NEW
/-- **THE COMPUTABLE ANCHOR.**  Longest paid-prefix match on the input
head: `c = 4` when `v₃ (m − 4) ≥ deg 4`, else `c = 1` when
`v₃ (m − 1) ≥ deg 1` — the COVERED FALLBACK of the V02 repair: every
seam `m ≡ 4 [MOD 9]` with `v₃ (m − 4) < 5` lands here
(`v₃ (m − 1) = 1 = deg 1`, `j = (m − 1) / 3` 3-free) — else `c = 0`
(universal).  By `anchorOf_deepest_covered` this is THE deepest
covered anchor. -/
```

### INSERT 5 — new theorem `anchorOf_deepest_covered`, immediately AFTER the `anchorOf` def (after line 177, before `anchorOf_spec`)

```lean
/-- **THE SELECTOR REALIZES THE COVERED UNIQUENESS (V02 repair).**
`anchorOf` — the three-way covered priority — IS the deepest covered
anchor: it lands in the anchor set, clears its `deg`, and dominates
every covered rival.  On the seam `m ≡ 4 [MOD 9]` with `v₃ (m − 4) < 5`
this is the covered FALLBACK: `anchorOf m = 1`, `k = v₃ (m − 1) = 1`,
`j = (m − 1) / 3` 3-free (verified on [5, 2·10⁵): 199,995/199,995,
zero exceptions; V02-T5-REPAIR.md). -/
theorem anchorOf_deepest_covered (m : Nat) (hm : 5 ≤ m) :
    anchorOf m ∈ ({0, 1, 4} : Set Nat) ∧
      deg (anchorOf m) ≤ v3 (m - anchorOf m) ∧
      ∀ c' ∈ ({0, 1, 4} : Set Nat), deg c' ≤ v3 (m - c') →
        v3 (m - c') ≤ v3 (m - anchorOf m) := by
  sorry -- TODO(Wave-F): unfold the if-chain; the three arms of the
        -- covered priority (seam arm: `v₃ (m − 4) < 5` with
        -- `m ≡ 4 [MOD 9]` forces `v₃ (m − 1) = 1` and `v₃ m = 0`).
```

### REPLACE 6 — `anchorOf_spec` TODO comment only (lines 184–185; the STATEMENT at 181–183 is true as written and verified 199,995/199,995 — unchanged)

```lean
-- OLD
  sorry -- TODO(Wave-F): unfold the if-chain; the three blocks of
        -- `anchor_decomposition_unique`.
-- NEW
  sorry -- TODO(Wave-F): unfold the if-chain; the three arms of
        -- `anchorOf_deepest_covered` (V02 repair).
```

### UNCHANGED (verified)

`deg` (139–142), the `anchorOf` def (174–177, byte-identical), the `anchorOf_spec`
statement (181–183 — TRUE as written: the priority pick is always covered with 3-free
`j`; 0 failures on [5, 2·10⁵)), Sections 1, 2, 4, 5 (the spine window, break law, and
reduction statements take `(c, k, j)` as hypotheses and never cite the dead theorem).

## §3 T8 / TRANSPORT ON THE FALLBACK STRATA (18/18-style, extended — receipts [C1–C5])

The all-order identity `4^m = 4^c · exp₃(3^(k+1)·j·u*)` (I29 T8 `power_is_exp_ustar`,
the engine behind Section 5), mod 3^40 unless stated:

* **[C1] F16's exact 18/18 REPRODUCED**: the covered representations of
  {13, 22, 31, 40, 49, 58, 247, 189, 21, 822643·3⁴} — seams 13..58 via `c = 0`/`c = 1`,
  `m = 247` via `c = 4`/`c = 1`/`c = 0`, the deep/`c = 0` cases 189, 21, 822643·3⁴.
* **[C2] every seam m < 3000 (320 m) via BOTH covered fallback anchors** `c = 0` and
  `c = 1`: **640/640**.
* **[C3] every m ∈ [5, 1000] via EVERY covered `c ∈ {0,1,4}`** (1,332 representations):
  **1332/1332**.
* **[C4] deep, N = 60**: first 6 seam m's via `c = 0`/`c = 1` plus `m = 247` via `c = 4`:
  **13/13**.
* **[C5] T8 is REPRESENTATION-FREE**: even the UNPAID `c = 4` writes of seam m's
  (`k = v₃(m−4) ∈ {2,3,4} < deg 4` — routing-dead, paid head dead) satisfy the identity
  (**6/6**).  The bug never touched the transport; it lives entirely in T5's routing
  clause and (through the unpaid head `4^c < 3^(k+1)`) in T7's spine-window hypothesis.

## §4 COLLATERAL (downstream consumers — nothing else moves)

* **GSTUSTARSocket.lean**: carries no T5 statement; T12's `war_of_ustar_lane` quantifies
  over **ALL** valid `(c, k, j)` — the socket's quantifier was always safe (F16 Gate 1);
  coverage was never breached, only the routing skeleton was wrong.
* **GSTUSTARSpine.lean §5 (I29 T9 `shadow_iff_ustar_stream_clean`)** reads `anchorOf m`:
  with the repair the selector spec is banked (`anchorOf_spec` true as written; the
  corrected uniqueness `covered_anchor_unique` / `anchorOf_deepest_covered` now backs it).
* **LANDING-PLAN.md:36** (Tier 2 `GSTShadowSelector` row: "anchorOf + anchor_exists_unique
  (I29 T5)"): must import the REPAIRED names — `covered_anchor_decomposition`,
  `covered_anchor_unique`, `anchorOf_deepest_covered` — not `anchor_exists_unique`.
* **GSTAnchorDescent.lean:98** `anchor_decomposition` (I23 descent form, own namespace):
  TRUE as written (existence + descent disjunct; the `m ≡ 2 [MOD 3]` selector-free case
  is the row-one fire) — no change.
* **I29-tstar-reduction.md:67** (`anchor_exists_unique`, blueprint): superseded by the
  covered form above when next quoted.

## §5 VERDICT

F16's counterexample claim is **correct and fully reproduced**; the covered-representation
fallback is **exhaustively verified** (every seam m has `c = 1` with `k = v₃(m−1) = 1 =
deg 1`, `3 ∤ j`; `c = 0` universal); the corrected law — unique deepest **covered**
anchor = the three-way priority, maximality among covered anchors only — holds with
**zero exceptions** on [5, 2·10⁵); the T8/transport identity holds on all fallback
strata (18/18 + 640/640 + 1332/1332 + 13/13 at N = 60) and is representation-free.
The replacement statements in §2 close the landing-fatal seam.  **REPAIR VERIFIED —
apply the §2 diff, then land Tier 1 → GSTShadowSelector with the repaired names.**
