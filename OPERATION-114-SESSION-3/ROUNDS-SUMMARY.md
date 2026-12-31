# ROUNDS-SUMMARY — the selector rounds of Operation 114 on one page

For a reader who opens the repository cold. The Lean sources are in `lean/` (45 modules, Lean 4 core
only, toolchain `leanprover/lean4:v4.33.0-rc2`, compiled by GitHub Actions: see `lean/README.md`).
The modules are indexed in `LANE-INDEX.md`; the mathematics of each round is recorded in
`SELECTOR-ROUNDS.md`. Every statement quoted below is a theorem or a definition of the lane, in the
lane's own words.

## 1. The target

Erdős's ternary-2 problem for the powers of two: every power of two from 2 ^ 9 = 512 on has a
ternary digit 2 (so no power of two is a sum of two powers of three). The lane works with powers
of four and counts ternary digits from the right:

```lean
def d (p x : Nat) : Nat := x / 3 ^ p % 3                  -- lean/spine.lean: the digit of column p
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2              -- no ternary digit 2
def noTernaryTwo (n : Nat) : Bool :=                      -- lean/r1d_statement.lean (R1D)
  if n = 0 then true
  else if n % 3 = 2 then false
  else noTernaryTwo (n / 3)
```

`quiet x ↔ noTernaryTwo x = true` (`R1D.quiet_iff_no_two`). The exponents K with `quiet (4 ^ K)` are
called shadows (`R4D.Shadow m := R4D.quiet (4 ^ m)`); the exponents 0, 1 and 4 are shadows
(`4 ^ 0 = 1`, `4 ^ 1 = 11₃`, `4 ^ 4 = 100111₃`), and no other shadow has been found.

## 2. The single open proposition

```lean
def Gate : Prop := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)          -- R1D.Gate, lean/r1d_statement.lean
```

No theorem of the repository proves or refutes `R1D.Gate`. Everything else on the lane is proved
without unproved hypotheses, and the lane has proved that `Gate` is equivalent to its target
(section 3) and to the further statements listed in section 5.

## 3. The three equivalent forms

```lean
def Gate : Prop := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)                           -- R1D, lean/r1d_statement.lean
def TreeGate : Prop := ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K)                    -- R2B, lean/r2b_least.lean
def ErdosTernary2 : Prop := ∀ n, 9 ≤ n → noTernaryTwo (2 ^ n) = false     -- R1D, lean/r1d_statement.lean

theorem erdos_ternary_2_of_gate (hgate : Gate) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2 ^ n) = false   -- R1D
theorem tree_gate_iff_gate : TreeGate ↔ R1D.Gate                                             -- R2B
theorem erdos_ternary_2_iff_tree_gate : R1D.ErdosTernary2 ↔ TreeGate                         -- R2B
```

`ErdosTernary2` is the target in the monolith's formulation (odd n are loud, `R1D.odd_loud`; even
n ≥ 9 are powers of four, `R1D.two_pow_even`; the exponents below 9 are loud except 0, 2, 8,
`R1D.loud_below_nine`). `TreeGate` is the gate in the quiet tree: `surv (2 * K)` is level `2 * K`
of the tree of residue classes r modulo 3 ^ (2 K − 1) whose power `4 ^ r` has no digit 2 below
column `2 K` (`lean/quiet_tree.lean`), and `quiet (4 ^ K) ↔ K ∈ surv (2 * K)` (`R1C.quiet_iff_surv`).
The three forms are open together; `R9A.equivalent_forms` (lean/r9a_crown.lean) gathers them with
the further equivalences of section 5.

## 4. What is proved

Counted by `scripts/lane_index.py` over `lean/*.lean` at the lane head of round 14:

| | |
|---|---|
| modules | 45 (8 of the earlier campaign, 37 of the selector rounds 1 to 14) |
| theorems (`theorem`) | 1993 |
| definitions (`def`, `abbrev`, `inductive`, `instance`) | 276, of which 84 are named propositions `def … : Prop` |
| lines | 31540 |
| audited declarations (`#print axioms` lines) | 1736 |

Every module compiles in the lane's workflow with only the axiom lines `does not depend on any
axioms`, `[propext]`, `[propext, Quot.sound]` and `[propext, Classical.choice, Quot.sound]`; none
contains `sorry`, `admit`, a new axiom or `native_decide`. Every module of rounds 4 to 14 has an
exact-arithmetic cross-check in `scripts/` (the `*_check.py` scripts, MATCH / MISMATCH counts, and
`scripts/r12b_audit.py` for the audit); the modules of rounds 1 to 3 were audited in the session
workspace (section Audit of `SELECTOR-ROUNDS.md`).

The unconditional results closest to the gate:

```lean
theorem loud_below_2187 : ∀ K, 5 ≤ K → K < 2187 → ¬ R4D.Shadow K                  -- R9A, lean/r9a_crown.lean
theorem shadow_below_three_pow : ∀ m, m < 2187 → (Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4) -- R4D, lean/r4d_element.lean
theorem shadow_ge_2187 (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) : 2187 ≤ m        -- R9A
theorem shadow_survivor_fourteen (m : Nat) (h : R4D.Shadow m) : m % 3 ^ 14 ∈ levelUp 14   -- R11B, lean/rA11b_tables.lean
```

A shadow m ≥ 5 is at least 2187, lies in one of the 16 384 surviving classes modulo 3 ^ 14, and
satisfies every condition of the portrait `R14C.shadow_portrait_full`
(lean/rA14c_crown2.lean): in every survivor level, in the level-8 table, at no dead distance from
another shadow, with `R4A.killColumn m = none`, valuation `R8A.v2 (4 ^ m) = 2 * m`, a clean u*
-stream `R13A.uStarStream m`, a covered core in the socket set of its scale, and the omega tail
`R8C.OmegaTail m`. By exact arithmetic (not Lean) the only exponents below 3 ^ 22 with a quiet
power of four are 0, 1 and 4.

## 5. Sufficient conditions that remain unproved

The final ledger (`R14C.ledger_equivalent`, `R14C.ledger_stronger`, `R14C.ledger_refuted` in
lean/rA14c_crown2.lean) sorts every hypothesis of the lane by its relation to the gate.

**Stronger than the gate** — each implies the gate, no converse is proved, none is proved
(`R14C.ledger_stronger`):

```lean
def KillBound5 : Prop := ∀ K, 5 ≤ K → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2     -- R7C (D K: ternary digit count of K)
theorem gate_of_kill_bound5 (h : KillBound5) : R1D.Gate
def WindowId : Prop := ∀ K, 5 ≤ K → ∃ p, p ≤ K ∧ d p (4 ^ K) = 2                      -- R12B (the weakest sub-linear window)
theorem gate_of_window_id (h : WindowId) : R1D.Gate
theorem gate_of_sublinear_window (f : Nat → Nat) (hf : ∀ K, 5 ≤ K → f K ≤ K)
    (h : ∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2) : R1D.Gate                       -- R4A (some sub-linear window exists ↔ WindowId)
def TwoadicRatio : Prop := ∀ x, quiet x → 1 ≤ x → 3 * v2 x ≤ 4 * R4A.D x               -- R8A (v2: the 2-adic valuation)
theorem gate_of_twoadic_ratio (h : TwoadicRatio) : R1D.Gate
def Climb : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))   -- R10A
theorem gate_of_climb (h : Climb) : R1D.Gate
```

The kernel receipts: `R12B.kill_bound5_consistent` (5 ≤ K < 501), `R12B.climb_consistent`
(8 ≤ K < 200); exact arithmetic extends both to every K < 3 ^ 16 (`scripts/r12b_audit.py`).

**Equivalent to the gate** — the open problem in another vocabulary (`R14C.ledger_equivalent`):
the cut selector, the state selector and the general least-counterexample selector
(`R12B.cut_selector_iff_gate`, `R12B.state_selector_iff_gate`, `R12B.selector_iff_gate`); the two
faces `(∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1))) ∧ (∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v)))`
(`R12B.faces_iff_gate`); the conjunction of the three selector lanes
`R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane` (`R12B.lanes_iff_gate`); the
socket `R6A.ustar_socket` (`R6A.ustar_socket_iff`); the omega-shadow wave tail `R8C.TailF`
(`R8C.tailF_iff_gate`); the clean-word equation `∀ m : Nat, 5 ≤ m → ∃ q, d q (R9A.cleanQuot m) = 2`
(`R9C.gate_iff_clean_word_equation`); the even-exponent statement `R10A.EvenLoud`
(`R10A.even_iff_gate`); `R2B.TreeGate`, `R1D.ErdosTernary2` and the monolith's remaining content
`R9A.RemainingContent`.

**Refuted** — false hypotheses whose implication to the gate is vacuous (`R14C.ledger_refuted`):

```lean
theorem twoadic_law_refuted : ¬ R8A.TwoadicLaw            -- R12B: TwoadicLaw := ∀ x, quiet x → 1 ≤ x → v2 x ≤ R4A.D x + 2
theorem twoadic_counterexample : R8A.quiet 711830699769856 ∧ 1 ≤ 711830699769856 ∧
    R8A.v2 711830699769856 = 35 ∧ R4A.D 711830699769856 = 32
theorem kill_bound_refuted : ¬ R4A.KillBound             -- R7C: KillBound := ∀ K, 1 ≤ K → ∃ p, p ≤ 3 * D K + 3 ∧ d p (4 ^ K) = 2 (K = 1, 4)
theorem climb_from_five_refuted : ¬ (∀ K, 5 ≤ K → ∃ p, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K)))   -- R12B (K = 7)
```

**The open converse** (it does not imply the gate): `R10A.ClimbOfEven := R10A.EvenLoud → R10A.Climb`
is the implication `R1D.Gate → R10A.Climb` (`R14C.climb_of_even_iff_gate_imp_climb`); it holds for
every K < 3 ^ 12 by exact arithmetic and for 8 ≤ K < 200 in the kernel, and
`R14C.climb_of_even_or_gate : R10A.ClimbOfEven ∨ R1D.Gate` is a theorem.

## 6. Where to read

* The crown, `lean/r9a_crown.lean` (namespace `R9A`): `equivalent_forms` (every equivalent form in
  one conjunction), `sufficient_conditions` (the hypotheses displayed as hypotheses), the portrait
  of a shadow `shadow_portrait` and `least_counterexample_portrait`, the loud majority
  `loud_majority`.
* The crown's companion, `lean/rA14c_crown2.lean` (`R14C`): the corrected status of the 2-adic
  laws (`twoadic_status_corrected`), the full portrait `shadow_portrait_full`, the proved ledger
  `ledger_equivalent`, `ledger_stronger`, `ledger_refuted`, and the comment block THE FINAL LEDGER
  with the exact Lean statement of every hypothesis.
* The audit, `lean/rA12b_audit.lean` (`R12B`): the audit table in the header (hypothesis, exact
  statement, tested range, status, relation to the gate) and its theorems: the equivalences of the
  selectors, the faces and the lanes; `gate_of_window_id`; `kill_bound_status`;
  `climb_from_five_refuted`; `twoadic_counterexample`, `twoadic_law_refuted`; the consistency
  receipts `kill_bound5_consistent`, `climb_consistent`. Script: `scripts/r12b_audit.py`.
* The statement, `lean/r1d_statement.lean` (`R1D`): `Gate`, `ErdosTernary2`,
  `erdos_ternary_2_of_gate`; the tree form, `lean/r2b_least.lean` (`R2B.TreeGate`) and
  `lean/quiet_tree.lean`.
* The thematic guide to all 45 modules with the entry points of each: `LANE-INDEX.md`.
