# ROUNDS-SUMMARY — the selector rounds of Operation 114 on one page

For a reader who opens the repository cold. The Lean sources are in `lean/` (64 modules, Lean 4 core
only, toolchain `leanprover/lean4:v4.33.0-rc2`, compiled by GitHub Actions through `lean/lane_build.py`:
see `lean/README.md`). The modules are indexed in `LANE-INDEX.md`; the mathematics of each round is
recorded in `SELECTOR-ROUNDS.md`. Every statement quoted below is a theorem or a definition of the
lane, in the lane's own words.

## 1. The target

Erdős's ternary-2 problem for the powers of two: every power of two from 2 ^ 9 = 512 on has a
ternary digit 2 (so no power of two is a sum of distinct powers of three). The lane works with powers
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
(section 3), to the further statements of section 5 and to the smallest proved form of section 7.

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
`R9A.equivalent_forms` (lean/r9a_crown.lean) and `R20A.ledger_equivalent_3` (lean/rA20a_crown3.lean,
26 conjuncts) gather them with the further equivalences of section 5.

## 4. What is proved

Counted by `scripts/lane_index.py` over `lean/*.lean` at the lane head of round 20 (362d5ecc):

| | |
|---|---|
| modules | 64 (8 of the earlier campaign, 56 of the selector rounds 1 to 20) |
| theorems (`theorem`) | 3260 |
| definitions (`def`, `abbrev`, `inductive`, `instance`) | 427, of which 154 are named propositions `def … : Prop` |
| lines | 53984 |
| audited declarations (`#print axioms` lines) | 2753 |

Every module compiles in the lane's workflow with only the axiom lines `does not depend on any
axioms`, `[propext]`, `[propext, Quot.sound]` and `[propext, Classical.choice, Quot.sound]`; none
contains `sorry`, `admit`, a new axiom or `native_decide` (the source scan of `lane_build.py` rejects
them). Every module of rounds 4 to 20 has an exact-arithmetic cross-check in `scripts/` (the
`*_check.py` scripts, MATCH / MISMATCH counts); `scripts/run_all_checks.py` runs all 45 scripts
(708 440 839 MATCH, 0 MISMATCH at the third audit); the modules of rounds 1 to 3 were audited in the
session workspace (section Audit of `SELECTOR-ROUNDS.md`).

The unconditional results closest to the gate:

```lean
theorem kernel_base_thirteen : ∀ K : Nat, 5 ≤ K → K < 3 ^ 13 → ∃ p : Nat, d p (4 ^ K) = 2      -- R20A, lean/rA20a_crown3.lean
theorem quiet_below_three_pow_thirteen : ∀ K, K < 3 ^ 13 → (R1D.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4)   -- R18B, lean/rA18b_kernel12.lean
theorem kill_bound5_below_three_pow_thirteen : ∀ K, 5 ≤ K → K < 3 ^ 13 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2   -- R18B
theorem maximiser_thirteen_unique : ∀ K, K < 3 ^ 13 → R4A.killColumn K = some 36 → K = 124984  -- R18B
theorem shadow_ge_three_pow_thirteen (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) : 3 ^ 13 ≤ m    -- R20A
theorem no_adjacent_below_three_pow_thirteen : ∀ K, 1 ≤ K → K < 3 ^ 13 →
    ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1)))                                         -- R18B
theorem tower_half_below_three_pow_twelve : ∀ s u, 1 ≤ s → 3 ^ s * u < 3 ^ 12 → ¬ 3 ∣ u →
    (u % 9 = 4 ∨ u % 9 = 7) → ∃ p, d p (4 ^ (3 ^ s * u)) = 2                               -- R20C, lean/rA20c_towerdata.lean
```

A shadow m ≥ 5 is at least 3 ^ 13 = 1 594 323, lies in the exact row lattice at every level (the hard
family) or in the sheet-one lattice (the multiples of 3), carries a dust certificate, has a loud
square root `2 ^ m`, has no adjacent ones in `4 ^ m` unless `m + 1` is a shadow too, and satisfies the
22 conditions of the portrait `R20A.shadow_portrait_3` (which contains the 9 of
`R14C.shadow_portrait_full`). By exact arithmetic (not Lean) the only exponents below 3 ^ 24 with a
quiet power of four are 0, 1 and 4 (`R15B`), and the kill bound `c (K) ≤ 3 * D (K) + 3` holds for
every K with at most 24 ternary digits.

Universal laws proved without hypothesis in rounds 15 to 20 (selection):

```lean
theorem quiet_square_iff (x : Nat) (hx : quiet x) : quiet (x * x) ↔ (x = 0 ∨ ∃ a, x = 3 ^ a)   -- R19A, lean/rA19a_quietarith.lean
theorem quiet_two_mul (x : Nat) (hx : quiet x) : quiet (2 * x) ↔ x = 0                        -- R19A
theorem dead118 (c : Nat) (h : c % 243 = 118) : d 5 (4 ^ c) = 2                               -- R17B, lean/rA17b_rowlattice.lean
theorem length_rowSurv (n : Nat) (hn : 5 ≤ n) : (rowSurv n).length = 2 ^ (n - 1)              -- R17B
theorem half_census (n : Nat) (hn : 5 ≤ n) :
    ((List.range (3 ^ n)).filter (fun c => decide (3 ∣ c) && quietB (n + 1) c)).length = 2 ^ (n - 1)   -- R20B, lean/rA20b_census.lean
theorem ghost_iff_linear (u : Nat) :
    R16A.GhostRay u ↔ ∀ n : Nat, 3 ≤ n → (2 * (e (n - 1) * u) + 9) % 3 ^ n = (2 * ((e 1 * u) % 9)) % 3 ^ n   -- R18C
theorem ghost_rigid {u v : Nat} (hu : R16A.GhostRay u) (hv : R16A.GhostRay v)
    (h : (e 1 * u) % 9 = (e 1 * v) % 9) : u = v                                              -- R18C, lean/rA18c_ghostray.lean
theorem lock_rigid (u v : Nat) (hu : RelativeLock u) (hv : RelativeLock v)
    (h : worldtraceHead u = worldtraceHead v) : u = v                                        -- R18D, lean/rA18d_mahler.lean
theorem pair_read_fire_general (T u j : Nat) (hj : 4 ≤ j) (hT : 4 ^ T < 3 ^ (j + 2))
    (hkill : 18 ≤ (4 ^ T * u * 16) % 27) : d (j + 4) (4 ^ (T + 3 ^ (j + 1) * u)) = 2         -- R18D
theorem six_exclusion_lane : R6A.SixExclusionLane                                            -- R16A, lean/rA16a_sixexclusions.lean
theorem position_third (k : Nat) (hk : 2 ≤ k) : …      -- R16B.PositionThird k is a theorem      -- R17C, lean/rA17c_audit2.lean
theorem survivor_count (s : Nat) (hs : 1 ≤ s) : …      -- R16B.SurvivorCount s is a theorem      -- R17C
```

## 5. The hypotheses and their relation to the gate

The crowns sort every hypothesis by its relation to the gate: `R14C.ledger_equivalent`,
`ledger_stronger`, `ledger_refuted` (lean/rA14c_crown2.lean), the audits `R12B`
(lean/rA12b_audit.lean), `R17C` (lean/rA17c_audit2.lean) and `R19C` (lean/rA19c_audit3.lean, with the
implication graph `hypothesis_graph` and the fourteen sufficient pairs `sufficient_pairs`), and the
final ledger `R20A.ledger_equivalent_3`, `ledger_stronger_3`, `ledger_refuted_3`,
`ledger_open_consequences_3`, `ledger_audit3` (lean/rA20a_crown3.lean).

**Stronger than the gate** — each implies the gate, no converse is proved, none is proved:

```lean
def KillBound5 : Prop := ∀ K, 5 ≤ K → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2     -- R7C (D K: ternary digit count of K)
theorem gate_of_kill_bound5 (h : KillBound5) : R1D.Gate
def WindowId : Prop := ∀ K, 5 ≤ K → ∃ p, p ≤ K ∧ d p (4 ^ K) = 2                      -- R12B (the weakest sub-linear window)
theorem gate_of_window_id (h : WindowId) : R1D.Gate
def TwoadicRatio : Prop := ∀ x, quiet x → 1 ≤ x → 3 * v2 x ≤ 4 * R4A.D x               -- R8A (v2: the 2-adic valuation)
theorem gate_of_twoadic_ratio (h : TwoadicRatio) : R1D.Gate
def Climb : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))   -- R10A
theorem gate_of_climb (h : Climb) : R1D.Gate
theorem erdos_of_staircase_and_rgc (HS : R16B.StaircaseLaw) (HC : R16A.ResidualGhostCompression) : R1D.ErdosTernary2   -- R17C
theorem gate_of_rgc_and_no_natural_pin (HC : R16A.ResidualGhostCompression) (H : R16B.NoNaturalPin) : R1D.Gate   -- R17C
theorem gate_of_mahler_and_compression (H : MahlerSharp) (HC : ScaledCompression) : R1D.Gate   -- R18D, lean/rA18d_mahler.lean
theorem gate_of_no_natural_ghost (HC : R16A.ResidualGhostCompression)
    (H : ∀ u : Nat, ¬ 3 ∣ u → 5 ≤ u → R16A.GhostRay u → ¬ WindowDodge u) : R1D.Gate        -- R18C, lean/rA18c_ghostray.lean
theorem gate_of_verbatim_and_row (hV : R15A.tailF_tower_primitive) (hRow : R17B.RowExact 5) : R1D.Gate   -- R19B
```

The kernel receipts: `R18B.kill_bound5_below_three_pow_thirteen` (the kill bound for every K below
3 ^ 13); exact arithmetic extends it to every K with at most 24 ternary digits (`R15B`,
`scripts/r15b_check.py`).

**Equivalent to the gate** — the open problem in another vocabulary (`R14C.ledger_equivalent`,
`R20A.ledger_equivalent_3`): the cut selector, the state selector and the general least-counterexample
selector (`R12B.cut_selector_iff_gate`, `R12B.state_selector_iff_gate`, `R12B.selector_iff_gate`); the
two faces `(∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1))) ∧ (∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v)))`
(`R12B.faces_iff_gate`) and the positive face `R19C.PositiveFace` (`R20A.gate_iff_positive_face`); the
two lanes `R6A.ParityStaircaseLane ∧ R6A.UstarLane` (`R16A.gate_iff_stair_ustar`, since
`R6A.SixExclusionLane` is proved); the socket `R6A.ustar_socket` (`R6A.ustar_socket_iff`); the
omega-shadow wave tail `R8C.TailF` (`R8C.tailF_iff_gate`); the clean-word equation
`R9C.gate_iff_clean_word_equation`; the even-exponent statement `R10A.EvenLoud` (`R10A.even_iff_gate`);
the floor identity `R17D.floor_identity : R1D.Gate ↔ ∀ K, 8 ≤ K → noTernaryTwo (4 ^ K) = false`; the
one-lane form `R17D.gate_of_one_lane : R1D.Gate ↔ ¬ ∃ K, 5 ≤ K ∧ DustCertificate K`; the two families
`R20B.gate_two_families`; the statement in quiet numbers `R19A.erdos_iff_not_quiet :
R1D.ErdosTernary2 ↔ ∀ n, 9 ≤ n → ¬ quiet (2 ^ n)`; `R2B.TreeGate`, `R1D.ErdosTernary2` and the
monolith's remaining content `R9A.RemainingContent`.

**Refuted** — false hypotheses whose implication to the gate is vacuous (`R14C.ledger_refuted`,
`R20A.ledger_refuted_3`, 33 negated forms):

```lean
theorem twoadic_law_refuted : ¬ R8A.TwoadicLaw            -- R12B: TwoadicLaw := ∀ x, quiet x → 1 ≤ x → v2 x ≤ R4A.D x + 2
theorem twoadic_counterexample : R8A.quiet 711830699769856 ∧ 1 ≤ 711830699769856 ∧
    R8A.v2 711830699769856 = 35 ∧ R4A.D 711830699769856 = 32
theorem kill_bound_refuted : ¬ R4A.KillBound             -- R7C: KillBound := ∀ K, 1 ≤ K → ∃ p, p ≤ 3 * D K + 3 ∧ d p (4 ^ K) = 2 (K = 1, 4)
theorem climb_from_five_refuted : ¬ (∀ K, 5 ≤ K → ∃ p, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K)))   -- R12B (K = 7)
theorem refuted_cube_law : ¬ (∀ x, R19A.quiet x → (R19A.quiet (x * x * x) ↔ x = 0 ∨ ∃ a, x = 3 ^ a))   -- R19A (x = 10)
theorem refuted_dust_gives_quiet_sheet : …               -- R19B (core 7: dust through level 14, 4 ^ 21 fires at position 4)
theorem refuted_scaled_level : …                        -- R20B (the sheet-one half is not three times the previous level)
```

**Open consequences of the gate** (proved to follow from it, converses open; `R20A.ledger_open_consequences_3`):
`R10A.ClimbOfEven := R10A.EvenLoud → R10A.Climb` (with `R14C.climb_of_even_or_gate :
R10A.ClimbOfEven ∨ R1D.Gate`), `R15D.NoAdjacentShadows`, `R17B.RowExact n`, `R19B.TowerHalf`,
`R16A.ResidualGhostCompression` and `R18D.ScaledCompression` (vacuous under the gate), the row
primitives of `R15A`.

**Hypotheses with no proved relation to the gate in either direction** (`R19C`):
`R16C.UstarIrrational` (implies `R18D.MahlerSharp`, which implies `R12B.NoThinCore`, which implies
`R16B.NoNaturalPin`), `R16C.UstarSocket`, `R16C.ExpWindowLaw`, `R17A.NegativeLaneEmpty`,
`R19B.NoTowerDust`.

## 6. Where to read

* The final crown, `lean/rA20a_crown3.lean` (namespace `R20A`): `ledger_equivalent_3` (26 forms
  equivalent to the gate), `ledger_stronger_3` and `ledger_audit3` (the stronger statements and the
  sufficient pairs), `ledger_refuted_3` (33 negated forms), `ledger_open_consequences_3`,
  `kernel_base_thirteen`, `shadow_portrait_3` (the 22 conditions of a shadow), `the_remaining_proposition`
  and the comment block THE FINAL LEDGER (round 20).
* The earlier crowns, `lean/r9a_crown.lean` (`R9A`) and `lean/rA14c_crown2.lean` (`R14C`), and the
  audits `lean/rA12b_audit.lean` (`R12B`), `lean/rA17c_audit2.lean` (`R17C`),
  `lean/rA19c_audit3.lean` (`R19C`): each header carries the audit table (hypothesis, exact statement,
  class a–e, theorem).
* The statement, `lean/r1d_statement.lean` (`R1D`): `Gate`, `ErdosTernary2`, `erdos_ternary_2_of_gate`;
  the tree form, `lean/r2b_least.lean` (`R2B.TreeGate`) and `lean/quiet_tree.lean`.
* The exact row lattice `lean/rA17b_rowlattice.lean` (`R17B`) and the exact tower half
  `lean/rA19b_towerhalf.lean` (`R19B`): the two halves of the gate.
* The kernel base `lean/rA18b_kernel12.lean` (`R18B`), the survivor census `lean/rA20b_census.lean`
  (`R20B`), the arithmetic of quiet numbers `lean/rA19a_quietarith.lean` (`R19A`).
* The thematic guide to all 64 modules with the entry points of each: `LANE-INDEX.md`.

## 7. The remaining proposition in its smallest proved form

```lean
def RowExact (n : Nat) : Prop :=                       -- R17B, lean/rA17b_rowlattice.lean (rowSurv n: the exact lattice, lean/rA17b_rowlattice.lean)
  ∀ c : Nat, 5 ≤ c → hard c → c % 3 ^ n ∈ rowSurv n → ∃ j, n + 1 ≤ j ∧ d j (4 ^ c) = 2
def TowerHalf : Prop :=                                -- R19B, lean/rA19b_towerhalf.lean
  ∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) →
    ∃ p : Nat, d p (4 ^ (3 ^ s * core)) = 2
theorem the_remaining_proposition : R1D.Gate ↔ R17B.RowExact 5 ∧ R19B.TowerHalf   -- R20A, lean/rA20a_crown3.lean
```

`hard c` is `c % 9 = 1 ∨ c % 9 = 4`; `rowSurv 5` is the list of the sixteen classes below 243 whose
powers are quiet through digit 6 (`R17B.mem_rowSurv`, `R17B.length_rowSurv`). The row half says that
every hard core above the kernel base that survives the first six digits fires later; the tower half
says that every power `4 ^ (3 ^ s * core)` of the tower family fires. Both halves hold for every
exponent below 3 ^ 13 in the kernel (`R18B`, `R20C.tower_half_below_three_pow_twelve`); neither is
proved for all exponents.
