/-
N14WorldtraceLaw.lean — OPERATION 114, seat N14 (wave 20): BOSS'S WORLDTRACE AS THE CLIMB'S ENGINE —
what the worldtrace certifies, what it cannot certify, and the climb's residue-class chart (the residual pinned).

Boss's words. "Worldtrace W_s(u) = 2u(4^{3^s}−1) − (6A(u)−27)·3^s, lock ∀q∃S∀s≥S: 3^{s+q} | W_s(u)"
(OPERATION-114-DIRECTIVE.md L25). "the worldtrace had certified `[8, 1500]`" (GSTClimbTruthValue.lean L39; it is a prose
sentence about a Python simulation, GSTInfiniteFourPowerNavigation.lean L131-134 — no Lean theorem decides that range).
"The climb is the PAIR demand — a digit two whose x4-carry is zero or three" (GSTClimbTruthValue.lean L31-32).
"A Cantorian dust exponent ... lives in one of SIXTY-FOUR surviving residues mod 2187" (GSTWorldtraceArithmetic.lean
L337-338: the dust PINNED; the map doubles 2, 4, 8, 16, 32, 64, 128).

STATUS, STATED PLAINLY. Nothing in this file proves the target (every `4^K`, `K ≥ 5`, has a ternary digit two), the
climb (`four_power_happy_climb`), or residual termination. What is proved:
  §1 THE WORLDTRACE IDENTITY AND ITS LOCK in Boss's exact form: `W_s(u) = 2u(4^(3^s) − 1) − (6A(u) − 27)·3^s` with
      `A(u) = (c 1 * u) % 9 = 7u mod 9`; the lock `∀q ∃S ∀s ≥ S: 3^(s+q) ∣ W_s(u)` IS the repository's `RelativeLock`
      (GSTWorldtraceMahlerRelativePrecision.lean L42); the automatic factor `3^(s+1)`; the GhostRay pays the lock; the
      Mahler input forbids it (all RESTATEMENTs of the root file).
  §2 THE LOCK IS A QUIET-RUN STATEMENT, NOT A GATE STATEMENT: through the lane's witness law (PE
      `op114_pe_worldtrace_witness_law`) a locked trunk-branch core makes the rows `s+3, …, s+2+n` of
      `4^(T + 3^s·u)` read digit ONE on every large sheet; a Happy Gate at the witness row `s+3` breaks the lock; the
      lock forbids a gate at every witness row. The lock and the climb's pair demand are opposite demands on the same
      rows: no lock certifies the climb. (PE's counterexample `K = 63` restated: quietness alone does not force the
      lock.)
  §2b THE PAIR READ AT THE WITNESS ROW — the worldtrace reads the carry too: Boss's binomial ladder at the witness
      precision gives `4^(T + 3^s·u) ≡ 4^T + 3^(s+1)·((4^T·u·c_s) mod 9) (mod 3^(s+3))`, so the carry into row
      `s+3` is `4·(4^T + 3^(s+1)·((4^T·u·c_s) mod 9))/3^(s+3)`: a read of the two low trits of the worldtrace
      product and of the trunk. A Happy Gate at the witness row is therefore a read of rows 0, 1, 2 of the product
      (Boss's `pair_read_formula` reads row 2 only); for `s ≥ 3` it is decided by the trunk-branch residue
      `(4^T·u·16) mod 27` and the trunk — the trunk-uniform fire in pair-demand form.
  §3 THE CLASS LAW OF A HAPPY GATE: a gate of `4^K` at row `p` is a fact about `K mod 3^p` (rows of a power have exponent
      period `3^p`, GSTFourPowerDirectResidue; the carry into row `p` reads `4^K mod 3^p`). So one kernel-decided class
      representative certifies INFINITELY many exponents at once.
  §4 THE CHARTS, kernel-decided on class representatives `4^r` (every exponent the kernel sees is ≤ 242):
      mod 9:  row 2 is a gate for r ∈ {5, 6} (N7's law, restated);
      mod 27: row 3 is a gate for r ∈ {14, 18, 19, 25}; the other 23 classes are climb-quiet through row 3;
      mod 81: row 4 is a gate for 14 classes (12 new); 57 classes climb-quiet through row 4;
      mod 243: row 5 is a gate for 40 classes (29 new); 142 classes climb-quiet through row 5.
      Each list is EXACT (an iff decided by the kernel, in chunks that respect the default recursion depth).
  §5 THE CLIMB ON THE COVERED CLASSES AND ITS RESIDUAL: every `K ≥ 8` with `K mod 27` in {14, 18, 19, 25} (resp.
      `K mod 81` outside the 57, `K mod 243` outside the 142) owns a Happy Gate at row 3 (resp. 4, 5): the certified
      range is no longer the interval [8, 30] of N7 but 101 of the 243 residue classes, for ALL exponents. The residual
      is pinned: a power without a gate at rows 3..5 lies in one of the 142 classes mod 243, each above an uncovered
      class mod 81, each above an uncovered class mod 27; the climb is EQUIVALENT to "every K ≥ 8 in those classes owns a
      gate at a row ≥ 6". The residual does not double like the dust (2, 4, 8, 16, 32, 64, 128): it thins 23 → 57 → 142
      per level (×2.5, ×2.5), i.e. 142 classes against the dust's 16 at mod 243.

Repository mathematics only: GSTWorldtraceMahlerRelativePrecision.lean (worldtraceHead L31, worldtraceWitness L35,
RelativeLock L42, MahlerSharp L48, worldtraceWitness_factor L75, worldtraceWitness_baseline L89,
ghost_implies_relative_lock L98, mahler_excludes_relative_lock L124, worldtrace_mahler_fracture L134,
worldtrace_mahler_fracture_ge_two L145), GSTGhostRayExclusion.lean (GhostRay L46), GSTTowerFire.lean (c L50,
four_pow_three_pow_eq L55), GSTWorldtraceArithmetic.lean (one_add_pow_three_term L88),
GSTCanonicalSevenAxisBridge.lean (digit3 L22, carry4 L25), GSTU2DEventTransport.lean (HappyCell L11),
GSTInfiniteFourPowerNavigation.lean (four_power_happy_climb L141), GSTFourPowerDirectResidue.lean (digit3 L9,
pow4_scaled_mod_next L64, pow4_digit_period L106), ErdosTernary2.lean (gstCarry L4766, gstDigit L4769,
hasTernaryTwo_of_digit L3414), the lane's PEDivisionEWorldtraceLaw (op114_pe_prefaced_tower_read L263,
op114_pe_product_residue_mod27 L422, op114_pe_c_one L557, op114_pe_worldtrace_witness_law L311,
op114_pe_quiet_does_not_force_precision L597) and N7TwoWaveLaw (op114_n7_happy_cell_iff_gate L176,
op114_n7_div_nine_mod_three L479, op114_n7_gate_row_two_iff L488, op114_n7_climb_base_8_30 L779).
The integer type is written `Int` (as in PEDivisionEWorldtraceLaw) — valid under Mathlib and in the core pre-check.
No sorry / admit / axiom / native_decide / set_option. Every theorem carries a LABEL line: RESTATEMENT (of which
repository theorem) or NEW (what it combines). Tactics: exact, refine, intro, obtain, rcases, rw, unfold, decide on
closed numerals (exponents ≤ 242), Classical.em / Classical.byContradiction for three propositional steps. No Mathlib
tactic, no simp. The kernel decides only class representatives `4^r` with `r < 243`; every universal law is proved from
the repository's lemmas; the level-243 chart is decided in three chunks of 81 so that the default recursion depth
suffices (one monolithic `decide` over 243 classes exceeds it).
-/

import ErdosTernary2
import GSTTowerFire
import GSTFourPowerDirectResidue
import GSTWorldtraceMahlerRelativePrecision
import GSTWorldtraceArithmetic
import PEDivisionEWorldtraceLaw
import N7TwoWaveLaw

open GSTU2DEventTransport (HappyCell)
open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTTowerFire (c)
open GSTWorldtraceMahler (worldtraceHead worldtraceWitness RelativeLock MahlerSharp)
open GSTGhostRay (GhostRay)
open GSTInfiniteFourPowerNavigation (four_power_happy_climb)

/-! ## §0 The climb's cell -/

/-- A HAPPY GATE OF A POWER at row `p`: digit two of `4^K` whose x4-carry is zero or three — the pair demand
(GSTClimbTruthValue.lean L31-32).  LABEL: NEW (definition; the cell of `four_power_happy_climb`). -/
def op114_n14_gate (K p : Nat) : Prop := HappyCell (carry4 (4 ^ K) p) (digit3 (4 ^ K) p)

/-- THE CLIMB AT ONE EXPONENT: a Happy Gate at a row ≥ 3.  LABEL: NEW (definition). -/
def op114_n14_climbAt (K : Nat) : Prop := ∃ p : Nat, 3 ≤ p ∧ op114_n14_gate K p

/-- CLIMB-QUIET THROUGH ROW `P`: no Happy Gate at any row `3..P` of `4^K` (the climb's residual through `P`).
LABEL: NEW (definition; the climb's analogue of the pinned dust classes). -/
def op114_n14_quietTo (K P : Nat) : Prop := ∀ q : Nat, 3 ≤ q → q ≤ P → ¬ op114_n14_gate K q

/-- The climb, read cell by cell: `four_power_happy_climb` is exactly "every `K ≥ 8` owns a gate at a row ≥ 3".
LABEL: RESTATEMENT of `GSTInfiniteFourPowerNavigation.four_power_happy_climb` (L141) by definition. -/
theorem op114_n14_climb_iff :
    four_power_happy_climb ↔ ∀ K : Nat, 8 ≤ K → op114_n14_climbAt K := Iff.rfl

/-! ## §1 The worldtrace identity and its lock, in Boss's form -/

/-- The tower coefficient at sheet one is `7` (`c 1 = (4^3 − 1)/9`).  LABEL: RESTATEMENT of PE `op114_pe_c_one`. -/
theorem op114_n14_c_one : c 1 = 7 := op114_pe_c_one

/-- THE HEAD `A(u) = 7u mod 9`.  LABEL: NEW (definition of `worldtraceHead` through `c 1 = 7`). -/
theorem op114_n14_head (u : Nat) : worldtraceHead u = 7 * u % 9 := by
  unfold worldtraceHead
  rw [op114_n14_c_one]

/-- **THE WORLDTRACE IDENTITY** (Boss, DIRECTIVE L25): the repository's witness IS
`W_s(u) = 2u(4^(3^s) − 1) − (6A(u) − 27)·3^s` with `A(u) = 7u mod 9`.
LABEL: RESTATEMENT of `worldtraceWitness` (GSTWorldtraceMahlerRelativePrecision.lean L35-37) and `worldtraceHead`
(L31-32), by definition. -/
theorem op114_n14_worldtrace_identity (u s : Nat) :
    worldtraceWitness u s =
      2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1)
        - (6 * ((7 * u % 9 : Nat) : Int) - 27) * (3 : Int) ^ s := by
  unfold worldtraceWitness worldtraceHead
  rw [op114_n14_c_one]

/-- **THE LOCK** (Boss, DIRECTIVE L25): `lock := ∀q ∃S ∀s ≥ S: 3^(s+q) ∣ W_s(u)` is the repository's `RelativeLock`.
LABEL: RESTATEMENT of `RelativeLock` (GSTWorldtraceMahlerRelativePrecision.lean L42-44) by definition. -/
theorem op114_n14_lock_iff (u : Nat) :
    RelativeLock u ↔ ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s → (3 : Int) ^ (s + q) ∣ worldtraceWitness u s :=
  Iff.rfl

/-- The lock written on Boss's integer (the identity substituted into the lock).  LABEL: NEW (identity × lock). -/
theorem op114_n14_lock_unfolded (u : Nat) :
    RelativeLock u ↔ ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s →
      (3 : Int) ^ (s + q) ∣ (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1)
        - (6 * ((7 * u % 9 : Nat) : Int) - 27) * (3 : Int) ^ s) := by
  rw [op114_n14_lock_iff]
  constructor
  · intro h q
    obtain ⟨S, hS⟩ := h q
    refine ⟨S, ?_⟩
    intro s hs
    have hd := hS s hs
    rw [op114_n14_worldtrace_identity u s] at hd
    exact hd
  · intro h q
    obtain ⟨S, hS⟩ := h q
    refine ⟨S, ?_⟩
    intro s hs
    rw [op114_n14_worldtrace_identity u s]
    exact hS s hs

/-- The witness carries the automatic factor `3^(s+1)`: `W_s(u) = 3^(s+1)·(2·u·c_s − 2·A(u) + 9)`.
LABEL: RESTATEMENT of `worldtraceWitness_factor` (GSTWorldtraceMahlerRelativePrecision.lean L75). -/
theorem op114_n14_witness_factor (u s : Nat) :
    worldtraceWitness u s =
      (3 : Int) ^ (s + 1) * (2 * (u : Int) * ((c s : Nat) : Int) - 2 * ((worldtraceHead u : Nat) : Int) + 9) :=
  GSTWorldtraceMahler.worldtraceWitness_factor u s

/-- The same factorization with Boss's head `A(u) = 7u mod 9` made explicit.  LABEL: NEW (factor × head). -/
theorem op114_n14_witness_factor_boss (u s : Nat) :
    worldtraceWitness u s =
      (3 : Int) ^ (s + 1) * (2 * (u : Int) * ((c s : Nat) : Int) - 2 * ((7 * u % 9 : Nat) : Int) + 9) := by
  rw [op114_n14_witness_factor, op114_n14_head u]

/-- **THE BASELINE**: `3^(s+1)` divides the witness of every core at every depth — the charter's `3^s` is automatic,
so "meaningful convergence must ask for precision above it".  LABEL: RESTATEMENT of `worldtraceWitness_baseline`
(GSTWorldtraceMahlerRelativePrecision.lean L89). -/
theorem op114_n14_witness_baseline (u s : Nat) : (3 : Int) ^ (s + 1) ∣ worldtraceWitness u s :=
  GSTWorldtraceMahler.worldtraceWitness_baseline u s

/-- **CORRECTED `ghost_implies_relative_lock` CONSUMES GhostRay** (HFTAIL_HANDOFF.md L35): a ghost ray's quadratic-depth
witness pays every requested relative precision.  LABEL: RESTATEMENT of `ghost_implies_relative_lock`
(GSTWorldtraceMahlerRelativePrecision.lean L98). -/
theorem op114_n14_ghost_lock (u : Nat) (hg : GhostRay u) : RelativeLock u :=
  GSTWorldtraceMahler.ghost_implies_relative_lock u hg

/-- **THE MAHLER INPUT FORBIDS THE LOCK** of every three-free natural core (the corrected pure-integer input,
`MahlerSharp`, GSTWorldtraceMahlerRelativePrecision.lean L48).  LABEL: RESTATEMENT of
`mahler_excludes_relative_lock` (L124). -/
theorem op114_n14_mahler_excludes_lock (H : MahlerSharp) (u : Nat) (hu : ¬ 3 ∣ u) : ¬ RelativeLock u :=
  GSTWorldtraceMahler.mahler_excludes_relative_lock H u hu

/-- **THE FRACTURE**: under the Mahler input every three-free core has one relative precision `q` that fails
arbitrarily far out.  LABEL: RESTATEMENT of `worldtrace_mahler_fracture` (L134). -/
theorem op114_n14_fracture (H : MahlerSharp) (u : Nat) (hu : ¬ 3 ∣ u) :
    ∃ q : Nat, ∀ S : Nat, ∃ s : Nat, S ≤ s ∧ ¬ ((3 : Int) ^ (s + q) ∣ worldtraceWitness u s) :=
  GSTWorldtraceMahler.worldtrace_mahler_fracture H u hu

/-- The fracture never sits at relative precision zero or one (the baseline is always present).
LABEL: RESTATEMENT of `worldtrace_mahler_fracture_ge_two` (L145). -/
theorem op114_n14_fracture_ge_two (H : MahlerSharp) (u : Nat) (hu : ¬ 3 ∣ u) :
    ∃ q : Nat, 2 ≤ q ∧ ∀ S : Nat, ∃ s : Nat, S ≤ s ∧ ¬ ((3 : Int) ^ (s + q) ∣ worldtraceWitness u s) :=
  GSTWorldtraceMahler.worldtrace_mahler_fracture_ge_two H u hu

/-! ## §2 The lock is a quiet-run statement, not a gate statement -/

/-- **THE LOCK READS ONES.**  If the trunk-branch core `4^T * u` is locked, then on every sheet `s ≥ S` the rows
`s+3, …, s+2+n` of the power `4^(T + 3^s·u)` all read digit ONE: the lock is a QUIET-RUN statement about the power.
LABEL: NEW (PE `op114_pe_worldtrace_witness_law` applied to the lock at precision `n + 3`). -/
theorem op114_n14_lock_reads_ones (T u : Nat) (hlock : RelativeLock (4 ^ T * u)) (n : Nat) :
    ∃ S : Nat, ∀ s : Nat, S ≤ s → 4 ^ T < 3 ^ (s + 1) →
      ∀ i : Nat, i < n → digit3 (4 ^ (T + 3 ^ s * u)) (s + 3 + i) = 1 := by
  obtain ⟨S, hS⟩ := hlock (n + 3)
  refine ⟨max S (n + 1), ?_⟩
  intro s hs hT i hi
  have hs1 : n + 1 ≤ s := Nat.le_trans (Nat.le_max_right S (n + 1)) hs
  have h := hS s (Nat.le_trans (Nat.le_max_left S (n + 1)) hs)
  rw [show s + (n + 3) = s + 3 + n from by omega] at h
  exact (op114_pe_worldtrace_witness_law T u s n (by omega) hs1 hT).mp h i hi

/-- **A HAPPY GATE AT THE WITNESS ROW BREAKS THE LOCK.**  If row `s+3` of `4^(T + 3^s·u)` is a Happy Gate, the witness
`W_s(4^T·u)` carries nothing beyond the automatic part: `3^(s+4)` does not divide it.
LABEL: NEW (PE witness law at `n = 1`, contrapositive). -/
theorem op114_n14_gate_breaks_lock (T u s : Nat) (hs : 2 ≤ s) (hT : 4 ^ T < 3 ^ (s + 1))
    (hgate : op114_n14_gate (T + 3 ^ s * u) (s + 3)) :
    ¬ (3 : Int) ^ (s + 4) ∣ worldtraceWitness (4 ^ T * u) s := by
  intro h
  rw [show s + 4 = s + 3 + 1 from by omega] at h
  have hrow := (op114_pe_worldtrace_witness_law T u s 1 (by omega) hs hT).mp h 0 (by omega)
  rw [show s + 3 + 0 = s + 3 from by omega] at hrow
  unfold op114_n14_gate HappyCell at hgate
  obtain ⟨hd, _⟩ := hgate
  rw [hrow] at hd
  exact absurd hd (by omega)

/-- **THE LOCK FORBIDS THE GATE AT EVERY WITNESS ROW.**  A locked trunk-branch core makes row `s+3` of
`4^(T + 3^s·u)` a non-gate on every sheet `s ≥ S`.  The worldtrace lock and the climb's pair demand are opposite
demands on the same rows.  LABEL: NEW (gate_breaks_lock × the lock at precision 4). -/
theorem op114_n14_lock_no_gate (T u : Nat) (hlock : RelativeLock (4 ^ T * u)) :
    ∃ S : Nat, ∀ s : Nat, S ≤ s → 4 ^ T < 3 ^ (s + 1) → ¬ op114_n14_gate (T + 3 ^ s * u) (s + 3) := by
  obtain ⟨S, hS⟩ := hlock 4
  refine ⟨max S 2, ?_⟩
  intro s hs hT hgate
  have hs2 : 2 ≤ s := Nat.le_trans (Nat.le_max_right S 2) hs
  exact op114_n14_gate_breaks_lock T u s hs2 hT hgate (hS s (Nat.le_trans (Nat.le_max_left S 2) hs))

/-- **QUIETNESS DOES NOT FORCE THE LOCK** — the repository's own counterexample: `K = 63 = 3^2·7`, `4^63` quiet at every
row `0..9`, yet its witness `W_2(7)` carries the automatic `3^5` and nothing more (row 5 reads digit zero).  The
worldtrace lock is not a consequence of quietness.  LABEL: RESTATEMENT of PE `op114_pe_quiet_does_not_force_precision`
(PEDivisionEWorldtraceLaw.lean L597). -/
theorem op114_n14_quiet_not_lock :
    (∀ r, r < 10 → digit3 (4 ^ (3 ^ 2 * 7)) r ≠ 2) ∧ digit3 (4 ^ (3 ^ 2 * 7)) 5 = 0 ∧
      (3 : Int) ^ (2 + 3) ∣ worldtraceWitness 7 2 ∧ ¬ (3 : Int) ^ (2 + 4) ∣ worldtraceWitness 7 2 :=
  op114_pe_quiet_does_not_force_precision

/-! ## §2b The pair read at the witness row: the worldtrace reads the carry too -/

/-- `3^(s+1)·9 = 3^(s+3)`: the witness precision is two trits above the sheet.
LABEL: NEW (kernel numerals; N7's lane rule: reduce `9` to `3 ^ 2` before `Nat.pow_add`). -/
theorem op114_n14_pow27 (s : Nat) : 3 ^ (s + 1) * 9 = 3 ^ (s + 3) := by
  rw [show (9 : Nat) = 3 ^ 2 from by decide, ← Nat.pow_add]

/-- **THE TOP SPLIT AT THE WITNESS PRECISION.**  For `s ≥ 1`: `4^(T + 3^s·u) ≡ 4^T + 3^(s+1)·((4^T·u·c_s) mod 9)`
modulo `3^(s+3)` — Boss's binomial ladder applied to the tower identity: the quadratic and cubic storeys die at the
witness precision, and the linear storey needs the worldtrace product only modulo nine.
LABEL: NEW (`one_add_pow_three_term`, GSTWorldtraceArithmetic.lean L88, × `four_pow_three_pow_eq`, GSTTowerFire.lean L55). -/
theorem op114_n14_power_mod_witness (T u s : Nat) (hs : 1 ≤ s) :
    4 ^ (T + 3 ^ s * u) % 3 ^ (s + 3)
      = (4 ^ T + 3 ^ (s + 1) * ((4 ^ T * u * c s) % 9)) % 3 ^ (s + 3) := by
  obtain ⟨R, hR⟩ := GSTWorldtraceArithmetic.one_add_pow_three_term (3 ^ (s + 1) * c s) u
  have htow : 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * c s := GSTTowerFire.four_pow_three_pow_eq s
  have hkey : 4 ^ (T + 3 ^ s * u) = 4 ^ T * (1 + 3 ^ (s + 1) * c s) ^ u := by
    rw [Nat.pow_add, Nat.pow_mul, htow]
  -- the quadratic storey of the ladder dies at the witness precision: X * X = 3^(s+3) * (3^(s-1) * (c s)^2)
  have h1 : (3 ^ (s + 1) * c s) * (3 ^ (s + 1) * c s)
      = ((3 ^ (s + 1) * c s) * 3 ^ (s + 1)) * c s := (Nat.mul_assoc _ _ _).symm
  have h2 : (3 ^ (s + 1) * c s) * 3 ^ (s + 1) = (3 ^ (s + 1) * 3 ^ (s + 1)) * c s := by
    rw [Nat.mul_assoc, Nat.mul_comm (c s) (3 ^ (s + 1)), ← Nat.mul_assoc]
  have h3 : 3 ^ (s + 1) * 3 ^ (s + 1) = 3 ^ (s + 3) * 3 ^ (s - 1) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hXX : (3 ^ (s + 1) * c s) * (3 ^ (s + 1) * c s)
      = 3 ^ (s + 3) * (3 ^ (s - 1) * (c s * c s)) := by
    rw [h1, h2, h3, Nat.mul_assoc, Nat.mul_assoc]
  have hC : (Nat.choose u 2 * (3 ^ (s + 1) * c s)) * (3 ^ (s + 1) * c s)
      = 3 ^ (s + 3) * (Nat.choose u 2 * (3 ^ (s - 1) * (c s * c s))) := by
    rw [Nat.mul_assoc (Nat.choose u 2) (3 ^ (s + 1) * c s) (3 ^ (s + 1) * c s), hXX,
      ← Nat.mul_assoc (Nat.choose u 2) (3 ^ (s + 3)) (3 ^ (s - 1) * (c s * c s)),
      Nat.mul_comm (Nat.choose u 2) (3 ^ (s + 3)),
      Nat.mul_assoc (3 ^ (s + 3)) (Nat.choose u 2) (3 ^ (s - 1) * (c s * c s))]
  have hD : (3 ^ (s + 1) * c s) * (3 ^ (s + 1) * c s) * (3 ^ (s + 1) * c s) * R
      = 3 ^ (s + 3) * (3 ^ (s - 1) * (c s * c s) * (3 ^ (s + 1) * c s) * R) := by
    rw [hXX, Nat.mul_assoc (3 ^ (s + 3)) (3 ^ (s - 1) * (c s * c s)) (3 ^ (s + 1) * c s),
      Nat.mul_assoc (3 ^ (s + 3)) (3 ^ (s - 1) * (c s * c s) * (3 ^ (s + 1) * c s)) R]
  have hlin : 4 ^ T * (u * (3 ^ (s + 1) * c s)) = 3 ^ (s + 1) * (4 ^ T * u * c s) := by
    rw [← Nat.mul_assoc (4 ^ T) u (3 ^ (s + 1) * c s), Nat.mul_comm (4 ^ T * u) (3 ^ (s + 1) * c s),
      Nat.mul_assoc (3 ^ (s + 1)) (c s) (4 ^ T * u), Nat.mul_left_comm (c s) (4 ^ T) u,
      Nat.mul_comm (c s) u, ← Nat.mul_assoc (4 ^ T) u (c s)]
  have hsplit : 4 ^ T * (1 + u * (3 ^ (s + 1) * c s)
        + Nat.choose u 2 * (3 ^ (s + 1) * c s) * (3 ^ (s + 1) * c s)
        + (3 ^ (s + 1) * c s) * (3 ^ (s + 1) * c s) * (3 ^ (s + 1) * c s) * R)
      = (4 ^ T + 3 ^ (s + 1) * (4 ^ T * u * c s))
        + 3 ^ (s + 3) * (4 ^ T * (Nat.choose u 2 * (3 ^ (s - 1) * (c s * c s)))
            + 4 ^ T * (3 ^ (s - 1) * (c s * c s) * (3 ^ (s + 1) * c s) * R)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, hlin, hC, hD,
      Nat.mul_left_comm (4 ^ T) (3 ^ (s + 3)) (Nat.choose u 2 * (3 ^ (s - 1) * (c s * c s))),
      Nat.mul_left_comm (4 ^ T) (3 ^ (s + 3)) (3 ^ (s - 1) * (c s * c s) * (3 ^ (s + 1) * c s) * R),
      Nat.add_assoc (4 ^ T + 3 ^ (s + 1) * (4 ^ T * u * c s))
        (3 ^ (s + 3) * (4 ^ T * (Nat.choose u 2 * (3 ^ (s - 1) * (c s * c s)))))
        (3 ^ (s + 3) * (4 ^ T * (3 ^ (s - 1) * (c s * c s) * (3 ^ (s + 1) * c s) * R))),
      ← Nat.mul_add]
  have hP : ∀ P : Nat, (4 ^ T + 3 ^ (s + 1) * P) % 3 ^ (s + 3)
      = (4 ^ T + 3 ^ (s + 1) * (P % 9)) % 3 ^ (s + 3) := by
    intro P
    obtain ⟨q, hq⟩ : ∃ q : Nat, 9 * q + P % 9 = P := ⟨P / 9, Nat.div_add_mod P 9⟩
    obtain ⟨r, hrlt, hr⟩ : ∃ r : Nat, r < 9 ∧ P % 9 = r := ⟨P % 9, Nat.mod_lt _ (by decide), rfl⟩
    have hP' : P = 9 * q + r := by
      rw [← hr]
      omega
    rw [hr, hP', Nat.mul_add, ← Nat.mul_assoc (3 ^ (s + 1)) 9 q, op114_n14_pow27 s,
      Nat.add_comm (3 ^ (s + 3) * q) (3 ^ (s + 1) * r), ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  rw [hkey, hR, hsplit, Nat.add_mul_mod_self_left, hP]

/-- **THE CARRY AT THE WITNESS ROW IS A WORLDTRACE READ.**  For a trunk `T` with `4^T < 3^(s+1)` the carry into row
`s+3` of `4^(T + 3^s·u)` is `4·(4^T + 3^(s+1)·((4^T·u·c_s) mod 9)) / 3^(s+3)`: it reads the two low trits of the
worldtrace product `4^T·u·c_s` and the trunk.  LABEL: NEW (top split at the witness precision × `carry4`). -/
theorem op114_n14_carry_witness_row (T u s : Nat) (hs : 1 ≤ s) (hT : 4 ^ T < 3 ^ (s + 1)) :
    carry4 (4 ^ (T + 3 ^ s * u)) (s + 3)
      = 4 * (4 ^ T + 3 ^ (s + 1) * ((4 ^ T * u * c s) % 9)) / 3 ^ (s + 3) := by
  have hp : (4 ^ T * u * c s) % 9 < 9 := Nat.mod_lt _ (by decide)
  have hmul : 3 ^ (s + 1) * ((4 ^ T * u * c s) % 9) ≤ 3 ^ (s + 1) * 8 :=
    Nat.mul_le_mul_left _ (by omega)
  have hlt : 4 ^ T + 3 ^ (s + 1) * ((4 ^ T * u * c s) % 9) < 3 ^ (s + 3) := by
    have hpow := op114_n14_pow27 s
    omega
  unfold carry4
  rw [op114_n14_power_mod_witness T u s hs, Nat.mod_eq_of_lt hlt]

/-- **THE PAIR READ AT THE WITNESS ROW.**  For `s ≥ 2`: row `s+3` of `4^(T + 3^s·u)` is a Happy Gate exactly when the
worldtrace product `P = 4^T·u·c_s` reads digit two at row two AND the carry `4·(4^T + 3^(s+1)·(P mod 9))/3^(s+3)` is
zero or three.  Boss's pair read (`pair_read_formula`) reads the DIGIT of row `s+3` off row two of `P`; this reads the
PAIR (digit, carry) off rows `0, 1, 2` of `P`.  LABEL: NEW (PE `op114_pe_prefaced_tower_read` ×
`op114_n14_carry_witness_row`). -/
theorem op114_n14_gate_witness_row_iff (T u s : Nat) (hs : 2 ≤ s) (hT : 4 ^ T < 3 ^ (s + 1)) :
    op114_n14_gate (T + 3 ^ s * u) (s + 3)
      ↔ (digit3 (4 ^ T * u * c s) 2 = 2 ∧
          (4 * (4 ^ T + 3 ^ (s + 1) * ((4 ^ T * u * c s) % 9)) / 3 ^ (s + 3) = 0 ∨
            4 * (4 ^ T + 3 ^ (s + 1) * ((4 ^ T * u * c s) % 9)) / 3 ^ (s + 3) = 3)) := by
  unfold op114_n14_gate HappyCell
  rw [show s + 3 = s + 1 + 2 from by omega, op114_pe_prefaced_tower_read T u s 2 hs hT,
    op114_n14_carry_witness_row T u s (by omega) hT]

/-- **THE TRUNK-UNIFORM PAIR FIRE.**  For `s ≥ 3` the pair at the witness row is decided by the trunk-branch residue
`(4^T·u·16) mod 27` and the trunk alone (`c_s ≡ 16 mod 27`): Boss's trunk-uniform fire "whenever the mod-27 residue
lands in the kill zone, the digit two fires at row j+4" has a pair-demand form — the same residue decides the carry.
LABEL: NEW (pair read × PE `op114_pe_product_residue_mod27` × N7 `op114_n7_div_nine_mod_three`). -/
theorem op114_n14_gate_witness_row_residue (T u s : Nat) (hs : 3 ≤ s) (hT : 4 ^ T < 3 ^ (s + 1)) :
    op114_n14_gate (T + 3 ^ s * u) (s + 3)
      ↔ (digit3 ((4 ^ T * u * 16) % 27) 2 = 2 ∧
          (4 * (4 ^ T + 3 ^ (s + 1) * (((4 ^ T * u * 16) % 27) % 9)) / 3 ^ (s + 3) = 0 ∨
            4 * (4 ^ T + 3 ^ (s + 1) * (((4 ^ T * u * 16) % 27) % 9)) / 3 ^ (s + 3) = 3)) := by
  have hres := op114_pe_product_residue_mod27 T u s hs
  have h9 : (4 ^ T * u * c s) % 9 = ((4 ^ T * u * 16) % 27) % 9 := by
    rw [← hres, Nat.mod_mod_of_dvd (4 ^ T * u * c s) (by decide : (9 : Nat) ∣ 27)]
  rw [op114_n14_gate_witness_row_iff T u s (by omega) hT, h9]
  unfold digit3
  rw [op114_n7_div_nine_mod_three (4 ^ T * u * c s), hres]

/-! ## §3 The class law of a Happy Gate -/

/-- `4^(3^p·u) ≡ 1 (mod 3^p)`: the powers of four have exponent period `3^p` modulo `3^p`.
LABEL: NEW (from `pow4_scaled_mod_next`, GSTFourPowerDirectResidue.lean L64). -/
theorem op114_n14_four_pow_period_mod (p u : Nat) (hp : 1 ≤ p) : 4 ^ (3 ^ p * u) % 3 ^ p = 1 := by
  have h := GSTFourPowerDirectResidue.pow4_scaled_mod_next (p - 1) u
  have hp' : p - 1 + 1 = p := by omega
  rw [hp'] at h
  have hsplit : 3 ^ p = 3 ^ (p - 1) * 3 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hmul : 3 ^ p * u = 3 ^ (p - 1) * u * 3 := by
    rw [hsplit, Nat.mul_assoc, Nat.mul_comm 3 u, ← Nat.mul_assoc]
  rw [hmul, Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow]
  have h1 : 1 < 3 ^ p := by
    have hle : 3 ^ 1 ≤ 3 ^ p := Nat.pow_le_pow_of_le (by decide : 1 < 3) hp
    rw [Nat.pow_one] at hle
    omega
  exact Nat.mod_eq_of_lt h1

/-- `4^K mod 3^p` is a class fact: `K ≡ r (mod 3^p)` gives `4^K ≡ 4^r (mod 3^p)`.  LABEL: NEW. -/
theorem op114_n14_four_pow_mod_class (K r p u : Nat) (hp : 1 ≤ p) (hK : K = r + 3 ^ p * u) :
    4 ^ K % 3 ^ p = 4 ^ r % 3 ^ p := by
  rw [hK, Nat.pow_add, Nat.mul_mod, op114_n14_four_pow_period_mod p u hp, Nat.mul_one, Nat.mod_mod]

/-- Row `p` of `4^K` is a class fact mod `3^p` (the repository's exponent period of a row).
LABEL: RESTATEMENT of `pow4_digit_period` (GSTFourPowerDirectResidue.lean L106). -/
theorem op114_n14_digit_class (K r p u : Nat) (hK : K = r + 3 ^ p * u) :
    digit3 (4 ^ K) p = digit3 (4 ^ r) p := by
  rw [hK]
  exact GSTFourPowerDirectResidue.pow4_digit_period p r u

/-- The carry into row `p` of `4^K` is a class fact mod `3^p` (it reads `4^K mod 3^p`).
LABEL: NEW (carry4 × `op114_n14_four_pow_mod_class`). -/
theorem op114_n14_carry_class (K r p u : Nat) (hp : 1 ≤ p) (hK : K = r + 3 ^ p * u) :
    carry4 (4 ^ K) p = carry4 (4 ^ r) p := by
  unfold carry4
  rw [op114_n14_four_pow_mod_class K r p u hp hK]

/-- **THE CLASS LAW OF A HAPPY GATE.**  For `K = r + 3^p·u` with `p ≥ 1`: row `p` of `4^K` is a Happy Gate exactly
when row `p` of `4^r` is — the pair demand at row `p` is decided by the class `r mod 3^p`.
LABEL: NEW (digit_class × carry_class). -/
theorem op114_n14_gate_class (K r p u : Nat) (hp : 1 ≤ p) (hK : K = r + 3 ^ p * u) :
    op114_n14_gate K p ↔ op114_n14_gate r p := by
  unfold op114_n14_gate
  rw [op114_n14_digit_class K r p u hK, op114_n14_carry_class K r p u hp hK]

/-- The gate at row `p` is read off the class representative `K mod 3^p`.  LABEL: NEW (class law at `u = K / 3^p`). -/
theorem op114_n14_gate_mod_iff (K p : Nat) (hp : 1 ≤ p) :
    op114_n14_gate K p ↔ op114_n14_gate (K % 3 ^ p) p :=
  op114_n14_gate_class K (K % 3 ^ p) p (K / 3 ^ p) hp (by
    have hd := Nat.div_add_mod K (3 ^ p)
    omega)

/-- Two exponents in one class mod `3^p` share the gate at row `p`.  LABEL: NEW. -/
theorem op114_n14_gate_mod_eq (K r p : Nat) (hp : 1 ≤ p) (h : K % 3 ^ p = r % 3 ^ p) :
    op114_n14_gate K p ↔ op114_n14_gate r p := by
  rw [op114_n14_gate_mod_iff K p hp, h, ← op114_n14_gate_mod_iff r p hp]

/-- The gate of a class representative lifts to the whole class.  LABEL: NEW. -/
theorem op114_n14_gate_of_mod (K p : Nat) (hp : 1 ≤ p) (h : op114_n14_gate (K % 3 ^ p) p) :
    op114_n14_gate K p :=
  (op114_n14_gate_mod_iff K p hp).mpr h

/-! ## §4 The charts: kernel-decided classes, each list exact -/

/-- The classes mod 9 whose power owns a Happy Gate at row 2 (the automatic row-2 gates; N7's law).
LABEL: NEW (list). -/
def op114_n14_row2 : List Nat := [5, 6]

/-- The classes mod 27 whose power owns a Happy Gate at row 3.  LABEL: NEW (list). -/
def op114_n14_row3 : List Nat := [14, 18, 19, 25]

/-- The classes mod 81 whose power owns a Happy Gate at row 4.  LABEL: NEW (list). -/
def op114_n14_row4 : List Nat := [8, 20, 41, 42, 51, 52, 53, 54, 55, 56, 57, 58, 66, 76]

/-- The classes whose FIRST gate at a row ≥ 3 is row 4 (row 4 is a gate, row 3 is not).  LABEL: NEW (list). -/
def op114_n14_row4_new : List Nat := [8, 20, 42, 51, 53, 54, 55, 56, 57, 58, 66, 76]

/-- The classes mod 243 whose power owns a Happy Gate at row 5.  LABEL: NEW (list). -/
def op114_n14_row5 : List Nat :=
  [19, 20, 21, 38, 45, 48, 61, 70, 71, 72, 73, 76, 77, 78, 85, 86, 87, 90, 91, 114, 115, 116, 117, 122, 123, 124,
    133, 134, 138, 145, 146, 162, 163, 164, 174, 175, 179, 185, 221, 229]

/-- The classes whose FIRST gate at a row ≥ 3 is row 5.  LABEL: NEW (list). -/
def op114_n14_row5_new : List Nat :=
  [21, 38, 48, 61, 70, 71, 77, 78, 85, 86, 87, 90, 91, 114, 115, 116, 117, 124, 145, 146, 162, 163, 164, 174, 175,
    179, 185, 221, 229]

/-- THE RESIDUAL AT LEVEL THREE: the classes mod 27 climb-quiet through row 3 (23 of 27).  LABEL: NEW (list). -/
def op114_n14_uncovered_27 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 26]

/-- THE RESIDUAL AT LEVEL FOUR: the classes mod 81 climb-quiet through row 4 (57 of 81).  LABEL: NEW (list). -/
def op114_n14_uncovered_81 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
    36, 37, 38, 39, 40, 43, 44, 47, 48, 49, 50, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 74, 75, 77, 78, 80]

/-- The residual at level five, classes `0..80` (49 classes).  LABEL: NEW (list). -/
def op114_n14_uncovered_243_lo : List Nat :=
[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
    39, 40, 43, 44, 47, 49, 50, 59, 60, 62, 63, 64, 65, 67, 69, 74, 75, 80]

/-- The residual at level five, classes `81..161` (45 classes).  LABEL: NEW (list). -/
def op114_n14_uncovered_243_mid : List Nat :=
[81, 82, 83, 84, 88, 92, 93, 94, 96, 97, 98, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 118, 119, 120,
    121, 125, 128, 129, 130, 131, 140, 141, 142, 143, 144, 148, 150, 151, 152, 155, 156, 158, 159, 161]

/-- The residual at level five, classes `162..242` (48 classes).  LABEL: NEW (list). -/
def op114_n14_uncovered_243_hi : List Nat :=
[165, 166, 167, 168, 169, 171, 172, 173, 177, 178, 183, 184, 186, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197,
    198, 199, 200, 201, 202, 205, 206, 209, 210, 211, 212, 222, 223, 224, 225, 226, 227, 231, 232, 233, 236, 237,
    239, 240, 242]

/-- THE RESIDUAL AT LEVEL FIVE: the classes mod 243 climb-quiet through row 5 (142 of 243), in three chunks so that
every kernel evaluation stays within the default recursion depth.  LABEL: NEW (list). -/
def op114_n14_uncovered_243 : List Nat :=
  op114_n14_uncovered_243_lo ++ op114_n14_uncovered_243_mid ++ op114_n14_uncovered_243_hi

/-- Climb-quiet through row 3 means: row 3 is not a gate.  LABEL: NEW. -/
theorem op114_n14_quietTo_three (K : Nat) : op114_n14_quietTo K 3 ↔ ¬ op114_n14_gate K 3 := by
  constructor
  · intro h
    exact h 3 (by omega) (by omega)
  · intro h q h3 hq
    have hq3 : q = 3 := by omega
    rw [hq3]
    exact h

/-- Climb-quiet through row 4 means: rows 3 and 4 are not gates.  LABEL: NEW. -/
theorem op114_n14_quietTo_four (K : Nat) :
    op114_n14_quietTo K 4 ↔ (¬ op114_n14_gate K 3 ∧ ¬ op114_n14_gate K 4) := by
  constructor
  · intro h
    exact ⟨h 3 (by omega) (by omega), h 4 (by omega) (by omega)⟩
  · intro h q h3 hq
    rcases Nat.lt_or_ge q 4 with hlt | hge
    · have hq3 : q = 3 := by omega
      rw [hq3]
      exact h.1
    · have hq4 : q = 4 := by omega
      rw [hq4]
      exact h.2

/-- Climb-quiet through row 5 means: rows 3, 4 and 5 are not gates.  LABEL: NEW. -/
theorem op114_n14_quietTo_five (K : Nat) :
    op114_n14_quietTo K 5 ↔ (¬ op114_n14_gate K 3 ∧ ¬ op114_n14_gate K 4 ∧ ¬ op114_n14_gate K 5) := by
  constructor
  · intro h
    exact ⟨h 3 (by omega) (by omega), h 4 (by omega) (by omega), h 5 (by omega) (by omega)⟩
  · intro h q h3 hq
    rcases Nat.lt_or_ge q 4 with hlt | hge
    · have hq3 : q = 3 := by omega
      rw [hq3]
      exact h.1
    · rcases Nat.lt_or_ge q 5 with hlt5 | hge5
      · have hq4 : q = 4 := by omega
        rw [hq4]
        exact h.2.1
      · have hq5 : q = 5 := by omega
        rw [hq5]
        exact h.2.2

/-- Climb-quietness is monotone in the row.  LABEL: NEW. -/
theorem op114_n14_quietTo_mono (K P Q : Nat) (h : op114_n14_quietTo K Q) (hPQ : P ≤ Q) : op114_n14_quietTo K P :=
  fun q h3 hP => h q h3 (by omega)

/-- **ROW 2, MOD 9**: row 2 of `4^r` is a Happy Gate exactly for `r ∈ {5, 6}` — N7's law, decided here on the nine
class representatives.  LABEL: RESTATEMENT of N7 `op114_n7_gate_row_two_iff` (N7TwoWaveLaw.lean L488), kernel-decided. -/
theorem op114_n14_row2_exact : ∀ r < 9, op114_n14_gate r 2 ↔ r ∈ op114_n14_row2 := by
  unfold op114_n14_gate HappyCell
  decide

/-- N7's row-2 law in the cell vocabulary.  LABEL: RESTATEMENT of N7 `op114_n7_gate_row_two_iff`. -/
theorem op114_n14_gate_row_two_iff (K : Nat) : op114_n14_gate K 2 ↔ (K % 9 = 5 ∨ K % 9 = 6) := by
  unfold op114_n14_gate
  exact (op114_n7_happy_cell_iff_gate (4 ^ K) 2).trans (op114_n7_gate_row_two_iff K)

/-- Row 2 is below the climb's floor: every power is climb-quiet through row 2 whatever its class.
LABEL: NEW (the floor of the climb, by definition). -/
theorem op114_n14_all_quiet_to_two (K : Nat) : op114_n14_quietTo K 2 :=
  fun q h3 hq => absurd hq (by omega)

/-- **ROW 3, MOD 27**: row 3 of `4^r` is a Happy Gate exactly for `r ∈ {14, 18, 19, 25}`.  LABEL: NEW, kernel-decided. -/
theorem op114_n14_row3_exact : ∀ r < 27, op114_n14_gate r 3 ↔ r ∈ op114_n14_row3 := by
  unfold op114_n14_gate HappyCell
  decide

/-- **THE RESIDUAL AT LEVEL THREE, EXACT**: the classes mod 27 climb-quiet through row 3 are exactly the 23 listed.
LABEL: NEW, kernel-decided. -/
theorem op114_n14_uncovered_27_iff : ∀ r < 27, op114_n14_quietTo r 3 ↔ r ∈ op114_n14_uncovered_27 := by
  have h : ∀ r < 27, (¬ op114_n14_gate r 3) ↔ r ∈ op114_n14_uncovered_27 := by
    unfold op114_n14_gate HappyCell
    decide
  intro r hr
  rw [op114_n14_quietTo_three]
  exact h r hr

/-- **ROW 4, MOD 81**: row 4 of `4^r` is a Happy Gate exactly for the 14 listed classes.  LABEL: NEW, kernel-decided. -/
theorem op114_n14_row4_exact : ∀ r < 81, op114_n14_gate r 4 ↔ r ∈ op114_n14_row4 := by
  unfold op114_n14_gate HappyCell
  decide

/-- **ROW 4 AS THE FIRST GATE**: the classes whose row 4 is a gate and row 3 is not — exactly the 12 listed (the other
two row-4 classes, 41 and 52, already own a gate at row 3).  LABEL: NEW, kernel-decided. -/
theorem op114_n14_row4_new_exact :
    ∀ r < 81, (¬ op114_n14_gate r 3 ∧ op114_n14_gate r 4) ↔ r ∈ op114_n14_row4_new := by
  unfold op114_n14_gate HappyCell
  decide

/-- **THE RESIDUAL AT LEVEL FOUR, EXACT**: the classes mod 81 climb-quiet through row 4 are exactly the 57 listed.
LABEL: NEW, kernel-decided. -/
theorem op114_n14_uncovered_81_iff : ∀ r < 81, op114_n14_quietTo r 4 ↔ r ∈ op114_n14_uncovered_81 := by
  have h : ∀ r < 81, (¬ op114_n14_gate r 3 ∧ ¬ op114_n14_gate r 4) ↔ r ∈ op114_n14_uncovered_81 := by
    unfold op114_n14_gate HappyCell
    decide
  intro r hr
  rw [op114_n14_quietTo_four]
  exact h r hr

/-- Row 5 of `4^r` for `r < 81`.  LABEL: NEW, kernel-decided (chunk 0 of 3). -/
theorem op114_n14_row5_chunk0 : ∀ r < 81, op114_n14_gate r 5 ↔ r ∈ op114_n14_row5 := by
  unfold op114_n14_gate HappyCell
  decide

/-- Row 5 of `4^(r+81)` for `r < 81`.  LABEL: NEW, kernel-decided (chunk 1 of 3). -/
theorem op114_n14_row5_chunk1 : ∀ r < 81, op114_n14_gate (r + 81) 5 ↔ r + 81 ∈ op114_n14_row5 := by
  unfold op114_n14_gate HappyCell
  decide

/-- Row 5 of `4^(r+162)` for `r < 81`.  LABEL: NEW, kernel-decided (chunk 2 of 3). -/
theorem op114_n14_row5_chunk2 : ∀ r < 81, op114_n14_gate (r + 162) 5 ↔ r + 162 ∈ op114_n14_row5 := by
  unfold op114_n14_gate HappyCell
  decide

/-- **ROW 5, MOD 243**: row 5 of `4^r` is a Happy Gate exactly for the 40 listed classes.  LABEL: NEW, kernel-decided. -/
theorem op114_n14_row5_exact : ∀ r < 243, op114_n14_gate r 5 ↔ r ∈ op114_n14_row5 := by
  intro r hr
  rcases Nat.lt_or_ge r 81 with h | h
  · exact op114_n14_row5_chunk0 r h
  · rcases Nat.lt_or_ge r 162 with h2 | h2
    · have hr' : r = (r - 81) + 81 := by omega
      rw [hr']
      exact op114_n14_row5_chunk1 (r - 81) (by omega)
    · have hr' : r = (r - 162) + 162 := by omega
      rw [hr']
      exact op114_n14_row5_chunk2 (r - 162) (by omega)

/-- **ROW 5 AS THE FIRST GATE**: the classes whose row 5 is a gate while rows 3 and 4 are not — exactly the 29 listed.
LABEL: NEW, kernel-decided. -/
theorem op114_n14_row5_new_exact :
    ∀ r < 243, (¬ op114_n14_gate r 3 ∧ ¬ op114_n14_gate r 4 ∧ op114_n14_gate r 5) ↔ r ∈ op114_n14_row5_new := by
  have h0 : ∀ r < 81, (¬ op114_n14_gate r 3 ∧ ¬ op114_n14_gate r 4 ∧ op114_n14_gate r 5) ↔
      r ∈ op114_n14_row5_new := by
    unfold op114_n14_gate HappyCell
    decide
  have h1 : ∀ r < 81, (¬ op114_n14_gate (r + 81) 3 ∧ ¬ op114_n14_gate (r + 81) 4 ∧ op114_n14_gate (r + 81) 5) ↔
      r + 81 ∈ op114_n14_row5_new := by
    unfold op114_n14_gate HappyCell
    decide
  have h2 : ∀ r < 81, (¬ op114_n14_gate (r + 162) 3 ∧ ¬ op114_n14_gate (r + 162) 4 ∧ op114_n14_gate (r + 162) 5) ↔
      r + 162 ∈ op114_n14_row5_new := by
    unfold op114_n14_gate HappyCell
    decide
  intro r hr
  rcases Nat.lt_or_ge r 81 with h | h
  · exact h0 r h
  · rcases Nat.lt_or_ge r 162 with h162 | h162
    · have hr' : r = (r - 81) + 81 := by omega
      rw [hr']
      exact h1 (r - 81) (by omega)
    · have hr' : r = (r - 162) + 162 := by omega
      rw [hr']
      exact h2 (r - 162) (by omega)

/-- Residual at level five, classes `0..80`.  LABEL: NEW, kernel-decided (chunk 0 of 3). -/
theorem op114_n14_uncovered_243_chunk0 :
    ∀ r < 81, (¬ op114_n14_gate r 3 ∧ ¬ op114_n14_gate r 4 ∧ ¬ op114_n14_gate r 5) ↔ r ∈ op114_n14_uncovered_243 := by
  unfold op114_n14_gate HappyCell
  decide

/-- Residual at level five, classes `81..161`.  LABEL: NEW, kernel-decided (chunk 1 of 3). -/
theorem op114_n14_uncovered_243_chunk1 :
    ∀ r < 81, (¬ op114_n14_gate (r + 81) 3 ∧ ¬ op114_n14_gate (r + 81) 4 ∧ ¬ op114_n14_gate (r + 81) 5) ↔
      r + 81 ∈ op114_n14_uncovered_243 := by
  unfold op114_n14_gate HappyCell
  decide

/-- Residual at level five, classes `162..242`.  LABEL: NEW, kernel-decided (chunk 2 of 3). -/
theorem op114_n14_uncovered_243_chunk2 :
    ∀ r < 81, (¬ op114_n14_gate (r + 162) 3 ∧ ¬ op114_n14_gate (r + 162) 4 ∧ ¬ op114_n14_gate (r + 162) 5) ↔
      r + 162 ∈ op114_n14_uncovered_243 := by
  unfold op114_n14_gate HappyCell
  decide

/-- **THE RESIDUAL AT LEVEL FIVE, EXACT**: the classes mod 243 climb-quiet through row 5 are exactly the 142 listed.
LABEL: NEW, kernel-decided in three chunks. -/
theorem op114_n14_uncovered_243_iff : ∀ r < 243, op114_n14_quietTo r 5 ↔ r ∈ op114_n14_uncovered_243 := by
  intro r hr
  rw [op114_n14_quietTo_five]
  rcases Nat.lt_or_ge r 81 with h | h
  · exact op114_n14_uncovered_243_chunk0 r h
  · rcases Nat.lt_or_ge r 162 with h2 | h2
    · have hr' : r = (r - 81) + 81 := by omega
      rw [hr']
      exact op114_n14_uncovered_243_chunk1 (r - 81) (by omega)
    · have hr' : r = (r - 162) + 162 := by omega
      rw [hr']
      exact op114_n14_uncovered_243_chunk2 (r - 162) (by omega)

/-- The residual at level three has 23 classes.  LABEL: NEW, kernel-decided. -/
theorem op114_n14_residual_size_27 : op114_n14_uncovered_27.length = 23 := by
  decide

/-- The residual at level four has 57 classes.  LABEL: NEW, kernel-decided. -/
theorem op114_n14_residual_size_81 : op114_n14_uncovered_81.length = 57 := by
  decide

/-- The three chunks of the level-five residual have 49, 45 and 48 classes.  LABEL: NEW, kernel-decided. -/
theorem op114_n14_residual_size_243_chunks :
    op114_n14_uncovered_243_lo.length = 49 ∧ op114_n14_uncovered_243_mid.length = 45 ∧
      op114_n14_uncovered_243_hi.length = 48 := by
  decide

/-- The residual at level five has 142 classes.  LABEL: NEW (the three chunk sizes). -/
theorem op114_n14_residual_size_243 : op114_n14_uncovered_243.length = 142 := by
  obtain ⟨h1, h2, h3⟩ := op114_n14_residual_size_243_chunks
  rw [op114_n14_uncovered_243, List.length_append, List.length_append]
  omega

/-- The gate charts at rows 2, 3, 4 have 2, 4, 14 classes; 12 classes have row 4 as their first gate.
LABEL: NEW, kernel-decided. -/
theorem op114_n14_chart_sizes :
    op114_n14_row2.length = 2 ∧ op114_n14_row3.length = 4 ∧ op114_n14_row4.length = 14 ∧
      op114_n14_row4_new.length = 12 := by
  decide

/-- The gate chart at row 5 has 40 classes.  LABEL: NEW, kernel-decided. -/
theorem op114_n14_row5_size : op114_n14_row5.length = 40 := by
  decide

/-- 29 classes have row 5 as their first gate.  LABEL: NEW, kernel-decided. -/
theorem op114_n14_row5_new_size : op114_n14_row5_new.length = 29 := by
  decide

/-- **THE RESIDUAL THINS AT EVERY LEVEL.**  23 → 57 → 142 classes (mod 27, 81, 243): each level keeps fewer than the
three children of every residual class (57 < 69, 142 < 171); the covered classes number 4, 24, 101.  Against the
dust, whose survivor map doubles (2, 4, 8, 16, 32, 64, 128; sixteen classes mod 243), the climb's residual is
142 classes mod 243.  LABEL: NEW (arithmetic on the three decided sizes). -/
theorem op114_n14_residual_thins :
    27 - 23 = 4 ∧ 81 - 57 = 24 ∧ 243 - 142 = 101 ∧ 57 < 3 * 23 ∧ 142 < 3 * 57 := by
  have h27 := op114_n14_residual_size_27
  have h81 := op114_n14_residual_size_81
  have h243 := op114_n14_residual_size_243
  omega

/-! ## §5 The climb on the covered classes; the residual pinned -/

/-- The gate at row 3 of every exponent in a row-3 class.  LABEL: NEW (row3_exact × gate_of_mod). -/
theorem op114_n14_gate_three_of_class (K : Nat) (h : K % 27 ∈ op114_n14_row3) : op114_n14_gate K 3 := by
  have hr : K % 27 < 27 := Nat.mod_lt _ (by decide)
  have hg : op114_n14_gate (K % 27) 3 := (op114_n14_row3_exact (K % 27) hr).mpr h
  have h27 : 3 ^ 3 = 27 := by decide
  have hg' : op114_n14_gate (K % 3 ^ 3) 3 := by
    rw [h27]
    exact hg
  exact op114_n14_gate_of_mod K 3 (by omega) hg'

/-- The gate at row 4 of every exponent in a row-4 class.  LABEL: NEW (row4_exact × gate_of_mod). -/
theorem op114_n14_gate_four_of_class (K : Nat) (h : K % 81 ∈ op114_n14_row4) : op114_n14_gate K 4 := by
  have hr : K % 81 < 81 := Nat.mod_lt _ (by decide)
  have hg : op114_n14_gate (K % 81) 4 := (op114_n14_row4_exact (K % 81) hr).mpr h
  have h81 : 3 ^ 4 = 81 := by decide
  have hg' : op114_n14_gate (K % 3 ^ 4) 4 := by
    rw [h81]
    exact hg
  exact op114_n14_gate_of_mod K 4 (by omega) hg'

/-- The gate at row 5 of every exponent in a row-5 class.  LABEL: NEW (row5_exact × gate_of_mod). -/
theorem op114_n14_gate_five_of_class (K : Nat) (h : K % 243 ∈ op114_n14_row5) : op114_n14_gate K 5 := by
  have hr : K % 243 < 243 := Nat.mod_lt _ (by decide)
  have hg : op114_n14_gate (K % 243) 5 := (op114_n14_row5_exact (K % 243) hr).mpr h
  have h243 : 3 ^ 5 = 243 := by decide
  have hg' : op114_n14_gate (K % 3 ^ 5) 5 := by
    rw [h243]
    exact hg
  exact op114_n14_gate_of_mod K 5 (by omega) hg'

/-- **THE CLIMB ON THE ROW-3 CLASSES.**  Every exponent `K ≡ 14, 18, 19, 25 (mod 27)` owns a Happy Gate at row 3.
LABEL: NEW (gate_three_of_class). -/
theorem op114_n14_climb_of_mod_27 (K : Nat) (h : K % 27 ∈ op114_n14_row3) : op114_n14_climbAt K :=
  ⟨3, by omega, op114_n14_gate_three_of_class K h⟩

/-- **THE CLIMB ON THE ROW-4 CLASSES.**  Every exponent `K ≡ r (mod 81)` with `r` among the fourteen row-4 classes owns
a Happy Gate at row 4.  LABEL: NEW (gate_four_of_class). -/
theorem op114_n14_climb_of_mod_81 (K : Nat) (h : K % 81 ∈ op114_n14_row4) : op114_n14_climbAt K :=
  ⟨4, by omega, op114_n14_gate_four_of_class K h⟩

/-- **THE CLIMB ON THE ROW-5 CLASSES.**  Every exponent `K ≡ r (mod 243)` with `r` among the forty row-5 classes owns
a Happy Gate at row 5.  LABEL: NEW (gate_five_of_class). -/
theorem op114_n14_climb_of_mod_243 (K : Nat) (h : K % 243 ∈ op114_n14_row5) : op114_n14_climbAt K :=
  ⟨5, by omega, op114_n14_gate_five_of_class K h⟩

/-- The rows `3..q` of a class modulo `3^p` (`q ≤ p`) are the rows of any representative of the class: a compact form
of `op114_n14_gate_mod_eq` used by the three pins.  LABEL: NEW. -/
theorem op114_n14_quietTo_mod (K r p : Nat) (hrp : r % 3 ^ p = K % 3 ^ p)
    (hq : op114_n14_quietTo K p) : op114_n14_quietTo r p := by
  intro q h3 hp
  intro hg
  refine hq q h3 hp ((op114_n14_gate_mod_eq r K q (by omega) ?_).mp hg)
  have hdvd : 3 ^ q ∣ 3 ^ p := Nat.pow_dvd_pow 3 (by omega)
  have hm := Nat.mod_mod_of_dvd K hdvd
  have hrm := Nat.mod_mod_of_dvd r hdvd
  rw [← hrm, ← hm, hrp]

/-- **THE RESIDUAL PINNED AT LEVEL THREE.**  A power without a gate at row 3 lies in one of the 23 classes mod 27.
LABEL: NEW (uncovered_27_iff × the class law). -/
theorem op114_n14_residual_pin_27 (K : Nat) (hq : op114_n14_quietTo K 3) :
    K % 27 ∈ op114_n14_uncovered_27 := by
  have h27 : 3 ^ 3 = 27 := by decide
  have hmod : (K % 27) % 3 ^ 3 = K % 3 ^ 3 := by
    rw [h27]
    exact Nat.mod_mod_of_dvd K (Nat.dvd_refl 27)
  have hq' : op114_n14_quietTo (K % 27) 3 :=
    op114_n14_quietTo_mod K (K % 27) 3 hmod hq
  exact (op114_n14_uncovered_27_iff (K % 27) (Nat.mod_lt _ (by decide))).mp hq'

/-- **THE RESIDUAL PINNED AT LEVEL FOUR.**  A power without a gate at rows 3..4 lies in one of the 57 classes mod 81.
LABEL: NEW (uncovered_81_iff × the class law). -/
theorem op114_n14_residual_pin_81 (K : Nat) (hq : op114_n14_quietTo K 4) :
    K % 81 ∈ op114_n14_uncovered_81 := by
  have hmod : (K % 81) % 3 ^ 4 = K % 3 ^ 4 := by
    rw [show 3 ^ 4 = 81 from by decide]
    exact Nat.mod_mod_of_dvd K (Nat.dvd_refl 81)
  have hq' : op114_n14_quietTo (K % 81) 4 :=
    op114_n14_quietTo_mod K (K % 81) 4 hmod hq
  exact (op114_n14_uncovered_81_iff (K % 81) (Nat.mod_lt _ (by decide))).mp hq'

/-- **THE RESIDUAL PINNED AT LEVEL FIVE.**  A power `4^K` without a Happy Gate at rows 3..5 lies in one of the 142
classes mod 243 — the climb's true residual at level five.  LABEL: NEW (uncovered_243_iff × the class law). -/
theorem op114_n14_residual_pin_243 (K : Nat) (hq : op114_n14_quietTo K 5) :
    K % 243 ∈ op114_n14_uncovered_243 := by
  have hmod : (K % 243) % 3 ^ 5 = K % 3 ^ 5 := by
    rw [show 3 ^ 5 = 243 from by decide]
    exact Nat.mod_mod_of_dvd K (Nat.dvd_refl 243)
  have hq' : op114_n14_quietTo (K % 243) 5 :=
    op114_n14_quietTo_mod K (K % 243) 5 hmod hq
  exact (op114_n14_uncovered_243_iff (K % 243) (Nat.mod_lt _ (by decide))).mp hq'

/-- Not climb-quiet through row 5 means: a gate at row 3, 4 or 5.  LABEL: NEW. -/
theorem op114_n14_not_quietTo_five (K : Nat) :
    ¬ op114_n14_quietTo K 5 ↔ (op114_n14_gate K 3 ∨ op114_n14_gate K 4 ∨ op114_n14_gate K 5) := by
  rw [op114_n14_quietTo_five]
  constructor
  · intro h
    rcases Classical.em (op114_n14_gate K 3) with h3 | h3
    · exact Or.inl h3
    · rcases Classical.em (op114_n14_gate K 4) with h4 | h4
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr (Classical.byContradiction (fun h5 => h ⟨h3, h4, h5⟩)))
  · intro h hq
    rcases h with h3 | h4 | h5
    · exact hq.1 h3
    · exact hq.2.1 h4
    · exact hq.2.2 h5

/-- **THE CLIMB OUTSIDE THE RESIDUAL.**  Every exponent (a fortiori every `K ≥ 8`) whose class mod 243 is not one of
the 142 residual classes owns a Happy Gate at a row ≥ 3: 101 class representatives certify infinitely many exponents.
LABEL: NEW (contrapositive of the level-five pin). -/
theorem op114_n14_climb_of_not_residual (K : Nat) (h : K % 243 ∉ op114_n14_uncovered_243) :
    op114_n14_climbAt K := by
  rcases Classical.em (op114_n14_quietTo K 5) with hq | hq
  · exact absurd (op114_n14_residual_pin_243 K hq) h
  · rcases (op114_n14_not_quietTo_five K).mp hq with g | g | g
    · exact ⟨3, by omega, g⟩
    · exact ⟨4, by omega, g⟩
    · exact ⟨5, by omega, g⟩

/-- **THE RESIDUAL IS A TREE.**  Every residual class mod 243 sits above a residual class mod 81, and every residual
class mod 81 above a residual class mod 27 (the lower rows of a class are the rows of its parent class).
LABEL: NEW (the pins × the class law; no new computation). -/
theorem op114_n14_residual_tree :
    (∀ r < 243, r ∈ op114_n14_uncovered_243 → r % 81 ∈ op114_n14_uncovered_81) ∧
      (∀ r < 81, r ∈ op114_n14_uncovered_81 → r % 27 ∈ op114_n14_uncovered_27) := by
  constructor
  · intro r hr h
    have hq : op114_n14_quietTo r 5 := (op114_n14_uncovered_243_iff r hr).mpr h
    have hq4 : op114_n14_quietTo r 4 := op114_n14_quietTo_mono r 4 5 hq (by omega)
    exact op114_n14_residual_pin_81 r hq4
  · intro r hr h
    have hq : op114_n14_quietTo r 4 := (op114_n14_uncovered_81_iff r hr).mpr h
    have hq3 : op114_n14_quietTo r 3 := op114_n14_quietTo_mono r 3 4 hq (by omega)
    exact op114_n14_residual_pin_27 r hq3

/-- **THE CLIMB IS ITS RESIDUAL.**  The climb holds iff every `K ≥ 8` that is climb-quiet through row 5 (hence lies in
one of the 142 classes mod 243) owns a gate at a row ≥ 6.  Nothing outside those classes is left to prove.
LABEL: NEW (not_quietTo_five × the floor 3 of the climb). -/
theorem op114_n14_climb_iff_residual :
    four_power_happy_climb ↔
      ∀ K : Nat, 8 ≤ K → op114_n14_quietTo K 5 → op114_n14_climbAt K := by
  constructor
  · intro h K hK _
    exact h K hK
  · intro h K hK
    rcases Classical.em (op114_n14_quietTo K 5) with hq | hq
    · exact h K hK hq
    · rcases (op114_n14_not_quietTo_five K).mp hq with g | g | g
      · exact ⟨3, by omega, g⟩
      · exact ⟨4, by omega, g⟩
      · exact ⟨5, by omega, g⟩

/-- **THE FINITE BASE INSIDE THE CHART.**  N7's kernel-decided interval `[8, 30]` (one exhibited gate row per exponent).
LABEL: RESTATEMENT of N7 `op114_n7_climb_base_8_30` (N7TwoWaveLaw.lean L779). -/
theorem op114_n14_climb_base_8_30 : ∀ K : Nat, 8 ≤ K → K ≤ 30 → op114_n14_climbAt K :=
  op114_n7_climb_base_8_30

/-- The chart pays the TARGET (digit demand) on the row-3 classes: every `K ≡ 14, 18, 19, 25 (mod 27)` has a ternary
digit two, through the repository's own digit witness.  LABEL: NEW (gate_three_of_class × `hasTernaryTwo_of_digit`). -/
theorem op114_n14_target_of_row3 (K : Nat) (h : K % 27 ∈ op114_n14_row3) : hasTernaryTwo (4 ^ K) = true := by
  have hg : op114_n14_gate K 3 := op114_n14_gate_three_of_class K h
  unfold op114_n14_gate HappyCell at hg
  obtain ⟨hd, _⟩ := hg
  unfold digit3 at hd
  exact hasTernaryTwo_of_digit (4 ^ K) 3 hd

/-- The target on every class outside the residual, `K ≥ 8` (the climb contains the digit demand).
LABEL: NEW (climb_of_not_residual × `hasTernaryTwo_of_digit`). -/
theorem op114_n14_target_of_not_residual (K : Nat) (h : K % 243 ∉ op114_n14_uncovered_243) :
    hasTernaryTwo (4 ^ K) = true := by
  obtain ⟨p, hp, hg⟩ := op114_n14_climb_of_not_residual K h
  unfold op114_n14_gate HappyCell at hg
  obtain ⟨hd, _⟩ := hg
  unfold digit3 at hd
  exact hasTernaryTwo_of_digit (4 ^ K) p hd

#print axioms op114_n14_climb_iff
#print axioms op114_n14_c_one
#print axioms op114_n14_head
#print axioms op114_n14_worldtrace_identity
#print axioms op114_n14_lock_iff
#print axioms op114_n14_lock_unfolded
#print axioms op114_n14_witness_factor
#print axioms op114_n14_witness_factor_boss
#print axioms op114_n14_witness_baseline
#print axioms op114_n14_ghost_lock
#print axioms op114_n14_mahler_excludes_lock
#print axioms op114_n14_fracture
#print axioms op114_n14_fracture_ge_two
#print axioms op114_n14_lock_reads_ones
#print axioms op114_n14_gate_breaks_lock
#print axioms op114_n14_lock_no_gate
#print axioms op114_n14_quiet_not_lock
#print axioms op114_n14_pow27
#print axioms op114_n14_power_mod_witness
#print axioms op114_n14_carry_witness_row
#print axioms op114_n14_gate_witness_row_iff
#print axioms op114_n14_gate_witness_row_residue
#print axioms op114_n14_four_pow_period_mod
#print axioms op114_n14_four_pow_mod_class
#print axioms op114_n14_digit_class
#print axioms op114_n14_carry_class
#print axioms op114_n14_gate_class
#print axioms op114_n14_gate_mod_iff
#print axioms op114_n14_gate_mod_eq
#print axioms op114_n14_gate_of_mod
#print axioms op114_n14_quietTo_three
#print axioms op114_n14_quietTo_four
#print axioms op114_n14_quietTo_five
#print axioms op114_n14_quietTo_mono
#print axioms op114_n14_row2_exact
#print axioms op114_n14_gate_row_two_iff
#print axioms op114_n14_all_quiet_to_two
#print axioms op114_n14_row3_exact
#print axioms op114_n14_uncovered_27_iff
#print axioms op114_n14_row4_exact
#print axioms op114_n14_row4_new_exact
#print axioms op114_n14_uncovered_81_iff
#print axioms op114_n14_row5_chunk0
#print axioms op114_n14_row5_chunk1
#print axioms op114_n14_row5_chunk2
#print axioms op114_n14_row5_exact
#print axioms op114_n14_row5_new_exact
#print axioms op114_n14_uncovered_243_chunk0
#print axioms op114_n14_uncovered_243_chunk1
#print axioms op114_n14_uncovered_243_chunk2
#print axioms op114_n14_uncovered_243_iff
#print axioms op114_n14_residual_size_27
#print axioms op114_n14_residual_size_81
#print axioms op114_n14_residual_size_243_chunks
#print axioms op114_n14_residual_size_243
#print axioms op114_n14_chart_sizes
#print axioms op114_n14_row5_size
#print axioms op114_n14_row5_new_size
#print axioms op114_n14_residual_thins
#print axioms op114_n14_gate_three_of_class
#print axioms op114_n14_gate_four_of_class
#print axioms op114_n14_gate_five_of_class
#print axioms op114_n14_climb_of_mod_27
#print axioms op114_n14_climb_of_mod_81
#print axioms op114_n14_climb_of_mod_243
#print axioms op114_n14_quietTo_mod
#print axioms op114_n14_residual_pin_27
#print axioms op114_n14_residual_pin_81
#print axioms op114_n14_residual_pin_243
#print axioms op114_n14_climb_of_not_residual
#print axioms op114_n14_residual_tree
#print axioms op114_n14_not_quietTo_five
#print axioms op114_n14_climb_iff_residual
#print axioms op114_n14_climb_base_8_30
#print axioms op114_n14_target_of_row3
#print axioms op114_n14_target_of_not_residual
