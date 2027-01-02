/-
O1OmniverseLaw.lean — BOSS'S UNIVERSE, THE OMNIVERSE AND THE COSMOLOGICAL WAVE AS TYPED OBJECTS, AND THE
CAMPAIGN'S STATEMENT IN THEM (Operation 114, wave 20, seat O1).

Boss's vocabulary, verbatim.
  UNIVERSE — GST_V2_BASE6_BRIDGE_UNIVERSE_AND_TRUE_K1_RESIDUAL.md §1: "The fundamental GST bridge cell is a
  6-state x2/base-3 cell."  "`a ∈ {0,1}` be the incoming binary carry; `d ∈ {0,1,2}` be the input ternary digit;
  `e ∈ {0,1,2}` be the output ternary digit; `a' ∈ {0,1}` be the next binary carry.  The exact cell equation is
  `a + 2*d = e + 3*a'`.  There are exactly `2*3 = 6` possible input states `(a,d)`."  "Define the microscopic
  bridge mass `m = a + 2*d ∈ {0,...,5}`.  The opposite reading is `(a',e)`, with `m = e + 3*a'`.  Thus one state
  has two exact mixed-radix decompositions, a `2×3` reading and a `3×2` reading.  This is the elementary
  2-world/3-world bridge cell."  GST_V2_HANDWRITTEN_SEED_RECONSTRUCTION_2026-08-17.md:51: "Thus the number `6`
  is the exact cardinality of one binary-carry / ternary-digit bridge universe."  §2 of the base-6 document:
  "Multiplication by four is two bridge layers."  "The ordinary GST carry is exactly `C = 2*a + b`."  "The three
  GST spaces become: `NULL = 00`; `ALT− = 01 or 10`; `GST+ = 11`."  "Therefore a digit-two vertex is Happy
  exactly when its two bridge bits agree: `d_p=2 and a_p=b_p`.  It is bad at a digit-two vertex exactly when
  `d_p=2 and a_p≠b_p`."  §3: "every equal-index diagonal `n+p=S` in the full 2/3 bridge graph is literally a
  base-6 expansion of the single power `2^(S+1)`"; "horizontal movement changes the binary exponent; vertical
  movement changes ternary depth".  Depth: GST_V2_HANDWRITTEN_EQUATION_EXPERIMENT_2026-08-17.md §6: "At depth
  `k`, the six-state bridge is replaced by the full `6^k` mixed-radix universe", "`Universe(T,K) :=
  Product_{t=0..T} Product_{k=1..K} G_(t,k)`", "`6^k` = exact mixed binary/ternary state-space cardinality";
  SEED_RECONSTRUCTION:414 "Each pole `X=6^k` labels one exact finite mixed binary/ternary origin universe",
  :444 "6^k sum -> nested mixed binary/ternary origin universes".  The x2 event masses and the x4 gate pairs:
  SEED_RECONSTRUCTION:45-49 (`m=2 : CREATE`, `m=4 : DESTROY`, `m=5 : SURVIVE`),
  GST_V2_DISCOVERY_INDEX_CONTINUATION_2026-08-17.md §11 (the x4 gate pairs `(4,2)`, `(5,5)`).
  OMNIVERSE — Boss's term.  It occurs in NO document and NO Lean source of the clone (a grep over every `*.md`
  and `*.lean` finds nothing); Boss gives no definition.  It is built here in his style as ALL WORLDS AT ONCE:
  his own `Universe(T,K)` product at every time and every depth (§1), and his residual charts — the worlds of
  the campaign — with their two sheets (§2).
  COSMOLOGICAL WAVES — HFTAIL_HANDOFF.md L16: "GST graph, causality, cardinal arithmetic, seven axes,
  GST+/ALT−/NULL and cosmological waves are part of the proposed geometry."  L17: "Use the cardinality/wave/
  cosmology constructions".  Boss gives no definition; the wave is built here in his style from his own wave
  primitives: the x2 bridge wave through the omniverse (§1) and the Ω∞ wave recurrence of a chart (§2,
  P37:506-512 "paradox space + mirror alternative space + Ω∞ wave recurrence → active mirror-fixed
  intersection").
  Boss's caveat (HH:16) stands: "Do not advertise the unified space as a finished formal construction."

WHAT THIS FILE IS.  Every definition is one of Boss's concepts built over the repository's own types (`Nat`,
`GSTOmegaEvent`, `GSTOmegaState`, `gstCarry`/`gstDigit`, `my26Carry2`, `pbRowEvent`, `gstOmega`); no axiom.
  §0 THE UNIVERSE `O1Universe` — the 6-state cell; its mass, its two readings, its cell law, its six states
      (the mass is a bijection onto `{0,...,5}`), the x2 event table in masses.
  §0b The universe at depth k — its base-6 address is a bijection onto `{M | M < 6^k}`: "6^k = exact
      mixed binary/ternary state-space cardinality".
  §1 THE OMNIVERSE `O1Omniverse` and THE COSMOLOGICAL WAVE `O1CosmologicalWave` — the realized point of a world
      `R`; what the wave does: the two readings of one cell are the two directions of the wave (the cell law
      `a + 2d = e + 3a'` with `e` the digit of the next time and `a'` the carry of the next depth — the
      conserved bridge mass); the x4 carry is the two-bit word of the two bridge layers; the three spaces are
      the two bits; a SURVIVE cell is exactly a digit two whose two bridge bits agree, exactly a gate pair
      `(4,2)` or `(5,5)` of the wave, and it hands its digit two to the next two times; the mass along the wave
      is a base-6 digit of a power of two (the diagonal law).
  §2 THE OMNIVERSE OF CHARTS `O1Chart` — the residual picture's worlds with their two sheets and their Ω∞ wave
      `O1Chart.omegaWave`: the sheet decomposition (P35:254-256), the universal equation, the conservation
      (Paradox energy, bridge residue, cascade depth; the descent divides), the wave's SURVIVE cells (parent
      sheet cells at index `k+j`, gate polynomial zero, active mirror-fixed, gate pairs), the complete-bad wave.
  §3 THE CAMPAIGN IN THE OMNIVERSE — residual termination (`GSTResidualOmegaTermination`, ErdosTernary2.lean
      L7058) IS the closing statement of the omniverse, in four readings (cells, waves, mirror, gate pairs),
      and implies the target (T0).
LABELS: every theorem carries a LABEL line — NEW, or RESTATEMENT (of which repository theorem).  Every theorem
is proved.  The target (every `4^K`, `K ≥ 5`, carries a ternary digit 2) is NOT proved: §3 states residual
termination in the vocabulary of the omniverse and proves the readings EQUIVALENT to it (nothing more).

Repository mathematics only: ErdosTernary2.lean, GSTCanonicalSevenAxisBridge (digit3, carry4), and the law
files of gst-new MY26RegenerationLaw (the x2 carry and the carry bridge), MY22MicroBridgeLaw (the x2 event
masses, the phase cells), PBDivisionBTransformationLaw (the physical cell and row event), N2SurviveCellLaw
(the SURVIVE-cell law, the Ω orbit at general cut, the closing statement), T0TargetLaw.
Tactics: exact, intro, apply, refine, obtain, rintro, rcases, induction, by_cases, constructor, show, rw, unfold,
simp only (core rewriting lemmas), omega, decide on closed numerals.  No sorry / admit / axiom / native_decide / set_option.  No Mathlib
tactic.
-/
import ErdosTernary2
import MY26RegenerationLaw
import MY22MicroBridgeLaw
import PBDivisionBTransformationLaw
import N2SurviveCellLaw
import T0TargetLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

-- ============================================================================
-- §0  THE UNIVERSE: Boss's 6-state binary-carry / ternary-digit bridge cell
-- ============================================================================

/-- **THE UNIVERSE** (base-6 document §1): the binary-carry / ternary-digit bridge cell — the incoming binary
carry `a ∈ {0,1}`, the input ternary digit `d ∈ {0,1,2}`.  "There are exactly `2*3 = 6` possible input states
`(a,d)`"; "Thus the number `6` is the exact cardinality of one binary-carry / ternary-digit bridge universe". -/
structure O1Universe where
  /-- the incoming binary carry `a ∈ {0,1}` -/
  a : Nat
  /-- the input ternary digit `d ∈ {0,1,2}` -/
  d : Nat
  ha : a < 2
  hd : d < 3

/-- "Define the microscopic bridge mass `m = a + 2*d ∈ {0,...,5}`." (the `2×3` reading). -/
def O1Universe.mass (u : O1Universe) : Nat := u.a + 2 * u.d

/-- The output ternary digit `e` of the x2 cell law `a + 2*d = e + 3*a'`. -/
def O1Universe.outDigit (u : O1Universe) : Nat := (u.a + 2 * u.d) % 3

/-- The next binary carry `a'` of the x2 cell law `a + 2*d = e + 3*a'`. -/
def O1Universe.nextCarry (u : O1Universe) : Nat := (u.a + 2 * u.d) / 3

/-- The `2×3` reading of a mass below six: the universe state `a = m % 2`, `d = m / 2`. -/
def O1Universe.ofMass (m : Nat) (hm : m < 6) : O1Universe where
  a := m % 2
  d := m / 2
  ha := Nat.mod_lt m (by decide)
  hd := by omega

/-- LABEL: NEW.  Two universe states with the same carry and the same digit are the same state. -/
theorem op114_o1_ext (x y : O1Universe) (hx : x.a = y.a) (hy : x.d = y.d) : x = y := by
  obtain ⟨a, d, ha, hd⟩ := x
  obtain ⟨a', d', ha', hd'⟩ := y
  simp only [O1Universe.mk.injEq]
  exact ⟨hx, hy⟩

/-- LABEL: NEW (arithmetic of the definition).  The mass of a universe state is below six. -/
theorem op114_o1_mass_lt_six (u : O1Universe) : u.mass < 6 := by
  obtain ⟨a, d, ha, hd⟩ := u
  show a + 2 * d < 6
  omega

/-- LABEL: NEW.  The `2×3` reading recovers the mass. -/
theorem op114_o1_ofMass_mass (m : Nat) (hm : m < 6) : (O1Universe.ofMass m hm).mass = m := by
  have h1 : (O1Universe.ofMass m hm).a = m % 2 := rfl
  have h2 : (O1Universe.ofMass m hm).d = m / 2 := rfl
  unfold O1Universe.mass
  rw [h1, h2]
  have h := Nat.mod_add_div m 2
  omega

/-- LABEL: NEW ("There are exactly `2*3 = 6` possible input states `(a,d)`"): the mass separates states. -/
theorem op114_o1_mass_injective (u v : O1Universe) (h : u.mass = v.mass) : u = v := by
  obtain ⟨a, d, ha, hd⟩ := u
  obtain ⟨a', d', ha', hd'⟩ := v
  simp only [O1Universe.mass] at h
  have h1 : a = a' := by omega
  have h2 : d = d' := by omega
  subst a'
  subst d'
  rfl

/-- LABEL: NEW.  The carry is read off the mass by parity. -/
theorem op114_o1_a_eq_mass_mod (u : O1Universe) : u.a = u.mass % 2 := by
  obtain ⟨a, d, ha, hd⟩ := u
  show a = (a + 2 * d) % 2
  omega

/-- LABEL: NEW.  The digit is read off the mass by halving. -/
theorem op114_o1_d_eq_mass_div (u : O1Universe) : u.d = u.mass / 2 := by
  obtain ⟨a, d, ha, hd⟩ := u
  show d = (a + 2 * d) / 2
  omega

/-- LABEL: NEW.  Every mass below six is the mass of exactly one state: the `2×3` reading is a bijection onto
`{0,...,5}` — "the exact cardinality of one binary-carry / ternary-digit bridge universe" is six. -/
theorem op114_o1_ofMass_self (u : O1Universe) (hm : u.mass < 6) : O1Universe.ofMass u.mass hm = u := by
  apply op114_o1_ext
  · show u.mass % 2 = u.a
    exact (op114_o1_a_eq_mass_mod u).symm
  · show u.mass / 2 = u.d
    exact (op114_o1_d_eq_mass_div u).symm

/-- **THE x2 CELL LAW** "The exact cell equation is `a + 2*d = e + 3*a'`." (base-6 document §1).
LABEL: NEW (arithmetic of the definition). -/
theorem op114_o1_cell_law (u : O1Universe) : u.a + 2 * u.d = u.outDigit + 3 * u.nextCarry := by
  unfold O1Universe.outDigit O1Universe.nextCarry
  exact (Nat.mod_add_div (u.a + 2 * u.d) 3).symm

/-- LABEL: NEW.  The next binary carry is a binary carry. -/
theorem op114_o1_nextCarry_lt_two (u : O1Universe) : u.nextCarry < 2 := by
  obtain ⟨a, d, ha, hd⟩ := u
  show (a + 2 * d) / 3 < 2
  omega

/-- LABEL: NEW.  The output ternary digit is a ternary digit. -/
theorem op114_o1_outDigit_lt_three (u : O1Universe) : u.outDigit < 3 := Nat.mod_lt _ (by decide)

/-- "The opposite reading is `(a',e)`, with `m = e + 3*a'`.  Thus one state has two exact mixed-radix
decompositions, a `2×3` reading and a `3×2` reading."  LABEL: NEW (the cell law in mass form). -/
theorem op114_o1_two_readings (u : O1Universe) : u.mass = u.outDigit + 3 * u.nextCarry := by
  unfold O1Universe.mass
  exact op114_o1_cell_law u

/-- The x2 event of a universe state: Boss's event classifier on its input digit and output digit. -/
def O1Universe.event (u : O1Universe) : GSTOmegaEvent := my22Classify u.d u.outDigit

/-- LABEL: RESTATEMENT of MY22 `my22_event_of_mass_classify` (the event of the x2 cell is the event of its mass). -/
theorem op114_o1_event_eq_mass_event (u : O1Universe) : O1Universe.event u = my22EventOfMass u.mass := by
  obtain ⟨a, d, ha, hd⟩ := u
  show my22Classify d ((a + 2 * d) % 3) = my22EventOfMass (a + 2 * d)
  exact (my22_event_of_mass_classify a d ha hd).symm

/-- LABEL: NEW ("`m=5 : SURVIVE (d = 2, e = 2)`", SEED_RECONSTRUCTION:49). -/
theorem op114_o1_event_survive_iff (u : O1Universe) : O1Universe.event u = GSTOmegaEvent.survive ↔ u.mass = 5 := by
  obtain ⟨a, d, ha, hd⟩ := u
  show my22Classify d ((a + 2 * d) % 3) = GSTOmegaEvent.survive ↔ a + 2 * d = 5
  rw [my22_classify_survive_iff]
  omega

/-- LABEL: NEW ("`m=2 : CREATE (d != 2, e = 2)`", SEED_RECONSTRUCTION:47). -/
theorem op114_o1_event_create_iff (u : O1Universe) : O1Universe.event u = GSTOmegaEvent.create ↔ u.mass = 2 := by
  obtain ⟨a, d, ha, hd⟩ := u
  show my22Classify d ((a + 2 * d) % 3) = GSTOmegaEvent.create ↔ a + 2 * d = 2
  rw [my22_classify_create_iff]
  omega

/-- LABEL: NEW ("`m=4 : DESTROY (d = 2, e != 2)`", SEED_RECONSTRUCTION:48). -/
theorem op114_o1_event_destroy_iff (u : O1Universe) : O1Universe.event u = GSTOmegaEvent.destroy ↔ u.mass = 4 := by
  obtain ⟨a, d, ha, hd⟩ := u
  show my22Classify d ((a + 2 * d) % 3) = GSTOmegaEvent.destroy ↔ a + 2 * d = 4
  rw [my22_classify_destroy_iff]
  omega

/-- LABEL: NEW (the other three masses are NEITHER). -/
theorem op114_o1_event_neither_iff (u : O1Universe) :
    O1Universe.event u = GSTOmegaEvent.neither ↔ u.mass = 0 ∨ u.mass = 1 ∨ u.mass = 3 := by
  obtain ⟨a, d, ha, hd⟩ := u
  show my22Classify d ((a + 2 * d) % 3) = GSTOmegaEvent.neither ↔
    a + 2 * d = 0 ∨ a + 2 * d = 1 ∨ a + 2 * d = 3
  rw [my22_classify_neither_iff]
  omega

-- ============================================================================
-- §0b  The universe at depth k: the 6^k mixed-radix universe and its base-6 address
-- ============================================================================

/-- "At depth `k`, the six-state bridge is replaced by the full `6^k` mixed-radix universe."  A depth-`k` state
is a list of `k` bridge cells, one per row. -/
def O1Universe.depth (k : Nat) : Type := { cells : List O1Universe // cells.length = k }

/-- The base-6 address of a depth-`k` state: the digit at row `i` is the mass of the cell at row `i` ("the
diagonal combines them into a base-6 digit coordinate", base-6 document §3). -/
def O1Universe.address : List O1Universe → Nat
  | [] => 0
  | u :: l => u.mass + 6 * O1Universe.address l

/-- The decoding of an address below `6^k`: row `i` carries the cell of mass `(M / 6^i) % 6`. -/
def O1Universe.decode : Nat → Nat → List O1Universe
  | 0, _ => []
  | k + 1, M => O1Universe.ofMass (M % 6) (Nat.mod_lt M (by decide)) :: O1Universe.decode k (M / 6)

/-- LABEL: NEW (arithmetic of the definition). -/
theorem op114_o1_decode_length (k M : Nat) : (O1Universe.decode k M).length = k := by
  induction k generalizing M with
  | zero => rfl
  | succ k ih => simp only [O1Universe.decode, List.length_cons, ih]

/-- LABEL: NEW ("`6^k` = exact mixed binary/ternary state-space cardinality", bound).  The address of a depth-`k`
state is below `6^k`. -/
theorem op114_o1_address_lt (l : List O1Universe) : O1Universe.address l < 6 ^ l.length := by
  induction l with
  | nil => exact Nat.pow_pos (by decide)
  | cons u l ih =>
      simp only [O1Universe.address, List.length_cons, Nat.pow_succ]
      have hm := op114_o1_mass_lt_six u
      have hp : 0 < 6 ^ l.length := Nat.pow_pos (by decide)
      omega

/-- LABEL: NEW ("`6^k` = exact mixed binary/ternary state-space cardinality", surjectivity).  Every address
below `6^k` is the address of a depth-`k` state. -/
theorem op114_o1_address_decode (k : Nat) : ∀ M < 6 ^ k, O1Universe.address (O1Universe.decode k M) = M := by
  induction k with
  | zero =>
      intro M hM
      rw [Nat.pow_zero] at hM
      have h0 : M = 0 := by omega
      subst M
      rfl
  | succ k ih =>
      intro M hM
      simp only [O1Universe.decode, O1Universe.address, Nat.pow_succ] at hM ⊢
      have hdiv : M / 6 < 6 ^ k := by omega
      have hm : M % 6 < 6 := Nat.mod_lt M (by decide)
      rw [op114_o1_ofMass_mass _ hm, ih _ hdiv]
      have h := Nat.mod_add_div M 6
      omega

/-- LABEL: NEW ("`6^k` = exact mixed binary/ternary state-space cardinality", injectivity).  A depth-`k` state is
recovered from its address. -/
theorem op114_o1_decode_address (l : List O1Universe) :
    O1Universe.decode l.length (O1Universe.address l) = l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
      have hm := op114_o1_mass_lt_six u
      have hm6 : (u.mass + 6 * O1Universe.address l) % 6 = u.mass := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
      have hd6 : (u.mass + 6 * O1Universe.address l) / 6 = O1Universe.address l := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 6), Nat.div_eq_of_lt hm, Nat.zero_add]
      show O1Universe.ofMass ((u.mass + 6 * O1Universe.address l) % 6) (Nat.mod_lt _ (by decide)) ::
          O1Universe.decode l.length ((u.mass + 6 * O1Universe.address l) / 6) = u :: l
      have hhead : O1Universe.ofMass ((u.mass + 6 * O1Universe.address l) % 6) (Nat.mod_lt _ (by decide)) = u := by
        apply op114_o1_ext
        · show ((u.mass + 6 * O1Universe.address l) % 6) % 2 = u.a
          rw [hm6]
          exact (op114_o1_a_eq_mass_mod u).symm
        · show ((u.mass + 6 * O1Universe.address l) % 6) / 2 = u.d
          rw [hm6]
          exact (op114_o1_d_eq_mass_div u).symm
      rw [hd6, hhead, ih]

/-- **THE DEPTH-`k` UNIVERSE HAS EXACTLY `6^k` STATES.**  The address is a bijection between the depth-`k`
states and the addresses below `6^k`: "At depth `k`, the six-state bridge is replaced by the full `6^k`
mixed-radix universe."  LABEL: NEW (composed from the three theorems above). -/
theorem op114_o1_depth_cardinality (k : Nat) :
    (∀ l : List O1Universe, l.length = k → O1Universe.address l < 6 ^ k) ∧
    (∀ l l' : List O1Universe, l.length = k → l'.length = k →
      O1Universe.address l = O1Universe.address l' → l = l') ∧
    (∀ M < 6 ^ k, ∃ l : List O1Universe, l.length = k ∧ O1Universe.address l = M) := by
  refine ⟨fun l hl => ?_, fun l l' hl hl' haddr => ?_, fun M hM => ?_⟩
  · rw [← hl]
    exact op114_o1_address_lt l
  · have h : O1Universe.decode l.length (O1Universe.address l)
        = O1Universe.decode l'.length (O1Universe.address l') := by rw [haddr, hl, hl']
    rw [op114_o1_decode_address, op114_o1_decode_address] at h
    exact h
  · exact ⟨O1Universe.decode k M, op114_o1_decode_length k M, op114_o1_address_decode k M hM⟩

-- ============================================================================
-- §1  THE OMNIVERSE and THE COSMOLOGICAL WAVE
-- ============================================================================

/-- **THE OMNIVERSE** — Boss's `Universe(T,K) := Product_{t=0..T} Product_{k=1..K} G_(t,k)` at every time `t`
and every depth `k`: a point of the omniverse assigns a universe cell to every time and every depth.  (Boss's
term; the definition is his product construction without the truncation.) -/
def O1Omniverse : Type := (t k : Nat) → O1Universe

/-- The point of the omniverse realized by the world `R`: at time `t` the world is `2^t * R` (the x2 bridge wave
has run `t` steps), and its cell at depth `p` is the incoming x2 carry and the ternary digit of that world. -/
def O1Omniverse.ofWorld (R : Nat) : O1Omniverse :=
  fun t p => ⟨my26Carry2 (2 ^ t * R) p, digit3 (2 ^ t * R) p, my26_carry2_lt_two _ _, Nat.mod_lt _ (by decide)⟩

/-- **THE COSMOLOGICAL WAVE** — the wave through the omniverse: the `n`-th wave moves every cell `n` steps
forward in time ("horizontal movement changes the binary exponent; vertical movement changes ternary depth",
base-6 document §3).  Its orbit through a point is `n ↦ O1CosmologicalWave P n`. -/
def O1CosmologicalWave (P : O1Omniverse) (n : Nat) : O1Omniverse := fun t k => P (t + n) k

/-- LABEL: NEW (arithmetic of the definition).  The zeroth wave is the point itself. -/
theorem op114_o1_wave_zero (P : O1Omniverse) (t k : Nat) : O1CosmologicalWave P 0 t k = P t k := rfl

/-- LABEL: NEW (arithmetic of the definition).  Waves compose additively in time. -/
theorem op114_o1_wave_add (P : O1Omniverse) (m n t k : Nat) :
    O1CosmologicalWave (O1CosmologicalWave P m) n t k = O1CosmologicalWave P (m + n) t k := by
  show P (t + n + m) k = P (t + (m + n)) k
  rw [Nat.add_assoc, Nat.add_comm n m]

/-- **THE WAVE MOVES EVERY WORLD TO ITS SUCCESSOR WORLD.**  The `n`-th cosmological wave of the realized point
of `R` is the realized point of the world `2^n * R`.  LABEL: NEW. -/
theorem op114_o1_wave_of_world (R n t k : Nat) :
    O1CosmologicalWave (O1Omniverse.ofWorld R) n t k = O1Omniverse.ofWorld (2 ^ n * R) t k := by
  have h : 2 ^ (t + n) * R = 2 ^ t * (2 ^ n * R) := by
    rw [Nat.pow_add]
    simp only [Nat.mul_assoc]
  apply op114_o1_ext
  · show my26Carry2 (2 ^ (t + n) * R) k = my26Carry2 (2 ^ t * (2 ^ n * R)) k
    rw [h]
  · show digit3 (2 ^ (t + n) * R) k = digit3 (2 ^ t * (2 ^ n * R)) k
    rw [h]

/-- LABEL: NEW (definitional).  The realized cell at time `t`, depth `p` of the world `R`. -/
theorem op114_o1_ofWorld_cell (R t p : Nat) :
    (O1Omniverse.ofWorld R t p).a = my26Carry2 (2 ^ t * R) p ∧
      (O1Omniverse.ofWorld R t p).d = digit3 (2 ^ t * R) p :=
  ⟨rfl, rfl⟩

/-- LABEL: NEW (the realized cell at time zero is the cell of the world itself). -/
theorem op114_o1_ofWorld_zero (R p : Nat) :
    (O1Omniverse.ofWorld R 0 p).a = my26Carry2 R p ∧ (O1Omniverse.ofWorld R 0 p).d = digit3 R p := by
  constructor
  · show my26Carry2 (2 ^ 0 * R) p = _
    rw [Nat.pow_zero, Nat.one_mul]
  · show digit3 (2 ^ 0 * R) p = _
    rw [Nat.pow_zero, Nat.one_mul]

/-- LABEL: NEW (the realized cell at time one is the cell of the world `2 * R`). -/
theorem op114_o1_ofWorld_one (R p : Nat) :
    (O1Omniverse.ofWorld R 1 p).a = my26Carry2 (2 * R) p ∧ (O1Omniverse.ofWorld R 1 p).d = digit3 (2 * R) p := by
  constructor
  · show my26Carry2 (2 ^ 1 * R) p = _
    rw [Nat.pow_one]
  · show digit3 (2 ^ 1 * R) p = _
    rw [Nat.pow_one]

/-- LABEL: NEW (the realized cell at time two is the cell of the world `4 * R`). -/
theorem op114_o1_ofWorld_two (R p : Nat) : (O1Omniverse.ofWorld R 2 p).d = digit3 (4 * R) p := by
  show digit3 (2 ^ 2 * R) p = _
  rw [show (2 : Nat) ^ 2 = 4 by decide]

/-- **THE HORIZONTAL LAW OF THE WAVE.**  The output digit of the cell at time `t` is the input digit of the cell
at time `t+1`: the x2 bridge wave hands its output digit forward in time.
LABEL: RESTATEMENT of `gst_wide_output_digit_exactS` (ErdosTernary2.lean L12939) at multiplier two. -/
theorem op114_o1_wave_horizontal (R t p : Nat) :
    (O1Omniverse.ofWorld R (t + 1) p).d = (O1Omniverse.ofWorld R t p).outDigit := by
  have hpow : 2 ^ (t + 1) * R = 2 * (2 ^ t * R) := by
    rw [Nat.pow_succ]
    ac_rfl
  have h : digit3 (2 * (2 ^ t * R)) p = (my26Carry2 (2 ^ t * R) p + 2 * digit3 (2 ^ t * R) p) % 3 :=
    gst_wide_output_digit_exactS 2 (2 ^ t * R) p
  show digit3 (2 ^ (t + 1) * R) p = (my26Carry2 (2 ^ t * R) p + 2 * digit3 (2 ^ t * R) p) % 3
  rw [hpow]
  exact h

/-- **THE VERTICAL LAW OF THE WAVE.**  The next carry of the cell at depth `p` is the incoming carry of the
cell at depth `p+1`: the x2 bridge wave hands its carry down the rows.
LABEL: RESTATEMENT of `gst_wide_carry_forward_exactS` (ErdosTernary2.lean L12903) at multiplier two. -/
theorem op114_o1_wave_vertical (R t p : Nat) :
    (O1Omniverse.ofWorld R t (p + 1)).a = (O1Omniverse.ofWorld R t p).nextCarry :=
  gst_wide_carry_forward_exactS 2 (2 ^ t * R) p

/-- **THE CONSERVATION LAW OF THE COSMOLOGICAL WAVE.**  On the realized omniverse the x2 cell law
`a + 2*d = e + 3*a'` reads: the bridge mass of a cell is carried, without loss, into the digit `e` of the next
time and the carry `a'` of the next depth — "one state has two exact mixed-radix decompositions, a `2×3`
reading and a `3×2` reading".  LABEL: NEW (horizontal law + vertical law + the cell law). -/
theorem op114_o1_wave_cell_law (R t p : Nat) :
    (O1Omniverse.ofWorld R t p).a + 2 * (O1Omniverse.ofWorld R t p).d =
      (O1Omniverse.ofWorld R (t + 1) p).d + 3 * (O1Omniverse.ofWorld R t (p + 1)).a := by
  rw [op114_o1_wave_horizontal, op114_o1_wave_vertical]
  exact op114_o1_cell_law _

/-- **THE x4 CARRY IS THE TWO-BIT WORD OF THE TWO BRIDGE LAYERS.**  "The ordinary GST carry is exactly
`C = 2*a + b`" with `a` the x2 carry at time zero and `b` the x2 carry at time one.
LABEL: RESTATEMENT of MY26 `my26_carry2_double`. -/
theorem op114_o1_carry4_two_bits (R p : Nat) :
    carry4 R p = 2 * (O1Omniverse.ofWorld R 0 p).a + (O1Omniverse.ofWorld R 1 p).a := by
  have h := my26_carry2_double R p
  show carry4 R p = 2 * my26Carry2 (2 ^ 0 * R) p + my26Carry2 (2 ^ 1 * R) p
  rw [Nat.pow_zero, Nat.one_mul, Nat.pow_one]
  omega

/-- LABEL: NEW.  Both bridge bits are binary. -/
theorem op114_o1_bits_lt_two (R p : Nat) :
    (O1Omniverse.ofWorld R 0 p).a < 2 ∧ (O1Omniverse.ofWorld R 1 p).a < 2 :=
  ⟨my26_carry2_lt_two _ _, my26_carry2_lt_two _ _⟩

/-- LABEL: RESTATEMENT of `gstSpaceAt_of_carry_zero` and the classifier `gstSpaceAt` (ErdosTernary2.lean L4845). -/
theorem op114_o1_space_null_iff (R p : Nat) : gstSpaceAt R p = GSTSpace.null ↔ gstCarry R p = 0 := by
  constructor
  · intro h
    unfold gstSpaceAt at h
    by_cases h0 : gstCarry R p = 0
    · exact h0
    · rw [if_neg h0] at h
      by_cases h3 : gstCarry R p = 3
      · rw [if_pos h3] at h
        exact absurd h (by decide)
      · rw [if_neg h3] at h
        exact absurd h (by decide)
  · intro h
    exact gstSpaceAt_of_carry_zero R p h

/-- LABEL: RESTATEMENT of `gstSpaceAt_of_carry_three` and the classifier `gstSpaceAt`. -/
theorem op114_o1_space_plus_iff (R p : Nat) : gstSpaceAt R p = GSTSpace.gstPlus ↔ gstCarry R p = 3 := by
  constructor
  · intro h
    unfold gstSpaceAt at h
    by_cases h0 : gstCarry R p = 0
    · rw [if_pos h0] at h
      exact absurd h (by decide)
    · rw [if_neg h0] at h
      by_cases h3 : gstCarry R p = 3
      · exact h3
      · rw [if_neg h3] at h
        exact absurd h (by decide)
  · intro h
    exact gstSpaceAt_of_carry_three R p h

/-- LABEL: RESTATEMENT of `gstSpaceAt_of_carry_one_or_two` and the classifier `gstSpaceAt`. -/
theorem op114_o1_space_alt_iff (R p : Nat) :
    gstSpaceAt R p = GSTSpace.altMinus ↔ gstCarry R p = 1 ∨ gstCarry R p = 2 := by
  constructor
  · intro h
    unfold gstSpaceAt at h
    by_cases h0 : gstCarry R p = 0
    · rw [if_pos h0] at h
      exact absurd h (by decide)
    · rw [if_neg h0] at h
      by_cases h3 : gstCarry R p = 3
      · rw [if_pos h3] at h
        exact absurd h (by decide)
      · rw [if_neg h3] at h
        have hc : gstCarry R p < 4 := gst_carryS_lt_four_allS R p
        omega
  · intro h
    exact gstSpaceAt_of_carry_one_or_two R p h

/-- **THE SPACES ARE THE TWO BITS.**  "The three GST spaces become: `NULL = 00`; `ALT− = 01 or 10`;
`GST+ = 11`."  LABEL: NEW (the two-bit carry + the space lemmas). -/
theorem op114_o1_space_of_bits (R p : Nat) :
    (gstSpaceAt R p = GSTSpace.null ↔
      (O1Omniverse.ofWorld R 0 p).a = 0 ∧ (O1Omniverse.ofWorld R 1 p).a = 0) ∧
    (gstSpaceAt R p = GSTSpace.gstPlus ↔
      (O1Omniverse.ofWorld R 0 p).a = 1 ∧ (O1Omniverse.ofWorld R 1 p).a = 1) ∧
    (gstSpaceAt R p = GSTSpace.altMinus ↔
      (O1Omniverse.ofWorld R 0 p).a ≠ (O1Omniverse.ofWorld R 1 p).a) := by
  have hb := op114_o1_bits_lt_two R p
  have hC : gstCarry R p = 2 * (O1Omniverse.ofWorld R 0 p).a + (O1Omniverse.ofWorld R 1 p).a :=
    op114_o1_carry4_two_bits R p
  refine ⟨?_, ?_, ?_⟩
  · rw [op114_o1_space_null_iff]
    constructor
    · intro h
      rw [hC] at h
      omega
    · intro h
      rw [hC]
      omega
  · rw [op114_o1_space_plus_iff]
    constructor
    · intro h
      rw [hC] at h
      omega
    · intro h
      rw [hC]
      omega
  · rw [op114_o1_space_alt_iff]
    constructor
    · rintro (h1 | h2)
      · rw [hC] at h1
        omega
      · rw [hC] at h2
        omega
    · intro h
      rw [hC]
      omega

/-- The two phases of the x4 cell `(carry4 R p, digit3 R p)` on the realized omniverse are the events of the
cells at time zero and time one.  LABEL: NEW (MY22 `my22_phase_one_carry` / `my22_phase_two_carry` + §0). -/
theorem op114_o1_phase_events (R p : Nat) :
    my22CellEvent1 (carry4 R p) (digit3 R p) = (O1Omniverse.ofWorld R 0 p).event ∧
      my22CellEvent2 (carry4 R p) (digit3 R p) = (O1Omniverse.ofWorld R 1 p).event := by
  have hpc : my26Carry2 R p = carry4 R p / 2 := my22_phase_one_carry R p
  have hpt : my26Carry2 (2 * R) p = carry4 R p % 2 := my22_phase_two_carry R p
  have he1 : (O1Omniverse.ofWorld R 1 p).d = (carry4 R p / 2 + 2 * digit3 R p) % 3 := by
    have h := op114_o1_wave_horizontal R 0 p
    unfold O1Universe.outDigit at h
    rw [(op114_o1_ofWorld_zero R p).1, (op114_o1_ofWorld_zero R p).2] at h
    rw [hpc] at h
    have h' : (O1Omniverse.ofWorld R 1 p).d = (carry4 R p / 2 + 2 * digit3 R p) % 3 := h
    exact h'
  constructor
  · unfold my22CellEvent1
    rw [op114_o1_event_eq_mass_event]
    unfold O1Universe.mass
    rw [(op114_o1_ofWorld_zero R p).1, (op114_o1_ofWorld_zero R p).2, hpc]
  · unfold my22CellEvent2
    rw [op114_o1_event_eq_mass_event]
    unfold O1Universe.mass
    rw [(op114_o1_ofWorld_one R p).1, he1, hpt]

/-- **A SURVIVE CELL IS A DIGIT TWO WHOSE TWO BRIDGE BITS AGREE.**  "Therefore a digit-two vertex is Happy
exactly when its two bridge bits agree: `d_p=2 and a_p=b_p`."  LABEL: NEW (N2 `op114_n2_survive_row_iff` +
the two-bit carry). -/
theorem op114_o1_survive_iff_bits_agree (R p : Nat) :
    pbRowEvent R p = GSTOmegaEvent.survive ↔
      digit3 R p = 2 ∧ (O1Omniverse.ofWorld R 0 p).a = (O1Omniverse.ofWorld R 1 p).a := by
  rw [op114_n2_survive_row_iff]
  have hb := op114_o1_bits_lt_two R p
  have hC : gstCarry R p = 2 * (O1Omniverse.ofWorld R 0 p).a + (O1Omniverse.ofWorld R 1 p).a :=
    op114_o1_carry4_two_bits R p
  constructor
  · rintro ⟨hd, h0 | h3⟩
    · exact ⟨hd, by rw [hC] at h0; omega⟩
    · exact ⟨hd, by rw [hC] at h3; omega⟩
  · rintro ⟨hd, hab⟩
    refine ⟨hd, ?_⟩
    rw [hC, hab]
    have := hb.1
    omega

/-- **A SURVIVE CELL IS A GATE PAIR OF THE WAVE.**  The x4 cell of the world at depth `p` SURVIVEs exactly
when the two bridge cells the wave visits there have masses `(4,2)` — phase one DESTROY, phase two CREATE at
the NULL gate — or `(5,5)` — SURVIVE, SURVIVE at the GST+ gate (DISCOVERY_INDEX_CONTINUATION §11, "the x4 gate
pairs `(4,2)`, `(5,5)`").  LABEL: NEW (N2 `op114_n2_survive_phase_pairs` + §0 event table + the phase events). -/
theorem op114_o1_survive_iff_gate_pair (R p : Nat) :
    pbRowEvent R p = GSTOmegaEvent.survive ↔
      (((O1Omniverse.ofWorld R 0 p).mass = 4 ∧ (O1Omniverse.ofWorld R 1 p).mass = 2) ∨
       ((O1Omniverse.ofWorld R 0 p).mass = 5 ∧ (O1Omniverse.ofWorld R 1 p).mass = 5)) := by
  have hC : carry4 R p < 4 := gst_carryS_lt_four_allS R p
  have hd : digit3 R p < 3 := Nat.mod_lt _ (by decide)
  have hcell : pbRowEvent R p = my22CellEvent4 (carry4 R p) (digit3 R p) :=
    (op114_n2_cell_event4_eq_row_event R p).symm
  have hp := op114_n2_survive_phase_pairs (carry4 R p) (digit3 R p) hC hd
  have h1 := (op114_o1_phase_events R p).1
  have h2 := (op114_o1_phase_events R p).2
  rw [hcell, hp, h1, h2]
  constructor
  · rintro (⟨⟨h0, hd2⟩, hd1, hc2⟩ | ⟨⟨h3, hd2⟩, hs1, hs2⟩)
    · exact Or.inl ⟨(op114_o1_event_destroy_iff _).1 hd1, (op114_o1_event_create_iff _).1 hc2⟩
    · exact Or.inr ⟨(op114_o1_event_survive_iff _).1 hs1, (op114_o1_event_survive_iff _).1 hs2⟩
  · rintro (⟨h4, h2'⟩ | ⟨h5, h5'⟩)
    · left
      have ha0 : (O1Omniverse.ofWorld R 0 p).a = 0 := by
        rw [op114_o1_a_eq_mass_mod, h4]
      have hb0 : (O1Omniverse.ofWorld R 1 p).a = 0 := by
        rw [op114_o1_a_eq_mass_mod, h2']
      have hd2 : digit3 R p = 2 := by
        rw [← (op114_o1_ofWorld_zero R p).2, op114_o1_d_eq_mass_div, h4]
      refine ⟨⟨by rw [op114_o1_carry4_two_bits R p, ha0, hb0], hd2⟩,
        (op114_o1_event_destroy_iff _).2 h4, (op114_o1_event_create_iff _).2 h2'⟩
    · right
      have ha1 : (O1Omniverse.ofWorld R 0 p).a = 1 := by
        rw [op114_o1_a_eq_mass_mod, h5]
      have hb1 : (O1Omniverse.ofWorld R 1 p).a = 1 := by
        rw [op114_o1_a_eq_mass_mod, h5']
      have hd2 : digit3 R p = 2 := by
        rw [← (op114_o1_ofWorld_zero R p).2, op114_o1_d_eq_mass_div, h5]
      refine ⟨⟨by rw [op114_o1_carry4_two_bits R p, ha1, hb1], hd2⟩,
        (op114_o1_event_survive_iff _).2 h5, (op114_o1_event_survive_iff _).2 h5'⟩

/-- **BOSS'S x4 GATE-PAIR CRITERION ON THE POWER WORLD.**  "exists p, (m_(2K,p),m_(2K+1,p)) in
{(4,2),(5,5)}" (GST_V2_DISCOVERY_INDEX_CONTINUATION_2026-08-17.md L190): the world `4^K = 2^(2K)` has a SURVIVE
cell exactly when, at some depth, the two bridge cells the wave visits have masses `(4,2)` or `(5,5)`.
LABEL: RESTATEMENT of `op114_o1_survive_iff_gate_pair` on the power world. -/
theorem op114_o1_power_survive_iff_gate_pair (K : Nat) :
    (∃ p, pbRowEvent (4 ^ K) p = GSTOmegaEvent.survive) ↔
      ∃ p, ((O1Omniverse.ofWorld (4 ^ K) 0 p).mass = 4 ∧ (O1Omniverse.ofWorld (4 ^ K) 1 p).mass = 2) ∨
        ((O1Omniverse.ofWorld (4 ^ K) 0 p).mass = 5 ∧ (O1Omniverse.ofWorld (4 ^ K) 1 p).mass = 5) := by
  constructor
  · rintro ⟨p, h⟩
    rcases (op114_o1_survive_iff_gate_pair _ p).1 h with ⟨h4, h2⟩ | ⟨h5, h5'⟩
    · exact ⟨p, Or.inl ⟨h4, h2⟩⟩
    · exact ⟨p, Or.inr ⟨h5, h5'⟩⟩
  · rintro ⟨p, (⟨h4, h2⟩ | ⟨h5, h5'⟩)⟩
    · exact ⟨p, (op114_o1_survive_iff_gate_pair _ p).2 (Or.inl ⟨h4, h2⟩)⟩
    · exact ⟨p, (op114_o1_survive_iff_gate_pair _ p).2 (Or.inr ⟨h5, h5'⟩)⟩

/-- **WHAT THE WAVE DOES TO A SURVIVE CELL: ITS DIGIT TWO CROSSES THE WAVE.**  A SURVIVE cell at depth `p`
leaves a ternary digit two at the same depth at time two — the world `4 * R` — "The two consecutive power waves
overlap at a Happy Gate" (the doc-comment of `GSTPowerTwoWave`, ErdosTernary2.lean L16911).  The time-two digit
is the output digit of the x4 cell.
LABEL: RESTATEMENT of N2 `op114_n2_survive_row_iff` through the x4 cell law `gst_wide_output_digit_exactS`. -/
theorem op114_o1_survive_carries_two (R p : Nat) (h : pbRowEvent R p = GSTOmegaEvent.survive) :
    digit3 (4 * R) p = 2 ∧ (O1Omniverse.ofWorld R 2 p).d = 2 := by
  have h' := (op114_n2_survive_row_iff R p).1 h
  have hd : digit3 R p = 2 := h'.1
  have hc : carry4 R p = 0 ∨ carry4 R p = 3 := h'.2
  have h2 : digit3 (4 * R) p = 2 := by
    have hcell : digit3 (4 * R) p = (carry4 R p + 4 * digit3 R p) % 3 := gst_wide_output_digit_exactS 4 R p
    rw [hcell, hd]
    omega
  refine ⟨h2, ?_⟩
  rw [op114_o1_ofWorld_two]
  exact h2

/-- **AFTER THE WAVE THE ROW IS STILL A DIGIT-TWO VERTEX.**  Once a SURVIVE cell has passed, the same depth of
the world `4 * R` (time two) is SURVIVE or DESTROY — never CREATE or NEITHER: the digit two is the input digit
there ("a life born at a row stays there through SURVIVE. At its first DESTROY it sends horizontal carry to a
same-column absorber", HH:46).  LABEL: NEW (the carry law above + MY22 `my22_classify_left_iff`). -/
theorem op114_o1_after_survive (R p : Nat) (h : pbRowEvent R p = GSTOmegaEvent.survive) :
    pbRowEvent (4 * R) p = GSTOmegaEvent.survive ∨ pbRowEvent (4 * R) p = GSTOmegaEvent.destroy := by
  have h2 := (op114_o1_survive_carries_two R p h).1
  rw [pbRowEvent_eq, op114_n2_event_eq_classify, pbCell_parentDigit]
  exact Or.symm ((my22_classify_left_iff _ _).2 h2)

/-- **A HAPPY GATE OF A WORLD IS A DIGIT TWO OF ITS SUCCESSOR WORLD.**  The omniverse form of N7
`op114_n7_witness_lifts_digit_two`.  LABEL: RESTATEMENT of N7 `op114_n7_witness_lifts_digit_two` (proved here
through N2 and the carry law above, without importing N7). -/
theorem op114_o1_witness_carries_two (R : Nat) (h : GSTNavigationWitness R) : hasTernaryTwo (4 * R) = true := by
  obtain ⟨j, hj⟩ := (op114_n2_navigation_witness_iff_survive_cell R).1 h
  exact hasTernaryTwo_of_digit (4 * R) j (op114_o1_survive_carries_two R j hj).1

/-- **THE TWO CONSECUTIVE POWER WAVES OVERLAP.**  A Happy Gate of `4^a` is a digit two of `4^(a+1)` at the same
depth, and the monolith's `GSTPowerTwoWave (a+1)` holds.  LABEL: RESTATEMENT (the carry law on the power worlds). -/
theorem op114_o1_power_waves_overlap (a : Nat) (h : GSTNavigationWitness (4 ^ a)) :
    hasTernaryTwo (4 ^ (a + 1)) = true ∧ GSTPowerTwoWave (a + 1) := by
  have h4' := gst_four_pow_adjacent (a + 1) (by omega)
  rw [Nat.add_sub_cancel] at h4'
  have h4 : 4 * 4 ^ a = 4 ^ (a + 1) := h4'
  refine ⟨by rw [← h4]; exact op114_o1_witness_carries_two (4 ^ a) h, Or.inl ?_⟩
  rw [← h4]
  exact op114_o1_witness_carries_two (4 ^ a) h

/-- The monolith's `GSTPowerTwoWave a` is the statement that the two consecutive power waves of the omniverse
overlap at a digit two: either branch gives a digit two of `4^a`.  LABEL: RESTATEMENT (the left branch is the
statement; the right branch is the overlap law above; N7 `op114_n7_power_two_wave_forces_digit_two`). -/
theorem op114_o1_power_two_wave_forces_two (a : Nat) (ha : 1 ≤ a) (h : GSTPowerTwoWave a) :
    hasTernaryTwo (4 ^ a) = true := by
  rcases h with hcur | hprev
  · exact hcur
  · have h4 : 4 * 4 ^ (a - 1) = 4 ^ a := gst_four_pow_adjacent a ha
    rw [← h4]
    exact op114_o1_witness_carries_two _ hprev

/-- **THE DIAGONAL LAW OF THE WAVE.**  The bridge mass of the realized cell at time `t`, depth `p` of the world
`R` is the base-6 digit at position `p` of `2^(t+1) * R`.  LABEL: NEW (MY26's x2 carry + the quotient
decomposition `gst_wide_quotient_decompositionS`). -/
theorem op114_o1_mass_diagonal (R t p : Nat) :
    (O1Omniverse.ofWorld R t p).mass = (2 ^ (t + 1) * R / 3 ^ p) % 6 := by
  have hpow : 2 * (2 ^ t * R) = 2 ^ (t + 1) * R := by
    rw [Nat.pow_succ]
    ac_rfl
  have hp : 0 < 3 ^ p := Nat.pow_pos (by decide)
  have hX : 3 ^ p * ((2 ^ t * R) / 3 ^ p) + (2 ^ t * R) % 3 ^ p = 2 ^ t * R := Nat.div_add_mod _ _
  show my26Carry2 (2 ^ t * R) p + 2 * digit3 (2 ^ t * R) p = (2 ^ (t + 1) * R / 3 ^ p) % 6
  have hcarry : my26Carry2 (2 ^ t * R) p = 2 * ((2 ^ t * R) % 3 ^ p) / 3 ^ p := rfl
  have hdigit : digit3 (2 ^ t * R) p = (2 ^ t * R) / 3 ^ p % 3 := rfl
  rw [hcarry, hdigit, ← hpow]
  have hnum : 2 * (2 ^ t * R) =
      2 * ((2 ^ t * R) % 3 ^ p) + 2 * ((2 ^ t * R) / 3 ^ p) * 3 ^ p := by
    have h1 : 2 * (2 ^ t * R) =
        2 * (3 ^ p * ((2 ^ t * R) / 3 ^ p) + (2 ^ t * R) % 3 ^ p) := (congrArg (fun v => 2 * v) hX).symm
    rw [h1, Nat.mul_add]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]
  rw [hnum, Nat.add_mul_div_right _ _ hp]
  have ha : 2 * ((2 ^ t * R) % 3 ^ p) / 3 ^ p < 2 :=
    Nat.div_lt_of_lt_mul (show 2 * ((2 ^ t * R) % 3 ^ p) < 3 ^ p * 2 by
      have hu := Nat.mod_lt (2 ^ t * R) hp
      omega)
  have hd : (2 ^ t * R) / 3 ^ p % 3 < 3 := Nat.mod_lt _ (by decide)
  have hlt : 2 * ((2 ^ t * R) / 3 ^ p % 3) + 2 * ((2 ^ t * R) % 3 ^ p) / 3 ^ p < 6 := by omega
  have hq3 := Nat.div_add_mod ((2 ^ t * R) / 3 ^ p) 3
  have hcongr : 2 * ((2 ^ t * R) % 3 ^ p) / 3 ^ p + 2 * ((2 ^ t * R) / 3 ^ p) =
      (2 * ((2 ^ t * R) / 3 ^ p % 3) + 2 * ((2 ^ t * R) % 3 ^ p) / 3 ^ p) +
        6 * (((2 ^ t * R) / 3 ^ p) / 3) := by omega
  rw [hcongr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  apply Nat.add_comm

/-- **THE POWER COLUMN IN THE OMNIVERSE.**  For the world `1` the diagonal law is Boss's statement: "every
equal-index diagonal `n+p=S` in the full 2/3 bridge graph is literally a base-6 expansion of the single power
`2^(S+1)`" — the mass at time `t`, depth `p` is the base-6 digit at position `p` of `2^(t+p+1)`.
LABEL: NEW (the diagonal law at `R = 1`). -/
theorem op114_o1_mass_power_column (t p : Nat) :
    (O1Omniverse.ofWorld 1 t p).mass = (2 ^ (t + p + 1) / 6 ^ p) % 6 := by
  have h6 : 6 ^ p = 2 ^ p * 3 ^ p := Nat.mul_pow 2 3 p
  have hpow : 2 ^ (t + p + 1) = 2 ^ (t + 1) * 2 ^ p := by
    rw [show t + p + 1 = (t + 1) + p by omega, Nat.pow_add]
  have hcancel : 2 ^ (t + 1) * 2 ^ p / (2 ^ p * 3 ^ p) = 2 ^ (t + 1) / 3 ^ p := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ (t + 1)) (2 ^ p),
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
  rw [op114_o1_mass_diagonal, Nat.mul_one, h6, hpow, hcancel]

-- ============================================================================
-- §2  The omniverse of charts: the worlds of the residual picture, their sheets, their Ω∞ wave
-- ============================================================================

/-- A world of the residual picture — Boss's chart `(s, k, m)`: the scale `s`, the cut `k`, the core `m`. -/
structure O1Chart where
  s : Nat
  k : Nat
  m : Nat

/-- The child sheet of a chart: the Navigation Constant `Q(s+k, m)`. -/
def O1Chart.child (w : O1Chart) : Nat := gstNavigationConstant (w.s + w.k) w.m

/-- The parent sheet of a chart: the Navigation Constant `Q(s, 1 + 3^k m)`. -/
def O1Chart.parent (w : O1Chart) : Nat := gstNavigationConstant w.s (1 + 3 ^ w.k * w.m)

/-- **THE Ω∞ WAVE OF A CHART** — the cosmological wave of the residual picture: Boss's "Ω∞ wave recurrence"
(P37:506-512), the orbit of Ω states through both sheets, one simultaneous transition of every coupled
coordinate per index. -/
def O1Chart.omegaWave (w : O1Chart) : Nat → GSTOmegaState := gstOmega w.s w.k w.m

/-- The event of the Ω∞ wave of a chart at index `j`. -/
def O1Chart.event (w : O1Chart) (j : Nat) : GSTOmegaEvent := gstOmegaEventOfState (w.omegaWave j)

/-- **THE SHEET DECOMPOSITION OF A WORLD.**  "This equation constructs the residual graph progressively: a finite
prefix from `c_s`, a cut at depth `k`, an affine multiplier `A_s`, and the deeper child graph `Q(s+k,m)`"
(P35:254-256): the parent sheet is the cascade prefix plus `3^k` times the affine multiplier times the child.
LABEL: RESTATEMENT of `gst_navigation_constant_general_recurrence` (ErdosTernary2.lean L5378). -/
theorem op114_o1_sheet_decomposition (w : O1Chart) (hs : 1 ≤ w.s) :
    w.parent = c w.s + 3 ^ w.k * 4 ^ (3 ^ w.s) * w.child :=
  gst_navigation_constant_general_recurrence w.s w.k w.m hs

/-- **THE WAVE IS THE PAIR OF SHEET CELLS.**  The Ω state at index `j` carries the child sheet's cell at row `j`
and the parent sheet's cell at row `k + j`.  LABEL: RESTATEMENT of `gst_omega_parent_projection`
(ErdosTernary2.lean L6925) for the parent cell; the child cell is definitional. -/
theorem op114_o1_wave_sheet_cells (w : O1Chart) (j : Nat) (hs : 1 ≤ w.s) :
    (w.omegaWave j).childCarry = gstCarry w.child j ∧ (w.omegaWave j).childDigit = gstDigit w.child j ∧
      (w.omegaWave j).parentCarry = gstCarry w.parent (w.k + j) ∧
      (w.omegaWave j).parentDigit = gstDigit w.parent (w.k + j) := by
  have hp := gst_omega_parent_projection w.s w.k w.m j hs
  exact ⟨rfl, rfl, hp.2.symm, hp.1.symm⟩

/-- **THE UNIVERSAL EQUATION.**  The Ω∞ wave of a chart is an orbit of the simultaneous Ω∞ transition.
LABEL: RESTATEMENT of `gst_omega_universal_equation` (ErdosTernary2.lean L6917). -/
theorem op114_o1_wave_universal_equation (w : O1Chart) (j : Nat) :
    w.omegaWave (j + 1) = gstOmegaStep (4 ^ (3 ^ w.s)) (w.omegaWave j) :=
  gst_omega_universal_equation w.s w.k w.m j

/-- LABEL: NEW (definitional).  The Ω∞ transition carries the Paradox energy, the bridge residue and the cascade
depth unchanged. -/
theorem op114_o1_step_conserves (A : Nat) (u : GSTOmegaState) :
    (gstOmegaStep A u).paradoxEnergy = u.paradoxEnergy ∧ (gstOmegaStep A u).bridgeResidue = u.bridgeResidue ∧
      (gstOmegaStep A u).cascadeDepth = u.cascadeDepth :=
  ⟨rfl, rfl, rfl⟩

/-- **THE PARADOX ENERGY IS CONSERVED ALONG THE WAVE.**  "Ω∞ retains the exact perfect-power origin": the energy
of every state of the wave is the perfect power `4^(3^(s+k) m)`.  LABEL: RESTATEMENT of `gst_omega_origin_exact`
(ErdosTernary2.lean L6917). -/
theorem op114_o1_wave_energy (w : O1Chart) (j : Nat) (hs : 1 ≤ w.s) :
    (w.omegaWave j).paradoxEnergy = 4 ^ (3 ^ (w.s + w.k) * w.m) :=
  gst_omega_origin_exact w.s w.k w.m j hs

/-- **THE CONSERVED ENERGY IS ORIGIN + FUTURE + PAST OF THE CHILD SHEET**: `1 + 3^(t+1) T` with `T` the child
sheet (P35:308-313).  LABEL: RESTATEMENT of `gst_infinite_paradox_energy_conservation`
(ErdosTernary2.lean L6830). -/
theorem op114_o1_wave_energy_child (w : O1Chart) (j : Nat) :
    (w.omegaWave j).paradoxEnergy = 1 + 3 ^ (w.s + w.k + 1) * w.child :=
  gst_infinite_paradox_energy_conservation (w.s + w.k) (gstNavigationConstant (w.s + w.k) w.m) j

/-- **THE BRIDGE AND THE CUT ARE CONSERVED ALONG THE WAVE.**  LABEL: NEW (definitional). -/
theorem op114_o1_wave_bridge_depth (w : O1Chart) (j : Nat) :
    (w.omegaWave j).bridgeResidue = c w.s % 3 ^ w.k ∧ (w.omegaWave j).cascadeDepth = w.k :=
  ⟨rfl, rfl⟩

/-- **CAUSALITY OF THE WAVE.**  "every edge moves forward by one ternary position and divides the moving future
by three" (P35:111-112): the descent of the wave divides by three at every index.
LABEL: NEW (the universal equation + the transition). -/
theorem op114_o1_wave_descent (w : O1Chart) (j : Nat) :
    (w.omegaWave (j + 1)).descent = (w.omegaWave j).descent / 3 := by
  rw [op114_o1_wave_universal_equation]
  rfl

/-- **THE WAVE'S EVENT IS THE PARENT SHEET'S ROW EVENT.**  At index `j` the wave reads row `k + j` of the parent
sheet.  LABEL: RESTATEMENT of N2 `op114_n2_parent_row_event`. -/
theorem op114_o1_wave_event_is_parent_row (w : O1Chart) (j : Nat) (hs : 1 ≤ w.s) :
    pbRowEvent w.parent (w.k + j) = w.event j :=
  op114_n2_parent_row_event w.s w.k w.m j hs

/-- **THE WAVE'S SURVIVE CELLS ARE THE PARENT SHEET'S SURVIVE CELLS FROM THE CUT ON.**  LABEL: RESTATEMENT of
N2 `op114_n2_parent_row_event`. -/
theorem op114_o1_wave_survive_iff_parent_cell (w : O1Chart) (j : Nat) (hs : 1 ≤ w.s) :
    w.event j = GSTOmegaEvent.survive ↔ op114_n2_surviveCell w.parent (w.k + j) := by
  rw [op114_n2_surviveCell, op114_o1_wave_event_is_parent_row w j hs]

/-- **SURVIVE IS THE ZERO OF THE HAPPY-GATE POLYNOMIAL.**  LABEL: RESTATEMENT of N2
`op114_n2_omega_survive_iff_gate`. -/
theorem op114_o1_wave_survive_iff_gate (w : O1Chart) (j : Nat) (hs : 1 ≤ w.s) (hk : 1 ≤ w.k) :
    w.event j = GSTOmegaEvent.survive ↔ GSTOmegaGatePolynomial (w.omegaWave j) = 0 :=
  op114_n2_omega_survive_iff_gate w.s w.k w.m j hs hk

/-- **SURVIVE IS THE ACTIVE MIRROR-FIXED CLASS OF THE WAVE** (P38:220-225: "event is ACTIVE and mirror(event) =
event ↔ event = SURVIVE").  LABEL: RESTATEMENT of `gst_omega_active_mirror_fixed_iff_survive`
(ErdosTernary2.lean L8083). -/
theorem op114_o1_wave_survive_iff_mirror_fixed (w : O1Chart) (j : Nat) :
    w.event j = GSTOmegaEvent.survive ↔ (w.event j).Active ∧ (w.event j).mirror = w.event j :=
  (gst_omega_active_mirror_fixed_iff_survive (w.event j)).symm

/-- **THE WAVE'S SURVIVE CELLS ARE GATE PAIRS ON THE PARENT SHEET.**  A SURVIVE of the wave at index `j` is a
digit two of the parent sheet at row `k+j` whose two bridge bits agree — a gate pair `(4,2)` or `(5,5)`.
LABEL: NEW (the parent-row event + §1). -/
theorem op114_o1_wave_survive_iff_gate_pair (w : O1Chart) (j : Nat) (hs : 1 ≤ w.s) :
    w.event j = GSTOmegaEvent.survive ↔
      digit3 w.parent (w.k + j) = 2 ∧
        (O1Omniverse.ofWorld w.parent 0 (w.k + j)).a = (O1Omniverse.ofWorld w.parent 1 (w.k + j)).a ∧
      (((O1Omniverse.ofWorld w.parent 0 (w.k + j)).mass = 4 ∧
          (O1Omniverse.ofWorld w.parent 1 (w.k + j)).mass = 2) ∨
       ((O1Omniverse.ofWorld w.parent 0 (w.k + j)).mass = 5 ∧
          (O1Omniverse.ofWorld w.parent 1 (w.k + j)).mass = 5)) := by
  rw [← op114_o1_wave_event_is_parent_row w j hs]
  constructor
  · intro h
    exact ⟨((op114_o1_survive_iff_bits_agree _ _).1 h).1, ((op114_o1_survive_iff_bits_agree _ _).1 h).2,
      (op114_o1_survive_iff_gate_pair _ _).1 h⟩
  · rintro ⟨_, _, h⟩
    exact (op114_o1_survive_iff_gate_pair _ _).2 h

/-- **THE WAVE'S SURVIVE CELL HANDS ITS DIGIT TWO TO THE PARENT'S SUCCESSOR WORLD.**  LABEL: NEW (the parent-row
event + §1). -/
theorem op114_o1_wave_survive_carries_two (w : O1Chart) (j : Nat) (hs : 1 ≤ w.s)
    (h : w.event j = GSTOmegaEvent.survive) : digit3 (4 * w.parent) (w.k + j) = 2 := by
  rw [← op114_o1_wave_event_is_parent_row w j hs] at h
  exact (op114_o1_survive_carries_two w.parent (w.k + j) h).1

/-- **THE COMPLETE-BAD WAVE.**  The Ω∞ wave of a chart is complete bad exactly when it has no SURVIVE at any
index.  LABEL: RESTATEMENT of N2 `op114_n2_bad_trace_iff_no_survive`. -/
theorem op114_o1_wave_bad_iff_no_survive (w : O1Chart) (hs : 1 ≤ w.s) (hk : 1 ≤ w.k) :
    GSTOmegaInfiniteBadTrace w.s w.k w.m ↔ ∀ j, w.event j ≠ GSTOmegaEvent.survive :=
  op114_n2_bad_trace_iff_no_survive w.s w.k w.m hs hk

/-- **THE COMPLETE-BAD WAVE IN SHEETS.**  The wave is complete bad exactly when the parent sheet has no SURVIVE
cell from the cut on.  LABEL: RESTATEMENT of N2 `op114_n2_bad_trace_iff_parent_no_survive_from_k`. -/
theorem op114_o1_wave_bad_iff_parent_sheet (w : O1Chart) (hs : 1 ≤ w.s) (hk : 1 ≤ w.k) :
    GSTOmegaInfiniteBadTrace w.s w.k w.m ↔
      ∀ i, w.k ≤ i → ¬ op114_n2_surviveCell w.parent i :=
  op114_n2_bad_trace_iff_parent_no_survive_from_k w.s w.k w.m hs hk

/-- **A COMPLETE-BAD WAVE HAS NO ACTIVE MIRROR-FIXED INDEX.**  "an infinite canonical active wave cannot remain
entirely in free mirror pairs CREATE ↔ DESTROY; it must intersect the active mirror-fixed sector" (P38:310-313).
LABEL: RESTATEMENT of N2 `op114_n2_bad_trace_active_free`. -/
theorem op114_o1_wave_bad_active_free (w : O1Chart) (hs : 1 ≤ w.s) (hk : 1 ≤ w.k)
    (hbad : GSTOmegaInfiniteBadTrace w.s w.k w.m) (j : Nat) (hActive : (w.event j).Active) :
    (w.event j).mirror ≠ w.event j :=
  op114_n2_bad_trace_active_free w.s w.k w.m hs hk hbad j hActive

/-- **A COMPLETE-BAD WAVE HAS ONLY FREE CREATE/DESTROY PAIRS AND NEITHER CELLS.**  LABEL: RESTATEMENT of N2
`op114_n2_bad_trace_active_is_create_or_destroy`. -/
theorem op114_o1_wave_bad_active_is_create_or_destroy (w : O1Chart) (hs : 1 ≤ w.s) (hk : 1 ≤ w.k)
    (hbad : GSTOmegaInfiniteBadTrace w.s w.k w.m) (j : Nat) (hActive : (w.event j).Active) :
    w.event j = GSTOmegaEvent.create ∨ w.event j = GSTOmegaEvent.destroy :=
  op114_n2_bad_trace_active_is_create_or_destroy w.s w.k w.m hs hk hbad j hActive

/-- **THE CHILD'S SURVIVE CELLS ARE THE CHILD SHEET'S.**  LABEL: RESTATEMENT of N2
`op114_n2_navigation_witness_iff_survive_cell`. -/
theorem op114_o1_child_witness_iff_survive (w : O1Chart) :
    GSTNavigationWitness w.child ↔ ∃ j, op114_n2_surviveCell w.child j :=
  op114_n2_navigation_witness_iff_survive_cell w.child

-- ============================================================================
-- §3  THE CAMPAIGN IN THE OMNIVERSE: residual termination is the closing statement
-- ============================================================================

/-- **RESIDUAL TERMINATION IN THE OMNIVERSE (CELLS).**  Residual termination (`GSTResidualOmegaTermination`,
L7058) IS the statement: *every open chart of the omniverse with a child-sheet SURVIVE cell has a parent-sheet
SURVIVE cell at a row `≥ k`*.  LABEL: NEW as a reading of the omniverse; RESTATEMENT of N2
`op114_n2_residual_termination_iff_closing_cell`.  The statement is NOT proved: it is residual termination. -/
theorem op114_o1_residual_termination_iff_omniverse_closing :
    GSTResidualOmegaTermination ↔
      ∀ w : O1Chart, 1 ≤ w.s → 1 ≤ w.k → 1 ≤ w.m → w.m % 3 ≠ 0 → ¬ GSTOriginClosed w.s w.k (w.m % 3) →
        (∃ j, op114_n2_surviveCell w.child j) →
        ∃ i, w.k ≤ i ∧ op114_n2_surviveCell w.parent i := by
  rw [op114_n2_residual_termination_iff_closing_cell]
  unfold op114_n2_closing_cell
  constructor
  · intro h w hs hk hm hm3 hnc hchild
    exact h w.s w.k w.m hs hk hm hm3 hnc hchild
  · intro h s k m hs hk hm hm3 hnc hchild
    exact h ⟨s, k, m⟩ hs hk hm hm3 hnc hchild

/-- **RESIDUAL TERMINATION IN THE OMNIVERSE (WAVES).**  The same statement read on the waves: *every open
chart whose child sheet has a SURVIVE cell carries an Ω∞ wave that meets SURVIVE at some index* — a wave that
is not complete bad.
LABEL: NEW (from the cell reading + §2).  NOT PROVED: it is residual termination. -/
theorem op114_o1_residual_termination_iff_wave_closing :
    GSTResidualOmegaTermination ↔
      ∀ w : O1Chart, 1 ≤ w.s → 1 ≤ w.k → 1 ≤ w.m → w.m % 3 ≠ 0 → ¬ GSTOriginClosed w.s w.k (w.m % 3) →
        (∃ j, op114_n2_surviveCell w.child j) →
        ∃ j, w.event j = GSTOmegaEvent.survive := by
  rw [op114_o1_residual_termination_iff_omniverse_closing]
  constructor
  · intro h w hs hk hm hm3 hnc hchild
    obtain ⟨i, hi, hcell⟩ := h w hs hk hm hm3 hnc hchild
    refine ⟨i - w.k, ?_⟩
    rw [op114_o1_wave_survive_iff_parent_cell w (i - w.k) hs]
    have hi' : w.k + (i - w.k) = i := by omega
    rw [hi']
    exact hcell
  · intro h w hs hk hm hm3 hnc hchild
    obtain ⟨j, hj⟩ := h w hs hk hm hm3 hnc hchild
    exact ⟨w.k + j, by omega, (op114_o1_wave_survive_iff_parent_cell w j hs).1 hj⟩

/-- **RESIDUAL TERMINATION IN THE OMNIVERSE (MIRROR).**  *every open chart with a child-sheet SURVIVE cell
carries a wave with an ACTIVE mirror-fixed index* — the active mirror-fixed intersection of P37:506-512.
LABEL: NEW (the wave reading + §2).  NOT PROVED: it is residual termination. -/
theorem op114_o1_residual_termination_iff_mirror_closing :
    GSTResidualOmegaTermination ↔
      ∀ w : O1Chart, 1 ≤ w.s → 1 ≤ w.k → 1 ≤ w.m → w.m % 3 ≠ 0 → ¬ GSTOriginClosed w.s w.k (w.m % 3) →
        (∃ j, op114_n2_surviveCell w.child j) →
        ∃ j, (w.event j).Active ∧ (w.event j).mirror = w.event j := by
  rw [op114_o1_residual_termination_iff_wave_closing]
  constructor
  · intro h w hs hk hm hm3 hnc hchild
    obtain ⟨j, hj⟩ := h w hs hk hm hm3 hnc hchild
    exact ⟨j, (op114_o1_wave_survive_iff_mirror_fixed w j).1 hj⟩
  · intro h w hs hk hm hm3 hnc hchild
    obtain ⟨j, hj⟩ := h w hs hk hm hm3 hnc hchild
    exact ⟨j, (op114_o1_wave_survive_iff_mirror_fixed w j).2 hj⟩

/-- **RESIDUAL TERMINATION IN THE OMNIVERSE (GATE PAIRS).**  *every open chart with a child-sheet SURVIVE cell
has, on its parent sheet at a row `≥ k`, a digit two whose two bridge bits agree — a gate pair `(4,2)` or
`(5,5)` of the wave.*  This is the omniverse's own statement of residual termination: the two bridge layers of
the parent sheet agree at a digit two.  LABEL: NEW (the wave reading + §1).  NOT PROVED: it is residual
termination. -/
theorem op114_o1_residual_termination_iff_gate_pair_closing :
    GSTResidualOmegaTermination ↔
      ∀ w : O1Chart, 1 ≤ w.s → 1 ≤ w.k → 1 ≤ w.m → w.m % 3 ≠ 0 → ¬ GSTOriginClosed w.s w.k (w.m % 3) →
        (∃ j, op114_n2_surviveCell w.child j) →
        ∃ i, w.k ≤ i ∧ digit3 w.parent i = 2 ∧
          (O1Omniverse.ofWorld w.parent 0 i).a = (O1Omniverse.ofWorld w.parent 1 i).a := by
  rw [op114_o1_residual_termination_iff_omniverse_closing]
  constructor
  · intro h w hs hk hm hm3 hnc hchild
    obtain ⟨i, hi, hcell⟩ := h w hs hk hm hm3 hnc hchild
    rw [op114_n2_surviveCell] at hcell
    exact ⟨i, hi, (op114_o1_survive_iff_bits_agree w.parent i).1 hcell⟩
  · intro h w hs hk hm hm3 hnc hchild
    obtain ⟨i, hi, hd, hab⟩ := h w hs hk hm hm3 hnc hchild
    refine ⟨i, hi, ?_⟩
    rw [op114_n2_surviveCell]
    exact (op114_o1_survive_iff_bits_agree w.parent i).2 ⟨hd, hab⟩

/-- **THE COMPLETE-BAD WAVE OF THE OMNIVERSE IS WHAT TERMINATION FORBIDS.**  Residual termination is: *no open
chart with a child-sheet SURVIVE cell carries a complete-bad wave*.  LABEL: NEW (definitional reading of
`GSTResidualOmegaTermination` through N2 `op114_n2_navigation_witness_iff_survive_cell`).  NOT PROVED. -/
theorem op114_o1_residual_termination_iff_no_bad_wave :
    GSTResidualOmegaTermination ↔
      ∀ w : O1Chart, 1 ≤ w.s → 1 ≤ w.k → 1 ≤ w.m → w.m % 3 ≠ 0 → ¬ GSTOriginClosed w.s w.k (w.m % 3) →
        (∃ j, op114_n2_surviveCell w.child j) → ¬ GSTOmegaInfiniteBadTrace w.s w.k w.m := by
  constructor
  · intro h w hs hk hm hm3 hnc hchild
    exact h w.s w.k w.m hs hk hm hm3 hnc ((op114_o1_child_witness_iff_survive w).2 hchild)
  · intro h s k m hs hk hm hm3 hnc hchild
    exact h ⟨s, k, m⟩ hs hk hm hm3 hnc
      ((op114_o1_child_witness_iff_survive ⟨s, k, m⟩).1 hchild)

/-- **THE TARGET FOLLOWS FROM THE OMNIVERSE'S CLOSING STATEMENT.**  Through the repository's reduction
certificate T0.  The hypothesis is the missing object, not a proved fact.
LABEL: RESTATEMENT (the gate-pair reading × T0TargetLaw `op114_t0_of_termination_raw`). -/
theorem op114_o1_target_of_omniverse_closing
    (h : ∀ w : O1Chart, 1 ≤ w.s → 1 ≤ w.k → 1 ≤ w.m → w.m % 3 ≠ 0 → ¬ GSTOriginClosed w.s w.k (w.m % 3) →
        (∃ j, op114_n2_surviveCell w.child j) →
        ∃ i, w.k ≤ i ∧ digit3 w.parent i = 2 ∧
          (O1Omniverse.ofWorld w.parent 0 i).a = (O1Omniverse.ofWorld w.parent 1 i).a) :
    ∀ K : Nat, 5 ≤ K → ∃ p : Nat, 1 ≤ p ∧ (4 ^ K / 3 ^ p) % 3 = 2 :=
  op114_t0_of_termination_raw ((op114_o1_residual_termination_iff_gate_pair_closing).2 h)

-- ============================================================================
-- §4  Axiom audit
-- ============================================================================

#print axioms op114_o1_ext
#print axioms op114_o1_mass_lt_six
#print axioms op114_o1_ofMass_mass
#print axioms op114_o1_mass_injective
#print axioms op114_o1_a_eq_mass_mod
#print axioms op114_o1_d_eq_mass_div
#print axioms op114_o1_ofMass_self
#print axioms op114_o1_cell_law
#print axioms op114_o1_nextCarry_lt_two
#print axioms op114_o1_outDigit_lt_three
#print axioms op114_o1_two_readings
#print axioms op114_o1_event_eq_mass_event
#print axioms op114_o1_event_survive_iff
#print axioms op114_o1_event_create_iff
#print axioms op114_o1_event_destroy_iff
#print axioms op114_o1_event_neither_iff
#print axioms op114_o1_decode_length
#print axioms op114_o1_address_lt
#print axioms op114_o1_address_decode
#print axioms op114_o1_decode_address
#print axioms op114_o1_depth_cardinality
#print axioms op114_o1_wave_zero
#print axioms op114_o1_wave_add
#print axioms op114_o1_wave_of_world
#print axioms op114_o1_ofWorld_cell
#print axioms op114_o1_ofWorld_zero
#print axioms op114_o1_ofWorld_one
#print axioms op114_o1_ofWorld_two
#print axioms op114_o1_wave_horizontal
#print axioms op114_o1_wave_vertical
#print axioms op114_o1_wave_cell_law
#print axioms op114_o1_carry4_two_bits
#print axioms op114_o1_bits_lt_two
#print axioms op114_o1_space_null_iff
#print axioms op114_o1_space_plus_iff
#print axioms op114_o1_space_alt_iff
#print axioms op114_o1_space_of_bits
#print axioms op114_o1_phase_events
#print axioms op114_o1_survive_iff_bits_agree
#print axioms op114_o1_survive_iff_gate_pair
#print axioms op114_o1_power_survive_iff_gate_pair
#print axioms op114_o1_survive_carries_two
#print axioms op114_o1_after_survive
#print axioms op114_o1_witness_carries_two
#print axioms op114_o1_power_waves_overlap
#print axioms op114_o1_power_two_wave_forces_two
#print axioms op114_o1_mass_diagonal
#print axioms op114_o1_mass_power_column
#print axioms op114_o1_sheet_decomposition
#print axioms op114_o1_wave_sheet_cells
#print axioms op114_o1_wave_universal_equation
#print axioms op114_o1_step_conserves
#print axioms op114_o1_wave_energy
#print axioms op114_o1_wave_energy_child
#print axioms op114_o1_wave_bridge_depth
#print axioms op114_o1_wave_descent
#print axioms op114_o1_wave_event_is_parent_row
#print axioms op114_o1_wave_survive_iff_parent_cell
#print axioms op114_o1_wave_survive_iff_gate
#print axioms op114_o1_wave_survive_iff_mirror_fixed
#print axioms op114_o1_wave_survive_iff_gate_pair
#print axioms op114_o1_wave_survive_carries_two
#print axioms op114_o1_wave_bad_iff_no_survive
#print axioms op114_o1_wave_bad_iff_parent_sheet
#print axioms op114_o1_wave_bad_active_free
#print axioms op114_o1_wave_bad_active_is_create_or_destroy
#print axioms op114_o1_child_witness_iff_survive
#print axioms op114_o1_residual_termination_iff_omniverse_closing
#print axioms op114_o1_residual_termination_iff_wave_closing
#print axioms op114_o1_residual_termination_iff_mirror_closing
#print axioms op114_o1_residual_termination_iff_gate_pair_closing
#print axioms op114_o1_residual_termination_iff_no_bad_wave
#print axioms op114_o1_target_of_omniverse_closing
