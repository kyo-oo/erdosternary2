/-
rA19c_audit3.lean — SELECTOR ROUND r19c — THE THIRD VACUITY AUDIT: THE HYPOTHESES THAT ENTERED THE
LANE IN ROUNDS 16c TO 19, THEIR CLASS, AND THE RELATIONS BETWEEN THEM (Operation 114, session 3).

Lean 4.33.0-rc2 core only.  This file imports the lane modules that define the hypotheses audited
here (every imported module sorts before this file).  No placeholders, no new axioms, no
kernel-bypass tactics, no `exponentiation.threshold` option.  The kernel evaluations below are
closed constants: one modular digit of `4 ^ 2187`, the eighteen level digits `0 .. 17` of the
socket at `j = 567`, one level-8 rider core through the modular arithmetic of the lane
(`R8C.cutModB`), the eight level digits of a level-8 lock, and the refuted exp-window instance
`(w, s, m) = (2, 0, 1)`.
The kernel never forms `3 ^ 997`: every statement about that wall is proved by monotonicity of
the power (`Nat.pow_le_pow_right`) from `3 ^ 6 = 729` and `3 ^ 7 = 2187`.

THE METHOD (as in rA12b_audit.lean and rA17c_audit2.lean).  For every hypothesis H of the list,
exactly one class:
  (a) REFUTED — a theorem `refuted_H : ¬ H` with the smallest counterexample;
  (b) A CONSEQUENCE OF THE GATE — `R1D.Gate → H`;
  (c) A FORM OF THE GATE — `H → R1D.Gate`;
  (d) A DISJUNCT OF A PROVED DICHOTOMY `H ∨ H' ∨ R1D.Gate`;
  (e) NONE OF THE ABOVE — the strongest proved relation and the name of the open implication.
Every relation marked "proved" is a theorem of this file or of the lane.

THE AUDIT TABLE (hypothesis | module | class | theorem).
   1  BankedWalls            | R16C | (b) | `banked_walls_of_gate` (vacuous: under the gate no
      exponent above 500 is Cantorian).  Unconditionally the lane proves the wall 2187
      (`R16C.cantorian_wall_lane`); the wall 2187 is STRICT (`cantorian_wall_lane_strict`, new:
      `4 ^ 2187` has the digit 2 in column 9, `kill_2187`), so `wall_2187` is a theorem and the
      statement of `BankedWalls` with any wall `W' ≤ 2187` in place of `3 ^ 997` is a theorem
      (`banked_walls_mono`).  The wall
      `3 ^ 997` is above every wall the lane can prove and above the kernel base
      (`three_pow_997_bounds`), and `BankedWalls → Gate` is OPEN (a Cantorian exponent above
      `3 ^ 997` is not excluded by it).  Refuted variants: without the bound (`refuted_banked_walls`,
      K = 0), from 1 (K = 1), from 4 (K = 4).
   2  ShadowCoreRides        | R16C | (b) | `shadow_core_rides_of_gate` (vacuous); with the u*
      socket it is the gate (`R16C.gate_of_socket_of_bridge`, lane).  Versus the residual ghost
      compression: neither implies the other by a non-vacuous theorem (both are consequences of
      the gate; the bridge speaks about the covered anchor's core, the compression about the
      three-free core); the riding statements proved here are `pin_rides_strata` (a ghost-ray pin
      rides the strata) and `core_rides_of_rgc` (under the compression the three-free core of a
      shadow above 500 rides the strata).  Open: `ShadowCoreRides → Gate`.
   3  UstarSocket            | R16C | (e) | `R16C.ustar_socket_iff_no_rider` (lane: the socket is
      the absence of positive riders).  NOT a form of the gate: the gate-form is the selector
      socket `R16C.ustar_socket` (`R16C.ustar_socket_iff_gate`), a different proposition.  Pairs
      with `ShadowCoreRides` (`R16C.gate_of_socket_of_bridge`), with the residual ghost
      compression (`gate_of_ustar_socket_and_residual_ghost`, new) and with the scaled
      compression (new).  Receipts: `R16C.extinction_receipt_501` (lane).  Refuted variants: the
      bound `0 ≤ j` (`refuted_ustar_socket_zero`, j = 0), the death level 17
      (`refuted_socket_seventeen`, j = 567, death level 18), the death level 60
      (`refuted_socket_sixty`, j = 68728276381, death level 61).  Open: `Gate → UstarSocket`
      and `UstarSocket → Gate`.
   4  UstarIrrational        | R16C | (e) | `ustar_irrational_implies_mahler_sharp` (new: a lock
      makes `u*` the rational `(2 a − 9) / (2 u)`), `ustar_irrational_implies_no_thin_core`
      (new: a thin core makes `u*` the rational `± m' / (2 u)`), hence `NoNaturalPin`
      (`R17C.no_natural_pin_of_no_thin_core`) and `ustar_irrational_no_ghost` (new: no natural
      ghost ray at all).  With the residual ghost compression or the u*-stratum lane it is the
      gate (`gate_of_ustar_irrational_and_residual_ghost`, `gate_of_ustar_irrational_and_ustar_lane`).
      Receipt: `R16C.ustar_not_rational_small` (lane).  Open: every relation to the gate itself.
   5  ExpWindowLaw           | R16C | (e) | `exp_window_law_iff_stabilized` (new: equivalent to
      `StabilizedDecimation`, whose other two clauses are theorems); receipt at level 2
      (`R16C.exp_window_receipt`, lane); refuted without the depth bound `w ≤ s`
      (`refuted_exp_window_without_depth`, smallest counterexample `(w, s, m) = (2, 0, 1)`).  It
      is a digit law (row `w` of `4 ^ m` is the truncated-exponential read of the window
      `m · u*`); no relation to the gate is proved in either direction.
   6  StabilizedDecimation   | R16C | (e) | equivalent to `ExpWindowLaw` (item 5).
   7  NegativeLaneEmpty      | R17A | (e) | `negative_lane_empty_iff`, `negative_lane_hard_family`
      (new: the open part of the negative lane is the class `t ≡ 2 [3]`, the class `t ≡ 1 [3]`
      dies at row a + 1 by `R17A.gate_kill_neg`), the mirror laws `neg_shadowed_mirror_deep`
      and `shadow_mirror_negative` (new), the faces `gate_iff_positive_face` (new: the open part
      of the gate is the class `t ≡ 1 [3]`), `R17A.integer_classification_iff` (lane: the
      classification is `Gate ∧ NegativeLaneEmpty`).  Refuted variant: the bound `0 ≤ m`
      (`refuted_negative_lane_zero`, m = 0).  Open: both directions between the lane and the gate.
   8  RowExact 5, 6, 7       | R17B | (b) | `R17B.rowExact_of_gate` (lane, every level n ≥ 5);
      with the verbatim tower primitive `RowExact 5` is the gate (`R17B.exact_row_tower`, lane),
      with the exact tower half `R19B.TowerHalf` it is the gate
      (`gate_of_row_exact_five_and_tower_half`, new restatement); the chain `RowExact 5 → 6 → 7`
      (`row_exact_chain`).  Open: `RowExact n → Gate`.
   9  monoRowPrim729, 2187   | R17B | (b) | `mono_row_prim_of_gate` (new, through 8); implied by
      `RowExact 6` resp. `RowExact 7` (`R17B.mono729_of_exact6`, `R17B.mono2187_of_exact7`).
  10  MahlerSharp            | R18D | (e) | `mahler_sharp_implies_no_thin_core` (new, through
      `R18C.ghost_of_thin` and the lock): `MahlerSharp` excludes the six rider cores, so it is
      stronger than `NoNaturalPin`; with the scaled compression it is the gate
      (`R18D.gate_of_mahler_and_compression`, lane), with the residual ghost compression too
      (`gate_of_mahler_and_residual_ghost`, new).  Open: `MahlerSharp → Gate`, `Gate → MahlerSharp`.
  11  ScaledCompression      | R18D | (b) | `scaled_compression_of_gate` (vacuous) and the new
      equivalence `scaled_compression_iff_residual_ghost` with the residual ghost compression
      (the converse `residual_ghost_of_scaled_compression` is the coherence argument: a lock at
      every precision eventually is the ghost ray).  Open: the converse of the gate.
  12  RelativeLock u         | R18D | predicate | `relative_lock_iff_ghost_ray` (new):
      `RelativeLock u ↔ GhostRay u` for every core; `ustar_irrational_excludes_lock` (new).
  13  TowerHalf              | R19B | (b) | `tower_half_of_gate` (restated from
      `R19B.tower_half_of_gate`); with `RowExact 5` it is the gate
      (`gate_of_row_exact_five_and_tower_half`, `gate_iff_row_exact_five_and_tower_half`: the gate
      is exactly `RowExact 5 ∧ TowerHalf`).  Open: `TowerHalf → Gate` alone.
  14  TowerPrimitiveExact    | R19B | (b) | equivalent to `TowerHalf`
      (`tower_half_iff_primitive_exact`), hence a consequence of the gate and a sufficient pair
      with `RowExact 5`; the verbatim primitive `R15A.tailF_tower_primitive` implies it
      (`R19B.tower_primitive_exact_of_verbatim`, lane).
  15  NoTowerDust, NoDodgingCore | R19B | (e) | the two phrasings coincide
      (`no_dodging_core_iff_no_tower_dust`); a dust core has all its sheets quiet in their
      windows (`R19B.dust_iff_all_sheets_quiet`, lane), so `NoTowerDust` is weaker than the
      statement that every sheet fires in its window; dust cores exist at every level
      (`R19B.family_dust_immortal`, lane).  Open: `NoTowerDust → TowerHalf`,
      `Gate → NoTowerDust`.
The modules rA18c_ghostray and rA19a_quietarith define no universal hypothesis: rA18c defines
the predicates `WindowCleanDust`, `WindowDodge`, `DustAt` on exponents and proves the receipts
to the gate used below; rA19a defines `quiet` and `noSharedDiff` on numbers and states no
unproved universal claim.  The module rA19b_towerhalf.lean is on the lane branch (merge 60c898ce)
and is audited above as items 13 to 15.  The module rA18b_kernel12.lean is not on the lane
branch; it is not audited here.

THE THREE WAYS OF SAYING THAT `u*` IS NOT RATIONAL.  `UstarIrrational` (no rational `p / q`
matches `u*` at every level), `MahlerSharp` (no three-free core and admissible head carry a
relative lock), `NoNaturalPin` (no natural core is thin for a pin).  Proved:
`UstarIrrational → MahlerSharp → NoThinCore → NoNaturalPin` (`ustar_irrational_implies_mahler_sharp`,
`mahler_sharp_implies_no_thin_core`, `R17C.no_natural_pin_of_no_thin_core`).  None of the converse
implications is proved, and no finite level separates them: at every level n the rider core of
each of the six riders locks its head through level n (`lock_level_of_rider`) and is a level-n
rational witness (`rat_level_of_lock_level`), while `u*` has the level-n rational witness
`(1, ustar n)` (`rat_level_unit`), and all level-n rational witnesses agree up to sign
(`rat_level_unique`): the level-n contents of the three hypotheses fail together.  What separates
them at infinity is recorded by two receipts: (i) the lock of a head forces a rational of the
shape `(2 a − 9) / (2 u)` — even denominator, numerator at most 7 (`ustar_rational_of_lock`) —
so a rational with an odd reduced denominator satisfies `MahlerSharp` without being excluded by
`UstarIrrational`'s shape; (ii) `MahlerSharp` excludes six heads and `NoNaturalPin` two: at level
8 the head 5 (the rider `+1`) is locked by the core 443 while every pin witness at level 8 is at
least 3460 (`level_eight_separation`).  The kernel receipts at bounded height are
`R16C.ustar_not_rational_small` (no rational of height ≤ 20 through seven digits),
`R17C.no_pin_seven_below` and `R17C.no_pin_one_below`.

Exact arithmetic (`../scripts/r19c_check.py`, `python3 -I`; all MATCH, 0 MISMATCH):
  A. `BankedWalls`: no Cantorian exponent in (500, 3 ^ 12]; the kill column of 2187 is 9; the
     refuted variants at K = 0, 1, 4; `3 ^ 997` exceeds 500, 2187 and `3 ^ 24`.
  B. the lock and the ghost ray: for every three-free core below `3 ^ 9` the ghost ray through
     level 10 is equivalent to the finite lock (every precision q ≤ 11 from some depth ≤ 10 on);
     the witness factor with a free head; the rational shape of every level-n lock.
  C. `UstarIrrational`: the smallest height of a rational `p / q` (three-free `q`) matching `u*`
     through L digits is 37 (L = 7, 8), 145 (L = 9), 214 (L = 10) and 274 (L = 11, 12), and no
     rational of smaller height matches; every rider core locks its head through its own level;
     the level-8 receipts (443 locks head 5 through level 8; the pin witnesses at level 8 are
     3460 and 6118); all level-n rationals agree up to sign.
  D. `UstarSocket`: every `1 ≤ j < 3 ^ 9` dies at a level ≤ 40; the smallest `j` with death
     level above 17 is 567 (death level 18); the death levels of the six champions.
  E. `ExpWindowLaw` for `w ≤ 10`, every `m < 3 ^ (w + 1)`, `s ∈ {w, w + 1, w + 2}`; the variant
     without the depth bound fails first at `(2, 0, 1)`.
  F. `NegativeLaneEmpty` below `3 ^ 12` (witness row ≤ 33), the stronger variant with the witness
     row above the exponent (witness row ≤ 42), the two faces on the classes `t ≡ 1` and `t ≡ 2`
     modulo 3, the mirror laws, the refuted variant at m = 0.
  G. `RowExact 5, 6, 7` and the monolith's shrunk row inputs below `3 ^ 12`.
  H. the class-(b) hypotheses have no instance below `3 ^ 12` (the quiet exponents are 0, 1, 4).
  I. `TowerHalf`: every tower-family exponent below `3 ^ 12` owns a digit 2 within 40 columns and
     its first digit 2 lies beyond the family window (depth at least `s + 3`).
-/

import spine
import quiet_tree
import r1d_statement
import r4d_element
import r7b_modpow
import r8c_omegatail
import r9a_crown
import r10b_rider
import r9z_r10b_rider_lanes
import rA11a_ustar
import rA12b_audit
import rA13a_stream
import rA14b_climbfamily
import rA15a_tower
import rA16a_sixexclusions
import rA16b_parity
import rA16c_socket
import rA17a_neglane
import rA17b_rowlattice
import rA17c_audit2
import rA18c_ghostray
import rA18d_mahler
import rA19b_towerhalf

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536

namespace R19C

/-! ### Part 0 — helpers -/

/-- `ustar n` is the residue of the cascade unit `e (n − 1)` below `3 ^ n`. -/
theorem ustar_eq_mod (n : Nat) : R16C.ustar n = e (n - 1) % 3 ^ n := by
  unfold R16C.ustar
  rw [R16C.ustarL_e]

/-- Multiplying by a fixed factor respects the exchange of `e (n − 1)` for `ustar n`. -/
theorem mod_mul_ustar (c n : Nat) : c * e (n - 1) % 3 ^ n = c * R16C.ustar n % 3 ^ n :=
  R16C.mod_mul_congr (3 ^ n) c (e (n - 1)) (R16C.ustar n)
    (by rw [ustar_eq_mod]; exact (Nat.mod_mod _ _).symm)

/-- A congruence `x ≡ y` modulo `M` is a congruence `(x + b) ≡ (y + b)`. -/
theorem add_congr_left' (M x y b : Nat) (h : x % M = y % M) : (x + b) % M = (y + b) % M :=
  R13A.add_congr_right x y b M h

/-- From an integer divisibility `3 ^ n ∣ ↑A − ↑B` of two natural numbers, the congruence of
the two numbers modulo `3 ^ n`. -/
theorem nat_mod_eq_of_int_dvd_sub {A B n : Nat}
    (h : (3 : Int) ^ n ∣ ((A : Nat) : Int) - ((B : Nat) : Int)) : A % 3 ^ n = B % 3 ^ n := by
  rw [R18C.int_cast_pow_three n] at h
  rcases Nat.lt_or_ge A B with hlt | hge
  · have hsub : ((A : Nat) : Int) - ((B : Nat) : Int) = -(((B - A : Nat) : Int)) := by
      rw [Int.natCast_sub (by omega : A ≤ B)]
      omega
    rw [hsub] at h
    have hd' : ((3 ^ n : Nat) : Int) ∣ ((B - A : Nat) : Int) := (Int.dvd_neg).mp h
    have hnat : 3 ^ n ∣ B - A := (Int.natCast_dvd_natCast).mp hd'
    obtain ⟨k, hk⟩ := hnat
    have hB : B = A + 3 ^ n * k := by omega
    rw [hB, Nat.add_mul_mod_self_left]
  · rw [← Int.natCast_sub hge] at h
    have hnat : 3 ^ n ∣ A - B := (Int.natCast_dvd_natCast).mp h
    obtain ⟨k, hk⟩ := hnat
    have hA : A = B + 3 ^ n * k := by omega
    rw [hA, Nat.add_mul_mod_self_left]

/-- `3 ∣ u` makes the product `2 · u · c` vanish modulo 3, and the sum `2 · u · c + m'` reads
`m'` modulo 3. -/
theorem mod_three_of_dvd {u c m' : Nat} (hc : 3 ∣ u) (h : (2 * u * c + m') % 3 = 0) :
    m' % 3 = 0 := by
  have hd : (3 : Nat) ∣ 2 * u * c :=
    Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hc 2) c
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod] at h
  exact h

/-- THE CORE OF A RIDER IS THREE-FREE.  A core thin for one of the six riders (all of magnitude
not divisible by 3) is not divisible by 3: at level 1 the congruence would read `m' ≡ 0 [3]`. -/
theorem thin_core_free {s m' u : Nat} (hr : R6A.SixRider s m' ∨ R6A.PinnedRider s m')
    (ht : R6A.Thin s m' u) : ¬ 3 ∣ u := by
  intro hc
  have hd : (3 : Nat) ∣ 2 * u * e (1 - 1) :=
    Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hc 2) _
  have h1 := ht 1 (by decide)
  rcases h1 with ⟨hs1, hdvd⟩ | ⟨hs0, hcongr⟩
  · have h0 : (2 * u * e (1 - 1) + m') % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    exact absurd (mod_three_of_dvd hc h0) (by
      rcases hr with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide)
  · have h0 : 2 * u * e (1 - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hEq : m' % 3 = 0 := by
      have := hcongr
      rw [show (3 : Nat) ^ 1 = 3 from rfl, h0] at this
      exact this.symm
    exact absurd hEq (by
      rcases hr with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide)

/-- A core not divisible by 3 is positive. -/
theorem pos_of_not_dvd_three {u : Nat} (h : ¬ 3 ∣ u) : 1 ≤ u := by
  rcases Nat.eq_zero_or_pos u with h0 | h1
  · subst h0
    exact absurd (Nat.dvd_zero 3) h
  · exact h1

/-! ### Part 1 — `BankedWalls` -/

/-- THE WALL OF THE MONOLITH IS ABOVE THE KERNEL BASE AND EVERY WALL OF THE LANE, without
evaluating `3 ^ 997`: `500 < 3 ^ 997`, `2187 < 3 ^ 997` and `3 ^ 24 ≤ 3 ^ 997`, by
monotonicity from `3 ^ 6 = 729`, `3 ^ 7 = 2187` and `3 ^ 24 = 3 ^ 7 · 3 ^ 17`. -/
theorem three_pow_997_bounds : 500 < 3 ^ 997 ∧ 2187 < 3 ^ 997 ∧ 3 ^ 24 ≤ 3 ^ 997 := by
  refine ⟨?_, ?_, Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by decide : 24 ≤ 997)⟩
  · have h : 3 ^ 6 ≤ 3 ^ 997 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by decide : 6 ≤ 997)
    rw [show (3 : Nat) ^ 6 = 729 from by decide] at h
    omega
  · have h : 3 ^ 8 ≤ 3 ^ 997 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by decide : 8 ≤ 997)
    have h8 : (3 : Nat) ^ 7 < 3 ^ 8 := Nat.pow_lt_pow_right (by decide : 1 < 3) (by decide : 7 < 8)
    rw [show (3 : Nat) ^ 7 = 2187 from by decide] at h8
    omega

/-- KERNEL RECEIPT: `4 ^ 2187` is quiet through column 8 and has the digit 2 in column 9
(through the modular arithmetic of the lane). -/
theorem kill_2187 : R7B.quietMod 9 2187 = true ∧ R7B.digitMod 2187 9 = 2 := by decide

/-- 2187 is not a shadow. -/
theorem not_shadow_2187 : ¬ R4D.Shadow 2187 := by
  intro h
  have h9 : d 9 (4 ^ 2187) = 2 := by
    rw [← R7B.digitMod_eq]
    exact kill_2187.2
  exact h 9 h9

/-- THE WALL 2187 IS STRICT: every Cantorian exponent above 500 exceeds 2187 (the lane proves
`2187 ≤ K`; 2187 itself is loud). -/
theorem cantorian_wall_lane_strict (K : Nat) (hK : 500 < K) (h : R14B.CantorianPower K) :
    2187 < K := by
  have hle := R16C.cantorian_wall_lane K (by omega) h
  have hne : K ≠ 2187 := by
    intro hEq
    subst hEq
    exact not_shadow_2187 ((R14B.cantorian_iff_shadow 2187).mp h)
  omega

/-- THE WALL 2187 IS A THEOREM (the statement of `BankedWalls` with the wall `3 ^ 997` replaced
by the wall the lane can prove). -/
theorem wall_2187 : ∀ K : Nat, 500 < K → R14B.CantorianPower K → 2187 < K :=
  cantorian_wall_lane_strict

/-- The walls are monotone: a wall `W` implies every wall `W' ≤ W`. -/
theorem banked_walls_mono (W W' : Nat) (hW : W' ≤ W)
    (H : ∀ K : Nat, 500 < K → R14B.CantorianPower K → W < K) :
    ∀ K : Nat, 500 < K → R14B.CantorianPower K → W' < K := by
  intro K hK hC
  have h := H K hK hC
  omega

/-- `BankedWalls` is a CONSEQUENCE OF THE GATE (vacuously: under the gate no exponent above 500
is Cantorian). -/
theorem banked_walls_of_gate (hG : R1D.Gate) : R16C.BankedWalls := by
  intro K hK hC
  exact absurd ((R14B.cantorian_iff_shadow K).mp hC) ((R9A.gate_iff_no_shadow.mp hG) K (by omega))

/-- `BankedWalls` implies the wall 2187 (which is a theorem anyway). -/
theorem banked_walls_implies_wall_2187 (H : R16C.BankedWalls) :
    ∀ K : Nat, 500 < K → R14B.CantorianPower K → 2187 < K :=
  banked_walls_mono (3 ^ 997) 2187 (Nat.le_of_lt three_pow_997_bounds.2.1) H

/-- No Cantorian exponent lies in (500, 2187]. -/
theorem no_cantorian_above_500_below_2187 (K : Nat) (hK : 500 < K) (hK2 : K ≤ 2187) :
    ¬ R14B.CantorianPower K := by
  intro h
  have := cantorian_wall_lane_strict K hK h
  omega

/-- REFUTED VARIANT: `BankedWalls` without the bound (`∀ K, CantorianPower K → 3 ^ 997 < K`)
is false; its smallest counterexample is K = 0. -/
theorem refuted_banked_walls :
    ¬ (∀ K : Nat, R14B.CantorianPower K → 3 ^ 997 < K) := by
  intro h
  have h0 := h 0 R14B.cantorian_zero
  have h997 : 500 < 3 ^ 997 := three_pow_997_bounds.1
  omega

/-- REFUTED VARIANT: the bound `1 ≤ K` is false; its smallest counterexample is K = 1. -/
theorem refuted_banked_walls_from_one :
    ¬ (∀ K : Nat, 1 ≤ K → R14B.CantorianPower K → 3 ^ 997 < K) := by
  intro h
  have h1 := h 1 (by decide) R14B.cantorian_one
  have h997 : 500 < 3 ^ 997 := three_pow_997_bounds.1
  omega

/-- REFUTED VARIANT: the bound `4 ≤ K` is false; its smallest counterexample is K = 4 (the
bound 5 is the one of the gate). -/
theorem refuted_banked_walls_from_four :
    ¬ (∀ K : Nat, 4 ≤ K → R14B.CantorianPower K → 3 ^ 997 < K) := by
  intro h
  have h4 := h 4 (by decide) R14B.cantorian_four
  have h997 : 500 < 3 ^ 997 := three_pow_997_bounds.1
  omega

/-! ### Part 2 — the lock, the ghost ray and the rational shape -/

/-- THE WITNESS FACTOR WITH A FREE HEAD: for every head `a`,
`2 u (4 ^ (3 ^ s) − 1) − (6 a − 27) · 3 ^ s = 3 ^ (s + 1) · (2 u e s − 2 a + 9)` over ℤ. -/
theorem witness_factor_head (u a s : Nat) :
    (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1) - (6 * (a : Int) - 27) * (3 : Int) ^ s) =
      (3 : Int) ^ (s + 1) * (2 * (u : Int) * (e s : Int) - 2 * (a : Int) + 9) := by
  have h4 : (4 : Int) ^ (3 ^ s) = 1 + (3 : Int) ^ (s + 1) * ((e s : Nat) : Int) := by
    have h := pow4_3s_eq s
    have h' : ((4 ^ (3 ^ s) : Nat) : Int) = ((1 + 3 ^ (s + 1) * e s : Nat) : Int) := by rw [h]
    exact h'
  have hpow : (3 : Int) ^ (s + 1) = (3 : Int) ^ s * 3 := Int.pow_succ 3 s
  have hP : (4 : Int) ^ (3 ^ s) - 1 = (3 : Int) ^ s * 3 * ((e s : Nat) : Int) := by
    rw [h4, hpow]
    omega
  have h6 : (6 : Int) = 3 * 2 := rfl
  have h27 : (27 : Int) = 3 * 9 := rfl
  rw [hP, hpow, h6, h27, Int.sub_mul, Int.mul_add, Int.mul_sub]
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_assoc] <;> omega

/-- The integer `2 u e s − 2 a + 9` is the difference of the natural numbers `2 u e s + 9`
and `2 a`. -/
theorem witness_cast (u a s : Nat) :
    (((2 * u * e s + 9 : Nat) : Int) - ((2 * a : Nat) : Int)) =
      2 * (u : Int) * ((e s : Nat) : Int) - 2 * (a : Int) + 9 := by
  simp only [Int.natCast_add, Int.natCast_mul, Nat.ToInt.natCast_ofNat, Int.mul_assoc]
  omega

/-- The witness factor in the form used below: the witness is `3 ^ (s + 1)` times a DIFFERENCE
OF TWO NATURAL NUMBERS. -/
theorem witness_factor_cast (u a s : Nat) :
    (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1) - (6 * (a : Int) - 27) * (3 : Int) ^ s) =
      (3 : Int) ^ (s + 1) * (((2 * u * e s + 9 : Nat) : Int) - ((2 * a : Nat) : Int)) := by
  rw [witness_factor_head u a s, witness_cast u a s]

/-- THE CONGRUENCE OF A LOCK.  If for every relative precision `q` the witness of the head `a`
at the core `u` carries `q` powers of three above its automatic factor from some depth on, then
at every level `n ≥ 1` the core reads `2 u · u* + 9 ≡ 2 a [3 ^ n]`.  (The proof compares the
depth `max S n` with the level `n`: the cascade units agree there, `R11A.e_congr_ge`.) -/
theorem lock_congr (a u : Nat)
    (h : ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s →
      (3 : Int) ^ (s + q) ∣ (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1) - (6 * (a : Int) - 27) * (3 : Int) ^ s)) :
    ∀ n : Nat, 1 ≤ n → (2 * u * R16C.ustar n + 9) % 3 ^ n = (2 * a) % 3 ^ n := by
  intro n hn
  obtain ⟨S, hS⟩ := h (n + 1)
  have hs₁n : n ≤ max S n := Nat.le_max_right S n
  have hs₁S : S ≤ max S n := Nat.le_max_left S n
  have hdvd := hS (max S n) hs₁S
  rw [witness_factor_cast u a (max S n)] at hdvd
  have hidx : max S n + (n + 1) = (max S n + 1) + n := by omega
  have hpow : (3 : Int) ^ (max S n + (n + 1)) = (3 : Int) ^ (max S n + 1) * (3 : Int) ^ n := by
    rw [hidx, Int.pow_add]
  rw [hpow] at hdvd
  have hcancel : (3 : Int) ^ n ∣
      (((2 * u * e (max S n) + 9 : Nat) : Int) - ((2 * a : Nat) : Int)) :=
    Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero (by decide : (3 : Int) ≠ 0)) hdvd
  have hcoh : e (max S n) % 3 ^ n = e (n - 1) % 3 ^ n := R11A.e_congr_ge n (max S n) hn (by omega)
  have hdiff : (3 : Int) ^ n ∣
      (((2 * u * e (max S n) + 9 : Nat) : Int) - ((2 * u * e (n - 1) + 9 : Nat) : Int)) := by
    have hmul : (2 * u) * e (max S n) % 3 ^ n = (2 * u) * e (n - 1) % 3 ^ n :=
      R16C.mod_mul_congr (3 ^ n) (2 * u) (e (max S n)) (e (n - 1)) hcoh
    have hnat : (2 * u * e (max S n) + 9) % 3 ^ n = (2 * u * e (n - 1) + 9) % 3 ^ n :=
      add_congr_left' (3 ^ n) ((2 * u) * e (max S n)) ((2 * u) * e (n - 1)) 9 hmul
    have h1 := R18D.int_dvd_of_mod_eq
      (A := 2 * u * e (max S n) + 9) (B := 2 * u * e (n - 1) + 9) (N := 3 ^ n) hnat
    rw [← R18C.int_cast_pow_three n] at h1
    exact h1
  have hfinal : (3 : Int) ^ n ∣
      (((2 * u * e (n - 1) + 9 : Nat) : Int) - ((2 * a : Nat) : Int)) := by
    have hsub := Int.dvd_sub hcancel hdiff
    have heq : (((2 * u * e (n - 1) + 9 : Nat) : Int) - ((2 * a : Nat) : Int)) =
        (((2 * u * e (max S n) + 9 : Nat) : Int) - ((2 * a : Nat) : Int)) -
          (((2 * u * e (max S n) + 9 : Nat) : Int) - ((2 * u * e (n - 1) + 9 : Nat) : Int)) := by
      omega
    rw [heq]
    exact hsub
  have hmod := nat_mod_eq_of_int_dvd_sub hfinal
  rw [add_congr_left' (3 ^ n) (2 * u * e (n - 1)) (2 * u * R16C.ustar n) 9 (mod_mul_ustar (2 * u) n)] at hmod
  exact hmod

/-- THE CONGRUENCE OF A RELATIVE LOCK: at every level `n ≥ 1` the locked core reads
`2 u · u* + 9 ≡ 2 · head u [3 ^ n]`. -/
theorem relative_lock_congr (u : Nat) (h : R18D.RelativeLock u) :
    ∀ n : Nat, 1 ≤ n → (2 * u * R16C.ustar n + 9) % 3 ^ n = (2 * R18D.worldtraceHead u) % 3 ^ n :=
  lock_congr (R18D.worldtraceHead u) u (fun q => h q)

/-- THE CONVERSE OF THE GHOST LOCK (new law).  A relative lock IS the ghost ray: the lock gives
the linear congruence of `R18C.ghost_iff_linear` at every level `n ≥ 3`. -/
theorem ghost_ray_of_relative_lock (u : Nat) (h : R18D.RelativeLock u) : R16A.GhostRay u := by
  have hcongr := relative_lock_congr u h
  rw [R18C.ghost_iff_linear]
  intro n hn
  have hprod : 2 * (e (n - 1) * u) = 2 * u * e (n - 1) := by nring
  calc (2 * (e (n - 1) * u) + 9) % 3 ^ n = (2 * u * e (n - 1) + 9) % 3 ^ n := by rw [hprod]
    _ = (2 * u * R16C.ustar n + 9) % 3 ^ n :=
        add_congr_left' (3 ^ n) (2 * u * e (n - 1)) (2 * u * R16C.ustar n) 9 (mod_mul_ustar (2 * u) n)
    _ = (2 * R18D.worldtraceHead u) % 3 ^ n := hcongr n (by omega)
    _ = (2 * ((e 1 * u) % 9)) % 3 ^ n := rfl

/-- THE LOCK IS THE GHOST RAY: `RelativeLock u ↔ GhostRay u` for every core (the direction → is
new, ← is `R18D.ghost_implies_relative_lock`). -/
theorem relative_lock_iff_ghost_ray (u : Nat) : R18D.RelativeLock u ↔ R16A.GhostRay u :=
  ⟨ghost_ray_of_relative_lock u, R18D.ghost_implies_relative_lock u⟩

/-- THE SCALED COMPRESSION IS THE RESIDUAL GHOST COMPRESSION (new: the converse of
`R18D.scaled_compression_of_residual_ghost`). -/
theorem residual_ghost_of_scaled_compression (H : R18D.ScaledCompression) :
    R16A.ResidualGhostCompression := by
  intro K σ u hK hKu hu hsh
  exact ghost_ray_of_relative_lock u (H K σ u hK hKu hu hsh)

/-- `ScaledCompression ↔ ResidualGhostCompression`. -/
theorem scaled_compression_iff_residual_ghost :
    R18D.ScaledCompression ↔ R16A.ResidualGhostCompression :=
  ⟨residual_ghost_of_scaled_compression, R18D.scaled_compression_of_residual_ghost⟩

/-- `ScaledCompression` IS A CONSEQUENCE OF THE GATE (vacuously). -/
theorem scaled_compression_of_gate (hG : R1D.Gate) : R18D.ScaledCompression :=
  R18D.scaled_compression_of_residual_ghost (R17C.rgc_of_gate hG)

/-- A RAW RATIONAL CANDIDATE (denominator positive, possibly divisible by 3) is a rational
candidate after cancelling the powers of three of its denominator (`R16C.rational_cancel`). -/
theorem ustar_rational_of_raw (q p : Nat) (hq : 0 < q)
    (h : (∀ s : Nat, 1 ≤ s → q * R16C.ustar s % 3 ^ s = p % 3 ^ s) ∨
      (∀ s : Nat, 1 ≤ s → (q * R16C.ustar s + p) % 3 ^ s = 0)) : R16C.UstarRational := by
  obtain ⟨P', Q', hQ'pos, hQ'3, hfinal⟩ :=
    R16C.rational_cancel R16C.ustar R16C.ustar_coh q q p (Nat.le_refl q) hq h
  exact ⟨P', Q', hQ'pos, hQ'3, hfinal⟩

/-- THE RATIONAL SHAPE OF A LOCK.  If the core `u ≥ 1` locks the head `a` (`2 u · u* + 9 ≡ 2 a`
at every level), then `u*` is the rational `(2 a − 9) / (2 u)`: an even denominator and a
numerator of absolute value at most 7 when `a < 9`. -/
theorem ustar_rational_of_lock (a u : Nat) (hu : 1 ≤ u)
    (h : ∀ n : Nat, 1 ≤ n → (2 * u * R16C.ustar n + 9) % 3 ^ n = (2 * a) % 3 ^ n) :
    R16C.UstarRational := by
  have hq : 0 < 2 * u := by omega
  rcases Nat.lt_or_ge a 5 with h5 | h5
  · refine ustar_rational_of_raw (2 * u) (9 - 2 * a) hq (Or.inr ?_)
    intro s hs
    have hsum : 2 * u * R16C.ustar s + (9 - 2 * a) + 2 * a = 2 * u * R16C.ustar s + 9 := by omega
    have h' : (2 * u * R16C.ustar s + (9 - 2 * a) + 2 * a) % 3 ^ s = (0 + 2 * a) % 3 ^ s := by
      rw [Nat.zero_add, hsum]
      exact h s hs
    have hc := R16C.add_cancel_mod (3 ^ s) (2 * u * R16C.ustar s + (9 - 2 * a)) 0 (2 * a)
      (three_pow_pos s) h'
    simpa using hc
  · refine ustar_rational_of_raw (2 * u) (2 * a - 9) hq (Or.inl ?_)
    intro s hs
    have h' : (2 * u * R16C.ustar s + 9) % 3 ^ s = ((2 * a - 9) + 9) % 3 ^ s := by
      rw [show 2 * a - 9 + 9 = 2 * a from by omega]
      exact h s hs
    exact R16C.add_cancel_mod (3 ^ s) (2 * u * R16C.ustar s) (2 * a - 9) 9 (three_pow_pos s) h'

/-- `UstarIrrational` EXCLUDES EVERY RELATIVE LOCK (the case `u = 0` is excluded by the
congruence at level 3: `9 ≡ 0 [27]` is false). -/
theorem ustar_irrational_excludes_lock (Hirr : R16C.UstarIrrational) (u : Nat) :
    ¬ R18D.RelativeLock u := by
  intro hlock
  have hcongr := relative_lock_congr u hlock
  rcases Nat.eq_zero_or_pos u with h0 | h1
  · subst h0
    have hhead : R18D.worldtraceHead 0 = 0 := by decide
    have h3 := hcongr 3 (by decide)
    rw [hhead] at h3
    revert h3
    decide
  · exact Hirr (ustar_rational_of_lock (R18D.worldtraceHead u) u h1 hcongr)

/-- A THIN CORE IS A RATIONAL WITNESS, SIGN 0: a core thin for a subtracted rider `+m'` gives
`2 u · u* ≡ m'` at every level. -/
theorem raw_rational_of_thin_zero (m' u : Nat) (ht : R6A.Thin 0 m' u) :
    ∀ i : Nat, 1 ≤ i → (2 * u) * R16C.ustar i % 3 ^ i = m' % 3 ^ i := by
  intro i hi
  rcases ht i hi with ⟨hs1, _⟩ | ⟨hs0, h⟩
  · exact absurd hs1 (by decide)
  · rw [← mod_mul_ustar (2 * u) i]
    exact h

/-- A THIN CORE IS A RATIONAL WITNESS, SIGN 1: a core thin for an added rider `−m'` gives
`2 u · u* + m' ≡ 0` at every level. -/
theorem raw_rational_of_thin_one (m' u : Nat) (ht : R6A.Thin 1 m' u) :
    ∀ i : Nat, 1 ≤ i → ((2 * u) * R16C.ustar i + m') % 3 ^ i = 0 := by
  intro i hi
  rcases ht i hi with ⟨hs1, hd⟩ | ⟨hs0, _⟩
  · have h0 : (2 * u * e (i - 1) + m') % 3 ^ i = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [add_congr_left' (3 ^ i) (2 * u * R16C.ustar i) (2 * u * e (i - 1)) m'
      (mod_mul_ustar (2 * u) i).symm]
    exact h0
  · exact absurd hs0 (by decide)

/-- THE RATIONAL SHAPE OF A THIN CORE: a positive core thin for one of the six riders makes
`u*` the rational `± m' / (2 u)`. -/
theorem ustar_rational_of_thin {s m' u : Nat} (hr : R6A.SixRider s m' ∨ R6A.PinnedRider s m')
    (hu : 1 ≤ u) (ht : R6A.Thin s m' u) : R16C.UstarRational :=
  ustar_rational_of_raw (2 * u) m' (by omega)
    (by
      rcases hr with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (raw_rational_of_thin_zero 1 u ht)
      · exact Or.inl (raw_rational_of_thin_zero 7 u ht)
      · exact Or.inr (raw_rational_of_thin_one 5 u ht)
      · exact Or.inl (raw_rational_of_thin_zero 5 u ht)
      · exact Or.inr (raw_rational_of_thin_one 7 u ht)
      · exact Or.inr (raw_rational_of_thin_one 1 u ht))

/-- `UstarIrrational` IMPLIES `NoThinCore`: no natural core is thin for any of the six riders. -/
theorem ustar_irrational_implies_no_thin_core (Hirr : R16C.UstarIrrational) : R12B.NoThinCore := by
  intro s m' u hr hthin
  exact Hirr (ustar_rational_of_thin hr (pos_of_not_dvd_three (thin_core_free hr hthin)) hthin)

/-- `UstarIrrational` IMPLIES `NoNaturalPin`. -/
theorem ustar_irrational_implies_no_natural_pin (Hirr : R16C.UstarIrrational) :
    R16B.NoNaturalPin :=
  R17C.no_natural_pin_of_no_thin_core (ustar_irrational_implies_no_thin_core Hirr)

/-- `UstarIrrational` IMPLIES `MahlerSharp` (a lock at an admissible head makes `u*` rational). -/
theorem ustar_irrational_implies_mahler_sharp (Hirr : R16C.UstarIrrational) :
    R18D.MahlerSharp := by
  rintro ⟨a, u, ha9, ha3, hu3, hlock⟩
  exact Hirr (ustar_rational_of_lock a u (pos_of_not_dvd_three hu3) (lock_congr a u hlock))

/-- `UstarIrrational` EXCLUDES EVERY NATURAL GHOST RAY (a ghost ray is a lock). -/
theorem ustar_irrational_no_ghost (Hirr : R16C.UstarIrrational) :
    ∀ u : Nat, ¬ R16A.GhostRay u := by
  intro u hg
  exact ustar_irrational_excludes_lock Hirr u ((relative_lock_iff_ghost_ray u).mpr hg)

/-- `MahlerSharp` IMPLIES `NoThinCore`: a thin core is three-free, rides the ghost ray
(`R18C.ghost_of_thin`), hence carries a lock (`R18D.ghost_implies_relative_lock`), which the
Mahler input excludes (`R18D.mahler_excludes_relative_lock`). -/
theorem mahler_sharp_implies_no_thin_core (H : R18D.MahlerSharp) : R12B.NoThinCore := by
  intro s m' u hr hthin
  have hu : ¬ 3 ∣ u := thin_core_free hr hthin
  exact R18D.mahler_excludes_relative_lock H u hu
    (R18D.ghost_implies_relative_lock u (R18C.ghost_of_thin hr hthin).1)

/-- `MahlerSharp` IMPLIES `NoNaturalPin` (it excludes the six rider cores, the pin hypothesis
two of them). -/
theorem mahler_sharp_implies_no_natural_pin (H : R18D.MahlerSharp) : R16B.NoNaturalPin :=
  R17C.no_natural_pin_of_no_thin_core (mahler_sharp_implies_no_thin_core H)

/-- `MahlerSharp` excludes every three-free ghost ray. -/
theorem mahler_sharp_no_ghost (H : R18D.MahlerSharp) :
    ∀ u : Nat, ¬ 3 ∣ u → ¬ R16A.GhostRay u := by
  intro u hu hg
  exact R18D.mahler_excludes_relative_lock H u hu (R18D.ghost_implies_relative_lock u hg)

/-- A GHOST-RAY PIN RIDES THE STRATA: a core that rides the ghost ray and is thin for a pin has
every digit of its `u*`-multiple at most 1 (the two low digits are 1 and 0 resp. 1 and 1, the
tail is all ones). -/
theorem pin_rides_strata {u m' : Nat} (hg : R16A.GhostRay u) (ht : R6A.Thin 1 m' u)
    (hm' : m' = 1 ∨ m' = 7) : R16C.InStrata u := by
  rw [R16C.in_strata_iff_cantor]
  intro w
  rcases Nat.lt_or_ge w 2 with hw2 | hw2
  · have hr : R6A.PinnedRider 1 m' := by
      rcases hm' with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    have hhe : R18D.worldtraceHead u = R18C.riderHead 1 m' := R18C.thin_head (Or.inr hr) ht
    rw [R18D.worldtraceHead_eq u] at hhe
    have hD0 : R11A.uStarMulDigit u 0 = u % 3 := R11A.uStarMulDigit_head u
    have hD0lt : u % 3 < 3 := Nat.mod_lt _ (by decide)
    have hD1lt : R11A.uStarMulDigit u 1 < 3 := R11A.uStarMulDigit_lt u 1
    rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
    · rw [R16C.udigit_zero_level]
      show u % 3 ≤ 1
      rcases hm' with rfl | rfl
      · rw [R16A.u_mod_three_pin_one u ht]
        decide
      · rw [R16A.u_mod_three_pin_seven u ht]
        decide
    · rw [R16C.udigit_mul]
      rcases hm' with rfl | rfl
      · rw [R18C.riderHead_table.2.2.2.2.2] at hhe
        omega
      · rw [R18C.riderHead_table.2.2.2.2.1] at hhe
        omega
  · rw [R16C.udigit_mul]
    have h1 : R11A.uStarMulDigit u w = 1 := ((R16A.ghostRay_iff u).mp hg) w hw2
    omega

/-! ### Part 3 — the receipts to the gate -/

/-- UNDER THE RESIDUAL GHOST COMPRESSION THE THREE-FREE CORE OF A SHADOW ABOVE 500 RIDES THE
STRATA (new): a shadow above 500 has a natural thin pin as its three-free core
(`R17C.thin_pin_of_shadow`), its core rides the ghost ray, and a ghost-ray pin rides the strata
(`pin_rides_strata`).  This is the riding statement of `ShadowCoreRides` for the three-free core
of the exponent; the bridge itself speaks about the covered anchor's core. -/
theorem core_rides_of_rgc (HC : R16A.ResidualGhostCompression) :
    ∀ K : Nat, 500 < K → R4D.Shadow K → R16C.InStrata (K / 3 ^ v3 K) := by
  intro K hK hsh
  obtain ⟨hspec, hunit⟩ := v3_spec K (by omega)
  have hu : ¬ 3 ∣ K / 3 ^ v3 K := fun hc => hunit (Nat.mod_eq_zero_of_dvd hc)
  obtain ⟨a, ha, hthin⟩ := R17C.thin_pin_of_shadow HC K hK hsh
  have hray : R16A.GhostRay (K / 3 ^ v3 K) := HC K (v3 K) (K / 3 ^ v3 K) hK hspec hu hsh
  exact pin_rides_strata hray hthin ha

/-- THE GATE FROM THE u* SOCKET AND THE RESIDUAL GHOST COMPRESSION (new sufficient pair): the
three-free core of a shadow above 500 rides the strata (`core_rides_of_rgc`), and the socket
kills every positive rider. -/
theorem gate_of_ustar_socket_and_residual_ghost (Hsocket : R16C.UstarSocket)
    (HC : R16A.ResidualGhostCompression) : R1D.Gate := by
  rw [R9A.gate_iff_no_shadow]
  intro K hK hsh
  by_cases h500 : K ≤ 500
  · exact R8C.base_500 K hK h500 hsh
  · obtain ⟨-, hunit⟩ := v3_spec K (by omega)
    have hu : ¬ 3 ∣ K / 3 ^ v3 K := fun hc => hunit (Nat.mod_eq_zero_of_dvd hc)
    have hu1 : 1 ≤ K / 3 ^ v3 K := pos_of_not_dvd_three hu
    have hride : R16C.InStrata (K / 3 ^ v3 K) := core_rides_of_rgc HC K (by omega) hsh
    obtain ⟨w, hw⟩ := Hsocket (K / 3 ^ v3 K) hu1
    exact ((R16C.in_strata_iff_clean (K / 3 ^ v3 K)).mp hride) w hw

/-- THE GATE FROM THE u* SOCKET AND THE SCALED COMPRESSION. -/
theorem gate_of_ustar_socket_and_scaled_compression (Hsocket : R16C.UstarSocket)
    (HC : R18D.ScaledCompression) : R1D.Gate :=
  gate_of_ustar_socket_and_residual_ghost Hsocket (residual_ghost_of_scaled_compression HC)

/-- THE GATE FROM `UstarIrrational` AND THE RESIDUAL GHOST COMPRESSION: the irrationality is
the Mahler input, the compression is the scaled compression. -/
theorem gate_of_ustar_irrational_and_residual_ghost (Hirr : R16C.UstarIrrational)
    (HC : R16A.ResidualGhostCompression) : R1D.Gate :=
  R18D.gate_of_mahler_and_compression (ustar_irrational_implies_mahler_sharp Hirr)
    (R18D.scaled_compression_of_residual_ghost HC)

/-- THE GATE FROM `UstarIrrational` AND THE SCALED COMPRESSION. -/
theorem gate_of_ustar_irrational_and_scaled_compression (Hirr : R16C.UstarIrrational)
    (HC : R18D.ScaledCompression) : R1D.Gate :=
  R18D.gate_of_mahler_and_compression (ustar_irrational_implies_mahler_sharp Hirr) HC

/-- THE GATE FROM `UstarIrrational` AND THE u*-STRATUM LANE (the irrationality implies
`NoNaturalPin`, hence the parity-staircase lane). -/
theorem gate_of_ustar_irrational_and_ustar_lane (Hirr : R16C.UstarIrrational)
    (Hustar : R6A.UstarLane) : R1D.Gate :=
  R17C.gate_of_ustar_lane_and_no_natural_pin (ustar_irrational_implies_no_natural_pin Hirr) Hustar

/-- THE GATE FROM `MahlerSharp` AND THE RESIDUAL GHOST COMPRESSION. -/
theorem gate_of_mahler_and_residual_ghost (H : R18D.MahlerSharp) (HC : R16A.ResidualGhostCompression) :
    R1D.Gate :=
  R18D.gate_of_mahler_and_compression H (R18D.scaled_compression_of_residual_ghost HC)

/-- `ShadowCoreRides` IS A CONSEQUENCE OF THE GATE (vacuously). -/
theorem shadow_core_rides_of_gate (hG : R1D.Gate) : R16C.ShadowCoreRides := by
  intro m hm hsh
  exact absurd hsh ((R9A.gate_iff_no_shadow.mp hG) m hm)

/-! ### Part 4 — the finite level: locks and rationals -/

/-- THE LEVEL-n LOCK: the core `u` reads `2 u · u* + 9 ≡ 2 a [3 ^ s]` at the levels `1 .. n`. -/
def LockLevel (n a u : Nat) : Prop :=
  ∀ s : Nat, 1 ≤ s → s ≤ n → (2 * u * R16C.ustar s + 9) % 3 ^ s = (2 * a) % 3 ^ s

/-- THE LEVEL-n RATIONAL: the candidate `p / q` matches `u*` (up to sign) at the levels `1 .. n`. -/
def RatLevel (n p q : Nat) : Prop :=
  ∀ s : Nat, 1 ≤ s → s ≤ n →
    (q * R16C.ustar s) % 3 ^ s = p % 3 ^ s ∨ (q * R16C.ustar s + p) % 3 ^ s = 0

/-- The level congruence of a subtracted rider `+m'` (`2 u e ≡ m'`) is a level lock of the head
`a` with `2 a = m' + 9`. -/
theorem lock_of_congr_zero (u m' i a : Nat) (h : 2 * u * e (i - 1) % 3 ^ i = m' % 3 ^ i)
    (ha : 2 * a = m' + 9) : (2 * u * R16C.ustar i + 9) % 3 ^ i = (2 * a) % 3 ^ i := by
  calc (2 * u * R16C.ustar i + 9) % 3 ^ i = (2 * u * e (i - 1) + 9) % 3 ^ i :=
        add_congr_left' (3 ^ i) (2 * u * R16C.ustar i) (2 * u * e (i - 1)) 9 (mod_mul_ustar (2 * u) i).symm
    _ = (2 * u * e (i - 1) % 3 ^ i + 9 % 3 ^ i) % 3 ^ i := Nat.add_mod _ _ _
    _ = (m' % 3 ^ i + 9 % 3 ^ i) % 3 ^ i := by rw [h]
    _ = (m' + 9) % 3 ^ i := (Nat.add_mod m' 9 (3 ^ i)).symm
    _ = (2 * a) % 3 ^ i := by rw [ha]

/-- The level congruence of an added rider `−m'` (`2 u e + m' ≡ 0`) is a level lock of the head
`a` with `2 a + m' = 9`. -/
theorem lock_of_congr_one (u m' i a : Nat) (h : (2 * u * e (i - 1) + m') % 3 ^ i = 0)
    (ha : 2 * a + m' = 9) : (2 * u * R16C.ustar i + 9) % 3 ^ i = (2 * a) % 3 ^ i := by
  have h2 : (2 * u * R16C.ustar i + m') % 3 ^ i = 0 := by
    rw [add_congr_left' (3 ^ i) (2 * u * R16C.ustar i) (2 * u * e (i - 1)) m' (mod_mul_ustar (2 * u) i).symm]
    exact h
  have hsum : 2 * u * R16C.ustar i + 9 = (2 * u * R16C.ustar i + m') + 2 * a := by omega
  rw [hsum, Nat.add_mod, h2, Nat.zero_add, Nat.mod_mod]

/-- EVERY RIDER CORE LOCKS ITS HEAD THROUGH ITS OWN LEVEL: for every rider and every level
`n ≥ 1`, the level-n rider core satisfies the level-n lock of the rider's head.  (The level-i
congruence of the level-n core is the level-i rider core, `R10B.level_iff_core` and
`R10B.riderCore_mod`.) -/
theorem lock_level_of_rider (s m' : Nat) (hr : R6A.SixRider s m' ∨ R6A.PinnedRider s m')
    (n : Nat) : LockLevel n (R18C.riderHead s m') (R10B.riderCore s m' n) := by
  intro i hi hin
  have hmod : R10B.riderCore s m' n % 3 ^ i = R10B.riderCore s m' i := by
    have h := R10B.riderCore_mod s m' i (n - i)
    rwa [show i + (n - i) = n from by omega] at h
  have hthin : R10B.ThinLevel s m' i (R10B.riderCore s m' n) :=
    (R10B.level_iff_core s m' i _).mpr hmod
  rcases hr with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rw [R18C.riderHead_table.1]
    exact lock_of_congr_zero _ 1 i 5 ((R10B.level_zero_iff 1 i _).mp hthin) (by decide)
  · rw [R18C.riderHead_table.2.1]
    exact lock_of_congr_zero _ 7 i 8 ((R10B.level_zero_iff 7 i _).mp hthin) (by decide)
  · rw [R18C.riderHead_table.2.2.1]
    exact lock_of_congr_one _ 5 i 2 ((R10B.level_one_iff 5 i _).mp hthin) (by decide)
  · rw [R18C.riderHead_table.2.2.2.1]
    exact lock_of_congr_zero _ 5 i 7 ((R10B.level_zero_iff 5 i _).mp hthin) (by decide)
  · rw [R18C.riderHead_table.2.2.2.2.1]
    exact lock_of_congr_one _ 7 i 1 ((R10B.level_one_iff 7 i _).mp hthin) (by decide)
  · rw [R18C.riderHead_table.2.2.2.2.2]
    exact lock_of_congr_one _ 1 i 4 ((R10B.level_one_iff 1 i _).mp hthin) (by decide)

/-- EVERY LEVEL-n LOCK IS A LEVEL-n RATIONAL WITNESS: a positive core locking the head `a`
through level `n` exhibits the rational `(2 a − 9) / (2 u)` (or its negative) through level `n`. -/
theorem rat_level_of_lock_level (n a u : Nat) (hu : 1 ≤ u) (h : LockLevel n a u) :
    RatLevel n (2 * a - 9) (2 * u) ∨ RatLevel n (9 - 2 * a) (2 * u) := by
  rcases Nat.lt_or_ge a 5 with h5 | h5
  · right
    intro s hs hsn
    exact Or.inr (by
      have hsum : 2 * u * R16C.ustar s + (9 - 2 * a) + 2 * a = 2 * u * R16C.ustar s + 9 := by omega
      have h' : (2 * u * R16C.ustar s + (9 - 2 * a) + 2 * a) % 3 ^ s = (0 + 2 * a) % 3 ^ s := by
        rw [Nat.zero_add, hsum]
        exact h s hs hsn
      have hc := R16C.add_cancel_mod (3 ^ s) (2 * u * R16C.ustar s + (9 - 2 * a)) 0 (2 * a)
        (three_pow_pos s) h'
      simpa using hc)
  · left
    intro s hs hsn
    exact Or.inl (by
      have h' : (2 * u * R16C.ustar s + 9) % 3 ^ s = ((2 * a - 9) + 9) % 3 ^ s := by
        rw [show 2 * a - 9 + 9 = 2 * a from by omega]
        exact h s hs hsn
      exact R16C.add_cancel_mod (3 ^ s) (2 * u * R16C.ustar s) (2 * a - 9) 9 (three_pow_pos s) h')

/-- `u*` HAS A RATIONAL WITNESS AT EVERY LEVEL: the candidate `(p, q) = (ustar n, 1)` matches
`u*` through level `n`. -/
theorem rat_level_unit (n : Nat) (hn : 1 ≤ n) : RatLevel n (R16C.ustar n) 1 := by
  intro s hs hsn
  have hcongr : R16C.ustar n % 3 ^ s = R16C.ustar s := R16C.ustar_mod_congr n s hsn hs
  refine Or.inl ?_
  calc (1 * R16C.ustar s) % 3 ^ s = R16C.ustar s % 3 ^ s := by rw [Nat.one_mul]
    _ = R16C.ustar s := Nat.mod_eq_of_lt (R16C.ustar_lt s)
    _ = R16C.ustar n % 3 ^ s := hcongr.symm

/-- ALL LEVEL-n RATIONAL WITNESSES AGREE UP TO SIGN: two candidates that match `u*` through
level `n` satisfy `p q' ≡ ± p' q [3 ^ n]` (both products read the residue of `q q' · u*`). -/
theorem rat_level_unique (n p q p' q' : Nat) (hn : 1 ≤ n) (h : RatLevel n p q) (h' : RatLevel n p' q') :
    (p * q') % 3 ^ n = (p' * q) % 3 ^ n ∨ (p * q' + p' * q) % 3 ^ n = 0 := by
  have key : ∀ x y z : Nat, x % 3 ^ n = y % 3 ^ n → (x * z) % 3 ^ n = (y * z) % 3 ^ n := by
    intro x y z hx
    calc (x * z) % 3 ^ n = (z * x) % 3 ^ n := by nring
      _ = (z * y) % 3 ^ n := R16C.mod_mul_congr (3 ^ n) z x y hx
      _ = (y * z) % 3 ^ n := by nring
  have key0 : ∀ x z : Nat, x % 3 ^ n = 0 → (x * z) % 3 ^ n = 0 := by
    intro x z hx
    rw [Nat.mul_mod, hx, Nat.zero_mul, Nat.zero_mod]
  have hcross : (q * R16C.ustar n * q') % 3 ^ n = (q' * R16C.ustar n * q) % 3 ^ n := by
    rw [show q * R16C.ustar n * q' = q' * R16C.ustar n * q from by nring]
  -- a sum of two residues below `3 ^ n` that vanishes modulo `3 ^ n`
  have hsplit : ∀ a b : Nat, a < 3 ^ n → b < 3 ^ n → (a + b) % 3 ^ n = 0 →
      b = 3 ^ n - a ∨ (a = 0 ∧ b = 0) := by
    intro a b ha hb hab
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hab
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simp only [Nat.mul_zero, Nat.add_eq_zero] at hk
        exact Or.inr hk
      · rw [Nat.mul_one] at hk
        exact Or.inl (by omega)
    · have h2 : 3 ^ n * 2 ≤ 3 ^ n * k := Nat.mul_le_mul_left _ hk2
      omega
  have hlt : ∀ x : Nat, x % 3 ^ n < 3 ^ n := fun x => Nat.mod_lt x (three_pow_pos n)
  rcases h n hn (Nat.le_refl n) with h1 | h2
  · have e1 : (q * R16C.ustar n * q') % 3 ^ n = (p * q') % 3 ^ n := key _ _ _ h1
    rcases h' n hn (Nat.le_refl n) with h1' | h2'
    · left
      have e2 : (q' * R16C.ustar n * q) % 3 ^ n = (p' * q) % 3 ^ n := key _ _ _ h1'
      rw [e1, e2] at hcross
      exact hcross
    · right
      have e2 : (q' * R16C.ustar n * q + p' * q) % 3 ^ n = 0 := by
        have hz := key0 (q' * R16C.ustar n + p') q h2'
        rw [show q' * R16C.ustar n * q + p' * q = (q' * R16C.ustar n + p') * q from by nring]
        exact hz
      rw [Nat.add_mod, ← hcross, e1] at e2
      rw [Nat.add_mod]
      omega
  · have e1 : (q * R16C.ustar n * q' + p * q') % 3 ^ n = 0 := by
      have hz := key0 (q * R16C.ustar n + p) q' h2
      rw [show q * R16C.ustar n * q' + p * q' = (q * R16C.ustar n + p) * q' from by nring]
      exact hz
    rcases h' n hn (Nat.le_refl n) with h1' | h2'
    · right
      have e2 : (q' * R16C.ustar n * q) % 3 ^ n = (p' * q) % 3 ^ n := key _ _ _ h1'
      rw [Nat.add_mod, hcross, e2] at e1
      rw [Nat.add_mod, Nat.add_comm]
      exact e1
    · left
      have e2 : (q' * R16C.ustar n * q + p' * q) % 3 ^ n = 0 := by
        have hz := key0 (q' * R16C.ustar n + p') q h2'
        rw [show q' * R16C.ustar n * q + p' * q = (q' * R16C.ustar n + p') * q from by nring]
        exact hz
      rw [Nat.add_mod] at e1 e2
      have hs1 := hsplit (q * R16C.ustar n * q' % 3 ^ n) (p * q' % 3 ^ n)
        (hlt (q * R16C.ustar n * q')) (hlt (p * q')) e1
      have hs2 := hsplit (q' * R16C.ustar n * q % 3 ^ n) (p' * q % 3 ^ n)
        (hlt (q' * R16C.ustar n * q)) (hlt (p' * q)) e2
      rw [hcross] at hs1
      omega

/-- KERNEL RECEIPT: the level-8 core of the pin `−1` is 6118 (through `R8C.cutModB`). -/
theorem riderCore_pin_one_eight : R10B.riderCore 1 1 8 = 6118 :=
  R16A.core_of_level 1 1 8 6118 (by decide)
    (R16A.level_of_mod 1 1 8 6118 (R8C.cutModB (3 ^ 7) 7 8) (by omega)
      ((R10B.e_stab 8 (by decide)).trans (R8C.e_mod_modPow 7 8 (by omega))) (by decide))

/-- KERNEL RECEIPT: the core 443 locks the head 5 (the rider `+1`) through level 8, read through
the modular arithmetic of the lane. -/
theorem lock_level_eight_receipt : ∀ s : Nat, s ≤ 8 → 1 ≤ s →
    (2 * 443 * R16C.ustarMod s + 9) % 3 ^ s = 10 % 3 ^ s := by decide

/-- The core 443 locks the head 5 through level 8. -/
theorem lock_level_eight_plus_one : LockLevel 8 5 443 := by
  intro s hs h8
  rw [← R16C.ustarMod_eq s hs]
  exact lock_level_eight_receipt s h8 hs

/-- EVERY PIN WITNESS AT LEVEL 8 IS LARGE: a core locking the head 1 (the pin `−7`) through
level 8 is at least 3460, the level-8 core of the pin (`R17C.riderCore_pin_seven_eight`). -/
theorem pin_witness_level_eight_one (u : Nat) (h : LockLevel 8 1 u) : 3460 ≤ u := by
  have hthin : R10B.ThinLevel 1 7 8 u := by
    have h8 := h 8 (by decide) (by decide)
    rw [ustar_eq_mod 8] at h8
    have hmul : (2 * u) * (e (8 - 1) % 3 ^ 8) % 3 ^ 8 = (2 * u) * e (8 - 1) % 3 ^ 8 :=
      R16C.mod_mul_congr (3 ^ 8) (2 * u) (e (8 - 1) % 3 ^ 8) (e (8 - 1)) (Nat.mod_mod _ _)
    rw [add_congr_left' (3 ^ 8) ((2 * u) * (e (8 - 1) % 3 ^ 8)) ((2 * u) * e (8 - 1)) 9 hmul] at h8
    rw [R10B.level_one_iff]
    have hsum : 2 * u * e (8 - 1) + 7 + 2 = 2 * u * e (8 - 1) + 9 := by omega
    have h' : (2 * u * e (8 - 1) + 7 + 2) % 3 ^ 8 = (0 + 2 * 1) % 3 ^ 8 := by
      rw [hsum]
      exact h8
    simpa using R16C.add_cancel_mod (3 ^ 8) (2 * u * e (8 - 1) + 7) 0 (2 * 1) (three_pow_pos 8) h'
  have hm := (R10B.level_iff_core 1 7 8 u).mp hthin
  rw [R17C.riderCore_pin_seven_eight] at hm
  calc 3460 = u % 3 ^ 8 := hm.symm
    _ ≤ u := Nat.mod_le u (3 ^ 8)

/-- A core locking the head 4 (the pin `−1`) through level 8 is at least 6118. -/
theorem pin_witness_level_eight_four (u : Nat) (h : LockLevel 8 4 u) : 6118 ≤ u := by
  have hthin : R10B.ThinLevel 1 1 8 u := by
    have h8 := h 8 (by decide) (by decide)
    rw [ustar_eq_mod 8] at h8
    have hmul : (2 * u) * (e (8 - 1) % 3 ^ 8) % 3 ^ 8 = (2 * u) * e (8 - 1) % 3 ^ 8 :=
      R16C.mod_mul_congr (3 ^ 8) (2 * u) (e (8 - 1) % 3 ^ 8) (e (8 - 1)) (Nat.mod_mod _ _)
    rw [add_congr_left' (3 ^ 8) ((2 * u) * (e (8 - 1) % 3 ^ 8)) ((2 * u) * e (8 - 1)) 9 hmul] at h8
    rw [R10B.level_one_iff]
    have hsum : 2 * u * e (8 - 1) + 1 + 8 = 2 * u * e (8 - 1) + 9 := by omega
    have h' : (2 * u * e (8 - 1) + 1 + 8) % 3 ^ 8 = (0 + 2 * 4) % 3 ^ 8 := by
      rw [hsum]
      exact h8
    simpa using R16C.add_cancel_mod (3 ^ 8) (2 * u * e (8 - 1) + 1) 0 (2 * 4) (three_pow_pos 8) h'
  have hm := (R10B.level_iff_core 1 1 8 u).mp hthin
  rw [riderCore_pin_one_eight] at hm
  calc 6118 = u % 3 ^ 8 := hm.symm
    _ ≤ u := Nat.mod_le u (3 ^ 8)

/-- THE LEVEL-8 SEPARATION OF THE HEADS: the head 5 (the rider `+1`, not a pin) is locked
through level 8 by the core 443, while every core locking a pin head through level 8 is at
least 3460.  `MahlerSharp` excludes six heads, `NoNaturalPin` two; at level 8 the exclusion of
the pin heads has witnesses of height at least 3460 and the exclusion of the head 5 has the
witness 443. -/
theorem level_eight_separation :
    LockLevel 8 5 443 ∧ ∀ u : Nat, u < 3460 → ¬ (LockLevel 8 1 u ∨ LockLevel 8 4 u) := by
  refine ⟨lock_level_eight_plus_one, ?_⟩
  intro u hu h
  rcases h with h | h
  · have := pin_witness_level_eight_one u h
    omega
  · have := pin_witness_level_eight_four u h
    omega

/-! ### Part 5 — the u* socket -/

/-- The digits of the `u*`-multiple of 0 vanish. -/
theorem udigit_zero (w : Nat) : R16C.udigit 0 w = 0 := by
  rw [R16C.udigit_mul, R11A.uStarMulDigit_zero]

/-- REFUTED VARIANT: the socket with the bound `0 ≤ j` is false; its smallest counterexample
is j = 0 (every digit of `0 · u*` is 0). -/
theorem refuted_ustar_socket_zero : ¬ (∀ j : Nat, ∃ w : Nat, R16C.udigit j w = 2) := by
  intro h
  obtain ⟨w, hw⟩ := h 0
  rw [udigit_zero] at hw
  omega

/-- KERNEL RECEIPT: the digits 0 .. 17 of `567 · u*` avoid the digit 2 (read through the modular
arithmetic of the lane). -/
theorem no_death_567_seventeen : ∀ w : Nat, w ≤ 17 → R16C.udigitMod 567 w ≠ 2 := by decide

/-- REFUTED VARIANT: the socket with the death level bounded by 17 (the bound of the kernel
receipt `R16C.extinction_receipt_501`) is false; its smallest counterexample is j = 567 (its
death level is 18; exact arithmetic: every `j < 567` dies at a level ≤ 17). -/
theorem refuted_socket_seventeen :
    ¬ (∀ j : Nat, 1 ≤ j → ∃ w : Nat, w ≤ 17 ∧ R16C.udigit j w = 2) := by
  intro h
  obtain ⟨w, hw17, hw⟩ := h 567 (by decide)
  rw [← R16C.udigitMod_eq] at hw
  exact no_death_567_seventeen w hw17 hw

/-- REFUTED VARIANT: the socket with the death level bounded by 60 is false; its smallest
counterexample is the champion j = 68728276381 (death level 61, `R16C.champion_receipts`). -/
theorem refuted_socket_sixty :
    ¬ (∀ j : Nat, 1 ≤ j → ∃ w : Nat, w ≤ 60 ∧ R16C.udigit j w = 2) := by
  intro h
  obtain ⟨w, hw60, hw⟩ := h 68728276381 (by decide)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := R16C.champion_receipts
  exact h11 w (by omega) hw

/-- The status of the socket: it is the absence of positive riders (lane), it gives the gate
with the bridge (lane) and with the residual ghost compression (new); the gate does not imply it
by any theorem of the lane. -/
theorem ustar_socket_status :
    (R16C.UstarSocket ↔ ¬ ∃ j : Nat, 1 ≤ j ∧ R16C.InStrata j) ∧
      (R16C.UstarSocket → R16C.ShadowCoreRides → R1D.Gate) ∧
      (R16C.UstarSocket → R16A.ResidualGhostCompression → R1D.Gate) ∧
      (R16C.UstarSocket → R18D.ScaledCompression → R1D.Gate) :=
  ⟨R16C.ustar_socket_iff_no_rider, fun hs hb => R16C.gate_of_socket_of_bridge hb hs,
    gate_of_ustar_socket_and_residual_ghost, gate_of_ustar_socket_and_scaled_compression⟩

/-! ### Part 6 — the exp-window law -/

/-- THE EXP-WINDOW LAW IS THE STABILIZED DECIMATION: the clauses (ii) and (iii) of
`StabilizedDecimation` are theorems of the lane (`R16C.head_contact`, `R16C.step_law`). -/
theorem exp_window_law_iff_stabilized : R16C.ExpWindowLaw ↔ R16C.StabilizedDecimation :=
  ⟨R16C.m_strata_decimation_stabilized, fun h => h.1⟩

/-- REFUTED VARIANT: the exp-window law without the depth bound `w ≤ s` is false; its smallest
counterexample is `(w, s, m) = (2, 0, 1)`: row 2 of `4 ^ 1 = 11₃` is 0, the read of the window
`ustarL 0 · 1 = 1` is `PhiExp 2 1 = 1`. -/
theorem refuted_exp_window_without_depth :
    ¬ (∀ w s : Nat, 1 ≤ w → ∀ m : Nat,
      d w (4 ^ m) = R16C.PhiExp w ((R16C.ustarL s * m) % 3 ^ (w + 1))) := by
  intro h
  have h2 := h 2 0 (by decide) 1
  revert h2
  decide

/-! ### Part 7 — the negative lane -/

/-- The negative lane is empty exactly when no positive integer is a negative-lane survivor. -/
theorem negative_lane_empty_iff :
    R17A.NegativeLaneEmpty ↔ ∀ m : Nat, 0 < m → ¬ R17A.NegShadowed m := by
  constructor
  · intro h m hm hneg
    obtain ⟨p, hp⟩ := h m hm
    exact hneg p hp
  · intro h m hm
    apply Classical.byContradiction
    intro hc
    exact h m hm (fun p hp => hc ⟨p, hp⟩)

/-- REFUTED VARIANT: the negative lane with the bound `0 ≤ m` is false; its smallest
counterexample is m = 0 (the integer 0 is a point of E through both signs). -/
theorem refuted_negative_lane_zero : ¬ (∀ m : Nat, ∃ p : Nat, R17A.digit3Inv m p = 2) := by
  intro h
  obtain ⟨p, hp⟩ := h 0
  exact R17A.negShadowed_zero p hp

/-- THE OPEN PART OF THE NEGATIVE LANE IS THE CLASS `t ≡ 2 [3]`: `m = 3 ^ a · t` with
`t ≡ 1 [3]` dies on the negative lane at row `a + 1` (`R17A.gate_kill_neg`), so the emptiness of
the lane is a statement about the class `t ≡ 2` only. -/
theorem negative_lane_hard_family :
    R17A.NegativeLaneEmpty ↔
      ∀ a t : Nat, t % 3 = 2 → ∃ p : Nat, R17A.digit3Inv (3 ^ a * t) p = 2 := by
  constructor
  · intro h a t ht
    exact h (3 ^ a * t) (Nat.mul_pos (three_pow_pos a) (by omega))
  · intro h m hm
    obtain ⟨hspec, hunit⟩ := v3_spec m hm
    have hu : m / 3 ^ v3 m % 3 ≠ 0 := hunit
    rcases R10B.mod_three_cases (m / 3 ^ v3 m) with h0 | h1 | h2
    · exact absurd h0 hu
    · refine ⟨v3 m + 1, ?_⟩
      have hk := R17A.gate_kill_neg (v3 m) (m / 3 ^ v3 m) h1
      rw [← hspec] at hk
      exact hk
    · have hex := h (v3 m) (m / 3 ^ v3 m) h2
      rw [← hspec] at hex
      exact hex

/-- THE POSITIVE FACE OF THE GATE: every exponent `3 ^ a · t` with `t ≡ 1 [3]` other than the
two paid exponents 1 and 4 owns the digit 2 (the exponents with `t ≡ 2 [3]` die at row `a + 1`
by `R17A.gate_kill_pos`). -/
def PositiveFace : Prop :=
  ∀ a t : Nat, t % 3 = 1 → 3 ^ a * t ≠ 1 → 3 ^ a * t ≠ 4 → ∃ p : Nat, d p (4 ^ (3 ^ a * t)) = 2

/-- THE GATE IS ITS POSITIVE FACE. -/
theorem gate_iff_positive_face : R1D.Gate ↔ PositiveFace := by
  constructor
  · intro hG a t ht h1 h4
    by_cases hK : 5 ≤ 3 ^ a * t
    · exact R1D.exists_digit_of_not_quiet _ (hG _ hK)
    · have ht1 : 1 ≤ t := by omega
      have hlow : 3 ^ a * t < 5 := by omega
      rcases Nat.lt_or_ge a 2 with ha | ha
      · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
        · rw [Nat.pow_zero, Nat.one_mul] at hlow h1 h4
          omega
        · rw [Nat.pow_one] at hlow h1 h4
          have ht1' : t = 1 := by omega
          subst ht1'
          have hK3 : 3 ^ 1 * 1 = 3 := by decide
          rw [hK3]
          exact R1D.exists_digit_of_not_quiet (4 ^ 3) R4D.loud_three
      · have h9 : 9 ≤ 3 ^ a := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide : 1 ≤ 3) ha
        have hmul : 3 ^ a * 1 ≤ 3 ^ a * t := Nat.mul_le_mul_left _ ht1
        rw [Nat.mul_one] at hmul
        omega
  · intro hF K hK hq
    obtain ⟨hspec, hunit⟩ := v3_spec K (by omega)
    have hu : K / 3 ^ v3 K % 3 ≠ 0 := hunit
    rcases R10B.mod_three_cases (K / 3 ^ v3 K) with h0 | h1 | h2
    · exact absurd h0 hu
    · obtain ⟨p, hp⟩ := hF (v3 K) (K / 3 ^ v3 K) h1 (by rw [← hspec]; omega) (by rw [← hspec]; omega)
      rw [← hspec] at hp
      exact hq p hp
    · refine hq (v3 K + 1) ?_
      have hk := R17A.gate_kill_pos (v3 K) (K / 3 ^ v3 K) h2
      rw [← hspec] at hk
      exact hk

/-- A NEGATIVE SURVIVOR GIVES DEEP CLEAN PREFIXES, AND NOTHING MORE: if `n ≥ 1` is a point of E
through the negative lane, then for every level `L` the positive exponent `3 ^ L − n` (at least
5 once `n ≤ 3 ^ L − 5`) has a power clean through row `L`.  The lane proves the existence of
such deep clean prefixes unconditionally (`R5C.small_deep_exist`), so a negative survivor adds
nothing the lane does not know: this is why no implication from the negative lane to the gate is
available. -/
theorem neg_shadowed_mirror_deep (n : Nat) (hn : 0 < n) (hneg : R17A.NegShadowed n) :
    ∀ L : Nat, n ≤ 3 ^ L - 5 → 5 ≤ 3 ^ L - n ∧ ∀ p : Nat, p ≤ L → d p (4 ^ (3 ^ L - n)) ≠ 2 := by
  intro L hL
  have hlt : n < 3 ^ L := by have := three_pow_pos L; omega
  constructor
  · omega
  · intro p hp
    have hmir := R17A.shadow_mirror_prefix (3 ^ L - n) L (by omega) p hp
    rw [show 3 ^ L - (3 ^ L - n) = n from by omega] at hmir
    rw [← hmir]
    exact hneg p

/-- A POSITIVE SHADOW GIVES NEGATIVE-LANE CLEAN PREFIXES: for every level `L` above the shadow
`m`, the mirror `3 ^ L − m` has no digit 2 on the negative lane through row `L`. -/
theorem shadow_mirror_negative (m : Nat) (hm : 0 < m) (hsh : R4D.Shadow m) :
    ∀ L : Nat, m < 3 ^ L → ∀ p : Nat, p ≤ L → R17A.digit3Inv (3 ^ L - m) p ≠ 2 := by
  intro L hL p hp
  rw [R17A.shadow_mirror_prefix m L hL p hp]
  exact hsh p

/-- THE INTEGER CLASSIFICATION IS THE CONJUNCTION OF THE GATE AND THE EMPTY NEGATIVE LANE. -/
theorem classification_iff_gate_and_negative :
    (∀ (s m : Nat), R17A.intShadowed s m ↔ ((s = 0 ∨ s = 1) ∧ m = 0) ∨ (s = 0 ∧ (m = 1 ∨ m = 4))) ↔
      (R1D.Gate ∧ R17A.NegativeLaneEmpty) := by
  rw [R17A.integer_classification_iff, R17A.gate_iff_exists_digit]

/-- The status of the negative lane: its open part is the class `t ≡ 2 [3]`, the open part of
the gate the class `t ≡ 1 [3]`; the integer classification is the conjunction of the two. -/
theorem negative_lane_status :
    (R17A.NegativeLaneEmpty ↔ ∀ a t : Nat, t % 3 = 2 → ∃ p : Nat, R17A.digit3Inv (3 ^ a * t) p = 2) ∧
      (R1D.Gate ↔ PositiveFace) ∧
      ((∀ (s m : Nat), R17A.intShadowed s m ↔ ((s = 0 ∨ s = 1) ∧ m = 0) ∨ (s = 0 ∧ (m = 1 ∨ m = 4))) ↔
        (R1D.Gate ∧ R17A.NegativeLaneEmpty)) :=
  ⟨negative_lane_hard_family, gate_iff_positive_face, classification_iff_gate_and_negative⟩

/-! ### Part 8 — the exact row primitives -/

/-- THE CHAIN OF THE EXACT ROW PRIMITIVES. -/
theorem row_exact_chain :
    (R17B.RowExact 5 → R17B.RowExact 6) ∧ (R17B.RowExact 6 → R17B.RowExact 7) ∧
      (R17B.RowExact 6 → R17B.monoRowPrim729) ∧ (R17B.RowExact 7 → R17B.monoRowPrim2187) :=
  ⟨R17B.rowExact_six_of_five, R17B.rowExact_seven_of_six, R17B.mono729_of_exact6, R17B.mono2187_of_exact7⟩

/-- THE MONOLITH'S SHRUNK ROW INPUTS ARE CONSEQUENCES OF THE GATE. -/
theorem mono_row_prim_of_gate (hG : R1D.Gate) : R17B.monoRowPrim729 ∧ R17B.monoRowPrim2187 :=
  ⟨R17B.mono729_of_exact6 (R17B.rowExact_of_gate hG 6 (by decide)),
   R17B.mono2187_of_exact7 (R17B.rowExact_of_gate hG 7 (by decide))⟩

/-- THE STATUS OF THE EXACT ROW PRIMITIVES: consequences of the gate at every level `n ≥ 5`;
`RowExact 5` gives the gate with the tower primitive. -/
theorem row_exact_status :
    (∀ n : Nat, 5 ≤ n → R1D.Gate → R17B.RowExact n) ∧
      (R17B.RowExact 5 → R15A.tailF_tower_primitive → R1D.Gate) :=
  ⟨fun n hn hG => R17B.rowExact_of_gate hG n hn, fun h1 h2 => R17B.exact_row_tower h2 h1⟩

/-! ### Part 8b — the exact tower half (round 19b) -/

/-- THE EXACT TOWER HALF IS A CONSEQUENCE OF THE GATE (r19b): a tower-family exponent
`3 ^ s * core` (`s ≥ 1`, core ≡ 4 or 7 modulo 9) is at least 12. -/
theorem tower_half_of_gate (hG : R1D.Gate) : R19B.TowerHalf := R19B.tower_half_of_gate hG

/-- ROW EXACT 5 AND THE EXACT TOWER HALF ARE THE GATE (r19b, restated for the audit). -/
theorem gate_of_row_exact_five_and_tower_half (hRow : R17B.RowExact 5)
    (hT : R19B.TowerHalf) : R1D.Gate := R19B.gate_of_row_and_tower_half hRow hT

/-- THE DECOMPOSITION OF THE GATE INTO ITS TWO HALVES: `Gate ↔ RowExact 5 ∧ TowerHalf`. -/
theorem gate_iff_row_exact_five_and_tower_half :
    R1D.Gate ↔ R17B.RowExact 5 ∧ R19B.TowerHalf := R19B.gate_iff_row_and_tower_half

/-- The corrected tower primitive is the tower half. -/
theorem tower_half_iff_primitive_exact : R19B.TowerHalf ↔ R19B.TowerPrimitiveExact :=
  R19B.tower_primitive_exact_iff.symm

/-- The verbatim primitive of the monolith implies the exact tower half (r19b). -/
theorem tower_half_of_verbatim (h : R15A.tailF_tower_primitive) : R19B.TowerHalf :=
  R19B.tower_half_of_primitive_exact (R19B.tower_primitive_exact_of_verbatim h)

/-- The two phrasings of the no-dust statement coincide. -/
theorem no_dodging_core_iff_no_tower_dust : R19B.NoDodgingCore ↔ R19B.NoTowerDust :=
  R19B.no_dodging_core_iff

/-- THE STATUS OF THE TOWER HALF: a consequence of the gate; a sufficient pair with `RowExact 5`
(the two halves of the gate); implied by the verbatim primitive; the no-dust statement is a
different claim, of which no implication to the tower half is proved. -/
theorem tower_half_status :
    (R1D.Gate → R19B.TowerHalf) ∧
      ((R17B.RowExact 5 ∧ R19B.TowerHalf) → R1D.Gate) ∧
      (R15A.tailF_tower_primitive → R19B.TowerHalf) ∧
      (R19B.NoDodgingCore ↔ R19B.NoTowerDust) :=
  ⟨tower_half_of_gate, fun h => gate_of_row_exact_five_and_tower_half h.1 h.2,
    tower_half_of_verbatim, no_dodging_core_iff_no_tower_dust⟩

/-! ### Part 9 — the implication graph and the sufficient pairs -/

/-- THE HYPOTHESIS GRAPH of rounds 16c to 19 as one theorem: every proved implication between the
hypotheses of the list, the gate and each other. -/
theorem hypothesis_graph :
    (∀ u : Nat, R18D.RelativeLock u ↔ R16A.GhostRay u) ∧
    (R18D.ScaledCompression ↔ R16A.ResidualGhostCompression) ∧
    (R1D.Gate → R16A.ResidualGhostCompression) ∧
    (R1D.Gate → R18D.ScaledCompression) ∧
    (R1D.Gate → R16C.ShadowCoreRides) ∧
    (R1D.Gate → R16C.BankedWalls) ∧
    (∀ n : Nat, 5 ≤ n → R1D.Gate → R17B.RowExact n) ∧
    (R1D.Gate → R17B.monoRowPrim729) ∧
    (R1D.Gate → R17B.monoRowPrim2187) ∧
    (R1D.Gate → R19B.TowerHalf) ∧
    (R1D.Gate ↔ R17B.RowExact 5 ∧ R19B.TowerHalf) ∧
    (R19B.TowerHalf ↔ R19B.TowerPrimitiveExact) ∧
    (R19B.NoDodgingCore ↔ R19B.NoTowerDust) ∧
    (R16C.UstarIrrational → R18D.MahlerSharp) ∧
    (R18D.MahlerSharp → R12B.NoThinCore) ∧
    (R12B.NoThinCore → R16B.NoNaturalPin) ∧
    (R18D.MahlerSharp → R16B.NoNaturalPin) ∧
    (R16C.UstarIrrational → R12B.NoThinCore) ∧
    (R16C.UstarIrrational → R16B.NoNaturalPin) ∧
    (R16C.UstarIrrational → ∀ u : Nat, ¬ R16A.GhostRay u) ∧
    (R16C.UstarIrrational → ∀ u : Nat, ¬ R18D.RelativeLock u) ∧
    (R18D.MahlerSharp → ∀ u : Nat, ¬ 3 ∣ u → ¬ R16A.GhostRay u) ∧
    (R16C.ExpWindowLaw ↔ R16C.StabilizedDecimation) ∧
    (R16C.UstarSocket ↔ ¬ ∃ j : Nat, 1 ≤ j ∧ R16C.InStrata j) ∧
    (R17B.RowExact 5 → R17B.RowExact 6) ∧
    (R17B.RowExact 6 → R17B.RowExact 7) ∧
    (R17B.RowExact 6 → R17B.monoRowPrim729) ∧
    (R17B.RowExact 7 → R17B.monoRowPrim2187) ∧
    (R17A.NegativeLaneEmpty ↔ ∀ a t : Nat, t % 3 = 2 → ∃ p : Nat, R17A.digit3Inv (3 ^ a * t) p = 2) ∧
    (R1D.Gate ↔ PositiveFace) ∧
    ((∀ (s m : Nat), R17A.intShadowed s m ↔ ((s = 0 ∨ s = 1) ∧ m = 0) ∨ (s = 0 ∧ (m = 1 ∨ m = 4))) ↔
      (R1D.Gate ∧ R17A.NegativeLaneEmpty)) ∧
    (R18D.MahlerSharp → R18D.ScaledCompression → R1D.Gate) ∧
    (R18D.MahlerSharp → R16A.ResidualGhostCompression → R1D.Gate) ∧
    (R16A.ResidualGhostCompression → R16B.NoNaturalPin → R1D.Gate) ∧
    (R16B.StaircaseLaw → R16A.ResidualGhostCompression → R1D.Gate) ∧
    (R16B.NoNaturalPin → R6A.UstarLane → R1D.Gate) ∧
    (R17B.RowExact 5 → R15A.tailF_tower_primitive → R1D.Gate) ∧
    (R15A.tailF_tower_primitive → R19B.TowerPrimitiveExact) ∧
    (R6A.ParityStaircaseLane → R6A.UstarLane → R1D.Gate) ∧
    (R16A.ResidualGhostCompression → ∀ K : Nat, 500 < K → R4D.Shadow K → R16C.InStrata (K / 3 ^ v3 K)) ∧
    (R16C.UstarSocket → R16C.ShadowCoreRides → R1D.Gate) ∧
    (R16C.UstarSocket → R16A.ResidualGhostCompression → R1D.Gate) ∧
    (R16C.UstarSocket → R18D.ScaledCompression → R1D.Gate) ∧
    (R16C.UstarIrrational → R16A.ResidualGhostCompression → R1D.Gate) ∧
    (R16C.UstarIrrational → R18D.ScaledCompression → R1D.Gate) ∧
    (R16C.UstarIrrational → R6A.UstarLane → R1D.Gate) ∧
    (R16A.Head4Fire → R16A.Head1Fire → R16A.ResidualGhostCompression → R1D.ErdosTernary2) :=
  ⟨relative_lock_iff_ghost_ray, scaled_compression_iff_residual_ghost, R17C.rgc_of_gate,
    scaled_compression_of_gate, shadow_core_rides_of_gate, banked_walls_of_gate,
    fun n hn hG => R17B.rowExact_of_gate hG n hn,
    fun hG => (mono_row_prim_of_gate hG).1, fun hG => (mono_row_prim_of_gate hG).2,
    tower_half_of_gate, gate_iff_row_exact_five_and_tower_half, tower_half_iff_primitive_exact,
    no_dodging_core_iff_no_tower_dust,
    ustar_irrational_implies_mahler_sharp, mahler_sharp_implies_no_thin_core,
    R17C.no_natural_pin_of_no_thin_core, mahler_sharp_implies_no_natural_pin,
    ustar_irrational_implies_no_thin_core, ustar_irrational_implies_no_natural_pin,
    ustar_irrational_no_ghost, fun Hirr u => ustar_irrational_excludes_lock Hirr u,
    mahler_sharp_no_ghost, exp_window_law_iff_stabilized, R16C.ustar_socket_iff_no_rider,
    R17B.rowExact_six_of_five, R17B.rowExact_seven_of_six, R17B.mono729_of_exact6,
    R17B.mono2187_of_exact7, negative_lane_hard_family, gate_iff_positive_face,
    classification_iff_gate_and_negative, R18D.gate_of_mahler_and_compression,
    gate_of_mahler_and_residual_ghost, R17C.gate_of_rgc_and_no_natural_pin,
    R17C.gate_of_staircase_and_rgc, R17C.gate_of_ustar_lane_and_no_natural_pin,
    fun h1 h2 => R17B.exact_row_tower h2 h1, R19B.tower_primitive_exact_of_verbatim,
    fun h1 h2 => R16A.gate_iff_stair_ustar.mpr ⟨h1, h2⟩, core_rides_of_rgc,
    fun hs hb => R16C.gate_of_socket_of_bridge hb hs,
    gate_of_ustar_socket_and_residual_ghost, gate_of_ustar_socket_and_scaled_compression,
    gate_of_ustar_irrational_and_residual_ghost, gate_of_ustar_irrational_and_scaled_compression,
    gate_of_ustar_irrational_and_ustar_lane, R16A.full_erdos_of_six_exclusions⟩

/-- THE SUFFICIENT PAIRS OF THE GATE: the smallest conjunctions of hypotheses of the list (and
of the earlier lists) that imply the gate, each with its theorem.  No single hypothesis of the
list is proved to imply the gate. -/
theorem sufficient_pairs :
    ((R18D.MahlerSharp ∧ R18D.ScaledCompression) → R1D.Gate) ∧
    ((R18D.MahlerSharp ∧ R16A.ResidualGhostCompression) → R1D.Gate) ∧
    ((R16A.ResidualGhostCompression ∧ R16B.NoNaturalPin) → R1D.Gate) ∧
    ((R16B.StaircaseLaw ∧ R16A.ResidualGhostCompression) → R1D.Gate) ∧
    ((R17B.RowExact 5 ∧ R15A.tailF_tower_primitive) → R1D.Gate) ∧
    ((R17B.RowExact 5 ∧ R19B.TowerHalf) → R1D.Gate) ∧
    ((R6A.ParityStaircaseLane ∧ R6A.UstarLane) → R1D.Gate) ∧
    ((R16C.UstarSocket ∧ R16C.ShadowCoreRides) → R1D.Gate) ∧
    ((R16C.UstarSocket ∧ R16A.ResidualGhostCompression) → R1D.Gate) ∧
    ((R16C.UstarSocket ∧ R18D.ScaledCompression) → R1D.Gate) ∧
    ((R16C.UstarIrrational ∧ R16A.ResidualGhostCompression) → R1D.Gate) ∧
    ((R16C.UstarIrrational ∧ R18D.ScaledCompression) → R1D.Gate) ∧
    ((R16C.UstarIrrational ∧ R6A.UstarLane) → R1D.Gate) ∧
    ((R16A.ResidualGhostCompression ∧ R12B.NoThinCore) → R1D.Gate) :=
  ⟨fun h => R18D.gate_of_mahler_and_compression h.1 h.2,
    fun h => gate_of_mahler_and_residual_ghost h.1 h.2,
    fun h => R17C.gate_of_rgc_and_no_natural_pin h.1 h.2,
    fun h => R17C.gate_of_staircase_and_rgc h.1 h.2,
    fun h => R17B.exact_row_tower h.2 h.1,
    fun h => gate_of_row_exact_five_and_tower_half h.1 h.2,
    fun h => R16A.gate_iff_stair_ustar.mpr h,
    fun h => R16C.gate_of_socket_of_bridge h.2 h.1,
    fun h => gate_of_ustar_socket_and_residual_ghost h.1 h.2,
    fun h => gate_of_ustar_socket_and_scaled_compression h.1 h.2,
    fun h => gate_of_ustar_irrational_and_residual_ghost h.1 h.2,
    fun h => gate_of_ustar_irrational_and_scaled_compression h.1 h.2,
    fun h => gate_of_ustar_irrational_and_ustar_lane h.1 h.2,
    fun h => R17C.gate_of_rgc_and_no_thin_core h.1 h.2⟩

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms ustar_eq_mod
#print axioms nat_mod_eq_of_int_dvd_sub
#print axioms thin_core_free
#print axioms three_pow_997_bounds
#print axioms kill_2187
#print axioms not_shadow_2187
#print axioms cantorian_wall_lane_strict
#print axioms wall_2187
#print axioms banked_walls_mono
#print axioms banked_walls_of_gate
#print axioms refuted_banked_walls
#print axioms refuted_banked_walls_from_one
#print axioms refuted_banked_walls_from_four
#print axioms witness_factor_head
#print axioms witness_cast
#print axioms witness_factor_cast
#print axioms lock_congr
#print axioms relative_lock_congr
#print axioms ghost_ray_of_relative_lock
#print axioms relative_lock_iff_ghost_ray
#print axioms residual_ghost_of_scaled_compression
#print axioms scaled_compression_iff_residual_ghost
#print axioms scaled_compression_of_gate
#print axioms ustar_rational_of_lock
#print axioms ustar_irrational_excludes_lock
#print axioms ustar_rational_of_thin
#print axioms ustar_irrational_implies_no_thin_core
#print axioms ustar_irrational_implies_no_natural_pin
#print axioms ustar_irrational_implies_mahler_sharp
#print axioms ustar_irrational_no_ghost
#print axioms mahler_sharp_implies_no_thin_core
#print axioms mahler_sharp_implies_no_natural_pin
#print axioms mahler_sharp_no_ghost
#print axioms pin_rides_strata
#print axioms core_rides_of_rgc
#print axioms gate_of_ustar_socket_and_residual_ghost
#print axioms gate_of_ustar_socket_and_scaled_compression
#print axioms gate_of_ustar_irrational_and_residual_ghost
#print axioms gate_of_ustar_irrational_and_scaled_compression
#print axioms gate_of_ustar_irrational_and_ustar_lane
#print axioms gate_of_mahler_and_residual_ghost
#print axioms shadow_core_rides_of_gate
#print axioms lock_level_of_rider
#print axioms rat_level_of_lock_level
#print axioms rat_level_unit
#print axioms rat_level_unique
#print axioms riderCore_pin_one_eight
#print axioms lock_level_eight_receipt
#print axioms lock_level_eight_plus_one
#print axioms pin_witness_level_eight_one
#print axioms pin_witness_level_eight_four
#print axioms level_eight_separation
#print axioms refuted_ustar_socket_zero
#print axioms refuted_socket_seventeen
#print axioms refuted_socket_sixty
#print axioms ustar_socket_status
#print axioms exp_window_law_iff_stabilized
#print axioms refuted_exp_window_without_depth
#print axioms negative_lane_empty_iff
#print axioms refuted_negative_lane_zero
#print axioms negative_lane_hard_family
#print axioms gate_iff_positive_face
#print axioms classification_iff_gate_and_negative
#print axioms neg_shadowed_mirror_deep
#print axioms shadow_mirror_negative
#print axioms negative_lane_status
#print axioms row_exact_chain
#print axioms mono_row_prim_of_gate
#print axioms row_exact_status
#print axioms tower_half_of_gate
#print axioms gate_of_row_exact_five_and_tower_half
#print axioms gate_iff_row_exact_five_and_tower_half
#print axioms tower_half_iff_primitive_exact
#print axioms tower_half_of_verbatim
#print axioms no_dodging_core_iff_no_tower_dust
#print axioms tower_half_status
#print axioms hypothesis_graph
#print axioms sufficient_pairs

end R19C
