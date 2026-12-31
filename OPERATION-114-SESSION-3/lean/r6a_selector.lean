/-
r6a_selector.lean — SELECTOR ROUND r6a — THE FOUR-CASE SELECTOR OF THE MONOLITH IN CORE LEAN
(Operation 114, session 3).

The monolith `GSTShadowSelector.lean` routes every exponent m ≥ 5 into one of four cases and
assembles the comparator from three lane citations and one socket; every proof body of the monolith
is a placeholder.  This file ports the selector into Lean core on the lane vocabulary and proves
everything that does not depend on a lane hypothesis.  The integer ring ℤ of the monolith is avoided:
the thin lock carries its sign as a natural number (Section 2).

Lean 4.33.0-rc2 core only (imports `r4a_kill` for the window law and the search for the first
digit 2, and `r4d_element` for the shadow vocabulary and the level-8 table; both sort before this
file).
No placeholders, no new axioms, no kernel-bypass tactics, no kernel evaluation beyond the closed
constant 3 ^ 7 = 2187.

Vocabulary of the lane.  `d p x = x / 3 ^ p % 3`; `e s = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)` is the tower
coefficient `c s` of the monolith; `v3` is the 3-adic valuation of spine.lean; `R4D.Shadow m` is the
monolith's `EternallyShadowed m` (no ternary digit of 4 ^ m equals 2); `R4D.level8` is the 128-entry
level-8 survivor table.

Contents.
  Section 1 — the covered anchor: `deg`, `deg_receipts`, `CoveredAnchor`, `anchor_c0_universal`,
  `anchor_four`, `anchor_one`, `anchor_covered_exists`, `anchorOf`, `anchorOf_spec`, `seam_fallback`.
  Section 2 — the thin lock and the four cases: `Thin` (sign convention below), `SixRider`,
  `PinnedRider`, `ClassKernelCase`, `SixExclusionCase`, `ParityStaircaseCase`, `UstarStratumCase`,
  the partition `selector_exactly_one`, the unconditional death `kernel_case_dead`.
  Section 3 — the lanes as named hypotheses (`ClassKernelLane`, `SixExclusionLane`,
  `ParityStaircaseLane`), the proved kernel arm with its exact fire row (`kernel_fire_row`,
  `kernel_lane`) and the dispatch `selector_dispatch`.
  Section 4 — the socket in core terms: `UstarClean`, `ustar_socket`, `ustarClean_iff`,
  `stratum_dead_of_socket`, and the unconditional equivalence `ustar_socket_iff` between the socket
  and the universal non-shadow statement.
  Section 5 — the assembly: `UstarLane`, `no_shadow_of_dispatch`, `shadow_set_of_dispatch`,
  `comparator_of_dispatch`, `comparator_of_socket`.

THE SIGN CONVENTION OF THE THIN LOCK.  `Thin s m' u` reads the integer congruence
`2 * u * Λ = -m'` (s = 1) resp. `2 * u * Λ = m'` (s = 0), level by level, where Λ is the tower
limit and `e (i - 1)` is its level-i representative: for every i ≥ 1,
  s = 1 (m' is ADDED to the product): 3 ^ i ∣ 2 * u * e (i - 1) + m',
  s = 0 (m' is SUBTRACTED):        2 * u * e (i - 1) ≡ m' [MOD 3 ^ i], i.e. 3 ^ i divides the
                                   integer difference 2 * u * e (i - 1) - m'.
The subtraction is written as a congruence because the truncated difference of ℕ would create
spurious solutions at small u.  The monolith's `ThinSolution m' u := ∀ i ≥ 1, 3 ^ i ∣ 2 * u * c (i - 1) - m'`
over ℤ (`c (i - 1) = e (i - 1)`, GSTTowerFire) is therefore `Thin 0 a u` for the integer rider
m' = +a and `Thin 1 a u` for m' = -a: the four non-pinned riders {+1, +7, -5, +5} are `SixRider`
`(s, m') ∈ {(0, 1), (0, 7), (1, 5), (0, 5)}` and the two pins {-7, -1} are `PinnedRider`
`(s, m') ∈ {(1, 7), (1, 1)}`.

Refuted forms (exact arithmetic, `../scripts/r6a_check.py`): the one-term form of the thin lock
over ℕ, `∀ i ≥ 1, 3 ^ i ∣ 2 * u * e (i - 1) + s * m'` with a natural sign `s` read as "added when
s = 1, subtracted when s = 0", does not subtract anything at s = 0 (the term `0 * m'` vanishes), and
writing the subtraction with the truncated difference of ℕ (`3 ^ i ∣ 2 * u * e (i - 1) - m'`)
creates spurious solutions.  Smallest counterexample to both readings, at level i = 1:
(s, m', u) = (0, 1, 0) — both forms give `3 ∣ 0`, the intended reading gives `3 ∤ 0 - 1`.  The
two-branch definition below is the exact form.

Every statement was checked with exact integer arithmetic (`../scripts/r6a_check.py`): 0 mismatches
on all 5 ≤ m < 20000 (the anchor statements on all m < 20000).
-/

import r4a_kill
import r4d_element

set_option maxHeartbeats 1000000

namespace R6A

/-! ### Section 1 — the covered anchor -/

/-- THE PAID SCALE of an anchor `c` (the least `d` with `4 ^ c < 3 ^ (d + 1)`), on the three
anchors `c ∈ {0, 1, 4}`: `deg 0 = 0` (1 < 3), `deg 1 = 1` (4 < 9), `deg 4 = 5` (256 < 729).  The
third equation is a catch-all arm; it is read only at `c = 4`. -/
def deg : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 5

/-- The three scale receipts: `deg 0 = 0`, `deg 1 = 1` and `deg 4 = 5`. -/
theorem deg_receipts : deg 0 = 0 ∧ deg 1 = 1 ∧ deg 4 = 5 := ⟨rfl, rfl, rfl⟩

/-- THE COVERED ANCHOR RELATION.  `CoveredAnchor m c k j` says that `m = c + 3 ^ k * j` with the
anchor `c ∈ {0, 1, 4}`, the exact scale `k = v3 (m - c)`, the paid scale reached (`deg c ≤ k`) and
`3 ∤ j`. -/
def CoveredAnchor (m c k j : Nat) : Prop :=
  m = c + 3 ^ k * j ∧ (c = 0 ∨ c = 1 ∨ c = 4) ∧ k = v3 (m - c) ∧ deg c ≤ k ∧ j % 3 ≠ 0

/-- THE c = 0 STRATUM IS UNIVERSAL.  Every `m ≥ 5` has the covered representation
`(c, k, j) = (0, v3 m, m / 3 ^ v3 m)`: `m = 3 ^ v3 m * (m / 3 ^ v3 m)` and the quotient is not
divisible by 3 (`v3_spec`). -/
theorem anchor_c0_universal (m : Nat) (hm : 5 ≤ m) :
    CoveredAnchor m 0 (v3 m) (m / 3 ^ v3 m) := by
  obtain ⟨h1, h2⟩ := v3_spec m (by omega)
  unfold CoveredAnchor
  refine ⟨?_, Or.inl rfl, ?_, Nat.zero_le _, h2⟩
  · rw [Nat.zero_add]
    exact h1
  · rfl

/-- The c = 4 representation is covered as soon as its scale reaches `deg 4 = 5`. -/
theorem anchor_four (m : Nat) (hm : 5 ≤ m) (hk : deg 4 ≤ v3 (m - 4)) :
    CoveredAnchor m 4 (v3 (m - 4)) ((m - 4) / 3 ^ v3 (m - 4)) := by
  obtain ⟨h1, h2⟩ := v3_spec (m - 4) (by omega)
  unfold CoveredAnchor
  refine ⟨?_, Or.inr (Or.inr rfl), rfl, hk, h2⟩
  omega

/-- The c = 1 representation is covered as soon as its scale reaches `deg 1 = 1`. -/
theorem anchor_one (m : Nat) (hm : 5 ≤ m) (hk : deg 1 ≤ v3 (m - 1)) :
    CoveredAnchor m 1 (v3 (m - 1)) ((m - 1) / 3 ^ v3 (m - 1)) := by
  obtain ⟨h1, h2⟩ := v3_spec (m - 1) (by omega)
  unfold CoveredAnchor
  refine ⟨?_, Or.inr (Or.inl rfl), rfl, hk, h2⟩
  omega

/-- THE COVERED ANCHOR DECOMPOSITION EXISTS.  Every `m ≥ 5` owns a covered representation
(the c = 0 stratum). -/
theorem anchor_covered_exists (m : Nat) (hm : 5 ≤ m) :
    ∃ c k j : Nat, CoveredAnchor m c k j :=
  ⟨0, v3 m, m / 3 ^ v3 m, anchor_c0_universal m hm⟩

/-- THE COMPUTABLE COVERED ANCHOR (the monolith's `anchorOf`): `c = 4` only when the scale
`v3 (m - 4)` reaches `deg 4 = 5`, else `c = 1` when `v3 (m - 1)` reaches `deg 1 = 1`, else `c = 0`
(always covered). -/
def anchorOf (m : Nat) : Nat :=
  if deg 4 ≤ v3 (m - 4) then 4
  else if deg 1 ≤ v3 (m - 1) then 1
  else 0

/-- THE SELECTOR SPEC.  `anchorOf m` is an anchor and its own representation is covered. -/
theorem anchorOf_spec (m : Nat) (hm : 5 ≤ m) :
    (anchorOf m = 0 ∨ anchorOf m = 1 ∨ anchorOf m = 4) ∧
      CoveredAnchor m (anchorOf m) (v3 (m - anchorOf m)) ((m - anchorOf m) / 3 ^ v3 (m - anchorOf m)) := by
  unfold anchorOf
  split
  · exact ⟨Or.inr (Or.inr rfl), anchor_four m hm (by assumption)⟩
  · split
    · exact ⟨Or.inr (Or.inl rfl), anchor_one m hm (by assumption)⟩
    · refine ⟨Or.inl rfl, ?_⟩
      simp only [Nat.sub_zero]
      exact anchor_c0_universal m hm

/-- THE SEAM, REPAIRED.  At the seam (`m ≡ 4 [MOD 9]` with `v3 (m - 4) < deg 4`) the anchor
maximizer `c = 4` is not covered; `anchorOf` falls back to `c = 1`: `m ≡ 1 [MOD 3]`, so
`1 ≤ v3 (m - 1)` and the c = 1 representation is covered. -/
theorem seam_fallback (m : Nat) (hm : 5 ≤ m) (h4 : m % 9 = 4) (hvk : v3 (m - 4) < deg 4) :
    anchorOf m = 1 ∧ CoveredAnchor m 1 (v3 (m - 1)) ((m - 1) / 3 ^ v3 (m - 1)) := by
  have hmod : m % 3 = 1 := by
    have h := Nat.mod_mod_of_dvd m (show (3 : Nat) ∣ 9 from by decide)
    rw [h4] at h
    omega
  have hsub : (m - 1) % 3 = 0 := by
    have hdm : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
    have hsplit : m - 1 = 3 * (m / 3) := by omega
    rw [hsplit]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 3 (m / 3))
  have hv1 : 1 ≤ v3 (m - 1) := by
    obtain ⟨n, hn⟩ : ∃ n, m - 1 = n + 1 := ⟨m - 2, by omega⟩
    have hn3 : (n + 1) % 3 = 0 := by rw [← hn]; exact hsub
    have hv := v3_of_dvd hn3
    rw [hn, hv]
    omega
  refine ⟨?_, anchor_one m hm hv1⟩
  unfold anchorOf
  split
  · rename_i hge
    exact absurd (Nat.lt_of_lt_of_le hvk hge) (Nat.lt_irrefl _)
  · split
    · rfl
    · rename_i h0
      exact absurd hv1 h0

/-! ### Section 2 — the thin lock and the four cases -/

/-- THE THIN LOCK (the monolith's `ThinSolution`, without ℤ; see the sign convention in the header).
`Thin s m' u`: for every level `i ≥ 1`, with `X = 2 * u * e (i - 1)`,
`s = 1`: `3 ^ i ∣ X + m'` (m' is added), `s = 0`: `X ≡ m' [MOD 3 ^ i]` (m' is subtracted). -/
def Thin (s : Nat) (m' : Nat) (u : Nat) : Prop :=
  ∀ i : Nat, 1 ≤ i →
    (s = 1 ∧ 3 ^ i ∣ 2 * u * e (i - 1) + m') ∨ (s = 0 ∧ 2 * u * e (i - 1) % 3 ^ i = m' % 3 ^ i)

/-- The four NON-PINNED riders of the monolith, `{+1, +7, -5, +5}`, as signed magnitudes
`(s, m')`: the integer rider `+a` is `(0, a)` and `-a` is `(1, a)` (see the header). -/
def SixRider (s m' : Nat) : Prop :=
  (s = 0 ∧ m' = 1) ∨ (s = 0 ∧ m' = 7) ∨ (s = 1 ∧ m' = 5) ∨ (s = 0 ∧ m' = 5)

/-- The TWO PINNED riders of the monolith, `{-7, -1}`, as signed magnitudes `(s, m')` (header). -/
def PinnedRider (s m' : Nat) : Prop :=
  (s = 1 ∧ m' = 7) ∨ (s = 1 ∧ m' = 1)

/-- CASE (a) — CLASS KERNEL.  The residue `m % 2187` is off the 128-entry level-8 table of R4D
(one of the 2059 killed classes), in decidable form (the monolith's `survivor7 (m % 2187) = false`). -/
def ClassKernelCase (m : Nat) : Prop := decide (m % 2187 ∉ R4D.level8) = true

/-- CASE (b) — SIX EXCLUSION.  On the table, and some covered representation of `m` has a thin
core `u = j * 4 ^ c` for one of the four non-pinned riders. -/
def SixExclusionCase (m : Nat) : Prop :=
  ¬ ClassKernelCase m ∧
    ∃ c k j : Nat, CoveredAnchor m c k j ∧ ∃ s m' : Nat, SixRider s m' ∧ Thin s m' (j * 4 ^ c)

/-- CASE (c) — PARITY STAIRCASE.  On the table, not in case (b), and some covered representation
of `m` has a thin core for one of the two pinned riders. -/
def ParityStaircaseCase (m : Nat) : Prop :=
  ¬ ClassKernelCase m ∧ ¬ SixExclusionCase m ∧
    ∃ c k j : Nat, CoveredAnchor m c k j ∧ ∃ s m' : Nat, PinnedRider s m' ∧ Thin s m' (j * 4 ^ c)

/-- CASE (d) — THE u*-STRATUM.  On the table, with no thin covered core for any of the six
riders. -/
def UstarStratumCase (m : Nat) : Prop :=
  ¬ ClassKernelCase m ∧ ¬ SixExclusionCase m ∧ ¬ ParityStaircaseCase m

/-- A member of case (b) is not in case (a). -/
theorem kernel_not_six (m : Nat) (h : SixExclusionCase m) : ¬ ClassKernelCase m := by
  rcases h with ⟨hk, -⟩
  exact hk

/-- A member of case (c) is in none of the cases (a) and (b). -/
theorem not_kernel_not_six_of_stair (m : Nat) (h : ParityStaircaseCase m) :
    ¬ ClassKernelCase m ∧ ¬ SixExclusionCase m := by
  rcases h with ⟨hk, hs, -⟩
  exact ⟨hk, hs⟩

/-- A member of case (d) is in none of the cases (a), (b) and (c). -/
theorem not_kernel_not_six_not_stair_of_ustar (m : Nat) (h : UstarStratumCase m) :
    ¬ ClassKernelCase m ∧ ¬ SixExclusionCase m ∧ ¬ ParityStaircaseCase m := by
  rcases h with ⟨hk, hs, hu⟩
  exact ⟨hk, hs, hu⟩

/-- THE CASE PARTITION — EXACTLY ONE.  For every `m ≥ 5` one of the four cases holds, and no two
of them hold together (each case after the first excludes the ones before it).  No lane
hypothesis is involved. -/
theorem selector_exactly_one (m : Nat) (hm : 5 ≤ m) :
    (ClassKernelCase m ∨ SixExclusionCase m ∨ ParityStaircaseCase m ∨ UstarStratumCase m) ∧
      ¬ (ClassKernelCase m ∧ SixExclusionCase m) ∧
      ¬ (ClassKernelCase m ∧ ParityStaircaseCase m) ∧
      ¬ (ClassKernelCase m ∧ UstarStratumCase m) ∧
      ¬ (SixExclusionCase m ∧ ParityStaircaseCase m) ∧
      ¬ (SixExclusionCase m ∧ UstarStratumCase m) ∧
      ¬ (ParityStaircaseCase m ∧ UstarStratumCase m) := by
  have _hm : 5 ≤ m := hm
  refine ⟨?_, fun h => kernel_not_six m h.2 h.1,
    fun h => (not_kernel_not_six_of_stair m h.2).1 h.1,
    fun h => (not_kernel_not_six_not_stair_of_ustar m h.2).1 h.1,
    fun h => (not_kernel_not_six_of_stair m h.2).2 h.1,
    fun h => (not_kernel_not_six_not_stair_of_ustar m h.2).2.1 h.1,
    fun h => (not_kernel_not_six_not_stair_of_ustar m h.2).2.2 h.1⟩
  by_cases ha : ClassKernelCase m
  · exact Or.inl ha
  · by_cases hb : SixExclusionCase m
    · exact Or.inr (Or.inl hb)
    · by_cases hs : ParityStaircaseCase m
      · exact Or.inr (Or.inr (Or.inl hs))
      · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hs⟩))

/-- CASE (a) IS DEAD, UNCONDITIONALLY (the monolith's `kernel_case_dead`).  An exponent `m ≥ 5`
whose residue modulo 2187 is off the level-8 table is not a shadow: its whole residue class is
killed by R4D (`loud_of_residue`). -/
theorem kernel_case_dead (m : Nat) (hm : 5 ≤ m) (hcase : ClassKernelCase m) : ¬ R4D.Shadow m := by
  have _hm : 5 ≤ m := hm
  have h : m % 2187 ∉ R4D.level8 := of_decide_eq_true hcase
  have hkill := R4D.loud_of_residue (m % 2187) (Nat.mod_lt m (by decide)) h (m / 2187)
  rw [Nat.mod_add_div] at hkill
  exact hkill

/-! ### Section 3 — the lanes and the dispatch -/

/-- THE CLASS-KERNEL LANE (the monolith's `ClassKernelLane`): every `m ≥ 5` off the level-8 table
dies at an exact fire row `p ∈ [1, 7]` — the digits of 4 ^ m below `p` are not 2, the digit at `p`
is 2, and `m` is not a shadow.  Proved below (`kernel_lane`). -/
def ClassKernelLane : Prop :=
  ∀ m : Nat, 5 ≤ m → ClassKernelCase m →
    ∃ p : Nat, 1 ≤ p ∧ p ≤ 7 ∧ (∀ q : Nat, q < p → d q (4 ^ m) ≠ 2) ∧ d p (4 ^ m) = 2 ∧ ¬ R4D.Shadow m

/-- THE SIX-EXCLUSION LANE (citation of the monolith's six exclusions): if a covered
representation of `m` has a thin core for one of the four non-pinned riders, `m` is not a shadow.
A hypothesis of this file; not proved. -/
def SixExclusionLane : Prop :=
  ∀ m c k j : Nat, CoveredAnchor m c k j → ∀ s m' : Nat, SixRider s m' → Thin s m' (j * 4 ^ c) →
    ¬ R4D.Shadow m

/-- THE PARITY-STAIRCASE LANE (citation of the monolith's parity staircase): if a covered
representation of `m` has a thin core for one of the two pinned riders, `m` is not a shadow.
A hypothesis of this file; not proved. -/
def ParityStaircaseLane : Prop :=
  ∀ m c k j : Nat, CoveredAnchor m c k j → ∀ s m' : Nat, PinnedRider s m' → Thin s m' (j * 4 ^ c) →
    ¬ R4D.Shadow m

/-- WINDOW LAW AT DEPTH 8.  For every exponent `m` and every column `q ≤ 7`, the digit of 4 ^ m in
column `q` is the digit of `4 ^ (m % 2187)` in column `q` (R4A `digits_below_mod'` at depth 7). -/
theorem digits_window_eight (m q : Nat) (hq : q ≤ 7) : d q (4 ^ m) = d q (4 ^ (m % 2187)) := by
  have h := R4A.digits_below_mod' 7 m q hq
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  rw [h37] at h
  exact h

/-- THE EXACT FIRE ROW OF A KILLED CLASS.  If the residue of `m` modulo 2187 is off the level-8
table, then `4 ^ m` carries the digit 2 at a column `p ∈ [1, 7]`, and no column below `p` does.
The residue is a survivor of level 8 exactly when its columns 0..7 avoid the digit 2
(`surv_mem`, `surv8_eq`); off the table some column `q ≤ 7` of the residue carries a 2, the
window law moves it to `m`, and column 0 of a power of 4 is 1. -/
theorem kernel_fire_row (m : Nat) (hcase : ClassKernelCase m) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ 7 ∧ (∀ q : Nat, q < p → d q (4 ^ m) ≠ 2) ∧ d p (4 ^ m) = 2 := by
  have h : m % 2187 ∉ R4D.level8 := of_decide_eq_true hcase
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  have hlt : m % 2187 < 3 ^ 7 := by rw [h37]; exact Nat.mod_lt m (by decide)
  have hmem : ¬ (m % 2187 ∈ surv 8) := by
    intro hmem
    rw [R4D.surv8_eq] at hmem
    exact h hmem
  have hnq : ¬ quietN 8 (m % 2187) := fun hq => hmem ((surv_mem 7 (m % 2187)).mpr ⟨hlt, hq⟩)
  cases hf : R4A.firstTwoFrom 0 8 (m % 2187) with
  | none =>
      exfalso
      apply hnq
      intro q hq
      exact R4A.firstTwoFrom_none 0 8 (m % 2187) hf q (Nat.zero_le q) hq
  | some p =>
      obtain ⟨_, hp8, hp2, hpmin⟩ := R4A.firstTwoFrom_some 0 8 (m % 2187) p hf
      have hp1 : 1 ≤ p := by
        by_cases hpz : p = 0
        · subst hpz
          rw [digit_zero_pow4] at hp2
          exact absurd hp2 (by decide)
        · omega
      refine ⟨p, hp1, by omega, ?_, ?_⟩
      · intro q hq
        rw [digits_window_eight m q (by omega)]
        exact hpmin q (Nat.zero_le q) hq
      · rw [digits_window_eight m p (by omega)]
        exact hp2

/-- THE CLASS-KERNEL LANE IS PROVED. -/
theorem kernel_lane : ClassKernelLane := by
  intro m hm hcase
  obtain ⟨p, hp1, hp7, hmin, hp2⟩ := kernel_fire_row m hcase
  exact ⟨p, hp1, hp7, hmin, hp2, kernel_case_dead m hm hcase⟩

/-- THE DISPATCH.  Every `m ≥ 5` falls into exactly one case: (a) with its exact fire row and its
death (both proved), (b) or (c) with the death supplied by the lane citation, or (d) the stratum
(the socket's territory, Section 4). -/
theorem selector_dispatch (Hsix : SixExclusionLane) (Hstair : ParityStaircaseLane) (m : Nat)
    (hm : 5 ≤ m) :
    (ClassKernelCase m ∧
        ∃ p : Nat, 1 ≤ p ∧ p ≤ 7 ∧ (∀ q : Nat, q < p → d q (4 ^ m) ≠ 2) ∧ d p (4 ^ m) = 2 ∧
          ¬ R4D.Shadow m) ∨
    (SixExclusionCase m ∧ ¬ R4D.Shadow m) ∨
    (ParityStaircaseCase m ∧ ¬ R4D.Shadow m) ∨
    UstarStratumCase m := by
  by_cases hc : ClassKernelCase m
  · obtain ⟨p, hp1, hp7, hmin, hp2⟩ := kernel_fire_row m hc
    exact Or.inl ⟨hc, p, hp1, hp7, hmin, hp2, kernel_case_dead m hm hc⟩
  · rcases (selector_exactly_one m hm).1 with ha | hb | hs | hu
    · exact absurd ha hc
    · refine Or.inr (Or.inl ⟨hb, ?_⟩)
      obtain ⟨_, c, k, j, hcov, s, m', hr, hthin⟩ := hb
      exact Hsix m c k j hcov s m' hr hthin
    · refine Or.inr (Or.inr (Or.inl ⟨hs, ?_⟩))
      obtain ⟨_, _, c, k, j, hcov, s, m', hr, hthin⟩ := hs
      exact Hstair m c k j hcov s m' hr hthin
    · exact Or.inr (Or.inr (Or.inr hu))

/-! ### Section 4 — the socket in core terms -/

/-- THE u*-STREAM CLEAN PREDICATE (the monolith's `UstarClean`): every digit of
`4 ^ (c + 3 ^ k * j)` is a Cantor digit (`≤ 1`). -/
def UstarClean (c k j : Nat) : Prop := ∀ p : Nat, d p (4 ^ (c + 3 ^ k * j)) ≤ 1

/-- THE u*-SOCKET (the monolith's `ustar_socket`): no valid datum `(c, k, j)` — anchor `c`,
scale at least `deg c`, `3 ∤ j`, `5 ≤ c + 3 ^ k * j` — has a clean stream.  The open statement of
the monolith, in core terms. -/
def ustar_socket : Prop :=
  ∀ c k j : Nat, (c = 0 ∨ c = 1 ∨ c = 4) → deg c ≤ k → j % 3 ≠ 0 → 5 ≤ c + 3 ^ k * j →
    ¬ UstarClean c k j

/-- A clean stream is a shadow: a digit below 3 is at most 1 exactly when it is not 2. -/
theorem ustarClean_iff (c k j : Nat) : UstarClean c k j ↔ R4D.Shadow (c + 3 ^ k * j) := by
  constructor
  · intro h p hp
    have hle := h p
    have hlt : d p (4 ^ (c + 3 ^ k * j)) < 3 := digit_lt _ _
    rw [hp] at hle
    omega
  · intro h p
    have hlt : d p (4 ^ (c + 3 ^ k * j)) < 3 := digit_lt _ _
    have hne : d p (4 ^ (c + 3 ^ k * j)) ≠ 2 := h p
    omega

/-- THE (d)-KILL AT THE SOCKET (the monolith's `stratum_dead_of_socket`).  A number with a covered
representation is not a shadow if the socket holds. -/
theorem stratum_dead_of_socket (Hsocket : ustar_socket) (m c k j : Nat) (hm : 5 ≤ m)
    (hcov : CoveredAnchor m c k j) : ¬ R4D.Shadow m := by
  have hcov' := hcov
  unfold CoveredAnchor at hcov'
  obtain ⟨heq, hanch, -, hdeg, hj⟩ := hcov'
  have h5 : 5 ≤ c + 3 ^ k * j := by rw [← heq]; exact hm
  have hnc := Hsocket c k j hanch hdeg hj h5
  intro hs
  apply hnc
  rw [ustarClean_iff, ← heq]
  exact hs

/-- THE SOCKET ALONE KILLS EVERY EXPONENT ≥ 5: every `m ≥ 5` owns a covered representation. -/
theorem no_shadow_of_socket (Hsocket : ustar_socket) : ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m := by
  intro m hm
  obtain ⟨c, k, j, hcov⟩ := anchor_covered_exists m hm
  exact stratum_dead_of_socket Hsocket m c k j hm hcov

/-- Conversely the universal non-shadow statement is the socket: a clean stream of a valid datum
is a shadow at the exponent `c + 3 ^ k * j ≥ 5`. -/
theorem socket_of_no_shadow (hns : ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m) : ustar_socket := by
  intro c k j _ _ _ h5 hclean
  exact hns (c + 3 ^ k * j) h5 ((ustarClean_iff c k j).mp hclean)

/-- THE SOCKET IS THE WHOLE STATEMENT.  The socket holds exactly when no exponent `≥ 5` is a
shadow — with no lane hypothesis. -/
theorem ustar_socket_iff : ustar_socket ↔ ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m :=
  ⟨no_shadow_of_socket, socket_of_no_shadow⟩

/-! ### Section 5 — the assembly -/

/-- THE LANE HYPOTHESIS OF THE STRATUM, as the dispatch uses it: every member of the u*-stratum
is not a shadow.  Implied by the socket (`no_shadow_of_socket`); a hypothesis of this file. -/
def UstarLane : Prop := ∀ m : Nat, 5 ≤ m → UstarStratumCase m → ¬ R4D.Shadow m

/-- THE ASSEMBLY, m-LEVEL (the monolith's `no_shadow_of_dispatch`).  The two lane citations and the
stratum lane kill every `m ≥ 5`: case (a) by `kernel_case_dead`, cases (b) and (c) by the lanes,
case (d) by the stratum lane. -/
theorem no_shadow_of_dispatch (Hsix : SixExclusionLane) (Hstair : ParityStaircaseLane)
    (Hsocket : UstarLane) : ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m := by
  intro m hm
  rcases (selector_exactly_one m hm).1 with ha | hb | hs | hu
  · exact kernel_case_dead m hm ha
  · obtain ⟨-, c, k, j, hcov, s, m', hr, hthin⟩ := hb
    exact Hsix m c k j hcov s m' hr hthin
  · obtain ⟨-, -, c, k, j, hcov, s, m', hr, hthin⟩ := hs
    exact Hstair m c k j hcov s m' hr hthin
  · exact Hsocket m hm hu

/-- THE ASSEMBLY, SET FORM.  Under the three lane hypotheses the shadows are exactly 0, 1 and 4
(the exponents below 5 are settled by R4D). -/
theorem shadow_set_of_dispatch (Hsix : SixExclusionLane) (Hstair : ParityStaircaseLane)
    (Hsocket : UstarLane) : ∀ m : Nat, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4 := by
  intro m
  constructor
  · intro hs
    by_cases h5 : 5 ≤ m
    · exact absurd hs (no_shadow_of_dispatch Hsix Hstair Hsocket m h5)
    · exact (R4D.shadow_below_three_pow m (by omega)).mp hs
  · rintro (rfl | rfl | rfl)
    · exact R4D.shadow_zero
    · exact R4D.shadow_one
    · exact R4D.shadow_four

/-- THE COMPARATOR (the monolith's `comparator_of_dispatch`): from the two lane citations and the
stratum lane, every power `2 ^ n` with `n ≥ 9` has a ternary digit 2 (through the shadow-set form
of R4D and R1D). -/
theorem comparator_of_dispatch (Hsix : SixExclusionLane) (Hstair : ParityStaircaseLane)
    (Hsocket : UstarLane) : R1D.ErdosTernary2 :=
  R4D.shadow_set_iff_exhibited.mp (shadow_set_of_dispatch Hsix Hstair Hsocket)

/-- THE COMPARATOR IN THE MONOLITH'S FORM: the socket in place of the stratum lane. -/
theorem comparator_of_socket (Hsix : SixExclusionLane) (Hstair : ParityStaircaseLane)
    (Hsocket : ustar_socket) : R1D.ErdosTernary2 :=
  comparator_of_dispatch Hsix Hstair (fun _ hm _ => no_shadow_of_socket Hsocket _ hm)

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms deg_receipts
#print axioms anchor_c0_universal
#print axioms anchor_four
#print axioms anchor_one
#print axioms anchor_covered_exists
#print axioms anchorOf_spec
#print axioms seam_fallback
#print axioms kernel_not_six
#print axioms not_kernel_not_six_of_stair
#print axioms not_kernel_not_six_not_stair_of_ustar
#print axioms selector_exactly_one
#print axioms kernel_case_dead
#print axioms digits_window_eight
#print axioms kernel_fire_row
#print axioms kernel_lane
#print axioms selector_dispatch
#print axioms ustarClean_iff
#print axioms stratum_dead_of_socket
#print axioms no_shadow_of_socket
#print axioms socket_of_no_shadow
#print axioms ustar_socket_iff
#print axioms no_shadow_of_dispatch
#print axioms shadow_set_of_dispatch
#print axioms comparator_of_dispatch
#print axioms comparator_of_socket

end R6A
