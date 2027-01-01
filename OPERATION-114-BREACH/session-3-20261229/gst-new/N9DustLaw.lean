/-
N9DustLaw.lean — THE DUST LAW: Boss's window-clean dust read on the residual charts
(Operation 114, wave 20, seat N9).  Repository mathematics only: ErdosTernary2.lean, Boss's
GSTDiagonalRead.lean (THE WINDOW LAW, THE WINDOW-CLEAN DUST), GSTCanonicalTailLTE.lean, the kernel-checked law
files S4OdometerCutLaw, PFDivisionFCarryGeometryLaw, S6GhostRayLockLaw (with GSTGraphV2CoupledUFlux's exact
U-jump table), N3RegenerationLaw, R7DescentLaw.  Boss's words (GSTDiagonalRead.lean L341-343):

  "**THE WINDOW-CLEAN DUST.**  The read's exact residual: exponents whose reduced core is `1 mod 3` and whose
   readable diagonal never fires -- the Cantor slice, named once."

Boss's readable diagonal of an exponent `3^v * u` is `digit3 (u * lteCoeff v) j` (`j <= v`); by THE WINDOW LAW
(L118-120) it is the digit stream of `4^(3^v * u)` at rows `v+1 .. 2v+1`, and by the S4 bridge it is the digit
stream of the Navigation Constant `Nav(v, u)`.  A residual chart `(s, k, m)` has PARENT NUMBER
`Nav(s, 1 + 3^k * m)`, whose exponent `3^s * (1 + 3^k * m)` has reduced core `1 + 3^k * m = 1 mod 3` ALWAYS:
every chart's parent is a Cantorian candidate, and its rows `0..s` ARE the readable diagonal
(`op114_n9_parent_row_reads_diagonal`).  The orbit reads the parent's rows `k, k+1, ...` (L6925), so the orbit's
first block (indices `r` with `k + r <= s`) is the diagonal's tail (`op114_n9_parent_reads_diagonal`).

What is proved, and what is not:

  * §1  the chart reads the diagonal (parent rows 0..s; the orbit's first block; the child rows 0..s+k).
  * §2  DUST NEVER EXITS IN THE FIRST BLOCK (`op114_n9_dust_bad_first_block`): a parent exponent whose diagonal
        never fires has a bad orbit through its whole first block -- the dust is exactly where the residual
        statement is hard.  Contrapositive: an exit inside the readable band IS a fire at the exit row
        (`op114_n9_exit_in_band_fires`).  The converse (fire => exit) is FALSE (a fire is DESTROY unless the carry
        is 0 or 3; measured on 133,352 charts: 27,163 fires before the exit, report N9 §3).
  * §3  the honest fire => SURVIVE direction (`op114_n9_fire_is_survive`): a fire at row `r` after a quiet prefix
        whose diagonal reads 0 right before it is a SURVIVE cell (Happy Gate) at orbit index `r - k <= r`; it
        kills the complete-bad orbit and gives Boss's INFINITY for the chart.  The carry law is PX/PF's
        quiet-band law (the carry of a quiet row is the digit below).
  * §4  THE U-JUMP OBSERVABLE OF THE CHART: an orbit cell has a negative exact U-jump iff it is a SURVIVE cell
        (the twelve-cell table read through `op114_n3_guard`); a complete-bad orbit has no negative jump; the
        exit's jump is -8 or -6.  RESIDUE CLASSES AS U-JUMP OBSERVABLES in chart language (S6 L255-265): a parent
        exponent in a row-four class modulo 81 forces the orbit's exit at index `3 - s - k`.
  * §5  THE HARD ORIGINS IN DUST LANGUAGE.  A DUST ORIGIN is `m = 1 mod 3` above 1 -- the descent continues.  The
        descent exists, is unique and terminates (core arithmetic).  THE DESCENT STEP (`op114_n9_descent_step`,
        a def, NOT proved): a complete-bad chart with a dust origin has a complete-bad descendant chart or a
        closed-origin descendant.  THE ASSEMBLY (`op114_n9_minimal_bad_chart_is_minimal_origin`): under the
        descent step a least complete-bad chart has origin `m = 1`, `m = 2 mod 3`, or a closed descendant.  THE
        LEDGER (`op114_n9_termination_iff_descent_step_and_minimal`): residual termination iff the descent step
        and the residual statement restricted to minimal origins (`op114_n9_residual_minimal`, a def).

`GSTResidualOmegaTermination` (ErdosTernary2.lean L7058) is NOT proved here; neither is the descent step.
Every theorem carries a `-- LABEL:` line (RESTATEMENT of which repository theorem, or NEW).
Tactics: exact, intro, refine, obtain, rcases, rw, unfold (own and repository definitions), omega, decide on
closed numerals (<= 81).  No sorry / admit / axiom / native_decide / set_option / simp_all / aesop.
-/
import ErdosTernary2
import GSTDiagonalRead
import S4OdometerCutLaw
import PFDivisionFCarryGeometryLaw
import S6GhostRayLockLaw
import N3RegenerationLaw
import R7DescentLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTCanonicalTailLTE (lteCoeff)
open GSTDiagonalRead (WindowCleanDust)
open GSTGraphV2CoupledUFlux (gstUJumpExact gst_u_jump_exact_table)

-- ============================================================================
-- §0  Bridges: the orbit's parent cells are the parent number's cells
-- ============================================================================

/-- The orbit's parent digit at index `j` is digit `k+j` of the PARENT NUMBER `Nav(s, 1+3^k m)`. -/
-- LABEL: RESTATEMENT of `gst_omega_parent_projection` (ErdosTernary2.lean L6925), first component
theorem op114_n9_parent_digit (s k m j : Nat) (hs : 1 ≤ s) :
    (gstOmega s k m j).parentDigit = gstDigit (gstNavigationConstant s (1 + 3^k * m)) (k + j) :=
  (gst_omega_parent_projection s k m j hs).1.symm

/-- The orbit's parent carry at index `j` is the carry of the PARENT NUMBER at row `k+j`. -/
-- LABEL: RESTATEMENT of `gst_omega_parent_projection` (ErdosTernary2.lean L6925), second component
theorem op114_n9_parent_carry (s k m j : Nat) (hs : 1 ≤ s) :
    (gstOmega s k m j).parentCarry = gstCarry (gstNavigationConstant s (1 + 3^k * m)) (k + j) :=
  (gst_omega_parent_projection s k m j hs).2.symm

/-- EVERY CHART'S PARENT IS A CANTORIAN CANDIDATE: the reduced core `1 + 3^k m` of the parent exponent
`3^s (1 + 3^k m)` is `1 mod 3` (Boss: "exponents whose reduced core is 1 mod 3"). -/
-- LABEL: NEW (core arithmetic)
theorem op114_n9_parent_core_mod_three (k m : Nat) (hk : 1 ≤ k) : (1 + 3^k * m) % 3 = 1 := by
  have hd : 3 ∣ 3^k * m := by
    obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    refine ⟨3^t * m, ?_⟩
    rw [ht, Nat.pow_succ]
    show 3^t * 3 * m = 3 * (3^t * m)
    ac_rfl
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_eq_of_lt (by decide : 1 < 3)]

-- ============================================================================
-- §1  THE CHART READS THE DIAGONAL (parent rows, the orbit's first block, the child rows)
-- ============================================================================

/-- **THE PARENT NUMBER READS THE DIAGONAL.**  Rows `0..s` of the parent number `Nav(s, 1+3^k m)` are Boss's
readable diagonal of the parent exponent `3^s (1 + 3^k m)`: `digit q = digit3 ((1+3^k m) * lteCoeff s) q` for
every `q <= s` (S4 bridge: a Navigation digit is a power digit; THE WINDOW LAW at the valuation cut `s`). -/
-- LABEL: NEW (S4 `op114_s4_navigation_digit_is_power_digit` L20 × GSTDiagonalRead `diagonal_window_law` L118)
theorem op114_n9_parent_row_reads_diagonal (s k m q : Nat) (hq : q ≤ s) :
    gstDigit (gstNavigationConstant s (1 + 3^k * m)) q =
      digit3 ((1 + 3^k * m) * lteCoeff s) q := by
  show gstDigitS (gstNavigationConstant s (1 + 3^k * m)) q = _
  rw [op114_s4_navigation_digit_is_power_digit s (1 + 3^k * m) q,
    show s + q + 1 = s + 1 + q from by omega]
  exact GSTDiagonalRead.diagonal_window_law s (1 + 3^k * m) q hq

/-- **THE ORBIT'S FIRST BLOCK IS THE DIAGONAL'S TAIL.**  For `k + r <= s` the orbit's parent digit at index
`r` is the diagonal of the parent exponent at position `k + r`: the chart READS the frozen diagonal. -/
-- LABEL: NEW (`op114_n9_parent_digit` × `op114_n9_parent_row_reads_diagonal`)
theorem op114_n9_parent_reads_diagonal (s k m r : Nat) (hs : 1 ≤ s) (hr : k + r ≤ s) :
    (gstOmega s k m r).parentDigit = digit3 ((1 + 3^k * m) * lteCoeff s) (k + r) := by
  rw [op114_n9_parent_digit s k m r hs]
  exact op114_n9_parent_row_reads_diagonal s k m (k + r) hr

/-- The row read in the seven-axis digit (`digit3`, the vocabulary of PX/PF; `gstDigit = digit3` by N3 L24). -/
-- LABEL: RESTATEMENT of `op114_n9_parent_row_reads_diagonal` in `digit3`
theorem op114_n9_parent_row_diag (s k m q : Nat) (hq : q ≤ s) :
    digit3 (gstNavigationConstant s (1 + 3^k * m)) q = digit3 ((1 + 3^k * m) * lteCoeff s) q :=
  op114_n9_parent_row_reads_diagonal s k m q hq

/-- **THE CHILD READS THE DIAGONAL.**  Rows `0..s+k` of the child `Nav(s+k, m)` are the diagonal of the child
exponent `3^(s+k) m` at its valuation cut `s+k`. -/
-- LABEL: NEW (definitional unfolding of `gstOmega` × S4 bridge × THE WINDOW LAW)
theorem op114_n9_child_reads_diagonal (s k m j : Nat) (hj : j ≤ s + k) :
    (gstOmega s k m j).childDigit = digit3 (m * lteCoeff (s + k)) j := by
  have hd : (gstOmega s k m j).childDigit = gstDigitS (gstNavigationConstant (s + k) m) j := rfl
  rw [hd, op114_s4_navigation_digit_is_power_digit (s + k) m j,
    show s + k + j + 1 = s + k + 1 + j from by omega]
  exact GSTDiagonalRead.diagonal_window_law (s + k) m j hj

/-- A parent exponent whose diagonal never fires on rows `0..s` is WINDOW-CLEAN DUST in Boss's sense (the
canonical decomposition `(s, 1+3^k m)` of `WindowCleanDust`, GSTDiagonalRead.lean L344). -/
-- LABEL: NEW (`WindowCleanDust` L344 × `op114_n9_parent_core_mod_three`)
theorem op114_n9_dust_of_no_fire (s k m : Nat) (hk : 1 ≤ k)
    (h : ∀ q, q ≤ s → digit3 ((1 + 3^k * m) * lteCoeff s) q ≠ 2) :
    WindowCleanDust (3^s * (1 + 3^k * m)) :=
  ⟨s, 1 + 3^k * m, rfl, op114_n9_parent_core_mod_three k m hk, h⟩

/-- The valuation cut is unique: `3^a x = 3^b y` with `x` not divisible by three forces `a = b` and `x = y`
(`a <= b`); the divisibility of `x` is the only thing that can absorb the extra threes. -/
-- LABEL: NEW (core arithmetic)
theorem op114_n9_pow_cancel (a b x y : Nat) (hab : a ≤ b) (hx : x % 3 ≠ 0) (h : 3^a * x = 3^b * y) :
    a = b ∧ x = y := by
  have hb : 3^b = 3^a * 3^(b - a) := by
    rw [← Nat.pow_add, show a + (b - a) = b from by omega]
  rw [hb, Nat.mul_assoc] at h
  have hx' : x = 3^(b - a) * y := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) h
  have hab' : a = b := by
    rcases Nat.lt_or_ge a b with hlt | hge
    · exfalso
      obtain ⟨t, ht⟩ : ∃ t, b - a = t + 1 := ⟨b - a - 1, by omega⟩
      have hd : 3 ∣ x := by
        refine ⟨3^t * y, ?_⟩
        rw [hx', ht, Nat.pow_succ]
        show 3^t * 3 * y = 3 * (3^t * y)
        ac_rfl
      exact hx (Nat.mod_eq_zero_of_dvd hd)
    · omega
  refine ⟨hab', ?_⟩
  rw [← hab', Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hx'
  exact hx'

/-- The valuation decomposition of an exponent with a core not divisible by three is unique. -/
-- LABEL: NEW (`op114_n9_pow_cancel` at both ends)
theorem op114_n9_valuation_unique (v s u w : Nat) (hu : u % 3 ≠ 0) (hw : w % 3 ≠ 0)
    (h : 3^v * u = 3^s * w) : v = s ∧ u = w := by
  rcases Nat.le_total v s with hle | hle
  · exact op114_n9_pow_cancel v s u w hle hu h
  · obtain ⟨h1, h2⟩ := op114_n9_pow_cancel s v w u hle hw h.symm
    exact ⟨h1.symm, h2.symm⟩

/-- Conversely, a WINDOW-CLEAN DUST parent exponent never fires on its canonical diagonal: the decomposition
Boss's `WindowCleanDust` chooses is the canonical one (the core `1 + 3^k m` is not divisible by three). -/
-- LABEL: NEW (`WindowCleanDust` L344 × `op114_n9_valuation_unique` × `op114_n9_parent_core_mod_three`)
theorem op114_n9_no_fire_of_dust (s k m : Nat) (hk : 1 ≤ k)
    (hdust : WindowCleanDust (3^s * (1 + 3^k * m))) :
    ∀ q, q ≤ s → digit3 ((1 + 3^k * m) * lteCoeff s) q ≠ 2 := by
  obtain ⟨v, u, hK, hu1, hfire⟩ := hdust
  have hw : (1 + 3^k * m) % 3 ≠ 0 := by
    rw [op114_n9_parent_core_mod_three k m hk]; decide
  obtain ⟨rfl, rfl⟩ := op114_n9_valuation_unique v s u (1 + 3^k * m) (by rw [hu1]; decide) hw hK.symm
  exact hfire

-- ============================================================================
-- §2  DUST NEVER EXITS IN THE FIRST BLOCK; an exit in the band is a fire at the exit row
-- ============================================================================

/-- **DUST NEVER EXITS IN THE FIRST BLOCK.**  If the parent's readable diagonal never fires on rows `<= s`, the
orbit is BAD at every index `r` with `k + r <= s`: no exit, no SURVIVE cell, no Happy Gate in the orbit's
first block.  The dust is exactly where the residual statement has to work beyond the readable band. -/
-- LABEL: NEW (`op114_n9_parent_reads_diagonal` × `gst_omega_gate_polynomial_zero_iff` L6943)
theorem op114_n9_dust_bad_first_block (s k m : Nat) (hs : 1 ≤ s)
    (hdust : ∀ q, q ≤ s → digit3 ((1 + 3^k * m) * lteCoeff s) q ≠ 2) :
    ∀ r, k + r ≤ s → GSTOmegaGatePolynomial (gstOmega s k m r) ≠ 0 := by
  intro r hr hzero
  have hh := (gst_omega_gate_polynomial_zero_iff (gstOmega s k m r)).1 hzero
  exact hdust (k + r) hr ((op114_n9_parent_reads_diagonal s k m r hs hr).symm.trans hh.1)

/-- The same in Boss's vocabulary: a chart whose parent exponent is WINDOW-CLEAN DUST has no SURVIVE cell
(no guard, N3 L635) in its orbit's first block. -/
-- LABEL: NEW (`op114_n9_no_fire_of_dust` × `op114_n9_dust_bad_first_block`)
theorem op114_n9_dust_chart_no_guard_in_block (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hdust : WindowCleanDust (3^s * (1 + 3^k * m))) :
    ∀ r, k + r ≤ s → ¬ op114_n3_guard s k m r :=
  fun r hr h => op114_n9_dust_bad_first_block s k m hs (op114_n9_no_fire_of_dust s k m hk hdust) r hr h

/-- **AN EXIT INSIDE THE READABLE BAND IS A FIRE AT THE EXIT ROW** -- the direction the lemmas give.  If the
orbit's guard fires (the parent has a SURVIVE cell) at index `e` with `k + e <= s`, the diagonal reads `2`
exactly at row `k + e` of the parent.  (The converse is false: a fire is DESTROY unless the carry is 0 or 3.) -/
-- LABEL: NEW (N3 `op114_n3_guard_iff_happy` L638 × `op114_n9_parent_reads_diagonal`)
theorem op114_n9_exit_in_band_fires (s k m e : Nat) (hs : 1 ≤ s) (he : k + e ≤ s)
    (hexit : op114_n3_guard s k m e) :
    digit3 ((1 + 3^k * m) * lteCoeff s) (k + e) = 2 := by
  have hh := (op114_n3_guard_iff_happy s k m e).1 hexit
  rw [← op114_n9_parent_reads_diagonal s k m e hs he]
  exact hh.1

/-- Hence the parent exponent of a chart that exits inside its band is NOT window-clean dust. -/
-- LABEL: NEW (`op114_n9_exit_in_band_fires` × `op114_n9_no_fire_of_dust`)
theorem op114_n9_exit_in_band_not_dust (s k m e : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (he : k + e ≤ s)
    (hexit : op114_n3_guard s k m e) : ¬ WindowCleanDust (3^s * (1 + 3^k * m)) := by
  intro hdust
  exact op114_n9_no_fire_of_dust s k m hk hdust (k + e) he (op114_n9_exit_in_band_fires s k m e hs he hexit)

-- ============================================================================
-- §3  THE HONEST FIRE => SURVIVE DIRECTION (a fire after a quiet prefix reading zero)
-- ============================================================================

/-- **A FIRE AFTER A QUIET PREFIX READING ZERO IS A SURVIVE CELL.**  Let the parent's readable diagonal be
quiet below row `r` (`k <= r <= s`), fire at row `r`, and read `0` right before the fire (row `r - 1`).  Then
the parent number is quiet below row `r` (§1), so the carry entering row `r` is the digit of row `r - 1`
(PX/PF: in the quiet band the carry is the digit below), which is `0`; the orbit's parent cell at index
`r - k` is `digit 2, carry 0` -- a SURVIVE cell, a Happy Gate, the guard. -/
-- LABEL: NEW (PF `op114_pf_quiet_band` L223 / `op114_pf_quiet_next_eq_digit` L115 × N3 `op114_n3_guard_iff_parent_row` L671 × `op114_n9_parent_reads_diagonal`)
theorem op114_n9_fire_is_survive (s k m r : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hkr : k ≤ r) (hrs : r ≤ s)
    (hquiet : ∀ q, q < r → digit3 ((1 + 3^k * m) * lteCoeff s) q ≠ 2)
    (hfire : digit3 ((1 + 3^k * m) * lteCoeff s) r = 2)
    (hzero : digit3 ((1 + 3^k * m) * lteCoeff s) (r - 1) = 0) :
    op114_n3_guard s k m (r - k) := by
  have hsub : k + (r - k) = r := by omega
  have hq : ∀ q, q ≤ r - 1 → digit3 (gstNavigationConstant s (1 + 3^k * m)) q ≠ 2 := by
    intro q hq1
    rw [op114_n9_parent_row_diag s k m q (by omega : q ≤ s)]
    exact hquiet q (by omega)
  rw [op114_n3_guard_iff_parent_row s k m (r - k) hs]
  constructor
  · rw [← op114_n9_parent_digit s k m (r - k) hs, op114_n9_parent_reads_diagonal s k m (r - k) hs (by omega),
      hsub]
    exact hfire
  · left
    rw [hsub]
    have hb := op114_pf_quiet_band (gstNavigationConstant s (1 + 3^k * m)) (r - 1) hq (r - 1) (Nat.le_refl _)
    have hne : digit3 (gstNavigationConstant s (1 + 3^k * m)) (r - 1) ≠ 2 := by
      rw [op114_n9_parent_row_diag s k m (r - 1) (by omega : r - 1 ≤ s), hzero]
      decide
    have hstep := op114_pf_quiet_next_eq_digit (gstNavigationConstant s (1 + 3^k * m)) (r - 1) hne hb.1
    rw [op114_n9_parent_row_diag s k m (r - 1) (by omega : r - 1 ≤ s), hzero] at hstep
    rw [show r = r - 1 + 1 from by omega]
    exact hstep

/-- **THE PARENT HAS A SURVIVE CELL AT AN INDEX `<= r`**: the brief's direction, with the two hypotheses the
carry law needs (quiet prefix, zero before the fire). -/
-- LABEL: NEW (`op114_n9_fire_is_survive`)
theorem op114_n9_fire_survive_le (s k m r : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hkr : k ≤ r) (hrs : r ≤ s)
    (hquiet : ∀ q, q < r → digit3 ((1 + 3^k * m) * lteCoeff s) q ≠ 2)
    (hfire : digit3 ((1 + 3^k * m) * lteCoeff s) r = 2)
    (hzero : digit3 ((1 + 3^k * m) * lteCoeff s) (r - 1) = 0) :
    ∃ i, i ≤ r ∧ op114_n3_guard s k m i :=
  ⟨r - k, by omega, op114_n9_fire_is_survive s k m r hs hk hkr hrs hquiet hfire hzero⟩

/-- Such a fire kills the complete-bad orbit: the guard is a readout (N3 L686). -/
-- LABEL: NEW (`op114_n9_fire_survive_le` × N3 `op114_n3_guard_is_readout` L686)
theorem op114_n9_fire_kills_bad_trace (s k m r : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hkr : k ≤ r) (hrs : r ≤ s)
    (hquiet : ∀ q, q < r → digit3 ((1 + 3^k * m) * lteCoeff s) q ≠ 2)
    (hfire : digit3 ((1 + 3^k * m) * lteCoeff s) r = 2)
    (hzero : digit3 ((1 + 3^k * m) * lteCoeff s) (r - 1) = 0) :
    ¬ GSTOmegaInfiniteBadTrace s k m := by
  obtain ⟨i, _, hi⟩ := op114_n9_fire_survive_le s k m r hs hk hkr hrs hquiet hfire hzero
  exact (op114_n3_guard_is_readout s k m).1 ⟨i, hi⟩

/-- **BOSS'S INFINITY HOLDS FOR THE CHART** under the same hypotheses (`∩ A_λ = ∅` for this chart: the orbit
meets its Happy Gate; MY9 / N3 L749). -/
-- LABEL: NEW (`op114_n9_fire_kills_bad_trace` × N3 `op114_n3_infinity_iff_not_bad` L749)
theorem op114_n9_fire_infinity (s k m r : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hkr : k ≤ r) (hrs : r ≤ s)
    (hquiet : ∀ q, q < r → digit3 ((1 + 3^k * m) * lteCoeff s) q ≠ 2)
    (hfire : digit3 ((1 + 3^k * m) * lteCoeff s) r = 2)
    (hzero : digit3 ((1 + 3^k * m) * lteCoeff s) (r - 1) = 0) :
    my9INFINITY s k m :=
  (op114_n3_infinity_iff_not_bad s k m).2
    (op114_n9_fire_kills_bad_trace s k m r hs hk hkr hrs hquiet hfire hzero)

-- ============================================================================
-- §4  THE U-JUMP OBSERVABLE OF THE CHART; residue classes as observables
-- ============================================================================

/-- The exact U-jump of a NON-Happy cell of the ×4 graph is nonnegative: the values `-8`, `-6` of the
twelve-cell table (`gst_u_jump_exact_table`) belong to the two Happy cells only. -/
-- LABEL: NEW (`gst_u_jump_exact_table` L136, ten cells)
theorem op114_n9_nonhappy_jump_nonnegative (C d : Nat) (hC : C < 4) (hd : d < 3)
    (h : ¬ GSTU2DEventTransport.HappyCell C d) : 0 ≤ gstUJumpExact C d := by
  have hC' : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hC' with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl
  · rw [gst_u_jump_exact_table.1]; try decide
  · rw [gst_u_jump_exact_table.2.1]; try decide
  · exact absurd (⟨rfl, Or.inl rfl⟩) h
  · rw [gst_u_jump_exact_table.2.2.2.1]; try decide
  · rw [gst_u_jump_exact_table.2.2.2.2.1]; try decide
  · rw [gst_u_jump_exact_table.2.2.2.2.2.1]; try decide
  · rw [gst_u_jump_exact_table.2.2.2.2.2.2.1]; try decide
  · rw [gst_u_jump_exact_table.2.2.2.2.2.2.2.1]; try decide
  · rw [gst_u_jump_exact_table.2.2.2.2.2.2.2.2.1]; try decide
  · rw [gst_u_jump_exact_table.2.2.2.2.2.2.2.2.2.1]; try decide
  · rw [gst_u_jump_exact_table.2.2.2.2.2.2.2.2.2.2.1]; try decide
  · exact absurd (⟨rfl, Or.inr rfl⟩) h

/-- **THE U-JUMP OBSERVABLE, CELL LEVEL**: a cell of the ×4 graph has a NEGATIVE exact U-jump exactly when it
is a Happy cell (digit two, carry zero or three) -- Boss's "residue classes as U-jump observables" read off
the table. -/
-- LABEL: NEW (S6 `op114_s6_happy_jump_value` L296 × `op114_n9_nonhappy_jump_nonnegative`)
theorem op114_n9_jump_negative_iff_happy (C d : Nat) (hC : C < 4) (hd : d < 3) :
    gstUJumpExact C d < 0 ↔ GSTU2DEventTransport.HappyCell C d := by
  constructor
  · intro hlt
    exact Classical.byContradiction (fun h =>
      absurd (op114_n9_nonhappy_jump_nonnegative C d hC hd h) (by
        show ¬ 0 ≤ gstUJumpExact C d
        omega))
  · intro h
    rcases op114_s6_happy_jump_value C d h with h8 | h6 <;> omega

/-- The orbit's parent digit at index `j` is a ternary digit (`< 3`). -/
-- LABEL: RESTATEMENT of PF `op114_pf_digit3_lt_three` L56 on the orbit's parent digit
theorem op114_n9_parent_digit_lt_three (s k m j : Nat) : (gstOmega s k m j).parentDigit < 3 := by
  show gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s + k) m) j < 3
  exact op114_pf_digit3_lt_three _ _

/-- **THE U-JUMP OBSERVABLE OF THE CHART.**  The orbit's parent cell at index `j` has a negative exact U-jump
iff the guard fires at `j` -- iff the parent has a SURVIVE cell there (N3 L653: the guard is the SURVIVE event). -/
-- LABEL: NEW (`op114_n9_jump_negative_iff_happy` × N3 `op114_n3_parentCarry_lt_four` L646 × `op114_n3_guard_iff_happy` L638 × PF `op114_pf_digit3_lt_three` L56)
theorem op114_n9_jump_negative_iff_guard (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    gstUJumpExact (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit < 0 ↔
      op114_n3_guard s k m j := by
  rw [op114_n9_jump_negative_iff_happy _ _ (op114_n3_parentCarry_lt_four s k m j hs hk)
      (op114_n9_parent_digit_lt_three s k m j),
    op114_n3_guard_iff_happy s k m j]
  exact Iff.rfl

/-- **A COMPLETE-BAD ORBIT HAS NO NEGATIVE U-JUMP**: every parent cell of the orbit is a non-SURVIVE cell, so
its exact U-jump is one of `0, 6, 10, 16, 24`.  (PX's quiet-band law `op114_px_band_jump` is the special
case of a quiet prefix; here no quietness is assumed.) -/
-- LABEL: NEW (`op114_n9_jump_negative_iff_guard` × N3 `op114_n3_guard` L635)
theorem op114_n9_bad_trace_no_negative_jump (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) :
    0 ≤ gstUJumpExact (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit := by
  have h : ¬ gstUJumpExact (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit < 0 := by
    intro hlt
    exact hbad j ((op114_n9_jump_negative_iff_guard s k m j hs hk).1 hlt)
  omega

/-- **THE EXIT'S JUMP IS `-8` OR `-6`** (the two Happy-Gate values of the table). -/
-- LABEL: NEW (`op114_n9_jump_negative_iff_guard` × S6 `op114_s6_happy_jump_value` L296)
theorem op114_n9_exit_jump_value (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (h : op114_n3_guard s k m j) :
    gstUJumpExact (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit = -8 ∨
      gstUJumpExact (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit = -6 := by
  exact op114_s6_happy_jump_value _ _
    ((op114_n9_jump_negative_iff_happy _ _ (op114_n3_parentCarry_lt_four s k m j hs hk)
      (op114_n9_parent_digit_lt_three s k m j)).1
      ((op114_n9_jump_negative_iff_guard s k m j hs hk).2 h))

/-- **RESIDUE CLASSES AS U-JUMP OBSERVABLES, IN CHART LANGUAGE** (S6 L255-265, L307-315).  If the parent
exponent `3^s (1 + 3^k m)` lies in one of the fourteen row-four classes modulo 81, the power
`4^(3^s (1 + 3^k m))` has a physical Happy cell at row 4 (the common two of rows four, the Happy provider),
whose U-jump is negative.  Row 4 of the power is row `3 - s` of the parent number (S4 bridge) with the same
carry (`gst_navigation_carry_shift` L6067); when `s + k <= 3` that row lies in the orbit: the chart EXITS at
index `3 - s - k`, and its U-jump there is `-8` or `-6`. -/
-- LABEL: NEW (`row_four_overlap_of_mod81_classes` × `commonTwoAt_ge_three_to_physical_happy` × S4 bridge L20 × `gst_navigation_carry_shift` L6067 × N3 `op114_n3_guard_iff_parent_row` L671)
theorem op114_n9_row_four_class_exits (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hres : GSTFourPowerDirectResidue81.RowFourClass ((3^s * (1 + 3^k * m)) % 81)) (hsk : s + k ≤ 3) :
    op114_n3_guard s k m (3 - s - k) := by
  have hov := GSTFourPowerDirectResidue81.row_four_overlap_of_mod81_classes (3^s * (1 + 3^k * m)) hres
  have hh := GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy
    (3^s * (1 + 3^k * m)) 4 (by omega) hov.1 hov.2
  obtain ⟨hd2, hc⟩ := hh
  have hkj : k + (3 - s - k) = 3 - s := by omega
  rw [op114_n3_guard_iff_parent_row s k m (3 - s - k) hs, hkj]
  constructor
  · have hb := op114_s4_navigation_digit_is_power_digit s (1 + 3^k * m) (3 - s)
    have hs3 : s + (3 - s) + 1 = 4 := by omega
    show gstDigitS (gstNavigationConstant s (1 + 3^k * m)) (3 - s) = 2
    rw [hb, hs3]
    exact hd2
  · have hcs := gst_navigation_carry_shift s (1 + 3^k * m) (3 - s) hs (by omega)
      (by rw [op114_n9_parent_core_mod_three k m hk]; decide)
    have hs3 : s + 1 + (3 - s) = 4 := by omega
    have h1 : gstCarry (gstNavigationConstant s (1 + 3^k * m)) (3 - s) =
        gstCarry (4^(3^s * (1 + 3^k * m))) 4 := by
      rw [← hcs, hs3]
    rw [h1]
    exact hc

/-- **THE EXIT'S U-JUMP FORCED BY A RESIDUE CLASS**: under the hypotheses above the orbit's U-jump at index
`3 - s - k` is `-8` or `-6`. -/
-- LABEL: NEW (`op114_n9_row_four_class_exits` × `op114_n9_exit_jump_value`)
theorem op114_n9_row_four_class_jump (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hres : GSTFourPowerDirectResidue81.RowFourClass ((3^s * (1 + 3^k * m)) % 81)) (hsk : s + k ≤ 3) :
    gstUJumpExact (gstOmega s k m (3 - s - k)).parentCarry (gstOmega s k m (3 - s - k)).parentDigit = -8 ∨
      gstUJumpExact (gstOmega s k m (3 - s - k)).parentCarry (gstOmega s k m (3 - s - k)).parentDigit = -6 :=
  op114_n9_exit_jump_value s k m (3 - s - k) hs hk (op114_n9_row_four_class_exits s k m hs hk hres hsk)

-- ============================================================================
-- §5  THE HARD ORIGINS IN DUST LANGUAGE: dust origins, the descent, the assembly
-- ============================================================================

/-- **A DUST ORIGIN**: the chart's origin is `1 mod 3` and above 1 -- the descent continues (Boss: "exponents
whose reduced core is 1 mod 3 and whose readable diagonal never fires"; on charts, these are the origins
whose descent has to be forced for the residual statement). -/
-- LABEL: NEW (definition)
def op114_n9_dust_origin (m : Nat) : Prop := 4 ≤ m ∧ m % 3 = 1

/-- **A DUST CHART**: a counterexample chart (open origin, child witnessed, complete-bad orbit; N3's
`op114_n3_bad_chart` L552) whose origin is a dust origin. -/
-- LABEL: NEW (definition)
def op114_n9_dust_chart (s k m : Nat) : Prop := op114_n3_bad_chart s k m ∧ op114_n9_dust_origin m

/-- Origin trichotomy: every origin coprime to three is `1`, `2 mod 3`, or a dust origin. -/
-- LABEL: NEW (core arithmetic)
theorem op114_n9_origin_trichotomy (m : Nat) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) :
    m = 1 ∨ m % 3 = 2 ∨ op114_n9_dust_origin m := by
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by
    have := Nat.mod_lt m (by decide : 0 < 3)
    omega
  rcases hmod with h1 | h2
  · rcases Nat.lt_or_ge m 4 with hlt | hge
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr ⟨hge, h1⟩)
  · exact Or.inr (Or.inl h2)

/-- Every positive natural is `3^k * u` with `u` coprime to three (the valuation cut, in the shape the
descent needs; Boss's `valuation_decomp` GSTDiagonalRead.lean L321). -/
-- LABEL: NEW (strong induction)
theorem op114_n9_valuation (n : Nat) (hn : 1 ≤ n) : ∃ k' u, 3^k' * u = n ∧ 1 ≤ u ∧ u % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h3 : n % 3 = 0
    · have hdm := Nat.div_add_mod n 3
      have htpos : 1 ≤ n / 3 := by omega
      obtain ⟨k', u, hk, hu1, hu3⟩ := ih (n / 3) (Nat.div_lt_self (by omega) (by decide : 1 < 3)) htpos
      refine ⟨k' + 1, u, ?_, hu1, hu3⟩
      rw [Nat.pow_succ]
      have hprod : 3^k' * 3 * u = (3^k' * u) * 3 := by ac_rfl
      rw [hprod, hk]
      omega
    · exact ⟨0, n, by rw [Nat.pow_zero, Nat.one_mul], hn, h3⟩

/-- **THE DESCENT EXISTS.**  From a dust origin `m` the descendant `(s + k, k', m')` with `m = 1 + 3^k' m'`,
`k' >= 1`, `3 ∤ m'` exists (N3's descent relation `op114_n3_descent` L520). -/
-- LABEL: NEW (`op114_n9_valuation` on `m - 1`)
theorem op114_n9_descent_exists (m : Nat) (hd : op114_n9_dust_origin m) :
    ∃ k' m', 1 ≤ k' ∧ m = 1 + 3^k' * m' ∧ 1 ≤ m' ∧ m' % 3 ≠ 0 := by
  have hm4 : 4 ≤ m := hd.1
  obtain ⟨k', u, hk, hu1, hu3⟩ := op114_n9_valuation (m - 1) (by omega)
  have hk1 : 1 ≤ k' := by
    rcases Nat.eq_zero_or_pos k' with h0 | h0
    · exfalso
      rw [h0, Nat.pow_zero, Nat.one_mul] at hk
      have hmod : (m - 1) % 3 = 0 := Nat.sub_mod_eq_zero_of_mod_eq (by rw [hd.2])
      rw [← hk] at hmod
      exact hu3 hmod
    · exact h0
  exact ⟨k', u, hk1, by omega, hu1, hu3⟩

/-- **THE DESCENT IS UNIQUE**: `1 + 3^k₁ m₁ = 1 + 3^k₂ m₂` with both cores coprime to three forces the same cut. -/
-- LABEL: NEW (`op114_n9_valuation_unique`)
theorem op114_n9_descent_unique {k₁ m₁ k₂ m₂ : Nat} (h₁ : m₁ % 3 ≠ 0) (h₂ : m₂ % 3 ≠ 0)
    (h : 1 + 3^k₁ * m₁ = 1 + 3^k₂ * m₂) : k₁ = k₂ ∧ m₁ = m₂ :=
  op114_n9_valuation_unique k₁ k₂ m₁ m₂ h₁ h₂ (Nat.add_left_cancel h)

/-- **THE DESCENT ON A NATURAL ORIGIN TERMINATES** (induction form): a property of origins that holds at the
terminal origins (`1` and `2 mod 3`) and is inherited from the descendant `m'` whenever `m = 1 + 3^k' m'`,
holds at every origin coprime to three. -/
-- LABEL: NEW (strong induction on the origin; `op114_n9_descent_exists`)
theorem op114_n9_origin_descent_induction (P : Nat → Prop)
    (h1 : P 1) (h2 : ∀ m, 1 ≤ m → m % 3 = 2 → P m)
    (hstep : ∀ m k' m', 4 ≤ m → m % 3 = 1 → 1 ≤ k' → m = 1 + 3^k' * m' → 1 ≤ m' → m' % 3 ≠ 0 → P m' → P m) :
    ∀ m, 1 ≤ m → m % 3 ≠ 0 → P m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hm3
    rcases op114_n9_origin_trichotomy m hm hm3 with h1' | h2' | hd
    · rw [h1']; exact h1
    · exact h2 m hm h2'
    · obtain ⟨k', m', hk', hm', hm'1, hm'3⟩ := op114_n9_descent_exists m hd
      have hlt : m' < m := by
        have hle : m' ≤ 3^k' * m' := Nat.le_mul_of_pos_left m' (Nat.pow_pos (by decide : 0 < 3))
        omega
      exact hstep m k' m' hd.1 hd.2 hk' hm' hm'1 hm'3 (ih m' hlt hm'1 hm'3)

/-- **THE DESCENT STEP -- NOT PROVED** (the unpaid premise, named once): a dust chart has a complete-bad
descendant chart `(s + k, k', m')` whose origin is closed, or whose child is witnessed (so that an open
descendant is a counterexample chart too). -/
-- LABEL: NEW (definition; the missing implication of the residual statement)
def op114_n9_descent_step : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → op114_n9_dust_chart s k m →
    ∃ k' m', 1 ≤ k' ∧ m = 1 + 3^k' * m' ∧ 1 ≤ m' ∧ m' % 3 ≠ 0 ∧
      GSTOmegaInfiniteBadTrace (s + k) k' m' ∧
      (GSTOriginClosed (s + k) k' (m' % 3) ∨
        GSTNavigationWitness (gstNavigationConstant (s + k + k') m'))

/-- **A MINIMAL ORIGIN**: `m = 1`, `m = 2 mod 3`, or a dust origin whose (unique) descendant chart has a
closed origin. -/
-- LABEL: NEW (definition)
def op114_n9_minimal_origin (s k m : Nat) : Prop :=
  m = 1 ∨ m % 3 = 2 ∨
    ∃ k' m', 1 ≤ k' ∧ m = 1 + 3^k' * m' ∧ 1 ≤ m' ∧ m' % 3 ≠ 0 ∧ GSTOriginClosed (s + k) k' (m' % 3)

/-- **THE ASSEMBLY.**  Under the descent step, a least counterexample chart (N3's `op114_n3_minimal_bad_chart`
L571: least origin, then least scale, no counterexample descendant) has a MINIMAL ORIGIN: `m = 1`, `m = 2 mod 3`,
or a closed descendant.  The descent on a natural `m` terminates (`op114_n9_origin_descent_induction`), so
nothing else can be least. -/
-- LABEL: NEW (N3 `op114_n3_minimal_bad_chart` × N3 `op114_n3_descent` L520 × the descent step)
theorem op114_n9_minimal_bad_chart_is_minimal_origin (hstep : op114_n9_descent_step)
    (h : ∃ s k m, op114_n3_bad_chart s k m) :
    ∃ s k m, op114_n3_bad_chart s k m ∧ op114_n9_minimal_origin s k m := by
  obtain ⟨s₁, k₁, m₁, hb₁, hnodesc, -, -⟩ := op114_n3_minimal_bad_chart h
  refine ⟨s₁, k₁, m₁, hb₁, ?_⟩
  rcases op114_n9_origin_trichotomy m₁ hb₁.2.2.1 hb₁.2.2.2.1 with h1 | h2 | hd
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · obtain ⟨k', m', hk', hm', hm'1, hm'3, hbad', hclosed⟩ :=
      hstep s₁ k₁ m₁ hb₁.1 hb₁.2.1 ⟨hb₁, hd⟩
    by_cases hcl : GSTOriginClosed (s₁ + k₁) k' (m' % 3)
    · exact Or.inr (Or.inr ⟨k', m', hk', hm', hm'1, hm'3, hcl⟩)
    · exfalso
      have hw : GSTNavigationWitness (gstNavigationConstant (s₁ + k₁ + k') m') := by
        rcases hclosed with hc | hw
        · exact absurd hc hcl
        · exact hw
      have hs₁ : 1 ≤ s₁ := hb₁.1
      have hk₁ : 1 ≤ k₁ := hb₁.2.1
      exact hnodesc (s₁ + k₁) k' m' ⟨rfl, hk', hm', hm'1, hm'3⟩
        ⟨by omega, hk', hm'1, hm'3, hcl, hw, hbad'⟩

/-- **THE RESIDUAL STATEMENT RESTRICTED TO MINIMAL ORIGINS** (ErdosTernary2.lean L7058 on the charts whose
origin is minimal). -/
-- LABEL: NEW (definition)
def op114_n9_residual_minimal : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
    GSTNavigationWitness (gstNavigationConstant (s+k) m) → op114_n9_minimal_origin s k m →
    ¬ GSTOmegaInfiniteBadTrace s k m

/-- **THE ASSEMBLY, CLOSED**: the descent step and the residual statement on minimal origins give residual
termination. -/
-- LABEL: NEW (`op114_n9_minimal_bad_chart_is_minimal_origin`)
theorem op114_n9_termination_of_descent_step_and_minimal (hstep : op114_n9_descent_step)
    (hmin : op114_n9_residual_minimal) : GSTResidualOmegaTermination := by
  intro s k m hs hk hm hm3 hnc hw hbad
  obtain ⟨s₁, k₁, m₁, hb₁, hmo⟩ :=
    op114_n9_minimal_bad_chart_is_minimal_origin hstep ⟨s, k, m, hs, hk, hm, hm3, hnc, hw, hbad⟩
  exact hmin s₁ k₁ m₁ hb₁.1 hb₁.2.1 hb₁.2.2.1 hb₁.2.2.2.1 hb₁.2.2.2.2.1 hb₁.2.2.2.2.2.1 hmo hb₁.2.2.2.2.2.2

/-- Residual termination gives the restricted statement (a weakening of L7058). -/
-- LABEL: NEW (weakening of L7058)
theorem op114_n9_residual_minimal_of_termination (hT : GSTResidualOmegaTermination) :
    op114_n9_residual_minimal :=
  fun s k m hs hk hm hm3 hnc hw _ => hT s k m hs hk hm hm3 hnc hw

/-- **THE LEDGER**: residual termination iff the descent step and the residual statement on minimal origins
(under termination the descent step is vacuous: no counterexample chart exists). -/
-- LABEL: NEW (`op114_n9_termination_of_descent_step_and_minimal`)
theorem op114_n9_termination_iff_descent_step_and_minimal :
    GSTResidualOmegaTermination ↔ op114_n9_descent_step ∧ op114_n9_residual_minimal := by
  constructor
  · intro hT
    refine ⟨?_, op114_n9_residual_minimal_of_termination hT⟩
    intro s k m _ _ ⟨hb, _⟩
    have hno := hT s k m hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    exact absurd hb.2.2.2.2.2.2 hno
  · intro ⟨hstep, hmin⟩
    exact op114_n9_termination_of_descent_step_and_minimal hstep hmin

/-- **BOSS'S INFINITY ON THE MINIMAL-ORIGIN CHARTS** (DIR:38-39 restricted; no child witness is needed). -/
-- LABEL: NEW (definition; MY9 `my9INFINITY` L93 on the minimal-origin charts)
def op114_n9_infinity_minimal : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
    op114_n9_minimal_origin s k m → my9INFINITY s k m

/-- **THE LEDGER IN INFINITY FORM**: residual termination iff the descent step and INFINITY on the
minimal-origin charts (the child witness is disposable, N3 L749 / L776). -/
-- LABEL: NEW (`op114_n9_termination_iff_descent_step_and_minimal` × N3 `op114_n3_infinity_iff_not_bad` L749, `op114_n3_infinity_of_termination_open` L776)
theorem op114_n9_termination_iff_descent_step_and_infinity_minimal :
    GSTResidualOmegaTermination ↔ op114_n9_descent_step ∧ op114_n9_infinity_minimal := by
  constructor
  · intro hT
    exact ⟨((op114_n9_termination_iff_descent_step_and_minimal).1 hT).1,
      fun s k m hs hk hm hm3 hnc _ => op114_n3_infinity_of_termination_open hT s k m hs hk hm hm3 hnc⟩
  · intro ⟨hstep, hinf⟩
    exact op114_n9_termination_of_descent_step_and_minimal hstep
      (fun s k m hs hk hm hm3 hnc _ hmo hbad =>
        (op114_n3_infinity_iff_not_bad s k m).1 (hinf s k m hs hk hm hm3 hnc hmo) hbad)

#print axioms op114_n9_parent_digit
#print axioms op114_n9_parent_carry
#print axioms op114_n9_parent_core_mod_three
#print axioms op114_n9_parent_row_reads_diagonal
#print axioms op114_n9_parent_reads_diagonal
#print axioms op114_n9_parent_row_diag
#print axioms op114_n9_child_reads_diagonal
#print axioms op114_n9_dust_of_no_fire
#print axioms op114_n9_pow_cancel
#print axioms op114_n9_valuation_unique
#print axioms op114_n9_no_fire_of_dust
#print axioms op114_n9_dust_bad_first_block
#print axioms op114_n9_dust_chart_no_guard_in_block
#print axioms op114_n9_exit_in_band_fires
#print axioms op114_n9_exit_in_band_not_dust
#print axioms op114_n9_fire_is_survive
#print axioms op114_n9_fire_survive_le
#print axioms op114_n9_fire_kills_bad_trace
#print axioms op114_n9_fire_infinity
#print axioms op114_n9_nonhappy_jump_nonnegative
#print axioms op114_n9_jump_negative_iff_happy
#print axioms op114_n9_parent_digit_lt_three
#print axioms op114_n9_jump_negative_iff_guard
#print axioms op114_n9_bad_trace_no_negative_jump
#print axioms op114_n9_exit_jump_value
#print axioms op114_n9_row_four_class_exits
#print axioms op114_n9_row_four_class_jump
#print axioms op114_n9_origin_trichotomy
#print axioms op114_n9_valuation
#print axioms op114_n9_descent_exists
#print axioms op114_n9_descent_unique
#print axioms op114_n9_origin_descent_induction
#print axioms op114_n9_minimal_bad_chart_is_minimal_origin
#print axioms op114_n9_termination_of_descent_step_and_minimal
#print axioms op114_n9_residual_minimal_of_termination
#print axioms op114_n9_termination_iff_descent_step_and_minimal
#print axioms op114_n9_termination_iff_descent_step_and_infinity_minimal
