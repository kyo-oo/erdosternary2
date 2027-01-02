import ErdosTernary2
import R6OdometerLocalityLaw
import N1SpectralBadSpaceLaw
import N11RhoLawLaw
import N3RegenerationLaw

/-!
# Operation 114, seat O4 (wave 20) — THE SIGNED-SHEET RE-COORDINATE LAW

Boss.  Repository mathematics only: the monolith `ErdosTernary2.lean` (line numbers refer to it), seat R6's law
`R6OdometerLocalityLaw.lean` (the residual Ω∞ parent orbit is an odometer in the child origin `m`: the parent cell at
index `j` depends only on `m mod 3^(j+1)`), seat N1's law `N1SpectralBadSpaceLaw.lean` (the Navigation shift, the lift
residue law, the digit odometer), seat N11's law `N11RhoLawLaw.lean` (the lift trichotomy, the survivor count), seat N3's
law `N3RegenerationLaw.lean` (the descent order of the descent certificate), and Boss's own words: "spaces may be changed
provided invariants proven" and "Define an operation that changes the numerology of the space itself, with a unified
equation fixing what it moves and what it preserves" (OPERATION-114-DIRECTIVE L57-58, HFTAIL_HANDOFF L18); "Native
increment (u→u+t3^n) fixes lower normalized rows and increments row (n) by (t mod 3)" (HFTAIL_HANDOFF L41); the sheets
(NULL / GST+ carry-zero sheet, ALT− signed sheets), SURVIVE (the Happy Gate), the bad space, the Paradox energy
"one quantum leaves the FUTURE and enters the PAST", causality "the future cannot rewrite the past".

THE OPERATION.  `op114_o4_recoord j t m := m + t * 3^j`: on a chart `(s,k,m)` and a cut `j`, the three worlds
`m`, `m + 3^j`, `m + 2·3^j` are the three lifts of the class `m mod 3^j` at row `j` (N11).  The unified equation fixes
what it MOVES — the parent digit at row `j` (rotated by `t`: the digit odometer) and the FUTURE of the child — and what
it PRESERVES — every parent cell below `j`, the carry into row `j` (the sheet is not moved), the Paradox PAST of the
child at the cut, and, on a signed sheet, the bad prefix through row `j`.

RESULTS.
  §1 THE CONSERVATION LAWS.  (a) cells below the cut unchanged; (b) the carry at the cut shared; (c) on a signed
      sheet all three worlds are bad at the cut row; (d) the bad prefix through row `j` is invariant on a signed sheet
      (`op114_o4_badPrefix_signed`), while on the carry-zero sheet exactly two of the three worlds keep it
      (`op114_o4_badPrefix_count_gate`); (e) the child changes by a multiple of `3^j` — whole quanta of the cut row,
      all injected into the FUTURE, the PAST untouched, and every world's energy is its own perfect-power origin;
      (f) the return transfer: the complementary trit returns every parent cell through the cut; three steps at cut
      `j` are one step at cut `j+1` and return every cell through row `j`.
  §2 THE ROW DICHOTOMY.  A row is bad iff it is signed or reads a digit other than two; a row exits iff it is a
      carry-zero row reading digit two.  "The zero-lift can only exit at carry-0/3 rows."
  §3 DESCENT COMPATIBILITY.  The re-coordinate at the descent cut is the re-coordinate of the descendant's origin.
  §4 THE REDUCED STATEMENT.  Residual termination ⟺ on every open chart with a child witness some carry-zero row
      reads digit two (`op114_o4_reduced`): no natural origin takes the non-SURVIVE branch at every carry-zero row
      forever.  An equivalent restatement of the campaign's one missing statement — NOT a proof of it.
  §5 THE THINNING PRODUCT.  `N_r · ∏_{i<r} N_i = ∏_{i<r} (3 N_i − g_i)` and its density form
      `N_r / 3^r = ∏_{i<r} (1 − g_i / (3 N_i))`: the exact form of Boss's spectral law of bad infinity, each factor
      between `2/3` and `1`.  Kernel-decided on chart `(1,1)`.  The per-path count of non-SURVIVE trits at the
      carry-zero rows of one class is N11's `2` per row (`op114_n11_lift_bad_count_null`); the number of those
      re-coordinates of a survivor class that STAY bad is not `2^q` in general (a changed trit moves the carry into
      the next row), which is why the exact law is the aggregate product and not a product along one path.
Residual termination (`GSTResidualOmegaTermination`, L7058) and the target are **not proved** here.
Tactics: exact, show, rw, refine, intro, rintro, obtain, by_cases, unfold, congr, rfl, omega (linear leaves on atoms),
decide on closed chart numerals (exponents ≤ 234, the range of N11's decided rows).  No sorry / admit / axiom /
native_decide / set_option.
-/

/-! ## §0 The operation and the sheets -/

/-- **THE SIGNED-SHEET RE-COORDINATE.**  On a chart `(s,k,m)` and a cut `j`, advance the origin by `t · 3^j`: the three
worlds `t = 0, 1, 2` are the three lifts of the class `m mod 3^j` at row `j` (N11's `op114_n11_lift`).  The equation
fixes what moves (the digit at row `j`, the FUTURE of the child) and what is preserved (the cells below `j`, the carry
into row `j`, the PAST of the child at the cut).  LABEL: NEW (definition; HFTAIL_HANDOFF L18, L41). -/
def op114_o4_recoord (j t m : Nat) : Nat := m + t * 3^j

/-- THE CARRY-ZERO SHEET (NULL / GST+): the carry into the cut row is `0` or `3`.  There exactly one of the three worlds
is the SURVIVE cell (a Happy Gate: digit two at carry 0 or 3).  LABEL: NEW (definition; PB `pb_orbit_carry_zero_sheet`). -/
def op114_o4_gateSheet (C : Nat) : Prop := C = 0 ∨ C = 3

/-- THE SIGNED SHEETS (ALT−): the carry into the cut row is `1` or `2`.  There all three worlds are bad at the cut row.
LABEL: NEW (definition; PB `pb_orbit_signed_sheets`). -/
def op114_o4_signedSheet (C : Nat) : Prop := C = 1 ∨ C = 2

/-! ## §1 The re-coordinate on charts: what it moves and what it preserves -/

/-- The re-coordinate in the form of N1's lifts (`ρ + 3^r * d`).  LABEL: NEW (definitional). -/
theorem op114_o4_recoord' (j t m : Nat) : op114_o4_recoord j t m = m + 3^j * t := by
  unfold op114_o4_recoord
  rw [Nat.mul_comm]

/-- The re-coordinate is N11's lift of the class, trit for trit.  LABEL: NEW (definitional). -/
theorem op114_o4_recoord_eq_lift (j t m : Nat) : op114_o4_recoord j t m = op114_n11_lift m j t := by
  unfold op114_o4_recoord op114_n11_lift
  rw [Nat.mul_comm]

/-- The zero re-coordinate is the identity.  LABEL: NEW (core arithmetic). -/
theorem op114_o4_recoord_zero (j m : Nat) : op114_o4_recoord j 0 m = m := by
  unfold op114_o4_recoord
  rw [Nat.zero_mul, Nat.add_zero]

/-- WHAT THE RE-COORDINATE PRESERVES (classes): it fixes every class below the cut.  LABEL: NEW (core arithmetic). -/
theorem op114_o4_recoord_mod (j t m i : Nat) (hi : i < j) :
    op114_o4_recoord j t m % 3^(i+1) = m % 3^(i+1) := by
  have hj : 3^j = 3^(i+1) * 3^(j - (i+1)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  unfold op114_o4_recoord
  rw [hj, Nat.mul_left_comm, Nat.add_mul_mod_self_left]

/-- WHAT THE RE-COORDINATE PRESERVES (the cut): the class at the cut is fixed.  LABEL: NEW (core arithmetic). -/
theorem op114_o4_recoord_mod_self (j t m : Nat) : op114_o4_recoord j t m % 3^j = m % 3^j := by
  unfold op114_o4_recoord
  exact Nat.add_mul_mod_self_right _ _ _

/-- **(a) CONSERVATION LAW — THE CELLS BELOW THE CUT.**  The re-coordinate changes no parent cell at any index `i < j`
(causality: the future cannot rewrite the past).  LABEL: NEW (seat R6 `op114_r6_local_digit`, `op114_r6_local_carry`). -/
theorem op114_o4_cells_below (s k m j t i : Nat) (hs : 1 ≤ s) (hi : i < j) :
    (gstOmega s k (op114_o4_recoord j t m) i).parentDigit = (gstOmega s k m i).parentDigit ∧
      (gstOmega s k (op114_o4_recoord j t m) i).parentCarry = (gstOmega s k m i).parentCarry :=
  ⟨op114_r6_local_digit s k (op114_o4_recoord j t m) m i hs (op114_o4_recoord_mod j t m i hi),
    op114_r6_local_carry s k (op114_o4_recoord j t m) m i hs (op114_o4_recoord_mod j t m i hi)⟩

/-- **(b) CONSERVATION LAW — THE CARRY AT THE CUT.**  The three worlds share the carry into row `j`: the re-coordinate
does not move the sheet.  LABEL: RESTATEMENT (of seat N1 `op114_n1_lift_carry` through N11 `op114_n11_lift_carry`). -/
theorem op114_o4_carry_shared (s k m j t : Nat) (hs : 1 ≤ s) :
    (gstOmega s k (op114_o4_recoord j t m) j).parentCarry = (gstOmega s k m j).parentCarry := by
  rw [(op114_n11_fields s k (op114_o4_recoord j t m) j).2, (op114_n11_fields s k m j).2, op114_o4_recoord_eq_lift]
  exact op114_n11_lift_carry s k m j t hs

/-- **DIGIT ODOMETER FOR EVERY CHART.**  The world `m + t·3^j` carries at row `j` the digit `(e + t) % 3`, where `e` is
the digit of `m` at row `j`: the re-coordinate moves the digit at the cut and nothing else of the row.
LABEL: NEW (the proof of seat N1 `op114_n1_lift_digit` without its class hypothesis: N1's lift residue law holds for
every lift `d`). -/
theorem op114_o4_digit_rotated (s k m j t : Nat) (hs : 1 ≤ s) :
    (gstOmega s k (op114_o4_recoord j t m) j).parentDigit = ((gstOmega s k m j).parentDigit + t) % 3 := by
  rw [(op114_n11_fields s k (op114_o4_recoord j t m) j).1, (op114_n11_fields s k m j).1, op114_o4_recoord']
  have hres := op114_n1_lift_residue s k m j hs t
  have hsplit : op114_n1_X s k m % 3^(j+1) = op114_n1_X s k m % 3^j + 3^j * gstDigit (op114_n1_X s k m) j :=
    op114_n1_split_mod (op114_n1_X s k m) j
  have hu : 3^j * gstDigit (op114_n1_X s k m) j + 3^j * t =
      3^(j+1) * ((gstDigit (op114_n1_X s k m) j + t) / 3) + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3) := by
    calc 3^j * gstDigit (op114_n1_X s k m) j + 3^j * t = 3^j * (gstDigit (op114_n1_X s k m) j + t) :=
          (Nat.mul_add _ _ _).symm
      _ = 3^j * (3 * ((gstDigit (op114_n1_X s k m) j + t) / 3) + (gstDigit (op114_n1_X s k m) j + t) % 3) := by
          rw [Nat.div_add_mod]
      _ = 3^j * 3 * ((gstDigit (op114_n1_X s k m) j + t) / 3) + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3) := by
          rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3^(j+1) * ((gstDigit (op114_n1_X s k m) j + t) / 3) + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3) := by
          rw [Nat.pow_succ]
  have hlt : op114_n1_X s k m % 3^j + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3) < 3^(j+1) := by
    have h3 : 3^(j+1) = 3^j * 3 := Nat.pow_succ 3 j
    have hp : 0 < 3^j := Nat.pow_pos (show 0 < 3 from by decide)
    have h1 : op114_n1_X s k m % 3^j < 3^j := Nat.mod_lt _ hp
    have h2 : 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3) ≤ 3^j * 2 :=
      op114_n1_pow_mul_le j ((gstDigit (op114_n1_X s k m) j + t) % 3) (by
        have := show (gstDigit (op114_n1_X s k m) j + t) % 3 < 3 from Nat.mod_lt _ (show 0 < 3 from by decide)
        omega)
    omega
  have hmod : (op114_n1_X s k m + 3^j * t) % 3^(j+1) =
      op114_n1_X s k m % 3^j + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3) := by
    calc (op114_n1_X s k m + 3^j * t) % 3^(j+1) = (op114_n1_X s k m % 3^(j+1) + 3^j * t) % 3^(j+1) :=
          (Nat.mod_add_mod _ _ _).symm
      _ = (op114_n1_X s k m % 3^j + (3^j * gstDigit (op114_n1_X s k m) j + 3^j * t)) % 3^(j+1) := by
          rw [hsplit, Nat.add_assoc]
      _ = (op114_n1_X s k m % 3^j +
            (3^(j+1) * ((gstDigit (op114_n1_X s k m) j + t) / 3) + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3))) %
            3^(j+1) := by
          rw [hu]
      _ = (op114_n1_X s k m % 3^j + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3) +
            3^(j+1) * ((gstDigit (op114_n1_X s k m) j + t) / 3)) % 3^(j+1) := by
          rw [← Nat.add_assoc, Nat.add_right_comm]
      _ = (op114_n1_X s k m % 3^j + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3)) % 3^(j+1) :=
        Nat.add_mul_mod_self_left _ _ _
      _ = op114_n1_X s k m % 3^j + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3) := Nat.mod_eq_of_lt hlt
  calc gstDigit (op114_n1_X s k (m + 3^j * t)) j = (op114_n1_X s k (m + 3^j * t) % 3^(j+1)) / 3^j % 3 :=
        digit_identity _ _
    _ = ((op114_n1_X s k m + 3^j * t) % 3^(j+1)) / 3^j % 3 := by rw [hres]
    _ = (op114_n1_X s k m % 3^j + 3^j * ((gstDigit (op114_n1_X s k m) j + t) % 3)) / 3^j % 3 := by rw [hmod]
    _ = ((op114_n1_X s k m % 3^j + (gstDigit (op114_n1_X s k m) j + t) % 3 * 3^j) / 3^j) % 3 := by
        rw [Nat.mul_comm (3^j) ((gstDigit (op114_n1_X s k m) j + t) % 3)]
    _ = (op114_n1_X s k m % 3^j / 3^j + (gstDigit (op114_n1_X s k m) j + t) % 3) % 3 :=
        congrArg (fun x : Nat => x % 3) (Nat.add_mul_div_right _ _ (Nat.pow_pos (show 0 < 3 from by decide)))
    _ = (0 + (gstDigit (op114_n1_X s k m) j + t) % 3) % 3 := by
        have hpsi : op114_n1_X s k m % 3^j / 3^j = 0 :=
          Nat.div_eq_of_lt (show op114_n1_X s k m % 3^j < 3^j from
            Nat.mod_lt _ (show 0 < 3^j from Nat.pow_pos (show 0 < 3 from by decide)))
        rw [hpsi]
    _ = (gstDigit (op114_n1_X s k m) j + t) % 3 := by rw [Nat.zero_add, Nat.mod_mod]

/-- A signed row is a bad row: on ALT− no digit two can be a Happy Gate.  LABEL: NEW (N11 `op114_n11_badRow_iff`). -/
theorem op114_o4_bad_signed_row (s k m j : Nat) (hC : op114_o4_signedSheet (gstOmega s k m j).parentCarry) :
    op114_n11_badRow s k m j := by
  rw [op114_n11_badRow_iff]
  have hC' : op114_n11_carry s k m j = 1 ∨ op114_n11_carry s k m j = 2 := by
    rw [← (op114_n11_fields s k m j).2]
    exact hC
  unfold GSTBadPair
  rintro ⟨h2, hC''⟩
  omega

/-- **(c) ON A SIGNED SHEET ALL THREE WORLDS ARE BAD AT THE CUT ROW.**  No re-coordinate of a signed cut creates a
SURVIVE cell there.  LABEL: RESTATEMENT (of seat N11 `op114_n11_lift_bad_alt`, on the chart). -/
theorem op114_o4_bad_at_cut_signed (s k m j t : Nat) (hs : 1 ≤ s)
    (hC : op114_o4_signedSheet (gstOmega s k m j).parentCarry) :
    op114_n11_badRow s k (op114_o4_recoord j t m) j := by
  rw [op114_o4_recoord_eq_lift]
  have hC' : op114_n11_carry s k m j = 1 ∨ op114_n11_carry s k m j = 2 := by
    rw [← (op114_n11_fields s k m j).2]
    exact hC
  exact op114_n11_lift_bad_alt s k m j t hs hC'

/-- **(d) THE SIGNED-SHEET INVARIANCE.**  On a signed sheet the bad prefix through row `j` is invariant under the
re-coordinate: whether the parent stream is bad on rows `0..j` depends only on the class `m mod 3^j` there.
LABEL: NEW ((a) + (c) through seat R6 `op114_r6_badPrefix_iff`, `op114_r6_gate_zero_congr`). -/
theorem op114_o4_badPrefix_signed (s k m j t : Nat) (hs : 1 ≤ s)
    (hC : op114_o4_signedSheet (gstOmega s k m j).parentCarry) :
    GSTOmegaBadPrefix s k (op114_o4_recoord j t m) (j+1) ↔ GSTOmegaBadPrefix s k m (j+1) := by
  rw [op114_r6_badPrefix_iff, op114_r6_badPrefix_iff]
  constructor
  · intro h i hi
    by_cases hij : i = j
    · have hij' : i = j := hij
      rw [hij']
      exact op114_o4_bad_signed_row s k m j hC
    · intro hz
      exact h i (by omega) ((op114_r6_gate_zero_congr s k (op114_o4_recoord j t m) m i hs
        (op114_o4_recoord_mod j t m i (by omega))).mpr hz)
  · intro h i hi
    by_cases hij : i = j
    · have hij' : i = j := hij
      rw [hij']
      exact op114_o4_bad_at_cut_signed s k m j t hs hC
    · intro hz
      exact h i (by omega) ((op114_r6_gate_zero_congr s k m (op114_o4_recoord j t m) i hs
        (op114_o4_recoord_mod j t m i (by omega)).symm).mpr hz)

/-- **(d') ON THE CARRY-ZERO SHEET EXACTLY TWO OF THE THREE WORLDS KEEP THE BAD PREFIX THROUGH ROW `j`**: the digit-two
world is the SURVIVE cell and exits.  (Complete-bad is not invariant there: N5.)  LABEL: NEW (N11
`op114_n11_lift_bad_count_null` × N1 `op114_n1_badPrefix_lift_iff`). -/
theorem op114_o4_badPrefix_count_gate (s k m j : Nat) (hs : 1 ≤ s) (hm : m < 3^j)
    (hC : op114_o4_gateSheet (gstOmega s k m j).parentCarry) (hb : GSTOmegaBadPrefix s k m j) :
    (List.range 3).countP (fun t => op114_n1_badB s k (op114_o4_recoord j t m) (j+1)) = 2 := by
  have hC' : op114_n11_carry s k m j = 0 ∨ op114_n11_carry s k m j = 3 := by
    rw [← (op114_n11_fields s k m j).2]
    exact hC
  have hcongr : (List.range 3).countP (fun t => op114_n1_badB s k (op114_o4_recoord j t m) (j+1)) =
      (List.range 3).countP (fun t => decide (op114_n11_badRow s k (op114_n11_lift m j t) j)) := by
    apply List.countP_congr
    intro t ht
    have hiff : GSTOmegaBadPrefix s k (op114_o4_recoord j t m) (j+1) ↔
        op114_n11_badRow s k (op114_n11_lift m j t) j := by
      rw [op114_o4_recoord', op114_n1_badPrefix_lift_iff s k m t j hs hm]
      exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
    rw [op114_n1_badB_iff s k (op114_o4_recoord j t m) (j+1), decide_eq_true_iff, hiff]
  rw [hcongr]
  exact op114_n11_lift_bad_count_null s k m j hs hm hC'

/-- **(e) WHAT THE RE-COORDINATE MOVES IN THE CHILD**: the child Navigation Constant changes by a multiple of `3^j` —
whole quanta of the cut row.  LABEL: NEW (seat R6 `op114_r6_nav_const_local`; monotonicity of the power). -/
theorem op114_o4_child_shift (s k m j t : Nat) (hs : 1 ≤ s) :
    ∃ D : Nat, gstNavigationConstant (s+k) (op114_o4_recoord j t m) =
      gstNavigationConstant (s+k) m + 3^j * D := by
  have hloc := op114_r6_nav_const_local s k (op114_o4_recoord j t m) m j hs (op114_o4_recoord_mod_self j t m)
  have hmono : 4^(3^(s+k) * m) ≤ 4^(3^(s+k) * op114_o4_recoord j t m) :=
    Nat.pow_le_pow_right (show 0 < 4 from by decide) (Nat.mul_le_mul_left _ (by unfold op114_o4_recoord; omega))
  have hle : gstNavigationConstant (s+k) m ≤ gstNavigationConstant (s+k) (op114_o4_recoord j t m) := by
    unfold gstNavigationConstant
    exact Nat.div_le_div_right hmono
  refine ⟨gstNavigationConstant (s+k) (op114_o4_recoord j t m) / 3^j -
    gstNavigationConstant (s+k) m / 3^j, ?_⟩
  have ha : gstNavigationConstant (s+k) m / 3^j ≤ gstNavigationConstant (s+k) (op114_o4_recoord j t m) / 3^j :=
    Nat.div_le_div_right hle
  have hdm := Nat.div_add_mod (gstNavigationConstant (s+k) (op114_o4_recoord j t m)) (3^j)
  have hd := Nat.div_add_mod (gstNavigationConstant (s+k) m) (3^j)
  have hsub : 3^j * (gstNavigationConstant (s+k) (op114_o4_recoord j t m) / 3^j -
      gstNavigationConstant (s+k) m / 3^j) =
      3^j * (gstNavigationConstant (s+k) (op114_o4_recoord j t m) / 3^j) -
        3^j * (gstNavigationConstant (s+k) m / 3^j) := Nat.mul_sub _ _ _
  have hr : gstNavigationConstant (s+k) (op114_o4_recoord j t m) % 3^j = gstNavigationConstant (s+k) m % 3^j := hloc
  rw [hsub]
  omega

/-- **(e) CONSERVATION LAW — THE PARADOX PAST.**  The re-coordinate does not touch the past of the child at the cut:
the change lies in the FUTURE alone (causality).  LABEL: NEW (`gstParadoxPast` L8279 × seat R6 locality). -/
theorem op114_o4_past_invariant (s k m j t : Nat) (hs : 1 ≤ s) :
    gstParadoxPast (s+k) (gstNavigationConstant (s+k) (op114_o4_recoord j t m)) j =
      gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) j := by
  unfold gstParadoxPast
  congr 1
  exact op114_r6_nav_const_local s k (op114_o4_recoord j t m) m j hs (op114_o4_recoord_mod_self j t m)

/-- **(e) THE ENERGY OF EVERY WORLD IS ITS OWN PERFECT-POWER ORIGIN** — the conservation law of the composite Π cell
(PB `pbRotate_conserves_energy`) read on the chart.  LABEL: NEW (`gst_infinite_paradox_energy_conservation` L6830 ×
`gst_navigation_decomposition` L5220). -/
theorem op114_o4_energy_world (s k m j t j' : Nat) (hs : 1 ≤ s) :
    gstInfiniteParadoxEnergy (s+k) (gstNavigationConstant (s+k) (op114_o4_recoord j t m)) j' =
      4^(3^(s+k) * op114_o4_recoord j t m) := by
  rw [gst_infinite_paradox_energy_conservation, gst_navigation_decomposition _ _ (show 1 ≤ s+k from by omega)]

/-- The Ω∞ state's Paradox energy of the re-coordinated chart, at every index.  LABEL: NEW (L6878). -/
theorem op114_o4_state_energy (s k m j t j' : Nat) (hs : 1 ≤ s) :
    (gstOmega s k (op114_o4_recoord j t m) j').paradoxEnergy = 4^(3^(s+k) * op114_o4_recoord j t m) :=
  op114_o4_energy_world s k m j t j' hs

/-- **(e) WHAT THE RE-COORDINATE INJECTS**: `D` whole quanta `3^(s+k+1+j)` of the cut row, all of them into the FUTURE;
the ORIGIN and the PAST are untouched, so the energy of the world grows by exactly that multiple.
LABEL: NEW (`gstParadoxFuture` L8276, `gstInfiniteParadoxEnergy` L6827). -/
theorem op114_o4_future_shift (s k m j t : Nat) (hs : 1 ≤ s) :
    ∃ D : Nat,
      gstNavigationConstant (s+k) (op114_o4_recoord j t m) = gstNavigationConstant (s+k) m + 3^j * D ∧
      gstParadoxFuture (s+k) (gstNavigationConstant (s+k) (op114_o4_recoord j t m)) j =
        gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) j + 3^(s+k+1+j) * D ∧
      gstInfiniteParadoxEnergy (s+k) (gstNavigationConstant (s+k) (op114_o4_recoord j t m)) j =
        gstInfiniteParadoxEnergy (s+k) (gstNavigationConstant (s+k) m) j + 3^(s+k+1+j) * D := by
  obtain ⟨D, hD⟩ := op114_o4_child_shift s k m j t hs
  refine ⟨D, hD, ?_, ?_⟩
  · unfold gstParadoxFuture
    rw [hD, Nat.mul_comm (3^j) D, Nat.add_mul_div_right _ _ (Nat.pow_pos (show 0 < 3 from by decide)), Nat.mul_add]
  · rw [gst_infinite_paradox_energy_conservation, gst_infinite_paradox_energy_conservation, hD]
    have h3 : 3^(s+k+1) * (3^j * D) = 3^(s+k+1+j) * D := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
    rw [Nat.mul_add, h3]
    omega

/-- **(f) RETURN TRANSFER (algebra).**  Re-coordinates at one cut add; three steps at cut `j` are one step at cut `j+1`.
LABEL: NEW (core arithmetic). -/
theorem op114_o4_recoord_add (j t t' m : Nat) :
    op114_o4_recoord j t' (op114_o4_recoord j t m) = op114_o4_recoord j (t + t') m := by
  unfold op114_o4_recoord
  rw [Nat.add_mul, ← Nat.add_assoc]

/-- Threefold application at cut `j` is the re-coordinate `+ 3^(j+1)`.  LABEL: NEW (core arithmetic). -/
theorem op114_o4_recoord_three (j m : Nat) : op114_o4_recoord j 3 m = op114_o4_recoord (j+1) 1 m := by
  unfold op114_o4_recoord
  rw [Nat.one_mul, Nat.mul_comm 3 (3^j), ← Nat.pow_succ]

/-- **(f) RETURN TRANSFER (the chart).**  The complementary trit returns every parent cell through the cut row: the
digit odometer undoes itself and the carry below the cut was never moved.  LABEL: NEW ((a), (b), digit odometer). -/
theorem op114_o4_return (s k m j t t' : Nat) (hs : 1 ≤ s) (_ht : t < 3) (_ht' : t' < 3) (hsum : t + t' = 3) :
    ∀ i, i ≤ j →
      (gstOmega s k (op114_o4_recoord j t' (op114_o4_recoord j t m)) i).parentDigit = (gstOmega s k m i).parentDigit ∧
      (gstOmega s k (op114_o4_recoord j t' (op114_o4_recoord j t m)) i).parentCarry = (gstOmega s k m i).parentCarry := by
  intro i hi
  rw [op114_o4_recoord_add]
  by_cases hij : i = j
  · have hij' : i = j := hij
    rw [hij']
    have hd := op114_o4_digit_rotated s k m j (t + t') hs
    have hc := op114_o4_carry_shared s k m j (t + t') hs
    have hlt : (gstOmega s k m j).parentDigit < 3 :=
      (op114_n11_fields s k m j).1 ▸ op114_n11_digit_lt_three s k m j
    rw [hd, hc, hsum]
    exact ⟨by omega, rfl⟩
  · exact op114_o4_cells_below s k m j _ i hs (by omega)

/-- **(f) THREEFOLD APPLICATION RETURNS THE CHART** on every row the cut reads: `m + 3·3^j` agrees with `m` on all
parent cells through row `j`.  LABEL: NEW ((a) at the next cut). -/
theorem op114_o4_return_three (s k m j : Nat) (hs : 1 ≤ s) :
    ∀ i, i ≤ j →
      (gstOmega s k (op114_o4_recoord j 3 m) i).parentDigit = (gstOmega s k m i).parentDigit ∧
      (gstOmega s k (op114_o4_recoord j 3 m) i).parentCarry = (gstOmega s k m i).parentCarry := by
  intro i hi
  rw [op114_o4_recoord_three]
  exact op114_o4_cells_below s k m (j+1) 1 i hs (by omega)

/-! ## §2 The row dichotomy: the exit is a carry-zero-row event -/

/-- **THE ROW DICHOTOMY.**  A row is bad iff its carry is signed (ALT−) or its digit is not two.  LABEL: NEW (N11
`op114_n11_survive_iff`, `op114_n11_carry_le_three`). -/
theorem op114_o4_row_iff (s k m j : Nat) :
    op114_n11_badRow s k m j ↔
      (op114_o4_signedSheet (gstOmega s k m j).parentCarry ∨ op114_n11_digit s k m j ≠ 2) := by
  have hs : op114_n11_survive s k m j ↔ op114_n11_digit s k m j = 2 ∧
      (op114_n11_carry s k m j = 0 ∨ op114_n11_carry s k m j = 3) := op114_n11_survive_iff s k m j
  have hC : op114_n11_carry s k m j ≤ 3 := op114_n11_carry_le_three s k m j
  have hf : (gstOmega s k m j).parentCarry = op114_n11_carry s k m j := (op114_n11_fields s k m j).2
  have hb : op114_n11_badRow s k m j ↔ ¬ op114_n11_survive s k m j := Iff.rfl
  unfold op114_o4_signedSheet
  rw [hb, hs]
  omega

/-- **THE EXIT.**  A row is a SURVIVE cell — the parent stream exits the bad space there — exactly when it is a
carry-zero row (NULL / GST+) reading digit two: the SURVIVE branch.  Hence the zero-lift (which keeps the class and its
digit) can only exit at carry-0/3 rows.  LABEL: NEW (N11 `op114_n11_survive_iff`). -/
theorem op114_o4_exit_iff (s k m j : Nat) :
    op114_n11_survive s k m j ↔
      op114_o4_gateSheet (gstOmega s k m j).parentCarry ∧ op114_n11_digit s k m j = 2 := by
  rw [(op114_n11_fields s k m j).2]
  constructor
  · intro h
    exact ⟨(op114_n11_survive_iff s k m j).mp h |>.2, (op114_n11_survive_iff s k m j).mp h |>.1⟩
  · rintro ⟨hg, h2⟩
    exact (op114_n11_survive_iff s k m j).mpr ⟨h2, hg⟩

/-- **COMPLETE-BAD MEANS NO CARRY-ZERO ROW READS DIGIT TWO.**  LABEL: NEW (the exit form on every row). -/
theorem op114_o4_complete_bad_iff (s k m : Nat) :
    GSTOmegaInfiniteBadTrace s k m ↔
      ∀ j, op114_o4_gateSheet (gstOmega s k m j).parentCarry → op114_n11_digit s k m j ≠ 2 := by
  constructor
  · intro h j hg h2
    have hz : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := (op114_o4_exit_iff s k m j).mpr ⟨hg, h2⟩
    exact h j hz
  · intro h j
    show GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
    intro hz
    obtain ⟨hg, h2⟩ := (op114_o4_exit_iff s k m j).mp hz
    exact h j hg h2

/-! ## §3 Descent compatibility -/

/-- **DESCENT COMPATIBILITY (algebra).**  For a residue-one chart `m = 1 + 3^k' · m'` (seat N3's descent order), the
re-coordinate at the descent cut is the re-coordinate of the descendant's origin.  LABEL: NEW (`op114_n3_descent`). -/
theorem op114_o4_descent_recoord {s k m s' k' m' : Nat} (hd : op114_n3_descent s k m s' k' m') (t : Nat) :
    op114_o4_recoord k' t m = 1 + 3^k' * (m' + t) := by
  obtain ⟨-, -, hm, -, -⟩ := hd
  unfold op114_o4_recoord
  rw [hm, Nat.mul_add (3^k') m' t, Nat.mul_comm t (3^k'), ← Nat.add_assoc]

/-- **DESCENT COMPATIBILITY (charts).**  The `t`-th world of a residue-one chart descends — trit for trit — to the `t`-th
world of its descendant, whenever that origin is open (`3 ∤ m' + t`).  LABEL: NEW (`op114_n3_descent`). -/
theorem op114_o4_descent_world {s k m s' k' m' : Nat} (hd : op114_n3_descent s k m s' k' m') (t : Nat)
    (ht : (m' + t) % 3 ≠ 0) : op114_n3_descent s k (op114_o4_recoord k' t m) s' k' (m' + t) := by
  have hm1 : 1 ≤ m' := hd.2.2.2.1
  exact ⟨hd.1, hd.2.1, op114_o4_descent_recoord hd t, by omega, ht⟩

/-- **THE THREE WORLDS OF A RESIDUE-ONE CHART SHARE THE ROWS ABOVE THE DESCENT CUT** and the carry into it.
LABEL: NEW ((a), (b) at `j = k'`). -/
theorem op114_o4_descent_worlds_share {s k m _s' k' _m' : Nat} (hs : 1 ≤ s) (t : Nat) :
    (∀ i, i < k' →
      (gstOmega s k (op114_o4_recoord k' t m) i).parentDigit = (gstOmega s k m i).parentDigit ∧
      (gstOmega s k (op114_o4_recoord k' t m) i).parentCarry = (gstOmega s k m i).parentCarry) ∧
      (gstOmega s k (op114_o4_recoord k' t m) k').parentCarry = (gstOmega s k m k').parentCarry :=
  ⟨fun i hi => op114_o4_cells_below s k m k' t i hs hi, op114_o4_carry_shared s k m k' t hs⟩

/-! ## §4 The reduced statement of residual termination -/

/-- **THE REDUCED STATEMENT.**  Residual termination holds iff on every open chart with a child witness some carry-zero
row reads digit two: no natural origin takes the non-SURVIVE branch at every carry-zero row forever.  The signed rows
ask nothing (they are bad for every digit, §1 (c)); the whole question sits on the carry-zero rows.  This is an
equivalent restatement of the campaign's one missing statement, not a proof of it.
LABEL: NEW (`gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty` L7040 × the exit form). -/
theorem op114_o4_reduced :
    GSTResidualOmegaTermination ↔
      ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
        GSTNavigationWitness (gstNavigationConstant (s+k) m) →
        ∃ j, op114_o4_gateSheet (gstOmega s k m j).parentCarry ∧ op114_n11_digit s k m j = 2 := by
  constructor
  · intro hT s k m hs hk hm hm3 hnc hw
    have hnb : ¬ GSTOmegaInfiniteBadTrace s k m := hT s k m hs hk hm hm3 hnc hw
    obtain ⟨j, hj⟩ := (gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty s k m).mp hnb
    have hz : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := hj
    exact ⟨j, (op114_o4_exit_iff s k m j).mp hz⟩
  · intro h s k m hs hk hm hm3 hnc hw
    intro hbad
    obtain ⟨j, hg, h2⟩ := h s k m hs hk hm hm3 hnc hw
    have hz : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := (op114_o4_exit_iff s k m j).mpr ⟨hg, h2⟩
    have hj : j ∈ GSTOmegaBadSet s k m := hbad j
    exact hj hz

/-- The per-chart reading: a chart is complete-bad iff its origin takes the non-SURVIVE branch at every carry-zero row
(§2), so the reduced statement says every open witnessed natural chart has a SURVIVE branch at a carry-zero row.
LABEL: NEW (`op114_o4_complete_bad_iff`). -/
theorem op114_o4_reduced_chart (s k m : Nat) :
    (∃ j, op114_o4_gateSheet (gstOmega s k m j).parentCarry ∧ op114_n11_digit s k m j = 2) ↔
      ¬ GSTOmegaInfiniteBadTrace s k m := by
  constructor
  · rintro ⟨j, hg, h2⟩ hbad
    have hz : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := (op114_o4_exit_iff s k m j).mpr ⟨hg, h2⟩
    exact hbad j hz
  · intro h
    obtain ⟨j, hj⟩ := (gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty s k m).mp h
    have hz : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := hj
    exact ⟨j, (op114_o4_exit_iff s k m j).mp hz⟩

/-! ## §5 The thinning product: Boss's spectral law of bad infinity as an exact product -/

/-- The product over the rows below `r`.  LABEL: NEW (definition; own recursion). -/
def op114_o4_prod (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | r+1 => op114_o4_prod f r * f r

/-- LABEL: NEW (definitional). -/
theorem op114_o4_prod_succ (f : Nat → Nat) (r : Nat) : op114_o4_prod f (r+1) = op114_o4_prod f r * f r := rfl

/-- **THE THINNING PRODUCT.**  `N_r · ∏_{i<r} N_i = ∏_{i<r} (3 N_i − g_i)`: at row `i` every survivor class keeps
three lifts unless its carry into row `i` is a carry-zero carry, where one of the three is the SURVIVE cell.
LABEL: NEW (N11 `op114_n11_count_succ`, `op114_n11_count_split`, `op114_n11_count_zero`). -/
theorem op114_o4_product (s k : Nat) (hs : 1 ≤ s) :
    ∀ r : Nat, op114_n11_N s k r * op114_o4_prod (op114_n11_N s k) r =
      op114_o4_prod (fun i => 3 * op114_n11_N s k i - op114_n11_g s k i) r := by
  intro r
  induction r with
  | zero =>
    rw [op114_n11_count_zero]
    try rfl
  | succ r ih =>
    have h2 := op114_n11_count_split s k r
    have h1 : op114_n11_N s k (r+1) = 3 * op114_n11_N s k r - op114_n11_g s k r := by
      rw [op114_n11_count_succ s k r hs]
      omega
    rw [op114_o4_prod_succ, op114_o4_prod_succ, h1]
    have hstep : (3 * op114_n11_N s k r - op114_n11_g s k r) *
          (op114_o4_prod (op114_n11_N s k) r * op114_n11_N s k r) =
        op114_o4_prod (fun i => 3 * op114_n11_N s k i - op114_n11_g s k i) r *
          (3 * op114_n11_N s k r - op114_n11_g s k r) := by
      rw [Nat.mul_comm (op114_o4_prod (op114_n11_N s k) r) (op114_n11_N s k r), ih]
      exact Nat.mul_comm _ _
    rw [hstep]

/-- LABEL: NEW (core arithmetic). -/
theorem op114_o4_prod_three (f : Nat → Nat) : ∀ r : Nat,
    op114_o4_prod (fun i => 3 * f i) r = 3^r * op114_o4_prod f r := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [op114_o4_prod_succ, op114_o4_prod_succ, ih, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_left_comm (op114_o4_prod f r) 3 (f r)]

/-- **THE DENSITY FORM.**  `N_r / 3^r = ∏_{i<r} (1 − g_i / (3 N_i))`: the density of the survivor classes is the
product of the per-row factors, each between `2/3` (every survivor class on the carry-zero sheet) and `1` (none).
LABEL: NEW (`op114_o4_product`, `op114_o4_prod_three`). -/
theorem op114_o4_density (s k : Nat) (hs : 1 ≤ s) (r : Nat) :
    3^r * op114_o4_prod (fun i => 3 * op114_n11_N s k i - op114_n11_g s k i) r =
      op114_o4_prod (fun i => 3 * op114_n11_N s k i) r * op114_n11_N s k r := by
  rw [← op114_o4_product s k hs r, op114_o4_prod_three]
  have hstep : 3^r * (op114_n11_N s k r * op114_o4_prod (op114_n11_N s k) r) =
      3^r * (op114_o4_prod (op114_n11_N s k) r * op114_n11_N s k r) := by
    rw [Nat.mul_comm (op114_n11_N s k r) (op114_o4_prod (op114_n11_N s k) r)]
  rw [hstep]
  exact (Nat.mul_assoc _ _ _).symm

/-- Each factor is at most a full row and at least two thirds of one: `2 N_i ≤ 3 N_i − g_i ≤ 3 N_i`.
LABEL: NEW (N11 `op114_n11_count_split`). -/
theorem op114_o4_factor_bounds (s k i : Nat) :
    2 * op114_n11_N s k i ≤ 3 * op114_n11_N s k i - op114_n11_g s k i ∧
      3 * op114_n11_N s k i - op114_n11_g s k i ≤ 3 * op114_n11_N s k i := by
  have h := op114_n11_count_split s k i
  omega

/-- Kernel-decided on chart `(1,1)`: `N_3 · N_0 N_1 N_2 = 18 · 21 = 378 = (3·1−0)(3·3−2)(3·7−3) = 3 · 7 · 18`.
LABEL: NEW (kernel-decided; exponents ≤ 234, the range of N11's decided rows). -/
theorem op114_o4_product_111_3 :
    op114_n11_N 1 1 3 * op114_o4_prod (op114_n11_N 1 1) 3 =
      op114_o4_prod (fun i => 3 * op114_n11_N 1 1 i - op114_n11_g 1 1 i) 3 := by
  decide

#print axioms op114_o4_recoord'
#print axioms op114_o4_recoord_eq_lift
#print axioms op114_o4_recoord_zero
#print axioms op114_o4_recoord_mod
#print axioms op114_o4_recoord_mod_self
#print axioms op114_o4_cells_below
#print axioms op114_o4_carry_shared
#print axioms op114_o4_digit_rotated
#print axioms op114_o4_bad_signed_row
#print axioms op114_o4_bad_at_cut_signed
#print axioms op114_o4_badPrefix_signed
#print axioms op114_o4_badPrefix_count_gate
#print axioms op114_o4_child_shift
#print axioms op114_o4_past_invariant
#print axioms op114_o4_energy_world
#print axioms op114_o4_state_energy
#print axioms op114_o4_future_shift
#print axioms op114_o4_recoord_add
#print axioms op114_o4_recoord_three
#print axioms op114_o4_return
#print axioms op114_o4_return_three
#print axioms op114_o4_row_iff
#print axioms op114_o4_exit_iff
#print axioms op114_o4_complete_bad_iff
#print axioms op114_o4_descent_recoord
#print axioms op114_o4_descent_world
#print axioms op114_o4_descent_worlds_share
#print axioms op114_o4_reduced
#print axioms op114_o4_reduced_chart
#print axioms op114_o4_prod_succ
#print axioms op114_o4_product
#print axioms op114_o4_prod_three
#print axioms op114_o4_density
#print axioms op114_o4_factor_bounds
/-- **THE COUNT ALONG ONE PATH IS NOT `2^q`.**  On chart `(1,1)` the class `1` is bad on rows `0..2`; its carry-zero
rows there are `1` and `2` (`q = 2`; row `0` is signed).  Of the nine re-coordinates `1 + t₁·3 + t₂·9` FIVE stay bad on
rows `0..2`, not `2² = 4`: with `t₁ = 1` the carry into row `2` becomes signed, where all three trits `t₂` are bad.
LABEL: NEW (kernel-decided; exponents ≤ 40). -/
theorem op114_o4_cone_not_product_111 :
    op114_n1_badB 1 1 1 3 = true ∧
      op114_n11_isNull (op114_n11_carry 1 1 1 0) = false ∧
      op114_n11_isNull (op114_n11_carry 1 1 1 1) = true ∧
      op114_n11_isNull (op114_n11_carry 1 1 1 2) = true ∧
      ((List.range 3).map (fun t₁ =>
        (List.range 3).countP (fun t₂ => op114_n1_badB 1 1 (1 + t₁ * 3 + t₂ * 9) 3))).sum = 5 := by
  decide

#print axioms op114_o4_product_111_3
#print axioms op114_o4_cone_not_product_111
