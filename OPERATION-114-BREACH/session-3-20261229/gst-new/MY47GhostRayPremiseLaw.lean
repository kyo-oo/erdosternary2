
-- Operation 114, seat MY47 (GST-only law builder): Boss's move 47 — THE GHOST-RAY ALL-DEPTH PREMISE.
-- Boss's words (HFTAIL_HANDOFF.md:22, "Mahler/Worldtrace combination"): "Use the audited MahlerSharp argument only if
-- physical Π/Navigation transport supplies its independent all-depth premise for the same core. Do not assume GhostRay,
-- RelativeLock, compression, climb, or a child exit."  And HH:35: "Old fixed-precision/legacy uniform interfaces do not
-- solve the all-depth same-core problem."  HH:39: "The moving lock ... requires same-core all-depth relative precision.
-- Replacing the scale by a deeper diagonal changes (K); native finite transport reaches only the automatic depth unless
-- its nonlinear correction is controlled."
-- Repository mathematics only: the repository declarations imported below (ErdosTernary2.lean, GSTGhostRayExclusion.lean,
-- GSTWorldtraceMahlerRelativePrecision.lean, GSTTowerFire.lean and the law files S6, PE, PG, MY7, MY11).  Every
-- ingredient is a Lean statement already in those files; no outside theorem is used (the repository's `MahlerSharp` is a
-- DEFINED proposition of the repository, consumed only as a named hypothesis; it is never assumed true here).
-- Labels in the header comments: RESTATEMENT (of which repository theorem) / NEW.  Tactics: core Lean 4 only.
-- No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import S6GhostRayLockLaw
import PEDivisionEWorldtraceLaw
import PGDivisionGNavigationLaw
import MY7PiTransformLaw
import MY11CardinalChainLaw

open GSTCanonicalSevenAxisBridge (digit3)
open GSTFourPowerDirectResidue (digit3_eq_of_mod_next)


/-! ## 0. Definitions: the core, the lock at a sheet, the all-depth premise -/

/-- The row lock of the core `u` at sheet `s`: the Worldtrace product `u * c s` (the core times the unit Navigation
constant `c s = gstNavigationConstant s 1`, the GhostRay head `(c 1 * u) % 9` sits in rows 0, 1) reads the digit one
at every row `2 .. s`.  The repository's forms: `GSTGhostRay.ghost_residue_shape` (GSTGhostRayExclusion.lean L83) forces
exactly these rows for a ghost ray, and `op114_pe_witness_precision` (PEDivisionEWorldtraceLaw.lean L227) reads them as
the precision of the Worldtrace witness. -/
def my47RowLock (u s : Nat) : Prop := ∀ j : Nat, 2 ≤ j → j ≤ s → digit3 (u * GSTTowerFire.c s) j = 1

/-- **THE ALL-DEPTH PREMISE FOR ONE CORE** (HH:22, HH:39 "same-core all-depth relative precision"): the repository's
moving-precision rational lock `RelativeLock u` (GSTWorldtraceMahlerRelativePrecision.lean L42) — for every target
precision `q` there is a depth `S` from which every sheet `s` of the SAME core `u` carries `3^(s+q)`.
A proposition, not an axiom. -/
def my47AllDepthPremise (u : Nat) : Prop := GSTWorldtraceMahler.RelativeLock u

/-- **THE SAME CORE OF AN EXPONENT**: the exponent `K` written as `3^σ * u` with the three-free core `u`, and the
premise for that one core at every depth.  (A single `u` for all sheets — the "same core" of HH:22.) -/
def my47PremiseOf (K : Nat) : Prop :=
  ∃ σ u : Nat, K = 3^σ * u ∧ ¬ 3 ∣ u ∧ my47AllDepthPremise u

/-! ## 1. Arithmetic of the rows (core `Nat` arithmetic on the repository's `digit3`; no ingredient theorem) -/

/-- The residue of `x` below row `s+1` splits into the residue below row `s` and row `s` times `3^s`. -/
-- LABEL: NEW (core arithmetic)
theorem my47_mod_succ (x s : Nat) : x % 3^(s+2) = x % 3^(s+1) + 3^(s+1) * digit3 x (s+1) := by
  have hpow : 3^(s+2) = 3^(s+1) * 3 := Nat.pow_succ 3 (s+1)
  have hdm : 3^(s+1) * (x / 3^(s+1)) + x % 3^(s+1) = x := Nat.div_add_mod x (3^(s+1))
  have hq : 3 * ((x / 3^(s+1)) / 3) + (x / 3^(s+1)) % 3 = x / 3^(s+1) := Nat.div_add_mod (x / 3^(s+1)) 3
  have hd : digit3 x (s+1) = x / 3^(s+1) % 3 := rfl
  have hlt : x % 3^(s+1) < 3^(s+1) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  have hdlt : x / 3^(s+1) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hsplit : 3^(s+1) * 3 * ((x / 3^(s+1)) / 3) + (3^(s+1) * (x / 3^(s+1) % 3) + x % 3^(s+1)) = x := by
    rw [Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add, hq, hdm]
  have hd2 : x / 3^(s+1) % 3 ≤ 2 := by omega
  have hPd : 3^(s+1) * (x / 3^(s+1) % 3) ≤ 3^(s+1) * 2 := Nat.mul_le_mul_left _ hd2
  have hmod := congrArg (fun v => v % 3^(s+2)) hsplit
  rw [← hpow, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
  rw [hd]
  omega

/-- A residue sitting in the middle third `[3^s, 2·3^s)` below `3^(s+1)` has row `s` equal to one. -/
-- LABEL: NEW (core arithmetic)
theorem my47_row_one_of_middle (R s : Nat) (hlo : 3^s ≤ R) (hhi : R < 2 * 3^s) : R / 3^s = 1 := by
  have hlt : R % 3^s < 3^s := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  have hdm : 3^s * (R / 3^s) + R % 3^s = R := Nat.div_add_mod R (3^s)
  have h1 : 0 < R / 3^s := by
    rcases Nat.eq_zero_or_pos (R / 3^s) with hz | h1
    · rw [hz, Nat.mul_zero, Nat.zero_add] at hdm
      omega
    · exact h1
  have h2 : R / 3^s < 2 := by
    have hlt2 : 3^s * (R / 3^s) < 3^s * 2 := by
      have : 3^s * (R / 3^s) ≤ R := by omega
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt2
  omega

/-- A residue below `3^(s+1)` whose row `s` is one lies in the middle third `[3^s, 2·3^s)`. -/
-- LABEL: NEW (core arithmetic)
theorem my47_middle_of_row_one (R s : Nat) (hR : R < 3^(s+1)) (hd : R / 3^s % 3 = 1) :
    3^s ≤ R ∧ R < 2 * 3^s := by
  have hpow : 3^(s+1) = 3^s * 3 := Nat.pow_succ 3 s
  have hlt : R % 3^s < 3^s := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  have hdm : 3^s * (R / 3^s) + R % 3^s = R := Nat.div_add_mod R (3^s)
  have hq : 3 * ((R / 3^s) / 3) + (R / 3^s) % 3 = R / 3^s := Nat.div_add_mod (R / 3^s) 3
  have hlt2 : R / 3^s < 3 := by
    have hlt3 : 3^s * (R / 3^s) < 3^s * 3 := by
      have : 3^s * (R / 3^s) ≤ R := by omega
      rw [hpow] at hR
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt3
  rw [hd] at hq
  have hz : (R / 3^s) / 3 = 0 := by omega
  rw [hz] at hq
  simp only [Nat.mul_zero, Nat.zero_add] at hq
  have hq1 : R / 3^s = 1 := by omega
  rw [hq1, Nat.mul_one] at hdm
  constructor <;> omega

/-- Two numbers with equal digits at rows `0 .. n` have equal residue below `3^(n+1)`. -/
-- LABEL: NEW (core arithmetic)
theorem my47_residue_eq_of_digits (x y : Nat) : ∀ n : Nat, (∀ j : Nat, j ≤ n → digit3 x j = digit3 y j) →
    x % 3^(n+1) = y % 3^(n+1) := by
  intro n
  induction n with
  | zero =>
      intro h
      have h0 := h 0 (by omega)
      unfold digit3 at h0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      rw [Nat.zero_add, Nat.pow_one]
      exact h0
  | succ n ih =>
      intro h
      have hn : x % 3^(n+1) = y % 3^(n+1) := ih (fun j hj => h j (by omega))
      have hx := my47_mod_succ x n
      have hy := my47_mod_succ y n
      rw [h (n+1) (by omega)] at hx
      rw [hx, hy, hn]

/-- The digit at row `j` depends only on the residue below `3^(j+1)` (the repository's `digit3_eq_of_mod_next`,
-- GSTFourPowerDirectResidue.lean L77, applied to a residue). -/
-- LABEL: NEW (core arithmetic)
theorem my47_digit_of_residue (x j : Nat) : digit3 (x % 3^(j+1)) j = digit3 x j :=
  digit3_eq_of_mod_next _ _ _ (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (Nat.le_refl _)))

/-! ## 2. The premise is the ghost ray: the row form -/

/-- The rows of a core's Worldtrace product do not depend on the sheet, up to the depth of the sheet:
for `s ≤ s'` and `j ≤ s`, row `j` of `u * c s'` is row `j` of `u * c s`. -/
-- LABEL: NEW (composition of GSTGhostRay.c_stable (L67) with digit3_eq_of_mod_next)
theorem my47_rows_stable (s s' u : Nat) (h : s ≤ s') (j : Nat) (hj : j ≤ s) :
    digit3 (u * GSTTowerFire.c s') j = digit3 (u * GSTTowerFire.c s) j := by
  have hcs : GSTTowerFire.c s' % 3^(s+1) = GSTTowerFire.c s % 3^(s+1) := GSTGhostRay.c_stable s s' h
  have hmod : (u * GSTTowerFire.c s') % 3^(s+1) = (u * GSTTowerFire.c s) % 3^(s+1) := by
    rw [Nat.mul_mod u (GSTTowerFire.c s') (3^(s+1)), Nat.mul_mod u (GSTTowerFire.c s) (3^(s+1)), hcs]
  have hmod' : (u * GSTTowerFire.c s') % 3^(j+1) = (u * GSTTowerFire.c s) % 3^(j+1) := by
    rw [← Nat.mod_mod_of_dvd (u * GSTTowerFire.c s') (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)),
      ← Nat.mod_mod_of_dvd (u * GSTTowerFire.c s) (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)), hmod]
  exact digit3_eq_of_mod_next _ _ _ hmod'

/-- **A GHOST RAY IS THE ROW LOCK AT EVERY SHEET.**  `GhostRay u` iff the core's Worldtrace product reads one at
rows `2 .. s` for every sheet `s ≥ 2`. -/
-- LABEL: RESTATEMENT of GSTGhostRay.ghost_residue_shape (L83), read row by row on the sheet (converse direction NEW)
theorem my47_ghost_iff_rows (u : Nat) :
    GSTGhostRay.GhostRay u ↔ ∀ s : Nat, 2 ≤ s → my47RowLock u s := by
  constructor
  · intro hg s hs j hj2 hjs
    have hk : 3 ≤ j + 1 := by omega
    obtain ⟨hlo, hhi⟩ := hg (j+1) hk
    have hcs : GSTTowerFire.c s % 3^(j+1) = GSTTowerFire.c j % 3^(j+1) := GSTGhostRay.c_stable j s (by omega)
    have hmod : (GSTTowerFire.c s * u) % 3^(j+1) = (GSTTowerFire.c j * u) % 3^(j+1) := by
      rw [Nat.mul_mod (GSTTowerFire.c s) u (3^(j+1)), Nat.mul_mod (GSTTowerFire.c j) u (3^(j+1)), hcs]
    have hR := my47_row_one_of_middle ((GSTTowerFire.c j * u) % 3^(j+1)) j hlo hhi
    have hd : digit3 ((GSTTowerFire.c j * u) % 3^(j+1)) j = 1 := by
      unfold digit3
      omega
    have h1 : digit3 (u * GSTTowerFire.c s) j = digit3 (GSTTowerFire.c s * u) j := by
      rw [Nat.mul_comm u (GSTTowerFire.c s)]
    rw [h1, ← my47_digit_of_residue, hmod]
    exact hd
  · intro h k hk
    have hs : 2 ≤ k - 1 := by omega
    have hk1 : (k-1) + 1 = k := by omega
    have hd : digit3 ((GSTTowerFire.c (k-1) * u) % 3^k) (k-1) = 1 := by
      have h1 := my47_digit_of_residue (GSTTowerFire.c (k-1) * u) (k-1)
      rw [hk1] at h1
      rw [h1, Nat.mul_comm (GSTTowerFire.c (k-1)) u]
      exact h (k-1) hs (k-1) (by omega) (by omega)
    unfold digit3 at hd
    have hlt : (GSTTowerFire.c (k-1) * u) % 3^k < 3^k := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
    have hlt' : (GSTTowerFire.c (k-1) * u) % 3^k < 3^((k-1)+1) := by rw [hk1]; exact hlt
    exact my47_middle_of_row_one _ _ hlt' hd

/-- Divisibility of integers is transitive (core Lean has only the natural form `Nat.dvd_trans`). -/
-- LABEL: NEW (core arithmetic)
theorem my47_dvd_trans (a b c : ℤ) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 * k2, by rw [hk2, hk1]; ac_rfl⟩

/-- Powers of three divide each other over the integers (the integer form of `Nat.pow_dvd_pow`). -/
-- LABEL: NEW (core arithmetic)
theorem my47_int_pow_dvd (k n : Nat) (h : k ≤ n) : (3:ℤ)^k ∣ (3:ℤ)^n := by
  have hn : ((3^n : Nat) : ℤ) = (3:ℤ)^n := (Int.natCast_pow 3 n).symm
  have hk : ((3^k : Nat) : ℤ) = (3:ℤ)^k := (Int.natCast_pow 3 k).symm
  rw [← hn, ← hk]
  exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 3 h)

/-! ## 3. The premise in three exact forms: rows, relative precision, quadratic depth -/

/-- **THE ROW LOCK IS A PRECISION OF THE WITNESS.**  At sheet `s ≥ 2` the Worldtrace witness of the core `u` carries
`3^(s+3+(s-1)) = 3^(2s+2)` exactly when rows `2 .. s` of `u * c s` read one. -/
-- LABEL: RESTATEMENT of op114_pe_witness_precision (PEDivisionEWorldtraceLaw.lean L227) at depth `n = s - 1`
theorem my47_rowlock_iff_precision (u s : Nat) (hs : 2 ≤ s) :
    ((3:ℤ)^(s+3+(s-1)) ∣ GSTWorldtraceMahler.worldtraceWitness u s) ↔ my47RowLock u s := by
  rw [my47RowLock]
  constructor
  · intro h j hj2 hjs
    have hpe := (op114_pe_witness_precision u s (s-1) (by omega)).mp h
    have hi : j - 2 < s - 1 := by omega
    have hj : j - 2 + 2 = j := by omega
    have hd := hpe (j-2) hi
    rw [hj] at hd
    exact hd
  · intro h
    refine (op114_pe_witness_precision u s (s-1) (by omega)).mpr ?_
    intro i hi
    have hj : i + 2 ≤ s := by omega
    exact h (i+2) (by omega) hj

/-- **THE ALL-DEPTH PREMISE IS THE ROW LOCK AT EVERY SHEET.**  `RelativeLock u` holds iff the core's Worldtrace
product reads one at rows `2 .. s` for every sheet `s ≥ 2`. -/
-- LABEL: NEW (GSTWorldtraceMahler.RelativeLock (L42) read through op114_pe_witness_precision (PE L227) and my47_rows_stable)
theorem my47_premise_iff_rows (u : Nat) :
    my47AllDepthPremise u ↔ ∀ s : Nat, 2 ≤ s → my47RowLock u s := by
  constructor
  · intro h s hs
    obtain ⟨S, hS⟩ := h (s + 2)
    have hle : s ≤ max S s := Nat.le_max_right S s
    have hs' : 2 ≤ max S s := by omega
    have hd : (3:ℤ)^(max S s + (s+2)) ∣ GSTWorldtraceMahler.worldtraceWitness u (max S s) :=
      hS (max S s) (Nat.le_max_left S s)
    have he : max S s + 3 + (s - 1) = max S s + (s + 2) := by omega
    rw [← he] at hd
    have hpe := (op114_pe_witness_precision u (max S s) (s-1) (by omega)).mp hd
    intro j hj2 hjs
    have hi : j - 2 < s - 1 := by omega
    have hj : j - 2 + 2 = j := by omega
    have hd := hpe (j-2) hi
    rw [hj] at hd
    rw [← my47_rows_stable s (max S s) u hle j hjs]
    exact hd
  · intro h q
    refine ⟨max 2 (q - 2), ?_⟩
    intro s' hs'
    rcases Nat.lt_or_ge q 4 with hq | hq
    · have hle : s' + q ≤ s' + 3 := by omega
      exact my47_dvd_trans _ _ _ (my47_int_pow_dvd _ _ hle) (op114_pe_witness_automatic u s' (by omega))
    · have hq3 : 3 ≤ q := by omega
      have he : s' + 3 + (q - 3) = s' + q := by omega
      rw [← he]
      refine (op114_pe_witness_precision u s' (q - 3) (by omega)).mpr ?_
      intro i hi
      have hj : i + 2 ≤ s' := by omega
      exact h s' (by omega) (i+2) (by omega) hj

/-- **THE PREMISE IS THE QUADRATIC DEPTH.**  `RelativeLock u` holds iff every sheet `s ≥ 2` carries the ghost
precision `3^(2s+2)` — the divisibility the repository's ghost ray produces (`ghost_witness`). -/
-- LABEL: NEW (the repository's GSTWorldtraceMahler.ghost_implies_relative_lock (L98) is the forward direction; the converse is new)
theorem my47_premise_iff_quadratic (u : Nat) :
    my47AllDepthPremise u ↔ ∀ s : Nat, 2 ≤ s → (3:ℤ)^(2*s+2) ∣ GSTWorldtraceMahler.worldtraceWitness u s := by
  constructor
  · intro h s hs
    have hrows := (my47_premise_iff_rows u).mp h s hs
    have he : s + 3 + (s - 1) = 2 * s + 2 := by omega
    rw [← he]
    exact (my47_rowlock_iff_precision u s hs).mpr hrows
  · intro h q
    refine ⟨max 2 (q - 2), ?_⟩
    intro s' hs'
    have hle : s' + q ≤ 2 * s' + 2 := by omega
    exact my47_dvd_trans _ _ _ (my47_int_pow_dvd _ _ hle) (h s' (by omega))

/-- **THE STATUS OF THE PREMISE.**  The all-depth premise for a core IS its ghost ray: `RelativeLock u ↔ GhostRay u`.
The repository proves `GhostRay u → RelativeLock u` (ghost_implies_relative_lock); the converse follows from the
row form: a relative lock at every precision reads the rows `2 .. s` of the same core at a deeper sheet, and the
rows of a core do not depend on the sheet (coefficient stabilization). -/
-- LABEL: NEW (the converse of GSTWorldtraceMahler.ghost_implies_relative_lock (L98))
theorem my47_premise_iff_ghost (u : Nat) : my47AllDepthPremise u ↔ GSTGhostRay.GhostRay u :=
  (my47_premise_iff_rows u).trans (my47_ghost_iff_rows u).symm

/-- The quadratic-depth form of the ghost ray. -/
-- LABEL: NEW (composition of my47_premise_iff_ghost and my47_premise_iff_quadratic)
theorem my47_ghost_iff_quadratic (u : Nat) :
    GSTGhostRay.GhostRay u ↔ ∀ s : Nat, 2 ≤ s → (3:ℤ)^(2*s+2) ∣ GSTWorldtraceMahler.worldtraceWitness u s :=
  (my47_premise_iff_ghost u).symm.trans (my47_premise_iff_quadratic u)

/-! ## 4. The status of the premise for the canonical cores: the repository's named open statements -/

/-- The three-free decomposition of an exponent is unique. -/
-- LABEL: NEW (core arithmetic)
theorem my47_core_unique_aux (σ σ' u u' : Nat) (hle : σ ≤ σ') (h : 3^σ * u = 3^σ' * u') (hu : ¬ 3 ∣ u) :
    σ = σ' ∧ u = u' := by
  have hp : 3^σ' = 3^σ * 3^(σ' - σ) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hp] at h
  have hmul : 3^σ * u = 3^σ * (3^(σ' - σ) * u') := by rw [← Nat.mul_assoc]; exact h
  have heq : u = 3^(σ' - σ) * u' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) hmul
  rcases Nat.eq_zero_or_pos (σ' - σ) with h0 | hpos
  · have hz : σ' - σ = 0 := h0
    rw [hz, Nat.pow_zero, Nat.one_mul] at heq
    exact ⟨by omega, heq⟩
  · exfalso
    apply hu
    obtain ⟨t, ht⟩ : ∃ t : Nat, σ' - σ = t + 1 := ⟨σ' - σ - 1, by omega⟩
    rw [ht, Nat.pow_succ] at heq
    exact ⟨3^t * u', by rw [heq]; ac_rfl⟩

/-- The three-free decomposition of an exponent is unique (both cores three-free). -/
-- LABEL: NEW (core arithmetic)
theorem my47_core_unique (σ σ' u u' : Nat) (h : 3^σ * u = 3^σ' * u') (hu : ¬ 3 ∣ u) (hu' : ¬ 3 ∣ u') :
    σ = σ' ∧ u = u' := by
  rcases Nat.le_total σ σ' with hle | hle
  · exact my47_core_unique_aux σ σ' u u' hle h hu
  · obtain ⟨h1, h2⟩ := my47_core_unique_aux σ' σ u' u hle h.symm hu'
    exact ⟨h1.symm, h2.symm⟩

/-- **THE PREMISE OF AN EXPONENT IS ITS CORE'S GHOST RAY** (independent of the decomposition). -/
-- LABEL: NEW (definition x my47_premise_iff_ghost x my47_core_unique)
theorem my47_premiseOf_iff (K : Nat) :
    my47PremiseOf K ↔ ∃ σ u : Nat, K = 3^σ * u ∧ ¬ 3 ∣ u ∧ GSTGhostRay.GhostRay u := by
  constructor
  · intro h
    obtain ⟨σ, u, hK, hu, hp⟩ := h
    exact ⟨σ, u, hK, hu, (my47_premise_iff_ghost u).mp hp⟩
  · intro h
    obtain ⟨σ, u, hK, hu, hg⟩ := h
    exact ⟨σ, u, hK, hu, (my47_premise_iff_ghost u).mpr hg⟩

/-- **THE ALL-DEPTH PREMISE FOR THE CANONICAL CORES OF ALL CANTORIAN EXPONENTS ABOVE 500 IS EXACTLY THE REPOSITORY'S
`ResidualGhostCompression`** — the named open statement (GSTWorldtraceMahlerRelativePrecision.lean L57). -/
-- LABEL: NEW (the definition of GSTWorldtraceMahler.ResidualGhostCompression (L57) rewritten with the premise)
theorem my47_residual_iff_premise :
    GSTWorldtraceMahler.ResidualGhostCompression ↔
      ∀ K : Nat, 500 < K → GSTClimbInfiniteFamily.CantorianPower K → my47PremiseOf K := by
  constructor
  · intro H K hK hC
    obtain ⟨σ, u, hKu, hu⟩ := GSTGhostRay.exists_three_free_decomp K K (by omega) (Nat.le_refl K)
    exact ⟨σ, u, hKu, hu, (my47_premise_iff_ghost u).mpr (H K σ u hK hKu hu hC)⟩
  · intro H K σ u hK hKu hu hC
    obtain ⟨σ', u', hK', hu', hp⟩ := H K hK hC
    have hEq : 3^σ' * u' = 3^σ * u := by rw [← hK', ← hKu]
    obtain ⟨h1, h2⟩ := my47_core_unique σ' σ u' u hEq hu' hu
    rw [← h2]
    exact (my47_premise_iff_ghost u').mp hp

/-- **Scaled compression and residual ghost compression are the same open statement.**  The repository proves
`ResidualGhostCompression → WorldtraceScaledCompression`; the converse is the premise-is-the-ghost-ray theorem. -/
-- LABEL: NEW (the converse of GSTWorldtraceMahler.scaled_compression_of_residual_ghost (L110), through the premise)
theorem my47_scaled_iff_residual :
    GSTWorldtraceMahler.WorldtraceScaledCompression ↔ GSTWorldtraceMahler.ResidualGhostCompression := by
  constructor
  · intro H K σ u hK hKu hu hC
    exact (my47_premise_iff_ghost u).mp (H K σ u hK hKu hu hC)
  · exact GSTWorldtraceMahler.scaled_compression_of_residual_ghost

/-- The premise for all canonical Cantorian cores gives scaled compression. -/
-- LABEL: NEW (definition x my47_core_unique x my47_premise_iff_ghost)
theorem my47_scaled_of_premise
    (H : ∀ K : Nat, 500 < K → GSTClimbInfiniteFamily.CantorianPower K → my47PremiseOf K) :
    GSTWorldtraceMahler.WorldtraceScaledCompression := by
  intro K σ u hK hKu hu hC
  obtain ⟨σ', u', hK', hu', hp⟩ := H K hK hC
  have hEq : 3^σ' * u' = 3^σ * u := by rw [← hK', ← hKu]
  obtain ⟨h1, h2⟩ := my47_core_unique σ' σ u' u hEq hu' hu
  rw [← h2]
  exact hp

/-- **CONDITIONAL (MahlerSharp).**  The repository's Mahler input denies the premise of every three-free core. -/
-- LABEL: RESTATEMENT of GSTWorldtraceMahler.mahler_excludes_relative_lock (L124)
theorem my47_mahler_denies_premise (H : GSTWorldtraceMahler.MahlerSharp) (u : Nat) (hu : ¬ 3 ∣ u) :
    ¬ my47AllDepthPremise u :=
  GSTWorldtraceMahler.mahler_excludes_relative_lock H u hu

/-- **CONDITIONAL (MahlerSharp).**  MahlerSharp plus the all-depth premise for every Cantorian exponent above 500
extinguishes every Cantorian exponent above 500. -/
-- LABEL: RESTATEMENT of GSTWorldtraceMahler.worldtrace_mahler_extinction (L162), through the premise
theorem my47_conditional_extinction (H : GSTWorldtraceMahler.MahlerSharp)
    (HP : ∀ K : Nat, 500 < K → GSTClimbInfiniteFamily.CantorianPower K → my47PremiseOf K) :
    ∀ K : Nat, 500 < K → ¬ GSTClimbInfiniteFamily.CantorianPower K := by
  intro K hK hC
  obtain ⟨σ, u, hKu, hu, hp⟩ := HP K hK hC
  exact my47_mahler_denies_premise H u hu hp

/-- **CONDITIONAL (MahlerSharp).**  MahlerSharp plus the all-depth premise for the canonical cores gives the
repository's digit-two readout for every exponent from eight on (the repository's crown route, not a new proof). -/
-- LABEL: RESTATEMENT of GSTWorldtraceMahler.worldtrace_mahler_kill_all (L190), through the premise
theorem my47_conditional_target (H : GSTWorldtraceMahler.MahlerSharp)
    (HP : ∀ K : Nat, 500 < K → GSTClimbInfiniteFamily.CantorianPower K → my47PremiseOf K) :
    ∀ K : Nat, 8 ≤ K → ∃ p : Nat, digit3 (4^K) p = 2 :=
  GSTWorldtraceMahler.worldtrace_mahler_kill_all H (my47_scaled_of_premise HP)

/-! ## 5. The two known quiet powers: their cores are NOT on a ghost ray (decidable) -/

/-- **The unit core fails the premise at depth four.**  `(c 3) % 81 = 16 < 27`: row 3 of the tower coefficient reads 0. -/
-- LABEL: NEW (kernel `decide` on `GSTTowerFire.c 3 = (4^27 - 1)/81`; the fact is quoted in SEAT-COMMON §2)
theorem my47_unit_core_not_ghost : ¬ GSTGhostRay.GhostRay 1 := by
  intro h
  exact absurd (h 4 (by decide)) (by decide)

/-- **The core of the quiet power `4^4` fails the premise at depth four.**  `4 * (c 3) % 81 = 64 ≥ 54`. -/
-- LABEL: NEW (kernel `decide` on `GSTTowerFire.c 3`)
theorem my47_four_core_not_ghost : ¬ GSTGhostRay.GhostRay 4 := by
  intro h
  exact absurd (h 4 (by decide)) (by decide)

/-- The two known quiet powers `4^1`, `4^4` have cores off the ghost ray, so the all-depth premise fails for their
exponents — the premise is NOT a consequence of quietness (the repository's `ResidualGhostCompression` therefore
starts above 500). -/
-- LABEL: NEW (my47_premise_iff_ghost)
theorem my47_quiet_powers_fail_premise :
    ¬ my47AllDepthPremise 1 ∧ ¬ my47AllDepthPremise 4 ∧ ¬ my47PremiseOf 1 ∧ ¬ my47PremiseOf 4 := by
  refine ⟨fun hp => my47_unit_core_not_ghost ((my47_premise_iff_ghost 1).mp hp),
    fun hp => my47_four_core_not_ghost ((my47_premise_iff_ghost 4).mp hp), ?_, ?_⟩
  · intro h
    obtain ⟨σ, u, hK, hu, hp⟩ := h
    have hEq : 3^σ * u = 3^0 * 1 := by
      rw [Nat.pow_zero, Nat.one_mul]
      exact hK.symm
    obtain ⟨h1, h2⟩ := my47_core_unique σ 0 u 1 hEq hu (by decide)
    rw [h2] at hp
    exact my47_unit_core_not_ghost ((my47_premise_iff_ghost 1).mp hp)
  · intro h
    obtain ⟨σ, u, hK, hu, hp⟩ := h
    have hEq : 3^σ * u = 3^0 * 4 := by
      rw [Nat.pow_zero, Nat.one_mul]
      exact hK.symm
    obtain ⟨h1, h2⟩ := my47_core_unique σ 0 u 4 hEq hu (by decide)
    rw [h2] at hp
    exact my47_four_core_not_ghost ((my47_premise_iff_ghost 4).mp hp)

/-! ## 6. What the physical Navigation transport supplies (i): the core is the Navigation state at the cut -/

/-- The unit Navigation constant at cut `s` is the tower coefficient `c s` at every cut (no hypothesis). -/
-- LABEL: NEW (core arithmetic on gstNavigationConstant L5102 and GSTTowerFire.four_pow_three_pow_eq L55)
theorem my47_nav_one (s : Nat) : gstNavigationConstant s 1 = GSTTowerFire.c s := by
  unfold gstNavigationConstant
  have h := GSTTowerFire.four_pow_three_pow_eq s
  have hstep : (4^(3^s * 1)) / 3^(s+1) = (1 + 3^(s+1) * GSTTowerFire.c s) / 3^(s+1) := by rw [Nat.mul_one, h]
  have hM : 1 < 3^(s+1) := Nat.one_lt_pow (by omega : s + 1 ≠ 0) (by decide : 1 < 3)
  rw [hstep, Nat.add_mul_div_left 1 (GSTTowerFire.c s) (Nat.pow_pos (by decide : 0 < 3)), Nat.div_eq_of_lt hM,
    Nat.zero_add]

/-- The block `4^(3^s)` is a unit congruent to one below `3^(s+1)`: the lift multiplier of the Navigation recurrence. -/
-- LABEL: NEW (core arithmetic on GSTTowerFire.four_pow_three_pow_eq L55)
theorem my47_block_unit (s : Nat) : 4^(3^s) % 3^(s+1) = 1 := by
  have h := GSTTowerFire.four_pow_three_pow_eq s
  have hM : 1 < 3^(s+1) := Nat.one_lt_pow (by omega : s + 1 ≠ 0) (by decide : 1 < 3)
  rw [h, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hM

/-- Every power of the block is congruent to one below `3^(s+1)`. -/
-- LABEL: NEW (my47_block_unit, induction)
theorem my47_four_pow_unit_mod (s u : Nat) : 4^(3^s * u) % 3^(s+1) = 1 := by
  have hM : 1 < 3^(s+1) := Nat.one_lt_pow (by omega : s + 1 ≠ 0) (by decide : 1 < 3)
  rw [Nat.pow_mul 4 (3^s) u]
  induction u with
  | zero =>
      rw [Nat.pow_zero]
      exact Nat.mod_eq_of_lt hM
  | succ u ih =>
      rw [Nat.pow_succ, Nat.mul_mod, my47_block_unit s, ih, Nat.one_mul]
      exact Nat.mod_eq_of_lt hM

/-- **THE CORE IS THE NAVIGATION STATE AT THE CUT.**  Below `3^(s+1)` the Navigation constant of the exponent `u`
at cut `s` IS the Worldtrace product `u * c s` of the core `u`. -/
-- LABEL: NEW (op114_my11_add (MY11 L60) x my47_nav_one x my47_four_pow_unit_mod)
theorem my47_nav_mod (s u : Nat) : gstNavigationConstant s u % 3^(s+1) = (u * GSTTowerFire.c s) % 3^(s+1) := by
  induction u with
  | zero =>
      have h0 : gstNavigationConstant s 0 = 0 := by
        unfold gstNavigationConstant
        rw [Nat.mul_zero, Nat.pow_zero]
        exact Nat.div_eq_of_lt (Nat.one_lt_pow (by omega : s + 1 ≠ 0) (by decide : 1 < 3))
      rw [h0, Nat.zero_mul]
  | succ u ih =>
      have hadd := op114_my11_add s u 1
      rw [hadd, my47_nav_one, Nat.add_mod (gstNavigationConstant s u) _ (3^(s+1)),
        Nat.mul_mod (4^(3^s * u)) (GSTTowerFire.c s) (3^(s+1)), my47_four_pow_unit_mod s u, Nat.one_mul,
        Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), Nat.succ_mul,
        Nat.add_mod (u * GSTTowerFire.c s) (GSTTowerFire.c s) (3^(s+1)), ih]

/-- The row lock of a core is a statement about the Navigation state of the core at the cut. -/
-- LABEL: NEW (definition x my47_nav_mod x digit3_eq_of_mod_next)
theorem my47_rowlock_iff_nav (u s : Nat) :
    my47RowLock u s ↔ ∀ j : Nat, 2 ≤ j → j ≤ s → digit3 (gstNavigationConstant s u) j = 1 := by
  have hmod (j : Nat) (hjs : j ≤ s) : gstNavigationConstant s u % 3^(j+1) = (u * GSTTowerFire.c s) % 3^(j+1) := by
    rw [← Nat.mod_mod_of_dvd (gstNavigationConstant s u) (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)),
      ← Nat.mod_mod_of_dvd (u * GSTTowerFire.c s) (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)),
      my47_nav_mod s u]
  constructor
  · intro h j hj2 hjs
    exact (digit3_eq_of_mod_next _ _ _ (hmod j hjs)).trans (h j hj2 hjs)
  · intro h j hj2 hjs
    exact (digit3_eq_of_mod_next _ _ _ (hmod j hjs)).symm.trans (h j hj2 hjs)

/-- The monolith's `c s` and the tower coefficient agree at every cut `s ≥ 1`. -/
-- LABEL: NEW (gstNavigationConstant_one (ErdosTernary2.lean L5845) x my47_nav_one)
theorem my47_c_eq_tower (s : Nat) (hs : 1 ≤ s) : c s = GSTTowerFire.c s :=
  (gstNavigationConstant_one s hs).symm.trans (my47_nav_one s)

/-- A multiple of `3^k` sees the residue of its cofactor below `3^(L-k)` only (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem my47_mul_mod_shift (k L Y : Nat) (h : k ≤ L) : 3^k * (Y % 3^(L-k)) % 3^L = (3^k * Y) % 3^L := by
  have hdm : 3^(L-k) * (Y / 3^(L-k)) + Y % 3^(L-k) = Y := Nat.div_add_mod Y (3^(L-k))
  have hpow : 3^k * 3^(L-k) = 3^L := by rw [← Nat.pow_add]; congr 1; omega
  have hmul : 3^k * Y = 3^L * (Y / 3^(L-k)) + 3^k * (Y % 3^(L-k)) := by
    have hmul0 := congrArg (fun v => 3^k * v) hdm
    rw [Nat.mul_add, ← Nat.mul_assoc, hpow] at hmul0
    exact hmul0.symm
  rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_left]

/-- **THE NAVIGATION TRANSPORT ALONG A CUT, READ AT THE DEPTH OF THE CUT.**  PG's past transport
(`op114_my11_transport_residue`, the residue form of `pg_past_transport_two_cuts`) gives, below `3^(s+1)`:
the lifted state `Nav(s, 1 + 3^k m)` is the unit constant plus `3^k` times the next-level state `Nav(s+k, m)`.
The physical transport moves the exponent `1 + 3^k m ↦ m` and multiplies the Past by the block `4^(3^s)`;
at the depth of the cut the block is a unit congruent to one and the Past below the cut is the unit Past. -/
-- LABEL: NEW (op114_my11_transport_residue (MY11 L416, PG's past transport) x my47_four_pow_unit_mod x my47_mul_mod_shift)
theorem my47_lift_residue (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hks : k ≤ s + 1) :
    gstNavigationConstant s (1 + 3^k * m) % 3^(s+1)
      = (GSTTowerFire.c s + 3^k * gstNavigationConstant (s+k) m) % 3^(s+1) := by
  have h := op114_my11_transport_residue s k m (s+1) hs hk hks
  rw [my47_c_eq_tower s hs] at h
  have hu : 4^(3^s) * (3^k * (gstNavigationConstant (s+k) m % 3^(s+1-k))) % 3^(s+1)
      = 3^k * gstNavigationConstant (s+k) m % 3^(s+1) := by
    rw [Nat.mul_mod (4^(3^s)) _ (3^(s+1)), my47_block_unit s, Nat.one_mul,
      Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), my47_mul_mod_shift k (s+1) (gstNavigationConstant (s+k) m) hks]
  rw [h, Nat.add_mod (GSTTowerFire.c s % 3^(s+1)) _ (3^(s+1)), hu,
    Nat.add_mod (GSTTowerFire.c s) _ (3^(s+1)), Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]

/-- **BELOW THE LIFT, THE LIFTED STATE IS THE UNIT STATE.**  Rows `< k` of the lifted exponent's Navigation state are
rows of the unit constant `c s` — independent of `m`.  The lock data of the next-level core `m` is invisible below the cut. -/
-- LABEL: NEW (my47_lift_residue x digit3_eq_of_mod_next)
theorem my47_lift_head (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hks : k ≤ s + 1) (j : Nat) (hj : j < k) :
    digit3 (gstNavigationConstant s (1 + 3^k * m)) j = digit3 (GSTTowerFire.c s) j := by
  have hmod : gstNavigationConstant s (1 + 3^k * m) % 3^(j+1) = GSTTowerFire.c s % 3^(j+1) := by
    rw [← Nat.mod_mod_of_dvd (gstNavigationConstant s (1 + 3^k * m)) (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)),
      my47_lift_residue s k m hs hk hks,
      Nat.mod_mod_of_dvd (GSTTowerFire.c s + 3^k * gstNavigationConstant (s+k) m)
        (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)),
      Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ k)),
      Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
  exact digit3_eq_of_mod_next _ _ _ hmod

/-- **THE NAVIGATION LIFT CANNOT PRODUCE THE LOCK.**  At a cut `k ≥ 4` the lifted exponent `1 + 3^k m` carries the unit
core's row 3, which reads `0` (decided on `c 3 = (4^27 - 1)/81`, transported to every sheet by stabilization); so no
lifted exponent locks at sheet `s ≥ 4`.  The transport of the Past along the cut is not a transport of the lock. -/
-- LABEL: NEW (my47_lift_head x my47_rowlock_iff_nav x my47_rows_stable; kernel `decide` on GSTTowerFire.c 3)
theorem my47_lift_never_locks (s k m : Nat) (hs : 4 ≤ s) (hk : 4 ≤ k) (hks : k ≤ s + 1) :
    ¬ my47RowLock (1 + 3^k * m) s := by
  intro h
  have hd : digit3 (gstNavigationConstant s (1 + 3^k * m)) 3 = 1 :=
    (my47_rowlock_iff_nav _ s).mp h 3 (by omega) (by omega)
  rw [my47_lift_head s k m (by omega) (by omega) hks 3 (by omega)] at hd
  have hz : digit3 (GSTTowerFire.c s) 3 = 0 := by
    rw [← Nat.one_mul (GSTTowerFire.c s), my47_rows_stable 3 s 1 (by omega) 3 (by omega), Nat.one_mul]
    decide
  rw [hz] at hd
  exact absurd hd (by decide)

/-- **THE LOCK TRANSPORTS BETWEEN SHEETS FOR THE SAME CORE — DOWNWARD.**  The lock of the core at the deeper sheet `s'`
implies the lock at every shallower sheet `s ≤ s'`: the rows `2 .. s` of a core's product are the same at every sheet
at or beyond `s` (coefficient stabilization).  Nothing more: the shallow lock has no rows above `s` to transport up. -/
-- LABEL: NEW (my47_rows_stable, i.e. GSTGhostRay.c_stable (L67))
theorem my47_lock_transport_down (u s s' : Nat) (h : s ≤ s') (hl : my47RowLock u s') : my47RowLock u s :=
  fun j hj2 hjs => (my47_rows_stable s s' u h j hjs).symm.trans (hl j hj2 (by omega))

/-- Precision form: `n` rows of witness precision at the deeper sheet are `n` rows of precision at the shallower sheet. -/
-- LABEL: NEW (op114_pe_witness_precision (PE L227) x my47_rows_stable)
theorem my47_precision_transport_down (u s s' n : Nat) (h : s ≤ s') (hs : 2 ≤ s) (hn : n + 1 ≤ s)
    (hd : (3:ℤ)^(s'+3+n) ∣ GSTWorldtraceMahler.worldtraceWitness u s') :
    (3:ℤ)^(s+3+n) ∣ GSTWorldtraceMahler.worldtraceWitness u s := by
  refine (op114_pe_witness_precision u s n (by omega)).mpr ?_
  intro i hi
  have hpe := (op114_pe_witness_precision u s' n (by omega)).mp hd i hi
  rw [← my47_rows_stable s s' u h (i+2) (by omega)]
  exact hpe

/-! ## 7. The isometry form (ii): the lock is a class condition on the core -/

/-- **THE WORLDTRACE PRODUCT IS A 3-ADIC ISOMETRY ON CLASSES.**  Through the bridge `Nav(s,u) ≡ u * c s`, MY11's
Q-isometry says: two cores have the same depth-`L` data in the Worldtrace product iff they have the same depth-`L`
data as cores (`L ≤ s+1`). -/
-- LABEL: RESTATEMENT of op114_my11_Q_isometry (MY11 L575) through my47_nav_mod
theorem my47_product_isometry (s L u u' : Nat) (hL : L ≤ s + 1) :
    (u * GSTTowerFire.c s) % 3^L = (u' * GSTTowerFire.c s) % 3^L ↔ u % 3^L = u' % 3^L := by
  have hmod (v : Nat) : (v * GSTTowerFire.c s) % 3^L = gstNavigationConstant s v % 3^L := by
    rw [← Nat.mod_mod_of_dvd (v * GSTTowerFire.c s) (Nat.pow_dvd_pow 3 hL),
      ← Nat.mod_mod_of_dvd (gstNavigationConstant s v) (Nat.pow_dvd_pow 3 hL), my47_nav_mod s v]
  rw [hmod u, hmod u']
  exact op114_my11_Q_isometry s L u u'

/-- **THE LOCK AT A SHEET IS A CLASS CONDITION.**  Rows `2 .. s` of the product depend only on the core's class
mod `3^(s+1)`: depth-`L` data of the core decides the lock at the sheet of that depth. -/
-- LABEL: NEW (digit3_eq_of_mod_next)
theorem my47_rowlock_is_class (s u u' : Nat) (h : u % 3^(s+1) = u' % 3^(s+1)) :
    my47RowLock u s ↔ my47RowLock u' s := by
  have hmod : (u * GSTTowerFire.c s) % 3^(s+1) = (u' * GSTTowerFire.c s) % 3^(s+1) := by
    rw [Nat.mul_mod u (GSTTowerFire.c s) (3^(s+1)), Nat.mul_mod u' (GSTTowerFire.c s) (3^(s+1)), h]
  have hmodj (j : Nat) (hjs : j ≤ s) : (u * GSTTowerFire.c s) % 3^(j+1) = (u' * GSTTowerFire.c s) % 3^(j+1) := by
    rw [← Nat.mod_mod_of_dvd (u * GSTTowerFire.c s) (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)),
      ← Nat.mod_mod_of_dvd (u' * GSTTowerFire.c s) (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)), hmod]
  constructor
  · intro hl j hj2 hjs
    exact (digit3_eq_of_mod_next _ _ _ (hmodj j hjs)).symm.trans (hl j hj2 hjs)
  · intro hl j hj2 hjs
    exact (digit3_eq_of_mod_next _ _ _ (hmodj j hjs)).trans (hl j hj2 hjs)

/-- The all-ones tail `9 + 27 + ... + 3^s` from row two (rows `0, 1` carry the head). -/
def my47Ones : Nat → Nat
  | 0 => 0
  | 1 => 0
  | s + 2 => my47Ones (s + 1) + 3^(s + 2)

/-- A product whose rows `2 .. s+1` read one has the fixed residue `head + 9 + 27 + ... + 3^(s+1)` below `3^(s+2)`. -/
-- LABEL: NEW (my47_mod_succ, induction)
theorem my47_residue_of_rows (x s : Nat) (h : ∀ j : Nat, 2 ≤ j → j ≤ s + 1 → digit3 x j = 1) :
    x % 3^((s + 1) + 1) = x % 9 + my47Ones (s + 1) := by
  induction s with
  | zero =>
      have h1 : my47Ones (0 + 1) = 0 := rfl
      have h9 : (3:Nat)^((0 + 1) + 1) = 9 := by decide
      rw [h1, h9, Nat.add_zero]
  | succ s ih =>
      have hi := ih (fun j hj2 hjle => h j hj2 (by omega))
      have hd : digit3 x ((s + 1) + 1) = 1 := h ((s + 1) + 1) (by omega) (by omega)
      have hmod := my47_mod_succ x (s + 1)
      rw [hd] at hmod
      have hdef : my47Ones ((s + 1) + 1) = my47Ones (s + 1) + 3^((s + 1) + 1) := rfl
      rw [hmod, hi, Nat.mul_one, hdef]
      omega

/-- **THE LOCK IS A RESIDUE TARGET.**  A core that locks at sheet `s ≥ 1` has a fixed product residue below
`3^(s+1)`: its head (the product mod 9) plus the all-ones tail from row two. -/
-- LABEL: NEW (definition x my47_residue_of_rows)
theorem my47_rowlock_residue (u s : Nat) (hs : 1 ≤ s) (hl : my47RowLock u s) :
    (u * GSTTowerFire.c s) % 3^(s+1) = (u * GSTTowerFire.c s) % 9 + my47Ones s := by
  obtain ⟨t, rfl⟩ : ∃ t : Nat, s = t + 1 := ⟨s - 1, by omega⟩
  exact my47_residue_of_rows (u * GSTTowerFire.c (t + 1)) t (fun j hj2 hjle => hl j hj2 hjle)

/-- **ONE CLASS PER HEAD.**  Two cores that lock at sheet `s ≥ 1` with the same head lie in the same class
mod `3^(s+1)`: at every depth the lock picks out a single relabeling target per head (contrast the quiet tree,
where two of three lifts survive: `op114_my11_two_quiet_lifts`). -/
-- LABEL: NEW (my47_product_isometry x my47_rowlock_residue)
theorem my47_rowlock_same_head_same_class (s u u' : Nat) (hs : 1 ≤ s)
    (hh : (u * GSTTowerFire.c s) % 9 = (u' * GSTTowerFire.c s) % 9)
    (hl : my47RowLock u s) (hl' : my47RowLock u' s) : u % 3^(s+1) = u' % 3^(s+1) :=
  (my47_product_isometry s (s + 1) u u' (Nat.le_refl _)).mp
    (by rw [my47_rowlock_residue u s hs hl, my47_rowlock_residue u' s hs hl', hh])

/-- **THE ISOMETRY TRANSFER (MY11).**  MY11's canonical map `H s` is a 3-adic isometry on classes
(`op114_my11_H_isometry`).  Composed with the class form of the lock: the lock status of the transported core
`H s n` at sheet `s` is a relabeling of the depth-`(s+1)` class of the original core `n` — the lock of the transported
core is decided by the depth-`L` data of the original core, but it is the lock OF THE TRANSPORTED CORE, not of `n`. -/
-- LABEL: NEW (op114_my11_H_isometry (MY11 L594) x my47_rowlock_is_class)
theorem my47_rowlock_H_class (s n n' : Nat) (h : n % 3^(s+1) = n' % 3^(s+1)) :
    my47RowLock (op114_my11_H s n) s ↔ my47RowLock (op114_my11_H s n') s :=
  my47_rowlock_is_class s _ _ ((op114_my11_H_isometry s (s + 1) n n').mpr h)

/-! ## 8. The negative side (iii): Π's rotation changes the core and moves exactly one row of the lock -/

/-- Π's rotation component `my7Rot k t` (MY7 L64, the numerology change of Π) is, below `3^(k+1)`, the native
increment `u ↦ u + t · 3^k` of the core (HH:41). -/
-- LABEL: NEW (core arithmetic on the definition my7Rot, MY7 L64)
theorem my47_rot_residue (k t u : Nat) : my7Rot k t u % 3^(k+1) = (u + t * 3^k) % 3^(k+1) := by
  have hdm : 3^k * (u / 3^k) + u % 3^k = u := Nat.div_add_mod u (3^k)
  have hq : 3 * ((u / 3^k) / 3) + u / 3^k % 3 = u / 3^k := Nat.div_add_mod (u / 3^k) 3
  have hmad : (u / 3^k % 3 + t) % 3 + 3 * ((u / 3^k % 3 + t) / 3) = u / 3^k % 3 + t :=
    Nat.mod_add_div (u / 3^k % 3 + t) 3
  have hpow : 3^(k+1) = 3^k * 3 := Nat.pow_succ 3 k
  have hdiv : u / 3^(k+1) = (u / 3^k) / 3 := by rw [Nat.div_div_eq_div_mul, hpow]
  have hcong : u % 3^k + 3^k * ((u / 3^k % 3 + t) % 3) + 3^(k+1) * ((u / 3^k % 3 + t) / 3)
      = u % 3^k + 3^k * (u / 3^k % 3 + t) := by
    rw [hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hmad]
  have hu : u + t * 3^k = u % 3^k + 3^k * (u / 3^k % 3 + t) + 3^(k+1) * ((u / 3^k) / 3) := by
    calc u + t * 3^k = 3^k * (u / 3^k) + u % 3^k + t * 3^k := by rw [hdm]
      _ = 3^k * (3 * ((u / 3^k) / 3) + u / 3^k % 3) + u % 3^k + t * 3^k :=
          (congrArg (fun v => 3^k * v + u % 3^k + t * 3^k) hq).symm
      _ = u % 3^k + 3^k * (u / 3^k % 3 + t) + 3^(k+1) * ((u / 3^k) / 3) := by rw [hpow, Nat.mul_add, Nat.mul_add]; ac_rfl
  unfold my7Rot
  rw [hdiv, Nat.add_mul_mod_self_left, hu, Nat.add_mul_mod_self_left, ← hcong, Nat.add_mul_mod_self_left]

/-- Π's rotation fixes every row of the core's product below its cut. -/
-- LABEL: NEW (my7Rot_mod (MY7 L809) x digit3_eq_of_mod_next)
theorem my47_rot_rows_below (k t u s j : Nat) (hj : j < k) :
    digit3 (my7Rot k t u * GSTTowerFire.c s) j = digit3 (u * GSTTowerFire.c s) j := by
  have hmod : (my7Rot k t u * GSTTowerFire.c s) % 3^(j+1) = (u * GSTTowerFire.c s) % 3^(j+1) := by
    rw [Nat.mul_mod (my7Rot k t u) (GSTTowerFire.c s) (3^(j+1)), Nat.mul_mod u (GSTTowerFire.c s) (3^(j+1)),
      ← Nat.mod_mod_of_dvd (my7Rot k t u) (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ k)),
      ← Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ k)), my7Rot_mod k t u]
  exact digit3_eq_of_mod_next _ _ _ hmod

/-- **Π's ROTATION MOVES EXACTLY ROW `k` OF THE LOCK, BY ITS TRIT.**  Row `k` of the rotated core's product is row `k`
of the core's product plus the trit (mod 3); the rows below the cut are unchanged. -/
-- LABEL: NEW (my47_rot_residue x GSTTowerFire.c_mod3 (L91))
theorem my47_rot_row (k t u s : Nat) :
    digit3 (my7Rot k t u * GSTTowerFire.c s) k = (digit3 (u * GSTTowerFire.c s) k + t) % 3 := by
  have hres := my47_rot_residue k t u
  have hmod : (my7Rot k t u * GSTTowerFire.c s) % 3^(k+1) = ((u + t * 3^k) * GSTTowerFire.c s) % 3^(k+1) := by
    rw [Nat.mul_mod (my7Rot k t u) _ (3^(k+1)), hres, ← Nat.mul_mod]
  have h1 : digit3 (my7Rot k t u * GSTTowerFire.c s) k = digit3 ((u + t * 3^k) * GSTTowerFire.c s) k :=
    digit3_eq_of_mod_next _ _ _ hmod
  rw [h1]
  unfold digit3
  have hpow : 0 < 3^k := Nat.pow_pos (by decide : 0 < 3)
  have hsplit : (u + t * 3^k) * GSTTowerFire.c s = u * GSTTowerFire.c s + 3^k * (t * GSTTowerFire.c s) := by
    rw [Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  rw [hsplit, Nat.add_mul_div_left _ _ hpow, Nat.add_mod, Nat.mul_mod, GSTTowerFire.c_mod3 s]
  omega

/-- **A NONTRIVIAL ROTATION DESTROYS THE LOCK AT ITS CUT.**  If the core locks at sheet `s` and `2 ≤ k ≤ s`, every trit
not divisible by three moves row `k` of the rotated core's product off the digit one (to two for trit 1, to zero for trit 2). -/
-- LABEL: NEW (my47_rot_row)
theorem my47_rot_destroys (u s k t : Nat) (hk : 2 ≤ k) (hks : k ≤ s) (ht : t % 3 ≠ 0)
    (hl : my47RowLock u s) : ¬ my47RowLock (my7Rot k t u) s := by
  intro h
  have h1 : digit3 (u * GSTTowerFire.c s) k = 1 := hl k (by omega) hks
  have h2 : digit3 (my7Rot k t u * GSTTowerFire.c s) k = 1 := h k (by omega) hks
  rw [my47_rot_row k t u s, h1] at h2
  omega

/-- **THE PREMISE IS LOST BY EVERY NONTRIVIAL Π-ROTATION OF THE CORE.**  Which transported states lose the lock: exactly
those whose trit is nonzero at a cut `k ≥ 2` — the rotation changes the core, and the premise is a statement about one core. -/
-- LABEL: NEW (my47_rot_destroys x my47_premise_iff_rows)
theorem my47_rot_destroys_premise (u k t : Nat) (hk : 2 ≤ k) (ht : t % 3 ≠ 0)
    (hp : my47AllDepthPremise u) : ¬ my47AllDepthPremise (my7Rot k t u) := by
  intro h
  have hl : my47RowLock u k := (my47_premise_iff_rows u).mp hp k hk
  have hl' : my47RowLock (my7Rot k t u) k := (my47_premise_iff_rows _).mp h k hk
  exact my47_rot_destroys u k k t hk (Nat.le_refl k) ht hl hl'

/-- The trit that puts row `k` of the rotated core's product on the digit one (the lock), given the core's row `d`. -/
def my47LockTrit (d : Nat) : Nat := (1 + 3 - d) % 3

/-- **EXACTLY ONE TRIT REPAIRS ROW `k`.**  Of the three rotations at a cut `k ≤ s`, exactly one makes row `k` of the rotated
core's product read one; the repair is a statement about ONE row of ONE sheet, never about the core. -/
-- LABEL: NEW (my47_rot_row)
theorem my47_rot_unique_repair (u s k : Nat) :
    ∃ t : Nat, t < 3 ∧ digit3 (my7Rot k t u * GSTTowerFire.c s) k = 1 ∧
      ∀ t' : Nat, t' < 3 → digit3 (my7Rot k t' u * GSTTowerFire.c s) k = 1 → t' = t := by
  have hd : digit3 (u * GSTTowerFire.c s) k < 3 := by
    unfold digit3
    exact Nat.mod_lt _ (by decide)
  refine ⟨my47LockTrit (digit3 (u * GSTTowerFire.c s) k), ⟨Nat.mod_lt _ (by decide), ?_, ?_⟩⟩
  · rw [my47_rot_row k _ u s]
    unfold my47LockTrit
    omega
  · intro t' ht' hrow
    rw [my47_rot_row k t' u s] at hrow
    unfold my47LockTrit
    omega

/-- **MY7's FORCING TRIT IS THE DIGIT-TWO TRIT OF THE LOCK.**  The trit `my7ForcingTrit` that forces CREATE-or-SURVIVE
under Π (`my7_forcing_iff_trit`) puts row `k` of the rotated core's product on TWO — the digit-two readout that kills the
witness (`op114_pe_witness_row_kill`). -/
-- LABEL: NEW (my47_rot_row x MY7's definition my7ForcingTrit (L618))
theorem my47_rot_forcing_row (u s k : Nat) (_hks : k ≤ s) :
    digit3 (my7Rot k (my7ForcingTrit (digit3 (u * GSTTowerFire.c s) k)) u * GSTTowerFire.c s) k = 2 := by
  have hd : digit3 (u * GSTTowerFire.c s) k < 3 := by
    unfold digit3
    exact Nat.mod_lt _ (by decide)
  rw [my47_rot_row k _ u s]
  unfold my7ForcingTrit
  omega

/-- **THE THIRD TRIT GIVES ZERO.**  The trit that neither repairs nor forces leaves row `k` at zero (precision stops). -/
-- LABEL: NEW (my47_rot_row)
theorem my47_rot_zero_row (u s k t : Nat) (_hks : k ≤ s) (_ht : t < 3)
    (hn1 : digit3 (my7Rot k t u * GSTTowerFire.c s) k ≠ 1)
    (hn2 : digit3 (my7Rot k t u * GSTTowerFire.c s) k ≠ 2) :
    digit3 (my7Rot k t u * GSTTowerFire.c s) k = 0 := by
  have hd : digit3 (u * GSTTowerFire.c s) k < 3 := by
    unfold digit3
    exact Nat.mod_lt _ (by decide)
  rw [my47_rot_row k t u s] at hn1 hn2 ⊢
  omega

/-- **WITNESS (kernel-decided).**  The core `7` fails the lock at sheet 2 (row 2 of `7 * c 2` reads 0); Π's rotation by
trit 1 at cut 2 sends it to `16`, which locks at sheet 2 — and fails at sheet 3 (row 3 of `16 * c 3` is not one). -/
-- LABEL: NEW (kernel `decide` on GSTTowerFire.c 2 = (4^9-1)/27 and GSTTowerFire.c 3)
theorem my47_witness_repair :
    digit3 (7 * GSTTowerFire.c 2) 2 ≠ 1 ∧ my7Rot 2 1 7 = 16 ∧ digit3 (16 * GSTTowerFire.c 2) 2 = 1 ∧
      digit3 (16 * GSTTowerFire.c 3) 3 ≠ 1 := by decide

/-- **WITNESS (kernel-decided).**  The core `23` locks at sheet 2; Π's rotation by trit 1 at cut 2 sends it to `5`,
whose product reads TWO at row 2 — the forced digit two of MY7's forcing trit. -/
-- LABEL: NEW (kernel `decide` on GSTTowerFire.c 2)
theorem my47_witness_destroy :
    digit3 (23 * GSTTowerFire.c 2) 2 = 1 ∧ my7Rot 2 1 23 = 5 ∧ digit3 (5 * GSTTowerFire.c 2) 2 = 2 := by decide

/-- The repair witness in lock form: the rotation repairs one sheet and the next sheet is lost again. -/
-- LABEL: NEW (my47_witness_repair)
theorem my47_witness_repair_lock : ¬ my47RowLock 7 2 ∧ my47RowLock 16 2 ∧ ¬ my47RowLock 16 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := my47_witness_repair
  refine ⟨fun h => h1 (h 2 (by omega) (by omega)), fun j hj2 hj => ?_, fun h => h4 (h 3 (by omega) (by omega))⟩
  rw [show j = 2 from by omega]
  exact h3

/-- The destroy witness in lock form. -/
-- LABEL: NEW (my47_witness_destroy)
theorem my47_witness_destroy_lock : my47RowLock 23 2 ∧ ¬ my47RowLock (my7Rot 2 1 23) 2 := by
  obtain ⟨h1, h2, h3⟩ := my47_witness_destroy
  refine ⟨fun j hj2 hj => ?_, fun h => ?_⟩
  · rw [show j = 2 from by omega]
    exact h1
  · rw [h2] at h
    have h4 := h 2 (by omega) (by omega)
    rw [h3] at h4
    exact absurd h4 (by decide)

/-! ## 9. What the energy transport supplies; the exact status of the premise -/

/-- **PG's ENERGY TRANSPORT SUPPLIES THE NAVIGATION RECURRENCE.**  The exact (unreduced) energy of the lifted state is
the block `4^(3^s)` times the energy of the next-level state (`pg_energy_transport`); read through the conservation
identity, this is the recurrence `Nav(s, 1 + 3^k m) = c s + 3^k · 4^(3^s) · Nav(s+k, m)` — the same lifted state the
Past transport (`op114_my11_transport_residue`) reads in residue form. -/
-- LABEL: NEW (pg_energy_transport (PG L189) x gst_infinite_paradox_energy_conservation (ET L6834) x GSTTowerFire.four_pow_three_pow_eq)
theorem my47_lift_recurrence_of_energy (s k m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3^k * m)
      = GSTTowerFire.c s + 3^k * 4^(3^s) * gstNavigationConstant (s+k) m := by
  have hE := pg_energy_transport s k m 0 0 hs
  have hcon := gst_infinite_paradox_energy_conservation
  rw [hcon, hcon] at hE
  have hlte := GSTTowerFire.four_pow_three_pow_eq s
  have he : s + k + 1 = (s + 1) + k := by omega
  have hpow : 3^(s+k+1) = 3^(s+1) * 3^k := by rw [he, Nat.pow_add]
  rw [hpow, hlte, Nat.mul_add, Nat.mul_one, Nat.add_assoc] at hE
  have hstep2 : 3^(s+1) * gstNavigationConstant s (1 + 3^k * m)
      = 3^(s+1) * GSTTowerFire.c s
        + (1 + 3^(s+1) * GSTTowerFire.c s) * (3^(s+1) * 3^k * gstNavigationConstant (s+k) m) :=
    Nat.add_left_cancel hE
  have hstep3 : 3^(s+1) * (GSTTowerFire.c s
        + 3^k * ((1 + 3^(s+1) * GSTTowerFire.c s) * gstNavigationConstant (s+k) m))
      = 3^(s+1) * GSTTowerFire.c s
        + (1 + 3^(s+1) * GSTTowerFire.c s) * (3^(s+1) * 3^k * gstNavigationConstant (s+k) m) := by
    rw [Nat.mul_add]
    ac_rfl
  have hN : gstNavigationConstant s (1 + 3^k * m)
      = GSTTowerFire.c s + 3^k * ((1 + 3^(s+1) * GSTTowerFire.c s) * gstNavigationConstant (s+k) m) :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) (hstep2.trans hstep3.symm)
  rw [hN, ← hlte, Nat.mul_assoc]

/-- Both physical transports of PG (Past and energy) supply the SAME lifted residue below `3^(s+1)`: the unit head
`c s` plus `3^k` times the next-level state — the block `4^(3^s)` is invisible at the depth of the cut. -/
-- LABEL: NEW (my47_lift_recurrence_of_energy x my47_block_unit)
theorem my47_lift_residue_of_energy (s k m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3^k * m) % 3^(s+1)
      = (GSTTowerFire.c s + 3^k * gstNavigationConstant (s+k) m) % 3^(s+1) := by
  rw [my47_lift_recurrence_of_energy s k m hs,
    Nat.add_mod (GSTTowerFire.c s) _ (3^(s+1)),
    Nat.mul_mod (3^k * 4^(3^s)) _ (3^(s+1)),
    Nat.mul_mod (3^k) (4^(3^s)) (3^(s+1)),
    my47_block_unit s, Nat.mul_one,
    Nat.mod_mod_of_dvd (3^k) (Nat.dvd_refl _),
    Nat.add_mod (GSTTowerFire.c s) _ (3^(s+1)),
    Nat.mul_mod (3^k) _ (3^(s+1))]

/-- **A FINITE CERTIFICATE REFUTES THE PREMISE OF A CORE.**  If at one depth `k ≥ 3` the core's product is not in the
middle third, the all-depth premise fails for that core (the premise is the ghost ray). -/
-- LABEL: NEW (my47_premise_iff_ghost)
theorem my47_premise_fails_of_depth (u k : Nat) (hk : 3 ≤ k)
    (h : ¬ (3^(k-1) ≤ (GSTTowerFire.c (k-1) * u) % 3^k ∧ (GSTTowerFire.c (k-1) * u) % 3^k < 2 * 3^(k-1))) :
    ¬ my47AllDepthPremise u := fun hp => h ((my47_premise_iff_ghost u).mp hp k hk)

/-- **CONDITIONAL (MahlerSharp): THE PREMISE IS THE RESIDUAL TARGET.**  Under the repository's Mahler input, the all-depth
premise for the canonical cores of all Cantorian exponents above 500 holds iff there is no Cantorian exponent above 500.
No transport can supply the premise without proving that residual statement: the premise is not an independent input. -/
-- LABEL: NEW (worldtrace_mahler_extinction (L162) x my47_scaled_of_premise)
theorem my47_premise_iff_residual_target_under_mahler (H : GSTWorldtraceMahler.MahlerSharp) :
    (∀ K : Nat, 500 < K → GSTClimbInfiniteFamily.CantorianPower K → my47PremiseOf K)
      ↔ ¬ ∃ K : Nat, 500 < K ∧ GSTClimbInfiniteFamily.CantorianPower K := by
  constructor
  · intro HP
    have hnc := GSTWorldtraceMahler.worldtrace_mahler_extinction H (my47_scaled_of_premise HP)
    intro h
    obtain ⟨K, hK, hC⟩ := h
    exact hnc K hK hC
  · intro hres K hK hC
    exact absurd ⟨K, hK, hC⟩ hres

/-- **SUMMARY OF WHAT THE PHYSICAL TRANSPORT SUPPLIES — AND DOES NOT.**  For a core that locks at sheet `s'`:
(1) the lock transports down to every shallower sheet (same core); (2) every nontrivial Π-rotation of the core at a cut
`k ≤ s'` loses the lock; (3) every Navigation lift `1 + 3^k m` at a cut `k ≥ 4` fails the lock.  None of the three produces
a new row of the lock for the same core. -/
-- LABEL: NEW (my47_lock_transport_down x my47_rot_destroys x my47_lift_never_locks)
theorem my47_transport_summary (u s s' k t m : Nat) (hle : s ≤ s') (hk : 4 ≤ k) (hks : k ≤ s')
    (hl : my47RowLock u s') (ht : t % 3 ≠ 0) :
    my47RowLock u s ∧ ¬ my47RowLock (my7Rot k t u) s' ∧ ¬ my47RowLock (1 + 3^k * m) s' :=
  ⟨my47_lock_transport_down u s s' hle hl,
    my47_rot_destroys u s' k t (by omega) hks ht hl,
    my47_lift_never_locks s' k m (by omega) (by omega) (by omega)⟩

#print axioms my47_mod_succ
#print axioms my47_row_one_of_middle
#print axioms my47_middle_of_row_one
#print axioms my47_residue_eq_of_digits
#print axioms my47_digit_of_residue
#print axioms my47_rows_stable
#print axioms my47_ghost_iff_rows
#print axioms my47_dvd_trans
#print axioms my47_int_pow_dvd
#print axioms my47_rowlock_iff_precision
#print axioms my47_premise_iff_rows
#print axioms my47_premise_iff_quadratic
#print axioms my47_premise_iff_ghost
#print axioms my47_ghost_iff_quadratic
#print axioms my47_core_unique_aux
#print axioms my47_core_unique
#print axioms my47_premiseOf_iff
#print axioms my47_residual_iff_premise
#print axioms my47_scaled_iff_residual
#print axioms my47_scaled_of_premise
#print axioms my47_mahler_denies_premise
#print axioms my47_conditional_extinction
#print axioms my47_conditional_target
#print axioms my47_unit_core_not_ghost
#print axioms my47_four_core_not_ghost
#print axioms my47_quiet_powers_fail_premise
#print axioms my47_nav_one
#print axioms my47_block_unit
#print axioms my47_four_pow_unit_mod
#print axioms my47_nav_mod
#print axioms my47_rowlock_iff_nav
#print axioms my47_c_eq_tower
#print axioms my47_mul_mod_shift
#print axioms my47_lift_residue
#print axioms my47_lift_head
#print axioms my47_lift_never_locks
#print axioms my47_lock_transport_down
#print axioms my47_precision_transport_down
#print axioms my47_product_isometry
#print axioms my47_rowlock_is_class
#print axioms my47_residue_of_rows
#print axioms my47_rowlock_residue
#print axioms my47_rowlock_same_head_same_class
#print axioms my47_rowlock_H_class
#print axioms my47_rot_residue
#print axioms my47_rot_rows_below
#print axioms my47_rot_row
#print axioms my47_rot_destroys
#print axioms my47_rot_destroys_premise
#print axioms my47_rot_unique_repair
#print axioms my47_rot_forcing_row
#print axioms my47_rot_zero_row
#print axioms my47_witness_repair
#print axioms my47_witness_destroy
#print axioms my47_witness_repair_lock
#print axioms my47_witness_destroy_lock
#print axioms my47_lift_recurrence_of_energy
#print axioms my47_lift_residue_of_energy
#print axioms my47_premise_fails_of_depth
#print axioms my47_premise_iff_residual_target_under_mahler
#print axioms my47_transport_summary
