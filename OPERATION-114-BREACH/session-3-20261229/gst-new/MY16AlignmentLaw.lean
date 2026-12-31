-- Operation 114, seat MY16 (GST-only law builder: Boss's move 16, the 6^k ALIGNMENT, formalised for the first time).
-- Boss's words (MISTAKE_LEDGER.md L232): "WHAT IF THE CASCADE ALWAYS PRESENT IN THE LINE, THE LAST OF THE EQUATION OUT OF
-- 11 NOVEL EQUATION, 6^k, where both spaces align at the point?"  The neighbouring repository material is the Discovery
-- Index (ker07-snapshot .../docs/GST_V2_DISCOVERY_INDEX_2026-08-17.md): the 36-state aligned cell `C+4w=e+9C'` with
-- mass rotation `m'≡4m (mod35)` (L98-L105), the ALT- cycles and the mass-35 fixed SURVIVE (L115-L122), and the general
-- equal-scale family `B=2^k`, `M=3^k`, exactly `BM=6^k` mixed-radix states, exact re-coordinate `C+B w=e+M C'`, mass
-- rotation `m'≡2^k m (mod 6^k-1)`, fixed/intersection sector through `gcd(2^k-1,3^k-1)` (L128-L139).
-- Repository mathematics only: the three-world factors of QW3DualityCriterionLaw (GSTHandwrittenBigNThreeWorldFactors
-- L24-L57, L118), the row criterion and the six-world criterion of QW3, the raw event laws of S2MirrorLaw, the monolith's
-- `c`, `gstOmegaState`, `gstOmegaStep`, `gstOmegaEventOfState` and mirror-fixed law (ErdosTernary2.lean), and the LTE /
-- tower coefficient laws of S6GhostRayLockLaw, and the fixed zero Ω state of MY7PiTransformLaw (`my7Zero`,
-- `my7_step_zero`).  Every theorem is a composition of those with Lean core arithmetic (Nat divisibility, gcd and
-- Coprime of Init/Data/Nat/Gcd.lean).  No Mathlib lemma is used.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` is used only on closed numerals (largest exponents
-- 2^12, 3^12; the kernel never sees a power above 6^2 by `decide` except those two).
-- Composition proofs checked at 0 errors on core Lean 4.33.0-rc2 through the byte-exact harness
-- operation-114/wave-19/MY16/ (verbatim definitions + the ingredient statements as stand-ins; check_byte_exact: bad 0).
-- LABELS (SEAT-COMMON honesty bar): every theorem is preceded by a `-- LABEL:` line: RESTATEMENT of <theorem> (an
-- ingredient theorem or a definitional unfold) or NEW (<what it combines>).

import QW3DualityCriterionLaw
import S2MirrorLaw
import S6GhostRayLockLaw
import MY7PiTransformLaw
open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

/-! ## 0. The equal-scale worlds and the mixed-radix state space (typed object)

At scale `k` the 2-world has `B = 2^k` coordinates (the carry range of the `×2^k` chart: `k` steps of the ×2 cascade)
and the 3-world has `M = 3^k` coordinates (`k` ternary rows).  A mixed-radix state is a point of each at the SAME
scale.  `k = 1` is the ×2 chart (6 states, the x2 event masses 2 = CREATE, 4 = DESTROY, 5 = SURVIVE of DC:76-81);
`k = 2` is the physical ×4 chart with two rows (the 36-state transducer of DI §5). -/

/-- A mixed-radix state at scale `k`: a 2-world coordinate `C < 2^k` and a 3-world coordinate `w < 3^k`. -/
structure My16State (k : Nat) : Type where
  C : Nat
  w : Nat
  hC : C < 2 ^ k
  hw : w < 3 ^ k

/-- The information mass of a state (DI:101 "mass", DI:162 "the same aligned information mass"). -/
def My16State.mass (k : Nat) (s : My16State k) : Nat := s.C + 2 ^ k * s.w

-- LABEL: NEW (core Lean; definitional)
theorem My16State.ext {k : Nat} {s t : My16State k} (hC : s.C = t.C) (hw : s.w = t.w) : s = t := by
  cases s; cases t; subst hC; subst hw; rfl

/-- The mixed world is the product of the two worlds (QW3 `gst_three_world_factor_rawS`, DI:131 "exactly BM=6^k
mixed-radix states"): `6^k = 2^k * 3^k`. -/
-- LABEL: RESTATEMENT of QW3 `gst_three_world_factor_rawS` (GSTHandwrittenBigNThreeWorldFactors L51)
theorem my16_six_eq_product (k : Nat) : 6 ^ k = 2 ^ k * 3 ^ k := gst_three_world_factor_rawS k

/-- The mass of a state is a cardinal number of the mixed world: `mass < 6^k` (the `6^k` cardinality of the state
space, through `6^k = 2^k * 3^k`). -/
-- LABEL: NEW (core Lean arithmetic only)
theorem my16_bound_aux (c x m X : Nat) (hc : c < x) (hm : x * m ≤ X - x) (hx : 0 < x) (hX : x ≤ X) :
    c + x * m < X := by
  have h : c + x * m ≤ x - 1 + (X - x) := Nat.add_le_add (Nat.le_sub_one_of_lt hc) hm
  omega

-- LABEL: NEW (QW3 `gst_three_world_factor_rawS` x own mass)
theorem my16_mass_lt (k : Nat) (s : My16State k) : s.mass k < 6 ^ k := by
  have h6 := my16_six_eq_product k
  have hw : s.w ≤ 3 ^ k - 1 := Nat.le_sub_one_of_lt s.hw
  have h1 : 2 ^ k * s.w ≤ 2 ^ k * (3 ^ k - 1) := Nat.mul_le_mul_left (2 ^ k) hw
  have h2 : 2 ^ k * (3 ^ k - 1) = 2 ^ k * 3 ^ k - 2 ^ k := by rw [Nat.mul_sub, Nat.mul_one]
  have hX : 2 ^ k ≤ 2 ^ k * 3 ^ k := Nat.le_mul_of_pos_right (2 ^ k) (Nat.pow_pos (by decide : 0 < 3))
  have hlt := my16_bound_aux s.C (2 ^ k) s.w (2 ^ k * 3 ^ k) s.hC (Nat.le_trans h1 (Nat.le_of_eq h2))
    (Nat.pow_pos (by decide : 0 < 2)) hX
  rw [h6]
  exact hlt

/-- Every cardinal `n < 6^k` of the mixed world is the mass of exactly one state: the mixed-radix reading
`n = C + 2^k * w` (2-world coordinate `n mod 2^k`, 3-world coordinate `n / 2^k`). -/
def my16OfMass (k n : Nat) (hn : n < 6 ^ k) : My16State k :=
  ⟨n % 2 ^ k, n / 2 ^ k, Nat.mod_lt n (Nat.pow_pos (by decide)), by
    have h6 := my16_six_eq_product k
    rw [h6] at hn
    have hn' : n < 3 ^ k * 2 ^ k := by rw [Nat.mul_comm]; exact hn
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 hn'⟩

-- LABEL: NEW (core Lean; own mixed-radix reading)
theorem my16_ofMass_mass (k n : Nat) (hn : n < 6 ^ k) : (my16OfMass k n hn).mass k = n := by
  exact Nat.mod_add_div n (2 ^ k)

/-- The state space has exactly `6^k` elements: `n ↦ ofMass n` and `mass` are inverse maps between the cardinals
`n < 6^k` and the states (and `6^k = 2^k * 3^k`, QW3). -/
-- LABEL: NEW (QW3 `gst_three_world_factor_rawS`: the 6^k cardinals are the 6^k states)
theorem my16_state_bijection (k : Nat) (s : My16State k) :
    my16OfMass k (s.mass k) (my16_mass_lt k s) = s := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hC : s.mass k % 2 ^ k = s.C := by
    show (s.C + 2 ^ k * s.w) % 2 ^ k = s.C
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.hC]
  have hw : s.mass k / 2 ^ k = s.w := by
    show (s.C + 2 ^ k * s.w) / 2 ^ k = s.w
    rw [Nat.add_mul_div_left s.C s.w hp, Nat.div_eq_of_lt s.hC, Nat.zero_add]
  exact My16State.ext hC hw

/-- The re-coordinate in raw form (DI:132-133 `C + B w = e + M C'`): the mass is `e + 3^k * C'` with `e < 3^k` the
output block and `C' < 2^k` the outgoing 2-world coordinate. -/
-- LABEL: NEW (QW3 `gst_three_world_factor_rawS`; DI:132-133 in raw form)
theorem my16_recoordinate_raw (k n : Nat) (hn : n < 6 ^ k) :
    n = (n % 3 ^ k) + 3 ^ k * (n / 3 ^ k) ∧ n % 3 ^ k < 3 ^ k ∧ n / 3 ^ k < 2 ^ k := by
  refine ⟨?_, Nat.mod_lt n (Nat.pow_pos (by decide)), ?_⟩
  · exact (Nat.mod_add_div n (3 ^ k)).symm
  · have h6 := my16_six_eq_product k
    rw [h6] at hn
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 hn


/-! ## 1. The two rotations: the exact re-coordinate `C + B·w = e + M·C'` and the mass rotation -/

/-- The 2-world rotation (the re-coordinate, DI:132-133): `C + 2^k·w = e + 3^k·C'` with `e < 3^k` the output block
and `C' < 2^k` the outgoing 2-world coordinate.  The output block becomes the new 3-world coordinate and the outgoing
carry the new 2-world coordinate ("the same aligned information mass changes realization", DI:162). -/
def my16Rot2 (k : Nat) (s : My16State k) : My16State k :=
  ⟨s.mass k / 3 ^ k, s.mass k % 3 ^ k,
    (my16_recoordinate_raw k (s.mass k) (my16_mass_lt k s)).2.2,
    (my16_recoordinate_raw k (s.mass k) (my16_mass_lt k s)).2.1⟩

/-- The 3-world rotation: the inverse re-coordinate `C₀ + 2^k·w₀ = w + 3^k·C` (the block becomes the carry side). -/
def my16Rot3 (k : Nat) (s : My16State k) : My16State k :=
  ⟨(s.w + 3 ^ k * s.C) % 2 ^ k, (s.w + 3 ^ k * s.C) / 2 ^ k,
    Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)), by
      have h1 : 3 ^ k * s.C ≤ 3 ^ k * 2 ^ k - 3 ^ k := by
        have hc : s.C ≤ 2 ^ k - 1 := Nat.le_sub_one_of_lt s.hC
        have h2 : 3 ^ k * (2 ^ k - 1) = 3 ^ k * 2 ^ k - 3 ^ k := by rw [Nat.mul_sub, Nat.mul_one]
        exact Nat.le_trans (Nat.mul_le_mul_left (3 ^ k) hc) (Nat.le_of_eq h2)
      have hX : 3 ^ k ≤ 3 ^ k * 2 ^ k := Nat.le_mul_of_pos_right (3 ^ k) (Nat.pow_pos (by decide : 0 < 2))
      have hlt := my16_bound_aux s.w (3 ^ k) s.C (3 ^ k * 2 ^ k) s.hw h1 (Nat.pow_pos (by decide : 0 < 3)) hX
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).2 hlt⟩

-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my16_mass_eq (k : Nat) (s : My16State k) : s.mass k = s.C + 2 ^ k * s.w := rfl
-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my16Rot2_C (k : Nat) (s : My16State k) : (my16Rot2 k s).C = s.mass k / 3 ^ k := rfl
-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my16Rot2_w (k : Nat) (s : My16State k) : (my16Rot2 k s).w = s.mass k % 3 ^ k := rfl
-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my16Rot3_C (k : Nat) (s : My16State k) : (my16Rot3 k s).C = (s.w + 3 ^ k * s.C) % 2 ^ k := rfl
-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my16Rot3_w (k : Nat) (s : My16State k) : (my16Rot3 k s).w = (s.w + 3 ^ k * s.C) / 2 ^ k := rfl
-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my16Rot2_mass_val (k : Nat) (s : My16State k) :
    (my16Rot2 k s).mass k = s.mass k / 3 ^ k + 2 ^ k * (s.mass k % 3 ^ k) := rfl

/-- **THE RE-COORDINATE LAW** (DI:132-133 `C + B w = e + M C'`, at every scale `k`). -/
-- LABEL: NEW (DI:132-133 `C + B w = e + M C'`, first Lean form; core `Nat.mod_add_div`)
theorem my16_recoordinate (k : Nat) (s : My16State k) :
    s.C + 2 ^ k * s.w = (my16Rot2 k s).w + 3 ^ k * (my16Rot2 k s).C := by
  rw [my16Rot2_w, my16Rot2_C, my16_mass_eq]
  exact (Nat.mod_add_div _ _).symm

-- LABEL: NEW (the inverse re-coordinate, first Lean form)
theorem my16_rot3_recoordinate (k : Nat) (s : My16State k) :
    (my16Rot3 k s).C + 2 ^ k * (my16Rot3 k s).w = s.w + 3 ^ k * s.C := by
  rw [my16Rot3_C, my16Rot3_w]
  exact Nat.mod_add_div _ _

/-- Arithmetic core of the mass shift: `x·(e + y·c) = (c + x·e) + (x·y − 1)·c` when `x·y ≥ 1`. -/
-- LABEL: NEW (core Lean arithmetic only)
theorem my16_shift_aux (x y e c : Nat) (hxy : 0 < x * y) :
    x * (e + y * c) = (c + x * e) + (x * y - 1) * c := by
  rw [Nat.mul_add, Nat.sub_mul, Nat.one_mul, ← Nat.mul_assoc]
  have hc : c ≤ x * y * c := Nat.le_mul_of_pos_left c hxy
  obtain ⟨F, hF⟩ : ∃ F, x * y * c = F := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, x * e = D := ⟨_, rfl⟩
  rw [hF] at hc
  rw [hF, hD]
  omega

/-- **THE MASS ROTATION** (DI:134-135 `m' ≡ 2^k m (mod 6^k − 1)`, exact integer form): the 2-world rotation
multiplies the mass by `2^k` up to a multiple of `6^k − 1`. -/
-- LABEL: NEW (DI:134-135 mass rotation, exact integer form; QW3 `gst_three_world_factor_rawS`)
theorem my16_rot2_mass (k : Nat) (s : My16State k) :
    2 ^ k * s.mass k = (my16Rot2 k s).mass k + (6 ^ k - 1) * (s.mass k / 3 ^ k) := by
  rw [my16Rot2_mass_val, my16_six_eq_product k]
  have h := my16_shift_aux (2 ^ k) (3 ^ k) (s.mass k % 3 ^ k) (s.mass k / 3 ^ k)
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 3)))
  rw [Nat.mod_add_div] at h
  exact h

/-- The 3-world rotation multiplies the mass by `3^k` up to a multiple of `6^k − 1`. -/
-- LABEL: NEW (the 3-world mass rotation `m' ≡ 3^k m`; QW3 `gst_three_world_factor_rawS`)
theorem my16_rot3_mass (k : Nat) (s : My16State k) :
    3 ^ k * s.mass k = (my16Rot3 k s).mass k + (6 ^ k - 1) * s.w := by
  rw [show (6 ^ k : Nat) - 1 = 3 ^ k * 2 ^ k - 1 by rw [my16_six_eq_product k, Nat.mul_comm (2 ^ k) (3 ^ k)]]
  rw [my16_mass_eq]
  have hm : (my16Rot3 k s).mass k = s.w + 3 ^ k * s.C := by
    rw [my16_mass_eq, my16Rot3_C, my16Rot3_w]
    exact Nat.mod_add_div _ _
  rw [hm]
  exact my16_shift_aux (3 ^ k) (2 ^ k) s.C s.w
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) (Nat.pow_pos (by decide : 0 < 2)))

-- LABEL: NEW (core Lean arithmetic only)
theorem my16_C_lt (k : Nat) (s : My16State k) : s.C < 3 ^ k :=
  Nat.lt_of_lt_of_le s.hC (Nat.pow_le_pow_left (by decide : (2:Nat) ≤ 3) k)

/-- The two rotations are inverse maps: bijections of the `6^k` states. -/
-- LABEL: NEW (core Lean arithmetic; the rotations are inverse)
theorem my16_rot2_rot3 (k : Nat) (s : My16State k) : my16Rot2 k (my16Rot3 k s) = s := by
  have hm : (my16Rot3 k s).mass k = s.w + 3 ^ k * s.C := by
    rw [my16_mass_eq, my16Rot3_C, my16Rot3_w]
    exact Nat.mod_add_div _ _
  have hC : (my16Rot2 k (my16Rot3 k s)).C = s.C := by
    rw [my16Rot2_C, hm, Nat.add_mul_div_left s.w s.C (Nat.pow_pos (by decide : 0 < 3)), Nat.div_eq_of_lt s.hw,
      Nat.zero_add]
  have hw : (my16Rot2 k (my16Rot3 k s)).w = s.w := by
    rw [my16Rot2_w, hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.hw]
  exact My16State.ext hC hw

-- LABEL: NEW (core Lean arithmetic; the rotations are inverse)
theorem my16_rot3_rot2 (k : Nat) (s : My16State k) : my16Rot3 k (my16Rot2 k s) = s := by
  have hq : (my16Rot2 k s).w + 3 ^ k * (my16Rot2 k s).C = s.mass k := by
    rw [my16Rot2_w, my16Rot2_C]; exact Nat.mod_add_div _ _
  have hC : (my16Rot3 k (my16Rot2 k s)).C = s.C := by
    rw [my16Rot3_C, hq, my16_mass_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.hC]
  have hw : (my16Rot3 k (my16Rot2 k s)).w = s.w := by
    rw [my16Rot3_w, hq, my16_mass_eq, Nat.add_mul_div_left s.C s.w (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt s.hC, Nat.zero_add]
  exact My16State.ext hC hw

/-! ## 2. THE ALIGNMENT SET: fixed by BOTH rotations -/

/-- **THE ALIGNMENT** (Boss, ML:232 "where both spaces align at the point"): a state fixed by the 2-world rotation
AND by the 3-world rotation. -/
def My16State.Aligned (k : Nat) (s : My16State k) : Prop := my16Rot2 k s = s ∧ my16Rot3 k s = s

-- LABEL: NEW (own definitions; `my16_rot3_rot2`)
theorem my16_aligned_iff_rot2 (k : Nat) (s : My16State k) : s.Aligned k ↔ my16Rot2 k s = s := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  exact calc my16Rot3 k s = my16Rot3 k (my16Rot2 k s) := by rw [h]
    _ = s := my16_rot3_rot2 k s

-- LABEL: NEW (own definitions; `my16_rot2_rot3`)
theorem my16_aligned_iff_rot3 (k : Nat) (s : My16State k) : s.Aligned k ↔ my16Rot3 k s = s := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact calc my16Rot2 k s = my16Rot2 k (my16Rot3 k s) := by rw [h]
    _ = s := my16_rot2_rot3 k s

/-- **(a) THE TWO FIXED SECTORS COINCIDE**: the sector fixed by the 2-world rotation IS the sector fixed by the
3-world rotation (the rotations are inverse maps); the alignment set is their intersection. -/
-- LABEL: NEW (a): the two fixed sectors coincide (own rotations)
theorem my16_fixed_sectors_equal (k : Nat) (s : My16State k) :
    my16Rot2 k s = s ↔ my16Rot3 k s = s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact calc my16Rot3 k s = my16Rot3 k (my16Rot2 k s) := by rw [h]
      _ = s := my16_rot3_rot2 k s
  · exact calc my16Rot2 k s = my16Rot2 k (my16Rot3 k s) := by rw [h]
      _ = s := my16_rot2_rot3 k s

/-- The alignment set is the intersection of the two fixed sectors. -/
-- LABEL: RESTATEMENT (definitional)
theorem my16_aligned_iff_intersection (k : Nat) (s : My16State k) :
    s.Aligned k ↔ (my16Rot2 k s = s ∧ my16Rot3 k s = s) := Iff.rfl

/-- **(a) THE EXACT FIXED-SECTOR EQUATION**: a state is aligned iff `(2^k − 1)·w = (3^k − 1)·C`. -/
-- LABEL: NEW (a): the exact fixed-sector equation `(2^k-1) w = (3^k-1) C`
theorem my16_aligned_iff (k : Nat) (s : My16State k) :
    s.Aligned k ↔ (2 ^ k - 1) * s.w = (3 ^ k - 1) * s.C := by
  have h1 : s.w ≤ 2 ^ k * s.w := Nat.le_mul_of_pos_left s.w (Nat.pow_pos (by decide : 0 < 2))
  have h2 : s.C ≤ 3 ^ k * s.C := Nat.le_mul_of_pos_left s.C (Nat.pow_pos (by decide : 0 < 3))
  constructor
  · intro h
    have hr := my16_recoordinate k s
    rw [h.1] at hr
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul]
    omega
  · intro h
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul] at h
    have hr : s.C + 2 ^ k * s.w = s.w + 3 ^ k * s.C := by omega
    have hC : s.mass k / 3 ^ k = s.C := by
      rw [my16_mass_eq, show s.C + 2 ^ k * s.w = s.w + 3 ^ k * s.C from hr, Nat.add_mul_div_left s.w s.C
        (Nat.pow_pos (by decide : 0 < 3)), Nat.div_eq_of_lt s.hw, Nat.zero_add]
    have hw : s.mass k % 3 ^ k = s.w := by
      rw [my16_mass_eq, show s.C + 2 ^ k * s.w = s.w + 3 ^ k * s.C from hr, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt s.hw]
    exact my16_aligned_iff_rot2 k s |>.mpr (My16State.ext hC hw)


/-! ## 3. The exact size of the alignment set (derived, not assumed) -/

/-- Cancellation core of the parametrisation: if `(B − 1)·w = (M − 1)·C` with `B − 1 = b·g`, `M − 1 = m·g` and
`b`, `m` coprime, then `(C, w) = (b·t, m·t)` for exactly one `t ≤ g`. -/
-- LABEL: NEW (core Lean gcd / Coprime)
theorem my16_param_aux (B M g b m C w : Nat) (hB : b * g = B - 1) (hM : m * g = M - 1)
    (hg : 0 < g) (hb : 0 < b) (hm : 0 < m) (hcop : b.Coprime m) (hC : C < B) :
    ((B - 1) * w = (M - 1) * C) ↔ ∃ t, t ≤ g ∧ C = b * t ∧ w = m * t := by
  constructor
  · intro h
    rw [← hB, ← hM] at h
    have h1 : b * g * w = m * g * C := h
    have h2 : b * w = m * C := by
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm g b, Nat.mul_comm g m]
      exact h1
    have hd0 : m ∣ w * b := by rw [Nat.mul_comm]; exact ⟨C, h2⟩
    have hd : m ∣ w := hcop.symm.dvd_of_dvd_mul_right hd0
    obtain ⟨t, ht⟩ := hd
    have hC' : C = b * t := by
      apply Nat.eq_of_mul_eq_mul_left hm
      rw [← h2, ht]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    refine ⟨t, ?_, hC', ht⟩
    have hCle : b * t ≤ B - 1 := by rw [← hC']; exact Nat.le_sub_one_of_lt hC
    rw [← hB] at hCle
    exact Nat.le_of_mul_le_mul_left hCle hb
  · rintro ⟨t, ht, hC', hw⟩
    rw [← hB, ← hM, hC', hw]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- A quotient by a positive divisor of a positive number is positive. -/
-- LABEL: NEW (core Lean arithmetic only)
theorem my16_pos_of_div (n g : Nat) (_hg : 0 < g) (hn : 1 ≤ n) (hd : g ∣ n) : 0 < n / g := by
  have h := Nat.div_mul_cancel hd
  rcases Nat.eq_zero_or_pos (n / g) with h0 | hpos
  · rw [h0, Nat.zero_mul] at h
    omega
  · exact hpos

-- LABEL: NEW (core Lean arithmetic only)
theorem my16_two_pow_ge (k : Nat) (hk : 1 ≤ k) : (2:Nat) ≤ 2 ^ k := by
  have h := Nat.pow_le_pow_right (n := 2) (by decide : (2:Nat) > 0) hk
  rw [Nat.pow_one] at h
  exact h

-- LABEL: NEW (core Lean arithmetic only)
theorem my16_three_pow_ge (k : Nat) (hk : 1 ≤ k) : (3:Nat) ≤ 3 ^ k := by
  have h := Nat.pow_le_pow_right (n := 3) (by decide : (3:Nat) > 0) hk
  rw [Nat.pow_one] at h
  exact h

/-- A number at most `z − 1` is below `z`. -/
-- LABEL: NEW (core Lean arithmetic only)
theorem my16_lt_of_le (x y z : Nat) (h : x ≤ y) (hy : y = z - 1) (hz : 1 ≤ z) : x < z := by omega

/-- The alignment modulus (DI:136-137): `g = gcd(2^k − 1, 3^k − 1)`. -/
def my16G (k : Nat) : Nat := Nat.gcd (2 ^ k - 1) (3 ^ k - 1)

-- LABEL: NEW (core Lean gcd)
theorem my16_g_pos (k : Nat) (hk : 1 ≤ k) : 0 < my16G k := by
  have h3 := my16_three_pow_ge k hk
  show 0 < Nat.gcd (2 ^ k - 1) (3 ^ k - 1)
  have hne : (2 ^ k - 1).gcd (3 ^ k - 1) ≠ 0 := by
    intro h0
    have h := (Nat.gcd_eq_zero_iff).1 h0
    omega
  omega

/-- **(a) THE PARAMETRISATION OF THE ALIGNMENT SET** (DI:136-137 "fixed/intersection sector formula using
`gcd(2^k−1, 3^k−1)`", derived): for `k ≥ 1` the aligned states are exactly `(C, w) = (b·t, m·t)`, `t ≤ g`, with
`g = gcd(2^k−1, 3^k−1)`, `b = (2^k−1)/g`, `m = (3^k−1)/g`. -/
-- LABEL: NEW (a): DI:136-137 `gcd(2^k-1,3^k-1)` sector formula, derived (core gcd / Coprime)
theorem my16_aligned_param (k : Nat) (hk : 1 ≤ k) (s : My16State k) :
    s.Aligned k ↔ ∃ t, t ≤ my16G k ∧ s.C = ((2 ^ k - 1) / my16G k) * t ∧
      s.w = ((3 ^ k - 1) / my16G k) * t := by
  have hg := my16_g_pos k hk
  have hB : ((2 ^ k - 1) / my16G k) * my16G k = 2 ^ k - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hM : ((3 ^ k - 1) / my16G k) * my16G k = 3 ^ k - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h2 := my16_two_pow_ge k hk
  have h3 := my16_three_pow_ge k hk
  have hb : 0 < (2 ^ k - 1) / my16G k := my16_pos_of_div _ _ hg (by omega) (Nat.gcd_dvd_left _ _)
  have hm : 0 < (3 ^ k - 1) / my16G k := my16_pos_of_div _ _ hg (by omega) (Nat.gcd_dvd_right _ _)
  have hcop : ((2 ^ k - 1) / my16G k).Coprime ((3 ^ k - 1) / my16G k) :=
    Nat.coprime_div_gcd_div_gcd (by show 0 < Nat.gcd (2 ^ k - 1) (3 ^ k - 1); exact hg)
  rw [my16_aligned_iff]
  exact my16_param_aux (2 ^ k) (3 ^ k) (my16G k) _ _ s.C s.w hB hM hg hb hm hcop s.hC

/-- The aligned state of index `t`: `(C, w) = (b·t, m·t)`, `t ≤ g`. -/
def my16AlignedOfIndex (k : Nat) (hk : 1 ≤ k) (t : Nat) (ht : t ≤ my16G k) : My16State k :=
  ⟨((2 ^ k - 1) / my16G k) * t, ((3 ^ k - 1) / my16G k) * t, by
    have hg := my16_g_pos k hk
    have hB : ((2 ^ k - 1) / my16G k) * my16G k = 2 ^ k - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hle : ((2 ^ k - 1) / my16G k) * t ≤ ((2 ^ k - 1) / my16G k) * my16G k := Nat.mul_le_mul_left _ ht
    have h2 : (1:Nat) ≤ 2 ^ k := Nat.le_trans (by decide) (my16_two_pow_ge k hk)
    exact my16_lt_of_le _ _ _ hle hB h2, by
    have hg := my16_g_pos k hk
    have hM : ((3 ^ k - 1) / my16G k) * my16G k = 3 ^ k - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hle : ((3 ^ k - 1) / my16G k) * t ≤ ((3 ^ k - 1) / my16G k) * my16G k := Nat.mul_le_mul_left _ ht
    have h3 : (1:Nat) ≤ 3 ^ k := Nat.le_trans (by decide) (my16_three_pow_ge k hk)
    exact my16_lt_of_le _ _ _ hle hM h3⟩

-- LABEL: NEW (a): the indexed aligned states (own parametrisation)
theorem my16AlignedOfIndex_aligned (k : Nat) (hk : 1 ≤ k) (t : Nat) (ht : t ≤ my16G k) :
    (my16AlignedOfIndex k hk t ht).Aligned k :=
  (my16_aligned_param k hk _).2 ⟨t, ht, rfl, rfl⟩

/-- **(a) THE ALIGNMENT SET IS INDEXED BY `{0, …, g}`**: every aligned state is `AlignedOfIndex t` for exactly one
`t ≤ g`.  Hence the alignment set has exactly `g + 1 = gcd(2^k − 1, 3^k − 1) + 1` elements. -/
-- LABEL: NEW (a): the alignment set is indexed by `{0, ..., g}`, hence has `g + 1` elements
theorem my16_aligned_eq_index (k : Nat) (hk : 1 ≤ k) (s : My16State k) (hs : s.Aligned k) :
    ∃ t, ∃ ht : t ≤ my16G k, s = my16AlignedOfIndex k hk t ht ∧
      ∀ t', ∀ ht' : t' ≤ my16G k, s = my16AlignedOfIndex k hk t' ht' → t' = t := by
  obtain ⟨t, ht, hC, hw⟩ := (my16_aligned_param k hk s).1 hs
  have h2 := my16_two_pow_ge k hk
  have hb : 0 < (2 ^ k - 1) / my16G k :=
    my16_pos_of_div _ _ (my16_g_pos k hk) (by omega) (Nat.gcd_dvd_left _ _)
  refine ⟨t, ht, My16State.ext hC hw, fun t' ht' heq => ?_⟩
  have h1 : (2 ^ k - 1) / my16G k * t' = (2 ^ k - 1) / my16G k * t := by
    rw [← hC]
    exact (congrArg My16State.C heq).symm
  exact Nat.eq_of_mul_eq_mul_left hb h1

/-- The scale-1 instance (the ×2 chart, 6 states): the aligned states are the zero state and `(1, 2)` — the ×2
SURVIVE cell of mass `5 = 6 − 1` (DC:76-81 "x2 event masses … 5 = SURVIVE"). -/
-- LABEL: NEW (a) at scale 1: the x2 chart (DI:76-81); kernel `decide`
theorem my16_aligned_one (s : My16State 1) : s.Aligned 1 ↔ (s.C = 0 ∧ s.w = 0) ∨ (s.C = 1 ∧ s.w = 2) := by
  have hg : my16G 1 = 1 := by decide
  have hb : (2 ^ (1:Nat) - 1) / my16G 1 = 1 := by decide
  have hm : (3 ^ (1:Nat) - 1) / my16G 1 = 2 := by decide
  rw [my16_aligned_param 1 (by decide) s]
  constructor
  · rintro ⟨t, ht, hC, hw⟩
    rw [hb] at hC
    rw [hm] at hw
    have : t = 0 ∨ t = 1 := by omega
    rcases this with h | h
    · exact Or.inl ⟨by rw [hC, h, Nat.mul_zero], by rw [hw, h, Nat.mul_zero]⟩
    · exact Or.inr ⟨by rw [hC, h, Nat.mul_one], by rw [hw, h, Nat.mul_one]⟩
  · rintro (⟨hC, hw⟩ | ⟨hC, hw⟩)
    · exact ⟨0, by omega, by rw [hC, hb, Nat.mul_zero], by rw [hw, hm, Nat.mul_zero]⟩
    · exact ⟨1, by omega, by rw [hC, hb, Nat.mul_one], by rw [hw, hm, Nat.mul_one]⟩

/-- **The scale-2 instance (the ×4 chart, 36 states; DI §5)**: the aligned states are exactly the zero state and
`(C, w) = (3, 8)` — carry 3, rows `22` — of mass `35 = 6² − 1`. -/
-- LABEL: NEW (a) at scale 2: the 36-state x4 chart (DI:98-105); kernel `decide`
theorem my16_aligned_two (s : My16State 2) : s.Aligned 2 ↔ (s.C = 0 ∧ s.w = 0) ∨ (s.C = 3 ∧ s.w = 8) := by
  have hg : my16G 2 = 1 := by decide
  have hb : (2 ^ (2:Nat) - 1) / my16G 2 = 3 := by decide
  have hm : (3 ^ (2:Nat) - 1) / my16G 2 = 8 := by decide
  rw [my16_aligned_param 2 (by decide) s]
  constructor
  · rintro ⟨t, ht, hC, hw⟩
    rw [hb] at hC
    rw [hm] at hw
    have : t = 0 ∨ t = 1 := by omega
    rcases this with h | h
    · exact Or.inl ⟨by rw [hC, h, Nat.mul_zero], by rw [hw, h, Nat.mul_zero]⟩
    · exact Or.inr ⟨by rw [hC, h, Nat.mul_one], by rw [hw, h, Nat.mul_one]⟩
  · rintro (⟨hC, hw⟩ | ⟨hC, hw⟩)
    · exact ⟨0, by omega, by rw [hC, hb, Nat.mul_zero], by rw [hw, hm, Nat.mul_zero]⟩
    · exact ⟨1, by omega, by rw [hC, hb, Nat.mul_one], by rw [hw, hm, Nat.mul_one]⟩

/-- The exact counts at the scales where the alignment set is larger than `{zero, top}` (exact, by `decide`):
`g_4 = 5`, `g_6 = 7`; and `g_5 = 1`. -/
-- LABEL: NEW (exact count, kernel `decide`)
theorem my16G_four : my16G 4 = 5 := by decide
-- LABEL: NEW (exact count, kernel `decide`)
theorem my16G_five : my16G 5 = 1 := by decide
-- LABEL: NEW (exact count, kernel `decide`)
theorem my16G_six : my16G 6 = 7 := by decide
-- LABEL: NEW (exact count, kernel `decide`)
theorem my16G_twelve : my16G 12 = 455 := by decide


/-! ## 4. (b) THE ALIGNMENT LAW at the physical scale `k = 2` (the ×4 chart), with the repository's events -/

/-- The event of a cell `(C, d)` of the ×4 chart: the monolith's classifier on the Ω state whose parent cell is
`(C, d)` (the classifier reads only these two coordinates). -/
def my16CellEvent (C d : Nat) : GSTOmegaEvent :=
  gstOmegaEventOfState ⟨0, 0, 0, 0, 0, C, d, 0, 0⟩

/-- The raw SURVIVE law (S2 `gst_omega_event_survive_iff_raw`) on a cell. -/
-- LABEL: RESTATEMENT of S2 `gst_omega_event_survive_iff_raw` on a cell
theorem my16_cellEvent_survive_iff (C d : Nat) :
    my16CellEvent C d = GSTOmegaEvent.survive ↔ d = 2 ∧ (C + 4 * d) % 3 = 2 := by
  unfold my16CellEvent
  rw [gst_omega_event_survive_iff_raw]
  exact Iff.rfl

/-- The raw DESTROY law (S2 `gst_omega_event_destroy_iff_raw`) on a cell. -/
-- LABEL: RESTATEMENT of S2 `gst_omega_event_destroy_iff_raw` on a cell
theorem my16_cellEvent_destroy_iff (C d : Nat) :
    my16CellEvent C d = GSTOmegaEvent.destroy ↔ d = 2 ∧ (C + 4 * d) % 3 ≠ 2 := by
  unfold my16CellEvent
  rw [gst_omega_event_destroy_iff_raw]
  exact Iff.rfl

/-- **(b) THE ALIGNMENT LAW AT THE PHYSICAL SCALE.**  An aligned state of the ×4 chart other than the zero state is
the SURVIVE state `(3, 8)`: carry 3 and rows `22`.  Both of its rows are digit-2 cells whose event is SURVIVE, its
two output rows are again `22` and its outgoing carry is again 3 — the ×4 step renews the state (`rot2 s = s`).
The cascade (the digit two) is present at every row of the line and survives every ×4 step. -/
-- LABEL: NEW (b): QW3 parametrisation `my16_aligned_param` x S2 `gst_omega_event_survive_iff_raw` x own rotations
theorem my16_alignment_law_two (s : My16State 2) (hs : s.Aligned 2) (hz : s.w ≠ 0) :
    s.C = 3 ∧ s.w = 8 ∧ my16CellEvent s.C (s.w % 3) = .survive ∧
      my16CellEvent ((s.C + 4 * (s.w % 3)) / 3) (s.w / 3) = .survive ∧
      (my16Rot2 2 s).w = 8 ∧ (my16Rot2 2 s).C = 3 ∧ my16Rot2 2 s = s := by
  rcases (my16_aligned_two s).1 hs with ⟨_, h1⟩ | ⟨h3, h8⟩
  · exact absurd h1 hz
  · have hs2 : s = ⟨3, 8, by decide, by decide⟩ := My16State.ext h3 h8
    subst hs2
    have e1 : my16CellEvent 3 (8 % 3) = GSTOmegaEvent.survive :=
      (my16_cellEvent_survive_iff _ _).2 ⟨by decide, by decide⟩
    have e2 : my16CellEvent ((3 + 4 * (8 % 3)) / 3) (8 / 3) = GSTOmegaEvent.survive :=
      (my16_cellEvent_survive_iff _ _).2 ⟨by decide, by decide⟩
    have hm : (⟨3, 8, by decide, by decide⟩ : My16State 2).mass 2 = 35 := by decide
    refine ⟨rfl, rfl, e1, e2, ?_, ?_, hs.1⟩
    -- REPAIR (lane run 52932963568): under Mathlib the rewritten numeral goals stay open; close them explicitly.
    · rw [my16Rot2_w, hm] <;> decide
    · rw [my16Rot2_C, hm] <;> decide

/-- The SURVIVE state is the unique state of the ×4 chart whose two rows both SURVIVE (kernel-decided on the 36
states). -/
-- LABEL: NEW (S2 `gst_omega_event_survive_iff_raw` x own cell event; kernel `decide` on the 36 states)
theorem my16_survive_unique (C w : Nat) (hC : C < 4) (hw : w < 9)
    (h0 : my16CellEvent C (w % 3) = .survive)
    (h1 : my16CellEvent ((C + 4 * (w % 3)) / 3) (w / 3) = .survive) : C = 3 ∧ w = 8 := by
  have h : ∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 →
      my16CellEvent C (w % 3) = GSTOmegaEvent.survive →
      my16CellEvent ((C + 4 * (w % 3)) / 3) (w / 3) = GSTOmegaEvent.survive → C = 3 ∧ w = 8 := by decide
  exact h C hC w hw h0 h1

/-- Converse direction of the alignment law: the two-row SURVIVE state is aligned. -/
-- LABEL: NEW (S2 raw SURVIVE law x QW3-derived `my16_aligned_two`)
theorem my16_survive_aligned (C w : Nat) (hC : C < 4) (hw : w < 9)
    (h0 : my16CellEvent C (w % 3) = .survive)
    (h1 : my16CellEvent ((C + 4 * (w % 3)) / 3) (w / 3) = .survive) :
    (⟨C, w, hC, hw⟩ : My16State 2).Aligned 2 := by
  obtain ⟨h3, h8⟩ := my16_survive_unique C w hC hw h0 h1
  subst h3; subst h8
  exact (my16_aligned_two _).2 (Or.inr ⟨rfl, rfl⟩)

/-- The aligned proper state is ACTIVE and mirror-fixed at both rows (the monolith's
`gst_omega_active_mirror_fixed_iff_survive`): the exact form of the candidate "aligned = mirror-fixed SURVIVE". -/
-- LABEL: NEW (b): ET `gst_omega_active_mirror_fixed_iff_survive` x S2 raw law x own alignment law
theorem my16_aligned_mirror_fixed (s : My16State 2) (hs : s.Aligned 2) (hz : s.w ≠ 0) :
    (my16CellEvent s.C (s.w % 3)).Active ∧ (my16CellEvent s.C (s.w % 3)).mirror = my16CellEvent s.C (s.w % 3) ∧
      (my16CellEvent ((s.C + 4 * (s.w % 3)) / 3) (s.w / 3)).Active ∧
      (my16CellEvent ((s.C + 4 * (s.w % 3)) / 3) (s.w / 3)).mirror =
        my16CellEvent ((s.C + 4 * (s.w % 3)) / 3) (s.w / 3) := by
  obtain ⟨_, _, e1, e2, _, _, _⟩ := my16_alignment_law_two s hs hz
  obtain ⟨a1, m1⟩ := (gst_omega_active_mirror_fixed_iff_survive _).2 e1
  obtain ⟨a2, m2⟩ := (gst_omega_active_mirror_fixed_iff_survive _).2 e2
  exact ⟨a1, m1, a2, m2⟩

/-- **COUNTEREXAMPLE to "aligned = mirror-fixed".**  The state `(1, 0)` has both rows NEITHER (hence mirror-fixed:
NEITHER is fixed by the mirror) but is not aligned.  (At scale 2, 14 of the 36 states have both rows mirror-fixed;
only 2 are aligned — exact count in the report.) -/
-- LABEL: NEW (counterexample to "aligned = mirror-fixed"; kernel `decide`)
theorem my16_mirror_fixed_counterexample :
    (my16CellEvent 1 (0 % 3)).mirror = my16CellEvent 1 (0 % 3) ∧
      (my16CellEvent ((1 + 4 * (0 % 3)) / 3) (0 / 3)).mirror = my16CellEvent ((1 + 4 * (0 % 3)) / 3) (0 / 3) ∧
      ¬ (⟨1, 0, by decide, by decide⟩ : My16State 2).Aligned 2 := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  rcases (my16_aligned_two _).1 h with ⟨h0, _⟩ | ⟨h3, _⟩
  · exact absurd h0 (by decide)
  · exact absurd h3 (by decide)

/-- The zero state. -/
def my16Zero (k : Nat) : My16State k := ⟨0, 0, Nat.pow_pos (by decide : 0 < 2), Nat.pow_pos (by decide : 0 < 3)⟩

-- LABEL: NEW (own fixed-sector equation)
theorem my16_zero_aligned (k : Nat) : (my16Zero k).Aligned k := (my16_aligned_iff k _).2 (by
  show (2 ^ k - 1) * 0 = (3 ^ k - 1) * 0
  rw [Nat.mul_zero, Nat.mul_zero])

-- LABEL: NEW (kernel `decide`)
theorem my16_zero_rows : my16CellEvent 0 0 = GSTOmegaEvent.neither := by decide

/-- The Ω orbit of a state under `gstOmegaStep` (the row-by-row evolution of the line). -/
def my16Orbit (A : Nat) : Nat → GSTOmegaState → GSTOmegaState
  | 0, v => v
  | n + 1, v => gstOmegaStep A (my16Orbit A n v)

-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my16Orbit_succ (A n : Nat) (v : GSTOmegaState) :
    my16Orbit A (n + 1) v = gstOmegaStep A (my16Orbit A n v) := rfl

/-- **COUNTEREXAMPLE to "every aligned state's Ω orbit meets a digit-2 cell".**  The zero state is aligned at every
scale (`my16_zero_aligned`), its rows are NEITHER, and its Ω orbit (MY7 `my7Zero`, fixed by every Ω step by
`my7_step_zero`) has parent digit 0 at every step. -/
-- LABEL: NEW (counterexample to "every aligned orbit meets a digit-2 cell"): MY7 `my7Zero` + `my7_step_zero` x own `my16_zero_aligned`
theorem my16_zero_orbit_no_two (A n : Nat) : (my16Orbit A n my7Zero).parentDigit ≠ 2 := by
  have h : ∀ n : Nat, my16Orbit A n my7Zero = my7Zero := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [my16Orbit_succ, ih, my7_step_zero]
  rw [h n]
  decide


/-! ## 5. The cascade signature and the powers of four are never aligned (exact negatives) -/

-- LABEL: NEW (core Lean arithmetic only)
theorem my16_pow_sub_div (a n m : Nat) (h : n ≤ m) (ha : 0 < a) : a ^ m / a ^ n = a ^ (m - n) := by
  obtain ⟨c, hc⟩ : ∃ c, m = n + c := ⟨m - n, by omega⟩
  subst hc
  rw [Nat.add_sub_cancel_left, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.pow_pos ha)]

-- LABEL: NEW (core Lean arithmetic only)
theorem my16_not_dvd_two_pow (n : Nat) : ¬ (3 ∣ 2 ^ n) := by
  induction n with
  | zero => intro h; obtain ⟨c, hc⟩ := h; omega
  | succ n ih =>
    intro h
    rw [Nat.pow_succ] at h
    exact ih (Nat.Coprime.dvd_of_dvd_mul_right (by decide : Nat.Coprime 3 2) h)

/-- The scale-`j` state of the six-world residue of a power of four (QW3 T5 (b), `op114_qw3_six_world_residue`):
its 2-world coordinate is zero and its 3-world coordinate is the ternary residue of `4^K / 2^j`. -/
-- LABEL: NEW (QW3 `op114_qw3_six_world_residue`)
theorem my16_power_state (K j : Nat) (hj : j ≤ 2 * K) (hn : 4 ^ K % 6 ^ j < 6 ^ j) :
    (my16OfMass j (4 ^ K % 6 ^ j) hn).C = 0 ∧
      (my16OfMass j (4 ^ K % 6 ^ j) hn).w = (4 ^ K / 2 ^ j) % 3 ^ j := by
  constructor
  · show (4 ^ K % 6 ^ j) % 2 ^ j = 0
    rw [op114_qw3_six_world_residue K j hj]
    exact Nat.mul_mod_right _ _
  · show (4 ^ K % 6 ^ j) / 2 ^ j = (4 ^ K / 2 ^ j) % 3 ^ j
    rw [op114_qw3_six_world_residue K j hj]
    exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))

/-- **NO POWER OF FOUR IS AN ALIGNED STATE.**  For `1 ≤ j ≤ 2K` the six-world residue `4^K mod 6^j` is never the
mass of an aligned state at scale `j`: the 2-world coordinate of a power of four is zero, and the only aligned state
with 2-world coordinate zero is the zero state, whose mass is not a residue of `4^K`. -/
-- LABEL: NEW (QW3 `op114_qw3_six_world_residue` x QW3 `op114_qw3_four_pow_eq_two_pow` x own `my16_aligned_iff`)
theorem my16_power_not_aligned (K j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ 2 * K) :
    ¬ (my16OfMass j (4 ^ K % 6 ^ j) (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 6)))).Aligned j := by
  have hn : 4 ^ K % 6 ^ j < 6 ^ j := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 6))
  intro h
  have hs := my16_power_state K j hj hn
  have he := (my16_aligned_iff j _).1 h
  rw [hs.1, Nat.mul_zero] at he
  have h1 : 0 < 2 ^ j - 1 := by have := my16_two_pow_ge j hj1; omega
  have hw : (my16OfMass j (4 ^ K % 6 ^ j) hn).w = 0 :=
    (Nat.mul_eq_zero.1 he).resolve_left (Nat.ne_of_gt h1)
  rw [hs.2] at hw
  have hd : 3 ^ j ∣ 4 ^ K / 2 ^ j := Nat.dvd_of_mod_eq_zero hw
  rw [op114_qw3_four_pow_eq_two_pow, my16_pow_sub_div 2 j (2 * K) hj (by decide : 0 < 2)] at hd
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h3j : 3 ∣ 3 ^ j := by
    rw [hi, Nat.pow_succ]
    exact ⟨3 ^ i, Nat.mul_comm (3 ^ i) 3⟩
  exact my16_not_dvd_two_pow (2 * K - j) (Nat.dvd_trans h3j hd)

/-- The tower coefficient `GSTTowerFire.c` (DI "cascade") is the monolith's `c` at every level `≥ 1`, through the
three LTE laws of S6. -/
-- LABEL: NEW (S6 `op114_s6_direct_lteCoeff_eq_tower` x `op114_s6_direct_lteCoeff_eq_canonical` x `op114_s6_monolith_c_eq_canonical`)
theorem my16_tower_eq_monolith (j : Nat) (hj : 1 ≤ j) : GSTTowerFire.c j = c j :=
  (op114_s6_direct_lteCoeff_eq_tower j).symm.trans
    ((op114_s6_direct_lteCoeff_eq_canonical j).trans (op114_s6_monolith_c_eq_canonical j hj).symm)

/-- The bridge signature of the cascade at every level: `c j ≡ 7 (mod 9)` (the monolith's `c_mod9_all`), read on
the tower coefficient. -/
-- LABEL: NEW (S6 chain above x ET `c_mod9_all`)
theorem my16_cascade_signature (j : Nat) (hj : 1 ≤ j) : GSTTowerFire.c j % 9 = 7 := by
  rw [my16_tower_eq_monolith j hj]
  obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  subst hk
  exact c_mod9_all k

/-- The projections of a state of a mass (definitional). -/
-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my16OfMass_C (k n : Nat) (hn : n < 6 ^ k) : (my16OfMass k n hn).C = n % 2 ^ k := rfl
-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my16OfMass_w (k n : Nat) (hn : n < 6 ^ k) : (my16OfMass k n hn).w = n / 2 ^ k := rfl

/-- The cascade signature `7 = 21₃` read as a scale-2 state is `(C, w) = (3, 1)` of mass 7. -/
-- LABEL: NEW (S6 chain x ET `c_mod9_all` x own mixed-radix reading)
theorem my16_cascade_state (j : Nat) (hj : 1 ≤ j) (h : GSTTowerFire.c j % 9 < 6 ^ 2) :
    (my16OfMass 2 (GSTTowerFire.c j % 9) h).C = 3 ∧ (my16OfMass 2 (GSTTowerFire.c j % 9) h).w = 1 := by
  rw [my16OfMass_C, my16OfMass_w, my16_cascade_signature j hj]
  decide

-- LABEL: NEW (S6 chain x ET `c_mod9_all`)
theorem my16_cascade_bound (j : Nat) (hj : 1 ≤ j) : GSTTowerFire.c j % 9 < 6 ^ 2 := by
  rw [my16_cascade_signature j hj]; decide

/-- **THE CASCADE IS NOT AT THE ALIGNMENT POINT.**  The state of the cascade signature is not aligned (its fixed-sector
equation would read `3·1 = 8·3`). -/
-- LABEL: NEW (S6 chain x ET `c_mod9_all` x own `my16_aligned_iff`)
theorem my16_cascade_not_aligned (j : Nat) (hj : 1 ≤ j) :
    ¬ (my16OfMass 2 (GSTTowerFire.c j % 9) (my16_cascade_bound j hj)).Aligned 2 := by
  intro h
  have he := (my16_aligned_iff 2 _).1 h
  rw [my16OfMass_w, my16OfMass_C, my16_cascade_signature j hj] at he
  exact absurd he (by decide)

/-- The cascade signature lies in the ALT− two-cycle of the mass rotation (DI:116-117 `(0,7) <-> (3,1)`, masses
`28 <-> 7`): the rotation sends mass 7 to mass 28 and back. -/
-- LABEL: NEW (DI:116-117 ALT- cycle, first Lean form; kernel `decide`)
theorem my16_cascade_cycle :
    my16Rot2 2 (my16OfMass 2 7 (by decide)) = my16OfMass 2 28 (by decide) ∧
      my16Rot2 2 (my16OfMass 2 28 (by decide)) = my16OfMass 2 7 (by decide) := by
  constructor
  · apply My16State.ext
    · decide
    · decide
  · apply My16State.ext
    · decide
    · decide

-- LABEL: NEW (DI:116-117: the ALT- cycle is disjoint from the alignment; kernel `decide`)
theorem my16_mass_seven_not_aligned : ¬ (my16OfMass 2 7 (by decide)).Aligned 2 ∧
    ¬ (my16OfMass 2 28 (by decide)).Aligned 2 := by
  constructor <;> intro h <;> have he := (my16_aligned_iff 2 _).1 h <;> exact absurd he (by decide)

/-! ## 6. The mass rotation at scale 2 (DI §6, L115-L122): the exact orbit facts -/

/-- The mass rotation at scale 2 in the DI form `m' ≡ 4m (mod 35)`. -/
-- LABEL: RESTATEMENT of own `my16_rot2_mass` at k = 2 (DI:101 `m' ≡ 4m (mod 35)`)
theorem my16_two_mass_rotation (s : My16State 2) :
    4 * s.mass 2 = (my16Rot2 2 s).mass 2 + 35 * (s.mass 2 / 9) := by
  have h := my16_rot2_mass 2 s
  have h1 : (2:Nat) ^ 2 = 4 := rfl
  have h2 : (6:Nat) ^ 2 - 1 = 35 := rfl
  have h3 : (3:Nat) ^ 2 = 9 := rfl
  rw [h1, h2, h3] at h
  exact h

/-- The aligned states have masses 0 and `35 = 6² − 1`. -/
-- LABEL: NEW (QW3-derived `my16_aligned_two`; kernel `decide`)
theorem my16_aligned_two_mass (s : My16State 2) (hs : s.Aligned 2) : s.mass 2 = 0 ∨ s.mass 2 = 35 := by
  rcases (my16_aligned_two s).1 hs with ⟨h0, h1⟩ | ⟨h3, h8⟩
  · rw [my16_mass_eq, h0, h1]; decide
  · rw [my16_mass_eq, h3, h8]; decide

/-- Six rotations return every mass to itself (DI:121 "six return to alignment"): `4^6 = 1 + 117·35`. -/
-- LABEL: RESTATEMENT of DI:121 "six return to alignment" (prose; first Lean form)
theorem my16_two_six_return (m : Nat) : (4 ^ 6 * m) % 35 = m % 35 := by
  have h : (4:Nat) ^ 6 = 1 + 35 * 117 := by decide
  rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Three rotations multiply by `−6` (DI:121 "three rotations give bridge factor −6"): `4^3 + 6 = 2·35`. -/
-- LABEL: RESTATEMENT of DI:121 "three rotations give bridge factor -6" (prose; first Lean form)
theorem my16_two_half_cycle : (4:Nat) ^ 3 + 6 = 2 * 35 := by decide

/-- The masses that are multiples of 7 return after two rotations (DI:116-117: the 7-sector has the 2-cycles). -/
-- LABEL: RESTATEMENT of DI:116-117 / L122 (the 7-sector; prose, first Lean form)
theorem my16_two_sector_seven (m : Nat) (hm : 7 ∣ m) : (4 ^ 2 * m) % 35 = m % 35 := by
  obtain ⟨t, rfl⟩ := hm
  have h : (4:Nat) ^ 2 * 7 = 112 := by decide
  rw [← Nat.mul_assoc, h]
  have h2 : (112:Nat) * t = 7 * t + 35 * (3 * t) := by rw [← Nat.mul_assoc]; omega
  rw [h2, Nat.add_mul_mod_self_left]

/-- The masses that are multiples of 5 return after three rotations (DI:122: the half-cycle fixed sector factors
through 5). -/
-- LABEL: RESTATEMENT of DI:122 (the half-cycle fixed sector factors through 5; prose, first Lean form)
theorem my16_two_sector_five (m : Nat) (hm : 5 ∣ m) : (4 ^ 3 * m) % 35 = m % 35 := by
  obtain ⟨t, rfl⟩ := hm
  have h : (4:Nat) ^ 3 * 5 = 320 := by decide
  rw [← Nat.mul_assoc, h]
  have h2 : (320:Nat) * t = 5 * t + 35 * (9 * t) := by rw [← Nat.mul_assoc]; omega
  rw [h2, Nat.add_mul_mod_self_left]

/-- The only mass below 35 fixed by the rotation is 0 (kernel-decided): the fixed masses are 0 and 35. -/
-- LABEL: NEW (DI:119 "mass 35 is fixed SURVIVE" in mass form; kernel `decide`)
theorem my16_two_fixed_mass : ∀ m : Nat, m < 35 → (4 * m) % 35 = m → m = 0 := by decide

/-! ## 7. The top aligned state at every scale, and the quiet aligned counterexample -/

-- LABEL: NEW (own fixed-sector equation)
theorem my16_top_aligned (k : Nat) : (⟨2 ^ k - 1, 3 ^ k - 1, Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide : 0 < 1),
    Nat.sub_lt (Nat.pow_pos (by decide : 0 < 3)) (by decide : 0 < 1)⟩ : My16State k).Aligned k := by
  rw [my16_aligned_iff]
  exact Nat.mul_comm _ _

/-- Every row of the block `3^k − 1 = 22…2₃` carries the digit two. -/
-- LABEL: NEW (core Lean arithmetic)
theorem my16_top_digits (k p : Nat) (hp : p < k) : digit3 (3 ^ k - 1) p = 2 := by
  obtain ⟨q, hq⟩ : ∃ q, k = p + q := ⟨k - p, by omega⟩
  have hqpos : 0 < q := by omega
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hsplit : 3 ^ k - 1 = 3 ^ p * (3 ^ q - 1) + (3 ^ p - 1) := by
    have hpow : 3 ^ k = 3 ^ p * 3 ^ q := by rw [hq, Nat.pow_add]
    have hppos : 0 < 3 ^ p := Nat.pow_pos (by decide : 0 < 3)
    have hqpos' : 0 < 3 ^ q := Nat.pow_pos (by decide : 0 < 3)
    have hCA : 3 ^ p ≤ 3 ^ p * 3 ^ q := Nat.le_mul_of_pos_right _ hqpos'
    rw [hpow, Nat.mul_sub]
    omega
  have hdiv : (3 ^ k - 1) / 3 ^ p = 3 ^ q - 1 := by
    have hppos : 0 < 3 ^ p := Nat.pow_pos (by decide : 0 < 3)
    rw [hsplit, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 3)), Nat.div_eq_of_lt (Nat.sub_lt hppos (by decide : 0 < 1)),
      Nat.add_zero]
  show (3 ^ k - 1) / 3 ^ p % 3 = 2
  rw [hdiv]
  have hq1 : 3 ^ q = 3 * 3 ^ r := by rw [hr, Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 3 ^ r := Nat.pow_pos (by decide : 0 < 3)
  have h3 : 3 ^ q - 1 = 3 * (3 ^ r - 1) + 2 := by
    rw [hq1, Nat.mul_sub]
    omega
  rw [h3, Nat.mul_add_mod]

/-- **COUNTEREXAMPLE (exact, kernel-decided).**  At scale 12 the state `(C, w) = (225, 29200)` is aligned and its
block `29200 = 111100111100₃` has NO digit two.  "Every aligned state's line carries the cascade (digit two)" is
therefore false beyond the scales with `g = 1` (the first such scale is 12). -/
-- LABEL: NEW (counterexample to "every aligned line carries digit two"; kernel `decide`)
theorem my16_quiet_aligned_twelve :
    (⟨225, 29200, by decide, by decide⟩ : My16State 12).Aligned 12 ∧
      ∀ p : Nat, p < 12 → digit3 29200 p ≠ 2 := by
  constructor
  · rw [my16_aligned_iff]
    decide
  · decide

/-- Digit reconstruction (through QW3's prefix-digit law `op114_qw3_digit_of_residue`): a number below `3^n` whose
digits are all 2 is `3^n − 1`. -/
-- LABEL: NEW (QW3 `op114_qw3_digit_of_residue` x core induction)
theorem my16_all_two_digits (n : Nat) (w : Nat) (hw : w < 3 ^ n) (hall : ∀ p : Nat, p < n → digit3 w p = 2) :
    w = 3 ^ n - 1 := by
  have hrec : ∀ (m : Nat) (v : Nat), v < 3 ^ m → (∀ p : Nat, p < m → digit3 v p = 2) → v = 3 ^ m - 1 := by
    intro m
    induction m with
    | zero => intro v hv _; rw [Nat.pow_zero] at hv ⊢; omega
    | succ m ih =>
      intro v hv hall
      have hlt : v / 3 ^ m < 3 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (n := m) (by decide : 0 < 3))).2 (by
        rw [Nat.mul_comm, ← Nat.pow_succ]; exact hv)
      have hq : v / 3 ^ m = 2 := by
        have h := hall m (by omega)
        rw [show digit3 v m = (v / 3 ^ m) % 3 from rfl, Nat.mod_eq_of_lt hlt] at h
        exact h
      have hmod : ∀ p : Nat, p < m → digit3 (v % 3 ^ m) p = 2 := by
        intro p hp
        rw [op114_qw3_digit_of_residue v m p hp]
        exact hall p (by omega)
      have ih' := ih (v % 3 ^ m) (Nat.mod_lt _ (Nat.pow_pos (n := m) (by decide : 0 < 3))) hmod
      have hsplit : v = 3 ^ m * (v / 3 ^ m) + v % 3 ^ m := (Nat.div_add_mod v (3 ^ m)).symm
      rw [hq, ih'] at hsplit
      have hpow : 3 ^ (m + 1) = 3 ^ m * 3 := Nat.pow_succ 3 m
      rw [hpow] at hv
      omega
  exact hrec n w hw hall

/-- The all-2s block is the only aligned block whose every row is a digit-two row: an aligned state whose block
carries digit two at every row `p < k` is the top state. -/
-- LABEL: NEW (QW3 `op114_qw3_digit_of_residue` x own `my16_aligned_iff`)
theorem my16_top_unique (k : Nat) (s : My16State k) (hs : s.Aligned k)
    (h2 : ∀ p : Nat, p < k → digit3 s.w p = 2) : s.w = 3 ^ k - 1 ∧ s.C = 2 ^ k - 1 := by
  have hw : s.w = 3 ^ k - 1 := my16_all_two_digits k s.w s.hw h2
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    have hC : s.C < 2 ^ 0 := s.hC
    rw [Nat.pow_zero] at hC
    exact ⟨hw, by omega⟩
  have he := (my16_aligned_iff k s).1 hs
  rw [hw, Nat.mul_comm (2 ^ k - 1) (3 ^ k - 1)] at he
  have h3k := my16_three_pow_ge k (by omega)
  have hpos : 0 < 3 ^ k - 1 := by omega
  exact ⟨hw, Nat.eq_of_mul_eq_mul_left hpos he.symm⟩


/-! ## 8. The aligned line: the ×4 chart of the all-2s sheet (QW3's row criterion) -/

-- LABEL: NEW (core Lean arithmetic only)
theorem my16_pow_zero_sub (x : Nat) : x ^ 0 - 1 = 0 := by rw [Nat.pow_zero]

/-- The residue of the all-2s sheet below row `p ≤ n` is `3^p − 1`. -/
-- LABEL: NEW (core Lean arithmetic only)
theorem my16_all_two_mod (n p : Nat) (hp : p ≤ n) : (3 ^ n - 1) % 3 ^ p = 3 ^ p - 1 := by
  obtain ⟨q, hq⟩ : ∃ q, n = p + q := ⟨n - p, by omega⟩
  have hppos : 0 < 3 ^ p := Nat.pow_pos (by decide : 0 < 3)
  have hsplit : 3 ^ n - 1 = 3 ^ p * (3 ^ q - 1) + (3 ^ p - 1) := by
    have hpow : 3 ^ n = 3 ^ p * 3 ^ q := by rw [hq, Nat.pow_add]
    have hqpos : 0 < 3 ^ q := Nat.pow_pos (by decide : 0 < 3)
    have hCA : 3 ^ p ≤ 3 ^ p * 3 ^ q := Nat.le_mul_of_pos_right _ hqpos
    rw [hpow, Nat.mul_sub]
    omega
  rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hppos (by decide : 0 < 1))]

-- LABEL: NEW (core Lean arithmetic; `carry4`)
theorem my16_all_two_carry_zero (n : Nat) : carry4 (3 ^ n - 1) 0 = 0 := by
  show (4 * ((3 ^ n - 1) % 3 ^ 0)) / 3 ^ 0 = 0
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]

-- LABEL: NEW (core Lean arithmetic; `carry4`)
theorem my16_all_two_carry_one (n : Nat) (hn : 1 ≤ n) : carry4 (3 ^ n - 1) 1 = 2 := by
  have h := my16_all_two_mod n 1 hn
  rw [Nat.pow_one] at h
  show (4 * ((3 ^ n - 1) % 3 ^ 1)) / 3 ^ 1 = 2
  rw [Nat.pow_one, h]

-- LABEL: NEW (core Lean arithmetic; `carry4`)
theorem my16_all_two_carry (n p : Nat) (hp2 : 2 ≤ p) (hp : p ≤ n) : carry4 (3 ^ n - 1) p = 3 := by
  have h := my16_all_two_mod n p hp
  have hppos : 0 < 3 ^ p := Nat.pow_pos (by decide : 0 < 3)
  have hp2' : 4 ≤ 3 ^ p := by
    calc (4:Nat) ≤ 3 ^ 2 := by decide
      _ ≤ 3 ^ p := Nat.pow_le_pow_right (n := 3) (by decide : (3:Nat) > 0) (by omega)
  have hsplit : 4 * (3 ^ p - 1) = 3 ^ p * 3 + (3 ^ p - 4) := by omega
  show (4 * ((3 ^ n - 1) % 3 ^ p)) / 3 ^ p = 3
  rw [h, hsplit, Nat.mul_add_div hppos, Nat.div_eq_of_lt (Nat.sub_lt hppos (by decide : 0 < 4)), Nat.add_zero]

/-- **THE ALIGNED LINE.**  For the all-2s sheet `3^n − 1` (`n ≥ 3`) — the sheet whose windows at rows `2 ≤ p` are
the aligned SURVIVE state `(3, 8)` — the ×4 chart (QW3's row criterion) writes a digit two at row 0 and at every
row `2 ≤ p < n`; row 1 is the single DESTROY row.  The cascade (digit two) is present at every row of this line. -/
-- LABEL: NEW (b): QW3 `op114_qw3_row_criterion` x GSTU2DEventTransport `HappyCell` (through `op114_qw3_twoCell`) x own `my16_top_digits`
theorem my16_all_two_image (n p : Nat) (hn : 3 ≤ n) (hp : p < n) :
    digit3 (4 * (3 ^ n - 1)) p = 2 ↔ p ≠ 1 := by
  rw [op114_qw3_row_criterion, my16_top_digits n p hp]
  rcases Nat.lt_or_ge p 2 with h2 | h2
  · rcases Nat.eq_zero_or_pos p with h0 | h1
    · subst h0
      rw [my16_all_two_carry_zero]
      exact ⟨fun _ => by decide, fun _ => Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · have hp1 : p = 1 := by omega
      subst hp1
      rw [my16_all_two_carry_one n (by omega)]
      constructor
      · rintro (⟨_, hc⟩ | ⟨hc, _⟩ | ⟨hc, _⟩) <;> omega
      · intro h; exact absurd h (by decide)
  · rw [my16_all_two_carry n p (by omega) (by omega)]
    exact ⟨fun _ => by omega, fun _ => Or.inl ⟨rfl, Or.inr rfl⟩⟩

/-! ## 9. (c) Transport of the alignment along divisibility of the scale -/

/-- The repetition factor `σ_x(k, d) = (x^(k·d) − 1)/(x^k − 1) = 1 + x^k + … + x^(k(d−1))`. -/
def my16Sigma (x k d : Nat) : Nat := (x ^ (k * d) - 1) / (x ^ k - 1)

-- LABEL: NEW (core Lean arithmetic; geometric factor)
theorem my16_sigma_mul (x k d : Nat) (hx : 2 ≤ x) (hk : 1 ≤ k) :
    (x ^ k - 1) * my16Sigma x k d = x ^ (k * d) - 1 := by
  have hxk : 2 ≤ x ^ k := by
    calc (2:Nat) ≤ x ^ 1 := by rw [Nat.pow_one]; exact hx
      _ ≤ x ^ k := Nat.pow_le_pow_right (n := x) (by omega : (0:Nat) < x) hk
  have hxk1 : 0 < x ^ k - 1 := by omega
  induction d with
  | zero => simp [my16Sigma]
  | succ d ih =>
    have hstep : x ^ (k * (d + 1)) - 1 = (x ^ k - 1) * (x ^ k * my16Sigma x k d) + (x ^ k - 1) := by
      have hpow : x ^ (k * (d + 1)) = x ^ (k * d) * x ^ k := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have hA : 0 < x ^ (k * d) := Nat.pow_pos (by omega : 0 < x)
      have hCA : x ^ k ≤ x ^ k * x ^ (k * d) := Nat.le_mul_of_pos_right _ hA
      have e : (x ^ k - 1) * (x ^ k * my16Sigma x k d) = x ^ k * ((x ^ k - 1) * my16Sigma x k d) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hpow, Nat.mul_comm (x ^ (k * d)) (x ^ k), e, ih, Nat.mul_sub]
      omega
    rw [my16Sigma, hstep, Nat.mul_add_div hxk1, Nat.div_self hxk1, Nat.mul_add, Nat.mul_one]

/-- Block repetition at scale `k → k·d`: the 2-world coordinate `C ↦ C·σ₂` and the 3-world block `w ↦ w·σ₃`
(the block `w` repeated `d` times). -/
def my16Rep (k d : Nat) (s : My16State k) (hk : 1 ≤ k) : My16State (k * d) :=
  ⟨s.C * my16Sigma 2 k d, s.w * my16Sigma 3 k d, by
    have h := my16_sigma_mul 2 k d (by decide) hk
    have hle : s.C * my16Sigma 2 k d ≤ (2 ^ k - 1) * my16Sigma 2 k d :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt s.hC)
    have hpow : 0 < 2 ^ (k * d) := Nat.pow_pos (by decide : 0 < 2)
    rw [h] at hle
    exact my16_lt_of_le _ _ _ hle rfl (by omega), by
    have h := my16_sigma_mul 3 k d (by decide) hk
    have hle : s.w * my16Sigma 3 k d ≤ (3 ^ k - 1) * my16Sigma 3 k d :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt s.hw)
    have hpow : 0 < 3 ^ (k * d) := Nat.pow_pos (by decide : 0 < 3)
    rw [h] at hle
    exact my16_lt_of_le _ _ _ hle rfl (by omega)⟩

/-- **(c) THE TRANSPORT LAW.**  Block repetition carries every aligned state at scale `k` to an aligned state at
scale `k·d` (every `d`), and it is injective. -/
-- LABEL: NEW (c): the transport law along divisibility of the scale
theorem my16_rep_aligned (k d : Nat) (hk : 1 ≤ k) (s : My16State k) (hs : s.Aligned k) :
    (my16Rep k d s hk).Aligned (k * d) := by
  have he := (my16_aligned_iff k s).1 hs
  have h2 := my16_sigma_mul 2 k d (by decide) hk
  have h3 := my16_sigma_mul 3 k d (by decide) hk
  rw [my16_aligned_iff]
  show (2 ^ (k * d) - 1) * (s.w * my16Sigma 3 k d) = (3 ^ (k * d) - 1) * (s.C * my16Sigma 2 k d)
  rw [← h2, ← h3]
  have e1 : (2 ^ k - 1) * my16Sigma 2 k d * (s.w * my16Sigma 3 k d) =
      (2 ^ k - 1) * s.w * (my16Sigma 2 k d * my16Sigma 3 k d) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have e2 : (3 ^ k - 1) * my16Sigma 3 k d * (s.C * my16Sigma 2 k d) =
      (3 ^ k - 1) * s.C * (my16Sigma 2 k d * my16Sigma 3 k d) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, he, e2]

-- LABEL: NEW (core Lean arithmetic)
theorem my16_sigma_pos (x k d : Nat) (hx : 2 ≤ x) (hk : 1 ≤ k) (hd : 1 ≤ d) : 0 < my16Sigma x k d := by
  have h := my16_sigma_mul x k d hx hk
  have hxk : (2:Nat) ≤ x ^ k := by
    calc (2:Nat) ≤ x ^ 1 := by rw [Nat.pow_one]; exact hx
      _ ≤ x ^ k := Nat.pow_le_pow_right (n := x) (by omega : (0:Nat) < x) hk
  have hkd : k ≤ k * d := Nat.le_mul_of_pos_right k (by omega : 0 < d)
  have hxkd : (2:Nat) ≤ x ^ (k * d) :=
    Nat.le_trans hxk (Nat.pow_le_pow_right (n := x) (by omega : (0:Nat) < x) hkd)
  exact my16_pos_of_div _ _ (by omega) (by omega) ⟨_, h.symm⟩

-- LABEL: NEW (c): the transport is injective (d ≥ 1)
theorem my16_rep_injective (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d) (s t : My16State k)
    (h : my16Rep k d s hk = my16Rep k d t hk) : s = t := by
  have h2 : 0 < my16Sigma 2 k d := my16_sigma_pos 2 k d (by decide) hk hd
  have h3 : 0 < my16Sigma 3 k d := my16_sigma_pos 3 k d (by decide) hk hd
  have hC : s.C * my16Sigma 2 k d = t.C * my16Sigma 2 k d := congrArg My16State.C h
  have hw : s.w * my16Sigma 3 k d = t.w * my16Sigma 3 k d := congrArg My16State.w h
  rw [Nat.mul_comm s.C, Nat.mul_comm t.C] at hC
  rw [Nat.mul_comm s.w, Nat.mul_comm t.w] at hw
  exact My16State.ext (Nat.eq_of_mul_eq_mul_left h2 hC) (Nat.eq_of_mul_eq_mul_left h3 hw)

/-- **The zero-padding embedding does NOT transport alignment**: the scale-2 SURVIVE state `(3, 8)` is not aligned
at scale 3 (its fixed-sector equation reads `7·8 = 26·3`). -/
-- LABEL: NEW (counterexample: the zero-padding k -> k+1 does not transport alignment; kernel `decide`)
theorem my16_pad_not_aligned : ¬ (⟨3, 8, by decide, by decide⟩ : My16State 3).Aligned 3 := by
  rw [my16_aligned_iff]
  decide

/-- The mass rotation at the next scale (the exact shift `m'' ≡ 2^(k+1) m' (mod 6^(k+1) − 1)`). -/
-- LABEL: RESTATEMENT of own `my16_rot2_mass` at scale k+1
theorem my16_rot2_mass_next (k : Nat) (s : My16State (k + 1)) :
    2 ^ (k + 1) * s.mass (k + 1) = (my16Rot2 (k + 1) s).mass (k + 1) + (6 ^ (k + 1) - 1) * (s.mass (k + 1) / 3 ^ (k + 1)) :=
  my16_rot2_mass (k + 1) s

#print axioms My16State.ext
#print axioms my16_six_eq_product
#print axioms my16_bound_aux
#print axioms my16_mass_lt
#print axioms my16_ofMass_mass
#print axioms my16_state_bijection
#print axioms my16_recoordinate_raw
#print axioms my16_mass_eq
#print axioms my16Rot2_C
#print axioms my16Rot2_w
#print axioms my16Rot3_C
#print axioms my16Rot3_w
#print axioms my16Rot2_mass_val
#print axioms my16_recoordinate
#print axioms my16_rot3_recoordinate
#print axioms my16_shift_aux
#print axioms my16_rot2_mass
#print axioms my16_rot3_mass
#print axioms my16_C_lt
#print axioms my16_rot2_rot3
#print axioms my16_rot3_rot2
#print axioms my16_aligned_iff_rot2
#print axioms my16_aligned_iff_rot3
#print axioms my16_fixed_sectors_equal
#print axioms my16_aligned_iff_intersection
#print axioms my16_aligned_iff
#print axioms my16_param_aux
#print axioms my16_pos_of_div
#print axioms my16_two_pow_ge
#print axioms my16_three_pow_ge
#print axioms my16_lt_of_le
#print axioms my16_g_pos
#print axioms my16_aligned_param
#print axioms my16AlignedOfIndex_aligned
#print axioms my16_aligned_eq_index
#print axioms my16_aligned_one
#print axioms my16_aligned_two
#print axioms my16G_four
#print axioms my16G_five
#print axioms my16G_six
#print axioms my16G_twelve
#print axioms my16_cellEvent_survive_iff
#print axioms my16_cellEvent_destroy_iff
#print axioms my16_alignment_law_two
#print axioms my16_survive_unique
#print axioms my16_survive_aligned
#print axioms my16_aligned_mirror_fixed
#print axioms my16_mirror_fixed_counterexample
#print axioms my16_zero_aligned
#print axioms my16_zero_rows
#print axioms my16Orbit_succ
#print axioms my16_zero_orbit_no_two
#print axioms my16_pow_sub_div
#print axioms my16_not_dvd_two_pow
#print axioms my16_power_state
#print axioms my16_power_not_aligned
#print axioms my16_tower_eq_monolith
#print axioms my16_cascade_signature
#print axioms my16OfMass_C
#print axioms my16OfMass_w
#print axioms my16_cascade_state
#print axioms my16_cascade_bound
#print axioms my16_cascade_not_aligned
#print axioms my16_cascade_cycle
#print axioms my16_mass_seven_not_aligned
#print axioms my16_two_mass_rotation
#print axioms my16_aligned_two_mass
#print axioms my16_two_six_return
#print axioms my16_two_half_cycle
#print axioms my16_two_sector_seven
#print axioms my16_two_sector_five
#print axioms my16_two_fixed_mass
#print axioms my16_top_aligned
#print axioms my16_top_digits
#print axioms my16_quiet_aligned_twelve
#print axioms my16_all_two_digits
#print axioms my16_top_unique
#print axioms my16_pow_zero_sub
#print axioms my16_all_two_mod
#print axioms my16_all_two_carry_zero
#print axioms my16_all_two_carry_one
#print axioms my16_all_two_carry
#print axioms my16_all_two_image
#print axioms my16_sigma_mul
#print axioms my16_rep_aligned
#print axioms my16_sigma_pos
#print axioms my16_rep_injective
#print axioms my16_pad_not_aligned
#print axioms my16_rot2_mass_next
