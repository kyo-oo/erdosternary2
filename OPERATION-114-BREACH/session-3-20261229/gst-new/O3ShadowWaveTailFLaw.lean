import ErdosTernary2
import GSTGraphV2OmegaWaveLaw
import GSTClimbInfiniteFamily
import GSTInfiniteFourPowerNavigation
import GSTU2DEventTransport
import GSTFourPowerDirectResidue

/-!
Operation 114, seat O3 (wave 20): BOSS'S Ω SHADOW WAVE TAIL AS A PER-EXPONENT STATEMENT — the arithmetic meaning of
`omegaShadowTailF`, its residue-class structure, and what the shadow wave buys over the climb.
Repository mathematics only: Boss's `GSTGraphV2OmegaWaveLaw.lean` (the Ω-shadow tail `omegaShadowTailF`, the terminal
input `four_power_omega_shadow_wave_tailF`, the Ω-cut factorization, the observer law, the second-order cut word law and
its binomial trits), `GSTFourPowerDirectResidue.lean` (the LTE mean `lteCoeff`), `GSTClimbInfiniteFamily.lean` (the
Cantorian core), `GSTInfiniteFourPowerNavigation.lean` (the climb), `GSTU2DEventTransport.lean` (the Happy cell) and
`GSTGraphV2InfiniteControl.lean` (the prefix-slice socket).
THE TARGET IS NOT PROVED HERE: the terminal input `four_power_omega_shadow_wave_tailF`, the climb and residual
termination stay open.  Everything below is a reading of the terminal input's hypothesis, kernel-certified.
- §0 THE ARITHMETIC READINGS.  Two lemmas read a row of a power through a residue window: a trit is two exactly when
  its window residue lies in the top third (`op114_o3_window`), and every row of `4^(3^s * core)` above the cut is a
  row of the cut word (`op114_o3_slice`).
- §1 THE ARITHMETIC MEANING.  `omegaShadowTailF K` IS the shadow window: `K = 3^s * core` with the core in the
  sheet's shadow classes (core ≡ 4 [9] at every sheet, ≡ 1 [9] at sheet zero, ≡ 7 [9] above sheet zero) and the power
  `4^K` carrying NO ternary digit two at rows `1 .. 2s+3` (at EVERY row when `s = 0`).  Every clause of Boss's
  definition is one row of that window: (B) is row `2s+2`, (C)/(D) are row `2s+3`, (F) are rows `s+3 .. 2s+1`,
  (E) is every row `≥ 3` of the sheet-zero cycle.  At sheet zero the window is the whole power: there
  `omegaShadowTailF K` IS `CantorianPower K`; at every sheet a Cantorian exponent is a shadow-window exponent.
- §2 THE RESIDUE CLASSES.  Above sheet zero the window is decided by the core modulo `3^(s+3)`: the transport law.
  Kernel-decided representatives (exponents ≤ 256): eight sheet-one classes modulo 243 (`K ≡ 12, 75, 93, 120, 129,
  201, 210, 237`) and two sheet-two classes modulo 2187 (`36, 63`); the sheet-one list is COMPLETE (a sheet-one exponent satisfies `omegaShadowTailF` iff its residue mod 243 is one of the
  eight).  Sheet zero is not decided by any modulus: its holders found by the census (`K ≤ 10^6`) are exactly `1, 4`.
- §3 WHAT THE SHADOW WAVE BUYS OVER THE CLIMB.  The climb (pair demand, every exponent ≥ 8) implies the terminal input
  (digit demand, shadow window, exponents > 500); on a shadow-window exponent above sheet zero the climb's gate and
  the terminal input's witness both sit ABOVE the window — the climb pays a Happy cell there, the terminal input only
  a digit two.
Tactics: exact, apply, refine, intro, obtain, rcases, exfalso, rw, omega, `by decide` on closed numerals
(exponents ≤ 240; `lteCoeff s` for `s ≤ 3`; one bounded `Fin 81` decision) and `Nat` division lemmas of core.
No sorry / admit / axiom / native_decide / set_option.
-/

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GSTClimbInfiniteFamily (CantorianPower)
open GSTInfiniteFourPowerNavigation (four_power_happy_climb)
open GSTFourPowerDirectResidue (lteCoeff lteCoeff_mod3_one)
open GSTGraphV2InfiniteControl (prefix_slice_digit_exact)
open GSTGraphV2OmegaWaveLaw (omegaCutWord omegaShadowTailF four_power_omega_shadow_wave_tailF
  omega_cut_factor omega_cut_digit omega_cut_prefix_one omega_cut_word_mod9 omega_level2_digit
  omega_row2_digit_two omega_three_free_decomposition omega_cut_word_mod_pow2 digit3_window
  omega_observed_digit omega_cut_word_full3 omega_binom_mod9_four omega_binom_mod9_seven
  omega_mul_mod9_six omega_mul_mod9_three omega_powmul_mod_cubed)

/-! ## §0 Two arithmetic readings of the shadow window -/

/-- The top trit of a window: for `X < 3m` the quotient `X / m` is two exactly when `X` lies in the top third of its
window.  LABEL: NEW (arithmetic). -/
theorem op114_o3_window_gen (X m : Nat) (hm : 0 < m) (hX : X < 3 * m) : X / m ≠ 2 ↔ X < 2 * m := by

  constructor
  · intro h
    rcases Nat.lt_or_ge X (2 * m) with hlt | hge
    · exact hlt
    · exfalso
      apply h
      have hge2 : 2 ≤ X / m := (Nat.le_div_iff_mul_le hm).mpr hge
      have hlt3 : X / m < 3 := (Nat.div_lt_iff_lt_mul hm).mpr hX
      omega
  · intro h h2
    have hlt : X / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr h
    omega

/-- The top trit of a residue window: the trit of `X` at row `m` is two exactly when the residue `X % 3^(m+1)` sits in
the top third of its window.  LABEL: NEW (arithmetic). -/
theorem op114_o3_window (X m : Nat) :
    (X % 3^(m+1)) / 3^m ≠ 2 ↔ X % 3^(m+1) < 2 * 3^m := by
  have hpos : 0 < 3^m := Nat.pow_pos (by decide)
  have hpow : 3^(m+1) = 3 * 3^m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlt : X % 3^(m+1) < 3 * 3^m :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.le_of_eq hpow)
  rw [op114_o3_window_gen _ _ hpos hlt]

/-- The window reading at tower level `k`: the trit `k-1` of `X` is two exactly when `X % 3^k` lies in the top third.
LABEL: NEW (`op114_o3_window`). -/
theorem op114_o3_window' (X k : Nat) (hk : 1 ≤ k) :
    (X % 3^k) / 3^(k-1) ≠ 2 ↔ X % 3^k < 2 * 3^(k-1) := by
  have h := op114_o3_window X (k-1)
  rw [show k - 1 + 1 = k from by omega] at h
  exact h

/-- The slice reading: every row of `4^(3^s * core)` from the cut row upward is a row of the cut word — the prefix
slice socket applied to the Ω-cut factorization.  LABEL: NEW (`prefix_slice_digit_exact` × `omega_cut_factor` ×
`digit3_window`). -/
theorem op114_o3_slice (s core j : Nat) :
    digit3 (4^(3^s * core)) (s+1+j) = ((omegaCutWord s core) % 3^(j+1)) / 3^j := by
  have h1 : (1:Nat) < 3^(s+1) :=
    Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.pow_le_pow_of_le (by decide : 1 < (3:Nat)) (by omega : 1 ≤ s+1))
  have hf := omega_cut_factor s core
  have hslice := prefix_slice_digit_exact (s+1) 1 (omegaCutWord s core) j h1
  rw [hf, hslice]
  unfold digit3
  rw [digit3_window]

/-- Rows below the cut vanish: the prefix of `4^(3^s * core)` at the cut row is one, so every row `1 .. s` is zero.
LABEL: NEW (`omega_cut_prefix_one` × `digit3_window`). -/
theorem op114_o3_rows_below (s core p : Nat) (hp : 1 ≤ p) (hps : p ≤ s) : digit3 (4^(3^s * core)) p = 0 := by
  have hpref := omega_cut_prefix_one s core
  have hdvd : 3^(p+1) ∣ 3^(s+1) := Nat.pow_dvd_pow 3 (by omega : p+1 ≤ s+1)
  have hmod : 4^(3^s * core) % 3^(p+1) = 1 := by
    have h := Nat.mod_mod_of_dvd (4^(3^s * core)) hdvd
    rw [hpref] at h
    have hlt1 : (1:Nat) < 3^(p+1) :=
      Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.pow_le_pow_of_le (by decide : 1 < (3:Nat)) (by omega : 1 ≤ p+1))
    have h1 : (1:Nat) % 3^(p+1) = 1 := Nat.mod_eq_of_lt hlt1
    rw [h1] at h
    exact h.symm
  unfold digit3
  rw [digit3_window, hmod]
  have hlt : (1:Nat) < 3^p :=
    Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.pow_le_pow_of_le (by decide : 1 < (3:Nat)) (by omega : 1 ≤ p))
  exact Nat.div_eq_of_lt hlt

/-- Row zero of a positive power of four is one (the prefix law at the canonical sheet).  LABEL: NEW
(`omega_three_free_decomposition` × `omega_cut_prefix_one`). -/
theorem op114_o3_row_zero (K : Nat) (hK : 0 < K) : digit3 (4^K) 0 = 1 := by
  obtain ⟨s, core, hsc, _⟩ := omega_three_free_decomposition K hK
  have hpref := omega_cut_prefix_one s core
  have hdvd : 3 ∣ 3^(s+1) := ⟨3^s, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have h := Nat.mod_mod_of_dvd (4^(3^s * core)) hdvd
  rw [hpref] at h
  have h1 : (1:Nat) % 3 = 1 := by decide
  rw [h1] at h
  unfold digit3
  rw [Nat.pow_zero, Nat.div_one, hsc]
  exact h.symm

/-- Row `s+2` above sheet zero is the top trit of `7 * core` modulo nine, which is never two for the shadow classes.
LABEL: NEW (`omega_level2_digit` × `omega_cut_word_mod9`). -/
theorem op114_o3_row_cut_two (s core : Nat) (hs : 1 ≤ s) (h47 : core % 9 = 4 ∨ core % 9 = 7) :
    digit3 (4^(3^s * core)) (s+2) ≠ 2 := by
  rw [omega_level2_digit, omega_cut_word_mod9 s core hs]
  rcases h47 with h4 | h7
  · have hval : (7 * core) % 9 = 1 := by omega
    rw [hval]
    decide
  · have hval : (7 * core) % 9 = 4 := by omega
    rw [hval]
    decide

/-- A tower row read through the observer: when the mean rotation's trit at `k-1` is below two, row `s+k` is not two.
LABEL: NEW (`omega_observed_digit` × the window reading). -/
theorem op114_o3_row_tower (s core k : Nat) (hk : 3 ≤ k) (hks : k ≤ s+1)
    (h : (omegaCutWord s 1 * core) % 3^k < 2 * 3^(k-1)) : digit3 (4^(3^s * core)) (s+k) ≠ 2 := by
  rw [omega_observed_digit s core k (by omega) hks]
  have hpos : 0 < 3^(k-1) := Nat.pow_pos (by decide)
  have hlt : ((omegaCutWord s 1 * core) % 3^k) / 3^(k-1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr h
  omega

/-- The sheet row `2s+2` read through the slice: Boss's clause (B) is exactly "row `2s+2` is not two".
LABEL: NEW (`op114_o3_slice` × the window reading). -/
theorem op114_o3_row_sheet (s core : Nat) (h : (omegaCutWord s core) % 3^(s+2) < 2 * 3^(s+1)) :
    digit3 (4^(3^s * core)) (2*s+2) ≠ 2 := by
  have hslice := op114_o3_slice s core (s+1)
  have hm : s+1+1 = s+2 := by omega
  rw [hm] at hslice
  rw [show 2*s+2 = s+1+(s+1) from by omega, hslice]
  exact (op114_o3_window (omegaCutWord s core) (s+1)).mpr h

/-- **THE SECOND-SHEET RESIDUE, FOUR-SHEET.**  Modulo the cubed cut modulus the cut word of a four-sheet core is the
sheet-local word shifted by two trits — the binomial correction's own residue, exactly as in Boss's second-sheet gate.
LABEL: NEW (`omega_cut_word_full3` × `omega_binom_mod9_four` × `omega_mul_mod9_six` × `omega_powmul_mod_cubed`). -/
theorem op114_o3_residue_four (s core : Nat) (hs : 1 ≤ s) (h4 : core % 9 = 4) :
    (omegaCutWord s core) % 3^(s+3)
      = ((lteCoeff s * core) % 3^(s+3) + 2 * 3^(s+2)) % (3 * 3^(s+2)) := by
  have hu3 : (lteCoeff s) % 3 = 1 := lteCoeff_mod3_one s
  have hll : (lteCoeff s * lteCoeff s) % 3 = 1 := by rw [Nat.mul_mod, hu3]
  have hb : (core * (core - 1) / 2) % 9 = 6 := omega_binom_mod9_four core h4
  have hB : (lteCoeff s * lteCoeff s * (core * (core - 1) / 2)) % 9 = 6 :=
    omega_mul_mod9_six (lteCoeff s * lteCoeff s) (core * (core - 1) / 2) hll hb
  have habs : (3^(s+1) * lteCoeff s * lteCoeff s * (core * (core - 1) / 2)) % 3^(s+3)
      = (3^(s+1) * 6) % 3^(s+3) := by
    rw [show 3^(s+1) * lteCoeff s * lteCoeff s * (core * (core - 1) / 2)
        = 3^(s+1) * (lteCoeff s * lteCoeff s * (core * (core - 1) / 2)) from by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc],
      omega_powmul_mod_cubed s
        (lteCoeff s * lteCoeff s * (core * (core - 1) / 2)),
      hB]
  have h32 : (3:Nat)^(s+2) = 3^(s+1) * 3 := by
    rw [show s + 2 = s + 1 + 1 from by omega, Nat.pow_add, Nat.pow_one]
  have h6 : (3:Nat)^(s+1) * 6 = 2 * 3^(s+2) := by
    rw [show (6:Nat) = 3 * 2 from by decide, ← Nat.mul_assoc, ← h32, Nat.mul_comm]
  have h33 : (3:Nat)^(s+3) = 3 * 3^(s+2) := by
    rw [show s + 3 = s + 2 + 1 from by omega, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
  have hlt23 : 2 * 3^(s+2) < 3^(s+3) := by
    have h0 : 0 < 3^(s+2) := Nat.pow_pos (by decide)
    omega
  have hcorr : (3^(s+1) * lteCoeff s * lteCoeff s * (core * (core - 1) / 2)) % 3^(s+3) = 2 * 3^(s+2) := by
    rw [habs, h6]
    exact Nat.mod_eq_of_lt hlt23
  rw [omega_cut_word_full3 s core hs, Nat.add_mod, hcorr, h33]

/-- **THE SECOND-SHEET RESIDUE, SEVEN-SHEET.**  The same law with the one-trit shift of the seven-sheet binomial
trit.  LABEL: NEW (`omega_cut_word_full3` × `omega_binom_mod9_seven` × `omega_mul_mod9_three` ×
`omega_powmul_mod_cubed`). -/
theorem op114_o3_residue_seven (s core : Nat) (hs : 1 ≤ s) (h7 : core % 9 = 7) :
    (omegaCutWord s core) % 3^(s+3)
      = ((lteCoeff s * core) % 3^(s+3) + 3^(s+2)) % (3 * 3^(s+2)) := by
  have hu3 : (lteCoeff s) % 3 = 1 := lteCoeff_mod3_one s
  have hll : (lteCoeff s * lteCoeff s) % 3 = 1 := by rw [Nat.mul_mod, hu3]
  have hb : (core * (core - 1) / 2) % 9 = 3 := omega_binom_mod9_seven core h7
  have hB : (lteCoeff s * lteCoeff s * (core * (core - 1) / 2)) % 9 = 3 :=
    omega_mul_mod9_three (lteCoeff s * lteCoeff s) (core * (core - 1) / 2) hll hb
  have habs : (3^(s+1) * lteCoeff s * lteCoeff s * (core * (core - 1) / 2)) % 3^(s+3)
      = (3^(s+1) * 3) % 3^(s+3) := by
    rw [show 3^(s+1) * lteCoeff s * lteCoeff s * (core * (core - 1) / 2)
        = 3^(s+1) * (lteCoeff s * lteCoeff s * (core * (core - 1) / 2)) from by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc],
      omega_powmul_mod_cubed s
        (lteCoeff s * lteCoeff s * (core * (core - 1) / 2)),
      hB]
  have h32 : (3:Nat)^(s+2) = 3^(s+1) * 3 := by
    rw [show s + 2 = s + 1 + 1 from by omega, Nat.pow_add, Nat.pow_one]
  have h33 : (3:Nat)^(s+3) = 3 * 3^(s+2) := by
    rw [show s + 3 = s + 2 + 1 from by omega, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
  have hlt13 : 3^(s+2) < 3^(s+3) := by
    have h0 : 0 < 3^(s+2) := Nat.pow_pos (by decide)
    omega
  have hcorr : (3^(s+1) * lteCoeff s * lteCoeff s * (core * (core - 1) / 2)) % 3^(s+3) = 3^(s+2) := by
    rw [habs, ← h32]
    exact Nat.mod_eq_of_lt hlt13
  rw [omega_cut_word_full3 s core hs, Nat.add_mod, hcorr, h33]

/-- The four-sheet third: with the two-trit shift, row `2s+3` is not two exactly when the sheet-local word is NOT in the
lowest third of the cubed window — Boss's clause (C).  LABEL: NEW (arithmetic). -/
theorem op114_o3_third_four (L m : Nat) (hm : 0 < m) (hL : L < 3 * m) :
    ((L + 2 * m) % (3 * m)) / m ≠ 2 ↔ m ≤ L := by
  have hmodlt : (L + 2 * m) % (3 * m) < 3 * m := Nat.mod_lt _ (by omega)
  rw [op114_o3_window_gen _ _ hm hmodlt]
  constructor
  · intro h
    rcases Nat.lt_or_ge L m with hlt | hge
    · exfalso
      have he : (L + 2 * m) % (3 * m) = L + 2 * m := Nat.mod_eq_of_lt (by omega)
      rw [he] at h
      omega
    · exact hge
  · intro hge
    obtain ⟨d, hd⟩ : ∃ d, L = m + d := ⟨L - m, by omega⟩
    have hmod : (L + 2 * m) % (3 * m) = d := by
      rw [hd, show m + d + 2 * m = d + (3 * m) * 1 from by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega

/-- The seven-sheet third: with the one-trit shift, row `2s+3` is not two exactly when the sheet-local word is NOT in
the middle third — Boss's clause (D).  LABEL: NEW (arithmetic). -/
theorem op114_o3_third_seven (L m : Nat) (hm : 0 < m) (hL : L < 3 * m) :
    ((L + m) % (3 * m)) / m ≠ 2 ↔ (L < m ∨ 2 * m ≤ L) := by
  have hmodlt : (L + m) % (3 * m) < 3 * m := Nat.mod_lt _ (by omega)
  rw [op114_o3_window_gen _ _ hm hmodlt]
  constructor
  · intro h
    rcases Nat.lt_or_ge L (2 * m) with hlt | hge
    · rcases Nat.lt_or_ge L m with hlt2 | hge2
      · exact Or.inl hlt2
      · exfalso
        have he : (L + m) % (3 * m) = L + m := Nat.mod_eq_of_lt (by omega)
        rw [he] at h
        omega
    · exact Or.inr hge
  · intro h
    rcases h with hlt | hge
    · have he : (L + m) % (3 * m) = L + m := Nat.mod_eq_of_lt (by omega)
      rw [he]
      omega
    · obtain ⟨e, he⟩ : ∃ e, L = 2 * m + e := ⟨L - 2 * m, by omega⟩
      have hmod : (L + m) % (3 * m) = e := by
        rw [he, show 2 * m + e + m = e + (3 * m) * 1 from by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega

/-- Row `2s+3` above sheet zero: the four-sheet reading of Boss's clause (C).  LABEL: NEW (`op114_o3_slice` ×
`op114_o3_residue_four` × `op114_o3_third_four`). -/
theorem op114_o3_row_second_sheet_four (s core : Nat) (hs : 1 ≤ s) (h4 : core % 9 = 4)
    (hC : 3^(s+2) ≤ (lteCoeff s * core) % 3^(s+3)) : digit3 (4^(3^s * core)) (2*s+3) ≠ 2 := by
  have hslice := op114_o3_slice s core (s+2)
  have hm : s+2+1 = s+3 := by omega
  rw [hm] at hslice
  have hpos : 0 < 3^(s+2) := Nat.pow_pos (by decide)
  have h33 : (3:Nat)^(s+3) = 3 * 3^(s+2) := by
    rw [show s + 3 = s + 2 + 1 from by omega, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
  have hL : (lteCoeff s * core) % 3^(s+3) < 3 * 3^(s+2) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.le_of_eq h33)
  rw [show 2*s+3 = s+1+(s+2) from by omega, hslice, op114_o3_residue_four s core hs h4,
    op114_o3_third_four _ _ hpos hL]
  exact hC

/-- Row `2s+3` above sheet zero: the seven-sheet reading of Boss's clause (D).  LABEL: NEW (`op114_o3_slice` ×
`op114_o3_residue_seven` × `op114_o3_third_seven`). -/
theorem op114_o3_row_second_sheet_seven (s core : Nat) (hs : 1 ≤ s) (h7 : core % 9 = 7)
    (hD : (lteCoeff s * core) % 3^(s+3) < 3^(s+2) ∨ 2 * 3^(s+2) ≤ (lteCoeff s * core) % 3^(s+3)) :
    digit3 (4^(3^s * core)) (2*s+3) ≠ 2 := by
  have hslice := op114_o3_slice s core (s+2)
  have hm : s+2+1 = s+3 := by omega
  rw [hm] at hslice
  have hpos : 0 < 3^(s+2) := Nat.pow_pos (by decide)
  have h33 : (3:Nat)^(s+3) = 3 * 3^(s+2) := by
    rw [show s + 3 = s + 2 + 1 from by omega, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
  have hL : (lteCoeff s * core) % 3^(s+3) < 3 * 3^(s+2) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.le_of_eq h33)
  rw [show 2*s+3 = s+1+(s+2) from by omega, hslice, op114_o3_residue_seven s core hs h7,
    op114_o3_third_seven _ _ hpos hL]
  exact hD

/-- Row three at sheet zero: Boss's clause (E) at depth two reads row `3` of `4^core`.  LABEL: NEW (`op114_o3_slice` ×
`op114_o3_window`). -/
theorem op114_o3_row_three_sheet_zero (core : Nat) (hE : (omegaCutWord 0 core) % 3^(2+1) < 2 * 3^2) :
    digit3 (4^core) 3 ≠ 2 := by
  have hsl := op114_o3_slice 0 core 2
  rw [Nat.pow_zero, Nat.one_mul, show 0+1+2 = (3:Nat) from by decide] at hsl
  rw [hsl]
  exact (op114_o3_window (omegaCutWord 0 core) 2).mpr hE

/-! ## §1 The arithmetic meaning of the Ω-shadow tail -/

/-- **THE SHADOW WINDOW — Boss's Ω-shadow tail in plain arithmetic.**  `K = 3^s * core`, the core three-free and in
the sheet's shadow classes (`core ≡ 4 [9]` at every sheet, `≡ 1 [9]` at sheet zero, `≡ 7 [9]` above sheet zero), and
the power `4^K` carries NO ternary digit two at rows `1 .. 2s+3` — and at EVERY row when `s = 0`.  The clauses of
`omegaShadowTailF` are exactly these rows: (B) row `2s+2`, (C)/(D) row `2s+3`, (F) rows `s+3 .. 2s+1`, (E) every row
`≥ 3` of the sheet-zero cycle, the rows `1 .. s+2` being paid by the shadow classes themselves. -/
def op114_o3ShadowWindow (K : Nat) : Prop :=
  ∃ s core : Nat, K = 3^s * core ∧ ¬ 3 ∣ core ∧
    (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧
    (∀ p : Nat, 1 ≤ p → p ≤ 2*s+3 → digit3 (4^K) p ≠ 2) ∧
    (s = 0 → ∀ p : Nat, digit3 (4^K) p ≠ 2)

/-- **THE ARITHMETIC MEANING OF THE Ω-SHADOW TAIL.**  Boss's `omegaShadowTailF K` IS the shadow window: every clause
of the definition is one row of `4^K`, and the rows are all.  LABEL: NEW (the Ω-cut factorization, the prefix-slice
socket, the observer law, the second-order cut word law × the window reading). -/
theorem op114_o3_tailF_iff_window (K : Nat) : omegaShadowTailF K ↔ op114_o3ShadowWindow K := by
  constructor
  · intro h
    obtain ⟨s, core, hsc, hc3, hA, hB, hC, hD, hE, hF⟩ := h
    have hc1 : core % 3 = 1 := by rcases hA with h4 | ⟨h0, h1⟩ | ⟨hs1, h7⟩ <;> omega
    refine ⟨s, core, hsc, hc3, hA, ?_, ?_⟩
    · intro p hp1 hpTop
      rw [hsc]
      rcases Nat.lt_or_ge p (s+1) with hlt | hge
      · rw [op114_o3_rows_below s core p hp1 (by omega)]
        decide
      · rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · subst heq
          rw [omega_cut_digit s core, hc1]
          decide
        · rcases Nat.eq_or_lt_of_le (by omega : s+2 ≤ p) with heq | hgt2
          · subst heq
            rcases Nat.eq_zero_or_pos s with h0 | hpos
            · subst h0
              rw [omega_level2_digit]
              have hw : ((omegaCutWord 0 core) % 3^(0+1+1)) / 3^(0+1) ≠ 2 :=
                (op114_o3_window (omegaCutWord 0 core) (0+1)).mpr hB
              exact hw
            · exact op114_o3_row_cut_two s core hpos (by
                rcases hA with h4 | ⟨h0s, _⟩ | ⟨_, h7⟩ <;> omega)
          · rcases Nat.lt_or_ge p (2*s+2) with hlt3 | hge3
            · have hk3 : 3 ≤ p - s := by omega
              have hks : p - s ≤ s+1 := by omega
              have hobs := op114_o3_row_tower s core (p - s) hk3 hks (hF (p - s) hk3 hks)
              rw [show s + (p - s) = p from by omega] at hobs
              exact hobs
            · rcases Nat.eq_or_lt_of_le hge3 with heq | hgt3
              · subst heq
                exact op114_o3_row_sheet s core hB
              · have hp2 : p = 2*s+3 := by omega
                subst hp2
                rcases Nat.eq_zero_or_pos s with h0 | hpos
                · subst h0
                  rw [Nat.pow_zero, Nat.one_mul]
                  exact op114_o3_row_three_sheet_zero core (hE rfl 2 (by decide))
                · rcases hA with h4 | ⟨h0s, h1⟩ | ⟨hs1, h7⟩
                  · exact op114_o3_row_second_sheet_four s core hpos h4 (hC hpos h4)
                  · omega
                  · exact op114_o3_row_second_sheet_seven s core hpos h7 (hD hpos h7)
    · intro hs0
      subst hs0
      intro p
      have hKc : K = core := by rw [hsc, Nat.pow_zero, Nat.one_mul]
      rw [hKc]
      rcases Nat.lt_or_ge p 3 with hlt | hge
      · have h1 : digit3 (4^core) 1 = core % 3 := by
          have hc := omega_cut_digit 0 core
          rw [Nat.pow_zero, Nat.one_mul] at hc
          exact hc
        have h2 : digit3 (4^core) 2 = ((omegaCutWord 0 core) % 9) / 3 := by
          have hl := omega_level2_digit 0 core
          rw [Nat.pow_zero, Nat.one_mul] at hl
          exact hl
        have hw : ((omegaCutWord 0 core) % 3^(0+1+1)) / 3^(0+1) ≠ 2 :=
          (op114_o3_window (omegaCutWord 0 core) (0+1)).mpr hB
        have hw' : digit3 (4^core) 2 ≠ 2 := by rw [h2]; exact hw
        rcases Nat.eq_zero_or_pos p with h0 | hpos
        · rw [h0]
          have hz := op114_o3_row_zero core (by omega)
          unfold digit3 at hz
          rw [Nat.pow_zero, Nat.div_one] at hz
          unfold digit3
          rw [Nat.pow_zero, Nat.div_one, hz]
          decide
        · have hp : p = 1 ∨ p = 2 := by omega
          rcases hp with rfl | rfl
          · rw [h1, hc1]
            decide
          · exact hw'
      · have hj : 2 ≤ p - 1 := by omega
        have hslice := op114_o3_slice 0 core (p - 1)
        rw [Nat.pow_zero, Nat.one_mul] at hslice
        have hp : 0 + 1 + (p - 1) = p := by omega
        rw [hp] at hslice
        rw [hslice, op114_o3_window (omegaCutWord 0 core) (p - 1)]
        exact hE rfl (p - 1) hj
  · intro h
    obtain ⟨s, core, hsc, hc3, hA, hrows, hall⟩ := h
    have hrow : ∀ p, 1 ≤ p → p ≤ 2*s+3 → digit3 (4^(3^s * core)) p ≠ 2 := by
      intro p h1 h2
      rw [← hsc]
      exact hrows p h1 h2
    refine ⟨s, core, hsc, hc3, hA, ?_, ?_, ?_, ?_, ?_⟩
    · have hslice := op114_o3_slice s core (s+1)
      have hm : s+1+1 = s+2 := by omega
      rw [hm] at hslice
      have hw := op114_o3_window (omegaCutWord s core) (s+1)
      rw [hm] at hw
      have hr := hrow (2*s+2) (by omega) (by omega)
      rw [show 2*s+2 = s+1+(s+1) from by omega, hslice] at hr
      exact hw.mp hr
    · intro hs1 h4
      have hr := hrow (2*s+3) (by omega) (by omega)
      rw [show 2*s+3 = s+1+(s+2) from by omega] at hr
      have hpos : 0 < 3^(s+2) := Nat.pow_pos (by decide)
      have h33 : (3:Nat)^(s+3) = 3 * 3^(s+2) := by
        rw [show s + 3 = s + 2 + 1 from by omega, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
      have hL : (lteCoeff s * core) % 3^(s+3) < 3 * 3^(s+2) :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.le_of_eq h33)
      have hslice := op114_o3_slice s core (s+2)
      have hm : s+2+1 = s+3 := by omega
      rw [hm] at hslice
      rw [hslice, op114_o3_residue_four s core hs1 h4,
        op114_o3_third_four _ _ hpos hL] at hr
      exact hr
    · intro hs1 h7
      have hr := hrow (2*s+3) (by omega) (by omega)
      rw [show 2*s+3 = s+1+(s+2) from by omega] at hr
      have hpos : 0 < 3^(s+2) := Nat.pow_pos (by decide)
      have h33 : (3:Nat)^(s+3) = 3 * 3^(s+2) := by
        rw [show s + 3 = s + 2 + 1 from by omega, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
      have hL : (lteCoeff s * core) % 3^(s+3) < 3 * 3^(s+2) :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.le_of_eq h33)
      have hslice := op114_o3_slice s core (s+2)
      have hm : s+2+1 = s+3 := by omega
      rw [hm] at hslice
      rw [hslice, op114_o3_residue_seven s core hs1 h7,
        op114_o3_third_seven _ _ hpos hL] at hr
      exact hr
    · intro hs0 j hj
      have hKc : K = core := by rw [hsc, hs0, Nat.pow_zero, Nat.one_mul]
      have hr := hall hs0 (1 + j)
      rw [hKc] at hr
      have hslice := op114_o3_slice 0 core j
      rw [Nat.pow_zero, Nat.one_mul] at hslice
      rw [hslice, op114_o3_window (omegaCutWord 0 core) j] at hr
      exact hr
    · intro k hk3 hks
      have hr := hrow (s + k) (by omega) (by omega : s + k ≤ 2*s+3)
      rw [omega_observed_digit s core k (by omega) hks,
        op114_o3_window' (omegaCutWord s 1 * core) k (by omega)] at hr
      exact hr

/-- **AT SHEET ZERO THE WINDOW IS THE WHOLE POWER.**  For a three-free exponent, `omegaShadowTailF K` IS
`CantorianPower K`: the sheet-zero row observer reads every row of `4^K`.  LABEL: NEW (`op114_o3_tailF_iff_window`). -/
theorem op114_o3_tailF_iff_cantorian (K : Nat) (hK : ¬ 3 ∣ K) : omegaShadowTailF K ↔ CantorianPower K := by
  rw [op114_o3_tailF_iff_window]
  constructor
  · intro h
    obtain ⟨s, core, hsc, hc3, hA, hrows, hall⟩ := h
    have hs0 : s = 0 := by
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · exact h0
      · exfalso
        obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        apply hK
        have hd : (3:Nat) ∣ 3^s := ⟨3^s', by rw [hs', Nat.pow_succ, Nat.mul_comm]⟩
        have hdK : 3^s ∣ K := by rw [hsc]; exact Nat.dvd_mul_right _ _
        exact Nat.dvd_trans hd hdK
    exact fun p _ => hall hs0 p
  · intro hC
    have hcut := omega_cut_digit 0 K
    rw [Nat.pow_zero, Nat.one_mul] at hcut
    have hd1 : digit3 (4^K) 1 ≠ 2 := hC 1 (by decide)
    have hK3 : K % 3 = 1 := by
      have h1 : digit3 (4^K) 1 = K % 3 := hcut
      rw [h1] at hd1
      have hfree : K % 3 ≠ 0 := fun h0 => hK (Nat.dvd_iff_mod_eq_zero.mpr h0)
      omega
    have hrow2 := hC 2 (by decide)
    have h9 : K % 9 = 1 ∨ K % 9 = 4 := by
      rcases (by omega : K % 9 = 1 ∨ K % 9 = 4 ∨ K % 9 = 7) with h1 | h4 | h7
      · exact Or.inl h1
      · exact Or.inr h4
      · exact absurd (omega_row2_digit_two K h7) hrow2
    have hKne : K ≠ 0 := fun h => hK (by rw [h]; exact Nat.dvd_zero 3)
    have hKpos : 0 < K := by omega
    refine ⟨0, K, ?_, hK, ?_, fun p h1 h2 => hC p h1, ?_⟩
    · rw [Nat.pow_zero, Nat.one_mul]
    · rcases h9 with h1 | h4
      · exact Or.inr (Or.inl ⟨rfl, h1⟩)
      · exact Or.inl h4
    · intro _ p
      rcases Nat.eq_zero_or_pos p with rfl | hpos
      · rw [op114_o3_row_zero K hKpos]
        decide
      · exact hC p hpos

/-- **A CANTORIAN EXPONENT IS A SHADOW-WINDOW EXPONENT.**  At every sheet the Cantorian core lies inside Boss's
shadow residue and satisfies every dodge clause: the counterexample to the target, if it exists, is an exponent for
which the terminal input's hypothesis holds.  LABEL: NEW (`omega_three_free_decomposition` × `omega_cut_digit` ×
`omega_row2_digit_two` × `omega_level2_digit` × `omega_cut_word_mod9` × `op114_o3_tailF_iff_window`). -/
theorem op114_o3_tailF_of_cantorian (K : Nat) (hK : 0 < K) (hC : CantorianPower K) : omegaShadowTailF K := by
  obtain ⟨s, core, hsc, hc3⟩ := omega_three_free_decomposition K hK
  have hrow : ∀ p, 1 ≤ p → digit3 (4^(3^s * core)) p ≠ 2 := by
    intro p hp
    rw [← hsc]
    exact hC p hp
  rw [op114_o3_tailF_iff_window]
  have hcut := omega_cut_digit s core
  have hc1 : core % 3 = 1 := by
    have h2 := hrow (s+1) (by omega)
    rw [hcut] at h2
    omega
  have hA : core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7) := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rcases (by omega : core % 9 = 1 ∨ core % 9 = 4 ∨ core % 9 = 7) with h1 | h4 | h7
      · exact Or.inr (Or.inl ⟨h0, h1⟩)
      · exact Or.inl h4
      · exfalso
        have hKc : K = core := by rw [hsc, h0, Nat.pow_zero, Nat.one_mul]
        exact absurd (omega_row2_digit_two K (by rw [hKc]; exact h7)) (hC 2 (by decide))
    · rcases (by omega : core % 9 = 1 ∨ core % 9 = 4 ∨ core % 9 = 7) with h1 | h4 | h7
      · exfalso
        have h2 := hrow (s+2) (by omega)
        rw [omega_level2_digit, omega_cut_word_mod9 s core hpos] at h2
        have hval : (7 * core) % 9 = 7 := by omega
        rw [hval] at h2
        exact absurd (by decide : (7:Nat) / 3 = 2) h2
      · exact Or.inl h4
      · exact Or.inr (Or.inr ⟨hpos, h7⟩)
  refine ⟨s, core, hsc, hc3, hA, fun p h1 _ => by rw [hsc]; exact hrow p h1, ?_⟩
  intro h0 p
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · rw [op114_o3_row_zero K hK]
    decide
  · exact hC p hpos

/-- **THE TERMINAL INPUT EXCLUDES THE CANTORIAN CORE ABOVE ITS FLOOR.**  Under tailF no exponent `> 500` is Cantorian:
the window form turns the hypothesis of the terminal input into the exponent's own quietness.  LABEL: NEW
(`op114_o3_tailF_of_cantorian` × the terminal input). -/
theorem op114_o3_no_cantorian_of_tailF (hT : four_power_omega_shadow_wave_tailF) (K : Nat) (hK : 500 < K) :
    ¬ CantorianPower K := by
  intro hC
  obtain ⟨p, hp⟩ := hT K hK (op114_o3_tailF_of_cantorian K (by omega) hC)
  have h0 : digit3 (4^K) 0 ≠ 2 := by rw [op114_o3_row_zero K (by omega)]; decide
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · exact h0 hp
  · exact hC p hpos hp

/-- `4^1 = 11₃` is a quiet power, so exponent `1` is a sheet-zero shadow-window exponent (and Cantorian).
LABEL: NEW (kernel decide × `op114_o3_tailF_iff_window`). -/
theorem op114_o3_tailF_one : omegaShadowTailF 1 := by
  rw [op114_o3_tailF_iff_window]
  refine ⟨0, 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.pow_zero, Nat.one_mul]
  · decide
  · exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  · intro p _ _
    rcases (show p = 1 ∨ p = 2 ∨ p = 3 from by omega) with h1 | h2 | h3
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  · intro _ p
    rcases (show p = 0 ∨ p = 1 ∨ 2 ≤ p from by omega) with h0 | h1 | h2
    · rw [h0]; decide
    · rw [h1]; decide
    · unfold digit3
      have hlt : (4:Nat) < 3^p :=
        Nat.lt_of_lt_of_le (by decide : 4 < 3^2) (Nat.pow_le_pow_of_le (by decide : 1 < (3:Nat)) h2)
      rw [Nat.div_eq_of_lt hlt]
      decide

/-- `4^4 = 256 = 100111₃` is a quiet power: exponent `4` is a sheet-zero shadow-window exponent.  LABEL: NEW
(kernel decide × `op114_o3_tailF_iff_window`). -/
theorem op114_o3_tailF_four : omegaShadowTailF 4 := by
  rw [op114_o3_tailF_iff_window]
  refine ⟨0, 4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.pow_zero, Nat.one_mul]
  · decide
  · exact Or.inl (by decide)
  · intro p _ _
    rcases (show p = 1 ∨ p = 2 ∨ p = 3 from by omega) with h1 | h2 | h3
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  · intro _ p
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ 6 ≤ p from by omega) with
      h0 | h1 | h2 | h3 | h4 | h5 | h6
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [h5]; decide
    · unfold digit3
      have hlt : (256:Nat) < 3^p :=
        Nat.lt_of_lt_of_le (by decide : 256 < 3^6) (Nat.pow_le_pow_of_le (by decide : 1 < (3:Nat)) h6)
      rw [Nat.div_eq_of_lt hlt]
      decide

/-! ## §2 The residue classes of the shadow window -/

/-- A residue transports to every divisor of its modulus.  LABEL: NEW (arithmetic). -/
theorem op114_o3_mod_transport (x y M N : Nat) (hdvd : M ∣ N) (h : x % N = y % N) : x % M = y % M := by
  have hx := Nat.mod_mod_of_dvd x hdvd
  have hy := Nat.mod_mod_of_dvd y hdvd
  rw [h] at hx
  exact hx.symm.trans hy

/-- The canonical sheet of an exponent is unique: `3^s * c = 3^s' * c'` with three-free cores forces `s = s'` and
`c = c'`.  LABEL: NEW (arithmetic). -/
theorem op114_o3_sheet_unique (s s' c c' : Nat) (hc : ¬ 3 ∣ c) (hc' : ¬ 3 ∣ c') (h : 3^s * c = 3^s' * c') :
    s = s' ∧ c = c' := by
  rcases Nat.lt_trichotomy s s' with hlt | heq | hgt
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d, s' = s + d + 1 := ⟨s' - s - 1, by omega⟩
    rw [hd] at h
    have hpos : 0 < 3^s := Nat.pow_pos (by decide)
    have h' : 3^s * c = 3^s * (3^(d+1) * c') := by
      rw [h, show s + d + 1 = s + (d+1) from by omega, Nat.pow_add, Nat.mul_assoc]
    have hc3 : c = 3^(d+1) * c' := Nat.eq_of_mul_eq_mul_left hpos h'
    apply hc
    refine Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ d+1)) ?_
    rw [hc3]
    exact Nat.dvd_mul_right _ _
  · have hpos : 0 < 3^s' := Nat.pow_pos (by decide)
    exact ⟨heq, Nat.eq_of_mul_eq_mul_left hpos (by rw [heq] at h; exact h)⟩
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d, s = s' + d + 1 := ⟨s - s' - 1, by omega⟩
    rw [hd] at h
    have hpos : 0 < 3^s' := Nat.pow_pos (by decide)
    have h' : 3^s' * c' = 3^s' * (3^(d+1) * c) := by
      rw [← h, show s' + d + 1 = s' + (d+1) from by omega, Nat.pow_add, Nat.mul_assoc]
    have hc3 : c' = 3^(d+1) * c := Nat.eq_of_mul_eq_mul_left hpos h'
    apply hc'
    refine Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ d+1)) ?_
    rw [hc3]
    exact Nat.dvd_mul_right _ _

/-- **THE TRANSPORT LAW.**  Above sheet zero the shadow window is decided by the core modulo the cubed cut modulus
`3^(s+3)`: if the representative `c` is a shadow-window exponent at sheet `s`, so is every core congruent to it.
Every dodge clause is a residue clause — the squared-modulus clause through the squared cut-word law.
LABEL: NEW (`omega_cut_word_mod_pow2` × the uniqueness of the canonical sheet). -/
theorem op114_o3_tailF_transport (s c core : Nat) (hs : 1 ≤ s) (hc3 : ¬ 3 ∣ c)
    (hmod : core % 3^(s+3) = c % 3^(s+3)) (h : omegaShadowTailF (3^s * c)) :
    omegaShadowTailF (3^s * core) := by
  obtain ⟨s', c', heq, hc3', hA, hB, hC, hD, hE, hF⟩ := h
  obtain ⟨rfl, rfl⟩ := op114_o3_sheet_unique s s' c c' hc3 hc3' heq
  have hc1c : c % 3 = 1 := by rcases hA with h4 | ⟨h0, h1⟩ | ⟨hs1, h7⟩ <;> omega
  have hc1 : core % 3 = 1 := by
    have hm := op114_o3_mod_transport core c 3 (3^(s+3)) (Nat.pow_dvd_pow 3 (by omega : 1 ≤ s+3)) hmod
    rw [hc1c] at hm
    omega
  have hfree : ¬ 3 ∣ core := fun hd => absurd (Nat.dvd_iff_mod_eq_zero.mp hd) (by omega)
  have h9 : core % 9 = c % 9 :=
    op114_o3_mod_transport core c 9 (3^(s+3)) (Nat.pow_dvd_pow 3 (by omega : 2 ≤ s+3)) hmod
  refine ⟨s, core, rfl, hfree, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hA with h4 | ⟨h0, h1⟩ | ⟨hs1, h7⟩
    · exact Or.inl (h9.trans h4)
    · exact absurd h0 (by omega)
    · exact Or.inr (Or.inr ⟨hs1, h9.trans h7⟩)
  · have hB' : (lteCoeff s * core) % 3^(s+2) = (lteCoeff s * c) % 3^(s+2) := by
      rw [Nat.mul_mod (lteCoeff s) core (3^(s+2)), Nat.mul_mod (lteCoeff s) c (3^(s+2)),
        op114_o3_mod_transport core c (3^(s+2)) (3^(s+3)) (Nat.pow_dvd_pow 3 (by omega : s+2 ≤ s+3)) hmod]
    rw [omega_cut_word_mod_pow2 s core hc1, hB']
    rw [omega_cut_word_mod_pow2 s c hc1c] at hB
    exact hB
  · intro hs1 h4
    have hL : (lteCoeff s * core) % 3^(s+3) = (lteCoeff s * c) % 3^(s+3) := by
      rw [Nat.mul_mod (lteCoeff s) core (3^(s+3)), Nat.mul_mod (lteCoeff s) c (3^(s+3)), hmod]
    rw [hL]
    exact hC hs1 (h9.symm.trans h4)
  · intro hs1 h7
    have hL : (lteCoeff s * core) % 3^(s+3) = (lteCoeff s * c) % 3^(s+3) := by
      rw [Nat.mul_mod (lteCoeff s) core (3^(s+3)), Nat.mul_mod (lteCoeff s) c (3^(s+3)), hmod]
    rw [hL]
    exact hD hs1 (h9.symm.trans h7)
  · intro h0
    exact absurd h0 (by omega)
  · intro k hk3 hks
    have hFk := hF k hk3 hks
    rw [Nat.mul_mod (omegaCutWord s 1) c (3^k)] at hFk
    rw [Nat.mul_mod (omegaCutWord s 1) core (3^k),
      op114_o3_mod_transport core c (3^k) (3^(s+3)) (Nat.pow_dvd_pow 3 (by omega : k ≤ s+3)) hmod]
    exact hFk

/-- **THE SHEET REPRESENTATIVE IN LINEAR FORM.**  At sheet `s ≥ 1` a core `c` is a shadow-window exponent as soon as
the linear residues `(lteCoeff s * c) % 3^k` satisfy Boss's clauses — the form the kernel decides at the
representatives.  LABEL: NEW (`omega_cut_word_mod_pow2` × the window clauses). -/
theorem op114_o3_tailF_of_linear (s c : Nat) (hs : 1 ≤ s) (hc3 : ¬ 3 ∣ c)
    (hclass : c % 9 = 4 ∨ c % 9 = 7)
    (hB : (lteCoeff s * c) % 3^(s+2) < 2 * 3^(s+1))
    (hC : c % 9 = 4 → 3^(s+2) ≤ (lteCoeff s * c) % 3^(s+3))
    (hD : c % 9 = 7 → ((lteCoeff s * c) % 3^(s+3) < 3^(s+2)
      ∨ 2 * 3^(s+2) ≤ (lteCoeff s * c) % 3^(s+3)))
    (hF : ∀ k : Nat, 3 ≤ k → k ≤ s+1 → (lteCoeff s * c) % 3^k < 2 * 3^(k-1)) :
    omegaShadowTailF (3^s * c) := by
  have hc1 : c % 3 = 1 := by rcases hclass with h4 | h7 <;> omega
  refine ⟨s, c, rfl, hc3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hclass with h4 | h7
    · exact Or.inl h4
    · exact Or.inr (Or.inr ⟨hs, h7⟩)
  · rw [omega_cut_word_mod_pow2 s c hc1]
    exact hB
  · intro _ h4
    exact hC h4
  · intro _ h7
    exact hD h7
  · intro h0
    exact absurd h0 (by omega)
  · intro k hk3 hks
    have hu : (1:Nat) % 3 = 1 := by decide
    have hpow := omega_cut_word_mod_pow2 s 1 hu
    have hdvd : 3^k ∣ 3^(s+2) := Nat.pow_dvd_pow 3 (by omega : k ≤ s+2)
    have hmod : (omegaCutWord s 1) % 3^k = (lteCoeff s * 1) % 3^k := by
      have h1 := Nat.mod_mod_of_dvd (lteCoeff s * 1) hdvd
      have h2 := Nat.mod_mod_of_dvd (omegaCutWord s 1) hdvd
      rw [hpow, h1] at h2
      exact h2.symm
    rw [Nat.mul_mod (omegaCutWord s 1) c (3^k), hmod]
    have h1 : (lteCoeff s * 1) % 3^k * (c % 3^k) % 3^k = (lteCoeff s * c) % 3^k := by
      rw [← Nat.mul_mod, show lteCoeff s * 1 = lteCoeff s from Nat.mul_one _, Nat.mul_mod]
    rw [h1]
    exact hF k hk3 hks

/-- Sheet one in linear form: `lteCoeff 1 = 7`, so the clauses are decided by `7 * c` modulo 27 and 81.
LABEL: NEW (kernel decide × `op114_o3_tailF_of_linear`). -/
theorem op114_o3_tailF_sheet_one_of_linear (c : Nat) (hc3 : ¬ 3 ∣ c) (hclass : c % 9 = 4 ∨ c % 9 = 7)
    (hB : (7 * c) % 27 < 18) (hC : c % 9 = 4 → 27 ≤ (7 * c) % 81)
    (hD : c % 9 = 7 → ((7 * c) % 81 < 27 ∨ 54 ≤ (7 * c) % 81)) : omegaShadowTailF (3 * c) := by
  have hL : lteCoeff 1 = 7 := by decide
  have h27 : (3:Nat)^(1+2) = 27 := by decide
  have h81 : (3:Nat)^(1+3) = 81 := by decide
  have h18 : 2 * (3:Nat)^(1+1) = 18 := by decide
  have h54 : 2 * (3:Nat)^(1+2) = 54 := by decide
  have hB' : (lteCoeff 1 * c) % 3^(1+2) < 2 * 3^(1+1) := by rw [hL, h27, h18]; exact hB
  have hC' : c % 9 = 4 → 3^(1+2) ≤ (lteCoeff 1 * c) % 3^(1+3) := by
    intro h4
    rw [hL, h27, h81]
    exact hC h4
  have hD' : c % 9 = 7 → ((lteCoeff 1 * c) % 3^(1+3) < 3^(1+2) ∨ 2 * 3^(1+2) ≤ (lteCoeff 1 * c) % 3^(1+3)) := by
    intro h7
    rw [hL, h27, h81, h54]
    exact hD h7
  exact op114_o3_tailF_of_linear 1 c (by decide) hc3 hclass hB' hC' hD' (fun k hk3 hk2 => absurd hk3 (by omega))

/-- **THE EIGHT SHEET-ONE REPRESENTATIVES** (exponents `12, 75, 93, 120, 129, 201, 210, 237`, all ≤ 256): each is a
shadow-window exponent, decided by the kernel.  LABEL: NEW (kernel decide × `op114_o3_tailF_sheet_one_of_linear`). -/
theorem op114_o3_tailF_rep_12 : omegaShadowTailF (3 * 4) :=
  op114_o3_tailF_sheet_one_of_linear 4 (by decide) (Or.inl (by decide)) (by decide) (fun _ => by decide)
    (fun h => absurd h (by decide))

/-- Sheet-one representative `225`: a shadow-window exponent, decided by the kernel.  LABEL: NEW (kernel decide ×
`op114_o3_tailF_sheet_one_of_linear`). -/
theorem op114_o3_tailF_rep_75 : omegaShadowTailF (3 * 25) :=
  op114_o3_tailF_sheet_one_of_linear 25 (by decide) (Or.inr (by decide)) (by decide)
    (fun h => absurd h (by decide)) (fun _ => Or.inl (by decide))

/-- Sheet-one representative `279`: a shadow-window exponent, decided by the kernel.  LABEL: NEW (kernel decide ×
`op114_o3_tailF_sheet_one_of_linear`). -/
theorem op114_o3_tailF_rep_93 : omegaShadowTailF (3 * 31) :=
  op114_o3_tailF_sheet_one_of_linear 31 (by decide) (Or.inl (by decide)) (by decide) (fun _ => by decide)
    (fun h => absurd h (by decide))

/-- Sheet-one representative `360`: a shadow-window exponent, decided by the kernel.  LABEL: NEW (kernel decide ×
`op114_o3_tailF_sheet_one_of_linear`). -/
theorem op114_o3_tailF_rep_120 : omegaShadowTailF (3 * 40) :=
  op114_o3_tailF_sheet_one_of_linear 40 (by decide) (Or.inl (by decide)) (by decide) (fun _ => by decide)
    (fun h => absurd h (by decide))

/-- Sheet-one representative `387`: a shadow-window exponent, decided by the kernel.  LABEL: NEW (kernel decide ×
`op114_o3_tailF_sheet_one_of_linear`). -/
theorem op114_o3_tailF_rep_129 : omegaShadowTailF (3 * 43) :=
  op114_o3_tailF_sheet_one_of_linear 43 (by decide) (Or.inr (by decide)) (by decide)
    (fun h => absurd h (by decide)) (fun _ => Or.inr (by decide))

/-- Sheet-one representative `603`: a shadow-window exponent, decided by the kernel.  LABEL: NEW (kernel decide ×
`op114_o3_tailF_sheet_one_of_linear`). -/
theorem op114_o3_tailF_rep_201 : omegaShadowTailF (3 * 67) :=
  op114_o3_tailF_sheet_one_of_linear 67 (by decide) (Or.inl (by decide)) (by decide) (fun _ => by decide)
    (fun h => absurd h (by decide))

/-- Sheet-one representative `630`: a shadow-window exponent, decided by the kernel.  LABEL: NEW (kernel decide ×
`op114_o3_tailF_sheet_one_of_linear`). -/
theorem op114_o3_tailF_rep_210 : omegaShadowTailF (3 * 70) :=
  op114_o3_tailF_sheet_one_of_linear 70 (by decide) (Or.inr (by decide)) (by decide)
    (fun h => absurd h (by decide)) (fun _ => Or.inl (by decide))

/-- Sheet-one representative `711`: a shadow-window exponent, decided by the kernel.  LABEL: NEW (kernel decide ×
`op114_o3_tailF_sheet_one_of_linear`). -/
theorem op114_o3_tailF_rep_237 : omegaShadowTailF (3 * 79) :=
  op114_o3_tailF_sheet_one_of_linear 79 (by decide) (Or.inr (by decide)) (by decide)
    (fun h => absurd h (by decide)) (fun _ => Or.inr (by decide))

/-- **THE SHEET-TWO REPRESENTATIVES** (exponents `36 = 9 * 4` and `63 = 9 * 7`): `lteCoeff 2 = 9709`, decided by the
kernel at the cubed modulus 243 and the tower level `k = 3`.  LABEL: NEW (kernel decide ×
`op114_o3_tailF_of_linear`). -/
theorem op114_o3_tailF_rep_36 : omegaShadowTailF (3^2 * 4) :=
  op114_o3_tailF_of_linear 2 4 (by decide) (by decide) (Or.inl (by decide)) (by decide) (fun _ => by decide)
    (fun _ => by decide) (fun k hk3 hk2 => by rw [show k = 3 from by omega]; decide)

/-- Sheet-two representative `63 = 9 * 7`, decided at the cubed modulus 243 and tower level `k = 3`.  LABEL: NEW
(kernel decide × `op114_o3_tailF_of_linear`). -/
theorem op114_o3_tailF_rep_63 : omegaShadowTailF (3^2 * 7) :=
  op114_o3_tailF_of_linear 2 7 (by decide) (by decide) (Or.inr (by decide)) (by decide)
    (fun h => absurd h (by decide)) (fun _ => Or.inr (by decide))
    (fun k hk3 hk2 => by rw [show k = 3 from by omega]; decide)

/-- The canonical decomposition of an exponent in a residue class of sheet `s`: `K ≡ 3^s * c` modulo `3^(2s+3)` means
`K = 3^s * core` with `core ≡ c` modulo the cubed cut modulus.  LABEL: NEW (arithmetic). -/
theorem op114_o3_class_decomposition (s c K : Nat) (hK : K % 3^(2*s+3) = 3^s * c) :
    ∃ core : Nat, K = 3^s * core ∧ core % 3^(s+3) = c % 3^(s+3) := by
  have hsplit : 3^(2*s+3) = 3^s * 3^(s+3) := by rw [← Nat.pow_add]; congr 1; omega
  have hKeq : K = 3^s * c + 3^(2*s+3) * (K / 3^(2*s+3)) := by
    rw [← hK, Nat.mod_add_div K (3^(2*s+3))]
  refine ⟨c + 3^(s+3) * (K / 3^(2*s+3)), ?_, ?_⟩
  · rw [Nat.mul_add, ← Nat.mul_assoc, ← hsplit]
    exact hKeq
  · exact Nat.add_mul_mod_self_left _ _ _

/-- **THE CLASS LAW.**  Every exponent in the residue class of a sheet-`s` representative (`s ≥ 1`, representative
`3^s * c` a shadow-window exponent) is a shadow-window exponent.  LABEL: NEW (`op114_o3_class_decomposition` ×
`op114_o3_tailF_transport`). -/
theorem op114_o3_tailF_of_class (s c K : Nat) (hs : 1 ≤ s) (hc3 : ¬ 3 ∣ c)
    (hrep : omegaShadowTailF (3^s * c)) (hK : K % 3^(2*s+3) = 3^s * c) : omegaShadowTailF K := by
  obtain ⟨core, hKc, hmod⟩ := op114_o3_class_decomposition s c K hK
  rw [hKc]
  exact op114_o3_tailF_transport s c core hs hc3 hmod hrep

/-- **THE EIGHT SHEET-ONE CLASSES.**  Every `K ≡ 12, 75, 93, 120, 129, 201, 210, 237 (mod 243)` satisfies
`omegaShadowTailF K` — the rows `1 .. 5` of `4^K` are decided by `K mod 243`.  LABEL: NEW (`op114_o3_tailF_of_class`
× the eight representatives). -/
theorem op114_o3_tailF_of_class_12 (K : Nat) (hK : K % 243 = 12) : omegaShadowTailF K := by
  rw [← show (3:Nat)^1 * 4 = 12 from by decide, ← show (3:Nat)^(2*1+3) = 243 from by decide] at hK
  exact op114_o3_tailF_of_class 1 4 K (by decide) (by decide) op114_o3_tailF_rep_12 hK

/-- Every `K ≡ 75 (mod 243)` satisfies `omegaShadowTailF K`.  LABEL: NEW (`op114_o3_tailF_of_class` × the
representative). -/
theorem op114_o3_tailF_of_class_75 (K : Nat) (hK : K % 243 = 75) : omegaShadowTailF K := by
  rw [← show (3:Nat)^1 * 25 = 75 from by decide, ← show (3:Nat)^(2*1+3) = 243 from by decide] at hK
  exact op114_o3_tailF_of_class 1 25 K (by decide) (by decide) op114_o3_tailF_rep_75 hK

/-- Every `K ≡ 93 (mod 243)` satisfies `omegaShadowTailF K`.  LABEL: NEW (`op114_o3_tailF_of_class` × the
representative). -/
theorem op114_o3_tailF_of_class_93 (K : Nat) (hK : K % 243 = 93) : omegaShadowTailF K := by
  rw [← show (3:Nat)^1 * 31 = 93 from by decide, ← show (3:Nat)^(2*1+3) = 243 from by decide] at hK
  exact op114_o3_tailF_of_class 1 31 K (by decide) (by decide) op114_o3_tailF_rep_93 hK

/-- Every `K ≡ 120 (mod 243)` satisfies `omegaShadowTailF K`.  LABEL: NEW (`op114_o3_tailF_of_class` × the
representative). -/
theorem op114_o3_tailF_of_class_120 (K : Nat) (hK : K % 243 = 120) : omegaShadowTailF K := by
  rw [← show (3:Nat)^1 * 40 = 120 from by decide, ← show (3:Nat)^(2*1+3) = 243 from by decide] at hK
  exact op114_o3_tailF_of_class 1 40 K (by decide) (by decide) op114_o3_tailF_rep_120 hK

/-- Every `K ≡ 129 (mod 243)` satisfies `omegaShadowTailF K`.  LABEL: NEW (`op114_o3_tailF_of_class` × the
representative). -/
theorem op114_o3_tailF_of_class_129 (K : Nat) (hK : K % 243 = 129) : omegaShadowTailF K := by
  rw [← show (3:Nat)^1 * 43 = 129 from by decide, ← show (3:Nat)^(2*1+3) = 243 from by decide] at hK
  exact op114_o3_tailF_of_class 1 43 K (by decide) (by decide) op114_o3_tailF_rep_129 hK

/-- Every `K ≡ 201 (mod 243)` satisfies `omegaShadowTailF K`.  LABEL: NEW (`op114_o3_tailF_of_class` × the
representative). -/
theorem op114_o3_tailF_of_class_201 (K : Nat) (hK : K % 243 = 201) : omegaShadowTailF K := by
  rw [← show (3:Nat)^1 * 67 = 201 from by decide, ← show (3:Nat)^(2*1+3) = 243 from by decide] at hK
  exact op114_o3_tailF_of_class 1 67 K (by decide) (by decide) op114_o3_tailF_rep_201 hK

/-- Every `K ≡ 210 (mod 243)` satisfies `omegaShadowTailF K`.  LABEL: NEW (`op114_o3_tailF_of_class` × the
representative). -/
theorem op114_o3_tailF_of_class_210 (K : Nat) (hK : K % 243 = 210) : omegaShadowTailF K := by
  rw [← show (3:Nat)^1 * 70 = 210 from by decide, ← show (3:Nat)^(2*1+3) = 243 from by decide] at hK
  exact op114_o3_tailF_of_class 1 70 K (by decide) (by decide) op114_o3_tailF_rep_210 hK

/-- Every `K ≡ 237 (mod 243)` satisfies `omegaShadowTailF K`.  LABEL: NEW (`op114_o3_tailF_of_class` × the
representative). -/
theorem op114_o3_tailF_of_class_237 (K : Nat) (hK : K % 243 = 237) : omegaShadowTailF K := by
  rw [← show (3:Nat)^1 * 79 = 237 from by decide, ← show (3:Nat)^(2*1+3) = 243 from by decide] at hK
  exact op114_o3_tailF_of_class 1 79 K (by decide) (by decide) op114_o3_tailF_rep_237 hK

/-- **THE TWO SHEET-TWO CLASSES.**  Every `K ≡ 36` or `K ≡ 63 (mod 2187)` satisfies `omegaShadowTailF K` — rows
`1 .. 7` of `4^K` decided by the residue.  LABEL: NEW (`op114_o3_tailF_of_class` × the representatives). -/
theorem op114_o3_tailF_of_class_36 (K : Nat) (hK : K % 2187 = 36) : omegaShadowTailF K := by
  rw [← show (3:Nat)^2 * 4 = 36 from by decide, ← show (3:Nat)^(2*2+3) = 2187 from by decide] at hK
  exact op114_o3_tailF_of_class 2 4 K (by decide) (by decide) op114_o3_tailF_rep_36 hK

/-- Every `K ≡ 63 (mod 2187)` satisfies `omegaShadowTailF K`.  LABEL: NEW (`op114_o3_tailF_of_class` × the
representative). -/
theorem op114_o3_tailF_of_class_63 (K : Nat) (hK : K % 2187 = 63) : omegaShadowTailF K := by
  rw [← show (3:Nat)^2 * 7 = 63 from by decide, ← show (3:Nat)^(2*2+3) = 2187 from by decide] at hK
  exact op114_o3_tailF_of_class 2 7 K (by decide) (by decide) op114_o3_tailF_rep_63 hK

/-- The eight sheet-one residues of the shadow window, as one predicate on `K % 243`. -/
def op114_o3Good243 (r : Nat) : Prop :=
  r = 12 ∨ r = 75 ∨ r = 93 ∨ r = 120 ∨ r = 129 ∨ r = 201 ∨ r = 210 ∨ r = 237

/-- **THE SHEET-ONE LIST IS COMPLETE.**  A sheet-one exponent (`3 ∣ K`, `9 ∤ K`) satisfies `omegaShadowTailF` IF AND
ONLY IF its residue modulo 243 is one of the eight: the core modulo 81 runs through eighteen shadow classes, and the
kernel decides which of them keep rows 4 and 5 of `4^K` free of the digit two.  LABEL: NEW (the window clauses in
linear form × one bounded `Fin 81` decision × the eight class theorems). -/
theorem op114_o3_tailF_sheet_one_iff (K : Nat) (h3 : K % 3 = 0) (h9 : ¬ 9 ∣ K) :
    omegaShadowTailF K ↔ op114_o3Good243 (K % 243) := by
  constructor
  · intro h
    obtain ⟨s, core, hsc, hc3, hA, hB, hC, hD, hE, hF⟩ := h
    have hs1 : s = 1 := by
      rcases Nat.lt_or_ge s 1 with h0 | h1
      · have hKc : K = core := by rw [hsc, (by omega : s = 0), Nat.pow_zero, Nat.one_mul]
        exact absurd (by rw [← hKc]; exact (Nat.dvd_iff_mod_eq_zero).mpr h3) hc3
      · rcases Nat.lt_or_ge s 2 with hlt | hge
        · exact by omega
        · exfalso
          obtain ⟨d, hd⟩ : ∃ d, s = 2 + d := ⟨s - 2, by omega⟩
          apply h9
          have hd9 : (9:Nat) ∣ 3^s := by
            rw [hd, Nat.pow_add]
            exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by decide : 2 ≤ 2)) (Nat.dvd_mul_right _ _)
          have hdK : 3^s ∣ K := by rw [hsc]; exact Nat.dvd_mul_right _ _
          exact Nat.dvd_trans hd9 hdK
    subst hs1
    have hKc : K = 3 * core := by rw [hsc, Nat.pow_one]
    have hc1 : core % 3 = 1 := by rcases hA with h4 | ⟨h0, h1⟩ | ⟨hs1', h7⟩ <;> omega
    have hL : lteCoeff 1 = 7 := by decide
    have h27 : (3:Nat)^(1+2) = 27 := by decide
    have h81 : (3:Nat)^(1+3) = 81 := by decide
    have h18 : 2 * (3:Nat)^(1+1) = 18 := by decide
    have h54 : 2 * (3:Nat)^(1+2) = 54 := by decide
    rw [omega_cut_word_mod_pow2 1 core hc1, hL, h27, h18] at hB
    have hC' := hC (by decide)
    rw [hL, h27, h81] at hC'
    have hD' := hD (by decide)
    rw [hL, h27, h81, h54] at hD'
    have hr : core % 81 < 81 := Nat.mod_lt _ (by decide)
    have hself9 : (core % 81) % 9 = core % 9 := Nat.mod_mod_of_dvd core (by decide : (9:Nat) ∣ 81)
    have hself27 : (core % 81) % 27 = core % 27 := Nat.mod_mod_of_dvd core (by decide : (27:Nat) ∣ 81)
    have hself81 : (core % 81) % 81 = core % 81 := Nat.mod_eq_of_lt hr
    have hclass : (core % 81) % 9 = 4 ∨ (core % 81) % 9 = 7 := by
      rw [hself9]
      rcases hA with h4 | ⟨h0, h1⟩ | ⟨hs1', h7⟩
      · exact Or.inl h4
      · exact absurd h0 (by decide)
      · exact Or.inr h7
    have hB'' : (7 * (core % 81)) % 27 < 18 := by
      have he : (7 * (core % 81)) % 27 = (7 * core) % 27 := by
        rw [Nat.mul_mod 7 (core % 81) 27, Nat.mul_mod 7 core 27, hself27]
      rw [he]
      exact hB
    have hC'' : (core % 81) % 9 = 4 → 27 ≤ (7 * (core % 81)) % 81 := by
      intro h4
      have he : (7 * (core % 81)) % 81 = (7 * core) % 81 := by
        rw [Nat.mul_mod 7 (core % 81) 81, Nat.mul_mod 7 core 81, hself81]
      rw [he]
      exact hC' (hself9.symm.trans h4)
    have hD'' : (core % 81) % 9 = 7 → ((7 * (core % 81)) % 81 < 27 ∨ 54 ≤ (7 * (core % 81)) % 81) := by
      intro h7
      have he : (7 * (core % 81)) % 81 = (7 * core) % 81 := by
        rw [Nat.mul_mod 7 (core % 81) 81, Nat.mul_mod 7 core 81, hself81]
      rw [he]
      exact hD' (hself9.symm.trans h7)
    have hall : ∀ q : Fin 81, ((q : Nat) % 9 = 4 ∨ (q : Nat) % 9 = 7) → (7 * (q : Nat)) % 27 < 18 →
        ((q : Nat) % 9 = 4 → 27 ≤ (7 * (q : Nat)) % 81) →
        ((q : Nat) % 9 = 7 → ((7 * (q : Nat)) % 81 < 27 ∨ 54 ≤ (7 * (q : Nat)) % 81)) →
        ((q : Nat) = 4 ∨ (q : Nat) = 25 ∨ (q : Nat) = 31 ∨ (q : Nat) = 40 ∨ (q : Nat) = 43 ∨
          (q : Nat) = 67 ∨ (q : Nat) = 70 ∨ (q : Nat) = 79) := by decide
    have hq := hall ⟨core % 81, hr⟩ hclass hB'' hC'' hD''
    have hK243 : K % 243 = 3 * (core % 81) := by
      have hE : 3 * core = 3 * (core % 81) + 243 * (core / 81) := by
        have h1 : 3 * core = 3 * (core % 81 + 81 * (core / 81)) := by rw [Nat.mod_add_div]
        rw [h1, Nat.mul_add, ← Nat.mul_assoc, show (3:Nat) * 81 = 243 from by decide]
      rw [hKc, hE, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hK243]
    have hg : ∀ r : Nat, (r = 4 ∨ r = 25 ∨ r = 31 ∨ r = 40 ∨ r = 43 ∨ r = 67 ∨ r = 70 ∨ r = 79) →
        op114_o3Good243 (3 * r) := by
      intro r h
      rcases h with h4 | h25 | h31 | h40 | h43 | h67 | h70 | h79
      · exact Or.inl (by rw [h4])
      · exact Or.inr (Or.inl (by rw [h25]))
      · exact Or.inr (Or.inr (Or.inl (by rw [h31])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h40]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h43])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h67]))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h70])))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h79])))))))
    have hq' : core % 81 = 4 ∨ core % 81 = 25 ∨ core % 81 = 31 ∨ core % 81 = 40 ∨ core % 81 = 43 ∨
        core % 81 = 67 ∨ core % 81 = 70 ∨ core % 81 = 79 := hq
    exact hg _ hq'
  · intro h
    rcases h with h12 | h75 | h93 | h120 | h129 | h201 | h210 | h237
    · exact op114_o3_tailF_of_class_12 K h12
    · exact op114_o3_tailF_of_class_75 K h75
    · exact op114_o3_tailF_of_class_93 K h93
    · exact op114_o3_tailF_of_class_120 K h120
    · exact op114_o3_tailF_of_class_129 K h129
    · exact op114_o3_tailF_of_class_201 K h201
    · exact op114_o3_tailF_of_class_210 K h210
    · exact op114_o3_tailF_of_class_237 K h237

/-- **THE ASSEMBLY — tailF's hypothesis holds on every covered class.**  The ten kernel-decided classes carry
`omegaShadowTailF`: eight modulo 243 (sheet one), two modulo 2187 (sheet two).
LABEL: NEW (the ten class theorems). -/
theorem op114_o3_tailF_of_covered (K : Nat)
    (h : op114_o3Good243 (K % 243) ∨ K % 2187 = 36 ∨ K % 2187 = 63) :
    omegaShadowTailF K := by
  rcases h with h243 | h36 | h63
  · rcases h243 with h12 | h75 | h93 | h120 | h129 | h201 | h210 | h237
    · exact op114_o3_tailF_of_class_12 K h12
    · exact op114_o3_tailF_of_class_75 K h75
    · exact op114_o3_tailF_of_class_93 K h93
    · exact op114_o3_tailF_of_class_120 K h120
    · exact op114_o3_tailF_of_class_129 K h129
    · exact op114_o3_tailF_of_class_201 K h201
    · exact op114_o3_tailF_of_class_210 K h210
    · exact op114_o3_tailF_of_class_237 K h237
  · exact op114_o3_tailF_of_class_36 K h36
  · exact op114_o3_tailF_of_class_63 K h63

/-- The rows of a class exponent: on the class of a sheet-`s` representative, every row of `4^K` up to `2s+3` is free
of the digit two.  LABEL: NEW (`op114_o3_tailF_iff_window` × `op114_o3_tailF_of_class`). -/
theorem op114_o3_window_rows_of_class (s c K : Nat) (hs : 1 ≤ s) (hc3 : ¬ 3 ∣ c)
    (hrep : omegaShadowTailF (3^s * c)) (hK : K % 3^(2*s+3) = 3^s * c) :
    ∀ p : Nat, p ≤ 2*s+3 → digit3 (4^K) p ≠ 2 := by
  obtain ⟨core, hKc, hmod⟩ := op114_o3_class_decomposition s c K hK
  obtain ⟨s0, c0, heq0, hc30, hA0, hrows0, hall0⟩ :=
    (op114_o3_tailF_iff_window (3^s * c)).mp hrep
  obtain ⟨rfl, rfl⟩ := op114_o3_sheet_unique s s0 c c0 hc3 hc30 heq0
  have hc1c : c % 3 = 1 := by rcases hA0 with h4 | ⟨h0, h1⟩ | ⟨hs1, h7⟩ <;> omega
  have hc1 : core % 3 = 1 := by
    have hm := op114_o3_mod_transport core c 3 (3^(s+3)) (Nat.pow_dvd_pow 3 (by omega : 1 ≤ s+3)) hmod
    rw [hc1c] at hm
    omega
  have hfree : ¬ 3 ∣ core := fun hd => absurd (Nat.dvd_iff_mod_eq_zero.mp hd) (by omega)
  obtain ⟨s', core', hsc, hc3', hA, hrows, hall⟩ :=
    (op114_o3_tailF_iff_window K).mp (op114_o3_tailF_of_class s c K hs hc3 hrep hK)
  obtain ⟨rfl, _⟩ := op114_o3_sheet_unique s s' core core' hfree hc3' (by rw [← hKc]; exact hsc)
  intro p hp
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · have hKpos : 0 < K := by
      rw [hKc]
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [op114_o3_row_zero K hKpos]
    decide
  · exact hrows p hpos (by omega)

/-- **WHAT THE COVERED CLASSES BUY THROUGH THE TERMINAL INPUT.**  On a covered class above the floor, tailF's witness
sits ABOVE the shadow window: row `≥ 2s+4` (row `≥ 6` on the eight sheet-one classes).  The residual of the terminal
input on these classes is exactly the rows above the window.  LABEL: NEW (the terminal input ×
`op114_o3_window_rows_of_class`). -/
theorem op114_o3_witness_above_window (hT : four_power_omega_shadow_wave_tailF) (s c K : Nat) (hs : 1 ≤ s)
    (hc3 : ¬ 3 ∣ c) (hrep : omegaShadowTailF (3^s * c)) (hK : K % 3^(2*s+3) = 3^s * c) (hK500 : 500 < K) :
    ∃ p : Nat, 2*s+4 ≤ p ∧ digit3 (4^K) p = 2 := by
  obtain ⟨p, hp⟩ := hT K hK500 (op114_o3_tailF_of_class s c K hs hc3 hrep hK)
  refine ⟨p, ?_, hp⟩
  rcases Nat.lt_or_ge p (2*s+4) with hlt | hge
  · exact absurd (op114_o3_window_rows_of_class s c K hs hc3 hrep hK p (by omega) hp) (by decide)
  · exact hge

/-- The sheet-one form: under tailF, every `K > 500` in the eight classes owns its digit two at a row `≥ 6`.
LABEL: NEW (`op114_o3_witness_above_window` × the eight representatives). -/
theorem op114_o3_digit_above_six_of_tailF (hT : four_power_omega_shadow_wave_tailF) (K : Nat)
    (h : op114_o3Good243 (K % 243)) (hK500 : 500 < K) : ∃ p : Nat, 6 ≤ p ∧ digit3 (4^K) p = 2 := by
  have h243 : (3:Nat)^(2*1+3) = 243 := by decide
  rcases h with h12 | h75 | h93 | h120 | h129 | h201 | h210 | h237
  · have hK : K % 3^(2*1+3) = 3^1 * 4 := by rw [h243]; exact h12
    obtain ⟨p, hp, hd⟩ := op114_o3_witness_above_window hT 1 4 K (by decide) (by decide)
      op114_o3_tailF_rep_12 hK hK500
    exact ⟨p, by omega, hd⟩
  · have hK : K % 3^(2*1+3) = 3^1 * 25 := by rw [h243]; exact h75
    obtain ⟨p, hp, hd⟩ := op114_o3_witness_above_window hT 1 25 K (by decide) (by decide)
      op114_o3_tailF_rep_75 hK hK500
    exact ⟨p, by omega, hd⟩
  · have hK : K % 3^(2*1+3) = 3^1 * 31 := by rw [h243]; exact h93
    obtain ⟨p, hp, hd⟩ := op114_o3_witness_above_window hT 1 31 K (by decide) (by decide)
      op114_o3_tailF_rep_93 hK hK500
    exact ⟨p, by omega, hd⟩
  · have hK : K % 3^(2*1+3) = 3^1 * 40 := by rw [h243]; exact h120
    obtain ⟨p, hp, hd⟩ := op114_o3_witness_above_window hT 1 40 K (by decide) (by decide)
      op114_o3_tailF_rep_120 hK hK500
    exact ⟨p, by omega, hd⟩
  · have hK : K % 3^(2*1+3) = 3^1 * 43 := by rw [h243]; exact h129
    obtain ⟨p, hp, hd⟩ := op114_o3_witness_above_window hT 1 43 K (by decide) (by decide)
      op114_o3_tailF_rep_129 hK hK500
    exact ⟨p, by omega, hd⟩
  · have hK : K % 3^(2*1+3) = 3^1 * 67 := by rw [h243]; exact h201
    obtain ⟨p, hp, hd⟩ := op114_o3_witness_above_window hT 1 67 K (by decide) (by decide)
      op114_o3_tailF_rep_201 hK hK500
    exact ⟨p, by omega, hd⟩
  · have hK : K % 3^(2*1+3) = 3^1 * 70 := by rw [h243]; exact h210
    obtain ⟨p, hp, hd⟩ := op114_o3_witness_above_window hT 1 70 K (by decide) (by decide)
      op114_o3_tailF_rep_210 hK hK500
    exact ⟨p, by omega, hd⟩
  · have hK : K % 3^(2*1+3) = 3^1 * 79 := by rw [h243]; exact h237
    obtain ⟨p, hp, hd⟩ := op114_o3_witness_above_window hT 1 79 K (by decide) (by decide)
      op114_o3_tailF_rep_237 hK hK500
    exact ⟨p, by omega, hd⟩

/-! ## §3 What the shadow wave buys over the climb -/

/-- **THE CLIMB PAYS THE TERMINAL INPUT.**  The climb — a Happy cell (pair demand) at a row `≥ 3` for EVERY exponent
`≥ 8` — implies tailF — a digit two (digit demand) for shadow-window exponents `> 500`.  This is the implication that
holds between them; the reverse would turn a digit into a pair.  LABEL: NEW (the climb × the terminal input). -/
theorem op114_o3_tailF_of_climb (hC : four_power_happy_climb) : four_power_omega_shadow_wave_tailF := by
  intro K hK _
  obtain ⟨p, _, hcell⟩ := hC K (by omega)
  exact ⟨p, hcell.1⟩

/-- A shadow-window exponent divisible by three sits above sheet zero, so its window covers rows `1 .. 5`.
LABEL: NEW (`op114_o3_tailF_iff_window`). -/
theorem op114_o3_sheet_pos_of_dvd (K : Nat) (h3 : K % 3 = 0) (h : omegaShadowTailF K) :
    ∀ p : Nat, 1 ≤ p → p ≤ 5 → digit3 (4^K) p ≠ 2 := by
  obtain ⟨s, core, hsc, hc3, hA, hrows, hall⟩ := (op114_o3_tailF_iff_window K).mp h
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · exfalso
    have hKc : K = core := by rw [hsc, h0, Nat.pow_zero, Nat.one_mul]
    apply hc3
    rw [← hKc]
    exact (Nat.dvd_iff_mod_eq_zero).mpr h3
  · exact fun p hp1 hp5 => hrows p hp1 (by omega)

/-- **A SHADOW-WINDOW EXPONENT ABOVE SHEET ZERO LIES IN THE CLIMB'S RESIDUAL.**  For `3 ∣ K` the window covers rows
`1 .. 5` at least, so `4^K` owns NO Happy cell at rows 3, 4, 5 — the exponent sits in the residual the climb still has
to pay (rows `≥ 6`).  LABEL: NEW (`op114_o3_tailF_iff_window`). -/
theorem op114_o3_no_gate_in_window (K : Nat) (h3 : K % 3 = 0) (h : omegaShadowTailF K) :
    ∀ p : Nat, 3 ≤ p → p ≤ 5 → ¬ HappyCell (carry4 (4^K) p) (digit3 (4^K) p) := by
  intro p hp3 hp5 hcell
  exact op114_o3_sheet_pos_of_dvd K h3 h p (by omega) (by omega) hcell.1

/-- **ON THE CLIMB'S RESIDUAL THE CLIMB PAYS A PAIR ABOVE THE WINDOW, THE TERMINAL INPUT ONLY A DIGIT.**  For a
shadow-window exponent `K ≥ 8` with `3 ∣ K`, the climb gives a Happy cell at a row `≥ 6`.  LABEL: NEW (the climb ×
`op114_o3_no_gate_in_window`). -/
theorem op114_o3_gate_above_window_of_climb (hC : four_power_happy_climb) (K : Nat) (hK : 8 ≤ K)
    (h3 : K % 3 = 0) (h : omegaShadowTailF K) :
    ∃ p : Nat, 6 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p) := by
  obtain ⟨p, hp3, hcell⟩ := hC K hK
  refine ⟨p, ?_, hcell⟩
  rcases Nat.lt_or_ge p 6 with hlt | hge
  · exact absurd (op114_o3_no_gate_in_window K h3 h p hp3 (by omega) hcell) (by decide)
  · exact hge

/-- The same exponent under the terminal input: a digit two at a row `≥ 6` — no carry is demanded.
LABEL: NEW (`op114_o3_sheet_pos_of_dvd` × the terminal input). -/
theorem op114_o3_digit_above_window_of_tailF (hT : four_power_omega_shadow_wave_tailF) (K : Nat)
    (h3 : K % 3 = 0) (h : omegaShadowTailF K) (hK500 : 500 < K) :
    ∃ p : Nat, 6 ≤ p ∧ digit3 (4^K) p = 2 := by
  obtain ⟨p, hp⟩ := hT K hK500 h
  have hrows := op114_o3_sheet_pos_of_dvd K h3 h
  have hKpos : 0 < K := by
    have hne : K % 3 = 0 := h3
    omega
  refine ⟨p, ?_, hp⟩
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · rw [op114_o3_row_zero K hKpos] at hp
    exact absurd hp (by decide)
  · rcases Nat.lt_or_ge p 6 with hlt | hge
    · exact absurd (hrows p hpos (by omega) hp) (by decide)
    · exact hge

#print axioms op114_o3_window_gen
#print axioms op114_o3_window
#print axioms op114_o3_window'
#print axioms op114_o3_slice
#print axioms op114_o3_rows_below
#print axioms op114_o3_row_zero
#print axioms op114_o3_row_cut_two
#print axioms op114_o3_row_tower
#print axioms op114_o3_row_sheet
#print axioms op114_o3_residue_four
#print axioms op114_o3_residue_seven
#print axioms op114_o3_third_four
#print axioms op114_o3_third_seven
#print axioms op114_o3_row_second_sheet_four
#print axioms op114_o3_row_second_sheet_seven
#print axioms op114_o3_row_three_sheet_zero
#print axioms op114_o3_tailF_iff_window
#print axioms op114_o3_tailF_iff_cantorian
#print axioms op114_o3_tailF_of_cantorian
#print axioms op114_o3_no_cantorian_of_tailF
#print axioms op114_o3_tailF_one
#print axioms op114_o3_tailF_four
#print axioms op114_o3_mod_transport
#print axioms op114_o3_sheet_unique
#print axioms op114_o3_tailF_transport
#print axioms op114_o3_tailF_of_linear
#print axioms op114_o3_tailF_sheet_one_of_linear
#print axioms op114_o3_tailF_rep_12
#print axioms op114_o3_tailF_rep_75
#print axioms op114_o3_tailF_rep_93
#print axioms op114_o3_tailF_rep_120
#print axioms op114_o3_tailF_rep_129
#print axioms op114_o3_tailF_rep_201
#print axioms op114_o3_tailF_rep_210
#print axioms op114_o3_tailF_rep_237
#print axioms op114_o3_tailF_rep_36
#print axioms op114_o3_tailF_rep_63
#print axioms op114_o3_class_decomposition
#print axioms op114_o3_tailF_of_class
#print axioms op114_o3_tailF_of_class_12
#print axioms op114_o3_tailF_of_class_75
#print axioms op114_o3_tailF_of_class_93
#print axioms op114_o3_tailF_of_class_120
#print axioms op114_o3_tailF_of_class_129
#print axioms op114_o3_tailF_of_class_201
#print axioms op114_o3_tailF_of_class_210
#print axioms op114_o3_tailF_of_class_237
#print axioms op114_o3_tailF_of_class_36
#print axioms op114_o3_tailF_of_class_63
#print axioms op114_o3_tailF_sheet_one_iff
#print axioms op114_o3_tailF_of_covered
#print axioms op114_o3_window_rows_of_class
#print axioms op114_o3_witness_above_window
#print axioms op114_o3_digit_above_six_of_tailF
#print axioms op114_o3_tailF_of_climb
#print axioms op114_o3_sheet_pos_of_dvd
#print axioms op114_o3_no_gate_in_window
#print axioms op114_o3_gate_above_window_of_climb
#print axioms op114_o3_digit_above_window_of_tailF
