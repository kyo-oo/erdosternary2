-- Operation 114, seat MY19 (wave 19, session 3): THE MOD-27 CYLINDER AS A WORLD FAMILY, AND THE TYPED 36-STATE CELL.
-- Boss's moves 19 and 15 (BOSS-PALETTE §5): move 19 — the mod-27 cylinder as a world family: `b ≡ 13 (mod 27)` ⇒
-- `Q_s(b) ≡ 19 (mod 27)` ⇒ "a NULL Happy Gate at position two" (DC:138-152); move 15 — the 36-state aligned cell
-- `C + 4w = e + 9C'` with the mass rotation `m' ≡ 4m (mod 35)` (DI:98-105), connected to MY16's alignment set and
-- MY13's mod-35 phase quotient.
-- Objects.  `gstNavigationConstant s b = Q_s(b) = 4^(3^s b) / 3^(s+1)` (ET L5102): the window of the power
-- `4^(3^s b)` above row `s` (`4^(3^s b) = 1 + 3^(s+1) · Q_s(b)`, MY11 `op114_my11_decomp`).  Digit `p` of the
-- window is digit `s+1+p` of the power (S4 `op114_s4_navigation_digit_is_power_digit`).  `gstCarryS`/`gstDigitS`
-- (ET L8991/L8993) are `carry4`/`digit3`; `HappyCell C d := d = 2 ∧ (C = 0 ∨ C = 3)` (GSTU2DEventTransport L11):
-- a digit two with carry zero is a NULL Happy Gate.
-- Repository mathematics only: ErdosTernary2.lean, S3ResidueNavigationLaw, S4OdometerCutLaw, MY11CardinalChainLaw,
-- MY13OrientationTrapLaw, MY16AlignmentLaw, MX2CanonicalSeparationLaw (all kernel-passed on the GitHub lane).  No Mathlib lemma is used.
-- Tactics: core Lean only (rw, exact, calc, refine, obtain, omega, `decide` on closed finite tables: 27 worlds,
-- 36 states, and the single instance `4^117`; no other power above 3^2 is decided by the kernel).  No sorry / admit /
-- axiom / native_decide / set_option.  Pre-checked on core Lean 4.33.0-rc2 through the byte-exact harness operation-114/wave-19/MY19/.
-- LABELS (SEAT-COMMON honesty bar; every theorem is preceded by a `-- LABEL:` line).  Counts: 21 NEW,
-- 18 RESTATEMENT, 16 AUX.
--   RESTATEMENT (of a repository theorem, in the chart's form or with a new proof): my19_carryS_eq_carry4,
--     my19_digitS_eq_digit3, my19Cell_C, my19Cell_w, my19Cell_mass, my19CellOut_C, my19CellOut_w (definitional);
--     my19_phase (S7 window law `op114_s7_window_prefix_nat` at K = 3, with S3 `c s % 27 = 16`; MY11 proof);
--     my19_class_mod (ET `gst_canonical_prefix_residueS` / S3 `op114_s3_class_mod27`; MY11 proof);
--     my19_world13_residue (S3 `op114_s3_navigation_constant_thirteen_mod27` = ET `gst_canonical_mod27_13_residueS`);
--     my19_power_row_window (S4 `op114_s4_navigation_digit_is_power_digit` / MX2 `mx2_digit_bridge`);
--     my19_power_carry_window (MX2 `mx2_carry_bridge`); my19_cell_step (MY13 `my13_two_row` through MY16
--     `my16Rot2`, a bridge); my19_cell_mass_rotation (MY13 `my13_recoordinate_mass` / MY16 `my16_two_mass_rotation`);
--     my19_seven_sector (MY13 `my13_trap_states` + `my13_intersection_cell`, enumerated);
--     my19_aligned_iff_sectors (MY13 `my13_intersection_cell` + MY16 `my16_aligned_two`, typed form);
--     my19_world13_mod945_even / my19_world13_mod945_odd (MY13 `my13_nav_classification` x S3 class 13).
--   NEW: the 27-world table and counts (my19_world_table_gate / _classes / _first / _early, my19_world_counts,
--     my19_world13_phase is AUX), the power laws (my19_gate_on_power, my19_null_gate_on_power, my19_first_worlds,
--     my19_world13, my19_world13_smallest), the typed cell on the exact energies (my19Cell, my19CellOut) and the
--     NULL-gate set (My19NullGate, my19_null_gate_physical, my19_null_gate_states, my19_null_gate_count),
--     the factor-5 enumeration and the three-structure intersection (my19_five_sector, my19_intersection), the gate
--     cells of the NULL worlds (my19_world13_cell, my19_null_world_gate_cells), the exact reach of the cylinder
--     (my19_nongate_row, my19_nongate_worlds, my19_survivor_worlds), the typed object My19Cylinder (my19_cylinder).
--   AUX (arithmetic helpers used inside the proofs): my19_pow3_dvd_pow3, my19_pow27_dvd, my19_three_dvd_pow,
--     my19_mul_mod_of_mod, my19_block_unit_mod27, my19_step_mod27, my19_world13_phase, my19_phase_of_core,
--     my19_window_digit, my19_window_carry, my19_power_quiet_row, my19_null_gate_iff_happy, my19_mass_sectors,
--     my19_mass_no_null_gate, my19_sector_table, my19_crt_mod945.
import ErdosTernary2
import S3ResidueNavigationLaw
import S4OdometerCutLaw
import MY11CardinalChainLaw
import MY13OrientationTrapLaw
import MY16AlignmentLaw
import MX2CanonicalSeparationLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

/-! ## 0. Definitional bridges -/

/-- `gstCarryS` (ET L8991) is `carry4` (GSTCanonicalSevenAxisBridge L25). -/
-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my19_carryS_eq_carry4 (R p : Nat) : gstCarryS R p = carry4 R p := rfl

/-- `gstDigitS` (ET L8993) is `digit3` (GSTCanonicalSevenAxisBridge L22). -/
-- LABEL: RESTATEMENT (definitional, `rfl`)
theorem my19_digitS_eq_digit3 (R p : Nat) : gstDigitS R p = digit3 R p := rfl

/-! ## 1. The linear law of the cylinder: `Q_s(b) ≡ 16·b (mod 27)` for `s ≥ 2` -/

-- LABEL: AUX
theorem my19_pow3_dvd_pow3 (k n : Nat) (hk : n ≤ k) : 3^n ∣ 3^k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add]
  exact Nat.dvd_mul_right _ _

-- LABEL: AUX
theorem my19_pow27_dvd (s : Nat) (hs : 2 ≤ s) : (27:Nat) ∣ 3^(s+1) := by
  rw [show (27:Nat) = 3^3 from by decide]
  exact my19_pow3_dvd_pow3 (s+1) 3 (by omega)

-- LABEL: AUX
theorem my19_three_dvd_pow (k : Nat) (hk : 1 ≤ k) : (3:Nat) ∣ 3^k := by
  rw [show (3:Nat) ^ k = 3 * 3^(k-1) from by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega]
  exact Nat.dvd_mul_right _ _

/-- `(x·y) % n = (x·(y % n)) % n`. -/
-- LABEL: AUX
theorem my19_mul_mod_of_mod (x y n : Nat) : (x * y) % n = (x * (y % n)) % n := by
  rw [Nat.mul_mod x y n, Nat.mul_mod x (y % n) n, Nat.mod_mod]

/-- The block unit: `4^(3^s) ≡ 1 (mod 27)` for `s ≥ 2` (`4^(3^s) = 1 + 3^(s+1)·c_s`, `27 ∣ 3^(s+1)`). -/
-- LABEL: AUX
theorem my19_block_unit_mod27 (s : Nat) (hs : 2 ≤ s) : 4^(3^s) % 27 = 1 := by
  have h := op114_my11_decomp s 1
  rw [Nat.mul_one] at h
  obtain ⟨q, hq⟩ := my19_pow27_dvd s hs
  rw [h, hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- The one-step law on Z/27 (MY11 `op114_my11_step` × the block unit × S3 `c s % 27 = 16`). -/
-- LABEL: AUX
theorem my19_step_mod27 (s b : Nat) (hs : 2 ≤ s) :
    gstNavigationConstant s (b + 1) % 27 = (16 + gstNavigationConstant s b % 27) % 27 := by
  rw [op114_my11_step s b (by omega), Nat.add_mod, Nat.mul_mod, my19_block_unit_mod27 s hs, Nat.one_mul,
    Nat.mod_mod, op114_s3_c_mod27 s hs]

/-- THE LINEAR LAW OF THE CYLINDER: for every depth `s ≥ 2` the residue of the window `Q_s(b)` modulo 27 is the
phase `16·b (mod 27)` — it depends on the core `b` through `b % 27` only, and on the depth not at all. -/
-- LABEL: RESTATEMENT of S7 `op114_s7_window_prefix_nat` (A2) at K = 3: the window law
-- `(4^(3^s·core) / 3^(s+1)) % 3^K = (omegaCutWord s 1 * core) % 3^K` for `K ≤ s+1`, with
-- `omegaCutWord s 1 = Q_s(1) = c_s ≡ 16 (mod 27)` (S3 `op114_s3_c_mod27`).  New proof through MY11's recurrence.
theorem my19_phase (s b : Nat) (hs : 2 ≤ s) : gstNavigationConstant s b % 27 = (16 * b) % 27 := by
  induction b with
  | zero => rw [op114_my11_Q_zero, Nat.mul_zero, Nat.zero_mod]
  | succ b ih =>
    have h16 : (16:Nat) % 27 = 16 := by decide
    have hm : (16 * (b + 1)) % 27 = (16 + (16 * b) % 27) % 27 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mod, h16, Nat.add_comm ((16 * b) % 27) 16]
    rw [my19_step_mod27 s b hs, ih, hm]

/-- CLASS LAW: the residue of the window modulo `3^k` depends on the core through `b % 3^k` only, at every depth. -/
-- LABEL: RESTATEMENT of ET `gst_canonical_prefix_residueS` / S3 `op114_s3_class_mod27` (new proof: the MY11 origin
-- laws `op114_my11_add` and `op114_my11_lift_pow3` — `Q_s(3^k·m) = 3^k·Q_{s+k}(m)`)
theorem my19_class_mod (s k b : Nat) :
    gstNavigationConstant s b % 3^k = gstNavigationConstant s (b % 3^k) % 3^k := by
  have hb : b % 3^k + (b / 3^k) * 3^k = b := by
    have h := Nat.mod_add_div b (3^k)
    rw [Nat.mul_comm] at h
    omega
  have hadd := op114_my11_add s (b % 3^k) ((b / 3^k) * 3^k)
  have hq : gstNavigationConstant s ((b / 3^k) * 3^k) = 3^k * gstNavigationConstant (s + k) (b / 3^k) := by
    rw [Nat.mul_comm]
    exact op114_my11_lift_pow3 s k _
  have hdvd : 3^k ∣ 4^(3^s * (b % 3^k)) * (3^k * gstNavigationConstant (s + k) (b / 3^k)) :=
    op114_my11_dvd_mul_left _ _ _ (Nat.dvd_mul_right _ _)
  calc gstNavigationConstant s b % 3^k
      = gstNavigationConstant s (b % 3^k + (b / 3^k) * 3^k) % 3^k := by rw [hb]
    _ = (gstNavigationConstant s (b % 3^k)
          + 4^(3^s * (b % 3^k)) * gstNavigationConstant s ((b / 3^k) * 3^k)) % 3^k := by rw [hadd]
    _ = (gstNavigationConstant s (b % 3^k)
          + 4^(3^s * (b % 3^k)) * (3^k * gstNavigationConstant (s + k) (b / 3^k))) % 3^k := by rw [hq]
    _ = gstNavigationConstant s (b % 3^k) % 3^k := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]

/-- The origin class 13: `b ≡ 13 (mod 27)` ⇒ `Q_s(b) ≡ 19 (mod 27)` for every `s ≥ 2` (DC:148-150). -/
-- LABEL: RESTATEMENT of S3 `op114_s3_navigation_constant_thirteen_mod27` (ET `gst_canonical_mod27_13_residueS` with
-- its three side conditions discharged): the MY11 origin-modulus route `Q_s(b) ≡ Q_s(13) (mod 3^3)`.
theorem my19_world13_residue (s b : Nat) (hs : 2 ≤ s) (hb : b % 27 = 13) :
    gstNavigationConstant s b % 27 = 19 := by
  -- REPAIR (lane run 52963038739): under Mathlib `27` and `3 ^ 3` are not matched; route each step explicitly.
  have h : (3:Nat) ^ 3 = 27 := by decide
  have hb' : b % 3 ^ 3 = 13 := by rw [h]; exact hb
  calc gstNavigationConstant s b % 27 = gstNavigationConstant s b % 3 ^ 3 := by rw [h]
    _ = gstNavigationConstant s (b % 3 ^ 3) % 3 ^ 3 := my19_class_mod s 3 b
    _ = gstNavigationConstant s 13 % 3 ^ 3 := by rw [hb']
    _ = gstNavigationConstant s 13 % 27 := by rw [h]
    _ = 19 := op114_s3_navigation_constant_thirteen_mod27 s hs

/-! ## 2. The mod-27 cylinder as a family of worlds -/

/-- The phase of world `r`: the residue modulo 27 of the window `Q_s(b)` for every core `b ≡ r (mod 27)` and every
depth `s ≥ 2` (`my19_phase`: `16·b ≡ 16·r (mod 27)`). -/
abbrev My19Phase (r : Nat) : Nat := (16 * r) % 27

/-- Ternary digit `p` of the phase: digit `s+1+p` of the power `4^(3^s b)`. -/
abbrev My19Digit (r p : Nat) : Nat := My19Phase r / 3^p % 3

/-- Gate world: a gate at window position two — a digit two at row `s+3` of the power. -/
abbrev My19GateWorld (r : Nat) : Prop := My19Digit r 2 = 2

/-- NULL-gate world: the gate at position two has carry zero (S3: `R ≡ 18, 19, 20 (mod 27)`; the phase is below 3
modulo 9). -/
abbrev My19NullWorld (r : Nat) : Prop := My19GateWorld r ∧ My19Phase r % 9 ≤ 2

/-- ALT− gate world: the digit two at position two has carry one or two (phase `21..24`). -/
abbrev My19AltWorld (r : Nat) : Prop := My19GateWorld r ∧ 3 ≤ My19Phase r % 9 ∧ My19Phase r % 9 ≤ 6

/-- GST+ gate world: the digit two at position two has carry three (phase `25, 26`). -/
abbrev My19PlusWorld (r : Nat) : Prop := My19GateWorld r ∧ 7 ≤ My19Phase r % 9

/-- First world: the gate at position two is the FIRST digit two of the window (positions zero and one are quiet). -/
abbrev My19FirstWorld (r : Nat) : Prop := My19GateWorld r ∧ My19Digit r 0 ≠ 2 ∧ My19Digit r 1 ≠ 2

/-- Survivor world: no digit two at window positions zero, one, two (the first digit two of the power lies at a row
`≥ s+4`, or nowhere). -/
abbrev My19SurvivorWorld (r : Nat) : Prop := My19Digit r 0 ≠ 2 ∧ My19Digit r 1 ≠ 2 ∧ My19Digit r 2 ≠ 2

/-- **THE TABLE OF THE 27 WORLDS (1).**  A gate at window position two — a digit two at row `s+3` of the power —
in exactly the nine worlds `3, 5, 8, 10, 13, 15, 18, 20, 25`. -/
-- LABEL: NEW (the complete 27-world table, part 1; kernel `decide`; S3's residue navigation law states seven of
-- the nine gate worlds individually)
theorem my19_world_table_gate : ∀ r : Nat, r < 27 →
    (My19GateWorld r ↔ r = 3 ∨ r = 5 ∨ r = 8 ∨ r = 10 ∨ r = 13 ∨ r = 15 ∨ r = 18 ∨ r = 20 ∨ r = 25) := by
  decide

/-- **THE TABLE (2).**  NULL gate (`8, 13, 18`), ALT− gate (`3, 15, 20, 25`), GST+ gate (`5, 10`). -/
-- LABEL: NEW (part 2; kernel `decide`)
theorem my19_world_table_classes :
    (∀ r : Nat, r < 27 → (My19NullWorld r ↔ r = 8 ∨ r = 13 ∨ r = 18)) ∧
    (∀ r : Nat, r < 27 → (My19AltWorld r ↔ r = 3 ∨ r = 15 ∨ r = 20 ∨ r = 25)) ∧
    (∀ r : Nat, r < 27 → (My19PlusWorld r ↔ r = 5 ∨ r = 10)) := by
  decide

/-- **THE TABLE (3).**  The gate at position two is the FIRST digit two in `3, 13, 18, 25`; eight survivor worlds
`0, 4, 7, 9, 12, 16, 21, 22` have no digit two at window positions 0, 1, 2. -/
-- LABEL: NEW (part 3; kernel `decide`)
theorem my19_world_table_first :
    (∀ r : Nat, r < 27 → (My19FirstWorld r ↔ r = 3 ∨ r = 13 ∨ r = 18 ∨ r = 25)) ∧
    (∀ r : Nat, r < 27 → (My19SurvivorWorld r ↔ r = 0 ∨ r = 4 ∨ r = 7 ∨ r = 9 ∨ r = 12 ∨ r = 16 ∨ r = 21 ∨ r = 22)) := by
  decide

/-- **THE TABLE (4).**  The other worlds: first digit two at window position zero in nine worlds (`b ≡ 2 (mod 3)`,
-- the repository's cut gate), at position one in six worlds. -/
-- LABEL: NEW (part 4; kernel `decide`)
theorem my19_world_table_early :
    (∀ r : Nat, r < 27 → (My19Digit r 0 = 2 ↔ r = 2 ∨ r = 5 ∨ r = 8 ∨ r = 11 ∨ r = 14 ∨ r = 17 ∨ r = 20 ∨ r = 23 ∨ r = 26)) ∧
    (∀ r : Nat, r < 27 → (My19Digit r 0 ≠ 2 ∧ My19Digit r 1 = 2 ↔ r = 1 ∨ r = 6 ∨ r = 10 ∨ r = 15 ∨ r = 19 ∨ r = 24)) := by
  decide

/-- World 13 has phase `19 = 201₃`: digits `1, 0, 2`. -/
-- LABEL: AUX (kernel `decide`)
theorem my19_world13_phase : My19Phase 13 = 19 ∧ My19Digit 13 0 = 1 ∧ My19Digit 13 1 = 0 ∧ My19Digit 13 2 = 2 := by
  decide

/-- The counts: 9 gate worlds (3 NULL, 4 ALT−, 2 GST+), 4 first worlds, 8 survivor worlds, 9 + 6 early worlds. -/
-- LABEL: NEW (exact counts; kernel `decide`)
theorem my19_world_counts :
    ((List.range 27).filter (fun r => decide (My19GateWorld r))).length = 9 ∧
    ((List.range 27).filter (fun r => decide (My19NullWorld r))).length = 3 ∧
    ((List.range 27).filter (fun r => decide (My19AltWorld r))).length = 4 ∧
    ((List.range 27).filter (fun r => decide (My19PlusWorld r))).length = 2 ∧
    ((List.range 27).filter (fun r => decide (My19FirstWorld r))).length = 4 ∧
    ((List.range 27).filter (fun r => decide (My19SurvivorWorld r))).length = 8 := by
  decide

/-- The world of a core is its residue mod 27, and the phase is a unit multiple of it. -/
-- LABEL: AUX
theorem my19_phase_of_core (s b : Nat) (hs : 2 ≤ s) : My19Phase (b % 27) = gstNavigationConstant s b % 27 := by
  unfold My19Phase
  rw [my19_phase s b hs, ← my19_mul_mod_of_mod]

/-- Window digit `p` (`p < 3`) is the phase digit `p`. -/
-- LABEL: AUX
theorem my19_window_digit (s b p : Nat) (hs : 2 ≤ s) (hp : p < 3) :
    gstDigitS (gstNavigationConstant s b) p = My19Digit (b % 27) p := by
  have h := my19_phase_of_core s b hs
  have hlt : My19Phase (b % 27) < 27 := by
    unfold My19Phase; exact Nat.mod_lt _ (by decide)
  unfold gstDigitS My19Digit
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
  · rw [Nat.pow_zero, Nat.div_one, Nat.div_one]; omega
  · rw [Nat.pow_one]; omega
  · rw [show (3:Nat) ^ 2 = 9 from by decide]; omega

/-- Window carry at position two is `4·(phase mod 9)/9`. -/
-- LABEL: AUX
theorem my19_window_carry (s b : Nat) (hs : 2 ≤ s) :
    gstCarryS (gstNavigationConstant s b) 2 = 4 * (My19Phase (b % 27) % 9) / 9 := by
  have h := my19_phase_of_core s b hs
  unfold gstCarryS
  rw [show (3:Nat) ^ 2 = 9 from by decide]
  omega

/-! ## 3. The power laws: what the cylinder says about `4^(3^s b)` itself -/

/-- Rows `0..s` of the power `4^(3^s b)` are `1, 0, …, 0` (the power is `1 + 3^(s+1)·Q_s(b)`). -/
-- LABEL: AUX (MY11 `op114_my11_decomp`)
theorem my19_power_quiet_row (s b p : Nat) (hp : p ≤ s) :
    gstDigitS (4^(3^s * b)) p = if p = 0 then 1 else 0 := by
  have h := op114_my11_decomp s b
  have hpow : (3:Nat) ^ (s + 1) = 3 ^ p * (3 * 3 ^ (s - p)) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  rw [hpow, Nat.mul_assoc] at h
  have hpos : 0 < 3 ^ p := op114_my11_pow3_pos p
  have hz : ((3 * 3 ^ (s - p)) * gstNavigationConstant s b) % 3 = 0 := by
    rw [Nat.mul_assoc]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
  unfold gstDigitS
  rw [h, Nat.add_mul_div_left _ _ hpos, Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod]
  by_cases h0 : p = 0
  · subst h0; rw [Nat.pow_zero, Nat.div_one]; decide
  · have h3 : (3:Nat) ≤ 3 ^ p := by
      have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ p)
      rw [Nat.pow_one] at hle
      exact hle
    rw [Nat.div_eq_of_lt (by omega), if_neg h0, Nat.zero_mod]

/-- Row `s+1+p` of the power is window digit `p` (S4's bridge). -/
-- LABEL: RESTATEMENT of S4 `op114_s4_navigation_digit_is_power_digit` (via MX2 `mx2_digit_bridge`)
theorem my19_power_row_window (s b p : Nat) :
    gstDigitS (4^(3^s * b)) (s + 1 + p) = gstDigitS (gstNavigationConstant s b) p :=
  mx2_digit_bridge s b p

/-- Carry at row `s+1+p` of the power is the window carry at `p` (MX2's carry bridge). -/
-- LABEL: RESTATEMENT of MX2 `mx2_carry_bridge`
theorem my19_power_carry_window (s b p : Nat) (hs : 1 ≤ s) :
    gstCarryS (4^(3^s * b)) (s + 1 + p) = gstCarryS (gstNavigationConstant s b) p := by
  exact mx2_carry_bridge s b p hs

/-! ### The gate on the power -/

/-- **THE GATE ON THE POWER.**  For every gate world (nine of the 27) and every depth `s ≥ 2`: the power `4^(3^s b)`
carries a digit two at row `s+3`, in the space of the world's class (NULL: carry zero; ALT−: carry one or two;
GST+: carry three) — the window's gate at position two IS a digit two of the power, nine rows... precisely `s+1`
rows above the cut. -/
-- LABEL: NEW (the phase law × S4/MX2 bridges × the world table: the cylinder's gate read on the power)
theorem my19_gate_on_power (s b : Nat) (hs : 2 ≤ s) (hg : My19GateWorld (b % 27)) :
    gstDigitS (4^(3^s * b)) (s + 3) = 2 ∧ gstDigitS (gstNavigationConstant s b) 2 = 2 ∧
      gstCarryS (4^(3^s * b)) (s + 3) = gstCarryS (gstNavigationConstant s b) 2 ∧
      (My19NullWorld (b % 27) ∨ My19AltWorld (b % 27) ∨ My19PlusWorld (b % 27)) := by
  have hd : gstDigitS (gstNavigationConstant s b) 2 = 2 := by
    rw [my19_window_digit s b 2 hs (by decide)]
    exact hg
  have hp : gstDigitS (4^(3^s * b)) (s + 3) = 2 := by
    rw [show s + 3 = s + 1 + 2 from by omega, my19_power_row_window, hd]
  have hc : gstCarryS (4^(3^s * b)) (s + 3) = gstCarryS (gstNavigationConstant s b) 2 := by
    rw [show s + 3 = s + 1 + 2 from by omega]
    exact my19_power_carry_window s b 2 (by omega)
  refine ⟨hp, hd, hc, ?_⟩
  by_cases hnul : My19Phase (b % 27) % 9 ≤ 2
  · exact Or.inl ⟨hg, hnul⟩
  · by_cases halt : My19Phase (b % 27) % 9 ≤ 6
    · exact Or.inr (Or.inl ⟨hg, by omega, halt⟩)
    · exact Or.inr (Or.inr ⟨hg, by omega⟩)

/-- **NULL HAPPY GATE ON THE POWER.**  In a NULL-gate world (`b ≡ 8, 13, 18 (mod 27)`) the digit two at row `s+3`
of the power has carry zero: a `HappyCell` (digit two, carry zero or three) with carry zero — the repository's NULL
Happy Gate — ON THE POWER `4^(3^s b)` itself, not only on its window. -/
-- LABEL: NEW (S3's residue classes × MX2 carry bridge × `HappyCell`: the NULL gate transported to the power)
theorem my19_null_gate_on_power (s b : Nat) (hs : 2 ≤ s) (hn : My19NullWorld (b % 27)) :
    gstDigitS (4^(3^s * b)) (s + 3) = 2 ∧ gstCarryS (4^(3^s * b)) (s + 3) = 0 ∧
      HappyCell (carry4 (4^(3^s * b)) (s + 3)) (digit3 (4^(3^s * b)) (s + 3)) ∧
      hasTernaryTwo (4^(3^s * b)) = true := by
  have hg := my19_gate_on_power s b hs hn.1
  have hc : gstCarryS (gstNavigationConstant s b) 2 = 0 := by
    rw [my19_window_carry s b hs]
    omega
  obtain ⟨hd, -, hcarry, -⟩ := hg
  have hc0 : gstCarryS (4^(3^s * b)) (s + 3) = 0 := by rw [hcarry, hc]
  exact ⟨hd, hc0, ⟨hd, Or.inl hc0⟩, hasTernaryTwo_of_digit _ (s + 3) hd⟩

/-- **THE FIRST DIGIT TWO.**  In a first world (`b ≡ 3, 13, 18, 25 (mod 27)`) the gate at row `s+3` is the FIRST
digit two of the power `4^(3^s b)`: rows `0..s` are `1, 0, …, 0`, rows `s+1`, `s+2` are the phase digits zero and
one (both quiet), row `s+3` is the digit two. -/
-- LABEL: NEW (MY11 decomposition × S4/MX2 bridges × the phase law: the first-digit-two position on the cylinder)
theorem my19_first_worlds (s b : Nat) (hs : 2 ≤ s) (hf : My19FirstWorld (b % 27)) :
    (∀ p, p < s + 3 → gstDigitS (4^(3^s * b)) p ≠ 2) ∧
    gstDigitS (4^(3^s * b)) (s + 3) = 2 ∧ hasTernaryTwo (4^(3^s * b)) = true ∧
    (b % 27 = 3 ∨ b % 27 = 13 ∨ b % 27 = 18 ∨ b % 27 = 25) := by
  have h1 : gstDigitS (4^(3^s * b)) (s + 1) = My19Digit (b % 27) 0 := by
    have h := my19_power_row_window s b 0
    rw [my19_window_digit s b 0 hs (by decide)] at h
    exact h
  have h2 : gstDigitS (4^(3^s * b)) (s + 2) = My19Digit (b % 27) 1 := by
    have h := my19_power_row_window s b 1
    rw [my19_window_digit s b 1 hs (by decide)] at h
    have hi : s + 1 + 1 = s + 2 := by omega
    rw [hi] at h
    exact h
  have h3 : gstDigitS (4^(3^s * b)) (s + 3) = 2 := by
    have h := my19_power_row_window s b 2
    rw [my19_window_digit s b 2 hs (by decide), hf.1] at h
    have hi : s + 1 + 2 = s + 3 := by omega
    rw [hi] at h
    exact h
  obtain ⟨hfirst, -⟩ := my19_world_table_first
  refine ⟨?_, h3, hasTernaryTwo_of_digit _ (s + 3) h3, (hfirst _ (Nat.mod_lt b (by decide))).1 hf⟩
  intro p hp
  rcases Nat.lt_or_ge p (s + 1) with hlow | hhigh
  · rw [my19_power_quiet_row s b p (by omega)]
    split <;> decide
  · have : p = s + 1 ∨ p = s + 2 := by omega
    rcases this with rfl | rfl
    · rw [h1]; exact hf.2.1
    · rw [h2]; exact hf.2.2

/-- **WORLD 13 (DC:138-152).**  For every depth `s ≥ 2` and every core `b ≡ 13 (mod 27)`: the window has residue
`19 = 201₃`, its digit two at position two carries zero (S3), and on the POWER `4^(3^s b)` the first digit two is
exactly at row `s+3` — a NULL Happy Gate.  The exponents are `K = 3^s·b ≥ 9·13 = 117`. -/
-- LABEL: NEW (S3 class 13 × MY11 decomposition × S4/MX2 bridges: Boss's "one complete infinite cylinder … discharged",
-- stated on the powers)
theorem my19_world13 (s b : Nat) (hs : 2 ≤ s) (hb : b % 27 = 13) :
    gstNavigationConstant s b % 27 = 19 ∧
    gstDigitS (gstNavigationConstant s b) 0 = 1 ∧ gstDigitS (gstNavigationConstant s b) 1 = 0 ∧
    gstDigitS (gstNavigationConstant s b) 2 = 2 ∧ gstCarryS (gstNavigationConstant s b) 2 = 0 ∧
    gstCarryS (gstNavigationConstant s b) 1 = 1 ∧
    (∀ p, p < s + 3 → gstDigitS (4^(3^s * b)) p ≠ 2) ∧
    gstDigitS (4^(3^s * b)) (s + 3) = 2 ∧ gstCarryS (4^(3^s * b)) (s + 3) = 0 ∧
    HappyCell (carry4 (4^(3^s * b)) (s + 3)) (digit3 (4^(3^s * b)) (s + 3)) ∧
    hasTernaryTwo (4^(3^s * b)) = true := by
  obtain ⟨hnull, -, -⟩ := my19_world_table_classes
  obtain ⟨hfirst, -⟩ := my19_world_table_first
  have hf : My19FirstWorld (b % 27) := by rw [hb]; exact (hfirst _ (by decide)).2 (by decide)
  obtain ⟨hquiet, hd, htwo, _⟩ := my19_first_worlds s b hs hf
  have hn : My19NullWorld (b % 27) := by rw [hb]; exact (hnull _ (by decide)).2 (by decide)
  obtain ⟨_, hcarry, hhappy, _⟩ := my19_null_gate_on_power s b hs hn
  have hd0 : gstDigitS (gstNavigationConstant s b) 0 = 1 := by
    rw [my19_window_digit s b 0 hs (by decide), hb]; decide
  have hd1 : gstDigitS (gstNavigationConstant s b) 1 = 0 := by
    rw [my19_window_digit s b 1 hs (by decide), hb]; decide
  have hd2 : gstDigitS (gstNavigationConstant s b) 2 = 2 := by
    rw [my19_window_digit s b 2 hs (by decide), hb]; decide
  have hc2 : gstCarryS (gstNavigationConstant s b) 2 = 0 := by
    rw [my19_window_carry s b hs, hb]; decide
  have hc1 : gstCarryS (gstNavigationConstant s b) 1 = 1 := by
    have hd0' : gstNavigationConstant s b % 3 = 1 := by
      have h := hd0
      unfold gstDigitS at h
      rw [Nat.pow_zero, Nat.div_one] at h
      exact h
    unfold gstCarryS
    rw [Nat.pow_one, hd0']
  exact ⟨my19_world13_residue s b hs hb, hd0, hd1, hd2, hc2, hc1, hquiet, hd, hcarry, hhappy, htwo⟩

/-- The smallest exponent of world 13: `K = 3²·13 = 117`, digit two at row 5 (`4^117 = 1 + 0·3 + 0·9 + 1·27 + 0·81
+ 2·243 + …`). -/
-- LABEL: NEW (kernel `decide`)
theorem my19_world13_smallest : 3^2 * 13 = 117 ∧ gstDigitS (4^117) 5 = 2 ∧ gstCarryS (4^117) 5 = 0 := by
  decide

/-! ## 4. The 36-state aligned cell as a typed object on the exact energies (Boss's move 15) -/

/-- The physical two-row block of the exact energy `R` at rows `p, p+1` as a typed 36-state (MY16 `My16State 2`):
the 2-world coordinate is the incoming carry `gstCarryS R p`, the 3-world coordinate the two-trit block
`gstDigitS R p + 3·gstDigitS R (p+1)` (MY13 `my13Block`).  Its mass (`MY16`) is MY13's block mass `C + 4w`. -/
def my19Cell (R p : Nat) : My16State 2 :=
  ⟨gstCarryS R p, my13Block R p, gst_carryS_lt_four_allS R p, my13Block_lt_nine R p⟩

/-- The output side of the ×4 step at the same rows: the outgoing carry `gstCarryS R (p+2)` and the two output
rows `(4·R) / 3^p % 9` of the energy step `4·R`. -/
def my19CellOut (R p : Nat) : My16State 2 :=
  ⟨gstCarryS R (p + 2), (4 * R) / 3 ^ p % 9, gst_carryS_lt_four_allS R (p + 2), Nat.mod_lt _ (by decide)⟩

/-- The coordinates of the physical cell. -/
-- LABEL: RESTATEMENT (definitional)
theorem my19Cell_C (R p : Nat) : (my19Cell R p).C = gstCarryS R p := rfl

/-- The coordinates of the physical cell. -/
-- LABEL: RESTATEMENT (definitional)
theorem my19Cell_w (R p : Nat) : (my19Cell R p).w = my13Block R p := rfl

/-- The mass of the physical cell is MY13's block mass. -/
-- LABEL: RESTATEMENT (definitional)
theorem my19Cell_mass (R p : Nat) : (my19Cell R p).mass 2 = my13Mass R p := rfl

/-- The coordinates of the output cell. -/
-- LABEL: RESTATEMENT (definitional)
theorem my19CellOut_C (R p : Nat) : (my19CellOut R p).C = gstCarryS R (p + 2) := rfl

/-- The coordinates of the output cell. -/
-- LABEL: RESTATEMENT (definitional)
theorem my19CellOut_w (R p : Nat) : (my19CellOut R p).w = (4 * R) / 3 ^ p % 9 := rfl

/-- **THE TYPED CELL LAW.**  The ×4 step of the exact energy `R`, read on two rows, IS MY16's re-coordinate
`rot2` of its typed cell: `my16Rot2 2 (C, w) = (C', e)` where `C + 4w = e + 9C'` (MY13 `my13_two_row`) — the
outgoing carry is the mass divided by nine and the output block is the mass modulo nine. -/
-- LABEL: RESTATEMENT of MY13 `my13_two_row` / `my13_carry_transducer` read through MY16 `my16Rot2` (a bridge
-- between MY13's physical cell and MY16's typed re-coordinate; no new arithmetic)
theorem my19_cell_step (R p : Nat) : my16Rot2 2 (my19Cell R p) = my19CellOut R p := by
  have h := my13_two_row R p
  have hb : my13Block R p < 9 := my13Block_lt_nine R p
  have h9 : (3:Nat) ^ 2 = 9 := by decide
  have e1 : (my16Rot2 2 (my19Cell R p)).C = (my19CellOut R p).C := by
    rw [show (my16Rot2 2 (my19Cell R p)).C = (my19Cell R p).mass 2 / 3 ^ 2 from rfl, my19Cell_mass, my13Mass, h9,
      my19CellOut_C]
    omega
  have e2 : (my16Rot2 2 (my19Cell R p)).w = (my19CellOut R p).w := by
    rw [show (my16Rot2 2 (my19Cell R p)).w = (my19Cell R p).mass 2 % 3 ^ 2 from rfl, my19Cell_mass, my13Mass, h9,
      my19CellOut_w]
    omega
  exact My16State.ext e1 e2

/-- The mass rotation in exact integer form (DI:101 `m' ≡ 4m (mod 35)`): on the physical cell,
`4m = m' + 35·(m/9)` and `m' ≡ 4m (mod 35)`. -/
-- LABEL: RESTATEMENT of MY13 `my13_recoordinate_mass` / MY16 `my16_two_mass_rotation`, on the typed physical cell
theorem my19_cell_mass_rotation (R p : Nat) :
    4 * (my19Cell R p).mass 2 = (my19CellOut R p).mass 2 + 35 * ((my19Cell R p).mass 2 / 9) ∧
      (my19CellOut R p).mass 2 % 35 = (4 * (my19Cell R p).mass 2) % 35 := by
  have h := my16_rot2_mass 2 (my19Cell R p)
  have h2 : (2:Nat) ^ 2 = 4 := by decide
  have h6 : (6:Nat) ^ 2 - 1 = 35 := by decide
  have h3 : (3:Nat) ^ 2 = 9 := by decide
  rw [my19_cell_step, h2, h6, h3] at h
  exact ⟨h, by omega⟩

/-! ### NULL gates on the 36 states -/

/-- A NULL Happy Gate row of a 36-state `(C, w)`: a digit-two row with carry zero — on the first row
(`w % 3 = 2`, `C = 0`) or on the second (the carry handed to row two, `(C + 4·(w % 3))/3`, is zero and `w / 3 = 2`). -/
abbrev My19NullGate (C w : Nat) : Prop :=
  (w % 3 = 2 ∧ C = 0) ∨ (w / 3 = 2 ∧ (C + 4 * (w % 3)) / 3 = 0)

/-- The typed NULL gate is the repository's `HappyCell` (digit two, carry zero or three) with carry zero on one of
the two rows. -/
-- LABEL: AUX (definitional bridge to `HappyCell`)
theorem my19_null_gate_iff_happy (C w : Nat) :
    My19NullGate C w ↔
      (HappyCell C (w % 3) ∧ C = 0) ∨ (HappyCell ((C + 4 * (w % 3)) / 3) (w / 3) ∧ (C + 4 * (w % 3)) / 3 = 0) := by
  unfold My19NullGate HappyCell
  omega

/-- On the exact energy `R`, the typed cell at rows `p, p+1` has a NULL gate exactly when `R` has a digit-two row
with carry zero at row `p` or at row `p+1` (PF `op114_pf_cell_vertical` for the carry handed to the second row). -/
-- LABEL: NEW (PF cell law × the typed cell: the NULL gate read on the rows of the exact energy)
theorem my19_null_gate_physical (R p : Nat) :
    My19NullGate (gstCarryS R p) (my13Block R p) ↔
      (gstDigitS R p = 2 ∧ gstCarryS R p = 0) ∨ (gstDigitS R (p + 1) = 2 ∧ gstCarryS R (p + 1) = 0) := by
  have hv : gstCarryS R (p + 1) = (gstCarryS R p + 4 * gstDigitS R p) / 3 := op114_pf_cell_vertical R p
  have hd0 := gst_digitS_lt_three_allS R p
  have hd1 := gst_digitS_lt_three_allS R (p + 1)
  have hb0 : my13Block R p % 3 = gstDigitS R p := by unfold my13Block; omega
  have hb1 : my13Block R p / 3 = gstDigitS R (p + 1) := by unfold my13Block; omega
  unfold My19NullGate
  rw [hb0, hb1]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by rw [hv, h2]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by rw [← hv, h2]⟩

/-- **THE NULL-GATE STATES:** exactly six of the 36 states carry a NULL gate: `(0,2)`, `(0,5)`, `(0,6)`, `(1,6)`,
`(2,6)`, `(0,8)`. -/
-- LABEL: NEW (exact enumeration; kernel `decide` on the 36 states)
theorem my19_null_gate_states : ∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 →
    (My19NullGate C w ↔ [(0, 2), (0, 5), (0, 6), (1, 6), (2, 6), (0, 8)].contains (C, w)) := by
  decide

/-- Count of the NULL-gate states: 6 of 36. -/
-- LABEL: NEW (exact count; kernel `decide`)
theorem my19_null_gate_count :
    ((List.range 36).filter (fun n => decide (My19NullGate (n / 9) (n % 9)))).length = 6 := by
  decide

/-- The factor-7 sector (MY13 `my13AltMinus`) is exactly the six states of masses `0, 7, 14, 21, 28, 35`. -/
-- LABEL: RESTATEMENT of MY13 `my13_trap_states` (the four proper ones) and `my13_intersection_cell` (mass 35), enumerated
theorem my19_seven_sector : ∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 →
    (my13AltMinus C w ↔ (C, w) = (0, 0) ∨ (C, w) = (3, 1) ∨ (C, w) = (2, 3) ∨ (C, w) = (1, 5) ∨ (C, w) = (0, 7) ∨
      (C, w) = (3, 8)) := by
  unfold my13AltMinus
  decide

/-- The factor-5 sector (MY13 `my13PhaseAligned`) is exactly the eight states of masses `0, 5, 10, 15, 20, 25, 30, 35`. -/
-- LABEL: NEW (exact enumeration of MY13's factor-5 sector; kernel `decide`)
theorem my19_five_sector : ∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 →
    (my13PhaseAligned C w ↔
      [(0, 0), (1, 1), (2, 2), (3, 3), (0, 5), (1, 6), (2, 7), (3, 8)].contains (C, w)) := by
  unfold my13PhaseAligned
  decide

/-- The masses of the two aligned states are in both sectors and carry no NULL gate. -/
-- LABEL: AUX (kernel `decide`)
theorem my19_mass_sectors : ∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 → C + 4 * w = 0 ∨ C + 4 * w = 35 →
    (C + 4 * w) % 7 = 0 ∧ (C + 4 * w) % 5 = 0 := by
  decide

/-- The masses of the two aligned states carry no NULL gate. -/
-- LABEL: AUX (kernel `decide`)
theorem my19_mass_no_null_gate : ∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 → C + 4 * w = 0 ∨ C + 4 * w = 35 →
    ¬ My19NullGate C w := by
  decide

/-- Sector table for a state of the 36 (used for the typed alignment iff). -/
-- LABEL: AUX (kernel `decide`)
theorem my19_sector_table : ∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 →
    (((C + 4 * w) % 7 = 0 ∧ (C + 4 * w) % 5 = 0) → (C, w) = (0, 0) ∨ (C, w) = (3, 8)) := by
  decide

/-- The typed form of the mass-35 intersection: a state is aligned (MY16) iff it lies in both sectors (MY13). -/
-- LABEL: RESTATEMENT of MY13 `my13_intersection_cell` + MY16 `my16_aligned_two` (typed form)
theorem my19_aligned_iff_sectors (s : My16State 2) :
    s.Aligned 2 ↔ my13AltMinus s.C s.w ∧ my13PhaseAligned s.C s.w := by
  rw [my16_aligned_two s]
  unfold my13AltMinus my13PhaseAligned
  constructor
  · rintro (⟨hC, hw⟩ | ⟨hC, hw⟩)
    · rw [hC, hw]; decide
    · rw [hC, hw]; decide
  · intro h
    rcases my19_sector_table s.C s.hC s.w s.hw h with h | h
    · rw [Prod.mk.injEq] at h
      exact Or.inl h
    · rw [Prod.mk.injEq] at h
      exact Or.inr h

/-- **THE INTERSECTION OF THE THREE STRUCTURES ON THE 36 STATES.**
(1) every aligned state (MY16: `(0,0)`, `(3,8)`) lies in the factor-7 and the factor-5 sector and has no NULL gate;
(2) no state of the factor-7 sector (MY13's ALT− masses) carries a NULL gate;
(3) the NULL-gate states in the factor-5 sector are exactly `(0,5)` and `(1,6)`;
(4) the states in both sectors are exactly the aligned ones. -/
-- LABEL: NEW (MY16 `my16_aligned_two_mass` × the exact enumerations; kernel `decide` on the 36 states)
theorem my19_intersection :
    (∀ s : My16State 2, s.Aligned 2 → my13AltMinus s.C s.w ∧ my13PhaseAligned s.C s.w ∧ ¬ My19NullGate s.C s.w) ∧
    (∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 → my13AltMinus C w → ¬ My19NullGate C w) ∧
    (∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 →
      (My19NullGate C w ∧ my13PhaseAligned C w ↔ (C, w) = (0, 5) ∨ (C, w) = (1, 6))) ∧
    (∀ C : Nat, C < 4 → ∀ w : Nat, w < 9 →
      (my13AltMinus C w ∧ my13PhaseAligned C w ↔ (C, w) = (0, 0) ∨ (C, w) = (3, 8))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have hm := my16_aligned_two_mass s hs
    rw [show My16State.mass 2 s = s.C + 4 * s.w from rfl] at hm
    exact ⟨(my19_mass_sectors s.C s.hC s.w s.hw hm).1, (my19_mass_sectors s.C s.hC s.w s.hw hm).2,
      my19_mass_no_null_gate s.C s.hC s.w s.hw hm⟩
  · unfold my13AltMinus
    decide
  · unfold my13PhaseAligned
    decide
  · unfold my13AltMinus my13PhaseAligned
    decide

/-! ### The cylinder meets the cell: the gate cells of the NULL worlds -/

/-- **THE GATE CELL OF WORLD 13.**  For `s ≥ 2` and `b ≡ 13 (mod 27)`: the typed cell of the window `Q_s(b)` at
rows (1, 2) is the state `(C, w) = (1, 6)` — carry 1, rows `0, 2` — of mass `25 = 5²`: a phase-aligned
(factor-5) state carrying a NULL gate on its second row, outside the factor-7 sector and not aligned.  The cell at
rows (0, 1) is `(0, 1)` and carries no gate.  World 13 places its NULL gate exactly in the intersection
`NULL ∩ factor-5 = {(0,5), (1,6)}`. -/
-- LABEL: NEW (the phase law × the typed cell × the intersection theorem: moves 19 and 15 meet)
theorem my19_world13_cell (s b : Nat) (hs : 2 ≤ s) (hb : b % 27 = 13) :
    (my19Cell (gstNavigationConstant s b) 1).C = 1 ∧ (my19Cell (gstNavigationConstant s b) 1).w = 6 ∧
    (my19Cell (gstNavigationConstant s b) 1).mass 2 = 25 ∧
    my13PhaseAligned 1 6 ∧ My19NullGate 1 6 ∧ ¬ my13AltMinus 1 6 ∧
    ¬ (my19Cell (gstNavigationConstant s b) 1).Aligned 2 ∧
    (my19Cell (gstNavigationConstant s b) 0).C = 0 ∧ (my19Cell (gstNavigationConstant s b) 0).w = 1 ∧
    ¬ My19NullGate 0 1 := by
  obtain ⟨-, hd0, hd1, hd2, -, hc1, -⟩ := my19_world13 s b hs hb
  have hw : my13Block (gstNavigationConstant s b) 1 = 6 := by
    show gstDigitS (gstNavigationConstant s b) 1 + 3 * gstDigitS (gstNavigationConstant s b) (1 + 1) = 6
    rw [show (1:Nat) + 1 = 2 from rfl]
    omega
  have hw0 : my13Block (gstNavigationConstant s b) 0 = 1 := by
    show gstDigitS (gstNavigationConstant s b) 0 + 3 * gstDigitS (gstNavigationConstant s b) (0 + 1) = 1
    rw [show (0:Nat) + 1 = 1 from rfl]
    omega
  have hphase : my13PhaseAligned 1 6 := by unfold my13PhaseAligned; decide
  have hnull : My19NullGate 1 6 := by decide
  have h7 : ¬ my13AltMinus 1 6 := by unfold my13AltMinus; decide
  refine ⟨by rw [my19Cell_C, hc1], by rw [my19Cell_w, hw], ?_, hphase, hnull, h7, ?_, ?_, by rw [my19Cell_w, hw0], by decide⟩
  · rw [show (my19Cell (gstNavigationConstant s b) 1).mass 2 = 1 + 4 * 6 from by rw [my19Cell_mass, my13Mass]; omega]
  · intro hal
    have := (my16_aligned_two _).1 hal
    rw [my19Cell_C, hc1, my19Cell_w, hw] at this
    omega
  · have hc0 : gstCarryS (gstNavigationConstant s b) 0 = 0 := by
      unfold gstCarryS
      rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]
    rw [my19Cell_C, hc0]

/-- **THE GATE CELLS OF THE OTHER NULL WORLDS.**  World 8 (`Q ≡ 20 = 202₃`) has its gate on the first row of the
cell `(0, 2)` (mass 8), world 18 (`Q ≡ 18 = 200₃`) on the second row of the cell `(0, 6)` (mass 24) at rows (1, 2);
neither gate cell is phase-aligned.  So among the three NULL worlds only world 13 puts its gate into the
factor-5 sector. -/
-- LABEL: NEW (the phase law × the typed cell; kernel `decide` on the two cells)
theorem my19_null_world_gate_cells (s b : Nat) (hs : 2 ≤ s) :
    (b % 27 = 8 → (my19Cell (gstNavigationConstant s b) 0).C = 0 ∧ (my19Cell (gstNavigationConstant s b) 0).w = 2 ∧
      (my19Cell (gstNavigationConstant s b) 0).mass 2 = 8 ∧ My19NullGate 0 2 ∧ ¬ my13PhaseAligned 0 2) ∧
    (b % 27 = 18 → (my19Cell (gstNavigationConstant s b) 1).C = 0 ∧ (my19Cell (gstNavigationConstant s b) 1).w = 6 ∧
      (my19Cell (gstNavigationConstant s b) 1).mass 2 = 24 ∧ My19NullGate 0 6 ∧ ¬ my13PhaseAligned 0 6) := by
  obtain ⟨hnull, -, -⟩ := my19_world_table_classes
  constructor
  · intro hb
    have hn : My19NullWorld (b % 27) := (hnull (b % 27) (Nat.mod_lt b (by decide))).2 (by omega)
    have hg := my19_gate_on_power s b hs hn.1
    obtain ⟨-, hd2, hc2, -⟩ := hg
    have hd0 : gstDigitS (gstNavigationConstant s b) 0 = 2 := by
      rw [my19_window_digit s b 0 hs (by decide), hb]
      decide
    have hd1 : gstDigitS (gstNavigationConstant s b) 1 = 0 := by
      rw [my19_window_digit s b 1 hs (by decide), hb]
      decide
    have hw : my13Block (gstNavigationConstant s b) 0 = 2 := by
      show gstDigitS (gstNavigationConstant s b) 0 + 3 * gstDigitS (gstNavigationConstant s b) (0 + 1) = 2
      rw [show (0:Nat) + 1 = 1 from rfl]
      omega
    have hc0 : gstCarryS (gstNavigationConstant s b) 0 = 0 := by
      unfold gstCarryS
      rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]
    refine ⟨by rw [my19Cell_C, hc0], by rw [my19Cell_w, hw], ?_, by decide, by unfold my13PhaseAligned; decide⟩
    rw [show (my19Cell (gstNavigationConstant s b) 0).mass 2 = 0 + 4 * 2 from by rw [my19Cell_mass, my13Mass]; omega]
  · intro hb
    have hn : My19NullWorld (b % 27) := (hnull (b % 27) (Nat.mod_lt b (by decide))).2 (by omega)
    have hg := my19_gate_on_power s b hs hn.1
    obtain ⟨-, hd2, hc2, -⟩ := hg
    have hd0 : gstDigitS (gstNavigationConstant s b) 0 = 0 := by
      rw [my19_window_digit s b 0 hs (by decide), hb]
      decide
    have hd1 : gstDigitS (gstNavigationConstant s b) 1 = 0 := by
      rw [my19_window_digit s b 1 hs (by decide), hb]
      decide
    have hw : my13Block (gstNavigationConstant s b) 1 = 6 := by
      show gstDigitS (gstNavigationConstant s b) 1 + 3 * gstDigitS (gstNavigationConstant s b) (1 + 1) = 6
      rw [show (1:Nat) + 1 = 2 from rfl]
      omega
    have hc1 : gstCarryS (gstNavigationConstant s b) 1 = 0 := by
      have hmod : gstNavigationConstant s b % 3 = 0 := by
        have h := hd0
        unfold gstDigitS at h
        rw [Nat.pow_zero, Nat.div_one] at h
        exact h
      unfold gstCarryS
      rw [Nat.pow_one, hmod]
    refine ⟨by rw [my19Cell_C, hc1], by rw [my19Cell_w, hw], ?_, by decide, by unfold my13PhaseAligned; decide⟩
    rw [show (my19Cell (gstNavigationConstant s b) 1).mass 2 = 0 + 4 * 6 from by rw [my19Cell_mass, my13Mass]; omega]

/-! ## 5. The exact reach of the cylinder -/

/-- **NON-GATE WORLDS.**  In the eighteen worlds without a gate at position two the window has no digit two at
position two and the power `4^(3^s b)` none at row `s+3`: the cylinder's gate law says nothing about these
exponents at row `s+3`. -/
-- LABEL: NEW (the phase law read in the negative direction; kernel `decide` for the list of worlds)
theorem my19_nongate_row (s b : Nat) (hs : 2 ≤ s) (h : ¬ My19GateWorld (b % 27)) :
    gstDigitS (gstNavigationConstant s b) 2 ≠ 2 ∧ gstDigitS (4^(3^s * b)) (s + 3) ≠ 2 := by
  have h2 : gstDigitS (gstNavigationConstant s b) 2 = My19Digit (b % 27) 2 := my19_window_digit s b 2 hs (by decide)
  have hp : gstDigitS (4^(3^s * b)) (s + 3) = gstDigitS (gstNavigationConstant s b) 2 := by
    rw [show s + 3 = s + 1 + 2 from by omega]
    exact my19_power_row_window s b 2
  rw [h2] at hp ⊢
  exact ⟨h, by rw [hp]; exact h⟩

/-- The eighteen non-gate worlds. -/
-- LABEL: NEW (kernel `decide`)
theorem my19_nongate_worlds : ∀ r : Nat, r < 27 →
    (¬ My19GateWorld r ↔
      [0, 1, 2, 4, 6, 7, 9, 11, 12, 14, 16, 17, 19, 21, 22, 23, 24, 26].contains r) := by
  decide

/-- **THE SURVIVOR WORLDS — THE HONEST NO-GO.**  In the eight survivor worlds (`b ≡ 0, 4, 7, 9, 12, 16, 21, 22
(mod 27)`) the power `4^(3^s b)` has NO digit two below row `s+4`, at every depth `s ≥ 2`.  The mod-27 cylinder reads
the core through `b % 27` only (`my19_phase`, `my19_class_mod`), so no law of the cylinder can produce a digit two
for these exponents below row `s+4`; the first digit two — if any — lies at a row `≥ s+4`, outside the cylinder's
reach.  (This is the cylinder form of the finite-classifier no-go of MY11.) -/
-- LABEL: NEW (the phase law × MY11 decomposition × the S4/MX2 bridges: the exact limit of the mod-27 cylinder)
theorem my19_survivor_worlds (s b : Nat) (hs : 2 ≤ s) (h : My19SurvivorWorld (b % 27)) :
    ∀ p, p < s + 4 → gstDigitS (4^(3^s * b)) p ≠ 2 := by
  intro p hp
  rcases Nat.lt_or_ge p (s + 1) with hlow | hhigh
  · rw [my19_power_quiet_row s b p (by omega)]
    split <;> decide
  · have hp1 : p = s + 1 ∨ p = s + 2 ∨ p = s + 3 := by omega
    rcases hp1 with rfl | rfl | rfl
    · have h1 := my19_power_row_window s b 0
      rw [my19_window_digit s b 0 hs (by decide)] at h1
      rw [h1]; exact h.1
    · have h2 := my19_power_row_window s b 1
      rw [show s + 1 + 1 = s + 2 from by omega, my19_window_digit s b 1 hs (by decide)] at h2
      rw [h2]; exact h.2.1
    · have h3 := my19_power_row_window s b 2
      rw [show s + 1 + 2 = s + 3 from by omega, my19_window_digit s b 2 hs (by decide)] at h3
      rw [h3]; exact h.2.2

/-! ## 6. The cylinder as one typed object -/

/-- **THE MOD-27 CYLINDER AT DEPTH `s ≥ 2`**: the family of the 27 worlds `{b : b ≡ r (mod 27)}` with its laws —
the phase law, the gate at row `s+3` and its carry, the NULL gate on the power, the first-digit-two worlds, the
survivor worlds and the quiet low rows. -/
structure My19Cylinder (s : Nat) : Prop where
  depth : 2 ≤ s
  phase : ∀ b, gstNavigationConstant s b % 27 = My19Phase (b % 27)
  gate : ∀ b, My19GateWorld (b % 27) ↔ gstDigitS (4^(3^s * b)) (s + 3) = 2
  carry : ∀ b, gstCarryS (4^(3^s * b)) (s + 3) = 4 * (My19Phase (b % 27) % 9) / 9
  null : ∀ b, My19NullWorld (b % 27) →
    HappyCell (carry4 (4^(3^s * b)) (s + 3)) (digit3 (4^(3^s * b)) (s + 3)) ∧ gstCarryS (4^(3^s * b)) (s + 3) = 0
  first : ∀ b, My19FirstWorld (b % 27) → ∀ p, p < s + 3 → gstDigitS (4^(3^s * b)) p ≠ 2
  survivor : ∀ b, My19SurvivorWorld (b % 27) → ∀ p, p < s + 4 → gstDigitS (4^(3^s * b)) p ≠ 2
  low : ∀ b p, p ≤ s → gstDigitS (4^(3^s * b)) p = if p = 0 then 1 else 0

/-- The cylinder exists at every depth `s ≥ 2`. -/
-- LABEL: NEW (the typed object assembled from the laws above)
theorem my19_cylinder (s : Nat) (hs : 2 ≤ s) : My19Cylinder s where
  depth := hs
  phase := fun b => (my19_phase_of_core s b hs).symm
  gate := by
    intro b
    constructor
    · intro hg
      exact (my19_gate_on_power s b hs hg).1
    · intro hd
      have h2 : gstDigitS (gstNavigationConstant s b) 2 = My19Digit (b % 27) 2 := my19_window_digit s b 2 hs (by decide)
      have hp : gstDigitS (4^(3^s * b)) (s + 3) = gstDigitS (gstNavigationConstant s b) 2 := by
        rw [show s + 3 = s + 1 + 2 from by omega]
        exact my19_power_row_window s b 2
      rw [hp, h2] at hd
      exact hd
  carry := by
    intro b
    rw [show s + 3 = s + 1 + 2 from by omega, my19_power_carry_window s b 2 (by omega), my19_window_carry s b hs]
  null := by
    intro b hn
    exact ⟨(my19_null_gate_on_power s b hs hn).2.2.1, (my19_null_gate_on_power s b hs hn).2.1⟩
  first := by
    intro b hf
    exact (my19_first_worlds s b hs hf).1
  survivor := by
    intro b h
    exact my19_survivor_worlds s b hs h
  low := by
    intro b p hp
    exact my19_power_quiet_row s b p hp

/-! ## 7. The cylinder meets the mod-35 phase quotient (MY13) -/

/-- The Chinese remainder step for world 13: a core of residue 13 whose window has a given value `v` modulo 35 has
the unique residue below 945 that is `19` modulo 27 and `v` modulo 35. -/
-- LABEL: AUX (`Nat.mod_mod_of_dvd` + S3 class 13; the remainder rows are closed by `omega`)
theorem my19_crt_mod945 (s b : Nat) (hs : 2 ≤ s) (hb : b % 27 = 13) {v : Nat}
    (h35 : gstNavigationConstant s b % 35 = v)
    (hrow : ∀ n : Nat, n < 945 → n % 27 = 19 → n % 35 = v → n = r) : gstNavigationConstant s b % 945 = r := by
  have h27 : gstNavigationConstant s b % 27 = 19 := my19_world13_residue s b hs hb
  have h945 : (945:Nat) = 27 * 35 := by decide
  have hd27 : (27:Nat) ∣ 945 := by rw [h945]; exact Nat.dvd_mul_left 27 35
  have hd35 : (35:Nat) ∣ 945 := by rw [h945]; exact Nat.dvd_mul_right 35 27
  have hlt : gstNavigationConstant s b % 945 < 945 := Nat.mod_lt _ (by decide : 0 < 945)
  have e27 : gstNavigationConstant s b % 945 % 27 = 19 := by rw [Nat.mod_mod_of_dvd _ hd27, h27]
  have e35 : gstNavigationConstant s b % 945 % 35 = v := by rw [Nat.mod_mod_of_dvd _ hd35, h35]
  exact hrow _ hlt e27 e35

/-- **THE TWO CYLINDERS ARE TRANSVERSE.**  The mod-35 phase quotient of MY13 reads the core through its parity only
(`Q_s(2t) ≡ 0`, `Q_s(2t+1) ≡ c_s (mod 35)`), the mod-27 cylinder through `b % 27`; neither sees the other.  In
world 13 (`Q_s(b) ≡ 19 (mod 27)`) an even core has `Q_s(b) ≡ 910 (mod 945)` (`910 ≡ 0 (mod 35)`); an odd core has
one of the four residues `532, 154, 343, 721` according to the position of `c_s` on its 4-cycle `7 → 14 → 28 → 21`. -/
-- LABEL: RESTATEMENT of MY13 `my13_nav_classification` × S3 class 13 (Chinese remainder by `omega`)
theorem my19_world13_mod945_even (s b : Nat) (hs : 2 ≤ s) (hb : b % 27 = 13) (hbe : b % 2 = 0) :
    gstNavigationConstant s b % 945 = 910 := by
  have hb2 : b = 2 * (b / 2) := by
    have h := Nat.mod_add_div b 2
    rw [hbe] at h
    omega
  rw [hb2] at hb ⊢
  have h35 : gstNavigationConstant s (2 * (b / 2)) % 35 = 0 := (my13_nav_classification s (by omega) (b / 2)).1
  exact my19_crt_mod945 s (2 * (b / 2)) hs hb h35 (by intro n h1 h2 h3; omega)

/-- The odd core of world 13: the residue modulo `945` follows the position of `c_s` on its 4-cycle. -/
-- LABEL: RESTATEMENT of MY13 `my13_nav_classification` / `my13_c_residues` × S3 class 13 (Chinese remainder by `omega`)
theorem my19_world13_mod945_odd (s b : Nat) (hs : 2 ≤ s) (hb : b % 27 = 13) (hbo : b % 2 = 1) :
    gstNavigationConstant s b % 945 = 532 ∨ gstNavigationConstant s b % 945 = 154 ∨
      gstNavigationConstant s b % 945 = 343 ∨ gstNavigationConstant s b % 945 = 721 := by
  have hb2 : b = 2 * (b / 2) + 1 := by
    have h := Nat.mod_add_div b 2
    rw [hbo] at h
    omega
  rw [hb2] at hb ⊢
  have h35 : gstNavigationConstant s (2 * (b / 2) + 1) % 35 = c s % 35 := (my13_nav_classification s (by omega) (b / 2)).2
  rcases my13_c_residues s (by omega) with h | h | h | h
  · exact Or.inl (my19_crt_mod945 s (2 * (b / 2) + 1) hs hb (h35.trans h) (by intro n h1 h2 h3; omega))
  · exact Or.inr (Or.inl (my19_crt_mod945 s (2 * (b / 2) + 1) hs hb (h35.trans h) (by intro n h1 h2 h3; omega)))
  · exact Or.inr (Or.inr (Or.inl (my19_crt_mod945 s (2 * (b / 2) + 1) hs hb (h35.trans h) (by intro n h1 h2 h3; omega))))
  · exact Or.inr (Or.inr (Or.inr (my19_crt_mod945 s (2 * (b / 2) + 1) hs hb (h35.trans h) (by intro n h1 h2 h3; omega))))

#print axioms my19_carryS_eq_carry4
#print axioms my19_digitS_eq_digit3
#print axioms my19_pow3_dvd_pow3
#print axioms my19_pow27_dvd
#print axioms my19_three_dvd_pow
#print axioms my19_mul_mod_of_mod
#print axioms my19_block_unit_mod27
#print axioms my19_step_mod27
#print axioms my19_phase
#print axioms my19_class_mod
#print axioms my19_world13_residue
#print axioms my19_world_table_gate
#print axioms my19_world_table_classes
#print axioms my19_world_table_first
#print axioms my19_world_table_early
#print axioms my19_world13_phase
#print axioms my19_world_counts
#print axioms my19_phase_of_core
#print axioms my19_window_digit
#print axioms my19_window_carry
#print axioms my19_power_quiet_row
#print axioms my19_power_row_window
#print axioms my19_power_carry_window
#print axioms my19_gate_on_power
#print axioms my19_null_gate_on_power
#print axioms my19_first_worlds
#print axioms my19_world13
#print axioms my19_world13_smallest
#print axioms my19Cell_C
#print axioms my19Cell_w
#print axioms my19Cell_mass
#print axioms my19CellOut_C
#print axioms my19CellOut_w
#print axioms my19_cell_step
#print axioms my19_cell_mass_rotation
#print axioms my19_null_gate_iff_happy
#print axioms my19_null_gate_physical
#print axioms my19_null_gate_states
#print axioms my19_null_gate_count
#print axioms my19_seven_sector
#print axioms my19_five_sector
#print axioms my19_mass_sectors
#print axioms my19_mass_no_null_gate
#print axioms my19_sector_table
#print axioms my19_aligned_iff_sectors
#print axioms my19_intersection
#print axioms my19_world13_cell
#print axioms my19_null_world_gate_cells
#print axioms my19_nongate_row
#print axioms my19_nongate_worlds
#print axioms my19_survivor_worlds
#print axioms my19_cylinder
#print axioms my19_crt_mod945
#print axioms my19_world13_mod945_even
#print axioms my19_world13_mod945_odd
