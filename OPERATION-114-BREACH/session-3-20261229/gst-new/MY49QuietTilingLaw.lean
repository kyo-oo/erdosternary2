-- Operation 114, seat MY49 (wave 19): THE PHYSICS OF QUIETNESS — the quiet tiling, the full-carry replay period,
-- the terminal state and the physical packet law, as exact laws on the repository's own row objects.
-- Repository mathematics only: ErdosTernary2.lean (the binary bridge `gstBinaryBridgeOutputS` /
-- `gstBinaryBridgeNextCarryS` / `gstBinaryBridgeEventS` L14266–14278, its event classes L14333–14357, the LTE
-- identity `lte_identity` L371 and `c_mod9_all` L413, the residual NULL reduction L10419 and the seeded
-- regeneration L10064–10083), GSTCanonicalSevenAxisBridge (`digit3`), and the kernel-checked law files
-- PFDivisionFCarryGeometryLaw (the ×4 quiet band), QW4RegenerationLaw (the k = 1 origin is never closed),
-- PZOmegaDescentLaw (the NULL step is U-neutral), S5WorldtraceTailLaw (the Worldtrace tail).
-- Every theorem is preceded by a `-- LABEL:` line: RESTATEMENT of a repository theorem, or NEW (what it combines).
-- Tactics: exact, apply, intro, rw, refine, obtain/rcases, induction, simp only (core lemmas), omega, decide on
-- closed numerals only.  No sorry / admit / axiom / native_decide / set_option.
-- Composition proofs kernel-checked on core Lean 4.33.0-rc2 with operation-114/wave-19/MY49/HarnessMY49.lean
-- (verbatim definitions + ingredient statements as stand-ins); this file itself needs the Mathlib build (CI lane).
import ErdosTernary2
import PFDivisionFCarryGeometryLaw
import S5WorldtraceTailLaw
import QW4RegenerationLaw
import PZOmegaDescentLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## 1. The ×2 carry read on a number: the repository's binary bridge, row by row

The repository's fundamental 2-world/3-world bridge is the microgate `a + 2*d = output + 3 * next`
(`gst_binary_bridge_exactS`).  Below it is read on a natural number `R`: `carry2 R p` is the carry entering
row `p` when `R` is doubled — the exact ×2 analogue of the repository's `carry4` (`(4 * (R % 3^p)) / 3^p`). -/

/-- The carry entering ternary row `p` when `R` is doubled (×2 twin of `carry4`, GSTCanonicalSevenAxisBridge L25). -/
def carry2 (R p : Nat) : Nat := (2 * (R % 3^p)) / 3^p

/-- LABEL: NEW (definitional twin of `carry4`).  The ×2 carry entering row zero is zero. -/
-- LABEL: NEW (definitional twin of `carry4`)
theorem my49_carry2_zero (R : Nat) : carry2 R 0 = 0 := by
  unfold carry2
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]

/-- LABEL: NEW (definitional twin of `op114_pf_carry4_lt_four`).  The ×2 carry is a binary bit. -/
-- LABEL: NEW (definitional twin of `op114_pf_carry4_lt_four`)
theorem my49_carry2_lt_two (R p : Nat) : carry2 R p < 2 := by
  unfold carry2
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  have h1 : R % 3^p < 3^p := Nat.mod_lt _ hp
  have h2 : 2 * (R % 3^p) < 3^p * 2 := by omega
  exact Nat.div_lt_of_lt_mul h2

/-- LABEL: NEW (definitional twin of `carry4_forward_exact`, GSTCanonicalSevenAxisBridge L52).  The ×2 carry
regenerates exactly in the vertical ternary direction through the repository's bridge law. -/
-- LABEL: NEW (definitional twin of `carry4_forward_exact`, GSTCanonicalSevenAxisBridge L52)
theorem my49_carry2_forward_exact (R p : Nat) :
    carry2 R (p+1) = gstBinaryBridgeNextCarryS (carry2 R p) (digit3 R p) := by
  simp only [carry2, digit3, gstBinaryBridgeNextCarryS, Nat.pow_succ]
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  have hsplit : R % (3^p * 3) = R % 3^p + 3^p * (R / 3^p % 3) := by
    rw [Nat.mod_mul]
  rw [hsplit]
  have hshape :
      2 * (R % 3^p + 3^p * (R / 3^p % 3)) =
        2 * (R % 3^p) + 3^p * (2 * (R / 3^p % 3)) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_assoc]
  rw [hshape, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ hp]

/-- LABEL: NEW (definitional twin of `digit3_mul_four_exact`, GSTCanonicalSevenAxisBridge L67).  Doubling exposes
the local ×2 output trit exactly: the digit of `2 * R` at row `p` is the bridge output of the cell. -/
-- LABEL: NEW (definitional twin of `digit3_mul_four_exact`, GSTCanonicalSevenAxisBridge L67)
theorem my49_digit3_mul_two_exact (R p : Nat) :
    digit3 (2 * R) p = gstBinaryBridgeOutputS (carry2 R p) (digit3 R p) := by
  unfold digit3 carry2 gstBinaryBridgeOutputS
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  have hsplit : R = R % 3^p + 3^p * (R / 3^p) := by
    have h := Nat.mod_add_div R (3^p)
    omega
  have hscaled := congrArg (fun x : Nat => 2 * x) hsplit
  have hshape :
      2 * R = 2 * (R % 3^p) + 3^p * (2 * (R / 3^p)) := by
    calc
      2 * R = 2 * (R % 3^p + 3^p * (R / 3^p)) := hscaled
      _ = 2 * (R % 3^p) + 3^p * (2 * (R / 3^p)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_assoc]
  rw [hshape, Nat.add_mul_div_left _ _ hp]
  simp [Nat.add_mod, Nat.mul_mod]

/-- LABEL: NEW.  The ×2 cell mass law on a number (twin of `op114_pf_cell_mass`): `carry2 + 2 * digit` splits into
the output digit of `2 * R` plus three times the next carry — the repository's bridge equation read row by row. -/
-- LABEL: NEW
theorem my49_cell_mass (R p : Nat) :
    carry2 R p + 2 * digit3 R p = digit3 (2 * R) p + 3 * carry2 R (p+1) := by
  rw [my49_carry2_forward_exact, my49_digit3_mul_two_exact]
  exact gst_binary_bridge_exactS (carry2 R p) (digit3 R p)

/-- LABEL: NEW (closed numerals of the repository's bridge).  The bridge facts behind the four quiet cells. -/
-- LABEL: NEW (closed numerals of the repository's bridge)
theorem my49_bridge_cells :
    gstBinaryBridgeOutputS 0 0 = 0 ∧ gstBinaryBridgeNextCarryS 0 0 = 0 ∧
    gstBinaryBridgeOutputS 0 2 = 1 ∧ gstBinaryBridgeNextCarryS 0 2 = 1 ∧
    gstBinaryBridgeOutputS 1 1 = 0 ∧ gstBinaryBridgeNextCarryS 1 1 = 1 ∧
    gstBinaryBridgeOutputS 1 0 = 1 ∧ gstBinaryBridgeNextCarryS 1 0 = 0 ∧
    gstBinaryBridgeOutputS 0 1 = 2 ∧ gstBinaryBridgeOutputS 1 2 = 2 := by
  decide

/-- LABEL: NEW.  **THE FOUR QUIET CELLS OF THE ×2 BRIDGE.**  If the output digit of the cell of `R` at row `p` is not
two, the cell is one of `(0,0)`, `(0,2)`, `(1,1)`, `(1,0)` — the `0` tile, the tile opener, the tile interior and
the tile closer; carry two and the CREATE / SURVIVE cells `(0,1)`, `(1,2)` are never visited. -/
-- LABEL: NEW
theorem my49_quiet_cell (R p : Nat) (hq : digit3 (2 * R) p ≠ 2) :
    (carry2 R p = 0 ∧ digit3 R p = 0) ∨ (carry2 R p = 0 ∧ digit3 R p = 2) ∨
      (carry2 R p = 1 ∧ digit3 R p = 1) ∨ (carry2 R p = 1 ∧ digit3 R p = 0) := by
  have hcell := my49_digit3_mul_two_exact R p
  have hd := op114_pf_digit3_lt_three R p
  have hlt := my49_carry2_lt_two R p
  obtain ⟨o00, n00, o02, n02, o11, n11, o10, n10, o01, o12⟩ := my49_bridge_cells
  have hdc : digit3 R p = 0 ∨ digit3 R p = 1 ∨ digit3 R p = 2 := by omega
  rcases Nat.eq_zero_or_pos (carry2 R p) with c0 | c1
  · rw [c0] at hcell
    rcases hdc with d0 | d1 | d2
    · exact Or.inl ⟨c0, d0⟩
    · rw [d1, o01] at hcell; omega
    · exact Or.inr (Or.inl ⟨c0, d2⟩)
  · have c1' : carry2 R p = 1 := by omega
    rw [c1'] at hcell
    rcases hdc with d0 | d1 | d2
    · exact Or.inr (Or.inr (Or.inr ⟨c1', d0⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨c1', d1⟩))
    · rw [d2, o12] at hcell; omega

/-- The number of rows below `p` at which `Y` has digit one (the parity of this count is the tile state). -/
def onesBelow (Y : Nat) : Nat → Nat
  | 0 => 0
  | p+1 => onesBelow Y p + (if digit3 Y p = 1 then 1 else 0)

/-- LABEL: NEW (the tile-state law; combines the binary bridge with `digit3`).  **Under physical quietness the
×2 carry is the parity of the ones of the quiet word**: if rows `0..P` of `2 * R` carry no digit two, then for
every `p ≤ P` the carry entering row `p` of `R` is `onesBelow (2 * R) p % 2` — the tile state at row `p`. -/
-- LABEL: NEW (the tile-state law; combines the binary bridge with `digit3`)
theorem my49_quiet_carry_is_parity (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 (2 * R) q ≠ 2) :
    ∀ p, p ≤ P → carry2 R p = onesBelow (2 * R) p % 2 := by
  intro p
  induction p with
  | zero => intro _; rw [my49_carry2_zero]; rfl
  | succ p ih =>
      intro hle
      have hp : p ≤ P := by omega
      have hpar := ih hp
      have hq : digit3 (2 * R) p ≠ 2 := hQ p hp
      have hcell := my49_digit3_mul_two_exact R p
      have hnext := my49_carry2_forward_exact R p
      obtain ⟨o00, n00, o02, n02, o11, n11, o10, n10, o01, o12⟩ := my49_bridge_cells
      rcases my49_quiet_cell R p hq with ⟨c0, d0⟩ | ⟨c0, d2⟩ | ⟨c1, d1⟩ | ⟨c1, d0⟩
      · rw [c0, d0, o00] at hcell; rw [c0, d0, n00] at hnext
        rw [hnext, onesBelow, hcell, if_neg (by decide), Nat.add_zero, ← hpar, c0]
      · rw [c0, d2, o02] at hcell; rw [c0, d2, n02] at hnext
        rw [hnext, onesBelow, hcell, if_pos rfl, Nat.add_mod]
        omega
      · rw [c1, d1, o11] at hcell; rw [c1, d1, n11] at hnext
        rw [hnext, onesBelow, hcell, if_neg (by decide), Nat.add_zero, ← hpar, c1]
      · rw [c1, d0, o10] at hcell; rw [c1, d0, n10] at hnext
        rw [hnext, onesBelow, hcell, if_pos rfl, Nat.add_mod]
        omega

/-- LABEL: NEW (the forced-rows chart).  **Under physical quietness the quiet word forces the tile word row by
row**: the digit of `R` at row `p` is `(carry + 2 * digit) % 3` with the carry the parity of the ones below —
so row `p` of `R` is an opener (digit two) exactly at a one of the quiet word with an even number of ones below,
a closer (digit zero, carry one) exactly at a zero with an odd number below, and so on. -/
-- LABEL: NEW (the forced-rows chart)
theorem my49_quiet_forced_rows (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 (2 * R) q ≠ 2) (p : Nat) (hp : p ≤ P) :
    digit3 R p = ((onesBelow (2 * R) p % 2) + 2 * digit3 (2 * R) p) % 3 := by
  have hpar := my49_quiet_carry_is_parity R P hQ p hp
  have hcell := my49_digit3_mul_two_exact R p
  have hq : digit3 (2 * R) p ≠ 2 := hQ p hp
  have hd := op114_pf_digit3_lt_three (2 * R) p
  rw [← hpar]
  obtain ⟨o00, n00, o02, n02, o11, n11, o10, n10, o01, o12⟩ := my49_bridge_cells
  rcases my49_quiet_cell R p hq with ⟨c0, d0⟩ | ⟨c0, d2⟩ | ⟨c1, d1⟩ | ⟨c1, d0⟩
  · rw [c0, d0, o00] at hcell; omega
  · rw [c0, d2, o02] at hcell; omega
  · rw [c1, d1, o11] at hcell; omega
  · rw [c1, d0, o10] at hcell; omega

/-! ## 3. The tiles `0` and `21*0` on the rows of `R`, and the exact tiling law -/

/-- **THE TILES.**  `Tiled R s n`: rows `s..s+n-1` of `R` are a concatenation of closed tiles, read low to
high: the `0` tile (one row, digit zero) and the `21*0` tile (a digit two, then `k` ones, then a zero). -/
inductive Tiled (R : Nat) : Nat → Nat → Prop
  | nil (s : Nat) : Tiled R s 0
  | zero (s n : Nat) : digit3 R s = 0 → Tiled R (s+1) n → Tiled R s (n+1)
  | exc (s n k : Nat) : digit3 R s = 2 → (∀ i, i < k → digit3 R (s+1+i) = 1) →
      digit3 R (s+1+k) = 0 → Tiled R (s+2+k) n → Tiled R s (n+2+k)

/-- **ZERO DRAIN AT THE BOTTOM, OPEN OR CLOSED AT THE TOP.**  `TiledOpen R s n`: rows `s..s+n-1` are closed
tiles followed by at most one open tile `21*` whose closing zero is the drain above the top row. -/
inductive TiledOpen (R : Nat) : Nat → Nat → Prop
  | closed (s n : Nat) : Tiled R s n → TiledOpen R s n
  | open (s n k : Nat) : Tiled R s n → digit3 R (s+n) = 2 → (∀ i, i < k → digit3 R (s+n+1+i) = 1) →
      TiledOpen R s (n+1+k)

/-- LABEL: NEW (tile algebra).  A `0` tile below a tiled block. -/
-- LABEL: NEW (tile algebra)
theorem my49_tiledopen_zero_prefix (R s n : Nat) (d0 : digit3 R s = 0) (h : TiledOpen R (s+1) n) :
    TiledOpen R s (n+1) := by
  rcases h with ⟨_, t⟩ | ⟨n', k, t, h2, hones⟩
  · exact TiledOpen.closed s (n+1) (Tiled.zero s n d0 t)
  · rw [show n'+1+k+1 = n'+1+1+k by omega]
    refine TiledOpen.open s (n'+1) k (Tiled.zero s n' d0 t) ?_ ?_
    · rw [show s + (n'+1) = s+1+n' by omega]; exact h2
    · intro i hi
      rw [show s + (n'+1) + 1 + i = s+1+n'+1+i by omega]
      exact hones i hi

/-- LABEL: NEW (tile algebra).  An opener, `m` ones and a closer below a tiled block. -/
-- LABEL: NEW (tile algebra)
theorem my49_tiledopen_exc_prefix (R s m n' : Nat) (d2 : digit3 R s = 2)
    (hones : ∀ i, i < m → digit3 R (s+1+i) = 1) (dclo : digit3 R (s+1+m) = 0)
    (h : TiledOpen R (s+2+m) n') : TiledOpen R s (n'+2+m) := by
  rcases h with ⟨_, t⟩ | ⟨n'', k, t, h2, hk⟩
  · exact TiledOpen.closed s (n'+2+m) (Tiled.exc s n' m d2 hones dclo t)
  · rw [show n''+1+k+2+m = n''+2+m+1+k by omega]
    refine TiledOpen.open s (n''+2+m) k (Tiled.exc s n'' m d2 hones dclo t) ?_ ?_
    · rw [show s + (n''+2+m) = s+2+m+n'' by omega]; exact h2
    · intro i hi
      rw [show s + (n''+2+m) + 1 + i = s+2+m+n'' + 1 + i by omega]
      exact hk i hi

/-- LABEL: NEW (tile algebra).  Walking up a run of ones entered with carry one: the carry stays one and
every output digit is zero (the `1*` part of a tile maps to `0*`). -/
-- LABEL: NEW (tile algebra)
theorem my49_walk_ones (R s k : Nat) (h1 : carry2 R s = 1) (hones : ∀ i, i < k → digit3 R (s+i) = 1) :
    carry2 R (s+k) = 1 ∧ ∀ p, p < k → digit3 (2 * R) (s+p) ≠ 2 := by
  obtain ⟨o00, n00, o02, n02, o11, n11, o10, n10, o01, o12⟩ := my49_bridge_cells
  induction k with
  | zero => exact ⟨h1, by intro p hp; omega⟩
  | succ k ihk =>
      obtain ⟨hc, hqk⟩ := ihk (fun i hi => hones i (by omega))
      have hc1 := my49_digit3_mul_two_exact R (s+k)
      have hn1 := my49_carry2_forward_exact R (s+k)
      have hone : digit3 R (s+k) = 1 := hones k (by omega)
      rw [hc, hone, o11] at hc1; rw [hc, hone, n11] at hn1
      refine ⟨by rw [show s+(k+1) = s+k+1 by omega]; exact hn1, fun p hp => ?_⟩
      by_cases h : p < k
      · exact hqk p h
      · have : p = k := by omega
        subst p; omega

/-- LABEL: NEW.  The tiling law by induction on the number of rows, with the entry carry as the tile state:
entry carry zero forces a `0` tile or an opener; entry carry one forces a closer or an interior one. -/
-- LABEL: NEW
theorem my49_quiet_tiledopen_aux (R : Nat) : ∀ n s,
    (carry2 R s = 0 → (∀ p, p < n → digit3 (2 * R) (s+p) ≠ 2) → TiledOpen R s n) ∧
    (carry2 R s = 1 → (∀ p, p < n → digit3 (2 * R) (s+p) ≠ 2) →
      (∃ m n', m + 1 + n' = n ∧ (∀ i, i < m → digit3 R (s+i) = 1) ∧ digit3 R (s+m) = 0 ∧
          TiledOpen R (s+m+1) n') ∨
      (∀ i, i < n → digit3 R (s+i) = 1)) := by
  intro n
  induction n with
  | zero =>
      intro s
      exact ⟨fun _ _ => TiledOpen.closed s 0 (Tiled.nil s), fun _ _ => Or.inr (by intro i h; omega)⟩
  | succ n ih =>
      intro s
      obtain ⟨o00, n00, o02, n02, o11, n11, o10, n10, o01, o12⟩ := my49_bridge_cells
      constructor
      · -- entry carry zero
        intro c0 hq
        have hcell := my49_digit3_mul_two_exact R s
        have hnext := my49_carry2_forward_exact R s
        rw [c0] at hcell hnext
        have hqs := hq 0 (by omega)
        rw [Nat.add_zero] at hqs
        have hdc : digit3 R s = 0 ∨ digit3 R s = 1 ∨ digit3 R s = 2 := by
          have := op114_pf_digit3_lt_three R s; omega
        have hq1 : ∀ p, p < n → digit3 (2 * R) (s+1+p) ≠ 2 := by
          intro p hp
          have h := hq (p+1) (by omega)
          rwa [show s + (p+1) = s+1+p by omega] at h
        rcases hdc with d0 | d1 | d2
        · rw [d0, o00] at hcell; rw [d0, n00] at hnext
          exact my49_tiledopen_zero_prefix R s n d0 ((ih (s+1)).1 hnext hq1)
        · rw [d1, o01] at hcell; omega
        · rw [d2, o02] at hcell; rw [d2, n02] at hnext
          rcases (ih (s+1)).2 hnext hq1 with ⟨m, n', hlen, hones, hclo, hrest⟩ | hall
          · rw [show s+1+m+1 = s+2+m by omega] at hrest
            have hpre := my49_tiledopen_exc_prefix R s m n' d2 hones hclo hrest
            rw [show n'+2+m = n+1 by omega] at hpre
            exact hpre
          · have hop := TiledOpen.open s 0 n (Tiled.nil s) d2 (fun i hi => hall i (by omega))
            rw [show 0+1+n = n+1 by omega] at hop
            exact hop
      · -- entry carry one
        intro c1 hq
        have hcell := my49_digit3_mul_two_exact R s
        have hnext := my49_carry2_forward_exact R s
        rw [c1] at hcell hnext
        have hqs := hq 0 (by omega)
        rw [Nat.add_zero] at hqs
        have hdc : digit3 R s = 0 ∨ digit3 R s = 1 ∨ digit3 R s = 2 := by
          have := op114_pf_digit3_lt_three R s; omega
        have hq1 : ∀ p, p < n → digit3 (2 * R) (s+1+p) ≠ 2 := by
          intro p hp
          have h := hq (p+1) (by omega)
          rwa [show s + (p+1) = s+1+p by omega] at h
        rcases hdc with d0 | d1 | d2
        · rw [d0, o10] at hcell; rw [d0, n10] at hnext
          refine Or.inl ⟨0, n, by omega, by intro i hi; omega, d0, ?_⟩
          rw [show s+0+1 = s+1 by omega]
          exact (ih (s+1)).1 hnext hq1
        · rw [d1, o11] at hcell; rw [d1, n11] at hnext
          rcases (ih (s+1)).2 hnext hq1 with ⟨m, n', hlen, hones, hclo, hrest⟩ | hall
          · rw [show s+1+m+1 = s+(m+1)+1 by omega] at hrest
            have hclo' : digit3 R (s+(m+1)) = 0 := by rw [show s+(m+1) = s+1+m by omega]; exact hclo
            refine Or.inl ⟨m+1, n', by omega, ?_, hclo', hrest⟩
            intro i hi
            by_cases h : i = 0
            · subst i; exact d1
            · rw [show s+i = s+1+(i-1) by omega]
              exact hones (i-1) (by omega)
          · refine Or.inr (fun i hi => ?_)
            by_cases h : i = 0
            · subst i; exact d1
            · rw [show s+i = s+1+(i-1) by omega]
              exact hall (i-1) (by omega)
        · rw [d2, o12] at hcell; omega

/-- LABEL: NEW (combines the binary bridge cell laws with the tile inductive).  **THE QUIET TILING LAW, direction
⟸.**  Under physical quietness (rows `0..n-1` of `2 * R` carry no digit two, zero drain at the bottom) the rows
`0..n-1` of `R` tile by `0` and `21*0`, the last tile possibly open. -/
-- LABEL: NEW (combines the binary bridge cell laws with the tile inductive)
theorem my49_quiet_tiledopen (R n : Nat) (hQ : ∀ p, p < n → digit3 (2 * R) p ≠ 2) : TiledOpen R 0 n := by
  obtain ⟨q, _⟩ := my49_quiet_tiledopen_aux R n 0
  refine q (my49_carry2_zero R) ?_
  intro p hp
  rw [show 0 + p = p by omega]
  exact hQ p hp

/-- LABEL: NEW.  Direction ⟹ of the tiling law for closed tiles: the image of a closed tiling is quiet and
drains to carry zero. -/
-- LABEL: NEW
theorem my49_tiled_quiet (R : Nat) : ∀ n s, carry2 R s = 0 → Tiled R s n →
    carry2 R (s+n) = 0 ∧ ∀ p, p < n → digit3 (2 * R) (s+p) ≠ 2 := by
  intro n s c0 t
  induction t with
  | nil s => exact ⟨c0, by intro p hp; omega⟩
  | zero s n d0 ht ih =>
      obtain ⟨o00, n00, o02, n02, o11, n11, o10, n10, o01, o12⟩ := my49_bridge_cells
      have hcell := my49_digit3_mul_two_exact R s
      have hnext := my49_carry2_forward_exact R s
      rw [c0, d0, o00] at hcell; rw [c0, d0, n00] at hnext
      have ihq : ∀ p, p < n → digit3 (2 * R) (s+1+p) ≠ 2 := fun p hp => (ih hnext).2 p hp
      refine ⟨by rw [show s+(n+1) = s+1+n by omega]; exact (ih hnext).1, fun p hp => ?_⟩
      by_cases h : p = 0
      · subst p; rw [Nat.add_zero]; omega
      · have h1 : p = 1 + (p-1) := by omega
        rw [h1, show s + (1 + (p-1)) = s+1+(p-1) by omega]
        exact ihq (p-1) (by omega)
  | exc s n k d2 hones d0 ht ih =>
      obtain ⟨o00, n00, o02, n02, o11, n11, o10, n10, o01, o12⟩ := my49_bridge_cells
      have hcell := my49_digit3_mul_two_exact R s
      have hnext := my49_carry2_forward_exact R s
      rw [c0, d2, o02] at hcell; rw [c0, d2, n02] at hnext
      -- walk up the ones: the carry stays one and every output is zero
      have walk := my49_walk_ones R (s+1) k hnext hones
      obtain ⟨hc1, hq1⟩ := walk
      have hcell0 := my49_digit3_mul_two_exact R (s+1+k)
      have hnext0 := my49_carry2_forward_exact R (s+1+k)
      rw [hc1, d0, o10] at hcell0; rw [hc1, d0, n10] at hnext0
      rw [show s+1+k+1 = s+2+k by omega] at hnext0
      obtain ⟨hd, hq⟩ := ih hnext0
      refine ⟨by rw [show s+(n+2+k) = s+2+k+n by omega]; exact hd, fun p hp => ?_⟩
      by_cases h0 : p = 0
      · subst p; rw [Nat.add_zero]; omega
      by_cases h1 : p < k+1
      · have h2 : p = 1 + (p-1) := by omega
        rw [h2, show s + (1 + (p-1)) = s+1+(p-1) by omega]
        exact hq1 (p-1) (by omega)
      · by_cases hp1 : p = k+1
        · subst p
          rw [show s + (k+1) = s+1+k by omega]
          omega
        · have h3 : p = k+2+(p-k-2) := by omega
          rw [h3, show s + (k+2+(p-k-2)) = s+2+k+(p-k-2) by omega]
          exact hq (p-k-2) (by omega)

/-- LABEL: NEW (combines the binary bridge cell laws with the tile inductive).  **THE QUIET TILING LAW, direction
⟹.**  A closed or open tiling of rows `0..n-1` of `R` makes rows `0..n-1` of `2 * R` quiet: each tile `0` maps
to `0` and each tile `21*0` maps to `10*1` (an open tile maps to `10*`). -/
-- LABEL: NEW (combines the binary bridge cell laws with the tile inductive)
theorem my49_tiledopen_quiet (R n : Nat) (h : TiledOpen R 0 n) : ∀ p, p < n → digit3 (2 * R) p ≠ 2 := by
  obtain ⟨o00, n00, o02, n02, o11, n11, o10, n10, o01, o12⟩ := my49_bridge_cells
  rcases h with ⟨_, t⟩ | ⟨n', k, t, h2, hones⟩
  · have hq := (my49_tiled_quiet R n 0 (my49_carry2_zero R) t).2
    intro p hp
    have h := hq p hp
    rwa [show 0 + p = p by omega] at h
  · -- a closed block, then the open tile `2 1*`: its opener is a DESTROY (output one), its ones output zero
    rw [Nat.zero_add] at h2 hones
    obtain ⟨hc0, hq0⟩ := my49_tiled_quiet R n' 0 (my49_carry2_zero R) t
    rw [Nat.zero_add] at hc0
    have hcell := my49_digit3_mul_two_exact R n'
    have hnext := my49_carry2_forward_exact R n'
    rw [hc0, h2, o02] at hcell; rw [hc0, h2, n02] at hnext
    have walk := my49_walk_ones R (n'+1) k hnext hones
    intro p hp
    by_cases h : p < n'
    · have h' := hq0 p h
      rwa [show 0 + p = p by omega] at h'
    · have hopen : n' < p ∨ p = n' := by omega
      rcases hopen with hlt | heq
      · have h1 : p = n'+1+(p-n'-1) := by omega
        rw [h1]
        exact walk.2 (p-n'-1) (by omega)
      · subst p; omega

/-- LABEL: NEW (the exact tiling law under physical quietness; combines the binary bridge cell laws with the
tile inductive on `digit3`).  **THE QUIET TILING LAW.**  For every `R` and `n`: rows `0..n-1` of `2 * R` carry
no digit two if and only if rows `0..n-1` of `R` tile by `0` and `21*0` (the last tile possibly open).  The
tiling is a chart of quietness, not a filter. -/
-- LABEL: NEW (the exact tiling law under physical quietness; combines the binary bridge cell laws with the e inductive on `digit3`)
theorem my49_quiet_tiling_law (R n : Nat) :
    (∀ p, p < n → digit3 (2 * R) p ≠ 2) ↔ TiledOpen R 0 n :=
  ⟨my49_quiet_tiledopen R n, my49_tiledopen_quiet R n⟩

/-- LABEL: NEW (definitional).  The digit of `x` at row `p` is read off the residue of `x` below row `p+1`. -/
-- LABEL: NEW (definitional)
theorem my49_digit3_of_mod (x p : Nat) : (x % 3^(p+1)) / 3^p = digit3 x p := by
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  have hpow : 3 ^ (p+1) = 3^p * 3 := by
    show 3 ^ (Nat.succ p) = 3^p * 3
    rw [Nat.pow_succ', Nat.mul_comm]
  rw [hpow]
  have hsplit : x % (3^p * 3) = x % 3^p + 3^p * (x / 3^p % 3) := by rw [Nat.mod_mul]
  have hlt : x % 3^p < 3^p := Nat.mod_lt _ hp
  rw [hsplit, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
  rfl

/-- LABEL: NEW (definitional).  Numbers congruent below `3^n` have the same digits below row `n`. -/
-- LABEL: NEW (definitional)
theorem my49_digit3_congr (x y n p : Nat) (h : x % 3^n = y % 3^n) (hp : p < n) : digit3 x p = digit3 y p := by
  rw [← my49_digit3_of_mod, ← my49_digit3_of_mod]
  have hd : 3^(p+1) ∣ 3^n := Nat.pow_dvd_pow 3 (by omega : p+1 ≤ n)
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd, h]

/-! ## 4. The tiling is a chart: the exact no-go for the tiling alone -/

/-- LABEL: NEW (definitional, modular arithmetic).  Multiplication by a constant respects agreement below `m`. -/
-- LABEL: NEW (definitional, modular arithmetic)
theorem my49_congr_mul_left (m c x y : Nat) (h : x % m = y % m) : (c * x) % m = (c * y) % m := by
  simp only [Nat.mul_mod, h, Nat.mod_mod]

/-- LABEL: NEW (definitional, modular arithmetic).  For odd `m` the half of `m + 1` is an inverse of two:
`2 * x * ((m+1)/2)` agrees with `x` below `m`. -/
-- LABEL: NEW (definitional, modular arithmetic)
theorem my49_reduce2 (m x : Nat) (hinv : 2 * ((m + 1) / 2) = m + 1) : (2 * x * ((m + 1) / 2)) % m = x % m := by
  have e : 2 * x * ((m + 1) / 2) = x * m + x := by
    calc 2 * x * ((m + 1) / 2) = (x * 2) * ((m + 1) / 2) := by rw [Nat.mul_comm 2 x]
      _ = x * (2 * ((m + 1) / 2)) := Nat.mul_assoc x 2 ((m + 1) / 2)
      _ = x * (m + 1) := by rw [hinv]
      _ = x * m + x := by rw [Nat.mul_add, Nat.mul_one]
  rw [e, Nat.add_mod, Nat.mul_comm x m, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]

/-- LABEL: NEW (definitional).  Powers of three are odd. -/
-- LABEL: NEW (definitional)
theorem my49_three_pow_odd (n : Nat) : 3^n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- LABEL: NEW (definitional).  Powers of three are odd and the half of `3^n + 1` inverts two below `3^n`. -/
-- LABEL: NEW (definitional)
theorem my49_two_mul_inv (n : Nat) : 2 * ((3^n + 1) / 2) = 3^n + 1 := by
  have hodd : 3^n % 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  refine Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.2 ?_)
  rw [Nat.add_mod, hodd]

/-- LABEL: NEW (definitional).  Doubling is injective below `3^n`. -/
-- LABEL: NEW (definitional)
theorem my49_doubling_injective (n R R' : Nat) (hR : R < 3^n) (hR' : R' < 3^n)
    (h : 2 * R % 3^n = 2 * R' % 3^n) : R = R' := by
  have hinv := my49_two_mul_inv n
  have e := my49_congr_mul_left (3^n) ((3^n + 1) / 2) (2 * R) (2 * R') h
  have ec (x : Nat) : 2 * x * ((3^n + 1) / 2) = ((3^n + 1) / 2) * (2 * x) := Nat.mul_comm _ _
  rw [← ec R, ← ec R', my49_reduce2 (3^n) R hinv, my49_reduce2 (3^n) R' hinv,
    Nat.mod_eq_of_lt hR, Nat.mod_eq_of_lt hR'] at e
  exact e

/-- LABEL: NEW (definitional).  Doubling is surjective below `3^n`: every residue has a half. -/
-- LABEL: NEW (definitional)
theorem my49_doubling_surjective (n Y : Nat) : ∃ R, R < 3^n ∧ 2 * R % 3^n = Y % 3^n := by
  have hpos : 0 < 3^n := Nat.pow_pos (by decide)
  have hinv := my49_two_mul_inv n
  refine ⟨(Y % 3^n) * ((3^n + 1) / 2) % 3^n, Nat.mod_lt _ hpos, ?_⟩
  have hcongr := my49_congr_mul_left (3^n) 2 ((Y % 3^n) * ((3^n + 1) / 2) % 3^n) ((Y % 3^n) * ((3^n + 1) / 2))
    (Nat.mod_mod ((Y % 3^n) * ((3^n + 1) / 2)) (3^n))
  have hcomm : (Y % 3^n) * (2 * ((3^n + 1) / 2)) = 2 * ((Y % 3^n) * ((3^n + 1) / 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (Y % 3^n) 2, Nat.mul_assoc]
  have e : 2 * ((Y % 3^n) * ((3^n + 1) / 2)) = (Y % 3^n) * 3^n + Y % 3^n := by
    calc 2 * ((Y % 3^n) * ((3^n + 1) / 2)) = (Y % 3^n) * (2 * ((3^n + 1) / 2)) := hcomm.symm
      _ = (Y % 3^n) * (3^n + 1) := by rw [hinv]
      _ = (Y % 3^n) * 3^n + Y % 3^n := by rw [Nat.mul_add, Nat.mul_one]
  rw [hcongr, e, Nat.add_mod, Nat.mul_comm (Y % 3^n) (3^n), Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
    Nat.mod_mod]

/-- LABEL: NEW (the chart / no-go; combines the tiling law with the surjectivity and injectivity of doubling).
**THE TILING IS A CHART.**  For every `Y` whose rows below `n` are quiet there is an `R < 3^n` whose double agrees
with `Y` below `3^n`, and every such `R` tiles by `0` and `21*0`; by `my49_doubling_injective` that `R` is unique.
Doubling is thus a bijection from the open tile words onto the quiet words, so the tiling alone excludes exactly
what the digit test excludes — nothing more. -/
-- LABEL: NEW (the chart / no-go; combines the tiling law with the surjectivity and injectivity of doubling)
theorem my49_tiling_chart (n : Nat) (Y : Nat) (hQ : ∀ p, p < n → digit3 Y p ≠ 2) :
    ∃ R, R < 3^n ∧ 2 * R % 3^n = Y % 3^n ∧ TiledOpen R 0 n ∧
      (∀ R', R' < 3^n → 2 * R' % 3^n = Y % 3^n → R' = R) := by
  obtain ⟨R, hR, hagree⟩ := my49_doubling_surjective n Y
  have hquiet : ∀ p, p < n → digit3 (2 * R) p ≠ 2 := by
    intro p hp
    rw [my49_digit3_congr (2 * R) Y n p hagree hp]
    exact hQ p hp
  exact ⟨R, hR, hagree, my49_quiet_tiledopen R n hquiet, fun R' hR' h' =>
    my49_doubling_injective n R' R hR' hR (by rw [h', hagree])⟩

/-- LABEL: NEW (the tiling law on the powers).  For `K ≥ 1`: rows `0..n-1` of `4^K` are quiet exactly when rows
`0..n-1` of the predecessor `4^K / 2 = 2^(2K-1)` in the doubling chronology tile by `0` and `21*0`. -/
-- LABEL: NEW (the tiling law on the powers)
theorem my49_power_tiling_iff (K n : Nat) (hK : 1 ≤ K) :
    (∀ p, p < n → digit3 (4^K) p ≠ 2) ↔ TiledOpen (4^K / 2) 0 n := by
  have hdvd : 2 ∣ 4^K := by
    obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    subst hm
    refine ⟨2 * 4 ^ m, ?_⟩
    calc 4 ^ (m + 1) = 4 ^ m * 4 := Nat.pow_succ 4 m
      _ = 4 * 4 ^ m := Nat.mul_comm _ _
      _ = 2 * 2 * 4 ^ m := rfl
      _ = 2 * (2 * 4 ^ m) := Nat.mul_assoc 2 2 (4 ^ m)
  have hdouble : 2 * (4^K / 2) = 4^K := Nat.mul_div_cancel' hdvd
  have h := my49_quiet_tiling_law (4^K / 2) n
  rw [hdouble] at h
  exact h

/-! ## 5. PF's ×4 quiet band read through the ×2 bridge: the second micro-carry is the previous digit -/

/-- LABEL: NEW (the two micro-carries of one ×4 cell; combines `carry4` with the ×2 carry twin).  The ×4 carry
into row `p` is twice the carry of the first doubling plus the carry of the second doubling:
`carry4 R p = 2 * carry2 R p + carry2 (2 * R) p`. -/
-- LABEL: NEW (the two micro-carries of one ×4 cell; combines `carry4` with the ×2 carry twin)
theorem my49_carry4_decomp (R p : Nat) : carry4 R p = 2 * carry2 R p + carry2 (2 * R) p := by
  unfold carry4 carry2
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  have hmod : 2 * R % 3^p = 2 * (R % 3^p) % 3^p := by
    calc 2 * R % 3^p = 2 % 3^p * (R % 3^p) % 3^p := Nat.mul_mod 2 R (3^p)
      _ = 2 % 3^p * ((R % 3^p) % 3^p) % 3^p := by rw [Nat.mod_mod]
      _ = 2 * (R % 3^p) % 3^p := (Nat.mul_mod 2 (R % 3^p) (3^p)).symm
  rw [hmod]
  have hdm := Nat.div_add_mod (2 * (R % 3^p)) (3^p)
  have shape (a b c : Nat) : 2 * (a * b + c) = a * (2 * b) + 2 * c := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 a, Nat.mul_assoc]
  have h1 : 4 * (R % 3^p) = 2 * (2 * (R % 3^p)) := by omega
  have h4 : 4 * (R % 3^p) = 3^p * (2 * (2 * (R % 3^p) / 3^p)) + 2 * (2 * (R % 3^p) % 3^p) := by
    rw [h1]
    conv => lhs; rw [← hdm]
    exact shape (3^p) (2 * (R % 3^p) / 3^p) (2 * (R % 3^p) % 3^p)
  rw [h4, Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.add_comm]

/-- LABEL: NEW (combines PF's `op114_pf_quiet_band` with the ×2 bridge cell law and the micro-carry split).
**On a quiet input the first doubling carries nothing and the ×4 carry is the carry of the second doubling**: if
rows `0..P` of `R` carry no digit two, then `carry2 R p = 0` for every `p ≤ P`, the carry of the second doubling
`2 * R → 4 * R` is `carry4 R p`, and PF's band bound `carry4 R p ≤ 1` is the tile state of that doubling. -/
-- LABEL: NEW (combines PF's `op114_pf_quiet_band` with the ×2 bridge cell law and the micro-carry split)
theorem my49_pf_band_second_carry (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) :
    ∀ p, p ≤ P → carry2 R p = 0 ∧ carry2 (2 * R) p = carry4 R p ∧ carry4 R p ≤ 1 := by
  intro p
  induction p with
  | zero =>
      intro _
      rw [my49_carry4_decomp, my49_carry2_zero, my49_carry2_zero]
      omega
  | succ p ih =>
      intro hle
      have hp : p ≤ P := by omega
      obtain ⟨c0, hsec, hband⟩ := ih hp
      have hnext := my49_carry2_forward_exact R p
      rw [c0] at hnext
      have hq : digit3 R p ≠ 2 := hQ p hp
      have hlt := op114_pf_digit3_lt_three R p
      unfold gstBinaryBridgeNextCarryS at hnext
      have c0' : carry2 R (p+1) = 0 := by omega
      have hband' := (op114_pf_quiet_band R P hQ (p+1) hle).1
      have hsec' : carry2 (2 * R) (p+1) = carry4 R (p+1) := by
        rw [my49_carry4_decomp R (p+1), c0']
        omega
      exact ⟨c0', hsec', hband'⟩

/-- LABEL: NEW (combines PF's `op114_pf_quiet_carry_is_previous_digit` with the ×2 bridge).  **The second micro-carry
is the previous digit**: on a quiet input the carry entering row `p+1` of the second doubling `2 * R → 4 * R` is the
digit of `R` at row `p` — PF's "carry is the previous digit" law, read as the tile state of the second doubling. -/
-- LABEL: NEW (combines PF's `op114_pf_quiet_carry_is_previous_digit` with the ×2 bridge)
theorem my49_pf_band_second_carry_is_previous_digit (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) :
    ∀ p, p < P → carry2 (2 * R) (p+1) = digit3 R p := by
  intro p hp
  rw [(my49_pf_band_second_carry R P hQ (p+1) (by omega)).2.1]
  exact op114_pf_quiet_carry_is_previous_digit R P hQ p hp

/-! ## 6. The full-carry replay period `L = 2 * 3^(q-1)` (Boss's move 48) -/

/-- LABEL: NEW (definitional).  The LTE quotient at every level `j`. -/
noncomputable def lteq : Nat → Nat := fun j => if j = 0 then 1 else c j

/-- LABEL: RESTATEMENT-of `lte_identity` + `c_mod9_all` (definitional).  `4^(3^j) = 1 + 3^(j+1) * lteq j` with `lteq j` one modulo three. -/
-- LABEL: RESTATEMENT-of `lte_identity` + `c_mod9_all` (definitional)
theorem my49_lteq_identity (j : Nat) : 4^(3^j) = 1 + 3^(j+1) * lteq j ∧ lteq j % 3 = 1 := by
  cases j with
  | zero => exact ⟨by simp [lteq], by simp [lteq]⟩
  | succ j =>
      refine ⟨lte_identity (j+1) (by omega), ?_⟩
      have h := c_mod9_all j
      have hd : 3 ∣ 9 := by decide
      have h' := Nat.mod_mod_of_dvd (c (j+1)) hd
      rw [h, show 7 % 3 = 1 by decide] at h'
      show (if j + 1 = 0 then 1 else c (j+1)) % 3 = 1
      rw [if_neg (by omega)]
      exact h'.symm

/-- LABEL: NEW (THE REPLAY PERIOD; combines the repository's LTE identity `lte_identity` and `c_mod9_all` with the doubling chain).  `L = 2 * 3^(q-1)` is a period of the lower rows: `2^(t + L) % 3^q = 2^t % 3^q`. -/
-- LABEL: NEW (THE REPLAY PERIOD; combines the repository's LTE identity `lte_identity` and `c_mod9_all` with the doubling chain)
theorem my49_period (q t : Nat) (hq : 1 ≤ q) : 2^(t + 2 * 3^(q-1)) % 3^q = 2^t % 3^q := by
  have h := (my49_lteq_identity (q-1)).1
  rw [show q-1+1 = q by omega] at h
  have hpow : 2^(t + 2 * 3^(q-1)) = 2^t * 4^(3^(q-1)) := by
    rw [Nat.pow_add, Nat.pow_mul, show (2:Nat)^2 = 4 by decide]
  rw [hpow, h, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.add_mul_mod_self_left]

/-- LABEL: NEW (definitional).  Every multiple of the period is a period. -/
-- LABEL: NEW (definitional)
theorem my49_period_mul (q : Nat) (hq : 1 ≤ q) : ∀ s t, 2^(t + s * (2 * 3^(q-1))) % 3^q = 2^t % 3^q := by
  intro s
  induction s with
  | zero => intro t; simp only [Nat.zero_mul, Nat.add_zero]
  | succ s ih =>
      intro t
      have e : t + (s+1) * (2 * 3^(q-1)) = (t + s * (2 * 3^(q-1))) + 2 * 3^(q-1) := by
        rw [Nat.add_mul]; omega
      rw [e, my49_period q _ hq, ih t]

/-- LABEL: NEW (definitional).  `3^(q+1) = 3^q * 3`. -/
-- LABEL: NEW (definitional)
theorem my49_pow_succ_three (q : Nat) : 3^(q+1) = 3^q * 3 := by
  show 3 ^ (Nat.succ q) = 3^q * 3
  rw [Nat.pow_succ', Nat.mul_comm]

/-- LABEL: NEW (definitional).  The residue of `1 + 3^q * g` below `3^(q+1)`. -/
-- LABEL: NEW (definitional)
theorem my49_residue_step (q g : Nat) (hq : 1 ≤ q) : (1 + 3^q * g) % 3^(q+1) = 1 + 3^q * (g % 3) := by
  have hpos : 0 < 3^q := Nat.pow_pos (by decide)
  have hqne : q ≠ 0 := by omega
  have hpos1 : 1 < 3^q := Nat.one_lt_pow hqne (by decide)
  rw [my49_pow_succ_three, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos1,
    Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hpos1, Nat.zero_add]

/-- LABEL: NEW (THE FULL PERIOD; combines the LTE identity at two levels with the period law).  No `0 < r < 2 * 3^(q-1)` is a period: `2^r % 3^q ≠ 1`. -/
-- LABEL: NEW (THE FULL PERIOD; combines the LTE identity at two levels with the period law)
theorem my49_full_period : ∀ q, 1 ≤ q → ∀ r, 0 < r → r < 2 * 3^(q-1) → 2^r % 3^q ≠ 1 := by
  intro q
  induction q with
  | zero => intro h; omega
  | succ q ih =>
      intro hq r hr0 hr
      by_cases hq0 : q = 0
      · subst q
        have : r = 1 := by
          rw [Nat.pow_zero, Nat.mul_one] at hr
          omega
        subst r; decide
      · have hq1 : 1 ≤ q := by omega
        intro hcon
        have hposq : 0 < 3^q := Nat.pow_pos (by decide)
        have hqne : q ≠ 0 := by omega
        have hpos1 : 1 < 3^q := Nat.one_lt_pow hqne (by decide)
        rw [show q+1-1 = q by omega] at hr
        -- descend to the modulus 3^q
        have hdvd : 3^q ∣ 3^(q+1) := Nat.pow_dvd_pow 3 (by omega)
        have hlow : 2^r % 3^q = 1 := by
          have h := Nat.mod_mod_of_dvd (2^r) hdvd
          rw [hcon, Nat.mod_eq_of_lt hpos1] at h
          exact h.symm
        -- r is a multiple of the period L := 2 * 3^(q-1) at level q
        have hLpos : 0 < 2 * 3^(q-1) := by
          have := Nat.pow_pos (n := q-1) (by decide : 0 < 3); omega
        have hdm := Nat.div_add_mod r (2 * 3^(q-1))
        have hrlt : r % (2 * 3^(q-1)) < 2 * 3^(q-1) := Nat.mod_lt _ hLpos
        have hlow' : 2^(r % (2 * 3^(q-1))) % 3^q = 1 := by
          have e : r % (2 * 3^(q-1)) + (r / (2 * 3^(q-1))) * (2 * 3^(q-1)) = r := by
            calc r % (2 * 3^(q-1)) + (r / (2 * 3^(q-1))) * (2 * 3^(q-1))
                = (r / (2 * 3^(q-1))) * (2 * 3^(q-1)) + r % (2 * 3^(q-1)) := Nat.add_comm _ _
              _ = 2 * 3^(q-1) * (r / (2 * 3^(q-1))) + r % (2 * 3^(q-1)) := by rw [Nat.mul_comm]
              _ = r := hdm
          rw [← e, my49_period_mul q hq1 (r / (2 * 3^(q-1))) (r % (2 * 3^(q-1)))] at hlow
          exact hlow
        have hr'0 : r % (2 * 3^(q-1)) = 0 := by
          rcases Nat.eq_zero_or_pos (r % (2 * 3^(q-1))) with h0 | hpos'
          · exact h0
          · exact absurd hlow' (ih hq1 _ hpos' hrlt)
        rw [hr'0, Nat.add_zero] at hdm
        -- hdm : 2 * 3^(q-1) * (r / (2 * 3^(q-1))) = r
        have hpowq : 3^q = 3^(q-1) * 3 := by
          rw [show q = (q-1) + 1 by omega]
          show 3 ^ (Nat.succ (q-1)) = 3^(q-1) * 3
          rw [Nat.pow_succ', Nat.mul_comm]
        have hL : 2 * 3^q = 3 * (2 * 3^(q-1)) := by
          rw [hpowq]
          omega
        rw [hL] at hr
        have hs : r / (2 * 3^(q-1)) = 1 ∨ r / (2 * 3^(q-1)) = 2 := by
          have h1 : 2 * 3^(q-1) * (r / (2 * 3^(q-1))) < 2 * 3^(q-1) * 3 := by
            rw [hdm]; omega
          have h2 := Nat.lt_of_mul_lt_mul_left h1
          have h3 : 0 < r / (2 * 3^(q-1)) := by
            rcases Nat.eq_zero_or_pos (r / (2 * 3^(q-1))) with h0 | hpos'
            · rw [h0, Nat.mul_zero] at hdm; omega
            · exact hpos'
          omega
        rcases hs with hs1 | hs2
        · -- s = 1: 2^L = 1 + 3^q * g with g ≡ 1 [MOD 3]
          rw [hs1, Nat.mul_one] at hdm
          have hid := (my49_lteq_identity (q-1)).1
          rw [show q-1+1 = q by omega] at hid
          have hpow : 2^(2 * 3^(q-1)) = 4^(3^(q-1)) := by
            rw [Nat.pow_mul, show (2:Nat)^2 = 4 by decide]
          rw [← hdm, hpow, hid, my49_residue_step q _ hq1, (my49_lteq_identity (q-1)).2] at hcon
          omega
        · -- s = 2: the square of 1 + 3^q * g
          rw [hs2, Nat.mul_comm (2 * 3^(q-1)) 2] at hdm
          have hid := (my49_lteq_identity (q-1)).1
          rw [show q-1+1 = q by omega] at hid
          have hg := (my49_lteq_identity (q-1)).2
          have hA : (3^q * lteq (q-1)) * (3^q * lteq (q-1)) = 3^q * (3^q * (lteq (q-1) * lteq (q-1))) := by
            calc 3^q * lteq (q-1) * (3^q * lteq (q-1)) = 3^q * (lteq (q-1) * (3^q * lteq (q-1))) :=
                    Nat.mul_assoc _ _ _
              _ = 3^q * (3^q * (lteq (q-1) * lteq (q-1))) := by
                    rw [Nat.mul_left_comm (lteq (q-1)) (3^q) (lteq (q-1))]
          have hsq : (1 + 3^q * lteq (q-1)) * (1 + 3^q * lteq (q-1)) =
              1 + 3^q * (2 * lteq (q-1) + 3^q * (lteq (q-1) * lteq (q-1))) := by
            calc (1 + 3^q * lteq (q-1)) * (1 + 3^q * lteq (q-1))
                = (1 + 3^q * lteq (q-1)) * 1 + (1 + 3^q * lteq (q-1)) * (3^q * lteq (q-1)) :=
                  Nat.mul_add _ _ _
              _ = 1 + 3^q * lteq (q-1) + (1 * (3^q * lteq (q-1)) + (3^q * lteq (q-1)) * (3^q * lteq (q-1))) := by
                  rw [Nat.mul_one, Nat.add_mul]
              _ = 1 + 3^q * lteq (q-1) + (3^q * lteq (q-1) + 3^q * (3^q * (lteq (q-1) * lteq (q-1)))) := by
                  rw [Nat.one_mul, hA]
              _ = 1 + (3^q * (2 * lteq (q-1)) + 3^q * (3^q * (lteq (q-1) * lteq (q-1)))) := by
                  have h2 : 3^q * lteq (q-1) + 3^q * lteq (q-1) = 3^q * (2 * lteq (q-1)) := by
                    rw [Nat.two_mul, ← Nat.mul_add]
                  omega
              _ = 1 + 3^q * (2 * lteq (q-1) + 3^q * (lteq (q-1) * lteq (q-1))) := by
                  rw [Nat.mul_add]
          have hpow : 2^(2 * (2 * 3^(q-1))) = 4^(2 * 3^(q-1)) := by
            rw [Nat.pow_mul, show (2:Nat)^2 = 4 by decide]
          have h4 : 4^(2 * 3^(q-1)) = (4^(3^(q-1)))^2 := by
            rw [Nat.mul_comm, Nat.pow_mul]
          rw [← hdm, hpow, h4, Nat.pow_two, hid, hsq, my49_residue_step q _ hq1] at hcon
          have h3q : 3^q % 3 = 0 := by
            rw [Nat.pow_mod, Nat.mod_self, Nat.zero_pow (by omega : 0 < q), Nat.zero_mod]
          have hmod : (2 * lteq (q-1) + 3^q * (lteq (q-1) * lteq (q-1))) % 3 = 2 := by
            have h1 : (2 * lteq (q-1)) % 3 = 2 := by rw [Nat.mul_mod, hg]
            have h2 : (3^q * (lteq (q-1) * lteq (q-1))) % 3 = 0 := by
              rw [Nat.mul_mod, h3q, Nat.zero_mul, Nat.zero_mod]
            rw [Nat.add_mod, h1, h2, Nat.add_zero]
          rw [hmod] at hcon
          omega

/-- LABEL: NEW.  Every period of the lower rows below `3^q` is a multiple of the full period `2 * 3^(q-1)`. -/
-- LABEL: NEW
theorem my49_periods_are_multiples (q d : Nat) (hq : 1 ≤ q) (h : 2^d % 3^q = 1) :
    2 * 3^(q-1) ∣ d := by
  have hLpos : 0 < 2 * 3^(q-1) := by
    have := Nat.pow_pos (n := q-1) (by decide : 0 < 3); omega
  have hdm := Nat.div_add_mod d (2 * 3^(q-1))
  have hlow : 2^(d % (2 * 3^(q-1))) % 3^q = 1 := by
    have e : d % (2 * 3^(q-1)) + (d / (2 * 3^(q-1))) * (2 * 3^(q-1)) = d := by
      calc d % (2 * 3^(q-1)) + (d / (2 * 3^(q-1))) * (2 * 3^(q-1))
          = (d / (2 * 3^(q-1))) * (2 * 3^(q-1)) + d % (2 * 3^(q-1)) := Nat.add_comm _ _
        _ = 2 * 3^(q-1) * (d / (2 * 3^(q-1))) + d % (2 * 3^(q-1)) := by rw [Nat.mul_comm]
        _ = d := hdm
    rw [← e, my49_period_mul q hq (d / (2 * 3^(q-1))) (d % (2 * 3^(q-1)))] at h
    exact h
  have hz : d % (2 * 3^(q-1)) = 0 := by
    rcases Nat.eq_zero_or_pos (d % (2 * 3^(q-1))) with h0 | hpos
    · exact h0
    · exact absurd hlow (my49_full_period q hq _ hpos (Nat.mod_lt _ hLpos))
  rw [hz, Nat.add_zero] at hdm
  refine ⟨d / (2 * 3^(q-1)), ?_⟩
  exact hdm.symm

/-- LABEL: NEW (definitional).  The upper rows of `x_t = 2^t` above the cut `q`: `upper q t = 2^t / 3^q`. -/
def upper (q t : Nat) : Nat := 2^t / 3^q

/-- LABEL: NEW (combines the ×2 carry twin with the division algorithm).  **THE REPLAY RECURRENCE**: with the cut
`3^q`, `2^t = 3^q * upper q t + (2^t % 3^q)`, the upper part replays affinely: `upper q (t+1) = 2 * upper q t + carry2 (2^t) q`. -/
-- LABEL: NEW (combines the ×2 carry twin with the division algorithm)
theorem my49_replay_recurrence (q t : Nat) : upper q (t+1) = 2 * upper q t + carry2 (2^t) q := by
  have hq : 0 < 3^q := Nat.pow_pos (by decide)
  have h1 := Nat.div_add_mod (2^t) (3^q)
  have h2 := Nat.div_add_mod (2 * (2^t % 3^q)) (3^q)
  have hrlt : (2 * (2^t % 3^q)) % 3^q < 3^q := Nat.mod_lt _ hq
  have e1 : 2^t * 2 = 3^q * (2 * (2^t / 3^q)) + 2 * (2^t % 3^q) := by
    calc 2^t * 2 = (3^q * (2^t / 3^q) + 2^t % 3^q) * 2 := by rw [h1]
      _ = 3^q * (2^t / 3^q) * 2 + 2^t % 3^q * 2 := Nat.add_mul _ _ _
      _ = 3^q * ((2^t / 3^q) * 2) + 2^t % 3^q * 2 := by rw [Nat.mul_assoc]
      _ = 3^q * (2 * (2^t / 3^q)) + 2^t % 3^q * 2 := by rw [Nat.mul_comm (2^t / 3^q) 2]
      _ = 3^q * (2 * (2^t / 3^q)) + 2 * (2^t % 3^q) := by rw [Nat.mul_comm (2^t % 3^q) 2]
  have hkey : 2^(t+1) = (2 * (2^t % 3^q)) % 3^q +
      3^q * (2 * (2^t / 3^q) + (2 * (2^t % 3^q)) / 3^q) := by
    calc 2^(t+1) = 2^t * 2 := Nat.pow_succ _ _
      _ = 3^q * (2 * (2^t / 3^q)) + 2 * (2^t % 3^q) := e1
      _ = 3^q * (2 * (2^t / 3^q)) +
          (3^q * ((2 * (2^t % 3^q)) / 3^q) + (2 * (2^t % 3^q)) % 3^q) := by rw [h2] <;> omega
      _ = 3^q * (2 * (2^t / 3^q) + (2 * (2^t % 3^q)) / 3^q) +
          (2 * (2^t % 3^q)) % 3^q := by rw [Nat.mul_add] <;> omega
      _ = (2 * (2^t % 3^q)) % 3^q +
          3^q * (2 * (2^t / 3^q) + (2 * (2^t % 3^q)) / 3^q) := Nat.add_comm _ _
  unfold upper carry2
  rw [hkey, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hrlt, Nat.zero_add]

/-- LABEL: NEW (definitional).  The inverse of two below `3^k`. -/
def inv2 (k : Nat) : Nat := (3^k + 1) / 2

/-- LABEL: NEW (definitional).  The half of `3^k + 1` doubles to `3^k + 1`. -/
-- LABEL: NEW (definitional)
theorem my49_inv2 (k : Nat) : 2 * inv2 k = 3^k + 1 := my49_two_mul_inv k

/-- LABEL: NEW (definitional).  `3^k + 1` is one modulo `3^k`. -/
-- LABEL: NEW (definitional)
theorem my49_pow_add_one_mod (k s : Nat) (hk : 1 ≤ k) : (3^k + 1)^s % 3^k = 1 := by
  have h1 : 1 < 3^k := Nat.one_lt_pow (by omega) (by decide)
  induction s with
  | zero => exact Nat.mod_eq_of_lt h1
  | succ s ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h1,
        Nat.one_mul, Nat.mod_mod]
      exact Nat.mod_eq_of_lt h1

/-- LABEL: NEW (definitional).  Powers of two are invisible to divisibility by powers of three:
`3^k ∣ 2^s * Z` iff `3^k ∣ Z`. -/
-- LABEL: NEW (definitional)
theorem my49_dvd_pow_two_iff (k s Z : Nat) : 3^k ∣ 2^s * Z ↔ 3^k ∣ Z := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst k
    simp only [Nat.pow_zero, Nat.one_dvd]
  · constructor
    · intro h
      have hz : Z % 3^k = (Z * (2 * inv2 k)^s) % 3^k := by
        rw [my49_inv2, Nat.mul_mod, my49_pow_add_one_mod k s hk, Nat.mul_one, Nat.mod_mod]
      have he : Z * (2 * inv2 k)^s = 2^s * Z * (inv2 k)^s := by
        rw [Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_comm Z (2^s), Nat.mul_assoc]
      have hmod : (2^s * Z) % 3^k = 0 := Nat.dvd_iff_mod_eq_zero.1 h
      have hfinal : (2^s * Z * (inv2 k)^s) % 3^k = 0 := by
        rw [Nat.mul_mod, hmod, Nat.zero_mul, Nat.zero_mod]
      refine Nat.dvd_iff_mod_eq_zero.2 ?_
      rw [hz, he, hfinal]
    · intro h
      refine ⟨2^s * (Z / 3^k), ?_⟩
      calc 2^s * Z = 2^s * (3^k * (Z / 3^k)) := by rw [Nat.mul_div_cancel' h]
        _ = 3^k * (2^s * (Z / 3^k)) := by rw [Nat.mul_left_comm]

/-- LABEL: NEW (definitional).  The geometric sum `1 + A + ... + A^(m-1)`. -/
def gp (A : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => A^m + gp A m

/-- LABEL: NEW (definitional).  `A^m - 1 = (A - 1) * (1 + A + ... + A^(m-1))` for `A ≥ 1`. -/
-- LABEL: NEW (definitional)
theorem my49_geom (A : Nat) (hA : 1 ≤ A) : ∀ m, A^(m+1) = 1 + (A - 1) * gp A (m+1) := by
  intro m
  induction m with
  | zero => simp only [gp, Nat.pow_zero, Nat.add_zero, Nat.zero_add, Nat.pow_one]; omega
  | succ m ih =>
      have hpos : 1 ≤ A^(m+1) := Nat.one_le_pow _ _ hA
      show A^((m+1)+1) = 1 + (A - 1) * (A^(m+1) + gp A (m+1))
      rw [Nat.pow_succ]
      have h1 : (A - 1) * (A^(m+1) + gp A (m+1)) = (A - 1) * A^(m+1) + (A - 1) * gp A (m+1) :=
        Nat.mul_add _ _ _
      have h2 : (A - 1) * A^(m+1) = A * A^(m+1) - A^(m+1) := by
        rw [Nat.sub_mul, Nat.one_mul]
      have ih' : (A - 1) * gp A (m+1) = A^(m+1) - 1 := by
        have := ih; omega
      rw [h1, h2, Nat.mul_comm (A) (A^(m+1)), ih']
      have hXA : A^(m+1) ≤ A^(m+1) * A := Nat.le_mul_of_pos_right _ (by omega)
      omega

/-- LABEL: NEW (definitional).  The geometric sum is `m` modulo three when `A ≡ 1 [MOD 3]`. -/
-- LABEL: NEW (definitional)
theorem my49_gp_mod (A m : Nat) (hA : A % 3 = 1) : gp A m % 3 = m % 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show (A^m + gp A m) % 3 = (m+1) % 3
      rw [Nat.add_mod, Nat.pow_mod, hA, Nat.one_pow, ih]
      simp only [Nat.mod_mod, Nat.add_mod, Nat.mod_mod]
      omega

/-- LABEL: NEW (definitional).  The scaled LTE identity with the geometric sum: `4^(3^j * m) - 1 = 3^(j+1) * (...)` for `m ≥ 1`. -/
-- LABEL: NEW (definitional)
theorem my49_geom_apply (j m : Nat) (hm : 1 ≤ m) :
    4^(3^j * m) - 1 = 3^(j+1) * (lteq j * gp (4^(3^j)) m) := by
  have hid := (my49_lteq_identity j).1
  have hA : 1 ≤ 4^(3^j) := Nat.one_le_pow _ _ (by decide)
  have hpow : 4^(3^j * m) = (4^(3^j))^m := Nat.pow_mul _ _ _
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  subst hk
  rw [hpow, my49_geom _ hA k, hid]
  have hA1 : 1 + 3^(j+1) * lteq j - 1 = 3^(j+1) * lteq j := by omega
  rw [hA1, ← Nat.mul_assoc]
  omega

/-- LABEL: NEW (definitional).  The LTE base `1 + 3^(j+1) * lteq j` is one modulo three. -/
-- LABEL: NEW (definitional)
theorem my49_A_mod (j : Nat) : (1 + 3^(j+1) * lteq j) % 3 = 1 := by
  have h : 3^(j+1) % 3 = 0 := by
    rw [Nat.pow_mod, Nat.mod_self, Nat.zero_pow (by omega : 0 < j+1), Nat.zero_mod]
  rw [Nat.add_mod, Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]

/-- LABEL: NEW (the scaled LTE law; combines the repository's LTE identity with the geometric sum). -/
-- LABEL: NEW (the scaled LTE law; combines the repository's LTE identity with the geometric sum)
theorem my49_lte_scaled (q : Nat) (hq : 1 ≤ q) : ∀ n m, (3^(q+n) ∣ 4^(3^(q-1) * m) - 1) ↔ 3^n ∣ m := by
  intro n
  induction n with
  | zero =>
      intro m
      refine ⟨fun _ => ⟨m, by rw [Nat.pow_zero, Nat.one_mul]⟩, fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, Nat.mul_zero, Nat.pow_zero, Nat.sub_self]; exact Nat.dvd_zero _
      · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [hk, my49_geom_apply (q-1) (k+1) (by omega), show q-1+1 = q by omega, Nat.add_zero]
        exact ⟨_, rfl⟩
  | succ n ih =>
      intro m
      have hid := (my49_lteq_identity (q+n-1)).1
      have key : ∀ m', 1 ≤ m' →
          4^(3^(q-1) * (3^n * m')) - 1 = 3^(q+n) * (lteq (q+n-1) * gp (1 + 3^(q+n) * lteq (q+n-1)) m') := by
        intro m' hm'
        have hexp : 3^(q-1) * (3^n * m') = 3^(q+n-1) * m' := by
          have h : 3^(q-1) * 3^n = 3^(q+n-1) := by
            rw [← Nat.pow_add]
            congr 1
            omega
          calc 3^(q-1) * (3^n * m') = (3^(q-1) * 3^n) * m' := by rw [Nat.mul_assoc]
            _ = 3^(q+n-1) * m' := by rw [h]
        rw [hexp, my49_geom_apply _ _ hm', hid, show q+n-1+1 = q+n by omega]
      constructor
      · intro hdvd
        by_cases hn : 3^n ∣ m
        · obtain ⟨m', hm⟩ := hn
          by_cases hm'0 : m' = 0
          · rw [hm, hm'0, Nat.mul_zero]; exact Nat.dvd_zero _
          · have hm' : 1 ≤ m' := by omega
            have hkey := key m' hm'
            rw [hm, hkey] at hdvd
            -- hdvd : 3^(q+n+1) ∣ 3^(q+n) * (γ' * gp A' m')
            have hcancel : 3 ∣ lteq (q+n-1) * gp (1 + 3^(q+n) * lteq (q+n-1)) m' := by
              refine Nat.dvd_of_mul_dvd_mul_left (k := 3^(q+n)) (Nat.pow_pos (by decide : 0 < 3)) ?_
              have hdvd' : 3^(q+n) * 3 ∣ 3^(q+n) * (lteq (q+n-1) * gp (1 + 3^(q+n) * lteq (q+n-1)) m') := by
                rw [← my49_pow_succ_three (q+n)]
                exact hdvd
              exact hdvd'
            have hg : lteq (q+n-1) % 3 = 1 := (my49_lteq_identity (q+n-1)).2
            have hgp : gp (1 + 3^(q+n) * lteq (q+n-1)) m' % 3 = 0 := by
              have h0 := Nat.dvd_iff_mod_eq_zero.1 hcancel
              rw [Nat.mul_mod, hg, Nat.one_mul, Nat.mod_mod] at h0
              exact h0
            have hA := my49_A_mod (q+n-1)
            rw [show q+n-1+1 = q+n by omega] at hA
            have hm'mod : m' % 3 = 0 := by
              rw [← my49_gp_mod _ _ hA, hgp]
            refine ⟨m' / 3, ?_⟩
            rw [hm]
            calc 3^n * m' = 3^n * (3 * (m' / 3)) := by
                    rw [Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.2 hm'mod)]
              _ = 3^(n+1) * (m' / 3) := by
                  rw [my49_pow_succ_three n, ← Nat.mul_assoc]
        · have hlow : ¬ (3^(q+n) ∣ 4^(3^(q-1) * m) - 1) := fun h => hn ((ih m).1 h)
          exact absurd (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : q+n ≤ q+n+1)) hdvd) hlow
      · intro hm
        obtain ⟨m', hm'⟩ := hm
        by_cases hm'0 : m' = 0
        · rw [hm', hm'0, Nat.mul_zero]; exact Nat.dvd_zero _
        · have hm'1 : 1 ≤ m' := by omega
          have hm'' : 3^(n+1) * m' = 3^n * (3 * m') := by
            rw [my49_pow_succ_three n, ← Nat.mul_assoc]
          rw [hm', hm'', key (3 * m') (by omega)]
          have hA := my49_A_mod (q+n-1)
          rw [show q+n-1+1 = q+n by omega] at hA
          have hgp : gp (1 + 3^(q+n) * lteq (q+n-1)) (3 * m') % 3 = 0 := by
            rw [my49_gp_mod _ _ hA]
            exact Nat.mul_mod_right 3 m'
          have hd : 3 ∣ gp (1 + 3^(q+n) * lteq (q+n-1)) (3 * m') := Nat.dvd_iff_mod_eq_zero.2 hgp
          obtain ⟨g, hg⟩ := hd
          rw [show q + (n+1) = (q+n)+1 by omega, my49_pow_succ_three (q+n), hg]
          exact ⟨_, by rw [Nat.mul_left_comm (lteq (q+n-1)) 3 g, Nat.mul_assoc]⟩

/-- LABEL: NEW (THE REPLAY VALUATION LAW; combines the period law, the ×2 carry twin's division chart, the
invisibility of powers of two and the scaled LTE law).  At a common phase `φ`, in period indices `h`, `j` with
`j ≤ h`: `3^n` divides the difference of the upper parts `upper q (φ + h * L) - upper q (φ + j * L)` exactly when
`3^n` divides `h - j` — i.e. `v₃(U_h - U_j) = v₃(h - j)`. -/
-- LABEL: NEW (THE REPLAY VALUATION LAW; combines the period law, the ×2 carry twin's division chart, the isibility of powers of two and the scaled LTE law)
theorem my49_replay_valuation (q φ j h n : Nat) (hq : 1 ≤ q) (hj : j ≤ h) :
    3^n ∣ upper q (φ + h * (2 * 3^(q-1))) - upper q (φ + j * (2 * 3^(q-1))) ↔ 3^n ∣ h - j := by
  have hqpos : 0 < 3^q := Nat.pow_pos (by decide)
  have ha := Nat.div_add_mod (2^(φ + h * (2 * 3^(q-1)))) (3^q)
  have hb := Nat.div_add_mod (2^(φ + j * (2 * 3^(q-1)))) (3^q)
  have hres : 2^(φ + h * (2 * 3^(q-1))) % 3^q = 2^(φ + j * (2 * 3^(q-1))) % 3^q := by
    rw [my49_period_mul q hq h φ, my49_period_mul q hq j φ]
  have hmul : j * (2 * 3^(q-1)) ≤ h * (2 * 3^(q-1)) := Nat.mul_le_mul_right _ hj
  have hle : 2^(φ + j * (2 * 3^(q-1))) ≤ 2^(φ + h * (2 * 3^(q-1))) := by
    have hle0 : φ + j * (2 * 3^(q-1)) ≤ φ + h * (2 * 3^(q-1)) := by omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hle0
  -- a - b = 3^q * (U_h - U_j)
  have hstep1 : 2^(φ + h * (2 * 3^(q-1))) - 2^(φ + j * (2 * 3^(q-1))) =
      3^q * (upper q (φ + h * (2 * 3^(q-1))) - upper q (φ + j * (2 * 3^(q-1)))) := by
    have hle' : 3^q * (2^(φ + j * (2 * 3^(q-1))) / 3^q) + 2^(φ + j * (2 * 3^(q-1))) % 3^q ≤
        3^q * (2^(φ + h * (2 * 3^(q-1))) / 3^q) + 2^(φ + h * (2 * 3^(q-1))) % 3^q := by
      calc 3^q * (2^(φ + j * (2 * 3^(q-1))) / 3^q) + 2^(φ + j * (2 * 3^(q-1))) % 3^q = 2^(φ + j * (2 * 3^(q-1))) := hb
        _ ≤ 2^(φ + h * (2 * 3^(q-1))) := hle
        _ = 3^q * (2^(φ + h * (2 * 3^(q-1))) / 3^q) + 2^(φ + h * (2 * 3^(q-1))) % 3^q := ha.symm
    unfold upper
    calc 2^(φ + h * (2 * 3^(q-1))) - 2^(φ + j * (2 * 3^(q-1)))
        = (3^q * (2^(φ + h * (2 * 3^(q-1))) / 3^q) + 2^(φ + h * (2 * 3^(q-1))) % 3^q) -
          (3^q * (2^(φ + j * (2 * 3^(q-1))) / 3^q) + 2^(φ + j * (2 * 3^(q-1))) % 3^q) := by
            rw [ha, hb]
      _ = (3^q * (2^(φ + h * (2 * 3^(q-1))) / 3^q) - 3^q * (2^(φ + j * (2 * 3^(q-1))) / 3^q)) +
          (2^(φ + h * (2 * 3^(q-1))) % 3^q - 2^(φ + j * (2 * 3^(q-1))) % 3^q) := by omega
      _ = 3^q * (2^(φ + h * (2 * 3^(q-1))) / 3^q - 2^(φ + j * (2 * 3^(q-1))) / 3^q) +
          (2^(φ + h * (2 * 3^(q-1))) % 3^q - 2^(φ + j * (2 * 3^(q-1))) % 3^q) := by rw [Nat.mul_sub]
      _ = 3^q * (2^(φ + h * (2 * 3^(q-1))) / 3^q - 2^(φ + j * (2 * 3^(q-1))) / 3^q) := by
            rw [hres, Nat.sub_self, Nat.add_zero]
  -- a - b = b * (2^((h-j) * L) - 1)
  have hexp : h * (2 * 3^(q-1)) = j * (2 * 3^(q-1)) + (h - j) * (2 * 3^(q-1)) := by
    have e : j + (h - j) = h := by omega
    rw [← Nat.add_mul, e]
  have hstep2 : 2^(φ + h * (2 * 3^(q-1))) - 2^(φ + j * (2 * 3^(q-1))) =
      2^(φ + j * (2 * 3^(q-1))) * (2^((h - j) * (2 * 3^(q-1))) - 1) := by
    have ha' : 2^(φ + h * (2 * 3^(q-1))) = 2^(φ + j * (2 * 3^(q-1))) * 2^((h - j) * (2 * 3^(q-1))) := by
      rw [show φ + h * (2 * 3^(q-1)) = (φ + j * (2 * 3^(q-1))) + (h - j) * (2 * 3^(q-1)) by omega,
        Nat.pow_add]
    rw [ha', Nat.mul_sub]
    have h1 : 1 ≤ 2^((h - j) * (2 * 3^(q-1))) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2^(φ + j * (2 * 3^(q-1))) * 1 ≤
        2^(φ + j * (2 * 3^(q-1))) * 2^((h - j) * (2 * 3^(q-1))) := Nat.mul_le_mul_left _ h1
    simp only [Nat.mul_one] at h2
    omega
  have hstep3 : 2^((h - j) * (2 * 3^(q-1))) = 4^(3^(q-1) * (h - j)) := by
    have e1 : (h - j) * (2 * 3^(q-1)) = 2 * (3^(q-1) * (h - j)) := by
      rw [Nat.mul_left_comm (h - j) 2 (3^(q-1)), Nat.mul_comm (h - j) (3^(q-1))]
    rw [e1, Nat.pow_mul, show (2:Nat)^2 = 4 by decide]
  have e1 : (3^n ∣ upper q (φ + h * (2 * 3^(q-1))) - upper q (φ + j * (2 * 3^(q-1)))) ↔
      (3^(q+n) ∣ 2^(φ + h * (2 * 3^(q-1))) - 2^(φ + j * (2 * 3^(q-1)))) := by
    rw [hstep1]
    constructor
    · intro hd
      obtain ⟨k, hk⟩ := hd
      refine ⟨k, ?_⟩
      rw [hk, Nat.pow_add, Nat.mul_assoc]
    · intro hdvd
      have hdvd' : 3^q * 3^n ∣ 3^q * (upper q (φ + h * (2 * 3^(q-1))) - upper q (φ + j * (2 * 3^(q-1)))) := by
        rw [← Nat.pow_add]
        exact hdvd
      exact Nat.dvd_of_mul_dvd_mul_left hqpos hdvd'
  have e2 : (3^(q+n) ∣ 2^(φ + h * (2 * 3^(q-1))) - 2^(φ + j * (2 * 3^(q-1)))) ↔
      (3^(q+n) ∣ 2^((h - j) * (2 * 3^(q-1))) - 1) := by
    rw [hstep2]
    exact my49_dvd_pow_two_iff _ _ _
  rw [e1, e2, hstep3]
  exact my49_lte_scaled q hq n (h - j)

/-! ## 7. The physical packet law (Boss's move 27): a life survives `h` more edges exactly while `2^h * δ < 3^r` -/

/-- LABEL: NEW (definitional).  Rows of `x / 3^a` are the rows of `x` shifted up by `a`. -/
-- LABEL: NEW (definitional)
theorem my49_digit3_div_shift (x a i : Nat) : digit3 (x / 3^a) i = digit3 x (a + i) := by
  unfold digit3
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- LABEL: NEW (definitional).  A number whose rows `0..k` are all two is `3^(k+1) - 1` below `3^(k+1)`. -/
-- LABEL: NEW (definitional)
theorem my49_all_twos (U : Nat) : ∀ k, (∀ i, i ≤ k → digit3 U i = 2) → U % 3^(k+1) = 3^(k+1) - 1 := by
  intro k
  induction k with
  | zero =>
      intro h
      have h0 := h 0 (by omega)
      unfold digit3 at h0
      rw [Nat.pow_zero, Nat.div_one] at h0
      rw [Nat.zero_add, Nat.pow_one]
      omega
  | succ k ih =>
      intro h
      have hprev := ih (fun i hi => h i (by omega))
      have hcur : digit3 U (k+1) = 2 := h (k+1) (by omega)
      unfold digit3 at hcur
      have hsplit : U % (3^(k+1) * 3) = U % 3^(k+1) + 3^(k+1) * (U / 3^(k+1) % 3) := by rw [Nat.mod_mul]
      have hpow : 3^(k+1) * 3 = 3^(k+2) := by
        rw [← my49_pow_succ_three]
      have hpos : 0 < 3^(k+1) := Nat.pow_pos (by decide)
      rw [← hpow, hsplit, hprev, hcur] <;> omega

/-- LABEL: NEW (definitional).  The deficit of the rows below `a`: `defc x a = 3^a - (x % 3^a)`, so `1 ≤ defc x a ≤ 3^a`. -/
def defc (x a : Nat) : Nat := 3^a - x % 3^a

/-- LABEL: NEW (definitional).  The deficit is between one and `3^a`. -/
-- LABEL: NEW (definitional)
theorem my49_defc_bounds (x a : Nat) : 1 ≤ defc x a ∧ defc x a ≤ 3^a := by
  unfold defc
  have hlt : x % 3^a < 3^a := Nat.mod_lt _ (Nat.pow_pos (by decide))
  omega

/-- LABEL: NEW (the packet chart).  If rows `a..b` of `x` are a packet of twos then, with `W = x / 3^a + 1`, the
number `W` is a multiple of `3^(b+1-a)`, and for every packet row `r` and every `h` the `h`-fold doubling of `x`
splits as `2^h * x = 3^r * A - 2^h * δ` with `A` a positive multiple of three and `δ = defc x a`. -/
-- LABEL: NEW (the packet chart)
theorem my49_packet_chart (x a b h : Nat) (hab : a ≤ b) (hpb : ∀ r, a ≤ r → r ≤ b → digit3 x r = 2)
    (r : Nat) (_hra : a ≤ r) (hrb : r ≤ b) :
    ∃ A, 0 < A ∧ A % 3 = 0 ∧ 2^h * x = 3^r * A - 2^h * defc x a := by
  have hpos : 0 < 3^a := Nat.pow_pos (by decide)
  -- W = x / 3^a + 1 is a multiple of 3^(b+1-a)
  have hall : ∀ i, i ≤ b - a → digit3 (x / 3^a) i = 2 := by
    intro i hi
    rw [my49_digit3_div_shift]
    exact hpb (a + i) (by omega) (by omega)
  have hmod := my49_all_twos (x / 3^a) (b - a) hall
  have hdvd : 3^(b+1-a) ∣ x / 3^a + 1 := by
    refine Nat.dvd_iff_mod_eq_zero.2 ?_
    have hpow : 3^(b - a + 1) = 3^(b+1-a) := by congr 1; omega
    have hpos' : 0 < 3^(b - a + 1) := Nat.pow_pos (by decide)
    rw [← hpow, Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < 3^(b - a + 1)),
      Nat.sub_add_cancel (by omega : 1 ≤ 3^(b - a + 1)), Nat.mod_self]
  obtain ⟨W', hW⟩ := hdvd
  -- 2^h * x = 3^r * (3^(b+1-r) * (2^h * W')) - 2^h * defc x a
  have hRlt : x % 3^a < 3^a := Nat.mod_lt _ hpos
  have hx : x = 3^a * (x / 3^a + 1) - defc x a := by
    have hd := Nat.div_add_mod x (3^a)
    unfold defc
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hkey : 3^a * (x / 3^a + 1) = 3^(b+1) * W' := by
    have hpowab : a + (b+1-a) = b+1 := by omega
    rw [hW, ← Nat.mul_assoc, ← Nat.pow_add, hpowab]
  refine ⟨3^(b+1-r) * (2^h * W'), ?_, ?_, ?_⟩
  · have hW' : 0 < W' := by
      have this : 0 < 3^(b+1-a) * W' := by
        have h0 : 0 < x / 3^a + 1 := Nat.succ_pos _
        rw [hW] at h0
        exact h0
      rcases Nat.eq_zero_or_pos W' with h0 | hp
      · rw [h0, Nat.mul_zero] at this
        omega
      · exact hp
    have h2 : 0 < 2^h := Nat.pow_pos (by decide)
    have h3 : 0 < 3^(b+1-r) := Nat.pow_pos (by decide)
    show 0 < 3^(b+1-r) * (2^h * W')
    exact Nat.mul_pos h3 (Nat.mul_pos h2 hW')
  · have h3mod : 3^(b+1-r) % 3 = 0 := by
      rw [Nat.pow_mod, Nat.mod_self, Nat.zero_pow (by omega : 0 < b+1-r), Nat.zero_mod]
    rw [Nat.mul_mod, h3mod, Nat.zero_mul, Nat.zero_mod]
  · -- the split
    have e2 : 3^(b+1) = 3^r * 3^(b+1-r) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc 2^h * x = 2^h * (3^a * (x / 3^a + 1)) - 2^h * defc x a := by
          conv => lhs; rw [hx, Nat.mul_sub]
      _ = 2^h * (3^(b+1) * W') - 2^h * defc x a := by rw [hkey]
      _ = 3^(b+1) * (2^h * W') - 2^h * defc x a := by rw [Nat.mul_left_comm]
      _ = (3^r * 3^(b+1-r)) * (2^h * W') - 2^h * defc x a := by rw [e2]
      _ = 3^r * (3^(b+1-r) * (2^h * W')) - 2^h * defc x a := by rw [Nat.mul_assoc]

/-- LABEL: NEW (closed numerals).  Residues of `A - 1` and `A - 2` for a multiple `A ≥ 3` of three. -/
-- LABEL: NEW (closed numerals)
theorem my49_multiple_of_three_residues (A : Nat) (hA3 : A % 3 = 0) (hA : 3 ≤ A) : (A - 1) % 3 = 2 ∧ (A - 2) % 3 = 1 := by
  have hd : 3 ∣ A := Nat.dvd_iff_mod_eq_zero.2 hA3
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := by
    rw [hk] at hA
    omega
  have e1 : A - 1 = 3 * (k - 1) + 2 := by rw [hk, Nat.mul_sub, Nat.mul_one]; omega
  have e2 : A - 2 = 3 * (k - 1) + 1 := by rw [hk, Nat.mul_sub, Nat.mul_one]; omega
  have h1 : (3 * (k - 1) + 2) % 3 = 2 := by rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  have h2 : (3 * (k - 1) + 1) % 3 = 1 := by rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [e1, h1, e2, h2]
  decide

/-- LABEL: NEW (the exact packet digit).  At a packet row `r`, the digit of the `h`-fold doubling of `x` is two
when `2^h * δ ≤ 3^r`, and it is one when `3^r < 2^h * δ ≤ 2 * 3^r`. -/
-- LABEL: NEW (the exact packet digit)
theorem my49_packet_digit (x a b h : Nat) (hab : a ≤ b) (hpb : ∀ r, a ≤ r → r ≤ b → digit3 x r = 2)
    (r : Nat) (hra : a ≤ r) (hrb : r ≤ b) :
    (2^h * defc x a ≤ 3^r → digit3 (2^h * x) r = 2) ∧
      (3^r < 2^h * defc x a ∧ 2^h * defc x a ≤ 2 * 3^r → digit3 (2^h * x) r ≠ 2) := by
  obtain ⟨A, hApos, hA3, hsplit⟩ := my49_packet_chart x a b h hab hpb r hra hrb
  have hpos : 0 < 3^r := Nat.pow_pos (by decide)
  have hA3' : 3 ≤ A := by
    obtain ⟨k, hk⟩ := Nat.dvd_iff_mod_eq_zero.2 hA3
    rcases Nat.eq_zero_or_pos k with h0 | hk0
    · rw [hk, h0, Nat.mul_zero] at hApos
      omega
    · omega
  obtain ⟨hres1, hres2⟩ := my49_multiple_of_three_residues A hA3 hA3'
  have hδ := my49_defc_bounds x a
  have h2h : 0 < 2^h := Nat.pow_pos (by decide)
  have hmpos : 0 < 2^h * defc x a := Nat.mul_pos h2h hδ.1
  constructor
  · intro hle
    have hdiv : 3^r * A - 2^h * defc x a = (3^r - 2^h * defc x a) + 3^r * (A - 1) := by
      have h1 : 3^r * (A - 1) = 3^r * A - 3^r := by rw [Nat.mul_sub, Nat.mul_one]
      have hX : 3^r ≤ 3^r * A := Nat.le_mul_of_pos_right (3^r) hApos
      have h2 : 2^h * defc x a ≤ 3^r * A := by omega
      omega
    unfold digit3
    rw [hsplit, hdiv, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add] <;>
      exact hres1
  · intro ⟨hgt, hle⟩ hcon
    have hdiv : 3^r * A - 2^h * defc x a = (2 * 3^r - 2^h * defc x a) + 3^r * (A - 2) := by
      have h1 : 3^r * (A - 2) = 3^r * A - 2 * 3^r := by
        rw [Nat.mul_sub]
        have h : 3^r * 2 = 2 * 3^r := Nat.mul_comm _ _
        rw [h]
      have hX : 2 * 3^r ≤ 3^r * A := by
        have h3 : 3^r * 3 ≤ 3^r * A := Nat.mul_le_mul_left _ hA3'
        rw [Nat.mul_comm]
        omega
      have h2 : 2^h * defc x a ≤ 3^r * A := by omega
      omega
    unfold digit3 at hcon
    rw [hsplit, hdiv] at hcon
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add] at hcon <;>
      omega

/-- LABEL: NEW (THE PHYSICAL PACKET LAW, exact form; combines the packet chart with the ×2 bridge digits).  Let a
packet of contiguous twos occupy rows `a..b` of `x` and let `δ = defc x a` be the deficit of the rows below it.
At a packet row `r`, the life (the two) survives `h` more doublings — the digit at row `r` is two at times
`0..h` — exactly while `2^h * δ ≤ 3^r`. -/
-- LABEL: NEW (THE PHYSICAL PACKET LAW, exact form; combines the packet chart with the ×2 bridge digits)
theorem my49_packet_survival (x a b : Nat) (hab : a ≤ b) (hpb : ∀ r, a ≤ r → r ≤ b → digit3 x r = 2)
    (r : Nat) (hra : a ≤ r) (hrb : r ≤ b) :
    ∀ h, (∀ h', h' ≤ h → digit3 (2^h' * x) r = 2) ↔ 2^h * defc x a ≤ 3^r := by
  have key : ∀ h, 3^r < 2^h * defc x a → ¬ (∀ h', h' ≤ h → digit3 (2^h' * x) r = 2) := by
    intro h
    induction h with
    | zero =>
        intro hgt
        have hb := my49_defc_bounds x a
        have hle : 3^a ≤ 3^r := Nat.pow_le_pow_right (by decide : 0 < 3) hra
        omega
    | succ h ih =>
        intro hgt halive
        by_cases hc : 3^r < 2^h * defc x a
        · exact ih hc (fun h' hh' => halive h' (by omega))
        · have h1 : 2^(h+1) * defc x a = 2 * (2^h * defc x a) := by
            calc 2^(h+1) * defc x a = 2^h * 2 * defc x a := by rw [Nat.pow_succ]
              _ = 2^h * (2 * defc x a) := Nat.mul_assoc _ _ _
              _ = 2 * (2^h * defc x a) := Nat.mul_left_comm _ _ _
          have hle : 2^(h+1) * defc x a ≤ 2 * 3^r := by omega
          exact (my49_packet_digit x a b (h+1) hab hpb r hra hrb).2 ⟨hgt, hle⟩ (halive (h+1) (by omega))
  intro h
  constructor
  · intro halive
    rcases Nat.lt_or_ge (3^r) (2^h * defc x a) with hgt | hle
    · exact absurd halive (key h hgt)
    · exact hle
  · intro hle h' hh'
    have hpow : 2^h' ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) hh'
    have hle' : 2^h' * defc x a ≤ 3^r := by
      have := Nat.mul_le_mul_right (defc x a) hpow
      omega
    exact (my49_packet_digit x a b h' hab hpb r hra hrb).1 hle'

/-- LABEL: NEW (Boss's strict form).  When `x` is coprime to three and `r ≥ 1`, the survival condition is the strict
one `2^h * δ < 3^r` (the trivial zero-edge row-zero case is separate). -/
-- LABEL: NEW (Boss's strict form)
theorem my49_packet_survival_strict (x a b : Nat) (hab : a ≤ b) (hpb : ∀ r, a ≤ r → r ≤ b → digit3 x r = 2)
    (hx : x % 3 ≠ 0) (r : Nat) (hra : a ≤ r) (hrb : r ≤ b) (hr1 : 1 ≤ r) :
    ∀ h, (∀ h', h' ≤ h → digit3 (2^h' * x) r = 2) ↔ 2^h * defc x a < 3^r := by
  have hδlt : defc x a < 3^r := by
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · subst ha0
      unfold defc
      rw [Nat.pow_zero, Nat.mod_one, Nat.sub_zero]
      have h1 : 1 < 3^r := Nat.one_lt_pow (by omega) (by decide)
      omega
    · have hd : 3 ∣ 3^a := Nat.pow_dvd_pow 3 hapos
      have h := Nat.mod_mod_of_dvd x hd
      have hne : x % 3^a ≠ 0 := by
        intro hc
        rw [hc, Nat.zero_mod] at h
        exact hx h.symm
      unfold defc
      have hlt : x % 3^a < 3^a := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hle : 3^a ≤ 3^r := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
  intro h
  constructor
  · intro halive
    have hle := (my49_packet_survival x a b hab hpb r hra hrb h).1 halive
    by_cases heq : 2^h * defc x a = 3^r
    · exfalso
      rcases Nat.eq_zero_or_pos h with h0 | hpos
      · rw [h0, Nat.pow_zero, Nat.one_mul] at heq
        have hle' : 3^a ≤ 3^r := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
        omega
      · have hodd := my49_three_pow_odd r
        rw [← heq, Nat.mul_mod, Nat.pow_mod] at hodd
        have h2 : (2 % 2)^h = 0 := by
          rw [Nat.mod_self]
          exact Nat.zero_pow hpos
        rw [h2, Nat.zero_mul, Nat.zero_mod] at hodd
        omega
    · exact Nat.lt_of_le_of_ne hle heq
  · intro hlt
    exact (my49_packet_survival x a b hab hpb r hra hrb h).2 (Nat.le_of_lt hlt)

/-- LABEL: NEW (the peeling law).  The original packet peels bottom-first at no more than one row per doubling:
if row `r` of the packet is alive at time `h`, then row `r + 1` is alive at time `h + 1`. -/
-- LABEL: NEW (the peeling law)
theorem my49_packet_peeling (x a b : Nat) (hab : a ≤ b) (hpb : ∀ r, a ≤ r → r ≤ b → digit3 x r = 2)
    (r : Nat) (hra : a ≤ r) (hrb1 : r + 1 ≤ b) (h : Nat)
    (halive : ∀ h', h' ≤ h → digit3 (2^h' * x) r = 2) :
    ∀ h', h' ≤ h + 1 → digit3 (2^h' * x) (r + 1) = 2 := by
  have hle := (my49_packet_survival x a b hab hpb r hra (by omega) h).1 halive
  exact (my49_packet_survival x a b hab hpb (r+1) (by omega) hrb1 (h+1)).2 (by
    have h1 : 2^(h+1) * defc x a = 2 * (2^h * defc x a) := by
      calc 2^(h+1) * defc x a = 2^h * 2 * defc x a := by rw [Nat.pow_succ]
        _ = 2^h * (2 * defc x a) := Nat.mul_assoc _ _ _
        _ = 2 * (2^h * defc x a) := Nat.mul_left_comm _ _ _
    rw [h1, Nat.pow_succ]
    omega)

/-! ## 8. The terminal state is `(offset, multiplier, 0)`, not a terminal NULL state (Boss's move 46) -/

/-- LABEL: RESTATEMENT of `gst_residual_null_branch_reductionS` (ErdosTernary2.lean L10419) in coordinates.  The
residual NULL step lands in a seed-zero trace on `offset + multiplier * tail` with offset `(z + A) / 3`, multiplier
`A = 4^(3^s)` and tail `Hnext`; the natural origin strictly decreases and the U-jump of the consumed row is zero. -/
-- LABEL: RESTATEMENT of `gst_residual_null_branch_reductionS` (ErdosTernary2.lean L10419) in coordinates
theorem my49_null_landing_coordinates (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hn1 : n % 3 = 1)
    (hBad : GSTOmegaInfiniteBadTrace s 1 n) :
    ∃ offset multiplier tail,
      offset = (gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 ∧
      multiplier = GSTCanonicalBlockS s ∧
      tail = GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s+1) (n / 3) ∧
      GSTSeededBadTraceS 0 (offset + multiplier * tail) ∧
      n / 3 < n ∧ gstHandwrittenUJumpS 1 0 = 0 := by
  obtain ⟨hlt, htrace, hjump⟩ := gst_residual_null_branch_reductionS s n hs hn hn1 hBad
  refine ⟨(gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3, GSTCanonicalBlockS s,
    GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s+1) (n / 3), rfl, rfl, rfl,
    htrace, hlt, hjump⟩

/-- LABEL: NEW (THE TERMINAL-STATE LAW; combines PZ's `op114_pz_seed_one_word_descent` and
`op114_pz_null_step_terminal_bound_equivalent`, the repository's seeded regeneration
`gst_seeded_bad_trace_regenerates_tailS` / `gst_child_seed_after_regenerationS`, and QW4's
`op114_qw4_origin_not_closed_k_one`).  **The NULL step lands in the state `(offset, multiplier, 0)` — the offset
`X / 3`, the multiplier retained (the coefficient `24` of the terminal bound is unchanged), the seed `0` — and that
landing state is a carrier, not a terminal NULL state.**  For a word `X ≡ 0 [MOD 3]` carrying a seed-one bad trace:
the step lands in a seed-zero trace on `X / 3` with U-jump zero; the terminal bound is the same inequality before
and after the step; the landing trace regenerates once more with the next seed `gstStepCarryS 0 ((X / 3) % 3)` on
`X / 9`; and the `k = 1` origin of the landing is never closed, so the landing is not a terminal (closed) origin. -/
-- LABEL: NEW (THE TERMINAL-STATE LAW; combines PZ's `op114_pz_seed_one_word_descent` and 114_pz_null_step_terminal_bound_equivalent`, the repository's seeded regeneration t_seeded_bad_trace_regenerates_tailS` / `gst_child_seed_after_regenerationS`, and QW4's 114_qw4_origin_not_closed_k_one`)
theorem my49_terminal_state_law (X K : Nat) (hX : X % 3 = 0) (hpos : 0 < X) (hK : 1 ≤ K)
    (hbad : GSTSeededBadTraceS 1 X) :
    X / 3 < X ∧ GSTSeededBadTraceS 0 (X / 3) ∧ gstHandwrittenUJumpS 1 0 = 0 ∧
      ((24 * X + 15 ≤ 5 * 3^K) ↔ (24 * (X / 3) + 5 ≤ 5 * 3^(K-1))) ∧
      GSTSeededBadTraceS (gstStepCarryS 0 ((X / 3) % 3)) (X / 9) ∧
      (∀ s, ¬ GSTOriginClosed s 1 ((X / 3) % 3)) := by
  obtain ⟨hlt, hland, hjump⟩ := op114_pz_seed_one_word_descent X hX hpos hbad
  rw [hX] at hjump
  refine ⟨hlt, hland, hjump, op114_pz_null_step_terminal_bound_equivalent X K hX hK, ?_, ?_⟩
  · have hreg := gst_seeded_bad_trace_regenerates_tailS 0 (X / 3) hland
    rw [gst_child_seed_after_regenerationS 0 (X / 3), Nat.div_div_eq_div_mul,
      show (3:Nat) * 3 = 9 by decide] at hreg
    exact hreg
  · intro s
    exact op114_qw4_origin_not_closed_k_one s (X / 3)

/-- LABEL: NEW (the exact correction of "every NULL row is U-neutral"; combines the repository's regeneration with
its signed jump table `gst_handwritten_u_jump_tableS`).  Only the seed-one NULL step is U-neutral: a second NULL row
is consumed from seed zero through the cell `(0, 0)`, whose U-jump is `+10`, not zero.  The chain of NULL rows is
therefore not a chain of U-neutral steps; the terminal-state law above is exactly one step. -/
-- LABEL: NEW (the exact correction of "every NULL row is U-neutral"; combines the repository's regeneration with  signed jump table `gst_handwritten_u_jump_tableS`)
theorem my49_second_null_row_not_neutral (X : Nat) (hX9 : X % 9 = 0) (hpos : 0 < X)
    (hbad : GSTSeededBadTraceS 1 X) :
    GSTSeededBadTraceS 0 (X / 9) ∧ gstHandwrittenUJumpS 0 0 = 10 := by
  have hd : 9 ∣ X := Nat.dvd_iff_mod_eq_zero.2 hX9
  obtain ⟨t, ht⟩ := hd
  have hdiv3 : 9 * t / 3 = 3 * t := by
    rw [show (9:Nat) = 3 * 3 by decide, Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ (by decide)
  have hdiv9 : 3 * t / 3 = t := Nat.mul_div_cancel_left _ (by decide)
  have hX3 : X % 3 = 0 := by
    rw [ht, Nat.mul_mod, show (9:Nat) % 3 = 0 by decide, Nat.zero_mul, Nat.zero_mod]
  obtain ⟨_, hland, _⟩ := op114_pz_seed_one_word_descent X hX3 hpos hbad
  have hreg := gst_seeded_bad_trace_regenerates_tailS 0 (X / 3) hland
  rw [gst_child_seed_after_regenerationS 0 (X / 3), ht, hdiv3, Nat.mul_mod, Nat.mod_self, Nat.zero_mul,
    Nat.zero_mod, hdiv9] at hreg
  refine ⟨?_, gst_handwritten_u_jump_tableS.1⟩
  rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
  exact hreg

/-! ## 8. S5's worldtrace tail through the scaled LTE law: the tail has the valuation of its index -/

/-- LABEL: NEW (definitional, induction).  Seven is coprime to three: `3^n` divides `7 * H` exactly when it
divides `H`. -/
-- LABEL: NEW (definitional, induction)
theorem my49_seven_coprime : ∀ n (H : Nat), (3 ^ n ∣ 7 * H ↔ 3 ^ n ∣ H) := by
  intro n
  induction n with
  | zero =>
      intro H
      exact ⟨fun _ => ⟨H, (Nat.one_mul H).symm⟩, fun _ => ⟨7 * H, (Nat.one_mul (7 * H)).symm⟩⟩
  | succ n ih =>
    intro H
    constructor
    · intro h
      have h31 : 3 ∣ 3 ^ (n + 1) := by
        rw [← Nat.pow_one 3]
        exact Nat.pow_dvd_pow 3 (by omega)
      have h3 : 3 ∣ 7 * H := Nat.dvd_trans h31 h
      have hm : 7 * H % 3 = 0 := Nat.dvd_iff_mod_eq_zero.1 h3
      have hH : H % 3 = 0 := by
        rw [Nat.mul_mod] at hm
        have h7 : 7 % 3 = 1 := by decide
        rw [h7, Nat.one_mul] at hm
        have hlt : H % 3 < 3 := Nat.mod_lt _ (by decide)
        rw [Nat.mod_eq_of_lt hlt] at hm
        exact hm
      obtain ⟨H', hH'⟩ := Nat.dvd_iff_mod_eq_zero.2 hH
      have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ']
      have e : 3 * (7 * H') = 7 * H := by rw [hH', Nat.mul_left_comm]
      have h' : 3 * 3 ^ n ∣ 3 * (7 * H') := by
        rw [← hpow, e]
        exact h
      have h'' : 3 ^ n ∣ 7 * H' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h'
      obtain ⟨k, hk⟩ := ih H' |>.1 h''
      exact ⟨k, by rw [hH', hpow, hk, Nat.mul_assoc]⟩
    · intro h
      obtain ⟨k, hk⟩ := h
      exact ⟨7 * k, by rw [hk, Nat.mul_left_comm]⟩

/-- LABEL: NEW (definitional).  Cancelling a factor nine: `3^(2+n)` divides `9 * K` exactly when `3^n`
divides `K`. -/
-- LABEL: NEW (definitional)
theorem my49_cancel_nine (n K : Nat) : (3 ^ (2 + n) ∣ 9 * K ↔ 3 ^ n ∣ K) := by
  have h9 : 3 ^ 2 = 9 := by decide
  have hpow : 3 ^ (2 + n) = 9 * 3 ^ n := by rw [Nat.pow_add, h9]
  rw [hpow]
  constructor
  · intro h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) h
  · intro h
    exact Nat.mul_dvd_mul_left 9 h

/-- LABEL: NEW (combines S5's `op114_s5_wtTail_eq` with the scaled LTE law `my49_lte_scaled`).  **THE S5 TAIL
VALUATION LAW.**  The worldtrace tail `op114_s5_wtTail m = (64^m - 1) / 63` has exactly the three-adic valuation
of its index: for every level `n`, `3^n` divides the tail exactly when `3^n` divides `m`.  (S5's own
`op114_s5_wtTail_mod81` reads the tail modulo 81 only; this law is exact at every level.) -/
-- LABEL: NEW (combines S5's `op114_s5_wtTail_eq` with the scaled LTE law `my49_lte_scaled`)
theorem my49_s5_tail_valuation (m n : Nat) : 3 ^ n ∣ op114_s5_wtTail m ↔ 3 ^ n ∣ m := by
  have hs5 := op114_s5_wtTail_eq m
  have hpow : 64 ^ m = 4 ^ (3 * m) := by rw [Nat.pow_mul]
  have hlte := my49_lte_scaled 2 (by decide) n m
  have h3 : 3 ^ (2 - 1) = 3 := by decide
  rw [h3] at hlte
  have e1 : 4 ^ (3 * m) - 1 = 9 * (7 * op114_s5_wtTail m) := by
    rw [← hpow, hs5]
    omega
  have step : (3 ^ (2 + n) ∣ 4 ^ (3 * m) - 1) ↔ 3 ^ n ∣ op114_s5_wtTail m := by
    rw [e1, my49_cancel_nine, my49_seven_coprime]
  rw [step] at hlte
  exact hlte

#print axioms my49_carry2_zero
#print axioms my49_carry2_lt_two
#print axioms my49_carry2_forward_exact
#print axioms my49_digit3_mul_two_exact
#print axioms my49_cell_mass
#print axioms my49_bridge_cells
#print axioms my49_quiet_cell
#print axioms my49_quiet_carry_is_parity
#print axioms my49_quiet_forced_rows
#print axioms my49_tiledopen_zero_prefix
#print axioms my49_tiledopen_exc_prefix
#print axioms my49_walk_ones
#print axioms my49_quiet_tiledopen_aux
#print axioms my49_quiet_tiledopen
#print axioms my49_tiled_quiet
#print axioms my49_tiledopen_quiet
#print axioms my49_quiet_tiling_law
#print axioms my49_digit3_of_mod
#print axioms my49_digit3_congr
#print axioms my49_congr_mul_left
#print axioms my49_reduce2
#print axioms my49_three_pow_odd
#print axioms my49_two_mul_inv
#print axioms my49_doubling_injective
#print axioms my49_doubling_surjective
#print axioms my49_tiling_chart
#print axioms my49_power_tiling_iff
#print axioms my49_carry4_decomp
#print axioms my49_pf_band_second_carry
#print axioms my49_pf_band_second_carry_is_previous_digit
#print axioms my49_lteq_identity
#print axioms my49_period
#print axioms my49_period_mul
#print axioms my49_pow_succ_three
#print axioms my49_residue_step
#print axioms my49_full_period
#print axioms my49_periods_are_multiples
#print axioms my49_replay_recurrence
#print axioms my49_inv2
#print axioms my49_pow_add_one_mod
#print axioms my49_dvd_pow_two_iff
#print axioms my49_geom
#print axioms my49_gp_mod
#print axioms my49_geom_apply
#print axioms my49_A_mod
#print axioms my49_lte_scaled
#print axioms my49_replay_valuation
#print axioms my49_digit3_div_shift
#print axioms my49_all_twos
#print axioms my49_defc_bounds
#print axioms my49_packet_chart
#print axioms my49_multiple_of_three_residues
#print axioms my49_packet_digit
#print axioms my49_packet_survival
#print axioms my49_packet_survival_strict
#print axioms my49_packet_peeling
#print axioms my49_null_landing_coordinates
#print axioms my49_terminal_state_law
#print axioms my49_second_null_row_not_neutral
#print axioms my49_seven_coprime
#print axioms my49_cancel_nine
#print axioms my49_s5_tail_valuation
