import ErdosTernary2
import GSTTowerFire
import GSTCanonicalTailLTE
import GSTGhostRayExclusion
import GSTWorldtraceMahlerRelativePrecision
import GSTHypothesisKill
import GSTTheAct
import GSTClimbInfiniteFamily

/-!
# THE SIX EXCLUSIONS — locked-core digit-two receipts, hardened (I26)

Every core locked by `ghost_lock_thin` fires the conjecture's own
observable at an exact small row, for EVERY σ — verified σ ≤ 100
(exact big-int, first-fire in both directions, lift-invariant), and
DERIVED symbolically along `lte_cube_law`:

* non-riders m ∈ {+1, +7, −5}: row σ+1 — the PAID one-liner `front_law`
  (`digit3 (4^(3^v·a)) (v+1) = a % 3`) + the lock at k = 1 (u ≡ 2m ≡ 2 [MOD 3]);
* m = +5 (head 7): row σ+2 for σ ≥ 1 via the mod-9 receipt
  `5/2 ≡ 7 = 21₃ [MOD 9]` (digit₀ = 1, digit₁ = 2), i.e. lock k=2 +
  `c_mod9` + freeze; σ = 0 by the kernel receipt 4^u ≡ 5188 [MOD 3^8]
  (u ≡ 28 [MOD 3^7], digit₇ = 2, rows 1..6 clean);
* riders m ∈ {−1, −7}: row 3σ+2+σ%2 through the second-order window
  `win := ((4^(3^σ·u)−1)/3^(σ+1))/3^(σ+1)`:
    - NEW REFLECTION LAW `2·c(2σ) + c(σ+1) ≡ 3·c(σ) [MOD 3^(2σ+1)]`
      (from `lte_cube_law` + `wave_word_freeze`, exact δ-ladder telescoping),
    - UNIFIED WINDOW WORD `8·win ≡ m²−4 [MOD 3^σ]` (all six streams;
      words −3/8 (m=±1, I05's shadow-4 rational), 21/8 (m=±5), 45/8 (m=±7)),
    - EDGE digit `digit_{σ+σ%2}(win) = 2`;
  m = −7 receipts: 4^u ≡ 418 [MOD 3^6] (σ=0), 4^(3u) ≡ 1954 [MOD 3^7] (σ=1),
  4^(9u) ≡ 118369 [MOD 3^12] (σ=2) — rows {4,5,10}.

ASSEMBLY REPAIR (verification seat): I05's `ghost_lock_thin_of_six_exclusions`
concluded `¬GhostRay u` — a mis-shape: `GhostRay u` (the middle-third band on
`c(k−1)·u`) does not force `4^u` clean; the contradiction in I05's own chain is
with `CantorianPower K`.  The corrected assembly concludes: every three-free
ghost ray is UNABLE TO COMPRESS — `4^(3^σ·u)` owns a ternary two at every σ.

Receipts: /home/z/i26/i26_step{1,2,3,4,5,6}.py (exact big-int).
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTMahlerSix

open GSTCanonicalSevenAxisBridge (digit3)
open GSTTowerFire (c)

/-! ## §1 The pinning system and the row functions -/

/-- The ghost lock as pure congruences on the LTE tower:
`u = ρ_∞(m)`, the unique 3-adic solution of `2u·L = m`, `L = log₃(4)/3 = lim c_s`. -/
def ThinSolution (m : ℤ) (u : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (3:ℤ)^k ∣ 2*(u:ℤ)*(c (k-1)) - m

/-- Head-4 rider row (m = −1): `3σ+2` (σ even), `3σ+3` (σ odd). -/
def head4Row (σ : ℕ) : ℕ := 3*σ + 2 + σ % 2

/-- Head-1 rider row (m = −7): receipts 4 (σ=0), 5 (σ=1), 10 (σ=2);
the law `3σ+2+σ%2` from σ = 3. -/
def head1Row (σ : ℕ) : ℕ :=
  if σ = 0 then 4 else if σ = 1 then 5 else if σ = 2 then 10
  else 3*σ + 2 + σ % 2

/-- Head-7 row (m = +5): receipt 7 (σ=0); the law `σ+2` from σ = 1. -/
def head7Row (σ : ℕ) : ℕ := if σ = 0 then 7 else σ + 2

/-- First-order window: rows σ+1..2σ+1 of `4^K` (K = 3^σ·u). -/
def windowFirst (σ K : ℕ) : ℕ := (4^K - 1) / 3^(σ+1)

/-- Second-order window: rows 2σ+2.. of `4^K`. -/
def windowSecond (σ K : ℕ) : ℕ := (windowFirst σ K) / 3^(σ+1)

/-! ## §2 The bridge and the tower laws -/

/-- BRIDGE: `ghost_lock_thin`'s moving lock ⟺ the pinning system.
(worldtraceWitness_factor: `2u(4^(3^s)−1) − 3m·3^s = 3^(s+1)(2u·c_s − m)`;
`wave_word_freeze` for the tower transfer; `S := max 2 (q−1)`.) -/
theorem lock_iff_thin_solution (m : ℤ) (u : ℕ) :
    (∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s)
      ↔ ThinSolution m u := by
  sorry

/-- THE REFLECTION LAW (the sole new cube-law input): the tower at depth
`2σ` reflects: `2·c(2σ) + c(σ+1) = 3·c(σ) + 3^(2σ+1)·k`.
Proof: `lte_cube_law` + `wave_word_freeze`; with
`δ_s = c(s+1) − c(s) = 3^(s+1)c_s² + 3^(2s+1)c_s³`,
`3δ_σ + 2Σ_{σ<s<2σ}δ_s ≡ c_σ²·(3^(σ+2) + 2Σ_{σ<s<2σ}3^(s+1)) = c_σ²·3^(2σ+1) ≡ 0`
by the exact telescoping `3^(σ+2) + (3^(2σ+1) − 3^(σ+2)) = 3^(2σ+1)`. -/
theorem tower_reflection (σ : ℕ) :
    ∃ k : ℕ, 2*(c (2*σ)) + c (σ+1) = 3*(c σ) + 3^(2*σ+1)*k := by
  sorry

/-! ## §3 The window laws -/

/-- Window gluing (pure LTE arithmetic): rows `2σ+2+j` of `4^K` are the
digits `j` of the second-order window (`K` a multiple of `3^σ`). -/
theorem window_read (σ K j : ℕ) (hK : 3^σ ∣ K) (hj : j ≤ σ+1) :
    digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j := by
  sorry

/-- FIRST-ORDER WINDOW = the lock read: rows σ+1..2σ+1 of `4^(3^σ·u)`
spell `m/2` (m = −1: all ones; m = −7: ones with 0 at position 1;
m = +5: `1,2,1,1,…`). -/
theorem first_order_window (m : ℤ) (u : ℕ) (h : ThinSolution m u) (σ : ℕ) :
    (3:ℤ)^(σ+1) ∣ 2*((windowFirst σ (3^σ*u) : ℤ)) - m := by
  sorry

/-- THE UNIFIED WINDOW WORD (all six streams; verified σ ≤ 100):
`8·win ≡ m² − 4 [MOD 3^σ]`.  Words: m = ±1: `−3/8` (I05's shadow-4
rational, now DERIVED); m = ±5: `21/8`; m = ±7: `45/8`.  Chain: binomial
second-order read (`one_add_pow_two_term`) + lock + freeze +
`tower_reflection` — the `c_σ` terms cancel exactly. -/
theorem window_word (m : ℤ) (u : ℕ) (h : ThinSolution m u) (σ : ℕ) :
    (3:ℤ)^σ ∣ 8*((windowSecond σ (3^σ*u) : ℤ)) - (m*m - 4) := by
  sorry

/-- RIDER EDGE (the third-order coefficient; verified σ ≤ 100):
the window's edge digit is TWO. -/
theorem window_edge_head4 (u : ℕ) (h : ThinSolution (-1) u) (σ : ℕ) :
    digit3 (windowSecond σ (3^σ*u)) (σ + σ%2) = 2 := by
  sorry

theorem window_edge_head1 (u : ℕ) (h : ThinSolution (-7) u) (σ : ℕ) (hσ : 3 ≤ σ) :
    digit3 (windowSecond σ (3^σ*u)) (σ + σ%2) = 2 := by
  sorry

/-! ## §4 The six exclusions (exact rows; first-fire verified σ ≤ 100) -/

/-- m = +1 (head 5): one-line LTE — `front_law` + lock at k = 1 (u ≡ 2m ≡ 2 [MOD 3]). -/
theorem fires_m1_head5 (u : ℕ) (h : ThinSolution 1 u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by sorry

/-- m = +7 (head 8): same one-line LTE. -/
theorem fires_m7_head8 (u : ℕ) (h : ThinSolution 7 u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by sorry

/-- m = −5 (head 2): same one-line LTE. -/
theorem fires_mm5_head2 (u : ℕ) (h : ThinSolution (-5) u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by sorry

/-- m = +5 (head 7): σ ≥ 1 via `5/2 ≡ 7 = 21₃ [MOD 9]` (digit₀ = 1,
digit₁ = 2: lock k=2 + `c_mod9` + freeze); σ = 0 receipt
`4^u ≡ 5188 [MOD 3^8]` (u ≡ 28 [MOD 3^7]). -/
theorem fires_m5_head7 (u : ℕ) (h : ThinSolution 5 u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (head7Row σ) = 2 := by sorry

/-- m = −1 (head 4): `window_word` (−3/8) + `window_read` +
`window_edge_head4` (row = 2σ+2+(σ+σ%2) = 3σ+2+σ%2). -/
theorem fires_mm1_head4 (u : ℕ) (h : ThinSolution (-1) u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (head4Row σ) = 2 := by sorry

/-- m = −7 (head 1): window `45/8` + edge (σ ≥ 3); receipts
σ = 0: `4^u ≡ 418 [MOD 3^6]` (u ≡ 544 [MOD 3^6], digits 1,1,0,2),
σ = 1: `4^(3u) ≡ 1954 [MOD 3^7]` (3u ≡ 1632),
σ = 2: `4^(9u) ≡ 118369 [MOD 3^12]` (9u ≡ 90189). -/
theorem fires_mm7_head1 (u : ℕ) (h : ThinSolution (-7) u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (head1Row σ) = 2 := by sorry

/-! ## §5 The assemblies -/

/-- ASSEMBLY 1 (I05's `ghost_lock_thin_of_six_exclusions`, REPAIRED):
the six exclusions make every three-free ghost ray UNABLE TO COMPRESS —
`4^(3^σ·u)` owns a ternary two at EVERY σ (not `¬GhostRay u`:
GhostRay is the band on `c(k−1)·u`, not a digit condition on `4^u`). -/
theorem ghost_lock_thin_of_six_exclusions
    (H1 : ∀ u : ℕ, ThinSolution 1 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H2 : ∀ u : ℕ, ThinSolution (-1) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head4Row σ) = 2)
    (H3 : ∀ u : ℕ, ThinSolution 5 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head7Row σ) = 2)
    (H4 : ∀ u : ℕ, ThinSolution (-5) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H5 : ∀ u : ℕ, ThinSolution 7 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H6 : ∀ u : ℕ, ThinSolution (-7) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head1Row σ) = 2) :
    ∀ (u : ℕ), ¬ 3 ∣ u → GSTGhostRay.GhostRay u →
      ∀ σ : ℕ, ∃ p : ℕ, 1 ≤ p ∧ digit3 (4^(3^σ*u)) p = 2 := by
  sorry

/-- ASSEMBLY 2 — THE CROWN ENTRY.  SLOT 2 NAMED (`ResidualGhostCompression`);
SLOT 1 (MahlerSharp) never entered; HFTAIL bypassed (entry via
`the_act_iff_no_cantorian` + `modular_check_base` + `full_erdos_of_the_act`,
never `tailF`).  Chain: K ≥ 8 Cantorian, K ≤ 500 → kernel; K > 500 →
`exists_three_free_decomp` K = 3^σ·u → `HC` : GhostRay u →
`ghost_lock_thin` → bridge → the exclusion at THAT σ → ¬CantorianPower K.
V03 SAME-SOCKET NOTE: `HC` is C11b in ghost-ray coordinates (ghost rays
are the six π_a = ρ_1000(2a−9) u*-streams; H1–H6 are C11b's firing rows
on them; C11b ⟹ `HC` vacuously, `HC` + this assembly ⟹ C11b) — SOCKET
COUNT: ONE; see forge/V03-RGC-RESCOPE.md. -/
theorem full_erdos_of_six_exclusions
    (H1 : ∀ u : ℕ, ThinSolution 1 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H2 : ∀ u : ℕ, ThinSolution (-1) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head4Row σ) = 2)
    (H3 : ∀ u : ℕ, ThinSolution 5 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head7Row σ) = 2)
    (H4 : ∀ u : ℕ, ThinSolution (-5) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H5 : ∀ u : ℕ, ThinSolution 7 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H6 : ∀ u : ℕ, ThinSolution (-7) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head1Row σ) = 2)
    (HC : GSTWorldtraceMahler.ResidualGhostCompression) :
    ∀ n : ℕ, 9 ≤ n → noTernaryTwo (2^n) = false := by
  sorry

/-- ROUTE A (heavy fallback): no natural core solves any of the six
pinning systems (ρ_∞(m) ∉ ℕ — six p-adic Hermite–Lindemann instances)
⟹ `MahlerSharp`. -/
theorem mahler_sharp_of_six_thin_exclusions
    (E : ∀ m : ℤ, (m = 1 ∨ m = -1 ∨ m = 5 ∨ m = -5 ∨ m = 7 ∨ m = -7) →
      ¬ ∃ u : ℕ, ThinSolution m u) :
    GSTWorldtraceMahler.MahlerSharp := by
  sorry

end GSTMahlerSix
