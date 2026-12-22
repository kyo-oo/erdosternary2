import ErdosTernary2
import GSTTowerFire
import GSTCanonicalTailLTE
import GSTGhostRayExclusion
import GSTWorldtraceMahlerRelativePrecision
import GSTTheAct
import GSTClimbInfiniteFamily

/-!
# THE SIX EXCLUSIONS — A06-corrected firing rows (F04 forge, statements only)

The I05/I26 skeleton hardened by the A06 adversarial audit.  Every claim below
was re-verified at scale by TWO independent engines (A: u-power tower via the
cube law `c_{s+1} = c_s + 3^(s+1)·c_s² + 3^(2s+1)·c_s³`; B: exact 3-adic
exponential `exp(3^(σ+1)·m/2)`, no tower; both compute the same stream since
`u·log 4 = 3m/2`) — 6×201 pairs, σ = 0..200, **zero engine mismatches**.
Receipts: `swarm/a06_six.py`, `swarm/a06_window_pins.py`.

* non-riders m ∈ {+1, +7, −5} (heads 5, 8, 2): row **σ+1** — 201/201,
  first-2 == law 201/201;
* m = +5 (head 7): row **`head7Row`** = 7 (σ = 0) else σ+2 — 201/201,
  the ONLY exception is σ = 0 ↦ 7;
* m = −1 (head 4): row **`head4Row`** = 3σ+2+σ%2 — 201/201
  (σ = 0 ↦ 2, σ = 1 ↦ 6, no exceptions);
* m = −7 (head 1): row **`head1Row`** = 4, 5, 10 (σ = 0, 1, 2) else
  3σ+2+σ%2 — 201/201, the exception set is EXACTLY {(0,4), (1,5), (2,10)}
  in σ ≤ 200 (nothing new out to σ = 200);
* σ = 200 receipt rows: 201, 201, 201, 202, 602, 602 (law-exact, six/six).

**THE A06 CORRECTION (replaces I05's −3/8 window):** the rider window is
`window_σ(m) = (m² − 4)/8` — σ-independent (`t_hi = −1/2` exactly, so
window = −1/2 + m²/8).  −3/8 is TRUE only for m = −1 (it IS the m = −1
instance); m = −7 carries the word 45/8 = 0,0,1,1,0,1,… and I05's −3/8
FAILS for every σ ≥ 2.  Stated exactly as the divisibility
`8·win ≡ m² − 4 [MOD 3^σ]` (8 a unit mod 3^σ) — `rider_window`, equally
strong for the cube-law induction.  Verified σ ≤ 60, R = 3σ+9, 0 failures.

**Minimality (A06, new):** every law row is the FIRST two —
`∀ p < row, digit3 (4^(3^σ·u)) p ≠ 2` — verified σ = 0..200, 201/201 six/six.

**Assemblies:** `ghost_lock_thin_of_six_exclusions` (the SLOT-1 discharge,
I26-repaired shape: three-free ghost rays cannot compress — `4^(3^σ·u)` owns
a ternary two at EVERY σ — NOT `¬GhostRay u`, which was I05's mis-shape);
`full_erdos_of_six_exclusions` with SLOT 2 NAMED
(`GSTWorldtraceMahler.ResidualGhostCompression`) — the honest socket.
HFTAIL bypassed: entry via `the_act_iff_no_cantorian`
(GSTClimbInfiniteFamily.lean:439) + `modular_check_base` (ErdosTernary2.lean:3489)
+ `full_erdos_of_the_act` (GSTTheAct.lean:82), never `tailF`.

**Environment note (A06 §4; P01 repair of V13 Mismatch 2.1):**
`GSTHypothesisKill.lean` (`ghost_lock_thin`, `lte_cube_law`,
`wave_word_freeze`, the depth-1000 pins) exists on **origin/main only**.
Its names appear in PROSE ONLY — no statement or proof skeleton below uses
them — so the import was REMOVED (V13's minimal fix): this file assembles
at the checked-out HEAD 5dba1ba with no origin/main dependency (the
`ghost_lock_thin` link of the ASSEMBLY 1 chain stays a named prose
citation until that lineage lands).

No `u : ℕ` satisfies `ThinSolution m u` unless `log 4 / log 3 ∈ ℚ` (A06
note): the six theorems are hypothesis-driven contrapositive engines —
correct as stated, not vacuous.
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTMahlerSix

open GSTCanonicalSevenAxisBridge (digit3)
open GSTTowerFire (c)

/-! ## §1 The pinning system and the row functions -/

/-- The ghost lock as pure congruences on the LTE tower:
`u = ρ_∞(m)`, the unique 3-adic solution of `2u·L = m`, `L = log₃(4)/3 = lim c_s`.
Depth-1000 pins recompute exactly: `π_a = ρ_1000(2a−9)` six/six (A06 §4). -/
def ThinSolution (m : ℤ) (u : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (3:ℤ)^k ∣ 2*(u:ℤ)*(c (k-1)) - m

/-- Head-4 rider row (m = −1): `3σ+2` (σ even), `3σ+3` (σ odd).
First-2 σ = 0..10: 2, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32. -/
def head4Row (σ : ℕ) : ℕ := 3*σ + 2 + σ % 2

/-- Head-7 row (m = +5): ONLY exception σ = 0 ↦ 7; the law `σ+2` from σ = 1.
First-2 σ = 0..10: 7, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12. -/
def head7Row (σ : ℕ) : ℕ := if σ = 0 then 7 else σ + 2

/-- Head-1 rider row (m = −7): ONLY exceptions σ ≤ 2 ↦ {4, 5, 10}
(receipts 4^u ≡ 418 [MOD 3^6], 4^(3u) ≡ 1954 [MOD 3^7], 4^(9u) ≡ 118369
[MOD 3^12]); the law `3σ+2+σ%2` from σ = 3.  First-2 σ = 0..10:
4, 5, 10, 12, 14, 18, 20, 24, 26, 30, 32.  Cause of the exceptions: the
window word 45/8 = 0,0,1,1,0,1,… deviates from −3/8 at positions 1, 2
(45/8 − (−3/8) = 6 = 2·3), delaying the edge carry at σ = 1 (fires 5) and
σ = 2 (fires 10); σ = 0 is the j = 2/j = 3 overlap degenerate (fires 4). -/
def head1Row (σ : ℕ) : ℕ :=
  match σ with
  | 0 => 4
  | 1 => 5
  | 2 => 10
  | σ' => 3*σ' + 2 + σ' % 2

/-- First-order window: rows σ+1..2σ+1 of `4^K` (K = 3^σ·u). -/
def windowFirst (σ K : ℕ) : ℕ := (4^K - 1) / 3^(σ+1)

/-- Second-order window: rows 2σ+2.. of `4^K`. -/
def windowSecond (σ K : ℕ) : ℕ := (windowFirst σ K) / 3^(σ+1)

/-! ## §2 THE CORRECTED RIDER WINDOW — `(m²−4)/8`, replacing I05's −3/8 -/

/-- THE CORRECTED WINDOW LAW (A06 §3; verified σ ≤ 60, R = 3σ+9, dual
engine, 0 failures): for BOTH riders the second-order window is the
σ-independent word `(m²−4)/8` — in Lean, `8·win ≡ m²−4 [MOD 3^σ]` (8 is a
unit mod 3^σ).  Chain: `t_hi = −1/2` exactly (no borrow for m < 0), so
window = −1/2 + m²/8.  This replaces I05's stated −3/8 form, which holds
ONLY for m = −1; it is equally strong for the cube-law induction
(`lte_cube_law` + `wave_word_freeze`). -/
theorem rider_window (m : ℤ) (hm : m = -1 ∨ m = -7)
    (u : ℕ) (h : ThinSolution m u) (σ : ℕ) :
    (3:ℤ)^σ ∣ 8*((windowSecond σ (3^σ*u) : ℤ)) - (m*m - 4) := by
  sorry

/-- `rider_window` at m = −1: `win ≡ −3/8 [MOD 3^σ]` — I05's shadow-4
rational, CONFIRMED (clean alternating word 0,1,0,1,…; verified σ ∈ [1,60]). -/
theorem rider_window_head4 (u : ℕ) (h : ThinSolution (-1) u) (σ : ℕ) :
    (3:ℤ)^σ ∣ 8*((windowSecond σ (3^σ*u) : ℤ)) + 3 := by
  sorry

/-- `rider_window` at m = −7: `win ≡ 45/8 [MOD 3^σ]` (word 0,0,1,1,0,1,…) —
the CORRECTION: I05's `−3/8` fails for every σ ≥ 2 (agreement only at
σ ≤ 1, where both words are 0). -/
theorem rider_window_head1 (u : ℕ) (h : ThinSolution (-7) u) (σ : ℕ) :
    (3:ℤ)^σ ∣ 8*((windowSecond σ (3^σ*u) : ℤ)) - 45 := by
  sorry

/-! ## §3 The six firing rows (σ = 0..200 receipts, 201/201 six/six) -/

/-- m = +1 (head 5): row σ+1.  One-line LTE: `digit_{σ+1} = u·c_σ mod 3`
(186/186, σ ≤ 30) + lock at k = 1 (u ≡ 2m ≡ 2 [MOD 3]).  Verified 201/201. -/
theorem fires_m1_head5 (u : ℕ) (h : ThinSolution 1 u) (σ : ℕ) :
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by sorry

/-- m = +7 (head 8): row σ+1 — same one-line LTE (u ≡ 2 [MOD 3]).
Verified 201/201. -/
theorem fires_m7_head8 (u : ℕ) (h : ThinSolution 7 u) (σ : ℕ) :
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by sorry

/-- m = −5 (head 2): row σ+1 — same one-line LTE (u ≡ −10 ≡ 2 [MOD 3]).
Verified 201/201. -/
theorem fires_mm5_head2 (u : ℕ) (h : ThinSolution (-5) u) (σ : ℕ) :
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by sorry

/-- m = +5 (head 7): row `head7Row` = 7 (σ = 0) else σ+2.  σ ≥ 1 via the
mod-27 receipt `u·c_σ ≡ m/2 ≡ 16 [MOD 27]` (σ ≥ 2), `digit₁(16) = 2`;
σ = 0 by the kernel receipt `4^u ≡ 5188 [MOD 3^8]` (u ≡ 28 [MOD 3^7],
ρ_7(+5) = 28, digit₇ = 2, rows 1..6 clean).  Verified 201/201. -/
theorem fires_m5_head7 (u : ℕ) (h : ThinSolution 5 u) (σ : ℕ) :
    digit3 (4^(3^σ*u)) (head7Row σ) = 2 := by sorry

/-- m = −1 (head 4): row `head4Row` = 3σ+2+σ%2 — `rider_window_head4`
(window −3/8) + window read: the edge digit is `d_σ(W) + d_0(t³/2)`
= [σ odd] + 2, and the carry chain is exactly one step for σ odd
(d_{σ+1}(W) + d_1(t³/2) + 1 = 0+1+1 = 2) — purely periodic in σ, so no
late-σ surprises.  Verified 201/201 (σ = 0 ↦ 2, σ = 1 ↦ 6). -/
theorem fires_mm1_head4 (u : ℕ) (h : ThinSolution (-1) u) (σ : ℕ) :
    digit3 (4^(3^σ*u)) (head4Row σ) = 2 := by sorry

/-- m = −7 (head 1): row `head1Row` = 4, 5, 10 (σ = 0,1,2) else
3σ+2+σ%2 — window 45/8 (`rider_window_head1`) + edge (σ ≥ 3: the edge
digits coincide with m = −1's); the three receipts for σ ≤ 2.  Verified
201/201.  From σ = 3 the law is clean: σ = 3 ↦ 12, σ = 4 ↦ 14, …,
σ = 200 ↦ 602. -/
theorem fires_mm7_head1 (u : ℕ) (h : ThinSolution (-7) u) (σ : ℕ) :
    digit3 (4^(3^σ*u)) (head1Row σ) = 2 := by sorry

/-! ## §4 THE FIRST-2 MINIMALITY — the law row is the FIRST two
(A06: first-2 == law, 201/201 six/six, σ = 0..200) -/

/-- m = +1: no ternary two strictly below row σ+1. -/
theorem first_two_m1_head5 (u : ℕ) (h : ThinSolution 1 u) (σ : ℕ) :
    ∀ p : ℕ, p < σ+1 → digit3 (4^(3^σ*u)) p ≠ 2 := by sorry

/-- m = +7: no ternary two strictly below row σ+1. -/
theorem first_two_m7_head8 (u : ℕ) (h : ThinSolution 7 u) (σ : ℕ) :
    ∀ p : ℕ, p < σ+1 → digit3 (4^(3^σ*u)) p ≠ 2 := by sorry

/-- m = −5: no ternary two strictly below row σ+1. -/
theorem first_two_mm5_head2 (u : ℕ) (h : ThinSolution (-5) u) (σ : ℕ) :
    ∀ p : ℕ, p < σ+1 → digit3 (4^(3^σ*u)) p ≠ 2 := by sorry

/-- m = +5: no ternary two strictly below `head7Row σ` (σ = 0: rows 1..6
clean — the receipt `4^u ≡ 5188 [MOD 3^8]`). -/
theorem first_two_m5_head7 (u : ℕ) (h : ThinSolution 5 u) (σ : ℕ) :
    ∀ p : ℕ, p < head7Row σ → digit3 (4^(3^σ*u)) p ≠ 2 := by sorry

/-- m = −1: no ternary two strictly below `head4Row σ` (σ = 0 hand
anchor: `exp(−3/2) = 35/128 ≡ 49 = 4^16 [MOD 81]`, digits 1,1,2 —
row 2 = first 2). -/
theorem first_two_mm1_head4 (u : ℕ) (h : ThinSolution (-1) u) (σ : ℕ) :
    ∀ p : ℕ, p < head4Row σ → digit3 (4^(3^σ*u)) p ≠ 2 := by sorry

/-- m = −7: no ternary two strictly below `head1Row σ` (σ = 0: digits
1,1,1,0 then 2 at row 4 — receipt `4^u ≡ 418 [MOD 3^6]`, u ≡ 544 [MOD 3^6]). -/
theorem first_two_mm7_head1 (u : ℕ) (h : ThinSolution (-7) u) (σ : ℕ) :
    ∀ p : ℕ, p < head1Row σ → digit3 (4^(3^σ*u)) p ≠ 2 := by sorry

/-! ## §5 The assemblies -/

/-- ASSEMBLY 1 — THE SLOT-1 DISCHARGE (I05's `ghost_lock_thin_of_six_
exclusions`, I26-repaired shape): the six exclusions make every three-free
ghost ray UNABLE TO COMPRESS — `4^(3^σ·u)` owns a ternary two at EVERY σ
(NOT `¬GhostRay u`: `GhostRay` is the middle-third band on `c(k−1)·u`, not a
digit condition on `4^u`).  Chain: `ghost_lock_thin` (GSTHypothesisKill,
origin/main) → bridge to `ThinSolution m u` for some m ∈ {±1,±5,±7} → the
exclusion at THAT σ. -/
theorem ghost_lock_thin_of_six_exclusions
    (H1 : ∀ u : ℕ, ThinSolution 1 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H2 : ∀ u : ℕ, ThinSolution (-1) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head4Row σ) = 2)
    (H3 : ∀ u : ℕ, ThinSolution 5 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head7Row σ) = 2)
    (H4 : ∀ u : ℕ, ThinSolution (-5) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H5 : ∀ u : ℕ, ThinSolution 7 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H6 : ∀ u : ℕ, ThinSolution (-7) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head1Row σ) = 2) :
    ∀ u : ℕ, ¬ 3 ∣ u → GSTGhostRay.GhostRay u →
      ∀ σ : ℕ, ∃ p : ℕ, 1 ≤ p ∧ digit3 (4^(3^σ*u)) p = 2 := by
  sorry

/-- ASSEMBLY 2 — THE CROWN ENTRY.  SLOT 2 NAMED
(`GSTWorldtraceMahler.ResidualGhostCompression` — the honest socket);
SLOT 1 (MahlerSharp) never entered; HFTAIL bypassed (entry via
`the_act_iff_no_cantorian` + `modular_check_base` + `full_erdos_of_the_act`,
never `tailF`).  Chain: K ≥ 8 Cantorian, K ≤ 500 → kernel
(`modular_check_base`); K > 500 → `HC` (SLOT 2) : GhostRay u with
K = 3^σ·u, 3 ∤ u → `ghost_lock_thin_of_six_exclusions` → a ternary two
in `4^(3^σ·u)` = `4^K` → ¬`CantorianPower K`.

V03 SAME-SOCKET NOTE: `HC` is NOT a second socket — RGC is C11b in
ghost-ray coordinates.  GhostRay u ⟺ the all-ones tail of the SAME u*-stream
(band digit_{k−1}(c(k−1)·u) = 1 ∀ k ≥ 3 ⟺ digits ≥ 2 of u·u* all 1 ⟺
u·u* = m/2, m = 2·head9(u) − 9), i.e. ghost rays are the six π_a =
ρ_1000(2a−9) log-solution streams, and H1–H6 are C11b's firing rows on
exactly those streams.  C11b ⟹ RGC vacuously (no Cantorian K ≥ 8 ⟹ the
antecedent is empty — `HC` conditionally discharged); conversely RGC +
`ghost_lock_thin` + H1–H6 + kernel ⟹ C11b (this assembly).  SOCKET COUNT:
ONE (C11b ≡ RGC, two faces).  Receipts: forge/V03-RGC-RESCOPE.md. -/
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

end GSTMahlerSix
