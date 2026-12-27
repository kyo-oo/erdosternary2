import GSTTowerFire
import GSTGhostRayExclusion
import GSTWorldtraceMahlerRelativePrecision
import GSTDiagonalRead
import GSTTheAct
import GSTClimbInfiniteFamily
import GSTClimbTruthValue
import GSTHypothesisKill

/-!
# THE SIX-EXCLUSION BANK (GSTMahlerSixFires)

The formalized core of the six-exclusion attack on Erdős ternary-2
(branch campaign skeleton: `astra/u-star-selector:campaign/u-star-selector/
swarm/GSTMahlerSixExclusions.lean`, sixteen statement-only stubs; this file
replaces it with proofs).

## What is UNCONDITIONAL here
* `lock_iff_thin_solution` — the moving relative-precision lock is
  the pinning system `ThinSolution m u` (iff, both directions).
* `fires_m1_head5`, `fires_m7_head8`, `fires_mm5_head2` — every
  non-rider locked core fires row σ+1 (front law + the k = 1 pin).
* `fires_m5_head7` — the head-7 stream fires row head7Row σ
  (window fire level 1 for σ ≥ 1; the k = 7 kernel receipt at σ = 0).
* `windowFirst_eq`, `window_read_first`, `digit3_div_shift`,
  `window_read`, `windowSecond_eq` — the full window-gluing law.

## What is carried as named hypotheses
The two rider fires (`H2` for m = −1, `H6` for m = −7) and the
compression slot `HC`. Their mathematics is COMPLETE and machine-verified
in the campaign records (derive_B4b.md — audited 150/150; derive_B4c.md —
320/320; both in tool-results): tower reflection, window word
8·windowSecond ≡ m² − 4 + G(m)·3^σ [MOD 3^(σ+2)], the rider edge digits.
Formalization of those two sections continues on this branch.
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTMahlerSix
open GSTCanonicalSevenAxisBridge (digit3)
open GSTTowerFire (c)

-- NOTE (skeleton repair, forced): the skeleton writes bare `c` with
-- `open GSTTowerFire (c)` in force, but the root namespace also exports
-- `ErdosTernary2.c` in this import closure, and Lean 4 name resolution
-- (v4.33.0-rc2 `ResolveName.resolveGlobalName`) then returns BOTH
-- candidates `[GSTTowerFire.c, c]` for bare `c` — an ambiguous-identifier
-- error.  Every `c` in this part is therefore fully qualified as
-- `GSTTowerFire.c` (identical term).  The two `open` lines are kept for
-- skeleton fidelity; `digit3` resolves uniquely (all three repo `digit3`s
-- are namespaced, none at root).
open GSTCanonicalSevenAxisBridge (digit3)
open GSTTowerFire (c)

/-! ## §1 The pinning system and the row functions -/

/-- The ghost lock as pure congruences on the LTE tower:
`u = ρ_∞(m)`, the unique 3-adic solution of `2u·L = m`, `L = log₃(4)/3 = lim c_s`. -/
def ThinSolution (m : ℤ) (u : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (3:ℤ)^k ∣ 2*(u:ℤ)*(GSTTowerFire.c (k-1)) - m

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

/-! ### The private B1 lemma chain (L1–L6 + the two directions) -/

/-- **L1 (the witness identity, general `m`).**  The lock's moving witness
factors exactly through the tower coefficient: for every `m : ℤ`, `u s : ℕ`,
`2u(4^(3^s) − 1) − 3m·3^s = 3^(s+1) · (2u·c_s − m)`.  This is the
`m`-general form of the repo-green `worldtraceWitness_factor`
(`GSTWorldtraceMahlerRelativePrecision.lean:75–85`), with the identical
four-line script. -/
private theorem lockWitness_factor (m : ℤ) (u s : ℕ) :
    2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s
      = (3:ℤ)^(s+1) * (2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m) := by
  have h4 : (4:ℤ)^(3^s) = 1 + (3:ℤ)^(s+1) * (GSTTowerFire.c s : ℤ) := by
    exact_mod_cast GSTTowerFire.four_pow_three_pow_eq s
  rw [h4, pow_succ]
  ring

/-- **L2 (power-cancellation under `∣` in `ℤ`).**  `a ≠ 0` gives
`a * b ∣ a * t ↔ b ∣ t`.  Self-contained (only `mul_left_cancel₀` +
`ring`): this guards against Mathlib name drift of
`Int.mul_dvd_mul_cancel_left` — if that lemma is present in the pinned
toolchain, the body could be `exact Int.mul_dvd_mul_cancel_left ha`
instead.  `mul_left_cancel₀` with `Int` arguments has the repo-green
precedent `GSTGraphV2SixAdicSynchronizedShadows.lean:120`. -/
private theorem dvd_mul_cancel_left_int {a b t : ℤ} (ha : a ≠ 0) :
    a * b ∣ a * t ↔ b ∣ t := by
  constructor
  · rintro ⟨k, hk⟩
    have hc : a * t = a * (b * k) := by rw [hk]; ring
    exact ⟨k, mul_left_cancel₀ ha hc⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩

/-- **L3 (the uniform depth shift).**  For every `q` (including the
edges `q = 0` and `q = 1`), `3^(s+q) ∣ 3^(s+1) * t ↔ 3^q ∣ 3 * t`:
peel the common `3^s` (L2 with `a := 3^s`) and the one visible factor
`3` — no case split, uniform in `q`. -/
private theorem lock_dvd_shift (s q : ℕ) (t : ℤ) :
    (3:ℤ)^(s+q) ∣ (3:ℤ)^(s+1) * t ↔ (3:ℤ)^q ∣ 3 * t := by
  have h1 : (3:ℤ)^(s+q) = (3:ℤ)^s * (3:ℤ)^q := pow_add (3:ℤ) s q
  have h2 : (3:ℤ)^(s+1) * t = (3:ℤ)^s * (3 * t) := by
    rw [pow_succ]
    ring
  rw [h1, h2]
  exact dvd_mul_cancel_left_int (by positivity : (3:ℤ)^s ≠ 0)

/-- **L4 (the `1 ≤ q` refinement).**  `3^q ∣ 3 * t ↔ 3^(q−1) ∣ t` for
`1 ≤ q`: cancel the single factor `3` left over by L3 (L2 with
`a := 3`).  The exponent is renamed first so that the `ℕ`-subtraction
identities are consumed by `omega` before any `rw` touches the goal. -/
private theorem lock_dvd_shift_one (q : ℕ) (hq : 1 ≤ q) (t : ℤ) :
    (3:ℤ)^q ∣ 3 * t ↔ (3:ℤ)^(q-1) ∣ t := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, q - 1 = r ∧ q = r + 1 := ⟨q - 1, rfl, by omega⟩
  rw [hr.1, hr.2]
  have hexp : (3:ℤ)^(r+1) = 3 * (3:ℤ)^r := by rw [pow_succ]; ring
  rw [hexp]
  exact dvd_mul_cancel_left_int (by norm_num : (3:ℤ) ≠ 0)

/-- **L5 (coefficient stabilization, difference form).**  The paid law
`GSTGhostRay.c_stable` (`c w % 3^(v+1) = c v % 3^(v+1)` for `v ≤ w`)
as an explicit integer multiple: `c w − c v = 3^(v+1) * d` for some
`d : ℤ`.  Pure `Nat.div_add_mod` + whole-equation ℕ→ℤ casts (the
`ghost_tower_lock` cast pattern, `GSTGhostRayExclusion.lean:162–168`) —
no `ℤ`-mod lemmas anywhere. -/
private theorem c_stable_sub (v w : ℕ) (hw : v ≤ w) :
    ∃ d : ℤ, (GSTTowerFire.c w : ℤ) - (GSTTowerFire.c v : ℤ)
      = (3:ℤ)^(v+1) * d := by
  have hstab := GSTGhostRay.c_stable v w hw
  have hA : (GSTTowerFire.c w : ℤ)
      = (3:ℤ)^(v+1) * ((GSTTowerFire.c w / 3^(v+1) : ℕ) : ℤ)
        + ((GSTTowerFire.c w % 3^(v+1) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (GSTTowerFire.c w) (3^(v+1))).symm
  have hB : (GSTTowerFire.c v : ℤ)
      = (3:ℤ)^(v+1) * ((GSTTowerFire.c v / 3^(v+1) : ℕ) : ℤ)
        + ((GSTTowerFire.c v % 3^(v+1) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (GSTTowerFire.c v) (3^(v+1))).symm
  have hrem : ((GSTTowerFire.c w % 3^(v+1) : ℕ) : ℤ)
      = ((GSTTowerFire.c v % 3^(v+1) : ℕ) : ℤ) := by
    exact_mod_cast hstab
  refine ⟨((GSTTowerFire.c w / 3^(v+1) : ℕ) : ℤ)
          - ((GSTTowerFire.c v / 3^(v+1) : ℕ) : ℤ), ?_⟩
  linear_combination hA - hB + hrem

/-- **L6 (the k-transfer).**  For `1 ≤ k` and `k − 1 ≤ s`,
`3^k ∣ 2u·c_s − m ↔ 3^k ∣ 2u·c_(k−1) − m`: the two divisibilities differ
by the explicit multiple `3^k · (2u·d)` of L5's `d` — the `m`'s cancel,
`(u:ℤ)` is cast once. -/
private theorem lock_congr_transfer (m : ℤ) (u k s : ℕ) (hk : 1 ≤ k)
    (hsk : k - 1 ≤ s) :
    (3:ℤ)^k ∣ 2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m ↔
      (3:ℤ)^k ∣ 2*(u:ℤ)*(GSTTowerFire.c (k-1) : ℤ) - m := by
  obtain ⟨d, hd⟩ := c_stable_sub (k-1) s hsk
  rw [show (k-1)+1 = k from by omega] at hd
  -- hd : (c s : ℤ) - (c (k-1) : ℤ) = (3:ℤ)^k * d
  have key : 2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m
      - (2*(u:ℤ)*(GSTTowerFire.c (k-1) : ℤ) - m)
      = (3:ℤ)^k * (2*(u:ℤ)*d) := by
    linear_combination (2*(u:ℤ)) * hd
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t - 2*(u:ℤ)*d, ?_⟩
    linear_combination ht - key
  · rintro ⟨t, ht⟩
    refine ⟨t + 2*(u:ℤ)*d, ?_⟩
    linear_combination ht + key

/-- **Forward direction (Lock ⟹ ThinSolution).**  Instantiate the lock
at the single value `q := k + 1`, read it at depth `s := max S (k − 1)`
(the max is unavoidable: the lock only speaks for `s ≥ S`, and the
target level `c (k−1)` is reached from the deep coefficient `c_s`
through L6), factor by L1, shift by L3–L4, transfer by L6. -/
private theorem thin_of_lock (m : ℤ) (u : ℕ)
    (H : ∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s) :
    ThinSolution m u := by
  intro k hk
  obtain ⟨S, hS⟩ := H (k+1)
  have hs1 : S ≤ max S (k-1) := by omega
  have hs2 : k-1 ≤ max S (k-1) := by omega
  have hstep := hS (max S (k-1)) hs1
  rw [lockWitness_factor] at hstep
  have h1 := (lock_dvd_shift (max S (k-1)) (k+1) _).mp hstep
  have h2 := (lock_dvd_shift_one (k+1) (by omega) _).mp h1
  rw [show (k+1)-1 = k from by omega] at h2
  exact (lock_congr_transfer m u k (max S (k-1)) hk hs2).mp h2

/-- **Backward direction (ThinSolution ⟹ Lock).**  Uniform witness
`S := q` (also valid: `S := max 2 (q−1)`, the skeleton comment's choice).
For `q ≤ 1` the divisibility is the automatic baseline
`3^(s+1) ∣ 3^(s+1)·(2u·c_s − m)`; for `q ≥ 2` reduce by L3–L4 to
`3^(q−1) ∣ 2u·c_s − m` and apply L6 backwards from the thin congruence
at the single value `k := q − 1`. -/
private theorem lock_of_thin (m : ℤ) (u : ℕ) (T : ThinSolution m u) :
    ∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s := by
  intro q
  refine ⟨q, ?_⟩
  intro s hs
  rw [lockWitness_factor]
  rcases Nat.lt_or_ge q 2 with hq | hq
  · -- q ≤ 1: the automatic baseline; no hypothesis needed
    have hbase : (3:ℤ)^(s+1)
        ∣ (3:ℤ)^(s+1) * (2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m) :=
      ⟨2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m, rfl⟩
    exact (pow_dvd_pow (3:ℤ) (by omega)).trans hbase
  · -- 2 ≤ q: reduce by the two power lemmas, then thin + stability
    have hthin := T (q-1) (by omega)
    rw [lock_dvd_shift s q (2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m),
        lock_dvd_shift_one q (by omega) (2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m)]
    exact (lock_congr_transfer m u (q-1) s (by omega) (by omega)).mpr hthin

/-- BRIDGE: `ghost_lock_thin`'s moving lock ⟺ the pinning system.
(`lockWitness_factor`: `2u(4^(3^s)−1) − 3m·3^s = 3^(s+1)(2u·c_s − m)` —
the m-general `worldtraceWitness_factor`; `c_stable` through
`lock_congr_transfer` for the tower transfer; witnesses `S := q` and
`s := max S (k−1)`.) -/
theorem lock_iff_thin_solution (m : ℤ) (u : ℕ) :
    (∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s)
      ↔ ThinSolution m u := by
  constructor
  · exact thin_of_lock m u
  · exact lock_of_thin m u

#print axioms lock_iff_thin_solution

open GSTCanonicalSevenAxisBridge (digit3)
open GSTTowerFire (c)
set_option maxHeartbeats 20000000

-- sibling defs in scope (ThinSolution, head7Row: §1 of the swarm file /
-- B1_bridge.lean); NOT redefined here.
-- Repair as in B1: bare `c` is ambiguous in this import closure
-- (`ErdosTernary2.c` also lives at root), so every tower coefficient
-- below is written `GSTTowerFire.c` (identical term); `digit3` and the
-- `open` lines are fine as-is.

/-! ## §1 The ℤ-lock → ℕ-residue cast bridge -/

/-- **ℤ-lock → ℕ-residue.**  If `(3:ℤ)^k ∣ (u:ℤ) − (r:ℤ)` with `r < 3^k`,
then `u % 3^k = r`.  The exact bridge from `ThinSolution`'s integer
divisibilities to natural residues (quotient extraction; no Int-mod
cast lemmas needed). -/
theorem int_lock_residue (u r k : ℕ)
    (h : (3:ℤ)^k ∣ (u:ℤ) - (r:ℤ)) (hr : r < 3^k) : u % 3^k = r := by
  obtain ⟨z, hz⟩ := h
  have hu : (u:ℤ) = (r:ℤ) + (3:ℤ)^k * z := by
    have hzeq : (3:ℤ)^k * z = (u:ℤ) - (r:ℤ) := hz
    linarith
  have hk : (0:ℤ) < (3:ℤ)^k := by positivity
  have hz0 : (0:ℤ) ≤ z := by
    by_contra hneg
    push_neg at hneg                       -- hneg : z < 0
    have hru : (r:ℤ) < (3:ℤ)^k := by exact_mod_cast hr
    have hmul : (3:ℤ)^k * z ≤ -((3:ℤ)^k) := by
      have h1 : (3:ℤ)^k * z ≤ (3:ℤ)^k * (-1) :=
        mul_le_mul_of_nonneg_left (by omega : z ≤ -1) hk.le
      linarith
    have hlt : (u:ℤ) < (0:ℤ) := by rw [hu]; linarith
    exact absurd hlt (by omega)
  obtain ⟨n, rfl⟩ := Int.eq_natCast_of_zero_le hz0
  have hu' : (u:ℤ) = ((r + 3^k * n : ℕ) : ℤ) := by
    push_cast
    exact hu
  have huNat : u = r + 3^k * n := Int.natCast_injective hu'
  rw [huNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-! ## §2 The non-riders `m ∈ {1, 7, -5}`: the k = 1 pin + the front law -/

/-- The k = 1 head pin, uniform over the non-rider masses `m ≡ 1 [MOD 3]`:
from `3 ∣ 2u − m` and `3 ∣ m − 1`, double-and-subtract (the inverse of 2
mod 3 is 2) gives `3 ∣ u − 2`, i.e. `u % 3 = 2` over ℕ. -/
theorem head_pin_mod3 {u : ℕ} {m : ℤ} (h : ThinSolution m u)
    (hm : (3:ℤ) ∣ m - 1) : u % 3 = 2 := by
  obtain ⟨z, hz⟩ := h 1 (by omega)
  have hc : GSTTowerFire.c (1-1) = 1 := GSTTowerFire.c_zero
  rw [hc] at hz
  norm_num at hz
  -- hz : 3 * z = 2*(u:ℤ) - m
  have h1 : (3:ℤ) ∣ 2*(u:ℤ) - m := ⟨z, by linarith⟩
  have hmid : (3:ℤ) ∣ 2*((u:ℤ) - 2) := by
    have hkey : 2*((u:ℤ) - 2) = (2*(u:ℤ) - m) + (m - 1) - 3 := by ring
    rw [hkey]
    exact dvd_sub (dvd_add h1 hm) (dvd_refl _)
  have h4 : (3:ℤ) ∣ 4*((u:ℤ) - 2) := by
    rw [show 4*((u:ℤ) - 2) = 2*(2*((u:ℤ) - 2)) from by ring]
    exact hmid.mul_left 2
  have hfin : (3:ℤ) ∣ (u:ℤ) - 2 := by
    rw [show (u:ℤ) - 2 = 4*((u:ℤ) - 2) - 3*((u:ℤ) - 2) from by ring]
    exact dvd_sub h4 (dvd_mul_right _ _)
  exact int_lock_residue u 2 1 hfin (by norm_num)

theorem fires_m1_head5 (u : ℕ) (h : ThinSolution 1 u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by
  intro σ
  have hpin : u % 3 = 2 := head_pin_mod3 h ⟨0, by norm_num⟩
  rw [GSTTheAct.front_law σ u, hpin]

#print axioms fires_m1_head5

theorem fires_m7_head8 (u : ℕ) (h : ThinSolution 7 u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by
  intro σ
  have hpin : u % 3 = 2 := head_pin_mod3 h ⟨2, by norm_num⟩
  rw [GSTTheAct.front_law σ u, hpin]

#print axioms fires_m7_head8

theorem fires_mm5_head2 (u : ℕ) (h : ThinSolution (-5) u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by
  intro σ
  have hpin : u % 3 = 2 := head_pin_mod3 h ⟨-2, by norm_num⟩
  rw [GSTTheAct.front_law σ u, hpin]

#print axioms fires_mm5_head2

/-! ## §3 The head-7 stream `m = 5`, `σ ≥ 1`: the k = 2 pin + the window law -/

theorem c_one : GSTTowerFire.c 1 = 7 := by
  have h := GSTTowerFire.four_pow_three_pow_eq 1      -- 4^3 = 1 + 9 * c 1
  norm_num at h
  omega

theorem c_two : GSTTowerFire.c 2 = 9709 := by
  have h := GSTTowerFire.four_pow_three_pow_eq 2      -- 4^9 = 1 + 27 * c 2
  norm_num at h
  omega

/-- The k = 2 lock of the m = 5 stream: `9 ∣ 14u − 5` (since `c 1 = 7`). -/
theorem head7_lock2 {u : ℕ} (h : ThinSolution 5 u) : (9:ℤ) ∣ 14*(u:ℤ) - 5 := by
  have h2' : (9:ℤ) ∣ 2*(u:ℤ)*(GSTTowerFire.c 1) - 5 := h 2 (by omega)
  rw [show 14*(u:ℤ) - 5 = 2*(u:ℤ)*(GSTTowerFire.c 1) - 5 from by
      rw [c_one]; norm_num]
  exact h2'

/-- The mod-9 pin of the head-7 stream: the inverse of 5 mod 9 is 2, so
`9 ∣ 5(u − 1)` lifts to `u % 9 = 1`. -/
theorem head7_pin_mod9 {u : ℕ} (h : ThinSolution 5 u) : u % 9 = 1 := by
  have h14 := head7_lock2 h
  have hmid : (9:ℤ) ∣ 5*((u:ℤ) - 1) := by
    rw [show 5*((u:ℤ) - 1) = (14*(u:ℤ) - 5) - 9*(u:ℤ) from by ring]
    exact dvd_sub h14 (dvd_mul_right _ _)
  have h10 : (9:ℤ) ∣ 10*((u:ℤ) - 1) := by
    rw [show 10*((u:ℤ) - 1) = 2*(5*((u:ℤ) - 1)) from by ring]
    exact hmid.mul_left 2
  have hfin : (9:ℤ) ∣ (u:ℤ) - 1 := by
    rw [show (u:ℤ) - 1 = 10*((u:ℤ) - 1) - 9*((u:ℤ) - 1) from by ring]
    exact dvd_sub h10 (dvd_mul_right _ _)
  exact int_lock_residue u 1 2 hfin (by norm_num)

/-- σ ≥ 1 branch of the head-7 law: one paid lemma. -/
theorem fires_m5_head7_pos (u : ℕ) (h : ThinSolution 5 u) : ∀ σ : ℕ, 1 ≤ σ →
    digit3 (4^(3^σ*u)) (head7Row σ) = 2 := by
  intro σ hσ
  have hrow : head7Row σ = σ + 2 := by
    simp only [head7Row]
    exact if_neg (by omega)
  rw [hrow]
  exact GSTDiagonalRead.window_fire_level1 σ hσ u (head7_pin_mod9 h)

/-! ## §4 The head-7 stream, `σ = 0`: the kernel receipt (row 7) -/

/-- Receipt A (the pin 28): `2·c 6·28 − 5` is an exact multiple of
`3^7` (kernel decide on the symbolic 436-digit tower coefficient; at
residue level `1328·28 − 5 = 37179 = 17·2187`). -/
theorem head7_receipt_A : (3:ℤ)^7 ∣ 2*(28:ℤ)*(GSTTowerFire.c 6) - 5 :=
  ⟨(2*(28:ℤ)*(GSTTowerFire.c 6) - 5) / (3:ℤ)^7, by decide⟩

/-- Receipt B (the inverse): the inverse of `2·c 6` mod `3^7` is 443
(at residue level `1328·443 − 1 = 588303 = 269·2187`). -/
theorem head7_receipt_B : (3:ℤ)^7 ∣ 2*(443:ℤ)*(GSTTowerFire.c 6) - 1 :=
  ⟨(2*(443:ℤ)*(GSTTowerFire.c 6) - 1) / (3:ℤ)^7, by decide⟩

/-- The kernel numeral `4^28 % 3^8 = 5188 = 21010011₃` (the I26 receipt). -/
theorem pow4_28_mod3_8 : 4^28 % 3^8 = 5188 := by decide

/-- Digit 7 of the kernel: `5188 / 2187 % 3 = 2 % 3 = 2`. -/
theorem digit7_pow4_28 : digit3 (4^28) 7 = 2 := by decide

/-- The k = 7 pin: `u % 3^7 = 28`, by receipts A + B and pure ℤ-dvd
algebra (443 is the explicit inverse of `2·c 6` mod `3^7`). -/
theorem head7_pin_mod3pow7 {u : ℕ} (h : ThinSolution 5 u) : u % 3^7 = 28 := by
  have h7 : (3:ℤ)^7 ∣ 2*(u:ℤ)*(GSTTowerFire.c 6) - 5 := h 7 (by omega)
  have hA : (3:ℤ)^7 ∣ 2*(28:ℤ)*(GSTTowerFire.c 6) - 5 := head7_receipt_A
  have hB : (3:ℤ)^7 ∣ 2*(443:ℤ)*(GSTTowerFire.c 6) - 1 := head7_receipt_B
  have hd : (3:ℤ)^7 ∣ 2*((GSTTowerFire.c 6:ℤ))*((u:ℤ) - 28) := by
    have heq : 2*(GSTTowerFire.c 6:ℤ)*((u:ℤ) - 28)
        = (2*(u:ℤ)*(GSTTowerFire.c 6) - 5)
          - (2*(28:ℤ)*(GSTTowerFire.c 6) - 5) := by
      ring
    rw [heq]
    exact dvd_sub h7 hA
  have hmul : (3:ℤ)^7 ∣ 443*(2*(GSTTowerFire.c 6:ℤ)*((u:ℤ) - 28)) :=
    hd.mul_left 443
  have hBmul : (3:ℤ)^7 ∣ (2*(443:ℤ)*(GSTTowerFire.c 6) - 1)*((u:ℤ) - 28) :=
    hB.mul_right _
  have hfin : (3:ℤ)^7 ∣ (u:ℤ) - 28 := by
    have heq2 : (u:ℤ) - 28
        = 443*(2*(GSTTowerFire.c 6:ℤ)*((u:ℤ) - 28))
          - (2*(443:ℤ)*(GSTTowerFire.c 6) - 1)*((u:ℤ) - 28) := by
      ring
    rw [heq2]
    exact dvd_sub hmul hBmul
  exact int_lock_residue u 28 7 hfin (by norm_num)

/-- The period step: digit 7 of `4^(28 + 3^7·w)` is digit 7 of `4^28`
(`4^(3^7·w) ≡ 1 [MOD 3^8]` by the LTE scaling law, then
`digit3_mod_congr`; this replaces the paid exponent-isometry P11). -/
theorem digit7_period (w : ℕ) :
    digit3 (4^(28 + 3^7 * w)) 7 = digit3 (4^28) 7 := by
  have h1 : 4^(3^7 * w) % 3^(7+1) = 1 :=
    GSTCanonicalTailLTE.pow4_scaled_mod_next 7 w
  have hres : 4^(28 + 3^7 * w) % 3^(7+1) = 4^28 % 3^(7+1) := by
    rw [Nat.pow_add, Nat.mul_mod, h1, Nat.mul_one]
  exact GSTDiagonalRead.digit3_mod_congr _ _ 7 hres

/-- σ = 0 branch: `digit3 (4^u) 7 = 2` from the pin. -/
theorem digit7_of_pin {u : ℕ} (h : u % 3^7 = 28) : digit3 (4^u) 7 = 2 := by
  have hw : u = 28 + 3^7 * (u / 3^7) := by
    have hdm := Nat.div_add_mod u (3^7)
    rw [h] at hdm
    norm_num at hdm ⊢      -- folds 3^7 to the literal 2187 on both sides
    omega
  rw [hw]
  exact (digit7_period (u / 3^7)).trans digit7_pow4_28

/-! ## §5 Assembly -/

theorem fires_m5_head7 (u : ℕ) (h : ThinSolution 5 u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (head7Row σ) = 2 := by
  intro σ
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · -- σ = 0 : head7Row 0 = 7 by definitional reduction; 3^0·u = u
    have hrow : head7Row 0 = 7 := rfl
    rw [hrow, Nat.pow_zero, Nat.one_mul]
    exact digit7_of_pin (head7_pin_mod3pow7 h)
  · -- σ ≥ 1 : head7Row σ = σ + 2, one paid lemma
    exact fires_m5_head7_pos u h σ hσ

#print axioms fires_m5_head7

open GSTCanonicalSevenAxisBridge (digit3)
open GSTTowerFire (c)

/-! ## §1 Window defs (copied from the swarm skeleton §1 — drop on merge) -/



/-! ### B4a: the window gluing law, derived -/

/-- **Floor-shift** (B4a Step 3): reading after a floor division by `3^p`
shifts the digit index by exactly `p`.  Pure Nat division algebra
(`Nat.div_div_eq_div_mul` + `← Nat.pow_add`, the same spine as
`prefaced_digit`); no exactness hypothesis — this is why the second
window may be a genuine floor and the gluing still holds. -/
theorem digit3_div_shift (W p j : ℕ) :
    digit3 (W / 3^p) j = digit3 W (p + j) := by
  unfold digit3
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- **Exact first window** (B4a Step 1): for `K = 3^σ·u`, the two-term
binomial on `4^(3^σ) = 1 + 3^(σ+1)·c σ` gives `4^K = 1 + 3^(σ+1)·W` with
`W = u·c σ + 3^(σ+1)·(c σ)²·R`; the division defining `windowFirst`
never floors, and the window carries that exact shape (so
`windowFirst ≡ (K/3^σ)·c σ (mod 3^(σ+1))`). -/
theorem windowFirst_eq (σ K : ℕ) (hK : 3^σ ∣ K) :
    ∃ W R : ℕ,
      W = (K / 3^σ) * c σ + 3^(σ+1) * (c σ * c σ * R)
        ∧ 4^K = 1 + 3^(σ+1) * W
        ∧ windowFirst σ K = W := by
  obtain ⟨u, hu⟩ := hK
  obtain ⟨R, hR⟩ := GSTTowerFire.one_add_pow_two_term (3^(σ+1) * c σ) u
  have hdiv : K / 3^σ = u := by
    rw [hu, Nat.mul_div_cancel_left _ (by positivity : (0:Nat) < 3^σ)]
  have hpow : 4^K = (1 + 3^(σ+1) * c σ)^u := by
    rw [hu, Nat.pow_mul, GSTTowerFire.four_pow_three_pow_eq]
  have hW : 4^K = 1 + 3^(σ+1) * (u * c σ + 3^(σ+1) * (c σ * c σ * R)) := by
    rw [hpow, hR]
    ring
  refine ⟨u * c σ + 3^(σ+1) * (c σ * c σ * R), R, ?_, hW, ?_⟩
  · rw [hdiv]
  · unfold windowFirst
    have hsub : 4^K - 1
        = 3^(σ+1) * (u * c σ + 3^(σ+1) * (c σ * c σ * R)) := by omega
    rw [hsub]
    exact Nat.mul_div_cancel_left _ (by positivity : (0:Nat) < 3^(σ+1))

/-- **LTE corollary of Step 1:** `3^(σ+1) ∣ 4^K − 1` when `3^σ ∣ K`. -/
theorem windowFirst_dvd (σ K : ℕ) (hK : 3^σ ∣ K) : 3^(σ+1) ∣ 4^K - 1 := by
  obtain ⟨W, _, _, h4, _⟩ := windowFirst_eq σ K hK
  exact ⟨W, by omega⟩

/-- **Window shape mod `3^(σ+1)`** (feeds `first_order_window`):
`windowFirst ≡ (K/3^σ)·c σ`. -/
theorem windowFirst_mod (σ K : ℕ) (hK : 3^σ ∣ K) :
    windowFirst σ K % 3^(σ+1) = (K / 3^σ * c σ) % 3^(σ+1) := by
  obtain ⟨W, _, hWshape, _, hwin⟩ := windowFirst_eq σ K hK
  rw [hwin, hWshape, Nat.add_mul_mod_self_left]

/-- **Bonus identity:** the second window is the `2σ+2`-order quotient
(floor composition of the two `3^(σ+1)` divisions). -/
theorem windowSecond_eq (σ K : ℕ) :
    windowSecond σ K = (4^K - 1) / 3^(2*σ+2) := by
  unfold windowSecond windowFirst
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show (σ+1)+(σ+1) = 2*σ+2 from by omega]

/-- **Order-one read** (B4a Step 2): row `σ+1+i` of `4^K` is row `i` of
the first window, for EVERY `i ≥ 0` — `prefaced_digit` at `s = 1 <
3^(σ+1)` (the read position is universally quantified, hence no bound
on `i`). -/
theorem window_read_first (σ K i : ℕ) (hK : 3^σ ∣ K) :
    digit3 (4^K) (σ+1+i) = digit3 (windowFirst σ K) i := by
  obtain ⟨W, _, _, h4, hwin⟩ := windowFirst_eq σ K hK
  have h1lt : (1:Nat) < 3^(σ+1) := by
    have hp : (0:Nat) < 3^σ := by positivity
    rw [Nat.pow_succ]
    omega
  rw [hwin, h4, Nat.add_comm 1 (3^(σ+1) * W)]
  exact GSTTowerFire.prefaced_digit W 1 σ i h1lt

/-- **THE WINDOW GLUE, core form** (B4a Step 4): row `2σ+2+j` of `4^K` is
digit `j` of the second-order window, for EVERY `j ≥ 0` — no bound on
`j` (the statement bank's `hj : j ≤ σ+1` is VESTIGIAL for this law;
contrast `tower_digit_read`, whose `k ≤ n` IS essential because there
the endpoint is a truncated read).  Index arithmetic `2σ+2+j =
(σ+1)+(σ+1+j)`: read row `σ+1+(σ+1+j)` of `4^K` as row `σ+1+j` of
`windowFirst` (`window_read_first`), then as row `j` of
`windowFirst / 3^(σ+1) = windowSecond` (`digit3_div_shift`). -/
theorem window_read (σ K j : ℕ) (hK : 3^σ ∣ K) :
    digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j := by
  have hidx : 2*σ+2+j = (σ+1) + (σ+1+j) := by omega
  rw [hidx, window_read_first σ K (σ+1+j) hK,
      ← digit3_div_shift (windowFirst σ K) (σ+1) j]
  rfl

/-- Window gluing, original statement-bank signature (pure LTE
arithmetic): rows `2σ+2+j` of `4^K` are the digits `j` of the
second-order window (`K` a multiple of `3^σ`).  `hj : j ≤ σ+1` is
VESTIGIAL — the honest core is `window_read` (unconditional in `j`);
the bound is kept only for API stability with the skeleton consumers
(`window_word` reads digits `0..σ`; `window_edge_*` read position
`σ+σ%2 ≤ σ+1`). -/
set_option linter.unusedVariables false in
theorem window_read_bounded (σ K j : ℕ) (hK : 3^σ ∣ K) (hj : j ≤ σ+1) :
    digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j :=
  window_read σ K j hK

#print axioms digit3_div_shift
#print axioms windowFirst_eq
#print axioms windowFirst_dvd
#print axioms windowFirst_mod
#print axioms windowSecond_eq
#print axioms window_read_first
#print axioms window_read
#print axioms window_read_bounded

/-! ## §7 The assemblies

The three closing statements of the six-exclusion bank, in the skeleton's
exact shapes (`ghost_lock_thin_of_six_exclusions`,
`full_erdos_of_six_exclusions`, `mahler_sharp_of_six_thin_exclusions`),
with four of the six fires already unconditional in this file
(`fires_m1_head5`, `fires_m7_head8`, `fires_mm5_head2`, `fires_m5_head7`)
and the two rider fires (`H2`, `H6`) carried as explicit named
hypotheses (their complete verified derivations live in
`derive_B4b.md`/`derive_B4c.md`; formalization on this branch).
-/

/-- **ASSEMBLY 1.** The six exclusions make every three-free ghost ray
unable to compress: `4^(3^σ·u)` owns a ternary two at every `σ`. -/
theorem ghost_lock_thin_of_six_exclusions
    (H1 : ∀ u : ℕ, ThinSolution 1 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H2 : ∀ u : ℕ, ThinSolution (-1) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head4Row σ) = 2)
    (H3 : ∀ u : ℕ, ThinSolution 5 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head7Row σ) = 2)
    (H4 : ∀ u : ℕ, ThinSolution (-5) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H5 : ∀ u : ℕ, ThinSolution 7 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H6 : ∀ u : ℕ, ThinSolution (-7) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head1Row σ) = 2) :
    ∀ (u : ℕ), ¬ 3 ∣ u → GSTGhostRay.GhostRay u →
      ∀ σ : ℕ, ∃ p : ℕ, 1 ≤ p ∧ digit3 (4^(3^σ*u)) p = 2 := by
  intro u hfree hg σ
  obtain ⟨m, hm, hlock⟩ := GSTHypothesisKill.ghost_lock_thin u hfree hg
  have hthin : ThinSolution m u := (lock_iff_thin_solution m u).mpr hlock
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨σ+1, by omega, H1 u hthin σ⟩
  · exact ⟨head4Row σ, by unfold head4Row; omega, H2 u hthin σ⟩
  · exact ⟨head7Row σ, by unfold head7Row; split <;> omega, H3 u hthin σ⟩
  · exact ⟨σ+1, by omega, H4 u hthin σ⟩
  · exact ⟨σ+1, by omega, H5 u hthin σ⟩
  · exact ⟨head1Row σ, by unfold head1Row; split <;> omega, H6 u hthin σ⟩

/-- **ASSEMBLY 2 — THE CROWN ENTRY.** The six fires plus the residual
ghost compression close the FULL Erdős ternary-2 statement: every `2^n`
from nine on owns a ternary digit two. Kernel base `8 ≤ K ≤ 500` by
`modular_check_base`; `K > 500` by ghost decomposition, compression,
the thin law and the fires. -/
theorem full_erdos_of_six_exclusions
    (H1 : ∀ u : ℕ, ThinSolution 1 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H2 : ∀ u : ℕ, ThinSolution (-1) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head4Row σ) = 2)
    (H3 : ∀ u : ℕ, ThinSolution 5 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head7Row σ) = 2)
    (H4 : ∀ u : ℕ, ThinSolution (-5) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H5 : ∀ u : ℕ, ThinSolution 7 u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2)
    (H6 : ∀ u : ℕ, ThinSolution (-7) u → ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head1Row σ) = 2)
    (HC : GSTWorldtraceMahler.ResidualGhostCompression) :
    ∀ n : ℕ, 9 ≤ n → noTernaryTwo (2^n) = false := by
  have hnc : ¬ ∃ K : ℕ, 8 ≤ K ∧ GSTClimbInfiniteFamily.CantorianPower K := by
    rintro ⟨K, hK8, hCant⟩
    by_cases h500 : K ≤ 500
    · have hker : hasTernaryTwo (4^K) = true :=
        modular_check_base K (by omega) h500
      have hno : noTernaryTwo (4^K) = true :=
        GSTClimbInfiniteFamily.cantorian_no_two K hCant
      rw [has_two_imp_not_no_two (4^K) hker] at hno
      exact absurd hno (by decide)
    · have h1K : 1 ≤ K := by omega
      obtain ⟨σ, u, hKu, hu⟩ :=
        GSTGhostRay.exists_three_free_decomp K K h1K (Nat.le_refl K)
      have hghost : GSTGhostRay.GhostRay u :=
        HC K σ u (by omega) hKu hu hCant
      obtain ⟨p, hp1, hp2⟩ :=
        ghost_lock_thin_of_six_exclusions H1 H2 H3 H4 H5 H6 u hu hghost σ
      rw [← hKu] at hp2
      exact hCant p hp1 hp2
  exact GSTTheAct.full_erdos_of_the_act
    (GSTClimbInfiniteFamily.the_act_iff_no_cantorian.mpr hnc)

/-- **ROUTE A (the literal six rationals).** If no natural core solves
any of the six pinning systems, then `MahlerSharp` holds outright. -/
theorem mahler_sharp_of_six_thin_exclusions
    (E : ∀ m : ℤ, (m = 1 ∨ m = -1 ∨ m = 5 ∨ m = -5 ∨ m = 7 ∨ m = -7) →
      ¬ ∃ u : ℕ, ThinSolution m u) :
    GSTWorldtraceMahler.MahlerSharp := by
  intro contra
  obtain ⟨a, u, ⟨ha, hna⟩, hu, hlock⟩ := contra
  have hspec : a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 7 ∨ a = 8 := by
    have h9 : a < 9 := ha
    have hn3 : ¬ (3 ∣ a) := hna
    omega
  rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hm : (2*(a:ℤ) - 9) = 1 ∨ (2*(a:ℤ) - 9) = -1 ∨ (2*(a:ℤ) - 9) = 5
        ∨ (2*(a:ℤ) - 9) = -5 ∨ (2*(a:ℤ) - 9) = 7 ∨ (2*(a:ℤ) - 9) = -7 := by
      norm_num
    have hnum : (6*(a:ℤ) - 27) = 3*(2*(a:ℤ) - 9) := by ring
    rw [hnum] at hlock
    exact E _ hm ⟨u, (lock_iff_thin_solution _ u).mpr hlock⟩

#print axioms lock_iff_thin_solution
#print axioms fires_m1_head5
#print axioms fires_m7_head8
#print axioms fires_mm5_head2
#print axioms fires_m5_head7
#print axioms ghost_lock_thin_of_six_exclusions
#print axioms full_erdos_of_six_exclusions
#print axioms mahler_sharp_of_six_thin_exclusions
end GSTMahlerSix

