/-
rA18d_mahler.lean — SELECTOR ROUND r18d — THE WORLDTRACE–MAHLER RELATIVE-PRECISION THEORY, THE
RIGIDITY OF THE LOCK AND THE PAIR-READ LAWS IN CORE LEAN (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1a_roof`, `r1b_runs`, `r1d_statement`,
`r4d_element`, `r5b_order`, `r7b_modpow`, `r8c_omegatail`, `r9a_crown`, `rA10a_climb`,
`rA11a_ustar`, `rA13a_stream`, `rA14b_climbfamily`, `rA15a_tower`, `rA16a_sixexclusions`, all of
them earlier lane modules).  No placeholders, no new axioms, no kernel-bypass tactics, no
`exponentiation.threshold` option.  Kernel evaluation (`decide`) only on closed constants with small
powers; the one receipt with a large exponent is read through the modular arithmetic of the lane
(`R7B.digitMod`), never by forming the power.

This file ports `GSTWorldtraceMahlerRelativePrecision.lean` (the worldtrace head, the pure-integer
witness, the relative lock, the Mahler input, the scaled compression, the chain and the crown) and
the pair-read and descent-engine sections 6–8 of `GSTWorldtraceArithmetic.lean` to the lane, and
adds the rigidity law of the lock.  The monolith's `GSTTowerFire.c s` is the cascade unit `e s` of
`spine.lean` (`R8C.lteCoeff_eq`), its `digit3 x p` is `d p x`, its `CantorianPower K` is
`R4D.Shadow K` (`R14B.cantorian_iff_shadow`), its ghost ray is `R16A.GhostRay`, its residual ghost
compression is `R16A.ResidualGhostCompression`, its `the_act` is `R10A.EvenLoud` and its tail is
`R8C.TailF`.

Contents.
  Part 0 — integer and division helpers: the cast of a power, divisibility of powers, a natural
    congruence as an integer divisibility, the unit law (`three_pow_dvd_of_unit`) and the division
    through a remainder below the divisor (`div_of_lt_rem`).
  Part 1 — the two slots.  `worldtraceHead`, `worldtraceWitness`, `RelativeLock`, the two named
    hypotheses `MahlerSharp` and `ScaledCompression`; proved: the witness factor and baseline, the
    ghost lock `ghost_implies_relative_lock` (through the lane's ghost congruence `R16A.ghost_congr`
    and the cube-lift identity `pow4_3s_eq` of `e`), `scaled_compression_of_residual_ghost`,
    `worldtraceHead_admissible`, `mahler_excludes_relative_lock`, the fracture theorems, the
    extinction above the kernel base, the Cantorian set form, `gate_of_mahler_and_compression` and
    the crown `mahler_crown` (no Cantorian power above 8, every K ≥ 8 fires, the act, `R8C.TailF`,
    `R1D.ErdosTernary2`).
  Part 2 — the rigidity of the lock (new law): `lock_rigid`, at most one three-free core per head,
    and `MahlerSharp` says that none is locked.
  Part 3 — the pair-read laws in the lane's digits: `pair_read_formula` (through
    `R13A.spine_window_read_all` and the stabilization `R11A.e_congr_mod`), `pair_residue_mod27`,
    `digit3_row_two_of_residue`, `pair_read_fire_general`, `pair_read_fire`, the two demo families,
    the kills in the lane's dictionary, the descent engine (`top_split`, `window_congr`,
    `window_row_two`) and the three receipts.
  Part 4 — the refuted forms with their smallest counterexamples.

REFUTED FORMS (exact arithmetic, `../scripts/r18d_check.py`).
  * `top_split` and `window_congr` need no hypothesis `K < 3 ^ (H + 1)` (the cubic and higher terms
    of the binomial expansion are multiples of `3 ^ (3 H + 3)`, hence of `3 ^ (2 H + 2)`); the
    monolith's hypotheses are dropped here.
  * `window_congr` at the next row `r = 2 H + 2` is false: smallest counterexample `(K, H) = (6, 1)`
    (`refuted_window_extension`).
  * `window_row_two` at `H = 0` is false: smallest counterexample `(K, H) = (2, 0)`
    (`refuted_window_row_two_zero`).
  * `pair_read_formula` without the roof `4 ^ T < 3 ^ (j + 2)` is false: smallest counterexample
    `(T, u, j) = (3, 1, 1)` (`refuted_pair_read_without_roof`).
  * the fire family `u ∈ {1, 4, 7}` is not the class `u ≡ 1 [3]`: smallest counterexample
    `(u, j) = (10, 4)` (`refuted_fire_mod_three_class`).
  * the automatic baseline `3 ^ (s + 1)` of the witness is sharp: `3 ^ (s + 3) ∣ W u s` fails at
    `(u, s) = (1, 0)`, where `W 1 0 = -9`.
-/

import spine
import quiet_tree
import r1a_roof
import r1b_runs
import r1d_statement
import r4d_element
import r5b_order
import r7b_modpow
import r8c_omegatail
import r9a_crown
import rA10a_climb
import rA11a_ustar
import rA13a_stream
import rA14b_climbfamily
import rA15a_tower
import rA16a_sixexclusions

namespace R18D

/-! ### Part 0 — integer and division helpers -/

/-- The cast of a power is the power of the cast (core's `Int.natCast_pow`). -/
theorem int_cast_pow (m n : Nat) : ((m ^ n : Nat) : Int) = (m : Int) ^ n := Int.natCast_pow m n

/-- Divisibility of powers of a fixed integer base: `b ^ m ∣ b ^ n` when `m ≤ n`. -/
theorem int_pow_dvd_pow (b : Int) {m n : Nat} (h : m ≤ n) : b ^ m ∣ b ^ n :=
  ⟨b ^ (n - m), by rw [← Int.pow_add]; congr 1; omega⟩

/-- A congruence `A % N = B % N` of natural numbers is the integer divisibility `↑N ∣ ↑A - ↑B`. -/
theorem int_dvd_of_mod_eq {A B N : Nat} (h : A % N = B % N) :
    ((N : Nat) : Int) ∣ ((A : Nat) : Int) - ((B : Nat) : Int) := by
  have e1 : ((A : Nat) : Int) = ((N * (A / N) + A % N : Nat) : Int) := by rw [Nat.div_add_mod]
  have e2 : ((B : Nat) : Int) = ((N * (B / N) + B % N : Nat) : Int) := by rw [Nat.div_add_mod]
  simp only [Int.natCast_add, Int.natCast_mul] at e1 e2
  refine ⟨((A / N : Nat) : Int) - ((B / N : Nat) : Int), ?_⟩
  rw [e1, e2, h]
  simp only [Int.mul_sub]
  omega

/-- THE UNIT LAW.  A factor congruent to 1 or 2 modulo 3 is a unit: if `3 ^ k` divides `X * c`
then `3 ^ k` divides `X` (induction on `k`; the step cancels the factor 3 of `X`). -/
theorem three_pow_dvd_of_unit (k : Nat) {X c : Int} (hc : c % (3 : Int) = 1 ∨ c % (3 : Int) = 2)
    (h : (3 : Int) ^ k ∣ X * c) : (3 : Int) ^ k ∣ X := by
  induction k generalizing X with
  | zero => exact Int.one_dvd _
  | succ k ih =>
    obtain ⟨q, hq⟩ : ∃ q, q = c / 3 := ⟨_, rfl⟩
    have hdm : c % (3 : Int) + 3 * q = c := by
      have h := Int.emod_add_mul_ediv c 3
      rw [← hq] at h
      exact h
    have h3 : (3 : Int) ∣ X * c := by
      have h1 : (3 : Int) ^ 1 ∣ X * c :=
        Int.dvd_trans (int_pow_dvd_pow 3 (by omega : 1 ≤ k + 1)) h
      rwa [Int.pow_one] at h1
    have hX : (3 : Int) ∣ X := by
      rcases hc with h1 | h2
      · rw [h1] at hdm
        have heq : X * c = 3 * (X * q) + X := by
          rw [← hdm]
          simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_comm,
            Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm, Int.add_assoc] <;>
            omega
        rw [heq] at h3
        exact (Int.dvd_add_right (Int.dvd_mul_right 3 (X * q))).mp h3
      · rw [h2] at hdm
        have heq : X * c = 3 * (X * q) + 2 * X := by
          rw [← hdm]
          simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_comm,
            Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm, Int.add_assoc] <;>
            omega
        rw [heq] at h3
        have h2X : (3 : Int) ∣ 2 * X := (Int.dvd_add_right (Int.dvd_mul_right 3 (X * q))).mp h3
        have hsub := Int.dvd_sub (Int.dvd_mul_right 3 X) h2X
        have h32 : 3 * X - 2 * X = X := by omega
        rwa [h32] at hsub
    obtain ⟨Y, rfl⟩ := hX
    have hk : (3 : Int) ^ (k + 1) = (3 : Int) * (3 : Int) ^ k := (Int.pow_succ 3 k).trans (Int.mul_comm _ _)
    rw [hk] at h
    have h2 : (3 : Int) * (3 : Int) ^ k ∣ (3 : Int) * (Y * c) := by rw [← Int.mul_assoc]; exact h
    have hY := Int.dvd_of_mul_dvd_mul_left (by decide : (3 : Int) ≠ 0) h2
    have hY2 := ih hY
    rw [hk]
    exact Int.mul_dvd_mul_left 3 hY2

/-- Division through a remainder below the divisor: if `N = m * Q + R` with `R < m`, then `N / m`
is `Q` (the quotient and the remainder are unique). -/
theorem div_of_lt_rem (N m Q R : Nat) (hR : R < m) (h : N = m * Q + R) : N / m = Q := by
  have hpos : 0 < m := by omega
  have hdm : m * (N / m) + N % m = N := Nat.div_add_mod N m
  have hlt : N % m < m := Nat.mod_lt _ hpos
  rcases Nat.lt_or_ge (N / m) Q with h1 | h1
  · obtain ⟨k, hk⟩ : ∃ k, Q = N / m + 1 + k := ⟨Q - N / m - 1, by omega⟩
    rw [hk] at h
    have hm : m * (N / m + 1 + k) = m * (N / m) + m * (1 + k) := by nring
    rw [hm] at h
    have hle : m ≤ m * (1 + k) := Nat.le_mul_of_pos_right m (by omega : 0 < 1 + k)
    omega
  · rcases Nat.lt_or_ge Q (N / m) with h2 | h2
    · obtain ⟨k, hk⟩ : ∃ k, N / m = Q + 1 + k := ⟨N / m - Q - 1, by omega⟩
      rw [hk] at hdm
      have hm : m * (Q + 1 + k) = m * Q + m * (1 + k) := by nring
      rw [hm] at hdm
      have hle : m ≤ m * (1 + k) := Nat.le_mul_of_pos_right m (by omega : 0 < 1 + k)
      omega
    · omega

/-! ### Part 1 — the two slots: the witness, the lock, the Mahler input, the crown -/

/-- THE WORLDTRACE HEAD (the monolith's `worldtraceHead`): the residue of `e 1 * u` modulo 9,
`e 1 = 7`. -/
def worldtraceHead (u : Nat) : Nat := (e 1 * u) % 9

/-- THE PURE-INTEGER WITNESS (the monolith's `worldtraceWitness`):
`W_s (u) = 2 u (4 ^ (3 ^ s) - 1) - (6 · head (u) - 27) · 3 ^ s` over the integers. -/
def worldtraceWitness (u s : Nat) : Int :=
  2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1) - (6 * (worldtraceHead u : Int) - 27) * (3 : Int) ^ s

/-- THE RELATIVE LOCK (the monolith's `RelativeLock`): for every relative precision `q` there is a
depth `S` from which on the witness carries `q` powers of three above its automatic factor `3 ^ s`. -/
def RelativeLock (u : Nat) : Prop :=
  ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s → (3 : Int) ^ (s + q) ∣ worldtraceWitness u s

/-- THE MAHLER INPUT (the monolith's `MahlerSharp`; HYPOTHESIS): no admissible head `a < 9`,
`3 ∤ a`, and no three-free core `u` receive a relative lock. -/
def MahlerSharp : Prop :=
  ¬ ∃ a u : Nat, a < 9 ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ u ∧
    ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s →
      (3 : Int) ^ (s + q) ∣
        (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1) - (6 * (a : Int) - 27) * (3 : Int) ^ s)

/-- THE SCALED COMPRESSION (the monolith's `WorldtraceScaledCompression`, in the lane's shadow
vocabulary; HYPOTHESIS): every shadow above the kernel base has a relative lock at its three-free
core.  Weaker than the residual ghost compression `R16A.ResidualGhostCompression`
(`scaled_compression_of_residual_ghost`). -/
def ScaledCompression : Prop :=
  ∀ K σ u : Nat, 500 < K → K = 3 ^ σ * u → ¬ 3 ∣ u → R4D.Shadow K → RelativeLock u

/-- The head is a residue modulo 9. -/
theorem worldtraceHead_lt (u : Nat) : worldtraceHead u < 9 := Nat.mod_lt _ (by decide)

/-- The head of `u` is congruent to `u` modulo 3 (the unit `e 1 ≡ 1 [3]`). -/
theorem worldtraceHead_mod_three (u : Nat) : worldtraceHead u % 3 = u % 3 := by
  unfold worldtraceHead
  rw [Nat.mod_mod_of_dvd (e 1 * u) (by decide : 3 ∣ 9), Nat.mul_mod, e_mod_three]
  simp

/-- THE HEAD IS THE FIRST TWO U*-MULTIPLE DIGITS: `head u = D₀ + 3 · D₁`, where `D₀, D₁` are the
u*-multiple digits of `u` in columns 0 and 1 (`R11A.uStarMulDigit`). -/
theorem worldtraceHead_eq (u : Nat) :
    worldtraceHead u = R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1 := by
  have h := R1B.mod_split (e 1 * u) 1
  have h9 : (3 : Nat) ^ (1 + 1) = 9 := by decide
  have h3 : (3 : Nat) ^ 1 = 3 := by decide
  rw [h9, h3] at h
  have hu3 : e 1 * u % 3 = u % 3 := by
    rw [Nat.mul_mod, e_mod_three]
    simp
  unfold worldtraceHead
  rw [h, hu3, R11A.uStarMulDigit_head]
  unfold R11A.uStarMulDigit
  rw [Nat.mul_comm u (e 1)]
  omega

/-- THE WITNESS FACTOR (the monolith's `worldtraceWitness_factor`).  The witness has the automatic
factor `3 ^ (s + 1)`: `W_s (u) = 3 ^ (s + 1) · (2 u e s - 2 · head u + 9)`; this is the cube-lift
identity `4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) · e s` of `e`. -/
theorem worldtraceWitness_factor (u s : Nat) :
    worldtraceWitness u s =
      (3 : Int) ^ (s + 1) * (2 * (u : Int) * (e s : Int) - 2 * (worldtraceHead u : Int) + 9) := by
  have h4 : (4 : Int) ^ (3 ^ s) = 1 + (3 : Int) ^ (s + 1) * ((e s : Nat) : Int) := by
    have h := pow4_3s_eq s
    have h' : ((4 ^ (3 ^ s) : Nat) : Int) = ((1 + 3 ^ (s + 1) * e s : Nat) : Int) := by rw [h]
    exact h'
  have hpow : (3 : Int) ^ (s + 1) = (3 : Int) ^ s * 3 := Int.pow_succ 3 s
  have hP : (4 : Int) ^ (3 ^ s) - 1 = (3 : Int) ^ s * 3 * ((e s : Nat) : Int) := by
    rw [h4, hpow]
    omega
  have h6 : (6 : Int) = 3 * 2 := rfl
  have h27 : (27 : Int) = 3 * 9 := rfl
  unfold worldtraceWitness
  rw [hP, hpow, h6, h27, Int.sub_mul, Int.mul_add, Int.mul_sub]
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
    Int.add_assoc] <;> omega

/-- THE BASELINE (the monolith's `worldtraceWitness_baseline`): the witness is divisible by
`3 ^ (s + 1)` for every core and every depth. -/
theorem worldtraceWitness_baseline (u s : Nat) : (3 : Int) ^ (s + 1) ∣ worldtraceWitness u s := by
  rw [worldtraceWitness_factor]
  exact Int.dvd_mul_right _ _

/-- THE GHOST LOCK (the monolith's `ghost_implies_relative_lock`).  A ghost ray carries every
relative precision from depth `max 2 q` on: the lane's ghost congruence `R16A.ghost_congr` says
`2 u e s + 9 ≡ 2 · head u [3 ^ (s + 1)]`, so the witness is divisible by `3 ^ (2 s + 2)`. -/
theorem ghost_implies_relative_lock (u : Nat) (hg : R16A.GhostRay u) : RelativeLock u := by
  intro q
  refine ⟨max 2 q, ?_⟩
  intro s hs
  have hg' := (R16A.ghostRay_iff u).mp hg
  have hcongr : (2 * u * e s + 9) % 3 ^ (s + 1) = (2 * worldtraceHead u) % 3 ^ (s + 1) := by
    have h := R16A.ghost_congr u hg' (s + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [worldtraceHead_eq]
    exact h
  have hdvd := int_dvd_of_mod_eq hcongr
  rw [worldtraceWitness_factor]
  have hpow : (3 : Int) ^ (s + q) ∣ (3 : Int) ^ (s + 1) * (3 : Int) ^ (q - 1) := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · rw [hq0]
      simp only [Nat.add_zero, Nat.zero_sub, Int.pow_zero, Int.mul_one]
      exact int_pow_dvd_pow 3 (by omega : s ≤ s + 1)
    · have hidx : s + q = s + 1 + (q - 1) := by omega
      have h1 : (3 : Int) ^ (s + 1 + (q - 1)) = (3 : Int) ^ (s + 1) * (3 : Int) ^ (q - 1) :=
        Int.pow_add _ _ _
      rw [hidx, h1]
      exact Int.dvd_refl _
  have hd : (3 : Int) ^ (q - 1) ∣ ((3 ^ (s + 1) : Nat) : Int) := by
    show (3 : Int) ^ (q - 1) ∣ (3 : Int) ^ (s + 1)
    exact int_pow_dvd_pow 3 (by omega : q - 1 ≤ s + 1)
  have hX : ((2 * u * e s + 9 : Nat) : Int) - ((2 * worldtraceHead u : Nat) : Int)
      = 2 * (u : Int) * (e s : Int) - 2 * (worldtraceHead u : Int) + 9 := by
    rw [Int.mul_assoc, ← Int.natCast_mul, Nat.mul_assoc]
    simp only [Int.natCast_add, Int.natCast_mul, Nat.ToInt.natCast_ofNat]
    omega
  have hstep : (3 : Int) ^ (s + 1) * (3 : Int) ^ (q - 1)
      ∣ (3 : Int) ^ (s + 1) * ((3 ^ (s + 1) : Nat) : Int) :=
    Int.mul_dvd_mul_left _ hd
  have hlast : (3 : Int) ^ (s + 1) * ((3 ^ (s + 1) : Nat) : Int)
      ∣ (3 : Int) ^ (s + 1) * (2 * (u : Int) * (e s : Int) - 2 * (worldtraceHead u : Int) + 9) :=
    Int.mul_dvd_mul_left _ (hX ▸ hdvd)
  exact Int.dvd_trans hpow (Int.dvd_trans hstep hlast)

/-- The residual ghost compression implies the scaled compression (the monolith's
`scaled_compression_of_residual_ghost`). -/
theorem scaled_compression_of_residual_ghost (H : R16A.ResidualGhostCompression) :
    ScaledCompression := by
  intro K σ u hK hKu hu hsh
  exact ghost_implies_relative_lock u (H K σ u hK hKu hu hsh)

/-- A three-free core's canonical head is an admissible Mahler head (the monolith's
`worldtraceHead_admissible`). -/
theorem worldtraceHead_admissible (u : Nat) (hu : ¬ 3 ∣ u) :
    worldtraceHead u < 9 ∧ ¬ 3 ∣ worldtraceHead u := by
  refine ⟨worldtraceHead_lt u, ?_⟩
  intro hc
  apply hu
  have h3 : worldtraceHead u % 3 = u % 3 := worldtraceHead_mod_three u
  have h0 : worldtraceHead u % 3 = 0 := Nat.mod_eq_zero_of_dvd hc
  rw [h0] at h3
  exact Nat.dvd_of_mod_eq_zero h3.symm

/-- `MahlerSharp` excludes the relative lock of every three-free core (the monolith's
`mahler_excludes_relative_lock`). -/
theorem mahler_excludes_relative_lock (H : MahlerSharp) (u : Nat) (hu : ¬ 3 ∣ u) :
    ¬ RelativeLock u := by
  intro hlock
  apply H
  refine ⟨worldtraceHead u, u, (worldtraceHead_admissible u hu).1, (worldtraceHead_admissible u hu).2,
    hu, ?_⟩
  intro q
  exact hlock q

theorem not_relative_lock_iff_fracture (u : Nat) :
    ¬ RelativeLock u ↔
      ∃ q : Nat, ∀ S : Nat, ∃ s : Nat, S ≤ s ∧ ¬ (3 : Int) ^ (s + q) ∣ worldtraceWitness u s := by
  constructor
  · intro h
    refine Classical.byContradiction fun hc => h ?_
    intro q
    have hne : ¬ ∀ S : Nat, ∃ s : Nat, S ≤ s ∧ ¬ (3 : Int) ^ (s + q) ∣ worldtraceWitness u s :=
      fun hall => hc ⟨q, hall⟩
    have hex : ∃ S : Nat, ∀ s : Nat, S ≤ s → (3 : Int) ^ (s + q) ∣ worldtraceWitness u s := by
      by_cases hex' : ∃ S : Nat, ∀ s : Nat, S ≤ s → (3 : Int) ^ (s + q) ∣ worldtraceWitness u s
      · exact hex'
      · exfalso
        apply hne
        intro S
        have hs : ¬ ∀ s : Nat, S ≤ s → (3 : Int) ^ (s + q) ∣ worldtraceWitness u s :=
          fun hall => hex' ⟨S, hall⟩
        rcases Classical.em (∃ s : Nat, S ≤ s ∧ ¬ (3 : Int) ^ (s + q) ∣ worldtraceWitness u s) with
          hex2 | hex2
        · exact hex2
        · exfalso
          apply hs
          intro s hS
          by_cases hP : (3 : Int) ^ (s + q) ∣ worldtraceWitness u s
          · exact hP
          · exact absurd ⟨s, hS, hP⟩ hex2
    obtain ⟨S, hS⟩ := hex
    exact ⟨S, hS⟩
  · intro ⟨q, hq⟩ hlock
    obtain ⟨S, hS⟩ := hlock q
    obtain ⟨s, hs1, hs2⟩ := hq S
    exact hs2 (hS s hs1)

/-- THE FRACTURE (the monolith's `worldtrace_mahler_fracture`): under `MahlerSharp` every
three-free core has a relative precision that fails arbitrarily far out. -/
theorem worldtrace_mahler_fracture (H : MahlerSharp) (u : Nat) (hu : ¬ 3 ∣ u) :
    ∃ q : Nat, ∀ S : Nat, ∃ s : Nat, S ≤ s ∧ ¬ (3 : Int) ^ (s + q) ∣ worldtraceWitness u s :=
  (not_relative_lock_iff_fracture u).mp (mahler_excludes_relative_lock H u hu)

/-- THE FRACTURE IS ABOVE THE BASELINE (the monolith's `worldtrace_mahler_fracture_ge_two`): the
failing relative precision is at least two, because `3 ^ (s + 1)` divides every witness. -/
theorem worldtrace_mahler_fracture_ge_two (H : MahlerSharp) (u : Nat) (hu : ¬ 3 ∣ u) :
    ∃ q : Nat, 2 ≤ q ∧ ∀ S : Nat, ∃ s : Nat, S ≤ s ∧ ¬ (3 : Int) ^ (s + q) ∣ worldtraceWitness u s := by
  obtain ⟨q, hq⟩ := worldtrace_mahler_fracture H u hu
  have hq2 : 2 ≤ q := by
    apply Classical.byContradiction
    intro hnot
    obtain ⟨s, _, hfail⟩ := hq 0
    apply hfail
    have hd : (3 : Int) ^ (s + q) ∣ (3 : Int) ^ (s + 1) := int_pow_dvd_pow 3 (by omega)
    exact Int.dvd_trans hd (worldtraceWitness_baseline u s)
  exact ⟨q, hq2, hq⟩

/-- THE EXTINCTION ABOVE THE KERNEL BASE (the monolith's `worldtrace_mahler_extinction`): scaled
compression forces a lock at the three-free core of every shadow above 500, and the Mahler input
excludes it. -/
theorem worldtrace_mahler_extinction (H : MahlerSharp) (HC : ScaledCompression) :
    ∀ K : Nat, 500 < K → ¬ R4D.Shadow K := by
  intro K hK hsh
  obtain ⟨hspec, hunit⟩ := v3_spec K (by omega)
  have hu : ¬ 3 ∣ K / 3 ^ v3 K := fun hc => hunit (Nat.mod_eq_zero_of_dvd hc)
  have hlock := HC K (v3 K) (K / 3 ^ v3 K) hK hspec hu hsh
  exact (mahler_excludes_relative_lock H _ hu) hlock

/-- NO CANTORIAN POWER ABOVE 8 (the monolith's `worldtrace_mahler_no_cantorian`): the kernel base
`R9A.loud_below_501` pays the exponents below 501 and the extinction pays the rest. -/
theorem worldtrace_mahler_no_cantorian (H : MahlerSharp) (HC : ScaledCompression) :
    ¬ ∃ K : Nat, 8 ≤ K ∧ R14B.CantorianPower K := by
  rintro ⟨K, hK8, hCant⟩
  have hsh : R4D.Shadow K := (R14B.cantorian_iff_shadow K).mp hCant
  rcases Nat.lt_or_ge K 501 with h500 | h500
  · exact R9A.loud_below_501 K (by omega) h500 hsh
  · exact worldtrace_mahler_extinction H HC K (by omega) hsh

/-- THE EXPONENT-AXIS FORM (the monolith's `worldtrace_mahler_kill_all`): the act — every exponent
from 8 on owns a digit 2. -/
theorem worldtrace_mahler_kill_all (H : MahlerSharp) (HC : ScaledCompression) : R10A.EvenLoud :=
  R14B.the_act_iff_no_cantorian.mpr (worldtrace_mahler_no_cantorian H HC)

/-- THE CANTORIAN SET FORM (through `R14B.cantorian_set_iff_erdos`): under the two hypotheses the
Cantorian powers are exactly 0, 1 and 4. -/
theorem cantorian_set_of_mahler (H : MahlerSharp) (HC : ScaledCompression) :
    ∀ m : Nat, R14B.CantorianPower m ↔ m = 0 ∨ m = 1 ∨ m = 4 := by
  have hnc := worldtrace_mahler_no_cantorian H HC
  intro m
  rcases Nat.lt_or_ge m 8 with hm | hm
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : m ≠ 2 := fun hc => R14B.not_cantorian_two (by rw [← hc]; exact h)
      have h3 : m ≠ 3 := fun hc => R14B.not_cantorian_three (by rw [← hc]; exact h)
      have h5 : m ≠ 5 := fun hc => R14B.not_cantorian_five (by rw [← hc]; exact h)
      have h6 : m ≠ 6 := fun hc => R14B.not_cantorian_six (by rw [← hc]; exact h)
      have h7 : m ≠ 7 := fun hc => R14B.not_cantorian_seven (by rw [← hc]; exact h)
      omega
    · rcases h with h0 | h1 | h4
      · rw [h0]; exact R14B.cantorian_zero
      · rw [h1]; exact R14B.cantorian_one
      · rw [h4]; exact R14B.cantorian_four
  · refine ⟨fun h => absurd ⟨m, hm, h⟩ hnc, fun h => ?_⟩
    rcases h with h0 | h1 | h4
    · exact absurd hm (by omega)
    · exact absurd hm (by omega)
    · exact absurd hm (by omega)

/-- THE GATE FROM THE TWO SLOTS: a shadow above 500 has a relative lock at its three-free core,
which the Mahler input excludes; the exponents 5 ≤ K < 501 are the lane's kernel base. -/
theorem gate_of_mahler_and_compression (H : MahlerSharp) (HC : ScaledCompression) :
    R1D.Gate := by
  rw [R9A.gate_iff_no_shadow]
  intro K hK
  by_cases h500 : K ≤ 500
  · exact R9A.loud_below_501 K hK (by omega)
  · exact worldtrace_mahler_extinction H HC K (by omega)

/-- THE CROWN (the monolith's `WorldtraceMahlerCrown`, with the lane's faces): the five terminal
faces of the monolith at once. -/
structure MahlerCrown : Prop where
  /-- no Cantorian exponent from 8 on -/
  noCantorian : ¬ ∃ K : Nat, 8 ≤ K ∧ R14B.CantorianPower K
  /-- every exponent from 8 on owns a digit 2 -/
  killAll : ∀ K : Nat, 8 ≤ K → ∃ p : Nat, d p (4 ^ K) = 2
  /-- the act of the monolith -/
  theAct : R10A.EvenLoud
  /-- the omega-shadow wave tail of the monolith -/
  tailF : R8C.TailF
  /-- the Erdős ternary-2 statement for the powers of two -/
  fullErdos : R1D.ErdosTernary2

/-- THE CROWN (the monolith's `worldtrace_mahler_relative_precision_crown`): the Mahler input and
the scaled compression give the crown. -/
theorem mahler_crown (H : MahlerSharp) (HC : ScaledCompression) : MahlerCrown := by
  have hnc := worldtrace_mahler_no_cantorian H HC
  have hAct : R10A.EvenLoud := R14B.the_act_iff_no_cantorian.mpr hnc
  have hTail : R8C.TailF := R14B.hTailF_of_no_cantorian hnc
  exact ⟨hnc, hAct, hAct, hTail, R1D.erdos_ternary_2_universal (gate_of_mahler_and_compression H HC)⟩

/-- The combined theory object of the monolith (`WorldtraceMahlerTheory`). -/
structure MahlerTheory : Prop where
  /-- the Mahler input -/
  mahler : MahlerSharp
  /-- the scaled compression -/
  compression : ScaledCompression

/-- The crown from the theory object (the monolith's `worldtrace_mahler_relative_precision_crown`). -/
theorem mahler_crown_of_theory (T : MahlerTheory) : MahlerCrown :=
  mahler_crown T.mahler T.compression

/-- The crown from the residual ghost compression (the monolith's
`worldtrace_mahler_crown_of_residual_ghost`): the ghost-geometric interface is converted into the
scaled arithmetic compression before the Mahler collision. -/
theorem mahler_crown_of_residual_ghost (H : MahlerSharp) (HC : R16A.ResidualGhostCompression) :
    MahlerCrown :=
  mahler_crown H (scaled_compression_of_residual_ghost HC)

/-! ### Part 2 — the rigidity of the lock -/

/-- THE RIGIDITY OF THE LOCK (new law).  Two locked cores with the same head coincide: the lock
pins `2 u (4 ^ (3 ^ s) - 1)` modulo `3 ^ (s + q)` for every `q`; comparing the two witnesses at the
same depth and precision gives `3 ^ (s + q) ∣ 2 (u - v) · 3 ^ (s + 1) · e s`, the unit `e s ≡ 1 [3]`
and the unit 2 drop out, so `3 ^ q ∣ u - v` for every `q`, hence `u = v`.  The three-free
hypothesis is not needed. -/
theorem lock_rigid (u v : Nat) (hu : RelativeLock u) (hv : RelativeLock v)
    (h : worldtraceHead u = worldtraceHead v) : u = v := by
  have key : ∀ k : Nat, (3 : Int) ^ k ∣ ((u : Nat) : Int) - ((v : Nat) : Int) := by
    intro k
    obtain ⟨Su, h1⟩ := hu (k + 1)
    obtain ⟨Sv, h2⟩ := hv (k + 1)
    have hs1 : (3 : Int) ^ (max Su Sv + (k + 1)) ∣ worldtraceWitness u (max Su Sv) :=
      h1 _ (Nat.le_max_left _ _)
    have hs2 : (3 : Int) ^ (max Su Sv + (k + 1)) ∣ worldtraceWitness v (max Su Sv) :=
      h2 _ (Nat.le_max_right _ _)
    have hsub := Int.dvd_sub hs1 hs2
    have hdiff : worldtraceWitness u (max Su Sv) - worldtraceWitness v (max Su Sv)
        = 2 * (((u : Nat) : Int) - ((v : Nat) : Int)) * ((4 : Int) ^ (3 ^ max Su Sv) - 1) := by
      unfold worldtraceWitness
      rw [h]
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
    rw [hdiff] at hsub
    have hfac : (4 : Int) ^ (3 ^ max Su Sv) - 1
        = (3 : Int) ^ (max Su Sv + 1) * ((e (max Su Sv) : Nat) : Int) := by
      have h4 : (4 : Int) ^ (3 ^ max Su Sv)
          = 1 + (3 : Int) ^ (max Su Sv + 1) * ((e (max Su Sv) : Nat) : Int) := by
        have h := pow4_3s_eq (max Su Sv)
        have h' : ((4 ^ (3 ^ max Su Sv) : Nat) : Int)
            = ((1 + 3 ^ (max Su Sv + 1) * e (max Su Sv) : Nat) : Int) := by rw [h]
        exact h'
      rw [h4]
      omega
    rw [hfac] at hsub
    have hpow : (3 : Int) ^ (max Su Sv + (k + 1))
        = (3 : Int) ^ (max Su Sv + 1) * (3 : Int) ^ k := by
      have hidx : max Su Sv + (k + 1) = max Su Sv + 1 + k := by omega
      rw [hidx, Int.pow_add]
    rw [hpow] at hsub
    have hmul : 2 * (((u : Nat) : Int) - ((v : Nat) : Int))
          * ((3 : Int) ^ (max Su Sv + 1) * ((e (max Su Sv) : Nat) : Int))
        = (3 : Int) ^ (max Su Sv + 1)
          * (2 * (((u : Nat) : Int) - ((v : Nat) : Int)) * ((e (max Su Sv) : Nat) : Int)) := by
      ac_rfl
    rw [hmul] at hsub
    have hcancel := Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero (by decide : (3 : Int) ≠ 0)) hsub
    have he1 : ((e (max Su Sv) : Nat) : Int) % (3 : Int) = 1 := by
      have h := Int.natCast_emod (e (max Su Sv)) 3
      rw [e_mod_three, Int.natCast_one] at h
      exact h.symm
    have htwo : (2 : Int) % (3 : Int) = 2 := by decide
    have hkey : (3 : Int) ^ k ∣ 2 * (((u : Nat) : Int) - ((v : Nat) : Int)) :=
      three_pow_dvd_of_unit k (Or.inl he1) hcancel
    have hkey2 : (3 : Int) ^ k ∣ (((u : Nat) : Int) - ((v : Nat) : Int)) * (2 : Int) := by
      rw [Int.mul_comm]
      exact hkey
    exact three_pow_dvd_of_unit k (Or.inr htwo) hkey2
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_ge u v with hlt | hge
  · have hd := key (v + 1)
    have hneg : ((u : Nat) : Int) - ((v : Nat) : Int) = -(((v - u : Nat) : Int)) := by
      rw [Int.natCast_sub (by omega : u ≤ v)]
      omega
    rw [hneg] at hd
    have hd' : ((3 ^ (v + 1) : Nat) : Int) ∣ ((v - u : Nat) : Int) := (Int.dvd_neg).mp hd
    have hnat : 3 ^ (v + 1) ∣ v - u := (Int.natCast_dvd_natCast).mp hd'
    have hpos : 0 < v - u := by omega
    have hle := Nat.le_of_dvd hpos hnat
    have h1 : v ≤ 3 ^ v := R14B.pow_ge_self v
    have h2 : 3 ^ v < 3 ^ (v + 1) := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : v < v + 1)
    omega
  · have hd := key (u + 1)
    rw [← Int.natCast_sub (by omega : v ≤ u)] at hd
    have hnat : 3 ^ (u + 1) ∣ u - v := (Int.natCast_dvd_natCast).mp hd
    have hpos : 0 < u - v := by omega
    have hle := Nat.le_of_dvd hpos hnat
    have h1 : u ≤ 3 ^ u := R14B.pow_ge_self u
    have h2 : 3 ^ u < 3 ^ (u + 1) := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : u < u + 1)
    omega

/-- AT MOST ONE THREE-FREE CORE PER HEAD IS LOCKED. -/
theorem lock_unique_per_head (u v : Nat) (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v)
    (hlu : RelativeLock u) (hlv : RelativeLock v) (h : worldtraceHead u = worldtraceHead v) :
    u = v :=
  lock_rigid u v hlu hlv h

/-- `MahlerSharp` says that no three-free core is locked. -/
theorem no_three_free_lock (H : MahlerSharp) : ¬ ∃ u : Nat, ¬ 3 ∣ u ∧ RelativeLock u :=
  fun ⟨u, hu, hlock⟩ => mahler_excludes_relative_lock H u hu hlock

/-! ### Part 3 — the pair-read laws in the lane's digits -/

/-- THE PAIR-READ FORMULA (the monolith's `pair_read_formula`).  For `1 ≤ j` and any trunk `T` with
`4 ^ T < 3 ^ (j + 2)`, row `j + 4` of `4 ^ (T + 3 ^ (j + 1) * u)` is row 2 of `4 ^ T * u * e (j + 1)`:
the spine window (`R13A.spine_window_read_all`) reads row `j + 4` as digit 2 of the u*-multiple
`u · 4 ^ T · u*`, and `e (j + 1) ≡ e 2 [27]` (`R11A.e_congr_mod`). -/
theorem pair_read_formula (T u j : Nat) (hj : 1 ≤ j) (hT : 4 ^ T < 3 ^ (j + 2)) :
    d (j + 4) (4 ^ (T + 3 ^ (j + 1) * u)) = d 2 (4 ^ T * u * e (j + 1)) := by
  have h := R13A.spine_window_read_all T (j + 1) u hT 2 (by omega)
  have hidx : j + 1 + 1 + 2 = j + 4 := by omega
  rw [hidx] at h
  have hst := R11A.e_congr_mod 2 (j + 1) (by omega)
  have hmod : (3 : Nat) ^ (2 + 1) = 27 := by decide
  rw [hmod] at hst
  have hprod : (4 ^ T * u * e (j + 1)) % 27 = (u * 4 ^ T * e 2) % 27 := by
    calc (4 ^ T * u * e (j + 1)) % 27 = ((4 ^ T * u) % 27) * (e (j + 1) % 27) % 27 :=
          Nat.mul_mod _ _ _
      _ = ((4 ^ T * u) % 27) * (e 2 % 27) % 27 := by rw [hst]
      _ = ((u * 4 ^ T) % 27) * (e 2 % 27) % 27 := by rw [Nat.mul_comm (4 ^ T) u]
      _ = (u * 4 ^ T * e 2) % 27 := (Nat.mul_mod _ _ _).symm
  unfold R11A.uStarMulDigit at h
  rw [h]
  refine digit_eq_of_mod (k := 3) (p := 2) (by omega) ?_
  rw [show (3 : Nat) ^ 3 = 27 from rfl]
  exact hprod.symm

/-- THE PAIR-READ RESIDUE (the monolith's `pair_residue_mod27`): `e (j + 1) ≡ 16 [27]` for `j ≥ 2`
(`R5B.e_mod_27`), so the read product reduces to `4 ^ T * u * 16`. -/
theorem pair_residue_mod27 (T u j : Nat) (hj : 2 ≤ j) :
    (4 ^ T * u * e (j + 1)) % 27 = (4 ^ T * u * 16) % 27 := by
  have hst : e (j + 1) % 27 = 16 := R5B.e_mod_27 (j + 1) (by omega)
  calc (4 ^ T * u * e (j + 1)) % 27 = ((4 ^ T * u) % 27) * (e (j + 1) % 27) % 27 :=
        Nat.mul_mod _ _ _
    _ = ((4 ^ T * u) % 27) * (16 % 27) % 27 := by rw [hst]
    _ = (4 ^ T * u * 16) % 27 := (Nat.mul_mod _ _ _).symm

/-- THE ROW-TWO READ FROM THE KILL ZONE (the monolith's `digit3_row_two_of_residue`): a number
whose residue modulo 27 is at least 18 has digit 2 in row 2. -/
theorem digit3_row_two_of_residue (x : Nat) (hx : 18 ≤ x % 27) : d 2 x = 2 := by
  have h := R1B.mod_split x 2
  have hlt : x % 27 < 27 := Nat.mod_lt _ (by decide)
  have h9 : x % 3 ^ 2 < 9 := Nat.mod_lt _ (by decide)
  have hd : d 2 x < 3 := digit_lt 2 x
  have hpow : (3 : Nat) ^ (2 + 1) = 27 := by decide
  have hpow2 : (3 : Nat) ^ 2 = 9 := by decide
  rw [hpow] at h
  rw [hpow2] at h9
  omega

/-- THE GENERAL TRUNK-UNIFORM FIRE (the monolith's `pair_read_fire_general`): any trunk `T`, any
branch `u`: when the residue `(4 ^ T * u * 16) % 27` lies in the kill zone (`18 ≤ residue`), the
exponent `T + 3 ^ (j + 1) * u` fires at row `j + 4`. -/
theorem pair_read_fire_general (T u j : Nat) (hj : 4 ≤ j) (hT : 4 ^ T < 3 ^ (j + 2))
    (hkill : 18 ≤ (4 ^ T * u * 16) % 27) :
    d (j + 4) (4 ^ (T + 3 ^ (j + 1) * u)) = 2 := by
  rw [pair_read_formula T u j (by omega) hT]
  have hcongr : (4 ^ T * u * e (j + 1)) % 27 = (4 ^ T * u * 16) % 27 :=
    pair_residue_mod27 T u j (by omega)
  have hd2 : d 2 (4 ^ T * u * e (j + 1)) = d 2 (4 ^ T * u * 16) :=
    digit_eq_of_mod (k := 3) (p := 2) (by omega)
      (by rw [show (3 : Nat) ^ 3 = 27 from rfl]; exact hcongr)
  rw [hd2]
  exact digit3_row_two_of_residue _ hkill

/-- THE PAIR-READ FIRE (the monolith's `pair_read_fire`): the family `K = 4 + 3 ^ (j + 1) · u` with
`j ≥ 4` and `u ∈ {1, 4, 7}` fires at row `j + 4` (the trunk `4 ^ 4 = 256 ≡ 13 [27]` gives the kill
residues 19, 22, 25). -/
theorem pair_read_fire (u j : Nat) (hj : 4 ≤ j) (hu : u = 1 ∨ u = 4 ∨ u = 7) :
    d (j + 4) (4 ^ (4 + 3 ^ (j + 1) * u)) = 2 := by
  have h6 : (3 : Nat) ^ 6 ≤ 3 ^ (j + 2) := R1A.three_pow_le (by omega)
  have hT : (4 : Nat) ^ 4 < 3 ^ (j + 2) := by
    have h729 : (3 : Nat) ^ 6 = 729 := by decide
    have h256 : (4 : Nat) ^ 4 = 256 := by decide
    omega
  rcases hu with rfl | rfl | rfl
  · exact pair_read_fire_general 4 1 j hj hT (by decide)
  · exact pair_read_fire_general 4 4 j hj hT (by decide)
  · exact pair_read_fire_general 4 7 j hj hT (by decide)

/-- The kill in the lane's dictionary: a digit 2 in any column makes `noTernaryTwo` answer `false`
(`R1D.noTernaryTwo_false_iff`). -/
theorem no22_of_digit_two (K p : Nat) (h : d p (4 ^ K) = 2) : R1D.noTernaryTwo (4 ^ K) = false :=
  (R1D.noTernaryTwo_false_iff (4 ^ K)).mpr ⟨p, h⟩

/-- The kill of the pair-read family (the monolith's `no22_of_pair_read`). -/
theorem no22_of_pair_read (u j : Nat) (hj : 4 ≤ j) (hu : u = 1 ∨ u = 4 ∨ u = 7) :
    R1D.noTernaryTwo (4 ^ (4 + 3 ^ (j + 1) * u)) = false :=
  no22_of_digit_two _ _ (pair_read_fire u j hj hu)

/-- The kill of the general trunk-uniform fire (the monolith's `no22_of_pair_read_general`). -/
theorem no22_of_pair_read_general (T u j : Nat) (hj : 4 ≤ j) (hT : 4 ^ T < 3 ^ (j + 2))
    (hkill : 18 ≤ (4 ^ T * u * 16) % 27) :
    R1D.noTernaryTwo (4 ^ (T + 3 ^ (j + 1) * u)) = false :=
  no22_of_digit_two _ _ (pair_read_fire_general T u j hj hT hkill)

/-- SECOND FAMILY (the monolith's `pair_read_fire_demo_two`): the trunk-13 class with a single deep
branch fires at row `j + 4` for every `j ≥ 15` (`4 ^ 13 ≡ 13 [27]`, kill residue `19`). -/
theorem pair_read_fire_demo_two (j : Nat) (hj : 15 ≤ j) :
    d (j + 4) (4 ^ (13 + 3 ^ (j + 1))) = 2 := by
  have h17 : (3 : Nat) ^ 17 ≤ 3 ^ (j + 2) := R1A.three_pow_le (by omega)
  have h4 : (4 : Nat) ^ 13 < (3 : Nat) ^ 17 := by decide
  have hgen := pair_read_fire_general 13 1 j (by omega) (by omega) (by decide)
  rw [Nat.mul_one] at hgen
  exact hgen

/-- THIRD FAMILY (the monolith's `pair_read_fire_demo_three`): the trunk-10 class with the branch
`u = 2` fires at row `j + 4` for every `j ≥ 11` (`4 ^ 10 ≡ 4 [27]`, kill residue `20`). -/
theorem pair_read_fire_demo_three (j : Nat) (hj : 11 ≤ j) :
    d (j + 4) (4 ^ (10 + 3 ^ (j + 1) * 2)) = 2 := by
  have h13 : (3 : Nat) ^ 13 ≤ 3 ^ (j + 2) := R1A.three_pow_le (by omega)
  have h4 : (4 : Nat) ^ 10 < (3 : Nat) ^ 13 := by decide
  exact pair_read_fire_general 10 2 j (by omega) (by omega) (by decide)

/-- THE PAIR-READ RECEIPT (the monolith's `the_pair_read_receipt`): the formula, the fire family
and the kill. -/
theorem the_pair_read_receipt :
    (∀ T u j : Nat, 1 ≤ j → 4 ^ T < 3 ^ (j + 2) →
      d (j + 4) (4 ^ (T + 3 ^ (j + 1) * u)) = d 2 (4 ^ T * u * e (j + 1))) ∧
    (∀ u j : Nat, 4 ≤ j → (u = 1 ∨ u = 4 ∨ u = 7) →
      d (j + 4) (4 ^ (4 + 3 ^ (j + 1) * u)) = 2) ∧
    (∀ u j : Nat, 4 ≤ j → (u = 1 ∨ u = 4 ∨ u = 7) →
      R1D.noTernaryTwo (4 ^ (4 + 3 ^ (j + 1) * u)) = false) :=
  ⟨pair_read_formula, pair_read_fire, no22_of_pair_read⟩

/-- THE GENERAL FIRE RECEIPT (the monolith's `the_general_fire_receipt`): the residue transfer, the
row-two kill-zone read, the general fire, its kill and the two demo families. -/
theorem the_general_fire_receipt :
    (∀ T u j : Nat, 2 ≤ j → (4 ^ T * u * e (j + 1)) % 27 = (4 ^ T * u * 16) % 27) ∧
    (∀ x : Nat, 18 ≤ x % 27 → d 2 x = 2) ∧
    (∀ T u j : Nat, 4 ≤ j → 4 ^ T < 3 ^ (j + 2) → 18 ≤ (4 ^ T * u * 16) % 27 →
      d (j + 4) (4 ^ (T + 3 ^ (j + 1) * u)) = 2) ∧
    (∀ T u j : Nat, 4 ≤ j → 4 ^ T < 3 ^ (j + 2) → 18 ≤ (4 ^ T * u * 16) % 27 →
      R1D.noTernaryTwo (4 ^ (T + 3 ^ (j + 1) * u)) = false) ∧
    (∀ j : Nat, 15 ≤ j → d (j + 4) (4 ^ (13 + 3 ^ (j + 1))) = 2) ∧
    (∀ j : Nat, 11 ≤ j → d (j + 4) (4 ^ (10 + 3 ^ (j + 1) * 2)) = 2) :=
  ⟨pair_residue_mod27, digit3_row_two_of_residue, pair_read_fire_general,
    no22_of_pair_read_general, pair_read_fire_demo_two, pair_read_fire_demo_three⟩

/-- THE EXACT TOP SPLIT (the monolith's `top_split`, without its hypothesis): for every exponent
`K` with top block `r = K % 3 ^ H` and top trit `t = K / 3 ^ H`, `4 ^ K = 4 ^ r + 3 ^ (H + 1) ·
(t · e H · 4 ^ r + 3 ^ (H + 1) · Y)` for some `Y` (the quadratic decomposition `four_pow_K_decomp`
of `spine.lean`; the higher terms are multiples of `3 ^ (2 H + 2)`). -/
theorem top_split (K H : Nat) :
    ∃ Y : Nat, 4 ^ K = 4 ^ (K % 3 ^ H)
      + 3 ^ (H + 1) * ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H) + 3 ^ (H + 1) * Y) := by
  obtain ⟨c, hc⟩ := four_pow_K_decomp (K % 3 ^ H) (K / 3 ^ H) H
  have hsplit : K % 3 ^ H + 3 ^ H * (K / 3 ^ H) = K := Nat.mod_add_div K (3 ^ H)
  rw [hsplit] at hc
  refine ⟨4 ^ (K % 3 ^ H) * q (K / 3 ^ H) * e H * e H
    + 3 ^ (H + 1) * (4 ^ (K % 3 ^ H) * (e H * e H * e H) * c), ?_⟩
  rw [hc]
  have hpow : 3 ^ (2 * H + 2) = 3 ^ (H + 1) * 3 ^ (H + 1) := (pow3_sq H).symm
  rw [hpow]
  nring

/-- THE ADDITION WINDOW (the monolith's `window_congr`, without its hypothesis): below row
`2 H + 2` the digits of `4 ^ K` are the digits of the two-term sum `4 ^ r + 3 ^ (H + 1) · X` with
`X = t · e H · 4 ^ r`; the dead tail of the top split is invisible there. -/
theorem window_congr (K H r : Nat) (hr : r + 1 ≤ 2 * H + 2) :
    d r (4 ^ K) = d r (4 ^ (K % 3 ^ H) + 3 ^ (H + 1) * ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H))) := by
  obtain ⟨Y, hY⟩ := top_split K H
  apply digit_eq_of_mod (k := r + 1) (p := r) (Nat.le_refl _)
  rw [hY, Nat.mul_add]
  have hpow : 3 ^ (H + 1) * 3 ^ (H + 1) = 3 ^ (2 * H + 2) := pow3_sq H
  have hdvd : 3 ^ (r + 1) ∣ 3 ^ (H + 1) * (3 ^ (H + 1) * Y) := by
    rw [← Nat.mul_assoc, hpow]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 hr) Y
  obtain ⟨w, hw⟩ := hdvd
  rw [hw, ← Nat.add_assoc]
  exact Nat.add_mul_mod_self_left _ _ _

/-- Pure algebra of the addition window: `A + P · X` with `A = Q · a₂ + (P · a₁ + a₀)`,
`X = 3 · x₃ + t`, `a₁ + t = 3 · c + rem` and `Q = P · 3` is `Q · (a₂ + x₃ + c) + (P · rem + a₀)`. -/
theorem window_algebra (A P Q X a2 a1 a0 x3 t c rem : Nat)
    (hA : A = Q * a2 + (P * a1 + a0)) (hX : X = 3 * x3 + t) (hq : a1 + t = 3 * c + rem)
    (hQ : Q = P * 3) :
    A + P * X = Q * (a2 + x3 + c) + (P * rem + a0) := by
  calc A + P * X = (Q * a2 + (P * a1 + a0)) + P * (3 * x3 + t) := by rw [hA, hX]
    _ = P * 3 * a2 + P * 3 * x3 + P * (a1 + t) + a0 := by rw [hQ]; nring
    _ = P * 3 * a2 + P * 3 * x3 + P * (3 * c + rem) + a0 := by rw [hq]
    _ = Q * (a2 + x3 + c) + (P * rem + a0) := by rw [hQ]; nring

/-- THE ROW-`(H + 2)` WINDOW LAW (the monolith's `window_row_two`): digit `H + 2` of `4 ^ K` is the
trunk's own digit at that row, plus the first trit of the branch factor `X = t · e H · 4 ^ r`, plus
the carry of row `H + 1` — a pure base-3 addition read (`t = K / 3 ^ H < 3`). -/
theorem window_row_two (K H : Nat) (hH : 1 ≤ H) (hK : K < 3 ^ (H + 1)) :
    d (H + 2) (4 ^ K)
      = (d (H + 2) (4 ^ (K % 3 ^ H)) + ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H)) / 3 % 3
          + (d (H + 1) (4 ^ (K % 3 ^ H)) + K / 3 ^ H) / 3) % 3 := by
  have ht : K / 3 ^ H < 3 := by
    have hp : 3 ^ (H + 1) = 3 ^ H * 3 := Nat.pow_succ 3 H
    rw [hp] at hK
    have hd := Nat.mod_add_div K (3 ^ H)
    rcases Nat.lt_or_ge (K / 3 ^ H) 3 with hc | hc
    · exact hc
    · exfalso
      have hle : 3 ^ H * 3 ≤ 3 ^ H * (K / 3 ^ H) := Nat.mul_le_mul_left _ (by omega)
      omega
  have hx3 : (K / 3 ^ H * e H * 4 ^ (K % 3 ^ H)) % 3 = K / 3 ^ H := by
    calc (K / 3 ^ H * e H * 4 ^ (K % 3 ^ H)) % 3
        = ((K / 3 ^ H * e H) % 3) * (4 ^ (K % 3 ^ H) % 3) % 3 := Nat.mul_mod _ _ _
      _ = ((K / 3 ^ H * e H) % 3) * 1 % 3 := by rw [pow4_mod_three]
      _ = ((K / 3 ^ H) % 3 * (e H % 3) % 3) * 1 % 3 := by rw [Nat.mul_mod (K / 3 ^ H) (e H) 3]
      _ = ((K / 3 ^ H) % 3 * 1 % 3) * 1 % 3 := by rw [e_mod_three]
      _ = (K / 3 ^ H) % 3 := by simp only [Nat.mul_one, Nat.mod_mod]
      _ = K / 3 ^ H := Nat.mod_eq_of_lt ht
  rw [window_congr K H (H + 2) (by omega)]
  unfold d
  have hpow : (3 : Nat) ^ (H + 2) = 3 ^ (H + 1) * 3 := by
    have h1 : 3 ^ (H + 2) = 3 ^ H * 3 ^ 2 := Nat.pow_add 3 H 2
    have h2 : 3 ^ (H + 1) = 3 ^ H * 3 := Nat.pow_succ 3 H
    have h3 : (3 : Nat) ^ 2 = 9 := by decide
    rw [h1, h2, h3, Nat.mul_assoc]
  have hA2 : 4 ^ (K % 3 ^ H)
      = 3 ^ (H + 2) * (4 ^ (K % 3 ^ H) / 3 ^ (H + 2)) + 4 ^ (K % 3 ^ H) % 3 ^ (H + 2) :=
    (Nat.div_add_mod _ _).symm
  have hA1 : 4 ^ (K % 3 ^ H) % 3 ^ (H + 2)
      = 3 ^ (H + 1) * (4 ^ (K % 3 ^ H) % 3 ^ (H + 2) / 3 ^ (H + 1))
        + 4 ^ (K % 3 ^ H) % 3 ^ (H + 1) := by
    have h := Nat.div_add_mod (4 ^ (K % 3 ^ H) % 3 ^ (H + 2)) (3 ^ (H + 1))
    have h2 : (4 ^ (K % 3 ^ H) % 3 ^ (H + 2)) % 3 ^ (H + 1) = 4 ^ (K % 3 ^ H) % 3 ^ (H + 1) :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : H + 1 ≤ H + 2))
    rw [h2] at h
    exact h.symm
  have hd1 : 4 ^ (K % 3 ^ H) % 3 ^ (H + 2) / 3 ^ (H + 1)
      = 4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 := by
    have h := R15A.window_digit (4 ^ (K % 3 ^ H)) (H + 1)
    have hidx : H + 1 + 1 = H + 2 := rfl
    rw [hidx] at h
    unfold d at h
    exact h
  have hX : K / 3 ^ H * e H * 4 ^ (K % 3 ^ H)
      = 3 * ((K / 3 ^ H * e H * 4 ^ (K % 3 ^ H)) / 3) + K / 3 ^ H := by
    have h := Nat.div_add_mod (K / 3 ^ H * e H * 4 ^ (K % 3 ^ H)) 3
    rw [hx3] at h
    exact h.symm
  have hq : 4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H
      = 3 * ((4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) / 3)
        + (4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) % 3 :=
    (Nat.div_add_mod _ _).symm
  have hRlt : 3 ^ (H + 1) * ((4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) % 3)
      + 4 ^ (K % 3 ^ H) % 3 ^ (H + 1) < 3 ^ (H + 2) := by
    have h1 : (4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) % 3 < 3 := Nat.mod_lt _ (by decide)
    have h2 : 4 ^ (K % 3 ^ H) % 3 ^ (H + 1) < 3 ^ (H + 1) := Nat.mod_lt _ (three_pow_pos _)
    have hle : 3 ^ (H + 1) * ((4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) % 3)
        ≤ 3 ^ (H + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
    rw [hpow]
    omega
  have hA2' : 4 ^ (K % 3 ^ H) = 3 ^ (H + 2) * (4 ^ (K % 3 ^ H) / 3 ^ (H + 2))
      + (3 ^ (H + 1) * (4 ^ (K % 3 ^ H) % 3 ^ (H + 2) / 3 ^ (H + 1))
        + 4 ^ (K % 3 ^ H) % 3 ^ (H + 1)) := by
    rw [← hA1]
    exact hA2
  have hq' : 4 ^ (K % 3 ^ H) % 3 ^ (H + 2) / 3 ^ (H + 1) + K / 3 ^ H
      = 3 * ((4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) / 3)
        + (4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) % 3 := by
    rw [hd1]
    exact hq
  have hN : 4 ^ (K % 3 ^ H) + 3 ^ (H + 1) * (K / 3 ^ H * e H * 4 ^ (K % 3 ^ H))
      = 3 ^ (H + 2) * (4 ^ (K % 3 ^ H) / 3 ^ (H + 2)
          + (K / 3 ^ H * e H * 4 ^ (K % 3 ^ H)) / 3
          + (4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) / 3)
        + (3 ^ (H + 1) * ((4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) % 3)
          + 4 ^ (K % 3 ^ H) % 3 ^ (H + 1)) :=
    window_algebra (4 ^ (K % 3 ^ H)) (3 ^ (H + 1)) (3 ^ (H + 2)) (K / 3 ^ H * e H * 4 ^ (K % 3 ^ H))
      (4 ^ (K % 3 ^ H) / 3 ^ (H + 2)) (4 ^ (K % 3 ^ H) % 3 ^ (H + 2) / 3 ^ (H + 1))
      (4 ^ (K % 3 ^ H) % 3 ^ (H + 1)) ((K / 3 ^ H * e H * 4 ^ (K % 3 ^ H)) / 3) (K / 3 ^ H)
      ((4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) / 3)
      ((4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) % 3) hA2' hX hq' hpow
  have hdiv : (4 ^ (K % 3 ^ H) + 3 ^ (H + 1) * (K / 3 ^ H * e H * 4 ^ (K % 3 ^ H))) / 3 ^ (H + 2)
      = 4 ^ (K % 3 ^ H) / 3 ^ (H + 2) + (K / 3 ^ H * e H * 4 ^ (K % 3 ^ H)) / 3
        + (4 ^ (K % 3 ^ H) / 3 ^ (H + 1) % 3 + K / 3 ^ H) / 3 :=
    div_of_lt_rem _ _ _ _ hRlt hN
  rw [hdiv]
  omega

/-- THE DESCENT ENGINE RECEIPT (the monolith's `the_descent_engine_receipt`): the top split, the
addition window and the row-`(H + 2)` law. -/
theorem the_descent_engine_receipt :
    (∀ K H : Nat, ∃ Y : Nat, 4 ^ K = 4 ^ (K % 3 ^ H)
      + 3 ^ (H + 1) * ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H) + 3 ^ (H + 1) * Y)) ∧
    (∀ K H r : Nat, r + 1 ≤ 2 * H + 2 →
      d r (4 ^ K) = d r (4 ^ (K % 3 ^ H)
        + 3 ^ (H + 1) * ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H)))) ∧
    (∀ K H : Nat, 1 ≤ H → K < 3 ^ (H + 1) →
      d (H + 2) (4 ^ K)
        = (d (H + 2) (4 ^ (K % 3 ^ H)) + ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H)) / 3 % 3
            + (d (H + 1) (4 ^ (K % 3 ^ H)) + K / 3 ^ H) / 3) % 3) :=
  ⟨top_split, window_congr, window_row_two⟩

/-! ### Part 4 — the refuted forms -/

/-- REFUTED: `window_row_two` at `H = 0`.  Smallest counterexample `(K, H) = (2, 0)`: row 2 of
`4 ^ 2 = 16 = 121₃` is 1, the right side reads 0. -/
theorem refuted_window_row_two_zero :
    ¬ (∀ K H : Nat, d (H + 2) (4 ^ K)
      = (d (H + 2) (4 ^ (K % 3 ^ H)) + ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H)) / 3 % 3
          + (d (H + 1) (4 ^ (K % 3 ^ H)) + K / 3 ^ H) / 3) % 3) := by
  intro h
  exact absurd (h 2 0) (by decide)

/-- REFUTED: the addition window one row further, `r = 2 H + 2`.  Smallest counterexample
`(K, H) = (6, 1)`: row 4 of `4 ^ 6 = 12121201₃` is 2, the two-term sum `1 + 9 · 14 = 11201₃`
reads 1. -/
theorem refuted_window_extension :
    ¬ (∀ K H r : Nat,
      d r (4 ^ K) = d r (4 ^ (K % 3 ^ H) + 3 ^ (H + 1) * ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H)))) := by
  intro h
  exact absurd (h 6 1 4) (by decide)

/-- REFUTED: the pair-read formula without the roof `4 ^ T < 3 ^ (j + 2)`.  Smallest counterexample
`(T, u, j) = (3, 1, 1)`. -/
theorem refuted_pair_read_without_roof :
    ¬ (∀ T u j : Nat, 1 ≤ j →
      d (j + 4) (4 ^ (T + 3 ^ (j + 1) * u)) = d 2 (4 ^ T * u * e (j + 1))) := by
  intro h
  exact absurd (h 3 1 1 (by decide)) (by decide)

/-- REFUTED: the fire family read as the class `u ≡ 1 [3]`.  Smallest counterexample
`(u, j) = (10, 4)`: the kill residue is `19 · 10 ≡ 1 [27]`, and row 8 of `4 ^ 2434` is 0 (read
through the modular arithmetic of the lane). -/
theorem refuted_fire_mod_three_class :
    ¬ (∀ u j : Nat, 4 ≤ j → u % 3 = 1 → d (j + 4) (4 ^ (4 + 3 ^ (j + 1) * u)) = 2) := by
  intro h
  have h1 : R7B.digitMod 2434 8 = 0 := by decide
  have h2 : d 8 (4 ^ 2434) = 2 := h 10 4 (by decide) (by decide)
  rw [← R7B.digitMod_eq 2434 8] at h2
  rw [h1] at h2
  exact absurd h2 (by decide)

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms worldtraceWitness_factor
#print axioms worldtraceWitness_baseline
#print axioms worldtraceHead_admissible
#print axioms ghost_implies_relative_lock
#print axioms scaled_compression_of_residual_ghost
#print axioms mahler_excludes_relative_lock
#print axioms worldtrace_mahler_fracture_ge_two
#print axioms worldtrace_mahler_extinction
#print axioms worldtrace_mahler_no_cantorian
#print axioms worldtrace_mahler_kill_all
#print axioms cantorian_set_of_mahler
#print axioms gate_of_mahler_and_compression
#print axioms mahler_crown
#print axioms mahler_crown_of_residual_ghost
#print axioms lock_rigid
#print axioms lock_unique_per_head
#print axioms no_three_free_lock
#print axioms pair_read_formula
#print axioms pair_residue_mod27
#print axioms digit3_row_two_of_residue
#print axioms pair_read_fire_general
#print axioms pair_read_fire
#print axioms pair_read_fire_demo_two
#print axioms pair_read_fire_demo_three
#print axioms top_split
#print axioms window_congr
#print axioms window_row_two
#print axioms the_pair_read_receipt
#print axioms the_general_fire_receipt
#print axioms the_descent_engine_receipt

end R18D
