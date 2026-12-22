# I05 — MAHLERSHARP SLOT-1 DISCHARGE: the six rationals are six FIRED streams

## THE IDEA (one paragraph)
The relative-precision lock `3^(s+q) ∣ 2u(4^(3^s)−1) − (6a−27)·3^s` is *equivalent* (paid
`worldtraceWitness_factor`: `4^(3^s)−1 = 3^(s+1)·c_s`, + paid `c_stable`) to the digit-pinning
system `3^k ∣ 2u·c_{k−1} − m` for every k, where `m = 2a−9 ∈ {±1,±5,±7}` and `c_s` is the
LTE tower (cube-law stream, `W1000`'s generator). That system has a unique 3-adic solution
`u = ρ_∞(m) = m/(2·L)`, `L := lim c_s = log₃(4)/3` — so each rational `3m/(2u)` has at most
ONE candidate core, and **I verified all six depth-1000 pins equal the truncations:
`π_a = ρ_1000(2a−9)` exactly (all six kernel literals match, PARI/python)** — the paid pin
machinery already houses the six log-solutions. The MINOR-CALCULATION path then refuses
Baker/Lindemann entirely: inside the Cantorian context the assembly already owns, a locked
core `u` pins `K = 3^σ·u` to the FIXED stream (`K mod 3^P = 3^σ·ρ_{P−σ}(m)`), and the
repo's own digit-two factory fires it at an exact, small, linear-in-σ row. Verified σ ≤ 30
(zero deviations): non-riders m ∈ {+1,+7,−5} (u ≡ 2 mod 3) fire at row **σ+1** (one-line
LTE: `digit_{σ+1}(4^(3^σ·u)) = u·c_σ mod 3`); m = +5 (head 7) at row **σ+2** (mod-27
receipt: `m/2 ≡ 16 mod 27`, `digit₁(16) = 2`); riders m ∈ {−1,−7} (heads 4, 1) at row
**3σ+2 (σ even), 3σ+3 (σ odd)** (second-order window: the quotient's interior is EXACTLY the
alternating clean word −3/8 — the shadow-4 rational 3(−1)/(2·4)! — and the first 2 is
forced at the window edge; m = −7 has receipts {4,5,10} at σ ∈ {0,1,2}). Each exclusion is
one finite 3-adic digit computation per σ, uniform in σ by cube-law induction.

## WHY IT KILLS (exact reduction)
`CantorianPower K, K > 500` ⟹ `K = 3^σ·u`, `3∤u` (`exists_three_free_decomp`, PAID)
⟹ `GhostRay u` (SLOT 2, `ResidualGhostCompression`, named hypothesis) ⟹ `∃m∈{±1,±5,±7}`:
lock(m,u) (`ghost_lock_thin`, PAID) ⟹ `ThinSolution m u`, i.e. `u ≡ ρ_k(m) [MOD 3^k]` ∀k
(NEW bridge) ⟹ six exclusion theorem at THE σ of the decomposition: `digit3 (4^(3^σ·u)) p* = 2`
(NEW, finite receipts) ⟹ contradicts `CantorianPower K` (that same `4^K`). K ≤ 500:
`modular_check_base` (PAID kernel) ⟹ `the_act_iff_no_cantorian` ⟹ `full_erdos_of_the_act`
(PAID). **Slot 1 is discharged WITHOUT p-adic Lindemann**: the transcendence shape
("integer linear form in the 3-adic log = 0 forces 2u·L = m") is converted, by the pinning,
into per-σ digit-two receipts of the conjecture's own observable. No MahlerSharp anywhere.
(Route A, kept as heavy fallback: `¬∃u, ThinSolution m u` ⟺ `ρ_∞(m) ∉ ℕ` ⟺ Mahler's
p-adic Hermite–Lindemann for log 4 — six instances feed `MahlerSharp` for the paid
two-slot entry; not needed once Route B lands.)

## NEW LEAN STATEMENTS (skeleton `GSTMahlerSixRationals.lean`, statements only)
```lean
namespace GSTMahlerSix
/-- The lock as a pure congruence system on the LTE tower. -/
def ThinSolution (m : ℤ) (u : ℕ) : Prop :=
  ∀ k, 1 ≤ k → (3:ℤ)^k ∣ 2*(u:ℤ)*(GSTTowerFire.c (k-1)) - m

/-- BRIDGE: ghost_lock_thin's divisibility lock ⟺ the pinning system (worldtraceWitness_factor + c_stable). -/
theorem lock_iff_thin_solution (m : ℤ) (u : ℕ) :
    (∀ q, ∃ S, ∀ s, S ≤ s → (3:ℤ)^(s+q) ∣
        2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s) ↔ ThinSolution m u

/-- THE SIX EXCLUSIONS — one per rational 3m/(2u); digit3 as in GSTCanonicalSevenAxisBridge. -/
theorem fires_mm1_head4 (u : ℕ) (h : ThinSolution (-1) u) (σ : ℕ) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(3^σ*u)) (3*σ+2+σ%2) = 2
theorem fires_mm7_head1 (u : ℕ) (h : ThinSolution (-7) u) (σ : ℕ) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(3^σ*u)) (head1Row σ) = 2   -- 0↦4, 1↦5, 2↦10, else 3σ+2+σ%2
theorem fires_m1_head5  (u : ℕ) (h : ThinSolution 1 u) (σ : ℕ) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(3^σ*u)) (σ+1) = 2
theorem fires_m7_head8  (u : ℕ) (h : ThinSolution 7 u) (σ : ℕ) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(3^σ*u)) (σ+1) = 2
theorem fires_mm5_head2 (u : ℕ) (h : ThinSolution (-5) u) (σ : ℕ) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(3^σ*u)) (σ+1) = 2
theorem fires_m5_head7  (u : ℕ) (h : ThinSolution 5 u) (σ : ℕ) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(3^σ*u)) (head7Row σ) = 2   -- 0↦7, else σ+2

/-- ASSEMBLY (task-named): six exclusions + ghost_lock_thin ⟹ ghost extinction. -/
theorem ghost_lock_thin_of_six_exclusions
    (H1 : ∀ u, ThinSolution 1 u → ∀ σ, ∃ p, digit3 (4^(3^σ*u)) p = 2) (H2 : … m = -1 …)
    (H3 : … 5 …) (H4 : … -5 …) (H5 : … 7 …) (H6 : … -7 …) :
    ∀ u : ℕ, ¬ 3 ∣ u → ¬ GSTGhostRay.GhostRay u

/-- NEW CROWN ENTRY: extinction + SLOT 2 + paid kernel ⇒ the full conjecture. -/
theorem full_erdos_of_six_exclusions
    (H1 … H6 : as above) (HC : GSTWorldtraceMahler.ResidualGhostCompression) :
    ∀ n : ℕ, 9 ≤ n → noTernaryTwo (2^n) = false

/-- ROUTE A (heavy fallback, the literal six rationals): six Lindemann instances ⇒ MahlerSharp. -/
theorem mahler_sharp_of_six_thin_exclusions
    (E : ∀ m, (m = 1 ∨ m = -1 ∨ m = 5 ∨ m = -5 ∨ m = 7 ∨ m = -7) → ¬ ∃ u, ThinSolution m u) :
    GSTWorldtraceMahler.MahlerSharp
end GSTMahlerSix
```

## BANKED LAWS USED (names → files)
- `ghost_lock_thin`, `ghost_pin`/`pi1000_receipts`/`W1000_receipt`/`c999_mod`, `lte_cube_law`,
  `wave_word_freeze`, `tower_sheet_mod_one` — GSTHypothesisKill.lean (origin/main).
- `ghost_witness`, `ghost_tower_lock`, `c_stable`, `GhostRay`, `exists_three_free_decomp` —
  GSTGhostRayExclusion.lean.
- `worldtraceWitness_factor`, `MahlerSharp`, `ResidualGhostCompression` —
  GSTWorldtraceMahlerRelativePrecision.lean.
- `GSTTowerFire.c`, `four_pow_three_pow_eq` — GSTTowerFire.lean; LTE digit isolation
  `pow4_three_power_lte_exact` — GSTCanonicalTailLTE.lean.
- `CantorianPower`, `the_act_iff_no_cantorian` — GSTClimbInfiniteFamily.lean;
  `modular_check_base` — ErdosTernary2.lean; `full_erdos_of_the_act` — GSTTheAct.lean;
  `digit3` — GSTCanonicalSevenAxisBridge.lean.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows/replays: NO — rows GROW with σ (σ+1, σ+2, 3σ+2+ε) and the stream is
   pinned at EVERY depth by `ThinSolution` (∀k), not sampled through a bounded window.
2. Copied-roof cut: NO — no cut/descent construction; direct digit reads of the original 4^K.
3. Signed/centered exponent: NO — m enters only as the thin numerator 3m = 6a−27 via the
   banked head→m case map; no quiet-power quotient, no negative representative.
4. Bounded Navigation lift tables: NO — the deep-lift trap (guarded parents firing children
   at row 0 through bounded windows) does not apply: each σ is certified at its OWN depth
   3σ+4 by an exact row, and σ-uniformity is a stated theorem with receipts, not a bounded
   table assumed universal. Residual risk is confined to the head-4/head-1 window law (see
   WHAT REMAINS) — the only place the trap could re-enter; it is killed by making the
   interior-window identity (−3/8) exact, not bounded.
5. Survivor families/telescopes alone: NO — the fired row IS a per-exponent exit at the
   original exponent K (a witnessed digit 2 in 4^K), not a classification without exits.
6. Assuming the conclusion renamed: NO — exclusions are finite digit computations; SLOT 2
   stays a named, disclosed hypothesis; nothing smuggles NoCantorian/shadow separation.
7. Dust wrappers: NO — the terminal observable is `digit3 (4^K) p = 2` itself; no dust.
   HFTAIL: absent from the chain (entry via `the_act_iff_no_cantorian` + kernel, never tailF).

## WHAT REMAINS (minor calculations + assembly)
1. Bridge `lock_iff_thin_solution` (~20 lines; both directions from
   `worldtraceWitness_factor` + `c_stable`; the ∀q ∃S bookkeeping is the only work).
2. Non-rider law (m ∈ {+1,+7,−5}): LTE digit lemma `4^(3^σ·u) ≡ 1 + 3^(σ+1)·u·c_σ [MOD 3^(σ+2)]`
   (twin of paid `tower_sheet_mod_one`) + `u ≡ 2 [MOD 3]` from the lock at k=1 ⇒ row σ+1, ∀σ. Near-paid.
3. Head-7 law (m=+5): lock at k=3 ⇒ `u·c_σ ≡ 16 [MOD 27]`, `digit₁(16) = 2` ⇒ row σ+2 ∀σ≥1
   (σ ≥ 1 isolates the second-order term off row σ+2); σ=0 receipt: `4^u ≡ 5188 [MOD 3^8]`,
   digit₇ = 2 (u ≡ 28 [MOD 3^7]). Kernel-decidable shape.
4. Head-4/head-1 window law (m ∈ {−1,−7}): exact identity — for locked u, the quotient
   `(4^(3^σ·u)−1)/3^(σ+1)` carries interior window ≡ −3/8 [MOD 3^σ] (clean alternating word;
   verified σ ≤ 12) and edge digit 2 / third-order digit₀ 2 — prove by induction on σ along
   `lte_cube_law` (the window recursion); receipts exist for every σ ≤ 30 (I verified the
   full table; m=−7 rows {4,5,10} at σ ∈ {0,1,2} join the law at σ ≥ 3). THIS is the main
   remaining calculation — bounded per σ, uniform by the cube law.
5. Assemblies `ghost_lock_thin_of_six_exclusions`, `full_erdos_of_six_exclusions`
   (statement-level repackaging of paid pieces), optional Route A `mahler_sharp_of_six_thin_exclusions`.
6. Numerical receipts file: pins = ρ_1000 (six/six match), firing-row table σ ≤ 30 (six/six
   law-exact), window = −3/8 interior — scripts at /home/z/i05/i05_step{1,2,3,4}.py.
