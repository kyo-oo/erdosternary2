# E-LOCK — Worldtrace relative-precision lock tested against quiet paths

Seat E-LOCK, Division E (Worldtrace / MahlerSharp), Operation 114, wave 3.
Clone `erdos-clone` at commit 2ef4438 (branch astra/u-star-selector), read-only.
Engine: `/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/E-LOCK/elock.py` (exact integers only, `python3 -I`, 21 s) -> `elock-output.txt` in the same directory.
sha256 elock.py `7cee2e9f…761fa`, elock-output.txt `e308881d…b780`.

**One-line result.** The lock is a property of the core `u` alone and of nothing else: `RelativeLock u` holds iff the ternary expansion of `u·u*` is all ones from position 2, i.e. iff `u* = (2A(u)−9)/(2u) ∈ ℚ`. Consequently `v₃(W_s(u)) − s` is eventually constant `= v₃(2u·u* − 2A(u) + 9) + 1` for every fixed three-free `u`, quietness plays no role in it, and it fails for the genuinely quiet exponents K = 1 and K = 4 (at q = 5) and for every constructed 300-deep quiet path (at q ≤ 7).

---

## 1. Definitions as they exist in the corpus (quoted, with locations)

All Lean quotes are from `erdos-clone/` at 2ef4438.

**A(u) and W_s(u)** — `GSTWorldtraceMahlerRelativePrecision.lean:18-27`:
> The internal witness is
>   `W_s(u) = 2u(4^(3^s)-1) - (6 A(u)-27)3^s,`
> where `A(u) = (c_1 u) mod 9`.
> The correct 3-adic precision is relative to the visible factor `3^s`: a rational lock means divisibility by `3^(s+q)` for every target `q`, eventually in `s`.

Formal versions, same file: `:31-32` `def worldtraceHead (u : Nat) : Nat := (GSTTowerFire.c 1 * u) % 9`; `:35-37` `def worldtraceWitness (u s : Nat) : ℤ := 2 * (u : ℤ) * ((4 : ℤ)^(3^s) - 1) - (6 * (worldtraceHead u : ℤ) - 27) * (3 : ℤ)^s`.

**The lock ("relative precision")** — same file `:39-44`:
> /-- The correct moving-precision rational lock.  The exponent `s+q` removes the automatic baseline factor `3^s` and asks for `q` additional 3-adic digits of precision. -/
> `def RelativeLock (u : Nat) : Prop := ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s → (3 : ℤ)^(s+q) ∣ worldtraceWitness u s`

This matches the operation brief word for word. "Lock" is also used for the ghost form: `GSTGhostRayExclusion.lean:24-25` "hence the tower lock `2u(4^(3^s) - 1) - (2a - 9) * 3^(s+1) = 3^(2s+2) * m`", and `:153-160 theorem ghost_tower_lock`.

**The tower coefficient** — `GSTTowerFire.lean:50` `def c (n : Nat) : Nat := (4^(3^n) - 1) / 3^(n+1)`; `:55` `theorem four_pow_three_pow_eq (n : Nat) : 4^(3^n) = 1 + 3^(n+1) * c n`; `:91` `theorem c_mod3 (n : Nat) : c n % 3 = 1`. Note `c 1 = 63/9 = 7`, so `A(u) = 7u mod 9`.

**"Core"** (sense used by the lock) — "three-free core": `GSTGhostRayExclusion.lean:227-232` "Every positive natural decomposes as `3^s * u` with `u` three-free" (`exists_three_free_decomp`, requires `1 ≤ K`); `GSTWorldtraceMahlerRelativePrecision.lean:30` "The canonical low Worldtrace head of a three-free core". So the core of an exponent `K` is `u = K / 3^σ`, `σ = v₃(K)`, `3 ∤ u`.

**"Anchor"** — a different object, from the u*-selector campaign, not a parameter of the lock: `GSTUSTARSpine.lean:209-212` `def anchorOf (m : Nat) : Nat := if deg 4 ≤ v3 (m - 4) then 4 else if deg 1 ≤ v3 (m - 1) then 1 else 0`; `campaign/u-star-selector/THE-BREAKTHROUGH.md:10` "Decompose `m = c + 3^k·j` (anchor `c ∈ {0,1,4}`, `3∤j`)"; in `GSTUSTARSocket.lean:201` the word is reused again for `a_w = j mod 3^w`.

**Ghost ray and the compression hypotheses** — `GSTGhostRayExclusion.lean:46-49`:
> `def GhostRay (u : Nat) : Prop := ∀ k : Nat, 3 ≤ k → 3^(k-1) ≤ (GSTTowerFire.c (k-1) * u) % 3^k ∧ (GSTTowerFire.c (k-1) * u) % 3^k < 2 * 3^(k-1)`

`GSTWorldtraceMahlerRelativePrecision.lean:57-59` `def ResidualGhostCompression : Prop := ∀ (K sigma u : Nat), 500 < K → K = 3^sigma * u → ¬ 3 ∣ u → GSTClimbInfiniteFamily.CantorianPower K → GSTGhostRay.GhostRay u`; `:63-65` `def WorldtraceScaledCompression : Prop := … CantorianPower K → RelativeLock u`. Both are `def`s carrying hypotheses; `CantorianPower` is `GSTClimbInfiniteFamily.lean:390-391` `∀ p : Nat, 1 ≤ p → digit3 (4^K) p ≠ 2` (i.e. 4^K quiet).

**Mahler input** — `GSTWorldtraceMahlerRelativePrecision.lean:48-53` `def MahlerSharp : Prop := ¬ ∃ (a u : Nat), (a < 9 ∧ ¬ 3 ∣ a) ∧ (¬ 3 ∣ u) ∧ ∀ q, ∃ S, ∀ s ≥ S, 3^(s+q) ∣ 2u(4^(3^s)−1) − (6a−27)3^s`; described at `GSTGhostRayExclusion.lean:13-16` as "the one external input (Mahler's 3-adic exponential transcendence)". `campaign/u-star-selector/swarm/R07.md:72`: "MahlerSharp is paper-level … NO Lean provider exists".

### Definitional findings
1. **"Core" has three incompatible meanings in the corpus.** (i) the three-free part of the exponent `K` (the Worldtrace–Mahler files, the sense the lock uses); (ii) `u*` itself — `campaign/u-star-selector/swarm/I29-tstar-reduction.md:42` "the core is u\* = log 4/3"; (iii) an F0/F1 member primitive — `prior-state/k-wave/KH-01.md:104-106` "for a core c with quiet face q = 4^ε·c³". The brief's "core or anchor" mixes (i) with the anchor vocabulary; only (i) is a parameter of the lock. Below, every plausible assignment is tested.
2. **The brief's "automatic factor 3^s" is understated by the corpus's own baseline.** `worldtraceWitness_baseline` (`:89-93`) proves `3^(s+1) ∣ W_s(u)`, and `worldtrace_mahler_fracture_ge_two` (`:145-158`) says the fracture is at `q ≥ 2`. In fact for three-free `u`, `v₃(W_s(u)) − s ≥ 3` for every `s ≥ 1` (because `2u·u* − 2A(u) + 9 ≡ 0 mod 9` identically); the true automatic factor is `3^(s+3)` and the fracture is at `q ≥ 4`. VERIFIED: minimum 3 over all 39 366 three-free `u < 3^10` and over all cores in §3.
3. **The corpus already records the conclusion of this report.** `campaign/u-star-selector/swarm/forge/V03-RGC-RESCOPE.md:71-73`: "The ghost band is a second digit-law on the same stream, NOT a consequence of survival — which is exactly why RGC is a hypothesis (the socket), not a lemma"; `:89-93`: "with u\* ∉ ℚ … RGC ⟺ ¬∃Cantorian K > 500 outright". The Division E brief presents the lock as a route; the corpus's own final state says it is the target in disguise. What follows is the exact statement and the test on the new data.

## 2. The lock as an explicit arithmetic statement

Put `c(s) = (4^(3^s) − 1)/3^(s+1)` (integer) and `A(u) = 7u mod 9`.

**Lemma A (PROVED).** `c(s+1) = c(s) + 3^(s+1) c(s)² + 3^(2s+1) c(s)³`, hence `v₃(c(s+1) − c(s)) = s + 1`, hence `u* := lim_s c(s)` exists in ℤ₃ and `v₃(u* − c(s)) = s + 1` exactly.
*Proof.* Cube `4^(3^s) = 1 + 3^(s+1)c(s)`: `3^(s+2)c(s+1) = (1 + 3^(s+1)c(s))³ − 1 = 3^(s+2)c(s) + 3^(2s+3)c(s)² + 3^(3s+3)c(s)³`; divide. Then `c(s+1) − c(s) = 3^(s+1)(c(s)² + 3^s c(s)³)` and the bracket is `≡ 1 mod 3` by `c_mod3`. The tail `u* − c(s) = Σ_{t≥s}(c(t+1) − c(t))` has its lowest-valuation term at `t = s`. ∎
This `u*` is the brief's `u* = log(4)/3` (digits 1,2,1,0,2,2,0,1,0,2,1,2 — reproduced).

**Proposition (PROVED).** For `3 ∤ u` define the single fixed 3-adic integer
  `X(u) := 2u·u* − 2A(u) + 9`.
Then for all `s`: `v₃(W_s(u)) = s + 1 + v₃( 2u·c(s) − 2A(u) + 9 )`, and `2u·c(s) − 2A(u) + 9 = X(u) + 2u(c(s) − u*)` with `v₃(2u(c(s) − u*)) = s + 1`. Therefore
  `v₃(W_s(u)) − s = 1 + min(v₃ X(u), s+1)` whenever `v₃ X(u) ≠ s+1` (at equality the value is `≥ s + 2`, the "tie blip"), and in all cases `v₃(W_s(u)) − s ≤ v₃ X(u) + 1`, with equality for every `s ≥ v₃ X(u)`.
*Proof.* First identity is the corpus's `worldtraceWitness_factor` (`:75-79`); the rest is Lemma A. ∎

**Corollary (PROVED).** `RelativeLock u ⇔ v₃(W_s(u)) − s → ∞ ⇔ X(u) = 0 ⇔ 2u·u* = 2A(u) − 9 ⇔ u* = (2A(u) − 9)/(2u) ∈ ℚ` (for `u ≠ 0`; `2A − 9 ∈ {±1, ±5, ±7}`).

**Digit form — the statement that can be computed to any precision.** Let `d_i` be the `i`-th ternary digit (LSB = 0) of `u·u* ∈ ℤ₃`, and `ρ₁(u) := min{ i ≥ 2 : d_i ≠ 1 }` (the all-ones depth). Using `Σ_{i≥2} 3^i = −9/2` and `(u·u*) mod 9 = A(u)`:
  `X(u) = 2 · Σ_{i≥2} (d_i − 1) 3^i`, and since `d_i − 1 ∈ {−1,0,1}`, **`v₃ X(u) = ρ₁(u)`**.
So:

> **RelativeLock u ⟺ the ternary expansion of u·u* is `head, head, 1, 1, 1, 1, …` (all ones from position 2) ⟺ u·u* ∈ {±1/2, ±5/2, ±7/2}.**

Finite version, integers mod `3^N` only, with `U_N := (4^(3^t) − 1)/3^(t+1) mod 3^N` for any `t ≥ N − 1` (iterating `x ↦ x³` from 4, then exact division — no series needed):

  **(L_N)**  `2·u·U_N ≡ 2·((7u) mod 9) − 9  (mod 3^N)`,  equivalently  `digit_i(u·U_N) = 1 for all 2 ≤ i < N`.

`RelativeLock u ⇔ (L_N) for every N`, and `(L_N)` for some `N > v₃ X(u)` is false. The eventual value of `v₃(W_s(u)) − s` is `ρ₁(u) + 1`; the lock holds exactly for `q ≤ ρ₁(u) + 1` and fails from `q = ρ₁(u) + 2` on.

This is also exactly the corpus's `GhostRay`: `GSTGhostRayExclusion.lean:46-49` reads `digit_{k−1}(c(k−1)·u) = 1` for all `k ≥ 3`, and `c(k−1) ≡ u* mod 3^k` by Lemma A, so `GhostRay u ⇔ d_i = 1 ∀ i ≥ 2 ⇔ RelativeLock u`. (The Lean file proves only `GhostRay ⇒ RelativeLock`; the converse follows from the same Lemma A. VERIFIED on the near-locked cores of §3.5.)

Quietness of `4^K`, by contrast, constrains `u·u*` to be **Cantor** (digits in {0,1}, 2 choices per position) in a window — not all-ones. The all-ones tail is one of the `2^N` Cantor patterns, a different and far stronger law.

## 3. Test tables

All valuations exact. `u*` was computed two independent ways (iterated cubing vs. the corrected series in `scripts/audit_intelligence.py:ustar_mod`): identical for `N = 3..80`. Lemma A/B verified for `s = 0..69` (70/70 each).

### 3.1 Exact integers, genuinely quiet exponents and small controls
`W_s(u)` computed as an exact integer for `s ≤ 17` (`4^(3^17)` ≈ 2.6·10⁸ bits), then by the exact cube-law recursion mod `3^N` to `s = 100`.

| u | quiet `4^u`? | `v₃ X(u)` = ρ₁ | `v₃(W_s(u)) − s`, s = 0,1,2,3,…,17 | at s = 20,40,60,80,100 | lock fails from q = |
|---|---|---|---|---|---|
| **1** (K = 1) | yes | 3 | 2, 3, 4, 4, 4, … | 4, 4, 4, 4, 4 | **5** |
| **4** (K = 4) | yes | 3 | 2, 3, **5** (tie), 4, 4, … | 4, 4, 4, 4, 4 | **5** |
| 2 | no | 2 | 2, **4** (tie), 3, 3, … | 3, 3, 3, 3, 3 | 4 |
| 5 | no | 2 | 2, 3, 3, 3, … | 3, 3, 3, 3, 3 | 4 |
| 7 | no | 2 | 2, 3, 3, 3, … | 3, 3, 3, 3, 3 | 4 |

Formula `1 + min(v₃X, s+1)` agrees with the exact integers at every non-tie `s` (85 of 90 values; the 5 ties are the predicted entries). The "tie" entries are the predicted cancellation when `s + 1 = v₃ X(u)`. **The sequence is flat.** For K = 1 and K = 4 — quiet at every column — the lock holds only for `q ≤ 4` and `3^(s+5) ∤ W_s(u)` for every `s ≥ 2`. (K = 0 is outside the corpus's decomposition `1 ≤ K`; it has no three-free core.)

### 3.2 Quiet paths from `spotcheck_a01.free_choice(a, s, rows = 300)`
Each `K = a + 3^s·j` was re-verified with the digit oracle (`pow(4,K,3^(p+1)) // 3^p % 3`); "quiet digits" = number of leading ternary digits of `4^K` in {0,1}. Three candidate cores were tested: `j`, `4^a·j` (the multiplier of `u*` in the linear stream that quietness actually constrains), and `K/3^σ` (the corpus's three-free core).

| (a,s) | quiet digits of 4^K | core u | v₃X = ρ₁ | v₃(W_s)−s, s = 2..12 | at s = 100 | lock fails from q = |
|---|---|---|---|---|---|---|
| (0,1) | 303 | j = 4^a j = K/3 | 2 | 3,3,3,3,3,3,3,3,3,3,3 | 3 | 4 |
| (1,1) | 302 | j ; 4^a j | 2 | 3,3,3,3,3,3,3,3,3,3,3 | 3 | 4 |
| (1,1) | 302 | K | 3 | 4,4,4,4,4,4,4,4,4,4,4 | 4 | 5 |
| (0,3) | 305 | j = 4^a j = K/3³ | 2 | 3,3,3,3,3,3,3,3,3,3,3 | 3 | 4 |
| (1,3) | 305 | j ; 4^a j | 2 | 3,3,3,3,3,3,3,3,3,3,3 | 3 | 4 |
| (1,3) | 305 | K | 5 | 4,5,6,6,6,6,6,6,6,6,6 | 6 | 7 |
| (4,5) | 307 | j ; 4^a j | 2 | 3,3,3,3,3,3,3,3,3,3,3 | 3 | 4 |
| (4,5) | 307 | K | 3 | **5**,4,4,4,4,4,4,4,4,4,4 | 4 | 5 |
| (0,5) | 307 | j = 4^a j = K/3⁵ | 2 | 3,3,3,3,3,3,3,3,3,3,3 | 3 | 4 |
| (1,7) | 308 | j ; 4^a j | 2 | 3,3,3,3,3,3,3,3,3,3,3 | 3 | 4 |
| (1,7) | 308 | K | 3 | 4,4,4,4,4,4,4,4,4,4,4 | 4 | 5 |
| (4,7) | 308 | j ; 4^a j | 2 | 3,3,3,3,3,3,3,3,3,3,3 | 3 | 4 |
| (4,7) | 308 | K | 3 | **5**,4,4,4,4,4,4,4,4,4,4 | 4 | 5 |

(24 core rows.) A ninth requested path, `(a,s) = (3,3)`, is **not** a quiet path: its head digit `d₃(4^3) = 2` (`4^3 = 2101₃`), which the oracle caught; `free_choice` only controls rows `≥ s+1`. It is excluded above.

**Observation.** `v₃(W_s(u)) − s` is flat at 3–6 for every core, while `4^K` is quiet through 302–308 columns. For the stream `4^a·j·u*` the first digit 2 sits at position `s+1` in every path (the construction forces `L_{s+1} = 2` and the quadratic term cancels it): so quietness of `4^K` does not even force the linear stream `u·u*` to be Cantor-clean, let alone all-ones.

### 3.3 Low end: does the lock precision grow with quiet depth?
(a) Same `(a,s)`, quietness built to depth `rows` = 12, 24, 48, 96, 192, 300: `ρ₁(j) = v₃ X(j) = 2` at every depth for `(0,1)`, `(1,1)`, `(0,3)`, `(4,5)` (24/24 constant).

(b) Construction-free, every `K = 1..5000`: quiet depth `D(K)` (leading digits of `4^K` in {0,1}, cap 36) against `ρ₁(K/3^σ)`:

| D ≥ | n | ρ₁ range | mean ρ₁ |
|---|---|---|---|
| 3 | 2223 | [2, 8] | 2.50 |
| 5 | 989 | [2, 8] | 2.66 |
| 10 | 134 | [2, 6] | 2.84 |
| 15 | 12 | [2, 3] | 2.58 |
| 20 | 3 | [2, 3] | 2.67 |
| 25 | 2 (K = 1, 4) | [3, 3] | 3.00 |

Overall mean 2.50, overall max 9 (at a shallow `K`); Pearson `r(D, ρ₁) = 0.078`. The twelve deepest exponents in range — K = 1, 4, 567 (D = 21), 4060, 1668, 166, 822, 939, 2623, 3415, 4332, 4692 — have `ρ₁ ∈ [2, 3]`. The small mid-range bump is consistent with quietness biasing the stream toward Cantor digits {0,1}, which raises the chance that an all-ones run continues from 1/3 to 1/2 per position — still a geometric law with bounded mean, not growth (EVIDENCE).

### 3.4 The lock precision over all cores
All 39 366 three-free `u < 3^10`: histogram of `ρ₁(u)` = `{2: 26244, 3: 8748, 4: 2916, 5: 972, 6: 324, 7: 108, 8: 36, 9: 12, 10: 4, 11: 2}` — exactly `×1/3` per extra digit (geometric, as for uniform digits). Max `ρ₁ = 11` (u = 10021). Exactly 6 cores have `ρ₁ ≥ 10`: the truncations of the six all-ones streams `m/(2u*)`, `m ∈ {±1, ±5, ±7}`.

### 3.5 Changing cores, and what a near-locked core looks like
*Changing cores reproduce the ghost's quadratic divisibility.* With `u_s` := the truncation of the `m = 1` stream at depth `s+1` (so `ρ₁(u_s) ≥ s+1`): `v₃(W_s(u_s)) − s = 7, 7, 12, 24, 33` at `s = 2, 5, 10, 20, 30`, i.e. `≥ s + 2`, matching `ghost_witness`'s `3^(2s+2) ∣ W_s`. But each fixed `u_s` then flattens: `4, 9, 13, 22, 32` at `s+5`. This is the brief's "a changing sequence of cores does not establish a lock for one fixed core", made concrete.

*Near-locked cores fire.* For `u ≡ m/(2u*) mod 3^{N}` (`N = σ+7`; `N = 3σ+6` for the two rider streams) the finite GhostRay band `digit_{k−1}(c(k−1)u) = 1`, `3 ≤ k ≤ N`, and `ρ₁(u) ≥ N` both hold for all six `m` and all `σ ≤ 30` (186/186) — confirming GhostRay band = all-ones tail = lock precision. And `4^(3^σ·u)` contains a digit 2 exactly at the I05 rows (`campaign/u-star-selector/swarm/I05-mahler-six-rationals.md:14-20`): `σ+1` for `m ∈ {1, 7, −5}`, `σ+2` for `m = 5` (`7` at σ = 0), `3σ+2+σ mod 2` for `m = −1` and for `m = −7` at `σ ≥ 3` (rows `{4, 5, 10}` at `σ ∈ {0,1,2}`, as I05 states). 186/186 on the stated rows.

## 4. Conclusions

**(a) Is the lock a consequence of quietness at the low end (finite depth)? — NO.**
Status: **PROVED** (structure) + **VERIFIED** (counts).
The lock's precision is `v₃ X(u) + 1 = ρ₁(u) + 1` with `X(u)` depending only on `u`; no quantity in it involves `K`, `s`, or the depth to which `4^K` is quiet. Verified on 8 quiet paths (302–308 quiet digits; 24 core rows; precision 3–6, failing at `q = 4..7`), on the same paths at depths 12–300 (constant), and on all 5000 exponents (no growth at the deep end). Quietness forces the stream `u·u*` into Cantor digits in a window; the lock demands the single all-ones pattern.

**(b) For genuinely quiet powers? — the lock FAILS.**
Status: **PROVED** (by the Corollary: `X(u) = 0` would make `u*` rational) + **VERIFIED** (exact integers).
K = 1 (`u = 1`): `v₃(W_s(1)) = s + 4` for all `s ≥ 2`; K = 4 (`u = 4`): `s + 4` for all `s ≥ 3` (`s + 5` at the tie `s = 2`). For both the lock holds for `q ≤ 4` and fails at `q = 5` for every `s ≥ 3`. Since the lock is a property of `u` alone, no restriction to `K > 500` can change this: `WorldtraceScaledCompression` (`CantorianPower K ∧ K > 500 ⇒ RelativeLock (K/3^σ)`) is not implied by quietness at any depth. It can be true only vacuously.

**(c) If the lock held, would it contradict anything known? — YES, twice over.**
1. `RelativeLock u` for a natural three-free `u` gives `u* = (2A(u) − 9)/(2u) ∈ ℚ`, hence `log(−2) = 3u*/2 ∈ ℚ` and `exp₃(3u*/2) = −2` algebraic at an algebraic nonzero argument — contradicting Mahler's p-adic Hermite–Lindemann theorem (exp₃ of a nonzero algebraic number in its disc is transcendental). Status: **PROVED modulo an EXTERNAL theorem** (Mahler's p-adic Hermite–Lindemann theorem, 1930s; cited, not re-proved and not source-checked here; the corpus carries it as the unproved hypothesis `MahlerSharp`, no Lean provider). Finite support VERIFIED: no three-free `u < 3^10` has `ρ₁ ≥ 12`.
2. Without Mahler: a core locked to depth `≥ 3σ+6` has `4^(3^σ u)` with a digit 2 at the I05 rows, so the lock would make the very power it is supposed to protect non-quiet. Status: **VERIFIED** for `σ ≤ 30`, all six streams (186/186); the general σ-uniform statement is I05's skeleton, **not PROVED**.

So the compression's conclusion (`¬∃ Cantorian K > 500`) is the only way its hypothesis can be satisfied: modulo `MahlerSharp`, `WorldtraceScaledCompression` and `ResidualGhostCompression` are each **logically equivalent** to `¬∃ Cantorian K > 500` — the target itself (V03-RGC-RESCOPE §3(c) says the same).

## 5. Verdict

**DEAD (as a route to the target).** The Worldtrace lock is `ρ₁(u) = ∞` — "u·u* is all ones from position 2" — a property of the core alone that is equivalent to `u* ∈ ℚ`; it is not produced by quietness (it fails for K = 1 and K = 4 at q = 5, and for every 300-deep quiet path at q ≤ 7), and the compression hypothesis that would feed it is, modulo Mahler, the restated target. Nothing is missing that could rescue it: the only "missing statement" is `¬∃ Cantorian K > 500`. The Mahler side of the mechanism remains valid but conditional (`mahler_excludes_relative_lock`, Lean-proved) and can only ever be applied vacuously. Side results worth banking: the automatic factor is `3^(s+3)` (fracture at `q ≥ 4`, not `q ≥ 2`); the I05 firing rows on the six all-ones streams are reproduced to `σ = 30`; `(a,s) = (3,3)` is not a quiet anchor pair (`d₃(4^3) = 2`).

Artifacts: `operation-114/wave-3/E-LOCK/elock.py`, `operation-114/wave-3/E-LOCK/elock-output.txt`. No other file was modified.
