# B4a — THE WINDOW GLUING LAW `window_read`: complete Lean-ready derivation

**Target file:** `campaign/u-star-selector/swarm/GSTMahlerSixExclusions.lean` @ `origin/astra/u-star-selector`
**Verdict:** `window_read` is PROVED in full, elementary ℕ arithmetic (floor divisions only, no ℤ), with **no
bound on `j`** — the hypothesis `hj : j ≤ σ+1` is **vestigial** for this theorem (proof below explains exactly why
it is present in the statement bank and why the analogous bound in `tower_digit_read` is *not* vestigial).

---

## 0. The target, verbatim (GSTMahlerSixExclusions.lean, §1/§3)

```lean
open GSTCanonicalSevenAxisBridge (digit3)   -- digit3 (R p : Nat) : Nat := R / 3^p % 3   (GSTCanonicalSevenAxisBridge.lean:22)
open GSTTowerFire (c)                        -- c n = (4^(3^n) - 1) / 3^(n+1)            (GSTTowerFire.lean:50)

def windowFirst  (σ K : ℕ) : ℕ := (4^K - 1) / 3^(σ+1)      -- Nat floor division
def windowSecond (σ K : ℕ) : ℕ := (windowFirst σ K) / 3^(σ+1)   -- Nat floor division

theorem window_read (σ K j : ℕ) (hK : 3^σ ∣ K) (hj : j ≤ σ+1) :
    digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j := by sorry
```

## 1. Repo infrastructure used (all green, exact signatures)

| Lemma | Statement | Location |
|---|---|---|
| `four_pow_three_pow_eq` | `4^(3^n) = 1 + 3^(n+1) * c n` | GSTTowerFire.lean:55 |
| `one_add_pow_two_term` | `∃ R, (1+x)^j = 1 + j*x + x*x*R` | GSTTowerFire.lean:168 |
| `prefaced_digit` | `s < 3^(n+1) → digit3 (3^(n+1) * A + s) (n+1+k) = digit3 A k` | GSTTowerFire.lean:159 |
| `div_add_lt` | `s < 3^k → (3^k * q + s) / 3^k = q` | GSTTowerFire.lean:149 |
| `Nat.div_div_eq_div_mul` | `a / b / c = a / (b * c)` | Mathlib (used GSTTowerFire.lean:164, GSTClimbInfiniteFamily.lean:420) |
| `Nat.pow_add`, `Nat.pow_succ`, `Nat.pow_mul` | power algebra | Mathlib (used throughout repo) |
| `Nat.mul_div_cancel_left _ h` | `k * n / k = n` from `0 < k` | Mathlib (used GSTTowerFire.lean:63) |
| `Nat.div_add_mod`, `Nat.mod_lt`, `Nat.mul_le_mul_left`, `Nat.add_mul_mod_self_left` | div/mod algebra | Mathlib (used GSTFinalPurePowerResidueTransplant.lean:37/59/275, GSTTowerFire.lean:152) |

`four_pow_three_pow_eq` itself rests on `GSTBladeWave.four_pow_three_pow_dvd` (the repo's green LTE cut
`3^(a+n+1) ∣ 4^(3^(a+n)) − 1`), so **the LTE content `v₃(4^K−1) = 1 + v₃(K) ≥ σ+1` enters through it** — no new
valuation theory is needed anywhere below.

## 2. Architecture of the proof

```
hK : 3^σ ∣ K
  └─ STEP 1  windowFirst_eq        4^K = 1 + 3^(σ+1)·W,  W = u·c σ + 3^(σ+1)·(c σ)²·R,  windowFirst σ K = W (EXACT)
       │                            (u := K/3^σ;  four_pow_three_pow_eq + one_add_pow_two_term)
       ├─ STEP 2  window_read_first   digit3 (4^K) (σ+1+i) = digit3 (windowFirst σ K) i   [ALL i ≥ 0]
       │                            (prefaced_digit at s = 1 < 3^(σ+1))
       └─ STEP 3  digit3_div_shift    digit3 (W / 3^p) j = digit3 W (p+j)                 [ALL W p j; pure Nat div algebra]
            └─ STEP 4  window_read_of_dvd   digit3 (4^K) (2σ+2+j) = digit3 (windowSecond σ K) j   [ALL j ≥ 0]
                 └─ window_read  (drop-in, original signature; hj unused)
```

The index arithmetic of STEP 4 is `2σ+2+j = (σ+1) + (σ+1+j)`:
read row `σ+1+(σ+1+j)` of `4^K` as row `σ+1+j` of `windowFirst` (STEP 2 at `i = σ+1+j`), then read row
`σ+1+j` of `windowFirst` as row `j` of `windowFirst / 3^(σ+1) = windowSecond` (STEP 3 backwards, `p = σ+1`).

---

## 3. STEP 1 — the exact first-order division (`windowFirst_eq`)

**Math.** From `hK` write `K = 3^σ·u` (so `u = K / 3^σ` exactly, since `0 < 3^σ`). Then

```
4^K = 4^(3^σ·u) = (4^(3^σ))^u                         [Nat.pow_mul]
    = (1 + 3^(σ+1)·c σ)^u                              [four_pow_three_pow_eq]
    = 1 + u·x + x·x·R          where x = 3^(σ+1)·c σ    [one_add_pow_two_term]
    = 1 + 3^(σ+1)·(u·c σ) + 3^(2σ+2)·(c σ)²·R          [x·u = 3^(σ+1)·(u·c σ);  x·x = 3^(σ+1)·3^(σ+1) = 3^(2σ+2)]
    = 1 + 3^(σ+1)·W        with  W := u·c σ + 3^(σ+1)·(c σ)²·R.
```

Every product is a ring identity in the atoms `3^(σ+1), u, c σ, R` — no truncation anywhere. Consequently

```
4^K − 1 = 3^(σ+1)·W                        (Nat subtraction is faithful: 4^K = 1 + 3^(σ+1)·W ≥ 1)
windowFirst σ K = (4^K − 1)/3^(σ+1) = (3^(σ+1)·W)/3^(σ+1) = W     EXACT — the defining division never floors.
```

This proves constructively (no LTE invocation needed): **`3^(σ+1) ∣ 4^K − 1`**, the window carries the exact
shape **`windowFirst σ K = (K/3^σ)·c σ + 3^(σ+1)·(c σ)²·R`**, and in particular
`windowFirst σ K ≡ (K/3^σ)·c σ (mod 3^(σ+1))` — the shape consumed downstream by `first_order_window` and (via
the reflection law) by `window_word`.

**Lean.**

```lean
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
    rw [hpow, hR]; ring
  refine ⟨u * c σ + 3^(σ+1) * (c σ * c σ * R), R, ?_, hW, ?_⟩
  · rw [hdiv]
  · unfold windowFirst
    have hsub : 4^K - 1
        = 3^(σ+1) * (u * c σ + 3^(σ+1) * (c σ * c σ * R)) := by omega
    rw [hsub]
    exact Nat.mul_div_cancel_left _ (by positivity : (0:Nat) < 3^(σ+1))
```

Line-by-line: `hdiv` is `Nat.mul_div_cancel_left` on `K = 3^σ·u` (repo-green pattern, GSTTowerFire.lean:63);
`hpow` is `rw [hu, Nat.pow_mul, four_pow_three_pow_eq]` (repo-green pattern of `tower_digit_read`,
GSTTowerFire.lean:187 — here `K` is already `3^σ·u`, so no `mul_comm` is needed); `hW` closes by `ring` on the
comm_semiring ℕ after `rw [hpow, hR]`; the last bullet converts `4^K = 1 + 3^(σ+1)·W` into
`4^K − 1 = 3^(σ+1)·W` by `omega` (Nat-subtraction is linear given the equation) and cancels the factor
`3^(σ+1) > 0`.

**Corollaries of Step 1 (both one-liners, included in the drop-in).**

```lean
theorem windowFirst_dvd (σ K : ℕ) (hK : 3^σ ∣ K) : 3^(σ+1) ∣ 4^K - 1 := by
  obtain ⟨W, R, hWshape, h4, hwin⟩ := windowFirst_eq σ K hK
  exact ⟨W, by omega⟩

theorem windowFirst_mod (σ K : ℕ) (hK : 3^σ ∣ K) :
    windowFirst σ K % 3^(σ+1) = (K / 3^σ * c σ) % 3^(σ+1) := by
  obtain ⟨W, R, hWshape, h4, hwin⟩ := windowFirst_eq σ K hK
  rw [hwin, hWshape, Nat.add_mul_mod_self_left]
```

(`windowFirst_mod` is the shape `W ≡ u·c σ (mod 3^(σ+1))` — the input to `first_order_window`.)

## 4. STEP 2 — the order-one prefaced read (`window_read_first`)

**Math.** Step 1 gives `4^K = 3^(σ+1)·windowFirst σ K + 1` (addends commuted), and `1 < 3^(σ+1)` because
`3^(σ+1) = 3·3^σ ≥ 3·1 = 3`. The repo's `prefaced_digit` (GSTTowerFire.lean:159) reads a prefaced object:
if `s < 3^(n+1)` then row `n+1+k` of `3^(n+1)·A + s` is row `k` of `A`. With `A := windowFirst σ K`, `s := 1`,
`n := σ`:

```
digit3 (4^K) (σ+1+i) = digit3 (windowFirst σ K) i      for EVERY i ≥ 0.
```

No bound on `i`: `prefaced_digit`'s `k` is universally quantified. This is exactly the requested **companion
first-order read** `digit3 (4^K) (σ+1+j) = digit3 (windowFirst σ K) j` (take `i := j`).

**Lean.**

```lean
theorem window_read_first (σ K i : ℕ) (hK : 3^σ ∣ K) :
    digit3 (4^K) (σ+1+i) = digit3 (windowFirst σ K) i := by
  obtain ⟨W, R, hWshape, h4, hwin⟩ := windowFirst_eq σ K hK
  have h1lt : (1:Nat) < 3^(σ+1) := by
    have hp : (0:Nat) < 3^σ := by positivity
    rw [Nat.pow_succ]
    omega
  rw [hwin, h4, Nat.add_comm 1 (3^(σ+1) * W)]
  exact GSTTowerFire.prefaced_digit W 1 σ i h1lt
```

(`h1lt` is the repo-green pattern of `tower_digit_read`, GSTTowerFire.lean:189–192; `rw [hwin, h4, …]` turns
the goal into `digit3 (3^(σ+1) * W + 1) (σ+1+i) = digit3 W i`, which is `prefaced_digit W 1 σ i h1lt` verbatim.)

## 5. STEP 3 — the floor-shift lemma (`digit3_div_shift`) — pure Nat division algebra

**Math.** For all `W p j : ℕ` (no hypotheses — floor division is *self-correcting* here):

```
digit3 (W / 3^p) j = ((W / 3^p) / 3^j) % 3          [def digit3]
                   = (W / (3^p · 3^j)) % 3           [Nat.div_div_eq_div_mul]
                   = (W / 3^(p+j)) % 3               [← Nat.pow_add]
                   = digit3 W (p+j).                 [def digit3]
```

This is the same `div_div` spine the repo uses inside `prefaced_digit` (GSTTowerFire.lean:163–164) and inside
`noTernaryTwo_of_forall_digit` (GSTClimbInfiniteFamily.lean:419–421, `hkey : n / 3 / 3^p = n / 3^(p+1)`).
**Note the crucial point: this step needs NO exactness of the division `W / 3^p`** — the digit of a floor
quotient at position `j` is *always* the digit of the original at position `p+j`. That is why the second window
may be a genuine floor (it usually is: e.g. σ=1, K=6 gives `windowFirst = 455`, `455/9 = 50` with remainder 5)
and the gluing still holds verbatim.

**Lean.**

```lean
theorem digit3_div_shift (W p j : ℕ) :
    digit3 (W / 3^p) j = digit3 W (p + j) := by
  unfold digit3
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
```

Two lines. **Bonus identity** (same spine, no hypotheses) — the second window is the `2σ+2`-order quotient:

```lean
theorem windowSecond_eq (σ K : ℕ) :
    windowSecond σ K = (4^K - 1) / 3^(2*σ+2) := by
  unfold windowSecond windowFirst
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show (σ+1)+(σ+1) = 2*σ+2 from by omega]
```

## 6. STEP 4 — assembly (`window_read_of_dvd`, then the drop-in `window_read`)

**Math.** For every `j ≥ 0`:

```
digit3 (4^K) (2σ+2+j)
  = digit3 (4^K) ((σ+1) + (σ+1+j))              [index arithmetic]
  = digit3 (windowFirst σ K) (σ+1+j)            [STEP 2 at i := σ+1+j]
  = digit3 (windowFirst σ K / 3^(σ+1)) j        [STEP 3, read right-to-left, p := σ+1]
  = digit3 (windowSecond σ K) j.               [def windowSecond]
```

**Lean.**

```lean
theorem window_read_of_dvd (σ K j : ℕ) (hK : 3^σ ∣ K) :
    digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j := by
  have hidx : 2*σ+2+j = (σ+1) + (σ+1+j) := by omega
  rw [hidx, window_read_first σ K (σ+1+j) hK,
      ← digit3_div_shift (windowFirst σ K) (σ+1) j]
  rfl
```

(The final `rfl` δ-unfolds `windowSecond`; if a build ever objects, replace it with `unfold windowSecond`.)

```lean
theorem window_read (σ K j : ℕ) (hK : 3^σ ∣ K) (hj : j ≤ σ+1) :
    digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j :=
  window_read_of_dvd σ K j hK
```

This is the **drop-in for the sorry in GSTMahlerSixExclusions.lean**, with the statement bank's API unchanged.

## 7. The status of `hj : j ≤ σ+1` — VESTIGIAL, and why

* **Not needed by the proof.** Every link is unconditional in the read position: STEP 1 bounds nothing,
  `prefaced_digit` quantifies `k` freely, `digit3_div_shift` quantifies `j` freely. `hj` is never used — the
  core theorem is `window_read_of_dvd` above. Machine-checked far past the range: for σ=1, u=2 and `j = 17`
  (≫ σ+1 = 2) both sides are equal; for σ ∈ {0,1,3,5,6} with `j` up to 300 both sides are equal (§10).
* **Contrast — where a bound IS essential.** `tower_digit_read` (GSTTowerFire.lean:182) reads
  `digit3 (4^(j·3^n)) (n+1+k) = digit3 (j·c n) k` only for `k ≤ n`. There the endpoint `j·c n` is a
  *truncated* read of the full window `W = j·c n + 3^(n+1)·(c n)²·R`: the correction term `3^(n+1)·(c n)²·R`
  is `≡ 0 (mod 3^(k+1))` **iff `k ≤ n`**. Concretely it *fails* past the bound: at `n = 1, j = 2, k = 2` one
  gets LHS `digit3 (4^6) 4 = 2` but RHS `digit3 (2·c 1) 2 = digit3 14 2 = 1`. In `window_read` the endpoint
  is the *full floor quotient* `windowFirst/3^(σ+1)`, so the truncation error simply does not exist — no bound.
* **Why it is in the statement.** (a) Uniformity of the statement bank with `tower_digit_read`; (b) the
  consumers only read that range: `window_word` needs digits `0..σ` of `win` (from `3^σ ∣ 8·win − (m²−4)`),
  and `window_edge_head4/head1` read position `σ + σ%2 ≤ σ+1`. Keep the hypothesis for API stability; the
  honest core (`window_read_of_dvd`) carries the stronger, unconditional statement.

## 8. Alternative one-shot route (independent second proof, optional)

Mathematically, STEP 2+3 compress into a single prefaced read at order `2σ+2`: since
`W = 3^(σ+1)·q + r` with `q = windowSecond σ K` and `r = W % 3^(σ+1) < 3^(σ+1)`,

```
4^K = 1 + 3^(σ+1)·W = 3^(2σ+2)·q + s,    s := 3^(σ+1)·r + 1,
s < 3^(σ+1)·(3^(σ+1) − 1) + 3^(σ+1) = 3^(2σ+2)      (using 3^(σ+1) ≥ 2),
```
so `prefaced_digit` at `n+1 = 2σ+2` gives `digit3 (4^K) (2σ+2+j) = digit3 q j` in one stroke. Full Lean (kept
in exponent shape `(2*σ+1)+1` so the final `exact` is a syntactic match with `prefaced_digit`):

```lean
theorem window_read_oneshot (σ K j : ℕ) (hK : 3^σ ∣ K) :
    digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j := by
  obtain ⟨W, R, hWshape, h4, hwin⟩ := windowFirst_eq σ K hK
  have hM2 : 2 ≤ 3^(σ+1) := by
    have hp : (0:Nat) < 3^σ := by positivity
    rw [Nat.pow_succ]; omega
  have hlt : W % 3^(σ+1) < 3^(σ+1) :=
    Nat.mod_lt _ (by positivity : (0:Nat) < 3^(σ+1))
  have hws : windowSecond σ K = W / 3^(σ+1) := by
    unfold windowSecond; rw [hwin]
  have hdmod : 3^(σ+1) * (W / 3^(σ+1)) + W % 3^(σ+1) = W :=
    Nat.div_add_mod W (3^(σ+1))
  have hexp : 3^(σ+1) * 3^(σ+1) = 3^((2*σ+1)+1) := by
    rw [← Nat.pow_add, show (σ+1)+(σ+1) = (2*σ+1)+1 from by omega]
  have hs : 3^(σ+1) * (W % 3^(σ+1)) + 1 < 3^((2*σ+1)+1) := by
    rw [← hexp]
    have e1 : 3^(σ+1) * ((W % 3^(σ+1)) + 1)
        = 3^(σ+1) * (W % 3^(σ+1)) + 3^(σ+1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have h1 : 3^(σ+1) * (W % 3^(σ+1)) + 1
        < 3^(σ+1) * ((W % 3^(σ+1)) + 1) := by rw [e1]; omega
    have h2 : 3^(σ+1) * ((W % 3^(σ+1)) + 1) ≤ 3^(σ+1) * 3^(σ+1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hinner0 : 3^(σ+1) * W
      = 3^(σ+1) * (3^(σ+1) * (W / 3^(σ+1)) + W % 3^(σ+1)) :=
    congrArg (fun t => 3^(σ+1) * t) hdmod.symm
  rw [← hws] at hinner0
  have hinner : 3^(σ+1) * W
      = 3^((2*σ+1)+1) * (windowSecond σ K) + 3^(σ+1) * (W % 3^(σ+1)) := by
    rw [hinner0, Nat.mul_add, Nat.mul_assoc, ← Nat.pow_add,
        show (σ+1)+(σ+1) = (2*σ+1)+1 from by omega]
  have hdec : 4^K = 3^((2*σ+1)+1) * (windowSecond σ K)
      + (3^(σ+1) * (W % 3^(σ+1)) + 1) := by omega
  have hidx : 2*σ+2+j = (2*σ+1)+1+j := by omega
  rw [hidx, hdec]
  exact GSTTowerFire.prefaced_digit (windowSecond σ K)
    (3^(σ+1) * (W % 3^(σ+1)) + 1) (2*σ+1) j hs
```

(`congrArg (· * _) hdmod.symm` avoids the `rw`-loop hazard of rewriting `W` where it also occurs inside
`W % 3^(σ+1)`.) **Route A (§3–6) is the recommended formalization** — fewer moving parts, both shifts
unconditional; Route B is an independent cross-check of the same statement.

## 9. Complete drop-in block (§3 of GSTMahlerSixExclusions.lean, replacing the `window_read` sorry)

Place after the `windowFirst`/`windowSecond` defs; everything is in `namespace GSTMahlerSix` with the file's
existing opens (`digit3`, `c`); `GSTTowerFire` is already imported by the file. `windowFirst_eq`,
`window_read_first`, `windowFirst_mod`, `windowFirst_dvd`, `windowSecond_eq`, `window_read_of_dvd`,
`window_read_oneshot` are new (no name clashes in the file); `window_read` replaces the sorry verbatim.

```lean
/-! ### B4a: the window gluing law, derived -/

/-- **Floor-shift** (B4a Step 3): reading after a floor division by `3^p`
shifts the digit index by exactly `p`.  Pure Nat division algebra; no
exactness hypothesis. -/
theorem digit3_div_shift (W p j : ℕ) :
    digit3 (W / 3^p) j = digit3 W (p + j) := by
  unfold digit3
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- **Exact first window** (B4a Step 1): for `K = 3^σ·u`, the two-term
binomial on `4^(3^σ) = 1 + 3^(σ+1)·c σ` gives `4^K = 1 + 3^(σ+1)·W` with
`W = u·c σ + 3^(σ+1)·(c σ)²·R`; the division defining `windowFirst`
never floors, and the window carries that exact shape. -/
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
    rw [hpow, hR]; ring
  refine ⟨u * c σ + 3^(σ+1) * (c σ * c σ * R), R, ?_, hW, ?_⟩
  · rw [hdiv]
  · unfold windowFirst
    have hsub : 4^K - 1
        = 3^(σ+1) * (u * c σ + 3^(σ+1) * (c σ * c σ * R)) := by omega
    rw [hsub]
    exact Nat.mul_div_cancel_left _ (by positivity : (0:Nat) < 3^(σ+1))

/-- **LTE corollary of Step 1:** `3^(σ+1) ∣ 4^K − 1` when `3^σ ∣ K`. -/
theorem windowFirst_dvd (σ K : ℕ) (hK : 3^σ ∣ K) : 3^(σ+1) ∣ 4^K - 1 := by
  obtain ⟨W, R, hWshape, h4, hwin⟩ := windowFirst_eq σ K hK
  exact ⟨W, by omega⟩

/-- **Window shape mod `3^(σ+1)`** (feeds `first_order_window`):
`windowFirst ≡ (K/3^σ)·c σ`. -/
theorem windowFirst_mod (σ K : ℕ) (hK : 3^σ ∣ K) :
    windowFirst σ K % 3^(σ+1) = (K / 3^σ * c σ) % 3^(σ+1) := by
  obtain ⟨W, R, hWshape, h4, hwin⟩ := windowFirst_eq σ K hK
  rw [hwin, hWshape, Nat.add_mul_mod_self_left]

/-- **Bonus identity:** the second window is the `2σ+2`-order quotient. -/
theorem windowSecond_eq (σ K : ℕ) :
    windowSecond σ K = (4^K - 1) / 3^(2*σ+2) := by
  unfold windowSecond windowFirst
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show (σ+1)+(σ+1) = 2*σ+2 from by omega]

/-- **Order-one read** (B4a Step 2): row `σ+1+i` of `4^K` is row `i` of
the first window, for EVERY `i` (`prefaced_digit` at `s = 1`). -/
theorem window_read_first (σ K i : ℕ) (hK : 3^σ ∣ K) :
    digit3 (4^K) (σ+1+i) = digit3 (windowFirst σ K) i := by
  obtain ⟨W, R, hWshape, h4, hwin⟩ := windowFirst_eq σ K hK
  have h1lt : (1:Nat) < 3^(σ+1) := by
    have hp : (0:Nat) < 3^σ := by positivity
    rw [Nat.pow_succ]
    omega
  rw [hwin, h4, Nat.add_comm 1 (3^(σ+1) * W)]
  exact GSTTowerFire.prefaced_digit W 1 σ i h1lt

/-- **THE WINDOW GLUE, core form** (B4a Step 4) — unconditional in `j`. -/
theorem window_read_of_dvd (σ K j : ℕ) (hK : 3^σ ∣ K) :
    digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j := by
  have hidx : 2*σ+2+j = (σ+1) + (σ+1+j) := by omega
  rw [hidx, window_read_first σ K (σ+1+j) hK,
      ← digit3_div_shift (windowFirst σ K) (σ+1) j]
  rfl

/-- Window gluing (pure LTE arithmetic): rows `2σ+2+j` of `4^K` are the
digits `j` of the second-order window (`K` a multiple of `3^σ`).
`hj : j ≤ σ+1` is VESTIGIAL for this law — the read is an unconditional
digit shift (`window_read_of_dvd`); the bound is kept only for the
statement bank's API (it matches the consumer range of `window_word`
(digits `0..σ`) and `window_edge_*` (position `σ+σ%2 ≤ σ+1`)). -/
theorem window_read (σ K j : ℕ) (hK : 3^σ ∣ K) (hj : j ≤ σ+1) :
    digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j :=
  window_read_of_dvd σ K j hK
```

(`window_read_oneshot` of §8 may be appended as an independent second proof; it is not required by the
statement bank.)

## 10. Worked examples (exact big-int, machine-generated)

**σ = 1, u = 2, K = 6.** `c 1 = 7 = 21₃`; `4^6 = 4096 = 12121201₃`;
`windowFirst 1 6 = (4096−1)/9 = 455 = 121212₃` (shape: `u·c σ = 14`, `(455−14)/9 = 49 = 7²·R` with
binomial `R = 1` ✓); `windowSecond 1 6 = 455/9 = 50 = 1212₃` (floor: `455 = 9·50 + 5` — the second window is
a GENUINE floor division, yet the glue holds):

| j | row `2σ+2+j = 4+j` of 4096 | digit j of 50 |
|---|---|---|
| 0 | 2 | 2 |
| 1 | 1 | 1 |
| 2 | 2 | 2 |
| 3 | 1 | 1 |
| 4 | 0 | 0 |

(Rows 2..7 of `4096` = digits 0..5 of `455` = `2,1,2,1,2,1` — the order-one read, also unconditionally.)

**σ = 2, u = 2, K = 18.** `c 2 = 9709`; `4^18 = 68719476736 = 20120101011211010012001₃`;
`windowFirst 2 18 = 2545165805` (shape: `u·c σ = 19418`, plus `27·9709²·1` ✓, binomial `R = 1`);
`windowSecond 2 18 = 94265400 = 20120101011211010₃`. Rows `6..11` of `4^18` = `0,1,0,1,1,2` = digits
`0..5` of `94265400` ✓. Note `windowSecond = windowFirst / 27` truncates the last three trits of
`windowFirst` (`…11010012₃ → …11010₃` remainder `012₃`) — exactly STEP 3's shift.

**σ = 0, K = 3 (hK trivial: `3^0 = 1 ∣ K`).** `windowFirst 0 3 = 63/3 = 21 = 210₃`,
`windowSecond 0 3 = 21/3 = 7 = 21₃`; rows `2,3,4` of `64 = 2101₃` = `1,2,0` = digits `0,1,2` of `7` ✓.

**Edge K = 0** (allowed by `3^σ ∣ 0`): `windowFirst = windowSecond = 0`, and
`digit3 (4^0) (2σ+2+j) = digit3 1 (2σ+2+j) = 0 = digit3 0 j` ✓ — Step 1 gives `W = 0` (binomial `R = 0`),
and the chain closes identically.

## 11. Verification receipts (two-method law)

* **Python (CPython exact big-int):** ALL GREEN — 8 029 checks, σ ≤ 6, u ∈ {0,…,10, 26, 27, 28, 100, 544}
  (K up to 396 576, `4^K` ≈ 2.4·10⁵ digits), j ≤ σ+8 (past the `hj`-range), plus far-j spot checks (σ=5,
  j=200; σ=6, j=300). Checks: exact first division; window shape `W = u·c σ + 3^(σ+1)·T` (T ≥ 0); order-one
  read for all i ≤ 2σ+8; `window_read` for all j ≤ σ+8; `windowSecond = (4^K−1)/3^(2σ+2)`;
  `digit3 (W/3^p) j = digit3 W (p+j)` on 5 000 random W ≤ 3¹³, p ≤ 6, j ≤ 12. Script: `/tmp/verify_B4a.py`.
* **PARI/GP 2.17.2 (cypari2, independent engine):** ALL GREEN — same checks, σ ≤ 5, u ≤ 10, exact big-int,
  failure counter returned 0. Script: `/tmp/verify_B4a_pari6.py`.
* **Bound-contrast check:** `tower_digit_read`-type read FAILS past its bound (n=1, j=2, k=2: LHS 2 ≠ RHS 1)
  while `window_read` holds for j far past σ+1 (e.g. σ=1, u=2, j=17: 0 = 0) — confirming §7's analysis of
  why `hj` is vestigial here but `k ≤ n` is essential there.
* **Lean tactics:** every step is a repo-green pattern (cited per line in §3–§8); no local Lean run (campaign
  law: CI only) — the block of §9 is the CI payload.

## 12. Summary of Lean lemma chain (signatures)

```
digit3_div_shift      (W p j : ℕ)                                  : digit3 (W / 3^p) j = digit3 W (p+j)
windowFirst_eq        (σ K : ℕ) (hK : 3^σ ∣ K)                     : ∃ W R, W = (K/3^σ)*c σ + 3^(σ+1)*(c σ*c σ*R)
                                                                        ∧ 4^K = 1 + 3^(σ+1)*W ∧ windowFirst σ K = W
windowFirst_dvd       (σ K : ℕ) (hK : 3^σ ∣ K)                     : 3^(σ+1) ∣ 4^K - 1
windowFirst_mod       (σ K : ℕ) (hK : 3^σ ∣ K)                     : windowFirst σ K % 3^(σ+1) = (K/3^σ*c σ) % 3^(σ+1)
windowSecond_eq       (σ K : ℕ)                                    : windowSecond σ K = (4^K - 1) / 3^(2*σ+2)
window_read_first     (σ K i : ℕ) (hK : 3^σ ∣ K)                   : digit3 (4^K) (σ+1+i) = digit3 (windowFirst σ K) i
window_read_of_dvd    (σ K j : ℕ) (hK : 3^σ ∣ K)                   : digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j
window_read           (σ K j : ℕ) (hK : 3^σ ∣ K) (hj : j ≤ σ+1)    : digit3 (4^K) (2*σ+2+j) = digit3 (windowSecond σ K) j   [drop-in; hj unused]
window_read_oneshot   (σ K j : ℕ) (hK : 3^σ ∣ K)                   : same as window_read_of_dvd (independent route, optional)
```

**Every gap in the skeleton is closed:** (1) exactness of the first division is *derived* (binomial shape),
not assumed from LTE; (2) the shift at order one is `prefaced_digit` at `s = 1 < 3^(σ+1)`, valid for all
offsets; (3) the floor-shift `digit3 (W/3^p) j = digit3 W (p+j)` is proved unconditionally by pure
`div_div`/`pow_add` algebra; (4) the assembly is index arithmetic `2σ+2+j = (σ+1)+(σ+1+j)`; (5) the companion
first-order read is `window_read_first`; `hj` is vestigial for this law (kept only for API stability).
