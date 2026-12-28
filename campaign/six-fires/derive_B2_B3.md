# B2/B3 — The non-rider fires and the head-7 fire: complete derivation package

**Target file (read-only ref):** `origin/astra/u-star-selector:campaign/u-star-selector/swarm/GSTMahlerSixExclusions.lean`
**Deliverable of this note:** complete, σ-uniform, elementary-integer proofs of

```lean
theorem fires_m1_head5  (u : ℕ) (h : ThinSolution 1 u)    : ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2
theorem fires_m7_head8  (u : ℕ) (h : ThinSolution 7 u)    : ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2
theorem fires_mm5_head2 (u : ℕ) (h : ThinSolution (-5) u) : ∀ σ : ℕ, digit3 (4^(3^σ*u)) (σ+1) = 2
theorem fires_m5_head7  (u : ℕ) (h : ThinSolution 5 u)    : ∀ σ : ℕ, digit3 (4^(3^σ*u)) (head7Row σ) = 2
```

with `digit3 R p = R / 3^p % 3` (`GSTCanonicalSevenAxisBridge.digit3`, opened in the swarm file),
`c = GSTTowerFire.c`, `c n = (4^(3^n) − 1) / 3^(n+1)`,
`ThinSolution m u := ∀ k ≥ 1, (3:ℤ)^k ∣ 2*(u:ℤ)*(c (k−1)) − m`,
`head7Row σ = if σ = 0 then 7 else σ + 2`.

**Every numeric claim below is machine-verified with exact big-integer arithmetic** by
`/home/z/my-project/tool-results/B3_receipts.py` (run: `/home/z/.venv/bin/python …/B3_receipts.py`); the
verbatim output is transcribed in §7.

---

## 0. The paid inputs (all green in the repo, exact signatures)

| # | Lemma | Statement | File:line |
|---|-------|-----------|-----------|
| P1 | `GSTTheAct.front_law (v : Nat)` | `∀ a : Nat, digit3 (4^(3^v * a)) (v + 1) = a % 3` | `GSTTheAct.lean:117` |
| P2 | `GSTDiagonalRead.diagonal_window_law (v u j : Nat) (hj : j ≤ v)` | `digit3 (4^(3^v * u)) (v + 1 + j) = digit3 (u * lteCoeff v) j` | `GSTDiagonalRead.lean:118` |
| P3 | `GSTDiagonalRead.window_fire_level1 (v : Nat) (hv : 1 ≤ v) (u : Nat) (hu : u % 9 = 1)` | `digit3 (4^(3^v * u)) (v + 2) = 2` | `GSTDiagonalRead.lean:239` |
| P4 | `GSTDiagonalRead.lteCoeff_mod27 (v : Nat) (hv : 2 ≤ v)` | `lteCoeff v % 27 = 16` | `GSTDiagonalRead.lean:215` |
| P5 | `GSTDiagonalRead.digit3_mod_congr (R R' p : Nat) (h : R % 3^(p+1) = R' % 3^(p+1))` | `digit3 R p = digit3 R' p` | `GSTDiagonalRead.lean:87` |
| P6 | `GSTCanonicalTailLTE.pow4_scaled_mod_next (r u : Nat)` | `4^(3^r * u) % 3^(r+1) = 1` | `GSTCanonicalTailLTE.lean:58` |
| P7 | `GSTTowerFire.four_pow_three_pow_eq (n : Nat)` | `4^(3^n) = 1 + 3^(n+1) * c n` | `GSTTowerFire.lean:55` |
| P8 | `GSTTowerFire.c_zero` | `c 0 = 1` | `GSTTowerFire.lean:52` |
| P9 | `GSTTowerFire.c_mod9 (n) (hn : 1 ≤ n)` | `c n % 9 = 7` | `GSTTowerFire.lean:121` |
| P10 | `GSTGhostRay.c_eq_lteCoeff (n : Nat)` | `GSTTowerFire.c n = lteCoeff n` | `GSTGhostRayExclusion.lean` |
| P11 | `GSTFourPowerAffinePrefixIsometry.pow4_modeq_iff_exponent_modeq (p a b : Nat)` | `4^a ≡ 4^b [MOD 3^(p+1)] ↔ a ≡ b [MOD 3^p]` | `GSTFourPowerAffinePrefixIsometry.lean:19` |

**Import status.** The swarm file already imports `GSTTowerFire` (gives P7–P9, and transitively
`GSTBladeWave`), `GSTCanonicalTailLTE` (P6), `GSTGhostRayExclusion` (P10, and transitively
**`GSTDiagonalRead`** — P2–P5 are therefore *already available; no new imports are needed at all*).
P11 is *not needed* by the final chain (an inline period step from P6 + P5 replaces it); it is listed
because it is the paid "residue determined by exponent residue" law that motivates the σ = 0 kernel.

**Tower numerals used** (all derived, none paid): `c 0 = 1`, `c 1 = 7`, `c 2 = 9709`,
`2·c 2 = 19418 ≡ 5 (mod 27)`, `c 6 ≡ 664 (mod 2187)`, `2·c 6 ≡ 1328 (mod 2187)`.

**Why digit `p` only needs the residue mod `3^(p+1)`** (P5): `digit3 R p = R / 3^p % 3`, and writing
`R = 3^(p+1)·q + r` one gets `R / 3^p = 3·q + r/3^p`, so the digit is `(r / 3^p) % 3` — a function of
`r = R % 3^(p+1)` alone. In particular **digit 1 is a function of the residue mod 9** (mod 27 is more
than enough), and **digit 7 is a function of the residue mod 3^8**.

---

## 1. The ℤ→ℕ cast bridge (`ThinSolution` lives over ℤ; `digit3` over ℕ)

`ThinSolution` hands us `(3:ℤ)^k ∣ 2*(u:ℤ)*(c (k−1)) − m`. Everything the fire theorems need is a
**natural** residue `u % 3^k = r`. The bridge is quotient extraction — no `Int`-mod cast lemmas needed:

> **Lemma B0 (`int_lock_residue`).** If `(3:ℤ)^k ∣ (u:ℤ) − (r:ℤ)` and `r < 3^k`, then `u % 3^k = r`.

*Proof.* Write `(u:ℤ) − r = 3^k·z` (`z : ℤ`). Then `(u:ℤ) = r + 3^k·z`. Since `0 ≤ (u:ℤ)` and
`r < 3^k`: if `z ≤ −1` then `(u:ℤ) = r + 3^k·z ≤ r − 3^k < 0`, absurd; so `z ≥ 0`, say `z = (n:ℤ)`.
Then `(u:ℤ) = (r + 3^k·n : ℕ)` and by injectivity of `ℕ → ℤ`, `u = r + 3^k·n` over ℕ. Finally
`u % 3^k = (r + 3^k·n) % 3^k = r % 3^k = r` (the middle step is `Nat.add_mul_mod_self_left`, the
last is `Nat.mod_eq_of_lt hr`). ∎

```lean
/-- **ℤ-lock → ℕ-residue.**  If `(3:ℤ)^k ∣ (u:ℤ) − (r:ℤ)` with `r < 3^k`,
then `u % 3^k = r`.  The exact bridge from `ThinSolution`'s integer
divisibilities to natural residues (quotient extraction; no Int-mod
cast lemmas needed). -/
theorem int_lock_residue (u r k : ℕ)
    (h : (3:ℤ)^k ∣ (u:ℤ) - (r:ℤ)) (hr : r < 3^k) : u % 3^k = r := by
  obtain ⟨z, hz⟩ := h
  have hu : (u:ℤ) = (r:ℤ) + (3:ℤ)^k * z := by
    have : (3:ℤ)^k * z = (u:ℤ) - (r:ℤ) := hz
    linarith
  have hk : (0:ℤ) < (3:ℤ)^k := by positivity
  have hz0 : (0:ℤ) ≤ z := by
    by_contra hneg
    push_neg at hneg                       -- hneg : z ≤ -1
    have hru : (r:ℤ) < (3:ℤ)^k := by exact_mod_cast hr
    have hmul : (3:ℤ)^k * z ≤ -((3:ℤ)^k) := by
      simpa using mul_le_mul_of_nonneg_right hneg hk.le
    have hlt : (u:ℤ) < (0:ℤ) := by rw [hu]; linarith
    exact absurd hlt (by linarith : ¬ (u:ℤ) < (0:ℤ))
  obtain ⟨n, rfl⟩ := Int.eq_natCast_of_zero_le hz0
  have hu' : (u:ℤ) = ((r + 3^k * n : ℕ) : ℤ) := by
    push_cast; linarith
  have huNat : u = r + 3^k * n := Int.natCast_injective hu'
  rw [huNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
```

(`push_cast` in `hu'` normalizes the cast-of-sum to `(r:ℤ) + (3:ℤ)^k * ↑n`, exactly the shape of
`hu` after the `rfl` substitution, so `linarith` closes. `Int.natCast_injective` was
`Int.ofNat_injective` and `Int.eq_natCast_of_zero_le` was `Int.eq_coe_of_zero_le` in older
Mathlibs.)

**Head-instantiation helpers.** From `ThinSolution m u` at `k = 1, 2, 3, 7` (using `7−1 = 6` and
`c 0 = 1`, `c 1 = 7`, `c 2 = 9709`; the tower numerals `c 1 = 7`, `c 2 = 9709` come from P7 by
`norm_num` + `omega`: `4^3 = 64 = 1 + 9·c 1` and `4^9 = 262144 = 1 + 27·c 2`):

* **(L1)** `k = 1`: `3 ∣ 2u − m` (ℤ);
* **(L2)** `k = 2`: `9 ∣ 14u − 5` (ℤ) — for `m = 5`, since `2·u·c 1 − 5 = 14u − 5`;
* **(L3)** `k = 3`: `27 ∣ 19418u − 5` (ℤ) — since `2·u·c 2 − 5 = 19418u − 5`;
* **(L7)** `k = 7`: `3^7 ∣ 2·c 6·u − 5` (ℤ), with `c 6` kept symbolic (a 436-digit number;
  `(4^729 − 1)/2187`).

---

## 2. Theorems (1)–(3): the non-riders m ∈ {+1, +7, −5} — σ-uniform, one paid lemma

**Claim.** For each `m ∈ {1, 7, −5}`: `ThinSolution m u → ∀ σ, digit3 (4^(3^σ·u)) (σ+1) = 2`.

### 2.1 The congruence derivation (every step explicit)

All three masses satisfy `3 ∣ m − 1`, i.e. `m ≡ 1 (mod 3)`:

* `m = 1`: `m − 1 = 0 = 3·0`;
* `m = 7`: `m − 1 = 6 = 3·2`;
* `m = −5`: `m − 1 = −6 = 3·(−2)`.

From the `k = 1` lock (L1), `3 ∣ 2u − m`. **Key identity** (double-and-subtract, i.e. multiply by the
inverse of 2 mod 3, namely 2, since `2·2 = 4 ≡ 1`):

```
2·(u − 2) = (2u − m) + (m − 1) − 3 .
```

Every term on the right is divisible by 3 (`2u − m` by L1; `m − 1` by hypothesis; `3` trivially), so
`3 ∣ 2(u − 2)`. Doubling again, `3 ∣ 4(u − 2)`, and subtracting the trivially divisible `3(u − 2)`:

```
3 ∣ 4(u − 2) − 3(u − 2) = (u − 2) .
```

Equivalently: `u ≡ 2m ≡ 2 (mod 3)` (indeed `2·1 = 2`, `2·7 = 14 ≡ 2`, `2·(−5) = −10 ≡ 2` mod 3).
By the cast bridge **B0** (`r = 2 < 3 = 3^1`): `u % 3 = 2` (over ℕ).

**Fire.** Apply the paid front law **P1** with `v := σ`, `a := u`:

```
digit3 (4^(3^σ·u)) (σ+1) = u % 3 = 2 .   ∎
```

This is σ-uniform — no case split, no numerics beyond the k = 1 lock. (The same computation for
`m = 5` gives `2u ≡ 5 ≡ 2`, i.e. `u ≡ 1 (mod 3)` — a *different* stream, as expected: the non-riders
are exactly the `u ≡ 2 (mod 3)` cores.)

### 2.2 The Lean chain (drop-in)

```lean
/-- The k = 1 head pin, uniform over the non-rider masses m ≡ 1 [MOD 3]. -/
theorem head_pin_mod3 {u : ℕ} {m : ℤ} (h : ThinSolution m u)
    (hm : (3:ℤ) ∣ m - 1) : u % 3 = 2 := by
  have h1' := h 1 (by omega)
  rw [c_zero] at h1'
  simp only [Nat.cast_one, mul_one, pow_one] at h1'
  -- h1' : (3:ℤ) ∣ 2*(u:ℤ) - m
  have hmid : (3:ℤ) ∣ 2*((u:ℤ) - 2) := by
    have hkey : 2*((u:ℤ) - 2) = (2*(u:ℤ) - m) + (m - 1) - 3 := by ring
    rw [hkey]
    exact dvd_sub (dvd_add h1' hm) (dvd_refl _)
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

theorem fires_m7_head8 (u : ℕ) (h : ThinSolution 7 u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by
  intro σ
  have hpin : u % 3 = 2 := head_pin_mod3 h ⟨2, by norm_num⟩
  rw [GSTTheAct.front_law σ u, hpin]

theorem fires_mm5_head2 (u : ℕ) (h : ThinSolution (-5) u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (σ+1) = 2 := by
  intro σ
  have hpin : u % 3 = 2 := head_pin_mod3 h ⟨-2, by norm_num⟩
  rw [GSTTheAct.front_law σ u, hpin]
```

(`⟨0, by norm_num⟩` etc. are the explicit witnesses `0 = 3·0`, `6 = 3·2`, `−6 = 3·(−2)`; `by norm_num`
or `by simp` on the `dvd` goal also works on this Mathlib. Note `hfin` is passed directly to
`int_lock_residue` whose hypothesis is `(3:ℤ)^1 ∣ …`: the two moduli `(3:ℤ)` and `(3:ℤ)^1` are
definitionally equal.)

---

## 3. Theorem (4), m = +5, **σ ≥ 1**: the head-7 window law (σ-uniform)

Target row: `head7Row σ = σ + 2` for `σ ≥ 1`. Two complete routes; **Route W1 is the Lean chain**
(one paid lemma), Route W2 is the mod-27 derivation requested in the brief (same conclusion,
deeper pin).

### 3.0 The common step: the k = 2 lock pins u ≡ 1 (mod 9)

From (L2): `9 ∣ 14u − 5`. Split `14u − 5 = 9u + 5(u − 1)`:

```
9 ∣ 14u − 5  and  9 ∣ 9u   ⟹   9 ∣ 5(u − 1) .
```

Multiply by the explicit inverse of 5 mod 9, which is **2** (`5·2 = 10 ≡ 1 (mod 9)`):

```
9 ∣ 2·5(u − 1) = 10(u − 1)   and   9 ∣ 9(u − 1)   ⟹   9 ∣ 10(u−1) − 9(u−1) = (u − 1) .
```

By **B0** (`1 < 9`): **`u % 9 = 1`**. This is the `m/2` pin: `u ≡ 5·(2·c 1)^{-1} ≡ 5·(14)^{-1} ≡ 5·2 = 10 ≡ 1 (mod 9)`.
Head-9 check (the readable diagonal's own head): `(c 1 · u) % 9 = (7·1) % 9 = 7` — the head of the
window word is `7 = 21₃` (digit₀ = 1, digit₁ = 2), and indeed `m/2 = 5/2 = 5·5 = 25 ≡ 7 (mod 9)`.
**The digit 1 of 7 is `(7/3) % 3 = 2 % 3 = 2`** — that is the whole fire.

### 3.1 Route W1 (the Lean chain): paid `window_fire_level1`

`window_fire_level1` (P3) states *exactly* our σ-uniform law: for every cut `v ≥ 1` and every core
`u % 9 = 1`, `digit3 (4^(3^v·u)) (v+2) = 2`. With `v := σ ≥ 1` and the pin of §3.0, the theorem is
immediate — the entire mathematical content is the k = 2 lock.

### 3.2 Route W2: the mod-27 derivation (diagonal window + frozen diagonal)

**Deeper pin.** From (L3): `27 ∣ 19418u − 5`, and `19418 = 27·719 + 5`, so
`19418u − 5 = 27·719·u + 5(u − 1)`; hence `27 ∣ 5(u − 1)`. The inverse of 5 mod 27 is **11**
(`5·11 = 55 = 2·27 + 1`), so `27 ∣ 11·5(u−1) = 55(u − 1)` and subtracting `27 ∣ 54(u − 1)` gives
**`27 ∣ u − 1`**, i.e. `u % 27 = 1` (B0; `1 < 27`). (Cross-check: `28 mod 27 = 1` — consistent with
the k = 7 pin below.)

**Window read.** For `σ ≥ 1` set `v := σ`, `j := 1` (`1 ≤ σ` ✓) in the paid diagonal window law (P2):

```
digit3 (4^(3^σ·u)) (σ + 1 + 1) = digit3 (u · c(σ)) 1 ,        (σ ≥ 1)
```

(using P10 to write `lteCoeff σ = c σ`). So the target digit is **trit 1 of `u·c(σ)`**, which depends
only on `u·c(σ) mod 9` (§0), a fortiori on `u·c(σ) mod 27`.

* **σ = 1:** `u·c(1) = 7u ≡ 7·1 = 7 (mod 27)`, so `digit3 (u·c 1) 1 = digit3 7 1 = (7/3) % 3 = 2 % 3 = 2`.
* **σ ≥ 2:** by the frozen diagonal (P4 + P10), `c(σ) ≡ 16 (mod 27)`, so
  `u·c(σ) ≡ 1·16 = 16 (mod 27)` and `digit3 (u·c σ) 1 = digit3 16 1 = (16/3) % 3 = 5 % 3 = 2`.

Both cases: **`digit3 (4^(3^σ·u)) (σ+2) = 2`.** ∎ (Route W2 needs the extra lemma `c v % 27 = 16` for
`v ≥ 2`; over `lteCoeff` that is exactly paid P4, and P10 transfers it to `c`.)

### 3.3 The Lean chain (σ ≥ 1 branch)

```lean
theorem c_one : c 1 = 7 := by
  have h := four_pow_three_pow_eq 1      -- 4^(3^1) = 1 + 3^(1+1) * c 1
  norm_num at h                          -- 64 = 1 + 9 * c 1
  omega

theorem c_two : c 2 = 9709 := by
  have h := four_pow_three_pow_eq 2      -- 4^9 = 262144 = 1 + 27 * c 2
  norm_num at h
  omega

/-- The k = 2 lock of the m = 5 stream. -/
theorem head7_lock2 {u : ℕ} (h : ThinSolution 5 u) : (9:ℤ) ∣ 14*(u:ℤ) - 5 := by
  have h2' : (9:ℤ) ∣ 2*(u:ℤ)*(c 1) - 5 := h 2 (by omega)
  rw [show 14*(u:ℤ) - 5 = 2*(u:ℤ)*(c 1) - 5 from by rw [c_one]; ring]
  exact h2'

/-- The mod-9 pin of the head-7 stream: u % 9 = 1. -/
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
  exact window_fire_level1 σ hσ u (head7_pin_mod9 h)
```

(`simp only [head7Row]` unfolds the def to `if σ = 0 then 7 else σ + 2`; `if_neg (by omega)` kills the
branch using `hσ : 1 ≤ σ`. If `simp only` with a def name ever balks, `unfold head7Row` or
`simp [head7Row]` does the same.)

(The mod-27 Route W2 in Lean: pin `u % 27 = 1` from `c_two` + the same explicit-inverse algebra with
`11`; then `diagonal_window_law σ u 1 hσ` gives `digit3 (u * lteCoeff σ) 1`; then P4 for σ ≥ 2 gives
`digit3 16 1 = 2` via P5 (residue 16 mod 27 → 7 mod 9), and σ = 1 via `lteCoeff 1 = c 1 = 7` gives
`digit3 7 1 = 2`. Straightforward; Route W1 is preferred since P3 is paid.)

---

## 4. Theorem (4), m = +5, **σ = 0**: the kernel receipt (row 7)

Target: `digit3 (4^u) 7 = 2` (row `head7Row 0 = 7`). The k = 7 lock pins `u` mod `3^7` *exactly*;
the pinned residue is **28**; and `4^28 ≡ 5188 (mod 3^8)` with trit 7 equal to **2**. All numerals
verified in §7 (Parts C–D).

### 4.1 Computing `c 6 mod 3^7` — the cube-law ladder

`c 6 = (4^729 − 1)/2187` exactly (436 digits); the by-hand route is the cube recursion
(P7-derived, exact for all s: `c(s+1) = c(s) + 3^(s+1)·c(s)² + 3^(2s+1)·c(s)³`, verified
symbolically s = 0..6 in §7 Part A), worked **mod 3^7 = 2187**:

| s | c(s) mod 2187 |
|---|---------------|
| 0 | 1 |
| 1 | 7 |
| 2 | 961 |
| 3 | 97 |
| 4 | 1150 |
| 5 | 2122 |
| 6 | **664** |

So `2·c 6 ≡ 1328 (mod 2187)`. (Sample steps: `c 2 = 7 + 9·(49 + 3·343) = 9709 ≡ 961 (mod 2187)`;
`c 3 ≡ 961 + 27·(961² + 9·961³) ≡ 961 + 27·49 = 961 + 1323 = 2284 ≡ 97 (mod 2187)`, where
`961² + 9·961³ ≡ 49 (mod 81)`. The whole ladder is re-verified against exact big-integer `c 6`
in the script.)

### 4.2 The k = 7 lock pins u ≡ 28 (mod 3^7) — exact receipts

The lock (L7): `3^7 ∣ 2·c 6·u − 5`. With `2·c 6 ≡ 1328 (mod 2187)`:

* **Receipt A (the pin).** `1328·28 − 5 = 37179 = 17·2187`, i.e. **`2·c 6·28 ≡ 5 (mod 3^7)`**.
* **Receipt B (the inverse).** `1328·443 − 1 = 588303 = 269·2187`, i.e. **`2·c 6·443 ≡ 1 (mod 3^7)`**;
  `443` is the inverse of `2·c 6` mod `3^7` (gcd = 1 since `3 ∤ c 6`: `c 6 ≡ 1 (mod 3)`).
* **The pin.** `e·5 = 443·5 = 2215 = 2187 + 28`, i.e. `5·(2·c 6)^{-1} ≡ 28 (mod 3^7)`; equivalently the
  unique solution of `2·c 6·u ≡ 5 (mod 2187)` is `u ≡ 28` (brute-forced over all 2187 residues in
  §7 Part C; uniqueness because `2·c 6` is invertible).

**Verdict on the brief's question: YES — the pinned solution mod 3^7 is 28, and 28 < 2187 = 3^7**,
so the pin is *literally* the natural number 28 at this precision. Consistency ladder:
`28 mod 3 = 1`, `28 mod 9 = 1`, `28 mod 27 = 1` — exactly the k = 1, 2, 3 pins of §3 (the stream is
`u ≡ 1 (mod 3)`, not 2). Hensel-lifting the whole system k = 1..8 gives
`u ≡ 1, 1, 1, 28, 28, 28, 28, 2215 (mod 3^k)` — 28 stabilizes through k = 7 (§7 Part D).

### 4.3 From the pin to digit 7 = 2

**Period law.** `4^u mod 3^8` depends only on `u mod 3^7` (paid P11; elementarily: if
`u = 28 + 3^7·w` then `4^u = 4^28 · 4^(3^7·w)` and `4^(3^7·w) ≡ 1 (mod 3^8)` by P6 — this is the
inline proof used in the Lean chain below). Hence

```
u ≡ 28 (mod 3^7)   ⟹   4^u ≡ 4^28 (mod 3^8)   ⟹   digit3 (4^u) 7 = digit3 (4^28) 7   (by P5).
```

**Kernel numeral.** `4^28 = 72057594037927936` and

```
4^28 mod 3^8 = 4^28 mod 6561 = 5188 ,        5188 = 2·2187 + 1·729 + 0·243 + 1·81 + 0·27 + 0·9 + 1·3 + 1
                                            5188 = 21010011₃ .
```

Digit 7: `5188 / 3^7 % 3 = (5188 / 2187) % 3 = 2 % 3 =` **2**. Rows 1..6 are `1, 0, 0, 1, 0, 1` —
**no 2 below row 7** (row 0 is 1), so row 7 is the first fire, exactly as the "head 7" name demands.
Period cross-check: `4^(28 + 2187k) mod 6561 = 5188` for k = 0..6, and `digit3 (4^u) 7 = 2` with rows
1..6 clean for `u = 28, 28+2187, 28+2·2187, 28+12345·2187` (§7 Part C). ∎

### 4.4 The Lean chain (σ = 0 branch) — receipts as kernel decides

The two receipts are *decidable kernel checks* on the symbolic `c 6` (the kernel evaluates
`c 6 = (4^729 − 1)/2187` with GMP arithmetic — a 436-digit exact division, instant):

```lean
theorem head7_receipt_A : (2*(28:ℤ)*(c 6) - 5) % (3:ℤ)^7 = 0 := by decide   -- 37179 = 17·2187
theorem head7_receipt_B : (2*(443:ℤ)*(c 6) - 1) % (3:ℤ)^7 = 0 := by decide   -- 588303 = 269·2187
theorem pow4_28_mod3_8 : 4^28 % 3^8 = 5188 := by decide
theorem digit7_pow4_28 : digit3 (4^28) 7 = 2 := by decide                   -- 5188/2187 % 3 = 2

/-- The k = 7 pin: u % 3^7 = 28, by receipts A + B and pure ℤ-dvd algebra. -/
theorem head7_pin_mod3pow7 {u : ℕ} (h : ThinSolution 5 u) : u % 3^7 = 28 := by
  have h7 : (3:ℤ)^7 ∣ 2*(u:ℤ)*(c 6) - 5 := h 7 (by omega)
  have hA : (3:ℤ)^7 ∣ 2*(28:ℤ)*(c 6) - 5 := by
    rw [Int.dvd_iff_emod_eq_zero]; exact head7_receipt_A
  have hB : (3:ℤ)^7 ∣ 2*(443:ℤ)*(c 6) - 1 := by
    rw [Int.dvd_iff_emod_eq_zero]; exact head7_receipt_B
  have hd : (3:ℤ)^7 ∣ 2*((c 6:ℤ))*((u:ℤ) - 28) := by
    have heq : 2*(c 6:ℤ)*((u:ℤ) - 28)
        = (2*(u:ℤ)*(c 6) - 5) - (2*(28:ℤ)*(c 6) - 5) := by ring
    rw [heq]; exact dvd_sub h7 hA
  have hmul : (3:ℤ)^7 ∣ 443*(2*(c 6:ℤ)*((u:ℤ) - 28)) := hd.mul_left 443
  have hBmul : (3:ℤ)^7 ∣ (2*(443:ℤ)*(c 6) - 1)*((u:ℤ) - 28) := hB.mul_right _
  have hfin : (3:ℤ)^7 ∣ (u:ℤ) - 28 := by
    have heq2 : (u:ℤ) - 28
        = 443*(2*(c 6:ℤ)*((u:ℤ) - 28)) - (2*(443:ℤ)*(c 6) - 1)*((u:ℤ) - 28) := by ring
    rw [heq2]; exact dvd_sub hmul hBmul
  exact int_lock_residue u 28 7 hfin (by norm_num)

/-- The period step: digit 7 of 4^(28 + 3^7·w) is digit 7 of 4^28 (paid P6 + P5). -/
theorem digit7_period (w : ℕ) :
    digit3 (4^(28 + 3^7 * w)) 7 = digit3 (4^28) 7 := by
  have h1 : 4^(3^7 * w) % 3^(7+1) = 1 :=
    GSTCanonicalTailLTE.pow4_scaled_mod_next 7 w
  have hres : 4^(28 + 3^7 * w) % 3^(7+1) = 4^28 % 3^(7+1) := by
    rw [Nat.pow_add, Nat.mul_mod, h1, Nat.mul_one,
        Nat.mod_mod_of_dvd _ (dvd_refl _)]
  exact GSTDiagonalRead.digit3_mod_congr _ _ 7 hres

/-- σ = 0 branch: digit3 (4^u) 7 = 2 from the pin. -/
theorem digit7_of_pin {u : ℕ} (h : u % 3^7 = 28) : digit3 (4^u) 7 = 2 := by
  have hw : u = 28 + 3^7 * (u / 3^7) := by
    have hdm := Nat.div_add_mod u (3^7)
    rw [h] at hdm
    norm_num at hdm ⊢      -- folds 3^7 to the literal 2187 on both sides
    omega
  rw [hw]
  exact (digit7_period (u / 3^7)).trans digit7_pow4_28
```

### 4.5 Assembly of `fires_m5_head7`

```lean
theorem fires_m5_head7 (u : ℕ) (h : ThinSolution 5 u) : ∀ σ : ℕ,
    digit3 (4^(3^σ*u)) (head7Row σ) = 2 := by
  intro σ
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · -- σ = 0 : head7Row 0 = 7 by definitional reduction; 3^0·u = u by defeq
    have hrow : head7Row 0 = 7 := rfl        -- (fallback: by simp [head7Row])
    rw [hrow]
    show digit3 (4^u) 7 = 2                 -- 3^0·u ≡ u by defeq (norm_num fallback)
    exact digit7_of_pin (head7_pin_mod3pow7 h)
  · -- σ ≥ 1 : head7Row σ = σ + 2, one paid lemma
    exact fires_m5_head7_pos u h σ hσ
```

(`head7Row 0 = 7` is `rfl`: the closed decidable condition `0 = 0` reduces the `ite`; likewise
`3^0·u ≡ u` in the `show`. The second disjunct `0 < σ` is definitionally `1 ≤ σ`, matching
`fires_m5_head7_pos`.)

---

## 5. Full drop-in Lean section (appendix)

Add to `GSTMahlerSixExclusions.lean` (no new imports needed — `GSTGhostRayExclusion` already
transitively provides `GSTDiagonalRead`): §1's `int_lock_residue`, §2's `c_one`, `c_two`,
`head_pin_mod3`, `fires_m1_head5`, `fires_m7_head8`, `fires_mm5_head2`; §3's `head7_lock2`,
`head7_pin_mod9`, `fires_m5_head7_pos`; §4's `head7_receipt_A`, `head7_receipt_B`,
`pow4_28_mod3_8`, `digit7_pow4_28`, `head7_pin_mod3pow7`, `digit7_period`, `digit7_of_pin`,
`fires_m5_head7`. Proof-irrelevance notes:

* **Decide load.** Four kernel checks: two 436-digit tower receipts (A, B) and two 4^28 checks.
  All are GMP-fast (`4^729` is 441 digits; exact division by 2187; `4^28 = 72057594037927936`).
* **Defeq notes.** (i) `h 7 (by omega)` has type `(3:ℤ)^7 ∣ 2*(u:ℤ)*(c (7−1)) − 5`; assigning it
  at type `… ∣ 2*(u:ℤ)*(c 6) − 5` goes through the definitional reduction `7 − 1 ≡ 6` (Nat literal
  subtraction reduces at default transparency). Likewise `h 2 (by omega)` at `(9:ℤ) ∣ 2*(u:ℤ)*(c 1) − 5`
  uses `(3:ℤ)^2 ≡ 9`, and passing `hfin : (3:ℤ)^k' ∣ …` to `int_lock_residue` (whose modulus is
  `(3:ℤ)^k`) uses `(3:ℤ)^1 ≡ 3`, `(3:ℤ)^2 ≡ 9`.
* **Name-drift fallbacks (v4.33.0-rc2 Mathlib).** `Int.dvd_iff_emod_eq_zero` ↔ `Int.emod_eq_zero_iff_dvd`;
  `Int.eq_natCast_of_zero_le` ↔ `Int.eq_coe_of_zero_le`; `Int.natCast_injective` ↔ `Int.ofNat_injective`;
  `Dvd.dvd.mul_right`/`Dvd.dvd.mul_left` ↔ `dvd_mul_of_dvd_right`/`dvd_mul_of_dvd_left`. The
  explicit-inverse algebra (`heq`/`heq2` identities + `dvd_sub`, `dvd_add`, `dvd_mul_right`,
  `Dvd.dvd.mul_left`) is core-stable; the only `norm_num` loads are literal folds
  (`3^7 = 2187`, `28 < 2187`, `64 = 1 + 9·c 1`, `262144 = 1 + 27·c 2`).
* **If desired, avoid `Int.dvd_iff_emod_eq_zero`** by stating receipts A/B directly in `∣` form and
  `decide`-ing them (`Int.decidableDvd` instance), or in ℕ form
  `(2 * c 6 * 28 - 5) % 3^7 = 0 := by decide` with a `push_cast` transfer.
* **P11 not needed**: the inline `digit7_period` (P6 + P5) replaces
  `pow4_modeq_iff_exponent_modeq` in the final chain; P11 is the paid packaging of the same fact.

---

## 6. Receipt numerals (single table)

| quantity | value | role |
|---|---|---|
| `c 0` | `1` | k = 1 lock coefficient |
| `c 1` | `7` | k = 2 lock: `2·7 = 14`; window head `7 = 21₃` |
| `c 2` | `9709` | k = 3 lock: `2·9709 = 19418 ≡ 5 (mod 27)` |
| `2⁻¹ mod 3` | `2` | non-rider head pin: `u ≡ 2m ≡ 2 (mod 3)` |
| `5⁻¹ mod 9` | `2` | `u ≡ 5·2·(…)= 10 ≡ 1 (mod 9)` |
| `5⁻¹ mod 27` | `11` (`5·11 = 55`) | `u ≡ 1 (mod 27)` |
| `c 6` | `(4^729−1)/2187`, 436 digits | k = 7 lock coefficient |
| `c 6 mod 3^7` | `664` | cube-law ladder |
| `2·c 6 mod 3^7` | `1328` | lock coefficient mod 2187 |
| `(2·c 6)^{-1} mod 3^7` | `443` (`1328·443 = 269·2187 + 1`) | Receipt B |
| `2·c 6·28 − 5` | `= 37179 = 17·2187` | Receipt A (the pin 28) |
| `5·443` | `2215 = 2187 + 28` | pin algebra `u ≡ 28 (mod 3^7)` |
| `4^28` | `72057594037927936` | kernel exponent |
| `4^28 mod 3^8` | `5188 = 21010011₃` | **the I26 receipt** |
| `digit3 5188 7` | `5188/2187 % 3 = 2 % 3 = 2` | the fire |
| rows 1..6 of 5188 | `1,0,0,1,0,1` (no 2) | first fire at row 7 |

---

## 7. Python verification — script and verbatim output

Script: `/home/z/my-project/tool-results/B3_receipts.py` (exact big integers throughout; run with
`/home/z/.venv/bin/python`). Output (verbatim):

```
==============================================================================
PART A — the tower c_s: exact values, cube law, residue ladder
==============================================================================
c 0 = 1
c 1 = 7
c 2 = 9709
c 3 = 222399981598543
c 4 = (4^(3^4)-1)/3^5 has 47 digits
c 5 = (4^(3^5)-1)/3^6 has 144 digits
c 6 = (4^(3^6)-1)/3^7 has 436 digits
c 7 = (4^(3^7)-1)/3^8 has 1313 digits
cube law c(s+1) = c(s) + 3^(s+1)c(s)^2 + 3^(2s+1)c(s)^3: EXACT for s = 0..6  [OK]
c 0: mod 3 = 1, mod 9 = 1, mod 27 = 1, mod 81 = 1
c 1: mod 3 = 1, mod 9 = 7, mod 27 = 7, mod 81 = 7
c 2: mod 3 = 1, mod 9 = 7, mod 27 = 16, mod 81 = 70
c 3: mod 3 = 1, mod 9 = 7, mod 27 = 16, mod 81 = 16
c 4: mod 3 = 1, mod 9 = 7, mod 27 = 16, mod 81 = 16
c 5: mod 3 = 1, mod 9 = 7, mod 27 = 16, mod 81 = 16
c 6: mod 3 = 1, mod 9 = 7, mod 27 = 16, mod 81 = 16
c 7: mod 3 = 1, mod 9 = 7, mod 27 = 16, mod 81 = 16
residues: c%3=1 (all s); c%9=7 (s>=1); c%27=16 (s>=2); c%81=16 (s>=3)  [OK]

mod-3^7 = mod-2187 cube-law ladder: c s mod 2187 = 1, 7, 961, 97, 1150, 2122, 664
c 6 mod 3^7 = 664   (exact-tower check agrees)  [OK]
c 6 (exact) mod 3^7 = 664, mod 3^8 = 664

==============================================================================
PART B — locks k=1,2,3 and the pinned residues u mod 3, 9, 27
==============================================================================
m =  1: 2u ≡ m [MOD 3] 2u ≡ 1 (mod 3)  unique solution u ≡ [2]  (mod 3)
m =  7: 2u ≡ m [MOD 3] 2u ≡ 1 (mod 3)  unique solution u ≡ [2]  (mod 3)
m = -5: 2u ≡ m [MOD 3] 2u ≡ 1 (mod 3)  unique solution u ≡ [2]  (mod 3)
m in {1,7,-5}: 2u ≡ m [MOD 3]  =>  u ≡ 2m ≡ 2 [MOD 3]  [OK]   (2*1=2, 2*7=14≡2, 2*(-5)=-10≡2 mod 3)
front-law numeric check: u in {2,5,8,14,230}, σ<5: digit3 (4^(3^σ u)) (σ+1) = 2  [OK]

lock k=2: 9 | 2u*c1 - 5 = 14u - 5;   14 ≡ 5 (mod 9) so 5u ≡ 5 [MOD 9]; unique solution u ≡ [1] (mod 9)
5^(-1) mod 9 = 2  (5*2 = 10 ≡ 1):  u ≡ 5*2 = 10 ≡ 1 [MOD 9]  [OK]
lock k=3: 27 | 2u*c2 - 5 = 19418u - 5;  19418 mod 27 = 5
  5u ≡ 5 [MOD 27] (5 invertible mod 27): unique solution u ≡ [1] (mod 27)
u ≡ 1 [MOD 27];  check 28 mod 27 =  1

u ≡ 1 [MOD 9] => u*c(σ) ≡ 1*7 = 7 [MOD 9] for σ = 1..6;  7 = 21₃: digit0 = 1, digit1 = 2  [OK]
m/2 = 5/2 = 5*2^(-1) = 5*5 = 25 ≡ 7 [MOD 9]  (2^(-1) = 5 mod 9):  matches  [OK]

==============================================================================
PART C — the σ = 0 kernel receipt for m = +5 (row 7)
==============================================================================
lock k=7: 3^7 = 2187 | 2u*c6 - 5,   c6 mod 3^7 = 664,   2*c6 mod 3^7 = t = 1328
receipt A: (2*c6*28 - 5) mod 2187 = 0   (2*c6*28 ≡ 5 [MOD 3^7])
gcd(2*c6, 3^7) = gcd(1328, 2187) = 1  (3 ∤ c6 since c6 ≡ 1 [MOD 3])
receipt B: e = (2*c6)^(-1) mod 3^7 = 443;   (2*c6*e) mod 2187 = 1
pinned u: u ≡ e*5 [MOD 3^7] = 28   <-- THE PIN (u ≡ 28 [MOD 3^7])
brute force over all 2187 residues: unique solution set = [28]
CONSISTENT with the I26 receipt: u ≡ 28 [MOD 3^7]  [OK]
cross-checks: 28 mod 3 = 1, 28 mod 9 = 1, 28 mod 27 = 1  (must be 2, 1, 1)

4^28 = 72057594037927936
4^28 mod 3^8 = 4^28 mod 6561 = 5188   <-- THE I26 RECEIPT (5188)
5188 in base 3 = 021010011  (digit p listed at position p; digit7 = 2)
digit3 5188 7 = 5188/3^7 %% 3 = 2 % 3 = 2   [OK]
rows 1..6 of 5188: [1, 0, 0, 1, 0, 1]  — no 2 anywhere (first fire at row 7)
(row 0 = 1).
period law: 4^(28 + 2187k) mod 3^8 = 5188 for k = 0..6  [OK]
digit3 (4^u) 7 = 2 and rows 1..6 clean for u = 28, 28+2187, 28+2*2187, 28+12345*2187  [OK]

==============================================================================
PART D — σ ≥ 1 branch of (4) and end-to-end fire checks
==============================================================================
u ≡ 1 [MOD 9], σ = 1..5: digit3 (4^(3^σ u)) (σ+2) = 2  [OK]  (paid window_fire_level1)
                                   digit3 (u*c σ) 1     = 2  [OK]  (diagonal_window_law, j=1)
mod-27 route: u ≡ 1 [MOD 27]: σ = 1: 7u ≡ 7 [MOD 27], digit3 7 1 = 2;  [OK]
             σ ≥ 2: u*c(σ) ≡ 16 [MOD 27], digit3 16 1 = 16/3%3 = 5%3 = 2  [OK]
digit3 7 1 = 2, digit3 16 1 = 2
  k = 1: pinned u ≡ 1 [MOD 3^1]
  k = 2: pinned u ≡ 1 [MOD 3^2]
  k = 3: pinned u ≡ 1 [MOD 3^3]
  k = 4: pinned u ≡ 28 [MOD 3^4]
  k = 5: pinned u ≡ 28 [MOD 3^5]
  k = 6: pinned u ≡ 28 [MOD 3^6]
  k = 7: pinned u ≡ 28 [MOD 3^7]
  k = 8: pinned u ≡ 2215 [MOD 3^8]
Hensel lift of the m=5 pinning system: u ≡ 2215 [MOD 3^8];  u ≡ 28 [MOD 3^7] confirmed
end-to-end: u = 2215 satisfies ThinSolution 5 u for k ≤ 8; fires: σ=0 row 7, σ≥1 row σ+2  [OK]
Hensel pins at k=1 for m ∈ {1,7,-5}: u ≡ 2 [MOD 3] (2u - m ≡ 0: 4-1=3, 4-7=-3, 4+5=9)  [OK]

==============================================================================
ALL RECEIPTS VERIFIED — EXACT BIG-INTEGER ARITHMETIC, ZERO FAILURES
==============================================================================
HEADLINE NUMBERS:  c 1 = 7,  c 2 = 9709,  2*c2 = 19418 ≡ 5 [MOD 27],
  c 6 mod 3^7 = 664,  2*c6 mod 3^7 = 1328,  (2*c6)^(-1) mod 3^7 = 443,  5*e mod 3^7 = 28,
  4^28 = 72057594037927936,  4^28 mod 3^8 = 5188,  digit3 5188 7 = 2.
```

---

## 8. Summary of the four proofs

| theorem | lock used | pin | fire mechanism | uniformity |
|---|---|---|---|---|
| `fires_m1_head5` | k = 1: `3 ∣ 2u − 1` | `u % 3 = 2` | `front_law` (P1) | σ-uniform, no cases |
| `fires_m7_head8` | k = 1: `3 ∣ 2u − 7` | `u % 3 = 2` | `front_law` (P1) | σ-uniform, no cases |
| `fires_mm5_head2` | k = 1: `3 ∣ 2u + 5` | `u % 3 = 2` | `front_law` (P1) | σ-uniform, no cases |
| `fires_m5_head7`, σ ≥ 1 | k = 2: `9 ∣ 14u − 5` | `u % 9 = 1` | `window_fire_level1` (P3) | σ-uniform on σ ≥ 1 |
| `fires_m5_head7`, σ = 0 | k = 7: `3^7 ∣ 2·c6·u − 5` | `u % 3^7 = 28` (receipts A/B, inverse 443) | period law (P6 + P5) → `4^28 % 3^8 = 5188` → trit 7 = 2 | single case, kernel decide |

**Mathematical content of the whole package:** the six thin streams are separated by their k = 1
residues — the three non-riders are `u ≡ 2 (mod 3)` (front law fires row σ+1 for all σ), while
m = +5 is `u ≡ 1 (mod 9)` (window law fires row σ+2 for all σ ≥ 1) and `u ≡ 28 (mod 3^7)` (kernel
fires row 7 at σ = 0). All congruences are elementary explicit-inverse ℤ-divisibility algebra; all
numerics are kernel-decidable.
