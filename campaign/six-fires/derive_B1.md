# B1 — THE LOCK BRIDGE `lock_iff_thin_solution`
## Complete elementary derivation (Lean-ready), file `campaign/u-star-selector/swarm/GSTMahlerSixExclusions.lean` (branch `origin/astra/u-star-selector`)

**Semantics in one line (intuition only — no p-adic language is used anywhere in the proof):**
the moving-precision lock "`∃S∀s≥S: 3^(s+q) ∣ 2u(4^(3^s)−1) − 3m·3^s`" says the worldtrace
`(4^(3^s)−1)/3^s` converges to `3m/(2u)` with `q` digits of *relative* precision; the
bridge says this is *exactly* the pinning system "`2u·c(k−1) ≡ m [MOD 3^k] for all k ≥ 1`",
i.e. `u = ρ_∞(m) = m/(2L)` with `L = log₃4/3 = lim c_s`. Both directions are pure
integer divisibility arithmetic: one tower identity, one power-cancellation, one
coefficient-stabilization transfer.

**Deliverable status:** every lemma below is proved in fully elementary integer arithmetic
(`Nat.div_add_mod`, `pow_succ`, `pow_add`, one cancellation, `ring`, `omega`,
`exact_mod_cast`, `linear_combination` — all banked in this repo). Lean scripts are
given for every lemma and both directions. A numerical receipt (§8) confirms every
identity and the final equivalence on exact big integers.

---

## 0. PAID INPUTS (exact statements, repo-verified)

All are in the import closure of the target file (`GSTMahlerSixExclusions.lean` imports
`GSTTowerFire`, `GSTGhostRayExclusion`, `GSTWorldtraceMahlerRelativePrecision`, …).

**P1. Tower decomposition** — `GSTTowerFire.four_pow_three_pow_eq (n : Nat)` (`GSTTowerFire.lean:55`):

    4^(3^n) = 1 + 3^(n+1) * c n                      (equality in ℕ)

with `GSTTowerFire.c (n : Nat) : Nat := (4^(3^n) - 1) / 3^(n+1)` (`GSTTowerFire.lean:51`),
`c 0 = 1`, `c 1 = 7`, `c 2 = 9709`. In the target file `open GSTTowerFire (c)` is in
force, so bare `c` means `GSTTowerFire.c`.

**P2. Coefficient stabilization** — `GSTGhostRay.c_stable (v w : Nat) (hw : v ≤ w)`
(`GSTGhostRayExclusion.lean:67`):

    c w % 3^(v+1) = c v % 3^(v+1)                    (equality in ℕ; `%` = Nat.mod)

**P3. Style precedent for the witness identity** —
`GSTWorldtraceMahler.worldtraceWitness_factor (u s : Nat)`
(`GSTWorldtraceMahlerRelativePrecision.lean:75`):

    worldtraceWitness u s = 3^(s+1) * (2*(u:ℤ)*(c s : ℤ) - 2*(worldtraceHead u : ℤ) + 9)

where `worldtraceWitness u s = 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (6*(worldtraceHead u : ℤ) - 27)*(3:ℤ)^s`.
Setting `m := 2*(worldtraceHead u) - 9` (so `3*m = 6a − 27`), **P3 is literally Lemma 1
below at that one value of `m`.** The `m`-general version has the identical four-line
proof and is proved from scratch below (it is not yet paid for general `m`).

**P4. The target** — `lock_iff_thin_solution` (`GSTMahlerSixExclusions.lean`, branch
`origin/astra/u-star-selector`; namespace `GSTMahlerSix`), with

    def ThinSolution (m : ℤ) (u : ℕ) : Prop :=
      ∀ k : ℕ, 1 ≤ k → (3:ℤ)^k ∣ 2*(u:ℤ)*(c (k-1)) - m

    theorem lock_iff_thin_solution (m : ℤ) (u : ℕ) :
        (∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
          (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s)
          ↔ ThinSolution m u

Note the shapes: `q, S, s, k : ℕ`; `m : ℤ`; `u : ℕ` is cast `(u:ℤ)` once; the divisibility
`∣` is `Int.Dvd`; the exponent `3^s` of `4` is a `ℕ` exponent. Subtraction `k-1`, `q-1` is
`ℕ` truncated subtraction — every use below is guarded so that no truncation ever bites
(`1 ≤ k`, `1 ≤ q`, `2 ≤ q` are in scope at each use; `omega` discharges all of them).

**Banked repo precedents for every tactic used below:**
`exact_mod_cast GSTTowerFire.four_pow_three_pow_eq s` for the ℕ→ℤ tower cast
(`GSTWorldtraceMahlerRelativePrecision.lean:80–82`, `GSTGhostRayExclusion.lean:162–164`);
`pow_dvd_pow (3:ℤ) (by omega)` (`GSTGhostRayExclusion.lean:204`);
`hpow.trans ⟨m, hm⟩` (`GSTWorldtraceMahlerRelativePrecision.lean:104–106`);
`linear_combination` (`GSTGhostRayExclusion.lean:174,192`); `Nat.div_add_mod` + `omega`
(`GSTGhostRayExclusion.lean:147–149`); the congruence-mod style
`GSTClimbInfiniteFamily.mul_congr_mod / add_congr_mod`
(`GSTClimbInfiniteFamily.lean:780–805`, see §3bis); `intro q` unfolding a `def`-encoded
`∀`-Prop (`ghost_implies_relative_lock`, `GSTWorldtraceMahlerRelativePrecision.lean:100`)
and applying such a def at an argument (`hg (j+1) (by omega)`,
`GSTGhostRayExclusion.lean:113`).

---

## 1. LEMMA 1 (the witness identity, `lockWitness_factor`)

**Statement (ℤ).** For all `m : ℤ`, `u s : ℕ`:

    2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s
      = (3:ℤ)^(s+1) * (2*(u:ℤ)*(c s : ℤ) - m)                        (L1)

**Mathematical proof — every step.** Write `W` for the left side. All arithmetic is in `ℤ`;
`c s` denotes `(c s : ℕ) : ℤ`.

*Step 1 (cast of P1).* `exact_mod_cast P1` gives, in `ℤ`:

    (4:ℤ)^(3^s) = 1 + (3:ℤ)^(s+1) * (c s : ℤ).                        (1)

(The cast is legal because both sides of P1 are `ℕ` terms; `norm_cast` moves the cast
through `+` and `*` only — `Nat.cast_add`, `Nat.cast_mul`, `Nat.cast_pow` — no mod/div
cast is needed.)

*Step 2 (peel one factor 3).* `pow_succ : a^(n+1) = a^n * a` gives

    (3:ℤ)^(s+1) = (3:ℤ)^s * 3.                                        (2)

*Step 3 (ring computation).* Substitute (1) into `W` and expand:

    W  = 2u·((1 + (3:ℤ)^(s+1)·c s) − 1) − 3m·(3:ℤ)^s        [Step 1]
       = 2u·(3^(s+1)·c s) − 3m·3^s                            [the two 1's cancel; −1 distributes]
       = 2u·(3·3^s·c s) − 3m·3^s                             [Step 2 inside the first term]
       = 3^s·(6u·c s − 3m)                                   [factor 3^s out of both summands]
       = 3^s·3·(2u·c s − m)                                  [6u·c s − 3m = 3(2u·c s − m)]
       = 3^(s+1)·(2u·c s − m).                               [Step 2 read backwards: 3^s·3 = 3^(s+1)]

Sign bookkeeping: `m` enters only through `−3m·3^s`; on the right it reappears as
`−(3:ℤ)^(s+1)·m`, and `3m·3^s = 3·3^s·m = 3^(s+1)·m` by (2) and commutativity. ∎

**Lean script.**

```lean
theorem lockWitness_factor (m : ℤ) (u s : ℕ) :
    2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s
      = (3:ℤ)^(s+1) * (2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m) := by
  have h4 : (4:ℤ)^(3^s) = 1 + (3:ℤ)^(s+1) * (GSTTowerFire.c s : ℤ) := by
    exact_mod_cast GSTTowerFire.four_pow_three_pow_eq s
  rw [h4, pow_succ]
  ring
```
(`rw [pow_succ]` turns every `(3:ℤ)^(s+1)` into `(3:ℤ)^s * 3`, both on the left factor of
`c s` and on the right-hand side; then `ring` performs Steps 3's regrouping. This is
word-for-word the `worldtraceWitness_factor` proof script, which is P3 — the paid
instance is `m := 2*(worldtraceHead u) − 9`.)

---

## 2. LEMMAS 2–4 (power bookkeeping in ℤ)

### Lemma 2 (`dvd_mul_cancel_left_int`) — the only cancellation used

**Statement (ℤ).** For `a b c : ℤ`, `a ≠ 0`:

    a * b ∣ a * c  ↔  b ∣ c.                                           (L2)

**Proof, both directions, with the witnesses.**
(⟹) `a*b ∣ a*c` means `∃ k : ℤ, a*c = (a*b)*k`. Given such `k`: `a*c = a*(b*k)` by
associativity, and `mul_left_cancel₀ (a ≠ 0)` cancels `a`: `c = b*k`. That is the
witness `k` for `b ∣ c`. ∎
(⟸) `b ∣ c` means `∃ k : ℤ, c = b*k`. Then `a*c = a*(b*k) = (a*b)*k`, which is the
witness `k` for `a*b ∣ a*c`. ∎

**Mathlib name:** `Int.mul_dvd_mul_cancel_left ha : a * b ∣ a * c ↔ b ∣ c` (if the name has
drifted in the pinned toolchain, the 6-line proof below is total and uses only
`mul_left_cancel₀` + `ring`).

```lean
theorem dvd_mul_cancel_left_int {a b c : ℤ} (ha : a ≠ 0) :
    a * b ∣ a * c ↔ b ∣ c := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_left_cancel₀ ha (by rw [hk]; ring)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩
```
*(First branch: `hk : a*c = a*b*k`; the side goal is `a*c = a*(b*k)`; `rw [hk]; ring`
closes it. Second branch: `hk : c = b*k`; side goal `a*c = a*b*k`; `rw [hk]; ring`.)*

### Lemma 3 (`lock_dvd_shift`) — the uniform depth shift, **no case split**

**Statement (ℤ).** For all `s q : ℕ` and `t : ℤ`:

    (3:ℤ)^(s+q) ∣ (3:ℤ)^(s+1) * t  ↔  (3:ℤ)^q ∣ 3 * t.                 (L3)

**Proof — every step.**
*Step 1:* `pow_add : a^(m+n) = a^m * a^n` gives `(3:ℤ)^(s+q) = (3:ℤ)^s * (3:ℤ)^q`
(the exponent identity `s+q = s+q` is trivial — `pow_add` applies as-is).
*Step 2:* `pow_succ` gives `(3:ℤ)^(s+1) = (3:ℤ)^s * 3`, hence

    (3:ℤ)^(s+1) * t = ((3:ℤ)^s * 3) * t = (3:ℤ)^s * (3 * t)          (associativity/commutativity).

*Step 3:* By Steps 1–2 the claim (L3) is exactly

    (3:ℤ)^s * (3:ℤ)^q ∣ (3:ℤ)^s * (3*t)  ↔  (3:ℤ)^q ∣ (3*t),

which is Lemma 2 with `a := (3:ℤ)^s`, `b := (3:ℤ)^q`, `c := 3*t`, `a ≠ 0` because
`(3:ℤ)^s ≠ 0` (`positivity`; base `3 ≠ 0`). ∎

Note this is uniform in `q`, including `q = 0` (then `(L3)` reads
`3^s ∣ 3^(s+1)·t ↔ 1 ∣ 3·t`, i.e. true ↔ true) — no case analysis needed here.

```lean
theorem lock_dvd_shift (s q : ℕ) (t : ℤ) :
    (3:ℤ)^(s+q) ∣ (3:ℤ)^(s+1) * t ↔ (3:ℤ)^q ∣ 3 * t := by
  have h1 : (3:ℤ)^(s+q) = (3:ℤ)^s * (3:ℤ)^q := pow_add (3:ℤ) s q
  have h2 : (3:ℤ)^(s+1) * t = (3:ℤ)^s * (3 * t) := by rw [pow_succ]; ring
  rw [h1, h2]
  exact dvd_mul_cancel_left_int (by positivity)
```

### Lemma 4 (`lock_dvd_shift_one`) — the `q ≥ 1` refinement

**Statement (ℤ).** For `q : ℕ` with `1 ≤ q`, and `t : ℤ`:

    (3:ℤ)^q ∣ 3 * t  ↔  (3:ℤ)^(q-1) ∣ t.                               (L4)

**Proof — every step.**
*Step 1 (exponent):* since `1 ≤ q`, `(q-1) + 1 = q` exactly (no truncated subtraction:
`omega` from `1 ≤ q`).
*Step 2:* `pow_succ` at exponent `q-1` gives `(3:ℤ)^q = (3:ℤ)^(q-1) * 3 = 3 * (3:ℤ)^(q-1)`.
*Step 3:* (L4) becomes `3 * (3:ℤ)^(q-1) ∣ 3 * t ↔ (3:ℤ)^(q-1) ∣ t`, which is Lemma 2 with
`a := 3`, `b := (3:ℤ)^(q-1)`, `c := t`, `3 ≠ 0`. ∎

**Composite used in the forward direction** (`q := k+1`, so `(k+1) − 1 = k` by `omega`):

    (3:ℤ)^(s+(k+1)) ∣ (3:ℤ)^(s+1) * t   ⟹   (3:ℤ)^(k+1) ∣ 3*t   ⟹   (3:ℤ)^k ∣ t.   (L3∘L4)

```lean
theorem lock_dvd_shift_one (q : ℕ) (hq : 1 ≤ q) (t : ℤ) :
    (3:ℤ)^q ∣ 3 * t ↔ (3:ℤ)^(q-1) ∣ t := by
  have h1 : (3:ℤ)^q = 3 * (3:ℤ)^(q-1) := by
    rw [show q = (q-1) + 1 from by omega, pow_succ]; ring
  rw [h1]
  exact dvd_mul_cancel_left_int (by norm_num)
```

---

## 3. LEMMAS 5–6 (the stability bridge `c s ≡ c (k-1) [MOD 3^k]`)

### Lemma 5 (`c_stable_sub`) — the paid law, difference form, cast-safe

**Statement (ℤ).** For `v w : ℕ` with `v ≤ w`:

    ∃ d : ℤ, (c w : ℤ) - (c v : ℤ) = (3:ℤ)^(v+1) * d.                  (L5)

**Proof — every step.** Abbreviate `N := 3^(v+1)` (a `ℕ`), `A := c w`, `B := c v`.
*Input:* P2, i.e. `hstab : A % N = B % N` (in `ℕ`).
*Step 1 (divide-and-mod, in ℕ).* `Nat.div_add_mod` applied to `A` and to `B`:

    N * (A / N) + A % N = A,        N * (B / N) + B % N = B.          (both in ℕ)

*Step 2 (cast both whole equations to ℤ).* `exact_mod_cast` on each equation of Step 1
(casts move through `+`, `*`, and the numeral; the divisions and remainders stay `ℕ`
terms under their own casts — **no `ℤ`-mod lemma of any kind is needed**):

    (N:ℤ) * ↑(A/N) + ↑(A % N) = (A:ℤ),      (N:ℤ) * ↑(B/N) + ↑(B % N) = (B:ℤ).

Also cast `hstab` itself: `↑(A % N) = ↑(B % N)`, and `Nat.cast_pow : ↑N = (3:ℤ)^(v+1)`.
*Step 3 (subtract and cancel).* Put `d := ↑(A/N) − ↑(B/N)`. Then

    (A:ℤ) − (B:ℤ)
      = (N:ℤ)·↑(A/N) + ↑(A%N) − ((N:ℤ)·↑(B/N) + ↑(B%N))     [Step 2]
      = (N:ℤ)·(↑(A/N) − ↑(B/N)) + (↑(A%N) − ↑(B%N))          [regroup, ring]
      = (N:ℤ)·d + 0                                          [cast hstab: the two remainders are equal]
      = (3:ℤ)^(v+1) · d.                                     [Nat.cast_pow]
∎

```lean
theorem c_stable_sub (v w : ℕ) (hw : v ≤ w) :
    ∃ d : ℤ, (GSTTowerFire.c w : ℤ) - (GSTTowerFire.c v : ℤ)
      = (3:ℤ)^(v+1) * d := by
  have hstab := GSTGhostRay.c_stable v w hw
  have hA : (GSTTowerFire.c w : ℤ)
      = ((3^(v+1) : ℕ) : ℤ) * ((GSTTowerFire.c w / 3^(v+1) : ℕ) : ℤ)
        + ((GSTTowerFire.c w % 3^(v+1) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (GSTTowerFire.c w) (3^(v+1))).symm
  have hB : (GSTTowerFire.c v : ℤ)
      = ((3^(v+1) : ℕ) : ℤ) * ((GSTTowerFire.c v / 3^(v+1) : ℕ) : ℤ)
        + ((GSTTowerFire.c v % 3^(v+1) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (GSTTowerFire.c v) (3^(v+1))).symm
  have hrem : ((GSTTowerFire.c w % 3^(v+1) : ℕ) : ℤ)
      = ((GSTTowerFire.c v % 3^(v+1) : ℕ) : ℤ) := by
    exact_mod_cast hstab
  have hN : ((3^(v+1) : ℕ) : ℤ) = (3:ℤ)^(v+1) := Nat.cast_pow 3 (v+1)
  refine ⟨((GSTTowerFire.c w / 3^(v+1) : ℕ) : ℤ)
          - ((GSTTowerFire.c v / 3^(v+1) : ℕ) : ℤ), ?_⟩
  rw [hA, hB, hrem, ← hN]
  ring
```
*(If `Nat.cast_pow` as a term-mode lemma ever fails to elaborate as written, replace by
`by push_cast; rfl` — both are standard `norm_cast` lemmas.)*

### Lemma 6 (`lock_congr_transfer`) — the k-transfer, both directions

**Statement (ℤ).** For `m : ℤ`, `u k s : ℕ` with `1 ≤ k` and `k - 1 ≤ s`:

    (3:ℤ)^k ∣ 2*(u:ℤ)*(c s : ℤ) - m  ↔  (3:ℤ)^k ∣ 2*(u:ℤ)*(c (k-1) : ℤ) - m.   (L6)

**Proof — every step.** By Lemma 5 with `v := k-1`, `w := s` (legal: `k-1 ≤ s`), after
rewriting the exponent `(k-1)+1 = k` (valid since `1 ≤ k`), we get a `d : ℤ` with

    (c s : ℤ) − (c (k-1) : ℤ) = (3:ℤ)^k * d.                            (6.0)

*The key identity (a−b bookkeeping; the two `m`'s cancel; `u : ℕ` is cast once, at the
front, into `(u:ℤ)`, and never again):*

    (2u·c s − m) − (2u·c (k-1) − m)
      = 2u·(c s − c (k-1))          [the −m and +m cancel; factor 2u]                (6.1)
      = 2u·((3:ℤ)^k · d)           [by (6.0)]
      = (3:ℤ)^k · (2u·d).           [pull the power out: commutativity + associativity]

(⟹) Suppose `2u·c s − m = (3:ℤ)^k · t` (definition of ∣, witness `t`). Then by (6.1),

    2u·c (k-1) − m = (2u·c s − m) − (3:ℤ)^k·(2u·d)
                   = (3:ℤ)^k·t − (3:ℤ)^k·(2u·d) = (3:ℤ)^k · (t − 2u·d),

so the witness for the right side of (L6) is `t − 2u·d`. ∎
(⟸) Suppose `2u·c (k-1) − m = (3:ℤ)^k · t`. Then by (6.1) read additively,

    2u·c s − m = (2u·c (k-1) − m) + (3:ℤ)^k·(2u·d)
               = (3:ℤ)^k·t + (3:ℤ)^k·(2u·d) = (3:ℤ)^k · (t + 2u·d),

so the witness for the left side of (L6) is `t + 2u·d`. ∎

**Both directions in one line each:** `2u·c s − m ≡ 2u·c (k-1) − m [MOD (3:ℤ)^k]`, and the
two divisibilities differ by the explicit multiple `(3:ℤ)^k·(2u·d)` of (6.1).

```lean
theorem lock_congr_transfer (m : ℤ) (u k s : ℕ) (hk : 1 ≤ k) (hsk : k - 1 ≤ s) :
    (3:ℤ)^k ∣ 2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m ↔
    (3:ℤ)^k ∣ 2*(u:ℤ)*(GSTTowerFire.c (k-1) : ℤ) - m := by
  obtain ⟨d, hd⟩ := c_stable_sub (k-1) s hsk
  rw [show (k-1)+1 = k from by omega] at hd
  -- hd : (c s : ℤ) - (c (k-1) : ℤ) = (3:ℤ)^k * d
  have key : 2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m
      - (2*(u:ℤ)*(GSTTowerFire.c (k-1) : ℤ) - m)
      = (3:ℤ)^k * (2*(u:ℤ)*d) := by
    have hsplit : 2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m
        - (2*(u:ℤ)*(GSTTowerFire.c (k-1) : ℤ) - m)
        = 2*(u:ℤ)*((GSTTowerFire.c s : ℤ) - (GSTTowerFire.c (k-1) : ℤ)) := by ring
    rw [hsplit, hd]
    ring
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t - 2*(u:ℤ)*d, by linear_combination ht - key⟩
  · rintro ⟨t, ht⟩
    exact ⟨t + 2*(u:ℤ)*d, by linear_combination ht + key⟩
```
*(The two `linear_combination` certificates are exactly the two computations displayed
above: `goal = ht − key` resp. `goal = ht + key` as polynomial identities.)*

### 3bis. THE MOD-FORM, in the repo's `mul_congr_mod / add_congr_mod` style (optional)

The repo's congruence engine (`GSTClimbInfiniteFamily.mul_congr_mod`, `add_congr_mod`,
lines 780–805, built on `GSTDiagonalRead.add_mod_of_dvd`) works in `ℕ`. The identical
pattern in `ℤ` — each a one-liner through the core rewrites `Int.add_mod`
(`(a+b) % n = ((a%n)+(b%n)) % n`) and `Int.mul_mod` (`(a*b) % n = ((a%n)*(b%n)) % n`)
*(in the v4.33 toolchain these may be spelled `Int.add_emod` / `Int.mul_emod`; both
aliases resolve)*:

```lean
theorem zmul_congr_mod (a b c n : ℤ) (h : a % n = b % n) :
    (a * c) % n = (b * c) % n := by rw [Int.mul_mod, Int.mul_mod, h]

theorem zadd_congr_mod (a b c n : ℤ) (h : a % n = b % n) :
    (a + c) % n = (b + c) % n := by rw [Int.add_mod, Int.add_mod, h]
```

*The mod-form of the bridge.* If preferred, (L6) can be run through mod-equalities
instead of witnesses:

    (2u·c s − m) % 3^k
      = ((2u·c s) % 3^k − m % 3^k) % 3^k                       [Int.sub_mod]
      = ((((2u) % 3^k) · ((c s : ℤ) % 3^k)) % 3^k − m % 3^k) % 3^k   [Int.mul_mod]
      = ((((2u) % 3^k) · ((c (k-1) : ℤ) % 3^k)) % 3^k − m % 3^k) % 3^k   [stability, below]
      = ((2u·c (k-1)) % 3^k − m % 3^k) % 3^k                   [Int.mul_mod, backwards]
      = (2u·c (k-1) − m) % 3^k.                                 [Int.sub_mod, backwards]

where the stability input is `(c s : ℤ) % (3:ℤ)^k = (c (k-1) : ℤ) % (3:ℤ)^k`, obtained
either directly from P2 by the `Nat→Int` mod cast (`Int.natCast_mod : ↑(a % b) = (a:ℤ) % (b:ℤ)`
+ `Nat.cast_pow`, if available under that name in the pinned Mathlib), or — the cast-safe
route — from Lemma 5: `(c s : ℤ) = (c (k-1) : ℤ) + (3:ℤ)^k·d` gives, via `Int.add_mod`,
`Int.mul_mod`, `(3:ℤ)^k % (3:ℤ)^k = 0` and `0 % n = 0`:

    (c s : ℤ) % 3^k = (((c (k-1) : ℤ) % 3^k) + (((3:ℤ)^k)·d % 3^k)) % 3^k
                   = ((c (k-1) : ℤ) % 3^k + 0) % 3^k
                   = (c (k-1) : ℤ) % 3^k.

**Recommendation:** formalize with the witness/difference forms (L1)–(L6) as primary —
they need *no* `ℤ`-mod lemma and no `Int.natCast_mod`; keep §3bis as the
style-consistency mirror (it proves the same statements, so either can be swapped in).

---

## 4. FORWARD DIRECTION — `thin_of_lock` (Lock ⟹ ThinSolution)

**Claim.** For `m : ℤ`, `u : ℕ`:

    (H)  ∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
           (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s
    ⟹  ThinSolution m u, i.e. ∀ k ≥ 1, (3:ℤ)^k ∣ 2*(u:ℤ)*(c (k-1) : ℤ) - m.

**Proof, fully expanded.** Fix `k : ℕ` with `1 ≤ k`. *(This is the only place the outer
`∀ q` of (H) is ever used — at the single value `q := k+1`.)*

*Step 1 (instantiate (H)).* Take `q := k+1`. Obtain `S` such that for every `s ≥ S`:

    (3:ℤ)^(s+(k+1)) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s.         (H₁)

*Step 2 (choose the depth).* Set `s := max S (k-1)`. Then `S ≤ s` (`Nat.le_max_left`)
and `k-1 ≤ s` (`Nat.le_max_right`). **Why the max is unavoidable:** (H₁) only speaks for
`s ≥ S`, and `S` can exceed `k-1`; the target level `c (k-1)` is reached from the deep
coefficient `c s` through the stability law — this is exactly what Lemma 6 is for.

*Step 3 (witness identity).* Apply (H₁) at this `s`, and rewrite its divisibility target
by Lemma 1 (L1):

    (3:ℤ)^(s+(k+1)) ∣ (3:ℤ)^(s+1) * (2u·c s − m).                       (H₂)

*Step 4 (shift by L3).* Lemma 3 with `(s, q, t) := (s, k+1, 2u·c s − m)` turns (H₂) into

    (3:ℤ)^(k+1) ∣ 3 * (2u·c s − m).                                     (H₃)

*Step 5 (cancel one 3 by L4).* Lemma 4 with `q := k+1` (legal: `1 ≤ k+1`; note
`(k+1) − 1 = k` exactly, by `omega` under `1 ≤ k+1`) turns (H₃) into

    (3:ℤ)^k ∣ 2u·c s − m.                                              (H₄)

*Step 6 (transfer to the target level by L6).* Lemma 6 applies: its hypotheses `1 ≤ k`
and `k-1 ≤ s` are exactly what Steps 0–2 ensure (`hk : 1 ≤ k`; `hsk : k-1 ≤ s` from the
max). Its `.mp` direction converts (H₄) into

    (3:ℤ)^k ∣ 2u·c (k-1) − m,

which is precisely `ThinSolution m u` at `k`. ∎

**Edge case audit (`k = 1`).** Then `k-1 = 0`, `s := max S 0 = S ≥ 0`, `c_stable` is
invoked with `v := 0`, `w := s`, modulus `3^(0+1) = 3`: `c s % 3 = c 0 % 3 = 1 % 3`.
Chain reads: `3^1 ∣ 2u·c s − 1·m` ⟹ `3 ∣ 2u·c 0 − m = 2u − m` (using `c 0 = 1`, though
the lemma needs no value of `c 0`). Exponent arithmetic: `(k-1)+1 = (0)+1 = 1 = k` ✓,
`(k+1)-1 = 1 = k` ✓ — both by `omega` under `1 ≤ k`.

```lean
theorem thin_of_lock (m : ℤ) (u : ℕ)
    (H : ∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s) :
    ThinSolution m u := by
  intro k hk
  obtain ⟨S, hS⟩ := H (k+1)
  have hs1 : S ≤ max S (k-1) := Nat.le_max_left _ _
  have hs2 : k-1 ≤ max S (k-1) := Nat.le_max_right _ _
  have hstep := hS (max S (k-1)) hs1
  rw [lockWitness_factor] at hstep
  have h1 := (lock_dvd_shift (max S (k-1)) (k+1) _).mp hstep
  have h2 := (lock_dvd_shift_one (k+1) (by omega) _).mp h1
  rw [show (k+1)-1 = k from by omega] at h2
  exact (lock_congr_transfer m u k (max S (k-1)) hk hs2).mp h2
```

---

## 5. BACKWARD DIRECTION — `lock_of_thin` (ThinSolution ⟹ Lock)

**Claim.** For `m : ℤ`, `u : ℕ`:

    (T)  ThinSolution m u, i.e. ∀ k ≥ 1, (3:ℤ)^k ∣ 2*(u:ℤ)*(c (k-1) : ℤ) - m
    ⟹  ∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
          (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s.

**The uniform witness: `S := q` (works for every `q`, no `max`, no case-dependent choice).**
*(Alternatives that also work: `S := q - 2` in ℕ truncated arithmetic, and the branch
comment's `S := max 2 (q-1)`; see the audit at the end of the section.)*

**Proof, fully expanded.** Fix `q : ℕ`; choose `S := q`. Let `s : ℕ` with `S ≤ s`, i.e.
`q ≤ s`. By Lemma 1 the goal is equivalent to

    (3:ℤ)^(s+q) ∣ (3:ℤ)^(s+1) * (2u·c s − m).                           (G)

**Case A: `q ≤ 1`.** Then `s + q ≤ s + 1`, so

    (3:ℤ)^(s+q) ∣ (3:ℤ)^(s+1)                    [pow_dvd_pow 3 (s+q ≤ s+1), by omega]
    (3:ℤ)^(s+1) ∣ (3:ℤ)^(s+1) * (2u·c s − m)     [dvd_mul_right]

and `Dvd.Dvd.trans` closes (G). *(No hypothesis on `s`, `u`, `m` is used — this case is
the automatic baseline `3^s`-divisibility; `q = 0` and `q = 1` are both covered.)*

**Case B: `2 ≤ q`.** Reduce (G) by the two power lemmas:

* (G) ⟺ `(3:ℤ)^q ∣ 3 * (2u·c s − m)` by Lemma 3 (uniform, no side condition);
* ⟺ `(3:ℤ)^(q-1) ∣ 2u·c s − m` by Lemma 4 (legal: `1 ≤ q`).

Now prove this. Set `k := q-1`, so `1 ≤ k` (from `2 ≤ q`) — **this is the only value of
`k` at which (T) is invoked.**

*Step 1 (thin at k).* (T) at `k := q-1` (with `1 ≤ q-1`) gives

    (3:ℤ)^(q-1) ∣ 2u·c ((q-1)-1) − m.                                  (T₁)

Note `((q-1)-1) = q-2` **exactly** (no truncation: `2 ≤ q`), and `k - 1 = (q-1)-1`, so
`(T₁)` is *syntactically* the right-hand side of Lemma 6 at `k := q-1`.

*Step 2 (stability at depth s).* Lemma 6's second hypothesis is `k-1 ≤ s`, i.e.
`(q-1)-1 = q-2 ≤ s`; this holds because `q ≤ s` and `q ≥ 2` give `s ≥ q ≥ q-2` (`omega`).
Lemma 6 with `.mpr` converts (T₁) into

    (3:ℤ)^(q-1) ∣ 2u·c s − m,

which is exactly the reduced goal. ∎

**Edge case audit.**
* `q = 0`: Case A; `S := 0`; need `3^(s+0) ∣ 3^(s+1)·(2u·c s − m)` for all `s ≥ 0` —
  automatic ✓ (this is `worldtraceWitness_baseline`'s content, at general `m`).
* `q = 1`: Case A; `S := 1`; `3^(s+1) ∣ 3^(s+1)·(2u·c s − m)` for all `s ≥ 1` —
  automatic ✓.
* `q = 2`: Case B; `k := q-1 = 1`, `(T₁)` is `3^1 ∣ 2u·c ((1)-1) − m = 2u·c 0 − m`;
  stability invoked with `v := 0`, `w := s ≥ S = 2 ≥ 0`, modulus `3^(0+1) = 3` ✓;
  exponent `(q-1)-1 = 0` exactly since `q ≥ 2` ✓.
* Truncated-subtraction sites, all guarded: `(k-1)` under `1 ≤ k` (Lemma 6 + T's own
  guard); `(q-1)` under `1 ≤ q` (Lemma 4 guard, from `2 ≤ q` in Case B);
  `((q-1)-1)` under `2 ≤ q`; `(k+1)-1` under `1 ≤ k+1` (§4 Step 5); `(k-1)+1` under
  `1 ≤ k` (§3 Lemma 6). Every one is closed by `omega` with the guard in context.
* On the alternative witnesses: `S := q-2` (ℕ truncated) also works — for `q ≤ 2` it
  evaluates to `0`, and both small cases are automatic for **every** `s`; for `q ≥ 3`,
  `q-2` is exactly the Case-B requirement. `S := max 2 (q-1)` (the branch file's
  comment) works too: `q ≤ 2` gives `2` (automatic cases), `q ≥ 3` gives `q-1 ≥ q-2`.
  `S := q` is chosen as primary because it needs neither `max` nor truncated
  subtraction and is obviously uniform.

```lean
theorem lock_of_thin (m : ℤ) (u : ℕ) (T : ThinSolution m u) :
    ∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s := by
  intro q
  refine ⟨q, ?_⟩
  intro s hs
  rw [lockWitness_factor]
  rcases Nat.lt_or_ge q 2 with hq | hq
  · -- q ≤ 1: automatic baseline
    exact (pow_dvd_pow (3:ℤ) (by omega)).trans (dvd_mul_right _ _)
  · -- 2 ≤ q: reduce, then thin + stability
    have hthin := T (q-1) (by omega)
    rw [lock_dvd_shift s q (2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m),
        lock_dvd_shift_one q (by omega) (2*(u:ℤ)*(GSTTowerFire.c s : ℤ) - m)]
    exact (lock_congr_transfer m u (q-1) s (by omega) (by omega)).mpr hthin
```

*(`intro q` / `T (q-1) …` unfold the `def ThinSolution` — both moves have direct repo
precedents, see §0. The two `by omega`s in the last line close `1 ≤ q-1` from `hq : 2 ≤ q`
and `(q-1)-1 ≤ s` from `hs : q ≤ s` and `hq`. The term `c ((q-1)-1)` produced by `T` is
syntactically the right side of Lemma 6 at `k := q-1`, so `.mpr hthin` typechecks with no
further rewriting.)*

---

## 6. ASSEMBLY — `lock_iff_thin_solution`

```lean
theorem lock_iff_thin_solution (m : ℤ) (u : ℕ) :
    (∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s)
      ↔ ThinSolution m u :=
  ⟨thin_of_lock m u, lock_of_thin m u⟩
```

**Dependency graph (nothing outside §0's paid facts + core Mathlib):**

    GSTTowerFire.four_pow_three_pow_eq ──┐
                                         ├─► L1 lockWitness_factor
    (cast precedent P3, same script)     │
                                         │
    mul_left_cancel₀ (core)  ──► L2 dvd_mul_cancel_left_int ─► L3 lock_dvd_shift ─┐
                                                                                 ├─► §4, §5
                                        L4 lock_dvd_shift_one ────────────────────┘
                                         │
    GSTGhostRay.c_stable ──► L5 c_stable_sub ──► L6 lock_congr_transfer ─┘
    (via Nat.div_add_mod + exact_mod_cast;  no ℤ-mod lemmas anywhere)

---

## 7. THE EXACT LEAN LEMMA CHAIN (signatures only)

Primary chain (all in namespace `GSTMahlerSix`, with `open GSTTowerFire (c)` in force;
write `c` for `GSTTowerFire.c`):

```lean
-- §1: the witness identity (m-general form of paid P3)
theorem lockWitness_factor (m : ℤ) (u s : ℕ) :
    2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s
      = (3:ℤ)^(s+1) * (2*(u:ℤ)*(c s : ℤ) - m)

-- §2: power bookkeeping
theorem dvd_mul_cancel_left_int {a b c : ℤ} (ha : a ≠ 0) :
    a * b ∣ a * c ↔ b ∣ c

theorem lock_dvd_shift (s q : ℕ) (t : ℤ) :
    (3:ℤ)^(s+q) ∣ (3:ℤ)^(s+1) * t ↔ (3:ℤ)^q ∣ 3 * t

theorem lock_dvd_shift_one (q : ℕ) (hq : 1 ≤ q) (t : ℤ) :
    (3:ℤ)^q ∣ 3 * t ↔ (3:ℤ)^(q-1) ∣ t

-- §3: the stability bridge
theorem c_stable_sub (v w : ℕ) (hw : v ≤ w) :
    ∃ d : ℤ, (c w : ℤ) - (c v : ℤ) = (3:ℤ)^(v+1) * d

theorem lock_congr_transfer (m : ℤ) (u k s : ℕ) (hk : 1 ≤ k) (hsk : k - 1 ≤ s) :
    (3:ℤ)^k ∣ 2*(u:ℤ)*(c s : ℤ) - m ↔
    (3:ℤ)^k ∣ 2*(u:ℤ)*(c (k-1) : ℤ) - m

-- §4–6: the two directions and the iff
theorem thin_of_lock (m : ℤ) (u : ℕ)
    (H : ∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s) :
    ThinSolution m u

theorem lock_of_thin (m : ℤ) (u : ℕ) (T : ThinSolution m u) :
    ∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s

theorem lock_iff_thin_solution (m : ℤ) (u : ℕ) :
    (∀ q : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (3:ℤ)^(s+q) ∣ 2*(u:ℤ)*((4:ℤ)^(3^s)-1) - (3*m)*(3:ℤ)^s)
      ↔ ThinSolution m u
```

Style-match alternates (§3bis; prove the same statements via mod-equalities, in the
`GSTClimbInfiniteFamily.mul_congr_mod / add_congr_mod` pattern):

```lean
theorem zmul_congr_mod (a b c n : ℤ) (h : a % n = b % n) : (a * c) % n = (b * c) % n
theorem zadd_congr_mod (a b c n : ℤ) (h : a % n = b % n) : (a + c) % n = (b + c) % n
theorem c_stable_mod_int (v w : ℕ) (hw : v ≤ w) :
    (c w : ℤ) % (3:ℤ)^(v+1) = (c v : ℤ) % (3:ℤ)^(v+1)
theorem lock_congr_mod (m : ℤ) (u k s : ℕ) (hk : 1 ≤ k) (hsk : k - 1 ≤ s) :
    (2*(u:ℤ)*(c s : ℤ) - m) % (3:ℤ)^k
      = (2*(u:ℤ)*(c (k-1) : ℤ) - m) % (3:ℤ)^k
```

---

## 8. NUMERICAL RECEIPTS (exact big integers, Python `int`)

Script: `/home/z/my-project/tool-results/verify_B1.py` (mirror kept at `/tmp/verify_B1.py`).
`c(s) := (4^(3^s) − 1) // 3^(s+1)`.

```
c 0..4: [1, 7, 9709, 222399981598543, 24057640120673299065081231814259802792690247621]
c_stable 0<=v<=w<=8: True
witness identity (m in [-9,9], u in [0,11], s in [0,5]): True
reduction lemmas (s<5, q<7, 9 t-values): True            [L3 and L4, incl. q=0,1 edge]
c-transfer (|m|<=3, u<7, 1<=k<=6, k-1<=s<8): True        [L6 both directions]
```

Hensel cores `u = ρ_∞(m) mod 3^12` (the non-vacuity check: `ThinSolution` is satisfiable
for every `m` coprime to nothing in particular — for **all** `m` tested, since `2·c(k-1)` is
always invertible mod `3^k` because `c ≡ 1 [MOD 3]`):

```
m=+1: core u mod 3^12 = 125102, ThinSolution(12) = True, lock(q<=5, s<=7) = True
m=+7: core u mod 3^12 = 344273, ThinSolution(12) = True, lock(q<=5, s<=7) = True
m=-1: core u mod 3^12 = 406339, ThinSolution(12) = True, lock(q<=5, s<=7) = True
m=+5: core u mod 3^12 =  94069, ThinSolution(12) = True, lock(q<=5, s<=7) = True
m=-5: core u mod 3^12 = 437372, ThinSolution(12) = True, lock(q<=5, s<=7) = True
m=-7: core u mod 3^12 = 187168, ThinSolution(12) = True, lock(q<=5, s<=7) = True
m=+2: core u mod 3^12 = 250204, ThinSolution(12) = True, lock(q<=5, s<=7) = True
m=-2: core u mod 3^12 = 281237, ThinSolution(12) = True, lock(q<=5, s<=7) = True
```

Sanity: `u mod 3` of each core equals `2m mod 3` (e.g. `m=1: 125102 ≡ 2`; `m=−1: 406339 ≡ 1`),
i.e. the lock at `k = 1` reads `2u ≡ m [MOD 3]` — matching the target file's header note
"`u ≡ 2m ≡ 2 [MOD 3]` for the three non-riders".

Breaking test (both sides break in the matching way): taking the `m = 1` core and adding
`3^10` to `u` (a depth-10 core) gives

```
shift=3^0: ThinSolution valid for k <= 0;  lock valid for q <= 1
shift=3^10: ThinSolution valid for k <= 10; lock valid for q <= 10
```

(the lock's search window was capped at `s ≤ 8`; with the window opened past `s = 10` the
lock for the depth-10 core holds through `q = 11 = 10+1`, exactly the off-by-one
`lock-depth q ↔ thin-depth k = q−1` of Lemmas 3–4). The pure arithmetic of every lemma
(L1), (L3), (L4), (L6) was additionally verified brute-force over the stated ranges,
including the `q = 0` and `q = 1` edges and `t = 0`.

---

## 9. BOOKKEEPING: WHAT IS PAID, WHAT IS NEW, RISKS

**Paid and reused verbatim:**
`GSTTowerFire.four_pow_three_pow_eq` (P1), `GSTGhostRay.c_stable` (P2), and the proof
*pattern* of `worldtraceWitness_factor` (P3 — Lemma 1 is its general-`m` form with the
same 4-line script). Every tactic used (`exact_mod_cast`, `rw`, `ring`, `omega`,
`linear_combination`, `positivity`, `pow_dvd_pow (3:ℤ)`, `Dvd.trans`, `dvd_mul_right`,
`Nat.div_add_mod`, `pow_succ`, `pow_add`, `mul_left_cancel₀`, `Nat.le_max_left/right`,
`Nat.lt_or_ge`, `Nat.cast_pow`, `rcases/obtain/refine`) has a direct in-repo precedent
except `mul_left_cancel₀`/`Nat.cast_pow`, which are core `norm_cast`/`group_with_zero`
lemmas (no risk).

**New (this document, all proved above in full):**
L1 (general `m`), L2, L3, L4, L5, L6, `thin_of_lock`, `lock_of_thin`, the assembly.

**Name-drift risk register (pinned toolchain `v4.33.0-rc2`):**
* `Int.mul_dvd_mul_cancel_left` (L2's Mathlib twin): if absent/renamed, use the attached
  6-line proof (only `mul_left_cancel₀` + `ring`).
* `Int.add_mod` / `Int.mul_mod` / `Int.sub_mod` (only in the optional §3bis route): in
  newer cores these are spelled `Int.add_emod` / `Int.mul_emod` / `Int.sub_emod`; both
  aliases exist in Mathlib's compat layer. The **primary chain does not use them**.
* `Int.natCast_mod` (only the direct cast in the optional §3bis `c_stable_mod_int`):
  if absent, derive `(c w : ℤ) % (3:ℤ)^(v+1) = (c v : ℤ) % (3:ℤ)^(v+1)` from Lemma 5 by
  `Int.add_mod`/`Int.mul_mod`/`Int.mod_self` as displayed in §3bis — the primary chain
  never needs it.
* `Nat.cast_pow` as a term (`have hN : ... := Nat.cast_pow 3 (v+1)`): if elaboration is
  fussy, replace with `by push_cast; rfl`.

**No gaps:** every exponent identity (`(k-1)+1 = k`, `(k+1)-1 = k`, `q = (q-1)+1`,
`(q-1)-1 = q-2`), every cast (`(u:ℤ)` once; `(c s : ℤ)`; the whole-equation ℕ→ℤ casts of
Step 2 in Lemma 5), every sign (`−m` cancellation in (6.1); `3m·3^s = 3^(s+1)·m` in §1),
and every truncated-subtraction guard (`1 ≤ k`, `1 ≤ q`, `2 ≤ q`) is explicit above.
