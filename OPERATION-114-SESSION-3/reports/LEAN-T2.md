# LEAN-T2 — The exact spine and the first nonlinear boundary (integer form)

Seat: LEAN-T2 (Lean formalisation), wave 2, Operation 114. Date 2026-12-29.
Toolchain: Lean 4.33.0-rc2 core only (`leanprover/lean4:v4.33.0-rc2`, pinned by `lean-toolchain` in the seat directory). No imports, no Mathlib, no `ring`, no `norm_num`, no `decide` beyond small numerals.

Files (all inside `operation-114/wave-2/LEAN-T2/`):

| file | purpose |
|---|---|
| `spine.lean` | the formalisation (52 theorems, 696 lines) |
| `spine.log` | compiler output of the final compile, with exit status and wall time |
| `pycheck.py` | Python cross-check of every formalised statement (`python3 -I`) |
| `pycheck-output.txt` | its output after the final compile (exit 0, `FAILS: none`) |
| `lean-toolchain` | pins the toolchain |

## 1. Summary

Goals A, B, C and D are all proved, plus the full valuation form of Goal A and a general form of the "trap door". Nothing is left with `sorry`/`admit`; every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.

Definitions (`d`, `e`, `q` as suggested by the brief; `v3` added):

```lean
def d (p x : Nat) : Nat := x / 3 ^ p % 3
def e (s : Nat) : Nat := (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)
def q : Nat → Nat
  | 0 => 0
  | j + 1 => q j + j                      -- q j = C(j,2), see two_mul_q
def v3 : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 3 = 0 then v3 ((n + 1) / 3) + 1 else 0
```

## 2. What is proved (exact Lean statements)

### Goal D — warm-up by `decide` (checked against Python first)

```lean
theorem quadratic_edge_instances :                                   -- (a,s,j) = (0,1,1), (0,1,2), (1,1,1), (0,2,1)
    d 4 (4 ^ (0 + 3 ^ 1 * 1)) = (d 2 (4 ^ 0 * 1 * e 2) + 2) % 3 ∧
    d 4 (4 ^ (0 + 3 ^ 1 * 2)) = (d 2 (4 ^ 0 * 2 * e 2) + 2) % 3 ∧
    d 4 (4 ^ (1 + 3 ^ 1 * 1)) = (d 2 (4 ^ 1 * 1 * e 2) + 2) % 3 ∧
    d 6 (4 ^ (0 + 3 ^ 2 * 1)) = (d 3 (4 ^ 0 * 1 * e 3) + 2) % 3

theorem quadratic_edge_values :                                       -- the digits behind it: 64 = 2101₃, 256 = 100111₃
    d 4 (4 ^ 3) = 0 ∧ d 2 (e 2) = 1 ∧ d 4 (4 ^ 6) = 2 ∧ d 2 (2 * e 2) = 0 ∧
    d 4 (4 ^ 4) = 0 ∧ d 2 (4 * e 2) = 1 ∧ d 6 (4 ^ 9) = 2 ∧ d 3 (e 3) = 0

theorem first_hit_at_quadratic_edge :                                 -- first digit 2 exactly at 2s+2 ("trap door")
    ((∀ p, p < 2 * 1 + 2 → d p (4 ^ (0 + 3 ^ 1 * 7)) ≠ 2) ∧ d (2 * 1 + 2) (4 ^ (0 + 3 ^ 1 * 7)) = 2) ∧
    ((∀ p, p < 2 * 1 + 2 → d p (4 ^ (1 + 3 ^ 1 * 19)) ≠ 2) ∧ d (2 * 1 + 2) (4 ^ (1 + 3 ^ 1 * 19)) = 2) ∧
    ((∀ p, p < 2 * 2 + 2 → d p (4 ^ (0 + 3 ^ 2 * 16)) ≠ 2) ∧ d (2 * 2 + 2) (4 ^ (0 + 3 ^ 2 * 16)) = 2) ∧
    ((∀ p, p < 2 * 2 + 2 → d p (4 ^ (1 + 3 ^ 2 * 4)) ≠ 2) ∧ d (2 * 2 + 2) (4 ^ (1 + 3 ^ 2 * 4)) = 2) ∧
    7 % 3 ≠ 0 ∧ 19 % 3 ≠ 0 ∧ 16 % 3 ≠ 0 ∧ 4 % 3 ≠ 0
```

Note on the four suggested instances: Python showed that only two of them ((0,1,2), (0,2,1)) carry a digit 2 at the edge, and none of the four has its *first* digit 2 at 2s+2 — (0,1,1) hits at 2s+1 = 3, (0,1,2) at s+1 = 2, (1,1,1) is 256 = 100111₃ which is quiet, (0,2,1) hits at 4. So they are proved as instances of the edge law (`quadratic_edge_instances`), and genuine first-hit instances ((0,1,7), (1,1,19), (0,2,16), (1,2,4)) were searched for in Python and then decided.

### Goal A — LTE for the base 4 at the stabilised exponents

```lean
theorem pow4_3s_eq (s : Nat) : 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * e s        -- e s is an exact integer
theorem dvd_pow4 (s : Nat) : 3 ^ (s + 1) ∣ 4 ^ (3 ^ s) - 1                  -- A(i)
theorem e_succ (s : Nat) :
    e (s + 1) = e s * (1 + 3 ^ (s + 1) * e s + 3 ^ (2 * s + 1) * e s * e s) -- stabilised recursion
theorem e_mod_three (s : Nat) : e s % 3 = 1                                -- e(s) is a unit
theorem not_dvd_pow4 (s : Nat) : ¬ 3 ^ (s + 2) ∣ 4 ^ (3 ^ s) - 1            -- A(ii): valuation exactly s+1
```

Route: `factor_succ` proves `4^(3^(s+1)) - 1 = 3^(s+2) * (e s * G)` from the factorisation `x^3 - 1 = (x-1)(x^2+x+1)` (written as `cube_fact` with `x = 1 + t` to avoid truncated subtraction) and `three_unit`: when `y = 3z` the second factor is `3 * (1 + y + z*y)`.

Full valuation form (bonus, via the explicit `v3`):

```lean
theorem v3_spec (n : Nat) (hn : 1 ≤ n) :
    n = 3 ^ v3 n * (n / 3 ^ v3 n) ∧ (n / 3 ^ v3 n) % 3 ≠ 0
theorem lte_pow4 (n : Nat) (hn : 1 ≤ n) :
    3 ^ (v3 n + 1) ∣ 4 ^ n - 1 ∧ ¬ 3 ^ (v3 n + 2) ∣ 4 ^ n - 1
```

### Goal B — Theorem I (exact spine)

```lean
theorem four_pow_K_decomp (a j s : Nat) :                               -- the decomposition behind both theorems
    ∃ c, 4 ^ (a + 3 ^ s * j) = 4 ^ a + 3 ^ (s + 1) * (4 ^ a * j * e s)
        + 3 ^ (2 * s + 2) * (4 ^ a * q j * e s * e s + 3 ^ (s + 1) * (4 ^ a * (e s * e s * e s) * c))

theorem theorem_I (a j s i : Nat) (ha : 4 ^ a < 3 ^ (s + 1)) (hi : i ≤ s) :
    d (s + 1 + i) (4 ^ (a + 3 ^ s * j)) = d i ((4 ^ a * j * e s) % 3 ^ (s + 1))
theorem theorem_I' (a j s i : Nat) (ha : 4 ^ a < 3 ^ (s + 1)) (hi : i ≤ s) :
    d (s + 1 + i) (4 ^ (a + 3 ^ s * j)) = d i (4 ^ a * j * e s)
theorem theorem_I_low (a j s i : Nat) (hi : i ≤ s) :
    d i (4 ^ (a + 3 ^ s * j)) = d i (4 ^ a)
```

Valid for every `s` (the hypothesis `s ≥ 1` is not needed) and every `j ≥ 0`. The hypothesis actually needed is exactly `4 ^ a < 3 ^ (s + 1)`; Python shows it cannot be dropped (390/390 violations with `4^a ≥ 3^(s+1)`).

### Goal C — Theorem II (first nonlinear boundary), integer form

```lean
theorem binom_quad (x j : Nat) : ∃ c, (1 + x) ^ j = 1 + j * x + x * x * q j + x * x * x * c
theorem two_mul_q (j : Nat) : 2 * q j = j * (j - 1)                      -- q j = C(j,2)
theorem q_mod_three (j : Nat) (hj : j % 3 ≠ 0) : q j % 3 = (j + 2) % 3     -- C(j,2) ≡ j + 2 (mod 3) when 3 ∤ j

theorem edge_exact (a j s : Nat) (ha : 4 ^ a < 3 ^ (s + 1)) :             -- exact for EVERY j (no hypothesis on j mod 3)
    d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) =
      ((4 ^ a * j * e s) / 3 ^ (s + 1) + 4 ^ a * q j * e s * e s) % 3
theorem L_exact (a j s : Nat) :                                          -- the row-(s+1) observation, exact value
    d (s + 1) (4 ^ a * j * e (s + 1)) =
      ((4 ^ a * j * e s) / 3 ^ (s + 1) + (4 ^ a * j * e s) * e s
        + 3 ^ s * ((4 ^ a * j * e s) * e s * e s)) % 3
theorem Ls (a j s : Nat) (hs : 1 ≤ s) :
    d (s + 1) (4 ^ a * j * e (s + 1)) = ((4 ^ a * j * e s) / 3 ^ (s + 1) + j) % 3

theorem theorem_II (a j s : Nat) (hs : 1 ≤ s) (hj : j % 3 ≠ 0) (ha : 4 ^ a < 3 ^ (s + 1)) :
    d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = (d (s + 1) (4 ^ a * j * e (s + 1)) + 2) % 3
theorem theorem_II' (a j s : Nat) (hs : 1 ≤ s) (hj : j % 3 ≠ 0) (ha : 4 ^ a < 3 ^ (s + 1)) :
    d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = ((4 ^ a * j * e s) / 3 ^ (s + 1) + j + 2) % 3
theorem trap_door    ... (hL : d (s + 1) (4 ^ a * j * e (s + 1)) = 0) : d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = 2
theorem suppression  ... (hL : d (s + 1) (4 ^ a * j * e (s + 1)) = 1) : d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = 0
theorem cancellation ... (hL : d (s + 1) (4 ^ a * j * e (s + 1)) = 2) : d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = 1
```

How `theorem_II` translates to the u* form of the brief (also recorded as a comment in the file): with u* = log(4)/3 in Z_3, `e(s) = u* + 3^(s+1) u*^2/2 + O(3^(2s+2))`, so u* ≡ e(s) (mod 3^(s+1)) and u* ≡ e(s+1) (mod 3^(s+2)). Hence for i ≤ s the brief's `L_i = d_i(4^a j u*)` equals `d_i(4^a j e(s))`, which is the right-hand side of `theorem_I'`; and `L_(s+1) = d_(s+1)(4^a j e(s+1))`, the right-hand side of `theorem_II`. The "+ 2" is the discrepancy `C(j,2) - j ≡ 2 (mod 3)` between the quadratic coefficient of `(1+x)^j` and the linear prediction (`Ls` vs `edge_exact`). The file constructs no 3-adic object.

### General trap door (Theorem S of the C-AMP seat)

```lean
theorem first_hit_at_quadratic_edge_general (a j s : Nat) (hs : 1 ≤ s) (hj : j % 3 ≠ 0)
    (ha : 4 ^ a < 3 ^ (s + 1)) (hlow : ∀ i, i ≤ s → d i (4 ^ a) ≠ 2)
    (hlin : ∀ i, i ≤ s → d i (4 ^ a * j * e s) ≠ 2) (hL : d (s + 1) (4 ^ a * j * e (s + 1)) = 0) :
    (∀ p, p < 2 * s + 2 → d p (4 ^ (a + 3 ^ s * j)) ≠ 2) ∧ d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = 2
```

It assembles `theorem_I_low`, `theorem_I'` and `trap_door`; `first_hit_K21_derived` re-derives the (0,1,7) instance from it.

Supporting lemmas (all proved): `three_pow_pos`, `pow3_succ_mod`, `pow4_mod_three`, `digit_shift`, `digit_eq_of_mod`, `digit_add_multiple`, `pow_three`, `cube_fact`, `three_unit`, `factor_succ`, `q_add_three`, `q_mod_aux`, `decomp_algebra`, `pow3_sq`, `pow3_sq_pointwise`, `decomp_regroup`, `four_pow_K_regrouped`, `four_pow_K_low`, `tail_lt`, `split_add`, `not_dvd_of_rem`, `v3_of_dvd`, `v3_of_not_dvd`, `v3_eq_zero_of_not_dvd`, `v3_spec_aux`.

## 3. What is unfinished (recorded in the file under "UNFINISHED (statements only, not proved)")

1. Theorem Q for `3 | j` (the `v = v_3(j) > 0` case of the C-AMP seat): only `v = 0` is proved. The `(L_(s+1)+2) % 3` formula is false when `3 | j` (Python: 0/1082 hold), so the hypothesis is sharp, not an omission of convenience.
2. A weakening of `4 ^ a < 3 ^ (s + 1)` in Theorem I: cannot be dropped (390/390 violations); a correct weakening would replace the low block `4^a` by its residue mod `3^(s+1)` — not attempted.
3. Theorem III of the brief (arbitrarily delayed cancellation): not touched, out of scope.

## 4. Compile receipt

```
$ cd operation-114/wave-2/LEAN-T2 && export PATH="$HOME/.elan/bin:$PATH" && lean spine.lean
exit status: 0
wall: 12.05 s        peak RSS of lean: 595 MB
lines of output: 52  (all of them #print axioms lines)   errors: 0   warnings: 0
```

`spine.log` holds this output verbatim. No `set_option` changing `maxRecDepth`/`maxHeartbeats` is used; no `native_decide`, `sorry`, `admit` occur in the file (grep-verified). `grep -c "^theorem "` gives 52 declarations, matching the 52 `#print axioms` lines.

## 5. Axiom audit

Every theorem in the file is followed by a `#print axioms`. Result: 4 theorems use no axioms at all, 8 use `[propext]`, 32 use `[propext, Quot.sound]`, 8 use `[propext, Classical.choice, Quot.sound]`. No other axiom appears (grep for any other axiom list is empty).

| theorems | axiom line |
|---|---|
| `three_pow_pos`, `quadratic_edge_instances`, `quadratic_edge_values`, `first_hit_at_quadratic_edge` | does not depend on any axioms |
| `pow4_mod_three`, `digit_shift`, `pow_three`, `cube_fact`, `binom_quad`, `decomp_algebra`, `decomp_regroup`, `split_add` | `[propext]` |
| `pow3_succ_mod`, `three_unit`, `factor_succ`, `pow4_3s_eq`, `dvd_pow4`, `e_succ`, `e_mod_three`, `two_mul_q`, `q_add_three`, `q_mod_aux`, `q_mod_three`, `pow3_sq`, `pow3_sq_pointwise`, `four_pow_K_decomp`, `four_pow_K_regrouped`, `four_pow_K_low`, `tail_lt`, `L_exact`, `Ls`, `edge_exact`, `theorem_II`, `theorem_II'`, `trap_door`, `suppression`, `cancellation`, `not_dvd_of_rem`, `v3_of_dvd`, `v3_of_not_dvd`, `v3_eq_zero_of_not_dvd`, `v3_spec_aux`, `v3_spec`, `lte_pow4` | `[propext, Quot.sound]` |
| `digit_eq_of_mod`, `digit_add_multiple`, `not_dvd_pow4`, `theorem_I`, `theorem_I'`, `theorem_I_low`, `first_hit_at_quadratic_edge_general`, `first_hit_K21_derived` | `[propext, Classical.choice, Quot.sound]` |

## 6. Python cross-check (`python3 -I pycheck.py`, oracle `d_p(4^K) = pow(4,K,3**(p+1))//3**p%3`)

Run before writing Lean (pre-check: exit 0, no failures) and again after the final compile (post-check: exit 0, `FAILS: none`). Labelled range: `s ∈ 1..7`, `a ∈ 0..A(s)` (`A(s)` = largest a with `4^a < 3^(s+1)`), `j ∈ 0..60` plus 40 random `j` up to `3^(s+3)` per `(s,a)` — 3131 triples; 2049 of them with `3 ∤ j`. Goal A over `s ∈ 0..11`; full LTE over `n ∈ 1..1499`; general trap door over `s ∈ 1..5`, `j ≤ 120`.

| statement | count |
|---|---|
| A(i) `4^(3^s) = 1 + 3^(s+1) e(s)`; A(i)' divisibility; A(ii) non-divisibility; `e(s)%3 = 1`; exact valuation s+1 | 12/12 each |
| `e(s+1) = e(s)(1 + 3^(s+1)e + 3^(2s+1)e²)` (Rec) | 11/11 |
| full LTE: `3^(v3+1) ∣ 4^n-1`; `3^(v3+2) ∤ 4^n-1`; `n = 3^v3 m, 3∤m` | 1499/1499 each |
| Theorem I with `%`, without `%`, low part | 3131/3131 each |
| `L_exact`, `Ls`, `edge_exact`, `q(j) = comb(j,2)` | 3131/3131 each |
| Theorem II (u*-form via e(s+1)), Theorem II' (R + j + 2), `q(j)%3 = (j+2)%3` for 3∤j | 2049/2049 each |
| counter-check, expected 0: Theorem II formula when 3 \| j | 0/1082 |
| general trap door: antecedent ⟹ first hit at 2s+2 (antecedent true in 53 cases) | 53/53 |
| converse sanity: first hit at 2s+2 ⟹ antecedent | 53/53 |
| `quadratic_edge_values`, concrete first-hit instances | all pass |
| hypothesis sharpness: Theorem I without `4^a < 3^(s+1)` | 390/390 violations |
| hypothesis sharpness: Theorem II without `3 ∤ j` | 1082/1082 violations |

## 7. Obstacles met

- `ring` and `norm_num` are not in core; `omega` treats `x * y` and `y * x` as different atoms and does not see through `y * 3`. Fixed with a small simp normaliser `nring`/`nringh` (distribute, ordered-rewrite `mul_comm`/`mul_left_comm`/`mul_assoc`/`add_comm`/`add_left_comm`/`add_assoc`, then `omega`). Numerals must not multiply nonlinear monomials (they end up innermost after normalisation), so helper identities are stated with all coefficients equal to 1 or with numerals only on linear terms.
- `Nat.choose` does not exist in this core (the task brief expected `Nat.choose_succ_succ`); `q j` is defined recursively and `two_mul_q : 2 * q j = j * (j - 1)` identifies it with C(j,2).
- Rewriting `u * u = v` never fires after comm-normalisation (the normal form has `u * (u * z)`); a pointwise hypothesis `∀ z, u * (u * z) = v * z` (`pow3_sq_pointwise`) is what simp can use.
- The normaliser reorders exponent sums (`2 * s + 1` becomes `1 + s * 2`), so power identities must be supplied to simp in the same simp call, not by a later `rw`.
- `rw [← h]` with a closed pattern over-rewrites (e.g. `M` inside `M / 3^(s+1)`); handled by generic lemmas (`split_add`, `decomp_regroup`) and `congrArg` instead of rewriting in the goal.
- `Nat.dvd_mul_of_dvd_left`, `Nat.mul_dvd`, `Nat.mod_mod_self` do not exist; used `⟨_, rfl⟩`, `Nat.mul_dvd_mul`, `Nat.dvd_add`, `Nat.dvd_sub`, `Nat.le_of_dvd` instead.
- Goal D: the four suggested instances are not first-hit cases (see Section 2); genuine first-hit instances were found by search and decided.
