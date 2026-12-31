# Selector rounds — core-only Lean lane (sessions of 2026-12-31)

Lane: `.github/workflows/selector-core-lean.yml`, branch `astra/selector-lane` (round branches
`astra/selector-rounds/*`). Every file of `OPERATION-114-SESSION-3/lean/` is compiled with
`leanprover/lean4:v4.33.0-rc2` core, built as a module (alphabetical order, so later files import earlier
ones), and audited: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide` in comment-stripped source; every
axiom line is `does not depend on any axioms`, `[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`
or `[propext]`.

Digit convention of the lane: `d p x = x / 3 ^ p % 3`, `quiet x := ∀ p, d p x ≠ 2`.

## Files of the rounds

| module | namespace | content |
|---|---|---|
| `r1a_roof.lean` | `R1A` | roof congruence, bridge A (roof-cut descent), paid set {0, 1, 4}, loud 2 and 3, proper cuts, a least counterexample has no proper cut, selector certificates |
| `r1b_runs.lean` | `R1B` | multiplication law of 4 on quiet numbers (`d (i+1) (4*y) = d (i+1) y + d i y`), `quiet (4*y) ↔ no adjacent digits 1`, the division law `div_four_iff` (y quiet ↔ every alternating state of x = 4*y is 0 or 1), loudness at the first state outside {0, 1} |
| `r1c_tree_gate.lean` | `R1C` | finite determination `quiet (4 ^ K) ↔ quietN (2 * K) K`, periodicity, `quiet (4 ^ K) ↔ K ∈ surv (2 * K)`, the gate in tree form, block bound, density law |
| `r1d_statement.lean` | `R1D` | the monolith's `noTernaryTwo` / `hasTernaryTwo` in core, digit bridge, odd exponents loud, even exponents are powers of 4, `ErdosTernary2` from `Gate` and from the two faces, the exceptions 0, 2, 8 |
| `r2a_guarded.lean` | `R2A` | paid roofs, block law (Theorem I on a paid roof), block descent, copied-roof kill at column L + 1, the guarded family `858 + Σ 3 ^ j` has no proper cut |
| `r2b_least.lean` | `R2B` | portrait of a least counterexample (`6 ≤ m`, `m % 3 ∈ {0, 1}`, in every survivor level, no proper cut), `ErdosTernary2 ↔ TreeGate`, sparsity below 3 ^ (n + 1) |
| `r3a_descent.lean` | `R3A` | descent column of a least counterexample (the loud column of 4 ^ (m − 1) is the index of the last alternating state of 4 ^ m inside {0, 1}), the state-selector certificate, the low-digit law of the exponent (the lowest nonzero ternary digit a of K, sitting in column j, is the digit j + 1 of 4 ^ K), every exponent whose lowest nonzero digit is 2 is loud |

## Closed statements (no unproved hypothesis)

```lean
-- R1A
theorem roof_descent (r t L : Nat) (h : 4 ^ r < 3 ^ (L + 1)) (hq : quiet (4 ^ (r + 3 ^ L * t))) : quiet (4 ^ r)
theorem least_counterexample_no_cut (m : Nat) (hm : 5 ≤ m) (hq : quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) (L : Nat) : ¬ ProperCut m L
-- R1B
theorem digit_mul_four (y : Nat) (hy : quiet y) (i : Nat) : d (i + 1) (4 * y) = d (i + 1) y + d i y
theorem quiet_mul_four_iff (y : Nat) (hy : quiet y) : quiet (4 * y) ↔ ∀ i, ¬ (d i y = 1 ∧ d (i + 1) y = 1)
theorem div_four_iff (x y : Nat) (hx : x = 4 * y) : quiet y ↔ ∀ k, alt x k = 0 ∨ alt x k = 1
theorem alt_bad_loud (x y : Nat) (hx : x = 4 * y) (k : Nat) (h : ∀ j ≤ k, alt x j = 0 ∨ alt x j = 1)
    (h0 : alt x (k + 1) ≠ 0) (h1 : alt x (k + 1) ≠ 1) : d k y = 2
-- R1C
theorem quiet_iff_finite (K : Nat) (hK : 1 ≤ K) : quiet (4 ^ K) ↔ quietN (2 * K) K
theorem quiet_iff_surv (K : Nat) (hK : 1 ≤ K) : quiet (4 ^ K) ↔ K ∈ surv (2 * K)
theorem quiet_block_bound (n N : Nat) :
    ((List.range N).filter (fun K => quietB (n + 1) K)).length ≤ 2 ^ n * (N / 3 ^ n + 1)
theorem quiet_exponents_bound (n N : Nat) (l : List Nat) (hl : l.Nodup)
    (h : ∀ K ∈ l, K < N ∧ quiet (4 ^ K)) : l.length ≤ 2 ^ n * (N / 3 ^ n + 1)
-- R1D
theorem odd_loud (n : Nat) (hn : n % 2 = 1) : noTernaryTwo (2 ^ n) = false
theorem quiet_iff_no_two (x : Nat) : quiet x ↔ noTernaryTwo x = true
theorem loud_below_nine : ∀ n, n < 9 → n ≠ 0 → n ≠ 2 → n ≠ 8 → noTernaryTwo (2 ^ n) = false
-- R2A
theorem block_digits (r t L i : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L) (hi : i ≤ L) :
    d (L + 1 + i) (4 ^ (r + 3 ^ L * t)) = d i ((4 ^ r * t * e L) % 3 ^ (L + 1))
theorem copied_roof_two (r t L : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L) (ht : t % 3 = 2) :
    d (L + 1) (4 ^ (r + 3 ^ L * t)) = 2
theorem guarded_no_cut (n L : Nat) : ¬ ProperCut (guarded n) L
-- R2B
theorem least_portrait (m : Nat) (hm : 5 ≤ m) (hq : quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) :
    6 ≤ m ∧ (m % 3 = 0 ∨ m % 3 = 1) ∧ m ∈ surv (2 * m) ∧ (∀ n, m % 3 ^ n ∈ surv (n + 1)) ∧
    ∀ L, ¬ ProperCut m L
theorem quiet_below_three_pow (n : Nat) (l : List Nat) (hl : l.Nodup)
    (h : ∀ K ∈ l, K < 3 ^ (n + 1) ∧ quiet (4 ^ K)) : l.length ≤ 2 ^ (n + 2)
-- R3A
theorem low_digit_lift (K j a : Nat) (ha : a = 1 ∨ a = 2) (h : K % 3 ^ (j + 1) = a * 3 ^ j) : d (j + 1) (4 ^ K) = a
theorem loud_of_lowest_two (K j : Nat) (h : K % 3 ^ (j + 1) = 2 * 3 ^ j) : ¬ R1A.quiet (4 ^ K)
theorem least_descent_column (m : Nat) (hm : 6 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) :
    ∃ k, (∀ j ≤ k, R1B.alt (4 ^ m) j = 0 ∨ R1B.alt (4 ^ m) j = 1) ∧ d k (4 ^ (m - 1)) = 2
```

## The remaining proposition

Everything above is unconditional. The following implications have an unproved hypothesis; the three forms of
that hypothesis are equivalent, and none of them is proved in this repository:

```lean
def Gate : Prop := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)                       -- R1D
def TreeGate : Prop := ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K)                 -- R2B
def ErdosTernary2 : Prop := ∀ n, 9 ≤ n → noTernaryTwo (2 ^ n) = false   -- R1D (the monolith's statement)

theorem erdos_ternary_2_of_gate (hgate : Gate) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2 ^ n) = false   -- R1D
theorem erdos_ternary_2_iff_tree_gate : ErdosTernary2 ↔ TreeGate                                         -- R2B
theorem erdos_ternary_2_of_faces (h1 : ∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1)))
    (h0 : ∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v))) : ErdosTernary2                                             -- R1D
-- selector certificates (R1A, R3A): hypotheses not proved here
theorem gate_of_cut_selector
    (hsel : ∀ m, 5 ≤ m → quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) → ∃ L, ProperCut m L) :
    ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)
theorem gate_of_state_selector
    (hsel : ∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
      ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) : ∀ K, 5 ≤ K → ¬ R1A.quiet (4 ^ K)   -- R3A
```

Why the two bridges of the bypass plan do not discharge it:

* Bridge A (a proper cut for the least counterexample) cannot be a universal selector: `R2A.guarded_no_cut`
  proves that no exponent `858 + Σ_{j=7}^{7+n} 3 ^ j` has a proper cut, for every n. The cut selector is
  therefore an additional hypothesis, not a theorem.
* Bridge B as written in the plan ("X / 4 is quiet iff every maximal run of 1s in X has even length") is
  false. The exact law is `R1B.div_four_iff`: for X = 4 * Y, Y is quiet iff every alternating state
  `alt X k` (`alt X 0 = 0`, `alt X (k+1) = d k X - alt X k`) is 0 or 1. The run form of this condition is:
  every maximal block of nonzero digits of X contains an even number of 1s, and every 2 in the block is
  preceded inside the block by an odd number of 1s (checked on all Y < 20000; not formalised).

## Data seat (exact arithmetic, not Lean)

`scripts/ternary/research/RESEARCH_KILL_COLUMNS.md` (session workspace): the survivor tree to depth 16, the
kill column c(K) (first column with digit 2) for every K < 3 ^ 12 and for the depth-12 nodes, and the proper
cuts of the exponents below 10 ^ 6. Facts: only 0, 1, 4 are quiet below 3 ^ 16 = 43046721; 15.0148 % of the
exponents below 10 ^ 6 have a proper cut, and the cut descent never kills above column 7; the kill gaps
c(K) − 13 of the depth-12 nodes fit a geometric law with no detectable dependence on K. Candidate universal
statement with zero violations below 3 ^ 16: `c(K) ≤ 3 * D(K) + 3`, where D(K) is the number of ternary
digits of K. It implies `Gate` because `3 * D(K) + 3 ≤ 2 * K` for K ≥ 5. It is a conjecture.

## Audit

Independent exact-arithmetic audits (session workspace, `scripts/ternary/audit/`) translated the theorems of
`r1a_roof`, `r1c_tree_gate`, `r1d_statement` (83), `r1b_runs`, `r2a_guarded`, `r2b_least` (67) and `r3a_descent`
(9) to Python and tested them on large samples: 158 MATCH, 0 MISMATCH, 1 UNTESTED on real instances
(`R3A.gate_of_state_selector`, an implication whose hypothesis has no real instance). Defects found and fixed: the
cut selector of `r1a_roof.lean` first ranged over all m ≥ 5 without a smaller quiet exponent, which made its
hypothesis unsatisfiable (it now ranges over the quiet ones); four comment errors.
