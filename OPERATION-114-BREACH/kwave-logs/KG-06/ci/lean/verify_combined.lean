/- KF-02 combined verification: both lemmas in one file (name-space check)
   + the exact charter statement shapes restated as `example`s. -/

/-
  ═══════════════════════════════════════════════════════════════════════════
  K-WAVE / OPERATION 114 — SEAT KF-02 — LEMMA MOD8 (Lean 4, core only)
  ═══════════════════════════════════════════════════════════════════════════

  THEOREM (full form, j ≥ 0):
      ∀ j : Nat,  (∃ e : Nat, 3^j + 1 = 2^e)  ↔  (j = 0 ∨ j = 1)

  i.e. 3^j + 1 is a power of 2 EXACTLY for j ∈ {0, 1}:
      j = 0 : 3^0 + 1 = 2 = 2^1          (witness e = 1)
      j = 1 : 3^1 + 1 = 4 = 2^2          (witness e = 2)
      j ≥ 2 : IMPOSSIBLE (the mod-8 obstruction, below).

  ROLE IN THE REDUCTION (KC-07, Theorem KC07-A(c); brief §2 THEOREM PP):
  This is the *elementary factorization lemma* that replaces the brief's
  Catalan citation. In any forest product  n = c · ∏_{i=1..k} (3^{j_i}+1)
  that is a power of 2 (shifts j_i ≥ 1 by construction), every factor must
  be exactly 4 = 3^1 + 1 and c must be a power of 2 — so the power-of-2
  products are exactly {4^a} ∪ {2·4^a}, and the 2·4^a leg dies by LEMMA
  ODD2. Hence: a power-of-2 falsifier must be a power-of-2 *primitive*
  4^v — the heart-(ii) object itself; nothing else in the forest.

  ── MATHEMATICAL PROOF (uniform mod-8 route; no parity split needed) ────────

  Claim 0 (cycle).  3^j mod 8 ∈ {1, 3} for every j ≥ 0.
      3^0 = 1 ≡ 1;  multiplying by 3 flips 1 ↦ 3 ↦ 9 ≡ 1 (mod 8).
      [One-step induction on j; the induction hypothesis enters through
       (3·3^j) % 8 = ((3%8)·(3^j%8)) % 8 = 3·(3^j%8) % 8.]

  Claim 1 (size).  j ≥ 2  ⟹  3^j ≥ 3^2 = 9  ⟹  3^j + 1 ≥ 10 > 8 = 2^3.
      [Monotonicity of 3^· for j ≥ 2.]

  Claim 2 (exponent).  If 3^j + 1 = 2^e ≥ 10 then e ≥ 3
      (e ≤ 2 would give 2^e ≤ 2^2 = 4 < 10).

  Claim 3 (mod 8 of big powers of 2).  e ≥ 3  ⟹  2^e = 2^3 · 2^(e−3) = 8·2^(e−3)
      ⟹  2^e ≡ 0 (mod 8).

  Contradiction assembly for j ≥ 2:
      3^j + 1 = 2^e with e ≥ 3  ⟹  (3^j + 1) % 8 = 0.
      But (3^j + 1) % 8 = (3^j % 8 + 1) % 8 ∈ {1+1, 3+1} = {2, 4} ≠ 0.
      Contradiction.  ∎

  ── ALTERNATIVE ROUTES (annotated, not compiled) ────────────────────────────

  (A) KC-07's parity split (§3(ii) of that report), also complete:
        j even ≥ 2: 3^j ≡ 1 (mod 8)  ⟹  3^j+1 ≡ 2 (mod 8); if 2^e ≡ 2
          (mod 8) then e = 1 (2^e%8 = 2 only for e = 1: e=0→1, 2→4, ≥3→0)
          ⟹ 2^e = 2 < 10 ≤ 3^j+1 — absurd.
        j odd ≥ 3: 3^j ≡ 3 (mod 8) ⟹ 3^j+1 ≡ 4 (mod 8); 2^e ≡ 4 (mod 8)
          forces e = 2 ⟹ 2^e = 4 < 28 ≤ 3^j+1 — absurd.
      Same engine (2^e % 8 is 0 for e ≥ 3, and 3^j+1 > 8 can never be
      2, 4, or 1), one extra case split on j.  The uniform route above
      (Claim 0 gives the full residue set {1,3} at once) avoids the split.

  (B) 2-adic valuation / LTE: v2(3^j+1) = 1 for j even, 2 + v2(j) for j odd
      (LTE: v2(3^j+1) = v2(3+1) + v2(j) = 2 + v2(j) for j odd), so
      (3^j+1)/2^{v2} is an odd number ≥ 5 for every j ≥ 2 — not a power
      of 2.  Strictly stronger quantitative statement but needs LTE, i.e.
      far more Lean infrastructure; unnecessary for the iff.

  (C) Catalan/Mihailescu (3^j and 2^e are perfect powers differing by 1):
      overkill — the brief itself asks for the elementary replacement.

  ── ANTICIPATED TACTIC ISSUES (and how the file handles them) ──────────────

  * `omega` treats 3^j and 2^e as opaque atoms — perfect for the final
    contradiction (all arithmetic is then linear in the atoms) — but it
    cannot evaluate even 2^2. All closed powers are decided by `decide`.
  * `Nat.pow_le_pow_right (by omega) h` with expected type `9 ≤ 3^j` fails
    to elaborate (metavariable in ?n > 0 resolves too late): the bound is
    staged as `have h : 3^2 ≤ 3^j := Nat.pow_le_pow_right (by omega) h`
    followed by `exact h` (3^2 reduces to 9 by defeq).
  * `rw [Nat.pow_add]` needs the exponent *syntactically* `m + n`: the
    exponent regroupings (e.g. e = 3 + (e−3)) are done by `omega` first.
  * No Mathlib: no rcases/obtain/interval_cases/norm_num/ring; only
    core `cases`/`omega`/`decide`/`rw`/`exact`/`constructor`.
-/

-- ═════════════════════════════════════════════════════════════════════════
-- Step 0 (Claim 0): the mod-8 cycle of 3^j — residues {1, 3} only.
-- Math: 3^0 = 1; 3^(n+1) = 3·3^n; multiplying a residue in {1,3} by 3
--       (mod 8) flips 1↔3 (3·1=3, 3·3=9≡1). Induction hypothesis enters
--       via Nat.mul_mod:  (3·3^n) % 8 = ((3%8)·(3^n%8)) % 8.
-- ═════════════════════════════════════════════════════════════════════════
theorem three_pow_mod8 (j : Nat) : 3 ^ j % 8 = 1 ∨ 3 ^ j % 8 = 3 := by
  induction j with
  | zero =>
      -- 3^0 = 1 and 1 % 8 = 1: closed numeral, decided by evaluation.
      exact Or.inl (by decide)
  | succ n ih =>
      -- 3^(n+1) % 8 = (3^n · 3) % 8 = ((3^n % 8) · (3 % 8)) % 8, then the
      -- hypothesis pins the atom 3^n % 8 to 1 or 3; the residue goal is
      -- then closed numerals, discharged by `decide` on the disjunction.
      cases ih with
      | inl h => rw [Nat.pow_succ, Nat.mul_mod, h]; decide
      | inr h => rw [Nat.pow_succ, Nat.mul_mod, h]; decide

-- ═════════════════════════════════════════════════════════════════════════
-- Step 1 (Claim 1): j ≥ 2 ⟹ 3^j ≥ 9  (monotonicity of 3^·; 3^2 = 9 by defeq).
-- ═════════════════════════════════════════════════════════════════════════
theorem three_pow_ge9 {j : Nat} (h : 2 ≤ j) : 9 ≤ 3 ^ j := by
  -- staging: the `3^2 ≤ 3^j` form lets `Nat.pow_le_pow_right` unify
  -- ?n := 3 before its `3 > 0` side condition is elaborated.
  have h2 : (3 : Nat) ^ 2 ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) h
  -- 3^2 evaluates to 9; `exact` accepts the defeq-strengthened bound.
  exact h2

-- ═════════════════════════════════════════════════════════════════════════
-- Step 2 (Claim 2): 2^e ≥ 10 forces e ≥ 3  (e ∈ {0,1,2} gives 2^e ∈
-- {1,2,4}, all < 10 — decided; e ≥ 3 is immediate).
-- Four explicit `Nat` cases instead of a `match e with | e+3` (arithmetic
-- match patterns beyond `n+1` are not supported by the equation compiler).
-- ═════════════════════════════════════════════════════════════════════════
theorem pow2_ge10_imp : ∀ e : Nat, 10 ≤ 2 ^ e → 3 ≤ e := by
  intro e h
  cases e with
  | zero => exact absurd h (by decide)      -- 10 ≤ 2^0 = 1 : false
  | succ e1 =>
    cases e1 with
    | zero => exact absurd h (by decide)    -- 10 ≤ 2^1 = 2 : false
    | succ e2 =>
      cases e2 with
      | zero => exact absurd h (by decide)  -- 10 ≤ 2^2 = 4 : false
      | succ e3 => omega                    -- e = e3+3 ≥ 3 : linear

-- ═════════════════════════════════════════════════════════════════════════
-- Step 3 (Claim 3): e ≥ 3 ⟹ 2^e ≡ 0 (mod 8).
-- Math: 2^e = 2^(3+(e−3)) = 2^3 · 2^(e−3) = 8 · 2^(e−3), and any multiple
--       of 8 is 0 mod 8 (Nat.mul_mod_right:  m * n % m = 0).
-- ═════════════════════════════════════════════════════════════════════════
theorem pow2_mod8 {e : Nat} (h : 3 ≤ e) : 2 ^ e % 8 = 0 := by
  -- exponent regrouping by omega (rw needs the syntactic form 3 + (e−3)):
  have hs : e = 3 + (e - 3) := by omega
  rw [hs, Nat.pow_add]                        -- 2^e = 2^3 * 2^(e−3)
  have h8 : (2 : Nat) ^ 3 = 8 := by decide     -- closed power: decide
  rw [h8]                                     -- (8 * 2^(e−3)) % 8
  exact Nat.mul_mod_right 8 (2 ^ (e - 3))      -- m * n % m = 0

-- ═════════════════════════════════════════════════════════════════════════
-- THE LEMMA (full form).
-- ═════════════════════════════════════════════════════════════════════════
theorem mod8_lemma : ∀ j : Nat, (∃ e : Nat, 3 ^ j + 1 = 2 ^ e) ↔ (j = 0 ∨ j = 1) := by
  intro j
  constructor
  · -- (⟹ direction of the iff — j ≥ 2 is impossible: THE ENGINE)
    --    goal here: (∃ e, 3^j + 1 = 2^e) → (j = 0 ∨ j = 1)
    intro hexp
    cases hexp with
    | intro e he =>                            -- he : 3^j + 1 = 2^e
      have hc : j < 2 ∨ 2 ≤ j := by omega
      cases hc with
      | inl hlt =>
          -- j ≤ 1 ⟹ j = 0 ∨ j = 1 (linear; `omega` also uses hlt).
          omega
      | inr hge =>
          -- j ≥ 2: the mod-8 contradiction, assembled.
          have h9 : 9 ≤ 3 ^ j := three_pow_ge9 hge          -- size (Claim 1)
          have h10 : 10 ≤ 3 ^ j + 1 := by omega              -- 9 + 1 = 10
          have he10 : 10 ≤ 2 ^ e := by omega                 -- via he
          have h3e : 3 ≤ e := pow2_ge10_imp e he10          -- Claim 2
          have h0 : 2 ^ e % 8 = 0 := pow2_mod8 h3e           -- Claim 3
          -- (3^j + 1) % 8 ∈ {2, 4} — Claim 0 + Nat.add_mod:
          have hmod : (3 ^ j + 1) % 8 = 2 ∨ (3 ^ j + 1) % 8 = 4 := by
            cases three_pow_mod8 j with
            | inl h1 => rw [Nat.add_mod, h1]; decide  -- (1%8 + 1%8)%8 = 2
            | inr h1 => rw [Nat.add_mod, h1]; decide  -- (3%8 + 1%8)%8 = 4
          -- omega closes it treating 3^j, 2^e as atoms:
          --   3^j + 1 = 2^e (he),  2^e ≡ 0 (mod 8) (h0),
          --   (3^j + 1) % 8 ∈ {2, 4} (hmod)  ⟹  False.
          omega
  · -- (⟸ direction of the iff — the two witnesses)
    --    goal here: (j = 0 ∨ j = 1) → (∃ e, 3^j + 1 = 2^e)
    intro hcases
    cases hcases with
    | inl h0 =>
        rw [h0]                                -- goal: ∃ e, 3^0 + 1 = 2^e
        exact ⟨1, by decide⟩                   -- 3^0+1 = 2 = 2^1
    | inr h1 =>
        rw [h1]                                -- goal: ∃ e, 3^1 + 1 = 2^e
        exact ⟨2, by decide⟩                   -- 3^1+1 = 4 = 2^2

-- ═════════════════════════════════════════════════════════════════════════
-- COROLLARY 1 (the charter's headline form, shifts j ≥ 1):
--   ∀ j ≥ 1:  3^j + 1 is a power of 2  ⟺  j = 1.
-- ═════════════════════════════════════════════════════════════════════════
theorem mod8_shift_iff {j : Nat} (hj : 1 ≤ j) :
    (∃ e : Nat, 3 ^ j + 1 = 2 ^ e) ↔ j = 1 := by
  constructor
  · intro h
    have hc := (mod8_lemma j).mp h
    cases hc with
    | inl h0 => omega          -- j = 0 contradicts 1 ≤ j
    | inr h1 => exact h1
  · intro h
    rw [h]
    exact ⟨2, by decide⟩       -- 3^1 + 1 = 4 = 2^2

-- ═════════════════════════════════════════════════════════════════════════
-- COROLLARY 2 (the exact form KC-07-A(c) consumes): if 3^j+1 = 2^e is a
-- power of 2 with j ≥ 1 then j = 1 AND e = 2 (the factor is exactly 4).
-- Math for e = 2: 2^e = 3^1+1 = 4; e ∈ {0,1} gives 2^e ≤ 2 < 4 (decide),
-- e ≥ 3 gives 2^e ≥ 8 > 4 (pow2 bound + omega); only e = 2 survives.
-- ═════════════════════════════════════════════════════════════════════════
theorem pow2_ge8 {e : Nat} (h : 3 ≤ e) : 8 ≤ 2 ^ e := by
  have h8 : (2 : Nat) ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) h
  exact h8

theorem pow2_eq4 {e : Nat} (h : 2 ^ e = 4) : e = 2 := by
  have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ 3 ≤ e := by omega
  cases hc with
  | inl h0 => rw [h0] at h; exact absurd h (by decide)   -- 2^0 = 1 ≠ 4
  | inr hr => cases hr with
    | inl h1 => rw [h1] at h; exact absurd h (by decide) -- 2^1 = 2 ≠ 4
    | inr hr2 => cases hr2 with
      | inl h2 => exact h2                               -- e = 2 ✓
      | inr h3 =>
          have h8 := pow2_ge8 h3                         -- 8 ≤ 2^e
          omega                                          -- 8 ≤ 2^e = 4: no

theorem mod8_shift {j e : Nat} (hj : 1 ≤ j) (h : 3 ^ j + 1 = 2 ^ e) :
    j = 1 ∧ e = 2 := by
  have hj1 : j = 1 := (mod8_shift_iff hj).mp ⟨e, h⟩
  have h4 : 2 ^ e = 4 := by
    rw [← h, hj1]          -- 2^e = 3^j + 1 = 3^1 + 1 = 4 (rfl-closed by rw)
  exact ⟨hj1, pow2_eq4 h4⟩

-- ═════════════════════════════════════════════════════════════════════════
-- RECEIPTS: axiom audit — every theorem above must be axiom-clean
-- (`sorryAx` must NOT appear; decide/omega are reflection-based).
-- ═════════════════════════════════════════════════════════════════════════

/-
  ═══════════════════════════════════════════════════════════════════════════
  K-WAVE / OPERATION 114 — SEAT KF-02 — LEMMA ODD2 (Lean 4, core only)
  ═══════════════════════════════════════════════════════════════════════════

  THEOREM (banked form; brief §2 "THEOREM ODD-2 (PROVED)"):
      ∀ u : Nat,  2^(2u+1) % 9 ∈ {2, 5, 8}          -- (B) below
  — every odd power of 2 dies in its first two ternary digits.  The Lean
  statement set proved here (all for u ≥ 0, which COVERS the charter's u ≥ 1):

    (A) ENGINE FORM (cleanest — the mod-3 kill at digit 0):
          ∀ u, 2^(2u+1) % 3 = 2.
        2 ≡ −1 (mod 3), so 2^(2u+1) = 2·4^u ≡ 2·1 = 2 (mod 3): the units
        trit d_0(2^(2u+1)) = 2 for EVERY odd power — non-quiet at once.
        [This single line already carries the full kill; (B) refines it.]

    (B) FULL BANKED FORM: ∀ u, 2^(2u+1) % 9 ∈ {2, 5, 8}.
        2^6 = 64 ≡ 1 (mod 9): the cycle of 2 mod 9 is
            2, 4, 8, 7, 5, 1   (period 6),
        odd exponents 2u+1 reduce mod 6 to {1, 3, 5} (u mod 3 ∈ {0,1,2}),
        and 2^1 = 2, 2^3 = 8, 2^5 = 32 ≡ 5 (mod 9).

    (C) TRIT RECEIPTS: 2 = 2₃ (d_0 = 2); 5 = 12₃ (d_0 = 2, d_1 = 1);
        8 = 22₃ (d_0 = 2, d_1 = 2) — every residue has d_0 = 2 (all are
        ≡ 2 mod 3); 5 and 8 moreover have their 2 within the FIRST TWO
        digits.  (B) ⟹ (A) is proved (mod 3 factors through mod 9).

    (D) THE KC-07 USAGE FACE (Theorem KC07-A(a), the 2·4^a leg):
          4·(2·4^a)^3 = 2^(6a+5) — odd exponent (6a+5 = 2(3a+2)+1) —
          hence ≡ 2 (mod 3): trit 0 = 2: the F0/F1 face is DEAD for every a.

  USAGE (KC-07 §3(i)): n = 2^w with w odd ⟹ n³ = 2^(3w) and 4n³ = 2^(3w+2);
  3w and 3w+2 are odd iff w is odd; both faces then have d_0 = 2 by (A) ⟹
  n ∉ F0 ∪ F1. With MOD8 (companion file), this empties the power-of-2
  side of the falsifier forests except the 4^v primitives.

  ── MATHEMATICAL PROOFS ────────────────────────────────────────────────────

  (A) 2^(2u+1) mod 3.  Induction on u.
      u = 0: 2^1 = 2 ≡ 2 (mod 3).
      u → u+1: 2^(2(u+1)+1) = 2^((2u+1)+2) = 2^(2u+1)·4, and 4 ≡ 1 (mod 3),
      so the residue 2 is preserved: (2^(2u+1) % 3 · 4 % 3) % 3 = (2·1)%3 = 2.

  (B) Cycle + reduction.
      Cycle: 2^(e+6) = 2^e·2^6 = 2^e·64 ≡ 2^e·1 = 2^e (mod 9) for all e.
      Reduction: by induction on k, 2^(6k+e) ≡ 2^e (mod 9) for all k, e.
      Case split u mod 3 ∈ {0,1,2} (u = 3q + m): 2u+1 = 6q + (2m+1) with
      2m+1 ∈ {1, 3, 5}: 2^1 = 2, 2^3 = 8, 2^5 = 32 ≡ 5 (mod 9). ∎

  ── ALTERNATIVE ROUTES (annotated, not compiled) ────────────────────────────

  (A′) Strong-induction one-liner on the FULL residue pair (2^e mod 9 for
       all e, period 6, six base cases decided + step 6): equivalent work,
       less structured. The (cycle ⟶ reduction ⟶ u mod 3) decomposition is
       the honest mathematical narrative, so it is the one compiled.

  (B′) `decide`-per-class: 2^(2u+1) % 9 depends only on u mod 3, one could
       case u = 3q+m and decide the three closed bases 2^1, 2^3, 2^5 —
       that IS route (B); the cycle lemma merely packages q steps.

  (C′) Pure mod-3 proof of (A) via 4^u ≡ 1 (mod 3) with Nat.pow_mul —
       compiled as the primary engine (A) via the induction above; a
       4^u ≡ 1 (mod 3) induction would be equally short.

  ── ANTICIPATED TACTIC ISSUES (and how the file handles them) ──────────────

  * `omega` treats 2^(2u+1) as an atom — fine everywhere it is used here.
  * `rw [Nat.pow_add]` needs the exponent syntactically `m + n`: every
    exponent regrouping (2*(u+1)+1 = (2u+1)+2; 2u+1 = 6*(u/3)+m) is done
    by `omega` first, then rewritten.
  * u mod 3 case analysis: no `interval_cases` in core — a tiny helper
    (lt_three_cases) exhausts m < 3 into {0,1,2} by nested `cases`.
  * omega natively knows u = 3*(u/3) + u%3 and u%3 < 3, so the exponent
    reductions follow once the branch fixes u%3.
  * Face arithmetic (D): pure `Nat.pow_add/pow_mul/mul_pow` rewriting with
    omega-proved exponent identities; the final `rw` closes by rfl since
    both sides become the identical power.
-/

-- ═════════════════════════════════════════════════════════════════════════
-- (A) ENGINE FORM:  2^(2u+1) ≡ 2 (mod 3)  — trit 0 of every odd power of 2
--     is 2.  (This is the *entire* kill: quiet requires d_0 ≤ 1.)
-- Math: induction on u; the step multiplies by 2^2 = 4 ≡ 1 (mod 3).
-- ═════════════════════════════════════════════════════════════════════════
theorem odd2_mod3 (u : Nat) : 2 ^ (2 * u + 1) % 3 = 2 := by
  induction u with
  | zero => decide                              -- 2^1 % 3 = 2 % 3 = 2
  | succ n ih =>
      -- 2^(2(n+1)+1) = 2^((2n+1)+2) = 2^(2n+1) · 2^2, and 2^2 = 4 ≡ 1 (mod 3):
      have hexp : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      rw [hexp, Nat.pow_add, Nat.mul_mod, ih]
      -- residue bookkeeping is now closed numerals; rw's closing rfl
      -- evaluates (2 * (2^2 % 3)) % 3 = (2·1) % 3 = 2.

-- ═════════════════════════════════════════════════════════════════════════
-- (B) Step 1 — the mod-9 cycle: 2^(e+6) ≡ 2^e (mod 9).
-- Math: 2^6 = 64 ≡ 1 (mod 9); (a·b) % n = ((a%n)·(b%n)) % n.
-- ═════════════════════════════════════════════════════════════════════════
theorem pow2_mod9_cycle (e : Nat) : 2 ^ (e + 6) % 9 = 2 ^ e % 9 := by
  have h6 : (2 : Nat) ^ 6 = 64 := by decide     -- 2^6 = 64 (closed)
  rw [Nat.pow_add, h6, Nat.mul_mod]             -- 2^e·2^6 → 2^e·64 → mod-split
  have h1 : (64 : Nat) % 9 = 1 := by decide     -- 64 ≡ 1 (mod 9)
  rw [h1, Nat.mul_one, Nat.mod_mod]             -- (x%9)·1 → x%9; mod-mod idem

-- ═════════════════════════════════════════════════════════════════════════
-- (B) Step 2 — exponent reduction mod 6: 2^(6k+e) ≡ 2^e (mod 9), all k, e.
-- Math: induction on k; each increment adds 6 to the exponent = one cycle.
-- ═════════════════════════════════════════════════════════════════════════
theorem pow2_mod9_reduce (k : Nat) : ∀ e : Nat, 2 ^ (6 * k + e) % 9 = 2 ^ e % 9 := by
  induction k with
  | zero =>
      intro e
      have h0 : 6 * 0 + e = e := by omega       -- 6·0 + e = e
      rw [h0]
  | succ n ih =>
      intro e
      have hs : 6 * (n + 1) + e = (6 * n + e) + 6 := by omega
      rw [hs, pow2_mod9_cycle, ih]              -- one cycle step, then IH

-- ═════════════════════════════════════════════════════════════════════════
-- (B) Step 3 — core-free three-case exhaustion m < 3 ⟹ m ∈ {0,1,2}
-- (no `interval_cases` without Mathlib; nested `cases` + omega).
-- ═════════════════════════════════════════════════════════════════════════
theorem lt_three_cases {m : Nat} (h : m < 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  cases m with
  | zero => exact Or.inl rfl
  | succ m =>
    cases m with
    | zero => exact Or.inr (Or.inl rfl)
    | succ m =>
      cases m with
      | zero => exact Or.inr (Or.inr rfl)
      | succ m => omega                        -- m+3 < 3: impossible

-- ═════════════════════════════════════════════════════════════════════════
-- (B) THE FULL BANKED FORM:  2^(2u+1) % 9 ∈ {2, 5, 8}.
-- Math: write u = 3q + m, m ∈ {0,1,2} (omega knows u = 3·(u/3) + u%3
-- natively). Then 2u+1 = 6q + (2m+1) with 2m+1 ∈ {1,3,5}; reduce mod 6
-- (Step 2) and decide the three closed bases: 2^1%9 = 2, 2^3%9 = 8,
-- 2^5%9 = 32%9 = 5.
-- ═════════════════════════════════════════════════════════════════════════
theorem odd2_mod9 (u : Nat) :
    2 ^ (2 * u + 1) % 9 = 2 ∨ 2 ^ (2 * u + 1) % 9 = 5 ∨ 2 ^ (2 * u + 1) % 9 = 8 := by
  -- the divmod decomposition (explicit receipt; omega also derives it):
  have hdm : 3 * (u / 3) + u % 3 = u := Nat.div_add_mod u 3
  -- bind the residue hypothesis to a variable BEFORE casing (avoids the
  -- dependent-elimination generalization of a compound term):
  have hlt : u % 3 < 3 := Nat.mod_lt u (by omega)
  have hc := lt_three_cases hlt
  cases hc with
  | inl h0 =>                     -- u = 3q   ⟹ exponent 2u+1 = 6q+1
      have hexp : 2 * u + 1 = 6 * (u / 3) + 1 := by omega
      rw [hexp, pow2_mod9_reduce]
      decide                      -- 2^1 % 9 = 2
  | inr hr => cases hr with
    | inl h1 =>                   -- u = 3q+1 ⟹ exponent 2u+1 = 6q+3
        have hexp : 2 * u + 1 = 6 * (u / 3) + 3 := by omega
        rw [hexp, pow2_mod9_reduce]
        decide                    -- 2^3 % 9 = 8
    | inr h2 =>                   -- u = 3q+2 ⟹ exponent 2u+1 = 6q+5
        have hexp : 2 * u + 1 = 6 * (u / 3) + 5 := by omega
        rw [hexp, pow2_mod9_reduce]
        decide                    -- 2^5 % 9 = 32 % 9 = 5

-- ═════════════════════════════════════════════════════════════════════════
-- (C) Trit receipts: the three residues as ternary digits.
--     2 = 2₃ (d0=2); 5 = 12₃ (d0=2, d1=1); 8 = 22₃ (d0=2, d1=2).
-- d_p(X) = (X / 3^p) % 3, so d_0 = X % 3, d_1 = (X/3) % 3.
-- ═════════════════════════════════════════════════════════════════════════
theorem trit_receipts :
    2 % 3 = 2 ∧ 5 % 3 = 2 ∧ 8 % 3 = 2 ∧ (5 / 3) % 3 = 1 ∧ (8 / 3) % 3 = 2 := by
  decide

-- Consistency: mod 3 factors through mod 9 — every residue in {2,5,8} is
-- ≡ 2 (mod 3), so (B) reproves (A):
theorem mod3_of_mod9 (x : Nat) : x % 9 % 3 = x % 3 := by omega

theorem odd2_mod3_from_mod9 (u : Nat) : 2 ^ (2 * u + 1) % 3 = 2 := by
  have key : (2 ^ (2 * u + 1)) % 9 % 3 = (2 ^ (2 * u + 1)) % 3 := mod3_of_mod9 _
  cases odd2_mod9 u with
  | inl h => rw [← key, h]      -- 2 % 3 = 2 (rfl-closed)
  | inr hr => cases hr with
    | inl h => rw [← key, h]     -- 5 % 3 = 2 (rfl-closed)
    | inr h => rw [← key, h]     -- 8 % 3 = 2 (rfl-closed)

-- ═════════════════════════════════════════════════════════════════════════
-- (D) THE KC-07 FACE: 4·(2·4^a)^3 = 2^(6a+5)  —  pure power bookkeeping.
-- Math: 4^a = 2^(2a); (2·4^a)^3 = 2^3·4^(3a) = 8·2^(6a) = 2^(6a+3);
--       4·2^(6a+3) = 2^2·2^(6a+3) = 2^(6a+5).
-- ═════════════════════════════════════════════════════════════════════════
theorem face_2_4a (a : Nat) : 4 * (2 * 4 ^ a) ^ 3 = 2 ^ (6 * a + 5) := by
  -- 4^a = 2^(2*a) = (2^2)^a (2^2 ≡ 4 by kernel normalization, so the
  -- single rewrite closes the goal by rfl):
  have e1 : 4 ^ a = 2 ^ (2 * a) := by
    rw [Nat.pow_mul]          -- 2^(2·a) = (2^2)^a = 4^a
  -- (2·4^a)^3 = 2^(6a+3):
  have e2 : (2 * 4 ^ a) ^ 3 = 2 ^ (6 * a + 3) := by
    rw [e1, Nat.mul_pow, ← Nat.pow_mul]          -- → 2^3 · 2^(2a·3)
    have ex : 2 * a * 3 = 6 * a := by omega
    rw [ex, ← Nat.pow_add]                       -- → 2^(3 + 6a)
    have ex2 : 3 + 6 * a = 6 * a + 3 := by omega
    rw [ex2]
  -- 4 · 2^(6a+3) = 2^2 · 2^(6a+3) = 2^(6a+5):
  have e3 : (4 : Nat) = 2 ^ 2 := by decide
  rw [e2, e3, ← Nat.pow_add]
  have ex3 : 2 + (6 * a + 3) = 6 * a + 5 := by omega
  rw [ex3]

-- 6a+5 is an odd exponent (6a+5 = 2(3a+2)+1), so the face dies at digit 0:
theorem face_2_4a_dead (a : Nat) : 2 ^ (6 * a + 5) % 3 = 2 := by
  have hexp : 6 * a + 5 = 2 * (3 * a + 2) + 1 := by omega
  rw [hexp]
  exact odd2_mod3 (3 * a + 2)

-- Packaged: the F0/F1 face of the whole 2·4^a chain has trit 0 = 2 (DEAD):
theorem face_2_4a_trit0 (a : Nat) : (4 * (2 * 4 ^ a) ^ 3) % 3 = 2 := by
  rw [face_2_4a]
  exact face_2_4a_dead a

-- ═════════════════════════════════════════════════════════════════════════
-- THE KC-07-A(a) USAGE, PACKAGED: n = 2^w with w ODD ⟹ both faces
--   n³ = 2^(3w)   (F0 face)   and   4n³ = 2^(3w+2)   (F1 face)
-- are ≡ 2 (mod 3): trit 0 = 2, neither face quiet ⟹ n ∉ F0 ∪ F1.
-- Math: w odd ⟹ 3w and 3w+2 are odd; every odd power of 2 is ≡ 2 mod 3.
-- ═════════════════════════════════════════════════════════════════════════
theorem kc07_a_odd_faces (w : Nat) (hw : w % 2 = 1) :
    (2 ^ (3 * w)) % 3 = 2 ∧ (2 ^ (3 * w + 2)) % 3 = 2 := by
  -- w odd ⟹ w = 2t+1 (omega from the divmod facts):
  have hw' : ∃ t : Nat, w = 2 * t + 1 := ⟨w / 2, by omega⟩
  cases hw' with
  | intro t ht =>
      have e1 : 3 * w = 2 * (3 * t + 1) + 1 := by omega
      have e2 : 3 * w + 2 = 2 * (3 * t + 2) + 1 := by omega
      exact ⟨by rw [e1]; exact odd2_mod3 (3 * t + 1),
              by rw [e2]; exact odd2_mod3 (3 * t + 2)⟩

-- ═════════════════════════════════════════════════════════════════════════
-- RECEIPTS: axiom audit — sorryAx must NOT appear.
-- ═════════════════════════════════════════════════════════════════════════

/- ═════ CHARTER STATEMENT SHAPES (each discharged by the compiled proofs) ═════ -/

-- MOD8, full form (j >= 0): 3^j+1 = 2^e  ⟺  j ∈ {0,1}
example : ∀ j : Nat, (∃ e : Nat, 3 ^ j + 1 = 2 ^ e) ↔ (j = 0 ∨ j = 1) := mod8_lemma

-- MOD8, charter headline (j >= 1): power of 2 ⟺ j = 1
example (j : Nat) (hj : 1 ≤ j) : (∃ e : Nat, 3 ^ j + 1 = 2 ^ e) ↔ j = 1 := mod8_shift_iff hj

-- MOD8, KC-07-A(c) consumption: j >= 1 and 3^j+1 = 2^e ⟹ factor is exactly 4
example (j e : Nat) (hj : 1 ≤ j) (h : 3 ^ j + 1 = 2 ^ e) : j = 1 ∧ e = 2 := mod8_shift hj h

-- ODD2, engine form: trit 0 of every odd power of 2 is 2
example (u : Nat) : 2 ^ (2 * u + 1) % 3 = 2 := odd2_mod3 u

-- ODD2, banked form: 2^(2u+1) mod 9 in {2,5,8}
example (u : Nat) : 2 ^ (2 * u + 1) % 9 = 2 ∨ 2 ^ (2 * u + 1) % 9 = 5
  ∨ 2 ^ (2 * u + 1) % 9 = 8 := odd2_mod9 u

-- ODD2 usage face: 4·(2·4^a)^3 = 2^(6a+5), dead at trit 0
example (a : Nat) : 4 * (2 * 4 ^ a) ^ 3 = 2 ^ (6 * a + 5) := face_2_4a a
example (a : Nat) : (4 * (2 * 4 ^ a) ^ 3) % 3 = 2 := face_2_4a_trit0 a

-- KC-07-A(a) packaged: odd w kills both faces of n = 2^w at digit 0
example (w : Nat) (hw : w % 2 = 1) :
    (2 ^ (3 * w)) % 3 = 2 ∧ (2 ^ (3 * w + 2)) % 3 = 2 := kc07_a_odd_faces w hw

/- RECEIPT: the theorem statements, verbatim -/

#check @mod8_lemma
#check @mod8_shift_iff
#check @mod8_shift
#check @odd2_mod3
#check @odd2_mod9
#check @face_2_4a
#check @face_2_4a_trit0
#check @kc07_a_odd_faces
