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
#print axioms three_pow_mod8
#print axioms three_pow_ge9
#print axioms pow2_ge10_imp
#print axioms pow2_mod8
#print axioms mod8_lemma
#print axioms mod8_shift_iff
#print axioms pow2_ge8
#print axioms pow2_eq4
#print axioms mod8_shift
