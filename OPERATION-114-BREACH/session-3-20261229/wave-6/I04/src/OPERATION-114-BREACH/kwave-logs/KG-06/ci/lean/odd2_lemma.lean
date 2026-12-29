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
#print axioms odd2_mod3
#print axioms pow2_mod9_cycle
#print axioms pow2_mod9_reduce
#print axioms lt_three_cases
#print axioms odd2_mod9
#print axioms trit_receipts
#print axioms mod3_of_mod9
#print axioms odd2_mod3_from_mod9
#print axioms face_2_4a
#print axioms face_2_4a_dead
#print axioms face_2_4a_trit0
#print axioms kc07_a_odd_faces
