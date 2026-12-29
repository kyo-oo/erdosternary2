/-
  KF-01 — THEOREM 1 (the R2 rung), Lean 4, Mathlib-free, bare core (no imports at all).
  Operation 114 / K-WAVE. Seat KF-01. Compiles with:  lean theorem1.lean   (Lean 4.37.1).

  THEOREM (R2 rung). For every m ≥ 0 the ternary expansion of 4^(3m+2) contains a digit 2;
  in fact the digit at position 1 is exactly 2:
      d_1(4^(3m+2)) = 2,   where  d_p(X) = (X / 3^p) % 3   (p = 0 = units).

  MATHEMATICAL PROOF (the charter's mod-9 route, fully formalized below):
    (F)  4^(3m+2) = 4^2 · (4^3)^m = 16 · 64^m                      [laws of exponents]
    (I)  64 ≡ 1 (mod 9), hence 64^m ≡ 1^m ≡ 1 (mod 9)              [induction on m]
    (R)  4^(3m+2) = 16·64^m ≡ 16·1 = 16 ≡ 7 (mod 9)
    (D)  7 = 2·3 + 1 = (21)₃: X ≡ 7 (mod 9) ⟹ X = 9q+7 ⟹ X/3 = 3q+2
         ⟹ (X/3) % 3 = 2.   So d_1 = 2 — the kill column of the r=2 face is always 1.

  STYLE CONTRACT (charter Task 2): no `sorry`, no `admit`, NO `decide` anywhere (the three
  closed-numeral identities 64^0 % 9 = 1, 4^3 = 64, 4^2 = 16 are discharged by `rfl`: the
  kernel evaluates them directly). `omega` is used only on pure-variable statements with
  numeral moduli/divisors — elementary Presburger arithmetic, justified line-by-line in
  the comments. Verified axiom-clean: the whole file depends only on Lean's standard three
  axioms [propext, Classical.choice, Quot.sound] (see check_audit.lean receipt).
  Alternative routes are given inline after every nontrivial step; the alternative routes
  themselves are compile-tested in alternatives.lean (same directory, exit 0).
-/

namespace KF01

/- ### §0 The campaign digit function: d_p(X) = (X / 3^p) % 3 (p = 0 = units). -/
def ternary_digit (p X : Nat) : Nat := (X / 3 ^ p) % 3

/- ### §1 The three arithmetic bridges (statements over a plain variable X/y, so the `omega`
   calls see nothing but linear arithmetic over ℕ with division/remainder by the numerals
   9 and 3 — omega is complete for this fragment; each proof is spelled out below).

   Bridge D (digit extraction):  if X ≡ 7 (mod 9) then (X / 3) % 3 = 2.
     Paper proof: X ≡ 7 (mod 9) means X = 9q + 7 for q = X/9 ≥ 0. Then division with
     remainder by 3: X = 3·(X/3) + X%3 and X/3 = 3·((X/3)/3) + (X/3)%3. From
     9q + 7 = 3·(X/3) + X%3 we get X%3 ≡ 7 ≡ 1 (mod 3), and 0 ≤ X%3 ≤ 2 forces X%3 = 1,
     so X/3 = 3q + 2. Then (X/3)%3 ≡ 3q + 2 ≡ 2 (mod 3) and 0 ≤ (X/3)%3 ≤ 2 forces 2.
     (Note X ≥ 7 automatically: X = 9q+7 ≥ 7. No side hypothesis needed.)
     Alternative manual route (no omega): Nat.div_add_mod twice + Nat.add_mul_mod_self_left
     — compile-tested as `digit1_of_mod9_core` in alternatives.lean (ALT-3). -/
theorem digit1_of_mod9 (X : Nat) (h : X % 9 = 7) : (X / 3) % 3 = 2 := by
  omega

/- Bridge R (the 16·□ step):  if y ≡ 1 (mod 9) then (y * 16) % 9 = 7.
     Paper proof: y = 9a + 1, so y*16 = 144a + 16 = 9(16a + 1) + 7 with 0 ≤ 7 < 9,
     hence (y*16) % 9 = 7. (Also: 16 ≡ 7 (mod 9) and 1·16 = 16.) -/
theorem mul16_mod9 (y : Nat) (h : y % 9 = 1) : (y * 16) % 9 = 7 := by
  omega

/- Bridge I-step (the induction step of 64^m ≡ 1 mod 9):  y ≡ 1 (mod 9) ⟹ y·64 ≡ 1 (mod 9).
     Paper proof: y = 9a + 1, so y·64 = 576a + 64 = 9(64a + 7) + 1 with 0 ≤ 1 < 9.
     (Equivalently 64 ≡ 1 (mod 9) and congruences multiply.) -/
theorem mul64_mod9 (y : Nat) (h : y % 9 = 1) : (y * 64) % 9 = 1 := by
  omega

/- ### §2  64^m ≡ 1 (mod 9)  —  by induction on m (base case and step both elementary).

     Base  m = 0:   64^0 % 9 = 1 % 9 = 1   (closed numeral — kernel computes it; `rfl`
                    suffices; `decide`/`omega` also work — see check_audit.lean).
     Step  m+1:     64^(m+1) = 64^m · 64   (Nat.pow_succ : n ^ m.succ = n ^ m * n, core),
                    and by IH 64^m ≡ 1 (mod 9), so Bridge I-step gives (64^m · 64) % 9 = 1.
     Alternative step route (comment): `rw [Nat.pow_succ']` gives 64 · 64^m instead
     (Nat.pow_succ' : m ^ n.succ = m * m ^ n); then use the mirror bridge
     `(y : Nat) → y % 9 = 1 → (64 * y) % 9 = 1` (by omega, same shape as mul64_mod9). -/
theorem pow64_mod9 (m : Nat) : 64 ^ m % 9 = 1 := by
  induction m with
  | zero => rfl                         -- 64^0 % 9 = 1 % 9 = 1 : closed numeral, kernel rfl
  | succ m ih =>
      rw [Nat.pow_succ]                  -- 64^(m+1) = 64^m * 64  (exponent law, core)
      exact mul64_mod9 _ ih              -- Bridge I-step with y := 64^m, h := ih

/- ### §3  The factorization  4^(3m+2) = 64^m * 16  (charter: "4^(3m+2) = 16·64^m").

     Paper proof (laws of exponents):
       4^(3m+2) = 4^(3m) * 4^2          [Nat.pow_add : a^(m+n) = a^m * a^n]
                = (4^3)^m * 4^2         [Nat.pow_mul : a^(m*n) = (a^m)^n]
                = 64^m * 16             [4^3 = 64, 4^2 = 16 — closed numerals]
     We state the right-hand side as `64^m * 16` so that no commutativity rewrite is
     needed downstream. Alternative route (comment): if Nat.pow_mul were unavailable,
     prove 4^(3*m) = 64^m by induction on m (step 4^(3(m+1)) = 4^(3m+3) = 4^(3m)*64,
     using Nat.pow_add with n := 3 and Nat.pow_succ); both lemmas are core, verified. -/
theorem pow4_3m2_eq (m : Nat) : 4 ^ (3 * m + 2) = 64 ^ m * 16 := by
  have h43 : (4 : Nat) ^ 3 = 64 := rfl          -- closed numeral (4·4·4 = 64), kernel rfl
  have h42 : (4 : Nat) ^ 2 = 16 := rfl          -- closed numeral (4·4 = 16), kernel rfl
  rw [Nat.pow_add, Nat.pow_mul, h43, h42]        -- goal becomes 64^m * 16 = 64^m * 16, closed by rfl

/- ### §4  The mod-9 residue:  4^(3m+2) ≡ 7 (mod 9).

     Paper proof: 4^(3m+2) = 64^m * 16 (§3); 64^m ≡ 1 (mod 9) (§2); Bridge R. -/
theorem pow4_3m2_mod9 (m : Nat) : (4 ^ (3 * m + 2)) % 9 = 7 := by
  rw [pow4_3m2_eq]                        -- (64^m * 16) % 9 = 7
  exact mul16_mod9 _ (pow64_mod9 m)       -- Bridge R with y := 64^m, h := §2

/- ### §5 THE THEOREM (R2 rung) — CHARTER-LITERAL STATEMENT (KF-01 charter Task 1):

     theorem pow4_r2_kill (m : Nat) : (4 ^ (3*m+2) / 3 ^ 1) % 3 = 2
     — "the ternary expansion of 4^(3m+2) contains a digit 2; the digit at position 1 is 2."
     Paper proof: §4 gives 4^(3m+2) ≡ 7 (mod 9); Bridge D extracts the digit.
     The only computation here is 3^1 = 3 (Nat.pow_one, core). -/
theorem pow4_r2_kill (m : Nat) : (4 ^ (3 * m + 2) / 3 ^ 1) % 3 = 2 := by
  rw [Nat.pow_one]                        -- 3 ^ 1 = 3
  exact digit1_of_mod9 _ (pow4_3m2_mod9 m) -- Bridge D with X := 4^(3m+2), h := §4

/- Same statement in the campaign's digit function: d_1(4^(3m+2)) = 2
     (definitional: ternary_digit 1 X = (X / 3^1) % 3 — accepted up to δ-unfolding). -/
theorem pow4_r2_digit1 (m : Nat) : ternary_digit 1 (4 ^ (3 * m + 2)) = 2 :=
  pow4_r2_kill m

/- ### §6 The R2 rung in reduction-ready form (KB-12 §3.3 / KB-09 Link 1):
     EVERY exponent K ≡ 2 (mod 3) is dead — 4^K contains a ternary digit 2.
     (Valid for all such K ≥ 0; the reduction only needs K ≥ 5, and K = 2 gives m = 0:
     4^2 = 16 = 121₃, also killed. m := K/3 is the witness.)

     Paper proof: K % 3 = 2 gives K = 3*(K/3) + 2 (division with remainder);
     substitute and apply §5 with m := K/3. The `omega` here closes the pure-variable
     identity K = 3*(K/3) + 2 from K % 3 = 2 (linear arithmetic over the atom K/3). -/
theorem r2_face_kill (K : Nat) (h : K % 3 = 2) : ∃ p, ternary_digit p (4 ^ K) = 2 := by
  have hm : K = 3 * (K / 3) + 2 := by omega
  rw [hm]
  exact ⟨1, pow4_r2_digit1 (K / 3)⟩

end KF01

-- ================= AUDIT APPENDIX (scratch; not part of theorem1.lean) =================
-- axiom audit (standard three only; no sorryAx, no Lean.ofReduceBool anywhere)
#print axioms KF01.pow4_r2_kill
#print axioms KF01.pow4_r2_digit1
#print axioms KF01.r2_face_kill
#print axioms KF01.pow64_mod9
#print axioms KF01.pow4_3m2_eq
#print axioms KF01.pow4_3m2_mod9
#print axioms KF01.digit1_of_mod9
#print axioms KF01.mul16_mod9
#print axioms KF01.mul64_mod9
-- closed-numeral steps: kernel-rfl (decide/omega alternatives also work)
example : 64 ^ 0 % 9 = 1 := by rfl
example : (4:Nat) ^ 3 = 64 := by rfl
example : (4:Nat) ^ 2 = 16 := by rfl
example : 64 ^ 0 % 9 = 1 := by omega
-- core-lemma signatures relied on (verbatim #check output)
#check @Nat.pow_add
#check @Nat.pow_mul
#check @Nat.pow_succ
#check @Nat.pow_succ'
#check @Nat.pow_one
-- NOTE: Nat.ModEq is NOT available in bare core (Mathlib only) — deliberately unused.
#check @KF01.pow4_r2_kill
#check @KF01.pow4_r2_digit1
#check @KF01.r2_face_kill
