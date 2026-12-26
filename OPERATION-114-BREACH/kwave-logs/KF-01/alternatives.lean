/-
  KF-01 — ALTERNATIVE PROOF ROUTES (compile-tested, bare Lean 4.37.1).
  These are NOT needed by theorem1.lean (route A there compiles clean); they exist so
  that every inline "alternative route" comment in theorem1.lean is itself machine-checked.
  Run:  lean alternatives.lean   (exit 0, no output)
-/

namespace KF01Alt

/- ALT-1: mirror induction step — Nat.pow_succ' : m ^ n.succ = m * m ^ n,
   i.e. 64^(m+1) = 64 * 64^m (base multiplied on the LEFT), with the mirror bridge. -/
theorem mul64_mod9' (y : Nat) (h : y % 9 = 1) : (64 * y) % 9 = 1 := by omega

theorem pow64_mod9' (m : Nat) : 64 ^ m % 9 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Nat.pow_succ']
      exact mul64_mod9' _ ih

/- ALT-2: the induction step WITHOUT omega — core mod lemmas only.
   64^(m+1) = 64^m * 64, then Nat.mul_mod : a * b % n = a % n * (b % n) % n:
   (64^m * 64) % 9 = ((64^m % 9) * (64 % 9)) % 9 = (1 * 1) % 9 = 1. -/
theorem pow64_mod9_core (m : Nat) : 64 ^ m % 9 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]        -- ((1) * (64 % 9)) % 9 = (1 * 1) % 9 = 1
      -- goal closed by the rewrite's automatic rfl

/- ALT-2b: the whole mod-9 computation of §4 via Nat.pow_mod (core):
   4^(3m+2) % 9 = (4^(3m+2) % 9) ... = ((4 % 9) ^ (3m+2)) % 9 — not directly useful
   (exponent not closed); the useful core route is the factorization one:
   (64^m * 16) % 9 = ((64^m % 9) * (16 % 9)) % 9 = (1 * 7) % 9 = 7. -/
theorem mul16_mod9_core (y : Nat) (h : y % 9 = 1) : (y * 16) % 9 = 7 := by
  rw [Nat.mul_mod, h]                          -- (1 * (16 % 9)) % 9 = (1 * 7) % 9 = 7
  -- goal closed by the rewrite's automatic rfl

/- ALT-3: the digit bridge WITHOUT omega — division-with-remainder bookkeeping.
   X ≡ 7 (mod 9): X = 9q + 7 (q = X/9). Then X/3 = 3q + 2, and (3q+2) % 3 = 2 % 3 = 2.
   Fully manual: Nat.div_add_mod twice + one omega on a pure-variable identity +
   Nat.add_mul_mod_self_left for (2 + q*3) % 3 = 2 % 3. -/
theorem digit1_of_mod9_core (X : Nat) (h : X % 9 = 7) : (X / 3) % 3 = 2 := by
  have h9 := Nat.div_add_mod X 9            -- 9 * (X/9) + X % 9 = X
  rw [h] at h9                              -- 9 * (X/9) + 7 = X
  have hX3 : X / 3 = 3 * (X / 9) + 2 := by
    have h3 := Nat.div_add_mod X 3          -- 3 * (X/3) + X % 3 = X
    omega                                   -- linear in atoms X/3, X%3, X/9
  rw [hX3, Nat.add_comm, Nat.add_mul_mod_self_left]
      -- (2 + 3 * (X/9)) % 3 = 2 % 3 = 2   [Nat.add_mul_mod_self_left : (x + y*z) % y = x % y]
      -- goal closed by the rewrite's automatic rfl

end KF01Alt
