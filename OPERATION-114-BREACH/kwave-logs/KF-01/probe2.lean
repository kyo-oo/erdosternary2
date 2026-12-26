-- KF-01 probe 2: what is definitionally true in bare Lean 4.37.1?
#print Nat.add
#print Nat.mul
#print Nat.pow

example (m : Nat) : m + 0 = m := by rfl
example (m : Nat) : m + 1 = Nat.succ m := by rfl
example (a : Nat) : a ^ 0 = 1 := by rfl
example (a : Nat) : a ^ 1 = a := by rfl
example (a n : Nat) : a ^ (n + 1) = a * a ^ n := by rfl
example (a n : Nat) : a ^ Nat.succ n = a * a ^ n := by rfl
example (x : Nat) : x * 1 = x := by rfl
example (x y : Nat) : x * (y + 1) = x + x * y := by rfl

-- rw forms:
example (a n : Nat) : (a ^ (n + 1)) % 9 = 7 := by
  rw [Nat.pow_succ]; sorry

example (a n : Nat) : (a ^ Nat.succ n) % 9 = 7 := by
  rw [Nat.pow_succ]; sorry

-- show form:
example (a n : Nat) (h : (a ^ (n+1)) % 9 = 7) : (a * a ^ n) % 9 = 7 := by
  show (a ^ (n+1)) % 9 = 7
  exact h

example (a n : Nat) (h : (a ^ (n+1)) % 9 = 7) : (a * a ^ n) % 9 = 7 := by
  show (a * a ^ n) % 9 = 7
  exact h
