-- NEGATIVE CONTROLS (for report §5): wrong witnesses must FAIL.
def d (p x : Nat) : Nat := (x / 3^p) % 3

-- (1) wrong column: 4^12 has its single 2 at col 10, NOT at 9 or 11
example : d 9 (4^12) = 2 := by decide    -- expected: FAIL
example : d 11 (4^12) = 2 := by decide   -- expected: FAIL
