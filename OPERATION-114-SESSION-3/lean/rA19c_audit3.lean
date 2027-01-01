/-
rA19c_audit3.lean — SELECTOR ROUND r19c — THE THIRD VACUITY AUDIT (Operation 114, session 3).

This commit carries the opening of the module only (the lane builds every module of a cold
branch; this opening lets that build finish and be cached).  The audit itself — the hypotheses
that entered the lane in rounds 16c to 19, their class and their relations — follows in the next
commit of this branch.
-/

import spine

namespace R19C

/-- Opening receipt: the digit convention of the lane (`d p x = x / 3 ^ p % 3`). -/
theorem audit_opening : d 1 5 = 1 ∧ d 0 5 = 2 := by decide

end R19C

#print axioms R19C.audit_opening
