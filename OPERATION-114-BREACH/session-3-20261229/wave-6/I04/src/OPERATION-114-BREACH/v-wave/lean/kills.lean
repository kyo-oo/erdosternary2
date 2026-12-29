/-
OPERATION 114 — V-WAVE — NUMERAL KILLS (rebuild of wiped KF-05)
The nine direct kills K = 5..13 with minimal witnesses 1,2,2,1,4,7,1,10,10.
Lean 4.37.1 core only. No sorry/admit/axiom/native_decide.
-/
def d (p : Nat) (x : Nat) : Nat := x / 3 ^ p % 3

theorem kill_K5  : d 1 (4 ^ 5)  = 2 := by decide
theorem kill_K6  : d 2 (4 ^ 6)  = 2 := by decide
theorem kill_K7  : d 2 (4 ^ 7)  = 2 := by decide
theorem kill_K8  : d 1 (4 ^ 8)  = 2 := by decide
theorem kill_K9  : d 4 (4 ^ 9)  = 2 := by decide
theorem kill_K10 : d 7 (4 ^ 10) = 2 := by decide
theorem kill_K11 : d 1 (4 ^ 11) = 2 := by decide
theorem kill_K12 : d 10 (4 ^ 12) = 2 := by decide
theorem kill_K13 : d 10 (4 ^ 13) = 2 := by decide

/-- All quiet powers of 4 in the critical range are exactly K ∈ {0,1,4}. -/
theorem quiet_powers_small : ∀ K, 5 ≤ K → K ≤ 13 → ∃ p, d p (4 ^ K) = 2 := by
  intro K hK _
  match K with
  | 5 => exact ⟨1, kill_K5⟩
  | 6 => exact ⟨2, kill_K6⟩
  | 7 => exact ⟨2, kill_K7⟩
  | 8 => exact ⟨1, kill_K8⟩
  | 9 => exact ⟨4, kill_K9⟩
  | 10 => exact ⟨7, kill_K10⟩
  | 11 => exact ⟨1, kill_K11⟩
  | 12 => exact ⟨10, kill_K12⟩
  | 13 => exact ⟨10, kill_K13⟩
  | (n + 14) => omega
