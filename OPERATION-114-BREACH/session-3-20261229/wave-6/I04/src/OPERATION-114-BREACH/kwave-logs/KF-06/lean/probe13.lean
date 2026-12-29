-- AC-normalization probe: monomial identity
example (e u : Nat) :
    (1 + (e * u)) ^ 3 = 1 + 3 * (e * u) + 3 * (e * u) * (e * u) + (e * u) * (e * u) * (e * u) := by
  have s1 : (1 + b) * (1 + b) = 1 + 2 * b + b * b := by
    sorry
  sorry
