/-
  bridgeb.lean — THE STRUCTURAL LAWS, LEAN-READY (the Bridge-B bank)
  Seat KF-06, K-WAVE, OPERATION 114.

  Contents (the three charter theorems, Lean-4 shape, CORE LEAN ONLY — no Mathlib):
    §0  Digit infrastructure: d, Quiet, First2At, IsRun, AllRunsEven, FirstOddRun.
    §1  THE TREE COUNT LAW, arithmetic core (COMPLETE — no sorry):
        e-sequence (cubing induction, NO LTE) → odometer law → digit-share →
        two-children lemma.  The set-counting induction is §1.6 (SORRY-TREE).
    §2  THE TILING THEOREM (statement + ⟸/⟹ directions; run-decomposition
        glue precisely sorried: SORRY-TILE-1/2).
    §3  THE CASCADE LAW (corrected statement; the division carry machine
        defined; machine lemmas; run-analysis glue: SORRY-CASC-1/2/3).

  SORRY LEDGER (each `sorry` carries a SORRY-ID; full inventory in report §6):
    SORRY-TREE    the set-counting induction |R_{P+1}| = 2·|R_P| (fiber-count glue)
    SORRY-TILE-1  quiet X decomposes as the sum over its maximal 1-runs
    SORRY-TILE-2  the domino-tiling arithmetic block of the ⟸ direction
    SORRY-CASC-1  the division carry machine emits the digits of X/4 (Lemma A)
    SORRY-CASC-2  the run-alternation prefix induction (Lemmas C/D)
    SORRY-CASC-3  the top-run impossibility (Lemma F, parity route)
-/

-- =========================================================================
-- §0 DIGIT INFRASTRUCTURE
-- =========================================================================

/-- Ternary digit of `x` at position `p` (little-endian; `p = 0` = units). -/
def d (p x : Nat) : Nat := x / 3 ^ p % 3

theorem pow3_pos (p : Nat) : 0 < 3 ^ p := by
  induction p with
  | zero => decide
  | succ n _ => simp [Nat.pow_succ]; omega

theorem d_lt (p x : Nat) : d p x < 3 := by
  unfold d
  omega

theorem d_zero (p : Nat) : d p 0 = 0 := by
  simp [d, Nat.zero_div, Nat.zero_mod]

/-- Digit `p` is unchanged by adding a multiple of `3^(p+1)`. -/
theorem d_congr (p k B : Nat) : d p (B + 3 ^ (p + 1) * k) = d p B := by
  have h3 : 3 ^ (p + 1) * k = 3 ^ p * (3 * k) := by
    rw [Nat.pow_succ]; simp [Nat.mul_assoc, Nat.mul_comm]
  unfold d
  rw [h3, Nat.add_mul_div_left B (3 * k) (pow3_pos p)]
  omega

/-- Digit `p` depends only on the residue mod `3^(p+1)`. -/
theorem d_mod (p A : Nat) : d p A = d p (A % 3 ^ (p + 1)) := by
  have hA : A % 3 ^ (p + 1) + 3 ^ (p + 1) * (A / 3 ^ (p + 1)) = A := by
    rw [Nat.add_comm, Nat.div_add_mod]
  have h := d_congr p (A / 3 ^ (p + 1)) (A % 3 ^ (p + 1))
  rw [hA] at h
  exact h

theorem d_congr' (p A B : Nat) (h : A % 3 ^ (p + 1) = B % 3 ^ (p + 1)) :
    d p A = d p B := by
  rw [d_mod, h, d_mod p B]

theorem d_mod_mod (p A P : Nat) (h : p + 1 ≤ P) :
    d p (A % 3 ^ P) = d p A := by
  apply d_congr'
  have hexp : p + 1 + (P - p - 1) = P := by omega
  have hdvd : 3 ^ (p + 1) ∣ 3 ^ P := by
    refine ⟨3 ^ (P - p - 1), ?_⟩
    have h1 : 3 ^ P = 3 ^ (p + 1 + (P - p - 1)) := by rw [hexp]
    exact h1.trans (Nat.pow_add 3 (p + 1) (P - p - 1))
  exact Nat.mod_mod_of_dvd A hdvd

/-- Digit `p` of `Z + 3^p · w` is `(d p Z + w) % 3`. -/
theorem d_add_pow (p Z w : Nat) : d p (Z + 3 ^ p * w) = (d p Z + w) % 3 := by
  unfold d
  rw [Nat.add_mul_div_left Z w (pow3_pos p)]
  omega

theorem d_add_pow' (p Z w : Nat) : d p (Z + w * 3 ^ p) = (d p Z + w) % 3 := by
  rw [Nat.mul_comm w (3 ^ p)]; exact d_add_pow p Z w

/-- `X` is quiet: every ternary digit is 0 or 1. -/
def Quiet (X : Nat) : Prop := ∀ p, d p X ≤ 1

theorem quiet_zero : Quiet 0 := by
  intro p; rw [d_zero p]; decide

theorem quiet_mod {X : Nat} (hX : Quiet X) {P : Nat} (p : Nat) (hp : p < P) :
    d p (X % 3 ^ P) ≤ 1 := by
  rw [d_mod_mod p X P (by omega : p + 1 ≤ P)]
  exact hX p

/-- `First2At X p`: `p` is the FIRST position with digit 2 — i.e. `first2 X = p`
    in the campaign's notation (the least p with d_p X = 2, formalized
    extensionally). -/
def First2At (X p : Nat) : Prop := d p X = 2 ∧ ∀ q, q < p → d q X ≠ 2

theorem First2At_unique {X p p' : Nat}
    (h : First2At X p) (h' : First2At X p') : p = p' := by
  obtain ⟨hp, hmin⟩ := h
  obtain ⟨hp', hmin'⟩ := h'
  rcases Nat.lt_or_ge p p' with hlt | hge
  · exact absurd hp (hmin' p hlt)
  rcases Nat.lt_or_ge p' p with hlt' | hge'
  · exact absurd hp' (hmin p' hlt')
  · exact Nat.le_antisymm hge' hge

/-- A maximal 1-run of `x`: starts at column `s`, length `L ≥ 1`; the digit
    at `s+L` is not 1 and the digit before `s` (if any) is not 1. -/
def IsRun (x s L : Nat) : Prop :=
  0 < L ∧ (∀ i, i < L → d (s + i) x = 1) ∧ d (s + L) x ≠ 1
    ∧ (s = 0 ∨ d (s - 1) x ≠ 1)

/-- Every maximal 1-run of `x` has even length (the "all-even" condition). -/
def AllRunsEven (x : Nat) : Prop := ∀ s L, IsRun x s L → 2 ∣ L

/-- `[s, e]` is the FIRST odd maximal 1-run of `x`: an odd-length maximal run
    (occupying columns s..e; length e+1−s) all of whose predecessors are even. -/
def FirstOddRun (x s e : Nat) : Prop :=
  IsRun x s (e + 1 - s) ∧ ¬(2 ∣ (e + 1 - s))
    ∧ (∀ s' L', IsRun x s' L' → s' < s → 2 ∣ L')

-- =========================================================================
-- §1 THE TREE COUNT LAW — arithmetic core (COMPLETE)
-- =========================================================================

/-- AC-normalization for polynomial identities over Nat (poor man's `ring`). -/
macro "poly_norm" : tactic =>
  `(tactic| simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    Nat.one_mul, Nat.mul_one, Nat.zero_add, Nat.add_zero, Nat.zero_mul,
    Nat.mul_zero])

/-- Distributivity-only normalization (keeps products untouched). -/
macro "dist_norm" : tactic =>
  `(tactic| simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
    Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.mul_zero])

-- §1.1 THE E-SEQUENCE LEMMA (the odometer's engine; NO LTE — pure cubing) ----

/-- THE E-SEQUENCE: for every P there is E with `4^(3^P) = 1 + E·3^(P+1)` and
    `E ≡ 1 (mod 3)`.  [KE-04 T2's e_P, indexed so no subtraction appears:
    this E is e_(P+1).] -/
theorem e_seq (P : Nat) : ∃ E, 4 ^ (3 ^ P) = 1 + E * 3 ^ (P + 1) ∧ E % 3 = 1 := by
  induction P with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨E, hE, hEmod⟩ := ih
    -- relations among the powers of 3
    have hvu : 3 ^ (n + 1) = 3 * 3 ^ n := by
      rw [Nat.pow_succ]; omega
    have hw : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by
      rw [Nat.pow_succ]; omega
    -- the cube expansion (products never contain sums; coefficient-1 monomials)
    have cube (b : Nat) :
        (1 + b) ^ 3
            = 1 + (b + (b + b)) + (b * b + (b * b + b * b)) + (b * b) * b := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero (1 + b),
          Nat.one_mul]
      poly_norm
    -- 4^(3^(n+1)) = (4^(3^n))^3
    have hpow : 4 ^ (3 ^ (n + 1)) = (4 ^ (3 ^ n)) ^ 3 := by
      rw [show 3 ^ (n + 1) = 3 ^ n * 3 from (Nat.pow_succ 3 n).symm, Nat.pow_mul]
    -- the exact identity 4^(3^(n+1)) = 1 + Q·3^(n+2) with Q ≡ E (mod 3)
    have hQ : 4 ^ (3 ^ (n + 1))
        = 1 + (E + E * E * 3 ^ (n + 1) + E * E * E * (3 ^ n * 3 ^ (n + 1)))
            * 3 ^ (n + 2) := by
      -- expand the cube, then normalize 3^(n+2) = 3·3^(n+1) and
      -- 3^(n+1) = 3·3^n EVERYWHERE, leaving a polynomial identity in the
      -- atoms E and 3^n, closed by AC-normalization.
      rw [hpow, hE, cube, hw, hvu]
      poly_norm
    refine ⟨E + E * E * 3 ^ (n + 1) + E * E * E * (3 ^ n * 3 ^ (n + 1)),
      hQ, ?_⟩
    -- Q % 3 = E % 3 = 1:  both extra terms carry a factor 3^(n+1) = 3·3^n
    have hfac : (E + E * E * 3 ^ (n + 1) + E * E * E * (3 ^ n * 3 ^ (n + 1))) % 3
        = E % 3 := by
      rw [hvu]
      have hpull : E + E * E * (3 * 3 ^ n) + E * E * E * (3 ^ n * (3 * 3 ^ n))
          = E + 3 * (E * E * 3 ^ n + E * E * E * (3 ^ n * 3 ^ n)) := by
        poly_norm
      rw [hpull]
      omega
    rw [hfac, hEmod]

-- §1.2 THE ODOMETER LAW ----------------------------------------------------

theorem pull_square (A B X : Nat) : (A * X) * (B * X) = A * B * (X * X) := by
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem pow4_mod3 (v : Nat) : 4 ^ v % 3 = 1 := by
  induction v with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]; decide

/-- First-order binomial: `(1 + m·3^M)^r = 1 + (r·m + 3j)·3^M` for some j. -/
theorem binom_first (m M r : Nat) :
    ∃ j, (1 + m * 3 ^ M) ^ r = 1 + (r * m + 3 * j) * 3 ^ M := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨j + (s * m + 3 * j) * m * 3 ^ (M - 1), ?_⟩
    have hMM : 3 ^ M * 3 ^ M = 3 ^ (M + 1) * 3 ^ (M - 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add,
        show M + 1 + (M - 1) = M + M from by omega]
    have hM1 : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [Nat.pow_succ]; omega
    rw [Nat.pow_succ, hj]
    -- the only non-AC step: fold (A·3^M)·(B·3^M) into A·B·(3^M·3^M),
    -- then use 3^M·3^M = 3^(M+1)·3^(M−1) = (3·3^M)·3^(M−1)  (M ≥ 1... any M ≥ 0:
    -- for M = 0 the factor 3^(M−1) = 1 still works)
    have h2 : ((s * m + 3 * j) * 3 ^ M) * (m * 3 ^ M)
        = 3 * ((s * m + 3 * j) * m * 3 ^ (M - 1)) * 3 ^ M := by
      rw [pull_square, hMM, hM1]
      poly_norm
    have hdist : (1 + (s * m + 3 * j) * 3 ^ M) * (1 + m * 3 ^ M)
        = 1 + ((s * m + 3 * j) * 3 ^ M + m * 3 ^ M
              + 3 * ((s * m + 3 * j) * m * 3 ^ (M - 1)) * 3 ^ M) := by
      have h0 : (1 + (s * m + 3 * j) * 3 ^ M) * (1 + m * 3 ^ M)
          = 1 + (s * m + 3 * j) * 3 ^ M + m * 3 ^ M
              + ((s * m + 3 * j) * 3 ^ M) * (m * 3 ^ M) := by
        have := Nat.add_mul (1 + (s * m + 3 * j) * 3 ^ M) 1 (m * 3 ^ M)
        rw [this]
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
          Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.mul_zero]
        poly_norm
      rw [h0, h2]
      poly_norm
    rw [hdist]
    poly_norm

/-- THE ODOMETER LAW (KE-04 T2): for P ≥ 1 and all v, r:
    `d_P(4^(v + r·3^(P−1))) = (d_P(4^v) + r) % 3`. -/
theorem odometer (P v r : Nat) (hP : 1 ≤ P) :
    d P (4 ^ (v + r * 3 ^ (P - 1))) = (d P (4 ^ v) + r) % 3 := by
  obtain ⟨E, hE, hEmod⟩ := e_seq (P - 1)
  -- 4^(3^(P−1)) = 1 + E·3^P   (index bookkeeping: (P−1)+1 = P)
  have hEP : 4 ^ (3 ^ (P - 1)) = 1 + E * 3 ^ P := hE
  obtain ⟨j, hj⟩ := binom_first E P r
  -- 4^(v + r·3^(P−1)) = 4^v + (4^v·(r·E + 3j))·3^P
  have hpow : 4 ^ (v + r * 3 ^ (P - 1))
      = 4 ^ v + (4 ^ v * (r * E + 3 * j)) * 3 ^ P := by
    rw [Nat.pow_add, hEP, hj]
    have hcal : 4 ^ v * (1 + (r * E + 3 * j) * 3 ^ P)
        = 4 ^ v + (4 ^ v * (r * E + 3 * j)) * 3 ^ P := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
      poly_norm
    rw [hcal]
  rw [hpow, d_add_pow']
  omega

-- §1.3 THE DIGIT-SHARE / PERIOD LAW ----------------------------------------

/-- Zeroth-order binomial: `(1 + m·3^M)^t = 1 + j·3^M` for some j. -/
theorem pow_one_add (m M t : Nat) : ∃ j, (1 + m * 3 ^ M) ^ t = 1 + j * 3 ^ M := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨j + m + j * m * 3 ^ M, ?_⟩
    rw [Nat.pow_succ, hj]
    have hdist : (1 + j * 3 ^ M) * (1 + m * 3 ^ M)
        = 1 + j * 3 ^ M + m * 3 ^ M + (j * 3 ^ M) * (m * 3 ^ M) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.mul_one, Nat.one_mul, Nat.zero_add, Nat.add_zero]
      dist_norm
    rw [hdist]
    poly_norm

/-- PERIOD / DIGIT-SHARE LAW (no LTE): shifting the exponent by a multiple of
    `3^p` never changes digit `p` of `4^exponent`. -/
theorem digit_share (p v t : Nat) :
    d p (4 ^ (v + t * 3 ^ p)) = d p (4 ^ v) := by
  obtain ⟨E, hE, _⟩ := e_seq p
  have hp : 4 ^ (t * 3 ^ p) = (4 ^ (3 ^ p)) ^ t := by rw [Nat.pow_mul]
  obtain ⟨j, hj⟩ := pow_one_add E (p + 1) t
  have h1 : 4 ^ (3 ^ p) = 1 + E * 3 ^ (p + 1) := hE
  have h2 : 4 ^ (v + t * 3 ^ p)
      = 4 ^ v + (4 ^ v * j) * 3 ^ (p + 1) := by
    rw [Nat.pow_add, hp, h1, hj]
    have hcal : 4 ^ v * (1 + j * 3 ^ (p + 1))
        = 4 ^ v + (4 ^ v * j) * 3 ^ (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
      poly_norm
    rw [hcal]
  rw [h2, d_congr]

-- §1.4 THE TWO-CHILDREN LEMMA ----------------------------------------------

/-- At every node of the quiet tree, the three children `v + r·3^(P−1)`
    (r ∈ {0,1,2}) have digit-P values `(D + r) % 3` — a permutation of
    {0,1,2}: exactly one child dies (digit 2), exactly two survive. -/
theorem two_children (P v : Nat) (hP : 1 ≤ P) (D : Nat) (hD : d P (4 ^ v) = D) :
    ∀ r, d P (4 ^ (v + r * 3 ^ (P - 1))) = (D + r) % 3 := by
  intro r
  rw [odometer P v r hP, hD]

theorem two_children_survive (P v : Nat) (hP : 1 ≤ P) (r : Nat) (hr : r < 3) :
    d P (4 ^ (v + r * 3 ^ (P - 1))) = 2 ↔ r = (2 - d P (4 ^ v)) % 3 := by
  rw [two_children P v hP (d P (4 ^ v)) rfl r]
  have hDlt : d P (4 ^ v) < 3 := d_lt P _
  omega
