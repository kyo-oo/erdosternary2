# P11 — Seam Receipt (Wave P quick seat; A12's compact close-out, Operation 128)

**Scope:** verify I02/F14's residual table in `swarm/forge/GSTSeamLift.lean` and the
Law-6 offset law. **Checker:** `swarm/forge/p11_seam_check.py` (Python, exact
big-int; parses `gstResidualTable` out of the Lean source, recomputes the ET2 `c`
recurrence pins c₁ = 7, c₂ = 9709, c₃ = (4²⁷−1)/81, c_s ≡ 178 (mod 243) for s ≥ 4 —
all re-derived and asserted, not trusted).

## Results

| Check | Result |
|---|---|
| Table entries parsed from `gstResidualTable` (GSTSeamLift.lean:93) | **31** (F14's repaired count; I02's 30 ⊂ them, +the missed cell `(.three, 2, 2, 3)`) — all `(σ,k,r)` distinct |
| Offset law `off(σ,k) = ⌊4·(c_σ mod 3^k)/3^k⌋` on 20 sample entries (even stride, all four sheet classes covered) | **20/20 match** |
| Extras (same big-int path) | all 31 entries match the law; `.one k≥4` class convention off = 0 holds for k = 4..12; off = 0 margin entries **7/7**; 31st cell present ✓ |

Stable-class offsets computed at the `gstClassRep` sheet s = 5 (s-independence
`c_s mod 3^k`, k ≤ 4, asserted for s = 4..12).

## Verdict

**PASS** — the 31-entry table exists as F14 repaired it and every sampled offset
is the Law-6 pin `⌊4·(c_σ mod 3^k)/3^k⌋` (the Ω∞ `delta` of `gstOmega`). No
Lean toolchain in the sandbox (campaign law) — this is the arithmetic receipt,
not a lake build; the `sorry`-free status of the Lean proofs is out of P11's
seat (statements-only contract).
