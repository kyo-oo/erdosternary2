# PINNED CONVENTIONS + MASTER DECOMPOSITION — AUTHORITATIVE
## GLM, verified 20/20 in Python this session. Every seat reads this file.

---

## 1. CONVENTIONS (PINNED — repo-authoritative, numerically confirmed)

- **Digit function:** `d_p(x) = (x // 3^p) % 3` — ternary digits indexed from the LEAST significant digit, 0-indexed. (Repo: `digit3` in GSTCanonicalSevenAxisBridge.lean:22, GSTFourPowerDirectResidue.lean:9, GSTSocketKill.lean:30.)
- **u\* is the 3-ADIC unit (log 4)/3 ∈ ℤ₃**, u* ≡ 1 (mod 3). NOT the archimedean real log₃(4)/3. (Repo: GSTUSTARSocket.lean — `ustar`, `ustarL` via the LTE ladder 4^{3^L} = 1 + 3^{L+1}·lteCoeff(L).) Receipts matched exactly: u* ≡ 1, 7, 16 (mod 3, 9, 27); 60 LSB digits `121022010212101121000120012010002120112102000111102110102201` — byte-identical to the repo docstring.
- **L_i = digit_i(4^a·j·u\*) in ℤ₃** (the 3-adic product).
- **exp₃ = 3-adic exponential.** Key identity: **4^m = exp₃(3·m·u\*)** in ℤ₃ (since log(4) = 3u*, 4 ≡ 1 mod 3). This is the engine of everything below.

## 2. COMPUTING u* EXACTLY (Python — FIXED v2, machine-verified incl. LTE cross-check)

```python
def v3(k):
    v = 0
    while k % 3 == 0: v += 1; k //= 3
    return v

def ustar_mod(D):
    """u* mod 3^D = sum_{k>=1} (-1)^(k+1) * 3^(k-1)/k   (3-adic log(1+3)/3).
    v2 FIX: the valuation k-1-v3(k) is NOT monotone in k (it dips at multiples
    of 3), so NEVER break on it — sum the full safe range 1..2D+4 and skip
    terms with valuation >= D. v1's `while k-1-v3(k) < D: ... break` was
    silently wrong at 31 moduli D<=200 (e.g. D=7,16,24,25,34,43)."""
    total = 0
    for k in range(1, 2 * D + 6):
        val = k - 1 - v3(k)
        if val >= D:
            continue
        kp = k // 3 ** v3(k)
        term = pow(3, val, 3**D) * pow(kp, -1, 3**D) % 3**D
        total = (total + (-term if k % 2 == 0 else term)) % 3**D
    return total
```

**BULLETIN (v2):** If your computations used v1 ustar_mod, re-run with v2. Mandatory sanity: coherence `ustar_mod(D) % 3**d == ustar_mod(d)` for all d ≤ D; and LTE cross-check `ustar_mod(L+1) == ((4**(3**L)-1)//3**(L+1)) % 3**(L+1)` for L ≤ 8. All claims in §3/§4 of this file were re-verified with v2 (20/20 unchanged; battery independent of ustar for T since T = (4^K−4^a)/3^{s+1} is exact integer arithmetic).

## 3. THE MASTER DECOMPOSITION (GLM BANKED — complete derivation, verified 20/20)

For K = a + 3^s·j (3∤j, s ≥ 1, 4^a < 3^{s+1}), X = 4^K:

**X = 4^a + 3^{s+1}·T_{a,s,j},   T_{a,s,j} = 4^a·ju*·E_s(j) ∈ ℤ₊,   E_s(j) = (exp₃(W)−1)/W,   W = 3^{s+1}·ju*.**

- LTE gives v₃(4^{K−a} − 1) = 1 + v₃(K−a) = s+1, so T is a positive integer; T is a 3-adic unit (d_0(T) = 4^a·j mod 3 ≠ 0).
- Digit blocks are EXACT and DISJOINT (4^a < 3^{s+1} occupies digits 0..s; 3^{s+1}·T occupies digits s+1 and up):
  **d_p(X) = d_p(4^a) for 0 ≤ p ≤ s;   d_{s+1+i}(X) = d_i(T) for ALL i ≥ 0.**
- **QUIET(X) ⟺ quiet(4^a) ∧ T ∈ E∩ℤ** (T's full ternary expansion uses only {0,1} — T is a Cantor-clean integer).

## 4. THEOREMS I & II — DERIVED IN TWO LINES EACH (GLM, verified 20/20)

- **Theorem I:** E_s(j) = 1 + W/2 + W²/6 + … ≡ 1 (mod 3^{s+1}), so T ≡ 4^a·ju* (mod 3^{s+1}) ⟹ d_i(T) = L_i for 0 ≤ i ≤ s.
- **Theorem II:** T = A + 3^{s+1}·B + …, A = 4^a·ju*, B = 4^a·(ju*)²/2. B's block starts at digit s+1; no carry crosses (B ≡ 0 mod 3^{s+1}). d_{s+1}(T) = (L_{s+1} + d_0(B)) mod 3 and **d_0(B) = 4^a·j²·u*²·2⁻¹ ≡ 2 (mod 3)** (u*≡1, 3∤j, 2⁻¹≡2). Hence d_{2s+2}(X) = (L_{s+1}+2) mod 3. **The "+2" IS the second exponential layer's leading digit.**

## 5. THE CORRECTION CAKE — ALL-ORDER STRUCTURE (Division A's battlefield)

T = Σ_{k≥1} 3^{(k−1)(s+1)}·4^a·(ju*)^k/k!  — the order-k layer enters at digit

  **σ_k = (k−1)(s+1) − (k−s₃(k))/2**   (v₃(k!) = (k−s₃(k))/2, s₃ = ternary digit sum)

with body 4^a·(ju*)^k·(k!/3^{v₃(k!)})⁻¹. Layer leading digits: k=2 gives 2 (ALWAYS — Theorem II); k=3 gives ≡ 2j (mod 3). σ_2 = s+1, σ_3 = 2s+1, σ_4 = 3s+2, σ_5 = 4s+3, σ_6 = 5s+3, σ_7 = 6s+4, σ_8 = 7s+5, σ_9 = 8s+4, σ_10 = 9s+5…

**Δ_i := d_i(T) − L_i (mod 3):** Δ_i = 0 for i ≤ s; Δ_{s+1} = 2; beyond: layered sums + inter-layer carries (raw Δ streams extracted for 8 battery triples, on file in this session's log; seats A01/A03 must derive the exact all-order law and verify against fresh streams).

## 6. THE SOCKET LIMIT (Theorem IV mechanics — repo champion data)

Fixed (a,j), s → ∞: W → 0 in ℤ₃ ⟹ E_s(j) → 1 ⟹ T_{a,s,j} → A = 4^a·ju*. If D(A) = death level (first digit of A equal to 2; repo: D(j) = first w with udigit j w = 2), then for every s ≥ D(A) the window contains A's death digit: **d_{s+1+D(A)}(4^{a+3^s·j}) = 2. FIXED-(a,j) INFINITE QUIET FAMILIES ARE DEAD.** Champion death levels (repo receipts, GSTUSTARSocket.lean): D(7)=14, D(679)=19, D(3495775)=45, D(94385925)=48, D(4545937830)=58, D(68728276381)=61 (deepest ≤ 10^11); D(3j) = D(j)+1 (pure ÷3 chains); D grows ~log_{3/2} — the raw j-socket has UNBOUNDED memory (gamma_memory_verdict).

## 7. THE ANCHOR KILLS (GLM BANKED — the induction weapon)

- Quiet anchors: 4^a quiet ⟺ a ∈ {0,1,4} (values 1, 4, 256; 16=121₃ and 64=2101₃ are loud; a ≥ 5 loud by strong induction on the exponent, since a < K always).
- If ANY valid decomposition of K has a LOUD anchor: X is loud at a position ≤ s (the anchor block IS X's low block).
- **Kill table: K ≡ a (mod 3^{s_min(a)}) ⟹ LOUD** for every loud anchor a, where s_min(a) = ⌈a·log₃4⌉ − 1. Instant classes: K ≡ 2 (mod 9), K ≡ 3 (mod 27), K ≡ 5 (mod 3^6), K ≡ 6 (mod 3^7), K ≡ 7 (mod 3^8), K ≡ 8 (mod 3^10), … (16 = 121₃ has d_1 = 2; 64 = 2101₃ has d_3 = 2; 1024 has d_1 = 2; 4096 has d_3 = 2; …)
- **HARD CORE (needs T-analysis):** K ≡ 0 (mod 3) → anchor a=0, s = v₃(K), j = K/3^s; K ≡ 1 (mod 3) → anchor a=1, s = v₃(K−1) (anchor a=4 iff v₃(K−4) ≥ 5). For s ≥ D(4^a·j): window kill (§6). **THE REAL WAR: s < D(4^a·j) — the correction zone.**

## 8. THE REDUCED WAR — WHAT OPERATION 114 MUST ACTUALLY PROVE

**Conjecture ⟺ for every valid (a,s,j) with quiet anchor a ∈ {0,1,4}: T_{a,s,j} = 4^a·ju*·E_s(j) is NOT a Cantor-clean integer** — plus the loud-anchor induction closes all other K.

Quietness forces a CASCADE of layer conditions: layer 2 forces **L_{s+1} ≠ 0** (else d_{s+1}(T) = 2 — instant kill); each deeper layer forces conditions on deeper L-digits and inter-layer carries (seats A03/A04/A05 derive the full cascade). **Theorem III (BOSS, Lean-verified): the cascade can be kept quiet arbitrarily long** (witness K = 398808318, j = 132936106: linear fires at row 4, first physical 2 at row 24) — so NO bounded-delay law exists; the kill must come from GLOBAL structure: the roof (archimedean top block of T), a full-cake invariant, determinant/integrality machinery, or an intersection of incompatible GST coordinate laws.

## 9. CUBE-LIFT CONSISTENCY (seat A02's dynamics)

K' = a + 3^{s+1}·j = a + 3^s·(3j) gives two windows on the SAME X: T_{a,s,3j} = 3·T_{a,s+1,j} ⟺ E_s(3j) = E_{s+1}(j) (same W). The window slides by one cube lift; digit-disjointness shifts with it.

## 10. NOTATION BRIDGE (BOSS's directive ↔ this file)

The directive's "u_* = log₃(4)/3" is THIS 3-adic u* in GST convention (confirmed: Theorems I/II hold 20/20 under the 3-adic reading; the archimedean reading fails 11/16). The directive's digit positions d_p are LSB-indexed per the repo. M∞ = u*⁻¹·E, InStrata(j) ⟺ j·u* ∈ E (3-adic) — Division D's target M∞ ∩ ℤ₊ = ∅ is exactly: **no positive integer multiple of u* is Cantor-clean** — the same socket that governs the window deaths in §6.

## 11. VERIFICATION LEDGER (this session, all in Python, exact integer/3-adic arithmetic)

Battery of 20 valid (a,s,j) triples (K up to 5107): master split exact 20/20; Theorem I 20/20; Theorem II 20/20; d_0(4^a(ju*)²/2) = 2 on all tested; Δ streams extracted; layer entry positions σ_k consistent with streams; u* digits 60/60 vs repo. Scripts preserved: warroom/pin_conventions.py (earlier harness) and this session's inline verification (copy into warroom/ if needed).
