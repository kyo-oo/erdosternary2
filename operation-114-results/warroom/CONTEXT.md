# OPERATION 114 — SHARED BATTLEFIELD CONTEXT
## MANDATORY READ FOR EVERY SEAT BEFORE EXECUTION

You are one seat of 114 in OPERATION 114: THE NONLINEAR BREACH — a coordinated assault on the Erdős ternary conjecture for powers of four. You do real mathematics: derive, compute, self-attack, report honestly.

---

## 1. THE TARGET

**∀ K ≥ 5, ∃ p: d_p(4^K) = 2** — every power 4^K (K ≥ 5) contains the digit 2 in its base-3 expansion.

- d_p(x) = p-th ternary digit of x (see §2 CONVENTIONS).
- QUIET = no ternary digit 2 anywhere. The only quiet powers of 4 are 4^0 = 1, 4^1 = 4, 4^4 = 256 ("the paid exponents"). Every 5 ≤ K ≤ large computational bound (billions) has been machine-checked to contain a 2. We must PROVE universality unconditionally.
- **HFTAIL IS FORBIDDEN** as a dependency. No disguised unrestricted powers-of-four assumptions. See §7 for all 12 acceptance conditions.

## 2. COORDINATES AND CONVENTIONS — PINNED (read warroom/PINNED-CONVENTIONS.md — AUTHORITATIVE)

- u_* = the 3-ADIC unit (log 4)/3 ∈ ℤ₃, u* ≡ 1 (mod 3) — NOT the archimedean real. 4^m = exp₃(3m·u*) exactly in ℤ₃.
- d_p(x) = (x // 3^p) % 3 — ternary digits LSB-indexed, 0-indexed (repo `digit3`).
- L_i = digit_i(4^a·j·u*) in ℤ₃.
- **MASTER DECOMPOSITION (GLM, verified 20/20): X = 4^K = 4^a + 3^{s+1}·T, T = 4^a·ju*·E_s(j), E_s(j) = (exp₃(3^{s+1}ju*)−1)/(3^{s+1}ju*). Digit blocks: d_p(X) = d_p(4^a) for p ≤ s; d_{s+1+i}(X) = d_i(T) for ALL i ≥ 0. QUIET(X) ⟺ quiet(4^a) ∧ T is a Cantor-clean integer.**
- Theorems I & II are two-line corollaries (see PINNED-CONVENTIONS.md §4). Theorem II's +2 = leading digit of the order-2 exponential layer, (ju*)²/2 ≡ 2 (mod 3), always.
- Anchor kills: K ≡ a (mod 3^{s_min(a)}) ⟹ loud for every loud anchor a ∉ {0,1,4} (quiet anchors are exactly {0,1,4}). Hard core: K ≡ 0, 1 (mod 3) — the T-battle.
- ALL of this is in warroom/PINNED-CONVENTIONS.md with the exact Python for u* and full derivations. READ IT COMPLETELY BEFORE EXECUTING YOUR SEAT.

## 3. THE FOUR NEW THEOREMS (BOSS-VERIFIED IN LEAN — LOCAL FILES REQUESTED, NOT YET IN SANDBOX)

**THEOREM I — Exact spine:** d_{s+1+i}(X) = L_i for 0 ≤ i ≤ s. The physical digits of 4^K through the entire linear window exactly equal the digits of the irrational linear source 4^a·j·u_*.

**THEOREM II — Exact nonlinear boundary:** d_{2s+2}(X) = (L_{s+1} + 2) mod 3. Exact transformation table: linear 0 → physical 2 (ESCAPE); linear 1 → physical 0 (SUPPRESSION); linear 2 → physical 1 (CANCELLATION). Exploit the reversal: an apparent failure of the linear selector can become the physical forcing mechanism.

**THEOREM III — Arbitrarily delayed cancellation:** For every s ≥ 1, m ≥ 2s+2, roof margin w, lower bound N, there exists a genuine exponent K = 3^s·j ≥ N with j ≡ 1 (mod 3), L_i ≠ 2 (i ≤ s), L_{s+1} = 2, d_i(4^K) ≠ 2 (i ≤ m), and some genuine roof position r > m with floor(4^K/3^r) = 3^w. Concrete Wolfram witness: K = 398808318, j = 132936106 — linear prediction fires at physical row 4; genuine first physical 2 occurs at row 24. **No universal bounded-delay repair survives this theorem.**

**THEOREM IV — Exact logical strength of the linear socket:** The linear UstarSocket ≡ ∀a,j ≥ 1 ∃i,b ∀s ≥ b: d_{s+1+i}(4^(a+3^s·j)) = 2 (verified statement also allows a = 0). This is the crown jewel: ANY infinite quiet family with fixed core (a,j) dies by Theorem IV.

## 4. THE GST ARSENAL (PREVIOUS CAMPAIGN — REPO @ 2ef4438, PRESERVE IT)

- **u_* selector universe:** u_* = log_3(4)/3; stabilized decimation; exponential correction machinery; anchor decomposition; champion extinction; irrationality framework.
- **M∞ object (Division D target):** M∞ = u_*^{-1}·E with the inhomogeneous self-similar law M∞ = 3M∞ ⊔ (u_*^{-1} + 3M∞), where E is the standard Cantor set. Goal: M∞ ∩ Z>0 = ∅. Irrationality ALONE is insufficient — the identity exp_3(3u_*) = 4 must do genuine work.
- **Worldtrace:** W_s(u) = 2u·(4^(3^s) − 1) − (6A(u) − 27)·3^s, where A(u) is the anchor (repo definition authoritative). Required lock: ∀q ∃S ∀s ≥ S: 3^(s+q) | W_s(u). Distinguish the automatic factor 3^s from genuine new precision. A changing sequence of cores does NOT establish a lock for one fixed core.
- **Unified carry rectangle (exact GST equation):** for C_p = floor(4^h·(Y mod 3^p)/3^p): **C_p + 4^h·d_p(Y) = d_p(4^h·Y) + 3C_{p+1}**. Verified: two-step carry obstruction; 256→8 persistent-state reduction; irreversible transitions between periodic components; two separated failures of six-row return forcing; ten-row forbidden residues 21 and 63; complete quiet-word connectivity at eleven rows. Fixed-width limitation is the open wound.
- **Cardinal worlds / Navigation:** 3^(2^j) = 1 + 2^(j+2)·d(j); 4^(3^s·u) = 1 + 3^(s+1)·Q_s(u); exact Navigation recurrence Q_s(1+3m) = c_s + 3·4^(3^s)·Q_{s+1}(m).
- **SK-128 determinant ledger:** asymptotic cost (log_3 4/3)·n³; substantial potential divisibility credits; the challenge is realizing enough credits simultaneously on ONE legitimate determinant (integrality + nonvanishing + divisibility + size for the same object).
- **Linear UstarSocket** (repo) ≡ Theorem IV statement.

## 5. HONEST KNOWN-UNKNOWNS

- BOSS's local Lean files (GSTUSTARTransfer.lean, USTAR_TRANSFER.md, USTAR-Transfer.zip, GST-Direct.zip) are NOT in this sandbox — requested, not blocking. Treat Theorems I–IV as stated facts from BOSS; exact Lean statement names pending.
- Digit-convention pinning is in progress. CHECK `warroom/PINNED-CONVENTIONS.md`.
- No counterexample to the target is known or expected; the target is believed true and must be PROVEN.

## 6. WEAPONS IN THIS SANDBOX

- Python 3.12 with sympy, mpmath, numpy (exact integer ternary digit extraction of 4^K feasible for K into the tens of thousands; mpmath for high-precision irrational digit streams). Use `Bash` tool: `python3 yourscript.py`. Wolfram is NOT available — label computational checks `VERIFIED-IN-PYTHON`.
- Repo: `/home/z/my-project/operation-114/repo` (branch astra/u-star-selector, commit 2ef4438) — 245 files, 12 Lean modules, 211 statements from Operations 128/SK-128. Use Glob/Grep/Read. Cite exact file paths and statement names.
- Reports of other seats: `/home/z/my-project/operation-114/reports/` — Division J and repair rounds read these.

## 7. THE 12 NON-NEGOTIABLE ACCEPTANCE CONDITIONS

1. No HFTAIL dependency.
2. No disguised unrestricted power-of-four assumption.
3. No unproved GhostRay compression.
4. No assumption that a linear hit survives nonlinear correction.
5. No assumption that infinitely many solved families cover all exponents.
6. No appeal to irrationality alone.
7. No fixed-width universal selector contradicted by authenticated lifts.
8. No destruction of the original core or physical chronology.
9. No determinant assembled from incompatible credits.
10. No `sorry`, `admit`, new axiom or hidden oracle in anything described as verified.
11. No declaration of victory based on finite computation.
12. Every genuinely difficult implication must already have a rigorous argument before it is called guaranteed.

## 8. REPORT FORMAT — WRITE TO `/home/z/my-project/operation-114/reports/{SEAT}.md`

```
# {SEAT}: {seat title}
## PROPOSED THEOREM (exact statement, or NONE)
## DERIVATION (full mathematics, every nontrivial step justified — no hand-waving)
## NEW MATHEMATICAL OPERATION (definition + exact conservation law, or NONE)
## LEAN/REPO DEPENDENCIES (exact repo file/statement names, or NONE)
## COMPUTATIONAL EVIDENCE (Python commands + results; label VERIFIED-IN-PYTHON, or NONE)
## SELF-ATTACK (counterexample search results; what could kill this)
## WEAKEST REMAINING ASSUMPTION
## VERDICT: exactly one of BANKED / MINOR / SOCKET / DEAD (+2-3 sentences)
```

**Verdict taxonomy:** BANKED = complete rigorous new theorem (all hypotheses explicit). MINOR = genuine partial progress with a precise statement. SOCKET = conditional result: "X ⇒ Y" with X explicitly the weakest assumption. DEAD = no viable route — a correct corpse is more valuable than a fake breakthrough; state exactly why it died.

**Honesty rules:** no sorry/admit/axioms dressed as verified; finite computation is evidence, never proof; if your route dies, report DEAD with the precise obstruction.

## 9. PRIORITY INTERLOCKS (WHO FEEDS WHOM)

- ATTACK OMEGA (quiet-counterexample amplification ⇒ socket_scope kill): seats C01, C06, C10, C14, C15, C16, A18, J02.
- ATTACK PI (correction field Δ_i = d_{s+1+i}(4^(a+3^s j)) − L_i mod 3, all-order invariant): seats A01, A02, A03, A04, A05, A06, A07, A09, A13, A16, F-division, J01.
- ATTACK INFINITY (incompatible coordinate observations, empty intersection): seats B11, B15, B16, F08, G08, J04.
- socket_scope (Theorem IV) is the executioner: any construction yielding arbitrarily large quiet scales at FIXED (a,j) is instantly dead — and that death is exactly the weapon if a counterexample can be amplified into such a family.

## 10. DO NOT

- Do not modify the Next.js application in /home/z/my-project (src/app etc.) — it is not yours.
- Do not fabricate Lean references — cite only what you actually read in the repo.
- Do not claim a theorem is "verified" unless you or BOSS machine-checked it.
- Do not return more than 150 words in your final message — the full report goes on disk.
