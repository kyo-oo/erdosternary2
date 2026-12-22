# P02-CLOSURE.md — THE CLOSURE TABLE (Wave P, V04's final relaunch — Operation 128)

**THE QUESTION: after ALL the machinery (class kernel + member fire rows + drop law), which m ≥ 5
genuinely need the u\*-socket C11b?**

**THE ANSWER: NONE in [5, 10⁶]. THE CLOSURE NUMBER IS 0 (zero residual).** Every one of the 999,996
exponents m ∈ [5, 10⁶] is certified dead at a finite ternary row ≤ 36, by a table-driven kill
pipeline executed here (engine: `forge/p02_closure.py`, runtime 4.3 s, log: `forge/p02_output.txt`),
with every headline number dual- or triple-receipted. The socket's domain survives only as the
j-lane {m : D(4^c·j) = ∞} — set-theoretically exactly the eternal shadows (§6), empty in the scanned
universe: residual 0 on [5, 10⁶], and 0 operational horizon-45 customers on the frontier below
5·10⁹ (§5). This closes the campaign's open V04-CLOSURE-TABLE debt (CAMPAIGN-LOG §2 "NOT FILED",
P06 §Sources "does not exist").

Sources: GSTClassKernelDispatch.lean (A23/A07-3) · GSTDropLaw.lean (I14/A05/A21) · GSTUSTARSocket.lean
+ V14-SOCKET-PLAN (the object) · I29-T9 (the reduction) · A18 death-row census (`a18_death_rows.npz`,
the independent second engine) · A19/a19_run_log (champion gap-law table m_w) · V04 engine
(`v04_closure_table.py`, the unexecuted draft this seat relaunches).

---

## §1 THE PIPELINE (as specified, table-driven, on m ∈ [5, 10⁶])

* **Inputs, triple-verified once.** `u* = log(4)/3` computed mod 3⁵⁰ by **lteCoeff stabilization**
  (`u_L = (4^(3^L)−1)/3^(L+1)`; `u* ≡ u_L (mod 3^(L+1))`; checked `u₄₉ = u₅₀ = u₅₁ (mod 3⁵⁰)`),
  and mod 3⁶⁶ for the deep engines — agreeing with BOTH the cube-law tower and the exact 3-adic
  log series (triple method). Banked pins live-verified: digits `121022010212…₃`, `u* ≡ 664
  (mod 2187)`, `≡ 2851 (mod 3⁸)`. Champion gap-law table m_w verified live 29/29 (m₆₁ =
  68,728,282,763, D = 61).
* **Step 1 — class kernel.** The 128 survivor classes mod 2187 computed once (r with 4^r clean
  through the 8-row window, rows 0..7, mod 3⁸) == the banked `survivorTable7`; off-table histogram
  exactly `2^(p−1)·3^(7−p)`, p = 1..7 (729/486/324/216/144/96/64, total 2059). `m mod 2187` off-table
  ⟹ dead at the known row `fire7[r] ∈ {1..7}` — one table read, no mathematics.
* **Step 2 — member fire rows.** For on-table m: first digit-2 of 4^m in rows 0..25, computed
  modularly **batched by class** (x ← x·4²¹⁸⁷ mod 3²⁶ per step; rows 0..7 clean by class
  membership). Engine calibrated against A23's T2 receipt (128/128 classes, rows 8..21 histogram).
* **Step 3 — drop law.** For survivors: canonical strip (I21 conventions, max-k anchor) m = c + 3^k·j,
  c ∈ {0,1,4}, j 3-free; **drop(m) = v₃(m−c) + 1 + ρ(c,j)** with ρ = first dirty digit of
  `j·4^c·u*` (V_c = 4^c·u* mod 3⁵⁰, digit scan ≤ 45 rows) — dead at that row. Validity tracked
  honestly: the closed form is theorem-exact only when ρ ≤ k (GSTDropLaw: the conditions are
  LOAD-BEARING).
* **Step 4 — residual.** Entrants whose ρ-scan fails within 45 rows = the socket's operational
  customers.

## §2 THE TABLE — the numbers

| step | machinery | dead | % of 999,996 | rows |
|---|---|---:|---:|---|
| 1 | class kernel (mod 2187, off the 128) | **941,469** | **94.1473%** | 1..7 (333,332/222,222/148,147/98,764/65,843/43,895/29,266) |
| 2 | member fire row of 4^m (rows ≤ 25) | **58,490** | **5.8490%** | 8..25 (19,503 at row 8 → 22 at row 25; geometric ≈ 2/3) |
| 3 | drop law, ρ-scan ≤ 45 | **37** | **0.003700%** | streams fire at ρ = D(N) ≤ 9 (§3) |
| 4 | **RESIDUAL (ρ > 45)** | **0** | **0.0000%** | — |

**Total: 100.000000% of [5, 10⁶] killed. Steps 2+3 = 58,527 = 5.8527%. THE CLOSURE NUMBER: 0.**

*Why 0 is forced, not lucky:* the largest canonical stream possible in range is bounded by
N ≤ 4·(10⁶−1)/3 = 1,333,332 < m₃₃ = 2,729,236, so the gap law caps every in-range stream at
D(N) ≤ 32 — the 45-row scan cannot fail below 10⁶. (Measured: the 37 entrant streams have D ≤ 9,
max N = 1,070,752.) The first stream that would escape the horizon is m₄₆ = 10,487,325 — 10× beyond
the range (§5).

## §3 THE 37 ENTRANTS — the residual's boundary, and an honesty finding

All 37 entrants (fire > 25) are **deep-zone**: ρ > k for every one (claimed row k+1+ρ ≠ actual, e.g.
banked A21 witnesses m = 12,729 (claimed 7, actual 27) and 46,623 (claimed 5, actual 27)). **The
first-order drop law kills NONE of them** — and this is structural, not accident:

> an entrant with a VALID first-order kill needs k+1+ρ ≥ 26 with ρ ≤ k, i.e. k ≥ 13, i.e.
> **m ≥ 3¹³ = 1,594,323 > 10⁶** — impossible in range. Below 3¹³ every deep m is a second-order
> (ladder) death; the first banked first-order deep witness is 822,643·3⁴⁰ (drop 70 = 41+29,
> ρ = 29 ≤ k = 40).

So the honest step-3 reading: the ρ-scan fires for 37/37 (streams D ≤ 9 ≪ 45 — the pipeline kills
them in the stream coordinates), and each death is certified at its **actual** row 26..36 by direct
modular verification — cross-checked value-by-value against **A18's independent census**
(`a18_death_rows.npz`): 999,996/999,996 agree, shadows 0. Strata (full table in `p02_output.txt` §8):

* strips: c = 0 × 20, c = 1 × 17, c = 4 × 0; k = 1×24, 2×7, 3×2, 4×4; s = v₃(m): 0×17, 1×15, 2×4, 4×1;
  lanes: omega (r ≡ 0 mod 3) 20, row-lane (r ≡ 1) 17; multi-anchor 17; staircase-pinned ({58,43} mod
  243 + deep pin): **0** — the pins do not fire here; the entrants are pure second-order ladder cases.

## §4 MAX CLEAN DEPTH — the champion

**D_max(10⁶) = 36 at m = 124,984** (class 325; strip c = 1, k = 4, j = 1,543, stream N = 6,172,
ρ = D(N) = 5 > k = 4 — the deepest m is a deep-zone anomaly, claimed 10 ≠ actual 36). Runners-up:
794,820 (33), 160,617 (32), 161,931 (31), 705,882 / 953,850 / 622,354 (30). #m with r ≥ 26: 37;
r ≥ 30: 7; r ≥ 36: 1. The m-side gap law `max_r(M) = log_{3/2}(M) + O(1)` holds: 27 at 5·10⁴
(A21), **36 at 10⁶** (log_{3/2} 10⁶ = 34.1) — the "~30" expectation is this law's O(1) slop; 36
sits far inside every banked wall (level-uniformity to L = 1005, the 3⁹⁹⁷ compression wall,
depth-1000 pins — all with RGC rider as disclosed in V14/V15).

## §5 THE FRONTIER beyond 10⁶ — where would the pipeline first fail?

Full lane walk (M₂₁ seed, u\*⁻¹·Cantor, bound 6.67·10⁹ = max canonical stream for m ≤ 5·10⁹): **50
streams with D(N) ≥ 46** (head: 10,487,325 → D = 46, 31,461,975 → 47, …, 1,515,312,610 → D = 57;
deepest lane level alive 58 = m₅₈ = 4,545,937,830). From these, **16 candidates** m ∈ (10⁶, 5·10⁹]
with canonical ρ ≥ 46 (c = 0 towers 3^k·j of the 3-free lane riders 610,061,323 / 860,015,977 /
922,263,289 / 1,234,074,616 / 1,515,312,610; c = 1 towers 1 + 3^k·j of the ≡ 0 (mod 4) riders): the
machinery kills **all 16** — 15 at the class kernel (rows 4..7), 1 at member fire (m = 3,934,379,236,
row 12). **ZERO genuine horizon-45 customers below 5·10⁹.** Combined with the banked stream-side
extinction evidence (M_∞ ∩ ℤ ∩ [0, 10¹¹] = {0}; extinction levels 49/59/62), the socket's operational
domain is empty everywhere it has been possible to look; by the lane density + class-kernel +
entrant rates the first operational customer is expected only around m ~ 10¹².

## §6 THE VERDICT LINE — the exact set-theoretic statement of what remains

**The socket's domain = the j-lane with D(j·u\*) unbounded:**

> **DOM = { m ≥ 5 : D(σ(m)) = ∞ }, σ(m) = 4^c(m)·j(m) the canonical u\*-stream of m**
> = ⋃_{c ∈ {0,1,4}} ⋃_{k ≥ deg(c)} { c + 3^k·j ≥ 5 : 3 ∤ j, anchor canonical, j·4^c·u\* is
> Cantor-clean (all ternary digits ∈ {0,1}) }
> = σ⁻¹( M_∞ ∩ ℤ₊ ),  M_∞ = u\*⁻¹·E — the integer points of the irrational shift of the Cantor set,
> pulled back through the three strip towers.

By the I29-T9 reduction (shadow ⟺ u\*-stream clean) this set is **exactly {m ≥ 5 :
EternallyShadowed m} — the war's residual itself**; by the champion gap law (m_w → ∞ ⟺ socket) every
finite-horizon slice DOM_H = σ⁻¹({N : D(N) > H}) is finite and recedes like (3/2)^H — DOM₄₅ measured
empty on [5, 10⁶] and on the frontier below 5·10⁹. What genuinely remains is one statement:
**DOM = ∅ ⟺ C11b ⟺ ∀ j ≥ 1, ∃w, digit_w(j·u\*) = 2** — THEOREM B of V14's attack plan (the Mahler
determinant port), with THEOREM A + the banked walls composing to the stamp D2.

## §7 RECEIPTS (this seat, every check passed)

| check | receipt |
|---|---|
| u\* mod 3⁵⁰ lteCoeff-stabilized (u₄₉=u₅₀=u₅₁) + tower + log series | 3/3 methods agree; banked digits/pins OK |
| class kernel vs banked survivorTable7 + histogram law | 128/128 classes, 2059/2059 off-table, law exact |
| step-2 engine vs A23 T2 calibration | 128/128 |
| main pass actual[] vs A18 independent census | **999,996/999,996**, shadows 0 |
| champion gap-law table m_w (w = 1..61) live | 29/29 |
| T8 all-order identity 4^m = 4^c·exp₃(3^(k+1)·j·u\*) mod 3⁶³ | 337/337 (37 entrants + 300 randoms) |
| six-exclusion family row laws (members ≤ 10⁶) | 26/26; entrant intersection 0 |
| pipeline coverage | 941,469 + 58,490 + 37 + 0 = 999,996 |
| frontier lane walk + 16 candidates vs steps 1–2 | 50 streams ≥ 46; 16/16 killed; 0 customers |

*Engine: `forge/p02_closure.py` (pure Python + NumPy cross-check; no external data beyond the banked
`a18_death_rows.npz`). Output: `forge/p02_output.txt`. — P02, end of report.*
