# P09 — GENEALOGY RECEIPTS ON FRESH GROUND (Wave P quick seat — A14's compact close-out)

Task: verify I13's packet receipts on fresh ground — (R1) the mod-27 kill set {2,5,6,7,8}, (R2) the
descent child m′ = m − r·3^s < m on 10^5 fresh m, (R3) the pure-scale firing rows for S ≤ 15.
Engine: `forge/p09_genealogy_verify.py` (exact big-int + modular, no floats), verbatim output
`forge/p09_output.txt`, ALL CHECKS PASSED in 1.7 s. Fresh ground: chain m ∈ [10^6, 10^12] (every
prior chain seat stopped at 5·10^5), mod-27 samples to 10^18, exact-integral lteCoeff path to
S = 15 (I13 exact stopped at 8, A14 at 10, i27 modular at 40); fresh RNG seed 2027009.

## R1 — mod-27 kill set {2,5,6,7,8}: HOLDS
- ord(4) mod 27 = 9 exactly. m%9 ∈ {2,5,6,7,8} ⇒ 4^m mod 27 = {16,25,19,22,7} = 121/221/201/211/021₃
  — each carries a 2 in rows 0..2; compat m%9 ∈ {0,1,3,4} ⇒ {1,4,10,13} = 001/011/101/111₃ clean.
- SHARP LAW (all 27 residues): fires in rows 0..2 ⟺ m ≡ {2,5,6,7,8} (mod 9) ⟺ m mod 27 ∈ the 15
  residues {2,5,6,7,8,11,14,15,16,17,20,23,24,25,26}. The literal claim (m ≡ {2,5,6,7,8} mod 27,
  m ≥ 5) is the 5-residue core — CONFIRMED; A14's hygiene fix confirmed (I13's receipt-line
  {2,5,7,8} omitted class 6 = 19 = 201₃, which fires).
- Fresh: 100,000 kill-residue m (5 × 20,000, m ≤ 10^18, m ≥ 5), two paths (direct pow(4,m,27) vs
  period-9 reduction): ALL FIRE in rows 0..2, 0 bad; first-2 census: m%27 = 2→row 1, 5→1, 6→2,
  7→2, 8→1 (row 0 never fires: 4^m ≡ 1 mod 3). 100,000 fresh compat m: rows 0..2 clean, 0 bad.
  Exhaustive exact-big-int anchor m = 5..276: 272/272, both paths agree digit-for-digit.

## R2 — descent child m′ = m − r·3^s < m on 10^5 fresh m: HOLDS
- 100,000 fresh m ∈ [10^6, 10^12], I27 genealogy classifier chains, EVERY edge verified: m = 3^s·u,
  3 ∤ u, r = u%3 ∈ {1,2}, u = 3n+r, m′ = m − r·3^s = 3^(s+1)·n < m STRICT, 3 | m′, 3 ≤ m′,
  m′ ∉ {0,1,2,4,5}, v₃(m′) ≥ s+1. 110,128 edges, 0 bad.
- I13 head specialization: every s ≥ 1 head edge (u%9 ∈ {4,7}) has r = 1 — 44,246 edges, 0
  exceptions; extended classes (u%9 ∈ {2,8}) have r = 2 — 43,632; s = 0 root descent (m ≡ 1,4
  mod 9, r = 1) — 22,250, chain starts only (all children have s ≥ 1, so A14's s=0 lane is closed
  arithmetically by I27's root descent).
- Termination: all 100,000 chains land at banked kills, never PAID {0,1,4}: mod27 55,597 ·
  tower_axis_L1 22,113 · omega_L2 22,147 · pure_scale_1 67 · pure_scale_2 76; max length 21 (at
  m = 277,199,346,619). Kill ROW of 4^m verified modularly at ALL terminals; deep sub-batch
  (5,000): literal first-2 of the terminal sheet — mod27 ≤ 2, pure scales exactly s+2 / s+1,
  tower_axis_L1 exactly s+2 (4,494/4,494 spot-confirmed), omega_L2 exactly s+1 (the banked 2 at
  row s+2 verified too — both rows fire).
- Boundary (honest): this closes the ARITHMETIC layer; the transport certificate (hstep /
  GenuineChildCertified) remains the genealogy's one unpaid item (per A14/I27), not tested here.

## R3 — pure-scale firing rows, S ≤ 15: VERIFIED (two independent paths)
- 4^(3^S), S = 1..15: row 0 = 1, rows 1..S = 0, row S+1 = 1, FIRST 2 at exactly row S+2.
  4^(2·3^S), S = 0..15: row 0 = 1, rows 1..S = 0, FIRST 2 at exactly row S+1 (S = 0: 16 = 121₃
  fires at row 1). S = 0 cube: 4 = 11₃ — the lone clean pure scale (m = 1, a paid shadow).
- Paths: pow(4, 3^S, 3^(S+8)) vs exact 2^(2·3^S) bit-shift + reduce — identical digits for every
  S ≤ 15 (S = 15: 4^(3^15) = 2^28,697,814, an exact 3.6 MB integer, handled directly).
- Engine receipts: exact big-int lteCoeff S = (4^(3^S)−1)/3^(S+1) ≡ 7 (mod 9), S = 1..15, zero
  modular arithmetic; u_S ≡ 178 (mod 243) exact for S ≥ 4 ⇒ second pinned 2 at row S+5 (rows
  S+1..S+5 = [1,2,1,0,2]); cube-lift recursion u_{S+1} = u_S + 3^(S+1)u_S² + 3^(2S+1)u_S³
  verified mod 3^8 for S = 1..14.

## VERDICT
- mod-27 law holds: YES — 5-residue kill set {2,5,6,7,8} fires in rows 0..2 on 100k fresh kill m
  + 100k clean compat m + full 27-residue table (ord(4) mod 27 = 9, period-9 sharp law).
- pure-scale rows verified: YES — S ≤ 15, first 2 exactly at row S+2 / S+1, two independent paths
  (modular + exact big-int), lteCoeff ≡ 7 (mod 9) exact, second pin row S+5, cube-lift recursion.
- VERDICT: I13's three packet receipts CONFIRMED on fresh ground (kill set correctly {2,5,6,7,8}
  per A14's fix); descent arithmetic closed to 10^12 with 0 bad edges and full chain termination —
  arithmetic layer of the genealogy receipt-hard, unpaid item unchanged (hstep certificate).
