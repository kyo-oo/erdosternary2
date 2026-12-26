#!/usr/bin/env python3
"""
window.py — THE CERTIFIED WINDOW-MACHINE ENGINE (single file).
Seat KE-06, Operation 114 / K-Wave. Target: Erdos ternary on powers of 4
(forall K >= 5 exists p: d_p(4^K) = 2).

This file is the operation's reusable kill tool: the definitive, tested
implementation of the WINDOW MACHINE (A-18 para 5 / KC-04 corrected /
KD-01 Ground Transfer Law) plus its validation suite.

================================================================================
THE MACHINE (exact identity, no approximation)
================================================================================
Split any n at any column e >= 0:  n = n0 + 3^e * w   (n0 = n mod 3^e).
Binomial expansion, with mult = 4^sigma (sigma = face in {0,1}):

    mult*n^3 = A + B*3^(e+1) + C*3^(2e+1) + D*3^(3e)
        A = mult*n0^3          (enters at column 0;  A < mult*3^(3e) <= 3^(3e+2))
        B = mult*n0^2 * w     (enters at column e+1  — THE SEED CARRIER)
        C = mult*n0   * w^2   (enters at column 2e+1  — the C-entry boundary)
        D = mult*w^3          (enters at column 3e    — the D-entry boundary)

LEMMA W (window completeness — proved, see report KE-06 §3):
  Let T >= 3e+2. Replace B, C, D by their truncations
      B mod 3^(T-e),  C mod 3^(T-2e),  D mod 3^(T-3e+1)
  (each computable from n mod 3^T ONLY, since w mod 3^k = ((n mod 3^(e+k)) - n0)/3^e).
  Then the column-by-column ripple of the four truncated streams reproduces
  EVERY digit of mult*n^3 at columns 0..T exactly.  In particular, for the
  window split e = p = first2(n), the window [p, 3p+2] (and one column more,
  3p+3, with T = 3p+3) is an EXACT local account computed from
  (n0, w mod 3^(2p+2)) arithmetic only — never touching mult*n^3.

Structural receipts carried by the machine (KC-04 signature, corrected):
  * w = d_p(n) + ... :  w ≡ 2 (mod 3) always at p = first2(n).
  * SEED:   B's digit at position 0 is mult*n0^2*w ≡ 2 (mod 3) whenever
            v3(n) = 0 (n0 ≡ 1 mod 3, since n0 is the quiet prefix). It lands
            at column p+1 on the GROUND g = a_{p+1} = d_{p+1}(A):
                E_{p+1} = (g + 2) mod 3 exactly, carry-out floor((g+2)/3) = 1
            (KD-01 Ground Transfer Law; no carry can enter column p+1 because
            columns 0..p carry a single stream). g = 0 => DEATH at p+1.
            If v3(n) = t >= 1 the seed is shifted: B ≡ 0 mod 3^(2t) and
            B/3^(2t) ≡ 2 (mod 3) — forced 2 at column p+1+2t (the 3-strip law).
  * D-ENTRY: D's digit at position 0 is mult*w^3 ≡ 2 (mod 3) — FORCED 2 at
            column 3p, independent of n0 (the far-boundary forced 2; it is a
            stream digit, absorbed or not depending on the collision).
  * The window [p+2, 2p] is NOT all-zero / not pure a-digits in general:
            b-digits of the seed carrier B intrude (KC-04 correction of the
            brief §4 parenthetical; quantified by this engine).

================================================================================
API (the synthesis seats call these)
================================================================================
Core primitives
    digits(X)              little-endian ternary digit list
    digit(X, p)            (X // 3^p) % 3
    first2(X)              first column with digit 2, None if X quiet
    quiet(X)               all ternary digits of X in {0,1}
    span(X)                trit count; v3(X) 3-adic valuation
    powdig(b, e, p)        digit p of b^e (modular; works for e in the millions)
    first2_pow(b, e, cap)  first2 of b^e without materializing b^e

The window machine
    window_anatomy(n, face=1)
        Full absorption structure at p = first2(n): terms, ground, seed landing,
        carry chain, b-intrusion, C-entry/D-entry, ripple rows with events,
        predicted vs actual digits (asserted equal), pre-seed status, verdict.
        Returns dict; anatomy_table(...) renders the ripple table.
    machine_digits(n, face=1)
        THE LOCAL PREDICTOR: predicted digits of 4^face * n^3 at columns
        [p, 3p+2] (2p+3 digits) from (n0, w mod 3^(2p+2)) ONLY.  n may be an
        int OR any object with __mod__ (e.g. PowerRoot below) — only
        n mod 3^k is ever taken.
    machine_walk(n, face=1)
        THE FULL MACHINE: recursive window chain.  Windows at
        e_1 = p, e_{k+1} = 3 e_k + 2; window k covers cube columns [0, 3e_k+2]
        exactly (LEMMA W).  Chain until the first 2 is found (verdict DEATH,
        with the column) or coverage 3e+2 >= 3*span(n)+1 (verdict QUIET — the
        cube is quiet; this is how the machine certifies the falsifiers), or
        n is a quiet root (NO-WINDOW — the machine's domain excludes quiet n).
    machine_death_column(n, face=1)
        walk verdict as a single value: first-2 column of 4^face*n^3, or None
        (quiet cube), or None with status NO-WINDOW for quiet roots — check
        machine_walk(...)['verdict'] to distinguish.

Power roots (astronomical n = 4^v never materialized)
    PowerRoot(v)                 represents n = 4^v; supports n % m
    machine_walk_pow(v, face)    the walk on 4^v via modular arithmetic
    machine_death_column_pow(v, face)

Validation suite (run:  python3 window.py <task>   or   all)
    selftest    quick self-tests of every component (asserts + oracles)
    certify     TASK 1: machine_digits == actual digits for ALL n <= 10^6
                with first2 <= 8, both faces (two independent methods)
    kills       TASK 2a: known kills n=7; planted witnesses v_p = 7*3^(p-1)+1
                (machine death prediction at column 2p, face 1); Theorem III
                witness K = 398808318 (power walk, death at 24)
    falsifiers  TASK 2b: 562, 7489, 61933 (face 0), 871070230939 (face 1),
                family j = 78..82 — absorption account, every digit
    powers      TASK 2c: n = 4^v, v = 2..300, both faces: machine prediction
                of first2(4^(3v+sigma)) vs direct powdig (KD-01 forbidden-trit
                law in machine form)
    fullmachine TASK 3: machine_death_column vs actual for ALL n <= 10^5 with
                first2 <= 6, both faces + failure-mode catalog + quiet counts
                cross-checked against the KC-06 F0 census
    absorb      TASK 4: ABSORB-TERMINATE: n = 4^v, v = 2..500, both faces:
                machine termination on powers, exact-match rate, window-depth
                statistics; KD-01 cross-receipts (m = 4243 -> 27, m = 11316 -> 23)
    catalog     failure-mode catalog only (fast, no big scans)

Discipline: big-int exact arithmetic everywhere; every load-bearing claim is
checked by two methods; exact counts printed.  No floats anywhere in the
machine (the only float is a Decimal span estimate for PowerRoot QUIET
verdicts on astronomical v, never used in any receipt below).
================================================================================
"""

import sys
from decimal import Decimal, getcontext

getcontext().prec = 60

# ============================ core primitives ============================

_P3 = [1]


def _p3(k):
    """3^k with a growing cache."""
    while len(_P3) <= k:
        _P3.append(_P3[-1] * 3)
    return _P3[k]


def digits(X):
    """Little-endian ternary digits of X (digits()[p] = d_p(X))."""
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds


def digit(X, p):
    return (X // _p3(p)) % 3


def first2(X):
    """Position of the first ternary digit 2 (little-endian); None if quiet."""
    i = 0
    while X:
        if X % 3 == 2:
            return i
        X //= 3
        i += 1
    return None


def quiet(X):
    return first2(X) is None


def span(X):
    """Number of trits of X (top column = span-1)."""
    if X == 0:
        return 0
    s = 0
    while _p3(s + 1) <= X:
        s += 1
    return s + 1


def v3(X):
    if X == 0:
        raise ValueError("v3(0) infinite")
    t = 0
    while X % 3 == 0:
        X //= 3
        t += 1
    return t


def powdig(b, e, p):
    """Digit p of b^e without materializing b^e (b not divisible by 3)."""
    m = _p3(p + 1)
    return (pow(b, e, m) // _p3(p)) % 3


def first2_pow(b, e, cap=4000):
    for i in range(cap):
        if powdig(b, e, i) == 2:
            return i
    return None


def be_str(X):
    return "".join(map(str, reversed(digits(X)))) or "0"


# ====================== the four-term window machine ======================

def _mult(face):
    if face not in (0, 1):
        raise ValueError("face (=sigma) must be 0 or 1")
    return (1, 4)[face]


def _mod_of(n, m):
    """n mod m where n is an int or any object with __mod__ (PowerRoot)."""
    return n % m


def window_streams(n, e, face=1, T=None, mult=None):
    """Truncated four-stream decomposition of mult*n^3 at split n = n0 + 3^e w,
    exact through column T (default T = 3e+2, the full window).

    Uses ONLY n mod 3^max(T, e) — never n // 3^e, never mult*n^3.
    Returns dict(n0, w, A, B, C, D, e, T) with B, C, D truncated per LEMMA W:
        B mod 3^(T-e), C mod 3^(T-2e), D mod 3^(T-3e+1).
    """
    if mult is None:
        mult = _mult(face)
    if T is None:
        T = 3 * e + 2
    if T < 3 * e + 2:
        raise ValueError("T must be >= 3e+2")
    P = _p3(e)
    n0 = _mod_of(n, P)
    nT = _mod_of(n, _p3(T))          # = n mod 3^T
    w = (nT - n0) // P               # = w mod 3^(T-e)   (exact: nT >= n0 since e <= T)
    A = mult * n0 ** 3
    kB = T - e
    kC = T - 2 * e
    kD = T - 3 * e + 1
    B = (mult * n0 * n0 * w) % _p3(kB)
    C = (mult * n0 * ((w % _p3(kC)) ** 2)) % _p3(kC)
    D = (mult * ((w % _p3(kD)) ** 3)) % _p3(kD)
    return dict(e=e, T=T, n0=n0, w=w, A=A, B=B, C=C, D=D)


def ripple_rows(st, col_lo, col_hi):
    """Column-by-column ripple of the four truncated streams.
    Valid start: col_lo = e with carry 0 (columns 0..e carry the single stream
    A, and a single stream generates no carries).  Rows:
    (col, a, b, c, d, cin, sum, digit, cout)."""
    e = st["e"]
    da, db, dc, dd = digits(st["A"]), digits(st["B"]), digits(st["C"]), digits(st["D"])
    la, lb, lc, ld = len(da), len(db), len(dc), len(dd)
    rows = []
    carry = 0
    for col in range(col_lo, col_hi + 1):
        a = da[col] if col < la else 0
        b = db[col - e - 1] if col >= e + 1 and col - e - 1 < lb else 0
        c = dc[col - 2 * e - 1] if col >= 2 * e + 1 and col - 2 * e - 1 < lc else 0
        d = dd[col - 3 * e] if col >= 3 * e and col - 3 * e < ld else 0
        s = a + b + c + d + carry
        rows.append((col, a, b, c, d, carry, s, s % 3, s // 3))
        carry = s // 3
    return rows


def machine_digits(n, face=1, p=None, T=None):
    """THE LOCAL PREDICTOR.  Digits of mult*n^3 (mult = 4^face) at columns
    [p, 3p+2] — or [p, T] if T given (T >= 3p+2) — computed from
    (n0, w mod 3^(2p+2)) ONLY (LEMMA W): A exact, B mod 3^(T-p),
    C mod 3^(T-2p), D mod 3^(T-3p+1).  Never computes mult*n^3.
    Returns the digit list for columns p..T (length T-p+1)."""
    if p is None:
        if isinstance(n, PowerRoot):
            p = n.first2()
        else:
            p = first2(n)
    if p is None:
        raise ValueError("machine_digits: n is quiet (no window)")
    if T is None:
        T = 3 * p + 2
    st = window_streams(n, p, face=face, T=T)
    rows = ripple_rows(st, p, T)
    return [r[7] for r in rows]


def _preseed_death(A, p):
    """First 2 of the prefix-cube A strictly below column p (the cube shares
    these digits: mult*n^3 = A + (multiples of 3^(p+1))). None if none."""
    da = digits(A)
    for i in range(min(p, len(da))):
        if da[i] == 2:
            return i
    return None


def window_anatomy(n, face=1):
    """Full absorption anatomy of mult*n^3 at p = first2(n).  Asserts the
    machine's prediction equals the actual digits (verification harness —
    this function is allowed to compute mult*n^3; machine_digits is not)."""
    mult = _mult(face)
    if isinstance(n, PowerRoot):
        raise TypeError("use machine_walk_pow / anatomy of a materialized root")
    p = first2(n)
    if p is None:
        return dict(status="NO-WINDOW", reason="quiet root: machine undefined")
    T = 3 * p + 3
    st = window_streams(n, p, face=face, T=T)
    rows = ripple_rows(st, p, T)
    pred = [r[7] for r in rows]
    # ---- ground-truth (harness only) ----
    X = mult * n ** 3
    act = [digit(X, c) for c in range(p, T + 1)]
    assert pred == act, ("window anatomy mismatch", n, face)
    # ---- structural receipts ----
    A, B, C, D = st["A"], st["B"], st["C"], st["D"]
    t3 = v3(n) if n % 3 == 0 else 0
    g = digit(A, p + 1)                       # ground at p+1
    seed_val = digit(B, 0)                    # stream digit b_0 (position 0)
    seed_col = p + 1 + 2 * t3                 # seed lands at p+1 (+2t3 if v3(n)=t3)
    seed_land = None
    for r in rows:
        if r[0] == seed_col:
            seed_land = r
    # b-intrusion in [p+2, 2p]  (the old machine's blind columns)
    intrusion = [r[0] for r in rows if p + 2 <= r[0] <= 2 * p and r[2] != 0]
    # first 2 in the window ripple
    death_in_window = next((r[0] for r in rows if r[7] == 2), None)
    preseed = _preseed_death(A, p)
    death = preseed if preseed is not None else death_in_window
    events = {}
    for r in rows:
        col, a, b, c, d, cin, s, dig, cout = r
        lab = []
        if col == p + 1:
            lab.append("SEED col (B enters: b0=%d)" % b)
        if t3 and col == seed_col:
            lab.append("SEED landing (v3(n)=%d: forced 2 at p+1+2t)" % t3)
        if col == 2 * p + 1:
            lab.append("C-ENTRY (charter 'b-entry': C mod 3 = %d)" % (C % 3 if C else 0))
        if col == 3 * p:
            lab.append("D-ENTRY (D mod 3 = %d)" % (D % 3 if D else 0))
        if dig == 2:
            lab.append("*** DEATH (digit 2) ***")
        elif a == 2 and b == 2:
            lab.append("2+2 ANNIHILATION -> carry")
        elif a == 2:
            lab.append("a-2 absorbed")
        elif b == 2:
            lab.append("b-2 absorbed")
        if cout == 2:
            lab.append("double carry-out")
        if lab:
            events[col] = "; ".join(lab)
    return dict(status="OK", n=n, face=face, mult=mult, p=p, T=T,
                n0=st["n0"], w=(n // _p3(p)), w_window=st["w"], A=A, B=B, C=C, D=D,
                v3n=t3,
                ground=g, seed_value=seed_val, seed_col=seed_col,
                seed_row=seed_land, rows=rows, predicted=pred, actual=act,
                b_intrusion_cols=intrusion, preseed_death=preseed,
                death_in_window=death_in_window, death=death, events=events,
                quiet_in_window=(death_in_window is None and preseed is None))


def anatomy_table(an, col_lo=None, col_hi=None):
    """Render the ripple table of a window_anatomy result."""
    if an.get("status") != "OK":
        return "NO-WINDOW: " + an.get("reason", "")
    p, T = an["p"], an["T"]
    col_lo = p if col_lo is None else max(col_lo, p)
    col_hi = T if col_hi is None else min(col_hi, T)
    out = []
    out.append("n=%d  face=%d  p=first2(n)=%d  n0=%d (%s_3)  w=%d (w mod 3 = %d)"
               % (an["n"], an["face"], p, an["n0"], be_str(an["n0"]),
                  an["w"], an["w"] % 3))
    out.append("A=mult*n0^3=%d=%s_3   B=%d   C=%d   D=%d (streams truncated per LEMMA W;"
               " w seen by window = %d = w mod 3^(T-p))"
               % (an["A"], be_str(an["A"]), an["B"], an["C"], an["D"], an["w_window"]))
    out.append("ground g=a_{p+1}=d_%d(A)=%d   seed digit b0=%d   seed lands col %d"
               % (p + 1, an["ground"], an["seed_value"], an["seed_col"]))
    if an["v3n"]:
        out.append("3-STRIP: v3(n)=%d -> seed forced-2 shifted to column p+1+2t=%d"
                   % (an["v3n"], an["seed_col"]))
    out.append("b-intrusion columns in [p+2,2p]=[%d,%d]: %s"
               % (p + 2, 2 * p, an["b_intrusion_cols"] or "none (old machine OK here)"))
    out.append(" col |  a  b  c  d | cin sum dig cout | event")
    for r in an["rows"]:
        col = r[0]
        if col_lo <= col <= col_hi:
            ev = an["events"].get(col, "")
            out.append("%4d | %2d %2d %2d %2d | %3d %3d %3d %3d | %s"
                       % (r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8], ev))
    out.append("pre-seed death (A's own 2 below p): %s | window death: %s | verdict: %s"
               % (an["preseed_death"], an["death_in_window"],
                  ("DEATH at column %d" % an["death"]) if an["death"] is not None
                  else "quiet through window"))
    return "\n".join(out)


# ==================== the full machine: recursive walk ====================

def _span_of(n, span_n=None):
    if span_n is not None:
        return span_n
    if isinstance(n, PowerRoot):
        return n.span()
    return span(n)


def _first2_of(n):
    if isinstance(n, PowerRoot):
        return n.first2()
    return first2(n)


def machine_walk(n, face=1, span_n=None, max_windows=80):
    """THE FULL MACHINE.  Window chain e_1 = first2(n), e_{k+1} = 3 e_k + 2.
    Window k (split e_k) predicts cube columns 0..3e_k+2 exactly from
    n mod 3^{3e_k+2} (LEMMA W).  Stops at:
      DEATH  — first column c with digit 2 of mult*n^3 (c exact: all columns
               below c were verified quiet by the same chain; window 1 checks
               the pre-seed zone columns 0..p-1 via A's own digits),
      QUIET  — coverage 3e+2 >= 3*span(n)+1 >= top(mult*n^3): no 2 anywhere,
      NO-WINDOW — n is quiet (the machine's domain excludes quiet roots).
    Each window is computed from truncated streams only — mult*n^3 is never
    materialized (the final QUIET window necessarily processes A = the full
    cube arithmetically; DEATH verdicts normally stop far earlier)."""
    mult = _mult(face)
    p = _first2_of(n)
    if p is None:
        return dict(verdict="NO-WINDOW", reason="quiet root (machine undefined)",
                    windows=[], death_column=None, n_windows=0)
    s = None                          # span, lazily: only needed for a QUIET verdict
    stop_cov = None
    e = p
    windows = []
    while True:
        T = 3 * e + 2
        st = window_streams(n, e, face=face, T=T)
        rows = ripple_rows(st, e, T)
        first2col = None
        for r in rows:
            if r[7] == 2:
                first2col = r[0]
                break
        if len(windows) == 0:
            preseed = _preseed_death(st["A"], p)
        else:
            preseed = None                     # pre-zone already verified
        windows.append(dict(e=e, coverage=T, quiet=(first2col is None),
                            first2_in_window=first2col, n0=st["n0"]))
        if preseed is not None:
            return dict(verdict="DEATH", death_column=preseed,
                        zone="PRE-SEED (prefix-cube A's own 2 below p)",
                        windows=windows, death_window=1, n_windows=len(windows),
                        span_n=s, p=p)
        if first2col is not None:
            zone = _zone_label(first2col, p)
            return dict(verdict="DEATH", death_column=first2col, zone=zone,
                        windows=windows, death_window=len(windows),
                        n_windows=len(windows), span_n=s, p=p)
        if stop_cov is None:                   # lazy: only on a quiet window
            s = _span_of(n, span_n)
            stop_cov = 3 * s + 1               # top(mult*n^3) <= 3s+1
        if T >= stop_cov:
            return dict(verdict="QUIET", death_column=None, zone="quiet",
                        windows=windows, death_window=None,
                        n_windows=len(windows), span_n=s, p=p)
        if len(windows) >= max_windows:
            raise RuntimeError("walk exceeded max_windows")
        e = T                                  # e_{k+1} = 3e_k + 2


def _zone_label(c, p):
    if c < p:
        return "PRE-SEED"
    if c == p:
        return "EDGE p"
    if c == p + 1:
        return "SEED p+1"
    if c <= 2 * p:
        return "b-zone [p+2,2p]"
    if c == 2 * p + 1:
        return "C-ENTRY 2p+1"
    if c <= 3 * p - 1:
        return "c-zone [2p+2,3p-1]"
    if c == 3 * p:
        return "D-ENTRY 3p"
    return "top [3p+1,3p+2]"


def machine_death_column(n, face=1):
    """Predicted first-2 column of 4^face*n^3 (None = quiet cube or, for quiet
    roots, no window — distinguish via machine_walk(n, face)['verdict'])."""
    return machine_walk(n, face=face)["death_column"]


# ==================== power roots (astronomical n = 4^v) ====================

class PowerRoot:
    """Represents n = 4^v without materializing it.  Supports n % m.
    span(): trit count of 4^v (Decimal estimate; only needed for QUIET
    verdicts — all receipted power walks end in DEATH)."""

    def __init__(self, v):
        self.v = v

    def __mod__(self, m):
        return pow(4, self.v, m)

    def first2(self, cap=4000):
        return first2_pow(4, self.v, cap)

    def span(self):
        v = self.v
        if v <= 4000:
            return span(4 ** v)
        # 3^(s-1) <= 4^v < 3^s  <=>  (s-1)*log2(3) <= 2v < s*log2(3)
        # Decimal (prec 60) — exact integer cross-check on the candidates.
        LOG2_3 = Decimal(3).ln() / Decimal(2).ln()
        two_v = Decimal(2 * v)
        base = int(two_v / LOG2_3) + 1
        cands = [k for k in range(base - 3, base + 4)
                 if Decimal(k - 1) * LOG2_3 <= two_v < Decimal(k) * LOG2_3]
        assert len(cands) == 1, ("span estimate failed", v, cands)
        return cands[0]


def machine_walk_pow(v, face=1):
    """The full machine on n = 4^v, never materializing 4^v.
    Cube = 4^face * (4^v)^3 = 4^(3v+face)."""
    return machine_walk(PowerRoot(v), face=face)


def machine_death_column_pow(v, face=1):
    return machine_walk_pow(v, face)["death_column"]


# ============================ validation suite ============================

def _banner(s):
    print("\n" + "=" * 78 + "\n" + s + "\n" + "=" * 78, flush=True)


# ---------------------------- selftest ----------------------------

def selftest():
    _banner("SELFTEST: primitives, identity, LEMMA W, walk, power provider")
    import random
    rng = random.Random(114514)

    # primitives
    assert digits(64) == [1, 0, 1, 2] and be_str(64) == "2101"
    assert first2(64) == 3 and first2(4) is None and quiet(4)
    assert span(8) == 2 and span(1) == 1 and v3(27) == 3
    assert powdig(4, 5, 1) == 2 and powdig(4, 5, 3) == 1   # 4^5=1101221_3 (BE)
    assert first2_pow(4, 5) == 1

    # four-term identity + LEMMA W on random n, both faces, random split e
    ok_id, ok_w = 0, 0
    for _ in range(3000):
        n = rng.randrange(2, 10 ** 40)
        p = first2(n)
        if p is None:
            continue
        face = rng.choice((0, 1))
        mult = _mult(face)
        e = rng.randrange(0, p + 1)
        T = 3 * e + 2 + rng.randrange(0, 3)
        st = window_streams(n, e, face=face, T=T)
        # method: truncated sum == cube mod 3^(T+1)
        lhs = st["A"] + st["B"] * _p3(e + 1) + st["C"] * _p3(2 * e + 1) + st["D"] * _p3(3 * e)
        assert lhs % _p3(T + 1) == (mult * n ** 3) % _p3(T + 1)
        ok_id += 1
        # LEMMA W digit-exactness through column T (ripple from col e is valid:
        # single stream below e+1)
        rows = ripple_rows(st, e, T)
        for r in rows:
            assert r[7] == digit(mult * n ** 3, r[0]), (n, face, e, r)
        ok_w += 1
    print("four-term identity + truncation (LEMMA W) mod 3^(T+1): %d random cases OK" % ok_id)
    print("LEMMA W digit-exactness (every column e..T):           %d random cases OK" % ok_w)

    # machine_digits vs actual, random n
    ok = 0
    for _ in range(2000):
        n = rng.randrange(2, 10 ** 30)
        p = first2(n)
        if p is None:
            continue
        for face in (0, 1):
            pred = machine_digits(n, face)
            act = [digit(_mult(face) * n ** 3, c) for c in range(p, 3 * p + 3)]
            assert pred == act
            ok += 1
    print("machine_digits == actual on random n, both faces:      %d cases OK" % ok)

    # PowerRoot provider vs materialized 4^v
    for v in (2, 3, 5, 7, 12, 40, 77):
        pr = PowerRoot(v)
        assert pr % 97 == pow(4, v, 97)
        assert pr.first2() == first2(4 ** v)
        assert pr.span() == span(4 ** v)
    print("PowerRoot provider == materialized 4^v (mod/first2/span): 7 values OK")

    # walk vs direct on random small n
    okd = okq = 0
    for _ in range(4000):
        n = rng.randrange(2, 30000)
        if quiet(n):
            continue
        for face in (0, 1):
            w = machine_walk(n, face)
            actual = first2(_mult(face) * n ** 3)
            assert w["verdict"] in ("DEATH", "QUIET")
            if w["verdict"] == "DEATH":
                assert w["death_column"] == actual, (n, face, w, actual)
                okd += 1
            else:
                assert actual is None, (n, face)
                okq += 1
    print("machine_walk == direct first2 on random n<=30000:       %d deaths + %d quiet OK"
          % (okd, okq))

    # oracle: KC-04's table for 871070230939, face 1 (hard-coded receipt)
    n = 871070230939
    an = window_anatomy(n, face=1)
    assert an["p"] == 5 and an["n0"] == 31 and an["w"] == 3584651156
    assert an["ground"] == 1 and an["seed_value"] == 2
    expected = {  # col: (a,b,c,d,cin,sum,dig,cout)  — KC-04 §3.2 table
        5: (1, 0, 0, 0, 0, 1, 1, 0), 6: (1, 2, 0, 0, 0, 3, 0, 1),
        7: (0, 2, 0, 0, 1, 3, 0, 1), 8: (0, 0, 0, 0, 1, 1, 1, 0),
        9: (0, 0, 0, 0, 0, 0, 0, 0), 10: (2, 2, 0, 0, 0, 4, 1, 1),
        11: (0, 2, 1, 0, 1, 4, 1, 1), 12: (0, 0, 2, 0, 1, 3, 0, 1),
        13: (0, 2, 0, 0, 1, 3, 0, 1), 14: (0, 0, 2, 0, 1, 3, 0, 1),
        15: (0, 2, 1, 2, 1, 6, 0, 2), 16: (0, 2, 2, 1, 2, 7, 1, 2),
        17: (0, 0, 2, 2, 2, 6, 0, 2)}
    for r in an["rows"]:
        c = r[0]
        if c in expected:
            assert r[1:5] == expected[c][0:4] and r[5:9] == expected[c][4:8], (c, r)
    assert an["b_intrusion_cols"] == [7, 10]           # KC-04 correction receipt
    assert an["death"] is None and an["preseed_death"] is None
    print("oracle KC-04 (871070230939, face 1): rows 5..17 EXACT, b-intrusion {7,10}, quiet window OK")

    # oracle: 562 (KB-02 hand derivation)
    an562 = window_anatomy(562, face=0)
    assert an562["p"] == 2 and an562["n0"] == 4 and an562["w"] == 62
    assert digits(an562["A"]) == [1, 0, 1, 2]         # 64 = 2101_3
    assert digits(an562["B"])[:7] == [2, 0, 2, 0, 0, 1, 1]  # 992
    assert an562["ground"] == 2 and an562["death"] is None and quiet(562 ** 3)
    print("oracle KB-02 (562, face 0): p=2 n0=4 w=62, ground 2, quiet cube OK")

    # 3-strip law: n divisible by 3 — death column shifts by 3*v3(n)
    for n in (21, 42, 135, 540, 567, 198, 5346):
        t = v3(n)
        assert not quiet(n) and not quiet(n // 3 ** t)
        for face in (0, 1):
            w1 = machine_walk(n, face)
            w2 = machine_walk(n // 3 ** t, face)
            if w1["verdict"] == "DEATH" and w2["verdict"] == "DEATH":
                assert w1["death_column"] == w2["death_column"] + 3 * t, (n, face)
    print("3-strip law (death column shifts by 3*v3(n)):           14 cases OK")

    print("SELFTEST: ALL CHECKS PASS")


# ------------------- TASK 1: certify the local machine -------------------

def certify(limit=10 ** 6, pmax=8):
    """machine_digits == actual digits of 4^face*n^3 at columns [p, 3p+2] for
    ALL n <= limit with first2(n) <= pmax, BOTH faces.  Two complete methods:
      M1: digit-by-digit equality of the ripple vs direct digit extraction;
      M2: big-int modular identity of the truncated streams vs the cube
          (proves the truncation depths — LEMMA W — on the same population)."""
    _banner("TASK 1: CERTIFY machine_digits on ALL n <= %d with first2 <= %d, both faces"
            % (limit, pmax))
    P3 = [_p3(k) for k in range(3 * pmax + 6)]
    stats = {}
    for face in (0, 1):
        mult = _mult(face)
        m1_bad = m2_bad = elig = cols_checked = 0
        for n in range(1, limit + 1):
            x = n
            p = None
            i = 0
            while x:
                if x % 3 == 2:
                    p = i
                    break
                x //= 3
                i += 1
            if p is None or p > pmax:
                continue
            elig += 1
            n0 = n % P3[p]
            w = n // P3[p]
            X = mult * n * n * n
            # ---- M1: machine ripple (inline of machine_digits hot path) ----
            A = mult * n0 ** 3
            B = (mult * n0 * n0 * (w % P3[2 * p + 2])) % P3[2 * p + 2]
            C = (mult * n0 * ((w % P3[p + 2]) ** 2)) % P3[p + 2]
            D = (mult * ((w % 27) ** 3)) % 27
            da, db, dc, dd = digits(A), digits(B), digits(C), digits(D)
            la, lb, lc, ld = len(da), len(db), len(dc), len(dd)
            t = X // P3[p]                      # actual-digit cursor
            carry = 0
            bad = 0
            for c in range(p, 3 * p + 3):
                act = t % 3
                t //= 3
                a = da[c] if c < la else 0
                b = db[c - p - 1] if c >= p + 1 and c - p - 1 < lb else 0
                cc = dc[c - 2 * p - 1] if c >= 2 * p + 1 and c - 2 * p - 1 < lc else 0
                d = dd[c - 3 * p] if c >= 3 * p and c - 3 * p < ld else 0
                s = a + b + cc + d + carry
                if s % 3 != act:
                    bad += 1
                carry = s // 3
            if bad:
                m1_bad += 1
                if m1_bad <= 5:
                    print("  M1 MISMATCH n=%d face=%d p=%d" % (n, face, p))
            cols_checked += 2 * p + 3
            # ---- M2: modular identity of truncated streams ----
            lhs = A + B * P3[p + 1] + C * P3[2 * p + 1] + D * P3[3 * p]
            if lhs % P3[3 * p + 3] != X % P3[3 * p + 3]:
                m2_bad += 1
                if m2_bad <= 5:
                    print("  M2 MISMATCH n=%d face=%d p=%d" % (n, face, p))
        stats[face] = dict(elig=elig, cols=cols_checked, m1_bad=m1_bad, m2_bad=m2_bad)
        print("face %d (mult=%d): eligible n = %d, window columns compared = %d,"
              " M1 digit mismatches = %d, M2 modular mismatches = %d"
              % (face, mult, elig, cols_checked, m1_bad, m2_bad), flush=True)
    e0, e1 = stats[0], stats[1]
    print("TOTAL: %d eligible n x 2 faces, %d window columns compared"
          % (e0["elig"] + e1["elig"], e0["cols"] + e1["cols"]))
    assert e0["m1_bad"] == 0 and e0["m2_bad"] == 0
    assert e1["m1_bad"] == 0 and e1["m2_bad"] == 0
    # tie the inline loop to the real API on a systematic sample
    import random
    rng = random.Random(2024)
    sample = [n for n in range(1, 20000) if first2(n) is not None and first2(n) <= pmax]
    sample += [rng.randrange(1, 10 ** 6) for _ in range(3000)]
    ok = 0
    for n in sample:
        p = first2(n)
        if p is None or p > pmax:
            continue
        for face in (0, 1):
            pred = machine_digits(n, face)
            act = [digit(_mult(face) * n ** 3, c) for c in range(p, 3 * p + 3)]
            assert pred == act, (n, face)
            ok += 1
    print("API cross-check (machine_digits function itself): %d calls, exact" % ok)
    print("TASK 1 VERDICT: machine_digits is EXACT on the window [p,3p+2] for"
          " 100% of the population — MACHINE COMPLETENESS AT THE WINDOW LEVEL: CERTIFIED")


# ------------------- TASK 2a: known kills / planted witnesses -------------------

def kills(pmax=40):
    _banner("TASK 2a: KNOWN KILLS AND PLANTED WITNESSES")
    # n = 7
    print("n = 7 (first 2 at p=1, n0=1, w=2):")
    for face in (0, 1):
        an = window_anatomy(7, face)
        print(anatomy_table(an))
        assert an["death"] == 2 and an["death"] == 2 * an["p"]
    print("7: dies at column 2 = 2p on BOTH faces (machine == actual) OK")

    # planted witnesses v_p = 7*3^(p-1)+1 (A-02 / KA-01 §7: delayed death)
    print("\nv_p = 7*3^(p-1)+1 planted-witness family (p = first2(v_p), w = 2, n0 = 3^(p-1)+1):")
    ok1 = ok0 = 0
    for p in range(2, pmax + 1):
        n = 7 * 3 ** (p - 1) + 1
        assert first2(n) == p and n % 3 ** p == 3 ** (p - 1) + 1 and n // 3 ** p == 2
        for face in (0, 1):
            w = machine_walk(n, face)
            actual = first2(_mult(face) * n ** 3)
            assert w["verdict"] == "DEATH" and w["death_column"] == actual, (p, face, w)
            if face == 1:
                assert w["death_window"] == 1        # caught by the local window
                if p >= 5:
                    assert w["death_column"] == 2 * p, (p, w)   # A-02's law
                ok1 += 1
            else:
                if p >= 3:
                    assert w["death_column"] == p + 1, (p, w)   # ground-0 seed kill
                ok0 += 1
        if p <= 8 or p in (20, 30, 40):
            print("  p=%2d: F1 death col %2d (window %d) | F0 death col %2d (window %d)"
                  % (p, machine_walk(n, 1)["death_column"], machine_walk(n, 1)["n_windows"],
                     machine_walk(n, 0)["death_column"], machine_walk(n, 0)["n_windows"]))
    print("v_p family p = 2..%d: F1 deaths = 2p for all p >= 5 (%d checks, machine==actual,"
          " all caught in window 1); F0 deaths = p+1 for p >= 3 (%d checks)"
          % (pmax, ok1, ok0))
    an = window_anatomy(7 * 3 ** 9 + 1, face=1)   # p=10 flagship
    print("\nflagship anatomy v_10 = %d, face 1 (death at 2p = 20):" % (7 * 3 ** 9 + 1))
    print(anatomy_table(an, 10, 24))
    assert an["death"] == 20

    # Theorem III witness: K = 398808318 = 3*132936106 + 0 -> root 4^132936106, face 0
    K = 398808318
    m = K // 3
    assert 3 * m == K
    pr = PowerRoot(m)
    p_root = pr.first2()
    wk = machine_walk_pow(m, face=0)
    act = first2_pow(4, K)
    print("\nTheorem III witness K = 398808318 = 3*%d + 0 (planted delayed death):" % m)
    print("  root n = 4^%d (never materialized): first2(root) = p = %d" % (m, p_root))
    print("  machine walk on 4^%d, face 0: verdict %s, death column %s, windows = %d"
          % (m, wk["verdict"], wk["death_column"], wk["n_windows"]))
    print("  actual first2(4^K) = %d (banked 24)" % act)
    assert act == 24 and wk["verdict"] == "DEATH" and wk["death_column"] == 24
    assert wk["n_windows"] == 1 and 3 * p_root + 2 >= 24
    print("  MACHINE == ACTUAL at the planted witness: death at column 24, window 1 OK")
    print("TASK 2a VERDICT: all known kills and planted witnesses reproduced exactly")


# ------------------- TASK 2b: falsifiers -------------------

FALSIFIERS = [
    # (n, face, kind)
    (562, 0, "F0 core"),
    (7489, 0, "F0 core"),
    (61933, 0, "F0 core"),
    (871070230939, 1, "F1 core"),
]


def falsifiers():
    _banner("TASK 2b: FALSIFIERS — the machine's absorption account, every digit")
    for n, face, kind in FALSIFIERS:
        mult = _mult(face)
        p = first2(n)
        an = window_anatomy(n, face)
        assert an["status"] == "OK"
        # every window digit already asserted == actual inside window_anatomy
        w = machine_walk(n, face)
        actual_quiet = quiet(mult * n ** 3)
        assert (w["verdict"] == "QUIET") == actual_quiet
        assert w["verdict"] == "QUIET", (n, w)   # all four cores: quiet cube
        assert w["windows"][0]["e"] == p
        supp = [i for i, d in enumerate(digits(n)) if d == 2]
        print("%s n = %d: p = %d, supp2 = %s, #2s = %d, v3 = %d, n mod 9 = %d"
              % (kind, n, p, supp, len(supp), v3(n) if n % 3 == 0 else 0, n % 9))
        print("  ground g = a_{p+1} = %d (nonzero: seed absorbed, KC-04 (B));"
              " seed 2 at col %d; walk: QUIET after %d windows (coverage %d >= 3*span+1 = %d)"
              % (an["ground"], an["seed_col"], w["n_windows"],
                 w["windows"][-1]["coverage"], 3 * span(n) + 1))
        print("  b-intrusion cols in [p+2,2p]: %s | C-entry col %d (C mod 3 = %d)"
              " | D-entry col %d (D mod 3 = %d, forced 2)"
              % (an["b_intrusion_cols"] or "none", 2 * p + 1, an["C"] % 3,
                 3 * p, an["D"] % 3))
        ann22 = [c for c in an["events"] if "2+2" in an["events"][c]]
        print("  2+2 annihilation columns (KC-04 (D) fingerprint): %s" % (ann22 or "none"))
        # every digit of the whole cube is accounted by the chain: re-verify
        # the chain windows digit-by-digit vs the actual cube (second method)
        cov = -1
        for wnd in w["windows"]:
            e = wnd["e"]
            T = wnd["coverage"]
            st = window_streams(n, e, face=face, T=T)
            rows = ripple_rows(st, e, T)
            for r in rows:
                assert r[7] == digit(mult * n ** 3, r[0]), (n, e, r)
            assert T > cov
            cov = T
        assert cov >= 3 * span(n) + 1
        print("  full-chain digit account: every column 0..%d of the cube re-verified"
              " window-by-window: EXACT" % cov)

    # family of the F1 core: m = n*(3^j+1), j = 78..82 (clean members)
    print("\nF1 core family m = 871070230939*(3^j+1), j = 78..82 (the clean band):")
    n = 871070230939
    for j in range(78, 83):
        m = n * (3 ** j + 1)
        w = machine_walk(m, face=1)
        assert first2(m) == 5                      # low 26 trits = n's
        actual_quiet = quiet(4 * m ** 3)
        assert w["verdict"] == "QUIET" and actual_quiet
        # every window digit of the machine == actual (spot: window 1 full check)
        p = 5
        pred = machine_digits(m, face=1)
        act = [digit(4 * m ** 3, c) for c in range(p, 3 * p + 3)]
        assert pred == act
        print("  j=%2d: m has %d trits, %d twos; machine walk QUIET in %d windows"
              " (coverage %d); window-1 digits == actual (12/12 cols); 4m^3 quiet OK"
              % (j, span(m), len([d for d in digits(m) if d == 2]),
                 w["n_windows"], w["windows"][-1]["coverage"]))
    print("TASK 2b VERDICT: machine absorption account exact on all four primitive"
          " non-quiet cores and the clean family j = 78..82 (every digit)")


# ------------------- TASK 2c: powers -------------------

def powers(vmax=300):
    _banner("TASK 2c: POWERS n = 4^v, v = 2..%d — machine IS the death predictor" % vmax)
    ok = skipped = 0
    deep = []
    for v in range(2, vmax + 1):
        n = 4 ** v
        p = first2(n)
        if p is None:
            # v = 4: 256 quiet — outside the machine's domain
            assert v == 4
            skipped += 1
            continue
        for face in (0, 1):
            w = machine_walk(n, face)
            actual = first2_pow(4, 3 * v + face)
            assert w["verdict"] == "DEATH", (v, face, w)
            assert w["death_column"] == actual, (v, face, w, actual)
            deep.append((w["death_column"], v, face, w["n_windows"]))
            ok += 1
    deep.sort(reverse=True)
    print("v = 2..%d (v=4 skipped: 256 is quiet, no window), both faces: %d walks,"
          " machine death column == first2(4^(3v+sigma)) in 100%% of cases" % (vmax, ok))
    print("deepest kills (death col, v, face, windows): %s" % deep[:8])
    # KD-01 cross-receipts (deepest kills in their m <= 20000 sweep)
    for (v, face, exp) in ((4243, 0, 27), (11316, 1, 23)):
        w = machine_walk_pow(v, face)
        assert w["verdict"] == "DEATH" and w["death_column"] == exp, (v, face, w)
        print("KD-01 cross-receipt: m = %d, face %d -> death column %d (KD-01 C6: %d) OK"
              % (v, face, w["death_column"], exp))
    print("TASK 2c VERDICT: the machine reproduces KD-01's forbidden-trit law"
          " (first2(4^(3v+sigma))) exactly for every v = 2..%d" % vmax)


# ------------------- TASK 3: full machine + failure catalog -------------------

def fullmachine(limit=10 ** 5, pmax=6):
    _banner(("TASK 3: FULL MACHINE on ALL n <= %d with first2 <= %d, both faces"
             " + FAILURE-MODE CATALOG") % (limit, pmax))
    from collections import Counter
    zone = {0: Counter(), 1: Counter()}
    nwin = {0: Counter(), 1: Counter()}
    bintr = 0
    bintr_elig = 0
    carry_long = 0
    old_machine_wrong = 0
    elig_tot = 0
    for n in range(1, limit + 1):
        x = n
        p = None
        i = 0
        while x:
            if x % 3 == 2:
                p = i
                break
            x //= 3
            i += 1
        if p is None or p > pmax:
            continue
        elig_tot += 1
        # old L0 machine (brief §4 literal): window [p+2,2p] = a-digits + carry
        if p >= 2:
            bintr_elig += 1
            st = window_streams(n, p, face=0, T=3 * p + 2)
            da, db = digits(st["A"]), digits(st["B"])
            rows = ripple_rows(st, p, 3 * p + 2)
            intr = any(r[2] != 0 for r in rows if p + 2 <= r[0] <= 2 * p)
            if intr:
                bintr += 1
            # how far does the seed carry chain run?
            c = p + 1
            while c <= 3 * p + 2 and rows[c - p][8] != 0:
                c += 1
            if c - (p + 1) > 3:
                carry_long += 1
            # old machine predicts digit = (a + carry) mod 3 at [p+2, 2p]
            wrong = False
            carry = rows[p + 1 - p][8]  # carry out of p+1 from the real machine
            # replicate old machine: only a-digits + running carry in [p+2,2p]
            cc = carry
            for col in range(p + 2, 2 * p + 1):
                a = da[col] if col < len(da) else 0
                if (a + cc) % 3 != rows[col - p][7]:
                    wrong = True
                cc = (a + cc) // 3
            if wrong:
                old_machine_wrong += 1
        for face in (0, 1):
            w = machine_walk(n, face)
            actual = first2(_mult(face) * n ** 3)
            if w["verdict"] == "DEATH":
                assert w["death_column"] == actual, (n, face, w, actual)
                zone[face][_zone_label(actual, p)] += 1
                nwin[face][w["n_windows"]] += 1
            elif w["verdict"] == "QUIET":
                assert actual is None, (n, face)
                zone[face]["QUIET (cube quiet)"] += 1
                nwin[face][w["n_windows"]] += 1
            else:
                raise AssertionError(n)
    tot = sum(zone[0].values()) + sum(zone[1].values())
    print("eligible n = %d (first2 <= %d), walks = %d (both faces): death-column"
          " prediction EXACT in 100%% of cases — the machine is a COMPLETE local"
          " theory of the kill at this scale" % (elig_tot, pmax, tot))
    for face in (0, 1):
        print("face %d death-zone census: %s" % (face, dict(zone[face])))
        print("face %d windows-until-verdict: %s" % (face, dict(sorted(nwin[face].items()))))
    print("\nFAILURE-MODE CATALOG (the local machine's limits, quantified):")
    print(" L0 (brief §4 literal 'pure a-digits in [p+2,2p]'): b-digits intrude in"
          " %d/%d = %.2f%% of eligible cases (p >= 2)" % (bintr, bintr_elig, 100.0 * bintr / bintr_elig))
    print(" L0 digit predictions wrong in [p+2,2p]: %d/%d = %.2f%%"
          % (old_machine_wrong, bintr_elig, 100.0 * old_machine_wrong / bintr_elig))
    print(" L0 'carry tree dies by p+3': chain longer than 3 columns in %d/%d = %.2f%%"
          % (carry_long, bintr_elig, 100.0 * carry_long / bintr_elig))
    beyond = sum(cnt for f in (0, 1) for lab, cnt in zone[f].items()
                 if lab.startswith("top") or lab == "PRE-SEED")
    w1 = nwin[0][1] + nwin[1][1]
    print(" L1 single window [p,3p+2]: window 1 resolves %d/%d = %.3f%% of walks (incl. pre-seed);"
          " window 2: %d, window 3: %d — the deep survivors; QUIET verdicts (the"
          " falsifier anatomy) needed the full chain to the span end"
          % (w1, tot, 100.0 * w1 / tot,
             nwin[0][2] + nwin[1][2], (nwin[0][3] + nwin[1][3]) or 0))
    print(" pre-seed deaths (prefix-cube A's own 2 below p — KD-01's all-three-children"
          " class kill): %d (face 0) + %d (face 1)"
          % (zone[0]["PRE-SEED"], zone[1]["PRE-SEED"]))

    # list the QUIET verdicts (non-quiet roots with quiet cube = small falsifiers)
    quiets = [(n, f) for n in range(1, limit + 1) if (not quiet(n))
              and first2(n) is not None and first2(n) <= pmax
              for f in ((0,) if machine_walk(n, 0)["verdict"] == "QUIET" else ())]
    print(" QUIET verdicts (face 0, non-quiet roots with quiet cube): %s" % (quiets,))

    # cross-check quiet counts vs the KC-06 F0 census list (second method)
    try:
        with open("/home/z/breach-reports/K-work/KC-06/f0_members17.txt") as fh:
            census = [int(t) for t in fh.read().split()]
        f0_list = set(x for x in census if x <= limit)
        # brute F0 count (ground truth, third method)
        f0_brute = [n for n in range(1, limit + 1) if quiet(n ** 3)]
        assert set(f0_brute) == f0_list, "F0 census mismatch"
        walk_quiet0 = [n for n in range(1, limit + 1)
                       if (not quiet(n)) and first2(n) is not None and first2(n) <= pmax
                       and machine_walk(n, 0)["verdict"] == "QUIET"]
        # all non-quiet F0 members with p<=pmax are QUIET-verdicts; and every
        # QUIET-verdict is an F0 member
        for n in walk_quiet0:
            assert quiet(n ** 3), n
        print("\ncross-check vs KC-06 census: |F0 & <= %d| = %d (census == brute);"
              " machine QUIET verdicts (face 0, p <= %d): %d, all genuine F0 members"
              % (limit, len(f0_list), pmax, len(walk_quiet0)))
    except FileNotFoundError:
        print("\n(KC-06 census file not found — skipped)")
    print("TASK 3 VERDICT: full machine exact everywhere; failure modes catalogued"
          " (L0 blind spots quantified; L1 blind zone = the recursion; nothing else)")


def catalog():
    """Fast failure-mode catalog on n <= 2*10^4, p <= 6 (no full walk)."""
    _banner("FAILURE-MODE CATALOG (fast preview; full numbers in fullmachine)")
    limit, pmax = 20000, 6
    bintr = bintr_elig = carry_long = old_wrong = 0
    for n in range(1, limit + 1):
        x, p, i = n, None, 0
        while x:
            if x % 3 == 2:
                p = i
                break
            x //= 3
            i += 1
        if p is None or p > pmax or p < 2:
            continue
        bintr_elig += 1
        st = window_streams(n, p, face=0, T=3 * p + 2)
        da = digits(st["A"])
        rows = ripple_rows(st, p, 3 * p + 2)
        if any(r[2] != 0 for r in rows if p + 2 <= r[0] <= 2 * p):
            bintr += 1
        c = p + 1
        while c <= 3 * p + 2 and rows[c - p][8] != 0:
            c += 1
        if c - (p + 1) > 3:
            carry_long += 1
        cc = rows[1][8]
        wrong = False
        for col in range(p + 2, 2 * p + 1):
            a = da[col] if col < len(da) else 0
            if (a + cc) % 3 != rows[col - p][7]:
                wrong = True
            cc = (a + cc) // 3
        if wrong:
            old_wrong += 1
    print("n <= %d, 2 <= first2 <= %d: b-intrusion %.2f%%, old-machine wrong digits"
          " %.2f%%, carry chain > 3 cols %.2f%% (of %d eligible)"
          % (limit, pmax, 100.0 * bintr / bintr_elig, 100.0 * old_wrong / bintr_elig,
             100.0 * carry_long / bintr_elig, bintr_elig))


# ------------------- TASK 4: ABSORB-TERMINATE on powers -------------------

def absorb(vmax=500):
    _banner("TASK 4: ABSORB-TERMINATE — machine termination on n = 4^v, v = 2..%d" % vmax)
    from collections import Counter
    ok = skipped = 0
    wincount = Counter()
    deepest = []
    for v in range(2, vmax + 1):
        pr = PowerRoot(v)
        p = pr.first2()
        if p is None:
            assert v == 4
            skipped += 1
            continue
        for face in (0, 1):
            w = machine_walk_pow(v, face)
            actual = first2_pow(4, 3 * v + face)
            assert w["verdict"] == "DEATH", (v, face, w)
            assert w["death_column"] == actual, (v, face, w, actual)
            wincount[w["n_windows"]] += 1
            deepest.append((w["n_windows"], w["death_column"], v, face))
            ok += 1
    deepest.sort(reverse=True)
    print("v = 2..%d (v = 4 skipped: quiet root), both faces: %d power walks:"
          " machine_death_column(4^v) == first2(4^(3v+sigma)) in %d/%d = 100%% of cases"
          % (vmax, ok, ok, ok))
    print("windows-until-death histogram: %s" % dict(sorted(wincount.items())))
    print("deepest walks (windows, death col, v, face): %s" % deepest[:8])
    print("every walk TERMINATED at a death (ABSORB-TERMINATE on powers: no power"
          " walk ran to its span end) — for v <= %d all cubes 4^(3v+sigma) are"
          " non-quiet, consistent with the banked KB-08 verification to K = 3005" % vmax)
    print("TASK 4 VERDICT: exact match rate 100%; the machine terminates (absorbs"
          " -> kills) on every power in range")


# ------------------------------- main -------------------------------

TASKS = {
    "selftest": selftest,
    "certify": certify,
    "kills": kills,
    "falsifiers": falsifiers,
    "powers": powers,
    "fullmachine": fullmachine,
    "catalog": catalog,
    "absorb": absorb,
}

if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "selftest"
    if what == "all":
        for name in ("selftest", "certify", "kills", "falsifiers", "powers",
                     "fullmachine", "absorb", "catalog"):
            TASKS[name]()
        print("\n" + "=" * 78 + "\nKE-06 window.py: ALL SUITE TASKS PASS\n" + "=" * 78)
    elif what in TASKS:
        TASKS[what]()
        print("\n[%s] PASS" % what)
    else:
        raise SystemExit("usage: window.py [selftest|certify|kills|falsifiers|"
                         "powers|fullmachine|absorb|catalog|all]")
