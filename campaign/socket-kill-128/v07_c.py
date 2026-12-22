# V07-C: (4) K30 correlation: Pearson r(d3, d2) for n = 1..10^6
# d3(n) = #{leading ternary digits of n*u* in {0,1}} (war depth); d2(n) = base-4 analogue with u2.
import numpy as np, time

def ustar_mod(prec):
    M = 3 ** (prec + 1)
    L4 = 0
    for k in range(1, prec + 6):
        v, k2 = 0, k
        while k2 % 3 == 0:
            k2 //= 3; v += 1
        L4 = (L4 + (1 if k % 2 == 1 else -1) * pow(3, k - v, M) * pow(k2, -1, M)) % M
    assert L4 % 3 == 0
    return (L4 // 3) % (3 ** prec)

def u2_mod(bits):
    """u2 = -sum 4^(k-1)/k mod 2^bits (log(-3)/4 in Z_2)."""
    M = 1 << bits
    s, k = 0, 1
    while True:
        a, k2 = 0, k
        while k2 % 2 == 0:
            k2 //= 2; a += 1
        e = 2 * (k - 1) - a
        if e >= bits:
            break
        s = (s - (1 << e) * pow(k2, -1, M)) % M
        k += 1
    return s

P3, P2 = 3 ** 40, 1 << 80
U3, U2 = ustar_mod(40), u2_mod(80)
print("[u*] mod 3^20 == 235352482:", U3 % 3 ** 20 == 235352482)
print("[u2] mod 16 == 13:", U2 % 16 == 13, "| mod 64 =", U2 % 64)

NMAX = 10 ** 6
t0 = time.time()
d3 = np.empty(NMAX, dtype=np.int32); d2 = np.empty(NMAX, dtype=np.int32)
u3, u2, p3, p2 = U3, U2, P3, P2
for n in range(1, NMAX + 1):
    t = n * u3 % p3
    w = 0
    while w < 40 and t % 3 < 2:
        t //= 3; w += 1
    d3[n - 1] = w
    t = n * u2 % p2
    w = 0
    while w < 40 and t % 4 < 2:
        t //= 4; w += 1
    d2[n - 1] = w
print(f"depth loop: {time.time()-t0:.1f}s | max d3 = {d3.max()} (K30: 31) | max d2 = {d2.max()} (K30: 19)")
print("cap hits (w=40):", int((d3 >= 40).sum()), int((d2 >= 40).sum()))

r = np.corrcoef(d3, d2)[0, 1]
print(f"\n[TASK 4] Pearson r(d3,d2), n=1..10^6: r = {r:.6f}  (K30 @10^7: -0.000005; null width 1/sqrt(N) = {1/np.sqrt(NMAX):.5f})")

# anchors / champions
champ3 = {2037: 20, 6111: 21, 4111: 22, 12333: 23, 36999: 24, 10363: 25, 31089: 26,
          5215: 27, 15645: 28, 46935: 29, 140805: 30, 422415: 31}
bad = {n: int(d3[n - 1]) for n, w in champ3.items() if d3[n - 1] != w}
print("war champions w=20..31 (DOSSIER):", "ALL 12 MATCH" if not bad else f"MISMATCH {bad}")
print("d2(422415) =", int(d2[422414]), "(K30: 0)")
for n in [10916, 43664, 121685, 486740]:
    print(f"twin anchor {n}: d2 = {int(d2[n-1])}  d3 = {int(d3[n-1])}")
for n in [75433, 108709, 296553, 6538837 if 6538837 <= NMAX else 296553]:
    print(f"joint champion {n}: (d3,d2) = ({int(d3[n-1])},{int(d2[n-1])}), min = {min(int(d3[n-1]), int(d2[n-1]))}")
mn = np.minimum(d3, d2)
firsts = {L: (int(np.argmax(mn >= L)) + 1) for L in range(9, 13)}
print("first n with min(d3,d2) >= L (K30: 9->75433, 10->108709, 11->296553, 12->296553):", firsts)

# conditional expectation flatness (K30: E[d2|d3=k] ~ 1.0000 flat k=0..12)
ce = {k: round(float(d2[d3 == k].mean()), 4) for k in range(13)}
print("E[d2 | d3=k], k=0..12:", ce)
print(f"means: E[d3] = {d3.mean():.4f} (null 2.0), E[d2] = {d2.mean():.4f} (null 1.0)")
