"""A01 main sweep.  Exact big-int checks of:
  (A) Theorem I    : d_{n+i}(4^K) = L_i, 0<=i<=n-1          (n = s+1)
  (B) Theorem II   : d_{2n}(4^K) = (L_n + 2) mod 3
  (C) two-term zone: d_{n+i}(4^K) = digit_i(c + 3^n q),  n<=i<=2n-1,  q = c^2 * (2*4^a)^{-1}
  (D) cubic zone   : d_{n+i}(4^K) = digit_i(c + 3^n q + 3^(2n-1) r), 2n-1<=i<=3n-2,  r = c^3*(2*4^(2a))^{-1}
  (E) sharpness    : counts of cases where dropping the newest term changes the digit at the zone's first row
  (F) finite determination N(i,s)=i+1 : digits of c mod 3^(i+1) suffice; evidence that 3^i does not
  (G) cancellation criterion in the two-term zone
Usage: python3 -I sweep.py [JMAX]
"""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/A01')
from core import ustar_mod, digits_low, v3, H_series, H_direct

JMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
SMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 6
N = 48                                   # number of H-digits examined (i = 0..N-1)
U = ustar_mod(N + 12)
cnt = {k: 0 for k in ['cases', 'A', 'A_fail', 'B', 'B_fail', 'C', 'C_fail', 'D', 'D_fail',
                      'E_lin_fails_at_n', 'E_2term_fails_at_2n-1', 'E_3term_fails_at_3n-1',
                      'E_2term_ok_below_2n-1', 'E_2term_fail_below', 'E_3term_ok_below_3n-1', 'E_3term_fail_below',
                      'G_hit', 'G_cancelled', 'G_crit_true', 'G_mismatch', 'F_pairs', 'F_same_c_mod_3^i', 'F_differ']}
maxrun = {}          # s -> max number of consecutive cancelled hits in the two-term zone
runhist = {}
per_s_cases = {}
examples = {}
for s in range(1, SMAX + 1):
    n = s + 1
    for a in range(0, 12):
        if 4 ** a >= 3 ** n:
            break
        fa = pow(4, a, 3 ** (N + 12))
        inv2_4a = pow(2 * 4 ** a, -1, 3 ** N)
        inv2_16a = pow(2 * 16 ** a, -1, 3 ** N)
        for j in range(1, JMAX + 1):
            if j % 3 == 0:
                continue
            cnt['cases'] += 1
            per_s_cases[s] = per_s_cases.get(s, 0) + 1
            K = a + 3 ** s * j
            c = fa * j % (3 ** (N + 12)) * U % 3 ** (N + 12)
            L = digits_low(c, N)
            Hd = H_direct(a, s, j, N)            # digit i of Hd = d_{n+i}(4^K)
            D = digits_low(Hd, N)
            # (A)
            for i in range(0, n):
                cnt['A'] += 1
                if D[i] != L[i]:
                    cnt['A_fail'] += 1
            # (B)
            cnt['B'] += 1
            if D[n] != (L[n] + 2) % 3:
                cnt['B_fail'] += 1
            # (C) two-term
            H2 = digits_low((c + pow(3, n, 3 ** (N + 12)) * (c * c % 3 ** (N + 12)) % 3 ** (N + 12) * inv2_4a) % 3 ** (N + 12), N)
            for i in range(n, 2 * n - 1):
                cnt['C'] += 1
                if D[i] != H2[i]:
                    cnt['C_fail'] += 1
            # (E) sharpness: linear-only at i=n ; two-term-only at i=2n-1 ; three-term-only at i=3n-1
            if D[n] != L[n]:
                cnt['E_lin_fails_at_n'] += 1
            if D[2 * n - 1] != H2[2 * n - 1]:
                cnt['E_2term_fails_at_2n-1'] += 1
                if ('2term', s) not in examples:
                    examples[('2term', s)] = (a, j)
            # (D) cubic zone
            H3v = (c + pow(3, n, 3 ** (N + 12)) * (c * c % 3 ** (N + 12)) * inv2_4a
                   + pow(3, 2 * n - 1, 3 ** (N + 12)) * (c ** 3 % 3 ** (N + 12)) * inv2_16a) % 3 ** (N + 12)
            H3 = digits_low(H3v, N)
            for i in range(2 * n - 1, 3 * n - 1):
                cnt['D'] += 1
                if D[i] != H3[i]:
                    cnt['D_fail'] += 1
            if D[3 * n - 1] != H3[3 * n - 1]:
                cnt['E_3term_fails_at_3n-1'] += 1
                if ('3term', s) not in examples:
                    examples[('3term', s)] = (a, j)
            # below-zone consistency (formulas must be exact below their zone end)
            for i in range(n, 2 * n - 1):
                cnt['E_2term_ok_below_2n-1' if D[i] == H2[i] else 'E_2term_fail_below'] += 1
            for i in range(2 * n - 1, 3 * n - 2):
                cnt['E_3term_ok_below_3n-1' if D[i] == H3[i] else 'E_3term_fail_below'] += 1
            # (G) cancellation criterion in two-term zone: L_i=2 cancelled iff q_{i-n}+carry_i in {1,2}
            q = digits_low(c * c % 3 ** (N + 12) * inv2_4a % 3 ** N, N)
            carry = 0
            run = 0
            for i in range(n, 2 * n - 1):
                crit = (q[i - n] + carry) in (1, 2)
                if L[i] == 2:
                    cnt['G_hit'] += 1
                    cancelled = (D[i] != 2)
                    if cancelled:
                        cnt['G_cancelled'] += 1
                        run += 1
                        maxrun[s] = max(maxrun.get(s, 0), run)
                    else:
                        run = 0
                    if crit != cancelled:
                        cnt['G_mismatch'] += 1
                        if 'G' not in examples:
                            examples['G'] = (a, s, j, i, q[i - n], carry, D[i])
                else:
                    run = 0
                carry = 1 if (L[i] + q[i - n] + carry) >= 3 else 0
            runhist[run] = runhist.get(run, 0) + 1
# ---- cubic zone criterion (G3): digit_i = L_i + q_{i-n} + r_{i-(2n-1)} + carry_i ; cancelled iff (q+r+carry) % 3 != 0
cnt3={'hit':0,'cancelled':0,'mismatch':0,'checks':0}
maxrun3={}
for s in range(1, SMAX + 1):
    n=s+1
    for a in range(0,12):
        if 4**a>=3**n: break
        fa=pow(4,a,3**(N+12)); inv2_4a=pow(2*4**a,-1,3**N); inv2_16a=pow(2*16**a,-1,3**N)
        for j in range(1,JMAX+1):
            if j%3==0: continue
            c=fa*j%(3**(N+12))*U%(3**(N+12)); L=digits_low(c,N)
            D=digits_low(H_direct(a,s,j,N),N)
            q=digits_low(c*c%3**(N+12)*inv2_4a%3**N,N)
            r=digits_low(c**3%3**(N+12)*inv2_16a%3**N,N)
            carry=0; run=0
            for i in range(n,3*n-1):          # start at i=n so carries are right; only score i>=2n-1
                corr=q[i-n]+(r[i-(2*n-1)] if i>=2*n-1 else 0)
                if i>=2*n-1: cnt3['checks']+=1
                if i>=2*n-1 and L[i]==2:
                    cnt3['hit']+=1
                    cancelled=(D[i]!=2)
                    crit=((corr+carry)%3!=0)
                    cnt3['cancelled']+=cancelled
                    if crit!=cancelled:
                        cnt3['mismatch']+=1
                        if 'G3' not in examples: examples['G3']=(a,s,j,i,q[i-n],r[i-(2*n-1)],carry,D[i])
                    run = run+1 if cancelled else 0
                    maxrun3[s]=max(maxrun3.get(s,0),run)
                else:
                    run=0
                tot=L[i]+q[i-n]+r[i-(2*n-1)]+carry
                carry = tot//3
# ---- finite determination sharpness (F): for i=n (=2s+2 position... use i in two-term zone): two j with c ≡ mod 3^i but D[i] differ?
# collect by key (s,a,c mod 3^i)
F={'pairs':0,'diff':0}
for s in range(1,SMAX+1):
    n=s+1
    for a in range(0,12):
        if 4**a>=3**n: break
        fa=pow(4,a,3**(N+12))
        seen={}
        for j in range(1,JMAX+1):
            if j%3==0: continue
            c=fa*j%(3**(N+12))*U%(3**(N+12))
            i=n
            key=c%3**i
            Dn=digits_low(H_direct(a,s,j,i+2),i+2)[i]
            if key in seen:
                F['pairs']+=1
                if seen[key]!=Dn: F['diff']+=1
            else:
                seen[key]=Dn
print('G3 cubic zone: positions checked=%d hits=%d cancelled=%d criterion mismatches=%d ; max consecutive cancelled per s=%s'%(cnt3['checks'],cnt3['hit'],cnt3['cancelled'],cnt3['mismatch'],maxrun3))
print('F sharpness: pairs (s,a,j),(s,a,j\') with same c mod 3^n (n=s+1): %d ; with different d_{2n}(4^K): %d'%(F['pairs'],F['diff']))
print('range: s=1..%d, all a with 4^a<3^(s+1), 1<=j<=%d, 3∤j' % (SMAX, JMAX))
print('cases per s:', per_s_cases, ' total', cnt['cases'])
for k in ['A', 'B', 'C', 'D']:
    print('%s checks=%d failures=%d' % (k, cnt[k], cnt[k + '_fail']))
print('E: linear-only wrong at i=n: %d / %d' % (cnt['E_lin_fails_at_n'], cnt['cases']))
print('E: two-term wrong at i=2n-1: %d / %d   (cubic term is genuinely needed)' % (cnt['E_2term_fails_at_2n-1'], cnt['cases']))
print('E: three-term wrong at i=3n-1: %d / %d' % (cnt['E_3term_fails_at_3n-1'], cnt['cases']))
print('E: two-term below 2n-1 ok=%d fail=%d ; three-term below 3n-1 ok=%d fail=%d' % (
    cnt['E_2term_ok_below_2n-1'], cnt['E_2term_fail_below'], cnt['E_3term_ok_below_3n-1'], cnt['E_3term_fail_below']))
print('G: linear hits L_i=2 in two-term zone=%d, cancelled=%d, criterion mismatches=%d' % (cnt['G_hit'], cnt['G_cancelled'], cnt['G_mismatch']))
print('max consecutive cancelled hits in two-term zone, per s:', maxrun)
print('examples:', examples)
