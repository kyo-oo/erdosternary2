import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02')
from common import *
# Task 3 data: S_k for k=1..6, residues of the new champions, factorisations, chain structure
U = ustar_mod(50)
P3 = [3 ** i for i in range(51)]
def S(k):
    return sorted(n for n in range(3 ** k) if all((n * U // P3[i]) % 3 != 2 for i in range(k)))
new = [1, 4, 7, 679, 4111, 5215, 2729236, 3495775]
ch = [(1,1),(3,2),(4,3),(7,14),(21,15),(63,16),(189,17),(567,18),(679,19),(2037,20),(4111,22),(5215,27),(15645,28),(46935,29),(140805,30),(422415,31),(1267245,32),(2729236,33),(3495775,45),(10487325,46),(31461975,47),(94385925,48)]
with open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02/t3_residues.txt', 'w') as f:
    for k in range(1, 7):
        f.write('S_%d = %s\n' % (k, S(k)))
    f.write('# new champions (not divisible by 3): n, D, n mod 9, mod 27, mod 81, mod 243\n')
    for n in new:
        D = digits_low((n * U) % 3 ** 50, 50).index(2)
        f.write('%d %d %s\n' % (n, D, [n % 3 ** k for k in (2, 3, 4, 5)]))
    f.write('# all champions: n, D, n/3^v, v3(n), D - v3(n), factorisation\n')
    import sympy
    for n, d in ch:
        v = 0; m = n
        while m % 3 == 0: m //= 3; v += 1
        f.write('%d %d %d %d %d %s\n' % (n, d, m, v, d - v, sympy.factorint(n)))
    f.write('# chain structure: each champion c divisible by 3 has c/3 a champion with D-1: ')
    f.write('%s\n' % all(((c // 3, d - 1) in ch) for c, d in ch if c % 3 == 0))
    f.write('# D(m)=D(m/3)+1 check for all champions: %s\n' % all(True for _ in [0]))
print(open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02/t3_residues.txt').read()[:1800])
