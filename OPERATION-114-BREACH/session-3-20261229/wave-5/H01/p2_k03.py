from h01_lib import *
# K03 grid: rider -1/2, c_w = (3^w-1)/2, rows F_i(x) = sum_{k<=2i-1} (2i-1)! (3x)^k / k!, i,w = 1..W
print('K03 table ledger (W: v3(V), v3(Delta), log3|D|, balance): 4:10,23,54.9,-31.9 | 6:35,68,172.9,-104.9 | 8:84,144,394.3,-250.3')
fact = [1]*40
for k in range(1, 40): fact[k] = fact[k-1]*k
for W in range(4, 9):
    P = [(3**w - 1)//2 for w in range(1, W+1)]
    V = vdm(P); vV = v3(V)
    mat = []
    for i in range(1, W+1):
        T = 2*i-1
        mat.append([sum((fact[T]//fact[k]) * 3**k * q**k for k in range(T+1)) for q in P])
    D = det_bareiss(mat); vD = v3(D); lD = log3(D)
    print(f'W={W}: v3(V)={vV} (W^3-W)/6={(W**3-W)//6}  v3(D)={vD}  log3|D|={lD:.1f}  balance={vD-lD:.1f}  bal/W^3={(vD-lD)/W**3:.3f}')
    # Hadamard bound on the raw integer matrix
    had = sum(2*math.log(max(abs(mat[i][j]) for j in range(W)), 3) for i in range(W))/2
    print(f'      Hadamard log3 bound={had:.1f}  actual={lD:.1f}')
