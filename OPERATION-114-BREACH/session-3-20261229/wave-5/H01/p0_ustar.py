from h01_lib import *
u = ustar_mod(30)
print('u* mod 3^20 =', u % 3**20, '(ledger: 235352482)')
print('digits  :', ''.join(str((u//3**p)%3) for p in range(14)))
N = 12; M = 3**N
# independent reference: lim_t (4^(3^t)-1)/3^(t+1) mod 3^N
for t in (8, 12, 16):
    val = ((pow(4, 3**t, 3**(N+t+2)) - 1) // 3**(t+1)) % M
    print(f'ref t={t}: u* mod 3^{N} =', val, 'match' if val == u % M else 'MISMATCH')
