import time
from collections import Counter

t0 = time.time()
lines = open('/home/z/breach-reports/K-work/KC-07/kc07_master_table.csv').read().strip().split('\n')
print("lines:", len(lines), "read+split time: %.2fs" % (time.time() - t0))
c = Counter(len(l.split(',')) for l in lines)
print("field-count histogram:", dict(sorted(c.items())))
t0 = time.time()
n = 212541136349116
x = n ** 3
ds = []
while x:
    ds.append(x % 3); x //= 3
print("max-row cube ternary span:", len(ds), "divmod time: %.3fs" % (time.time() - t0))
