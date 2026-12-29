import sys, re
# usage: python3 -I stmts.py <lean file> <out file>  -- writes each top-level declaration with its full statement (up to first ':=' or, for structure/inductive, to 'deriving'/blank)
src, out = sys.argv[1], sys.argv[2]
L = open(src, encoding='utf-8').read().split('\n')
start = re.compile(r"^(?:(?:private|protected|noncomputable|unsafe|external|partial) )*(?:@\[[^\]]*\] )?(?:(?:private|protected|noncomputable|unsafe|external|partial) )*(theorem|lemma|def|structure|inductive|axiom|abbrev|instance|opaque)\s")
res = []
i = 0
while i < len(L):
    m = start.match(L[i])
    if m:
        kind = m.group(1); buf = [L[i]]; j = i + 1
        if kind in ('structure', 'inductive'):
            while j < len(L) and not re.match(r'^\s*(deriving|\||where)', L[j]) and L[j].strip() != '':
                buf.append(L[j]); j += 1
            if j < len(L) and L[j].strip().startswith('deriving'): buf.append(L[j]); j += 1
        else:
            while j < len(L) and ':=' not in buf[-1] and j - i < 8:
                buf.append(L[j]); j += 1
        txt = ' '.join(s.strip() for s in buf)
        txt = re.sub(r'\s+', ' ', txt)
        if ':=' in txt: txt = txt[:txt.index(':=')].rstrip()
        res.append((i + 1, kind, txt[:420]))
    i += 1
with open(out, 'w', encoding='utf-8') as f:
    for ln, kind, txt in res:
        f.write(f'L{ln} [{kind}] {txt}\n')
print(len(res), 'declarations written')
