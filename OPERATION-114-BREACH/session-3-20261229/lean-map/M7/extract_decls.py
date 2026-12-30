#!/usr/bin/env python3
# Extract declarations (exact text) from Lean files: name, kind, line, statement text.
# Usage: python3 -I extract_decls.py <outfile> <file1.lean> ...
import re, sys

KEY = re.compile(r'^(\s*)(private\s+|protected\s+|noncomputable\s+|partial\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|axiom|instance|example)\s+([A-Za-z0-9_\'!?]*)')
END = re.compile(r'(:=|:=\s*by|\bby|\bwhere)\s*$')

def extract(path):
    out = []
    with open(path, encoding='utf-8') as f:
        lines = f.read().split('\n')
    i = 0
    n = len(lines)
    while i < n:
        ln = lines[i]
        m = KEY.match(ln)
        if m:
            kind = m.group(3)
            name = m.group(4) or '<anon>'
            start = i + 1
            buf = [ln.strip()]
            # doc comment just above
            doc = []
            j = i - 1
            while j >= 0 and lines[j].strip().startswith('/--'):
                doc.append(lines[j].strip())
                j -= 1
            # consume until statement end
            ok = False
            if END.search(ln) or kind in ('structure', 'inductive', 'class', 'axiom'):
                ok = True
                if kind in ('structure', 'inductive', 'class'):
                    # include the body for structures (up to a line that is blank or starts a new top-level decl)
                    k = i + 1
                    while k < n and lines[k].startswith(m.group(1) + ' ') or (k < n and lines[k].startswith('  ') and not KEY.match(lines[k]) and not lines[k].strip().startswith(('/--', '--', '/-'))):
                        if lines[k].strip() == '' :
                            break
                        buf.append(lines[k].rstrip())
                        k += 1
            else:
                k = i + 1
                while k < n and k - i < 40:
                    s = lines[k].strip()
                    buf.append(s)
                    if END.search(s):
                        ok = True
                        break
                    k += 1
            # cut at the first ':=' occurrence in the joined text
            text = ' '.join(buf)
            if kind not in ('structure', 'inductive', 'class'):
                cut = text.find(':=')
                if cut >= 0:
                    text = text[:cut].strip()
                else:
                    # remove trailing ' by' / 'where'
                    text = re.sub(r'\s+(by|where)$', '', text).strip()
            else:
                text = text.split(':=')[0].strip()
            out.append((kind, name, start, text, ' '.join(reversed(doc))))
            i = k + 1 if kind in ('structure', 'inductive', 'class') else i + 1
            continue
        i += 1
    return out

if __name__ == '__main__':
    outfile = sys.argv[1]
    with open(outfile, 'w', encoding='utf-8') as o:
        for p in sys.argv[2:]:
            o.write('\n#### FILE %s\n' % p)
            for kind, name, start, text, doc in extract(p):
                o.write('L%d %s %s :: %s\n' % (start, kind, name, text))
                if doc:
                    o.write('    DOC: %s\n' % doc[:300])
