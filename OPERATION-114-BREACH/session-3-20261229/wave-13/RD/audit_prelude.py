#!/usr/bin/env python3
"""RD byte-exactness audit of the generated prelude HarnessRD.lean (independent of the generator).
Each block of the prelude is preceded by a comment `-- FILE La-Lb`; this script re-reads those source
lines and checks that the block is the byte-exact source text (verbatim definitions, the whole copied
S4 theorem) or, for `axiom` stand-ins, the byte-exact STATEMENT of the source declaration (everything
from `theorem NAME` / `def NAME` up to the proof `:=`, keyword replaced by `axiom`).
Exit status 0 iff every block matches."""
import re, sys

CLONE = '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/'
PRELUDE = sys.argv[1]
ls = open(PRELUDE, encoding='utf-8').read().split('\n')
cache = {}
def src_lines(path):
    if path not in cache:
        import os
        full = CLONE + path if os.path.exists(CLONE + path) else CLONE + 'OPERATION-114-BREACH/session-3-20261229/gst-new/' + path
        cache[path] = open(full, encoding='utf-8').read().split('\n')
    return cache[path]

def statement(text):
    """the source statement: up to ` := `, up to a trailing `:=`, or the whole text (no proof part)"""
    i = text.find(' := ')
    if i < 0 and text.rstrip().endswith(':='):
        i = text.rfind(':=')
    return text[:i].rstrip() if i >= 0 else text.rstrip()

i, blocks, ok = 0, 0, 0
while i < len(ls):
    m = re.match(r'^-- (\S+\.lean) L(\d+)(?:-(\d+))?', ls[i])
    if not m:
        i += 1; continue
    path, a, b = m.group(1), int(m.group(2)), int(m.group(3) or m.group(2))
    j = i + 1
    while j < len(ls) and not ls[j].startswith('-- ') and ls[j].strip() != '':
        j += 1
    block = '\n'.join(ls[i + 1:j])
    blocks += 1
    src = '\n'.join(src_lines(path)[a - 1:b])
    if block.startswith('axiom '):
        want = re.sub(r'^(theorem|def) ', '', statement(src).lstrip(), count=1)
        good, kind = block[len('axiom '):] == want, 'axiom statement'
    else:
        good, kind = block == src, 'verbatim'
    if not good:
        print('MISMATCH (prelude line %d, %s L%d-%d, %s)' % (i + 1, path, a, b, kind))
        print('  prelude:', repr(block[:110])); print('  source :', repr(src[:110]))
    else:
        ok += 1
    i = j
print('blocks: %d  byte-exact: %d  mismatches: %d' % (blocks, ok, blocks - ok))
sys.exit(0 if ok == blocks else 1)
