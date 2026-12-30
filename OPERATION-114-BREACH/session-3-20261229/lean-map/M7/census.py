#!/usr/bin/env python3
# Per-file mechanical census for the M7 batch: lines, imports, declaration counts, sorry/native_decide/set_option.
# Usage: python3 -I census.py <batch-list> <repo-root>
import re, sys, os

KEY = re.compile(r'^(\s*)(private\s+|protected\s+|noncomputable\s+|partial\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|axiom|instance|example)\s+([A-Za-z0-9_\'!?]*)')
FAIL = {'Task33FourPowerPropagationAttempt.lean', 'Task4FourPowerMasterAttempt.lean'}
UNRES = {'GSTPrefixOnePhaseIncidenceControl.lean', 'GSTPrefixOneSpacetimeIncidenceControl.lean',
         'Task33ClassifierProbe.lean', 'Task33PowerToResidualAdapter.lean', 'Task33ResidualCollisionBridge.lean'}

def census(path):
    with open(path, encoding='utf-8') as f:
        txt = f.read()
    lines = txt.split('\n')
    imports = [re.match(r'import\s+(\S+)', l).group(1) for l in lines if l.startswith('import ')]
    c = {'theorem': 0, 'lemma': 0, 'def': 0, 'abbrev': 0, 'structure': 0, 'inductive': 0, 'class': 0,
         'axiom': 0, 'instance': 0, 'example': 0}
    for l in lines:
        m = KEY.match(l)
        if m:
            c[m.group(3)] += 1
    # strip comments for sorry / native_decide counting
    code = re.sub(r'/-.*?-/', '', txt, flags=re.S)
    code = '\n'.join(l.split('--')[0] for l in code.split('\n'))
    sorry = len(re.findall(r'\bsorry\b', code))
    nd = len(re.findall(r'\bnative_decide\b', code))
    opts = sorted(set(re.findall(r'set_option\s+(\S+)\s+(\S+)', txt)))
    ns = sorted(set(re.findall(r'^namespace\s+(\S+)', txt, flags=re.M)))
    name = os.path.basename(path)
    status = 'FAIL' if name in FAIL else ('UNRESOLVED' if name in UNRES else 'compile')
    return name, len(lines) - (1 if lines and lines[-1] == '' else 0), imports, c, sorry, nd, opts, ns, status

if __name__ == '__main__':
    lst, root = sys.argv[1], sys.argv[2]
    T = {'L': 0, 'thm': 0, 'lem': 0, 'def': 0, 'ind': 0, 'sorry': 0, 'nd': 0}
    for name in open(lst).read().split():
        n, L, imp, c, sorry, nd, opts, ns, status = census(os.path.join(root, name))
        T['L'] += L; T['thm'] += c['theorem']; T['lem'] += c['lemma']
        T['def'] += c['def'] + c['abbrev']; T['ind'] += c['structure'] + c['inductive'] + c['class']
        T['sorry'] += sorry; T['nd'] += nd
        print('| %s | %d | %s | %d | %d | %d/%d/%d | %d | %d | %s | %s | %s' % (
            n, L, ','.join(imp) if imp else '-', c['theorem'], c['lemma'],
            c['def'] + c['abbrev'], c['structure'], c['inductive'] + c['class'], sorry, nd,
            status, ' '.join('%s=%s' % o for o in opts) or '-', ' '.join(ns) or '-'))
    print('TOTAL lines=%d thm=%d lem=%d def=%d struct/ind=%d sorry=%d native_decide=%d' % (
        T['L'], T['thm'], T['lem'], T['def'], T['ind'], T['sorry'], T['nd']))
