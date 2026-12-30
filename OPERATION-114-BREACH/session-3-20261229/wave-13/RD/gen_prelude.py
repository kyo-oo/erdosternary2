#!/usr/bin/env python3
"""RD harness generator (seat PD repair).  Builds the prelude HarnessRD.lean for the local kernel
check of PDDivisionDDecimationLaw.lean from the REAL sources by line extraction (no Mathlib in
this sandbox, so the monolith cannot be built here):
  (1) every definition the deliverable uses is copied byte-for-byte from its source (explicit
      line ranges, verified against the sources); definitions whose bodies need Mathlib-only or
      out-of-scope objects (omegaCutWord: Finset; TheHypothesis / four_power_happy_climb /
      four_power_omega_shadow_wave_tailF) are re-declared as axioms with their byte-exact TYPE
      (the text from `def NAME` up to the proof `:=`);
  (2) every ingredient theorem is re-declared as an `axiom` whose statement is the byte-exact
      statement text of the real theorem (from `theorem NAME` up to the proof `:=`, the end being
      auto-detected as in wave-13/RB/gen_prelude.py).  The one-line kernel-checked S4 bridge
      `op114_s4_digit3_eq_gstDigitS ... := rfl` is copied whole (it holds in core Lean).
Usage: python3 -I gen_prelude.py            (absolute paths; the clone is read only)
"""
import re

CLONE = '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone'
GST = CLONE + '/OPERATION-114-BREACH/session-3-20261229/gst-new/'
MONO = CLONE + '/ErdosTernary2.lean'
OUT = '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-13/RD/harness/HarnessRD.lean'

def src(name):
    return CLONE + '/' + name + '.lean'

# (namespace or None for root, [open lines inside the namespace], name, file, first line, last line)
# -- byte-exact copies of the definitions (last line inclusive; a single line has a == b)
DEFS = [
    ('GSTCanonicalSevenAxisBridge', [], 'digit3', src('GSTCanonicalSevenAxisBridge'), 22, 22),
    ('GSTCanonicalTailLTE', [], 'lteCoeff', src('GSTCanonicalTailLTE'), 9, 13),
    ('GSTFourPowerDirectResidue', [], 'lteCoeff', src('GSTFourPowerDirectResidue'), 14, 18),
    ('GSTTowerFire', [], 'c', src('GSTTowerFire'), 50, 50),
    ('GSTGhostRay', [], 'GhostRay', src('GSTGhostRayExclusion'), 46, 49),
    ('GSTGraphV2OmegaWaveLaw', ['open GSTCanonicalSevenAxisBridge'], 'omegaShadow',
     src('GSTGraphV2OmegaWaveLaw'), 617, 619),
    ('GSTClimbInfiniteFamily', ['open GSTCanonicalSevenAxisBridge (digit3)'], 'CantorianPower',
     src('GSTClimbInfiniteFamily'), 390, 391),
    ('GSTWorldtraceMahler', [], 'ResidualGhostCompression', src('GSTWorldtraceMahlerRelativePrecision'), 57, 59),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'pi1000Head1', src('GSTHypothesisKill'), 332, 332),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'pi1000Head2', src('GSTHypothesisKill'), 334, 334),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'pi1000Head4', src('GSTHypothesisKill'), 336, 336),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'pi1000Head5', src('GSTHypothesisKill'), 338, 338),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'pi1000Head7', src('GSTHypothesisKill'), 340, 340),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'pi1000Head8', src('GSTHypothesisKill'), 342, 342),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'head9', src('GSTHypothesisKill'), 382, 382),
    (None, [], 'noTernaryTwo', MONO, 148, 155),
    (None, [], 'gstDigit', MONO, 4769, 4769),
    (None, [], 'gstNavigationConstant', MONO, 5102, 5103),
    (None, [], 'gstDigitS', MONO, 8993, 8993),
]

# opaque definitions: `axiom` with the byte-exact type (from `def NAME` up to `:=`)
OPAQUE = [
    ('GSTGraphV2OmegaWaveLaw', ['open GSTCanonicalSevenAxisBridge'], 'omegaCutWord',
     src('GSTGraphV2OmegaWaveLaw'), 138),
    ('GSTGraphV2OmegaWaveLaw', ['open GSTCanonicalSevenAxisBridge'], 'four_power_omega_shadow_wave_tailF',
     src('GSTGraphV2OmegaWaveLaw'), 3015),
    ('GSTInfiniteFourPowerNavigation', [], 'four_power_happy_climb', src('GSTInfiniteFourPowerNavigation'), 141),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'TheHypothesis', src('GSTHypothesisKill'), 94),
]

# (namespace, [open lines], fully qualified name, file, first line) -- statement runs to the proof `:=`
THMS = [
    # these two proofs are term proofs (`| 0 => by ...`) starting on the next line without a blank
    # line, so the statement end is given explicitly (last statement line)
    ('GSTCanonicalTailLTE', [], 'GSTCanonicalTailLTE.pow4_three_power_lte_exact', src('GSTCanonicalTailLTE'), 16, 17),
    ('GSTFourPowerDirectResidue', [], 'GSTFourPowerDirectResidue.pow4_three_power_lte_exact',
     src('GSTFourPowerDirectResidue'), 21, 22),
    ('GSTTowerFire', [], 'GSTTowerFire.four_pow_three_pow_eq', src('GSTTowerFire'), 55),
    ('GSTGhostRay', [], 'GSTGhostRay.c_eq_lteCoeff', src('GSTGhostRayExclusion'), 56),
    ('GSTGhostRay', [], 'GSTGhostRay.exists_three_free_decomp', src('GSTGhostRayExclusion'), 230),
    ('GSTGraphV2OmegaWaveLaw', ['open GSTCanonicalSevenAxisBridge'],
     'GSTGraphV2OmegaWaveLaw.omega_cut_factor', src('GSTGraphV2OmegaWaveLaw'), 145),
    ('GSTGraphV2OmegaWaveLaw', ['open GSTCanonicalSevenAxisBridge'],
     'GSTGraphV2OmegaWaveLaw.omega_digit_two_cases', src('GSTGraphV2OmegaWaveLaw'), 631),
    ('GSTClimbInfiniteFamily', ['open GSTCanonicalSevenAxisBridge (digit3)'],
     'GSTClimbInfiniteFamily.pow4_mod3', src('GSTClimbInfiniteFamily'), 394),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'GSTHypothesisKill.hypothesis_faces', src('GSTHypothesisKill'), 100),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'GSTHypothesisKill.the_hypothesis_of_climb', src('GSTHypothesisKill'), 132),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'GSTHypothesisKill.ghost_pin', src('GSTHypothesisKill'), 489),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'GSTHypothesisKill.head9_mod3', src('GSTHypothesisKill'), 547),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'GSTHypothesisKill.omega_cut_diagonal', src('GSTHypothesisKill'), 652),
    ('GSTHypothesisKill', ['open GSTCanonicalSevenAxisBridge (digit3)', 'open GSTGhostRay (GhostRay)',
                          'open GSTTowerFire (c)'], 'GSTHypothesisKill.wave_word_freeze', src('GSTHypothesisKill'), 700),
    (None, [], 'erdos_ternary_2_unconditional_except_shadow', MONO, 17017),
    (None, [], 'no_two_false_digit_witness', MONO, 18354),
    (None, [], 'op114_s4_navigation_digit_is_power_digit', GST + 'S4OdometerCutLaw.lean', 20),
    (None, [], 'op114_s4_navigation_cut_law_via_odometerS', GST + 'S4OdometerCutLaw.lean', 138),
]
# copied whole (statement + its one-line kernel-checked proof `:= rfl`)
WHOLE = [('op114_s4_digit3_eq_gstDigitS', GST + 'S4OdometerCutLaw.lean', 14, 15)]

cache = {}
def lines(path):
    if path not in cache:
        with open(path, encoding='utf-8') as f:
            cache[path] = f.read().split('\n')
    return cache[path]

def cut_proof(text):
    """drop the proof (everything from the proof `:=` on), keep the statement"""
    i = text.find(' := ')
    if i < 0 and text.rstrip().endswith(':='):
        i = text.rfind(':=')
    assert i >= 0, 'no proof separator in ' + text[:60]
    return text[:i].rstrip()

def check_name(text, name):
    first = text.lstrip().split('\n')[0]
    m = re.match(r'(theorem|def|structure|inductive) (\S+)', first)
    if not m or m.group(2) != name.split('.')[-1]:
        raise SystemExit('NAME MISMATCH for %s: %r' % (name, first[:80]))

def statement(path, a, end=None):
    """byte-exact statement: from line a up to the proof `:=` (auto-detect as in RB), or up to the
    explicit last line `end` when the proof is a term proof that starts without a blank line"""
    ls = lines(path)
    if end is not None:
        assert ls[end].strip() != '' and ' := ' not in ls[end - 1], 'bad explicit end %s:%d' % (path, end)
        return '\n'.join(ls[a - 1:end]).rstrip(), end
    b = a
    while not (' := ' in ls[b - 1] or ls[b - 1].rstrip().endswith(':=')) and ls[b - 1].strip() != '':
        b += 1
        assert b - a < 20, 'statement too long at %s:%d' % (path, a)
    if ls[b - 1].strip() == '':
        b -= 1                      # term proof on the next line
    return cut_proof('\n'.join(ls[a - 1:b])), b

out = []
out.append('-- HARNESS PRELUDE for seat RD (Operation 114, wave 13; repair of seat PD\'s file).  NOT A')
out.append('-- DELIVERABLE, seat directory only.  GENERATED by gen_prelude.py from the real sources by')
out.append('-- byte-exact line extraction: (1) verbatim definitions (source line numbers in comments);')
out.append('-- (2) definitions whose bodies need Mathlib-only objects re-declared as axioms with their')
out.append('-- byte-exact type; (3) ingredient theorems re-declared as axioms with their byte-exact real')
out.append('-- statements.  The harness checks the composition proofs of the deliverable, not the ingredients.')

cur_ns = None
def enter(ns, opens):
    """enter a namespace block (consecutive entries with the same namespace share one block); the
    source files' `open` lines the statements need are re-issued inside the block (open is scoped)."""
    global cur_ns
    if cur_ns != ns:
        if cur_ns is not None:
            out.append('end ' + cur_ns)
            out.append('')
        if ns is not None:
            out.append('namespace ' + ns)
            out.extend(opens)
        cur_ns = ns

for ns, opens, name, path, a, b in DEFS:
    text = '\n'.join(lines(path)[a - 1:b])
    check_name(text, name)
    enter(ns, opens)
    out.append('-- %s L%d-%d' % (path.split('/')[-1], a, b))
    out.append(text)
    out.append('')
for ns, opens, name, path, a in OPAQUE:
    text, b = statement(path, a)
    check_name(text, name)
    enter(ns, opens)
    out.append('-- %s L%d-%d (def; body out of scope, type byte-exact, opaque here)' % (path.split('/')[-1], a, b))
    body = text.lstrip()
    assert body.startswith('def ')
    out.append('axiom ' + body[len('def '):])
    out.append('')
out.append('-- ============ ingredient theorems: axioms with the byte-exact real statements ============')
for ns, opens, name, path, a, *e in THMS:
    text, b = statement(path, a, e[0] if e else None)
    check_name(text, name)
    enter(ns, opens)
    out.append('-- %s L%d-%d' % (path.split('/')[-1], a, b))
    body = text.lstrip()
    assert body.startswith('theorem ')
    out.append('axiom ' + body[len('theorem '):])
    out.append('')
if cur_ns is not None:
    out.append('end ' + cur_ns)
    out.append('')
out.append('-- seat S4 (kernel-checked module gst-new/S4OdometerCutLaw.lean): the one-line rfl bridge')
for name, path, a, b in WHOLE:
    text = '\n'.join(lines(path)[a - 1:b])
    check_name(text, name)
    out.append('-- %s L%d-%d' % (path.split('/')[-1], a, b))
    out.append(text)
with open(OUT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('wrote', OUT, '| defs', len(DEFS), '| opaque', len(OPAQUE), '| axioms', len(THMS), '| whole', len(WHOLE))
