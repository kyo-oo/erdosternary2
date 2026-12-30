#!/usr/bin/env python3
"""PH harness generator (Operation 114, seat PH, wave 14).  Builds the prelude HarnessPH.lean for the
local kernel check of PHDivisionHDeterminantLaw.lean / PROBESPH.lean from the REAL sources by line
extraction (no Mathlib in this sandbox, so the monolith cannot be built here):
  (1) the definitions the deliverables unfold are copied byte-for-byte (explicit line ranges);
  (2) every ingredient theorem is re-declared as an `axiom` whose statement is the byte-exact text of
      the real theorem (from `theorem NAME` up to the proof `:=`).
The harness checks the composition proofs, not the ingredients (which are kernel-checked in their own
modules: PFDivisionFCarryGeometryLaw, PBDivisionBTransformationLaw, S2MirrorLaw, ErdosTernary2).
Usage: python3 -I gen_prelude.py            (absolute paths; the clone is read only)
"""
import re

CLONE = '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone'
GST = CLONE + '/OPERATION-114-BREACH/session-3-20261229/gst-new/'
MONO = CLONE + '/ErdosTernary2.lean'
OUT = '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-14/PH/harness/HarnessPH.lean'

# (name, file, first line, last line) -- byte-exact copies of the definitions
DEFS = [
    ('GSTOmegaState', MONO, 6844, 6854),
    ('gstOutputDigit', MONO, 4874, 4874),
    ('GSTOmegaEvent', MONO, 8023, 8028),
    ('gstOmegaParentOutputDigit', MONO, 8030, 8031),
    ('gstOmegaEventOfState', MONO, 8033, 8039),
    ('GSTOmegaEvent.mirror', MONO, 8066, 8070),
    ('gstCarryS', MONO, 8991, 8991),
    ('gstDigitS', MONO, 8993, 8993),
    ('gstCellMassV2S', MONO, 13005, 13005),
    ('gstCellOutputV2S', MONO, 13007, 13007),
    ('gstCellNextCarryV2S', MONO, 13009, 13009),
]
# (name, file, first line, last line, namespace) -- definitions living inside a namespace
NDEFS = [
    ('digit3', CLONE + '/GSTCanonicalSevenAxisBridge.lean', 22, 22, 'GSTCanonicalSevenAxisBridge'),
    ('carry4', CLONE + '/GSTCanonicalSevenAxisBridge.lean', 25, 25, 'GSTCanonicalSevenAxisBridge'),
    ('HappyCell', CLONE + '/GSTU2DEventTransport.lean', 11, 12, 'GSTU2DEventTransport'),
    ('pbCell', GST + 'PBDivisionBTransformationLaw.lean', 29, 39, None),
    ('pbMirrorCell', GST + 'PBDivisionBTransformationLaw.lean', 90, 99, None),
    ('digit3', CLONE + '/GSTFourPowerDirectResidue.lean', 9, 9, 'GSTFourPowerDirectResidue'),
    ('directCarry4', CLONE + '/GSTFourPowerDirectAdditionCarry.lean', 11, 12, 'GSTFourPowerDirectAdditionCarry'),
    ('binaryCarry', CLONE + '/GSTFourPowerDirectAdditionCarry.lean', 16, 17, 'GSTFourPowerDirectAdditionCarry'),
]
OPENS = {'GSTFourPowerDirectAdditionCarry': 'open GSTFourPowerDirectResidue'}

# (fully qualified name, file, first line) -- statement runs to the proof `:=`
THMS = [
    ('GSTFourPowerDirectAdditionCarry.pow4_binary_initial_state', CLONE + '/GSTFourPowerDirectAdditionCarry.lean', 169),
    # monolith cell laws
    ('gst_cell_survive_iff_massV2S', MONO, 13020),
    ('gst_omega_event_survive_iff_raw', MONO, 8044),
    ('gst_cell_create_iff_massV2S', MONO, 13031),
    ('gst_cell_destroy_iff_massV2S', MONO, 13042),
    ('gst_carryS_lt_four_allS', MONO, 14671),
    ('gst_digitS_lt_three_allS', MONO, 14678),
    # root file
    # PF carry-geometry laws (gst-new)
    ('op114_pf_digit3_eq_gstDigitS', GST + 'PFDivisionFCarryGeometryLaw.lean', 23),
    ('op114_pf_carry4_eq_gstCarryS', GST + 'PFDivisionFCarryGeometryLaw.lean', 26),
    ('op114_pf_digit3_eq_direct', GST + 'PFDivisionFCarryGeometryLaw.lean', 34),
    ('op114_pf_carry4_zero', GST + 'PFDivisionFCarryGeometryLaw.lean', 49),
    ('op114_pf_carry4_lt_four', GST + 'PFDivisionFCarryGeometryLaw.lean', 53),
    ('op114_pf_digit3_lt_three', GST + 'PFDivisionFCarryGeometryLaw.lean', 56),
    ('op114_pf_cell_vertical', GST + 'PFDivisionFCarryGeometryLaw.lean', 63),
    ('op114_pf_cell_horizontal', GST + 'PFDivisionFCarryGeometryLaw.lean', 69),
    ('op114_pf_quiet_next_eq_digit', GST + 'PFDivisionFCarryGeometryLaw.lean', 115),
    ('op114_pf_quiet_band', GST + 'PFDivisionFCarryGeometryLaw.lean', 223),
    ('op114_pf_quiet_carry_is_previous_digit', GST + 'PFDivisionFCarryGeometryLaw.lean', 245),
    ('op114_pf_quiet_cells_and_moves', GST + 'PFDivisionFCarryGeometryLaw.lean', 254),
    ('op114_pf_first_two_carry', GST + 'PFDivisionFCarryGeometryLaw.lean', 290),
    ('op114_pf_first_two_species', GST + 'PFDivisionFCarryGeometryLaw.lean', 306),
    # S2 mirror law (gst-new)
    ('gst_omega_event_of_state_eq_if', GST + 'S2MirrorLaw.lean', 14),
    ('gst_omega_event_create_iff_raw', GST + 'S2MirrorLaw.lean', 26),
    ('gst_omega_event_destroy_iff_raw', GST + 'S2MirrorLaw.lean', 54),
    ('gst_omega_parent_output_digit_eq_cell_outputV2S', GST + 'S2MirrorLaw.lean', 83),
    ('gst_mirror_exchanges_create_destroy', GST + 'S2MirrorLaw.lean', 101),
    # PB transformation law (gst-new)
    ('pb_event_cell', GST + 'PBDivisionBTransformationLaw.lean', 51),
    ('pbMirrorCell_parentCarry', GST + 'PBDivisionBTransformationLaw.lean', 101),
    ('pbMirrorCell_parentDigit', GST + 'PBDivisionBTransformationLaw.lean', 103),
    ('pbMirrorCell_output', GST + 'PBDivisionBTransformationLaw.lean', 107),
    ('pb_output_digit_eq', GST + 'PBDivisionBTransformationLaw.lean', 110),
    ('pbMirrorCell_event', GST + 'PBDivisionBTransformationLaw.lean', 116),
]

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
    if not m or m.group(2) not in (name, name.split('.')[-1]):
        raise SystemExit('NAME MISMATCH for %s: %r' % (name, first[:80]))

def statement(path, a):
    ls = lines(path)
    b = a
    while not (' := ' in ls[b - 1] or ls[b - 1].rstrip().endswith(':=')) and ls[b - 1].strip() != '':
        b += 1
        assert b - a < 20, 'statement too long at %s:%d' % (path, a)
    if ls[b - 1].strip() == '':
        b -= 1                      # term proof on the next line
    return cut_proof('\n'.join(ls[a - 1:b])), b

out = []
out.append('-- HARNESS PRELUDE for seat PH (Operation 114, wave 14).  NOT A DELIVERABLE, seat directory only.')
out.append('-- GENERATED by gen_prelude.py from the real sources by byte-exact line extraction:')
out.append('--   (1) verbatim definitions (source line numbers in comments);')
out.append('--   (2) ingredient theorems re-declared as axioms with their byte-exact real statements.')
out.append('')
for name, path, a, b in DEFS:
    text = '\n'.join(lines(path)[a - 1:b])
    check_name(text, name)
    out.append('-- %s L%d-%d' % (path.split('/')[-1], a, b))
    out += [text, '']
for name, path, a, b, ns in NDEFS:
    text = '\n'.join(lines(path)[a - 1:b])
    check_name(text, name)
    out.append('-- %s L%d-%d' % (path.split('/')[-1], a, b))
    if ns:
        out.append('namespace ' + ns)
        if ns in OPENS:
            out.append(OPENS[ns])
    out += [text, '']
    if ns:
        out += ['end ' + ns, '']
out.append('-- ============ ingredient theorems: axioms with the byte-exact real statements ============')
ns = None
opened = False
for name, path, a in THMS:
    text, b = statement(path, a)
    check_name(text, name)
    short = name.split('.')[-1]
    this_ns = None if '.' not in name else name.rsplit('.', 1)[0]
    if this_ns != ns:
        if ns:
            out.append('end ' + ns)
        ns = this_ns
        if ns:
            out.append('namespace ' + ns)
            if ns in OPENS:
                out.append(OPENS[ns])
        if '.' not in name and not opened: 
            out += ['open GSTCanonicalSevenAxisBridge (digit3 carry4)', 'open GSTU2DEventTransport (HappyCell)', '']
            opened = True
    out.append('-- %s L%d-%d' % (path.split('/')[-1], a, b))
    body = text.lstrip()
    assert body.startswith('theorem ')
    out.append('axiom ' + body[len('theorem '):])
if ns:
    out.append('end ' + ns)
with open(OUT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('wrote', OUT, '| defs', len(DEFS) + len(NDEFS), '| axioms', len(THMS))
