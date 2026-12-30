#!/usr/bin/env python3 -I
"""PX harness generator (modeled on wave-13/RB/gen_prelude.py).  Builds the prelude HarnessPX.lean for the
local kernel check of PXAlienMasterLaw.lean from the REAL sources by line extraction (no Mathlib in this
sandbox, so the monolith cannot be built here):
  (1) the definitions the deliverable unfolds are copied byte-for-byte (explicit line ranges);
  (2) every ingredient theorem is re-declared as an `axiom` whose statement is the byte-exact statement
      text of the real theorem (from `theorem NAME` up to the proof `:=`);
  (3) a few opaque objects the deliverable never unfolds (the V2 graph, the exact U-jump, the Worldtrace
      witness) are stubbed with their exact signatures.
Usage: python3 -I gen_prelude.py      (absolute paths; the clone is read only)
"""
import re

CLONE = '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone'
GST = CLONE + '/OPERATION-114-BREACH/session-3-20261229/gst-new/'
MONO = CLONE + '/ErdosTernary2.lean'
SEVEN = CLONE + '/GSTCanonicalSevenAxisBridge.lean'
R81 = CLONE + '/GSTFourPowerDirectResidue81.lean'
OUT = '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-14/PX/HarnessPX.lean'

# (name, file, first line, last line) -- byte-exact copies of the definitions
DEFS = [
    ('GSTSpace', MONO, 4759, 4763),
    ('gstCarry', MONO, 4766, 4766),
    ('gstDigit', MONO, 4769, 4769),
    ('gstSpaceAt', MONO, 4778, 4781),
    ('gstOutputDigit', MONO, 4874, 4874),
    ('gstNavigationConstant', MONO, 5102, 5103),
    ('GSTNavigationWitness', MONO, 5108, 5110),
    ('GSTOmegaState', MONO, 6844, 6854),
    ('GSTOmegaEvent', MONO, 8023, 8028),
    ('gstOmegaParentOutputDigit', MONO, 8030, 8031),
    ('gstOmegaEventOfState', MONO, 8033, 8039),
    ('GSTOmegaEvent.Active', MONO, 8072, 8076),
    ('gstCellMassV2S', MONO, 13005, 13005),
    ('gstCellOutputV2S', MONO, 13007, 13007),
    ('GSTOmegaEvent.mirror', MONO, 8066, 8070),
    ('gstParadoxPast', MONO, 8279, 8280),
    ('gstCarryS', MONO, 8991, 8991),
    ('gstDigitS', MONO, 8993, 8993),
    ('pbCell', GST + 'PBDivisionBTransformationLaw.lean', 29, 38),
    ('pbMirrorCell', GST + 'PBDivisionBTransformationLaw.lean', 90, 99),
    ('pbRowEvent', GST + 'PBDivisionBTransformationLaw.lean', 41, 41),
    ('pbRotate', GST + 'PBDivisionBTransformationLaw.lean', 464, 465),
]
NSDEFS = [  # (namespace, name, file, first, last, open-lines needed before)
    ('GSTCanonicalSevenAxisBridge', 'digit3', SEVEN, 22, 22),
    ('GSTCanonicalSevenAxisBridge', 'carry4', SEVEN, 25, 25),
    ('GSTFourPowerDirectResidue81', 'RowFourClass', R81, 13, 15),
]

# (fully qualified name, file, first line) -- statement runs to the proof `:=`
THMS = [
    # PF
    ('op114_pf_carry4_lt_four', GST + 'PFDivisionFCarryGeometryLaw.lean', 53),
    ('op114_pf_digit3_lt_three', GST + 'PFDivisionFCarryGeometryLaw.lean', 56),
    ('op114_pf_quiet_band', GST + 'PFDivisionFCarryGeometryLaw.lean', 223),
    ('op114_pf_quiet_carry_is_previous_digit', GST + 'PFDivisionFCarryGeometryLaw.lean', 245),
    ('op114_pf_power_quiet_band', GST + 'PFDivisionFCarryGeometryLaw.lean', 278),
    ('op114_pf_digit3_eq_gstDigitS', GST + 'PFDivisionFCarryGeometryLaw.lean', 23),
    ('op114_pf_carry4_eq_gstCarryS', GST + 'PFDivisionFCarryGeometryLaw.lean', 26),
    ('op114_pf_band_create_iff', GST + 'PFDivisionFCarryGeometryLaw.lean', 149),
    # PB
    ('pbCell_parentDigit', GST + 'PBDivisionBTransformationLaw.lean', 43),
    ('pbCell_parentCarry', GST + 'PBDivisionBTransformationLaw.lean', 44),
    ('pbRowEvent_eq', GST + 'PBDivisionBTransformationLaw.lean', 48),
    ('pb_event_cell', GST + 'PBDivisionBTransformationLaw.lean', 51),
    ('pb_lift_carry', GST + 'PBDivisionBTransformationLaw.lean', 264),
    ('pb_lift_digit_below', GST + 'PBDivisionBTransformationLaw.lean', 270),
    ('pb_lift_past', GST + 'PBDivisionBTransformationLaw.lean', 283),
    ('pb_lift_past_power', GST + 'PBDivisionBTransformationLaw.lean', 295),
    ('pb_event_of_past', GST + 'PBDivisionBTransformationLaw.lean', 326),
    ('pb_orbit_digit', GST + 'PBDivisionBTransformationLaw.lean', 335),
    ('pb_orbit_create_iff', GST + 'PBDivisionBTransformationLaw.lean', 359),
    ('pbRotate_event', GST + 'PBDivisionBTransformationLaw.lean', 478),
    ('pbRotate_event_of_past', GST + 'PBDivisionBTransformationLaw.lean', 486),
    # monolith
    ('gst_digitS_lt_three_allS', MONO, 14678),
    ('gst_carryS_lt_four_allS', MONO, 14671),
    # S2
    ('gst_omega_event_survive_iff_raw', MONO, 8044),
    ('gst_omega_event_destroy_iff_raw', GST + 'S2MirrorLaw.lean', 54),
    ('gst_omega_parent_output_digit_eq_cell_outputV2S', GST + 'S2MirrorLaw.lean', 83),
    ('gst_mirror_moving_event_iff_create_or_destroy_massV2S', GST + 'S2MirrorLaw.lean', 109),
    ('gst_mirror_fixed_event_is_survive_mass_cellV2S', GST + 'S2MirrorLaw.lean', 90),
    ('gst_mirror_exchanges_create_destroy', GST + 'S2MirrorLaw.lean', 101),
    # S1
    ('op114_s1_paradox_past_navigation_power_residueS', GST + 'S1NavigationParadox.lean', 43),
    # S3
    ('op114_s3_residue_navigation_law', GST + 'S3ResidueNavigationLaw.lean', 476),
    # S4
    ('op114_s4_navigation_digit_is_power_digit', GST + 'S4OdometerCutLaw.lean', 20),
    ('op114_s4_navigation_cut_law_via_odometerS', GST + 'S4OdometerCutLaw.lean', 138),
    # S6
    ('op114_s6_unit_graph_carry_digit', GST + 'S6GhostRayLockLaw.lean', 54),
    ('op114_s6_mod9_negative_jump_row2', GST + 'S6GhostRayLockLaw.lean', 282),
    ('op114_s6_nonnegative_jump_row4_excludes_mod81', GST + 'S6GhostRayLockLaw.lean', 319),
    ('op114_s6_nonnegative_jump_row3_excludes_mod27', GST + 'S6GhostRayLockLaw.lean', 327),
    ('op114_s6_happy_jump_value', GST + 'S6GhostRayLockLaw.lean', 296),
    # PE
    ('op114_pe_worldtrace_witness_law', GST + 'PEDivisionEWorldtraceLaw.lean', 311),
    ('op114_pe_witness_row_dichotomy', GST + 'PEDivisionEWorldtraceLaw.lean', 329),
    ('op114_pe_row_two_quiet_iff', GST + 'PEDivisionEWorldtraceLaw.lean', 400),
    # monolith root files
    ('GSTGraphV2CoupledUFlux.gst_u_jump_exact_table', CLONE + '/GSTGraphV2CoupledUFlux.lean', 136),
]

cache = {}
def lines(path):
    if path not in cache:
        with open(path, encoding='utf-8') as f:
            cache[path] = f.read().split('\n')
    return cache[path]

def cut_proof(text):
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
        assert b - a < 40, 'statement too long at %s:%d' % (path, a)
    if ls[b - 1].strip() == '':
        b -= 1
    return cut_proof('\n'.join(ls[a - 1:b])), b

out = []
out.append('-- HARNESS PRELUDE for seat PX (Operation 114, wave 14).  NOT A DELIVERABLE, seat directory only.')
out.append('-- GENERATED by gen_prelude.py from the real sources by byte-exact line extraction:')
out.append('--   (1) verbatim definitions (source line numbers in comments);')
out.append('--   (2) ingredient theorems re-declared as axioms with their byte-exact real statements;')
out.append('--   (3) signature stubs for objects the deliverable never unfolds.')
out.append('')
out.append('-- ===== GSTCanonicalSevenAxisBridge: verbatim digit3 / carry4 + Vertex stub =====')
out.append('namespace GSTCanonicalSevenAxisBridge')
out.append('-- GSTCanonicalSevenAxisBridge.lean L22, L25')
out.append(lines(SEVEN)[21])
out.append(lines(SEVEN)[24])
out.append('structure Vertex where')
out.append('  carry : Nat')
out.append('  digit : Nat')
out.append('end GSTCanonicalSevenAxisBridge')
out.append('')
out.append('open GSTCanonicalSevenAxisBridge (digit3 carry4)')
out.append('')
for name, path, a, b in DEFS:
    text = '\n'.join(lines(path)[a - 1:b])
    check_name(text, name)
    out.append('-- %s L%d-%d' % (path.split('/')[-1], a, b))
    out += [text, '']
out.append('-- GSTFourPowerDirectResidue81.lean L13-15 (namespace GSTFourPowerDirectResidue81)')
out.append('namespace GSTFourPowerDirectResidue81')
out += ['\n'.join(lines(R81)[12:15]), '', 'end GSTFourPowerDirectResidue81', '']
out.append('-- GSTU2DEventTransport.lean L11 (namespace GSTU2DEventTransport)')
out.append('namespace GSTU2DEventTransport')
out += lines(CLONE + '/GSTU2DEventTransport.lean')[10:12]
out.append('end GSTU2DEventTransport')
out.append('')
out.append('-- ===== signature stubs (never unfolded by the deliverable) =====')
out.append('namespace GSTGraphV2InfiniteControl')
out.append('structure InfiniteCell where')
out.append('  seven : GSTCanonicalSevenAxisBridge.Vertex')
out.append('def graph (E : Nat) : Nat → Nat → InfiniteCell := fun _ _ => ⟨{ carry := 0, digit := 0 }⟩')
out.append('end GSTGraphV2InfiniteControl')
out.append('namespace GSTGraphV2CoupledUFlux')
out.append('def gstUJumpExact (_C _d : Nat) : Int := (0 : Int)')
out.append('end GSTGraphV2CoupledUFlux')
out.append('namespace GSTWorldtraceMahler')
out.append('def worldtraceWitness (_u _s : Nat) : Int := (0 : Int)')
out.append('end GSTWorldtraceMahler')
out.append('')
out.append('-- ============ ingredient theorems: axioms with the byte-exact real statements ============')
in_flux = False
for name, path, a in THMS:
    text, b = statement(path, a)
    check_name(text, name)
    flux = name.startswith('GSTGraphV2CoupledUFlux.')
    if flux and not in_flux:
        out += ['namespace GSTGraphV2CoupledUFlux']
        in_flux = True
    if not flux and in_flux:
        out.append('end GSTGraphV2CoupledUFlux')
        in_flux = False
    out.append('-- %s L%d-%d' % (path.split('/')[-1], a, b))
    body = text.lstrip()
    assert body.startswith('theorem ')
    out.append('axiom ' + body[len('theorem '):])
if in_flux:
    out.append('end GSTGraphV2CoupledUFlux')
with open(OUT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('wrote', OUT, '| defs', len(DEFS) + len(NSDEFS), '| axioms', len(THMS) + 1)
