import re,os
S='/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/lean-map/M3/'
R='/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/'
OUT='/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/lean-map/M3-root-G-Z.md'
batch=[l.strip() for l in open('/tmp/m3_batch.txt') if l.strip()]
annex=[l.strip() for l in open('/tmp/m3_annex.txt') if l.strip()]
FAIL={'GSTHandwrittenPrefixOneLivePackage.lean':'line 14:14: error: Function expected at','GSTStep6Close.lean':'line 26:42: error: Application type mismatch: The argument','Task33FourPowerPropagationAttempt.lean':'line 20:62: error: Type mismatch','Task4FourPowerMasterAttempt.lean':'line 20:63: error: Application type mismatch: The argument'}
UNRES={'GSTHandwrittenBigNSignedKernel.lean','GSTHandwrittenBigNThreeWorldFactors.lean','GSTPrefixOneCanonicalRectangleProbe.lean','GSTPrefixOnePhaseIncidenceControl.lean','GSTPrefixOneSpacetimeIncidenceControl.lean','GSTResidualOmegaRevival.lean','GSTStep6CloseShellTest.lean'}
TRANS={'GSTStep6CloseTest.lean'}
read_full=set("""GSTHandwrittenBigNSignedKernel GSTHandwrittenBigNThreeWorldFactors GSTHandwrittenChildFirstBig1 GSTHandwrittenHorizontalParentBridge GSTHandwrittenPhysicalNoBig1 GSTHandwrittenPrefixOneLivePackage GSTHypothesisKill GSTInfiniteBadTransport GSTInfiniteCollision GSTInfiniteCoupledLedger GSTInfiniteFourPowerNavigation GSTInfiniteGateTransport GSTNavigationCore GSTPerfectPowerTailNavigation GSTPrefixOneCanonicalRectangleProbe GSTPrefixOneLegacyCorollaries GSTPrefixOneOntologicalEscape GSTPrefixOneSeedCore GSTResidualOmegaRevival GSTResidueSpacetimeScratch GSTSeedOneShift GSTStep6Close GSTStep6CloseShellTest GSTStep6CloseTest GSTStep6CollisionKernel GSTTailFFourthDimension GSTTailFInfiniteRead GSTTailFOneLane GSTTailFProof GSTTailFWorldtraceReplacement GSTTheAct GSTTheActConstruction GSTTowerAxis GSTTowerFire GSTU2DAtomicBridge GSTU2DAtomicSmoke GSTU2DCanonicalPhaseDensity GSTU2DCanonicalShiftedTerminalProbe GSTU2DEventTransport GSTU2DExactCrossingCharge GSTU2DPureDivergence83 GSTU2DSharpCrossingBlock GSTV2InfiniteCore GSTWorldtraceArithmetic GSTWorldtraceMahlerRelativePrecision HorizontalTrapWidthDescentScratch InformationBadTraceScratch InformationCarryWordBridgeScratch InformationDescentScratch InformationFluxScratch InformationForcingScratch InformationGeometryScratch InformationIterationScratch InformationLocalizationScratch InformationQuotientScratch InformationRegenerationScratch InformationStateScratch NavigationResidueCutScratch OriginTransducerScratch Main GSTTactic""".split())
read_full={x+'.lean' for x in read_full}
idx={}
for l in open(S+'index-mechanical.txt'):
    p=l.strip().split('|'); idx[p[0]]=p
def status(f):
    if f in FAIL: return 'FAIL'
    if f in UNRES: return 'UNRESOLVED'
    if f in TRANS: return 'UNRESOLVED*'
    if f=='Main.lean': return 'BUILT'
    return 'PASS'
def imports(f):
    return ', '.join(re.findall(r'^import (\S+)',open(R+f).read(),re.M))
def purpose(f):
    for n in sorted(os.listdir(S)):
        if n.startswith('notes-') and n.endswith('.md'):
            for blk in open(S+n).read().split('\n## '):
                if blk.startswith(f) or blk.startswith('GSTTactic.lean'):
                    if f.split('.')[0] in blk.split('\n')[0]:
                        lines=[x for x in blk.split('\n')[1:] if x.strip()]
                        return lines[0].strip()[:150] if lines else ''
    return ''
H=[]
H.append('# M3 — Lean map of the root files (second half): GSTHandwritten* … Task4FourPowerMasterAttempt*\n')
H.append('Seat M3, Operation 114 session 3. Clone branch astra/operation-114-session3. Compile status from operation-114/reports/COMMAND-CI-ALL-LEAN.md (run 52432806334).\n')
H.append('## Exact batch list\n')
H.append('Primary batch (80 root files sorting after GSTGraphV2*, positions 124–203 of the alphabetical root list; 17,552 lines): ' + ', '.join(batch) + '.\n')
H.append('Annex (23 GSTGraphV2* files, positions 101–123, 6,964 lines; in neither M2\'s batch (1–100) nor the strict "after GSTGraphV2*" reading — covered here by mechanical extraction only, see Appendix B): ' + ', '.join(annex) + '.\n')
H.append('Reading status: files read IN FULL with the Read tool (61 of 80 batch files): ' + str(len(read_full&set(batch))) + '. NOT read in full (mechanical extraction of declarations only, Appendix A): ' + ', '.join(f for f in batch if f not in read_full) + '. The reason is the step budget of this session; a follow-up can read these 16 files plus the 23 annex files from the saved extraction files stmts-batch.txt / stmts-annex.txt.\n')
H.append('No real `sorry` in the batch (the 4 grep hits are inside comments/strings of GSTHypothesisKill.lean and Main.lean); no `native_decide`; no `axiom` declaration. Most files raise `set_option maxRecDepth 1000000` and `maxHeartbeats 10000000–20000000` (far above 10x defaults); GSTResidualOmegaRevival sets `maxHeartbeats 0`.\n')
H.append('\n## A. FILE TABLE\n')
H.append('| File | Lines | Imports | thm/lem | def | struct/ind | sorry | CI status | Purpose |\n|---|---|---|---|---|---|---|---|---|\n')
for f in batch+annex:
    p=idx[f]
    H.append('| %s | %s | %s | %s | %s | %s | %s | %s | %s |\n'%(f,p[1],imports(f)[:120],p[3],p[4],p[5]+p[6],p[7],status(f),purpose(f).replace('|','/')))
H.append('\nLegend: UNRESOLVED = "not checkable until an import is fixed" (CI §4); UNRESOLVED* = imports a FAIL file but absent from the CI list (transitive); BUILT = Main.lean is a build target, not a standalone file. For FAIL files the first error line is in section E.\n')
tot_th=sum(int(idx[f][3]) for f in batch); tot_df=sum(int(idx[f][4]) for f in batch); tot_st=sum(int(idx[f][5])+int(idx[f][6]) for f in batch)
H.append('Batch totals (80 files): %d theorems/lemmas, %d defs/abbrevs/instances, %d structures/inductives = %d declarations; annex (23 files): %d thm, %d def, %d struct/ind.\n'%(tot_th,tot_df,tot_st,tot_th+tot_df+tot_st,sum(int(idx[f][3]) for f in annex),sum(int(idx[f][4]) for f in annex),sum(int(idx[f][5])+int(idx[f][6]) for f in annex)))
H.append('\n## B. PER-FILE DETAIL (curated notes for every file read in full)\n')
for n in ['notes-01-handwritten.md','notes-02-hypothesiskill.md','notes-03-infinite.md','notes-04-navigation-prefixone.md','notes-05-residual-step6.md','notes-06-tailF4th.md','notes-07-tailF-rest.md','notes-08-act-tower.md','notes-09-u2d.md','notes-10-worldtrace.md','notes-11-information.md']:
    H.append(open(S+n).read()+'\n')
H.append('\n### Files read in full but without curated notes (Main.lean, NavigationResidueCutScratch.lean, OriginTransducerScratch.lean)\n')
H.append('- Main.lean (285 lines, 12 imports, BUILT): entry face of the monolith wiring the campaign state: the_monolith_wire (tower_dust_empty ∧ the_act ↔ no Cantorian exponent from 8 on ∧ socket to hTailF ∧ hTailF ↔ even statement), the_construction_wire (feedback-tree escape ↔ tailF), the_blade_wave_wire, the_tower_fire_wire, the_tower_axis_wire, the_worldtrace_wire, the_worldtrace_wire_seven, the_pair_read_wire, the_general_fire_wire, the_descent_engine_wire, the_dust_window_wire, the_worldtrace_mahler_wire (T : WorldtraceMahlerTheory) : WorldtraceMahlerCrown; def main : IO Unit.\n')
H.append('- NavigationResidueCutScratch.lean (148, PASS): gst_canonical_block_unit_mod9S, gst_canonical_block_unit_mod3S (Q t 1 % 3 = 1 -> 4^(3^t) % 3 = 1), gst_canonical_Q4_mod9S (Q t 4 % 9 = 1), gst_canonical_Q13_mod27S (Q s 13 % 27 = 19), gst_canonical_mod27_13_residueS (b ≡ 13 mod 27 -> Q s b % 27 = 19), gst_residue19_is_null_gate2S (R % 27 = 19 -> gstDigitS R 2 = 2 ∧ gstCarryS R 2 = 0); structure GSTCanonicalOriginEnergyS Q (the generic canonical-energy API consumed by GSTNavigationCore).\n')
H.append('- OriginTransducerScratch.lean (170, PASS): origin_navigation_algebraS, origin_digit_recurrenceS (Q t (3u+d) = Q t d + 3 A^d Q (t+1) u), affine_origin_stepS, affine_natural_origin_stepS (consume the least trit: z + m Q t n = r + 3 (z\' + m\' Q (t+1) (n/3))), natural_origin_div3_strictS, gst_phase_one_exactS (A^(3n+1) = 1 + D + 3D(z + A T)), gst_phase_two_exactS, gst_phase_wrap_exactS, gst_phase_low_prefix_bandsS (D ≥ 9: disjoint carry bands).\n')
open(OUT,'w').write(''.join(H))
print('part1 written', sum(len(h) for h in H))
