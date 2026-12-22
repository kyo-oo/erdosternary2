#!/usr/bin/env python3
"""V13 — CROSS-FILE COHERENCE AUDIT of /home/z/my-project/swarm/forge/*.lean
(1) name collisions across forge files (namespaces distinct?)
(2) import graph: acyclic? imports reference real repo modules (HEAD 5dba1ba)?
(3) cross-references: cited theorem/def names in sibling forge files + repo files — exact?
(4) lakefile.toml roots vs actual file names
"""
import re, subprocess, os, sys, json
from collections import defaultdict

FORGE = "/home/z/my-project/swarm/forge"
REPO  = "/home/z/erdosternary2"
HEAD  = "5dba1ba"

def sep(t):
    print("\n" + "=" * 78)
    print("## " + t)
    print("=" * 78)

# ---------------------------------------------------------------- forge files
forge_files = sorted(f for f in os.listdir(FORGE) if f.endswith(".lean"))
forge_mods  = [f[:-5] for f in forge_files]

DECL_RE = re.compile(r'^(?:private\s+|protected\s+|@\[[^\]]*\]\s+)*(def|theorem|structure|inductive|abbrev|instance)\s+([A-Za-z_][A-Za-z0-9_\'!?]*)', re.M)
NS_RE   = re.compile(r'^namespace\s+([A-Za-z0-9_.]+)', re.M)

decls = {}
opens = {}
for f in forge_files:
    mod = f[:-5]
    src = open(os.path.join(FORGE, f)).read()
    d = {}
    for m in DECL_RE.finditer(src):
        kind, name = m.group(1), m.group(2)
        line = src[:m.start()].count("\n") + 1
        d.setdefault(name, (kind, line))
    decls[mod] = d
    opens[mod] = NS_RE.findall(src)

# ---------------------------------------------------------------- (1) collisions
sep("(1) NAME COLLISIONS ACROSS FORGE FILES")
all_names = defaultdict(list)
for mod, d in decls.items():
    for n in d:
        all_names[n].append(mod)
collisions = {n: mods for n, mods in all_names.items() if len(mods) > 1}
for n in sorted(collisions):
    mods = sorted(collisions[n])
    print(f"  COLLISION: {n}  in {mods}")
    for m in mods:
        print(f"      {m}: namespace {opens[m]}  ({decls[m][n][0]} @ line {decls[m][n][1]})")
print(f"  --> {len(collisions)} bare names defined in more than one forge file")
ns_owner = defaultdict(set)
for mod in forge_mods:
    for ns in opens[mod]:
        ns_owner[ns].add(mod)
ns_dupes = {ns: ms for ns, ms in ns_owner.items() if len(ms) > 1}
for ns, ms in sorted(ns_dupes.items()):
    print(f"  NAMESPACE SHARED by multiple forge files: '{ns}' -> {sorted(ms)}")
if not ns_dupes:
    print("  --> every forge namespace is unique (no two forge files share a namespace)")
print("  file vs namespace:")
for mod in forge_mods:
    nss = opens[mod]
    main = nss[-1] if nss else "(ROOT!)"
    flag = "" if main == mod else "   <-- FILE/NS MISMATCH (legal, but noted)"
    print(f"    {mod:26s} namespace {main}{flag}")
    if not nss:
        print("    !!! declares in ROOT namespace")

# ---------------------------------------------------------------- (2) imports
sep("(2) IMPORT GRAPH")
IMP_RE = re.compile(r'^import\s+([A-Za-z0-9_.]+)', re.M)
imports = {}
for f in forge_files:
    src = open(os.path.join(FORGE, f)).read()
    imports[f[:-5]] = IMP_RE.findall(src)

head_files = set(subprocess.run(["git", "-C", REPO, "ls-tree", "--name-only", HEAD],
                                capture_output=True, text=True).stdout.split())
head_lean = {x[:-5] for x in head_files if x.endswith(".lean")}
worktree_lean = {x[:-5] for x in os.listdir(REPO) if x.endswith(".lean")}
origin_main = set(subprocess.run(["git", "-C", REPO, "ls-tree", "--name-only", "origin/main"],
                                 capture_output=True, text=True).stdout.split())
origin_main_lean = {x[:-5] for x in origin_main if x.endswith(".lean")}

print("  imports per forge file (forge-internal edges marked):")
edges = set()
missing_imports = []
for mod in sorted(imports):
    imps = imports[mod]
    internal = [i for i in imps if i in forge_mods]
    external = [i for i in imps if i not in forge_mods]
    for i in internal:
        edges.add((mod, i))
    print(f"    {mod:26s} internal={internal if internal else '[]'}  external={len(external)}")
    for i in external:
        if i in head_lean:
            st = "OK (at HEAD 5dba1ba)"
        elif i in worktree_lean:
            st = "OK (worktree, untracked)"
        elif i in origin_main_lean:
            st = "*** MISSING at HEAD 5dba1ba — exists ONLY on origin/main ***"
        else:
            st = "*** MISSING EVERYWHERE — no such module in repo ***"
        if not st.startswith("OK (at HEAD"):
            print(f"        import {i}: {st}")
            missing_imports.append((mod, i, st))

def has_cycle(graph):
    WHITE, GRAY, BLACK = 0, 1, 2
    color = {n: WHITE for n in graph}
    def dfs(u, stack):
        color[u] = GRAY
        for v in graph.get(u, []):
            if color.get(v) == GRAY:
                return stack + [v]
            if color.get(v) == WHITE and v in graph:
                c = dfs(v, stack + [v])
                if c: return c
        color[u] = BLACK
        return None
    for n in graph:
        if color[n] == WHITE:
            c = dfs(n, [n])
            if c: return c
    return None

g = defaultdict(list)
for mod in forge_mods:
    for i in imports.get(mod, []):
        if i in forge_mods:
            g[mod].append(i)
cyc = has_cycle(g)
print(f"\n  forge->forge edges: {sorted(edges) if edges else 'NONE — no forge file imports a sibling forge file'}")
print(f"  cycle check: {'CYCLE: ' + ' -> '.join(cyc) if cyc else 'NONE — trivially acyclic (zero internal edges)'}")

print("  reverse check: do repo-root worktree files import forge modules?")
rev = 0
for f in sorted(worktree_lean):
    p = os.path.join(REPO, f + ".lean")
    if f in head_lean:
        continue
    try:
        src = open(p).read()
    except Exception:
        continue
    for i in IMP_RE.findall(src):
        if i in forge_mods:
            print(f"    {f}.lean imports forge module {i}")
            rev += 1
print(f"    -> {rev} reverse edges (expected 0: forge files are leaves)")

# ---------------------------------------------------------------- (4) lakefile
sep("(4) LAKEFILE.TOML ROOTS vs ACTUAL FILES")
import tomllib
with open(os.path.join(REPO, "lakefile.toml"), "rb") as fh:
    lake = tomllib.load(fh)
roots = []
for lib in lake.get("lean_lib", []):
    roots += [(lib["name"], r) for r in lib.get("roots", [])]
bad = []
for libname, r in roots:
    if r in head_lean:
        st = "OK (at HEAD)"
    elif r in worktree_lean:
        st = "OK (worktree, untracked — not committed)"
    else:
        st = "*** MISSING — NO SUCH FILE ***"
        bad.append((libname, r))
    if "OK (at HEAD)" not in st:
        print(f"    root '{r}' (lib {libname}): {st}")
print(f"  total roots: {len(roots)}; roots NOT present as committed files: {len(bad)}")
for libname, r in bad:
    print(f"    BROKEN ROOT: {r} (lib {libname})")

diff = subprocess.run(["git", "-C", REPO, "diff", HEAD, "--", "lakefile.toml"],
                      capture_output=True, text=True).stdout
added = [l[1:].strip().strip('",') for l in diff.splitlines()
         if l.startswith("+") and 'GST' in l]
print(f"  lakefile edited vs HEAD 5dba1ba: {'YES (uncommitted)' if diff else 'NO'}")
for a in added:
    print(f"    + root '{a}'  file exists in worktree: {a in worktree_lean}   committed at HEAD: {a in head_lean}")
missing_new = [a for a in added if a not in worktree_lean]
print(f"  added roots: {len(added)}; with no matching file: {missing_new}")

# ---------------------------------------------------------------- (3) cross-refs
sep("(3) CROSS-REFERENCES: cited names vs target files")

def repo_decl_lines(path):
    try:
        src = open(path).read()
    except FileNotFoundError:
        return {}
    out = {}
    for m in DECL_RE.finditer(src):
        out.setdefault(m.group(2), src[:m.start()].count("\n") + 1)
    return out

CITES = [
    ("GSTClassKernelDispatch", "pow4_mod_window_class", "GSTShadowGap"),
    ("GSTClassKernelDispatch", "digit3_mod_window",      "GSTShadowGap"),
    ("GSTClassKernelDispatch", "four_pow_129_mod",       "GSTClimbInfiniteFamily"),
    ("GSTClassKernelDispatch", "separated_of_dirty_digit","GSTShadowSeparationAttack"),
    ("GSTClassKernelDispatch", "survivor_table7_receipt","GSTShadowPerfectTree"),
    ("GSTClassKernelDispatch", "survivor7_count_receipt","GSTShadowPerfectTree"),
    ("GSTClassKernelDispatch", "killed7_count_receipt", "GSTShadowPerfectTree"),
    ("GSTClassKernelDispatch", "level_seven_reach",     "GSTShadowPerfectTree"),
    ("GSTClassKernelDispatch", "shadow_two_children",    "GSTShadowPerfectTree"),
    ("GSTClassKernelDispatch", "shadow_perfect_binary_tree","GSTShadowPerfectTree"),
    ("GSTClassKernelDispatch", "survivorTable7",         "GSTShadowPerfectTree"),
    ("GSTClassKernelDispatch", "survivor7",              "GSTShadowPerfectTree"),
    ("GSTClassKernelDispatch", "EternallyShadowed",      "GSTShadowGapReceipt"),
    ("GSTAnchorDescent", "pair_law",                     "GSTClimbInfiniteFamily"),
    ("GSTAnchorDescent", "prefaced_window_law",          "GSTClimbInfiniteFamily"),
    ("GSTAnchorDescent", "every_row_is_read",           "GSTClimbInfiniteFamily"),
    ("GSTAnchorDescent", "THE_REMAINING_CONTENT",        "GSTShadowGapReceipt"),
    ("GSTAnchorDescent", "comparator_iff_even_digit_two","GSTShadowGapReceipt"),
    ("GSTAnchorDescent", "pow4_three_pow_unit",          None),
    ("GSTAnchorDescent", "tower_candidate_wall",        None),
    ("GSTAnchorDescent", "powMod",                      None),
    ("GSTAnchorDescent", "noTernaryTwo",                None),
    ("GSTAnchorDescent", "digit3",                      None),
    ("GSTDropLaw", "pow4_three_power_lte_exact",        None),
    ("GSTDropLaw", "lteCoeff_mod3_one",                 None),
    ("GSTDropLaw", "shadow_child_top",                  "GSTShadowPerfectTree"),
    ("GSTDropLaw", "pow4_exponent_trit_lift_digit",     None),
    ("GSTDropLaw", "shadow_count_exact",                "GSTShadowGap"),
    ("GSTDropLaw", "survivorClasses",                   "GSTShadowSeparationAttack"),
    ("GSTDropLaw", "eternally_shadowed_iff_no_digit_two","GSTShadowGapReceipt"),
    ("GSTDropLaw", "EternallyShadowed",                 "GSTShadowGapReceipt"),
    ("GSTDropLaw", "lteCoeff",                          "GSTCanonicalTailLTE"),
    ("GSTNegativeLane", "digit3_shift",                 "GSTShadowGap"),
    ("GSTNegativeLane", "digit3_mod_window",            "GSTShadowGap"),
    ("GSTNegativeLane", "pow4_mod_window_class",        "GSTShadowGap"),
    ("GSTNegativeLane", "pow4_generator_surj",         "GSTShadowGap"),
    ("GSTNegativeLane", "EternallyShadowed",            "GSTShadowGapReceipt"),
    ("GSTNegativeLane", "eternally_shadowed_iff_no_digit_two","GSTShadowGapReceipt"),
    ("GSTNegativeLane", "THE_REMAINING_CONTENT",        "GSTShadowGapReceipt"),
    ("GSTNegativeLane", "shadow_zero",                  "GSTShadowExhibited"),
    ("GSTNegativeLane", "shadow_one",                   "GSTShadowExhibited"),
    ("GSTNegativeLane", "shadow_four",                   "GSTShadowExhibited"),
    ("GSTNegativeLane", "not_shadow_two",               "GSTShadowExhibited"),
    ("GSTNegativeLane", "not_shadow_three",             "GSTShadowExhibited"),
    ("GSTNegativeLane", "pow4_three_power_lte_exact",   None),
    ("GSTNegativeLane", "lteCoeff_mod3_one",           None),
    ("GSTParityStaircase", "omega_observed_digit",      "GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "omega_lteCoeff_stable",     "GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "omega_sheet_digit",         "GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "omega_tower_level_digit_two","GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "omega_tripling_digit_transfer","GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "omega_cut_certificate",     "GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "omega_level2_digit_two",    "GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "omega_cut_word_full",      "GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "omega_expcycle_period729",  "GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "omega_survivor_two_children","GSTGraphV2OmegaWaveLaw"),
    ("GSTParityStaircase", "pin_of_113",                "GSTClimbInfiniteFamily"),
    ("GSTParityStaircase", "pin_of_113'",               "GSTClimbInfiniteFamily"),
    ("GSTParityStaircase", "four_pow_174_mod",          "GSTClimbInfiniteFamily"),
    ("GSTParityStaircase", "four_pow_129_mod",          "GSTClimbInfiniteFamily"),
    ("GSTParityStaircase", "tower_dust_empty",          "GSTClimbInfiniteFamily"),
    ("GSTParityStaircase", "never_firing_fire_deepA",   "GSTClimbInfiniteFamily"),
    ("GSTParityStaircase", "never_firing_fire_deepB",   "GSTClimbInfiniteFamily"),
    ("GSTParityStaircase", "lteCoeff",                 "GSTFourPowerDirectResidue"),
    ("GSTQuietAutomaton", "carry4",                     "GSTCanonicalSevenAxisBridge"),
    ("GSTQuietAutomaton", "digit3",                     "GSTCanonicalSevenAxisBridge"),
    ("GSTQuietAutomaton", "digit3_mul_four_exact",      "GSTCanonicalSevenAxisBridge"),
    ("GSTQuietAutomaton", "carry4_forward_exact",       "GSTCanonicalSevenAxisBridge"),
    ("GSTQuietAutomaton", "canonical_cell_exact",       "GSTCanonicalSevenAxisBridge"),
    ("GSTQuietAutomaton", "nextCarry",                  "GSTCanonicalSevenAxisBridge"),
    ("GSTQuietAutomaton", "outDigit",                   "GSTCanonicalSevenAxisBridge"),
    ("GSTQuietAutomaton", "stripQuotient",              "GSTFinalPurePowerResidueTransplant"),
    ("GSTQuietAutomaton", "carryWord_eq_stripQuotient", "GSTFinalPurePowerResidueTransplant"),
    ("GSTQuietAutomaton", "stripQuotient_succ_div4",    "GSTFinalPurePowerResidueTransplant"),
    ("GSTQuietAutomaton", "gst_no22_nine_power_boundS", "BadLanguageMagnitudeScratch"),
    ("GSTQuietLaws", "shadow_below_eight",              "GSTShadowExhibited"),
    ("GSTQuietLaws", "crown_of_shadow_set",             "GSTShadowExhibited"),
    ("GSTQuietLaws", "survivor7",                       "GSTShadowPerfectTree"),
    ("GSTQuietLaws", "survivorTable7",                  "GSTShadowPerfectTree"),
    ("GSTQuietLaws", "shadow_perfect_binary_tree",      "GSTShadowPerfectTree"),
    ("GSTSeamLift", "gst_navigation_witness_all_of_residual", "ErdosTernary2"),
    ("GSTSeamLift", "GSTResidualNavigationLift",        "ErdosTernary2"),
    ("GSTSeamLift", "GSTResidualBoundary",              "ErdosTernary2"),
    ("GSTSeamLift", "gstOmega",                         "ErdosTernary2"),
    ("GSTSeamLift", "gst_omega_universal_equation",     "ErdosTernary2"),
    ("GSTSeamLift", "gst_omega_descent_succ",           "ErdosTernary2"),
    ("GSTSeamLift", "gst_omega_paradoxEnergy_succ",     "ErdosTernary2"),
    ("GSTSeamLift", "GSTOriginClosed",                 "ErdosTernary2"),
    ("GSTSeamLift", "c_mod81_stable",                   "ErdosTernary2"),
    ("GSTSeamLift", "c_mod243_stable",                  "ErdosTernary2"),
    ("GSTSeamLift", "gst_navigation_constant_s1_cut_b2_large","ErdosTernary2"),
    ("GSTSeamLift", "GSTBadPair",                      "ErdosTernary2"),
    ("GSTSeamLift", "gst_omega_parent_projection",      "ErdosTernary2"),
    ("GSTSeamLift", "gst_navigation_affine_product_state","ErdosTernary2"),
    ("GSTSeamLift", "gstNavigationConstant",            "ErdosTernary2"),
    ("GSTSeamLift", "gstAffineMulCarry",                "ErdosTernary2"),
    ("GSTSeamLift", "gstCarry",                         "ErdosTernary2"),
    ("GSTSeamLift", "gstDigit",                         "ErdosTernary2"),
    ("GSTSeamLift", "gstNavigationWitness",             "ErdosTernary2"),
    ("GSTSeamLift", "gstNavigationWitness_iff_not_badTrace","ErdosTernary2"),
    ("GSTSeamLift", "lte_identity",                    "ErdosTernary2"),
    ("GSTSeamLift", "cascade_universal",               "ErdosTernary2"),
    ("GSTSeamLift", "omegaShadowTailF",                "ErdosTernary2"),
    ("GSTSeamLift", "c",                               None),
    ("GSTSixExclusions", "c",                          "GSTTowerFire"),
    ("GSTSixExclusions", "GhostRay",                   "GSTGhostRayExclusion"),
    ("GSTSixExclusions", "MahlerSharp",                 "GSTWorldtraceMahlerRelativePrecision"),
    ("GSTSixExclusions", "ResidualGhostCompression",   "GSTWorldtraceMahlerRelativePrecision"),
    ("GSTSixExclusions", "the_act_iff_no_cantorian",    "GSTTheAct"),
    ("GSTSixExclusions", "modular_check_base",          "GSTTheAct"),
    ("GSTSixExclusions", "full_erdos_of_the_act",       "GSTTheAct"),
    ("GSTSixExclusions", "noTernaryTwo",                None),
    ("GSTSixExclusions", "ghost_lock_thin",             "GSTHypothesisKill@origin/main"),
    ("GSTSixExclusions", "lte_cube_law",               "GSTHypothesisKill@origin/main"),
    ("GSTSixExclusions", "wave_word_freeze",            "GSTHypothesisKill@origin/main"),
    ("GSTUSTARSpine", "lteCoeff_step_mod",             "GSTNavigationUnitTail"),
    ("GSTUSTARSpine", "lteCoeff_mod243",               "GSTNavigationUnitTail"),
    ("GSTUSTARSpine", "pow4_three_power_lte_exact",    None),
    ("GSTUSTARSpine", "eternally_shadowed_iff_no_digit_two","GSTShadowGapReceipt"),
    ("GSTUSTARSpine", "v3",                            None),
    ("GSTUSTARSocket", "CantorianPower",               "GSTClimbInfiniteFamily"),
    ("GSTUSTARSocket", "survivorTable7",                "GSTShadowPerfectTree"),
    ("GSTUSTARSocket", "survivor7",                     "GSTShadowPerfectTree"),
    ("GSTUSTARSocket", "shadow_child_top",             "GSTShadowPerfectTree"),
    ("GSTUSTARSocket", "EternallyShadowed",            "GSTShadowGapReceipt"),
    ("GSTUSTARSocket", "THE_REMAINING_CONTENT",        "GSTShadowGapReceipt"),
    ("GSTUSTARSocket", "MahlerSharp",                  "GSTWorldtraceMahlerRelativePrecision"),
    ("GSTUSTARSocket", "ResidualGhostCompression",     "GSTWorldtraceMahlerRelativePrecision"),
    ("GSTUSTARSocket", "c_mod243_stable",              "ErdosTernary2"),
    ("GSTUSTARSocket", "lteCoeff_step_mod",            "GSTNavigationUnitTail"),
    ("GSTUSTARSocket", "noTernaryTwo",                 None),
]

repo_cache = {}
mismatches = []
for citing, name, target in CITES:
    if target and target.endswith("@origin/main"):
        mod = target.split("@")[0]
        src = subprocess.run(["git", "-C", REPO, "show", f"origin/main:{mod}.lean"],
                             capture_output=True, text=True).stdout
        found = re.search(r'^(?:private\s+)?(?:def|theorem|structure|inductive|abbrev)\s+' + re.escape(name) + r'\b', src, re.M)
        print(f"  [{citing}] {name} <- {target}: {'FOUND on origin/main' if found else 'NOT on origin/main either'} (NOT at HEAD 5dba1ba)")
        if not found:
            mismatches.append((citing, name, target))
        continue
    if target is None:
        hits = []
        for f in sorted(head_lean):
            if f not in repo_cache:
                repo_cache[f] = repo_decl_lines(os.path.join(REPO, f + ".lean"))
            if name in repo_cache[f]:
                hits.append((f, repo_cache[f][name]))
        if not hits:
            print(f"  [{citing}] {name}: NOT FOUND anywhere in repo root files  *** MISMATCH ***")
            mismatches.append((citing, name, "repo-wide"))
        elif len(hits) == 1:
            print(f"  [{citing}] {name}: OK (repo-wide, {hits[0][0]}.lean:{hits[0][1]})")
        else:
            print(f"  [{citing}] {name}: found in {len(hits)} files: {hits[:4]}")
    else:
        d = repo_decl_lines(os.path.join(REPO, target + ".lean"))
        if name in d:
            print(f"  [{citing}] {name} <- {target}.lean: OK (line {d[name]})")
        else:
            print(f"  [{citing}] {name} <- {target}.lean: NOT FOUND  *** MISMATCH ***")
            mismatches.append((citing, name, target + ".lean"))

sep("(3b) SIBLING-FORGE CITATIONS")
SIB = [
    ("GSTParityStaircase", "head1Row",        "GSTSixExclusions"),
    ("GSTParityStaircase", "head4Row",        "GSTSixExclusions"),
    ("GSTParityStaircase", "ThinSolution",    "GSTSixExclusions"),
    ("GSTParityStaircase", "fires_mm7_head1", "GSTSixExclusions"),
    ("GSTParityStaircase", "fires_mm1_head4", "GSTSixExclusions"),
    ("GSTParityStaircase", "kj_class_kernel_fires", "GSTClassKernelDispatch"),
]
for citing, name, target in SIB:
    ok = name in decls.get(target, {})
    print(f"  [{citing}] {name} <- forge/{target}.lean: {'OK (line %d)' % decls[target][name][1] if ok else '*** NOT FOUND ***'}")
    if not ok:
        mismatches.append((citing, name, "forge/" + target))

sep("(3c) STALE FILE-NAME CITATIONS IN DOCSTRINGS")
STALE = [
    ("GSTParityStaircase.lean", "A23RefutationFamilyDead.lean"),
    ("GSTParityStaircase.lean", "GSTMahlerSixExclusions.lean"),
]
for f, cite in STALE:
    src = open(os.path.join(FORGE, f)).read()
    n = src.count(cite)
    forge_has = os.path.exists(os.path.join(FORGE, cite))
    swarm_has = os.path.exists(os.path.join("/home/z/my-project/swarm", cite))
    repo_has  = os.path.exists(os.path.join(REPO, cite))
    print(f"  {f} cites '{cite}' {n}x")
    print(f"     exists in forge/: {forge_has} | old draft in swarm/: {swarm_has} | in repo root: {repo_has}")

sep("SUMMARY JSON")
print(json.dumps({
    "collisions_across_forge_files": {n: sorted(collisions[n]) for n in sorted(collisions)},
    "namespace_shared": sorted(ns_dupes),
    "forge_internal_import_edges": sorted(edges),
    "import_graph_acyclic": cyc is None,
    "missing_imports": missing_imports,
    "broken_lakefile_roots": [r for _, r in bad],
    "xref_mismatches": mismatches,
}, indent=1, default=str))
