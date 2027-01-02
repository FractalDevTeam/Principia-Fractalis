#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
THE citation gate. One instrument: it resolves every Lean name the book
cites, against every corpus the book legitimately cites, and reports what
accounts for each one.

Supersedes (folded in, 2026-12-09): the v2-v5 per-chapter gate, plus the
one-day scripts `citation_triage.py` and `citation_residue_disclosed.py`.
The scanner lives in `lean_index.py` and is shared with nothing else now.

WHY "UNRESOLVED" WAS THE WRONG QUESTION. The old gate had two buckets --
resolves, or does not -- so a citation the book makes CORRECTLY and on
purpose, naming a symbol in order to report that the symbol is gone, landed
in the same bucket as a citation that is simply wrong. 137 "unresolved" was
mostly the former. The classes below each carry EVIDENCE, and the only
number that means a defect is UNACCOUNTED.

CLASSES, in the order they are tried:
  FILE       a filename or data artefact, or a Python module path
  CI         a workflow key or a commit range quoted from CI
  FRAGMENT   a binder/suffix fragment, or a LaTeX-split token
  PF L4L MLIB DEP CORE COQ   an exact declaration in that corpus
  STRUCT     a namespace, module or directory
  PY         a Python declaration or module in this repo
  TERM       `v.field` -- a projection, not a declaration name. Evidence:
             which structure field, and what the base is.
  ABSENCE    the citing passage states the name does not exist / was
             deleted / was retired. Evidence: the disclosing phrase, plus a
             git pickaxe saying whether it ever existed.
  STEM       the distinguishing part of a real module or declaration name,
             matched at a component boundary. Evidence: the full name.
  UNACCOUNTED  nothing above. THIS is the defect list, and it must be empty.

CONTROLS. The run is VOID unless every one passes, and they pin each class
to a known positive plus two negative probes that must stay UNACCOUNTED --
without those, a permissive STEM rule would quietly absorb real defects.
"""
import io, os, re, sys, glob, json, subprocess, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean_index import scan

# TREE PARITY, 2027-01-01. These were hardcoded to the 2026-11-20 trees, so this gate
# reported UNACCOUNTED = 0 against a book that is not the shipping manuscript: 37 chapters
# against the live 36, ch09 at 769 lines against 1,045, newest file 2026-12-20. Re-pointed
# at the live book the same run reports 31 UNACCOUNTED with every control still passing.
# The totals were byte-identical across three weeks of editing, and nothing in the output
# revealed which tree had been read -- so the paths are now overridable AND printed.
#
# LEAN deliberately still points at the 2026-11-20 tree: the `compiled` column needs built
# modules and the live tree carries 10,930 sources with no .lake at all. Point LEAN at the
# live tree as soon as it is built.
#
# CORRECTION, 2027-01-01. An earlier version of this comment said the two source sets
# "differ by exactly one file, IntervalArithmetic.lean, present there and absent from
# live", implying a dangling citation in ch34A and appI. That was wrong.
# PF/IntervalArithmetic.lean IS live -- 600 lines, 0 axiom, 0 sorry, 33 theorem/lemma,
# imported by 56 live modules. The legion tree additionally carries a ROOT-LEVEL DUPLICATE
# and a .before-signfix backup; a `find -printf '%P'` diff lists paths relative to each
# root, so the root copy and the PF/ copy compared as different files and a dead
# duplicate's absence was read as the module's. ch34A:2424 states the true position
# exactly -- "the last project axioms in the tree stood in a single root module that
# nothing imported, and they are gone: what the tree needed from them is proved as
# theorems, with no axioms, in PF/IntervalArithmetic.lean" -- so the file that is absent
# is precisely the one the book says was removed. The permissiveness is therefore inert:
# a duplicate nothing imports, plus an editor backup.
PUSH = os.environ.get('PF_GATE_BOOK_TREE', '/home/xluxx/pf-clean-20261225')
LEAN = os.environ.get('PF_GATE_LEAN_TREE', '/home/xluxx/pf-legion-20261120/PF_Lean4_Code')
PKGS = os.path.join(LEAN, '.lake/packages')
BOOK = os.path.join(PUSH, 'Principia_Fractalis_master_folder')
BUILD = os.path.join(LEAN, '.lake/build/lib/lean/PF')

def _newest(d, *exts):
    """Newest mtime under d, as a date string -- so a stale tree announces itself."""
    import time
    best = 0
    for root, dirs, files in os.walk(d):
        dirs[:] = [x for x in dirs if x not in ('.git', '.lake')]
        for fn in files:
            if exts and not fn.endswith(exts):
                continue
            if '.pre-' in fn:
                continue
            try:
                m = os.path.getmtime(os.path.join(root, fn))
            except OSError:
                continue
            if m > best:
                best = m
    return time.strftime('%Y-%m-%d', time.localtime(best)) if best else 'EMPTY'

print('### TREES READ  (override with PF_GATE_BOOK_TREE / PF_GATE_LEAN_TREE)')
print('  BOOK  %-52s newest .tex  %s' % (BOOK, _newest(BOOK, '.tex')))
print('  LEAN  %-52s newest .lean %s' % (LEAN, _newest(LEAN, '.lean')))
print('  BUILD %-52s %s' % (BUILD, 'present' if os.path.isdir(BUILD) else 'MISSING'))
if not os.path.isdir(BOOK):
    sys.exit('GATE VOID: book tree %s does not exist' % BOOK)
print()

# ----------------------------------------------------------------- extraction
TOKENCMD = re.compile(r'\\(?:texttt|lstinline|lean|leanname)\s*\{')
BREAKMACROS = re.compile(r'\\(?:allowbreak|-|/|discretionary)(?:\{\})?')
SHAPED = re.compile(r'^[A-Za-z_][A-Za-z0-9_.\'\u2080-\u2089]*$')
SKIP = set('''sorry True False Prop Type propext Quot.sound Classical.choice
native_decide decide rfl simp norm_num linarith sorryAx ofReduceBool Iff.rfl
Eq.refl trivial Iff.intro And.intro Or.inl Or.inr Exists.intro congrArg
congrFun Nat.rec Classical.em funext propext.symm omega ring ring_nf
field_simp nlinarith positivity aesop exact? norm_cast push_cast gcongr
bound'''.split())
FILEEXT = ('.lean', '.csv', '.json', '.md', '.c', '.ccl', '.txt', '.cff',
           '.tex', '.py', '.sh', '.yml', '.toml', '.pdf', '.v', '.olean',
           '.log', '.png', '.bib')
PYPREFIX = ('principia_fractalis.', 'mpmath.', 'mp.', 'numpy.', 'scipy.')
GITREV = re.compile(r'^[0-9a-f]{6,40}(\.\.[A-Za-z0-9_^~]+)?$')
CIKEY = re.compile(r'^(github\.|runs?-on|reviewDecision|needs\.|steps\.|jobs\.)')
DISCLOSE = re.compile(
    r'delet|retir|removed|no longer|does not exist|do not exist|'
    r'no such declaration|never existed|withdraw|gravestone|'
    r'corrected 20|not formalis|not formaliz|occurs nowhere|'
    r'framework-defined|should not be cited|re-specification|'
    r'unexecutable|was located|absence of|claimed one|'
    r'neither name exists|not a mathlib declaration|'
    r'no bridge of the form|does not have', re.I)


def extract(txt):
    """yields (normalised token, char offset)"""
    for m in TOKENCMD.finditer(txt):
        i, depth = m.end(), 1
        while i < len(txt) and depth:
            ch = txt[i]
            if ch == '{':
                depth += 1
            elif ch == '}':
                depth -= 1
                if not depth:
                    break
            i += 1
        body = txt[m.end():i]
        if not (3 <= len(body) <= 400):
            continue
        t = BREAKMACROS.sub('', body).replace('{}', '')
        t = t.replace('\\_', '_').replace('\\', '').strip()
        if not SHAPED.match(t) or t in SKIP:
            continue
        if '.' not in t and '_' not in t and not re.search(r'[a-z][A-Z]', t):
            continue
        yield t, m.start()


# ------------------------------------------------------------------- indexes
COQDECL = re.compile(
    r'^\s*(?:Theorem|Lemma|Definition|Fixpoint|Inductive|Record|Corollary|'
    r'Proposition|Example|Axiom|Parameter|Module|Notation|Instance|Class)\s+'
    r'([A-Za-z_][A-Za-z0-9_\'.]*)')
PYDECL = re.compile(r'^\s*(?:def|class)\s+([A-Za-z_][A-Za-z0-9_]*)')
PYVAR = re.compile(r'^\s*([a-z_][A-Za-z0-9_]*)\s*=')
FIELDLINE = re.compile(r'^\s{2,}([A-Za-z_][A-Za-z0-9_\']*)\s*:(?!=)')
BINDER = re.compile(r'[(\{]\s*([a-zA-Z_][A-Za-z0-9_\']*)\s*:')


def scan_coq(base):
    names, mods = set(), set()
    if not os.path.isdir(base):
        return names, mods
    for root, dirs, files in os.walk(base):
        dirs[:] = [d for d in dirs if d != '.git']
        for fn in files:
            if not fn.endswith('.v'):
                continue
            mods.add(fn)
            mods.add(fn[:-2])
            try:
                fh = io.open(os.path.join(root, fn), encoding='utf-8',
                             errors='replace')
            except Exception:
                continue
            for ln in fh:
                m = COQDECL.match(ln)
                if m:
                    names.add(m.group(1))
    return names, mods


def scan_py(base):
    names, mods = set(), set()
    for root, dirs, files in os.walk(base):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git', 'node_modules',
                                                '__pycache__', 'vendor')]
        for fn in files:
            if not fn.endswith('.py'):
                continue
            mods.add(fn)
            mods.add(fn[:-3])
            try:
                txt = io.open(os.path.join(root, fn), encoding='utf-8',
                              errors='replace').read()
            except Exception:
                continue
            for ln in txt.split('\n'):
                m = PYDECL.match(ln)
                if m:
                    names.add(m.group(1))
                m = PYVAR.match(ln)
                if m:
                    names.add(m.group(1))
    return names, mods


def lean_extras(base):
    """module basenames, structure fields and binder names under a tree"""
    basenames, fields, binders = set(), set(), set()
    if not os.path.isdir(base):
        return basenames, fields, binders
    for root, dirs, files in os.walk(base):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
        for fn in files:
            if not fn.endswith('.lean'):
                continue
            basenames.add(fn[:-5])
            try:
                txt = io.open(os.path.join(root, fn), encoding='utf-8',
                              errors='replace').read()
            except Exception:
                continue
            for ln in txt.split('\n'):
                m = FIELDLINE.match(ln)
                if m:
                    fields.add(m.group(1))
            for m in BINDER.finditer(txt):
                binders.add(m.group(1))
    return basenames, fields, binders


def all_files_excluding_codex(base):
    """repo file names minus codex/ -- the gate must not read its own source"""
    out, dirs_ = set(), set()
    for root, dirs, files in os.walk(base):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git',
                                                'node_modules', 'codex')]
        for d in dirs:
            dirs_.add(d)
        for fn in files:
            out.add(fn)
            out.add(os.path.splitext(fn)[0])
    return out, dirs_


def all_files(base):
    out, dirs_ = set(), set()
    for root, dirs, files in os.walk(base):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git', 'node_modules')]
        for d in dirs:
            dirs_.add(d)
        for fn in files:
            out.add(fn)
            out.add(os.path.splitext(fn)[0])
    return out, dirs_


sys.stderr.write('indexing...\n')
pf, pf_ns, pf_mod = scan(LEAN, 'PF', True)
l4l, l4l_ns, l4l_mod = scan(PUSH, 'PF_Lean4Lean', False)
ml, ml_ns, ml_mod = scan(PKGS + '/mathlib', 'Mathlib', False)
dep, dep_ns, dep_mod = collections.defaultdict(dict), set(), set()
for pkg, sub in (('batteries', 'Batteries'), ('aesop', 'Aesop'), ('Qq', 'Qq'),
                 ('plausible', 'Plausible'), ('Cli', 'Cli'),
                 ('importGraph', 'ImportGraph'),
                 ('proofwidgets', 'ProofWidgets'),
                 ('LeanSearchClient', 'LeanSearchClient')):
    a, b, c = scan(os.path.join(PKGS, pkg), sub, False)
    dep.update(a)
    dep_ns |= b
    dep_mod |= c
tcf = os.path.join(LEAN, 'lean-toolchain')
tc = io.open(tcf).read().strip() if os.path.exists(tcf) else ''
cands = ([('/home/xluxx/.elan/toolchains/leanprover--lean4---%s/src/lean'
           % tc.split(':')[-1])] if tc else [])
cands += sorted(glob.glob('/home/xluxx/.elan/toolchains/*/src/lean'))
coredir = next((c for c in cands if os.path.isdir(c)), None)
core, core_ns, core_mod = collections.defaultdict(dict), set(), set()
if coredir:
    for sub in ('Init', 'Std', 'Lean'):
        a, b, c = scan(coredir, sub, False)
        core.update(a)
        core_ns |= b
        core_mod |= c
coq, coq_mod = scan_coq(os.path.join(PUSH, 'PF_Coq_Code'))
py, py_mod = scan_py(PUSH)
basenames, fields, binders = lean_extras(os.path.join(LEAN, 'PF'))
b2, f2, n2 = lean_extras(os.path.join(PUSH, 'PF_Lean4Lean'))
basenames |= b2
fields |= f2
binders |= n2
files, dirs = all_files(PUSH)
datafiles, _ = all_files_excluding_codex(PUSH)

# Keys of the numerics layer: a QUOTED string in .json/.py is a data field,
# which is narrow on purpose -- indexing every identifier in the Python layer
# would absorb anything.
DATAKEYS = set()
_qk = re.compile(r'["\']([A-Za-z_][A-Za-z0-9_]{3,})["\']')
for _root, _dirs, _files in os.walk(PUSH):
    _dirs[:] = [d for d in _dirs if d not in ('.lake', '.git', 'node_modules',
                                              '__pycache__', 'codex')]
    for _fn in _files:
        if not _fn.endswith(('.json', '.py', '.csv')):
            continue
        try:
            _t = io.open(os.path.join(_root, _fn), encoding='utf-8',
                         errors='replace').read()
        except Exception:
            continue
        for _m in _qk.finditer(_t):
            DATAKEYS.add(_m.group(1))
EXTERNAL = re.compile(r'Einstein Toolkit|CCTK|\bthorn\b|interface\.ccl|'
                      r'Cactus|SpEC|einsteintoolkit', re.I)

STRUCTS = (pf_ns | pf_mod | l4l_ns | l4l_mod | ml_ns | ml_mod | dep_ns
           | dep_mod | core_ns | core_mod | coq_mod | dirs)
DECLS = set(pf) | set(l4l) | set(ml) | set(dep) | set(core) | coq
# STEM haystack: real module basenames and real declaration names
# STEM haystack: real Lean module basenames, real declaration names, and
# real FILE stems (a cited data-run name is the stem of its .json).
# The file half of the pool excludes codex/: those are this gate's own
# scripts and outputs, and a gate that can read its own source accounts for
# anything. `datafiles` is the repo minus codex/.
HAYSTACK = sorted(basenames | {d for d in DECLS if len(d) >= 8}
                  | {f for f in datafiles if len(f) >= 8})
SIZES = dict(PF=len(pf), L4L=len(l4l), MLIB=len(ml), DEP=len(dep),
             CORE=len(core), COQ=len(coq), PY=len(py), FIELDS=len(fields),
             BASENAMES=len(basenames), FILES=len(files),
             DATAKEYS=len(DATAKEYS), STEMPOOL=len(HAYSTACK))
sys.stderr.write('index sizes: %s\n' % json.dumps(SIZES))

_PICKCACHE = {}


def pickaxe(tok):
    if tok in _PICKCACHE:
        return _PICKCACHE[tok]
    try:
        r = subprocess.run(['git', '-C', PUSH, 'log', '-S', tok, '--oneline',
                            '-1', '--', 'PF_Lean4_Code', 'PF_Coq_Code',
                            'PF_Lean4Lean'],
                           capture_output=True, text=True, timeout=180)
        out = r.stdout.strip().split('\n')[0][:60] if r.stdout.strip() else ''
    except Exception:
        out = '(pickaxe unavailable)'
    _PICKCACHE[tok] = out
    return out


def stem_of(tok):
    """the full name whose distinguishing part this token is, or None.

    Matched only at a component boundary -- start of the name, after an
    underscore, or at a CamelCase hump -- so `Towers` does not match
    `AlphaPowerTowers` but `AlphaPowerTowers` matches
    `MinimalRigidityForcesAlphaPowerTowers`.
    """
    if len(tok) < 8 or '.' in tok:
        return None
    best = None
    for name in HAYSTACK:
        i = name.find(tok)
        while i >= 0:
            if i == 0 or name[i - 1] == '_' or (
                    name[i - 1].islower() and tok[0].isupper()):
                if best is None or len(name) < len(best):
                    best = name
                break
            i = name.find(tok, i + 1)
    return best


def disclosure(txt, off):
    """the disclosing phrase around THIS citation, or None.

    Taken around the citation's own offset. An earlier version searched for
    the normalised token inside the raw LaTeX, where every such name is
    written with `\\_` and `\\allowbreak{}`; it matched nothing and
    reported fourteen correctly-disclosed retirements as defects.
    """
    if off is None:
        a, b = 0, len(txt)
    else:
        a, b = max(0, off - 420), min(len(txt), off + 420)
    win = txt[a:b]
    d = DISCLOSE.search(win)
    if not d:
        return None
    return re.sub(r'\s+', ' ', win[max(0, d.start() - 60):d.end() + 100])


def classify(tok, txt, off=None):
    if tok.endswith(FILEEXT) or tok.startswith(PYPREFIX):
        return 'FILE', 'filename or data artefact'
    if GITREV.match(tok) or CIKEY.match(tok):
        return 'CI', 'workflow key or commit range'
    if tok.startswith('_') or tok.endswith('.'):
        return 'FRAGMENT', 'binder/suffix fragment or LaTeX-split token'
    for nm, idx in (('PF', pf), ('L4L', l4l), ('MLIB', ml), ('DEP', dep),
                    ('CORE', core), ('COQ', coq)):
        if tok in idx:
            return nm, 'exact declaration'
    if tok in STRUCTS:
        return 'STRUCT', 'namespace, module or directory'
    if tok in py or tok in py_mod:
        return 'PY', 'Python declaration or module'
    if tok in files:
        return 'FILE', 'bare filename'
    if '.' in tok:
        base, leaf = tok.rsplit('.', 1)
        if leaf.isdigit() and base in DECLS:
            return 'TERM', ('conjunct %s of the theorem %s' % (leaf, base))
        if leaf in fields or leaf in DECLS:
            where = ('a declaration' if base in DECLS else
                     'a module' if base in STRUCTS else
                     'a binder' if base in binders else
                     'a local variable')
            if (base in DECLS or base in STRUCTS or base in binders
                    or (len(base) <= 6 and base[0].islower())):
                return 'TERM', 'projection `%s` on %s (%s)' % (leaf, where, base)
    d = disclosure(txt, off)
    if d:
        h = pickaxe(tok)
        return 'ABSENCE', ('book states absence/retirement; git: %s | %s'
                           % (h if h else 'never existed', d[:150]))
    if tok in DATAKEYS:
        return 'DATA', 'key in the numerics layer (.json/.py/.csv)'
    if off is not None:
        win = txt[max(0, off - 420):min(len(txt), off + 420)]
        m = EXTERNAL.search(win)
        if m:
            return 'EXTERNAL', ('name in third-party software, which the '
                                'passage identifies: %r' % m.group(0))
    st = stem_of(tok)
    if st:
        return 'STEM', 'distinguishing part of %s' % st
    return 'UNACCOUNTED', ('nothing in any corpus, term, disclosure, data key, '
                           'external system or stem')


# ------------------------------------------------------------------ controls
CONTROLS = [
    ('T_infinity_rigidity', 'PF'),
    ('PrincipiaTractalis.SubstrateRigidity.T_infinity_rigidity', 'PF'),
    ('PF.SubstrateRigidity.T_infinity_rigidity', 'PF'),
    ('flagshipReverified', 'L4L'),
    ('riemannZeta', 'MLIB'),
    ('Nat.succ_pos', 'CORE'),
    ('compute_ch2', 'PY'),
    ('u0.isDivFree', 'TERM'),
    ('AlphaPowerTowers', 'STEM'),
    ('hodge_corrected_k3_N30', 'STEM'),
    ('best_scaling', 'DATA'),
    ('principia_fractalis_substrate_positions_at_HEAD.1', 'TERM'),
    # negative probes: a permissive STEM or TERM rule would swallow these
    ('PF.ControlProbe_DoesNotExist', 'UNACCOUNTED'),
    ('Qq_no_such_stem_anywhere_zzz', 'UNACCOUNTED'),
]
CTRLTXT = 'a passage with no disclosure language of any kind'
# Two windowed classes need a passage AND an offset inside it.
WINDOWED = [
    ('bochner_minlos_existence',
     'The axiom was deleted on 2026-05-14 together with its consumers.',
     20, 'ABSENCE'),
    ('ConsciousnessField',
     'Create a new thorn (module) called it, in the Einstein Toolkit.',
     20, 'EXTERNAL'),
    # the same name with NO such passage must fall through to UNACCOUNTED
    ('ConsciousnessField', 'a passage that identifies nothing at all',
     10, 'UNACCOUNTED'),
]
print('### CONTROLS')
bad = []
for tok, want in CONTROLS:
    got = classify(tok, CTRLTXT)[0]
    if got != want:
        bad.append('%s: want %s got %s' % (tok, want, got))
    print('  %-58s want %-12s got %-12s %s'
          % (tok[:58], want, got, 'OK' if got == want else 'FAIL'))
for tok, txt_, off_, want in WINDOWED:
    got = classify(tok, txt_, off_)[0]
    if got != want:
        bad.append('%s (windowed): want %s got %s' % (tok, want, got))
    print('  %-58s want %-12s got %-12s %s'
          % (('windowed: ' + tok)[:58], want, got,
             'OK' if got == want else 'FAIL'))
print('  index sizes: %s' % json.dumps(SIZES))
if bad:
    print()
    print('RUN VOID -- controls failed:')
    for b in bad:
        print('    %s' % b)
    sys.exit(2)
print()


def compiled(mod):
    return os.path.exists(os.path.join(BUILD, mod + '.olean'))


# --------------------------------------------------------------------- report
rows, allcls, unacc, evid = [], collections.Counter(), {}, {}
vac_hits, uncomp_hits = [], []
for sub in ('chapters', 'appendices', 'backmatter'):
    d = os.path.join(BOOK, sub)
    if not os.path.isdir(d):
        continue
    for fn in sorted(os.listdir(d)):
        if not fn.endswith('.tex'):
            continue
        txt = io.open(os.path.join(d, fn), encoding='utf-8',
                      errors='replace').read()
        pairs = list(extract(txt))
        toks = [t for t, _ in pairs]
        firstoff = {}
        for t, o in pairs:
            firstoff.setdefault(t, o)
        c = collections.Counter()
        for t in sorted(set(toks)):
            cls, why = classify(t, txt, firstoff.get(t))
            c[cls] += 1
            allcls[cls] += 1
            if cls == 'PF':
                e = pf[t]
                if any(compiled(m) for m in e['mods']):
                    c['COMPILED'] += 1
                else:
                    uncomp_hits.append((fn, t))
                if e['vac']:
                    c['VACUOUS'] += 1
                    vac_hits.append((fn, t))
            if cls == 'UNACCOUNTED':
                unacc.setdefault(t, []).append(fn)
            evid.setdefault(t, (cls, why))
        rows.append((sub, fn, len(toks), len(set(toks)), c))

W = '%-11s %-44s %5s %5s %5s %5s %5s %5s'
print(W % ('ZONE', 'FILE', 'CITE', 'UNIQ', 'PF', 'COMPD', 'VACUO', 'UNACC'))
print('-' * 96)
T = collections.Counter()
for sub, fn, n, u, c in rows:
    print(W % (sub, fn[:44], n, u, c['PF'], c['COMPILED'], c['VACUOUS'],
               c['UNACCOUNTED']))
    T['cite'] += n
    T['uniq'] += u
    for k in c:
        T[k] += c[k]
print('-' * 96)
print(W % ('TOTAL', '%d files' % len(rows), T['cite'], T['uniq'], T['PF'],
           T['COMPILED'], T['VACUOUS'], T['UNACCOUNTED']))
print()
print('### WHAT ACCOUNTS FOR EVERY CITATION (distinct tokens per class)')
for k, v in allcls.most_common():
    if k in ('COMPILED', 'VACUOUS'):
        continue
    print('  %-12s %4d' % (k, v))
print()
print('### PF citations whose module did NOT compile')
print('  (none)' if not uncomp_hits else '')
for fn, t in uncomp_hits:
    print('  %-44s %s' % (fn, t))
print()
print('### PF citations that are VACUOUS (statement is True)')
for fn, t in vac_hits:
    print('  %-44s %s' % (fn, t))
print()
print('### UNACCOUNTED -- the defect list')
if not unacc:
    print('  (none)')
for t in sorted(unacc):
    print('  %-62s %s' % (t, ', '.join(sorted(set(unacc[t])))))
print()
print('### EVIDENCE for the non-exact classes')
for t in sorted(evid):
    cls, why = evid[t]
    if cls in ('TERM', 'ABSENCE', 'STEM', 'CI', 'FRAGMENT', 'DATA',
               'EXTERNAL'):
        print('  %-11s %-54s %s' % (cls, t[:54], why[:150]))
sys.exit(1 if unacc else 0)
