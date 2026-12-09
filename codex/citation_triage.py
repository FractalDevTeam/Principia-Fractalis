#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Citation triage v2 -- resolve every token the per-chapter gate leaves
UNRESOLVED against EVERY corpus the book legitimately cites, and name the
residue that is a real book-vs-code mismatch.

v1 (2026-12-09, earlier today) carried its own copy of the Lean scanner and
inherited its namespace-stack defect. It now shares `codex/lean_index.py`
with the gate, so a fix lands in both. See that module's header for what the
defect was and what it cost.

CONTROLS -- the run is VOID if any fails. Every resolution route carries a
known positive that must survive the whole pipeline:
  PF        PrincipiaTractalis.SubstrateRigidity.T_infinity_rigidity
            (the central theorem, namespace-qualified, below a named section)
  L4L       flagshipReverified
  MLIB      riemannZeta
  CORE      Nat.succ_pos                  (Lean core, NOT mathlib)
  PY        compute_ch2
  MISSING   PF.ControlProbe_DoesNotExist  (must be reported as a defect)
"""
import io, os, re, sys, glob, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean_index import scan

PUSH = '/home/xluxx/pf-push-20261120'
LEAN = '/home/xluxx/pf-legion-20261120/PF_Lean4_Code'
PKGS = os.path.join(LEAN, '.lake/packages')
BOOK = os.path.join(PUSH, 'Principia_Fractalis_master_folder')

COQDECL = re.compile(
    r'^\s*(?:Theorem|Lemma|Definition|Fixpoint|Inductive|Record|Corollary|'
    r'Proposition|Example|Axiom|Parameter|Module|Notation|Instance|Class)\s+'
    r'([A-Za-z_][A-Za-z0-9_\'.]*)')
PYDECL = re.compile(r'^\s*(?:def|class)\s+([A-Za-z_][A-Za-z0-9_]*)')
PYVAR = re.compile(r'^\s*([a-z_][A-Za-z0-9_]*)\s*=')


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


def all_filenames(base):
    out = set()
    for root, dirs, files in os.walk(base):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git', 'node_modules')]
        for d in dirs:
            out.add(d)
        for fn in files:
            out.add(fn)
            out.add(os.path.splitext(fn)[0])
    return out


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


def extract(txt):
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


def main():
    sys.stderr.write('indexing...\n')
    pf, pf_ns, pf_m = scan(LEAN, 'PF', False)
    l4l, l4l_ns, l4l_m = scan(PUSH, 'PF_Lean4Lean', False)
    ml, ml_ns, ml_m = scan(PKGS + '/mathlib', 'Mathlib', False)
    dep, dep_ns, dep_m = {}, set(), set()
    dep = collections.defaultdict(dict)
    for pkg, sub in (('batteries', 'Batteries'), ('aesop', 'Aesop'),
                     ('Qq', 'Qq'), ('plausible', 'Plausible'),
                     ('Cli', 'Cli'), ('importGraph', 'ImportGraph'),
                     ('proofwidgets', 'ProofWidgets'),
                     ('LeanSearchClient', 'LeanSearchClient')):
        a, b, c = scan(os.path.join(PKGS, pkg), sub, False)
        dep.update(a)
        dep_ns |= b
        dep_m |= c
    tcf = os.path.join(LEAN, 'lean-toolchain')
    tc = io.open(tcf).read().strip() if os.path.exists(tcf) else ''
    cands = []
    if tc:
        cands.append('/home/xluxx/.elan/toolchains/leanprover--lean4---%s/src/lean'
                     % tc.split(':')[-1])
    cands += sorted(glob.glob('/home/xluxx/.elan/toolchains/*/src/lean'))
    coredir = next((c for c in cands if os.path.isdir(c)), None)
    core, core_ns, core_m = collections.defaultdict(dict), set(), set()
    if coredir:
        for sub in ('Init', 'Std', 'Lean'):
            a, b, c = scan(coredir, sub, False)
            core.update(a)
            core_ns |= b
            core_m |= c
    coq_n, coq_m = scan_coq(os.path.join(PUSH, 'PF_Coq_Code'))
    py_n, py_m = scan_py(PUSH)
    files = all_filenames(PUSH)

    sizes = dict(PF=len(pf), L4L=len(l4l), MLIB=len(ml), DEP=len(dep),
                 CORE=len(core), COQ=len(coq_n), PY=len(py_n), FILES=len(files))
    sys.stderr.write('index sizes: %s\n' % json.dumps(sizes))
    sys.stderr.write('core dir: %s (toolchain %r)\n' % (coredir, tc))

    def classify(t):
        if t.endswith(FILEEXT) or t.startswith(PYPREFIX):
            return 'FILE'
        if GITREV.match(t) or CIKEY.match(t):
            return 'CI'
        if t.startswith('_') or t.endswith('.'):
            return 'FRAGMENT'
        if t in pf:
            return 'PF'
        if t in l4l:
            return 'L4L'
        if t in ml:
            return 'MLIB'
        if t in dep:
            return 'DEP'
        if t in core:
            return 'CORE'
        if t in coq_n:
            return 'COQ'
        if (t in pf_ns or t in pf_m or t in l4l_ns or t in l4l_m
                or t in ml_ns or t in ml_m or t in dep_ns or t in dep_m
                or t in core_ns or t in core_m or t in coq_m):
            return 'STRUCT'
        if t in py_n or t in py_m:
            return 'PY'
        if t in files:
            return 'FILE'
        return 'MISSING'

    controls = [('PrincipiaTractalis.SubstrateRigidity.T_infinity_rigidity', 'PF'),
                ('flagshipReverified', 'L4L'),
                ('riemannZeta', 'MLIB'),
                ('Nat.succ_pos', 'CORE'),
                ('compute_ch2', 'PY'),
                ('PF.ControlProbe_DoesNotExist', 'MISSING')]
    bad = []
    print('### CONTROLS')
    for tok, want in controls:
        got = classify(tok)
        ok = (got == want)
        if not ok:
            bad.append('%s: want %s got %s' % (tok, want, got))
        print('  %-58s want %-8s got %-8s %s'
              % (tok[:58], want, got, 'OK' if ok else 'FAIL'))
    print('  index sizes: %s' % json.dumps(sizes))
    if bad:
        print()
        print('RUN VOID -- controls failed:')
        for b in bad:
            print('    %s' % b)
        return 2
    print()

    rows = collections.defaultdict(list)
    seen = {}
    for sub in ('chapters', 'appendices', 'backmatter'):
        d = os.path.join(BOOK, sub)
        if not os.path.isdir(d):
            continue
        for fn in sorted(os.listdir(d)):
            if not fn.endswith('.tex'):
                continue
            txt = io.open(os.path.join(d, fn), encoding='utf-8',
                          errors='replace').read()
            for t, off in extract(txt):
                cls = classify(t)
                line = txt.count('\n', 0, off) + 1
                if t not in seen:
                    seen[t] = (cls, fn, line, txt, off)
                rows[cls].append((t, fn, line))

    order = ['PF', 'L4L', 'MLIB', 'DEP', 'CORE', 'COQ', 'PY', 'STRUCT',
             'FILE', 'CI', 'FRAGMENT', 'MISSING']
    tot = sum(len(v) for v in rows.values())
    print('### WHERE THE BOOK CITATIONS LAND (%d citations, %d distinct)'
          % (tot, len(seen)))
    for k in order:
        n = len(rows[k])
        d = len(set(t for t, _, _ in rows[k]))
        if n:
            print('  %-10s %5d citations  %5d distinct' % (k, n, d))
    print()
    print('### MISSING -- cited, resolves in NO corpus (candidate defects)')
    miss = sorted(set(t for t, _, _ in rows['MISSING']))
    if not miss:
        print('  (none)')
    for t in miss:
        where = sorted(set((f, l) for tt, f, l in rows['MISSING'] if tt == t))
        print('  %-70s %s' % (t, '; '.join('%s:%d' % (f, l) for f, l in where)))
    print()
    print('### MISSING with prose context')
    for t in miss:
        cls, fn, line, txt, off = seen[t]
        a = max(0, off - 300)
        b = min(len(txt), off + 300)
        print('--- %s   (%s:%d)' % (t, fn, line))
        print('    %s' % re.sub(r'\s+', ' ', txt[a:b]))
        print()
    return 0


if __name__ == '__main__':
    sys.exit(main())
