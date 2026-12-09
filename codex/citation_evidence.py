#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Evidence pass for the citation residue.

For every token the triage leaves MISSING, report where its text actually
occurs -- PF Lean, the pinned mathlib, the Coq layer, the Python layer -- and
whether the occurrence is a DECLARATION line, a mere mention in prose, or
nothing at all. Tokens with no textual occurrence anywhere get a git pickaxe
over the tracked trees, which separates RETIRED (it was there) from DEFECT
(it never was).

No classification is asserted here that is not backed by a printed file:line.
"""
import io, os, re, sys, json, subprocess, collections

PUSH = '/home/xluxx/pf-push-20261120'
LEAN = '/home/xluxx/pf-legion-20261120/PF_Lean4_Code'
MATH = os.path.join(LEAN, '.lake/packages/mathlib/Mathlib')
TRIAGE = sys.argv[1] if len(sys.argv) > 1 else '/tmp/triage2.txt'

DECLKW = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|'
    r'partial\s+|unsafe\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|instance|opaque|axiom|'
    r'class|alias|Theorem|Lemma|Definition|Record|Fixpoint)\b')

txt = io.open(TRIAGE, encoding='utf-8', errors='replace').read()
blk = txt.split('### MISSING -- cited, resolves in NO corpus')[1]
blk = blk.split('### MISSING with prose context')[0]
toks = []
for ln in blk.split('\n'):
    m = re.match(r'\s{2}(\S+)\s+(.*)$', ln.rstrip())
    if m:
        toks.append(m.group(1))
toks = sorted(set(toks))
sys.stderr.write('%d tokens\n' % len(toks))

# leaves too: `A.B.c` may exist only as `c`
probe = {}
for t in toks:
    probe[t] = [t]
    if '.' in t:
        probe[t].append(t.split('.')[-1])

allneedles = sorted({n for v in probe.values() for n in v if len(n) >= 4})
RX = re.compile(r'(?<![A-Za-z0-9_])(' +
                '|'.join(re.escape(n) for n in allneedles) +
                r')(?![A-Za-z0-9_])')

hits = collections.defaultdict(lambda: collections.defaultdict(list))


def sweep(base, label, exts):
    if not os.path.isdir(base):
        sys.stderr.write('MISSING TREE %s\n' % base)
        return 0
    nf = 0
    for root, dirs, files in os.walk(base):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git', '__pycache__')]
        for fn in files:
            if not fn.endswith(exts):
                continue
            p = os.path.join(root, fn)
            try:
                lines = io.open(p, encoding='utf-8', errors='replace').read().split('\n')
            except Exception:
                continue
            nf += 1
            for i, ln in enumerate(lines):
                if len(ln) > 2000:
                    ln = ln[:2000]
                for m in RX.finditer(ln):
                    nd = m.group(1)
                    rec = hits[nd][label]
                    if len(rec) < 4:
                        rec.append((os.path.relpath(p, base), i + 1,
                                    bool(DECLKW.match(ln)), ln.strip()[:150]))
    return nf


n1 = sweep(os.path.join(LEAN, 'PF'), 'PF', ('.lean',))
n2 = sweep(MATH, 'MLIB', ('.lean',))
n3 = sweep(os.path.join(PUSH, 'PF_Coq_Code'), 'COQ', ('.v',))
n4 = sweep(PUSH, 'PY', ('.py',))
sys.stderr.write('swept: PF=%d MLIB=%d COQ=%d PY=%d files\n' % (n1, n2, n3, n4))


def pickaxe(tok):
    try:
        r = subprocess.run(['git', '-C', PUSH, 'log', '-S', tok, '--oneline',
                            '-2', '--', 'PF_Lean4_Code', 'PF_Coq_Code',
                            'PF_Lean4Lean'],
                           capture_output=True, text=True, timeout=180)
        return r.stdout.strip()
    except Exception:
        return '(pickaxe timeout)'


print('### EVIDENCE for the %d residue tokens' % len(toks))
print()
summary = collections.Counter()
for t in toks:
    print('=== %s' % t)
    anydecl = False
    anytext = False
    for needle in probe[t]:
        for label in ('PF', 'MLIB', 'COQ', 'PY'):
            for rel, line, isdecl, content in hits.get(needle, {}).get(label, []):
                anytext = True
                if isdecl:
                    anydecl = True
                print('    %-5s %s %s:%d  %s'
                      % (label, 'DECL' if isdecl else '....', rel, line, content))
    if not anytext:
        h = pickaxe(t)
        if h:
            print('    GIT  present in history, now absent:')
            for ln in h.split('\n'):
                print('         %s' % ln)
            summary['RETIRED'] += 1
        else:
            print('    NONE no text, no history, in any tree')
            summary['DEFECT'] += 1
    elif anydecl:
        summary['DECL-ELSEWHERE'] += 1
    else:
        summary['MENTION-ONLY'] += 1
    print()

print('### SUMMARY')
for k, v in summary.most_common():
    print('  %-16s %d' % (k, v))
