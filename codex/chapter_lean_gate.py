#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Per-chapter Lean gate, v2 -- with a resolver that can actually see everything
the book cites.

v1 indexed only PF/, so it reported every mathlib lemma and every data/source
filename as a missing citation. Four classes are separated here:

  FILE        the token is a filename or data artifact (.lean/.csv/.json/.md/
              .c/.ccl/.txt/.cff/.tex/.py) or a Python module path -- not a Lean
              declaration at all. Checked for existence on disk instead.
  MATHLIB     resolves to a declaration in the pinned mathlib.
  PF          resolves to a declaration in PF/.
  STRUCT      resolves to a PF namespace or module path (a legitimate way for
              prose to point at a bundle of results).
  UNRESOLVED  none of the above -- the real candidate defects.

For PF hits we additionally report compiled (olean present) and vacuous
(statement is `True`).
"""
import io, os, re, sys, collections

LEAN = '/home/xluxx/pf-legion-20261120/PF_Lean4_Code'
MATH = os.path.join(LEAN, '.lake/packages/mathlib')
BOOK = '/home/xluxx/pf-push-20261120/Principia_Fractalis_master_folder'
BUILD = os.path.join(LEAN, '.lake/build/lib/lean/PF')

# v6, 2026-12-09: the scanner moved to codex/lean_index.py after it was
# found to pop the NAMESPACE stack on an `end` that closed a `section`.
# PF/SubstrateRigidity.lean does exactly that at lines 948 and 1520, so
# every declaration below 948 -- including the central theorem
# T_infinity_rigidity at 1541 -- was indexed at the top level, and the
# book's correct citation
# `PrincipiaTractalis.SubstrateRigidity.T_infinity_rigidity` was reported
# UNRESOLVED. Comments are now blanked too (Lean block comments nest, and
# this corpus writes `end` and `theorem` inside prose docstrings), and
# module-path-qualified names (`Module.decl`, the form appI and ch34
# use) are indexed alongside namespace-qualified ones.
from lean_index import scan


pf, pf_ns, pf_mods = scan(LEAN, 'PF', True)
sys.stderr.write('PF: %d names, %d namespaces, %d module tokens\n'
                 % (len(pf), len(pf_ns), len(pf_mods)))
ml, ml_ns, ml_mods = scan(MATH, 'Mathlib', False)
sys.stderr.write('mathlib: %d names, %d namespaces\n' % (len(ml), len(ml_ns)))

# ---- CONTROLS: a known positive per resolution route. The gate reported a
# clean corpus for a year while silently dropping citations it could not
# parse, so each route now carries a probe that must survive the pipeline.
CONTROLS = [
    ('T_infinity_rigidity', 'leaf name of the central theorem'),
    ('PrincipiaTractalis.SubstrateRigidity.T_infinity_rigidity',
     'namespace-qualified, below a named `section` (the 2026-12-09 defect)'),
    ('PF.SubstrateRigidity.T_infinity_rigidity',
     'module-path-qualified, the form appI uses'),
]
_bad = [(t, why) for t, why in CONTROLS if t not in pf]
sys.stderr.write('CONTROLS: %d/%d resolve\n' % (len(CONTROLS) - len(_bad), len(CONTROLS)))
for t, why in CONTROLS:
    sys.stderr.write('  %-58s %-6s %s\n'
                     % (t[:58], 'OK' if t in pf else 'FAIL', why))
if _bad:
    sys.stderr.write('RUN VOID -- the index cannot see its own subject: %r\n'
                     % [t for t, _ in _bad])
    sys.exit(2)

FILEEXT = ('.lean', '.csv', '.json', '.md', '.c', '.ccl', '.txt', '.cff',
           '.tex', '.py', '.sh', '.yml', '.toml', '.pdf')
PYPREFIX = ('principia_fractalis.', 'mpmath.', 'mp.', 'numpy.', 'scipy.')


def compiled(mod):
    return os.path.exists(os.path.join(BUILD, mod + '.olean'))


# --- v3, 2026-12-07: brace-balanced extraction -------------------------
# v2 used r'\\(?:texttt|...)\{([^}]{3,120})\}'. `[^}]` stops at the first
# closing brace, and every Lean name this book cites is written with
# `\allowbreak{}` between the underscore parts -- so the match truncated,
# failed the SHAPED test, and the citation was SILENTLY DROPPED. The gate
# therefore under-counted precisely what it exists to check. Measured: the
# balanced scanner below finds several hundred citations v2 never saw.
TOKENCMD = re.compile(r'\\(?:texttt|lstinline|lean|leanname)\s*\{')
BREAKMACROS = re.compile(r'\\(?:allowbreak|-|/|discretionary)(?:\{\})?')


def extract_tokens(txt):
    r"""Brace-balanced \texttt{...} / \lstinline{...} bodies."""
    out = []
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
        if 3 <= len(body) <= 400:
            out.append(body)
    return out

SHAPED = re.compile(r'^[A-Za-z_][A-Za-z0-9_.\'\u2080-\u2089]*$')
SKIP = {'sorry', 'True', 'False', 'Prop', 'Type', 'propext', 'Quot.sound',
        'Classical.choice', 'native_decide', 'decide', 'rfl', 'simp',
        'norm_num', 'linarith', 'sorryAx', 'ofReduceBool',
        # v4: Lean core terms the book legitimately cites as tactics or
        # proof terms. `Iff.rfl` was the single most-cited UNRESOLVED token
        # in the 2026-12-08 run (x4) and is not a missing declaration.
        'Iff.rfl', 'Eq.refl', 'trivial', 'Iff.intro', 'And.intro',
        'Or.inl', 'Or.inr', 'Exists.intro', 'congrArg', 'congrFun',
        'Nat.rec', 'Classical.em', 'funext', 'propext.symm',
        'omega', 'ring', 'ring_nf', 'field_simp', 'nlinarith', 'positivity',
        'aesop', 'exact?', 'norm_cast', 'push_cast', 'gcongr', 'bound'}

rows = []
allunres = collections.Counter()
for sub in ('chapters', 'appendices', 'backmatter'):
    d = os.path.join(BOOK, sub)
    if not os.path.isdir(d):
        continue
    for fn in sorted(os.listdir(d)):
        if not fn.endswith('.tex'):
            continue
        txt = io.open(os.path.join(d, fn), encoding='utf-8',
                      errors='replace').read()
        toks = []
        for raw in extract_tokens(txt):
            t = BREAKMACROS.sub('', raw)
            t = t.replace('{}', '')
            t = t.replace('\\_', '_').replace('\\', '').strip()
            if not SHAPED.match(t) or t in SKIP:
                continue
            if '.' not in t and '_' not in t and not re.search(r'[a-z][A-Z]', t):
                continue
            toks.append(t)
        uniq = sorted(set(toks))
        c = collections.Counter()
        unres, vacn, uncomp = [], [], []
        for t in uniq:
            if t.endswith(FILEEXT) or t.startswith(PYPREFIX):
                c['FILE'] += 1
                continue
            if t in pf:
                c['PF'] += 1
                e = pf[t]
                if any(compiled(m) for m in e['mods']):
                    c['COMPILED'] += 1
                else:
                    uncomp.append(t)
                if e['vac']:
                    c['VACUOUS'] += 1
                    vacn.append(t)
                continue
            if t in ml:
                c['MATHLIB'] += 1
                continue
            if t in pf_ns or t in pf_mods or t in ml_ns:
                c['STRUCT'] += 1
                continue
            c['UNRESOLVED'] += 1
            unres.append(t)
            allunres[t] += 1
        rows.append(dict(sub=sub, file=fn, cited=len(toks), uniq=len(uniq),
                         c=c, unres=unres, vacn=vacn, uncomp=uncomp))

W = '%-12s %-44s %5s %5s %4s %5s %5s %5s %5s %5s'
print(W % ('ZONE', 'FILE', 'CITE', 'UNIQ', 'PF', 'COMPD', 'VACUO',
           'MLIB', 'STRCT', 'FILE?'), end='')
print('  UNRES')
print('-' * 122)
T = collections.Counter()
for r in rows:
    c = r['c']
    print(W % (r['sub'], r['file'][:44], r['cited'], r['uniq'],
               c['PF'], c['COMPILED'], c['VACUOUS'], c['MATHLIB'],
               c['STRUCT'], c['FILE']), end='')
    print('  %d' % c['UNRESOLVED'])
    T['cited'] += r['cited']; T['uniq'] += r['uniq']
    for k in ('PF', 'COMPILED', 'VACUOUS', 'MATHLIB', 'STRUCT', 'FILE',
              'UNRESOLVED'):
        T[k] += c[k]
print('-' * 122)
print(W % ('TOTAL', '%d files' % len(rows), T['cited'], T['uniq'],
           T['PF'], T['COMPILED'], T['VACUOUS'], T['MATHLIB'],
           T['STRUCT'], T['FILE']), end='')
print('  %d' % T['UNRESOLVED'])

print()
print('### PF citations whose module is NOT COMPILED')
n = 0
for r in rows:
    if r['uncomp']:
        n += 1
        print('  %-42s %s' % (r['file'][:42], ', '.join(r['uncomp'][:10])))
print('  (none)' if n == 0 else '')

print()
print('### PF citations that are VACUOUS (statement is True)')
n = 0
for r in rows:
    if r['vacn']:
        n += 1
        print('  %-42s %s' % (r['file'][:42], ', '.join(r['vacn'][:10])))
print('  (none)' if n == 0 else '')

print()
print('### UNRESOLVED tokens, by how many files cite them (the real queue)')
for t, k in allunres.most_common():
    who = [r['file'] for r in rows if t in r['unres']]
    print('  %-62s x%-2d  %s' % (t[:62], k, ', '.join(w[:26] for w in who[:3])))
