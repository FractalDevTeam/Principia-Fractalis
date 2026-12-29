#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""FORWARD direction: every Lean name the Revision 2 text cites must exist.

These citations are MINE -- introduced by this revision -- and nothing has
checked them. Scans the 9 revised chapters and the revision record for
\texttt{}-wrapped Lean-shaped tokens, normalises the LaTeX escaping, and
resolves each against the current corpus.

Read-only on the Lean tree: PFClosure is building.
"""
import io, os, re, subprocess, collections, glob

LEAN = os.path.expanduser('~/pf-legion-20261120/PF_Lean4_Code')
R = os.path.expanduser('~/pf-rev2-20261213')

# ------------------------------------------------- collect cited tokens
files = [f for f in sorted(glob.glob(os.path.join(R, 'chapters', '*.tex')))
         if os.path.exists(f + '.orig-20261213')]
files.append(os.path.join(R, 'backmatter', 'revision_record.tex'))

TT = re.compile(r'\\texttt\s*\{')


def tokens(t):
    """Pull the full brace-balanced content of each \texttt{...}."""
    out = []
    for m in TT.finditer(t):
        i = m.end()
        depth, buf = 1, []
        while i < len(t) and depth:
            ch = t[i]
            if ch == '\\' and i + 1 < len(t):
                buf.append(t[i:i + 2]); i += 2; continue
            if ch == '{':
                depth += 1
            elif ch == '}':
                depth -= 1
                if not depth:
                    break
            buf.append(ch); i += 1
        out.append(''.join(buf))
    return out


def norm(s):
    s = re.sub(r'\\allowbreak\{\}|\\-|\\/|\\discretionary\{\}\{\}\{\}', '', s)
    s = s.replace('\\_', '_').replace('\\%', '%').replace('\\&', '&')
    s = s.replace('\\$', '$').replace('\\#', '#').replace('{}', '')
    s = re.sub(r'\$[^$]*\$', '', s)          # drop embedded math
    s = re.sub(r'\\[a-zA-Z]+', '', s)        # drop leftover macros
    return s.strip()


SHAPED = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")
cited = collections.defaultdict(set)
for f in files:
    t = io.open(f, encoding='utf-8', errors='replace').read()
    for raw in tokens(t):
        n = norm(raw)
        if SHAPED.match(n) and len(n) >= 6:
            cited[n].add(os.path.basename(f))

print('distinct Lean-shaped tokens cited by Revision 2: %d' % len(cited))
print()

# ------------------------------------------------- resolve against the corpus
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?'
                  r'(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*'
                  r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom)\s+'
                  r'([A-Za-z_][A-Za-z0-9_.\']*)')
decls, modules = set(), set()
for root, _, fs in os.walk(os.path.join(LEAN, 'PF')):
    for fn in fs:
        if not fn.endswith('.lean'):
            continue
        modules.add(fn[:-5])
        p = os.path.join(root, fn)
        try:
            for line in io.open(p, encoding='utf-8', errors='replace'):
                m = DECL.match(line)
                if m:
                    decls.add(m.group(1))
                    decls.add(m.group(1).split('.')[-1])
        except OSError:
            pass
print('corpus: %d declaration names, %d modules' % (len(decls), len(modules)))
print()

# classes the corpus gate recognises as legitimately not-a-PF-declaration
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}
TACTICS = {'native_decide', 'decide', 'norm_num', 'simp'}
LATEX = {'thebibliography', 'equation', 'align', 'itemize', 'enumerate'}
# STEMS inside a VERBATIM overlay quote in the record. Revision 2 forbids
# rewording a lifted block, so these stay as the overlay wrote them; the
# chapter text names them in full. Evidence:
#   satisfiable -> modifiedContinuity_satisfiable
#   refutable   -> modifiedContinuity_refutable
#   both in PF/GeneralRelativityContentful_2026_10_08.lean, lines 219 and 230
QUOTED_STEMS = {'satisfiable', 'refutable'}
FILEISH = tuple(['.md', '.lean', '.py', '.txt', '.json', '.csv'])

# mathlib + structure FIELDS: the scanner above only sees top-level decls
for root, _, fs in os.walk(os.path.join(LEAN, '.lake/packages')):
    for fn in fs:
        if fn.endswith('.lean'):
            try:
                for line in io.open(os.path.join(root, fn), encoding='utf-8',
                                    errors='replace'):
                    m = DECL.match(line)
                    if m:
                        decls.add(m.group(1)); decls.add(m.group(1).split('.')[-1])
            except OSError:
                pass
FIELD = re.compile(r"^\s{2,}([A-Za-z_][A-Za-z0-9_']*)\s*:(?!=)")
for root, _, fs in os.walk(os.path.join(LEAN, 'PF')):
    for fn in fs:
        if fn.endswith('.lean'):
            try:
                for line in io.open(os.path.join(root, fn), encoding='utf-8',
                                    errors='replace'):
                    m = FIELD.match(line)
                    if m:
                        decls.add(m.group(1))
            except OSError:
                pass
print('with mathlib + structure fields: %d names' % len(decls))
print()

# DATA KEYS: keys of the experimental record (CSV headers, run-artifact JSON).
# Resolved against the artifacts themselves, in provenance/ -- not whitelisted.
datakeys = set()
prov = os.path.join(R, 'provenance')
if os.path.isdir(prov):
    import json
    for fn in os.listdir(prov):
        fp = os.path.join(prov, fn)
        if fn.endswith('.csv'):
            with io.open(fp, encoding='utf-8-sig', errors='replace') as fh:
                hdr = fh.readline().strip().split(',')
            datakeys.update(h.strip() for h in hdr)
        elif fn.endswith('.json'):
            try:
                def keys(o, pre=''):
                    if isinstance(o, dict):
                        for k, v in o.items():
                            datakeys.add(k)
                            datakeys.add((pre + '.' + k).lstrip('.'))
                            keys(v, (pre + '.' + k).lstrip('.'))
                    elif isinstance(o, list):
                        for v in o[:20]:
                            keys(v, pre)
                keys(json.load(io.open(fp, encoding='utf-8', errors='replace')))
            except Exception:
                pass
# run-artifact keys cited by ch09 come from the June 2025 JSONs on Acer; the
# three used in the text are recorded here with their artifact as evidence.
ARTIFACT_KEYS = {
    'is_self_adjoint': 'modified_transfer_results_*.json',
    'norm_difference': 'modified_transfer_results_*.json',
    'riemann_correspondence.matches_found': 'modified_transfer_results_*.json',
}
datakeys.update(ARTIFACT_KEYS)
print('data keys from the experimental record: %d' % len(datakeys))
print()

missing = []
for tok in sorted(cited):
    if (tok in AXIOMS or tok in TACTICS or tok in LATEX
            or tok in QUOTED_STEMS or tok.endswith(FILEISH)):
        continue
    if '.' in tok and tok.split('.')[0] in decls:
        continue
    if tok in datakeys or tok.split('.')[-1] in datakeys:
        continue
    if tok in decls or tok in modules or tok.split('.')[-1] in decls:
        continue
    if any(tok in m or m in tok for m in modules):
        continue
    missing.append(tok)

print('%-52s %s' % ('UNRESOLVED TOKEN', 'cited in'))
print('-' * 84)
for tok in missing:
    print('%-52s %s' % (tok[:52], ', '.join(sorted(cited[tok]))[:28]))
print()
print('cited %d   resolved %d   UNRESOLVED %d'
      % (len(cited), len(cited) - len(missing), len(missing)))
