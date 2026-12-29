#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Every \ref/\eqref/\cref in the revised tree must resolve to a \label.
Reports dangling references and duplicate labels.
"""
import io, os, re, sys, glob

R = os.path.expanduser('~/pf-rev2-20261213')
files = sorted(glob.glob(os.path.join(R, '**', '*.tex'), recursive=True))

labels = {}
dups = []
refs = []
for f in files:
    if f.endswith('.orig-20261213'):
        continue
    t = io.open(f, encoding='utf-8', errors='replace').read()
    t = re.sub(r'(?m)^\s*%.*$', '', t)
    # \verb|\label{x}| is an EXAMPLE of a label, not a label. ch02 lists five
    # of its own this way; counting them produced five phantom duplicates.
    t = re.sub(r'\\verb(.)(.*?)\1', '', t, flags=re.S)
    for m in re.finditer(r'\\label\{([^}]*)\}', t):
        k = m.group(1)
        if k in labels:
            dups.append((k, labels[k], os.path.basename(f)))
        labels[k] = os.path.basename(f)
    for m in re.finditer(r'\\(?:ref|eqref|cref|Cref|autoref)\{([^}]*)\}', t):
        for k in m.group(1).split(','):
            refs.append((k.strip(), os.path.basename(f),
                         t[:m.start()].count('\n') + 1))

print('labels: %d   references: %d' % (len(labels), len(refs)))

dangling = [(k, f, n) for k, f, n in refs if k not in labels]
print()
print('DANGLING REFERENCES: %d' % len(dangling))
seen = set()
for k, f, n in dangling:
    if (k, f) in seen:
        continue
    seen.add((k, f))
    print('  %-34s %s:%d' % (k, f, n))

print()
print('DUPLICATE LABELS: %d' % len(dups))
for k, a, b in dups:
    print('  %-34s %s and %s' % (k, a, b))

sys.exit(1 if (dangling or dups) else 0)
