#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Did MY revision rot the Lean -> book line citations?

The Lean docstrings cite the manuscript as chNN:LLL. Revision 2 inserted
thousands of characters into nine chapters, so every citation into a revised
chapter below an insertion point now addresses a different line.

The existing reverse gate reports whether a cited line EXISTS. This asks the
question that matters: does the cited line still say what it said in the
published original?

Verdicts
  SAME      the rev2 line matches the original line
  SHIFTED   the original text has moved; found elsewhere in the rev2 file
  LOST      the original line's text is nowhere in the rev2 file
  RANGE     the line is past the end of one of the files
"""
import io, os, re, subprocess, collections

LEAN = os.path.expanduser('~/pf-legion-20261120/PF_Lean4_Code')
A = '/mnt/e/DOWWNLOADS BACK UP/Principia_Fractalis_FINAL_PUBLICATION_2025-11-08/chapters'
T = os.path.expanduser('~/pf-rev2-20261213/chapters')

cits = subprocess.run(
    ['grep', '-rhoE', r'ch[0-9]{2}:[0-9]{2,4}', '--include=*.lean', 'PF/'],
    cwd=LEAN, capture_output=True, text=True).stdout.split()
cits = sorted(set(cits), key=lambda x: (x.split(':')[0], int(x.split(':')[1])))
print('distinct Lean -> book line citations: %d' % len(cits))

revised = {f[:-len('.tex')] for f in os.listdir(T)
           if f.endswith('.tex') and os.path.exists(os.path.join(T, f + '.orig-20261213'))}
print('revised chapters: %s' % ', '.join(sorted(x[:4] for x in revised)))
print()


def chap(d, ch):
    for f in sorted(os.listdir(d)):
        if f.startswith(ch + '_') and f.endswith('.tex'):
            return os.path.join(d, f)
    return None


verdict = collections.Counter()
rows = []
for c in cits:
    ch, ln = c.split(':')
    ln = int(ln)
    fa, ft = chap(A, ch), chap(T, ch)
    if not fa or not ft:
        verdict['NO FILE'] += 1
        continue
    la = io.open(fa, encoding='utf-8', errors='replace').read().split('\n')
    lt = io.open(ft, encoding='utf-8', errors='replace').read().split('\n')
    is_rev = any(x.startswith(ch + '_') for x in revised)
    if ln > len(la) or ln > len(lt):
        verdict['RANGE'] += 1
        rows.append((c, is_rev, 'RANGE', ''))
        continue
    orig = la[ln - 1].strip()
    now = lt[ln - 1].strip()
    if orig == now:
        verdict['SAME'] += 1
        rows.append((c, is_rev, 'SAME', ''))
    elif orig and orig in '\n'.join(lt):
        newln = next(i + 1 for i, l in enumerate(lt) if l.strip() == orig)
        verdict['SHIFTED'] += 1
        rows.append((c, is_rev, 'SHIFTED', 'now at line %d (%+d)' % (newln, newln - ln)))
    else:
        verdict['LOST'] += 1
        rows.append((c, is_rev, 'LOST', orig[:60]))

print('%-10s %-9s %-8s %s' % ('citation', 'revised?', 'verdict', 'detail'))
print('-' * 78)
for c, is_rev, v, d in rows:
    if v != 'SAME':
        print('%-10s %-9s %-8s %s' % (c, 'REV2' if is_rev else '-', v, d))
print()
for k in ('SAME', 'SHIFTED', 'LOST', 'RANGE', 'NO FILE'):
    if verdict[k]:
        print('  %-8s %d' % (k, verdict[k]))

bad = [r for r in rows if r[1] and r[2] != 'SAME']
print()
print('CITATIONS INTO REVISED CHAPTERS THAT NO LONGER ADDRESS THEIR TEXT: %d' % len(bad))
