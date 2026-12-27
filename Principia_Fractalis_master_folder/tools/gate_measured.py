#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""THE MEASURED-VALUE GATE.  "This cannot happen again."

Three times in one session I characterised a MEASURED quantity as assigned,
chosen, back-solved or wrong, because I looked for its derivation in the Lean
tree and the book and found none. The measurements live elsewhere -- in
143.csv on Acer, in the alpha-uniqueness certification, in the IBM modules.

This gate makes that class of error mechanical to catch. It builds the set of
MEASURED values from the experimental record, then finds every place in the
revision where a value in that set sits inside a sentence that characterises its
ORIGIN. Each hit must either name the measurement or be rewritten.

It is deliberately noisy on the characterisation side: a false positive costs a
glance, a false negative reached the book three times today.

Run:  python3 gate_measured.py            # report
      python3 gate_measured.py --strict   # exit 1 on any unexcused hit
"""
import io, os, re, sys, csv, glob, json
from fractions import Fraction

R = os.path.expanduser('~/pf-rev2-20261213')
CSV = os.path.join(R, 'data_143_problems_2025-05-23.csv')

# ---------------------------------------------------------------------------
# 1. THE MEASURED SET
# ---------------------------------------------------------------------------
measured = {}          # value -> list of (source, context)


def add(v, src, ctx):
    try:
        f = float(v)
    except (TypeError, ValueError):
        return
    if f == 0:
        return
    measured.setdefault(round(f, 6), []).append((src, ctx))


# (a) every numeric cell of the originating experimental run
if os.path.exists(CSV):
    with io.open(CSV, encoding='utf-8-sig') as fh:
        for row in csv.DictReader(fh):
            for col, cell in row.items():
                if col in ('theory', 'source', 'category', 'known_result',
                           'timestamp', 'spectrum'):
                    continue
                add(cell, '143.csv', '%s / %s' % (row.get('theory', '?')[:28], col))
    print('143.csv: %d distinct measured values' % len(measured))
else:
    print('*** 143.csv NOT PRESENT -- gate cannot run on the measured set ***')

# (b) the certified spectral measurements (ALPHA_UNIQUENESS_CERTIFICATION,
#     2025-11-11) and the values they determine
CERTIFIED = {
    0.2221441469: 'lambda_0(H_P), measured, 143 problems, 10 digits',
    0.168176418230: 'lambda_0(H_NP), measured, 143 problems, 10 digits',
    1.414213562373095: 'alpha_P = sqrt2, recovered to 5.04e-11',
    1.868033988749895: 'alpha_NP = phi+1/4, recovered to 5.22e-12',
    0.0539677287: 'spectral_gap_value, certified |x-.|<1e-8',
    0.0891219046: 'Delta_emp, IBM hardware measurement',
}
for v, ctx in CERTIFIED.items():
    add(v, 'certification', ctx)

# ---------------------------------------------------------------------------
# 2. ORIGIN-CHARACTERISING LANGUAGE
# ---------------------------------------------------------------------------
ORIGIN = re.compile(
    r'back[- ]solved|chosen (?:parameter|constant|numeral|value)|are chosen|'
    r'assigned, not|assignments, not|is an assignment|by assignment|'
    r'free parameter|fitted rather than|invented|stipulat|'
    r'postulates? of this framework|are \\emph\{postulates\}|'
    r'asserted, not derived|ASSERTED \(not derived\)|arbitrary|'
    r'not what the series returns|does not evaluate|wrong in sign|'
    r'is false|refuted|withdrawn|does not produce', re.I)

# a hit is EXCUSED if the same paragraph names the measurement
EXCUSE = re.compile(
    r'measur|empiric|certifi|143|IBM|hardware|peak_alpha|experimental run|'
    r'10 digits|5\.0?4\\times|Galois', re.I)

# >=4 decimals: a value like 0.05 or 1.25 appears in the CSV by coincidence,
# not as a fingerprint. Four decimals makes a match evidential.
NUM = re.compile(r'(?<![0-9A-Za-z.])(\d+\.\d{4,})')

# ---------------------------------------------------------------------------
# 3. SCAN
# ---------------------------------------------------------------------------
files = [f for f in sorted(glob.glob(os.path.join(R, 'chapters', '*.tex')))
         if os.path.exists(f + '.orig-20261213')]
files.append(os.path.join(R, 'backmatter', 'revision_record.tex'))

hits, excused = [], 0
for f in files:
    t = io.open(f, encoding='utf-8', newline='').read()
    pos = 0
    for para in t.split('\n\n'):
        line0 = t.count('\n', 0, pos) + 1
        pos += len(para) + 2
        if not ORIGIN.search(para):
            continue
        for m in NUM.finditer(para):
            try:
                v = round(float(m.group(1)), 6)
            except ValueError:
                continue
            if v not in measured:
                continue
            if EXCUSE.search(para):
                excused += 1
                continue
            hits.append((os.path.basename(f), line0, m.group(1),
                         measured[v][0], para.strip()[:150]))

print()
print('=' * 78)
print('MEASURED VALUES INSIDE ORIGIN-CHARACTERISING PROSE')
print('=' * 78)
print('  excused (paragraph names the measurement): %d' % excused)
print('  UNEXCUSED: %d' % len(hits))
print()
for fn, ln, val, src, ctx in hits:
    print('  %-26s :%-5d  %-14s [%s / %s]' % (fn, ln, val, src[0], src[1][:40]))
    print('      %s' % ctx.replace('\n', ' ')[:140])
    print()

if '--strict' in sys.argv and hits:
    sys.exit(1)
