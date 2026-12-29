#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Gate for the four repairs of 2026-12-17 (94.3 %, ch07 peak law / coincidence,
appendix H figure provenance, the recovered 0.95 provenance).

Same four checks as tools/final_check_r917.sh, ported to Python and
parametrized over a touched-file list instead of hardcoding ch09:

  1. every \ref/\eqref/\cref in a touched file resolves against the
     TREE-WIDE label universe                            (from check_refs.py)
  2. LaTeX balance per touched file, \verb- and \texttt-aware
                                                         (from gate_rev2.py)
  3. no published line lost: every non-blank line of each baseline is still
     present in its file OR in the revision record        (from final_check_r917.sh §3)
  4. marker coverage BOTH ways over the whole tree, markers R<pfx>.<n> with
     an alphanumeric prefix so RH.1 is seen                (from check_marker_coverage.py)

Root is a UNC path: wsl.exe is down, the tree is reached as a filesystem.
"""
import io, os, re, sys, glob

R = r'\\wsl.localhost\Ubuntu\home\xluxx\pf-rev2-20261213'
REC = os.path.join(R, 'backmatter', 'revision_record.tex')
BS = chr(92)

# files this repair pass touched, each with the baseline it must not lose a line of
TOUCHED = [
    ('main.tex',                                      'main.tex.pre-fourrepairs'),
    (r'frontmatter\prologue.tex',                     r'frontmatter\prologue.tex.orig-20261213'),
    (r'frontmatter\preface.tex',                      r'frontmatter\preface.tex.orig-20261213'),
    (r'chapters\ch06_consciousness.tex',              r'chapters\ch06_consciousness.tex.orig-20261213'),
    (r'chapters\ch07_constants.tex',                  r'chapters\ch07_constants.tex.orig-20261213'),
    (r'chapters\ch27_dark_energy_expansion.tex',      r'chapters\ch27_dark_energy_expansion.tex.orig-20261213'),
    (r'chapters\ch28_early_universe.tex',             r'chapters\ch28_early_universe.tex.orig-20261213'),
    (r'chapters\ch29_observational_tests.tex',        r'chapters\ch29_observational_tests.tex.orig-20261213'),
    (r'chapters\ch32_consciousness_quantification.tex', r'chapters\ch32_consciousness_quantification.tex.orig-20261213'),
    (r'appendices\appH_numerical_validation.tex',     r'appendices\appH_numerical_validation.tex.orig-20261213'),
    (r'backmatter\revision_record.tex',               r'backmatter\revision_record.tex.pre-fourrepairs'),
]

MARK = re.compile(r'\\revmark\{(R[0-9A-Za-z]+\.\d+)\}')
ENTRY = re.compile(r'\\subsection\*\{(R[0-9A-Za-z]+\.\d+)\s*---\s*([^}]*)\}')

# entries that legitimately carry no in-text marker (as declared by the record itself)
NO_MARKER_OK = {'R3.6', 'R4.9'}


def read(p):
    return io.open(p, encoding='utf-8', newline='', errors='replace').read()


def strip_literals(t):
    r"""Remove what is not a delimiter: \verb content, \texttt content, escapes."""
    t = re.sub(r'\\verb(.)(.*?)\1', '', t, flags=re.S)
    prev = None
    while prev != t:                       # \texttt-aware, innermost first
        prev = t
        t = re.sub(r'\\texttt\{[^{}]*\}', 'X', t)
    for esc in ('$', '{', '}', '%', '&', '#', '_'):
        t = t.replace(BS + esc, '')
    return t


def envcount(t, kw):
    from collections import Counter
    out = Counter()
    for part in t.split(BS + kw + '{')[1:]:
        n = part.split('}')[0].strip()
        if n and all(c.isalpha() or c == '*' for c in n):
            out[n] += 1
    return out


fail = 0
PRE_EXISTING = []     # losses against .orig-20261213 that predate this pass
rectxt = read(REC)

# ---------------------------------------------------------------- 1. refs
print('########## 1. every \\ref in a touched file resolves (tree-wide labels) ##########')
labels, dups = {}, []
for f in sorted(glob.glob(os.path.join(R, '**', '*.tex'), recursive=True)):
    if '.orig-20261213' in f or '.pre-' in f:
        continue
    t = re.sub(r'(?m)^\s*%.*$', '', read(f))
    t = re.sub(r'\\verb(.)(.*?)\1', '', t, flags=re.S)
    for m in re.finditer(r'\\label\{([^}]*)\}', t):
        k = m.group(1)
        if k in labels:
            dups.append((k, labels[k], os.path.basename(f)))
        labels[k] = os.path.basename(f)
print('  labels defined tree-wide: %d' % len(labels))
dangling = []
for rel, _ in TOUCHED:
    t = re.sub(r'(?m)^\s*%.*$', '', read(os.path.join(R, rel)))
    t = re.sub(r'\\verb(.)(.*?)\1', '', t, flags=re.S)
    for m in re.finditer(r'\\(?:ref|eqref|cref|Cref|autoref|pageref)\{([^}]*)\}', t):
        for k in m.group(1).split(','):
            if k.strip() and k.strip() not in labels:
                dangling.append((k.strip(), rel, t[:m.start()].count('\n') + 1))
print('  DANGLING REFERENCES: %d' % len(dangling))
for k, f, n in dangling:
    print('    %-34s %s:%d' % (k, f, n))
print('  DUPLICATE LABELS: %d' % len(dups))
for k, a, b in dups:
    print('    %-34s %s and %s' % (k, a, b))
fail += 1 if (dangling or dups) else 0

# ---------------------------------------------------------------- 2. balance
print()
print('########## 2. LaTeX balance per touched file (\\verb- and \\texttt-aware) ##########')
for rel, _ in TOUCHED:
    c = strip_literals(read(os.path.join(R, rel)))
    b, e = envcount(c, 'begin'), envcount(c, 'end')
    bad = [(k, b[k], e[k]) for k in sorted(set(b) | set(e)) if b[k] != e[k]]
    ob, cb, dollar = c.count('{'), c.count('}'), c.count('$') % 2
    ok = (not bad) and ob == cb and dollar == 0
    print('  %-50s %s  env %d/%d  braces %d/%d (%+d)  $ %s'
          % (rel, 'OK  ' if ok else 'FAIL', sum(b.values()), sum(e.values()),
             ob, cb, ob - cb, 'even' if dollar == 0 else 'ODD'))
    if bad:
        print('        unbalanced environments: %s' % bad)
    if not ok:
        fail += 1

# ---------------------------------------------------------------- 3. nothing lost
# Whitespace-normalised, reflow-tolerant: a baseline line counts as preserved if
# it still appears verbatim in the file or in the record, OR if every piece of it
# of 5+ consecutive words does (a withdrawn passage quoted in the record is
# re-wrapped, so its line breaks move; the words do not).
#
# Two further normalisations, each deliberate:
#   * MARKUP is not wording. A sentence quoted in the record loses its \item,
#     its \caption{, its \boxed{ and its ** -- the words and the numbers are
#     what the "nothing deleted" rule protects, so structural commands and
#     trailing punctuation are stripped from both sides before comparing.
#   * A SEAM of at most two words is where a quotation was cut out of its
#     sentence ("...that precision, AND only 23 of..."). A gap is tolerated
#     only if it is <= 2 words and contains no digit and no backslash, so no
#     number and no command can hide in one.
MINRUN = 5
SEAM = 2

MARKUP = re.compile(
    r'\\(?:item|noindent|centering|hline|quad|qquad|medskip|smallskip|'
    r'textbf|textit|emph|texttt|text|mathbf|mathrm|boxed|caption|label|'
    r'begin|end|section|subsection|subsubsection|paragraph|chapter|'
    r'left|right|big|Big|displaystyle|large|Large|small)\b\*?')


def norm(t):
    t = MARKUP.sub(' ', t)
    t = t.replace('**', ' ')
    t = t.replace(BS + BS, ' ').replace(BS + '&', ' ')   # row break, escaped amp
    for ch in '${}*&':                                   # & is tabular markup
        t = t.replace(ch, ' ')
    t = re.sub(r'\s+', ' ', t)
    return ' '.join(w.strip('.,;:`\'"') for w in t.split())


def longest_from(words, i, hay):
    """Longest run of words starting at i that occurs in hay; returns its length."""
    lo, hi = 0, len(words) - i
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ' '.join(words[i:i + mid]) in hay:
            lo = mid
        else:
            hi = mid - 1
    return lo


def shortfall(line, hay):
    """None if the line survives (long runs, seams only), else the lost gap."""
    words = line.split()
    if len(words) <= MINRUN:
        return None if line in hay else line
    def bad(g):
        # a gap survives if it is a short connective seam carrying no number and
        # no command, or if its own words do still occur together somewhere
        if ' '.join(g) in hay:
            return False
        return len(g) > SEAM or any(re.search(r'[0-9\\]', w) for w in g)

    i, gap, worst = 0, [], None
    while i < len(words):
        n = longest_from(words, i, hay)
        if n < MINRUN:
            gap.append(words[i])
            i += 1
        else:
            if gap:
                if bad(gap):
                    worst = worst or ' '.join(gap)
                gap = []
            i += n
    if gap and bad(gap):
        worst = worst or ' '.join(gap)
    return worst


def losscheck(rel, base, label):
    """Returns (total, verbatim, reflowed, [lost]) or None if no baseline."""
    bp = os.path.join(R, base)
    if not os.path.exists(bp):
        return None
    hay = norm(read(os.path.join(R, rel))) + ' || ' + nrec
    tot = exact = reflow = 0
    lost = []
    for line in read(bp).split('\n'):
        s = norm(line).strip()
        if not s:
            continue
        tot += 1
        if s in hay:
            exact += 1
            continue
        sf = shortfall(s, hay)
        if sf is None:
            reflow += 1
        else:
            lost.append((s, sf))
    print('    %-12s base %-15s lines %4d  verbatim %4d  reflowed %3d  LOST %d'
          % (label, base.split('.')[-1], tot, exact, reflow, len(lost)))
    for s, sf in lost[:4]:
        print('          LOST: %s' % s[:86])
        print('            missing: %s' % sf[:74])
    return (tot, exact, reflow, lost)


print()
print('########## 3. no published line lost (file OR revision record) ##########')
print('  whitespace- and markup-normalised; a line survives if present verbatim,')
print('  or in runs of %d+ consecutive words with gaps of <=%d connective words' % (MINRUN, SEAM))
print('  (a gap containing any digit or any backslash command is never tolerated)')
print()
nrec = norm(rectxt)
for rel, base in TOUCHED:
    print('  %s' % rel)
    pre = losscheck(rel, rel + '.pre-fourrepairs', 'this pass')
    if pre is None:
        print('    this pass    NO BACKUP')
        fail += 1
    elif pre[3]:
        fail += 1
    if base != rel + '.pre-fourrepairs':
        cum = losscheck(rel, base, 'whole rev')
        if cum is None:
            print('    whole rev    no .orig-20261213 baseline')
        elif cum[3]:
            PRE_EXISTING.append((rel, len(cum[3])))

# ---------------------------------------------------------------- 4. markers
print()
print('########## 4. marker coverage, both directions, whole tree ##########')
entries = ENTRY.findall(rectxt)
ids = {k for k, _ in entries}
marks = {}
for f in sorted(glob.glob(os.path.join(R, '**', '*.tex'), recursive=True)):
    if '.orig-20261213' in f or '.pre-' in f:
        continue
    for m in MARK.findall(read(f)):
        marks.setdefault(m, set()).add(os.path.relpath(f, R))
print('  record entries: %d   distinct markers in text: %d' % (len(entries), len(marks)))
missing_entry = sorted(m for m in marks if m not in ids)
print('  MARKERS WITH NO RECORD ENTRY: %d %s'
      % (len(missing_entry), missing_entry if missing_entry else ''))
orphan = [(k, t) for k, t in entries
          if k not in marks and k not in NO_MARKER_OK
          and 'verification status' not in t.lower()]
print('  ENTRIES WITH NO MARKER IN THE TEXT: %d' % len(orphan))
for k, t in orphan:
    print('    %-8s %s' % (k, t[:80]))
if missing_entry or orphan:
    fail += 1
print()
print('  this pass\'s markers:')
for k in ('R6.8', 'R7.19', 'R7.20', 'R27.1', 'R28.1', 'R29.1', 'RH.1'):
    print('    %-7s entry %-7s sites: %s'
          % (k, 'yes' if k in ids else 'NO',
             ', '.join(sorted(marks.get(k, ['NONE'])))))

if PRE_EXISTING:
    print()
    print('  NOTE -- losses against .orig-20261213 that PREDATE this pass')
    print('  (earlier revision-2 passes; outside the scope of these four repairs):')
    for rel, n in PRE_EXISTING:
        print('    %-50s %d' % (rel, n))

print()
print('GATE: %s' % ('PASS' if not fail else 'FAIL (%d)' % fail))
sys.exit(1 if fail else 0)
