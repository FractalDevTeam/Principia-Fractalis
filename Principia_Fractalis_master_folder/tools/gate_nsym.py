# -*- coding: utf-8 -*-
"""Gate on the ch22 (Navier-Stokes) / ch23 (Yang-Mills) revision, 2026-12-18.

Ports sections 1-4 of tools/gate_restore0607.py to ch22/ch23.  Same \\verb- and
\\texttt-aware delimiter counting -- do NOT replace it with a naive counter:
the double-escaped regex that shipped in gate_rev2.py matched nothing and
fabricated a false imbalance.

  1. every \\ref resolves against tree-wide labels; no duplicate labels
  2. brace / math / environment balance on every touched file
  3. marker coverage, both directions
  4. nothing deleted: GONE = 0 for ch22 and ch23
"""
import io, os, re, sys
from collections import Counter
from difflib import SequenceMatcher

sys.stdout.reconfigure(encoding='utf-8')
BS = chr(92)
_posix = os.path.expanduser('~/pf-rev2-20261213')
R = os.environ.get('PF_REV2_ROOT') or (
    _posix if os.path.isdir(_posix)
    else r'\\wsl.localhost\Ubuntu\home\xluxx\pf-rev2-20261213')
CH22 = os.path.join(R, 'chapters', 'ch22_navier_stokes.tex')
CH23 = os.path.join(R, 'chapters', 'ch23_yang_mills.tex')
REC = os.path.join(R, 'backmatter', 'revision_record.tex')
TOUCHED = [('ch22_navier_stokes.tex', CH22), ('ch23_yang_mills.tex', CH23),
           ('revision_record.tex', REC)]
GONE_PAIRS = [('ch22', CH22), ('ch23', CH23)]
fail = 0


def rd(p):
    return io.open(p, encoding='utf-8').read()


def all_tex():
    out = []
    for root, dirs, files in os.walk(R):
        for f in files:
            if f.endswith('.tex'):          # excludes .orig-* and .pre-*
                out.append(os.path.join(root, f))
    return sorted(out)


def devern(t):
    """Strip \\verb<d>...<d> payloads (any delimiter) -- LaTeX never parses them."""
    return re.sub(re.escape(BS) + r'verb(\S)(.*?)\1', '', t, flags=re.S)


def detexttt(t):
    """Collapse \\texttt{...} bodies (one nesting level) to a neutral token."""
    return re.sub(re.escape(BS) + r'texttt\{(?:[^{}]|\{[^{}]*\})*\}', 'XX', t)


def strip_literals(t):
    t = devern(t)
    t = detexttt(t)
    for esc in ('$', '{', '}', '%', '&', '#', '_'):
        t = t.replace(BS + esc, '')
    return t


def envcount(t, kw):
    out = Counter()
    for part in t.split(BS + kw + '{')[1:]:
        n = part.split('}')[0].strip()
        if n and all(c.isalpha() or c == '*' for c in n):
            out[n] += 1
    return out


# ---------------------------------------------------------------- 1. refs
print('########## 1. every \\ref resolves against tree-wide labels ##########')
labels = set()
files = all_tex()
for p in files:
    labels.update(re.findall(r'\\label\{([^}]*)\}', devern(rd(p))))
print('  .tex files scanned: %d   labels defined corpus-wide: %d' % (len(files), len(labels)))
dangling = []
REFPAT = re.compile(r'\\(?:page|eq|auto|c|C|name|v|V|f|F)?ref\*?\{([^}]*)\}')
HYPPAT = re.compile(r'\\hyperref\[([^\]]*)\]')
for name, p in TOUCHED:
    t = devern(rd(p))
    used = set()
    for m in REFPAT.finditer(t):
        used.update(x.strip() for x in m.group(1).split(','))
    used.update(m.group(1).strip() for m in HYPPAT.finditer(t))
    bad = sorted(r for r in used if r and r not in labels)
    print('  %-26s %3d distinct refs   %s'
          % (name, len(used), 'all resolve' if not bad else 'DANGLING: %s' % bad))
    dangling += bad
tree_bad = {}
for p in files:
    t = devern(rd(p))
    used = set()
    for m in REFPAT.finditer(t):
        used.update(x.strip() for x in m.group(1).split(','))
    used.update(m.group(1).strip() for m in HYPPAT.finditer(t))
    b = sorted(r for r in used if r and r not in labels)
    if b:
        tree_bad[os.path.basename(p)] = b
print('  tree-wide dangling refs: %d%s'
      % (sum(len(v) for v in tree_bad.values()),
         '' if not tree_bad else '  ' + repr(tree_bad)))
if dangling:
    fail += 1

dupes = Counter()
for p in files:
    for l in re.findall(r'\\label\{([^}]*)\}', devern(rd(p))):
        dupes[l] += 1
md = {k: v for k, v in dupes.items() if v > 1}
print('  labels defined more than once: %d%s' % (len(md), '' if not md else '  ' + repr(md)))
if md:
    fail += 1

# ------------------------------------------------- 2. balance per touched file
print()
print('########## 2. brace / math / environment balance, \\verb- and \\texttt-aware ##########')
for name, p in TOUCHED:
    c = strip_literals(rd(p))
    b, e = envcount(c, 'begin'), envcount(c, 'end')
    bad = [(k, b[k], e[k]) for k in sorted(set(b) | set(e)) if b[k] != e[k]]
    ob, cb, dd = c.count('{'), c.count('}'), c.count('$')
    od, cd = c.count('\\['), c.count('\\]')
    ok = (not bad) and ob == cb and dd % 2 == 0 and od == cd
    print('  %-26s %s  braces %d/%d  $ %d (%s)  \\[ %d / \\] %d  env %d/%d%s'
          % (name, 'OK  ' if ok else 'FAIL', ob, cb, dd,
             'even' if dd % 2 == 0 else 'ODD', od, cd,
             sum(b.values()), sum(e.values()),
             '' if not bad else '  UNBALANCED %s' % bad))
    if not ok:
        fail += 1

# ------------------------------------------------------- 3. marker coverage
print()
print('########## 3. marker coverage, both directions ##########')
rec = rd(REC)
entries = re.findall(r'\\subsection\*\{(R\d+\.\d+)\s*---\s*([^}]*)\}', rec)
entry_keys = set(k for k, _ in entries)
chap_text = {}
for f in sorted(os.listdir(os.path.join(R, 'chapters'))):
    if f.endswith('.tex'):
        chap_text[f] = rd(os.path.join(R, 'chapters', f))
marks = Counter()
for t in chap_text.values():
    for m in re.findall(r'\\revmark\{(R\d+\.\d+)\}', t):
        marks[m] += 1
print('  record entries %d   distinct markers in text %d   marker uses %d'
      % (len(entries), len(marks), sum(marks.values())))
unresolved = sorted(m for m in marks if m not in entry_keys)
mine = [m for m in unresolved if m.startswith(('R22.', 'R23.'))]
others = [m for m in unresolved if m not in mine]
print('  markers with no record entry, ch22/ch23: %s' % (mine or 'none'))
print('  markers with no record entry, OTHER chapters (reported, not failed '
      'by this gate -- another revision pass in flight): %s' % (others or 'none'))
if mine:
    fail += 1
NO_MARKER_OK = {'R3.6', 'R4.9'}
missing = [(k, t) for k, t in entries
           if k not in marks and k not in NO_MARKER_OK
           and 'verification status' not in t.lower()]
print('  substantive entries with no in-text marker: %s'
      % ([k for k, _ in missing] or 'none'))
if missing:
    fail += 1
for k in ('R22.1', 'R22.2', 'R22.3', 'R22.4', 'R22.5', 'R22.6', 'R22.7',
          'R23.1', 'R23.2', 'R23.3', 'R23.4', 'R23.5'):
    inrec = ('\\subsection*{%s ' % k) in rec
    print('  %-6s record entry %-7s  in-text markers %d'
          % (k, 'PRESENT' if inrec else 'ABSENT', marks[k]))
    if not inrec:
        fail += 1

# --------------------------------------------------------- 4. GONE = 0
print()
print('########## 4. nothing deleted: GONE = 0 for ch22 and ch23 ##########')
n = lambda t: re.sub(r'\s+', ' ', t).strip()
recn = n(rec)
for tag, path in GONE_PAIRS:
    O = rd(path + '.orig-20261213')
    ch = n(rd(path))
    hay = ch + ' ||| ' + recn
    tot = nv = gone = partial = rewrap = 0
    worst = []
    for line in O.split('\n'):
        s = n(line)
        if len(s) < 25:
            continue
        tot += 1
        if s in hay:
            continue
        nv += 1
        best = max(SequenceMatcher(None, s, t, autojunk=False)
                   .find_longest_match(0, len(s), 0, len(t)).size for t in (ch, recn))
        cov = best / len(s)
        if cov < 0.30:
            gone += 1
            worst.append(s)
        elif cov < 0.60:
            partial += 1
        else:
            rewrap += 1
    print('  %s  original lines >=25ch %4d   not-verbatim %3d   REWRAP %3d  PARTIAL %3d  GONE %d'
          % (tag, tot, nv, rewrap, partial, gone))
    for s in worst[:6]:
        print('      GONE: %s' % s[:100])
    if gone:
        fail += 1

print()
print('GATE: %s' % ('PASS' if not fail else 'FAIL (%d)' % fail))
sys.exit(1 if fail else 0)
