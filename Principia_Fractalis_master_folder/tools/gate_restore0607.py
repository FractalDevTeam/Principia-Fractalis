# -*- coding: utf-8 -*-
"""Gate on the R6.9 / R7.21 preservation repair.

Ports tools/final_check_r917.sh sections 1, 2 and 4 and tools/gate_rev2.py's
balance() to the UNC path, and is \\verb- and \\texttt-aware:

  * \\verb|...| payloads are stripped before counting ANY delimiter and before
    collecting labels/refs -- LaTeX does not parse them.
  * \\texttt{...} bodies are collapsed to a single token, so a \\_ or \\{ inside
    one cannot be mistaken for a delimiter.
  * escaped \\$ \\{ \\} \\% \\& \\# \\_ are removed before counting.

The shipped gate_rev2.py strip_literals() has a double-escaped \\verb regex
(r'\\\\verb(.)(.*?)\\1') that matches nothing and whose \\1 is not a
backreference; that is the naive counter that fabricated a false imbalance.
Fixed here.
"""
import io, os, re, sys
from collections import Counter
from difflib import SequenceMatcher

sys.stdout.reconfigure(encoding='utf-8')
BS = chr(92)
_posix = os.path.expanduser('~/pf-rev2-20261213')
R = _posix if os.path.isdir(_posix) else r'\\wsl.localhost\Ubuntu\home\xluxx\pf-rev2-20261213'
CH6 = os.path.join(R, 'chapters', 'ch06_consciousness.tex')
CH7 = os.path.join(R, 'chapters', 'ch07_constants.tex')
REC = os.path.join(R, 'backmatter', 'revision_record.tex')
CH20 = os.path.join(R, 'chapters', 'ch20_riemann_hypothesis.tex')
CH21 = os.path.join(R, 'chapters', 'ch21_p_vs_np.tex')
CH25 = os.path.join(R, 'chapters', 'ch25_hodge_conjecture.tex')
TOUCHED = [('ch06_consciousness.tex', CH6), ('ch07_constants.tex', CH7),
           ('ch20_riemann_hypothesis.tex', CH20), ('ch21_p_vs_np.tex', CH21),
           ('ch25_hodge_conjecture.tex', CH25),
           ('revision_record.tex', REC)]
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
# tree-wide too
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

# duplicate labels (a label reproduced live in the record would show here)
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
# WIDENED 2026-12-18: was chapters/ only, so a marker in frontmatter/,
# backmatter/ or appendices/ was invisible and a correctly-marked entry
# reported as unmarked (R23.6 -> notation.tex + glossary.tex).
chap_text = {}
for _sub in ('chapters', 'frontmatter', 'backmatter', 'appendices'):
    _d = os.path.join(R, _sub)
    if not os.path.isdir(_d):
        continue
    for f in sorted(os.listdir(_d)):
        if f.endswith('.tex') and '.orig-' not in f and '.pre-' not in f:
            chap_text[_sub + '/' + f] = rd(os.path.join(_d, f))
marks = Counter()
for t in chap_text.values():
    for m in re.findall(r'\\revmark\{(R\d+\.\d+)\}', t):
        marks[m] += 1
print('  record entries %d   distinct markers in text %d   marker uses %d'
      % (len(entries), len(marks), sum(marks.values())))
unresolved = sorted(m for m in marks if m not in entry_keys)
print('  markers with no record entry: %s' % (unresolved or 'none'))
if unresolved:
    fail += 1
NO_MARKER_OK = {'R3.6', 'R4.9'}
missing = [(k, t) for k, t in entries
           if k not in marks and k not in NO_MARKER_OK
           and 'verification status' not in t.lower()]
print('  substantive entries with no in-text marker: %s'
      % ([k for k, _ in missing] or 'none'))
if missing:
    fail += 1
for k in ('R6.9', 'R7.21'):
    inrec = ('\\subsection*{%s ' % k) in rec
    print('  %-6s record entry %-7s  in-text markers %d'
          % (k, 'PRESENT' if inrec else 'ABSENT', marks[k]))
    if not inrec or marks[k] == 0:
        fail += 1

# --------------------------------------------------------- 4. GONE = 0
print()
print('########## 4. nothing deleted: GONE = 0 against each baseline ##########')
n = lambda t: re.sub(r'\s+', ' ', t).strip()
recn = n(rec)
for tag, path in (('ch06', CH6), ('ch07', CH7), ('ch20', CH20),
                  ('ch21', CH21), ('ch25', CH25)):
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
    for s in worst[:5]:
        print('      GONE: %s' % s[:90])
    if gone:
        fail += 1

# ------------------------------------------------ 5. chapter claims untouched
print()
print('########## 5. chapters gained only markers (no prose changed) ##########')
for name, p in (('ch06_consciousness.tex', CH6), ('ch07_constants.tex', CH7)):
    a = rd(p + '.pre-restore0607')
    b = rd(p)
    k = 'R6.9' if '06' in name else 'R7.21'
    stripped = b.replace('\\revmark{%s}' % k, '')
    same = stripped == a
    print('  %-26s %s  (removing every \\revmark{%s} restores the pre-patch bytes exactly)'
          % (name, 'IDENTICAL' if same else 'DIFFERS', k))
    if not same:
        fail += 1

print()
print('GATE: %s' % ('PASS' if not fail else 'FAIL (%d)' % fail))
sys.exit(1 if fail else 0)
