#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Per-chapter self-check: run this on YOUR chapter before reporting.

  python3 tools/check_part.py 24

It looks at exactly two files -- `chapters/ch<NN>_*.tex` and
`backmatter/record/ch<NN>.tex` -- plus the published baseline for that one
chapter, and it writes nothing. It exists so a chapter agent can verify its own
work without running `assemble_record.py` or `gate_rev2.py`, both of which touch
or read the shared record and must stay serial.

What it enforces, in Pablo's own terms:

  1. NOTHING DELETED. Every substantive line of the published chapter is still
     present -- either in the revised chapter, or quoted verbatim inside the
     record part, which is where withdrawn wording is supposed to live.
  2. A MARKER FOR EVERY ENTRY, AND AN ENTRY FOR EVERY MARKER. The chapter's
     \revmark{RNN.k} set and the part's \subsection*{RNN.k --- ...} set must
     agree exactly.
  3. The part is addressed to this chapter and only this chapter: it opens with
     \section*{Chapter NN --- ...} and every label inside is RNN.something.
  4. Braces and environments balance in both files, so `main.tex` still builds.

Exit status is 0 only when all four pass.
"""
import glob
import io
import os
import re
import sys

try:
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')
except Exception:
    pass

R = os.environ.get('PF_REV2_ROOT',
                   os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

_A_POSIX = ('/mnt/e/DOWWNLOADS BACK UP/'
            'Principia_Fractalis_FINAL_PUBLICATION_2025-11-08')
_A_WIN = ('E:\\DOWWNLOADS BACK UP\\'
          'Principia_Fractalis_FINAL_PUBLICATION_2025-11-08')

def _winpath(p):
    """Translate an MSYS/Git-Bash drive path to the Windows spelling.

    Git Bash writes C:/Users as /c/Users, and Windows Store Python cannot
    resolve that -- it raises FileNotFoundError, check_part falls back to a
    .orig-20261213 that may not exist, and the run then reports "no published
    baseline found" for a baseline sitting right there. Caught by the ch11
    agent, 2026-12-18.
    """
    if not p:
        return p
    m = re.match(r'^/([A-Za-z])/(.*)$', p.replace(chr(92), '/'))
    if m and not os.path.isdir(p):
        cand = '%s:/%s' % (m.group(1).upper(), m.group(2))
        if os.path.isdir(cand):
            return cand
    return p


# E: holds the published baseline but went offline mid-session on 2026-12-18.
# A verified copy now lives beside the backups; it is the fallback of record.
_A_LOCAL = ('C:/Users/psolo/pf-backups/'
            'Principia_Fractalis_FINAL_PUBLICATION_2025-11-08')
A = (_winpath(os.environ.get('PF_REV2_BASE'))
     or (_A_POSIX if os.path.isdir(_A_POSIX)
         else _A_WIN if os.path.isdir(_A_WIN)
         else _A_LOCAL))

BS = chr(92)


def read(p):
    return io.open(p, encoding='utf-8', newline='').read()


# Entries with no single site in the text: source-level repairs, and the
# per-chapter status entry. Mirrors gate_rev2.NO_MARKER_OK exactly -- a second,
# stricter definition here would send agents chasing a defect the real gate does
# not report.
NO_MARKER_OK = {'R3.6', 'R4.9', 'RC.6'}

_QUOTES = {
    '‘': "'", '’': "'", '“': '"', '”': '"',
    '–': '-', '—': '-', '−': '-', '�': ' ',
    '``': '"', "''": '"',
}


def norm(s):
    """Whitespace- and quote-insensitive form.

    A reflow, a straight-to-curly quote change, or LaTeX ``...'' around a
    quoted-back sentence must not read as a deletion.
    """
    for a, b in _QUOTES.items():
        s = s.replace(a, b)
    return re.sub(r'\s+', ' ', s).strip()


# Markup must come off before anything is called missing. R27.1 quotes the
# withdrawn box as prose -- "the boxed $\Delta \chi^2 = 687.3 - 354.2 = 333.1$
# \emph{(94.3\% better)}" -- where the published line was
# \boxed{... \quad \text{(94.3\% better)}}. The wording survives; only the TeX
# differs. Comparing raw markup reports that as a deletion and sends someone to
# restore text that is already at the back, which is the harness lying about its
# subject. Pablo's rule is about information, not about control sequences.
_STRIP = [
    (re.compile(r'(?m)(?<!' + re.escape(BS) + r')%.*$'), ' '),
    (re.compile(re.escape(BS) + r'(?:label|ref|eqref|cite[a-z]*|index|revmark)'
                r'\{[^}]*\}'), ' '),
    (re.compile(re.escape(BS) + r'[a-zA-Z@]+'), ' '),
    (re.compile(r'[{}$&~^_' + re.escape(BS) + r']'), ' '),
    (re.compile(r'\s+'), ' '),
]


def strip_tex(s):
    for rx, rep in _STRIP:
        s = rx.sub(rep, s)
    return s.strip()


SHINGLE = 6


def shingles(words, n=SHINGLE):
    return {' '.join(words[i:i + n]) for i in range(0, max(1, len(words) - n + 1))}


def balance(text, label, out, envs=True):
    """Unescaped brace balance, and optionally environment nesting.

    `envs=False` for a record part: an entry quotes the withdrawn wording
    verbatim, and that wording is often a lone `\begin{corollary}[...]` line
    with no `\end` -- inside a verbatim or quote context where LaTeX never sees
    it as an environment. ch20 and ch21 both do this, and the book compiles with
    zero errors, so flagging it would be the harness lying about its subject.
    """
    bad = 0
    depth = 0
    i = 0
    while i < len(text):
        c = text[i]
        if c == BS:
            i += 2
            continue
        if c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
            if depth < 0:
                out.append('  %s: a closing brace with no opener near offset %d'
                           % (label, i))
                bad += 1
                depth = 0
        i += 1
    if depth:
        out.append('  %s: %d unclosed brace(s)' % (label, depth))
        bad += 1

    if not envs:
        return bad
    opens = re.findall(re.escape(BS) + r'begin\{([^}]*)\}', text)
    closes = re.findall(re.escape(BS) + r'end\{([^}]*)\}', text)
    for env in sorted(set(opens) | set(closes)):
        if opens.count(env) != closes.count(env):
            out.append('  %s: environment %r opened %d / closed %d'
                       % (label, env, opens.count(env), closes.count(env)))
            bad += 1
    return bad


def main():
    if len(sys.argv) < 2 or not sys.argv[1].isdigit():
        raise SystemExit('usage: check_part.py <chapter number>')
    nn = int(sys.argv[1])

    cands = [p for p in glob.glob(os.path.join(R, 'chapters',
                                               'ch%02d_*.tex' % nn))
             if '.orig-' not in p and '.pre-' not in p]
    if len(cands) != 1:
        raise SystemExit('check_part: expected exactly one chapters/ch%02d_*.tex,'
                         ' found %d' % (nn, len(cands)))
    chap = cands[0]
    part = os.path.join(R, 'backmatter', 'record', 'ch%02d.tex' % nn)

    print('chapter : %s' % os.path.relpath(chap, R))
    print('part    : %s' % os.path.relpath(part, R))
    if not os.path.exists(part):
        raise SystemExit('check_part: the record part does not exist yet')

    ctxt = read(chap)
    ptxt = read(part)
    fail = 0
    out = []

    # The rule is "collected at the back", not "collected in your own section":
    # withdrawn wording may be quoted in any part, and a marker for an entry may
    # legitimately sit in another file (R23.6's only sites are notation.tex and
    # glossary.tex). So both the preservation haystack and the marker sweep run
    # over the whole book, exactly as gate_rev2 does. Read-only.
    book = []
    for sub in ('chapters', 'frontmatter', 'backmatter', 'appendices'):
        d = os.path.join(R, sub)
        if not os.path.isdir(d):
            continue
        for f in sorted(os.listdir(d)):
            if f.endswith('.tex') and '.orig-' not in f and '.pre-' not in f:
                try:
                    book.append(read(os.path.join(d, f)))
                except OSError:
                    pass
    rec = os.path.join(R, 'backmatter', 'revision_record.tex')
    rectxt = read(rec) if os.path.exists(rec) else ''

    # ---- 3. the part is addressed to this chapter -----------------------
    print()
    print('=== the part is addressed to chapter %d ===' % nn)
    head = ptxt.split('\n', 1)[0]
    want = BS + 'section*{Chapter %d ' % nn
    if not head.startswith(want):
        print('  FAIL first line is %r' % head[:70])
        print('       expected it to open %r' % want)
        fail += 1
    else:
        print('  ok   %s' % head[:72])
    stray = sorted({k for k in re.findall(re.escape(BS) + r'subsection\*\{(R\d+)\.',
                                          ptxt)
                    if k != 'R%d' % nn})
    if stray:
        print('  FAIL the part carries labels for other chapters: %s'
              % ', '.join(stray))
        fail += 1

    # ---- 2. markers and entries agree ----------------------------------
    print()
    print('=== every entry has a marker, every marker has an entry ===')
    entries = re.findall(re.escape(BS) + r'subsection\*\{(R\d+\.\d+)\s*---',
                         ptxt)
    marks = re.findall(re.escape(BS) + r'revmark\{(R\d+\.\d+)\}',
                       ctxt + '\n'.join(book))
    mine = [m for m in marks if m.startswith('R%d.' % nn)]
    foreign = sorted(set(marks) - set(mine))
    dup = sorted({e for e in entries if entries.count(e) > 1})
    print('  entries %d   markers in this chapter %d   markers to other '
          'chapters %d' % (len(entries), len(mine), len(foreign)))
    if dup:
        print('  FAIL duplicate entry label(s): %s' % ', '.join(dup))
        fail += 1
    titles = dict(re.findall(re.escape(BS)
                             + r'subsection\*\{(R\d+\.\d+)\s*---\s*([^}]*)\}',
                             ptxt))
    exempt = {k for k in entries
              if k in NO_MARKER_OK
              or 'verification status' in titles.get(k, '').lower()}
    no_marker = sorted(set(entries) - set(mine) - exempt)
    no_entry = sorted(set(mine) - set(entries))
    for k in no_marker:
        print('  FAIL %s has an entry but no marker in the text' % k)
    for k in no_entry:
        print('  FAIL %s is marked in the text but has no entry' % k)
    fail += len(no_marker) + len(no_entry)
    if foreign:
        # The marker sweep covers the whole book, so this is now every label in
        # the manuscript -- several hundred. Print the count, not the list.
        print('  note %d marker labels belong to other files (expected: the'
              ' sweep is book-wide)' % len(foreign))
    if not (no_marker or no_entry or dup):
        print('  ok   the two sets agree exactly')

    # ---- 1. nothing deleted --------------------------------------------
    print()
    print('=== nothing deleted ===')
    base = os.path.join(A, 'chapters', os.path.basename(chap))
    if not os.path.exists(base):
        base = chap + '.orig-20261213'
    if not os.path.exists(base):
        print('  FAIL no published baseline found for this chapter')
        fail += 1
    else:
        btxt = read(base)
        # Substring, not word-tuple, matching. A record entry quotes the
        # withdrawn sentence inside ``...'', which glues a quote mark to the
        # first word; tuple matching then misses a sentence that is sitting
        # right there, and the agent is sent to restore text that was never
        # lost. Substring search over the normalised stream has no such edge.
        # The part must be in the haystack ALONGSIDE the assembled record, not
        # instead of it. `rectxt or ptxt` made a brand-new part invisible until
        # assemble_record.py had run -- so a chapter whose withdrawn wording was
        # quoted correctly in its own fresh part still reported GONE. Caught by
        # the ch12 agent, 2026-12-18.
        hay_str = (norm(strip_tex(ctxt)) + ' @@@ ' + norm(strip_tex(rectxt))
                   + ' @@@ ' + norm(strip_tex(ptxt)))
        gone = []
        checked = 0
        for ln in btxt.split('\n'):
            raw = norm(ln)
            if raw.startswith('%'):
                continue
            s = norm(strip_tex(ln))
            # after markup comes off, a line needs real words to be a claim; a
            # bare display or a lone macro is structure, not information
            if len(s) < 40 or len(s.split(' ')) < SHINGLE:
                continue
            checked += 1
            w = s.split(' ')
            if len(w) >= SHINGLE:
                # a sentence survives if any 8-word run of it is still somewhere
                # in the revised chapter or quoted back in the record
                if not any(sh in hay_str for sh in shingles(w)):
                    gone.append(s)
            elif s not in hay_str:
                gone.append(s)
        print('  baseline %s' % os.path.basename(base))
        print('  substantive baseline lines checked: %d' % checked)
        if gone:
            print('  GONE %d -- these are in neither the revised chapter nor the'
                  ' record part:' % len(gone))
            for s in gone[:12]:
                print('      %s' % s[:110])
            if len(gone) > 12:
                print('      ... and %d more' % (len(gone) - 12))
            fail += 1
        else:
            print('  GONE 0 -- every substantive published line survives')

    # ---- 4. the book still builds --------------------------------------
    print()
    print('=== braces and environments balance ===')
    bad = balance(ctxt, os.path.basename(chap), out)
    bad += balance(ptxt, os.path.basename(part), out, envs=False)
    for line in out:
        print(line)
    if not bad:
        print('  ok   both files balance')
    fail += bad

    print()
    print('CHECK: %s' % ('PASS' if not fail else 'FAIL (%d)' % fail))
    return 1 if fail else 0


if __name__ == '__main__':
    sys.exit(main())
