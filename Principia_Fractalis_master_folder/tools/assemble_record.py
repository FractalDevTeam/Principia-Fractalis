#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Assemble backmatter/revision_record.tex from backmatter/record/*.tex.

WHY THIS EXISTS. The record is one 310 KB file and every chapter revision
appends to it, so two agents revising two chapters at once clobber each other --
that nearly happened on 2026-12-17 and was caught only because one agent
messaged the other. Ten live tools open `backmatter/revision_record.tex`
directly (gate_rev2, gate_restore0607, gate_nsym, gate_measured,
forward_citation_check, check_marker_coverage, verify_absent2,
gate_four_repairs, context_check.sh, status.sh), so the record CANNOT become a
shell of \input lines -- coverage() would see zero entries and every marker
would report NO ENTRY IN RECORD.

So the direction is inverted: the per-chapter PARTS are the source of truth and
`revision_record.tex` is GENERATED from them by concatenation. No tool changes,
no main.tex change, and the generated file is byte-identical to what the parts
hold.

  part naming   00_head.tex        preamble + \chapter* + the provenance sections
                chNN.tex           one \section*{Chapter NN --- ...} block
                chNNx.tex          a split continuation of chNN, x = a,b,c...
                appH.tex           one \section*{Appendix H --- ...} block

Ordering is by explicit key, never lexical: 'appH' sorts before 'ch01' in ASCII
and the appendix must come last.

Usage:  python3 tools/assemble_record.py [--check]
        --check  assemble to a temp file and diff; write nothing.
"""
import io, os, re, sys

R = os.environ.get('PF_REV2_ROOT',
                   os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PARTS = os.path.join(R, 'backmatter', 'record')
REC = os.path.join(R, 'backmatter', 'revision_record.tex')


# Appendices whose file name carries no letter, with the (letter-rank, sub-rank)
# that places each where main.tex inputs it. appendix_grothendieck.tex is input
# between appG_notation and appH_numerical_validation, so it ranks after G.
_NAMED_PARTS = {
    'appGroth.tex': (ord('G'), 1),
}


def key(fn):
    """Explicit sort key. Unknown names are a hard error, never a silent drop.

    Order follows main.tex, which is the order a reader meets the material in:
    front matter, chapters, then the appendices as main.tex inputs them. That
    order is NOT alphabetical -- main.tex inputs appG_notation, then
    appendix_grothendieck, then appH_numerical_validation -- so an appendix
    whose file name carries no letter sorts by an explicit sub-rank.
    """
    if fn == '00_head.tex':
        return (0, 0, 0, '')
    if fn == '00_front.tex':          # front-matter entries, after the preamble
        return (0, 1, 0, '')
    m = re.match(r'^ch(\d{2})([a-z]?)\.tex$', fn)
    if m:
        return (1, int(m.group(1)), 0, m.group(2))
    m = re.match(r'^app([A-Z])\.tex$', fn)
    if m:
        return (2, ord(m.group(1)), 0, '')
    if fn in _NAMED_PARTS:
        rank, sub = _NAMED_PARTS[fn]
        return (2, rank, sub, '')
    raise SystemExit(
        'assemble_record: unrecognised part name %r in %s\n'
        '  expected 00_head.tex, 00_front.tex, chNN[a-z].tex, appX.tex, or a\n'
        '  name listed in _NAMED_PARTS. Add it there with the rank matching its\n'
        '  position in main.tex -- do not rename the part to fit the regex: the\n'
        '  part name is what tells a reader which file it covers.' % (fn, PARTS))


def main():
    if not os.path.isdir(PARTS):
        raise SystemExit('assemble_record: no parts directory %s' % PARTS)
    names = [f for f in os.listdir(PARTS)
             if f.endswith('.tex') and '.pre-' not in f and '.orig-' not in f]
    if not names:
        raise SystemExit('assemble_record: parts directory is empty -- refusing '
                         'to overwrite the record with nothing')
    names.sort(key=key)

    chunks = []
    for fn in names:
        t = io.open(os.path.join(PARTS, fn), encoding='utf-8', newline='').read()
        if not t.strip():
            raise SystemExit('assemble_record: part %s is empty -- refusing' % fn)
        chunks.append(t)
    out = ''.join(chunks)

    old = ''
    if os.path.exists(REC):
        old = io.open(REC, encoding='utf-8', newline='').read()

    if '--check' in sys.argv:
        same = (out == old)
        print('parts: %d   assembled: %d B   on disk: %d B   %s'
              % (len(names), len(out.encode('utf-8')),
                 len(old.encode('utf-8')),
                 'IDENTICAL' if same else 'DIFFERS'))
        return 0 if same else 1

    # a shrink of more than 5% is a lost part, not an edit -- stop.
    if old and len(out) < 0.95 * len(old):
        raise SystemExit('assemble_record: assembled %d B vs %d B on disk '
                         '(>5%% shrink) -- a part is missing; refusing to write'
                         % (len(out), len(old)))

    tmp = REC + '.tmp-assemble'
    with io.open(tmp, 'w', encoding='utf-8', newline='') as fh:
        fh.write(out)
    os.replace(tmp, REC)
    print('assemble_record: %d parts -> %s (%d B)%s'
          % (len(names), os.path.relpath(REC, R), len(out.encode('utf-8')),
             '' if out == old else '  [CHANGED]'))
    return 0


if __name__ == '__main__':
    sys.exit(main())
