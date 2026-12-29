#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""ONE-SHOT: split backmatter/revision_record.tex into backmatter/record/*.tex.

Boundaries are derived from the file itself (every line-initial section command
naming a Chapter or an Appendix), never hardcoded, so a miscounted line cannot
silently drop text. Everything before the first chapter section -- preamble,
chapter heading, and the two provenance sections -- becomes 00_head.tex.

The split is verified by reassembly: joining the parts must equal the original
byte for byte, or nothing is written.

No literal backslash pairs appear in this file on purpose: the TeX control
sequence is built with chr(92) so no shell or editor can halve it.
"""
import io, os, sys

R = os.environ.get('PF_REV2_ROOT',
                   os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
REC = os.path.join(R, 'backmatter', 'revision_record.tex')
PARTS = os.path.join(R, 'backmatter', 'record')

SEC = chr(92) + 'section*{'

txt = io.open(REC, encoding='utf-8', newline='').read()

bounds = []
off = 0
for ln in txt.split('\n'):
    if ln.startswith(SEC):
        rest = ln[len(SEC):]
        if rest.startswith('Chapter '):
            tok = rest[len('Chapter '):].split()
            if tok and tok[0].isdigit():
                bounds.append((off, 'ch%02d.tex' % int(tok[0])))
        elif rest.startswith('Appendix '):
            tok = rest[len('Appendix '):].split()
            if tok and len(tok[0]) == 1 and tok[0].isalpha():
                bounds.append((off, 'app%s.tex' % tok[0]))
    off += len(ln) + 1

if not bounds:
    raise SystemExit('split_record: no chapter/appendix sections found')

parts = []
head = txt[:bounds[0][0]]
if not head.strip():
    raise SystemExit('split_record: empty head -- refusing')
parts.append(('00_head.tex', head))
for i, (start, fn) in enumerate(bounds):
    end = bounds[i + 1][0] if i + 1 < len(bounds) else len(txt)
    parts.append((fn, txt[start:end]))

seen = set()
for fn, _b in parts:
    if fn in seen:
        raise SystemExit('split_record: duplicate part name %s -- two sections '
                         'claim the same chapter number' % fn)
    seen.add(fn)

rebuilt = ''.join(b for _f, b in parts)
if rebuilt != txt:
    raise SystemExit('split_record: reassembly is NOT byte-identical -- '
                     'refusing to write (%d vs %d chars)' % (len(rebuilt), len(txt)))

if not os.path.isdir(PARTS):
    os.mkdir(PARTS)
for fn, body in parts:
    with io.open(os.path.join(PARTS, fn), 'w', encoding='utf-8', newline='') as fh:
        fh.write(body)

print('split_record: %d parts, reassembly byte-identical (%d chars)'
      % (len(parts), len(txt)))
for fn, body in parts:
    print('  %-14s %7d B  %s' % (fn, len(body.encode('utf-8')),
                                 body.split('\n', 1)[0][:62]))
