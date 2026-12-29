#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""The gate checks that every \revmark resolves to a record entry. It has never
checked the converse: that every record entry is POINTED AT from the text.

Revision 2: "Put a small marker in the text where information was updated,
pointing to the back." An entry with no marker is a correction a referee reading
the chapter would never be sent to.

Status-type entries (verification status) legitimately have no single site.
Everything else should.
"""
import io, os, re, glob

R = os.path.expanduser('~/pf-rev2-20261213')
rec = io.open(os.path.join(R, 'backmatter', 'revision_record.tex'),
              encoding='utf-8', newline='').read()

# every entry id and its title
entries = re.findall(r'\\subsection\*\{(R\d+\.\d+)\s*---\s*([^}]*)\}', rec)

# every marker used anywhere in the chapters
marks = set()
for f in glob.glob(os.path.join(R, 'chapters', '*.tex')):
    if f.endswith('.orig-20261213'):
        continue
    t = io.open(f, encoding='utf-8', newline='').read()
    marks.update(re.findall(r'\\revmark\{(R\d+\.\d+)\}', t))

print('record entries: %d   distinct markers in text: %d' % (len(entries), len(marks)))
print()
orphans = [(k, ttl) for k, ttl in entries if k not in marks]
status = [x for x in orphans if 'verification status' in x[1].lower()]
real = [x for x in orphans if 'verification status' not in x[1].lower()]

print('ENTRIES WITH NO MARKER IN THE TEXT: %d' % len(orphans))
print('  of which status/ledger entries (expected): %d' % len(status))
print()
if real:
    print('  NEEDING A MARKER:')
    for k, ttl in real:
        print('    %-7s %s' % (k, ttl[:88]))
else:
    print('  none needing a marker')

# markers with no entry (the gate covers this, but confirm here independently)
ids = {k for k, _ in entries}
dangling = sorted(m for m in marks if m not in ids)
print()
print('MARKERS WITH NO ENTRY: %d %s' % (len(dangling), dangling if dangling else ''))
