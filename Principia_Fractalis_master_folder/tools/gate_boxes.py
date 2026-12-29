#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""THE BOX GATE -- added 2026-12-13 after Pablo asked "what about the boxes?"

The defect gate matches exact strings, so it misses a corrected claim
PARAPHRASED in the chapter's framing furniture: the opening objectives box, a
section intro, a keyidea/intuitive box, a boxed formula, a summary list, or an
exercise. That furniture is exactly where the published text re-asserts what the
body retracts -- the "two books fighting" pattern.

This sweeps those regions for the CONCEPTS, not the strings.
"""
import io, os, re, sys

BS = chr(92)
R = os.path.expanduser('~/pf-rev2-20261213/chapters')

# regions that frame rather than argue -- where a re-assertion does most damage
REGION_ENVS = ['chapterobjectives', 'keyidea', 'intuitive', 'example',
               'exercise', 'summary', 'abstract']

# per chapter: concept patterns that must NOT survive anywhere, with a
# whitelist of contexts where the phrase is legitimately discussing the fix
CONCEPTS = {
    'ch01_numbers.tex': [
        (r'D_3\([^)]*\)\s*\\equiv\s*n\s*\\pmod\{3\}', 'R1.2 false identity, any form'),
        (r'most compact', 'R1.1 compactness'),
        (r'\\alpha\s*=\s*e\b', 'R1.5 alpha = e'),
        (r'\\alpha\s*=\s*1/2', 'R1.5 alpha = 1/2'),
    ],
    'ch09_spectral_unity.tex': [
        (r'This proves P', 'R9.7 proof claim'),
        (r'rigorously constrain', 'R9.6 three mechanisms'),
        (r'extraordinary precision', 'R9.13 per-zero ch2'),
        (r'natural frequency', 'R9.14 pi/10 gloss'),
        (r'31\\% speedup', 'R9.12 enhancement'),
        (r'remarkable result', 'R9.11 CMB claim'),
    ],
    'ch08_field_equations.tex': [
        (r'precisely explains', 'R8.4 precision claim'),
        (r'Creates or destroys energy', 'R8.6 energy creation'),
        (r'created ex nihilo', 'R8.6 ex nihilo'),
        (r'not mechanical', 'R8.13 conclusion flourish'),
        (r'Mexican hat', 'R8.11 potential name'),
        (r'Detectable with', 'R8.8 detectability'),
        (r'demands.{0,3} this extension', 'R8.13 demands claim'),
    ],
    'ch07_constants.tex': [
        (r'four completely independent', 'R7.9 four derivations'),
        (r'maximum speedup quantum', 'R7.3 speedup claim'),
        (r'0\.0233812', 'R7.11 back-solved value'),
        (r'emerge necessarily', 'R7.6 necessity'),
        (r'\\item All seven Millennium', 'R7.18 adequacy scope claim'),
        (r'seeing mathematical necessity', 'R7.18 magic sentence'),
        (r'all dissolve', 'R7.12 dissolve claim'),
        (r'prefers qutrits', 'R7.8 nature prefers'),
        (r'zero.energy state', 'R7.10 zero energy'),
    ],
    'ch06_consciousness.tex': [
        (r'proto-conscious', 'R6.1 ceiling misread'),
        (r'Rigorous Derivation', 'R6.2 heading'),
        (r'four independent derivations', 'R6.3 four derivations'),
        (r'This is not arbitrary', 'R6.3 not-arbitrary claim'),
    ],
    'ch05_peixoto.tex': [
        (r'Turbulence \(requires 3D\)', 'R5.2 turbulence'),
        (r'Too chaotic', 'R5.5 goldilocks'),
        (r'unique stable crystallization', 'R5.4 selection principle'),
        (r'because consciousness requires that instability', 'R5.7 causal reading'),
    ],
    'ch04_timeless_field.tex': [
        (r'varprojlim', 'R4.1 inverse limit'),
        (r'dyadic', 'R4.3 dyadic'),
        (r'preserve nuclearity', 'R4.4 nuclearity'),
    ],
    'ch03_resonance.tex': [
        (r'R_f\(3/2, 1/2 \+ it\) = 0', 'R3.1 false equivalence'),
        (r'0\.1687359842|0\.0539677287 *\\', 'R3.3 withdrawn values'),
        (r'complex spiral', 'R3.5 spiral'),
        (r'Chapter 7:|Chapter 8:', 'R3.6 wrong xref'),
        (r'150-digit precision achieved', 'R3.8 precision claim'),
    ],
    'ch02_complex.tex': [
        (r'is what distinguishes P from NP', 'R2.5 overclaim'),
        (r'that separates P from NP', 'R2.5 overclaim'),
        (r'is the mathematical reason', 'R2.5 overclaim'),
        (r'w\s*\\mapsto\s*w\s*\+\s*2\\pi i', 'R2.3 wrong substitution'),
        (r'\(\\log w\)\^\{s-1\}', 'R2.4 power-not-product'),
    ],
}
# phrases that mark a passage as DISCUSSING the correction rather than
# repeating the error
SAFE = ['revmark',            # the correction marker itself
        'Earlier printings', 'earlier printings',
        'corrected', 'Corrected', 'correction',
        'withdrawn', 'withdraw', 'WITHDRAWN',
        'refuted', 'REFUTED',
        'does not close', 'not the stated', 'names nothing',
        'is false', 'was wrong', 'untested empirical']


def regions(t):
    """yield (kind, text) for framing furniture plus boxed formulas"""
    for env in REGION_ENVS:
        for m in re.finditer(re.escape(BS + 'begin{' + env + '}') + r'(.*?)'
                             + re.escape(BS + 'end{' + env + '}'), t, re.S):
            yield env, m.group(1)
    for m in re.finditer(re.escape(BS + 'boxed{') + r'(.*?)\}', t, re.S):
        yield 'boxed', m.group(1)
    # section/subsection intro: the paragraph right after a sectioning command
    for m in re.finditer(r'\\(?:sub)*section\{[^}]*\}\s*(?:\\label\{[^}]*\}\s*)?\n+'
                         r'([^\\\n][^\n]*(?:\n[^\n]+)*)', t):
        yield 'section-intro', m.group(1)


fail = 0
for ch, pats in CONCEPTS.items():
    path = os.path.join(R, ch)
    t = io.open(path, encoding='utf-8').read()
    print('==== %s ====' % ch)

    # (a) concepts anywhere in the chapter
    for pat, what in pats:
        hits = [(t[:m.start()].count('\n') + 1, m.group(0))
                for m in re.finditer(pat, t)]
        live = []
        # SAFE applies only within the SAME PARAGRAPH as the hit. A line
        # window lets an unrelated nearby correction mask a live re-assertion
        # (this gate reported ch06:188 clean because a scope note fifteen lines
        # earlier contained the word "hypothesis").
        paras, pos = [], 0
        for blk in t.split('\n\n'):
            start = t.count('\n', 0, pos) + 1
            paras.append((start, start + blk.count('\n'), blk))
            pos += len(blk) + 2
        for ln, frag in hits:
            blk = next((b for a, z, b in paras if a <= ln <= z), '')
            if not any(k in blk for k in SAFE):
                live.append(ln)
        status = 'clean' if not live else 'RE-ASSERTED at lines %s' % live
        if live: fail += 1
        print('  %-34s %s' % (what, status))

    # (b) the furniture itself, listed for eyeball
    n = 0
    for kind, body in regions(t):
        for pat, what in pats:
            if re.search(pat, body):
                window = body
                if not any(k in window for k in SAFE):
                    print('      !! %-16s contains %s' % (kind, what))
                    n += 1
    print('  furniture hits needing review: %d' % n)
    print()

print('BOX GATE: %s' % ('PASS' if not fail else 'FAIL (%d)' % fail))
sys.exit(1 if fail else 0)
