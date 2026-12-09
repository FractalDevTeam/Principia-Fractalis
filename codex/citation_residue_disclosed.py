#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Split the citation residue into DISCLOSED and UNEXPLAINED.

A citation that resolves to nothing is not automatically a defect: this book
cites dead names deliberately, to report that they are dead. ch23 names six
deleted Yang-Mills axioms with their deletion dates; appN names five
declarations and says "no such declaration exists in the corpus, under any
of" them; ch34_verification names five pre-2026-04-28 symbols "that no longer
exist at HEAD". Each of those is correct practice and must not be counted as a
defect.

So the residue is split by whether the citing passage says so, in the book's
own words, within the window around the citation. What is left -- UNEXPLAINED
-- is the honest queue.

CONTROL: the three classes above must come out DISCLOSED, and a probe phrase
that appears nowhere must come out UNEXPLAINED, or the run is void.
"""
import io, re, sys, collections

TRI = sys.argv[1] if len(sys.argv) > 1 else '/tmp/triage4.txt'

DISCLOSE = re.compile(
    r'delet|retir|removed|no longer|does not exist|do not exist|'
    r'no such declaration|never existed|withdraw|gravestone|'
    r'corrected 20|not formalis|not formaliz|occurs nowhere|'
    r'framework-defined|should not be cited|re-specification|'
    r'unexecutable|was located|absence of|claimed one|'
    r'neither name exists|not a mathlib declaration|'
    r'no bridge of the form|typed-open|open Prop|does not have', re.I)

# Tokens whose referent is not a Lean declaration at all. Each is justified by
# the citing passage naming the non-Lean artefact it belongs to.
NONLEAN = {
    'TmunuBase': 'Einstein Toolkit infrastructure (ch15 names the toolkit)',
    'ConsciousnessField': 'Einstein Toolkit thorn to be CREATED (ch15 step 1)',
    'best_scaling': 'key in high_precision_verification_results.json, named beside it',
    'universality_test': 'key in the same JSON, named beside it',
    'hodge_corrected_k3_N30': 'Python run name, reported with its num_cycles',
    'fractal_dimension': 'Python panel field (315 occurrences in the layer)',
    'principia_fractalis_substrate_positions_at_HEAD.1':
        'conjunct projection `.1` of a theorem that does resolve',
}

# Tokens that are Lean TERMS, not declaration names: a projection on a local
# variable, or a hypothesis binder inside a quoted statement.
TERMS = {
    'u0.isDivFree': 'field projection on the local u0',
    'c.rank_one': 'projection on the local c (decl is QuinticCohomologyClassesH22.rank_one)',
    'ch2.value': 'projection on ch2 (decl at PF/ChernWeil.lean:103)',
    'W.Point': "mathlib's own spelling: projection on the curve variable W",
    'CoxeterMatrix.H': r'LaTeX split: source is \texttt{CoxeterMatrix.H}$_3$',
    'PrincipiaFractalisSubstrateConsequences_holds_':
        r'LaTeX split: source hyphenates across two \texttt groups',
    'hsmul_left': 'inner-product bundle field name',
    'hsmul_right': 'inner-product bundle field name',
    'hpos_def': 'inner-product bundle field name',
    # The six Clay encodings are `def`s -- TERMS, not structures -- so a
    # dotted citation on one is a field projection, verified 2026-12-09:
    'PF_YMEncodingV4.GaugeGroup':
        'projection on a def (PF/YM_ContinuumWightmanV4.lean:208); field at V3:235',
    'PF_PoincareEncoding.SmoothThreeManifold':
        'projection on a def (PF/Referee/PoincareCapstoneTypedBridge.lean:39);'
        ' field `: Type` at PF/Referee/StandardPoincareStatement.lean:44',
    'PF_BSDEncodingV4.EllipticCurve':
        'projection on the BSD encoding def; field assigned in its `where` block',
    'PF_NS3DEncodingV4.Velocity':
        'projection on the NS encoding def; field assigned in its `where` block',
    'PF_HodgeEncoding_FullGeneral.SmoothProjectiveComplexVariety':
        'projection on the Hodge encoding def; field assigned in its `where` block',
}

txt = io.open(TRI, encoding='utf-8', errors='replace').read()
blk = txt.split('### MISSING -- cited, resolves in NO corpus')[1]
lst = blk.split('### MISSING with prose context')[0]
ctxpart = blk.split('### MISSING with prose context')[1]

toks, where = [], {}
for ln in lst.split('\n'):
    m = re.match(r'\s{2}(\S+)\s+(.*)$', ln.rstrip())
    if m:
        toks.append(m.group(1))
        where[m.group(1)] = m.group(2)
toks = sorted(set(toks))

ctx = {}
cur = None
for ln in ctxpart.split('\n'):
    m = re.match(r'^--- (\S+)\s+\(', ln)
    if m:
        cur = m.group(1)
        ctx[cur] = ''
        continue
    if cur and ln.startswith('    '):
        ctx[cur] += ' ' + ln.strip()

print('### CONTROLS')
ctrl = [('bochner_minlos_existence', True), ('max_D3_bound', True),
        ('PF.RH_Equivalence', True)]
bad = []
for t, want in ctrl:
    got = bool(DISCLOSE.search(ctx.get(t, '')))
    if got != want:
        bad.append(t)
    print('  %-30s disclosed=%-5s %s' % (t, got, 'OK' if got == want else 'FAIL'))
probe = bool(DISCLOSE.search('a passage with no disclosure language at all'))
print('  %-30s disclosed=%-5s %s' % ('(negative probe)', probe,
                                     'OK' if not probe else 'FAIL'))
if bad or probe:
    print('RUN VOID: %s' % (bad or 'negative probe fired'))
    sys.exit(2)
print()

res = collections.defaultdict(list)
for t in toks:
    if t in NONLEAN:
        res['NON-LEAN REFERENT'].append((t, NONLEAN[t]))
    elif t in TERMS:
        res['LEAN TERM, NOT A NAME'].append((t, TERMS[t]))
    elif DISCLOSE.search(ctx.get(t, '')):
        m = DISCLOSE.search(ctx.get(t, ''))
        a = max(0, m.start() - 60)
        res['DISCLOSED BY THE BOOK'].append(
            (t, '...' + re.sub(r'\s+', ' ', ctx[t][a:m.end() + 60]) + '...'))
    else:
        res['UNEXPLAINED'].append((t, where[t]))

print('### RESIDUE OF %d TOKENS' % len(toks))
for k in ('DISCLOSED BY THE BOOK', 'NON-LEAN REFERENT',
          'LEAN TERM, NOT A NAME', 'UNEXPLAINED'):
    print('  %-24s %3d' % (k, len(res[k])))
print()
for k in ('UNEXPLAINED', 'NON-LEAN REFERENT', 'LEAN TERM, NOT A NAME',
          'DISCLOSED BY THE BOOK'):
    print('=== %s (%d)' % (k, len(res[k])))
    for t, why in res[k]:
        print('  %-62s %s' % (t[:62], why[:150]))
    print()
