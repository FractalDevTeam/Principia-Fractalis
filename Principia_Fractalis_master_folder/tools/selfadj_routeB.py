#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""ROUTE B, CORRECTED.

My first Route B keyed the energy functional E on (L, x) with random values, so
E(M_L,x) != E(M_M,x) and the measured asymmetry was MY OWN, not the phase's.
That is why alpha = 0 reported "not Hermitian" -- a self-inflicted artifact.

Hermiticity needs TWO things:
   (i)  |H[L,M]| = |H[M,L]|      -- a condition on the ENERGY FUNCTIONAL E
   (ii) phase condition           -- a condition on ALPHA
thm:self_adjoint_fractal's proof sketch (l.105) claims to derive alpha by
"analyzing the phase factors", i.e. from (ii).  So (ii) must be isolated: give E
the symmetry (i) demands, by construction, and let alpha be the only variable.
The run below does that, and reports the E-condition separately as what it is --
a second necessary condition the chapter never states.
"""
import numpy as np
from itertools import combinations, product

PHI = (1 + 5 ** 0.5) / 2
A_P = 2 ** 0.5
A_NP = PHI + 0.25


def D3(n):
    s = 0
    while n:
        s += n % 3
        n //= 3
    return s


GROUND = 4
STRINGS = [''] + [''.join(b) for n in (1, 2, 3) for b in product('01', repeat=n)]
SUBSETS = [frozenset(s) for n in range(GROUND + 1) for s in combinations(range(GROUND), n)]
IDX = {L: i for i, L in enumerate(SUBSETS)}
rng = np.random.default_rng(20261216)

# E keyed on the UNORDERED pair {L, M}: condition (i) holds by construction, so
# any residual asymmetry is PURE PHASE.
Esym = {}


def Eval(L, M, x):
    k = (frozenset([L, M]), len(x))
    if k not in Esym:
        Esym[k] = 0.5 + rng.random()
    return Esym[k]


def encode_indep(L, x):
    return int(x, 2) if x else 0


def encode_dep(L, x):
    return (int(x, 2) if x else 0) + 7 * len(L)


def build(alpha, enc, op, symE=True):
    H = np.zeros((len(SUBSETS), len(SUBSETS)), dtype=complex)
    for L in SUBSETS:
        for x in STRINGS:
            S = frozenset([int(x, 2) % GROUND if x else 0])
            M = (L ^ S) if op == 'symdiff' else (L | S)
            w = Eval(L, M, x) if symE else (0.5 + rng.random())
            H[IDX[L], IDX[M]] += (2.0 ** -len(x)) * w * \
                np.exp(1j * np.pi * alpha * D3(enc(L, x)))
    return H


def asym(H):
    return np.abs(H - H.conj().T).max()


print('=' * 78)
print('ROUTE B (CORRECTED) -- E given the symmetry condition (i) demands,')
print('                      so the ONLY free thing is alpha')
print('=' * 78)

for op in ('symdiff', 'union'):
    for encname, enc in (('L-independent', encode_indep), ('L-dependent', encode_dep)):
        print()
        print('  --- (+) = %-8s   encoding = %-14s ---' % (op, encname))
        print('      %-22s %14s   %s' % ('alpha', '||H-H*||_max', 'self-adjoint?'))
        for nm, al in (('0', 0.0), ('1', 1.0), ('2', 2.0), ('3', 3.0), ('4', 4.0),
                       ('1/2', 0.5), ('2/3', 2 / 3), ('3/2', 1.5),
                       ('sqrt2   = a_P', A_P), ('phi+1/4 = a_NP', A_NP),
                       ('pi', np.pi), ('e', np.e)):
            d = asym(build(al, enc, op))
            print('      %-22s %14.3e   %s' % (nm, d, 'YES' if d < 1e-12 else 'no'))
        grid = np.arange(0, 6.0001, 0.001)
        hits = [a for a in grid if asym(build(a, enc, op)) < 1e-12]
        print('      EXACT Hermiticity over alpha in [0,6] step 1e-3:')
        print('        %s' % (', '.join('%.3f' % h for h in hits) if hits else 'NONE AT ALL'))
        if hits:
            print('        -> all RATIONAL; contains sqrt2=1.41421? %s ; phi+1/4=1.86803? %s'
                  % (any(abs(h - A_P) < 5e-4 for h in hits),
                     any(abs(h - A_NP) < 5e-4 for h in hits)))

print()
print('=' * 78)
print('THE SECOND, UNSTATED CONDITION')
print('=' * 78)
print("""  With E random rather than pair-symmetric, ||H-H*|| is bounded away from 0
  for EVERY alpha including 0 -- i.e. no choice of alpha can rescue a
  non-symmetric energy functional.  So thm:self_adjoint_fractal silently
  requires  E(M_L, x) = E(M_{L(+){x}}, x)  as well.  The chapter never states
  it, and l.85 calls E "energy functionals encoding time complexity" -- time
  complexity is not symmetric under adding a problem to a class, so this is a
  real constraint, not a formality.""")
dr = asym(build(0.0, encode_indep, 'symdiff', symE=False))
print('    check, E random, alpha = 0 (all phases exactly +1): ||H-H*|| = %.4f' % dr)
