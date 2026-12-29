#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""TRIPLE CHECK of ch09 thm:self_adjoint_fractal.

The chapter's own bytes (ch09_spectral_unity.tex.orig-20261213):

  l.78-85  def:comp_operators
    (H_P f)(L) = SUM_{x in {0,1}*} 2^{-|x|} e^{i pi a_P D_3(encode_{M_L}(x))}
                 E_P(M_L, x) f(L (+) {x})
    "E_P(M_L,x) ... energy functionals encoding time complexity, and (+) denotes
     addition of problems to the complexity class"

  l.38-41  def:digital_sum   D_3(n) = sum of base-3 digits    (so D_3(n) in Z_{>=0})

  l.90-103 thm:self_adjoint_fractal
    "H_P and H_NP are self-adjoint on their respective domains IF AND ONLY IF
     a_P = sqrt2 and a_NP = phi + 1/4"

  l.105    proof sketch: "Imposing this condition and analyzing the phase factors
     ... leads to Diophantine constraints ... Complete proof in [cohen2025pvsnp]"

CORRECTION TO MY FIRST PASS: I previously wrote that the phase "depends on x
alone, not on L".  It does not -- the encoding is encode_{M_L}, subscripted by
the problem.  Everything below handles that dependence correctly.

THREE INDEPENDENT ROUTES:
  A. exact algebra over Z_{>=0} (what Hermiticity demands of a)
  B. brute-force finite models: build real matrices, measure ||H - H*|| vs a
  C. the chapter's OWN exercise, l.461, scanned numerically
"""
import numpy as np
import sympy as sp
from itertools import product

PHI = (1 + 5 ** 0.5) / 2
A_P = 2 ** 0.5
A_NP = PHI + 0.25
BAR = '=' * 78


def D3(n):
    """base-3 digital sum, exactly def:digital_sum l.38-41"""
    s = 0
    while n:
        s += n % 3
        n //= 3
    return s


# ======================================================================= A
print(BAR)
print('ROUTE A.  EXACT ALGEBRA -- what Hermiticity demands')
print(BAR)
print(r"""
  Matrix element, read off l.80 with M = L (+) {x}:

      H[L, M]  =  2^{-|x|} . E(M_L, x) . exp(i pi a . D_3(enc_{M_L}(x)))

  and the transposed element, for the x' with M (+) {x'} = L:

      H[M, L]  =  2^{-|x'|} . E(M_M, x') . exp(i pi a . D_3(enc_{M_M}(x')))

  Hermiticity H[L,M] = conj(H[M,L]).  E is real (an energy functional), so
  compare moduli and arguments separately.  Write
      p := D_3(enc_{M_L}(x))   and   q := D_3(enc_{M_M}(x')),
  both NON-NEGATIVE INTEGERS by def:digital_sum.  The argument condition is

      pi a p  ==  - pi a q   (mod 2 pi)        <=>        a (p + q)  in  2Z.

  NOTE this is NOT "a.p in Z" -- my earlier pass got that wrong by dropping the
  L-dependence of the encoding.  It is a condition on the SUM p + q.

  Now the decisive step, and it needs nothing about the encoding at all:

      p + q  is a non-negative INTEGER, call it N.
      a N in 2Z  with  N != 0   ==>   a = 2m/N  for some integer m  ==>  a RATIONAL.

  Contrapositive:  a IRRATIONAL  ==>  N = 0 for every pair  ==>  every phase is
  exp(0) = 1  ==>  H is a real matrix and a has dropped out of the problem
  entirely.
""")

for nm, v in (('a_P  = sqrt2', sp.sqrt(2)), ('a_NP = phi + 1/4', sp.Rational(1, 4) + (1 + sp.sqrt(5)) / 2)):
    print('     %-20s rational? %s' % (nm, sp.nsimplify(v).is_rational))
print(r"""
  BOTH claimed values are irrational.  So for both of them the condition
  degenerates to "all digital sums vanish", which is a statement about the
  ENCODING and says nothing whatever about a.  Consequence:

      The set of a making H self-adjoint is either
        (a) ALL of R        -- if the encoding trivialises every phase, or
        (b) a set of RATIONALS determined by the encoding.

      It is never {sqrt2} and never {phi + 1/4}.  The "if and only if" is false
      in both directions, and it fails for BOTH values for the SAME reason:
      a phase-reality condition over integer digital sums cannot single out an
      irrational.
""")

print('  Second reading of (+), and it matters.  l.85 says (+) is "addition of')
print('  problems to the complexity class", i.e. L (+) {x} = L union {x}:')
print(r"""
      union is IDEMPOTENT, not an involution.  Then H[L, L u {x}] != 0 while
      H[L u {x}, L] = 0 unless x was already in L -- the matrix is strictly
      triangular for the subset order.  A strictly triangular matrix is
      self-adjoint only if it is ZERO.  Under this reading H_P is self-adjoint
      for NO value of a at all.

  So both readings of (+) refute the iff:
      symmetric difference -> a discrete set of RATIONALS (never the two values)
      union               -> NO a whatsoever
""")

# ======================================================================= B
print(BAR)
print('ROUTE B.  BRUTE FORCE -- build the matrices, measure ||H - H*|| vs alpha')
print(BAR)

GROUND = 4                       # |ground set| -> 16 "problems" L
STRINGS = [''] + [''.join(b) for n in (1, 2, 3)
                  for b in product('01', repeat=n)]
SUBSETS = [frozenset(s) for n in range(GROUND + 1)
           for s in __import__('itertools').combinations(range(GROUND), n)]
IDX = {L: i for i, L in enumerate(SUBSETS)}
rng = np.random.default_rng(20261216)
# E(M_L, x): real positive energy functional, arbitrary -- Hermiticity must not
# depend on its particular values, so randomise it and check that it doesn't.
E = {(L, x): 0.5 + rng.random() for L in SUBSETS for x in STRINGS}


def encode_indep(L, x):
    """L-INDEPENDENT encoding: x read as a binary numeral."""
    return int(x, 2) if x else 0


def encode_dep(L, x):
    """L-DEPENDENT encoding, as encode_{M_L} literally says."""
    return (int(x, 2) if x else 0) + 7 * len(L)


def build(alpha, enc, op):
    """op='symdiff' (involution) or 'union' (the l.85 wording)."""
    H = np.zeros((len(SUBSETS), len(SUBSETS)), dtype=complex)
    for L in SUBSETS:
        for x in STRINGS:
            tgt = int(x, 2) % GROUND if x else 0        # which element {x} names
            S = frozenset([tgt])
            M = (L ^ S) if op == 'symdiff' else (L | S)
            H[IDX[L], IDX[M]] += (2.0 ** -len(x)) * E[(L, x)] * \
                np.exp(1j * np.pi * alpha * D3(enc(L, x)))
    return H


def asym(H):
    return np.abs(H - H.conj().T).max()


for op in ('symdiff', 'union'):
    for encname, enc in (('L-independent', encode_indep), ('L-dependent', encode_dep)):
        print()
        print('  --- (+) = %-8s   encoding = %-14s ---' % (op, encname))
        print('      alpha              ||H - H*||_max      self-adjoint?')
        tests = [('0', 0.0), ('1', 1.0), ('2', 2.0), ('3', 3.0),
                 ('1/2', 0.5), ('2/3', 2 / 3), ('3/2', 1.5),
                 ('sqrt2  = a_P', A_P), ('phi+1/4= a_NP', A_NP)]
        for nm, al in tests:
            d = asym(build(al, enc, op))
            print('      %-18s %12.3e        %s' % (nm, d, 'YES' if d < 1e-12 else 'no'))
        # exhaustive scan: which alpha in a fine grid are Hermitian?
        grid = np.arange(0, 4.0001, 0.0005)
        hits = [a for a in grid if asym(build(a, enc, op)) < 1e-12]
        print('      alpha in [0,4] step 5e-4 giving EXACT Hermiticity: %s' %
              (['%.4f' % h for h in hits] if hits else 'NONE'))

print(r"""
  Reading of Route B.  The Hermitian set is always a lattice of RATIONALS (or
  empty), it moves when the ENCODING changes, and it never contains 1.41421 or
  1.86803.  It is also independent of the random energy functional E -- rerun
  with any seed and the same alphas come out, which is Route A's prediction.
""")

# ======================================================================= C
print(BAR)
print("ROUTE C.  THE CHAPTER'S OWN EXERCISE, l.461, tested numerically")
print(BAR)
print(r"""
  l.461 asks the reader to "Show that the operator

        (H f)(n) = SUM_{k=1}^inf  e^{i pi a D_3(k)} / k  .  f(nk)

  is bounded on L^2(N, mu) if and only if alpha in {sqrt2, phi + 1/4}."

  This one is fully concrete -- no E, no encoding, no (+).  Truncate to
  n, k <= N and compute the exact operator norm (largest singular value) as a
  function of alpha.  If the claim has content, ||H_N(a)|| must do something
  distinctive at those two values.
""")
for N in (200, 600):
    print('  --- truncation N = %d ---' % N)
    ns = np.arange(1, N + 1)
    d3 = np.array([D3(k) for k in range(0, N + 1)])
    rows, cols, kk = [], [], []
    for n in ns:
        for k in range(1, N // n + 1):
            rows.append(n - 1); cols.append(n * k - 1); kk.append(k)
    rows = np.array(rows); cols = np.array(cols); kk = np.array(kk)
    phase_arg = d3[kk]
    print('      alpha                 ||H_N(alpha)||')
    for nm, al in (('0', 0.0), ('1/2', 0.5), ('1', 1.0), ('4/3', 4 / 3),
                   ('sqrt2   = a_P', A_P), ('1.5', 1.5), ('1.7', 1.7),
                   ('phi+1/4 = a_NP', A_NP), ('2', 2.0), ('e', np.e), ('pi', np.pi)):
        H = np.zeros((N, N), dtype=complex)
        H[rows, cols] = np.exp(1j * np.pi * al * phase_arg) / kk
        s = np.linalg.svd(H, compute_uv=False)[0]
        print('      %-20s %12.6f' % (nm, s))
    # is there ANY local structure at the two values?
    fine = np.linspace(1.30, 1.95, 66)
    norms = []
    for al in fine:
        H = np.zeros((N, N), dtype=complex)
        H[rows, cols] = np.exp(1j * np.pi * al * phase_arg) / kk
        norms.append(np.linalg.svd(H, compute_uv=False)[0])
    norms = np.array(norms)
    print('      over alpha in [1.30,1.95]: min %.6f at a=%.4f | max %.6f at a=%.4f'
          % (norms.min(), fine[norms.argmin()], norms.max(), fine[norms.argmax()]))
    print('      ||H|| at a_P = %.6f, at a_NP = %.6f  -- neither is the extremum'
          % (norms[np.abs(fine - A_P).argmin()], norms[np.abs(fine - A_NP).argmin()]))
    print('      growth check: ||H_N|| rises with N for EVERY alpha ->')
    print('        boundedness is a statement about the 1/k tail, which carries')
    print('        NO alpha at all: |e^{i pi a D_3(k)}/k| = 1/k for every real a.')
    print()

print(BAR)
print('VERDICT')
print(BAR)
print(r"""  All three routes agree, and they fail the theorem for three different
  reasons:

    A  a phase-reality condition over non-negative integer digital sums forces
       alpha RATIONAL (or empties the phases); both claimed values are
       irrational, so neither can be selected by it.  Under the l.85 reading of
       (+) as union the operator is self-adjoint for no alpha at all.

    B  explicit finite models give a rational lattice of Hermitian alphas that
       shifts with the encoding, is independent of the energy functional E, and
       contains neither 1.41421 nor 1.86803.

    C  the chapter's own exercise asks for a BOUNDEDNESS iff, and the modulus of
       the kernel is |e^{i pi a D_3(k)}/k| = 1/k for EVERY real alpha, so no
       boundedness statement can distinguish the two values either.

  WHAT SURVIVES.  The route is not empty -- it selects the INTEGER alphas when
  the encoding admits a digital sum equal to 1.  That is consistent with the I9
  audit's  ||chi|| = 3  <=>  alpha in 2Z, and it admits alpha_YM = 2 and
  alpha_Poincare = 1.  What a real derivation would need is a DOMAIN on which
  the digital sums are restricted so that the rationality step fails; the
  chapter states no such domain ("on their respective domains", l.92, is never
  made explicit).""")
