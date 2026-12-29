#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""ROUTE D -- THE AUTHOR'S OWN MECHANISM, EVALUATED.

ch09 l.105 defers the derivation to [cohen2025pvsnp].  But the Lean layer
WRITES THE MECHANISM DOWN.  PF/TuringEncoding/PolylogQuadraticDerivation.lean
:204-212:

    "the framework's Ch 21 Theorem 21.4 self-adjointness criterion.  The full
     statement involves the generating function

         G_3(z) = prod_{k=0}^inf (1 + z + z^2 . 3^k)

     and asserts that H_NP is self-adjoint iff G_3(e^{i pi alpha}) in R"

So the condition is NOT deferred after all -- it is stated, in the author's own
repository, and it is a one-line computation.  Do it.
"""
import numpy as np
import sympy as sp

a = sp.symbols('a', real=True)
PHI = (1 + sp.sqrt(5)) / 2
A_P, A_NP = sp.sqrt(2), PHI + sp.Rational(1, 4)
BAR = '=' * 78

print(BAR)
print('READING 1 (literal):  G_3(z) = prod_k (1 + z + 3^k z^2)')
print(BAR)
print("""  Taken literally the k-th factor is 1 + z + 3^k z^2, whose modulus -> inf
  like 3^k for any z on the unit circle.  The product DIVERGES for every real
  alpha, so under the literal reading the criterion is empty -- it selects no
  alpha, including the two claimed.  Check the factor moduli at alpha = phi+1/4:""")
z = complex(np.cos(np.pi * float(A_NP)), np.sin(np.pi * float(A_NP)))
for k in (0, 1, 2, 5, 10):
    print('    k=%-3d |1 + z + 3^k z^2| = %.4f' % (k, abs(1 + z + 3.0 ** k * z * z)))
print('  -> divergent. Reading 1 cannot be what is meant.')

print()
print(BAR)
print('READING 2 (the digit-sum generating function):  one factor per ternary')
print('           digit position, G_3(z) = (1 + z + z^2)^K')
print(BAR)
print(r"""  This is the object that actually generates D_3.  Every n < 3^K has a unique
  base-3 digit string, so

      SUM_{n < 3^K} x^{D_3(n)}  =  prod_{k=0}^{K-1} (x^0 + x^1 + x^2)
                                =  (1 + x + x^2)^K

  and the operator's phase is exactly x = e^{i pi alpha}.  So

      G_3(e^{i pi alpha})  =  (1 + e^{i pi alpha} + e^{2 i pi alpha})^K.

  Now factor the base, which is the whole calculation:""")
th = sp.symbols('theta', real=True)
base = 1 + sp.exp(sp.I * th) + sp.exp(2 * sp.I * th)
fact = sp.simplify(sp.expand(base - sp.exp(sp.I * th) * (1 + 2 * sp.cos(th))))
print()
print('      1 + e^{i t} + e^{2 i t}  -  e^{i t}(1 + 2 cos t)  =  %s' % sp.simplify(fact))
print(r"""
      i.e.   G_3(e^{i pi a})  =  [ e^{i pi a} . (1 + 2 cos(pi a)) ]^K

  TWO HALVES, AND THE CORPUS ALREADY USES BOTH:
      modulus  |1 + 2 cos(pi a)|  =  3^{sigma(a)}   with sigma(a) = log_3|1+2cos(pi a)|
                                                    -- the corpus's own sigma,
                                                       2-periodic (`sigma_add_two`)
      argument  pi a  +  (0 or pi)                  -- THIS is self-adjointness

  G_3 real  <=>  Im = 0  <=>  sin(pi a) . (1 + 2 cos(pi a)) = 0:""")
sols = sp.solveset(sp.sin(sp.pi * a) * (1 + 2 * sp.cos(sp.pi * a)), a, domain=sp.S.Reals)
print('      solution set = %s' % sols)
print(r"""
      branch 1:  sin(pi a) = 0        <=>  a in Z
      branch 2:  cos(pi a) = -1/2     <=>  a in {2/3, 4/3} + 2Z   (there G_3 = 0,
                                           which is real but also kills the
                                           generating function entirely)

  AND THE TRUNCATION REQUIREMENT CLOSES IT.  The criterion must hold as K -> inf
  (the file says "with N -> inf inside the modular group"), and
      (r e^{i phi})^K in R  <=>  K phi in pi Z,
  so needing it for EVERY K forces phi in pi Z for every K, i.e.
      a  in  INTERSECTION_K (1/K) Z  =  Z.""")

print()
print('  EVALUATED AT THE VALUES IN QUESTION:')
print('      %-24s %-22s %-14s %s' % ('alpha', 'Im G_3 (K=1)', 'in Z?', 'satisfies criterion?'))
for nm, v in (('sqrt2      = a_P', A_P), ('phi + 1/4  = a_NP', A_NP),
              ('3/2        = a_RH', sp.Rational(3, 2)),
              ('2          = a_YM', sp.Integer(2)),
              ('1          = a_Poincare', sp.Integer(1)),
              ('2/3', sp.Rational(2, 3)), ('4/3', sp.Rational(4, 3)),
              ('5/4', sp.Rational(5, 4))):
    im = sp.simplify(sp.sin(sp.pi * v) * (1 + 2 * sp.cos(sp.pi * v)))
    imn = float(im)
    print('      %-24s %-22.12f %-14s %s'
          % (nm, imn, sp.nsimplify(v).is_integer, 'YES' if abs(imn) < 1e-14 else 'no'))

print(r"""
  So the author's own mechanism, evaluated, gives

        SELF-ADJOINTNESS  <=>  alpha in Z

  exactly as Routes A and B found by a completely different argument.  It
  EXCLUDES sqrt2 and phi + 1/4, and it ADMITS alpha_YM = 2 and
  alpha_Poincare = 1.  It also kills 5/4, which matches the corpus's own
  (C2): "the algebraic incompatibility of the cross-Millennium alpha-axis value
  5/4 with the Ch 21 self-adjointness quadratic".""")

print()
print(BAR)
print('WHERE 16a^2 - 24a - 11 COULD HAVE COME FROM, AND WHY IT CANNOT')
print(BAR)
print("""  A phase-reality condition on (1 + 2cos(pi a)) can only ever produce
  conditions on cos(pi a) -- i.e. algebraic numbers in the CYCLOTOMIC field
  Q(zeta_n), whose cos-values are totally real and lie in Q(cos 2pi/n).  Ask
  whether the two claimed values are of that kind:""")
for nm, v in (('a_P  = sqrt2', A_P), ('a_NP = phi + 1/4', A_NP)):
    c = sp.simplify(sp.cos(sp.pi * v))
    alg = sp.nsimplify(c, [sp.sqrt(2), sp.sqrt(5)], rational=False)
    print('      cos(pi . %-16s) = %-24.15f  algebraic over Q? %s'
          % (nm, float(c), sp.simplify(c).is_algebraic))
print("""
      cos(pi.sqrt2) and cos(pi.(phi+1/4)) are values of cosine at IRRATIONAL
      multiples of pi.  By Niven's theorem the only rational multiples of pi
      with cos in {0, +-1/2, +-1} are the ones above; and by Baker /
      Lindemann-Weierstrass, cos(pi.x) for irrational algebraic x is
      TRANSCENDENTAL.  A transcendental cannot satisfy a rational polynomial
      condition arising from phase reality.  So 16a^2 - 24a - 11 = 0 cannot be
      the output of this mechanism for ANY encoding or domain -- it is not that
      the derivation is missing, it is that this mechanism cannot produce it.""")
print()
print('  Niven check -- is cos(pi . alpha) ever a nice algebraic at the two values?')
for nm, v in (('a_P', A_P), ('a_NP', A_NP)):
    x = float(sp.cos(sp.pi * v))
    print('      cos(pi.%s) = %.15f   equals any of 0, +-1/2, +-1? %s'
          % (nm, x, any(abs(x - t) < 1e-12 for t in (0, .5, -.5, 1, -1))))
print()
print(BAR)
print('BOTTOM LINE')
print(BAR)
print("""  The derivation ch09 l.105 defers to an unpublished reference is not merely
  unformalised -- the mechanism IS written down, in
  PolylogQuadraticDerivation.lean:204-212, and when you evaluate it you get
  alpha in Z.  The corpus's own Lean file already records the step as open
  (PolylogEigenvalueClosureAttempt.lean:420 "(O1) Missing Diophantine
  derivation", :445 `diophantine_step_deferred`, and
  PolylogChain20260606Manifest.lean:95
  `chain_does_NOT_discharge_FrameworkNPSelfAdjointnessReductionToQuadratic`).
  What is new here is WHY it is open and what it yields instead:

    - it cannot close to sqrt2 or phi+1/4, for a reason no further work removes
      (cos at an irrational multiple of pi is transcendental);
    - it DOES close, to alpha in Z, which is a real result and agrees with the
      I9 audit's ||chi|| = 3 <=> alpha in 2Z;
    - the modulus half of the SAME generating function is the corpus's sigma(a)
      = log_3|1 + 2cos(pi a)|, so one object carries both the fractal dimension
      and the self-adjointness condition.""")
