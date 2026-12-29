# Right-edge interval certification — one focused pass, 2026-12-20

**Outcome: a VERIFIED INTERVAL CERTIFICATE of positive but non-explicit width,
plus a precisely located blocker for explicit width.**
Not a zero count. Not finite-height RH.

## Provenance

| | |
|---|---|
| branch / HEAD | `lean/ocirc-mechanical-2026-11-28` @ `b43d63487` |
| toolchain | `leanprover/lean4:v4.24.0-rc1` (invoked directly, pinned) |
| mathlib | `eed770a43495` |
| oleans | warm tree `~/pf-legion-20261120`, **read-only**, 10,988 unchanged |
| elaboration | `lean RightEdgeIntervalProbe.lean`, 43 s, **0 errors, 0 `sorryAx`** |
| scratch | `~/t15probe-20261220/` (preserved) |

`LEAN_PATH` needed the **vendored** `interval` package at
`~/pf-legion-20261120/vendor/interval/.lake/build/lib/lean` — it is a `path`
require in `lakefile.toml`, not a `.lake/packages` entry. The lakefile also
records that the `interval` *tactic* is **banned** (it uses `native_decide`);
only `approx` + `Interval.approx_lt/le` + `decide` are allowed.

## What already existed — certified vs merely assumed

**CERTIFIED, unconditional, at the bar:**

    PrincipiaTractalis.RiemannXiBox900Bridge14p5.re_xi_14p5_neg_unconditional
      : (riemannXiEntire ⟨1, 29/2⟩).re < 0
      axioms: [propext, Classical.choice, Quot.sound]

built from `Box900Bridge_t14p5.lean:1107,1118`:

    box14p5_re_enclosure : 47357/10000000 ≤ (completedRiemannZeta₀ ⟨1,29/2⟩).re
    box14p5_im_enclosure : 3/10000       ≤ (completedRiemannZeta₀ ⟨1,29/2⟩).im

**Both are ONE-SIDED LOWER BOUNDS despite the name "enclosure".** That is
sufficient for R3 at a point, because `Re ξ(1+it) = (1 - t²·ReΛ₀ - t·ImΛ₀)/2`
has **negative** coefficients on both bounds, so lower bounds push `Re ξ` down.

**ASSUMED, not certified:** `RightEdgeSignsPilot_t14p5.lean` is a pure reduction
layer and says so — it takes the enclosure as a hypothesis. `RightEdgeSigns_2026_10_08`
and `RightEdgeSignsProof_2026_10_09` are likewise the reduction layer.
`CenteredFormBridge_2026_10_13` states outright it **is not** a certified
`(f(c), L)` producer.

## THE DELIVERABLE

    RightEdgeIntervalProbe.r3_sign_on_closed_interval_around_14p5
      : ∃ δ > 0, ∀ t ∈ Icc (29/2 - δ) (29/2 + δ), (riemannXiEntire ⟨1,t⟩).re < 0
      axioms: [propext, Classical.choice, Quot.sound]

    RightEdgeIntervalProbe.r3_sign_right_of_14p5
      : ∃ δ > 0, ∀ t ∈ Icc (29/2) (29/2 + δ), (riemannXiEntire ⟨1,t⟩).re < 0
      axioms: [propext, Classical.choice, Quot.sound]

(`R3_right_of` does **not** exist — only `R3_left_of` / `R3_both_of`; the
rightward half, which is the side R3 needs on `[29/2,15]`, is derived here by
restriction. A first attempt calling `R3_right_of` produced `sorryAx` and was
removed; that is why axiom output is checked rather than assumed.)

**Certified margin at the centre, also kernel-checked:**

    re_xi_14p5_margin : (riemannXiEntire ⟨1,29/2⟩).re ≤ -(1237/80000000)
                      ≈ -1.546e-5
      axioms: [propext, Classical.choice, Quot.sound]

| quantity | certified | true (mpmath dps=40) | slack |
|---|---|---|---|
| `Re Λ₀(1+14.5i)` ≥ | 0.0047357 | 0.00473929153 | **0.076 %** |
| `Im Λ₀(1+14.5i)` ≥ | 0.0003 | 0.000322907778 | **7.09 %** |
| `Re ξ(1+14.5i)` ≤ | −1.546e−5 | −5.591037e−4 | 36× |

True values reproduce the 2026-10-09 dense-sampling record exactly
(`-5.591037e-4`, `+4.141834e-4`).

**The width is POSITIVE but NOT EXPLICIT.** `R3_both_of` is a continuity
argument (`neg_neighborhood_both`), so δ is existential. No numeric width and
no interval margin can be read off it.

## Both signs at the R2/R3 junction — NOT supported by the same enclosure

R2 needs `Im ξ(1+14.5i) > 0`, and `Im ξ(1+it) = (t·ReΛ₀ − t²·ImΛ₀)/2`. The
`ImΛ₀` coefficient is **negative**, so R2 requires an **UPPER** bound on
`Im Λ₀` — the opposite direction from everything this lane produces.

Quantitatively: R2 needs `Im Λ₀(1+14.5i) ≤ 3.268477e-4` against a true
`3.229078e-4` — **1.22 % headroom**. The deployed quadrature's achieved
one-sided accuracy on the imaginary part is **7.09 %**, i.e. roughly **6× too
loose**, and pointing the wrong way. So the junction cannot be closed on both
sides with the current producer even in principle.

## THE BLOCKER for explicit width, named exactly

`CenteredFormBridge20261013.R3_box_centered` would give the sign on
`Icc (c−r) (c+r)` with `r` **explicit**. Instantiated at `c = 29/2`, every
argument is discharged by what this lane already owns **except one**:

    hbound : ∀ x ∈ Icc (29/2 − r) (29/2 + r), |deriv edgeRe x| ≤ L

This is checked in the probe as
`r3_explicit_box_14p5_modulo_derivative_bound` (axioms at the bar), so the gap
is a kernel-checked object, not prose.

**What is missing is a certified modulus bound on `deriv edgeRe` over a
t-box** — i.e. the t-RANGED enclosure producer. The existing 40-segment
quadrature is hard-wired to a single `t` (`29/2` baked into
`realThetaImIntegrandN 3 σ (29/2) u` at every node); it enclosed one point, not
a range, and it produces no derivative enclosure at all.

## Coverage still required

| segment | needs | status |
|---|---|---|
| R1 `[0,13]` | `Re ξ > 0` | 1 endpoint neighbourhood at t=0 only |
| R2 `[13,29/2]` | `Im ξ > 0` | **no certified point at either endpoint** |
| R3 `[29/2,15]` | `Re ξ < 0` | 1 certified point + non-explicit neighbourhood (this pass); point at t=15 exists |

## Cost estimate — NOT credible from this pilot

This pass adds one data point about the **point** producer, and **zero** about
the two things that dominate the full route: the t-ranged quadrature and the
derivative enclosure. The corpus's own standard is on record —
*"Until (3) lands the cost estimate is a plan"*, where (3) is one full R3 box
via `R3_box`. That has not landed. The 107-box Arb simulation remains a
simulation in Arb/Python, not Lean.

What this pass *does* establish quantitatively: the deployed quadrature
achieves 0.076 % on `Re Λ₀` and 7.09 % on `Im Λ₀` at one point. The imaginary
part is ~93× looser than the real part, consistent with the recorded
cancellation problem on the Im segments, and it is the imaginary part that R2
depends on.

## Constraints observed

No push, no master change, no edit to the warm build tree (verified: nothing
modified, 10,988 oleans unchanged), no edit to `RiemannXiTopEdge_r331c.lean`,
no citation work mixed in, no closure build started, no user session touched.
