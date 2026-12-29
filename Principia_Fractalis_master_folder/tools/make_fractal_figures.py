#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Fractal figures for Principia Fractalis, revision 2.

Every number drawn here is computed from the definition of D_3 -- the base-3
digit sum -- by the recurrence D_3(3q+r) = D_3(q) + r. Nothing is fitted,
smoothed or drawn by hand, and each figure evaluates independently the two
sides of whatever identity it displays and prints the residual on the panel.

The mathematics the figures show, in the order it is derived:

  (1) Concatenation.  For 0 <= r < 3^m,  D_3(a*3^m + r) = D_3(a) + D_3(r),
      because the base-3 digits of a and of r sit in disjoint positions.

  (2) Generating identity.  Summing (1) over the three leading digits,
      sum_{n < 3^K} x^{D_3(n)} = (1 + x + x^2)^K  for every x.

  (3) The phase walk.  Put x = exp(i pi alpha), omega_n = x^{D_3(n)}, and
      S_m = sum_{n<m} omega_n.  Then (1) gives, for 0 <= r <= 3^K, j in {0,1,2},
          S_{j*3^K + r} = S_{j*3^K} + x^j * S_r,
      and (2) gives S_{3^K} = c^K, where c = 1 + x + x^2 has modulus
      |1 + 2 cos(pi alpha)|.

  (4) An exact IFS.  Normalise W_K(t) = S_{floor(t*3^K)} / c^K.  Then (3) reads
          W_{K+1} on [j/3, (j+1)/3]  =  f_j( W_K ),
          f_j(z) = ( (1 + x + ... + x^{j-1}) + x^j z ) / c,
      three similitudes of the SAME ratio 1/|c|, and f_j(1) = f_{j+1}(0), so the
      three pieces join end to end: the limit is a continuous curve.

  (5) Dimension.  Moran's equation for N equal similitudes of ratio r gives
      similarity dimension log N / log(1/r); here N = 3 and r = 1/|c|, so
          similarity dimension = log 3 / log|c| = 1 / sigma(alpha),
      with sigma(alpha) = log_3 |1 + 2 cos(pi alpha)| the book's exponent.
      Contraction needs |c| > 1, i.e. sigma > 0; the curve stays in the plane
      (dimension <= 2) iff sigma >= 1/2, i.e. |c| >= sqrt(3).

Scope, carried by the LaTeX captions in ch01 (the figures themselves print
only the residuals): the similarity dimension equals the
Hausdorff dimension only under the open set condition, which is NOT established
here; without it Moran's value is an upper bound.  For sigma <= 0 the maps are
not contractions and there is no attractor at all.

Usage: make_fractal_figures_v2.py <output-directory>
"""
import os
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from mpl_toolkits.mplot3d.art3d import Line3DCollection

DPI = 600
INK = "#1f3b73"
ACC = "#c05a2a"
GRN = "#2e7d5b"


def d3(n):
    """Sum of the base-3 digits of n, by repeated division. The definition."""
    s = 0
    while n:
        s += n % 3
        n //= 3
    return s


def d3_array(N):
    """D_3 on [0,N) by the recurrence D_3(3q+r) = D_3(q) + r."""
    out = np.zeros(N, dtype=np.int64)
    for n in range(1, N):
        out[n] = out[n // 3] + (n % 3)
    return out


def sigma(a):
    """sigma(alpha) = log_3 |1 + 2 cos(pi alpha)|."""
    return np.log(np.abs(1.0 + 2.0 * np.cos(np.pi * a))) / np.log(3.0)


def walk(a, K):
    """Normalised phase walk W = S_m / c^K for m <= 3^K, together with the
    residual between the summed |S_{3^K}| and the closed form |c|^K."""
    D = d3_array(3 ** K)
    x = np.exp(1j * np.pi * a)
    S = np.concatenate(([0j], np.cumsum(x ** D)))
    c = 1.0 + x + x * x
    resid = abs(abs(S[-1]) - abs(1 + 2 * np.cos(np.pi * a)) ** K)
    return S / (c ** K), resid


def _style(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    ax.grid(True, which="both", lw=0.3, alpha=0.35)
    ax.set_axisbelow(True)


# ----------------------------------------------------------------- figure 1
def fig_staircase(outdir):
    """Self-similarity shown by coincidence on one axis, not by three panels."""
    K, m = 5, 4
    N = 3 ** K
    D = d3_array(N)
    probe = np.random.default_rng(0).integers(0, N, 300)
    assert all(int(D[i]) == d3(int(i)) for i in probe)

    base = D[0:3 ** m]
    blocks = [D[k * 3 ** m:(k + 1) * 3 ** m] - k for k in (0, 1, 2)]
    resid = max(int(np.abs(b - base).max()) for b in blocks)

    fig, (ax, axd) = plt.subplots(
        2, 1, figsize=(8.0, 5.1),
        gridspec_kw={"height_ratios": [1.0, 1.25], "hspace": 0.46})

    ax.step(np.arange(N), D, where="post", lw=0.9, color=INK)
    for b in (1, 2):
        ax.axvline(b * 3 ** m, lw=1.0, color=ACC, alpha=0.8)
    ax.set_xlim(0, N)
    ax.set_ylim(0, D.max() + 1)
    ax.set_xlabel("$n$")
    ax.set_ylabel("$D_3(n)$")
    ax.set_title("$D_3(n)$ on $[0,\\,3^{5})$, cut at the two interior multiples of $3^{4}$",
                 fontsize=12)
    _style(ax)

    for k, (b, col, ls, lw) in enumerate(zip(
            blocks, (INK, ACC, GRN), ("-", "--", ":"), (2.6, 1.7, 1.2))):
        axd.step(np.arange(3 ** m), b, where="post", lw=lw, ls=ls, color=col,
                 label="block $k=%d$:  $D_3(n+k\\cdot 3^4)-k$" % k)
    axd.set_xlim(0, 3 ** m)
    axd.set_ylim(0, base.max() + 1)
    axd.set_xlabel("$n$")
    axd.set_ylabel("shifted block")
    axd.set_title("the three blocks drawn on one axis: they coincide exactly",
                  fontsize=12)
    axd.legend(fontsize=9.5, frameon=False, loc="upper left")
    _style(axd)

    # the LaTeX caption carries the prose; the figure keeps only the number
    # that makes it a check rather than an illustration
    fig.text(0.5, 0.005,
             "largest difference between any two blocks, all $3^4$ points: %d"
             % resid, ha="center", fontsize=9)
    p = os.path.join(outdir, "d3_staircase_hires.png")
    fig.savefig(p, dpi=DPI, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    return p, resid


# ----------------------------------------------------------------- figure 2
def fig_identity(outdir):
    xs = np.linspace(-1.6, 1.6, 1400)
    fig, (ax, axr) = plt.subplots(2, 1, figsize=(7.5, 5.5), sharex=True,
                                  gridspec_kw={"height_ratios": [2.4, 1.0],
                                               "hspace": 0.12})
    worst = 0.0
    for K, col in zip(range(1, 7), plt.cm.viridis(np.linspace(0.08, 0.9, 6))):
        D = d3_array(3 ** K)
        lhs = np.array([np.sum(np.power(x, D, dtype=float)) for x in xs])
        rhs = (1.0 + xs + xs ** 2) ** K
        worst = max(worst, float(np.nanmax(np.abs(lhs - rhs))))
        ax.plot(xs, lhs, lw=2.2, color=col, label="$K=%d$" % K)
        ax.plot(xs, rhs, lw=0.9, color="white", ls="--")
        axr.plot(xs, lhs - rhs, lw=1.0, color=col)
    ax.set_yscale("symlog", linthresh=1.0)
    ax.set_ylabel("$\\sum_{n<3^K} x^{D_3(n)}$   and   $(1+x+x^2)^K$")
    ax.set_title("Both sides of $\\sum_{n<3^K} x^{D_3(n)} = (1+x+x^2)^K$, computed independently",
                 fontsize=13)
    ax.legend(ncol=6, fontsize=9, frameon=False, loc="upper center")
    _style(ax)
    axr.set_xlabel("$x$")
    axr.set_ylabel("left $-$ right")
    axr.set_title("residual (the dashed white curve above is the closed form)", fontsize=10)
    _style(axr)
    fig.text(0.5, 0.005,
             "solid: summed term by term. dashed: the product form. "
             "largest disagreement on the grid: %.2e" % worst,
             ha="center", fontsize=9)
    p = os.path.join(outdir, "d3_generating_identity.png")
    fig.savefig(p, dpi=DPI, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    return p, worst


# ----------------------------------------------------------------- figure 3
def fig_attractors(outdir):
    """The planar curves themselves, each labelled with its Moran value."""
    K = 11
    alphas = [0.20, 0.26, 0.30, 1.0 / 3.0, 0.36, 0.380718]
    notes = ["", "", "",
             "$|1+2\\cos\\pi\\alpha| = 2$ exactly, so the ratio is $1/2$",
             "", "ratio $1/\\sqrt{3}$: the Moran value reaches 2"]
    # row heights follow the measured width/height of the curves themselves
    # (row 1 averages 2.30:1, row 2 averages 1.47:1), so no panel is padded
    fig, axes = plt.subplots(2, 3, figsize=(8.25, 4.35),
                             gridspec_kw={"height_ratios": [1.0, 1.56]})
    worst = 0.0
    for ax, a in zip(axes.ravel(), alphas):
        W, resid = walk(a, K)
        worst = max(worst, resid)
        pts = np.column_stack([W.real, W.imag])
        seg = np.stack([pts[:-1], pts[1:]], axis=1)
        t = np.linspace(0, 1, len(seg))
        lc = LineCollection(seg, cmap="viridis", array=t, lw=0.35)
        ax.add_collection(lc)
        dx = pts[:, 0].max() - pts[:, 0].min()
        dy = pts[:, 1].max() - pts[:, 1].min()
        pad = 0.04 * max(dx, dy, 0.1)
        ax.set_xlim(pts[:, 0].min() - pad, pts[:, 0].max() + pad)
        ax.set_ylim(pts[:, 1].min() - pad, pts[:, 1].max() + pad)
        # keep the curve undistorted but let the panel fill its cell: widen the
        # data limits rather than shrinking the axes box
        ax.set_aspect("equal", adjustable="datalim")
        s = sigma(a)
        # three short lines rather than one wide one: at book width the panels
        # are about 2 in across and a single-line title collides with its
        # neighbours
        ax.set_title("$\\alpha=%.4f$\n$\\sigma=%.4f$\n$1/\\sigma=%.4f$"
                     % (a, s, 1.0 / s), fontsize=8, linespacing=1.25)
        for sp in ax.spines.values():
            sp.set_linewidth(0.4)
        ax.set_xticks([])
        ax.set_yticks([])
    fig.text(0.5, 0.012,
             "closed form $|S_{3^K}|=|1+2\\cos\\pi\\alpha|^{K}$ against the summed walk, "
             "every panel: largest disagreement %.2e" % worst,
             ha="center", fontsize=9)
    fig.subplots_adjust(top=0.86, bottom=0.075, hspace=0.52, wspace=0.10)
    p = os.path.join(outdir, "phase_walk_attractors_hires.png")
    fig.savefig(p, dpi=DPI, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    return p, worst


# ----------------------------------------------------------------- figure 4
def fig_3d(outdir):
    """The attractor swept along alpha, from a segment to a plane-filling curve."""
    K = 10
    A = 1.0 / 3.0                      # |1 + 2 cos(pi/3)| = 2 exactly
    fig = plt.figure(figsize=(8.6, 4.8))

    # The walk drawn in three dimensions: the plane carries S_m, the vertical
    # axis carries how far along the walk we are. The three IFS blocks then
    # stack instead of overlapping, so the recursion is visible directly.
    ax = fig.add_subplot(1, 2, 1, projection="3d")
    W, worst = walk(A, K)
    t = np.arange(len(W)) / (len(W) - 1.0)
    pts = np.column_stack([W.real, W.imag, t])
    seg = np.stack([pts[:-1], pts[1:]], axis=1)
    ax.add_collection3d(Line3DCollection(seg, cmap="viridis", array=t[:-1], lw=0.30))
    # the two planes where the leading base-3 digit changes
    for z in (1.0 / 3.0, 2.0 / 3.0):
        ax.plot([W.real.min(), W.real.max(), W.real.max(), W.real.min(), W.real.min()],
                [W.imag.min(), W.imag.min(), W.imag.max(), W.imag.max(), W.imag.min()],
                [z] * 5, lw=0.7, color=ACC, alpha=0.65)
    ax.set_xlim(W.real.min(), W.real.max())
    ax.set_ylim(W.imag.min(), W.imag.max())
    ax.set_zlim(0, 1)
    ax.set_xlabel("$\\mathrm{Re}\\, S_m/c^K$", labelpad=10)
    ax.set_ylabel("$\\mathrm{Im}\\, S_m/c^K$", labelpad=10)
    ax.set_zlabel("$m/3^{K}$", labelpad=2)
    # one short line: the caption explains the planes, and a two-line title
    # here ran into the right-hand panel's title at book width
    ax.set_title("$\\alpha=1/3$, $K=10$:  $59{,}049$ steps", fontsize=10)
    ax.view_init(elev=20, azim=-60)
    ax.set_box_aspect((1.3, 1.3, 1.05))

    ax2 = fig.add_subplot(1, 2, 2)
    aa = np.linspace(0.0, 2.0, 4000)
    with np.errstate(divide="ignore"):
        ss = sigma(aa)
    ax2.plot(aa, ss, lw=2.0, color=INK,
             label="$\\sigma(\\alpha)=\\log_3|1+2\\cos\\pi\\alpha|$")
    ax2.axhline(0.0, lw=1.0, color="#555")
    ax2.axhline(0.5, lw=1.0, ls="--", color=ACC)
    ax2.fill_between(aa, 0.5, 1.05, where=(ss >= 0.5), color=GRN, alpha=0.13,
                     label="$\\sigma\\geq 1/2$: Moran value $\\leq 2$, a curve in the plane")
    for z in (2.0 / 3.0, 4.0 / 3.0):
        ax2.axvline(z, lw=0.9, ls=":", color="#888")
    # the second label is right-aligned so it cannot run off the axis
    for a0, lab, ha, dx in ((1.0 / 3.0, "$1/3$", "left", -0.10),
                            (5.0 / 3.0, "$5/3$", "right", 0.06)):
        ax2.plot([a0], [sigma(a0)], "o", ms=6, color=ACC)
        ax2.annotate(lab + ":  $|c|=2$",
                     xy=(a0, sigma(a0)), xytext=(a0 + dx, sigma(a0) + 0.30),
                     ha=ha, fontsize=9.5, color=ACC,
                     arrowprops=dict(arrowstyle="->", color=ACC, lw=0.8))
    for a0 in (0.5, 1.0, 1.5):
        ax2.plot([a0], [0.0], "s", ms=5, color="#555")
    ax2.annotate("$\\sigma=0$ exactly at $\\alpha=1/2,\\,1,\\,3/2$",
                 xy=(1.0, 0.0), xytext=(0.48, -1.55), fontsize=9.5, color="#333",
                 arrowprops=dict(arrowstyle="->", color="#333", lw=0.8))
    ax2.set_ylim(-2.0, 1.12)
    ax2.set_xlim(0, 2)
    ax2.set_xlabel("$\\alpha$")
    ax2.set_ylabel("$\\sigma(\\alpha)$")
    ax2.set_title("the exponent that sets the ratio, with its two thresholds",
                  fontsize=12)
    ax2.legend(fontsize=9, frameon=False, loc="lower left")
    _style(ax2)

    fig.text(0.5, 0.015,
             "closed form against summed walk: %.2e" % worst,
             ha="center", fontsize=9)
    fig.subplots_adjust(top=0.90, bottom=0.11, left=0.01, right=0.97, wspace=0.34)
    p = os.path.join(outdir, "phase_walk_3d_hires.png")
    fig.savefig(p, dpi=DPI, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    return p, worst


def main():
    outdir = sys.argv[1] if len(sys.argv) > 1 else "."
    os.makedirs(outdir, exist_ok=True)
    for fn in (fig_staircase, fig_identity, fig_attractors, fig_3d):
        p, resid = fn(outdir)
        print("  %-36s %8.1f KB   check residual %s"
              % (os.path.basename(p), os.path.getsize(p) / 1024.0,
                 ("%d" % resid) if isinstance(resid, int) else ("%.2e" % resid)))


if __name__ == "__main__":
    main()
