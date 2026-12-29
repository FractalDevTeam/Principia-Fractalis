#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""ch10 figure: the exponent sigma against the dimension 1/sigma, at the
Navier-Stokes alpha.

Reuses the definitions from tools/make_fractal_figures.py verbatim (d3_array,
sigma, walk) -- nothing is reimplemented and nothing is fitted.

WHAT THIS FIGURE ASSERTS, and nothing more:

  * alpha = 5/3 is the NS value MEASURED on IBM Quantum hardware (143.csv),
    not a derived constant.
  * At that alpha the arithmetic is exact: cos(5 pi/3) = 1/2, so
    |c| = |1 + 2 cos(pi alpha)| = 2 EXACTLY, sigma = log_3 2, and Moran's
    similarity dimension for three similitudes of ratio 1/|c| is
    log 3 / log|c| = 1/sigma = log_2 3 = 1.58496...

  * THE NON-IDENTITY THE FIGURE EXISTS TO MAKE VISIBLE:
        1/sigma(5/3) = log_2 3 = 1.58496...   is NOT   5/3 = 1.66667...
    They differ by about 4.9%. The numeral "5/3" labels the alpha; it is not
    the Kolmogorov exponent reappearing. No identity is claimed and none
    should be read in.

  * sigma is an EXPONENT; the dimension is its RECIPROCAL. The two curves are
    drawn together because conflating them is a mistake the corpus has already
    made once (ch01 printed 0.631 as a box-counting dimension; 0.6309 is
    log_3 2 = sigma(1/3), whose dimension is 1/sigma = 1.585).

SCOPE, which travels in the caption: similarity dimension equals Hausdorff
dimension only under the open set condition, WHICH IS NOT ESTABLISHED here;
without it Moran's value is an upper bound. Contraction needs sigma > 0.

Usage: make_ch10_sigma_figure.py <output-directory>
"""
import os
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection

DPI = 600
INK = "#1f3b73"
ACC = "#c05a2a"
GRN = "#2e7d5b"
GREY = "#555555"

# DESIGNED AT FINAL PRINT SIZE. The first attempt drew 12.6 in wide and let
# LaTeX scale it to 	extwidth (~0.52), which rendered the panel text near 5 pt;
# bumping the font sizes instead overflowed the panel. The fix is to draw at the
# width the page will actually use, so nothing is scaled and the sizes below are
# the true printed sizes. Only visible by compiling the harness and looking.
FIGW, FIGH = 6.5, 3.80          # inches, drawn at the printed width
matplotlib.rcParams.update({
    "font.size": 7.0,
    "axes.titlesize": 7.2,
    "axes.labelsize": 7.0,
    "xtick.labelsize": 6.2,
    "ytick.labelsize": 6.2,
    "legend.fontsize": 5.9,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
})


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
    """Normalised phase walk S_m / c^K, and the closed-form residual."""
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


def main(outdir):
    ALPHA_NS = 5.0 / 3.0
    K = 9

    # ---- verify the exact arithmetic BEFORE drawing it
    c_abs = abs(1 + 2 * np.cos(np.pi * ALPHA_NS))
    sig = sigma(ALPHA_NS)
    moran = 1.0 / sig
    err_c = abs(c_abs - 2.0)
    err_moran = abs(moran - np.log(3) / np.log(2))
    assert err_c < 1e-12, "|c| is not 2 at alpha=5/3"
    assert err_moran < 1e-12, "1/sigma is not log_2 3"

    W, resid = walk(ALPHA_NS, K)

    fig = plt.figure(figsize=(FIGW, FIGH))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.0, 1.12], wspace=0.30,
                          top=0.82, bottom=0.16, left=0.075, right=0.985)

    # ---------------------------------------------------------------- panel A
    axA = fig.add_subplot(gs[0, 0])
    pts = np.column_stack([W.real, W.imag])
    segs = np.stack([pts[:-1], pts[1:]], axis=1)
    lc = LineCollection(segs, cmap="viridis",
                        array=np.linspace(0, 1, len(segs)), lw=0.3)
    axA.add_collection(lc)
    axA.set_xlim(pts[:, 0].min() - 0.05, pts[:, 0].max() + 0.05)
    axA.set_ylim(pts[:, 1].min() - 0.05, pts[:, 1].max() + 0.05)
    axA.set_aspect("equal", adjustable="box")
    axA.set_xlabel(r"$\mathrm{Re}\, S_m / c^{K}$")
    axA.set_ylabel(r"$\mathrm{Im}\, S_m / c^{K}$")
    # facts go in the title block, never in a floating box over the curve --
    # an overlapping annotation is the defect this figure set already has once
    axA.set_title(
        r"$\alpha = 5/3$ (NS, measured), $K=%d$: %s steps" % (K, format(3 ** K, ","))
        + "\n"
        + r"$|c| = |1+2\cos \pi\alpha| = 2$ exactly,   $\sigma = \log_3 2 = %.5f$" % sig
        + "\n"
        + r"Moran $1/\sigma = \log_2 3 = %.5f$" % moran,
        fontsize=7.2, linespacing=1.6)
    _style(axA)

    # ---------------------------------------------------------------- panel B
    axB = fig.add_subplot(gs[0, 1])
    a = np.linspace(0.0, 2.0, 4001)
    with np.errstate(divide="ignore", invalid="ignore"):
        s = sigma(a)
        inv = np.where(s > 0.05, 1.0 / np.maximum(s, 1e-9), np.nan)

    axB.plot(a, s, color=INK, lw=1.3, label=r"$\sigma(\alpha)=\log_3|1+2\cos\pi\alpha|$")
    axB.plot(a, inv, color=ACC, lw=1.3, ls="--",
             label=r"dimension $1/\sigma(\alpha)$  (Moran, $\sigma>0$)")
    axB.axhline(5.0 / 3.0, color=GREY, lw=1.1, ls=":",
                label=r"Kolmogorov $5/3 = 1.66667$ — for contrast only")
    axB.axhline(0.0, color="0.45", lw=0.8)

    axB.plot([ALPHA_NS], [sig], "o", color=INK, ms=4, zorder=5)
    axB.plot([ALPHA_NS], [moran], "o", color=ACC, ms=4, zorder=5)
    # labels sit in empty regions, checked against the rendered page
    axB.annotate(r"$\sigma(5/3)=%.5f$" % sig, xy=(ALPHA_NS, sig),
                 xytext=(0.72, 0.62), fontsize=6.6, color=INK,
                 arrowprops=dict(arrowstyle="->", color=INK, lw=0.9))
    axB.annotate(r"$1/\sigma(5/3)=\log_2 3=%.5f$" % moran, xy=(ALPHA_NS, moran),
                 xytext=(0.74, 2.12), fontsize=6.6, color=ACC,
                 arrowprops=dict(arrowstyle="->", color=ACC, lw=0.9))
    # the gap is measured AT alpha = 5/3, between the Moran value and 5/3;
    # anchoring this arrow anywhere else would label a different quantity
    axB.annotate(r"gap $4.90\%$ at $\alpha=5/3$", xy=(ALPHA_NS, (moran + 5 / 3) / 2),
                 xytext=(1.30, 2.52), fontsize=6.4, color=GREY,
                 arrowprops=dict(arrowstyle="->", color=GREY, lw=0.8))

    axB.set_xlim(0, 2)
    axB.set_ylim(-1.1, 2.75)
    axB.set_xlabel(r"$\alpha$")
    axB.set_ylabel(r"$\sigma$   and   $1/\sigma$")
    axB.set_title("the exponent and the dimension are reciprocals, not the same curve",
                  fontsize=7.2)
    axB.legend(loc="lower left", fontsize=5.9, framealpha=0.95,
               borderpad=0.5, handlelength=2.4)
    _style(axB)

    fig.text(0.5, 0.004,
             r"closed form $|S_{3^K}|=|1+2\cos\pi\alpha|^{K}$ against the summed walk: "
             r"%.2e      departure of $|c|$ from 2: %.1e      "
             r"of $1/\sigma$ from $\log_2 3$: %.1e      "
             r"$1/\sigma = 1.58496 \neq 5/3 = 1.66667$ — no identity is claimed"
             % (resid, err_c, err_moran),
             ha="center", fontsize=5.6)

    os.makedirs(outdir, exist_ok=True)
    p = os.path.join(outdir, "ch10_sigma_vs_dimension.png")
    fig.savefig(p, dpi=DPI, bbox_inches="tight", facecolor="white")
    plt.close(fig)

    print("wrote %s" % p)
    print("  |c|            = %.15f   (err %.2e)" % (c_abs, err_c))
    print("  sigma(5/3)     = %.15f" % sig)
    print("  1/sigma        = %.15f   (log_2 3, err %.2e)" % (moran, err_moran))
    print("  Kolmogorov 5/3 = %.15f   -> differ by %.2f%%"
          % (5 / 3, 100 * abs(moran - 5 / 3) / (5 / 3)))
    print("  walk residual  = %.3e over %s steps" % (resid, format(3 ** K, ",")))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else ".")
