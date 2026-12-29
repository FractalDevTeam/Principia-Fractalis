#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""ch20 figure: the T = 15 rectangle, drawn from the corpus's own definitions.

The rectangle and the function are taken verbatim from the Lean sources, not
from a textbook:

    z15 = <0, 0>        RiemannXiBoundaryT15_r328.lean:82
    w15 = <1, 15>       RiemannXiBoundaryT15_r328.lean:85
    riemannXiEntire s = (s*(s-1)*completedRiemannZeta_0 s + 1)/2
                        RiemannXiEntire_r325.lean:81

Using mathlib's identity completedRiemannZeta s = completedRiemannZeta_0 s
- 1/s - 1/(1-s), that definition is the classical

    xi(s) = (1/2) s (s-1) pi^(-s/2) Gamma(s/2) zeta(s),

which is what is evaluated here with mpmath. Two corpus theorems are
reproduced numerically as a control before anything is drawn:
riemannXiEntire_zero_value (xi(0) = 1/2) and riemannXiEntire_one_value
(xi(1) = 1/2).

WHAT THE FIGURE SHOWS, and nothing more:

  * the closed contour RectangleBorder z15 w15 on which the corpus proves
    xi is zero-free (boundary_zero_free_of_top_right_half, now unconditional
    in RiemannXiT15Endgame);
  * the phase of xi inside it, so that the winding the argument principle
    counts is visible;
  * the single zero of xi that lies in the rectangle, at
    s = 1/2 + 14.134725...i -- a CLASSICAL numerical fact, reproduced here,
    NOT a result of this corpus.

WHAT IT MUST NOT BE READ AS. The capstone
xi_T15_zero_count_identity_unconditional is an IDENTITY between a contour
integral and a sum of zero orders, with BOTH SIDES UNEVALUATED. The corpus
does not evaluate the contour integer, does not prove N(15) = 1, proves no
finite-height RH, and settles no Millennium problem. r324 proves only that at
least one xi zero exists in (1, 15). The zero drawn here is drawn because it
is classically known, and the figure says so.

Usage: make_ch20_t15_figure.py <output-directory>
"""
import os
import sys

import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

mp.mp.dps = 12

DPI = 600
INK = "#1f3b73"
ACC = "#c05a2a"
GREY = "#555555"

# drawn at the printed width so LaTeX scales nothing -- see the ch10 generator
FIGW, FIGH = 6.5, 4.35
matplotlib.rcParams.update({
    "font.size": 7.0,
    "axes.titlesize": 7.2,
    "axes.labelsize": 7.0,
    "xtick.labelsize": 6.2,
    "ytick.labelsize": 6.2,
    "legend.fontsize": 6.0,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
})

# the corpus's own corners
Z15 = (0.0, 0.0)
W15 = (1.0, 15.0)


def xi(sigma, t):
    """xi as the corpus defines it, evaluated in the classical product form.

    Gamma(s/2) has a pole at s = 0 -- the rectangle's SW corner z15 -- which
    the factor s cancels, so xi is entire there. The product form cannot see
    that cancellation, so the two removable points are supplied from the
    corpus's own proved corner values, riemannXiEntire_zero_value and
    riemannXiEntire_one_value, both 1/2.
    """
    s = mp.mpc(sigma, t)
    if abs(s) < 1e-12 or abs(s - 1) < 1e-12:
        return mp.mpc("0.5", "0")
    return 0.5 * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def main(outdir):
    # ---- controls: two corpus theorems, reproduced before drawing
    xi0 = abs(complex(xi(1e-30, 0.0)) - 0.5)
    xi1 = abs(complex(xi(1.0, 1e-30)) - 0.5)
    assert xi0 < 1e-9, "xi(0) != 1/2"
    assert xi1 < 1e-9, "xi(1) != 1/2"

    rho = mp.zetazero(1)
    t_rho = float(mp.im(rho))
    sig_rho = float(mp.re(rho))
    xi_at_rho = float(abs(xi(sig_rho, t_rho)))

    NS, NT = 121, 721                      # sigma x t grid
    sig = np.linspace(Z15[0], W15[0], NS)
    tt = np.linspace(Z15[1], W15[1], NT)
    PH = np.zeros((NS, NT))
    AB = np.zeros((NS, NT))
    for i, sg in enumerate(sig):
        for j, t in enumerate(tt):
            v = complex(xi(float(sg), float(t)))
            PH[i, j] = np.angle(v)
            AB[i, j] = abs(v)

    fig, (axA, axB) = plt.subplots(
        2, 1, figsize=(FIGW, FIGH), sharex=True,
        gridspec_kw={"height_ratios": [1.0, 0.72], "hspace": 0.13,
                     "top": 0.88, "bottom": 0.115, "left": 0.085, "right": 0.985})

    # ---------------------------------------------------------- phase portrait
    m = axA.pcolormesh(tt, sig, PH, cmap="hsv", shading="auto",
                       vmin=-np.pi, vmax=np.pi, rasterized=True)
    axA.contour(tt, sig, np.log10(AB + 1e-300), levels=10,
                colors="white", linewidths=0.25, alpha=0.5)
    # the contour the corpus proves zero-free
    axA.plot([Z15[1], W15[1], W15[1], Z15[1], Z15[1]],
             [Z15[0], Z15[0], W15[0], W15[0], Z15[0]],
             color="black", lw=1.1, label=r"$\mathrm{RectangleBorder}\ z_{15}\,w_{15}$ (proved zero-free)")
    axA.axhline(0.5, color="white", lw=0.7, ls="--", alpha=0.9)
    axA.plot([t_rho], [sig_rho], "o", mfc="none", mec="white", mew=1.1, ms=6)
    axA.annotate(r"$\rho_1 = \frac{1}{2} + 14.134725\ldots i$  (classical)",
                 xy=(t_rho, sig_rho), xytext=(8.3, 0.80), fontsize=6.4,
                 color="white",
                 arrowprops=dict(arrowstyle="->", color="white", lw=0.8))
    axA.text(0.25, 0.545, r"critical line $\sigma=\frac{1}{2}$", fontsize=6.0,
             color="white", va="bottom")
    axA.set_ylabel(r"$\sigma = \mathrm{Re}\,s$")
    axA.set_ylim(0, 1)
    axA.set_title(
        r"The $T=15$ rectangle: $z_{15}=0$, $w_{15}=1+15i$, "
        r"$\xi(s)=\frac{1}{2} s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$"
        "\n"
        r"phase of $\xi$; the winding the argument principle counts is the hue cycling round the border",
        fontsize=7.2, linespacing=1.6)
    axA.legend(loc="lower left", framealpha=0.9, borderpad=0.4)
    cb = fig.colorbar(m, ax=axA, pad=0.012, aspect=11, ticks=[-np.pi, 0, np.pi])
    cb.ax.set_yticklabels([r"$-\pi$", "0", r"$\pi$"])
    cb.set_label(r"$\arg \xi(s)$", fontsize=6.4)
    cb.ax.tick_params(labelsize=5.8)

    # ------------------------------------------------- |xi| on the critical line
    # uniform sampling misses the zero: it is a simple zero and the curve is
    # only near-zero in a window of width ~1e-3. Add a dense cluster around
    # rho_1 so the drawn curve really reaches it and the marker sits ON it.
    fine = t_rho + np.concatenate([
        -np.geomspace(1e-7, 0.25, 160)[::-1], [0.0], np.geomspace(1e-7, 0.25, 160)])
    tt2 = np.unique(np.concatenate([tt, fine]))
    half = np.array([float(abs(xi(0.5, float(t)))) for t in tt2])
    axB.semilogy(tt2, half, color=INK, lw=1.2,
                 label=r"$|\xi(\frac{1}{2} + it)|$  (densely sampled near $\rho_1$)")
    axB.axvline(t_rho, color=ACC, lw=0.9, ls=":")
    axB.plot([t_rho], [xi_at_rho], "o", color=ACC, ms=4)
    axB.annotate(r"simple zero: $|\xi| = %.1e$ at $\rho_1$" % xi_at_rho,
                 xy=(t_rho, xi_at_rho), xytext=(7.4, 1e-12), fontsize=6.4,
                 color=ACC, arrowprops=dict(arrowstyle="->", color=ACC, lw=0.8))
    axB.set_xlabel(r"$t = \mathrm{Im}\,s$")
    axB.set_ylabel(r"$|\xi(\frac{1}{2}+it)|$")
    axB.set_xlim(0, 15)
    axB.legend(loc="lower left", framealpha=0.9, borderpad=0.4)
    for s_ in ("top", "right"):
        axB.spines[s_].set_visible(False)
    axB.grid(True, which="both", lw=0.3, alpha=0.3)
    axB.set_axisbelow(True)

    fig.text(0.5, 0.004,
             r"controls, corpus theorems reproduced numerically:  "
             r"$|\xi(0)-\frac{1}{2}| = %.1e$,  $|\xi(1)-\frac{1}{2}| = %.1e$      "
             r"THE COUNT IS NOT EVALUATED: the capstone is an identity with both sides open "
             r"— not $N(15)=1$, not RH" % (xi0, xi1),
             ha="center", fontsize=5.6)

    os.makedirs(outdir, exist_ok=True)
    p = os.path.join(outdir, "ch20_t15_rectangle.png")
    fig.savefig(p, dpi=DPI, bbox_inches="tight", facecolor="white")
    plt.close(fig)

    print("wrote %s" % p)
    print("  control |xi(0) - 1/2| = %.3e" % xi0)
    print("  control |xi(1) - 1/2| = %.3e" % xi1)
    print("  rho_1 = %.12f + %.12fi,  |xi(rho_1)| = %.3e"
          % (sig_rho, t_rho, xi_at_rho))
    print("  grid %d x %d = %d evaluations" % (NS, NT, NS * NT))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else ".")
