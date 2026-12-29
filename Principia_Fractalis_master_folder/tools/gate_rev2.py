#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Reusable revision-2 gate. Runs over every revised chapter.

Checks, per chapter:
  * LaTeX balance (environments, braces, inline $)
  * every \revmark{} marker resolves to a record entry
  * named defect strings are GONE from the chapter text
  * withdrawn material is PRESENT in the record (LaTeX-escape normalised)
  * unrevised chapters are still byte-identical to the original
"""
import io, os, re, sys


# ---------------------------------------------------------------------------
# Reverse coverage: every record entry must be pointed at from the chapter text.
# Revision 2: "Put a small marker in the text where information was updated."
# NO_MARKER_OK are source-level repairs with no claim at the site; a status
# entry summarises a whole chapter and has no single site either.
# RC.6 added 2026-12-19, same class as R3.6: Appendix C pointed at the wrong
# chapter, so the repair is a cross-reference and there is no claim at the site
# to mark. Its own title says so. A marker invented for it would point a reader
# at an entry about a \ref they cannot see.
# RF0.10 is a source-level repair with no claim at its site: eight
# front/back-matter headings were issued twice, in main.tex and again in
# the included file. There is no sentence to mark.
NO_MARKER_OK = {'R3.6', 'R4.9', 'RC.6', 'RF0.10'}


def coverage(rec_text, chapter_texts):
    # WIDENED 2026-12-18: appendix entries are labelled by the appendix letter,
    # not a chapter number -- `RH.1` is the Appendix H entry and it carries three
    # markers. `R\d+` matched none of them, so every appendix entry and every
    # marker pointing at one was invisible here while the appendices were being
    # revised. The label grammar is R<chapter number or appendix letter(s)>.<k>.
    _LAB = r'(R(?:\d+|[A-Za-z]+\d*)\.\d+)'
    entries = re.findall(r'\\subsection\*\{' + _LAB + r'\s*---\s*([^}]*)\}', rec_text)
    marks = set()
    for t in chapter_texts:
        marks.update(re.findall(r'\\revmark\{' + _LAB + r'\}', t))
    missing = [(k, ttl) for k, ttl in entries
               if k not in marks
               and k not in NO_MARKER_OK
               and 'verification status' not in ttl.lower()]
    print()
    print('=== every record entry is pointed at from the text ===')
    print('  entries %d   distinct markers %d   unmarked-by-design %d'
          % (len(entries), len(marks), len(NO_MARKER_OK)))
    for k, ttl in missing:
        print('  %-8s NO MARKER IN TEXT  %s' % (k, ttl[:70]))
    if not missing:
        print('  all substantive entries carry a marker')
    return len(missing)
from collections import Counter

BS = chr(92)
# Root resolution: honour PF_REV2_ROOT so the gate runs from Windows over
# \\wsl.localhost as well as from inside WSL. Previously `~` resolved to
# C:\\Users\\psolo on Windows and the gate died on the first file it opened.
# the repo root is where this file lives, not where HOME happens to point:
# running the gate from Windows made '~' resolve to C:/Users/psolo and the
# tool then looked for the book in a directory that does not exist.
R = (os.environ.get('PF_REV2_ROOT')
     or os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# Published baseline. The WSL spelling is the default; from Windows the same
# volume is E:\, and before 2026-12-18 the hardcoded /mnt/e path simply did not
# exist there, so the pristine/drift section silently reported `pristine 0` --
# a blind check. PF_REV2_BASE overrides; otherwise fall back to the Windows
# spelling when the POSIX one is absent.
_A_POSIX = '/mnt/e/DOWWNLOADS BACK UP/Principia_Fractalis_FINAL_PUBLICATION_2025-11-08'
_A_WIN = r'E:\DOWWNLOADS BACK UP\Principia_Fractalis_FINAL_PUBLICATION_2025-11-08'
# 2026-12-18, the same blindness again from the other direction: E: went
# OFFLINE mid-session, so both spellings vanished, every baseline lookup missed,
# and the section reported `pristine 0  revised []  DRIFT none` -- a clean bill
# of health from a check that compared nothing. A verified copy of the
# publication (recovered from Acer, md5-matched against the in-tree
# .orig-20261213 originals) now sits beside the backups and is the fallback of
# record. An MSYS drive path from Git Bash is translated too: Windows Python
# cannot resolve /c/Users.
def _winpath(p):
    if not p:
        return p
    m = re.match(r'^/([A-Za-z])/(.*)$', p.replace(chr(92), '/'))
    if m and not os.path.isdir(p):
        cand = '%s:/%s' % (m.group(1).upper(), m.group(2))
        if os.path.isdir(cand):
            return cand
    return p


_A_LOCAL = 'C:/Users/psolo/pf-backups/Principia_Fractalis_FINAL_PUBLICATION_2025-11-08'
A = (_winpath(os.environ.get('PF_REV2_BASE'))
     or (_A_POSIX if os.path.isdir(_A_POSIX)
         else _A_WIN if os.path.isdir(_A_WIN)
         else _A_LOCAL))
if not os.path.isdir(A):
    print('GATE: FAIL -- no published baseline is reachable at %r.' % A)
    print('  The pristine/drift and preservation checks compare against the')
    print('  2025-11-08 publication. With no baseline they compare NOTHING and')
    print('  report a clean bill of health, which is worse than failing.')
    sys.exit(1)
REC = os.path.join(R, 'backmatter', 'revision_record.tex')

# defect strings that must no longer appear in the revised chapter text
DEFECTS = {
    # --- ch20/ch21/ch25 ledger alignment, 2026-12-18 (BOOK WORK item 4) ---
    'ch20_riemann_hypothesis.tex': [
        ('we apply Fractal Resonance Mathematics to resolve', 'R20.1 promised a resolution'),
        ('Demonstrate 150-digit precision verification', 'R20.1 the 150-digit aim'),
        ("And we're going to prove it using consciousness", 'R20.1 intuitive-box promise'),
        ("We're going to prove this by constructing", 'R20.1 keyidea promise'),
        (r'\begin{corollary}[RH Resolution]', 'R20.2 the RH Resolution corollary'),
        ('Completion requires extending to the', 'R20.2 the withdrawing proof'),
        ('We have presented a resolution of the Riemann Hypothesis', 'R20.3 conclusion lead'),
        ('**Verified** correspondence at 150-digit precision', 'R20.3 verified bullet'),
        ('This correspondence is verified at 150-digit precision.', 'R20.1 the theorem 150-digit claim'),
        ('Complete rigorous proof with convergence analysis', 'R20.2 complete rigorous proof'),
    ],
    'ch21_p_vs_np.tex': [
        ('But Theorem \\ref{thm:main-p-neq-np} proves P', 'R21.1 a conjecture that proves'),
        ('But P $\\neq$ NP, so one-way functions must exist', 'R21.1 unconditional corollary'),
        ('Proof 3 of Theorem', 'R21.1 exercise pointer'),
        (r'\begin{theorem}[Universal Coherence]', 'R21.2 theorem over a measurement'),
        ('with critical values consistently measured as', 'R21.2 consistently measured'),
        ('our 100\\% success rate suggests', 'R21.2 the solve-rate reading'),
        ('P-class problems consistently resonate', 'R21.2 withdrawn finding'),
        ('No overlap: P and NP form distinct resonance clusters', 'R21.2 withdrawn finding'),
        (r'\begin{remark}[Statistical Significance]', 'R21.3 the significance remark'),
        ('P(\\text{all 143 by chance}) < 10^{-43}', 'R21.3 the p-value'),
        ('rigorous mathematical foundations and compelling computational evidence', 'R21.4 conclusion lead'),
        ('Computational Validation Across 143 Problems', 'R21.4 validation heading'),
        ('strongly suggests P $\\neq$ NP, while opening', 'R21.4 final assessment'),
        ('0.0054) than P languages', 'R21.5 the wrong gap'),
        ('\\Delta\\chi^2 \\approx 0.0054$ crystallization gap', 'R21.5 the wrong symbol'),
        ('now analytically derived', 'R21.6 analytically derived'),
        ('are now analytically solved', 'R21.6 analytically solved'),
        ('relates operators via golden angle rotation', 'R21.7 refuted conjecture as live'),
        ('There is an empirically measured spectral gap', 'R21.2 the measured-gap claim'),
        ('validated across 143 computational problems', 'R21.2 the validated-across claim'),
    ],
    'ch25_hodge_conjecture.tex': [
        (r'\leq \frac{1}{1-0.95} = 20', 'R25.2 the reversed bound'),
        ('$r \\leq 20$ is the Hankel rank', 'R25.2 the substituted bound'),
        ('100\\% of tested Hodge classes have', 'R25.1 the success rate'),
        ('confirms spectral concentration $\\geq 0.95$ for all', 'R25.1 the inconsistent claim'),
        (r'\approx 0.9612', 'R25.4 the wrong ch2 value'),
        ('We have presented computational evidence for the Hodge Conjecture', 'R25.3 conclusion lead'),
        ('\\textbf{Validation}: 100\\% success on test varieties', 'R25.3 validation bullet'),
        ('they \\textit{must} crystallize into algebraic form', 'R25.3 conjecture as fact'),
    ],
    # --- ch22 / ch23, 2026-12-18 (audit Sec 0.2 and Sec 0.5) ---
    'ch22_navier_stokes.tex': [
        ('we resolve the third Millennium Problem by proving global', 'R22.1 resolve claim'),
        ('We will prove global existence by showing singularities', 'R22.1 proof promise'),
        (r'\begin{theorem}[No Finite-Time Blowup]', 'R22.2 unconditional theorem'),
        ('but vorticity remains bounded:', 'R22.3 bounded-vorticity sentence'),
        ('with finite vorticity gradient.', 'R22.3 gradient mislabel'),
        (r'\textbf{Step 5: Global Regularity}', 'R22.4 unconditional step title'),
        ('Therefore, smooth solutions exist globally: $', 'R22.4 unconditional C-infinity'),
        ('We have resolved the Navier-Stokes existence and smoothness problem', 'R22.5 conclusion claim'),
        (r'\item \textbf{Proof}: Global smooth solutions exist', 'R22.5 proof bullet'),
        ('The Navier-Stokes problem is not merely solved', 'R22.5 closing flourish'),
    ],
    'ch23_yang_mills.tex': [
        ('empirically measured mass gap $\\Delta = 420.43 \\pm 0.05$ MeV', 'R23.1 objectives figure'),
        ('confinement emerges from resonance zeros at', 'R23.1 objectives mechanism'),
        ('any gluon excitation is $\\Delta \\approx 420$ MeV', 'R23.1 intuitive figure'),
        ('The mass gap $\\Delta = 420.43$ MeV is the minimum energy cost', 'R23.1 ontological figure'),
        (r'\item First zero occurs at $\omega_c = 2.13198462...$', 'R23.1 theorem item iv'),
        (r'\item The resonance coefficient $\rho(\omega) = \Real', 'R23.1 theorem item iii'),
        ('The first zero is stable to', 'R23.1 level3 stability claim'),
        ('with string tension:', 'R23.3 tension lead-in'),
        ('This is the mass gap: you cannot create excitations', 'R23.1 forbidden-zone claim'),
        (r'\frac{\pi}{10} = 420.43 \pm 0.05 \text{ MeV}}', 'R23.1 the boxed figure'),
        ('0.314159 = 420.43$ MeV', 'R23.1 the false arithmetic'),
        (r'&= \Delta = 420.43 \text{ MeV}', 'R23.1 glueball spectrum'),
        ('& 420.43 MeV & 400-500 MeV', 'R23.1 table row'),
        ('$\\Delta = 420.43$ MeV from resonance zero at', 'R23.1 conclusion row'),
        ('verify that $\\Delta = 420.43$ MeV.', 'R23.1 exercise 3'),
        (r'\Delta_{\text{phys}} = 420.43$ MeV', 'R23.1 research problem 2'),
        (r'\begin{proposition}[Resonance Zeros]', 'R23.1 asserted proposition'),
        ('Locate the zero near $\\omega_c = 2.132$', 'R23.1 exercise 2'),
        ('This matches lattice QCD predictions for the lightest glueball', 'R23.2 agreement claim'),
        ('falls precisely in this range.', 'R23.2 precision claim'),
        (r'\begin{remark}[Empirical Validation]', 'R23.2 validation remark'),
        (r'\item \textbf{Validation}: Matches lattice QCD within 5-10\%', 'R23.2 conclusion row'),
        (r'\sigma = \frac{\Delta^2}{4\pi\hbar c} = (440.21 \pm 2.1 \text{ MeV})^2', 'R23.3 tension relation'),
        ('Area law with string tension $\\sqrt{\\sigma} = 440$ MeV', 'R23.3 conclusion row'),
        ('Compute the string tension $\\sigma = \\Delta^2/(4\\pi\\hbar c)$ and express', 'R23.3 exercise 4'),
        ('satisfies the conditions of Minlos theorem. Hence, a unique probability', 'R23.4 unconditional existence'),
        ('We have provided computational evidence for Yang-Mills existence and mass gap', 'R23.1 conclusion opener'),
        ('The mass gap is the frequency where this interference is perfect.', 'R23.1 conclusion closer'),
        ('The glueball spectrum predicted by our framework:', 'R23.2 spectrum lead-in'),
    ],
    # --- the four repairs of 2026-12-17 (see tools/gate_four_repairs.py) ---
    'ch27_dark_energy_expansion.tex': [
        (r'\subsection{The 94.3\% Improvement}', 'R27.1 heading'),
        (r'= 333.1 \quad \text{(94.3\% better)}', 'R27.1 boxed percentage'),
        (r'adjusted improvement: 94.3\%.', 'R27.1 adjusted figure'),
        (r'94.3\% better $\chi^2$ than standard', 'R27.1 summary row'),
        (r'$(333.1 / 354.2) \times 100\% = 94.0\%$', 'R27.1 wrong normalisation'),
    ],
    'ch28_early_universe.tex': [
        (r'the 94.3\% improvement over standard cosmology', 'R28.1 forward pointer'),
    ],
    'ch29_observational_tests.tex': [
        (r'\boxed{\text{Adjusted improvement} = 94.3\%}', 'R29.1 adjusted box'),
        (r'**94.3\% improvement** claimed throughout', 'R29.1 book-wide claim'),
        (r'\frac{333.1}{354.2} \times 100\% = 94.0\%', 'R29.1 wrong substitution'),
        (r'(\textbf{94.3\% improvement})', 'R29.1 combined row'),
        (r'or **94.3\% better fit**', 'R29.1 intuitive box'),
    ],
    'ch32_consciousness_quantification.tex': [
        (r'Universal threshold 0.95 derived from human data.', 'R6.8 threshold caveat'),
    ],
    'ch01_numbers.tex': [
        ('most compact representation', 'R1.1 false compactness'),
        (r'D_3(n) \equiv n \pmod{3}', 'R1.2 false theorem'),
        ('But also:', 'R1.2 invalid step'),
        ('This generalizes the classical', 'R1.2 wrong generalisation'),
        (r'\approx 25', 'R1.4 asymptotic-as-max'),
        ('This figure would show', 'R1.6 placeholder'),
        (r'\alpha = 1/2', 'R1.5 wrong alpha'),
        (r'\alpha = e', 'R1.5 wrong alpha'),
    ],
    'ch09_spectral_unity.tex': [
        ('the correction vanishes at $s = 1/2 + it$, mapping', 'R9.2 vanishing-correction claim'),
        ('The operator $T_N$ is self-adjoint only when', 'R9.4 self-adjointness selects ch2'),
        ('the functional equation $\\zeta(s) = \\zeta(1-s)$ combined', 'R9.4 false functional equation'),
        ('The three-fold symmetry requires zeros to lie', 'R9.5 three-fold symmetry claim'),
        ('grows logarithmically, destabilizing such states', 'R9.6 suppression claim'),
        ('combine to rigorously constrain all zeros', 'R9.6 three-mechanism conclusion'),
        ('Therefore, \\textbf{P $\\neq$ NP}', 'R9.7 therefore P != NP'),
        ('This proves P $\\neq$ NP.', 'R9.7 greenbox proof claim'),
        ('are self-adjoint on their respective domains if and only if', 'R9.8 malformed biconditional'),
        ('This remarkable result connects cosmological observations', 'R9.11 derivation claim'),
        ('this gives $\\eta \\approx 1.31$, a 31\\% speedup', 'R9.12 enhancement figure'),
        ('FRO formula yielded:', 'R9.13 per-zero ch2'),
        ('is the natural frequency of the Timeless Field, arising', 'R9.14 natural-frequency gloss'),
        ('stabilizes. Complete proof in', 'R9.15 deferred proof 1'),
        ('Complete technical proof in', 'R9.15 deferred proof 2'),
    ],
    'ch08_field_equations.tex': [
        ('8\\pi G \\left( T^{\\mu\\nu} + C^{\\mu\\nu} \\right)}', 'R8.2 boxed index mismatch'),
        ('8\\pi G (T^{\\mu\\nu} + C^{\\mu\\nu})\n\\end{equation}\n\nwith modified', 'R8.2 conclusion index mismatch'),
        ('\\approx \\Lambda_0 \\cdot 10^{-120}', 'R8.4 the 10^-120 step'),
        ('This precisely explains the observed smallness', 'R8.4 precision claim'),
        ('\\text{ch}_2 \\rangle < 0.95$, dark energy', 'R8.4 the false threshold'),
        ("But it's real. Consciousness creates energy", 'R8.7 conversion-rate gloss'),
        ('Detectable with superconducting gravimeters', 'R8.8 detectability claim'),
        ('Atomic spectra shift slightly', 'R8.9 spectra claim'),
        ('potential\\cite{higgs1964,weinberg1995} with a minimum', 'R8.11 Mexican hat claim'),
        ('provides the energy barrier that must be overcome', 'R8.11 barrier claim'),
        ('Once conscious, you stay conscious', 'R8.11 stability claim'),
        ('multipole $\\ell \\sim 95$', 'R8.12 multipole prediction'),
        ('\\textbf{The universe is not mechanical', 'R8.13 conclusion flourish'),
        ('we recover Theorem \\ref{thm:modified-friedmann}', 'R8.10 wrong xref'),
        ('create zero-energy states:', 'R8.6 zero-energy premise'),
        ('The universe is not a closed system', 'R8.6 open-system claim'),
        ('Energy converts reversibly to consciousness information', 'R8.5 I c^2 equivalence'),
        ('Modifies spacetime curvature through', 'R8.6 keyidea curvature'),
        ('Creates or destroys energy through', 'R8.6 keyidea creation'),
    ],
    'ch07_constants.tex': [
        (r'\alpha = 2Dk/(D+\text{freq})$, a \emph{rational} lattice', 'R7.19 wrong peak law'),
        ('for $\\mathbf{P}$ versus $\\mathbf{NP}$\n($\\varphi + \\tfrac14$) and for', 'R7.20 P-vs-NP agrees'),
        ('= 0.0539677287...}', 'R7.4 boxed eigenvalue-difference form'),
        ('0.4327896... = 0.0539677287', 'R7.4 the wrong subtraction'),
        ('\\textbf{P $\\neq$ NP Proof}', 'R7.5 P!=NP proof claim'),
        ('is the maximum speedup quantum superposition', 'R7.3 11.22 speedup'),
        ('emerges rigorously from polylogarithm theory', 'R7.1 rigorous polylog'),
        ('is the decimal system, giving exactly 10 bins', 'R7.1 decimal bins'),
        ('are not chosen but \\textit{emerge necessarily}', 'R7.6 sacred necessity'),
        ('unique tensor products (Chapter', 'R7.7 nuclearity claim'),
        ("it's mathematical necessity", 'R7.7 mathematical necessity'),
        ('(50\\% more entanglement capacity)', 'R7.8 fifty percent'),
        ('but nature prefers qutrits', 'R7.8 nature prefers'),
        ('emerges from four completely independent approaches', 'R7.9 four derivations'),
        ('p_c = 0.95 \\quad', 'R7.9 percolation list item'),
        ('= 1 - 0.05 = 0.95\n\\end{equation}', 'R7.9 the substitution'),
        ('\\text{ch}_2 = 1 - P_e = 0.95\n\\end{equation}', 'R7.9 shannon conclusion'),
        ('\\mathcal{E}(\\mathcal{E}) = 0 + 0 + V(0) = 0', 'R7.10 zero energy'),
        ('Total energy at emergence point: $E(', 'R7.10 theorem item'),
        ('R_f(1, 2) \\approx 0.0233812', 'R7.11 back-solved value'),
        ('within 0.7\\% of the experimental value', 'R7.11 0.7 percent'),
        ('Account for the discrepancy using renormalization', 'R7.11 exercise'),
        ('fails to converge for irrational $\\alpha$', 'R7.12 case 1'),
        ('only mathematical necessity.', 'R7.12 no free parameters'),
        ('& Kolmogorov cascade &', 'R7.13 NS row gloss'),
        ('{c^3}{m_P^2} \\cdot \\tau_{\\mathcal{C}}', 'R7.15 gravity coefficient'),
        ('\\hbar/c^2$ is the time scale', 'R7.15 tau as kg s'),
    ],
    'ch06_consciousness.tex': [
        ('proto-conscious} (integrated but below threshold)', 'R6.1 ceiling misread'),
        ('0.500 (proto-conscious)', 'R6.1 code comment'),
        ('section{Rigorous Derivation via Chern', 'R6.2 derivation heading'),
        ('rigorous mathematical proof} of this threshold', 'R6.2 proof promise'),
        ('This emerges from \\textit{four independent derivations}', 'R6.3 four-derivations claim'),
    ],
    'ch05_peixoto.tex': [
        (r'AND $\nabla \times \mathbf{v} = 0$', 'R5.1 false fixed-point premise'),
        ('Neither permits an emergence point', 'R5.1 broken conclusion'),
        ('prohibits the vortex structures', 'R5.1 unproved assertion'),
        ('Turbulence (requires 3D)', 'R5.2 turbulence claim'),
        ('begin{prop}[Optimal Consciousness Dimension]', 'R5.4 asserted proposition'),
        ('Too chaotic. Atoms unstable', 'R5.5 goldilocks bullet'),
    ],
    'ch04_timeless_field.tex': [
        ('is the projective limit:', 'R4.1 projective-limit definition'),
        ('defines a faithful trace.', 'R4.2 faithfulness in passing'),
        ('we get all dyadic rationals', 'R4.3 dyadic assertion'),
        ('projective limits preserve nuclearity', 'R4.4 nuclearity as fact'),
        (r'K_0(\mathcal{T}_\infty) = \varprojlim', 'R4.1 inverse-limit K-theory'),
    ],
    'ch03_resonance.tex': [
        (r'R_f(3/2, 1/2 + it) = 0 \quad \Leftrightarrow', 'R3.1 false RH equivalence'),
        ('begin{theorem}[Complexity Separation]', 'R3.3 asserted theorem'),
        ('This irreducible gap provides evidence', 'R3.3 asserted conclusion'),
        ('$-1, 1, -1, 1, 0, 1, -1, 1, -1', 'R3.4 impossible phase 0'),
        ('create a more complex spiral', 'R3.5 spiral claim'),
        ('Proof deferred to Chapter 7', 'R3.6 wrong xref'),
        ('Full proof in Chapter 8', 'R3.6 wrong xref'),
        (r'5/3 \approx 1.667', 'R3.2 wrong NS alpha'),
        (r'\pi/2 \approx 1.571', 'R3.2 wrong Hodge alpha'),
        ('FIGURE PLACEHOLDER', 'R3.5 placeholder'),
    ],
    'ch02_complex.tex': [
        (r'Let $s \in \C \setminus \Z$ and', 'R2.1 missing convergence hyp'),
        ('If $s \\in \\Z$, then', 'R2.2 wrong integer condition'),
        ('corresponds to $w \\mapsto w + 2\\pi i$', 'R2.3 wrong monodromy'),
        ('full binomial series in $(2\\pi i)$', 'R2.3 wrong jump'),
        (r'(\log w)^{s-1}', 'R2.4 power-not-product'),
        ('it is the mathematical reason why', 'R2.5 P!=NP overclaim'),
    ],
}
# material that must be preserved in the record
PRESERVED = {
    'ch20': [('we apply Fractal Resonance Mathematics to resolve', 'R20.1 original objective'),
             ("And we're going to prove it using consciousness", 'R20.1 original promise'),
             ('[RH Resolution]', 'R20.2 the withdrawn corollary'),
             ('Completion requires extending to the', 'R20.2 the withdrawing proof'),
             ('We have presented a resolution of the Riemann Hypothesis', 'R20.3 original lead'),
             ('mathlib_rh_implies_pf_rh', 'R20.3 the external bridge'),
             ('This correspondence is verified at 150-digit precision.', 'R20.1 the theorem claim, on record'),
             ('Complete rigorous proof with convergence analysis', 'R20.2 the overstated reference'),
             ('Verification status (2026-11-27)', 'R20.4 overlay block')],
    'ch21': [('But Theorem \\ref{thm:main-p-neq-np} proves P', 'R21.1 original proof line'),
             ('[Universal Coherence]', 'R21.2 the withdrawn environment'),
             ('No overlap: P and NP form distinct resonance clusters', 'R21.2 withdrawn finding'),
             ('10^{-43}', 'R21.3 the withdrawn p-value'),
             ('0.0054', 'R21.5 the withdrawn gap'),
             ('legacy_ClassP_eq_pair', 'R21.4 Lean evidence'),
             ('unitary_conjugation_incompatible_with_spectral_gap', 'R21.7 Lean evidence'),
             ('There is an empirically measured spectral gap', 'R21.2 the withdrawn gap lead'),
             ('validated across 143 computational problems', 'R21.2 the withdrawn validation'),
             ('Verification status (2026-11-27)', 'R21.8 overlay block')],
    'ch25': [('100\\% of tested Hodge classes have', 'R25.1 the withdrawn success rate'),
             ('0.6310', 'R25.1 the contradicting mean'),
             (r'\leq \frac{1}{1-0.95} = 20', 'R25.2 the withdrawn bound'),
             ('0.9612', 'R25.4 the withdrawn ch2 value'),
             ('they \\textit{must} crystallize into algebraic form', 'R25.3 the withdrawn closing'),
             ('hodgeAlgebraicRepresentation_is_constant', 'R25.5 Lean evidence'),
             ('Verification status (2026-11-27)', 'R25.5 overlay block')],
    'ch22': [('we resolve the third Millennium Problem by proving global', 'R22.1 original opener'),
             ('We will prove global existence by showing singularities', 'R22.1 original promise'),
             ('but vorticity remains bounded', 'R22.3 original sentence'),
             ('with\nfinite vorticity gradient', 'R22.3 original gradient mislabel'),
             ('Therefore, smooth solutions exist globally', 'R22.4 original conclusion'),
             ('We have resolved the Navier-Stokes existence and smoothness problem', 'R22.5 original summary'),
             ('The Navier-Stokes problem is not merely solved', 'R22.5 original flourish'),
             ('VorticityAPrioriBound', 'R22.2 the open slot, named'),
             ('clay_from_the_three_slots', 'R22.1 Lean evidence'),
             ('vortex_stretching_bounded_all_n', 'R22.7 Lean evidence'),
             ('steady_vorticity_transport_of_contDiff', 'R22.7 Lean evidence'),
             ('arXiv:2610.08144', 'R22.6 the disputed artifact'),
             ('count of settled external anchors is one', 'R22.6 the anchor count')],
    'ch23': [('420.43', 'R23.1 the figure, on record'),
             ('2.13198462', 'R23.1 the resonance zero, on record'),
             ('132.148', 'R23.1 the displayed arithmetic'),
             ('62.3', 'R23.1 the ceiling'),
             ('-1.3462', 'R23.1 the value at the quoted zero'),
             ('6.783', 'R23.1 what 420.43 would require'),
             ('686.37', 'R23.2 original glueball mass'),
             ('728.49', 'R23.2 original glueball mass'),
             ('440.21', 'R23.3 original tension value'),
             ('71.29', 'R23.3 the numerical mismatch'),
             ('This matches lattice QCD predictions for the lightest glueball', 'R23.2 original claim'),
             ('Hence, a unique probability measure', 'R23.4 original wording'),
             ('wilson_reflection_positivity_of_continuous', 'R23.5 Lean evidence'),
             ('IsInvInvariant SU2', 'R23.5 Haar evidence'),
             ('The first zero is stable to', 'R23.1 level3 claim, on record'),
             ('with string tension:', 'R23.3 tension lead-in, on record'),
             ('N_{max} > 10^6', 'R23.1 level3 truncation, on record')],
    'ch27': [('94.3', 'R27.1 the figure, on record'),
             ('333.1}{354.2}', 'R29.1 withdrawn substitution'),
             ('Adjusted improvement', 'R29.1 withdrawn box'),
             ('framework_chi2_lt_lambdaCDM', 'R29.1 the ordering, in the kernel'),
             ('printed_adjusted_not_a_penalised_value', 'R29.1 Lean evidence')],
    'ch32': [('1.19', 'R6.8 draft awake value'),
             ('Lempel', 'R6.8 the PCI bridge'),
             ('0.9027', 'R6.8 the asymptote')],
    'appH': [('Clinical EEG and fMRI datasets', 'RH.1 withdrawn source line'),
             ('Clinical States Validated', 'RH.1 withdrawn header'),
             ('use_simulated_data=True', 'RH.1 the branch that ran'),
             ('0.7984', 'RH.1 the actual result')],
    'ch01': [('most compact representation', 'R1.1 original'),
             ('casting out nines', 'R1.2 original remark'),
             ('Verification update (2026-08-05)', 'R1.3 block'),
             ('Verification status (2026-07-23)', 'R1.7 block'),
             ('dimH_cantorSet', 'R1.3 evidence')],
    'ch09': [('0.0539677287', 'R9.7 the certified gap, on record'),
             ('spectral_reading_refuted', 'R9.7 Lean evidence'),
             ('groundStateValue', 'R9.7 the definition'),
             ('7.87', 'R9.2 Phi_c at the first zero'),
             ('0.6187', 'R9.3 the numerical refutation'),
             ('15.93', 'R9.12 the real qubit count'),
             ('6{,}208', 'R9.11 the scaling-factor factor'),
             ('Manuscript, 2024', 'R9.15 the self-citations'),
             ('2026-08-06', 'R9.16 overlay block')],
    'ch08': [('10^{-120}', 'R8.4 the withdrawn step, on record'),
             ('picojoule', 'R8.7 original gloss'),
             ('Mexican hat', 'R8.11 original claim'),
             ('Gisin', 'R8.1 the signalling hazard, named'),
             ('void pending the', 'R4.11 the measure gap'),
             ('EXISTING MEASUREMENT', 'R8.9 overlay verdict'),
             ('Verification status (2026-07-23)', 'R8.14 overlay block'),
             ('Lean binding, added 2026-12-01', 'R8.14 Lean block')],
    'ch07': [('2Dk/(D+', 'R7.19 withdrawn peak law'),
             ('eleven', 'R7.20 withdrawn precision claim'),
             ('1.8680000000000003', 'R7.20 the measured peak'),
             ('0.0233812', 'R7.11 the back-solved value, on record'),
             ('0.0891219046', 'R7.3 the other gap value'),
             ('0.0539677287', 'R7.3 the certified gap value'),
             ('dirichletEtaExt', 'R7.11 Lean evidence'),
             ('legacy_ClassP_eq_pair', 'R7.5 Lean evidence'),
             ('counter_rotation_energy_pos', 'R7.10 Lean evidence'),
             ('T_infinity_rigidity', 'R7.7 Lean evidence'),
             ('0.713603', 'R7.9 BSC capacity'),
             ('0.9795918', 'R7.9 the model figure'),
             ('Eq.~(7.42)', 'R7.14 hardcoded reference'),
             ('Verification status (2026-07-23)', 'R7.17 overlay block')],
    'ch06': [('proto-conscious', 'R6.1 original wording'),
             ('0.499974', 'R6.1 200k-matrix check'),
             ('0.783665', 'R6.3 Gaussian miss'),
             ('ch2Matrix_le_half', 'R6.1 Lean evidence'),
             ('nonnegativity_must_be_hypothesised', 'R6.4 Lean evidence'),
             ('Verification status (2026-07-23)', 'R6.7 overlay block')],
    'ch05': [('AND $\\nabla \\times \\mathbf{v} = 0$', 'R5.1 original premise'),
             ('unique stable crystallization', 'R5.4 original proposition'),
             ('Too chaotic', 'R5.5 original bullet'),
             ('rotationPlanes_eq_self_iff', 'R5.6 Lean evidence')],
    'ch04': [('The Timeless Field is the projective', 'R4.1 original definition'),
             ('dyadic rationals base-3', 'R4.3 original wording'),
             ('inverse_limit_collapses_everywhere', 'R4.1 Lean evidence'),
             ('spacetimeEmergence_eq_forceUnification', 'R4.5 Lean evidence'),
             ('Verification status (2026-11-27)', 'R4.8 overlay block')],
    'ch03': [('R_f(3/2, 1/2 + it) = 0', 'R3.1 original theorem'),
             ('0.1687359842', 'R3.3 original value'),
             ('0.0701541759', 'R3.3 arithmetic error'),
             ('1.6370260616' if False else '0.822467033', 'R3.4 eta check'),
             ('1.6192817', 'R3.7 guard rail root'),
             ('Verification update (2026-08-06)', 'R3.8 overlay block')],
    'ch02': [('all powers $m^k$ appear', 'R2.1 original claim'),
             ('If $s \\in \\Z$, then', 'R2.2 original wording'),
             ('Scope of the series, 2026-10-03', 'R2.1 overlay block'),
             ('the monodromy is multiplicative', 'R2.3 overlay block'),
             ('1.6370260616', 'R2.4 numerical check'),
             ('6.9077552790', 'R2.4 wrong value')],
}


def envcount(t, kw):
    # erb|...| content is NOT parsed by LaTeX; strip it before counting,
    # or a record quoting egin{defn} verbatim reads as an open environment.
    t = re.sub(r'(?s)' + re.escape(BS) + r'verb\|.*?\|', '', t)
    out = Counter()
    for part in t.split(BS + kw + '{')[1:]:
        n = part.split('}')[0].strip()
        if n and all(c.isalpha() or c == '*' for c in n):
            out[n] += 1
    return out


def strip_literals(t):
    """Remove what is not a delimiter: \\verb content and escaped \\$ \\{ \\}.

    ch09 carries "a \\$1 million Millennium Prize" in the published original;
    counting that dollar made the gate report ODD math mode on a balanced file.
    """
    # FIXED 2026-12-17: was r'\\\\verb(.)(.*?)\\1' -- that matches a literal
    # DOUBLE backslash and uses a literal `\1` instead of a backreference, so
    # the stripper never fired and the brace/$ counts it feeds were wrong.
    t = re.sub(r'\\verb(.)(.*?)\1', '', t, flags=re.S)
    # ADDED 2026-12-18: verbatim BLOCKS too. A record entry quotes a withdrawn
    # theorem header by reproducing it inside \begin{verbatim}, which LaTeX
    # never reads as an environment -- ch12's part alone holds five such `thm`
    # headers, ch20 a `corollary`, ch21 a `remark` and a `theorem`. Counting
    # them made the gate report the record unbalanced while the book compiles
    # fine, which is the harness failing to see its own subject. Removing the
    # whole block keeps the begin/end pair matched.
    t = re.sub(r'\\begin\{(verbatim|Verbatim|lstlisting|alltt)\}'
               r'.*?\\end\{\1\}', '', t, flags=re.S)
    for esc in ('$', '{', '}', '%', '&', '#', '_'):
        t = t.replace(BS + esc, '')
    return t


def balance(path, label):
    t = io.open(path, encoding='utf-8').read()
    # count on a copy with non-delimiters removed; RETURN the original, because
    # the defect and preserved checks downstream need the real text.
    c = strip_literals(t)
    b, e = envcount(c, 'begin'), envcount(c, 'end')
    bad = [(k, b[k], e[k]) for k in sorted(set(b) | set(e)) if b[k] != e[k]]
    ok = (not bad) and c.count('{') == c.count('}') and c.count('$') % 2 == 0
    print('  %-26s %s  env %d/%d  braces %s  $ %s'
          % (label, 'OK  ' if ok else 'FAIL',
             sum(b.values()), sum(e.values()),
             'ok' if c.count('{') == c.count('}') else 'MISMATCH',
             'even' if c.count('$') % 2 == 0 else 'ODD'))
    if bad: print('        unbalanced: %s' % bad)
    return t, ok


fail = 0
print('=== LaTeX structure ===')
rectxt, ok = balance(REC, 'revision_record.tex'); fail += 0 if ok else 1
chtxt = {}
for ch in sorted(DEFECTS):
    chtxt[ch], ok = balance(os.path.join(R, 'chapters', ch), ch); fail += 0 if ok else 1

print()
print('=== markers resolve to record entries ===')
entries = set(re.findall(r'subsection\*\{(R[0-9.]+)', rectxt))
for ch, t in chtxt.items():
    marks = sorted(set(re.findall(re.escape(BS) + r'revmark\{(R[0-9.]+)\}', t)))
    miss = [m for m in marks if m not in entries]
    print('  %-26s %2d markers  %s' % (ch, len(marks),
          'all resolve' if not miss else 'MISSING ENTRIES: %s' % miss))
    if miss: fail += 1

print()
print('=== defects gone from chapter text ===')
for ch, items in DEFECTS.items():
    for pat, what in items:
        n = chtxt[ch].count(pat)
        if n: fail += 1
        print('  %-30s %-28s %s' % (ch.replace('.tex', ''), what,
              'GONE' if not n else 'STILL PRESENT x%d' % n))

print()
print('=== withdrawn material preserved in record ===')
recn = rectxt.replace(BS + '_', '_').replace(BS + '#', '#')
for ch, items in PRESERVED.items():
    for pat, what in items:
        here = pat in recn
        if not here: fail += 1
        print('  %-8s %-34s %s' % (ch, what, 'present' if here else '*** MISSING ***'))

print()
print('=== unrevised chapters still pristine ===')


def _carries_apparatus(fn):
    """A chapter that differs from the published bytes is legitimate only if it
    carries the revision apparatus: a record part of its own, and at least one
    marker pointing into that part. An edit with neither is still DRIFT, which
    is what this check is for. Before 2026-12-18 the only way to be legitimate
    was a hand-written DEFECTS entry, so the moment a chapter was revised in
    parallel the gate called it drift and failed."""
    m = re.match(r'^ch(\d+)_', fn)
    if not m:
        return False
    nn = int(m.group(1))
    part = os.path.join(R, 'backmatter', 'record', 'ch%02d.tex' % nn)
    if not os.path.exists(part):
        return False
    try:
        txt = io.open(os.path.join(R, 'chapters', fn), encoding='utf-8').read()
    except OSError:
        return False
    return ('\\revmark{R%d.' % nn) in txt


revised, pristine, drift = [], 0, []
for f in sorted(os.listdir(os.path.join(R, 'chapters'))):
    if not f.endswith('.tex'):
        continue
    a = os.path.join(A, 'chapters', f)
    if not os.path.exists(a):
        continue
    same = io.open(os.path.join(R, 'chapters', f), 'rb').read() == io.open(a, 'rb').read()
    if same:
        pristine += 1
    elif f in DEFECTS or _carries_apparatus(f):
        revised.append(f)
    else:
        drift.append(f)
print('  pristine %d   revised %s   UNEXPECTED DRIFT %s'
      % (pristine, [x.replace('.tex', '') for x in revised], drift or 'none'))
if drift: fail += 1

print()
# WIDENED 2026-12-18: this scan was doubly narrow -- `chapters/` only, and
# within it only chapters carrying a .orig-20261213 baseline. A \revmark{} in
# frontmatter/, backmatter/ or appendices/ was therefore invisible and a
# correctly-marked entry reported NO MARKER IN TEXT (R23.6, whose only sites are
# notation.tex and glossary.tex); a marker in an unrevised chapter was invisible
# too. Only the MARKER scan widens; the defect / preserved / pristine checks
# above still run over chapters/ exactly as before.
_book_tex = []
for _sub in ('chapters', 'frontmatter', 'backmatter', 'appendices'):
    _d = os.path.join(R, _sub)
    if not os.path.isdir(_d):
        continue
    for _f in sorted(os.listdir(_d)):
        if not _f.endswith('.tex') or '.orig-' in _f or '.pre-' in _f:
            continue
        try:
            _book_tex.append(io.open(os.path.join(_d, _f), encoding='utf-8').read())
        except OSError:
            pass
print('  marker scan covers %d .tex files across the whole book' % len(_book_tex))
fail += coverage(io.open(REC, encoding='utf-8').read(), _book_tex)

print()
print('GATE: %s' % ('PASS' if not fail else 'FAIL (%d)' % fail))
sys.exit(1 if fail else 0)
