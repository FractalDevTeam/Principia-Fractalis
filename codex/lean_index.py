#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Shared Lean source index for the citation instruments.

Extracted 2026-12-09 after the per-chapter gate and the citation triage were
found to disagree with the corpus about where its own central theorem lives.

TWO DEFECTS THIS MODULE EXISTS TO FIX, both of which made a declaration
resolve under the WRONG name (or under no qualified name at all):

1. `end` popped the NAMESPACE stack even when it closed a `section`.
   `PF/SubstrateRigidity.lean` opens `namespace PrincipiaTractalis` (98),
   `namespace SubstrateRigidity` (99), then uses named sections --
   `section C3_CompletionUniversalProperty` (556) / `end` (948) and
   `section C4_Elliott` (957) / `end` (1520). The old scanner never pushed a
   frame for `section`, so those two `end` lines popped the two real
   namespaces. Every declaration after line 948 was indexed at the TOP level,
   including `T_infinity_rigidity` (1541) -- the central theorem. The book
   cites it correctly as
   `PrincipiaTractalis.SubstrateRigidity.T_infinity_rigidity` and the gate
   reported that citation UNRESOLVED.

2. Comments were scanned as code. Lean block comments NEST, and this corpus
   writes long prose docstrings that contain the words `end`, `namespace` and
   `theorem`. Comment spans are now blanked (newlines preserved, so every
   line number and the vacuity slice still line up).

The namespace path is now the join of the `ns` frames only; `section`,
`namespace`-less `end`, and mismatched `end` names are all handled.
"""
import io, os, re, collections

DECL = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|instance|opaque|axiom|class)\s+'
    r'([A-Za-z_α-ω][A-Za-z0-9_.\'₀-₉α-ω!?]*)')
NS = re.compile(r'^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.\']*)')
SEC = re.compile(r'^\s*section\b[ \t]*([A-Za-z_][A-Za-z0-9_.\']*)?')
ENDANY = re.compile(r'^\s*end\b[ \t]*([A-Za-z_][A-Za-z0-9_.\']*)?[ \t]*$')
# v3, 2026-12-09: a structure field may be UPPERCASE. The encoding
# structures carry type-valued fields -- `SmoothThreeManifold : Type`
# (PF/Referee/StandardPoincareStatement.lean:44), `GaugeGroup`,
# `EllipticCurve`, `Velocity`, `SmoothProjectiveComplexVariety` -- and a
# lowercase-only matcher could not see one of them, so every
# `Encoding.Field` citation in ch34A and appI read UNRESOLVED.
FIELD = re.compile(r'^\s{2,}([A-Za-z_][A-Za-z0-9_\'₀-₉]*)\s*:(?!=)')
CTOR = re.compile(r'^\s*\|\s*([A-Za-z_][A-Za-z0-9_\']*)')


def strip_comments(txt):
    """Blank Lean comments, preserving every newline so line numbers hold.

    Handles NESTED block comments (`/- ... /- ... -/ ... -/`), docstring
    comments (`/-- ... -/`) and `--` line comments. String literals are not
    modelled; a `--` inside a string is rare in this corpus and blanking it
    cannot invent a declaration, only hide one that is already inert.
    """
    out = []
    i, n, depth = 0, len(txt), 0
    while i < n:
        if txt.startswith('/-', i):
            depth += 1
            out.append('  ')
            i += 2
            continue
        if txt.startswith('-/', i):
            if depth:
                depth -= 1
            out.append('  ')
            i += 2
            continue
        ch = txt[i]
        if depth:
            out.append('\n' if ch == '\n' else ' ')
            i += 1
            continue
        if txt.startswith('--', i):
            j = txt.find('\n', i)
            if j < 0:
                out.append(' ' * (n - i))
                break
            out.append(' ' * (j - i))
            i = j
            continue
        out.append(ch)
        i += 1
    return ''.join(out)


def scan(rootdir, subdir, want_vac):
    """Index a Lean tree.

    Returns (names, namespaces, modules) with the same shapes the callers
    used before: names[k] = {'mods': set(), 'vac': bool}.
    """
    names = collections.defaultdict(lambda: {'mods': set(), 'vac': False})
    nss, mods = set(), set()
    base = os.path.join(rootdir, subdir) if subdir else rootdir
    if not os.path.isdir(base):
        return names, nss, mods
    for root, dirs, files in os.walk(base):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
        for d in dirs:
            rel = os.path.relpath(os.path.join(root, d), base).replace(os.sep, '.')
            mods.add(d)
            mods.add(rel)
            if subdir:
                mods.add(subdir + '.' + rel)
        for fn in files:
            if not fn.endswith('.lean'):
                continue
            p = os.path.join(root, fn)
            modpath = os.path.relpath(p, base)[:-5]
            dotted = modpath.replace(os.sep, '.')
            mods.add(dotted)
            mods.add(os.path.basename(modpath))
            mods.add(os.path.basename(modpath) + '.lean')
            if subdir:
                mods.add(subdir + '.' + dotted)
            try:
                raw = io.open(p, encoding='utf-8', errors='replace').read()
            except Exception:
                continue
            lines = strip_comments(raw).split('\n')
            frames = []          # [(kind, name)] kind in {'ns','sec'}
            stack = []           # namespace components only
            owner = [None]
            for i, ln in enumerate(lines):
                m = NS.match(ln)
                if m:
                    # v2, 2026-12-09: a namespace line may carry a DOTTED path
                    # (`namespace PrincipiaTractalis.TuringEncoding`). Held as
                    # one stack entry, the intermediate suffix
                    # `TuringEncoding.ClassP` -- the form ch21 and appJ cite --
                    # was never generated. Split it into components.
                    frames.append(('ns', m.group(1)))
                    for comp in m.group(1).split('.'):
                        stack.append(comp)
                    nss.add(m.group(1))
                    for k in range(len(stack)):
                        nss.add('.'.join(stack[k:]))
                    nss.add('.'.join(stack))
                    if subdir:
                        nss.add(subdir + '.' + '.'.join(stack))
                    continue
                if SEC.match(ln) and not DECL.match(ln):
                    frames.append(('sec', (SEC.match(ln).group(1) or '')))
                    continue
                m = ENDANY.match(ln)
                if m:
                    nm = m.group(1)
                    if frames:
                        # pop to the named frame when the name is given and
                        # matches one below the top (tolerates a construct the
                        # regexes above do not model); otherwise pop the top.
                        idx = len(frames) - 1
                        if nm:
                            for k in range(len(frames) - 1, -1, -1):
                                if frames[k][1] == nm:
                                    idx = k
                                    break
                        popped = frames[idx:]
                        del frames[idx:]
                        for kind, pname in popped:
                            if kind == 'ns':
                                for _ in (pname.split('.') if pname else ['']):
                                    if stack:
                                        stack.pop()
                    continue
                mf = FIELD.match(ln)
                if mf and owner[0]:
                    for key in (mf.group(1), owner[0] + '.' + mf.group(1)):
                        names[key]['mods'].add(modpath)
                mc = CTOR.match(ln)
                if mc and owner[0]:
                    for key in (mc.group(1), owner[0] + '.' + mc.group(1)):
                        names[key]['mods'].add(modpath)
                m = DECL.match(ln)
                if not m:
                    continue
                kind, nm = m.group(1), m.group(2)
                # v2: mathlib declares into the root namespace with an
                # explicit `_root_.` prefix (`theorem
                # _root_.DifferentiableOn.analyticOnNhd`,
                # `lemma _root_.riemannZeta_ne_zero_of_one_le_re`). Kept
                # verbatim, the name the book cites never appeared.
                if nm.startswith('_root_.'):
                    nm = nm[len('_root_.'):]
                    stack_here = []
                else:
                    stack_here = stack
                owner[0] = nm if kind in ('structure', 'inductive', 'class') else None
                vac = False
                if want_vac:
                    j = i + 1
                    while j < len(lines) and j < i + 8:
                        if DECL.match(lines[j]) or ENDANY.match(lines[j]):
                            break
                        j += 1
                    slice_ = ' '.join(lines[i:j])
                    if kind == 'abbrev' and re.search(r':=\s*[A-Za-z_]', ln):
                        vac = False
                    else:
                        vac = bool(
                            re.search(r':\s*Prop\s*:=\s*True\s*$', slice_) or
                            re.search(r':\s*True\s*:=', slice_) or
                            re.search(r':=\s*True\s*$', ln.rstrip()))
                # v2: a declaration name may itself be dotted
                # (`theorem Foo.bar_baz`); index every dotted suffix of the
                # FULL path, not just of the namespace stack.
                parts = (stack_here + nm.split('.')) if stack_here else nm.split('.')
                keys = {nm}
                for s_ in range(len(parts)):
                    keys.add('.'.join(parts[s_:]))
                if subdir:
                    keys.add(subdir + '.' + '.'.join(parts))
                # module-path-qualified form: the book cites `Module.decl`
                # where `Module` is the FILE, not a namespace.
                keys.add(os.path.basename(modpath) + '.' + nm)
                keys.add(dotted + '.' + nm)
                if subdir:
                    keys.add(subdir + '.' + dotted + '.' + nm)
                for key in keys:
                    e = names[key]
                    e['mods'].add(modpath)
                    if vac:
                        e['vac'] = True
    return names, nss, mods
