#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Claim-strength check, v2 -- aimed at the defect that actually occurred.

v1 flagged any theorem containing a forall or an arrow as "conditional" and
complained when prose called it proven. That is too blunt to be useful:
`∀ φ, IsTracialState φ → φ = UHF_trace` IS a proved theorem, and describing it
as proven is correct. The control "passed" only by raising noise.

The real ch34A defect was narrower and is exactly detectable:

    theorem PrincipiaFractalisSubstrateTheorem :
        PFSubstrateAntecedents → PFSubstrateConsequences := by
      intro _h_antecedents        -- antecedent DISCARDED

An implication whose proof never uses its hypothesis carries no information
from that hypothesis -- and the prose said the antecedents DETERMINE the
consequences. So the signal is: implication + hypothesis introduced under an
underscore name (Lean's own convention for "deliberately unused") + prose
treating the hypothesis as load-bearing.

THREE SIGNALS

 DISCARDED-HYP   theorem is `A → B`; the proof opens with `intro _x` /
                 `fun _x =>` / `fun _ =>`, i.e. the antecedent is thrown
                 away; and the prose uses determination language
                 (determine/force/require/because/follows from/by virtue of).
                 This is the ch34A class.

 DEF-AS-THM      the citation is a `def`/`abbrev` -- a definition proves
                 nothing -- but the prose calls it a theorem/proof/result.

 INSTANCE-vs-ALL the declaration names one instance (E37a1, T15, N30) while
                 the prose quantifies universally.

Hedge-suppressed throughout: a sentence that already says conditional,
placeholder, scope, marker, not a proof, attempt, sketch, etc. is not flagged.

CONTROL: must flag PrincipiaFractalisSubstrateTheorem in ch34A at
713299823^ -- the known defect, by name. Anything less and the checker is not
measuring what it claims, and the run is void.
"""
import io, os, re, subprocess, sys, collections

W = "/home/xluxx/pf-legion-20261120/PF_Lean4_Code"
R = "/home/xluxx/pf-push-20261120"
BOOK = R + "/Principia_Fractalis_master_folder"
CONTROL_REV = "713299823^"
CONTROL_FILE = ("Principia_Fractalis_master_folder/chapters/"
                "ch34A_substrate_theorem.tex")
CONTROL_NAME = "PrincipiaFractalisSubstrateTheorem"

DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:private |protected |noncomputable |partial |unsafe )*"
    r"(theorem|lemma|def|abbrev|structure|instance|opaque|axiom|class)[ \t]+"
    r"([A-Za-z_\u03b1-\u03c9][A-Za-z0-9_'.\u2080-\u2089\u03b1-\u03c9]*)", re.M)
NSRE = re.compile(r"^[ \t]*namespace[ \t]+([A-Za-z_][A-Za-z0-9_.']*)", re.M)
ENDRE = re.compile(r"^[ \t]*end[ \t]+([A-Za-z_][A-Za-z0-9_.']*)", re.M)
TOKENCMD = re.compile(r"\\(?:texttt|lstinline|lean|leanname)\s*\{")
BREAK = re.compile(r"\\(?:allowbreak|-|/|discretionary)(?:\{\})?")

# the proof throws the hypothesis away
DISCARD = re.compile(r"\bintro\s+_[A-Za-z0-9_]*|\bfun\s+_[A-Za-z0-9_]*\s*(?:=>|\u21a6)"
                     r"|\u03bb\s*_[A-Za-z0-9_]*\s*(?:=>|,)")
# prose treats the hypothesis as load-bearing
DETERMINE = re.compile(
    r"\b(determines?|determined|determining|forces?|forced|forcing|"
    r"requires?|required|implies|entails?|because|follows from|"
    r"by virtue of|on the strength of|guarantees?|ensures?|"
    r"therefore|hence|thus|so that|yields?)\b", re.I)
HEDGE = re.compile(
    r"\b(conditional\w*|placeholder|scope|marker|retired|gravestone\w*|"
    r"vacuous|inert|sketch|attempt|open|unproved|unproven|discard\w*|"
    r"not (?:a |an |the )?(?:proof|discharge|claim|theorem)|does not|"
    r"cannot|no information|carries no|hypothes\w+ is|assumption is|"
    r"is not used|unused|honest scope|audit|disclos\w+|defect|corrected)\b",
    re.I)
UNIVERSAL = re.compile(r"\b(every|all|any|arbitrary|each)\b", re.I)
INSTANCE = re.compile(r"(E?\d{2,}[a-z]\d|T\d{2}\b|N\d{2}\b|\b\d{4}[a-z]\d\b)")


def strip_comments(t):
    out, i, n, depth = [], 0, len(t), 0
    while i < n:
        if depth == 0 and t.startswith("--", i):
            j = t.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        elif t.startswith("/-", i):
            depth += 1; out.append("  "); i += 2
        elif depth and t.startswith("-/", i):
            depth -= 1; out.append("  "); i += 2
        elif depth:
            out.append("\n" if t[i] == "\n" else " "); i += 1
        else:
            out.append(t[i]); i += 1
    return "".join(out)


print("indexing PF declarations ...", file=sys.stderr)
info = {}
for dp, dn, fns in os.walk(os.path.join(W, "PF")):
    if ".lake" in dp:
        continue
    for f in sorted(fns):
        if not f.endswith(".lean") or ".before-" in f or ".bak" in f:
            continue
        p = os.path.join(dp, f)
        t = strip_comments(io.open(p, encoding="utf-8",
                                   errors="replace").read())
        lines = t.split("\n")
        stack = []
        for i, ln in enumerate(lines):
            m = NSRE.match(ln)
            if m:
                stack.append(m.group(1)); continue
            if ENDRE.match(ln):
                if stack:
                    stack.pop()
                continue
            m = DECL.match(ln)
            if not m:
                continue
            kind, nm = m.group(1), m.group(2)
            j = i + 1
            while j < len(lines) and j < i + 30:
                if DECL.match(lines[j]) or ENDRE.match(lines[j]):
                    break
                j += 1
            body = "\n".join(lines[i:j])
            k = body.find(":=")
            stmt = body[:k] if k > 0 else body
            proof = body[k:] if k > 0 else ""
            impl = ("\u2192" in stmt) or ("->" in stmt)
            rec = dict(kind=kind, impl=impl,
                       discard=bool(DISCARD.search(proof)),
                       stmt=" ".join(stmt.split())[:260],
                       proof=" ".join(proof.split())[:160],
                       mod=os.path.relpath(p, W))
            for key in {nm, ".".join(stack + [nm]) if stack else nm}:
                prev = info.get(key)
                if prev is None or (rec["discard"] and not prev["discard"]):
                    info[key] = rec
print("  %d declaration keys" % len(info), file=sys.stderr)


def tokens_with_pos(txt):
    out = []
    for m in TOKENCMD.finditer(txt):
        i, depth = m.end(), 1
        while i < len(txt) and depth:
            if txt[i] == "{":
                depth += 1
            elif txt[i] == "}":
                depth -= 1
                if not depth:
                    break
            i += 1
        t = BREAK.sub("", txt[m.end():i]).replace("{}", "")
        t = t.replace("\\_", "_").replace("\\", "").strip()
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.'\u2080-\u2089]*", t or ""):
            out.append((t, m.start()))
    return out


def window(txt, pos, back=420, fwd=420):
    a, b = max(0, pos - back), min(len(txt), pos + fwd)
    s = re.sub(r"\\(?:texttt|emph|textbf|textit|lstinline|item)\s*", "",
               txt[a:b])
    s = re.sub(r"[{}$\\]", " ", s)
    return " ".join(s.split())


def scan(name, txt):
    out = []
    for tok, pos in tokens_with_pos(txt):
        rec = info.get(tok)
        if rec is None:
            continue
        w = window(txt, pos)
        if len(w) < 40 or HEDGE.search(w):
            continue
        if rec["impl"] and rec["discard"] and DETERMINE.search(w):
            out.append(("DISCARDED-HYP", name, tok, rec, w))
        elif rec["kind"] in ("def", "abbrev") and \
                re.search(r"\b(theorem|proves|proved|proof|result)\b", w, re.I):
            out.append(("DEF-AS-THM", name, tok, rec, w))
        elif INSTANCE.search(tok) and UNIVERSAL.search(w):
            out.append(("INSTANCE-vs-ALL", name, tok, rec, w))
    return out


def show(fl, limit=None):
    for kind, nm, tok, rec, w in (fl[:limit] if limit else fl):
        print()
        print("[%s]  %s" % (kind, nm))
        print("  cited : %s   (%s, %s)" % (tok, rec["kind"], rec["mod"]))
        print("  stmt  : %s" % rec["stmt"][:200])
        if rec["proof"]:
            print("  proof : %s" % rec["proof"][:110])
        print("  prose : %s" % w[:330])


if "--control" in sys.argv:
    txt = subprocess.run(["git", "show", CONTROL_REV + ":" + CONTROL_FILE],
                         cwd=R, capture_output=True, text=True).stdout
    print("CONTROL: ch34A at %s (%d bytes)" % (CONTROL_REV, len(txt)))
    rec = info.get(CONTROL_NAME)
    print("  %s indexed: %s" % (CONTROL_NAME, rec is not None))
    if rec:
        print("    implication : %s" % rec["impl"])
        print("    discards hyp: %s" % rec["discard"])
        print("    proof       : %s" % rec["proof"][:120])
    fl = scan("ch34A@pre-fix", txt)
    named = [f for f in fl if f[2] == CONTROL_NAME]
    print("  flags: %d total, %d naming %s" % (len(fl), len(named), CONTROL_NAME))
    show(named or fl, 3)
    if not named:
        print()
        print("*** CONTROL FAILED: the known defect is not flagged. VOID.")
        sys.exit(1)
    print()
    print("CONTROL PASSED: the known ch34A defect is flagged by name.")
    sys.exit(0)

flags, nfile = [], 0
for sub in ("chapters", "appendices", "backmatter", "frontmatter"):
    d = os.path.join(BOOK, sub)
    if not os.path.isdir(d):
        continue
    for fn in sorted(os.listdir(d)):
        if not fn.endswith(".tex") or ".before-" in fn or ".bak" in fn:
            continue
        nfile += 1
        flags += scan(fn, io.open(os.path.join(d, fn), encoding="utf-8",
                                  errors="replace").read())

print("files scanned : %d" % nfile)
print("flags raised  : %d" % len(flags))
for k, v in collections.Counter(f[0] for f in flags).most_common():
    print("   %-18s %d" % (k, v))
print()
print("=" * 76)
print("REVIEW QUEUE -- Lean statement, its proof opening, and the prose.")
print("=" * 76)
show(flags)
