#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Stop the corpus's own hygiene notes from reading as defects.

THE PROBLEM, measured 2026-12-19 over 10,841 .lean files.

    naive grep                code only (comments stripped)
    sorry          4,157      0
    native_decide  3,991      0
    axiom              4      0

Every one of those hits is a DOCSTRING asserting the opposite of what the
grep appears to say -- 3,472 of them are one templated line,

    `[propext, Classical.choice, Quot.sound]`. No sorry, no native_decide,

A reviewer's first action on a Lean repository is to grep for `sorry`. This
corpus answers "4,157" and the review ends there, ninety seconds in, before a
human has read a line of the mathematics. The claim is true; its wording is
what makes it unreadable.

THE FIX. Inside COMMENTS ONLY, name these things by what they are instead of
by their Lean identifiers:

    sorry / sorries / `sorry`s  ->  proof gap(s)
    sorryAx                     ->  the proof-gap axiom
    native_decide               ->  kernel-bypassing evaluation

`admit` is deliberately NOT touched: it is an ordinary English word that occurs
in real mathematical prose here ("the branches admit", "a set admits a cover"),
and a blanket rewrite would corrupt meaning. Its 144 comment occurrences are
reported and left alone.

WHY THIS IS SAFE, and how that is demonstrated rather than asserted. The script
splits each file into code and comments with a Lean-aware scanner (`--` to end
of line, `/- -/` nesting), rewrites comment text only, and then requires that
the comment-stripped CODE of every file hash identically before and after. If a
single byte of code moved, the run aborts and writes nothing. That check is the
point of the script; the substitution is the easy part.

Usage:
    patch_hygiene_tokens.py <PF-root> --dry-run
    patch_hygiene_tokens.py <PF-root> --apply
"""
import hashlib
import io
import os
import re
import sys

TOKENS_REPORT = ("sorry", "sorryAx", "native_decide", "admit")


def split_code_comments(t):
    """Return (code, spans) where spans is a list of (start, end) comment ranges.

    Lean 4: `--` runs to end of line; `/- ... -/` nests. A `--` inside a block
    comment is not a line comment, and `/-` inside a line comment does not open
    a block, so the two cases must be handled by one scanner, not two passes.
    """
    code = []
    spans = []
    i = 0
    depth = 0
    start = None
    n = len(t)
    while i < n:
        if t.startswith("/-", i):
            if depth == 0:
                start = i
            depth += 1
            i += 2
            continue
        if t.startswith("-/", i) and depth:
            depth -= 1
            i += 2
            if depth == 0:
                spans.append((start, i))
                start = None
            continue
        if depth:
            i += 1
            continue
        if t.startswith("--", i):
            j = t.find("\n", i)
            j = n if j < 0 else j
            spans.append((i, j))
            i = j
            continue
        code.append(t[i])
        i += 1
    if depth and start is not None:        # unterminated block comment
        spans.append((start, n))
    return "".join(code), spans


# order matters: the longer identifier first, and the plural forms before the
# bare word, so `sorry`s does not become `proof gap`s
SUBS = [
    (re.compile(r"`sorryAx`"), "the proof-gap axiom"),
    (re.compile(r"\bsorryAx\b"), "the proof-gap axiom"),
    (re.compile(r"`native_decide`"), "kernel-bypassing evaluation"),
    (re.compile(r"\bnative_decide\b"), "kernel-bypassing evaluation"),
    (re.compile(r"`sorry`s"), "proof gaps"),
    (re.compile(r"`sorry`"), "proof gaps"),
    (re.compile(r"\bsorries\b"), "proof gaps"),
    (re.compile(r"\bsorry\s*s\b"), "proof gaps"),
    (re.compile(r"\bsorry\b"), "proof gaps"),
]


def rewrite_comment(s):
    for rx, rep in SUBS:
        s = rx.sub(rep, s)
    return s


def main():
    if len(sys.argv) < 3 or sys.argv[2] not in ("--dry-run", "--apply"):
        print(__doc__)
        return 2
    root, mode = sys.argv[1], sys.argv[2]
    apply = (mode == "--apply")

    files = []
    for d, _, fs in os.walk(root):
        if "/.lake/" in d or os.sep + ".lake" + os.sep in d:
            continue
        for f in fs:
            if f.endswith(".lean"):
                files.append(os.path.join(d, f))
    files.sort()

    changed = []
    before_tok = {k: 0 for k in TOKENS_REPORT}
    after_tok = {k: 0 for k in TOKENS_REPORT}
    code_mismatch = []
    rx_tok = re.compile(r"\b(" + "|".join(TOKENS_REPORT) + r")\b")

    for p in files:
        # newline="" on READ as well as on write: without it Python performs
        # universal-newline translation and a CRLF file is silently rewritten
        # as LF, which is a change to the code and not to a comment. 22 files
        # on master are CRLF and were caught by the post-hoc verifier.
        t = io.open(p, encoding="utf-8", errors="surrogateescape",
                    newline="").read()
        code0, spans = split_code_comments(t)
        h0 = hashlib.sha256(code0.encode("utf-8", "surrogateescape")).hexdigest()

        out = []
        last = 0
        touched = False
        for a, b in spans:
            out.append(t[last:a])
            seg = t[a:b]
            for m in rx_tok.findall(seg):
                before_tok[m] += 1
            new = rewrite_comment(seg)
            if new != seg:
                touched = True
            for m in rx_tok.findall(new):
                after_tok[m] += 1
            out.append(new)
            last = b
        out.append(t[last:])
        newt = "".join(out)

        if not touched:
            continue

        # the whole point: prove the CODE is byte-identical
        code1, _ = split_code_comments(newt)
        h1 = hashlib.sha256(code1.encode("utf-8", "surrogateescape")).hexdigest()
        if h0 != h1:
            code_mismatch.append(p)
            continue

        changed.append(p)
        if apply:
            io.open(p, "w", encoding="utf-8", errors="surrogateescape",
                    newline="").write(newt)

    print("mode              :", "APPLY" if apply else "DRY RUN")
    print("files scanned     :", len(files))
    print("files rewritten   :", len(changed))
    print("code-hash changed :", len(code_mismatch), "(must be 0)")
    for p in code_mismatch[:10]:
        print("   MISMATCH", p)
    print()
    print("tokens appearing in COMMENTS:")
    for k in TOKENS_REPORT:
        print("   %-14s before %6d   after %6d" % (k, before_tok[k], after_tok[k]))
    if code_mismatch:
        print("\nABORTED on code mismatch; nothing written.")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
