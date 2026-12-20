#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Prove, after the fact, that a working tree differs from a git ref in
COMMENTS ONLY.

Run inside a git worktree. For every file that git reports as modified, the
comment-stripped code of the working copy is compared against the
comment-stripped code of the same path at <ref>. Any file whose code differs is
listed; the exit status is non-zero if there is even one.

This is the independent check: it does not trust the patch script's own report,
it re-derives the result from git.

Usage:
    verify_comments_only.py <ref> [pathspec]
"""
import subprocess
import sys


def strip_comments(t):
    out = []
    i = 0
    depth = 0
    n = len(t)
    while i < n:
        if t.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if t.startswith("-/", i) and depth:
            depth -= 1
            i += 2
            continue
        if depth:
            i += 1
            continue
        if t.startswith("--", i):
            j = t.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(t[i])
        i += 1
    return "".join(out)


def main():
    ref = sys.argv[1] if len(sys.argv) > 1 else "HEAD"
    pathspec = sys.argv[2] if len(sys.argv) > 2 else "."
    mod = subprocess.run(["git", "diff", "--name-only", ref, "--", pathspec],
                         capture_output=True, text=True).stdout.split("\n")
    mod = [m for m in mod if m.strip().endswith(".lean")]

    differ = []
    checked = 0
    for p in mod:
        old = subprocess.run(["git", "show", "%s:%s" % (ref, p)],
                             capture_output=True).stdout.decode("utf-8", "replace")
        try:
            # newline="" is essential: `git show` is decoded raw and keeps
            # CRLF, so reading the working copy with newline translation on
            # compares CRLF against LF and reports every CRLF file as a code
            # difference. That false positive cost a full re-run.
            new = open(p, encoding="utf-8", errors="replace",
                       newline="").read()
        except FileNotFoundError:
            differ.append((p, "deleted"))
            continue
        checked += 1
        if strip_comments(old) != strip_comments(new):
            differ.append((p, "CODE DIFFERS"))

    print("ref compared against : %s" % ref)
    print(".lean files modified : %d" % len(mod))
    print("files checked        : %d" % checked)
    print("files whose CODE differs : %d   (must be 0)" % len(differ))
    for p, why in differ[:20]:
        print("   %-12s %s" % (why, p))
    if differ:
        print("\nNOT comments-only.")
        return 1
    print("\nPROVEN: every modified .lean file differs from %s in comments only."
          % ref)
    return 0


if __name__ == "__main__":
    sys.exit(main())
