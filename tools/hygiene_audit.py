#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Count incomplete-proof and kernel-bypass markers in Lean source, honestly.

A bare `grep -rn sorry` over a Lean repository counts docstrings as well as
code, and a corpus that documents its own hygiene will therefore appear to be
full of exactly the thing it is asserting the absence of. This tool strips
comments first, with a Lean-aware scanner (`--` to end of line, `/- -/`
nesting), and reports both numbers so the difference is visible rather than
hidden.

Usage:
    hygiene_audit.py <root>            # default root: PF_Lean4_Code/PF
"""
import os
import re
import sys

MARKERS = ("sorry", "sorryAx", "admit", "native_decide")


def strip_comments(t):
    """Return the code with every Lean comment removed."""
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
    root = sys.argv[1] if len(sys.argv) > 1 else "PF_Lean4_Code/PF"
    if not os.path.isdir(root):
        print("no such directory: %s" % root)
        return 2

    rx = {m: re.compile(r"\b%s\b" % m) for m in MARKERS}
    rx["axiom declarations"] = re.compile(r"(?m)^\s*axiom\s+")
    rx["Prop := True"] = re.compile(r":\s*Prop\s*:=\s*True\b")

    raw = {k: 0 for k in rx}
    code = {k: 0 for k in rx}
    code_files = {k: set() for k in rx}
    n = 0

    for d, _, fs in os.walk(root):
        if "/.lake/" in d or os.sep + ".lake" + os.sep in d:
            continue
        for f in fs:
            if not f.endswith(".lean"):
                continue
            n += 1
            p = os.path.join(d, f)
            t = open(p, encoding="utf-8", errors="replace").read()
            c = strip_comments(t)
            for k, r in rx.items():
                raw[k] += len(r.findall(t))
                hits = len(r.findall(c))
                if hits:
                    code[k] += hits
                    code_files[k].add(p)

    print("root            : %s" % root)
    print("files scanned   : %d" % n)
    print()
    print("%-22s %12s %12s" % ("marker", "raw grep", "code only"))
    print("-" * 48)
    for k in list(MARKERS) + ["axiom declarations", "Prop := True"]:
        print("%-22s %12d %12d" % (k, raw[k], code[k]))
    print()
    bad = [k for k in MARKERS if code[k]] + (
        ["axiom declarations"] if code["axiom declarations"] else [])
    if bad:
        print("NOT CLEAN -- code contains: %s" % ", ".join(bad))
        for k in bad:
            for p in sorted(code_files[k])[:10]:
                print("   %s -> %s" % (k, p))
        return 1
    print("CLEAN: no proof gaps, no admitted goals, no kernel-bypassing")
    print("evaluation and no project axioms occur in code.")
    if code["Prop := True"]:
        print()
        print("%d declarations are `Prop := True`; these are disclosed, not"
              % code["Prop := True"])
        print("hidden -- see VERIFICATION.md and")
        print("PF/Referee/ToECapstoneVacuityDisclosure_2026_11_22.lean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
