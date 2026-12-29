#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Make the tcolorbox environments honour their optional argument as a TITLE.

Every box in the book is declared as

    \newtcolorbox{theorem}[1][]{ ... title=Theorem, ... #1 }

so the optional argument is spliced in as tcolorbox *keys*. The book then
writes \begin{theorem}[Self-Similarity Property] everywhere, which asks
tcolorbox to set a key named "Self-Similarity Property". pgfkeys raises
"I do not know the key", ignores it, and the box keeps its generic title.
Measured across chapters, appendices, frontmatter and backmatter: 406 titles
are discarded this way, 175 of them theorem names. Only 3 optional arguments
contain "=" at all and all three are titles with maths in them
($z = 1$, $\alpha = 2$, $\alpha = 3\pi/4$), so no call site relies on the
key behaviour and the change cannot break one.

The repair, per environment:
    \newtcolorbox{X}[1][]{...}      ->  \newtcolorbox{X}[1][<default>]{...}
    title=<default>,                ->  title={#1},        (or {<emoji> #1})
    the bare "#1" argument line     ->  removed

so \begin{theorem} still prints "Theorem" and
\begin{theorem}[Self-Similarity Property] now prints the author's title.
"""
import io
import os
import shutil

B = chr(92)
P = "//wsl.localhost/Ubuntu/home/xluxx/pf-rev2-20261213/preamble.tex"

# env -> (current default title, emoji prefix kept in front of a custom title)
BOXES = [
    ("definition",        "Definition",                        ""),
    ("theorem",           "Theorem",                           ""),
    ("example",           "Example",                           ""),
    ("warning",           "Warning",                           ""),
    ("historical",        "Historical Context",                ""),
    ("historicalnote",    "Historical Note",                   ""),
    ("warningbox",        "Warning",                           ""),
    ("intuitive",         "Understanding Intuitively",         ""),
    ("keyidea",           "Key Idea",                          ""),
    ("tryit",             "Try It Yourself",                   ""),
    ("chapterobjectives", "Chapter Objectives",                ""),
    ("level1",            "Level 1: Intuitive Understanding",  "\U0001F7E2 "),
    ("level2",            "Level 2: Technical Details",        "\U0001F7E1 "),
    ("level3",            "Level 3: Research " + B + "& Verification", "\U0001F534 "),
    ("advanced",          "Advanced Topic",                    "\U0001F534 "),
]


def main():
    src = io.open(P, encoding="utf-8").read()
    if not os.path.exists(P + ".pre-boxtitles"):
        shutil.copy2(P, P + ".pre-boxtitles")
        print("backup written: preamble.tex.pre-boxtitles")

    out = src
    done = []
    for env, default, emoji in BOXES:
        decl_old = B + "newtcolorbox{" + env + "}[1][]{"
        decl_new = B + "newtcolorbox{" + env + "}[1][" + default + "]{"
        title_old = "  title=" + emoji + default + ",\n"
        title_new = "  title={" + emoji + "#1},\n"
        if out.count(decl_old) != 1:
            print("SKIP %-18s declaration not unique (%d)" % (env, out.count(decl_old)))
            continue
        if out.count(title_old) < 1:
            print("SKIP %-18s title line not found: %r" % (env, title_old.strip()))
            continue
        # the '#1' argument line belongs to this block only: cut it from the
        # slice running from this declaration to the closing brace
        start = out.index(decl_old)
        end = out.index("\n}", start) + 2
        block = out[start:end]
        block = block.replace(decl_old, decl_new, 1)
        block = block.replace(title_old, title_new, 1)
        if "\n  #1\n" not in block:
            print("SKIP %-18s no bare #1 argument line" % env)
            continue
        block = block.replace("\n  #1\n", "\n", 1)
        out = out[:start] + block + out[end:]
        done.append(env)

    io.open(P, "w", encoding="utf-8", newline="").write(out)
    print("patched %d/%d environments: %s" % (len(done), len(BOXES), ", ".join(done)))


if __name__ == "__main__":
    main()
