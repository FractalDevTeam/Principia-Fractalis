#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""uncited_claims.py -- the layer the citation instruments cannot see.

WHY THIS EXISTS
---------------
codex/CLAIM_STRENGTH_2026-12-08.md measured prose against the Lean statement
it cites and found no overclaim: 53 flags, every one a false positive, "and
they are false because the prose is careful". codex/BOOK_CODE_AGREEMENT_
2026-12-09.md measured the citations themselves: 846 resolving, 0 in
non-compiling modules, 12 wrong ones repaired.

Both instruments are anchored on a citation. Where a sentence cites nothing
there is nothing to pair it with, so both are structurally blind to:

    section and chapter titles
    chapter abstracts and opening paragraphs
    callout boxes (keyidea, intuitive, greenbox, ...)
    chapter summaries and conclusions
    exercises and research problems
    figure and table captions
    bibliography note/title fields

That is where the pre-revision claims survived. This script measures it.

WHAT IT DOES NOT DO
-------------------
It does not judge whether a claim is true. It reports: here is an assertion
verb, in an uncited block, with no hedge and no revision marker beside it.
Triage is a human reading each hit against the current codex note. Treat the
count as a worklist, never as a defect count -- the same caution
BOOK_CODE_AGREEMENT states about its own 137 and 84.

EXCLUDED BY DESIGN
------------------
backmatter/record/ and backmatter/revision_record.tex: the revision record
quotes withdrawn wording verbatim on purpose. ARCHIVE/, *.pre-*, *.orig-*.

usage:  uncited_claims.py <manuscript_dir> [--tsv out.tsv]
"""
import io, os, re, sys, glob, collections

# ---------------------------------------------------------------- patterns --
ASSERT = [
    (r"\bprove[sd]?\b|\bproven\b|\bproof\b", "proof"),
    (r"\bsolve[sd]?\b|\bsolving\b|\bsolution to\b", "solve"),
    (r"\bresolve[sd]?\b|\bresolution of\b|\bresolves\b", "resolve"),
    (r"\bdemonstrate[sd]?\b|\bestablish(?:es|ed)\b", "establish"),
    (r"\bis wrong\b|\bare wrong\b|\bwas wrong\b", "wrong"),
    (r"\bforced\b|\bforces\b(?=\s+(?:all\b|it\s+to\b|them\s+to\b|the\s+\w+\s+to\b|\w+\s+uniquely\b))", "forced"),
    (r"\bnot speculation\b|\birrefutable\b|\bfinally realized\b", "rhetoric"),
    (r"\bconfirm(?:s|ed|ing)\b", "confirm"),
    (r"\bcomplete (?:proof|resolution|solution|verification)\b", "complete"),
    (r"\bmathematical certainty\b|\babsolute certainty\b", "certainty"),
]
HEDGE = re.compile(
    r"\bnot prove[nd]?\b|\bnot established\b|\bnot derived\b|\bnot a (?:proof|theorem)\b"
    r"|\bhypothes[ie]s\b|\bconjectur(?:e|al)\b|\bwithdrawn\b|\bremains open\b|\bis open\b"
    r"|\bproposal\b|\bproposed\b|\bwould be established\b|\bnot a result\b"
    r"|\bdoes not\b|\bdo not\b|\bcannot\b|\bno claim\b|\bnot claimed\b"
    r"|\bopen problem\b|\bunproved\b|\bnot settled\b|\bnot resolved\b"
    r"|\bcorrection\b|\bcorrected\b|\bearlier printings?\b|\bthis entry\b"
    r"|\brevision\s*2\b|\bwe do not claim\b|\bis retained as\b", re.I)
REVMARK = re.compile(r"\\revmark\{")
CITE = re.compile(r"\\cite[a-z]*\{")

BOXES = ("keyidea", "intuitive", "greenbox", "advanced", "tryit", "comparison",
         "evidence", "historical", "historicalnote", "warning", "warningbox",
         "chapterobjectives", "protocol")
TITLES = ("chapter", "section", "subsection", "subsubsection", "paragraph")
SUMMARY_TITLE = re.compile(r"summary|conclusion|final assessment|key (?:idea|takeaway)", re.I)


# ------------------------------------------------------------------ helpers --
def group(s, i):
    """s[i] == '{' -> (contents, index past matching brace)"""
    d, j = 0, i
    while j < len(s):
        if s[j] == "{":
            d += 1
        elif s[j] == "}":
            d -= 1
            if d == 0:
                return s[i + 1:j], j + 1
        j += 1
    return s[i + 1:], len(s)


def lineno(s, pos):
    return s.count("\n", 0, pos) + 1


def strip_comments(s):
    out = []
    for ln in s.split("\n"):
        k, esc = None, False
        for i, c in enumerate(ln):
            if c == "\\":
                esc = not esc
                continue
            if c == "%" and not esc:
                k = i
                break
            esc = False
        out.append(ln if k is None else ln[:k])
    return "\n".join(out)


def blocks(src, path):
    """yield (kind, env, line, text)"""
    s = strip_comments(src)

    for t in TITLES:
        for m in re.finditer(r"\\" + t + r"\*?\s*\{", s):
            body, _ = group(s, m.end() - 1)
            yield ("title", t, lineno(s, m.start()), body)

    for env in BOXES:
        for m in re.finditer(r"\\begin\{" + env + r"\}", s):
            e = s.find("\\end{" + env + "}", m.end())
            if e < 0:
                continue
            yield ("box", env, lineno(s, m.start()), s[m.end():e])

    for env in ("exercise", "problem"):
        for m in re.finditer(r"\\begin\{" + env + r"\}", s):
            e = s.find("\\end{" + env + "}", m.end())
            if e < 0:
                continue
            yield ("exercise", env, lineno(s, m.start()), s[m.end():e])

    for m in re.finditer(r"\\caption\s*\{", s):
        body, _ = group(s, m.end() - 1)
        yield ("caption", "caption", lineno(s, m.start()), body)

    # chapter opening: everything before the first \section
    first = re.search(r"\\section\*?\s*\{", s)
    head = s[:first.start()] if first else s[:4000]
    head = re.sub(r"\\chapter\*?\s*\{[^}]*\}", "", head)
    if head.strip():
        yield ("opening", "abstract", 1, head)

    # summary / conclusion sections
    for m in re.finditer(r"\\(?:sub)?section\*?\s*\{", s):
        body, after = group(s, m.end() - 1)
        if SUMMARY_TITLE.search(body):
            nxt = re.search(r"\\(?:sub)?section\*?\s*\{", s[after:])
            end = after + (nxt.start() if nxt else 3000)
            yield ("summary", "section", lineno(s, m.start()), s[after:end])


def scan_bib(path):
    s = io.open(path, encoding="utf-8", errors="replace").read()
    for m in re.finditer(r"@\w+\s*\{\s*([^,\s}]+)\s*,", s):
        # only the author's OWN entries: a third-party title such as
        # "...a deep learning framework for solving forward and inverse
        # problems" is not a claim this book is making.
        if not m.group(1).lower().startswith("cohen"):
            continue
        i = s.index("{", m.start())
        body, _ = group(s, i)
        for fld in ("title", "note", "howpublished"):
            fm = re.search(fld + r"\s*=\s*\{", body)
            if not fm:
                continue
            val, _ = group(body, fm.end() - 1)
            for pat, label in ASSERT:
                if re.search(pat, val, re.I) and not HEDGE.search(val):
                    yield ("bib", fld, lineno(s, m.start()), m.group(1), label, val)
                    break


# --------------------------------------------------------------------- main --
def main():
    root = sys.argv[1]
    tsv = None
    if "--tsv" in sys.argv:
        tsv = sys.argv[sys.argv.index("--tsv") + 1]

    files = []
    for d in ("chapters", "appendices", "frontmatter", "backmatter"):
        files += sorted(glob.glob(os.path.join(root, d, "*.tex")))
    files = [f for f in files
             if ".pre-" not in f and ".orig" not in f and ".prefix_" not in f
             and "revision_record" not in f and os.sep + "record" + os.sep not in f]

    rows = []
    for f in files:
        src = io.open(f, encoding="utf-8", errors="replace").read()
        rel = os.path.relpath(f, root)
        for kind, env, ln, text in blocks(src, f):
            if not text.strip():
                continue
            hedged = bool(HEDGE.search(text))
            marked = bool(REVMARK.search(text))
            cited = bool(CITE.search(text))
            for pat, label in ASSERT:
                m = re.search(pat, text, re.I)
                if not m:
                    continue
                if hedged or marked:
                    continue
                frag = " ".join(text[max(0, m.start() - 60):m.start() + 90].split())
                rows.append((rel, ln, kind, env, label, "cite" if cited else "-", frag))
                break

    bib = os.path.join(root, "bibliography.bib")
    bibrows = list(scan_bib(bib)) if os.path.exists(bib) else []

    print("=" * 78)
    print("UNCITED-CLAIM SWEEP -- the layer the citation instruments cannot see")
    print("=" * 78)
    print("  manuscript : %s" % root)
    print("  files read : %d   (record/ and revision_record.tex excluded by design)" % len(files))
    print("  raw hits   : %d   <- a WORKLIST, not a defect count" % len(rows))
    print("  bib fields : %d" % len(bibrows))
    print()
    print("  by block kind")
    for k, n in collections.Counter(r[2] for r in rows).most_common():
        print("    %-10s %d" % (k, n))
    print()
    print("  by assertion class")
    for k, n in collections.Counter(r[4] for r in rows).most_common():
        print("    %-10s %d" % (k, n))
    print()
    print("  worst files")
    for k, n in collections.Counter(r[0] for r in rows).most_common(12):
        print("    %-44s %d" % (k, n))

    if bibrows:
        print()
        print("  bibliography fields asserting a result:")
        for _, fld, ln, key, label, val in bibrows[:12]:
            print("    %-26s %-5s %s" % (key, fld, " ".join(val.split())[:84]))

    if tsv:
        with io.open(tsv, "w", encoding="utf-8") as fh:
            fh.write("file\tline\tkind\tenv\tclass\tcite\ttext\n")
            for r in rows:
                fh.write("\t".join(str(x) for x in r) + "\n")
            for _, fld, ln, key, label, val in bibrows:
                fh.write("\t".join([ "bibliography.bib", str(ln), "bib", fld,
                                     label, "-", " ".join(val.split())]) + "\n")
        print()
        print("  wrote %s" % tsv)


if __name__ == "__main__":
    main()
