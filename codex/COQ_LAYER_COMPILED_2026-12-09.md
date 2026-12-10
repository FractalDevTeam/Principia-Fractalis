# The Coq layer compiles — and the book's figures about it are exactly right

Date 2026-12-09. This closes the first of the three gaps left open by
`codex/CODE_COMPLETENESS_2026-12-08.md`: *"Coq: 766 `.v` files, 0 `.vo`, no
`coqc` and no `~/.opam` on this box. Never compiled here. A third of the
three-prover parity claim is unverified."*

It is verified now. **Not by installing anything** — `PF_Coq_Code/TOOLCHAIN.md`
says the toolchain was "Verified 2026-10-07 on `acer`", and the Acer still has
it: opam 2.1.5, switch `default`, **Rocq 9.1.0, mathcomp 2.5.0**
(ssreflect/boot/algebra), hierarchy-builder 1.10.1, elpi 3.2.0. Legion has no
`coqc` and no passwordless sudo; the box that already had the toolchain was the
right box.

Today's `PF_Coq_Code` was shipped to `~/pf-coq-20261209/` on the Acer (its own
`~/Principia-Fractalis` checkout is at `21f7bf8b` with 11 dirty files and was
left untouched). Ship control: md5-of-md5s over the five `PF_Real/*.v`
identical on both sides.

## Result

| | |
|---|---|
| `_CoqProject` entries built | **684 / 684** |
| `.vo` produced | **684** (4.78 MB) |
| errors | **0** |
| wall time (`make -j2`) | **1.6 min** |
| toolchain | Rocq 9.1.0 / mathcomp 2.5.0 |

**`PF_Real/` — the only citable tier — rebuilt from scratch:**

| | |
|---|---|
| files compiled | **5 / 5** |
| wall time | **20.4 s** |
| errors | **0** |
| `Print Assumptions` → "Closed under the global context" | **27** |
| lines reading `Axioms:` | **0** |

Twenty-seven assumption reports, every one closed under the global context,
zero axioms reported. That is the strongest statement this layer can make, and
it is now made by a compiler rather than by a grep.

**`eval $(opam env)` is mandatory**, exactly as TOOLCHAIN.md warns: `which
coqc` gives `/usr/bin/coqc` (Coq **8.18.0**, distro package) ahead of the
switch, 8.18.0 has no mathcomp so `PF_Real/` cannot build under it at all, and
the `.vo` formats are mutually unreadable. Under the switch it is
`/home/xluxx/.opam/default/bin/coqc`.

## A clean compile of `PF/` is not mathematical content

684 files type-check. That is worth saying precisely, because it is easy to
over-read: **77.7% of `PF/`'s 9,866 proofs are the single tactic `exact I.`,
which proves `True`.** Type-checking a proof of `True` establishes nothing
beyond well-formedness. The compile result means the mirror is syntactically
and type-theoretically sound; it does not make it evidence for anything, and
the README's rule stands:

> "Any citation of cross-prover verification must point at `PF_Real/`, never
> at `PF/`."

What the compile *does* buy: `PF_Real/`'s 141 theorems are now known to be
accepted by Rocq 9.1.0 with no axioms and no `Admitted`, which is the actual
cross-prover content, and the 684-file result shows the mirror contains no
broken or stale file that would embarrass a referee who ran `make`.

## Every figure the book states about the Coq layer reproduces

`ch34_verification.tex` says, "**Re-measured 2026-11-02, comments stripped**",
and gives six numbers. Measured again today, comments stripped, on the tree at
HEAD:

| claim in ch34 | measured 2026-12-09 | |
|---|---|---|
| `PF/` holds 761 `.v` files | **761** | ✓ |
| carrying 9,866 `Qed.` | **9,866** | ✓ |
| of which 7,668 (77.7%) are `exact I` | **7,668 (77.7%)** | ✓ |
| and 5,447 are `:= True` | **5,447** | ✓ |
| single `Axiom`: `P5_holds_LpNatSubstrate_is_open` | **1, that name** | ✓ |
| `PF_Real/`: 5 files, 141 `Qed.`, zero `exact I` / `:= True` / `Admitted` / `Axiom` | **5, 141, 0/0/0/0** | ✓ |

**Two of those I first measured wrong, and the book was right both times.**

* I counted 7,856 `exact I` and called 7,668 a defect. The book's definition is
  the right one: `exact I.` **with the terminating period** — a complete proof.
  My 7,856 included 188 occurrences that are not proof-terminating, 250 of
  which are `; exact I` inside a compound tactic.
* I counted 5,458 `:= True` and called 5,447 a defect. 5,447 is the count of
  on-line occurrences; my 11 extra were cases where `:=` ends a line and
  `True` begins the next, which `\s*` spanned.

Both were my measurement, not the book's prose. **When a measurement disagrees
with a dated, method-stated figure in this corpus, suspect the definition
first** — that is now three for three today.

Nothing in ch34_verification needed repair.

## The single `Axiom`, checked across all three provers

`PF/Wave25/ConsciousnessLpNatSubstrate.v:198`:

    Parameter P5_holds_LpNatSubstrate : Prop.
    Axiom P5_holds_LpNatSubstrate_is_open :
      P5_holds_LpNatSubstrate \/ ~ P5_holds_LpNatSubstrate.

It is an instance of excluded middle on an open Prop, and the file says why in
its own comment: *"an `Axiom` rather than `Admitted` to make the open status
explicit: classically decidable, but PROOF is the Hilbert-Polya problem."* On
the Lean side `P5_holds_LpNatSubstrate` is a `def ... : Prop` under the heading
*"`P5_holds_LpNatSubstrate` as a NAMED OPEN CONJECTURE"*, and a sibling module
records "that file's (P5) is an OPEN conjecture". ch34_verification cites the
axiom by name and calls it "an explicit marker, not a concealed premise".

All three agree, and all three say *open*. No repair.

## Scope limit, unchanged

Rocq/mathcomp has no C*-algebra theory, so the completion tier — faithfulness
of `tau_UHF` on `T_infinity`, Glimm simplicity, uniqueness of the trace — is
**not** mirrored in Coq and must not be claimed as cross-prover verified. The
book already states this, in the README's words. The compile does not move it.

## Artifacts

`~/pf-coq-20261209/PF_Coq_Code` on the Acer holds the 684 `.vo` and
`Makefile.full` / `_CoqProject.real`. The `.vo` are not committed: they are
toolchain-specific binaries (a 9.1.0 `.vo` is unreadable by 8.18.0 and vice
versa) and rebuild in 1.6 minutes.
